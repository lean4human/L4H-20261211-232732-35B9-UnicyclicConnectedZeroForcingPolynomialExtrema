import Target

open SimpleGraph

private def Extrema.Forces {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ B : Set V, S ⊆ B →
    (∀ u v : V, u ∈ B → G.Adj u v →
      (∀ w : V, G.Adj u w → w ≠ v → w ∈ B) → v ∈ B) →
    ∀ v : V, v ∈ B

private noncomputable def Extrema.coeff {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun S : Finset V =>
    S.card = k ∧ (G.induce (S : Set V)).Connected ∧
      Extrema.Forces G (S : Set V)).card

private def Extrema.ForcesFin {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset V) : Prop :=
  ∀ B : Finset V, S ⊆ B →
    (∀ u v : V, u ∈ B → G.Adj u v →
      (∀ w : V, G.Adj u w → w ≠ v → w ∈ B) → v ∈ B) →
    ∀ v : V, v ∈ B

private theorem Extrema.forcesFin_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) : Extrema.ForcesFin G S ↔
      Extrema.Forces G (S : Set V) := by
  classical
  constructor
  · intro hf B hSB hB v
    let T : Finset V := Finset.univ.filter (· ∈ B)
    have hT (w : V) : w ∈ T ↔ w ∈ B := by simp [T]
    exact (hT v).mp (hf T (fun w hw => (hT w).mpr (hSB hw))
      (fun u v hu huv hw => (hT v).mpr (hB u v ((hT u).mp hu) huv
        (fun w huw hwv => (hT w).mp (hw w huw hwv)))) v)
  · intro hf B hSB hB v
    exact hf (B : Set V) hSB hB v

private instance Extrema.decForcesFin {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Decidable (Extrema.ForcesFin G S) := by
  unfold Extrema.ForcesFin
  infer_instance

private def Extrema.count {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  (Finset.univ.filter fun S : Finset V =>
    S.card = k ∧ (G.induce (S : Set V)).Connected ∧ Extrema.ForcesFin G S).card

private theorem Extrema.count_eq_coeff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    Extrema.count G k = Extrema.coeff G k := by
  classical
  unfold Extrema.count Extrema.coeff
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Extrema.forcesFin_iff]

private def Extrema.edges (a b : Fin 3) : Finset (Sym2 (Fin 5)) :=
  {s(0, 1), s(1, 2), s(0, 2), s(3, a.castLE (by decide)), s(4, b.castLE (by decide))}

private def Extrema.model (a b : Fin 3) : SimpleGraph (Fin 5) :=
  SimpleGraph.fromEdgeSet (Extrema.edges a b : Set _)

private instance Extrema.decAdj (a b : Fin 3) : DecidableRel (Extrema.model a b).Adj :=
  fun u v => inferInstanceAs (Decidable (s(u, v) ∈ Extrema.edges a b ∧ u ≠ v))

private theorem Extrema.counts (a b : Fin 3) :
    (Extrema.coeff (Extrema.model a b) 2 = 2 ∧ Extrema.coeff (Extrema.model a b) 4 = 3) ∨
    (Extrema.coeff (Extrema.model a b) 2 = 0 ∧ Extrema.coeff (Extrema.model a b) 4 = 4) := by
  rw [← Extrema.count_eq_coeff, ← Extrema.count_eq_coeff]
  fin_cases a <;> fin_cases b <;> decide +kernel

private theorem Extrema.counts_split :
    Extrema.coeff (Extrema.model 0 1) 2 = 2 ∧ Extrema.coeff (Extrema.model 0 0) 4 = 4 := by
  rw [← Extrema.count_eq_coeff, ← Extrema.count_eq_coeff]
  decide +kernel

private noncomputable def Extrema.leaves (G : SimpleGraph (Fin 5)) : Finset (Fin 5) := by
  classical
  exact Finset.univ.filter (fun v => (G.neighborSet v).ncard = 1)

private theorem Extrema.mem_leaves {G : SimpleGraph (Fin 5)} {v : Fin 5} :
    v ∈ Extrema.leaves G ↔ (G.neighborSet v).ncard = 1 := by
  classical
  simp [Extrema.leaves]

private theorem Extrema.leaf_unique {G : SimpleGraph (Fin 5)} {v : Fin 5}
    (h : v ∈ Extrema.leaves G) : ∃! t, G.Adj v t := by
  classical
  have h' := Extrema.mem_leaves.mp h
  rw [G.ncard_neighborSet] at h'
  exact degree_eq_one_iff_existsUnique_adj.mp h'

private theorem Extrema.clique_off_leaves (G : SimpleGraph (Fin 5))
    (hleaves : (Extrema.leaves G).card = 2)
    (hcycle : ∃ (v : Fin 5) (w : G.Walk v v), w.IsCycle) :
    G.IsNClique 3 (Extrema.leaves G)ᶜ := by
  classical
  obtain ⟨v, p, hp⟩ := hcycle
  have hnb : (Extrema.leaves G)ᶜ.card = 3 := by
    rw [Finset.card_compl, hleaves]
    decide
  have hlen : p.length ≤ 3 := by
    have hsub : p.support.tail.toFinset ⊆ (Extrema.leaves G)ᶜ := by
      intro u hu
      have hus := List.mem_of_mem_tail (List.mem_toFinset.mp hu)
      have hd := Set.ncard_le_ncard (p.toSubgraph.neighborSet_subset u)
      rw [hp.ncard_neighborSet_toSubgraph_eq_two hus] at hd
      exact Finset.mem_compl.mpr (fun h => by have h' := Extrema.mem_leaves.mp h; omega)
    have hsize := Finset.card_le_card hsub
    have htail : p.support.tail.length = p.length := by
      rw [← p.support_tail_of_not_nil hp.not_nil, p.tail.length_support, p.length_tail]
      have := hp.three_le_length
      omega
    rw [List.toFinset_card_of_nodup hp.support_nodup, htail, hnb] at hsize
    exact hsize
  obtain ⟨s, hs⟩ := is3Clique_iff_exists_cycle_length_three.mpr
    ⟨v, p, hp, le_antisymm hlen hp.three_le_length⟩
  have hsub : s ⊆ (Extrema.leaves G)ᶜ := by
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.mp hs
    have hnonleaf (x y z : Fin 5) (hy : G.Adj x y) (hz : G.Adj x z) (hn : y ≠ z) :
        x ∈ (Extrema.leaves G)ᶜ := by
      apply Finset.mem_compl.mpr
      intro h
      obtain ⟨u, _, hu⟩ := Extrema.leaf_unique h
      exact hn ((hu y hy).trans (hu z hz).symm)
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact hnonleaf _ _ _ hab hac hbc.ne
    · exact hnonleaf _ _ _ hab.symm hbc hac.ne
    · exact hnonleaf _ _ _ hac.symm hbc.symm hab.ne
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hnb, hs.card_eq])
  exact heq ▸ hs

private theorem Extrema.leaf_attachment (G : SimpleGraph (Fin 5)) (hconn : G.Connected)
    {x : Fin 5} (hx : x ∈ Extrema.leaves G) :
    ∃ y ∈ (Extrema.leaves G)ᶜ, ∀ z, G.Adj x z ↔ z = y := by
  classical
  obtain ⟨y, hxy, hy⟩ := Extrema.leaf_unique hx
  refine ⟨y, Finset.mem_compl.mpr ?_, fun z => ⟨hy z, fun hz => hz ▸ hxy⟩⟩
  intro hy'
  obtain ⟨x', _, hx'⟩ := Extrema.leaf_unique hy'
  have hxe : x = x' := hx' x hxy.symm
  have hnext {u v : Fin 5} (hu : u = x ∨ u = y) (huv : G.Adj u v) : v = x ∨ v = y := by
    rcases hu with rfl | rfl
    · exact Or.inr (hy v huv)
    · exact Or.inl ((hx' v huv).trans hxe.symm)
  have hwalk {u v : Fin 5} (w : G.Walk u v) : u = x ∨ u = y → v = x ∨ v = y := by
    induction w with
    | nil => exact id
    | cons h _ ih => exact fun hu => ih (hnext hu h)
  have hsmall : ({x, y} : Finset (Fin 5)) = Finset.univ := by
    ext z
    obtain ⟨w⟩ := hconn x z
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
    exact hwalk w (Or.inl rfl)
  have hc := congrArg Finset.card hsmall
  simp [Finset.card_pair hxy.ne] at hc

private def Extrema.castTri (a : Fin 3) : Fin 5 := a.castLE (by decide)

private def Extrema.pattern (a b : Fin 3) (i j : Fin 5) : Prop :=
  (i.val < 3 ∧ j.val < 3 ∧ i ≠ j) ∨
    (i = 3 ∧ j = Extrema.castTri a) ∨ (j = 3 ∧ i = Extrema.castTri a) ∨
    (i = 4 ∧ j = Extrema.castTri b) ∨ (j = 4 ∧ i = Extrema.castTri b)

private instance Extrema.decPattern (a b : Fin 3) (i j : Fin 5) :
    Decidable (Extrema.pattern a b i j) := by
  unfold Extrema.pattern
  infer_instance

private theorem Extrema.model_pattern (a b : Fin 3) :
    ∀ i j, (Extrema.model a b).Adj i j ↔ Extrema.pattern a b i j := by
  fin_cases a <;> fin_cases b <;> decide +kernel

private theorem Extrema.classify (G : SimpleGraph (Fin 5)) (hc : G.Connected)
    (hl : (Extrema.leaves G).card = 2)
    (hcycle : ∃ (v : Fin 5) (w : G.Walk v v), w.IsCycle) :
    ∃ a b : Fin 3, Nonempty (Extrema.model a b ≃g G) := by
  classical
  have hclique := Extrema.clique_off_leaves G hl hcycle
  obtain ⟨x, y, z, hxy, hxz, hyz, hxyz⟩ := SimpleGraph.is3Clique_iff.mp hclique
  obtain ⟨u, v, huv, huvSet⟩ := Finset.card_eq_two.mp hl
  have hu : u ∈ Extrema.leaves G := by simp [huvSet]
  have hv : v ∈ Extrema.leaves G := by simp [huvSet]
  have hx : x ∈ (Extrema.leaves G)ᶜ := by simp [hxyz]
  have hy : y ∈ (Extrema.leaves G)ᶜ := by simp [hxyz]
  have hz : z ∈ (Extrema.leaves G)ᶜ := by simp [hxyz]
  have hxu : x ≠ u := fun h => Finset.mem_compl.mp hx (h ▸ hu)
  have hxv : x ≠ v := fun h => Finset.mem_compl.mp hx (h ▸ hv)
  have hyu : y ≠ u := fun h => Finset.mem_compl.mp hy (h ▸ hu)
  have hyv : y ≠ v := fun h => Finset.mem_compl.mp hy (h ▸ hv)
  have hzu : z ≠ u := fun h => Finset.mem_compl.mp hz (h ▸ hu)
  have hzv : z ≠ v := fun h => Finset.mem_compl.mp hz (h ▸ hv)
  let f : Fin 5 → Fin 5 := ![x, y, z, u, v]
  have hf : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact False.elim (hxy.ne h)
    | exact False.elim (hxy.ne h.symm)
    | exact False.elim (hxz.ne h)
    | exact False.elim (hxz.ne h.symm)
    | exact False.elim (hyz.ne h)
    | exact False.elim (hyz.ne h.symm)
    | exact False.elim (hxu h)
    | exact False.elim (hxu h.symm)
    | exact False.elim (hxv h)
    | exact False.elim (hxv h.symm)
    | exact False.elim (hyu h)
    | exact False.elim (hyu h.symm)
    | exact False.elim (hyv h)
    | exact False.elim (hyv h.symm)
    | exact False.elim (hzu h)
    | exact False.elim (hzu h.symm)
    | exact False.elim (hzv h)
    | exact False.elim (hzv h.symm)
    | exact False.elim (huv h)
    | exact False.elim (huv h.symm)
  let e : Fin 5 ≃ Fin 5 := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩)
  obtain ⟨lu, hlu, hLu⟩ := Extrema.leaf_attachment G hc hu
  obtain ⟨lv, hlv, hLv⟩ := Extrema.leaf_attachment G hc hv
  have hfind (t : Fin 5) (ht : t ∈ (Extrema.leaves G)ᶜ) :
      ∃ a : Fin 3, e (Extrema.castTri a) = t := by
    rw [hxyz] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  obtain ⟨a, ha⟩ := hfind lu hlu
  obtain ⟨b, hb⟩ := hfind lv hlv
  have hA (j : Fin 5) : G.Adj (e 3) (e j) ↔ j = Extrema.castTri a := by
    change G.Adj u (e j) ↔ _
    rw [hLu, ← ha, e.injective.eq_iff]
  have hB (j : Fin 5) : G.Adj (e 4) (e j) ↔ j = Extrema.castTri b := by
    change G.Adj v (e j) ↔ _
    rw [hLv, ← hb, e.injective.eq_iff]
  have hA' (i : Fin 5) : G.Adj (e i) (e 3) ↔ i = Extrema.castTri a :=
    (G.adj_comm (u := e i) (v := e 3)).trans (hA i)
  have hB' (i : Fin 5) : G.Adj (e i) (e 4) ↔ i = Extrema.castTri b :=
    (G.adj_comm (u := e i) (v := e 4)).trans (hB i)
  have ha3 : Extrema.castTri a ≠ 3 := by
    intro h
    have he := congrArg Fin.val h
    change a.val = 3 at he
    omega
  have ha4 : Extrema.castTri a ≠ 4 := by
    intro h
    have he := congrArg Fin.val h
    change a.val = 4 at he
    omega
  have hb3 : Extrema.castTri b ≠ 3 := by
    intro h
    have he := congrArg Fin.val h
    change b.val = 3 at he
    omega
  have hb4 : Extrema.castTri b ≠ 4 := by
    intro h
    have he := congrArg Fin.val h
    change b.val = 4 at he
    omega
  refine ⟨a, b, ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩⟩
  intro i j
  rw [Extrema.model_pattern]
  have h01 : G.Adj (e 0) (e 1) := hxy
  have h02 : G.Adj (e 0) (e 2) := hxz
  have h12 : G.Adj (e 1) (e 2) := hyz
  fin_cases i <;> fin_cases j <;>
    simp [Extrema.pattern, hA, hB, hA', hB',
      Ne.symm ha3, Ne.symm ha4, Ne.symm hb3, Ne.symm hb4,
      h01, h02, h12, h01.symm, h02.symm, h12.symm]

private theorem Extrema.forces_image {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {S : Set V} :
    Extrema.Forces G S → Extrema.Forces H (e '' S) := by
  intro h B hSB hB w
  let A : Set V := e ⁻¹' B
  have hSA : S ⊆ A := fun x hx => hSB ⟨x, hx, rfl⟩
  have hA (u v : V) (hu : u ∈ A) (huv : G.Adj u v)
      (hother : ∀ t, G.Adj u t → t ≠ v → t ∈ A) : v ∈ A := by
    exact hB (e u) (e v) hu (e.map_adj_iff.mpr huv)
      (fun t ht htv => by
        have ht' : H.Adj (e u) (e (e.symm t)) := by simpa only [e.apply_symm_apply] using ht
        have hne : e.symm t ≠ v := fun hv => htv (by simpa only [e.apply_symm_apply] using congrArg e hv)
        have hmem : e (e.symm t) ∈ B := hother _ (e.map_adj_iff.mp ht') hne
        simpa only [e.apply_symm_apply] using hmem)
  have hw : e (e.symm w) ∈ B := h A hSA hA (e.symm w)
  simpa only [e.apply_symm_apply] using hw

private theorem Extrema.filter_map {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ)
    (S : Finset V)
    (hs : S.card = k ∧ (G.induce (S : Set V)).Connected ∧ Extrema.Forces G (S : Set V)) :
    (S.map e.toEquiv.toEmbedding).card = k ∧
      (H.induce (S.map e.toEquiv.toEmbedding : Finset W)).Connected ∧
      Extrema.Forces H (S.map e.toEquiv.toEmbedding : Finset W) := by
  refine ⟨by simpa only [Finset.card_map] using hs.1, ?_, ?_⟩
  · rw [Finset.coe_map]
    have hbij : Set.BijOn e (S : Set V) (e '' (S : Set V)) := ⟨fun x hx => ⟨x, hx, rfl⟩, e.injective.injOn, fun _ h => h⟩
    exact (e.induce hbij).connected_iff.mp hs.2.1
  · rw [Finset.coe_map]
    exact Extrema.forces_image e hs.2.2

private theorem Extrema.coeff_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    Extrema.coeff G k = Extrema.coeff H k := by
  classical
  unfold Extrema.coeff
  refine Finset.card_bij' (fun S _ => S.map e.toEquiv.toEmbedding)
    (fun T _ => T.map e.symm.toEquiv.toEmbedding) ?_ ?_ ?_ ?_
  · intro S hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Extrema.filter_map e k S (Finset.mem_filter.mp hS).2⟩
  · intro T hT
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Extrema.filter_map e.symm k T (Finset.mem_filter.mp hT).2⟩
  · intro S _
    ext x
    simp only [Finset.mem_map_equiv]
    change e.symm (e x) ∈ S ↔ x ∈ S
    rw [e.symm_apply_apply]
  · intro T _
    ext y
    simp only [Finset.mem_map_equiv]
    change e (e.symm y) ∈ T ↔ y ∈ T
    rw [e.apply_symm_apply]

private def Extrema.IsUnicyclic {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧
    ∀ (w : V) (q : G.Walk w w), q.IsCycle → q.edgeSet = p.edgeSet

private noncomputable def Extrema.inClass {n : ℕ} (p : ℕ)
    (G : SimpleGraph (Fin n)) : Prop := by
  classical
  exact Extrema.IsUnicyclic G ∧
    (Finset.univ.filter fun v : Fin n =>
      (Finset.univ.filter fun w : Fin n => G.Adj v w).card = 1).card = p

private def Extrema.triangle (a b : Fin 3) : (Extrema.model a b).Walk 0 0 :=
  .cons (v := 1) (by exact Extrema.model_pattern a b 0 1 |>.2 (by decide +revert)) <|
  .cons (v := 2) (by exact Extrema.model_pattern a b 1 2 |>.2 (by decide +revert)) <|
  .cons (by exact Extrema.model_pattern a b 2 0 |>.2 (by decide +revert)) .nil

private def Extrema.edgeNeighbors (F : Finset (Sym2 (Fin 5))) (v : Fin 5) : Finset (Fin 5) :=
  Finset.univ.filter fun w => s(v, w) ∈ F

private theorem Extrema.unique_cycle_edges (a b : Fin 3) :
    ∀ F : ↥((Extrema.edges a b).powerset), F.val.Nonempty →
      (∀ v : Fin 5, (Extrema.edgeNeighbors F.val v).Nonempty →
        (Extrema.edgeNeighbors F.val v).card = 2) →
      F.val = (Extrema.triangle a b).edges.toFinset := by
  fin_cases a <;> fin_cases b <;> decide +kernel

private theorem Extrema.model_unicyclic (a b : Fin 3) :
    Extrema.IsUnicyclic (Extrema.model a b) := by
  let c := Extrema.triangle a b
  have hc : c.IsCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def]
    refine ⟨?_, ?_, ?_⟩
    · change (Extrema.triangle a b).edges.Nodup
      decide +revert
    · intro h
      have he := congrArg (fun p : (Extrema.model a b).Walk 0 0 => p.length) h
      change (3 : ℕ) = 0 at he
      omega
    · change (Extrema.triangle a b).support.tail.Nodup
      decide +revert
  have hconn : (Extrema.model a b).Connected := by
    fin_cases a <;> fin_cases b <;> decide +kernel
  refine ⟨hconn, 0, c, hc, ?_⟩
  intro w q hq
  have hsub : q.edges.toFinset ⊆ Extrema.edges a b := by
    intro e he
    have he' := q.edges_subset_edgeSet (List.mem_toFinset.mp he)
    rw [Extrema.model, SimpleGraph.edgeSet_fromEdgeSet] at he'
    exact he'.1
  have hne : q.edges.toFinset.Nonempty := by
    cases h : q.edges with
    | nil => exact (hq.not_nil (Walk.edges_eq_nil.mp h)).elim
    | cons e es => exact ⟨e, by simp⟩
  have hdeg (v : Fin 5) (hv : (Extrema.edgeNeighbors q.edges.toFinset v).Nonempty) :
      (Extrema.edgeNeighbors q.edges.toFinset v).card = 2 := by
    have hn : (Extrema.edgeNeighbors q.edges.toFinset v : Set (Fin 5)) =
        q.toSubgraph.neighborSet v := by
      ext z
      simp only [Finset.mem_coe, Extrema.edgeNeighbors, Finset.mem_filter, Finset.mem_univ,
        true_and, List.mem_toFinset, SimpleGraph.Subgraph.mem_neighborSet,
        Walk.adj_toSubgraph_iff_mem_edges]
    obtain ⟨z, hz⟩ := hv
    have hz' : q.toSubgraph.Adj v z := by
      change z ∈ q.toSubgraph.neighborSet v
      rw [← hn]
      exact hz
    have hs : v ∈ q.support :=
      (q.mem_verts_toSubgraph).mp (q.toSubgraph.edge_vert hz')
    rw [← Set.ncard_coe_finset, hn]
    exact hq.ncard_neighborSet_toSubgraph_eq_two hs
  have h := Extrema.unique_cycle_edges a b
    ⟨q.edges.toFinset, Finset.mem_powerset.mpr hsub⟩ hne hdeg
  ext e
  change e ∈ q.edges ↔ e ∈ c.edges
  simpa only [List.mem_toFinset] using Finset.ext_iff.mp h e

private def Extrema.leafFilter (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj] :
    Finset (Fin 5) :=
  Finset.univ.filter fun v => (Finset.univ.filter fun w => G.Adj v w).card = 1

private theorem Extrema.inClass_of_leafFilter (G : SimpleGraph (Fin 5))
    [d : DecidableRel G.Adj] (hc : Extrema.IsUnicyclic G)
    (hl : (Extrema.leafFilter G).card = 2) : Extrema.inClass 2 G := by
  refine ⟨hc, ?_⟩
  have hd : (Classical.decRel G.Adj) = d := Subsingleton.elim _ _
  unfold Extrema.leafFilter at hl
  rw [← hd] at hl
  exact hl

private theorem Extrema.model_inClass (a b : Fin 3) :
    Extrema.inClass 2 (Extrema.model a b) := by
  apply Extrema.inClass_of_leafFilter _ (Extrema.model_unicyclic a b)
  fin_cases a <;> fin_cases b <;> decide +kernel

private theorem Extrema.card_leaves_of_inClass (G : SimpleGraph (Fin 5))
    (h : Extrema.inClass 2 G) : (Extrema.leaves G).card = 2 := by
  classical
  have he : Extrema.leaves G = Finset.univ.filter fun v : Fin 5 =>
      (Finset.univ.filter fun w : Fin 5 => G.Adj v w).card = 1 := by
    ext v
    rw [Extrema.mem_leaves, G.ncard_neighborSet, ← G.card_neighborFinset_eq_degree,
      G.neighborFinset_eq_filter]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [he]
  exact h.2

private theorem Extrema.no_max :
    ¬ ∃ Gmax : SimpleGraph (Fin 5), Extrema.inClass 2 Gmax ∧
      ∀ G : SimpleGraph (Fin 5), Extrema.inClass 2 G → ∀ k : ℕ,
        Extrema.coeff G k ≤ Extrema.coeff Gmax k := by
  rintro ⟨Gmax, hmax, hbound⟩
  obtain ⟨a, b, ⟨e⟩⟩ := Extrema.classify Gmax hmax.1.1
    (Extrema.card_leaves_of_inClass Gmax hmax)
    (by obtain ⟨x, w, hw, _⟩ := hmax.1.2; exact ⟨x, w, hw⟩)
  have h2 := hbound _ (Extrema.model_inClass 0 1) 2
  have h4 := hbound _ (Extrema.model_inClass 0 0) 4
  rw [Extrema.counts_split.1, ← Extrema.coeff_iso e 2] at h2
  rw [Extrema.counts_split.2, ← Extrema.coeff_iso e 4] at h4
  rcases Extrema.counts a b with he | he
  · rw [he.2] at h4
    omega
  · rw [he.1] at h2
    omega

private theorem Extrema.impossible_extrema :
    ¬ ((∃ Gmin Gmax : SimpleGraph (Fin 5),
      Extrema.inClass 2 Gmin ∧ Extrema.inClass 2 Gmax ∧
        ∀ G : SimpleGraph (Fin 5), Extrema.inClass 2 G → ∀ k : ℕ,
          Extrema.coeff Gmin k ≤ Extrema.coeff G k ∧
            Extrema.coeff G k ≤ Extrema.coeff Gmax k) ↔
      ∃ G : SimpleGraph (Fin 5), Extrema.inClass 2 G) := by
  intro h
  obtain ⟨_, Gmax, _, hmax, hbound⟩ := h.mpr ⟨_, Extrema.model_inClass 0 0⟩
  exact Extrema.no_max ⟨Gmax, hmax, fun G hG k => (hbound G hG k).2⟩

private noncomputable def Extrema.frozenCoeff {n : ℕ}
    (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ := by
  classical
  let zeroForces := fun {n : ℕ} (G : SimpleGraph (Fin n)) (S : Set (Fin n)) =>
    ∀ B : Set (Fin n), S ⊆ B →
      (∀ u v : Fin n, u ∈ B → G.Adj u v →
        (∀ w : Fin n, G.Adj u w → w ≠ v → w ∈ B) → v ∈ B) →
      ∀ v : Fin n, v ∈ B
  exact (Finset.univ.filter fun S : Finset (Fin n) =>
    S.card = k ∧ (G.induce (S : Set (Fin n))).Connected ∧
      zeroForces G (S : Set (Fin n))).card

private theorem Extrema.frozenCoeff_eq {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    Extrema.frozenCoeff G k = Extrema.coeff G k := by
  classical
  unfold Extrema.frozenCoeff Extrema.coeff
  apply congrArg Finset.card
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

private def Extrema.statement : Prop :=
  ∀ n p : ℕ, 0 < n → 0 < p →
    ((∃ Gmin Gmax : SimpleGraph (Fin n),
      Extrema.inClass p Gmin ∧ Extrema.inClass p Gmax ∧
        ∀ G : SimpleGraph (Fin n), Extrema.inClass p G → ∀ k : ℕ,
          Extrema.frozenCoeff Gmin k ≤ Extrema.frozenCoeff G k ∧
            Extrema.frozenCoeff G k ≤ Extrema.frozenCoeff Gmax k) ↔
      ∃ G : SimpleGraph (Fin n), Extrema.inClass p G)

private theorem Extrema.stat_eq : wishpool_target_prop = Extrema.statement := by
  rfl

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  rw [Extrema.stat_eq]
  intro h
  have h5 := h 5 2 (by decide) (by decide)
  apply Extrema.impossible_extrema
  simpa only [Extrema.frozenCoeff_eq] using h5
