import Mathlib

def wishpool_target_prop : Prop := by
  classical
  let isUnicyclic := fun {n : ℕ} (G : SimpleGraph (Fin n)) =>
    G.Connected ∧
      ∃ (a : Fin n) (cycleWalk : G.Walk a a), cycleWalk.IsCycle ∧
        ∀ (b : Fin n) (otherWalk : G.Walk b b),
          otherWalk.IsCycle → otherWalk.edgeSet = cycleWalk.edgeSet
  let inClass := fun {n : ℕ} (p : ℕ) (G : SimpleGraph (Fin n)) =>
    isUnicyclic G ∧
      (Finset.univ.filter fun v : Fin n =>
        (Finset.univ.filter fun w : Fin n => G.Adj v w).card = 1).card = p
  let zeroForces := fun {n : ℕ} (G : SimpleGraph (Fin n)) (S : Set (Fin n)) =>
    ∀ B : Set (Fin n), S ⊆ B →
      (∀ u v : Fin n, u ∈ B → G.Adj u v →
        (∀ w : Fin n, G.Adj u w → w ≠ v → w ∈ B) → v ∈ B) →
      ∀ v : Fin n, v ∈ B
  let coefficient := fun {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) =>
    (Finset.univ.filter fun S : Finset (Fin n) =>
      S.card = k ∧ (G.induce (S : Set (Fin n))).Connected ∧
        zeroForces G (S : Set (Fin n))).card
  exact ∀ n p : ℕ, 0 < n → 0 < p →
    ((∃ Gmin Gmax : SimpleGraph (Fin n),
      inClass p Gmin ∧ inClass p Gmax ∧
        ∀ G : SimpleGraph (Fin n), inClass p G → ∀ k : ℕ,
          coefficient Gmin k ≤ coefficient G k ∧
            coefficient G k ≤ coefficient Gmax k) ↔
      ∃ G : SimpleGraph (Fin n), inClass p G)
