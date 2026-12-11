# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Coefficientwise least and greatest unicyclic graphs for connected zero forcing

## Original statement

    Fix positive integers $n$ and $p$. Let $\mathcal U_{n,p}$ be the class of finite connected simple undirected graphs with exactly one cycle, $n$ vertices, and $p$ pendant vertices. Do there exist $U_{\min},U_{\max}\in\mathcal U_{n,p}$ such that
    $$
    Z_C(U_{\min},k)\le Z_C(U,k)\le Z_C(U_{\max},k)
    \qquad\text{for every }U\in\mathcal U_{n,p}\text{ and every integer }k\ge 0?
    $$
    
    An empty class has no such pair. Is nonemptiness sufficient for the pair to exist for every positive choice of $n$ and $p$?

## Source or original work

    Sanjay Mukherjee and Papi Ray, On the connected zero forcing polynomial of finite trees, arXiv 2611.10985v1, 2026. Section Five, Problem Five dot Two, second sentence, printed and PDF page twenty-one.

## Definitions and assumptions

    A pendant vertex has degree one. Start with a vertex set $S$ colored. A colored vertex with exactly one uncolored neighbor can color that neighbor. The set $S$ is a connected zero forcing set if it induces a connected subgraph and a sequence of these steps colors every vertex.
    
    For an $n$-vertex graph $G$, let $Z_C(G,k)$ count the connected zero forcing sets of size $k$. These counts are the coefficients of $Z_C^G(x)=\sum_{k=0}^{n} Z_C(G,k)x^k$, with all coefficients above degree $n$ equal to zero.
