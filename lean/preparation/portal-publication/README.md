# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Froese–George Question 1 on path-cover rank sequences

## Original statement

    Let $P$ be a finite partially ordered set with least element $\hat{0}$. For each $p\in P$, let $\gamma(p)$ be the set of saturated paths from $\hat{0}$ to $p$, including the length-zero path at $\hat{0}$. A path cover is represented by a family $A=(A_p)_{p\in P}$, where each $A_p$ is a partition of $\gamma(p)$. The family is compatible if, for each cover relation $u\lessdot v$ in $P$, extending every path in any one block of $A_u$ along that edge gives paths that all lie in a single block of $A_v$. The compatible families form the path-cover lattice, ordered by componentwise refinement from coarser to finer partitions.
    
    Write $|A_p|$ for the number of blocks in $A_p$. The rank of $A$ and the height of the lattice are
    $$
    \rho(A)=\sum_{p\in P}(|A_p|-1),\qquad H=\sum_{p\in P}(|\gamma(p)|-1).
    $$
    For each $0\le k\le H$, let $r_k$ be the number of compatible families of rank $k$.
    
    Is it true that for every such $P$ at least one of the following holds?
    
    - The sequence is log-concave. For every integer $0<k<H$, $r_{k-1}r_{k+1}\le r_k^2$.
    - The sequence is unimodal. There is an integer $0\le m\le H$ such that $r_i\le r_j$ whenever $0\le i\le j\le m$, and $r_i\ge r_j$ whenever $m\le i\le j\le H$.

## Source or original work

    Matteus Froese and Ian George, Path Covering Spaces of Posets, arXiv:2610.20890v1 (2026), DOI 10.48550/arXiv.2610.20890. §4, Question 1, printed p. 23 (PDF p. 23). The path partition model and grading are given by Definition 2, Theorem 2 and Corollary 1.

## Definitions and assumptions

    The base poset is finite and has a least element. Paths follow cover edges in the Hasse diagram.
