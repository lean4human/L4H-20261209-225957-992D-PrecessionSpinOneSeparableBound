# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Huynh-Vu–Zaw–Scarani Conjecture 2 on the spin-1 and spin-K/2 precession separable bound

## Original statement

    Prove that for every odd integer $K\ge 7$, the exact separable bound for the precession protocol on a spin-$1$ and spin-$K/2$ pair is
    
    $$
    P_K^{\rm sep}(\{1,K/2\})=\frac12\left[1+2^{-(K-1)}\binom{K-1}{(K-1)/2}\frac{K-1}{K+1}\right].
    $$
    
    Thus every unit pure product state must have score at most this value, and for each such $K$ at least one unit pure product state must attain it.

## Source or original work

    Khoi-Nguyen Huynh-Vu, Lin Htoo Zaw and Valerio Scarani, “Certification of genuine multipartite entanglement in spin ensembles with measurements of total angular momentum,” arXiv:2311.00806v3 (9 November 2026). Section III D, Conjecture 2, Eq. (32), PDF and printed p. 8. The paragraph following the conjecture reports agreement with numerics up to K = 101 and states that Eq. (32) has not been proved in the paper.

## Definitions and assumptions

    Let $K$ be an odd integer with $K\ge 7$. Use units $\hbar=1$ and the usual spin-$j$ Hilbert space $\mathcal H^{(j)}\cong\mathbb C^{2j+1}$, with basis $|j,m\rangle$ for $m=j,j-1,\ldots,-j$. The raising operator satisfies $J_+^{(j)}|j,m\rangle=\sqrt{j(j+1)-m(m+1)}|j,m+1\rangle$, with zero at the top of the ladder. Write $J_-^{(j)}=(J_+^{(j)})^\dagger$, $J_x^{(j)}=(J_+^{(j)}+J_-^{(j)})/2$ and $J_y^{(j)}=(J_+^{(j)}-J_-^{(j)})/(2i)$.
    
    On $\mathcal H^{(1)}\otimes\mathcal H^{(K/2)}$, let $J_\alpha=J_\alpha^{(1)}\otimes I+I\otimes J_\alpha^{(K/2)}$ for $\alpha=x,y$. Define
    
    $$
    J_k=\cos(2\pi k/K)J_x+\sin(2\pi k/K)J_y,\qquad
    Q_K=\frac1K\sum_{k=0}^{K-1}\operatorname{pos}(J_k).
    $$
    
    For a Hermitian operator $H$, the spectral function $\operatorname{pos}(H)$ acts by $1$ on positive eigenvalues, $1/2$ at zero and $0$ on negative eigenvalues.
    
    By the convexity reduction of Eqs. (7) and (10), the bipartite separable bound is the maximum of the score over unit pure product vectors. In the two factors of dimensions $3$ and $K+1$ this is
    $$
    P_K^{\rm sep}(\{1,K/2\})=\max_{\|a\|=\|b\|=1}\langle a\otimes b,Q_K(a\otimes b)\rangle,
    \qquad a\in\mathbb C^3,\quad b\in\mathbb C^{K+1}.
    $$
