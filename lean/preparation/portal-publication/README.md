# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Cigler’s Conjecture 3.2 on Hankel series of weighted central trinomial coefficients

## Original statement

    For each $m\ge0$, does there exist a polynomial $U_m(x,t,s)\in\mathbb Q(t,s)[x]$ such that
    $$
    D_m(x,t,s)=\frac{U_m(x,t,s)}{\displaystyle\prod_{j=0}^{\lfloor m/2\rfloor}
     A_{0,m-2j}(s^jx,t,s)^{1+j(m-j)}}
    $$
    and, for each $m>0$, its degree is exactly
    $$
    \deg_x U_m=\binom m3+\binom{m-1}2+m+1=\frac{m^3-m+12}{6}\,?
    $$
    The quotient is taken in $\mathbb Q(t,s)[[x]]$. The prescribed denominator has constant coefficient $1$ and degree $(m^3+5m+6)/6$. The identity fixes $U_m(0,t,s)=1$. At $m=0$ it gives $D_0=1/(1-x)$ and $U_0=1$.

## Source or original work

    Johann Cigler, Some remarks and conjectures about Hankel determinants of polynomials which are related to Motzkin paths, arXiv:2204.09910v4 (2022), DOI 10.48550/arXiv.2204.09910. §3.2, p. 13, Conjecture 3.2, equation (3.14) and the exact numerator degree below it.

## Definitions and assumptions

    Let $m,n$ be nonnegative integers, and take $t,s$ to be independent indeterminates over $\mathbb Q$. Write $T_n(t,s)$ for the weight sum of all lattice paths from $(0,0)$ to $(n,0)$, allowing any integer height. The steps $(1,1),(1,-1),(1,0)$ have weights $1,s,t$, respectively, and each path has the product of its step weights. Equation (3.11) gives
    $$
    T_n(t,s)=\sum_{j=0}^{\lfloor n/2\rfloor}\binom n{2j}\binom{2j}j t^{n-2j}s^j
    =[z^n](1+tz+sz^2)^n.
    $$
    In (3.12), $T_n(1,1)=[z^n](1+z+z^2)^n$ is the central trinomial coefficient. For $n>0$ let
    $$
    d_m(n,t,s)=\det\bigl(T_{m+i+j}(t,s)\bigr)_{0\le i,j<n}.
    $$
    Use $d_m(0,t,s)=1$ for $m>0$ and $d_0(0,t,s)=1/2$. The unshifted evaluation is $d_0(n,t,s)=2^{n-1}s^{\binom n2}$, including the stated value at $n=0$. The two expressions in (3.13) are
    $$
    D_m(x,t,s)=\sum_{n\ge0}\frac{d_m(n,t,s)}{2d_0(n,t,s)}x^n
    =\sum_{n\ge0}\frac{d_m(n,t,s)}{2^n s^{\binom n2}}x^n.
    $$
    Let $\alpha,\beta$ be the roots of $z^2-tz+s$. Put $L_r(t,s)=\alpha^r+\beta^r$, equivalently $L_0=2$, $L_1=t$, and $L_{r+2}=tL_{r+1}-sL_r$. The factors from (3.9) at $k=0$ are
    $$
    A_{0,0}(y,t,s)=1-y,\qquad
    A_{0,r}(y,t,s)=(1-\alpha^r y)(1-\beta^r y)=1-L_r(t,s)y+s^r y^2\quad(r>0).
    $$
