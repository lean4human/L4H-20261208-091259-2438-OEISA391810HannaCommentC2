# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hanna’s OEIS A391810 conjecture (C.2) on the coefficient of x⁻¹

## Original statement

    For each positive integer $n$, use the formal Laurent expansion at $x=0$ and define
    $$
    S_n(x)=\sum_{j\in\mathbb Z}x^j(1-x^j)^{n+j},\qquad T(n,k)=[x^{-k}]S_n(x).
    $$
    Prove COMMENT (C.2).
    $$
    T(n,1)=1\qquad\text{for every integer }n\ge1.
    $$

## Source or original work

    Paul D. Hanna, OEIS A391810, revision 39 (3 February 2026), COMMENT (C.2). The entry’s author line is dated 21 December 2025.

## Definitions and assumptions

    The sum is formed coefficientwise in $\mathbb Q((x))$. The index $j$ runs over all integers. Negative powers use Laurent inverses and the $j=0$ summand vanishes for $n\ge1$. For each fixed degree only finitely many summands contribute, and their exponents are bounded below for each row. The published row records the nonpositive coefficients for $0\le k\le B_n$, where $B_n=\left\lfloor\frac{n+1}{2}\right\rfloor^2$. With $y=x^{-1}$, these coefficients agree with $[y^k]P_n(y)$ for all $k\ge0$, where
    $$
    P_n(y)=-1+\sum_{h=1}^{n}y^h(1-y^h)^{n-h}\in\mathbb Z[y].
    $$
    The degree bound $\deg P_n\le B_n$ gives zero coefficients for $k>B_n$.
