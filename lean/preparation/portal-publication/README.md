# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Granvik’s conjecture on the quadruple sum grouped by greatest common divisor in OEIS A373561

## Original statement

    For a nonnegative integer $n$, let $a(n)=\frac{n^3(n+1)(2n+1)}{6}$ be the term of OEIS A373561 at index $n$, and set $f(x,y,z)=x^2+y^2-z^2$. Prove that for all such $n$,
    
    $$\sum_{k=1}^{n}\sum_{z=1}^{n}\sum_{y=1}^{n}\sum_{x=1}^{n}\bigl[\gcd(\lvert f(x,y,z)\rvert,n)=k\bigr]\,f(x,y,z)=a(n).$$

## Source or original work

    Mats Granvik, The On-Line Encyclopedia of Integer Sequences, A373561 (10 June 2024), FORMULA, the line marked “Conjecture.”

## Definitions and assumptions

    The summand $f(x,y,z)$ is an integer and may be negative or zero. The bracket $[P]$ is $1$ if $P$ holds and $0$ otherwise. Each index ranges from $1$ through $n$, inclusive. At $n=0$ the sums are empty and equal $0$. For $n>0$ the convention gives $\gcd(0,n)=n$.
