import Mathlib

open scoped BigOperators
open Finset

/-- The signed summand in Granvik's OEIS A373561 conjecture. -/
def a373561Summand (x y z : ℕ) : ℤ := (x : ℤ) ^ 2 + (y : ℤ) ^ 2 - (z : ℤ) ^ 2

def wishpool_target_prop : Prop :=
  ∀ n : ℕ,
    (∑ k ∈ Icc 1 n, ∑ z ∈ Icc 1 n, ∑ y ∈ Icc 1 n, ∑ x ∈ Icc 1 n,
      if Nat.gcd (a373561Summand x y z).natAbs n = k then a373561Summand x y z else 0) =
      (n : ℤ) ^ 3 * (n + 1) * (2 * n + 1) / 6
