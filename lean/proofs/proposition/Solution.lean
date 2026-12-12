import Target

open Finset

private theorem bucket (n a : ℕ) (b : ℤ) (hn : 0 < n) :
    (∑ k ∈ Icc 1 n, if a.gcd n = k then b else 0) = b := by
  have hg : a.gcd n ∈ Icc 1 n := mem_Icc.mpr
    ⟨Nat.gcd_pos_of_pos_right _ hn, Nat.gcd_le_right _ hn⟩
  classical
  rw [sum_eq_single (a.gcd n)]
  · simp
  · intro k _ hne
    simp [Ne.symm hne]
  · exact fun h => (h hg).elim

private theorem square_sum (n : ℕ) :
    6 * (∑ i ∈ Icc 1 n, (i : ℤ) ^ 2) = (n : ℤ) * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [hi, sum_insert (by simp)]
    push_cast
    linarith [show
      (n + 1 : ℤ) * (n + 1 + 1) * (2 * (n + 1) + 1) =
        (n : ℤ) * (n + 1) * (2 * n + 1) + 6 * (n + 1) ^ 2 by ring]

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  cases n with
  | zero => decide
  | succ n =>
    let s := Icc 1 (n + 1)
    change (∑ k ∈ s, ∑ z ∈ s, ∑ y ∈ s, ∑ x ∈ s,
      if Nat.gcd (a373561Summand x y z).natAbs (n + 1) = k then
        a373561Summand x y z else 0) = _
    calc
      _ = ∑ z ∈ s, ∑ y ∈ s, ∑ x ∈ s, a373561Summand x y z := by
        rw [sum_comm]
        apply sum_congr rfl
        intro z _
        rw [sum_comm]
        apply sum_congr rfl
        intro y _
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        exact bucket _ _ _ (by omega)
      _ = ((n + 1 : ℕ) : ℤ) ^ 2 * ∑ x ∈ s, (x : ℤ) ^ 2 := by
        simp only [a373561Summand, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
        have hs : s.card = n + 1 := by simp [s]
        rw [hs]
        simp only [← mul_sum]
        ring
      _ = _ := by
        have hs := square_sum (n + 1)
        change 6 * (∑ i ∈ s, (i : ℤ) ^ 2) = _ at hs
        have he :
            ((n + 1 : ℕ) : ℤ) ^ 3 * (((n + 1 : ℕ) : ℤ) + 1) *
              (2 * (((n + 1 : ℕ) : ℤ)) + 1) =
            (((n + 1 : ℕ) : ℤ) ^ 2 * ∑ i ∈ s, (i : ℤ) ^ 2) * 6 := by
          linear_combination -(((n + 1 : ℕ) : ℤ) ^ 2) * hs
        rw [he]
        omega
