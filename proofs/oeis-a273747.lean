import OMAStatements.S_oeis_a273747

set_option maxHeartbeats 0 in
open OMA.S_oeis_a273747 in
theorem OMA.solution : type_of% @OMA.S_oeis_a273747.main := by
  let f (t : ℕ) (x y : ℤ) := decide (x + y ≤ t ∧ x - y ≤ t ∧ y - x ≤ t ∧ -x - y ≤ t)
  have k (t : ℕ) : ∀ x y : ℤ, (x + y + t) % 2 = 0 ∨ f t x y = false → state 918 t x y = f t x y := by
    induction t with
    | zero => intro x y _; simp only [state, f, decide_eq_decide]; omega
    | succ t ih =>
      intro x y h
      have := ih x y
      simp only [state]
      rw [ih (x - 1) y, ih (x + 1) y, ih x (y - 1), ih x (y + 1)]
      · simp only [Bool.toNat, Bool.cond_eq_ite]
        cases hf : f (t + 1) x y <;> split_ifs <;> first | rfl | simp_all [f] <;> omega
      all_goals simp [f] at h ⊢; omega
  have e (t) : state 982 t = state 918 t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      funext x y
      simp [state, ih]
      have := k t x y
      have := k t (x - 1) y
      have := k t (x + 1) y
      have := k t x (y - 1)
      have := k t x (y + 1)
      -- Bit 6 differs: an off center with exactly three on neighbors.
      simp only [Bool.toNat, Bool.cond_eq_ite]
      split_ifs <;> first | rfl | simp_all [f] <;> omega
  simp [a, count, e]
