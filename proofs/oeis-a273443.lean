import OMAStatements.S_oeis_a273443

namespace OMA.S_oeis_a273443
open PowerSeries

-- Evaluate the rule only after the neighborhood indicators have been fixed.
lemma flag (p : Prop) [Decidable p] : decide p = if p then true else false := by
  split <;> simp [*]

set_option maxHeartbeats 5000000 in
theorem s4 (t) (h : 3 < t) (x y : ℤ) : state t x y = decide ¬(x = 0 ∧ y = 0) := by
  induction t, h using Nat.le_induction generalizing x y with
  | base =>
    have s1 (x y : ℤ) : state 1 x y = decide ¬(x = 0 ∧ -1 ≤ y ∧ y ≤ 1 ∨ y = 0 ∧ -1 ≤ x ∧ x ≤ 1) := by
      rw [state, flag]
      simp only [state, Bool.toNat, Bool.cond_eq_ite, decide_eq_true_eq]
      split_ifs <;> first | rfl | omega
    have s2 (x y : ℤ) : state 2 x y = decide ¬((x = 1 ∨ x = -1) ∧ (y = 1 ∨ y = -1)) := by
      rw [state, flag]
      simp only [s1, Bool.toNat, Bool.cond_eq_ite, decide_eq_true_eq]
      split_ifs <;> first | rfl | omega
    have s3 (x y : ℤ) : state 3 x y = decide (¬(-1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1) ∨ x = 0 ∧ y = 0) := by
      rw [state, flag]
      simp only [s2, Bool.toNat, Bool.cond_eq_ite, decide_eq_true_eq]
      split_ifs <;> first | rfl | omega
    rw [state, flag]
    simp only [s3, Bool.toNat, Bool.cond_eq_ite, decide_eq_true_eq]
    split_ifs <;> first | rfl | omega
  | succ t _ ih =>
    rw [state, flag]
    simp only [ih, Bool.toNat, Bool.cond_eq_ite, decide_eq_true_eq]
    split_ifs <;> first | rfl | omega

theorem C (t) (h : 3 < t) : on t = 4 * t * (1 + t) := by
  rw [on]; convert Finset.card_erase_of_mem (s := .range (2*t+1) ×ˢ .range (2*t+1)) (a := (t,t)) (by simp; omega) using 2
  · ext ⟨a, b⟩; simp [s4 t h]; omega
  · simp; ring_nf; omega

theorem R (n) (h : 6 < n) : (on n : ℤ) = 3 * on (n - 1) - 3 * on (n - 2) + on (n - 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
  simp (disch := omega) [C]; ring

theorem gf : mk (fun n => (on n : ℤ)) * (1 - X) ^ 3 =
    (1 + X + 12 * X ^ 2 - 11 * X ^ 3 + 16 * X ^ 4 - 18 * X ^ 5 + 7 * X ^ 6 : PowerSeries ℤ) := by
  rw [show (1 - X) ^ 3 = (1 - 3 • X ^ 1 + 3 • X ^ 2 - X ^ 3 : ℤ⟦X⟧) by ring, show (1 + X + 12 * X ^ 2 - 11 * X ^ 3 + 16 * X ^ 4 - 18 * X ^ 5 + 7 * X ^ 6 : ℤ⟦X⟧) = 1 + X ^ 1 + 12 • X ^ 2 - 11 • X ^ 3 + 16 • X ^ 4 - 18 • X ^ 5 + 7 • X ^ 6 by ring]
  ext n
  have : on 0 = 1 ∧ on 1 = 4 ∧ on 2 = 21 ∧ on 3 = 41 := by decide +kernel
  simp only [mul_sub, mul_add, mul_one, mul_smul_comm, map_sub, map_add, map_nsmul, coeff_mul_X_pow', coeff_mk, coeff_one, coeff_X_pow]
  rcases n with _|_|_|_|_|_|_|n <;> simp (disch := omega) [this, C]; ring

end OMA.S_oeis_a273443

theorem OMA.solution : type_of% @OMA.S_oeis_a273443.main :=
  ⟨OMA.S_oeis_a273443.C, OMA.S_oeis_a273443.R, OMA.S_oeis_a273443.gf⟩
