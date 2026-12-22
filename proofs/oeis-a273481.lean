import OMAStatements.S_oeis_a273481

set_option maxHeartbeats 0 in
open OMA.S_oeis_a273481 Finset PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a273481.main := by
  have U : ∀ r t f, stateOf r t = f → stateOf r (t + 1) = fun p => ruleOf r (f p) ((nbrs p).countP f) := fun r t f h => by subst h; rfl
  have sp : ∀ x : ℤ, x < -2 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ 2 < x := by omega
  obtain ⟨a1, a2, b1, b2, b3⟩ :
      (fun p => ruleOf 737 (decide (p = (0, 0))) ((nbrs p).countP fun q => decide (q = (0, 0)))) =
        (fun p : ℤ × ℤ => decide ¬(p.1 = 0 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 ∨ p.2 = 0 ∧ -1 ≤ p.1 ∧ p.1 ≤ 1)) ∧
      (fun p => ruleOf 737 (decide ¬(p.1 = 0 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 ∨ p.2 = 0 ∧ -1 ≤ p.1 ∧ p.1 ≤ 1))
        ((nbrs p).countP fun p => decide ¬(p.1 = 0 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 ∨ p.2 = 0 ∧ -1 ≤ p.1 ∧ p.1 ≤ 1))) = (fun _ => true) ∧
      (fun p => ruleOf 643 (decide (p = (0, 0))) ((nbrs p).countP fun q => decide (q = (0, 0)))) =
        (fun p : ℤ × ℤ => decide ¬(p.1 = 0 ∧ (p.2 = 1 ∨ p.2 = -1) ∨ p.2 = 0 ∧ (p.1 = 1 ∨ p.1 = -1))) ∧
      (fun p => ruleOf 643 (decide ¬(p.1 = 0 ∧ (p.2 = 1 ∨ p.2 = -1) ∨ p.2 = 0 ∧ (p.1 = 1 ∨ p.1 = -1)))
        ((nbrs p).countP fun p => decide ¬(p.1 = 0 ∧ (p.2 = 1 ∨ p.2 = -1) ∨ p.2 = 0 ∧ (p.1 = 1 ∨ p.1 = -1)))) =
        (fun p : ℤ × ℤ => decide ¬(-1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 ∧ ¬(p.1 = 0 ∧ p.2 = 0))) ∧
      (fun p => ruleOf 643 (decide ¬(-1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 ∧ ¬(p.1 = 0 ∧ p.2 = 0)))
        ((nbrs p).countP fun p => decide ¬(-1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 ∧ ¬(p.1 = 0 ∧ p.2 = 0)))) =
        (fun p : ℤ × ℤ => decide ¬(-1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 ∧ ¬(p.1 = 0 ∧ p.2 = 0))) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> funext ⟨x, y⟩ <;> rcases sp x with h|h|h|h|h|h|h <;> rcases sp y with g|g|g|g|g|g|g <;>
      simp (disch := omega) only [nbrs, List.countP_cons, List.countP_nil, Prod.mk.injEq, decide_eq_true, decide_eq_false] <;> decide
  have T : ∀ t, stateOf 737 (t + 2) = (fun _ => true) ∧ stateOf 643 (t + 2) = fun p => decide ¬(-1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 ∧ ¬(p.1 = 0 ∧ p.2 = 0)) := by
    intro t; induction t with
    | zero => exact ⟨(U _ _ _ ((U _ _ _ rfl).trans a1)).trans a2, (U _ _ _ ((U _ _ _ rfl).trans b1)).trans b2⟩
    | succ t ih => exact ⟨(U _ _ _ ih.1).trans (funext fun _ => by simp [ruleOf, nbrs]; decide), (U _ _ _ ih.2).trans b3⟩
  have E : ∀ t, state t = stateOf 737 t := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => funext p; simp only [state, stateOf, ih]; rfl
  have cz (n : ℕ) (hn : 1 < n) : a n = 8 * (1 + (n : ℤ)) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    simp only [a, E, show k + 2 + 1 = k + 1 + 2 by ring, (T _).1]; simp; push_cast; ring
  have K : ∀ t, 2 ≤ t → ((∑ x ∈ range (2 * t + 1), ∑ y ∈ range (2 * t + 1),
      if stateOf 643 t ((x : ℤ) - t, (y : ℤ) - t) then 1 else 0 : ℕ) : ℤ) = (2 * t + 1) ^ 2 - 8 := fun t ht => by
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
    rw [(T s).2]; push_cast
    calc _ = ∑ x ∈ range (2 * (s + 2) + 1), ∑ y ∈ range (2 * (s + 2) + 1), (1 - ((if x = s + 1 then 1 else 0) + (if x = s + 2 then 1 else 0) +
          (if x = s + 3 then 1 else 0)) * ((if y = s + 1 then 1 else 0) + (if y = s + 2 then 1 else 0) + (if y = s + 3 then 1 else 0)) +
          (if x = s + 2 then 1 else 0) * (if y = s + 2 then 1 else 0) : ℤ) :=
        sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [decide_eq_true_eq]; split_ifs <;> omega
      _ = _ := by
        simp [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_ite_eq']
        simp (disch := omega) only [if_pos]
        ring
  have c0 : a 0 = 3 := by decide
  have c1 : a 1 = 21 := by decide
  -- Both windows gain the same number of cells at each stage after the first.
  have recA (n : ℕ) (h : 3 < n) : a n = 2 * a (n-1) - a (n-2) := by
    simp (disch := omega) only [cz, Nat.cast_sub]
    push_cast
    ring
  refine ⟨fun n h => ?_, fun n h => ?_, recA, ?_⟩
  · exact_mod_cast cz n h
  · rw [cz n h, aOf, K _ (by omega), K _ (by omega)]
    push_cast
    ring
  rw [A, eq_mul_inv_iff_mul_eq (by simp),
    show ((1 - X)^2 : ℚ⟦X⟧) = 1 - 2 * X^1 + X^2 by ring]
  ext k
  simp only [mul_sub, mul_add, mul_one, ← map_ofNat (C (R := ℚ)), map_add, map_sub,
    coeff_C_mul, mul_left_comm _ (C _), coeff_mul_X_pow', coeff_X, coeff_C, coeff_mk]
  by_cases h : k < 4
  · interval_cases k <;> simp (disch := decide) [c0, c1, cz] <;> norm_num
  · have hr := recA k (by omega)
    qify at hr
    simp (disch := omega) only [if_pos, if_neg]
    linarith only [hr]
