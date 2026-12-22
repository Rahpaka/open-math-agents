import OMAStatements.S_oeis_a270006
import Mathlib

open OMA.S_oeis_a270006 PowerSeries

/-- If all five cells of a neighbourhood are in the blinking state, so is the centre one step later. -/
theorem OMA.a270006_step (t : ℕ) (i j : ℤ)
    (h0 : cell 5 t i j = decide (t % 2 = 1)) (h1 : cell 5 t (i + 1) j = decide (t % 2 = 1))
    (h2 : cell 5 t (i - 1) j = decide (t % 2 = 1)) (h3 : cell 5 t i (j + 1) = decide (t % 2 = 1))
    (h4 : cell 5 t i (j - 1) = decide (t % 2 = 1)) :
    cell 5 (t + 1) i j = decide ((t + 1) % 2 = 1) := by
  show Nat.testBit 5 ((cell 5 t i j).toNat + 2 * ((cell 5 t (i + 1) j).toNat +
      (cell 5 t (i - 1) j).toNat + (cell 5 t i (j + 1)).toNat + (cell 5 t i (j - 1)).toNat)) = _
  rw [h0, h1, h2, h3, h4]
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · rw [show (t + 1) % 2 = 1 by omega, h]; decide
  · rw [show (t + 1) % 2 = 0 by omega, h]; decide

/-- Outside the light cone the cells are in the background state, which blinks. -/
theorem OMA.a270006_bg : ∀ t : ℕ, ∀ i j : ℤ,
    ((t : ℤ) < i + j ∨ (t : ℤ) < i - j ∨ (t : ℤ) < -i + j ∨ (t : ℤ) < -i - j) →
    cell 5 t i j = decide (t % 2 = 1) := by
  intro t
  induction t with
  | zero =>
    intro i j h
    show decide (i = 0 ∧ j = 0) = decide (0 % 2 = 1)
    have h' : ¬ (i = 0 ∧ j = 0) := by omega
    rw [decide_eq_false h']
    decide
  | succ t ih =>
    intro i j h
    push_cast at h
    exact OMA.a270006_step t i j (ih i j (by omega)) (ih (i + 1) j (by omega)) (ih (i - 1) j (by omega))
      (ih i (j + 1) (by omega)) (ih i (j - 1) (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- From step 2 on, the whole plane blinks. -/
theorem OMA.a270006_unif : ∀ t : ℕ, 2 ≤ t → ∀ i j : ℤ, cell 5 t i j = decide (t % 2 = 1) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro i j
    by_cases hout : ((2 : ℕ) : ℤ) < i + j ∨ ((2 : ℕ) : ℤ) < i - j ∨ ((2 : ℕ) : ℤ) < -i + j ∨ ((2 : ℕ) : ℤ) < -i - j
    · exact OMA.a270006_bg 2 i j hout
    · have hi1 : -2 ≤ i := by omega
      have hi2 : i ≤ 2 := by omega
      have hj1 : -2 ≤ j := by omega
      have hj2 : j ≤ 2 := by omega
      interval_cases i <;> interval_cases j <;> decide
  | succ t ht ih =>
    intro i j
    exact OMA.a270006_step t i j (ih i j) (ih (i + 1) j) (ih (i - 1) j) (ih i (j + 1)) (ih i (j - 1))

theorem OMA.a270006_cnt (t : ℕ) (ht : 2 ≤ t) :
    onCount 5 t = if t % 2 = 1 then (2 * t + 1) ^ 2 else 0 := by
  unfold onCount
  simp only [OMA.a270006_unif t ht]
  by_cases h : t % 2 = 1
  · simp [h, pow_two]
  · simp [h]

theorem OMA.a270006_cntq (t : ℕ) (ht : 2 ≤ t) :
    (onCount 5 t : ℚ) = (2 * (t : ℚ) ^ 2 + 2 * (t : ℚ) + (1 / 2)) + (-1 : ℚ) ^ t * (-2 * (t : ℚ) ^ 2 - 2 * (t : ℚ) - (1 / 2)) := by
  rw [OMA.a270006_cnt t ht]
  rcases Nat.even_or_odd t with he | ho
  · rw [if_neg (by have := Nat.even_iff.mp he; omega), Even.neg_one_pow he]; push_cast; ring
  · rw [if_pos (Nat.odd_iff.mp ho), Odd.neg_one_pow ho]; push_cast; ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.a270006_c0 : onCount 5 0 = 1 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.a270006_c1 : onCount 5 1 = 8 := by decide

theorem OMA.a270006_c2 : onCount 5 2 = 0 := by
  rw [OMA.a270006_cnt 2 (by norm_num)]
  norm_num

theorem OMA.a270006_cf (n : ℕ) (hn : 2 ≤ n) :
    (a n : ℚ) = (2 * (n : ℚ) ^ 2 + 2 * (n : ℚ) + (1 / 2)) + (-1 : ℚ) ^ n * (-2 * (n : ℚ) ^ 2 - 2 * (n : ℚ) - (1 / 2)) := by
  unfold a
  push_cast
  rw [OMA.a270006_cntq n hn]

theorem OMA.a270006_v0 : a 0 = 1 := by
  unfold a
  rw [OMA.a270006_c0]
  norm_num

theorem OMA.a270006_v1 : a 1 = 8 := by
  unfold a
  rw [OMA.a270006_c1]
  norm_num

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a270006.main := by
  -- After the two exceptional stages the parity subsequences are quadratic.
  have recA (n : ℕ) (hn : 8 ≤ n) :
      (a n : ℚ) = 3 * a (n - 2) - 3 * a (n - 4) + a (n - 6) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    simp (disch := omega) only [Nat.add_sub_assoc, OMA.a270006_cf]
    norm_num
    push_cast
    ring
  refine ⟨?_, ?_, ?_, recA, ?_⟩
  · intro n hn
    rw [OMA.a270006_cf n hn]
    ring
  · intro n hn he
    rw [OMA.a270006_cf n hn, he.neg_one_pow]
    ring
  · intro n hn ho
    rw [OMA.a270006_cf n hn, ho.neg_one_pow]
    ring
  · have hD : ((1 - X) ^ 3 * (1 + X) ^ 3 : ℚ⟦X⟧) =
        1 - C 3 * X ^ 2 + C 3 * X ^ 4 - X ^ 6 := by
      simp only [map_ofNat]; ring
    have hN : (1 + 8 * X - 3 * X ^ 2 + 25 * X ^ 3 + 3 * X ^ 4 - 2 * X ^ 5 - X ^ 6 + X ^ 7 : ℚ⟦X⟧) =
        1 + C 8 * X ^ 1 - C 3 * X ^ 2 + C 25 * X ^ 3 + C 3 * X ^ 4 - C 2 * X ^ 5 - X ^ 6 + X ^ 7 := by
      simp only [map_ofNat, pow_one]
    -- Source: https://github.com/lefttosolve2/open-math-agents/blob/db2ee8198b73369ddd1a53cc1747ab686525ed93/proofs/oeis-a270934.lean (coeff_term)
    have term (f : ℕ → ℚ) (c : ℚ) (k n : ℕ) :
        coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
      rw [← mul_assoc, mul_comm (mk f) (C c), mul_assoc, coeff_C_mul, coeff_mul_X_pow']
      split_ifs <;> simp [coeff_mk]
    rw [hD, hN]
    ext n
    simp only [mul_add, mul_sub, mul_one, map_add, map_sub, term, coeff_C,
      coeff_mul_X_pow', coeff_mk, coeff_one, coeff_X_pow]
    by_cases h : n < 8
    · interval_cases n <;>
        simp (disch := decide) [OMA.a270006_v0, OMA.a270006_v1, OMA.a270006_cf] <;> norm_num
    · simp (disch := omega) only [if_pos, if_neg]
      linarith only [recA n (by omega)]
