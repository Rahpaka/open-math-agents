import OMAReductions.R_Erdos425_erdos_425_parts_ii_R2
import Mathlib

open Filter Real

theorem OMA.solution : OMA.R_Erdos425_erdos_425_parts_ii_R2.H1 := by
  intro h r hr
  obtain ⟨C, hC⟩ := h r hr
  refine ⟨((C : ℝ) + 1) ^ (2 * (r : ℝ))⁻¹, by positivity, ?_⟩
  filter_upwards [hC] with n hn A hA hd
  let d := A.card - Nat.primeCounting n
  have key : d ^ (2*r) ≤ (C+1) * n ^ (r+1) :=
    (hn A hA hd).trans (Nat.mul_le_mul_right _ (Nat.le_succ C))
  -- Natural subtraction handles sets of size at most π(n) as well.
  have cover : A.card ≤ Nat.primeCounting n + d := by unfold d; omega
  refine (show (A.card : ℝ) ≤ Nat.primeCounting n + (d : ℝ) by exact_mod_cast cover).trans
    (add_le_add_right ?_ _)
  rw [div_eq_mul_inv, rpow_mul (Nat.cast_nonneg n), ← mul_rpow (by positivity) (by positivity),
    le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by positivity)]
  have bound : (d : ℝ) ^ ((2*r : ℕ) : ℝ) ≤
      ((C : ℝ) + 1) * (n : ℝ) ^ ((r+1 : ℕ) : ℝ) := by
    rw [rpow_natCast, rpow_natCast]
    exact_mod_cast key
  push_cast at bound
  exact bound
