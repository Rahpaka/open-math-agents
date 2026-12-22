import OMAReductions.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H1_R1
import Mathlib

-- Credit: @Rahpaka

/-!
# A finite two-walk criterion for the lower bound on square-lattice walk counts

Split a walk at its midpoint, translate that point to the origin and reverse
the first half. The two arms must avoid each other after leaving the origin.
H1 asks for the elementary counting comparison. H2 is the substantive
nonintersection estimate for two independent walks of the same length.
Neither hypothesis uses the connective constant.

For fixed n and m, let p = 32m, b = 11m - 32, and f(k) = (c_k / μ^k)^p.
Then f(k) ≥ 1 and n^b f(2k) ≤ f(k)^2 for k ≥ n. The infimum of f on
this tail is positive, so it is at least n^b. This argument needs neither
an attained infimum nor a rate of convergence of the connective constant.
-/

namespace OMA.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H1_R1_H2_R2

open OMA.S_wp_finding_a_function_to_model_n_step_self_avoiding_walks

/-- The straight walk exists, and splitting at the midpoint gives an injection
into ordered pairs of walks whose only common vertex is the starting point. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < walkCount n ∧ walkCount (2 * n) ≤
    Nat.card { w : (Fin n → Fin 4) × (Fin n → Fin 4) //
      Function.Injective (vertex w.1) ∧ Function.Injective (vertex w.2) ∧
      ∀ i j : Fin (n + 1), vertex w.1 i = vertex w.2 j → i = 0 ∧ j = 0 }

/-- A power bound on the fraction of pairs avoiding one another.
All the quantities in this hypothesis are finite natural-number counts. -/
def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    n ^ (11 * m - 32) * (Nat.card { w : (Fin n → Fin 4) × (Fin n → Fin 4) //
      Function.Injective (vertex w.1) ∧ Function.Injective (vertex w.2) ∧
      ∀ i j : Fin (n + 1), vertex w.1 i = vertex w.2 j → i = 0 ∧ j = 0 }) ^ (32 * m) ≤
      (walkCount n ^ (32 * m)) ^ 2

lemma dyadic_lower (f : ℕ → ℝ) (N : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (hl : ∀ k ≥ N, 1 ≤ f k) (hd : ∀ k ≥ N, a * f (2 * k) ≤ (f k)^2) :
    a ≤ f N := by
  let S := {x : ℝ | ∃ k ≥ N, x = f k}
  have ne : S.Nonempty := ⟨f N, N, le_rfl, rfl⟩
  have lb : ∀ x ∈ S, 1 ≤ x := by
    rintro _ ⟨k, hk, rfl⟩
    exact hl k hk
  have pos : 0 < sInf S := lt_of_lt_of_le zero_lt_one (le_csInf ne lb)
  have low (k) (hk : N ≤ k) : sInf S ≤ f k :=
    csInf_le ⟨1, lb⟩ (show f k ∈ S from ⟨k, hk, rfl⟩)
  have hs : Real.sqrt (a * sInf S) ≤ sInf S := by
    apply le_csInf ne
    rintro _ ⟨k, hk, rfl⟩
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one.trans (hl k hk),
      (mul_le_mul_of_nonneg_left (low (2*k) (by omega)) ha).trans (hd k hk)⟩
  have h := (Real.sqrt_le_iff.mp hs).2
  rw [sq] at h
  exact (le_of_mul_le_mul_right h pos).trans (low N le_rfl)

theorem main : H1 → H2 → OMA.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H1_R1.H2 := by
  intro splitPair avoid m hm
  obtain ⟨N, hN⟩ := avoid m hm
  refine ⟨max N 1, ?_⟩
  intro n hn
  let p := 32 * m
  let b := 11 * m - 32
  let S := {x : ℝ | ∃ k : ℕ, 0 < k ∧ x = Real.log (walkCount k : ℝ) / (k : ℝ)}
  let μ := Real.exp (sInf S)
  have hμ : 0 < μ := Real.exp_pos _
  have lower (k : ℕ) (hk : n ≤ k) : μ ^ k ≤ (walkCount k : ℝ) := by
    have hk' : 0 < k := by omega
    have hc : 0 < (walkCount k : ℝ) := by exact_mod_cast (splitPair k).1
    have hb : BddBelow S := by
      refine ⟨0, ?_⟩
      rintro _ ⟨j, hj, rfl⟩
      exact div_nonneg (Real.log_natCast_nonneg _) (by positivity)
    have h := csInf_le hb (show Real.log (walkCount k : ℝ) / (k : ℝ) ∈ S from
      ⟨k, hk', rfl⟩)
    have h' := (le_div_iff₀ (by positivity : (0 : ℝ) < k)).mp h
    rw [mul_comm] at h'
    simpa only [Real.exp_nat_mul, Real.exp_log hc] using Real.exp_le_exp.mpr h'
  let f (k : ℕ) := (walkCount k : ℝ)^p / μ^(p*k)
  change (n : ℝ)^b * μ^(p*n) ≤ (walkCount n : ℝ)^p
  apply (le_div_iff₀ (by positivity : 0 < μ^(p*n))).mp
  apply dyadic_lower f n _ (by positivity)
  · intro k hk
    apply (le_div_iff₀ (by positivity : 0 < μ^(p*k))).mpr
    rw [one_mul, Nat.mul_comm p k, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (lower k hk) p
  · intro k hk
    have hnat : n^b * walkCount (2*k)^p ≤ (walkCount k ^ p)^2 :=
      (Nat.mul_le_mul (Nat.pow_le_pow_left hk b)
        (Nat.pow_le_pow_left (splitPair k).2 p)).trans (hN k (by omega))
    have hreal : (n : ℝ)^b * (walkCount (2*k) : ℝ)^p ≤ ((walkCount k : ℝ)^p)^2 := by
      exact_mod_cast hnat
    dsimp only [f]
    rw [← mul_div_assoc, div_pow, ← pow_mul μ, show p * (2*k) = p*k*2 by ring]
    exact div_le_div_of_nonneg_right hreal (by positivity : 0 ≤ μ ^ (p*k*2))

end OMA.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H1_R1_H2_R2
