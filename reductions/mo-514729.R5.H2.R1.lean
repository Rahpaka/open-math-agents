import OMAReductions.R_mo_514729_R5

/-!
# Integer tests for Bernoulli entropy curvature

At bias t/d let w d t n i count paths with multiplicity t on a left branch
and d-t on a right branch. The probability at i is this count divided by
M = d^(n+1). For the integer product P(t) of each count raised to itself,
log P(t) = M (log M - H(t/d)). In particular P(t)^2 ≤ P(t-1) P(t+1)
is exactly the entropy midpoint test. Any interval of positive curvature
would violate such a test on a sufficiently fine grid.

Both remaining statements use only natural numbers, including the test
for an outcome reached by more than two paths at equal bias.
-/

-- Reduction mo-514729.R5.H2.R1 of step mo-514729.R5.H2
-- Credit: @Rahpaka

namespace OMA.R_mo_514729_R5_H2_R1

open OMA.S_mo_514729 Set Filter
open scoped BigOperators Topology ContDiff

/-- On average at most one occurrence of the less likely branch. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, StrictMono a → a 0 = 2 →
  ∀ w : ℕ → ℕ → ℕ → ℕ → ℕ,
    (∀ d t i, w d t 0 i = if i = 0 then t else if i = 1 then d-t else 0) →
    (∀ d t j i, w d t (j+1) i =
      t * (if i < a j then w d t j i else 0) +
      (d-t) * (if a (j+1) - a j ≤ i ∧ i < a (j+1) then w d t j (i-(a (j+1)-a j)) else 0)) →
    ∀ n, (∃ i < a n, 2 < w 2 1 n i) →
    ∀ d t : ℕ, 0 < t → t < d → (n+1) * min t (d-t) ≤ d →
    let P := fun u => ∏ i ∈ Finset.range (a n), w d u n i ^ w d u n i
    P t ^ 2 ≤ P (t-1) * P (t+1)

/-- The central regime, with more than one expected minority occurrence. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, StrictMono a → a 0 = 2 →
  ∀ w : ℕ → ℕ → ℕ → ℕ → ℕ,
    (∀ d t i, w d t 0 i = if i = 0 then t else if i = 1 then d-t else 0) →
    (∀ d t j i, w d t (j+1) i =
      t * (if i < a j then w d t j i else 0) +
      (d-t) * (if a (j+1) - a j ≤ i ∧ i < a (j+1) then w d t j (i-(a (j+1)-a j)) else 0)) →
    ∀ n, (∃ i < a n, 2 < w 2 1 n i) →
    ∀ d t : ℕ, 0 < t → t < d → d < (n+1) * min t (d-t) →
    let P := fun u => ∏ i ∈ Finset.range (a n), w d u n i ^ w d u n i
    P t ^ 2 ≤ P (t-1) * P (t+1)

/-- A positive second derivative persists on an interval and forces a
strict inequality on three consecutive grid points in that interval. -/
lemma grid_curvature (f : ℝ → ℝ)
    (h : ∀ p ∈ Ioo (0:ℝ) 1, ContDiffAt ℝ 2 f p)
    (hgrid : ∀ d t : ℕ, 0 < t → t < d →
      f (((t-1:ℕ):ℝ)/d) + f (((t+1:ℕ):ℝ)/d) ≤ 2 * f ((t:ℝ)/d)) :
    ∀ p ∈ Ioo (0:ℝ) 1, deriv (deriv f) p ≤ 0 := by
  intro p hp
  by_contra! hpos
  have hc : ContinuousAt (deriv (deriv f)) p :=
    (((h p hp).derivWithin (m:=1) (by norm_num)).derivWithin (m:=0) (by norm_num)).continuousAt
  have hn : Ioo (0:ℝ) 1 ∩ {x | 0 < deriv (deriv f) x} ∈ 𝓝 p :=
    inter_mem (isOpen_Ioo.mem_nhds hp) (hc (isOpen_Ioi.mem_nhds hpos))
  obtain ⟨l,u,hp',sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
  have cv : StrictConvexOn ℝ (Ioo l u) f :=
    strictConvexOn_of_deriv2_pos' (convex_Ioo l u)
      (fun x hx => (h x (sub hx).1).continuousAt.continuousWithinAt)
      (fun x hx => (sub hx).2)
  have hlu : 0 < u-l := sub_pos.mpr (hp'.1.trans hp'.2)
  obtain ⟨d, hd⟩ := exists_nat_gt (3 / (u-l))
  have hd0 : (0:ℝ) < d := lt_trans (by positivity) hd
  have wide := (div_lt_iff₀ hlu).mp hd
  have hl : 0 ≤ l := by
    by_contra! hl'
    exact (lt_irrefl (0:ℝ)) (sub (show (0:ℝ) ∈ Ioo l u from ⟨hl', hp.1.trans hp'.2⟩)).1.1
  let b := ⌊l * d⌋₊
  have blo : (b:ℝ) ≤ l * d := Nat.floor_le (mul_nonneg hl hd0.le)
  have bhi : l * d < (b:ℝ) + 1 := Nat.lt_floor_add_one _
  have left : ((b:ℝ)+1)/d ∈ Ioo l u := by
    exact ⟨(lt_div_iff₀ hd0).mpr bhi, (div_lt_iff₀ hd0).mpr (by nlinarith)⟩
  have right : ((b:ℝ)+3)/d ∈ Ioo l u := by
    exact ⟨(lt_div_iff₀ hd0).mpr (by linarith), (div_lt_iff₀ hd0).mpr (by nlinarith)⟩
  have hbd : (b:ℝ) + 3 < d := by
    have := (div_lt_iff₀ hd0).mp (sub right).1.2
    linarith
  have hb : b + 3 < d := by exact_mod_cast hbd
  have hne : ((b:ℝ)+1)/d ≠ ((b:ℝ)+3)/d :=
    ne_of_lt (div_lt_div_of_pos_right (by linarith) hd0)
  have strict := @cv.2 _ left _ right hne (1/2) (1/2)
    (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at strict
  rw [show (1:ℝ)/2 * (((b:ℝ)+1)/d) + 1/2 * (((b:ℝ)+3)/d) =
    ((b:ℝ)+2)/d by ring] at strict
  have weak := hgrid d (b+2) (by omega) (by omega)
  rw [show b+2-1=b+1 by omega, show b+2+1=b+3 by omega] at weak
  push_cast at weak
  linarith

lemma mass_total (a : ℕ → ℕ) (ha : StrictMono a) (h0 : a 0 = 2) (n : ℕ) (p : ℝ) :
    ∑ i ∈ Finset.range (a n), mass a p n i = 1 := by
  induction n with
  | zero => simp [h0, Finset.sum_range_succ, mass]
  | succ n ih =>
    let s := a (n+1) - a n
    have size : a (n+1) = s + a n := (Nat.sub_add_cancel (ha.monotone (Nat.le_succ n))).symm
    have left : (∑ i ∈ Finset.range (a (n+1)), if i < a n then mass a p n i else 0) = 1 := by
      rw [show a (n+1) = a n + s by omega, Finset.sum_range_add]
      rw [Finset.sum_ite_of_true (fun i hi => Finset.mem_range.mp hi), ih]
      simp
    have right : (∑ i ∈ Finset.range (a (n+1)),
        if s ≤ i ∧ i < a (n+1) then mass a p n (i-s) else 0) = 1 := by
      rw [size, Finset.sum_range_add]
      rw [Finset.sum_ite_of_false (fun i hi => by have := Finset.mem_range.mp hi; omega)]
      rw [Finset.sum_ite_of_true (fun i hi => by have := Finset.mem_range.mp hi; omega)]
      simpa using ih
    simp only [mass, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [left, right]
    ring

lemma scale_counts (a : ℕ → ℕ) (w : ℕ → ℕ → ℕ → ℕ → ℕ)
    (base : ∀ d t i, w d t 0 i = if i = 0 then t else if i = 1 then d-t else 0)
    (step : ∀ d t j i, w d t (j+1) i =
      t * (if i < a j then w d t j i else 0) +
      (d-t) * (if a (j+1) - a j ≤ i ∧ i < a (j+1) then w d t j (i-(a (j+1)-a j)) else 0))
    {d t : ℕ} (hd : 0 < d) (ht : t ≤ d) (n i : ℕ) :
    (w d t n i : ℝ) = (d:ℝ)^(n+1) * mass a ((t:ℝ)/d) n i := by
  have hd' : (d:ℝ) ≠ 0 := by positivity
  induction n generalizing i with
  | zero =>
    rw [base, mass]
    simp only [Nat.cast_ite, Nat.cast_sub ht, Nat.cast_zero]
    split_ifs <;> field_simp <;> ring
  | succ n ih =>
    rw [step, mass]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ite, Nat.cast_sub ht, Nat.cast_zero, ih]
    rw [pow_succ _ (n+1)]
    split_ifs <;> field_simp <;> ring

lemma count_pow_pos (k : ℕ) : 0 < (k:ℝ)^k := by
  by_cases h : k = 0
  · simp [h]
  · positivity

/-- Empty atoms contribute the factor 0^0 = 1. -/
lemma log_count_product (a : ℕ → ℕ) (ha : StrictMono a) (h0 : a 0 = 2)
    (n : ℕ) (p M : ℝ) (hM : 0 < M) (z : ℕ → ℕ)
    (hz : ∀ i, (z i : ℝ) = M * mass a p n i) :
    Real.log ((∏ i ∈ Finset.range (a n), z i ^ z i : ℕ) : ℝ) =
      M * (Real.log M - entropy a n p) := by
  rw [Nat.cast_prod]
  simp only [Nat.cast_pow]
  rw [Real.log_prod (fun i _ => (count_pow_pos (z i)).ne')]
  have total : Real.log M = ∑ i ∈ Finset.range (a n), mass a p n i * Real.log M := by
    rw [← Finset.sum_mul, mass_total a ha h0, one_mul]
  unfold entropy
  rw [sub_neg_eq_add, total, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_pow, hz]
  by_cases h : mass a p n i = 0
  · simp [h]
  · rw [Real.log_mul hM.ne' h]
    ring

theorem main : H1 → H2 → OMA.R_mo_514729_R5.H2 := by
  intro hedge hbulk a ha h0 n hmany
  let w : ℕ → ℕ → ℕ → ℕ → ℕ := fun d t =>
    Nat.rec (motive := fun _ => ℕ → ℕ)
      (fun i => if i = 0 then t else if i = 1 then d-t else 0)
      (fun j v i => t * (if i < a j then v i else 0) +
        (d-t) * (if a (j+1) - a j ≤ i ∧ i < a (j+1) then v (i-(a (j+1)-a j)) else 0))
  have base : ∀ d t i, w d t 0 i = if i = 0 then t else if i = 1 then d-t else 0 :=
    fun _ _ _ => rfl
  have step : ∀ d t j i, w d t (j+1) i =
      t * (if i < a j then w d t j i else 0) +
      (d-t) * (if a (j+1) - a j ≤ i ∧ i < a (j+1) then w d t j (i-(a (j+1)-a j)) else 0) :=
    fun _ _ _ _ => rfl
  have many : ∃ i < a n, 2 < w 2 1 n i := by
    obtain ⟨i,hi,hm⟩ := hmany
    refine ⟨i,hi,?_⟩
    have hc := scale_counts a w base step (d:=2) (t:=1) (by decide) (by decide) n i
    push_cast at hc
    have hl : (2:ℝ) < (w 2 1 n i : ℝ) := by rw [hc]; exact hm
    exact_mod_cast hl
  apply grid_curvature _ (fun _ hp => EntropyRegular.smooth_entropy_at a n 2 hp)
  intro d t ht htd
  have hd : 0 < d := ht.trans htd
  let P := fun u => ∏ i ∈ Finset.range (a n), w d u n i ^ w d u n i
  have hP : P t ^ 2 ≤ P (t-1) * P (t+1) := by
    rcases le_or_gt ((n+1) * min t (d-t)) d with h | h
    · exact hedge a ha h0 w base step n many d t ht htd h
    · exact hbulk a ha h0 w base step n many d t ht htd h
  have pos (u : ℕ) : 0 < (P u : ℝ) := by
    dsimp [P]
    rw [Nat.cast_prod]
    simp only [Nat.cast_pow]
    exact Finset.prod_pos (fun _ _ => count_pow_pos _)
  let M := (d:ℝ)^(n+1)
  have hm : 0 < M := by dsimp [M]; positivity
  have logP (u : ℕ) (hu : u ≤ d) :
      Real.log (P u : ℝ) = M * (Real.log M - entropy a n ((u:ℝ)/d)) :=
    log_count_product a ha h0 n _ M hm (w d u n) (scale_counts a w base step hd hu n)
  have hR : (P t : ℝ)^2 ≤ (P (t-1) : ℝ) * P (t+1) := by exact_mod_cast hP
  have hlog := Real.log_le_log (pow_pos (pos t) 2) hR
  rw [Real.log_pow, Real.log_mul (pos _).ne' (pos _).ne',
      logP t htd.le, logP (t-1) (by omega), logP (t+1) (by omega)] at hlog
  rw [Nat.cast_ofNat] at hlog
  apply le_of_mul_le_mul_left _ hm
  linarith only [hlog]

end OMA.R_mo_514729_R5_H2_R1
