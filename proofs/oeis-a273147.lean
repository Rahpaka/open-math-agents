import OMAStatements.S_oeis_a273147
/-!
Proof of the conjectures of the statement oeis-a273147 (OEIS A273147), Rule 597.

Method: stage t of the automaton is described exactly by a set of cells depending only on
d = |x| + |y| (a condition on d ≤ t and on d mod 4); one step of the rule maps the description at
t to the one at t + 1 (a case split on the five cells of the neighbourhood, closed by omega).
The square is then summed ring by ring (the ring d = k has 4k cells), which gives a quadratic
count on each residue class of t mod 4; every conjecture then reduces to polynomial identities
on the four residue classes.
-/

namespace OMA.CA_a273147

open OMA.S_oeis_a273147 PowerSeries
def nxt (code : ℕ) (g : ℤ → ℤ → Bool) : ℤ → ℤ → Bool := fun i j =>
  code.testBit ((g i j).toNat + 2 * ((g (i + 1) j).toNat + (g (i - 1) j).toNat +
    (g i (j + 1)).toNat + (g i (j - 1)).toNat))

theorem cell_succ (code t : ℕ) : cell code (t + 1) = nxt code (cell code t) := by tauto

/-- A sum over the rows `i < 2t+1` of a function of `|i - t|`. -/
theorem symsum (t : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range (2 * t + 1), f ((t - i) + (i - t)) =
      f 0 + 2 * ∑ k ∈ Finset.range t, f (k + 1) := by
  rw [show 2 * t + 1 = (t + 1) + t by ring, Finset.sum_range_add, Finset.sum_range_succ]
  have h1 : ∑ x ∈ Finset.range t, f ((t - x) + (x - t)) = ∑ k ∈ Finset.range t, f (k + 1) := by
    rw [← Finset.sum_range_reflect (fun k => f (k + 1)) t]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    grind
  have h2 : ∑ x ∈ Finset.range t, f ((t - (t + 1 + x)) + (t + 1 + x - t)) =
      ∑ k ∈ Finset.range t, f (k + 1) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    congr 1
    omega
  rw [h1, h2, show (t - t) + (t - t) = 0 by omega]
  ring

theorem dbl' (h : ℕ → ℕ) (n : ℕ) :
    ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range (n - 1 - a), h (a + b + 2) =
      ∑ k ∈ Finset.range n, k * h (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, show n + 1 - 1 - n = 0 by omega,
      Finset.sum_range_zero, add_zero]
    have e : ∀ a ∈ Finset.range n, ∑ b ∈ Finset.range (n + 1 - 1 - a), h (a + b + 2) =
        ∑ b ∈ Finset.range (n - 1 - a), h (a + b + 2) + h (n + 1) := by
      intro a ha
      have := Finset.mem_range.mp ha
      rw [show n + 1 - 1 - a = (n - 1 - a) + 1 by omega, Finset.sum_range_succ,
        show a + (n - 1 - a) + 2 = n + 1 by omega]
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ih, Finset.sum_const, Finset.card_range,
      smul_eq_mul]

theorem dbl (g : ℕ → ℕ) (n : ℕ) (hg : ∀ k, n < k → g k = 0) :
    ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, g (a + 1 + (b + 1)) =
      ∑ k ∈ Finset.range n, k * g (k + 1) := by
  rw [← dbl' g n]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  have := Finset.mem_range.mp ha
  rw [show n = (n - 1 - a) + (a + 1) by omega, Finset.sum_range_add]
  rw [show n - 1 - a + (a + 1) - 1 - a = n - 1 - a by omega]
  have hz : ∑ x ∈ Finset.range (a + 1), g (a + 1 + (n - 1 - a + x + 1)) = 0 :=
    Finset.sum_eq_zero (fun x _ => hg _ (by omega))
  rw [hz, add_zero]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  congr 1
  omega

/-- Sum over the square `[-t, t]²` (index coordinates) of a weight depending on `|x| + |y|`
that vanishes outside the diamond `|x| + |y| ≤ t`. -/
theorem ringsum0 (t : ℕ) (g : ℕ → ℕ) (hg : ∀ k, t < k → g k = 0) :
    ∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
      g (((t - i) + (i - t)) + ((t - j) + (j - t))) =
      g 0 + ∑ k ∈ Finset.range t, 4 * (k + 1) * g (k + 1) := by
  have hin : ∀ a : ℕ, ∑ j ∈ Finset.range (2 * t + 1), g (a + ((t - j) + (j - t))) =
      g a + 2 * ∑ b ∈ Finset.range t, g (a + (b + 1)) := fun a => symsum t (fun e => g (a + e))
  rw [Finset.sum_congr rfl (fun i _ => hin ((t - i) + (i - t)))]
  rw [symsum t (fun a => g a + 2 * ∑ b ∈ Finset.range t, g (a + (b + 1)))]
  simp only [zero_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [dbl g t hg]
  have e : ∑ k ∈ Finset.range t, 4 * (k + 1) * g (k + 1) =
      4 * ∑ k ∈ Finset.range t, g (k + 1) + 4 * ∑ k ∈ Finset.range t, k * g (k + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  rw [e]
  ring

theorem sum4 (t : ℕ) : ∑ k ∈ Finset.range t, 4 * (k + 1) = 2 * t ^ 2 + 2 * t := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- The same for a weight that is the constant `c` outside the diamond. -/
theorem ringsum (t : ℕ) (w : ℕ → ℕ) (c : ℕ) (hw : ∀ k, t < k → w k = c) :
    ∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
      w (((t - i) + (i - t)) + ((t - j) + (j - t))) =
      w 0 + ∑ k ∈ Finset.range t, 4 * (k + 1) * w (k + 1) + c * (2 * t ^ 2 + 2 * t) := by
  have split : ∀ k, w k = (if k ≤ t then w k else 0) + c * (if k ≤ t then 0 else 1) := by grind
  have h1 := ringsum0 t (fun k => if k ≤ t then w k else 0) (fun k hk => by simp; omega)
  have h2 := ringsum0 t (fun k => if k ≤ t then 1 else 0) (fun k hk => by simp; omega)
  have hall : ∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
      ((if ((t - i) + (i - t)) + ((t - j) + (j - t)) ≤ t then 1 else 0) +
       (if ((t - i) + (i - t)) + ((t - j) + (j - t)) ≤ t then 0 else 1)) = (2 * t + 1) ^ 2 := by
    have : ∀ k : ℕ, ((if k ≤ t then 1 else 0) + (if k ≤ t then 0 else 1) : ℕ) = 1 := by grind
    simp only [this, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    ring
  simp only [Finset.sum_add_distrib] at hall
  rw [h2] at hall
  have hs : ∑ k ∈ Finset.range t, 4 * (k + 1) * (if k + 1 ≤ t then 1 else 0) =
      ∑ k ∈ Finset.range t, 4 * (k + 1) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have := Finset.mem_range.mp hk
    simp [show k + 1 ≤ t by omega]
  have hg := sum4 t
  simp only [hs, hg, show (0 : ℕ) ≤ t from Nat.zero_le t, if_true] at hall
  have h3 : ∑ k ∈ Finset.range t, 4 * (k + 1) * (if k + 1 ≤ t then w (k + 1) else 0) =
      ∑ k ∈ Finset.range t, 4 * (k + 1) * w (k + 1) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have := Finset.mem_range.mp hk
    simp [show k + 1 ≤ t by omega]
  simp only [h3, Nat.zero_le, if_true] at h1
  conv_lhs => enter [2, i, 2, j]; rw [split]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h1]
  have hout : ∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
      (if ((t - i) + (i - t)) + ((t - j) + (j - t)) ≤ t then 0 else 1) = 2 * t ^ 2 + 2 * t := by
    have : (2 * t + 1) ^ 2 = (2 * t ^ 2 + 2 * t + 1) + (2 * t ^ 2 + 2 * t) := by ring
    omega
  rw [hout]

/-- Turning a cell sum into a sum of a weight of `|x| + |y|`. -/
theorem to_ring (t : ℕ) (G : ℤ → ℤ → Bool) (w : ℕ → ℕ)
    (hG : ∀ x y : ℤ, (if G x y = true then 1 else 0) = w (x.natAbs + y.natAbs)) :
    ∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
      (if G ((i : ℤ) - t) ((j : ℤ) - t) = true then 1 else 0) =
    ∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
      w (((t - i) + (i - t)) + ((t - j) + (j - t))) := by
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [hG]
  congr 1
  omega

theorem uper (u : ℕ → ℕ) (hu : ∀ k, u (k + 4) = u k) (q s : ℕ) : u (4 * q + s) = u s := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 4 * (q + 1) + s = (4 * q + s) + 4 by ring, hu, ih]

theorem persum (u : ℕ → ℕ) (hu : ∀ k, u (k + 4) = u k) (q : ℕ) :
    ∑ k ∈ Finset.range (4 * q), ((4 * (k + 1) * u (k + 1) : ℕ) : ℚ) =
      4 * ((u 1 : ℚ) * (2 * (q : ℚ) ^ 2 - q) + (u 2 : ℚ) * (2 * (q : ℚ) ^ 2) +
        (u 3 : ℚ) * (2 * (q : ℚ) ^ 2 + q) + (u 4 : ℚ) * (2 * (q : ℚ) ^ 2 + 2 * q)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 4 * (q + 1) = 4 * q + 1 + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp only [add_assoc, Nat.reduceAdd]
    rw [uper u hu q 1, uper u hu q 2, uper u hu q 3, uper u hu q 4]
    push_cast
    ring

theorem persum1 (u : ℕ → ℕ) (hu : ∀ k, u (k + 4) = u k) (q : ℕ) :
    ∑ k ∈ Finset.range (4 * q + 1), ((4 * (k + 1) * u (k + 1) : ℕ) : ℚ) =
      4 * ((u 1 : ℚ) * (2 * (q : ℚ) ^ 2 - q) + (u 2 : ℚ) * (2 * (q : ℚ) ^ 2) +
        (u 3 : ℚ) * (2 * (q : ℚ) ^ 2 + q) + (u 4 : ℚ) * (2 * (q : ℚ) ^ 2 + 2 * q)) +
      4 * (4 * (q : ℚ) + 1) * (u 1 : ℚ) := by
  rw [Finset.sum_range_succ, persum u hu q, uper u hu q 1]
  push_cast
  ring

theorem persum2 (u : ℕ → ℕ) (hu : ∀ k, u (k + 4) = u k) (q : ℕ) :
    ∑ k ∈ Finset.range (4 * q + 2), ((4 * (k + 1) * u (k + 1) : ℕ) : ℚ) =
      4 * ((u 1 : ℚ) * (2 * (q : ℚ) ^ 2 - q) + (u 2 : ℚ) * (2 * (q : ℚ) ^ 2) +
        (u 3 : ℚ) * (2 * (q : ℚ) ^ 2 + q) + (u 4 : ℚ) * (2 * (q : ℚ) ^ 2 + 2 * q)) +
      4 * (4 * (q : ℚ) + 1) * (u 1 : ℚ) + 4 * (4 * (q : ℚ) + 2) * (u 2 : ℚ) := by
  rw [Finset.sum_range_succ, persum1 u hu q, show 4 * q + 1 + 1 = 4 * q + 2 by ring, uper u hu q 2]
  push_cast
  ring

theorem persum3 (u : ℕ → ℕ) (hu : ∀ k, u (k + 4) = u k) (q : ℕ) :
    ∑ k ∈ Finset.range (4 * q + 3), ((4 * (k + 1) * u (k + 1) : ℕ) : ℚ) =
      4 * ((u 1 : ℚ) * (2 * (q : ℚ) ^ 2 - q) + (u 2 : ℚ) * (2 * (q : ℚ) ^ 2) +
        (u 3 : ℚ) * (2 * (q : ℚ) ^ 2 + q) + (u 4 : ℚ) * (2 * (q : ℚ) ^ 2 + 2 * q)) +
      4 * (4 * (q : ℚ) + 1) * (u 1 : ℚ) + 4 * (4 * (q : ℚ) + 2) * (u 2 : ℚ) +
      4 * (4 * (q : ℚ) + 3) * (u 3 : ℚ) := by
  rw [Finset.sum_range_succ, persum2 u hu q, show 4 * q + 2 + 1 = 4 * q + 3 by ring, uper u hu q 3]
  push_cast
  ring

/-- Stage `t ≥ 1` of Rule 597: the complement of stage `t - 1` of Rule 342 (cells with
`d = |x| + |y| ≤ t - 1` such that `d ≡ t - 1 (mod 4)` when `t - 1` is even, and `d ≢ t (mod 4)` when
`t - 1` is odd). -/
abbrev P (t d : ℕ) : Prop := (t = 0 ∧ d = 0) ∨ (1 ≤ t ∧ ¬(d ≤ t - 1 ∧ (((t - 1) % 2 = 0 ∧ d % 4 = (t - 1) % 4) ∨ ((t - 1) % 2 = 1 ∧ d % 4 ≠ t % 4))))

def F (t : ℕ) (x y : ℤ) : Bool := decide (P t (x.natAbs + y.natAbs))


theorem stA (t d : ℕ) (hd : 1 ≤ d) (n : ℕ) (hn : n = 2 * (decide (P t (d + 1))).toNat + 2 * (decide (P t (d - 1))).toNat) :
    Nat.testBit 597 ((decide (P t d)).toNat + 2 * n) = decide (P (t + 1) d) := by
  subst hn
  cases h0 : decide (P t d) <;> cases h1 : decide (P t (d + 1)) <;> cases h2 : decide (P t (d - 1)) <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, Bool.toNat_true, Bool.toNat_false,
      Nat.testBit_eq_decide_div_mod_eq] at h0 h1 h2 ⊢ <;>
    norm_num <;> (try unfold P at *) <;> omega

theorem stB (t d : ℕ) (hd : 1 ≤ d) (n : ℕ) (hn : n = 3 * (decide (P t (d + 1))).toNat + (decide (P t (d - 1))).toNat) :
    Nat.testBit 597 ((decide (P t d)).toNat + 2 * n) = decide (P (t + 1) d) := by
  subst hn
  cases h0 : decide (P t d) <;> cases h1 : decide (P t (d + 1)) <;> cases h2 : decide (P t (d - 1)) <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, Bool.toNat_true, Bool.toNat_false,
      Nat.testBit_eq_decide_div_mod_eq] at h0 h1 h2 ⊢ <;>
    norm_num <;> (try unfold P at *) <;> omega

theorem stC (t d : ℕ) (hd : d = 0) (n : ℕ) (hn : n = 4 * (decide (P t (d + 1))).toNat) :
    Nat.testBit 597 ((decide (P t d)).toNat + 2 * n) = decide (P (t + 1) d) := by
  subst hn
  cases h0 : decide (P t d) <;> cases h1 : decide (P t (d + 1)) <;> 
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, Bool.toNat_true, Bool.toNat_false,
      Nat.testBit_eq_decide_div_mod_eq] at h0 h1 ⊢ <;>
    norm_num <;> (try unfold P at *) <;> omega

theorem stepF (t : ℕ) (x y : ℤ) : nxt 597 (F t) x y = F (t + 1) x y := by
  simp only [nxt, F]
  rcases lt_trichotomy x 0 with hx | hx | hx <;> rcases lt_trichotomy y 0 with hy | hy | hy
  · rw [show (x + 1).natAbs + y.natAbs = x.natAbs + y.natAbs - 1 by omega, show (x - 1).natAbs + y.natAbs = x.natAbs + y.natAbs + 1 by omega, show x.natAbs + (y + 1).natAbs = x.natAbs + y.natAbs - 1 by omega, show x.natAbs + (y - 1).natAbs = x.natAbs + y.natAbs + 1 by omega]
    exact stA t _ (by omega) _ (by omega)
  · rw [show (x + 1).natAbs + y.natAbs = x.natAbs + y.natAbs - 1 by omega, show (x - 1).natAbs + y.natAbs = x.natAbs + y.natAbs + 1 by omega, show x.natAbs + (y + 1).natAbs = x.natAbs + y.natAbs + 1 by omega, show x.natAbs + (y - 1).natAbs = x.natAbs + y.natAbs + 1 by omega]
    exact stB t _ (by omega) _ (by omega)
  · rw [show (x + 1).natAbs + y.natAbs = x.natAbs + y.natAbs - 1 by omega, show (x - 1).natAbs + y.natAbs = x.natAbs + y.natAbs + 1 by omega, show x.natAbs + (y + 1).natAbs = x.natAbs + y.natAbs + 1 by omega, show x.natAbs + (y - 1).natAbs = x.natAbs + y.natAbs - 1 by omega]
    exact stA t _ (by omega) _ (by omega)
  · rw [show (x + 1).natAbs + y.natAbs = x.natAbs + y.natAbs + 1 by omega, show (x - 1).natAbs + y.natAbs = x.natAbs + y.natAbs + 1 by omega, show x.natAbs + (y + 1).natAbs = x.natAbs + y.natAbs - 1 by omega, show x.natAbs + (y - 1).natAbs = x.natAbs + y.natAbs + 1 by omega]
    exact stB t _ (by omega) _ (by omega)
  · rw [show (x + 1).natAbs + y.natAbs = x.natAbs + y.natAbs + 1 by omega, show (x - 1).natAbs + y.natAbs = x.natAbs + y.natAbs + 1 by omega, show x.natAbs + (y + 1).natAbs = x.natAbs + y.natAbs + 1 by omega, show x.natAbs + (y - 1).natAbs = x.natAbs + y.natAbs + 1 by omega]
    exact stC t _ (by omega) _ (by omega)
  · rw [show (x + 1).natAbs + y.natAbs = x.natAbs + y.natAbs + 1 by omega, show (x - 1).natAbs + y.natAbs = x.natAbs + y.natAbs + 1 by omega, show x.natAbs + (y + 1).natAbs = x.natAbs + y.natAbs + 1 by omega, show x.natAbs + (y - 1).natAbs = x.natAbs + y.natAbs - 1 by omega]
    exact stB t _ (by omega) _ (by omega)
  · rw [show (x + 1).natAbs + y.natAbs = x.natAbs + y.natAbs + 1 by omega, show (x - 1).natAbs + y.natAbs = x.natAbs + y.natAbs - 1 by omega, show x.natAbs + (y + 1).natAbs = x.natAbs + y.natAbs - 1 by omega, show x.natAbs + (y - 1).natAbs = x.natAbs + y.natAbs + 1 by omega]
    exact stA t _ (by omega) _ (by omega)
  · rw [show (x + 1).natAbs + y.natAbs = x.natAbs + y.natAbs + 1 by omega, show (x - 1).natAbs + y.natAbs = x.natAbs + y.natAbs - 1 by omega, show x.natAbs + (y + 1).natAbs = x.natAbs + y.natAbs + 1 by omega, show x.natAbs + (y - 1).natAbs = x.natAbs + y.natAbs + 1 by omega]
    exact stB t _ (by omega) _ (by omega)
  · rw [show (x + 1).natAbs + y.natAbs = x.natAbs + y.natAbs + 1 by omega, show (x - 1).natAbs + y.natAbs = x.natAbs + y.natAbs - 1 by omega, show x.natAbs + (y + 1).natAbs = x.natAbs + y.natAbs + 1 by omega, show x.natAbs + (y - 1).natAbs = x.natAbs + y.natAbs - 1 by omega]
    exact stA t _ (by omega) _ (by omega)

theorem cellF (t : ℕ) : cell 597 t = F t := by
  induction t with
  | zero =>
    funext x y
    show decide (x = 0 ∧ y = 0) = F 0 x y
    unfold F
    congr 1
    apply propext
    unfold P
    constructor
    · omega
    · omega
  | succ t ih =>
    rw [cell_succ, ih]
    funext x y
    exact stepF t x y

def wt (t k : ℕ) : ℕ := if P t k then 1 else 0

def U0 (k : ℕ) : ℕ := if k % 4 = 0 then 1 else 0

theorem U0per (k : ℕ) : U0 (k + 4) = U0 k := by simp [U0]

theorem cR0 (q : ℕ) (hq : 1 ≤ q) : (onCount 597 (4 * q) : ℚ) = (1 : ℚ) * (q : ℚ) ^ 0 + (16 : ℚ) * (q : ℚ) ^ 1 + (40 : ℚ) * (q : ℚ) ^ 2 := by
  have h1 : onCount 597 (4 * q) = ∑ i ∈ Finset.range (2 * (4 * q) + 1),
      ∑ j ∈ Finset.range (2 * (4 * q) + 1),
      wt (4 * q) ((((4 * q) - i) + (i - (4 * q))) + (((4 * q) - j) + (j - (4 * q)))) := by
    simp only [onCount, cellF]
    exact to_ring _ _ _ (fun x y => by simp only [F, wt, decide_eq_true_eq])
  rw [ringsum (4 * q) (wt (4 * q)) 1 (fun k hk => by unfold wt; split_ifs <;> (try unfold P at *) <;> omega)] at h1
  have h2 : ∀ k ∈ Finset.range (4 * q), 4 * (k + 1) * wt (4 * q) (k + 1) = 4 * (k + 1) * U0 (k + 1) := by
    intro k hk
    have := Finset.mem_range.mp hk
    unfold wt U0
    grind
  rw [Finset.sum_congr rfl h2] at h1
  have h0 : wt (4 * q) 0 = 1 := by
    unfold wt
    grind
  rw [h0] at h1
  rw [h1, Nat.cast_add, Nat.cast_add, Nat.cast_sum, persum U0 U0per q]
  push_cast
  simp only [U0]
  grind

def U1 (k : ℕ) : ℕ := if k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 then 1 else 0

theorem U1per (k : ℕ) : U1 (k + 4) = U1 k := by simp [U1]

theorem cR1 (q : ℕ) : (onCount 597 (4 * q + 1) : ℚ) = (8 : ℚ) * (q : ℚ) ^ 0 + (40 : ℚ) * (q : ℚ) ^ 1 + (56 : ℚ) * (q : ℚ) ^ 2 := by
  have h1 : onCount 597 (4 * q + 1) = ∑ i ∈ Finset.range (2 * (4 * q + 1) + 1),
      ∑ j ∈ Finset.range (2 * (4 * q + 1) + 1),
      wt (4 * q + 1) ((((4 * q + 1) - i) + (i - (4 * q + 1))) + (((4 * q + 1) - j) + (j - (4 * q + 1)))) := by
    simp only [onCount, cellF]
    exact to_ring _ _ _ (fun x y => by simp only [F, wt, decide_eq_true_eq])
  rw [ringsum (4 * q + 1) (wt (4 * q + 1)) 1 (fun k hk => by unfold wt; split_ifs <;> (try unfold P at *) <;> omega)] at h1
  have h2 : ∀ k ∈ Finset.range (4 * q + 1), 4 * (k + 1) * wt (4 * q + 1) (k + 1) = 4 * (k + 1) * U1 (k + 1) := by
    intro k hk
    have := Finset.mem_range.mp hk
    unfold wt U1
    grind
  rw [Finset.sum_congr rfl h2] at h1
  have h0 : wt (4 * q + 1) 0 = 0 := by
    unfold wt
    simp
  rw [h0] at h1
  rw [h1, Nat.cast_add, Nat.cast_add, Nat.cast_sum, persum1 U1 U1per q]
  push_cast
  simp only [U1]
  grind

def U2 (k : ℕ) : ℕ := if k % 4 = 2 then 1 else 0

theorem U2per (k : ℕ) : U2 (k + 4) = U2 k := by simp [U2]

theorem cR2 (q : ℕ) : (onCount 597 (4 * q + 2) : ℚ) = (20 : ℚ) * (q : ℚ) ^ 0 + (56 : ℚ) * (q : ℚ) ^ 1 + (40 : ℚ) * (q : ℚ) ^ 2 := by
  have h1 : onCount 597 (4 * q + 2) = ∑ i ∈ Finset.range (2 * (4 * q + 2) + 1),
      ∑ j ∈ Finset.range (2 * (4 * q + 2) + 1),
      wt (4 * q + 2) ((((4 * q + 2) - i) + (i - (4 * q + 2))) + (((4 * q + 2) - j) + (j - (4 * q + 2)))) := by
    simp only [onCount, cellF]
    exact to_ring _ _ _ (fun x y => by simp only [F, wt, decide_eq_true_eq])
  rw [ringsum (4 * q + 2) (wt (4 * q + 2)) 1 (fun k hk => by unfold wt; split_ifs <;> (try unfold P at *) <;> omega)] at h1
  have h2 : ∀ k ∈ Finset.range (4 * q + 2), 4 * (k + 1) * wt (4 * q + 2) (k + 1) = 4 * (k + 1) * U2 (k + 1) := by
    intro k hk
    have := Finset.mem_range.mp hk
    unfold wt U2
    grind
  rw [Finset.sum_congr rfl h2] at h1
  have h0 : wt (4 * q + 2) 0 = 0 := by
    unfold wt
    grind
  rw [h0] at h1
  rw [h1, Nat.cast_add, Nat.cast_add, Nat.cast_sum, persum2 U2 U2per q]
  push_cast
  simp only [U2]
  grind

def U3 (k : ℕ) : ℕ := if k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 3 then 1 else 0

theorem U3per (k : ℕ) : U3 (k + 4) = U3 k := by simp [U3]

theorem cR3 (q : ℕ) : (onCount 597 (4 * q + 3) : ℚ) = (41 : ℚ) * (q : ℚ) ^ 0 + (96 : ℚ) * (q : ℚ) ^ 1 + (56 : ℚ) * (q : ℚ) ^ 2 := by
  have h1 : onCount 597 (4 * q + 3) = ∑ i ∈ Finset.range (2 * (4 * q + 3) + 1),
      ∑ j ∈ Finset.range (2 * (4 * q + 3) + 1),
      wt (4 * q + 3) ((((4 * q + 3) - i) + (i - (4 * q + 3))) + (((4 * q + 3) - j) + (j - (4 * q + 3)))) := by
    simp only [onCount, cellF]
    exact to_ring _ _ _ (fun x y => by simp only [F, wt, decide_eq_true_eq])
  rw [ringsum (4 * q + 3) (wt (4 * q + 3)) 1 (fun k hk => by unfold wt; split_ifs <;> (try unfold P at *) <;> omega)] at h1
  have h2 : ∀ k ∈ Finset.range (4 * q + 3), 4 * (k + 1) * wt (4 * q + 3) (k + 1) = 4 * (k + 1) * U3 (k + 1) := by
    intro k hk
    have := Finset.mem_range.mp hk
    unfold wt U3
    grind
  rw [Finset.sum_congr rfl h2] at h1
  have h0 : wt (4 * q + 3) 0 = 1 := by
    unfold wt
    grind
  rw [h0] at h1
  rw [h1, Nat.cast_add, Nat.cast_add, Nat.cast_sum, persum3 U3 U3per q]
  push_cast
  simp only [U3]
  grind

theorem aV0 : (a 0 : ℚ) = 7 := by tauto

theorem aV1 : (a 1 : ℚ) = 12 := by tauto

theorem aV2 : (a 2 : ℚ) = 21 := by tauto

theorem aV3 : (a 3 : ℚ) = 16 := by tauto

theorem aR0 (q : ℕ) (hq : 1 ≤ q) : (a (4 * q) : ℚ) = (7 : ℚ) * (q : ℚ) ^ 0 + (24 : ℚ) * (q : ℚ) ^ 1 + (16 : ℚ) * (q : ℚ) ^ 2 := by
  simp only [a]
  
  push_cast
  rw [cR1 q, cR0 q (by omega)]
  ring

theorem aR1 (q : ℕ) (hq : 1 ≤ q) : (a (4 * q + 1) : ℚ) = (12 : ℚ) * (q : ℚ) ^ 0 + (16 : ℚ) * (q : ℚ) ^ 1 + (-16 : ℚ) * (q : ℚ) ^ 2 := by
  simp only [a]
  rw [show 4 * q + 1 + 1 = 4 * q + 2 by ring]
  push_cast
  rw [cR2 q, cR1 q]
  ring

theorem aR2 (q : ℕ) (hq : 1 ≤ q) : (a (4 * q + 2) : ℚ) = (21 : ℚ) * (q : ℚ) ^ 0 + (40 : ℚ) * (q : ℚ) ^ 1 + (16 : ℚ) * (q : ℚ) ^ 2 := by
  simp only [a]
  rw [show 4 * q + 2 + 1 = 4 * q + 3 by ring]
  push_cast
  rw [cR3 q, cR2 q]
  ring

theorem aR3 (q : ℕ) (hq : 1 ≤ q) : (a (4 * q + 3) : ℚ) = (16 : ℚ) * (q : ℚ) ^ 0 + (-16 : ℚ) * (q : ℚ) ^ 2 := by
  simp only [a]
  rw [show 4 * q + 3 + 1 = 4 * (q + 1) by ring]
  push_cast
  rw [cR0 (q + 1) (by omega), cR3 q]
  grind

theorem recD (n : ℕ) (hn : 12 ≤ n) : ((1 : ℚ)) * (a n : ℚ) + ((1 : ℚ)) * (a (n - 1) : ℚ) + ((-1 : ℚ)) * (a (n - 2) : ℚ) + ((-1 : ℚ)) * (a (n - 3) : ℚ) + ((-1 : ℚ)) * (a (n - 4) : ℚ) + ((-1 : ℚ)) * (a (n - 5) : ℚ) + ((1 : ℚ)) * (a (n - 6) : ℚ) + ((1 : ℚ)) * (a (n - 7) : ℚ) = 0 := by
  have hs : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hs with hs | hs | hs | hs
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 12 := ⟨(n - 12) / 4, by omega⟩
    rw [show 4 * q + 12 - 1 = 4 * (q + 2) + 3 by omega]
    rw [show 4 * q + 12 - 2 = 4 * (q + 2) + 2 by omega]
    rw [show 4 * q + 12 - 3 = 4 * (q + 2) + 1 by omega]
    rw [show 4 * q + 12 - 4 = 4 * (q + 2) by omega]
    rw [show 4 * q + 12 - 5 = 4 * (q + 1) + 3 by omega]
    rw [show 4 * q + 12 - 6 = 4 * (q + 1) + 2 by omega]
    rw [show 4 * q + 12 - 7 = 4 * (q + 1) + 1 by omega]
    rw [show 4 * q + 12 = 4 * (q + 3) by omega]
    rw [aR1 (q + 1) (by omega), aR2 (q + 1) (by omega), aR3 (q + 1) (by omega), aR0 (q + 2) (by omega), aR1 (q + 2) (by omega), aR2 (q + 2) (by omega), aR3 (q + 2) (by omega), aR0 (q + 3) (by omega)]
    push_cast
    ring
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 13 := ⟨(n - 13) / 4, by omega⟩
    rw [show 4 * q + 13 - 1 = 4 * (q + 3) by omega]
    rw [show 4 * q + 13 - 2 = 4 * (q + 2) + 3 by omega]
    rw [show 4 * q + 13 - 3 = 4 * (q + 2) + 2 by omega]
    rw [show 4 * q + 13 - 4 = 4 * (q + 2) + 1 by omega]
    rw [show 4 * q + 13 - 5 = 4 * (q + 2) by omega]
    rw [show 4 * q + 13 - 6 = 4 * (q + 1) + 3 by omega]
    rw [show 4 * q + 13 - 7 = 4 * (q + 1) + 2 by omega]
    rw [show 4 * q + 13 = 4 * (q + 3) + 1 by omega]
    rw [aR2 (q + 1) (by omega), aR3 (q + 1) (by omega), aR0 (q + 2) (by omega), aR1 (q + 2) (by omega), aR2 (q + 2) (by omega), aR3 (q + 2) (by omega), aR0 (q + 3) (by omega), aR1 (q + 3) (by omega)]
    push_cast
    ring
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 14 := ⟨(n - 14) / 4, by omega⟩
    rw [show 4 * q + 14 - 1 = 4 * (q + 3) + 1 by omega]
    rw [show 4 * q + 14 - 2 = 4 * (q + 3) by omega]
    rw [show 4 * q + 14 - 3 = 4 * (q + 2) + 3 by omega]
    rw [show 4 * q + 14 - 4 = 4 * (q + 2) + 2 by omega]
    rw [show 4 * q + 14 - 5 = 4 * (q + 2) + 1 by omega]
    rw [show 4 * q + 14 - 6 = 4 * (q + 2) by omega]
    rw [show 4 * q + 14 - 7 = 4 * (q + 1) + 3 by omega]
    rw [show 4 * q + 14 = 4 * (q + 3) + 2 by omega]
    rw [aR3 (q + 1) (by omega), aR0 (q + 2) (by omega), aR1 (q + 2) (by omega), aR2 (q + 2) (by omega), aR3 (q + 2) (by omega), aR0 (q + 3) (by omega), aR1 (q + 3) (by omega), aR2 (q + 3) (by omega)]
    push_cast
    ring
  · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 15 := ⟨(n - 15) / 4, by omega⟩
    rw [show 4 * q + 15 - 1 = 4 * (q + 3) + 2 by omega]
    rw [show 4 * q + 15 - 2 = 4 * (q + 3) + 1 by omega]
    rw [show 4 * q + 15 - 3 = 4 * (q + 3) by omega]
    rw [show 4 * q + 15 - 4 = 4 * (q + 2) + 3 by omega]
    rw [show 4 * q + 15 - 5 = 4 * (q + 2) + 2 by omega]
    rw [show 4 * q + 15 - 6 = 4 * (q + 2) + 1 by omega]
    rw [show 4 * q + 15 - 7 = 4 * (q + 2) by omega]
    rw [show 4 * q + 15 = 4 * (q + 3) + 3 by omega]
    rw [aR0 (q + 2) (by omega), aR1 (q + 2) (by omega), aR2 (q + 2) (by omega), aR3 (q + 2) (by omega), aR0 (q + 3) (by omega), aR1 (q + 3) (by omega), aR2 (q + 3) (by omega), aR3 (q + 3) (by omega)]
    push_cast
    ring

end OMA.CA_a273147

open OMA.CA_a273147 OMA.S_oeis_a273147 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a273147.main := by
  -- The four formulas already determine the next two blocks of differences.
  have v4 := aR0 1 (by decide)
  have v5 := aR1 1 (by decide)
  have v6 := aR2 1 (by decide)
  have v7 := aR3 1 (by decide)
  have v8 := aR0 2 (by decide)
  have v9 := aR1 2 (by decide)
  have v10 := aR2 2 (by decide)
  have v11 := aR3 2 (by decide)
  norm_num at v4 v5 v6 v7 v8 v9 v10 v11
  have recA (n : ℕ) (hn : 7 ≤ n) : (a n : ℚ) =
      -a (n - 1) + a (n - 2) + a (n - 3) + a (n - 4) + a (n - 5) - a (n - 6) - a (n - 7) := by
    rcases Nat.lt_or_ge n 12 with h | h
    · interval_cases n <;> norm_num [aV0, aV1, aV2, aV3, v4, v5, v6, v7, v8, v9, v10, v11]
    · linarith only [recD n h]
  refine ⟨recA, ?_⟩
  · have hL : mk (fun n => (a n : ℚ)) * ((1 - X) ^ 2 * (1 + X) ^ 3 * (1 + X ^ 2) : PowerSeries ℚ) = mk (fun n => (a n : ℚ)) + X ^ 1 * mk (fun n => (a n : ℚ)) - X ^ 2 * mk (fun n => (a n : ℚ)) - X ^ 3 * mk (fun n => (a n : ℚ)) - X ^ 4 * mk (fun n => (a n : ℚ)) - X ^ 5 * mk (fun n => (a n : ℚ)) + X ^ 6 * mk (fun n => (a n : ℚ)) + X ^ 7 * mk (fun n => (a n : ℚ)) := by
      try simp only [map_ofNat]
      ring
    have hR : (7 + 19 * X + 26 * X ^ 2 + 18 * X ^ 3 + 23 * X ^ 4 + 3 * X ^ 5 : PowerSeries ℚ) = C 7 + C 19 * X ^ 1 + C 26 * X ^ 2 + C 18 * X ^ 3 + C 23 * X ^ 4 + C 3 * X ^ 5 := by
      try simp only [map_ofNat]
      ring
    rw [hL, hR]
    ext k
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow, coeff_C]
    by_cases h : k < 7
    · interval_cases k <;> norm_num [aV0, aV1, aV2, aV3, v4, v5, v6]
    · simp (disch := omega) only [if_pos, if_neg]
      linarith only [recA k (by omega)]
