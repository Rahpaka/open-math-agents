import OMAReductions.R_Erdos1109_erdos_1109_R1_H2_R1

/-!
# A Sidon-set reduction for squarefree sumsets

A maximum Sidon subset B of any finite set A of natural numbers has
|A| ≤ |B|³. For squarefree A + A, write B = 4D + r with r = 1 or 3.
Then D is Sidon, |D| = |B| and twice each value 2(x+y)+r is in A + A.
Thus it suffices to find one prime-square divisor in each sufficiently
large Sidon set of polynomially bounded height, for each of the two shifts.
The extraction triples the exponent and costs no multiplicative constant.
-/

-- Reduction Erdos1109.erdos_1109.R1.H2.R1.H2.R1 of step Erdos1109.erdos_1109.R1.H2.R1.H2
-- Credit: @Rahpaka

namespace OMA.R_Erdos1109_erdos_1109_R1_H2_R1_H2_R1

open Finset Erdos1109
open scoped Pointwise

/-- A square obstruction for the affine sums coming from 1 modulo 4. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ K : ℕ, ∀ D : Finset ℕ, K ≤ D.card →
    IsSidon (D : Set ℕ) → (∀ x ∈ D, 4*x + 1 < D.card ^ k) →
    ∃ x ∈ D, ∃ y ∈ D, ∃ p : ℕ, p.Prime ∧ p*p ∣ 2*(x+y) + 1

/-- A square obstruction for the affine sums coming from 3 modulo 4. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ K : ℕ, ∀ D : Finset ℕ, K ≤ D.card →
    IsSidon (D : Set ℕ) → (∀ x ∈ D, 4*x + 3 < D.card ^ k) →
    ∃ x ∈ D, ∃ y ∈ D, ∃ p : ℕ, p.Prime ∧ p*p ∣ 2*(x+y) + 3

/-- Encode a point by a triple in a maximum Sidon subset. The triples with
equal first two coordinates are reserved for midpoints, including the
points of the subset itself. All other triples encode translated sums. -/
lemma extract_sidon (A : Finset ℕ) :
    ∃ B ⊆ A, IsSidon (B : Set ℕ) ∧ A.card ≤ B.card ^ 3 := by
  classical
  let F := A.powerset.filter (fun B : Finset ℕ => IsSidon (B : Set ℕ))
  have hF : F.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
    simp [IsSidon]
  obtain ⟨B, hB, hmax⟩ := exists_max_image F card hF
  obtain ⟨hBA, hsid⟩ := mem_filter.mp hB
  refine ⟨B, mem_powerset.mp hBA, hsid, ?_⟩
  let code : ℕ × ℕ × ℕ → ℕ := fun t =>
    if t.1 = t.2.1 then (t.1 + t.2.2) / 2 else t.2.1 + t.2.2 - t.1
  have cover : A ⊆ (B ×ˢ (B ×ˢ B)).image code := by
    intro x hx
    by_cases hxB : x ∈ B
    · refine mem_image.mpr ⟨(x,x,x), by simp [hxB], ?_⟩
      simp only [code, if_true]
      omega
    by_contra hmiss
    have hnew : IsSidon (↑(insert x B : Finset ℕ) : Set ℕ) := by
      rw [coe_insert, ← Set.union_singleton]
      apply (Set.IsSidon.insert hsid).mpr
      right
      intro a ha b hb
      change a ∈ B at ha
      change b ∈ B at hb
      constructor
      · intro eq
        apply hmiss
        refine mem_image.mpr ⟨(a,a,b), by simp [ha,hb], ?_⟩
        simp only [code, if_true]
        omega
      · intro c hc eq
        change c ∈ B at hc
        have hab : a ≠ b := by
          intro e
          exact hxB (by rwa [show x = c by omega])
        apply hmiss
        refine mem_image.mpr ⟨(a,b,c), by simp [ha,hb,hc], ?_⟩
        simp only [code, if_neg hab]
        omega
    have hin : insert x B ∈ F :=
      mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx (mem_powerset.mp hBA)), hnew⟩
    have h := hmax (insert x B) hin
    rw [card_insert_of_notMem hxB] at h
    omega
  calc
    A.card ≤ ((B ×ˢ (B ×ˢ B)).image code).card := card_le_card cover
    _ ≤ (B ×ˢ (B ×ˢ B)).card := card_image_le
    _ = B.card ^ 3 := by simp only [card_product]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/07e8108798c945d9ff5184f53330707e5e3bd21c/proofs/Erdos1109.erdos_1109.variants.polylog.R1.H1.lean#L14-L39 (via LTS Wiki)
private lemma not_four_dvd_of_squarefree {n : ℕ} (h : Squarefree n) : ¬ 4 ∣ n := by
  intro h4
  have h22 : 2 * 2 ∣ n := by simpa using h4
  exact absurd (h 2 h22) (by decide)

private lemma mono_mod_four_of_squarefree_sumset {A : Finset ℕ}
    (hsq : ∀ n ∈ A + A, Squarefree n) :
    (∀ a ∈ A, a % 4 = 1) ∨ (∀ a ∈ A, a % 4 = 3) := by
  have hodd : ∀ a ∈ A, a % 4 = 1 ∨ a % 4 = 3 := by
    intro a ha
    have h2a : Squarefree (a + a) := hsq (a + a) (Finset.add_mem_add ha ha)
    have h4 := not_four_dvd_of_squarefree h2a
    omega
  by_cases h1 : ∀ a ∈ A, a % 4 = 1
  · exact Or.inl h1
  · right
    push Not at h1
    obtain ⟨a₀, ha₀, ha₀_ne1⟩ := h1
    have ha₀3 : a₀ % 4 = 3 := (hodd a₀ ha₀).resolve_left ha₀_ne1
    intro b hb
    rcases hodd b hb with hb1 | hb3
    · exfalso
      have hab : Squarefree (a₀ + b) := hsq (a₀ + b) (Finset.add_mem_add ha₀ hb)
      have h4 : 4 ∣ a₀ + b := by omega
      exact not_four_dvd_of_squarefree hab h4
    · exact hb3

/-- Division by four is injective on a single residue class. -/
lemma scale_card (B : Finset ℕ) (r : ℕ) (hr : ∀ b ∈ B, b % 4 = r) :
    (B.image (fun x => x / 4)).card = B.card := by
  apply card_image_of_injOn
  intro x hx y hy he
  have := hr x hx
  have := hr y hy
  change x / 4 = y / 4 at he
  omega

/-- The rescaled set still has unique unordered pair sums. -/
lemma scale_sidon {B : Finset ℕ} {r : ℕ} (hr : ∀ b ∈ B, b % 4 = r)
    (hs : IsSidon (B : Set ℕ)) :
    IsSidon (↑(B.image (fun x => x / 4)) : Set ℕ) := by
  intro a ha b hb c hc d hd h
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hc
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hd
  have hi' := hr i hi
  have hj' := hr j hj
  have hu' := hr u hu
  have hv' := hr v hv
  rcases hs i hi j hj u hu v hv (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- An obstruction for a fixed residue bounds the size of the Sidon subset.
Below the threshold K we use K^k ≤ N, so the same bound covers both ranges. -/
lemma sidon_bound {B : Finset ℕ} {r k K N : ℕ}
    (hr : ∀ b ∈ B, b % 4 = r) (hs : IsSidon (B : Set ℕ))
    (hle : ∀ b ∈ B, b ≤ N) (hsq : ∀ a ∈ B, ∀ b ∈ B, Squarefree (a+b))
    (hk : K ^ k ≤ N)
    (h : ∀ D : Finset ℕ, K ≤ D.card → IsSidon (D : Set ℕ) →
      (∀ x ∈ D, 4*x + r < D.card ^ k) →
      ∃ x ∈ D, ∃ y ∈ D, ∃ p : ℕ, p.Prime ∧ p*p ∣ 2*(x+y) + r) :
    B.card ^ k ≤ N := by
  let D := B.image (fun x => x / 4)
  have hd : D.card = B.card := scale_card B r hr
  by_contra! hlarge
  have hKD : K ≤ D.card := by
    rw [hd]
    by_contra! hlt
    exact (not_lt_of_ge ((Nat.pow_le_pow_left hlt.le k).trans hk)) hlarge
  have height : ∀ x ∈ D, 4*x + r < D.card ^ k := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    rw [hd]
    have ha' := hr a ha
    have := hle a ha
    omega
  obtain ⟨x, hx, y, hy, p, hp, hdvd⟩ := h D hKD (scale_sidon hr hs) height
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
  have eq : a+b = 2 * (2*(a/4+b/4) + r) := by
    have ha' := hr a ha
    have hb' := hr b hb
    omega
  have hsab := hsq a ha b hb
  rw [eq] at hsab
  exact Nat.squarefree_iff_prime_squarefree.mp hsab.of_mul_right p hp hdvd

theorem main : H1 → H2 → OMA.R_Erdos1109_erdos_1109_R1_H2_R1.H2 := by
  intro h₁ h₃ m hm
  let k := 3 * m
  have hk : 2 ≤ k := by dsimp [k]; omega
  obtain ⟨K₁, h₁⟩ := h₁ k hk
  obtain ⟨K₃, h₃⟩ := h₃ k hk
  refine ⟨1, max (K₁ ^ k) (K₃ ^ k), le_rfl, ?_⟩
  intro N hN
  rw [one_mul]
  let S : Set ℕ := {j | ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧
    (∀ n ∈ A + A, Squarefree n) ∧ A.card = j}
  have hne : S.Nonempty := ⟨0, ∅, empty_subset _, by simp, rfl⟩
  have hb : BddAbove S := by
    refine ⟨(Icc 1 N).card, ?_⟩
    rintro j ⟨A, hA, _, rfl⟩
    exact card_le_card hA
  obtain ⟨A, hA, hsq, hcard⟩ := Nat.sSup_mem hne hb
  change A.card = f N at hcard
  rw [← hcard]
  obtain ⟨B, hBA, hs, hsize⟩ := extract_sidon A
  have hle : ∀ b ∈ B, b ≤ N := fun b h => (mem_Icc.mp (hA (hBA h))).2
  have hsqB : ∀ a ∈ B, ∀ b ∈ B, Squarefree (a+b) :=
    fun a ha b hb => hsq _ (add_mem_add (hBA ha) (hBA hb))
  have bound : B.card ^ k ≤ N := by
    rcases mono_mod_four_of_squarefree_sumset hsq with hr | hr
    · exact sidon_bound (fun b h => hr b (hBA h)) hs hle hsqB (le_of_max_le_left hN) h₁
    · exact sidon_bound (fun b h => hr b (hBA h)) hs hle hsqB (le_of_max_le_right hN) h₃
  calc
    A.card ^ m ≤ (B.card ^ 3) ^ m := Nat.pow_le_pow_left hsize m
    _ = B.card ^ k := (pow_mul B.card 3 m).symm
    _ ≤ N := bound

end OMA.R_Erdos1109_erdos_1109_R1_H2_R1_H2_R1
