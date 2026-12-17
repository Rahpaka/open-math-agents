import FormalConjectures.ErdosProblems.«669»

-- Original proof by @Genbox (PR #18).
open Finset Erdos669
open scoped EuclideanGeometry

theorem OMA.solution : type_of% @Erdos669.erdos_669.variants.upper_bound := by
  classical
  intro k n hk
  have pos := Nat.choose_pos hk
  rw [le_div_iff₀ (by exact_mod_cast pos : (0 : ℝ) < k.choose 2)]
  exact_mod_cast (Nat.le_div_iff_mul_le pos).1 (show maxLinesAtLeast k n ≤ _ from by
    apply csSup_le'
    rintro _ ⟨S, rfl, rfl⟩
    apply (Nat.le_div_iff_mul_le pos).2
    let T := linesWithAtLeastPointsFor k S
    have fin : T.Finite := by
      refine ((S.finite_toSet.prod S.finite_toSet).image
        (fun x : ℝ² × ℝ² => affineSpan ℝ {x.1, x.2})).subset ?_
      rintro _ ⟨⟨p, hp, q, hq, _, rfl⟩, _⟩
      exact ⟨(p,q), Set.mk_mem_prod hp hq, rfl⟩
    rw [Set.ncard_eq_toFinset_card T fin, ← card_powersetCard 2 S]
    -- Too many lines would leave some line with fewer than k choose 2 spanning pairs.
    by_contra! bad
    let span (U : Finset ℝ²) := affineSpan ℝ (U : Set ℝ²)
    obtain ⟨L, hL, few⟩ := exists_card_fiber_lt_of_card_lt_mul (f := span) bad
    obtain ⟨⟨p, _, q, _, _, rfl⟩, h⟩ := fin.mem_toFinset.mp hL
    let K := S.filter fun x => x ∈ affineSpan ℝ ({p,q} : Set ℝ²)
    have ke : (K : Set ℝ²) = (affineSpan ℝ {p,q} : Set ℝ²) ∩ S := by
      ext; simp [K, and_comm]
    rw [← ke, Set.ncard_coe_finset] at h
    apply (few.trans_le (Nat.choose_le_choose 2 h)).not_ge
    rw [← card_powersetCard 2 K]
    apply card_le_card
    intro U hU
    obtain ⟨sub, hu⟩ := mem_powersetCard.mp hU
    obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp hu
    exact mem_filter.mpr ⟨powersetCard_mono (filter_subset _ _) hU, by
      simpa [span] using affineSpan_pair_eq_of_mem_of_mem_of_ne
        (mem_filter.mp (sub (by simp))).2 (mem_filter.mp (sub (by simp))).2 ne⟩)
