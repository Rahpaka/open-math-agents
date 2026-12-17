import OMAReductions.R_Erdos425_erdos_425_parts_ii_R3

open Finset

theorem OMA.solution : OMA.R_Erdos425_erdos_425_parts_ii_R3.H1 := by
  intro A P b hP hA
  let N := fun p : ℕ => (Icc 1 b).filter (fun x => p * x ∈ A)
  -- A shared pair would give equal products on the two diagonals.
  have dis : (P : Set ℕ).PairwiseDisjoint (fun p => (N p).powersetCard 2) := by
    intro p hp q hq ne
    refine disjoint_left.mpr fun S h k => ?_
    obtain ⟨u, c⟩ := mem_powersetCard.mp h
    obtain ⟨v, -⟩ := mem_powersetCard.mp k
    obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp c
    simp only [insert_subset_iff, singleton_subset_iff, N, mem_filter, mem_Icc] at u v
    obtain ⟨pr, big⟩ := hP p hp
    have sep {i j : ℕ} (hj : 1 ≤ j ∧ j ≤ b) : p*i ≠ q*j := by
      intro e
      rcases pr.dvd_mul.mp (show p ∣ q*j from ⟨i, e.symm⟩) with d | d
      · exact ne ((Nat.prime_dvd_prime_iff_eq pr (hP q hq).1).mp d)
      · exact (not_lt_of_ge (Nat.le_of_dvd hj.1 d)) (hj.2.trans_lt big)
    have a : p*x ≠ q*y := sep u.2.1
    have d : p*y ≠ q*x := sep u.1.1
    have eq := hA (insert_subset u.1.2 (singleton_subset_iff.mpr v.2.2))
      (insert_subset u.2.2 (singleton_subset_iff.mpr v.1.2))
      (card_pair a) (card_pair d) (by rw [prod_pair a, prod_pair d]; simp only [id]; ring)
    have mem : p*x ∈ ({p*y,q*x} : Finset ℕ) := eq ▸ mem_insert_self _ _
    rcases mem_insert.mp mem with e | e
    · exact xy (Nat.eq_of_mul_eq_mul_left pr.pos e)
    · exact ne (Nat.eq_of_mul_eq_mul_right u.1.1.1 (mem_singleton.mp e))
  have pairs := card_le_card (show (P.biUnion fun p => (N p).powersetCard 2) ⊆
      (Icc 1 b).powersetCard 2 from
    biUnion_subset.mpr fun p _ => powersetCard_mono (filter_subset _ _))
  rw [card_biUnion dis, card_powersetCard, Nat.card_Icc] at pairs
  have cost (n : ℕ) : n ≤ 1 + n.choose 2 := by
    cases n with
    | zero => simp
    | succ n => rw [Nat.choose_succ_succ n 1, Nat.choose_one_right]; omega
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ p ∈ P, (1 + ((N p).powersetCard 2).card) := by
      apply sum_le_sum
      intro p _
      rw [card_powersetCard]
      exact card_image_le.trans (cost _)
    _ ≤ P.card + b.choose 2 := by
      rw [sum_add_distrib]
      simpa using Nat.add_le_add_left pairs P.card
