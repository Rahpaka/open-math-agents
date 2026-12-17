import FormalConjectures.ErdosProblems.«668»

/-!
The four-point maximizer consists of two equilateral triangles sharing a side.
We keep the previous construction and its original credit to @TheWaler.
Cover the non-unit pairs by a singleton, even when there are none. The other
two vertices form a unit edge. Both endpoints of the exceptional pair then
lie at one of the two possible apex positions relative to that edge.
-/

namespace Q77

open Erdos668 Erdos90 Finset
open scoped EuclideanGeometry

noncomputable def e : ℂ ≃ᵢ ℝ² := Complex.orthonormalBasisOneI.repr.toIsometryEquiv

noncomputable def w : ℂ := ⟨1 / 2, √3 / 2⟩

noncomputable def w' : ℂ := ⟨1 / 2, -(√3 / 2)⟩

noncomputable def R : Finset ℝ² := {e w, e 0, e 1, e w'}

lemma N (z y : ℂ) : dist (e z) (e y) = 1 ↔ (z.re - y.re) ^ 2 + (z.im - y.im) ^ 2 = 1 := by
  rw [e.dist_eq, Complex.dist_eq_re_im, Real.sqrt_eq_one]

lemma D (a b : ℝ²) : dist (s(a, b)).out.1 (s(a, b)).out.2 = dist a b := by
  have h : s((s(a, b)).out.1, (s(a, b)).out.2) = s(a, b) := Quot.out_eq _
  rcases Sym2.eq_iff.1 h with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
    rw [h, h', dist_comm]

lemma Q (x : ℝ²) (h0 : dist (e 0) x = 1) (h1 : dist (e 1) x = 1) : x = e w ∨ x = e w' := by
  rw [dist_comm] at h0 h1
  refine EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
    (by simp) (show e 0 ≠ e 1 by simp) ?_ ?_ ?_ h0 ?_ ?_ h1 <;>
    norm_num [N, w, w', div_pow, Complex.ext_iff, CharZero.eq_neg_self_iff]

lemma M (u v : ℝ²) (h : dist u v = 1) : ∃ f : ℝ² ≃ᵢ ℝ², f (e 0) = u ∧ f (e 1) = v := by
  have hb : ‖e.symm v - e.symm u‖ = 1 := by rw [← dist_eq_norm, e.symm.dist_eq, dist_comm, h]
  exact ⟨e.symm.trans ((⟨(Equiv.mulLeft₀ (e.symm v - e.symm u)
    (norm_ne_zero_iff.1 (hb ▸ one_ne_zero))).trans (Equiv.addLeft (e.symm u)),
    isometry_iff_dist_eq.2 fun x y => by simp [dist_eq_norm, ← mul_sub, hb]⟩ : ℂ ≃ᵢ ℂ).trans e),
    by simp, by simp⟩

lemma C (S : Finset ℝ²) (hS : S.card = 4) : 5 ≤ unitDistNum S ↔
    ((S.offDiag.image Sym2.mk.uncurry).filter fun p => ¬dist p.out.1 p.out.2 = 1).card ≤ 1 := by
  have := card_filter_add_card_filter_not (s := S.offDiag.image Sym2.mk.uncurry)
    fun p : Sym2 ℝ² => dist p.out.1 p.out.2 = 1
  rw [Sym2.card_image_offDiag, hS, Nat.choose_two_right] at this
  rw [unitDistNum, show S.sym2.filter (fun p => dist p.out.1 p.out.2 = 1) =
    (S.offDiag.image Sym2.mk.uncurry).filter fun p => dist p.out.1 p.out.2 = 1 by
      ext p
      induction p with | _ x y => ?_
      have : dist x y = 1 → x ≠ y := by rintro h rfl; simp at h
      simp [D]
      aesop]
  omega

lemma I (f : ℝ² ≃ᵢ ℝ²) (A B : Finset ℝ²) (h : f '' A = B) : unitDistNum B = unitDistNum A := by
  obtain rfl : B = A.image f := coe_injective (by simp [h])
  rw [unitDistNum, unitDistNum, sym2_image, filter_image,
    card_image_of_injective _ (Sym2.map.injective f.injective)]
  congr 1
  refine filter_congr fun p _ => ?_
  induction p
  simp [D, f.dist_eq]

lemma G (S : Finset ℝ²) (hS : S.card = 4) (h5 : 5 ≤ unitDistNum S) :
    ∃ f : ℝ² ≃ᵢ ℝ², f '' {e w, e 0, e 1, e w'} = S := by
  -- Enlarge the non-unit pairs to a singleton even if there are none.
  obtain ⟨E, cover, sub, size⟩ := exists_subsuperset_card_eq
    (filter_subset _ _)
    ((C S hS).1 h5) (by rw [Sym2.card_image_offDiag, hS]; decide)
  obtain ⟨p, rfl⟩ := card_eq_one.mp size
  obtain ⟨⟨s,t⟩, hst, rfl⟩ := mem_image.mp (sub (mem_singleton_self p))
  obtain ⟨hs, ht, hst⟩ := mem_offDiag.mp hst
  have sub' : ({s,t} : Finset ℝ²) ⊆ S := by simp [insert_subset_iff, hs, ht]
  obtain ⟨u,v,huv,he⟩ := card_eq_two.mp (show (S \ {s,t}).card = 2 by
    rw [card_sdiff_of_subset sub', hS, card_pair hst])
  have hSe : S = {s,t,u,v} := by
    rw [← sdiff_union_of_subset sub', he]; ext; simp; tauto
  have good (a : ℝ²) (ha : a ∈ S \ {s,t}) (b) (hb : b ∈ S) (hab : a ≠ b) : dist a b = 1 := by
    by_contra h
    have eq : s(a,b) = s(s,t) := mem_singleton.mp (cover (mem_filter.mpr
      ⟨mem_image_of_mem _ (mem_offDiag.mpr ⟨(mem_sdiff.mp ha).1,hb,hab⟩), by rwa [D]⟩))
    exact (mem_sdiff.mp ha).2 (by simpa using (Sym2.eq_iff.mp eq).imp And.left And.left)
  have hu : u ∈ S \ {s,t} := by simp [he]
  have hv : v ∈ S \ {s,t} := by simp [he]
  have hU := good u hu
  have hV := good v hv
  simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hu hv
  obtain ⟨f, rfl, rfl⟩ := M _ _ (hU _ hv.1 huv)
  obtain ⟨s, rfl⟩ := f.surjective s
  obtain ⟨t, rfl⟩ := f.surjective t
  refine ⟨f, hSe ▸ ?_⟩
  rcases Q s (by rw [← f.dist_eq]; exact hU _ hs hu.2.1)
    (by rw [← f.dist_eq]; exact hV _ hs hv.2.1) with rfl | rfl <;>
  rcases Q t (by rw [← f.dist_eq]; exact hU _ ht hu.2.2)
    (by rw [← f.dist_eq]; exact hV _ ht hv.2.2) with rfl | rfl <;>
  first | exact absurd rfl hst | (ext; simp; tauto)

end Q77

open Q77 Erdos668 Erdos90 Finset

theorem OMA.solution : type_of% @Erdos668.erdos_668.variants.four_points := by
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have d : dist (e w) (e 0) = 1 ∧ dist (e w) (e 1) = 1 ∧ dist (e 0) (e 1) = 1 ∧
      dist (e 0) (e w') = 1 ∧ dist (e 1) (e w') = 1 := by norm_num [N, w, w', h3, div_pow]
  have hR : R.card = 4 := by norm_num [R, Complex.ext_iff, w, w', CharZero.eq_neg_self_iff]
  have h5 : 5 ≤ unitDistNum R := by
    refine (C R hR).2 ((card_le_card (t := {s(e w, e w')}) fun p hp => ?_).trans
      (card_singleton _).le)
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.1 (mem_filter.1 hp).1
    have hd := (mem_filter.1 hp).2
    simp only [mem_offDiag, R, mem_insert, mem_singleton] at hab
    rcases hab with ⟨rfl | rfl | rfl | rfl, rfl | rfl | rfl | rfl, hne⟩ <;>
      simp_all [D, dist_comm, Sym2.eq_swap]
  have hm : unitDistNum R = maxUnitDistances 4 := by
    refine le_antisymm (le_csSup (unitDistanceCounts_BddAbove 4) ⟨R, hR, rfl⟩)
      (csSup_le ⟨_, R, hR, rfl⟩ ?_)
    rintro _ ⟨S, hS, rfl⟩
    by_contra! h
    obtain ⟨f, hf⟩ := G S hS (by omega)
    exact h.ne (I f R S (by rw [← hf]; simp [R])).symm
  exact ⟨e w, e 0, e 1, e w', d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2, hR, fun B hB =>
    ⟨fun h => G B hB (by omega), fun ⟨f, hf⟩ => (I f R B (by rw [← hf]; simp [R])).trans hm⟩⟩
