module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Clader, Chiara Damiolini, Christopher
   Eur, Daoji Huang, Shiyue Li, "Multimatroids and Rational Curves with Cyclic Action",
   arXiv:2311.09314, https://arxiv.org/abs/2311.09314v2, DOI:
   https://doi.org/10.1093/imrn/rnae069. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09314.PsiClassForgetful
public import Papers.arxiv_2311_09314.HallRadoMixedVolume

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Geometric Intersection Proofs: Pairwise Disjoint and Non-Strictly Nested Chains

Formalizes Remark 6.7 (`coloredDeg_prod_hClass_of_pairwise_disjoint`), Lemma 6.8 (`lem:hSsquared`,
`hClass_sq`), and Proposition 6.9 (`prop:nonstrictlynested`, `coloredDeg_prod_hClass_of_monotone`)
of Section 6.2 of Clader, Damiolini, Eur, Huang, and Li, *Multimatroids and Rational Curves with
Cyclic Action* (`arXiv:2311.09314`, compiled source `CDEHLV2.tex`), giving independent geometric
Chow-ring proofs of special cases of Theorem A via stellahedral psi-class pullbacks, forgetful
morphisms, and star fans.

## Main declarations

- `coloredDeg_prod_hClass_of_pairwise_disjoint` (Remark 6.7).
- `hClass_sq` (`lem:hSsquared`).
- `coloredDeg_prod_hClass_of_monotone` (`prop:nonstrictlynested`).

## Formalization Notes

See `ColoredFan.lean` and `ColoredChow.lean` for the standing Section 2 assumption
`∀ i, 2 ≤ (fiber π i).card`.
-/

public section

namespace Papers.arxiv_2311_09314

open Multimatroid SimplicialFan

/-! ### 1. Upper-Star Homomorphism & Remark 6.7 (Pairwise Disjoint Sets) -/

section PairwiseDisjoint

private lemma dite_of_pos {P : Prop} [Decidable P] {α : Type*} (f : P → α) (b : α) (h : P) :
    (if h' : P then f h' else b) = f h := by split_ifs; rfl

section UpperStarHom

variable {E ι : Type} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]

private abbrev upperColor (π : E → ι) (R : NonemptyColored π) :
    {e : E // π e ∉ R.1.1.image π} → {i : ι // i ∉ R.1.1.image π} :=
  subColor π (· ∉ R.1.1.image π)

omit [DecidableEq E] [Fintype ι] in
private lemma hfibUpper (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (R : NonemptyColored π) :
    ∀ i : {i : ι // i ∉ R.1.1.image π}, 2 ≤ (fiber (upperColor π R) i).card :=
  hfibSub π hfib (· ∉ R.1.1.image π)

private noncomputable abbrev UFan (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (R : NonemptyColored π) := coloredFan (upperColor π R) (hfibUpper π hfib R)

private def upperStarRay (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (R : NonemptyColored π) (U : NonemptyColored (upperColor π R)) :
    (coloredFan π hfib).StarVert R :=
  let W : NonemptyColored π := ⟨⟨R.1.1 ∪ U.1.1.map (.subtype _), fun _ hx _ hy hxy ↦ by
    rcases Finset.mem_union.mp hx with hxR | hxU <;> rcases Finset.mem_union.mp hy with hyR | hyU
    · exact R.1.isColored hxR hyR hxy
    · obtain ⟨y', _, rfl⟩ := Finset.mem_map.mp hyU
      exact absurd (hxy ▸ Finset.mem_image_of_mem π hxR) y'.2
    · obtain ⟨x', _, rfl⟩ := Finset.mem_map.mp hxU
      exact absurd (hxy.symm ▸ Finset.mem_image_of_mem π hyR) x'.2
    · obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hxU
      obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hyU
      exact congrArg Subtype.val (U.1.isColored hx' hy' (Subtype.ext hxy))⟩,
    R.2.mono Finset.subset_union_left⟩
  ⟨W, fun hEq ↦ let ⟨x, hx⟩ := U.2; x.2 <| Finset.mem_image_of_mem π <|
      (congrArg (fun S : NonemptyColored π ↦ x.1 ∈ S.1.1) hEq).mp
        (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨x, hx, rfl⟩)),
    (mem_coloredFan_cones_iff π hfib).mpr fun A hA B hB ↦ by
      rcases Finset.mem_insert.mp hA with rfl | hA' <;>
        rcases Finset.mem_insert.mp hB with rfl | hB'
      · exact Or.inl le_rfl
      · rw [Finset.mem_singleton.mp hB']; exact Or.inl Finset.subset_union_left
      · rw [Finset.mem_singleton.mp hA']; exact Or.inr Finset.subset_union_left
      · rw [Finset.mem_singleton.mp hA', Finset.mem_singleton.mp hB']; exact Or.inl le_rfl⟩

private lemma upperStarRay_injective (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (R : NonemptyColored π) : Function.Injective (upperStarRay π hfib R) := fun U₁ U₂ hEq ↦ by
  have hset := congrArg (fun W : (coloredFan π hfib).StarVert R ↦ W.1.1.1) hEq
  change R.1.1 ∪ U₁.1.1.map (.subtype _) = R.1.1 ∪ U₂.1.1.map (.subtype _) at hset
  ext x
  have hxR : x.1 ∉ R.1.1 := fun hm ↦ x.2 (Finset.mem_image_of_mem π hm)
  have hiff := eq_iff_iff.mp (congrArg (fun s : Finset E ↦ x.1 ∈ s) hset)
  simp only [Finset.mem_union, hxR, false_or, Finset.mem_map, Function.Embedding.coe_subtype,
    Subtype.exists, exists_and_right, exists_eq_right] at hiff
  exact ⟨fun hx ↦ (hiff.mp ⟨x.2, hx⟩).2, fun hx ↦ (hiff.mpr ⟨x.2, hx⟩).2⟩

private lemma exists_upperStarRay_of_subset (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (R W : NonemptyColored π) (hRW : R.1.1 ⊆ W.1.1) (hWne : W ≠ R) :
    ∃ U : NonemptyColored (upperColor π R), (upperStarRay π hfib R U).1 = W := by
  have hnot_im : ∀ e ∈ W.1.1, e ∉ R.1.1 → π e ∉ R.1.1.image π := fun e heW heR hm ↦
    let ⟨r, hr, hpr⟩ := Finset.mem_image.mp hm; heR (W.1.isColored (hRW hr) heW hpr ▸ hr)
  obtain ⟨e₀, he₀W, he₀R⟩ := Finset.exists_of_ssubset
    (lt_of_le_of_ne hRW fun hEq ↦ hWne (Subtype.ext (ColoredFinset.ext hEq.symm)))
  refine ⟨⟨subColored π (· ∉ R.1.1.image π) W.1, ⟨⟨e₀, hnot_im e₀ he₀W he₀R⟩,
    (mem_subColored_iff π _ W.1 _).mpr he₀W⟩⟩, Subtype.ext (ColoredFinset.ext ?_)⟩
  change R.1.1 ∪ (subColored π (· ∉ R.1.1.image π) W.1).1.map (.subtype _) = W.1.1
  ext e
  simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists,
    exists_and_right, exists_eq_right]
  refine ⟨fun h ↦ h.elim (fun hR ↦ hRW hR) fun ⟨_, hm⟩ ↦ (mem_subColored_iff π _ W.1 _).mp hm,
    fun heW ↦ ?_⟩
  by_cases heR : e ∈ R.1.1
  · exact Or.inl heR
  · exact Or.inr ⟨hnot_im e heW heR, (mem_subColored_iff π _ W.1 _).mpr heW⟩

private noncomputable def upperStarHom (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (R : NonemptyColored π) :
    (UFan π hfib R).ChowRing →ₐ[ℝ] ((coloredFan π hfib).star R).ChowRing :=
  (UFan π hfib R).liftChowHom
    (fun U ↦ ((coloredFan π hfib).star R).rayClass (upperStarRay π hfib R U))
    (fun τ'' hτ'' ↦ by
      rw [mem_coloredFan_cones_iff, isColoredChain_iff] at hτ''; push Not at hτ''
      obtain ⟨U₁, hU₁, U₂, hU₂, h12, h21⟩ := hτ''
      have hne : U₁ ≠ U₂ := fun h ↦ h12 (h ▸ le_rfl)
      refine prod_eq_zero_of_pair hU₁ hU₂ hne ?_
      have extract : ∀ {A B : NonemptyColored (upperColor π R)},
          (upperStarRay π hfib R A).1.1.1 ⊆ (upperStarRay π hfib R B).1.1.1 → A.1.1 ⊆ B.1.1 :=
        fun hsub x hx ↦ by
          rcases Finset.mem_union.mp (hsub (Finset.mem_union_right _
            (Finset.mem_map.mpr ⟨x, hx, rfl⟩))) with hxR | hxU
          · exact absurd (Finset.mem_image_of_mem π hxR) x.2
          · obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hxU; exact Subtype.ext hyx ▸ hy
      have hnot : ({upperStarRay π hfib R U₁, upperStarRay π hfib R U₂} :
          Finset ((coloredFan π hfib).StarVert R)) ∉ ((coloredFan π hfib).star R).cones := by
        rw [mem_star_cones_iff, insert_starLift_pair, mem_coloredFan_cones_iff, isColoredChain_iff]
        exact fun h ↦ (h (upperStarRay π hfib R U₁).1 (by simp)
          (upperStarRay π hfib R U₂).1 (by simp)).elim (fun h ↦ h12 (extract h))
          (fun h ↦ h21 (extract h))
      have hcm := ((coloredFan π hfib).star R).coneMonomial_eq_zero_of_notMem hnot
      rwa [SimplicialFan.coneMonomial_def,
        Finset.prod_pair (fun h ↦ hne (upperStarRay_injective π hfib R h))] at hcm)
    (fun f'' hf'' ↦ by
      obtain ⟨w'', hw'', hf''_eq⟩ := (mem_coloredFan_linForms_iff _ _ f'').mp hf''
      let w : E → ℝ := fun e ↦ if h : π e ∉ R.1.1.image π then w'' ⟨e, h⟩ else 0
      let f : NonemptyColored π → ℝ := fun W ↦ ∑ e ∈ W.1.1, w e
      rw [← ((coloredFan π hfib).star R).sum_smul_rayClass_eq_zero
        ((mem_star_linForms_iff _ R).mpr ⟨f, (mem_coloredFan_linForms_iff π hfib f).mpr
          ⟨w, extendWeight_sum_fiber π (· ∉ R.1.1.image π) w'' hw'', fun _ ↦ rfl⟩,
          Finset.sum_eq_zero fun e he ↦ dite_eq_right_iff.mpr fun h ↦
            absurd (Finset.mem_image_of_mem π he) h, fun _ ↦ rfl⟩)]
      have hsum_hi : ∑ W : (coloredFan π hfib).StarVert R,
            f W.1 • ((coloredFan π hfib).star R).rayClass W =
          ∑ W ∈ Finset.univ.filter fun W : (coloredFan π hfib).StarVert R ↦ R.1.1 ⊆ W.1.1.1,
            f W.1 • ((coloredFan π hfib).star R).rayClass W := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun W _ hnot ↦ ?_
        have hW_sub : W.1.1.1 ⊆ R.1.1 :=
          ((mem_coloredFan_cones_iff π hfib).mp W.2.2 W.1 (by simp) R (by simp)).resolve_right
            fun hm ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
        rw [show f W.1 = 0 from Finset.sum_eq_zero fun e he ↦ dite_eq_right_iff.mpr fun h ↦
          absurd (Finset.mem_image_of_mem π (hW_sub he)) h, zero_smul]
      rw [hsum_hi]
      refine Finset.sum_nbij (upperStarRay π hfib R)
        (fun U _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩)
        (fun _ _ _ _ h ↦ upperStarRay_injective π hfib R h)
        (fun W hW ↦ by
          obtain ⟨U, hUW⟩ := exists_upperStarRay_of_subset π hfib R W.1
            (Finset.mem_filter.mp hW).2 W.2.1
          exact ⟨U, Finset.mem_univ _, Subtype.ext hUW⟩)
        (fun U _ ↦ by
          congr 1; dsimp only [f]; rw [hf''_eq U]
          have hdisj : Disjoint R.1.1 (U.1.1.map (.subtype _)) := Finset.disjoint_left.mpr
            fun e heR heU ↦ let ⟨x, _, hx⟩ := Finset.mem_map.mp heU
              x.2 (Finset.mem_image.mpr ⟨e, heR, congrArg π hx.symm⟩)
          change ∑ e' ∈ U.1.1, w'' e' = ∑ e ∈ R.1.1 ∪ U.1.1.map (.subtype _), w e
          rw [Finset.sum_union hdisj, Finset.sum_eq_zero fun e he ↦
              dite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_image_of_mem π he) h,
            zero_add, Finset.sum_map]
          exact Finset.sum_congr rfl fun x _ ↦
            (dite_of_pos (fun h : π x.1 ∉ R.1.1.image π ↦ w'' ⟨x.1, h⟩) 0 x.2).symm))

private lemma starPull_hClass_of_disjoint (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    {R : NonemptyColored π} {S : ColoredFinset π} (hdisj : Disjoint R.1.1 S.1) :
    (coloredFan π hfib).starPull R (hClass π hfib S) = upperStarHom π hfib R
        (hClass (upperColor π R) (hfibUpper π hfib R) (subColored π (· ∉ R.1.1.image π) S)) := by
  rw [hClass_eq_sum, hClass_eq_sum, map_sum, map_sum]
  have hL : ∑ W : NonemptyColored π with (W.1.1 ∩ S.1).Nonempty,
        (coloredFan π hfib).starPull R ((coloredFan π hfib).rayClass W) =
      ∑ W ∈ Finset.univ.filter fun W : NonemptyColored π ↦ (W.1.1 ∩ S.1).Nonempty ∧ W ≠ R ∧
          ({R, W} : Finset (NonemptyColored π)) ∈ (coloredFan π hfib).cones,
        (coloredFan π hfib).starPull R ((coloredFan π hfib).rayClass W) := by
    symm
    refine Finset.sum_subset (fun W hW ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hW).2.1⟩) fun W hW hnot ↦ ?_
    have hWS := (Finset.mem_filter.mp hW).2
    have hWne : W ≠ R := fun hEq ↦ let ⟨_, he⟩ := hWS
      Finset.disjoint_left.mp hdisj (hEq ▸ (Finset.mem_inter.mp he).1) (Finset.mem_inter.mp he).2
    exact (coloredFan π hfib).starPull_rayClass_of_notMem R W hWne
      fun hc ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWS, hWne, hc⟩)
  rw [hL]; symm
  refine Finset.sum_nbij (fun U ↦ (upperStarRay π hfib R U).1)
    (fun U hU ↦ by
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hU).2
      obtain ⟨hxU, hxS⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨x.1, Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_map.mpr ⟨x, hxU, rfl⟩),
          (mem_subColored_iff π (· ∉ R.1.1.image π) S x).mp hxS⟩⟩,
        (upperStarRay π hfib R U).2.1, (upperStarRay π hfib R U).2.2⟩)
    (fun _ _ _ _ h ↦ upperStarRay_injective π hfib R (Subtype.ext h))
    (fun W hW ↦ by
      obtain ⟨hWS, hWne, hcone⟩ := (Finset.mem_filter.mp hW).2
      have hRW : R.1.1 ⊆ W.1.1 :=
        ((mem_coloredFan_cones_iff π hfib).mp hcone R (by simp) W (by simp)).resolve_right
          fun hWR ↦ let ⟨_, he⟩ := hWS; Finset.disjoint_left.mp hdisj
            (hWR (Finset.mem_inter.mp he).1) (Finset.mem_inter.mp he).2
      obtain ⟨U, hUW⟩ := exists_upperStarRay_of_subset π hfib R W hRW hWne
      obtain ⟨e, he⟩ := hWS; obtain ⟨heW, heS⟩ := Finset.mem_inter.mp he
      have hm : e ∈ (upperStarRay π hfib R U).1.1.1 := hUW ▸ heW
      change e ∈ R.1.1 ∪ U.1.1.map (.subtype _) at hm
      obtain ⟨x, hxU, rfl⟩ := Finset.mem_map.mp ((Finset.mem_union.mp hm).resolve_left
        fun hmR ↦ Finset.disjoint_left.mp hdisj hmR heS)
      exact ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨x, Finset.mem_inter.mpr ⟨hxU, (mem_subColored_iff π (· ∉ R.1.1.image π) S x).mpr heS⟩⟩⟩,
        hUW⟩)
    (fun U _ ↦ ((UFan π hfib R).liftChowHom_rayClass _ _ _ U).trans
      ((coloredFan π hfib).starPull_rayClass_of_mem R (upperStarRay π hfib R U)).symm)

private lemma coloredDeg_prod_hClass_mul_rayClass_eq_zero (π : E → ι)
    (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) {m : ℕ} (hn : Fintype.card ι = m + 1)
    (S : Fin m → NonemptyColored π) (hpair : Pairwise fun i j ↦ Disjoint (S i).1.1 (S j).1.1)
    {T : NonemptyColored π} (hdisjT : ∀ i : Fin m, Disjoint (S i).1.1 T.1.1)
    {R : NonemptyColored π} (hRcard : 2 ≤ (R.1.1 ∩ T.1.1).card) :
    coloredDeg π hfib ⟨(coloredFan π hfib).rayClass R * ∏ i : Fin m, hClass π hfib (S i).1, by
        have hm := SetLike.GradedMul.mul_mem ((coloredFan π hfib).rayClass_mem_one R)
          (prod_hClass_finset_mem_piece π hfib Finset.univ (fun i ↦ (S i).1))
        simpa [Finset.card_univ, Fintype.card_fin, coloredFan_dim, hn, add_comm] using hm⟩ = 0 := by
  let I_hi : Finset (Fin m) := Finset.univ.filter fun i ↦ Disjoint R.1.1 (S i).1.1
  let I_lo : Finset (Fin m) := Finset.univ.filter fun i ↦ ¬ Disjoint R.1.1 (S i).1.1
  have hI_sum : I_lo.card + I_hi.card = m := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (fun i ↦ Disjoint R.1.1 (S i).1.1)
    rw [Finset.card_univ, Fintype.card_fin] at h
    change I_hi.card + I_lo.card = m at h
    omega
  have hlo_pick : ∀ i : Fin m, i ∈ I_lo → ∃ e ∈ R.1.1 \ T.1.1, e ∈ (S i).1.1 := fun i hi ↦ by
    obtain ⟨e, heR, heS⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
    exact ⟨e, Finset.mem_sdiff.mpr ⟨heR, Finset.disjoint_left.mp (hdisjT i) heS⟩, heS⟩
  obtain ⟨e_R, _⟩ := R.2
  have hlo_le : I_lo.card ≤ (R.1.1 \ T.1.1).card :=
    Finset.card_le_card_of_injOn (fun i ↦ if h : i ∈ I_lo then (hlo_pick i h).choose else e_R)
      (fun i hi ↦ by
        simp only [Finset.mem_coe.mp hi, ↓reduceDIte]
        exact (hlo_pick i hi).choose_spec.1)
      (fun i₁ hi₁ i₂ hi₂ hEq ↦ by_contra fun hne ↦ by
        simp only [Finset.mem_coe] at hi₁ hi₂
        simp only [hi₁, hi₂, ↓reduceDIte] at hEq
        exact Finset.disjoint_left.mp (hpair hne) (hlo_pick i₁ hi₁).choose_spec.2
          (hEq ▸ (hlo_pick i₂ hi₂).choose_spec.2))
  have hsplit_R := Finset.card_inter_add_card_sdiff R.1.1 T.1.1
  have hlt_hi : (UFan π hfib R).dim < I_hi.card := by
    rw [coloredFan_dim]
    have h1 := Fintype.card_subtype_compl (fun i : ι ↦ i ∈ R.1.1.image π)
    rw [Fintype.card_coe, Finset.card_image_of_injOn R.1.isColored, hn] at h1
    have := hn ▸ R.card_le; omega
  have hpart : ∏ i : Fin m, hClass π hfib (S i).1 =
      (∏ i ∈ I_lo, hClass π hfib (S i).1) * ∏ i ∈ I_hi, hClass π hfib (S i).1 := by
    rw [← show I_lo ∪ I_hi = Finset.univ from by ext i; simp [I_lo, I_hi, em'],
      Finset.prod_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        simp only [I_lo, I_hi, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact h1 h2)]
  have hpull0 : (coloredFan π hfib).starPull R (∏ i ∈ I_hi, hClass π hfib (S i).1) = 0 := by
    rw [map_prod, show ∏ i ∈ I_hi, (coloredFan π hfib).starPull R (hClass π hfib (S i).1) =
        upperStarHom π hfib R (∏ i ∈ I_hi, hClass (upperColor π R) (hfibUpper π hfib R)
          (subColored π (· ∉ R.1.1.image π) (S i).1)) from by
      rw [map_prod]
      exact Finset.prod_congr rfl fun i hi ↦
        starPull_hClass_of_disjoint π hfib (Finset.mem_filter.mp hi).2]
    have hmem := prod_hClass_finset_mem_piece (upperColor π R) (hfibUpper π hfib R) I_hi
      (fun i ↦ subColored π (· ∉ R.1.1.image π) (S i).1)
    rw [(UFan π hfib R).piece_eq_bot_of_gt hlt_hi] at hmem
    rw [(Submodule.mem_bot ℝ).mp hmem, map_zero]
  let y : (coloredFan π hfib).piece ((coloredFan π hfib).dim - 1) :=
    ⟨∏ i : Fin m, hClass π hfib (S i).1, by
      simpa [Finset.card_univ, Fintype.card_fin, coloredFan_dim, hn] using
        prod_hClass_finset_mem_piece π hfib Finset.univ (fun i ↦ (S i).1)⟩
  exact ((coloredFan π hfib).balancedDeg_rayClass_mul (isBalanced_coloredFan π hfib) R y).trans
    (by
      rw [show (⟨(coloredFan π hfib).starPull R y.1,
          (coloredFan π hfib).starPull_mem_piece R y.2⟩ :
        ((coloredFan π hfib).star R).piece ((coloredFan π hfib).star R).dim) = 0 from
        Subtype.ext (by dsimp only [y]; rw [hpart, map_mul, hpull0, mul_zero]; rfl), map_zero])

private lemma coloredDeg_hClass_mul (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    {P : (coloredFan π hfib).ChowRing}
    (hP : P ∈ (coloredFan π hfib).piece ((coloredFan π hfib).dim - 1))
    (hpos : 1 ≤ (coloredFan π hfib).dim) (S : ColoredFinset π) :
    coloredDeg π hfib ⟨hClass π hfib S * P, by
      have hm := SetLike.GradedMul.mul_mem (hClass_mem_piece_one π hfib S) hP
      rwa [Nat.add_sub_of_le hpos] at hm⟩ =
      ∑ R : NonemptyColored π with (R.1.1 ∩ S.1).Nonempty,
        coloredDeg π hfib ⟨(coloredFan π hfib).rayClass R * P, by
          have hm := SetLike.GradedMul.mul_mem ((coloredFan π hfib).rayClass_mem_one R) hP
          rwa [Nat.add_sub_of_le hpos] at hm⟩ := by
  rw [← map_sum]; congr 1
  exact Subtype.ext (by simp only [Submodule.coe_sum]; rw [hClass_eq_sum, Finset.sum_mul])

end UpperStarHom

private lemma coloredDeg_prod_hClass_of_pairwise_disjoint_aux :
    ∀ (n : ℕ) {E ι : Type} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]
      (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (hn : Fintype.card ι = n)
      (S : Fin n → NonemptyColored π), (Pairwise fun i j ↦ Disjoint (S i).1.1 (S j).1.1) →
      coloredDeg π hfib ⟨∏ i : Fin n, hClass π hfib (S i).1,
          prod_hClass_fin_mem_piece π hfib hn (fun i ↦ (S i).1)⟩ =
        ((Finset.univ.filter fun f : Fin n → E ↦
          (∀ i, f i ∈ (S i).1.1) ∧ Function.Injective (fun i ↦ π (f i))).card : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro E ι _ _ _ _ π hfib hn S _
    have hcone : (∏ i : Fin 0, hClass π hfib (S i).1) = (coloredFan π hfib).coneMonomial ∅ := by
      simp [SimplicialFan.coneMonomial_empty]
    have hR : (Finset.univ.filter fun f : Fin 0 → E ↦
        (∀ i, f i ∈ (S i).1.1) ∧ Function.Injective (fun i ↦ π (f i))).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨Fin.elim0, ?_⟩
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim f Fin.elim0,
        fun _ ↦ ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
    rw [(congrArg (coloredDeg π hfib) (Subtype.ext hcone)).trans
      (coloredDeg_coneMonomial π hfib (isColoredChain_empty π) (by simp [hn])), hR]
    norm_num
  | succ m ih =>
    intro E ι _ _ _ _ π hfib hn S hpair
    let last := Fin.last m
    let P : (coloredFan π hfib).ChowRing := ∏ i : Fin m, hClass π hfib (S i.castSucc).1
    have hpos : 1 ≤ (coloredFan π hfib).dim := by rw [coloredFan_dim, hn]; omega
    have hP_mem : P ∈ (coloredFan π hfib).piece ((coloredFan π hfib).dim - 1) := by
      simpa [Finset.card_univ, Fintype.card_fin, coloredFan_dim, hn] using
        prod_hClass_finset_mem_piece π hfib Finset.univ (fun i : Fin m ↦ (S i.castSucc).1)
    let degSing : E → ℝ := fun a ↦ coloredDeg π hfib
      ⟨hClass π hfib (ColoredFinset.singleton π a) * P, by
        have hm := SetLike.GradedMul.mul_mem
          (hClass_mem_piece_one π hfib (ColoredFinset.singleton π a)) hP_mem
        rwa [Nat.add_sub_of_le hpos] at hm⟩
    have hprod_split : ∏ i : Fin (m + 1), hClass π hfib (S i).1 =
        hClass π hfib (S last).1 * P := by rw [Fin.prod_univ_castSucc, mul_comm]
    have hdeg_split : coloredDeg π hfib ⟨hClass π hfib (S last).1 * P, by
        simpa [← hprod_split] using prod_hClass_fin_mem_piece π hfib hn (fun i ↦ (S i).1)⟩ =
        ∑ a ∈ (S last).1.1, degSing a := by
      rw [coloredDeg_hClass_mul π hfib hP_mem hpos (S last).1]
      simp_rw [degSing, coloredDeg_hClass_mul π hfib hP_mem hpos _, Finset.sum_filter]
      symm; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun R _ ↦ ?_
      have hswap : (∑ a ∈ (S last).1.1,
            if (R.1.1 ∩ (ColoredFinset.singleton π a).1).Nonempty
            then coloredDeg π hfib ⟨(coloredFan π hfib).rayClass R * P, by
              have hm := SetLike.GradedMul.mul_mem ((coloredFan π hfib).rayClass_mem_one R) hP_mem
              rwa [Nat.add_sub_of_le hpos] at hm⟩ else 0) =
          ((R.1.1 ∩ (S last).1.1).card : ℝ) * coloredDeg π hfib
            ⟨(coloredFan π hfib).rayClass R * P, by
              have hm := SetLike.GradedMul.mul_mem ((coloredFan π hfib).rayClass_mem_one R) hP_mem
              rwa [Nat.add_sub_of_le hpos] at hm⟩ := by
        rw [← Finset.sum_filter, show (S last).1.1.filter
            (fun a ↦ (R.1.1 ∩ (ColoredFinset.singleton π a).1).Nonempty) = R.1.1 ∩ (S last).1.1 by
          ext a; simp [ColoredFinset.coe_singleton, Finset.Nonempty, and_comm],
          Finset.sum_const, nsmul_eq_mul]
      rw [hswap]
      by_cases hne : (R.1.1 ∩ (S last).1.1).Nonempty
      · have hpos' := Finset.card_pos.mpr hne
        rcases Nat.lt_or_ge (R.1.1 ∩ (S last).1.1).card 2 with hlt | hge
        · simp [hne, show (R.1.1 ∩ (S last).1.1).card = 1 by omega]
        · simp [hne, P, coloredDeg_prod_hClass_mul_rayClass_eq_zero π hfib hn
            (fun i ↦ S i.castSucc) (fun _ _ h ↦ hpair (Fin.castSucc_injective m |>.ne h))
            (fun i ↦ hpair (Fin.castSucc_lt_last i).ne) hge]
      · simp [hne, Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)]
    have hstep_a : ∀ a ∈ (S last).1.1, degSing a =
        ((Finset.univ.filter fun g : Fin m → {e : E // π e ≠ π a} ↦
          (∀ i, g i ∈ (restrictColored π (π a) (S i.castSucc).1).1) ∧
          Function.Injective (fun i ↦ forgetColor π (π a) (g i))).card : ℝ) := fun a _ ↦ by
      let k := π a
      have hcard' : Fintype.card {i : ι // i ≠ k} = m := by
        have := card_forgetColor_succ k; omega
      change coloredDeg π hfib ⟨hClass π hfib (ColoredFinset.singleton π a) * P, _⟩ = _
      rw [coloredDeg_prod_hClass_eq_induction π hfib hn a (fun i ↦ (S i.castSucc).1)]
      by_cases hall : ∀ i : Fin m, (restrictColored π k (S i.castSucc).1).1.Nonempty
      · exact ih (forgetColor π k) (hfibForget π hfib k) hcard'
          (fun i ↦ ⟨restrictColored π k (S i.castSucc).1, hall i⟩)
          fun i j hij ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
            Finset.disjoint_left.mp (hpair (Fin.castSucc_injective m |>.ne hij))
              ((mem_restrictColored_iff π k (S i.castSucc).1 x).mp hx₁)
              ((mem_restrictColored_iff π k (S j.castSucc).1 x).mp hx₂)
      · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
        have hprod0 : ∏ i : Fin m, hClass (forgetColor π k) (hfibForget π hfib k)
            (restrictColored π k (S i.castSucc).1) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀)
            (by rw [show restrictColored π k (S i₀.castSucc).1 = ⊥ from ColoredFinset.ext hi₀,
              hClass_bot])
        rw [(congrArg (coloredDeg (forgetColor π k) (hfibForget π hfib k))
          (Subtype.ext hprod0)).trans (map_zero _), show (Finset.univ.filter
            fun g : Fin m → {e : E // π e ≠ k} ↦
              (∀ i, g i ∈ (restrictColored π k (S i.castSucc).1).1) ∧
              Function.Injective (fun i ↦ forgetColor π k (g i))) = ∅ from
            Finset.eq_empty_iff_forall_notMem.mpr fun g hg ↦
              Finset.notMem_empty _ (hi₀ ▸ (Finset.mem_filter.mp hg).2.1 i₀), Finset.card_empty]
        norm_num
    rw [(congrArg (coloredDeg π hfib) (Subtype.ext hprod_split)).trans hdeg_split,
      Finset.sum_congr rfl hstep_a, ← Nat.cast_sum]
    congr 1
    let F_all : Finset (Fin (m + 1) → E) := Finset.univ.filter fun f ↦
      (∀ i, f i ∈ (S i).1.1) ∧ Function.Injective (fun i ↦ π (f i))
    rw [Finset.card_eq_sum_card_fiberwise (s := F_all) (t := (S last).1.1)
      (f := fun f ↦ f last) (fun f hf ↦ (Finset.mem_filter.mp hf).2.1 last)]
    refine Finset.sum_congr rfl fun a ha ↦ Finset.card_nbij (fun g ↦ Fin.snoc (fun i ↦ (g i).1) a)
      (fun g hg ↦ by
        obtain ⟨hgmem, hginj⟩ := (Finset.mem_filter.mp hg).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.lastCases (by simpa [Fin.snoc_last] using ha) fun i ↦ by
            simpa [Fin.snoc_castSucc] using
              (mem_restrictColored_iff π (π a) (S i.castSucc).1 (g i)).mp (hgmem i),
          Fin.lastCases (Fin.lastCases (fun _ ↦ rfl) fun j' h ↦ by
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at h; exact absurd h.symm (g j').2)
            fun i' ↦ Fin.lastCases (fun h ↦ by
              simp only [Fin.snoc_castSucc, Fin.snoc_last] at h; exact absurd h (g i').2)
              fun j' h ↦ by
                simp only [Fin.snoc_castSucc] at h
                exact congrArg Fin.castSucc (hginj (Subtype.ext h))⟩, Fin.snoc_last _ _⟩)
      (fun _ _ _ _ hEq ↦ funext fun i ↦ Subtype.ext (by
        simpa [Fin.snoc_castSucc] using congrFun hEq i.castSucc))
      (fun f hf ↦ by
        obtain ⟨hf_all, hflast⟩ := Finset.mem_filter.mp hf
        obtain ⟨hfmem, hfinj⟩ := (Finset.mem_filter.mp hf_all).2
        have hne : ∀ i : Fin m, π (f i.castSucc) ≠ π a := fun i hEq ↦
          (Fin.castSucc_lt_last i).ne (hfinj (hEq.trans (congrArg π hflast.symm)))
        refine ⟨fun i ↦ ⟨f i.castSucc, hne i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun i ↦ (mem_restrictColored_iff π (π a) (S i.castSucc).1 _).mpr (hfmem i.castSucc),
          fun i j h ↦ Fin.castSucc_injective m (hfinj (congrArg Subtype.val h))⟩, ?_⟩
        ext i; refine Fin.lastCases (by simpa [Fin.snoc_last] using hflast.symm)
          (fun i' ↦ by simp [Fin.snoc_castSucc]) i)

variable {E ι : Type} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]

/-- **Remark 6.7**: when `S_0, …, S_{n-1}` are pairwise disjoint, a direct geometric induction in
`A^*(Σ^π)` (via `coloredDeg_prod_hClass_eq_induction` and `starPull`) proves
`∫_{Σ^π} ∏_i h_{S_i} = |T_π(S_0, …, S_{n-1})|`. -/
theorem coloredDeg_prod_hClass_of_pairwise_disjoint (π : E → ι)
    (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (S : Fin (Fintype.card ι) → NonemptyColored π)
    (hpair : Pairwise fun i j ↦ Disjoint (S i).1.1 (S j).1.1) :
    coloredDeg π hfib ⟨∏ i : Fin (Fintype.card ι), hClass π hfib (S i).1,
        prod_hClass_fin_mem_piece π hfib rfl (fun i ↦ (S i).1)⟩ =
      ((transversals π (fun i ↦ (S i).1)).card : ℝ) := by
  rw [coloredDeg_prod_hClass_of_pairwise_disjoint_aux (Fintype.card ι) π hfib rfl S hpair]
  congr 1
  refine Finset.card_bij (fun f hf ↦ (⟨Finset.univ.image f, fun _ hx _ hy hπ ↦ by
      obtain ⟨_, hpinj⟩ := (Finset.mem_filter.mp hf).2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      exact congrArg f (hpinj hπ)⟩ : ColoredFinset π)) ?_ ?_ ?_
  · intro f hf
    obtain ⟨hfmem, hpinj⟩ := (Finset.mem_filter.mp hf).2
    have hfinj : Function.Injective f := fun _ _ h ↦ hpinj (congrArg π h)
    exact mem_transversals_iff.mpr
      ⟨isMaxColored_iff_isColored_and_card_eq.mpr ⟨fun _ hx _ hy hπ ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
        exact congrArg f (hpinj hπ), by
        rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]⟩,
      Equiv.ofBijective (fun i ↦ ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
        ⟨fun _ _ h ↦ hfinj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨i, rfl⟩⟩, hfmem⟩
  · intro f₁ hf₁ f₂ hf₂ hEq
    have himg : Finset.univ.image f₁ = Finset.univ.image f₂ := congrArg ColoredFinset.val hEq
    ext i
    have hmem : f₁ i ∈ Finset.univ.image f₂ :=
      himg ▸ Finset.mem_image_of_mem f₁ (Finset.mem_univ i)
    obtain ⟨j, _, hfj⟩ := Finset.mem_image.mp hmem
    have hij : j = i := by_contra fun hne ↦ Finset.disjoint_left.mp (hpair hne)
      ((Finset.mem_filter.mp hf₂).2.1 j) (by rw [hfj]; exact (Finset.mem_filter.mp hf₁).2.1 i)
    exact (hij ▸ hfj).symm
  · intro T hT
    obtain ⟨_, φ, hφ⟩ := mem_transversals_iff.mp hT
    refine ⟨fun i ↦ (φ i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ, fun i j hπ ↦
      φ.injective (Subtype.ext (T.isColored (φ i).2 (φ j).2 hπ))⟩, ColoredFinset.ext ?_⟩
    ext e; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (φ i).2,
      fun he ↦ ⟨φ.symm ⟨e, he⟩, congrArg Subtype.val (φ.apply_symm_apply ⟨e, he⟩)⟩⟩

end PairwiseDisjoint

/-! ### 2. Lemma 6.8 (`lem:hSsquared`) & Proposition 6.9 (`prop:nonstrictlynested`) -/

section NonStrictlyNested

private lemma pow_mul_eq_of_sq {R : Type*} [CommRing R] {a b : R} (hsq : a ^ 2 = b * a) :
    ∀ r : ℕ, a ^ r * a = b ^ r * a
  | 0 => by simp
  | r + 1 => by
    rw [pow_succ, mul_assoc, ← sq, hsq, ← mul_assoc, mul_comm (a ^ r) b, mul_assoc,
      pow_mul_eq_of_sq hsq r, ← mul_assoc, ← pow_succ']

private lemma exists_diff_prev {E ι : Type} {π : E → ι} {n : ℕ} {T : Fin n → NonemptyColored π}
    (hmono : Monotone T) {k : ℕ} (hk : k < n)
    (hmin : ∀ j < k, ∀ (hj : j < n), T ⟨j, hj⟩ ≠ T ⟨k, hk⟩) :
    ∃ x ∈ (T ⟨k, hk⟩).1.1, ∀ j < k, ∀ (hj : j < n), x ∉ (T ⟨j, hj⟩).1.1 := by
  by_cases hk0 : k = 0
  · obtain ⟨x, hx⟩ := (T ⟨k, hk⟩).2
    exact ⟨x, hx, fun j hj _ ↦ by omega⟩
  · have hlt : T ⟨k - 1, by omega⟩ < T ⟨k, hk⟩ := lt_of_le_of_ne
      (hmono (Fin.mk_le_mk.mpr (by omega) : (⟨k - 1, by omega⟩ : Fin n) ≤ ⟨k, hk⟩))
      (hmin (k - 1) (by omega) (by omega))
    obtain ⟨x, hx1, hx2⟩ := Finset.exists_of_ssubset hlt
    exact ⟨x, hx1, fun j hj hj_lt hm ↦ hx2 (hmono (Fin.mk_le_mk.mpr (by omega)) hm)⟩

private lemma exists_eq_succ_of_monotone_not_strictMono {α : Type*} [PartialOrder α] {n : ℕ}
    {f : Fin n → α} (hm : Monotone f) (hns : ¬ StrictMono f) :
    ∃ k : ℕ, ∃ hk : k + 1 < n, f ⟨k, Nat.lt_of_succ_lt hk⟩ = f ⟨k + 1, hk⟩ := by
  cases n with
  | zero => exact absurd (fun i _ _ ↦ Fin.elim0 i) hns
  | succ m =>
    rw [Fin.strictMono_iff_lt_succ] at hns
    push Not at hns
    obtain ⟨i, hi⟩ := hns
    have h1 := hm (Fin.castSucc_le_succ i)
    exact ⟨i.1, Nat.succ_lt_succ i.2,
      le_antisymm h1 (by_contra fun hge ↦ hi (lt_of_le_not_ge h1 hge))⟩

variable {E ι : Type} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]

/-- **Lemma 6.8 (`lem:hSsquared`)**: for `x ∈ S`, `h_S^2 = h_S · h_{S \ {x}}` if `|S| > 1`,
and `h_S^2 = 0` if `|S| = 1`. -/
theorem hClass_sq (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (S : NonemptyColored π)
    {x : E} (hx : x ∈ S.1.1) :
    (hClass π hfib S.1) ^ 2 = if (S.1.1.erase x).Nonempty then hClass π hfib S.1 *
        hClass π hfib ⟨S.1.1.erase x, S.1.isColored.subset (Finset.erase_subset _ _)⟩ else 0 := by
  split_ifs with hne
  · let a : ↥S.1.1 := ⟨x, hx⟩
    calc (hClass π hfib S.1) ^ 2 = psiPullback π hfib S (psiY ↥S.1.1 *
          (psiY ↥S.1.1 - stellaDivisor ⟨{a}, Finset.singleton_nonempty a⟩)) := by
          rw [sq, mul_sub, psiY_mul_stellaDivisor_singleton, sub_zero, map_mul, psiPullback_psiY]
      _ = _ := by
        rw [map_mul, ← stellaForgetPullErase_psiY S.1.1 a,
          psiPullback_comp_stellaForgetPullErase π hfib S a hne, psiPullback_psiY, psiPullback_psiY]
  · have hS : S.1 = ColoredFinset.singleton π x := ColoredFinset.ext <| by
      rw [← Finset.insert_erase hx, Finset.not_nonempty_iff_eq_empty.mp hne]; rfl
    rw [sq, hS]
    conv_lhs => rhs; rw [hClass_singleton_eq_sum]
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun R hR ↦
      hClass_singleton_mul_rayClass_eq_zero π hfib (Finset.mem_filter.mp hR).2 rfl

private lemma prod_hClass_erase_eq {n : ℕ} (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (T : Fin n → NonemptyColored π) (idx : Fin n) (A : Finset (Fin n)) (hidx : idx ∉ A)
    {x : E} (hx : x ∈ (T idx).1.1) (hne : ((T idx).1.1.erase x).Nonempty)
    (hT_A : ∀ j ∈ A, T j = T idx) :
    ∏ j : Fin n, hClass π hfib (T j).1 = ∏ j : Fin n, hClass π hfib (if j ∈ A then
        (⟨⟨(T idx).1.1.erase x, (T idx).1.isColored.subset (Finset.erase_subset _ _)⟩, hne⟩ :
          NonemptyColored π) else T j).1 := by
  let S_er : NonemptyColored π :=
    ⟨⟨(T idx).1.1.erase x, (T idx).1.isColored.subset (Finset.erase_subset _ _)⟩, hne⟩
  let T' : Fin n → NonemptyColored π := fun j ↦ if j ∈ A then S_er else T j
  have hsq : (hClass π hfib (T idx).1) ^ 2 = hClass π hfib S_er.1 * hClass π hfib (T idx).1 := by
    have h := hClass_sq π hfib (T idx) hx; simp only [hne, ↓reduceIte] at h; rw [h, mul_comm]
  have hrest : ∏ j ∈ Finset.univ \ insert idx A, hClass π hfib (T j).1 =
      ∏ j ∈ Finset.univ \ insert idx A, hClass π hfib (T' j).1 :=
    Finset.prod_congr rfl fun j hj ↦ by
      simp [T', show j ∉ A from fun hm ↦ (Finset.mem_sdiff.mp hj).2 (Finset.mem_insert_of_mem hm)]
  have hA1 : ∏ j ∈ A, hClass π hfib (T j).1 = (hClass π hfib (T idx).1) ^ A.card :=
    (Finset.prod_congr rfl fun j hj ↦ by rw [hT_A j hj]).trans (Finset.prod_const _)
  have hA2 : ∏ j ∈ A, hClass π hfib (T' j).1 = (hClass π hfib S_er.1) ^ A.card :=
    (Finset.prod_congr rfl fun j hj ↦ by
      dsimp only [T']; rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]).trans (Finset.prod_const _)
  rw [← Finset.prod_sdiff (Finset.subset_univ (insert idx A)),
    ← Finset.prod_sdiff (Finset.subset_univ (insert idx A)) (f := fun j ↦ hClass π hfib (T' j).1),
    hrest, Finset.prod_insert hidx, Finset.prod_insert hidx, show T' idx = T idx by simp [T', hidx],
    hA1, hA2, mul_comm (hClass π hfib (T idx).1) (_ ^ A.card),
    mul_comm (hClass π hfib (T idx).1) (_ ^ A.card), pow_mul_eq_of_sq hsq A.card]

private lemma prod_hClass_eq_zero_of_card_le (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) :
    ∀ (m : ℕ) (S : Fin (Fintype.card ι) → NonemptyColored π),
      Monotone S → (hm : m < Fintype.card ι) → (S ⟨m, hm⟩).1.1.card ≤ m →
      ∏ i : Fin (Fintype.card ι), hClass π hfib (S i).1 = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hmono hm hcard
    by_cases hex : ∃ m' : ℕ, ∃ hm' : m' < m, (S ⟨m', hm'.trans hm⟩).1.1.card ≤ m'
    · obtain ⟨m', hm', hcard'⟩ := hex
      exact ih m' hm' S hmono (hm'.trans hm) hcard'
    · push Not at hex
      have hm_pos : 0 < m := by have := (S ⟨m, hm⟩).card_pos; omega
      have hprev_gt := hex (m - 1) (by omega)
      have hcard_m : (S ⟨m, hm⟩).1.1.card = m := by
        have := Finset.card_le_card (hmono (Fin.mk_le_mk.mpr (by omega) :
          (⟨m - 1, by omega⟩ : Fin _) ≤ ⟨m, hm⟩)); omega
      have hSm_prev : S ⟨m - 1, by omega⟩ = S ⟨m, hm⟩ := Subtype.ext (ColoredFinset.ext
        (Finset.eq_of_subset_of_card_le (hmono (Fin.mk_le_mk.mpr (by omega))) (by omega)))
      by_cases hm1 : m = 1
      · subst hm1
        obtain ⟨x, hx⟩ := (S ⟨0, by omega⟩).2
        have hsq := hClass_sq π hfib (S ⟨0, by omega⟩) hx
        have hcard_0 : (S ⟨0, by omega⟩).1.1.card = 1 := by
          rw [show S ⟨0, by omega⟩ = S ⟨1, hm⟩ from hSm_prev, hcard_m]
        have hne_er : ¬ ((S ⟨0, by omega⟩).1.1.erase x).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hx, hcard_0]; omega
        simp only [hne_er, ↓reduceIte] at hsq
        exact prod_eq_zero_of_pair (Finset.mem_univ ⟨0, by omega⟩) (Finset.mem_univ ⟨1, hm⟩)
          (by simp [Fin.ext_iff]) (by rw [← hSm_prev, ← sq, hsq])
      · have hex_k : ∃ j, ∃ hj : j < Fintype.card ι, S ⟨j, hj⟩ = S ⟨m, hm⟩ :=
          ⟨m - 1, by omega, hSm_prev⟩
        let k := Nat.find hex_k
        have hk_spec := Nat.find_spec hex_k
        have hk_lt : k < Fintype.card ι := hk_spec.1
        have hk_eq : S ⟨k, hk_lt⟩ = S ⟨m, hm⟩ := hk_spec.2
        have hk_le : k ≤ m - 1 := Nat.find_min' hex_k ⟨by omega, hSm_prev⟩
        obtain ⟨star, hstar_mem', hstar_not⟩ := exists_diff_prev hmono hk_lt
          fun j hj hj_lt hEq ↦ Nat.find_min hex_k hj ⟨hj_lt, hEq.trans hk_eq⟩
        have hstar_mem : star ∈ (S ⟨m, hm⟩).1.1 := hk_eq ▸ hstar_mem'
        let idx : Fin (Fintype.card ι) := ⟨m, hm⟩
        have hne_er : ((S idx).1.1.erase star).Nonempty := by
          have hsm : star ∈ (S idx).1.1 := hstar_mem
          have hcm : (S idx).1.1.card = m := hcard_m
          rw [← Finset.card_pos, Finset.card_erase_of_mem hsm, hcm]; omega
        let A : Finset (Fin (Fintype.card ι)) := Finset.univ.filter fun j ↦ k ≤ j.1 ∧ j.1 < m
        let S_er : NonemptyColored π :=
          ⟨⟨(S idx).1.1.erase star, (S idx).1.isColored.subset (Finset.erase_subset _ _)⟩, hne_er⟩
        let S' : Fin (Fintype.card ι) → NonemptyColored π := fun j ↦ if j ∈ A then S_er else S j
        have hS'_mono : Monotone S' := fun j₁ j₂ hj ↦ by
          dsimp only [S']
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h1 h2 h2
          · exact le_rfl
          · exact (Finset.erase_subset _ _).trans
              (hmono (Fin.mk_le_mk.mpr (by rw [Fin.le_def] at hj; omega)))
          · exact fun e he ↦ Finset.mem_erase.mpr ⟨fun hEq ↦ hstar_not j₁.1
              (by rw [Fin.le_def] at hj; omega) j₁.2 (hEq ▸ he),
              hmono (Fin.mk_le_mk.mpr (by omega)) he⟩
          · exact hmono hj
        have hS'_card : (S' ⟨m - 1, by omega⟩).1.1.card ≤ m - 1 := by
          have hin : (⟨m - 1, by omega⟩ : Fin (Fintype.card ι)) ∈ A := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, show k ≤ m - 1 ∧ m - 1 < m from ⟨hk_le, by omega⟩⟩
          dsimp only [S']; rw [ite_eq_left_iff.mpr fun h ↦ absurd hin h]
          dsimp only [S_er]; rw [Finset.card_erase_of_mem hstar_mem, hcard_m]
        exact (prod_hClass_erase_eq π hfib S idx A (by simp [A, idx]) hstar_mem hne_er
          fun j hj ↦ let ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
            le_antisymm (hmono (Fin.mk_le_mk.mpr h2.le))
              (hk_eq ▸ hmono (Fin.mk_le_mk.mpr h1))).trans
          (ih (m - 1) (by omega) S' hS'_mono (by omega) hS'_card)

/-- **Proposition 6.9 (`prop:nonstrictlynested`)**: for any monotone chain
`S_0 ⊆ S_1 ⊆ ⋯ ⊆ S_{n-1}` in `R_π^×`, a direct geometric proof via `hClass_sq` and
`coloredDeg_maxChain_hClass` shows `∫_{Σ^π} ∏_i h_{S_i}` is `1` if `|S_i| ≥ i + 1` for all `i`,
and `0` otherwise. -/
theorem coloredDeg_prod_hClass_of_monotone (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (S : Fin (Fintype.card ι) → NonemptyColored π) (hmono : Monotone S) :
    coloredDeg π hfib ⟨∏ i : Fin (Fintype.card ι), hClass π hfib (S i).1,
        prod_hClass_fin_mem_piece π hfib rfl (fun i ↦ (S i).1)⟩ =
      if ∀ i : Fin (Fintype.card ι), i.1 + 1 ≤ (S i).1.1.card then 1 else 0 := by
  by_cases hall : ∀ i : Fin (Fintype.card ι), i.1 + 1 ≤ (S i).1.1.card
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]
    suffices h : ∀ (N : ℕ) (T : Fin (Fintype.card ι) → NonemptyColored π),
        Monotone T → (∀ i : Fin (Fintype.card ι), i.1 + 1 ≤ (T i).1.1.card) →
        ∑ i : Fin (Fintype.card ι), (T i).1.1.card = N →
        coloredDeg π hfib ⟨∏ i, hClass π hfib (T i).1,
          prod_hClass_fin_mem_piece π hfib rfl (fun i ↦ (T i).1)⟩ = 1 from
      h (∑ i, (S i).1.1.card) S hmono hall rfl
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro T hT_mono hT_all hN
      by_cases hstrict : StrictMono T
      · exact coloredDeg_maxChain_hClass π hfib T hstrict
      · have hex := exists_eq_succ_of_monotone_not_strictMono hT_mono hstrict
        let k := Nat.find hex
        have hk_spec := Nat.find_spec hex
        have hk_lt : k + 1 < Fintype.card ι := hk_spec.1
        let idx : Fin (Fintype.card ι) := ⟨k, Nat.lt_of_succ_lt hk_lt⟩
        let idx1 : Fin (Fintype.card ι) := ⟨k + 1, hk_lt⟩
        have hk_eq : T idx = T idx1 := hk_spec.2
        have hTidx_card : 2 ≤ (T idx).1.1.card := by
          have h1 := hT_all idx1
          rw [← hk_eq] at h1
          dsimp only [idx1] at h1
          omega
        obtain ⟨x, hx_mem, hx_prev⟩ := exists_diff_prev hT_mono (Nat.lt_of_succ_lt hk_lt)
          fun j hj hj_lt hEq ↦ by
            have hj1 : j + 1 < Fintype.card ι := by omega
            refine Nat.find_min hex hj ⟨hj1, le_antisymm
              (hT_mono (Fin.mk_le_mk.mpr (Nat.le_succ j))) ?_⟩
            exact (hT_mono (Fin.mk_le_mk.mpr (show j + 1 ≤ k by omega))).trans_eq hEq.symm
        have hx_idx : x ∈ (T idx).1.1 := hx_mem
        have hne_er : ((T idx).1.1.erase x).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hx_idx]
          omega
        let T_er : NonemptyColored π :=
          ⟨⟨(T idx).1.1.erase x, (T idx).1.isColored.subset (Finset.erase_subset _ _)⟩, hne_er⟩
        let T' : Fin (Fintype.card ι) → NonemptyColored π :=
          fun j ↦ if j ∈ ({idx} : Finset _) then T_er else T j
        have hT'_mono : Monotone T' := fun j₁ j₂ hj ↦ by
          dsimp only [T']; simp only [Finset.mem_singleton]; split_ifs with h1 h2 h2
          · exact le_rfl
          · exact (Finset.erase_subset _ _).trans (hT_mono (h1 ▸ hj))
          · subst h2
            have hlt := lt_of_le_of_ne hj h1
            rw [Fin.lt_def] at hlt; simp only [idx] at hlt
            exact fun e he ↦ Finset.mem_erase.mpr ⟨fun hEq ↦ hx_prev j₁.1 (by omega) j₁.2
              (hEq ▸ he), hT_mono hj he⟩
          · exact hT_mono hj
        have hT'_all : ∀ j : Fin (Fintype.card ι), j.1 + 1 ≤ (T' j).1.1.card := fun j ↦ by
          dsimp only [T']; simp only [Finset.mem_singleton]; split_ifs with h
          · subst h
            dsimp only [T_er, idx]
            rw [Finset.card_erase_of_mem hx_idx]
            have h1 := hT_all idx1
            rw [← hk_eq] at h1
            dsimp only [idx1] at h1
            omega
          · exact hT_all j
        have hprod_eq : ∏ j : Fin (Fintype.card ι), hClass π hfib (T j).1 =
            ∏ j : Fin (Fintype.card ι), hClass π hfib (T' j).1 :=
          (prod_hClass_erase_eq π hfib T idx1 {idx}
            (Finset.notMem_singleton.mpr (by simp [idx, idx1, Fin.ext_iff]))
            (hk_eq ▸ hx_idx) (hk_eq ▸ hne_er) fun j hj ↦ by
              rw [Finset.mem_singleton.mp hj, hk_eq]).trans <|
            Finset.prod_congr rfl fun j _ ↦ by
              dsimp only [T']; split_ifs <;> simp [T_er, hk_eq]
        have hN_lt : ∑ j : Fin (Fintype.card ι), (T' j).1.1.card < N := by
          rw [← hN]
          refine Finset.sum_lt_sum (fun j _ ↦ by
            dsimp only [T']; simp only [Finset.mem_singleton]; split_ifs with h
            · subst h; exact Finset.card_le_card (Finset.erase_subset _ _)
            · exact le_rfl) ⟨idx, Finset.mem_univ _, by
              dsimp only [T', T_er]
              simp only [Finset.mem_singleton_self, ↓reduceIte]
              rw [Finset.card_erase_of_mem hx_idx]
              have := (T idx).card_pos; omega⟩
        exact (congrArg (coloredDeg π hfib) (Subtype.ext hprod_eq)).trans
          (ih _ hN_lt T' hT'_mono hT'_all rfl)
  · simp only [hall, ↓reduceIte]; push Not at hall; obtain ⟨i, hi⟩ := hall
    have h0 := prod_hClass_eq_zero_of_card_le π hfib i.1 S hmono i.2 (by simpa [Fin.eta] using hi)
    rw [show (⟨_, prod_hClass_fin_mem_piece π hfib rfl (fun i ↦ (S i).1)⟩ :
        (coloredFan π hfib).piece (Fintype.card ι)) = 0 from Subtype.ext h0, map_zero]

end NonStrictlyNested

end Papers.arxiv_2311_09314
