module

/- Source paper attribution (adapted work):
Petr Kiyashko, "Bases for counting functions on free monoids and groups",
arXiv:2306.15520 (2023-06-27), https://arxiv.org/abs/2306.15520.
Copyright © 2023 Petr Kiyashko.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. See README.md. -/
public import Papers.arxiv_2306_15520.BrooksLinearIndep
public import Papers.arxiv_2306_15520.GroupLinearIndep
public import Papers.arxiv_2306_15520.GroupSpanning
public import Papers.arxiv_2306_15520.MonoidLinearIndep
public import Papers.arxiv_2306_15520.MonoidSpanning

/-!
# Main Basis and Kernel Theorems for Counting and Brooks Quotients

Main basis theorems for the quotient spaces `FreeMonoid.quotCounting`, `FreeGroup.quotCounting`,
and `FreeGroup.quotBrooks`, spanning characterizations of the bounded-function kernels
`FreeMonoid.boundedKernel`, `FreeGroup.boundedKernel`, `FreeGroup.brooksBoundedKernel`, and
`FreeGroup.brooksCountingKernel` (together with `ker σ₁` and `ker σ₂`), sharpness of the
exclusion of `of a₂` from `FreeGroup.basisWords a₁ a₂`, and explicit intended-domain witnesses
over `ℚ`, `ℝ`, and `ℂ` for a two-letter alphabet `Fin 2`.

## Main declarations

- `Papers.arxiv_2306_15520.FreeMonoid.quotBasis`,
  `Papers.arxiv_2306_15520.FreeMonoid.quotBasis_apply`,
  `Papers.arxiv_2306_15520.FreeMonoid.boundedKernel_eq_span_leftExt_rightExt`,
  `Papers.arxiv_2306_15520.FreeMonoid.quotBasisFinTwoReal`.
- `Papers.arxiv_2306_15520.FreeGroup.quotBasis`,
  `Papers.arxiv_2306_15520.FreeGroup.quotBasis_apply`,
  `Papers.arxiv_2306_15520.FreeGroup.quotBrooksBasis`,
  `Papers.arxiv_2306_15520.FreeGroup.quotBrooksBasis_apply`,
  `Papers.arxiv_2306_15520.FreeGroup.boundedKernel_eq_span_leftExt_rightExt`,
  `Papers.arxiv_2306_15520.FreeGroup.ker_sigma1_eq_span_symRel`,
  `Papers.arxiv_2306_15520.FreeGroup.brooksBoundedKernel_eq_brooksSymExtSpan`,
  `Papers.arxiv_2306_15520.FreeGroup.ker_sigma2_eq_span_sigma1_leftExt`,
  `Papers.arxiv_2306_15520.FreeGroup.brooksCountingKernel_eq_span_symRel_symExt`,
  `Papers.arxiv_2306_15520.FreeGroup.of_notMem_basisWords`,
  `Papers.arxiv_2306_15520.FreeGroup.quotElemCount_of_mem_span_basisWords`,
  `Papers.arxiv_2306_15520.FreeGroup.not_linearIndependent_quotElemCount_insert_of`,
  `Papers.arxiv_2306_15520.FreeGroup.quotBasisFinTwoReal`,
  `Papers.arxiv_2306_15520.FreeGroup.exists_quotBrooksBasis_finTwo_real`,
  `Papers.arxiv_2306_15520.FreeGroup.bases_and_kernels_hold_over_rat_real_complex`.

## Source correspondence

- `\label{teor:bas}` (`main.tex`):
  `Papers.arxiv_2306_15520.FreeMonoid.quotBasis`,
  `Papers.arxiv_2306_15520.FreeGroup.quotBasis`,
  `Papers.arxiv_2306_15520.FreeGroup.quotBrooksBasis`.
- `\label{teor:ker}` (`main.tex`):
  `Papers.arxiv_2306_15520.FreeMonoid.boundedKernel_eq_span_leftExt_rightExt`,
  `Papers.arxiv_2306_15520.FreeGroup.boundedKernel_eq_span_leftExt_rightExt`,
  `Papers.arxiv_2306_15520.FreeGroup.ker_sigma1_eq_span_symRel`,
  `Papers.arxiv_2306_15520.FreeGroup.brooksBoundedKernel_eq_brooksSymExtSpan`,
  `Papers.arxiv_2306_15520.FreeGroup.ker_sigma2_eq_span_sigma1_leftExt`,
  `Papers.arxiv_2306_15520.FreeGroup.brooksCountingKernel_eq_span_symRel_symExt`.
- Correction excluding `a₂` (`main.tex`, lines 197–200, 283–286):
  `Papers.arxiv_2306_15520.FreeGroup.of_notMem_basisWords`,
  `Papers.arxiv_2306_15520.FreeGroup.quotElemCount_of_mem_span_basisWords`,
  `Papers.arxiv_2306_15520.FreeGroup.not_linearIndependent_quotElemCount_insert_of`.

## Formalization Notes

Two compiled-source statement discrepancies (the depth-representation uniqueness claim in Section 1
and the preimage claim for `\sigma_1^{-1}(\Ker \sigma_2)` in the Section 4 proof of
`\label{teor:ker}`) are formally disproved on genuine rank-2 carriers and sharply repaired in
`Papers/arxiv_2306_15520/Errata.lean` and `Papers/arxiv_2306_15520/README.md`. Here
`Papers.arxiv_2306_15520.FreeGroup.ker_sigma2_eq_span_sigma1_leftExt` already implements the
sharp Section 4 statement.
-/

public section

namespace Papers.arxiv_2306_15520

private lemma eq_of_sup_eq_top_of_linearIndependent_mkQ {𝕜 E : Type*} [Field 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {K B E' : Submodule 𝕜 E} {ι : Type*} {f : ι → E}
    (hB : B = Submodule.span 𝕜 (Set.range f)) (hle : E' ≤ K) (hsup : B ⊔ E' = ⊤)
    (hli : LinearIndependent 𝕜 fun i ↦ K.mkQ (f i)) :
    K = E' := by
  refine le_antisymm (fun x hx ↦ ?_) hle
  have hxtop : x ∈ B ⊔ E' := hsup.symm ▸ Submodule.mem_top
  obtain ⟨b, hb, e, he, hbe⟩ := Submodule.mem_sup.mp hxtop
  rw [hB, Finsupp.mem_span_range_iff_exists_finsupp] at hb
  obtain ⟨c, hc⟩ := hb
  have hmk : K.mkQ b = 0 := by
    have hsub : b = x - e := eq_sub_of_add_eq hbe
    rw [hsub, map_sub, Submodule.mkQ_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero K).mpr hx, (Submodule.Quotient.mk_eq_zero K).mpr (hle he),
      sub_zero]
  have hlin : Finsupp.linearCombination 𝕜 (fun i ↦ K.mkQ (f i)) c = 0 := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    simp_rw [← map_smul]
    rw [← map_sum]
    change K.mkQ (c.sum fun i r ↦ r • f i) = 0
    rw [hc, hmk]
  have hc0 : c = 0 := linearIndependent_iff.mp hli c hlin
  rw [hc0, Finsupp.sum_zero_index] at hc
  rw [← hbe, ← hc, zero_add]
  exact he

namespace FreeMonoid

section MainTheorems

/-- Over a finite alphabet `α` and a non-ultrametric normed field `𝕜`, the quotient classes
`quotElemCount 𝕜 α w` for `w ∈ basisWords a₁` form a basis of `FreeMonoid.quotCounting 𝕜 α`. -/
noncomputable def quotBasis {𝕜 : Type*} [NormedField 𝕜] (hArch : ¬ IsUltrametricDist 𝕜)
    {α : Type*} [Finite α] (a₁ : α) : Module.Basis (basisWords a₁) 𝕜 (quotCounting 𝕜 α) :=
  Module.Basis.mk (linearIndependent_quotElemCount_basisWords hArch a₁)
    (span_quotElemCount_basisWords_eq_top 𝕜 a₁).ge

@[simp] theorem quotBasis_apply {𝕜 : Type*} [NormedField 𝕜] (hArch : ¬ IsUltrametricDist 𝕜)
    {α : Type*} [Finite α] (a₁ : α) (w : basisWords a₁) :
    quotBasis hArch a₁ w = quotElemCount 𝕜 α w.1 := by
  exact Module.Basis.mk_apply _ _ w

/-- Over a finite alphabet `α` and a non-ultrametric normed field `𝕜`, the bounded-function
kernel `FreeMonoid.boundedKernel 𝕜 α` is spanned by all left and right extension relations
`leftExt 𝕜 w` and `rightExt 𝕜 w`. -/
theorem boundedKernel_eq_span_leftExt_rightExt {𝕜 α : Type*} [NormedField 𝕜]
    (hArch : ¬ IsUltrametricDist 𝕜) [Fintype α] :
    boundedKernel 𝕜 α =
      Submodule.span 𝕜 (Set.range (leftExt 𝕜 (α := α)) ∪ Set.range (rightExt 𝕜 (α := α))) := by
  rw [← monoidExtSpan_def]
  by_cases hne : Nonempty α
  · let a₁ : α := Classical.arbitrary α
    exact eq_of_sup_eq_top_of_linearIndependent_mkQ
      (monoidBasisSubmodule_def 𝕜 α a₁)
      (monoidExtSpan_le_boundedKernel 𝕜 α)
      (monoidBasisSubmodule_sup_monoidExtSpan_eq_top 𝕜 a₁)
      (by
        simpa only [← quotElemCount_def] using
          linearIndependent_quotElemCount_basisWords hArch a₁)
  · have hemp : IsEmpty α := not_nonempty_iff.mp hne
    have hcount_bot : countingSubmodule 𝕜 α = ⊥ := by
      rw [countingSubmodule_def, Submodule.span_eq_bot]
      rintro _ ⟨w, rfl⟩
      ext v
      have hv1 : v = 1 := by
        cases hvl : v.toList with
        | nil => exact _root_.FreeMonoid.ext hvl
        | cons a _ => exact (hemp.false a).elim
      rw [hv1, elemCount_one_right, Pi.zero_apply]
    refine le_antisymm (fun f _ ↦ ?_) (monoidExtSpan_le_boundedKernel 𝕜 α)
    have hf0 : f = 0 := Subtype.ext ((Submodule.mem_bot 𝕜).mp (hcount_bot ▸ f.2))
    rw [hf0]
    exact Submodule.zero_mem _

/-- Concrete witness of `FreeMonoid.quotBasis` over `ℝ` on the two-letter alphabet `Fin 2`. -/
noncomputable def quotBasisFinTwoReal :
    Module.Basis (basisWords (0 : Fin 2)) ℝ (quotCounting ℝ (Fin 2)) :=
  quotBasis (NormedField.not_isUltrametricDist_of_rcLike ℝ) 0

end MainTheorems

end FreeMonoid

namespace FreeGroup

section MainTheorems

/-- Over a finite alphabet `α` with distinct letters `a₁ ≠ a₂` and a non-ultrametric normed field
`𝕜`, the quotient classes `quotElemCount 𝕜 α w` for `w ∈ basisWords a₁ a₂` form a basis of
`FreeGroup.quotCounting 𝕜 α`. -/
noncomputable def quotBasis {𝕜 : Type*} [NormedField 𝕜] (hArch : ¬ IsUltrametricDist 𝕜)
    {α : Type*} [Finite α] {a₁ a₂ : α} (ha : a₁ ≠ a₂) :
    Module.Basis (basisWords a₁ a₂) 𝕜 (quotCounting 𝕜 α) :=
  Module.Basis.mk (linearIndependent_quotElemCount_basisWords hArch ha)
    (span_quotElemCount_basisWords_eq_top 𝕜 ha).ge

@[simp] theorem quotBasis_apply {𝕜 : Type*} [NormedField 𝕜] (hArch : ¬ IsUltrametricDist 𝕜)
    {α : Type*} [Finite α] {a₁ a₂ : α} (ha : a₁ ≠ a₂) (w : basisWords a₁ a₂) :
    quotBasis hArch ha w = quotElemCount 𝕜 α w.1 := by
  exact Module.Basis.mk_apply _ _ w

/-- Over a finite alphabet `α` with distinct letters `a₁ ≠ a₂` and a non-ultrametric normed field
`𝕜`, any Brooks basis representative set `W` satisfying `IsBrooksBasisSet a₁ a₂ W` yields a basis
`{quotBrooksQuasi 𝕜 α w | w ∈ W}` of `FreeGroup.quotBrooks 𝕜 α`. -/
noncomputable def quotBrooksBasis {𝕜 : Type*} [NormedField 𝕜] (hArch : ¬ IsUltrametricDist 𝕜)
    {α : Type*} [Finite α] {a₁ a₂ : α} (ha : a₁ ≠ a₂) {W : Set (_root_.FreeGroup α)}
    (hW : IsBrooksBasisSet a₁ a₂ W) : Module.Basis W 𝕜 (quotBrooks 𝕜 α) :=
  Module.Basis.mk (linearIndependent_quotBrooksQuasi_of_isBrooksBasisSet hArch ha hW)
    (span_quotBrooksQuasi_of_isBrooksBasisSet_eq_top 𝕜 ha hW).ge

@[simp] theorem quotBrooksBasis_apply {𝕜 : Type*} [NormedField 𝕜]
    (hArch : ¬ IsUltrametricDist 𝕜) {α : Type*} [Finite α] {a₁ a₂ : α} (ha : a₁ ≠ a₂)
    {W : Set (_root_.FreeGroup α)} (hW : IsBrooksBasisSet a₁ a₂ W) (w : W) :
    quotBrooksBasis hArch ha hW w = quotBrooksQuasi 𝕜 α w.1 := by
  exact Module.Basis.mk_apply _ _ w

/-- Over a finite nontrivial alphabet `α` and a non-ultrametric normed field `𝕜`, the
bounded-function kernel `FreeGroup.boundedKernel 𝕜 α` is spanned by all left and right extension
relations `leftExt 𝕜 w` and `rightExt 𝕜 w`. -/
theorem boundedKernel_eq_span_leftExt_rightExt {𝕜 α : Type*} [NormedField 𝕜]
    (hArch : ¬ IsUltrametricDist 𝕜) [Fintype α] [Nontrivial α] :
    boundedKernel 𝕜 α =
      Submodule.span 𝕜 (Set.range (leftExt 𝕜 (α := α)) ∪ Set.range (rightExt 𝕜 (α := α))) := by
  rw [← groupExtSpan_def]
  obtain ⟨a₁, a₂, ha⟩ := exists_pair_ne α
  exact eq_of_sup_eq_top_of_linearIndependent_mkQ
    (groupBasisSubmodule_def 𝕜 α a₁ a₂)
    (groupExtSpan_le_boundedKernel 𝕜 α)
    (groupBasisSubmodule_sup_groupExtSpan_eq_top 𝕜 ha)
    (by simpa only [← quotElemCount_def] using linearIndependent_quotElemCount_basisWords hArch ha)

/-- Over any field `𝕜` and finite alphabet `α`, the kernel of `sigma1 𝕜 α : C(F) →ₗ[𝕜] Br(F)` is
spanned by all symmetry relations `symRel 𝕜 w = elemCountFun 𝕜 α w + elemCountFun 𝕜 α w⁻¹`. -/
theorem ker_sigma1_eq_span_symRel {𝕜 α : Type*} [Field 𝕜] [Finite α] :
    LinearMap.ker (sigma1 𝕜 α) = Submodule.span 𝕜 (Set.range (symRel 𝕜 (α := α))) := by
  classical
  refine le_antisymm (fun f hf ↦ ?_) (Submodule.span_le.mpr fun _ ⟨w, hw⟩ ↦ ?_)
  · have hf0 : sigma1 𝕜 α f = 0 := LinearMap.mem_ker.mp hf
    obtain ⟨W, hW_sub, hW_card⟩ : ∃ W : Set (_root_.FreeGroup α),
        W ⊆ {w | w ≠ 1} ∧ ∀ w : _root_.FreeGroup α, w ≠ 1 → ({w, w⁻¹} ∩ W).ncard = 1 := by
      refine ⟨{w | w ≠ 1 ∧ WellOrderingRel w w⁻¹}, fun _ hw ↦ hw.1, fun w hw ↦ ?_⟩
      rw [ncard_pair_inter_eq_one_iff hw]
      rcases trichotomous_of WellOrderingRel w w⁻¹ with hlt | heq | hgt
      · exact Or.inl ⟨⟨hw, hlt⟩, fun h ↦ asymm_of WellOrderingRel hlt (by simpa using h.2)⟩
      · exact (inv_ne_self_of_ne_one hw heq.symm).elim
      · exact Or.inr ⟨fun h ↦ asymm_of WellOrderingRel hgt h.2,
          ⟨inv_ne_one.mpr hw, by simpa using hgt⟩⟩
    have hW_not_inv : ∀ w ∈ W, w⁻¹ ∉ W := fun w hw ↦ by
      rcases (ncard_pair_inter_eq_one_iff (hW_sub hw)).mp (hW_card w (hW_sub hw)) with
        ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact (h hw).elim
    have htop : f ∈ Submodule.span 𝕜
        (Set.range fun u : {u : _root_.FreeGroup α // u ≠ 1} ↦ elemCountFun 𝕜 α u.1) :=
      (span_elemCountFun_ne_one 𝕜 α).symm ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp htop
    let wPos : W → {u : _root_.FreeGroup α // u ≠ 1} := fun w ↦ ⟨w.1, hW_sub w.2⟩
    let wNeg : W → {u : _root_.FreeGroup α // u ≠ 1} :=
      fun w ↦ ⟨w.1⁻¹, inv_ne_one.mpr (hW_sub w.2)⟩
    have hwPos_inj : Function.Injective wPos := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
    have hwNeg_inj : Function.Injective wNeg := fun _ _ h ↦
      Subtype.ext (inv_injective (Subtype.mk.inj h))
    have hcover : ∀ u : {u : _root_.FreeGroup α // u ≠ 1},
        ∃ w : W, u = wPos w ∨ u = wNeg w := fun u ↦ by
      rcases (ncard_pair_inter_eq_one_iff u.2).mp (hW_card u.1 u.2) with ⟨huW, _⟩ | ⟨_, hinvW⟩
      · exact ⟨⟨u.1, huW⟩, Or.inl rfl⟩
      · exact ⟨⟨u.1⁻¹, hinvW⟩, Or.inr (Subtype.ext (inv_inv u.1).symm)⟩
    obtain ⟨S_W, hsupp⟩ : ∃ S_W : Finset W, c.support ⊆ S_W.image wPos ∪ S_W.image wNeg := by
      induction c.support using Finset.induction with
      | empty => exact ⟨∅, by simp⟩
      | @insert u s _ ih =>
        obtain ⟨S, hS⟩ := ih
        obtain ⟨w, hw | hw⟩ := hcover u
        · refine ⟨insert w S, Finset.insert_subset_iff.mpr ⟨?_, ?_⟩⟩
          · exact Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨w, Finset.mem_insert_self w S, hw.symm⟩)
          · exact hS.trans (Finset.union_subset_union
              (Finset.image_mono wPos (Finset.subset_insert w S))
              (Finset.image_mono wNeg (Finset.subset_insert w S)))
        · refine ⟨insert w S, Finset.insert_subset_iff.mpr ⟨?_, ?_⟩⟩
          · exact Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨w, Finset.mem_insert_self w S, hw.symm⟩)
          · exact hS.trans (Finset.union_subset_union
              (Finset.image_mono wPos (Finset.subset_insert w S))
              (Finset.image_mono wNeg (Finset.subset_insert w S)))
    have hdisj : Disjoint (S_W.image wPos) (S_W.image wNeg) := by
      rw [Finset.disjoint_left]
      rintro _ h1 h2
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b, _, hab⟩ := Finset.mem_image.mp h2
      exact hW_not_inv b.1 b.2 ((Subtype.mk.inj hab) ▸ a.2)
    have hf_eq : f = ∑ w ∈ S_W,
        (c (wPos w) • elemCountFun 𝕜 α w.1 + c (wNeg w) • elemCountFun 𝕜 α w.1⁻¹) := by
      rw [← hc, Finsupp.sum]
      rw [Finset.sum_subset hsupp (fun u _ hu ↦ by
        simp [Finsupp.notMem_support_iff.mp hu])]
      rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ hwPos_inj h),
        Finset.sum_image (fun _ _ _ _ h ↦ hwNeg_inj h), ← Finset.sum_add_distrib]
    have hsig : ∑ w ∈ S_W, (c (wPos w) - c (wNeg w)) • brooksQuasiFun 𝕜 α w.1 = 0 := by
      have hmap : sigma1 𝕜 α f =
          ∑ w ∈ S_W, (c (wPos w) - c (wNeg w)) • brooksQuasiFun 𝕜 α w.1 := by
        rw [hf_eq, map_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [map_add, map_smul, map_smul, sigma1_elemCountFun, sigma1_elemCountFun,
          brooksQuasiFun_inv, smul_neg, ← sub_eq_add_neg]
        exact (sub_smul _ _ _).symm
      exact hmap.symm.trans hf0
    have hcoeff : ∀ w ∈ S_W, c (wNeg w) = c (wPos w) := by
      have hli := linearIndependent_brooksQuasiFun_of_subset (𝕜 := 𝕜) hW_sub hW_card
      rw [linearIndependent_iff'] at hli
      intro w hw
      exact (sub_eq_zero.mp (hli S_W (fun w ↦ c (wPos w) - c (wNeg w)) hsig w hw)).symm
    have hf_sym : f = ∑ w ∈ S_W, c (wPos w) • symRel 𝕜 w.1 := by
      rw [hf_eq]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [hcoeff w hw, symRel_def, smul_add]
    rw [hf_sym]
    exact Submodule.sum_mem _ fun w _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨w.1, rfl⟩)
  · exact SetLike.mem_coe.mpr (LinearMap.mem_ker.mpr (hw ▸ sigma1_symRel_eq_zero 𝕜 w))

/-- Over a finite nontrivial alphabet `α` and a non-ultrametric normed field `𝕜`, the bounded
Brooks kernel `FreeGroup.brooksBoundedKernel 𝕜 α` equals `FreeGroup.brooksSymExtSpan 𝕜 α`. -/
theorem brooksBoundedKernel_eq_brooksSymExtSpan {𝕜 α : Type*} [NormedField 𝕜]
    (hArch : ¬ IsUltrametricDist 𝕜) [Fintype α] [Nontrivial α] :
    brooksBoundedKernel 𝕜 α = brooksSymExtSpan 𝕜 α := by
  obtain ⟨a₁, a₂, ha⟩ := exists_pair_ne α
  obtain ⟨W, hW⟩ := exists_isBrooksBasisSet a₁ a₂
  exact eq_of_sup_eq_top_of_linearIndependent_mkQ
    (brooksBasisSubmodule_def 𝕜 α W)
    (brooksSymExtSpan_le_brooksBoundedKernel 𝕜 α)
    (brooksBasisSubmodule_sup_brooksSymExtSpan_eq_top 𝕜 ha hW)
    (by
      simpa only [← quotBrooksQuasi_def] using
        linearIndependent_quotBrooksQuasi_of_isBrooksBasisSet hArch ha hW)

/-- Over a finite nontrivial alphabet `α` and a non-ultrametric normed field `𝕜`, the kernel of
`sigma2 𝕜 α : Br(F) →ₗ[𝕜] Br̂(F)` equals `FreeGroup.brooksSymExtSpan 𝕜 α`. -/
theorem ker_sigma2_eq_span_sigma1_leftExt {𝕜 α : Type*} [NormedField 𝕜]
    (hArch : ¬ IsUltrametricDist 𝕜) [Fintype α] [Nontrivial α] :
    LinearMap.ker (sigma2 𝕜 α) = brooksSymExtSpan 𝕜 α := by
  rw [sigma2_def, Submodule.ker_mkQ, brooksBoundedKernel_eq_brooksSymExtSpan hArch]

/-- Over a finite nontrivial alphabet `α` and a non-ultrametric normed field `𝕜`, the Brooks
counting kernel `FreeGroup.brooksCountingKernel 𝕜 α = ker σ` is spanned by all symmetry relations
`symRel 𝕜 w` and symmetrized extension relations `symExt 𝕜 w`. -/
theorem brooksCountingKernel_eq_span_symRel_symExt {𝕜 α : Type*} [NormedField 𝕜]
    (hArch : ¬ IsUltrametricDist 𝕜) [Fintype α] [Nontrivial α] :
    brooksCountingKernel 𝕜 α =
      Submodule.span 𝕜 (Set.range (symRel 𝕜 (α := α)) ∪ Set.range (symExt 𝕜 (α := α))) := by
  refine le_antisymm (fun f hf ↦ ?_) (Submodule.span_le.mpr (Set.union_subset ?_ ?_))
  · have hf' : f ∈ LinearMap.ker (sigma1 𝕜 α) ⊔
        (LinearMap.ker (sigma2 𝕜 α)).comap (sigma1 𝕜 α) := by
      rwa [← brooksCountingKernel_eq_ker_sigma1_sup_comap 𝕜 α]
    obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := Submodule.mem_sup.mp hf'
    have hf₂' : sigma1 𝕜 α f₂ ∈ brooksSymExtSpan 𝕜 α := by
      rw [← ker_sigma2_eq_span_sigma1_leftExt hArch]
      exact hf₂
    have hchar : CharZero 𝕜 := NormedField.charZero_of_not_isUltrametricDist hArch
    have h2 : (2 : 𝕜) ≠ 0 := by exact_mod_cast (show (2 : ℕ) ≠ 0 by decide)
    have hmap_le : brooksSymExtSpan 𝕜 α ≤
        Submodule.map (sigma1 𝕜 α) (Submodule.span 𝕜 (Set.range (symExt 𝕜 (α := α)))) := by
      rw [brooksSymExtSpan_def, Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      refine ⟨(2 : 𝕜)⁻¹ • symExt 𝕜 w,
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩), ?_⟩
      apply Submodule.inclusion_injective (brooksSubmodule_le_countingSubmodule 𝕜 α)
      rw [map_smul, map_smul, sigma1_symExt_eq_two_smul 𝕜 w, smul_smul, inv_mul_cancel₀ h2,
        one_smul, sigma1_leftExt_eq_symExt 𝕜 w]
    obtain ⟨g, hg, hgf₂⟩ := hmap_le hf₂'
    have hdiff_ker : f₂ - g ∈ LinearMap.ker (sigma1 𝕜 α) := by
      rw [LinearMap.mem_ker, map_sub, hgf₂, sub_self]
    have hsym_mem : f₁ + (f₂ - g) ∈ Submodule.span 𝕜 (Set.range (symRel 𝕜 (α := α))) := by
      rw [← ker_sigma1_eq_span_symRel]
      exact (LinearMap.ker (sigma1 𝕜 α)).add_mem hf₁ hdiff_ker
    rw [Submodule.span_union, show f₁ + f₂ = (f₁ + (f₂ - g)) + g by abel]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hsym_mem) (Submodule.mem_sup_right hg)
  · rintro _ ⟨w, rfl⟩
    exact symRel_mem_brooksCountingKernel 𝕜 w
  · rintro _ ⟨w, rfl⟩
    exact symExt_mem_brooksCountingKernel 𝕜 w

/-- The single-letter generator `of a₂` does not belong to `FreeGroup.basisWords a₁ a₂`. -/
theorem of_notMem_basisWords {α : Type*} (a₁ a₂ : α) :
    _root_.FreeGroup.of a₂ ∉ basisWords a₁ a₂ := by
  intro h
  exact ((mem_basisWords_iff a₁ a₂ (_root_.FreeGroup.of a₂)).mp h).2 rfl

/-- Over any normed field `𝕜` and finite alphabet `α` with `a₁ ≠ a₂`, `quotElemCount 𝕜 α (of a₂)`
already lies in the span of `{quotElemCount 𝕜 α w | w ∈ basisWords a₁ a₂}`. -/
theorem quotElemCount_of_mem_span_basisWords {𝕜 α : Type*} [NormedField 𝕜] [Finite α]
    {a₁ a₂ : α} (ha : a₁ ≠ a₂) :
    quotElemCount 𝕜 α (_root_.FreeGroup.of a₂) ∈
      Submodule.span 𝕜 (Set.range fun w : basisWords a₁ a₂ ↦ quotElemCount 𝕜 α w.1) := by
  rw [span_quotElemCount_basisWords_eq_top 𝕜 ha]
  exact Submodule.mem_top

/-- Inserting `of a₂` into `FreeGroup.basisWords a₁ a₂` destroys linear independence of
`quotElemCount 𝕜 α` over every normed field `𝕜`. -/
theorem not_linearIndependent_quotElemCount_insert_of {𝕜 α : Type*} [NormedField 𝕜] [Finite α]
    {a₁ a₂ : α} (ha : a₁ ≠ a₂) :
    ¬ LinearIndependent 𝕜
        fun w : (insert (_root_.FreeGroup.of a₂) (basisWords a₁ a₂) : Set (_root_.FreeGroup α)) ↦
          quotElemCount 𝕜 α w.1 := by
  intro hli
  let w₀ : (insert (_root_.FreeGroup.of a₂) (basisWords a₁ a₂) : Set (_root_.FreeGroup α)) :=
    ⟨_root_.FreeGroup.of a₂, Set.mem_insert _ _⟩
  let ι : basisWords a₁ a₂ →
      (insert (_root_.FreeGroup.of a₂) (basisWords a₁ a₂) : Set (_root_.FreeGroup α)) :=
    fun w ↦ ⟨w.1, Set.mem_insert_of_mem _ w.2⟩
  have hw₀_not : w₀ ∉ Set.range ι := by
    rintro ⟨w, hw⟩
    exact of_notMem_basisWords a₁ a₂
      ((show w.1 = _root_.FreeGroup.of a₂ from congrArg Subtype.val hw) ▸ w.2)
  have hmem : quotElemCount 𝕜 α w₀.1 ∈ Submodule.span 𝕜
      ((fun w : (insert (_root_.FreeGroup.of a₂) (basisWords a₁ a₂) :
        Set (_root_.FreeGroup α)) ↦ quotElemCount 𝕜 α w.1) '' Set.range ι) := by
    rw [← Set.range_comp]
    exact quotElemCount_of_mem_span_basisWords ha
  exact hli.notMem_span_image hw₀_not hmem

/-- Concrete witness of `FreeGroup.quotBasis` over `ℝ` on `Fin 2`. -/
noncomputable def quotBasisFinTwoReal :
    Module.Basis (basisWords (0 : Fin 2) 1) ℝ (quotCounting ℝ (Fin 2)) :=
  quotBasis (NormedField.not_isUltrametricDist_of_rcLike ℝ) (by decide : (0 : Fin 2) ≠ 1)

/-- Concrete existence of a Brooks basis set and `ℝ`-basis of `quotBrooks ℝ (Fin 2)`. -/
theorem exists_quotBrooksBasis_finTwo_real :
    ∃ W : Set (_root_.FreeGroup (Fin 2)),
      IsBrooksBasisSet (0 : Fin 2) 1 W ∧ Nonempty (Module.Basis W ℝ (quotBrooks ℝ (Fin 2))) := by
  obtain ⟨W, hW⟩ := exists_isBrooksBasisSet (0 : Fin 2) 1
  exact ⟨W, hW, ⟨quotBrooksBasis (NormedField.not_isUltrametricDist_of_rcLike ℝ)
    (by decide : (0 : Fin 2) ≠ 1) hW⟩⟩

/-- Concrete simultaneous verification of the monoid, group, and Brooks basis and kernel theorems
over `ℚ`, `ℝ`, and `ℂ` for the two-letter alphabet `Fin 2`. -/
theorem bases_and_kernels_hold_over_rat_real_complex :
    (Nonempty (Module.Basis (FreeMonoid.basisWords (0 : Fin 2)) ℚ
        (FreeMonoid.quotCounting ℚ (Fin 2))) ∧
      Nonempty (Module.Basis (FreeMonoid.basisWords (0 : Fin 2)) ℝ
        (FreeMonoid.quotCounting ℝ (Fin 2))) ∧
      Nonempty (Module.Basis (FreeMonoid.basisWords (0 : Fin 2)) ℂ
        (FreeMonoid.quotCounting ℂ (Fin 2)))) ∧
    (Nonempty (Module.Basis (basisWords (0 : Fin 2) 1) ℚ (quotCounting ℚ (Fin 2))) ∧
      Nonempty (Module.Basis (basisWords (0 : Fin 2) 1) ℝ (quotCounting ℝ (Fin 2))) ∧
      Nonempty (Module.Basis (basisWords (0 : Fin 2) 1) ℂ (quotCounting ℂ (Fin 2)))) ∧
    ((∃ W : Set (_root_.FreeGroup (Fin 2)), IsBrooksBasisSet (0 : Fin 2) 1 W ∧
        Nonempty (Module.Basis W ℚ (quotBrooks ℚ (Fin 2)))) ∧
      (∃ W : Set (_root_.FreeGroup (Fin 2)), IsBrooksBasisSet (0 : Fin 2) 1 W ∧
        Nonempty (Module.Basis W ℝ (quotBrooks ℝ (Fin 2)))) ∧
      (∃ W : Set (_root_.FreeGroup (Fin 2)), IsBrooksBasisSet (0 : Fin 2) 1 W ∧
        Nonempty (Module.Basis W ℂ (quotBrooks ℂ (Fin 2))))) ∧
    ((FreeMonoid.boundedKernel ℚ (Fin 2) = Submodule.span ℚ
          (Set.range (FreeMonoid.leftExt ℚ (α := Fin 2)) ∪
            Set.range (FreeMonoid.rightExt ℚ (α := Fin 2))) ∧
        FreeMonoid.boundedKernel ℝ (Fin 2) = Submodule.span ℝ
          (Set.range (FreeMonoid.leftExt ℝ (α := Fin 2)) ∪
            Set.range (FreeMonoid.rightExt ℝ (α := Fin 2))) ∧
        FreeMonoid.boundedKernel ℂ (Fin 2) = Submodule.span ℂ
          (Set.range (FreeMonoid.leftExt ℂ (α := Fin 2)) ∪
            Set.range (FreeMonoid.rightExt ℂ (α := Fin 2)))) ∧
      (boundedKernel ℚ (Fin 2) = Submodule.span ℚ
          (Set.range (leftExt ℚ (α := Fin 2)) ∪ Set.range (rightExt ℚ (α := Fin 2))) ∧
        boundedKernel ℝ (Fin 2) = Submodule.span ℝ
          (Set.range (leftExt ℝ (α := Fin 2)) ∪ Set.range (rightExt ℝ (α := Fin 2))) ∧
        boundedKernel ℂ (Fin 2) = Submodule.span ℂ
          (Set.range (leftExt ℂ (α := Fin 2)) ∪ Set.range (rightExt ℂ (α := Fin 2)))) ∧
      (brooksCountingKernel ℚ (Fin 2) = Submodule.span ℚ
          (Set.range (symRel ℚ (α := Fin 2)) ∪ Set.range (symExt ℚ (α := Fin 2))) ∧
        brooksCountingKernel ℝ (Fin 2) = Submodule.span ℝ
          (Set.range (symRel ℝ (α := Fin 2)) ∪ Set.range (symExt ℝ (α := Fin 2))) ∧
        brooksCountingKernel ℂ (Fin 2) = Submodule.span ℂ
          (Set.range (symRel ℂ (α := Fin 2)) ∪ Set.range (symExt ℂ (α := Fin 2))))) := by
  have ha : (0 : Fin 2) ≠ 1 := by decide
  obtain ⟨W, hW⟩ := exists_isBrooksBasisSet (0 : Fin 2) 1
  have hmon : ∀ (𝕜 : Type) [NormedField 𝕜], ¬ IsUltrametricDist 𝕜 →
      Nonempty (Module.Basis (FreeMonoid.basisWords (0 : Fin 2)) 𝕜
        (FreeMonoid.quotCounting 𝕜 (Fin 2))) :=
    fun 𝕜 _ hArch ↦ ⟨FreeMonoid.quotBasis hArch 0⟩
  have hgrp : ∀ (𝕜 : Type) [NormedField 𝕜], ¬ IsUltrametricDist 𝕜 →
      Nonempty (Module.Basis (basisWords (0 : Fin 2) 1) 𝕜 (quotCounting 𝕜 (Fin 2))) :=
    fun 𝕜 _ hArch ↦ ⟨quotBasis hArch ha⟩
  have hbrk : ∀ (𝕜 : Type) [NormedField 𝕜], ¬ IsUltrametricDist 𝕜 →
      ∃ W : Set (_root_.FreeGroup (Fin 2)),
        IsBrooksBasisSet (0 : Fin 2) 1 W ∧ Nonempty (Module.Basis W 𝕜 (quotBrooks 𝕜 (Fin 2))) :=
    fun 𝕜 _ hArch ↦ ⟨W, hW, ⟨quotBrooksBasis hArch ha hW⟩⟩
  refine ⟨⟨hmon ℚ NormedField.not_isUltrametricDist_rat,
      hmon ℝ (NormedField.not_isUltrametricDist_of_rcLike ℝ),
      hmon ℂ (NormedField.not_isUltrametricDist_of_rcLike ℂ)⟩,
    ⟨hgrp ℚ NormedField.not_isUltrametricDist_rat,
      hgrp ℝ (NormedField.not_isUltrametricDist_of_rcLike ℝ),
      hgrp ℂ (NormedField.not_isUltrametricDist_of_rcLike ℂ)⟩,
    ⟨hbrk ℚ NormedField.not_isUltrametricDist_rat,
      hbrk ℝ (NormedField.not_isUltrametricDist_of_rcLike ℝ),
      hbrk ℂ (NormedField.not_isUltrametricDist_of_rcLike ℂ)⟩,
    ⟨⟨FreeMonoid.boundedKernel_eq_span_leftExt_rightExt NormedField.not_isUltrametricDist_rat,
        FreeMonoid.boundedKernel_eq_span_leftExt_rightExt
          (NormedField.not_isUltrametricDist_of_rcLike ℝ),
        FreeMonoid.boundedKernel_eq_span_leftExt_rightExt
          (NormedField.not_isUltrametricDist_of_rcLike ℂ)⟩,
      ⟨boundedKernel_eq_span_leftExt_rightExt NormedField.not_isUltrametricDist_rat,
        boundedKernel_eq_span_leftExt_rightExt (NormedField.not_isUltrametricDist_of_rcLike ℝ),
        boundedKernel_eq_span_leftExt_rightExt (NormedField.not_isUltrametricDist_of_rcLike ℂ)⟩,
      ⟨brooksCountingKernel_eq_span_symRel_symExt NormedField.not_isUltrametricDist_rat,
        brooksCountingKernel_eq_span_symRel_symExt (NormedField.not_isUltrametricDist_of_rcLike ℝ),
        brooksCountingKernel_eq_span_symRel_symExt
          (NormedField.not_isUltrametricDist_of_rcLike ℂ)⟩⟩⟩

end MainTheorems

end FreeGroup

end Papers.arxiv_2306_15520
