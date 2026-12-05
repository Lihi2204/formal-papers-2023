module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Do Sang Kim, Pham Tien Son, Nguyen Minh
   Tung, Nguyen Van Tuyen, "Coderivatives at infinity of set-valued mappings", arXiv:2311.18370,
   https://arxiv.org/abs/2311.18370. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18370.Defs
public import Papers.arxiv_2311_18370.FiniteDimNormalAndSec2

import PaperLib.Optimization.VariationalAnalysis.PreimageNormalCone
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Finite-Dimensional Normal Cone Intersection and Coderivative Calculus Rules

Finite-dimensional Mordukhovich normal cone intersection rule, coderivative sum rule, and
coderivative chain rule used in Sections 3 and 5 of Kim, Pham, Tung, and Tuyen (`arXiv:2311.18370`).

## Main declarations

- `Papers.arxiv_2311_18370.finiteDim_normalCone_inter_subset`
- `Papers.arxiv_2311_18370.finiteDim_coderivative_add_subset`
- `Papers.arxiv_2311_18370.finiteDim_coderivative_comp_subset`

## Source correspondence

Anchored to cited finite-dimensional calculus prerequisites in
`main.tex`:
- Section 3.1 (`line 408`, citing Mordukhovich 2018, Theorem 2.16):
  `finiteDim_normalCone_inter_subset`.
- Section 3.2 (`line 583`, citing Mordukhovich 2018, Theorem 3.9):
  `finiteDim_coderivative_add_subset`.
- Section 3.2 (`line 662`, citing Mordukhovich 2018, Theorem 3.11):
  `finiteDim_coderivative_comp_subset`.
-/

public section

namespace Papers.arxiv_2311_18370

open Filter Set Metric
open scoped Topology Pointwise InnerProductSpace

/-- **Mordukhovich [2018, Theorem 2.16]**: Normal cone intersection rule in finite-dimensional
real inner product spaces under the basic normal cone qualification
`N_{Ω₁}(xBar) ∩ (-N_{Ω₂}(xBar)) = {0}`. -/
theorem finiteDim_normalCone_inter_subset {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {Ω₁ Ω₂ : Set H} {xBar : H} (hx : xBar ∈ Ω₁ ∩ Ω₂)
    (hΩ₁ : IsLocallyClosedAt Ω₁ xBar) (hΩ₂ : IsLocallyClosedAt Ω₂ xBar)
    (hCQ : VariationalAnalysis.innerLimitingNormalCone Ω₁ xBar ∩
      (-VariationalAnalysis.innerLimitingNormalCone Ω₂ xBar) = {0}) :
    VariationalAnalysis.innerLimitingNormalCone (Ω₁ ∩ Ω₂) xBar ⊆
      VariationalAnalysis.innerLimitingNormalCone Ω₁ xBar +
        VariationalAnalysis.innerLimitingNormalCone Ω₂ xBar := by
  let L : H →L[ℝ] WithLp 2 (H × H) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℝ H).prod (ContinuousLinearMap.id ℝ H))
  let S : Set (WithLp 2 (H × H)) := WithLp.ofLp ⁻¹' (Ω₁ ×ˢ Ω₂)
  have hS_closed : ∃ W ∈ 𝓝 (L xBar), IsClosed (S ∩ W) := by
    rw [isLocallyClosedAt_iff] at hΩ₁ hΩ₂
    rcases hΩ₁ with ⟨V₁, hV₁, hV₁_cl⟩; rcases hΩ₂ with ⟨V₂, hV₂, hV₂_cl⟩
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ H H
    refine ⟨e ⁻¹' (V₁ ×ˢ V₂), e.continuous.continuousAt.preimage_mem_nhds
      (mem_nhds_prod_iff.2 ⟨V₁, hV₁, V₂, hV₂, Subset.rfl⟩), ?_⟩
    rw [show S ∩ (e ⁻¹' (V₁ ×ˢ V₂)) = e ⁻¹' ((Ω₁ ∩ V₁) ×ˢ (Ω₂ ∩ V₂)) from
      Set.ext fun p ↦ by
        change ((e p).1 ∈ Ω₁ ∧ (e p).2 ∈ Ω₂) ∧ ((e p).1 ∈ V₁ ∧ (e p).2 ∈ V₂) ↔
          ((e p).1 ∈ Ω₁ ∧ (e p).1 ∈ V₁) ∧ ((e p).2 ∈ Ω₂ ∧ (e p).2 ∈ V₂)
        tauto]
    exact (IsClosed.prod hV₁_cl hV₂_cl).preimage e.continuous
  have hadj : ∀ η : WithLp 2 (H × H), ContinuousLinearMap.adjoint L η = η.fst + η.snd :=
    fun η ↦ ext_inner_right ℝ fun u ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left]
      change ⟪η, WithLp.toLp 2 (u, u)⟫_ℝ = _
      rw [WithLp.prod_inner_apply, inner_add_left]; rfl
  have hsub := VariationalAnalysis.innerLimitingNormalCone_preimage_subset_of_contDiffAt
    L.contDiff.contDiffAt (by simpa [L, S] using hx) hS_closed fun η hη hadj0 ↦ by
      rw [L.fderiv, hadj] at hadj0
      have hprod := VariationalAnalysis.mem_innerLimitingNormalCone_prodLp_iff.1 hη
      have hx1 : (L xBar).fst = xBar := rfl
      have hx2 : (L xBar).snd = xBar := rfl
      have hmem : η.fst ∈ VariationalAnalysis.innerLimitingNormalCone Ω₁ xBar ∩
          (-VariationalAnalysis.innerLimitingNormalCone Ω₂ xBar) :=
        ⟨hx1 ▸ hprod.1, by simpa [hx2, (eq_neg_of_add_eq_zero_right hadj0).symm] using hprod.2⟩
      rw [hCQ, mem_singleton_iff] at hmem
      exact WithLp.ofLp_injective (p := 2)
        (Prod.ext hmem (by rw [hmem, zero_add] at hadj0; exact hadj0))
  rw [show (L : H → WithLp 2 (H × H)) ⁻¹' S = Ω₁ ∩ Ω₂ from Set.ext fun x ↦ by simp [L, S]]
    at hsub
  intro ξ hξ; rcases hsub hξ with ⟨η, hη, rfl⟩; rw [L.fderiv, hadj]
  have hprod := VariationalAnalysis.mem_innerLimitingNormalCone_prodLp_iff.1 hη
  exact Set.add_mem_add hprod.1 hprod.2

section CoderivativeMaps

variable {H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]

private abbrev Lp3 (H₁ H₂ H₃ : Type*) := WithLp 2 (H₁ × WithLp 2 (H₂ × H₃))

private def mkLp3 (x : H₁) (z : H₂) (y : H₃) : Lp3 H₁ H₂ H₃ :=
  WithLp.toLp 2 (x, WithLp.toLp 2 (z, y))

omit [InnerProductSpace ℝ H₁] [InnerProductSpace ℝ H₂] [InnerProductSpace ℝ H₃] in
private lemma lp3_eq_zero {η : Lp3 H₁ H₂ H₃}
    (h1 : η.fst = 0) (h2 : η.snd.fst = 0) (h3 : η.snd.snd = 0) : η = 0 :=
  WithLp.ofLp_injective (p := 2)
    (Prod.ext h1 (WithLp.ofLp_injective (p := 2) (Prod.ext h2 h3)))

private def lp3FstSnd : Lp3 H₁ H₂ H₃ →L[ℝ] WithLp 2 (H₁ × H₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap.comp
    (((ContinuousLinearMap.fst ℝ H₁ (WithLp 2 (H₂ × H₃))).prod
      ((ContinuousLinearMap.fst ℝ H₂ H₃).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ H₂ H₃).toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ H₁ (WithLp 2 (H₂ × H₃)))))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ H₁
        (WithLp 2 (H₂ × H₃))).toContinuousLinearMap)

private lemma lp3FstSnd_adjoint_apply [FiniteDimensional ℝ H₁]
    [FiniteDimensional ℝ H₂] [FiniteDimensional ℝ H₃] (q : WithLp 2 (H₁ × H₂)) :
    ContinuousLinearMap.adjoint (lp3FstSnd (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)) q =
      mkLp3 q.fst q.snd (0 : H₃) :=
  ext_inner_right ℝ fun p ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp [lp3FstSnd, mkLp3, WithLp.prod_inner_apply]

private def lp3FstTrd : Lp3 H₁ H₂ H₃ →L[ℝ] WithLp 2 (H₁ × H₃) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₃).symm.toContinuousLinearMap.comp
    (((ContinuousLinearMap.fst ℝ H₁ (WithLp 2 (H₂ × H₃))).prod
      ((ContinuousLinearMap.snd ℝ H₂ H₃).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ H₂ H₃).toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ H₁ (WithLp 2 (H₂ × H₃)))))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ H₁
        (WithLp 2 (H₂ × H₃))).toContinuousLinearMap)

private lemma lp3FstTrd_adjoint_apply [FiniteDimensional ℝ H₁]
    [FiniteDimensional ℝ H₂] [FiniteDimensional ℝ H₃] (q : WithLp 2 (H₁ × H₃)) :
    ContinuousLinearMap.adjoint (lp3FstTrd (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)) q =
      mkLp3 q.fst (0 : H₂) q.snd :=
  ext_inner_right ℝ fun p ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp [lp3FstTrd, mkLp3, WithLp.prod_inner_apply]

private def lp3SndTrd : Lp3 H₁ H₂ H₃ →L[ℝ] WithLp 2 (H₂ × H₃) :=
  (ContinuousLinearMap.snd ℝ H₁ (WithLp 2 (H₂ × H₃))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ (WithLp 2 (H₂ × H₃))).toContinuousLinearMap

private lemma lp3SndTrd_adjoint_apply [FiniteDimensional ℝ H₁]
    [FiniteDimensional ℝ H₂] [FiniteDimensional ℝ H₃] (q : WithLp 2 (H₂ × H₃)) :
    ContinuousLinearMap.adjoint (lp3SndTrd (H₁ := H₁) (H₂ := H₂) (H₃ := H₃)) q =
      mkLp3 (0 : H₁) q.fst q.snd :=
  ext_inner_right ℝ fun p ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp [lp3SndTrd, mkLp3, WithLp.prod_inner_apply]

private def lp3AddSndTrd : Lp3 H₁ H₂ H₂ →L[ℝ] WithLp 2 (H₁ × H₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.toContinuousLinearMap.comp
    (((ContinuousLinearMap.fst ℝ H₁ (WithLp 2 (H₂ × H₂))).prod
      ((ContinuousLinearMap.fst ℝ H₂ H₂ + ContinuousLinearMap.snd ℝ H₂ H₂).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ H₂ H₂).toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ H₁ (WithLp 2 (H₂ × H₂)))))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ H₁
        (WithLp 2 (H₂ × H₂))).toContinuousLinearMap)

private lemma lp3AddSndTrd_adjoint_apply [FiniteDimensional ℝ H₁]
    [FiniteDimensional ℝ H₂] (q : WithLp 2 (H₁ × H₂)) :
    ContinuousLinearMap.adjoint (lp3AddSndTrd (H₁ := H₁) (H₂ := H₂)) q =
      mkLp3 q.fst q.snd q.snd :=
  ext_inner_right ℝ fun p ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp [lp3AddSndTrd, mkLp3, WithLp.prod_inner_apply, inner_add_right]

private lemma isClosed_preimage_withLp2 {E A B : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    (π : E →L[ℝ] WithLp 2 (A × B)) {G : Set (A × B)} (hG : IsClosed G) :
    IsClosed (π ⁻¹' (WithLp.ofLp ⁻¹' G)) :=
  (hG.preimage (WithLp.prodContinuousLinearEquiv 2 ℝ A B).continuous).preimage π.continuous

private lemma mem_innerLimitingNormalCone_preimage_withLp2_iff
    {E A B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    (π : E →L[ℝ] WithLp 2 (A × B)) (hπ : Function.Surjective π)
    {G : Set (A × B)} (hG : IsClosed G) {p₀ : E} (hp₀ : π p₀ ∈ WithLp.ofLp ⁻¹' G) (η : E) :
    η ∈ VariationalAnalysis.innerLimitingNormalCone (π ⁻¹' (WithLp.ofLp ⁻¹' G)) p₀ ↔
      ∃ q ∈ prodLimitingNormalCone G (WithLp.ofLp (π p₀)),
        ContinuousLinearMap.adjoint π (WithLp.toLp 2 q) = η := by
  rw [VariationalAnalysis.innerLimitingNormalCone_preimage_eq_of_contDiffAt_surjective
    π.contDiff.contDiffAt hp₀ ⟨Set.univ, univ_mem, by
      rw [Set.inter_univ]; exact hG.preimage (WithLp.prodContinuousLinearEquiv 2 ℝ A B).continuous⟩
    (by simpa [π.fderiv] using hπ), π.fderiv]
  exact ⟨fun ⟨q, hq, heq⟩ ↦ ⟨WithLp.ofLp q, mem_prodLimitingNormalCone_iff_withLp.2 hq, heq⟩,
    fun ⟨q, hq, heq⟩ ↦ ⟨WithLp.toLp 2 q, mem_prodLimitingNormalCone_iff_withLp.1 hq, heq⟩⟩

private lemma mem_innerLimitingNormalCone_lp3FstSnd_iff [FiniteDimensional ℝ H₁]
    [FiniteDimensional ℝ H₂] [FiniteDimensional ℝ H₃]
    {G : Set (H₁ × H₂)} (hG : IsClosed G) {x : H₁} {z : H₂} {y : H₃}
    (hxz : (x, z) ∈ G) (η : Lp3 H₁ H₂ H₃) :
    η ∈ VariationalAnalysis.innerLimitingNormalCone
        ((lp3FstSnd : Lp3 H₁ H₂ H₃ → _) ⁻¹' (WithLp.ofLp ⁻¹' G)) (mkLp3 x z y) ↔
      (η.fst, η.snd.fst) ∈ prodLimitingNormalCone G (x, z) ∧ η.snd.snd = 0 := by
  have hpre := mem_innerLimitingNormalCone_preimage_withLp2_iff
    (lp3FstSnd (H₁ := H₁) (H₂ := H₂) (H₃ := H₃))
    (fun q ↦ ⟨mkLp3 q.fst q.snd 0, rfl⟩) hG (p₀ := mkLp3 x z y) hxz η
  rw [hpre]
  simp only [lp3FstSnd_adjoint_apply]
  exact ⟨fun ⟨q, hq, heq⟩ ↦ heq ▸ ⟨hq, rfl⟩,
    fun ⟨hq, h0⟩ ↦ ⟨(η.fst, η.snd.fst), hq, WithLp.ofLp_injective (p := 2)
      (Prod.ext rfl (WithLp.ofLp_injective (p := 2) (Prod.ext rfl h0.symm)))⟩⟩

private lemma mem_innerLimitingNormalCone_lp3FstTrd_iff [FiniteDimensional ℝ H₁]
    [FiniteDimensional ℝ H₂] [FiniteDimensional ℝ H₃]
    {G : Set (H₁ × H₃)} (hG : IsClosed G) {x : H₁} {z : H₂} {y : H₃}
    (hxy : (x, y) ∈ G) (η : Lp3 H₁ H₂ H₃) :
    η ∈ VariationalAnalysis.innerLimitingNormalCone
        ((lp3FstTrd : Lp3 H₁ H₂ H₃ → _) ⁻¹' (WithLp.ofLp ⁻¹' G)) (mkLp3 x z y) ↔
      (η.fst, η.snd.snd) ∈ prodLimitingNormalCone G (x, y) ∧ η.snd.fst = 0 := by
  have hpre := mem_innerLimitingNormalCone_preimage_withLp2_iff
    (lp3FstTrd (H₁ := H₁) (H₂ := H₂) (H₃ := H₃))
    (fun q ↦ ⟨mkLp3 q.fst 0 q.snd, rfl⟩) hG (p₀ := mkLp3 x z y) hxy η
  rw [hpre]
  simp only [lp3FstTrd_adjoint_apply]
  exact ⟨fun ⟨q, hq, heq⟩ ↦ heq ▸ ⟨hq, rfl⟩,
    fun ⟨hq, h0⟩ ↦ ⟨(η.fst, η.snd.snd), hq, WithLp.ofLp_injective (p := 2)
      (Prod.ext rfl (WithLp.ofLp_injective (p := 2) (Prod.ext h0.symm rfl)))⟩⟩

private lemma mem_innerLimitingNormalCone_lp3SndTrd_iff [FiniteDimensional ℝ H₁]
    [FiniteDimensional ℝ H₂] [FiniteDimensional ℝ H₃]
    {G : Set (H₂ × H₃)} (hG : IsClosed G) {x : H₁} {z : H₂} {y : H₃}
    (hzy : (z, y) ∈ G) (η : Lp3 H₁ H₂ H₃) :
    η ∈ VariationalAnalysis.innerLimitingNormalCone
        ((lp3SndTrd : Lp3 H₁ H₂ H₃ → _) ⁻¹' (WithLp.ofLp ⁻¹' G)) (mkLp3 x z y) ↔
      (η.snd.fst, η.snd.snd) ∈ prodLimitingNormalCone G (z, y) ∧ η.fst = 0 := by
  have hpre := mem_innerLimitingNormalCone_preimage_withLp2_iff
    (lp3SndTrd (H₁ := H₁) (H₂ := H₂) (H₃ := H₃))
    (fun q ↦ ⟨mkLp3 0 q.fst q.snd, rfl⟩) hG (p₀ := mkLp3 x z y) hzy η
  rw [hpre]
  simp only [lp3SndTrd_adjoint_apply]
  exact ⟨fun ⟨q, hq, heq⟩ ↦ heq ▸ ⟨hq, rfl⟩,
    fun ⟨hq, h0⟩ ↦ ⟨(η.snd.fst, η.snd.snd), hq,
      WithLp.ofLp_injective (p := 2) (Prod.ext h0.symm rfl)⟩⟩

private lemma tendsto_mkLp3 {α : Type*} {l : Filter α}
    {f : α → H₁} {g : α → H₂} {h : α → H₃} {x : H₁} {z : H₂} {y : H₃}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 z)) (hh : Tendsto h l (𝓝 y)) :
    Tendsto (fun a ↦ mkLp3 (f a) (g a) (h a)) l (𝓝 (mkLp3 x z y)) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁
    (WithLp 2 (H₂ × H₃))).symm.continuous.tendsto _).comp
    (hf.prodMk_nhds (((WithLp.prodContinuousLinearEquiv 2 ℝ H₂ H₃).symm.continuous.tendsto _).comp
      (hg.prodMk_nhds hh)))

private lemma lp3_inter_normalCone_split [FiniteDimensional ℝ H₁]
    [FiniteDimensional ℝ H₂] [FiniteDimensional ℝ H₃]
    {A B C D : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    {π₁ : Lp3 H₁ H₂ H₃ →L[ℝ] WithLp 2 (A × B)}
    {π₂ : Lp3 H₁ H₂ H₃ →L[ℝ] WithLp 2 (C × D)}
    {G₁ : Set (A × B)} (hG₁ : IsClosed G₁) {G₂ : Set (C × D)} (hG₂ : IsClosed G₂)
    {p₀ : Lp3 H₁ H₂ H₃} (hp₁ : WithLp.ofLp (π₁ p₀) ∈ G₁) (hp₂ : WithLp.ofLp (π₂ p₀) ∈ G₂)
    {P₁ P₂ : Lp3 H₁ H₂ H₃ → Prop}
    (h₁ : ∀ η, η ∈ VariationalAnalysis.innerLimitingNormalCone
      (π₁ ⁻¹' (WithLp.ofLp ⁻¹' G₁)) p₀ ↔ P₁ η)
    (h₂ : ∀ η, η ∈ VariationalAnalysis.innerLimitingNormalCone
      (π₂ ⁻¹' (WithLp.ofLp ⁻¹' G₂)) p₀ ↔ P₂ η)
    (h0₁ : P₁ 0) (h0₂ : P₂ 0) (hCQ : ∀ η, P₁ η → P₂ (-η) → η = 0)
    {ξ : Lp3 H₁ H₂ H₃}
    (hξ : ξ ∈ VariationalAnalysis.innerLimitingNormalCone
      ((π₁ ⁻¹' (WithLp.ofLp ⁻¹' G₁)) ∩ (π₂ ⁻¹' (WithLp.ofLp ⁻¹' G₂))) p₀) :
    ∃ η₁ η₂, P₁ η₁ ∧ P₂ η₂ ∧ η₁ + η₂ = ξ := by
  have hCQ_prod :
      VariationalAnalysis.innerLimitingNormalCone (π₁ ⁻¹' (WithLp.ofLp ⁻¹' G₁)) p₀ ∩
        (-VariationalAnalysis.innerLimitingNormalCone (π₂ ⁻¹' (WithLp.ofLp ⁻¹' G₂)) p₀) = {0} := by
    ext η; simp only [mem_inter_iff, Set.mem_neg, mem_singleton_iff, h₁, h₂]
    exact ⟨fun ⟨a, b⟩ ↦ hCQ η a b, fun h0 ↦ h0 ▸ ⟨h0₁, by simpa using h0₂⟩⟩
  have hp_mem : p₀ ∈ (π₁ ⁻¹' (WithLp.ofLp ⁻¹' G₁)) ∩ (π₂ ⁻¹' (WithLp.ofLp ⁻¹' G₂)) :=
    ⟨hp₁, hp₂⟩
  rcases finiteDim_normalCone_inter_subset (H := Lp3 H₁ H₂ H₃) hp_mem
    (isLocallyClosedAt_iff.2 ⟨Set.univ, univ_mem, by simpa using isClosed_preimage_withLp2 π₁ hG₁⟩)
    (isLocallyClosedAt_iff.2 ⟨Set.univ, univ_mem, by simpa using isClosed_preimage_withLp2 π₂ hG₂⟩)
    hCQ_prod hξ with ⟨η₁, hη₁, η₂, hη₂, heq⟩
  exact ⟨η₁, η₂, (h₁ η₁).1 hη₁, (h₂ η₂).1 hη₂, heq⟩

/-- **Mordukhovich [2018, Theorem 3.9]**: Coderivative sum rule for closed-graph set-valued
mappings on finite-dimensional real inner product spaces. -/
theorem finiteDim_coderivative_add_subset [FiniteDimensional ℝ H₁] [FiniteDimensional ℝ H₂]
    {F₁ F₂ : H₁ → Set H₂}
    (hF₁ : IsClosed (SetValuedMap.graph F₁)) (hF₂ : IsClosed (SetValuedMap.graph F₂))
    {x : H₁} {y v : H₂}
    (hbdd : ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, ∃ ρ > (0 : ℝ),
      ∀ x' ∈ U, ∀ z₁ ∈ F₁ x', ∀ z₂ ∈ F₂ x', z₁ + z₂ ∈ V → ‖z₁‖ ≤ ρ ∧ ‖z₂‖ ≤ ρ)
    (hCQ : ∀ z₁ ∈ F₁ x, ∀ z₂ ∈ F₂ x, z₁ + z₂ = y →
      VariationalAnalysis.innerLimitingCoderivative F₁ x z₁ 0 ∩
        (-VariationalAnalysis.innerLimitingCoderivative F₂ x z₂ 0) = {0}) :
    VariationalAnalysis.innerLimitingCoderivative (setValuedAdd F₁ F₂) x y v ⊆
      {u | ∃ z₁ ∈ F₁ x, ∃ z₂ ∈ F₂ x, z₁ + z₂ = y ∧
        u ∈ VariationalAnalysis.innerLimitingCoderivative F₁ x z₁ v +
          VariationalAnalysis.innerLimitingCoderivative F₂ x z₂ v} := by
  intro u hu
  rcases exists_seq_of_innerLimitingCoderivative hu with
    ⟨xk, uk, yk, vk, hpk_mem, hxk_lim, hyk_lim, huk_lim, hvk_lim, hqk_norm⟩
  choose z1k hz1k z2k hz2k hyk_sum using fun k ↦ mem_setValuedAdd_iff.1 (hpk_mem k)
  rcases hbdd with ⟨U, hU, V, hV, ρ, hρ, hbdd_ineq⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hxk_lim.eventually hU).and (hyk_lim.eventually hV))
  obtain ⟨z₁, _, φ₁, hφ₁, hz1_lim⟩ := (isCompact_closedBall (0 : H₂) ρ).isSeqCompact fun m ↦ by
    have hn := hN (m + N) (Nat.le_add_left N m); rw [Metric.mem_closedBall, dist_zero_right]
    exact (hbdd_ineq _ hn.1 _ (hz1k _) _ (hz2k _) (hyk_sum _ ▸ hn.2)).1
  obtain ⟨z₂, _, φ₂, hφ₂, hz2_lim⟩ := (isCompact_closedBall (0 : H₂) ρ).isSeqCompact fun j ↦ by
    have hn := hN (φ₁ j + N) (Nat.le_add_left N _); rw [Metric.mem_closedBall, dist_zero_right]
    exact (hbdd_ineq _ hn.1 _ (hz1k _) _ (hz2k _) (hyk_sum _ ▸ hn.2)).2
  let ψ : ℕ → ℕ := fun j ↦ φ₁ (φ₂ j) + N
  have hψ : Tendsto ψ atTop atTop :=
    (tendsto_add_atTop_nat N).comp (hφ₁.tendsto_atTop.comp hφ₂.tendsto_atTop)
  have hz1_lim' : Tendsto (fun j ↦ z1k (ψ j)) atTop (𝓝 z₁) := hz1_lim.comp hφ₂.tendsto_atTop
  have hz1_mem : z₁ ∈ F₁ x := hF₁.mem_of_tendsto
    ((hxk_lim.comp hψ).prodMk_nhds hz1_lim') (.of_forall fun j ↦ hz1k (ψ j))
  have hz2_mem : z₂ ∈ F₂ x := hF₂.mem_of_tendsto
    ((hxk_lim.comp hψ).prodMk_nhds hz2_lim) (.of_forall fun j ↦ hz2k (ψ j))
  have hy_eq : z₁ + z₂ = y := tendsto_nhds_unique (hz1_lim'.add hz2_lim)
    ((hyk_lim.comp hψ).congr fun j ↦ hyk_sum (ψ j))
  have hmem_inter : mkLp3 u (-v) (-v) ∈ VariationalAnalysis.innerLimitingNormalCone
      (((lp3FstSnd : Lp3 H₁ H₂ H₂ → _) ⁻¹' (WithLp.ofLp ⁻¹' SetValuedMap.graph F₁)) ∩
        ((lp3FstTrd : Lp3 H₁ H₂ H₂ → _) ⁻¹' (WithLp.ofLp ⁻¹' SetValuedMap.graph F₂)))
      (mkLp3 x z₁ z₂) := by
    rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq]
    refine ⟨fun j ↦ mkLp3 (xk (ψ j)) (z1k (ψ j)) (z2k (ψ j)),
      fun j ↦ mkLp3 (uk (ψ j)) (-vk (ψ j)) (-vk (ψ j)), fun j ↦ ⟨hz1k (ψ j), hz2k (ψ j)⟩,
      tendsto_mkLp3 (hxk_lim.comp hψ) hz1_lim' hz2_lim,
      tendsto_mkLp3 (huk_lim.comp hψ) (hvk_lim.comp hψ).neg (hvk_lim.comp hψ).neg, fun j ↦ ?_⟩
    have hadj := VariationalAnalysis.adjoint_mem_innerFrechetNormalCone_preimage_of_hasFDerivAt
      (lp3AddSndTrd.hasFDerivAt (x := mkLp3 (xk (ψ j)) (z1k (ψ j)) (z2k (ψ j))))
      (show WithLp.toLp 2 (uk (ψ j), -vk (ψ j)) ∈ VariationalAnalysis.innerFrechetNormalCone
          (WithLp.ofLp ⁻¹' SetValuedMap.graph (setValuedAdd F₁ F₂))
          (WithLp.toLp 2 (xk (ψ j), z1k (ψ j) + z2k (ψ j))) by
        rw [← hyk_sum (ψ j)]; exact mem_prodFrechetNormalCone_iff_withLp.1 (hqk_norm (ψ j)))
    rw [lp3AddSndTrd_adjoint_apply, VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos]
      at hadj
    refine VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos.2
      ⟨⟨hz1k (ψ j), hz2k (ψ j)⟩, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hδ_ineq⟩ := hadj.2 ε hε
    exact ⟨δ, hδ, fun y hy hnorm ↦
      hδ_ineq y (mem_setValuedAdd_iff.2 ⟨y.snd.fst, hy.1, y.snd.snd, hy.2, rfl⟩) hnorm⟩
  have hp₁ : WithLp.ofLp (lp3FstSnd (mkLp3 x z₁ z₂)) ∈ SetValuedMap.graph F₁ := hz1_mem
  have hp₂ : WithLp.ofLp (lp3FstTrd (mkLp3 x z₁ z₂)) ∈ SetValuedMap.graph F₂ := hz2_mem
  rcases lp3_inter_normalCone_split hF₁ hF₂ hp₁ hp₂
    (mem_innerLimitingNormalCone_lp3FstSnd_iff hF₁ (y := z₂) hz1_mem)
    (mem_innerLimitingNormalCone_lp3FstTrd_iff hF₂ (z := z₁) hz2_mem)
    ⟨zero_mem_prodLimitingNormalCone hz1_mem, rfl⟩
    ⟨zero_mem_prodLimitingNormalCone hz2_mem, rfl⟩
    (fun η ⟨h1_gph, h1_snd⟩ ⟨h2_gph, h2_fst⟩ ↦ by
      have h2_fst0 : η.snd.fst = 0 := neg_eq_zero.1 (by simpa using h2_fst)
      have h1_snd0 : -η.snd.snd = 0 := by simp [h1_snd]
      have hu0 : η.fst ∈ VariationalAnalysis.innerLimitingCoderivative F₁ x z₁ 0 ∩
          (-VariationalAnalysis.innerLimitingCoderivative F₂ x z₂ 0) :=
        ⟨by rw [← mem_prodLimitingNormalCone_graph_iff_innerLimitingCoderivative, neg_zero]
            simpa [h2_fst0] using h1_gph,
          by simpa using (mem_prodLimitingNormalCone_graph_iff_innerLimitingCoderivative.1
            (by simpa [h1_snd0, neg_zero] using h2_gph :
              (-η.fst, -(0 : H₂)) ∈ prodLimitingNormalCone (SetValuedMap.graph F₂) (x, z₂)))⟩
      rw [hCQ z₁ hz1_mem z₂ hz2_mem hy_eq, mem_singleton_iff] at hu0
      exact lp3_eq_zero hu0 h2_fst0 h1_snd)
    hmem_inter with ⟨η₁, η₂, ⟨h1_gph, h1_snd⟩, ⟨h2_gph, h2_fst⟩, heq_sum⟩
  have hv1 : η₁.snd.fst = -v := by
    have h := congrArg (fun p ↦ p.snd.fst) heq_sum; dsimp [mkLp3] at h; simpa [h2_fst] using h
  have hv2 : η₂.snd.snd = -v := by
    have h := congrArg (fun p ↦ p.snd.snd) heq_sum; dsimp [mkLp3] at h; simpa [h1_snd] using h
  refine ⟨z₁, hz1_mem, z₂, hz2_mem, hy_eq, η₁.fst, ?_, η₂.fst, ?_, congrArg (fun p ↦ p.fst) heq_sum⟩
  · rw [← mem_prodLimitingNormalCone_graph_iff_innerLimitingCoderivative]
    simpa [hv1] using h1_gph
  · rw [← mem_prodLimitingNormalCone_graph_iff_innerLimitingCoderivative]
    simpa [hv2] using h2_gph

/-- **Mordukhovich [2018, Theorem 3.11]**: Coderivative chain rule for closed-graph set-valued
mappings on finite-dimensional real inner product spaces. -/
theorem finiteDim_coderivative_comp_subset [FiniteDimensional ℝ H₁]
    [FiniteDimensional ℝ H₂] [FiniteDimensional ℝ H₃]
    {F₁ : H₁ → Set H₂} {F₂ : H₂ → Set H₃}
    (hF₁ : IsClosed (SetValuedMap.graph F₁)) (hF₂ : IsClosed (SetValuedMap.graph F₂))
    {x : H₁} {y v : H₃}
    (hbdd : ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, ∃ ρ > (0 : ℝ),
      ∀ x' ∈ U, ∀ z' ∈ F₁ x', ∀ y' ∈ F₂ z', y' ∈ V → ‖z'‖ ≤ ρ)
    (hCQ : ∀ z ∈ F₁ x, y ∈ F₂ z →
      VariationalAnalysis.innerLimitingCoderivative F₂ z y 0 ∩
        {w | (0 : H₁) ∈ VariationalAnalysis.innerLimitingCoderivative F₁ x z w} = {0}) :
    VariationalAnalysis.innerLimitingCoderivative (setValuedComp F₂ F₁) x y v ⊆
      {u | ∃ z ∈ F₁ x, y ∈ F₂ z ∧
        u ∈ SetValuedMap.image (VariationalAnalysis.innerLimitingCoderivative F₁ x z)
          (VariationalAnalysis.innerLimitingCoderivative F₂ z y v)} := by
  intro u hu
  rcases exists_seq_of_innerLimitingCoderivative hu with
    ⟨xk, uk, yk, vk, hpk_mem, hxk_lim, hyk_lim, huk_lim, hvk_lim, hqk_norm⟩
  choose zk hzk_F1 hyk_F2 using fun k ↦ mem_setValuedComp_iff.1 (hpk_mem k)
  rcases hbdd with ⟨U, hU, V, hV, ρ, hρ, hbdd_ineq⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hxk_lim.eventually hU).and (hyk_lim.eventually hV))
  obtain ⟨z, _, φ, hφ, hz_lim⟩ := (isCompact_closedBall (0 : H₂) ρ).isSeqCompact fun m ↦ by
    have hn := hN (m + N) (Nat.le_add_left N m); rw [Metric.mem_closedBall, dist_zero_right]
    exact hbdd_ineq _ hn.1 _ (hzk_F1 _) _ (hyk_F2 _) hn.2
  let ψ : ℕ → ℕ := fun j ↦ φ j + N
  have hψ : Tendsto ψ atTop atTop := (tendsto_add_atTop_nat N).comp hφ.tendsto_atTop
  have hz_F1 : z ∈ F₁ x := hF₁.mem_of_tendsto
    ((hxk_lim.comp hψ).prodMk_nhds hz_lim) (.of_forall fun j ↦ hzk_F1 (ψ j))
  have hy_F2 : y ∈ F₂ z := hF₂.mem_of_tendsto
    (hz_lim.prodMk_nhds (hyk_lim.comp hψ)) (.of_forall fun j ↦ hyk_F2 (ψ j))
  have hmem_inter : mkLp3 u (0 : H₂) (-v) ∈ VariationalAnalysis.innerLimitingNormalCone
      (((lp3FstSnd : Lp3 H₁ H₂ H₃ → _) ⁻¹' (WithLp.ofLp ⁻¹' SetValuedMap.graph F₁)) ∩
        ((lp3SndTrd : Lp3 H₁ H₂ H₃ → _) ⁻¹' (WithLp.ofLp ⁻¹' SetValuedMap.graph F₂)))
      (mkLp3 x z y) := by
    rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq]
    refine ⟨fun j ↦ mkLp3 (xk (ψ j)) (zk (ψ j)) (yk (ψ j)),
      fun j ↦ mkLp3 (uk (ψ j)) (0 : H₂) (-vk (ψ j)), fun j ↦ ⟨hzk_F1 (ψ j), hyk_F2 (ψ j)⟩,
      tendsto_mkLp3 (hxk_lim.comp hψ) hz_lim (hyk_lim.comp hψ),
      tendsto_mkLp3 (huk_lim.comp hψ) tendsto_const_nhds (hvk_lim.comp hψ).neg, fun j ↦ ?_⟩
    have hadj := VariationalAnalysis.adjoint_mem_innerFrechetNormalCone_preimage_of_hasFDerivAt
      (lp3FstTrd.hasFDerivAt (x := mkLp3 (xk (ψ j)) (zk (ψ j)) (yk (ψ j))))
      (mem_prodFrechetNormalCone_iff_withLp.1 (hqk_norm (ψ j)))
    rw [lp3FstTrd_adjoint_apply, VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos]
      at hadj
    refine VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos.2
      ⟨⟨hzk_F1 (ψ j), hyk_F2 (ψ j)⟩, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hδ_ineq⟩ := hadj.2 ε hε
    exact ⟨δ, hδ, fun p' hp' hnorm ↦
      hδ_ineq p' (mem_setValuedComp_iff.2 ⟨p'.snd.fst, hp'.1, hp'.2⟩) hnorm⟩
  have hp₁ : WithLp.ofLp (lp3FstSnd (mkLp3 x z y)) ∈ SetValuedMap.graph F₁ := hz_F1
  have hp₂ : WithLp.ofLp (lp3SndTrd (mkLp3 x z y)) ∈ SetValuedMap.graph F₂ := hy_F2
  rcases lp3_inter_normalCone_split hF₁ hF₂ hp₁ hp₂
    (mem_innerLimitingNormalCone_lp3FstSnd_iff hF₁ (y := y) hz_F1)
    (mem_innerLimitingNormalCone_lp3SndTrd_iff hF₂ (x := x) hy_F2)
    ⟨zero_mem_prodLimitingNormalCone hz_F1, rfl⟩
    ⟨zero_mem_prodLimitingNormalCone hy_F2, rfl⟩
    (fun η ⟨h1_gph, h1_snd⟩ ⟨h2_gph, h2_fst⟩ ↦ by
      have hfst0 : η.fst = 0 := neg_eq_zero.1 (by simpa using h2_fst)
      have h1_snd' : -η.snd.snd = 0 := by simp [h1_snd]
      have hw0 : -η.snd.fst ∈ VariationalAnalysis.innerLimitingCoderivative F₂ z y 0 ∩
          {w | (0 : H₁) ∈ VariationalAnalysis.innerLimitingCoderivative F₁ x z w} :=
        ⟨by rw [← mem_prodLimitingNormalCone_graph_iff_innerLimitingCoderivative, neg_zero]
            simpa [h1_snd'] using h2_gph,
          by rw [mem_ofPred_eq, ← mem_prodLimitingNormalCone_graph_iff_innerLimitingCoderivative,
            neg_neg]; simpa [hfst0] using h1_gph⟩
      rw [hCQ z hz_F1 hy_F2, mem_singleton_iff] at hw0
      exact lp3_eq_zero hfst0 (neg_eq_zero.1 hw0) h1_snd)
    hmem_inter with ⟨η₁, η₂, ⟨h1_gph, h1_snd⟩, ⟨h2_gph, h2_fst⟩, heq_sum⟩
  have hu_eq : η₁.fst = u := by
    have h := congrArg (fun p ↦ p.fst) heq_sum; dsimp [mkLp3] at h; simpa [h2_fst] using h
  have hv_eq : η₂.snd.snd = -v := by
    have h := congrArg (fun p ↦ p.snd.snd) heq_sum; dsimp [mkLp3] at h; simpa [h1_snd] using h
  refine ⟨z, hz_F1, hy_F2, ?_⟩
  rw [SetValuedMap.image_def, Set.mem_iUnion₂]
  refine ⟨η₂.snd.fst, ?_, ?_⟩
  · rw [← mem_prodLimitingNormalCone_graph_iff_innerLimitingCoderivative]
    simpa [hv_eq] using h2_gph
  · rw [← mem_prodLimitingNormalCone_graph_iff_innerLimitingCoderivative]
    have hsnd_fst : η₁.snd.fst = -η₂.snd.fst :=
      eq_neg_of_add_eq_zero_left (congrArg (fun p ↦ p.snd.fst) heq_sum)
    simpa [hu_eq, hsnd_fst] using h1_gph

end CoderivativeMaps

end Papers.arxiv_2311_18370
