module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqiao Wangni, "Deep Nonparametric
   Convexified Filtering for Computational Photography, Image Synthesis and Adversarial
   Defense", arXiv:2309.06724 (v1), https://arxiv.org/abs/2309.06724v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.InputConvexNetwork.LayerConvexification
public import PaperLib.Optimization.InputConvexNetwork.NonnegPenalty
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Data.EReal.Operations
public import Mathlib.Order.Filter.Extr
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Deep Nonparametric Convexified Filtering Models and Objectives (Sections 1–3)

Formalization under standard Lean axioms of Sections 1–3 of Jianqiao Wangni's
*Deep Nonparametric Convexified Filtering for Computational Photography, Image Synthesis and
Adversarial Defense* (`arXiv:2309.06724v1`):

1. **DIP Manifold Regularization & Blind Deconvolution (Section 1)**:
   - `dipManifoldIndicator`, nonnegativity, and exact constrained-minimization equivalence
     `dip_regularized_min_iff`.
   - `blindDeconvLoss`, separate biconvexity (`convexOn_blindDeconvLoss_left`,
     `convexOn_blindDeconvLoss_right`), joint nonconvexity (`not_convexOn_blindDeconvLoss_prod`),
     and a concrete `Fin 2` discrete circular convolution witness
     (`discreteConv2`, `exists_blindDeconv_fin2_witness`).
2. **DNCF Decomposition, Strong Convexity, Non-Collapse, `OPT` Selector & Penalties (Section 2)**:
   - `cascadeDeconvLoss`, `cascadeOpLoss`, and `dncfLoss`.
   - Global `(2 * β)`-strong convexity for affine physical forward operators
     (`strongConvexOn_dncfLoss_of_affine`), identity specialization (`dncfLoss_id_strongConvexOn`),
     unique closed-form minimizer (`dncfLoss_id_unique_minimizer`), and non-collapse away from
     `I_s` with nonvanishing gradient (`dncfLoss_id_noncollapse`).
   - Connected candidate selector `optSelectBy`, `optSelectLoss`, `optSelect`, and
     `dncfOptOutput` (`optSelectLoss_eq_of_isMinOn`, `optSelectLoss_eq_yStar_of_unique`,
     `dncfOptOutput_id_minimizer_eq`,
     `dncfOptOutput_aggressiveness_advantage`, `exists_dncfOptOutput_fin2_witness`).
   - Full and partial negative-weight penalties (`Optimization.nonnegPenaltyL1`,
     `Optimization.nonnegPenaltyL2`, `Optimization.partialNonnegPenaltyL1`,
     `Optimization.partialNonnegPenaltyL2`), channel-prefix slice `channelPrefixIndices`, convexity,
     orthant characterizations, barrier divergence as `γ → Filter.atTop`, partial layer
     convexification `dncf_partial_layer_convexification`, upstream
     `TauCeti.Neuromanifold.MLPSpec` partial convexification
     `dncf_mlpSpec_partial_layer_convexification`, channel-prefix ReLU convexity
     `convexOn_channelPrefix_relu`, and skip-free `Optimization.Ficnn` correspondence
     (`dncf_ficnn_toSeqNet_eval`, `dncf_ficnn_isNonnegFrom_one`).
3. **Computational Photography Objectives (Section 3)**:
   - `denoiseLoss`, `inpaintLoss`, `srLoss`, and `flashLoss`.
   - Binary mask predicate `IsBinaryMask` (`isBinaryMask_fin2`), mask idempotence on `inpaintLoss`
     (`inpaintLoss_mask_idempotent`), invariance to unobserved pixels (`M i = 0`,
     `inpaintLoss_eq_of_eq_on_mask`), convexity and strong convexity for affine forward models
     (`inpaintLoss_convexOn_of_affine`, `inpaintLoss_strongConvexOn_of_affine`), and
     `(2 * β)`-strong convexity for denoising, super-resolution, and flash/no-flash reconstruction
     (`denoiseLoss_strongConvexOn_of_affine`, `srLoss_strongConvexOn_of_affine`,
     `flashLoss_strongConvexOn_of_affine`).

## Source correspondence

- Section 1 (`arXiv:2309.06724v1`): `dipManifoldIndicator`, `dip_regularized_min_iff`,
  `blindDeconvLoss`, `convexOn_blindDeconvLoss_left`, `convexOn_blindDeconvLoss_right`,
  `not_convexOn_blindDeconvLoss_prod`, `discreteConv2`, `exists_blindDeconv_fin2_witness`.
- Section 2 (`arXiv:2309.06724v1`): `cascadeDeconvLoss`, `cascadeOpLoss`, `dncfLoss`,
  `strongConvexOn_dncfLoss_of_affine`, `dncfLoss_id_strongConvexOn`,
  `dncfLoss_id_unique_minimizer`, `dncfLoss_id_noncollapse`, `optSelectBy`, `optSelectLoss`,
  `optSelect`, `dncfOptOutput`, `dncfOptOutput_id_minimizer_eq`,
  `dncfOptOutput_aggressiveness_advantage`, `channelPrefixIndices`,
  `dncf_partial_layer_convexification`, `dncf_mlpSpec_partial_layer_convexification`,
  `convexOn_channelPrefix_relu`, `dncf_ficnn_toSeqNet_eval`,
  `dncf_ficnn_isNonnegFrom_one`.
- Section 3 (`arXiv:2309.06724v1`): `denoiseLoss`, `IsBinaryMask`, `inpaintLoss`, `srLoss`,
  `flashLoss`, `inpaintLoss_mask_idempotent`, `inpaintLoss_eq_of_eq_on_mask`,
  `inpaintLoss_convexOn_of_affine`, `inpaintLoss_strongConvexOn_of_affine`,
  `denoiseLoss_strongConvexOn_of_affine`, `srLoss_strongConvexOn_of_affine`,
  `flashLoss_strongConvexOn_of_affine`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2309_06724

/-! ### Convexity and Hilbert-Space Helpers -/

section Helpers

/-- Squaring preserves convexity for everywhere-nonnegative convex functions on a convex set. -/
lemma convexOn_sq_of_nonneg {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    {s : Set E} {g : E → ℝ} (hg : ConvexOn ℝ s g) (h0 : ∀ x ∈ s, 0 ≤ g x) :
    ConvexOn ℝ s (fun x ↦ (g x) ^ 2) := by
  refine ⟨hg.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hconv := hg.2 hx hy ha hb hab
  have hgx : 0 ≤ g x := h0 x hx
  have hgy : 0 ≤ g y := h0 y hy
  have hcomb0 : 0 ≤ g (a • x + b • y) := h0 _ (hg.1 hx hy ha hb hab)
  simp only [smul_eq_mul] at hconv ⊢
  nlinarith [sq_nonneg (g x - g y), mul_nonneg ha hb]

/-- Norm of an affine map `x ↦ ‖T x + c‖` is globally convex. -/
lemma convexOn_affine_norm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (c : F) :
    ConvexOn ℝ Set.univ (fun x ↦ ‖T x + c‖) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hlin : T (a • x + b • y) + c = a • (T x + c) + b • (T y + c) := by
    calc T (a • x + b • y) + c
        = a • T x + b • T y + (a + b) • c := by
            rw [map_add, map_smul, map_smul, hab, one_smul]
      _ = a • (T x + c) + b • (T y + c) := by rw [add_smul, smul_add, smul_add]; abel
  change ‖T (a • x + b • y) + c‖ ≤ a * ‖T x + c‖ + b * ‖T y + c‖
  rw [hlin]
  calc ‖a • (T x + c) + b • (T y + c)‖
      ≤ ‖a • (T x + c)‖ + ‖b • (T y + c)‖ := norm_add_le _ _
    _ = a * ‖T x + c‖ + b * ‖T y + c‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- Squared norm of an affine map `x ↦ ‖T x + c‖ ^ 2` is globally convex. -/
lemma convexOn_affine_norm_sq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (c : F) :
    ConvexOn ℝ Set.univ (fun x ↦ ‖T x + c‖ ^ 2) :=
  convexOn_sq_of_nonneg (convexOn_affine_norm T c) (fun _ _ ↦ norm_nonneg _)

/-- Squared Hilbert distance `y ↦ ‖y - c‖ ^ 2` is globally `2`-strongly convex. -/
lemma strongConvexOn_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : E) :
    StrongConvexOn Set.univ 2 (fun y : E ↦ ‖y - c‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun y : E ↦ ‖y - c‖ ^ 2 - (2 : ℝ) / 2 * ‖y‖ ^ 2) =
      fun y : E ↦ ‖c‖ ^ 2 - 2 * ⟪y, c⟫_ℝ := by ext y; rw [norm_sub_sq_real]; ring
  rw [heq]
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul, inner_add_left, real_inner_smul_left]
  have h1 : a * ‖c‖ ^ 2 + b * ‖c‖ ^ 2 = ‖c‖ ^ 2 := by rw [← add_mul, hab, one_mul]
  linarith

/-- Nonnegative scalar multiple of an `m`-strongly convex function is `(c * m)`-strongly convex.
-/
lemma strongConvexOn_const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {m c : ℝ} {f : E → ℝ} (hf : StrongConvexOn s m f) (hc : 0 ≤ c) :
    StrongConvexOn s (c * m) (fun x ↦ c * f x) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := hf.2 hx hy ha hb hab; simp only [smul_eq_mul] at h ⊢; nlinarith

/-- Sum of an `m`-strongly convex function and a convex function is `m`-strongly convex. -/
lemma strongConvexOn_add_convexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {m : ℝ} {f g : E → ℝ} (hf : StrongConvexOn s m f) (hg : ConvexOn ℝ s g) :
    StrongConvexOn s m (fun x ↦ f x + g x) := by
  have h := hf.add hg.uniformConvexOn_zero
  refine ⟨h.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simpa using h.2 hx hy ha hb hab

/-- Sum of a convex function and an `m`-strongly convex function is `m`-strongly convex. -/
lemma convexOn_add_strongConvexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {m : ℝ} {f g : E → ℝ} (hf : ConvexOn ℝ s f) (hg : StrongConvexOn s m g) :
    StrongConvexOn s m (fun x ↦ f x + g x) := by
  have h := hf.uniformConvexOn_zero.add hg
  refine ⟨h.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simpa using h.2 hx hy ha hb hab

private lemma hasGradientAt_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c x : E) :
    HasGradientAt (fun y : E ↦ ‖y - c‖ ^ 2) ((2 : ℝ) • (x - c)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasFDerivAt_id x).sub_const c).norm_sq.congr_fderiv ?_
  ext v; simp [two_smul]

private lemma dncf_yStar_sub_left {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Is GIs : E) {β : ℝ} (h1β : 1 + β ≠ 0) :
    ((1 / (1 + β)) • Is + (β / (1 + β)) • GIs) - Is = (β / (1 + β)) • (GIs - Is) := by
  calc ((1 / (1 + β)) • Is + (β / (1 + β)) • GIs) - Is
      = (1 / (1 + β) - 1) • Is + (β / (1 + β)) • GIs := by rw [sub_smul, one_smul]; abel
    _ = (-(β / (1 + β))) • Is + (β / (1 + β)) • GIs := by congr 2; field_simp [h1β]; ring
    _ = (β / (1 + β)) • (GIs - Is) := by rw [neg_smul, smul_sub]; abel

private lemma dncf_yStar_sub_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Is GIs : E) {β : ℝ} (h1β : 1 + β ≠ 0) :
    ((1 / (1 + β)) • Is + (β / (1 + β)) • GIs) - GIs = (1 / (1 + β)) • (Is - GIs) := by
  calc ((1 / (1 + β)) • Is + (β / (1 + β)) • GIs) - GIs
      = (1 / (1 + β)) • Is + (β / (1 + β) - 1) • GIs := by rw [sub_smul, one_smul]; abel
    _ = (1 / (1 + β)) • Is + (-(1 / (1 + β))) • GIs := by congr 2; field_simp [h1β]; ring
    _ = (1 / (1 + β)) • (Is - GIs) := by rw [neg_smul, smul_sub]; abel

private lemma dncf_quad_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Is GIs : E) {β : ℝ} (hβ : 0 < β) (y : E) :
    let yStar : E := (1 / (1 + β)) • Is + (β / (1 + β)) • GIs
    ‖y - Is‖ ^ 2 + β * ‖y - GIs‖ ^ 2 =
      (‖yStar - Is‖ ^ 2 + β * ‖yStar - GIs‖ ^ 2) + (1 + β) * ‖y - yStar‖ ^ 2 := by
  intro yStar
  have h1β : (1 + β) ≠ 0 := by linarith
  have hIs : yStar - Is = (β / (1 + β)) • (GIs - Is) := dncf_yStar_sub_left Is GIs h1β
  have hGIs : yStar - GIs = (1 / (1 + β)) • (Is - GIs) := dncf_yStar_sub_right Is GIs h1β
  have horth : (yStar - Is) + β • (yStar - GIs) = 0 := by
    rw [hIs, hGIs, smul_smul, ← neg_sub GIs Is, smul_neg,
      show β * (1 / (1 + β)) = β / (1 + β) by ring, add_neg_cancel]
  have hy1 : y - Is = (y - yStar) + (yStar - Is) := by abel
  have hy2 : y - GIs = (y - yStar) + (yStar - GIs) := by abel
  rw [hy1, hy2, norm_add_sq_real, norm_add_sq_real]
  have hcross : ⟪y - yStar, yStar - Is⟫_ℝ + β * ⟪y - yStar, yStar - GIs⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← inner_add_right, horth, inner_zero_right]
  linarith

private lemma dncf_quad_min {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Is GIs : E) {β : ℝ} (hβ : 0 < β) :
    let f : E → ℝ := fun y ↦ ‖y - Is‖ ^ 2 + β * ‖y - GIs‖ ^ 2
    let yStar : E := (1 / (1 + β)) • Is + (β / (1 + β)) • GIs
    IsMinOn f Set.univ yStar ∧ ∀ y, IsMinOn f Set.univ y → y = yStar := by
  intro f yStar
  refine ⟨fun y _ ↦ ?_, fun y hy ↦ ?_⟩
  · have hid := dncf_quad_identity Is GIs hβ y
    have hnonneg : 0 ≤ (1 + β) * ‖y - yStar‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    change f yStar ≤ f y; dsimp only [f, yStar] at hid ⊢; linarith
  · have hle : f y ≤ f yStar := hy (Set.mem_univ yStar)
    have hid := dncf_quad_identity Is GIs hβ y
    dsimp only [f, yStar] at hle hid
    have h1β : 0 < 1 + β := by linarith
    have hnonpos : (1 + β) * ‖y - yStar‖ ^ 2 ≤ 0 := by linarith
    have hsq0 : ‖y - yStar‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hnonpos h1β) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

end Helpers

/-! ### 1. DIP Manifold Regularization & Blind Deconvolution -/

section Section1

/-- Extended-real indicator function of the DIP generator range `Set.range f`: `0` on
`Set.range f` and `⊤` outside. -/
noncomputable def dipManifoldIndicator {Z Y : Type*} (f : Z → Y) (I : Y) : EReal :=
  @ite EReal (I ∈ Set.range f) (Classical.propDecidable _) 0 ⊤

/-- Definitional unfolding of `dipManifoldIndicator`. -/
theorem dipManifoldIndicator_def {Z Y : Type*} (f : Z → Y) (I : Y) :
    dipManifoldIndicator f I =
      @ite EReal (I ∈ Set.range f) (Classical.propDecidable _) 0 ⊤ := rfl

/-- On `Set.range f`, `dipManifoldIndicator f I` evaluates to `0`. -/
@[simp, grind =]
theorem dipManifoldIndicator_of_mem {Z Y : Type*} {f : Z → Y} {I : Y} (hI : I ∈ Set.range f) :
    dipManifoldIndicator f I = 0 := by
  rw [dipManifoldIndicator_def]; exact ite_eq_left hI

/-- Outside `Set.range f`, `dipManifoldIndicator f I` evaluates to `⊤`. -/
@[simp, grind =]
theorem dipManifoldIndicator_of_notMem {Z Y : Type*} {f : Z → Y} {I : Y} (hI : I ∉ Set.range f) :
    dipManifoldIndicator f I = ⊤ := by
  rw [dipManifoldIndicator_def]; exact ite_eq_right hI

/-- `dipManifoldIndicator f I = 0` iff `I ∈ Set.range f`. -/
@[simp]
theorem dipManifoldIndicator_eq_zero_iff {Z Y : Type*} (f : Z → Y) (I : Y) :
    dipManifoldIndicator f I = 0 ↔ I ∈ Set.range f := by
  by_cases hI : I ∈ Set.range f <;> simp [hI]

/-- `dipManifoldIndicator f I = ⊤` iff `I ∉ Set.range f`. -/
@[simp]
theorem dipManifoldIndicator_eq_top_iff {Z Y : Type*} (f : Z → Y) (I : Y) :
    dipManifoldIndicator f I = ⊤ ↔ I ∉ Set.range f := by
  by_cases hI : I ∈ Set.range f <;> simp [hI]

/-- `dipManifoldIndicator` is everywhere nonnegative on `EReal`. -/
theorem dipManifoldIndicator_nonneg {Z Y : Type*} (f : Z → Y) (I : Y) :
    0 ≤ dipManifoldIndicator f I := by
  by_cases hI : I ∈ Set.range f <;> simp [hI]

/-- Equivalence between unconstrained minimization of `I ↦ (E I : EReal) + dipManifoldIndicator f I`
and constrained minimization of `E` over `Set.range f` (for nonempty latent space `Z`). -/
theorem dip_regularized_min_iff {Z Y : Type*} [Nonempty Z] (f : Z → Y) (E : Y → ℝ) (IStar : Y) :
    IsMinOn (fun I ↦ (E I : EReal) + dipManifoldIndicator f I) Set.univ IStar ↔
      IStar ∈ Set.range f ∧ IsMinOn E (Set.range f) IStar := by
  refine ⟨fun hmin ↦ ?_, fun ⟨hmem, hmin⟩ I _ ↦ ?_⟩
  · obtain ⟨z₀⟩ := ‹Nonempty Z›
    have hle := hmin (Set.mem_univ (f z₀))
    change (E IStar : EReal) + dipManifoldIndicator f IStar ≤
      (E (f z₀) : EReal) + dipManifoldIndicator f (f z₀) at hle
    have hfz₀ : f z₀ ∈ Set.range f := ⟨z₀, rfl⟩
    rw [dipManifoldIndicator_of_mem hfz₀, add_zero] at hle
    have hmem : IStar ∈ Set.range f := by
      by_contra hnot
      rw [dipManifoldIndicator_of_notMem hnot, EReal.coe_add_top] at hle
      exact absurd hle (not_le_of_gt (EReal.coe_lt_top (E (f z₀))))
    refine ⟨hmem, fun I hI ↦ ?_⟩
    have hleI := hmin (Set.mem_univ I)
    change (E IStar : EReal) + dipManifoldIndicator f IStar ≤
      (E I : EReal) + dipManifoldIndicator f I at hleI
    rw [dipManifoldIndicator_of_mem hmem, dipManifoldIndicator_of_mem hI,
      add_zero, add_zero, EReal.coe_le_coe_iff] at hleI
    exact hleI
  · change (E IStar : EReal) + dipManifoldIndicator f IStar ≤
      (E I : EReal) + dipManifoldIndicator f I
    rw [dipManifoldIndicator_of_mem hmem, add_zero]
    by_cases hI : I ∈ Set.range f
    · rw [dipManifoldIndicator_of_mem hI, add_zero, EReal.coe_le_coe_iff]; exact hmin hI
    · rw [dipManifoldIndicator_of_notMem hI, EReal.coe_add_top]; exact le_top

/-- Blind deconvolution squared fidelity objective `‖B It K - Is‖ ^ 2`. -/
def blindDeconvLoss {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] F) (Is : F) (It : E₁) (K : E₂) : ℝ := ‖B It K - Is‖ ^ 2

/-- Definitional unfolding of `blindDeconvLoss`. -/
theorem blindDeconvLoss_def {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] F) (Is : F) (It : E₁) (K : E₂) :
    blindDeconvLoss B Is It K = ‖B It K - Is‖ ^ 2 := rfl

/-- `blindDeconvLoss` is everywhere nonnegative. -/
theorem blindDeconvLoss_nonneg {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] F) (Is : F) (It : E₁) (K : E₂) :
    0 ≤ blindDeconvLoss B Is It K := sq_nonneg _

/-- For every fixed blur kernel `K`, `It ↦ blindDeconvLoss B Is It K` is globally convex. -/
theorem convexOn_blindDeconvLoss_left {E₁ E₂ F : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B : E₁ →L[ℝ] E₂ →L[ℝ] F) (Is : F) (K : E₂) :
    ConvexOn ℝ Set.univ (fun It ↦ blindDeconvLoss B Is It K) := by
  have heq : (fun It ↦ blindDeconvLoss B Is It K) = fun It ↦ ‖(B.flip K) It + (-Is)‖ ^ 2 := by
    ext It; simp [blindDeconvLoss_def, sub_eq_add_neg]
  rw [heq]; exact convexOn_affine_norm_sq (B.flip K) (-Is)

/-- For every fixed target image `It`, `K ↦ blindDeconvLoss B Is It K` is globally convex. -/
theorem convexOn_blindDeconvLoss_right {E₁ E₂ F : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B : E₁ →L[ℝ] E₂ →L[ℝ] F) (Is : F) (It : E₁) :
    ConvexOn ℝ Set.univ (fun K ↦ blindDeconvLoss B Is It K) := by
  have heq : (fun K ↦ blindDeconvLoss B Is It K) = fun K ↦ ‖(B It) K + (-Is)‖ ^ 2 := by
    ext K; simp [blindDeconvLoss_def, sub_eq_add_neg]
  rw [heq]; exact convexOn_affine_norm_sq (B It) (-Is)

/-- Joint nonconvexity of blind deconvolution: whenever `B I₀ K₀ ≠ 0`,
`(It, K) ↦ blindDeconvLoss B (B I₀ K₀) It K` fails global convexity on `E₁ × E₂`. -/
theorem not_convexOn_blindDeconvLoss_prod {E₁ E₂ F : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] F) {I₀ : E₁} {K₀ : E₂} (hB : B I₀ K₀ ≠ 0) :
    ¬ ConvexOn ℝ Set.univ (fun p : E₁ × E₂ ↦ blindDeconvLoss B (B I₀ K₀) p.1 p.2) := by
  intro hconv
  let p₁ : E₁ × E₂ := (I₀, K₀)
  let p₂ : E₁ × E₂ := (-I₀, -K₀)
  have hineq := hconv.2 (Set.mem_univ p₁) (Set.mem_univ p₂)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hp1 : blindDeconvLoss B (B I₀ K₀) p₁.1 p₁.2 = 0 := by simp [blindDeconvLoss_def, p₁]
  have hp2 : blindDeconvLoss B (B I₀ K₀) p₂.1 p₂.2 = 0 := by simp [blindDeconvLoss_def, p₂]
  have hmid : ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) = (0 : E₁ × E₂) := by ext <;> simp [p₁, p₂]
  have hmid_val : blindDeconvLoss B (B I₀ K₀) ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).1
      ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).2 = ‖B I₀ K₀‖ ^ 2 := by
    rw [hmid]; simp [blindDeconvLoss_def]
  simp only [smul_eq_mul, hp1, hp2, mul_zero, add_zero] at hineq
  rw [hmid_val] at hineq
  linarith [sq_pos_of_pos (norm_pos_iff.mpr hB)]

/-- Discrete 2-point circular convolution bilinear operator on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def discreteConv2 :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun x ↦
         LinearMap.toContinuousLinearMap
           ({ toFun := fun k ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ ∑ j : Fin 2, x j * k (i - j))
              map_add' := fun k₁ k₂ ↦ by ext i; simp [mul_add, Finset.sum_add_distrib]
              map_smul' := fun c k ↦ by
                ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ by ring } :
             EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
       map_add' := fun x₁ x₂ ↦ by ext k i; simp [add_mul, Finset.sum_add_distrib]
       map_smul' := fun c x ↦ by
         ext k i
         simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
           FunLike.coe_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
           Finset.mul_sum]
         exact Finset.sum_congr rfl fun j _ ↦ by ring } :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))

/-- Coordinate evaluation of `discreteConv2`. -/
@[simp, grind =]
theorem discreteConv2_apply (x k : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    discreteConv2 x k i = ∑ j : Fin 2, x j * k (i - j) := rfl

/-- Concrete `Fin 2` blind deconvolution witness showing separate biconvexity in image and kernel
alongside strict joint nonconvexity on `EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_blindDeconv_fin2_witness :
    ∃ I₀ K₀ : EuclideanSpace ℝ (Fin 2), discreteConv2 I₀ K₀ ≠ 0 ∧
      (∀ Is K, ConvexOn ℝ Set.univ (fun It ↦ blindDeconvLoss discreteConv2 Is It K)) ∧
      (∀ Is It, ConvexOn ℝ Set.univ (fun K ↦ blindDeconvLoss discreteConv2 Is It K)) ∧
      ¬ ConvexOn ℝ Set.univ (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        blindDeconvLoss discreteConv2 (discreteConv2 I₀ K₀) p.1 p.2) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hne : discreteConv2 e₀ e₀ ≠ 0 := by
    intro h0
    have hcoord : discreteConv2 e₀ e₀ 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [e₀, Fin.sum_univ_two] at hcoord
  exact ⟨e₀, e₀, hne, fun Is K ↦ convexOn_blindDeconvLoss_left discreteConv2 Is K,
    fun Is It ↦ convexOn_blindDeconvLoss_right discreteConv2 Is It,
    not_convexOn_blindDeconvLoss_prod discreteConv2 hne⟩

end Section1

/-! ### 2. DNCF Decomposition, Strong Convexity, Non-Collapse, `OPT` & Penalties -/

section Section2

/-- Cascaded deconvolution objective `‖conv y K - Is‖ + β * ‖y - gOut‖`. -/
def cascadeDeconvLoss {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup F]
    (conv : E₁ → E₂ → F) (K : E₂) (Is : F) (gOut : E₁) (β : ℝ) (y : E₁) : ℝ :=
  ‖conv y K - Is‖ + β * ‖y - gOut‖

/-- Definitional unfolding of `cascadeDeconvLoss`. -/
theorem cascadeDeconvLoss_def {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup F]
    (conv : E₁ → E₂ → F) (K : E₂) (Is : F) (gOut : E₁) (β : ℝ) (y : E₁) :
    cascadeDeconvLoss conv K Is gOut β y = ‖conv y K - Is‖ + β * ‖y - gOut‖ := rfl

/-- When `conv` is continuous bilinear and `0 ≤ β`, `y ↦ cascadeDeconvLoss conv K Is gOut β y` is
globally convex on `E₁`. -/
theorem convexOn_cascadeDeconvLoss {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] F) (K : E₂) (Is : F) (gOut : E₁) {β : ℝ} (hβ : 0 ≤ β) :
    ConvexOn ℝ Set.univ (fun y ↦ cascadeDeconvLoss (fun u v ↦ B u v) K Is gOut β y) := by
  have h1 := convexOn_affine_norm (B.flip K) (-Is)
  have h2 : ConvexOn ℝ Set.univ (fun y : E₁ ↦ β * ‖ContinuousLinearMap.id ℝ E₁ y + (-gOut)‖) := by
    simpa [smul_eq_mul] using (convexOn_affine_norm (ContinuousLinearMap.id ℝ E₁) (-gOut)).smul hβ
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simpa [cascadeDeconvLoss_def, sub_eq_add_neg] using (h1.add h2).2 hx hy ha hb hab

/-- Cascaded interference operator objective `‖fθ y - Is‖ + β * ‖y - gOut‖`. -/
def cascadeOpLoss {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (fθ : E → F) (Is : F) (gOut : E) (β : ℝ) (y : E) : ℝ :=
  ‖fθ y - Is‖ + β * ‖y - gOut‖

/-- Definitional unfolding of `cascadeOpLoss`. -/
theorem cascadeOpLoss_def {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (fθ : E → F) (Is : F) (gOut : E) (β : ℝ) (y : E) :
    cascadeOpLoss fθ Is gOut β y = ‖fθ y - Is‖ + β * ‖y - gOut‖ := rfl

/-- When `fθ` is continuous affine and `0 ≤ β`, `y ↦ cascadeOpLoss fθ Is gOut β y` is globally
convex on `E`. -/
theorem convexOn_cascadeOpLoss_of_affine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) (b : F) (Is : F) (gOut : E)
    {β : ℝ} (hβ : 0 ≤ β) :
    ConvexOn ℝ Set.univ (cascadeOpLoss (fun y ↦ A y + b) Is gOut β) := by
  have h1 := convexOn_affine_norm A (b - Is)
  have h2 : ConvexOn ℝ Set.univ (fun y : E ↦ β * ‖ContinuousLinearMap.id ℝ E y + (-gOut)‖) := by
    simpa [smul_eq_mul] using (convexOn_affine_norm (ContinuousLinearMap.id ℝ E) (-gOut)).smul hβ
  refine ⟨convex_univ, fun x hx y hy a b' ha hb' hab' ↦ ?_⟩
  simpa [cascadeOpLoss_def, sub_eq_add_neg, add_assoc] using (h1.add h2).2 hx hy ha hb' hab'

/-- Primary DNCF objective `‖fθ y - Is‖ ^ 2 + β * ‖y - GIs‖ ^ 2 + R y`. -/
def dncfLoss {E : Type*} [NormedAddCommGroup E] (fθ : E → E) (GIs Is : E) (β : ℝ)
    (R : E → ℝ) (y : E) : ℝ :=
  ‖fθ y - Is‖ ^ 2 + β * ‖y - GIs‖ ^ 2 + R y

/-- Definitional unfolding of `dncfLoss`. -/
theorem dncfLoss_def {E : Type*} [NormedAddCommGroup E] (fθ : E → E) (GIs Is : E) (β : ℝ)
    (R : E → ℝ) (y : E) :
    dncfLoss fθ GIs Is β R y = ‖fθ y - Is‖ ^ 2 + β * ‖y - GIs‖ ^ 2 + R y := rfl

/-- When `fθ` is continuous affine (`y ↦ A y + b`), `0 < β`, and `R` is globally convex on `E`,
`y ↦ dncfLoss fθ GIs Is β R y` is `(2 * β)`-strongly convex on `E`. -/
theorem strongConvexOn_dncfLoss_of_affine {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : E →L[ℝ] E) (b GIs Is : E) {β : ℝ} (hβ : 0 < β)
    {R : E → ℝ} (hR : ConvexOn ℝ Set.univ R) :
    StrongConvexOn Set.univ (2 * β) (dncfLoss (fun y ↦ A y + b) GIs Is β R) := by
  have h1 := convexOn_affine_norm_sq A (b - Is)
  have h2 : StrongConvexOn Set.univ (2 * β) (fun y : E ↦ β * ‖y - GIs‖ ^ 2) := by
    simpa [mul_comm] using strongConvexOn_const_mul (strongConvexOn_norm_sub_sq GIs) hβ.le
  have h123 := strongConvexOn_add_convexOn (convexOn_add_strongConvexOn h1 h2) hR
  have heq : dncfLoss (fun y ↦ A y + b) GIs Is β R =
      fun y : E ↦ (‖A y + (b - Is)‖ ^ 2 + β * ‖y - GIs‖ ^ 2) + R y := by
    ext y; simp [dncfLoss_def, sub_eq_add_neg, add_assoc]
  rw [heq]; exact h123

/-- For `fθ = id` and `R = 0`, `y ↦ dncfLoss id GIs Is β 0 y` is `2 * (1 + β)`-strongly convex
whenever `0 ≤ β`. -/
theorem dncfLoss_id_strongConvexOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (GIs Is : E) {β : ℝ} (hβ : 0 ≤ β) :
    StrongConvexOn Set.univ (2 * (1 + β)) (dncfLoss id GIs Is β 0) := by
  have h12 := (strongConvexOn_norm_sub_sq Is).add
    (strongConvexOn_const_mul (strongConvexOn_norm_sub_sq GIs) hβ)
  have heq : dncfLoss id GIs Is β 0 = fun y : E ↦ ‖y - Is‖ ^ 2 + β * ‖y - GIs‖ ^ 2 := by
    ext y; simp [dncfLoss_def]
  rw [heq]
  refine ⟨h12.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := h12.2 hx hy ha hb hab
  simp only [Pi.add_apply, smul_eq_mul] at h ⊢; linarith

/-- For `fθ = id`, `R = 0`, and `0 < β`, `yStar = (1 / (1 + β)) • Is + (β / (1 + β)) • GIs` is
the unique global minimizer of `dncfLoss id GIs Is β 0` on `E`. -/
theorem dncfLoss_id_unique_minimizer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (GIs Is : E) {β : ℝ} (hβ : 0 < β) :
    let yStar : E := (1 / (1 + β)) • Is + (β / (1 + β)) • GIs
    IsMinOn (dncfLoss id GIs Is β 0) Set.univ yStar ∧
      ∀ y, IsMinOn (dncfLoss id GIs Is β 0) Set.univ y → y = yStar := by
  have heq : dncfLoss id GIs Is β 0 = fun y : E ↦ ‖y - Is‖ ^ 2 + β * ‖y - GIs‖ ^ 2 := by
    ext y; simp [dncfLoss_def]
  rw [heq]; exact dncf_quad_min Is GIs hβ

/-- Identity-collapse prevention: when `fθ = id`, `R = 0`, `0 < β`, and `GIs ≠ Is`, the unique
minimizer `yStar` satisfies `yStar ≠ Is`, `‖yStar - Is‖ = (β / (1 + β)) * ‖GIs - Is‖ > 0`, and
`gradient (dncfLoss id GIs Is β 0) Is = (2 * β) • (Is - GIs) ≠ 0`. -/
theorem dncfLoss_id_noncollapse {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {GIs Is : E} (hne : GIs ≠ Is) {β : ℝ} (hβ : 0 < β) :
    let yStar : E := (1 / (1 + β)) • Is + (β / (1 + β)) • GIs
    yStar ≠ Is ∧
      ‖yStar - Is‖ = (β / (1 + β)) * ‖GIs - Is‖ ∧
      0 < ‖yStar - Is‖ ∧
      gradient (dncfLoss id GIs Is β 0) Is = (2 * β) • (Is - GIs) ∧
      gradient (dncfLoss id GIs Is β 0) Is ≠ 0 := by
  intro yStar
  have h1β_pos : 0 < 1 + β := by linarith
  have hdiff : yStar - Is = (β / (1 + β)) • (GIs - Is) := dncf_yStar_sub_left Is GIs h1β_pos.ne'
  have hratio_pos : 0 < β / (1 + β) := div_pos hβ h1β_pos
  have hnorm_eq : ‖yStar - Is‖ = (β / (1 + β)) * ‖GIs - Is‖ := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg hratio_pos.le]
  have hnorm_pos : 0 < ‖yStar - Is‖ := by
    rw [hnorm_eq]; exact mul_pos hratio_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hyStar_ne : yStar ≠ Is := sub_ne_zero.mp (norm_pos_iff.mp hnorm_pos)
  have hgrad1 : HasGradientAt (fun y : E ↦ ‖y - Is‖ ^ 2) (0 : E) Is := by
    simpa using hasGradientAt_norm_sub_sq Is Is
  have hgrad2 : HasGradientAt (fun y : E ↦ β * ‖y - GIs‖ ^ 2) ((2 * β) • (Is - GIs)) Is := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hasGradientAt_norm_sub_sq GIs Is).hasFDerivAt.const_mul β).congr_fderiv ?_
    ext v
    simp [two_smul]
    ring
  have hgrad_sum : HasGradientAt (dncfLoss id GIs Is β 0) ((2 * β) • (Is - GIs)) Is := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have heq : dncfLoss id GIs Is β 0 =
        (fun y : E ↦ ‖y - Is‖ ^ 2) + fun y : E ↦ β * ‖y - GIs‖ ^ 2 := by
      ext y; simp [dncfLoss_def]
    rw [heq]
    simpa using hgrad1.hasFDerivAt.add hgrad2.hasFDerivAt
  have hgrad_eq : gradient (dncfLoss id GIs Is β 0) Is = (2 * β) • (Is - GIs) :=
    hgrad_sum.gradient
  have hgrad_ne : gradient (dncfLoss id GIs Is β 0) Is ≠ 0 := by
    rw [hgrad_eq]; exact smul_ne_zero (by positivity) (sub_ne_zero.mpr hne.symm)
  exact ⟨hyStar_ne, hnorm_eq, hnorm_pos, hgrad_eq, hgrad_ne⟩

/-! #### Connected `OPT` Selector -/

/-- General three-candidate selector `optSelectBy score c₀ c₁ c₂` picking the candidate minimizing
`score : E → ℝ` (breaking ties toward earlier candidates). -/
noncomputable def optSelectBy {E : Type*} (score : E → ℝ) (c₀ c₁ c₂ : E) : E :=
  let c₀₁ : E := if score c₀ ≤ score c₁ then c₀ else c₁
  if score c₀₁ ≤ score c₂ then c₀₁ else c₂

/-- Definitional unfolding of `optSelectBy`. -/
theorem optSelectBy_def {E : Type*} (score : E → ℝ) (c₀ c₁ c₂ : E) :
    optSelectBy score c₀ c₁ c₂ =
      let c₀₁ : E := if score c₀ ≤ score c₁ then c₀ else c₁
      if score c₀₁ ≤ score c₂ then c₀₁ else c₂ := rfl

/-- `optSelectBy score c₀ c₁ c₂` achieves `score` at most that of every candidate. -/
theorem optSelectBy_le {E : Type*} (score : E → ℝ) (c₀ c₁ c₂ : E) :
    score (optSelectBy score c₀ c₁ c₂) ≤ score c₀ ∧
      score (optSelectBy score c₀ c₁ c₂) ≤ score c₁ ∧
      score (optSelectBy score c₀ c₁ c₂) ≤ score c₂ := by
  dsimp only [optSelectBy]
  split_ifs with h01 h12 h02
  · exact ⟨le_rfl, h01, h12⟩
  · exact ⟨by linarith, by linarith, le_rfl⟩
  · exact ⟨by linarith, le_rfl, h02⟩
  · exact ⟨by linarith, by linarith, le_rfl⟩

/-- `optSelectBy score c₀ c₁ c₂` belongs to `{c₀, c₁, c₂}`. -/
theorem optSelectBy_mem {E : Type*} (score : E → ℝ) (c₀ c₁ c₂ : E) :
    optSelectBy score c₀ c₁ c₂ ∈ ({c₀, c₁, c₂} : Set E) := by
  dsimp only [optSelectBy]; split_ifs <;> simp

/-- Heuristic photometric selector `OPT(c₀, c₁, c₂)` choosing among three candidates the one
closest in norm to `Is`. -/
noncomputable def optSelect {E : Type*} [SeminormedAddCommGroup E] (Is : E) (c₀ c₁ c₂ : E) : E :=
  optSelectBy (fun y ↦ ‖y - Is‖) c₀ c₁ c₂

/-- Definitional unfolding of `optSelect`. -/
theorem optSelect_def {E : Type*} [SeminormedAddCommGroup E] (Is : E) (c₀ c₁ c₂ : E) :
    optSelect Is c₀ c₁ c₂ =
      let c₀₁ : E := if ‖c₀ - Is‖ ≤ ‖c₁ - Is‖ then c₀ else c₁
      if ‖c₀₁ - Is‖ ≤ ‖c₂ - Is‖ then c₀₁ else c₂ := rfl

/-- `optSelect Is c₀ c₁ c₂` achieves residual norm `‖· - Is‖` at most that of each candidate. -/
theorem norm_optSelect_sub_le {E : Type*} [SeminormedAddCommGroup E] (Is : E) (c₀ c₁ c₂ : E) :
    ‖optSelect Is c₀ c₁ c₂ - Is‖ ≤ ‖c₀ - Is‖ ∧
      ‖optSelect Is c₀ c₁ c₂ - Is‖ ≤ ‖c₁ - Is‖ ∧
      ‖optSelect Is c₀ c₁ c₂ - Is‖ ≤ ‖c₂ - Is‖ :=
  optSelectBy_le (fun y ↦ ‖y - Is‖) c₀ c₁ c₂

/-- `optSelect Is c₀ c₁ c₂` belongs to `{c₀, c₁, c₂}`. -/
theorem optSelect_mem {E : Type*} [SeminormedAddCommGroup E] (Is : E) (c₀ c₁ c₂ : E) :
    optSelect Is c₀ c₁ c₂ ∈ ({c₀, c₁, c₂} : Set E) :=
  optSelectBy_mem (fun y ↦ ‖y - Is‖) c₀ c₁ c₂

/-- Objective-value selector `optSelectLoss L fθ yStar` comparing `{yStar, fθ yStar, fθ (fθ yStar)}`
under objective `L`. -/
noncomputable def optSelectLoss {E : Type*} (L : E → ℝ) (fθ : E → E) (yStar : E) : E :=
  optSelectBy L yStar (fθ yStar) (fθ (fθ yStar))

/-- Definitional unfolding of `optSelectLoss`. -/
theorem optSelectLoss_def {E : Type*} (L : E → ℝ) (fθ : E → E) (yStar : E) :
    optSelectLoss L fθ yStar = optSelectBy L yStar (fθ yStar) (fθ (fθ yStar)) := rfl

/-- DNCF cascade output selector `OPT(yStar, fθ yStar, fθ (fθ yStar))` under photometric distance
`‖· - Is‖`. -/
noncomputable def dncfOptOutput {E : Type*} [SeminormedAddCommGroup E]
    (fθ : E → E) (Is yStar : E) : E :=
  optSelect Is yStar (fθ yStar) (fθ (fθ yStar))

/-- Definitional unfolding of `dncfOptOutput`. -/
theorem dncfOptOutput_def {E : Type*} [SeminormedAddCommGroup E] (fθ : E → E) (Is yStar : E) :
    dncfOptOutput fθ Is yStar = optSelect Is yStar (fθ yStar) (fθ (fθ yStar)) := rfl

/-- `dncfOptOutput fθ Is yStar` improves or matches the photometric residual `‖· - Is‖` across
`yStar`, `fθ yStar`, and `fθ (fθ yStar)`. -/
theorem dncfOptOutput_photometric_le {E : Type*} [SeminormedAddCommGroup E]
    (fθ : E → E) (Is yStar : E) :
    ‖dncfOptOutput fθ Is yStar - Is‖ ≤ ‖yStar - Is‖ ∧
      ‖dncfOptOutput fθ Is yStar - Is‖ ≤ ‖fθ yStar - Is‖ ∧
      ‖dncfOptOutput fθ Is yStar - Is‖ ≤ ‖fθ (fθ yStar) - Is‖ :=
  norm_optSelect_sub_le Is yStar (fθ yStar) (fθ (fθ yStar))

/-- Whenever `yStar` is a global minimizer of `L`, `optSelectLoss L fθ yStar = yStar`. -/
theorem optSelectLoss_eq_of_isMinOn {E : Type*} {L : E → ℝ} {yStar : E}
    (hyMin : IsMinOn L Set.univ yStar) (fθ : E → E) :
    optSelectLoss L fθ yStar = yStar := by
  have h1 : L yStar ≤ L (fθ yStar) := hyMin (Set.mem_univ (fθ yStar))
  have h2 : L yStar ≤ L (fθ (fθ yStar)) := hyMin (Set.mem_univ (fθ (fθ yStar)))
  rw [optSelectLoss_def, optSelectBy_def]
  simp [h1, h2]

/-- When `yStar` is the unique global minimizer of `L`, `optSelectLoss L fθ yStar = yStar` and any
distinct cascade step `fθ yStar ≠ yStar` strictly increases the DNCF objective `L`. -/
theorem optSelectLoss_eq_yStar_of_unique {E : Type*} {L : E → ℝ} {yStar : E}
    (huniq : IsMinOn L Set.univ yStar ∧ ∀ y, IsMinOn L Set.univ y → y = yStar) (fθ : E → E) :
    optSelectLoss L fθ yStar = yStar ∧
      (fθ yStar ≠ yStar → L yStar < L (fθ yStar)) := by
  refine ⟨optSelectLoss_eq_of_isMinOn huniq.1 fθ, fun hne ↦ ?_⟩
  have hle : L yStar ≤ L (fθ yStar) := huniq.1 (Set.mem_univ (fθ yStar))
  refine lt_of_le_of_ne hle fun heq ↦ hne (huniq.2 (fθ yStar) fun y hy ↦ ?_)
  rw [← heq]
  exact huniq.1 hy

/-- On the identity branch `fθ = id` (`0 < β`), both `dncfOptOutput id Is yStar` and
`optSelectLoss (dncfLoss id GIs Is β 0) id yStar` equal the unique minimizer `yStar`, which
satisfies `yStar ≠ Is` whenever `GIs ≠ Is`. -/
theorem dncfOptOutput_id_minimizer_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (GIs Is : E) {β : ℝ} (hβ : 0 < β) :
    let yStar : E := (1 / (1 + β)) • Is + (β / (1 + β)) • GIs
    dncfOptOutput id Is yStar = yStar ∧
      optSelectLoss (dncfLoss id GIs Is β 0) id yStar = yStar ∧
      (GIs ≠ Is → dncfOptOutput id Is yStar ≠ Is) := by
  intro yStar
  have hid : dncfOptOutput id Is yStar = yStar := by
    simp [dncfOptOutput_def, optSelect, optSelectBy]
  have hloss : optSelectLoss (dncfLoss id GIs Is β 0) id yStar = yStar :=
    optSelectLoss_eq_of_isMinOn (dncfLoss_id_unique_minimizer GIs Is hβ).1 id
  refine ⟨hid, hloss, fun hne heq ↦ ?_⟩
  rw [hid] at heq
  have h1β_pos : 0 < 1 + β := by linarith
  have hdiff : yStar - Is = (β / (1 + β)) • (GIs - Is) := dncf_yStar_sub_left Is GIs h1β_pos.ne'
  rw [heq, sub_self, eq_comm, smul_eq_zero] at hdiff
  rcases hdiff with hratio | hsub
  · exact (div_pos hβ h1β_pos).ne' hratio
  · exact hne (sub_eq_zero.mp hsub)

/-- Strictly improved photometric fidelity when a learned cascade operator `fθ` contracts residual
distance `‖fθ yStar - Is‖ < ‖yStar - Is‖`. -/
theorem dncfOptOutput_aggressiveness_advantage {E : Type*} [SeminormedAddCommGroup E]
    (fθ : E → E) (Is yStar : E) (himp : ‖fθ yStar - Is‖ < ‖yStar - Is‖) :
    ‖dncfOptOutput fθ Is yStar - Is‖ < ‖yStar - Is‖ :=
  (dncfOptOutput_photometric_le fθ Is yStar).2.1.trans_lt himp

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness demonstrating both non-collapse of
`dncfOptOutput id Is yStar` (`yStar ≠ Is` and `optSelectLoss = yStar`) and strict photometric
improvement `‖dncfOptOutput fθ Is yStar - Is‖ < ‖yStar - Is‖` under cascade refinement. -/
theorem exists_dncfOptOutput_fin2_witness :
    ∃ (GIs Is : EuclideanSpace ℝ (Fin 2))
      (fθ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      let yStar : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • Is + (1 / 2 : ℝ) • GIs
      dncfOptOutput id Is yStar ≠ Is ∧
        optSelectLoss (dncfLoss id GIs Is 1 0) id yStar = yStar ∧
        ‖dncfOptOutput fθ Is yStar - Is‖ < ‖yStar - Is‖ := by
  let GIs : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let Is : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 0]
  let fθ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun y ↦ (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • Is
  have hne : GIs ≠ Is := by
    intro h0
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [GIs, Is] at hc
  have hid := dncfOptOutput_id_minimizer_eq GIs Is (by norm_num : (0 : ℝ) < 1)
  have h12 : (1 : ℝ) / (1 + 1) = 1 / 2 := by norm_num
  simp only [h12] at hid
  let yStar : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • Is + (1 / 2 : ℝ) • GIs
  have hyStar_ne_Is : yStar ≠ Is := by
    intro heq
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [yStar, GIs, Is] at hc
    norm_num at hc
  have hf_sub : fθ yStar - Is = (1 / 2 : ℝ) • (yStar - Is) := by
    dsimp only [fθ]
    module
  have himp : ‖fθ yStar - Is‖ < ‖yStar - Is‖ := by
    rw [hf_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hpos : 0 < ‖yStar - Is‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyStar_ne_Is)
    linarith
  exact ⟨GIs, Is, fθ, hid.2.2 hne, hid.2.1, dncfOptOutput_aggressiveness_advantage fθ Is yStar himp⟩

/-! #### Negative-Weight Regularization, Channel-Prefix Convexification & `SeqNet`/`Ficnn` -/

/-- Matrix index subset selecting the first `nc` output channels `i.val < nc` of an `m × n`
weight matrix. -/
def channelPrefixIndices (m n nc : ℕ) : Finset (Fin m × Fin n) :=
  Finset.univ.filter fun ij ↦ ij.1.val < nc

/-- Definitional unfolding of `channelPrefixIndices`. -/
theorem channelPrefixIndices_def (m n nc : ℕ) :
    channelPrefixIndices m n nc = Finset.univ.filter fun ij : Fin m × Fin n ↦ ij.1.val < nc := rfl

/-- Membership characterization for `channelPrefixIndices`. -/
@[simp, grind =]
theorem mem_channelPrefixIndices_iff (m n nc : ℕ) (ij : Fin m × Fin n) :
    ij ∈ channelPrefixIndices m n nc ↔ ij.1.val < nc := by
  simp [channelPrefixIndices_def]

/-- Global convexity of `Optimization.nonnegPenaltyL1 γ` for `0 ≤ γ`. -/
theorem dncfPenaltyL1_convexOn {ι : Type*} [Fintype ι] {γ : ℝ} (hγ : 0 ≤ γ) :
    ConvexOn ℝ Set.univ (Optimization.nonnegPenaltyL1 (ι := ι) γ) :=
  Optimization.convexOn_nonnegPenaltyL1 hγ

/-- Global convexity of `Optimization.nonnegPenaltyL2 γ` for `0 ≤ γ`. -/
theorem dncfPenaltyL2_convexOn {ι : Type*} [Fintype ι] {γ : ℝ} (hγ : 0 ≤ γ) :
    ConvexOn ℝ Set.univ (Optimization.nonnegPenaltyL2 (ι := ι) γ) :=
  Optimization.convexOn_nonnegPenaltyL2 hγ

/-- Global convexity of `Optimization.partialNonnegPenaltyL1 γ S` for `0 ≤ γ`. -/
theorem dncfPartialPenaltyL1_convexOn {ι : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (S : Finset ι) :
    ConvexOn ℝ Set.univ (Optimization.partialNonnegPenaltyL1 (ι := ι) γ S) :=
  Optimization.convexOn_partialNonnegPenaltyL1 hγ S

/-- Global convexity of `Optimization.partialNonnegPenaltyL2 γ S` for `0 ≤ γ`. -/
theorem dncfPartialPenaltyL2_convexOn {ι : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (S : Finset ι) :
    ConvexOn ℝ Set.univ (Optimization.partialNonnegPenaltyL2 (ι := ι) γ S) :=
  Optimization.convexOn_partialNonnegPenaltyL2 hγ S

/-- Exact nonnegative-orthant characterization for `Optimization.nonnegPenaltyL1 γ` (`0 < γ`). -/
theorem dncfPenaltyL1_eq_zero_iff {ι : Type*} [Fintype ι] {γ : ℝ} (hγ : 0 < γ) (θ : ι → ℝ) :
    Optimization.nonnegPenaltyL1 γ θ = 0 ↔ ∀ i, 0 ≤ θ i :=
  Optimization.nonnegPenaltyL1_eq_zero_iff hγ θ

/-- Exact nonnegative-orthant characterization for `Optimization.nonnegPenaltyL2 γ` (`0 < γ`). -/
theorem dncfPenaltyL2_eq_zero_iff {ι : Type*} [Fintype ι] {γ : ℝ} (hγ : 0 < γ) (θ : ι → ℝ) :
    Optimization.nonnegPenaltyL2 γ θ = 0 ↔ ∀ i, 0 ≤ θ i :=
  Optimization.nonnegPenaltyL2_eq_zero_iff hγ θ

/-- Exact restricted-orthant characterization for `Optimization.partialNonnegPenaltyL1 γ S`
(`0 < γ`). -/
theorem dncfPartialPenaltyL1_eq_zero_iff {ι : Type*} {γ : ℝ} (hγ : 0 < γ)
    (S : Finset ι) (θ : ι → ℝ) :
    Optimization.partialNonnegPenaltyL1 γ S θ = 0 ↔ ∀ i ∈ S, 0 ≤ θ i :=
  Optimization.partialNonnegPenaltyL1_eq_zero_iff hγ S θ

/-- Exact restricted-orthant characterization for `Optimization.partialNonnegPenaltyL2 γ S`
(`0 < γ`). -/
theorem dncfPartialPenaltyL2_eq_zero_iff {ι : Type*} {γ : ℝ} (hγ : 0 < γ)
    (S : Finset ι) (θ : ι → ℝ) :
    Optimization.partialNonnegPenaltyL2 γ S θ = 0 ↔ ∀ i ∈ S, 0 ≤ θ i :=
  Optimization.partialNonnegPenaltyL2_eq_zero_iff hγ S θ

/-- Barrier divergence of `Optimization.nonnegPenaltyL1 γ θ` as `γ → +∞` when any coordinate is
negative. -/
theorem dncfPenaltyL1_tendsto_atTop {ι : Type*} [Fintype ι] {θ : ι → ℝ} (h : ∃ i, θ i < 0) :
    Filter.Tendsto (fun γ : ℝ ↦ Optimization.nonnegPenaltyL1 γ θ) Filter.atTop Filter.atTop :=
  Optimization.tendsto_nonnegPenaltyL1_atTop h

/-- Barrier divergence of `Optimization.nonnegPenaltyL2 γ θ` as `γ → +∞` when any coordinate is
negative. -/
theorem dncfPenaltyL2_tendsto_atTop {ι : Type*} [Fintype ι] {θ : ι → ℝ} (h : ∃ i, θ i < 0) :
    Filter.Tendsto (fun γ : ℝ ↦ Optimization.nonnegPenaltyL2 γ θ) Filter.atTop Filter.atTop :=
  Optimization.tendsto_nonnegPenaltyL2_atTop h

/-- Barrier divergence of `Optimization.partialNonnegPenaltyL1 γ S θ` as `γ → +∞` when any
regularized coordinate in `S` is negative. -/
theorem dncfPartialPenaltyL1_tendsto_atTop {ι : Type*} {S : Finset ι} {θ : ι → ℝ}
    (h : ∃ i ∈ S, θ i < 0) :
    Filter.Tendsto (fun γ : ℝ ↦ Optimization.partialNonnegPenaltyL1 γ S θ)
      Filter.atTop Filter.atTop :=
  Optimization.tendsto_partialNonnegPenaltyL1_atTop h

/-- Barrier divergence of `Optimization.partialNonnegPenaltyL2 γ S θ` as `γ → +∞` when any
regularized coordinate in `S` is negative. -/
theorem dncfPartialPenaltyL2_tendsto_atTop {ι : Type*} {S : Finset ι} {θ : ι → ℝ}
    (h : ∃ i ∈ S, θ i < 0) :
    Filter.Tendsto (fun γ : ℝ ↦ Optimization.partialNonnegPenaltyL2 γ S θ)
      Filter.atTop Filter.atTop :=
  Optimization.tendsto_partialNonnegPenaltyL2_atTop h

/-- Transfer global convexity of `net.tailEval σ l₀ · i` from coordinate functions
`Fin (width l₀) → ℝ` to `EuclideanSpace ℝ (Fin (width l₀))`. -/
lemma convexOn_tailEval_euclid {L : ℕ} {width : Fin (L + 1) → ℕ}
    (net : Optimization.SeqNet width) {σ : (l : Fin L) → ℝ → ℝ} (l₀ : Fin (L + 1))
    (htail : ∀ i : Fin (width (Fin.last L)),
      ConvexOn ℝ Set.univ (fun u : Fin (width l₀) → ℝ ↦ net.tailEval σ l₀ u i))
    (i : Fin (width (Fin.last L))) :
    ConvexOn ℝ Set.univ
      (fun u : EuclideanSpace ℝ (Fin (width l₀)) ↦ net.tailEval σ l₀ u.ofLp i) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simpa using (htail i).2 (Set.mem_univ x.ofLp) (Set.mem_univ y.ofLp) ha hb hab

/-- **DNCF Partial Layer Convexification ($\ell_1$ penalty)**: when `partialNonnegPenaltyL1` on
layers `≥ l₀` vanishes (`0 < γ`) and activations from `l₀` onward are convex and nondecreasing,
the network factors through `net.tailEval σ l₀`, every tail coordinate is globally convex in `u`,
and for nonnegative output weights `w` and `0 < β`, the proximal DNCF tail objective is
`(2 * β)`-strongly convex on `EuclideanSpace ℝ (Fin (width l₀))`. -/
theorem dncf_partial_layer_convexification {L : ℕ} {width : Fin (L + 1) → ℕ}
    (net : Optimization.SeqNet width) {σ : (l : Fin L) → ℝ → ℝ}
    {γ : ℝ} (hγ : 0 < γ) (l₀ : Fin (L + 1))
    (hpen : Optimization.partialNonnegPenaltyL1 γ
      (Optimization.SeqNet.weightIndicesFrom width l₀.val) net.weightVec = 0)
    (hσ : ∀ l : Fin L, l₀.val ≤ l.val → ConvexOn ℝ Set.univ (σ l) ∧ Monotone (σ l))
    (w : Fin (width (Fin.last L)) → ℝ) (hw : ∀ i, 0 ≤ w i)
    (u₀ : EuclideanSpace ℝ (Fin (width l₀))) {β : ℝ} (hβ : 0 < β)
    {R : EuclideanSpace ℝ (Fin (width l₀)) → ℝ} (hR : ConvexOn ℝ Set.univ R) :
    (∀ x, net.eval σ x = net.tailEval σ l₀ (net.evalPrefix σ x l₀)) ∧
      (∀ i, ConvexOn ℝ Set.univ (fun u ↦ net.tailEval σ l₀ u i)) ∧
      StrongConvexOn Set.univ (2 * β)
        (fun u : EuclideanSpace ℝ (Fin (width l₀)) ↦
          (∑ i, w i * net.tailEval σ l₀ u.ofLp i) + β * ‖u - u₀‖ ^ 2 + R u) := by
  have htail : ∀ i, ConvexOn ℝ Set.univ (fun u ↦ net.tailEval σ l₀ u i) :=
    fun i ↦ net.convexOn_tailEval_of_partialNonnegPenalty hγ l₀ hpen hσ i
  refine ⟨fun x ↦ net.eval_eq_tailEval σ x l₀, htail, ?_⟩
  have hsum : ConvexOn ℝ Set.univ
      (fun u : EuclideanSpace ℝ (Fin (width l₀)) ↦ ∑ i, w i * net.tailEval σ l₀ u.ofLp i) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := (convexOn_tailEval_euclid net l₀ htail i).2
      (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hi
    linarith [mul_le_mul_of_nonneg_left hi (hw i)]
  have hquad : StrongConvexOn Set.univ (2 * β)
      (fun u : EuclideanSpace ℝ (Fin (width l₀)) ↦ β * ‖u - u₀‖ ^ 2) := by
    simpa [mul_comm] using strongConvexOn_const_mul (strongConvexOn_norm_sub_sq u₀) hβ.le
  exact strongConvexOn_add_convexOn (convexOn_add_strongConvexOn hsum hquad) hR

/-- **DNCF Partial Layer Convexification ($\ell_2$ penalty)**: when `partialNonnegPenaltyL2` on
layers `≥ l₀` vanishes (`0 < γ`), every tail output coordinate `u ↦ net.tailEval σ l₀ u i` is
globally convex on `Fin (width l₀) → ℝ`. -/
theorem dncf_partial_layer_convexification_L2 {L : ℕ} {width : Fin (L + 1) → ℕ}
    (net : Optimization.SeqNet width) {σ : (l : Fin L) → ℝ → ℝ}
    {γ : ℝ} (hγ : 0 < γ) (l₀ : Fin (L + 1))
    (hpen : Optimization.partialNonnegPenaltyL2 γ
      (Optimization.SeqNet.weightIndicesFrom width l₀.val) net.weightVec = 0)
    (hσ : ∀ l : Fin L, l₀.val ≤ l.val → ConvexOn ℝ Set.univ (σ l) ∧ Monotone (σ l))
    (i : Fin (width (Fin.last L))) :
    ConvexOn ℝ Set.univ (fun u ↦ net.tailEval σ l₀ u i) :=
  net.convexOn_tailEval_of_partialNonnegPenaltyL2 hγ l₀ hpen hσ i

/-- **DNCF Partial Layer Convexification on `TauCeti.Neuromanifold.MLPSpec`**:
connects the partial convexification theorem directly to `A : TauCeti.Neuromanifold.MLPSpec ℝ L`
and `θ : A.Parameters`. -/
theorem dncf_mlpSpec_partial_layer_convexification {L : ℕ}
    (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (θ : A.Parameters)
    {γ : ℝ} (hγ : 0 < γ) (l₀ : Fin (L + 1))
    (hpen : Optimization.partialNonnegPenaltyL1 γ
      (Optimization.SeqNet.weightIndicesFrom A.width l₀.val)
      (Optimization.SeqNet.ofMLPParameters A θ).weightVec = 0)
    (hσ : ∀ j : Fin (L - 1), l₀.val ≤ j.val →
      ConvexOn ℝ Set.univ (A.activation j) ∧ Monotone (A.activation j))
    (w : Fin (A.width (Fin.last L)) → ℝ) (hw : ∀ i, 0 ≤ w i)
    (u₀ : EuclideanSpace ℝ (Fin (A.width l₀))) {β : ℝ} (hβ : 0 < β)
    {R : EuclideanSpace ℝ (Fin (A.width l₀)) → ℝ} (hR : ConvexOn ℝ Set.univ R) :
    (∀ x, A.realize θ x =
      (Optimization.SeqNet.ofMLPParameters A θ).tailEval
        A.layerActivation l₀ (A.evalPrefix θ x l₀)) ∧
      (∀ i, ConvexOn ℝ Set.univ
        (fun u ↦ (Optimization.SeqNet.ofMLPParameters A θ).tailEval A.layerActivation l₀ u i)) ∧
      StrongConvexOn Set.univ (2 * β)
        (fun u : EuclideanSpace ℝ (Fin (A.width l₀)) ↦
          (∑ i, w i *
            (Optimization.SeqNet.ofMLPParameters A θ).tailEval
              A.layerActivation l₀ u.ofLp i) +
            β * ‖u - u₀‖ ^ 2 + R u) := by
  have hpart := dncf_partial_layer_convexification
    (σ := A.layerActivation) (Optimization.SeqNet.ofMLPParameters A θ)
    hγ l₀ hpen (fun l hl ↦ by
      by_cases hlt : l.val + 1 < L
      · rw [A.layerActivation_of_lt l hlt]
        exact hσ ⟨l.val, by omega⟩ hl
      · rw [A.layerActivation_of_val_add_one_eq l (by omega)]
        exact ⟨convexOn_id convex_univ, monotone_id⟩)
    w hw u₀ hβ hR
  refine ⟨fun x ↦ ?_, hpart.2.1, hpart.2.2⟩
  rw [← Optimization.SeqNet.ofMLPParameters_eval, ← Optimization.SeqNet.ofMLPParameters_evalPrefix]
  exact hpart.1 x

/-- **Channel-Prefix Convexification**: if `partialNonnegPenaltyL1` vanishes on the first `nc`
output channels `channelPrefixIndices m n nc` (`0 < γ`), and `f : E → Fin n → ℝ` is
coordinatewise globally convex on `E`, then every regularized output neuron
`u ↦ Real.relu ((W *ᵥ f u + b) i)` with `i.val < nc` is globally convex on `E`. -/
theorem convexOn_channelPrefix_relu {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    {m n nc : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {f : E → Fin n → ℝ} (hf : ∀ j, ConvexOn ℝ Set.univ (fun u ↦ f u j))
    {γ : ℝ} (hγ : 0 < γ)
    (hpen : Optimization.partialNonnegPenaltyL1 γ (channelPrefixIndices m n nc)
      (fun ij : Fin m × Fin n ↦ W ij.1 ij.2) = 0)
    {i : Fin m} (hi : i.val < nc) :
    ConvexOn ℝ Set.univ (fun u : E ↦ Real.relu ((W *ᵥ f u + b) i)) := by
  have hW : ∀ j : Fin n, 0 ≤ W i j := fun j ↦
    (Optimization.partialNonnegPenaltyL1_eq_zero_iff hγ (channelPrefixIndices m n nc) _).mp
      hpen (i, j) ((mem_channelPrefixIndices_iff m n nc (i, j)).mpr hi)
  let Wrow : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ j ↦ W i j
  have hWrow : ∀ r : Fin 1, ∀ j : Fin n, 0 ≤ Wrow r j := fun _ ↦ hW
  have hmul : ConvexOn ℝ Set.univ (fun u : E ↦ (Wrow *ᵥ f u) 0) :=
    Optimization.convexOn_mulVec convex_univ hWrow hf 0
  have haff : ConvexOn ℝ Set.univ (fun u : E ↦ (W *ᵥ f u + b) i) := by
    have heq : (fun u : E ↦ (W *ᵥ f u + b) i) = fun u : E ↦ (Wrow *ᵥ f u) 0 + b i := by
      ext u
      simp [Wrow, Matrix.mulVec, dotProduct]
    rw [heq]
    exact hmul.add (convexOn_const (b i) convex_univ)
  have hfn : (fun u : E ↦ Real.relu ((W *ᵥ f u + b) i)) =
      Real.relu ∘ fun u : E ↦ (W *ᵥ f u + b) i := rfl
  rw [hfn]
  exact Optimization.convexOn_comp_monotone Optimization.convexOn_relu Real.relu_mono haff

/-- Skip-free FICNN forward correspondence with `Optimization.SeqNet` for DNCF networks. -/
theorem dncf_ficnn_toSeqNet_eval {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn nOut width) (hsf : net.IsSkipFree) (σ : ℝ → ℝ)
    (x : Fin nIn → ℝ) :
    net.toSeqNet.eval (Optimization.Ficnn.seqAct σ)
        (x ∘ Fin.cast (Optimization.Ficnn.seqWidth_zero nIn nOut width)) ∘
        Fin.cast (Optimization.Ficnn.seqWidth_last nIn nOut width).symm = net.eval σ x :=
  net.toSeqNet_eval hsf σ x

/-- Inter-layer and output weight nonnegativity of a `Ficnn` induces suffix nonnegativity
`IsNonnegFrom 1` on `net.toSeqNet`. -/
theorem dncf_ficnn_isNonnegFrom_one {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn nOut width) (hW : net.IsNonnegWeights) :
    net.toSeqNet.IsNonnegFrom 1 :=
  net.isNonnegFrom_one_toSeqNet hW

end Section2

/-! ### 3. Computational Photography Objectives -/

section Section3

/-- Blind image denoising objective `‖fθ y - Is‖ ^ 2 + β * ‖y - GIs‖ ^ 2 + R y`. -/
def denoiseLoss {E : Type*} [NormedAddCommGroup E] (fθ : E → E) (GIs Is : E) (β : ℝ)
    (R : E → ℝ) (y : E) : ℝ := ‖fθ y - Is‖ ^ 2 + β * ‖y - GIs‖ ^ 2 + R y

/-- Definitional unfolding of `denoiseLoss`. -/
theorem denoiseLoss_def {E : Type*} [NormedAddCommGroup E] (fθ : E → E) (GIs Is : E) (β : ℝ)
    (R : E → ℝ) (y : E) :
    denoiseLoss fθ GIs Is β R y = ‖fθ y - Is‖ ^ 2 + β * ‖y - GIs‖ ^ 2 + R y := rfl

/-- When `fθ` is continuous affine, `0 < β`, and `R` is globally convex, `denoiseLoss` is
`(2 * β)`-strongly convex in `y`. -/
theorem denoiseLoss_strongConvexOn_of_affine {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : E →L[ℝ] E) (b GIs Is : E) {β : ℝ} (hβ : 0 < β)
    {R : E → ℝ} (hR : ConvexOn ℝ Set.univ R) :
    StrongConvexOn Set.univ (2 * β) (denoiseLoss (fun y ↦ A y + b) GIs Is β R) :=
  strongConvexOn_dncfLoss_of_affine A b GIs Is hβ hR

/-- Binary mask predicate `M i ∈ {0, 1}` for masked image inpainting (`1` observed, `0`
missing). -/
def IsBinaryMask {Ω : Type*} (M : Ω → ℝ) : Prop :=
  ∀ i : Ω, M i = 0 ∨ M i = 1

/-- Definitional unfolding of `IsBinaryMask`. -/
theorem isBinaryMask_def {Ω : Type*} (M : Ω → ℝ) :
    IsBinaryMask M = (∀ i : Ω, M i = 0 ∨ M i = 1) := rfl

/-- Characterization of `IsBinaryMask`. -/
@[simp, grind =]
theorem isBinaryMask_iff {Ω : Type*} (M : Ω → ℝ) :
    IsBinaryMask M ↔ ∀ i : Ω, M i = 0 ∨ M i = 1 := Iff.rfl

/-- Coordinate projection of `IsBinaryMask`. -/
theorem IsBinaryMask.coord {Ω : Type*} {M : Ω → ℝ} (hM : IsBinaryMask M) (i : Ω) :
    M i = 0 ∨ M i = 1 := hM i

/-- Non-trivial binary mask witness on `Fin 2`. -/
theorem isBinaryMask_fin2 :
    let M : Fin 2 → ℝ := ![1, 0]
    IsBinaryMask M ∧ M 0 = 1 ∧ M 1 = 0 := by
  refine ⟨fun i ↦ ?_, rfl, rfl⟩
  fin_cases i
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Masked image inpainting objective `∑ i, (M i * fθ y i - M i * Is i) ^ 2 + R y`. -/
def inpaintLoss {Ω : Type*} [Fintype Ω] (M : Ω → ℝ) (fθ : (Ω → ℝ) → Ω → ℝ) (Is : Ω → ℝ)
    (R : (Ω → ℝ) → ℝ) (y : Ω → ℝ) : ℝ := ∑ i : Ω, (M i * fθ y i - M i * Is i) ^ 2 + R y

/-- Definitional unfolding of `inpaintLoss`. -/
theorem inpaintLoss_def {Ω : Type*} [Fintype Ω] (M : Ω → ℝ) (fθ : (Ω → ℝ) → Ω → ℝ)
    (Is : Ω → ℝ) (R : (Ω → ℝ) → ℝ) (y : Ω → ℝ) :
    inpaintLoss M fθ Is R y = ∑ i : Ω, (M i * fθ y i - M i * Is i) ^ 2 + R y := rfl

/-- Coordinatewise binary mask idempotence: `M i * (M i * x i) = M i * x i` when
`IsBinaryMask M`. -/
theorem inpaintLoss_mask_coord_idempotent {Ω : Type*} (M x : Ω → ℝ) (hM : IsBinaryMask M)
    (i : Ω) : M i * (M i * x i) = M i * x i := by
  rcases hM i with h0 | h1 <;> [simp [h0]; simp [h1]]

/-- Binary mask idempotence on `inpaintLoss`: masking `fθ` by `M` preserves `inpaintLoss M`
whenever `IsBinaryMask M`. -/
theorem inpaintLoss_mask_idempotent {Ω : Type*} [Fintype Ω] (M : Ω → ℝ) (hM : IsBinaryMask M)
    (fθ : (Ω → ℝ) → Ω → ℝ) (Is : Ω → ℝ) (R : (Ω → ℝ) → ℝ) (y : Ω → ℝ) :
    inpaintLoss M (fun z i ↦ M i * fθ z i) Is R y = inpaintLoss M fθ Is R y := by
  rw [inpaintLoss_def, inpaintLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inpaintLoss_mask_coord_idempotent M (fθ y) hM i]

/-- Invariance of `inpaintLoss` to unobserved pixels (`M i = 0`) when `IsBinaryMask M`:
`inpaintLoss` depends only on coordinates with `M i = 1`. -/
theorem inpaintLoss_eq_of_eq_on_mask {Ω : Type*} [Fintype Ω] (M : Ω → ℝ) (hM : IsBinaryMask M)
    (f₁ f₂ : (Ω → ℝ) → Ω → ℝ) (Is₁ Is₂ : Ω → ℝ) (R : (Ω → ℝ) → ℝ) (y : Ω → ℝ)
    (hf : ∀ i, M i = 1 → f₁ y i = f₂ y i) (hIs : ∀ i, M i = 1 → Is₁ i = Is₂ i) :
    inpaintLoss M f₁ Is₁ R y = inpaintLoss M f₂ Is₂ R y := by
  rw [inpaintLoss_def, inpaintLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hM i with h0 | h1
  · simp [h0]
  · rw [hf i h1, hIs i h1]

private noncomputable def maskMulCLM {Ω : Type*} [Fintype Ω] (M : Ω → ℝ) :
    EuclideanSpace ℝ Ω →L[ℝ] EuclideanSpace ℝ Ω :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun v ↦ WithLp.toLp 2 (fun i ↦ M i * v i)
       map_add' := fun u v ↦ by ext i; simp [mul_add]
       map_smul' := fun c v ↦ by ext i; simp [smul_eq_mul]; ring } :
      EuclideanSpace ℝ Ω →ₗ[ℝ] EuclideanSpace ℝ Ω)

private lemma maskMulCLM_apply {Ω : Type*} [Fintype Ω] (M : Ω → ℝ) (v : EuclideanSpace ℝ Ω)
    (i : Ω) : maskMulCLM M v i = M i * v i := rfl

/-- When `fθ` is continuous affine and `R` is globally convex on `EuclideanSpace ℝ Ω`,
`inpaintLoss` is globally convex on `EuclideanSpace ℝ Ω`. -/
theorem inpaintLoss_convexOn_of_affine {Ω : Type*} [Fintype Ω] (M : Ω → ℝ)
    (A : EuclideanSpace ℝ Ω →L[ℝ] EuclideanSpace ℝ Ω) (b : EuclideanSpace ℝ Ω) (Is : Ω → ℝ)
    {R : EuclideanSpace ℝ Ω → ℝ} (hR : ConvexOn ℝ Set.univ R) :
    ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ Ω ↦
      inpaintLoss M (fun z ↦ (A (WithLp.toLp 2 z) + b).ofLp) Is
        (fun z ↦ R (WithLp.toLp 2 z)) y.ofLp) := by
  let IsLp : EuclideanSpace ℝ Ω := WithLp.toLp 2 Is
  have h1 := convexOn_affine_norm_sq ((maskMulCLM M).comp A) (maskMulCLM M (b - IsLp))
  have heq : (fun y : EuclideanSpace ℝ Ω ↦
      inpaintLoss M (fun z ↦ (A (WithLp.toLp 2 z) + b).ofLp) Is
        (fun z ↦ R (WithLp.toLp 2 z)) y.ofLp) =
      fun y : EuclideanSpace ℝ Ω ↦
        ‖((maskMulCLM M).comp A) y + maskMulCLM M (b - IsLp)‖ ^ 2 + R y := by
    ext y
    simp only [inpaintLoss_def, ContinuousLinearMap.comp_apply]
    have hnorm :
        ‖maskMulCLM M (A y) + maskMulCLM M (b - IsLp)‖ ^ 2 =
          ∑ i : Ω, (M i * (A y + b).ofLp i - M i * Is i) ^ 2 := by
      rw [← map_add, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, maskMulCLM_apply]
      simp only [PiLp.add_apply, PiLp.sub_apply, IsLp]
      ring
    rw [hnorm]
  rw [heq]
  exact h1.add hR

/-- When `fθ` is continuous affine and `R` is `m`-strongly convex on `EuclideanSpace ℝ Ω`,
`inpaintLoss` is `m`-strongly convex on `EuclideanSpace ℝ Ω`. -/
theorem inpaintLoss_strongConvexOn_of_affine {Ω : Type*} [Fintype Ω] (M : Ω → ℝ)
    (A : EuclideanSpace ℝ Ω →L[ℝ] EuclideanSpace ℝ Ω) (b : EuclideanSpace ℝ Ω) (Is : Ω → ℝ)
    {m : ℝ} {R : EuclideanSpace ℝ Ω → ℝ} (hR : StrongConvexOn Set.univ m R) :
    StrongConvexOn Set.univ m (fun y : EuclideanSpace ℝ Ω ↦
      inpaintLoss M (fun z ↦ (A (WithLp.toLp 2 z) + b).ofLp) Is
        (fun z ↦ R (WithLp.toLp 2 z)) y.ofLp) := by
  let IsLp : EuclideanSpace ℝ Ω := WithLp.toLp 2 Is
  have h1 := convexOn_affine_norm_sq ((maskMulCLM M).comp A) (maskMulCLM M (b - IsLp))
  have heq : (fun y : EuclideanSpace ℝ Ω ↦
      inpaintLoss M (fun z ↦ (A (WithLp.toLp 2 z) + b).ofLp) Is
        (fun z ↦ R (WithLp.toLp 2 z)) y.ofLp) =
      fun y : EuclideanSpace ℝ Ω ↦
        ‖((maskMulCLM M).comp A) y + maskMulCLM M (b - IsLp)‖ ^ 2 + R y := by
    ext y
    simp only [inpaintLoss_def, ContinuousLinearMap.comp_apply]
    have hnorm :
        ‖maskMulCLM M (A y) + maskMulCLM M (b - IsLp)‖ ^ 2 =
          ∑ i : Ω, (M i * (A y + b).ofLp i - M i * Is i) ^ 2 := by
      rw [← map_add, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, maskMulCLM_apply]
      simp only [PiLp.add_apply, PiLp.sub_apply, IsLp]
      ring
    rw [hnorm]
  rw [heq]
  exact convexOn_add_strongConvexOn h1 hR

/-- Single image super-resolution (SR) objective
`‖D (fθ y) - Is‖ ^ 2 + β * ‖y - GIs‖ ^ 2 + R y`. -/
def srLoss {E_HR E_LR : Type*} [NormedAddCommGroup E_HR] [NormedSpace ℝ E_HR]
    [NormedAddCommGroup E_LR] [NormedSpace ℝ E_LR] (D : E_HR →L[ℝ] E_LR) (fθ : E_HR → E_HR)
    (GIs : E_HR) (Is : E_LR) (β : ℝ) (R : E_HR → ℝ) (y : E_HR) : ℝ :=
  ‖D (fθ y) - Is‖ ^ 2 + β * ‖y - GIs‖ ^ 2 + R y

/-- Definitional unfolding of `srLoss`. -/
theorem srLoss_def {E_HR E_LR : Type*} [NormedAddCommGroup E_HR] [NormedSpace ℝ E_HR]
    [NormedAddCommGroup E_LR] [NormedSpace ℝ E_LR] (D : E_HR →L[ℝ] E_LR) (fθ : E_HR → E_HR)
    (GIs : E_HR) (Is : E_LR) (β : ℝ) (R : E_HR → ℝ) (y : E_HR) :
    srLoss D fθ GIs Is β R y = ‖D (fθ y) - Is‖ ^ 2 + β * ‖y - GIs‖ ^ 2 + R y := rfl

/-- When `fθ` is continuous affine (`y ↦ A y + b`), `0 < β`, and `R` is globally convex on `E_HR`,
`y ↦ srLoss D fθ GIs Is β R y` is `(2 * β)`-strongly convex on `E_HR`. -/
theorem srLoss_strongConvexOn_of_affine {E_HR E_LR : Type*} [NormedAddCommGroup E_HR]
    [InnerProductSpace ℝ E_HR] [NormedAddCommGroup E_LR] [NormedSpace ℝ E_LR]
    (D : E_HR →L[ℝ] E_LR) (A : E_HR →L[ℝ] E_HR) (b GIs : E_HR) (Is : E_LR)
    {β : ℝ} (hβ : 0 < β) {R : E_HR → ℝ} (hR : ConvexOn ℝ Set.univ R) :
    StrongConvexOn Set.univ (2 * β) (srLoss D (fun y ↦ A y + b) GIs Is β R) := by
  have h1 := convexOn_affine_norm_sq (D.comp A) (D b - Is)
  have h2 : StrongConvexOn Set.univ (2 * β) (fun y : E_HR ↦ β * ‖y - GIs‖ ^ 2) := by
    simpa [mul_comm] using strongConvexOn_const_mul (strongConvexOn_norm_sub_sq GIs) hβ.le
  have h123 := strongConvexOn_add_convexOn (convexOn_add_strongConvexOn h1 h2) hR
  have heq : srLoss D (fun y ↦ A y + b) GIs Is β R =
      fun y : E_HR ↦ (‖(D.comp A) y + (D b - Is)‖ ^ 2 + β * ‖y - GIs‖ ^ 2) + R y := by
    ext y; simp [srLoss_def, map_add, sub_eq_add_neg, add_assoc]
  rw [heq]; exact h123

/-- Flash/no-flash reconstruction objective `‖fθ y - Inf‖ ^ 2 + β * ‖y - GIfEps‖ ^ 2 + R y`. -/
def flashLoss {E : Type*} [NormedAddCommGroup E] (fθ : E → E) (GIfEps Inf : E) (β : ℝ)
    (R : E → ℝ) (y : E) : ℝ := ‖fθ y - Inf‖ ^ 2 + β * ‖y - GIfEps‖ ^ 2 + R y

/-- Definitional unfolding of `flashLoss`. -/
theorem flashLoss_def {E : Type*} [NormedAddCommGroup E] (fθ : E → E) (GIfEps Inf : E) (β : ℝ)
    (R : E → ℝ) (y : E) :
    flashLoss fθ GIfEps Inf β R y = ‖fθ y - Inf‖ ^ 2 + β * ‖y - GIfEps‖ ^ 2 + R y := rfl

/-- When `fθ` is continuous affine, `0 < β`, and `R` is globally convex, `flashLoss` is
`(2 * β)`-strongly convex in `y`. -/
theorem flashLoss_strongConvexOn_of_affine {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : E →L[ℝ] E) (b GIfEps Inf : E) {β : ℝ} (hβ : 0 < β)
    {R : E → ℝ} (hR : ConvexOn ℝ Set.univ R) :
    StrongConvexOn Set.univ (2 * β) (flashLoss (fun y ↦ A y + b) GIfEps Inf β R) :=
  strongConvexOn_dncfLoss_of_affine A b GIfEps Inf hβ hR

end Section3

end Papers.arxiv_2309_06724
