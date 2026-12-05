module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Colombo, Gianluca Crippa, Elio
   Marconi, Laura V. Spinolo, "An overview on the local limit of non-local conservation laws,
   and a new proof of a compactness estimate", arXiv:2311.14528,
   https://arxiv.org/abs/2311.14528. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14528.KernelBounds

import PaperLib.Analysis.Convolution.HolderMollifier
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.UniformSpace.Compact

/-!
# Extension of Weak Solutions to `C¹_c` Test Functions for `arXiv:2311.14528`

This module extends the distributional weak formulation `IsWeakNonlocalLwrSolution` of
`\eqref{e:nlc}` from smooth compactly supported test functions (`C^∞_c`) to `C¹_c` test functions
via spatial-temporal product mollification:

* `weakSolution_contDiffOne`: if `u` satisfies `IsWeakNonlocalLwrSolution ε V η u₀ u` with `u₀`
  essentially bounded, then the weak identity holds for every `ContDiff ℝ 1` compactly supported
  test function `φ : ℝ × ℝ → ℝ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_14528

open Filter Function MeasureTheory Set
open scoped ContDiff Convolution Topology

section ContDiffOneTestFunctions

private def prodBump1D (δ : ℝ) (x : ℝ) : ℝ :=
  rescaledMollifier (normalizedRadialBump : ℝ → ℝ) δ x

private lemma prodBump1D_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) : 0 ≤ prodBump1D δ x :=
  rescaledMollifier_nonneg hδ normalizedRadialBump_nonneg x

private lemma prodBump1D_eq_zero_of_le_abs {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : δ ≤ |x|) :
    prodBump1D δ x = 0 :=
  rescaledMollifier_eq_zero_of_le_norm hδ
    (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm) (by simpa [Real.norm_eq_abs] using hx)

private lemma contDiff_prodBump1D (δ : ℝ) : ContDiff ℝ ∞ (prodBump1D δ) :=
  contDiff_rescaledMollifier δ contDiff_normalizedRadialBump

private lemma integrable_prodBump1D {δ : ℝ} (hδ : 0 < δ) :
    Integrable (prodBump1D δ) volume :=
  integrable_rescaledMollifier hδ integrable_normalizedRadialBump

private lemma integral_prodBump1D {δ : ℝ} (hδ : 0 < δ) :
    ∫ x : ℝ, prodBump1D δ x = 1 :=
  (integral_rescaledMollifier hδ).trans integral_normalizedRadialBump

private def prodMollifier2D (δ : ℝ) (q : ℝ × ℝ) : ℝ :=
  prodBump1D δ q.1 * prodBump1D δ q.2

private lemma prodMollifier2D_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (q : ℝ × ℝ) :
    0 ≤ prodMollifier2D δ q :=
  mul_nonneg (prodBump1D_nonneg hδ q.1) (prodBump1D_nonneg hδ q.2)

private lemma prodMollifier2D_eq_zero_of_le_norm {δ : ℝ} (hδ : 0 < δ) {q : ℝ × ℝ}
    (hq : δ ≤ ‖q‖) : prodMollifier2D δ q = 0 := by
  rw [Prod.norm_def, le_max_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hq
  rcases hq with h1 | h2
  · simp [prodMollifier2D, prodBump1D_eq_zero_of_le_abs hδ h1]
  · simp [prodMollifier2D, prodBump1D_eq_zero_of_le_abs hδ h2]

private lemma contDiff_prodMollifier2D (δ : ℝ) : ContDiff ℝ ∞ (prodMollifier2D δ) :=
  ((contDiff_prodBump1D δ).comp contDiff_fst).mul ((contDiff_prodBump1D δ).comp contDiff_snd)

private lemma hasCompactSupport_prodMollifier2D {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (prodMollifier2D δ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) δ) ?_
  intro q hq
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hgt
  exact hq (prodMollifier2D_eq_zero_of_le_norm hδ hgt.le)

private lemma integrable_prodMollifier2D {δ : ℝ} (hδ : 0 < δ) :
    Integrable (prodMollifier2D δ) volume :=
  (contDiff_prodMollifier2D δ).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_prodMollifier2D hδ)

private lemma integral_prodMollifier2D {δ : ℝ} (hδ : 0 < δ) :
    ∫ q : ℝ × ℝ, prodMollifier2D δ q = 1 := by
  rw [Measure.volume_eq_prod]
  have heq : ∫ q : ℝ × ℝ, prodMollifier2D δ q ∂(volume.prod volume) =
      (∫ s : ℝ, prodBump1D δ s) * ∫ y : ℝ, prodBump1D δ y :=
    MeasureTheory.integral_prod_mul (prodBump1D δ) (prodBump1D δ)
  rw [heq, integral_prodBump1D hδ, mul_one]

private lemma volume_prod_isAddLeftInvariant :
    (volume : Measure (ℝ × ℝ)).IsAddLeftInvariant := by
  rw [Measure.volume_eq_prod]
  infer_instance

private lemma volume_prod_isNegInvariant :
    (volume : Measure (ℝ × ℝ)).IsNegInvariant := by
  rw [Measure.volume_eq_prod]
  infer_instance

private def mollify2D (δ : ℝ) (g : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  prodMollifier2D δ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g

private lemma mollify2D_apply (δ : ℝ) (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    mollify2D δ g p = ∫ q : ℝ × ℝ, prodMollifier2D δ q * g (p - q) := by
  rw [mollify2D, convolution_lsmul]
  simp only [smul_eq_mul]

private lemma mollify2D_bound {g : ℝ × ℝ → ℝ} (hg_cont : Continuous g) {Cg : ℝ}
    (hCg : ∀ q : ℝ × ℝ, |g q| ≤ Cg) {δ : ℝ} (hδ : 0 < δ) (p : ℝ × ℝ) :
    |mollify2D δ g p| ≤ Cg := by
  have : (volume : Measure (ℝ × ℝ)).IsAddLeftInvariant := volume_prod_isAddLeftInvariant
  have : (volume : Measure (ℝ × ℝ)).IsNegInvariant := volume_prod_isNegInvariant
  rw [mollify2D_apply, ← Real.norm_eq_abs]
  have hint_prod : Integrable (fun q : ℝ × ℝ ↦ prodMollifier2D δ q * g (p - q)) volume :=
    ((hasCompactSupport_prodMollifier2D hδ).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_prodMollifier2D δ).continuous
      hg_cont.locallyIntegrable p).integrable
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint_dom : Integrable (fun q : ℝ × ℝ ↦ Cg * prodMollifier2D δ q) volume :=
    (integrable_prodMollifier2D hδ).const_mul Cg
  have hle : ∫ q : ℝ × ℝ, ‖prodMollifier2D δ q * g (p - q)‖ ≤
      ∫ q : ℝ × ℝ, Cg * prodMollifier2D δ q := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hint_dom
      (Eventually.of_forall fun q ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (prodMollifier2D_nonneg hδ.le q)]
    exact (mul_le_mul_of_nonneg_left (hCg _) (prodMollifier2D_nonneg hδ.le q)).trans_eq
      (mul_comm _ _)
  exact hle.trans_eq (by rw [integral_const_mul, integral_prodMollifier2D hδ, mul_one])

private lemma tendsto_mollify2D_uniform {g : ℝ × ℝ → ℝ} (hg_cont : Continuous g)
    (hg_supp : HasCompactSupport g) :
    ∀ δ_err : ℝ, 0 < δ_err → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : ℝ × ℝ,
      |mollify2D (1 / ((n : ℝ) + 1)) g p - g p| ≤ δ_err := by
  have : (volume : Measure (ℝ × ℝ)).IsAddLeftInvariant := volume_prod_isAddLeftInvariant
  have : (volume : Measure (ℝ × ℝ)).IsNegInvariant := volume_prod_isNegInvariant
  intro δ_err hδ_err
  have hg_unif : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cont
  obtain ⟨r, hr_pos, hr_unif⟩ := Metric.uniformContinuous_iff.mp hg_unif δ_err hδ_err
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr_pos
  refine ⟨N, fun n hn p ↦ ?_⟩
  let δ : ℝ := 1 / ((n : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < r := by
    have hle : δ ≤ 1 / ((N : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast Nat.add_le_add_right hn 1
    exact hle.trans_lt hN
  have hres_int : Integrable (prodMollifier2D δ) volume := integrable_prodMollifier2D hδ_pos
  have hres_one : ∫ q : ℝ × ℝ, prodMollifier2D δ q = 1 := integral_prodMollifier2D hδ_pos
  have h_prod_int : Integrable (fun q : ℝ × ℝ ↦ prodMollifier2D δ q * g (p - q)) volume :=
    ((hasCompactSupport_prodMollifier2D hδ_pos).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_prodMollifier2D δ).continuous
      hg_cont.locallyIntegrable p).integrable
  have h_sub_eq : mollify2D δ g p - g p =
      ∫ q : ℝ × ℝ, prodMollifier2D δ q * (g (p - q) - g p) := by
    rw [mollify2D_apply]
    have hgp : g p = ∫ q : ℝ × ℝ, prodMollifier2D δ q * g p := by
      rw [integral_mul_const, hres_one, one_mul]
    conv_lhs => rhs; rw [hgp]
    rw [← integral_sub h_prod_int (hres_int.mul_const (g p))]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    ring
  rw [h_sub_eq, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hint_dom : Integrable (fun q : ℝ × ℝ ↦ δ_err * prodMollifier2D δ q) volume :=
    hres_int.const_mul δ_err
  have hle_dom : ∫ q : ℝ × ℝ, ‖prodMollifier2D δ q * (g (p - q) - g p)‖ ≤
      ∫ q : ℝ × ℝ, δ_err * prodMollifier2D δ q := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hint_dom
      (Eventually.of_forall fun q ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (prodMollifier2D_nonneg hδ_pos.le q)]
    by_cases hq : δ ≤ ‖q‖
    · rw [prodMollifier2D_eq_zero_of_le_norm hδ_pos hq, zero_mul, mul_zero]
    · push Not at hq
      have hdist : dist (p - q) p < r := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact hq.trans hδ_lt
      exact (mul_le_mul_of_nonneg_left (hr_unif hdist).le
        (prodMollifier2D_nonneg hδ_pos.le q)).trans_eq (mul_comm _ _)
  exact hle_dom.trans_eq (by rw [integral_const_mul, hres_one, mul_one])

/-- **Extension of weak solutions to `C¹_c` test functions**: any `IsWeakNonlocalLwrSolution`
also satisfies the weak formulation against compactly supported `C¹` test functions `φ`. -/
theorem weakSolution_contDiffOne {ε : ℝ} (hε : 0 < ε)
    {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {u₀ : ℝ → ℝ} (hu₀_meas : AEStronglyMeasurable u₀ volume)
    (hu₀_bd : ∃ M₀ : ℝ, ∀ᵐ x : ℝ ∂volume, |u₀ x| ≤ M₀)
    {u : ℝ → ℝ → ℝ} (hu : IsWeakNonlocalLwrSolution ε V η u₀ u)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) :
    (∫ t in Ioi (0 : ℝ), ∫ x : ℝ, u t x *
        (deriv (fun s ↦ φ (s, x)) t +
          V (nonlocalConv ε η (u t) x) * deriv (fun y ↦ φ (t, y)) x)) +
      ∫ x : ℝ, u₀ x * φ (0, x) = 0 := by
  have : (volume : Measure (ℝ × ℝ)).IsAddLeftInvariant := volume_prod_isAddLeftInvariant
  have : (volume : Measure (ℝ × ℝ)).IsNegInvariant := volume_prod_isNegInvariant
  obtain ⟨M₀, hM₀⟩ := hu₀_bd
  obtain ⟨T, R, hT_pos, hR_pos, hTR_sub⟩ :
      ∃ T R : ℝ, 0 < T ∧ 0 < R ∧ tsupport φ ⊆ Ioo (-T) T ×ˢ Ioo (-R) R := by
    obtain ⟨C, hC⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
    refine ⟨max C 0 + 1, max C 0 + 1, by positivity, by positivity, fun p hp ↦ ?_⟩
    have hcb := hC hp
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff,
      Real.norm_eq_abs, Real.norm_eq_abs] at hcb
    exact ⟨⟨by linarith [(abs_le.mp hcb.1).1, le_max_left C 0],
        by linarith [(abs_le.mp hcb.1).2, le_max_left C 0]⟩,
      ⟨by linarith [(abs_le.mp hcb.2).1, le_max_left C 0],
        by linarith [(abs_le.mp hcb.2).2, le_max_left C 0]⟩⟩
  let T₁ : ℝ := T + 1
  let R₁ : ℝ := R + 1
  have hT₁_pos : 0 < T₁ := by positivity
  obtain ⟨M_T, hM_T⟩ := hu.bounded_on hT₁_pos
  let M : ℝ := max M_T 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  let uMk : ℝ × ℝ → ℝ := hu.aestronglyMeasurable.mk (uncurry u)
  let uClamped : ℝ × ℝ → ℝ := fun p ↦ max (-M) (min M (uMk p))
  have huCl_meas : Measurable uClamped :=
    measurable_const.max
      (measurable_const.min hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable)
  have huCl_bd : ∀ p : ℝ × ℝ, |uClamped p| ≤ M := fun p ↦ by
    dsimp [uClamped]; rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hvol_T₁ : (volume : Measure (ℝ × ℝ)).restrict (Icc (0 : ℝ) T₁ ×ˢ univ) =
      ((volume : Measure ℝ).restrict (Icc (0 : ℝ) T₁)).prod (volume : Measure ℝ) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hu_eq_clamped : uncurry u =ᵐ[volume.restrict (Icc (0 : ℝ) T₁ ×ˢ univ)] uClamped := by
    have hsub : Icc (0 : ℝ) T₁ ×ˢ (univ : Set ℝ) ⊆ Ici (0 : ℝ) ×ˢ univ :=
      prod_mono Icc_subset_Ici_self Subset.rfl
    have hu_eq_mk := ae_restrict_of_ae_restrict_of_subset hsub hu.aestronglyMeasurable.ae_eq_mk
    filter_upwards [hu_eq_mk, hM_T] with p heq hbd
    dsimp [uClamped]
    have heq' : uMk p = uncurry u p := heq.symm
    have hbd_le : uncurry u p ≤ M :=
      (le_abs_self (u p.1 p.2)).trans (hbd.trans (le_max_left M_T 0))
    have hbd_ge : -M ≤ uncurry u p := by
      dsimp [uncurry]; linarith [(abs_le.mp hbd).1, le_max_left M_T 0]
    rw [heq', min_eq_right hbd_le, max_eq_right hbd_ge]
  have hu_slice_ae : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc (0 : ℝ) T₁)),
      u t =ᵐ[volume] fun x ↦ uClamped (t, x) :=
    Measure.ae_ae_of_ae_prod (hvol_T₁ ▸ hu_eq_clamped)
  obtain ⟨hkm_int, hkm_one, hkm_nn⟩ := hη.integrable_kernelMeasRep hε
  let wRep : ℝ × ℝ → ℝ := fun p ↦ ∫ y : ℝ, kernelMeasRep ε η (p.2 - y) * uClamped (p.1, y)
  have hwRep_sm : StronglyMeasurable wRep := by
    have hm_prod : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
        kernelMeasRep ε η (q.1.2 - q.2) * uClamped (q.1.1, q.2)) :=
      ((hη.measurable_kernelMeasRep ε).comp (measurable_fst.snd.sub measurable_snd)).mul
        (huCl_meas.comp (measurable_fst.fst.prodMk measurable_snd))
    exact hm_prod.stronglyMeasurable.integral_prod_right'
  have hwRep_bd : ∀ p : ℝ × ℝ, |wRep p| ≤ M := fun p ↦ by
    have hk_int : Integrable (fun y : ℝ ↦ kernelMeasRep ε η (p.2 - y)) volume := by
      simpa [sub_eq_add_neg] using Integrable.comp_sub_left hkm_int p.2
    have hk_one : ∫ y : ℝ, kernelMeasRep ε η (p.2 - y) = 1 := by
      simpa [sub_eq_add_neg] using
        (integral_sub_left_eq_self (kernelMeasRep ε η) volume p.2).trans hkm_one
    dsimp [wRep]
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle : ∫ y : ℝ, ‖kernelMeasRep ε η (p.2 - y) * uClamped (p.1, y)‖ ≤
        ∫ y : ℝ, M * kernelMeasRep ε η (p.2 - y) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hk_int.const_mul M) (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hkm_nn _)]
      exact (mul_le_mul_of_nonneg_left (huCl_bd _) (hkm_nn _)).trans_eq (mul_comm _ _)
    exact hle.trans_eq (by rw [integral_const_mul, hk_one, mul_one])
  have hwRep_ae : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc (0 : ℝ) T₁)),
      ∀ x : ℝ, nonlocalConv ε η (u t) x = wRep (t, x) := by
    filter_upwards [hu_slice_ae] with t hslice x
    rw [nonlocalConv_apply]
    refine integral_congr_ae ?_
    have hne : ∀ᵐ y : ℝ ∂volume, y ≠ x := ae_iff.mpr (by simp)
    filter_upwards [hne, hslice] with y hy hyeq
    rw [hη.nonlocalKernel_eq_kernelMeasRep_of_ne_zero hε (sub_ne_zero.mpr (Ne.symm hy)), hyeq]
  let φ_t : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ φ p (1, 0)
  let φ_x : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ φ p (0, 1)
  have hφ_t_cont : Continuous φ_t :=
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hφ_x_cont : Continuous φ_x :=
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hφ_deriv_t : ∀ t x : ℝ, deriv (fun s ↦ φ (s, x)) t = φ_t (t, x) := fun t x ↦ by
    have hd : HasDerivAt (fun s ↦ (s, x)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact ((hφ.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t hd).deriv
  have hφ_deriv_x : ∀ t x : ℝ, deriv (fun y ↦ φ (t, y)) x = φ_x (t, x) := fun t x ↦ by
    have hd : HasDerivAt (fun y ↦ (t, y)) (0, 1) x :=
      (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
    exact ((hφ.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt x hd).deriv
  have hφ_t_supp : HasCompactSupport φ_t := by
    refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact ?_
    intro p hp
    by_contra hnot
    have heq : fderiv ℝ φ p = 0 := by
      by_contra hne
      exact hnot (tsupport_fderiv_subset ℝ (subset_tsupport _ hne))
    exact hp (by dsimp [φ_t]; rw [heq]; simp)
  have hφ_x_supp : HasCompactSupport φ_x := by
    refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact ?_
    intro p hp
    by_contra hnot
    have heq : fderiv ℝ φ p = 0 := by
      by_contra hne
      exact hnot (tsupport_fderiv_subset ℝ (subset_tsupport _ hne))
    exact hp (by dsimp [φ_x]; rw [heq]; simp)
  let φₙ (n : ℕ) : ℝ × ℝ → ℝ := mollify2D (1 / ((n : ℝ) + 1)) φ
  have hφₙ_diff : ∀ n : ℕ, ContDiff ℝ ∞ (φₙ n) := fun n ↦
    (hasCompactSupport_prodMollifier2D (by positivity)).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_prodMollifier2D (1 / ((n : ℝ) + 1)))
      hφ.continuous.locallyIntegrable
  have hmol_support : ∀ {g : ℝ × ℝ → ℝ}, (∀ p : ℝ × ℝ, p ∉ Ioo (-T) T ×ˢ Ioo (-R) R → g p = 0) →
      ∀ n : ℕ, ∀ p : ℝ × ℝ, p ∉ Ioc (-T₁) T₁ ×ˢ Ioc (-R₁) R₁ →
        mollify2D (1 / ((n : ℝ) + 1)) g p = 0 := by
    intro g hg n p hp
    rw [mollify2D_apply]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun q ↦ ?_)
    let δ : ℝ := 1 / ((n : ℝ) + 1)
    have hδ_pos : 0 < δ := by positivity
    have hδ_le : δ ≤ 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact div_le_one_of_le₀ this (by positivity)
    by_cases hq : δ ≤ ‖q‖
    · dsimp only; rw [prodMollifier2D_eq_zero_of_le_norm hδ_pos hq, zero_mul]; rfl
    · push Not at hq
      have hq1 : ‖q‖ < 1 := hq.trans_le hδ_le
      rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hq1
      have hp_not : p - q ∉ Ioo (-T) T ×ˢ Ioo (-R) R := fun hm ↦ by
        apply hp
        dsimp [T₁, R₁]
        simp only [mem_prod, mem_Ioo, Prod.fst_sub, Prod.snd_sub] at hm
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · linarith [(abs_lt.mp hq1.1).1, (abs_lt.mp hq1.1).2, hm.1.1]
        · linarith [(abs_lt.mp hq1.1).1, (abs_lt.mp hq1.1).2, hm.1.2]
        · linarith [(abs_lt.mp hq1.2).1, (abs_lt.mp hq1.2).2, hm.2.1]
        · linarith [(abs_lt.mp hq1.2).1, (abs_lt.mp hq1.2).2, hm.2.2]
      dsimp only; rw [hg (p - q) hp_not, mul_zero]; rfl
  have hφ_vanish : ∀ p : ℝ × ℝ, p ∉ Ioo (-T) T ×ˢ Ioo (-R) R → φ p = 0 := fun p hp ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hp (hTR_sub hm)
  have hφ_t_vanish : ∀ p : ℝ × ℝ, p ∉ Ioo (-T) T ×ˢ Ioo (-R) R → φ_t p = 0 := fun p hp ↦ by
    have hev : φ =ᶠ[𝓝 p] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds fun hm ↦ hp (hTR_sub hm)]
        with q hq
      exact image_eq_zero_of_notMem_tsupport hq
    have hf0 : fderiv ℝ φ p = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq hev]
      exact fderiv_const_apply (0 : ℝ)
    dsimp [φ_t]; rw [hf0]; simp
  have hφ_x_vanish : ∀ p : ℝ × ℝ, p ∉ Ioo (-T) T ×ˢ Ioo (-R) R → φ_x p = 0 := fun p hp ↦ by
    have hev : φ =ᶠ[𝓝 p] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds fun hm ↦ hp (hTR_sub hm)]
        with q hq
      exact image_eq_zero_of_notMem_tsupport hq
    have hf0 : fderiv ℝ φ p = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq hev]
      exact fderiv_const_apply (0 : ℝ)
    dsimp [φ_x]; rw [hf0]; simp
  have hφₙ_supp : ∀ n : ℕ, HasCompactSupport (φₙ n) := fun n ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
      fun p hp ↦ by
        by_contra hnot
        have hnot' : p ∉ Ioc (-T₁) T₁ ×ˢ Ioc (-R₁) R₁ := fun hm ↦
          hnot ⟨Ioc_subset_Icc_self hm.1, Ioc_subset_Icc_self hm.2⟩
        exact hp (hmol_support hφ_vanish n p hnot')
  have hφₙ_deriv : ∀ n : ℕ, ∀ t x : ℝ,
      deriv (fun s ↦ φₙ n (s, x)) t = mollify2D (1 / ((n : ℝ) + 1)) φ_t (t, x) ∧
      deriv (fun y ↦ φₙ n (t, y)) x = mollify2D (1 / ((n : ℝ) + 1)) φ_x (t, x) := by
    intro n t x
    let δ : ℝ := 1 / ((n : ℝ) + 1)
    have hδ_pos : 0 < δ := by positivity
    let L_b := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompR (ℝ × ℝ)
    have hres_loc : LocallyIntegrable (prodMollifier2D δ) volume :=
      (contDiff_prodMollifier2D δ).continuous.locallyIntegrable
    have hf_conv := hsupp.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      hres_loc hφ (t, x)
    have hfderiv_eq : fderiv ℝ (φₙ n) (t, x) =
        (prodMollifier2D δ ⋆[L_b, volume] fderiv ℝ φ) (t, x) := by
      exact hf_conv.fderiv
    have hint_clm : Integrable
        (fun q : ℝ × ℝ ↦ L_b (prodMollifier2D δ q) (fderiv ℝ φ ((t, x) - q))) volume :=
      ((hsupp.fderiv ℝ).convolutionExists_right L_b hres_loc
        (hφ.continuous_fderiv one_ne_zero) (t, x)).integrable
    have eval_eq : ∀ v : ℝ × ℝ,
        fderiv ℝ (φₙ n) (t, x) v = mollify2D δ (fun q ↦ fderiv ℝ φ q v) (t, x) := fun v ↦ by
      rw [hfderiv_eq, convolution_def]
      have happ := (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hint_clm
      simp only [ContinuousLinearMap.apply_apply] at happ
      rw [← happ, mollify2D_apply]
      refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
      simp [L_b]
    have hd_t : HasDerivAt (fun s ↦ (s, x)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have hd_x : HasDerivAt (fun y ↦ (t, y)) (0, 1) x :=
      (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
    have ht_eq := ((hφₙ_diff n).differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t hd_t
    have hx_eq := ((hφₙ_diff n).differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt x hd_x
    exact ⟨ht_eq.deriv.trans (eval_eq (1, 0)), hx_eq.deriv.trans (eval_eq (0, 1))⟩
  have hweak_n : ∀ n : ℕ,
      (∫ t in Ioi (0 : ℝ), ∫ x : ℝ, u t x *
          (deriv (fun s ↦ φₙ n (s, x)) t +
            V (nonlocalConv ε η (u t) x) * deriv (fun y ↦ φₙ n (t, y)) x)) +
        ∫ x : ℝ, u₀ x * φₙ n (0, x) = 0 := fun n ↦
    hu.weak_eq (hφₙ_diff n) (hφₙ_supp n)
  let S : Set (ℝ × ℝ) := Ioc 0 T₁ ×ˢ Ioc (-R₁) R₁
  have hS_meas : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioc
  have hS_fin : volume S < ⊤ := by
    dsimp [S]
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
  let μT : Measure ℝ := volume.restrict (Ioc 0 T₁)
  let μR : Measure ℝ := volume.restrict (Ioc (-R₁) R₁)
  have : IsFiniteMeasure μT := ⟨by simp [μT]⟩
  have : IsFiniteMeasure μR := ⟨by simp [μR]⟩
  have hrew_prod : ∀ ψ₁ ψ₂ : ℝ × ℝ → ℝ,
      Continuous ψ₁ → Continuous ψ₂ →
      (∀ p : ℝ × ℝ, 0 < p.1 → p ∉ S → ψ₁ p = 0 ∧ ψ₂ p = 0) →
      (∫ t in Ioi (0 : ℝ),
          ∫ x : ℝ, u t x * (ψ₁ (t, x) + V (nonlocalConv ε η (u t) x) * ψ₂ (t, x))) =
        ∫ p in S, uClamped p * (ψ₁ p + V (wRep p) * ψ₂ p) := by
    intro ψ₁ ψ₂ hψ₁ hψ₂ hψ_out
    have hV_w_bd : ∀ p : ℝ × ℝ, |V (wRep p)| ≤ |V 0| + (K_V : ℝ) * M := fun p ↦ by
      have hV := hV_lip.dist_le_mul (wRep p) 0
      rw [Real.dist_eq, Real.dist_eq, sub_zero] at hV
      calc |V (wRep p)| = |(V (wRep p) - V 0) + V 0| := by ring_nf
        _ ≤ |V (wRep p) - V 0| + |V 0| := abs_add_le _ _
        _ ≤ (K_V : ℝ) * |wRep p| + |V 0| := by gcongr
        _ ≤ (K_V : ℝ) * M + |V 0| := by gcongr; exact hwRep_bd p
        _ = |V 0| + (K_V : ℝ) * M := by ring
    have h_inner_eq : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi (0 : ℝ))),
        (∫ x : ℝ, u t x * (ψ₁ (t, x) + V (nonlocalConv ε η (u t) x) * ψ₂ (t, x))) =
          (Ioc (0 : ℝ) T₁).indicator
            (fun τ ↦ ∫ x in Ioc (-R₁) R₁,
              uClamped (τ, x) * (ψ₁ (τ, x) + V (wRep (τ, x)) * ψ₂ (τ, x)))
            t := by
      have hsub_ae : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioc 0 T₁)),
          u t =ᵐ[volume] (fun x ↦ uClamped (t, x)) ∧
          ∀ x : ℝ, nonlocalConv ε η (u t) x = wRep (t, x) := by
        have hIoc_sub : Ioc (0 : ℝ) T₁ ⊆ Icc 0 T₁ := Ioc_subset_Icc_self
        exact (ae_restrict_of_ae_restrict_of_subset hIoc_sub hu_slice_ae).and
          (ae_restrict_of_ae_restrict_of_subset hIoc_sub hwRep_ae)
      have hae_Ioi : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi (0 : ℝ))),
          t ∈ Ioc (0 : ℝ) T₁ →
            u t =ᵐ[volume] (fun x ↦ uClamped (t, x)) ∧
            ∀ x : ℝ, nonlocalConv ε η (u t) x = wRep (t, x) := by
        have hIoc_meas : MeasurableSet (Ioc (0 : ℝ) T₁) := measurableSet_Ioc
        rw [← ae_restrict_iff' hIoc_meas, Measure.restrict_restrict hIoc_meas,
          inter_eq_left.mpr Ioc_subset_Ioi_self]
        exact hsub_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_Ioi] with t ht hcond
      by_cases ht_le : t ≤ T₁
      · obtain ⟨hsl, hwsl⟩ := hcond ⟨ht, ht_le⟩
        rw [Set.indicator_of_mem (⟨ht, ht_le⟩ : t ∈ Ioc 0 T₁)]
        have h1 : (∫ x : ℝ, u t x * (ψ₁ (t, x) + V (nonlocalConv ε η (u t) x) * ψ₂ (t, x))) =
            ∫ x : ℝ, uClamped (t, x) * (ψ₁ (t, x) + V (wRep (t, x)) * ψ₂ (t, x)) := by
          refine integral_congr_ae ?_
          filter_upwards [hsl] with x hx
          rw [hx, hwsl x]
        rw [h1, ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ Ioc (-R₁) R₁
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]
          have hp_not : (t, x) ∉ S := fun hm ↦ hx hm.2
          obtain ⟨h10, h20⟩ := hψ_out (t, x) ht hp_not
          dsimp only; rw [h10, h20, mul_zero, add_zero, mul_zero]
      · rw [Set.indicator_of_notMem (fun hm : t ∈ Ioc 0 T₁ ↦ ht_le hm.2)]
        have h0 : ∀ x : ℝ, ψ₁ (t, x) = 0 ∧ ψ₂ (t, x) = 0 := fun x ↦
          hψ_out (t, x) ht (fun hm ↦ ht_le hm.1.2)
        refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [(h0 x).1, (h0 x).2, mul_zero, add_zero, mul_zero]; rfl
    rw [integral_congr_ae h_inner_eq, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr Ioc_subset_Ioi_self]
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦ uClamped p * (ψ₁ p + V (wRep p) * ψ₂ p))
        (μT.prod μR) := by
      obtain ⟨C₁, hC₁⟩ :=
        (isCompact_Icc (a := (0 : ℝ)) (b := T₁) |>.prod
          (isCompact_Icc (a := -R₁) (b := R₁))).exists_bound_of_continuousOn
          hψ₁.continuousOn
      obtain ⟨C₂, hC₂⟩ :=
        (isCompact_Icc (a := (0 : ℝ)) (b := T₁) |>.prod
          (isCompact_Icc (a := -R₁) (b := R₁))).exists_bound_of_continuousOn
          hψ₂.continuousOn
      let B : ℝ := M * (max C₁ 0 + (|V 0| + (K_V : ℝ) * M) * max C₂ 0)
      refine (integrable_const B).mono'
        ((huCl_meas.stronglyMeasurable.mul
          (hψ₁.stronglyMeasurable.add
            ((hV_lip.continuous.measurable.comp hwRep_sm.measurable).stronglyMeasurable.mul
              hψ₂.stronglyMeasurable))).aestronglyMeasurable) ?_
      have hmem_T : ∀ᵐ t ∂μT, t ∈ Icc 0 T₁ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; exact Ioc_subset_Icc_self ht
      have hmem_R : ∀ᵐ x ∂μR, x ∈ Icc (-R₁) R₁ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx; exact Ioc_subset_Icc_self hx
      have hprod_mem : ∀ᵐ p ∂(μT.prod μR), p ∈ Icc 0 T₁ ×ˢ Icc (-R₁) R₁ :=
        (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).mpr
          (hmem_T.mono fun _ ht ↦ hmem_R.mono fun _ hx ↦ ⟨ht, hx⟩)
      filter_upwards [hprod_mem] with p hp
      have h1 : |ψ₁ p| ≤ max C₁ 0 :=
        (by simpa [Real.norm_eq_abs] using hC₁ p hp : |ψ₁ p| ≤ C₁).trans (le_max_left _ _)
      have h2 : |ψ₂ p| ≤ max C₂ 0 :=
        (by simpa [Real.norm_eq_abs] using hC₂ p hp : |ψ₂ p| ≤ C₂).trans (le_max_left _ _)
      change |uClamped p * (ψ₁ p + V (wRep p) * ψ₂ p)| ≤ B
      calc |uClamped p * (ψ₁ p + V (wRep p) * ψ₂ p)|
          = |uClamped p| * |ψ₁ p + V (wRep p) * ψ₂ p| := abs_mul _ _
        _ ≤ M * (|ψ₁ p| + |V (wRep p)| * |ψ₂ p|) := by
            refine mul_le_mul (huCl_bd p) ((abs_add_le _ _).trans ?_) (abs_nonneg _) hM_nn
            rw [abs_mul]
        _ ≤ M * (max C₁ 0 + (|V 0| + (K_V : ℝ) * M) * max C₂ 0) := by
            gcongr; exact hV_w_bd p
    have hvol_S : (volume : Measure (ℝ × ℝ)).restrict S = μT.prod μR := by
      dsimp [S, μT, μR]
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    rw [hvol_S, (integral_prod _ hprod_int).symm]
  let g₁ₙ (n : ℕ) : ℝ × ℝ → ℝ := mollify2D (1 / ((n : ℝ) + 1)) φ_t
  let g₂ₙ (n : ℕ) : ℝ × ℝ → ℝ := mollify2D (1 / ((n : ℝ) + 1)) φ_x
  have hg₁_cont : ∀ n : ℕ, Continuous (g₁ₙ n) := fun n ↦
    ((hasCompactSupport_prodMollifier2D (by positivity)).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ)
      (contDiff_prodMollifier2D (1 / ((n : ℝ) + 1))) hφ_t_cont.locallyIntegrable).continuous
  have hg₂_cont : ∀ n : ℕ, Continuous (g₂ₙ n) := fun n ↦
    ((hasCompactSupport_prodMollifier2D (by positivity)).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ)
      (contDiff_prodMollifier2D (1 / ((n : ℝ) + 1))) hφ_x_cont.locallyIntegrable).continuous
  have hnot_S_to_full : ∀ p : ℝ × ℝ, 0 < p.1 → p ∉ S → p ∉ Ioc (-T₁) T₁ ×ˢ Ioc (-R₁) R₁ :=
    fun p hp1 hpS hm ↦ hpS ⟨⟨hp1, hm.1.2⟩, hm.2⟩
  have hg₁_out : ∀ n : ℕ, ∀ p : ℝ × ℝ, 0 < p.1 → p ∉ S → g₁ₙ n p = 0 := fun n p hp1 hpS ↦
    hmol_support hφ_t_vanish n p (hnot_S_to_full p hp1 hpS)
  have hg₂_out : ∀ n : ℕ, ∀ p : ℝ × ℝ, 0 < p.1 → p ∉ S → g₂ₙ n p = 0 := fun n p hp1 hpS ↦
    hmol_support hφ_x_vanish n p (hnot_S_to_full p hp1 hpS)
  have hφ_out_S : ∀ p : ℝ × ℝ, 0 < p.1 → p ∉ S → φ_t p = 0 ∧ φ_x p = 0 := fun p hp1 hpS ↦ by
    have hnot : p ∉ Ioo (-T) T ×ˢ Ioo (-R) R := fun hm ↦
      hpS ⟨⟨hp1, by dsimp [T₁]; linarith [hm.1.2]⟩,
        ⟨by dsimp [R₁]; linarith [hm.2.1], by dsimp [R₁]; linarith [hm.2.2]⟩⟩
    exact ⟨hφ_t_vanish p hnot, hφ_x_vanish p hnot⟩
  have hφₙ_0_out : ∀ n : ℕ, ∀ x : ℝ, x ∉ Ioc (-R₁) R₁ → φₙ n (0, x) = 0 := fun n x hx ↦
    hmol_support hφ_vanish n (0, x) fun hm ↦ hx hm.2
  have hφ_0_out : ∀ x : ℝ, x ∉ Ioc (-R₁) R₁ → φ (0, x) = 0 := fun x hx ↦
    hφ_vanish (0, x) fun hm ↦
      hx ⟨by dsimp [R₁]; linarith [hm.2.1], by dsimp [R₁]; linarith [hm.2.2]⟩
  have hlhs_n_eq : ∀ n : ℕ,
      (∫ t in Ioi (0 : ℝ), ∫ x : ℝ, u t x *
          (deriv (fun s ↦ φₙ n (s, x)) t +
            V (nonlocalConv ε η (u t) x) * deriv (fun y ↦ φₙ n (t, y)) x)) =
        ∫ p in S, uClamped p * (g₁ₙ n p + V (wRep p) * g₂ₙ n p) := fun n ↦ by
    have hcongr : (∫ t in Ioi (0 : ℝ), ∫ x : ℝ, u t x *
          (deriv (fun s ↦ φₙ n (s, x)) t +
            V (nonlocalConv ε η (u t) x) * deriv (fun y ↦ φₙ n (t, y)) x)) =
        ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, u t x *
          (g₁ₙ n (t, x) + V (nonlocalConv ε η (u t) x) * g₂ₙ n (t, x)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
        integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [(hφₙ_deriv n t x).1, (hφₙ_deriv n t x).2]
    rw [hcongr]
    exact hrew_prod (g₁ₙ n) (g₂ₙ n) (hg₁_cont n) (hg₂_cont n)
      fun p hp1 hpS ↦ ⟨hg₁_out n p hp1 hpS, hg₂_out n p hp1 hpS⟩
  have hlhs_eq :
      (∫ t in Ioi (0 : ℝ), ∫ x : ℝ, u t x *
          (deriv (fun s ↦ φ (s, x)) t +
            V (nonlocalConv ε η (u t) x) * deriv (fun y ↦ φ (t, y)) x)) =
        ∫ p in S, uClamped p * (φ_t p + V (wRep p) * φ_x p) := by
    have hcongr : (∫ t in Ioi (0 : ℝ), ∫ x : ℝ, u t x *
          (deriv (fun s ↦ φ (s, x)) t +
            V (nonlocalConv ε η (u t) x) * deriv (fun y ↦ φ (t, y)) x)) =
        ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, u t x *
          (φ_t (t, x) + V (nonlocalConv ε η (u t) x) * φ_x (t, x)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
        integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [hφ_deriv_t, hφ_deriv_x]
    rw [hcongr]
    exact hrew_prod φ_t φ_x hφ_t_cont hφ_x_cont hφ_out_S
  have hinit_n_eq : ∀ n : ℕ,
      ∫ x : ℝ, u₀ x * φₙ n (0, x) = ∫ x in Ioc (-R₁) R₁, u₀ x * φₙ n (0, x) := fun n ↦ by
    rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ioc (-R₁) R₁
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      dsimp only
      rw [hφₙ_0_out n x hx, mul_zero]
  have hinit_eq :
      ∫ x : ℝ, u₀ x * φ (0, x) = ∫ x in Ioc (-R₁) R₁, u₀ x * φ (0, x) := by
    rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ioc (-R₁) R₁
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      dsimp only
      rw [hφ_0_out x hx, mul_zero]
  have ht_unif := tendsto_mollify2D_uniform hφ_t_cont hφ_t_supp
  have hx_unif := tendsto_mollify2D_uniform hφ_x_cont hφ_x_supp
  have h0_unif := tendsto_mollify2D_uniform hφ.continuous hsupp
  have hlim_S : Tendsto (fun n : ℕ ↦ ∫ p in S, uClamped p * (g₁ₙ n p + V (wRep p) * g₂ₙ n p))
      atTop (𝓝 (∫ p in S, uClamped p * (φ_t p + V (wRep p) * φ_x p))) := by
    obtain ⟨C₁, hC₁⟩ := hφ_t_cont.bounded_above_of_compact_support hφ_t_supp
    obtain ⟨C₂, hC₂⟩ := hφ_x_cont.bounded_above_of_compact_support hφ_x_supp
    have hV_w_bd : ∀ p : ℝ × ℝ, |V (wRep p)| ≤ |V 0| + (K_V : ℝ) * M := fun p ↦ by
      have hV := hV_lip.dist_le_mul (wRep p) 0
      rw [Real.dist_eq, Real.dist_eq, sub_zero] at hV
      calc |V (wRep p)| = |(V (wRep p) - V 0) + V 0| := by ring_nf
        _ ≤ |V (wRep p) - V 0| + |V 0| := abs_add_le _ _
        _ ≤ (K_V : ℝ) * |wRep p| + |V 0| := by gcongr
        _ ≤ (K_V : ℝ) * M + |V 0| := by gcongr; exact hwRep_bd p
        _ = |V 0| + (K_V : ℝ) * M := by ring
    let B : ℝ := M * (max C₁ 0 + (|V 0| + (K_V : ℝ) * M) * max C₂ 0)
    have : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict S) := ⟨by simp [hS_fin]⟩
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B) ?_ (integrable_const B) ?_ ?_
    · intro n
      exact ((huCl_meas.stronglyMeasurable.mul
        ((hg₁_cont n).stronglyMeasurable.add
          ((hV_lip.continuous.measurable.comp hwRep_sm.measurable).stronglyMeasurable.mul
            (hg₂_cont n).stronglyMeasurable))).aestronglyMeasurable).restrict
    · intro n
      filter_upwards with p
      have h1_bd : |g₁ₙ n p| ≤ max C₁ 0 :=
        mollify2D_bound hφ_t_cont
          (fun q ↦ (by simpa [Real.norm_eq_abs] using hC₁ q : |φ_t q| ≤ C₁).trans (le_max_left _ _))
          (by positivity) p
      have h2_bd : |g₂ₙ n p| ≤ max C₂ 0 :=
        mollify2D_bound hφ_x_cont
          (fun q ↦ (by simpa [Real.norm_eq_abs] using hC₂ q : |φ_x q| ≤ C₂).trans (le_max_left _ _))
          (by positivity) p
      change |uClamped p * (g₁ₙ n p + V (wRep p) * g₂ₙ n p)| ≤ B
      calc |uClamped p * (g₁ₙ n p + V (wRep p) * g₂ₙ n p)|
          = |uClamped p| * |g₁ₙ n p + V (wRep p) * g₂ₙ n p| := abs_mul _ _
        _ ≤ M * (|g₁ₙ n p| + |V (wRep p)| * |g₂ₙ n p|) := by
            refine mul_le_mul (huCl_bd p) ((abs_add_le _ _).trans ?_) (abs_nonneg _) hM_nn
            rw [abs_mul]
        _ ≤ B := by
            dsimp [B]
            exact mul_le_mul_of_nonneg_left
              (add_le_add h1_bd (mul_le_mul (hV_w_bd p) h2_bd (abs_nonneg _) (by positivity))) hM_nn
    · filter_upwards with p
      have ht_lim : Tendsto (fun n : ℕ ↦ g₁ₙ n p) atTop (𝓝 (φ_t p)) := by
        rw [Metric.tendsto_atTop]
        intro δ hδ
        obtain ⟨N, hN⟩ := ht_unif (δ / 2) (by positivity)
        exact ⟨N, fun n hn ↦ by
          rw [Real.dist_eq]; exact (hN n hn p).trans_lt (half_lt_self hδ)⟩
      have hx_lim : Tendsto (fun n : ℕ ↦ g₂ₙ n p) atTop (𝓝 (φ_x p)) := by
        rw [Metric.tendsto_atTop]
        intro δ hδ
        obtain ⟨N, hN⟩ := hx_unif (δ / 2) (by positivity)
        exact ⟨N, fun n hn ↦ by
          rw [Real.dist_eq]; exact (hN n hn p).trans_lt (half_lt_self hδ)⟩
      exact tendsto_const_nhds.mul (ht_lim.add (tendsto_const_nhds.mul hx_lim))
  have hlim_0 : Tendsto (fun n : ℕ ↦ ∫ x in Ioc (-R₁) R₁, u₀ x * φₙ n (0, x))
      atTop (𝓝 (∫ x in Ioc (-R₁) R₁, u₀ x * φ (0, x))) := by
    obtain ⟨C₀, hC₀⟩ := hφ.continuous.bounded_above_of_compact_support hsupp
    have hM₀_nn : 0 ≤ max M₀ 0 := le_max_right _ _
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc (-R₁) R₁)) :=
      ⟨by simp⟩
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ max M₀ 0 * max C₀ 0) ?_
      (integrable_const _) ?_ ?_
    · intro n
      exact (hu₀_meas.mul ((hφₙ_diff n).continuous.comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable).restrict
    · intro n
      refine ae_restrict_of_ae ?_
      filter_upwards [hM₀] with x hx
      have h0_bd : |φₙ n (0, x)| ≤ max C₀ 0 :=
        mollify2D_bound hφ.continuous
          (fun q ↦ (by simpa [Real.norm_eq_abs] using hC₀ q : |φ q| ≤ C₀).trans (le_max_left _ _))
          (by positivity) (0, x)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hx.trans (le_max_left _ _)) h0_bd (abs_nonneg _) hM₀_nn
    · filter_upwards with x
      have h0_lim : Tendsto (fun n : ℕ ↦ φₙ n (0, x)) atTop (𝓝 (φ (0, x))) := by
        rw [Metric.tendsto_atTop]
        intro δ hδ
        obtain ⟨N, hN⟩ := h0_unif (δ / 2) (by positivity)
        exact ⟨N, fun n hn ↦ by
          rw [Real.dist_eq]; exact (hN n hn (0, x)).trans_lt (half_lt_self hδ)⟩
      exact tendsto_const_nhds.mul h0_lim
  have hsum_lim := hlim_S.add hlim_0
  have hzero_seq : ∀ n : ℕ,
      (∫ p in S, uClamped p * (g₁ₙ n p + V (wRep p) * g₂ₙ n p)) +
        ∫ x in Ioc (-R₁) R₁, u₀ x * φₙ n (0, x) = 0 := fun n ↦ by
    rw [← hlhs_n_eq n, ← hinit_n_eq n]
    exact hweak_n n
  simp_rw [hzero_seq] at hsum_lim
  rw [hlhs_eq, hinit_eq]
  exact tendsto_nhds_unique hsum_lim tendsto_const_nhds

end ContDiffOneTestFunctions

end Papers.arxiv_2311_14528
