module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javad Mashreghi, William Verreault,
   "Nonlinear expansions in reproducing kernel Hilbert spaces", arXiv:2310.01269,
   https://arxiv.org/abs/2310.01269, DOI: https://doi.org/10.1007/s43670-023-00069-3. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01269.HardyExpansion
public import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor

import PaperLib.Analysis.Complex.HardySpace.Beurling
import PaperLib.Analysis.Fourier.TakenakaMalmquist
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Blaschke Unwinding Series in $H^2(\mathbb{D})$ (Non-Blaschke Sequences)

Formalizes Sections 5.1--5.2 (`\label{Blaschke-section}`, lines 477--555) of Javad Mashreghi and
William Verreault, *Nonlinear expansions in reproducing kernel Hilbert spaces* (`arXiv:2310.01269`):

1. The single-factor Blaschke element `paperBlaschkeFactor` ($b_\lambda(z) = (\lambda - z) /
   (1 - \bar\lambda z)$), its linear relation `paperBlaschke_cauchyKernel_linear` with the Szegő
   kernel, and the explicit projection formula `hardyQ_paperBlaschkeFactor`.
2. Partial products `blaschkeSeqPartialProd`, convergence to `0` on $\mathbb{D}$ for non-Blaschke
   sequences (`tendsto_blaschkeSeqPartialProd_zero`), Takenaka–Malmquist orthogonal expansion
   `hardy_dec_ortho_nonBlaschke` and orthonormality
   `takenakaMalmquist_orthonormal`, and the Blaschke unwinding convergence theorem
   `blaschke_unwinding_nonBlaschke` for entire
   functions via a uniform Cauchy integral estimate.

First-stage finite Blaschke factorization, Blaschke-sequence model-space
decompositions, and the Erratum #3 counterexample and sharp repair for
`Cor:hp-non-blaschke` appear in `Papers.arxiv_2310_01269.BlaschkeModelSpace`.

## Main declarations

- `Papers.arxiv_2310_01269.paperBlaschkeFactor`,
  `Papers.arxiv_2310_01269.paperBlaschkeFactor_def`,
  `Papers.arxiv_2310_01269.coe_paperBlaschkeFactor`,
  `Papers.arxiv_2310_01269.bcfZeroExtend_paperBlaschkeFactor_of_mem`,
  `Papers.arxiv_2310_01269.isInnerElement_paperBlaschkeFactor`,
  `Papers.arxiv_2310_01269.norm_paperBlaschkeFactor_le_one`,
  `Papers.arxiv_2310_01269.paperBlaschke_cauchyKernel_linear`,
  `Papers.arxiv_2310_01269.hardyQ_paperBlaschkeFactor`.
- `Papers.arxiv_2310_01269.blaschkeSeqPartialProd`,
  `Papers.arxiv_2310_01269.blaschkeSeqPartialProd_def`,
  `Papers.arxiv_2310_01269.blaschkeSeqPartialProd_zero`,
  `Papers.arxiv_2310_01269.blaschkeSeqPartialProd_succ`,
  `Papers.arxiv_2310_01269.isInnerElement_blaschkeSeqPartialProd`,
  `Papers.arxiv_2310_01269.norm_blaschkeSeqPartialProd_le_one`,
  `Papers.arxiv_2310_01269.bcfZeroExtend_blaschkeSeqPartialProd_of_mem`,
  `Papers.arxiv_2310_01269.tendsto_blaschkeSeqPartialProd_zero`.
- `Papers.arxiv_2310_01269.hardy_dec_ortho_nonBlaschke`,
  `Papers.arxiv_2310_01269.takenakaMalmquist_orthonormal`,
  `Papers.arxiv_2310_01269.entireToDiskHardyTwo`,
  `Papers.arxiv_2310_01269.entireToDiskHardyTwo_apply_of_mem`,
  `Papers.arxiv_2310_01269.blaschke_unwinding_nonBlaschke`.

## Source correspondence

In `main.tex` (`arXiv:2310.01269`, Sections 5.1--5.2):
- Lines 480--499: `paperBlaschkeFactor`, `paperBlaschke_cauchyKernel_linear`,
  `hardyQ_paperBlaschkeFactor`.
- `\label{Cor:hp-blaschke}`, `\label{E:dec-f-ortho1}` (lines 505--555):
  `tendsto_blaschkeSeqPartialProd_zero`, `hardy_dec_ortho_nonBlaschke`,
  `takenakaMalmquist_orthonormal`, `blaschke_unwinding_nonBlaschke`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_01269

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology PolydiscHardyCore
open Complex.DiskHardySpace
open scoped ENNReal NNReal Real ComplexConjugate InnerProductSpace

section HardyApiHelpers

private lemma hardyQ_apply (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (f : DiskHardySpace p) :
    hardyQ p hp b f = f - hardyMulOp p b (hardyCoAnalyticToeplitz p hp b f) :=
  eq_sub_of_add_eq (hardy_step0 p hp b f).symm

private lemma hardyMulOp_one_apply (p : ℝ) [Fact (1 ≤ p)] (f : DiskHardySpace p) :
    hardyMulOp p (1 : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) f = f := by
  ext z hz
  rw [hardyMulOp_apply_of_mem p 1 f hz, bcfZeroExtend_one_of_mem hz, one_mul]

private lemma hardyMulOp_mul_apply (p : ℝ) [Fact (1 ≤ p)]
    (b₁ b₂ : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (f : DiskHardySpace p) :
    hardyMulOp p (b₁ * b₂) f = hardyMulOp p b₁ (hardyMulOp p b₂ f) := by
  ext z hz
  rw [hardyMulOp_apply_of_mem p (b₁ * b₂) f hz, bcfZeroExtend_mul_of_mem b₁ b₂ hz,
    hardyMulOp_apply_of_mem p b₁ _ hz, hardyMulOp_apply_of_mem p b₂ f hz, mul_assoc]

private lemma hardyMulOp_smul_apply (p : ℝ) [Fact (1 ≤ p)] (c : ℂ)
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (f : DiskHardySpace p) :
    hardyMulOp p (c • b) f = c • hardyMulOp p b f := by
  ext z hz
  rw [hardyMulOp_apply_of_mem p (c • b) f hz, bcfZeroExtend_smul_of_mem c b hz,
    smul_apply, hardyMulOp_apply_of_mem p b f hz, mul_assoc]

private lemma hardyCoAnalyticToeplitz_one_apply (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (f : DiskHardySpace p) :
    hardyCoAnalyticToeplitz p hp (1 : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) f = f := by
  change hardyCoAnalyticToeplitz p hp 1 f = id f
  refine congrFun (Continuous.ext_on (dense_span_cauchyKernel p)
    (hardyCoAnalyticToeplitz p hp 1).continuous continuous_id fun x hx ↦ ?_) f
  induction hx using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨w, hw, rfl⟩ := hm
    rw [hardyCoAnalyticToeplitz_cauchyKernel p hp 1 hw, bcfZeroExtend_one_of_mem hw,
      star_one, one_smul, id_eq]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add, id_eq] at hx hy ⊢
    rw [hx, hy]
  | smul c x _ hx =>
    simp only [map_smul, id_eq] at hx ⊢
    rw [hx]

private lemma hardyCoAnalyticToeplitz_smul_apply (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) (c : ℂ)
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (f : DiskHardySpace p) :
    hardyCoAnalyticToeplitz p hp (c • b) f = star c • hardyCoAnalyticToeplitz p hp b f := by
  refine DFunLike.congr_fun (ContinuousLinearMap.ext fun g ↦ congrFun (Continuous.ext_on
    (dense_span_cauchyKernel p) (hardyCoAnalyticToeplitz p hp (c • b)).continuous
    ((star c) • hardyCoAnalyticToeplitz p hp b).continuous fun x hx ↦ ?_) g) f
  induction hx using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨w, hw, rfl⟩ := hm
    rw [hardyCoAnalyticToeplitz_cauchyKernel p hp (c • b) hw, bcfZeroExtend_smul_of_mem c b hw,
      star_mul', _root_.smul_apply, hardyCoAnalyticToeplitz_cauchyKernel p hp b hw,
      smul_smul]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul d x _ hx => simp only [map_smul, hx]

private lemma hardyQ_smul_circle (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) (u : Circle)
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (f : DiskHardySpace p) :
    hardyQ p hp ((u : ℂ) • b) f = hardyQ p hp b f := by
  let c : ℂ := u
  have hu : star c * c = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj',
      show ‖c‖ = 1 from Circle.norm_coe u, Complex.ofReal_one, one_pow]
  change hardyQ p hp (c • b) f = hardyQ p hp b f
  rw [hardyQ_apply, hardyQ_apply, hardyCoAnalyticToeplitz_smul_apply, map_smul,
    hardyMulOp_smul_apply, smul_smul, hu, one_smul]

private lemma toHardySpace_cauchyKernel {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    toHardySpace (cauchyKernel 2 w hw) = TauCeti.HardySpace.reproducingKernel ⟨w, hw⟩ := by
  rw [← sub_eq_zero, ← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
  intro z hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [Pi.zero_apply, sub_eq_add_neg, TauCeti.HardySpace.diskFunction_add _ _ hz1,
    ← neg_one_smul ℂ (TauCeti.HardySpace.reproducingKernel ⟨w, hw⟩),
    TauCeti.HardySpace.diskFunction_smul, diskFunction_toHardySpace _ hz,
    cauchyKernel_apply_of_mem 2 hw hz,
    TauCeti.HardySpace.diskFunction_reproducingKernel ⟨w, hw⟩ hz1,
    Complex.star_def]
  ring

private lemma inner_toHardySpace_hardyCoAnalytic
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (f g : DiskHardySpace 2) :
    ⟪toHardySpace f, toHardySpace (hardyCoAnalyticToeplitz 2 (by norm_num) b g)⟫_ℂ =
      ⟪toHardySpace (hardyMulOp 2 b f), toHardySpace g⟫_ℂ := by
  let L1 : DiskHardySpace 2 →L[ℂ] ℂ :=
    (innerSL ℂ (toHardySpace f)).comp
      (toHardySpace.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (hardyCoAnalyticToeplitz 2 (by norm_num) b))
  let L2 : DiskHardySpace 2 →L[ℂ] ℂ :=
    (innerSL ℂ (toHardySpace (hardyMulOp 2 b f))).comp
      toHardySpace.toContinuousLinearEquiv.toContinuousLinearMap
  change L1 g = L2 g
  refine congrFun (Continuous.ext_on (dense_span_cauchyKernel 2) L1.continuous L2.continuous
    fun x hx ↦ ?_) g
  induction hx using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨w, hw, rfl⟩ := hm
    change ⟪toHardySpace f,
        toHardySpace (hardyCoAnalyticToeplitz 2 (by norm_num) b (cauchyKernel 2 w hw))⟫_ℂ =
      ⟪toHardySpace (hardyMulOp 2 b f), toHardySpace (cauchyKernel 2 w hw)⟫_ℂ
    have hrepro : ∀ u : DiskHardySpace 2,
        ⟪toHardySpace u, TauCeti.HardySpace.reproducingKernel ⟨w, hw⟩⟫_ℂ = star (u w) := fun u ↦ by
      rw [← inner_conj_symm, TauCeti.HardySpace.inner_reproducingKernel,
        diskFunction_toHardySpace u hw]
      rfl
    rw [hardyCoAnalyticToeplitz_cauchyKernel 2 (by norm_num) b hw, map_smul, inner_smul_right,
      toHardySpace_cauchyKernel hw, hrepro f, hrepro (hardyMulOp 2 b f),
      hardyMulOp_apply_of_mem 2 b f hw, star_mul']
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul c x _ hx => simp only [map_smul, hx]

private lemma eval_hardyCoAnalyticToeplitz_two
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (f : DiskHardySpace 2)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    hardyCoAnalyticToeplitz 2 (by norm_num) b f w =
      ⟪toHardySpace (hardyMulOp 2 b (cauchyKernel 2 w hw)), toHardySpace f⟫_ℂ := by
  rw [← diskFunction_toHardySpace _ hw,
    ← TauCeti.HardySpace.inner_reproducingKernel ⟨w, hw⟩ _,
    ← toHardySpace_cauchyKernel hw, inner_toHardySpace_hardyCoAnalytic]

private lemma monomial_two_zero_eq_cauchyKernel_zero :
    monomial 2 0 = cauchyKernel 2 0 (mem_ball_self zero_lt_one) := by
  ext z hz
  rw [monomial_apply_of_mem 0 hz, cauchyKernel_apply_of_mem 2 _ hz, pow_zero, star_zero,
    zero_mul, sub_zero, inv_one]

end HardyApiHelpers

section SingleBlaschkeFactor

/-- Single Blaschke factor $b_\lambda(z) = (\lambda - z) / (1 - \overline{\lambda} z)$ on
`Metric.ball (0 : ℂ) 1` as an element of `HInftyBanachAlg (Metric.ball (0 : ℂ) 1)`
(`main.tex`, line 482). -/
def paperBlaschkeFactor (lam : ℂ) (hlam : lam ∈ Metric.ball (0 : ℂ) 1) :
    HInftyBanachAlg (Metric.ball (0 : ℂ) 1) :=
  finiteBlaschkeHInfty (-1 : Circle) (A := {lam}) fun a ha ↦ by
    rw [Multiset.mem_singleton] at ha
    rw [ha]
    exact mem_ball_zero_iff.mp hlam

/-- Definitional formula for `paperBlaschkeFactor`. -/
theorem paperBlaschkeFactor_def (lam : ℂ) (hlam : lam ∈ Metric.ball (0 : ℂ) 1) :
    paperBlaschkeFactor lam hlam =
      finiteBlaschkeHInfty (-1 : Circle) (A := {lam}) fun a ha ↦ by
        rw [Multiset.mem_singleton] at ha
        rw [ha]
        exact mem_ball_zero_iff.mp hlam := by rfl

/-- Pointwise evaluation of `paperBlaschkeFactor` inside `Metric.ball (0 : ℂ) 1`. -/
@[simp]
theorem coe_paperBlaschkeFactor (lam : ℂ) (hlam : lam ∈ Metric.ball (0 : ℂ) 1)
    (z : Metric.ball (0 : ℂ) 1) :
    (paperBlaschkeFactor lam hlam).1 z = (lam - z.1) / (1 - star lam * z.1) := by
  rw [paperBlaschkeFactor_def, coe_finiteBlaschkeHInfty_apply, blaschkeProduct_singleton,
    Circle.coe_neg, Circle.coe_one, blaschkeFactor_def, Complex.star_def]
  ring

/-- Pointwise evaluation of `bcfZeroExtend (paperBlaschkeFactor lam hlam).1` inside
`Metric.ball (0 : ℂ) 1`. -/
theorem bcfZeroExtend_paperBlaschkeFactor_of_mem (lam : ℂ) (hlam : lam ∈ Metric.ball (0 : ℂ) 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    bcfZeroExtend (paperBlaschkeFactor lam hlam).1 z = (lam - z) / (1 - star lam * z) := by
  rw [bcfZeroExtend_of_mem _ hz, coe_paperBlaschkeFactor]

/-- Every `paperBlaschkeFactor` is an inner element of `HInftyBanachAlg (Metric.ball (0 : ℂ) 1)`. -/
theorem isInnerElement_paperBlaschkeFactor (lam : ℂ) (hlam : lam ∈ Metric.ball (0 : ℂ) 1) :
    IsInnerElement (paperBlaschkeFactor lam hlam) :=
  isInnerElement_finiteBlaschkeHInfty (-1 : Circle) _

/-- Every `paperBlaschkeFactor` lies in the closed unit ball of `HInftyBanachAlg`. -/
theorem norm_paperBlaschkeFactor_le_one (lam : ℂ) (hlam : lam ∈ Metric.ball (0 : ℂ) 1) :
    ‖paperBlaschkeFactor lam hlam‖ ≤ 1 :=
  (isInnerElement_paperBlaschkeFactor lam hlam).norm_le_one

/-- **Line 545** of `main.tex`: linear relation $(1 - |\lambda|^2) k_\lambda + \bar\lambda b_\lambda
= 1$ in `DiskHardySpace 2`. -/
theorem paperBlaschke_cauchyKernel_linear (lam : ℂ) (hlam : lam ∈ Metric.ball (0 : ℂ) 1) :
    (1 - (‖lam‖ : ℂ) ^ 2) • cauchyKernel 2 lam hlam +
      star lam • hardyMulOp 2 (paperBlaschkeFactor lam hlam) (monomial 2 0) = monomial 2 0 := by
  ext z hz
  have hden : 1 - star lam * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz hlam
  have hnormsq : ((‖lam‖ : ℂ) ^ 2) = star lam * lam := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    rfl
  rw [DiskHardySpace.add_apply, DiskHardySpace.smul_apply, DiskHardySpace.smul_apply,
    cauchyKernel_apply_of_mem 2 hlam hz,
    hardyMulOp_apply_of_mem 2 _ _ hz, bcfZeroExtend_paperBlaschkeFactor_of_mem lam hlam hz,
    monomial_apply_of_mem 0 hz, pow_zero, mul_one, hnormsq]
  field_simp [hden]
  ring

private lemma coeFn_toHardyMultiplierLp_paperBlaschkeFactor
    (lam : ℂ) (hlam : lam ∈ Metric.ball (0 : ℂ) 1) :
    (HInftyBanachAlg.toHardyMultiplierLp (paperBlaschkeFactor lam hlam) :
        AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      ((-TauCeti.blaschkeFactorLp ⟨lam, hlam⟩ :
          Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
        AddCircle (1 : ℝ) → ℂ) := by
  have hae_rad : ∀ t : UnitAddCircle,
      radialBoundaryValue (paperBlaschkeFactor lam hlam) t =
        -TauCeti.blaschkeFactorCircle ⟨lam, hlam⟩ t := fun t ↦ by
    have hcont : ContinuousAt
        (blaschkeProduct (-1 : Circle) ({lam} : Multiset ℂ))
        (AddCircle.toCircle t : ℂ) :=
      (analyticOnNhd_blaschkeProduct_closedBall (-1 : Circle)
        (isUnitDiscBlaschkeZeros_singleton.mpr (mem_ball_zero_iff.mp hlam)) _
        (mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le)).continuousAt
    have hrad := hasRadialBoundaryLimitAt_toHInftyBanachAlg_of_continuousAt
      (isBoundedHolomorphicOn_blaschkeProduct (-1 : Circle) (A := {lam}) fun a ha ↦ by
        rw [Multiset.mem_singleton] at ha; rw [ha]; exact mem_ball_zero_iff.mp hlam) hcont
    change radialBoundaryValue (paperBlaschkeFactor lam hlam) t = _
    rw [paperBlaschkeFactor_def, finiteBlaschkeHInfty_def, hrad.radialBoundaryValue_eq,
      blaschkeProduct_singleton, Circle.coe_neg, Circle.coe_one, blaschkeFactor_def,
      TauCeti.blaschkeFactorCircle_apply, TauCeti.blaschkeFactorDisk_def]
    ring
  have h1 := HInftyBanachAlg.coeFn_toHardyMultiplierLp (paperBlaschkeFactor lam hlam)
  have h2 : ((-TauCeti.blaschkeFactorLp ⟨lam, hlam⟩ :
      Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      fun t ↦ -TauCeti.blaschkeFactorCircle ⟨lam, hlam⟩ t := by
    rw [unitCircleMeasure_def]
    filter_upwards [Lp.coeFn_neg (TauCeti.blaschkeFactorLp ⟨lam, hlam⟩),
      TauCeti.coeFn_blaschkeFactorLp ⟨lam, hlam⟩] with t hneg hcoe
    rw [hneg, Pi.neg_apply, hcoe]
  filter_upwards [h1, h2] with t ht1 ht2
  rw [ht1, hae_rad t]
  exact ht2.symm

private lemma hardyAnalyticToeplitz_eq_toeplitz (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (f : DiskHardySpace p) :
    hardyAnalyticToeplitz p hp b f =
      DiskHardySpace.toeplitz p hp (HInftyBanachAlg.toHardyMultiplierLp b) f := by
  ext z hz
  have hdiff : DifferentiableOn ℂ (bcfZeroExtend b.1) (Metric.ball (0 : ℂ) 1) :=
    (isBoundedHolomorphicOn_bcfZeroExtend b).differentiableOn
  have hbdd : BddAbove ((fun w ↦ ‖bcfZeroExtend b.1 w‖) '' Metric.ball (0 : ℂ) 1) :=
    ⟨‖b‖, fun _ ⟨w, _, hw⟩ ↦ hw ▸ norm_bcfZeroExtend_le_norm b w⟩
  rw [hardyAnalyticToeplitz_apply_of_mem p hp b f hz,
    toeplitz_toHardyMultiplierLp p hp b (hdiff := hdiff) (hbdd := hbdd),
    mulOp_apply_of_mem hdiff hbdd f hz]

/-- **Equation `(E:proj-kb)`** (`main.tex`, line 498): for $\lambda \in \mathbb{D}$ and
$f \in H^2(\mathbb{D})$, $Q_{b_\lambda} f = (1 - |\lambda|^2) f(\lambda) k_\lambda$. -/
theorem hardyQ_paperBlaschkeFactor (lam : ℂ) (hlam : lam ∈ Metric.ball (0 : ℂ) 1)
    (f : DiskHardySpace 2) :
    hardyQ 2 (by norm_num) (paperBlaschkeFactor lam hlam) f =
      ((1 - (‖lam‖ : ℂ) ^ 2) * f lam) • cauchyKernel 2 lam hlam := by
  let b := paperBlaschkeFactor lam hlam
  let lam' : Metric.ball (0 : ℂ) 1 := ⟨lam, hlam⟩
  let g : DiskHardySpace 2 := f - ((1 - (‖lam‖ : ℂ) ^ 2) * f lam) • cauchyKernel 2 lam hlam
  have h1lam : (1 - (‖lam‖ : ℂ) ^ 2) ≠ 0 := by
    have hpos : (0 : ℝ) < 1 - ‖lam‖ ^ 2 := by
      have h := mem_ball_zero_iff.mp hlam
      nlinarith [norm_nonneg lam]
    exact_mod_cast hpos.ne'
  have hg_lam : g lam = 0 := by
    have hnormsq : 1 - star lam * lam = 1 - (‖lam‖ : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      rfl
    rw [DiskHardySpace.sub_apply, DiskHardySpace.smul_apply,
      cauchyKernel_apply_of_mem 2 hlam hlam, hnormsq]
    field_simp [h1lam]
    ring
  have hdisk0 : (toHardySpace g).diskFunction lam = 0 := by
    rw [diskFunction_toHardySpace g hlam, hg_lam]
  obtain ⟨h, hh, -⟩ :=
    TauCeti.existsUnique_toeplitz_blaschkeFactorLp_eq_of_diskFunction_eq_zero (w := lam') hdisk0
  let h' : DiskHardySpace 2 := toHardySpace.symm (-h)
  have hmul_eq : hardyMulOp 2 b h' = g := by
    apply toHardySpace.injective
    rw [← hardyAnalyticToeplitz_eq_hardyMulOp 2 (by norm_num) b,
      hardyAnalyticToeplitz_eq_toeplitz 2 (by norm_num) b h',
      toHardySpace_toeplitz _ _ (coeFn_toHardyMultiplierLp_paperBlaschkeFactor lam hlam) h',
      map_neg, _root_.neg_apply, LinearIsometryEquiv.apply_symm_apply, map_neg,
      neg_neg]
    exact hh
  have hf_eq : f = ((1 - (‖lam‖ : ℂ) ^ 2) * f lam) • cauchyKernel 2 lam hlam +
      hardyMulOp 2 b h' := by
    rw [hmul_eq]
    exact (add_sub_cancel _ _).symm
  have hQ_ker : hardyQ 2 (by norm_num) b (cauchyKernel 2 lam hlam) = cauchyKernel 2 lam hlam := by
    rw [hardyQ_apply, hardyCoAnalyticToeplitz_cauchyKernel 2 (by norm_num) b hlam,
      bcfZeroExtend_paperBlaschkeFactor_of_mem lam hlam hlam, sub_self, zero_div, star_zero,
      zero_smul, map_zero, sub_zero]
  have hQ_mul : hardyQ 2 (by norm_num) b (hardyMulOp 2 b h') = 0 := by
    rw [hardyQ_apply]
    have hcomp := congrArg (fun T : DiskHardySpace 2 →L[ℂ] DiskHardySpace 2 ↦ T h')
      (hardyCoAnalytic_comp_hardyMulOp_of_isInnerElement 2 (by norm_num)
        (isInnerElement_paperBlaschkeFactor lam hlam))
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp
    rw [hcomp, sub_self]
  conv_lhs => rw [hf_eq]
  rw [map_add, map_smul, hQ_ker, hQ_mul, add_zero]

end SingleBlaschkeFactor

section NonBlaschkeUnwinding

/-- Partial Blaschke products $B_n = \prod_{k < n} b_{\lambda_k}$ (`B_0 = 1`) for a sequence
`lam : ℕ → ℂ` in `Metric.ball (0 : ℂ) 1`. -/
def blaschkeSeqPartialProd (lam : ℕ → ℂ) (hlam : ∀ n, lam n ∈ Metric.ball (0 : ℂ) 1) :
    ℕ → HInftyBanachAlg (Metric.ball (0 : ℂ) 1) :=
  hardyPartialProd fun k ↦ paperBlaschkeFactor (lam k) (hlam k)

/-- Definitional formula for `blaschkeSeqPartialProd`. -/
theorem blaschkeSeqPartialProd_def (lam : ℕ → ℂ) (hlam : ∀ n, lam n ∈ Metric.ball (0 : ℂ) 1)
    (n : ℕ) :
    blaschkeSeqPartialProd lam hlam n =
      hardyPartialProd (fun k ↦ paperBlaschkeFactor (lam k) (hlam k)) n := by rfl

@[simp]
theorem blaschkeSeqPartialProd_zero (lam : ℕ → ℂ) (hlam : ∀ n, lam n ∈ Metric.ball (0 : ℂ) 1) :
    blaschkeSeqPartialProd lam hlam 0 = 1 :=
  hardyPartialProd_zero _

@[simp]
theorem blaschkeSeqPartialProd_succ (lam : ℕ → ℂ) (hlam : ∀ n, lam n ∈ Metric.ball (0 : ℂ) 1)
    (n : ℕ) :
    blaschkeSeqPartialProd lam hlam (n + 1) =
      blaschkeSeqPartialProd lam hlam n * paperBlaschkeFactor (lam n) (hlam n) :=
  hardyPartialProd_succ _ n

/-- Every partial Blaschke product is an inner element of `HInftyBanachAlg`. -/
theorem isInnerElement_blaschkeSeqPartialProd (lam : ℕ → ℂ)
    (hlam : ∀ n, lam n ∈ Metric.ball (0 : ℂ) 1) (n : ℕ) :
    IsInnerElement (blaschkeSeqPartialProd lam hlam n) := by
  induction n with
  | zero => rw [blaschkeSeqPartialProd_zero]; exact isInnerElement_one
  | succ k ih =>
    rw [blaschkeSeqPartialProd_succ]
    exact ih.mul (isInnerElement_paperBlaschkeFactor (lam k) (hlam k))

/-- Every partial Blaschke product satisfies `‖blaschkeSeqPartialProd lam hlam n‖ ≤ 1`. -/
theorem norm_blaschkeSeqPartialProd_le_one (lam : ℕ → ℂ)
    (hlam : ∀ n, lam n ∈ Metric.ball (0 : ℂ) 1) (n : ℕ) :
    ‖blaschkeSeqPartialProd lam hlam n‖ ≤ 1 :=
  norm_hardyPartialProd_le_one (fun k ↦ norm_paperBlaschkeFactor_le_one (lam k) (hlam k)) n

/-- Pointwise evaluation of `blaschkeSeqPartialProd` on `Metric.ball (0 : ℂ) 1`. -/
theorem bcfZeroExtend_blaschkeSeqPartialProd_of_mem (lam : ℕ → ℂ)
    (hlam : ∀ n, lam n ∈ Metric.ball (0 : ℂ) 1) (n : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    bcfZeroExtend (blaschkeSeqPartialProd lam hlam n).1 z =
      ∏ k ∈ Finset.range n, (lam k - z) / (1 - star (lam k) * z) := by
  induction n with
  | zero => rw [blaschkeSeqPartialProd_zero, bcfZeroExtend_one_of_mem hz, Finset.prod_range_zero]
  | succ k ih =>
    rw [blaschkeSeqPartialProd_succ, bcfZeroExtend_mul_of_mem _ _ hz, ih,
      bcfZeroExtend_paperBlaschkeFactor_of_mem (lam k) (hlam k) hz, Finset.prod_range_succ]

private lemma norm_bcfZeroExtend_blaschkeSeqPartialProd_of_mem (lam : ℕ → ℂ)
    (hlam : ∀ n, lam n ∈ Metric.ball (0 : ℂ) 1) (n : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖bcfZeroExtend (blaschkeSeqPartialProd lam hlam n).1 z‖ =
      ∏ k ∈ Finset.range n, TauCeti.pseudoHyperbolicExpr z (lam k) := by
  rw [bcfZeroExtend_blaschkeSeqPartialProd_of_mem lam hlam n hz, norm_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, norm_div, norm_sub_rev, Complex.star_def]

/-- **Line 524** of `main.tex`: if $(\lambda_n)$ is a non-Blaschke sequence in $\mathbb{D}$
($\sum_n (1 - |\lambda_n|) = \infty$), then $B_n(z) \to 0$ pointwise on $\mathbb{D}$. -/
theorem tendsto_blaschkeSeqPartialProd_zero {lam : ℕ → ℂ}
    {hlam : ∀ n, lam n ∈ Metric.ball (0 : ℂ) 1}
    (hdiv : ¬ Summable (fun n ↦ 1 - ‖lam n‖)) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Tendsto (fun n ↦ bcfZeroExtend (blaschkeSeqPartialProd lam hlam n).1 z)
        atTop (𝓝 0) := by
  intro z hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let c : ℝ := (1 - ‖z‖ ^ 2) / 8
  have hc_pos : 0 < c := div_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz1) (by norm_num)
  have hfactor : ∀ k : ℕ, TauCeti.pseudoHyperbolicExpr z (lam k) ≤
      Real.exp (-c * (1 - ‖lam k‖)) := fun k ↦ by
    have hzk : ‖lam k‖ < 1 := mem_ball_zero_iff.mp (hlam k)
    have hden_pos : 0 < ‖1 - star (lam k) * z‖ := by
      simpa [Complex.star_def] using
        TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz1.le hzk
    have hden_le : ‖1 - star (lam k) * z‖ ≤ 2 :=
      (norm_sub_le 1 _).trans (by
        rw [norm_one, norm_mul, norm_star]
        linarith [mul_le_mul hzk.le hz1.le (norm_nonneg z) zero_le_one])
    let r : ℝ := TauCeti.pseudoHyperbolicExpr z (lam k)
    have hsq_eq : 1 - r ^ 2 = ((1 - ‖z‖ ^ 2) * (1 - ‖lam k‖ ^ 2)) /
        ‖1 - star (lam k) * z‖ ^ 2 := by
      dsimp only [r]
      have hden_pos' : ‖(1 : ℂ) - (starRingEnd ℂ) (lam k) * z‖ ≠ 0 := by
        simpa [Complex.star_def] using hden_pos.ne'
      rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, div_pow,
        one_sub_div (pow_ne_zero 2 hden_pos'),
        TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub z (lam k), Complex.star_def]
    have hr_lt : r < 1 := TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hz1 hzk
    have h1_le : 1 - ‖lam k‖ ≤ 1 - ‖lam k‖ ^ 2 := by nlinarith [norm_nonneg (lam k)]
    have hz_sq_nn : 0 ≤ 1 - ‖z‖ ^ 2 := (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz1).le
    have hsq_ge : 2 * c * (1 - ‖lam k‖) ≤ 1 - r ^ 2 := by
      rw [hsq_eq, le_div_iff₀ (pow_pos hden_pos 2)]
      have h1 : (2 * c * (1 - ‖lam k‖)) * ‖1 - star (lam k) * z‖ ^ 2 ≤
          (2 * c * (1 - ‖lam k‖)) * 4 :=
        mul_le_mul_of_nonneg_left (by nlinarith)
          (mul_nonneg (by positivity) (sub_nonneg.mpr hzk.le))
      have h2 : (2 * c * (1 - ‖lam k‖)) * 4 = (1 - ‖z‖ ^ 2) * (1 - ‖lam k‖) := by
        dsimp [c]; ring
      linarith [mul_le_mul_of_nonneg_left h1_le hz_sq_nn]
    have h1_sub : c * (1 - ‖lam k‖) ≤ 1 - r := by
      nlinarith [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring, sub_nonneg.mpr hr_lt.le]
    linarith [Real.add_one_le_exp (-c * (1 - ‖lam k‖))]
  have hsum_top : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, (1 - ‖lam k‖)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    by_contra! hbd
    have hle : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 - ‖lam k‖) ≤ M := fun n ↦ by
      obtain ⟨m, hm_ge, hm_lt⟩ := hbd n
      have hsub : ∑ k ∈ Finset.range n, (1 - ‖lam k‖) ≤
          ∑ k ∈ Finset.range m, (1 - ‖lam k‖) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm_ge)
          fun k _ _ ↦ sub_nonneg.mpr (mem_ball_zero_iff.mp (hlam k)).le
      exact hsub.trans hm_lt.le
    exact hdiv (summable_of_sum_range_le
      (fun k ↦ sub_nonneg.mpr (mem_ball_zero_iff.mp (hlam k)).le) hle)
  have hexp_lim : Tendsto (fun n : ℕ ↦
      Real.exp (-c * ∑ k ∈ Finset.range n, (1 - ‖lam k‖))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc_pos) hsum_top)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hexp_lim
  rw [norm_bcfZeroExtend_blaschkeSeqPartialProd_of_mem lam hlam n hz]
  calc ∏ k ∈ Finset.range n, TauCeti.pseudoHyperbolicExpr z (lam k)
      ≤ ∏ k ∈ Finset.range n, Real.exp (-c * (1 - ‖lam k‖)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
          fun k _ ↦ hfactor k
    _ = Real.exp (∑ k ∈ Finset.range n, (-c * (1 - ‖lam k‖))) := (Real.exp_sum _ _).symm
    _ = Real.exp (-c * ∑ k ∈ Finset.range n, (1 - ‖lam k‖)) := by
        rw [← Finset.mul_sum]

/-- **Equation `(E:dec-f-ortho1)`** (`main.tex`, line 532): orthogonal Takenaka–Malmquist
expansion in $H^2(\mathbb{D})$ for a non-Blaschke sequence $(\lambda_n)$. -/
theorem hardy_dec_ortho_nonBlaschke {lam : ℕ → ℂ} {hlam : ∀ n, lam n ∈ Metric.ball (0 : ℂ) 1}
    (hdiv : ¬ Summable (fun n ↦ 1 - ‖lam n‖)) (f : DiskHardySpace 2) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      ((1 - (‖lam n‖ : ℂ) ^ 2) *
        hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam n) f (lam n)) •
        hardyMulOp 2 (blaschkeSeqPartialProd lam hlam n) (cauchyKernel 2 (lam n) (hlam n)))
      atTop (𝓝 f) := by
  have hconv := hardy_conv_one 2 (by norm_num)
    (fun k ↦ paperBlaschkeFactor (lam k) (hlam k))
    (fun k ↦ norm_paperBlaschkeFactor_le_one (lam k) (hlam k))
    (tendsto_blaschkeSeqPartialProd_zero hdiv) f
  refine hconv.congr fun N ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← blaschkeSeqPartialProd_def, hardyQ_paperBlaschkeFactor, map_smul]

private lemma coeFn_toHardyMultiplierLp_blaschkeSeqPartialProd
    (lam : ℕ → ℂ) (hlam : ∀ n, lam n ∈ Metric.ball (0 : ℂ) 1) (n : ℕ) :
    (HInftyBanachAlg.toHardyMultiplierLp (blaschkeSeqPartialProd lam hlam n) :
        AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      ((((-1 : ℂ) ^ n) •
          TauCeti.finiteBlaschkeLp (fun j : Fin n ↦ ⟨lam j.1, hlam j.1⟩) :
          Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
        AddCircle (1 : ℝ) → ℂ) := by
  induction n with
  | zero =>
    rw [blaschkeSeqPartialProd_zero, map_one, pow_zero, one_smul, TauCeti.finiteBlaschkeLp_zero]
    have h1 : ((1 : Lp ℂ ∞ unitCircleMeasure) : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
        fun _ ↦ (1 : ℂ) := Lp.coeFn_one
    have h2 : ((1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
        AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure] fun _ ↦ (1 : ℂ) := by
      rw [unitCircleMeasure_def]; exact Lp.coeFn_one
    exact h1.trans h2.symm
  | succ k ih =>
    rw [blaschkeSeqPartialProd_succ, map_mul]
    let pref : Fin k → Metric.ball (0 : ℂ) 1 := fun j ↦ ⟨lam j.1, hlam j.1⟩
    let full : Fin (k + 1) → Metric.ball (0 : ℂ) 1 := fun j ↦ ⟨lam j.1, hlam j.1⟩
    have hsnoc : full = Fin.snoc pref ⟨lam k, hlam k⟩ := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [full, Fin.snoc_last]
      · simp [full, pref, Fin.snoc_castSucc]
    change _ =ᵐ[unitCircleMeasure] ((((-1 : ℂ) ^ (k + 1)) • TauCeti.finiteBlaschkeLp full :
      Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) : AddCircle (1 : ℝ) → ℂ)
    rw [hsnoc, TauCeti.finiteBlaschkeLp_snoc]
    have hmul_lhs := Lp.coeFn_mul
      (HInftyBanachAlg.toHardyMultiplierLp (blaschkeSeqPartialProd lam hlam k))
      (HInftyBanachAlg.toHardyMultiplierLp (paperBlaschkeFactor (lam k) (hlam k)))
    have hmul_rhs :
        ((((-1 : ℂ) ^ (k + 1)) • (TauCeti.finiteBlaschkeLp pref *
            TauCeti.blaschkeFactorLp ⟨lam k, hlam k⟩) :
            Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
          AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
          fun θ ↦ ((((-1 : ℂ) ^ k) • TauCeti.finiteBlaschkeLp pref :
            Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) : AddCircle (1 : ℝ) → ℂ) θ *
            ((-TauCeti.blaschkeFactorLp ⟨lam k, hlam k⟩ :
              Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) : AddCircle (1 : ℝ) → ℂ) θ := by
      rw [unitCircleMeasure_def]
      filter_upwards [Lp.coeFn_smul ((-1 : ℂ) ^ (k + 1))
          (TauCeti.finiteBlaschkeLp pref * TauCeti.blaschkeFactorLp ⟨lam k, hlam k⟩),
        Lp.coeFn_mul (TauCeti.finiteBlaschkeLp pref) (TauCeti.blaschkeFactorLp ⟨lam k, hlam k⟩),
        Lp.coeFn_smul ((-1 : ℂ) ^ k) (TauCeti.finiteBlaschkeLp pref),
        Lp.coeFn_neg (TauCeti.blaschkeFactorLp ⟨lam k, hlam k⟩)] with θ ha hm hb hc
      rw [ha, Pi.smul_apply, hm, Pi.mul_apply, hb, Pi.smul_apply, hc, Pi.neg_apply,
        smul_eq_mul, smul_eq_mul, pow_succ]
      ring
    filter_upwards [hmul_lhs, ih, coeFn_toHardyMultiplierLp_paperBlaschkeFactor (lam k) (hlam k),
      hmul_rhs] with θ hL hIH hF hR
    rw [hL, Pi.mul_apply, hIH, hF, hR]

private lemma toHardySpace_takenaka_eq {N : ℕ}
    (lam : ℕ → ℂ) (hlam : ∀ n, lam n ∈ Metric.ball (0 : ℂ) 1) (k : Fin N) :
    (Real.sqrt (1 - ‖lam k.1‖ ^ 2) : ℂ) •
        toHardySpace (hardyMulOp 2 (blaschkeSeqPartialProd lam hlam k.1)
          (cauchyKernel 2 (lam k.1) (hlam k.1))) =
      ((-1 : ℂ) ^ k.1) •
        TauCeti.takenakaMalmquist (fun j : Fin N ↦ ⟨lam j.1, hlam j.1⟩) k := by
  let a : Fin N → Metric.ball (0 : ℂ) 1 := fun j ↦ ⟨lam j.1, hlam j.1⟩
  let prefix_a : Fin k.1 → Metric.ball (0 : ℂ) 1 := fun j ↦ ⟨lam j.1, hlam j.1⟩
  have hpref : (fun j : Fin k.1 ↦ a (Fin.castLE k.isLt.le j)) = prefix_a := rfl
  rw [TauCeti.takenakaMalmquist_def, hpref, ← hardyAnalyticToeplitz_eq_hardyMulOp 2 (by norm_num),
    hardyAnalyticToeplitz_eq_toeplitz 2 (by norm_num),
    toHardySpace_toeplitz _ _ (coeFn_toHardyMultiplierLp_blaschkeSeqPartialProd lam hlam k.1),
    map_smul, _root_.smul_apply, smul_comm,
    ← map_smul (TauCeti.toeplitz (TauCeti.finiteBlaschkeLp prefix_a)),
    toHardySpace_cauchyKernel (hlam k.1)]
  exact congrArg
    (fun x ↦ ((-1 : ℂ) ^ k.1) • TauCeti.toeplitz (TauCeti.finiteBlaschkeLp prefix_a) x)
    (TauCeti.HardySpace.normalize_reproducingKernel (w := ⟨lam k.1, hlam k.1⟩)).symm

/-- **Line 536** of `main.tex`: the Takenaka–Malmquist system
`(1 - |\lambda_n|^2)^{1/2} B_n k_{\lambda_n}` is an orthonormal family in `TauCeti.HardySpace`
for every sequence `(lam n)` in $\mathbb{D}$. -/
theorem takenakaMalmquist_orthonormal {lam : ℕ → ℂ} (hlam : ∀ n, lam n ∈ Metric.ball (0 : ℂ) 1) :
    Orthonormal ℂ (fun n : ℕ ↦
      (Real.sqrt (1 - ‖lam n‖ ^ 2) : ℂ) •
        toHardySpace (hardyMulOp 2 (blaschkeSeqPartialProd lam hlam n)
          (cauchyKernel 2 (lam n) (hlam n)))) := by
  rw [orthonormal_iff_ite]
  intro i j
  let N := max i j + 1
  have hi : i < N := Nat.lt_succ_of_le (le_max_left i j)
  have hj : j < N := Nat.lt_succ_of_le (le_max_right i j)
  let ki : Fin N := ⟨i, hi⟩
  let kj : Fin N := ⟨j, hj⟩
  rw [toHardySpace_takenaka_eq lam hlam ki, toHardySpace_takenaka_eq lam hlam kj,
    inner_smul_left, inner_smul_right]
  have horth := orthonormal_iff_ite.mp
    (TauCeti.orthonormal_takenakaMalmquist (fun m : Fin N ↦ ⟨lam m.1, hlam m.1⟩)) ki kj
  rw [horth]
  by_cases hij : i = j
  · subst hij
    have hki : ki = kj := rfl
    simp [hki, ← mul_pow, mul_neg, one_pow]
  · have hne : ki ≠ kj := fun h ↦ hij (congrArg Fin.val h)
    simp [hij, hne]

private lemma satisfiesHardyBound_of_differentiableOn_closedBall {F : ℂ → ℂ}
    (hF : ContinuousOn F (Metric.closedBall (0 : ℂ) 1)) :
    SatisfiesHardyBound 2 F := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hF
  refine ⟨max M 0 ^ 2, fun r hr ↦ ?_⟩
  rw [radialMean_def]
  have hcont : Continuous fun θ : AddCircle (1 : ℝ) ↦
      ‖F ((r : ℂ) * circleChar θ)‖ ^ (2 : ℝ) := by
    refine Continuous.rpow_const (Continuous.norm ?_) fun _ ↦ Or.inr (by norm_num)
    exact hF.comp_continuous (continuous_const.mul continuous_circleChar) fun θ ↦ by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
        norm_circleChar, mul_one]
      exact hr.2.le
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  calc ∫ θ : AddCircle (1 : ℝ), ‖F ((r : ℂ) * circleChar θ)‖ ^ (2 : ℝ) ∂unitCircleMeasure
      ≤ ∫ _ : AddCircle (1 : ℝ), max M 0 ^ 2 ∂unitCircleMeasure :=
        integral_mono (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (integrable_const _) fun θ ↦ by
            have hz : (r : ℂ) * circleChar θ ∈ Metric.closedBall (0 : ℂ) 1 := by
              rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hr.1, norm_circleChar, mul_one]
              exact hr.2.le
            rw [Real.rpow_two]
            exact pow_le_pow_left₀ (norm_nonneg _) ((hM _ hz).trans (le_max_left _ _)) 2
    _ = max M 0 ^ 2 := by simp [MeasureTheory.probReal_univ]

/-- Restrict an entire function `F : ℂ → ℂ` to `DiskHardySpace 2`. -/
def entireToDiskHardyTwo (F : ℂ → ℂ) (hF : Differentiable ℂ F) : DiskHardySpace 2 :=
  mkOfDifferentiableOn F hF.differentiableOn
    (satisfiesHardyBound_of_differentiableOn_closedBall hF.continuous.continuousOn)

/-- Pointwise evaluation of `entireToDiskHardyTwo F hF` inside `Metric.ball (0 : ℂ) 1`. -/
@[simp]
theorem entireToDiskHardyTwo_apply_of_mem (F : ℂ → ℂ) (hF : Differentiable ℂ F) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    entireToDiskHardyTwo F hF z = F z :=
  mkOfDifferentiableOn_apply_of_mem hF.differentiableOn _ hz

private lemma paperBlaschke_telescoping_identity (lam : ℕ → ℂ)
    (hlam : ∀ n, lam n ∈ Metric.ball (0 : ℂ) 1) (f : DiskHardySpace 2) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1),
      ((1 - (‖lam n‖ : ℂ) ^ 2) *
        hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam n) f (lam n)) •
        hardyMulOp 2 (blaschkeSeqPartialProd lam hlam n) (cauchyKernel 2 (lam n) (hlam n))) =
      (f (lam 0) • monomial 2 0 +
        ∑ n ∈ Finset.range N,
          (hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam (n + 1)) f
              (lam (n + 1)) -
            star (lam n) *
              hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam n) f
                (lam n)) •
            hardyMulOp 2 (blaschkeSeqPartialProd lam hlam (n + 1)) (monomial 2 0)) -
      (star (lam N) *
        hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam N) f (lam N)) •
        hardyMulOp 2 (blaschkeSeqPartialProd lam hlam (N + 1)) (monomial 2 0) := by
  let B := blaschkeSeqPartialProd lam hlam
  let c : ℕ → ℂ := fun n ↦ hardyCoAnalyticToeplitz 2 (by norm_num) (B n) f (lam n)
  let u : ℕ → DiskHardySpace 2 := fun n ↦ hardyMulOp 2 (B n) (monomial 2 0)
  have hu0 : u 0 = monomial 2 0 := by
    dsimp [u, B]; rw [blaschkeSeqPartialProd_zero, hardyMulOp_one_apply]
  have hc0 : c 0 = f (lam 0) := by
    dsimp [c, B]; rw [blaschkeSeqPartialProd_zero, hardyCoAnalyticToeplitz_one_apply]
  have hterm : ∀ n : ℕ,
      ((1 - (‖lam n‖ : ℂ) ^ 2) * c n) • hardyMulOp 2 (B n) (cauchyKernel 2 (lam n) (hlam n)) =
        c n • u n - (star (lam n) * c n) • u (n + 1) := fun n ↦ by
    have hlin := congrArg (hardyMulOp 2 (B n)) (paperBlaschke_cauchyKernel_linear (lam n) (hlam n))
    rw [map_add, map_smul, map_smul, ← hardyMulOp_mul_apply, ← blaschkeSeqPartialProd_succ] at hlin
    have hker : (1 - (‖lam n‖ : ℂ) ^ 2) • hardyMulOp 2 (B n) (cauchyKernel 2 (lam n) (hlam n)) =
        u n - star (lam n) • u (n + 1) := by
      dsimp only [u, B]
      exact eq_sub_of_add_eq hlin
    rw [mul_comm, ← smul_smul, hker, smul_sub, smul_smul, mul_comm (c n)]
  change (∑ n ∈ Finset.range (N + 1),
      ((1 - (‖lam n‖ : ℂ) ^ 2) * c n) • hardyMulOp 2 (B n) (cauchyKernel 2 (lam n) (hlam n))) =
    (f (lam 0) • monomial 2 0 +
      ∑ n ∈ Finset.range N, (c (n + 1) - star (lam n) * c n) • u (n + 1)) -
    (star (lam N) * c N) • u (N + 1)
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_range_succ' (fun n ↦ c n • u n),
    Finset.sum_range_succ (fun n ↦ (star (lam n) * c n) • u (n + 1)), sub_smul,
    Finset.sum_sub_distrib, hu0, hc0]
  abel

private lemma norm_deriv_le_four_on_closedBall_half
    {b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} (hb : ‖b‖ ≤ 1)
    {u : ℂ} (hu : u ∈ Metric.closedBall (0 : ℂ) (1 / 2)) :
    ‖deriv (bcfZeroExtend b.1) u‖ ≤ 4 := by
  have hu_le : ‖u‖ ≤ 1 / 2 := mem_closedBall_zero_iff.mp hu
  have hsub : Metric.closedBall u (1 / 4) ⊆ Metric.ball (0 : ℂ) 1 := fun ζ hζ ↦ by
    rw [mem_ball_zero_iff]
    calc ‖ζ‖ = ‖(ζ - u) + u‖ := by ring_nf
      _ ≤ ‖ζ - u‖ + ‖u‖ := norm_add_le _ _
      _ ≤ 1 / 4 + 1 / 2 := add_le_add (mem_closedBall_iff_norm.mp hζ) hu_le
      _ < 1 := by norm_num
  have hdiff : DifferentiableOn ℂ (bcfZeroExtend b.1) (Metric.closedBall u (1 / 4)) :=
    (isBoundedHolomorphicOn_bcfZeroExtend b).differentiableOn.mono hsub
  have hci := hdiff.circleIntegral_one_div_sub_pow_smul 1
    (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))
  rw [Nat.factorial_one, Nat.cast_one, div_one, iteratedDeriv_one] at hci
  have hbound : ∀ z ∈ Metric.sphere u (1 / 4),
      ‖(1 / (z - u) ^ (1 + 1)) • bcfZeroExtend b.1 z‖ ≤ (1 / 4 : ℝ)⁻¹ ^ (1 + 1) * 1 := fun z hz ↦ by
    have hzr : ‖z - u‖ = 1 / 4 := mem_sphere_iff_norm.mp hz
    rw [smul_eq_mul, norm_mul, one_div, norm_inv, norm_pow, hzr, ← inv_pow]
    exact mul_le_mul_of_nonneg_left ((norm_bcfZeroExtend_le_norm b z).trans hb) (by positivity)
  have hci_norm := circleIntegral.norm_integral_le_of_norm_le_const (by norm_num : (0 : ℝ) ≤ 1 / 4)
    hbound
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hderiv_eq : deriv (bcfZeroExtend b.1) u =
      (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(u, (1 / 4 : ℝ)), (1 / (z - u) ^ (1 + 1)) •
        bcfZeroExtend b.1 z := by
    rw [hci, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ h2piI, one_mul]
  rw [hderiv_eq, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  calc (2 * Real.pi)⁻¹ * ‖∮ z in C(u, (1 / 4 : ℝ)),
          (1 / (z - u) ^ (1 + 1)) • bcfZeroExtend b.1 z‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (1 / 4) * ((1 / 4 : ℝ)⁻¹ ^ (1 + 1) * 1)) :=
        mul_le_mul_of_nonneg_left hci_norm (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = 4 := by field_simp [Real.two_pi_pos.ne']

private lemma tendsto_uniform_closedBall_half_zero {lam : ℕ → ℂ}
    {hlam : ∀ n, lam n ∈ Metric.ball (0 : ℂ) 1}
    (hdiv : ¬ Summable (fun n ↦ 1 - ‖lam n‖)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 2),
      ‖bcfZeroExtend (blaschkeSeqPartialProd lam hlam N).1 z‖ ≤ δ := by
  obtain ⟨t, ht_sub, hcov⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).elim_nhds_subcover
    (fun z ↦ Metric.ball z (δ / 8)) (fun z _ ↦ Metric.ball_mem_nhds z (by positivity))
  have hpt : ∀ z ∈ t, Tendsto
      (fun N ↦ ‖bcfZeroExtend (blaschkeSeqPartialProd lam hlam N).1 z‖) atTop (𝓝 0) := by
    intro z hz
    have hz1 : z ∈ Metric.ball (0 : ℂ) 1 :=
      closedBall_subset_ball (by norm_num) (ht_sub z hz)
    simpa only [norm_zero] using (tendsto_blaschkeSeqPartialProd_zero hdiv z hz1).norm
  have hev : ∀ᶠ N : ℕ in atTop, ∀ z ∈ t,
      ‖bcfZeroExtend (blaschkeSeqPartialProd lam hlam N).1 z‖ < δ / 2 := by
    suffices h : ∀ s : Finset ℂ,
        (∀ z ∈ s, Tendsto (fun N ↦ ‖bcfZeroExtend (blaschkeSeqPartialProd lam hlam N).1 z‖)
          atTop (𝓝 0)) →
        ∀ᶠ N : ℕ in atTop, ∀ z ∈ s,
          ‖bcfZeroExtend (blaschkeSeqPartialProd lam hlam N).1 z‖ < δ / 2 from h t hpt
    intro s hs
    induction s using Finset.induction with
    | empty => exact Eventually.of_forall fun _ _ hmem ↦ by simp at hmem
    | @insert a u _ ih =>
      filter_upwards [(hs a (Finset.mem_insert_self a u)).eventually (gt_mem_nhds (half_pos hδ)),
        ih (fun z hz ↦ hs z (Finset.mem_insert_of_mem hz))] with N ha hu z hmem
      rcases Finset.mem_insert.mp hmem with rfl | hzu
      · exact ha
      · exact hu z hzu
  refine hev.mono fun N hN z hz ↦ ?_
  have hz_cov : z ∈ ⋃ w ∈ t, Metric.ball w (δ / 8) := hcov hz
  rw [Set.mem_iUnion₂] at hz_cov
  obtain ⟨w, hwt, hzw⟩ := hz_cov
  have hdiff : ∀ x ∈ Metric.closedBall (0 : ℂ) (1 / 2),
      DifferentiableAt ℂ (bcfZeroExtend (blaschkeSeqPartialProd lam hlam N).1) x := fun x hx ↦
    (isBoundedHolomorphicOn_bcfZeroExtend _).differentiableOn.differentiableAt
      (Metric.isOpen_ball.mem_nhds (closedBall_subset_ball (by norm_num) hx))
  have hbound : ∀ x ∈ Metric.closedBall (0 : ℂ) (1 / 2),
      ‖deriv (bcfZeroExtend (blaschkeSeqPartialProd lam hlam N).1) x‖ ≤ 4 := fun x hx ↦
    norm_deriv_le_four_on_closedBall_half (norm_blaschkeSeqPartialProd_le_one lam hlam N) hx
  have hlip := (convex_closedBall (0 : ℂ) (1 / 2)).norm_image_sub_le_of_norm_deriv_le hdiff
    hbound (ht_sub w hwt) hz
  rw [Metric.mem_ball, dist_eq_norm] at hzw
  calc ‖bcfZeroExtend (blaschkeSeqPartialProd lam hlam N).1 z‖
      ≤ ‖bcfZeroExtend (blaschkeSeqPartialProd lam hlam N).1 z -
            bcfZeroExtend (blaschkeSeqPartialProd lam hlam N).1 w‖ +
          ‖bcfZeroExtend (blaschkeSeqPartialProd lam hlam N).1 w‖ := norm_le_norm_sub_add _ _
    _ ≤ 4 * ‖z - w‖ + ‖bcfZeroExtend (blaschkeSeqPartialProd lam hlam N).1 w‖ :=
        add_le_add hlip le_rfl
    _ ≤ 4 * (δ / 8) + δ / 2 := add_le_add (by linarith) (hN w hwt).le
    _ = δ := by ring

private lemma norm_taylorCoeff_mul_cauchyKernel_le
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hbδ : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 2), ‖bcfZeroExtend b.1 z‖ ≤ δ)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) (k : ℕ) :
    ‖taylorCoeffCLM 2 k (hardyMulOp 2 b (cauchyKernel 2 w hw))‖ ≤ (2 : ℝ) ^ (k + 1) * δ := by
  let g := hardyMulOp 2 b (cauchyKernel 2 w hw)
  have hdiff : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) (1 / 2)) :=
    g.differentiableOn.mono (closedBall_subset_ball (by norm_num))
  have hci := hdiff.circleIntegral_one_div_sub_pow_smul k
    (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
  have hbound : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / 2),
      ‖(1 / (z - 0) ^ (k + 1)) • g z‖ ≤ (2 : ℝ) ^ (k + 1) * (2 * δ) := fun z hz ↦ by
    have hzr : ‖z‖ = 1 / 2 := mem_sphere_zero_iff_norm.mp hz
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hzr]; norm_num
    have hz_cl : z ∈ Metric.closedBall (0 : ℂ) (1 / 2) := mem_closedBall_zero_iff.mpr hzr.le
    have hden_ge : 1 / 2 ≤ ‖1 - star w * z‖ := by
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      have htri := norm_sub_norm_le (1 : ℂ) (star w * z)
      rw [norm_one, norm_mul, norm_star, hzr] at htri
      linarith
    have hg_le : ‖g z‖ ≤ 2 * δ := by
      change ‖hardyMulOp 2 b (cauchyKernel 2 w hw) z‖ ≤ 2 * δ
      rw [hardyMulOp_apply_of_mem 2 b _ hz_ball, cauchyKernel_apply_of_mem 2 hw hz_ball,
        norm_mul, norm_inv]
      calc ‖bcfZeroExtend b.1 z‖ * ‖1 - star w * z‖⁻¹
          ≤ δ * (1 / 2 : ℝ)⁻¹ :=
            mul_le_mul (hbδ z hz_cl) (inv_anti₀ (by norm_num) hden_ge)
              (inv_nonneg.mpr (norm_nonneg _)) hδ0
        _ = 2 * δ := by ring
    rw [smul_eq_mul, norm_mul, one_div, sub_zero, norm_inv, norm_pow, hzr,
      show ((1 / 2 : ℝ) ^ (k + 1))⁻¹ = (2 : ℝ) ^ (k + 1) by rw [one_div, inv_pow, inv_inv]]
    exact mul_le_mul_of_nonneg_left hg_le (by positivity)
  have hci_norm := circleIntegral.norm_integral_le_of_norm_le_const (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hbound
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hfac : taylorCoeffCLM 2 k g =
      (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(0, (1 / 2 : ℝ)), (1 / (z - 0) ^ (k + 1)) • g z := by
    rw [taylorCoeffCLM_eq_iteratedDeriv]
    have hci' : ∮ z in C(0, (1 / 2 : ℝ)), (1 / (z - 0) ^ (k + 1)) • g z =
        ((2 * (Real.pi : ℂ) * Complex.I) / (k.factorial : ℂ)) * iteratedDeriv k g 0 := by
      simpa [smul_eq_mul] using hci
    rw [hci']
    field_simp [h2piI]
  rw [hfac, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  calc (2 * Real.pi)⁻¹ * ‖∮ z in C(0, (1 / 2 : ℝ)), (1 / (z - 0) ^ (k + 1)) • g z‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (1 / 2) * ((2 : ℝ) ^ (k + 1) * (2 * δ))) :=
        mul_le_mul_of_nonneg_left hci_norm (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = (2 : ℝ) ^ (k + 1) * δ := by field_simp [Real.two_pi_pos.ne']

private lemma norm_taylorCoeff_entire_le {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {M : ℝ} (hM : ∀ z ∈ Metric.closedBall (0 : ℂ) 4, ‖F z‖ ≤ M) (k : ℕ) :
    ‖taylorCoeffCLM 2 k (entireToDiskHardyTwo F hF)‖ ≤ M * (4 : ℝ)⁻¹ ^ k := by
  let f := entireToDiskHardyTwo F hF
  have hev : (f : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] F := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
    exact entireToDiskHardyTwo_apply_of_mem F hF hz
  have hdiff : DifferentiableOn ℂ F (Metric.closedBall (0 : ℂ) 4) := hF.differentiableOn
  have hci := hdiff.circleIntegral_one_div_sub_pow_smul k
    (mem_ball_self (by norm_num : (0 : ℝ) < 4))
  have hbound : ∀ z ∈ Metric.sphere (0 : ℂ) 4,
      ‖(1 / (z - 0) ^ (k + 1)) • F z‖ ≤ (4 : ℝ)⁻¹ ^ (k + 1) * M := fun z hz ↦ by
    have hzr : ‖z‖ = 4 := mem_sphere_zero_iff_norm.mp hz
    rw [smul_eq_mul, norm_mul, one_div, sub_zero, norm_inv, norm_pow, hzr, ← inv_pow]
    exact mul_le_mul_of_nonneg_left (hM z (mem_closedBall_zero_iff.mpr hzr.le)) (by positivity)
  have hci_norm := circleIntegral.norm_integral_le_of_norm_le_const (by norm_num : (0 : ℝ) ≤ 4)
    hbound
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hfac : taylorCoeffCLM 2 k f =
      (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(0, (4 : ℝ)), (1 / (z - 0) ^ (k + 1)) • F z := by
    rw [taylorCoeffCLM_eq_iteratedDeriv, hev.iteratedDeriv_eq k]
    have hci' : ∮ z in C(0, (4 : ℝ)), (1 / (z - 0) ^ (k + 1)) • F z =
        ((2 * (Real.pi : ℂ) * Complex.I) / (k.factorial : ℂ)) * iteratedDeriv k F 0 := by
      simpa [smul_eq_mul] using hci
    rw [hci']
    field_simp [h2piI]
  rw [hfac, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  calc (2 * Real.pi)⁻¹ * ‖∮ z in C(0, (4 : ℝ)), (1 / (z - 0) ^ (k + 1)) • F z‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * 4 * ((4 : ℝ)⁻¹ ^ (k + 1) * M)) :=
        mul_le_mul_of_nonneg_left hci_norm (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = M * (4 : ℝ)⁻¹ ^ k := by rw [pow_succ]; field_simp [Real.two_pi_pos.ne']

private lemma toHardySpace_repr_eq_taylorCoeffCLM (u : DiskHardySpace 2) (k : ℕ) :
    TauCeti.hardyBasis.repr (toHardySpace u) k = taylorCoeffCLM 2 k u := by
  have hrep := (TauCeti.hardyBasis.hasSum_repr (toHardySpace u)).map
    toHardySpace.symm.toContinuousLinearEquiv.toContinuousLinearMap
    toHardySpace.symm.continuous
  have heq : toHardySpace.symm.toContinuousLinearEquiv.toContinuousLinearMap
      (toHardySpace u) = u :=
    toHardySpace.symm_apply_apply u
  rw [heq] at hrep
  have hmap := hrep.map (taylorCoeffCLM 2 k) (taylorCoeffCLM 2 k).continuous
  have hmap' : HasSum
      (fun m : ℕ ↦ if m = k then TauCeti.hardyBasis.repr (toHardySpace u) k else 0)
      (taylorCoeffCLM 2 k u) := by
    refine hmap.congr_fun fun m ↦ ?_
    dsimp only [Function.comp_apply]
    change _ = taylorCoeffCLM 2 k (toHardySpace.symm
      (TauCeti.hardyBasis.repr (toHardySpace u) m • TauCeti.hardyBasis m))
    rw [map_smul, map_smul, smul_eq_mul,
      toHardySpace.symm_apply_eq.mpr (toHardySpace_monomial m).symm, taylorCoeffCLM_monomial]
    by_cases hmk : m = k
    · subst hmk; simp
    · simp [hmk, Ne.symm hmk]
  exact (hmap'.unique (hasSum_ite_eq k _)).symm

private lemma norm_hardyCoAnalyticToeplitz_entire_le {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ z ∈ Metric.closedBall (0 : ℂ) 4, ‖F z‖ ≤ M)
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hbδ : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 2), ‖bcfZeroExtend b.1 z‖ ≤ δ)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ‖hardyCoAnalyticToeplitz 2 (by norm_num) b (entireToDiskHardyTwo F hF) w‖ ≤ 4 * M * δ := by
  let f := entireToDiskHardyTwo F hF
  let g := hardyMulOp 2 b (cauchyKernel 2 w hw)
  rw [eval_hardyCoAnalyticToeplitz_two b f hw]
  have hsum : HasSum (fun k : ℕ ↦
      taylorCoeffCLM 2 k f * ⟪toHardySpace g, TauCeti.hardyBasis k⟫_ℂ)
      ⟪toHardySpace g, toHardySpace f⟫_ℂ := by
    have hf_rep := TauCeti.hardyBasis.hasSum_repr (toHardySpace f)
    have hmap := hf_rep.map (innerSL ℂ (toHardySpace g)) (innerSL ℂ (toHardySpace g)).continuous
    refine hmap.congr_fun fun k ↦ ?_
    dsimp only [Function.comp_apply]
    rw [map_smul, innerSL_apply_apply, smul_eq_mul, toHardySpace_repr_eq_taylorCoeffCLM]
  have hinner_g : ∀ k : ℕ, ⟪toHardySpace g, TauCeti.hardyBasis k⟫_ℂ =
      star (taylorCoeffCLM 2 k g) := fun k ↦ by
    rw [← inner_conj_symm, ← TauCeti.hardyBasis.repr_apply_apply,
      toHardySpace_repr_eq_taylorCoeffCLM]
    rfl
  have hterm_le : ∀ k : ℕ,
      ‖taylorCoeffCLM 2 k f * ⟪toHardySpace g, TauCeti.hardyBasis k⟫_ℂ‖ ≤
        (2 * M * δ) * (1 / 2 : ℝ) ^ k := fun k ↦ by
    rw [hinner_g k, norm_mul, norm_star]
    calc ‖taylorCoeffCLM 2 k f‖ * ‖taylorCoeffCLM 2 k g‖
        ≤ (M * (4 : ℝ)⁻¹ ^ k) * ((2 : ℝ) ^ (k + 1) * δ) :=
          mul_le_mul (norm_taylorCoeff_entire_le hF hM k)
            (norm_taylorCoeff_mul_cauchyKernel_le b hδ0 hbδ hw k) (norm_nonneg _)
            (mul_nonneg hM0 (pow_nonneg (by norm_num) k))
      _ = (2 * M * δ) * (1 / 2 : ℝ) ^ k := by
          rw [pow_succ, show (4 : ℝ)⁻¹ ^ k = (1 / 4 : ℝ) ^ k by norm_num]
          have hpow : (1 / 4 : ℝ) ^ k * (2 : ℝ) ^ k = (1 / 2 : ℝ) ^ k := by
            rw [← mul_pow]; norm_num
          calc (M * (1 / 4 : ℝ) ^ k) * ((2 : ℝ) ^ k * 2 * δ)
              = (2 * M * δ) * ((1 / 4 : ℝ) ^ k * (2 : ℝ) ^ k) := by ring
            _ = (2 * M * δ) * (1 / 2 : ℝ) ^ k := by rw [hpow]
  have hgeo : HasSum (fun k : ℕ ↦ (2 * M * δ) * (1 / 2 : ℝ) ^ k) (4 * M * δ) := by
    have h1 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (2 * M * δ)
    exact (show (2 * M * δ) * (1 - (1 / 2 : ℝ))⁻¹ = 4 * M * δ by ring) ▸ h1
  have hsum_norm : Summable (fun k : ℕ ↦
      ‖taylorCoeffCLM 2 k f * ⟪toHardySpace g, TauCeti.hardyBasis k⟫_ℂ‖) :=
    hgeo.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  rw [← hsum.tsum_eq]
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    ((hasSum_le hterm_le hsum_norm.hasSum hgeo))

/-- **Corollary `Cor:hp-blaschke` (`E:our-B-rep`, `main.tex`, lines 505--552)**: if $(\lambda_n)$
is a non-Blaschke sequence in $\mathbb{D}$ ($\sum_n (1 - |\lambda_n|) = \infty$) and $F$ is entire,
then the Blaschke unwinding series converges in $H^2(\mathbb{D})$ to `entireToDiskHardyTwo F hF`. -/
theorem blaschke_unwinding_nonBlaschke {lam : ℕ → ℂ} {hlam : ∀ n, lam n ∈ Metric.ball (0 : ℂ) 1}
    (hdiv : ¬ Summable (fun n ↦ 1 - ‖lam n‖)) {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    Tendsto (fun N : ℕ ↦
      (F (lam 0) • monomial 2 0) +
        ∑ n ∈ Finset.range N,
          (hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam (n + 1))
              (entireToDiskHardyTwo F hF) (lam (n + 1)) -
            star (lam n) *
              hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam n)
                (entireToDiskHardyTwo F hF) (lam n)) •
            hardyMulOp 2 (blaschkeSeqPartialProd lam hlam (n + 1)) (monomial 2 0))
      atTop (𝓝 (entireToDiskHardyTwo F hF)) := by
  let f := entireToDiskHardyTwo F hF
  have hortho := (hardy_dec_ortho_nonBlaschke (hlam := hlam) hdiv f).comp (tendsto_add_atTop_nat 1)
  have htel : (fun N : ℕ ↦
      (F (lam 0) • monomial 2 0) +
        ∑ n ∈ Finset.range N,
          (hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam (n + 1)) f
              (lam (n + 1)) -
            star (lam n) *
              hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam n) f
                (lam n)) •
            hardyMulOp 2 (blaschkeSeqPartialProd lam hlam (n + 1)) (monomial 2 0)) =
      fun N : ℕ ↦
        (∑ n ∈ Finset.range (N + 1),
          ((1 - (‖lam n‖ : ℂ) ^ 2) *
            hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam n) f
              (lam n)) •
            hardyMulOp 2 (blaschkeSeqPartialProd lam hlam n) (cauchyKernel 2 (lam n) (hlam n))) +
        (star (lam N) *
          hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam N) f (lam N)) •
          hardyMulOp 2 (blaschkeSeqPartialProd lam hlam (N + 1)) (monomial 2 0) := by
    funext N
    rw [paperBlaschke_telescoping_identity lam hlam f N,
      entireToDiskHardyTwo_apply_of_mem F hF (hlam 0), sub_add_cancel]
  have hrem_zero : Tendsto (fun N : ℕ ↦
      (star (lam N) *
        hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam N) f (lam N)) •
        hardyMulOp 2 (blaschkeSeqPartialProd lam hlam (N + 1)) (monomial 2 0))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) 4).exists_bound_of_continuousOn
      hF.continuous.continuousOn
    let M : ℝ := max M₀ 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hM : ∀ z ∈ Metric.closedBall (0 : ℂ) 4, ‖F z‖ ≤ M := fun z hz ↦
      (hM₀ z hz).trans (le_max_left _ _)
    have hco_zero : Tendsto (fun N : ℕ ↦
        ‖hardyCoAnalyticToeplitz 2 (by norm_num) (blaschkeSeqPartialProd lam hlam N) f (lam N)‖)
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let δ : ℝ := ε / (8 * M)
      have hδ : 0 < δ := by positivity
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (tendsto_uniform_closedBall_half_zero hdiv hδ)
      refine ⟨N₀, fun N hN ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      have hbd := norm_hardyCoAnalyticToeplitz_entire_le hF hM_pos.le hM
        (blaschkeSeqPartialProd lam hlam N) hδ.le (hN₀ N hN) (hlam N)
      have hlt : 4 * M * δ < ε := by
        dsimp [δ]
        have : 4 * M * (ε / (8 * M)) = ε / 2 := by field_simp [hM_pos.ne']; ring
        linarith
      exact hbd.trans_lt hlt
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hco_zero
    rw [norm_smul, norm_mul, norm_star]
    have hlam_le : ‖lam N‖ ≤ 1 := (mem_ball_zero_iff.mp (hlam N)).le
    have hmul_le : ‖hardyMulOp 2 (blaschkeSeqPartialProd lam hlam (N + 1)) (monomial 2 0)‖ ≤ 1 := by
      calc ‖hardyMulOp 2 (blaschkeSeqPartialProd lam hlam (N + 1)) (monomial 2 0)‖
          ≤ ‖hardyMulOp 2 (blaschkeSeqPartialProd lam hlam (N + 1))‖ * ‖monomial 2 0‖ :=
            (hardyMulOp 2 _).le_opNorm _
        _ ≤ ‖blaschkeSeqPartialProd lam hlam (N + 1)‖ * 1 := by
            rw [norm_monomial]
            exact mul_le_mul_of_nonneg_right (norm_hardyMulOp_le 2 _) zero_le_one
        _ ≤ 1 * 1 := mul_le_mul_of_nonneg_right
            (norm_blaschkeSeqPartialProd_le_one lam hlam (N + 1)) zero_le_one
        _ = 1 := one_mul 1
    calc (‖lam N‖ * ‖hardyCoAnalyticToeplitz 2 (by norm_num)
            (blaschkeSeqPartialProd lam hlam N) f (lam N)‖) *
          ‖hardyMulOp 2 (blaschkeSeqPartialProd lam hlam (N + 1)) (monomial 2 0)‖
        ≤ (1 * ‖hardyCoAnalyticToeplitz 2 (by norm_num)
            (blaschkeSeqPartialProd lam hlam N) f (lam N)‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hlam_le (norm_nonneg _)) hmul_le
            (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))
      _ = ‖hardyCoAnalyticToeplitz 2 (by norm_num)
            (blaschkeSeqPartialProd lam hlam N) f (lam N)‖ := by ring
  rw [htel]
  have hsum := hortho.add hrem_zero
  rw [add_zero] at hsum
  exact hsum.congr fun _ ↦ rfl

end NonBlaschkeUnwinding

end

end Papers.arxiv_2310_01269
