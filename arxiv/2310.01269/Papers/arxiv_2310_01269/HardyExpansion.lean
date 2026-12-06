module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javad Mashreghi, William Verreault,
   "Nonlinear expansions in reproducing kernel Hilbert spaces", arXiv:2310.01269v1,
   https://arxiv.org/abs/2310.01269, DOI: https://doi.org/10.1007/s43670-023-00069-3. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Toeplitz

import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Nonlinear Expansions in Disc Hardy Spaces $H^p(\mathbb{D})$ ($1 < p < \infty$)

Formalizes Section 3 of Mashreghi–Verreault (`arXiv:2310.01269v1`, `main.tex:287-438`):

1. Analytic and co-analytic Toeplitz operators on `Complex.DiskHardySpace p` ($1 < p < \infty$),
   establishing the M. Riesz boundedness bound (`norm_toeplitz_op_le`), analytic multiplication
   identification (`hardyAnalyticToeplitz_eq_hardyMulOp`), co-analytic multiplicativity and
   commutativity (`hardyCoAnalyticToeplitz_comp`), and Szegő–Cauchy kernel eigenvectors
   (`hardyCoAnalyticToeplitz_cauchyKernel`).
2. Operators `hardyP` ($P_b = T_b T_{\bar b}$) and `hardyQ` ($Q_b = I - P_b$), the one-step
   identity `hardy_step0`, idempotence for inner multipliers across all $1 < p < \infty$
   (`hardyCoAnalytic_comp_hardyMulOp_of_isInnerElement`, `hardyP_idempotent_of_isInnerElement`),
   the full $H^p$ dichotomy `hardyP_idempotent_iff` ($P_b^2 = P_b \iff b = 0 \lor b$ inner)
   and `hardyQ_idempotent_iff_hardyP` for all $1 < p < \infty$ (with $H^2$ specialization
   `hardyP_two_idempotent_iff`), and the counterexample `hardyP_idempotent_counterexample` ($b = 0$)
   to the prose claim that $P_b$ and $Q_b$ are projections iff $b$ is inner.
3. Finite partial products `hardyPartialProd` and iterated finite-step expansions `hardy_step1`,
   `hardy_step2`, `hardy_step3`, and `hardy_partial_expansion`.
4. Convergence theorems `hardy_conv_one` and
   `hardy_conv_two_of_tendsto_pointwise` / `hardy_conv_two`, together with the
   non-Hilbert ($p = 3$) non-vacuity witness `hardy_conv_one_witness`.

## Main declarations

- `Papers.arxiv_2310_01269.hardyMulOp`, `Papers.arxiv_2310_01269.hardyMulOp_apply_of_mem`,
  `Papers.arxiv_2310_01269.norm_hardyMulOp_le`,
  `Papers.arxiv_2310_01269.hardyAnalyticToeplitz`,
  `Papers.arxiv_2310_01269.hardyCoAnalyticToeplitz`,
  `Papers.arxiv_2310_01269.norm_toeplitz_op_le`,
  `Papers.arxiv_2310_01269.norm_hardyCoAnalyticToeplitz_le`,
  `Papers.arxiv_2310_01269.hardyAnalyticToeplitz_eq_hardyMulOp`,
  `Papers.arxiv_2310_01269.hardyAnalyticToeplitz_apply_of_mem`,
  `Papers.arxiv_2310_01269.hardyCoAnalyticToeplitz_comp`,
  `Papers.arxiv_2310_01269.hardyCoAnalyticToeplitz_cauchyKernel`.
- `Papers.arxiv_2310_01269.hardyP`, `Papers.arxiv_2310_01269.hardyQ`,
  `Papers.arxiv_2310_01269.hardyQ_add_hardyP`, `Papers.arxiv_2310_01269.hardy_step0`,
  `Papers.arxiv_2310_01269.hardyCoAnalytic_comp_hardyMulOp_of_isInnerElement`,
  `Papers.arxiv_2310_01269.hardyP_idempotent_of_isInnerElement`,
  `Papers.arxiv_2310_01269.hardyP_idempotent_iff`,
  `Papers.arxiv_2310_01269.hardyQ_idempotent_iff_hardyP`,
  `Papers.arxiv_2310_01269.hardyP_two_idempotent_iff`,
  `Papers.arxiv_2310_01269.hardyP_idempotent_counterexample`.
- `Papers.arxiv_2310_01269.hardyPartialProd`,
  `Papers.arxiv_2310_01269.hardyPartialProd_zero`,
  `Papers.arxiv_2310_01269.hardyPartialProd_succ`,
  `Papers.arxiv_2310_01269.norm_hardyPartialProd_le_one`,
  `Papers.arxiv_2310_01269.hardy_step1`, `Papers.arxiv_2310_01269.hardy_step2`,
  `Papers.arxiv_2310_01269.hardy_partial_expansion`, `Papers.arxiv_2310_01269.hardy_step3`,
  `Papers.arxiv_2310_01269.hardy_conv_one`,
  `Papers.arxiv_2310_01269.hardy_conv_two_of_tendsto_pointwise`,
  `Papers.arxiv_2310_01269.hardy_conv_two`,
  `Papers.arxiv_2310_01269.hardy_conv_one_witness`.

## Source correspondence

In `main.tex` (`arXiv:2310.01269v1`, Section 3):
- Equations (3.1)--(3.3) (`main.tex:296-306`): `norm_toeplitz_op_le`,
  `hardyAnalyticToeplitz_eq_hardyMulOp`, `hardyCoAnalyticToeplitz_comp`.
- `main.tex:308-321`: `hardyP`, `hardyQ`, `hardy_step0`,
  `hardyP_idempotent_of_isInnerElement`, `hardyP_idempotent_iff`,
  `hardyQ_idempotent_iff_hardyP`, `hardyP_two_idempotent_iff`,
  `hardyP_idempotent_counterexample`.
- Equations (3.5)--(3.7) (`main.tex:324-335`) and `main.tex:360`: `hardy_step1`, `hardy_step2`,
  `hardy_step3`, `hardy_partial_expansion`.
- Theorem 3.8 (`main.tex:341-411`): `hardy_conv_one`.
- Theorem 3.9 (`main.tex:421-438`): `hardy_conv_two_of_tendsto_pointwise`, `hardy_conv_two`.

## Formalization Notes

In `main.tex:314`, the prose claims that for $b$ in the closed unit ball of $H^\infty$, $P_b$
and $Q_b$ are projections if and only if $b$ is inner. This fails at $b = 0$, where $P_0 = 0$
and $Q_0 = I$ are idempotent (`hardyP_idempotent_counterexample` for all $1 < p < \infty$);
`hardyP_idempotent_iff` and `hardyQ_idempotent_iff_hardyP` establish the sharp dichotomy
$P_b^2 = P_b \iff Q_b^2 = Q_b \iff b = 0 \lor \mathrm{IsInnerElement}\, b$ for all
$1 < p < \infty$.
-/

public section

namespace Papers.arxiv_2310_01269

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology PolydiscHardyCore
open Complex.DiskHardySpace
open scoped ENNReal NNReal Real ComplexConjugate InnerProductSpace

section ToeplitzAlgebra

local instance instHardyExpZeroLtOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private lemma bddAbove_bcfZeroExtend (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    BddAbove ((fun z ↦ ‖bcfZeroExtend b.1 z‖) '' Metric.ball (0 : ℂ) 1) :=
  ⟨‖b‖, fun _ ⟨z, _, hz⟩ ↦ hz ▸ norm_bcfZeroExtend_le_norm b z⟩

/-- Bounded analytic multiplication operator $M_b f(z) = b(z) f(z)$ on `DiskHardySpace p` for
$b \in H^\infty_b(\mathbb{D})$. -/
def hardyMulOp (p : ℝ) [Fact (1 ≤ p)] (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    DiskHardySpace p →L[ℂ] DiskHardySpace p :=
  mulOp p (bcfZeroExtend b.1) (isBoundedHolomorphicOn_bcfZeroExtend b).differentiableOn
    (bddAbove_bcfZeroExtend b)

/-- Pointwise evaluation of `hardyMulOp p b f` inside `Metric.ball (0 : ℂ) 1`. -/
@[simp]
theorem hardyMulOp_apply_of_mem (p : ℝ) [Fact (1 ≤ p)]
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (f : DiskHardySpace p)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hardyMulOp p b f z = bcfZeroExtend b.1 z * f z :=
  mulOp_apply_of_mem _ _ f hz

/-- Operator-norm bound `‖hardyMulOp p b‖ ≤ ‖b‖`. -/
theorem norm_hardyMulOp_le (p : ℝ) [Fact (1 ≤ p)]
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    ‖hardyMulOp p b‖ ≤ ‖b‖ := by
  refine (norm_mulOp_le p _ _ _).trans ?_
  refine csSup_le ⟨‖bcfZeroExtend b.1 0‖, 0, mem_ball_self zero_lt_one, rfl⟩ ?_
  rintro _ ⟨z, _, rfl⟩
  exact norm_bcfZeroExtend_le_norm b z

private lemma norm_hardyMulOp_apply_le (p : ℝ) [Fact (1 ≤ p)]
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (f : DiskHardySpace p) :
    ‖hardyMulOp p b f‖ ≤ ‖b‖ * ‖f‖ :=
  (hardyMulOp p b).le_of_opNorm_le (norm_hardyMulOp_le p b) f

private lemma hardyMulOp_one (p : ℝ) [Fact (1 ≤ p)] :
    hardyMulOp p (1 : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) =
      ContinuousLinearMap.id ℂ (DiskHardySpace p) := by
  ext f z hz
  rw [hardyMulOp_apply_of_mem p 1 f hz, bcfZeroExtend_one_of_mem hz, one_mul,
    ContinuousLinearMap.id_apply]

private lemma hardyMulOp_mul (p : ℝ) [Fact (1 ≤ p)]
    (b₁ b₂ : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    hardyMulOp p (b₁ * b₂) = (hardyMulOp p b₁).comp (hardyMulOp p b₂) := by
  ext f z hz
  rw [hardyMulOp_apply_of_mem p (b₁ * b₂) f hz, bcfZeroExtend_mul_of_mem b₁ b₂ hz,
    ContinuousLinearMap.comp_apply, hardyMulOp_apply_of_mem p b₁ _ hz,
    hardyMulOp_apply_of_mem p b₂ f hz, mul_assoc]

/-- Analytic Toeplitz operator $T_b$ on `DiskHardySpace p` ($1 < p < \infty$). -/
def hardyAnalyticToeplitz (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    DiskHardySpace p →L[ℂ] DiskHardySpace p :=
  toeplitz p hp (HInftyBanachAlg.toHardyMultiplierLp b)

/-- Co-analytic Toeplitz operator $T_{\overline{b}}$ on `DiskHardySpace p` ($1 < p < \infty$). -/
def hardyCoAnalyticToeplitz (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    DiskHardySpace p →L[ℂ] DiskHardySpace p :=
  toeplitz p hp (star (HInftyBanachAlg.toHardyMultiplierLp b))

/-- **Equation (3.1)** (`main.tex:296-298`): operator-norm bound `‖T_φ‖ ≤ c_p ‖φ‖_∞` on
`DiskHardySpace p` for $1 < p < \infty$. -/
theorem norm_toeplitz_op_le (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (φ : Lp ℂ ∞ unitCircleMeasure) :
    ‖toeplitz p hp φ‖ ≤ rieszProjConst p * ‖φ‖ :=
  norm_toeplitz_le p hp φ

/-- Operator-norm bound `‖T_{\overline{b}}‖ ≤ c_p ‖b‖` on `DiskHardySpace p`. -/
theorem norm_hardyCoAnalyticToeplitz_le (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    ‖hardyCoAnalyticToeplitz p hp b‖ ≤ rieszProjConst p * ‖b‖ := by
  have h := norm_toeplitz_op_le p hp (star (HInftyBanachAlg.toHardyMultiplierLp b))
  rwa [norm_star, HInftyBanachAlg.norm_toHardyMultiplierLp] at h

/-- **Equation (3.2)** (`main.tex:300-302`):
$T_b = M_b$ on `DiskHardySpace p` ($1 < p < \infty$). -/
theorem hardyAnalyticToeplitz_eq_hardyMulOp (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    hardyAnalyticToeplitz p hp b = hardyMulOp p b :=
  toeplitz_toHardyMultiplierLp p hp b

/-- Pointwise evaluation of `hardyAnalyticToeplitz p hp b f` inside `Metric.ball (0 : ℂ) 1`. -/
theorem hardyAnalyticToeplitz_apply_of_mem (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (f : DiskHardySpace p)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hardyAnalyticToeplitz p hp b f z = bcfZeroExtend b.1 z * f z := by
  rw [hardyAnalyticToeplitz_eq_hardyMulOp, hardyMulOp_apply_of_mem p b f hz]

/-- **Equation (3.3)** (`main.tex:304-306`): co-analytic Toeplitz operators commute and satisfy
$T_{\overline{b_1}} T_{\overline{b_2}} = T_{\overline{b_2}} T_{\overline{b_1}} =
T_{\overline{b_1 b_2}}$. -/
theorem hardyCoAnalyticToeplitz_comp (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (b₁ b₂ : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    (hardyCoAnalyticToeplitz p hp b₁).comp (hardyCoAnalyticToeplitz p hp b₂) =
      (hardyCoAnalyticToeplitz p hp b₂).comp (hardyCoAnalyticToeplitz p hp b₁) ∧
    (hardyCoAnalyticToeplitz p hp b₁).comp (hardyCoAnalyticToeplitz p hp b₂) =
      hardyCoAnalyticToeplitz p hp (b₁ * b₂) := by
  have h12 := toeplitz_star_comp_star p hp b₁ b₂
  have h21 := toeplitz_star_comp_star p hp b₂ b₁
  rw [mul_comm b₂ b₁] at h21
  exact ⟨h12.trans h21.symm, h12⟩

/-- Co-analytic eigenvector identity: $T_{\overline{b}} k_w = \overline{b(w)}\, k_w$ on
`DiskHardySpace p` ($1 < p < \infty$). -/
theorem hardyCoAnalyticToeplitz_cauchyKernel (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    hardyCoAnalyticToeplitz p hp b (cauchyKernel p w hw) =
      star (bcfZeroExtend b.1 w) • cauchyKernel p w hw :=
  toeplitz_star_cauchyKernel p hp b hw

end ToeplitzAlgebra

section ProjectionsAndIdempotence

local instance instHardyExpProjZeroLtOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The model-space complement operator $P_b = T_b T_{\overline{b}}$ on `DiskHardySpace p`. -/
def hardyP (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    DiskHardySpace p →L[ℂ] DiskHardySpace p :=
  (hardyAnalyticToeplitz p hp b).comp (hardyCoAnalyticToeplitz p hp b)

/-- The model-space defect operator $Q_b = I - P_b$ on `DiskHardySpace p`. -/
def hardyQ (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    DiskHardySpace p →L[ℂ] DiskHardySpace p :=
  ContinuousLinearMap.id ℂ (DiskHardySpace p) - hardyP p hp b

/-- Partition of the identity: $Q_b + P_b = I$ on `DiskHardySpace p`. -/
theorem hardyQ_add_hardyP (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    hardyQ p hp b + hardyP p hp b = ContinuousLinearMap.id ℂ (DiskHardySpace p) :=
  sub_add_cancel _ _

/-- **Equation (3.4)** (`main.tex:319-321`): one-step decomposition
$f = Q_b f + b\, T_{\overline{b}} f$ in `DiskHardySpace p` ($1 < p < \infty$). -/
theorem hardy_step0 (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (f : DiskHardySpace p) :
    f = hardyQ p hp b f + hardyMulOp p b (hardyCoAnalyticToeplitz p hp b f) := by
  have hid := congrArg (fun T : DiskHardySpace p →L[ℂ] DiskHardySpace p ↦ T f)
    (hardyQ_add_hardyP p hp b)
  simp only [_root_.add_apply, ContinuousLinearMap.id_apply, hardyP,
    ContinuousLinearMap.comp_apply, hardyAnalyticToeplitz_eq_hardyMulOp] at hid
  exact hid.symm

private lemma ae_unitCircle_iff {P : AddCircle (1 : ℝ) → Prop} :
    (∀ᵐ θ ∂unitCircleMeasure, P θ) ↔
      ∀ᵐ θ ∂AddCircle.haarAddCircle (T := 1), P θ :=
  Iff.of_eq (congrArg (fun μ ↦ ∀ᵐ θ ∂μ, P θ) unitCircleMeasure_def)

private lemma lp_smul_lp_smul {p : ℝ} (φ ψ : Lp ℂ ∞ unitCircleMeasure)
    (g : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) :
    φ • (ψ • g) = (φ * ψ) • g := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := ENNReal.ofReal p) φ (ψ • g),
    Lp.coeFn_lpSMul (r := ENNReal.ofReal p) ψ g,
    Lp.coeFn_lpSMul (r := ENNReal.ofReal p) (φ * ψ) g,
    Lp.coeFn_mul φ ψ] with θ h1 h2 h3 h4
  rw [h1, Pi.smul_apply', h2, Pi.smul_apply', h3, Pi.smul_apply', h4, Pi.mul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_assoc]

private lemma lp_sub_smul {p : ℝ} (φ ψ : Lp ℂ ∞ unitCircleMeasure)
    (g : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) :
    (φ - ψ) • g = φ • g - ψ • g := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := ENNReal.ofReal p) (φ - ψ) g,
    Lp.coeFn_lpSMul (r := ENNReal.ofReal p) φ g,
    Lp.coeFn_lpSMul (r := ENNReal.ofReal p) ψ g,
    Lp.coeFn_sub (φ • g) (ψ • g),
    Lp.coeFn_sub φ ψ] with θ h1 h2 h3 h4 h5
  rw [h1, Pi.smul_apply', h5, Pi.sub_apply, h4, Pi.sub_apply, h2, Pi.smul_apply',
    h3, Pi.smul_apply', smul_eq_mul, smul_eq_mul, smul_eq_mul, sub_mul]

private lemma lp_one_smul {p : ℝ}
    (g : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) :
    (1 : Lp ℂ ∞ unitCircleMeasure) • g = g := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := ENNReal.ofReal p) (1 : Lp ℂ ∞ unitCircleMeasure) g,
    Lp.coeFn_one (E := ℂ) (μ := unitCircleMeasure)] with θ h1 h2
  rw [h1, Pi.smul_apply', h2, Pi.one_apply, one_smul]

private def lpMulCLM (p : ℝ) [Fact (1 ≤ p)] (φ : Lp ℂ ∞ unitCircleMeasure) :
    Lp ℂ (ENNReal.ofReal p) unitCircleMeasure →L[ℂ]
      Lp ℂ (ENNReal.ofReal p) unitCircleMeasure :=
  (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL
    unitCircleMeasure ∞ (ENNReal.ofReal p) (ENNReal.ofReal p) φ

private lemma lpMulCLM_apply (p : ℝ) [Fact (1 ≤ p)] (φ : Lp ℂ ∞ unitCircleMeasure)
    (g : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) :
    lpMulCLM p φ g = φ • g := by
  apply Lp.ext
  have h1 : (lpMulCLM p φ g : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
      fun θ ↦ φ θ • g θ := by
    simpa only [lpMulCLM, ContinuousLinearMap.holderL_apply_apply,
      ContinuousLinearMap.lsmul_apply] using
      (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder
        (r := ENNReal.ofReal p) φ g
  exact h1.trans (Lp.coeFn_lpSMul (r := ENNReal.ofReal p) φ g).symm

private lemma boundaryLp_hardyMulOp_monomial (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (n : ℕ) :
    boundaryLp p (hardyMulOp p b (monomial p n)) =
      HInftyBanachAlg.toHardyMultiplierLp b • boundaryLp p (monomial p n) := by
  set rhs : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure :=
    HInftyBanachAlg.toHardyMultiplierLp b • boundaryLp p (monomial p n)
  set lhs : Lp ℂ (ENNReal.ofReal p) unitCircleMeasure :=
    boundaryLp p (hardyMulOp p b (monomial p n))
  have hlhs_eq : lhs = rieszProjLp p hp rhs := by
    dsimp [lhs, rhs]
    rw [← hardyAnalyticToeplitz_eq_hardyMulOp p hp b, hardyAnalyticToeplitz, toeplitz_apply,
      boundaryLp_rieszProj]
  have hcoeff_eq : ∀ k : ℤ,
      fourierCoeff (lhs : AddCircle (1 : ℝ) → ℂ) k =
        fourierCoeff (rhs : AddCircle (1 : ℝ) → ℂ) k := fun k ↦ by
    rw [hlhs_eq, fourierCoeff_rieszProjLp]
    split_ifs with hk
    · rfl
    · symm
      have hmult_uc : ((HInftyBanachAlg.toHardyMultiplier b :
          Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) : AddCircle (1 : ℝ) → ℂ) =ᵐ[
          unitCircleMeasure] radialBoundaryValue b :=
        ae_unitCircle_iff.mpr (HInftyBanachAlg.coeFn_toHardyMultiplier b)
      have hfour_uc : (fourierLp (T := 1) (ENNReal.ofReal p) (n : ℤ) :
          AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure] ⇑(fourier (T := 1) (n : ℤ)) :=
        ae_unitCircle_iff.mpr (coeFn_fourierLp (T := 1) (ENNReal.ofReal p) (n : ℤ))
      have hrhs_uc : (rhs : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
          fun θ ↦ ((HInftyBanachAlg.toHardyMultiplier b :
            Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) : AddCircle (1 : ℝ) → ℂ) θ *
              (fourier (T := 1) (n : ℤ) θ : ℂ) := by
        filter_upwards [Lp.coeFn_lpSMul (r := ENNReal.ofReal p)
            (HInftyBanachAlg.toHardyMultiplierLp b) (boundaryLp p (monomial p n)),
          HInftyBanachAlg.coeFn_toHardyMultiplierLp b, hmult_uc,
          show (boundaryLp p (monomial p n) : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
            ⇑(fourier (T := 1) (n : ℤ)) by rw [boundaryLp_monomial]; exact hfour_uc] with
            θ h1 h2 h3 h4
        rw [h1, Pi.smul_apply', h2, ← h3, h4, smul_eq_mul]
      have hrhs_ae : (rhs : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
          fun θ ↦ ((HInftyBanachAlg.toHardyMultiplier b :
            Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) : AddCircle (1 : ℝ) → ℂ) θ *
              (fourier (T := 1) (n : ℤ) θ : ℂ) :=
        ae_unitCircle_iff.mp hrhs_uc
      rw [fourierCoeff_congr_ae hrhs_ae]
      have hint_eq :
          fourierCoeff (fun θ : AddCircle (1 : ℝ) ↦
            ((HInftyBanachAlg.toHardyMultiplier b :
              Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) : AddCircle (1 : ℝ) → ℂ) θ *
                (fourier (T := 1) (n : ℤ) θ : ℂ)) k =
          fourierCoeff ((HInftyBanachAlg.toHardyMultiplier b :
            Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) : AddCircle (1 : ℝ) → ℂ)
              (k - (n : ℤ)) := by
        simp only [fourierCoeff, smul_eq_mul]
        congr 1; funext θ
        calc (fourier (T := 1) (-k) θ : ℂ) *
              (((HInftyBanachAlg.toHardyMultiplier b :
                Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) : AddCircle (1 : ℝ) → ℂ) θ *
                (fourier (T := 1) (n : ℤ) θ : ℂ))
            = ((fourier (T := 1) (-k) θ : ℂ) * (fourier (T := 1) (n : ℤ) θ : ℂ)) *
                ((HInftyBanachAlg.toHardyMultiplier b :
                  Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) : AddCircle (1 : ℝ) → ℂ) θ := by
                ring
          _ = (fourier (T := 1) (-k + (n : ℤ)) θ : ℂ) *
                ((HInftyBanachAlg.toHardyMultiplier b :
                  Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) : AddCircle (1 : ℝ) → ℂ) θ := by
                rw [← fourier_add]
          _ = (fourier (T := 1) (-(k - (n : ℤ))) θ : ℂ) *
                ((HInftyBanachAlg.toHardyMultiplier b :
                  Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) : AddCircle (1 : ℝ) → ℂ) θ := by
                rw [show -k + (n : ℤ) = -(k - (n : ℤ)) by ring]
      rw [hint_eq]
      exact (TauCeti.mem_hardyMultiplierAlgebra_iff _).mp
        (HInftyBanachAlg.toHardyMultiplier b).property (k - (n : ℤ)) (by omega)
  have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := Fact.out
  have h_int_haar : ∀ f : AddCircle (1 : ℝ) → ℂ,
      Integrable f unitCircleMeasure → Integrable f (AddCircle.haarAddCircle (T := 1)) :=
    fun f hf ↦ unitCircleMeasure_def ▸ hf
  have hl_int := h_int_haar _ ((Lp.memLp lhs).integrable h1le)
  have hr_int := h_int_haar _ ((Lp.memLp rhs).integrable h1le)
  apply Lp.ext
  exact ae_unitCircle_iff.mpr (hl_int.ae_eq_of_forall_fourierCoeff_eq hr_int hcoeff_eq)

private lemma boundaryLp_hardyMulOp (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (f : DiskHardySpace p) :
    boundaryLp p (hardyMulOp p b f) = HInftyBanachAlg.toHardyMultiplierLp b • boundaryLp p f := by
  let L1 : DiskHardySpace p →L[ℂ] Lp ℂ (ENNReal.ofReal p) unitCircleMeasure :=
    (boundaryLp p).toContinuousLinearMap.comp (hardyMulOp p b)
  let L2 : DiskHardySpace p →L[ℂ] Lp ℂ (ENNReal.ofReal p) unitCircleMeasure :=
    (lpMulCLM p (HInftyBanachAlg.toHardyMultiplierLp b)).comp
      (boundaryLp p).toContinuousLinearMap
  have hEq : L1 = L2 := by
    refine ContinuousLinearMap.ext fun g ↦ congrFun (Continuous.ext_on (dense_span_monomial p)
      L1.continuous L2.continuous fun x hx ↦ ?_) g
    induction hx using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨n, rfl⟩ := hm
      change boundaryLp p (hardyMulOp p b (monomial p n)) =
        lpMulCLM p (HInftyBanachAlg.toHardyMultiplierLp b) (boundaryLp p (monomial p n))
      rw [lpMulCLM_apply]
      exact boundaryLp_hardyMulOp_monomial p hp b n
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | smul c x _ hx => simp only [map_smul, hx]
  have hf := DFunLike.congr_fun hEq f
  change boundaryLp p (hardyMulOp p b f) =
    lpMulCLM p (HInftyBanachAlg.toHardyMultiplierLp b) (boundaryLp p f) at hf
  rwa [lpMulCLM_apply] at hf

private lemma ae_unitCircle_of_ae_volume {P : AddCircle (1 : ℝ) → Prop}
    (h : ∀ᵐ t : UnitAddCircle ∂volume, P t) :
    ∀ᵐ t : AddCircle (1 : ℝ) ∂unitCircleMeasure, P t := by
  rwa [unitCircleMeasure_def, ← show (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle by
    simp [AddCircle.volume_eq_smul_haarAddCircle]]

/-- Left-inverse property for inner multipliers across all $1 < p < \infty$:
$T_{\overline{b}} M_b = I$ whenever $b \in H^\infty_b(\mathbb{D})$ is inner. -/
theorem hardyCoAnalytic_comp_hardyMulOp_of_isInnerElement (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    {b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} (hb : IsInnerElement b) :
    (hardyCoAnalyticToeplitz p hp b).comp (hardyMulOp p b) =
      ContinuousLinearMap.id ℂ (DiskHardySpace p) := by
  have hstar_mul :
      star (HInftyBanachAlg.toHardyMultiplierLp b) * HInftyBanachAlg.toHardyMultiplierLp b =
        1 := by
    apply Lp.ext
    have hae_norm : ∀ᵐ θ ∂unitCircleMeasure,
        ‖(HInftyBanachAlg.toHardyMultiplierLp b : AddCircle (1 : ℝ) → ℂ) θ‖ = 1 := by
      filter_upwards [HInftyBanachAlg.coeFn_toHardyMultiplierLp b,
        ae_unitCircle_of_ae_volume hb.2] with θ hcoe ⟨L, hL, hnorm⟩
      rw [hcoe, hL.radialBoundaryValue_eq, hnorm]
    filter_upwards [Lp.coeFn_mul (star (HInftyBanachAlg.toHardyMultiplierLp b))
        (HInftyBanachAlg.toHardyMultiplierLp b),
      Lp.coeFn_star (HInftyBanachAlg.toHardyMultiplierLp b),
      Lp.coeFn_one (E := ℂ) (μ := unitCircleMeasure), hae_norm] with θ hm hs h1 hn
    rw [hm, Pi.mul_apply, hs, Pi.star_apply, h1, Pi.one_apply, Complex.star_def,
      Complex.conj_mul', hn]
    norm_num
  ext1 f
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hardyCoAnalyticToeplitz,
    toeplitz_apply, boundaryLp_hardyMulOp p hp b f, lp_smul_lp_smul, hstar_mul, lp_one_smul,
    rieszProj_boundaryLp]

/-- When $b$ is an inner element of $H^\infty_b(\mathbb{D})$, both $P_b$ and $Q_b$ are idempotent on
`DiskHardySpace p` for every $1 < p < \infty$. -/
theorem hardyP_idempotent_of_isInnerElement (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    {b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} (hb : IsInnerElement b) :
    hardyP p hp b * hardyP p hp b = hardyP p hp b ∧
    hardyQ p hp b * hardyQ p hp b = hardyQ p hp b := by
  have hP : hardyP p hp b * hardyP p hp b = hardyP p hp b := by
    have hcomp := hardyCoAnalytic_comp_hardyMulOp_of_isInnerElement p hp hb
    dsimp [hardyP]
    rw [ContinuousLinearMap.mul_def, hardyAnalyticToeplitz_eq_hardyMulOp,
      ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (hardyCoAnalyticToeplitz p hp b),
      hcomp, ContinuousLinearMap.id_comp]
  refine ⟨hP, ?_⟩
  dsimp [hardyQ]
  rw [← ContinuousLinearMap.one_def, sub_mul, mul_sub, mul_sub, one_mul, mul_one, hP]
  abel

private lemma norm_sq_le_of_selfAdjoint_between_zero_one
    (D : DiskHardySpace 2 →L[ℂ] DiskHardySpace 2)
    (hsym : ∀ u v : DiskHardySpace 2,
      ⟪toHardySpace u, toHardySpace (D v)⟫_ℂ = ⟪toHardySpace (D u), toHardySpace v⟫_ℂ)
    (hbound : ∀ u : DiskHardySpace 2, ∃ r : ℝ, 0 ≤ r ∧ r ≤ ‖u‖ ^ 2 ∧
      ⟪toHardySpace u, toHardySpace (D u)⟫_ℂ = (r : ℂ))
    (y : DiskHardySpace 2) :
    ‖D y‖ ^ 2 ≤ (⟪toHardySpace y, toHardySpace (D y)⟫_ℂ).re := by
  obtain ⟨ry, hry0, _, hry_eq⟩ := hbound y
  obtain ⟨rDy, _, hrDy_le, hrDy_eq⟩ := hbound (D y)
  obtain ⟨rsub, hrsub0, _, hrsub_eq⟩ := hbound (y - D y)
  have hexpand :
      ⟪toHardySpace (y - D y), toHardySpace (D (y - D y))⟫_ℂ =
        ⟪toHardySpace y, toHardySpace (D y)⟫_ℂ -
          ⟪toHardySpace y, toHardySpace (D (D y))⟫_ℂ -
          ⟪toHardySpace (D y), toHardySpace (D y)⟫_ℂ +
          ⟪toHardySpace (D y), toHardySpace (D (D y))⟫_ℂ := by
    simp only [map_sub, inner_sub_left, inner_sub_right]
    ring
  have hdiag : ⟪toHardySpace (D y), toHardySpace (D y)⟫_ℂ = ((‖D y‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, toHardySpace.norm_map]; norm_cast
  have hcross : ⟪toHardySpace y, toHardySpace (D (D y))⟫_ℂ = ((‖D y‖ ^ 2 : ℝ) : ℂ) := by
    rw [hsym y (D y), hdiag]
  rw [hrsub_eq, hry_eq, hrDy_eq, hcross, hdiag] at hexpand
  have hre := congrArg Complex.re hexpand
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at hre
  rw [hry_eq, Complex.ofReal_re]
  linarith

private lemma inner_toHardySpace_hardyAnalytic_left (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1))
    (u v : DiskHardySpace 2) :
    ⟪toHardySpace u, toHardySpace (hardyAnalyticToeplitz 2 (by norm_num) b v)⟫_ℂ =
      ⟪toHardySpace (hardyCoAnalyticToeplitz 2 (by norm_num) b u), toHardySpace v⟫_ℂ :=
  inner_toHardySpace_toeplitz (HInftyBanachAlg.toHardyMultiplierLp b) u v

private lemma inner_toHardySpace_hardyCoAnalytic_left
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (u v : DiskHardySpace 2) :
    ⟪toHardySpace u, toHardySpace (hardyCoAnalyticToeplitz 2 (by norm_num) b v)⟫_ℂ =
      ⟪toHardySpace (hardyAnalyticToeplitz 2 (by norm_num) b u), toHardySpace v⟫_ℂ := by
  have h := inner_toHardySpace_toeplitz (star (HInftyBanachAlg.toHardyMultiplierLp b)) u v
  rwa [star_star] at h

private lemma isInnerElement_of_integral_norm_sq_eq_one
    {b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} (hb : ‖b‖ ≤ 1)
    (hint_sq :
      ∫ θ : AddCircle (1 : ℝ), ‖radialBoundaryValue b θ‖ ^ 2 ∂unitCircleMeasure = 1) :
    IsInnerElement b := by
  have hint_rb : Integrable (fun θ : AddCircle (1 : ℝ) ↦ ‖radialBoundaryValue b θ‖ ^ 2)
      unitCircleMeasure := by
    have haesm : AEStronglyMeasurable (fun θ : AddCircle (1 : ℝ) ↦
        ‖radialBoundaryValue b θ‖ ^ 2) unitCircleMeasure :=
      ((Lp.aestronglyMeasurable (HInftyBanachAlg.toHardyMultiplierLp b)).congr
        (HInftyBanachAlg.coeFn_toHardyMultiplierLp b)).norm.pow 2
    exact (integrable_const (1 : ℝ)).mono' haesm (Eventually.of_forall fun θ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (norm_nonneg _) ((norm_radialBoundaryValue_le_norm b θ).trans hb))
  have hsub_zero : (fun θ : AddCircle (1 : ℝ) ↦ 1 - ‖radialBoundaryValue b θ‖ ^ 2) =ᵐ[
      unitCircleMeasure] 0 := by
    rw [← integral_eq_zero_iff_of_nonneg_ae]
    · rw [integral_sub (integrable_const 1) hint_rb, hint_sq]
      simp [MeasureTheory.probReal_univ]
    · exact Eventually.of_forall fun θ ↦ sub_nonneg.mpr
        (pow_le_one₀ (norm_nonneg _) ((norm_radialBoundaryValue_le_norm b θ).trans hb))
    · exact (integrable_const 1).sub hint_rb
  have hae_one : ∀ᵐ θ : UnitAddCircle ∂volume, ‖radialBoundaryValue b θ‖ = 1 := by
    have h1 : ∀ᵐ θ : AddCircle (1 : ℝ) ∂unitCircleMeasure, ‖radialBoundaryValue b θ‖ = 1 := by
      filter_upwards [hsub_zero] with θ hθ
      have hsq : ‖radialBoundaryValue b θ‖ ^ 2 = 1 := by
        linarith [show 1 - ‖radialBoundaryValue b θ‖ ^ 2 = 0 from hθ]
      nlinarith [norm_nonneg (radialBoundaryValue b θ)]
    rwa [unitCircleMeasure_def, ← show (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle by
      simp [AddCircle.volume_eq_smul_haarAddCircle]] at h1
  refine ⟨hb, ?_⟩
  filter_upwards [fatouRadialLimitProperty b, hae_one] with θ ⟨L, hL⟩ hnorm
  exact ⟨L, hL, hL.radialBoundaryValue_eq ▸ hnorm⟩

private lemma powerSeries_coeff_zero_eq_zero_of_ball
    {a : ℕ → ℂ} {C : ℝ} (hC : ∀ n : ℕ, ‖a n‖ ≤ C)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) {r : ℝ} (hr0 : 0 < r)
    (hzero : ∀ w ∈ Metric.ball z₀ r, ∑' n : ℕ, a n * w ^ n = 0) :
    a 0 = 0 := by
  let R : ℝ := (1 + ‖z₀‖) / 2
  have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  have hR_gt : ‖z₀‖ < R := by dsimp [R]; linarith
  have hR_lt : R < 1 := by dsimp [R]; linarith
  have hR_pos : 0 < R := (norm_nonneg z₀).trans_lt hR_gt
  let r₀ : ℝ≥0 := ⟨R, hR_pos.le⟩
  let pser : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ a
  have hrad : (r₀ : ℝ≥0∞) ≤ pser.radius := pser.le_radius_of_bound (max C 0) fun n ↦ by
    have hpn : ‖pser n‖ ≤ ‖a n‖ := (pser n).opNorm_le_bound (norm_nonneg _)
      fun m ↦ by
        simp only [pser, FormalMultilinearSeries.ofScalars, _root_.smul_apply,
          ContinuousMultilinearMap.mkPiAlgebraFin_apply, smul_eq_mul, norm_mul,
          List.prod_ofFn, norm_prod, le_refl]
    calc ‖pser n‖ * (r₀ : ℝ) ^ n ≤ max C 0 * 1 :=
          mul_le_mul (hpn.trans ((hC n).trans (le_max_left _ _)))
            (pow_le_one₀ hR_pos.le hR_lt.le) (pow_nonneg hR_pos.le _) (le_max_right _ _)
      _ = max C 0 := mul_one _
  have hfp := pser.hasFPowerSeriesOnBall (lt_of_lt_of_le (by exact_mod_cast hR_pos) hrad)
  have hana : AnalyticOnNhd ℂ (fun w : ℂ ↦ pser.sum w) (Metric.ball (0 : ℂ) R) :=
    hfp.analyticOnNhd.mono fun w hw ↦ by
      refine lt_of_lt_of_le ?_ hrad
      rw [edist_dist, dist_zero_right, show (r₀ : ℝ≥0∞) = ENNReal.ofReal R from
        (ENNReal.ofReal_eq_coe_nnreal hR_pos.le).symm]
      exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr (mem_ball_zero_iff.mp hw)
  have hsum_eq : ∀ w : ℂ, pser.sum w = ∑' n : ℕ, a n * w ^ n := fun w ↦ by
    simp [FormalMultilinearSeries.sum, pser, mul_comm]
  have hev : (fun w : ℂ ↦ pser.sum w) =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [IsOpen.mem_nhds Metric.isOpen_ball (mem_ball_zero_iff.mpr hR_gt),
      Metric.ball_mem_nhds z₀ hr0] with w _ hw
    rw [hsum_eq, hzero w hw, Pi.zero_apply]
  have hEq0 := hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) R).isPreconnected (mem_ball_zero_iff.mpr hR_gt) hev
    (mem_ball_self hR_pos)
  dsimp only at hEq0
  rw [Pi.zero_apply, hsum_eq, show (fun n : ℕ ↦ a n * (0 : ℂ) ^ n) =
    fun n ↦ if n = 0 then a 0 else 0 from funext fun n ↦ by cases n <;> simp,
    tsum_ite_eq] at hEq0
  exact hEq0

/-- **$H^p$ projection dichotomy** (sharp repair of the prose `"iff"` at `main.tex:314`):
on `DiskHardySpace p` for every $1 < p < \infty$ and every `b` in the closed unit ball of
$H^\infty_b(\mathbb{D})$, $P_b$ is idempotent if and only if $b = 0$ or $b$ is inner. -/
theorem hardyP_idempotent_iff (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    {b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} (hb : ‖b‖ ≤ 1) :
    hardyP p hp b * hardyP p hp b = hardyP p hp b ↔
      b = 0 ∨ IsInnerElement b := by
  constructor
  · intro hP
    by_cases hb0 : b = 0
    · exact Or.inl hb0
    · right
      obtain ⟨z₀, hz₀⟩ : ∃ z₀ : Metric.ball (0 : ℂ) 1, b.1 z₀ ≠ 0 := by
        by_contra! hzero
        exact hb0 (Subtype.ext (BoundedContinuousFunction.ext hzero))
      have hbz₀ : bcfZeroExtend b.1 z₀.1 ≠ 0 := by rwa [bcfZeroExtend_of_mem _ z₀.2]
      have hcont : ContinuousAt (bcfZeroExtend b.1) z₀.1 :=
        (isBoundedHolomorphicOn_bcfZeroExtend b).differentiableOn.continuousOn.continuousAt
          (IsOpen.mem_nhds Metric.isOpen_ball z₀.2)
      have hmul_inj : Function.Injective (hardyMulOp p b) := fun u v huv ↦ by
        have hsub : hardyMulOp p b (u - v) = 0 := by rw [map_sub, huv, sub_self]
        have hev : (u - v : DiskHardySpace p) =ᶠ[𝓝 z₀.1] 0 := by
          filter_upwards [IsOpen.mem_nhds Metric.isOpen_ball z₀.2,
              hcont.eventually_ne hbz₀] with z hz hbz
          have hz0 := congrArg (fun g : DiskHardySpace p ↦ g z) hsub
          rw [DiskHardySpace.zero_apply, hardyMulOp_apply_of_mem p b (u - v) hz] at hz0
          exact (mul_eq_zero.mp hz0).resolve_left hbz
        have hEqOn := ((u - v).differentiableOn.analyticOnNhd
          Metric.isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
            (convex_ball (0 : ℂ) 1).isPreconnected z₀.2 hev
        exact sub_eq_zero.mp (DiskHardySpace.ext fun z hz ↦ hEqOn hz)
      have hcomp_star : ∀ f : DiskHardySpace p,
          hardyCoAnalyticToeplitz p hp b
              (hardyMulOp p b (hardyCoAnalyticToeplitz p hp b f)) =
            hardyCoAnalyticToeplitz p hp b f := fun f ↦ hmul_inj <| by
        have hfx := congrArg (fun T : DiskHardySpace p →L[ℂ] DiskHardySpace p ↦ T f) hP
        simpa only [hardyP, mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
          hardyAnalyticToeplitz_eq_hardyMulOp] using hfx
      obtain ⟨r, hr0, hr_sub, hr_ne⟩ :
          ∃ r > 0, Metric.ball z₀.1 r ⊆ Metric.ball (0 : ℂ) 1 ∧
            ∀ w ∈ Metric.ball z₀.1 r, bcfZeroExtend b.1 w ≠ 0 := by
        have hev := Filter.Eventually.and (IsOpen.mem_nhds Metric.isOpen_ball z₀.2)
          (hcont.eventually_ne hbz₀)
        obtain ⟨r, hr0, hr⟩ := Metric.mem_nhds_iff.mp hev
        exact ⟨r, hr0, fun w hw ↦ (hr hw).1, fun w hw ↦ (hr hw).2⟩
      let L : DiskHardySpace p →L[ℂ] DiskHardySpace p :=
        (hardyCoAnalyticToeplitz p hp b).comp (hardyMulOp p b) -
          ContinuousLinearMap.id ℂ (DiskHardySpace p)
      have hL_cauchy : ∀ w ∈ Metric.ball z₀.1 r,
          ∀ hw : w ∈ Metric.ball (0 : ℂ) 1, L (cauchyKernel p w hw) = 0 := fun w hw_r hw ↦ by
        have hck := hcomp_star (cauchyKernel p w hw)
        rw [hardyCoAnalyticToeplitz_cauchyKernel p hp b hw, map_smul, map_smul] at hck
        have hfix := smul_right_injective (DiskHardySpace p)
          (star_ne_zero.mpr (hr_ne w hw_r)) hck
        simp only [L, _root_.sub_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, hfix, sub_self]
      have hL1 : L (monomial p 0) = 0 := DiskHardySpace.ext fun z hz ↦ by
        let ℓ : DiskHardySpace p →L[ℂ] ℂ := evalCLM p z hz
        let a : ℕ → ℂ := fun n ↦ star (ℓ (L (monomial p n)))
        have ha_bound : ∀ n : ℕ, ‖a n‖ ≤ ‖ℓ‖ * ‖L‖ := fun n ↦ by
          dsimp [a]; rw [Complex.norm_conj]
          exact (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
            ((L.le_opNorm _).trans (by rw [norm_monomial, mul_one])) (norm_nonneg _))
        have hzero : ∀ w ∈ Metric.ball z₀.1 r, ∑' n : ℕ, a n * w ^ n = 0 := fun w hw_r ↦ by
          have hw : w ∈ Metric.ball (0 : ℂ) 1 := hr_sub hw_r
          have hsum2 : HasSum (fun n : ℕ ↦ a n * w ^ n) (star (ℓ (L (cauchyKernel p w hw)))) :=
            ((hasSum_cauchyKernel p hw).map (ℓ.comp L) (ℓ.comp L).continuous).map
              (starRingEnd ℂ) continuous_star |>.congr_fun fun n ↦ by
                simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, map_smul,
                  smul_eq_mul, starRingEnd_apply, star_mul', star_pow, star_star, a]; ring
          rw [hL_cauchy w hw_r hw, map_zero, star_zero] at hsum2
          exact hsum2.tsum_eq
        have ha0 := powerSeries_coeff_zero_eq_zero_of_ball ha_bound z₀.2 hr0 hzero
        simpa [a, ℓ, evalCLM_apply] using congrArg star ha0
      have hT_mon :
          hardyCoAnalyticToeplitz p hp b (hardyMulOp p b (monomial p 0)) = monomial p 0 := by
        simpa [L] using sub_eq_zero.mp hL1
      have hint_sq :
          ∫ θ : AddCircle (1 : ℝ), ‖radialBoundaryValue b θ‖ ^ 2 ∂unitCircleMeasure = 1 := by
        have hcoeff := congrArg (taylorCoeffCLM p 0) hT_mon
        have hmon0 : taylorCoeffCLM p 0 (monomial p 0) = 1 := by simp [taylorCoeffCLM_monomial]
        rw [hmon0, hardyCoAnalyticToeplitz, toeplitz_apply,
          boundaryLp_hardyMulOp p hp b (monomial p 0), lp_smul_lp_smul,
          taylorCoeffCLM_rieszProj] at hcoeff
        have hae :
            (((star (HInftyBanachAlg.toHardyMultiplierLp b) *
                HInftyBanachAlg.toHardyMultiplierLp b) • boundaryLp p (monomial p 0) :
              Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) : AddCircle (1 : ℝ) → ℂ) =ᵐ[
              unitCircleMeasure]
              fun θ ↦ ((‖radialBoundaryValue b θ‖ ^ 2 : ℝ) : ℂ) := by
          have hfour : (fourierLp (T := 1) (ENNReal.ofReal p) 0 : AddCircle (1 : ℝ) → ℂ) =ᵐ[
              unitCircleMeasure] ⇑(fourier (T := 1) (0 : ℤ)) :=
            ae_unitCircle_iff.mpr (coeFn_fourierLp (T := 1) (ENNReal.ofReal p) 0)
          filter_upwards
            [Lp.coeFn_lpSMul (r := ENNReal.ofReal p)
              (star (HInftyBanachAlg.toHardyMultiplierLp b) *
                HInftyBanachAlg.toHardyMultiplierLp b) (boundaryLp p (monomial p 0)),
            Lp.coeFn_mul (star (HInftyBanachAlg.toHardyMultiplierLp b))
              (HInftyBanachAlg.toHardyMultiplierLp b),
            Lp.coeFn_star (HInftyBanachAlg.toHardyMultiplierLp b),
            HInftyBanachAlg.coeFn_toHardyMultiplierLp b,
            show (boundaryLp p (monomial p 0) : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
              ⇑(fourier (T := 1) (0 : ℤ)) by rw [boundaryLp_monomial]; exact hfour] with
              θ a1 a2 a3 a4 a5
          rw [a1, Pi.smul_apply', a2, Pi.mul_apply, a3, Pi.star_apply, a4, a5, fourier_zero,
            smul_eq_mul, mul_one, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        have hfc :
            fourierCoeff (((star (HInftyBanachAlg.toHardyMultiplierLp b) *
                HInftyBanachAlg.toHardyMultiplierLp b) • boundaryLp p (monomial p 0) :
              Lp ℂ (ENNReal.ofReal p) unitCircleMeasure) : AddCircle (1 : ℝ) → ℂ) ((0 : ℕ) : ℤ) =
              ((∫ θ : AddCircle (1 : ℝ), ‖radialBoundaryValue b θ‖ ^ 2 ∂unitCircleMeasure :
                ℝ) : ℂ) := by
          rw [fourierCoeff_congr_ae (ae_unitCircle_iff.mp hae), fourierCoeff]
          simp only [Nat.cast_zero, neg_zero, fourier_zero, one_smul, ← unitCircleMeasure_def]
          exact integral_complex_ofReal
        rw [hfc] at hcoeff
        exact Complex.ofReal_inj.mp hcoeff
      exact isInnerElement_of_integral_norm_sq_eq_one hb hint_sq
  · rintro (rfl | hinner)
    · have hzero : hardyP p hp 0 = 0 := by
        ext1 f; simp [hardyP, hardyCoAnalyticToeplitz]
      rw [hzero, mul_zero]
    · exact (hardyP_idempotent_of_isInnerElement p hp hinner).1

/-- For every $1 < p < \infty$ and $b \in H^\infty_b(\mathbb{D})$, $Q_b$ is idempotent if and
only if $P_b$ is idempotent. -/
theorem hardyQ_idempotent_iff_hardyP (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    hardyQ p hp b * hardyQ p hp b = hardyQ p hp b ↔
      hardyP p hp b * hardyP p hp b = hardyP p hp b := by
  have hQ : hardyQ p hp b = 1 - hardyP p hp b := rfl
  rw [← sub_eq_zero, ← sub_eq_zero (b := hardyP p hp b), hQ]
  have hid : (1 - hardyP p hp b) * (1 - hardyP p hp b) - (1 - hardyP p hp b) =
      hardyP p hp b * hardyP p hp b - hardyP p hp b := by noncomm_ring
  rw [hid]

/-- **$H^2$ projection dichotomy**: specialization of `hardyP_idempotent_iff` to `p = 2`. -/
theorem hardyP_two_idempotent_iff {b : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} (hb : ‖b‖ ≤ 1) :
    hardyP 2 (by norm_num) b * hardyP 2 (by norm_num) b = hardyP 2 (by norm_num) b ↔
      b = 0 ∨ IsInnerElement b :=
  hardyP_idempotent_iff 2 (by norm_num) hb

/-- **Counterexample to the prose `"iff"` at `main.tex` line 314**: for every $1 < p < \infty$,
taking $b = 0$ makes $P_0 = 0$ and $Q_0 = I$ idempotent, even though $0$ is not inner. -/
theorem hardyP_idempotent_counterexample (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) :
    hardyP p hp 0 * hardyP p hp 0 = hardyP p hp 0 ∧
    hardyQ p hp 0 * hardyQ p hp 0 = hardyQ p hp 0 ∧
    ¬ IsInnerElement (0 : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) := by
  have hP0 : hardyP p hp 0 = 0 := by
    ext1 f; simp [hardyP, hardyCoAnalyticToeplitz]
  have hQ0 : hardyQ p hp 0 = ContinuousLinearMap.id ℂ (DiskHardySpace p) := by
    simp [hardyQ, hP0]
  refine ⟨by rw [hP0, mul_zero], ?_, not_isInnerElement_zero⟩
  rw [hQ0, ContinuousLinearMap.mul_def, ContinuousLinearMap.id_comp]

end ProjectionsAndIdempotence

section PartialProductsAndExpansions

/-- Partial products $B_n = \prod_{k=0}^{n-1} b_k$ of a sequence in $H^\infty_b(\mathbb{D})$
with $B_0 = 1$. -/
def hardyPartialProd (b : ℕ → HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    ℕ → HInftyBanachAlg (Metric.ball (0 : ℂ) 1)
  | 0 => 1
  | n + 1 => hardyPartialProd b n * b n

@[simp]
theorem hardyPartialProd_zero (b : ℕ → HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    hardyPartialProd b 0 = 1 := by
  rw [hardyPartialProd]

@[simp]
theorem hardyPartialProd_succ (b : ℕ → HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (n : ℕ) :
    hardyPartialProd b (n + 1) = hardyPartialProd b n * b n := by
  rw [hardyPartialProd]

/-- Contraction bound on partial products: if `‖b n‖ ≤ 1` for all `n`, then
`‖hardyPartialProd b n‖ ≤ 1`. -/
theorem norm_hardyPartialProd_le_one
    {b : ℕ → HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} (hb : ∀ n, ‖b n‖ ≤ 1) (n : ℕ) :
    ‖hardyPartialProd b n‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [hardyPartialProd_succ]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ih).trans (hb k))

private def hardyTailProd (b : ℕ → HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (N : ℕ) :
    ℕ → HInftyBanachAlg (Metric.ball (0 : ℂ) 1)
  | 0 => 1
  | d + 1 => hardyTailProd b N d * b (N + d)

private lemma hardyPartialProd_add (b : ℕ → HInftyBanachAlg (Metric.ball (0 : ℂ) 1))
    (N d : ℕ) :
    hardyPartialProd b (N + d) = hardyPartialProd b N * hardyTailProd b N d := by
  induction d with
  | zero => simp [hardyTailProd]
  | succ k ih =>
    rw [← add_assoc, hardyPartialProd_succ, ih, hardyTailProd, mul_assoc]

private lemma norm_hardyTailProd_le_one
    {b : ℕ → HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} (hb : ∀ n, ‖b n‖ ≤ 1) (N d : ℕ) :
    ‖hardyTailProd b N d‖ ≤ 1 := by
  induction d with
  | zero => simp [hardyTailProd]
  | succ k ih =>
    rw [hardyTailProd]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ih).trans (hb (N + k)))

/-- **Equation (3.5)** (`main.tex:325-327`): first step of the Hardy expansion,
$f = Q_{b_0} f + b_0 T_{\overline{b_0}} f$. -/
theorem hardy_step1 (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (b : ℕ → HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (f : DiskHardySpace p) :
    f = hardyQ p hp (b 0) f + hardyMulOp p (b 0) (hardyCoAnalyticToeplitz p hp (b 0) f) :=
  hardy_step0 p hp (b 0) f

/-- **Equation (3.6)** (`main.tex:329-331`): second step applied to $T_{\overline{b_0}} f$. -/
theorem hardy_step2 (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (b : ℕ → HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (f : DiskHardySpace p) :
    hardyCoAnalyticToeplitz p hp (b 0) f =
      hardyQ p hp (b 1) (hardyCoAnalyticToeplitz p hp (b 0) f) +
      hardyMulOp p (b 1)
        (hardyCoAnalyticToeplitz p hp (b 1) (hardyCoAnalyticToeplitz p hp (b 0) f)) :=
  hardy_step0 p hp (b 1) (hardyCoAnalyticToeplitz p hp (b 0) f)

/-- **Finite $N$-step Hardy expansion** (`main.tex:360`): for all $1 < p < \infty$,
$f \in H^p(\mathbb{D})$, and $N \in \mathbb{N}$,
$$f = \sum_{n=0}^{N-1} B_n Q_{b_n} T_{\overline{B_n}} f + B_N T_{\overline{B_N}} f.$$ -/
theorem hardy_partial_expansion (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (b : ℕ → HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (f : DiskHardySpace p) (N : ℕ) :
    f = (∑ n ∈ Finset.range N,
      hardyMulOp p (hardyPartialProd b n)
        (hardyQ p hp (b n) (hardyCoAnalyticToeplitz p hp (hardyPartialProd b n) f))) +
      hardyMulOp p (hardyPartialProd b N)
        (hardyCoAnalyticToeplitz p hp (hardyPartialProd b N) f) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, hardyPartialProd_zero,
      hardyMulOp_one, ContinuousLinearMap.id_apply]
    simp [hardyCoAnalyticToeplitz]
  | succ k ih =>
    have hstep := hardy_step0 p hp (b k) (hardyCoAnalyticToeplitz p hp (hardyPartialProd b k) f)
    have hcomp := (hardyCoAnalyticToeplitz_comp p hp (b k) (hardyPartialProd b k)).2
    have hcomp_apply :
        hardyCoAnalyticToeplitz p hp (b k)
          (hardyCoAnalyticToeplitz p hp (hardyPartialProd b k) f) =
        hardyCoAnalyticToeplitz p hp (hardyPartialProd b (k + 1)) f := by
      change (hardyCoAnalyticToeplitz p hp (b k)).comp
        (hardyCoAnalyticToeplitz p hp (hardyPartialProd b k)) f = _
      rw [hcomp, mul_comm (b k), ← hardyPartialProd_succ]
    rw [hcomp_apply] at hstep
    have hmul_step := congrArg (hardyMulOp p (hardyPartialProd b k)) hstep
    rw [map_add] at hmul_step
    change _ = _ + (hardyMulOp p (hardyPartialProd b k)).comp (hardyMulOp p (b k)) _ at hmul_step
    rw [← hardyMulOp_mul, ← hardyPartialProd_succ] at hmul_step
    rw [Finset.sum_range_succ, add_assoc, ← hmul_step, ← ih]

/-- **Equation (3.7)** (`main.tex:333-335`): two-step expansion
$f = Q_{b_0} f + b_0 Q_{b_1} T_{\overline{b_0}} f + b_0 b_1 T_{\overline{b_0 b_1}} f$. -/
theorem hardy_step3 (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (b : ℕ → HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (f : DiskHardySpace p) :
    f = hardyQ p hp (b 0) f +
      hardyMulOp p (b 0) (hardyQ p hp (b 1) (hardyCoAnalyticToeplitz p hp (b 0) f)) +
      hardyMulOp p (b 0 * b 1) (hardyCoAnalyticToeplitz p hp (b 0 * b 1) f) := by
  have h2 := hardy_partial_expansion p hp b f 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h2
  simpa [hardyPartialProd_zero, hardyPartialProd_succ, hardyMulOp_one,
    hardyCoAnalyticToeplitz] using h2

end PartialProductsAndExpansions

section ConvergenceTheorems

local instance instHardyExpConvZeroLtOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private lemma norm_le_one_of_tendsto_pointwise
    {b : ℕ → HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} (hb : ∀ n, ‖b n‖ ≤ 1)
    {B : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)}
    (hlim : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Tendsto (fun n ↦ bcfZeroExtend (hardyPartialProd b n).1 z)
        atTop (𝓝 (bcfZeroExtend B.1 z))) :
    ‖B‖ ≤ 1 := by
  refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun z ↦ ?_
  have h1 : Tendsto (fun n ↦ ‖bcfZeroExtend (hardyPartialProd b n).1 z.1‖)
      atTop (𝓝 ‖bcfZeroExtend B.1 z.1‖) :=
    (hlim z.1 z.2).norm
  have hle : ‖bcfZeroExtend B.1 z.1‖ ≤ 1 := le_of_tendsto h1 (Eventually.of_forall fun n ↦
    (norm_bcfZeroExtend_le_norm (hardyPartialProd b n) z.1).trans
      (norm_hardyPartialProd_le_one hb n))
  rw [bcfZeroExtend_of_mem _ z.2] at hle
  exact hle

private lemma tendsto_hardyCoAnalyticToeplitz_of_pointwise (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    {b : ℕ → HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} (hb : ∀ n, ‖b n‖ ≤ 1)
    {B : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} (hB : ‖B‖ ≤ 1)
    (hlim : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Tendsto (fun n ↦ bcfZeroExtend (hardyPartialProd b n).1 z)
        atTop (𝓝 (bcfZeroExtend B.1 z)))
    (g : DiskHardySpace p) :
    Tendsto (fun N : ℕ ↦ hardyCoAnalyticToeplitz p hp (hardyPartialProd b N) g)
      atTop (𝓝 (hardyCoAnalyticToeplitz p hp B g)) := by
  have hspan : ∀ q ∈ Submodule.span ℂ
      {cauchyKernel p w hw | (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1)},
      Tendsto (fun N : ℕ ↦ hardyCoAnalyticToeplitz p hp (hardyPartialProd b N) q)
        atTop (𝓝 (hardyCoAnalyticToeplitz p hp B q)) := fun q hq ↦ by
    induction hq using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨w, hw, rfl⟩ := hm
      simp_rw [hardyCoAnalyticToeplitz_cauchyKernel p hp _ hw]
      exact (continuous_star.tendsto _ |>.comp (hlim w hw)).smul_const _
    | zero => simp
    | add x y _ _ hx hy => simpa only [map_add] using hx.add hy
    | smul c x _ hx => simpa only [map_smul] using hx.const_smul c
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcp_pos : (0 : ℝ) < rieszProjConst p := rieszProjConst_pos hp
  obtain ⟨q, hq_mem, hq_dist⟩ := Metric.mem_closure_iff.mp (dense_span_cauchyKernel p g)
    (ε / (4 * rieszProjConst p)) (by positivity)
  rw [dist_eq_norm] at hq_dist
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hspan q hq_mem) (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [dist_eq_norm]
  have hdiff_split :
      hardyCoAnalyticToeplitz p hp (hardyPartialProd b N) g - hardyCoAnalyticToeplitz p hp B g =
        hardyCoAnalyticToeplitz p hp (hardyPartialProd b N) (g - q) -
          hardyCoAnalyticToeplitz p hp B (g - q) +
          (hardyCoAnalyticToeplitz p hp (hardyPartialProd b N) q -
            hardyCoAnalyticToeplitz p hp B q) := by
    simp only [map_sub]; abel
  have h1 : ‖hardyCoAnalyticToeplitz p hp (hardyPartialProd b N) (g - q)‖ < ε / 4 := by
    calc ‖hardyCoAnalyticToeplitz p hp (hardyPartialProd b N) (g - q)‖
        ≤ ‖hardyCoAnalyticToeplitz p hp (hardyPartialProd b N)‖ * ‖g - q‖ :=
          (hardyCoAnalyticToeplitz p hp _).le_opNorm _
      _ ≤ (rieszProjConst p * ‖hardyPartialProd b N‖) * ‖g - q‖ :=
          mul_le_mul_of_nonneg_right (norm_hardyCoAnalyticToeplitz_le p hp _) (norm_nonneg _)
      _ ≤ (rieszProjConst p * 1) * ‖g - q‖ := by
          gcongr; exact norm_hardyPartialProd_le_one hb N
      _ < (rieszProjConst p * 1) * (ε / (4 * rieszProjConst p)) := by
          rw [mul_one]
          exact mul_lt_mul_of_pos_left hq_dist hcp_pos
      _ = ε / 4 := by field_simp [hcp_pos.ne']
  have h2 : ‖hardyCoAnalyticToeplitz p hp B (g - q)‖ < ε / 4 := by
    calc ‖hardyCoAnalyticToeplitz p hp B (g - q)‖
        ≤ ‖hardyCoAnalyticToeplitz p hp B‖ * ‖g - q‖ :=
          (hardyCoAnalyticToeplitz p hp B).le_opNorm _
      _ ≤ (rieszProjConst p * ‖B‖) * ‖g - q‖ :=
          mul_le_mul_of_nonneg_right (norm_hardyCoAnalyticToeplitz_le p hp B) (norm_nonneg _)
      _ ≤ (rieszProjConst p * 1) * ‖g - q‖ := by gcongr
      _ < (rieszProjConst p * 1) * (ε / (4 * rieszProjConst p)) := by
          rw [mul_one]
          exact mul_lt_mul_of_pos_left hq_dist hcp_pos
      _ = ε / 4 := by field_simp [hcp_pos.ne']
  have h3 : ‖hardyCoAnalyticToeplitz p hp (hardyPartialProd b N) q -
      hardyCoAnalyticToeplitz p hp B q‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN₀ N hN
  rw [hdiff_split]
  calc ‖hardyCoAnalyticToeplitz p hp (hardyPartialProd b N) (g - q) -
          hardyCoAnalyticToeplitz p hp B (g - q) +
          (hardyCoAnalyticToeplitz p hp (hardyPartialProd b N) q -
            hardyCoAnalyticToeplitz p hp B q)‖
      ≤ ‖hardyCoAnalyticToeplitz p hp (hardyPartialProd b N) (g - q)‖ +
          ‖hardyCoAnalyticToeplitz p hp B (g - q)‖ +
          ‖hardyCoAnalyticToeplitz p hp (hardyPartialProd b N) q -
            hardyCoAnalyticToeplitz p hp B q‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ < ε / 4 + ε / 4 + ε / 2 := add_lt_add (add_lt_add h1 h2) h3
    _ = ε := by ring

/-- **Theorem 3.8** (`main.tex:341-411`): if `(b n)` lies in the closed unit ball of
$H^\infty_b(\mathbb{D})$ and $B_n(z) \to 0$ pointwise on $\mathbb{D}$, then
$f = \sum_{n=0}^\infty B_n Q_{b_n} T_{\overline{B_n}} f$ in `DiskHardySpace p` for every
$1 < p < \infty$. -/
theorem hardy_conv_one (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (b : ℕ → HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (hb : ∀ n, ‖b n‖ ≤ 1)
    (hlim : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Tendsto (fun n ↦ bcfZeroExtend (hardyPartialProd b n).1 z) atTop (𝓝 0))
    (f : DiskHardySpace p) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      hardyMulOp p (hardyPartialProd b n)
        (hardyQ p hp (b n) (hardyCoAnalyticToeplitz p hp (hardyPartialProd b n) f)))
      atTop (𝓝 f) := by
  have hB0 : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Tendsto (fun n ↦ bcfZeroExtend (hardyPartialProd b n).1 z)
        atTop (𝓝 (bcfZeroExtend (0 : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)).1 z)) := by
    intro z hz
    simpa [bcfZeroExtend_of_mem _ hz] using hlim z hz
  have ht_co := tendsto_hardyCoAnalyticToeplitz_of_pointwise p hp hb
    (by simp : ‖(0 : HInftyBanachAlg (Metric.ball (0 : ℂ) 1))‖ ≤ 1) hB0 f
  have hzero_co : hardyCoAnalyticToeplitz p hp 0 f = 0 := by
    simp [hardyCoAnalyticToeplitz]
  rw [hzero_co] at ht_co
  have htail : Tendsto (fun N : ℕ ↦ hardyMulOp p (hardyPartialProd b N)
      (hardyCoAnalyticToeplitz p hp (hardyPartialProd b N) f)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun N ↦ norm_nonneg _) (fun N ↦ ?_)
      (tendsto_zero_iff_norm_tendsto_zero.mp ht_co)
    calc ‖hardyMulOp p (hardyPartialProd b N)
            (hardyCoAnalyticToeplitz p hp (hardyPartialProd b N) f)‖
        ≤ ‖hardyPartialProd b N‖ *
            ‖hardyCoAnalyticToeplitz p hp (hardyPartialProd b N) f‖ :=
          norm_hardyMulOp_apply_le p _ _
      _ ≤ 1 * ‖hardyCoAnalyticToeplitz p hp (hardyPartialProd b N) f‖ :=
          mul_le_mul_of_nonneg_right (norm_hardyPartialProd_le_one hb N) (norm_nonneg _)
      _ = ‖hardyCoAnalyticToeplitz p hp (hardyPartialProd b N) f‖ := one_mul _
  have hsum_eq : (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      hardyMulOp p (hardyPartialProd b n)
        (hardyQ p hp (b n) (hardyCoAnalyticToeplitz p hp (hardyPartialProd b n) f))) =
      fun N : ℕ ↦ f - hardyMulOp p (hardyPartialProd b N)
        (hardyCoAnalyticToeplitz p hp (hardyPartialProd b N) f) := by
    funext N
    exact eq_sub_of_add_eq (hardy_partial_expansion p hp b f N).symm
  rw [hsum_eq]
  simpa using tendsto_const_nhds.sub htail

private lemma hardyP_two_loewner_diff_norm_sq
    {b : ℕ → HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} (hb : ∀ n, ‖b n‖ ≤ 1)
    {N M : ℕ} (hNM : N ≤ M) (g : DiskHardySpace 2) :
    ‖hardyP 2 (by norm_num) (hardyPartialProd b N) g -
        hardyP 2 (by norm_num) (hardyPartialProd b M) g‖ ^ 2 ≤
      ‖hardyCoAnalyticToeplitz 2 (by norm_num) (hardyPartialProd b N) g‖ ^ 2 -
        ‖hardyCoAnalyticToeplitz 2 (by norm_num) (hardyPartialProd b M) g‖ ^ 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNM
  let PN := hardyP 2 (by norm_num) (hardyPartialProd b N)
  let PM := hardyP 2 (by norm_num) (hardyPartialProd b (N + d))
  let TN_star := hardyCoAnalyticToeplitz 2 (by norm_num) (hardyPartialProd b N)
  let TM_star := hardyCoAnalyticToeplitz 2 (by norm_num) (hardyPartialProd b (N + d))
  let R := hardyTailProd b N d
  have hBM : hardyPartialProd b (N + d) = hardyPartialProd b N * R :=
    hardyPartialProd_add b N d
  have hR : ‖R‖ ≤ 1 := norm_hardyTailProd_le_one hb N d
  have hTM_fac : ∀ u : DiskHardySpace 2,
      TM_star u = hardyCoAnalyticToeplitz 2 (by norm_num) R (TN_star u) := fun u ↦ by
    change hardyCoAnalyticToeplitz 2 (by norm_num) (hardyPartialProd b (N + d)) u = _
    rw [hBM, ← (hardyCoAnalyticToeplitz_comp 2 (by norm_num) (hardyPartialProd b N) R).2,
      (hardyCoAnalyticToeplitz_comp 2 (by norm_num) (hardyPartialProd b N) R).1,
      ContinuousLinearMap.comp_apply]
  have hnorm_TM : ∀ u : DiskHardySpace 2, ‖TM_star u‖ ≤ ‖TN_star u‖ := fun u ↦ by
    rw [hTM_fac u]
    have h1 := (hardyCoAnalyticToeplitz 2 (by norm_num) R).le_opNorm (TN_star u)
    have h2 : ‖hardyCoAnalyticToeplitz 2 (by norm_num) R‖ ≤ 1 := by
      refine (norm_toeplitz_two_le _).trans ?_
      rw [norm_star, HInftyBanachAlg.norm_toHardyMultiplierLp]
      exact hR
    exact h1.trans (mul_le_of_le_one_left (norm_nonneg _) h2)
  have hnorm_TN : ∀ u : DiskHardySpace 2, ‖TN_star u‖ ≤ ‖u‖ := fun u ↦ by
    have h1 := TN_star.le_opNorm u
    have h2 : ‖TN_star‖ ≤ 1 := by
      refine (norm_toeplitz_two_le _).trans ?_
      rw [norm_star, HInftyBanachAlg.norm_toHardyMultiplierLp]
      exact norm_hardyPartialProd_le_one hb N
    exact h1.trans (mul_le_of_le_one_left (norm_nonneg u) h2)
  let D : DiskHardySpace 2 →L[ℂ] DiskHardySpace 2 := PN - PM
  have hinner_P : ∀ (A : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (u v : DiskHardySpace 2),
      ⟪toHardySpace u, toHardySpace (hardyP 2 (by norm_num) A v)⟫_ℂ =
        ⟪toHardySpace (hardyCoAnalyticToeplitz 2 (by norm_num) A u),
          toHardySpace (hardyCoAnalyticToeplitz 2 (by norm_num) A v)⟫_ℂ := fun A u v ↦ by
    simp only [hardyP, ContinuousLinearMap.comp_apply, inner_toHardySpace_hardyAnalytic_left]
  have hsym_P : ∀ (A : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (u v : DiskHardySpace 2),
      ⟪toHardySpace u, toHardySpace (hardyP 2 (by norm_num) A v)⟫_ℂ =
        ⟪toHardySpace (hardyP 2 (by norm_num) A u), toHardySpace v⟫_ℂ := fun A u v ↦ by
    dsimp only [hardyP, ContinuousLinearMap.comp_apply]
    rw [inner_toHardySpace_hardyAnalytic_left, inner_toHardySpace_hardyCoAnalytic_left]
  have hsym_D : ∀ u v : DiskHardySpace 2,
      ⟪toHardySpace u, toHardySpace (D v)⟫_ℂ = ⟪toHardySpace (D u), toHardySpace v⟫_ℂ :=
    fun u v ↦ by
      simp only [D, _root_.sub_apply, map_sub, inner_sub_right, inner_sub_left]
      dsimp only [PN, PM]
      rw [hsym_P, hsym_P]
  have hD_eq : ∀ u : DiskHardySpace 2,
      ⟪toHardySpace u, toHardySpace (D u)⟫_ℂ =
        ((‖TN_star u‖ ^ 2 - ‖TM_star u‖ ^ 2 : ℝ) : ℂ) := fun u ↦ by
    simp only [D, _root_.sub_apply, map_sub, inner_sub_right]
    dsimp only [PN, PM, TN_star, TM_star]
    rw [hinner_P, hinner_P, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
      toHardySpace.norm_map, toHardySpace.norm_map]
    push_cast; rfl
  have hbound_D : ∀ u : DiskHardySpace 2, ∃ r : ℝ, 0 ≤ r ∧ r ≤ ‖u‖ ^ 2 ∧
      ⟪toHardySpace u, toHardySpace (D u)⟫_ℂ = (r : ℂ) := fun u ↦ by
    refine ⟨‖TN_star u‖ ^ 2 - ‖TM_star u‖ ^ 2, ?_, ?_, hD_eq u⟩
    · nlinarith [hnorm_TM u, norm_nonneg (TM_star u), norm_nonneg (TN_star u)]
    · have hsq : ‖TN_star u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        nlinarith [hnorm_TN u, norm_nonneg (TN_star u), norm_nonneg u]
      linarith [sq_nonneg ‖TM_star u‖]
  have hle := norm_sq_le_of_selfAdjoint_between_zero_one D hsym_D hbound_D g
  rw [hD_eq g, Complex.ofReal_re] at hle
  exact hle

private lemma tendsto_hardyP_two_of_pointwise
    {b : ℕ → HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} (hb : ∀ n, ‖b n‖ ≤ 1)
    {B : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} (hB : ‖B‖ ≤ 1)
    (hlim : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Tendsto (fun n ↦ bcfZeroExtend (hardyPartialProd b n).1 z)
        atTop (𝓝 (bcfZeroExtend B.1 z)))
    (g : DiskHardySpace 2) :
    Tendsto (fun N : ℕ ↦ hardyP 2 (by norm_num) (hardyPartialProd b N) g)
      atTop (𝓝 (hardyP 2 (by norm_num) B g)) := by
  have hco := tendsto_hardyCoAnalyticToeplitz_of_pointwise 2 (by norm_num) hb hB hlim g
  have hsq : Tendsto (fun N : ℕ ↦
      ‖hardyCoAnalyticToeplitz 2 (by norm_num) (hardyPartialProd b N) g‖ ^ 2)
      atTop (𝓝 (‖hardyCoAnalyticToeplitz 2 (by norm_num) B g‖ ^ 2)) :=
    (hco.norm).pow 2
  have hcauchy_P : CauchySeq (fun N : ℕ ↦ hardyP 2 (by norm_num) (hardyPartialProd b N) g) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hsq.cauchySeq (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N₀, fun N hN M hM ↦ ?_⟩
    have hdiff_sq : ‖hardyP 2 (by norm_num) (hardyPartialProd b N) g -
        hardyP 2 (by norm_num) (hardyPartialProd b M) g‖ ^ 2 < ε ^ 2 := by
      rcases le_total N M with hNM | hMN
      · exact (hardyP_two_loewner_diff_norm_sq hb hNM g).trans_lt (by
          have hd := hN₀ N hN M hM
          rw [Real.dist_eq] at hd
          exact (le_abs_self _).trans_lt hd)
      · rw [norm_sub_rev]
        exact (hardyP_two_loewner_diff_norm_sq hb hMN g).trans_lt (by
          have hd := hN₀ M hM N hN
          rw [Real.dist_eq] at hd
          exact (le_abs_self _).trans_lt hd)
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (hardyP 2 (by norm_num) (hardyPartialProd b N) g -
      hardyP 2 (by norm_num) (hardyPartialProd b M) g)]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy_P
  suffices hLeq : L = hardyP 2 (by norm_num) B g by rwa [← hLeq]
  refine DiskHardySpace.ext fun w hw ↦ ?_
  have hw_L : Tendsto (fun N : ℕ ↦ hardyP 2 (by norm_num) (hardyPartialProd b N) g w)
      atTop (𝓝 (L w)) :=
    ((evalCLM 2 w hw).continuous.tendsto L).comp hL
  have hw_co : Tendsto
      (fun N : ℕ ↦ hardyCoAnalyticToeplitz 2 (by norm_num) (hardyPartialProd b N) g w)
      atTop (𝓝 (hardyCoAnalyticToeplitz 2 (by norm_num) B g w)) :=
    ((evalCLM 2 w hw).continuous.tendsto _).comp hco
  have hw_prod : Tendsto (fun N : ℕ ↦ hardyP 2 (by norm_num) (hardyPartialProd b N) g w)
      atTop (𝓝 (hardyP 2 (by norm_num) B g w)) := by
    have heq : ∀ A : HInftyBanachAlg (Metric.ball (0 : ℂ) 1),
        hardyP 2 (by norm_num) A g w =
          bcfZeroExtend A.1 w * hardyCoAnalyticToeplitz 2 (by norm_num) A g w := fun A ↦ by
      simp only [hardyP, ContinuousLinearMap.comp_apply,
        hardyAnalyticToeplitz_apply_of_mem 2 (by norm_num) A _ hw]
    simp_rw [heq]
    exact (hlim w hw).mul hw_co
  exact tendsto_nhds_unique hw_L hw_prod

private lemma tendsto_hardyMulOp_monomial_of_tendsto_cauchyKernel_two
    (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    {b : ℕ → HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} (hb : ∀ n, ‖b n‖ ≤ 1)
    {B : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} (hB : ‖B‖ ≤ 1)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1)
    (hk_lim : Tendsto (fun N : ℕ ↦ hardyMulOp 2 (hardyPartialProd b N) (cauchyKernel 2 w hw))
      atTop (𝓝 (hardyMulOp 2 B (cauchyKernel 2 w hw))))
    (m : ℕ) :
    Tendsto (fun N : ℕ ↦ hardyMulOp p (hardyPartialProd b N) (monomial p m))
      atTop (𝓝 (hardyMulOp p B (monomial p m))) := by
  have hk_bd : Tendsto (fun N : ℕ ↦
      ‖(HInftyBanachAlg.toHardyMultiplierLp (hardyPartialProd b N) -
          HInftyBanachAlg.toHardyMultiplierLp B) • boundaryLp 2 (cauchyKernel 2 w hw)‖)
      atTop (𝓝 0) := by
    have hnorm : Tendsto (fun N : ℕ ↦
        ‖hardyMulOp 2 (hardyPartialProd b N) (cauchyKernel 2 w hw) -
          hardyMulOp 2 B (cauchyKernel 2 w hw)‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hk_lim
    refine hnorm.congr fun N ↦ ?_
    rw [← (boundaryLp 2).norm_map, map_sub, boundaryLp_hardyMulOp 2 (by norm_num),
      boundaryLp_hardyMulOp 2 (by norm_num), ← lp_sub_smul]
  have heLp_l2_le : ∀ N : ℕ,
      eLpNorm (⇑(HInftyBanachAlg.toHardyMultiplierLp (hardyPartialProd b N) -
        HInftyBanachAlg.toHardyMultiplierLp B)) 2 unitCircleMeasure ≤
      2 * eLpNorm (⇑((HInftyBanachAlg.toHardyMultiplierLp (hardyPartialProd b N) -
        HInftyBanachAlg.toHardyMultiplierLp B) • boundaryLp 2 (cauchyKernel 2 w hw)))
        2 unitCircleMeasure := fun N ↦ by
    set φ := HInftyBanachAlg.toHardyMultiplierLp (hardyPartialProd b N) -
      HInftyBanachAlg.toHardyMultiplierLp B
    have hpt : ∀ᵐ θ ∂unitCircleMeasure,
        ‖(φ : AddCircle (1 : ℝ) → ℂ) θ‖ ≤
          ‖(2 : ℝ) • ((φ • boundaryLp 2 (cauchyKernel 2 w hw) :
            Lp ℂ (ENNReal.ofReal 2) unitCircleMeasure) : AddCircle (1 : ℝ) → ℂ) θ‖ := by
      filter_upwards [Lp.coeFn_lpSMul (r := ENNReal.ofReal 2) φ
          (boundaryLp 2 (cauchyKernel 2 w hw)),
        boundaryLp_cauchyKernel_ae 2 hw] with θ hsm hk
      rw [hsm, Pi.smul_apply', hk, smul_eq_mul, norm_smul, Real.norm_of_nonneg zero_le_two,
        norm_mul, norm_inv]
      have hden_le : ‖1 - star w * circleChar θ‖ ≤ 2 := by
        have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
        calc ‖1 - star w * circleChar θ‖
            ≤ ‖(1 : ℂ)‖ + ‖star w * circleChar θ‖ := norm_sub_le _ _
          _ = 1 + ‖w‖ := by rw [norm_one, norm_mul, norm_star, norm_circleChar, mul_one]
          _ ≤ 2 := by linarith
      have hden_pos : 0 < ‖1 - star w * circleChar θ‖ := by
        have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
        have htri := norm_sub_norm_le (1 : ℂ) (star w * circleChar θ)
        rw [norm_one, norm_mul, norm_star, norm_circleChar, mul_one] at htri
        linarith
      calc ‖(φ : AddCircle (1 : ℝ) → ℂ) θ‖
          = 2 * (2⁻¹ * ‖(φ : AddCircle (1 : ℝ) → ℂ) θ‖) := by ring
        _ ≤ 2 * (‖1 - star w * circleChar θ‖⁻¹ * ‖(φ : AddCircle (1 : ℝ) → ℂ) θ‖) := by
            gcongr
        _ = 2 * (‖(φ : AddCircle (1 : ℝ) → ℂ) θ‖ * ‖1 - star w * circleChar θ‖⁻¹) := by ring
    have hmono := eLpNorm_mono_ae (p := 2) (μ := unitCircleMeasure)
      (Lp.aestronglyMeasurable φ) hpt
    refine hmono.trans_eq ?_
    change eLpNorm ((2 : ℝ) • ⇑(φ • boundaryLp 2 (cauchyKernel 2 w hw))) 2 unitCircleMeasure = _
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal zero_le_two]
    norm_num
  have hnorm_l2_le : ∀ N : ℕ,
      (eLpNorm (⇑(HInftyBanachAlg.toHardyMultiplierLp (hardyPartialProd b N) -
        HInftyBanachAlg.toHardyMultiplierLp B)) 2 unitCircleMeasure).toReal ≤
      2 * ‖(HInftyBanachAlg.toHardyMultiplierLp (hardyPartialProd b N) -
        HInftyBanachAlg.toHardyMultiplierLp B) • boundaryLp 2 (cauchyKernel 2 w hw)‖ := fun N ↦ by
    have hfin : eLpNorm (⇑((HInftyBanachAlg.toHardyMultiplierLp (hardyPartialProd b N) -
        HInftyBanachAlg.toHardyMultiplierLp B) • boundaryLp 2 (cauchyKernel 2 w hw)))
        2 unitCircleMeasure ≠ ⊤ := by
      rw [← ENNReal.ofReal_ofNat (n := 2)]
      exact (Lp.memLp _).eLpNorm_ne_top
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hfin) (heLp_l2_le N)
    rw [ENNReal.toReal_mul, show (2 : ℝ≥0∞).toReal = 2 by norm_num,
      show (eLpNorm (⇑((HInftyBanachAlg.toHardyMultiplierLp (hardyPartialProd b N) -
        HInftyBanachAlg.toHardyMultiplierLp B) • boundaryLp 2 (cauchyKernel 2 w hw)))
        2 unitCircleMeasure).toReal =
          ‖(HInftyBanachAlg.toHardyMultiplierLp (hardyPartialProd b N) -
            HInftyBanachAlg.toHardyMultiplierLp B) • boundaryLp 2 (cauchyKernel 2 w hw)‖ by
        rw [Lp.norm_def]; congr 2; norm_num] at hto
    exact hto
  have hnorm_l2_tend : Tendsto (fun N : ℕ ↦
      (eLpNorm (⇑(HInftyBanachAlg.toHardyMultiplierLp (hardyPartialProd b N) -
        HInftyBanachAlg.toHardyMultiplierLp B)) 2 unitCircleMeasure).toReal) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) hnorm_l2_le
      (by simpa using hk_bd.const_mul 2)
  have hp_eq : ∀ N : ℕ,
      ‖hardyMulOp p (hardyPartialProd b N) (monomial p m) -
        hardyMulOp p B (monomial p m)‖ =
      (eLpNorm (⇑(HInftyBanachAlg.toHardyMultiplierLp (hardyPartialProd b N) -
        HInftyBanachAlg.toHardyMultiplierLp B)) (ENNReal.ofReal p)
        unitCircleMeasure).toReal := fun N ↦ by
    set φ := HInftyBanachAlg.toHardyMultiplierLp (hardyPartialProd b N) -
      HInftyBanachAlg.toHardyMultiplierLp B
    rw [← (boundaryLp p).norm_map, map_sub, boundaryLp_hardyMulOp p hp,
      boundaryLp_hardyMulOp p hp, ← lp_sub_smul, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable φ) ?_
    have hfour : (fourierLp (T := 1) (ENNReal.ofReal p) (m : ℤ) :
        AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure] ⇑(fourier (T := 1) (m : ℤ)) :=
      ae_unitCircle_iff.mpr (coeFn_fourierLp (T := 1) (ENNReal.ofReal p) (m : ℤ))
    filter_upwards [Lp.coeFn_lpSMul (r := ENNReal.ofReal p) φ (boundaryLp p (monomial p m)),
      show (boundaryLp p (monomial p m) : AddCircle (1 : ℝ) → ℂ) =ᵐ[unitCircleMeasure]
        ⇑(fourier (T := 1) (m : ℤ)) by rw [boundaryLp_monomial]; exact hfour] with θ h1 h2
    rw [h1, Pi.smul_apply', h2, smul_eq_mul, norm_mul, fourier_apply, Circle.norm_coe, mul_one]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [hp_eq]
  rcases le_or_gt p 2 with hp2 | hp2
  · refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun N ↦ ?_) hnorm_l2_tend
    have hprob : IsProbabilityMeasure unitCircleMeasure := by
      rw [unitCircleMeasure_def]; infer_instance
    refine ENNReal.toReal_mono ?_ ?_
    · have hmem : MemLp (⇑(HInftyBanachAlg.toHardyMultiplierLp (hardyPartialProd b N) -
          HInftyBanachAlg.toHardyMultiplierLp B)) 2 unitCircleMeasure :=
        (Lp.memLp _).mono_exponent le_top
      exact hmem.eLpNorm_ne_top
    · exact eLpNorm_le_eLpNorm_of_exponent_le
        (by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hp2)
  · have hp0 : 0 < p := by linarith
    have hp2_nn : 0 ≤ p - 2 := by linarith
    have heLp_p_pow : ∀ N : ℕ,
        (eLpNorm (⇑(HInftyBanachAlg.toHardyMultiplierLp (hardyPartialProd b N) -
          HInftyBanachAlg.toHardyMultiplierLp B)) (ENNReal.ofReal p)
          unitCircleMeasure).toReal ^ p ≤
        (2 : ℝ) ^ (p - 2) *
          (eLpNorm (⇑(HInftyBanachAlg.toHardyMultiplierLp (hardyPartialProd b N) -
            HInftyBanachAlg.toHardyMultiplierLp B)) 2 unitCircleMeasure).toReal ^ 2 := fun N ↦ by
      set φ := HInftyBanachAlg.toHardyMultiplierLp (hardyPartialProd b N) -
        HInftyBanachAlg.toHardyMultiplierLp B
      have hae_bd : ∀ᵐ θ ∂unitCircleMeasure, ‖(φ : AddCircle (1 : ℝ) → ℂ) θ‖ₑ ≤ 2 := by
        have hφ_norm : ‖φ‖ ≤ 2 := by
          calc ‖φ‖ ≤ ‖HInftyBanachAlg.toHardyMultiplierLp (hardyPartialProd b N)‖ +
                ‖HInftyBanachAlg.toHardyMultiplierLp B‖ := norm_sub_le _ _
            _ = ‖hardyPartialProd b N‖ + ‖B‖ := by
                simp only [HInftyBanachAlg.norm_toHardyMultiplierLp]
            _ ≤ 1 + 1 := add_le_add (norm_hardyPartialProd_le_one hb N) hB
            _ = 2 := one_add_one_eq_two
        have hae := ae_le_eLpNormEssSup (f := (φ : AddCircle (1 : ℝ) → ℂ)) (μ := unitCircleMeasure)
        filter_upwards [hae] with θ hθ
        refine hθ.trans (eLpNormEssSup_le_eLpNorm_top.trans ?_)
        rw [← Lp.eNorm_def, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hφ_norm |>.trans_eq (by norm_num)
      have hlint_le :
          ∫⁻ θ, ‖(φ : AddCircle (1 : ℝ) → ℂ) θ‖ₑ ^ p ∂unitCircleMeasure ≤
            (2 : ℝ≥0∞) ^ (p - 2) *
              ∫⁻ θ, ‖(φ : AddCircle (1 : ℝ) → ℂ) θ‖ₑ ^ (2 : ℝ) ∂unitCircleMeasure := by
        rw [← lintegral_const_mul'' _ ((Lp.aestronglyMeasurable φ).eNorm.pow_const _)]
        refine lintegral_mono_ae (hae_bd.mono fun θ hθ ↦ ?_)
        conv_lhs =>
          rw [show p = 2 + (p - 2) by ring,
            ENNReal.rpow_add_of_nonneg 2 (p - 2) zero_le_two hp2_nn, mul_comm]
        exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hθ hp2_nn) (by positivity)
      have heLp_p_eq :
          eLpNorm (φ : AddCircle (1 : ℝ) → ℂ) (ENNReal.ofReal p) unitCircleMeasure =
            (∫⁻ θ, ‖(φ : AddCircle (1 : ℝ) → ℂ) θ‖ₑ ^ p ∂unitCircleMeasure) ^ (1 / p) := by
        rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
          (Lp.aestronglyMeasurable φ), eLpNorm', ENNReal.toReal_ofReal hp0.le]
      have heLp_2_eq :
          eLpNorm (φ : AddCircle (1 : ℝ) → ℂ) 2 unitCircleMeasure =
            (∫⁻ θ, ‖(φ : AddCircle (1 : ℝ) → ℂ) θ‖ₑ ^ (2 : ℝ) ∂unitCircleMeasure) ^
              (1 / (2 : ℝ)) := by
        rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable φ),
          eLpNorm', ENNReal.toReal_ofNat]
      have h2_mem : MemLp (φ : AddCircle (1 : ℝ) → ℂ) 2 unitCircleMeasure :=
        (Lp.memLp φ).mono_exponent le_top
      have hpow_le :
          (eLpNorm (φ : AddCircle (1 : ℝ) → ℂ) (ENNReal.ofReal p) unitCircleMeasure) ^ p ≤
            (2 : ℝ≥0∞) ^ (p - 2) *
              (eLpNorm (φ : AddCircle (1 : ℝ) → ℂ) 2 unitCircleMeasure) ^ (2 : ℝ) := by
        rw [heLp_p_eq, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
        refine hlint_le.trans_eq ?_
        congr 1
        rw [heLp_2_eq, ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one]
      have hto := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp2_nn (by norm_num))
          (ENNReal.rpow_ne_top_of_nonneg zero_le_two h2_mem.eLpNorm_ne_top)) hpow_le
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
        ← ENNReal.toReal_rpow, show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] at hto
      exact hto
    have hpow_tend : Tendsto (fun N : ℕ ↦
        (eLpNorm (⇑(HInftyBanachAlg.toHardyMultiplierLp (hardyPartialProd b N) -
          HInftyBanachAlg.toHardyMultiplierLp B)) (ENNReal.ofReal p)
          unitCircleMeasure).toReal ^ p) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _) heLp_p_pow
        (by simpa using (hnorm_l2_tend.pow 2).const_mul ((2 : ℝ) ^ (p - 2)))
    have hinv := ((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / p)).tendsto 0).comp
      hpow_tend
    rw [Real.zero_rpow (by positivity)] at hinv
    refine hinv.congr fun N ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- **Theorem 3.9 (pointwise-limit form)** (`main.tex:421-438`): if `(b n)` lies in the closed
unit ball of $H^\infty_b(\mathbb{D})$ and $B_n(z) \to B(z)$ pointwise on $\mathbb{D}$ for some
$B \in H^\infty_b(\mathbb{D})$, then
$f = B T_{\overline{B}} f + \sum_{n=0}^\infty B_n Q_{b_n} T_{\overline{B_n}} f$ in
`DiskHardySpace p` for every $1 < p < \infty$. -/
theorem hardy_conv_two_of_tendsto_pointwise (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (b : ℕ → HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (hb : ∀ n, ‖b n‖ ≤ 1)
    (B : HInftyBanachAlg (Metric.ball (0 : ℂ) 1))
    (hlim : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Tendsto (fun n ↦ bcfZeroExtend (hardyPartialProd b n).1 z)
        atTop (𝓝 (bcfZeroExtend B.1 z)))
    (f : DiskHardySpace p) :
    Tendsto (fun N : ℕ ↦ hardyMulOp p B (hardyCoAnalyticToeplitz p hp B f) +
        ∑ n ∈ Finset.range N,
          hardyMulOp p (hardyPartialProd b n)
            (hardyQ p hp (b n) (hardyCoAnalyticToeplitz p hp (hardyPartialProd b n) f)))
      atTop (𝓝 f) := by
  by_cases hB0 : B = 0
  · subst hB0
    have hlim0 : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        Tendsto (fun n ↦ bcfZeroExtend (hardyPartialProd b n).1 z) atTop (𝓝 0) :=
      fun z hz ↦ by simpa [bcfZeroExtend_of_mem _ hz] using hlim z hz
    have h0 : hardyMulOp p 0 (hardyCoAnalyticToeplitz p hp 0 f) = 0 := by
      simp [hardyCoAnalyticToeplitz]
    simpa [h0] using hardy_conv_one p hp b hb hlim0 f
  · have hB_norm : ‖B‖ ≤ 1 := norm_le_one_of_tendsto_pointwise hb hlim
    obtain ⟨w, hwB⟩ : ∃ w : Metric.ball (0 : ℂ) 1, B.1 w ≠ 0 := by
      by_contra! hzero; exact hB0 (Subtype.ext (BoundedContinuousFunction.ext hzero))
    have hBw : bcfZeroExtend B.1 w.1 ≠ 0 := by rwa [bcfZeroExtend_of_mem _ w.2]
    have hP_kw := tendsto_hardyP_two_of_pointwise hb hB_norm hlim (cauchyKernel 2 w.1 w.2)
    have hk_lim : Tendsto
        (fun N : ℕ ↦ hardyMulOp 2 (hardyPartialProd b N) (cauchyKernel 2 w.1 w.2))
        atTop (𝓝 (hardyMulOp 2 B (cauchyKernel 2 w.1 w.2))) := by
      have heq_P : ∀ (A : HInftyBanachAlg (Metric.ball (0 : ℂ) 1)),
          hardyP 2 (by norm_num) A (cauchyKernel 2 w.1 w.2) =
            star (bcfZeroExtend A.1 w.1) • hardyMulOp 2 A (cauchyKernel 2 w.1 w.2) := fun A ↦ by
        simp only [hardyP, ContinuousLinearMap.comp_apply, hardyAnalyticToeplitz_eq_hardyMulOp,
          hardyCoAnalyticToeplitz_cauchyKernel 2 (by norm_num) A w.2, map_smul]
      simp_rw [heq_P] at hP_kw
      have hinv : Tendsto (fun N : ℕ ↦ (star (bcfZeroExtend (hardyPartialProd b N).1 w.1))⁻¹)
          atTop (𝓝 (star (bcfZeroExtend B.1 w.1))⁻¹) :=
        ((continuous_star.tendsto _).comp (hlim w.1 w.2)).inv₀ (star_ne_zero.mpr hBw)
      have hprod := hinv.smul hP_kw
      rw [inv_smul_smul₀ (star_ne_zero.mpr hBw)] at hprod
      have hev_ne : ∀ᶠ N : ℕ in atTop, star (bcfZeroExtend (hardyPartialProd b N).1 w.1) ≠ 0 :=
        ((continuous_star.tendsto _).comp (hlim w.1 w.2)).eventually_ne (star_ne_zero.mpr hBw)
      exact hprod.congr' (hev_ne.mono fun N hN ↦ inv_smul_smul₀ hN _)
    have hm_lim :=
      tendsto_hardyMulOp_monomial_of_tendsto_cauchyKernel_two p hp hb hB_norm w.2 hk_lim
    have hmul_lim : ∀ h : DiskHardySpace p,
        Tendsto (fun N : ℕ ↦ hardyMulOp p (hardyPartialProd b N) h)
          atTop (𝓝 (hardyMulOp p B h)) := fun h ↦ by
      have hspan : ∀ q ∈ Submodule.span ℂ (Set.range (monomial p)),
          Tendsto (fun N : ℕ ↦ hardyMulOp p (hardyPartialProd b N) q)
            atTop (𝓝 (hardyMulOp p B q)) := fun q hq ↦ by
        induction hq using Submodule.span_induction with
        | mem _ hm => obtain ⟨m, rfl⟩ := hm; exact hm_lim m
        | zero => simp
        | add x y _ _ hx hy => simpa only [map_add] using hx.add hy
        | smul c x _ hx => simpa only [map_smul] using hx.const_smul c
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨q, hq_mem, hq_dist⟩ :=
        Metric.mem_closure_iff.mp (dense_span_monomial p h) (ε / 4) (by positivity)
      rw [dist_eq_norm] at hq_dist
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hspan q hq_mem) (ε / 2) (half_pos hε)
      refine ⟨N₀, fun N hN ↦ ?_⟩
      have h_le : ∀ A : HInftyBanachAlg (Metric.ball (0 : ℂ) 1),
          ‖A‖ ≤ 1 → ‖hardyMulOp p A (h - q)‖ < ε / 4 := fun A hA ↦
        (norm_hardyMulOp_apply_le p A _).trans_lt <|
          (mul_le_of_le_one_left (norm_nonneg _) hA).trans_lt hq_dist
      rw [dist_eq_norm, show hardyMulOp p (hardyPartialProd b N) h - hardyMulOp p B h =
        hardyMulOp p (hardyPartialProd b N) (h - q) - hardyMulOp p B (h - q) +
          (hardyMulOp p (hardyPartialProd b N) q - hardyMulOp p B q) by simp only [map_sub]; abel]
      have h3 : ‖hardyMulOp p (hardyPartialProd b N) q - hardyMulOp p B q‖ < ε / 2 := by
        simpa [dist_eq_norm] using hN₀ N hN
      calc _ ≤ ‖hardyMulOp p (hardyPartialProd b N) (h - q)‖ + ‖hardyMulOp p B (h - q)‖ +
              ‖hardyMulOp p (hardyPartialProd b N) q - hardyMulOp p B q‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        _ < ε / 4 + ε / 4 + ε / 2 :=
            add_lt_add (add_lt_add (h_le _ (norm_hardyPartialProd_le_one hb N)) (h_le _ hB_norm)) h3
        _ = ε := by ring
    have hco_lim := tendsto_hardyCoAnalyticToeplitz_of_pointwise p hp hb hB_norm hlim f
    have hrem_err : Tendsto (fun N : ℕ ↦ hardyMulOp p (hardyPartialProd b N)
        (hardyCoAnalyticToeplitz p hp (hardyPartialProd b N) f -
          hardyCoAnalyticToeplitz p hp B f)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun N ↦ norm_nonneg _) (fun N ↦ ?_)
        (tendsto_iff_norm_sub_tendsto_zero.mp hco_lim)
      exact (norm_hardyMulOp_apply_le p _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (norm_hardyPartialProd_le_one hb N))
    have hrem : Tendsto (fun N : ℕ ↦ hardyMulOp p (hardyPartialProd b N)
        (hardyCoAnalyticToeplitz p hp (hardyPartialProd b N) f))
        atTop (𝓝 (hardyMulOp p B (hardyCoAnalyticToeplitz p hp B f))) := by
      have hadd := (hmul_lim (hardyCoAnalyticToeplitz p hp B f)).add hrem_err
      rw [add_zero] at hadd
      exact hadd.congr fun N ↦ by rw [← map_add, add_sub_cancel]
    have hexp_eq : (fun N : ℕ ↦ hardyMulOp p B (hardyCoAnalyticToeplitz p hp B f) +
        ∑ n ∈ Finset.range N,
          hardyMulOp p (hardyPartialProd b n)
            (hardyQ p hp (b n) (hardyCoAnalyticToeplitz p hp (hardyPartialProd b n) f))) =
        fun N : ℕ ↦ f + (hardyMulOp p B (hardyCoAnalyticToeplitz p hp B f) -
          hardyMulOp p (hardyPartialProd b N)
            (hardyCoAnalyticToeplitz p hp (hardyPartialProd b N) f)) := by
      funext N
      have hexp := hardy_partial_expansion p hp b f N
      conv_rhs => arg 1; rw [hexp]
      abel
    rw [hexp_eq]
    simpa only [sub_self, add_zero] using
      (tendsto_const_nhds.add (tendsto_const_nhds.sub hrem) :
        Tendsto _ atTop (𝓝 (f + (hardyMulOp p B (hardyCoAnalyticToeplitz p hp B f) -
          hardyMulOp p B (hardyCoAnalyticToeplitz p hp B f)))))

/-- **Theorem 3.9** (`main.tex:421-438`): if `(b n)` lies in the closed unit ball of
$H^\infty_b(\mathbb{D})$ and $B_n \to B$ locally uniformly on $\mathbb{D}$ for some
$B \in H^\infty_b(\mathbb{D})$, then
$f = B T_{\overline{B}} f + \sum_{n=0}^\infty B_n Q_{b_n} T_{\overline{B_n}} f$ in
`DiskHardySpace p` for every $1 < p < \infty$. -/
theorem hardy_conv_two (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (b : ℕ → HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (hb : ∀ n, ‖b n‖ ≤ 1)
    (B : HInftyBanachAlg (Metric.ball (0 : ℂ) 1))
    (hlim : TendstoLocallyUniformlyOn (fun n ↦ bcfZeroExtend (hardyPartialProd b n).1)
      (bcfZeroExtend B.1) atTop (Metric.ball (0 : ℂ) 1))
    (f : DiskHardySpace p) :
    Tendsto (fun N : ℕ ↦ hardyMulOp p B (hardyCoAnalyticToeplitz p hp B f) +
        ∑ n ∈ Finset.range N,
          hardyMulOp p (hardyPartialProd b n)
            (hardyQ p hp (b n) (hardyCoAnalyticToeplitz p hp (hardyPartialProd b n) f)))
      atTop (𝓝 f) :=
  hardy_conv_two_of_tendsto_pointwise p hp b hb B (fun _ hz ↦ hlim.tendsto_at hz) f

private lemma bcfZeroExtend_hardyPartialProd_hInftyCoord {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (n : ℕ) :
    bcfZeroExtend (hardyPartialProd (fun _ : ℕ ↦ hInftyCoord) n).1 z = z ^ n := by
  induction n with
  | zero => rw [hardyPartialProd_zero, bcfZeroExtend_one_of_mem hz, pow_zero]
  | succ k ih =>
    rw [hardyPartialProd_succ, bcfZeroExtend_mul_of_mem _ _ hz, ih,
      bcfZeroExtend_hInftyCoord_of_mem hz, pow_succ]

/-- **Non-vacuity witness** for `hardy_conv_one` on the non-Hilbert Hardy space $H^3(\mathbb{D})$
($p = 3 \ne 2$), with coordinate multipliers $b_n(z) = z$ and $f(z) = z^2$. -/
theorem hardy_conv_one_witness :
    let _ : Fact (1 ≤ (3 : ℝ)) := ⟨by norm_num⟩
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      hardyMulOp 3 (hardyPartialProd (fun _ : ℕ ↦ hInftyCoord) n)
        (hardyQ 3 (by norm_num) hInftyCoord
          (hardyCoAnalyticToeplitz 3 (by norm_num) (hardyPartialProd (fun _ : ℕ ↦ hInftyCoord) n)
            (monomial 3 2))))
      atTop (𝓝 (monomial 3 2)) := by
  let _ : Fact (1 ≤ (3 : ℝ)) := ⟨by norm_num⟩
  refine hardy_conv_one 3 (by norm_num) (fun _ ↦ hInftyCoord) (fun _ ↦ norm_hInftyCoord.le)
    (fun z hz ↦ ?_) (monomial 3 2)
  simpa [bcfZeroExtend_hardyPartialProd_hInftyCoord hz] using
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (mem_ball_zero_iff.mp hz)

end ConvergenceTheorems

end

end Papers.arxiv_2310_01269
