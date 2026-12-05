module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Wu, "Simple blow-up solutions of
   singular Liouville equations", arXiv:2305.07264v1, https://arxiv.org/abs/2305.07264v1, DOI:
   https://doi.org/10.1090/proc/16639. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2305_07264.BubbleModeZeroODE
public import Papers.arxiv_2305_07264.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Order.ProjIcc
import Papers.arxiv_2305_07264.PolarCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.Log.TwoAdd

/-!
# Quantized Singular Liouville Blow-Up Construction

Radial blow-up construction for $\Delta u_k + |x|^{2N} h_k(x) e^{u_k(x)} = 0$ on $B_1 \subset
\mathbb{C}$ uniformly for all $N \in \mathbb{N}$, proved under standard Lean axioms.

## Main declarations

* `quantizedCoeff`, `exists_isC3CoeffBound_quantizedCoeff`, `laplacian_log_quantizedCoeff_zero`.
* `quantizedCorr`, `quantizedResidual`, `quantizedCorr_pde`, `exists_quantizedResidual_bound_rpow`.
* `quantizedNonlin`, `quantizedIterMap`, `exists_quantizedRescaledSol`, `theorem_3_1`,
  `theorem_1_2`.

## Source correspondence

`main.tex` (`arXiv:2305.07264`) §§1, 3 (`\label{main-thm-2}`,
`\label{quan}`, `\label{lap-non}`, `\label{est-c0-q}`, `\label{base-e-q}`, `\label{itera-2-q}`,
`\label{equ-bk}`, `\label{equ-bk-2}`), with $\Delta(\log h)(0) = (2(N + 1)^2)^{-1}$,
$|c_\varepsilon(r)| \le C_1 \varepsilon^2 (\log(2 + r))^2$, and plus sign in `quantizedNonlin`.
-/

public section
noncomputable section
namespace Papers.arxiv_2305_07264

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff Gradient NNReal Topology

/-! ### Step 1: Radial Coefficient `quantizedCoeff N` -/

/-- Radial coefficient `h(x) = 8 * (N + 1)^2 + ‖x‖^2` for the quantized blow-up construction. -/
def quantizedCoeff (N : ℕ) (x : ℂ) : ℝ := 8 * ((N : ℝ) + 1) ^ 2 + ‖x‖ ^ 2
/-- Definitional unfolding of `quantizedCoeff`. -/
theorem quantizedCoeff_def (N : ℕ) (x : ℂ) :
    quantizedCoeff N x = 8 * ((N : ℝ) + 1) ^ 2 + ‖x‖ ^ 2 := by rfl
/-- Value of `quantizedCoeff N` at the origin. -/
@[simp] theorem quantizedCoeff_zero (N : ℕ) : quantizedCoeff N 0 = 8 * ((N : ℝ) + 1) ^ 2 := by
  simp [quantizedCoeff_def]
/-- Strict positivity of `quantizedCoeff N x` on `ℂ`. -/
theorem quantizedCoeff_pos (N : ℕ) (x : ℂ) : 0 < quantizedCoeff N x := by
  rw [quantizedCoeff_def]; positivity
/-- Evaluation of `quantizedCoeff N` on a scaled vector `ε • y`. -/
theorem quantizedCoeff_smul (N : ℕ) (ε : ℝ) (y : ℂ) :
    quantizedCoeff N (ε • y) = 8 * ((N : ℝ) + 1) ^ 2 + ε ^ 2 * ‖y‖ ^ 2 := by
  rw [quantizedCoeff_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
/-- Global `C^∞` smoothness of `quantizedCoeff N` on `ℂ`. -/
theorem contDiff_quantizedCoeff (N : ℕ) : ContDiff ℝ ⊤ (quantizedCoeff N) := by
  have heq : quantizedCoeff N = fun x : ℂ ↦
      8 * ((N : ℝ) + 1) ^ 2 + ((Complex.reCLM x) ^ 2 + (Complex.imCLM x) ^ 2) := by
    funext x; rw [quantizedCoeff_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  rw [heq]
  exact contDiff_const.add ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2))

/-- The constant coefficient sequence `fun _ ↦ quantizedCoeff N` satisfies `isC3CoeffBound`. -/
theorem exists_isC3CoeffBound_quantizedCoeff (N : ℕ) :
    ∃ c₁ : ℝ, isC3CoeffBound (fun _ ↦ quantizedCoeff N) c₁ := by
  have hf := contDiff_quantizedCoeff N
  have hb (m : ℕ) := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (m := m) le_top).continuousOn
  obtain ⟨⟨B₁, hB₁⟩, ⟨B₂, hB₂⟩, ⟨B₃, hB₃⟩⟩ := (⟨hb 1, hb 2, hb 3⟩ : _ ∧ _ ∧ _)
  let c₁ : ℝ := max (8 * ((N : ℝ) + 1) ^ 2 + 1) (max B₁ (max B₂ B₃))
  have hc₁ : 1 ≤ c₁ := (by nlinarith [Nat.cast_nonneg (α := ℝ) N] :
    (1 : ℝ) ≤ 8 * ((N : ℝ) + 1) ^ 2 + 1).trans (le_max_left _ _)
  refine ⟨c₁, (isC3CoeffBound_iff _ _).mpr
    ⟨zero_lt_one.trans_le hc₁, fun _ ↦ ⟨hf.contDiffOn, fun x hx ↦ ?_⟩⟩⟩
  have hxc : x ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hx
  have hnx : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x, mem_closedBall_zero_iff.mp hxc]
  have hd1 : ‖iteratedFDeriv ℝ 1 (quantizedCoeff N) x‖ ≤ B₁ := by simpa using hB₁ x hxc
  have hd2 : ‖iteratedFDeriv ℝ 2 (quantizedCoeff N) x‖ ≤ B₂ := by simpa using hB₂ x hxc
  have hd3 : ‖iteratedFDeriv ℝ 3 (quantizedCoeff N) x‖ ≤ B₃ := by simpa using hB₃ x hxc
  exact ⟨(inv_le_one_of_one_le₀ hc₁).trans
      (by rw [quantizedCoeff_def]; nlinarith [Nat.cast_nonneg (α := ℝ) N, sq_nonneg ‖x‖]),
    (by rw [quantizedCoeff_def]; linarith : quantizedCoeff N x ≤
      8 * ((N : ℝ) + 1) ^ 2 + 1).trans (le_max_left _ _),
    hd1.trans ((le_max_left _ _).trans (le_max_right _ _)),
    hd2.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    hd3.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩

private lemma gradient_quantizedCoeff_zero (N : ℕ) : gradient (quantizedCoeff N) 0 = 0 :=
  HasGradientAt.gradient <| hasGradientAt_iff_hasFDerivAt.mpr <|
    ((hasFDerivAt_const (8 * ((N : ℝ) + 1) ^ 2) (0 : ℂ)).add
      (hasGradientAt_iff_hasFDerivAt.mp (TauCeti.hasGradientAt_norm_sq_sub (0 : ℂ) (0 : ℂ)))
      ).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [quantizedCoeff_def])
      |>.congr_fderiv (by simp)
/-- The gradient of `x ↦ log (quantizedCoeff N x)` vanishes at the origin. -/
theorem gradient_log_quantizedCoeff_zero (N : ℕ) :
    gradient (fun x ↦ Real.log (quantizedCoeff N x)) 0 = 0 := by
  rw [gradient_log_eq ((contDiff_quantizedCoeff N).contDiffAt.of_le le_top)
    (quantizedCoeff_pos N 0).ne', gradient_quantizedCoeff_zero, smul_zero]
/-- At the origin, `Δ(log (quantizedCoeff N))(0) = (2 * (N + 1)^2)⁻¹`. -/
theorem laplacian_log_quantizedCoeff_zero (N : ℕ) :
    Laplacian.laplacian (fun x ↦ Real.log (quantizedCoeff N x)) 0 =
      (2 * ((N : ℝ) + 1) ^ 2)⁻¹ := by
  have hlap : Laplacian.laplacian (quantizedCoeff N) 0 = 4 := by
    let f₁ : ℂ → ℝ := fun _ ↦ 8 * ((N : ℝ) + 1) ^ 2; let f₂ : ℂ → ℝ := fun y ↦ ‖y‖ ^ 2
    change Laplacian.laplacian (f₁ + f₂) 0 = 4
    rw [ContDiffAt.laplacian_add contDiffAt_const ((contDiff_norm_sq ℝ).contDiffAt.of_le le_top),
      InnerProductSpace.laplacian_const, Pi.zero_apply, zero_add, TauCeti.laplacian_norm_sq,
      Complex.finrank_real_complex]; norm_num
  rw [laplacian_log_eq ((contDiff_quantizedCoeff N).contDiffAt.of_le le_top)
    (quantizedCoeff_pos N 0).ne', hlap, gradient_quantizedCoeff_zero, quantizedCoeff_zero,
    norm_zero]
  have hN : ((N : ℝ) + 1) ^ 2 ≠ 0 := (by positivity); field_simp [hN]; ring
/-! ### Step 2: First-Order Radial Correction and Residual -/
/-- Radial right-hand side `-ε^2 * r^(2N + 2) * exp(U_N(r))` for the first-order correction. -/
def quantizedCorrRhs (N : ℕ) (ε r : ℝ) : ℝ :=
  -ε ^ 2 * r ^ (2 * N + 2) * Real.exp (radialBubble (N : ℝ) r)
/-- Definitional unfolding of `quantizedCorrRhs`. -/
theorem quantizedCorrRhs_def (N : ℕ) (ε r : ℝ) :
    quantizedCorrRhs N ε r =
      -ε ^ 2 * r ^ (2 * N + 2) * Real.exp (radialBubble (N : ℝ) r) := by rfl
/-- First-order radial correction `c_ε = modeZeroGreen N (quantizedCorrRhs N ε)`. -/
def quantizedCorr (N : ℕ) (ε r : ℝ) : ℝ := modeZeroGreen (N : ℝ) (quantizedCorrRhs N ε) r
/-- Definitional unfolding of `quantizedCorr`. -/
theorem quantizedCorr_def (N : ℕ) (ε r : ℝ) :
    quantizedCorr N ε r = modeZeroGreen (N : ℝ) (quantizedCorrRhs N ε) r := by rfl
/-- Value of `quantizedCorr N ε` at `0`. -/
@[simp] theorem quantizedCorr_zero (N : ℕ) (ε : ℝ) : quantizedCorr N ε 0 = 0 := by
  rw [quantizedCorr_def, modeZeroGreen_zero]
private lemma rpow_two_nat (N : ℕ) (r : ℝ) : r ^ (2 * (N : ℝ)) = r ^ (2 * N) := by
  rw [show (2 * (N : ℝ)) = ((2 * N : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
private lemma one_add_pow_two_mul_add_two_pos (N : ℕ) (r : ℝ) : 0 < 1 + r ^ (2 * N + 2) := by
  have hev : r ^ (2 * N + 2) = (r ^ (N + 1)) ^ 2 := by rw [← pow_mul]; congr 1; omega
  linarith [sq_nonneg (r ^ (N + 1))]
private lemma radialBubble_nat_eq (N : ℕ) (r : ℝ) :
    radialBubble (N : ℝ) r = -2 * Real.log (1 + r ^ (2 * N + 2)) := by
  rw [radialBubble_def, show (2 + 2 * (N : ℝ)) = ((2 * N + 2 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast]
private lemma exp_radialBubble_nat (N : ℕ) (r : ℝ) :
    Real.exp (radialBubble (N : ℝ) r) = ((1 + r ^ (2 * N + 2)) ^ 2)⁻¹ := by
  have hpos := one_add_pow_two_mul_add_two_pos N r
  rw [radialBubble_nat_eq, mul_comm (-2 : ℝ), Real.exp_mul, Real.exp_log hpos,
    show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast]
private lemma continuous_radialBubble_nat (N : ℕ) : Continuous (radialBubble (N : ℝ)) := by
  rw [funext (radialBubble_nat_eq N)]
  exact continuous_const.mul ((continuous_const.add (continuous_pow (2 * N + 2))).log
    fun r ↦ (one_add_pow_two_mul_add_two_pos N r).ne')
private lemma continuous_quantizedCorrRhs (N : ℕ) (ε : ℝ) : Continuous (quantizedCorrRhs N ε) := by
  rw [funext (quantizedCorrRhs_def N ε)]
  exact (continuous_const.mul (continuous_pow (2 * N + 2))).mul
    (Real.continuous_exp.comp (continuous_radialBubble_nat N))
private lemma continuousOn_quantizedCorr (N : ℕ) (ε R : ℝ) :
    ContinuousOn (quantizedCorr N ε) (Icc 0 R) :=
  modeZeroGreen_continuousOn (by linarith [Nat.cast_nonneg (α := ℝ) N])
    (continuous_quantizedCorrRhs N ε).continuousOn
private lemma pow_mul_exp_bubble_le_general {p q : ℕ} (N : ℕ) (hpq : p + q ≤ 4 * N + 4)
    {r : ℝ} (hr : 0 ≤ r) :
    r ^ p * Real.exp (radialBubble (N : ℝ) r) ≤ (2 : ℝ) ^ q * (1 + r) ^ (-(q : ℝ)) := by
  have h1r : 0 < 1 + r := by linarith
  rw [exp_radialBubble_nat, Real.rpow_neg h1r.le, Real.rpow_natCast, ← div_eq_mul_inv,
    ← div_eq_mul_inv, div_le_div_iff₀ (sq_pos_of_pos (one_add_pow_two_mul_add_two_pos N r))
      (pow_pos h1r q)]
  rcases le_or_gt r 1 with hr1 | hr1
  · have h1 : r ^ p * (1 + r) ^ q ≤ 1 * (2 : ℝ) ^ q :=
      mul_le_mul (pow_le_one₀ hr hr1) (pow_le_pow_left₀ h1r.le (by linarith) q)
        (pow_nonneg h1r.le q) zero_le_one
    have hden1 : 1 ≤ (1 + r ^ (2 * N + 2)) ^ 2 := by nlinarith [pow_nonneg hr (2 * N + 2)]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) q]
  · calc r ^ p * (1 + r) ^ q ≤ r ^ p * (2 * r) ^ q :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1r.le (by linarith) q) (pow_nonneg hr p)
      _ = (2 : ℝ) ^ q * r ^ (p + q) := by rw [mul_pow, mul_left_comm, ← pow_add]
      _ ≤ (2 : ℝ) ^ q * r ^ (4 * N + 4) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1.le hpq) (by positivity)
      _ = (2 : ℝ) ^ q * (r ^ (2 * N + 2)) ^ 2 := by
          rw [← pow_mul, show (2 * N + 2) * 2 = 4 * N + 4 by omega]
      _ ≤ (2 : ℝ) ^ q * (1 + r ^ (2 * N + 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [pow_nonneg hr (2 * N + 2)]) (by positivity)
private lemma pow_two_mul_add_two_mul_exp_bubble_le (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    r ^ (2 * N + 2) * Real.exp (radialBubble (N : ℝ) r) ≤ 4 * (1 + r) ^ (-2 : ℝ) :=
  (pow_mul_exp_bubble_le_general (p := 2 * N + 2) (q := 2) N (by omega) hr).trans_eq (by norm_num)
/-- Pointwise decay `|quantizedCorrRhs N ε t| ≤ 4 * ε^2 * (1 + t)^(-2)` for `0 ≤ t`. -/
theorem abs_quantizedCorrRhs_le (N : ℕ) (ε : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |quantizedCorrRhs N ε t| ≤ 4 * ε ^ 2 * (1 + t) ^ (-2 : ℝ) := by
  rw [quantizedCorrRhs_def, abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ε),
    abs_of_nonneg (pow_nonneg ht _), abs_of_pos (Real.exp_pos _), mul_assoc]
  exact (mul_le_mul_of_nonneg_left (pow_two_mul_add_two_mul_exp_bubble_le N ht)
    (sq_nonneg ε)).trans_eq (by ring)
/-- Uniform bound `|quantizedCorr N ε r| ≤ C₁ * ε^2 * (log (2 + r))^2` on `[0, ε⁻¹]`. -/
theorem exists_quantizedCorr_bound (N : ℕ) :
    ∃ C₁ > 0, ∀ {ε : ℝ}, 0 < ε → ∀ r ∈ Icc 0 ε⁻¹,
      |quantizedCorr N ε r| ≤ C₁ * ε ^ 2 * (Real.log (2 + r)) ^ 2 := by
  obtain ⟨C₀, hC₀, hG⟩ := exists_modeZeroGreen_bound_logPow
    (α := (N : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) N]) 0
  refine ⟨4 * C₀, by positivity, fun {ε} hε r hr ↦ ?_⟩
  have hb := hG (inv_pos.mpr hε) (by positivity : 0 ≤ 4 * ε ^ 2)
    (continuous_quantizedCorrRhs N ε).continuousOn
    (fun t ht ↦ by simpa using abs_quantizedCorrRhs_le N ε ht.1) r hr
  simpa only [quantizedCorr_def, zero_add, mul_assoc] using hb.trans_eq (by ring)
/-- Radial residual `E_ε(r)` of the first-order approximation `U_N + c_ε`. -/
def quantizedResidual (N : ℕ) (ε r : ℝ) : ℝ :=
  r ^ (2 * N) * Real.exp (radialBubble (N : ℝ) r) *
    (8 * ((N : ℝ) + 1) ^ 2 * (Real.exp (quantizedCorr N ε r) - 1 - quantizedCorr N ε r) +
      ε ^ 2 * r ^ 2 * (Real.exp (quantizedCorr N ε r) - 1))
/-- Definitional unfolding of `quantizedResidual`. -/
theorem quantizedResidual_def (N : ℕ) (ε r : ℝ) :
    quantizedResidual N ε r = r ^ (2 * N) * Real.exp (radialBubble (N : ℝ) r) *
      (8 * ((N : ℝ) + 1) ^ 2 * (Real.exp (quantizedCorr N ε r) - 1 - quantizedCorr N ε r) +
        ε ^ 2 * r ^ 2 * (Real.exp (quantizedCorr N ε r) - 1)) := by rfl
private lemma continuousOn_quantizedResidual (N : ℕ) (ε R : ℝ) :
    ContinuousOn (quantizedResidual N ε) (Icc 0 R) := by
  have hc := continuousOn_quantizedCorr N ε R
  have hexpc := Real.continuous_exp.comp_continuousOn hc; rw [funext (quantizedResidual_def N ε)]
  exact (((continuous_pow (2 * N)).mul
    (Real.continuous_exp.comp (continuous_radialBubble_nat N))).continuousOn).mul
    ((continuousOn_const.mul ((hexpc.sub continuousOn_const).sub hc)).add
      ((continuousOn_const.mul (continuousOn_id.pow 2)).mul (hexpc.sub continuousOn_const)))
private lemma contDiffOn_radial_modeZeroGreen (N : ℕ) {R : ℝ} (hR : 0 < R) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 R)) :
    ContDiffOn ℝ 2 (fun y : ℂ ↦ modeZeroGreen (N : ℝ) g ‖y‖) (ball 0 R) :=
  (contDiffOn_radial_ball_of_derivWithin_zero hR
    ((modeZeroGreen_contDiffOn_Icc_of_nonneg (Nat.cast_nonneg N) hg).1.mono Ico_subset_Icc_self)
    (((modeZeroGreen_hasDerivAt_zero (by linarith [Nat.cast_nonneg (α := ℝ) N]) hR hg).mono
      Ico_subset_Ici_self).derivWithin (uniqueDiffOn_Ico 0 R 0 (left_mem_Ico.mpr hR)))).1
/-- `C²` regularity and pointwise residual PDE for `U_N + c_ε(‖·‖)` on `ball 0 ε⁻¹`. -/
theorem quantizedCorr_pde (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ 2 (fun y : ℂ ↦ standardBubble (N : ℝ) y + quantizedCorr N ε ‖y‖) (ball 0 ε⁻¹) ∧
      ∀ y ∈ ball (0 : ℂ) ε⁻¹ \ {0},
        Laplacian.laplacian (fun z : ℂ ↦ standardBubble (N : ℝ) z + quantizedCorr N ε ‖z‖) y +
          ‖y‖ ^ (2 * (N : ℝ)) * quantizedCoeff N (ε • y) *
            Real.exp (standardBubble (N : ℝ) y + quantizedCorr N ε ‖y‖) =
          quantizedResidual N ε ‖y‖ := by
  have hα : -1 < (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hc_c2 := contDiffOn_radial_modeZeroGreen N (inv_pos.mpr hε)
    (continuous_quantizedCorrRhs N ε).continuousOn
  refine ⟨(contDiff_two_standardBubble_of_nonneg (Nat.cast_nonneg N)).contDiffOn.add hc_c2,
    fun y ⟨hyB, hy0⟩ ↦ ?_⟩
  have hU_pde := standardBubble_pde_ne_zero (α := (N : ℝ)) hy0
  have hc_ode := modeZeroGreen_ode hα (continuous_quantizedCorrRhs N ε).continuousOn
    ⟨norm_pos_iff.mpr hy0, by simpa [mem_ball] using hyB⟩
  have hc_lap := laplacian_radial_of_contDiffAt hc_ode.1 hy0
  have hadd : Laplacian.laplacian
      (fun z : ℂ ↦ standardBubble (N : ℝ) z + quantizedCorr N ε ‖z‖) y =
      Laplacian.laplacian (standardBubble (N : ℝ)) y +
        Laplacian.laplacian (fun z : ℂ ↦ quantizedCorr N ε ‖z‖) y :=
    ContDiffAt.laplacian_add hU_pde.1 hc_lap.1
  have hlap_c : Laplacian.laplacian (fun z : ℂ ↦ quantizedCorr N ε ‖z‖) y =
      quantizedCorrRhs N ε ‖y‖ - bubblePotential (N : ℝ) ‖y‖ * quantizedCorr N ε ‖y‖ := by
    rw [funext (fun z : ℂ ↦ quantizedCorr_def N ε ‖z‖), quantizedCorr_def, hc_lap.2]
    linarith [hc_ode.2]
  have hlap_U : Laplacian.laplacian (standardBubble (N : ℝ)) y =
      -8 * (1 + (N : ℝ)) ^ 2 * ‖y‖ ^ (2 * N) * Real.exp (radialBubble (N : ℝ) ‖y‖) := by
    have h := hU_pde.2; rw [standardBubble_eq_radialBubble, rpow_two_nat] at h; linarith
  rw [hadd, hlap_U, hlap_c, bubblePotential_def, quantizedCorrRhs_def, quantizedResidual_def,
    quantizedCoeff_smul, standardBubble_eq_radialBubble, rpow_two_nat, Real.exp_add, pow_add]; ring

private lemma log_pow_le_mul_self {y : ℝ} (hy : 1 ≤ y) (m : ℕ) :
    (Real.log y) ^ m ≤ ((m : ℝ) + 1) ^ m * y := by
  have hy0 : 0 < y := zero_lt_one.trans_le hy; let p : ℝ := ((m : ℝ) + 1)⁻¹
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy0 p); rw [Real.log_rpow hy0] at h1
  have hlog : Real.log y ≤ ((m : ℝ) + 1) * y ^ p := by
    have h3 := mul_le_mul_of_nonneg_left (by linarith : p * Real.log y ≤ y ^ p)
      (by positivity : 0 ≤ (m : ℝ) + 1)
    rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at h3
  have hpm : p * (m : ℝ) ≤ 1 := by dsimp only [p]; rw [inv_mul_le_iff₀ (by positivity)]; linarith
  have hpow : (y ^ p) ^ m ≤ y := by
    rw [← Real.rpow_natCast (y ^ p) m, ← Real.rpow_mul hy0.le]
    exact (Real.rpow_le_rpow_of_exponent_le hy hpm).trans_eq (Real.rpow_one y)
  exact (pow_le_pow_left₀ (Real.log_nonneg hy) hlog m).trans
    ((mul_pow _ _ _).trans_le (mul_le_mul_of_nonneg_left hpow (by positivity)))
private lemma sq_mul_log_two_add_inv_pow_le (m : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ε ^ 2 * (Real.log (2 + ε⁻¹)) ^ m ≤ 3 * ((m : ℝ) + 1) ^ m * ε := by
  have h1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
  refine (mul_le_mul_of_nonneg_left ((log_pow_le_mul_self (by linarith : 1 ≤ 2 + ε⁻¹) m).trans
    (mul_le_mul_of_nonneg_left (by linarith : 2 + ε⁻¹ ≤ 3 * ε⁻¹) (by positivity)))
    (sq_nonneg ε)).trans_eq ?_
  rw [show ε ^ 2 * (((m : ℝ) + 1) ^ m * (3 * ε⁻¹)) =
    3 * ((m : ℝ) + 1) ^ m * (ε * (ε * ε⁻¹)) by ring, mul_inv_cancel₀ hε0.ne', mul_one]
private lemma rpow_mul_log_two_add_sq_le (a : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (1 + r) ^ a * (Real.log (2 + r)) ^ 2 ≤ 18 * (1 + r) ^ (a + 1) := by
  have h1r : 0 < 1 + r := by linarith
  have hl : (Real.log (2 + r)) ^ 2 ≤ 18 * (1 + r) ^ (1 : ℝ) := by
    have h := log_pow_le_mul_self (by linarith : 1 ≤ 2 + r) 2
    rw [Real.rpow_one]; norm_num at h; linarith
  exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq
    (by rw [show (1 + r) ^ a * (18 * (1 + r) ^ (1 : ℝ)) =
      18 * ((1 + r) ^ a * (1 + r) ^ (1 : ℝ)) by ring, ← Real.rpow_add h1r])
private lemma abs_quantizedCorr_le_one {N : ℕ} {C₁ ε r : ℝ} (hC₁ : 0 < C₁) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hεC : 27 * C₁ * ε ≤ 1) (hr : r ∈ Icc 0 ε⁻¹)
    (hc : |quantizedCorr N ε r| ≤ C₁ * ε ^ 2 * (Real.log (2 + r)) ^ 2) :
    |quantizedCorr N ε r| ≤ 1 := by
  have hlr : (Real.log (2 + r)) ^ 2 ≤ (Real.log (2 + ε⁻¹)) ^ 2 :=
    pow_le_pow_left₀ ((Real.one_half_le_log_two_add hr.1).trans' (by norm_num))
      (Real.log_le_log (by linarith [hr.1] : (0 : ℝ) < 2 + r) (by linarith [hr.2])) 2
  have hsm := sq_mul_log_two_add_inv_pow_le 2 hε hε1; norm_num at hsm
  exact hc.trans ((mul_le_mul_of_nonneg_left hlr (by positivity)).trans (by nlinarith))
private lemma exists_quantizedResidual_master_bound (N : ℕ) :
    ∃ ε₁ > 0, ∃ C₀ > 0, ∀ {ε : ℝ}, 0 < ε → ε < ε₁ → ∀ r ∈ Icc 0 ε⁻¹, |quantizedResidual N ε r| ≤
      C₀ * ε ^ 4 * (1 + r) ^ (-2 - 2 * (N : ℝ)) * (Real.log (2 + r)) ^ 2 := by
  obtain ⟨C₁, hC₁, hcorr⟩ := exists_quantizedCorr_bound N
  let K₀ : ℝ := 144 * ((N : ℝ) + 1) ^ 2 * 2 ^ (2 * N + 3) * C₁ ^ 2 + 2 * 2 ^ (2 * N + 2) * C₁ + 1
  refine ⟨min 1 (27 * C₁)⁻¹, lt_min zero_lt_one (by positivity), K₀, by positivity,
    fun {ε} hε hε_lt r hr ↦ ?_⟩
  have hr0 : 0 ≤ r := hr.1; have h1r : 0 < 1 + r := by linarith
  have hεC : 27 * C₁ * ε ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (hε_lt.le.trans (min_le_right _ _))
      (by positivity : 0 ≤ 27 * C₁)
    rwa [mul_inv_cancel₀ (by positivity)] at h
  have hs_le := hcorr hε r hr
  have hs1 := abs_quantizedCorr_le_one hC₁ hε (hε_lt.le.trans (min_le_left _ _)) hεC hr hs_le
  let s : ℝ := quantizedCorr N ε r; let E : ℝ := Real.exp (radialBubble (N : ℝ) r)
  let L : ℝ := Real.log (2 + r); let W : ℝ := (1 + r) ^ (-2 - 2 * (N : ℝ))
  have hE : 0 < E := Real.exp_pos _; have hW : 0 < W := by positivity
  have hexp1 : |Real.exp s - 1| ≤ 2 * C₁ * ε ^ 2 * L ^ 2 := by
    linarith [Real.abs_exp_sub_one_le hs1, mul_le_mul_of_nonneg_left hs_le zero_le_two]
  have hexp2 : |Real.exp s - 1 - s| ≤ C₁ ^ 2 * ε ^ 4 * L ^ 4 :=
    (by rw [sq_abs] at *; exact Real.abs_exp_sub_one_sub_id_le hs1 : _ ≤ |s| ^ 2).trans
      ((pow_le_pow_left₀ (abs_nonneg s) hs_le 2).trans_eq (by ring))
  have hb0 : r ^ (2 * N) * E ≤ 2 ^ (2 * N + 3) * (1 + r) ^ (-3 - 2 * (N : ℝ)) :=
    (pow_mul_exp_bubble_le_general (p := 2 * N) (q := 2 * N + 3) N (by omega) hr0).trans_eq
      (by congr 2; push_cast; ring)
  have hb2 : r ^ (2 * N + 2) * E ≤ 2 ^ (2 * N + 2) * W :=
    (pow_mul_exp_bubble_le_general (p := 2 * N + 2) (q := 2 * N + 2) N (by omega) hr0).trans_eq
      (by dsimp only [W]; congr 2; push_cast; ring)
  have hl4 : (1 + r) ^ (-3 - 2 * (N : ℝ)) * L ^ 4 ≤ 18 * W * L ^ 2 := by
    have hs := (rpow_mul_log_two_add_sq_le (-3 - 2 * (N : ℝ)) hr0).trans_eq
      (by dsimp only [W]; congr 2; ring : 18 * (1 + r) ^ (-3 - 2 * (N : ℝ) + 1) = 18 * W)
    exact (by ring : (1 + r) ^ (-3 - 2 * (N : ℝ)) * L ^ 4 =
      ((1 + r) ^ (-3 - 2 * (N : ℝ)) * L ^ 2) * L ^ 2).trans_le
      (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
  have hp1 : |(8 * ((N : ℝ) + 1) ^ 2 * r ^ (2 * N) * E) * (Real.exp s - 1 - s)| ≤
      (144 * ((N : ℝ) + 1) ^ 2 * 2 ^ (2 * N + 3) * C₁ ^ 2) * ε ^ 4 * W * L ^ 2 := by
    have hq2 := ((mul_le_mul hb0 hexp2 (abs_nonneg _) (by positivity)).trans_eq
      (by ring : 2 ^ (2 * N + 3) * (1 + r) ^ (-3 - 2 * (N : ℝ)) * (C₁ ^ 2 * ε ^ 4 * L ^ 4) =
        (2 ^ (2 * N + 3) * C₁ ^ 2 * ε ^ 4) * ((1 + r) ^ (-3 - 2 * (N : ℝ)) * L ^ 4))).trans
      (mul_le_mul_of_nonneg_left hl4 (by positivity))
    rw [abs_mul, abs_of_nonneg (by positivity), show (8 * ((N : ℝ) + 1) ^ 2 * r ^ (2 * N) * E) *
      |Real.exp s - 1 - s| = 8 * ((N : ℝ) + 1) ^ 2 * ((r ^ (2 * N) * E) * |Real.exp s - 1 - s|)
        by ring]
    exact (mul_le_mul_of_nonneg_left hq2 (by positivity)).trans_eq (by ring)
  have hp2 : |(ε ^ 2 * r ^ (2 * N + 2) * E) * (Real.exp s - 1)| ≤
      (2 * 2 ^ (2 * N + 2) * C₁) * ε ^ 4 * W * L ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity), show (ε ^ 2 * r ^ (2 * N + 2) * E) *
      |Real.exp s - 1| = ε ^ 2 * ((r ^ (2 * N + 2) * E) * |Real.exp s - 1|) by ring]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hb2 hexp1 (abs_nonneg _) (by positivity))
      (sq_nonneg ε)).trans_eq (by ring)
  have hsplit : quantizedResidual N ε r =
      (8 * ((N : ℝ) + 1) ^ 2 * r ^ (2 * N) * E) * (Real.exp s - 1 - s) +
      (ε ^ 2 * r ^ (2 * N + 2) * E) * (Real.exp s - 1) := by
    rw [quantizedResidual_def, pow_add]; dsimp only [s, E]; ring
  have hw : 0 ≤ ε ^ 4 * W * L ^ 2 := by positivity
  change |quantizedResidual N ε r| ≤ K₀ * ε ^ 4 * W * L ^ 2
  rw [hsplit]; have hsum := (abs_add_le _ _).trans (add_le_add hp1 hp2); dsimp only [K₀]; linarith
/-- Log-power bound `|quantizedResidual N ε r| ≤ C₂ * ε^4 * (1 + r)^(-2) * (log(2 + r))^2`
on `[0, ε⁻¹]` for sufficiently small `0 < ε`. -/
theorem exists_quantizedResidual_bound_logPow (N : ℕ) :
    ∃ ε₁ > 0, ∃ C₂ > 0, ∀ {ε : ℝ}, 0 < ε → ε < ε₁ → ∀ r ∈ Icc 0 ε⁻¹,
      |quantizedResidual N ε r| ≤ C₂ * ε ^ 4 * (1 + r) ^ (-2 : ℝ) * (Real.log (2 + r)) ^ 2 := by
  obtain ⟨ε₁, hε₁, C₀, hC₀, hM⟩ := exists_quantizedResidual_master_bound N
  refine ⟨ε₁, hε₁, C₀, hC₀, fun {ε} hε hε_lt r hr ↦ (hM hε hε_lt r hr).trans ?_⟩
  have hrp : (1 + r) ^ (-2 - 2 * (N : ℝ)) ≤ (1 + r) ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [hr.1])
      (by linarith [Nat.cast_nonneg (α := ℝ) N])
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrp (by positivity)) (sq_nonneg _)
/-- Algebraic decay `|quantizedResidual N ε ‖y‖| ≤ C₃ * ε^3 * (1 + ‖y‖)^(-1 - 2N)` on
`ball 0 ε⁻¹` for sufficiently small `0 < ε`. -/
theorem exists_quantizedResidual_bound_rpow (N : ℕ) :
    ∃ ε₁ > 0, ∃ C₃ > 0, ∀ {ε : ℝ}, 0 < ε → ε < ε₁ → ∀ y ∈ ball (0 : ℂ) ε⁻¹,
      |quantizedResidual N ε ‖y‖| ≤ C₃ * ε ^ 3 * (1 + ‖y‖) ^ (-1 - 2 * (N : ℝ)) := by
  obtain ⟨ε₁, hε₁, C₀, hC₀, hM⟩ := exists_quantizedResidual_master_bound N
  refine ⟨min 1 ε₁, lt_min zero_lt_one hε₁, 18 * C₀, by positivity, fun {ε} hε hε_lt y hy ↦ ?_⟩
  have hr : ‖y‖ ∈ Icc 0 ε⁻¹ := ⟨norm_nonneg y, (mem_ball_zero_iff.mp hy).le⟩
  have h1r : 0 < 1 + ‖y‖ := by linarith [hr.1]
  have hε43 : ε ^ 4 ≤ ε ^ 3 := (pow_succ ε 3).trans_le
    ((mul_le_mul_of_nonneg_left (hε_lt.le.trans (min_le_left _ _)) (by positivity)).trans_eq
      (mul_one _))
  have hl2 : (1 + ‖y‖) ^ (-2 - 2 * (N : ℝ)) * (Real.log (2 + ‖y‖)) ^ 2 ≤
      18 * (1 + ‖y‖) ^ (-1 - 2 * (N : ℝ)) :=
    (rpow_mul_log_two_add_sq_le (-2 - 2 * (N : ℝ)) hr.1).trans_eq (by congr 2; ring)
  refine (hM hε (hε_lt.trans_le (min_le_right _ _)) ‖y‖ hr).trans ?_
  exact ((by ring : C₀ * ε ^ 4 * (1 + ‖y‖) ^ (-2 - 2 * (N : ℝ)) * (Real.log (2 + ‖y‖)) ^ 2 =
    C₀ * ε ^ 4 * ((1 + ‖y‖) ^ (-2 - 2 * (N : ℝ)) * (Real.log (2 + ‖y‖)) ^ 2)).trans_le
    (mul_le_mul_of_nonneg_left hl2 (by positivity))).trans
      ((by ring : _ = 18 * C₀ * ε ^ 4 * (1 + ‖y‖) ^ (-1 - 2 * (N : ℝ))).trans_le
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε43 (by positivity))
          (by positivity)))
/-! ### Step 3: Banach Contraction for `b_ε` on `C(Icc 0 ε⁻¹, ℝ)` -/
/-- Nonlinear remainder in the radial fixed-point equation for `b_ε`. -/
def quantizedNonlin (N : ℕ) (ε : ℝ) (b : ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ (2 * N) * (8 * ((N : ℝ) + 1) ^ 2 + ε ^ 2 * r ^ 2) *
      Real.exp (radialBubble (N : ℝ) r + quantizedCorr N ε r) * (Real.exp (b r) - 1 - b r) +
    r ^ (2 * N) * Real.exp (radialBubble (N : ℝ) r) *
      ((8 * ((N : ℝ) + 1) ^ 2 + ε ^ 2 * r ^ 2) * Real.exp (quantizedCorr N ε r) -
        8 * ((N : ℝ) + 1) ^ 2) * b r
/-- Definitional unfolding of `quantizedNonlin`. -/
theorem quantizedNonlin_def (N : ℕ) (ε : ℝ) (b : ℝ → ℝ) (r : ℝ) :
    quantizedNonlin N ε b r =
      r ^ (2 * N) * (8 * ((N : ℝ) + 1) ^ 2 + ε ^ 2 * r ^ 2) *
          Real.exp (radialBubble (N : ℝ) r + quantizedCorr N ε r) * (Real.exp (b r) - 1 - b r) +
        r ^ (2 * N) * Real.exp (radialBubble (N : ℝ) r) *
          ((8 * ((N : ℝ) + 1) ^ 2 + ε ^ 2 * r ^ 2) * Real.exp (quantizedCorr N ε r) -
            8 * ((N : ℝ) + 1) ^ 2) * b r := by rfl
private def nonlinQuadCoeff (N : ℕ) (ε r : ℝ) : ℝ :=
  r ^ (2 * N) * (8 * ((N : ℝ) + 1) ^ 2 + ε ^ 2 * r ^ 2) *
    Real.exp (radialBubble (N : ℝ) r + quantizedCorr N ε r)
private def nonlinLinCoeff (N : ℕ) (ε r : ℝ) : ℝ :=
  r ^ (2 * N) * Real.exp (radialBubble (N : ℝ) r) *
    ((8 * ((N : ℝ) + 1) ^ 2 + ε ^ 2 * r ^ 2) * Real.exp (quantizedCorr N ε r) -
      8 * ((N : ℝ) + 1) ^ 2)
private lemma continuousOn_extend_Icc {R : ℝ} (b : C(Icc 0 R, ℝ)) :
    ContinuousOn (Function.extend Subtype.val b 0) (Icc 0 R) := by
  rcases lt_or_ge R 0 with hR | hR
  · simp [Icc_eq_empty_of_lt hR]
  · exact (b.continuous.Icc_extend' (h := hR)).continuousOn.congr fun t ht ↦ by
      simpa [Set.IccExtend_of_mem hR b ht] using Subtype.val_injective.extend_apply b 0 ⟨t, ht⟩
private lemma continuousOn_quantizedNonlin (N : ℕ) (ε R : ℝ) {b : ℝ → ℝ}
    (hb : ContinuousOn b (Icc 0 R)) : ContinuousOn (quantizedNonlin N ε b) (Icc 0 R) := by
  have hc := continuousOn_quantizedCorr N ε R
  have hU : ContinuousOn (radialBubble (N : ℝ)) (Icc 0 R) :=
    (continuous_radialBubble_nat N).continuousOn
  have hH : ContinuousOn (fun r : ℝ ↦ 8 * ((N : ℝ) + 1) ^ 2 + ε ^ 2 * r ^ 2) (Icc 0 R) :=
    continuousOn_const.add (continuousOn_const.mul (continuousOn_id.pow 2))
  rw [funext (quantizedNonlin_def N ε b)]
  exact ((((continuousOn_id.pow (2 * N)).mul hH).mul
    (Real.continuous_exp.comp_continuousOn (hU.add hc))).mul
      (((Real.continuous_exp.comp_continuousOn hb).sub continuousOn_const).sub hb)).add
    ((((continuousOn_id.pow (2 * N)).mul (Real.continuous_exp.comp_continuousOn hU)).mul
      ((hH.mul (Real.continuous_exp.comp_continuousOn hc)).sub continuousOn_const)).mul hb)
private lemma continuousOn_quantizedIterRhs (N : ℕ) (ε : ℝ) (b : C(Icc 0 ε⁻¹, ℝ)) :
    ContinuousOn (fun t ↦ -quantizedResidual N ε t -
      quantizedNonlin N ε (Function.extend Subtype.val b 0) t) (Icc 0 ε⁻¹) :=
  (continuousOn_quantizedResidual N ε ε⁻¹).neg.sub
    (continuousOn_quantizedNonlin N ε ε⁻¹ (continuousOn_extend_Icc b))

/-- Fixed-point operator on `C(Icc 0 ε⁻¹, ℝ)` mapping `b` to
`modeZeroGreen N (-quantizedResidual N ε - quantizedNonlin N ε b)`. -/
def quantizedIterMap (N : ℕ) (ε : ℝ) (b : C(Icc 0 ε⁻¹, ℝ)) : C(Icc 0 ε⁻¹, ℝ) where
  toFun r := modeZeroGreen (N : ℝ) (fun t ↦ -quantizedResidual N ε t -
    quantizedNonlin N ε (Function.extend Subtype.val b 0) t) r
  continuous_toFun := continuousOn_iff_continuous_domRestrict.mp
    (modeZeroGreen_continuousOn (by linarith [Nat.cast_nonneg (α := ℝ) N])
      (continuousOn_quantizedIterRhs N ε b))
/-- Evaluation of `quantizedIterMap N ε b` at `r : Icc 0 ε⁻¹`. -/
@[simp] theorem quantizedIterMap_apply (N : ℕ) (ε : ℝ) (b : C(Icc 0 ε⁻¹, ℝ)) (r : Icc 0 ε⁻¹) :
    quantizedIterMap N ε b r = modeZeroGreen (N : ℝ) (fun t ↦ -quantizedResidual N ε t -
      quantizedNonlin N ε (Function.extend Subtype.val b 0) t) r := by rfl

private lemma exp_le_three_of_abs_le_one {s : ℝ} (hs : |s| ≤ 1) : Real.exp s ≤ 3 :=
  (Real.exp_le_exp.mpr ((le_abs_self s).trans hs)).trans
    (Real.exp_one_lt_d9.le.trans (by norm_num))
private lemma abs_exp_sub_one_sub_id_diff_le {s₁ s₂ δ : ℝ} (hδ : δ ≤ 1 / 2)
    (hs₁ : |s₁| ≤ δ) (hs₂ : |s₂| ≤ δ) :
    |(Real.exp s₁ - 1 - s₁) - (Real.exp s₂ - 1 - s₂)| ≤ 8 * δ * |s₁ - s₂| := by
  have hδ0 : 0 ≤ δ := (abs_nonneg s₁).trans hs₁; let h : ℝ := s₁ - s₂
  have hh_le : |h| ≤ 2 * δ := (abs_sub s₁ s₂).trans (by linarith)
  have hh1 : |h| ≤ 1 := hh_le.trans (by linarith); have hs₂1 : |s₂| ≤ 1 := hs₂.trans (by linarith)
  have hid : (Real.exp s₁ - 1 - s₁) - (Real.exp s₂ - 1 - s₂) =
      Real.exp s₂ * (Real.exp h - 1 - h) + (Real.exp s₂ - 1) * h := by
    rw [show s₁ = s₂ + h by dsimp [h]; ring, Real.exp_add]; ring
  have hq : |Real.exp h - 1 - h| ≤ 2 * δ * |h| :=
    (by rw [sq_abs] at *; exact Real.abs_exp_sub_one_sub_id_le hh1 : _ ≤ |h| ^ 2).trans
      ((sq |h|).trans_le (mul_le_mul_of_nonneg_right hh_le (abs_nonneg h)))
  have h1 : |Real.exp s₂ * (Real.exp h - 1 - h)| ≤ 6 * δ * |h| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos s₂)]
    exact (mul_le_mul (exp_le_three_of_abs_le_one hs₂1) hq (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have h2 : |(Real.exp s₂ - 1) * h| ≤ 2 * δ * |h| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right
      ((Real.abs_exp_sub_one_le hs₂1).trans (mul_le_mul_of_nonneg_left hs₂ zero_le_two))
      (abs_nonneg h)
  rw [hid]; exact (abs_add_le _ _).trans (by linarith)
private lemma quantizedNonlin_factors_bound (N : ℕ) {C₁ ε t : ℝ} (hε : 0 < ε) (ht : t ∈ Icc 0 ε⁻¹)
    (hc_le : |quantizedCorr N ε t| ≤ C₁ * ε ^ 2 * (Real.log (2 + t)) ^ 2)
    (hc1 : |quantizedCorr N ε t| ≤ 1) :
    |nonlinQuadCoeff N ε t| ≤
      48 * (8 * ((N : ℝ) + 1) ^ 2 + 1) * (1 + t) ^ (-2 : ℝ) * (Real.log (2 + t)) ^ 2 ∧
    |nonlinLinCoeff N ε t| ≤ (64 * ((N : ℝ) + 1) ^ 2 * C₁ + 48) * ε ^ 2 *
      (1 + t) ^ (-2 : ℝ) * (Real.log (2 + t)) ^ 2 := by
  have ht0 : 0 ≤ t := ht.1; have h1t : 0 < 1 + t := by linarith
  have hεt : ε ^ 2 * t ^ 2 ≤ 1 := (mul_pow ε t 2).symm.trans_le (pow_le_one₀ (mul_nonneg hε.le ht0)
    ((mul_le_mul_of_nonneg_left ht.2 hε.le).trans_eq (mul_inv_cancel₀ hε.ne')))
  have hl_ge : 1 ≤ 4 * (Real.log (2 + t)) ^ 2 := by nlinarith [Real.one_half_le_log_two_add ht0]
  let E : ℝ := Real.exp (radialBubble (N : ℝ) t); let s : ℝ := quantizedCorr N ε t
  have hE : 0 < E := Real.exp_pos _
  have hb0 : t ^ (2 * N) * E ≤ 4 * (1 + t) ^ (-2 : ℝ) :=
    (pow_mul_exp_bubble_le_general (p := 2 * N) (q := 2) N (by omega) ht0).trans_eq (by norm_num)
  refine ⟨?_, ?_⟩
  · dsimp only [nonlinQuadCoeff]; rw [Real.exp_add, abs_of_nonneg (by positivity),
      show t ^ (2 * N) * (8 * ((N : ℝ) + 1) ^ 2 + ε ^ 2 * t ^ 2) * (E * Real.exp s) =
        (t ^ (2 * N) * E) * (8 * ((N : ℝ) + 1) ^ 2 + ε ^ 2 * t ^ 2) * Real.exp s by ring]
    exact ((mul_le_mul (mul_le_mul hb0 (by linarith : _ ≤ 8 * ((N : ℝ) + 1) ^ 2 + 1)
      (by positivity) (by positivity)) (exp_le_three_of_abs_le_one hc1)
      (Real.exp_pos _).le (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) hl_ge)).trans_eq (by ring)
  · have hid : nonlinLinCoeff N ε t = 8 * ((N : ℝ) + 1) ^ 2 * (t ^ (2 * N) * E) *
        (Real.exp s - 1) + ε ^ 2 * (t ^ (2 * N + 2) * E) * Real.exp s := by
      dsimp only [nonlinLinCoeff, E, s]; rw [pow_add]; ring
    have hp1 : |8 * ((N : ℝ) + 1) ^ 2 * (t ^ (2 * N) * E) * (Real.exp s - 1)| ≤
        64 * ((N : ℝ) + 1) ^ 2 * C₁ * ε ^ 2 * (1 + t) ^ (-2 : ℝ) * (Real.log (2 + t)) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hb0 (by positivity))
        ((Real.abs_exp_sub_one_le hc1).trans (mul_le_mul_of_nonneg_left hc_le zero_le_two))
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hp2 : |ε ^ 2 * (t ^ (2 * N + 2) * E) * Real.exp s| ≤
        48 * ε ^ 2 * (1 + t) ^ (-2 : ℝ) * (Real.log (2 + t)) ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      exact ((mul_le_mul (mul_le_mul_of_nonneg_left (pow_two_mul_add_two_mul_exp_bubble_le N ht0)
        (sq_nonneg ε)) (exp_le_three_of_abs_le_one hc1) (Real.exp_pos _).le (by positivity)).trans
          (le_mul_of_one_le_right (by positivity) hl_ge)).trans_eq (by ring)
    rw [hid]; exact (abs_add_le _ _).trans ((add_le_add hp1 hp2).trans_eq (by ring))

/-- For sufficiently small `0 < ε < ε₀`, `quantizedIterMap N ε` maps
`closedBall (0 : C(Icc 0 ε⁻¹, ℝ)) (ε^2)` into itself and is a `1/2`-contraction there. -/
theorem exists_quantizedIterMap_contraction (N : ℕ) :
    ∃ ε₀ > 0, ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
      MapsTo (quantizedIterMap N ε) (closedBall (0 : C(Icc 0 ε⁻¹, ℝ)) (ε ^ 2))
        (closedBall (0 : C(Icc 0 ε⁻¹, ℝ)) (ε ^ 2)) ∧
      ∀ b₁ ∈ closedBall (0 : C(Icc 0 ε⁻¹, ℝ)) (ε ^ 2),
        ∀ b₂ ∈ closedBall (0 : C(Icc 0 ε⁻¹, ℝ)) (ε ^ 2),
          dist (quantizedIterMap N ε b₁) (quantizedIterMap N ε b₂) ≤ (1 / 2 : ℝ) * dist b₁ b₂ := by
  have hα : -1 < (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
  obtain ⟨C₁, hC₁, hcorr⟩ := exists_quantizedCorr_bound N
  obtain ⟨ε₁, hε₁, C₂, hC₂, hres⟩ := exists_quantizedResidual_bound_logPow N
  obtain ⟨C_G, hC_G, hGreen⟩ := exists_modeZeroGreen_bound_logPow hα 2
  let K₁ : ℝ := 48 * (8 * ((N : ℝ) + 1) ^ 2 + 1); let K₂ : ℝ := 64 * ((N : ℝ) + 1) ^ 2 * C₁ + 48
  let M_self : ℝ := C_G * (C₂ + K₁ + K₂) * 1875; let M_lip : ℝ := C_G * (8 * K₁ + K₂) * 1875
  have hK₁ : 0 < K₁ := (by positivity); have hK₂ : 0 < K₂ := by positivity
  let B : ℝ := max 2 (max (27 * C₁) (max M_self (2 * M_lip)))
  have hB : 0 < B := lt_of_lt_of_le two_pos (le_max_left _ _)
  refine ⟨min ε₁ B⁻¹, lt_min hε₁ (inv_pos.mpr hB), fun {ε} hε hε_lt ↦ ?_⟩
  have hε_ε₁ : ε < ε₁ := hε_lt.trans_le (min_le_left _ _)
  have hBε : B * ε ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (hε_lt.le.trans (min_le_right _ _)) hB.le
    rwa [mul_inv_cancel₀ hB.ne'] at h
  have hXε : ∀ {X : ℝ}, X ≤ B → X * ε ≤ 1 :=
    fun hX ↦ (mul_le_mul_of_nonneg_right hX hε.le).trans hBε
  have hε_half : ε ≤ 1 / 2 := (by linarith [hXε (le_max_left 2 _)]); have hε1 : ε ≤ 1 := by linarith
  have hε_C₁ := hXε ((le_max_left _ _).trans (le_max_right _ _))
  have hMeps_self := hXε ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hMeps_lip : M_lip * ε ≤ 1 / 2 := by
    linarith [hXε ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))]
  have hsm4 : ε ^ 2 * (Real.log (2 + ε⁻¹)) ^ 4 ≤ 1875 * ε := by
    have h := sq_mul_log_two_add_inv_pow_le 4 hε hε1; norm_num at h; exact h
  have hGreen_tail : ∀ {A : ℝ}, 0 ≤ A → ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc 0 ε⁻¹) →
      (∀ t ∈ Icc 0 ε⁻¹, |g t| ≤ (A * ε ^ 2) * (1 + t) ^ (-2 : ℝ) * (Real.log (2 + t)) ^ 2) →
      ∀ r : Icc 0 ε⁻¹, |modeZeroGreen (N : ℝ) g r.1| ≤ C_G * A * 1875 * ε :=
    fun {A} hA {g} hg hg_le r ↦ by
      have hlr : (Real.log (2 + r.1)) ^ 4 ≤ (Real.log (2 + ε⁻¹)) ^ 4 :=
        pow_le_pow_left₀ ((Real.one_half_le_log_two_add r.2.1).trans' (by norm_num))
          (Real.log_le_log (by linarith [r.2.1] : (0 : ℝ) < 2 + r.1) (by linarith [r.2.2])) 4
      refine (hGreen (inv_pos.mpr hε) (by positivity) hg hg_le r.1 r.2).trans
        ((mul_le_mul_of_nonneg_left hlr (by positivity)).trans ?_)
      exact (by ring : C_G * (A * ε ^ 2) * (Real.log (2 + ε⁻¹)) ^ 4 =
        C_G * A * (ε ^ 2 * (Real.log (2 + ε⁻¹)) ^ 4)).trans_le
        ((mul_le_mul_of_nonneg_left hsm4 (by positivity)).trans_eq (by ring))
  have hc1_on : ∀ t ∈ Icc 0 ε⁻¹, |quantizedCorr N ε t| ≤ 1 :=
    fun t ht ↦ abs_quantizedCorr_le_one hC₁ hε hε1 hε_C₁ ht (hcorr hε t ht)
  let extb (b : C(Icc 0 ε⁻¹, ℝ)) := Function.extend Subtype.val b 0
  have hb_pt : ∀ {b : C(Icc 0 ε⁻¹, ℝ)}, b ∈ closedBall (0 : C(Icc 0 ε⁻¹, ℝ)) (ε ^ 2) →
      ∀ t ∈ Icc 0 ε⁻¹, |extb b t| ≤ ε ^ 2 := fun {b} hb t ht ↦ by
    dsimp only [extb]; rw [Subtype.val_injective.extend_apply b 0 ⟨t, ht⟩, ← Real.norm_eq_abs]
    exact (b.norm_coe_le_norm ⟨t, ht⟩).trans (by simpa [mem_closedBall, dist_zero_right] using hb)
  refine ⟨fun b hb ↦ ?_, fun b₁ hb₁ b₂ hb₂ ↦ ?_⟩
  · rw [mem_closedBall, dist_zero_right, ContinuousMap.norm_le _ (sq_nonneg ε)]; intro r
    have hg_le : ∀ t ∈ Icc 0 ε⁻¹, |-quantizedResidual N ε t - quantizedNonlin N ε (extb b) t| ≤
        (((C₂ + K₁ + K₂) * ε ^ 2) * ε ^ 2) * (1 + t) ^ (-2 : ℝ) * (Real.log (2 + t)) ^ 2 :=
      fun t ht ↦ by
        have h1t : 0 < 1 + t := (by linarith [ht.1]); have hbt := hb_pt hb t ht
        obtain ⟨hF1, hF2⟩ := quantizedNonlin_factors_bound N hε ht (hcorr hε t ht) (hc1_on t ht)
        have hexp_b : |Real.exp (extb b t) - 1 - extb b t| ≤ ε ^ 4 :=
          (by rw [sq_abs] at *; exact Real.abs_exp_sub_one_sub_id_le (hbt.trans (by nlinarith)) :
            _ ≤ |extb b t| ^ 2).trans ((pow_le_pow_left₀ (abs_nonneg _) hbt 2).trans_eq (by ring))
        have hp1 := (abs_mul _ _).trans_le (mul_le_mul hF1 hexp_b (abs_nonneg _) (by positivity))
        have hp2 := (abs_mul _ _).trans_le (mul_le_mul hF2 hbt (abs_nonneg _) (by positivity))
        have hnonlin : |quantizedNonlin N ε (extb b) t| ≤
            (K₁ + K₂) * ε ^ 4 * (1 + t) ^ (-2 : ℝ) * (Real.log (2 + t)) ^ 2 := by
          change |nonlinQuadCoeff N ε t * _ + nonlinLinCoeff N ε t * _| ≤ _
          exact (abs_add_le _ _).trans ((add_le_add hp1 hp2).trans_eq (by dsimp [K₁, K₂]; ring))
        rw [sub_eq_add_neg, ← neg_add, abs_neg]
        exact (abs_add_le _ _).trans (by linarith [hres hε hε_ε₁ t ht])
    rw [Real.norm_eq_abs, quantizedIterMap_apply]
    exact (hGreen_tail (by positivity) (continuousOn_quantizedIterRhs N ε b) hg_le r).trans
      ((by dsimp [M_self]; ring : _ = (M_self * ε) * ε ^ 2).trans_le
        (mul_le_of_le_one_left (sq_nonneg ε) hMeps_self))
  · rw [ContinuousMap.dist_le (mul_nonneg (by norm_num) dist_nonneg)]; intro r
    have hdiff_le : ∀ t ∈ Icc 0 ε⁻¹,
        |(-quantizedResidual N ε t - quantizedNonlin N ε (extb b₁) t) -
          (-quantizedResidual N ε t - quantizedNonlin N ε (extb b₂) t)| ≤
        (((8 * K₁ + K₂) * dist b₁ b₂) * ε ^ 2) * (1 + t) ^ (-2 : ℝ) * (Real.log (2 + t)) ^ 2 :=
      fun t ht ↦ by
        have h1t : 0 < 1 + t := by linarith [ht.1]
        obtain ⟨hF1, hF2⟩ := quantizedNonlin_factors_bound N hε ht (hcorr hε t ht) (hc1_on t ht)
        have hpt : |extb b₁ t - extb b₂ t| ≤ dist b₁ b₂ := by
          dsimp only [extb]; rw [Subtype.val_injective.extend_apply b₁ 0 ⟨t, ht⟩,
            Subtype.val_injective.extend_apply b₂ 0 ⟨t, ht⟩, ← Real.dist_eq]
          exact ContinuousMap.dist_apply_le_dist (f := b₁) (g := b₂) ⟨t, ht⟩
        have hexp_diff := (abs_exp_sub_one_sub_id_diff_le (by nlinarith : ε ^ 2 ≤ 1 / 2)
          (hb_pt hb₁ t ht) (hb_pt hb₂ t ht)).trans (mul_le_mul_of_nonneg_left hpt (by positivity))
        have hp1 := (abs_mul (nonlinQuadCoeff N ε t) _).trans_le
          (mul_le_mul hF1 hexp_diff (abs_nonneg _) (by positivity))
        have hp2 := (abs_mul (nonlinLinCoeff N ε t) _).trans_le
          (mul_le_mul hF2 hpt (abs_nonneg _) (by positivity))
        have halg : (-quantizedResidual N ε t - quantizedNonlin N ε (extb b₁) t) -
            (-quantizedResidual N ε t - quantizedNonlin N ε (extb b₂) t) =
            -(nonlinQuadCoeff N ε t * ((Real.exp (extb b₁ t) - 1 - extb b₁ t) -
                (Real.exp (extb b₂ t) - 1 - extb b₂ t)) +
              nonlinLinCoeff N ε t * (extb b₁ t - extb b₂ t)) := by
          rw [quantizedNonlin_def, quantizedNonlin_def]
          dsimp only [nonlinQuadCoeff, nonlinLinCoeff]; ring
        rw [halg, abs_neg]
        exact (abs_add_le _ _).trans ((add_le_add hp1 hp2).trans_eq (by dsimp [K₁, K₂]; ring))
    rw [Real.dist_eq, quantizedIterMap_apply, quantizedIterMap_apply,
      modeZeroGreen_sub hα (continuousOn_quantizedIterRhs N ε b₁)
        (continuousOn_quantizedIterRhs N ε b₂) r.2]
    exact (hGreen_tail (by positivity)
      ((continuousOn_quantizedIterRhs N ε b₁).sub (continuousOn_quantizedIterRhs N ε b₂))
      hdiff_le r).trans ((by dsimp [M_lip]; ring : _ = (M_lip * ε) * dist b₁ b₂).trans_le
        (mul_le_mul_of_nonneg_right hMeps_lip dist_nonneg))

/-- Existence and regularity of the rescaled solution `v_ε = U_N + c_ε + b_ε` on `ball 0 ε⁻¹`. -/
theorem exists_quantizedRescaledSol (N : ℕ) :
    ∃ ε₀ > 0, ∃ C_N > 0, ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
      ∃ v : ℂ → ℝ, ContinuousOn v (closedBall 0 ε⁻¹) ∧ ContDiffOn ℝ 2 v (ball 0 ε⁻¹) ∧ v 0 = 0 ∧
        (∀ y ∈ closedBall (0 : ℂ) ε⁻¹, |v y - standardBubble (N : ℝ) y| ≤
          C_N * ε ^ 2 * (Real.log (2 + ε⁻¹)) ^ 2 + ε ^ 2) ∧
        C_N * ε ^ 2 * (Real.log (2 + ε⁻¹)) ^ 2 + ε ^ 2 ≤ 1 ∧
        ∀ y ∈ ball (0 : ℂ) ε⁻¹ \ {0}, Laplacian.laplacian v y +
          ‖y‖ ^ (2 * (N : ℝ)) * quantizedCoeff N (ε • y) * Real.exp (v y) = 0 := by
  have hα : -1 < (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
  obtain ⟨C₁, hC₁, hcorr⟩ := exists_quantizedCorr_bound N
  obtain ⟨ε_c, hε_c, hcontr⟩ := exists_quantizedIterMap_contraction N
  refine ⟨min ε_c (min (1 / 2) (54 * C₁)⁻¹), lt_min hε_c (lt_min (by norm_num) (by positivity)),
    C₁, hC₁, fun {ε} hε hε_lt ↦ ?_⟩
  have hε_half : ε ≤ 1 / 2 := hε_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_54 : ε ≤ (54 * C₁)⁻¹ := hε_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hmaps, hlip⟩ := hcontr hε (hε_lt.trans_le (min_le_left _ _))
  let S : Set C(Icc 0 ε⁻¹, ℝ) := closedBall 0 (ε ^ 2)
  have : CompleteSpace C(Icc 0 ε⁻¹, ℝ) :=
    (ContinuousMap.isometryEquivBoundedOfCompact (Icc 0 ε⁻¹) ℝ).completeSpace_iff.mpr inferInstance
  have hK : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict (quantizedIterMap N ε) S S) :=
    ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa only [Subtype.dist_eq, MapsTo.val_restrict_apply, NNReal.coe_div, NNReal.coe_one,
        NNReal.coe_ofNat] using hlip x.1 x.2 y.1 y.2⟩
  obtain ⟨b, hbS, hfix, -, -⟩ := hK.exists_fixedPoint' isClosed_closedBall.isComplete hmaps
    (mem_closedBall_self (sq_nonneg ε)) (edist_ne_top _ _)
  let g_b : ℝ → ℝ := fun t ↦
    -quantizedResidual N ε t - quantizedNonlin N ε (Function.extend Subtype.val b 0) t
  have hg_cont : ContinuousOn g_b (Icc 0 ε⁻¹) := continuousOn_quantizedIterRhs N ε b
  let b_rad : ℝ → ℝ := modeZeroGreen (N : ℝ) g_b
  have hb_eq (r : ℝ) (hr : r ∈ Icc 0 ε⁻¹) : b_rad r = b ⟨r, hr⟩ := DFunLike.congr_fun hfix ⟨r, hr⟩
  let v : ℂ → ℝ := fun y ↦ standardBubble (N : ℝ) y + quantizedCorr N ε ‖y‖ + b_rad ‖y‖
  have hmaps_norm : MapsTo (fun y : ℂ ↦ ‖y‖) (closedBall 0 ε⁻¹) (Icc 0 ε⁻¹) :=
    fun y hy ↦ ⟨norm_nonneg y, mem_closedBall_zero_iff.mp hy⟩
  have hv_cont : ContinuousOn v (closedBall 0 ε⁻¹) :=
    (((continuous_standardBubble hα).continuousOn).add
      ((continuousOn_quantizedCorr N ε ε⁻¹).comp continuous_norm.continuousOn hmaps_norm)).add
      ((modeZeroGreen_continuousOn hα hg_cont).comp continuous_norm.continuousOn hmaps_norm)
  obtain ⟨hUc_c2, hUc_pde⟩ := quantizedCorr_pde N hε
  have hsum_le_one : C₁ * ε ^ 2 * (Real.log (2 + ε⁻¹)) ^ 2 + ε ^ 2 ≤ 1 := by
    have hsm2 := sq_mul_log_two_add_inv_pow_le 2 hε (hε_half.trans (by norm_num)); norm_num at hsm2
    have h1 := mul_le_mul_of_nonneg_left hsm2 hC₁.le
    have h2 := mul_le_mul_of_nonneg_left hε_54 (by positivity : 0 ≤ 54 * C₁)
    rw [mul_inv_cancel₀ (by positivity)] at h2; nlinarith
  refine ⟨v, hv_cont, hUc_c2.add (contDiffOn_radial_modeZeroGreen N (inv_pos.mpr hε) hg_cont),
    by dsimp only [v, b_rad]; rw [standardBubble_zero hα, norm_zero, quantizedCorr_zero,
      modeZeroGreen_zero, add_zero, add_zero], ?_, hsum_le_one, ?_⟩
  · intro y hy; have hyIcc : ‖y‖ ∈ Icc 0 ε⁻¹ := hmaps_norm hy
    have hlr : (Real.log (2 + ‖y‖)) ^ 2 ≤ (Real.log (2 + ε⁻¹)) ^ 2 :=
      pow_le_pow_left₀ ((Real.one_half_le_log_two_add hyIcc.1).trans' (by norm_num))
        (Real.log_le_log (by linarith [hyIcc.1] : (0 : ℝ) < 2 + ‖y‖) (by linarith [hyIcc.2])) 2
    have hc_y := (hcorr hε ‖y‖ hyIcc).trans (mul_le_mul_of_nonneg_left hlr (by positivity))
    have hb_y : |b_rad ‖y‖| ≤ ε ^ 2 := by
      rw [hb_eq ‖y‖ hyIcc, ← Real.norm_eq_abs]; exact (b.norm_coe_le_norm ⟨‖y‖, hyIcc⟩).trans
        (by simpa [S, mem_closedBall, dist_zero_right] using hbS)
    rw [show v y - standardBubble (N : ℝ) y = quantizedCorr N ε ‖y‖ + b_rad ‖y‖ by dsimp [v]; ring]
    exact (abs_add_le _ _).trans (add_le_add hc_y hb_y)
  · intro y ⟨hyB, hy0⟩
    have hyIoo : ‖y‖ ∈ Ioo 0 ε⁻¹ := ⟨norm_pos_iff.mpr hy0, by simpa [mem_ball] using hyB⟩
    have hyIcc : ‖y‖ ∈ Icc 0 ε⁻¹ := Ioo_subset_Icc_self hyIoo
    have hb_ode := modeZeroGreen_ode hα hg_cont hyIoo
    have hb_lap := laplacian_radial_of_contDiffAt hb_ode.1 hy0
    have hadd : Laplacian.laplacian v y =
        Laplacian.laplacian (fun z : ℂ ↦ standardBubble (N : ℝ) z + quantizedCorr N ε ‖z‖) y +
          Laplacian.laplacian (fun z : ℂ ↦ b_rad ‖z‖) y :=
      ContDiffAt.laplacian_add (hUc_c2.contDiffAt (isOpen_ball.mem_nhds hyB)) hb_lap.1
    let U := radialBubble (N : ℝ) ‖y‖; let c := quantizedCorr N ε ‖y‖
    have hlap_Uc : Laplacian.laplacian
        (fun z : ℂ ↦ standardBubble (N : ℝ) z + quantizedCorr N ε ‖z‖) y =
        quantizedResidual N ε ‖y‖ -
          ‖y‖ ^ (2 * N) * (8 * ((N : ℝ) + 1) ^ 2 + ε ^ 2 * ‖y‖ ^ 2) * Real.exp U * Real.exp c := by
      have hpde := hUc_pde y ⟨hyB, hy0⟩
      rw [rpow_two_nat, quantizedCoeff_smul, standardBubble_eq_radialBubble, Real.exp_add] at hpde
      dsimp only [U, c]; linarith
    have hlap_b : Laplacian.laplacian (fun z : ℂ ↦ b_rad ‖z‖) y =
        g_b ‖y‖ - bubblePotential (N : ℝ) ‖y‖ * b_rad ‖y‖ := by
      dsimp only [b_rad]; rw [hb_lap.2]; linarith [hb_ode.2]
    have hb_ext : Function.extend Subtype.val b 0 ‖y‖ = b_rad ‖y‖ :=
      (Subtype.val_injective.extend_apply b 0 ⟨‖y‖, hyIcc⟩).trans (hb_eq ‖y‖ hyIcc).symm
    have hexp_v : Real.exp (v y) = Real.exp U * Real.exp c * Real.exp (b_rad ‖y‖) := by
      dsimp only [v, U, c]; rw [standardBubble_eq_radialBubble, Real.exp_add, Real.exp_add]
    rw [hadd, hlap_Uc, hlap_b, hexp_v, quantizedCoeff_smul, bubblePotential_def]; dsimp only [g_b]
    rw [quantizedNonlin_def, hb_ext, Real.exp_add, rpow_two_nat]; dsimp only [U, c]; ring
/-! ### Step 4: Rescaling, Local Uniform Convergence, and Main Theorems -/
/-- Existence of a quantized blow-up sequence on `ball 0 1` with compact uniform convergence of
rescaled profiles to `standardBubble N` and non-vanishing `Δ(log (h k))(0)`. -/
theorem exists_quantized_blowUp_with_uniform_convergence (N : ℕ) :
    ∃ (h u : ℕ → ℂ → ℝ) (c₁ C c : ℝ), isC3CoeffBound h c₁ ∧
      (∀ k : ℕ, isSingularLiouvilleSol (N : ℝ) (h k) (u k)) ∧
      isOnlyOriginBlowUp u ∧ hasBoundedBoundaryOscillation u C ∧
      hasUniformEnergyBound (N : ℝ) h u C ∧ isSimpleBlowUp (N : ℝ) u C ∧
      (0 < c ∧ ∀ k : ℕ, c ≤ |Laplacian.laplacian (fun x ↦ Real.log (h k x)) 0|) ∧
      ∀ {K : Set ℂ}, IsCompact K → TendstoUniformlyOn
        (fun k y ↦ rescaledSol (N : ℝ) (u k) (blowUpScale (N : ℝ) (u k 0)) y)
        (standardBubble (N : ℝ)) atTop K := by
  have hα : -1 < (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
  obtain ⟨c₁, hc₁⟩ := exists_isC3CoeffBound_quantizedCoeff N
  obtain ⟨ε₀, hε₀, C_N, hC_N, hsol⟩ := exists_quantizedRescaledSol N
  let ε : ℕ → ℝ := fun k ↦ ε₀ / ((k : ℝ) + 2); let h : ℕ → ℂ → ℝ := fun _ ↦ quantizedCoeff N
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ div_pos hε₀ (by positivity)
  have hε_lt : ∀ k : ℕ, ε k < ε₀ := fun k ↦
    div_lt_self hε₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  choose v hv_cont hv_c2 hv0 hv_err hv_le1 hv_pde using fun k ↦ hsol (hε_pos k) (hε_lt k)
  let u : ℕ → ℂ → ℝ := fun k x ↦ v k ((ε k)⁻¹ • x) - 2 * (1 + (N : ℝ)) * Real.log (ε k)
  have hv_close : ∀ k : ℕ, ∀ y ∈ ball (0 : ℂ) (ε k)⁻¹, |v k y - standardBubble (N : ℝ) y| ≤ 1 :=
    fun k y hy ↦ (hv_err k y (ball_subset_closedBall hy)).trans (hv_le1 k)
  have h_sol : ∀ k : ℕ, isSingularLiouvilleSol (N : ℝ) (h k) (u k) := fun k ↦
    isSingularLiouvilleSol_of_rescaled_of_nonneg (Nat.cast_nonneg N) (hε_pos k)
      (contDiff_quantizedCoeff N).continuous.continuousOn (hv_cont k) (hv_c2 k) (hv_pde k)
  refine ⟨h, u, c₁, max (2 * max (1 : ℝ) 0 + 1)
    (c₁ * Real.exp 1 * (∫ y : ℂ, ‖y‖ ^ (2 * (N : ℝ)) * Real.exp (standardBubble (N : ℝ) y)) + 1),
    (2 * ((N : ℝ) + 1) ^ 2)⁻¹, hc₁, h_sol,
    isOnlyOriginBlowUp_of_rescaled_close hα hε_pos hε_lim hv0 hv_close,
    (hasBoundedBoundaryOscillation_of_rescaled_close hα hε_pos hv_cont hv_close).mono
      (le_max_left _ _),
    (hasUniformEnergyBound_of_rescaled_close hα hc₁ hε_pos
      (fun k ↦ (hv_cont k).mono ball_subset_closedBall) hv_close).mono (le_max_right _ _),
    (isSimpleBlowUp_of_rescaled_close hα hε_pos hv0 hv_cont hv_close).mono (le_max_left _ _),
    ⟨by positivity, fun _ ↦ by rw [laplacian_log_quantizedCoeff_zero, abs_of_pos (by positivity)]⟩,
    fun {K} hK ↦ ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]; intro δ hδ
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let R' : ℝ := max R 1; have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let M_u : ℝ := 27 * C_N + 1; have hM_u : 0 < M_u := by positivity
  filter_upwards [hε_lim.eventually
    (gt_mem_nhds (lt_min zero_lt_one (lt_min (inv_pos.mpr hR'_pos) (div_pos hδ hM_u))))] with k hk
  have hk1 : ε k ≤ 1 := hk.le.trans (min_le_left _ _)
  have hkR : ε k ≤ R'⁻¹ := hk.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hkδ : ε k < δ / M_u := hk.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hR_le_inv : R' ≤ (ε k)⁻¹ := by have h1 := inv_anti₀ (hε_pos k) hkR; rwa [inv_inv] at h1
  have hu0 : u k 0 = -2 * (1 + (N : ℝ)) * Real.log (ε k) := by simp [u, hv0 k]
  intro y hyK
  have hy_cb : y ∈ closedBall (0 : ℂ) (ε k)⁻¹ := mem_closedBall_zero_iff.mpr
    (((mem_closedBall_zero_iff.mp (hKR hyK)).trans (le_max_left _ _)).trans hR_le_inv)
  rw [hu0, blowUpScale_neg_two_mul_log hα (hε_pos k), rescaledSol_sub_two_mul_log (hε_pos k),
    dist_comm, Real.dist_eq]
  have hsm2 := sq_mul_log_two_add_inv_pow_le 2 (hε_pos k) hk1; norm_num at hsm2
  have herr_k : C_N * (ε k) ^ 2 * (Real.log (2 + (ε k)⁻¹)) ^ 2 + (ε k) ^ 2 ≤ M_u * ε k := by
    have h1 := mul_le_mul_of_nonneg_left hsm2 hC_N.le; dsimp only [M_u]; nlinarith [hε_pos k]
  exact ((hv_err k y hy_cb).trans herr_k).trans_lt ((lt_div_iff₀' hM_u).mp hkδ)
/-- Quantized simple blow-up sequence for weight `N` with non-vanishing `Δ(log (h k))(0)`. -/
theorem theorem_3_1 (N : ℕ) :
    ∃ (h u : ℕ → ℂ → ℝ) (c₁ C c : ℝ), isC3CoeffBound h c₁ ∧
      (∀ k : ℕ, isSingularLiouvilleSol (N : ℝ) (h k) (u k)) ∧
      isOnlyOriginBlowUp u ∧ hasBoundedBoundaryOscillation u C ∧
      hasUniformEnergyBound (N : ℝ) h u C ∧ isSimpleBlowUp (N : ℝ) u C ∧
      0 < c ∧ ∀ k : ℕ, c ≤ |Laplacian.laplacian (fun x ↦ Real.log (h k x)) 0| := by
  obtain ⟨h, u, c₁, C, c, hc₁, hsol, horig, hosc, hen, hsim, hc, -⟩ :=
    exists_quantized_blowUp_with_uniform_convergence N
  exact ⟨h, u, c₁, C, c, hc₁, hsol, horig, hosc, hen, hsim, hc⟩
/-- Quantized simple blow-up sequence for nonnegative integer weight `α = (N : ℝ)` with
uniformly non-vanishing `Δ(log (h k))(0)`. -/
theorem theorem_1_2 {α : ℝ} (hα : ∃ N : ℕ, α = (N : ℝ)) :
    ∃ (h u : ℕ → ℂ → ℝ) (c₁ C c : ℝ), isC3CoeffBound h c₁ ∧
      (∀ k : ℕ, isSingularLiouvilleSol α (h k) (u k)) ∧
      isOnlyOriginBlowUp u ∧ hasBoundedBoundaryOscillation u C ∧
      hasUniformEnergyBound α h u C ∧ isSimpleBlowUp α u C ∧
      0 < c ∧ ∀ k : ℕ, c ≤ |Laplacian.laplacian (fun x ↦ Real.log (h k x)) 0| := by
  obtain ⟨N, rfl⟩ := hα; exact theorem_3_1 N
end Papers.arxiv_2305_07264
