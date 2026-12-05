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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2305_07264.BubbleModeZeroODE
public import Papers.arxiv_2305_07264.Defs
public import Papers.arxiv_2305_07264.ModeLBounds
public import Papers.arxiv_2305_07264.PolarCalculus
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.Log.TwoAdd

/-!
# Non-Quantized Approximate Blow-Up Profile and Residual Estimates

Explicit non-quantized coefficient $h_\alpha(x) = (1 + \alpha)^2 (8 + \mathrm{Re}\, x + |x|^2)$,
higher-order correction terms $c_0, c_1, c_2$, exact residual PDE identity, and uniform pointwise,
boundary, and weighted residual estimates for $\alpha > -1$ with $\alpha \notin \{0, 1\}$, proved
under standard Lean axioms.

## Main declarations

* `nonQuantizedCoeff`, `exists_isC3CoeffBound_nonQuantizedCoeff`,
  `gradient_log_nonQuantizedCoeff_zero`, `laplacian_log_nonQuantizedCoeff_zero`.
* `nqCorr1`, `nqCorr2`, `nqCorr0Rhs`, `nqCorr0`, `nqCorr`, and their `C²` regularity and PDEs.
* `nqResidual`, `nqResidual_contDiffOn_one`, `continuousOn_nqResidual`, `nqCorr_pde`.
* `exists_nqCorr1_bound`, `exists_nqCorr0_bound`, `exists_nqCorr2_bound`,
  `exists_nqCorr_linear_bound`, `exists_nqCorr_uniform_decay`, `exists_nqCorr_abs_le_one`,
  `nqCorr_uniform_tendsto_zero`, `exists_nqCorr_nonradial_sphere_bound`,
  `exists_nqCorr_sphere_osc_bound`, `exists_nqResidual_bound`,
  `exists_nonQuantizedCoeff_exp_nqCorr_bounds`.

## Source correspondence

`main.tex` (`arXiv:2305.07264`) §2 (`\label{non-quan}`,
`\label{equ-phi-k}`, `\label{h-expan}`, `\label{euq-Uk-c1k}`, `\label{est-c0}`, `\label{base-e}`,
`\label{itera-2}`).
-/

public section
noncomputable section
namespace Papers.arxiv_2305_07264

open Filter InnerProductSpace Laplacian Metric Set Topology
open scoped ContDiff Gradient Topology

/-! ### Section 1: Concrete Non-Quantized Coefficient `nonQuantizedCoeff` -/

/-- Explicit non-quantized coefficient `h_α(x) = (1 + α)^2 * (8 + x.re + ‖x‖^2)`. -/
def nonQuantizedCoeff (α : ℝ) (x : ℂ) : ℝ := (1 + α) ^ 2 * (8 + x.re + ‖x‖ ^ 2)
/-- Definitional unfolding of `nonQuantizedCoeff`. -/
theorem nonQuantizedCoeff_def (α : ℝ) (x : ℂ) :
    nonQuantizedCoeff α x = (1 + α) ^ 2 * (8 + x.re + ‖x‖ ^ 2) := by rfl
/-- Value of `nonQuantizedCoeff α` at the origin. -/
@[simp] theorem nonQuantizedCoeff_zero (α : ℝ) : nonQuantizedCoeff α 0 = 8 * (1 + α) ^ 2 := by
  simp [nonQuantizedCoeff_def]; ring

private lemma nonQuantizedCoeff_ge (α : ℝ) (x : ℂ) :
    (31 / 4) * (1 + α) ^ 2 ≤ nonQuantizedCoeff α x := by
  rw [nonQuantizedCoeff_def]
  have hsq : x.re ^ 2 + x.im ^ 2 = ‖x‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hge : (31 / 4 : ℝ) ≤ 8 + x.re + ‖x‖ ^ 2 := by
    nlinarith [sq_nonneg (x.re + 1 / 2), sq_nonneg x.im]
  exact (mul_le_mul_of_nonneg_left hge (sq_nonneg (1 + α))).trans_eq' (by ring)

/-- Strict positivity of `nonQuantizedCoeff α x` everywhere on `ℂ` for `-1 < α`. -/
theorem nonQuantizedCoeff_pos {α : ℝ} (hα : -1 < α) (x : ℂ) : 0 < nonQuantizedCoeff α x := by
  have hαp : 0 < 1 + α := by linarith
  exact lt_of_lt_of_le (by positivity) (nonQuantizedCoeff_ge α x)

/-- Evaluation of `nonQuantizedCoeff α` on a real-scaled vector `ε • y`. -/
theorem nonQuantizedCoeff_smul (α ε : ℝ) (y : ℂ) :
    nonQuantizedCoeff α (ε • y) = (1 + α) ^ 2 * (8 + ε * y.re + ε ^ 2 * ‖y‖ ^ 2) := by
  rw [nonQuantizedCoeff_def, Complex.real_smul, Complex.re_ofReal_mul, ← Complex.real_smul,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Global `C^∞` smoothness of `nonQuantizedCoeff α` on `ℂ`. -/
theorem contDiff_nonQuantizedCoeff (α : ℝ) : ContDiff ℝ ⊤ (nonQuantizedCoeff α) := by
  have heq : nonQuantizedCoeff α = fun x : ℂ ↦
      (1 + α) ^ 2 * (8 + Complex.reCLM x + ((Complex.reCLM x) ^ 2 + (Complex.imCLM x) ^ 2)) := by
    funext x; rw [nonQuantizedCoeff_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  rw [heq]
  exact contDiff_const.mul ((contDiff_const.add Complex.reCLM.contDiff).add
    ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)))

/-- The constant coefficient sequence `fun _ ↦ nonQuantizedCoeff α` satisfies `isC3CoeffBound`. -/
theorem exists_isC3CoeffBound_nonQuantizedCoeff {α : ℝ} (hα : -1 < α) :
    ∃ c₁ : ℝ, isC3CoeffBound (fun _ ↦ nonQuantizedCoeff α) c₁ := by
  have hαp : 0 < 1 + α := by linarith
  have hf := contDiff_nonQuantizedCoeff α
  have hb (m : ℕ) := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (m := m) le_top).continuousOn
  obtain ⟨⟨B₁, hB₁⟩, ⟨B₂, hB₂⟩, ⟨B₃, hB₃⟩⟩ := (⟨hb 1, hb 2, hb 3⟩ : _ ∧ _ ∧ _)
  let L : ℝ := (31 / 4 * (1 + α) ^ 2)⁻¹
  let c₁ : ℝ := max L (max (10 * (1 + α) ^ 2) (max B₁ (max B₂ B₃)))
  have hL_pos : 0 < L := by dsimp [L]; positivity
  refine ⟨c₁, (isC3CoeffBound_iff _ _).mpr
    ⟨lt_of_lt_of_le hL_pos (le_max_left _ _), fun _ ↦ ⟨hf.contDiffOn, fun x hx ↦ ?_⟩⟩⟩
  have hxc : x ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hx
  have hnx : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hxc
  have hre : x.re ≤ 1 := (Complex.re_le_norm x).trans hnx
  have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  have hinv : c₁⁻¹ ≤ L⁻¹ := inv_anti₀ hL_pos (le_max_left _ _)
  have hlo : c₁⁻¹ ≤ nonQuantizedCoeff α x :=
    (hinv.trans_eq (inv_inv _)).trans (nonQuantizedCoeff_ge α x)
  have hhi : nonQuantizedCoeff α x ≤ c₁ :=
    (by rw [nonQuantizedCoeff_def]
        exact (mul_le_mul_of_nonneg_left (by linarith : 8 + x.re + ‖x‖ ^ 2 ≤ 10)
          (sq_nonneg (1 + α))).trans_eq (by ring) :
      nonQuantizedCoeff α x ≤ 10 * (1 + α) ^ 2).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hd1 : ‖iteratedFDeriv ℝ 1 (nonQuantizedCoeff α) x‖ ≤ B₁ := by simpa using hB₁ x hxc
  have hd2 : ‖iteratedFDeriv ℝ 2 (nonQuantizedCoeff α) x‖ ≤ B₂ := by simpa using hB₂ x hxc
  have hd3 : ‖iteratedFDeriv ℝ 3 (nonQuantizedCoeff α) x‖ ≤ B₃ := by simpa using hB₃ x hxc
  exact ⟨hlo, hhi,
    hd1.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    hd2.trans ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))),
    hd3.trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))⟩

/-- Gradient of `nonQuantizedCoeff α` at the origin equals `((1 + α)^2 : ℝ)`. -/
theorem gradient_nonQuantizedCoeff_zero (α : ℝ) :
    gradient (nonQuantizedCoeff α) 0 = (((1 + α) ^ 2 : ℝ) : ℂ) := by
  have hnorm : HasFDerivAt (fun x : ℂ ↦ ‖x‖ ^ 2) (0 : ℂ →L[ℝ] ℝ) 0 := by
    have h := hasGradientAt_iff_hasFDerivAt.mp (TauCeti.hasGradientAt_norm_sq_sub (0 : ℂ) (0 : ℂ))
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp)).congr_fderiv (by simp)
  have hsum : HasFDerivAt (fun x : ℂ ↦ 8 + x.re + ‖x‖ ^ 2) Complex.reCLM 0 :=
    (((hasFDerivAt_const (8 : ℝ) (0 : ℂ)).add Complex.reCLM.hasFDerivAt).add hnorm).congr_fderiv
      (by ext v; simp)
  have hmul : HasGradientAt (nonQuantizedCoeff α) (((1 + α) ^ 2 : ℝ) : ℂ) 0 := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hsum.const_mul ((1 + α) ^ 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by rw [nonQuantizedCoeff_def])).congr_fderiv ?_
    ext v; simp [Complex.inner, -Complex.ofReal_pow, mul_comm]
  exact hmul.gradient

/-- Gradient of `x ↦ log (nonQuantizedCoeff α x)` at the origin equals `1 / 8`. -/
theorem gradient_log_nonQuantizedCoeff_zero {α : ℝ} (hα : -1 < α) :
    gradient (fun x ↦ Real.log (nonQuantizedCoeff α x)) 0 = ((1 / 8 : ℝ) : ℂ) := by
  rw [gradient_log_eq ((contDiff_nonQuantizedCoeff α).contDiffAt.of_le le_top)
    (nonQuantizedCoeff_pos hα 0).ne', gradient_nonQuantizedCoeff_zero, nonQuantizedCoeff_zero,
    Complex.real_smul, ← Complex.ofReal_mul]
  congr 1; have hαp : 1 + α ≠ 0 := by linarith
  field_simp [hαp]

/-- Norm of `∇ log (nonQuantizedCoeff α)` at the origin equals `1 / 8`. -/
theorem norm_gradient_log_nonQuantizedCoeff_zero {α : ℝ} (hα : -1 < α) :
    ‖gradient (fun x ↦ Real.log (nonQuantizedCoeff α x)) 0‖ = 1 / 8 := by
  rw [gradient_log_nonQuantizedCoeff_zero hα, Complex.norm_real, Real.norm_eq_abs]; norm_num

/-- Laplacian of `x ↦ log (nonQuantizedCoeff α x)` at the origin equals `31 / 64`. -/
theorem laplacian_log_nonQuantizedCoeff_zero {α : ℝ} (hα : -1 < α) :
    Laplacian.laplacian (fun x ↦ Real.log (nonQuantizedCoeff α x)) 0 = 31 / 64 := by
  have hre_lap : Laplacian.laplacian (fun x : ℂ ↦ x.re) 0 = 0 :=
    (analyticAt_id (𝕜 := ℂ) (z := (0 : ℂ))).harmonicAt_re.2.eq_of_nhds
  have hre_cd : ContDiffAt ℝ 2 (fun x : ℂ ↦ x.re) 0 :=
    Complex.reCLM.contDiff.contDiffAt.of_le le_top
  have h12 : ContDiffAt ℝ 2 (fun x : ℂ ↦ (8 : ℝ) + x.re) 0 := contDiffAt_const.add hre_cd
  have h3 : ContDiffAt ℝ 2 (fun x : ℂ ↦ ‖x‖ ^ 2) 0 := (contDiff_norm_sq ℝ).contDiffAt.of_le le_top
  let f : ℂ → ℝ := fun x ↦ 8 + x.re + ‖x‖ ^ 2
  have hinner : Laplacian.laplacian f 0 = 4 := by
    change Laplacian.laplacian ((fun x : ℂ ↦ (8 : ℝ) + x.re) + fun x : ℂ ↦ ‖x‖ ^ 2) 0 = 4
    rw [ContDiffAt.laplacian_add h12 h3,
      show (fun x : ℂ ↦ (8 : ℝ) + x.re) = (fun _ : ℂ ↦ (8 : ℝ)) + fun x : ℂ ↦ x.re from rfl,
      ContDiffAt.laplacian_add contDiffAt_const hre_cd,
      InnerProductSpace.laplacian_const, Pi.zero_apply, hre_lap, zero_add, zero_add,
      TauCeti.laplacian_norm_sq, Complex.finrank_real_complex]; norm_num
  have hlap : Laplacian.laplacian (nonQuantizedCoeff α) 0 = 4 * (1 + α) ^ 2 := by
    have heq : nonQuantizedCoeff α = ((1 + α) ^ 2 : ℝ) • f := by
      funext x; rw [nonQuantizedCoeff_def, Pi.smul_apply, smul_eq_mul]
    rw [heq, laplacian_smul ((1 + α) ^ 2) (h12.add h3), hinner, smul_eq_mul]; ring
  rw [laplacian_log_eq ((contDiff_nonQuantizedCoeff α).contDiffAt.of_le le_top)
    (nonQuantizedCoeff_pos hα 0).ne', hlap, gradient_nonQuantizedCoeff_zero,
    nonQuantizedCoeff_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hαp : 1 + α ≠ 0 := by linarith
  field_simp [hαp]; norm_num

/-! ### Section 2: First, Second, and Radial Correction Terms -/

/-- First-order non-radial correction `c_1^k(y) = ε (1 + α)^2 g_1(|y|) cos θ`. -/
def nqCorr1 (α ε : ℝ) (y : ℂ) : ℝ := ε * (1 + α) ^ 2 * (g1Profile α ‖y‖ * cosMode 1 y)
/-- Definitional unfolding of `nqCorr1`. -/
theorem nqCorr1_def (α ε : ℝ) (y : ℂ) :
    nqCorr1 α ε y = ε * (1 + α) ^ 2 * (g1Profile α ‖y‖ * cosMode 1 y) := by rfl
/-- Value of `nqCorr1 α ε` at `0`. -/
@[simp] theorem nqCorr1_zero (α ε : ℝ) : nqCorr1 α ε 0 = 0 := by simp [nqCorr1_def]

/-- Closed-form expression for `nqCorr1 α ε` valid everywhere on `ℂ` (including `0`). -/
theorem nqCorr1_eq (α ε : ℝ) (y : ℂ) :
    nqCorr1 α ε y =
      ε * (1 + α) ^ 2 * (-(4 * α * (1 + α))⁻¹ * (y.re / (1 + ‖y‖ ^ (2 + 2 * α)))) := by
  by_cases hy : y = 0
  · subst hy; simp [nqCorr1_def]
  · have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    rw [nqCorr1_def, g1Profile_def, cosMode_one]; field_simp [hny]

/-- Global continuity of `nqCorr1 α ε` on `ℂ` for `-1 < α`. -/
theorem continuous_nqCorr1 {α : ℝ} (hα : -1 < α) (ε : ℝ) : Continuous (nqCorr1 α ε) := by
  rw [funext (nqCorr1_eq α ε)]
  have hden : Continuous (fun y : ℂ ↦ 1 + ‖y‖ ^ (2 + 2 * α)) :=
    continuous_const.add (continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith))
  exact continuous_const.mul (continuous_const.mul (Complex.continuous_re.div hden fun y ↦ by
    linarith [Real.rpow_nonneg (norm_nonneg y) (2 + 2 * α)]))

/-- `C²` regularity of `nqCorr1 α ε` away from the origin. -/
theorem nqCorr1_contDiffOn_zero_compl (α ε : ℝ) : ContDiffOn ℝ 2 (nqCorr1 α ε) {0}ᶜ := by
  rw [funext (nqCorr1_eq α ε)]
  intro y (hy : y ≠ 0)
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hden : ContDiffAt ℝ 2 (fun z : ℂ ↦ 1 + ‖z‖ ^ (2 + 2 * α)) y :=
    contDiffAt_const.add ((Real.contDiffAt_rpow_const_of_ne hny.ne').comp y
      ((contDiffAt_norm ℝ hy).of_le le_top))
  have hden_ne : 1 + ‖y‖ ^ (2 + 2 * α) ≠ 0 := by linarith [Real.rpow_pos_of_pos hny (2 + 2 * α)]
  exact (contDiffAt_const.mul (contDiffAt_const.mul
    ((Complex.reCLM.contDiff.contDiffAt.of_le le_top).div hden hden_ne))).contDiffWithinAt

/-- Linearized PDE satisfied by `nqCorr1 α ε` away from `0`. -/
theorem nqCorr1_pde {α ε : ℝ} (hα : -1 < α) (hα0 : α ≠ 0) {y : ℂ} (hy : y ≠ 0) :
    Laplacian.laplacian (nqCorr1 α ε) y + bubblePotential α ‖y‖ * nqCorr1 α ε y =
      -ε * (1 + α) ^ 2 * y.re * ‖y‖ ^ (2 * α) * Real.exp (standardBubble α y) := by
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hode := g1Profile_ode hα hα0 hny
  have hlap := laplacian_radial_cosMode 1 hode.1 hy
  have hsmul : nqCorr1 α ε = (ε * (1 + α) ^ 2) • fun z : ℂ ↦ g1Profile α ‖z‖ * cosMode 1 z := by
    funext z; rw [nqCorr1_def, Pi.smul_apply, smul_eq_mul]
  rw [hsmul, laplacian_smul (ε * (1 + α) ^ 2) hlap.1, hlap.2, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul]
  have h1 : deriv (deriv (g1Profile α)) ‖y‖ + ‖y‖⁻¹ * deriv (g1Profile α) ‖y‖ -
      ((1 : ℕ) : ℝ) ^ 2 * ‖y‖⁻¹ ^ 2 * g1Profile α ‖y‖ +
      bubblePotential α ‖y‖ * g1Profile α ‖y‖ =
      -‖y‖ ^ (1 + 2 * α) * Real.exp (standardBubble α y) := by
    have ho := hode.2; rw [bubblePotential_def, standardBubble_def, radialBubble_def]
    push_cast; linarith
  have hrp : ‖y‖ ^ (1 + 2 * α) = ‖y‖ * ‖y‖ ^ (2 * α) := by rw [Real.rpow_add hny, Real.rpow_one]
  have hre : ‖y‖ * cosMode 1 y = y.re := by rw [cosMode_one, mul_div_cancel₀ _ hny.ne']
  linear_combination (ε * (1 + α) ^ 2 * cosMode 1 y) * h1 -
    (ε * (1 + α) ^ 2 * Real.exp (standardBubble α y) * cosMode 1 y) * hrp -
    (ε * (1 + α) ^ 2 * ‖y‖ ^ (2 * α) * Real.exp (standardBubble α y)) * hre

private lemma cosMode_one_sq {y : ℂ} (hy : y ≠ 0) :
    (cosMode 1 y) ^ 2 = (1 + cosMode 2 y) / 2 := by
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hcm : circleMap 0 ‖y‖ y.arg = y := by rw [circleMap_zero, Complex.norm_mul_exp_arg_mul_I]
  rw [← hcm, cosMode_circleMap 1 hny, cosMode_circleMap 2 hny, Nat.cast_one, one_mul,
    Nat.cast_two, Real.cos_two_mul]; ring

/-- Second-order mode-2 correction `c_2^k(y) = -ε^2 ((1 + α)^4 / 2) w_2(|y|) cos(2θ)`. -/
def nqCorr2 (α ε : ℝ) (y : ℂ) : ℝ :=
  -ε ^ 2 * ((1 + α) ^ 4 / 2) * (w2Profile α ε⁻¹ ‖y‖ * cosMode 2 y)
/-- Definitional unfolding of `nqCorr2`. -/
theorem nqCorr2_def (α ε : ℝ) (y : ℂ) :
    nqCorr2 α ε y = -ε ^ 2 * ((1 + α) ^ 4 / 2) * (w2Profile α ε⁻¹ ‖y‖ * cosMode 2 y) := by rfl
/-- Value of `nqCorr2 α ε` at `0`. -/
@[simp] theorem nqCorr2_zero (α ε : ℝ) : nqCorr2 α ε 0 = 0 := by simp [nqCorr2_def]

/-- Continuity of `nqCorr2 α ε` on `closedBall 0 ε⁻¹` for `-1 < α`, `α ≠ 1`, `0 < ε`. -/
theorem continuousOn_nqCorr2 {α ε : ℝ} (hα : -1 < α) (hα1 : α ≠ 1) (hε : 0 < ε) :
    ContinuousOn (nqCorr2 α ε) (closedBall 0 ε⁻¹) := by
  have hw_cont : ContinuousOn (fun y : ℂ ↦ w2Profile α ε⁻¹ ‖y‖) (closedBall 0 ε⁻¹) :=
    (w2Profile_continuousOn hα hα1).comp continuous_norm.continuousOn fun y hy ↦
      ⟨norm_nonneg y, mem_closedBall_zero_iff.mp hy⟩
  intro y hy
  by_cases hy0 : y = 0
  · subst hy0
    rw [ContinuousWithinAt, nqCorr2_zero]
    have ht0 : Tendsto (fun z : ℂ ↦ |ε ^ 2 * ((1 + α) ^ 4 / 2)| * |w2Profile α ε⁻¹ ‖z‖|)
        (𝓝[closedBall (0 : ℂ) ε⁻¹] 0) (𝓝 0) := by
      have h1 := ((hw_cont 0 (mem_closedBall_self (inv_nonneg.mpr hε.le))).norm.tendsto).const_mul
        |ε ^ 2 * ((1 + α) ^ 4 / 2)|
      simp only [Real.norm_eq_abs, norm_zero, w2Profile_zero, mul_zero] at h1
      exact h1
    refine squeeze_zero_norm (fun z ↦ ?_) ht0
    rw [Real.norm_eq_abs, nqCorr2_def, abs_mul, abs_mul, abs_mul, abs_neg, ← abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (abs_nonneg _) (abs_cosMode_le_one 2 z)) (abs_nonneg _)
  · have hcos : ContinuousWithinAt (cosMode 2) (closedBall 0 ε⁻¹) y :=
      ((contDiffOn_cosMode 2).continuousOn.continuousAt
        (isOpen_compl_singleton.mem_nhds hy0)).continuousWithinAt
    rw [funext (nqCorr2_def α ε)]
    exact continuousWithinAt_const.mul ((hw_cont y hy).mul hcos)

/-- `C²` regularity of `nqCorr2 α ε` on `ball 0 ε⁻¹ \ {0}`. -/
theorem nqCorr2_contDiffOn {α ε : ℝ} (hα : -1 < α) (hα1 : α ≠ 1) :
    ContDiffOn ℝ 2 (nqCorr2 α ε) (ball 0 ε⁻¹ \ {0}) := by
  intro y ⟨hyB, hy0⟩
  have hr : ‖y‖ ∈ Ioo 0 ε⁻¹ := ⟨norm_pos_iff.mpr hy0, mem_ball_zero_iff.mp hyB⟩
  rw [funext (nqCorr2_def α ε)]
  exact (contDiffAt_const.mul
    (laplacian_radial_cosMode 2 (w2Profile_ode hα hα1 hr).1 hy0).1).contDiffWithinAt

/-- Linearized PDE satisfied by `nqCorr2 α ε` on `ball 0 ε⁻¹ \ {0}`. -/
theorem nqCorr2_pde {α ε : ℝ} (hα : -1 < α) (hα1 : α ≠ 1) {y : ℂ}
    (hy : y ∈ ball (0 : ℂ) ε⁻¹ \ {0}) :
    Laplacian.laplacian (nqCorr2 α ε) y + bubblePotential α ‖y‖ * nqCorr2 α ε y =
      -ε ^ 2 * ((1 + α) ^ 4 / 2) * w2Rhs α ‖y‖ * cosMode 2 y := by
  have hr : ‖y‖ ∈ Ioo 0 ε⁻¹ := ⟨norm_pos_iff.mpr hy.2, mem_ball_zero_iff.mp hy.1⟩
  have hode := w2Profile_ode hα hα1 hr
  have hlap := laplacian_radial_cosMode 2 hode.1 hy.2
  have hsmul : nqCorr2 α ε =
      (-ε ^ 2 * ((1 + α) ^ 4 / 2)) • fun z : ℂ ↦ w2Profile α ε⁻¹ ‖z‖ * cosMode 2 z := by
    funext z; rw [nqCorr2_def, Pi.smul_apply, smul_eq_mul]
  rw [hsmul, laplacian_smul (-ε ^ 2 * ((1 + α) ^ 4 / 2)) hlap.1, hlap.2, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul]
  have h1 : deriv (deriv (w2Profile α ε⁻¹)) ‖y‖ + ‖y‖⁻¹ * deriv (w2Profile α ε⁻¹) ‖y‖ -
      ((2 : ℕ) : ℝ) ^ 2 * ‖y‖⁻¹ ^ 2 * w2Profile α ε⁻¹ ‖y‖ +
      bubblePotential α ‖y‖ * w2Profile α ε⁻¹ ‖y‖ = w2Rhs α ‖y‖ := by
    have ho := hode.2; rw [bubblePotential_def, radialBubble_def]; push_cast; linarith
  linear_combination (-ε ^ 2 * ((1 + α) ^ 4 / 2) * cosMode 2 y) * h1

/-- Radial right-hand side for the second-order mode-0 correction `nqCorr0`. -/
def nqCorr0Rhs (α ε r : ℝ) : ℝ :=
  -ε ^ 2 * r ^ (2 * α) * Real.exp (radialBubble α r) *
    ((1 + α) ^ 2 * r ^ 2 +
      ((1 + α) ^ 4 / 2) * (4 * (1 + α) ^ 2 * (g1Profile α r) ^ 2 + g1Profile α r * r))
/-- Definitional unfolding of `nqCorr0Rhs`. -/
theorem nqCorr0Rhs_def (α ε r : ℝ) :
    nqCorr0Rhs α ε r = -ε ^ 2 * r ^ (2 * α) * Real.exp (radialBubble α r) *
      ((1 + α) ^ 2 * r ^ 2 +
        ((1 + α) ^ 4 / 2) * (4 * (1 + α) ^ 2 * (g1Profile α r) ^ 2 + g1Profile α r * r)) := by
  rfl
/-- Value of `nqCorr0Rhs α ε` at `0`. -/
@[simp] theorem nqCorr0Rhs_zero (α ε : ℝ) : nqCorr0Rhs α ε 0 = 0 := by simp [nqCorr0Rhs_def]

private lemma exp_radialBubble_eq {α r : ℝ} (hr : 0 ≤ r) :
    Real.exp (radialBubble α r) = (1 + r ^ (2 + 2 * α))⁻¹ ^ 2 := by
  have hpos : 0 < 1 + r ^ (2 + 2 * α) := by linarith [Real.rpow_nonneg hr (2 + 2 * α)]
  rw [radialBubble_def, mul_comm (-2 : ℝ), Real.exp_mul, Real.exp_log hpos,
    show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast, inv_pow]

private lemma nqCorr0Rhs_eq_on_nonneg {α ε r : ℝ} (hα : -1 < α) (hr : 0 ≤ r) :
    nqCorr0Rhs α ε r =
      -ε ^ 2 * r ^ (2 + 2 * α) * (1 + r ^ (2 + 2 * α))⁻¹ ^ 2 *
        ((1 + α) ^ 2 + ((1 + α) ^ 4 / 2) *
          (4 * (1 + α) ^ 2 * (-(4 * α * (1 + α))⁻¹) ^ 2 * (1 + r ^ (2 + 2 * α))⁻¹ ^ 2 +
            -(4 * α * (1 + α))⁻¹ * (1 + r ^ (2 + 2 * α))⁻¹)) := by
  rcases hr.eq_or_lt with rfl | hr0
  · simp [Real.zero_rpow (by linarith : 2 + 2 * α ≠ 0)]
  · rw [nqCorr0Rhs_def, exp_radialBubble_eq hr0.le, g1Profile_def,
      show (2 + 2 * α : ℝ) = 2 * α + 2 by ring, Real.rpow_add hr0, Real.rpow_two]; ring

/-- Continuity of `nqCorr0Rhs α ε` on `[0, ∞)` for `-1 < α`. -/
theorem continuousOn_nqCorr0Rhs {α : ℝ} (hα : -1 < α) (ε : ℝ) :
    ContinuousOn (nqCorr0Rhs α ε) (Ici 0) := by
  have h1p : ContinuousOn (fun r : ℝ ↦ (1 + r ^ (2 + 2 * α))⁻¹) (Ici 0) :=
    ContinuousOn.inv₀
      (continuousOn_const.add (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)))
      fun _ (hr : 0 ≤ _) ↦ by linarith [Real.rpow_nonneg hr (2 + 2 * α)]
  exact (((continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith))).mul
    (h1p.pow 2)).mul (continuousOn_const.add (continuousOn_const.mul
      ((continuousOn_const.mul (h1p.pow 2)).add (continuousOn_const.mul h1p))))).congr
        fun _ hr ↦ nqCorr0Rhs_eq_on_nonneg hα hr

/-- Second-order radial mode-0 correction `c_0^k(y) = modeZeroGreen α (nqCorr0Rhs α ε) ‖y‖`. -/
def nqCorr0 (α ε : ℝ) (y : ℂ) : ℝ := modeZeroGreen α (nqCorr0Rhs α ε) ‖y‖
/-- Definitional unfolding of `nqCorr0`. -/
theorem nqCorr0_def (α ε : ℝ) (y : ℂ) :
    nqCorr0 α ε y = modeZeroGreen α (nqCorr0Rhs α ε) ‖y‖ := by rfl
/-- Value of `nqCorr0 α ε` at `0`. -/
@[simp] theorem nqCorr0_zero (α ε : ℝ) : nqCorr0 α ε 0 = 0 := by simp [nqCorr0_def]
/-- Radial invariance of `nqCorr0 α ε`. -/
theorem nqCorr0_eq_of_norm_eq (α ε : ℝ) {y₁ y₂ : ℂ} (h : ‖y₁‖ = ‖y₂‖) :
    nqCorr0 α ε y₁ = nqCorr0 α ε y₂ := by rw [nqCorr0_def, nqCorr0_def, h]

/-- Continuity of `nqCorr0 α ε` on `closedBall 0 ε⁻¹` for `-1 < α`. -/
theorem continuousOn_nqCorr0 {α : ℝ} (hα : -1 < α) (ε : ℝ) :
    ContinuousOn (nqCorr0 α ε) (closedBall 0 ε⁻¹) := by
  rw [funext (nqCorr0_def α ε)]
  exact (modeZeroGreen_continuousOn hα
    ((continuousOn_nqCorr0Rhs hα ε).mono Icc_subset_Ici_self)).comp
    continuous_norm.continuousOn fun y hy ↦ ⟨norm_nonneg y, mem_closedBall_zero_iff.mp hy⟩

/-- `C²` regularity of `nqCorr0 α ε` on `ball 0 ε⁻¹ \ {0}`. -/
theorem nqCorr0_contDiffOn {α : ℝ} (hα : -1 < α) (ε : ℝ) :
    ContDiffOn ℝ 2 (nqCorr0 α ε) (ball 0 ε⁻¹ \ {0}) := by
  intro y ⟨hyB, hy0⟩
  have hr : ‖y‖ ∈ Ioo 0 ε⁻¹ := ⟨norm_pos_iff.mpr hy0, mem_ball_zero_iff.mp hyB⟩
  have hode := modeZeroGreen_ode hα ((continuousOn_nqCorr0Rhs hα ε).mono Icc_subset_Ici_self) hr
  rw [funext (nqCorr0_def α ε)]
  exact (laplacian_radial_of_contDiffAt hode.1 hy0).1.contDiffWithinAt

/-- Linearized PDE satisfied by `nqCorr0 α ε` on `ball 0 ε⁻¹ \ {0}`. -/
theorem nqCorr0_pde {α ε : ℝ} (hα : -1 < α) {y : ℂ} (hy : y ∈ ball (0 : ℂ) ε⁻¹ \ {0}) :
    Laplacian.laplacian (nqCorr0 α ε) y + bubblePotential α ‖y‖ * nqCorr0 α ε y =
      nqCorr0Rhs α ε ‖y‖ := by
  have hr : ‖y‖ ∈ Ioo 0 ε⁻¹ := ⟨norm_pos_iff.mpr hy.2, mem_ball_zero_iff.mp hy.1⟩
  have hode := modeZeroGreen_ode hα ((continuousOn_nqCorr0Rhs hα ε).mono Icc_subset_Ici_self) hr
  rw [funext (nqCorr0_def α ε), (laplacian_radial_of_contDiffAt hode.1 hy.2).2]; exact hode.2

/-- Total second-order correction `c_k = c_0^k + c_1^k + c_2^k`. -/
def nqCorr (α ε : ℝ) (y : ℂ) : ℝ := nqCorr0 α ε y + nqCorr1 α ε y + nqCorr2 α ε y
/-- Definitional unfolding of `nqCorr`. -/
theorem nqCorr_def (α ε : ℝ) (y : ℂ) :
    nqCorr α ε y = nqCorr0 α ε y + nqCorr1 α ε y + nqCorr2 α ε y := by rfl
/-- Value of `nqCorr α ε` at `0`. -/
@[simp] theorem nqCorr_zero (α ε : ℝ) : nqCorr α ε 0 = 0 := by simp [nqCorr_def]

/-- Continuity of `nqCorr α ε` on `closedBall 0 ε⁻¹`. -/
theorem continuousOn_nqCorr {α ε : ℝ} (hα : -1 < α) (hα1 : α ≠ 1) (hε : 0 < ε) :
    ContinuousOn (nqCorr α ε) (closedBall 0 ε⁻¹) := by
  rw [funext (nqCorr_def α ε)]
  exact ((continuousOn_nqCorr0 hα ε).add (continuous_nqCorr1 hα ε).continuousOn).add
    (continuousOn_nqCorr2 hα hα1 hε)

/-- `C²` regularity of `nqCorr α ε` on `ball 0 ε⁻¹ \ {0}`. -/
theorem nqCorr_contDiffOn {α ε : ℝ} (hα : -1 < α) (hα1 : α ≠ 1) :
    ContDiffOn ℝ 2 (nqCorr α ε) (ball 0 ε⁻¹ \ {0}) := by
  rw [funext (nqCorr_def α ε)]
  exact ((nqCorr0_contDiffOn hα ε).add
    ((nqCorr1_contDiffOn_zero_compl α ε).mono fun _ hy ↦ hy.2)).add (nqCorr2_contDiffOn hα hα1)

/-! ### Section 3: Explicit Residual `nqResidual`, Regularity, and Exact PDE -/

/-- Exact residual `E_k` of the second-order approximation `U_α + c_k`. -/
def nqResidual (α ε : ℝ) (y : ℂ) : ℝ :=
  ‖y‖ ^ (2 * α) * Real.exp (standardBubble α y) *
    (nonQuantizedCoeff α (ε • y) *
        (Real.exp (nqCorr α ε y) - 1 - nqCorr α ε y - (nqCorr α ε y) ^ 2 / 2) +
      ((1 + α) ^ 2 * ε * y.re + (1 + α) ^ 2 * ε ^ 2 * ‖y‖ ^ 2) * ((nqCorr α ε y) ^ 2 / 2) +
      4 * (1 + α) ^ 2 * ((nqCorr α ε y) ^ 2 - (nqCorr1 α ε y) ^ 2) +
      (1 + α) ^ 2 * ε * y.re * (nqCorr0 α ε y + nqCorr2 α ε y) +
      (1 + α) ^ 2 * ε ^ 2 * ‖y‖ ^ 2 * nqCorr α ε y)
/-- Definitional unfolding of `nqResidual`. -/
theorem nqResidual_def (α ε : ℝ) (y : ℂ) :
    nqResidual α ε y =
      ‖y‖ ^ (2 * α) * Real.exp (standardBubble α y) *
        (nonQuantizedCoeff α (ε • y) *
            (Real.exp (nqCorr α ε y) - 1 - nqCorr α ε y - (nqCorr α ε y) ^ 2 / 2) +
          ((1 + α) ^ 2 * ε * y.re + (1 + α) ^ 2 * ε ^ 2 * ‖y‖ ^ 2) * ((nqCorr α ε y) ^ 2 / 2) +
          4 * (1 + α) ^ 2 * ((nqCorr α ε y) ^ 2 - (nqCorr1 α ε y) ^ 2) +
          (1 + α) ^ 2 * ε * y.re * (nqCorr0 α ε y + nqCorr2 α ε y) +
          (1 + α) ^ 2 * ε ^ 2 * ‖y‖ ^ 2 * nqCorr α ε y) := by rfl
/-- Value of `nqResidual α ε` at `0`. -/
@[simp] theorem nqResidual_zero (α ε : ℝ) : nqResidual α ε 0 = 0 := by simp [nqResidual_def]

/-- `C¹` regularity of `nqResidual α ε` on `ball 0 ε⁻¹ \ {0}`. -/
theorem nqResidual_contDiffOn_one {α ε : ℝ} (hα : -1 < α) (hα1 : α ≠ 1) :
    ContDiffOn ℝ 1 (nqResidual α ε) (ball 0 ε⁻¹ \ {0}) := by
  have hc0 : ContDiffOn ℝ 1 (nqCorr0 α ε) (ball 0 ε⁻¹ \ {0}) :=
    (nqCorr0_contDiffOn hα ε).of_le (by norm_num)
  have hc1 : ContDiffOn ℝ 1 (nqCorr1 α ε) (ball 0 ε⁻¹ \ {0}) :=
    ((nqCorr1_contDiffOn_zero_compl α ε).mono
      (fun _ (hy : _ ∈ ball (0 : ℂ) ε⁻¹ \ {0}) ↦ hy.2)).of_le (by norm_num)
  have hc2 : ContDiffOn ℝ 1 (nqCorr2 α ε) (ball 0 ε⁻¹ \ {0}) :=
    (nqCorr2_contDiffOn hα hα1).of_le (by norm_num)
  have hc : ContDiffOn ℝ 1 (nqCorr α ε) (ball 0 ε⁻¹ \ {0}) :=
    (nqCorr_contDiffOn hα hα1).of_le (by norm_num)
  have hrp : ContDiffOn ℝ 1 (fun y : ℂ ↦ ‖y‖ ^ (2 * α)) (ball 0 ε⁻¹ \ {0}) :=
    fun y (hy : y ∈ ball (0 : ℂ) ε⁻¹ \ {0}) ↦
      ((Real.contDiffAt_rpow_const_of_ne (norm_pos_iff.mpr hy.2).ne').comp y
        ((contDiffAt_norm ℝ hy.2).of_le le_top)).contDiffWithinAt
  have hU : ContDiffOn ℝ 1 (fun y : ℂ ↦ Real.exp (standardBubble α y)) (ball 0 ε⁻¹ \ {0}) :=
    fun y (hy : y ∈ ball (0 : ℂ) ε⁻¹ \ {0}) ↦ (Real.contDiff_exp.contDiffAt.comp y
      ((standardBubble_pde_ne_zero (α := α) hy.2).1.of_le (by norm_num))).contDiffWithinAt
  have hh : ContDiffOn ℝ 1 (fun y : ℂ ↦ nonQuantizedCoeff α (ε • y)) (ball 0 ε⁻¹ \ {0}) :=
    ((contDiff_nonQuantizedCoeff α).comp
      (contDiff_const (c := ε).smul contDiff_id)).contDiffOn.of_le le_top
  have hre : ContDiffOn ℝ 1 (fun y : ℂ ↦ y.re) (ball 0 ε⁻¹ \ {0}) :=
    Complex.reCLM.contDiff.contDiffOn.of_le le_top
  have hnsq : ContDiffOn ℝ 1 (fun y : ℂ ↦ ‖y‖ ^ 2) (ball 0 ε⁻¹ \ {0}) :=
    (contDiff_norm_sq ℝ).contDiffOn.of_le le_top
  have hexpc : ContDiffOn ℝ 1 (fun y : ℂ ↦ Real.exp (nqCorr α ε y)) (ball 0 ε⁻¹ \ {0}) :=
    Real.contDiff_exp.contDiffOn.comp hc (mapsTo_univ _ _)
  rw [funext (nqResidual_def α ε)]
  exact (hrp.mul hU).mul (((((hh.mul (((hexpc.sub contDiffOn_const).sub hc).sub
    ((hc.pow 2).div_const 2))).add ((((contDiffOn_const.mul hre).add
      (contDiffOn_const.mul hnsq)).mul ((hc.pow 2).div_const 2)))).add
      (contDiffOn_const.mul ((hc.pow 2).sub (hc1.pow 2)))).add
      ((contDiffOn_const.mul hre).mul (hc0.add hc2))).add ((contDiffOn_const.mul hnsq).mul hc))

/-- Exact pointwise residual PDE for `standardBubble α + nqCorr α ε` on `ball 0 ε⁻¹ \ {0}`. -/
theorem nqCorr_pde {α ε : ℝ} (hα : -1 < α) (hα0 : α ≠ 0) (hα1 : α ≠ 1) {y : ℂ}
    (hy : y ∈ ball (0 : ℂ) ε⁻¹ \ {0}) :
    Laplacian.laplacian (fun z ↦ standardBubble α z + nqCorr α ε z) y +
        ‖y‖ ^ (2 * α) * nonQuantizedCoeff α (ε • y) *
          Real.exp (standardBubble α y + nqCorr α ε y) =
      nqResidual α ε y := by
  have hmem : ball (0 : ℂ) ε⁻¹ \ {0} ∈ 𝓝 y := (isOpen_ball.sdiff isClosed_singleton).mem_nhds hy
  have hU_pde := standardBubble_pde_ne_zero (α := α) hy.2
  have hc0_cd : ContDiffAt ℝ 2 (nqCorr0 α ε) y := (nqCorr0_contDiffOn hα ε).contDiffAt hmem
  have hc1_cd : ContDiffAt ℝ 2 (nqCorr1 α ε) y :=
    (nqCorr1_contDiffOn_zero_compl α ε).contDiffAt (isOpen_compl_singleton.mem_nhds hy.2)
  have hc2_cd : ContDiffAt ℝ 2 (nqCorr2 α ε) y := (nqCorr2_contDiffOn hα hα1).contDiffAt hmem
  have hc_cd : ContDiffAt ℝ 2 (nqCorr α ε) y := (nqCorr_contDiffOn hα hα1).contDiffAt hmem
  have hlap_sum : Laplacian.laplacian (fun z ↦ standardBubble α z + nqCorr α ε z) y =
      Laplacian.laplacian (standardBubble α) y + (Laplacian.laplacian (nqCorr0 α ε) y +
        Laplacian.laplacian (nqCorr1 α ε) y + Laplacian.laplacian (nqCorr2 α ε) y) := by
    have h01 : ContDiffAt ℝ 2 (nqCorr0 α ε + nqCorr1 α ε) y := hc0_cd.add hc1_cd
    change Laplacian.laplacian (standardBubble α + nqCorr α ε) y = _
    rw [ContDiffAt.laplacian_add hU_pde.1 hc_cd,
      show nqCorr α ε = (nqCorr0 α ε + nqCorr1 α ε) + nqCorr2 α ε from funext (nqCorr_def α ε),
      ContDiffAt.laplacian_add h01 hc2_cd, ContDiffAt.laplacian_add hc0_cd hc1_cd]
  have hlapU : Laplacian.laplacian (standardBubble α) y =
      -8 * (1 + α) ^ 2 * ‖y‖ ^ (2 * α) * Real.exp (standardBubble α y) := by linarith [hU_pde.2]
  have hlap0 : Laplacian.laplacian (nqCorr0 α ε) y =
      nqCorr0Rhs α ε ‖y‖ - bubblePotential α ‖y‖ * nqCorr0 α ε y := by linarith [nqCorr0_pde hα hy]
  have hlap1 : Laplacian.laplacian (nqCorr1 α ε) y =
      -ε * (1 + α) ^ 2 * y.re * ‖y‖ ^ (2 * α) * Real.exp (standardBubble α y) -
        bubblePotential α ‖y‖ * nqCorr1 α ε y := by linarith [nqCorr1_pde (ε := ε) hα hα0 hy.2]
  have hlap2 : Laplacian.laplacian (nqCorr2 α ε) y =
      -ε ^ 2 * ((1 + α) ^ 4 / 2) * w2Rhs α ‖y‖ * cosMode 2 y -
        bubblePotential α ‖y‖ * nqCorr2 α ε y := by linarith [nqCorr2_pde hα hα1 hy]
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy.2
  have hw2 : w2Rhs α ‖y‖ = ‖y‖ ^ (2 * α) * Real.exp (standardBubble α y) *
      (4 * (1 + α) ^ 2 * (g1Profile α ‖y‖) ^ 2 + g1Profile α ‖y‖ * ‖y‖) := by
    rw [w2Rhs_of_pos hny, standardBubble_def]
  have hre : y.re = ‖y‖ * cosMode 1 y := by rw [cosMode_one, mul_div_cancel₀ _ hny.ne']
  rw [hlap_sum, hlapU, hlap0, hlap1, hlap2, hw2, nqCorr0Rhs_def, bubblePotential_def,
    ← standardBubble_eq_radialBubble, nqResidual_def, nonQuantizedCoeff_smul, Real.exp_add]
  have hc_eq : nqCorr α ε y = nqCorr0 α ε y + nqCorr1 α ε y + nqCorr2 α ε y := nqCorr_def α ε y
  have hquad : 4 * (1 + α) ^ 2 * (nqCorr1 α ε y) ^ 2 + (1 + α) ^ 2 * ε * y.re * nqCorr1 α ε y =
      ε ^ 2 * ((1 + α) ^ 4 / 2) *
        (4 * (1 + α) ^ 2 * (g1Profile α ‖y‖) ^ 2 + g1Profile α ‖y‖ * ‖y‖) *
        (1 + cosMode 2 y) := by
    rw [nqCorr1_def, hre]
    linear_combination (ε ^ 2 * (1 + α) ^ 4 *
      (4 * (1 + α) ^ 2 * (g1Profile α ‖y‖) ^ 2 + g1Profile α ‖y‖ * ‖y‖)) * cosMode_one_sq hy.2
  linear_combination ‖y‖ ^ (2 * α) * Real.exp (standardBubble α y) *
    (hquad + (8 * (1 + α) ^ 2 + (1 + α) ^ 2 * ε * y.re) * hc_eq)

/-! ### Section 4: Decay Lemmas and Estimates for Corrections and Residual -/

private lemma one_add_rpow_inv_le {p r : ℝ} (hp : 0 < p) (hr : 0 ≤ r) :
    (1 + r ^ p)⁻¹ ≤ (2 : ℝ) ^ p * (1 + r) ^ (-p) := by
  have h1r : 0 < 1 + r := by linarith
  have hden : 0 < 1 + r ^ p := by linarith [Real.rpow_nonneg hr p]
  rw [Real.rpow_neg h1r.le, inv_eq_one_div, ← div_eq_mul_inv,
    div_le_div_iff₀ hden (Real.rpow_pos_of_pos h1r p), one_mul]
  rcases le_or_gt r 1 with hr1 | hr1
  · exact (Real.rpow_le_rpow h1r.le (by linarith) hp.le).trans
      (le_mul_of_one_le_right (by positivity) (by linarith [Real.rpow_nonneg hr p]))
  · exact ((Real.rpow_le_rpow h1r.le (by linarith) hp.le).trans_eq
      (Real.mul_rpow (by norm_num) hr)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

private lemma one_add_rpow_inv_sq_le {α r : ℝ} (hα : -1 < α) (hr : 0 ≤ r) :
    (1 + r ^ (2 + 2 * α))⁻¹ ^ 2 ≤ (2 : ℝ) ^ (4 + 4 * α) * (1 + r) ^ (-4 - 4 * α) := by
  have h1 := one_add_rpow_inv_le (p := 2 + 2 * α) (by linarith) hr
  have h2 := pow_le_pow_left₀
    (inv_nonneg.mpr (by linarith [Real.rpow_nonneg hr (2 + 2 * α)])) h1 2
  rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast ((1 + r) ^ _) 2, ← Real.rpow_mul (by linarith)] at h2
  exact h2.trans_eq (by congr 2 <;> push_cast <;> ring)

private lemma log_le_inv_mul_rpow {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    Real.log x ≤ δ⁻¹ * x ^ δ := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)
  rw [Real.log_rpow hx] at h1
  have h2 := mul_le_mul_of_nonneg_left (by linarith : δ * Real.log x ≤ x ^ δ) (inv_nonneg.mpr hδ.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul] at h2

private lemma rpow_neg_mul_log_two_add_le {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) :
    (1 + r) ^ (-δ) * Real.log (2 + r) ≤ δ⁻¹ * (2 : ℝ) ^ δ := by
  have h1r : 0 < 1 + r := by linarith
  have h2le : (2 + r) ^ δ ≤ (2 : ℝ) ^ δ * (1 + r) ^ δ :=
    (Real.rpow_le_rpow (by linarith) (by linarith : 2 + r ≤ 2 * (1 + r)) hδ.le).trans_eq
      (Real.mul_rpow (by norm_num) h1r.le)
  calc (1 + r) ^ (-δ) * Real.log (2 + r)
      ≤ (1 + r) ^ (-δ) * (δ⁻¹ * ((2 : ℝ) ^ δ * (1 + r) ^ δ)) :=
        mul_le_mul_of_nonneg_left ((log_le_inv_mul_rpow hδ (by linarith)).trans
          (mul_le_mul_of_nonneg_left h2le (by positivity))) (Real.rpow_nonneg h1r.le _)
    _ = δ⁻¹ * (2 : ℝ) ^ δ * ((1 + r) ^ (-δ) * (1 + r) ^ δ) := by ring
    _ = δ⁻¹ * (2 : ℝ) ^ δ := by rw [← Real.rpow_add h1r, neg_add_cancel, Real.rpow_zero, mul_one]

private lemma rpow_mul_log_two_add_inv_le {δ ε : ℝ} (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ε ^ δ * Real.log (2 + ε⁻¹) ≤ δ⁻¹ * (3 : ℝ) ^ δ := by
  have h1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
  have h3 : (2 + ε⁻¹) ^ δ ≤ (3 : ℝ) ^ δ * ε ^ (-δ) :=
    ((Real.rpow_le_rpow (by linarith) (by linarith : 2 + ε⁻¹ ≤ 3 * ε⁻¹) hδ.le).trans_eq
      (Real.mul_rpow (by norm_num) (inv_nonneg.mpr hε0.le))).trans_eq
      (by rw [Real.inv_rpow hε0.le, Real.rpow_neg hε0.le])
  calc ε ^ δ * Real.log (2 + ε⁻¹)
      ≤ ε ^ δ * (δ⁻¹ * ((3 : ℝ) ^ δ * ε ^ (-δ))) :=
        mul_le_mul_of_nonneg_left ((log_le_inv_mul_rpow hδ (by linarith)).trans
          (mul_le_mul_of_nonneg_left h3 (by positivity))) (Real.rpow_nonneg hε0.le _)
    _ = δ⁻¹ * (3 : ℝ) ^ δ * (ε ^ δ * ε ^ (-δ)) := by ring
    _ = δ⁻¹ * (3 : ℝ) ^ δ := by rw [← Real.rpow_add hε0, add_neg_cancel, Real.rpow_zero, mul_one]

private lemma abs_exp_sub_one_sub_id_sub_sq_div_two_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - 1 - x - x ^ 2 / 2| ≤ |x| ^ 3 := by
  have hb := Real.exp_bound hx (n := 3) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℝ) = 1 + x + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum, show Real.exp x - (1 + x + x ^ 2 / 2) = Real.exp x - 1 - x - x ^ 2 / 2 by ring] at hb
  exact hb.trans (mul_le_of_le_one_right (pow_nonneg (abs_nonneg x) 3)
    (by norm_num [Nat.factorial]))

private lemma mul_norm_le_one_of_mem {ε : ℝ} {y : ℂ} (hε : 0 < ε)
    (hy : y ∈ closedBall (0 : ℂ) ε⁻¹) :
    ε * ‖y‖ ≤ 1 ∧ |ε * y.re| ≤ ε * ‖y‖ ∧ ε ^ 2 * ‖y‖ ^ 2 ≤ ε * ‖y‖ := by
  have hεy : ε * ‖y‖ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) hε.le
    rwa [mul_inv_cancel₀ hε.ne'] at h
  have hre : |ε * y.re| ≤ ε * ‖y‖ := by
    rw [abs_mul, abs_of_pos hε]; exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm y) hε.le
  have hsq : ε ^ 2 * ‖y‖ ^ 2 ≤ ε * ‖y‖ := by
    rw [show ε ^ 2 * ‖y‖ ^ 2 = (ε * ‖y‖) * (ε * ‖y‖) by ring]
    exact mul_le_of_le_one_right (by positivity) hεy
  exact ⟨hεy, hre, hsq⟩

/-- Decay bound for `nqCorr1 α ε` on `ℂ`. -/
theorem exists_nqCorr1_decay_bound {α : ℝ} (hα : -1 < α) (hα0 : α ≠ 0) :
    ∃ K₁ > 0, ∀ {ε : ℝ}, 0 < ε → ∀ y : ℂ,
      |nqCorr1 α ε y| ≤ K₁ * ε * ‖y‖ * (1 + ‖y‖) ^ (-2 - 2 * α) := by
  have hαp : 0 < 1 + α := by linarith
  have hne : 4 * α * (1 + α) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hα0) hαp.ne'
  have hc : 0 < (1 + α) ^ 2 * |(4 * α * (1 + α))⁻¹| :=
    mul_pos (sq_pos_of_pos hαp) (abs_pos.mpr (inv_ne_zero hne))
  refine ⟨(1 + α) ^ 2 * |(4 * α * (1 + α))⁻¹| * (2 : ℝ) ^ (2 + 2 * α), by positivity,
    fun {ε} hε y ↦ ?_⟩
  have hden : 0 < 1 + ‖y‖ ^ (2 + 2 * α) := by
    linarith [Real.rpow_nonneg (norm_nonneg y) (2 + 2 * α)]
  rw [nqCorr1_eq, abs_mul, abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos hε,
    abs_of_nonneg (sq_nonneg (1 + α)), abs_of_pos hden, div_eq_mul_inv]
  have h1 : |y.re| * (1 + ‖y‖ ^ (2 + 2 * α))⁻¹ ≤
      ‖y‖ * ((2 : ℝ) ^ (2 + 2 * α) * (1 + ‖y‖) ^ (-2 - 2 * α)) := by
    rw [show (-2 - 2 * α : ℝ) = -(2 + 2 * α) by ring]
    exact mul_le_mul (Complex.abs_re_le_norm y)
      (one_add_rpow_inv_le (p := 2 + 2 * α) (by linarith) (norm_nonneg y))
      (inv_nonneg.mpr hden.le) (norm_nonneg y)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
    (by positivity)).trans_eq (by ring)

/-- Linear bound `|nqCorr1 α ε y| ≤ K₁ * ε * ‖y‖` on `ℂ`. -/
theorem exists_nqCorr1_bound {α : ℝ} (hα : -1 < α) (hα0 : α ≠ 0) :
    ∃ K₁ > 0, ∀ {ε : ℝ}, 0 < ε → ∀ y : ℂ, |nqCorr1 α ε y| ≤ K₁ * ε * ‖y‖ := by
  obtain ⟨K₁, hK₁, hb⟩ := exists_nqCorr1_decay_bound hα hα0
  exact ⟨K₁, hK₁, fun {ε} hε y ↦ (hb hε y).trans (mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by linarith)))⟩

private lemma exists_nqCorr0_sharp_bound {α : ℝ} (hα : -1 < α) (hα0 : α ≠ 0) :
    ∃ C₀ > 0, ∀ {ε : ℝ}, 0 < ε → ∀ y ∈ closedBall (0 : ℂ) ε⁻¹,
      |nqCorr0 α ε y| ≤
        C₀ * ε ^ 2 * ‖y‖ ^ 2 * (1 + ‖y‖) ^ (max 0 (-2 * α) - 2) * Real.log (2 + ‖y‖) := by
  obtain ⟨CG, hCG, hG⟩ := exists_modeZeroGreen_bound_c0 hα hα0
  set c₁ : ℝ := -(4 * α * (1 + α))⁻¹
  set B : ℝ := (1 + α) ^ 2 + ((1 + α) ^ 4 / 2) * (4 * (1 + α) ^ 2 * c₁ ^ 2 + |c₁|)
  set M₀ : ℝ := B * (2 : ℝ) ^ (4 + 4 * α) + 1
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hM₀ : 0 < M₀ := by dsimp [M₀]; positivity
  refine ⟨CG * M₀, by positivity, fun {ε} hε y hy ↦ ?_⟩
  have hgb : ∀ t ∈ Icc 0 ε⁻¹,
      |nqCorr0Rhs α ε t| ≤ (M₀ * ε ^ 2) * t ^ (2 + 2 * α) * (1 + t) ^ (-4 - 4 * α) := by
    intro t ht
    have hDi0 : 0 ≤ (1 + t ^ (2 + 2 * α))⁻¹ :=
      inv_nonneg.mpr (by linarith [Real.rpow_nonneg ht.1 (2 + 2 * α)])
    have hDi1 : (1 + t ^ (2 + 2 * α))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Real.rpow_nonneg ht.1 (2 + 2 * α)])
    have hbr : |(1 + α) ^ 2 + ((1 + α) ^ 4 / 2) *
        (4 * (1 + α) ^ 2 * c₁ ^ 2 * (1 + t ^ (2 + 2 * α))⁻¹ ^ 2 +
          c₁ * (1 + t ^ (2 + 2 * α))⁻¹)| ≤ B := by
      have ha1 := abs_add_le ((1 + α) ^ 2) (((1 + α) ^ 4 / 2) *
        (4 * (1 + α) ^ 2 * c₁ ^ 2 * (1 + t ^ (2 + 2 * α))⁻¹ ^ 2 +
          c₁ * (1 + t ^ (2 + 2 * α))⁻¹))
      have ha2 := abs_add_le (4 * (1 + α) ^ 2 * c₁ ^ 2 * (1 + t ^ (2 + 2 * α))⁻¹ ^ 2)
        (c₁ * (1 + t ^ (2 + 2 * α))⁻¹)
      have h1 : |4 * (1 + α) ^ 2 * c₁ ^ 2 * (1 + t ^ (2 + 2 * α))⁻¹ ^ 2| ≤
          4 * (1 + α) ^ 2 * c₁ ^ 2 := by
        rw [abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hDi0 hDi1)
      have h2 : |c₁ * (1 + t ^ (2 + 2 * α))⁻¹| ≤ |c₁| := by
        rw [abs_mul, abs_of_nonneg hDi0]; exact mul_le_of_le_one_right (abs_nonneg _) hDi1
      have h3 : |((1 + α) ^ 4 / 2) * (4 * (1 + α) ^ 2 * c₁ ^ 2 * (1 + t ^ (2 + 2 * α))⁻¹ ^ 2 +
          c₁ * (1 + t ^ (2 + 2 * α))⁻¹)| ≤
          ((1 + α) ^ 4 / 2) * (4 * (1 + α) ^ 2 * c₁ ^ 2 + |c₁|) := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 + α) ^ 4 / 2)]
        exact mul_le_mul_of_nonneg_left (ha2.trans (add_le_add h1 h2)) (by positivity)
      rw [abs_of_nonneg (sq_nonneg (1 + α))] at ha1; dsimp [B]; linarith
    rw [nqCorr0Rhs_eq_on_nonneg hα ht.1, abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (sq_nonneg ε), abs_of_nonneg (Real.rpow_nonneg ht.1 _),
      abs_of_nonneg (sq_nonneg _)]
    have hprod := mul_le_mul (one_add_rpow_inv_sq_le hα ht.1) hbr (abs_nonneg _)
      (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [ht.1]) _))
    have hprod2 := mul_le_mul_of_nonneg_left hprod
      (mul_nonneg (sq_nonneg ε) (Real.rpow_nonneg ht.1 (2 + 2 * α)))
    have hMle : B * (2 : ℝ) ^ (4 + 4 * α) ≤ M₀ := by dsimp [M₀]; linarith
    have hfin := mul_le_mul_of_nonneg_right hMle
      (mul_nonneg (mul_nonneg (sq_nonneg ε) (Real.rpow_nonneg ht.1 (2 + 2 * α)))
        (Real.rpow_nonneg (by linarith [ht.1] : (0 : ℝ) ≤ 1 + t) (-4 - 4 * α)))
    linarith [hprod2, hfin]
  rw [nqCorr0_def]
  exact (hG (inv_pos.mpr hε) (by positivity)
    ((continuousOn_nqCorr0Rhs hα ε).mono Icc_subset_Ici_self) hgb ‖y‖
    ⟨norm_nonneg y, mem_closedBall_zero_iff.mp hy⟩).trans_eq (by ring)

/-- Quadratic bound `|nqCorr0 α ε y| ≤ K₀ * ε^2 * ‖y‖^2` on `closedBall 0 ε⁻¹`. -/
theorem exists_nqCorr0_bound {α : ℝ} (hα : -1 < α) (hα0 : α ≠ 0) :
    ∃ K₀ > 0, ∀ {ε : ℝ}, 0 < ε → ∀ y ∈ closedBall (0 : ℂ) ε⁻¹,
      |nqCorr0 α ε y| ≤ K₀ * ε ^ 2 * ‖y‖ ^ 2 := by
  obtain ⟨C₀, hC₀, hb⟩ := exists_nqCorr0_sharp_bound hα hα0
  let δ₀ : ℝ := min 2 (2 + 2 * α)
  have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (by linarith)
  refine ⟨C₀ * (δ₀⁻¹ * (2 : ℝ) ^ δ₀), by positivity, fun {ε} hε y hy ↦ ?_⟩
  have heq : max 0 (-2 * α) - 2 = -δ₀ := by simp only [δ₀, max_def, min_def]; split_ifs <;> linarith
  have h1 : |nqCorr0 α ε y| ≤ C₀ * ε ^ 2 * ‖y‖ ^ 2 * ((1 + ‖y‖) ^ (-δ₀) * Real.log (2 + ‖y‖)) := by
    have h := hb hε y hy; rw [heq] at h; exact h.trans_eq (by ring)
  exact h1.trans ((mul_le_mul_of_nonneg_left
    (rpow_neg_mul_log_two_add_le hδ₀ (norm_nonneg y)) (by positivity)).trans_eq (by ring))

private lemma exists_nqCorr2_sharp_bound {α : ℝ} (hα : -1 < α) (hα1 : α ≠ 1) :
    ∃ C₂ > 0, ∀ {ε : ℝ}, 0 < ε → ∀ y ∈ closedBall (0 : ℂ) ε⁻¹,
      |nqCorr2 α ε y| ≤
        C₂ * ε ^ 2 * ‖y‖ ^ 2 * (1 + ‖y‖) ^ (max (-2 : ℝ) (-4 - 4 * α)) * Real.log (2 + ‖y‖) := by
  obtain ⟨Cw, hCw, hw⟩ := exists_w2Profile_bound hα hα1
  have hαp : 0 < 1 + α := by linarith
  refine ⟨((1 + α) ^ 4 / 2) * Cw, by positivity, fun {ε} hε y hy ↦ ?_⟩
  rw [nqCorr2_def, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ε),
    abs_of_nonneg (by positivity : 0 ≤ (1 + α) ^ 4 / 2)]
  have h1 := (mul_le_of_le_one_right (abs_nonneg _) (abs_cosMode_le_one 2 y)).trans
    (hw ε⁻¹ (inv_pos.mpr hε) ‖y‖ ⟨norm_nonneg y, mem_closedBall_zero_iff.mp hy⟩)
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)

/-- Quadratic bound `|nqCorr2 α ε y| ≤ K₂ * ε^2 * ‖y‖^2` on `closedBall 0 ε⁻¹`. -/
theorem exists_nqCorr2_bound {α : ℝ} (hα : -1 < α) (hα1 : α ≠ 1) :
    ∃ K₂ > 0, ∀ {ε : ℝ}, 0 < ε → ∀ y ∈ closedBall (0 : ℂ) ε⁻¹,
      |nqCorr2 α ε y| ≤ K₂ * ε ^ 2 * ‖y‖ ^ 2 := by
  obtain ⟨C₂, hC₂, hb⟩ := exists_nqCorr2_sharp_bound hα hα1
  let δ₂ : ℝ := min 2 (4 + 4 * α)
  have hδ₂ : 0 < δ₂ := lt_min (by norm_num) (by linarith)
  refine ⟨C₂ * (δ₂⁻¹ * (2 : ℝ) ^ δ₂), by positivity, fun {ε} hε y hy ↦ ?_⟩
  have heq : max (-2 : ℝ) (-4 - 4 * α) = -δ₂ := by
    simp only [δ₂, max_def, min_def]; split_ifs <;> linarith
  have h1 : |nqCorr2 α ε y| ≤ C₂ * ε ^ 2 * ‖y‖ ^ 2 * ((1 + ‖y‖) ^ (-δ₂) * Real.log (2 + ‖y‖)) := by
    have h := hb hε y hy; rw [heq] at h; exact h.trans_eq (by ring)
  exact h1.trans ((mul_le_mul_of_nonneg_left
    (rpow_neg_mul_log_two_add_le hδ₂ (norm_nonneg y)) (by positivity)).trans_eq (by ring))

/-- Unified linear-growth bound `|nqCorr α ε y| ≤ K_c * ε * ‖y‖` on `closedBall 0 ε⁻¹`. -/
theorem exists_nqCorr_linear_bound {α : ℝ} (hα : -1 < α) (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    ∃ K_c > 0, ∀ {ε : ℝ}, 0 < ε → ∀ y ∈ closedBall (0 : ℂ) ε⁻¹,
      |nqCorr α ε y| ≤ K_c * ε * ‖y‖ := by
  obtain ⟨K₁, hK₁, hb1⟩ := exists_nqCorr1_bound hα hα0
  obtain ⟨K₀, hK₀, hb0⟩ := exists_nqCorr0_bound hα hα0
  obtain ⟨K₂, hK₂, hb2⟩ := exists_nqCorr2_bound hα hα1
  refine ⟨K₀ + K₁ + K₂, by positivity, fun {ε} hε y hy ↦ ?_⟩
  have hsq := (mul_norm_le_one_of_mem hε hy).2.2
  rw [nqCorr_def]
  have htri := (abs_add_le (nqCorr0 α ε y + nqCorr1 α ε y) (nqCorr2 α ε y)).trans
    (add_le_add (abs_add_le _ _) le_rfl)
  have h0 := (hb0 hε y hy).trans
    ((mul_assoc K₀ _ _).symm ▸ mul_le_mul_of_nonneg_left hsq hK₀.le)
  have h2 := (hb2 hε y hy).trans
    ((mul_assoc K₂ _ _).symm ▸ mul_le_mul_of_nonneg_left hsq hK₂.le)
  linarith [hb1 hε y]

private lemma sq_rpow_neg_le_on_ball {δ ε r : ℝ} (hδ2 : δ ≤ 2)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ ε⁻¹) :
    ε ^ 2 * r ^ 2 * (1 + r) ^ (-δ) ≤ (2 : ℝ) ^ (2 - δ) * ε ^ δ := by
  have h1r : 0 < 1 + r := by linarith
  have hinv1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
  have hpow : r ^ 2 * (1 + r) ^ (-δ) ≤ (1 + r) ^ (2 - δ) :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0 (by linarith : r ≤ 1 + r) 2)
      (Real.rpow_nonneg h1r.le _)).trans_eq
      (by rw [← Real.rpow_natCast (1 + r) 2, ← Real.rpow_add h1r, Nat.cast_ofNat, sub_eq_add_neg])
  have hball : (1 + r) ^ (2 - δ) ≤ (2 : ℝ) ^ (2 - δ) * ε ^ (δ - 2) :=
    ((Real.rpow_le_rpow h1r.le (by linarith : 1 + r ≤ 2 * ε⁻¹) (by linarith)).trans_eq
      (Real.mul_rpow (by norm_num) (inv_nonneg.mpr hε0.le))).trans_eq
      (by rw [Real.inv_rpow hε0.le, ← Real.rpow_neg hε0.le]; congr 2; ring)
  calc ε ^ 2 * r ^ 2 * (1 + r) ^ (-δ)
      = ε ^ 2 * (r ^ 2 * (1 + r) ^ (-δ)) := by ring
    _ ≤ ε ^ 2 * ((2 : ℝ) ^ (2 - δ) * ε ^ (δ - 2)) :=
        mul_le_mul_of_nonneg_left (hpow.trans hball) (sq_nonneg ε)
    _ = (2 : ℝ) ^ (2 - δ) * (ε ^ (2 : ℝ) * ε ^ (δ - 2)) := by rw [Real.rpow_two]; ring
    _ = (2 : ℝ) ^ (2 - δ) * ε ^ δ := by rw [← Real.rpow_add hε0]; congr 2; ring

/-- Uniform power-law decay `|nqCorr α ε y| ≤ C * ε ^ γ` on `closedBall 0 ε⁻¹` for `0 < ε ≤ 1`. -/
theorem exists_nqCorr_uniform_decay {α : ℝ} (hα : -1 < α) (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    ∃ C > 0, ∃ γ : ℝ, 0 < γ ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ y ∈ closedBall (0 : ℂ) ε⁻¹,
      |nqCorr α ε y| ≤ C * ε ^ γ := by
  obtain ⟨K₁, hK₁, hb1⟩ := exists_nqCorr1_decay_bound hα hα0
  obtain ⟨C₀, hC₀, hb0⟩ := exists_nqCorr0_sharp_bound hα hα0
  obtain ⟨C₂, hC₂, hb2⟩ := exists_nqCorr2_sharp_bound hα hα1
  let δ₀ : ℝ := min 2 (2 + 2 * α); let δ₁ : ℝ := min 1 (2 + 2 * α); let γ : ℝ := δ₁ / 2
  have hδ₁ : 0 < δ₁ := lt_min zero_lt_one (by linarith)
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hgap : 0 < δ₀ - γ := by
    have : δ₁ ≤ δ₀ := min_le_min_right (2 + 2 * α) (by norm_num); dsimp [γ]; linarith
  let e₁ : ℝ := max 0 (-1 - 2 * α)
  let B1 : ℝ := K₁ * (2 : ℝ) ^ e₁
  let B02 : ℝ := (C₀ + C₂) * (2 : ℝ) ^ (2 - δ₀) * ((δ₀ - γ)⁻¹ * (3 : ℝ) ^ (δ₀ - γ))
  refine ⟨B1 + B02, by positivity, γ, hγ, fun {ε} hε0 hε1 y hy ↦ ?_⟩
  have hr1 : ‖y‖ ≤ ε⁻¹ := mem_closedBall_zero_iff.mp hy
  have h1r : 0 < 1 + ‖y‖ := by linarith [norm_nonneg y]
  have hinv1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
  have hc1 : |nqCorr1 α ε y| ≤ B1 * ε ^ γ := by
    have hrp1 : ‖y‖ * (1 + ‖y‖) ^ (-2 - 2 * α) ≤ (1 + ‖y‖) ^ e₁ := by
      calc ‖y‖ * (1 + ‖y‖) ^ (-2 - 2 * α)
          ≤ (1 + ‖y‖) ^ (1 : ℝ) * (1 + ‖y‖) ^ (-2 - 2 * α) := by
            rw [Real.rpow_one]
            exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg h1r.le _)
        _ = (1 + ‖y‖) ^ (-1 - 2 * α) := by rw [← Real.rpow_add h1r]; congr 1; ring
        _ ≤ (1 + ‖y‖) ^ e₁ :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg y]) (le_max_right _ _)
    have hrp2 : (1 + ‖y‖) ^ e₁ ≤ (2 : ℝ) ^ e₁ * ε ^ (-e₁) :=
      ((Real.rpow_le_rpow h1r.le (by linarith : 1 + ‖y‖ ≤ 2 * ε⁻¹) (le_max_left _ _)).trans_eq
        (Real.mul_rpow (by norm_num) (inv_nonneg.mpr hε0.le))).trans_eq
        (by rw [Real.inv_rpow hε0.le, Real.rpow_neg hε0.le])
    have h1e : 1 + -e₁ = δ₁ := by simp only [e₁, δ₁, max_def, min_def]; split_ifs <;> linarith
    calc |nqCorr1 α ε y| ≤ K₁ * ε * (‖y‖ * (1 + ‖y‖) ^ (-2 - 2 * α)) :=
          (hb1 hε0 y).trans_eq (by ring)
      _ ≤ K₁ * ε * ((2 : ℝ) ^ e₁ * ε ^ (-e₁)) :=
          mul_le_mul_of_nonneg_left (hrp1.trans hrp2) (by positivity)
      _ = B1 * (ε ^ (1 : ℝ) * ε ^ (-e₁)) := by dsimp [B1]; rw [Real.rpow_one]; ring
      _ = B1 * ε ^ δ₁ := by rw [← Real.rpow_add hε0, h1e]
      _ ≤ B1 * ε ^ γ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by dsimp [γ]; linarith)) (by positivity)
  have hlog_nn : 0 ≤ Real.log (2 + ‖y‖) := Real.log_nonneg (by linarith [norm_nonneg y])
  have hcore : ε ^ 2 * ‖y‖ ^ 2 * (1 + ‖y‖) ^ (-δ₀) * Real.log (2 + ‖y‖) ≤
      (2 : ℝ) ^ (2 - δ₀) * ((δ₀ - γ)⁻¹ * (3 : ℝ) ^ (δ₀ - γ)) * ε ^ γ := by
    have hadd : ε ^ δ₀ = ε ^ (δ₀ - γ) * ε ^ γ := by rw [← Real.rpow_add hε0]; congr 1; ring
    calc ε ^ 2 * ‖y‖ ^ 2 * (1 + ‖y‖) ^ (-δ₀) * Real.log (2 + ‖y‖)
        ≤ ((2 : ℝ) ^ (2 - δ₀) * ε ^ δ₀) * Real.log (2 + ε⁻¹) :=
          mul_le_mul (sq_rpow_neg_le_on_ball (min_le_left _ _) hε0 hε1 (norm_nonneg y) hr1)
            (Real.log_le_log (by linarith [norm_nonneg y]) (by linarith)) hlog_nn (by positivity)
      _ = (2 : ℝ) ^ (2 - δ₀) * (ε ^ (δ₀ - γ) * Real.log (2 + ε⁻¹)) * ε ^ γ := by rw [hadd]; ring
      _ ≤ (2 : ℝ) ^ (2 - δ₀) * ((δ₀ - γ)⁻¹ * (3 : ℝ) ^ (δ₀ - γ)) * ε ^ γ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (rpow_mul_log_two_add_inv_le hgap hε0 hε1) (by positivity)) (by positivity)
  have heq0 : max 0 (-2 * α) - 2 = -δ₀ := by
    simp only [δ₀, max_def, min_def]; split_ifs <;> linarith
  have hc0 : |nqCorr0 α ε y| ≤
      C₀ * ((2 : ℝ) ^ (2 - δ₀) * ((δ₀ - γ)⁻¹ * (3 : ℝ) ^ (δ₀ - γ)) * ε ^ γ) := by
    have h0 : |nqCorr0 α ε y| ≤
        C₀ * (ε ^ 2 * ‖y‖ ^ 2 * (1 + ‖y‖) ^ (-δ₀) * Real.log (2 + ‖y‖)) := by
      have h := hb0 hε0 y hy; rw [heq0] at h; exact h.trans_eq (by ring)
    exact h0.trans (mul_le_mul_of_nonneg_left hcore hC₀.le)
  have hc2 : |nqCorr2 α ε y| ≤
      C₂ * ((2 : ℝ) ^ (2 - δ₀) * ((δ₀ - γ)⁻¹ * (3 : ℝ) ^ (δ₀ - γ)) * ε ^ γ) := by
    have hle2 : max (-2 : ℝ) (-4 - 4 * α) ≤ -δ₀ := by
      simp only [δ₀, max_def, min_def]; split_ifs <;> linarith
    have hrp : (1 + ‖y‖) ^ (max (-2 : ℝ) (-4 - 4 * α)) ≤ (1 + ‖y‖) ^ (-δ₀) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg y]) hle2
    have h2 : |nqCorr2 α ε y| ≤
        C₂ * (ε ^ 2 * ‖y‖ ^ 2 * (1 + ‖y‖) ^ (-δ₀) * Real.log (2 + ‖y‖)) :=
      (hb2 hε0 y hy).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrp (by positivity)) hlog_nn).trans_eq (by ring))
    exact h2.trans (mul_le_mul_of_nonneg_left hcore hC₂.le)
  rw [nqCorr_def]
  have htri := (abs_add_le (nqCorr0 α ε y + nqCorr1 α ε y) (nqCorr2 α ε y)).trans
    (add_le_add (abs_add_le _ _) le_rfl)
  have hsum : |nqCorr0 α ε y| + |nqCorr2 α ε y| ≤ B02 * ε ^ γ := by dsimp [B02]; linarith
  linarith

/-- Uniform convergence `sup_{closedBall 0 ε⁻¹} |nqCorr α ε y| → 0` as `ε → 0⁺`. -/
theorem nqCorr_uniform_tendsto_zero {α : ℝ} (hα : -1 < α) (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    ∀ δ > 0, ∃ ε₀ > 0, ∀ {ε : ℝ}, ε ∈ Ioo 0 ε₀ → ∀ y ∈ closedBall (0 : ℂ) ε⁻¹,
      |nqCorr α ε y| < δ := by
  obtain ⟨C, hC, γ, hγ, hb⟩ := exists_nqCorr_uniform_decay hα hα0 hα1
  intro δ hδ
  refine ⟨min 1 ((δ / (2 * C)) ^ γ⁻¹), lt_min zero_lt_one (by positivity), fun {ε} hε y hy ↦ ?_⟩
  have hpow : ε ^ γ < δ / (2 * C) :=
    (Real.rpow_lt_rpow hε.1.le (hε.2.trans_le (min_le_right _ _)) hγ).trans_eq
      (by rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hγ.ne', Real.rpow_one])
  have hmul : C * ε ^ γ < δ / 2 := by
    have h := mul_lt_mul_of_pos_left hpow hC
    rwa [mul_div_assoc', show C * δ / (2 * C) = δ / 2 by field_simp [hC.ne']] at h
  exact (hb hε.1 (hε.2.le.trans (min_le_left _ _)) y hy).trans_lt (by linarith)

/-- Smallness bound `|nqCorr α ε y| ≤ 1` on `closedBall 0 ε⁻¹` for sufficiently small `ε > 0`. -/
theorem exists_nqCorr_abs_le_one {α : ℝ} (hα : -1 < α) (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    ∃ ε₀ > 0, ∀ {ε : ℝ}, ε ∈ Ioo 0 ε₀ → ∀ y ∈ closedBall (0 : ℂ) ε⁻¹, |nqCorr α ε y| ≤ 1 := by
  obtain ⟨ε₀, hε₀, h⟩ := nqCorr_uniform_tendsto_zero hα hα0 hα1 1 zero_lt_one
  exact ⟨ε₀, hε₀, fun hε y hy ↦ (h hε y hy).le⟩

/-- Boundary oscillation bound on `sphere 0 ε⁻¹` for the non-radial corrections `nqCorr1`,
`nqCorr2`. -/
theorem exists_nqCorr_nonradial_sphere_bound {α : ℝ} (hα : -1 < α) (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    ∃ C_bnd > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ y ∈ sphere (0 : ℂ) ε⁻¹,
      |nqCorr1 α ε y| + |nqCorr2 α ε y| ≤
        C_bnd * ε ^ (min 2 (2 + 2 * α)) * Real.log (2 + ε⁻¹) := by
  obtain ⟨C₂, hC₂, hb2⟩ := exists_nqCorr2_sharp_bound hα hα1
  let δ₀ : ℝ := min 2 (2 + 2 * α)
  have hαp : 0 < 1 + α := by linarith
  let K₁ : ℝ := (1 + α) ^ 2 * |(4 * α * (1 + α))⁻¹|
  have hK₁ : 0 < K₁ := mul_pos (sq_pos_of_pos hαp)
    (abs_pos.mpr (inv_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hα0) hαp.ne')))
  refine ⟨2 * K₁ + C₂ * (2 : ℝ) ^ (2 - δ₀), by positivity, fun {ε} hε0 hε1 y hy ↦ ?_⟩
  have hny : ‖y‖ = ε⁻¹ := mem_sphere_zero_iff_norm.mp hy
  have hlog_ge : 1 / 2 ≤ Real.log (2 + ε⁻¹) := Real.one_half_le_log_two_add (inv_nonneg.mpr hε0.le)
  have hc1 : |nqCorr1 α ε y| ≤ 2 * K₁ * ε ^ δ₀ * Real.log (2 + ε⁻¹) := by
    have hden_pos : 0 < 1 + (ε⁻¹) ^ (2 + 2 * α) := by
      linarith [Real.rpow_pos_of_pos (inv_pos.mpr hε0) (2 + 2 * α)]
    have hinv_le : (1 + (ε⁻¹) ^ (2 + 2 * α))⁻¹ ≤ ε ^ (2 + 2 * α) := by
      rw [show ε ^ (2 + 2 * α) = ((ε⁻¹) ^ (2 + 2 * α))⁻¹ by rw [Real.inv_rpow hε0.le, inv_inv]]
      exact inv_anti₀ (Real.rpow_pos_of_pos (inv_pos.mpr hε0) _) (by linarith)
    rw [nqCorr1_eq, abs_mul, abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos hε0,
      abs_of_nonneg (sq_nonneg (1 + α)), hny, abs_of_pos hden_pos, div_eq_mul_inv]
    have hstep : ε * (1 + α) ^ 2 * (|(4 * α * (1 + α))⁻¹| *
        (|y.re| * (1 + (ε⁻¹) ^ (2 + 2 * α))⁻¹)) ≤ K₁ * ε ^ δ₀ := by
      have hm1 := mul_le_mul (hny ▸ Complex.abs_re_le_norm y) hinv_le
        (inv_nonneg.mpr hden_pos.le) (inv_nonneg.mpr hε0.le)
      calc ε * (1 + α) ^ 2 * (|(4 * α * (1 + α))⁻¹| * (|y.re| * (1 + (ε⁻¹) ^ (2 + 2 * α))⁻¹))
          ≤ ε * (1 + α) ^ 2 * (|(4 * α * (1 + α))⁻¹| * (ε⁻¹ * ε ^ (2 + 2 * α))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm1 (abs_nonneg _)) (by positivity)
        _ = K₁ * (ε * ε⁻¹) * ε ^ (2 + 2 * α) := by dsimp [K₁]; ring
        _ = K₁ * ε ^ (2 + 2 * α) := by rw [mul_inv_cancel₀ hε0.ne', mul_one]
        _ ≤ K₁ * ε ^ δ₀ := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (min_le_right _ _)) hK₁.le
    exact (hstep.trans (le_mul_of_one_le_right (by positivity) (by linarith :
      1 ≤ 2 * Real.log (2 + ε⁻¹)))).trans_eq (by ring)
  have hc2 : |nqCorr2 α ε y| ≤ C₂ * (2 : ℝ) ^ (2 - δ₀) * ε ^ δ₀ * Real.log (2 + ε⁻¹) := by
    have hle2 : max (-2 : ℝ) (-4 - 4 * α) ≤ -δ₀ := by
      simp only [δ₀, max_def, min_def]; split_ifs <;> linarith
    have hrp : (1 + ‖y‖) ^ (max (-2 : ℝ) (-4 - 4 * α)) ≤ (1 + ‖y‖) ^ (-δ₀) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg y]) hle2
    have hsp := sq_rpow_neg_le_on_ball (δ := δ₀) (min_le_left _ _) hε0 hε1 (norm_nonneg y) hny.le
    have h1 : |nqCorr2 α ε y| ≤
        C₂ * (ε ^ 2 * ‖y‖ ^ 2 * (1 + ‖y‖) ^ (-δ₀)) * Real.log (2 + ‖y‖) :=
      (hb2 hε0 y (sphere_subset_closedBall hy)).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrp (by positivity))
        (Real.log_nonneg (by linarith [norm_nonneg y]))).trans_eq (by ring))
    rw [hny] at h1 hsp
    exact (h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsp hC₂.le)
      (by linarith))).trans_eq (by ring)
  linarith

/-- Oscillation bound `|nqCorr α ε y₁ - nqCorr α ε y₂|` on `sphere 0 ε⁻¹`. -/
theorem exists_nqCorr_sphere_osc_bound {α : ℝ} (hα : -1 < α) (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    ∃ C_osc > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ y₁ ∈ sphere (0 : ℂ) ε⁻¹, ∀ y₂ ∈ sphere (0 : ℂ) ε⁻¹,
        |nqCorr α ε y₁ - nqCorr α ε y₂| ≤
          C_osc * ε ^ (min 2 (2 + 2 * α)) * Real.log (2 + ε⁻¹) := by
  obtain ⟨C, hC, hb⟩ := exists_nqCorr_nonradial_sphere_bound hα hα0 hα1
  refine ⟨2 * C, by positivity, fun {ε} hε0 hε1 y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  have h0 := nqCorr0_eq_of_norm_eq α ε
    ((mem_sphere_zero_iff_norm.mp hy₁).trans (mem_sphere_zero_iff_norm.mp hy₂).symm)
  have hdiff : nqCorr α ε y₁ - nqCorr α ε y₂ =
      (nqCorr1 α ε y₁ + nqCorr2 α ε y₁) - (nqCorr1 α ε y₂ + nqCorr2 α ε y₂) := by
    rw [nqCorr_def, nqCorr_def, h0]; ring
  rw [hdiff]
  have htri := (abs_sub (nqCorr1 α ε y₁ + nqCorr2 α ε y₁) (nqCorr1 α ε y₂ + nqCorr2 α ε y₂)).trans
    (add_le_add (abs_add_le _ _) (abs_add_le _ _))
  linarith [hb hε0 hε1 y₁ hy₁, hb hε0 hε1 y₂ hy₂]

private lemma abs_nonQuantizedCoeff_smul_le {α ε : ℝ} {y : ℂ}
    (hε : 0 < ε) (hy : y ∈ closedBall (0 : ℂ) ε⁻¹) :
    |nonQuantizedCoeff α (ε • y)| ≤ 10 * (1 + α) ^ 2 := by
  obtain ⟨hεy, hεre, hsq⟩ := mul_norm_le_one_of_mem hε hy
  rw [nonQuantizedCoeff_smul, abs_mul, abs_of_nonneg (sq_nonneg (1 + α))]
  have ha1 := abs_add_le (8 + ε * y.re) (ε ^ 2 * ‖y‖ ^ 2)
  have ha2 := abs_add_le (8 : ℝ) (ε * y.re)
  rw [abs_of_nonneg (by positivity : 0 ≤ ε ^ 2 * ‖y‖ ^ 2)] at ha1
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)] at ha2
  exact (mul_le_mul_of_nonneg_left (by linarith : |8 + ε * y.re + ε ^ 2 * ‖y‖ ^ 2| ≤ 10)
    (sq_nonneg (1 + α))).trans_eq (by ring)

private lemma abs_nqResidual_le_of_abs_corr_le_one {α ε K₁ K₀ K₂ K_c : ℝ}
    (hα : -1 < α) (hε : 0 < ε) (hK₁ : 0 ≤ K₁) (hK₀ : 0 ≤ K₀) (hK₂ : 0 ≤ K₂) (hKc : 0 ≤ K_c)
    {y : ℂ} (hy : y ∈ closedBall (0 : ℂ) ε⁻¹)
    (hc1 : |nqCorr1 α ε y| ≤ K₁ * ε * ‖y‖) (hc0 : |nqCorr0 α ε y| ≤ K₀ * ε ^ 2 * ‖y‖ ^ 2)
    (hc2 : |nqCorr2 α ε y| ≤ K₂ * ε ^ 2 * ‖y‖ ^ 2) (hc : |nqCorr α ε y| ≤ K_c * ε * ‖y‖)
    (hc_le1 : |nqCorr α ε y| ≤ 1) :
    |nqResidual α ε y| ≤
      (2 : ℝ) ^ (4 + 4 * α) * ((1 + α) ^ 2 *
        (10 * K_c ^ 3 + K_c ^ 2 + 4 * (K₀ + K₂) * (K_c + K₁) + (K₀ + K₂) + K_c)) *
        ε ^ 3 * rhsWeight α ‖y‖ := by
  by_cases hy0 : y = 0
  · subst hy0; simp [rhsWeight_def, Real.zero_rpow (by linarith : 2 + 2 * α ≠ 0)]
  have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  obtain ⟨_, hεre, hsq⟩ := mul_norm_le_one_of_mem hε hy
  have hh_le := abs_nonQuantizedCoeff_smul_le (α := α) hε hy
  have hT1 : |nonQuantizedCoeff α (ε • y) *
      (Real.exp (nqCorr α ε y) - 1 - nqCorr α ε y - (nqCorr α ε y) ^ 2 / 2)| ≤
      10 * (1 + α) ^ 2 * K_c ^ 3 * (ε ^ 3 * ‖y‖ ^ 3) := by
    rw [abs_mul]
    have hexp : |Real.exp (nqCorr α ε y) - 1 - nqCorr α ε y - (nqCorr α ε y) ^ 2 / 2| ≤
        K_c ^ 3 * (ε ^ 3 * ‖y‖ ^ 3) :=
      (abs_exp_sub_one_sub_id_sub_sq_div_two_le hc_le1).trans
        ((pow_le_pow_left₀ (abs_nonneg _) hc 3).trans_eq (by ring))
    exact (mul_le_mul hh_le hexp (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hT2 : |((1 + α) ^ 2 * ε * y.re + (1 + α) ^ 2 * ε ^ 2 * ‖y‖ ^ 2) *
      ((nqCorr α ε y) ^ 2 / 2)| ≤ (1 + α) ^ 2 * K_c ^ 2 * (ε ^ 3 * ‖y‖ ^ 3) := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
    have hpre : |(1 + α) ^ 2 * ε * y.re + (1 + α) ^ 2 * ε ^ 2 * ‖y‖ ^ 2| ≤
        2 * (1 + α) ^ 2 * (ε * ‖y‖) := by
      have ha := abs_add_le ((1 + α) ^ 2 * ε * y.re) ((1 + α) ^ 2 * ε ^ 2 * ‖y‖ ^ 2)
      have h1 : |(1 + α) ^ 2 * ε * y.re| ≤ (1 + α) ^ 2 * (ε * ‖y‖) := by
        rw [show (1 + α) ^ 2 * ε * y.re = (1 + α) ^ 2 * (ε * y.re) by ring, abs_mul,
          abs_of_nonneg (sq_nonneg (1 + α))]
        exact mul_le_mul_of_nonneg_left hεre (sq_nonneg (1 + α))
      have h2 : |(1 + α) ^ 2 * ε ^ 2 * ‖y‖ ^ 2| ≤ (1 + α) ^ 2 * (ε * ‖y‖) := by
        rw [abs_of_nonneg (by positivity : 0 ≤ (1 + α) ^ 2 * ε ^ 2 * ‖y‖ ^ 2), mul_assoc]
        exact mul_le_mul_of_nonneg_left hsq (sq_nonneg (1 + α))
      linarith
    have hcsq : |nqCorr α ε y| ^ 2 / 2 ≤ (K_c ^ 2 / 2) * (ε ^ 2 * ‖y‖ ^ 2) := by
      have hp : |nqCorr α ε y| ^ 2 ≤ K_c ^ 2 * (ε ^ 2 * ‖y‖ ^ 2) :=
        (pow_le_pow_left₀ (abs_nonneg _) hc 2).trans_eq (by ring)
      linarith
    exact (mul_le_mul hpre hcsq (by positivity) (by positivity)).trans_eq (by ring)
  have h02 : |nqCorr0 α ε y + nqCorr2 α ε y| ≤ (K₀ + K₂) * (ε ^ 2 * ‖y‖ ^ 2) := by
    linarith [(abs_add_le _ _).trans (add_le_add hc0 hc2)]
  have hT3 : |4 * (1 + α) ^ 2 * ((nqCorr α ε y) ^ 2 - (nqCorr1 α ε y) ^ 2)| ≤
      4 * (1 + α) ^ 2 * (K₀ + K₂) * (K_c + K₁) * (ε ^ 3 * ‖y‖ ^ 3) := by
    have hfac : (nqCorr α ε y) ^ 2 - (nqCorr1 α ε y) ^ 2 =
        (nqCorr0 α ε y + nqCorr2 α ε y) * (nqCorr α ε y + nqCorr1 α ε y) := by
      rw [nqCorr_def]; ring
    rw [hfac, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * (1 + α) ^ 2), abs_mul]
    have hsum : |nqCorr α ε y + nqCorr1 α ε y| ≤ (K_c + K₁) * (ε * ‖y‖) := by
      linarith [(abs_add_le _ _).trans (add_le_add hc hc1)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul h02 hsum (abs_nonneg _) (by positivity))
      (by positivity)).trans_eq (by ring)
  have hT4 : |(1 + α) ^ 2 * ε * y.re * (nqCorr0 α ε y + nqCorr2 α ε y)| ≤
      (1 + α) ^ 2 * (K₀ + K₂) * (ε ^ 3 * ‖y‖ ^ 3) := by
    rw [show (1 + α) ^ 2 * ε * y.re * (nqCorr0 α ε y + nqCorr2 α ε y) =
      (1 + α) ^ 2 * (ε * y.re) * (nqCorr0 α ε y + nqCorr2 α ε y) by ring,
      abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (1 + α))]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hεre (sq_nonneg (1 + α))) h02
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hT5 : |(1 + α) ^ 2 * ε ^ 2 * ‖y‖ ^ 2 * nqCorr α ε y| ≤
      (1 + α) ^ 2 * K_c * (ε ^ 3 * ‖y‖ ^ 3) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 + α) ^ 2 * ε ^ 2 * ‖y‖ ^ 2)]
    exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq (by ring)
  let M : ℝ := (1 + α) ^ 2 *
    (10 * K_c ^ 3 + K_c ^ 2 + 4 * (K₀ + K₂) * (K_c + K₁) + (K₀ + K₂) + K_c)
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hbr : |nonQuantizedCoeff α (ε • y) *
      (Real.exp (nqCorr α ε y) - 1 - nqCorr α ε y - (nqCorr α ε y) ^ 2 / 2) +
      ((1 + α) ^ 2 * ε * y.re + (1 + α) ^ 2 * ε ^ 2 * ‖y‖ ^ 2) * ((nqCorr α ε y) ^ 2 / 2) +
      4 * (1 + α) ^ 2 * ((nqCorr α ε y) ^ 2 - (nqCorr1 α ε y) ^ 2) +
      (1 + α) ^ 2 * ε * y.re * (nqCorr0 α ε y + nqCorr2 α ε y) +
      (1 + α) ^ 2 * ε ^ 2 * ‖y‖ ^ 2 * nqCorr α ε y| ≤ M * (ε ^ 3 * ‖y‖ ^ 3) := by
    let t1 := nonQuantizedCoeff α (ε • y) *
      (Real.exp (nqCorr α ε y) - 1 - nqCorr α ε y - (nqCorr α ε y) ^ 2 / 2)
    let t2 := ((1 + α) ^ 2 * ε * y.re + (1 + α) ^ 2 * ε ^ 2 * ‖y‖ ^ 2) * ((nqCorr α ε y) ^ 2 / 2)
    let t3 := 4 * (1 + α) ^ 2 * ((nqCorr α ε y) ^ 2 - (nqCorr1 α ε y) ^ 2)
    let t4 := (1 + α) ^ 2 * ε * y.re * (nqCorr0 α ε y + nqCorr2 α ε y)
    let t5 := (1 + α) ^ 2 * ε ^ 2 * ‖y‖ ^ 2 * nqCorr α ε y
    have htri : |t1 + t2 + t3 + t4 + t5| ≤ |t1| + |t2| + |t3| + |t4| + |t5| := by
      have h1 := abs_add_le (t1 + t2 + t3 + t4) t5
      have h2 := abs_add_le (t1 + t2 + t3) t4
      have h3 := abs_add_le (t1 + t2) t3
      have h4 := abs_add_le t1 t2
      linarith
    dsimp only [t1, t2, t3, t4, t5] at htri
    dsimp only [M]; linarith
  have hpref : ‖y‖ ^ (2 * α) * Real.exp (standardBubble α y) * ‖y‖ ^ 3 ≤
      (2 : ℝ) ^ (4 + 4 * α) * rhsWeight α ‖y‖ := by
    rw [standardBubble_eq_radialBubble, exp_radialBubble_eq hr.le, rhsWeight_def]
    have hr3 : ‖y‖ ^ (2 * α) * ‖y‖ ^ 3 = ‖y‖ ^ (2 + 2 * α) * ‖y‖ := by
      rw [← Real.rpow_natCast ‖y‖ 3, ← Real.rpow_add hr,
        show 2 * α + (3 : ℕ) = (2 + 2 * α) + 1 by push_cast; ring, Real.rpow_add hr, Real.rpow_one]
    have h1r : 0 < 1 + ‖y‖ := by linarith
    calc ‖y‖ ^ (2 * α) * (1 + ‖y‖ ^ (2 + 2 * α))⁻¹ ^ 2 * ‖y‖ ^ 3
        = ‖y‖ ^ (2 + 2 * α) * ‖y‖ * (1 + ‖y‖ ^ (2 + 2 * α))⁻¹ ^ 2 := by rw [← hr3]; ring
      _ ≤ ‖y‖ ^ (2 + 2 * α) * (1 + ‖y‖) * ((2 : ℝ) ^ (4 + 4 * α) * (1 + ‖y‖) ^ (-4 - 4 * α)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hr.le _))
            (one_add_rpow_inv_sq_le hα hr.le) (sq_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (4 + 4 * α) * (‖y‖ ^ (2 + 2 * α) *
            ((1 + ‖y‖) ^ (1 : ℝ) * (1 + ‖y‖) ^ (-4 - 4 * α))) := by rw [Real.rpow_one]; ring
      _ = (2 : ℝ) ^ (4 + 4 * α) * (‖y‖ ^ (2 + 2 * α) * (1 + ‖y‖) ^ (-3 - 4 * α)) := by
          rw [← Real.rpow_add h1r]; congr 3; ring
  rw [nqResidual_def, abs_mul, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _)
    (Real.exp_pos _).le)]
  calc ‖y‖ ^ (2 * α) * Real.exp (standardBubble α y) * _
      ≤ ‖y‖ ^ (2 * α) * Real.exp (standardBubble α y) * (M * (ε ^ 3 * ‖y‖ ^ 3)) :=
        mul_le_mul_of_nonneg_left hbr (by positivity)
    _ = (M * ε ^ 3) * (‖y‖ ^ (2 * α) * Real.exp (standardBubble α y) * ‖y‖ ^ 3) := by ring
    _ ≤ (M * ε ^ 3) * ((2 : ℝ) ^ (4 + 4 * α) * rhsWeight α ‖y‖) :=
        mul_le_mul_of_nonneg_left hpref (by positivity)
    _ = (2 : ℝ) ^ (4 + 4 * α) * M * ε ^ 3 * rhsWeight α ‖y‖ := by ring

/-- Continuity of `nqResidual α ε` on `closedBall 0 ε⁻¹` for `-1 < α`, `α ≠ 0`, `α ≠ 1`, `0 < ε`. -/
theorem continuousOn_nqResidual {α ε : ℝ} (hα : -1 < α) (hα0 : α ≠ 0) (hα1 : α ≠ 1) (hε : 0 < ε) :
    ContinuousOn (nqResidual α ε) (closedBall 0 ε⁻¹) := by
  intro y hy
  by_cases hy0 : y = 0
  · subst hy0
    obtain ⟨K₁, hK₁, hb1⟩ := exists_nqCorr1_bound hα hα0
    obtain ⟨K₀, hK₀, hb0⟩ := exists_nqCorr0_bound hα hα0
    obtain ⟨K₂, hK₂, hb2⟩ := exists_nqCorr2_bound hα hα1
    obtain ⟨K_c, hKc, hbc⟩ := exists_nqCorr_linear_bound hα hα0 hα1
    rw [ContinuousWithinAt, nqResidual_zero]
    have hle1 : ∀ᶠ z in 𝓝[closedBall (0 : ℂ) ε⁻¹] 0, |nqCorr α ε z| ≤ 1 := by
      have ht := ((continuousOn_nqCorr hα hα1 hε) 0
        (mem_closedBall_self (inv_nonneg.mpr hε.le))).norm.tendsto
      rw [nqCorr_zero, Real.norm_eq_abs, abs_zero] at ht
      filter_upwards [ht (Iic_mem_nhds zero_lt_one)] with z hz
      simpa [Real.norm_eq_abs] using hz
    let M : ℝ := (2 : ℝ) ^ (4 + 4 * α) * ((1 + α) ^ 2 *
      (10 * K_c ^ 3 + K_c ^ 2 + 4 * (K₀ + K₂) * (K_c + K₁) + (K₀ + K₂) + K_c)) * ε ^ 3
    have hrw0 : Tendsto (fun z : ℂ ↦ M * rhsWeight α ‖z‖)
        (𝓝[closedBall (0 : ℂ) ε⁻¹] 0) (𝓝 0) := by
      have hcont : Continuous (fun z : ℂ ↦ rhsWeight α ‖z‖) :=
        (continuousOn_rhsWeight hα).comp_continuous continuous_norm fun z ↦ norm_nonneg z
      have ht : Tendsto (fun z : ℂ ↦ M * rhsWeight α ‖z‖)
          (𝓝[closedBall (0 : ℂ) ε⁻¹] 0) (𝓝 (M * rhsWeight α ‖(0 : ℂ)‖)) :=
        ((hcont.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds).const_mul M
      simpa [rhsWeight_def, Real.zero_rpow (by linarith : 2 + 2 * α ≠ 0)] using ht
    refine squeeze_zero_norm' ?_ hrw0
    filter_upwards [self_mem_nhdsWithin, hle1] with z hz hz1
    rw [Real.norm_eq_abs]
    exact abs_nqResidual_le_of_abs_corr_le_one hα hε hK₁.le hK₀.le hK₂.le hKc.le hz
      (hb1 hε z) (hb0 hε z hz) (hb2 hε z hz) (hbc hε z hz) hz1
  · have hc0 := (continuousOn_nqCorr0 hα ε) y hy
    have hc1 : ContinuousWithinAt (nqCorr1 α ε) (closedBall 0 ε⁻¹) y :=
      (continuous_nqCorr1 hα ε).continuousAt.continuousWithinAt
    have hc2 := (continuousOn_nqCorr2 hα hα1 hε) y hy
    have hc := (continuousOn_nqCorr hα hα1 hε) y hy
    have hrp : ContinuousWithinAt (fun z : ℂ ↦ ‖z‖ ^ (2 * α)) (closedBall 0 ε⁻¹) y :=
      (continuous_norm.continuousAt.rpow_const
        (Or.inl (norm_ne_zero_iff.mpr hy0))).continuousWithinAt
    have hU : ContinuousWithinAt (fun z : ℂ ↦ Real.exp (standardBubble α z)) (closedBall 0 ε⁻¹) y :=
      (Real.continuous_exp.continuousAt.comp
        ((standardBubble_pde_ne_zero (α := α) hy0).1.continuousAt)).continuousWithinAt
    have hh : ContinuousWithinAt (fun z : ℂ ↦ nonQuantizedCoeff α (ε • z)) (closedBall 0 ε⁻¹) y :=
      ((contDiff_nonQuantizedCoeff α).continuous.comp
        (continuous_const_smul ε)).continuousAt.continuousWithinAt
    have hre : ContinuousWithinAt (fun z : ℂ ↦ z.re) (closedBall 0 ε⁻¹) y :=
      Complex.continuous_re.continuousAt.continuousWithinAt
    have hnsq : ContinuousWithinAt (fun z : ℂ ↦ ‖z‖ ^ 2) (closedBall 0 ε⁻¹) y :=
      (continuous_norm.pow 2).continuousAt.continuousWithinAt
    have hexpc : ContinuousWithinAt (fun z : ℂ ↦ Real.exp (nqCorr α ε z)) (closedBall 0 ε⁻¹) y :=
      Real.continuous_exp.continuousAt.comp_continuousWithinAt hc
    rw [funext (nqResidual_def α ε)]
    exact (hrp.mul hU).mul (((((hh.mul (((hexpc.sub continuousWithinAt_const).sub hc).sub
      ((hc.pow 2).div_const 2))).add ((((continuousWithinAt_const.mul hre).add
        (continuousWithinAt_const.mul hnsq)).mul ((hc.pow 2).div_const 2)))).add
        (continuousWithinAt_const.mul ((hc.pow 2).sub (hc1.pow 2)))).add
        ((continuousWithinAt_const.mul hre).mul (hc0.add hc2))).add
        ((continuousWithinAt_const.mul hnsq).mul hc))

/-- Weighted residual estimate `|nqResidual α ε y| ≤ C_E * ε^3 * rhsWeight α ‖y‖` on
`closedBall 0 ε⁻¹` for sufficiently small `ε > 0`. -/
theorem exists_nqResidual_bound {α : ℝ} (hα : -1 < α) (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    ∃ ε₀ > 0, ∃ C_E > 0, ∀ {ε : ℝ}, ε ∈ Ioo 0 ε₀ → ∀ y ∈ closedBall (0 : ℂ) ε⁻¹,
      |nqResidual α ε y| ≤ C_E * ε ^ 3 * rhsWeight α ‖y‖ := by
  obtain ⟨K₁, hK₁, hb1⟩ := exists_nqCorr1_bound hα hα0
  obtain ⟨K₀, hK₀, hb0⟩ := exists_nqCorr0_bound hα hα0
  obtain ⟨K₂, hK₂, hb2⟩ := exists_nqCorr2_bound hα hα1
  obtain ⟨K_c, hKc, hbc⟩ := exists_nqCorr_linear_bound hα hα0 hα1
  obtain ⟨ε₀, hε₀, hle1⟩ := exists_nqCorr_abs_le_one hα hα0 hα1
  have hαp : 0 < 1 + α := by linarith
  exact ⟨ε₀, hε₀, (2 : ℝ) ^ (4 + 4 * α) * ((1 + α) ^ 2 *
    (10 * K_c ^ 3 + K_c ^ 2 + 4 * (K₀ + K₂) * (K_c + K₁) + (K₀ + K₂) + K_c)), by positivity,
    fun {ε} hε y hy ↦ abs_nqResidual_le_of_abs_corr_le_one hα hε.1 hK₁.le hK₀.le hK₂.le hKc.le hy
      (hb1 hε.1 y) (hb0 hε.1 y hy) (hb2 hε.1 y hy) (hbc hε.1 y hy) (hle1 hε y hy)⟩

/-- Uniform upper bound and linear perturbation estimate for
`nonQuantizedCoeff α (ε • y) * Real.exp (nqCorr α ε y)` on `closedBall 0 ε⁻¹`. -/
theorem exists_nonQuantizedCoeff_exp_nqCorr_bounds {α : ℝ} (hα : -1 < α) (hα0 : α ≠ 0)
    (hα1 : α ≠ 1) :
    ∃ ε₀ > 0, ∃ K₁ > 0, ∃ K₂ > 0, ∀ {ε : ℝ}, ε ∈ Ioo 0 ε₀ → ∀ y ∈ closedBall (0 : ℂ) ε⁻¹,
      |nonQuantizedCoeff α (ε • y) * Real.exp (nqCorr α ε y)| ≤ K₁ ∧
        |nonQuantizedCoeff α (ε • y) * Real.exp (nqCorr α ε y) - 8 * (1 + α) ^ 2| ≤
          K₂ * ε * ‖y‖ := by
  obtain ⟨K_c, hKc, hbc⟩ := exists_nqCorr_linear_bound hα hα0 hα1
  obtain ⟨ε₀, hε₀, hle1⟩ := exists_nqCorr_abs_le_one hα hα0 hα1
  have hαp : 0 < 1 + α := by linarith
  refine ⟨ε₀, hε₀, 30 * (1 + α) ^ 2, by positivity, (20 * K_c + 2) * (1 + α) ^ 2, by positivity,
    fun {ε} hε y hy ↦ ?_⟩
  obtain ⟨_, hεre, hsq⟩ := mul_norm_le_one_of_mem hε.1 hy
  have hh_le := abs_nonQuantizedCoeff_smul_le (α := α) hε.1 hy
  have hexp1 : |Real.exp (nqCorr α ε y) - 1| ≤ 2 * |nqCorr α ε y| :=
    Real.abs_exp_sub_one_le (hle1 hε y hy)
  have hexp_le : Real.exp (nqCorr α ε y) ≤ 3 := by linarith [(abs_le.mp hexp1).2, hle1 hε y hy]
  refine ⟨?_, ?_⟩
  · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul hh_le hexp_le (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  · have hsplit : nonQuantizedCoeff α (ε • y) * Real.exp (nqCorr α ε y) - 8 * (1 + α) ^ 2 =
        nonQuantizedCoeff α (ε • y) * (Real.exp (nqCorr α ε y) - 1) +
          (nonQuantizedCoeff α (ε • y) - 8 * (1 + α) ^ 2) := by ring
    have hp1 : |nonQuantizedCoeff α (ε • y) * (Real.exp (nqCorr α ε y) - 1)| ≤
        20 * K_c * (1 + α) ^ 2 * (ε * ‖y‖) := by
      rw [abs_mul]
      have h2 : |Real.exp (nqCorr α ε y) - 1| ≤ 2 * K_c * (ε * ‖y‖) :=
        hexp1.trans ((mul_le_mul_of_nonneg_left (hbc hε.1 y hy) zero_le_two).trans_eq (by ring))
      exact (mul_le_mul hh_le h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hp2 : |nonQuantizedCoeff α (ε • y) - 8 * (1 + α) ^ 2| ≤
        2 * (1 + α) ^ 2 * (ε * ‖y‖) := by
      rw [nonQuantizedCoeff_smul, show (1 + α) ^ 2 * (8 + ε * y.re + ε ^ 2 * ‖y‖ ^ 2) -
        8 * (1 + α) ^ 2 = (1 + α) ^ 2 * (ε * y.re + ε ^ 2 * ‖y‖ ^ 2) by ring,
        abs_mul, abs_of_nonneg (sq_nonneg (1 + α))]
      have ha := abs_add_le (ε * y.re) (ε ^ 2 * ‖y‖ ^ 2)
      rw [abs_of_nonneg (by positivity : 0 ≤ ε ^ 2 * ‖y‖ ^ 2)] at ha
      exact (mul_le_mul_of_nonneg_left (by linarith : |ε * y.re + ε ^ 2 * ‖y‖ ^ 2| ≤ 2 * (ε * ‖y‖))
        (sq_nonneg (1 + α))).trans_eq (by ring)
    rw [hsplit]
    exact ((abs_add_le _ _).trans (add_le_add hp1 hp2)).trans_eq (by ring)

end Papers.arxiv_2305_07264
end
end
