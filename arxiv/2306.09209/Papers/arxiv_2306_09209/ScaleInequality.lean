module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basharat Rashid, Majed Haddad, Shahid
   Mehraj Shah, "Bayesian Game Formulation of Power Allocation in Multiple Access Wiretap
   Channel with Incomplete CSI", arXiv:2306.09209 (v2), https://arxiv.org/abs/2306.09209.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2306_09209.EfficiencyAndPoA
public import Papers.arxiv_2306_09209.ProductChannel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.AffineSpace.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SCALE Logarithmic Lower Bound and Dyadic Change of Variables

This module formalizes the Papandriopoulos–Evans SCALE logarithmic lower bound, the dyadic
log-power change of variables $P_{ij}^k = 2^{\tilde{P}_{ij}^k}$, and the transformed convex
average-power feasible set from Section IV-A of Rashid, Haddad, and Shah (`arXiv:2306.09209v2`).

## Main declarations

- `scaleOmega`, `scaleOffsetNat`, `scaleOffsetLog2`, `strictConvexOn_log_one_add_exp`,
  `scaleOmega_mul_log_add_offset_lt`, `scaleOmega_mul_log_add_offset_le`,
  `scaleOmega_mul_log_add_offset_eq_iff`, `scaleOmega_mul_log2_add_offset_le`,
  `scaleOmega_mul_log2_add_offset_eq_iff`: SCALE weight, offsets, global lower bound, and tangency
  characterization $z = z_0$.
- `convexOn_log_add_mul_two_rpow`, `convexOn_log_add_two_mul_two_rpow`: log-sum-exp convexity of
  dyadic interference denominators via `Finset.convexOn_univ_logSumExp`.
- `sinrBob`, `sinrEve`, `ChangeOfVarsValid`, `degradedStateSecrecy_eq_log_sinr_sub`,
  `twoUserSocialWelfare_eq_log_sinr`: dyadic SINR coordinates and social-welfare decomposition.
- `expAvgPowerSet`, `dcTransformedBudgetSet`, `convex_dcTransformedBudgetSet`,
  `nonempty_dcTransformedBudgetSet`, `mem_dcTransformedBudgetSet_iff_avgPowerProfileSet`: convex
  transformed average-power feasible set.
- `expAvgPowerNonnegSet`, `empty_expAvgPowerNonnegSet_of_lt`: infeasibility of imposing
  $\tilde{P}_{ij}^k \ge 0$ when $\overline{P}^k < 1$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2306.09209v2`, Section IV-A):
- `\label{eq:30}`–`\label{eq:31}` (lines 325–334): `scaleOmega`, `scaleOffsetNat`,
  `scaleOffsetLog2`, `scaleOmega_mul_log_add_offset_le`, `scaleOmega_mul_log_add_offset_eq_iff`,
  `scaleOmega_mul_log2_add_offset_le`, `scaleOmega_mul_log2_add_offset_eq_iff`.
- `\label{eq:32}` (lines 335–340): `sinrBob`, `sinrEve`, `ChangeOfVarsValid`,
  `twoUserSocialWelfare_eq_log_sinr`, `dcTransformedBudgetSet`, `convex_dcTransformedBudgetSet`.

## Formalization notes

- Problem `\label{eq:32}` (`main.tex` line 339) prints $\tilde{P}_{ij}^k \ge 0$ alongside
  $\mathbb{E}[2^{\tilde{P}_{ij}^k}] \le \overline{P}^k$. Because $2^{\tilde{P}_{ij}^k} \ge 1$ when
  $\tilde{P}_{ij}^k \ge 0$, that literal set is empty whenever $\overline{P}^k < 1$
  (`empty_expAvgPowerNonnegSet_of_lt`); `dcTransformedBudgetSet` leaves $\tilde{P}_{ij}^k \in
  \mathbb{R}$ unconstrained in sign since $2^{\tilde{P}_{ij}^k} > 0$ holds automatically.
-/

public section

namespace Papers.arxiv_2306_09209

open Set

section ScaleBound

/-- SCALE weight $\omega(z_0) = z_0 / (1 + z_0)$. -/
noncomputable def scaleOmega (z₀ : ℝ) : ℝ := z₀ / (1 + z₀)

/-- Definitional equality for `scaleOmega`. -/
theorem scaleOmega_def (z₀ : ℝ) : scaleOmega z₀ = z₀ / (1 + z₀) := by rfl

@[simp, grind =]
theorem scaleOmega_zero : scaleOmega 0 = 0 := by simp [scaleOmega]

/-- Nonnegativity of `scaleOmega z₀` for `0 ≤ z₀`. -/
theorem scaleOmega_nonneg {z₀ : ℝ} (hz : 0 ≤ z₀) : 0 ≤ scaleOmega z₀ := by
  rw [scaleOmega]; positivity

/-- Natural-logarithm SCALE offset $\Omega(z_0) = \ln(1 + z_0) - \frac{z_0}{1 + z_0} \ln z_0$. -/
noncomputable def scaleOffsetNat (z₀ : ℝ) : ℝ := Real.log (1 + z₀) - (z₀ / (1 + z₀)) * Real.log z₀

/-- Definitional equality for `scaleOffsetNat`. -/
theorem scaleOffsetNat_def (z₀ : ℝ) :
    scaleOffsetNat z₀ = Real.log (1 + z₀) - (z₀ / (1 + z₀)) * Real.log z₀ := by rfl

/-- Base-2 SCALE offset $\Omega_2(z_0) = \log_2(1 + z_0) - \frac{z_0}{1 + z_0} \log_2 z_0$. -/
noncomputable def scaleOffsetLog2 (z₀ : ℝ) : ℝ :=
  Real.logb 2 (1 + z₀) - (z₀ / (1 + z₀)) * Real.logb 2 z₀

/-- Definitional equality for `scaleOffsetLog2`. -/
theorem scaleOffsetLog2_def (z₀ : ℝ) :
    scaleOffsetLog2 z₀ = Real.logb 2 (1 + z₀) - (z₀ / (1 + z₀)) * Real.logb 2 z₀ := by rfl

/-- Base-2 SCALE offset equals the natural-logarithm offset divided by $\ln 2$. -/
theorem scaleOffsetLog2_eq_div_log_two (z₀ : ℝ) :
    scaleOffsetLog2 z₀ = scaleOffsetNat z₀ / Real.log 2 := by
  rw [scaleOffsetLog2, scaleOffsetNat, Real.logb, Real.logb, mul_div_assoc', sub_div]

private lemma hasDerivAt_log_one_add_exp (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.log (1 + Real.exp x)) (Real.exp t / (1 + Real.exp t)) t :=
  ((Real.hasDerivAt_exp t).const_add 1).log (by positivity)

/-- Strict convexity of $t \mapsto \ln(1 + e^t)$ on $\mathbb{R}$. -/
theorem strictConvexOn_log_one_add_exp :
    StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.log (1 + Real.exp t)) := by
  have hmono : StrictMono (fun t : ℝ ↦ Real.exp t / (1 + Real.exp t)) :=
    strictMono_of_deriv_pos fun t ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦ Real.exp x / (1 + Real.exp x))
          (Real.exp t / (1 + Real.exp t) ^ 2) t :=
        ((Real.hasDerivAt_exp t).div ((Real.hasDerivAt_exp t).const_add 1)
          (by positivity)).congr_deriv (by ring)
      rw [hd.deriv]; positivity
  exact StrictMonoOn.strictConvexOn_of_deriv convex_univ
    (continuous_iff_continuousAt.mpr
      fun t ↦ (hasDerivAt_log_one_add_exp t).continuousAt).continuousOn
    fun a _ b _ hab ↦ by
      rw [(hasDerivAt_log_one_add_exp a).deriv, (hasDerivAt_log_one_add_exp b).deriv]
      exact hmono hab

private lemma log_one_add_exp_tangent_lt {t₀ t : ℝ} (hne : t ≠ t₀) :
    Real.log (1 + Real.exp t₀) + (Real.exp t₀ / (1 + Real.exp t₀)) * (t - t₀) <
      Real.log (1 + Real.exp t) := by
  rcases hne.lt_or_gt with hlt | hgt
  · have h := strictConvexOn_log_one_add_exp.slope_lt_of_hasDerivAt (mem_univ t) (mem_univ t₀)
      hlt (hasDerivAt_log_one_add_exp t₀)
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hlt)] at h; linarith
  · have h := strictConvexOn_log_one_add_exp.lt_slope_of_hasDerivAt (mem_univ t₀) (mem_univ t)
      hgt (hasDerivAt_log_one_add_exp t₀)
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hgt)] at h; linarith

/-- Strict natural-logarithm SCALE inequality $\omega(z_0) \ln z + \Omega(z_0) < \ln(1 + z)$ for
positive $z \neq z_0$. -/
theorem scaleOmega_mul_log_add_offset_lt {z z₀ : ℝ} (hz : 0 < z) (hz₀ : 0 < z₀) (hne : z ≠ z₀) :
    scaleOmega z₀ * Real.log z + scaleOffsetNat z₀ < Real.log (1 + z) := by
  have hlt := log_one_add_exp_tangent_lt
    (fun h ↦ hne ((Real.log_injOn_pos (mem_Ioi.mpr hz) (mem_Ioi.mpr hz₀)) h))
  rw [Real.exp_log hz₀, Real.exp_log hz] at hlt; rw [scaleOmega, scaleOffsetNat]; linarith

/-- Natural-logarithm SCALE lower bound $\omega(z_0) \ln z + \Omega(z_0) \le \ln(1 + z)$ for
$z, z_0 > 0$. -/
theorem scaleOmega_mul_log_add_offset_le {z z₀ : ℝ} (hz : 0 < z) (hz₀ : 0 < z₀) :
    scaleOmega z₀ * Real.log z + scaleOffsetNat z₀ ≤ Real.log (1 + z) := by
  by_cases h : z = z₀
  · subst h; rw [scaleOmega, scaleOffsetNat]; exact le_of_eq (by ring)
  · exact (scaleOmega_mul_log_add_offset_lt hz hz₀ h).le

/-- Natural-logarithm SCALE lower bound holds with equality on $(0, \infty)$ if and only if
$z = z_0$. -/
theorem scaleOmega_mul_log_add_offset_eq_iff {z z₀ : ℝ} (hz : 0 < z) (hz₀ : 0 < z₀) :
    scaleOmega z₀ * Real.log z + scaleOffsetNat z₀ = Real.log (1 + z) ↔ z = z₀ :=
  ⟨fun heq ↦ by by_contra hne; exact (scaleOmega_mul_log_add_offset_lt hz hz₀ hne).ne heq,
   fun heq ↦ by subst heq; rw [scaleOmega, scaleOffsetNat]; ring⟩

/-- Base-2 SCALE lower bound $\omega(z_0) \log_2 z + \Omega_2(z_0) \le \log_2(1 + z)$ for
$z, z_0 > 0$. -/
theorem scaleOmega_mul_log2_add_offset_le {z z₀ : ℝ} (hz : 0 < z) (hz₀ : 0 < z₀) :
    scaleOmega z₀ * Real.logb 2 z + scaleOffsetLog2 z₀ ≤ Real.logb 2 (1 + z) := by
  rw [Real.logb, Real.logb, scaleOffsetLog2_eq_div_log_two, mul_div_assoc', ← add_div]
  exact div_le_div_of_nonneg_right (scaleOmega_mul_log_add_offset_le hz hz₀)
    (Real.log_pos one_lt_two).le

/-- Base-2 SCALE lower bound holds with equality on $(0, \infty)$ if and only if $z = z_0$. -/
theorem scaleOmega_mul_log2_add_offset_eq_iff {z z₀ : ℝ} (hz : 0 < z) (hz₀ : 0 < z₀) :
    scaleOmega z₀ * Real.logb 2 z + scaleOffsetLog2 z₀ = Real.logb 2 (1 + z) ↔ z = z₀ := by
  rw [Real.logb, Real.logb, scaleOffsetLog2_eq_div_log_two, mul_div_assoc', ← add_div,
    div_left_inj₀ (Real.log_pos one_lt_two).ne']
  exact scaleOmega_mul_log_add_offset_eq_iff hz hz₀

private lemma convexOn_univ_comp_affine_loc {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (f : F → ℝ) {φ : E → F} (hf : ConvexOn ℝ Set.univ f)
    (hφ : ∀ x y (a b : ℝ), a + b = 1 → φ (a • x + b • y) = a • φ x + b • φ y) :
    ConvexOn ℝ Set.univ (fun x ↦ f (φ x)) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    dsimp only; rw [hφ x y a b hab]; exact hf.2 (mem_univ _) (mem_univ _) ha hb hab⟩

/-- Convexity of $x \mapsto \ln(a + b \cdot 2^x)$ on $\mathbb{R}$ for $a > 0, b \ge 0$ via
`Finset.convexOn_univ_logSumExp`. -/
theorem convexOn_log_add_mul_two_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.log (a + b * (2 : ℝ) ^ x)) := by
  rcases hb.eq_or_lt with rfl | hb_pos
  · simpa using convexOn_const (Real.log a) convex_univ
  · let φ : ℝ → (Fin 2 → ℝ) := fun x ↦ ![Real.log a, Real.log b + Real.log 2 * x]
    have hc := convexOn_univ_comp_affine_loc _ (φ := φ)
      (Finset.convexOn_univ_logSumExp Finset.univ_nonempty)
      fun x y c d hcd ↦ funext fun i ↦ by
        rcases i with ⟨_ | _ | _, hi⟩
        · dsimp [φ]; rw [eq_sub_of_add_eq' hcd]; ring
        · dsimp [φ]; rw [eq_sub_of_add_eq' hcd]; ring
        · omega
    refine hc.congr fun x _ ↦ ?_
    dsimp only; rw [Finset.logSumExp_def, Fin.sum_univ_two]
    simp [φ, Real.exp_log ha, Real.exp_add, Real.exp_log hb_pos,
      ← Real.rpow_def_of_pos zero_lt_two]

/-- Joint convexity of $(u, v) \mapsto \ln(a + b \cdot 2^u + c \cdot 2^v)$ on $\mathbb{R}^2$ for
$a, b, c > 0$ via `Finset.convexOn_univ_logSumExp`. -/
theorem convexOn_log_add_two_mul_two_rpow {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ConvexOn ℝ Set.univ
      (fun p : ℝ × ℝ ↦ Real.log (a + b * (2 : ℝ) ^ p.1 + c * (2 : ℝ) ^ p.2)) := by
  let φ : ℝ × ℝ → (Fin 3 → ℝ) :=
    fun p ↦ ![Real.log a, Real.log b + Real.log 2 * p.1, Real.log c + Real.log 2 * p.2]
  have hc' := convexOn_univ_comp_affine_loc _ (φ := φ)
    (Finset.convexOn_univ_logSumExp Finset.univ_nonempty)
    fun x y u v huv ↦ funext fun i ↦ by
      rcases i with ⟨_ | _ | _ | _, hi⟩
      · dsimp [φ]; rw [eq_sub_of_add_eq' huv]; ring
      · dsimp [φ]; rw [eq_sub_of_add_eq' huv]; ring
      · dsimp [φ]; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, eq_sub_of_add_eq' huv]; ring
      · omega
  refine hc'.congr fun p _ ↦ ?_
  dsimp only; rw [Finset.logSumExp_def, Fin.sum_univ_three]
  simp [φ, Real.exp_log ha, Real.exp_add, Real.exp_log hb, Real.exp_log hc,
    ← Real.rpow_def_of_pos zero_lt_two, add_assoc]

/-- Rational quadratic upper bound on the natural-logarithm SCALE approximation gap for
$z, z_0 > 0$. -/
theorem scale_gap_le_sq {z z₀ : ℝ} (hz : 0 < z) (hz₀ : 0 < z₀) :
    Real.log (1 + z) - (scaleOmega z₀ * Real.log z + scaleOffsetNat z₀) ≤
      (z - z₀) ^ 2 / ((1 + z₀) * z) := by
  have h1 : Real.log ((1 + z) / (1 + z₀)) ≤ (1 + z) / (1 + z₀) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (z₀ / z) ≤ z₀ / z - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at h1
  rw [Real.log_div hz₀.ne' hz.ne'] at h2
  have h2' := mul_le_mul_of_nonneg_left h2 (div_nonneg hz₀.le (by positivity : 0 ≤ 1 + z₀))
  have hid : Real.log (1 + z) - (scaleOmega z₀ * Real.log z + scaleOffsetNat z₀) =
      (Real.log (1 + z) - Real.log (1 + z₀)) + (z₀ / (1 + z₀)) * (Real.log z₀ - Real.log z) := by
    rw [scaleOmega, scaleOffsetNat]; ring
  have hrat : ((1 + z) / (1 + z₀) - 1) + (z₀ / (1 + z₀)) * (z₀ / z - 1) =
      (z - z₀) ^ 2 / ((1 + z₀) * z) := by
    field_simp [(by positivity : (1 + z₀) ≠ 0), hz.ne']; ring
  linarith

private lemma two_mul_sub_div_add_le_log {u : ℝ} (hu : 1 ≤ u) :
    2 * (u - 1) / (u + 1) ≤ Real.log u := by
  let f : ℝ → ℝ := fun x ↦ Real.log x - 2 * (x - 1) / (x + 1)
  have hdf : ∀ x ∈ Ici (1 : ℝ),
      HasDerivAt f ((x - 1) ^ 2 / (x * (x + 1) ^ 2)) x := fun x hx ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le one_pos hx
    have hx1_pos : 0 < x + 1 := by linarith
    have hn : HasDerivAt (fun y : ℝ ↦ 2 * (y - 1)) 2 x :=
      (((hasDerivAt_id x).sub_const 1).const_mul 2).congr_deriv (by ring)
    have hd : HasDerivAt (fun y : ℝ ↦ y + 1) 1 x :=
      ((hasDerivAt_id x).add_const 1).congr_deriv (by ring)
    exact ((Real.hasDerivAt_log hx_pos.ne').sub (hn.div hd hx1_pos.ne')).congr_deriv
      (by field_simp [hx_pos.ne', hx1_pos.ne']; ring)
  have hmono : MonotoneOn f (Ici 1) := monotoneOn_of_deriv_nonneg (convex_Ici 1)
    (fun x hx ↦ (hdf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hdf x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    fun x hx ↦ by
      have hx1 : (1 : ℝ) ≤ x := interior_subset hx
      rw [(hdf x hx1).deriv]; positivity
  have h0 : f 1 ≤ f u := hmono (le_rfl : (1 : ℝ) ∈ Ici 1) hu hu
  dsimp only [f] at h0; rw [Real.log_one] at h0; norm_num at h0; linarith

private lemma log_le_sq_sub_one_div_two {u : ℝ} (hu : 1 ≤ u) :
    Real.log u ≤ (u ^ 2 - 1) / (2 * u) := by
  let g : ℝ → ℝ := fun x ↦ (x ^ 2 - 1) / (2 * x) - Real.log x
  have hdg : ∀ x ∈ Ici (1 : ℝ), HasDerivAt g ((x - 1) ^ 2 / (2 * x ^ 2)) x := fun x hx ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le one_pos hx
    have hn : HasDerivAt (fun y : ℝ ↦ y ^ 2 - 1) (2 * x) x :=
      (((hasDerivAt_pow 2 x).sub_const 1)).congr_deriv (by ring)
    have hd : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x :=
      ((hasDerivAt_id x).const_mul 2).congr_deriv (by ring)
    exact ((hn.div hd (by positivity)).sub (Real.hasDerivAt_log hx_pos.ne')).congr_deriv
      (by field_simp [hx_pos.ne']; ring)
  have hmono : MonotoneOn g (Ici 1) := monotoneOn_of_deriv_nonneg (convex_Ici 1)
    (fun x hx ↦ (hdg x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hdg x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    fun x hx ↦ by
      have hx1 : (1 : ℝ) ≤ x := interior_subset hx
      rw [(hdg x hx1).deriv]; positivity
  have h0 : g 1 ≤ g u := hmono (le_rfl : (1 : ℝ) ∈ Ici 1) hu hu
  dsimp only [g] at h0; rw [Real.log_one] at h0; norm_num at h0; linarith

/-- Rational Padé lower bound on the natural-logarithm SCALE approximation gap for
$0 < z_0 \le z$. -/
theorem scale_gap_ge_pade {z z₀ : ℝ} (hz₀ : 0 < z₀) (hle : z₀ ≤ z) :
    let u₁ := (1 + z) / (1 + z₀)
    let u₂ := z / z₀
    2 * (u₁ - 1) / (u₁ + 1) - (z₀ / (1 + z₀)) * ((u₂ ^ 2 - 1) / (2 * u₂)) ≤
      Real.log (1 + z) - (scaleOmega z₀ * Real.log z + scaleOffsetNat z₀) := by
  intro u₁ u₂
  have hz : 0 < z := hz₀.trans_le hle
  have hu₁ : 1 ≤ u₁ := (one_le_div (by positivity)).mpr (by linarith)
  have hu₂ : 1 ≤ u₂ := (one_le_div hz₀).mpr hle
  have h1 := two_mul_sub_div_add_le_log hu₁
  have h2 := mul_le_mul_of_nonneg_left (log_le_sq_sub_one_div_two hu₂)
    (div_nonneg hz₀.le (by positivity : 0 ≤ 1 + z₀))
  dsimp only [u₁, u₂] at h1 h2
  rw [Real.log_div (by positivity) (by positivity)] at h1
  rw [Real.log_div hz.ne' hz₀.ne'] at h2
  have hid : Real.log (1 + z) - (scaleOmega z₀ * Real.log z + scaleOffsetNat z₀) =
      (Real.log (1 + z) - Real.log (1 + z₀)) - (z₀ / (1 + z₀)) * (Real.log z - Real.log z₀) := by
    rw [scaleOmega, scaleOffsetNat]; ring
  dsimp only [u₁, u₂]; linarith

end ScaleBound

section DyadicChangeOfVariables

variable {L : Type*}

/-- Bob's SINR $z_{ij,nm}^{b,k}$ in dyadic log-power coordinates $\tilde{P}$. -/
noncomputable def sinrBob (sigmaSq : ℝ) (h : L → ℝ) (tP : Fin 2 → L × L → ℝ) (k : Fin 2)
    (p q : L × L) : ℝ :=
  h p.1 * (2 : ℝ) ^ (tP k p) / (sigmaSq + h q.1 * (2 : ℝ) ^ (tP (oppPlayer k) q))

/-- Definitional equality for `sinrBob`. -/
theorem sinrBob_def (sigmaSq : ℝ) (h : L → ℝ) (tP : Fin 2 → L × L → ℝ) (k : Fin 2)
    (p q : L × L) :
    sinrBob sigmaSq h tP k p q =
      h p.1 * (2 : ℝ) ^ (tP k p) / (sigmaSq + h q.1 * (2 : ℝ) ^ (tP (oppPlayer k) q)) := by rfl

/-- Eve's SINR $z_{ij,nm}^{e,k}$ in dyadic log-power coordinates $\tilde{P}$. -/
noncomputable def sinrEve (sigmaSq : ℝ) (g : L → ℝ) (tP : Fin 2 → L × L → ℝ) (k : Fin 2)
    (p q : L × L) : ℝ :=
  g p.2 * (2 : ℝ) ^ (tP k p) / (sigmaSq + g q.2 * (2 : ℝ) ^ (tP (oppPlayer k) q))

/-- Definitional equality for `sinrEve`. -/
theorem sinrEve_def (sigmaSq : ℝ) (g : L → ℝ) (tP : Fin 2 → L × L → ℝ) (k : Fin 2)
    (p q : L × L) :
    sinrEve sigmaSq g tP k p q =
      g p.2 * (2 : ℝ) ^ (tP k p) / (sigmaSq + g q.2 * (2 : ℝ) ^ (tP (oppPlayer k) q)) := by rfl

/-- Strict positivity of `sinrBob` when $\sigma^2 > 0$ and Bob channel gains are positive. -/
theorem sinrBob_pos {sigmaSq : ℝ} {h : L → ℝ} (hsigma : 0 < sigmaSq) (hh : ∀ i, 0 < h i)
    (tP : Fin 2 → L × L → ℝ) (k : Fin 2) (p q : L × L) : 0 < sinrBob sigmaSq h tP k p q :=
  div_pos (mul_pos (hh p.1) (Real.rpow_pos_of_pos zero_lt_two _))
    (add_pos hsigma (mul_pos (hh q.1) (Real.rpow_pos_of_pos zero_lt_two _)))

/-- Strict positivity of `sinrEve` when $\sigma^2 > 0$ and Eve channel gains are positive. -/
theorem sinrEve_pos {sigmaSq : ℝ} {g : L → ℝ} (hsigma : 0 < sigmaSq) (hg : ∀ j, 0 < g j)
    (tP : Fin 2 → L × L → ℝ) (k : Fin 2) (p q : L × L) : 0 < sinrEve sigmaSq g tP k p q :=
  div_pos (mul_pos (hg p.2) (Real.rpow_pos_of_pos zero_lt_two _))
    (add_pos hsigma (mul_pos (hg q.2) (Real.rpow_pos_of_pos zero_lt_two _)))

/-- Dyadic change-of-variables relation $P_{ij}^k = 2^{\tilde{P}_{ij}^k}$. -/
def ChangeOfVarsValid (P tP : Fin 2 → L × L → ℝ) : Prop := ∀ k p, P k p = (2 : ℝ) ^ (tP k p)

@[simp, grind =]
theorem changeOfVarsValid_iff {P tP : Fin 2 → L × L → ℝ} :
    ChangeOfVarsValid P tP ↔ ∀ k p, P k p = (2 : ℝ) ^ (tP k p) := by rfl

/-- Any strictly positive power profile $P > 0$ admits the dyadic log-power representation
$\tilde{P}_{ij}^k = \log_2(P_{ij}^k)$. -/
theorem changeOfVarsValid_logb {P : Fin 2 → L × L → ℝ} (hP : ∀ k p, 0 < P k p) :
    ChangeOfVarsValid P (fun k p ↦ Real.logb 2 (P k p)) :=
  fun k p ↦ (Real.rpow_logb zero_lt_two (by norm_num) (hP k p)).symm

/-- Single-realization degraded secrecy rate expressed via `sinrBob` and `sinrEve` under
`ChangeOfVarsValid`. -/
theorem degradedStateSecrecy_eq_log_sinr_sub {P tP : Fin 2 → L × L → ℝ}
    (hcv : ChangeOfVarsValid P tP) (sigmaSq : ℝ) (h g : L → ℝ) (k : Fin 2) (p q : L × L) :
    degradedStateSecrecy (effectiveGain (h p.1) sigmaSq (h q.1) (P (oppPlayer k) q))
        (effectiveGain (g p.2) sigmaSq (g q.2) (P (oppPlayer k) q)) (P k p) =
      Real.log (1 + sinrBob sigmaSq h tP k p q) - Real.log (1 + sinrEve sigmaSq g tP k p q) := by
  simp only [degradedStateSecrecy_def, effectiveGain_def, sinrBob, sinrEve,
    hcv k p, hcv (oppPlayer k) q, div_mul_eq_mul_div]

variable [Fintype L]

/-- Decomposition of two-user social welfare into $\ln(1 + z^b) - \ln(1 + z^e)$ terms under
`ChangeOfVarsValid` and weak degradedness. -/
theorem twoUserSocialWelfare_eq_log_sinr {sigmaSq : ℝ} {alpha beta h g : L → ℝ}
    {P tP : Fin 2 → L × L → ℝ} (hcv : ChangeOfVarsValid P tP)
    (hE : ∀ k (p q : L × L), 0 ≤ effectiveGain (g p.2) sigmaSq (g q.2) (P (oppPlayer k) q))
    (hdeg : ∀ k (p q : L × L), effectiveGain (g p.2) sigmaSq (g q.2) (P (oppPlayer k) q) ≤
      effectiveGain (h p.1) sigmaSq (h q.1) (P (oppPlayer k) q)) :
    twoUserSocialWelfare sigmaSq (productJointProb alpha beta) (productBobGain h)
        (productEveGain g) P =
      ∑ k : Fin 2, ∑ m, ∑ n, ∑ j, ∑ i, beta m * alpha n * beta j * alpha i *
        (Real.log (1 + sinrBob sigmaSq h tP k (i, j) (n, m)) -
          Real.log (1 + sinrEve sigmaSq g tP k (i, j) (n, m))) := by
  rw [← productSocialWelfare_def, (productSocialWelfare_eq_degraded_sums hE hdeg fun k p ↦ by
    rw [hcv k p]; exact (Real.rpow_pos_of_pos zero_lt_two _).le).2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [productTwoUserAvgUtility_def]
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
      congrArg (_ * ·) (degradedStateSecrecy_eq_log_sinr_sub hcv sigmaSq h g k (i, j) (n, m))

/-- Single-user transformed average-power feasible set
$\{\tilde{P} \mid \sum_{i,j} \beta_j \alpha_i 2^{\tilde{P}_{ij}} \le \overline{P}\}$. -/
def expAvgPowerSet (alpha beta : L → ℝ) (pBar : ℝ) : Set (L × L → ℝ) :=
  {tP | ∑ i : L, ∑ j : L, beta j * alpha i * (2 : ℝ) ^ (tP (i, j)) ≤ pBar}

@[simp, grind =]
theorem mem_expAvgPowerSet_iff {alpha beta : L → ℝ} {pBar : ℝ} {tP : L × L → ℝ} :
    tP ∈ expAvgPowerSet alpha beta pBar ↔
      ∑ i : L, ∑ j : L, beta j * alpha i * (2 : ℝ) ^ (tP (i, j)) ≤ pBar := by rfl

/-- Convexity of `expAvgPowerSet` for nonnegative marginal probabilities. -/
theorem convex_expAvgPowerSet {alpha beta : L → ℝ}
    (ha : ∀ i, 0 ≤ alpha i) (hb : ∀ j, 0 ≤ beta j) (pBar : ℝ) :
    Convex ℝ (expAvgPowerSet alpha beta pBar) := by
  intro x hx y hy u v hu hv huv
  simp only [mem_expAvgPowerSet_iff] at hx hy ⊢
  have hterm : ∀ i j : L,
      beta j * alpha i * (2 : ℝ) ^ ((u • x + v • y) (i, j)) ≤
        u * (beta j * alpha i * (2 : ℝ) ^ (x (i, j))) +
          v * (beta j * alpha i * (2 : ℝ) ^ (y (i, j))) := fun i j ↦ by
    have hexp : (2 : ℝ) ^ ((u • x + v • y) (i, j)) ≤
        u * (2 : ℝ) ^ (x (i, j)) + v * (2 : ℝ) ^ (y (i, j)) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.rpow_def_of_pos zero_lt_two]
      have hlin : Real.log 2 * (u * x (i, j) + v * y (i, j)) =
          u * (Real.log 2 * x (i, j)) + v * (Real.log 2 * y (i, j)) := by ring
      rw [hlin]
      exact convexOn_exp.2 (mem_univ _) (mem_univ _) hu hv huv
    calc beta j * alpha i * (2 : ℝ) ^ ((u • x + v • y) (i, j))
      _ ≤ beta j * alpha i * (u * (2 : ℝ) ^ (x (i, j)) + v * (2 : ℝ) ^ (y (i, j))) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg (hb j) (ha i))
      _ = u * (beta j * alpha i * (2 : ℝ) ^ (x (i, j))) +
            v * (beta j * alpha i * (2 : ℝ) ^ (y (i, j))) := by ring
  calc ∑ i : L, ∑ j : L, beta j * alpha i * (2 : ℝ) ^ ((u • x + v • y) (i, j))
    _ ≤ ∑ i : L, ∑ j : L, (u * (beta j * alpha i * (2 : ℝ) ^ (x (i, j))) +
          v * (beta j * alpha i * (2 : ℝ) ^ (y (i, j)))) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = u * (∑ i : L, ∑ j : L, beta j * alpha i * (2 : ℝ) ^ (x (i, j))) +
          v * (∑ i : L, ∑ j : L, beta j * alpha i * (2 : ℝ) ^ (y (i, j))) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ u * pBar + v * pBar := add_le_add (mul_le_mul_of_nonneg_left hx hu)
        (mul_le_mul_of_nonneg_left hy hv)
    _ = pBar := by rw [← add_mul, huv, one_mul]

/-- Nonemptiness of `expAvgPowerSet` when total probability mass and `pBar` are positive. -/
theorem nonempty_expAvgPowerSet_of_pos {alpha beta : L → ℝ}
    (hmass : 0 < ∑ i : L, ∑ j : L, beta j * alpha i) {pBar : ℝ} (hp : 0 < pBar) :
    (expAvgPowerSet alpha beta pBar).Nonempty := by
  let S := ∑ i : L, ∑ j : L, beta j * alpha i
  refine ⟨fun _ ↦ Real.logb 2 (pBar / S), ?_⟩; rw [mem_expAvgPowerSet_iff]
  have hr := Real.rpow_logb zero_lt_two (by norm_num) (div_pos hp hmass)
  exact le_of_eq <| (Finset.sum_congr rfl fun i _ ↦ by rw [hr, ← Finset.sum_mul]).trans
    ((Finset.sum_mul _ _ _).symm.trans (mul_div_cancel₀ _ hmass.ne'))

/-- Joint two-user dyadic log-power feasible set
$\{\tilde{\mathbf{P}} \mid \forall k, \sum_{i,j} \beta_j \alpha_i 2^{\tilde{P}_{ij}^k} \le
\overline{P}^k\}$. -/
def dcTransformedBudgetSet (alpha beta : L → ℝ) (pBar : Fin 2 → ℝ) : Set (Fin 2 → L × L → ℝ) :=
  Set.pi Set.univ (fun k ↦ expAvgPowerSet alpha beta (pBar k))

@[simp, grind =]
theorem mem_dcTransformedBudgetSet_iff {alpha beta : L → ℝ} {pBar : Fin 2 → ℝ}
    {tP : Fin 2 → L × L → ℝ} :
    tP ∈ dcTransformedBudgetSet alpha beta pBar ↔
      ∀ k, tP k ∈ expAvgPowerSet alpha beta (pBar k) := by simp [dcTransformedBudgetSet]

/-- Convexity of `dcTransformedBudgetSet` for nonnegative marginal probabilities. -/
theorem convex_dcTransformedBudgetSet {alpha beta : L → ℝ}
    (ha : ∀ i, 0 ≤ alpha i) (hb : ∀ j, 0 ≤ beta j) (pBar : Fin 2 → ℝ) :
    Convex ℝ (dcTransformedBudgetSet alpha beta pBar) :=
  convex_pi fun k _ ↦ convex_expAvgPowerSet ha hb (pBar k)

/-- Nonemptiness of `dcTransformedBudgetSet` when total probability mass and budgets `pBar k` are
strictly positive. -/
theorem nonempty_dcTransformedBudgetSet {alpha beta : L → ℝ}
    (hmass : 0 < ∑ i : L, ∑ j : L, beta j * alpha i) {pBar : Fin 2 → ℝ} (hp : ∀ k, 0 < pBar k) :
    (dcTransformedBudgetSet alpha beta pBar).Nonempty := by
  choose f hf using fun k ↦ nonempty_expAvgPowerSet_of_pos hmass (hp k)
  exact ⟨f, mem_dcTransformedBudgetSet_iff.mpr hf⟩

/-- Equivalence between `dcTransformedBudgetSet` and `avgPowerProfileSet` under
`ChangeOfVarsValid`. -/
theorem mem_dcTransformedBudgetSet_iff_avgPowerProfileSet {alpha beta : L → ℝ} {pBar : Fin 2 → ℝ}
    {P tP : Fin 2 → L × L → ℝ} (hcv : ChangeOfVarsValid P tP) :
    tP ∈ dcTransformedBudgetSet alpha beta pBar ↔
      P ∈ avgPowerProfileSet (productJointProb alpha beta) pBar := by
  simp only [mem_dcTransformedBudgetSet_iff, mem_avgPowerProfileSet_iff,
    mem_expAvgPowerSet_iff, mem_avgPowerStrategySet_iff]; refine forall_congr' fun k ↦ ?_
  rw [show (∑ p : L × L, productJointProb alpha beta p * P k p) =
      ∑ i : L, ∑ j : L, beta j * alpha i * (2 : ℝ) ^ (tP k (i, j)) by
    rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      by rw [productJointProb_apply, hcv k (i, j)]]
  exact ⟨fun h ↦ ⟨fun p ↦ by rw [hcv k p]; exact (Real.rpow_pos_of_pos zero_lt_two _).le, h⟩,
    And.right⟩

/-- Literal $\tilde{P}_{ij} \ge 0$ dyadic budget constraint set. -/
def expAvgPowerNonnegSet (alpha beta : L → ℝ) (pBar : ℝ) : Set (L × L → ℝ) :=
  {tP | (∀ p, 0 ≤ tP p) ∧ ∑ i : L, ∑ j : L, beta j * alpha i * (2 : ℝ) ^ (tP (i, j)) ≤ pBar}

@[simp, grind =]
theorem mem_expAvgPowerNonnegSet_iff {alpha beta : L → ℝ} {pBar : ℝ} {tP : L × L → ℝ} :
    tP ∈ expAvgPowerNonnegSet alpha beta pBar ↔
      (∀ p, 0 ≤ tP p) ∧ ∑ i : L, ∑ j : L, beta j * alpha i * (2 : ℝ) ^ (tP (i, j)) ≤ pBar := by rfl

/-- Imposing $\tilde{P}_{ij} \ge 0$ alongside $\sum_{i,j} \beta_j \alpha_i 2^{\tilde{P}_{ij}} \le
\overline{P}$ yields the empty set whenever total probability mass is $1$ and $\overline{P} < 1$. -/
theorem empty_expAvgPowerNonnegSet_of_lt {alpha beta : L → ℝ}
    (ha : ∀ i, 0 ≤ alpha i) (hb : ∀ j, 0 ≤ beta j)
    (hsum : ∑ i : L, ∑ j : L, beta j * alpha i = 1) {pBar : ℝ} (hp : pBar < 1) :
    expAvgPowerNonnegSet alpha beta pBar = ∅ := by
  ext tP; simp only [mem_expAvgPowerNonnegSet_iff, mem_empty_iff_false, iff_false, not_and, not_le]
  exact fun htP ↦ hp.trans_le ((show (1 : ℝ) = ∑ i : L, ∑ j : L, beta j * alpha i * 1 by
    simpa only [mul_one] using hsum.symm).trans_le (Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (Real.one_le_rpow one_le_two (htP (i, j))) (mul_nonneg (hb j) (ha i))))

end DyadicChangeOfVariables

end Papers.arxiv_2306_09209

end
