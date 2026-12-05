module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishwam Khapre, Kang Lyu, Andrew Yu, "Sharp
   bound for embedded eigenvalues of Dirac operators with decaying potentials",
   arXiv:2312.15866, https://arxiv.org/abs/2312.15866. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2312_15866.Prufer
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.Topology.Algebra.Support
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Piecewise Building-Block Estimates for Smooth Dirac Potentials

Formalizes the oscillatory integral estimate, single-block Prüfer radial decay and non-resonant
control, and the smooth compactly supported building-block construction on $[x_0, x_1]$.

## Main declarations

- `Papers.«arxiv-2312.15866».lemma_3_1_explicit` and
  `Papers.«arxiv-2312.15866».lemma_3_1`: Explicit and asymptotic oscillatory integral bounds
  for $(1 + t - b)^{-1}\cos(2\theta_j(t) - \varphi(t))$ when $\lambda \neq \lambda_j$.
- `Papers.«arxiv-2312.15866».lemma_3_2` and
  `Papers.«arxiv-2312.15866».lemma_3_2_uniform`: Logarithmic radial decay for $\lambda$ and
  uniform multiplicative control $R_j(x) \le 1.5 R_j(x_0)$ for $\lambda_j \neq \lambda$ on
  $[a, \infty)$.
- `Papers.«arxiv-2312.15866».proposition_3_3` and
  `Papers.«arxiv-2312.15866».proposition_3_3_of_isClassicalDiracSol`: Smooth compactly
  supported building-block potential $(\widetilde{V}, \varphi)$ giving prescribed decay at
  $\lambda$ and uniform growth bounds across any finite set $S \not\ni \lambda$, proved under
  standard Lean axioms.

## Source correspondence

- Lemma 3.1 (`\label{tj,ss}`), Lemma 3.2 (`\label{4.2,lr,rxa,rej}`), and Proposition 3.3
  (`\label{ll,thm141,thm142,thm143,thm144}`) in Section 3 of `arXiv:2312.15866`.
-/

public section

namespace Papers.arxiv_2312_15866

open MeasureTheory Set Filter
open scoped Topology

/-! ### Oscillatory Integral Estimate -/

/-- Explicit oscillatory integral estimate on $[x_0, x]$: if $\theta_j$ satisfies the model
Prüfer angle equation for $\lambda_j \neq \lambda$ on $[x_0, x]$ with $b < a \le x_0 \le x$,
then the integral of $(1 + t - b)^{-1} \cos(2\theta_j(t) - \varphi(t))$ is bounded by
$((3 + 2|C|) / (2|\lambda - \lambda_j|)) / (x_0 - b)$. -/
theorem lemma_3_1_explicit {b a C lam lam_j φ₀ x₀ x : ℝ} {θ_j : ℝ → ℝ}
    (hba : b < a) (hax₀ : a ≤ x₀) (hx₀x : x₀ ≤ x) (hne : lam ≠ lam_j)
    (hθ : ∀ t ∈ Icc x₀ x, HasDerivAt θ_j
      (-lam_j + blockPotential C b t * Real.sin (2 * θ_j t - blockPhase lam a φ₀ t)) t) :
    |∫ t in x₀..x, (1 / (1 + t - b)) * Real.cos (2 * θ_j t - blockPhase lam a φ₀ t)| ≤
      ((3 + 2 * |C|) / (2 * |lam - lam_j|)) / (x₀ - b) := by
  have hbx₀ : b < x₀ := hba.trans_le hax₀
  have hxb_pos : 0 < x₀ - b := sub_pos.mpr hbx₀
  have h1xb_pos : 0 < 1 + x₀ - b := by linarith
  have hD_ne : 2 * (lam - lam_j) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hne)
  have hD_pos : 0 < 2 * |lam - lam_j| := mul_pos two_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  have hdenom_pos : ∀ t ∈ Icc x₀ x, 0 < 1 + t - b := fun t ht ↦ by linarith [ht.1]
  have hdenom_ne : ∀ t ∈ Icc x₀ x, 1 + t - b ≠ 0 := fun t ht ↦ (hdenom_pos t ht).ne'
  set ψ : ℝ → ℝ := fun t ↦ 2 * θ_j t - blockPhase lam a φ₀ t
  set ψ' : ℝ → ℝ := fun t ↦
    2 * (lam - lam_j) + (2 * C / (1 + t - b)) * Real.sin (ψ t)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt (blockPhase lam a φ₀) (-2 * lam) t := by
    intro t
    have h : HasDerivAt (fun s : ℝ ↦ -2 * lam * (s - a) + 2 * φ₀) (-2 * lam * 1) t :=
      (((hasDerivAt_id t).sub_const a).const_mul (-2 * lam)).add_const (2 * φ₀)
    rwa [mul_one] at h
  have hψ_deriv : ∀ t ∈ Icc x₀ x, HasDerivAt ψ (ψ' t) t := by
    intro t ht
    have hd := ((hθ t ht).const_mul 2).sub (hφ_deriv t)
    convert hd using 1
    dsimp [ψ, ψ']
    rw [blockPotential_def]
    ring
  have hθ_cont : ContinuousOn θ_j (Icc x₀ x) :=
    fun t ht ↦ (hθ t ht).continuousAt.continuousWithinAt
  have hφ_cont : Continuous fun t : ℝ ↦ blockPhase lam a φ₀ t := by
    simp only [blockPhase_def]; fun_prop
  have hψ_cont : ContinuousOn ψ (Icc x₀ x) :=
    (continuousOn_const.mul hθ_cont).sub hφ_cont.continuousOn
  have hdenom_cont : ContinuousOn (fun t : ℝ ↦ 1 + t - b) (Icc x₀ x) := by fun_prop
  have hψ'_cont : ContinuousOn ψ' (Icc x₀ x) :=
    continuousOn_const.add
      (((continuousOn_const.div hdenom_cont hdenom_ne)).mul
        (Real.continuous_sin.comp_continuousOn hψ_cont))
  set u : ℝ → ℝ := fun t ↦ (1 + t - b)⁻¹
  set u' : ℝ → ℝ := fun t ↦ -((1 + t - b) ^ 2)⁻¹
  set v : ℝ → ℝ := fun t ↦ Real.sin (ψ t)
  set v' : ℝ → ℝ := fun t ↦ Real.cos (ψ t) * ψ' t
  have hu_deriv : ∀ t ∈ uIcc x₀ x, HasDerivAt u (u' t) t := by
    intro t ht
    rw [uIcc_of_le hx₀x] at ht
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s - b) 1 t :=
      ((hasDerivAt_id t).const_add (1 : ℝ)).sub_const b
    have hd := hlin.inv (hdenom_ne t ht)
    convert hd using 1
    dsimp [u']
    ring
  have hv_deriv : ∀ t ∈ uIcc x₀ x, HasDerivAt v (v' t) t := by
    intro t ht
    rw [uIcc_of_le hx₀x] at ht
    exact (Real.hasDerivAt_sin (ψ t)).comp t (hψ_deriv t ht)
  have hu'_cont : ContinuousOn u' (Icc x₀ x) :=
    ((hdenom_cont.pow 2).inv₀ (fun t ht ↦ pow_ne_zero 2 (hdenom_ne t ht))).neg
  have hv'_cont : ContinuousOn v' (Icc x₀ x) :=
    (Real.continuous_cos.comp_continuousOn hψ_cont).mul hψ'_cont
  have hu'_ii : IntervalIntegrable u' volume x₀ x :=
    (uIcc_of_le hx₀x ▸ hu'_cont).intervalIntegrable
  have hv'_ii : IntervalIntegrable v' volume x₀ x :=
    (uIcc_of_le hx₀x ▸ hv'_cont).intervalIntegrable
  have hibp : ∫ t in x₀..x, u t * v' t = u x * v x - u x₀ * v x₀ - ∫ t in x₀..x, u' t * v t :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu'_ii hv'_ii
  set w : ℝ → ℝ := fun t ↦ (2 * C / (1 + t - b) ^ 2) * Real.sin (ψ t) * Real.cos (ψ t)
  have hw_cont : ContinuousOn w (Icc x₀ x) :=
    (((continuousOn_const.div (hdenom_cont.pow 2)
        (fun t ht ↦ pow_ne_zero 2 (hdenom_ne t ht))).mul
      (Real.continuous_sin.comp_continuousOn hψ_cont)).mul
      (Real.continuous_cos.comp_continuousOn hψ_cont))
  have hw_ii : IntervalIntegrable w volume x₀ x :=
    (uIcc_of_le hx₀x ▸ hw_cont).intervalIntegrable
  have hu_cont : ContinuousOn u (Icc x₀ x) := hdenom_cont.inv₀ hdenom_ne
  have huv'_ii : IntervalIntegrable (fun t ↦ u t * v' t) volume x₀ x :=
    (uIcc_of_le hx₀x ▸ (hu_cont.mul hv'_cont)).intervalIntegrable
  have hcongr : ∫ t in x₀..x, (1 / (1 + t - b)) * Real.cos (ψ t) =
      (2 * (lam - lam_j))⁻¹ * ∫ t in x₀..x, (u t * v' t - w t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hx₀x] at ht
    have hne_t : 1 + t - b ≠ 0 := hdenom_ne t ht
    dsimp [u, v', ψ', w]
    field_simp [hne_t, hD_ne]
    ring
  rw [hcongr, intervalIntegral.integral_sub huv'_ii hw_ii, hibp]
  have hinv2_cont : ContinuousOn (fun t ↦ ((1 + t - b) ^ 2)⁻¹) (Icc x₀ x) :=
    (hdenom_cont.pow 2).inv₀ (fun t ht ↦ pow_ne_zero 2 (hdenom_ne t ht))
  have hinv2_ii : IntervalIntegrable (fun t ↦ ((1 + t - b) ^ 2)⁻¹) volume x₀ x :=
    (uIcc_of_le hx₀x ▸ hinv2_cont).intervalIntegrable
  have hint_inv2 : ∫ t in x₀..x, ((1 + t - b) ^ 2)⁻¹ =
      (1 + x₀ - b)⁻¹ - (1 + x - b)⁻¹ := by
    have hd : ∀ t ∈ uIcc x₀ x, HasDerivAt (fun s ↦ -u s) ((1 + t - b) ^ 2)⁻¹ t := by
      intro t ht
      have h := (hu_deriv t ht).neg
      convert h using 1
      dsimp [u']
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hinv2_ii]
    dsimp [u]
    ring
  have hint_inv2_le : ∫ t in x₀..x, ((1 + t - b) ^ 2)⁻¹ ≤ (1 + x₀ - b)⁻¹ := by
    rw [hint_inv2]
    have hx_pos : 0 < 1 + x - b := hdenom_pos x ⟨hx₀x, le_rfl⟩
    linarith [inv_pos.mpr hx_pos]
  have hx_mem : x ∈ Icc x₀ x := ⟨hx₀x, le_rfl⟩
  have hux : |u x * v x| ≤ (1 + x₀ - b)⁻¹ := by
    have hx_le : 1 + x₀ - b ≤ 1 + x - b := by linarith
    rw [abs_mul]
    calc
      |u x| * |v x| = (1 + x - b)⁻¹ * |Real.sin (ψ x)| := by
        dsimp [u, v]
        rw [abs_of_pos (inv_pos.mpr (hdenom_pos x hx_mem))]
      _ ≤ (1 + x - b)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
          (inv_nonneg.mpr (hdenom_pos x hx_mem).le)
      _ ≤ (1 + x₀ - b)⁻¹ := by
        rw [mul_one]
        exact inv_anti₀ h1xb_pos hx_le
  have hux₀ : |u x₀ * v x₀| ≤ (1 + x₀ - b)⁻¹ := by
    rw [abs_mul]
    calc
      |u x₀| * |v x₀| = (1 + x₀ - b)⁻¹ * |Real.sin (ψ x₀)| := by
        dsimp [u, v]
        rw [abs_of_pos (inv_pos.mpr h1xb_pos)]
      _ ≤ (1 + x₀ - b)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
      _ = (1 + x₀ - b)⁻¹ := mul_one _
  have hu'v_abs : |∫ t in x₀..x, u' t * v t| ≤ (1 + x₀ - b)⁻¹ := by
    have hu'v_cont : ContinuousOn (fun t ↦ u' t * v t) (Icc x₀ x) :=
      hu'_cont.mul (Real.continuous_sin.comp_continuousOn hψ_cont)
    have hu'v_abs_ii : IntervalIntegrable (fun t ↦ |u' t * v t|) volume x₀ x :=
      (uIcc_of_le hx₀x ▸ hu'v_cont.abs).intervalIntegrable
    have hpt : ∀ t ∈ Icc x₀ x, |u' t * v t| ≤ ((1 + t - b) ^ 2)⁻¹ := by
      intro t ht
      have ht_pos : 0 < (1 + t - b) ^ 2 := sq_pos_of_pos (hdenom_pos t ht)
      rw [abs_mul]
      calc
        |u' t| * |v t| = ((1 + t - b) ^ 2)⁻¹ * |Real.sin (ψ t)| := by
          dsimp [u', v]
          rw [abs_neg, abs_of_pos (inv_pos.mpr ht_pos)]
        _ ≤ ((1 + t - b) ^ 2)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
        _ = ((1 + t - b) ^ 2)⁻¹ := mul_one _
    calc
      |∫ t in x₀..x, u' t * v t| ≤ ∫ t in x₀..x, |u' t * v t| :=
        intervalIntegral.abs_integral_le_integral_abs hx₀x
      _ ≤ ∫ t in x₀..x, ((1 + t - b) ^ 2)⁻¹ :=
        intervalIntegral.integral_mono_on hx₀x hu'v_abs_ii hinv2_ii hpt
      _ ≤ (1 + x₀ - b)⁻¹ := hint_inv2_le
  have hw_abs : |∫ t in x₀..x, w t| ≤ 2 * |C| * (1 + x₀ - b)⁻¹ := by
    have hw_abs_ii : IntervalIntegrable (fun t ↦ |w t|) volume x₀ x :=
      (uIcc_of_le hx₀x ▸ hw_cont.abs).intervalIntegrable
    have hpt : ∀ t ∈ Icc x₀ x, |w t| ≤ 2 * |C| * ((1 + t - b) ^ 2)⁻¹ := by
      intro t ht
      have ht_pos : 0 < (1 + t - b) ^ 2 := sq_pos_of_pos (hdenom_pos t ht)
      dsimp [w]
      rw [abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos ht_pos]
      have h1 : 2 * |C| / (1 + t - b) ^ 2 * |Real.sin (ψ t)| ≤ 2 * |C| / (1 + t - b) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
      have h2 : 2 * |C| / (1 + t - b) ^ 2 * |Real.sin (ψ t)| * |Real.cos (ψ t)| ≤
          (2 * |C| / (1 + t - b) ^ 2 * 1) * 1 :=
        mul_le_mul h1 (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
      linarith [show (2 * |C| / (1 + t - b) ^ 2 * 1) * 1 =
        2 * |C| * ((1 + t - b) ^ 2)⁻¹ by ring]
    calc
      |∫ t in x₀..x, w t| ≤ ∫ t in x₀..x, |w t| :=
        intervalIntegral.abs_integral_le_integral_abs hx₀x
      _ ≤ ∫ t in x₀..x, 2 * |C| * ((1 + t - b) ^ 2)⁻¹ :=
        intervalIntegral.integral_mono_on hx₀x hw_abs_ii (hinv2_ii.const_mul (2 * |C|)) hpt
      _ = 2 * |C| * ∫ t in x₀..x, ((1 + t - b) ^ 2)⁻¹ :=
        intervalIntegral.integral_const_mul _ _
      _ ≤ 2 * |C| * (1 + x₀ - b)⁻¹ := by gcongr
  have hinner : |(u x * v x - u x₀ * v x₀ - ∫ t in x₀..x, u' t * v t) - ∫ t in x₀..x, w t| ≤
      (3 + 2 * |C|) * (1 + x₀ - b)⁻¹ := by
    calc
      |(u x * v x - u x₀ * v x₀ - ∫ t in x₀..x, u' t * v t) - ∫ t in x₀..x, w t|
          ≤ |u x * v x - u x₀ * v x₀ - ∫ t in x₀..x, u' t * v t| + |∫ t in x₀..x, w t| :=
        abs_sub _ _
      _ ≤ (|u x * v x - u x₀ * v x₀| + |∫ t in x₀..x, u' t * v t|) + |∫ t in x₀..x, w t| := by
        gcongr; exact abs_sub _ _
      _ ≤ ((|u x * v x| + |u x₀ * v x₀|) + |∫ t in x₀..x, u' t * v t|) + |∫ t in x₀..x, w t| := by
        gcongr; exact abs_sub _ _
      _ ≤ (((1 + x₀ - b)⁻¹ + (1 + x₀ - b)⁻¹) + (1 + x₀ - b)⁻¹) +
            2 * |C| * (1 + x₀ - b)⁻¹ := by gcongr
      _ = (3 + 2 * |C|) * (1 + x₀ - b)⁻¹ := by ring
  rw [abs_mul, abs_inv, abs_mul, abs_of_pos two_pos]
  calc
    (2 * |lam - lam_j|)⁻¹ *
        |(u x * v x - u x₀ * v x₀ - ∫ t in x₀..x, u' t * v t) - ∫ t in x₀..x, w t|
        ≤ (2 * |lam - lam_j|)⁻¹ * ((3 + 2 * |C|) * (1 + x₀ - b)⁻¹) := by gcongr
    _ = ((3 + 2 * |C|) / (2 * |lam - lam_j|)) / (1 + x₀ - b) := by ring
    _ ≤ ((3 + 2 * |C|) / (2 * |lam - lam_j|)) / (x₀ - b) := by
      gcongr
      linarith

/-- Oscillatory integral estimate on $[a, \infty)$: if $a > b$ (in particular $b > 0$),
$\lambda \neq \lambda_j$, and $\theta_j$ satisfies the model Prüfer angle ODE on $[a, \infty)$,
then there exists $M > 0$ such that
$|\int_{x_0}^x (1 + t - b)^{-1}\cos(2\theta_j(t) - \varphi(t))\,dt| \le M / (x_0 - b)$
for all $x > x_0 > a$. -/
theorem lemma_3_1 {b a C lam lam_j φ₀ : ℝ} {θ_j : ℝ → ℝ}
    (ha : b < a) (hne : lam ≠ lam_j)
    (hθ : ∀ t ∈ Ici a, HasDerivAt θ_j
      (-lam_j + blockPotential C b t * Real.sin (2 * θ_j t - blockPhase lam a φ₀ t)) t) :
    ∃ M : ℝ, 0 < M ∧ ∀ x₀ x : ℝ, a < x₀ → x₀ < x →
      |∫ t in x₀..x, (1 / (1 + t - b)) * Real.cos (2 * θ_j t - blockPhase lam a φ₀ t)| ≤
        M / (x₀ - b) := by
  refine ⟨(3 + 2 * |C|) / (2 * |lam - lam_j|), ?_, fun x₀ x hax₀ hx₀x ↦ ?_⟩
  · have hD_pos : 0 < 2 * |lam - lam_j| := mul_pos two_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
    positivity
  · exact lemma_3_1_explicit ha hax₀.le hx₀x.le hne
      (fun t ht ↦ hθ t (hax₀.le.trans ht.1))

/-! ### Single-Block Prüfer Estimates -/

private lemma block_angle_eq_zero {b a C_pot lam φ₀ : ℝ} {θ : ℝ → ℝ}
    (hba : b < a) (hθ_a : θ a = φ₀)
    (hθ_deriv : ∀ x ∈ Ici a,
      HasDerivAt θ (-lam + blockPotential C_pot b x *
        Real.sin (2 * θ x - blockPhase lam a φ₀ x)) x) :
    ∀ x ∈ Ici a, 2 * θ x - blockPhase lam a φ₀ x = 0 := by
  set θ₀ : ℝ → ℝ := fun t ↦ -lam * (t - a) + φ₀
  have hθ₀_phase : ∀ t : ℝ, 2 * θ₀ t - blockPhase lam a φ₀ t = 0 := by
    intro t
    dsimp [θ₀]
    rw [blockPhase_def]
    ring
  have hθ₀_deriv : ∀ t : ℝ, HasDerivAt θ₀ (-lam) t := by
    intro t
    have h : HasDerivAt θ₀ (-lam * 1) t :=
      (((hasDerivAt_id t).sub_const a).const_mul (-lam)).add_const φ₀
    rwa [mul_one] at h
  intro x hx
  set f : ℝ → ℝ := fun t ↦ θ t - θ₀ t
  set f' : ℝ → ℝ := fun t ↦
    blockPotential C_pot b t * Real.sin (2 * θ t - blockPhase lam a φ₀ t)
  have hf_cont : ContinuousOn f (Icc a x) := by
    refine ContinuousOn.sub ?_ ?_
    · exact fun t ht ↦ (hθ_deriv t ht.1).continuousAt.continuousWithinAt
    · have hθ₀_cont : Continuous θ₀ := by dsimp [θ₀]; fun_prop
      exact hθ₀_cont.continuousOn
  have hf_deriv : ∀ t ∈ Ico a x, HasDerivWithinAt f (f' t) (Ici t) t := by
    intro t ht
    have hd : HasDerivAt f (f' t) t := by
      have hsub := (hθ_deriv t ht.1).sub (hθ₀_deriv t)
      convert hsub using 1
      dsimp [f']
      ring
    exact hd.hasDerivWithinAt
  have hfa : f a = 0 := by
    dsimp [f, θ₀]
    simp [hθ_a]
  have h1ab : 0 < 1 + a - b := by linarith
  have hbound : ∀ t ∈ Ico a x, ‖f' t‖ ≤ (2 * |C_pot| / (1 + a - b)) * ‖f t‖ := by
    intro t ht
    have h1tb : 1 + a - b ≤ 1 + t - b := by linarith [ht.1]
    have hsin_lip := Real.lipschitzWith_sin.dist_le_mul
      (2 * θ t - blockPhase lam a φ₀ t) (2 * θ₀ t - blockPhase lam a φ₀ t)
    rw [NNReal.coe_one, one_mul, hθ₀_phase t, Real.sin_zero, Real.dist_eq, sub_zero,
      Real.dist_eq, sub_zero] at hsin_lip
    have hdiff : 2 * θ t - blockPhase lam a φ₀ t = 2 * f t := by
      have h0 := hθ₀_phase t
      dsimp [f]
      linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp [f']
    rw [abs_mul, blockPotential_def, abs_div, abs_of_pos (h1ab.trans_le h1tb)]
    calc
      |C_pot| / (1 + t - b) * |Real.sin (2 * θ t - blockPhase lam a φ₀ t)|
          ≤ |C_pot| / (1 + a - b) * |2 * θ t - blockPhase lam a φ₀ t| := by
        gcongr
      _ = |C_pot| / (1 + a - b) * (2 * |f t|) := by
        rw [hdiff, abs_mul, abs_two]
      _ = (2 * |C_pot| / (1 + a - b)) * |f t| := by ring
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    hf_cont hf_deriv hfa hbound x ⟨hx, le_rfl⟩
  have hfx : θ x = θ₀ x := sub_eq_zero.mp hzero
  rw [hfx, hθ₀_phase x]

private lemma log_sub_eq_integral_of_hasDerivAt {R g : ℝ → ℝ} {x₀ x : ℝ} (hx : x₀ ≤ x)
    (hg : ContinuousOn g (Icc x₀ x))
    (hR_pos : ∀ t ∈ Icc x₀ x, 0 < R t)
    (hR_deriv : ∀ t ∈ Icc x₀ x, HasDerivAt R (g t * R t) t) :
    Real.log (R x) - Real.log (R x₀) = ∫ t in x₀..x, g t := by
  have hlog_deriv : ∀ t ∈ uIcc x₀ x, HasDerivAt (fun s ↦ Real.log (R s)) (g t) t := by
    intro t ht
    rw [uIcc_of_le hx] at ht
    have hd : HasDerivAt (fun s ↦ Real.log (R s)) ((R t)⁻¹ * (g t * R t)) t :=
      (Real.hasDerivAt_log (hR_pos t ht).ne').comp t (hR_deriv t ht)
    rwa [mul_left_comm, inv_mul_cancel₀ (hR_pos t ht).ne', mul_one] at hd
  have hg_ii : IntervalIntegrable g volume x₀ x :=
    (uIcc_of_le hx ▸ hg).intervalIntegrable
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hlog_deriv hg_ii).symm

private lemma lemma_3_2_core {b a C_pot lam lam_j φ₀ : ℝ} {R θ R_j θ_j : ℝ → ℝ}
    (hba : b < a) (hC_pot : 100 ≤ C_pot) (hne : lam ≠ lam_j)
    (hR_pos : ∀ x ∈ Ici a, 0 < R x) (hθ_a : θ a = φ₀)
    (hR_deriv : ∀ x ∈ Ici a,
      HasDerivAt R (-blockPotential C_pot b x * Real.cos (2 * θ x - blockPhase lam a φ₀ x) *
        R x) x)
    (hθ_deriv : ∀ x ∈ Ici a,
      HasDerivAt θ (-lam + blockPotential C_pot b x * Real.sin (2 * θ x - blockPhase lam a φ₀ x))
        x)
    (hRj_pos : ∀ x ∈ Ici a, 0 < R_j x)
    (hRj_deriv : ∀ x ∈ Ici a,
      HasDerivAt R_j (-blockPotential C_pot b x *
        Real.cos (2 * θ_j x - blockPhase lam a φ₀ x) * R_j x) x)
    (hθj_deriv : ∀ x ∈ Ici a,
      HasDerivAt θ_j (-lam_j + blockPotential C_pot b x *
        Real.sin (2 * θ_j x - blockPhase lam a φ₀ x)) x) :
    (∀ x > a,
      Real.log (R x) - Real.log (R a) ≤
        -100 * Real.log ((x - b) / (a - b)) + 100 * Real.log ((1 + a - b) / (a - b)) ∧
      Real.log (R x) ≤ Real.log (R a)) ∧
    (∀ x₀ x : ℝ, a ≤ x₀ →
      (C_pot * (3 + 2 * C_pot)) / (2 * |lam - lam_j| * Real.log (3 / 2)) ≤ x₀ - b →
      x₀ < x → R_j x ≤ (1.5 : ℝ) * R_j x₀) := by
  have hangle := block_angle_eq_zero hba hθ_a hθ_deriv
  constructor
  · intro x hx
    have hax : a ≤ x := hx.le
    have h1ab : 0 < 1 + a - b := by linarith
    have hab_pos : 0 < a - b := sub_pos.mpr hba
    have hxb_pos : 0 < x - b := by linarith
    have h1xb : 0 < 1 + x - b := by linarith
    have hg_cont : ContinuousOn (fun t ↦ -blockPotential C_pot b t) (Icc a x) := by
      have hden_cont : ContinuousOn (fun t : ℝ ↦ 1 + t - b) (Icc a x) := by fun_prop
      have hden_ne : ∀ t ∈ Icc a x, 1 + t - b ≠ 0 := fun t ht ↦ by linarith [ht.1]
      exact (continuousOn_const.div hden_cont hden_ne).neg
    have hR_d' : ∀ t ∈ Icc a x, HasDerivAt R (-blockPotential C_pot b t * R t) t := by
      intro t ht
      have h := hR_deriv t ht.1
      rwa [hangle t ht.1, Real.cos_zero, mul_one] at h
    have hlog_eq := log_sub_eq_integral_of_hasDerivAt hax hg_cont
      (fun t ht ↦ hR_pos t ht.1) hR_d'
    have hlog_int : ∫ t in a..x, (-blockPotential C_pot b t) =
        -C_pot * Real.log ((1 + x - b) / (1 + a - b)) := by
      have hden_ne : ∀ t ∈ uIcc a x, 1 + t - b ≠ 0 := by
        intro t ht; rw [uIcc_of_le hax] at ht; linarith [ht.1]
      have hd : ∀ t ∈ uIcc a x, HasDerivAt (fun s ↦ Real.log (1 + s - b)) (1 + t - b)⁻¹ t := by
        intro t ht
        have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s - b) 1 t :=
          ((hasDerivAt_id t).const_add (1 : ℝ)).sub_const b
        have hc := hlin.log (hden_ne t ht)
        rwa [one_div] at hc
      have hii : IntervalIntegrable (fun t ↦ (1 + t - b)⁻¹) volume a x := by
        have hden_cont : ContinuousOn (fun t : ℝ ↦ 1 + t - b) (Icc a x) := by fun_prop
        have hc : ContinuousOn (fun t ↦ (1 + t - b)⁻¹) (Icc a x) :=
          hden_cont.inv₀ (fun t ht ↦ by linarith [ht.1])
        exact (uIcc_of_le hax ▸ hc).intervalIntegrable
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hii
      have hrewrite : ∫ t in a..x, (-blockPotential C_pot b t) =
          -C_pot * ∫ t in a..x, (1 + t - b)⁻¹ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [blockPotential_def]
        ring
      rw [hrewrite, hftc, ← Real.log_div h1xb.ne' h1ab.ne']
    rw [hlog_eq, hlog_int]
    have hratio_gt : 1 < (1 + x - b) / (1 + a - b) := (one_lt_div h1ab).mpr (by linarith)
    have hlog_pos : 0 < Real.log ((1 + x - b) / (1 + a - b)) := Real.log_pos hratio_gt
    have hle_neg : -C_pot * Real.log ((1 + x - b) / (1 + a - b)) ≤
        -100 * Real.log ((1 + x - b) / (1 + a - b)) := by nlinarith
    constructor
    · have hlog_cmp : Real.log ((x - b) / (a - b)) - Real.log ((1 + a - b) / (a - b)) ≤
          Real.log ((1 + x - b) / (1 + a - b)) := by
        rw [Real.log_div hxb_pos.ne' hab_pos.ne', Real.log_div h1ab.ne' hab_pos.ne',
          Real.log_div h1xb.ne' h1ab.ne']
        have hlt : Real.log (x - b) ≤ Real.log (1 + x - b) :=
          (Real.log_le_log_iff hxb_pos h1xb).mpr (by linarith)
        linarith
      linarith
    · have hC_pos : 0 < C_pot := by linarith
      nlinarith
  · intro x₀ x hax₀ hK₀ hx₀x
    have hbx₀ : 0 < x₀ - b := by linarith
    have hθj_cont : ContinuousOn θ_j (Icc x₀ x) :=
      fun t ht ↦ (hθj_deriv t (hax₀.trans ht.1)).continuousAt.continuousWithinAt
    have hg_cont : ContinuousOn (fun t ↦
        -blockPotential C_pot b t * Real.cos (2 * θ_j t - blockPhase lam a φ₀ t)) (Icc x₀ x) := by
      have hden_cont : ContinuousOn (fun t : ℝ ↦ 1 + t - b) (Icc x₀ x) := by fun_prop
      have hden_ne : ∀ t ∈ Icc x₀ x, 1 + t - b ≠ 0 := fun t ht ↦ by linarith [ht.1]
      have hpot_cont : ContinuousOn (fun t ↦ -blockPotential C_pot b t) (Icc x₀ x) :=
        (continuousOn_const.div hden_cont hden_ne).neg
      have hφ_cont : Continuous (fun t : ℝ ↦ blockPhase lam a φ₀ t) := by
        simp only [blockPhase_def]; fun_prop
      exact hpot_cont.mul (Real.continuous_cos.comp_continuousOn
        ((continuousOn_const.mul hθj_cont).sub hφ_cont.continuousOn))
    have hlog_eq := log_sub_eq_integral_of_hasDerivAt hx₀x.le hg_cont
      (fun t ht ↦ hRj_pos t (hax₀.trans ht.1))
      (fun t ht ↦ hRj_deriv t (hax₀.trans ht.1))
    have hint_rewrite : ∫ t in x₀..x, -blockPotential C_pot b t *
          Real.cos (2 * θ_j t - blockPhase lam a φ₀ t) =
        -C_pot * ∫ t in x₀..x,
          (1 / (1 + t - b)) * Real.cos (2 * θ_j t - blockPhase lam a φ₀ t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [blockPotential_def]
      ring
    have h31 := lemma_3_1_explicit hba hax₀ hx₀x.le hne
      (fun t ht ↦ hθj_deriv t (hax₀.trans ht.1))
    have hC_pos : 0 < C_pot := by linarith
    have habs_C : |C_pot| = C_pot := abs_of_pos hC_pos
    have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
    have hD_pos : 0 < 2 * |lam - lam_j| := mul_pos two_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
    have hlog_diff : Real.log (R_j x) - Real.log (R_j x₀) ≤ Real.log (3 / 2 : ℝ) := by
      rw [hlog_eq, hint_rewrite]
      calc
        -C_pot * ∫ t in x₀..x, (1 / (1 + t - b)) * Real.cos (2 * θ_j t - blockPhase lam a φ₀ t)
            ≤ C_pot * |∫ t in x₀..x, (1 / (1 + t - b)) *
              Real.cos (2 * θ_j t - blockPhase lam a φ₀ t)| := by
          nlinarith [neg_abs_le (∫ t in x₀..x, (1 / (1 + t - b)) *
            Real.cos (2 * θ_j t - blockPhase lam a φ₀ t))]
        _ ≤ C_pot * (((3 + 2 * |C_pot|) / (2 * |lam - lam_j|)) / (x₀ - b)) := by gcongr
        _ = ((C_pot * (3 + 2 * C_pot)) / (2 * |lam - lam_j|)) / (x₀ - b) := by
          rw [habs_C]; ring
        _ ≤ Real.log (3 / 2 : ℝ) := by
          rw [div_le_iff₀ hbx₀]
          have h2 := mul_le_mul_of_nonneg_left hK₀ hlog32_pos.le
          have hcancel : Real.log (3 / 2 : ℝ) *
              (C_pot * (3 + 2 * C_pot) / (2 * |lam - lam_j| * Real.log (3 / 2 : ℝ))) =
              C_pot * (3 + 2 * C_pot) / (2 * |lam - lam_j|) := by
            field_simp [hlog32_pos.ne', hD_pos.ne']
          linarith
    have hRjx_pos : 0 < R_j x := hRj_pos x (hax₀.trans hx₀x.le)
    have hRjx₀_pos : 0 < R_j x₀ := hRj_pos x₀ hax₀
    have hlog_rhs : Real.log (R_j x) ≤ Real.log ((1.5 : ℝ) * R_j x₀) := by
      have h15 : (1.5 : ℝ) = (3 / 2 : ℝ) := by norm_num
      rw [h15, Real.log_mul (by norm_num) hRjx₀_pos.ne']
      linarith
    exact (Real.log_le_log_iff hRjx_pos (mul_pos (by norm_num) hRjx₀_pos)).mp hlog_rhs

/-- Uniform single-block Prüfer estimates on $[a, \infty)$ when $b + 1 \le a$ (in particular
$b > 0$): for $C_{\mathrm{pot}} \ge 100$ and $\lambda \neq \lambda_j$, the $\lambda$-radius
satisfies $\ln R(x) - \ln R(a) \le -100\ln\frac{x-b}{a-b} + 100\ln 2$ and
$\ln R(x) \le \ln R(a)$, while $R_j(x) \le 1.5 R_j(x_0)$ uniformly for sufficiently large
$x_0 - b$. -/
theorem lemma_3_2_uniform {b a C_pot lam lam_j φ₀ : ℝ} {R θ R_j θ_j : ℝ → ℝ}
    (hba : b + 1 ≤ a) (hC_pot : 100 ≤ C_pot) (hne : lam ≠ lam_j)
    (hR_pos : ∀ x ∈ Ici a, 0 < R x) (hθ_a : θ a = φ₀)
    (hR_deriv : ∀ x ∈ Ici a,
      HasDerivAt R (-blockPotential C_pot b x * Real.cos (2 * θ x - blockPhase lam a φ₀ x) *
        R x) x)
    (hθ_deriv : ∀ x ∈ Ici a,
      HasDerivAt θ (-lam + blockPotential C_pot b x * Real.sin (2 * θ x - blockPhase lam a φ₀ x))
        x)
    (hRj_pos : ∀ x ∈ Ici a, 0 < R_j x)
    (hRj_deriv : ∀ x ∈ Ici a,
      HasDerivAt R_j (-blockPotential C_pot b x *
        Real.cos (2 * θ_j x - blockPhase lam a φ₀ x) * R_j x) x)
    (hθj_deriv : ∀ x ∈ Ici a,
      HasDerivAt θ_j (-lam_j + blockPotential C_pot b x *
        Real.sin (2 * θ_j x - blockPhase lam a φ₀ x)) x) :
    (∀ x > a,
      Real.log (R x) - Real.log (R a) ≤
        -100 * Real.log ((x - b) / (a - b)) + 100 * Real.log 2 ∧
      Real.log (R x) ≤ Real.log (R a)) ∧
    (∀ x₀ x : ℝ, a ≤ x₀ →
      (C_pot * (3 + 2 * C_pot)) / (2 * |lam - lam_j| * Real.log (3 / 2)) ≤ x₀ - b →
      x₀ < x → R_j x ≤ (1.5 : ℝ) * R_j x₀) := by
  have hcore := lemma_3_2_core (by linarith : b < a) hC_pot hne hR_pos hθ_a hR_deriv hθ_deriv
    hRj_pos hRj_deriv hθj_deriv
  refine ⟨fun x hx ↦ ?_, hcore.2⟩
  rcases hcore.1 x hx with ⟨h1, h2⟩
  refine ⟨?_, h2⟩
  have hab_ge1 : 1 ≤ a - b := by linarith
  have hab_pos : 0 < a - b := by linarith
  have h1ab_pos : 0 < 1 + a - b := by linarith
  have hratio_le2 : (1 + a - b) / (a - b) ≤ 2 := (div_le_iff₀ hab_pos).mpr (by linarith)
  have hlog_le : Real.log ((1 + a - b) / (a - b)) ≤ Real.log 2 :=
    (Real.log_le_log_iff (div_pos h1ab_pos hab_pos) two_pos).mpr hratio_le2
  linarith

/-- Single-block Prüfer estimates on $[a, \infty)$: for $C_{\mathrm{pot}} \ge 100$,
$a > b$ (in particular $b > 0$), and $\lambda \neq \lambda_j$, there exist constants $C$ and
$K_0 > 0$ such that $\ln R(x) - \ln R(a) \le -100\ln\frac{x-b}{a-b} + C$ and
$\ln R(x) \le \ln R(a)$ for all $x > a$, and $R_j(x) \le 1.5 R_j(x_0)$ for all
$x > x_0 \ge a$ with $x_0 - b \ge K_0$. -/
theorem lemma_3_2 {b a C_pot lam lam_j φ₀ : ℝ} {R θ R_j θ_j : ℝ → ℝ}
    (hba : b < a) (hC_pot : 100 ≤ C_pot) (hne : lam ≠ lam_j)
    (hR_pos : ∀ x ∈ Ici a, 0 < R x) (hθ_a : θ a = φ₀)
    (hR_deriv : ∀ x ∈ Ici a,
      HasDerivAt R (-blockPotential C_pot b x * Real.cos (2 * θ x - blockPhase lam a φ₀ x) *
        R x) x)
    (hθ_deriv : ∀ x ∈ Ici a,
      HasDerivAt θ (-lam + blockPotential C_pot b x * Real.sin (2 * θ x - blockPhase lam a φ₀ x))
        x)
    (hRj_pos : ∀ x ∈ Ici a, 0 < R_j x)
    (hRj_deriv : ∀ x ∈ Ici a,
      HasDerivAt R_j (-blockPotential C_pot b x *
        Real.cos (2 * θ_j x - blockPhase lam a φ₀ x) * R_j x) x)
    (hθj_deriv : ∀ x ∈ Ici a,
      HasDerivAt θ_j (-lam_j + blockPotential C_pot b x *
        Real.sin (2 * θ_j x - blockPhase lam a φ₀ x)) x) :
    ∃ C K₀ : ℝ, 0 < K₀ ∧
      (∀ x > a,
        Real.log (R x) - Real.log (R a) ≤ -100 * Real.log ((x - b) / (a - b)) + C ∧
        Real.log (R x) ≤ Real.log (R a)) ∧
      (∀ x₀ x : ℝ, a ≤ x₀ → K₀ ≤ x₀ - b → x₀ < x → R_j x ≤ (1.5 : ℝ) * R_j x₀) := by
  have hcore := lemma_3_2_core hba hC_pot hne hR_pos hθ_a hR_deriv hθ_deriv
    hRj_pos hRj_deriv hθj_deriv
  refine ⟨100 * Real.log ((1 + a - b) / (a - b)),
    (C_pot * (3 + 2 * C_pot)) / (2 * |lam - lam_j| * Real.log (3 / 2)), ?_, hcore.1, hcore.2⟩
  have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hD_pos : 0 < 2 * |lam - lam_j| := mul_pos two_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  positivity

/-! ### Smooth Compactly Supported Building Block -/

private lemma diracSol_eqOn_Icc {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q)
    {lam x₀ x₁ : ℝ} (hx : x₀ ≤ x₁) {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (h1 : ∀ t ∈ Icc x₀ x₁,
      HasDerivAt u₁ ((lam - p t) * v₁ t - q t * u₁ t) t ∧
      HasDerivAt v₁ (-(lam + p t) * u₁ t + q t * v₁ t) t)
    (h2 : ∀ t ∈ Icc x₀ x₁,
      HasDerivAt u₂ ((lam - p t) * v₂ t - q t * u₂ t) t ∧
      HasDerivAt v₂ (-(lam + p t) * u₂ t + q t * v₂ t) t)
    (hu0 : u₁ x₀ = u₂ x₀) (hv0 : v₁ x₀ = v₂ x₀) :
    ∀ t ∈ Icc x₀ x₁, u₁ t = u₂ t ∧ v₁ t = v₂ t := by
  set f : ℝ → ℝ × ℝ := fun t ↦ (u₁ t - u₂ t, v₁ t - v₂ t)
  set f' : ℝ → ℝ × ℝ := fun t ↦
    ((lam - p t) * (v₁ t - v₂ t) - q t * (u₁ t - u₂ t),
     -(lam + p t) * (u₁ t - u₂ t) + q t * (v₁ t - v₂ t))
  have hf_cont : ContinuousOn f (Icc x₀ x₁) := by
    refine ContinuousOn.prodMk ?_ ?_
    · exact ContinuousOn.sub
        (fun t ht ↦ (h1 t ht).1.continuousAt.continuousWithinAt)
        (fun t ht ↦ (h2 t ht).1.continuousAt.continuousWithinAt)
    · exact ContinuousOn.sub
        (fun t ht ↦ (h1 t ht).2.continuousAt.continuousWithinAt)
        (fun t ht ↦ (h2 t ht).2.continuousAt.continuousWithinAt)
  have hf_deriv : ∀ t ∈ Ico x₀ x₁, HasDerivWithinAt f (f' t) (Ici t) t := by
    intro t ht
    have ht' : t ∈ Icc x₀ x₁ := Ico_subset_Icc_self ht
    have hdu : HasDerivAt (fun s ↦ u₁ s - u₂ s) (f' t).1 t := by
      have hd := (h1 t ht').1.sub (h2 t ht').1
      convert hd using 1
      dsimp [f']
      ring
    have hdv : HasDerivAt (fun s ↦ v₁ s - v₂ s) (f' t).2 t := by
      have hd := (h1 t ht').2.sub (h2 t ht').2
      convert hd using 1
      dsimp [f']
      ring
    have hprod : HasDerivAt f (f' t) t := hdu.prodMk hdv
    exact hprod.hasDerivWithinAt
  have hf0 : f x₀ = 0 := Prod.ext (sub_eq_zero.mpr hu0) (sub_eq_zero.mpr hv0)
  have hM_cont : Continuous (fun t ↦ 2 * |lam| + 2 * |p t| + 2 * |q t|) :=
    (continuous_const.add (hp.abs.const_mul 2)).add (hq.abs.const_mul 2)
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hx) hM_cont.continuousOn
  set M := 2 * |lam| + 2 * |p t_max| + 2 * |q t_max|
  have hbound : ∀ t ∈ Ico x₀ x₁, ‖f' t‖ ≤ M * ‖f t‖ := by
    intro t ht
    have ht' : t ∈ Icc x₀ x₁ := Ico_subset_Icc_self ht
    have hy1 : |u₁ t - u₂ t| ≤ ‖f t‖ := Real.norm_eq_abs _ ▸ norm_fst_le (f t)
    have hy2 : |v₁ t - v₂ t| ≤ ‖f t‖ := Real.norm_eq_abs _ ▸ norm_snd_le (f t)
    have hMt : 2 * |lam| + 2 * |p t| + 2 * |q t| ≤ M := ht_max ht'
    simp only [Prod.norm_def, max_le_iff, f', Real.norm_eq_abs]
    constructor
    · calc
        |(lam - p t) * (v₁ t - v₂ t) - q t * (u₁ t - u₂ t)|
            ≤ |(lam - p t) * (v₁ t - v₂ t)| + |q t * (u₁ t - u₂ t)| := abs_sub _ _
        _ = |lam - p t| * |v₁ t - v₂ t| + |q t| * |u₁ t - u₂ t| := by rw [abs_mul, abs_mul]
        _ ≤ (|lam| + |p t|) * ‖f t‖ + |q t| * ‖f t‖ := by
          gcongr
          exact abs_sub _ _
        _ ≤ (2 * |lam| + 2 * |p t| + 2 * |q t|) * ‖f t‖ := by
          nlinarith [norm_nonneg (f t), abs_nonneg lam, abs_nonneg (p t), abs_nonneg (q t)]
        _ ≤ M * ‖f t‖ := by gcongr
    · calc
        |-(lam + p t) * (u₁ t - u₂ t) + q t * (v₁ t - v₂ t)|
            ≤ |-(lam + p t) * (u₁ t - u₂ t)| + |q t * (v₁ t - v₂ t)| := abs_add_le _ _
        _ = |lam + p t| * |u₁ t - u₂ t| + |q t| * |v₁ t - v₂ t| := by
          rw [abs_mul, abs_neg, abs_mul]
        _ ≤ (|lam| + |p t|) * ‖f t‖ + |q t| * ‖f t‖ := by
          gcongr
          exact abs_add_le _ _
        _ ≤ (2 * |lam| + 2 * |p t| + 2 * |q t|) * ‖f t‖ := by
          nlinarith [norm_nonneg (f t), abs_nonneg lam, abs_nonneg (p t), abs_nonneg (q t)]
        _ ≤ M * ‖f t‖ := by gcongr
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hf_cont hf_deriv hf0 hbound
  intro t ht
  have hft := Prod.mk.inj (hzero t ht)
  exact ⟨sub_eq_zero.mp hft.1, sub_eq_zero.mp hft.2⟩

/-- Smooth compactly supported building-block construction: for any $\lambda \in \mathbb{R}$ and
finite set $S \not\ni \lambda$, there exist uniform $K, C > 0$ such that on any interval
$[x_0, x_1]$ with $x_0 - b > K$ and any $\varphi_0 \in [0, \pi)$, there exist $C^\infty$
functions $\widetilde{V}$ supported in $(x_0, x_1)$ and $\varphi$ giving the $O((x-b)^{-1})$
potential bound, polynomial decay $((x_1 - b)/(x_0 - b))^{-100}$ and interior bound $2 R(x_0)$
at $\lambda$ under the boundary condition at $x_0$, and uniform growth bound $2 R_j(x_0)$ for
all $\lambda_j \in S$. -/
theorem proposition_3_3 (lam : ℝ) (S : Finset ℝ) (hS : lam ∉ S) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧
      ∀ φ₀ ∈ Ico 0 Real.pi, ∀ b x₀ x₁ : ℝ, b < x₀ → x₀ < x₁ → K < x₀ - b →
        ∃ V_tilde φ : ℝ → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) V_tilde ∧
          ContDiff ℝ (⊤ : ℕ∞) φ ∧
          tsupport V_tilde ⊆ Ioo x₀ x₁ ∧
          (∀ x ∈ Icc x₀ x₁, |V_tilde x| ≤ C / (x - b)) ∧
          (∀ x : ℝ, b < x → |V_tilde x| ≤ C / (x - b)) ∧
          let p : ℝ → ℝ := fun x ↦ V_tilde x * Real.sin (φ x)
          let q : ℝ → ℝ := fun x ↦ V_tilde x * Real.cos (φ x)
          (∀ u v : ℝ → ℝ,
            (∀ x ∈ Icc x₀ x₁,
              HasDerivAt u ((lam - p x) * v x - q x * u x) x ∧
              HasDerivAt v (-(lam + p x) * u x + q x * v x) x) →
            (u x₀ * Real.sin φ₀ - v x₀ * Real.cos φ₀ = 0) →
            Real.sqrt (u x₁ ^ 2 + v x₁ ^ 2) ≤
              C * ((x₁ - b) / (x₀ - b)) ^ (-100 : ℝ) * Real.sqrt (u x₀ ^ 2 + v x₀ ^ 2) ∧
            ∀ x ∈ Ioo x₀ x₁,
              Real.sqrt (u x ^ 2 + v x ^ 2) ≤ 2 * Real.sqrt (u x₀ ^ 2 + v x₀ ^ 2)) ∧
          (∀ lam_j ∈ S, ∀ u_j v_j : ℝ → ℝ,
            (∀ x ∈ Icc x₀ x₁,
              HasDerivAt u_j ((lam_j - p x) * v_j x - q x * u_j x) x ∧
              HasDerivAt v_j (-(lam_j + p x) * u_j x + q x * v_j x) x) →
            ∀ x ∈ Ioc x₀ x₁,
              Real.sqrt (u_j x ^ 2 + v_j x ^ 2) ≤ 2 * Real.sqrt (u_j x₀ ^ 2 + v_j x₀ ^ 2)) := by
  set C_pot : ℝ := 200
  set C : ℝ := (3 : ℝ) ^ (200 : ℕ)
  set K : ℝ := max 1 ((4 * C_pot +
    ∑ μ ∈ S, C_pot * (3 + 2 * C_pot) / (2 * |lam - μ|)) / Real.log 2 + 1)
  have hC_pot_pos : 0 < C_pot := by dsimp [C_pot]; norm_num
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hK_ge1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge1
  refine ⟨K, C, hK_pos, hC_pos, fun φ₀ _ b x₀ x₁ hbx₀ hx₀₁ hK ↦ ?_⟩
  have hx₀b_gt1 : 1 < x₀ - b := lt_of_le_of_lt hK_ge1 hK
  have hx₀b_pos : 0 < x₀ - b := zero_lt_one.trans hx₀b_gt1
  set δ : ℝ := min ((x₁ - x₀) / 4) 1
  have hδ_pos : 0 < δ := lt_min (div_pos (sub_pos.mpr hx₀₁) (by norm_num)) zero_lt_one
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hδ_le_quarter : δ ≤ (x₁ - x₀) / 4 := min_le_left _ _
  obtain ⟨χ, hχ_cd, hχ_nn, hχ_le, hχ_0, hχ_1, _⟩ :=
    TauCeti.exists_contDiff_plateau (a := x₀ + δ / 2) (b := x₁ - δ / 2) (div_pos hδ_pos two_pos)
  set denom : ℝ → ℝ := fun x ↦ 1 + (1 - Real.smoothTransition (x₀ - x)) * (x - b)
  set V_tilde : ℝ → ℝ := fun x ↦ χ x * (C_pot / denom x)
  set φ : ℝ → ℝ := blockPhase lam x₀ φ₀
  have hdenom_cd : ContDiff ℝ (⊤ : ℕ∞) denom :=
    contDiff_const.add
      ((contDiff_const.sub
        (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).mul
        (contDiff_id.sub contDiff_const))
  have hdenom_ge1 : ∀ x : ℝ, 1 ≤ denom x := by
    intro x
    dsimp [denom]
    rcases le_or_gt 1 (x₀ - x) with hx | hx
    · rw [Real.smoothTransition.one_of_one_le hx, sub_self, zero_mul, add_zero]
    · have h1 : 0 ≤ 1 - Real.smoothTransition (x₀ - x) :=
        sub_nonneg.mpr (Real.smoothTransition.le_one _)
      have h2 : 0 ≤ x - b := by linarith
      linarith [mul_nonneg h1 h2]
  have hdenom_ne : ∀ x : ℝ, denom x ≠ 0 := fun x ↦ (zero_lt_one.trans_le (hdenom_ge1 x)).ne'
  have hdenom_eq : ∀ x : ℝ, x₀ ≤ x → denom x = 1 + x - b := by
    intro x hx
    dsimp [denom]
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx), sub_zero, one_mul]
    ring
  have hV_cd : ContDiff ℝ (⊤ : ℕ∞) V_tilde :=
    hχ_cd.mul (contDiff_const.div hdenom_cd hdenom_ne)
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ :=
    (contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const
  have hV_tsupp : tsupport V_tilde ⊆ Ioo x₀ x₁ := by
    have h1 : tsupport V_tilde ⊆ tsupport χ := tsupport_mul_subset_left
    have hsupp : Function.support χ ⊆ Icc (x₀ + δ / 2) (x₁ - δ / 2) := by
      intro r hr
      by_contra hnot
      exact hr (hχ_0 r fun hr' ↦ hnot (Ioo_subset_Icc_self hr'))
    have h2 : tsupport χ ⊆ Icc (x₀ + δ / 2) (x₁ - δ / 2) := closure_minimal hsupp isClosed_Icc
    have h3 : Icc (x₀ + δ / 2) (x₁ - δ / 2) ⊆ Ioo x₀ x₁ := by
      intro r hr
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    exact h1.trans (h2.trans h3)
  have hV_nn : ∀ x : ℝ, 0 ≤ V_tilde x := fun x ↦
    mul_nonneg (hχ_nn x) (div_nonneg hC_pot_pos.le (zero_lt_one.trans_le (hdenom_ge1 x)).le)
  have hV_bound_all : ∀ x : ℝ, b < x → |V_tilde x| ≤ C / (x - b) := by
    intro x hx
    have hxb : 0 < x - b := sub_pos.mpr hx
    rw [abs_of_nonneg (hV_nn x)]
    rcases lt_or_ge x x₀ with hlt | hge
    · have hnot : x ∉ Ioo (x₀ + δ / 2) (x₁ - δ / 2) := fun hmem ↦ by linarith [hmem.1]
      rw [show V_tilde x = 0 by dsimp [V_tilde]; rw [hχ_0 x hnot, zero_mul]]
      exact div_nonneg hC_pos.le hxb.le
    · have hC_pot_le_C : C_pot ≤ C := by dsimp [C_pot, C]; norm_num
      have hden_eq := hdenom_eq x hge
      have h1xb_gt : x - b ≤ 1 + x - b := by linarith
      dsimp [V_tilde]
      rw [hden_eq]
      calc
        χ x * (C_pot / (1 + x - b)) ≤ 1 * (C_pot / (1 + x - b)) :=
          mul_le_mul_of_nonneg_right (hχ_le x) (div_nonneg hC_pot_pos.le (by linarith))
        _ = C_pot / (1 + x - b) := one_mul _
        _ ≤ C_pot / (x - b) := by gcongr
        _ ≤ C / (x - b) := by gcongr
  have hV_bound_Icc : ∀ x ∈ Icc x₀ x₁, |V_tilde x| ≤ C / (x - b) :=
    fun x hx ↦ hV_bound_all x (hbx₀.trans_le hx.1)
  have hV_le_pot : ∀ x : ℝ, x₀ ≤ x → V_tilde x ≤ C_pot / (1 + x - b) := by
    intro x hx
    dsimp [V_tilde]
    rw [hdenom_eq x hx]
    calc
      χ x * (C_pot / (1 + x - b)) ≤ 1 * (C_pot / (1 + x - b)) :=
        mul_le_mul_of_nonneg_right (hχ_le x) (div_nonneg hC_pot_pos.le (by linarith))
      _ = C_pot / (1 + x - b) := one_mul _
  have hV_eq_mid : 4 < x₁ - x₀ → ∀ t ∈ Icc (x₀ + 1) (x₁ - 1),
      V_tilde t = blockPotential C_pot b t := by
    intro hlen t ht
    have hδ1 : δ = 1 := min_eq_right (by linarith)
    have ht' : t ∈ Icc ((x₀ + δ / 2) + δ / 2) ((x₁ - δ / 2) - δ / 2) := by
      rw [hδ1]; constructor <;> linarith [ht.1, ht.2]
    dsimp [V_tilde]
    rw [hχ_1 t ht', one_mul, hdenom_eq t (by linarith [ht.1]), blockPotential_def]
  refine ⟨V_tilde, φ, hV_cd, hφ_cd, hV_tsupp, hV_bound_Icc, hV_bound_all, ?_, ?_⟩
  · dsimp only
    set p : ℝ → ℝ := fun x ↦ V_tilde x * Real.sin (φ x)
    set q : ℝ → ℝ := fun x ↦ V_tilde x * Real.cos (φ x)
    have hp_cont : Continuous p :=
      hV_cd.continuous.mul (Real.continuous_sin.comp hφ_cd.continuous)
    have hq_cont : Continuous q :=
      hV_cd.continuous.mul (Real.continuous_cos.comp hφ_cd.continuous)
    intro u v hsol hbc
    by_cases hzero : u x₀ = 0 ∧ v x₀ = 0
    · have heq := diracSol_eqOn_Icc hp_cont hq_cont hx₀₁.le (u₂ := fun _ ↦ 0) (v₂ := fun _ ↦ 0)
        hsol (fun t _ ↦ ⟨by simpa using hasDerivAt_const t (0 : ℝ),
          by simpa using hasDerivAt_const t (0 : ℝ)⟩) hzero.1 hzero.2
      have h1 := heq x₁ ⟨hx₀₁.le, le_rfl⟩
      have hx₁b_nn : 0 ≤ (x₁ - b) / (x₀ - b) := div_nonneg (by linarith) hx₀b_pos.le
      have h0_rhs : 0 ≤ C * ((x₁ - b) / (x₀ - b)) ^ (-100 : ℝ) *
          Real.sqrt (u x₀ ^ 2 + v x₀ ^ 2) := by positivity
      refine ⟨by simpa [h1.1, h1.2] using h0_rhs, fun x hx ↦ ?_⟩
      have hx' := heq x (Ioo_subset_Icc_self hx)
      simp [hx'.1, hx'.2]
    · have hne : u x₀ ≠ 0 ∨ v x₀ ≠ 0 := not_and_or.mp hzero
      set r₀ : ℝ := u x₀ * Real.cos φ₀ + v x₀ * Real.sin φ₀
      have hrel : u x₀ * Real.sin φ₀ = v x₀ * Real.cos φ₀ := sub_eq_zero.mp hbc
      have hu₀_eq : u x₀ = r₀ * Real.cos φ₀ := by
        dsimp [r₀]
        calc
          u x₀ = u x₀ * (Real.cos φ₀ ^ 2 + Real.sin φ₀ ^ 2) := by
            rw [Real.cos_sq_add_sin_sq, mul_one]
          _ = (u x₀ * Real.cos φ₀) * Real.cos φ₀ + (u x₀ * Real.sin φ₀) * Real.sin φ₀ := by ring
          _ = (u x₀ * Real.cos φ₀ + v x₀ * Real.sin φ₀) * Real.cos φ₀ := by rw [hrel]; ring
      have hv₀_eq : v x₀ = r₀ * Real.sin φ₀ := by
        dsimp [r₀]
        calc
          v x₀ = v x₀ * (Real.cos φ₀ ^ 2 + Real.sin φ₀ ^ 2) := by
            rw [Real.cos_sq_add_sin_sq, mul_one]
          _ = (v x₀ * Real.cos φ₀) * Real.cos φ₀ + (v x₀ * Real.sin φ₀) * Real.sin φ₀ := by ring
          _ = (u x₀ * Real.cos φ₀ + v x₀ * Real.sin φ₀) * Real.sin φ₀ := by rw [← hrel]; ring
      have hr₀_ne : r₀ ≠ 0 := by
        intro hr0
        rw [hr0, zero_mul] at hu₀_eq hv₀_eq
        exact hne.elim (fun h ↦ h hu₀_eq) (fun h ↦ h hv₀_eq)
      set r_pos : ℝ := |r₀|
      have hr_pos : 0 < r_pos := abs_pos.mpr hr₀_ne
      set θ₀ : ℝ := if 0 < r₀ then φ₀ else φ₀ + Real.pi
      have hu₀_polar : u x₀ = r_pos * Real.cos θ₀ := by
        rcases lt_or_gt_of_ne hr₀_ne with hr_neg | hr_pos'
        · simp only [r_pos, θ₀, not_lt.mpr hr_neg.le, ↓reduceIte, abs_of_neg hr_neg,
            Real.cos_add_pi]
          linarith
        · simp only [r_pos, θ₀, hr_pos', ↓reduceIte, abs_of_pos hr_pos']
          exact hu₀_eq
      have hv₀_polar : v x₀ = r_pos * Real.sin θ₀ := by
        rcases lt_or_gt_of_ne hr₀_ne with hr_neg | hr_pos'
        · simp only [r_pos, θ₀, not_lt.mpr hr_neg.le, ↓reduceIte, abs_of_neg hr_neg,
            Real.sin_add_pi]
          linarith
        · simp only [r_pos, θ₀, hr_pos', ↓reduceIte, abs_of_pos hr_pos']
          exact hv₀_eq
      set θ : ℝ → ℝ := fun x ↦ -lam * (x - x₀) + θ₀
      set R : ℝ → ℝ := fun x ↦ r_pos * Real.exp (-∫ t in x₀..x, V_tilde t)
      have hphase : ∀ x : ℝ, Real.sin (2 * θ x - φ x) = 0 ∧ Real.cos (2 * θ x - φ x) = 1 := by
        intro x
        have hdiff : 2 * θ x - φ x = 2 * θ₀ - 2 * φ₀ := by
          dsimp [θ, φ]
          rw [blockPhase_def]
          ring
        rw [hdiff]
        by_cases hr : 0 < r₀
        · simp [θ₀, hr]
        · simp [θ₀, hr, Real.sin_two_pi, Real.cos_two_pi, show 2 * (φ₀ + Real.pi) - 2 * φ₀ =
            2 * Real.pi by ring]
      have hθ_deriv : ∀ x : ℝ, HasDerivAt θ (-lam) x := by
        intro x
        have h : HasDerivAt θ (-lam * 1) x :=
          (((hasDerivAt_id x).sub_const x₀).const_mul (-lam)).add_const θ₀
        rwa [mul_one] at h
      have hR_deriv : ∀ x : ℝ, HasDerivAt R (-V_tilde x * R x) x := by
        intro x
        have hii : IntervalIntegrable V_tilde volume x₀ x :=
          hV_cd.continuous.intervalIntegrable _ _
        have hI := intervalIntegral.integral_hasDerivAt_right hii
          (hV_cd.continuous.stronglyMeasurableAtFilter volume (𝓝 x)) hV_cd.continuous.continuousAt
        have hE := hI.neg.exp.const_mul r_pos
        dsimp [R]
        convert hE using 1
        simp only [Pi.neg_apply]
        ring
      have hsol_R : ∀ x : ℝ,
          HasDerivAt (fun t ↦ R t * Real.cos (θ t))
            ((lam - p x) * (R x * Real.sin (θ x)) - q x * (R x * Real.cos (θ x))) x ∧
          HasDerivAt (fun t ↦ R t * Real.sin (θ t))
            (-(lam + p x) * (R x * Real.cos (θ x)) + q x * (R x * Real.sin (θ x))) x := by
        intro x
        rcases prufer_polar_potential_eq (V_tilde x) (φ x) (θ x) with ⟨hcr, hct⟩
        rcases hphase x with ⟨hsin0, hcos1⟩
        refine prufer_hasDerivAt_dirac (hR_deriv x) (hθ_deriv x) ?_ ?_
        · dsimp [p, q]
          rw [hcr, hcos1, mul_one]
        · dsimp [p, q]
          rw [add_sub_assoc, hct, hsin0, mul_zero, add_zero]
      have hR0 : R x₀ = r_pos := by simp [R]
      have heq_uv : ∀ t ∈ Icc x₀ x₁,
          u t = R t * Real.cos (θ t) ∧ v t = R t * Real.sin (θ t) :=
        diracSol_eqOn_Icc hp_cont hq_cont hx₀₁.le hsol (fun t _ ↦ hsol_R t)
          (by simpa [hR0, θ] using hu₀_polar) (by simpa [hR0, θ] using hv₀_polar)
      have hsqrt_eq : ∀ t ∈ Icc x₀ x₁, Real.sqrt (u t ^ 2 + v t ^ 2) = R t := by
        intro t ht
        rcases heq_uv t ht with ⟨hu_t, hv_t⟩
        have hR_pos : 0 < R t := mul_pos hr_pos (Real.exp_pos _)
        have hsq : u t ^ 2 + v t ^ 2 = R t ^ 2 := by
          rw [hu_t, hv_t]
          calc
            (R t * Real.cos (θ t)) ^ 2 + (R t * Real.sin (θ t)) ^ 2
                = R t ^ 2 * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) := by ring
            _ = R t ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
        rw [hsq, Real.sqrt_sq hR_pos.le]
      have hsqrt_x₀ : Real.sqrt (u x₀ ^ 2 + v x₀ ^ 2) = r_pos := by
        rw [hsqrt_eq x₀ ⟨le_rfl, hx₀₁.le⟩, hR0]
      have hR_le : ∀ x ∈ Icc x₀ x₁, R x ≤ r_pos := by
        intro x hx
        have hint_nn : 0 ≤ ∫ t in x₀..x, V_tilde t :=
          intervalIntegral.integral_nonneg hx.1 fun t _ ↦ hV_nn t
        have hexp_le1 : Real.exp (-∫ t in x₀..x, V_tilde t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr hint_nn)
        dsimp [R]
        nlinarith
      constructor
      · rw [hsqrt_eq x₁ ⟨hx₀₁.le, le_rfl⟩, hsqrt_x₀]
        set ratio : ℝ := (x₁ - b) / (x₀ - b)
        have hx₁b_pos : 0 < x₁ - b := by linarith
        have hratio_gt1 : 1 < ratio := (one_lt_div hx₀b_pos).mpr (by linarith)
        have hratio_pos : 0 < ratio := zero_lt_one.trans hratio_gt1
        by_cases hshort : x₁ - x₀ ≤ 4
        · have hratio_le5 : ratio ≤ 5 := by
            rw [div_le_iff₀ hx₀b_pos]
            linarith
          have h1_le_pow : 1 ≤ (5 : ℝ) ^ (100 : ℕ) * ratio ^ (-100 : ℝ) := by
            rw [Real.rpow_def_of_pos hratio_pos, show (5 : ℝ) ^ (100 : ℕ) =
              Real.exp (Real.log ((5 : ℝ) ^ (100 : ℕ))) from (Real.exp_log (by positivity)).symm,
              ← Real.exp_add, Real.log_pow]
            rw [Real.one_le_exp_iff]
            have hlog_le : Real.log ratio ≤ Real.log 5 :=
              (Real.log_le_log_iff hratio_pos (by norm_num)).mpr hratio_le5
            push_cast
            linarith
          have h5_le_C : (5 : ℝ) ^ (100 : ℕ) ≤ C := by dsimp [C]; norm_num
          have h1_le_Cpow : 1 ≤ C * ratio ^ (-100 : ℝ) :=
            h1_le_pow.trans
              (mul_le_mul_of_nonneg_right h5_le_C (Real.rpow_nonneg hratio_pos.le _))
          calc
            R x₁ ≤ r_pos := hR_le x₁ ⟨hx₀₁.le, le_rfl⟩
            _ = 1 * r_pos := (one_mul _).symm
            _ ≤ (C * ratio ^ (-100 : ℝ)) * r_pos := by gcongr
        · push Not at hshort
          have hmid_le : x₀ + 1 ≤ x₁ - 1 := by linarith
          have hV_ii : ∀ a₁ b₁ : ℝ, IntervalIntegrable V_tilde volume a₁ b₁ :=
            fun a₁ b₁ ↦ hV_cd.continuous.intervalIntegrable a₁ b₁
          have hsplit : ∫ t in x₀..x₁, V_tilde t =
              (∫ t in x₀..(x₀ + 1), V_tilde t) + (∫ t in (x₀ + 1)..(x₁ - 1), V_tilde t) +
                (∫ t in (x₁ - 1)..x₁, V_tilde t) := by
            have h12 := (intervalIntegral.integral_add_adjacent_intervals
              (hV_ii x₀ (x₀ + 1)) (hV_ii (x₀ + 1) (x₁ - 1))).symm
            have h123 := (intervalIntegral.integral_add_adjacent_intervals
              (hV_ii x₀ (x₁ - 1)) (hV_ii (x₁ - 1) x₁)).symm
            rw [h123, h12]
          have h1_nn : 0 ≤ ∫ t in x₀..(x₀ + 1), V_tilde t :=
            intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ hV_nn t
          have h3_nn : 0 ≤ ∫ t in (x₁ - 1)..x₁, V_tilde t :=
            intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ hV_nn t
          have hmid_eq : ∫ t in (x₀ + 1)..(x₁ - 1), V_tilde t =
              C_pot * Real.log ((x₁ - b) / (x₀ + 2 - b)) := by
            have hcongr : ∫ t in (x₀ + 1)..(x₁ - 1), V_tilde t =
                C_pot * ∫ t in (x₀ + 1)..(x₁ - 1), (1 + t - b)⁻¹ := by
              rw [← intervalIntegral.integral_const_mul]
              refine intervalIntegral.integral_congr fun t ht ↦ ?_
              rw [uIcc_of_le hmid_le] at ht
              rw [hV_eq_mid hshort t ht, blockPotential_def]
              ring
            have hden_ne : ∀ t ∈ uIcc (x₀ + 1) (x₁ - 1), 1 + t - b ≠ 0 := by
              intro t ht; rw [uIcc_of_le hmid_le] at ht; linarith [ht.1]
            have hd : ∀ t ∈ uIcc (x₀ + 1) (x₁ - 1),
                HasDerivAt (fun s ↦ Real.log (1 + s - b)) (1 + t - b)⁻¹ t := by
              intro t ht
              have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s - b) 1 t :=
                ((hasDerivAt_id t).const_add (1 : ℝ)).sub_const b
              have hc := hlin.log (hden_ne t ht)
              rwa [one_div] at hc
            have hii : IntervalIntegrable (fun t ↦ (1 + t - b)⁻¹) volume (x₀ + 1) (x₁ - 1) := by
              have hden_cont : ContinuousOn (fun t : ℝ ↦ 1 + t - b) (Icc (x₀ + 1) (x₁ - 1)) := by
                fun_prop
              have hc : ContinuousOn (fun t ↦ (1 + t - b)⁻¹) (Icc (x₀ + 1) (x₁ - 1)) :=
                hden_cont.inv₀ (fun t ht ↦ by linarith [ht.1])
              exact (uIcc_of_le hmid_le ▸ hc).intervalIntegrable
            have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hii
            have h1_pos : 0 < 1 + (x₁ - 1) - b := by linarith
            have h2_pos : 0 < 1 + (x₀ + 1) - b := by linarith
            rw [hcongr, hftc, ← Real.log_div h1_pos.ne' h2_pos.ne']
            ring_nf
          have hlower_int : C_pot * Real.log ((x₁ - b) / (x₀ + 2 - b)) ≤
              ∫ t in x₀..x₁, V_tilde t := by
            rw [hsplit, hmid_eq]
            linarith
          have hx₀2_pos : 0 < x₀ + 2 - b := by linarith
          have hx₀2_lt : x₀ + 2 - b < 3 * (x₀ - b) := by linarith
          have harg_ge : ratio / 3 ≤ (x₁ - b) / (x₀ + 2 - b) := by
            have h1 : ratio / 3 = (x₁ - b) / (3 * (x₀ - b)) := by
              dsimp [ratio]
              rw [div_div, mul_comm _ 3]
            rw [h1]
            exact div_le_div_of_nonneg_left hx₁b_pos.le hx₀2_pos hx₀2_lt.le
          have hlog_ge : Real.log ratio - Real.log 3 ≤
              Real.log ((x₁ - b) / (x₀ + 2 - b)) := by
            rw [← Real.log_div hratio_pos.ne' (by norm_num : (3 : ℝ) ≠ 0)]
            exact (Real.log_le_log_iff (div_pos hratio_pos (by norm_num))
              (div_pos hx₁b_pos hx₀2_pos)).mpr harg_ge
          have hlog_ratio_pos : 0 < Real.log ratio := Real.log_pos hratio_gt1
          have hexp_bound : Real.exp (-∫ t in x₀..x₁, V_tilde t) ≤ C * ratio ^ (-100 : ℝ) := by
            rw [Real.rpow_def_of_pos hratio_pos,
              show C = Real.exp (Real.log ((3 : ℝ) ^ (200 : ℕ))) from
                (Real.exp_log (by positivity)).symm,
              ← Real.exp_add, Real.log_pow, Real.exp_le_exp]
            push_cast
            dsimp [C_pot] at hlower_int
            linarith
          dsimp [R]
          nlinarith
      · intro x hx
        rw [hsqrt_eq x (Ioo_subset_Icc_self hx), hsqrt_x₀]
        linarith [hR_le x (Ioo_subset_Icc_self hx)]
  · dsimp only
    set p : ℝ → ℝ := fun x ↦ V_tilde x * Real.sin (φ x)
    set q : ℝ → ℝ := fun x ↦ V_tilde x * Real.cos (φ x)
    have hp_cont : Continuous p :=
      hV_cd.continuous.mul (Real.continuous_sin.comp hφ_cd.continuous)
    have hq_cont : Continuous q :=
      hV_cd.continuous.mul (Real.continuous_cos.comp hφ_cd.continuous)
    intro lam_j hlam_j u_j v_j hsol_j x hx
    have hne_lam : lam ≠ lam_j := fun heq ↦ hS (heq ▸ hlam_j)
    by_cases hzero : u_j x₀ = 0 ∧ v_j x₀ = 0
    · have heq := diracSol_eqOn_Icc hp_cont hq_cont hx₀₁.le (u₂ := fun _ ↦ 0) (v₂ := fun _ ↦ 0)
        hsol_j (fun t _ ↦ ⟨by simpa using hasDerivAt_const t (0 : ℝ),
          by simpa using hasDerivAt_const t (0 : ℝ)⟩) hzero.1 hzero.2
      have h1 := heq x (Ioc_subset_Icc_self hx)
      simp [h1.1, h1.2]
    · have hne_uv : u_j x₀ ≠ 0 ∨ v_j x₀ ≠ 0 := not_and_or.mp hzero
      obtain ⟨⟨u_g, v_g⟩, ⟨hu_g0, hv_g0, hsol_g⟩, _⟩ :=
        existsUnique_classicalDiracSol_at hp_cont hq_cont lam_j x₀ (u_j x₀) (v_j x₀)
      dsimp only at hu_g0 hv_g0 hsol_g
      have heq_g : ∀ t ∈ Icc x₀ x₁, u_j t = u_g t ∧ v_j t = v_g t :=
        diracSol_eqOn_Icc hp_cont hq_cont hx₀₁.le hsol_j
          (fun t _ ↦ hsol_g t) hu_g0.symm hv_g0.symm
      have hne_g : u_g x₀ ≠ 0 ∨ v_g x₀ ≠ 0 := by rwa [hu_g0, hv_g0]
      obtain ⟨R_j, θ_j, hRj_repr, hRj_deriv, hθj_deriv⟩ :=
        pruferVars_of_classicalDiracSol_at hp_cont hq_cont hsol_g hne_g
      have hsqrt_j : ∀ t ∈ Icc x₀ x₁, Real.sqrt (u_j t ^ 2 + v_j t ^ 2) = R_j t := by
        intro t ht
        rcases heq_g t ht with ⟨hu_t, hv_t⟩
        rcases hRj_repr t with ⟨hR_pos, hu_g, hv_g⟩
        rw [hu_t, hv_t, hu_g, hv_g]
        have hsq :
            (R_j t * Real.cos (θ_j t)) ^ 2 + (R_j t * Real.sin (θ_j t)) ^ 2 = R_j t ^ 2 := by
          calc
            (R_j t * Real.cos (θ_j t)) ^ 2 + (R_j t * Real.sin (θ_j t)) ^ 2
                = R_j t ^ 2 * (Real.cos (θ_j t) ^ 2 + Real.sin (θ_j t) ^ 2) := by ring
            _ = R_j t ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
        rw [hsq, Real.sqrt_sq hR_pos.le]
      rw [hsqrt_j x (Ioc_subset_Icc_self hx), hsqrt_j x₀ ⟨le_rfl, hx₀₁.le⟩]
      have hθj_cont : Continuous θ_j :=
        continuous_iff_continuousAt.mpr fun t ↦ (hθj_deriv t).continuousAt
      set g_j : ℝ → ℝ := fun t ↦ -V_tilde t * Real.cos (2 * θ_j t - φ t)
      have hg_cont : Continuous g_j :=
        (hV_cd.continuous.neg).mul
          (Real.continuous_cos.comp ((continuous_const.mul hθj_cont).sub hφ_cd.continuous))
      have hRj_d' : ∀ t : ℝ, HasDerivAt R_j (g_j t * R_j t) t := by
        intro t
        have h := hRj_deriv t
        have hcr := (prufer_polar_potential_eq (V_tilde t) (φ t) (θ_j t)).1
        dsimp [p, q] at h
        rw [hcr] at h
        exact h
      have hlog_eq := log_sub_eq_integral_of_hasDerivAt hx.1.le hg_cont.continuousOn
        (fun t _ ↦ (hRj_repr t).1) (fun t _ ↦ hRj_d' t)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hterm_le_sum : C_pot * (3 + 2 * C_pot) / (2 * |lam - lam_j|) ≤
          ∑ μ ∈ S, C_pot * (3 + 2 * C_pot) / (2 * |lam - μ|) :=
        Finset.single_le_sum (f := fun μ ↦ C_pot * (3 + 2 * C_pot) / (2 * |lam - μ|))
          (fun μ _ ↦ by positivity) hlam_j
      have hK_bound : (4 * C_pot + C_pot * (3 + 2 * C_pot) / (2 * |lam - lam_j|)) /
          (x₀ - b) ≤ Real.log 2 := by
        have hK_gt : (4 * C_pot + ∑ μ ∈ S, C_pot * (3 + 2 * C_pot) / (2 * |lam - μ|)) /
            Real.log 2 < x₀ - b := by
          have h1 : (4 * C_pot + ∑ μ ∈ S, C_pot * (3 + 2 * C_pot) / (2 * |lam - μ|)) /
              Real.log 2 < K := by
            dsimp [K]
            exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
          exact h1.trans hK
        rw [div_le_iff₀ hx₀b_pos]
        have h2 := mul_le_mul_of_nonneg_left hK_gt.le hlog2_pos.le
        have hcancel : Real.log 2 *
            ((4 * C_pot + ∑ μ ∈ S, C_pot * (3 + 2 * C_pot) / (2 * |lam - μ|)) / Real.log 2) =
            4 * C_pot + ∑ μ ∈ S, C_pot * (3 + 2 * C_pot) / (2 * |lam - μ|) :=
          mul_div_cancel₀ _ hlog2_pos.ne'
        linarith
      have hconst_bound : ∀ a₁ b₁ : ℝ, a₁ ≤ b₁ → x₀ ≤ a₁ → b₁ - a₁ ≤ 4 →
          |∫ t in a₁..b₁, V_tilde t * Real.cos (2 * θ_j t - φ t)| ≤
            (b₁ - a₁) * (C_pot / (x₀ - b)) := by
        intro a₁ b₁ hab₁ ha₁ _
        have hnorm : ∀ t ∈ uIoc a₁ b₁,
            ‖V_tilde t * Real.cos (2 * θ_j t - φ t)‖ ≤ C_pot / (x₀ - b) := by
          intro t ht
          rw [uIoc_of_le hab₁] at ht
          have htx₀ : x₀ ≤ t := ha₁.trans ht.1.le
          have h1xb : x₀ - b ≤ 1 + t - b := by linarith
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hV_nn t)]
          calc
            V_tilde t * |Real.cos (2 * θ_j t - φ t)| ≤ V_tilde t * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (hV_nn t)
            _ = V_tilde t := mul_one _
            _ ≤ C_pot / (1 + t - b) := hV_le_pot t htx₀
            _ ≤ C_pot / (x₀ - b) := by gcongr
        have hn := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab₁)] at hn
        linarith
      have hint_bound : |∫ t in x₀..x, V_tilde t * Real.cos (2 * θ_j t - φ t)| ≤ Real.log 2 := by
        by_cases hshort : x₁ - x₀ ≤ 4
        · have h1 := hconst_bound x₀ x hx.1.le le_rfl (by linarith [hx.2])
          have h2 : (x - x₀) * (C_pot / (x₀ - b)) ≤ 4 * C_pot / (x₀ - b) := by
            have hmul : (x - x₀) * (C_pot / (x₀ - b)) ≤ 4 * (C_pot / (x₀ - b)) :=
              mul_le_mul_of_nonneg_right (by linarith [hx.2]) (by positivity)
            linarith [show 4 * (C_pot / (x₀ - b)) = 4 * C_pot / (x₀ - b) by ring]
          have h3 : 4 * C_pot / (x₀ - b) ≤
              (4 * C_pot + C_pot * (3 + 2 * C_pot) / (2 * |lam - lam_j|)) / (x₀ - b) := by
            gcongr
            have : 0 ≤ C_pot * (3 + 2 * C_pot) / (2 * |lam - lam_j|) := by positivity
            linarith
          exact h1.trans (h2.trans (h3.trans hK_bound))
        · push Not at hshort
          by_cases hx_le : x ≤ x₀ + 1
          · have h1 := hconst_bound x₀ x hx.1.le le_rfl (by linarith)
            have h2 : (x - x₀) * (C_pot / (x₀ - b)) ≤ 4 * C_pot / (x₀ - b) := by
              have hmul : (x - x₀) * (C_pot / (x₀ - b)) ≤ 4 * (C_pot / (x₀ - b)) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              linarith [show 4 * (C_pot / (x₀ - b)) = 4 * C_pot / (x₀ - b) by ring]
            have h3 : 4 * C_pot / (x₀ - b) ≤
                (4 * C_pot + C_pot * (3 + 2 * C_pot) / (2 * |lam - lam_j|)) / (x₀ - b) := by
              gcongr
              have : 0 ≤ C_pot * (3 + 2 * C_pot) / (2 * |lam - lam_j|) := by positivity
              linarith
            exact h1.trans (h2.trans (h3.trans hK_bound))
          · push Not at hx_le
            set m : ℝ := min x (x₁ - 1)
            have hm_ge : x₀ + 1 ≤ m := le_min hx_le.le (by linarith)
            have hm_le : m ≤ x := min_le_left _ _
            have hm_le_x₁ : m ≤ x₁ - 1 := min_le_right _ _
            have hii : ∀ a₁ b₁ : ℝ,
                IntervalIntegrable (fun t ↦ V_tilde t * Real.cos (2 * θ_j t - φ t))
                  volume a₁ b₁ :=
              fun a₁ b₁ ↦ (hV_cd.continuous.mul (Real.continuous_cos.comp
                ((continuous_const.mul hθj_cont).sub hφ_cd.continuous))).intervalIntegrable a₁ b₁
            have hsplit : ∫ t in x₀..x, V_tilde t * Real.cos (2 * θ_j t - φ t) =
                (∫ t in x₀..(x₀ + 1), V_tilde t * Real.cos (2 * θ_j t - φ t)) +
                (∫ t in (x₀ + 1)..m, V_tilde t * Real.cos (2 * θ_j t - φ t)) +
                (∫ t in m..x, V_tilde t * Real.cos (2 * θ_j t - φ t)) := by
              have h12 := (intervalIntegral.integral_add_adjacent_intervals
                (hii x₀ (x₀ + 1)) (hii (x₀ + 1) m)).symm
              have h123 := (intervalIntegral.integral_add_adjacent_intervals
                (hii x₀ m) (hii m x)).symm
              rw [h123, h12]
            have hpart1 : |∫ t in x₀..(x₀ + 1), V_tilde t * Real.cos (2 * θ_j t - φ t)| ≤
                C_pot / (x₀ - b) := by
              have h := hconst_bound x₀ (x₀ + 1) (by linarith) le_rfl (by norm_num)
              simpa using h
            have hpart3 : |∫ t in m..x, V_tilde t * Real.cos (2 * θ_j t - φ t)| ≤
                C_pot / (x₀ - b) := by
              have h := hconst_bound m x hm_le (by linarith) (by
                rcases le_or_gt x (x₁ - 1) with hxx₁ | hxx₁
                · simp [m, hxx₁]
                · have hm_eq : m = x₁ - 1 := min_eq_right hxx₁.le
                  rw [hm_eq]; linarith [hx.2])
              have hle1 : (x - m) * (C_pot / (x₀ - b)) ≤ 1 * (C_pot / (x₀ - b)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                rcases le_or_gt x (x₁ - 1) with hxx₁ | hxx₁
                · simp [m, hxx₁]
                · have hm_eq : m = x₁ - 1 := min_eq_right hxx₁.le
                  rw [hm_eq]; linarith [hx.2]
              linarith
            have hpart2 : |∫ t in (x₀ + 1)..m, V_tilde t * Real.cos (2 * θ_j t - φ t)| ≤
                (C_pot * (3 + 2 * C_pot) / (2 * |lam - lam_j|)) / (x₀ - b) := by
              have hcongr : ∫ t in (x₀ + 1)..m, V_tilde t * Real.cos (2 * θ_j t - φ t) =
                  C_pot * ∫ t in (x₀ + 1)..m,
                    (1 / (1 + t - b)) * Real.cos (2 * θ_j t - blockPhase lam x₀ φ₀ t) := by
                rw [← intervalIntegral.integral_const_mul]
                refine intervalIntegral.integral_congr fun t ht ↦ ?_
                rw [uIcc_of_le hm_ge] at ht
                rw [hV_eq_mid hshort t ⟨ht.1, ht.2.trans hm_le_x₁⟩, blockPotential_def]
                dsimp [φ]
                ring
              have hθ_on : ∀ t ∈ Icc (x₀ + 1) m,
                  HasDerivAt θ_j (-lam_j + blockPotential C_pot b t *
                    Real.sin (2 * θ_j t - blockPhase lam x₀ φ₀ t)) t := by
                intro t ht
                have h := hθj_deriv t
                have hcr := (prufer_polar_potential_eq (V_tilde t) (φ t) (θ_j t)).2
                convert h using 1
                dsimp [p, q]
                rw [hV_eq_mid hshort t ⟨ht.1, ht.2.trans hm_le_x₁⟩] at hcr ⊢
                dsimp [φ] at hcr ⊢
                linarith [hcr]
              have h31 := lemma_3_1_explicit hbx₀ (by linarith : x₀ ≤ x₀ + 1) hm_ge hne_lam hθ_on
              rw [hcongr, abs_mul, abs_of_pos hC_pot_pos]
              calc
                C_pot * |∫ t in (x₀ + 1)..m,
                    (1 / (1 + t - b)) * Real.cos (2 * θ_j t - blockPhase lam x₀ φ₀ t)|
                    ≤ C_pot * (((3 + 2 * |C_pot|) / (2 * |lam - lam_j|)) / (x₀ + 1 - b)) := by
                  gcongr
                _ ≤ C_pot * (((3 + 2 * |C_pot|) / (2 * |lam - lam_j|)) / (x₀ - b)) := by
                  gcongr
                  linarith
                _ = (C_pot * (3 + 2 * C_pot) / (2 * |lam - lam_j|)) / (x₀ - b) := by
                  rw [abs_of_pos hC_pot_pos]; ring
            calc
              |∫ t in x₀..x, V_tilde t * Real.cos (2 * θ_j t - φ t)|
                  ≤ |∫ t in x₀..(x₀ + 1), V_tilde t * Real.cos (2 * θ_j t - φ t)| +
                    |∫ t in (x₀ + 1)..m, V_tilde t * Real.cos (2 * θ_j t - φ t)| +
                    |∫ t in m..x, V_tilde t * Real.cos (2 * θ_j t - φ t)| := by
                rw [hsplit]
                exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
              _ ≤ C_pot / (x₀ - b) +
                    (C_pot * (3 + 2 * C_pot) / (2 * |lam - lam_j|)) / (x₀ - b) +
                    C_pot / (x₀ - b) := by gcongr
              _ ≤ (4 * C_pot + C_pot * (3 + 2 * C_pot) / (2 * |lam - lam_j|)) / (x₀ - b) := by
                have hnn : 0 ≤ C_pot / (x₀ - b) := by positivity
                linarith [show (4 * C_pot + C_pot * (3 + 2 * C_pot) / (2 * |lam - lam_j|)) /
                  (x₀ - b) = 4 * (C_pot / (x₀ - b)) +
                    (C_pot * (3 + 2 * C_pot) / (2 * |lam - lam_j|)) / (x₀ - b) by ring]
              _ ≤ Real.log 2 := hK_bound
      have hlog_Rj : Real.log (R_j x) ≤ Real.log (2 * R_j x₀) := by
        have hrewrite : ∫ t in x₀..x, g_j t =
            -(∫ t in x₀..x, V_tilde t * Real.cos (2 * θ_j t - φ t)) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          dsimp [g_j]
          ring
        have hdiff : Real.log (R_j x) - Real.log (R_j x₀) ≤ Real.log 2 := by
          rw [hlog_eq, hrewrite]
          exact (neg_le_abs _).trans hint_bound
        rw [Real.log_mul two_ne_zero (hRj_repr x₀).1.ne']
        linarith
      exact (Real.log_le_log_iff (hRj_repr x).1 (mul_pos two_pos (hRj_repr x₀).1)).mp hlog_Rj

/-- Smooth compactly supported building-block construction specialized to global classical Dirac
solutions `IsClassicalDiracSol` on $[0, \infty)$ when $0 \le x_0$. -/
theorem proposition_3_3_of_isClassicalDiracSol (lam : ℝ) (S : Finset ℝ) (hS : lam ∉ S) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧
      ∀ φ₀ ∈ Ico 0 Real.pi, ∀ b x₀ x₁ : ℝ,
        0 ≤ x₀ → b < x₀ → x₀ < x₁ → K < x₀ - b →
        ∃ V_tilde φ : ℝ → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) V_tilde ∧
          ContDiff ℝ (⊤ : ℕ∞) φ ∧
          tsupport V_tilde ⊆ Ioo x₀ x₁ ∧
          (∀ x ∈ Icc x₀ x₁, |V_tilde x| ≤ C / (x - b)) ∧
          (∀ x : ℝ, b < x → |V_tilde x| ≤ C / (x - b)) ∧
          let p : ℝ → ℝ := fun x ↦ V_tilde x * Real.sin (φ x)
          let q : ℝ → ℝ := fun x ↦ V_tilde x * Real.cos (φ x)
          (∀ u v : ℝ → ℝ,
            IsClassicalDiracSol p q lam u v →
            (u x₀ * Real.sin φ₀ - v x₀ * Real.cos φ₀ = 0) →
            Real.sqrt (u x₁ ^ 2 + v x₁ ^ 2) ≤
              C * ((x₁ - b) / (x₀ - b)) ^ (-100 : ℝ) * Real.sqrt (u x₀ ^ 2 + v x₀ ^ 2) ∧
            ∀ x ∈ Ioo x₀ x₁,
              Real.sqrt (u x ^ 2 + v x ^ 2) ≤ 2 * Real.sqrt (u x₀ ^ 2 + v x₀ ^ 2)) ∧
          (∀ lam_j ∈ S, ∀ u_j v_j : ℝ → ℝ,
            IsClassicalDiracSol p q lam_j u_j v_j →
            ∀ x ∈ Ioc x₀ x₁,
              Real.sqrt (u_j x ^ 2 + v_j x ^ 2) ≤ 2 * Real.sqrt (u_j x₀ ^ 2 + v_j x₀ ^ 2)) := by
  obtain ⟨K, C, hK_pos, hC_pos, hmain⟩ := proposition_3_3 lam S hS
  refine ⟨K, C, hK_pos, hC_pos, fun φ₀ hφ₀ b x₀ x₁ hx₀_nonneg hbx₀ hx₀₁ hK ↦ ?_⟩
  obtain ⟨V_tilde, φ, hV_cd, hφ_cd, hV_tsupp, hV_Icc, hV_all, hlam, hS_sol⟩ :=
    hmain φ₀ hφ₀ b x₀ x₁ hbx₀ hx₀₁ hK
  refine ⟨V_tilde, φ, hV_cd, hφ_cd, hV_tsupp, hV_Icc, hV_all, ?_, ?_⟩
  · intro u v hsol hbc
    exact hlam u v
      (fun x hx ↦ ⟨hsol.hasDerivAt_fst (hx₀_nonneg.trans hx.1),
        hsol.hasDerivAt_snd (hx₀_nonneg.trans hx.1)⟩)
      hbc
  · intro lam_j hlam_j u_j v_j hsol_j
    exact hS_sol lam_j hlam_j u_j v_j
      (fun x hx ↦ ⟨hsol_j.hasDerivAt_fst (hx₀_nonneg.trans hx.1),
        hsol_j.hasDerivAt_snd (hx₀_nonneg.trans hx.1)⟩)

end Papers.arxiv_2312_15866
