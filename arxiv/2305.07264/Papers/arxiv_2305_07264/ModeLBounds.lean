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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2305_07264.ModeLODE

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Log.TwoAdd

/-!
# Mode-`l` Uniform Bounds and Explicit Profiles `g₁`, `w₂`

Uniform $O(M / l^2)$ high-frequency radial estimates for `modeLGreen`, explicit mode-$1$ profile
`g1Profile` ($g_k$) solving `\eqref{equ-l}`, and mode-$2$ profile `w2Profile` ($w_2$) with $C^2$
ODE satisfaction, continuity on $[0, R]$, and sharp radial decay estimates.

## Main declarations

* `exists_modeLGreen_bound`: uniform $O(M / l^2)$ weighted bound for `modeLGreen α l R g` across
  all $1 \le l$ and $R > 0$ in the non-quantized regime $\alpha > -1$, $\alpha \notin \mathbb{N}$.
* `g1Profile`, `g1Profile_zero`, `g1Profile_continuousOn`, `g1Profile_ode`: explicit mode-$1$
  profile $g_k(r) = -(4\alpha(1+\alpha))^{-1} r / (1 + r^{2+2\alpha})$ and its ODE.
* `w2Rhs`, `w2Profile`, `w2Profile_eq_modeLGreen_of_gt`, `w2Profile_ode`,
  `exists_w2Profile_bound`, `w2Profile_continuousOn`: mode-$2$ profile $w_2$ and sharp bounds.

## Source correspondence

`main.tex` (`arXiv:2305.07264`) §2: `\label{equ-phi-k}`,
`\label{equ-l}`, mode-$2$ equation for $w_2$, and `\label{e2k-l}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_07264

open Filter MeasureTheory Set Topology
open scoped ContDiff Topology

/-! ### Explicit Mode-1 Radial Profile `g_k` -/

/-- Explicit mode-1 radial profile `g_k(r) = -(4 α (1 + α))⁻¹ * (r / (1 + r ^ (2 + 2 α)))`. -/
def g1Profile (α r : ℝ) : ℝ := -(4 * α * (1 + α))⁻¹ * (r / (1 + r ^ (2 + 2 * α)))
/-- Definitional unfolding of `g1Profile`. -/
theorem g1Profile_def (α r : ℝ) :
    g1Profile α r = -(4 * α * (1 + α))⁻¹ * (r / (1 + r ^ (2 + 2 * α))) := by rfl
@[simp] theorem g1Profile_zero (α : ℝ) : g1Profile α 0 = 0 := by simp [g1Profile]

/-- Continuity of `g1Profile α` on `[0, ∞)` for `-1 < α`. -/
theorem g1Profile_continuousOn {α : ℝ} (hα : -1 < α) : ContinuousOn (g1Profile α) (Ici 0) :=
  continuousOn_const.mul (continuousOn_id.div
    (ContinuousOn.add (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun r : ℝ ↦ r ^ (2 + 2 * α))
      continuousOn_const (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)))
    fun _ (hr : 0 ≤ _) ↦ by linarith [Real.rpow_nonneg hr (2 + 2 * α)])

/-- Pointwise `C²` regularity and inhomogeneous mode-1 ODE for `g1Profile α` at `0 < r`
when `-1 < α` and `α ≠ 0`. -/
theorem g1Profile_ode {α r : ℝ} (hα : -1 < α) (hα0 : α ≠ 0) (hr : 0 < r) :
    ContDiffAt ℝ 2 (g1Profile α) r ∧
      deriv (deriv (g1Profile α)) r + r⁻¹ * deriv (g1Profile α) r +
        (8 * (1 + α) ^ 2 * r ^ (2 * α) * Real.exp (-2 * Real.log (1 + r ^ (2 + 2 * α))) -
          r⁻¹ ^ 2) * g1Profile α r =
        -r ^ (1 + 2 * α) * Real.exp (-2 * Real.log (1 + r ^ (2 + 2 * α))) := by
  have hα1 : 1 + α ≠ 0 := by linarith
  have hev : g1Profile α =ᶠ[𝓝 r] fun x : ℝ ↦ (-(8 * α * (1 + α))⁻¹) * x * (1 + bubbleU α x) := by
    filter_upwards [Ioi_mem_nhds hr] with x (hx : 0 < x)
    have hpos : 0 < 1 + x ^ (2 + 2 * α) := by positivity
    rw [g1Profile, bubbleU_def]; field_simp [hα0, hα1, hpos.ne']; ring
  have h := radial_u_comb_ode (p := fun x : ℝ ↦ x) (σ := 1) (γ := 1)
    (c := -(8 * α * (1 + α))⁻¹) hα hr contDiffAt_fun_id
    (fun x hx ↦ (hasDerivAt_id x).congr_deriv (by field_simp [hx.ne'])) hev
  refine ⟨h.1, ?_⟩
  have h_ode := h.2.2; rw [one_pow, one_mul] at h_ode
  refine h_ode.trans ?_
  rw [show r ^ (1 + 2 * α) = r ^ (2 * α) * r by
    rw [show (1 + 2 * α : ℝ) = 2 * α + 1 by ring, Real.rpow_add hr, Real.rpow_one]]
  field_simp [hα0, hα1]; ring

/-! ### Uniform `O(M / l^2)` Estimates for `modeLGreen` -/

private lemma abs_integral_le_of_rpow {f : ℝ → ℝ} {a b : ℝ} (K p : ℝ) (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hp : -1 < p ∨ (0 : ℝ) ∉ uIcc a b)
    (hbd : ∀ t ∈ Ioc a b, |f t| ≤ K * t ^ p) :
    |∫ t in a..b, f t| ≤ K * ∫ t in a..b, t ^ p := by
  have hint_p : IntervalIntegrable (fun t : ℝ ↦ t ^ p) volume a b :=
    hp.elim intervalIntegral.intervalIntegrable_rpow' fun h0 ↦
      intervalIntegral.intervalIntegrable_rpow (Or.inr h0)
  have hae : ∀ᵐ t ∂volume.restrict (Icc a b), |f t| ≤ K * t ^ p := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton a))] with t ht hne
    exact hbd t ⟨lt_of_le_of_ne ht.1 (Ne.symm hne), ht.2⟩
  calc |∫ t in a..b, f t| ≤ ∫ t in a..b, |f t| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ t in a..b, K * t ^ p :=
        intervalIntegral.integral_mono_ae_restrict hab hf.abs (hint_p.const_mul K) hae
    _ = K * ∫ t in a..b, t ^ p := intervalIntegral.integral_const_mul K _

private lemma abs_integral_rpow_pos_le {f : ℝ → ℝ} (K p : ℝ) {a b : ℝ} (hK : 0 ≤ K) (hp : 0 < p + 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (hbd : ∀ t ∈ Ioc a b, |f t| ≤ K * t ^ p) :
    |∫ t in a..b, f t| ≤ K * ((p + 1)⁻¹ * b ^ (p + 1)) := by
  refine (abs_integral_le_of_rpow K p hab hf (Or.inl (by linarith)) hbd).trans
    (mul_le_mul_of_nonneg_left ?_ hK)
  rw [integral_rpow (Or.inl (by linarith)), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.rpow_nonneg ha (p + 1)]) (inv_nonneg.mpr hp.le)

private lemma abs_integral_rpow_neg_le {f : ℝ → ℝ} (K p : ℝ) {a b : ℝ} (hK : 0 ≤ K) (hp : p + 1 < 0)
    (ha : 0 < a) (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (hbd : ∀ t ∈ Ioc a b, |f t| ≤ K * t ^ p) :
    |∫ t in a..b, f t| ≤ K * ((-(p + 1))⁻¹ * a ^ (p + 1)) := by
  have h0not : (0 : ℝ) ∉ uIcc a b := by rw [uIcc_of_le hab]; intro h0; linarith [h0.1]
  refine (abs_integral_le_of_rpow K p hab hf (Or.inr h0not) hbd).trans
    (mul_le_mul_of_nonneg_left ?_ hK)
  rw [integral_rpow (Or.inr ⟨by linarith, h0not⟩), show (b ^ (p + 1) - a ^ (p + 1)) / (p + 1) =
    (-(p + 1))⁻¹ * (a ^ (p + 1) - b ^ (p + 1)) by field_simp [hp.ne]; ring]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.rpow_nonneg (ha.le.trans hab) (p + 1)])
    (inv_nonneg.mpr (by linarith))

private lemma abs_integral_1r_inv_le {f : ℝ → ℝ} (C : ℝ) {r : ℝ} (hC : 0 ≤ C) (hr1 : 1 ≤ r)
    (hf : IntervalIntegrable f volume 1 r)
    (hbd : ∀ t ∈ Ioc (1 : ℝ) r, |f t| ≤ C * t ^ (-1 : ℝ)) :
    |∫ t in (1 : ℝ)..r, f t| ≤ C * Real.log (2 + r) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  refine (abs_integral_le_of_rpow C (-1) hr1 hf
    (Or.inr (by rw [uIcc_of_le hr1]; intro h0; linarith [h0.1])) hbd).trans
    (mul_le_mul_of_nonneg_left ?_ hC)
  rw [show (fun t : ℝ ↦ t ^ (-1 : ℝ)) = Inv.inv from funext Real.rpow_neg_one,
    integral_inv_of_pos zero_lt_one hr0, div_one]
  exact Real.log_le_log hr0 (by linarith)

private lemma abs_integral_split_le {f : ℝ → ℝ} {a b c L q₁ q₂ : ℝ}
    (h1 : IntervalIntegrable f volume a b) (h2 : IntervalIntegrable f volume b c)
    (hb1 : |∫ t in a..b, f t| ≤ L * q₁) (hb2 : |∫ t in b..c, f t| ≤ L * q₂) :
    |∫ t in a..c, f t| ≤ L * (q₁ + q₂) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  exact ((abs_add_le _ _).trans (add_le_add hb1 hb2)).trans_eq (by ring)

private lemma abs_mul_sol_le {A K p q c W x y : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (hp : 0 ≤ p)
    (hx : |x| ≤ A * p) (hy : |y| ≤ (A * K) * q) (hpq : p * q ≤ c * W) :
    |x * y| ≤ (A ^ 2 * K) * (c * W) := by
  rw [abs_mul]
  exact ((mul_le_mul hx hy (abs_nonneg _) (mul_nonneg hA hp)).trans_eq
    (show (A * p) * ((A * K) * q) = (A ^ 2 * K) * (p * q) by ring)).trans
    (mul_le_mul_of_nonneg_left hpq (mul_nonneg (sq_nonneg A) hK))

private lemma rpow_le_rpow_max_zero {t u c : ℝ} (ht : 1 ≤ t) (htu : t ≤ u) :
    t ^ c ≤ u ^ max (0 : ℝ) c := by
  by_cases h : 0 ≤ c
  · exact (Real.rpow_le_rpow (by linarith) htu h).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right 0 c))
  · exact (Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith)).trans
      (Real.one_le_rpow (ht.trans htu) (le_max_left 0 c))

private lemma inv_le_two_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : b ≤ 2 * a) :
    a⁻¹ ≤ 2 * b⁻¹ := by rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ ha hb]; linarith

private def solW (α r : ℝ) : ℝ :=
  r * (1 + r) ^ (max (0 : ℝ) (1 - 2 * α) - 1) * (Real.log (2 + r)) ^ 2

private lemma solW_nonneg (α : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ solW α r :=
  mul_nonneg (mul_nonneg hr (Real.rpow_nonneg (by linarith) _)) (sq_nonneg _)

private lemma le_eight_mul_solW_small (α : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    r ≤ 8 * solW α r := by
  have h1 : (1 / 2 : ℝ) ≤ (1 + r) ^ (max (0 : ℝ) (1 - 2 * α) - 1) :=
    (by norm_num : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-1 : ℝ)).trans
      ((Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by linarith [le_max_left (0 : ℝ) (1 - 2 * α)])))
  have hlog := Real.one_half_le_log_two_add hr0
  have hlog2 : (1 / 4 : ℝ) ≤ (Real.log (2 + r)) ^ 2 := by nlinarith
  have hprod : (1 / 8 : ℝ) ≤ (1 + r) ^ (max (0 : ℝ) (1 - 2 * α) - 1) * (Real.log (2 + r)) ^ 2 := by
    nlinarith
  dsimp [solW]; nlinarith

private lemma solW_large_bounds (α : ℝ) {r : ℝ} (hr1 : 1 ≤ r) :
    1 ≤ 8 * solW α r ∧ (1 + r) ^ (max (0 : ℝ) (1 - 2 * α)) * Real.log (2 + r) ≤ 4 * solW α r ∧
      r ^ (1 - 2 * α) ≤ 8 * solW α r := by
  set β : ℝ := max (0 : ℝ) (1 - 2 * α); set X : ℝ := r * (1 + r) ^ (β - 1)
  set L : ℝ := Real.log (2 + r)
  have hX : 0 ≤ X := mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
  have h1r : (1 + r) ^ β = (1 + r) * (1 + r) ^ (β - 1) := by
    nth_rw 2 [← Real.rpow_one (1 + r)]
    rw [← Real.rpow_add (by linarith : 0 < 1 + r)]; congr 1; ring
  have h_base : (1 + r) ^ β ≤ 2 * X := by
    rw [h1r]; exact (mul_le_mul_of_nonneg_right (by linarith : 1 + r ≤ 2 * r)
      (Real.rpow_nonneg (by linarith) _)).trans_eq (mul_assoc _ _ _)
  have h_one : 1 ≤ (1 + r) ^ β := Real.one_le_rpow (by linarith) (le_max_left 0 (1 - 2 * α))
  have h_rpow : r ^ (1 - 2 * α) ≤ (1 + r) ^ β := rpow_le_rpow_max_zero hr1 (by linarith)
  have hL : (1 / 2 : ℝ) ≤ L := Real.one_half_le_log_two_add (by linarith : 0 ≤ r)
  have hL4 : (1 / 4 : ℝ) ≤ L ^ 2 := by nlinarith
  have hL2 : L ≤ 2 * L ^ 2 := by nlinarith
  have hb_log : (1 + r) ^ β * L ≤ 4 * solW α r :=
    (mul_le_mul h_base hL2 (by linarith) (by linarith)).trans_eq (by dsimp [solW, X, L]; ring)
  have hb_8 : (1 + r) ^ β ≤ 8 * solW α r := by
    have : X * (1 / 4) ≤ X * L ^ 2 := mul_le_mul_of_nonneg_left hL4 hX
    dsimp [solW]; linarith
  exact ⟨h_one.trans hb_8, hb_log, h_rpow.trans hb_8⟩

private lemma rhsWeight_split {R M : ℝ} (α : ℝ) (hM : 0 ≤ M) {g : ℝ → ℝ}
    (hg_bd : ∀ t ∈ Icc 0 R, |g t| ≤ M * (t ^ (2 + 2 * α) * (1 + t) ^ (-3 - 4 * α))) :
    (∀ t ∈ Ioc 0 (min 1 R), |g t| ≤ ((2 : ℝ) ^ max (-3 - 4 * α) 0 * M) * t ^ (2 + 2 * α)) ∧
      (∀ t ∈ Ioc 0 R, 1 ≤ t → |g t| ≤ ((2 : ℝ) ^ max (-3 - 4 * α) 0 * M) * t ^ (-1 - 2 * α)) := by
  refine ⟨fun t ht ↦ ?_, fun t ht ht1 ↦ ?_⟩
  · have h1 : (1 + t) ^ (-3 - 4 * α) ≤ (2 : ℝ) ^ max (-3 - 4 * α) 0 :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith [ht.1]) (le_max_left (-3 - 4 * α) 0)).trans
        (Real.rpow_le_rpow (by linarith [ht.1]) (by linarith [ht.2.trans (min_le_left 1 R)])
          (le_max_right (-3 - 4 * α) 0))
    exact ((hg_bd t ⟨ht.1.le, ht.2.trans (min_le_right 1 R)⟩).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht.1.le _))
        hM)).trans_eq (by ring)
  · have htp : 0 < t := zero_lt_one.trans_le ht1
    have h1 : (1 + t) ^ (-3 - 4 * α) ≤ (2 : ℝ) ^ max (-3 - 4 * α) 0 * t ^ (-3 - 4 * α) := by
      by_cases h : -3 - 4 * α ≤ 0
      · rw [max_eq_right h, Real.rpow_zero, one_mul]
        exact Real.rpow_le_rpow_of_nonpos htp (by linarith) h
      · rw [max_eq_left (not_le.mp h).le, ← Real.mul_rpow (by norm_num) htp.le]
        exact Real.rpow_le_rpow (by linarith) (by linarith) (not_le.mp h).le
    refine ((hg_bd t ⟨ht.1.le, ht.2⟩).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg htp.le _)) hM)).trans_eq ?_
    rw [show M * (t ^ (2 + 2 * α) * ((2 : ℝ) ^ max (-3 - 4 * α) 0 * t ^ (-3 - 4 * α))) =
      ((2 : ℝ) ^ max (-3 - 4 * α) 0 * M) * (t ^ (2 + 2 * α) * t ^ (-3 - 4 * α)) by ring,
      ← Real.rpow_add htp]; congr 2; ring

private lemma rpow_four_add_two_mul_le {α x : ℝ} (hα : -1 < α) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x ^ (4 + 2 * α) ≤ x := by
  rw [show (4 + 2 * α : ℝ) = 1 + (3 + 2 * α) by ring, Real.rpow_add hx0, Real.rpow_one]
  exact mul_le_of_le_one_right hx0.le (Real.rpow_le_one hx0.le hx1 (by linarith))

private lemma abs_mul_sol1_rpow_le {α K γ t : ℝ} {l : ℕ} (hα : -1 < α) (hl : 1 ≤ l)
    (hK : 0 ≤ K) (ht0 : 0 < t) {g : ℝ → ℝ} (hg : |g t| ≤ K * t ^ γ) :
    |t * g t * modeLSol1 α l t| ≤ (((l : ℝ) / (1 + α) + 1) * K) * t ^ (1 + γ + (l : ℝ)) := by
  have hα1 : 0 < 1 + α := by linarith
  rw [abs_mul, abs_mul, abs_of_pos ht0]
  calc t * |g t| * |modeLSol1 α l t|
      ≤ t * (K * t ^ γ) * (((l : ℝ) / (1 + α) + 1) * t ^ l) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hg ht0.le) (abs_modeLSol1_le hα hl ht0.le)
          (abs_nonneg _) (by positivity)
    _ = (((l : ℝ) / (1 + α) + 1) * K) * (t * t ^ γ * t ^ (l : ℝ)) := by
        rw [Real.rpow_natCast]; ring
    _ = (((l : ℝ) / (1 + α) + 1) * K) * t ^ (1 + γ + (l : ℝ)) := by rw [mul_rpow_rpow ht0]

private lemma abs_mul_sol2_rpow_le {α K γ t : ℝ} {l : ℕ} (hα : -1 < α) (hl : 1 ≤ l)
    (hK : 0 ≤ K) (ht0 : 0 < t) {g : ℝ → ℝ} (hg : |g t| ≤ K * t ^ γ) :
    |t * g t * modeLSol2 α l t| ≤ (((l : ℝ) / (1 + α) + 1) * K) * t ^ (1 + γ - (l : ℝ)) := by
  have hα1 : 0 < 1 + α := by linarith
  rw [abs_mul, abs_mul, abs_of_pos ht0]
  calc t * |g t| * |modeLSol2 α l t|
      ≤ t * (K * t ^ γ) * (((l : ℝ) / (1 + α) + 1) * t ^ (-(l : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hg ht0.le) (abs_modeLSol2_le hα hl ht0)
          (abs_nonneg _) (by positivity)
    _ = (((l : ℝ) / (1 + α) + 1) * K) * (t * t ^ γ * t ^ (-(l : ℝ))) := by ring
    _ = (((l : ℝ) / (1 + α) + 1) * K) * t ^ (1 + γ - (l : ℝ)) := by
        rw [mul_rpow_rpow ht0, sub_eq_add_neg]

private lemma sol1_integral_small {α R K : ℝ} (hα : -1 < α) {l : ℕ} (hl : 1 ≤ l) (hK : 0 ≤ K)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 R))
    (hgs : ∀ t ∈ Ioc 0 (min 1 R), |g t| ≤ K * t ^ (2 + 2 * α))
    {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (hbR : b ≤ R) :
    |∫ t in (0 : ℝ)..b, t * g t * modeLSol1 α l t| ≤
      (((l : ℝ) / (1 + α) + 1) * K) * ((4 + 2 * α + (l : ℝ))⁻¹ * b ^ (4 + 2 * α + (l : ℝ))) := by
  have hα1 : 0 < 1 + α := by linarith
  have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl
  refine (abs_integral_rpow_pos_le (((l : ℝ) / (1 + α) + 1) * K) (3 + 2 * α + (l : ℝ))
    (by positivity) (by linarith) le_rfl hb0.le
    (intervalIntegrable_mul_modeLSol1 hα hl hg (left_mem_Icc.2 (hb0.le.trans hbR)) ⟨hb0.le, hbR⟩)
    fun t ht ↦ (abs_mul_sol1_rpow_le hα hl hK ht.1
      (hgs t ⟨ht.1, le_min (ht.2.trans hb1) (ht.2.trans hbR)⟩)).trans_eq
      (by congr 2; ring)).trans_eq ?_
  rw [show 3 + 2 * α + (l : ℝ) + 1 = 4 + 2 * α + (l : ℝ) by ring]

private lemma sol2_integral_tail {α R K γ : ℝ} (hα : -1 < α) {l : ℕ} (hl : 1 ≤ l) (hK : 0 ≤ K)
    (hq : 0 < (l : ℝ) + γ - 2) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 R))
    (hgl : ∀ t ∈ Ioc 0 R, 1 ≤ t → |g t| ≤ K * t ^ (-γ)) {a : ℝ} (ha1 : 1 ≤ a) (haR : a ≤ R) :
    |∫ t in a..R, t * g t * modeLSol2 α l t| ≤
      (((l : ℝ) / (1 + α) + 1) * K) * (((l : ℝ) + γ - 2)⁻¹ * a ^ (2 - γ - (l : ℝ))) := by
  have hα1 : 0 < 1 + α := by linarith
  have ha0 : 0 < a := zero_lt_one.trans_le ha1
  refine (abs_integral_rpow_neg_le (((l : ℝ) / (1 + α) + 1) * K) (1 - γ - (l : ℝ))
    (by positivity) (by linarith) ha0 haR
    (intervalIntegrable_mul_modeLSol2_pos hα l hg ⟨ha0, haR⟩ ⟨ha0.trans_le haR, le_rfl⟩)
    fun t ht ↦ (abs_mul_sol2_rpow_le hα hl hK (ha0.trans ht.1)
      (hgl t ⟨ha0.trans ht.1, ht.2⟩ (ha1.trans ht.1.le))).trans_eq (by congr 2)).trans_eq ?_
  rw [show -(1 - γ - (l : ℝ) + 1) = (l : ℝ) + γ - 2 by ring,
    show 1 - γ - (l : ℝ) + 1 = 2 - γ - (l : ℝ) by ring]

private lemma sol1_integral_01 {α R K : ℝ} (hα : -1 < α) {l : ℕ} (hl : 1 ≤ l) (hK : 0 ≤ K)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 R))
    (hgs : ∀ t ∈ Ioc 0 (min 1 R), |g t| ≤ K * t ^ (2 + 2 * α)) (h1R : 1 ≤ R) :
    |∫ t in (0 : ℝ)..1, t * g t * modeLSol1 α l t| ≤
      (((l : ℝ) / (1 + α) + 1) * K) * (4 + 2 * α + (l : ℝ))⁻¹ := by
  have hb := sol1_integral_small hα hl hK hg hgs zero_lt_one le_rfl h1R
  rwa [Real.one_rpow, mul_one] at hb

private lemma sol2_integral_r_mid_pos {α R K : ℝ} (hα : -1 < α) {l : ℕ} (hl : 1 ≤ l)
    (hK : 0 ≤ K) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 R))
    (hgs : ∀ t ∈ Ioc 0 (min 1 R), |g t| ≤ K * t ^ (2 + 2 * α))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hrR : r ≤ R) :
    |∫ t in r..(min 1 R), t * g t * modeLSol2 α l t| ≤
      (((l : ℝ) / (1 + α) + 1) * K) * r ^ (1 - (l : ℝ)) := by
  have hα1 : 0 < 1 + α := by linarith
  have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl
  let c₀ : ℝ := min 1 R; have hc₀0 : 0 < c₀ := lt_min zero_lt_one (hr0.trans_le hrR)
  have hi := abs_integral_rpow_pos_le (((l : ℝ) / (1 + α) + 1) * K * r ^ (1 - (l : ℝ)))
    (2 + 2 * α) (by positivity) (by linarith) hr0.le (le_min hr1 hrR)
    (intervalIntegrable_mul_modeLSol2_pos hα l hg ⟨hr0, hrR⟩ ⟨hc₀0, min_le_right 1 R⟩)
    fun t ht ↦ by
      have ht0 : 0 < t := hr0.trans ht.1
      have hrt := Real.rpow_le_rpow_of_nonpos hr0 ht.1.le (by linarith : 1 - (l : ℝ) ≤ 0)
      have hexp : t ^ (1 + (2 + 2 * α) - (l : ℝ)) = t ^ (1 - (l : ℝ)) * t ^ (2 + 2 * α) := by
        rw [← Real.rpow_add ht0]; congr 1; ring
      refine (abs_mul_sol2_rpow_le hα hl hK ht0 (hgs t ⟨ht0, le_min (ht.2.trans (min_le_left 1 R))
        (ht.2.trans (min_le_right 1 R))⟩)).trans ?_
      rw [hexp, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrt (by positivity))
        (Real.rpow_nonneg ht0.le _)
  exact hi.trans (mul_le_of_le_one_right (by positivity)
    ((mul_le_of_le_one_right (inv_nonneg.mpr (by linarith))
      (Real.rpow_le_one hc₀0.le (min_le_left 1 R) (by linarith))).trans
      (inv_le_one_of_one_le₀ (by linarith))))

private lemma sol2_integral_r_mid_neg {α R K : ℝ} (hα : -1 < α) {l : ℕ} (hl : 1 ≤ l)
    (hhl : (l : ℝ) - 4 - 2 * α > 0) (hK : 0 ≤ K) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 R))
    (hgs : ∀ t ∈ Ioc 0 (min 1 R), |g t| ≤ K * t ^ (2 + 2 * α))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hrR : r ≤ R) :
    |∫ t in r..(min 1 R), t * g t * modeLSol2 α l t| ≤
      (((l : ℝ) / (1 + α) + 1) * K) *
        (((l : ℝ) - 4 - 2 * α)⁻¹ * r ^ (4 + 2 * α - (l : ℝ))) := by
  have hα1 : 0 < 1 + α := by linarith
  let c₀ : ℝ := min 1 R; have hc₀0 : 0 < c₀ := lt_min zero_lt_one (hr0.trans_le hrR)
  refine (abs_integral_rpow_neg_le (((l : ℝ) / (1 + α) + 1) * K) (3 + 2 * α - (l : ℝ))
    (by positivity) (by linarith) hr0 (le_min hr1 hrR)
    (intervalIntegrable_mul_modeLSol2_pos hα l hg ⟨hr0, hrR⟩ ⟨hc₀0, min_le_right 1 R⟩)
    fun t ht ↦ (abs_mul_sol2_rpow_le hα hl hK (hr0.trans ht.1)
      (hgs t ⟨hr0.trans ht.1, le_min (ht.2.trans (min_le_left 1 R))
        (ht.2.trans (min_le_right 1 R))⟩)).trans_eq (by congr 2; ring)).trans_eq ?_
  rw [show -(3 + 2 * α - (l : ℝ) + 1) = (l : ℝ) - 4 - 2 * α by ring,
    show 3 + 2 * α - (l : ℝ) + 1 = 4 + 2 * α - (l : ℝ) by ring]

private lemma sol2_integral_up {α R K : ℝ} (hα : -1 < α) {l : ℕ} (hl : 1 ≤ l) (hK : 0 ≤ K)
    (hq : 0 < (l : ℝ) + 2 * α - 1) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 R))
    (hgl : ∀ t ∈ Ioc 0 R, 1 ≤ t → |g t| ≤ K * t ^ (-1 - 2 * α)) :
    |∫ t in (min 1 R)..R, t * g t * modeLSol2 α l t| ≤
      (((l : ℝ) / (1 + α) + 1) * K) * ((l : ℝ) + 2 * α - 1)⁻¹ := by
  have hα1 : 0 < 1 + α := by linarith
  rcases le_or_gt R 1 with hR1 | hR1
  · rw [min_eq_right hR1, intervalIntegral.integral_same, abs_zero]; positivity
  · have hb := sol2_integral_tail (γ := 1 + 2 * α) hα hl hK (by linarith) hg
      (fun t ht ht1 ↦ by simpa [show -(1 + 2 * α) = -1 - 2 * α by ring] using hgl t ht ht1)
      le_rfl hR1.le
    rw [min_eq_left hR1.le]
    exact hb.trans_eq (by rw [Real.one_rpow, mul_one,
      show (l : ℝ) + (1 + 2 * α) - 2 = (l : ℝ) + 2 * α - 1 by ring])

private lemma sol1_integral_1r_log {α R K γ : ℝ} (hα : -1 < α) {l : ℕ} (hl : 1 ≤ l)
    (hK : 0 ≤ K) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 R))
    (hgl : ∀ t ∈ Ioc 0 R, 1 ≤ t → |g t| ≤ K * t ^ (-γ)) {r : ℝ} (hr1' : 1 ≤ r) (hrR : r ≤ R) :
    |∫ t in (1 : ℝ)..r, t * g t * modeLSol1 α l t| ≤
      (((l : ℝ) / (1 + α) + 1) * K) *
        (r ^ max (0 : ℝ) (2 - γ + (l : ℝ)) * Real.log (2 + r)) := by
  have hα1 : 0 < 1 + α := by linarith
  have hr0 : 0 < r := zero_lt_one.trans_le hr1'
  refine (abs_integral_1r_inv_le (((l : ℝ) / (1 + α) + 1) * K * r ^ max (0 : ℝ) (2 - γ + (l : ℝ)))
    (by positivity) hr1'
    (intervalIntegrable_mul_modeLSol1 hα hl hg ⟨zero_le_one, hr1'.trans hrR⟩ ⟨hr0.le, hrR⟩)
    fun t ht ↦ ?_).trans_eq (by ring)
  have ht0 : 0 < t := zero_lt_one.trans ht.1
  have hexp : t ^ (1 + (-γ) + (l : ℝ)) = t ^ (2 - γ + (l : ℝ)) * t ^ (-1 : ℝ) := by
    rw [← Real.rpow_add ht0]; congr 1; ring
  refine (abs_mul_sol1_rpow_le hα hl hK ht0 (hgl t ⟨ht0, ht.2.trans hrR⟩ ht.1.le)).trans ?_
  rw [hexp, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_max_zero ht.1.le ht.2) (by positivity)) (Real.rpow_nonneg ht0.le _)

private lemma sol2_term_0r_small_le {α R K : ℝ} (hα : -1 < α) {l : ℕ} (hl : 1 ≤ l)
    (hK : 0 ≤ K) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 R))
    (hgs : ∀ t ∈ Ioc 0 (min 1 R), |g t| ≤ K * t ^ (2 + 2 * α))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hrR : r ≤ R) :
    |modeLSol2 α l r * ∫ t in (0 : ℝ)..r, t * g t * modeLSol1 α l t| ≤
      (((l : ℝ) / (1 + α) + 1) ^ 2 * K) * (8 * (4 + 2 * α + (l : ℝ))⁻¹ * solW α r) := by
  have hα1 : 0 < 1 + α := by linarith
  have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl
  refine abs_mul_sol_le (by positivity) hK (Real.rpow_nonneg hr0.le _) (abs_modeLSol2_le hα hl hr0)
    (sol1_integral_small hα hl hK hg hgs hr0 hr1 hrR) ?_
  rw [show r ^ (-(l : ℝ)) * ((4 + 2 * α + (l : ℝ))⁻¹ * r ^ (4 + 2 * α + (l : ℝ))) =
    (4 + 2 * α + (l : ℝ))⁻¹ * (r ^ (-(l : ℝ)) * r ^ (4 + 2 * α + (l : ℝ))) by ring,
    ← Real.rpow_add hr0, show -(l : ℝ) + (4 + 2 * α + (l : ℝ)) = 4 + 2 * α by ring]
  have h1 := (rpow_four_add_two_mul_le hα hr0 hr1).trans (le_eight_mul_solW_small α hr0.le hr1)
  exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (by linarith))).trans_eq (by ring)

private lemma sol2_term_0r_fixed_le {α R K : ℝ} (hα : -1 < α) {l : ℕ} (hl : 1 ≤ l)
    (hK : 0 ≤ K) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 R))
    (hgs : ∀ t ∈ Ioc 0 (min 1 R), |g t| ≤ K * t ^ (2 + 2 * α))
    (hgl : ∀ t ∈ Ioc 0 R, 1 ≤ t → |g t| ≤ K * t ^ (-1 - 2 * α))
    {r : ℝ} (hr0 : 0 < r) (hrR : r ≤ R) :
    |modeLSol2 α l r * ∫ t in (0 : ℝ)..r, t * g t * modeLSol1 α l t| ≤
      (((l : ℝ) / (1 + α) + 1) ^ 2 * K) * (12 * solW α r) := by
  have hα1 : 0 < 1 + α := by linarith
  have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl
  have h41 : (4 + 2 * α + (l : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hWnn : 0 ≤ solW α r := solW_nonneg α hr0.le
  by_cases hr1 : r ≤ 1
  · refine (sol2_term_0r_small_le hα hl hK hg hgs hr0 hr1 hrR).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have := mul_le_mul_of_nonneg_right h41 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hWnn)
    linarith
  · have hr1' : 1 ≤ r := (not_le.mp hr1).le; have hW := solW_large_bounds α hr1'
    have h01 : |∫ t in (0 : ℝ)..1, t * g t * modeLSol1 α l t| ≤
        (((l : ℝ) / (1 + α) + 1) * K) * 1 :=
      (sol1_integral_01 hα hl hK hg hgs (hr1'.trans hrR)).trans
        (mul_le_mul_of_nonneg_left h41 (by positivity))
    have h1r := sol1_integral_1r_log (γ := 1 + 2 * α) hα hl hK hg
      (fun t ht ht1 ↦ by simpa [show -(1 + 2 * α) = -1 - 2 * α by ring] using hgl t ht ht1)
      hr1' hrR
    refine abs_mul_sol_le (by positivity) hK (Real.rpow_nonneg hr0.le _)
      (abs_modeLSol2_le hα hl hr0)
      (abs_integral_split_le
        (intervalIntegrable_mul_modeLSol1 hα hl hg (left_mem_Icc.2 (hr0.le.trans hrR))
          ⟨zero_le_one, hr1'.trans hrR⟩)
        (intervalIntegrable_mul_modeLSol1 hα hl hg ⟨zero_le_one, hr1'.trans hrR⟩ ⟨hr0.le, hrR⟩)
        h01 h1r) ?_
    have hexp : -(l : ℝ) + max (0 : ℝ) (2 - (1 + 2 * α) + (l : ℝ)) ≤ max (0 : ℝ) (1 - 2 * α) := by
      rcases max_cases (0 : ℝ) (2 - (1 + 2 * α) + (l : ℝ)) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
      · linarith [le_max_left (0 : ℝ) (1 - 2 * α)]
      · linarith [le_max_right (0 : ℝ) (1 - 2 * α)]
    have h2 : r ^ (-(l : ℝ) + max (0 : ℝ) (2 - (1 + 2 * α) + (l : ℝ))) * Real.log (2 + r) ≤
        4 * solW α r :=
      (mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le hr1' hexp).trans
        (Real.rpow_le_rpow hr0.le (by linarith : r ≤ 1 + r)
          (le_max_left 0 (1 - 2 * α)))) (Real.log_nonneg (by linarith))).trans hW.2.1
    rw [mul_add, mul_one, ← mul_assoc (r ^ (-(l : ℝ))), ← Real.rpow_add hr0]
    linarith [Real.rpow_le_one_of_one_le_of_nonpos hr1' (by linarith : -(l : ℝ) ≤ 0), hW.1]

private lemma sol1_term_tail_large_r_le {α R K : ℝ} (hα : -1 < α) {l : ℕ} (hl : 1 ≤ l)
    (hq : 0 < (l : ℝ) + 2 * α - 1) (hK : 0 ≤ K) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 R))
    (hgl : ∀ t ∈ Ioc 0 R, 1 ≤ t → |g t| ≤ K * t ^ (-1 - 2 * α))
    {r : ℝ} (hr1' : 1 ≤ r) (hrR : r ≤ R) :
    |modeLSol1 α l r * ∫ t in r..R, t * g t * modeLSol2 α l t| ≤
      (((l : ℝ) / (1 + α) + 1) ^ 2 * K) * (((l : ℝ) + 2 * α - 1)⁻¹ * (8 * solW α r)) := by
  have hα1 : 0 < 1 + α := by linarith
  have hr0 : 0 < r := zero_lt_one.trans_le hr1'
  have hb := sol2_integral_tail (γ := 1 + 2 * α) hα hl hK (by linarith) hg
    (fun t ht ht1 ↦ by simpa [show -(1 + 2 * α) = -1 - 2 * α by ring] using hgl t ht ht1)
    hr1' hrR
  refine abs_mul_sol_le (by positivity) hK (pow_nonneg hr0.le l) (abs_modeLSol1_le hα hl hr0.le)
    hb ?_
  rw [show (l : ℝ) + (1 + 2 * α) - 2 = (l : ℝ) + 2 * α - 1 by ring,
    show r ^ l * (((l : ℝ) + 2 * α - 1)⁻¹ * r ^ (2 - (1 + 2 * α) - (l : ℝ))) =
      ((l : ℝ) + 2 * α - 1)⁻¹ * (r ^ l * r ^ (2 - (1 + 2 * α) - (l : ℝ))) by ring,
    ← Real.rpow_natCast, ← Real.rpow_add hr0,
    show (l : ℝ) + (2 - (1 + 2 * α) - (l : ℝ)) = 1 - 2 * α by ring]
  exact mul_le_mul_of_nonneg_left (solW_large_bounds α hr1').2.2 (inv_nonneg.mpr hq.le)

private lemma sol1_term_tail_small_pos_le {α R K : ℝ} (hα : -1 < α) {l : ℕ} (hl : 1 ≤ l)
    (hq : 0 < (l : ℝ) + 2 * α - 1) (hK : 0 ≤ K) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 R))
    (hgs : ∀ t ∈ Ioc 0 (min 1 R), |g t| ≤ K * t ^ (2 + 2 * α))
    (hgl : ∀ t ∈ Ioc 0 R, 1 ≤ t → |g t| ≤ K * t ^ (-1 - 2 * α))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hrR : r ≤ R) :
    |modeLSol1 α l r * ∫ t in r..R, t * g t * modeLSol2 α l t| ≤
      (((l : ℝ) / (1 + α) + 1) ^ 2 * K) * ((8 + 8 * ((l : ℝ) + 2 * α - 1)⁻¹) * solW α r) := by
  have hα1 : 0 < 1 + α := by linarith
  let c₀ : ℝ := min 1 R; have hc₀0 : 0 < c₀ := lt_min zero_lt_one (hr0.trans_le hrR)
  refine abs_mul_sol_le (by positivity) hK (pow_nonneg hr0.le l) (abs_modeLSol1_le hα hl hr0.le)
    (abs_integral_split_le
      (intervalIntegrable_mul_modeLSol2_pos hα l hg ⟨hr0, hrR⟩ ⟨hc₀0, min_le_right 1 R⟩)
      (intervalIntegrable_mul_modeLSol2_pos hα l hg ⟨hc₀0, min_le_right 1 R⟩
        ⟨hr0.trans_le hrR, le_rfl⟩)
      (sol2_integral_r_mid_pos hα hl hK hg hgs hr0 hr1 hrR)
      (sol2_integral_up hα hl hK hq hg hgl)) ?_
  have hrp : r ^ l * r ^ (1 - (l : ℝ)) = r := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr0,
      show (l : ℝ) + (1 - (l : ℝ)) = 1 by ring, Real.rpow_one]
  have hrl : r ^ l ≤ r := by simpa using pow_le_pow_of_le_one hr0.le hr1 hl
  rw [mul_add, hrp]
  have h1 := mul_le_mul_of_nonneg_right hrl (inv_nonneg.mpr hq.le)
  have h2 := mul_le_mul_of_nonneg_left (le_eight_mul_solW_small α hr0.le hr1)
    (show 0 ≤ 1 + ((l : ℝ) + 2 * α - 1)⁻¹ by positivity)
  linarith

private lemma sol2_term_0r_large_le {α R K : ℝ} (hα : -1 < α) {l : ℕ} (hl : 1 ≤ l)
    (hl_pos : 0 < (l : ℝ) - 2 * α + 1) (hK : 0 ≤ K) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 R))
    (hgs : ∀ t ∈ Ioc 0 (min 1 R), |g t| ≤ K * t ^ (2 + 2 * α))
    (hgl : ∀ t ∈ Ioc 0 R, 1 ≤ t → |g t| ≤ K * t ^ (-1 - 2 * α))
    {r : ℝ} (hr1' : 1 ≤ r) (hrR : r ≤ R) :
    |modeLSol2 α l r * ∫ t in (0 : ℝ)..r, t * g t * modeLSol1 α l t| ≤
      (((l : ℝ) / (1 + α) + 1) ^ 2 * K) *
        ((8 * (4 + 2 * α + (l : ℝ))⁻¹ + 8 * ((l : ℝ) - 2 * α + 1)⁻¹) * solW α r) := by
  have hα1 : 0 < 1 + α := by linarith
  have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl
  have hr0 : 0 < r := zero_lt_one.trans_le hr1'; have hW := solW_large_bounds α hr1'
  have h1r : |∫ t in (1 : ℝ)..r, t * g t * modeLSol1 α l t| ≤
      (((l : ℝ) / (1 + α) + 1) * K) * (((l : ℝ) - 2 * α + 1)⁻¹ * r ^ ((l : ℝ) - 2 * α + 1)) :=
    (abs_integral_rpow_pos_le (((l : ℝ) / (1 + α) + 1) * K) ((l : ℝ) - 2 * α)
      (by positivity) (by linarith) zero_le_one hr1'
      (intervalIntegrable_mul_modeLSol1 hα hl hg ⟨zero_le_one, hr1'.trans hrR⟩ ⟨hr0.le, hrR⟩)
      fun t ht ↦ (abs_mul_sol1_rpow_le hα hl hK (zero_lt_one.trans ht.1)
        (hgl t ⟨zero_lt_one.trans ht.1, ht.2.trans hrR⟩ ht.1.le)).trans_eq
        (by congr 2; ring)).trans_eq (by ring_nf)
  refine abs_mul_sol_le (by positivity) hK (Real.rpow_nonneg hr0.le _) (abs_modeLSol2_le hα hl hr0)
    (abs_integral_split_le (intervalIntegrable_mul_modeLSol1 hα hl hg
        (left_mem_Icc.2 (hr0.le.trans hrR)) ⟨zero_le_one, hr1'.trans hrR⟩)
      (intervalIntegrable_mul_modeLSol1 hα hl hg ⟨zero_le_one, hr1'.trans hrR⟩ ⟨hr0.le, hrR⟩)
      (sol1_integral_01 hα hl hK hg hgs (hr1'.trans hrR)) h1r) ?_
  rw [mul_add, show r ^ (-(l : ℝ)) * (((l : ℝ) - 2 * α + 1)⁻¹ * r ^ ((l : ℝ) - 2 * α + 1)) =
    ((l : ℝ) - 2 * α + 1)⁻¹ * (r ^ (-(l : ℝ)) * r ^ ((l : ℝ) - 2 * α + 1)) by ring,
    ← Real.rpow_add hr0, show -(l : ℝ) + ((l : ℝ) - 2 * α + 1) = 1 - 2 * α by ring]
  have h1 := mul_le_mul_of_nonneg_right ((Real.rpow_le_one_of_one_le_of_nonpos hr1'
    (by linarith : -(l : ℝ) ≤ 0)).trans hW.1) (inv_nonneg.mpr (by linarith : 0 ≤ 4 + 2 * α + l))
  have h2 := mul_le_mul_of_nonneg_left hW.2.2 (inv_nonneg.mpr hl_pos.le)
  linarith

private def modeLFixedCoeff (α : ℝ) (l : ℕ) : ℝ :=
  |(modeLWronskianConst α l)⁻¹| * ((l : ℝ) / (1 + α) + 1) ^ 2 * (2 : ℝ) ^ (max (-3 - 4 * α) 0) *
    (12 + if 1 - 2 * α < (l : ℝ) then 8 + 8 * ((l : ℝ) + 2 * α - 1)⁻¹
      else 8 * (4 + 2 * α - (l : ℝ))⁻¹ + 4)

private lemma abs_modeLGreen_le_fixed {α R M : ℝ} (hα : -1 < α) {l : ℕ} (hl : 1 ≤ l)
    (hM0 : 0 ≤ M) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 R))
    (hg_bd : ∀ t ∈ Icc 0 R, |g t| ≤ M * (t ^ (2 + 2 * α) * (1 + t) ^ (-3 - 4 * α)))
    {r : ℝ} (hr : r ∈ Icc 0 R) :
    |modeLGreen α l R g r| ≤ modeLFixedCoeff α l * M * solW α r := by
  rcases hr.1.eq_or_lt with rfl | hr0
  · simp [solW]
  have hα1 : 0 < 1 + α := by linarith
  have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.mpr hl
  have hrR : r ≤ R := hr.2; have hR0 : 0 ≤ R := hr0.le.trans hrR
  set A : ℝ := (l : ℝ) / (1 + α) + 1; set K : ℝ := (2 : ℝ) ^ max (-3 - 4 * α) 0 * M
  have hA : 0 < A := by positivity
  have hK : 0 ≤ K := by positivity
  obtain ⟨hgs, hgl⟩ := rhsWeight_split α hM0 hg_bd
  have ht2 := sol2_term_0r_fixed_le hα hl hK hg hgs hgl hr0 hrR
  rw [modeLGreen_def]; simp only [modeLFixedCoeff, not_le.mpr hr0, ↓reduceIte]
  split_ifs with hreg
  · have hq : 0 < (l : ℝ) + 2 * α - 1 := by linarith
    have ht1 : |modeLSol1 α l r * ∫ t in r..R, t * g t * modeLSol2 α l t| ≤
        (A ^ 2 * K) * ((8 + 8 * ((l : ℝ) + 2 * α - 1)⁻¹) * solW α r) := by
      by_cases hr1 : r ≤ 1
      · exact sol1_term_tail_small_pos_le hα hl hq hK hg hgs hgl hr0 hr1 hrR
      · refine (sol1_term_tail_large_r_le hα hl hq hK hg hgl (not_le.mp hr1).le hrR).trans
          (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have : 0 ≤ 8 * solW α r := mul_nonneg (by norm_num) (solW_nonneg α hr0.le)
        linarith
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ht1 ht2))
      (abs_nonneg _)).trans_eq (by dsimp [A, K]; ring)
  · have hle : (l : ℝ) ≤ 1 - 2 * α := not_lt.mp hreg
    have hl2 : (l : ℝ) ≤ 2 := le_two_of_le_one_sub_two_mul hα hle
    have hexp : 0 < 4 + 2 * α - (l : ℝ) := by linarith
    have h0b : ∀ b : ℝ, 0 < b → b ≤ 1 → b ≤ R →
        |∫ t in (0 : ℝ)..b, t * g t * modeLSol2 α l t| ≤
          (A * K) * ((4 + 2 * α - (l : ℝ))⁻¹ * b ^ (4 + 2 * α - (l : ℝ))) :=
      fun b hb0 hb1 hbR ↦ (abs_integral_rpow_pos_le (A * K) (3 + 2 * α - (l : ℝ)) (by positivity)
        (by linarith) le_rfl hb0.le (intervalIntegrable_mul_modeLSol2_zero hα hl hle hg hg_bd
          (left_mem_Icc.2 hR0) ⟨hb0.le, hbR⟩)
        fun t ht ↦ (abs_mul_sol2_rpow_le hα hl hK ht.1 (hgs t ⟨ht.1, le_min (ht.2.trans hb1)
          (ht.2.trans hbR)⟩)).trans_eq (by congr 2; ring)).trans_eq
        (by rw [show 3 + 2 * α - (l : ℝ) + 1 = 4 + 2 * α - (l : ℝ) by ring])
    have ht1 : |-modeLSol1 α l r * ∫ t in (0 : ℝ)..r, t * g t * modeLSol2 α l t| ≤
        (A ^ 2 * K) * ((8 * (4 + 2 * α - (l : ℝ))⁻¹ + 4) * solW α r) := by
      rw [neg_mul, abs_neg]
      by_cases hr1 : r ≤ 1
      · refine abs_mul_sol_le hA.le hK (pow_nonneg hr0.le l) (abs_modeLSol1_le hα hl hr0.le)
          (h0b r hr0 hr1 hrR) ?_
        rw [show r ^ l * ((4 + 2 * α - (l : ℝ))⁻¹ * r ^ (4 + 2 * α - (l : ℝ))) =
          (4 + 2 * α - (l : ℝ))⁻¹ * (r ^ l * r ^ (4 + 2 * α - (l : ℝ))) by ring,
          ← Real.rpow_natCast, ← Real.rpow_add hr0,
          show (l : ℝ) + (4 + 2 * α - (l : ℝ)) = 4 + 2 * α by ring]
        have h1 := mul_le_mul_of_nonneg_left
          ((rpow_four_add_two_mul_le hα hr0 hr1).trans (le_eight_mul_solW_small α hr0.le hr1))
          (inv_nonneg.mpr hexp.le)
        have h0 : 0 ≤ 4 * solW α r := mul_nonneg (by norm_num) (solW_nonneg α hr0.le)
        linarith
      · have hr1' : 1 ≤ r := (not_le.mp hr1).le; have hW := solW_large_bounds α hr1'
        have h01 : |∫ t in (0 : ℝ)..1, t * g t * modeLSol2 α l t| ≤
            (A * K) * (4 + 2 * α - (l : ℝ))⁻¹ := by
          have hb := h0b 1 zero_lt_one le_rfl (hr1'.trans hrR); rwa [Real.one_rpow, mul_one] at hb
        have h1r : |∫ t in (1 : ℝ)..r, t * g t * modeLSol2 α l t| ≤
            (A * K) * (r ^ (1 - 2 * α - (l : ℝ)) * Real.log (2 + r)) := by
          refine (abs_integral_1r_inv_le ((A * K) * r ^ (1 - 2 * α - (l : ℝ))) (by positivity)
            hr1' (intervalIntegrable_mul_modeLSol2_zero hα hl hle hg hg_bd
              ⟨zero_le_one, hr1'.trans hrR⟩ hr) fun t ht ↦ ?_).trans_eq (by ring)
          have ht0 : 0 < t := zero_lt_one.trans ht.1
          have hexp_t : t ^ (1 + (-1 - 2 * α) - (l : ℝ)) =
              t ^ (1 - 2 * α - (l : ℝ)) * t ^ (-1 : ℝ) := by
            rw [← Real.rpow_add ht0]; congr 1; ring
          refine (abs_mul_sol2_rpow_le hα hl hK ht0 (hgl t ⟨ht0, ht.2.trans hrR⟩ ht.1.le)).trans ?_
          rw [hexp_t, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow ht0.le ht.2 (by linarith)) (by positivity))
            (Real.rpow_nonneg ht0.le _)
        refine abs_mul_sol_le hA.le hK (pow_nonneg hr0.le l) (abs_modeLSol1_le hα hl hr0.le)
          (abs_integral_split_le (intervalIntegrable_mul_modeLSol2_zero hα hl hle hg hg_bd
              (left_mem_Icc.2 hR0) ⟨zero_le_one, hr1'.trans hrR⟩)
            (intervalIntegrable_mul_modeLSol2_zero hα hl hle hg hg_bd
              ⟨zero_le_one, hr1'.trans hrR⟩ hr) h01 h1r) ?_
        have hrl_le : r ^ l ≤ r ^ (1 - 2 * α) := by
          rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hr1' hle
        rw [mul_add, ← mul_assoc (r ^ l), ← Real.rpow_natCast r l, ← Real.rpow_add hr0,
          show (l : ℝ) + (1 - 2 * α - (l : ℝ)) = 1 - 2 * α by ring, Real.rpow_natCast]
        have h1 := mul_le_mul_of_nonneg_right (hrl_le.trans hW.2.2) (inv_nonneg.mpr hexp.le)
        have hlog : r ^ (1 - 2 * α) * Real.log (2 + r) ≤ 4 * solW α r :=
          (mul_le_mul_of_nonneg_right (rpow_le_rpow_max_zero hr1' (by linarith : r ≤ 1 + r))
            (Real.log_nonneg (by linarith))).trans hW.2.1
        linarith
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ht1 ht2))
      (abs_nonneg _)).trans_eq (by dsimp [A, K]; ring)

private lemma wronskian_ratio_large {α : ℝ} (hα : -1 < α) {l : ℕ} (hl : 1 ≤ l)
    (hl_ge : 4 * (1 + |α|) + 10 ≤ (l : ℝ)) :
    |(modeLWronskianConst α l)⁻¹| * ((l : ℝ) / (1 + α) + 1) ^ 2 ≤ 2 / (l : ℝ) := by
  have hα1 : 0 < 1 + α := by linarith
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hα_abs := le_abs_self α; set a : ℝ := (l : ℝ) / (1 + α)
  have ha2 : 2 ≤ a := by rw [le_div_iff₀ hα1]; linarith
  have ha2_pos : 0 < a ^ 2 - 1 := by nlinarith
  have hW_pos : 0 < 2 * (l : ℝ) * (a ^ 2 - 1) := by positivity
  have hW_abs : |modeLWronskianConst α l| = 2 * (l : ℝ) * (a ^ 2 - 1) := by
    rw [modeLWronskianConst_def, show (l : ℝ) / (1 + α) = a from rfl, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * (l : ℝ)), abs_of_neg (by linarith : 1 - a ^ 2 < 0)]
    ring
  rw [abs_inv, hW_abs, show (l : ℝ) / (1 + α) + 1 = a + 1 from rfl, inv_mul_eq_div,
    div_le_div_iff₀ hW_pos hl_pos]
  have hsq : (a + 1) ^ 2 ≤ 4 * (a ^ 2 - 1) := by nlinarith
  nlinarith

private lemma abs_modeLGreen_le_large {α R M : ℝ} (hα : -1 < α) {l : ℕ} (hl : 1 ≤ l)
    (hl_ge : 4 * (1 + |α|) + 10 ≤ (l : ℝ)) (hM0 : 0 ≤ M) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 R))
    (hg_bd : ∀ t ∈ Icc 0 R, |g t| ≤ M * (t ^ (2 + 2 * α) * (1 + t) ^ (-3 - 4 * α)))
    {r : ℝ} (hr : r ∈ Icc 0 R) :
    |modeLGreen α l R g r| ≤
      (112 * (2 : ℝ) ^ (max (-3 - 4 * α) 0)) / (l : ℝ) ^ 2 * M * solW α r := by
  rcases hr.1.eq_or_lt with rfl | hr0
  · simp [solW]
  have hα1 : 0 < 1 + α := by linarith
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hα_abs := le_abs_self α; have hα_nabs := neg_abs_le α
  have hrR : r ≤ R := hr.2; have hreg : 1 - 2 * α < (l : ℝ) := by linarith
  set A : ℝ := (l : ℝ) / (1 + α) + 1; set B : ℝ := (2 : ℝ) ^ max (-3 - 4 * α) 0
  set K : ℝ := B * M
  have hA : 0 < A := by positivity
  have hB : 0 < B := Real.rpow_pos_of_pos two_pos _
  have hK : 0 ≤ K := by positivity
  have hWnn : 0 ≤ solW α r := solW_nonneg α hr0.le
  obtain ⟨hgs, hgl⟩ := rhsWeight_split α hM0 hg_bd
  have hi0 : (4 + 2 * α + (l : ℝ))⁻¹ ≤ (l : ℝ)⁻¹ := inv_anti₀ hl_pos (by linarith)
  have hi1 := inv_le_two_inv (by linarith : 0 < (l : ℝ) - 2 * α + 1) hl_pos (by linarith)
  have hi2 := inv_le_two_inv (by linarith : 0 < (l : ℝ) - 4 - 2 * α) hl_pos (by linarith)
  have hi3 := inv_le_two_inv (by linarith : 0 < (l : ℝ) + 2 * α - 1) hl_pos (by linarith)
  have hmain : |(modeLSol1 α l r * ∫ t in r..R, t * g t * modeLSol2 α l t) +
      modeLSol2 α l r * ∫ t in (0 : ℝ)..r, t * g t * modeLSol1 α l t| ≤
      (A ^ 2 * K) * (56 * (l : ℝ)⁻¹ * solW α r) := by
    by_cases hr1 : r ≤ 1
    · let c₀ : ℝ := min 1 R; have hc₀0 : 0 < c₀ := lt_min zero_lt_one (hr0.trans_le hrR)
      have ht2 : |modeLSol2 α l r * ∫ t in (0 : ℝ)..r, t * g t * modeLSol1 α l t| ≤
          (A ^ 2 * K) * (8 * (l : ℝ)⁻¹ * solW α r) :=
        (sol2_term_0r_small_le hα hl hK hg hgs hr0 hr1 hrR).trans (mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi0 (by norm_num)) hWnn).trans_eq
            (by ring)) (by positivity))
      have h_mid := (sol2_integral_r_mid_neg hα hl (by linarith) hK hg hgs hr0 hr1 hrR).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi2
          (Real.rpow_nonneg hr0.le _)) (mul_nonneg hA.le hK))
      have h_up := (sol2_integral_up hα hl hK (by linarith) hg hgl).trans
        (mul_le_mul_of_nonneg_left hi3 (mul_nonneg hA.le hK))
      have ht1 : |modeLSol1 α l r * ∫ t in r..R, t * g t * modeLSol2 α l t| ≤
          (A ^ 2 * K) * (32 * ((l : ℝ)⁻¹ * solW α r)) := by
        refine abs_mul_sol_le hA.le hK (pow_nonneg hr0.le l) (abs_modeLSol1_le hα hl hr0.le)
          (abs_integral_split_le
            (intervalIntegrable_mul_modeLSol2_pos hα l hg ⟨hr0, hrR⟩ ⟨hc₀0, min_le_right 1 R⟩)
            (intervalIntegrable_mul_modeLSol2_pos hα l hg ⟨hc₀0, min_le_right 1 R⟩
              ⟨hr0.trans_le hrR, le_rfl⟩) h_mid h_up) ?_
        have hrl : r ^ l ≤ r := by simpa using pow_le_pow_of_le_one hr0.le hr1 hl
        rw [mul_add, show r ^ l * (2 * (l : ℝ)⁻¹ * r ^ (4 + 2 * α - (l : ℝ))) =
          (2 * (l : ℝ)⁻¹) * (r ^ (l : ℝ) * r ^ (4 + 2 * α - (l : ℝ))) by
          rw [Real.rpow_natCast]; ring,
          ← Real.rpow_add hr0, show (l : ℝ) + (4 + 2 * α - (l : ℝ)) = 4 + 2 * α by ring]
        have h1 := mul_le_mul_of_nonneg_left (rpow_four_add_two_mul_le hα hr0 hr1)
          (show 0 ≤ 2 * (l : ℝ)⁻¹ by positivity)
        have h2 := mul_le_mul_of_nonneg_right hrl (show 0 ≤ 2 * (l : ℝ)⁻¹ by positivity)
        have h3 := mul_le_mul_of_nonneg_left (le_eight_mul_solW_small α hr0.le hr1)
          (inv_nonneg.mpr hl_pos.le)
        linarith
      refine (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans ?_)
      have h0 : 0 ≤ (A ^ 2 * K) * (16 * ((l : ℝ)⁻¹ * solW α r)) := by positivity
      linarith
    · have hr1' : 1 ≤ r := (not_le.mp hr1).le
      have h1 := sol1_term_tail_large_r_le hα hl (by linarith) hK hg hgl hr1' hrR
      have h2 := sol2_term_0r_large_le hα hl (by linarith) hK hg hgs hgl hr1' hrR
      have h1' : ((l : ℝ) + 2 * α - 1)⁻¹ * (8 * solW α r) ≤ 16 * (l : ℝ)⁻¹ * solW α r :=
        (mul_le_mul_of_nonneg_right hi3 (mul_nonneg (by norm_num) hWnn)).trans_eq (by ring)
      have h2' : (8 * (4 + 2 * α + (l : ℝ))⁻¹ + 8 * ((l : ℝ) - 2 * α + 1)⁻¹) * solW α r ≤
          24 * (l : ℝ)⁻¹ * solW α r := by
        have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi0
          (by norm_num : (0 : ℝ) ≤ 8)) hWnn
        have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi1
          (by norm_num : (0 : ℝ) ≤ 8)) hWnn
        linarith
      have h0 : 0 ≤ 16 * ((l : ℝ)⁻¹ * solW α r) := by positivity
      refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [modeLGreen_def]; simp only [not_le.mpr hr0, hreg, ↓reduceIte]; rw [abs_mul]
  calc |(modeLWronskianConst α l)⁻¹| *
        |(modeLSol1 α l r * ∫ t in r..R, t * g t * modeLSol2 α l t) +
          modeLSol2 α l r * ∫ t in (0 : ℝ)..r, t * g t * modeLSol1 α l t|
      ≤ |(modeLWronskianConst α l)⁻¹| * ((A ^ 2 * K) * (56 * (l : ℝ)⁻¹ * solW α r)) :=
        mul_le_mul_of_nonneg_left hmain (abs_nonneg _)
    _ = (|(modeLWronskianConst α l)⁻¹| * A ^ 2) * (K * (56 * (l : ℝ)⁻¹) * solW α r) := by ring
    _ ≤ (2 / (l : ℝ)) * (K * (56 * (l : ℝ)⁻¹) * solW α r) :=
        mul_le_mul_of_nonneg_right (wronskian_ratio_large hα hl hl_ge) (by positivity)
    _ = (112 * B) / (l : ℝ) ^ 2 * M * solW α r := by dsimp [K]; field_simp [hl_pos.ne']; ring

/-- Uniform `O(M / l ^ 2)` radial decay estimate for `modeLGreen α l R g` across all `1 ≤ l` and
`0 < R` in the non-quantized regime `-1 < α`, `α ∉ ℕ`. -/
theorem exists_modeLGreen_bound {α : ℝ} (hα : -1 < α) (hα_nat : ∀ n : ℕ, α ≠ (n : ℝ)) :
    ∃ C > 0, ∀ l : ℕ, 1 ≤ l → ∀ R : ℝ, 0 < R → ∀ M : ℝ, 0 ≤ M → ∀ g : ℝ → ℝ,
      ContinuousOn g (Icc 0 R) →
      (∀ t ∈ Icc 0 R, |g t| ≤ M * (t ^ (2 + 2 * α) * (1 + t) ^ (-3 - 4 * α))) →
      ∀ r ∈ Icc 0 R,
        |modeLGreen α l R g r| ≤
          C / (l : ℝ) ^ 2 * M *
            (r * (1 + r) ^ (max (0 : ℝ) (1 - 2 * α) - 1) * (Real.log (2 + r)) ^ 2) := by
  set B : ℝ := (2 : ℝ) ^ (max (-3 - 4 * α) 0); have hB : 0 < B := Real.rpow_pos_of_pos two_pos _
  let L₀ : ℕ := Nat.ceil (4 * (1 + |α|) + 6) + 4
  have hW1 : 0 < |(modeLWronskianConst α 1)⁻¹| :=
    abs_pos.mpr (inv_ne_zero (modeLWronskianConst_ne_zero hα hα_nat le_rfl))
  set C_small : ℝ := ∑ k ∈ Finset.range L₀, (k : ℝ) ^ 2 * |modeLFixedCoeff α k|
  have hcs0 : 0 ≤ C_small := Finset.sum_nonneg fun _ _ ↦ by positivity
  set C : ℝ := |(modeLWronskianConst α 1)⁻¹| + 112 * B + C_small
  refine ⟨C, by positivity, fun l hl R _ M hM g hg hg_bd r hr ↦ ?_⟩
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  by_cases hlL : l < L₀
  · have hmem : (l : ℝ) ^ 2 * |modeLFixedCoeff α l| ≤ C_small :=
      Finset.single_le_sum (f := fun k : ℕ ↦ (k : ℝ) ^ 2 * |modeLFixedCoeff α k|)
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr hlL)
    have hcoeff : modeLFixedCoeff α l ≤ C / (l : ℝ) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hl_pos)]
      have h1 : (l : ℝ) ^ 2 * modeLFixedCoeff α l ≤ (l : ℝ) ^ 2 * |modeLFixedCoeff α l| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
      linarith
    exact (abs_modeLGreen_le_fixed hα hl hM hg hg_bd hr).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hM) (solW_nonneg α hr.1))
  · have hl_ge : 4 * (1 + |α|) + 10 ≤ (l : ℝ) := by
      have h1 : (L₀ : ℝ) ≤ l := Nat.cast_le.mpr (not_lt.mp hlL)
      have h2 : 4 * (1 + |α|) + 6 ≤ (Nat.ceil (4 * (1 + |α|) + 6) : ℝ) := Nat.le_ceil _
      dsimp [L₀] at h1; push_cast at h1; linarith
    have hcoeff : (112 * B) / (l : ℝ) ^ 2 ≤ C / (l : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact (abs_modeLGreen_le_large hα hl hl_ge hM hg hg_bd hr).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hM) (solW_nonneg α hr.1))

/-! ### Explicit Mode-2 Radial Profile `w₂` -/

/-- Right-hand side `r ^ (2 α) * exp(-2 log(1 + r ^ (2 + 2 α))) * (4 (1 + α)^2 g_1^2 + g_1 r)`
of the inhomogeneous mode-2 radial equation (`0` for `r ≤ 0`). -/
def w2Rhs (α r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else
    r ^ (2 * α) * Real.exp (-2 * Real.log (1 + r ^ (2 + 2 * α))) *
      (4 * (1 + α) ^ 2 * (g1Profile α r) ^ 2 + g1Profile α r * r)
/-- Definitional unfolding of `w2Rhs`. -/
theorem w2Rhs_def (α r : ℝ) :
    w2Rhs α r = if r ≤ 0 then 0 else
      r ^ (2 * α) * Real.exp (-2 * Real.log (1 + r ^ (2 + 2 * α))) *
        (4 * (1 + α) ^ 2 * (g1Profile α r) ^ 2 + g1Profile α r * r) := by rfl
@[simp] theorem w2Rhs_zero (α : ℝ) : w2Rhs α 0 = 0 := by simp [w2Rhs]
/-- Value of `w2Rhs α r` for `0 < r`. -/
theorem w2Rhs_of_pos {α r : ℝ} (hr : 0 < r) :
    w2Rhs α r = r ^ (2 * α) * Real.exp (-2 * Real.log (1 + r ^ (2 + 2 * α))) *
      (4 * (1 + α) ^ 2 * (g1Profile α r) ^ 2 + g1Profile α r * r) := by
  simp [w2Rhs, not_le.mpr hr]

private lemma w2Rhs_eq_on_nonneg {α r : ℝ} (hα : -1 < α) (hr : 0 ≤ r) :
    w2Rhs α r = r ^ (2 + 2 * α) * (1 + r ^ (2 + 2 * α))⁻¹ ^ 3 *
      (4 * (1 + α) ^ 2 * (-(4 * α * (1 + α))⁻¹) ^ 2 * (1 + r ^ (2 + 2 * α))⁻¹ +
        -(4 * α * (1 + α))⁻¹) := by
  rcases hr.eq_or_lt with rfl | hr0
  · simp [Real.zero_rpow (by linarith : 2 + 2 * α ≠ 0)]
  · rw [w2Rhs_of_pos hr0, exp_neg_two_log_one_add hr0.le, g1Profile,
      show (2 + 2 * α : ℝ) = 2 * α + 2 by ring, Real.rpow_add hr0, Real.rpow_two]
    ring

/-- Continuity of `w2Rhs α` on `[0, ∞)` for `-1 < α`. -/
theorem w2Rhs_continuousOn {α : ℝ} (hα : -1 < α) : ContinuousOn (w2Rhs α) (Ici 0) := by
  have h1p : ContinuousOn (fun r : ℝ ↦ (1 + r ^ (2 + 2 * α))⁻¹) (Ici 0) :=
    ContinuousOn.inv₀
      (ContinuousOn.add (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun r : ℝ ↦ r ^ (2 + 2 * α))
        continuousOn_const (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)))
      fun _ (hr : 0 ≤ _) ↦ by linarith [Real.rpow_nonneg hr (2 + 2 * α)]
  exact (((continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)).mul (h1p.pow 3)).mul
    ((continuousOn_const.mul h1p).add continuousOn_const)).congr
      fun _ hr ↦ w2Rhs_eq_on_nonneg hα hr

/-- Radial mode-2 profile `w₂` on `[0, R]` solving the inhomogeneous mode-2 ODE for `w2Rhs α`. -/
def w2Profile (α R r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else
    (modeLWronskianConst α 2)⁻¹ *
      ((modeLSol1 α 2 r * ∫ t in r..R, t * w2Rhs α t * modeLSol2 α 2 t) +
        modeLSol2 α 2 r * ∫ t in (0 : ℝ)..r, t * w2Rhs α t * modeLSol1 α 2 t)
/-- Definitional unfolding of `w2Profile`. -/
theorem w2Profile_def (α R r : ℝ) :
    w2Profile α R r = if r ≤ 0 then 0 else
      (modeLWronskianConst α 2)⁻¹ *
        ((modeLSol1 α 2 r * ∫ t in r..R, t * w2Rhs α t * modeLSol2 α 2 t) +
          modeLSol2 α 2 r * ∫ t in (0 : ℝ)..r, t * w2Rhs α t * modeLSol1 α 2 t) := by rfl
@[simp] theorem w2Profile_zero (α R : ℝ) : w2Profile α R 0 = 0 := by simp [w2Profile]
/-- When `-1 / 2 < α`, `w2Profile α R` coincides with `modeLGreen α 2 R (w2Rhs α)`. -/
theorem w2Profile_eq_modeLGreen_of_gt {α : ℝ} (hα : -1 / 2 < α) (R r : ℝ) :
    w2Profile α R r = modeLGreen α 2 R (w2Rhs α) r := by
  have hreg : 1 - 2 * α < ((2 : ℕ) : ℝ) := by push_cast; linarith
  by_cases hr : r ≤ 0 <;> simp only [w2Profile, modeLGreen_def, hr, hreg, ↓reduceIte]

private lemma modeLWronskianConst_two_ne_zero {α : ℝ} (hα : -1 < α) (hα1 : α ≠ 1) :
    modeLWronskianConst α 2 ≠ 0 := by
  have h1 : 0 < 1 + α := by linarith
  intro h0; rw [modeLWronskianConst_def, Nat.cast_two, mul_eq_zero] at h0
  rcases h0 with h4 | hsq
  · norm_num at h4
  · have hpos : 0 < (2 : ℝ) / (1 + α) := by positivity
    have heq : (2 : ℝ) = 1 + α := (div_eq_one_iff_eq h1.ne').mp (by nlinarith)
    exact hα1 (by linarith)

/-- On `(0, R)`, `w2Profile α R` is `C²` and solves the inhomogeneous mode-2 radial ODE
`w₂'' + r⁻¹ w₂' + (V_α - 4 r⁻²) w₂ = w2Rhs α` for `-1 < α` and `α ≠ 1`. -/
theorem w2Profile_ode {α R r : ℝ} (hα : -1 < α) (hα1 : α ≠ 1) (hr : r ∈ Ioo 0 R) :
    ContDiffAt ℝ 2 (w2Profile α R) r ∧
      deriv (deriv (w2Profile α R)) r + r⁻¹ * deriv (w2Profile α R) r +
        (8 * (1 + α) ^ 2 * r ^ (2 * α) * Real.exp (-2 * Real.log (1 + r ^ (2 + 2 * α))) -
          4 * r⁻¹ ^ 2) * w2Profile α R r = w2Rhs α r := by
  have hc2 : ContinuousOn (fun t ↦ t * w2Rhs α t * modeLSol2 α 2 t) (Ioo 0 R) :=
    (continuousOn_id.mul ((w2Rhs_continuousOn hα).mono fun _ (ht : _ ∈ Ioo 0 R) ↦ ht.1.le)).mul
      ((fun x hx ↦ ((modeLSol2_ode hα (l := 2) (by norm_num)
        hx.1).1.continuousAt.continuousWithinAt)) : ContinuousOn (modeLSol2 α 2) (Ioo 0 R))
  have h := green_modeL_ode (l := 2) (hf := w2Profile α R) hα (by norm_num)
    (modeLWronskianConst_two_ne_zero hα hα1) ((w2Rhs_continuousOn hα).mono fun _ ht ↦ ht.1)
    (fun x hx ↦ intervalIntegral.integral_hasDerivAt_left
      (intervalIntegrable_mul_modeLSol2_pos hα 2 ((w2Rhs_continuousOn hα).mono fun _ ht ↦ ht.1)
        ⟨hx.1, hx.2.le⟩ ⟨hx.1.trans hx.2, le_rfl⟩)
      (hc2.stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hc2.continuousAt (isOpen_Ioo.mem_nhds hx)))
    (fun x hx ↦ by simp only [w2Profile, not_le.mpr hx.1, ↓reduceIte]) hr
  exact ⟨h.1, by convert h.2 using 4; norm_num⟩

private lemma w2Rhs_pointwise_bounds {α : ℝ} (hα : -1 < α) :
    ∃ Kw > 0, (∀ t : ℝ, 0 ≤ t → |w2Rhs α t| ≤ Kw * t ^ (2 + 2 * α)) ∧
      ∀ t : ℝ, 0 < t → |w2Rhs α t| ≤ Kw * t ^ (-4 - 4 * α) := by
  set c₁ : ℝ := -(4 * α * (1 + α))⁻¹; set Kw : ℝ := 4 * (1 + α) ^ 2 * c₁ ^ 2 + |c₁| + 1
  have hin : ∀ t : ℝ, 0 ≤ t → |4 * (1 + α) ^ 2 * c₁ ^ 2 * (1 + t ^ (2 + 2 * α))⁻¹ + c₁| ≤ Kw :=
    fun t ht ↦ by
      have hD1 : 1 ≤ 1 + t ^ (2 + 2 * α) := by linarith [Real.rpow_nonneg ht (2 + 2 * α)]
      have h1 := (abs_add_le (4 * (1 + α) ^ 2 * c₁ ^ 2 * (1 + t ^ (2 + 2 * α))⁻¹) c₁).trans_eq
        (by rw [abs_of_nonneg (by positivity)])
      have h2 := mul_le_of_le_one_right (show 0 ≤ 4 * (1 + α) ^ 2 * c₁ ^ 2 by positivity)
        (inv_le_one_of_one_le₀ hD1)
      linarith
  refine ⟨Kw, by positivity, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hD1 : 1 ≤ 1 + t ^ (2 + 2 * α) := by linarith [Real.rpow_nonneg ht (2 + 2 * α)]
    have hDi0 : 0 ≤ (1 + t ^ (2 + 2 * α))⁻¹ := inv_nonneg.mpr (by linarith)
    rw [w2Rhs_eq_on_nonneg hα ht, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht _),
      abs_of_nonneg (pow_nonneg hDi0 3)]
    exact (mul_le_mul (mul_le_of_le_one_right (Real.rpow_nonneg ht _)
      (pow_le_one₀ hDi0 (inv_le_one_of_one_le₀ hD1))) (hin t ht) (abs_nonneg _)
        (Real.rpow_nonneg ht _)).trans_eq (mul_comm _ _)
  · have hDi0 : 0 ≤ (1 + t ^ (2 + 2 * α))⁻¹ :=
      inv_nonneg.mpr (by linarith [Real.rpow_nonneg ht.le (2 + 2 * α)])
    have hDt : (1 + t ^ (2 + 2 * α))⁻¹ ≤ t ^ (-(2 + 2 * α)) := by
      rw [Real.rpow_neg ht.le]; exact inv_anti₀ (Real.rpow_pos_of_pos ht _) (by linarith)
    have hp3 : t ^ (2 + 2 * α) * (1 + t ^ (2 + 2 * α))⁻¹ ^ 3 ≤ t ^ (-4 - 4 * α) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hDi0 hDt 3) (Real.rpow_nonneg ht.le _)).trans_eq
        (by rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
            congr 1; push_cast; ring)
    rw [w2Rhs_eq_on_nonneg hα ht.le, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.le _),
      abs_of_nonneg (pow_nonneg hDi0 3)]
    exact (mul_le_mul hp3 (hin t ht.le) (abs_nonneg _)
      (Real.rpow_nonneg ht.le _)).trans_eq (mul_comm _ _)

/-- Sharp uniform radial bound on `w2Profile α R` for `-1 < α` and `α ≠ 1`. -/
theorem exists_w2Profile_bound {α : ℝ} (hα : -1 < α) (hα1 : α ≠ 1) :
    ∃ C > 0, ∀ R > 0, ∀ r ∈ Icc 0 R,
      |w2Profile α R r| ≤
        C * r ^ 2 * (1 + r) ^ (max (-2 : ℝ) (-4 - 4 * α)) * Real.log (2 + r) := by
  have hα_p : 0 < 1 + α := by linarith
  have h2α : 0 < 2 + 2 * α := by linarith
  have h4α : 0 < 4 + 4 * α := by linarith
  have h6α : 0 < 6 + 2 * α := by linarith
  obtain ⟨Kw, hKw, hw_s, hw_l⟩ := w2Rhs_pointwise_bounds hα
  set μ : ℝ := max (-2 : ℝ) (-4 - 4 * α)
  have hμ_neg : μ < 0 := max_lt (by norm_num) (by linarith)
  set cμ : ℝ := 2 * (2 : ℝ) ^ (-μ); set A : ℝ := ((2 : ℕ) : ℝ) / (1 + α) + 1
  set W : ℝ := |(modeLWronskianConst α 2)⁻¹|
  have hWp : 0 < W := abs_pos.mpr (inv_ne_zero (modeLWronskianConst_two_ne_zero hα hα1))
  set C₀ : ℝ := 8 * ((6 + 2 * α)⁻¹ + (2 + 2 * α)⁻¹ + (4 + 4 * α)⁻¹) +
    cμ * ((4 + 4 * α)⁻¹ + (6 + 2 * α)⁻¹ + 1)
  have hA : 0 < A := by positivity
  have hcμ : 0 < cμ := by positivity
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨W * (A ^ 2 * Kw) * C₀, by positivity, fun R hRp r hr ↦ ?_⟩
  rcases hr.1.eq_or_lt with rfl | hr0
  · simp
  set w2W : ℝ := r ^ 2 * (1 + r) ^ μ * Real.log (2 + r)
  have hw2W_nn : 0 ≤ w2W := mul_nonneg (mul_nonneg (sq_nonneg r)
    (Real.rpow_nonneg (by linarith) _)) (Real.log_nonneg (by linarith))
  have hrR : r ≤ R := hr.2; have hl2 : 1 ≤ (2 : ℕ) := by norm_num
  have hgw : ContinuousOn (w2Rhs α) (Icc 0 R) := (w2Rhs_continuousOn hα).mono fun _ ht ↦ ht.1
  have h0b : ∀ b : ℝ, 0 < b → b ≤ 1 → b ≤ R →
      |∫ t in (0 : ℝ)..b, t * w2Rhs α t * modeLSol1 α 2 t| ≤
        (A * Kw) * ((6 + 2 * α)⁻¹ * b ^ (6 + 2 * α)) := fun b hb0 hb1 hbR ↦ by
    have hb := sol1_integral_small (l := 2) hα hl2 hKw.le hgw (fun t ht ↦ hw_s t ht.1.le)
      hb0 hb1 hbR
    rwa [show 4 + 2 * α + ((2 : ℕ) : ℝ) = 6 + 2 * α by push_cast; ring] at hb
  have h_tail : ∀ a : ℝ, 1 ≤ a → a ≤ R →
      |∫ t in a..R, t * w2Rhs α t * modeLSol2 α 2 t| ≤
        (A * Kw) * ((4 + 4 * α)⁻¹ * a ^ (-4 - 4 * α)) := fun a ha1 haR ↦ by
    have hb := sol2_integral_tail (l := 2) (γ := 4 + 4 * α) hα hl2 hKw.le
      (by push_cast; linarith) hgw (fun t ht _ ↦ by
        simpa [show -(4 + 4 * α) = -4 - 4 * α by ring] using hw_l t ht.1) ha1 haR
    rwa [show ((2 : ℕ) : ℝ) + (4 + 4 * α) - 2 = 4 + 4 * α by push_cast; ring,
      show 2 - (4 + 4 * α) - ((2 : ℕ) : ℝ) = -4 - 4 * α by push_cast; ring] at hb
  simp only [w2Profile, not_le.mpr hr0, ↓reduceIte]; rw [abs_mul]
  suffices hmain : |(modeLSol1 α 2 r * ∫ t in r..R, t * w2Rhs α t * modeLSol2 α 2 t) +
      modeLSol2 α 2 r * ∫ t in (0 : ℝ)..r, t * w2Rhs α t * modeLSol1 α 2 t| ≤
      (A ^ 2 * Kw) * (C₀ * w2W) from
    (mul_le_mul_of_nonneg_left hmain hWp.le).trans_eq (by dsimp [w2W]; ring)
  by_cases hr1 : r ≤ 1
  · have hr2_le : r ^ 2 ≤ 8 * w2W := by
      have h1 : (1 / 4 : ℝ) ≤ (1 + r) ^ μ :=
        (by norm_num : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-2 : ℝ)).trans
          ((Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)).trans
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left (-2) (-4 - 4 * α))))
      have hlog := Real.one_half_le_log_two_add hr0.le
      have hprod : (1 / 8 : ℝ) ≤ (1 + r) ^ μ * Real.log (2 + r) := by nlinarith
      dsimp [w2W]; nlinarith [sq_nonneg r]
    let c₀ : ℝ := min 1 R; have hc₀0 : 0 < c₀ := lt_min zero_lt_one hRp
    have h_mid : |∫ t in r..c₀, t * w2Rhs α t * modeLSol2 α 2 t| ≤ (A * Kw) * (2 + 2 * α)⁻¹ := by
      have hrp := abs_integral_rpow_pos_le (A * Kw) (1 + 2 * α) (by positivity)
        (by linarith) hr0.le (le_min hr1 hrR)
        (intervalIntegrable_mul_modeLSol2_pos hα 2 hgw ⟨hr0, hrR⟩ ⟨hc₀0, min_le_right 1 R⟩)
        fun t ht ↦ (abs_mul_sol2_rpow_le hα hl2 hKw.le (hr0.trans ht.1)
          (hw_s t (hr0.trans ht.1).le)).trans_eq (by push_cast; congr 2; ring)
      rw [show 1 + 2 * α + 1 = 2 + 2 * α by ring] at hrp
      exact hrp.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one hc₀0.le (min_le_left 1 R) h2α.le)) (by positivity))
    have h_up : |∫ t in c₀..R, t * w2Rhs α t * modeLSol2 α 2 t| ≤ (A * Kw) * (4 + 4 * α)⁻¹ := by
      rcases le_or_gt R 1 with hR1 | hR1
      · rw [show c₀ = R from min_eq_right hR1, intervalIntegral.integral_same, abs_zero]; positivity
      · have hb := h_tail 1 le_rfl hR1.le
        rw [show c₀ = 1 from min_eq_left hR1.le]; rwa [Real.one_rpow, mul_one] at hb
    have ht1 : |modeLSol1 α 2 r * ∫ t in r..R, t * w2Rhs α t * modeLSol2 α 2 t| ≤
        (A ^ 2 * Kw) * (8 * ((2 + 2 * α)⁻¹ + (4 + 4 * α)⁻¹) * w2W) := by
      refine abs_mul_sol_le hA.le hKw.le (sq_nonneg r) (abs_modeLSol1_le hα hl2 hr0.le)
        (abs_integral_split_le
          (intervalIntegrable_mul_modeLSol2_pos hα 2 hgw ⟨hr0, hrR⟩ ⟨hc₀0, min_le_right 1 R⟩)
          (intervalIntegrable_mul_modeLSol2_pos hα 2 hgw ⟨hc₀0, min_le_right 1 R⟩ ⟨hRp, le_rfl⟩)
          h_mid h_up) ?_
      have := mul_le_mul_of_nonneg_right hr2_le
        (show 0 ≤ (2 + 2 * α)⁻¹ + (4 + 4 * α)⁻¹ by positivity)
      linarith
    have ht2 : |modeLSol2 α 2 r * ∫ t in (0 : ℝ)..r, t * w2Rhs α t * modeLSol1 α 2 t| ≤
        (A ^ 2 * Kw) * (8 * (6 + 2 * α)⁻¹ * w2W) := by
      refine abs_mul_sol_le hA.le hKw.le (Real.rpow_nonneg hr0.le _)
        (abs_modeLSol2_le hα hl2 hr0) (h0b r hr0 hr1 hrR) ?_
      have hrp : r ^ (-((2 : ℕ) : ℝ)) * r ^ (6 + 2 * α) ≤ r ^ 2 := by
        rw [← Real.rpow_add hr0, show -((2 : ℕ) : ℝ) + (6 + 2 * α) = 2 + (2 + 2 * α) by
          push_cast; ring, Real.rpow_add hr0, Real.rpow_two]
        exact mul_le_of_le_one_right (sq_nonneg r) (Real.rpow_le_one hr0.le hr1 h2α.le)
      rw [show r ^ (-((2 : ℕ) : ℝ)) * ((6 + 2 * α)⁻¹ * r ^ (6 + 2 * α)) =
        (6 + 2 * α)⁻¹ * (r ^ (-((2 : ℕ) : ℝ)) * r ^ (6 + 2 * α)) by ring]
      have := mul_le_mul_of_nonneg_left (hrp.trans hr2_le) (inv_nonneg.mpr h6α.le)
      linarith
    refine ((abs_add_le _ _).trans (add_le_add ht1 ht2)).trans ?_
    rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : 0 ≤ (cμ * ((4 + 4 * α)⁻¹ + (6 + 2 * α)⁻¹ + 1)) * w2W := by positivity
    dsimp [C₀]; linarith
  · have hr1' : 1 ≤ r := (not_le.mp hr1).le
    have h_mu_le : r ^ μ ≤ (2 : ℝ) ^ (-μ) * (1 + r) ^ μ := by
      have h1 : (2 * r) ^ μ ≤ (1 + r) ^ μ :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hμ_neg.le
      rw [Real.mul_rpow two_pos.le hr0.le] at h1; rw [Real.rpow_neg two_pos.le]
      exact (le_inv_mul_iff₀ (Real.rpow_pos_of_pos two_pos μ)).mpr h1
    have h_log_le0 : r ^ (2 + μ) * Real.log (2 + r) ≤ (2 : ℝ) ^ (-μ) * w2W := by
      rw [Real.rpow_add hr0, Real.rpow_two]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_mu_le (sq_nonneg r))
        (Real.log_nonneg (by linarith))).trans_eq (by dsimp [w2W]; ring)
    have h_log_le : r ^ (2 + μ) * Real.log (2 + r) ≤ cμ * w2W :=
      h_log_le0.trans ((le_mul_of_one_le_left
        (mul_nonneg (Real.rpow_nonneg two_pos.le _) hw2W_nn) one_le_two).trans_eq
          (by dsimp [cμ]; ring))
    have h_w2W_large : r ^ (2 + μ) ≤ cμ * w2W := by
      have hlog := Real.one_half_le_log_two_add hr0.le
      calc r ^ (2 + μ) ≤ r ^ (2 + μ) * (2 * Real.log (2 + r)) :=
            le_mul_of_one_le_right (Real.rpow_nonneg hr0.le _) (by linarith)
        _ = 2 * (r ^ (2 + μ) * Real.log (2 + r)) := by ring
        _ ≤ 2 * ((2 : ℝ) ^ (-μ) * w2W) := mul_le_mul_of_nonneg_left h_log_le0 two_pos.le
        _ = cμ * w2W := by dsimp [cμ]; ring
    have h_one_le : 1 ≤ cμ * w2W :=
      (Real.one_le_rpow hr1' (by linarith [le_max_left (-2 : ℝ) (-4 - 4 * α)])).trans h_w2W_large
    have h_decay_le : r ^ (-2 - 4 * α) ≤ cμ * w2W :=
      (Real.rpow_le_rpow_of_exponent_le hr1'
        (by linarith [le_max_right (-2 : ℝ) (-4 - 4 * α)])).trans h_w2W_large
    have ht1 : |modeLSol1 α 2 r * ∫ t in r..R, t * w2Rhs α t * modeLSol2 α 2 t| ≤
        (A ^ 2 * Kw) * (cμ * (4 + 4 * α)⁻¹ * w2W) := by
      refine abs_mul_sol_le hA.le hKw.le (sq_nonneg r) (abs_modeLSol1_le hα hl2 hr0.le)
        (h_tail r hr1' hrR) ?_
      rw [show r ^ 2 * ((4 + 4 * α)⁻¹ * r ^ (-4 - 4 * α)) =
        (4 + 4 * α)⁻¹ * (r ^ (2 : ℝ) * r ^ (-4 - 4 * α)) by rw [Real.rpow_two]; ring,
        ← Real.rpow_add hr0, show (2 : ℝ) + (-4 - 4 * α) = -2 - 4 * α by ring]
      exact (mul_le_mul_of_nonneg_left h_decay_le (inv_nonneg.mpr h4α.le)).trans_eq (by ring)
    have h01 : |∫ t in (0 : ℝ)..1, t * w2Rhs α t * modeLSol1 α 2 t| ≤ (A * Kw) * (6 + 2 * α)⁻¹ := by
      have hb := h0b 1 zero_lt_one le_rfl (hr1'.trans hrR); rwa [Real.one_rpow, mul_one] at hb
    have h1r : |∫ t in (1 : ℝ)..r, t * w2Rhs α t * modeLSol1 α 2 t| ≤
        (A * Kw) * (r ^ (max (0 : ℝ) (-4 * α)) * Real.log (2 + r)) := by
      have h := sol1_integral_1r_log (l := 2) (γ := 4 + 4 * α) hα hl2 hKw.le hgw
        (fun t ht _ ↦ by simpa [show -(4 + 4 * α) = -4 - 4 * α by ring] using hw_l t ht.1)
        hr1' hrR
      rwa [show 2 - (4 + 4 * α) + ((2 : ℕ) : ℝ) = -4 * α by push_cast; ring] at h
    have ht2 : |modeLSol2 α 2 r * ∫ t in (0 : ℝ)..r, t * w2Rhs α t * modeLSol1 α 2 t| ≤
        (A ^ 2 * Kw) * (cμ * ((6 + 2 * α)⁻¹ + 1) * w2W) := by
      refine abs_mul_sol_le hA.le hKw.le (Real.rpow_nonneg hr0.le _)
        (abs_modeLSol2_le hα hl2 hr0)
        (abs_integral_split_le
          (intervalIntegrable_mul_modeLSol1 hα hl2 hgw (left_mem_Icc.2 hRp.le)
            ⟨zero_le_one, hr1'.trans hrR⟩)
          (intervalIntegrable_mul_modeLSol1 hα hl2 hgw ⟨zero_le_one, hr1'.trans hrR⟩ hr)
          h01 h1r) ?_
      have hr_neg2 : r ^ (-((2 : ℕ) : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hr1' (by norm_num)
      have hexp_le : -((2 : ℕ) : ℝ) + max (0 : ℝ) (-4 * α) ≤ 2 + μ := by
        rcases max_cases (0 : ℝ) (-4 * α) with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
          (rw [h0]; push_cast; linarith [le_max_left (-2 : ℝ) (-4 - 4 * α),
            le_max_right (-2 : ℝ) (-4 - 4 * α)])
      rw [mul_add, ← mul_assoc (r ^ (-((2 : ℕ) : ℝ))), ← Real.rpow_add hr0]
      have h1 := mul_le_mul_of_nonneg_right (hr_neg2.trans h_one_le) (inv_nonneg.mpr h6α.le)
      have h2 := (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hr1' hexp_le)
        (Real.log_nonneg (by linarith))).trans h_log_le
      exact (add_le_add h1 h2).trans_eq (by ring)
    refine ((abs_add_le _ _).trans (add_le_add ht1 ht2)).trans ?_
    rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : 0 ≤ 8 * ((6 + 2 * α)⁻¹ + (2 + 2 * α)⁻¹ + (4 + 4 * α)⁻¹) * w2W := by positivity
    dsimp [C₀]; linarith

/-- Continuity of `w2Profile α R` on `[0, R]` for `-1 < α` and `α ≠ 1`. -/
theorem w2Profile_continuousOn {α R : ℝ} (hα : -1 < α) (hα1 : α ≠ 1) :
    ContinuousOn (w2Profile α R) (Icc 0 R) := by
  rcases lt_or_ge R 0 with hR | hR
  · simp [Icc_eq_empty_of_lt hR]
  rcases hR.eq_or_lt with rfl | hRp
  · intro r hr; rw [Icc_self] at hr ⊢; subst hr; exact continuousWithinAt_singleton
  obtain ⟨C, _, hC⟩ := exists_w2Profile_bound hα hα1
  intro r hr
  rcases hr.1.eq_or_lt with rfl | hr0
  · have hc1 : ContinuousOn (fun x : ℝ ↦ 1 + x) (Icc 0 R) := Continuous.continuousOn (by fun_prop)
    have hc2 : ContinuousOn (fun x : ℝ ↦ 2 + x) (Icc 0 R) := Continuous.continuousOn (by fun_prop)
    exact continuousWithinAt_zero_of_abs_le (w2Profile_zero α R) (by simp)
      (((continuousOn_const.mul (continuousOn_id.pow 2)).mul
        (hc1.rpow_const fun _ ht ↦ Or.inl (by linarith [ht.1]))).mul
        (hc2.log fun _ ht ↦ by linarith [ht.1]))
      (hC R hRp)
  · have hmem : Ioc 0 R ∈ 𝓝[Icc 0 R] r := by
      rw [show Ioc (0 : ℝ) R = Icc 0 R ∩ Ioi 0 by
        ext x; exact ⟨fun h ↦ ⟨⟨h.1.le, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩]
      exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hr0))
    exact (outerGreen_continuousWithinAt_pos (l := 2) hα (by norm_num)
      ((w2Rhs_continuousOn hα).mono fun _ ht ↦ ht.1)
      (fun y hy ↦ by simp only [w2Profile, not_le.mpr hy.1, ↓reduceIte])
      ⟨hr0, hr.2⟩).mono_of_mem_nhdsWithin hmem

end Papers.arxiv_2305_07264
