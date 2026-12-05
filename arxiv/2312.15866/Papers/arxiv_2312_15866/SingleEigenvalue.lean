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
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Sharp Decay Threshold for Single Embedded Eigenvalues of Canonical Dirac Operators

Formalizes the sharp $1 / (2x)$ decay threshold for single embedded eigenvalues of canonical
1D Dirac operators $L_{p,q}$ on $[0, \infty)$ under self-adjoint boundary conditions at $x = 0$.

## Main declarations

- `Papers.«arxiv-2312.15866».locallyIntegrableOn_Ici_of_memLp_Ioi`: $L^2(0, \infty)$ functions are
  locally integrable on $[0, \infty)$.
- `Papers.«arxiv-2312.15866».theorem_1_1`, `Papers.«arxiv-2312.15866».theorem_1_1_of_memLp`,
  and `Papers.«arxiv-2312.15866».theorem_1_1_real`: Absence of eigenvalues when
  $\limsup_{x \to \infty} x \sqrt{p(x)^2 + q(x)^2} < \frac{1}{2}$.
- `Papers.«arxiv-2312.15866».theorem_1_2_gt`: Existence of $C^\infty$ potentials realizing
  any eigenvalue $\lambda \in \mathbb{R}$ and boundary angle $\phi_0 \in [0, \pi)$ for
  $A > \frac{1}{2}$.
- `Papers.«arxiv-2312.15866».theorem_1_2_eq`: Existence of potentials realizing any eigenvalue
  $\lambda \in \mathbb{R}$ and boundary angle $\phi_0 \in [0, \pi)$ at the critical threshold
  $A = \frac{1}{2}$.
- `Papers.«arxiv-2312.15866».theorem_1_2`: Combined existence theorem for all $A \ge \frac{1}{2}$.

## Source correspondence

- Theorem `ne` (`\label{ne}`) and Theorem `ae` (`\label{ae}`) in Sections 1 and 2 of
  `arXiv:2312.15866`.
-/

public section

namespace Papers.arxiv_2312_15866

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-- Every function in $L^2(0, \infty)$ is locally integrable on $[0, \infty)$. -/
theorem locallyIntegrableOn_Ici_of_memLp_Ioi {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioi 0))) :
    LocallyIntegrableOn f (Ici 0) volume := by
  intro x _
  have hfin : Fact (volume (Ioc (0 : ℝ) (x + 1)) < ⊤) :=
    ⟨by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hf_Ioc : MemLp f 2 (volume.restrict (Ioc 0 (x + 1))) :=
    hf.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
  have hint_Ioc : IntegrableOn f (Ioc 0 (x + 1)) volume :=
    hf_Ioc.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hint_Icc : IntegrableOn f (Icc 0 (x + 1)) volume :=
    hint_Ioc.congr_set_ae Ioc_ae_eq_Icc.symm
  have hnhds : Icc (0 : ℝ) (x + 1) ∈ 𝓝[Ici (0 : ℝ)] x :=
    mem_nhdsWithin.mpr
      ⟨Iio (x + 1), isOpen_Iio, lt_add_one x, fun y ⟨hy1, hy2⟩ ↦ ⟨hy2, le_of_lt hy1⟩⟩
  exact ⟨Icc 0 (x + 1), hnhds, hint_Icc⟩

private lemma not_isDiracEigenvalue_of_eventually_lt {p q : ℝ → ℝ}
    (hp : LocallyIntegrableOn p (Ici 0) volume)
    (hq : LocallyIntegrableOn q (Ici 0) volume)
    {c : ℝ} (hc : c < 1 / 2)
    (hev : ∀ᶠ x in atTop, x * potRadius p q x < c) (φ₀ lam : ℝ) :
    ¬ IsDiracEigenvalue p q φ₀ lam := by
  intro heig
  obtain ⟨u, v, hsol, _, hne, hu_mem, hv_mem⟩ :=
    (isDiracEigenvalue_iff_init_ne hp hq).mp heig
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp hev
  set x₀ : ℝ := max x₁ 1
  have hx₀_ge1 : 1 ≤ x₀ := le_max_right _ _
  have hx₀_pos : 0 < x₀ := by linarith
  have hpot_le : ∀ x ≥ x₀, potRadius p q x ≤ c / x := by
    intro x hx
    have hx_pos : 0 < x := hx₀_pos.trans_le hx
    have hx_lt : x * potRadius p q x < c := hx₁ x ((le_max_left _ _).trans hx)
    rw [le_div_iff₀ hx_pos]
    linarith
  set R : ℝ → ℝ := fun x ↦ Real.sqrt (u x ^ 2 + v x ^ 2)
  have hRx₀_pos : 0 < R x₀ := diracSol_radius_pos hsol hp hq hne (le_of_lt hx₀_pos)
  set k : ℝ := R x₀ * x₀ ^ c
  have hk_pos : 0 < k := mul_pos hRx₀_pos (Real.rpow_pos_of_pos hx₀_pos c)
  have hR_lower : ∀ x ≥ x₀, k ^ 2 * x⁻¹ ≤ u x ^ 2 + v x ^ 2 := by
    intro x hx
    have hx_pos : 0 < x := hx₀_pos.trans_le hx
    have hx_ge1 : 1 ≤ x := hx₀_ge1.trans hx
    obtain ⟨hpot_ii, hlog⟩ :=
      diracSol_log_radius_ge_neg_integral hsol hp hq hne (le_of_lt hx₀_pos) hx
    have hinv_ii : IntervalIntegrable (fun t : ℝ ↦ c * t⁻¹) volume x₀ x := by
      refine (continuousOn_id.inv₀ (fun t ht ↦ ?_)).intervalIntegrable.const_mul c
      rw [uIcc_of_le hx] at ht
      exact ne_of_gt (hx₀_pos.trans_le ht.1)
    have hint_le : ∫ t in x₀..x, potRadius p q t ≤ ∫ t in x₀..x, c * t⁻¹ := by
      refine intervalIntegral.integral_mono_on hx hpot_ii hinv_ii fun t ht ↦ ?_
      simpa [div_eq_mul_inv] using hpot_le t ht.1
    have hint_eval : ∫ t in x₀..x, c * t⁻¹ = c * (Real.log x - Real.log x₀) := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hx₀_pos hx_pos,
        Real.log_div (ne_of_gt hx_pos) (ne_of_gt hx₀_pos)]
    have hlog_rx : Real.log (R x) ≥ Real.log (R x₀) - c * (Real.log x - Real.log x₀) := by
      dsimp [R] at hlog ⊢
      linarith
    have hRx_ge : k * x ^ (-c) ≤ R x := by
      have hexp := Real.exp_le_exp.mpr hlog_rx
      have hRx_pos : 0 < R x := diracSol_radius_pos hsol hp hq hne (le_of_lt hx_pos)
      rw [Real.exp_log hRx_pos] at hexp
      have h_eq : Real.exp (Real.log (R x₀) - c * (Real.log x - Real.log x₀)) =
          k * x ^ (-c) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hRx₀_pos]
        have h_pow : Real.exp (-(c * (Real.log x - Real.log x₀))) = x₀ ^ c * x ^ (-c) := by
          rw [show -(c * (Real.log x - Real.log x₀)) = c * Real.log x₀ + (-c) * Real.log x by
            ring]
          rw [Real.exp_add, Real.rpow_def_of_pos hx₀_pos, Real.rpow_def_of_pos hx_pos]
          ring_nf
        rw [h_pow]
        dsimp [k]
        ring
      linarith
    have hsq_ge : (k * x ^ (-c)) ^ 2 ≤ R x ^ 2 := by
      have hnn : 0 ≤ k * x ^ (-c) :=
        mul_nonneg (le_of_lt hk_pos) (Real.rpow_nonneg (le_of_lt hx_pos) _)
      exact pow_le_pow_left₀ hnn hRx_ge 2
    have hR_sq : R x ^ 2 = u x ^ 2 + v x ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg (u x)) (sq_nonneg (v x)))
    have hrpow_sq : (x ^ (-c)) ^ 2 = x ^ (-2 * c) := by
      rw [← Real.rpow_natCast (x ^ (-c)) 2, ← Real.rpow_mul (le_of_lt hx_pos)]
      ring_nf
    have hinv_le : x⁻¹ ≤ x ^ (-2 * c) := by
      rw [← Real.rpow_neg_one x]
      exact Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
    calc
      k ^ 2 * x⁻¹ ≤ k ^ 2 * x ^ (-2 * c) := by gcongr
      _ = (k * x ^ (-c)) ^ 2 := by rw [← hrpow_sq, ← mul_pow]
      _ ≤ R x ^ 2 := hsq_ge
      _ = u x ^ 2 + v x ^ 2 := hR_sq
  have hint_sum : IntegrableOn (fun x ↦ u x ^ 2 + v x ^ 2) (Ioi x₀) volume :=
    IntegrableOn.mono_set (hu_mem.integrable_sq.add hv_mem.integrable_sq)
      (Ioi_subset_Ioi (le_of_lt hx₀_pos))
  have hint_kinv : IntegrableOn (fun x : ℝ ↦ k ^ 2 * x⁻¹) (Ioi x₀) volume := by
    refine hint_sum.mono' (aestronglyMeasurable_const.mul measurable_inv.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_ge : x₀ ≤ x := le_of_lt (mem_Ioi.mp hx)
    have hx_pos : 0 < x := hx₀_pos.trans_le hx_ge
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg k) (inv_nonneg.mpr (le_of_lt hx_pos)))]
    exact hR_lower x hx_ge
  have hint_inv : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioi x₀) volume := by
    have hmul : IntegrableOn (fun x : ℝ ↦ (k ^ 2)⁻¹ * (k ^ 2 * x⁻¹)) (Ioi x₀) volume :=
      hint_kinv.const_mul (k ^ 2)⁻¹
    refine hmul.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt hk_pos)), one_mul]
  exact not_integrableOn_Ioi_inv hint_inv

/-- Non-existence of eigenvalues for canonical Dirac operators with locally integrable potentials
satisfying $\limsup_{x \to \infty} x \sqrt{p(x)^2 + q(x)^2} < \frac{1}{2}$ in `EReal`. -/
theorem theorem_1_1 {p q : ℝ → ℝ}
    (hp : LocallyIntegrableOn p (Ici 0) volume)
    (hq : LocallyIntegrableOn q (Ici 0) volume)
    {A : ℝ}
    (hlim : Filter.limsup (fun x : ℝ ↦ (x * potRadius p q x : EReal)) atTop = (A : EReal))
    (hA : A < 1 / 2) (φ₀ lam : ℝ) :
    ¬ IsDiracEigenvalue p q φ₀ lam := by
  set c : ℝ := (A + 1 / 2) / 2
  have hAc : A < c := by dsimp [c]; linarith
  have hc : c < 1 / 2 := by dsimp [c]; linarith
  have hlt : Filter.limsup (fun x : ℝ ↦ (x * potRadius p q x : EReal)) atTop < (c : EReal) :=
    hlim.symm ▸ EReal.coe_lt_coe_iff.mpr hAc
  have hev : ∀ᶠ x in atTop, x * potRadius p q x < c := by
    filter_upwards [eventually_lt_of_limsup_lt hlt] with x hx
    exact EReal.coe_lt_coe_iff.mp hx
  exact not_isDiracEigenvalue_of_eventually_lt hp hq hc hev φ₀ lam

/-- Non-existence of eigenvalues for canonical Dirac operators with $L^2(0, \infty)$ potentials
satisfying $\limsup_{x \to \infty} x \sqrt{p(x)^2 + q(x)^2} < \frac{1}{2}$ in `EReal`. -/
theorem theorem_1_1_of_memLp {p q : ℝ → ℝ}
    (hp : MemLp p 2 (volume.restrict (Ioi 0)))
    (hq : MemLp q 2 (volume.restrict (Ioi 0)))
    {A : ℝ}
    (hlim : Filter.limsup (fun x : ℝ ↦ (x * potRadius p q x : EReal)) atTop = (A : EReal))
    (hA : A < 1 / 2) (φ₀ lam : ℝ) :
    ¬ IsDiracEigenvalue p q φ₀ lam :=
  theorem_1_1 (locallyIntegrableOn_Ici_of_memLp_Ioi hp)
    (locallyIntegrableOn_Ici_of_memLp_Ioi hq) hlim hA φ₀ lam

/-- Real-valued `limsup` formulation of the eigenvalue non-existence threshold
$\limsup_{x \to \infty} x \sqrt{p(x)^2 + q(x)^2} < \frac{1}{2}$ for bounded potentials. -/
theorem theorem_1_1_real {p q : ℝ → ℝ}
    (hp : LocallyIntegrableOn p (Ici 0) volume)
    (hq : LocallyIntegrableOn q (Ici 0) volume)
    {A : ℝ}
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun x ↦ x * potRadius p q x))
    (hlim : Filter.limsup (fun x ↦ x * potRadius p q x) atTop = A)
    (hA : A < 1 / 2) (φ₀ lam : ℝ) :
    ¬ IsDiracEigenvalue p q φ₀ lam := by
  set c : ℝ := (A + 1 / 2) / 2
  have hAc : A < c := by dsimp [c]; linarith
  have hc : c < 1 / 2 := by dsimp [c]; linarith
  have hev : ∀ᶠ x in atTop, x * potRadius p q x < c :=
    eventually_lt_of_limsup_lt (hlim.symm ▸ hAc) hbdd
  exact not_isDiracEigenvalue_of_eventually_lt hp hq hc hev φ₀ lam

private noncomputable def smoothDenom (x : ℝ) : ℝ :=
  (1 - Real.smoothTransition (-2 * x)) * (1 + x) + Real.smoothTransition (-2 * x)

private lemma smoothDenom_contDiff : ContDiff ℝ (⊤ : ℕ∞) smoothDenom := by
  have hst : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ Real.smoothTransition (-2 * x)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  exact ((contDiff_const.sub hst).mul (contDiff_const.add contDiff_id)).add hst

private lemma smoothDenom_ge_half (x : ℝ) : 1 / 2 ≤ smoothDenom x := by
  dsimp [smoothDenom]
  set s := Real.smoothTransition (-2 * x)
  have hs0 : 0 ≤ s := Real.smoothTransition.nonneg _
  have hs1 : s ≤ 1 := Real.smoothTransition.le_one _
  rcases le_or_gt x (-1 / 2) with hx | hx
  · have h1 : 1 ≤ -2 * x := by linarith
    have hs_eq : s = 1 := Real.smoothTransition.one_of_one_le h1
    rw [hs_eq]
    linarith
  · have hx' : (1 / 2 : ℝ) ≤ 1 + x := by linarith
    nlinarith

private lemma smoothDenom_pos (x : ℝ) : 0 < smoothDenom x :=
  lt_of_lt_of_le (by norm_num) (smoothDenom_ge_half x)

private lemma smoothDenom_eq_one_add {x : ℝ} (hx : 0 ≤ x) : smoothDenom x = 1 + x := by
  have hle : -2 * x ≤ 0 := by linarith
  dsimp [smoothDenom]
  rw [Real.smoothTransition.zero_of_nonpos hle]
  ring

private lemma hasDerivAt_smoothDenom {x : ℝ} (hx : 0 ≤ x) : HasDerivAt smoothDenom 1 x := by
  have hd_diff : HasDerivAt smoothDenom (deriv smoothDenom x) x :=
    (smoothDenom_contDiff.differentiable (by simp) x).hasDerivAt
  have hd_within : HasDerivWithinAt smoothDenom 1 (Ici 0) x := by
    have h1 : HasDerivWithinAt (fun t : ℝ ↦ 1 + t) 1 (Ici 0) x := by
      simpa using ((hasDerivAt_id x).const_add 1).hasDerivWithinAt
    refine h1.congr (fun t ht ↦ smoothDenom_eq_one_add (mem_Ici.mp ht))
      (smoothDenom_eq_one_add hx)
  have heq : deriv smoothDenom x = 1 :=
    (uniqueDiffOn_Ici (0 : ℝ) x hx).eq_deriv _ hd_diff.hasDerivWithinAt hd_within
  rwa [heq] at hd_diff

/-- Existence of $C^\infty$ potentials realizing any eigenvalue $\lambda \in \mathbb{R}$ and
boundary angle $\phi_0 \in \mathbb{R}$ (in particular $\phi_0 \in [0, \pi)$) for any asymptotic
decay rate $A > \frac{1}{2}$. -/
theorem theorem_1_2_gt (φ₀ lam : ℝ) {A : ℝ} (hA : 1 / 2 < A) :
    ∃ p q : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) p ∧
      ContDiff ℝ (⊤ : ℕ∞) q ∧
      MemLp p 2 (volume.restrict (Ioi 0)) ∧
      MemLp q 2 (volume.restrict (Ioi 0)) ∧
      LocallyIntegrableOn p (Ici 0) volume ∧
      LocallyIntegrableOn q (Ici 0) volume ∧
      Filter.Tendsto (fun x ↦ x * potRadius p q x) atTop (𝓝 A) ∧
      Filter.limsup (fun x : ℝ ↦ (x * potRadius p q x : EReal)) atTop = (A : EReal) ∧
      Filter.limsup (fun x ↦ x * potRadius p q x) atTop = A ∧
      IsDiracEigenvalue p q φ₀ lam := by
  have hA_pos : 0 < A := by linarith
  let V : ℝ → ℝ := fun x ↦ A / smoothDenom x
  let φ : ℝ → ℝ := fun x ↦ -2 * lam * x + 2 * φ₀
  let p : ℝ → ℝ := fun x ↦ V x * Real.sin (φ x)
  let q : ℝ → ℝ := fun x ↦ V x * Real.cos (φ x)
  have hV_cd : ContDiff ℝ (⊤ : ℕ∞) V :=
    contDiff_const.div smoothDenom_contDiff fun x ↦ ne_of_gt (smoothDenom_pos x)
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ :=
    ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hp_cd : ContDiff ℝ (⊤ : ℕ∞) p := hV_cd.mul (Real.contDiff_sin.comp hφ_cd)
  have hq_cd : ContDiff ℝ (⊤ : ℕ∞) q := hV_cd.mul (Real.contDiff_cos.comp hφ_cd)
  have hp_loc : LocallyIntegrableOn p (Ici 0) volume :=
    hp_cd.continuous.locallyIntegrable.locallyIntegrableOn (Ici 0)
  have hq_loc : LocallyIntegrableOn q (Ici 0) volume :=
    hq_cd.continuous.locallyIntegrable.locallyIntegrableOn (Ici 0)
  have hint_m2 : IntegrableOn (fun x : ℝ ↦ (x + 1) ^ (-2 : ℝ)) (Ioi 0) volume :=
    integrableOn_add_rpow_Ioi_of_lt (by norm_num) (by norm_num)
  have hp_mem : MemLp p 2 (volume.restrict (Ioi 0)) := by
    refine (memLp_two_iff_integrable_sq
      (hp_cd.continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self)).mpr ?_
    refine (hint_m2.const_mul (A ^ 2)).mono'
      ((hp_cd.continuous.pow 2).aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := mem_Ioi.mp hx
    have hd : smoothDenom x = x + 1 := by
      rw [smoothDenom_eq_one_add (le_of_lt hx0), add_comm]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsin : Real.sin (φ x) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hVsq : V x ^ 2 = A ^ 2 * (x + 1) ^ (-2 : ℝ) := by
      dsimp [V]
      rw [hd, div_pow, div_eq_mul_inv, ← Real.rpow_natCast (x + 1) 2,
        ← Real.rpow_neg (by linarith)]
      norm_num
    calc
      p x ^ 2 = V x ^ 2 * Real.sin (φ x) ^ 2 := by dsimp [p]; ring
      _ ≤ V x ^ 2 * 1 := mul_le_mul_of_nonneg_left hsin (sq_nonneg _)
      _ = A ^ 2 * (x + 1) ^ (-2 : ℝ) := by rw [mul_one, hVsq]
  have hq_mem : MemLp q 2 (volume.restrict (Ioi 0)) := by
    refine (memLp_two_iff_integrable_sq
      (hq_cd.continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self)).mpr ?_
    refine (hint_m2.const_mul (A ^ 2)).mono'
      ((hq_cd.continuous.pow 2).aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := mem_Ioi.mp hx
    have hd : smoothDenom x = x + 1 := by
      rw [smoothDenom_eq_one_add (le_of_lt hx0), add_comm]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hcos : Real.cos (φ x) ^ 2 ≤ 1 := Real.cos_sq_le_one _
    have hVsq : V x ^ 2 = A ^ 2 * (x + 1) ^ (-2 : ℝ) := by
      dsimp [V]
      rw [hd, div_pow, div_eq_mul_inv, ← Real.rpow_natCast (x + 1) 2,
        ← Real.rpow_neg (by linarith)]
      norm_num
    calc
      q x ^ 2 = V x ^ 2 * Real.cos (φ x) ^ 2 := by dsimp [q]; ring
      _ ≤ V x ^ 2 * 1 := mul_le_mul_of_nonneg_left hcos (sq_nonneg _)
      _ = A ^ 2 * (x + 1) ^ (-2 : ℝ) := by rw [mul_one, hVsq]
  have htend : Filter.Tendsto (fun x ↦ x * potRadius p q x) atTop (𝓝 A) := by
    have hev : (fun x : ℝ ↦ x * potRadius p q x) =ᶠ[atTop] fun x ↦ A * (x / (x + 1)) := by
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx
      have hx0 : 0 < x := mem_Ioi.mp hx
      have hpq : potRadius p q x = V x := by
        dsimp [p, q]
        rw [potRadius_polar, abs_of_pos (div_pos hA_pos (smoothDenom_pos x))]
      rw [hpq]
      dsimp [V]
      rw [smoothDenom_eq_one_add (le_of_lt hx0)]
      ring_nf
    have hlim_div : Filter.Tendsto (fun x : ℝ ↦ x / (x + 1)) atTop (𝓝 1) := by
      have hsub : (fun x : ℝ ↦ x / (x + 1)) =ᶠ[atTop] fun x ↦ 1 - (x + 1)⁻¹ := by
        filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx
        have hx1 : x + 1 ≠ 0 := by linarith [mem_Ioi.mp hx]
        field_simp
        ring
      have h0 : Filter.Tendsto (fun x : ℝ ↦ (x + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
      simpa using (tendsto_const_nhds.sub h0).congr' hsub.symm
    have hA_tend : Filter.Tendsto (fun x : ℝ ↦ A * (x / (x + 1))) atTop (𝓝 A) := by
      simpa using hlim_div.const_mul A
    exact hA_tend.congr' hev.symm
  have hlim_ereal :
      Filter.limsup (fun x : ℝ ↦ (x * potRadius p q x : EReal)) atTop = (A : EReal) :=
    (EReal.tendsto_coe.mpr htend).limsup_eq
  have hlim_real : Filter.limsup (fun x ↦ x * potRadius p q x) atTop = A := htend.limsup_eq
  let θ : ℝ → ℝ := fun x ↦ -lam * x + φ₀
  let R : ℝ → ℝ := fun x ↦ smoothDenom x ^ (-A)
  let u : ℝ → ℝ := fun x ↦ R x * Real.cos (θ x)
  let v : ℝ → ℝ := fun x ↦ R x * Real.sin (θ x)
  have hR_deriv : ∀ x ≥ 0, HasDerivAt R (-V x * R x) x := by
    intro x hx
    have hd_pos : 0 < smoothDenom x := smoothDenom_pos x
    have hpow := (Real.hasDerivAt_rpow_const (p := -A) (Or.inl (ne_of_gt hd_pos))).comp x
      (hasDerivAt_smoothDenom hx)
    have hval : (-A * smoothDenom x ^ (-A - 1)) * 1 = -V x * R x := by
      have hsub : smoothDenom x ^ (-A - 1) = smoothDenom x ^ (-A) * (smoothDenom x)⁻¹ := by
        rw [sub_eq_add_neg, Real.rpow_add hd_pos, Real.rpow_neg_one]
      rw [hsub]
      dsimp [V, R]
      ring
    rwa [hval] at hpow
  have hθ_deriv : ∀ x : ℝ, HasDerivAt θ (-lam) x := fun x ↦
    (((hasDerivAt_id x).const_mul (-lam)).add_const φ₀).congr_deriv (mul_one (-lam))
  have hclass : IsClassicalDiracSol p q lam u v := by
    rw [isClassicalDiracSol_iff]
    intro x hx
    have h2 : 2 * θ x - φ x = 0 := by dsimp [θ, φ]; ring
    obtain ⟨hr_id, ht_id⟩ := prufer_polar_potential_eq (V x) (φ x) (θ x)
    have hr_eq : -V x * R x = (-q x * Real.cos (2 * θ x) - p x * Real.sin (2 * θ x)) * R x := by
      dsimp [p, q]
      rw [hr_id, h2, Real.cos_zero]
      ring
    have ht_eq : -lam = -lam + q x * Real.sin (2 * θ x) - p x * Real.cos (2 * θ x) := by
      have hsub : q x * Real.sin (2 * θ x) - p x * Real.cos (2 * θ x) =
          (V x * Real.cos (φ x)) * Real.sin (2 * θ x) -
          (V x * Real.sin (φ x)) * Real.cos (2 * θ x) := rfl
      have hsub0 : q x * Real.sin (2 * θ x) - p x * Real.cos (2 * θ x) = 0 := by
        rw [hsub, ht_id, h2, Real.sin_zero, mul_zero]
      linarith
    exact prufer_hasDerivAt_dirac (hR_deriv x hx) (hθ_deriv x) hr_eq ht_eq
  have hsol : IsDiracSol p q lam u v :=
    hclass.isDiracSol hp_cd.continuous.continuousOn hq_cd.continuous.continuousOn
  have hbc : SatisfiesDiracBC φ₀ u v := by
    rw [satisfiesDiracBC_iff]
    dsimp [u, v, θ]
    simp only [mul_zero, zero_add]
    ring
  have hne : u 0 ≠ 0 ∨ v 0 ≠ 0 := by
    by_contra h0
    push Not at h0
    have hd0 : smoothDenom 0 = 1 := by simpa using smoothDenom_eq_one_add le_rfl
    have hR0 : R 0 = 1 := by simp [R, hd0]
    have hθ0 : θ 0 = φ₀ := by simp [θ]
    have hsq : u 0 ^ 2 + v 0 ^ 2 = 1 := by
      dsimp [u, v]
      rw [hR0, hθ0]
      nlinarith [Real.cos_sq_add_sin_sq φ₀]
    rw [h0.1, h0.2] at hsq
    norm_num at hsq
  have hprufer : IsPruferVars u v R θ := by
    rw [isPruferVars_iff]
    intro x _
    exact ⟨Real.rpow_pos_of_pos (smoothDenom_pos x) _, rfl, rfl⟩
  have hR_cont : Continuous R :=
    Continuous.rpow_const smoothDenom_contDiff.continuous
      (fun x ↦ Or.inl (ne_of_gt (smoothDenom_pos x)))
  have hR_mem : MemLp R 2 (volume.restrict (Ioi 0)) := by
    refine (memLp_two_iff_integrable_sq
      (hR_cont.aestronglyMeasurable.mono_measure Measure.restrict_le_self)).mpr ?_
    have hint_R : IntegrableOn (fun x : ℝ ↦ (x + 1) ^ (-2 * A)) (Ioi 0) volume :=
      integrableOn_add_rpow_Ioi_of_lt (by linarith) (by norm_num)
    refine hint_R.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    have hx0 : 0 < x := mem_Ioi.mp hx
    have hd : smoothDenom x = x + 1 := by
      rw [smoothDenom_eq_one_add (le_of_lt hx0), add_comm]
    dsimp [R]
    rw [hd, ← Real.rpow_natCast ((x + 1) ^ (-A)) 2, ← Real.rpow_mul (by linarith)]
    ring_nf
  have heig : IsDiracEigenvalue p q φ₀ lam :=
    (proposition_2_1 hp_loc hq_loc hsol hbc hne hprufer).mpr hR_mem
  exact ⟨p, q, hp_cd, hq_cd, hp_mem, hq_mem, hp_loc, hq_loc, htend, hlim_ereal, hlim_real, heig⟩

private noncomputable def seqA (n : ℕ) : ℝ :=
  Real.exp ((n : ℝ) ^ 3)

private lemma seqA_pos (n : ℕ) : 0 < seqA n :=
  Real.exp_pos _

private lemma seqA_one : seqA 1 = Real.exp 1 := by
  simp [seqA]

private lemma seqA_strictMono : StrictMono seqA := by
  intro m n hmn
  dsimp [seqA]
  apply Real.exp_lt_exp.mpr
  have hmn' : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
  exact pow_lt_pow_left₀ hmn' (Nat.cast_nonneg m) (by norm_num)

private lemma seqA_tendsto : Filter.Tendsto seqA atTop atTop := by
  refine Filter.tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
  have h1 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h1' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      have hsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith
  exact h1.trans ((by linarith : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 + 1).trans (Real.add_one_le_exp _))

private lemma exists_nat_mem_Ico_seqA {x : ℝ} (hx : Real.exp 1 ≤ x) :
    ∃ n : ℕ, 1 ≤ n ∧ seqA n ≤ x ∧ x < seqA (n + 1) := by
  classical
  have hex : ∃ m : ℕ, x < seqA m := (seqA_tendsto.eventually (eventually_gt_atTop x)).exists
  set m := Nat.find hex
  have hm : x < seqA m := Nat.find_spec hex
  have hm_gt1 : 1 < m := by
    by_contra hle
    have hle1 : m ≤ 1 := not_lt.mp hle
    have hA : seqA m ≤ seqA 1 := seqA_strictMono.monotone hle1
    linarith [seqA_one]
  refine ⟨m - 1, Nat.le_sub_one_of_lt hm_gt1, ?_, ?_⟩
  · have hlt : m - 1 < m := Nat.sub_lt (by omega) one_pos
    exact not_lt.mp (Nat.find_min hex hlt)
  · rwa [Nat.sub_add_cancel (by omega)]

private noncomputable def stepPot (x : ℝ) : ℝ :=
  if x < Real.exp 1 then 0
  else Finset.sum (Finset.Icc 1 (Nat.ceil x + 1)) fun n ↦
    if seqA n ≤ x ∧ x < seqA (n + 1) then (1 / 2 + 1 / (2 * (n : ℝ))) / x else 0

private lemma stepPot_eq_zero_of_lt {x : ℝ} (hx : x < Real.exp 1) : stepPot x = 0 := by
  simp [stepPot, hx]

private lemma stepPot_eq_of_mem_Ico {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx1 : seqA n ≤ x) (hx2 : x < seqA (n + 1)) :
    stepPot x = (1 / 2 + 1 / (2 * (n : ℝ))) / x := by
  have hge_exp : Real.exp 1 ≤ x := by
    calc
      Real.exp 1 = seqA 1 := seqA_one.symm
      _ ≤ seqA n := seqA_strictMono.monotone hn
      _ ≤ x := hx1
  have hnot : ¬ x < Real.exp 1 := not_lt.mpr hge_exp
  have hn_mem : n ∈ Finset.Icc 1 (Nat.ceil x + 1) := by
    rw [Finset.mem_Icc]
    refine ⟨hn, ?_⟩
    have hn_le_cube : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      have hsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hle_ceil : (n : ℝ) < (Nat.ceil x : ℝ) + 1 := by
      have hexp := Real.add_one_le_exp ((n : ℝ) ^ 3)
      have hceil := Nat.le_ceil x
      dsimp [seqA] at hx1
      linarith
    have hlt_nat : n < Nat.ceil x + 1 := by exact_mod_cast hle_ceil
    exact Nat.le_of_lt hlt_nat
  rw [stepPot, ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
  rw [Finset.sum_eq_single n]
  · simp [hx1, hx2]
  · intro k _ hkne
    rcases lt_or_gt_of_ne hkne with hlt | hgt
    · have hk1 : seqA (k + 1) ≤ seqA n := seqA_strictMono.monotone hlt
      have : ¬ (seqA k ≤ x ∧ x < seqA (k + 1)) := fun h ↦ by linarith
      simp [this]
    · have hn1 : seqA (n + 1) ≤ seqA k := seqA_strictMono.monotone hgt
      have : ¬ (seqA k ≤ x ∧ x < seqA (k + 1)) := fun h ↦ by linarith
      simp [this]
  · intro habs
    exact (habs hn_mem).elim

private lemma stepPot_nonneg (x : ℝ) : 0 ≤ stepPot x := by
  by_cases hx : x < Real.exp 1
  · rw [stepPot_eq_zero_of_lt hx]
  · obtain ⟨n, hn, h1, h2⟩ := exists_nat_mem_Ico_seqA (not_lt.mp hx)
    rw [stepPot_eq_of_mem_Ico hn h1 h2]
    have hx_pos : 0 < x := (Real.exp_pos 1).trans_le (not_lt.mp hx)
    positivity

private lemma stepPot_le_inv {x : ℝ} (hx : Real.exp 1 ≤ x) : stepPot x ≤ x⁻¹ := by
  obtain ⟨n, hn, h1, h2⟩ := exists_nat_mem_Ico_seqA hx
  rw [stepPot_eq_of_mem_Ico hn h1 h2, div_eq_mul_inv]
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hc : 1 / 2 + 1 / (2 * (n : ℝ)) ≤ 1 := by
    have : 1 / (2 * (n : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      linarith
    linarith
  have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hx
  nlinarith [inv_nonneg.mpr (le_of_lt hx_pos)]

private lemma stepPot_integrableOn_Ico (N : ℕ) :
    IntegrableOn stepPot (Ico 0 (seqA N)) volume := by
  induction N with
  | zero =>
      have hsub : Ico (0 : ℝ) (seqA 0) ⊆ Iio (Real.exp 1) := by
        intro x hx
        have hlt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
        have h0 : seqA 0 = 1 := by simp [seqA]
        rw [mem_Iio]
        linarith [hx.2, h0, hlt]
      refine IntegrableOn.congr_fun
        (integrableOn_zero (μ := volume) (s := Ico (0 : ℝ) (seqA 0)))
        (fun x hx ↦ (stepPot_eq_zero_of_lt (hsub hx)).symm) measurableSet_Ico
  | succ N ih =>
      rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hN
      · have hsub : Ico (0 : ℝ) (seqA 1) = Ico 0 (Real.exp 1) := by rw [seqA_one]
        rw [hsub]
        refine IntegrableOn.congr_fun
          (integrableOn_zero (μ := volume) (s := Ico (0 : ℝ) (Real.exp 1)))
          (fun x hx ↦ (stepPot_eq_zero_of_lt hx.2).symm) measurableSet_Ico
      · have hunion : Ico (0 : ℝ) (seqA (N + 1)) =
            Ico 0 (seqA N) ∪ Ico (seqA N) (seqA (N + 1)) :=
          (Ico_union_Ico_eq_Ico (le_of_lt (seqA_pos N))
            (le_of_lt (seqA_strictMono (Nat.lt_succ_self N)))).symm
        rw [hunion]
        refine ih.union ?_
        have hc_cont : ContinuousOn (fun x : ℝ ↦ (1 / 2 + 1 / (2 * (N : ℝ))) / x)
            (Icc (seqA N) (seqA (N + 1))) := by
          refine continuousOn_const.div continuousOn_id fun x hx ↦ ?_
          exact ne_of_gt ((seqA_pos N).trans_le hx.1)
        have hc_int : IntegrableOn (fun x : ℝ ↦ (1 / 2 + 1 / (2 * (N : ℝ))) / x)
            (Ico (seqA N) (seqA (N + 1))) volume :=
          hc_cont.integrableOn_Icc.mono_set Ico_subset_Icc_self
        refine hc_int.congr_fun (fun x hx ↦ ?_) measurableSet_Ico
        exact (stepPot_eq_of_mem_Ico hN hx.1 hx.2).symm

private lemma stepPot_locallyIntegrableOn : LocallyIntegrableOn stepPot (Ici 0) volume := by
  intro x _
  obtain ⟨N, hN⟩ := (seqA_tendsto.eventually (eventually_gt_atTop (x + 1))).exists
  have hsub : Ico (0 : ℝ) (x + 1) ⊆ Ico 0 (seqA N) :=
    Ico_subset_Ico_right (le_of_lt hN)
  have hint : IntegrableOn stepPot (Ico 0 (x + 1)) volume :=
    (stepPot_integrableOn_Ico N).mono_set hsub
  have hnhds : Ico (0 : ℝ) (x + 1) ∈ 𝓝[Ici (0 : ℝ)] x :=
    mem_nhdsWithin.mpr ⟨Iio (x + 1), isOpen_Iio, lt_add_one x, fun y ⟨hy1, hy2⟩ ↦ ⟨hy2, hy1⟩⟩
  exact ⟨Ico 0 (x + 1), hnhds, hint⟩

private lemma stepPot_intervalIntegrable {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable stepPot volume a b := by
  have hsub : uIcc a b ⊆ Ici 0 := by
    intro t ht
    rw [mem_uIcc] at ht
    rw [mem_Ici]
    rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  exact ((stepPot_locallyIntegrableOn.mono_set hsub).integrableOn_isCompact
    isCompact_uIcc).intervalIntegrable

private lemma stepPot_memLp : MemLp stepPot 2 (volume.restrict (Ioi 0)) := by
  have hae : AEStronglyMeasurable stepPot (volume.restrict (Ioi 0)) :=
    stepPot_locallyIntegrableOn.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)
  refine (memLp_two_iff_integrable_sq hae).mpr ?_
  have hsplit : Ioi (0 : ℝ) = Ioc 0 (Real.exp 1) ∪ Ioi (Real.exp 1) :=
    (Ioc_union_Ioi_eq_Ioi (le_of_lt (Real.exp_pos 1))).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hzero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Ioc 0 (Real.exp 1)) volume :=
      integrableOn_zero
    have hae_eq : (fun _ : ℝ ↦ (0 : ℝ)) =ᵐ[volume.restrict (Ioc 0 (Real.exp 1))]
        fun x ↦ stepPot x ^ 2 := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [stepPot_eq_zero_of_lt hx.2]
      norm_num
    exact hzero.congr hae_eq
  · have hint_m2 : IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Ioi (Real.exp 1)) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (Real.exp_pos 1)
    refine hint_m2.mono' ((hae.pow 2).mono_measure
      (Measure.restrict_mono (Ioi_subset_Ioi (le_of_lt (Real.exp_pos 1))) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_ge : Real.exp 1 ≤ x := le_of_lt (mem_Ioi.mp hx)
    have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hx_ge
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle := stepPot_le_inv hx_ge
    have hsq : stepPot x ^ 2 ≤ (x⁻¹) ^ 2 :=
      pow_le_pow_left₀ (stepPot_nonneg x) hle 2
    have hpow : (x⁻¹) ^ 2 = x ^ (-2 : ℝ) := by
      rw [← Real.rpow_neg_one x, ← Real.rpow_natCast (x ^ (-1 : ℝ)) 2,
        ← Real.rpow_mul (le_of_lt hx_pos)]
      norm_num
    linarith

private lemma tendsto_mul_stepPot :
    Filter.Tendsto (fun x ↦ x * stepPot x) atTop (𝓝 (1 / 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN_lt⟩ := exists_nat_one_div_lt hε
  set M := N + 1
  have hM_pos : 1 ≤ M := by omega
  refine ⟨seqA M, fun x hx ↦ ?_⟩
  have hx_exp : Real.exp 1 ≤ x :=
    (seqA_one ▸ seqA_strictMono.monotone hM_pos).trans hx
  obtain ⟨n, hn, hn1, hn2⟩ := exists_nat_mem_Ico_seqA hx_exp
  have hMn : M ≤ n := by
    have hlt : seqA M < seqA (n + 1) := lt_of_le_of_lt hx hn2
    exact Nat.lt_succ_iff.mp (seqA_strictMono.lt_iff_lt.mp hlt)
  have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hx_exp
  rw [stepPot_eq_of_mem_Ico hn hn1 hn2, Real.dist_eq]
  have heq : x * ((1 / 2 + 1 / (2 * (n : ℝ))) / x) - 1 / 2 = 1 / (2 * (n : ℝ)) := by
    field_simp [ne_of_gt hx_pos]
    ring
  rw [heq, abs_of_pos (by positivity)]
  have hle1 : 1 / (2 * (n : ℝ)) ≤ 1 / (2 * (M : ℝ)) := by
    have hn_cast : (M : ℝ) ≤ n := Nat.cast_le.mpr hMn
    gcongr
  have hle2 : 1 / (2 * (M : ℝ)) < 1 / ((N : ℝ) + 1) := by
    have hM_cast : (M : ℝ) = (N : ℝ) + 1 := by push_cast [M]; rfl
    rw [hM_cast]
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    nlinarith [div_mul_cancel₀ (1 : ℝ) (ne_of_gt hpos),
      div_mul_cancel₀ (1 : ℝ) (ne_of_gt (mul_pos two_pos hpos))]
  exact lt_of_le_of_lt hle1 (lt_trans hle2 hN_lt)

private noncomputable def stepInt (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, stepPot t

private lemma stepInt_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ stepInt x :=
  intervalIntegral.integral_nonneg hx fun t _ ↦ stepPot_nonneg t

private lemma stepInt_continuousOn_Ici : ContinuousOn stepInt (Ici 0) := by
  intro x hx
  have hmem : Icc (0 : ℝ) (x + 1) ∈ 𝓝[Ici (0 : ℝ)] x :=
    mem_nhdsWithin.mpr
      ⟨Iio (x + 1), isOpen_Iio, lt_add_one x, fun y ⟨hy1, hy2⟩ ↦ ⟨hy2, le_of_lt hy1⟩⟩
  have hac : ContinuousOn stepInt (Icc 0 (x + 1)) := by
    have h_ii := stepPot_intervalIntegrable le_rfl (by linarith [mem_Ici.mp hx] : 0 ≤ x + 1)
    have hac0 : AbsolutelyContinuousOnInterval stepInt 0 (x + 1) :=
      h_ii.absolutelyContinuousOnInterval_intervalIntegral (b := x + 1) left_mem_uIcc
    rw [← uIcc_of_le (by linarith [mem_Ici.mp hx] : 0 ≤ x + 1)]
    exact hac0.continuousOn
  exact (hac x ⟨mem_Ici.mp hx, by linarith⟩).mono_of_mem_nhdsWithin hmem

private lemma stepInt_eq_zero_of_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ seqA 1) :
    stepInt x = 0 := by
  dsimp [stepInt]
  rw [intervalIntegral.integral_of_le hx0]
  have hae : stepPot =ᵐ[volume.restrict (Ioc 0 x)] fun _ ↦ (0 : ℝ) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact stepPot_eq_zero_of_lt (lt_of_lt_of_le ht.2 (seqA_one ▸ hx1))
  rw [MeasureTheory.integral_congr_ae hae, integral_zero]

private lemma stepInt_interval_eq {n : ℕ} (hn : 1 ≤ n) :
    ∫ t in seqA n..seqA (n + 1), stepPot t =
      (1 / 2 + 1 / (2 * (n : ℝ))) * (((n + 1 : ℕ) : ℝ) ^ 3 - (n : ℝ) ^ 3) := by
  have hle : seqA n ≤ seqA (n + 1) := le_of_lt (seqA_strictMono (Nat.lt_succ_self n))
  have hint_eq : ∫ t in seqA n..seqA (n + 1), stepPot t =
      ∫ t in seqA n..seqA (n + 1), (1 / 2 + 1 / (2 * (n : ℝ))) * t⁻¹ := by
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [stepPot_eq_of_mem_Ico hn (le_of_lt ht.1) ht.2, div_eq_mul_inv]
  rw [hint_eq, intervalIntegral.integral_const_mul,
    integral_inv_of_pos (seqA_pos n) (seqA_pos (n + 1)),
    Real.log_div (ne_of_gt (seqA_pos (n + 1))) (ne_of_gt (seqA_pos n))]
  dsimp [seqA]
  rw [Real.log_exp, Real.log_exp]

private lemma stepInt_sub_eq {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht1 : seqA n ≤ t)
    (ht2 : t ≤ seqA (n + 1)) :
    ∫ s in seqA n..t, stepPot s =
      (1 / 2 + 1 / (2 * (n : ℝ))) * (Real.log t - (n : ℝ) ^ 3) := by
  have ht_pos : 0 < t := (seqA_pos n).trans_le ht1
  have hint_eq : ∫ s in seqA n..t, stepPot s =
      ∫ s in seqA n..t, (1 / 2 + 1 / (2 * (n : ℝ))) * s⁻¹ := by
    rw [intervalIntegral.integral_of_le ht1, intervalIntegral.integral_of_le ht1,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [stepPot_eq_of_mem_Ico hn (le_of_lt hs.1) (lt_of_lt_of_le hs.2 ht2), div_eq_mul_inv]
  rw [hint_eq, intervalIntegral.integral_const_mul,
    integral_inv_of_pos (seqA_pos n) ht_pos,
    Real.log_div (ne_of_gt ht_pos) (ne_of_gt (seqA_pos n))]
  dsimp [seqA]
  rw [Real.log_exp]

private lemma two_mul_stepInt_ge {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ 3 - 1 + (3 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) ≤ 2 * stepInt (seqA n) := by
  induction n with
  | zero => omega
  | succ n ih =>
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
      · simp [stepInt_eq_zero_of_le (le_of_lt (seqA_pos 1)) le_rfl]
      · have ih' := ih hn_pos
        have h_add : stepInt (seqA (n + 1)) =
            stepInt (seqA n) + ∫ t in seqA n..seqA (n + 1), stepPot t := by
          dsimp [stepInt]
          exact (intervalIntegral.integral_add_adjacent_intervals
            (stepPot_intervalIntegrable le_rfl (le_of_lt (seqA_pos n)))
            (stepPot_intervalIntegrable (le_of_lt (seqA_pos n))
              (le_of_lt (seqA_pos (n + 1))))).symm
        rw [h_add, mul_add, stepInt_interval_eq hn_pos]
        have hn_cast : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn_pos
        have hstep : 2 * ((1 / 2 + 1 / (2 * (n : ℝ))) * (((n + 1 : ℕ) : ℝ) ^ 3 - (n : ℝ) ^ 3)) ≥
            (((n + 1 : ℕ) : ℝ) ^ 3 - (n : ℝ) ^ 3) + 3 * (n : ℝ) := by
          have hpos : (0 : ℝ) < n := by positivity
          have hexp : 2 * ((1 / 2 + 1 / (2 * (n : ℝ))) * (((n + 1 : ℕ) : ℝ) ^ 3 - (n : ℝ) ^ 3)) =
              (((n + 1 : ℕ) : ℝ) ^ 3 - (n : ℝ) ^ 3) + 3 * (n : ℝ) + 3 + (n : ℝ)⁻¹ := by
            push_cast
            field_simp [ne_of_gt hpos]
            ring
          linarith [inv_nonneg.mpr (le_of_lt hpos)]
        push_cast at hstep ⊢
        linarith

private noncomputable def stepRad (x : ℝ) : ℝ :=
  Real.exp (-stepInt x)

private lemma stepRad_sq_interval_le {n : ℕ} (hn : 1 ≤ n) :
    ∫ t in seqA n..seqA (n + 1), stepRad t ^ 2 ≤
      (n : ℝ) * Real.exp (1 - (3 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1)) := by
  have hle : seqA n ≤ seqA (n + 1) := le_of_lt (seqA_strictMono (Nat.lt_succ_self n))
  have hR_cont : ContinuousOn stepRad (Icc (seqA n) (seqA (n + 1))) := by
    have hsub : Icc (seqA n) (seqA (n + 1)) ⊆ Ici 0 :=
      fun t ht ↦ (le_of_lt (seqA_pos n)).trans ht.1
    exact Real.continuous_exp.comp_continuousOn (stepInt_continuousOn_Ici.mono hsub).neg
  have hR_ii : IntervalIntegrable (fun t ↦ stepRad t ^ 2) volume (seqA n) (seqA (n + 1)) :=
    (hR_cont.pow 2).intervalIntegrable_of_Icc hle
  set C : ℝ := Real.exp (1 - (3 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) + (n : ℝ) ^ 2)
  have hC_nn : 0 ≤ C := Real.exp_nonneg _
  have hrpow_cont : ContinuousOn (fun t : ℝ ↦ C * t ^ (-1 - (n : ℝ)⁻¹))
      (Icc (seqA n) (seqA (n + 1))) := by
    refine continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ ?_)
    exact Or.inl (ne_of_gt ((seqA_pos n).trans_le ht.1))
  have hrpow_ii : IntervalIntegrable (fun t : ℝ ↦ C * t ^ (-1 - (n : ℝ)⁻¹))
      volume (seqA n) (seqA (n + 1)) :=
    hrpow_cont.intervalIntegrable_of_Icc hle
  have hbound : ∀ t ∈ Icc (seqA n) (seqA (n + 1)),
      stepRad t ^ 2 ≤ C * t ^ (-1 - (n : ℝ)⁻¹) := by
    intro t ht
    have ht_pos : 0 < t := (seqA_pos n).trans_le ht.1
    have h_add : stepInt t = stepInt (seqA n) + ∫ s in seqA n..t, stepPot s := by
      dsimp [stepInt]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (stepPot_intervalIntegrable le_rfl (le_of_lt (seqA_pos n)))
        (stepPot_intervalIntegrable (le_of_lt (seqA_pos n)) (le_of_lt ht_pos))).symm
    have h2J : -1 + (3 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) - (n : ℝ) ^ 2 +
        (1 + (n : ℝ)⁻¹) * Real.log t ≤ 2 * stepInt t := by
      have h1 := two_mul_stepInt_ge hn
      have h2 := stepInt_sub_eq hn ht.1 ht.2
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have hexp : 2 * ((1 / 2 + 1 / (2 * (n : ℝ))) * (Real.log t - (n : ℝ) ^ 3)) =
          (1 + (n : ℝ)⁻¹) * Real.log t - (n : ℝ) ^ 3 - (n : ℝ) ^ 2 := by
        field_simp [hn_ne]
        ring
      rw [h_add, mul_add, h2, hexp]
      linarith
    have hsq : stepRad t ^ 2 = Real.exp (-(2 * stepInt t)) := by
      dsimp [stepRad]
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [hsq]
    have h_rhs : C * t ^ (-1 - (n : ℝ)⁻¹) =
        Real.exp (-(-1 + (3 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) - (n : ℝ) ^ 2 +
          (1 + (n : ℝ)⁻¹) * Real.log t)) := by
      dsimp [C]
      rw [Real.rpow_def_of_pos ht_pos, ← Real.exp_add]
      congr 1
      ring
    rw [h_rhs]
    exact Real.exp_le_exp.mpr (neg_le_neg h2J)
  have hint_le : ∫ t in seqA n..seqA (n + 1), stepRad t ^ 2 ≤
      ∫ t in seqA n..seqA (n + 1), C * t ^ (-1 - (n : ℝ)⁻¹) :=
    intervalIntegral.integral_mono_on hle hR_ii hrpow_ii hbound
  have hrpow_eval : ∫ t in seqA n..seqA (n + 1), t ^ (-1 - (n : ℝ)⁻¹) ≤
      (n : ℝ) * Real.exp (-((n : ℝ) ^ 2)) := by
    have hne : (-1 - (n : ℝ)⁻¹ : ℝ) ≠ -1 := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      linarith [inv_pos.mpr hn_pos]
    have h0_notMem : (0 : ℝ) ∉ uIcc (seqA n) (seqA (n + 1)) := by
      rw [uIcc_of_le hle]
      intro h0
      linarith [seqA_pos n, h0.1]
    rw [integral_rpow (Or.inr ⟨hne, h0_notMem⟩)]
    have hexp_simpl : (-1 - (n : ℝ)⁻¹ + 1 : ℝ) = -(n : ℝ)⁻¹ := by ring
    rw [hexp_simpl]
    have h_sub_div : ((seqA (n + 1)) ^ (-(n : ℝ)⁻¹) - (seqA n) ^ (-(n : ℝ)⁻¹)) / (-(n : ℝ)⁻¹) =
        (n : ℝ) * ((seqA n) ^ (-(n : ℝ)⁻¹) - (seqA (n + 1)) ^ (-(n : ℝ)⁻¹)) := by
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn_ne]
      ring
    rw [h_sub_div]
    have h_an : (seqA n) ^ (-(n : ℝ)⁻¹) = Real.exp (-((n : ℝ) ^ 2)) := by
      dsimp [seqA]
      rw [← Real.exp_mul]
      congr 1
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn_ne]
    have h_nonneg : 0 ≤ (seqA (n + 1)) ^ (-(n : ℝ)⁻¹) :=
      Real.rpow_nonneg (le_of_lt (seqA_pos (n + 1))) _
    nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  calc
    ∫ t in seqA n..seqA (n + 1), stepRad t ^ 2
        ≤ C * ∫ t in seqA n..seqA (n + 1), t ^ (-1 - (n : ℝ)⁻¹) := by
          rwa [intervalIntegral.integral_const_mul] at hint_le
    _ ≤ C * ((n : ℝ) * Real.exp (-((n : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left hrpow_eval hC_nn
    _ = (n : ℝ) * Real.exp (1 - (3 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1)) := by
          dsimp [C]
          rw [mul_left_comm, ← Real.exp_add]
          ring_nf

private lemma summable_stepRad_bound :
    Summable (fun n : ℕ ↦ (n : ℝ) * Real.exp (1 - (3 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1))) := by
  rw [← summable_nat_add_iff 3]
  have hsum_inv2 : Summable (fun n : ℕ ↦ Real.exp 1 * (1 / ((n + 3 : ℕ) : ℝ) ^ 2)) := by
    have hbase : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2)) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    exact ((summable_nat_add_iff 3).mpr hbase).mul_left (Real.exp 1)
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hsum_inv2
  set m : ℕ := n + 3
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast (by omega : 3 ≤ m)
  have hm_pos : (0 : ℝ) < m := by linarith
  have hexp_le : 1 - (3 / 2 : ℝ) * (m : ℝ) * ((m : ℝ) - 1) ≤ 1 - 3 * (m : ℝ) := by
    nlinarith
  have hm_le_exp : (m : ℝ) ≤ Real.exp (m : ℝ) := by
    linarith [Real.add_one_le_exp (m : ℝ)]
  have hexp_3 : Real.exp (-(3 * (m : ℝ))) = ((Real.exp (m : ℝ))⁻¹) ^ 3 := by
    rw [show -(3 * (m : ℝ)) = (3 : ℕ) * (-(m : ℝ)) by ring, Real.exp_nat_mul, Real.exp_neg,
      inv_pow]
  have hinv_le : (Real.exp (m : ℝ))⁻¹ ≤ (m : ℝ)⁻¹ :=
    inv_anti₀ hm_pos hm_le_exp
  have hpow_le : ((Real.exp (m : ℝ))⁻¹) ^ 3 ≤ ((m : ℝ)⁻¹) ^ 3 :=
    pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_nonneg _)) hinv_le 3
  calc
    (m : ℝ) * Real.exp (1 - (3 / 2 : ℝ) * (m : ℝ) * ((m : ℝ) - 1))
        ≤ (m : ℝ) * Real.exp (1 - 3 * (m : ℝ)) := by
          gcongr
    _ = Real.exp 1 * ((m : ℝ) * Real.exp (-(3 * (m : ℝ)))) := by
          rw [sub_eq_add_neg, Real.exp_add]
          ring
    _ = Real.exp 1 * ((m : ℝ) * ((Real.exp (m : ℝ))⁻¹) ^ 3) := by rw [hexp_3]
    _ ≤ Real.exp 1 * ((m : ℝ) * ((m : ℝ)⁻¹) ^ 3) := by gcongr
    _ = Real.exp 1 * (1 / (m : ℝ) ^ 2) := by
          have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
          field_simp [hm_ne]

private lemma stepRad_memLp : MemLp stepRad 2 (volume.restrict (Ioi 0)) := by
  have hR_cont : ContinuousOn stepRad (Ici 0) :=
    Real.continuous_exp.comp_continuousOn stepInt_continuousOn_Ici.neg
  have hR_meas : AEStronglyMeasurable stepRad (volume.restrict (Ioi 0)) :=
    (hR_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  refine (memLp_two_iff_integrable_sq hR_meas).mpr ?_
  have hsplit : Ioi (0 : ℝ) = Ioc 0 (seqA 1) ∪ Ioi (seqA 1) :=
    (Ioc_union_Ioi_eq_Ioi (le_of_lt (seqA_pos 1))).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hcont : ContinuousOn (fun x ↦ stepRad x ^ 2) (Icc 0 (seqA 1)) :=
      (hR_cont.mono Icc_subset_Ici_self).pow 2
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · set f : ℕ → ℝ := fun n ↦ (n : ℝ) * Real.exp (1 - (3 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1))
    set I : ℝ := ∑' n : ℕ, f n
    have hfi :
        ∀ k : ℕ, IntegrableOn (fun x ↦ stepRad x ^ 2) (Ioc (seqA 1) (seqA (k + 1))) volume := by
      intro k
      have hsub : Icc (seqA 1) (seqA (k + 1)) ⊆ Ici 0 :=
        fun t ht ↦ (le_of_lt (seqA_pos 1)).trans ht.1
      exact ((hR_cont.mono hsub).pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have htb : Filter.Tendsto (fun k : ℕ ↦ seqA (k + 1)) atTop atTop :=
      seqA_tendsto.comp (tendsto_add_atTop_nat 1)
    have hbound : ∀ᶠ k : ℕ in atTop,
        (∫ x in seqA 1..seqA (k + 1), ‖stepRad x ^ 2‖) ≤ I := by
      refine Eventually.of_forall fun k ↦ ?_
      have hnorm_eq : ∫ x in seqA 1..seqA (k + 1), ‖stepRad x ^ 2‖ =
          ∫ x in seqA 1..seqA (k + 1), stepRad x ^ 2 := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        exact Real.norm_of_nonneg (sq_nonneg _)
      rw [hnorm_eq]
      have hsum_eq : ∀ m : ℕ, ∫ x in seqA 1..seqA (m + 1), stepRad x ^ 2 =
          ∑ j ∈ Finset.Ico 1 (m + 1), ∫ x in seqA j..seqA (j + 1), stepRad x ^ 2 := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
            have hadd : ∫ x in seqA 1..seqA (m + 2), stepRad x ^ 2 =
                (∫ x in seqA 1..seqA (m + 1), stepRad x ^ 2) +
                ∫ x in seqA (m + 1)..seqA (m + 2), stepRad x ^ 2 := by
              have hsub1 : uIcc (seqA 1) (seqA (m + 1)) ⊆ Ici 0 := by
                rw [uIcc_of_le (seqA_strictMono.monotone (by omega : 1 ≤ m + 1))]
                exact fun t ht ↦ (le_of_lt (seqA_pos 1)).trans ht.1
              have hsub2 : uIcc (seqA (m + 1)) (seqA (m + 2)) ⊆ Ici 0 := by
                rw [uIcc_of_le (le_of_lt (seqA_strictMono (Nat.lt_succ_self (m + 1))))]
                exact fun t ht ↦ (le_of_lt (seqA_pos (m + 1))).trans ht.1
              exact (intervalIntegral.integral_add_adjacent_intervals
                ((hR_cont.mono hsub1).pow 2).intervalIntegrable
                ((hR_cont.mono hsub2).pow 2).intervalIntegrable).symm
            rw [hadd, ihm, Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
      rw [hsum_eq k]
      have hterm_le : ∑ j ∈ Finset.Ico 1 (k + 1), ∫ x in seqA j..seqA (j + 1), stepRad x ^ 2 ≤
          ∑ j ∈ Finset.Ico 1 (k + 1), f j :=
        Finset.sum_le_sum fun j hj ↦ stepRad_sq_interval_le (Finset.mem_Ico.mp hj).1
      exact hterm_le.trans (summable_stepRad_bound.sum_le_tsum (Finset.Ico 1 (k + 1))
        fun j _ ↦ by dsimp [f]; positivity)
    exact integrableOn_Ioi_of_intervalIntegral_norm_bounded I (seqA 1) hfi htb hbound

/-- Existence of potentials realizing any eigenvalue $\lambda \in \mathbb{R}$ and boundary angle
$\phi_0 \in \mathbb{R}$ (in particular $\phi_0 \in [0, \pi)$) at the critical decay threshold
$A = \frac{1}{2}$. -/
theorem theorem_1_2_eq (φ₀ lam : ℝ) :
    ∃ p q : ℝ → ℝ,
      MemLp p 2 (volume.restrict (Ioi 0)) ∧
      MemLp q 2 (volume.restrict (Ioi 0)) ∧
      LocallyIntegrableOn p (Ici 0) volume ∧
      LocallyIntegrableOn q (Ici 0) volume ∧
      Filter.Tendsto (fun x ↦ x * potRadius p q x) atTop (𝓝 (1 / 2)) ∧
      Filter.limsup (fun x : ℝ ↦ (x * potRadius p q x : EReal)) atTop = ((1 / 2 : ℝ) : EReal) ∧
      Filter.limsup (fun x ↦ x * potRadius p q x) atTop = (1 / 2 : ℝ) ∧
      IsDiracEigenvalue p q φ₀ lam := by
  let φ : ℝ → ℝ := fun x ↦ -2 * lam * x + 2 * φ₀
  let p : ℝ → ℝ := fun x ↦ stepPot x * Real.sin (φ x)
  let q : ℝ → ℝ := fun x ↦ stepPot x * Real.cos (φ x)
  have hφ_cont : Continuous φ := (continuous_const.mul continuous_id).add continuous_const
  have hsin_cont : Continuous (fun x ↦ Real.sin (φ x)) := Real.continuous_sin.comp hφ_cont
  have hcos_cont : Continuous (fun x ↦ Real.cos (φ x)) := Real.continuous_cos.comp hφ_cont
  have hp_mem : MemLp p 2 (volume.restrict (Ioi 0)) := by
    have hae_p : AEStronglyMeasurable p (volume.restrict (Ioi 0)) :=
      stepPot_memLp.aestronglyMeasurable.mul
        (hsin_cont.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
    refine stepPot_memLp.of_le hae_p ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hq_mem : MemLp q 2 (volume.restrict (Ioi 0)) := by
    have hae_q : AEStronglyMeasurable q (volume.restrict (Ioi 0)) :=
      stepPot_memLp.aestronglyMeasurable.mul
        (hcos_cont.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
    refine stepPot_memLp.of_le hae_q ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hp_loc : LocallyIntegrableOn p (Ici 0) volume :=
    locallyIntegrableOn_Ici_of_memLp_Ioi hp_mem
  have hq_loc : LocallyIntegrableOn q (Ici 0) volume :=
    locallyIntegrableOn_Ici_of_memLp_Ioi hq_mem
  have htend : Filter.Tendsto (fun x ↦ x * potRadius p q x) atTop (𝓝 (1 / 2)) := by
    have heq : (fun x ↦ x * potRadius p q x) = fun x ↦ x * stepPot x := by
      ext x
      dsimp [p, q]
      rw [potRadius_polar, abs_of_nonneg (stepPot_nonneg x)]
    simpa [heq] using tendsto_mul_stepPot
  have hlim_ereal :
      Filter.limsup (fun x : ℝ ↦ (x * potRadius p q x : EReal)) atTop = ((1 / 2 : ℝ) : EReal) :=
    (EReal.tendsto_coe.mpr htend).limsup_eq
  have hlim_real : Filter.limsup (fun x ↦ x * potRadius p q x) atTop = (1 / 2 : ℝ) :=
    htend.limsup_eq
  let θ : ℝ → ℝ := fun x ↦ -lam * x + φ₀
  let u : ℝ → ℝ := fun x ↦ stepRad x * Real.cos (θ x)
  let v : ℝ → ℝ := fun x ↦ stepRad x * Real.sin (θ x)
  have hR_cont : ContinuousOn stepRad (Ici 0) :=
    Real.continuous_exp.comp_continuousOn stepInt_continuousOn_Ici.neg
  have hu_cont : ContinuousOn u (Ici 0) :=
    hR_cont.mul (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add
      continuous_const)).continuousOn
  have hv_cont : ContinuousOn v (Ici 0) :=
    hR_cont.mul (Real.continuous_sin.comp ((continuous_const.mul continuous_id).add
      continuous_const)).continuousOn
  have hsol : IsDiracSol p q lam u v := by
    rw [isDiracSol_iff]
    refine ⟨hu_cont, hv_cont, fun x hx ↦ ?_⟩
    have hsub : uIcc (0 : ℝ) x ⊆ Ici 0 := by rw [uIcc_of_le hx]; exact Icc_subset_Ici_self
    have hp_ii : IntervalIntegrable p volume 0 x :=
      ((hp_loc.mono_set hsub).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
    have hq_ii : IntervalIntegrable q volume 0 x :=
      ((hq_loc.mono_set hsub).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
    have hu_c : ContinuousOn u (uIcc 0 x) := hu_cont.mono hsub
    have hv_c : ContinuousOn v (uIcc 0 x) := hv_cont.mono hsub
    have hf_ii : IntervalIntegrable (fun t ↦ (lam - p t) * v t - q t * u t) volume 0 x := by
      have h1 : IntervalIntegrable (fun t ↦ lam * v t) volume 0 x :=
        (continuousOn_const.mul hv_c).intervalIntegrable
      have h2 : IntervalIntegrable (fun t ↦ p t * v t) volume 0 x :=
        hp_ii.mul_continuousOn hv_c
      have h3 : IntervalIntegrable (fun t ↦ q t * u t) volume 0 x :=
        hq_ii.mul_continuousOn hu_c
      have h_eq : (fun t ↦ (lam - p t) * v t - q t * u t) =
          fun t ↦ lam * v t - p t * v t - q t * u t := by ext t; ring
      rw [h_eq]
      exact (h1.sub h2).sub h3
    have hg_ii : IntervalIntegrable (fun t ↦ -(lam + p t) * u t + q t * v t) volume 0 x := by
      have h1 : IntervalIntegrable (fun t ↦ -lam * u t) volume 0 x :=
        (continuousOn_const.mul hu_c).intervalIntegrable
      have h2 : IntervalIntegrable (fun t ↦ p t * u t) volume 0 x :=
        hp_ii.mul_continuousOn hu_c
      have h3 : IntervalIntegrable (fun t ↦ q t * v t) volume 0 x :=
        hq_ii.mul_continuousOn hv_c
      have h_eq : (fun t ↦ -(lam + p t) * u t + q t * v t) =
          fun t ↦ -lam * u t - p t * u t + q t * v t := by ext t; ring
      rw [h_eq]
      exact (h1.sub h2).add h3
    have hJ_ii : IntervalIntegrable stepPot volume 0 x := stepPot_intervalIntegrable le_rfl hx
    have hJ_ac : AbsolutelyContinuousOnInterval stepInt 0 x :=
      hJ_ii.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    have hexp_lip : LipschitzOnWith 1 Real.exp (Iic 0) := by
      refine lipschitzOnWith_iff_norm_sub_le.mpr fun a ha b hb ↦ ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, NNReal.coe_one, one_mul]
      have hconv :=
        Convex.norm_image_sub_le_of_norm_deriv_le (fun y _ ↦ Real.differentiableAt_exp)
          (fun y hy ↦ by
            rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_nonneg _)]
            exact Real.exp_le_one_iff.mpr hy) (convex_Iic 0) hb ha
      simpa only [Real.norm_eq_abs, one_mul] using hconv
    have hR_ac : AbsolutelyContinuousOnInterval stepRad 0 x := by
      refine hexp_lip.comp_absolutelyContinuousOnInterval (fun t ht ↦ ?_) hJ_ac.neg
      rw [uIcc_of_le hx] at ht
      exact neg_nonpos.mpr (stepInt_nonneg ht.1)
    have hθ_lip : LipschitzWith (Real.toNNReal |lam|) θ := by
      refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
      rw [Real.coe_toNNReal _ (abs_nonneg _), Real.dist_eq, Real.dist_eq]
      have : -lam * a + φ₀ - (-lam * b + φ₀) = (-lam) * (a - b) := by ring
      rw [this, abs_mul, abs_neg]
    have hid_ac : AbsolutelyContinuousOnInterval id 0 x :=
      (LipschitzWith.id).lipschitzOnWith.absolutelyContinuousOnInterval
    have hcos_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.cos (θ t)) 0 x :=
      (Real.lipschitzWith_cos.comp hθ_lip).comp_absolutelyContinuousOnInterval hid_ac
    have hsin_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.sin (θ t)) 0 x :=
      (Real.lipschitzWith_sin.comp hθ_lip).comp_absolutelyContinuousOnInterval hid_ac
    have hu_ac : AbsolutelyContinuousOnInterval u 0 x := hR_ac.mul hcos_ac
    have hv_ac : AbsolutelyContinuousOnInterval v 0 x := hR_ac.mul hsin_ac
    have hae_deriv : ∀ᵐ t, t ∈ uIoc (0 : ℝ) x →
        HasDerivAt u ((lam - p t) * v t - q t * u t) t ∧
        HasDerivAt v (-(lam + p t) * u t + q t * v t) t := by
      filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hJ_ii] with t ht hmem
      have hJ_d : HasDerivAt stepInt (stepPot t) t := ht (uIoc_subset_uIcc hmem) 0 left_mem_uIcc
      have hR_d : HasDerivAt stepRad (-stepPot t * stepRad t) t :=
        ((hJ_d.neg).exp).congr_deriv (by dsimp [stepRad]; ring)
      have hθ_d : HasDerivAt θ (-lam) t :=
        (((hasDerivAt_id t).const_mul (-lam)).add_const φ₀).congr_deriv (mul_one (-lam))
      have h2 : 2 * θ t - φ t = 0 := by dsimp [θ, φ]; ring
      obtain ⟨hr_id, ht_id⟩ := prufer_polar_potential_eq (stepPot t) (φ t) (θ t)
      have hr_eq : -stepPot t * stepRad t =
          (-q t * Real.cos (2 * θ t) - p t * Real.sin (2 * θ t)) * stepRad t := by
        dsimp [p, q]
        rw [hr_id, h2, Real.cos_zero]
        ring
      have ht_eq : -lam = -lam + q t * Real.sin (2 * θ t) - p t * Real.cos (2 * θ t) := by
        have hsub' : q t * Real.sin (2 * θ t) - p t * Real.cos (2 * θ t) =
            (stepPot t * Real.cos (φ t)) * Real.sin (2 * θ t) -
            (stepPot t * Real.sin (φ t)) * Real.cos (2 * θ t) := rfl
        have hsub0 : q t * Real.sin (2 * θ t) - p t * Real.cos (2 * θ t) = 0 := by
          rw [hsub', ht_id, h2, Real.sin_zero, mul_zero]
        linarith
      exact prufer_hasDerivAt_dirac hR_d hθ_d hr_eq ht_eq
    have hu_eq : u x - u 0 = ∫ t in (0 : ℝ)..x, ((lam - p t) * v t - q t * u t) := by
      rw [← hu_ac.integral_deriv_eq_sub]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae_deriv] with t ht hmem
      exact (ht hmem).1.deriv
    have hv_eq : v x - v 0 = ∫ t in (0 : ℝ)..x, (-(lam + p t) * u t + q t * v t) := by
      rw [← hv_ac.integral_deriv_eq_sub]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae_deriv] with t ht hmem
      exact (ht hmem).2.deriv
    exact ⟨hf_ii, hg_ii, hu_eq, hv_eq⟩
  have hbc : SatisfiesDiracBC φ₀ u v := by
    rw [satisfiesDiracBC_iff]
    dsimp [u, v, θ]
    simp only [mul_zero, zero_add]
    ring
  have hne : u 0 ≠ 0 ∨ v 0 ≠ 0 := by
    by_contra h0
    push Not at h0
    have hR0 : stepRad 0 = 1 := by simp [stepRad, stepInt]
    have hθ0 : θ 0 = φ₀ := by simp [θ]
    have hsq : u 0 ^ 2 + v 0 ^ 2 = 1 := by
      dsimp [u, v]
      rw [hR0, hθ0]
      nlinarith [Real.cos_sq_add_sin_sq φ₀]
    rw [h0.1, h0.2] at hsq
    norm_num at hsq
  have hprufer : IsPruferVars u v stepRad θ := by
    rw [isPruferVars_iff]
    intro x _
    exact ⟨Real.exp_pos _, rfl, rfl⟩
  have heig : IsDiracEigenvalue p q φ₀ lam :=
    (proposition_2_1 hp_loc hq_loc hsol hbc hne hprufer).mpr stepRad_memLp
  exact ⟨p, q, hp_mem, hq_mem, hp_loc, hq_loc, htend, hlim_ereal, hlim_real, heig⟩

/-- Existence of potentials realizing any eigenvalue $\lambda \in \mathbb{R}$ and boundary angle
$\phi_0 \in \mathbb{R}$ (in particular $\phi_0 \in [0, \pi)$) for any asymptotic decay rate
$A \ge \frac{1}{2}$. -/
theorem theorem_1_2 (φ₀ lam : ℝ) {A : ℝ} (hA : 1 / 2 ≤ A) :
    ∃ p q : ℝ → ℝ,
      MemLp p 2 (volume.restrict (Ioi 0)) ∧
      MemLp q 2 (volume.restrict (Ioi 0)) ∧
      LocallyIntegrableOn p (Ici 0) volume ∧
      LocallyIntegrableOn q (Ici 0) volume ∧
      Filter.Tendsto (fun x ↦ x * potRadius p q x) atTop (𝓝 A) ∧
      Filter.limsup (fun x : ℝ ↦ (x * potRadius p q x : EReal)) atTop = (A : EReal) ∧
      Filter.limsup (fun x ↦ x * potRadius p q x) atTop = A ∧
      IsDiracEigenvalue p q φ₀ lam := by
  rcases lt_or_eq_of_le hA with hgt | rfl
  · obtain ⟨p, q, _, _, hpm, hqm, hpl, hql, ht, hle, hlr, heig⟩ := theorem_1_2_gt φ₀ lam hgt
    exact ⟨p, q, hpm, hqm, hpl, hql, ht, hle, hlr, heig⟩
  · exact theorem_1_2_eq φ₀ lam

end Papers.arxiv_2312_15866
