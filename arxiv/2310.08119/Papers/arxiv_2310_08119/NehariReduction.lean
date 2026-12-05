module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bobo Hua, Wendi Xu, "The existence of
   ground state solutions for nonlinear p-Laplacian equations on lattice graphs",
   arXiv:2310.08119, https://arxiv.org/abs/2310.08119v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08119.VariationalFunctional

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Nehari Manifold Reduction, Radial Projection Homeomorphism, and Reduced Functional Smoothness

This module formalizes the Nehari manifold reduction framework on the weighted energy space $E$:
ray maximization along positive half-lines, uniform positive lower bounds on the unit sphere $S$ and
compact upper bounds on radial scales, continuity of the radial Nehari projection and the
homeomorphism $S \simeq_t \mathcal{N}$, and $C^1$ regularity of the reduced functional
$\hat{\Psi} = \Phi \circ \hat{m}$ on $E \setminus \{0\}$.

## Main declarations

* `sphere_ne_zero`, `lpReal_rpow_eq_tsum`, `memℓp_energySpace`, `tsum_abs_rpow_le_energy`:
  sphere nonzero criterion and $L^p$/$L^r$ embedding norm bounds for $E$.
* `rayEnergy`, `hasDerivAt_rayEnergy`, `raySlopeFactor`, `energyDeriv_smul_eq_raySlopeFactor`,
  `strictAntiOn_raySlopeFactor`, `existsUnique_rayScale`, `rayScale`,
  `existsUnique_isMaxOn_rayEnergy`, `exists_pos_le_rayScale_sphere`,
  `exists_rayScale_le_of_isCompact`: ray maximization along $(0, \infty) w$ and uniform bounds on
  $S$ and compact subsets of $S$.
* `hatNehariProj`, `continuousOn_rayScale`, `continuousOn_hatNehariProj`, `nehariHomeo`:
  radial Nehari projection $\hat{m} : E \setminus \{0\} \to \mathcal{N}$ and homeomorphism
  $S \simeq_t \mathcal{N}$.
* `hatPsi`, `hatPsi_eq_iInf_sphere`, `hatPsiDeriv`, `hasFDerivAt_hatPsi`, `contDiffOn_hatPsi`:
  $C^1$ regularity and derivative formula for $\hat{\Psi}$ on $E \setminus \{0\}$.

## Source correspondence

Corresponds to `p-laplacian.tex` (Section 3, lines 368--527):
* Prop `\label{3.1 }`: `existsUnique_isMaxOn_rayEnergy`, `existsUnique_rayScale`, `rayScale`,
  `rayEnergy_le_rayScale`, `exists_pos_le_rayScale_sphere`, `exists_rayScale_le_of_isCompact`.
* Remark `\label{rm3.2}` and Prop `\label{3.2}`: `hatNehariProj`, `continuousOn_hatNehariProj`,
  `nehariHomeo`.
* Prop `\label{prop3.4}`: `hatPsi`, `hatPsiDeriv`, `hasFDerivAt_hatPsi`, `contDiffOn_hatPsi`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2310_08119

section RayMaximization

variable {N : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} {hp : 1 ≤ p} {hV : ∀ x, 0 < V x}

/-- Energy along the ray `s ↦ s • w` for `w ∈ E`. -/
def rayEnergy (f : LatticeVertex N → ℝ → ℝ) (w : EnergySpace N V p hp hV) (s : ℝ) : ℝ :=
  energyFunctional f (s • w)

/-- Unfolding formula for `rayEnergy`. -/
theorem rayEnergy_def (f : LatticeVertex N → ℝ → ℝ) (w : EnergySpace N V p hp hV) (s : ℝ) :
    rayEnergy f w s = energyFunctional f (s • w) := by rfl

/-- At `s = 0`, `rayEnergy f w 0 = 0`. -/
@[simp] theorem rayEnergy_zero (f : LatticeVertex N → ℝ → ℝ) (w : EnergySpace N V p hp hV) :
    rayEnergy f w 0 = 0 := by rw [rayEnergy_def, zero_smul, energyFunctional_zero]

/-- At `s = 1`, `rayEnergy f w 1 = energyFunctional f w`. -/
@[simp] theorem rayEnergy_one (f : LatticeVertex N → ℝ → ℝ) (w : EnergySpace N V p hp hV) :
    rayEnergy f w 1 = energyFunctional f w := by rw [rayEnergy_def, one_smul]

/-- Derivative of `s ↦ rayEnergy f w s` at `s : ℝ`. -/
theorem hasDerivAt_rayEnergy (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    (w : EnergySpace N V p hp hV) (s : ℝ) :
    HasDerivAt (rayEnergy f w) (energyDeriv hp₁ hV_lb hA1 hA3 (s • w) w) s := by
  rw [show rayEnergy f w = fun t ↦ energyFunctional f (t • w) from funext (rayEnergy_def f w)]
  exact (hasFDerivAt_energyFunctional hp₁ hV_lb hA1 hA3 (s • w)).comp_hasDerivAt s
    (by simpa only [one_smul] using (hasDerivAt_id' s).smul_const w)

/-- Normalized radial slope factor `‖w‖ ^ p - ∑' x, (|f(x, s w(x))| / |s w(x)|^(p-1)) |w(x)|^p`.
-/
def raySlopeFactor {N : ℕ} {V : LatticeVertex N → ℝ} (p : ℝ) {hp : 1 ≤ p} {hV : ∀ x, 0 < V x}
    (f : LatticeVertex N → ℝ → ℝ) (w : EnergySpace N V p hp hV) (s : ℝ) : ℝ :=
  ‖w‖ ^ p - ∑' x : LatticeVertex N, (|f x (s * w x)| / |s * w x| ^ (p - 1)) * |w x| ^ p

/-- Unfolding formula for `raySlopeFactor`. -/
theorem raySlopeFactor_def (f : LatticeVertex N → ℝ → ℝ) (w : EnergySpace N V p hp hV) (s : ℝ) :
    raySlopeFactor p f w s =
      ‖w‖ ^ p - ∑' x : LatticeVertex N,
        (|f x (s * w x)| / |s * w x| ^ (p - 1)) * |w x| ^ p := by rfl

private lemma rpow_sub_one_mul_self {r : ℝ} (hr : 0 < r) : r ^ (p - 1) * r = r ^ p := by
  calc r ^ (p - 1) * r = r ^ (p - 1) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = r ^ ((p - 1) + 1) := (Real.rpow_add hr _ _).symm
    _ = r ^ p := by ring_nf

private lemma exists_ne_zero_of_ne_zero {w : EnergySpace N V p hp hV} (hw : w ≠ 0) :
    ∃ x : LatticeVertex N, w x ≠ 0 := by
  by_contra! hz; exact hw (EnergySpace.ext (funext hz))

/-- Any element of the unit sphere `Metric.sphere 0 1` in `E` is nonzero. -/
theorem sphere_ne_zero {w : EnergySpace N V p hp hV}
    (hw : w ∈ Metric.sphere (0 : EnergySpace N V p hp hV) 1) : w ≠ 0 := fun h0 ↦ by
  have h1 := mem_sphere_zero_iff_norm.mp hw; simp [h0] at h1

/-- Relation between the `lpReal (LatticeVertex N) r` norm power and the coordinate `tsum`. -/
theorem lpReal_rpow_eq_tsum {r : ℝ} (hr0 : 0 < r) (w : EnergySpace N V p hp hV)
    (hw : Memℓp (⇑w) (ENNReal.ofReal r)) :
    ‖(⟨⇑w, hw⟩ : lpReal (LatticeVertex N) r)‖ ^ r = ∑' x : LatticeVertex N, |w x| ^ r := by
  have hr_tr : 0 < (ENNReal.ofReal r).toReal := (ENNReal.toReal_ofReal hr0.le).symm ▸ hr0
  simpa [ENNReal.toReal_ofReal hr0.le, Real.norm_eq_abs] using
    lp.norm_rpow_eq_tsum hr_tr ⟨⇑w, hw⟩

private lemma raySlopeFactor_term_mul (hp₁ : 1 < p) {f : LatticeVertex N → ℝ → ℝ}
    (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f) (w : EnergySpace N V p hp hV)
    {s : ℝ} (hs : 0 < s) (x : LatticeVertex N) :
    s ^ (p - 1) * ((|f x (s * w x)| / |s * w x| ^ (p - 1)) * |w x| ^ p) =
      f x (s * w x) * w x := by
  have hp0 : 0 < p := zero_lt_one.trans hp₁
  have hsp : s ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hs (p - 1)).ne'
  rcases lt_trichotomy (w x) 0 with hx | hx | hx
  · have hnx : 0 < -w x := neg_pos.mpr hx
    have hsw : s * w x < 0 := mul_neg_of_pos_of_neg hs hx
    have hfn : f x (s * w x) < 0 := f_neg_of_A3_A4 hA3 hA4 x hsw
    have hnwp : (-w x) ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hnx (p - 1)).ne'
    rw [abs_of_neg hfn, abs_of_neg hsw, abs_of_neg hx, show -(s * w x) = s * (-w x) by ring,
      Real.mul_rpow hs.le hnx.le, show (-w x) ^ p = (-w x) ^ (p - 1) * (-w x) from
        (rpow_sub_one_mul_self hnx).symm]
    calc s ^ (p - 1) * ((-f x (s * w x) / (s ^ (p - 1) * (-w x) ^ (p - 1))) *
          ((-w x) ^ (p - 1) * -w x))
        = (s ^ (p - 1) / s ^ (p - 1)) * ((-w x) ^ (p - 1) / (-w x) ^ (p - 1)) *
          ((-f x (s * w x)) * -w x) := by ring
      _ = f x (s * w x) * w x := by rw [div_self hsp, div_self hnwp]; ring
  · simp [hx, Real.zero_rpow hp0.ne']
  · have hsw : 0 < s * w x := mul_pos hs hx
    have hfp : 0 < f x (s * w x) := f_pos_of_A3_A4 hA3 hA4 x hsw
    have hwp : (w x) ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hx (p - 1)).ne'
    rw [abs_of_pos hfp, abs_of_pos hsw, abs_of_pos hx, Real.mul_rpow hs.le hx.le,
      show (w x) ^ p = (w x) ^ (p - 1) * (w x) from (rpow_sub_one_mul_self hx).symm]
    calc s ^ (p - 1) * ((f x (s * w x) / (s ^ (p - 1) * w x ^ (p - 1))) *
          (w x ^ (p - 1) * w x))
        = (s ^ (p - 1) / s ^ (p - 1)) * (w x ^ (p - 1) / w x ^ (p - 1)) *
          (f x (s * w x) * w x) := by ring
      _ = f x (s * w x) * w x := by rw [div_self hsp, div_self hwp]; ring

/-- Summability of the nonlinear ratio series defining `raySlopeFactor` for `0 < s`. -/
theorem summable_raySlopeFactor_term (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    (hA4 : AssumptionA4 N p f) (w : EnergySpace N V p hp hV) {s : ℝ} (hs : 0 < s) :
    Summable (fun x : LatticeVertex N ↦ (|f x (s * w x)| / |s * w x| ^ (p - 1)) * |w x| ^ p) := by
  have hsp : s ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hs (p - 1)).ne'
  have heq : (fun x : LatticeVertex N ↦ (|f x (s * w x)| / |s * w x| ^ (p - 1)) * |w x| ^ p) =
      fun x ↦ (s ^ (p - 1))⁻¹ * (f x ((s • w) x) * w x) := by
    ext x; rw [EnergySpace.smul_apply, ← raySlopeFactor_term_mul hp₁ hA3 hA4 w hs x,
      inv_mul_cancel_left₀ hsp]
  rw [heq]; exact (summable_f_mul hp₁ hV_lb hA1 hA3 (s • w) w).mul_left _

/-- Decomposition `energyDeriv ... (s • w) w = s ^ (p - 1) * raySlopeFactor p f w s` for `0 < s`.
-/
theorem energyDeriv_smul_eq_raySlopeFactor (hp₁ : 1 < p)
    (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x) {f : LatticeVertex N → ℝ → ℝ}
    (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f)
    (w : EnergySpace N V p hp hV) {s : ℝ} (hs : 0 < s) :
    energyDeriv hp₁ hV_lb hA1 hA3 (s • w) w = s ^ (p - 1) * raySlopeFactor p f w s := by
  have hkin : kineticDeriv hp₁ (s • w) w = s ^ (p - 1) * ‖w‖ ^ p := by
    have hself := kineticDeriv_self hp₁ (s • w)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, Real.mul_rpow hs.le (norm_nonneg w),
      map_smul, smul_eq_mul, ← rpow_sub_one_mul_self hs] at hself
    exact mul_left_cancel₀ hs.ne' (hself.trans (by ring))
  have hpot : potentialDeriv hp₁ hV_lb hA1 hA3 (s • w) w = s ^ (p - 1) *
      ∑' x : LatticeVertex N, (|f x (s * w x)| / |s * w x| ^ (p - 1)) * |w x| ^ p := by
    rw [potentialDeriv_apply, ← tsum_mul_left]
    exact tsum_congr fun x ↦ by
      rw [EnergySpace.smul_apply, raySlopeFactor_term_mul hp₁ hA3 hA4 w hs x]
  rw [energyDeriv_def, sub_apply, hkin, hpot, ← mul_sub, raySlopeFactor_def]

private lemma raySlopeFactor_term_strictMono {f : LatticeVertex N → ℝ → ℝ}
    (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f) {w : EnergySpace N V p hp hV}
    {x : LatticeVertex N} (hx : w x ≠ 0) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (h12 : s₁ < s₂) :
    (|f x (s₁ * w x)| / |s₁ * w x| ^ (p - 1)) * |w x| ^ p <
      (|f x (s₂ * w x)| / |s₂ * w x| ^ (p - 1)) * |w x| ^ p := by
  have hA4_x := (assumptionA4_def N p f).mp hA4 x
  refine mul_lt_mul_of_pos_right ?_ (Real.rpow_pos_of_pos (abs_pos.mpr hx) p)
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have h2 := mul_neg_of_pos_of_neg hs₂ hneg; have h1 := mul_neg_of_pos_of_neg hs₁ hneg
    rw [abs_of_neg (f_neg_of_A3_A4 hA3 hA4 x h1), abs_of_neg (f_neg_of_A3_A4 hA3 hA4 x h2),
      neg_div, neg_div, neg_lt_neg_iff]
    exact hA4_x.1 h2 h1 (mul_lt_mul_of_neg_right h12 hneg)
  · have h1 := mul_pos hs₁ hpos; have h2 := mul_pos hs₂ hpos
    rw [abs_of_pos (f_pos_of_A3_A4 hA3 hA4 x h1), abs_of_pos (f_pos_of_A3_A4 hA3 hA4 x h2)]
    exact hA4_x.2 h1 h2 (mul_lt_mul_of_pos_right h12 hpos)

/-- For `w ≠ 0`, `s ↦ raySlopeFactor p f w s` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_raySlopeFactor (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    (hA4 : AssumptionA4 N p f) {w : EnergySpace N V p hp hV} (hw : w ≠ 0) :
    StrictAntiOn (raySlopeFactor p f w) (Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ h12
  obtain ⟨x₀, hx₀⟩ := exists_ne_zero_of_ne_zero hw
  have hsum1 := summable_raySlopeFactor_term hp₁ hV_lb hA1 hA3 hA4 w hs₁
  have hsum2 := summable_raySlopeFactor_term hp₁ hV_lb hA1 hA3 hA4 w hs₂
  have hsub_pos : 0 < ∑' x : LatticeVertex N,
      ((|f x (s₂ * w x)| / |s₂ * w x| ^ (p - 1)) * |w x| ^ p -
        (|f x (s₁ * w x)| / |s₁ * w x| ^ (p - 1)) * |w x| ^ p) :=
    (sub_pos.mpr (raySlopeFactor_term_strictMono hA3 hA4 hx₀ hs₁ hs₂ h12)).trans_le
      ((hsum2.sub hsum1).le_tsum x₀ fun x _ ↦ sub_nonneg.mpr
        ((eq_or_ne (w x) 0).elim (fun hx ↦ by simp [hx])
          fun hx ↦ (raySlopeFactor_term_strictMono hA3 hA4 hx hs₁ hs₂ h12).le))
  rw [hsum2.tsum_sub hsum1, sub_pos] at hsub_pos
  rw [raySlopeFactor_def, raySlopeFactor_def]; linarith

/-- Every element of `E` lies in `lpReal (LatticeVertex N) p` whenever `V` has positive lower
bound `V₁`. -/
theorem memℓp_energySpace (hp₁ : 1 < p) {V₁ : ℝ} (hV₁ : 0 < V₁)
    (hVb : ∀ x : LatticeVertex N, V₁ ≤ V x) (w : EnergySpace N V p hp hV) :
    Memℓp (⇑w) (ENNReal.ofReal p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp₁
  refine (memℓp_gen_iff ((ENNReal.toReal_ofReal hp0.le).symm ▸ hp0)).mpr ?_
  rw [ENNReal.toReal_ofReal hp0.le]
  exact by simpa [Real.norm_eq_abs, hV₁.ne'] using (w.summable_vert.of_nonneg_of_le
    (fun _ ↦ mul_nonneg hV₁.le (by positivity))
    fun x ↦ mul_le_mul_of_nonneg_right (hVb x) (by positivity)).mul_left V₁⁻¹

/-- Vertex `ℓ^r` norm bound `∑' x, |w x| ^ r ≤ V₁ ^ (-(r / p)) * ‖w‖ ^ r` for `p ≤ r`. -/
theorem tsum_abs_rpow_le_energy (hp₁ : 1 < p) {r : ℝ} (hpr : p ≤ r)
    {V₁ : ℝ} (hV₁ : 0 < V₁) (hVb : ∀ x : LatticeVertex N, V₁ ≤ V x)
    (w : EnergySpace N V p hp hV) :
    ∑' x : LatticeVertex N, |w x| ^ r ≤ V₁ ^ (-(r / p)) * ‖w‖ ^ r := by
  have hp0 : 0 < p := zero_lt_one.trans hp₁
  have hr0 : 0 < r := hp0.trans_le hpr
  have hmem_p := memℓp_energySpace hp₁ hV₁ hVb w
  let wp : lpReal (LatticeVertex N) p := ⟨⇑w, hmem_p⟩
  have hwp_le : ‖wp‖ ≤ V₁ ^ (-(1 / p)) * ‖w‖ := by
    have hle : (V₁ ^ (1 / p) * ‖wp‖) ^ p ≤ ‖w‖ ^ p := by
      rw [Real.mul_rpow (Real.rpow_nonneg hV₁.le _) (lp.norm_nonneg' wp),
        ← Real.rpow_mul hV₁.le, one_div_mul_cancel hp0.ne', Real.rpow_one,
        lpReal_rpow_eq_tsum hp0 w hmem_p, ← tsum_mul_left]
      have hsum_abs : Summable (fun x : LatticeVertex N ↦ |w x| ^ p) := by
        simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
          hmem_p.summable ((ENNReal.toReal_ofReal hp0.le).symm ▸ hp0)
      exact ((hsum_abs.mul_left V₁).tsum_le_tsum
        (fun x ↦ mul_le_mul_of_nonneg_right (hVb x) (by positivity)) w.summable_vert).trans
        (energySpace_vert_tsum_le_norm_rpow w)
    have hpow := (Real.rpow_le_rpow_iff (mul_nonneg (Real.rpow_nonneg hV₁.le _)
      (lp.norm_nonneg' wp)) (norm_nonneg w) hp0).mp hle
    calc ‖wp‖ = V₁ ^ (-(1 / p)) * (V₁ ^ (1 / p) * ‖wp‖) := by
          rw [← mul_assoc, ← Real.rpow_add hV₁, neg_add_cancel, Real.rpow_zero, one_mul]
      _ ≤ V₁ ^ (-(1 / p)) * ‖w‖ := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hV₁.le _)
  calc ∑' x : LatticeVertex N, |w x| ^ r = ‖(⟨⇑w, (lp_embedding hp hpr hmem_p).1⟩ :
        lpReal (LatticeVertex N) r)‖ ^ r := (lpReal_rpow_eq_tsum hr0 w _).symm
    _ ≤ (V₁ ^ (-(1 / p)) * ‖w‖) ^ r := Real.rpow_le_rpow (lp.norm_nonneg' _)
        ((lp_embedding hp hpr hmem_p).2.2.1.trans hwp_le) hr0.le
    _ = V₁ ^ (-(r / p)) * ‖w‖ ^ r := by
        rw [Real.mul_rpow (Real.rpow_nonneg hV₁.le _) (norm_nonneg w), ← Real.rpow_mul hV₁.le]
        congr 2; ring

private lemma raySlopeFactor_lower_bound (hp₁ : 1 < p) {V₁ q ε C : ℝ} (hV₁ : 0 < V₁)
    (hVb : ∀ x : LatticeVertex N, V₁ ≤ V x) (hq : p < q) (hε : 0 < ε) (hC : 0 < C)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    (hA4 : AssumptionA4 N p f) (hbound : ∀ x u, |f x u| ≤ ε * |u| ^ (p - 1) + C * |u| ^ (q - 1))
    (w : EnergySpace N V p hp hV) {s : ℝ} (hs : 0 < s) :
    ‖w‖ ^ p - (ε * V₁⁻¹ * ‖w‖ ^ p + C * s ^ (q - p) * V₁ ^ (-(q / p)) * ‖w‖ ^ q) ≤
      raySlopeFactor p f w s := by
  have hp0 : 0 < p := zero_lt_one.trans hp₁
  have hq0 : 0 < q := hp0.trans hq
  have hmem_p := memℓp_energySpace hp₁ hV₁ hVb w
  have hsum_p : Summable (fun x : LatticeVertex N ↦ |w x| ^ p) := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
      hmem_p.summable ((ENNReal.toReal_ofReal hp0.le).symm ▸ hp0)
  have hsum_q : Summable (fun x : LatticeVertex N ↦ |w x| ^ q) := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le] using
      (lp_embedding hp hq.le hmem_p).1.summable ((ENNReal.toReal_ofReal hq0.le).symm ▸ hq0)
  have hterm : ∀ x : LatticeVertex N, (|f x (s * w x)| / |s * w x| ^ (p - 1)) * |w x| ^ p ≤
      ε * |w x| ^ p + C * s ^ (q - p) * |w x| ^ q := fun x ↦ by
    rcases eq_or_ne (w x) 0 with hx | hx
    · simp [hx, Real.zero_rpow hp0.ne', Real.zero_rpow hq0.ne']
    · have haw : 0 < |w x| := abs_pos.mpr hx
      have hasw : 0 < |s * w x| := by rw [abs_mul, abs_of_pos hs]; exact mul_pos hs haw
      have hdiv_le : |f x (s * w x)| / |s * w x| ^ (p - 1) ≤
          ε + C * s ^ (q - p) * |w x| ^ (q - p) := by
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hasw (p - 1))]
        calc |f x (s * w x)| ≤ ε * |s * w x| ^ (p - 1) + C * |s * w x| ^ (q - 1) := hbound x _
          _ = (ε + C * s ^ (q - p) * |w x| ^ (q - p)) * |s * w x| ^ (p - 1) := by
              rw [abs_mul, abs_of_pos hs, Real.mul_rpow hs.le haw.le,
                Real.mul_rpow hs.le haw.le, ← show s ^ (q - p) * s ^ (p - 1) = s ^ (q - 1) from by
                  rw [← Real.rpow_add hs]; ring_nf,
                ← show |w x| ^ (q - p) * |w x| ^ (p - 1) = |w x| ^ (q - 1) from by
                  rw [← Real.rpow_add haw]; ring_nf]; ring
      calc (|f x (s * w x)| / |s * w x| ^ (p - 1)) * |w x| ^ p
          ≤ (ε + C * s ^ (q - p) * |w x| ^ (q - p)) * |w x| ^ p :=
            mul_le_mul_of_nonneg_right hdiv_le (by positivity)
        _ = ε * |w x| ^ p + C * s ^ (q - p) * |w x| ^ q := by
            rw [← show |w x| ^ (q - p) * |w x| ^ p = |w x| ^ q from by
              rw [← Real.rpow_add haw]; ring_nf]; ring
  have htsum_le := (summable_raySlopeFactor_term hp₁ ⟨V₁, hV₁, hVb⟩ hA1 hA3 hA4 w hs).tsum_le_tsum
    hterm ((hsum_p.mul_left ε).add (hsum_q.mul_left (C * s ^ (q - p))))
  rw [(hsum_p.mul_left ε).tsum_add (hsum_q.mul_left _), tsum_mul_left, tsum_mul_left] at htsum_le
  have hp_le := tsum_abs_rpow_le_energy hp₁ le_rfl hV₁ hVb w
  have hq_le := tsum_abs_rpow_le_energy hp₁ hq.le hV₁ hVb w
  rw [div_self hp0.ne', Real.rpow_neg_one] at hp_le
  rw [raySlopeFactor_def]
  have hsum_bd : ∑' x, (|f x (s * w x)| / |s * w x| ^ (p - 1)) * |w x| ^ p ≤
      ε * V₁⁻¹ * ‖w‖ ^ p + C * s ^ (q - p) * V₁ ^ (-(q / p)) * ‖w‖ ^ q := by
    calc ∑' x, _ ≤ ε * ∑' x, |w x| ^ p + C * s ^ (q - p) * ∑' x, |w x| ^ q := htsum_le
      _ ≤ ε * (V₁⁻¹ * ‖w‖ ^ p) + C * s ^ (q - p) * (V₁ ^ (-(q / p)) * ‖w‖ ^ q) := by gcongr
      _ = _ := by ring
  linarith

private lemma exists_sphere_delta_raySlopeFactor (hp₁ : 1 < p)
    (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x) {f : LatticeVertex N → ℝ → ℝ}
    (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f) :
    ∃ δ > (0 : ℝ), ∀ w : EnergySpace N V p hp hV, ‖w‖ = 1 → ∀ s : ℝ, 0 < s → s ≤ δ →
      (1 / 4 : ℝ) ≤ raySlopeFactor p f w s := by
  obtain ⟨V₁, hV₁, hVb⟩ := hV_lb
  obtain ⟨q, hq, heps⟩ := lemma_epsilon hp₁ hA1 hA3
  obtain ⟨C, hC, hbound⟩ := heps (V₁ / 2) (half_pos hV₁)
  have hqp : 0 < q - p := sub_pos.mpr hq
  let K : ℝ := C * V₁ ^ (-(q / p))
  have hK : 0 < K := by positivity
  let δ : ℝ := (1 / (4 * K)) ^ (1 / (q - p))
  refine ⟨δ, by positivity, fun w hw s hs hsd ↦ ?_⟩
  have hlow := raySlopeFactor_lower_bound hp₁ hV₁ hVb hq (half_pos hV₁) hC hA1 hA3 hA4 hbound w hs
  rw [hw, Real.one_rpow, Real.one_rpow, mul_one, mul_one] at hlow
  have hhalf : (V₁ / 2) * V₁⁻¹ = 1 / 2 := by field_simp [hV₁.ne']
  have hδ_pow : δ ^ (q - p) = 1 / (4 * K) := by
    dsimp [δ]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hqp.ne', Real.rpow_one]
  have hrem : C * s ^ (q - p) * V₁ ^ (-(q / p)) ≤ 1 / 4 := by
    calc C * s ^ (q - p) * V₁ ^ (-(q / p)) = K * s ^ (q - p) := by dsimp [K]; ring
      _ ≤ K * (1 / (4 * K)) := mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow hs.le hsd hqp.le).trans_eq hδ_pow) hK.le
      _ = 1 / 4 := by field_simp [hK.ne']
  linarith [hhalf]

private lemma raySlopeFactor_lt_upper_at (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    (hA4 : AssumptionA4 N p f) (w : EnergySpace N V p hp hV) (x₀ : LatticeVertex N)
    (hx₀ : w x₀ ≠ 0) {s : ℝ} (hs : 0 < s) :
    raySlopeFactor p f w s <
      ‖w‖ ^ p - p * (antideriv f x₀ (s * w x₀) / |s * w x₀| ^ p) * |w x₀| ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp₁
  have hfa := lemma_f_antideriv hp₁ hA3 hA4 (mul_ne_zero hs.ne' hx₀) x₀
  have hprod_pos : 0 < f x₀ (s * w x₀) * (s * w x₀) := by
    nlinarith [hfa.1, hfa.2, one_div_pos.mpr hp0]
  have hasw : 0 < |s * w x₀| := abs_pos.mpr (mul_ne_zero hs.ne' hx₀)
  have hmul : p * antideriv f x₀ (s * w x₀) < |f x₀ (s * w x₀)| * |s * w x₀| := by
    rw [← abs_mul, abs_of_pos hprod_pos]; have := mul_lt_mul_of_pos_left hfa.2 hp0
    rwa [mul_assoc, ← mul_assoc p (1 / p), mul_one_div_cancel hp0.ne', one_mul] at this
  have hdiv : p * (antideriv f x₀ (s * w x₀) / |s * w x₀| ^ p) <
      |f x₀ (s * w x₀)| / |s * w x₀| ^ (p - 1) := by
    have hdiv' := div_lt_div_of_pos_right hmul (Real.rpow_pos_of_pos hasw p)
    rw [mul_div_assoc] at hdiv'
    refine hdiv'.trans_eq ?_; rw [← rpow_sub_one_mul_self hasw]
    field_simp [hasw.ne', (Real.rpow_pos_of_pos hasw (p - 1)).ne']
  have hterm_lt := mul_lt_mul_of_pos_right hdiv (Real.rpow_pos_of_pos (abs_pos.mpr hx₀) p)
  have hle_tsum := (summable_raySlopeFactor_term hp₁ hV_lb hA1 hA3 hA4 w hs).le_tsum x₀
    fun _ _ ↦ by positivity
  rw [raySlopeFactor_def]; linarith

private lemma rayEnergy_strictMono_strictAnti_of_zero (hp₁ : 1 < p)
    (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x) {f : LatticeVertex N → ℝ → ℝ}
    (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f)
    {w : EnergySpace N V p hp hV} (hw : w ≠ 0) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hzero : raySlopeFactor p f w s₀ = 0) :
    StrictMonoOn (rayEnergy f w) (Icc 0 s₀) ∧ StrictAntiOn (rayEnergy f w) (Ici s₀) := by
  have hanti := strictAntiOn_raySlopeFactor hp₁ hV_lb hA1 hA3 hA4 hw
  have hcont : Continuous (rayEnergy f w) := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_rayEnergy hp₁ hV_lb hA1 hA3 w t).continuousAt
  refine ⟨strictMonoOn_of_deriv_pos (convex_Icc 0 s₀) hcont.continuousOn fun t ht ↦ ?_,
    strictAntiOn_of_deriv_neg (convex_Ici s₀) hcont.continuousOn fun t ht ↦ ?_⟩
  · rw [interior_Icc] at ht; rw [(hasDerivAt_rayEnergy hp₁ hV_lb hA1 hA3 w t).deriv,
      energyDeriv_smul_eq_raySlopeFactor hp₁ hV_lb hA1 hA3 hA4 w ht.1]
    exact mul_pos (Real.rpow_pos_of_pos ht.1 _) (hzero ▸ hanti ht.1 hs₀ ht.2)
  · rw [interior_Ici] at ht; have ht0 : 0 < t := hs₀.trans ht
    rw [(hasDerivAt_rayEnergy hp₁ hV_lb hA1 hA3 w t).deriv,
      energyDeriv_smul_eq_raySlopeFactor hp₁ hV_lb hA1 hA3 hA4 w ht0]
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos ht0 _) (hzero ▸ hanti hs₀ ht0 ht)

/-- Unique positive radial scaling placing `s • w` on the Nehari manifold for `w ≠ 0`. -/
theorem existsUnique_rayScale (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    (hA4 : AssumptionA4 N p f) (hA5 : AssumptionA5 N p f) {w : EnergySpace N V p hp hV}
    (hw : w ≠ 0) :
    ∃! s : ℝ, 0 < s ∧ s • w ∈ TauCeti.nehariManifold (energyFunctional f) := by
  have hp0 : 0 < p := zero_lt_one.trans hp₁
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  obtain ⟨δ, hδ, hdelta⟩ := exists_sphere_delta_raySlopeFactor hp₁ hV_lb hA1 hA3 hA4
  let w₀ : EnergySpace N V p hp hV := ‖w‖⁻¹ • w
  have hw₀_norm : ‖w₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn), inv_mul_cancel₀ hwn.ne']
  have hw_eq : w = ‖w‖ • w₀ := by dsimp [w₀]; rw [smul_smul, mul_inv_cancel₀ hwn.ne', one_smul]
  let s₁ : ℝ := δ / ‖w‖; have hs₁ : 0 < s₁ := div_pos hδ hwn
  have hray_s₁_pos : 0 < raySlopeFactor p f w s₁ := by
    have hlow := hdelta w₀ hw₀_norm δ hδ le_rfl
    have heq : energyDeriv hp₁ hV_lb hA1 hA3 (s₁ • w) w =
        ‖w‖ * energyDeriv hp₁ hV_lb hA1 hA3 (δ • w₀) w₀ := by
      rw [show s₁ • w = δ • w₀ from by
        rw [hw_eq, smul_smul]; dsimp [s₁]; rw [div_mul_cancel₀ _ hwn.ne']]
      conv_lhs => rw [hw_eq, map_smul, smul_eq_mul]
    rw [energyDeriv_smul_eq_raySlopeFactor hp₁ hV_lb hA1 hA3 hA4 w hs₁,
      energyDeriv_smul_eq_raySlopeFactor hp₁ hV_lb hA1 hA3 hA4 w₀ hδ] at heq
    have hrhs : 0 < ‖w‖ * (δ ^ (p - 1) * raySlopeFactor p f w₀ δ) :=
      mul_pos hwn (mul_pos (Real.rpow_pos_of_pos hδ _) (lt_of_lt_of_le (by norm_num) hlow))
    rw [← heq] at hrhs; exact (mul_pos_iff_of_pos_left (Real.rpow_pos_of_pos hs₁ _)).mp hrhs
  obtain ⟨x₀, hx₀⟩ := exists_ne_zero_of_ne_zero hw
  have hawp : 0 < |w x₀| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hx₀) p
  obtain ⟨R, _, hA5_bound⟩ := (assumptionA5_def N p f).mp hA5 ((‖w‖ ^ p + 1) / (p * |w x₀| ^ p))
  let s₂ : ℝ := max (s₁ + 1) (R / |w x₀| + 1)
  have hs₂_gt : s₁ < s₂ := lt_of_lt_of_le (lt_add_one s₁) (le_max_left _ _)
  have hs₂ : 0 < s₂ := hs₁.trans hs₂_gt
  have hR_le : R ≤ |s₂ * w x₀| := by
    rw [abs_mul, abs_of_pos hs₂]
    have hmul := mul_le_mul_of_nonneg_right ((by linarith [le_max_right (s₁ + 1) (R / |w x₀| + 1)] :
      R / |w x₀| ≤ s₂)) (abs_nonneg (w x₀))
    rwa [div_mul_cancel₀ _ (abs_ne_zero.mpr hx₀)] at hmul
  have hray_s₂_neg : raySlopeFactor p f w s₂ < 0 := by
    have hup := raySlopeFactor_lt_upper_at hp₁ hV_lb hA1 hA3 hA4 w x₀ hx₀ hs₂
    have hbig := hA5_bound x₀ (s₂ * w x₀) hR_le
    have hmul : ‖w‖ ^ p + 1 ≤ p * (antideriv f x₀ (s₂ * w x₀) / |s₂ * w x₀| ^ p) * |w x₀| ^ p := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbig hp0.le) hawp.le
      calc ‖w‖ ^ p + 1 = p * ((‖w‖ ^ p + 1) / (p * |w x₀| ^ p)) * |w x₀| ^ p := by
            field_simp [(mul_pos hp0 hawp).ne']
        _ ≤ _ := by linarith
    linarith
  have hcont : ContinuousOn (fun t ↦ raySlopeFactor p f w t) (Icc s₁ s₂) := by
    refine ContinuousOn.congr (ContinuousOn.mul
      (fun t ht ↦ (Real.continuousAt_rpow_const t (1 - p)
        (Or.inl (hs₁.trans_le ht.1).ne')).continuousWithinAt)
      ((((ContinuousLinearMap.apply ℝ ℝ w).continuous.comp
        (continuous_energyDeriv hp₁ hV_lb hA1 hA3)).comp
        (continuous_id.smul (continuous_const (y := w)))).continuousOn)) fun t ht ↦ ?_
    have ht0 : 0 < t := hs₁.trans_le ht.1
    change raySlopeFactor p f w t =
      t ^ (1 - p) * energyDeriv hp₁ hV_lb hA1 hA3 (t • w) w
    rw [energyDeriv_smul_eq_raySlopeFactor hp₁ hV_lb hA1 hA3 hA4 w ht0, ← mul_assoc,
      ← Real.rpow_add ht0, show 1 - p + (p - 1) = 0 by ring, Real.rpow_zero, one_mul]
  obtain ⟨s, hs_mem, hsz⟩ :=
    intermediate_value_Icc' hs₂_gt.le hcont ⟨hray_s₂_neg.le, hray_s₁_pos.le⟩
  have hs_pos : 0 < s := hs₁.trans_le hs_mem.1
  have hanti := strictAntiOn_raySlopeFactor hp₁ hV_lb hA1 hA3 hA4 hw
  refine ⟨s, ⟨hs_pos, (mem_nehariManifold_energyFunctional_iff hp₁ hV_lb hA1 hA3 (s • w)).mpr
    ⟨smul_ne_zero hs_pos.ne' hw, ?_⟩⟩, fun t ⟨ht_pos, ht_neh⟩ ↦ ?_⟩
  · have hed : energyDeriv hp₁ hV_lb hA1 hA3 (s • w) w = 0 := by
      dsimp only at hsz
      rw [energyDeriv_smul_eq_raySlopeFactor hp₁ hV_lb hA1 hA3 hA4 w hs_pos, hsz, mul_zero]
    have hed_self : energyDeriv hp₁ hV_lb hA1 hA3 (s • w) (s • w) = 0 := by
      rw [map_smul, smul_eq_mul, hed, mul_zero]
    rwa [energyDeriv_self, sub_eq_zero] at hed_self
  · have hmem := (mem_nehariManifold_energyFunctional_iff hp₁ hV_lb hA1 hA3 (t • w)).mp ht_neh
    have hed_self : energyDeriv hp₁ hV_lb hA1 hA3 (t • w) (t • w) = 0 := by
      rw [energyDeriv_self, sub_eq_zero]; exact hmem.2
    rw [map_smul, smul_eq_mul] at hed_self
    have hed := (mul_eq_zero.mp hed_self).resolve_left ht_pos.ne'
    rw [energyDeriv_smul_eq_raySlopeFactor hp₁ hV_lb hA1 hA3 hA4 w ht_pos] at hed
    exact hanti.injOn ht_pos hs_pos
      (((mul_eq_zero.mp hed).resolve_left (Real.rpow_pos_of_pos ht_pos _).ne').trans hsz.symm)

/-- Unique positive radial scaling `s_w > 0` placing `s_w • w` on `TauCeti.nehariManifold`,
extended by `0` at `w = 0`. -/
def rayScale (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x) {f : LatticeVertex N → ℝ → ℝ}
    (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f)
    (hA5 : AssumptionA5 N p f) (w : EnergySpace N V p hp hV) : ℝ := by
  classical
  exact if hw : w = 0 then 0 else
    Classical.choose (existsUnique_rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 hw)

section
variable (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x) {f : LatticeVertex N → ℝ → ℝ}
  (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f)
  (hA5 : AssumptionA5 N p f)

/-- Unfolding formula for `rayScale`. -/
theorem rayScale_def (w : EnergySpace N V p hp hV) :
    rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 w = by
      classical
      exact if hw : w = 0 then 0 else
        Classical.choose (existsUnique_rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 hw) := by rfl

/-- At `w = 0`, `rayScale` vanishes by totalization. -/
@[simp] theorem rayScale_zero :
    rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 (0 : EnergySpace N V p hp hV) = 0 := by
  classical
  rw [rayScale_def]; split_ifs with h0; exacts [rfl, absurd rfl h0]

/-- For `w ≠ 0`, `rayScale ... w > 0`. -/
theorem rayScale_pos {w : EnergySpace N V p hp hV} (hw : w ≠ 0) :
    0 < rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 w := by
  classical
  rw [rayScale_def, dite_eq_right hw]
  exact (Classical.choose_spec (existsUnique_rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 hw)).1.1

/-- For `w ≠ 0`, `rayScale ... w • w` belongs to `TauCeti.nehariManifold (energyFunctional f)`. -/
theorem rayScale_mem_nehariManifold {w : EnergySpace N V p hp hV} (hw : w ≠ 0) :
    rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 w • w ∈ TauCeti.nehariManifold (energyFunctional f) := by
  classical
  rw [rayScale_def, dite_eq_right hw]
  exact (Classical.choose_spec (existsUnique_rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 hw)).1.2

/-- Uniqueness characterization of `rayScale`: any `s > 0` with `s • w ∈ N` equals `rayScale w`.
-/
theorem rayScale_eq_of_mem_nehariManifold {w : EnergySpace N V p hp hV} {s : ℝ} (hs : 0 < s)
    (hmem : s • w ∈ TauCeti.nehariManifold (energyFunctional f)) :
    rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 w = s := by
  classical
  have hw : w ≠ 0 := fun h0 ↦ by
    rw [h0, smul_zero] at hmem; exact TauCeti.zero_notMem_nehariManifold (energyFunctional f) hmem
  rw [rayScale_def, dite_eq_right hw]
  exact ((Classical.choose_spec (existsUnique_rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 hw)).2 s
    ⟨hs, hmem⟩).symm

/-- Radial stationarity `energyDeriv ... (rayScale ... w • w) w = 0`. -/
theorem energyDeriv_rayScale_apply (w : EnergySpace N V p hp hV) :
    energyDeriv hp₁ hV_lb hA1 hA3 (rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 w • w) w = 0 := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have hmem := (TauCeti.mem_nehariManifold_iff.mp
      (rayScale_mem_nehariManifold hp₁ hV_lb hA1 hA3 hA4 hA5 hw)).2
    rw [fderiv_energyFunctional hp₁ hV_lb hA1 hA3, map_smul, smul_eq_mul] at hmem
    exact (mul_eq_zero.mp hmem).resolve_left (rayScale_pos hp₁ hV_lb hA1 hA3 hA4 hA5 hw).ne'

private lemma raySlopeFactor_rayScale_eq_zero {w : EnergySpace N V p hp hV} (hw : w ≠ 0) :
    raySlopeFactor p f w (rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 w) = 0 := by
  have hs := rayScale_pos hp₁ hV_lb hA1 hA3 hA4 hA5 hw
  have hed := energyDeriv_rayScale_apply hp₁ hV_lb hA1 hA3 hA4 hA5 w
  rw [energyDeriv_smul_eq_raySlopeFactor hp₁ hV_lb hA1 hA3 hA4 w hs] at hed
  exact (mul_eq_zero.mp hed).resolve_left (Real.rpow_pos_of_pos hs _).ne'

/-- Strict monotonicity of `rayEnergy f w` on `[0, rayScale w]` for `w ≠ 0`. -/
theorem rayEnergy_strictMonoOn_Icc {w : EnergySpace N V p hp hV} (hw : w ≠ 0) :
    StrictMonoOn (rayEnergy f w) (Icc 0 (rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 w)) :=
  (rayEnergy_strictMono_strictAnti_of_zero hp₁ hV_lb hA1 hA3 hA4 hw
    (rayScale_pos hp₁ hV_lb hA1 hA3 hA4 hA5 hw)
    (raySlopeFactor_rayScale_eq_zero hp₁ hV_lb hA1 hA3 hA4 hA5 hw)).1

/-- Strict antitonicity of `rayEnergy f w` on `[rayScale w, ∞)` for `w ≠ 0`. -/
theorem rayEnergy_strictAntiOn_Ici {w : EnergySpace N V p hp hV} (hw : w ≠ 0) :
    StrictAntiOn (rayEnergy f w) (Ici (rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 w)) :=
  (rayEnergy_strictMono_strictAnti_of_zero hp₁ hV_lb hA1 hA3 hA4 hw
    (rayScale_pos hp₁ hV_lb hA1 hA3 hA4 hA5 hw)
    (raySlopeFactor_rayScale_eq_zero hp₁ hV_lb hA1 hA3 hA4 hA5 hw)).2

/-- Global ray maximization: `rayEnergy f w t ≤ rayEnergy f w (rayScale w)` for every `t ≥ 0`. -/
theorem rayEnergy_le_rayScale (w : EnergySpace N V p hp hV) {t : ℝ} (ht : 0 ≤ t) :
    rayEnergy f w t ≤ rayEnergy f w (rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 w) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [rayEnergy_def]
  · set s := rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 w
    have hs := rayScale_pos hp₁ hV_lb hA1 hA3 hA4 hA5 hw
    rcases le_total t s with hts | hst
    · exact (rayEnergy_strictMonoOn_Icc hp₁ hV_lb hA1 hA3 hA4 hA5 hw).monotoneOn
        ⟨ht, hts⟩ ⟨hs.le, le_rfl⟩ hts
    · exact (rayEnergy_strictAntiOn_Ici hp₁ hV_lb hA1 hA3 hA4 hA5 hw).antitoneOn
        self_mem_Ici hst hst

/-- Strict global ray maximization away from `rayScale w` when `w ≠ 0`. -/
theorem rayEnergy_lt_rayScale {w : EnergySpace N V p hp hV} (hw : w ≠ 0) {t : ℝ} (ht : 0 ≤ t)
    (hne : t ≠ rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 w) :
    rayEnergy f w t < rayEnergy f w (rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 w) := by
  have hs := rayScale_pos hp₁ hV_lb hA1 hA3 hA4 hA5 hw
  rcases lt_or_gt_of_ne hne with hts | hst
  · exact rayEnergy_strictMonoOn_Icc hp₁ hV_lb hA1 hA3 hA4 hA5 hw ⟨ht, hts.le⟩ ⟨hs.le, le_rfl⟩ hts
  · exact rayEnergy_strictAntiOn_Ici hp₁ hV_lb hA1 hA3 hA4 hA5 hw self_mem_Ici hst.le hst

/-- `rayScale w` maximizes `rayEnergy f w` on `(0, ∞)`. -/
theorem isMaxOn_rayEnergy_rayScale (w : EnergySpace N V p hp hV) :
    IsMaxOn (rayEnergy f w) (Ioi 0) (rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 w) :=
  fun _ ht ↦ rayEnergy_le_rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 w (Set.mem_Ioi.mp ht).le

/-- For `w ≠ 0`, `rayEnergy f w` admits a unique maximum point on `(0, ∞)` (namely `rayScale w`). -/
theorem existsUnique_isMaxOn_rayEnergy (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f)
    (hA5 : AssumptionA5 N p f) {w : EnergySpace N V p hp hV} (hw : w ≠ 0) :
    ∃! s : ℝ, 0 < s ∧ IsMaxOn (rayEnergy f w) (Ioi 0) s := by
  refine ⟨rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 w,
    ⟨rayScale_pos hp₁ hV_lb hA1 hA3 hA4 hA5 hw,
      isMaxOn_rayEnergy_rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 w⟩,
    fun t ⟨ht_pos, ht_max⟩ ↦ ?_⟩
  by_contra hne
  exact not_lt_of_ge (ht_max (rayScale_pos hp₁ hV_lb hA1 hA3 hA4 hA5 hw))
    (rayEnergy_lt_rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 hw ht_pos.le hne)

/-- Positive homogeneity of `rayScale`: `rayScale (t • w) = t⁻¹ * rayScale w` for `0 < t`. -/
theorem rayScale_smul {t : ℝ} (ht : 0 < t) (w : EnergySpace N V p hp hV) :
    rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 (t • w) = t⁻¹ * rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have hpos := mul_pos (inv_pos.mpr ht) (rayScale_pos hp₁ hV_lb hA1 hA3 hA4 hA5 hw)
    have hmem : (t⁻¹ * rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 w) • (t • w) ∈
        TauCeti.nehariManifold (energyFunctional f) := by
      rw [smul_smul, mul_assoc, mul_comm _ t, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
      exact rayScale_mem_nehariManifold hp₁ hV_lb hA1 hA3 hA4 hA5 hw
    exact rayScale_eq_of_mem_nehariManifold hp₁ hV_lb hA1 hA3 hA4 hA5 hpos hmem

/-- Uniform positive lower bound `δ ≤ rayScale w` for all `w` on the unit sphere `S`. -/
theorem exists_pos_le_rayScale_sphere :
    ∃ δ > (0 : ℝ), ∀ w ∈ Metric.sphere (0 : EnergySpace N V p hp hV) 1,
      δ ≤ rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 w := by
  obtain ⟨δ, hδ, hdelta⟩ := exists_sphere_delta_raySlopeFactor hp₁ hV_lb hA1 hA3 hA4
  refine ⟨δ, hδ, fun w hw ↦ ?_⟩
  have hw_ne := sphere_ne_zero hw
  have hlow := hdelta w (mem_sphere_zero_iff_norm.mp hw) δ hδ le_rfl
  have hzero := raySlopeFactor_rayScale_eq_zero hp₁ hV_lb hA1 hA3 hA4 hA5 hw_ne
  by_contra! hlt
  have hgt := strictAntiOn_raySlopeFactor hp₁ hV_lb hA1 hA3 hA4 hw_ne
    (rayScale_pos hp₁ hV_lb hA1 hA3 hA4 hA5 hw_ne) hδ hlt
  linarith

/-- Upper bound `rayScale w ≤ C` on any compact subset `K` of the unit sphere `S`. -/
theorem exists_rayScale_le_of_isCompact {K : Set (EnergySpace N V p hp hV)} (hK : IsCompact K)
    (hKS : K ⊆ Metric.sphere (0 : EnergySpace N V p hp hV) 1) :
    ∃ C > (0 : ℝ), ∀ w ∈ K, rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 w ≤ C := by
  by_contra! hnot
  choose w hwK hw_gt using fun n : ℕ ↦ hnot ((n : ℝ) + 1) (by positivity)
  obtain ⟨w_lim, hw_lim_K, σ, hσ, hlim⟩ := hK.isSeqCompact hwK
  obtain ⟨x₀, hx₀⟩ := exists_ne_zero_of_ne_zero (sphere_ne_zero (hKS hw_lim_K))
  have hpt_lim : Tendsto (fun n ↦ w (σ n) x₀) atTop (𝓝 (w_lim x₀)) := by
    simpa only [Function.comp_def, evalCLM_apply] using
      ((evalCLM x₀).continuous.tendsto w_lim).comp hlim
  have ha0 : 0 < |w_lim x₀| := abs_pos.mpr hx₀
  have hev_lb := hpt_lim.abs.eventually (le_mem_nhds (half_lt_self ha0))
  let M : ℝ := 2 / (p * (|w_lim x₀| / 2) ^ p)
  have hp0 : 0 < p := zero_lt_one.trans hp₁
  obtain ⟨R, hR, hR_bound⟩ := (assumptionA5_def N p f).mp hA5 M
  have hs_tendsto : Tendsto (fun n ↦ rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 (w (σ n))) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hw_gt (σ n)).le)
      ((tendsto_natCast_atTop_atTop.comp hσ.tendsto_atTop).atTop_add tendsto_const_nhds)
  have hev_prod : ∀ᶠ n in atTop,
      R ≤ |rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 (w (σ n)) * w (σ n) x₀| := by
    filter_upwards [hev_lb, hs_tendsto.eventually_ge_atTop (R / (|w_lim x₀| / 2))] with n hn hnR
    rw [abs_mul, abs_of_pos (rayScale_pos hp₁ hV_lb hA1 hA3 hA4 hA5
      (sphere_ne_zero (hKS (hwK (σ n)))))]
    calc R = (R / (|w_lim x₀| / 2)) * (|w_lim x₀| / 2) := by field_simp [(half_pos ha0).ne']
      _ ≤ _ := mul_le_mul hnR hn (half_pos ha0).le ((div_pos hR (half_pos ha0)).le.trans hnR)
  obtain ⟨n, hn_lb, hn_R⟩ := (hev_lb.and hev_prod).exists
  have hwn_norm : ‖w (σ n)‖ = 1 := mem_sphere_zero_iff_norm.mp (hKS (hwK (σ n)))
  have hwn_ne := sphere_ne_zero (hKS (hwK (σ n)))
  have hup := raySlopeFactor_lt_upper_at hp₁ hV_lb hA1 hA3 hA4 (w (σ n)) x₀
    (abs_pos.mp (lt_of_lt_of_le (half_pos ha0) hn_lb))
    (rayScale_pos hp₁ hV_lb hA1 hA3 hA4 hA5 hwn_ne)
  have hA5_n := hR_bound x₀ _ hn_R
  have hbig : 2 ≤ p * (antideriv f x₀ (rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 (w (σ n)) *
      w (σ n) x₀) / |rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 (w (σ n)) * w (σ n) x₀| ^ p) *
      |w (σ n) x₀| ^ p := by
    have hM_nn : 0 ≤ M := by dsimp [M]; positivity
    calc (2 : ℝ) = p * M * (|w_lim x₀| / 2) ^ p := by
          dsimp [M]; field_simp [hp0.ne', (Real.rpow_pos_of_pos (half_pos ha0) p).ne']
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hA5_n hp0.le)
          (Real.rpow_le_rpow (half_pos ha0).le hn_lb hp0.le)
          (Real.rpow_nonneg (half_pos ha0).le p) (mul_nonneg hp0.le (hM_nn.trans hA5_n))
  rw [raySlopeFactor_rayScale_eq_zero hp₁ hV_lb hA1 hA3 hA4 hA5 hwn_ne, hwn_norm,
    Real.one_rpow] at hup
  linarith

end

/-- Shift invariance of `rayScale` under $T$-periodic lattice translations. -/
theorem rayScale_shift {T : ℕ} (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    (hperV : IsTPeriodic N T V) {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f)
    (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f) (hA5 : AssumptionA5 N p f)
    (hperf : ∀ u : ℝ, IsTPeriodic N T (fun x ↦ f x u)) (k : LatticeVertex N)
    (w : EnergySpace N V p hp hV) :
    rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 (shiftEnergy hperV k w) =
      rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · set s := rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 w
    have hs := rayScale_pos hp₁ hV_lb hA1 hA3 hA4 hA5 hw
    have hed_w : energyDeriv hp₁ hV_lb hA1 hA3 (s • w) (s • w) = 0 := by
      rw [energyDeriv_self, sub_eq_zero]
      exact ((mem_nehariManifold_energyFunctional_iff hp₁ hV_lb hA1 hA3 (s • w)).mp
        (rayScale_mem_nehariManifold hp₁ hV_lb hA1 hA3 hA4 hA5 hw)).2
    have hmem_sh : s • shiftEnergy hperV k w ∈ TauCeti.nehariManifold (energyFunctional f) := by
      rw [mem_nehariManifold_energyFunctional_iff hp₁ hV_lb hA1 hA3]
      refine ⟨smul_ne_zero hs.ne'
        (fun h0 ↦ hw ((shiftEnergy hperV k).injective (by simpa using h0))), ?_⟩
      have hed_sh : energyDeriv hp₁ hV_lb hA1 hA3 (s • shiftEnergy hperV k w)
          (s • shiftEnergy hperV k w) = 0 := by
        rw [← map_smul (shiftEnergy hperV k),
          energyDeriv_shift hp₁ hV_lb hperV hA1 hA3 hperf k (s • w) (s • w), hed_w]
      rwa [energyDeriv_self, sub_eq_zero] at hed_sh
    exact rayScale_eq_of_mem_nehariManifold hp₁ hV_lb hA1 hA3 hA4 hA5 hs hmem_sh

end RayMaximization

section NehariProjectionAndHomeo

variable {N : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} {hp : 1 ≤ p} {hV : ∀ x, 0 < V x}

/-- Radial Nehari projection $\hat{m}(w) = s_w w$ onto $\mathcal{N}$, extended by `0` at `0`. -/
def hatNehariProj (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    (hA4 : AssumptionA4 N p f) (hA5 : AssumptionA5 N p f) (w : EnergySpace N V p hp hV) :
    EnergySpace N V p hp hV :=
  rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 w • w

section
variable (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x) {f : LatticeVertex N → ℝ → ℝ}
  (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f)
  (hA5 : AssumptionA5 N p f)

/-- Unfolding formula for `hatNehariProj`. -/
theorem hatNehariProj_def (w : EnergySpace N V p hp hV) :
    hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w = rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 w • w := by rfl

/-- At `w = 0`, `hatNehariProj` vanishes. -/
@[simp] theorem hatNehariProj_zero :
    hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 (0 : EnergySpace N V p hp hV) = 0 := by
  rw [hatNehariProj_def, smul_zero]

/-- For `w ≠ 0`, `hatNehariProj ... w` belongs to `TauCeti.nehariManifold (energyFunctional f)`. -/
theorem hatNehariProj_mem_nehariManifold {w : EnergySpace N V p hp hV} (hw : w ≠ 0) :
    hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w ∈ TauCeti.nehariManifold (energyFunctional f) :=
  rayScale_mem_nehariManifold hp₁ hV_lb hA1 hA3 hA4 hA5 hw

/-- Positive homogeneity `hatNehariProj (t • w) = hatNehariProj w` for `0 < t`. -/
theorem hatNehariProj_smul {t : ℝ} (ht : 0 < t) (w : EnergySpace N V p hp hV) :
    hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 (t • w) =
      hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w := by
  rw [hatNehariProj_def, hatNehariProj_def, rayScale_smul hp₁ hV_lb hA1 hA3 hA4 hA5 ht w,
    smul_smul, mul_assoc, mul_comm _ t, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]

/-- Fixed-point property: `hatNehariProj u = u` whenever `u ∈ N`. -/
theorem hatNehariProj_eq_self_of_mem_nehariManifold {u : EnergySpace N V p hp hV}
    (hu : u ∈ TauCeti.nehariManifold (energyFunctional f)) :
    hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 u = u := by
  rw [hatNehariProj_def, rayScale_eq_of_mem_nehariManifold hp₁ hV_lb hA1 hA3 hA4 hA5 zero_lt_one
    (by simpa using hu), one_smul]

/-- Norm identity `‖hatNehariProj w‖ = rayScale w * ‖w‖`. -/
theorem norm_hatNehariProj (w : EnergySpace N V p hp hV) :
    ‖hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w‖ = rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 w * ‖w‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [hatNehariProj_def, norm_smul, Real.norm_eq_abs,
      abs_of_pos (rayScale_pos hp₁ hV_lb hA1 hA3 hA4 hA5 hw)]

private lemma tendsto_rayScale_sphere {v : ℕ → EnergySpace N V p hp hV}
    {v₀ : EnergySpace N V p hp hV}
    (hv : ∀ n, v n ∈ Metric.sphere (0 : EnergySpace N V p hp hV) 1)
    (hv₀ : v₀ ∈ Metric.sphere (0 : EnergySpace N V p hp hV) 1) (hlim : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun n ↦ rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 (v n)) atTop
      (𝓝 (rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 v₀)) := by
  obtain ⟨δ, hδ, hs_lb⟩ := exists_pos_le_rayScale_sphere hp₁ hV_lb hA1 hA3 hA4 hA5
  obtain ⟨C, _, hs_ub⟩ := exists_rayScale_le_of_isCompact hp₁ hV_lb hA1 hA3 hA4 hA5
    hlim.isCompact_insert_range (by rintro x (rfl | ⟨n, rfl⟩); exacts [hv₀, hv n])
  refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
  obtain ⟨s_bar, hs_bar_mem, ψ, hψ, hs_lim⟩ := isCompact_Icc.isSeqCompact (fun k ↦
    ⟨hs_lb (v (φ k)) (hv (φ k)), hs_ub (v (φ k)) (Or.inr (Set.mem_range_self (φ k)))⟩)
  refine ⟨ψ, ?_⟩
  have hv₀_ne := sphere_ne_zero hv₀; set s₀ := rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 v₀
  have hPhi_cont : Continuous (energyFunctional (N := N) (V := V) (p := p) (hp := hp)
      (hV := hV) f) := (contDiff_energyFunctional hp₁ hV_lb hA1 hA3).continuous
  have hv_sub := hlim.comp (hφ.comp hψ.tendsto_atTop)
  have hle₁ : energyFunctional f (s_bar • v₀) ≤ energyFunctional f (s₀ • v₀) :=
    rayEnergy_le_rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 v₀ (hδ.le.trans hs_bar_mem.1)
  have hle₂ : energyFunctional f (s₀ • v₀) ≤ energyFunctional f (s_bar • v₀) :=
    le_of_tendsto_of_tendsto ((hPhi_cont.tendsto _).comp (tendsto_const_nhds.smul hv_sub))
      ((hPhi_cont.tendsto _).comp (hs_lim.smul hv_sub)) (Eventually.of_forall fun k ↦
        rayEnergy_le_rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 (v (φ (ψ k)))
          (t := s₀) (rayScale_pos hp₁ hV_lb hA1 hA3 hA4 hA5 hv₀_ne).le)
  have heq : s_bar = s₀ := by
    by_contra hne
    have hlt := rayEnergy_lt_rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 hv₀_ne
      (hδ.le.trans hs_bar_mem.1) hne
    rw [rayEnergy_def, rayEnergy_def] at hlt; linarith
  exact heq ▸ hs_lim

/-- Continuity of `w ↦ rayScale w` on `E \ {0}`. -/
theorem continuousOn_rayScale :
    ContinuousOn (rayScale hp₁ hV_lb hA1 hA3 hA4 hA5)
      {w : EnergySpace N V p hp hV | w ≠ 0} := by
  rw [IsOpen.continuousOn_iff (isOpen_ne (x := (0 : EnergySpace N V p hp hV)))]
  intro u hu; rw [Set.mem_ofPred_eq] at hu
  rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]; intro u_seq hu_lim
  have hev_ne : ∀ᶠ n in atTop, u_seq n ≠ 0 := hu_lim.eventually_ne hu
  classical
  let v_seq : ℕ → EnergySpace N V p hp hV := fun n ↦
    if u_seq n = 0 then ‖u‖⁻¹ • u else ‖u_seq n‖⁻¹ • u_seq n
  have hsphere : ∀ {z : EnergySpace N V p hp hV}, z ≠ 0 →
      ‖z‖⁻¹ • z ∈ Metric.sphere (0 : EnergySpace N V p hp hV) 1 := fun {z} hz ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hv_lim : Tendsto v_seq atTop (𝓝 (‖u‖⁻¹ • u)) :=
    ((hu_lim.norm.inv₀ (norm_ne_zero_iff.mpr hu)).smul hu_lim).congr'
      (by filter_upwards [hev_ne] with n hn; exact (ite_eq_right hn).symm)
  have hscale_lim := (hu_lim.norm.inv₀ (norm_ne_zero_iff.mpr hu)).mul
    (tendsto_rayScale_sphere hp₁ hV_lb hA1 hA3 hA4 hA5
      (fun n ↦ by dsimp [v_seq]; split_ifs with h0; exacts [hsphere hu, hsphere h0])
      (hsphere hu) hv_lim)
  rw [rayScale_smul hp₁ hV_lb hA1 hA3 hA4 hA5 (inv_pos.mpr (norm_pos_iff.mpr hu)) u, inv_inv,
    ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu), one_mul] at hscale_lim
  refine hscale_lim.congr' ?_
  filter_upwards [hev_ne] with n hn; dsimp only [Function.comp_def, v_seq]
  rw [ite_eq_right hn, rayScale_smul hp₁ hV_lb hA1 hA3 hA4 hA5
    (inv_pos.mpr (norm_pos_iff.mpr hn)) (u_seq n), inv_inv, ← mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn), one_mul]

/-- Continuity of the radial Nehari projection `hatNehariProj` on `E \ {0}`. -/
theorem continuousOn_hatNehariProj :
    ContinuousOn (hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5)
      {w : EnergySpace N V p hp hV | w ≠ 0} := by
  rw [show (hatNehariProj (N := N) (V := V) (p := p) (hp := hp) (hV := hV) hp₁ hV_lb
      hA1 hA3 hA4 hA5) = fun w ↦ rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 w • w from
    funext (hatNehariProj_def hp₁ hV_lb hA1 hA3 hA4 hA5)]
  exact (continuousOn_rayScale hp₁ hV_lb hA1 hA3 hA4 hA5).smul continuousOn_id

end

/-- Equivariance of `hatNehariProj` under $T$-periodic lattice translations. -/
theorem hatNehariProj_shift {T : ℕ} (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    (hperV : IsTPeriodic N T V) {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f)
    (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f) (hA5 : AssumptionA5 N p f)
    (hperf : ∀ u : ℝ, IsTPeriodic N T (fun x ↦ f x u)) (k : LatticeVertex N)
    (w : EnergySpace N V p hp hV) :
    hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 (shiftEnergy hperV k w) =
      shiftEnergy hperV k (hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w) := by
  rw [hatNehariProj_def, hatNehariProj_def,
    rayScale_shift hp₁ hV_lb hperV hA1 hA3 hA4 hA5 hperf k w, map_smul]

/-- Homeomorphism `S ≃ₜ N` between the unit sphere `S` and the Nehari manifold `N`. -/
def nehariHomeo (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    (hA4 : AssumptionA4 N p f) (hA5 : AssumptionA5 N p f) :
    Metric.sphere (0 : EnergySpace N V p hp hV) 1 ≃ₜ
      TauCeti.nehariManifold (energyFunctional (N := N) (V := V) (p := p) (hp := hp) (hV := hV) f)
    where
  toFun w := ⟨hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w.1,
    hatNehariProj_mem_nehariManifold hp₁ hV_lb hA1 hA3 hA4 hA5 (sphere_ne_zero w.2)⟩
  invFun u := ⟨‖u.1‖⁻¹ • u.1, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (TauCeti.mem_nehariManifold_iff.mp u.2).1)]⟩
  left_inv w := by
    ext x
    have hnorm : ‖hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w.1‖ =
        rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 w.1 := by
      rw [norm_hatNehariProj, mem_sphere_zero_iff_norm.mp w.2, mul_one]
    change (‖hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w.1‖⁻¹ •
      hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w.1) x = w.1 x
    rw [hnorm, hatNehariProj_def, smul_smul,
      inv_mul_cancel₀ (rayScale_pos hp₁ hV_lb hA1 hA3 hA4 hA5 (sphere_ne_zero w.2)).ne', one_smul]
  right_inv u := by
    ext x; change (hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 (‖u.1‖⁻¹ • u.1)) x = u.1 x
    rw [hatNehariProj_smul hp₁ hV_lb hA1 hA3 hA4 hA5 (inv_pos.mpr (norm_pos_iff.mpr
        (TauCeti.mem_nehariManifold_iff.mp u.2).1)),
      hatNehariProj_eq_self_of_mem_nehariManifold hp₁ hV_lb hA1 hA3 hA4 hA5 u.2]
  continuous_toFun := Continuous.subtype_mk
    ((continuousOn_hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5).comp_continuous
      continuous_subtype_val fun w ↦ sphere_ne_zero w.2) _
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hne : ∀ u : TauCeti.nehariManifold (energyFunctional (N := N) (V := V) (p := p)
        (hp := hp) (hV := hV) f), ‖u.1‖ ≠ 0 :=
      fun u ↦ norm_ne_zero_iff.mpr (TauCeti.mem_nehariManifold_iff.mp u.2).1
    exact ((continuous_subtype_val.norm.inv₀ hne).smul continuous_subtype_val)

section
variable (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x) {f : LatticeVertex N → ℝ → ℝ}
  (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f)
  (hA5 : AssumptionA5 N p f)

/-- Forward evaluation of `nehariHomeo`. -/
@[simp] theorem nehariHomeo_apply (w : Metric.sphere (0 : EnergySpace N V p hp hV) 1) :
    ((nehariHomeo hp₁ hV_lb hA1 hA3 hA4 hA5 w : TauCeti.nehariManifold (energyFunctional f)) :
      EnergySpace N V p hp hV) = hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w.1 := by rfl

/-- Inverse evaluation of `nehariHomeo`. -/
@[simp] theorem nehariHomeo_symm_apply
    (u : TauCeti.nehariManifold (energyFunctional (N := N) (V := V) (p := p) (hp := hp)
      (hV := hV) f)) :
    (((nehariHomeo hp₁ hV_lb hA1 hA3 hA4 hA5).symm u :
      Metric.sphere (0 : EnergySpace N V p hp hV) 1) : EnergySpace N V p hp hV) =
      ‖u.1‖⁻¹ • u.1 := by rfl

end

end NehariProjectionAndHomeo

section SmoothnessOfHatPsi

variable {N : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} {hp : 1 ≤ p} {hV : ∀ x, 0 < V x}

/-- Reduced Nehari energy functional $\hat{\Psi}(w) = \Phi(\hat{m}(w))$ on `E`. -/
def hatPsi (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    (hA4 : AssumptionA4 N p f) (hA5 : AssumptionA5 N p f) (w : EnergySpace N V p hp hV) : ℝ :=
  energyFunctional f (hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w)

section
variable (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x) {f : LatticeVertex N → ℝ → ℝ}
  (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f)
  (hA5 : AssumptionA5 N p f)

/-- Unfolding formula for `hatPsi`. -/
theorem hatPsi_def (w : EnergySpace N V p hp hV) :
    hatPsi hp₁ hV_lb hA1 hA3 hA4 hA5 w =
      energyFunctional f (hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w) := by rfl

/-- At `w = 0`, `hatPsi` vanishes. -/
@[simp] theorem hatPsi_zero :
    hatPsi hp₁ hV_lb hA1 hA3 hA4 hA5 (0 : EnergySpace N V p hp hV) = 0 := by
  rw [hatPsi_def, hatNehariProj_zero, energyFunctional_zero]

/-- Positive homogeneity `hatPsi (t • w) = hatPsi w` for `0 < t`. -/
theorem hatPsi_smul {t : ℝ} (ht : 0 < t) (w : EnergySpace N V p hp hV) :
    hatPsi hp₁ hV_lb hA1 hA3 hA4 hA5 (t • w) = hatPsi hp₁ hV_lb hA1 hA3 hA4 hA5 w := by
  rw [hatPsi_def, hatPsi_def, hatNehariProj_smul hp₁ hV_lb hA1 hA3 hA4 hA5 ht]

/-- Image equality `hatPsi '' S = energyFunctional f '' N`. -/
theorem hatPsi_image_sphere_eq :
    hatPsi hp₁ hV_lb hA1 hA3 hA4 hA5 '' Metric.sphere (0 : EnergySpace N V p hp hV) 1 =
      energyFunctional (N := N) (V := V) (p := p) (hp := hp) (hV := hV) f ''
        TauCeti.nehariManifold
          (energyFunctional (N := N) (V := V) (p := p) (hp := hp) (hV := hV) f) := by
  ext y; constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w,
      hatNehariProj_mem_nehariManifold hp₁ hV_lb hA1 hA3 hA4 hA5 (sphere_ne_zero hw), rfl⟩
  · rintro ⟨u, hu, rfl⟩
    let w := (nehariHomeo hp₁ hV_lb hA1 hA3 hA4 hA5).symm ⟨u, hu⟩
    refine ⟨w.1, w.2, ?_⟩; rw [hatPsi_def]; congr 1
    exact ((nehariHomeo_apply hp₁ hV_lb hA1 hA3 hA4 hA5 w).symm.trans
      (congrArg Subtype.val ((nehariHomeo hp₁ hV_lb hA1 hA3 hA4 hA5).apply_symm_apply ⟨u, hu⟩)))

/-- Equality of infima `sInf (hatPsi '' S) = TauCeti.nehariInfimum (energyFunctional f)`. -/
theorem hatPsi_eq_iInf_sphere :
    sInf (hatPsi hp₁ hV_lb hA1 hA3 hA4 hA5 '' Metric.sphere (0 : EnergySpace N V p hp hV) 1) =
      TauCeti.nehariInfimum
        (energyFunctional (N := N) (V := V) (p := p) (hp := hp) (hV := hV) f) := by
  rw [TauCeti.nehariInfimum_def, hatPsi_image_sphere_eq]

end

/-- Shift invariance of `hatPsi` under $T$-periodic lattice translations. -/
theorem hatPsi_shift {T : ℕ} (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    (hperV : IsTPeriodic N T V) {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f)
    (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f) (hA5 : AssumptionA5 N p f)
    (hperf : ∀ u : ℝ, IsTPeriodic N T (fun x ↦ f x u)) (k : LatticeVertex N)
    (w : EnergySpace N V p hp hV) :
    hatPsi hp₁ hV_lb hA1 hA3 hA4 hA5 (shiftEnergy hperV k w) =
      hatPsi hp₁ hV_lb hA1 hA3 hA4 hA5 w := by
  rw [hatPsi_def, hatPsi_def, hatNehariProj_shift hp₁ hV_lb hperV hA1 hA3 hA4 hA5 hperf,
    energyFunctional_shift hperV hperf]

/-- Fréchet derivative $\hat{\Psi}'(w) = (\|\hat{m}(w)\| / \|w\|)\Phi'(\hat{m}(w))$ on `E`. -/
def hatPsiDeriv (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x)
    {f : LatticeVertex N → ℝ → ℝ} (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    (hA4 : AssumptionA4 N p f) (hA5 : AssumptionA5 N p f) (w : EnergySpace N V p hp hV) :
    EnergySpace N V p hp hV →L[ℝ] ℝ :=
  (‖hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w‖ / ‖w‖) •
    energyDeriv hp₁ hV_lb hA1 hA3 (hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w)

section
variable (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x) {f : LatticeVertex N → ℝ → ℝ}
  (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f)
  (hA5 : AssumptionA5 N p f)

/-- Unfolding formula for `hatPsiDeriv`. -/
theorem hatPsiDeriv_def (w : EnergySpace N V p hp hV) :
    hatPsiDeriv hp₁ hV_lb hA1 hA3 hA4 hA5 w =
      (‖hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w‖ / ‖w‖) •
        energyDeriv hp₁ hV_lb hA1 hA3 (hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w) := by rfl

/-- Evaluation formula for `hatPsiDeriv`. -/
@[simp] theorem hatPsiDeriv_apply (w z : EnergySpace N V p hp hV) :
    hatPsiDeriv hp₁ hV_lb hA1 hA3 hA4 hA5 w z =
      (‖hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w‖ / ‖w‖) *
        energyDeriv hp₁ hV_lb hA1 hA3 (hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w) z := by rfl

/-- For `w ≠ 0`, `hatPsiDeriv w = rayScale w • energyDeriv (hatNehariProj w)`. -/
theorem hatPsiDeriv_eq_rayScale_smul {w : EnergySpace N V p hp hV} (hw : w ≠ 0) :
    hatPsiDeriv hp₁ hV_lb hA1 hA3 hA4 hA5 w =
      rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 w •
        energyDeriv hp₁ hV_lb hA1 hA3 (hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w) := by
  rw [hatPsiDeriv_def, norm_hatNehariProj, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hw)]

/-- Continuity of `w ↦ hatPsiDeriv w` on `E \ {0}`. -/
theorem continuousOn_hatPsiDeriv :
    ContinuousOn (hatPsiDeriv hp₁ hV_lb hA1 hA3 hA4 hA5)
      {w : EnergySpace N V p hp hV | w ≠ 0} := by
  rw [show (hatPsiDeriv (N := N) (V := V) (p := p) (hp := hp) (hV := hV) hp₁ hV_lb
      hA1 hA3 hA4 hA5) = fun w ↦ (‖hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w‖ / ‖w‖) •
        energyDeriv hp₁ hV_lb hA1 hA3 (hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w) from
    funext (hatPsiDeriv_def hp₁ hV_lb hA1 hA3 hA4 hA5)]
  exact ((continuousOn_hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5).norm.div continuousOn_id.norm
    fun _ hw ↦ norm_ne_zero_iff.mpr hw).smul
    ((continuous_energyDeriv hp₁ hV_lb hA1 hA3).comp_continuousOn
      (continuousOn_hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5))

end

private lemma energyFunctional_ray_sub_mvt_le (hp₁ : 1 < p)
    (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x) {f : LatticeVertex N → ℝ → ℝ}
    (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f)
    (w h u₀ : EnergySpace N V p hp hV) {s c : ℝ} (hs : 0 ≤ s)
    (hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖energyDeriv hp₁ hV_lb hA1 hA3 (s • (w + t • h)) - energyDeriv hp₁ hV_lb hA1 hA3 u₀‖ ≤ c) :
    |energyFunctional f (s • (w + h)) - energyFunctional f (s • w) -
        s * energyDeriv hp₁ hV_lb hA1 hA3 u₀ h| ≤ c * s * ‖h‖ := by
  let g : ℝ → ℝ := fun t ↦ energyFunctional f (s • (w + t • h)) -
    t * (s * energyDeriv hp₁ hV_lb hA1 hA3 u₀ h)
  have hg_deriv : ∀ t₀ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g
      ((energyDeriv hp₁ hV_lb hA1 hA3 (s • (w + t₀ • h)) -
        energyDeriv hp₁ hV_lb hA1 hA3 u₀) (s • h)) (Icc (0 : ℝ) 1) t₀ := fun t₀ _ ↦ by
    have hline : HasDerivAt (fun t : ℝ ↦ s • (w + t • h)) (s • h) t₀ := by
      rw [show (fun t : ℝ ↦ s • (w + t • h)) = fun t ↦ s • w + t • (s • h) from by
        ext t x; simp [mul_left_comm s t]]
      simpa only [zero_add, one_smul] using
        (hasDerivAt_const t₀ (s • w)).fun_add ((hasDerivAt_id' t₀).smul_const (s • h))
    have hder : HasDerivWithinAt g (energyDeriv hp₁ hV_lb hA1 hA3 (s • (w + t₀ • h)) (s • h) -
        s * energyDeriv hp₁ hV_lb hA1 hA3 u₀ h) (Icc 0 1) t₀ :=
      (((hasFDerivAt_energyFunctional hp₁ hV_lb hA1 hA3 (s • (w + t₀ • h))).comp_hasDerivAt
        t₀ hline).fun_sub (by simpa only [one_mul] using
          (hasDerivAt_id' t₀).mul_const (s * energyDeriv hp₁ hV_lb hA1 hA3 u₀ h))).hasDerivWithinAt
    convert hder using 1; rw [sub_apply, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hg_bound : ∀ t₀ ∈ Ico (0 : ℝ) 1,
      ‖(energyDeriv hp₁ hV_lb hA1 hA3 (s • (w + t₀ • h)) -
        energyDeriv hp₁ hV_lb hA1 hA3 u₀) (s • h)‖ ≤ c * s * ‖h‖ := fun t₀ ht₀ ↦ by
    refine ((energyDeriv hp₁ hV_lb hA1 hA3 (s • (w + t₀ • h)) -
      energyDeriv hp₁ hV_lb hA1 hA3 u₀).le_opNorm (s • h)).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hbound t₀ ht₀) hs)
      (norm_nonneg h)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hg_deriv hg_bound
  rwa [show ‖g 1 - g 0‖ = |energyFunctional f (s • (w + h)) - energyFunctional f (s • w) -
      s * energyDeriv hp₁ hV_lb hA1 hA3 u₀ h| from by
    rw [Real.norm_eq_abs]; congr 1
    simp only [g, one_smul, zero_smul, add_zero, one_mul, zero_mul, sub_zero]; ring] at hmvt

section
variable (hp₁ : 1 < p) (hV_lb : ∃ V₁ > (0 : ℝ), ∀ x, V₁ ≤ V x) {f : LatticeVertex N → ℝ → ℝ}
  (hA1 : AssumptionA1 N p f) (hA3 : AssumptionA3 N p f) (hA4 : AssumptionA4 N p f)
  (hA5 : AssumptionA5 N p f)

/-- Fréchet differentiability of `hatPsi` at every `w ≠ 0`. -/
theorem hasFDerivAt_hatPsi {w : EnergySpace N V p hp hV} (hw : w ≠ 0) :
    HasFDerivAt (hatPsi hp₁ hV_lb hA1 hA3 hA4 hA5)
      (hatPsiDeriv hp₁ hV_lb hA1 hA3 hA4 hA5 w) w := by
  rw [hatPsiDeriv_eq_rayScale_smul hp₁ hV_lb hA1 hA3 hA4 hA5 hw,
    hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let s₀ := rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 w
  have hs₀ := rayScale_pos hp₁ hV_lb hA1 hA3 hA4 hA5 hw
  let u₀ := hatNehariProj hp₁ hV_lb hA1 hA3 hA4 hA5 w
  let M : EnergySpace N V p hp hV → (EnergySpace N V p hp hV →L[ℝ] ℝ) :=
    energyDeriv hp₁ hV_lb hA1 hA3
  let c : ℝ := ε / (2 * (s₀ + 1)); have hc : 0 < c := by positivity
  obtain ⟨r₁, hr₁, hball_M⟩ := Metric.mem_nhds_iff.mp
    ((continuous_energyDeriv hp₁ hV_lb hA1 hA3).continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (M u₀) hc))
  have hs_add : ContinuousAt (fun h : EnergySpace N V p hp hV ↦
      rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 (w + h)) 0 :=
    ((continuousOn_rayScale hp₁ hV_lb hA1 hA3 hA4 hA5).continuousAt
      (isOpen_ne.mem_nhds hw)).comp_of_eq (continuousAt_const.fun_add continuousAt_id) (add_zero w)
  let s_diff : EnergySpace N V p hp hV → ℝ := fun h ↦
    |rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 (w + h) - s₀|
  have hs_diff_0 : s_diff 0 = 0 := by simp [s_diff, s₀]
  have hs_diff_cont : ContinuousAt s_diff 0 := (hs_add.fun_sub continuousAt_const).abs
  have hev_ne : ∀ᶠ h in 𝓝 (0 : EnergySpace N V p hp hV), w + h ≠ 0 :=
    (continuousAt_const.fun_add continuousAt_id).eventually_ne (by simpa using hw)
  have hev_s_close : ∀ᶠ h in 𝓝 (0 : EnergySpace N V p hp hV), s_diff h * ‖w‖ < r₁ / 2 :=
    (hs_diff_cont.fun_mul continuousAt_const).eventually
      (Iio_mem_nhds (by simp [hs_diff_0, half_pos hr₁]))
  have hev_s_ub : ∀ᶠ h in 𝓝 (0 : EnergySpace N V p hp hV),
      rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 (w + h) ≤ s₀ + 1 :=
    (hs_add.eventually (Iio_mem_nhds (by dsimp only; rw [add_zero]; exact lt_add_one s₀))).mono
      fun _ h ↦ h.le
  have hev_s_M : ∀ᶠ h in 𝓝 (0 : EnergySpace N V p hp hV), s_diff h * ‖M u₀‖ ≤ ε / 2 :=
    (hs_diff_cont.fun_mul continuousAt_const).eventually
      (Iic_mem_nhds (by simp only [hs_diff_0, zero_mul]; exact half_pos hε))
  have hev_h : ∀ᶠ h in 𝓝 (0 : EnergySpace N V p hp hV), (s₀ + 1) * ‖h‖ < r₁ / 2 :=
    (continuousAt_const.mul continuousAt_id.norm).eventually
      (Iio_mem_nhds (by simp [half_pos hr₁]))
  filter_upwards [hev_ne, hev_s_close, hev_s_ub, hev_s_M, hev_h] with h hne hs_close hs_ub hs_M hh
  set s_h := rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 (w + h)
  have hs_h := rayScale_pos hp₁ hV_lb hA1 hA3 hA4 hA5 hne
  have hmvt_low := energyFunctional_ray_sub_mvt_le hp₁ hV_lb hA1 hA3 w h u₀ hs₀.le fun t ht ↦ by
    rw [← dist_eq_norm]; refine (Metric.mem_ball.mp (hball_M (Metric.mem_ball.mpr ?_))).le
    rw [dist_eq_norm, show u₀ = s₀ • w from rfl, smul_add, add_sub_cancel_left, norm_smul,
      norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs₀, abs_of_nonneg ht.1]
    calc s₀ * (t * ‖h‖) ≤ (s₀ + 1) * ‖h‖ := by rw [← mul_assoc]; gcongr; nlinarith [ht.2.le]
      _ < r₁ / 2 := hh
      _ < r₁ := half_lt_self hr₁
  have hmvt_high := energyFunctional_ray_sub_mvt_le hp₁ hV_lb hA1 hA3 w h u₀ hs_h.le fun t ht ↦ by
    rw [← dist_eq_norm]; refine (Metric.mem_ball.mp (hball_M (Metric.mem_ball.mpr ?_))).le
    rw [dist_eq_norm, show u₀ = s₀ • w from rfl, show s_h • (w + t • h) - s₀ • w =
      (s_h - s₀) • w + (s_h * t) • h by rw [smul_add, sub_smul, smul_smul]; abel]
    calc ‖(s_h - s₀) • w + (s_h * t) • h‖ ≤ ‖(s_h - s₀) • w‖ + ‖(s_h * t) • h‖ := norm_add_le _ _
      _ = |s_h - s₀| * ‖w‖ + (s_h * t) * ‖h‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg hs_h.le ht.1)]
      _ ≤ s_diff h * ‖w‖ + (s₀ + 1) * ‖h‖ := by dsimp [s_diff]; gcongr; nlinarith [ht.2.le]
      _ < r₁ / 2 + r₁ / 2 := add_lt_add hs_close hh
      _ = r₁ := add_halves r₁
  have hcs : ∀ {s : ℝ}, s ≤ s₀ + 1 → c * s ≤ ε / 2 := fun {s} hs ↦ by
    calc (ε / (2 * (s₀ + 1))) * s = (ε / 2) * (s / (s₀ + 1)) := by
          field_simp [(by positivity : 2 * (s₀ + 1) ≠ 0)]
      _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hs)
          (half_pos hε).le
      _ = ε / 2 := mul_one _
  have hlow_ray : energyFunctional f (s₀ • (w + h)) ≤ hatPsi hp₁ hV_lb hA1 hA3 hA4 hA5 (w + h) :=
    rayEnergy_le_rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 (w + h) hs₀.le
  have hhigh_ray : energyFunctional f (s_h • w) ≤ hatPsi hp₁ hV_lb hA1 hA3 hA4 hA5 w :=
    rayEnergy_le_rayScale hp₁ hV_lb hA1 hA3 hA4 hA5 w hs_h.le
  have hlow : -(ε * ‖h‖) ≤ hatPsi hp₁ hV_lb hA1 hA3 hA4 hA5 (w + h) -
      hatPsi hp₁ hV_lb hA1 hA3 hA4 hA5 w - s₀ * M u₀ h := by
    have h1 := (abs_le.mp hmvt_low).1
    have h2 : c * s₀ * ‖h‖ ≤ ε * ‖h‖ :=
      mul_le_mul_of_nonneg_right ((hcs (by linarith)).trans (half_le_self hε.le)) (norm_nonneg h)
    have hhatw : hatPsi hp₁ hV_lb hA1 hA3 hA4 hA5 w = energyFunctional f (s₀ • w) := by rfl
    linarith
  have hhigh : hatPsi hp₁ hV_lb hA1 hA3 hA4 hA5 (w + h) -
      hatPsi hp₁ hV_lb hA1 hA3 hA4 hA5 w - s₀ * M u₀ h ≤ ε * ‖h‖ := by
    have h1 := (abs_le.mp hmvt_high).2
    have h2 : (s_h - s₀) * M u₀ h ≤ (ε / 2) * ‖h‖ := by
      calc (s_h - s₀) * M u₀ h ≤ s_diff h * |M u₀ h| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ s_diff h * (‖M u₀‖ * ‖h‖) := mul_le_mul_of_nonneg_left ((M u₀).le_opNorm h)
            (abs_nonneg _)
        _ ≤ (ε / 2) * ‖h‖ := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hs_M (norm_nonneg h)
    have h3 : c * s_h * ‖h‖ ≤ (ε / 2) * ‖h‖ :=
      mul_le_mul_of_nonneg_right (hcs hs_ub) (norm_nonneg h)
    have hhatwh : hatPsi hp₁ hV_lb hA1 hA3 hA4 hA5 (w + h) =
        energyFunctional f (s_h • (w + h)) := by rfl
    linarith
  rw [Real.norm_eq_abs, smul_apply, smul_eq_mul]; exact abs_le.mpr ⟨hlow, hhigh⟩

/-- Identification `fderiv ℝ (hatPsi ...) w = hatPsiDeriv ... w` for `w ≠ 0`. -/
theorem fderiv_hatPsi {w : EnergySpace N V p hp hV} (hw : w ≠ 0) :
    fderiv ℝ (hatPsi hp₁ hV_lb hA1 hA3 hA4 hA5) w = hatPsiDeriv hp₁ hV_lb hA1 hA3 hA4 hA5 w :=
  (hasFDerivAt_hatPsi hp₁ hV_lb hA1 hA3 hA4 hA5 hw).fderiv

/-- `hatPsi` is $C^1$ on `E \ {0}`. -/
theorem contDiffOn_hatPsi :
    ContDiffOn ℝ 1 (hatPsi hp₁ hV_lb hA1 hA3 hA4 hA5)
      {w : EnergySpace N V p hp hV | w ≠ 0} := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ne]
  refine ⟨fun w hw ↦ (hasFDerivAt_hatPsi hp₁ hV_lb hA1 hA3 hA4 hA5 hw).differentiableAt
    |>.differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
  rw [contDiffOn_zero]
  exact (continuousOn_hatPsiDeriv hp₁ hV_lb hA1 hA3 hA4 hA5).congr
    fun w hw ↦ fderiv_hatPsi hp₁ hV_lb hA1 hA3 hA4 hA5 hw

end

end SmoothnessOfHatPsi

end Papers.arxiv_2310_08119
