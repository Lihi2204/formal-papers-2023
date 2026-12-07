module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Werner M. Seiler, Matthias Seiss, "On the
   Numerical Integration of Singular Initial and Boundary Value Problems for Generalised
   Lane-Emden and Thomas-Fermi Equations", arXiv:2301.01041, https://arxiv.org/abs/2301.01041.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01041.LaneEmdenBVP

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chemical-Engineering Biocatalyst and Physiological Oxygen-Uptake Lane–Emden Models

This module formalizes under standard Lean axioms the chemical-engineering and physiological
applications of scalar generalised Lane–Emden initial and boundary value problems from Section
3.2.1 of Seiler and Seiss (`arXiv:2301.01041v2`):

1. **Flockerzi–Sundmacher power-law catalyst model**: global existence, uniqueness among
   $[0, 1]$-valued solutions, strict positivity, and monotonicity on $[0, 1]$ for
   $u'' + \frac{2}{x} u' = \phi^2 u^n$ with $u'(0) = 0$ and $u(1) = 1$ ($n \ge 1$).
2. **Michaelis–Menten biocatalyst pellet model**: open positivity domain `biocatalystDom`,
   local smooth IVP well-posedness and $C^2$-germ uniqueness, global Dirichlet BVP existence and
   uniqueness on $[0, 1]$ for $f(x, u) = 9 \phi^2 u / (1 + K u)$ ($K \ge 0$), and strict bounds
   $0 < \eta < 1$ on the engineering effectiveness factor
   $\eta = \frac{K + 1}{3 \phi^2} u'(1)$ whenever $\phi \neq 0$.
3. **Physiological spherical-cell oxygen uptake model**: open positivity domain `oxygenUptakeDom`,
   local smooth IVP well-posedness and $C^2$-germ uniqueness, the Hiltmann–Lory global existence
   and uniqueness theorem for $f(x, u) = a u / (u + K)$ with mixed Robin boundary condition
   $\alpha u(1) + u'(1) = \alpha$ ($a \ge 0$, $K > 0$, $\alpha > 0$), and explicit instantiation
   on all four McElwain parameter sets from Table 2.

## Main declarations

* `Papers.arxiv_2301_01041.flockerziSundmacherReaction`,
  `Papers.arxiv_2301_01041.existsUnique_flockerziSundmacher_bvp`.
* `Papers.arxiv_2301_01041.biocatalystDom`, `Papers.arxiv_2301_01041.biocatalystReaction`,
  `Papers.arxiv_2301_01041.exists_unique_biocatalyst_IVP`,
  `Papers.arxiv_2301_01041.biocatalystEffectiveness`,
  `Papers.arxiv_2301_01041.existsUnique_biocatalyst_bvp`.
* `Papers.arxiv_2301_01041.oxygenUptakeDom`, `Papers.arxiv_2301_01041.oxygenUptakeReaction`,
  `Papers.arxiv_2301_01041.exists_unique_oxygenUptake_IVP`,
  `Papers.arxiv_2301_01041.existsUnique_hiltmann_lory_oxygenBVP`,
  `Papers.arxiv_2301_01041.existsUnique_oxygen_mcElwain_table2`.

## Source correspondence

* Section 3.2.1, lines 602–671 (`fig:biocat`): Flockerzi–Sundmacher power-law kinetics,
  Michaelis–Menten biocatalyst BVP, and effectiveness factor $\eta$.
* Section 3.2.1, lines 672–746 (`tab:oxygen`, `fig:oxygen`): Hiltmann–Lory physiological oxygen
  uptake BVP with mixed Robin boundary conditions and McElwain parameter sets.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_01041

open Filter intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff

/-! ### 1. Biocatalyst Models and Effectiveness Factor -/

/-- Flockerzi–Sundmacher power-law catalyst reaction $f(x, u) = \phi^2 u^n$ for a single species
inside a spherical porous pellet ($m = 2$, $\alpha = \gamma = 1$, $\beta = 0$). -/
def flockerziSundmacherReaction (phi : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  phi ^ 2 * p.2 ^ n

/-- Definitional unfolding of `flockerziSundmacherReaction`. -/
theorem flockerziSundmacherReaction_def (phi : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    flockerziSundmacherReaction phi n p = phi ^ 2 * p.2 ^ n := rfl

/-- Global existence, uniqueness among $[0, 1]$-valued solutions, strict positivity, and
monotonicity for the Flockerzi–Sundmacher spherical catalyst Dirichlet BVP
$u'' + \frac{2}{x} u' = \phi^2 u^n$, $u'(0) = 0$, $u(1) = 1$ ($n \ge 1$). -/
theorem existsUnique_flockerziSundmacher_bvp (phi : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (∃ u : ℝ → ℝ,
      ContDiff ℝ 2 u ∧
      IsScalarLaneEmdenBVPSol 2 1 0 1 (flockerziSundmacherReaction phi n) u ∧
      MonotoneOn u (Icc 0 1) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, 0 < u x ∧ u x ≤ 1) ∧
    ∀ u₁ u₂ : ℝ → ℝ,
      IsScalarLaneEmdenBVPSol 2 1 0 1 (flockerziSundmacherReaction phi n) u₁ →
      IsScalarLaneEmdenBVPSol 2 1 0 1 (flockerziSundmacherReaction phi n) u₂ →
      (∀ x ∈ Icc (0 : ℝ) 1, u₁ x ∈ Icc (0 : ℝ) 1) →
      (∀ x ∈ Icc (0 : ℝ) 1, u₂ x ∈ Icc (0 : ℝ) 1) →
      EqOn u₁ u₂ (Icc 0 1) := by
  let f : ℝ → ℝ := fun w ↦ phi ^ 2 * w ^ n
  have hf_cont : ContinuousOn f (Icc 0 1) :=
    (continuous_const.mul (continuous_pow n)).continuousOn
  have hf0 : f 0 = 0 := by
    have hn0 : n ≠ 0 := by omega
    simp [f, zero_pow hn0]
  have hf_mono : MonotoneOn f (Icc 0 1) := by
    intro x hx y hy hxy
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy n) (sq_nonneg phi)
  have hf_lin : ∀ w ∈ Icc (0 : ℝ) 1, f w ≤ phi ^ 2 * w := by
    intro w hw
    have hpow : w ^ n ≤ w := by
      calc w ^ n ≤ w ^ 1 := pow_le_pow_of_le_one hw.1 hw.2 hn
        _ = w := pow_one w
    exact mul_le_mul_of_nonneg_left hpow (sq_nonneg phi)
  have hres := existsUnique_positive_radialLaneEmdenBVP zero_lt_one le_rfl (sq_nonneg phi)
    hf_cont hf0 hf_mono hf_lin
  have hfun : (fun p : ℝ × ℝ ↦ f p.2) = flockerziSundmacherReaction phi n := rfl
  rwa [hfun] at hres

/-- Open positivity domain $\{ (x, u) \mid 0 < 1 + K u \}$ for the Michaelis–Menten biocatalyst
reaction kinetics. -/
def biocatalystDom (K : ℝ) : Set (ℝ × ℝ) := {p | 0 < 1 + K * p.2}

/-- Definitional unfolding of `biocatalystDom`. -/
theorem biocatalystDom_def (K : ℝ) :
    biocatalystDom K = {p | 0 < 1 + K * p.2} := rfl

/-- Membership characterization for `biocatalystDom`. -/
@[simp, grind =]
theorem mem_biocatalystDom_iff (K : ℝ) (p : ℝ × ℝ) :
    p ∈ biocatalystDom K ↔ 0 < 1 + K * p.2 := Iff.rfl

/-- `biocatalystDom K` is open in $\mathbb{R} \times \mathbb{R}$. -/
theorem isOpen_biocatalystDom (K : ℝ) : IsOpen (biocatalystDom K) :=
  isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_snd))

/-- Non-negative states $(x, u)$ ($u \ge 0$, $K \ge 0$) lie in `biocatalystDom K`. -/
theorem mem_biocatalystDom_of_nonneg {K x u : ℝ} (hK : 0 ≤ K) (hu : 0 ≤ u) :
    (x, u) ∈ biocatalystDom K := by
  rw [mem_biocatalystDom_iff]; linarith [mul_nonneg hK hu]

/-- Michaelis–Menten biocatalyst reaction $f(x, u) = 9 \phi^2 \frac{u}{1 + K u}$ with Thiele
modulus $\phi$ and dimensionless Michaelis–Menten constant $K$. -/
noncomputable def biocatalystReaction (phi K : ℝ) (p : ℝ × ℝ) : ℝ :=
  9 * phi ^ 2 * (p.2 / (1 + K * p.2))

/-- Definitional unfolding of `biocatalystReaction`. -/
theorem biocatalystReaction_def (phi K : ℝ) (p : ℝ × ℝ) :
    biocatalystReaction phi K p = 9 * phi ^ 2 * (p.2 / (1 + K * p.2)) := rfl

/-- Smoothness (`ContDiffOn ℝ ∞`) of `biocatalystReaction phi K` on `biocatalystDom K`. -/
theorem contDiffOn_biocatalystReaction (phi K : ℝ) :
    ContDiffOn ℝ ∞ (biocatalystReaction phi K) (biocatalystDom K) :=
  contDiffOn_const.mul (contDiff_snd.contDiffOn.div
    (contDiff_const.add (contDiff_const.mul contDiff_snd)).contDiffOn
    fun p hp ↦ (mem_biocatalystDom_iff K p |>.mp hp).ne')

/-- Smooth local IVP well-posedness and $C^2$-germ uniqueness for the Michaelis–Menten
biocatalyst equation ($m = 2$, $N = 3$) at any $(0, u_0) \in \mathrm{biocatalystDom}(K)$. -/
theorem exists_unique_biocatalyst_IVP {phi K u₀ : ℝ} (hu₀ : (0, u₀) ∈ biocatalystDom K) :
    ∃ r > 0, ∃ u : ℝ → ℝ,
      ContDiff ℝ ∞ u ∧
      IsScalarLaneEmdenIVPSol 2 u₀ (biocatalystReaction phi K) (Ioo (-r) r) u ∧
      deriv (deriv u) 0 = (9 * phi ^ 2 * (u₀ / (1 + K * u₀))) / 3 ∧
      (∀ u' : ℝ → ℝ, ContDiffAt ℝ 2 u' 0 → u' 0 = u₀ → deriv u' 0 = 0 →
        (∀ᶠ x in 𝓝 (0 : ℝ),
          x * deriv (deriv u') x + 2 * deriv u' x = x * biocatalystReaction phi K (x, u' x)) →
        u' =ᶠ[𝓝 (0 : ℝ)] u) := by
  obtain ⟨r, hr, u, hu_sm, hu_sol, hddu0, -, hu_uniq⟩ :=
    exists_unique_contDiffOn_isScalarLaneEmdenIVPSol (m := 2) (by norm_num)
      (isOpen_biocatalystDom K) hu₀ (contDiffOn_biocatalystReaction phi K)
  refine ⟨r, hr, u, hu_sm, hu_sol, ?_, hu_uniq⟩
  rw [hddu0, biocatalystReaction_def]; norm_num

/-- Engineering effectiveness factor $\eta = \frac{K + 1}{3 \phi^2} u'(1)$ for the
Michaelis–Menten biocatalyst pellet. -/
noncomputable def biocatalystEffectiveness (phi K : ℝ) (u : ℝ → ℝ) : ℝ :=
  ((K + 1) / (3 * phi ^ 2)) * deriv u 1

/-- Definitional unfolding of `biocatalystEffectiveness`. -/
theorem biocatalystEffectiveness_def (phi K : ℝ) (u : ℝ → ℝ) :
    biocatalystEffectiveness phi K u = ((K + 1) / (3 * phi ^ 2)) * deriv u 1 := rfl

/-- Global existence, uniqueness among $[0, 1]$-valued solutions, strict positivity $0 < u \le 1$,
monotonicity, and strict effectiveness bounds $0 < \eta < 1$ (for $\phi \neq 0$) for the
Michaelis–Menten biocatalyst Dirichlet BVP $u'' + \frac{2}{x} u' = 9 \phi^2 \frac{u}{1 + K u}$,
$u'(0) = 0$, $u(1) = 1$ ($K \ge 0$). -/
theorem existsUnique_biocatalyst_bvp {phi K : ℝ} (hK : 0 ≤ K) :
    (∃ u : ℝ → ℝ,
      ContDiff ℝ 2 u ∧
      IsScalarLaneEmdenBVPSol 2 1 0 1 (biocatalystReaction phi K) u ∧
      MonotoneOn u (Icc 0 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 0 < u x ∧ u x ≤ 1) ∧
      (phi ≠ 0 → 0 < biocatalystEffectiveness phi K u ∧ biocatalystEffectiveness phi K u < 1)) ∧
    ∀ u₁ u₂ : ℝ → ℝ,
      IsScalarLaneEmdenBVPSol 2 1 0 1 (biocatalystReaction phi K) u₁ →
      IsScalarLaneEmdenBVPSol 2 1 0 1 (biocatalystReaction phi K) u₂ →
      (∀ x ∈ Icc (0 : ℝ) 1, u₁ x ∈ Icc (0 : ℝ) 1) →
      (∀ x ∈ Icc (0 : ℝ) 1, u₂ x ∈ Icc (0 : ℝ) 1) →
      EqOn u₁ u₂ (Icc 0 1) := by
  let f : ℝ → ℝ := fun w ↦ 9 * phi ^ 2 * (w / (1 + K * w))
  have hden_pos (w : ℝ) (hw : 0 ≤ w) : 0 < 1 + K * w := by linarith [mul_nonneg hK hw]
  have hf_cont : ContinuousOn f (Icc 0 1) :=
    continuousOn_const.mul (continuousOn_id.div (continuousOn_const.add
      (continuousOn_const.mul continuousOn_id)) fun w hw ↦ (hden_pos w hw.1).ne')
  have hf0 : f 0 = 0 := by simp [f]
  have hf_mono : MonotoneOn f (Icc 0 1) := by
    intro x hx y hy hxy
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_div_iff₀ (hden_pos x hx.1) (hden_pos y hy.1)]
    nlinarith [mul_nonneg hK hx.1, mul_nonneg hK hy.1]
  have hf_lin : ∀ w ∈ Icc (0 : ℝ) 1, f w ≤ (9 * phi ^ 2) * w := by
    intro w hw
    have h1 : w / (1 + K * w) ≤ w :=
      div_le_self hw.1 (by linarith [mul_nonneg hK hw.1])
    calc 9 * phi ^ 2 * (w / (1 + K * w))
        ≤ 9 * phi ^ 2 * w := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (9 * phi ^ 2) * w := by ring
  obtain ⟨⟨u, hu_c2, hu_bvp, hu_mono, hu_bounds⟩, huniq⟩ :=
    existsUnique_positive_radialLaneEmdenBVP zero_lt_one le_rfl (by positivity : 0 ≤ 9 * phi ^ 2)
      hf_cont hf0 hf_mono hf_lin
  have hu1_diff (t : ℝ) : DifferentiableAt ℝ (deriv u) t := by
    have h := hu_c2
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at h
    exact h.2.2.differentiable (by simp) t
  have hfun : (fun p : ℝ × ℝ ↦ f p.2) = biocatalystReaction phi K := rfl
  refine ⟨⟨u, hu_c2, hfun ▸ hu_bvp, hu_mono, hu_bounds, fun hphi ↦ ?_⟩, ?_⟩
  · have hphi2 : 0 < phi ^ 2 := sq_pos_of_pos (abs_pos.mpr hphi) |> fun h ↦ by
      simpa [sq_abs] using h
    let q : ℝ → ℝ := fun t ↦ t ^ 2 * deriv u t
    have hq_d (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
        HasDerivAt q (t ^ 2 * (9 * phi ^ 2 * (u t / (1 + K * u t)))) t := by
      have hode := (hu_bvp.2.2.2.2 t ⟨ht.1, ht.2.le⟩).2.2
      refine (((hasDerivAt_pow 2 t)).mul (hu1_diff t).hasDerivAt).congr_deriv ?_
      calc 2 * t ^ (2 - 1) * deriv u t + t ^ 2 * deriv (deriv u) t
          = t ^ 2 * (deriv (deriv u) t + 2 / t * deriv u t) := by field_simp [ht.1.ne']; ring
        _ = t ^ 2 * (9 * phi ^ 2 * (u t / (1 + K * u t))) := by rw [hode]
    have hq0 : q 0 = 0 := by simp [q]
    have hfg_cont : ContinuousOn (fun t ↦ t ^ 2 * (9 * phi ^ 2 * (u t / (1 + K * u t))))
        (Icc 0 1) :=
      (continuousOn_pow 2).mul (hf_cont.comp hu_bvp.1 fun t ht ↦
        ⟨(hu_bounds t ht).1.le, (hu_bounds t ht).2⟩)
    have hq1_eq : q 1 = ∫ t in (0 : ℝ)..1, t ^ 2 * (9 * phi ^ 2 * (u t / (1 + K * u t))) := by
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        ((continuousOn_pow 2).mul hu_bvp.2.1) hq_d (hfg_cont.intervalIntegrable_of_Icc zero_le_one)
      have hsub1 : ((fun x : ℝ ↦ x ^ 2) * deriv u) 1 = q 1 := rfl
      have hsub0 : ((fun x : ℝ ↦ x ^ 2) * deriv u) 0 = q 0 := rfl
      rw [hsub1, hsub0, hq0, sub_zero] at hint
      exact hint.symm
    have hdu1_eq : deriv u 1 = ∫ t in (0 : ℝ)..1, t ^ 2 * f (u t) := by
      simpa [q, f] using hq1_eq
    have hupper_fun : ∀ t ∈ Icc (0 : ℝ) 1,
        t ^ 2 * f (u t) ≤ t ^ 2 * (9 * phi ^ 2 / (1 + K)) := by
      intro t ht
      have hft_le : f (u t) ≤ f 1 :=
        hf_mono ⟨(hu_bounds t ht).1.le, (hu_bounds t ht).2⟩ ⟨zero_le_one, le_rfl⟩
          (hu_bounds t ht).2
      have hf1_eq : f 1 = 9 * phi ^ 2 / (1 + K) := by dsimp [f]; ring
      exact mul_le_mul_of_nonneg_left (hft_le.trans_eq hf1_eq) (sq_nonneg t)
    have hpos_int : 0 < ∫ t in (0 : ℝ)..1, t ^ 2 * f (u t) := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        (hfg_cont.intervalIntegrable_of_Icc zero_le_one) (fun t ht ↦ ?_) zero_lt_one
      have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
      have hu_t_pos : 0 < u t := (hu_bounds t ht_Icc).1
      have hft_pos : 0 < f (u t) := by
        dsimp [f]
        exact mul_pos (by positivity) (div_pos hu_t_pos (hden_pos (u t) hu_t_pos.le))
      exact mul_pos (sq_pos_of_pos ht.1) hft_pos
    have hu0_lt1 : u 0 < 1 := by
      by_contra hge; push Not at hge
      have h1 : u 0 = 1 := le_antisymm (hu_bounds 0 ⟨le_rfl, zero_le_one⟩).2 hge
      have hconst (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : u t = 1 :=
        le_antisymm (hu_bounds t ht).2 (h1 ▸ hu_mono ⟨le_rfl, zero_le_one⟩ ht ht.1)
      have hdu_zero (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : deriv u t = 0 := by
        have hev : u =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
          eventually_of_mem (Icc_mem_nhds ht.1 ht.2) hconst
        rw [hev.deriv_eq, deriv_const]
      have hode_half := (hu_bvp.2.2.2.2 (1 / 2) ⟨by norm_num, by norm_num⟩).2.2
      have hd2_half : deriv (deriv u) (1 / 2) = 0 := by
        have hev : deriv u =ᶠ[𝓝 (1 / 2 : ℝ)] fun _ ↦ (0 : ℝ) :=
          eventually_of_mem (Ioo_mem_nhds (by norm_num) (by norm_num)) hdu_zero
        rw [hev.deriv_eq, deriv_const]
      have hdu_half := hdu_zero (1 / 2) ⟨by norm_num, by norm_num⟩
      have hu_half := hconst (1 / 2) ⟨by norm_num, by norm_num⟩
      simp only [f, hu_half, hd2_half, hdu_half, mul_zero, add_zero] at hode_half
      have hpos_r : 0 < 9 * phi ^ 2 * (1 / (1 + K * 1)) := by
        have hK1 : 0 < 1 + K * 1 := by linarith
        positivity
      linarith
    obtain ⟨δu, hδu, hbu⟩ := Metric.continuousWithinAt_iff.mp (hu_bvp.1 0 ⟨le_rfl, zero_le_one⟩)
      ((1 - u 0) / 2) (half_pos (sub_pos.mpr hu0_lt1))
    let t₁ : ℝ := min (1 / 2) (δu / 2)
    have ht₁_pos : 0 < t₁ := lt_min (by norm_num) (half_pos hδu)
    have ht₁_le1 : t₁ ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have ht₁_Icc : t₁ ∈ Icc (0 : ℝ) 1 := ⟨ht₁_pos.le, ht₁_le1⟩
    have hut₁_lt1 : u t₁ < 1 := by
      have hdist : dist t₁ 0 < δu := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht₁_pos.le]
        exact (min_le_right _ _).trans_lt (by linarith)
      have hc := hbu ht₁_Icc hdist
      rw [Real.dist_eq] at hc
      linarith [(abs_lt.mp hc).2]
    have hlt_int : ∫ t in (0 : ℝ)..1, t ^ 2 * f (u t) <
        ∫ t in (0 : ℝ)..1, t ^ 2 * (9 * phi ^ 2 / (1 + K)) := by
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
        hfg_cont ((continuousOn_pow 2).mul continuousOn_const)
        (fun t ht ↦ hupper_fun t (Ioc_subset_Icc_self ht))
        ⟨t₁, ht₁_Icc, ?_⟩
      have hft_lt : f (u t₁) < 9 * phi ^ 2 / (1 + K) := by
        have h1 : u t₁ / (1 + K * u t₁) < 1 / (1 + K) := by
          rw [div_lt_div_iff₀ (hden_pos (u t₁) (hu_bounds t₁ ht₁_Icc).1.le) (by linarith)]
          nlinarith [mul_nonneg hK (hu_bounds t₁ ht₁_Icc).1.le]
        calc f (u t₁) = 9 * phi ^ 2 * (u t₁ / (1 + K * u t₁)) := rfl
          _ < 9 * phi ^ 2 * (1 / (1 + K)) := mul_lt_mul_of_pos_left h1 (by positivity)
          _ = 9 * phi ^ 2 / (1 + K) := by ring
      exact mul_lt_mul_of_pos_left hft_lt (sq_pos_of_pos ht₁_pos)
    have hdu1_lt : deriv u 1 < 3 * phi ^ 2 / (K + 1) := by
      have hint_sq : ∫ t in (0 : ℝ)..1, t ^ 2 = (1 / 3 : ℝ) := by
        have hd_c : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (t ^ 2) t :=
          fun t _ ↦ ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_c
          ((continuous_pow 2).intervalIntegrable 0 1)]
        norm_num
      have hrhs_eq : ∫ t in (0 : ℝ)..1, t ^ 2 * (9 * phi ^ 2 / (1 + K)) =
          3 * phi ^ 2 / (K + 1) := by
        rw [intervalIntegral.integral_mul_const, hint_sq]; ring
      linarith [hdu1_eq, hlt_int, hrhs_eq]
    have hcoef_pos : 0 < (K + 1) / (3 * phi ^ 2) := by positivity
    rw [biocatalystEffectiveness_def]
    refine ⟨mul_pos hcoef_pos (hdu1_eq ▸ hpos_int), ?_⟩
    calc ((K + 1) / (3 * phi ^ 2)) * deriv u 1
        < ((K + 1) / (3 * phi ^ 2)) * (3 * phi ^ 2 / (K + 1)) :=
            mul_lt_mul_of_pos_left hdu1_lt hcoef_pos
      _ = 1 := by field_simp [show K + 1 ≠ 0 by linarith, hphi]
  · intro u₁ u₂ hb₁ hb₂ hr₁ hr₂ x hx
    exact huniq u₁ u₂ (hfun ▸ hb₁) (hfun ▸ hb₂) hr₁ hr₂ hx

/-! ### 2. Physiological Oxygen Uptake Model (Hiltmann–Lory & McElwain) -/

/-- Open positivity domain $\{ (x, u) \mid 0 < u + K \}$ for the Michaelis–Menten spherical-cell
oxygen uptake kinetics. -/
def oxygenUptakeDom (K : ℝ) : Set (ℝ × ℝ) := {p | 0 < p.2 + K}

/-- Definitional unfolding of `oxygenUptakeDom`. -/
theorem oxygenUptakeDom_def (K : ℝ) :
    oxygenUptakeDom K = {p | 0 < p.2 + K} := rfl

/-- Membership characterization for `oxygenUptakeDom`. -/
@[simp, grind =]
theorem mem_oxygenUptakeDom_iff (K : ℝ) (p : ℝ × ℝ) :
    p ∈ oxygenUptakeDom K ↔ 0 < p.2 + K := Iff.rfl

/-- `oxygenUptakeDom K` is open in $\mathbb{R} \times \mathbb{R}$. -/
theorem isOpen_oxygenUptakeDom (K : ℝ) : IsOpen (oxygenUptakeDom K) :=
  isOpen_lt continuous_const (continuous_snd.add continuous_const)

/-- Non-negative states $(x, u)$ ($u \ge 0$) with $K > 0$ lie in `oxygenUptakeDom K`. -/
theorem mem_oxygenUptakeDom_of_nonneg {K x u : ℝ} (hK : 0 < K) (hu : 0 ≤ u) :
    (x, u) ∈ oxygenUptakeDom K := by
  rw [mem_oxygenUptakeDom_iff]; linarith

/-- Physiological Michaelis–Menten oxygen uptake reaction $f(x, u) = \frac{a u}{u + K}$. -/
noncomputable def oxygenUptakeReaction (a K : ℝ) (p : ℝ × ℝ) : ℝ :=
  a * p.2 / (p.2 + K)

/-- Definitional unfolding of `oxygenUptakeReaction`. -/
theorem oxygenUptakeReaction_def (a K : ℝ) (p : ℝ × ℝ) :
    oxygenUptakeReaction a K p = a * p.2 / (p.2 + K) := rfl

/-- Smoothness (`ContDiffOn ℝ ∞`) of `oxygenUptakeReaction a K` on `oxygenUptakeDom K`. -/
theorem contDiffOn_oxygenUptakeReaction (a K : ℝ) :
    ContDiffOn ℝ ∞ (oxygenUptakeReaction a K) (oxygenUptakeDom K) :=
  (contDiff_const.mul contDiff_snd).contDiffOn.div
    (contDiff_snd.add contDiff_const).contDiffOn
    fun p hp ↦ (mem_oxygenUptakeDom_iff K p |>.mp hp).ne'

/-- Smooth local IVP well-posedness and $C^2$-germ uniqueness for the physiological oxygen uptake
equation ($m = 2$, $N = 3$) at any $(0, u_0) \in \mathrm{oxygenUptakeDom}(K)$. -/
theorem exists_unique_oxygenUptake_IVP {a K u₀ : ℝ} (hu₀ : (0, u₀) ∈ oxygenUptakeDom K) :
    ∃ r > 0, ∃ u : ℝ → ℝ,
      ContDiff ℝ ∞ u ∧
      IsScalarLaneEmdenIVPSol 2 u₀ (oxygenUptakeReaction a K) (Ioo (-r) r) u ∧
      deriv (deriv u) 0 = (a * u₀ / (u₀ + K)) / 3 ∧
      (∀ u' : ℝ → ℝ, ContDiffAt ℝ 2 u' 0 → u' 0 = u₀ → deriv u' 0 = 0 →
        (∀ᶠ x in 𝓝 (0 : ℝ),
          x * deriv (deriv u') x + 2 * deriv u' x = x * oxygenUptakeReaction a K (x, u' x)) →
        u' =ᶠ[𝓝 (0 : ℝ)] u) := by
  obtain ⟨r, hr, u, hu_sm, hu_sol, hddu0, -, hu_uniq⟩ :=
    exists_unique_contDiffOn_isScalarLaneEmdenIVPSol (m := 2) (by norm_num)
      (isOpen_oxygenUptakeDom K) hu₀ (contDiffOn_oxygenUptakeReaction a K)
  refine ⟨r, hr, u, hu_sm, hu_sol, ?_, hu_uniq⟩
  rw [hddu0, oxygenUptakeReaction_def]; norm_num

/-- **Hiltmann–Lory global existence and uniqueness theorem** for the steady-state spherical-cell
oxygen uptake BVP $u'' + \frac{2}{x} u' = \frac{a u}{u + K}$, $u'(0) = 0$, $\alpha u(1) + u'(1) =
\alpha$ ($a \ge 0$, $K > 0$, $\alpha > 0$): existence of a global $C^2$ positive monotone
solution with $0 < u(x) \le 1$, and uniqueness among all $[0, 1]$-valued solutions on $[0, 1]$. -/
theorem existsUnique_hiltmann_lory_oxygenBVP {a K α : ℝ} (ha : 0 ≤ a) (hK : 0 < K) (hα : 0 < α) :
    (∃ u : ℝ → ℝ,
      ContDiff ℝ 2 u ∧
      IsScalarLaneEmdenBVPSol 2 α 1 α (oxygenUptakeReaction a K) u ∧
      MonotoneOn u (Icc 0 1) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, 0 < u x ∧ u x ≤ 1) ∧
    ∀ u₁ u₂ : ℝ → ℝ,
      IsScalarLaneEmdenBVPSol 2 α 1 α (oxygenUptakeReaction a K) u₁ →
      IsScalarLaneEmdenBVPSol 2 α 1 α (oxygenUptakeReaction a K) u₂ →
      (∀ x ∈ Icc (0 : ℝ) 1, u₁ x ∈ Icc (0 : ℝ) 1) →
      (∀ x ∈ Icc (0 : ℝ) 1, u₂ x ∈ Icc (0 : ℝ) 1) →
      EqOn u₁ u₂ (Icc 0 1) := by
  let f : ℝ → ℝ := fun w ↦ a * w / (w + K)
  have hden_pos (w : ℝ) (hw : 0 ≤ w) : 0 < w + K := by linarith
  have hf_cont : ContinuousOn f (Icc 0 1) :=
    (continuousOn_const.mul continuousOn_id).div
      (continuousOn_id.add continuousOn_const) fun w hw ↦ (hden_pos w hw.1).ne'
  have hf0 : f 0 = 0 := by simp [f]
  have hf_mono : MonotoneOn f (Icc 0 1) := by
    intro x hx y hy hxy
    rw [div_le_div_iff₀ (hden_pos x hx.1) (hden_pos y hy.1)]
    nlinarith [mul_nonneg ha hK.le]
  have hf_lin : ∀ w ∈ Icc (0 : ℝ) 1, f w ≤ (a / K) * w := by
    intro w hw
    calc a * w / (w + K)
        = (a / (w + K)) * w := by ring
      _ ≤ (a / K) * w :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left ha hK (by linarith [hw.1])) hw.1
  have hres := existsUnique_positive_radialLaneEmdenBVP hα zero_le_one (div_nonneg ha hK.le)
    hf_cont hf0 hf_mono hf_lin
  have hfun : (fun p : ℝ × ℝ ↦ f p.2) = oxygenUptakeReaction a K := rfl
  rwa [hfun] at hres

/-- Instantiation of `existsUnique_hiltmann_lory_oxygenBVP` on all four McElwain parameter sets
from McElwain's physiological oxygen-uptake benchmark table (`a`, `K`, `α`):
1. `(0.38065, 0.03119, 5)`,
2. `(0.38065, 0.03119, 0.5)`,
3. `(0.76129, 0.03119, 5)`,
4. `(0.38065, 0.31187, 5)`. -/
theorem existsUnique_oxygen_mcElwain_table2 :
    let p1 : ℝ × ℝ × ℝ := (0.38065, 0.03119, 5)
    let p2 : ℝ × ℝ × ℝ := (0.38065, 0.03119, 0.5)
    let p3 : ℝ × ℝ × ℝ := (0.76129, 0.03119, 5)
    let p4 : ℝ × ℝ × ℝ := (0.38065, 0.31187, 5)
    ∀ p ∈ ({p1, p2, p3, p4} : Set (ℝ × ℝ × ℝ)),
      (∃ u : ℝ → ℝ,
        ContDiff ℝ 2 u ∧
        IsScalarLaneEmdenBVPSol 2 p.2.2 1 p.2.2 (oxygenUptakeReaction p.1 p.2.1) u ∧
        MonotoneOn u (Icc 0 1) ∧
        ∀ x ∈ Icc (0 : ℝ) 1, 0 < u x ∧ u x ≤ 1) ∧
      ∀ u₁ u₂ : ℝ → ℝ,
        IsScalarLaneEmdenBVPSol 2 p.2.2 1 p.2.2 (oxygenUptakeReaction p.1 p.2.1) u₁ →
        IsScalarLaneEmdenBVPSol 2 p.2.2 1 p.2.2 (oxygenUptakeReaction p.1 p.2.1) u₂ →
        (∀ x ∈ Icc (0 : ℝ) 1, u₁ x ∈ Icc (0 : ℝ) 1) →
        (∀ x ∈ Icc (0 : ℝ) 1, u₂ x ∈ Icc (0 : ℝ) 1) →
        EqOn u₁ u₂ (Icc 0 1) := by
  intro p1 p2 p3 p4 p hp
  rcases hp with rfl | rfl | rfl | rfl <;>
    exact existsUnique_hiltmann_lory_oxygenBVP (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2301_01041
