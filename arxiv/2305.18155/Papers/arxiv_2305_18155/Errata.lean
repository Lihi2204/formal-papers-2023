module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Henkel, Stoimen Stoimenov, "Dynamical
   symmetries in the non-equilibrium dynamics of the directed spherical model", arXiv:2305.18155
   (v2), https://arxiv.org/abs/2305.18155v2, DOI: https://doi.org/10.1016/j.nuclphysb.2023.116379.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18155.Defs
public import Papers.arxiv_2305_18155.VolterraEquation
public import Papers.arxiv_2305_18155.SmallPLaplace
public import Papers.arxiv_2305_18155.SubcriticalAsymptotics
public import Papers.arxiv_2305_18155.RenewalAndSubcritical
public import Papers.arxiv_2305_18155.SupercriticalPole
public import Papers.arxiv_2305_18155.ResponseFourierInversion
public import Papers.arxiv_2305_18155.CorrelatorRelevance
public import Papers.arxiv_2305_18155.MetaConformalWard
public import Papers.arxiv_2305_18155.MetaSchrodingerWard
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Consolidated Case-1 Errata Counterexamples, Repairs & Non-Vacuity (`arXiv:2305.18155v2`)

Formal counterexamples, sharp repairs, and unconditional non-degenerate joint-hypothesis
non-vacuity witnesses for Henkel and Stoimenov, *Dynamical symmetries in the non-equilibrium
dynamics of the directed spherical model* (`arXiv:2305.18155v2`, *Nucl. Phys. B* **997**, 116379
(2023)). All declarations live strictly in `namespace Papers.arxiv_2305_18155`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_18155

open Filter MeasureTheory Set
open scoped Topology

/-- Erratum 1 counterexample (`eq. (22)`, L492): printed `\sqrt{\pi}/v` at `d=3,\digamma=-1/2`. -/
theorem erratum1_eq22_counterexample :
    (Real.sqrt Real.pi / 1) * msAutoResp 3 (-1 / 2) 2 1 ≠
      (2 * (1 : ℝ) * (2 - 1))⁻¹ * (4 * Real.pi * 1) ^ (-((3 : ℝ) - 1) / 2) *
        ((2 : ℝ) / 1 - 1) ^ (-((3 : ℝ) - 1) / 2) * ((2 : ℝ) / 1) ^ (-(-1 / 2 : ℝ) / 2) :=
  eq22_erratum_counterexample 3 (-1 / 2) one_pos one_pos one_lt_two

/-- Erratum 1 sharp repair (`eq. (22)`, L492): `2\pi/v` restores the Fourier-inversion amplitude. -/
theorem erratum1_eq22_repair (d digamma : ℝ) {v t s : ℝ} (hv : 0 < v) (hs : 0 < s)
    (hst : s < t) :
    (2 * Real.pi / v) * msAutoResp d digamma t s =
      (2 * v * (t - s))⁻¹ * (4 * Real.pi * s) ^ (-(d - 1) / 2) *
        (t / s - 1) ^ (-(d - 1) / 2) * (t / s) ^ (-digamma / 2) :=
  msAutoResp_prefactor_repair d digamma hv hs hst

/-- Erratum 2 counterexample (`eq. (23)`, L504–515): Kummer integral diverges for `T < T_c`. -/
theorem erratum2_eq23_kummer_divergent_counterexample :
    ¬ IntervalIntegrable
      (fun τ : ℝ => Real.exp (2 * (0 : ℝ) * τ) * τ ^ digammaExp 3 (-1 / 2) 0) volume 0 1 :=
  not_intervalIntegrable_exp_mul_rpow_below_tc (d := 3) (α := -1 / 2) (T := 0) (s := 1) 0
    (criticalTemp_pos (by norm_num)) (by norm_num) one_pos

/-- Erratum 2 sharp repair (`eq. (23)`, L504–515): `1 + \digamma > 0` and exact Kummer evaluation
at `T = T_c(d)` for `d > 2, -1 < \alpha < 0`. -/
theorem erratum2_eq23_kummer_repair {d α s : ℝ} (qPerpSq : ℝ) (hd : 2 < d)
    (hα1 : -1 < α) (hα0 : α < 0) (hs : 0 < s) :
    let dg := digammaExp d α (criticalTemp d)
    0 < 1 + dg ∧
      ∫ τ in (0 : ℝ)..s, Real.exp (2 * qPerpSq * τ) * τ ^ dg =
        (1 + dg)⁻¹ * s ^ (1 + dg) *
          SpecialFunctions.confluentHypergeometric (1 + dg) (2 + dg) (2 * qPerpSq * s) :=
  have hpos := one_add_digammaExp_tc_pos hd hα1 hα0
  ⟨hpos, integral_exp_mul_rpow_eq_confluentHypergeometric qPerpSq hpos hs⟩

/-- Erratum 3 counterexample (`condx1`, L756–757): non-uniqueness along
`\gamma_a + \gamma_b = \beta`. -/
theorem erratum3_condx1_counterexample :
    let par_a : OpParams := ⟨1, 2, 0⟩
    let par_b : OpParams := ⟨0, 0, 0⟩
    par_a.delta ≠ par_b.delta ∧ par_a.gamma ≠ par_b.gamma ∧
    ∀ tag : MCGenTag, ∀ t_a t_b q : ℝ, 0 < t_b → t_b < t_a → 0 < q →
      mcTwoPtWard 2 par_a par_b tag
        (fun (a, b, r) => mcAgeingTwoPtMedium 1 2 par_a par_b a b r) t_a t_b q = 0 :=
  mcCondX1_counterexample 1

/-- Erratum 3 sharp repair (`condx1`, L756–757): uniqueness when `\gamma_a + \gamma_b \ne \beta`. -/
theorem erratum3_condx1_repair {β : ℂ} (par_a par_b : OpParams) (h : mcCondX1 β par_a par_b)
    (hne : par_a.gamma + par_b.gamma ≠ β) :
    par_a.delta = par_b.delta ∧ par_a.gamma = par_b.gamma :=
  mcCondX1_unique_of_ne par_a par_b h hne

/-- Erratum 4 counterexample (`dynmetasch`, L807): printed `+3/2` sign fails on exact solutions. -/
theorem erratum4_dynmetasch_counterexample :
    let par_a : OpParams := ⟨1, 1, 0⟩
    let par_b : OpParams := ⟨1, 1, 0⟩
    let f : ℝ × ℝ × ℝ → ℂ := fun (τ, q, p) => msStdTwoPtMedium 1 2 (1 / 2) par_a par_b τ q p
    (∀ τ > 0, ∀ q > 0, ∀ p : ℝ, msRepairedDynOp par_a par_b f τ q p = 0 ∧
        msStdY0Op 2 par_a par_b f τ q p = 0 ∧ msGalOp (1 / 2) f τ q p = 0) ∧
    (∀ tag : MSGenTag, ∀ t_a t_b q p : ℝ, 0 < t_b → t_b < t_a → 0 < q →
      msTwoPtWard 2 (1 / 2) par_a par_b tag (fun (a, b, r, x) => f (a - b, r, x))
        t_a t_b q p = 0) ∧
    msErroneousDynOp par_a par_b f 1 1 0 = 3 * Complex.exp (Complex.I / 2) ∧
    msErroneousDynOp par_a par_b f 1 1 0 ≠ 0 :=
  msDynmetasch_counterexample

/-- Erratum 4 sharp repair (`dynmetasch`, L807): `-3/2` (`msRepairedDynOp`) matches `X_0` Ward. -/
theorem erratum4_dynmetasch_repair (β mass : ℂ) (par_a par_b : OpParams)
    (hξa : par_a.xi = 0) (hξb : par_b.xi = 0) (f : ℝ × ℝ × ℝ → ℂ) (t_a t_b q p : ℝ)
    (hτ : DifferentiableAt ℝ (fun s => f (s, q, p)) (t_a - t_b)) :
    let F : ℝ × ℝ × ℝ × ℝ → ℂ := fun (a, b, r, s) => f (a - b, r, s)
    msTwoPtWard β mass par_a par_b .xm1 F t_a t_b q p = 0 ∧
    msTwoPtWard β mass par_a par_b .ym1 F t_a t_b q p = 0 ∧
    msTwoPtWard β mass par_a par_b .ypm F t_a t_b q p = 0 ∧
    msTwoPtWard β mass par_a par_b .m0 F t_a t_b q p = 0 ∧
    msTwoPtWard β mass par_a par_b .x0 F t_a t_b q p =
      -msRepairedDynOp par_a par_b f (t_a - t_b) q p ∧
    msTwoPtWard β mass par_a par_b .y0 F t_a t_b q p =
      -msStdY0Op β par_a par_b f (t_a - t_b) q p ∧
    msTwoPtWard β mass par_a par_b .ypp F t_a t_b q p =
      -Complex.I * msGalOp mass f (t_a - t_b) q p :=
  msTwoPtWard_std_reduction β mass par_a par_b hξa hξb f t_a t_b q p hτ

/-- Erratum 5 counterexample (`Sec. 5.1 eq. (50)`, L876): at `d = 3, \digamma = -1/2, v = 1,
t = 2, s = 1, q_1 = 1, q_\perp^2 = 0`, printed `\xi_1 = -\xi_2 = \digamma/2` disagrees with
`msRespFourier`. -/
theorem erratum5_sec51_xi_sign_counterexample :
    let β : ℂ := -1 / (2 * ((1 : ℝ) : ℂ))
    let par_a : OpParams :=
      ⟨(((3 : ℝ) : ℂ) + 1) / 4, -1 / (4 * ((1 : ℝ) : ℂ)), ((-1 / 2 : ℝ) : ℂ) / 2⟩
    let par_b : OpParams :=
      ⟨(((3 : ℝ) : ℂ) + 1) / 4, -1 / (4 * ((1 : ℝ) : ℂ)), -((-1 / 2 : ℝ) : ℂ) / 2⟩
    msAgeingTwoPtRadial 1 (((3 : ℝ) : ℂ) - 1) β (1 / 2) par_a par_b 2 1 1 0 ≠
      msRespFourier 1 (-1 / 2) 2 1 1 0 := by
  intro β par_a par_b h
  have h1 : msAgeingTwoPtRadial 1 (((3 : ℝ) : ℂ) - 1) β (1 / 2) par_a par_b 2 1 1 0 =
      Complex.exp (-2 * Complex.I) * (((2 : ℝ) ^ (-1 / 4 : ℝ) : ℝ) : ℂ) := by
    rw [msAgeingTwoPtRadial_def]; dsimp only [β, par_a, par_b]
    rw [show (-((((3 : ℝ) : ℂ) + 1) / 4) - (((3 : ℝ) : ℂ) + 1) / 4 +
        (-1 / (4 * ((1 : ℝ) : ℂ)) + -1 / (4 * ((1 : ℝ) : ℂ))) / (-1 / (2 * ((1 : ℝ) : ℂ))) +
        (((3 : ℝ) : ℂ) - 1) / 2) = 0 by norm_num,
      show ((-1 / (4 * ((1 : ℝ) : ℂ)) + -1 / (4 * ((1 : ℝ) : ℂ))) /
        (-1 / (2 * ((1 : ℝ) : ℂ))) - 1) = 0 by norm_num,
      show (((-1 / 2 : ℝ) : ℂ) / 2) = ((-1 / 4 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by norm_num),
      show Complex.I * ((2 - 1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) / (-1 / (2 * ((1 : ℝ) : ℂ))) -
        ((0 : ℝ) : ℂ) * ((2 - 1 : ℝ) : ℂ) / (2 * (1 / 2 : ℂ)) = -2 * Complex.I by simp; ring,
      Complex.cpow_zero, Complex.cpow_zero, Complex.ofReal_one, Complex.one_cpow]
    ring
  have h2 : msRespFourier 1 (-1 / 2) 2 1 1 0 =
      Complex.exp (-2 * Complex.I) * (((1 / 2 : ℝ) ^ (-1 / 4 : ℝ) : ℝ) : ℂ) := by
    rw [msRespFourier_def, show -2 * Complex.I * ((1 * 1 * (2 - 1) : ℝ) : ℂ) -
      ((0 * (2 - 1) : ℝ) : ℂ) = -2 * Complex.I by norm_num]
    norm_num
  rw [h1, h2] at h
  have hreal := Complex.ofReal_inj.mp (mul_left_cancel₀ (Complex.exp_ne_zero _) h)
  have hlt : (2 : ℝ) ^ (-1 / 4 : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hgt : (1 : ℝ) < (1 / 2 : ℝ) ^ (-1 / 4 : ℝ) := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
      show -(-1 / 4 : ℝ) = 1 / 4 by norm_num]
    exact Real.one_lt_rpow one_lt_two (by norm_num)
  linarith

/-- Erratum 5 sharp repair (`Sec. 5.1 eq. (50)`, L876): `\xi_1 = -\xi_2 = -\digamma/2`
reproduces `msRespFourier` identically. -/
theorem erratum5_sec51_xi_sign_repair (d digamma : ℝ) {v t s q₁ : ℝ} (hv : v ≠ 0)
    (hs : 0 < s) (hst : s < t) (hq : 0 < q₁) (qPerpSq : ℝ) :
    let β : ℂ := -1 / (2 * (v : ℂ))
    let par_a : OpParams := ⟨((d : ℂ) + 1) / 4, -1 / (4 * (v : ℂ)), -(digamma : ℂ) / 2⟩
    let par_b : OpParams := ⟨((d : ℂ) + 1) / 4, -1 / (4 * (v : ℂ)), (digamma : ℂ) / 2⟩
    msAgeingTwoPtRadial 1 ((d : ℂ) - 1) β (1 / 2) par_a par_b t s q₁ qPerpSq =
      msRespFourier v digamma t s q₁ qPerpSq := by
  intro β par_a par_b
  have hv_c : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
  have ht : 0 < t := hs.trans hst
  rw [msAgeingTwoPtRadial_def, msRespFourier_def]; dsimp only [β, par_a, par_b]
  have hpow_ts : (t : ℂ) ^ (-(digamma : ℂ) / 2) * (s : ℂ) ^ ((digamma : ℂ) / 2) =
      (((s / t) ^ (digamma / 2) : ℝ) : ℂ) := by
    rw [show -(digamma : ℂ) / 2 = ((-digamma / 2 : ℝ) : ℂ) by push_cast; ring,
      show (digamma : ℂ) / 2 = ((digamma / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow ht.le, ← Complex.ofReal_cpow hs.le, ← Complex.ofReal_mul]
    congr 1; rw [Real.div_rpow hs.le ht.le, show -digamma / 2 = -(digamma / 2) by ring,
      Real.rpow_neg ht.le, mul_comm, ← div_eq_mul_inv]
  rw [show (-(((d : ℂ) + 1) / 4) - ((d : ℂ) + 1) / 4 +
      (-1 / (4 * (v : ℂ)) + -1 / (4 * (v : ℂ))) / (-1 / (2 * (v : ℂ))) +
      ((d : ℂ) - 1) / 2) = 0 by field_simp [hv_c]; ring,
    show ((-1 / (4 * (v : ℂ)) + -1 / (4 * (v : ℂ))) / (-1 / (2 * (v : ℂ))) - 1) = 0 by
      field_simp [hv_c]; ring,
    Complex.cpow_zero, ← Complex.ofReal_zero, ← Complex.ofReal_cpow hq.le, Real.rpow_zero,
    Complex.ofReal_one, mul_one, mul_one, one_mul, hpow_ts,
    show Complex.I * ((t - s : ℝ) : ℂ) * (q₁ : ℂ) / (-1 / (2 * (v : ℂ))) -
      (qPerpSq : ℂ) * ((t - s : ℝ) : ℂ) / (2 * (1 / 2 : ℂ)) =
      -2 * Complex.I * ((v * q₁ * (t - s) : ℝ) : ℂ) - ((qPerpSq * (t - s) : ℝ) : ℂ) by
        push_cast; field_simp [hv_c]]
  exact mul_comm _ _

private lemma mcAgeingTwoPtMedium_symm_eq (aleph v cAlpha gInf digamma : ℝ) (δ : ℂ)
    (hv : v ≠ 0) {t s q₁ : ℝ} (hs : 0 < s) (hst : s < t) (hq₁ : 0 < q₁) :
    mcAgeingTwoPtMedium ((cAlpha / gInf : ℝ) : ℂ) (-1 / (2 * (v : ℂ)))
        ⟨δ, (aleph : ℂ) / 2 * (-1 / (2 * (v : ℂ))), -(digamma : ℂ) / 2⟩
        ⟨δ, (aleph : ℂ) / 2 * (-1 / (2 * (v : ℂ))), -(digamma : ℂ) / 2⟩ t s q₁ =
      Complex.exp (-2 * Complex.I * ((v * q₁ * (t - s) : ℝ) : ℂ)) *
        (((cAlpha / gInf * (t * s) ^ (-digamma / 2) * q₁ ^ (aleph - 1) : ℝ) : ℂ)) *
        ((t - s : ℝ) : ℂ) ^ (-2 * δ + (aleph : ℂ)) := by
  have hv_c : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
  have hβ_ne : (-1 / (2 * (v : ℂ))) ≠ 0 :=
    div_ne_zero (by norm_num) (mul_ne_zero two_ne_zero hv_c)
  have ht : 0 < t := hs.trans hst
  rw [mcAgeingTwoPtMedium_def]
  rw [show -δ - δ + ((aleph : ℂ) / 2 * (-1 / (2 * (v : ℂ))) +
      (aleph : ℂ) / 2 * (-1 / (2 * (v : ℂ)))) / (-1 / (2 * (v : ℂ))) =
      -2 * δ + (aleph : ℂ) by field_simp [hβ_ne]; ring,
    show ((aleph : ℂ) / 2 * (-1 / (2 * (v : ℂ))) +
      (aleph : ℂ) / 2 * (-1 / (2 * (v : ℂ)))) / (-1 / (2 * (v : ℂ))) - 1 =
      ((aleph - 1 : ℝ) : ℂ) by field_simp [hβ_ne]; push_cast; ring,
    ← Complex.ofReal_cpow hq₁.le,
    show -(digamma : ℂ) / 2 = ((-digamma / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow ht.le, ← Complex.ofReal_cpow hs.le,
    show Complex.I * ((t - s : ℝ) : ℂ) * (q₁ : ℂ) / (-1 / (2 * (v : ℂ))) =
      -2 * Complex.I * ((v * q₁ * (t - s) : ℝ) : ℂ) by push_cast; field_simp [hv_c],
    ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    mul_assoc _ (((t - s : ℝ) : ℂ) ^ (-2 * δ + (aleph : ℂ))),
    mul_comm (((t - s : ℝ) : ℂ) ^ (-2 * δ + (aleph : ℂ))), ← mul_assoc, ← Complex.ofReal_mul,
    show cAlpha / gInf * t ^ (-digamma / 2) * s ^ (-digamma / 2) * q₁ ^ (aleph - 1) =
      cAlpha / gInf * (t * s) ^ (-digamma / 2) * q₁ ^ (aleph - 1) by
        rw [Real.mul_rpow ht.le hs.le]; ring]
  ring

/-- Erratum 6 counterexample (`Sec. 6 eq. (57)`, L984): for every `\aleph \in (0, 1)`, printed
`\delta = (1 + \aleph)/4` differs from `\aleph/2` and disagrees with `corrInitFourier` at
`(4, 1, 1, 0)`. -/
theorem erratum6_sec6_delta_counterexample {aleph : ℝ} (haleph : aleph ∈ Set.Ioo (0 : ℝ) 1)
    {v cAlpha gInf : ℝ} (hv : v ≠ 0) (hc : 0 < cAlpha) (hg : 0 < gInf) (digamma : ℝ) :
    let β : ℂ := -1 / (2 * (v : ℂ))
    let par : OpParams := ⟨(1 + (aleph : ℂ)) / 4, (aleph : ℂ) / 2 * β, -(digamma : ℂ) / 2⟩
    (1 + aleph) / 4 ≠ aleph / 2 ∧
    -par.delta - par.delta + (par.gamma + par.gamma) / β = (((aleph - 1) / 2 : ℝ) : ℂ) ∧
    (((aleph - 1) / 2 : ℝ) : ℂ) ≠ 0 ∧
    mcAgeingTwoPtMedium ((cAlpha / gInf : ℝ) : ℂ) β par par 4 1 1 ≠
      corrInitFourier v (aleph - 1) cAlpha gInf digamma 4 1 1 0 := by
  intro β par
  have hv_c : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
  have hβ_ne : β ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero two_ne_zero hv_c)
  refine ⟨by linarith [haleph.2], by dsimp only [par]; push_cast; field_simp [hβ_ne]; ring,
    Complex.ofReal_ne_zero.mpr (by linarith [haleph.2]), fun h => ?_⟩
  dsimp only [β, par] at h
  have hmc := mcAgeingTwoPtMedium_symm_eq aleph v cAlpha gInf digamma
    ((1 + (aleph : ℂ)) / 4) hv (t := 4) (s := 1) (q₁ := 1) one_pos (by norm_num) one_pos
  rw [show -2 * ((1 + (aleph : ℂ)) / 4) + (aleph : ℂ) = (((aleph - 1) / 2 : ℝ) : ℂ) by
      push_cast; ring,
    show (4 - 1 : ℝ) = 3 by norm_num, ← Complex.ofReal_cpow (by norm_num)] at hmc
  have hcorr : corrInitFourier v (aleph - 1) cAlpha gInf digamma 4 1 1 0 =
      Complex.exp (-2 * Complex.I * ((v * 1 * 3 : ℝ) : ℂ)) *
        (((cAlpha / gInf * (4 * 1) ^ (-digamma / 2) * (1 : ℝ) ^ (aleph - 1) : ℝ) : ℂ)) := by
    rw [corrInitFourier_def, show (4 - 1 : ℝ) = 3 by norm_num]
    simp only [zero_mul, abs_one]; push_cast; ring
  rw [hmc, hcorr, mul_assoc, ← Complex.ofReal_mul] at h
  have hreal := Complex.ofReal_inj.mp (mul_left_cancel₀ (Complex.exp_ne_zero _) h)
  have hpos : 0 < cAlpha / gInf * (4 * 1) ^ (-digamma / 2) * (1 : ℝ) ^ (aleph - 1) := by
    rw [Real.one_rpow,
      mul_one]; exact mul_pos (div_pos hc hg) (Real.rpow_pos_of_pos (by norm_num) _)
  have h3_eq : (3 : ℝ) ^ ((aleph - 1) / 2) = 1 :=
    mul_left_cancel₀ hpos.ne' (hreal.trans (mul_one _).symm)
  have h3_lt : (3 : ℝ) ^ ((aleph - 1) / 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [haleph.2])
  linarith

/-- Erratum 6 concrete specialization at `\aleph = 1/2`. -/
theorem erratum6_sec6_delta_counterexample_half :
    let β : ℂ := -1 / (2 * ((1 : ℝ) : ℂ))
    let par : OpParams := ⟨(1 + ((1 / 2 : ℝ) : ℂ)) / 4, ((1 / 2 : ℝ) : ℂ) / 2 * β,
      -((digammaExp 3 (-1 / 2) 0 : ℝ) : ℂ) / 2⟩
    (1 + (1 / 2 : ℝ)) / 4 ≠ (1 / 2 : ℝ) / 2 ∧
    mcAgeingTwoPtMedium (((1 / 1 : ℝ) : ℂ)) β par par 4 1 1 ≠
      corrInitFourier 1 (1 / 2 - 1) 1 1 (digammaExp 3 (-1 / 2) 0) 4 1 1 0 :=
  let h := erratum6_sec6_delta_counterexample (aleph := 1 / 2) ⟨by norm_num, by norm_num⟩
    (v := 1) (cAlpha := 1) (gInf := 1) one_ne_zero one_pos one_pos (digammaExp 3 (-1 / 2) 0)
  ⟨h.1, h.2.2.2⟩

/-- Erratum 6 sharp repair (`Sec. 6 eq. (57)`, L984): `\delta = \aleph/2 = (1 + \alpha)/2` makes
`-2\delta + 2\gamma/\beta = 0` and restores agreement with `corrInitFourier`. -/
theorem erratum6_sec6_delta_repair (aleph : ℝ) {v cAlpha gInf : ℝ} (hv : v ≠ 0)
    (digamma : ℝ) {t s q₁ : ℝ} (hs : 0 < s) (hst : s < t) (hq₁ : 0 < q₁) :
    let α : ℝ := aleph - 1
    let β : ℂ := -1 / (2 * (v : ℂ))
    let δ : ℂ := ((1 + α) / 2 : ℝ)
    let γ : ℂ := (aleph : ℂ) / 2 * β
    let par : OpParams := ⟨δ, γ, -(digamma : ℂ) / 2⟩
    δ = (aleph / 2 : ℝ) ∧ -2 * δ + 2 * (γ / β) = 0 ∧
    mcAgeingTwoPtMedium ((cAlpha / gInf : ℝ) : ℂ) β par par t s q₁ =
      corrInitFourier v α cAlpha gInf digamma t s q₁ 0 := by
  intro α β δ γ par
  have hv_c : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
  have hβ_ne : β ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero two_ne_zero hv_c)
  have hδ_c : δ = (aleph : ℂ) / 2 := by dsimp only [δ, α]; push_cast; ring
  refine ⟨by dsimp only [δ, α]; congr 1; ring,
    by rw [hδ_c]; dsimp only [γ]; field_simp [hβ_ne]; ring, ?_⟩
  dsimp only [β, γ, par]
  have hmc := mcAgeingTwoPtMedium_symm_eq aleph v cAlpha gInf digamma δ hv hs hst hq₁
  rw [show -2 * δ + (aleph : ℂ) = 0 by rw [hδ_c]; ring, Complex.cpow_zero, mul_one] at hmc
  rw [hmc, corrInitFourier_def, abs_of_pos hq₁]; simp only [zero_mul]
  dsimp only [α]; push_cast; ring

private lemma ne_neg_nat_of_Ioo (x : ℝ) (hx1 : -1 < x) (hx0 : x < 0) (m : ℕ) : x ≠ -(m : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp; linarith
  · have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm; linarith

private lemma algebraicAmpF_ne_zero {d : ℝ} (hgam : ∀ m : ℕ, 1 - d / 2 ≠ -(m : ℝ)) :
    algebraicAmpF d ≠ 0 := by
  rw [algebraicAmpF_def]
  exact mul_ne_zero (Real.rpow_pos_of_pos (by positivity) _).ne'
    (mt (Real.Gamma_eq_zero_iff (1 - d / 2)).mp (not_exists.mpr hgam))

/-- Erratum 7 counterexample (`Table A1`, L1140, L1143): printed `(8\pi)^{-1/2} \Gamma(1 - d/2)`
differs from `algebraicAmpF d` for `2 < d < 4` and fails as the `d = 3` small-`p` limit. -/
theorem erratum7_tableA1_ampF_counterexample :
    (∀ {d : ℝ}, 2 < d → d < 4 →
      (8 * Real.pi) ^ (-1 / 2 : ℝ) * Real.Gamma (1 - d / 2) ≠ algebraicAmpF d) ∧
    (8 * Real.pi) ^ (-1 / 2 : ℝ) * Real.Gamma (1 - (3 : ℝ) / 2) ≠ algebraicAmpF 3 ∧
    ¬ Tendsto (fun p : ℝ =>
        (LaplaceTransform.realLaplaceTransform (auxF 3) p - momentF 3 0) / p ^ ((3 : ℝ) / 2 - 1))
      (𝓝[>] 0) (𝓝 ((8 * Real.pi) ^ (-1 / 2 : ℝ) * Real.Gamma (1 - (3 : ℝ) / 2))) := by
  have hgen : ∀ {d : ℝ}, 2 < d → d < 4 →
      (8 * Real.pi) ^ (-1 / 2 : ℝ) * Real.Gamma (1 - d / 2) ≠ algebraicAmpF d := by
    intro d hd2 hd4 h
    have hgam : Real.Gamma (1 - d / 2) ≠ 0 := mt (Real.Gamma_eq_zero_iff _).mp
      (not_exists.mpr (ne_neg_nat_of_Ioo (1 - d / 2) (by linarith) (by linarith)))
    rw [algebraicAmpF_def] at h
    have h8pi : 1 < 8 * Real.pi := by linarith [Real.two_le_pi]
    linarith [(Real.rpow_right_inj (by positivity) h8pi.ne').mp (mul_right_cancel₀ hgam h)]
  have h3 := hgen (by norm_num : (2 : ℝ) < 3) (by norm_num)
  exact ⟨hgen, h3, fun hlim => h3 (tendsto_nhds_unique hlim
    (tendsto_laplace_auxF_sub_momentF_mid (by norm_num) (by norm_num)))⟩

/-- Erratum 7 sharp repair (`Table A1`, L1140, L1143): `(8\pi)^{-d/2}\Gamma(1-d/2)` is the exact
small-`p` limit for `2 < d < 4`. -/
theorem erratum7_tableA1_ampF_repair {d : ℝ} (hd2 : 2 < d) (hd4 : d < 4) :
    Tendsto (fun p : ℝ =>
        (LaplaceTransform.realLaplaceTransform (auxF d) p - momentF d 0) / p ^ (d / 2 - 1))
      (𝓝[>] 0) (𝓝 ((8 * Real.pi) ^ (-d / 2) * Real.Gamma (1 - d / 2))) := by
  rw [← algebraicAmpF_def]; exact tendsto_laplace_auxF_sub_momentF_mid hd2 hd4

private lemma gamma_three_fourths_lt_gamma_one_fourth :
    Real.Gamma (3 / 4 : ℝ) < Real.Gamma (1 / 4 : ℝ) := by
  have h74_le : Real.Gamma (7 / 4 : ℝ) ≤ 1 := by
    rw [Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 7 / 4)]
    have h1 := (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1)).const_mul (1 / 4 : ℝ)
    have h2 := (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 2)).const_mul (3 / 4 : ℝ)
    refine (setIntegral_mono_on (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 7 / 4))
      (h1.add h2) measurableSet_Ioi fun t (ht : 0 < t) => ?_).trans_eq ?_
    · have hpoly : 256 * t ^ 3 ≤ (1 + 3 * t) ^ 4 := by
        have hid : (1 + 3 * t) ^ 4 - 256 * t ^ 3 = (t - 1) ^ 2 * (81 * t ^ 2 + 14 * t + 1) := by
          ring
        nlinarith [mul_nonneg (sq_nonneg (t - 1)) (by positivity : 0 ≤ 81 * t ^ 2 + 14 * t + 1)]
      have hrpow : t ^ ((7 / 4 : ℝ) - 1) ≤ (1 + 3 * t) / 4 := by
        rw [show (7 / 4 : ℝ) - 1 = 3 / 4 by norm_num, ← pow_le_pow_iff_left₀
          (Real.rpow_nonneg ht.le _) (by positivity) (by norm_num : 4 ≠ 0),
          ← Real.rpow_natCast (t ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul ht.le,
          show (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        linarith
      refine (mul_le_mul_of_nonneg_left hrpow (Real.exp_pos _).le).trans_eq ?_
      dsimp only [Pi.add_apply]; rw [show (1 : ℝ) - 1 = 0 by norm_num,
        show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_zero, Real.rpow_one, mul_one]; ring
    · dsimp only [Pi.add_apply]
      rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
        ← Real.Gamma_eq_integral (by norm_num), ← Real.Gamma_eq_integral (by norm_num),
        Real.Gamma_one, Real.Gamma_two]; norm_num
  have h34_le : Real.Gamma (3 / 4 : ℝ) ≤ 4 / 3 := by
    have hrec := Real.Gamma_add_one (by norm_num : (3 / 4 : ℝ) ≠ 0)
    rw [show (3 / 4 : ℝ) + 1 = 7 / 4 by norm_num] at hrec; linarith
  have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 4 : ℝ)
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring,
    Real.sin_pi_div_four, div_div_eq_mul_div,
    show Real.pi * 2 / Real.sqrt 2 = Real.pi * Real.sqrt 2 by
      have hs : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [hs]; rw [Real.sq_sqrt (by norm_num)]] at hrefl
  have h34_pos : 0 < Real.Gamma (3 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hpi_lt : (2 : ℝ) < Real.pi * Real.sqrt 2 := by
    have h1 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have h2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    nlinarith
  nlinarith [sq_nonneg (Real.Gamma (3 / 4 : ℝ) - 4 / 3)]

private lemma neg_div_mul_gamma_ne {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    -a / (b * Real.Gamma (3 / 4 : ℝ)) ≠ -a / (b * Real.Gamma (1 / 4 : ℝ)) := by
  intro h
  rw [div_eq_div_iff (mul_ne_zero hb (Real.Gamma_pos_of_pos (by norm_num)).ne')
    (mul_ne_zero hb (Real.Gamma_pos_of_pos (by norm_num)).ne')] at h
  exact gamma_three_fourths_lt_gamma_one_fourth.ne
    (mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr ha) hb) (by linear_combination -h))

/-- Erratum 8 counterexample (low dim, `eq. (A.12)`, L1198): at `\alpha = -1/2` for
`2 < d < 2 - \alpha`, `\Gamma(1 + \alpha/2) = \Gamma(3/4) \ne \Gamma(1/4) = \Gamma(-\alpha/2)`. -/
theorem erratum8_eqA12_low_gamma_counterexample {d : ℝ} (hd2 : 2 < d)
    (hd_hi : d < 2 - (-1 / 2 : ℝ)) :
    -algebraicAmpA d (-1 / 2) /
        (2 * criticalTemp d * algebraicAmpF d * Real.Gamma (1 + (-1 / 2 : ℝ) / 2)) ≠
      -algebraicAmpA d (-1 / 2) /
        (2 * criticalTemp d * algebraicAmpF d * Real.Gamma (-(-1 / 2 : ℝ) / 2)) := by
  have hA_pos : 0 < algebraicAmpA d (-1 / 2) := by
    rw [algebraicAmpA_def]
    exact mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_pos_of_pos Real.pi_pos _)) (Real.Gamma_pos_of_pos (by norm_num)))
      (Real.Gamma_pos_of_pos (by linarith))
  have hf_ne := algebraicAmpF_ne_zero (ne_neg_nat_of_Ioo (1 - d / 2) (by linarith) (by linarith))
  rw [show (1 + (-1 / 2 : ℝ) / 2 : ℝ) = 3 / 4 by norm_num,
    show (-(-1 / 2 : ℝ) / 2 : ℝ) = 1 / 4 by norm_num]
  exact neg_div_mul_gamma_ne hA_pos.ne'
    (mul_ne_zero (mul_ne_zero two_ne_zero (criticalTemp_pos hd2).ne') hf_ne)

/-- Erratum 8 counterexample (mid dim, `eq. (A.12)`, L1199): at `d = 5/2` for `2 - \alpha < d`
with `\alpha < 0`, `\Gamma(2 - d/2) = \Gamma(3/4) \ne \Gamma(1/4) = \Gamma(d/2 - 1)`. -/
theorem erratum8_eqA12_mid_gamma_counterexample {α : ℝ} (hα_lo : 2 - α < (5 / 2 : ℝ))
    (hα0 : α < 0) :
    -momentA (5 / 2) α 0 /
        (2 * criticalTemp (5 / 2) * algebraicAmpF (5 / 2) * Real.Gamma (2 - (5 / 2 : ℝ) / 2)) ≠
      -momentA (5 / 2) α 0 /
        (2 * criticalTemp (5 / 2) * algebraicAmpF (5 / 2) * Real.Gamma ((5 / 2 : ℝ) / 2 - 1)) := by
  have hm_pos := momentA_pos (d := 5 / 2) (i := 0) (by linarith) hα0 (by norm_num; linarith)
  have hf_ne := algebraicAmpF_ne_zero
    (ne_neg_nat_of_Ioo (1 - (5 / 2 : ℝ) / 2) (by norm_num) (by norm_num))
  rw [show (2 - (5 / 2 : ℝ) / 2 : ℝ) = 3 / 4 by norm_num,
    show ((5 / 2 : ℝ) / 2 - 1 : ℝ) = 1 / 4 by norm_num]
  exact neg_div_mul_gamma_ne hm_pos.ne' (mul_ne_zero (mul_ne_zero two_ne_zero
    (criticalTemp_pos (by norm_num : (2 : ℝ) < 5 / 2)).ne') hf_ne)

/-- Erratum 8 Laplace-inversion consistency (low dim):
`\mathcal{L}\{t^{-1 - \alpha/2} / \Gamma(-\alpha/2)\}(p) = p^{\alpha/2}`. -/
theorem erratum8_eqA12_low_laplace_repair {α p : ℝ} (hα0 : α < 0) (hp : 0 < p) :
    LaplaceTransform.realLaplaceTransform (fun t : ℝ => t ^ (-1 - α / 2) / Real.Gamma (-α / 2)) p =
      p ^ (α / 2) := by
  have hG : Real.Gamma (-α * 2⁻¹) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by rw [← div_eq_mul_inv]; linarith)).ne'
  simp_rw [div_eq_mul_inv _ (Real.Gamma (-α / 2)), mul_comm _ (Real.Gamma (-α / 2))⁻¹]
  rw [LaplaceTransform.realLaplaceTransform_const_mul,
    LaplaceTransform.realLaplaceTransform_rpow (by linarith : -1 < -1 - α / 2) hp,
    show (-1 - α / 2) + 1 = -α * 2⁻¹ by ring]
  field_simp [hG]; rw [div_self (Real.Gamma_pos_of_pos (by linarith)).ne', ← Real.rpow_add hp,
    neg_add_cancel, Real.rpow_zero]

/-- Erratum 8 Laplace-inversion consistency (mid dim):
`\mathcal{L}\{t^{d/2 - 2} / \Gamma(d/2 - 1)\}(p) = p^{1 - d/2}`. -/
theorem erratum8_eqA12_mid_laplace_repair {d p : ℝ} (hd : 2 < d) (hp : 0 < p) :
    LaplaceTransform.realLaplaceTransform
        (fun t : ℝ => t ^ (d / 2 - 2) / Real.Gamma (d / 2 - 1)) p = p ^ (1 - d / 2) := by
  have hG : Real.Gamma (d * 2⁻¹ - 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by rw [← div_eq_mul_inv]; linarith)).ne'
  simp_rw [div_eq_mul_inv _ (Real.Gamma (d / 2 - 1)), mul_comm _ (Real.Gamma (d / 2 - 1))⁻¹]
  rw [LaplaceTransform.realLaplaceTransform_const_mul,
    LaplaceTransform.realLaplaceTransform_rpow (by linarith : -1 < d / 2 - 2) hp,
    show (d / 2 - 2) + 1 = d * 2⁻¹ - 1 by ring]
  field_simp [hG]; rw [← Real.rpow_add hp, show (d - 2) / 2 + (2 - d) / 2 = 0 by ring,
    Real.rpow_zero]

/-- Erratum 9 counterexample (`eq. (A.14)`, L1217): at `d = 3, \alpha = -1/2, T = 0`, printed
`\Gamma(1 + (d+\alpha)/2)` gives a negative amplitude whereas the true subcritical limit of
`t^{(d+\alpha)/2} g(t)` is strictly positive. -/
theorem erratum9_eqA14_gamma_counterexample :
    Real.Gamma (1 - (3 + (-1 / 2 : ℝ)) / 2) < 0 ∧
    0 < Real.Gamma (1 + (3 + (-1 / 2 : ℝ)) / 2) ∧
    algebraicAmpA 3 (-1 / 2) /
        (magnetisationSq 3 0 * Real.Gamma (1 + (3 + (-1 / 2 : ℝ)) / 2)) < 0 ∧
    0 < ((8 * Real.pi) ^ (-(3 + (-1 / 2 : ℝ)) / 2) * Real.pi ^ ((-1 / 2 : ℝ) / 2) *
        Real.Gamma ((2 + (-1 / 2 : ℝ)) / 2)) / magnetisationSq 3 0 ∧
    ∀ g : ℝ → ℝ, IsVolterraSol 3 (-1 / 2) 0 g →
      Tendsto (fun t : ℝ => t ^ ((3 + (-1 / 2 : ℝ)) / 2) * g t) atTop
        (𝓝 (((8 * Real.pi) ^ (-(3 + (-1 / 2 : ℝ)) / 2) * Real.pi ^ ((-1 / 2 : ℝ) / 2) *
          Real.Gamma ((2 + (-1 / 2 : ℝ)) / 2)) / magnetisationSq 3 0)) := by
  have hgam_neg : Real.Gamma (1 - (3 + (-1 / 2 : ℝ)) / 2) < 0 := by
    have hrec := Real.Gamma_add_one (by norm_num : (-1 / 4 : ℝ) ≠ 0)
    have hpos : 0 < Real.Gamma (3 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
    rw [show (1 - (3 + (-1 / 2 : ℝ)) / 2 : ℝ) = -1 / 4 by norm_num]
    rw [show (-1 / 4 : ℝ) + 1 = 3 / 4 by norm_num] at hrec; linarith
  have hgam_pos : 0 < Real.Gamma (1 + (3 + (-1 / 2 : ℝ)) / 2) :=
    Real.Gamma_pos_of_pos (by norm_num)
  have hM : magnetisationSq 3 0 = 1 := by rw [magnetisationSq_def, zero_div, sub_zero]
  have hpos3 : 0 < (8 * Real.pi) ^ (-(3 + (-1 / 2 : ℝ)) / 2) * Real.pi ^ ((-1 / 2 : ℝ) / 2) *
      Real.Gamma ((2 + (-1 / 2 : ℝ)) / 2) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_pos_of_pos Real.pi_pos _)) (Real.Gamma_pos_of_pos (by norm_num))
  exact ⟨hgam_neg, hgam_pos,
    div_neg_of_neg_of_pos (by rw [algebraicAmpA_def]; exact mul_neg_of_pos_of_neg hpos3 hgam_neg)
      (mul_pos (by rw [hM]; exact one_pos) hgam_pos),
    by rw [hM, div_one]; exact hpos3,
    fun g hg => tendsto_volterra_below_tc (by norm_num) (by norm_num) (by norm_num) le_rfl
      (criticalTemp_pos (by norm_num)) hg⟩

/-- Erratum 9 sharp repair (`eq. (A.14)`, L1217): `\Gamma(1 - (d+\alpha)/2)` gives the exact
subcritical amplitude `a_\alpha / (M^2 \Gamma(1 - (d+\alpha)/2))`. -/
theorem erratum9_eqA14_gamma_repair {d α T : ℝ}
    (hgam : ∀ m : ℕ, 1 - (d + α) / 2 ≠ -(m : ℝ)) :
    ((8 * Real.pi) ^ (-(d + α) / 2) * Real.pi ^ (α / 2) * Real.Gamma ((2 + α) / 2)) /
        magnetisationSq d T =
      algebraicAmpA d α / (magnetisationSq d T * Real.Gamma (1 - (d + α) / 2)) :=
  subcriticalAmp_eq_algebraicAmpA_div_gamma hgam

private lemma existsUnique_volterraSol_pos {d α T : ℝ} (hd : 1 ≤ d) (hα1 : -1 < α)
    (hα0 : α < 0) (hT : 0 ≤ T) :
    ∃! g : ℝ → ℝ, (∀ t : ℝ, t < 0 → g t = 0) ∧
      IsVolterraSol d α T g ∧ ∀ t : ℝ, 0 ≤ t → 0 < g t := by
  obtain ⟨g, ⟨hg0, hgVol⟩, hgUniq⟩ := existsUnique_volterraSol hd hα1 hα0 hT
  exact ⟨g, ⟨hg0, hgVol, fun t ht => lt_of_lt_of_le (auxA_pos d hα1 hα0 t)
    (volterraSol_bounds hd hα1 hα0 hT hgVol ht).1⟩, fun g' ⟨h0, hV, _⟩ => hgUniq g' ⟨h0, hV⟩⟩

/-- Unconditional joint-hypothesis witness in the critical `d = 3` regime at interior point
`(d, \alpha) = (3, -3/4)` of `fig2ShadedRegion`. -/
theorem nonvacuity_volterra_critical_3d :
    0 < criticalTemp 3 ∧ ((-3 / 4 : ℝ), (3 : ℝ)) ∈ fig2ShadedRegion ∧
    isInitialNoiseRelevant (-3 / 4) (digammaExp 3 (-3 / 4) (criticalTemp 3)) ∧
    ∃! g : ℝ → ℝ, (∀ t : ℝ, t < 0 → g t = 0) ∧
      IsVolterraSol 3 (-3 / 4) (criticalTemp 3) g ∧ ∀ t : ℝ, 0 ≤ t → 0 < g t :=
  have hTc := criticalTemp_pos (by norm_num : (2 : ℝ) < 3)
  have hfig : ((-3 / 4 : ℝ), (3 : ℝ)) ∈ fig2ShadedRegion := by
    rw [mem_fig2ShadedRegion_iff]; norm_num
  ⟨hTc, hfig, ((mem_fig2ShadedRegion_iff_relevant (-3 / 4, 3)).mp hfig).2.2.2.2,
    existsUnique_volterraSol_pos (by norm_num) (by norm_num) (by norm_num) hTc.le⟩

/-- Unconditional joint-hypothesis witness in the subcritical `d = 3` regime
(`d = 3, \alpha = -1/2, T = T_c(3)/2`). -/
theorem nonvacuity_volterra_subcritical_3d :
    let T : ℝ := criticalTemp 3 / 2
    0 < T ∧ T < criticalTemp 3 ∧ 0 < magnetisationSq 3 T ∧
    ∃! g : ℝ → ℝ, (∀ t : ℝ, t < 0 → g t = 0) ∧
      IsVolterraSol 3 (-1 / 2) T g ∧ ∀ t : ℝ, 0 ≤ t → 0 < g t :=
  have hTc := criticalTemp_pos (by norm_num : (2 : ℝ) < 3)
  have hTLt : criticalTemp 3 / 2 < criticalTemp 3 := half_lt_self hTc
  ⟨half_pos hTc, hTLt, magnetisationSq_pos (by norm_num) hTLt,
    existsUnique_volterraSol_pos (by norm_num) (by norm_num) (by norm_num) (half_pos hTc).le⟩

/-- Unconditional joint-hypothesis witness in the supercritical `d = 3` regime
(`d = 3, \alpha = -1/2, T = 2 T_c(3)`). -/
theorem nonvacuity_volterra_supercritical_3d :
    let T : ℝ := 2 * criticalTemp 3
    (∃! p₀ : ℝ, 0 < p₀ ∧ 1 - 2 * T * LaplaceTransform.realLaplaceTransform (auxF 3) p₀ = 0) ∧
    ∃! g : ℝ → ℝ, (∀ t : ℝ, t < 0 → g t = 0) ∧
      IsVolterraSol 3 (-1 / 2) T g ∧ ∀ t : ℝ, 0 ≤ t → 0 < g t :=
  have hTc := criticalTemp_pos (by norm_num : (2 : ℝ) < 3)
  have hTGt : criticalTemp 3 < 2 * criticalTemp 3 := lt_two_mul_self hTc
  ⟨existsUnique_supercritical_pole (by norm_num) hTGt,
    existsUnique_volterraSol_pos (by norm_num) (by norm_num) (by norm_num) (hTc.trans hTGt).le⟩

end Papers.arxiv_2305_18155

end
