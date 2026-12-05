module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Katrin Leschke, Yuta Ogata,
   "Periodic discrete Darboux transforms", arXiv:2307.02649 (arXiv:2307.02649v1),
   https://arxiv.org/abs/2307.02649v1, DOI: https://doi.org/10.1016/j.difgeo.2023.102065.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2307_02649.DiscreteMonodromy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Closed-Form Darboux Transforms and Resonances of the Discrete Polarised Circle

Closed-form spatial and planar Darboux transforms, conformal sphere containment criteria,
trigonometric polarisation weights, polar mode factorization, and bidirectional resonance
periodicity characterizations for the discrete polarised circle under standard Lean axioms,
formalizing the second half of §3.3 of Cho, Leschke, and Ogata,
*Periodic discrete Darboux transforms* (`arXiv:2307.02649v1`, lines 1185–1254).

## Main declarations

- `periodic_curveGauge_iff_periodic_a`, `discJkCircle_planar_darboux_eq`,
  `discJkCircle_darboux_mem_pureQuat_iff`, `discJkCircle_darboux_mem_jkPlane_iff`.
- `discCircleWeight_eq_inv_four_sin_sq`, `discCircleBase1_ratio_eq_exp`,
  `discCircleA1_period_eq_iff`, `discCircle_resonance_iff`, `discCircle_resonance_proj_periodic`,
  `discCircle_resonance_periodic`, `exists_discCircle_resonance_regular`,
  `exists_conformalTwoSphere_discJkCircle_darboux`.

## Source correspondence

Corresponds to `discreteDarboux.tex` (`arXiv:2307.02649v1`), §3.3:
`\label{subsect:discMon}` and `\label{exam:disc}` (lines 1185–1254).

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2307_02649
open Complex MulOpposite Set
open Quaternion (quatJ)
open SimpleGraph (intLineGraph)
open scoped LinearAlgebra.Projectivization Quaternion Real RightActions

/-- Closed-form planar discrete Darboux transform (`c₀⁻ = c₀⁺ = 0`) of `discJkCircle M`. -/
theorem discJkCircle_planar_darboux_eq (M : ℕ) (s c₁m c₁p : ℂ) (n : ℤ)
    (hb : c₁m * (1 - s) * discCircleA1 M (-s) n + c₁p * (1 + s) * discCircleA1 M s n ≠ 0) :
    discJkCircle M n + discCircleA M s 0 0 c₁m c₁p n * (discCircleB M s 0 0 c₁m c₁p n)⁻¹ =
      quatJ * complexToQuat
        (-(discCircleRoot M ^ n *
          (c₁p * (1 - s) * discCircleA1 M s n + c₁m * (1 + s) * discCircleA1 M (-s) n)) /
          (c₁p * (1 + s) * discCircleA1 M s n + c₁m * (1 - s) * discCircleA1 M (-s) n)) := by
  set ω := discCircleRoot M
  set P := c₁m * (1 - s) * discCircleA1 M (-s) n + c₁p * (1 + s) * discCircleA1 M s n
  set A₁ := c₁m * discCircleA1 M (-s) n + c₁p * discCircleA1 M s n
  have hωn : ω ^ n ≠ 0 := zpow_ne_zero n (discCircleRoot_ne_zero M)
  have hneg_den : -(2⁻¹ * (ω ^ n)⁻¹ * P) ≠ 0 :=
    neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (inv_ne_zero two_ne_zero) (inv_ne_zero hωn)) hb)
  have ha_eq : discCircleA M s 0 0 c₁m c₁p n = quatOfComplexPair 0 A₁ := by
    simp [discCircleA_def, A₁]
  have hb_eq : discCircleB M s 0 0 c₁m c₁p n = quatOfComplexPair (-(2⁻¹ * (ω ^ n)⁻¹ * P)) 0 := by
    simp [discCircleB_def, ω, P, zpow_neg]
  have hinv_pair : (quatOfComplexPair (-(2⁻¹ * (ω ^ n)⁻¹ * P)) 0)⁻¹ =
      quatOfComplexPair ((-(2⁻¹ * (ω ^ n)⁻¹ * P))⁻¹) 0 := by
    rw [quatOfComplexPair_zero_right, ← complexToQuat_inv, quatOfComplexPair_zero_right]
  rw [ha_eq, hb_eq, hinv_pair, quatOfComplexPair_mul, discJkCircle_def,
    ← quatOfComplexPair_zero_left, ← quatOfComplexPair_zero_left, quatOfComplexPair_add,
    quatOfComplexPair_inj, add_comm (c₁p * (1 + s) * discCircleA1 M s n)]
  refine ⟨by simp, ?_⟩
  change ω ^ n + (A₁ * (-(2⁻¹ * (ω ^ n)⁻¹ * P))⁻¹ + star 0 * 0) =
    -(ω ^ n * (c₁p * (1 - s) * discCircleA1 M s n + c₁m * (1 + s) * discCircleA1 M (-s) n)) / P
  rw [mul_zero, add_zero]; field_simp [hb, hneg_den, hωn]; dsimp only [P, A₁]; ring

private lemma discJkCircle_init_pairing_eq {M : ℕ} {sr : ℝ} (c₀m c₀p c₁m c₁p : ℂ)
    {b0 : ℍ[ℝ]} (ha0 : discCircleA M (sr : ℂ) c₀m c₀p c₁m c₁p 0 =
      quatOfComplexPair (c₀m + c₀p) (c₁m + c₁p))
    (hb0 : b0 = quatOfComplexPair (-(2⁻¹ * (c₁m * (1 - (sr : ℂ)) + c₁p * (1 + (sr : ℂ)))))
      (2⁻¹ * (c₀m * (1 + (sr : ℂ)) + c₀p * (1 - (sr : ℂ))))) :
    discCircleA M (sr : ℂ) c₀m c₀p c₁m c₁p 0 * b0⁻¹ =
      quatOfComplexPair
        ((‖b0‖ ^ 2)⁻¹ • ((sr : ℂ) * (c₀m * star c₁m - c₀p * star c₁p)))
        ((‖b0‖ ^ 2)⁻¹ • ((c₁m + c₁p) *
          star (-(2⁻¹ * (c₁m * (1 - (sr : ℂ)) + c₁p * (1 + (sr : ℂ))))) -
          star (c₀m + c₀p) * (2⁻¹ * (c₀m * (1 + (sr : ℂ)) + c₀p * (1 - (sr : ℂ)))))) := by
  have hsr : star (sr : ℂ) = (sr : ℂ) := Complex.conj_ofReal sr
  have h2 : star (2⁻¹ : ℂ) = 2⁻¹ := by simp
  rw [ha0, hb0, quatOfComplexPair_mul_inv, ← hb0, smul_quatOfComplexPair, quatOfComplexPair_inj]
  refine ⟨congrArg _ ?_, rfl⟩
  simp only [star_neg, star_mul, star_add, star_sub, star_one, hsr, h2]; ring

private lemma discJkCircle_init_darboux_pair {M : ℕ} (hM : 2 ≤ M) {μ : ℝ} (hμ_lt : μ < 1 / 4)
    (hnondeg : μ ≠ discCircleWeight M) (c₀m c₀p c₁m c₁p : ℂ)
    (ha_ne : ∀ n, discCircleA M (Real.sqrt (1 - 4 * μ) : ℂ) c₀m c₀p c₁m c₁p n ≠ 0)
    (hb_ne : ∀ n, discCircleB M (Real.sqrt (1 - 4 * μ) : ℂ) c₀m c₀p c₁m c₁p n ≠ 0) :
    IsDiscreteDarbouxPair intLineGraph (fun _ _ ↦ discCircleWeight M) μ (discJkCircle M)
      (fun n ↦ discJkCircle M n +
        discCircleA M (Real.sqrt (1 - 4 * μ) : ℂ) c₀m c₀p c₁m c₁p n *
          (discCircleB M (Real.sqrt (1 - 4 * μ) : ℂ) c₀m c₀p c₁m c₁p n)⁻¹) := by
  have hs : (Real.sqrt (1 - 4 * μ) : ℂ) ^ 2 = 1 - 4 * (μ : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 - 4 * μ)]; push_cast; ring
  exact (isDiscreteDarbouxPair_intLine_iff_exists_discCalDParallel
    (isDiscretePolarisedCurve_discJkCircle hM) (fun _ _ _ ↦ hnondeg)).2
    ⟨_, _, ha_ne, hb_ne, isDiscCalDParallelInt_discCircleA_discCircleB hM hs hnondeg
      c₀m c₀p c₁m c₁p, fun _ ↦ rfl⟩

/-- Spatial ($\mathrm{Im}\,\mathbb{H}$) containment criterion: for $\mu < 1/4$ with real
$s = \sqrt{1 - 4\mu}$, a non-degenerate Darboux transform $\hat{x}_n = x_n + a_n b_n^{-1}$ of
`discJkCircle M` takes values in `pureQuat` everywhere iff
$\mathrm{Re}(c_0^- \overline{c_1^-} - c_0^+ \overline{c_1^+}) = 0$. -/
theorem discJkCircle_darboux_mem_pureQuat_iff {M : ℕ} (hM : 2 ≤ M) {μ : ℝ} (hμ_lt : μ < 1 / 4)
    (hnondeg : μ ≠ discCircleWeight M) (c₀m c₀p c₁m c₁p : ℂ)
    (ha_ne : ∀ n, discCircleA M (Real.sqrt (1 - 4 * μ) : ℂ) c₀m c₀p c₁m c₁p n ≠ 0)
    (hb_ne : ∀ n, discCircleB M (Real.sqrt (1 - 4 * μ) : ℂ) c₀m c₀p c₁m c₁p n ≠ 0) :
    (∀ n : ℤ, discJkCircle M n +
        discCircleA M (Real.sqrt (1 - 4 * μ) : ℂ) c₀m c₀p c₁m c₁p n *
          (discCircleB M (Real.sqrt (1 - 4 * μ) : ℂ) c₀m c₀p c₁m c₁p n)⁻¹ ∈ pureQuat) ↔
      (c₀m * star c₁m - c₀p * star c₁p).re = 0 := by
  set sr : ℝ := Real.sqrt (1 - 4 * μ); set b := discCircleB M (sr : ℂ) c₀m c₀p c₁m c₁p
  have hpair := discJkCircle_init_darboux_pair hM hμ_lt hnondeg c₀m c₀p c₁m c₁p ha_ne hb_ne
  have h3 := discrete_darboux_mem_conformalThreeSphere_iff intLineGraph_connected
    isConformalThreeSphere_stdThreeSphere (isDiscretePolarisedCurve_discJkCircle hM)
    (fun n ↦ (affineChartPt_mem_stdThreeSphere_iff _).2
      (jkPlane_le_pureQuat (discJkCircle_mem_jkPlane_and_norm M n).1))
    (fun _ _ _ ↦ hnondeg) hpair.isDiscFlatConnParallel
  simp only [affineChartPt_mem_stdThreeSphere_iff] at h3
  have h0_pure := jkPlane_le_pureQuat (discJkCircle_mem_jkPlane_and_norm M 0).1
  have hinit : (∀ n, discJkCircle M n +
      discCircleA M (sr : ℂ) c₀m c₀p c₁m c₁p n * (b n)⁻¹ ∈ pureQuat) ↔
      discCircleA M (sr : ℂ) c₀m c₀p c₁m c₁p 0 * (b 0)⁻¹ ∈ pureQuat :=
    ⟨fun h ↦ by simpa using Submodule.sub_mem pureQuat (h 0) h0_pure,
      fun h0 ↦ h3.2 ⟨0, Submodule.add_mem pureQuat h0_pure h0⟩⟩
  have hc_pos : 0 < (‖b 0‖ ^ 2)⁻¹ * sr := mul_pos
    (inv_pos.2 (sq_pos_of_pos (norm_pos_iff.2 (hb_ne 0)))) (Real.sqrt_pos_of_pos (by linarith))
  rw [hinit, discJkCircle_init_pairing_eq c₀m c₀p c₁m c₁p
    (by simp [discCircleA_def, discCircleA0_def, discCircleA1_def])
    (by simp [b, discCircleB_def, discCircleA0_def, discCircleA1_def]),
    mem_pureQuat_iff, re_quatOfComplexPair, ← Complex.real_smul, smul_smul, Complex.smul_re,
    smul_eq_mul, mul_eq_zero]
  simp [hc_pos.ne']

/-- Planar (`jkPlane`) containment criterion: for $\mu < 1/4$ with real $s = \sqrt{1 - 4\mu}$, a
non-degenerate Darboux transform $\hat{x}_n = x_n + a_n b_n^{-1}$ of `discJkCircle M` takes values
in `jkPlane` everywhere iff $c_0^- \overline{c_1^-} - c_0^+ \overline{c_1^+} = 0$. -/
theorem discJkCircle_darboux_mem_jkPlane_iff {M : ℕ} (hM : 2 ≤ M) {μ : ℝ} (hμ_lt : μ < 1 / 4)
    (hnondeg : μ ≠ discCircleWeight M) (c₀m c₀p c₁m c₁p : ℂ)
    (ha_ne : ∀ n, discCircleA M (Real.sqrt (1 - 4 * μ) : ℂ) c₀m c₀p c₁m c₁p n ≠ 0)
    (hb_ne : ∀ n, discCircleB M (Real.sqrt (1 - 4 * μ) : ℂ) c₀m c₀p c₁m c₁p n ≠ 0) :
    (∀ n : ℤ, discJkCircle M n +
        discCircleA M (Real.sqrt (1 - 4 * μ) : ℂ) c₀m c₀p c₁m c₁p n *
          (discCircleB M (Real.sqrt (1 - 4 * μ) : ℂ) c₀m c₀p c₁m c₁p n)⁻¹ ∈ jkPlane) ↔
      c₀m * star c₁m - c₀p * star c₁p = 0 := by
  set sr : ℝ := Real.sqrt (1 - 4 * μ); set b := discCircleB M (sr : ℂ) c₀m c₀p c₁m c₁p
  have hpair := discJkCircle_init_darboux_pair hM hμ_lt hnondeg c₀m c₀p c₁m c₁p ha_ne hb_ne
  have h2 := discrete_darboux_mem_conformalTwoSphere_iff intLineGraph_connected
    isConformalTwoSphere_stdTwoSphere (isDiscretePolarisedCurve_discJkCircle hM)
    (fun n ↦ (affineChartPt_mem_stdTwoSphere_iff _).2 (discJkCircle_mem_jkPlane_and_norm M n).1)
    (fun _ _ _ ↦ hnondeg) hpair.isDiscFlatConnParallel
  simp only [affineChartPt_mem_stdTwoSphere_iff] at h2
  have h0_jk := (discJkCircle_mem_jkPlane_and_norm M 0).1
  have hinit : (∀ n, discJkCircle M n +
      discCircleA M (sr : ℂ) c₀m c₀p c₁m c₁p n * (b n)⁻¹ ∈ jkPlane) ↔
      discCircleA M (sr : ℂ) c₀m c₀p c₁m c₁p 0 * (b 0)⁻¹ ∈ jkPlane :=
    ⟨fun h ↦ by simpa using Submodule.sub_mem jkPlane (h 0) h0_jk,
      fun h0 ↦ h2.2 ⟨0, Submodule.add_mem jkPlane h0_jk h0⟩⟩
  have hbnorm_ne : (‖b 0‖ ^ 2)⁻¹ ≠ 0 := inv_ne_zero (sq_pos_of_pos (norm_pos_iff.2 (hb_ne 0))).ne'
  have hsr_ne : sr ≠ 0 := (Real.sqrt_pos_of_pos (by linarith)).ne'
  rw [hinit, discJkCircle_init_pairing_eq c₀m c₀p c₁m c₁p
    (by simp [discCircleA_def, discCircleA0_def, discCircleA1_def])
    (by simp [b, discCircleB_def, discCircleA0_def, discCircleA1_def]),
    mem_jkPlane_iff, re_quatOfComplexPair, imI_quatOfComplexPair,
    Complex.smul_re, Complex.smul_im, ← Complex.real_smul, Complex.smul_re, Complex.smul_im,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  simp [hbnorm_ne, hsr_ne, Complex.ext_iff]

private lemma exp_neg_ofReal_mul_I (α : ℝ) :
    Complex.exp (-((α : ℂ) * Complex.I)) = (Real.cos α : ℂ) - (Real.sin α : ℂ) * Complex.I := by
  rw [show -((α : ℂ) * Complex.I) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma discCircleBase1_eq_exp_mul (M : ℕ) (σ : ℂ) :
    discCircleBase1 M σ = Complex.exp (((Real.pi / M : ℝ) : ℂ) * Complex.I) *
      ((Real.cos (Real.pi / M) : ℂ) + Complex.I * σ * (Real.sin (Real.pi / M) : ℂ)) := by
  set α : ℝ := Real.pi / M
  have he1 : Complex.exp ((α : ℂ) * Complex.I) =
      (Real.cos α : ℂ) + (Real.sin α : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have he2 := exp_neg_ofReal_mul_I α
  have h1 : Complex.exp ((α : ℂ) * Complex.I) * Complex.exp (-((α : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [discCircleBase1_def, discCircleRoot_def, show 2 * (Real.pi : ℂ) * Complex.I / M =
    (α : ℂ) * Complex.I + (α : ℂ) * Complex.I by dsimp [α]; push_cast; ring, Complex.exp_add]
  calc 2⁻¹ * (Complex.exp ((α : ℂ) * Complex.I) *
          Complex.exp ((α : ℂ) * Complex.I) * (1 + σ) + (1 - σ))
      = 2⁻¹ * (Complex.exp ((α : ℂ) * Complex.I) *
          (Complex.exp ((α : ℂ) * Complex.I) * (1 + σ) +
            Complex.exp (-((α : ℂ) * Complex.I)) * (1 - σ))) := by
        linear_combination -(2⁻¹ * (1 - σ)) * h1
    _ = _ := by
        conv_lhs => enter [2, 2]; rw [he1, he2]
        ring

/-- Trigonometric identity $m_M = (4\sin^2(\pi/M))^{-1}$ and strict lower bound $\frac{1}{4} < m_M$
for $M \ge 3$. -/
theorem discCircleWeight_eq_inv_four_sin_sq {M : ℕ} (hM : 3 ≤ M) :
    discCircleWeight M = (4 * Real.sin (Real.pi / M) ^ 2)⁻¹ ∧ 1 / 4 < discCircleWeight M := by
  set α : ℝ := Real.pi / M
  have hα_pos : 0 < α := div_pos Real.pi_pos (by positivity)
  have hα_le : α ≤ Real.pi / 3 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast hM)
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])
  have hsin_lt : Real.sin α < 1 :=
    calc Real.sin α ≤ Real.sin (Real.pi / 3) := Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hα_le
      _ = Real.sqrt 3 / 2 := Real.sin_pi_div_three
      _ < 1 := by
        have : Real.sqrt 3 < 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        linarith
  have hdiff_norm : ‖1 - discCircleRoot M‖ ^ 2 = 4 * Real.sin α ^ 2 := by
    have he_pos : Complex.exp ((α : ℂ) * Complex.I) = Real.cos α + Real.sin α * Complex.I := by
      rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have he_neg := exp_neg_ofReal_mul_I α
    have h1 : Complex.exp ((α : ℂ) * Complex.I) * Complex.exp (-((α : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hfac : 1 - discCircleRoot M =
        Complex.exp ((α : ℂ) * Complex.I) * (-2 * Complex.I * (Real.sin α : ℂ)) := by
      rw [discCircleRoot_def, show 2 * (Real.pi : ℂ) * Complex.I / M =
        (α : ℂ) * Complex.I + (α : ℂ) * Complex.I by dsimp [α]; push_cast; ring, Complex.exp_add]
      calc 1 - Complex.exp ((α : ℂ) * Complex.I) * Complex.exp ((α : ℂ) * Complex.I)
          = Complex.exp ((α : ℂ) * Complex.I) *
              (Complex.exp (-((α : ℂ) * Complex.I)) - Complex.exp ((α : ℂ) * Complex.I)) := by
            linear_combination -h1
        _ = _ := by rw [he_pos, he_neg]; ring
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul, norm_neg,
      norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    norm_num
  refine ⟨by rw [discCircleWeight_def, hdiff_norm], ?_⟩
  rw [discCircleWeight_def, hdiff_norm, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
  have hsq : Real.sin α ^ 2 < 1 ^ 2 :=
    sq_lt_sq.2 (by rw [abs_of_pos hsin_pos, abs_one]; exact hsin_lt)
  exact (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 4) (by positivity)).2 (by linarith)

/-- Polar factorization of `discCircleBase1` and quotient formula
$\alpha_1(M, s) / \alpha_1(M, -s) = e^{2 i \beta}$ for $s = \cot(\pi/M)\tan\beta$. -/
theorem discCircleBase1_ratio_eq_exp {M : ℕ} (hM : 3 ≤ M) {β : ℝ} (hcos : Real.cos β ≠ 0) :
    let α := Real.pi / M
    let sr := (Real.tan α)⁻¹ * Real.tan β
    discCircleBase1 M (sr : ℂ) ≠ 0 ∧ discCircleBase1 M (-(sr : ℂ)) ≠ 0 ∧
      discCircleBase1 M (sr : ℂ) / discCircleBase1 M (-(sr : ℂ)) =
        Complex.exp (2 * Complex.I * (β : ℂ)) := by
  intro α sr
  have hα_pos : 0 < α := div_pos Real.pi_pos (by positivity)
  have hα_lt : α < Real.pi / 2 := by
    have : α ≤ Real.pi / 3 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast hM)
    linarith [Real.pi_pos]
  have hsinα_c : (Real.sin α : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith)).ne'
  have hcosα_c : (Real.cos α : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.cos_pos_of_mem_Ioo ⟨by linarith, hα_lt⟩).ne'
  have hcosβ_c : (Real.cos β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hcos
  have hpolar (γ : ℝ) (hcosγ : (Real.cos γ : ℂ) ≠ 0) :
      discCircleBase1 M (((Real.tan α)⁻¹ * Real.tan γ : ℝ) : ℂ) =
        Complex.exp ((α : ℂ) * Complex.I) * (((Real.cos α : ℂ) / (Real.cos γ : ℂ)) *
          Complex.exp (Complex.I * (γ : ℂ))) := by
    set σ : ℝ := (Real.tan α)⁻¹ * Real.tan γ
    have hform : discCircleBase1 M (σ : ℂ) = Complex.exp ((α : ℂ) * Complex.I) *
        ((Real.cos α : ℂ) + Complex.I * (σ : ℂ) * (Real.sin α : ℂ)) :=
      discCircleBase1_eq_exp_mul M (σ : ℂ)
    have hσ_eq : (σ : ℂ) = ((Real.cos α : ℂ) * (Real.sin γ : ℂ)) /
        ((Real.sin α : ℂ) * (Real.cos γ : ℂ)) := by
      dsimp only [σ]; rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, inv_div]
      push_cast; ring
    have heγ : Complex.exp (Complex.I * (γ : ℂ)) =
        (Real.cos γ : ℂ) + (Real.sin γ : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [hform, hσ_eq, heγ]; field_simp [hsinα_c, hcosγ]
  have hp := hpolar β hcosβ_c
  have hm : discCircleBase1 M (-(sr : ℂ)) =
      Complex.exp ((α : ℂ) * Complex.I) * (((Real.cos α : ℂ) / (Real.cos β : ℂ)) *
        Complex.exp (-(Complex.I * (β : ℂ)))) := by
    simpa [sr, Real.tan_neg, Real.cos_neg, mul_neg] using hpolar (-β) (by rwa [Real.cos_neg])
  have hc_ne : Complex.exp ((α : ℂ) * Complex.I) * ((Real.cos α : ℂ) / (Real.cos β : ℂ)) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero hcosα_c hcosβ_c)
  refine ⟨by rw [hp, ← mul_assoc]; exact mul_ne_zero hc_ne (Complex.exp_ne_zero _),
    by rw [hm, ← mul_assoc]; exact mul_ne_zero hc_ne (Complex.exp_ne_zero _), ?_⟩
  rw [hp, hm, ← mul_assoc, ← mul_assoc, mul_div_mul_left _ _ hc_ne, ← Complex.exp_sub]
  congr 1; ring

/-- Along an $M$-periodic discrete polarised curve $x$ on $\mathbb{Z}$, the gauged section
$\varphi_n = \mathcal{G}(x_n)(a_n, b_n)^T$ of a $\mathcal{D}^\mu$-parallel pair $(a, b)$ is
$M$-periodic iff $a$ is $M$-periodic. -/
theorem periodic_curveGauge_iff_periodic_a {M : ℤ} {μ : ℝ} {m : ℤ → ℤ → ℝ} {x a b : ℤ → ℍ[ℝ]}
    (hx_per : Function.Periodic x M) (hx_pol : IsDiscretePolarisedCurve intLineGraph m x)
    (hpar : IsDiscCalDParallelInt m μ x a b) :
    Function.Periodic (fun n ↦ curveGauge (x n) ![a n, b n]) M ↔ Function.Periodic a M := by
  refine ⟨fun hφ_per n ↦ ?_, fun ha_per n ↦ ?_⟩
  · have h0 := congrFun (hφ_per n) 0; have h1 := congrFun (hφ_per n) 1
    simp only [curveGauge_apply_zero, curveGauge_apply_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    rw [h1, hx_per n] at h0; exact add_right_cancel h0
  · have hb := ((discCalDParallelInt_iff_secondOrderRec hx_pol).1 hpar).1
    have hdiff_per {f : ℤ → ℍ[ℝ]} (hf : Function.Periodic f M) :
        discDiff f (n + M) (n + M + 1) = discDiff f n (n + 1) := by
      rw [discDiff_apply, discDiff_apply, show n + M + 1 = (n + 1) + M by ring, hf n, hf (n + 1)]
    have hb_per : b (n + M) = b n := by
      rw [hb (n + M), hb n, hdiff_per hx_per, hdiff_per ha_per]
    exact funext <| Fin.forall_fin_two.2 ⟨by simp [hx_per n, ha_per n, hb_per], by simp [hb_per]⟩

/-- Mode multiplier equality $(a_1^+)_N = (a_1^-)_N$ over $N \ge 1$ steps for $M \ge 3$ and
$s^2 = 1 - 4\mu$ holds iff $\mu = \frac{1}{4}(1 - \cot^2(\pi/M)\tan^2(k\pi/N))$ for some
$k \in \mathbb{Z}$ with $\cos(k\pi/N) \neq 0$. -/
theorem discCircleA1_period_eq_iff {M N : ℕ} (hM : 3 ≤ M) (hN : 1 ≤ N) {μ : ℝ} {s : ℂ}
    (hs : s ^ 2 = 1 - 4 * (μ : ℂ)) :
    discCircleA1 M s (N : ℤ) = discCircleA1 M (-s) (N : ℤ) ↔
      ∃ k : ℤ, Real.cos (k * Real.pi / N) ≠ 0 ∧
        μ = (1 / 4 : ℝ) *
          (1 - (Real.tan (Real.pi / M))⁻¹ ^ 2 * Real.tan (k * Real.pi / N) ^ 2) := by
  set α : ℝ := Real.pi / M
  have hα_pos : 0 < α := div_pos Real.pi_pos (by positivity)
  have hα_lt : α < Real.pi / 2 := by
    have : α ≤ Real.pi / 3 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by exact_mod_cast hM)
    linarith [Real.pi_pos]
  have hsinα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])
  have hcosα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα_lt⟩
  have htanα : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα_pos hα_lt
  have hform (σ : ℂ) : discCircleBase1 M σ = Complex.exp ((α : ℂ) * Complex.I) *
      ((Real.cos α : ℂ) + Complex.I * σ * (Real.sin α : ℂ)) :=
    discCircleBase1_eq_exp_mul M σ
  constructor
  · intro ha1
    have hpow : discCircleBase1 M s ^ N = discCircleBase1 M (-s) ^ N := by
      simpa [discCircleA1_def, zpow_natCast] using ha1
    have hsim : s.im = 0 := by
      by_contra hsim_ne
      have him_sq : (s ^ 2).im = 0 := by rw [hs]; simp
      rw [sq, Complex.mul_im] at him_sq
      have h2re : 2 * s.re = 0 :=
        (mul_eq_zero.1 (by linarith [him_sq] : (2 * s.re) * s.im = 0)).resolve_right hsim_ne
      have hsre : s.re = 0 := by linarith
      set r : ℝ := s.im
      have hs_I : s = Complex.I * (r : ℂ) := by apply Complex.ext <;> simp [hsre, r]
      have hb1s : discCircleBase1 M s =
          Complex.exp ((α : ℂ) * Complex.I) * ((Real.cos α - r * Real.sin α : ℝ) : ℂ) := by
        rw [hform, hs_I]
        calc Complex.exp ((α : ℂ) * Complex.I) *
                ((Real.cos α : ℂ) + Complex.I * (Complex.I * (r : ℂ)) * (Real.sin α : ℂ))
            = Complex.exp ((α : ℂ) * Complex.I) *
                ((Real.cos α : ℂ) + Complex.I ^ 2 * (r : ℂ) * (Real.sin α : ℂ)) := by ring
          _ = _ := by rw [Complex.I_sq, Complex.ofReal_sub, Complex.ofReal_mul]; ring
      have hb1ms : discCircleBase1 M (-s) =
          Complex.exp ((α : ℂ) * Complex.I) * ((Real.cos α + r * Real.sin α : ℝ) : ℂ) := by
        rw [hform, hs_I]
        calc Complex.exp ((α : ℂ) * Complex.I) *
                ((Real.cos α : ℂ) + Complex.I * -(Complex.I * (r : ℂ)) * (Real.sin α : ℂ))
            = Complex.exp ((α : ℂ) * Complex.I) *
                ((Real.cos α : ℂ) - Complex.I ^ 2 * (r : ℂ) * (Real.sin α : ℂ)) := by ring
          _ = _ := by rw [Complex.I_sq, Complex.ofReal_add, Complex.ofReal_mul]; ring
      have hn1 : ‖discCircleBase1 M s‖ = |Real.cos α - r * Real.sin α| := by
        rw [hb1s, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs]
      have hn2 : ‖discCircleBase1 M (-s)‖ = |Real.cos α + r * Real.sin α| := by
        rw [hb1ms, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs]
      have hnorm_eq : ‖discCircleBase1 M s‖ = ‖discCircleBase1 M (-s)‖ :=
        (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by omega : N ≠ 0)).1
          (by rw [← norm_pow, ← norm_pow, hpow])
      have hsq_eq : (Real.cos α - r * Real.sin α) ^ 2 = (Real.cos α + r * Real.sin α) ^ 2 := by
        rw [← sq_abs (Real.cos α - r * Real.sin α), ← sq_abs (Real.cos α + r * Real.sin α),
          ← hn1, ← hn2, hnorm_eq]
      have hprod0 : r * (Real.cos α * Real.sin α) = 0 := by linarith [hsq_eq]
      exact hsim_ne ((mul_eq_zero.1 hprod0).resolve_right (mul_pos hcosα hsinα).ne')
    set sr : ℝ := s.re
    have hs_eq : s = (sr : ℂ) := Complex.ext rfl hsim
    have hs_real : sr ^ 2 = 1 - 4 * μ := Complex.ofReal_inj.1 (by push_cast; rw [← hs_eq, hs])
    set β : ℝ := Real.arctan (Real.tan α * sr)
    have hcosβ : Real.cos β ≠ 0 := (Real.cos_arctan_pos _).ne'
    have hsr_eq : (Real.tan α)⁻¹ * Real.tan β = sr := by
      dsimp only [β]; rw [Real.tan_arctan, inv_mul_cancel_left₀ htanα.ne']
    obtain ⟨hb1p, hb1m, hratio⟩ := discCircleBase1_ratio_eq_exp hM hcosβ
    rw [show Real.pi / (M : ℝ) = α from rfl, hsr_eq] at hb1p hb1m hratio
    have hdiv_pow : (discCircleBase1 M (sr : ℂ) / discCircleBase1 M (-(sr : ℂ))) ^ N = 1 := by
      rw [div_pow, ← hs_eq, hpow, div_self (pow_ne_zero N (by rwa [← hs_eq] at hb1m))]
    rw [hratio, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at hdiv_pow
    obtain ⟨k, hk⟩ := hdiv_pow
    have hN_c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hβ_k : β = k * Real.pi / N := Complex.ofReal_inj.1 <|
      mul_left_cancel₀ (mul_ne_zero hN_c (mul_ne_zero two_ne_zero Complex.I_ne_zero)) <| by
        calc (N : ℂ) * (2 * Complex.I) * (β : ℂ)
            = (N : ℂ) * (2 * Complex.I * (β : ℂ)) := by ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = (N : ℂ) * (2 * Complex.I) * ((k * Real.pi / N : ℝ) : ℂ) := by
              push_cast; field_simp [hN_c]
    refine ⟨k, by rwa [← hβ_k], ?_⟩
    rw [hβ_k] at hsr_eq; rw [← hsr_eq] at hs_real
    dsimp only [α] at hs_real ⊢; linear_combination (1 / 4 : ℝ) * hs_real
  · rintro ⟨k, hcos, hμ_eq⟩
    set sr : ℝ := (Real.tan α)⁻¹ * Real.tan (k * Real.pi / N)
    have hsq_eq : s ^ 2 = (sr : ℂ) ^ 2 := by rw [hs, hμ_eq]; dsimp only [sr, α]; push_cast; ring
    obtain ⟨_, hb1m_raw, hratio⟩ := discCircleBase1_ratio_eq_exp hM hcos
    have hb1m : discCircleBase1 M (-(sr : ℂ)) ≠ 0 := hb1m_raw
    have hpow1 : (discCircleBase1 M (sr : ℂ) / discCircleBase1 M (-(sr : ℂ))) ^ N = 1 := by
      rw [hratio, ← Complex.exp_nat_mul,
        show (N : ℂ) * (2 * Complex.I * ((k * Real.pi / N : ℝ) : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) by
          have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
          push_cast; field_simp [hN0],
        Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    have ha1_sr : discCircleA1 M (sr : ℂ) (N : ℤ) = discCircleA1 M (-(sr : ℂ)) (N : ℤ) := by
      rw [discCircleA1_def, discCircleA1_def, zpow_natCast, zpow_natCast]
      exact (div_eq_one_iff_eq (pow_ne_zero N hb1m)).1 (by rw [← div_pow, hpow1])
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq_eq with rfl | rfl
    · exact ha1_sr
    · simpa only [neg_neg] using ha1_sr.symm

/-- Bidirectional resonance criterion for `discJkCircle M`: for $M \ge 3$
and $s^2 = 1 - 4\mu$, the period-$M$ mode multipliers satisfy $(a_0^+)_M = (a_0^-)_M$ (equivalently
$(a_1^+)_M = (a_1^-)_M$) iff $\mu = \frac{1}{4}(1 - \cot^2(\pi/M)\tan^2(k\pi/M))$ for some
$k \in \mathbb{Z}$ with $\cos(k\pi/M) \neq 0$. -/
theorem discCircle_resonance_iff {M : ℕ} (hM : 3 ≤ M) {μ : ℝ} {s : ℂ}
    (hs : s ^ 2 = 1 - 4 * (μ : ℂ)) :
    (discCircleA0 M s (M : ℤ) = discCircleA0 M (-s) (M : ℤ) ∧
        discCircleA1 M s (M : ℤ) = discCircleA1 M (-s) (M : ℤ)) ↔
      ∃ k : ℤ, Real.cos (k * Real.pi / M) ≠ 0 ∧
        μ = (1 / 4 : ℝ) *
          (1 - (Real.tan (Real.pi / M))⁻¹ ^ 2 * Real.tan (k * Real.pi / M) ^ 2) := by
  rw [discCircleA0_period_eq_discCircleA1_period, discCircleA0_period_eq_discCircleA1_period,
    and_self]
  exact discCircleA1_period_eq_iff hM (by omega) hs

/-- Resonance parameter $\mu_{M,k} = \frac{1}{4}(1 - \cot^2(\pi/M)\tan^2(k\pi/M))$ gives equal
period-$M$ multipliers $(a_0^+)_M = (a_0^-)_M = (a_1^+)_M = (a_1^-)_M$ and $M$-periodic gauged
sections in $\mathbb{HP}^1$ for every nonzero choice of constants $(c_0^\pm, c_1^\pm)$. -/
theorem discCircle_resonance_proj_periodic {M : ℕ} (hM : 3 ≤ M) (k : ℤ)
    (hcos : Real.cos (k * Real.pi / M) ≠ 0) (c₀m c₀p c₁m c₁p : ℂ)
    (hφ : ∀ n : ℤ, curveGauge (discJkCircle M n)
      ![discCircleA M (((Real.tan (Real.pi / M))⁻¹ * Real.tan (k * Real.pi / M) : ℝ) : ℂ)
          c₀m c₀p c₁m c₁p n,
        discCircleB M (((Real.tan (Real.pi / M))⁻¹ * Real.tan (k * Real.pi / M) : ℝ) : ℂ)
          c₀m c₀p c₁m c₁p n] ≠ 0) :
    let α : ℝ := Real.pi / M
    let sr : ℝ := (Real.tan α)⁻¹ * Real.tan (k * Real.pi / M)
    let μ : ℝ := (1 / 4 : ℝ) * (1 - (Real.tan α)⁻¹ ^ 2 * Real.tan (k * Real.pi / M) ^ 2)
    (sr : ℂ) ^ 2 = 1 - 4 * (μ : ℂ) ∧ μ ≠ discCircleWeight M ∧
      (discCircleBase1 M (sr : ℂ) / discCircleBase1 M (-(sr : ℂ))) ^ M = 1 ∧
      discCircleA0 M (sr : ℂ) (M : ℤ) = discCircleA0 M (-(sr : ℂ)) (M : ℤ) ∧
      discCircleA1 M (sr : ℂ) (M : ℤ) = discCircleA1 M (-(sr : ℂ)) (M : ℤ) ∧
      Function.Periodic (fun n ↦ Projectivization.mk ℍ[ℝ]ᵐᵒᵖ _ (hφ n)) (M : ℤ) := by
  intro α sr μ; set s : ℂ := (sr : ℂ)
  have hs_sq : s ^ 2 = 1 - 4 * (μ : ℂ) := by
    rw [← Complex.ofReal_pow, show sr ^ 2 = 1 - 4 * μ by dsimp [sr, μ]; ring]; push_cast; ring
  have hμ_ne : μ ≠ discCircleWeight M :=
    (lt_of_le_of_lt (by
      have : 0 ≤ (Real.tan α)⁻¹ ^ 2 * Real.tan (k * Real.pi / M) ^ 2 := by positivity
      dsimp [μ]; linarith) (discCircleWeight_eq_inv_four_sin_sq hM).2).ne
  obtain ⟨hb1p_raw, hb1m_raw, hratio⟩ := discCircleBase1_ratio_eq_exp hM hcos
  have hb1p : discCircleBase1 M s ≠ 0 := hb1p_raw
  have hb1m : discCircleBase1 M (-s) ≠ 0 := hb1m_raw
  have hpow1 : (discCircleBase1 M s / discCircleBase1 M (-s)) ^ M = 1 := by
    rw [show s = (sr : ℂ) from rfl, hratio, ← Complex.exp_nat_mul,
      show (M : ℂ) * (2 * Complex.I * ((k * Real.pi / M : ℝ) : ℂ)) =
        (k : ℂ) * (2 * Real.pi * Complex.I) by
        have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        push_cast; field_simp [hM0],
      Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  have ha1_eq : discCircleA1 M s (M : ℤ) = discCircleA1 M (-s) (M : ℤ) := by
    rw [discCircleA1_def, discCircleA1_def, zpow_natCast, zpow_natCast]
    exact (div_eq_one_iff_eq (pow_ne_zero M hb1m)).1 (by rw [← div_pow, hpow1])
  have ha0_eq : discCircleA0 M s (M : ℤ) = discCircleA0 M (-s) (M : ℤ) := by
    rw [discCircleA0_period_eq_discCircleA1_period, discCircleA0_period_eq_discCircleA1_period,
      ha1_eq]
  refine ⟨hs_sq, hμ_ne, hpow1, ha0_eq, ha1_eq, fun n ↦ ?_⟩
  set h : ℂ := discCircleA1 M s (M : ℤ)
  have hch_ne : complexToQuat h ≠ 0 := (map_ne_zero _).2 <| by
    rw [show h = discCircleBase1 M s ^ (M : ℤ) from discCircleA1_def M s (M : ℤ)]
    exact zpow_ne_zero (M : ℤ) hb1p
  have hωM := discCircleRoot_zpow_period (by omega : 1 ≤ M)
  have hω_per : discCircleRoot M ^ (n + M) = discCircleRoot M ^ n := by
    rw [zpow_add₀ (discCircleRoot_ne_zero M), hωM, mul_one]
  have hω_neg_per : discCircleRoot M ^ (-(n + (M : ℤ))) = discCircleRoot M ^ (-n) := by
    rw [neg_add, zpow_add₀ (discCircleRoot_ne_zero M), zpow_neg (discCircleRoot M) (M : ℤ),
      hωM, inv_one, mul_one]
  have hb0p : discCircleBase0 M s ≠ 0 := discCircleBase0_ne_zero hs_sq hμ_ne
  have hb0m : discCircleBase0 M (-s) ≠ 0 := discCircleBase0_ne_zero (by simpa using hs_sq) hμ_ne
  have ha0_shift (σ : ℂ) (hσ : discCircleBase0 M σ ≠ 0) :
      discCircleA0 M σ (n + M) = discCircleA0 M σ n * discCircleA0 M σ (M : ℤ) := by
    rw [discCircleA0_def, discCircleA0_def, discCircleA0_def, zpow_add₀ hσ]
  have ha1_shift (σ : ℂ) (hσ : discCircleBase1 M σ ≠ 0) :
      discCircleA1 M σ (n + M) = discCircleA1 M σ n * discCircleA1 M σ (M : ℤ) := by
    rw [discCircleA1_def, discCircleA1_def, discCircleA1_def, zpow_add₀ hσ]
  have ha_scale : discCircleA M s c₀m c₀p c₁m c₁p (n + M) =
      discCircleA M s c₀m c₀p c₁m c₁p n * complexToQuat h := by
    rw [discCircleA_def, discCircleA_def, ← quatOfComplexPair_zero_right h, quatOfComplexPair_mul,
      ha0_shift (-s) hb0m, ha0_shift s hb0p, ha1_shift (-s) hb1m, ha1_shift s hb1p,
      ← ha0_eq, discCircleA0_period_eq_discCircleA1_period, ← ha1_eq]
    simp only [mul_zero, sub_zero, add_zero, h]; congr 1 <;> ring
  have hb_scale : discCircleB M s c₀m c₀p c₁m c₁p (n + M) =
      discCircleB M s c₀m c₀p c₁m c₁p n * complexToQuat h := by
    rw [discCircleB_def, discCircleB_def, ← quatOfComplexPair_zero_right h, quatOfComplexPair_mul,
      hω_per, hω_neg_per, ha0_shift (-s) hb0m, ha0_shift s hb0p, ha1_shift (-s) hb1m,
      ha1_shift s hb1p, ← ha0_eq, discCircleA0_period_eq_discCircleA1_period, ← ha1_eq]
    simp only [mul_zero, sub_zero, add_zero, h]; congr 1 <;> ring
  have hvec : (op (complexToQuat h)) • curveGauge (discJkCircle M n)
        ![discCircleA M s c₀m c₀p c₁m c₁p n, discCircleB M s c₀m c₀p c₁m c₁p n] =
      curveGauge (discJkCircle M (n + M))
        ![discCircleA M s c₀m c₀p c₁m c₁p (n + M), discCircleB M s c₀m c₀p c₁m c₁p (n + M)] := by
    rw [discJkCircle_periodic M n, ha_scale, hb_scale]
    exact funext <| Fin.forall_fin_two.2 ⟨by simp [Pi.smul_apply, mul_assoc],
      by simp [Pi.smul_apply]⟩
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨Units.mk0 (op (complexToQuat h)) (fun h0 ↦ hch_ne (MulOpposite.op_injective h0)), hvec⟩

/-- At $\mu_{M,k} = \frac{1}{4}(1 - \cot^2(\pi/M)\tan^2(k\pi/M))$, any choice of integration
constants with nowhere-vanishing $b_n$ yields an $M$-periodic affine Darboux transform
$\hat{x}_n = x_n + a_n b_n^{-1}$ of `discJkCircle M`. -/
theorem discCircle_resonance_periodic {M : ℕ} (hM : 3 ≤ M) (k : ℤ)
    (hcos : Real.cos (k * Real.pi / M) ≠ 0) (c₀m c₀p c₁m c₁p : ℂ)
    (hb : ∀ n : ℤ, discCircleB M (((Real.tan (Real.pi / M))⁻¹ *
      Real.tan (k * Real.pi / M) : ℝ) : ℂ) c₀m c₀p c₁m c₁p n ≠ 0) :
    let α : ℝ := Real.pi / M
    let sr : ℝ := (Real.tan α)⁻¹ * Real.tan (k * Real.pi / M)
    let μ : ℝ := (1 / 4 : ℝ) * (1 - (Real.tan α)⁻¹ ^ 2 * Real.tan (k * Real.pi / M) ^ 2)
    (sr : ℂ) ^ 2 = 1 - 4 * (μ : ℂ) ∧ μ ≠ discCircleWeight M ∧
      (discCircleBase1 M (sr : ℂ) / discCircleBase1 M (-(sr : ℂ))) ^ M = 1 ∧
      discCircleA0 M (sr : ℂ) (M : ℤ) = discCircleA0 M (-(sr : ℂ)) (M : ℤ) ∧
      discCircleA1 M (sr : ℂ) (M : ℤ) = discCircleA1 M (-(sr : ℂ)) (M : ℤ) ∧
      Function.Periodic (fun n ↦ discJkCircle M n +
        discCircleA M (sr : ℂ) c₀m c₀p c₁m c₁p n *
          (discCircleB M (sr : ℂ) c₀m c₀p c₁m c₁p n)⁻¹) (M : ℤ) := by
  intro α sr μ
  have hφ : ∀ n : ℤ, curveGauge (discJkCircle M n)
      ![discCircleA M (sr : ℂ) c₀m c₀p c₁m c₁p n,
        discCircleB M (sr : ℂ) c₀m c₀p c₁m c₁p n] ≠ 0 := by
    intro n h0
    have h1 := congrFun h0 1
    simp only [curveGauge_apply_one, Matrix.cons_val_one] at h1
    exact hb n h1
  obtain ⟨hs, hμ, hpow, ha0, ha1, hproj⟩ :=
    discCircle_resonance_proj_periodic hM k hcos c₀m c₀p c₁m c₁p hφ
  refine ⟨hs, hμ, hpow, ha0, ha1, fun n ↦ ?_⟩
  have hchart (m : ℤ) : Projectivization.mk ℍ[ℝ]ᵐᵒᵖ _ (hφ m) =
      affineChartPt (discJkCircle M m + discCircleA M (sr : ℂ) c₀m c₀p c₁m c₁p m *
        (discCircleB M (sr : ℂ) c₀m c₀p c₁m c₁p m)⁻¹) := by
    rw [affineChartPt_def, Projectivization.mk_eq_mk_iff']
    exact ⟨Units.mk0 (op (discCircleB M (sr : ℂ) c₀m c₀p c₁m c₁p m))
        (fun h0 ↦ hb m (MulOpposite.op_injective h0)),
      (curveGauge_pair_of_ne_zero _ _ (hb m)).symm⟩
  exact affineChartPt_injective ((hchart (n + M)).symm.trans ((hproj n).trans (hchart n)))

/-- Concrete regular discrete resonant witness (`\label{fig:planDar}`, $M = 12, k = 3,
c_0^- = c_0^+ = 0, c_1^- = -4, c_1^+ = 1$): $b_n \neq 0$ globally and $\hat{x}_n = x_n + a_n
b_n^{-1}$ is $12$-periodic and planar. -/
theorem exists_discCircle_resonance_regular :
    let sr : ℝ := (Real.tan (Real.pi / (12 : ℕ)))⁻¹ * Real.tan ((3 : ℤ) * Real.pi / (12 : ℕ))
    let μ : ℝ := (1 / 4 : ℝ) * (1 - (Real.tan (Real.pi / (12 : ℕ)))⁻¹ ^ 2 *
      Real.tan ((3 : ℤ) * Real.pi / (12 : ℕ)) ^ 2)
    μ ≠ 0 ∧ (∀ n : ℤ, discCircleB 12 (sr : ℂ) 0 0 (-4) 1 n ≠ 0) ∧
      Function.Periodic (fun n ↦ discJkCircle 12 n +
        discCircleA 12 (sr : ℂ) 0 0 (-4) 1 n *
          (discCircleB 12 (sr : ℂ) 0 0 (-4) 1 n)⁻¹) (12 : ℤ) := by
  intro sr μ
  have harg : ((3 : ℤ) * Real.pi / (12 : ℕ) : ℝ) = Real.pi / 4 := by push_cast; ring
  have htan3 : Real.tan ((3 : ℤ) * Real.pi / (12 : ℕ)) = 1 := by
    rw [harg, Real.tan_pi_div_four]
  have hcos : Real.cos ((3 : ℤ) * Real.pi / (12 : ℕ)) ≠ 0 := by
    rw [harg, Real.cos_pi_div_four]; positivity
  have hα_pos : 0 < Real.pi / (12 : ℕ) := div_pos Real.pi_pos (by norm_num)
  have hα_lt6 : Real.pi / (12 : ℕ) < Real.pi / 6 :=
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by norm_num)
  have h6_lt2 : Real.pi / 6 < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by norm_num)
  have htan12_pos : 0 < Real.tan (Real.pi / (12 : ℕ)) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hα_pos (hα_lt6.trans h6_lt2)
  have htan12_lt : Real.tan (Real.pi / (12 : ℕ)) < Real.tan (Real.pi / 6) :=
    Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], hα_lt6.trans h6_lt2⟩
      ⟨by linarith [Real.pi_pos], h6_lt2⟩ hα_lt6
  have htan6_sq : Real.tan (Real.pi / 6) ^ 2 = 1 / 3 := by
    rw [Real.tan_pi_div_six]; ring_nf; norm_num [Real.sq_sqrt]
  have htan12_sq_lt : Real.tan (Real.pi / (12 : ℕ)) ^ 2 < (3 / 5 : ℝ) ^ 2 := by
    have hsq : Real.tan (Real.pi / (12 : ℕ)) ^ 2 < Real.tan (Real.pi / 6) ^ 2 :=
      sq_lt_sq.2 (by
        rw [abs_of_pos htan12_pos, abs_of_pos (lt_trans htan12_pos htan12_lt)]
        exact htan12_lt)
    linarith
  have htan12_lt_35 : Real.tan (Real.pi / (12 : ℕ)) < 3 / 5 :=
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) htan12_sq_lt
  have hsr_eq : sr = (Real.tan (Real.pi / (12 : ℕ)))⁻¹ := by dsimp only [sr]; rw [htan3, mul_one]
  have hsr_gt : (5 / 3 : ℝ) < sr := by
    rw [hsr_eq, show (5 / 3 : ℝ) = (3 / 5)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 3 / 5) htan12_pos).2 htan12_lt_35
  have hμ_ne : μ ≠ 0 := by
    have hμ_eq : μ = (1 / 4 : ℝ) * (1 - sr ^ 2) := by dsimp only [μ, sr]; ring
    nlinarith
  have hnorm_b1 : ‖discCircleBase1 12 (-(sr : ℂ))‖ = ‖discCircleBase1 12 (sr : ℂ)‖ := by
    have hconj (a b : ℝ) :
        star ((a : ℂ) + Complex.I * (b : ℂ)) = (a : ℂ) + Complex.I * (-(b : ℂ)) := by
      rw [Complex.ext_iff]; simp
    rw [discCircleBase1_eq_exp_mul 12 (-(sr : ℂ)), discCircleBase1_eq_exp_mul 12 (sr : ℂ),
      norm_mul, norm_mul]
    congr 1
    rw [show (Real.cos (Real.pi / (12 : ℕ)) : ℂ) +
          Complex.I * (-(sr : ℂ)) * (Real.sin (Real.pi / (12 : ℕ)) : ℂ) =
        (Real.cos (Real.pi / (12 : ℕ)) : ℂ) +
          Complex.I * (-((sr * Real.sin (Real.pi / (12 : ℕ)) : ℝ) : ℂ)) by push_cast; ring,
      show (Real.cos (Real.pi / (12 : ℕ)) : ℂ) +
          Complex.I * (sr : ℂ) * (Real.sin (Real.pi / (12 : ℕ)) : ℂ) =
        (Real.cos (Real.pi / (12 : ℕ)) : ℂ) +
          Complex.I * ((sr * Real.sin (Real.pi / (12 : ℕ)) : ℝ) : ℂ) by push_cast; ring,
      ← hconj, norm_star]
  obtain ⟨hb1p, -, -⟩ := discCircleBase1_ratio_eq_exp (M := 12) (by decide) hcos
  have hb1p_pos : 0 < ‖discCircleBase1 12 (sr : ℂ)‖ := norm_pos_iff.2 hb1p
  have hb (n : ℤ) : discCircleB 12 (sr : ℂ) 0 0 (-4) 1 n ≠ 0 := by
    rw [discCircleB_def]; simp only [zero_mul, mul_zero, add_zero, quatOfComplexPair_zero_right]
    intro h0
    have hz := complexToQuat_injective (h0.trans (map_zero complexToQuat).symm)
    rcases mul_eq_zero.1 (neg_eq_zero.1 hz) with hpre | hsum
    · have hne : (2⁻¹ : ℂ) * discCircleRoot 12 ^ (-n) ≠ 0 :=
        mul_ne_zero (inv_ne_zero two_ne_zero)
          (zpow_ne_zero (-n) (discCircleRoot_ne_zero 12))
      exact hne hpre
    · have hnorm_eq := congrArg norm (add_eq_zero_iff_eq_neg.1 hsum)
      simp only [norm_neg, norm_mul, discCircleA1_def, norm_zpow, hnorm_b1,
        Complex.norm_ofNat, one_mul] at hnorm_eq
      have h1m : ‖(1 : ℂ) - (sr : ℂ)‖ = sr - 1 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_neg (by linarith)]; ring
      have h1p : ‖(1 : ℂ) + (sr : ℂ)‖ = 1 + sr := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith)]
      rw [h1m, h1p] at hnorm_eq
      have hrn_pos : 0 < ‖discCircleBase1 12 (sr : ℂ)‖ ^ n := zpow_pos hb1p_pos n
      have heq_fac : 4 * (sr - 1) = 1 + sr := by
        exact mul_right_cancel₀ hrn_pos.ne' (by linarith)
      linarith
  exact ⟨hμ_ne, hb,
    (discCircle_resonance_periodic (M := 12) (by decide) 3 hcos 0 0 (-4) 1 hb).2.2.2.2.2⟩

/-- Every discrete Darboux transform of `discJkCircle M` ($M \ge 2$) lies on a conformal $2$-sphere
in $\mathbb{HP}^1$ containing the unit circle in `jkPlane` and its initial point $\hat{x}_0$. -/
theorem exists_conformalTwoSphere_discJkCircle_darboux {M : ℕ} (hM : 2 ≤ M) {μ : ℝ}
    {xHat : ℤ → ℍ[ℝ]}
    (hpair : IsDiscreteDarbouxPair intLineGraph (fun _ _ ↦ discCircleWeight M) μ
      (discJkCircle M) xHat) :
    ∃ S : Set QuatProjLine, IsConformalTwoSphere S ∧
      (∀ n : ℤ, affineChartPt (discJkCircle M n) ∈ S) ∧
      (∀ n : ℤ, affineChartPt (xHat n) ∈ S) := by
  obtain ⟨S, hS, hcircle, hxHat0⟩ := exists_conformalTwoSphere_supset_jkUnitCircle_and_mem (xHat 0)
  have hx_S (n : ℤ) : affineChartPt (discJkCircle M n) ∈ S :=
    hcircle _ (discJkCircle_mem_jkPlane_and_norm M n).1 (discJkCircle_mem_jkPlane_and_norm M n).2
  exact ⟨S, hS, hx_S, (discrete_darboux_mem_conformalTwoSphere_iff intLineGraph_connected hS
    (isDiscretePolarisedCurve_discJkCircle hM) hx_S (fun _ _ hadj ↦ hpair.param_ne_weight hadj)
    hpair.isDiscFlatConnParallel).2 ⟨0, hxHat0⟩⟩

end Papers.arxiv_2307_02649
