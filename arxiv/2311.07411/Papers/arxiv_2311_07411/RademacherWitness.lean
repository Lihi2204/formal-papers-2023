module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Jongeneel, Daniel Kuhn, Mengmeng Li,
   "A Large Deviations Perspective on Policy Gradient Algorithms", arXiv:2311.07411v3,
   https://arxiv.org/abs/2311.07411v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_07411.LargeDeviations

import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.MaximalInequality.L2
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# End-to-End Non-Vacuity Witness on `Fin 2 × Fin 2`

This module constructs a single genuine, non-degenerate two-state, two-action discounted MDP with
non-constant action costs ($c(s, 0) = 0, c(s, 1) = 1$), $\gamma = 1 / 2 \in (0, 1)$, $\tau = 32$,
uniform transition kernel $P$ and initial distribution $\rho$, warm-start initialization at the
optimal logit vector $\theta^\star_\tau \ne 0$, and nontrivial i.i.d. scaled Rademacher gradient
noise ($Z_t \ne_{\mathrm{a.e.}} 0$), verifying that **all** standing assumptions, step-size
thresholds, and high-probability PL floor conditions of Lemmas 1–3, Theorems 1–3, and Corollary 1
(including the quadratic $p = 2$ escort parametrization) hold **jointly**, with strictly positive
exponential decay rates on concrete Borel sets missing $\theta^\star_\tau$ and
$\omega^\star = \exp(\theta^\star_\tau / 2)$.

## Main declarations

- `Papers.arxiv_2311_07411.exists_fin_two_spg_ldp_witness`.

## Source correspondence

- `mainVDec9.tex`: joint realization of Assumptions 1–4, Lemma 1,
  Lemma 2, Lemma 3, Theorem 1, Theorem 2, Theorem 3, and Corollary 1 (`p = 2`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2311_07411

section RademacherSetup

private def wUnifRho : PMF (Fin 2) :=
  PMF.ofFintype (fun _ : Fin 2 ↦ (2 : ℝ≥0∞)⁻¹)
    (by rw [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two])

private lemma wUnifRho_toReal (s : Fin 2) : (wUnifRho s).toReal = 1 / 2 := by
  simp [wUnifRho]

private lemma wUnifRho_pos (s : Fin 2) : 0 < (wUnifRho s).toReal := by
  rw [wUnifRho_toReal]; norm_num

private def wMdpP : Fin 2 → Fin 2 → PMF (Fin 2) := fun _ _ ↦ wUnifRho

private def wMdpC : Fin 2 → Fin 2 → ℝ := fun _ a ↦ if a = 0 then 0 else 1

private abbrev WRadOmega : Type := ℕ → (Fin 2 × Fin 2 → Bool)

private def wRadMeasure : Measure WRadOmega :=
  Measure.infinitePi (fun _ : ℕ ↦ rademacherProductMeasure (Fin 2 × Fin 2))

private lemma wRadMeasure_def :
    wRadMeasure =
      Measure.infinitePi (fun _ : ℕ ↦ rademacherProductMeasure (Fin 2 × Fin 2)) := rfl

private instance instIsProbWRad : IsProbabilityMeasure wRadMeasure := by
  rw [wRadMeasure_def]; infer_instance

private def wNoiseVec (b : Fin 2 × Fin 2 → Bool) : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
  (1 / 2000 : ℝ) • rademacherEuclideanVec (Fin 2 × Fin 2) b

private lemma measurable_wNoiseVec : Measurable wNoiseVec := by
  have hmRad : Measurable (rademacherEuclideanVec (Fin 2 × Fin 2)) := by
    rw [rademacherEuclideanVec_def]
    exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦
      (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
        (measurable_pi_apply j))
  exact (measurable_const_smul (1 / 2000 : ℝ)).comp hmRad

private lemma wNoiseVec_norm (b : Fin 2 × Fin 2 → Bool) : ‖wNoiseVec b‖ = 1 / 1000 := by
  rw [wNoiseVec, norm_smul, Real.norm_eq_abs, norm_rademacherEuclideanVec,
    show (Fintype.card (Fin 2 × Fin 2) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

private lemma wγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
private lemma wγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
private lemma wτ : (0 : ℝ) < 32 := by norm_num

private def wθStar : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
  softmaxOptLogits wMdpP wMdpC wγ₀ wγ₁ wτ

private def wθ₁ : WRadOmega → EuclideanSpace ℝ (Fin 2 × Fin 2) := fun _ ↦ wθStar

private def wηSeq : ℕ → ℝ := spgStepSize 2 205

private def wZ : ℕ → WRadOmega → EuclideanSpace ℝ (Fin 2 × Fin 2) := fun n ω ↦ wNoiseVec (ω n)

private def wνRad : Measure (EuclideanSpace ℝ (Fin 2 × Fin 2)) :=
  (rademacherProductMeasure (Fin 2 × Fin 2)).map wNoiseVec

private instance instIsProbWνRad : IsProbabilityMeasure wνRad :=
  (Measure.isProbabilityMeasure_map_iff measurable_wNoiseVec.aemeasurable).mpr inferInstance

private def wκ : Kernel (EuclideanSpace ℝ (Fin 2 × Fin 2)) (EuclideanSpace ℝ (Fin 2 × Fin 2)) :=
  Kernel.const _ wνRad

private lemma wMdp_optLogits_apply (s : Fin 2) :
    wθStar (s, 0) = 1 / 64 ∧ wθStar (s, 1) = -1 / 64 := by
  let cv : ℝ := (1 / 2 : ℝ) * ∑ s' : Fin 2,
    (wUnifRho s').toReal * softOptValue wMdpP (-wMdpC) wγ₀ wγ₁ wτ s'
  have hb0 : bellmanActionVal wMdpP (-wMdpC) (1 / 2)
      (softOptValue wMdpP (-wMdpC) wγ₀ wγ₁ wτ) s 0 = cv := by
    rw [bellmanActionVal_def]; simp [wMdpP, wMdpC, cv]
  have hb1 : bellmanActionVal wMdpP (-wMdpC) (1 / 2)
      (softOptValue wMdpP (-wMdpC) wγ₀ wγ₁ wτ) s 1 = -1 + cv := by
    rw [bellmanActionVal_def]; simp [wMdpP, wMdpC, cv]
  simp only [wθStar, softmaxOptLogits_def, rowCenterLogits_apply, rowMeanLogits_apply,
    Fin.sum_univ_two, Fintype.card_fin, Nat.cast_ofNat, hb0, hb1]
  constructor <;> ring

private lemma wMdp_stateOccupancy (π : Fin 2 → PMF (Fin 2)) (s : Fin 2) :
    stateOccupancy wMdpP wγ₀ wγ₁ (fun s' ↦ (wUnifRho s').toReal) π s = 1 := by
  have h := (stateOccupancy_unique wMdpP wγ₀ wγ₁
    (fun s' ↦ (wUnifRho s').toReal) π (ρ := fun _ ↦ (1 : ℝ)) ?_).symm
  · exact congr_fun h s
  · ext s'
    have h0 : (π 0 0).toReal + (π 0 1).toReal = 1 := by
      simpa only [Fin.sum_univ_two] using PMF.sum_toReal_eq_one (π 0)
    have h1 : (π 1 0).toReal + (π 1 1).toReal = 1 := by
      simpa only [Fin.sum_univ_two] using PMF.sum_toReal_eq_one (π 1)
    simp only [occupancyAdjointOp_apply, wMdpP, wUnifRho_toReal, Fin.sum_univ_two]
    linarith

private def wPhi (x : ℝ) : ℝ := (x - 1 / 32) * Real.exp x / (1 + Real.exp x) ^ 2

private lemma hasDerivAt_wPhi (x : ℝ) :
    HasDerivAt wPhi
      (Real.exp x * (1 + Real.exp x + (x - 1 / 32) * (1 - Real.exp x)) / (1 + Real.exp x) ^ 3)
      x := by
  have hnum : HasDerivAt (fun t : ℝ ↦ (t - 1 / 32) * Real.exp t)
      (1 * Real.exp x + (x - 1 / 32) * Real.exp x) x :=
    ((hasDerivAt_id x).sub_const _).mul (Real.hasDerivAt_exp x)
  have hden2 : HasDerivAt (fun t : ℝ ↦ (1 + Real.exp t) ^ 2)
      ((2 : ℕ) * (1 + Real.exp x) ^ (2 - 1) * (0 + Real.exp x)) x :=
    ((hasDerivAt_const x (1 : ℝ)).add (Real.hasDerivAt_exp x)).pow 2
  have hnz : (1 + Real.exp x) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
  refine (hnum.div hden2 hnz).congr_deriv ?_
  have h1 : 1 + Real.exp x ≠ 0 := by positivity
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, one_mul, zero_add]
  field_simp [h1]; ring

private lemma lipschitzWith_wPhi : LipschitzWith (33 / 32 : ℝ≥0) wPhi := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun x ↦ (hasDerivAt_wPhi x).differentiableAt) fun x ↦ ?_
  rw [(hasDerivAt_wPhi x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  change |Real.exp x * (1 + Real.exp x + (x - 1 / 32) * (1 - Real.exp x)) /
      (1 + Real.exp x) ^ 3| ≤ 33 / 32
  have hpos : 0 < 1 + Real.exp x := by positivity
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hexp4 : Real.exp x / (1 + Real.exp x) ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (pow_pos hpos 2)]; linarith [sq_nonneg (1 - Real.exp x)]
  have hy_half : |x| * Real.exp x / (1 + Real.exp x) ^ 2 ≤ 1 / 2 := by
    have hnonneg : ∀ y : ℝ, 0 ≤ y → y * Real.exp y / (1 + Real.exp y) ^ 2 ≤ 1 / 2 := fun y hy ↦ by
      have hy_ge : 2 * y ≤ Real.exp y := by
        have h1 : 1 + y / 2 ≤ Real.exp (y / 2) := by linarith [Real.add_one_le_exp (y / 2)]
        have h2 := pow_le_pow_left₀ (by linarith) h1 2
        have hsq : (Real.exp (y / 2)) ^ 2 = Real.exp y := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have hq : 2 * y ≤ (1 + y / 2) ^ 2 := by nlinarith [sq_nonneg (y / 2 - 1)]
        linarith
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (1 + Real.exp y), hexp_pos]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; exact hnonneg x hx
    · have hsym : Real.exp x / (1 + Real.exp x) ^ 2 =
          Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 := by
        rw [Real.exp_neg]; field_simp [hexp_pos.ne', hpos.ne']; ring
      rw [abs_of_nonpos hx, mul_div_assoc, hsym, ← mul_div_assoc]
      exact hnonneg (-x) (neg_nonneg.mpr hx)
  have hinner : |1 + Real.exp x + (x - 1 / 32) * (1 - Real.exp x)| ≤
      (1 + Real.exp x) * (33 / 32 + |x|) := by
    have h1 : |1 - Real.exp x| ≤ 1 + Real.exp x := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : |x - 1 / 32| ≤ |x| + 1 / 32 := by
      calc |x - 1 / 32| ≤ |x| + |(1 / 32 : ℝ)| := abs_sub _ _
        _ = |x| + 1 / 32 := by norm_num
    calc |1 + Real.exp x + (x - 1 / 32) * (1 - Real.exp x)|
        ≤ |1 + Real.exp x| + |x - 1 / 32| * |1 - Real.exp x| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ (1 + Real.exp x) + (|x| + 1 / 32) * (1 + Real.exp x) := by
          rw [abs_of_pos hpos]; gcongr
      _ = (1 + Real.exp x) * (33 / 32 + |x|) := by ring
  rw [abs_div, abs_of_pos (pow_pos hpos 3), abs_mul, abs_of_pos hexp_pos]
  calc Real.exp x * |1 + Real.exp x + (x - 1 / 32) * (1 - Real.exp x)| / (1 + Real.exp x) ^ 3
      ≤ Real.exp x * ((1 + Real.exp x) * (33 / 32 + |x|)) / (1 + Real.exp x) ^ 3 := by gcongr
    _ = (33 / 32) * (Real.exp x / (1 + Real.exp x) ^ 2) +
          |x| * Real.exp x / (1 + Real.exp x) ^ 2 := by
        field_simp [hpos.ne']
    _ ≤ (33 / 32) * (1 / 4) + 1 / 2 := add_le_add (mul_le_mul_of_nonneg_left hexp4 (by norm_num))
        hy_half
    _ ≤ 33 / 32 := by norm_num

private lemma wMdp_softmaxRegGrad_apply (θ : EuclideanSpace ℝ (Fin 2 × Fin 2)) (s : Fin 2) :
    softmaxRegGrad wMdpP wMdpC 32 wγ₀ wγ₁ wUnifRho θ (s, 0) =
      32 * wPhi (θ (s, 0) - θ (s, 1)) ∧
    softmaxRegGrad wMdpP wMdpC 32 wγ₀ wγ₁ wUnifRho θ (s, 1) =
      -32 * wPhi (θ (s, 0) - θ (s, 1)) := by
  let π := softmaxPolicy θ
  let pAvg : ℝ := ∑ s' : Fin 2, (1 / 2 : ℝ) * ((π s' 1).toReal - 32 * mdpStateEntropy π s')
  have hv : mdpRegCostVec wMdpP wMdpC 32 wγ₀ wγ₁ π =
      fun s' ↦ (π s' 1).toReal - 32 * mdpStateEntropy π s' + pAvg := by
    rw [mdpRegCostVec_def]; symm
    refine randPolicyValue_unique wMdpP _ wγ₀ wγ₁ π ?_
    ext s'
    simp only [randPolicyBellmanOp_apply, bellmanActionVal_def, wMdpP, wMdpC,
      Fin.sum_univ_two, wUnifRho_toReal]
    have hsum : (π s' 0).toReal + (π s' 1).toReal = 1 := by
      simpa only [Fin.sum_univ_two] using PMF.sum_toReal_eq_one (π s')
    have hp_sum0 : (1 / 2 : ℝ) * ((π 0 1).toReal - 32 * mdpStateEntropy π 0 + pAvg) +
        (1 / 2 : ℝ) * ((π 1 1).toReal - 32 * mdpStateEntropy π 1 + pAvg) = 2 * pAvg := by
      dsimp only [pAvg]; rw [Fin.sum_univ_two]; ring
    rw [hp_sum0]
    norm_num
    linear_combination (-32 * mdpStateEntropy π s' + pAvg) * hsum
  have hq0 : mdpRegActionCost wMdpP wMdpC 32 wγ₀ wγ₁ π s 0 = pAvg := by
    rw [mdpRegActionCost_def, bellmanActionVal_def, hv]
    simp only [wMdpP, wMdpC, ite_true, zero_add, Fin.sum_univ_two, wUnifRho_toReal]
    dsimp only [pAvg]; rw [Fin.sum_univ_two]; ring
  have hp_sum : (π s 0).toReal + (π s 1).toReal = 1 := by
    simpa only [Fin.sum_univ_two] using PMF.sum_toReal_eq_one (π s)
  have hlog : Real.log (π s 0).toReal - Real.log (π s 1).toReal = θ (s, 0) - θ (s, 1) := by
    rw [log_toReal_softmaxPolicy, log_toReal_softmaxPolicy]; ring
  let x := θ (s, 0) - θ (s, 1)
  have hadv0 : mdpRegAdvantage wMdpP wMdpC 32 wγ₀ wγ₁ π s 0 =
      32 * (π s 1).toReal * (x - 1 / 32) := by
    rw [mdpRegAdvantage_def, hq0, hv]
    dsimp only
    rw [mdpStateEntropy_def, Fin.sum_univ_two, Real.negMulLog_def]
    dsimp only
    have h1p : (π s 1).toReal = 1 - (π s 0).toReal := by linarith
    have heq : pAvg + 32 * Real.log (π s 0).toReal -
        ((π s 1).toReal - 32 * (-(π s 0).toReal * Real.log (π s 0).toReal +
          -(π s 1).toReal * Real.log (π s 1).toReal) + pAvg) =
        32 * (π s 1).toReal * ((Real.log (π s 0).toReal - Real.log (π s 1).toReal) - 1 / 32) := by
      rw [h1p]; ring
    rw [heq, hlog]
  have hp0 : (π s 0).toReal = Real.exp x / (1 + Real.exp x) := by
    rw [toReal_softmaxPolicy_eq_exp_div_sum, Fin.sum_univ_two]
    have hexp1 : Real.exp (θ (s, 0)) = Real.exp x * Real.exp (θ (s, 1)) := by
      rw [← Real.exp_add]; congr 1; dsimp [x]; ring
    have he1 : Real.exp (θ (s, 1)) ≠ 0 := (Real.exp_pos _).ne'
    have hden1 : 1 + Real.exp x ≠ 0 := by positivity
    rw [hexp1]; field_simp [he1, hden1]; ring
  have hp1 : (π s 1).toReal = 1 / (1 + Real.exp x) := by
    have hden1 : 1 + Real.exp x ≠ 0 := by positivity
    rw [show (π s 1).toReal = 1 - (π s 0).toReal by linarith, hp0]
    field_simp [hden1]; ring
  have hg0 : softmaxRegGrad wMdpP wMdpC 32 wγ₀ wγ₁ wUnifRho θ (s, 0) = 32 * wPhi x := by
    rw [softmaxRegGrad_apply_eq_stateOccupancy, wMdp_stateOccupancy, hadv0, hp0, hp1, wPhi]
    have hden1 : 1 + Real.exp x ≠ 0 := by positivity
    field_simp [hden1]
  have hsum_g : softmaxRegGrad wMdpP wMdpC 32 wγ₀ wγ₁ wUnifRho θ (s, 0) +
      softmaxRegGrad wMdpP wMdpC 32 wγ₀ wγ₁ wUnifRho θ (s, 1) = 0 := by
    simpa [Fin.sum_univ_two] using
      sum_softmaxRegGrad_eq_zero wMdpP wMdpC 32 wγ₀ wγ₁ wUnifRho θ s
  exact ⟨hg0, by linarith⟩

private lemma wMdp_lipschitzWith_grad :
    LipschitzWith 66 (softmaxRegGrad wMdpP wMdpC 32 wγ₀ wγ₁ wUnifRho) := by
  refine LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  change ‖softmaxRegGrad wMdpP wMdpC 32 wγ₀ wγ₁ wUnifRho θ₁ -
      softmaxRegGrad wMdpP wMdpC 32 wγ₀ wγ₁ wUnifRho θ₂‖ ≤ (66 : ℝ) * ‖θ₁ - θ₂‖
  have hsq : ‖softmaxRegGrad wMdpP wMdpC 32 wγ₀ wγ₁ wUnifRho θ₁ -
      softmaxRegGrad wMdpP wMdpC 32 wγ₀ wγ₁ wUnifRho θ₂‖ ^ 2 ≤
      ((66 : ℝ) * ‖θ₁ - θ₂‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    obtain ⟨h10, h11⟩ := wMdp_softmaxRegGrad_apply θ₁ s
    obtain ⟨h20, h21⟩ := wMdp_softmaxRegGrad_apply θ₂ s
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [h10, h11, h20, h21]
    have hphi := lipschitzWith_wPhi.dist_le_mul (θ₁ (s, 0) - θ₁ (s, 1)) (θ₂ (s, 0) - θ₂ (s, 1))
    rw [Real.dist_eq, Real.dist_eq] at hphi
    norm_num only [NNReal.coe_div, NNReal.coe_ofNat] at hphi
    have hphi_sq : (wPhi (θ₁ (s, 0) - θ₁ (s, 1)) - wPhi (θ₂ (s, 0) - θ₂ (s, 1))) ^ 2 ≤
        ((33 / 32 : ℝ) * ((θ₁ (s, 0) - θ₁ (s, 1)) - (θ₂ (s, 0) - θ₂ (s, 1)))) ^ 2 := by
      rw [mul_pow, ← sq_abs (wPhi _ - wPhi _), ← sq_abs ((θ₁ (s, 0) - θ₁ (s, 1)) - _)]
      calc |wPhi (θ₁ (s, 0) - θ₁ (s, 1)) - wPhi (θ₂ (s, 0) - θ₂ (s, 1))| ^ 2
          ≤ ((33 / 32 : ℝ) * |(θ₁ (s, 0) - θ₁ (s, 1)) - (θ₂ (s, 0) - θ₂ (s, 1))|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hphi 2
        _ = (33 / 32 : ℝ) ^ 2 * |(θ₁ (s, 0) - θ₁ (s, 1)) - (θ₂ (s, 0) - θ₂ (s, 1))| ^ 2 := by
            ring
    have hcs : ((θ₁ (s, 0) - θ₁ (s, 1)) - (θ₂ (s, 0) - θ₂ (s, 1))) ^ 2 ≤
        2 * ((θ₁ (s, 0) - θ₂ (s, 0)) ^ 2 + (θ₁ (s, 1) - θ₂ (s, 1)) ^ 2) := by
      nlinarith [sq_nonneg ((θ₁ (s, 0) - θ₂ (s, 0)) + (θ₁ (s, 1) - θ₂ (s, 1)))]
    nlinarith
  exact le_of_sq_le_sq hsq (by positivity)

private lemma wSum_stepSize_sq_le (n : ℕ) :
    ∑ k ∈ Finset.range n, (spgStepSize 2 205 k) ^ 2 ≤ 1 / 10 := by
  have hterm : ∀ k : ℕ, (spgStepSize 2 205 k) ^ 2 ≤
      4 * (((k : ℝ) + 206)⁻¹ - ((k : ℝ) + 207)⁻¹) := fun k ↦ by
    rw [spgStepSize_apply]
    have hk206 : (0 : ℝ) < (k : ℝ) + 206 := by positivity
    have hk207 : (0 : ℝ) < (k : ℝ) + 207 := by positivity
    have hdiff : ((k : ℝ) + 206)⁻¹ - ((k : ℝ) + 207)⁻¹ =
        (((k : ℝ) + 206) * ((k : ℝ) + 207))⁻¹ := by
      field_simp [hk206.ne', hk207.ne']; ring
    rw [hdiff, show (k : ℝ) + 1 + 205 + 1 = (k : ℝ) + 207 by ring, div_pow,
      show (2 : ℝ) ^ 2 = 4 by norm_num, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [inv_le_inv₀ (pow_pos hk207 2) (mul_pos hk206 hk207)]
    nlinarith
  calc ∑ k ∈ Finset.range n, (spgStepSize 2 205 k) ^ 2
      ≤ ∑ k ∈ Finset.range n, 4 * (((k : ℝ) + 206)⁻¹ - ((k : ℝ) + 207)⁻¹) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = 4 * ((206 : ℝ)⁻¹ - ((n : ℝ) + 206)⁻¹) := by
        rw [← Finset.mul_sum]; congr 1
        induction n with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
    _ ≤ 4 * (206 : ℝ)⁻¹ := by
        have : (0 : ℝ) ≤ ((n : ℝ) + 206)⁻¹ := by positivity
        linarith
    _ ≤ 1 / 10 := by norm_num

end RademacherSetup

section WitnessMartingale

private lemma wRad_isWarmStart :
    IsWarmStart wMdpP wMdpC 32 wγ₀ wγ₁ wUnifRho 1 wθ₁ := by
  rw [isWarmStart_iff]
  refine ⟨wUnifRho_pos, zero_lt_one, wθStar,
    softmaxOptLogits_mem_optimalParamSet wMdpP wMdpC wγ₀ wγ₁ wτ wUnifRho, fun _ ↦ ?_⟩
  change ‖wθStar - wθStar‖ ≤ 1
  rw [sub_self, norm_zero]; exact zero_le_one

private lemma wRad_indep_history_noise (n : ℕ) :
    IndepFun (spgHistory wθ₁ wZ n) (wZ n) wRadMeasure := by
  have hZ_meas : ∀ k : ℕ, Measurable (wZ k) :=
    fun k ↦ measurable_wNoiseVec.comp (measurable_pi_apply k)
  have hiid := iIndepFun_infinitePi
    (P := fun _ : ℕ ↦ rademacherProductMeasure (Fin 2 × Fin 2))
    (X := fun _ (b : Fin 2 × Fin 2 → Bool) ↦ wNoiseVec b) (fun _ ↦ measurable_wNoiseVec)
  have hfin := hiid.indepFun_finset (Finset.range n) {n}
    (Finset.disjoint_singleton_right.mpr (Finset.notMem_range_self)) hZ_meas
  let E := EuclideanSpace ℝ (Fin 2 × Fin 2)
  have hmL : Measurable (fun f : Finset.range n → E ↦
      (wθStar, fun i : Fin n ↦ f ⟨i.1, Finset.mem_range.mpr i.isLt⟩)) :=
    measurable_const.prodMk (measurable_pi_iff.mpr fun i : Fin n ↦
      measurable_pi_apply (⟨i.1, Finset.mem_range.mpr i.isLt⟩ : Finset.range n))
  have hmR : Measurable (fun g : ({n} : Finset ℕ) → E ↦
      g ⟨n, Finset.mem_singleton_self n⟩) :=
    measurable_pi_apply (⟨n, Finset.mem_singleton_self n⟩ : ({n} : Finset ℕ))
  rw [wRadMeasure_def, spgHistory_def]
  exact hfin.comp hmL hmR

private lemma wRad_map_noise (n : ℕ) : wRadMeasure.map (wZ n) = wνRad := by
  have heval := (measurePreserving_eval_infinitePi
    (μ := fun _ : ℕ ↦ rademacherProductMeasure (Fin 2 × Fin 2)) n).map_eq
  rw [wνRad, ← heval, Measure.map_map measurable_wNoiseVec (measurable_pi_apply n)]
  rfl

private lemma wRad_isMarkovZeroMeanNoise :
    IsMarkovZeroMeanNoise wRadMeasure (spgIterate wMdpP wMdpC 32 wγ₀ wγ₁ wUnifRho wηSeq wθ₁ wZ)
      wθ₁ wZ wκ := by
  have hZ_meas : ∀ n : ℕ, Measurable (wZ n) :=
    fun n ↦ measurable_wNoiseVec.comp (measurable_pi_apply n)
  have hsg := (isSubgaussianVec_rademacherEuclideanVec (Fin 2 × Fin 2)).const_smul (1 / 2000 : ℝ)
  rw [isMarkovZeroMeanNoise_iff]
  refine ⟨by rw [wκ]; infer_instance, measurable_const, hZ_meas, ?_, ?_⟩
  · intro n φ hφ
    have hH_meas := measurable_spgHistory (θ₁ := wθ₁) measurable_const hZ_meas n
    have hprod := (indepFun_iff_map_prod_eq_prod_map_map hH_meas.aemeasurable
      (hZ_meas n).aemeasurable).mp (wRad_indep_history_noise n)
    rw [wRad_map_noise n] at hprod
    rw [← lintegral_map hφ (hH_meas.prodMk (hZ_meas n)), hprod,
      lintegral_prod φ hφ.aemeasurable, lintegral_map hφ.lintegral_prod_right' hH_meas]
    rfl
  · intro _θ
    have hint_id : Integrable (fun z : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦ z) wνRad :=
      (integrable_map_measure aestronglyMeasurable_id measurable_wNoiseVec.aemeasurable).mpr
        (Integrable.of_bound measurable_wNoiseVec.aestronglyMeasurable (1 / 1000)
          (Filter.Eventually.of_forall fun b ↦ by
            change ‖wNoiseVec b‖ ≤ 1 / 1000; rw [wNoiseVec_norm]))
    refine ⟨hint_id, ?_⟩
    let mVec := ∫ z, z ∂wνRad
    have hasm : AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦ ⟪mVec, z⟫_ℝ) wνRad :=
      (continuous_const.inner continuous_id).aestronglyMeasurable
    have hm0 : ⟪mVec, mVec⟫_ℝ = 0 := by
      dsimp only [mVec]
      rw [← integral_inner hint_id mVec, wνRad,
        integral_map measurable_wNoiseVec.aemeasurable hasm]
      exact (hsg.hasSubgaussianMGF_inner mVec).integral_eq_zero
    exact inner_self_eq_zero.mp hm0

private lemma wRad_isSubGaussianNoise :
    IsSubGaussianNoise wκ (1 / 1000) ∧ IsLipschitzCondLMGF wκ 0 ∧ ¬ wZ 0 =ᵐ[wRadMeasure] 0 := by
  have hsg := (isSubgaussianVec_rademacherEuclideanVec (Fin 2 × Fin 2)).const_smul (1 / 2000 : ℝ)
  have hint_z : ∀ lam, Integrable (fun z ↦ Real.exp ⟪lam, z⟫_ℝ) wνRad := fun lam ↦ by
    have hb := (hsg.hasSubgaussianMGF_inner lam).integrable_exp_mul 1
    simp only [one_mul] at hb
    exact (integrable_map_measure
      (Real.continuous_exp.comp (continuous_const.inner continuous_id)).aestronglyMeasurable
      measurable_wNoiseVec.aemeasurable).mpr hb
  refine ⟨?_, ?_, ?_⟩
  · rw [isSubGaussianNoise_iff]
    refine ⟨by norm_num, fun lam _ ↦ hint_z lam, fun lam _θ ↦ ?_⟩
    rw [condLMGF_def]
    refine (Real.log_le_iff_le_exp (integral_exp_pos (hint_z lam))).mpr ?_
    change ∫ z, Real.exp ⟪lam, z⟫_ℝ ∂wνRad ≤ Real.exp ((1 / 2 : ℝ) * (1 / 1000) ^ 2 * ‖lam‖ ^ 2)
    have hasm : AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦ Real.exp ⟪lam, z⟫_ℝ) wνRad :=
      (Real.continuous_exp.comp (continuous_const.inner continuous_id)).aestronglyMeasurable
    rw [wνRad, integral_map measurable_wNoiseVec.aemeasurable hasm]
    have hmgf := (hsg.hasSubgaussianMGF_inner lam).mgf_le 1
    dsimp only [mgf] at hmgf
    simp only [one_mul, one_pow, mul_one, NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm,
      Real.norm_eq_abs] at hmgf
    exact hmgf.trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖lam‖]))
  · rw [isLipschitzCondLMGF_iff]
    exact ⟨le_rfl, fun lam θ₁' θ₂' ↦ by simp [condLMGF_def, wκ]⟩
  · intro hae
    have hfalse : ∀ᵐ _ω ∂wRadMeasure, False := by
      filter_upwards [hae] with ω hω
      rw [Pi.zero_apply] at hω
      have h0 : ‖wZ 0 ω‖ = 0 := by rw [hω, norm_zero]
      rw [wZ, wNoiseVec_norm] at h0
      norm_num at h0
    rw [ae_iff] at hfalse; simp at hfalse

private lemma wProb_noiseMartingale_bound :
    (11 : ℝ) / 12 ≤
      wRadMeasure.real {ω | ∀ n : ℕ, ‖noiseMartingale wηSeq wZ n ω‖ ≤ 1 / 100} := by
  let E := EuclideanSpace ℝ (Fin 2 × Fin 2)
  let M : ℕ → WRadOmega → E := noiseMartingale wηSeq wZ
  have hZM := wRad_isMarkovZeroMeanNoise
  let ℱ : Filtration ℕ MeasurableSpace.pi :=
    { seq := fun n ↦ MeasurableSpace.comap (spgHistory wθ₁ wZ n) inferInstance
      mono' := fun i j hij ↦ by
        let proj : E × (Fin j → E) → E × (Fin i → E) := fun h ↦
          (h.1, fun k ↦ h.2 (Fin.castLE hij k))
        have hproj : Measurable proj := measurable_fst.prodMk (measurable_pi_iff.mpr fun k ↦
          (measurable_pi_apply (Fin.castLE hij k)).comp measurable_snd)
        have hcomp : spgHistory wθ₁ wZ i = proj ∘ spgHistory wθ₁ wZ j := by
          ext ω <;> simp [spgHistory_apply, proj]
        dsimp only; rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hproj.comap_le
      le' := fun n ↦
        (measurable_spgHistory hZM.measurable_init hZM.measurable_noise n).comap_le }
  have hM_hist : ∀ n : ℕ, ∃ fn : E × (Fin n → E) → E,
      Measurable fn ∧ ∀ ω, M n ω = fn (spgHistory wθ₁ wZ n ω) := fun n ↦ by
    let fn : E × (Fin n → E) → E := fun h ↦ ∑ k : Fin n, (wηSeq k.1) • h.2 k
    refine ⟨fn, Finset.measurable_sum Finset.univ fun k _ ↦
      (measurable_const_smul (wηSeq k.1)).comp ((measurable_pi_apply k).comp measurable_snd),
      fun ω ↦ ?_⟩
    dsimp [M, fn]; rw [noiseMartingale_def, ← Fin.sum_univ_eq_sum_range]
    simp [spgHistory_apply]
  have hM_adapt : StronglyAdapted ℱ M := fun n ↦ by
    obtain ⟨fn, hfn, heq⟩ := hM_hist n
    rw [show M n = fn ∘ spgHistory wθ₁ wZ n from funext heq]
    exact (hfn.comp (comap_measurable (spgHistory wθ₁ wZ n))).stronglyMeasurable
  have hZ_norm : ∀ n ω, ‖wZ n ω‖ = 1 / 1000 := fun n ω ↦ wNoiseVec_norm (ω n)
  have hM_bnd : ∀ n ω, ‖M n ω‖ ≤ ∑ k ∈ Finset.range n, |wηSeq k| * (1 / 1000) := fun n ω ↦ by
    dsimp [M]; rw [noiseMartingale_def]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, hZ_norm]
  have hM_memLp : ∀ n, MemLp (M n) 2 wRadMeasure := fun n ↦
    MemLp.of_bound (hM_adapt n |>.mono (ℱ.le n)).aestronglyMeasurable
      (∑ k ∈ Finset.range n, |wηSeq k| * (1 / 1000)) (Filter.Eventually.of_forall (hM_bnd n))
  have hZ_int : ∀ n, Integrable (wZ n) wRadMeasure := fun n ↦
    Integrable.of_bound (hZM.measurable_noise n).aestronglyMeasurable (1 / 1000)
      (Filter.Eventually.of_forall fun ω ↦ (hZ_norm n ω).le)
  have hθSeq_meas : ∀ n, Measurable (spgIterate wMdpP wMdpC 32 wγ₀ wγ₁ wUnifRho wηSeq wθ₁ wZ n) :=
    fun n ↦ measurable_spgIterate wMdpP wMdpC 32 wγ₀ wγ₁ wUnifRho wηSeq measurable_const
      hZM.measurable_noise n
  have hset_zero : ∀ s k : ℕ, s ≤ k → ∀ E₀ : Set WRadOmega, MeasurableSet[ℱ s] E₀ →
      ∫ ω in E₀, wZ k ω ∂wRadMeasure = 0 := fun s k hsk E₀ hE₀ ↦ by
    have hE_meas : MeasurableSet E₀ := ℱ.le k E₀ (ℱ.mono hsk E₀ hE₀)
    rcases ℱ.mono hsk E₀ hE₀ with ⟨B, hB, rfl⟩
    let v : E := ∫ ω in (spgHistory wθ₁ wZ k) ⁻¹' B, wZ k ω ∂wRadMeasure
    have hvv : ⟪v, v⟫_ℝ = 0 := by
      have hind_eq : ∫ ω in (spgHistory wθ₁ wZ k) ⁻¹' B, ⟪v, wZ k ω⟫_ℝ ∂wRadMeasure =
          ∫ ω, ⟪(Set.indicator B (fun _ ↦ v)) (spgHistory wθ₁ wZ k ω), wZ k ω⟫_ℝ ∂wRadMeasure := by
        rw [← integral_indicator hE_meas]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp only
        by_cases hmem : spgHistory wθ₁ wZ k ω ∈ B
        · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hmem), Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem (mt Set.mem_preimage.mp hmem),
            Set.indicator_of_notMem hmem, inner_zero_left]
      rw [integral_inner (hZ_int k).integrableOn v] at hind_eq
      rw [hind_eq]
      exact integral_history_mul_inner_zero hZM (hθSeq_meas k) (measurable_const.indicator hB)
    exact inner_self_eq_zero.mp hvv
  have hMart : Martingale M ℱ wRadMeasure := by
    refine (hM_adapt.martingale_iff_setIntegral_eq fun n ↦
      (hM_memLp n).integrable one_le_two).mpr fun s t hst E₀ hE₀ ↦ ?_
    induction t, hst using Nat.le_induction with
    | base => rfl
    | succ k hsk ih =>
      have hsucc : M (k + 1) = fun ω ↦ M k ω + wηSeq k • wZ k ω := funext fun ω ↦ by
        simp [M, noiseMartingale_succ]
      rw [hsucc, integral_add (f := fun ω ↦ M k ω) (g := fun ω ↦ wηSeq k • wZ k ω)
          ((hM_memLp k).integrable one_le_two).integrableOn
          ((hZ_int k).smul (wηSeq k)).integrableOn,
        integral_smul, hset_zero s k hsk E₀ hE₀, smul_zero, add_zero, ih]
  have hE_sq : ∀ n : ℕ, ∫ ω, ‖M n ω‖ ^ 2 ∂wRadMeasure =
      (∑ k ∈ Finset.range n, (wηSeq k) ^ 2) * (1 / 1000) ^ 2 := fun n ↦ by
    induction n with
    | zero => simp [M]
    | succ n ih =>
      obtain ⟨fn, hfn, hfeq⟩ := hM_hist n
      have horth : ∫ ω, ⟪M n ω, wZ n ω⟫_ℝ ∂wRadMeasure = 0 := by
        simp_rw [hfeq]; exact integral_history_mul_inner_zero hZM (hθSeq_meas n) hfn
      have hint_M2 : Integrable (fun ω ↦ ‖M n ω‖ ^ 2) wRadMeasure :=
        (hM_memLp n).integrable_norm_pow (by norm_num)
      have hint_in0 : Integrable (fun ω ↦ ⟪M n ω, wZ n ω⟫_ℝ) wRadMeasure := by
        refine Integrable.of_bound
          ((hM_adapt n |>.mono (ℱ.le n)).inner
            (hZM.measurable_noise n).stronglyMeasurable).aestronglyMeasurable
          ((∑ k ∈ Finset.range n, |wηSeq k| * (1 / 1000)) * (1 / 1000))
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs]
        have h1 := abs_real_inner_le_norm (M n ω) (wZ n ω)
        rw [hZ_norm] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (hM_bnd n ω) (by norm_num))
      have hint_in := hint_in0.const_mul (2 * wηSeq n)
      have hpt : (fun ω ↦ ‖M (n + 1) ω‖ ^ 2) = fun ω ↦
          (‖M n ω‖ ^ 2 + 2 * wηSeq n * ⟪M n ω, wZ n ω⟫_ℝ) +
            (wηSeq n) ^ 2 * (1 / 1000) ^ 2 := funext fun ω ↦ by
        rw [show M (n + 1) ω = M n ω + (wηSeq n) • wZ n ω by simp [M, noiseMartingale_succ],
          norm_add_sq_real, norm_smul, Real.norm_eq_abs, hZ_norm, mul_pow, sq_abs,
          inner_smul_right]
        ring
      have hint_sum : Integrable (fun ω ↦ ‖M n ω‖ ^ 2 + 2 * wηSeq n * ⟪M n ω, wZ n ω⟫_ℝ)
          wRadMeasure := hint_M2.add hint_in
      have hadd1 : ∫ ω, (‖M n ω‖ ^ 2 + 2 * wηSeq n * ⟪M n ω, wZ n ω⟫_ℝ) ∂wRadMeasure =
          ∫ ω, ‖M n ω‖ ^ 2 ∂wRadMeasure := by
        rw [integral_add hint_M2 hint_in,
          integral_const_mul (2 * wηSeq n) (fun ω ↦ ⟪M n ω, wZ n ω⟫_ℝ), horth, mul_zero, add_zero]
      have hadd2 := integral_add hint_sum (integrable_const ((wηSeq n) ^ 2 * (1 / 1000) ^ 2))
      rw [hpt]
      exact hadd2.trans (by
        rw [hadd1, integral_const, probReal_univ, smul_eq_mul, one_mul, ih,
          Finset.sum_range_succ, add_mul])
  let S : ℕ → Set WRadOmega := fun N ↦
    {ω | (1 / 100 : ℝ) ≤ partialSups (fun k ω ↦ ‖M k ω‖) N ω}
  have hm_ps : ∀ N, Measurable (partialSups (fun k ω ↦ ‖M k ω‖) N) := fun N ↦ by
    rw [partialSups_apply]
    exact Finset.sup'_induction _ _ (fun _ hf _ hg ↦ hf.sup hg)
      fun k _ ↦ (hM_adapt k |>.mono (ℱ.le k)).measurable.norm
  have hps_nn : ∀ N ω, 0 ≤ partialSups (fun k ω ↦ ‖M k ω‖) N ω := fun N ω ↦ by
    rw [Pi.partialSups_apply]
    exact (norm_nonneg (M 0 ω)).trans (le_partialSups_of_le (fun k ↦ ‖M k ω‖) (Nat.zero_le N))
  have hS_meas : ∀ N, wRadMeasure.real (S N) ≤ 4 / 1000 := fun N ↦ by
    have hmax := hMart.integral_sq_partialSups_norm_le N (hM_memLp N)
    have hint_ps : Integrable (fun ω ↦ (partialSups (fun k ω ↦ ‖M k ω‖) N ω) ^ 2) wRadMeasure := by
      refine Integrable.of_bound ((hm_ps N).pow_const 2).aestronglyMeasurable
        ((∑ k ∈ Finset.range (N + 1), |wηSeq k| * (1 / 1000)) ^ 2)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hsup : partialSups (fun k ω ↦ ‖M k ω‖) N ω ≤
          ∑ k ∈ Finset.range (N + 1), |wηSeq k| * (1 / 1000) := by
        rw [Pi.partialSups_apply]
        exact partialSups_le _ _ _ fun k hk ↦ (hM_bnd k ω).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (hk.trans (Nat.le_succ N)))
            fun _ _ _ ↦ by positivity)
      exact pow_le_pow_left₀ (hps_nn N ω) hsup 2
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun ω ↦ sq_nonneg (partialSups (fun k ω ↦ ‖M k ω‖) N ω))
      hint_ps ((1 / 100 : ℝ) ^ 2)
    have hset : {ω | (1 / 100 : ℝ) ^ 2 ≤ (partialSups (fun k ω ↦ ‖M k ω‖) N ω) ^ 2} = S N := by
      ext ω; simp only [Set.mem_ofPred_eq, S]
      exact ⟨fun h ↦ by rw [sq, sq] at h; exact nonneg_le_nonneg_of_sq_le_sq (hps_nn N ω) h,
        fun h ↦ pow_le_pow_left₀ (by norm_num) h 2⟩
    rw [hset] at hmarkov
    have hsum_le : ∫ ω, ‖M N ω‖ ^ 2 ∂wRadMeasure ≤ (1 / 10 : ℝ) * (1 / 1000) ^ 2 := by
      rw [hE_sq N]
      exact mul_le_mul_of_nonneg_right (wSum_stepSize_sq_le N) (by positivity)
    nlinarith
  have hUnion : wRadMeasure.real (⋃ N : ℕ, S N) ≤ 4 / 1000 :=
    le_of_tendsto ((ENNReal.continuousAt_toReal (measure_ne_top wRadMeasure _)).tendsto.comp
      (tendsto_measure_iUnion_atTop (μ := wRadMeasure) fun m n hmn ω hω ↦
        hω.trans (partialSups_monotone (fun k ω ↦ ‖M k ω‖) hmn ω)))
      (Filter.Eventually.of_forall hS_meas)
  have hcompl_sub : (⋃ N : ℕ, S N)ᶜ ⊆ {ω | ∀ n : ℕ, ‖M n ω‖ ≤ 1 / 100} := fun ω hω n ↦ by
    by_contra hlt
    have hle : ‖M n ω‖ ≤ partialSups (fun k ω ↦ ‖M k ω‖) n ω := by
      rw [Pi.partialSups_apply]
      exact le_partialSups (fun k ↦ ‖M k ω‖) n
    exact hω (Set.mem_iUnion.mpr ⟨n, (not_le.mp hlt).le.trans hle⟩)
  have hU_meas : MeasurableSet (⋃ N : ℕ, S N) := MeasurableSet.iUnion fun N ↦
    hm_ps N measurableSet_Ici
  have hcompl_real : 1 - 4 / 1000 ≤ wRadMeasure.real (⋃ N : ℕ, S N)ᶜ := by
    rw [probReal_compl_eq_one_sub hU_meas]; linarith
  exact (by norm_num : (11 : ℝ) / 12 ≤ 1 - 4 / 1000).trans
    (hcompl_real.trans (measureReal_mono hcompl_sub (measure_ne_top wRadMeasure _)))

private lemma wProb_plFloor_ge :
    1 - (1 / 2 : ℝ) / 6 ≤
      wRadMeasure.real (plGlobalEvent wMdpP wMdpC wγ₀ wγ₁ wτ wUnifRho wηSeq wθ₁ wZ (3 / 2)) := by
  let M := noiseMartingale wηSeq wZ
  let θSeq := spgIterate wMdpP wMdpC 32 wγ₀ wγ₁ wUnifRho wηSeq wθ₁ wZ
  have hgood := wProb_noiseMartingale_bound
  have hsub : {ω | ∀ n : ℕ, ‖M n ω‖ ≤ 1 / 100} ⊆
      plGlobalEvent wMdpP wMdpC wγ₀ wγ₁ wτ wUnifRho wηSeq wθ₁ wZ (3 / 2) := by
    intro ω hω
    rw [mem_plGlobalEvent_iff]
    intro n
    have hdiff_bound : ∀ k : ℕ, ∀ s : Fin 2,
        |((θSeq k ω - M k ω - wθStar) (s, 0) - (θSeq k ω - M k ω - wθStar) (s, 1))| ≤
          1 / 20 := by
      intro k s
      induction k with
      | zero => simp [θSeq, M, wθ₁]
      | succ k ih =>
        let xk := θSeq k ω (s, 0) - θSeq k ω (s, 1)
        let δk := M k ω (s, 0) - M k ω (s, 1)
        have hδ_le : |δk| ≤ 1 / 50 := by
          have hMk := hω k
          have h0 : |M k ω (s, 0)| ≤ ‖M k ω‖ :=
            Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (M k ω) (s, 0)
          have h1 : |M k ω (s, 1)| ≤ ‖M k ω‖ :=
            Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (M k ω) (s, 1)
          have := abs_sub (M k ω (s, 0)) (M k ω (s, 1))
          linarith
        have hstep_u : θSeq (k + 1) ω - M (k + 1) ω - wθStar =
            (θSeq k ω - M k ω - wθStar) -
              (wηSeq k) • softmaxRegGrad wMdpP wMdpC 32 wγ₀ wγ₁ wUnifRho (θSeq k ω) := by
          dsimp only [θSeq, M]; rw [spgIterate_succ, noiseMartingale_succ]; abel
        obtain ⟨hg0, hg1⟩ := wMdp_softmaxRegGrad_apply (θSeq k ω) s
        let ck : ℝ := 64 * wηSeq k * (Real.exp xk / (1 + Real.exp xk) ^ 2)
        have hck_nn : 0 ≤ ck := by
          have hη : 0 ≤ wηSeq k := (spgStepSize_pos (by norm_num) (by norm_num) k).le
          have hex : 0 ≤ Real.exp xk / (1 + Real.exp xk) ^ 2 := by positivity
          positivity
        have hck_le : ck ≤ 1 := by
          have hη : wηSeq k ≤ 2 / 207 := by
            rw [wηSeq, spgStepSize_apply]
            exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
              (by linarith [Nat.cast_nonneg (α := ℝ) k])
          have h4 : Real.exp xk / (1 + Real.exp xk) ^ 2 ≤ 1 / 4 := by
            rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (1 - Real.exp xk)]
          have hη_nn : 0 ≤ wηSeq k := (spgStepSize_pos (by norm_num) (by norm_num) k).le
          have hex_nn : 0 ≤ Real.exp xk / (1 + Real.exp xk) ^ 2 := by positivity
          calc ck = 64 * wηSeq k * (Real.exp xk / (1 + Real.exp xk) ^ 2) := rfl
            _ ≤ 64 * (2 / 207) * (1 / 4) := by gcongr
            _ ≤ 1 := by norm_num
        obtain ⟨hθ0, hθ1⟩ := wMdp_optLogits_apply s
        have hxk_sub : xk - 1 / 32 =
            ((θSeq k ω - M k ω - wθStar) (s, 0) - (θSeq k ω - M k ω - wθStar) (s, 1)) + δk := by
          change (θSeq k ω).ofLp (s, 0) - (θSeq k ω).ofLp (s, 1) - 1 / 32 =
            (((θSeq k ω).ofLp (s, 0) - (M k ω).ofLp (s, 0) - wθStar (s, 0)) -
              ((θSeq k ω).ofLp (s, 1) - (M k ω).ofLp (s, 1) - wθStar (s, 1))) +
              ((M k ω).ofLp (s, 0) - (M k ω).ofLp (s, 1))
          rw [hθ0, hθ1]; ring
        have hrec : (θSeq (k + 1) ω - M (k + 1) ω - wθStar) (s, 0) -
            (θSeq (k + 1) ω - M (k + 1) ω - wθStar) (s, 1) =
            (1 - ck) * ((θSeq k ω - M k ω - wθStar) (s, 0) -
              (θSeq k ω - M k ω - wθStar) (s, 1)) - ck * δk := by
          have hs0 : (θSeq (k + 1) ω - M (k + 1) ω - wθStar) (s, 0) =
              (θSeq k ω - M k ω - wθStar) (s, 0) - wηSeq k * (32 * wPhi xk) := by
            rw [hstep_u]
            change (θSeq k ω - M k ω - wθStar).ofLp (s, 0) -
              wηSeq k * (softmaxRegGrad wMdpP wMdpC 32 wγ₀ wγ₁ wUnifRho (θSeq k ω)) (s, 0) = _
            rw [hg0]
          have hs1 : (θSeq (k + 1) ω - M (k + 1) ω - wθStar) (s, 1) =
              (θSeq k ω - M k ω - wθStar) (s, 1) - wηSeq k * (-32 * wPhi xk) := by
            rw [hstep_u]
            change (θSeq k ω - M k ω - wθStar).ofLp (s, 1) -
              wηSeq k * (softmaxRegGrad wMdpP wMdpC 32 wγ₀ wγ₁ wUnifRho (θSeq k ω)) (s, 1) = _
            rw [hg1]
          have hphi : 64 * wηSeq k * wPhi xk = ck * (xk - 1 / 32) := by
            rw [wPhi]; dsimp only [ck]; ring
          calc (θSeq (k + 1) ω - M (k + 1) ω - wθStar) (s, 0) -
                (θSeq (k + 1) ω - M (k + 1) ω - wθStar) (s, 1)
              = ((θSeq k ω - M k ω - wθStar) (s, 0) - (θSeq k ω - M k ω - wθStar) (s, 1)) -
                  64 * wηSeq k * wPhi xk := by rw [hs0, hs1]; ring
            _ = ((θSeq k ω - M k ω - wθStar) (s, 0) - (θSeq k ω - M k ω - wθStar) (s, 1)) -
                  ck * (xk - 1 / 32) := by rw [hphi]
            _ = (1 - ck) * ((θSeq k ω - M k ω - wθStar) (s, 0) -
                  (θSeq k ω - M k ω - wθStar) (s, 1)) - ck * δk := by rw [hxk_sub]; ring
        rw [hrec]
        calc |(1 - ck) * ((θSeq k ω - M k ω - wθStar) (s, 0) -
                (θSeq k ω - M k ω - wθStar) (s, 1)) - ck * δk|
            ≤ |(1 - ck) * ((θSeq k ω - M k ω - wθStar) (s, 0) -
                (θSeq k ω - M k ω - wθStar) (s, 1))| + |ck * δk| := abs_sub _ _
          _ = (1 - ck) * |(θSeq k ω - M k ω - wθStar) (s, 0) -
                (θSeq k ω - M k ω - wθStar) (s, 1)| + ck * |δk| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hck_nn]
          _ ≤ (1 - ck) * (1 / 20) + ck * (1 / 50) := by gcongr
          _ ≤ 1 / 20 := by nlinarith
    have hx_bound : ∀ s : Fin 2, |θSeq n ω (s, 0) - θSeq n ω (s, 1)| ≤ 14 / 100 := fun s ↦ by
      have h1 := hdiff_bound n s
      have hMn := hω n
      have h0 : |M n ω (s, 0)| ≤ ‖M n ω‖ :=
        Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (M n ω) (s, 0)
      have h1' : |M n ω (s, 1)| ≤ ‖M n ω‖ :=
        Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (M n ω) (s, 1)
      have h2 : |M n ω (s, 0) - M n ω (s, 1)| ≤ 1 / 50 := by
        have := abs_sub (M n ω (s, 0)) (M n ω (s, 1)); linarith
      obtain ⟨hθ0, hθ1⟩ := wMdp_optLogits_apply s
      have heq : θSeq n ω (s, 0) - θSeq n ω (s, 1) =
          1 / 32 + (((θSeq n ω - M n ω - wθStar) (s, 0) -
            (θSeq n ω - M n ω - wθStar) (s, 1)) + (M n ω (s, 0) - M n ω (s, 1))) := by
        change (θSeq n ω).ofLp (s, 0) - (θSeq n ω).ofLp (s, 1) = 1 / 32 +
          ((((θSeq n ω).ofLp (s, 0) - (M n ω).ofLp (s, 0) - wθStar (s, 0)) -
            ((θSeq n ω).ofLp (s, 1) - (M n ω).ofLp (s, 1) - wθStar (s, 1))) +
            ((M n ω).ofLp (s, 0) - (M n ω).ofLp (s, 1)))
        rw [hθ0, hθ1]; ring
      rw [heq]
      calc |1 / 32 + (((θSeq n ω - M n ω - wθStar) (s, 0) -
              (θSeq n ω - M n ω - wθStar) (s, 1)) + (M n ω (s, 0) - M n ω (s, 1)))|
          ≤ |(1 / 32 : ℝ)| + |((θSeq n ω - M n ω - wθStar) (s, 0) -
              (θSeq n ω - M n ω - wθStar) (s, 1)) + (M n ω (s, 0) - M n ω (s, 1))| :=
            abs_add_le _ _
        _ ≤ 1 / 32 + (|(θSeq n ω - M n ω - wθStar) (s, 0) -
              (θSeq n ω - M n ω - wθStar) (s, 1)| + |M n ω (s, 0) - M n ω (s, 1)|) := by
            rw [show |(1 / 32 : ℝ)| = 1 / 32 by norm_num]; gcongr; exact abs_add_le _ _
        _ ≤ 1 / 32 + (1 / 20 + 1 / 50) := by gcongr
        _ ≤ 14 / 100 := by norm_num
    have hexp_bound : Real.exp (14 / 100) ≤ 100 / 86 := by
      have h1 : (86 : ℝ) / 100 ≤ (Real.exp (14 / 100))⁻¹ := by
        rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(14 / 100 : ℝ))]
      have h2 := inv_anti₀ (by norm_num) h1
      rw [inv_inv] at h2
      exact h2.trans (by norm_num)
    have hp_ge : ∀ sa : Fin 2 × Fin 2, 43 / 93 ≤ (softmaxPolicy (θSeq n ω) sa.1 sa.2).toReal := by
      rintro ⟨s, a⟩
      have hxb := abs_le.mp (hx_bound s)
      fin_cases a <;> [change 43 / 93 ≤ (softmaxPolicy (θSeq n ω) s 0).toReal;
        change 43 / 93 ≤ (softmaxPolicy (θSeq n ω) s 1).toReal]
      · rw [toReal_softmaxPolicy_eq_exp_div_sum, Fin.sum_univ_two]
        have hratio : Real.exp (θSeq n ω (s, 1)) ≤ (100 / 86) * Real.exp (θSeq n ω (s, 0)) := by
          have hex : Real.exp (θSeq n ω (s, 1) - θSeq n ω (s, 0)) ≤ Real.exp (14 / 100) :=
            Real.exp_le_exp.mpr (by linarith)
          rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos _)] at hex
          exact hex.trans (mul_le_mul_of_nonneg_right hexp_bound (Real.exp_pos _).le)
        rw [le_div_iff₀ (by positivity)]; linarith
      · rw [toReal_softmaxPolicy_eq_exp_div_sum, Fin.sum_univ_two]
        have hratio : Real.exp (θSeq n ω (s, 0)) ≤ (100 / 86) * Real.exp (θSeq n ω (s, 1)) := by
          have hex : Real.exp (θSeq n ω (s, 0) - θSeq n ω (s, 1)) ≤ Real.exp (14 / 100) :=
            Real.exp_le_exp.mpr (by linarith)
          rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos _)] at hex
          exact hex.trans (mul_le_mul_of_nonneg_right hexp_bound (Real.exp_pos _).le)
        rw [le_div_iff₀ (by positivity)]; linarith
    have hpl_eq : softmaxPlConst wMdpP wMdpC wγ₀ wγ₁ wτ wUnifRho (θSeq n ω) =
        8 * Finset.univ.inf' Finset.univ_nonempty
          (fun sa : Fin 2 × Fin 2 ↦ (softmaxPolicy (θSeq n ω) sa.1 sa.2).toReal ^ 2) := by
      rw [softmaxPlConst_def]
      have hρ_inf : Finset.univ.inf' Finset.univ_nonempty
          (fun s : Fin 2 ↦ (wUnifRho s).toReal) = 1 / 2 := by
        simp_rw [wUnifRho_toReal]; exact Finset.inf'_const Finset.univ_nonempty (1 / 2 : ℝ)
      have hvis : mdpVisitationRatioSup wMdpP wγ₀ wγ₁ wUnifRho (softmaxPolicy wθStar) = 1 := by
        rw [mdpVisitationRatioSup_def]
        have heq : (fun s : Fin 2 ↦ mdpStateVisitation wMdpP wγ₀ wγ₁ wUnifRho
            (softmaxPolicy wθStar) s / (wUnifRho s).toReal) = fun _ ↦ (1 : ℝ) := by
          ext s; rw [mdpStateVisitation_def, wMdp_stateOccupancy, wUnifRho_toReal]; norm_num
        rw [heq]; exact Finset.sup'_const Finset.univ_nonempty (1 : ℝ)
      rw [← wθStar, hρ_inf, hvis, show (Fintype.card (Fin 2) : ℝ) = 2 by norm_num]; ring
    have hinf_sq : (43 / 93 : ℝ) ^ 2 ≤ Finset.univ.inf' Finset.univ_nonempty
        (fun sa : Fin 2 × Fin 2 ↦ (softmaxPolicy (θSeq n ω) sa.1 sa.2).toReal ^ 2) :=
      Finset.le_inf' _ _ fun sa _ ↦ pow_le_pow_left₀ (by norm_num) (hp_ge sa) 2
    rw [hpl_eq]; linarith
  exact (by norm_num : (1 - (1 / 2 : ℝ) / 6 : ℝ) ≤ 11 / 12).trans
    (hgood.trans (measureReal_mono hsub (measure_ne_top wRadMeasure _)))

end WitnessMartingale

/-! ### Joint End-to-End Main-Theorem Witness on `Fin 2 × Fin 2` -/

section MainWitness

/-- **End-to-end joint witness (`arXiv:2311.07411v3`)**: Exhibits a concrete non-degenerate
two-state, two-action discounted MDP with distinct action costs (`c(s, 0) = 0 ≠ 1 = c(s, 1)`),
non-zero optimal softmax logits (`θ₀ ≠ 0`), nontrivial Rademacher gradient noise
(`¬ Z 0 =ᵐ[Q] 0`), and explicit hyperparameters
(`γ = 1/2 ∈ (0, 1), τ = 32, L₁ = 66, μ = 3/2, η = 2, t₀ = 205, σ = 1/1000, Δ = 1, ε = 1/2`)
jointly satisfying every hypothesis and conclusion of Assumptions 1–4, Lemma 1, Lemma 2, Lemma 3,
Theorem 1, Theorem 2, Theorem 3, and Corollary 1 (`p = 2` escort specialization), with strictly
positive exponential decay rates on concrete closed Borel sets avoiding `θ₀` and
`escortFromLogits 2 θ₀`. -/
theorem exists_fin_two_spg_ldp_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (Q : @Measure Ω mΩ)
      (P : Fin 2 → Fin 2 → PMF (Fin 2)) (c : Fin 2 → Fin 2 → ℝ) (ρ : PMF (Fin 2))
      (θ₁ : Ω → EuclideanSpace ℝ (Fin 2 × Fin 2))
      (Z : ℕ → Ω → EuclideanSpace ℝ (Fin 2 × Fin 2))
      (κ : Kernel (EuclideanSpace ℝ (Fin 2 × Fin 2)) (EuclideanSpace ℝ (Fin 2 × Fin 2))),
      let _ := mΩ
      let γ : ℝ := 1 / 2; let τ : ℝ := 32
      let hγ₀ : 0 ≤ γ := by norm_num
      let hγ₁ : γ < 1 := by norm_num
      let hτ : 0 < τ := by norm_num
      let Δ : ℝ := 1; let σ : ℝ := 1 / 1000; let η : ℝ := 2; let t₀ : ℝ := 205
      let L₁ : ℝ := 66; let L_Λ : ℝ := 0; let μ : ℝ := 3 / 2; let ε : ℝ := 1 / 2
      let ηSeq := spgStepSize η t₀
      let θ₀ := softmaxOptLogits P c hγ₀ hγ₁ hτ
      let E_μ := plGlobalEvent P c hγ₀ hγ₁ hτ ρ ηSeq θ₁ Z μ
      let ΔSeq := rowCenteredSpgResidual P c hγ₀ hγ₁ hτ ρ η t₀ θ₁ Z
      let θProjSeq : ℕ → Ω → EuclideanSpace ℝ (Fin 2 × Fin 2) :=
        fun n ω ↦ rowCenterLogits (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z n ω)
      let ωStar := escortFromLogits 2 θ₀
      let fEsc := escortParamFromResidual 2 θ₀
      let ωSeq : ℕ → Ω → EuclideanSpace ℝ (Fin 2 × Fin 2) :=
        fun t ω ↦ escortFromLogits 2 (θProjSeq t ω)
      let Θ : Set (EuclideanSpace ℝ (Fin 2 × Fin 2)) := {θ | 1 / 64 ≤ ‖θ - θ₀‖}
      let Ωset : Set (EuclideanSpace ℝ (Fin 2 × Fin 2)) := {w | 1 / 64 ≤ ‖w - ωStar‖}
      ∃ (hρ : ∀ s : Fin 2, 0 < (ρ s).toReal) (hμ_pos : 0 < μ),
        let Ψ := limitingLMGF P c hγ₀ hγ₁ hτ ρ hρ hμ_pos κ σ η t₀ L₁ L_Λ Δ θ₀
        let I := limitingRateFn P c hγ₀ hγ₁ hτ ρ hρ hμ_pos κ σ η t₀ L₁ L_Λ Δ θ₀
        let I' := contractedRate fEsc I
        IsProbabilityMeasure Q ∧
        0 < γ ∧ γ < 1 ∧
        (∃ s a₁ a₂, c s a₁ ≠ c s a₂) ∧
        θ₀ ≠ 0 ∧ ωStar ≠ 0 ∧ ¬ Z 0 =ᵐ[Q] 0 ∧
        IsWarmStart P c τ hγ₀ hγ₁ ρ Δ θ₁ ∧
        IsMarkovZeroMeanNoise Q (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z) θ₁ Z κ ∧
        IsSubGaussianNoise κ σ ∧
        IsLipschitzCondLMGF κ L_Λ ∧
        (∀ lam θ, condLMGF κ lam (rowCenterLogits θ) = condLMGF κ lam θ) ∧
        LipschitzWith ⟨L₁, by norm_num⟩ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ) ∧
        (∀ θ : EuclideanSpace ℝ (Fin 2 × Fin 2),
          softmaxPlConst P c hγ₀ hγ₁ hτ ρ θ *
            (mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ) ρ -
              mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ₀) ρ) ≤
            ‖softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ‖ ^ 2) ∧
        1 - ε / 6 ≤ Q.real E_μ ∧
        (∀ n : ℕ, ηSeq n ≤ η / ((n : ℝ) + 1 + √(3 * σ ^ 2 / (2 * ε * Δ)))) ∧
        (∀ n : ℕ, ∀ {δ : ℝ}, 0 ≤ δ →
          Q.real (plPrefixEvent P c hγ₀ hγ₁ hτ ρ ηSeq θ₁ Z μ n ∩
            {ω | δ ≤ mdpRegCostValue P c τ hγ₀ hγ₁
              (softmaxPolicy (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z n ω)) ρ -
              mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ₀) ρ}) ≤
            Real.exp (1 - ((n : ℝ) + 1 + t₀) * δ /
              limitingK (S := Fin 2) (A := Fin 2) σ η t₀ L₁ μ Δ)) ∧
        (∀ i : Fin (Module.finrank ℝ (rowCenterSubmodule (Fin 2) (Fin 2))),
          1 < η * rowCenterHessianEigenvalues P c hγ₀ hγ₁ hτ ρ i) ∧
        (∀ lam, 0 ≤ Ψ lam) ∧ Ψ 0 = 0 ∧
        (∃ C > 0, ∀ lam, ‖lam‖ ≤ 1 → Ψ lam ≤ C * ‖lam‖ ^ 2) ∧
        (∀ lam, limsup (fun t : ℕ ↦ (t : ℝ)⁻¹ *
          Real.log (∫ ω, Real.exp ⟪(t : ℝ) • lam, ΔSeq t ω⟫_ℝ ∂(Q[|E_μ]))) atTop ≤ Ψ lam) ∧
        IsGoodRateFunction I ∧ (∀ x, I x = 0 ↔ x = 0) ∧
        IsExponentiallyTight atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
          (fun n ↦ (Q[|E_μ]).map (ΔSeq (n + 1))) ∧
        IsClosed Θ ∧ θ₀ ∉ closure Θ ∧ 0 < sInf (I '' {θ' | θ' + θ₀ ∈ closure Θ}) ∧
        limsup (fun t : ℕ ↦
          (((t : ℝ≥0))⁻¹ : EReal) * ENNReal.log (((Q[|E_μ]).map (θProjSeq t)) Θ)) atTop ≤
          -(↑(sInf (I '' {θ' | θ' + θ₀ ∈ closure Θ})) : EReal) ∧
        IsGoodRateFunction I' ∧ (∀ w, I' w = 0 ↔ w = 0) ∧
        IsClosed Ωset ∧ ωStar ∉ closure Ωset ∧
        0 < sInf (I' '' {ω' | ω' + ωStar ∈ closure Ωset}) ∧
        (∀ t ω, softmaxPolicy (escortLogits 2 (ωSeq t ω)) =
          softmaxPolicy (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z t ω)) ∧
        limsup (fun t : ℕ ↦
          (((t : ℝ≥0))⁻¹ : EReal) * ENNReal.log (((Q[|E_μ]).map (ωSeq t)) Ωset)) atTop ≤
          -(↑(sInf (I' '' {ω' | ω' + ωStar ∈ closure Ωset})) : EReal) := by
  let E := EuclideanSpace ℝ (Fin 2 × Fin 2)
  have hWarm := wRad_isWarmStart
  have hZM := wRad_isMarkovZeroMeanNoise
  obtain ⟨hSG, hCLMGF, hZne⟩ := wRad_isSubGaussianNoise
  have hLip : LipschitzWith ⟨(66 : ℝ), by norm_num⟩
      (softmaxRegGrad wMdpP wMdpC 32 wγ₀ wγ₁ wUnifRho) :=
    wMdp_lipschitzWith_grad
  have hCM_sq : √(Fintype.card (Fin 2 × Fin 2) : ℝ) = 2 := by
    rw [show (Fintype.card (Fin 2 × Fin 2) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have ht₀_pl : let C_M := (2 * (1 / 1000 : ℝ) * √(Fintype.card (Fin 2 × Fin 2) : ℝ)) ^ 2
      let B₀ := (2 * (2 : ℝ) ^ 2 * 66 * C_M)⁻¹
      let C₀ := 2 * 66 * (1 / 1000 : ℝ) ^ 2
      (1 / 1000 : ℝ) ^ 2 / C_M < (3 / 2 : ℝ) * 2 - 1 ∧
      (3 / 2 : ℝ) * 2 ^ 2 * 66 / (((3 / 2 : ℝ) * 2 - 1) - B₀ * C₀ * 2 ^ 2) - 1 ≤ 205 ∧
      (66 : ℝ) * 2 - 2 ≤ 205 := by
    dsimp only; rw [hCM_sq]; norm_num
  have ht₀_sched : √(3 * (1 / 1000 : ℝ) ^ 2 / (2 * (1 / 2) * 1)) - 1 ≤ (205 : ℝ) := by
    have hlt : √(3 * (1 / 1000 : ℝ) ^ 2 / (2 * (1 / 2) * 1)) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hE_prob := wProb_plFloor_ge
  have hE_pos : 0 < wRadMeasure.real
      (plGlobalEvent wMdpP wMdpC wγ₀ wγ₁ wτ wUnifRho wηSeq wθ₁ wZ (3 / 2)) := by
    linarith
  have hκ_shift : (0 : ℝ) = 0 ∨ ∀ v θ, condLMGF wκ v (rowCenterLogits θ) = condLMGF wκ v θ :=
    Or.inr fun _ _ ↦ by simp [condLMGF_def, wκ]
  have hK_B₀ : 2 * (2 : ℝ) ^ 2 * 66 *
      (2 * (1 / 1000 : ℝ) * √(Fintype.card (Fin 2 × Fin 2) : ℝ)) ^ 2 ≤
      limitingK (S := Fin 2) (A := Fin 2) (1 / 1000) 2 205 66 (3 / 2) 1 := by
    rw [limitingK_def]; exact le_max_left _ _
  have hK_init : ∀ ω : WRadOmega, (205 + 1) *
      (mdpRegCostValue wMdpP wMdpC 32 wγ₀ wγ₁ (softmaxPolicy (wθ₁ ω)) wUnifRho -
        mdpRegCostValue wMdpP wMdpC 32 wγ₀ wγ₁ (softmaxPolicy wθStar) wUnifRho) ≤
      limitingK (S := Fin 2) (A := Fin 2) (1 / 1000) 2 205 66 (3 / 2) 1 := fun _ ↦ by
    rw [wθ₁, sub_self, mul_zero, limitingK_def]; positivity
  have hK_unif : let C_M := (2 * (1 / 1000 : ℝ) * √(Fintype.card (Fin 2 × Fin 2) : ℝ)) ^ 2
      let B₀ := (2 * (2 : ℝ) ^ 2 * 66 * C_M)⁻¹
      let C₀ := 2 * 66 * (1 / 1000 : ℝ) ^ 2
      (2 * (2 : ℝ) ^ 2 * 66 * C_M) /
        (((3 / 2 : ℝ) * 2 - 1) - B₀ * C₀ * 2 ^ 2 - (3 / 2 : ℝ) * 2 ^ 2 * 66 / (205 + 2)) ≤
      limitingK (S := Fin 2) (A := Fin 2) (1 / 1000) 2 205 66 (3 / 2) 1 := by
    rw [limitingK_def]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hθ₀_ne : wθStar ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun v : E ↦ v (0, 0)) h
    rw [(wMdp_optLogits_apply 0).1] at h0; simp at h0
  have hωStar_ne : escortFromLogits 2 wθStar ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun v : E ↦ v (0, 0)) h
    have hpos := escortFromLogits_ne_zero 2 wθStar 0 0
    simp only [PiLp.zero_apply] at h0; exact hpos h0
  have hsched := (exists_pos_softmaxPlConst_spgIterate_prob_ge_of_sched wMdpP wMdpC wγ₀ wγ₁ wτ
    wUnifRho hWarm (by norm_num) (by norm_num) ht₀_sched hZM hSG).1
  obtain ⟨hμ_pos, _, heig, _, _, _, hΨ_nn, hΨ_zero, hΨ_quad, hΨ_sup, _⟩ :=
    limitingLMGF_upper_bound wMdpP wMdpC wγ₀ wγ₁ wτ wUnifRho hWarm hZM hSG (by norm_num) hLip
      hCLMGF hκ_shift (by norm_num) ht₀_pl hE_pos
  obtain ⟨_, _, _, hI_good, hI_zero, htight, hborel⟩ :=
    spg_highProb_ldp_upper_bound wMdpP wMdpC wγ₀ wγ₁ wτ wUnifRho hWarm hZM hSG (by norm_num) hLip
      hCLMGF hκ_shift (by norm_num) (by norm_num) (by norm_num) ht₀_pl hE_prob
  obtain ⟨_, _, _, _, hpol, _, hI'_good, hI'_zero, hΩ_ldp⟩ :=
    spg_escort_contraction_ldp_upper_bound (p := 2) wMdpP wMdpC wγ₀ wγ₁ wτ wUnifRho hWarm hZM hSG
      (by norm_num) hLip hCLMGF hκ_shift (by norm_num) (by norm_num) ht₀_pl hE_pos
  let Θ : Set E := {θ | 1 / 64 ≤ ‖θ - wθStar‖}
  have hΘ_closed : IsClosed Θ :=
    isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
  have hθ₀_not : wθStar ∉ closure Θ := by
    rw [hΘ_closed.closure_eq]
    change ¬ (1 / 64 ≤ ‖wθStar - wθStar‖)
    rw [sub_self, norm_zero]; norm_num
  obtain ⟨_, hΘ_t, hΘ_pos⟩ := hborel Θ hΘ_closed.measurableSet
  let ωStar := escortFromLogits 2 wθStar
  let Ωset : Set E := {w | 1 / 64 ≤ ‖w - ωStar‖}
  have hΩ_closed : IsClosed Ωset :=
    isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
  have hωStar_not : ωStar ∉ closure Ωset := by
    rw [hΩ_closed.closure_eq]
    change ¬ (1 / 64 ≤ ‖ωStar - ωStar‖)
    rw [sub_self, norm_zero]; norm_num
  obtain ⟨hΩ_t, hΩ_pos⟩ := hΩ_ldp Ωset hΩ_closed.measurableSet
  refine ⟨WRadOmega, inferInstance, wRadMeasure, wMdpP, wMdpC, wUnifRho, wθ₁, wZ, wκ,
    wUnifRho_pos, hμ_pos, inferInstance, by norm_num, by norm_num, ⟨0, 0, 1, by simp [wMdpC]⟩,
    hθ₀_ne, hωStar_ne, hZne, hWarm, hZM, hSG, hCLMGF, fun _ _ ↦ by simp [condLMGF_def, wκ], hLip,
    fun θ ↦ softmaxPlConst_pl_ineq_of_warmStart wMdpP wMdpC wγ₀ wγ₁ wτ wUnifRho hWarm
      (softmaxOptLogits_mem_optimalParamSet _ _ _ _ _ _) θ,
    hE_prob, hsched, fun n {δ} hδ ↦ exp_subopt_upper_bound_prefix wMdpP wMdpC wγ₀ wγ₁ wτ
      wUnifRho hWarm (softmaxOptLogits_mem_optimalParamSet _ _ _ _ _ _) hZM hSG (by norm_num)
      hLip (by norm_num) ht₀_pl hK_B₀ hK_init hK_unif n hδ,
    heig, hΨ_nn, hΨ_zero, hΨ_quad, hΨ_sup, hI_good, hI_zero, htight, hΘ_closed, hθ₀_not,
    hΘ_pos hθ₀_not, hΘ_t, hI'_good, hI'_zero, hΩ_closed, hωStar_not, hΩ_pos hωStar_not, hpol, hΩ_t⟩

end MainWitness

end Papers.arxiv_2311_07411

end
end
