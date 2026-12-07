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

public import PaperLib.Probability.Decision.MarkovDecisionProcess.SoftmaxPolicyGradient
public import PaperLib.Probability.Decision.MarkovDecisionProcess.SoftmaxPolyakLojasiewicz
public import Papers.arxiv_2311_07411.Defs
public import TauCeti.Probability.LargeDeviations.Basic

import PaperLib.Probability.LargeDeviations.Basic
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Martingale.MaximalInequality.L2
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Formalization Notes and Counterexamples for `arXiv:2311.07411v3`

This module formalizes genuine-carrier counterexamples on `Fin 2 × Fin 2` for the four
mathematical errata in Jongeneel, Kuhn, and Li, *A Large Deviations Perspective on Policy Gradient
Algorithms* (`arXiv:2311.07411v3`, `mainVDec9.tex`), under
standard Lean axioms:

1. `Papers.arxiv_2311_07411.erratum_1_plus_entropy_no_softmax_min`: Section 2 (`L150`) writes
   $V^\pi(\rho) + \tau \mathbb{H}(\rho, \pi)$ while minimizing cost, leaving no softmax minimizer.
2. `Papers.arxiv_2311_07411.erratum_2_pl_missing_horizon_factor`: Lemma 2 (`L236`) omits the
   effective-horizon factor $(1 - \gamma)$ in the Polyak–Łojasiewicz modulus $\mu(\theta)$.
3. `Papers.arxiv_2311_07411.erratum_3_lemma3_missing_mu_in_t0`: Lemma 3 (`L307`) omits $\mu$ in
   the numerator of the first $t_0$ lower bound, permitting $a_1 + B_0 C_0 b_1^2 > 1$ and negative
   denominator $1 - (a_1 + B_0 C_0 b_1^2) < 0$ in the exponential-tail scale `K`.
4. `Papers.arxiv_2311_07411.erratum_4_hessian_not_pos_def_fin_two` and
   `Papers.arxiv_2311_07411.erratum_4_unprojected_ldp_false_fin_two` (with the shift-invariance
   counterexample `erratum_4_projected_requires_shift_invariance_fin_two` in `ErrataShift.lean`):
   Theorems 1 and 2 (`L460–608`) assume strict positive-definiteness of $H(\theta^\star)$,
   unprojected convergence, and omission of conditional-LMGF shift invariance when $L_\Lambda > 0$.

## Source correspondence

- `mainVDec9.tex`: lines 150, 236, 307, and 460–608.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2311_07411

/-! ### Shared Finite-MDP and Scaled Rademacher Process Helpers -/

section SharedHelpers

private def unifFinTwoPMF : PMF (Fin 2) :=
  PMF.ofFintype (fun _ : Fin 2 ↦ (2 : ℝ≥0∞)⁻¹)
    (by rw [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two])

private lemma unifFinTwoPMF_toReal (s : Fin 2) : (unifFinTwoPMF s).toReal = 1 / 2 := by
  simp [unifFinTwoPMF]

private lemma unifFinTwoPMF_pos (s : Fin 2) : 0 < (unifFinTwoPMF s).toReal := by
  rw [unifFinTwoPMF_toReal]; norm_num

private abbrev radSpace : Type := ℕ → (Fin 2 × Fin 2 → Bool)

private def radOmegaMeasure : Measure radSpace :=
  Measure.infinitePi (fun _ : ℕ ↦ rademacherProductMeasure (Fin 2 × Fin 2))

private lemma radOmegaMeasure_def :
    radOmegaMeasure =
      Measure.infinitePi (fun _ : ℕ ↦ rademacherProductMeasure (Fin 2 × Fin 2)) := rfl

private instance instIsProbabilityMeasureRadOmega : IsProbabilityMeasure radOmegaMeasure := by
  rw [radOmegaMeasure_def]; infer_instance

private def scaledRadVec (α : ℝ) (b : Fin 2 × Fin 2 → Bool) :
    EuclideanSpace ℝ (Fin 2 × Fin 2) :=
  α • rademacherEuclideanVec (Fin 2 × Fin 2) b

private lemma measurable_scaledRadVec (α : ℝ) : Measurable (scaledRadVec α) := by
  have hmRad : Measurable (rademacherEuclideanVec (Fin 2 × Fin 2)) := by
    rw [rademacherEuclideanVec_def]
    exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦
      (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
        (measurable_pi_apply j))
  exact (measurable_const_smul α).comp hmRad

private lemma scaledRad_spg_hypotheses
    (P : Fin 2 → Fin 2 → PMF (Fin 2)) (c : Fin 2 → Fin 2 → ℝ) {γ τ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF (Fin 2))
    (hρ : ∀ s : Fin 2, 0 < (ρ s).toReal)
    {α σ : ℝ} (hσ : 0 < σ) (hασ : |α| ≤ σ) (hα : α ≠ 0) :
    let E := EuclideanSpace ℝ (Fin 2 × Fin 2)
    let θStar := softmaxOptLogits P c hγ₀ hγ₁ hτ
    let θ₁ : radSpace → E := fun _ ↦ θStar
    let Z : ℕ → radSpace → E := fun n ω ↦ scaledRadVec α (ω n)
    let κ : Kernel E E := Kernel.const E ((rademacherProductMeasure (Fin 2 × Fin 2)).map
      (scaledRadVec α))
    IsWarmStart P c τ hγ₀ hγ₁ ρ 1 θ₁ ∧
    (∀ ηSeq : ℕ → ℝ, IsMarkovZeroMeanNoise radOmegaMeasure
      (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z) θ₁ Z κ) ∧
    IsSubGaussianNoise κ σ ∧ IsLipschitzCondLMGF κ 0 ∧ ¬ Z 0 =ᵐ[radOmegaMeasure] 0 := by
  let J := Fin 2 × Fin 2; let E := EuclideanSpace ℝ J
  let μRad : Measure (J → Bool) := rademacherProductMeasure J
  let θStar := softmaxOptLogits P c hγ₀ hγ₁ hτ
  let θ₁ : radSpace → E := fun _ ↦ θStar
  let Z : ℕ → radSpace → E := fun n ω ↦ scaledRadVec α (ω n)
  let νRad : Measure E := μRad.map (scaledRadVec α)
  let κ : Kernel E E := Kernel.const E νRad
  have hmS : Measurable (scaledRadVec α) := measurable_scaledRadVec α
  have _ : IsProbabilityMeasure νRad :=
    (Measure.isProbabilityMeasure_map_iff hmS.aemeasurable).mpr inferInstance
  have hsg0 := isSubgaussianVec_rademacherEuclideanVec J
  have hsg : IsSubgaussianVec (scaledRadVec α) (‖α‖₊ ^ 2 * 1) μRad := hsg0.const_smul α
  have hZ_meas : ∀ n : ℕ, Measurable (Z n) := fun n ↦ hmS.comp (measurable_pi_apply n)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [isWarmStart_iff]
    refine ⟨hρ, zero_lt_one, θStar, softmaxOptLogits_mem_optimalParamSet P c hγ₀ hγ₁ hτ ρ, ?_⟩
    intro _
    rw [sub_self, norm_zero]
    exact zero_le_one
  · intro ηSeq
    rw [isMarkovZeroMeanNoise_iff]
    refine ⟨inferInstance, measurable_const, hZ_meas, ?_, ?_⟩
    · intro n φ hφ
      have hiid : iIndepFun Z radOmegaMeasure := iIndepFun_infinitePi (P := fun _ : ℕ ↦ μRad)
        (X := fun _ (b : J → Bool) ↦ scaledRadVec α b) (fun _ ↦ hmS)
      have hfin_indep := hiid.indepFun_finset (Finset.range n) {n}
        (Finset.disjoint_singleton_right.mpr (by simp)) hZ_meas
      have hmL : Measurable (fun f : Finset.range n → E ↦
          (θStar, fun (i : Fin n) ↦ f ⟨i.1, Finset.mem_range.mpr i.isLt⟩)) :=
        measurable_const.prodMk (measurable_pi_iff.mpr fun (i : Fin n) ↦
          measurable_pi_apply (⟨i.1, Finset.mem_range.mpr i.isLt⟩ : Finset.range n))
      have hmR : Measurable (fun g : ({n} : Finset ℕ) → E ↦ g ⟨n, Finset.mem_singleton_self n⟩) :=
        measurable_pi_apply (⟨n, Finset.mem_singleton_self n⟩ : ({n} : Finset ℕ))
      have hindep : IndepFun (spgHistory θ₁ Z n) (Z n) radOmegaMeasure := by
        rw [spgHistory_def]
        exact hfin_indep.comp hmL hmR
      have hH_meas := measurable_spgHistory (θ₁ := θ₁) measurable_const hZ_meas n
      have hmapZ : radOmegaMeasure.map (Z n) = νRad := by
        have heval := (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ μRad) n).map_eq
        change radOmegaMeasure.map (scaledRadVec α ∘ Function.eval n) = μRad.map (scaledRadVec α)
        rw [radOmegaMeasure_def, ← Measure.map_map hmS (measurable_pi_apply n), heval]
      have hprod := (indepFun_iff_map_prod_eq_prod_map_map hH_meas.aemeasurable
        (hZ_meas n).aemeasurable).mp hindep
      rw [hmapZ] at hprod
      calc ∫⁻ ω, φ (spgHistory θ₁ Z n ω, Z n ω) ∂radOmegaMeasure
        _ = ∫⁻ p, φ p ∂(radOmegaMeasure.map (fun ω ↦ (spgHistory θ₁ Z n ω, Z n ω))) :=
            (lintegral_map hφ (hH_meas.prodMk (hZ_meas n))).symm
        _ = ∫⁻ p, φ p ∂((radOmegaMeasure.map (spgHistory θ₁ Z n)).prod νRad) := by rw [hprod]
        _ = ∫⁻ h, (∫⁻ z, φ (h, z) ∂νRad) ∂(radOmegaMeasure.map (spgHistory θ₁ Z n)) :=
            lintegral_prod φ hφ.aemeasurable
        _ = ∫⁻ ω, (∫⁻ z, φ (spgHistory θ₁ Z n ω, z) ∂νRad) ∂radOmegaMeasure :=
            lintegral_map hφ.lintegral_prod_right' hH_meas
        _ = ∫⁻ ω, (∫⁻ z, φ (spgHistory θ₁ Z n ω, z)
              ∂(κ (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z n ω))) ∂radOmegaMeasure := rfl
    · intro _θ
      have hint_id : Integrable (fun z : E ↦ z) νRad :=
        (integrable_map_measure aestronglyMeasurable_id hmS.aemeasurable).mpr
          (Integrable.of_bound hmS.aestronglyMeasurable (|α| * √(Fintype.card J))
            (Filter.Eventually.of_forall fun b ↦ by
              simp only [Function.comp_apply, id_eq, scaledRadVec, norm_smul, Real.norm_eq_abs,
                norm_rademacherEuclideanVec, J]
              exact le_rfl))
      refine ⟨hint_id, ?_⟩
      let mVec : E := ∫ z, z ∂νRad
      have hm0 : ⟪mVec, mVec⟫_ℝ = 0 := by
        dsimp only [mVec]; rw [← integral_inner hint_id mVec, integral_map hmS.aemeasurable
          (continuous_const.inner continuous_id).aestronglyMeasurable]
        exact (hsg.hasSubgaussianMGF_inner mVec).integral_eq_zero
      exact inner_self_eq_zero.mp hm0
  · have hint_z : ∀ lam : E, Integrable (fun z ↦ Real.exp ⟪lam, z⟫_ℝ) νRad := fun lam ↦ by
      have hb := (hsg.hasSubgaussianMGF_inner lam).integrable_exp_mul 1
      simp only [one_mul] at hb
      exact (integrable_map_measure
        (Real.continuous_exp.comp (continuous_const.inner continuous_id)).aestronglyMeasurable
        hmS.aemeasurable).mpr hb
    rw [isSubGaussianNoise_iff]
    refine ⟨hσ, fun lam _ ↦ hint_z lam, fun lam _θ ↦ ?_⟩
    rw [condLMGF_def]
    have hpos : 0 < ∫ z, Real.exp ⟪lam, z⟫_ℝ ∂νRad := by
      rw [integral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) (hint_z lam)]
      have hsupp : Function.support (fun z : E ↦ Real.exp ⟪lam, z⟫_ℝ) = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun _ ↦ (Real.exp_pos _).ne'
      rw [hsupp, pos_iff_ne_zero]
      exact Measure.measure_univ_ne_zero.mpr (IsProbabilityMeasure.ne_zero νRad)
    refine (Real.log_le_iff_le_exp hpos).mpr ?_
    change ∫ z, Real.exp ⟪lam, z⟫_ℝ ∂(μRad.map (scaledRadVec α)) ≤
      Real.exp ((1 / 2 : ℝ) * σ ^ 2 * ‖lam‖ ^ 2)
    have hexp_asm : AEStronglyMeasurable (fun z : E ↦ Real.exp ⟪lam, z⟫_ℝ) νRad :=
      (Real.continuous_exp.comp (continuous_const.inner continuous_id)).aestronglyMeasurable
    rw [integral_map hmS.aemeasurable hexp_asm]
    have hmgf : ∫ b, Real.exp (1 * ⟪lam, scaledRadVec α b⟫_ℝ) ∂μRad ≤
        Real.exp (((‖lam‖₊ ^ 2 * (‖α‖₊ ^ 2 * 1) : ℝ≥0) : ℝ) * 1 ^ 2 / 2) :=
      (hsg.hasSubgaussianMGF_inner lam).mgf_le 1
    simp only [one_mul, one_pow, mul_one, NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm,
      Real.norm_eq_abs] at hmgf
    have hα_sq : |α| ^ 2 ≤ σ ^ 2 :=
      sq_le_sq.mpr (by rw [abs_abs, abs_of_pos hσ]; exact hασ)
    have hle : ‖lam‖ ^ 2 * |α| ^ 2 / 2 ≤ 1 / 2 * σ ^ 2 * ‖lam‖ ^ 2 := by
      nlinarith [sq_nonneg ‖lam‖]
    exact hmgf.trans (Real.exp_le_exp.mpr hle)
  · rw [isLipschitzCondLMGF_iff]
    refine ⟨le_rfl, fun lam θ₁' θ₂' ↦ ?_⟩
    rw [condLMGF_def, condLMGF_def]
    change |Real.log (∫ z, Real.exp ⟪lam, z⟫_ℝ ∂νRad) -
      Real.log (∫ z, Real.exp ⟪lam, z⟫_ℝ ∂νRad)| ≤ _
    simp
  · intro hae
    have hfalse : ∀ᵐ _ω ∂radOmegaMeasure, False := by
      filter_upwards [hae] with ω hω
      rw [Pi.zero_apply] at hω
      have h0 : ‖Z 0 ω‖ = 0 := by dsimp only [Z]; rw [hω, norm_zero]
      dsimp only [Z, scaledRadVec] at h0
      rw [norm_smul, Real.norm_eq_abs, norm_rademacherEuclideanVec,
        show (Fintype.card J : ℝ) = 2 ^ 2 by norm_num [J],
        Real.sqrt_sq (by norm_num)] at h0
      have hpos : 0 < |α| * 2 := mul_pos (abs_pos.mpr hα) (by norm_num)
      linarith
    rw [ae_iff] at hfalse; simp at hfalse

end SharedHelpers

/-! ### Erratum 1: Plus-Entropy Regularization Sign in Section 2 -/

section Erratum1

/-- **Erratum 1 (`mainVDec9.tex`, line 150).**
In the cost-minimization setup of Section 2, the un-repaired objective
$V^\pi_+(\rho) = V^\pi(\rho) + \tau\,\mathbb{H}(\rho, \pi)$ penalizes entropy rather than
rewarding exploration: for zero costs on `Fin 2 × Fin 2` with $\tau = 1$, every deterministic
policy achieves $V^{\pi_0}_+(\rho) = 0$ whereas every softmax policy assigns strictly positive
probability to all actions and therefore satisfies $0 < V^{\pi_\theta}_+(\rho)$. Consequently,
no softmax parameter minimizes $V^\pi_+(\rho)$. -/
theorem erratum_1_plus_entropy_no_softmax_min :
    ∃ (P : Fin 2 → Fin 2 → PMF (Fin 2)) (c : Fin 2 → Fin 2 → ℝ) (ρ : PMF (Fin 2)),
      (∀ s : Fin 2, 0 < (ρ s).toReal) ∧
      let γ : ℝ := 1 / 2
      let τ : ℝ := 1
      let hγ₀ : 0 ≤ γ := by norm_num
      let hγ₁ : γ < 1 := by norm_num
      let Vplus : (Fin 2 → PMF (Fin 2)) → ℝ := fun π ↦
        mdpCostValue P c hγ₀ hγ₁ π ρ + τ * mdpDiscountedEntropy P hγ₀ hγ₁ π ρ
      (0 : ℝ) < τ ∧
      ¬ ∃ θStar : EuclideanSpace ℝ (Fin 2 × Fin 2),
        ∀ π : Fin 2 → PMF (Fin 2), Vplus (softmaxPolicy θStar) ≤ Vplus π := by
  let P : Fin 2 → Fin 2 → PMF (Fin 2) := fun _ _ ↦ PMF.pure 0
  let c : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
  have hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  refine ⟨P, c, unifFinTwoPMF, unifFinTwoPMF_pos, by norm_num, ?_⟩
  intro ⟨θStar, hmin⟩
  let π₀ : Fin 2 → PMF (Fin 2) := fun _ ↦ PMF.pure 0
  have hcost : ∀ π : Fin 2 → PMF (Fin 2), mdpCostValue P c hγ₀ hγ₁ π unifFinTwoPMF = 0 := by
    intro π
    have hv : randPolicyValue P c hγ₀ hγ₁ π = 0 := by
      symm; refine randPolicyValue_unique P c hγ₀ hγ₁ π ?_
      ext s; simp [randPolicyBellmanOp_apply, bellmanActionVal_def, c]
    rw [mdpCostValue_def, hv]; simp
  have hent_det : ∀ s : Fin 2, mdpStateEntropy π₀ s = 0 := fun s ↦ by
    rw [mdpStateEntropy_def, Fin.sum_univ_two]
    simp [π₀, Real.negMulLog_one, Real.negMulLog_zero]
  have hdisc_det : mdpDiscountedEntropy P hγ₀ hγ₁ π₀ unifFinTwoPMF = 0 := by
    have hv : randPolicyValue P (fun s' _ ↦ mdpStateEntropy π₀ s') hγ₀ hγ₁ π₀ = 0 := by
      symm; refine randPolicyValue_unique P _ hγ₀ hγ₁ π₀ ?_
      ext s; simp [randPolicyBellmanOp_apply, bellmanActionVal_def, hent_det]
    rw [mdpDiscountedEntropy_def, hv]; simp
  have hVplus_det : mdpCostValue P c hγ₀ hγ₁ π₀ unifFinTwoPMF +
      1 * mdpDiscountedEntropy P hγ₀ hγ₁ π₀ unifFinTwoPMF = 0 := by
    rw [hcost π₀, hdisc_det]; ring
  let πS := softmaxPolicy θStar
  have hp0_pos : 0 < (πS 0 0).toReal := softmaxPolicy_pos θStar 0 0
  have hp1_pos : 0 < (πS 0 1).toReal := softmaxPolicy_pos θStar 0 1
  have hsum_p : (πS 0 0).toReal + (πS 0 1).toReal = 1 := by
    simpa only [Fin.sum_univ_two] using PMF.sum_toReal_eq_one (πS 0)
  have hp0_lt : (πS 0 0).toReal < 1 := by linarith
  have hneg_log : Real.log (πS 0 0).toReal < 0 := Real.log_neg hp0_pos hp0_lt
  have hterm0 : 0 < Real.negMulLog (πS 0 0).toReal := by
    rw [Real.negMulLog_def]; nlinarith
  have hterm1 : 0 ≤ Real.negMulLog (πS 0 1).toReal :=
    Real.negMulLog_nonneg hp1_pos.le (softmaxPolicy_toReal_le_one θStar 0 1)
  have hent_pos : 0 < mdpStateEntropy πS 0 := by
    rw [mdpStateEntropy_def, Fin.sum_univ_two]; linarith
  have hle_val : mdpStateEntropy πS ≤
      randPolicyValue P (fun s' _ ↦ mdpStateEntropy πS s') hγ₀ hγ₁ πS := by
    refine le_randPolicyValue_of_le_randPolicyBellmanOp P _ hγ₀ hγ₁ πS fun s ↦ ?_
    rw [randPolicyBellmanOp_apply]
    have hact : ∀ a : Fin 2, mdpStateEntropy πS s ≤
        bellmanActionVal P (fun s' _ ↦ mdpStateEntropy πS s') (1 / 2)
          (mdpStateEntropy πS) s a := fun a ↦ by
      rw [bellmanActionVal_def]
      have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ s' : Fin 2, (P s a s').toReal * mdpStateEntropy πS s' :=
        mul_nonneg hγ₀ (Finset.sum_nonneg fun s' _ ↦
          mul_nonneg ENNReal.toReal_nonneg (mdpStateEntropy_nonneg πS s'))
      linarith
    calc mdpStateEntropy πS s
        = ∑ a : Fin 2, (πS s a).toReal * mdpStateEntropy πS s := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      _ ≤ ∑ a : Fin 2, (πS s a).toReal * bellmanActionVal P
            (fun s' _ ↦ mdpStateEntropy πS s') (1 / 2) (mdpStateEntropy πS) s a :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hact a) ENNReal.toReal_nonneg
  have hdisc_pos : 0 < mdpDiscountedEntropy P hγ₀ hγ₁ πS unifFinTwoPMF := by
    rw [mdpDiscountedEntropy_def, Fin.sum_univ_two, unifFinTwoPMF_toReal, unifFinTwoPMF_toReal]
    have h0 : 0 < randPolicyValue P (fun s' _ ↦ mdpStateEntropy πS s') hγ₀ hγ₁ πS 0 :=
      hent_pos.trans_le (hle_val 0)
    have h1 : 0 ≤ randPolicyValue P (fun s' _ ↦ mdpStateEntropy πS s') hγ₀ hγ₁ πS 1 :=
      (mdpStateEntropy_nonneg πS 1).trans (hle_val 1)
    nlinarith
  have hle := hmin π₀
  dsimp only at hle
  rw [hVplus_det, hcost πS] at hle
  linarith

end Erratum1

/-! ### Erratum 2: Omitted Horizon Factor `(1 - γ)` in Lemma 2 -/

section Erratum2

/-- **Erratum 2 (`mainVDec9.tex`, line 236).**
Lemma 2 states the non-uniform Polyak–Łojasiewicz modulus without the effective-horizon factor
$(1 - \gamma)$. On `Fin 2 × Fin 2` with $\gamma = 99 / 100$ and $\tau = 1$, the un-repaired
modulus `softmaxPlConst / (1 - γ)` strictly violates the PL inequality at $\theta = 0$. -/
theorem erratum_2_pl_missing_horizon_factor :
    ∃ (P : Fin 2 → Fin 2 → PMF (Fin 2)) (c : Fin 2 → Fin 2 → ℝ) (ρ : PMF (Fin 2)),
      (∀ s : Fin 2, 0 < (ρ s).toReal) ∧
      let γ : ℝ := 99 / 100
      let τ : ℝ := 1
      let hγ₀ : 0 ≤ γ := by norm_num
      let hγ₁ : γ < 1 := by norm_num
      let hτ : 0 < τ := by norm_num
      let θStar := softmaxOptLogits P c hγ₀ hγ₁ hτ
      let μPaper : ℝ := 2 * τ * (Fintype.card (Fin 2) : ℝ)⁻¹ *
        Finset.univ.inf' Finset.univ_nonempty (fun s : Fin 2 ↦ (ρ s).toReal) *
        Finset.univ.inf' Finset.univ_nonempty
          (fun sa : Fin 2 × Fin 2 ↦
            (softmaxPolicy (0 : EuclideanSpace ℝ (Fin 2 × Fin 2)) sa.1 sa.2).toReal ^ 2) *
        (mdpVisitationRatioSup P hγ₀ hγ₁ ρ (softmaxPolicy θStar))⁻¹
      θStar ∈ optimalParamSet P c τ hγ₀ hγ₁ ρ ∧
      μPaper = softmaxPlConst P c hγ₀ hγ₁ hτ ρ 0 / (1 - γ) ∧
      ‖softmaxRegGrad P c τ hγ₀ hγ₁ ρ 0‖ ^ 2 <
        μPaper * (mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy 0) ρ -
          mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θStar) ρ) := by
  obtain ⟨P, c, ρ, hρ, hlt⟩ := exists_softmaxPlConst_one_sub_sharp_fin_two
  have hγ₀ : (0 : ℝ) ≤ 99 / 100 := by norm_num
  have hγ₁ : (99 / 100 : ℝ) < 1 := by norm_num
  have hτ : (0 : ℝ) < 1 := by norm_num
  refine ⟨P, c, ρ, hρ, softmaxOptLogits_mem_optimalParamSet P c hγ₀ hγ₁ hτ ρ, ?_, ?_⟩
  · rw [softmaxPlConst_def]
    have h1mγ : (1 : ℝ) - 99 / 100 ≠ 0 := by norm_num
    field_simp [h1mγ]
  · refine hlt.trans_eq ?_
    congr 1; rw [softmaxPlConst_def]
    have h1mγ : (1 : ℝ) - 99 / 100 ≠ 0 := by norm_num
    field_simp [h1mγ]

end Erratum2

/-! ### Erratum 3: Omitted `μ` Factor in Lemma 3's First `t₀` Lower Bound -/

section Erratum3

private def e3Phi (x : ℝ) : ℝ := x * Real.exp x / (1 + Real.exp x) ^ 2

private def e3PhiDeriv (x : ℝ) : ℝ :=
  Real.exp x * (1 + Real.exp x + x * (1 - Real.exp x)) / (1 + Real.exp x) ^ 3

private lemma hasDerivAt_e3Phi (x : ℝ) : HasDerivAt e3Phi (e3PhiDeriv x) x := by
  have hnum : HasDerivAt (fun t : ℝ ↦ t * Real.exp t) (1 * Real.exp x + x * Real.exp x) x :=
    (hasDerivAt_id x).mul (Real.hasDerivAt_exp x)
  have hden0 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp t) (0 + Real.exp x) x :=
    (hasDerivAt_const x (1 : ℝ)).add (Real.hasDerivAt_exp x)
  have hden2 : HasDerivAt (fun t : ℝ ↦ (1 + Real.exp t) ^ 2)
      ((2 : ℕ) * (1 + Real.exp x) ^ (2 - 1) * (0 + Real.exp x)) x :=
    hden0.pow 2
  have hnz : (1 + Real.exp x) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
  refine (hnum.div hden2 hnz).congr_deriv ?_
  have h1 : 1 + Real.exp x ≠ 0 := by positivity
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, one_mul, zero_add, e3PhiDeriv]
  field_simp [h1]; ring

private lemma e3PhiDeriv_neg (x : ℝ) : e3PhiDeriv (-x) = e3PhiDeriv x := by
  simp only [e3PhiDeriv, Real.exp_neg]
  have hexp : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have h1 : 1 + (Real.exp x)⁻¹ ≠ 0 := by positivity
  have h2 : 1 + Real.exp x ≠ 0 := by positivity
  field_simp [hexp, h1, h2]; ring

private lemma lipschitzWith_e3Phi : LipschitzWith 1 e3Phi := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun x ↦ (hasDerivAt_e3Phi x).differentiableAt) fun x ↦ ?_
  rw [(hasDerivAt_e3Phi x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
    NNReal.coe_one]
  suffices hnonneg : ∀ y : ℝ, 0 ≤ y → |e3PhiDeriv y| ≤ 1 by
    rcases le_total 0 x with hx | hx
    · exact hnonneg x hx
    · rw [← e3PhiDeriv_neg x]
      exact hnonneg (-x) (neg_nonneg.mpr hx)
  intro y hy
  have hpos : 0 < 1 + Real.exp y := by positivity
  have hexp_pos : 0 < Real.exp y := Real.exp_pos y
  have hexp_ge : 2 * y ≤ Real.exp y := by
    have h1 : 1 + y / 2 ≤ Real.exp (y / 2) := by linarith [Real.add_one_le_exp (y / 2)]
    have h2 : (1 + y / 2) ^ 2 ≤ (Real.exp (y / 2)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) h1 2
    have hsq : (Real.exp (y / 2)) ^ 2 = Real.exp y := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hquad : 2 * y ≤ (1 + y / 2) ^ 2 := by nlinarith [sq_nonneg (y / 2 - 1)]
    linarith
  have h4exp : 4 * Real.exp y ≤ (1 + Real.exp y) ^ 2 := by nlinarith [sq_nonneg (1 - Real.exp y)]
  have hexp2 : (Real.exp y) ^ 2 ≤ (1 + Real.exp y) ^ 2 := by nlinarith [Real.exp_pos y]
  have hnum : |Real.exp y * (1 + Real.exp y + y * (1 - Real.exp y))| ≤
      Real.exp y * (1 + Real.exp y) + y * Real.exp y * (1 + Real.exp y) := by
    have habs : |1 - Real.exp y| ≤ 1 + Real.exp y :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc |Real.exp y * (1 + Real.exp y + y * (1 - Real.exp y))|
        = Real.exp y * |1 + Real.exp y + y * (1 - Real.exp y)| := by
          rw [abs_mul, abs_of_pos hexp_pos]
      _ ≤ Real.exp y * (|1 + Real.exp y| + |y * (1 - Real.exp y)|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) hexp_pos.le
      _ = Real.exp y * ((1 + Real.exp y) + y * |1 - Real.exp y|) := by
          rw [abs_of_pos hpos, abs_mul, abs_of_nonneg hy]
      _ ≤ Real.exp y * ((1 + Real.exp y) + y * (1 + Real.exp y)) := by gcongr
      _ = Real.exp y * (1 + Real.exp y) + y * Real.exp y * (1 + Real.exp y) := by ring
  rw [e3PhiDeriv, abs_div, abs_of_pos (pow_pos hpos 3), div_le_one (pow_pos hpos 3)]
  have hA : Real.exp y / (1 + Real.exp y) ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (pow_pos hpos 2)]; linarith
  have hB : y * Real.exp y / (1 + Real.exp y) ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (pow_pos hpos 2)]
    nlinarith [hexp_ge, hexp2, sq_nonneg (1 + Real.exp y)]
  have hC : (Real.exp y * (1 + Real.exp y) + y * Real.exp y * (1 + Real.exp y)) /
      (1 + Real.exp y) ^ 3 ≤ 1 := by
    have hdiv : (Real.exp y * (1 + Real.exp y) + y * Real.exp y * (1 + Real.exp y)) /
        (1 + Real.exp y) ^ 3 =
        Real.exp y / (1 + Real.exp y) ^ 2 + y * Real.exp y / (1 + Real.exp y) ^ 2 := by
      field_simp [hpos.ne']
    linarith
  exact hnum.trans ((div_le_one (pow_pos hpos 3)).mp hC)

private def e3P : Fin 2 → Fin 2 → PMF (Fin 2) := fun _ _ ↦ unifFinTwoPMF
private def e3c : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0

private lemma e3_stateOccupancy (π : Fin 2 → PMF (Fin 2)) (s : Fin 2) :
    stateOccupancy e3P (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (fun s' ↦ (unifFinTwoPMF s').toReal) π s = 1 := by
  have h := (stateOccupancy_unique e3P (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (fun s' ↦ (unifFinTwoPMF s').toReal) π
    (ρ := fun _ ↦ (1 : ℝ)) ?_).symm
  · exact congr_fun h s
  · ext s'
    have h0 : (π 0 0).toReal + (π 0 1).toReal = 1 := by
      simpa only [Fin.sum_univ_two] using PMF.sum_toReal_eq_one (π 0)
    have h1 : (π 1 0).toReal + (π 1 1).toReal = 1 := by
      simpa only [Fin.sum_univ_two] using PMF.sum_toReal_eq_one (π 1)
    simp only [occupancyAdjointOp_apply, e3P, unifFinTwoPMF_toReal, Fin.sum_univ_two]
    linarith

private lemma e3_softmaxRegGrad_apply (θ : EuclideanSpace ℝ (Fin 2 × Fin 2)) (s : Fin 2) :
    let hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
    softmaxRegGrad e3P e3c 32 hγ₀ hγ₁ unifFinTwoPMF θ (s, 0) =
      32 * e3Phi (θ (s, 0) - θ (s, 1)) ∧
    softmaxRegGrad e3P e3c 32 hγ₀ hγ₁ unifFinTwoPMF θ (s, 1) =
      -32 * e3Phi (θ (s, 0) - θ (s, 1)) := by
  have hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  let π := softmaxPolicy θ
  let pAvg : ℝ := -16 * (mdpStateEntropy π 0 + mdpStateEntropy π 1)
  have hv : mdpRegCostVec e3P e3c 32 hγ₀ hγ₁ π =
      fun s' ↦ -32 * mdpStateEntropy π s' + pAvg := by
    rw [mdpRegCostVec_def]; symm
    refine randPolicyValue_unique e3P _ hγ₀ hγ₁ π ?_
    ext s'
    simp only [randPolicyBellmanOp_apply, bellmanActionVal_def, e3P, e3c, zero_sub,
      Fin.sum_univ_two, unifFinTwoPMF_toReal]
    have hsum : (π s' 0).toReal + (π s' 1).toReal = 1 := by
      simpa only [Fin.sum_univ_two] using PMF.sum_toReal_eq_one (π s')
    have hp_sum : (1 / 2 : ℝ) * (-32 * mdpStateEntropy π 0 + pAvg) +
        (1 / 2 : ℝ) * (-32 * mdpStateEntropy π 1 + pAvg) = 2 * pAvg := by
      dsimp only [pAvg]; ring
    rw [hp_sum]
    norm_num
    linear_combination (-32 * mdpStateEntropy π s' + pAvg) * hsum
  have hq : ∀ a, mdpRegActionCost e3P e3c 32 hγ₀ hγ₁ π s a = pAvg := fun a ↦ by
    rw [mdpRegActionCost_def, bellmanActionVal_def, hv]
    simp only [e3P, e3c, zero_add, Fin.sum_univ_two, unifFinTwoPMF_toReal]
    dsimp only [pAvg]; ring
  have hp_sum : (π s 0).toReal + (π s 1).toReal = 1 := by
    simpa only [Fin.sum_univ_two] using PMF.sum_toReal_eq_one (π s)
  have hlog : Real.log (π s 0).toReal - Real.log (π s 1).toReal = θ (s, 0) - θ (s, 1) := by
    rw [log_toReal_softmaxPolicy, log_toReal_softmaxPolicy]; ring
  have hadv0 : mdpRegAdvantage e3P e3c 32 hγ₀ hγ₁ π s 0 =
      32 * (π s 1).toReal * (θ (s, 0) - θ (s, 1)) := by
    rw [mdpRegAdvantage_def, hq 0, hv]
    dsimp only; rw [mdpStateEntropy_def, Fin.sum_univ_two, Real.negMulLog_def]
    dsimp only
    have h1p : (π s 1).toReal = 1 - (π s 0).toReal := by linarith
    have heq : pAvg + 32 * Real.log (π s 0).toReal -
        (-32 * (-(π s 0).toReal * Real.log (π s 0).toReal +
          -(π s 1).toReal * Real.log (π s 1).toReal) + pAvg) =
        32 * (π s 1).toReal * (Real.log (π s 0).toReal - Real.log (π s 1).toReal) := by
      rw [h1p]; ring
    rw [heq, hlog]
  let x := θ (s, 0) - θ (s, 1)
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
  have hg0 : softmaxRegGrad e3P e3c 32 hγ₀ hγ₁ unifFinTwoPMF θ (s, 0) = 32 * e3Phi x := by
    rw [softmaxRegGrad_apply_eq_stateOccupancy, e3_stateOccupancy, hadv0, hp0, hp1, e3Phi]
    have hden1 : 1 + Real.exp x ≠ 0 := by positivity
    field_simp [hden1]; ring
  have hsum_g : softmaxRegGrad e3P e3c 32 hγ₀ hγ₁ unifFinTwoPMF θ (s, 0) +
      softmaxRegGrad e3P e3c 32 hγ₀ hγ₁ unifFinTwoPMF θ (s, 1) = 0 := by
    simpa [Fin.sum_univ_two] using
      sum_softmaxRegGrad_eq_zero e3P e3c 32 hγ₀ hγ₁ unifFinTwoPMF θ s
  exact ⟨hg0, by linarith⟩

private lemma e3_lipschitzWith_grad :
    LipschitzWith 64 (softmaxRegGrad e3P e3c 32
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) unifFinTwoPMF) := by
  have hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  refine LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  change ‖softmaxRegGrad e3P e3c 32 hγ₀ hγ₁ unifFinTwoPMF θ₁ -
      softmaxRegGrad e3P e3c 32 hγ₀ hγ₁ unifFinTwoPMF θ₂‖ ≤ (64 : ℝ) * ‖θ₁ - θ₂‖
  have hsq : ‖softmaxRegGrad e3P e3c 32 hγ₀ hγ₁ unifFinTwoPMF θ₁ -
      softmaxRegGrad e3P e3c 32 hγ₀ hγ₁ unifFinTwoPMF θ₂‖ ^ 2 ≤
      ((64 : ℝ) * ‖θ₁ - θ₂‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    obtain ⟨h10, h11⟩ := e3_softmaxRegGrad_apply θ₁ s
    obtain ⟨h20, h21⟩ := e3_softmaxRegGrad_apply θ₂ s
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [h10, h11, h20, h21]
    have hphi := lipschitzWith_e3Phi.dist_le_mul (θ₁ (s, 0) - θ₁ (s, 1)) (θ₂ (s, 0) - θ₂ (s, 1))
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hphi
    have hphi_sq : (e3Phi (θ₁ (s, 0) - θ₁ (s, 1)) - e3Phi (θ₂ (s, 0) - θ₂ (s, 1))) ^ 2 ≤
        ((θ₁ (s, 0) - θ₁ (s, 1)) - (θ₂ (s, 0) - θ₂ (s, 1))) ^ 2 := by
      nlinarith [sq_abs (e3Phi (θ₁ (s, 0) - θ₁ (s, 1)) - e3Phi (θ₂ (s, 0) - θ₂ (s, 1))),
        sq_abs ((θ₁ (s, 0) - θ₁ (s, 1)) - (θ₂ (s, 0) - θ₂ (s, 1))), hphi, abs_nonneg
        (e3Phi (θ₁ (s, 0) - θ₁ (s, 1)) - e3Phi (θ₂ (s, 0) - θ₂ (s, 1)))]
    have hcs : ((θ₁ (s, 0) - θ₁ (s, 1)) - (θ₂ (s, 0) - θ₂ (s, 1))) ^ 2 ≤
        2 * ((θ₁ (s, 0) - θ₂ (s, 0)) ^ 2 + (θ₁ (s, 1) - θ₂ (s, 1)) ^ 2) := by
      nlinarith [sq_nonneg ((θ₁ (s, 0) - θ₂ (s, 0)) + (θ₁ (s, 1) - θ₂ (s, 1)))]
    nlinarith
  exact le_of_sq_le_sq hsq (by positivity)

private lemma e3_deterministic_plFloor :
    let E := EuclideanSpace ℝ (Fin 2 × Fin 2)
    let ηSeq := spgStepSize 2 190
    let Z : ℕ → radSpace → E := fun n ω ↦ scaledRadVec (1 / 2000) (ω n)
    let hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
    let hτ : (0 : ℝ) < 32 := by norm_num
    (11 : ℝ) / 12 ≤ radOmegaMeasure.real {ω | ∀ n : ℕ,
      (3 / 2 : ℝ) ≤ softmaxPlConst e3P e3c hγ₀ hγ₁ hτ unifFinTwoPMF
        (spgIterate e3P e3c 32 hγ₀ hγ₁ unifFinTwoPMF ηSeq (fun _ ↦ 0) Z n ω)} := by
  intro E ηSeq Z hγ₀ hγ₁ hτ
  let θSeq := spgIterate e3P e3c 32 hγ₀ hγ₁ unifFinTwoPMF ηSeq (fun _ ↦ 0) Z
  have huniv : ∀ ω : radSpace, ∀ n : ℕ,
      (3 / 2 : ℝ) ≤ softmaxPlConst e3P e3c hγ₀ hγ₁ hτ unifFinTwoPMF (θSeq n ω) := by
    intro ω n
    have hx_bound : ∀ k : ℕ, ∀ s : Fin 2, |θSeq k ω (s, 0) - θSeq k ω (s, 1)| ≤ 1 / 20 := by
      intro k s
      induction k with
      | zero => simp [θSeq]
      | succ k ih =>
        let xk := θSeq k ω (s, 0) - θSeq k ω (s, 1)
        let ζk := Z k ω (s, 0) - Z k ω (s, 1)
        have hZ_norm : ‖Z k ω‖ = 1 / 1000 := by
          dsimp only [Z, scaledRadVec]
          rw [norm_smul, Real.norm_eq_abs, norm_rademacherEuclideanVec,
            show (Fintype.card (Fin 2 × Fin 2) : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
          norm_num
        have hζ_le : |ζk| ≤ 1 / 500 := by
          have h0 : |Z k ω (s, 0)| ≤ ‖Z k ω‖ :=
            Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (Z k ω) (s, 0)
          have h1 : |Z k ω (s, 1)| ≤ ‖Z k ω‖ :=
            Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (Z k ω) (s, 1)
          have := abs_sub (Z k ω (s, 0)) (Z k ω (s, 1))
          linarith
        have hη_nn : 0 ≤ ηSeq k := (spgStepSize_pos (by norm_num) (by norm_num) k).le
        have hη_le : ηSeq k ≤ 1 / 96 := by
          dsimp only [ηSeq]; rw [spgStepSize_apply]
          have hden : (192 : ℝ) ≤ (k : ℝ) + 1 + 190 + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden).trans (by norm_num)
        obtain ⟨hg0, hg1⟩ := e3_softmaxRegGrad_apply (θSeq k ω) s
        let ck : ℝ := 64 * ηSeq k * (Real.exp xk / (1 + Real.exp xk) ^ 2)
        have hck_nn : 0 ≤ ck := by positivity
        have hck_le : ck ≤ 1 := by
          have h4 : Real.exp xk / (1 + Real.exp xk) ^ 2 ≤ 1 / 4 := by
            rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (1 - Real.exp xk)]
          have hex_nn : 0 ≤ Real.exp xk / (1 + Real.exp xk) ^ 2 := by positivity
          calc ck = 64 * ηSeq k * (Real.exp xk / (1 + Real.exp xk) ^ 2) := rfl
            _ ≤ 64 * (1 / 96) * (1 / 4) := by gcongr
            _ ≤ 1 := by norm_num
        have hex_ge : 1 / 5 ≤ Real.exp xk / (1 + Real.exp xk) ^ 2 := by
          have hxb := abs_le.mp ih
          have hex_lo : (19 : ℝ) / 20 ≤ Real.exp xk := by
            have h1 := Real.add_one_le_exp xk; linarith
          have hex_hi : Real.exp xk ≤ 20 / 19 := by
            have h1 : (19 : ℝ) / 20 ≤ (Real.exp xk)⁻¹ := by
              rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-xk)]
            have h2 := inv_anti₀ (by norm_num) h1
            rw [inv_inv] at h2
            exact h2.trans (by norm_num)
          rw [le_div_iff₀ (by positivity)]
          nlinarith [sq_nonneg (1 + Real.exp xk)]
        have hck_ge : 12 * ηSeq k ≤ ck := by
          calc 12 * ηSeq k ≤ 64 * ηSeq k * (1 / 5) := by linarith
            _ ≤ ck := mul_le_mul_of_nonneg_left hex_ge (by positivity)
        have hrec : θSeq (k + 1) ω (s, 0) - θSeq (k + 1) ω (s, 1) =
            (1 - ck) * xk + ηSeq k * ζk := by
          have hstep : θSeq (k + 1) ω = θSeq k ω -
              (ηSeq k) • softmaxRegGrad e3P e3c 32 hγ₀ hγ₁ unifFinTwoPMF (θSeq k ω) +
              (ηSeq k) • Z k ω := spgIterate_succ _ _ _ _ _ _ _ _ _ k ω
          have hs0 : θSeq (k + 1) ω (s, 0) =
              θSeq k ω (s, 0) - ηSeq k * (32 * e3Phi xk) + ηSeq k * Z k ω (s, 0) := by
            rw [hstep]
            change θSeq k ω (s, 0) - ηSeq k * softmaxRegGrad e3P e3c 32 hγ₀ hγ₁ unifFinTwoPMF
              (θSeq k ω) (s, 0) + ηSeq k * Z k ω (s, 0) = _
            rw [hg0]
          have hs1 : θSeq (k + 1) ω (s, 1) =
              θSeq k ω (s, 1) - ηSeq k * (-32 * e3Phi xk) + ηSeq k * Z k ω (s, 1) := by
            rw [hstep]
            change θSeq k ω (s, 1) - ηSeq k * softmaxRegGrad e3P e3c 32 hγ₀ hγ₁ unifFinTwoPMF
              (θSeq k ω) (s, 1) + ηSeq k * Z k ω (s, 1) = _
            rw [hg1]
          have hphi : 64 * ηSeq k * e3Phi xk = ck * xk := by rw [e3Phi]; dsimp only [ck]; ring
          calc θSeq (k + 1) ω (s, 0) - θSeq (k + 1) ω (s, 1)
              = xk - 64 * ηSeq k * e3Phi xk + ηSeq k * ζk := by
                rw [hs0, hs1]; dsimp only [xk, ζk]; ring
            _ = (1 - ck) * xk + ηSeq k * ζk := by rw [hphi]; ring
        rw [hrec]
        calc |(1 - ck) * xk + ηSeq k * ζk|
            ≤ |(1 - ck) * xk| + |ηSeq k * ζk| := abs_add_le _ _
          _ = (1 - ck) * |xk| + ηSeq k * |ζk| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hη_nn]
          _ ≤ (1 - ck) * (1 / 20) + ηSeq k * (1 / 500) := by gcongr
          _ ≤ 1 / 20 := by linarith
    have hexp_bound : Real.exp (1 / 20) ≤ 20 / 19 := by
      have h1 : (19 : ℝ) / 20 ≤ (Real.exp (1 / 20))⁻¹ := by
        rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 20 : ℝ))]
      have h2 := inv_anti₀ (by norm_num) h1
      rw [inv_inv] at h2
      exact h2.trans (by norm_num)
    have hp_ge : ∀ sa : Fin 2 × Fin 2, 19 / 39 ≤ (softmaxPolicy (θSeq n ω) sa.1 sa.2).toReal := by
      rintro ⟨s, a⟩
      have hxb := abs_le.mp (hx_bound n s)
      fin_cases a <;> [change 19 / 39 ≤ (softmaxPolicy (θSeq n ω) s 0).toReal;
        change 19 / 39 ≤ (softmaxPolicy (θSeq n ω) s 1).toReal]
      · rw [toReal_softmaxPolicy_eq_exp_div_sum, Fin.sum_univ_two]
        have hratio : Real.exp (θSeq n ω (s, 1)) ≤ (20 / 19) * Real.exp (θSeq n ω (s, 0)) := by
          have hex : Real.exp (θSeq n ω (s, 1) - θSeq n ω (s, 0)) ≤ Real.exp (1 / 20) :=
            Real.exp_le_exp.mpr (by linarith)
          rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos _)] at hex
          exact hex.trans (mul_le_mul_of_nonneg_right hexp_bound (Real.exp_pos _).le)
        rw [le_div_iff₀ (by positivity)]; linarith
      · rw [toReal_softmaxPolicy_eq_exp_div_sum, Fin.sum_univ_two]
        have hratio : Real.exp (θSeq n ω (s, 0)) ≤ (20 / 19) * Real.exp (θSeq n ω (s, 1)) := by
          have hex : Real.exp (θSeq n ω (s, 0) - θSeq n ω (s, 1)) ≤ Real.exp (1 / 20) :=
            Real.exp_le_exp.mpr (by linarith)
          rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos _)] at hex
          exact hex.trans (mul_le_mul_of_nonneg_right hexp_bound (Real.exp_pos _).le)
        rw [le_div_iff₀ (by positivity)]; linarith
    have hpl_eq : softmaxPlConst e3P e3c hγ₀ hγ₁ hτ unifFinTwoPMF (θSeq n ω) =
        8 * Finset.univ.inf' Finset.univ_nonempty
          (fun sa : Fin 2 × Fin 2 ↦ (softmaxPolicy (θSeq n ω) sa.1 sa.2).toReal ^ 2) := by
      rw [softmaxPlConst_def]
      have hρ_inf : Finset.univ.inf' Finset.univ_nonempty
          (fun s : Fin 2 ↦ (unifFinTwoPMF s).toReal) = 1 / 2 := by
        simp_rw [unifFinTwoPMF_toReal]; exact Finset.inf'_const Finset.univ_nonempty (1 / 2 : ℝ)
      have hvis : mdpVisitationRatioSup e3P hγ₀ hγ₁ unifFinTwoPMF
          (softmaxPolicy (softmaxOptLogits e3P e3c hγ₀ hγ₁ hτ)) = 1 := by
        rw [mdpVisitationRatioSup_def]
        have heq : (fun s : Fin 2 ↦ mdpStateVisitation e3P hγ₀ hγ₁ unifFinTwoPMF
            (softmaxPolicy (softmaxOptLogits e3P e3c hγ₀ hγ₁ hτ)) s /
              (unifFinTwoPMF s).toReal) = fun _ ↦ (1 : ℝ) := by
          ext s; rw [mdpStateVisitation_def, e3_stateOccupancy, unifFinTwoPMF_toReal]; norm_num
        rw [heq]; exact Finset.sup'_const Finset.univ_nonempty (1 : ℝ)
      rw [hρ_inf, hvis, show (Fintype.card (Fin 2) : ℝ) = 2 by norm_num]; ring
    have hinf_sq : (19 / 39 : ℝ) ^ 2 ≤ Finset.univ.inf' Finset.univ_nonempty
        (fun sa : Fin 2 × Fin 2 ↦ (softmaxPolicy (θSeq n ω) sa.1 sa.2).toReal ^ 2) :=
      Finset.le_inf' _ _ fun sa _ ↦ pow_le_pow_left₀ (by norm_num) (hp_ge sa) 2
    rw [hpl_eq]; linarith
  have hset : {ω : radSpace | ∀ n : ℕ, (3 / 2 : ℝ) ≤
      softmaxPlConst e3P e3c hγ₀ hγ₁ hτ unifFinTwoPMF (θSeq n ω)} = Set.univ :=
    Set.eq_univ_iff_forall.mpr huniv
  rw [hset, probReal_univ]; norm_num

/-- **Erratum 3 (`mainVDec9.tex`, line 307).**
Lemma 3 omits the factor $\mu$ in the numerator of the first lower bound for $t_0$. For the
concrete `Fin 2 × Fin 2` MDP with uniform transitions, zero costs, $\gamma = 1 / 2 \in (0, 1)$,
$\tau = 32$, uniform initial distribution, smoothness constant $L_1 = 64$, non-uniform PL floor
$\mu = 3 / 2$, sub-Gaussian Rademacher noise scale $\sigma = 1 / 1000$, $C = 2$, $\eta = 2$,
$\varepsilon = 1 / 2$, $\Delta = 1$, and $t_0 = 190$, every standing assumption and hypothesis of
Lemma 3 holds, yet at $t = 1$ we obtain $1 < a_1 + B_0 C_0 b_1^2$ and hence
$1 - (a_1 + B_0 C_0 b_1^2) < 0$. -/
theorem erratum_3_lemma3_missing_mu_in_t0 :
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
      let L₁ : ℝ := 64; let μ : ℝ := 3 / 2; let σ : ℝ := 1 / 1000
      let C : ℝ := 2; let η : ℝ := 2; let ε : ℝ := 1 / 2; let Δ : ℝ := 1; let t₀ : ℝ := 190
      let ηSeq := spgStepSize η t₀
      let CM : ℝ := (σ * Real.sqrt (Fintype.card (Fin 2) * Fintype.card (Fin 2)) * C) ^ 2
      let B₀ : ℝ := (2 * η ^ 2 * L₁ * CM)⁻¹
      let C₀ : ℝ := 2 * L₁ * σ ^ 2
      let η₁ : ℝ := η / (1 + t₀ + 1)
      let a₁ : ℝ := ((1 + t₀ + 1) / (1 + t₀)) * (1 - μ * η₁ + μ * η₁ ^ 2 * L₁)
      let b₁ : ℝ := η / Real.sqrt (1 + t₀)
      let c₁ : ℝ := η ^ 2 * L₁ / (1 + t₀ + 1)
      IsProbabilityMeasure Q ∧
      0 < γ ∧ γ < 1 ∧
      (∀ s : Fin 2, 0 < (ρ s).toReal) ∧
      IsWarmStart P c τ hγ₀ hγ₁ ρ Δ θ₁ ∧
      IsMarkovZeroMeanNoise Q (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z) θ₁ Z κ ∧
      IsSubGaussianNoise κ σ ∧
      ¬ Z 0 =ᵐ[Q] 0 ∧
      (∀ ν : ℝ, 0 ≤ ν → ν ≤ CM⁻¹ →
        ∀ θ : EuclideanSpace ℝ (Fin 2 × Fin 2), condNormSqMGF κ ν θ ≤ Real.exp (ν * CM)) ∧
      LipschitzWith ⟨L₁, by norm_num⟩ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ) ∧
      (∀ θ θ' : EuclideanSpace ℝ (Fin 2 × Fin 2),
        |mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ) ρ -
            mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ') ρ -
            ⟪softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ', θ - θ'⟫_ℝ| ≤
          (L₁ / 2) * ‖θ - θ'‖ ^ 2) ∧
      1 - ε / 6 ≤ Q.real {ω | ∀ n : ℕ,
        μ ≤ softmaxPlConst P c hγ₀ hγ₁ hτ ρ
          (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z n ω)} ∧
      μ * η - 1 > σ ^ 2 / CM ∧
      η ^ 2 * L₁ / ((μ * η - 1) - B₀ * C₀ * η ^ 2) - 1 ≤ t₀ ∧
      L₁ * η - 2 ≤ t₀ ∧
      Real.sqrt (3 * σ ^ 2 / (2 * ε * Δ)) - 1 ≤ t₀ ∧
      (∀ n : ℕ, ηSeq n ≤ L₁⁻¹) ∧
      (∀ n : ℕ, ηSeq n ≤ η / ((n + 1 : ℝ) + Real.sqrt (3 * σ ^ 2 / (2 * ε * Δ)))) ∧
      1 ≤ a₁ + B₀ * C₀ * b₁ ^ 2 ∧
      1 - (a₁ + B₀ * C₀ * b₁ ^ 2) < 0 ∧
      2 * c₁ * CM / (1 - (a₁ + B₀ * C₀ * b₁ ^ 2)) < 0 := by
  let J := Fin 2 × Fin 2; let E := EuclideanSpace ℝ J
  let ηSeq := spgStepSize 2 190
  let Z : ℕ → radSpace → E := fun n ω ↦ scaledRadVec (1 / 2000) (ω n)
  let κ : Kernel E E :=
    Kernel.const E ((rademacherProductMeasure J).map (scaledRadVec (1 / 2000)))
  have hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hτ : (0 : ℝ) < 32 := by norm_num
  have hθStar0 : softmaxOptLogits e3P e3c hγ₀ hγ₁ hτ = 0 := by
    let cv : ℝ := (1 / 2 : ℝ) * ∑ s' : Fin 2,
      (unifFinTwoPMF s').toReal * softOptValue e3P (-e3c) hγ₀ hγ₁ hτ s'
    have hconst : ∀ s a, bellmanActionVal e3P (-e3c) (1 / 2)
        (softOptValue e3P (-e3c) hγ₀ hγ₁ hτ) s a = cv := fun s a ↦ by
      rw [bellmanActionVal_def]; simp [e3P, e3c, cv]
    rw [softmaxOptLogits_def]
    ext sa
    simp only [PiLp.zero_apply, rowCenterLogits_apply, rowMeanLogits_apply, Fin.sum_univ_two,
      Fintype.card_fin, Nat.cast_ofNat, hconst]
    ring
  let θ₁ : radSpace → E := fun _ ↦ 0
  have hscaled := scaledRad_spg_hypotheses e3P e3c hγ₀ hγ₁ hτ unifFinTwoPMF
    unifFinTwoPMF_pos (α := 1 / 2000) (σ := 1 / 1000) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hscaled
  rw [hθStar0] at hscaled
  obtain ⟨hWarm, hMZM_all, hSG, _, hZne⟩ := hscaled
  have hCM_val :
      ((1 / 1000 : ℝ) * Real.sqrt (Fintype.card (Fin 2) * Fintype.card (Fin 2)) * 2) ^ 2 =
        16 / 1000000 := by
    rw [show (Fintype.card (Fin 2) : ℝ) * Fintype.card (Fin 2) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  refine ⟨radSpace, inferInstance, radOmegaMeasure, e3P, e3c, unifFinTwoPMF, θ₁, Z,
    κ, inferInstance, by norm_num, by norm_num, unifFinTwoPMF_pos, hWarm, hMZM_all ηSeq, hSG,
    hZne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ν hν₀ _ θ
    rw [condNormSqMGF_def]
    have hmS := measurable_scaledRadVec (1 / 2000)
    have hexp_asm : AEStronglyMeasurable (fun z : E ↦ Real.exp (ν * ‖z‖ ^ 2))
        ((rademacherProductMeasure J).map (scaledRadVec (1 / 2000))) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_norm.pow 2))).aestronglyMeasurable
    change ∫ z, Real.exp (ν * ‖z‖ ^ 2)
      ∂((rademacherProductMeasure J).map (scaledRadVec (1 / 2000))) ≤ _
    rw [integral_map hmS.aemeasurable hexp_asm]
    have hconst : (fun b ↦ Real.exp (ν * ‖scaledRadVec (1 / 2000) b‖ ^ 2)) =
        fun _ ↦ Real.exp (ν * (1 / 1000) ^ 2) := by
      ext b; congr 2
      rw [scaledRadVec, norm_smul, Real.norm_eq_abs, norm_rademacherEuclideanVec,
        show (Fintype.card J : ℝ) = 2 ^ 2 by norm_num [J], Real.sqrt_sq (by norm_num)]; norm_num
    rw [hconst, integral_const, probReal_univ, one_smul, Real.exp_le_exp]
    rw [hCM_val]; nlinarith
  · exact e3_lipschitzWith_grad
  · intro θ θ'
    have h := abs_mdpRegCostValue_sub_inner_le_of_lipschitzWith e3P e3c 32 hγ₀ hγ₁ unifFinTwoPMF
      e3_lipschitzWith_grad θ' θ
    simpa using h
  · exact (by norm_num : (1 - (1 / 2 : ℝ) / 6 : ℝ) ≤ 11 / 12).trans e3_deterministic_plFloor
  · rw [hCM_val]; norm_num
  · rw [hCM_val]; norm_num
  · norm_num
  · have hlt : Real.sqrt (3 * (1 / 1000 : ℝ) ^ 2 / (2 * (1 / 2) * 1)) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  · intro n; rw [spgStepSize_apply]
    have hk : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [div_le_iff₀ (by linarith)]; linarith
  · intro n; rw [spgStepSize_apply]
    have hsq : Real.sqrt (3 * (1 / 1000 : ℝ) ^ 2 / (2 * (1 / 2) * 1)) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hpos : 0 < (n + 1 : ℝ) + Real.sqrt (3 * (1 / 1000 : ℝ) ^ 2 / (2 * (1 / 2) * 1)) := by
      have : 0 ≤ Real.sqrt (3 * (1 / 1000 : ℝ) ^ 2 / (2 * (1 / 2) * 1)) := Real.sqrt_nonneg _
      linarith
    exact div_le_div_of_nonneg_left (by norm_num) hpos (by linarith)
  · have hsq : Real.sqrt (1 + (190 : ℝ)) ^ 2 = 191 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    rw [hCM_val]; simp only [div_pow, hsq]; norm_num
  · have hsq : Real.sqrt (1 + (190 : ℝ)) ^ 2 = 191 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    rw [hCM_val]; simp only [div_pow, hsq]; norm_num
  · have hsq : Real.sqrt (1 + (190 : ℝ)) ^ 2 = 191 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    rw [hCM_val]; simp only [div_pow, hsq]; norm_num

end Erratum3

/-! ### Erratum 4: Hessian Kernel and Unprojected LDP Failure (Theorems 1 & 2) -/

section Erratum4

/-- **Erratum 4, Part A (`mainVDec9.tex`, lines 460–491).**
Theorem 1 requires strict positive-definiteness of $H(\theta^\star)$ (and specifically
$\eta \lambda_{\min}(H(\theta^\star)) > 1$). However, softmax shift invariance places every
state-constant direction $u_0$ in $\ker H(\theta^\star)$, so no $\mu_H > 0$ satisfies
$\mu_H \|u\|^2 \le \langle u, H(\theta^\star) u \rangle$ globally. -/
theorem erratum_4_hessian_not_pos_def_fin_two :
    ∃ (P : Fin 2 → Fin 2 → PMF (Fin 2)) (c : Fin 2 → Fin 2 → ℝ) (ρ : PMF (Fin 2))
      (u₀ u₁ : EuclideanSpace ℝ (Fin 2 × Fin 2)),
      let hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
      let hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
      let hτ : (0 : ℝ) < 1 := by norm_num
      (∀ s : Fin 2, 0 < (ρ s).toReal) ∧
      (∃ s a₁ a₂, c s a₁ ≠ c s a₂) ∧
      u₀ ≠ 0 ∧ softmaxOptHessian P c hγ₀ hγ₁ hτ ρ u₀ = 0 ∧
      rowCenterLogits u₁ ≠ 0 ∧ 0 < ⟪u₁, softmaxOptHessian P c hγ₀ hγ₁ hτ ρ u₁⟫_ℝ ∧
      (∀ μH : ℝ,
        (∀ u : EuclideanSpace ℝ (Fin 2 × Fin 2),
          μH * ‖u‖ ^ 2 ≤ ⟪u, softmaxOptHessian P c hγ₀ hγ₁ hτ ρ u⟫_ℝ) →
        μH ≤ 0) ∧
      ∀ μH η : ℝ,
        (∀ u : EuclideanSpace ℝ (Fin 2 × Fin 2),
          μH * ‖u‖ ^ 2 ≤ ⟪u, softmaxOptHessian P c hγ₀ hγ₁ hτ ρ u⟫_ℝ) →
        0 < η → ¬ (1 < η * μH) := by
  let P : Fin 2 → Fin 2 → PMF (Fin 2) := fun _ _ ↦ PMF.pure 0
  let c : Fin 2 → Fin 2 → ℝ := fun _ a ↦ if a = 0 then 0 else 1
  let u₀ : EuclideanSpace ℝ (Fin 2 × Fin 2) := WithLp.toLp 2 fun _ ↦ 1
  let u₁ : EuclideanSpace ℝ (Fin 2 × Fin 2) := WithLp.toLp 2 fun sa ↦ if sa.2 = 0 then 1 else -1
  have hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hτ : (0 : ℝ) < 1 := by norm_num
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦ v (0, 0)) h
    simp [u₀] at h0
  have hu₀_rc : rowCenterLogits u₀ = 0 :=
    rowCenterLogits_eq_zero_iff.mpr ⟨fun _ ↦ 1, fun _ _ ↦ rfl⟩
  have hu₀_ker : softmaxOptHessian P c hγ₀ hγ₁ hτ unifFinTwoPMF u₀ = 0 :=
    softmaxOptHessian_eq_zero_of_rowCenterLogits_eq_zero P c hγ₀ hγ₁ hτ unifFinTwoPMF hu₀_rc
  have hu₁_rc : rowCenterLogits u₁ ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦ v (0, 0)) h
    simp [rowCenterLogits_apply, rowMeanLogits_apply, Fin.sum_univ_two, u₁] at h0
  obtain ⟨μMin, hμ, hcoerc⟩ :=
    exists_pos_le_inner_rowCenterLogits_softmaxOptHessian P c hγ₀ hγ₁ hτ unifFinTwoPMF
      unifFinTwoPMF_pos
  have hu₁_pos : 0 < ⟪u₁, softmaxOptHessian P c hγ₀ hγ₁ hτ unifFinTwoPMF u₁⟫_ℝ := by
    have hpos : 0 < μMin * ‖rowCenterLogits u₁‖ ^ 2 :=
      mul_pos hμ (sq_pos_of_pos (norm_pos_iff.mpr hu₁_rc))
    have heq : ⟪rowCenterLogits u₁,
        softmaxOptHessian P c hγ₀ hγ₁ hτ unifFinTwoPMF (rowCenterLogits u₁)⟫_ℝ =
        ⟪u₁, softmaxOptHessian P c hγ₀ hγ₁ hτ unifFinTwoPMF u₁⟫_ℝ := by
      rw [softmaxOptHessian_rowCenterLogits, inner_rowCenterLogits_left,
        rowCenterLogits_softmaxOptHessian]
    exact hpos.trans_le (heq ▸ hcoerc u₁)
  have hμH_le : ∀ μH : ℝ,
      (∀ u : EuclideanSpace ℝ (Fin 2 × Fin 2),
        μH * ‖u‖ ^ 2 ≤ ⟪u, softmaxOptHessian P c hγ₀ hγ₁ hτ unifFinTwoPMF u⟫_ℝ) → μH ≤ 0 := by
    intro μH h
    have h0 := h u₀
    rw [hu₀_ker, inner_zero_right] at h0
    have hnorm : 0 < ‖u₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu₀_ne)
    nlinarith
  refine ⟨P, c, unifFinTwoPMF, u₀, u₁, unifFinTwoPMF_pos, ⟨0, 0, 1, by simp [c]⟩,
    hu₀_ne, hu₀_ker, hu₁_rc, hu₁_pos, hμH_le, fun μH η h hη hlt ↦ ?_⟩
  have := hμH_le μH h
  nlinarith

private lemma measurePreserving_flip_radOmega :
    MeasurePreserving (fun (ω : radSpace) k j ↦ !(ω k j)) radOmegaMeasure radOmegaMeasure := by
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let μB : Measure Bool := bernoulliMeasure true false p
  let μRad : Measure (Fin 2 × Fin 2 → Bool) := rademacherProductMeasure (Fin 2 × Fin 2)
  have hflipB : MeasurePreserving Bool.not μB μB := by
    refine ⟨Measurable.of_discrete, ?_⟩
    have hsym : unitInterval.toNNReal (unitInterval.symm p) = unitInterval.toNNReal p := by
      rw [← NNReal.coe_inj]; simp [p]; norm_num
    have hnot : Measurable Bool.not := Measurable.of_discrete
    have hae : ∀ ν : Measure Bool, AEMeasurable Bool.not ν := fun _ ↦ hnot.aemeasurable
    rw [show μB = bernoulliMeasure true false p from rfl, bernoulliMeasure_def]
    simp only [Measure.map_add _ _ hnot, Measure.map_smul _ (hae _),
      Measure.map_dirac' hnot true, Measure.map_dirac' hnot false,
      Bool.not_true, Bool.not_false, hsym]
    rw [add_comm]
  have hflipRad : MeasurePreserving (fun (b : Fin 2 × Fin 2 → Bool) j ↦ !b j) μRad μRad :=
    measurePreserving_pi (fun _ ↦ μB) (fun _ ↦ μB) (fun _ ↦ hflipB)
  refine ⟨measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun j ↦
      (Measurable.of_discrete (f := Bool.not)).comp
        ((measurable_pi_apply j).comp (measurable_pi_apply k)), ?_⟩
  change radOmegaMeasure.map (fun ω k ↦ fun j ↦ !(ω k j)) = radOmegaMeasure
  rw [radOmegaMeasure_def, Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ μRad)
    (fun _ ↦ hflipRad.measurable)]
  simp_rw [hflipRad.map_eq]; dsimp only [μRad]

/-- **Erratum 4, Part B (`mainVDec9.tex`, lines 594–608).**
On the `Fin 2 × Fin 2` Rademacher witness, for every $\eta > 0$ and $t_0 \ge 0$, every policy
gradient vector lies in the row-centered subspace while the state-constant coordinate
$u_0 = (1, 1, 1, 1)$ evolves as a driftless random walk. Consequently, for $\delta = \eta_1 / 2$
and $F = \{x \mid \delta \le \|x\|\}$, the unprojected iterates satisfy
$\frac{1}{32} \le \mathbb{P}(\theta_{n+1} - \theta^\star \in F)$ for all $n$, precluding any
LDP upper bound with a good rate function having unique zero at $0$. -/
theorem erratum_4_unprojected_ldp_false_fin_two :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (Q : @Measure Ω mΩ)
      (P : Fin 2 → Fin 2 → PMF (Fin 2)) (c : Fin 2 → Fin 2 → ℝ) (ρ : PMF (Fin 2))
      (θ₁ : Ω → EuclideanSpace ℝ (Fin 2 × Fin 2))
      (Z : ℕ → Ω → EuclideanSpace ℝ (Fin 2 × Fin 2))
      (κ : Kernel (EuclideanSpace ℝ (Fin 2 × Fin 2)) (EuclideanSpace ℝ (Fin 2 × Fin 2))),
      let _ := mΩ
      let hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
      let hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
      let hτ : (0 : ℝ) < 1 := by norm_num
      let θStar := softmaxOptLogits P c hγ₀ hγ₁ hτ
      IsProbabilityMeasure Q ∧
      IsWarmStart P c 1 hγ₀ hγ₁ ρ 1 θ₁ ∧
      IsSubGaussianNoise κ 1 ∧
      IsLipschitzCondLMGF κ 0 ∧
      ¬ Z 0 =ᵐ[Q] 0 ∧
      ∀ (η t₀ : ℝ), 0 < η → 0 ≤ t₀ →
        let ηSeq := spgStepSize η t₀
        let δ := ηSeq 0 / 2
        let F : Set (EuclideanSpace ℝ (Fin 2 × Fin 2)) := {x | δ ≤ ‖x‖}
        let Y : ℕ → Ω → EuclideanSpace ℝ (Fin 2 × Fin 2) :=
          fun n ω ↦ spgIterate P c 1 hγ₀ hγ₁ ρ ηSeq θ₁ Z (n + 1) ω - θStar
        IsMarkovZeroMeanNoise Q (spgIterate P c 1 hγ₀ hγ₁ ρ ηSeq θ₁ Z) θ₁ Z κ ∧
        0 < δ ∧ IsClosed F ∧ (0 : EuclideanSpace ℝ (Fin 2 × Fin 2)) ∉ F ∧
        (∀ n : ℕ, Measurable (Y n)) ∧
        (∀ n : ℕ, 1 / 32 ≤ Q.real {ω | Y n ω ∈ F}) ∧
        (0 : EReal) ≤ limsup (fun n : ℕ ↦
          ((((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (Q.map (Y n) F)) atTop ∧
        ∀ (I : EuclideanSpace ℝ (Fin 2 × Fin 2) → ℝ≥0∞),
          IsGoodRateFunction I → (∀ x, I x = 0 ↔ x = 0) →
          ¬ (∀ K : Set (EuclideanSpace ℝ (Fin 2 × Fin 2)), IsClosed K →
            limsup (fun n : ℕ ↦
              ((((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (Q.map (Y n) K)) atTop ≤
              -((⨅ x ∈ K, I x : ℝ≥0∞) : EReal)) ∧
          ¬ HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹) (fun n ↦ Q.map (Y n)) I := by
  let J := Fin 2 × Fin 2; let E := EuclideanSpace ℝ J
  let P_mdp : Fin 2 → Fin 2 → PMF (Fin 2) := fun _ _ ↦ PMF.pure 0
  let c : Fin 2 → Fin 2 → ℝ := fun _ a ↦ if a = 0 then 0 else 1
  have hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hτ : (0 : ℝ) < 1 := by norm_num
  let θStar := softmaxOptLogits P_mdp c hγ₀ hγ₁ hτ
  let θ₁ : radSpace → E := fun _ ↦ θStar
  let Z : ℕ → radSpace → E := fun n ω ↦ scaledRadVec 1 (ω n)
  let κ : Kernel E E := Kernel.const E ((rademacherProductMeasure J).map (scaledRadVec 1))
  have hscaled := scaledRad_spg_hypotheses P_mdp c hγ₀ hγ₁ hτ unifFinTwoPMF
    unifFinTwoPMF_pos (α := 1) (σ := 1) zero_lt_one (by norm_num) one_ne_zero
  dsimp only at hscaled
  obtain ⟨hWarm, hMZM_all, hSG, hLip, hZne⟩ := hscaled
  let u₀ : E := WithLp.toLp 2 fun _ ↦ 1
  have hu₀_norm : ‖u₀‖ = 2 := by
    rw [EuclideanSpace.norm_eq]
    have hsq : ∀ j : J, ‖u₀ j‖ ^ 2 = 1 := fun j ↦ by simp [u₀]
    simp_rw [hsq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      show (Fintype.card J : ℝ) = 2 ^ 2 by norm_num [J], Real.sqrt_sq (by norm_num)]
  have hu₀_grad : ∀ θ : E, ⟪u₀, softmaxRegGrad P_mdp c 1 hγ₀ hγ₁ unifFinTwoPMF θ⟫_ℝ = 0 := by
    intro θ
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have h1 : ∀ x : ℝ, ⟪(1 : ℝ), x⟫_ℝ = x := fun x ↦ by simp
    simp_rw [show ∀ a : Fin 2, u₀ (s, a) = 1 from fun _ ↦ rfl, h1]
    exact sum_softmaxRegGrad_eq_zero P_mdp c 1 hγ₀ hγ₁ unifFinTwoPMF θ s
  have hmS := measurable_scaledRadVec 1
  have hZ_meas : ∀ n : ℕ, Measurable (Z n) := fun n ↦ hmS.comp (measurable_pi_apply n)
  have hiid : iIndepFun Z radOmegaMeasure := iIndepFun_infinitePi
    (P := fun _ : ℕ ↦ rademacherProductMeasure J)
    (X := fun _ b ↦ scaledRadVec 1 b) (fun _ ↦ hmS)
  refine ⟨radSpace, inferInstance, radOmegaMeasure, P_mdp, c, unifFinTwoPMF, θ₁, Z,
    κ, inferInstance, hWarm, hSG, hLip, hZne, ?_⟩
  intro η t₀ hη ht₀
  let ηSeq := spgStepSize η t₀
  let δ := ηSeq 0 / 2
  let F : Set E := {x | δ ≤ ‖x‖}
  let Y : ℕ → radSpace → E :=
    fun n ω ↦ spgIterate P_mdp c 1 hγ₀ hγ₁ unifFinTwoPMF ηSeq θ₁ Z (n + 1) ω - θStar
  have hδ : 0 < δ := half_pos (spgStepSize_pos hη ht₀ 0)
  have hF_closed : IsClosed F := isClosed_le continuous_const continuous_norm
  have h0F : (0 : E) ∉ F := by simp [F, hδ]
  have hY_meas : ∀ n : ℕ, Measurable (Y n) := fun n ↦
    (measurable_spgIterate P_mdp c 1 hγ₀ hγ₁ unifFinTwoPMF ηSeq
      measurable_const hZ_meas (n + 1)).sub measurable_const
  have hwalk : ∀ k ω, ⟪u₀, spgIterate P_mdp c 1 hγ₀ hγ₁ unifFinTwoPMF ηSeq θ₁ Z k ω - θStar⟫_ℝ =
      ∑ j ∈ Finset.range k, ηSeq j * ⟪u₀, Z j ω⟫_ℝ := fun k ω ↦ by
    induction k with
    | zero => simp [θ₁]
    | succ k ih =>
      have hsucc : spgIterate P_mdp c 1 hγ₀ hγ₁ unifFinTwoPMF ηSeq θ₁ Z (k + 1) ω - θStar =
          (spgIterate P_mdp c 1 hγ₀ hγ₁ unifFinTwoPMF ηSeq θ₁ Z k ω - θStar) -
            (ηSeq k) • softmaxRegGrad P_mdp c 1 hγ₀ hγ₁ unifFinTwoPMF
              (spgIterate P_mdp c 1 hγ₀ hγ₁ unifFinTwoPMF ηSeq θ₁ Z k ω) +
            (ηSeq k) • Z k ω := by
        rw [spgIterate_succ]; abel
      rw [hsucc, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right,
        hu₀_grad, mul_zero, sub_zero, ih, Finset.sum_range_succ]
  have hprob_ge : ∀ n : ℕ, 1 / 32 ≤ radOmegaMeasure.real {ω | Y n ω ∈ F} := fun n ↦ by
    let S₀ : radSpace → ℝ := fun ω ↦ ηSeq 0 * ⟪u₀, Z 0 ω⟫_ℝ
    let Rn : radSpace → ℝ := fun ω ↦ ∑ j ∈ Finset.Ico 1 (n + 1), ηSeq j * ⟪u₀, Z j ω⟫_ℝ
    have hsplit : ∀ ω, ⟪u₀, Y n ω⟫_ℝ = S₀ ω + Rn ω := fun ω ↦ by
      dsimp [Y]; rw [hwalk]
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_pos n)]
      simp [S₀, Rn]
    have hS₀_meas : Measurable S₀ :=
      measurable_const.mul ((continuous_const.inner continuous_id).measurable.comp (hZ_meas 0))
    have hRn_meas : Measurable Rn := Finset.measurable_sum (Finset.Ico 1 (n + 1)) fun j _ ↦
      measurable_const.mul ((continuous_const.inner continuous_id).measurable.comp (hZ_meas j))
    have hindep : IndepFun S₀ Rn radOmegaMeasure := by
      have hdisj : Disjoint ({0} : Finset ℕ) (Finset.Ico 1 (n + 1)) :=
        Finset.disjoint_singleton_left.mpr (by simp)
      have hfin := hiid.indepFun_finset {0} (Finset.Ico 1 (n + 1)) hdisj hZ_meas
      let f₁ : (({0} : Finset ℕ) → E) → ℝ :=
        fun g ↦ ηSeq 0 * ⟪u₀, g ⟨0, Finset.mem_singleton_self 0⟩⟫_ℝ
      let f₂ : (Finset.Ico 1 (n + 1) → E) → ℝ :=
        fun g ↦ ∑ j : Finset.Ico 1 (n + 1), ηSeq j.1 * ⟪u₀, g j⟫_ℝ
      have hf₁ : Measurable f₁ := measurable_const.mul
        ((continuous_const.inner continuous_id).measurable.comp
          (measurable_pi_apply (⟨0, Finset.mem_singleton_self 0⟩ : ({0} : Finset ℕ))))
      have hf₂ : Measurable f₂ := Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.mul ((continuous_const.inner continuous_id).measurable.comp
          (measurable_pi_apply j))
      have hcomp := hfin.comp hf₁ hf₂
      have heq1 : f₁ ∘ (fun ω (i : ({0} : Finset ℕ)) ↦ Z i.1 ω) = S₀ := by
        ext ω; simp [f₁, S₀]
      have heq2 : f₂ ∘ (fun ω (i : Finset.Ico 1 (n + 1)) ↦ Z i.1 ω) = Rn := by
        ext ω; dsimp [f₂, Rn]
        exact Finset.sum_coe_sort (Finset.Ico 1 (n + 1)) (fun j ↦ ηSeq j * ⟪u₀, Z j ω⟫_ℝ)
      rwa [heq1, heq2] at hcomp
    have hS₀_prob : radOmegaMeasure.real {ω | 4 * ηSeq 0 ≤ S₀ ω} = 1 / 16 := by
      have hη₀ : 0 < ηSeq 0 := spgStepSize_pos hη ht₀ 0
      have hset : {ω | 4 * ηSeq 0 ≤ S₀ ω} = (fun ω ↦ ω 0) ⁻¹' {fun _ : J ↦ true} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, S₀]
        rw [mul_comm 4 (ηSeq 0), mul_le_mul_iff_right₀ hη₀]
        have hsum : ⟪u₀, Z 0 ω⟫_ℝ = ∑ j : J, (if ω 0 j then (1 : ℝ) else -1) := by
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [Z, scaledRadVec, u₀]
        rw [hsum]
        constructor
        · intro h4
          ext j
          by_contra hnot
          have hj_false : ω 0 j = false := Bool.eq_false_iff.mpr hnot
          have hle : ∑ k : J, (if ω 0 k then (1 : ℝ) else -1) ≤
              (if ω 0 j then (1 : ℝ) else -1) + ∑ k ∈ Finset.univ.erase j, (1 : ℝ) := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
            gcongr with k _
            cases ω 0 k <;> norm_num
          have hcard : Finset.card (Finset.univ.erase j) = 3 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ j)]; norm_num [J]
          simp [hj_false, hcard] at hle
          linarith
        · intro htrue; rw [htrue]; simp [J]
      rw [hset]
      have heval := (measurePreserving_eval_infinitePi
        (μ := fun _ : ℕ ↦ rademacherProductMeasure J) 0).measure_preimage
        (MeasurableSet.singleton (fun _ : J ↦ true)).nullMeasurableSet
      change radOmegaMeasure.real ((Function.eval 0) ⁻¹' {fun _ : J ↦ true}) = 1 / 16
      rw [Measure.real, radOmegaMeasure_def, heval, rademacherProductMeasure_def,
        Measure.pi_singleton]
      have hprod : (∏ _j : J, bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
          {true}) = (1 / 2 : ℝ≥0∞) ^ 4 := by
        have hb : bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩ {true} =
            (1 / 2 : ℝ≥0∞) := by
          rw [bernoulliMeasure_apply_of_mem_of_notMem ⟨1 / 2, by constructor <;> norm_num⟩
            (measurableSet_singleton true) rfl (by simp)]
          rw [show (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by norm_num, ENNReal.coe_inj,
            ← NNReal.coe_inj]
          simp
        rw [Finset.prod_const, hb, Finset.card_univ, show Fintype.card J = 4 by decide]
      rw [hprod]
      norm_num
    have hRn_prob : 1 / 2 ≤ radOmegaMeasure.real {ω | 0 ≤ Rn ω} := by
      let flip : radSpace → radSpace := fun ω k j ↦ !(ω k j)
      have hpres := measurePreserving_flip_radOmega
      have hRn_flip : ∀ ω, Rn (flip ω) = -Rn ω := fun ω ↦ by
        dsimp [Rn, flip]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hZneg : Z j (fun k j' ↦ !(ω k j')) = -Z j ω := by
          refine PiLp.ext fun sa ↦ ?_
          change Z j (fun k j' ↦ !(ω k j')) sa = -(Z j ω sa)
          simp only [Z, scaledRadVec, one_smul, rademacherEuclideanVec_apply]
          cases ω j sa <;> norm_num
        rw [hZneg, inner_neg_right, mul_neg]
      have hmap_eq : radOmegaMeasure.map Rn = radOmegaMeasure.map (-Rn) := by
        calc radOmegaMeasure.map Rn
            = (radOmegaMeasure.map flip).map Rn := by rw [hpres.map_eq]
          _ = radOmegaMeasure.map (Rn ∘ flip) := Measure.map_map hRn_meas hpres.measurable
          _ = radOmegaMeasure.map (-Rn) := by congr 1; ext ω; exact hRn_flip ω
      have hsymm : radOmegaMeasure.real {ω | Rn ω ≤ 0} = radOmegaMeasure.real {ω | 0 ≤ Rn ω} := by
        have h1 : radOmegaMeasure.real {ω | Rn ω ≤ 0} =
            (radOmegaMeasure.map (-Rn)).real (Set.Ici (0 : ℝ)) := by
          rw [Measure.real, Measure.real, Measure.map_apply hRn_meas.neg measurableSet_Ici]
          congr 2; ext ω; simp
        have h2 : radOmegaMeasure.real {ω | 0 ≤ Rn ω} =
            (radOmegaMeasure.map Rn).real (Set.Ici (0 : ℝ)) := by
          rw [Measure.real, Measure.real, Measure.map_apply hRn_meas measurableSet_Ici]; rfl
        rw [h1, h2, hmap_eq]
      have huniv : ({ω | 0 ≤ Rn ω} ∪ {ω | Rn ω ≤ 0}) = Set.univ := by
        ext ω; simp [le_total]
      have hle :
          1 ≤ radOmegaMeasure.real {ω | 0 ≤ Rn ω} + radOmegaMeasure.real {ω | Rn ω ≤ 0} := by
        have h1 : radOmegaMeasure.real Set.univ = 1 := probReal_univ
        rw [← huniv] at h1
        exact h1 ▸ measureReal_union_le _ _
      linarith
    have hinter : radOmegaMeasure.real ({ω | 4 * ηSeq 0 ≤ S₀ ω} ∩ {ω | 0 ≤ Rn ω}) =
        radOmegaMeasure.real {ω | 4 * ηSeq 0 ≤ S₀ ω} * radOmegaMeasure.real {ω | 0 ≤ Rn ω} := by
      have hm := hindep.measure_inter_preimage_eq_mul (Set.Ici (4 * ηSeq 0))
        (Set.Ici 0) measurableSet_Ici measurableSet_Ici
      have hm_real : radOmegaMeasure.real (S₀ ⁻¹' Set.Ici (4 * ηSeq 0) ∩ Rn ⁻¹' Set.Ici 0) =
          radOmegaMeasure.real (S₀ ⁻¹' Set.Ici (4 * ηSeq 0)) *
            radOmegaMeasure.real (Rn ⁻¹' Set.Ici 0) := by
        simp only [Measure.real, hm, ENNReal.toReal_mul]
      exact hm_real
    have hsub : {ω | 4 * ηSeq 0 ≤ S₀ ω} ∩ {ω | 0 ≤ Rn ω} ⊆ {ω | Y n ω ∈ F} := by
      rintro ω ⟨hS, hR⟩
      simp only [Set.mem_ofPred_eq] at hS hR ⊢
      have h1 : 4 * ηSeq 0 ≤ ⟪u₀, Y n ω⟫_ℝ := by rw [hsplit]; linarith
      have h2 : ⟪u₀, Y n ω⟫_ℝ ≤ ‖u₀‖ * ‖Y n ω‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm u₀ (Y n ω))
      rw [hu₀_norm] at h2
      have hη₀ : 0 < ηSeq 0 := spgStepSize_pos hη ht₀ 0
      change δ ≤ ‖Y n ω‖
      dsimp [δ]; linarith
    have hprod : 1 / 32 ≤ radOmegaMeasure.real ({ω | 4 * ηSeq 0 ≤ S₀ ω} ∩ {ω | 0 ≤ Rn ω}) := by
      rw [hinter, hS₀_prob]
      nlinarith
    exact hprod.trans (measureReal_mono hsub)
  have hlimsup_nn : (0 : EReal) ≤ limsup (fun n : ℕ ↦
      ((((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (radOmegaMeasure.map (Y n) F))
      atTop := by
    let cLog : ℝ := Real.log (1 / 32)
    have hterm : ∀ n : ℕ, (((((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * cLog : ℝ) : EReal) ≤
        ((((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log (radOmegaMeasure.map (Y n) F) := by
      intro n
      have hmap : radOmegaMeasure.map (Y n) F = radOmegaMeasure {ω | Y n ω ∈ F} :=
        Measure.map_apply (hY_meas n) hF_closed.measurableSet
      have hmeas_ge : (ENNReal.ofReal (1 / 32) : ℝ≥0∞) ≤ radOmegaMeasure.map (Y n) F := by
        rw [hmap, ← ENNReal.ofReal_toReal (measure_ne_top radOmegaMeasure {ω | Y n ω ∈ F})]
        exact ENNReal.ofReal_le_ofReal (hprob_ge n)
      have hlog_ge : (cLog : EReal) ≤ ENNReal.log (radOmegaMeasure.map (Y n) F) := by
        have := ENNReal.log_monotone hmeas_ge
        rwa [ENNReal.log_ofReal_of_pos (by norm_num)] at this
      have hmul := mul_le_mul_of_nonneg_left hlog_ge
        (EReal.coe_nonneg.mpr (NNReal.coe_nonneg ((n + 1 : ℝ≥0)⁻¹)))
      rwa [← EReal.coe_mul] at hmul
    have htend :
        Tendsto (fun n : ℕ ↦ ((((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * cLog : ℝ)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hmul := hinv.mul_const cLog
      simp only [zero_mul] at hmul
      refine hmul.congr fun n ↦ ?_
      simp
    have htend_ereal : Tendsto (fun n : ℕ ↦
        (((((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * cLog : ℝ) : EReal)) atTop (𝓝 (0 : EReal)) :=
      (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp htend
    rw [← htend_ereal.limsup_eq]
    exact limsup_le_limsup (Filter.Eventually.of_forall hterm)
  refine ⟨hMZM_all ηSeq, hδ, hF_closed, h0F, hY_meas, hprob_ge, hlimsup_nn, ?_⟩
  intro I hI hzero
  have hpos_inf : 0 < sInf (I '' (Metric.ball (0 : E) δ)ᶜ) :=
    TauCeti.Probability.sInf_compl_ball_pos_of_unique_zero hI hzero hδ
  have hF_eq : F = (Metric.ball (0 : E) δ)ᶜ := by
    ext x; simp [F, Metric.mem_ball, dist_zero_right]
  have hinf_pos : 0 < ⨅ x ∈ F, I x := by
    rwa [← sInf_image, hF_eq]
  have hneg_lt : -((⨅ x ∈ F, I x : ℝ≥0∞) : EReal) < 0 :=
    EReal.neg_lt_zero.mpr (EReal.coe_ennreal_pos.mpr hinf_pos)
  constructor
  · intro hbound
    have hF_le := hbound F hF_closed
    exact absurd (hlimsup_nn.trans hF_le) (not_le_of_gt hneg_lt)
  · intro hldp
    have hF_le := hldp.upper_bound F hF_closed
    exact absurd (hlimsup_nn.trans hF_le) (not_le_of_gt hneg_lt)

end Erratum4

end Papers.arxiv_2311_07411

end
end
