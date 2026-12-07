module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Khanduri, Chengyin Li, Rafi Ibn
   Sultan, Yao Qiang, Joerg Kliewer, Dongxiao Zhu, "FedDRO: Federated Compositional Optimization
   for Distributionally Robust Learning", arXiv:2311.12652 (v1),
   https://arxiv.org/abs/2311.12652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2311_12652.PotentialDescent
public import Papers.arxiv_2311_12652.RademacherModel
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Convergence Guarantees and Sample/Communication Complexity for FedDRO

Formalizes the randomized output $\bar{x}^{a(T)}$ (`uniformFinMeasure`, `fedDRORandomOutput`),
horizon and momentum thresholds (`fedDROHorizonThresh`, `fedDROBetaThresh`), uncollapsed and
collapsed convergence theorems, the deterministic $h = 0$ Modified FedAvg corollary, local-update
rate scaling, sample/communication complexity bounds, and joint Rademacher non-vacuity
instantiations from `arXiv:2311.12652v1` under standard Lean axioms.

## Main declarations & source correspondence

* Sec. 4.2, Algorithm 2, Step 10: `uniformFinMeasure`,
  `isProbabilityMeasure_uniformFinMeasure`, `fedDRORandomOutput`,
  `integrable_norm_gradient_fedDRORandomOutput`, `integral_norm_gradient_fedDRORandomOutput`.
* Sec. 5, Thm. 5.1 & App. F, Thm. F.1:
  `fedDROHorizonThresh`, `fedDROBetaThresh`, `fedDRORateCoeff`, `fedDROConstSigmaH`,
  `fedDROConstSigmaG`, `fedDROConstDeltaH`, `fedDROConstDeltaG`, `fedDRO_convergence_stateIndep`,
  `fedDRO_convergence_thm5_stateIndep`, `fedDRO_convergence_repaired`,
  `fedDRO_convergence_thm5_repaired`.
* App. E (Modified FedAvg): `fedDRO_deterministic_convergence`.
* Sec. 5, Cor. 1 & App. F, Cor. 3: `fedDRORateCoeff_eq_inv_sqrt`,
  `fedDRORateCoeff_le_of_le_quarter`, `fedDRO_localUpdates_stateIndep`,
  `fedDRO_localUpdates_repaired`, `fedDRO_localUpdates_repaired_general`,
  `fedDRO_localUpdates_repaired_of_le`.
* Sec. 5, Cor. 2: `fedDRO_complexity_stateIndep`,
  `fedDRO_complexity_repaired`, `fedDRO_complexity_repaired_fixed_I`.
* Joint Rademacher non-vacuity: `fedDRO_convergence_radAdd`, `fedDRO_complexity_radAdd`,
  `fedDRO_convergence_radNonDeg`.
* Source discrepancies: `barLfg` and the second branch of `fedDROHorizonThresh` use
  $\max(B_g^2, B_g^4)$ (reducing to $B_g^4$ when $1 \le B_g$); `fedDROBetaThresh` enforces
  $\beta = c_\beta \eta \le 1$; general state-dependent inner noise retains the
  synchronization-step correction (vanishing at $I = 1$ or under `IsStateIndepInnerNoise`); and
  the $K (I - 1)^2 / T$ inner-variance factor is absorbed into $\mathcal{C}(|b|, K, T, I)$
  using $|b| \ge 1$.
-/

public section

open MeasureTheory
open scoped BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2311_12652

universe u₁ u₂

local notation:max "ℝ^" n:max => EuclideanSpace ℝ (Fin n)

attribute [local instance] isProbabilityMeasure_fedDROBatchHMeasure
  isProbabilityMeasure_fedDROBatchGMeasure isProbabilityMeasure_fedDROStepMeasure
  isProbabilityMeasure_fedDROHistMeasure

/-! ## Section 1: Randomized Output $\bar{x}^{a(T)}$ on Product Probability Space -/
/-- Uniform discrete probability measure on `Fin T` for $T > 0$, modeling $a(T) \sim
\mathcal{U}\{0, \dots, T - 1\}$. -/
noncomputable def uniformFinMeasure (T : ℕ) (_hT : 0 < T) : Measure (Fin T) :=
  (T : ENNReal)⁻¹ • ∑ a : Fin T, Measure.dirac a
/-- Unfolding lemma for `uniformFinMeasure`. -/
theorem uniformFinMeasure_def (T : ℕ) (hT : 0 < T) :
    uniformFinMeasure T hT = (T : ENNReal)⁻¹ • ∑ a : Fin T, Measure.dirac a := by rfl
private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih => simp [Finset.sum_insert his, ih]
private lemma uniformFinMeasure_singleton (T : ℕ) (hT : 0 < T) (a : Fin T) :
    uniformFinMeasure T hT {a} = (T : ENNReal)⁻¹ := by
  rw [uniformFinMeasure_def, smul_apply, smul_eq_mul, finset_sum_measure_apply,
    Finset.sum_eq_single a] <;> simp +contextual [Measure.dirac_apply', eq_comm]
/-- `uniformFinMeasure` is a probability measure whenever $T > 0$. -/
theorem isProbabilityMeasure_uniformFinMeasure (T : ℕ) (hT : 0 < T) :
    IsProbabilityMeasure (uniformFinMeasure T hT) := by
  refine ⟨?_⟩
  rw [uniformFinMeasure_def, smul_apply, smul_eq_mul, finset_sum_measure_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
    Pi.one_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hT.ne') (ENNReal.natCast_ne_top T)
attribute [local instance] isProbabilityMeasure_uniformFinMeasure
/-- Each singleton $\{a\}$ has real mass $T^{-1}$ under `uniformFinMeasure T hT`. -/
@[simp] theorem uniformFinMeasure_real_singleton (T : ℕ) (hT : 0 < T) (a : Fin T) :
    (uniformFinMeasure T hT).real {a} = (T : ℝ)⁻¹ := by
  rw [measureReal_def, uniformFinMeasure_singleton T hT a, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
/-- Bochner expectation under `uniformFinMeasure T hT` equals the uniform average over `Fin T`. -/
theorem integral_uniformFinMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ℕ} (hT : 0 < T) (φ : Fin T → E) :
    (∫ a : Fin T, φ a ∂uniformFinMeasure T hT) = (T : ℝ)⁻¹ • ∑ a : Fin T, φ a := by
  rw [integral_fintype Integrable.of_finite, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [uniformFinMeasure_real_singleton T hT a]
/-- Real expectation under `uniformFinMeasure T hT` equals the `Finset.range T` average. -/
theorem integral_uniformFinMeasure_real {T : ℕ} (hT : 0 < T) (φ : ℕ → ℝ) :
    (∫ a : Fin T, φ a.1 ∂uniformFinMeasure T hT) = (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, φ t := by
  rw [integral_uniformFinMeasure hT, smul_eq_mul, Fin.sum_univ_eq_sum_range]
/-- Randomized iterate output $\bar{x}^{a(T)}$ of `FedDRO` on the product space
`FedDROHistSpace K b_h b_g Ω_h Ω_g T × Fin T`. -/
noncomputable def fedDRORandomOutput {K d d_g b_h b_g : ℕ} {Ω_h : Type u₁} {Ω_g : Type u₂}
    (f : ℝ^d_g → ℝ) (gradHStoch : Fin K → ℝ^d → Ω_h → ℝ^d)
    (gStoch : Fin K → ℝ^d → Ω_g → ℝ^d_g) (adjJacGStoch : Fin K → ℝ^d → Ω_g → (ℝ^d_g →L[ℝ] ℝ^d))
    (η β : ℕ → ℝ) (I : ℕ) (x₀ : ℝ^d) (y₀ : ℝ^d_g) (T : ℕ)
    (q : FedDROHistSpace K b_h b_g Ω_h Ω_g T × Fin T) : ℝ^d :=
  fedDROBarX f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ q.2.1
    (fedDROHistPrefix (Nat.le_of_lt q.2.2) q.1)
/-- Unapplied unfolding lemma for `fedDRORandomOutput`. -/
theorem fedDRORandomOutput_def {K d d_g b_h b_g : ℕ} {Ω_h : Type u₁} {Ω_g : Type u₂}
    (f : ℝ^d_g → ℝ) (gradHStoch : Fin K → ℝ^d → Ω_h → ℝ^d)
    (gStoch : Fin K → ℝ^d → Ω_g → ℝ^d_g) (adjJacGStoch : Fin K → ℝ^d → Ω_g → (ℝ^d_g →L[ℝ] ℝ^d))
    (η β : ℕ → ℝ) (I : ℕ) (x₀ : ℝ^d) (y₀ : ℝ^d_g) (T : ℕ) :
    fedDRORandomOutput (K := K) (b_h := b_h) (b_g := b_g) f gradHStoch gStoch adjJacGStoch η β I
        x₀ y₀ T =
      fun q ↦ fedDROBarX f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ q.2.1
        (fedDROHistPrefix (Nat.le_of_lt q.2.2) q.1) := by rfl
/-- Pointwise unfolding lemma for `fedDRORandomOutput`. -/
@[simp] theorem fedDRORandomOutput_apply {K d d_g b_h b_g : ℕ} {Ω_h : Type u₁} {Ω_g : Type u₂}
    (f : ℝ^d_g → ℝ) (gradHStoch : Fin K → ℝ^d → Ω_h → ℝ^d)
    (gStoch : Fin K → ℝ^d → Ω_g → ℝ^d_g) (adjJacGStoch : Fin K → ℝ^d → Ω_g → (ℝ^d_g →L[ℝ] ℝ^d))
    (η β : ℕ → ℝ) (I : ℕ) (x₀ : ℝ^d) (y₀ : ℝ^d_g) (T : ℕ)
    (q : FedDROHistSpace K b_h b_g Ω_h Ω_g T × Fin T) :
    fedDRORandomOutput f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ T q =
      fedDROBarX f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ q.2.1
        (fedDROHistPrefix (Nat.le_of_lt q.2.2) q.1) := by rfl
section RandomOutputProps
variable {K d d_g b_h b_g : ℕ} {Ω_h : Type u₁} {Ω_g : Type u₂}
  [MeasurableSpace Ω_h] [MeasurableSpace Ω_g]
  {μ_h : Fin K → Measure Ω_h} {μ_g : Fin K → Measure Ω_g}
  [∀ k, IsProbabilityMeasure (μ_h k)] [∀ k, IsProbabilityMeasure (μ_g k)]
  {h : Fin K → ℝ^d → ℝ} {f : ℝ^d_g → ℝ} {g : Fin K → ℝ^d → ℝ^d_g}
  {gradHStoch : Fin K → ℝ^d → Ω_h → ℝ^d} {gStoch : Fin K → ℝ^d → Ω_g → ℝ^d_g}
  {adjJacGStoch : Fin K → ℝ^d → Ω_g → (ℝ^d_g →L[ℝ] ℝ^d)}
  {L_f L_h L_g B_f B_g σ_h σ_g : ℝ} {η β : ℕ → ℝ} {I : ℕ} {x₀ : ℝ^d} {y₀ : ℝ^d_g}

/-- Squared gradient norm $\|\nabla \Phi(\bar{x}^{a(T)})\|^2$ is integrable on the product
probability space. -/
theorem integrable_norm_gradient_fedDRORandomOutput
    (hSLip : StochLipAssump μ_g h f g gStoch L_f L_h L_g B_f B_g)
    (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g)
    (hK : 0 < K) {T : ℕ} (hT : 0 < T) :
    Integrable (fun q : FedDROHistSpace K b_h b_g Ω_h Ω_g T × Fin T ↦
        ‖gradient (fedCompositeObj h f g)
          (fedDRORandomOutput f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ T q)‖ ^ 2)
      ((fedDROHistMeasure b_h b_g μ_h μ_g T).prod (uniformFinMeasure T hT)) := by
  have hPhi := isLipschitzSmoothScalar_fedCompositeObj hK (hSLip.toLipAssump hVar)
  let G : FedDROHistSpace K b_h b_g Ω_h Ω_g T × Fin T → ℝ := fun q ↦
    ‖gradient (fedCompositeObj h f g)
      (fedDRORandomOutput f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ T q)‖ ^ 2
  have hG_sm : ∀ a : Fin T, StronglyMeasurable
      (fun ω : FedDROHistSpace K b_h b_g Ω_h Ω_g T ↦ G (ω, a)) := fun a ↦
    ((hPhi.continuous_gradient.comp_stronglyMeasurable
      (stronglyMeasurable_fedDROBarX (b_h := b_h) (b_g := b_g) (η := η) (β := β) (I := I)
        (x₀ := x₀) (y₀ := y₀) hSLip hVar a.1)).comp_measurable
      (measurable_fedDROHistPrefix (Nat.le_of_lt a.2))).norm.pow 2
  have hG_sum : G = fun q ↦ ∑ a : Fin T, if q.2 = a then G (q.1, a) else 0 := by
    ext ⟨ω, b⟩
    rw [Finset.sum_eq_single b (fun a _ hab ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hab)
      (fun hb ↦ absurd (Finset.mem_univ b) hb), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hsm : StronglyMeasurable G := by
    rw [hG_sum]
    exact Finset.stronglyMeasurable_fun_sum Finset.univ fun a _ ↦ StronglyMeasurable.ite
      ((measurableSet_singleton a).preimage measurable_snd)
      ((hG_sm a).comp_measurable measurable_fst) stronglyMeasurable_const
  rw [integrable_prod_iff hsm.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun _ ↦ Integrable.of_finite, ?_⟩
  have hnorm_eq : (fun ω ↦ ∫ a : Fin T, ‖G (ω, a)‖ ∂uniformFinMeasure T hT) =
      fun ω ↦ (T : ℝ)⁻¹ * ∑ a : Fin T, G (ω, a) := by
    ext ω; simp_rw [show ∀ a : Fin T, ‖G (ω, a)‖ = G (ω, a) from
      fun a ↦ Real.norm_of_nonneg (sq_nonneg _), integral_uniformFinMeasure hT, smul_eq_mul]
  rw [hnorm_eq]
  exact (integrable_finsetSum Finset.univ fun a _ ↦ integrable_comp_fedDROHistPrefix μ_h μ_g
    (Nat.le_of_lt a.2) (integrable_norm_grad_fedCompositeObj_sq hSLip hVar hK a.1)).const_mul _

/-- Expected squared gradient norm of $\bar{x}^{a(T)}$ equals the trajectory average
$\frac{1}{T} \sum_{t=0}^{T-1} \mathbb{E}\|\nabla \Phi(\bar{x}^t)\|^2$. -/
theorem integral_norm_gradient_fedDRORandomOutput
    (hSLip : StochLipAssump μ_g h f g gStoch L_f L_h L_g B_f B_g)
    (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g)
    (hK : 0 < K) {T : ℕ} (hT : 0 < T) :
    (∫ q : FedDROHistSpace K b_h b_g Ω_h Ω_g T × Fin T,
        ‖gradient (fedCompositeObj h f g)
          (fedDRORandomOutput f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ T q)‖ ^ 2
        ∂((fedDROHistMeasure b_h b_g μ_h μ_g T).prod (uniformFinMeasure T hT))) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖gradient (fedCompositeObj h f g)
          (fedDROBarX (b_h := b_h) (b_g := b_g) f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ t
            ω)‖ ^ 2 ∂(fedDROHistMeasure b_h b_g μ_h μ_g t) := by
  rw [integral_prod_symm _ (integrable_norm_gradient_fedDRORandomOutput (b_h := b_h) (b_g := b_g)
    (η := η) (β := β) (I := I) (x₀ := x₀) (y₀ := y₀) hSLip hVar hK hT)]
  simp_rw [show ∀ a : Fin T, (∫ ω : FedDROHistSpace K b_h b_g Ω_h Ω_g T, ‖gradient
    (fedCompositeObj h f g) (fedDRORandomOutput f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ T
      (ω, a))‖ ^ 2 ∂fedDROHistMeasure b_h b_g μ_h μ_g T) =
    ∫ ω₀, ‖gradient (fedCompositeObj h f g) (fedDROBarX (b_h := b_h) (b_g := b_g) f gradHStoch
      gStoch adjJacGStoch η β I x₀ y₀ a.1 ω₀)‖ ^ 2 ∂fedDROHistMeasure b_h b_g μ_h μ_g a.1 from
    fun a ↦ integral_comp_fedDROHistPrefix μ_h μ_g (Nat.le_of_lt a.2)
      (integrable_norm_grad_fedCompositeObj_sq hSLip hVar hK a.1)]
  exact integral_uniformFinMeasure_real hT fun t ↦ ∫ ω₀, ‖gradient (fedCompositeObj h f g)
    (fedDROBarX (b_h := b_h) (b_g := b_g) f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ t ω₀)‖ ^
      2 ∂fedDROHistMeasure b_h b_g μ_h μ_g t

private lemma isEpsStationaryPoint_fedDRORandomOutput_of_avg_le
    (hSLip : StochLipAssump μ_g h f g gStoch L_f L_h L_g B_f B_g)
    (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g)
    (hK : 0 < K) {T : ℕ} (hT : 0 < T) {ε : ℝ}
    (havg : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖gradient (fedCompositeObj h f g)
          (fedDROBarX (b_h := b_h) (b_g := b_g) f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ t
            ω)‖ ^ 2 ∂(fedDROHistMeasure b_h b_g μ_h μ_g t) ≤ ε) :
    IsEpsStationaryPoint
      ((fedDROHistMeasure b_h b_g μ_h μ_g T).prod (uniformFinMeasure T hT))
      (fedCompositeObj h f g)
      (fedDRORandomOutput f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ T) ε := by
  rw [isEpsStationaryPoint_iff]
  refine ⟨integrable_norm_gradient_fedDRORandomOutput hSLip hVar hK hT, ?_⟩
  rwa [integral_norm_gradient_fedDRORandomOutput hSLip hVar hK hT]

end RandomOutputProps

/-! ## Section 2: Horizon Threshold $T_{\mathrm{th}}$, $\beta$-Threshold, and Rate Constants -/
/-- Horizon threshold $T_{\mathrm{th}}$ ensuring all step-size bounds hold, using
$\max(B_g^2, B_g^4)$ in the second branch denominator (reducing to $B_g^4$ for $1 \le B_g$). -/
noncomputable def fedDROHorizonThresh (b K I : ℕ) (L_f L_h L_g B_f B_g : ℝ) : ℝ :=
  let bK : ℝ := ((b * K : ℕ) : ℝ)
  let L_Phi := phiSmoothConst L_h B_f L_g B_g L_f
  let mBg := max (B_g ^ 2) (B_g ^ 4)
  max (4 * (L_Phi * bK + 8 * B_g ^ 2) ^ 2 / bK)
    (max (B_g ^ 4 * (96 * L_h ^ 2 + 96 * B_f ^ 2 * L_g ^ 2) ^ 2 /
        (bK * (L_h ^ 2 + 2 * B_f ^ 2 * L_g ^ 2 + 4 * mBg * L_f ^ 2) ^ 2))
      ((216 * L_h ^ 2 + 216 * B_f ^ 2 * L_g ^ 2) * (I : ℝ) ^ 2 * bK))
/-- Unfolding lemma for `fedDROHorizonThresh`. -/
theorem fedDROHorizonThresh_def (b K I : ℕ) (L_f L_h L_g B_f B_g : ℝ) :
    fedDROHorizonThresh b K I L_f L_h L_g B_f B_g =
      max (4 * (phiSmoothConst L_h B_f L_g B_g L_f * ((b * K : ℕ) : ℝ) + 8 * B_g ^ 2) ^ 2 /
          ((b * K : ℕ) : ℝ))
        (max (B_g ^ 4 * (96 * L_h ^ 2 + 96 * B_f ^ 2 * L_g ^ 2) ^ 2 /
            (((b * K : ℕ) : ℝ) *
              (L_h ^ 2 + 2 * B_f ^ 2 * L_g ^ 2 + 4 * max (B_g ^ 2) (B_g ^ 4) * L_f ^ 2) ^ 2))
          ((216 * L_h ^ 2 + 216 * B_f ^ 2 * L_g ^ 2) * (I : ℝ) ^ 2 * ((b * K : ℕ) : ℝ))) := by rfl
/-- Simplification of `fedDROHorizonThresh` when $1 \le B_g$. -/
@[simp] theorem fedDROHorizonThresh_of_one_le_bg (b K I : ℕ) (L_f L_h L_g B_f : ℝ) {B_g : ℝ}
    (hBg : 1 ≤ B_g) :
    fedDROHorizonThresh b K I L_f L_h L_g B_f B_g =
      max (4 * (phiSmoothConst L_h B_f L_g B_g L_f * ((b * K : ℕ) : ℝ) + 8 * B_g ^ 2) ^ 2 /
          ((b * K : ℕ) : ℝ))
        (max (B_g ^ 4 * (96 * L_h ^ 2 + 96 * B_f ^ 2 * L_g ^ 2) ^ 2 /
            (((b * K : ℕ) : ℝ) *
              (L_h ^ 2 + 2 * B_f ^ 2 * L_g ^ 2 + 4 * B_g ^ 4 * L_f ^ 2) ^ 2))
          ((216 * L_h ^ 2 + 216 * B_f ^ 2 * L_g ^ 2) * (I : ℝ) ^ 2 * ((b * K : ℕ) : ℝ))) := by
  rw [fedDROHorizonThresh_def, max_eq_right (pow_le_pow_right₀ hBg (by decide))]
/-- Positivity of `fedDROHorizonThresh` under positive problem parameters. -/
theorem fedDROHorizonThresh_pos {b K I : ℕ} (hb : 0 < b) (hK : 0 < K) {L_f L_h L_g B_f B_g : ℝ}
    (hLf : 0 < L_f) (hLh : 0 < L_h) (hLg : 0 < L_g) (hBf : 0 < B_f) (hBg : 0 < B_g) :
    0 < fedDROHorizonThresh b K I L_f L_h L_g B_f B_g := by
  have : (0 : ℝ) < ((b * K : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hb hK)
  have := phiSmoothConst_pos hLh hBf hLg hBg hLf
  rw [fedDROHorizonThresh_def]; exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
/-- Momentum stability threshold $T_\beta = c_\beta^2 |b| K$, ensuring $\beta = c_\beta \eta
\le 1$ and guarding against $\beta > 1$ instability. -/
noncomputable def fedDROBetaThresh (b K : ℕ) (B_g L_f : ℝ) : ℝ :=
  (repairedCBeta B_g L_f) ^ 2 * ((b * K : ℕ) : ℝ)
/-- Unfolding lemma for `fedDROBetaThresh`. -/
theorem fedDROBetaThresh_def (b K : ℕ) (B_g L_f : ℝ) :
    fedDROBetaThresh b K B_g L_f = (repairedCBeta B_g L_f) ^ 2 * ((b * K : ℕ) : ℝ) := by rfl
/-- When $1 \le B_g$, `fedDROBetaThresh` equals $(4 B_g^4 L_f^2)^2 |b| K$. -/
@[simp] theorem fedDROBetaThresh_of_one_le_bg (b K : ℕ) (L_f : ℝ) {B_g : ℝ} (hBg : 1 ≤ B_g) :
    fedDROBetaThresh b K B_g L_f = (4 * B_g ^ 4 * L_f ^ 2) ^ 2 * ((b * K : ℕ) : ℝ) := by
  rw [fedDROBetaThresh_def, repairedCBeta_of_one_le_bg hBg]
/-- Positivity of `fedDROBetaThresh` when $b, K, B_g, L_f > 0$. -/
theorem fedDROBetaThresh_pos {b K : ℕ} (hb : 0 < b) (hK : 0 < K) {B_g L_f : ℝ} (hBg : 0 < B_g)
    (hLf : 0 < L_f) : 0 < fedDROBetaThresh b K B_g L_f := by
  have : (0 : ℝ) < ((b * K : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hb hK)
  have := repairedCBeta_pos hBg hLf; rw [fedDROBetaThresh_def]; positivity
private lemma sqrt_div_le_of_sq_mul_le {a t d : ℝ} (ht : 0 < t) (hd : 0 < d)
    (h : a ≤ d ^ 2 * t) : Real.sqrt (a / t) ≤ d := by
  rw [← Real.sqrt_sq hd.le]; exact Real.sqrt_le_sqrt ((div_le_iff₀ ht).mpr h)
/-- Under $T \ge T_\beta$ and $\eta_0 = \sqrt{|b| K / T}$, we have $c_\beta \eta_0 \le 1$. -/
theorem repairedCBeta_mul_eta_le_one_of_thresh {b K T : ℕ} (hT : 0 < T) {B_g L_f : ℝ}
    (hBg : 0 < B_g) (hLf : 0 < L_f) (hThresh : fedDROBetaThresh b K B_g L_f ≤ (T : ℝ)) :
    repairedCBeta B_g L_f * Real.sqrt (((b * K : ℕ) : ℝ) / (T : ℝ)) ≤ 1 := by
  have hcb := repairedCBeta_pos hBg hLf; rw [fedDROBetaThresh_def] at hThresh
  have hle : Real.sqrt (((b * K : ℕ) : ℝ) / (T : ℝ)) ≤ (repairedCBeta B_g L_f)⁻¹ := by
    refine sqrt_div_le_of_sq_mul_le (Nat.cast_pos.mpr hT) (inv_pos.mpr hcb) ?_
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hcb)]; linarith [hThresh]
  exact (mul_le_mul_of_nonneg_left hle hcb.le).trans_eq (mul_inv_cancel₀ hcb.ne')
/-- Under $T \ge T_{\mathrm{th}}$, $\eta_0 = \sqrt{|b| K / T}$ satisfies the first step-size
bound. -/
theorem eta_le_etaBd1_of_thresh {b K I T : ℕ} (hb : 0 < b) (hK : 0 < K) (hT : 0 < T)
    {L_f L_h L_g B_f B_g : ℝ} (hLf : 0 < L_f) (hLh : 0 < L_h) (hLg : 0 < L_g) (hBf : 0 < B_f)
    (hBg : 0 < B_g) (hThresh : fedDROHorizonThresh b K I L_f L_h L_g B_f B_g ≤ (T : ℝ)) :
    Real.sqrt (((b * K : ℕ) : ℝ) / (T : ℝ)) ≤ ((b : ℝ) * (K : ℝ)) /
      (2 * (phiSmoothConst L_h B_f L_g B_g L_f * ((b : ℝ) * (K : ℝ)) + 8 * B_g ^ 2)) := by
  have hbK : (0 : ℝ) < ((b * K : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hb hK)
  have hLΦ := phiSmoothConst_pos hLh hBf hLg hBg hLf
  have hcast : ((b * K : ℕ) : ℝ) = (b : ℝ) * (K : ℝ) := by push_cast; rfl
  rw [fedDROHorizonThresh_def] at hThresh
  have h1 := (div_le_iff₀ hbK).mp ((le_max_left _ _).trans hThresh)
  refine sqrt_div_le_of_sq_mul_le (Nat.cast_pos.mpr hT) (by rw [← hcast]; positivity) ?_
  rw [← hcast, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg ((b * K : ℕ) : ℝ)]
/-- Under $T \ge T_{\mathrm{th}}$, $\eta_0 = \sqrt{|b| K / T}$ satisfies the second step-size
bound. -/
theorem eta_le_etaBd2_of_thresh {b K I T : ℕ} (hb : 0 < b) (hK : 0 < K) (hT : 0 < T)
    {L_f L_h L_g B_f B_g : ℝ} (hLf : 0 < L_f) (hLh : 0 < L_h) (hLg : 0 < L_g) (hBf : 0 < B_f)
    (hBg : 0 < B_g) (hThresh : fedDROHorizonThresh b K I L_f L_h L_g B_f B_g ≤ (T : ℝ)) :
    Real.sqrt (((b * K : ℕ) : ℝ) / (T : ℝ)) ≤ (((b : ℝ) * (K : ℝ)) *
        (L_h ^ 2 + 2 * B_f ^ 2 * L_g ^ 2 + 4 * max (B_g ^ 2) (B_g ^ 4) * L_f ^ 2)) /
      (B_g ^ 2 * (96 * L_h ^ 2 + 96 * B_f ^ 2 * L_g ^ 2)) := by
  have hbK : (0 : ℝ) < ((b * K : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hb hK)
  have hm : 0 ≤ max (B_g ^ 2) (B_g ^ 4) := le_max_of_le_left (sq_nonneg B_g)
  have hden : 0 < B_g ^ 2 * (96 * L_h ^ 2 + 96 * B_f ^ 2 * L_g ^ 2) := by positivity
  rw [fedDROHorizonThresh_def] at hThresh
  have h2 := (div_le_iff₀ (by positivity)).mp
    (((le_max_left _ _).trans (le_max_right _ _)).trans hThresh)
  have hcast : ((b * K : ℕ) : ℝ) = (b : ℝ) * (K : ℝ) := by push_cast; rfl
  refine sqrt_div_le_of_sq_mul_le (Nat.cast_pos.mpr hT) (by rw [← hcast]; positivity) ?_
  rw [← hcast, div_pow, mul_pow, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hden),
    show (B_g ^ 2 * (96 * L_h ^ 2 + 96 * B_f ^ 2 * L_g ^ 2)) ^ 2 =
      B_g ^ 4 * (96 * L_h ^ 2 + 96 * B_f ^ 2 * L_g ^ 2) ^ 2 by ring]
  exact (mul_le_mul_of_nonneg_left h2 hbK.le).trans_eq (by ring)
/-- Under $T \ge T_{\mathrm{th}}$, $\eta_0 = \sqrt{|b| K / T}$ satisfies the client-drift
step-size bound $\eta_0 \le \big(3 I \sqrt{24 L_h^2 + 24 B_f^2 L_g^2}\big)^{-1}$. -/
theorem eta_le_etaBdD_of_thresh {b K I T : ℕ} (hb : 0 < b) (hK : 0 < K) (hI : 0 < I) (hT : 0 < T)
    {L_f L_h L_g B_f B_g : ℝ} (hLh : 0 < L_h)
    (hThresh : fedDROHorizonThresh b K I L_f L_h L_g B_f B_g ≤ (T : ℝ)) :
    Real.sqrt (((b * K : ℕ) : ℝ) / (T : ℝ)) ≤
      1 / (3 * (I : ℝ) * Real.sqrt (24 * L_h ^ 2 + 24 * B_f ^ 2 * L_g ^ 2)) := by
  have hbK : (0 : ℝ) < ((b * K : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hb hK)
  have hIpos : (0 : ℝ) < (I : ℝ) := Nat.cast_pos.mpr hI
  have hM : 0 < 24 * L_h ^ 2 + 24 * B_f ^ 2 * L_g ^ 2 := by positivity
  have hden : 0 < 3 * (I : ℝ) * Real.sqrt (24 * L_h ^ 2 + 24 * B_f ^ 2 * L_g ^ 2) := by positivity
  rw [fedDROHorizonThresh_def] at hThresh
  have h3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hThresh
  refine sqrt_div_le_of_sq_mul_le (Nat.cast_pos.mpr hT) (one_div_pos.mpr hden) ?_
  rw [one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hden), mul_pow, mul_pow,
    Real.sq_sqrt hM.le]; linarith [h3]
/-- Rate prefactor $\mathcal{C}(|b|, K, T, I) = \max\big\{\frac{|b| K (I - 1)^2}{T},
\frac{1}{\sqrt{|b| K T}}\big\}$. -/
noncomputable def fedDRORateCoeff (b K T I : ℕ) : ℝ :=
  max ((((b * K : ℕ) : ℝ) * ((I : ℝ) - 1) ^ 2) / (T : ℝ))
    (1 / Real.sqrt (((b * K : ℕ) : ℝ) * (T : ℝ)))
/-- Unfolding lemma for `fedDRORateCoeff`. -/
theorem fedDRORateCoeff_def (b K T I : ℕ) : fedDRORateCoeff b K T I =
    max ((((b * K : ℕ) : ℝ) * ((I : ℝ) - 1) ^ 2) / (T : ℝ))
      (1 / Real.sqrt (((b * K : ℕ) : ℝ) * (T : ℝ))) := by rfl
/-- Nonnegativity of `fedDRORateCoeff`. -/
theorem fedDRORateCoeff_nonneg (b K T I : ℕ) : 0 ≤ fedDRORateCoeff b K T I :=
  le_trans (by positivity) (le_max_right _ _)
/-- Positivity of `fedDRORateCoeff` when $b, K, T > 0$. -/
theorem fedDRORateCoeff_pos {b K T : ℕ} (hb : 0 < b) (hK : 0 < K) (hT : 0 < T) (I : ℕ) :
    0 < fedDRORateCoeff b K T I := by
  have : 0 < ((b * K : ℕ) : ℝ) * (T : ℝ) := by positivity
  exact lt_of_lt_of_le (by positivity) (le_max_right _ _)
/-- When $I = 1$ and $b, K, T > 0$, `fedDRORateCoeff` reduces to $(|b| K T)^{-1/2}$. -/
@[simp] theorem fedDRORateCoeff_one {b K T : ℕ} (hb : 0 < b) (hK : 0 < K) (hT : 0 < T) :
    fedDRORateCoeff b K T 1 = 1 / Real.sqrt (((b * K : ℕ) : ℝ) * (T : ℝ)) := by
  have : 0 < ((b * K : ℕ) : ℝ) * (T : ℝ) := by positivity
  rw [fedDRORateCoeff_def, max_eq_right_iff]
  simp only [Nat.cast_one, sub_self, zero_pow two_ne_zero, mul_zero, zero_div]
  positivity
/-- Variance constant $C_{\sigma_h} = 2 \bar{L}_{f,g} + 4 L_\Phi + 8 B_g^2$. -/
noncomputable def fedDROConstSigmaH (L_h B_f L_g B_g L_f : ℝ) : ℝ :=
  2 * barLfg L_h B_f L_g B_g L_f + 4 * phiSmoothConst L_h B_f L_g B_g L_f + 8 * B_g ^ 2
/-- Unfolding lemma for `fedDROConstSigmaH`. -/
theorem fedDROConstSigmaH_def (L_h B_f L_g B_g L_f : ℝ) : fedDROConstSigmaH L_h B_f L_g B_g L_f =
    2 * barLfg L_h B_f L_g B_g L_f + 4 * phiSmoothConst L_h B_f L_g B_g L_f + 8 * B_g ^ 2 := by rfl
/-- Reduction of `fedDROConstSigmaH` when $1 \le B_g$. -/
@[simp] theorem fedDROConstSigmaH_of_one_le_bg {B_g : ℝ} (hBg : 1 ≤ B_g) (L_h B_f L_g L_f : ℝ) :
    fedDROConstSigmaH L_h B_f L_g B_g L_f = 2 * (10 * L_h ^ 2 + B_f ^ 2 * L_g ^ 2 +
      40 * B_g ^ 4 * L_f ^ 2) + 4 * phiSmoothConst L_h B_f L_g B_g L_f + 8 * B_g ^ 2 := by
  rw [fedDROConstSigmaH_def, barLfg_of_one_le_bg hBg]
/-- Positivity of `fedDROConstSigmaH` under positive smoothness and Lipschitz bounds. -/
theorem fedDROConstSigmaH_pos {L_h B_f L_g B_g L_f : ℝ} (hLh : 0 < L_h) (hBf : 0 < B_f)
    (hLg : 0 < L_g) (hBg : 0 < B_g) (hLf : 0 < L_f) :
    0 < fedDROConstSigmaH L_h B_f L_g B_g L_f := by
  have := barLfg_pos (B_f := B_f) (L_g := L_g) (B_g := B_g) (L_f := L_f) hLh
  have := phiSmoothConst_pos hLh hBf hLg hBg hLf; rw [fedDROConstSigmaH_def]; positivity
/-- Variance constant $C_{\sigma_g} = 2 B_f^2 \bar{L}_{f,g} + 4 L_\Phi B_f^2 + 4 c_\beta^2 + 8
B_f^2 B_g^2$. -/
noncomputable def fedDROConstSigmaG (L_h B_f L_g B_g L_f : ℝ) : ℝ :=
  2 * B_f ^ 2 * barLfg L_h B_f L_g B_g L_f + 4 * phiSmoothConst L_h B_f L_g B_g L_f * B_f ^ 2 +
    4 * (repairedCBeta B_g L_f) ^ 2 + 8 * B_f ^ 2 * B_g ^ 2
/-- Unfolding lemma for `fedDROConstSigmaG`. -/
theorem fedDROConstSigmaG_def (L_h B_f L_g B_g L_f : ℝ) : fedDROConstSigmaG L_h B_f L_g B_g L_f =
    2 * B_f ^ 2 * barLfg L_h B_f L_g B_g L_f + 4 * phiSmoothConst L_h B_f L_g B_g L_f * B_f ^ 2 +
      4 * (repairedCBeta B_g L_f) ^ 2 + 8 * B_f ^ 2 * B_g ^ 2 := by rfl
/-- Reduction of `fedDROConstSigmaG` when $1 \le B_g$. -/
@[simp] theorem fedDROConstSigmaG_of_one_le_bg {B_g : ℝ} (hBg : 1 ≤ B_g) (L_h B_f L_g L_f : ℝ) :
    fedDROConstSigmaG L_h B_f L_g B_g L_f = 2 * B_f ^ 2 * (10 * L_h ^ 2 + B_f ^ 2 * L_g ^ 2 +
      40 * B_g ^ 4 * L_f ^ 2) + 4 * phiSmoothConst L_h B_f L_g B_g L_f * B_f ^ 2 +
      4 * (4 * B_g ^ 4 * L_f ^ 2) ^ 2 + 8 * B_f ^ 2 * B_g ^ 2 := by
  rw [fedDROConstSigmaG_def, barLfg_of_one_le_bg hBg, repairedCBeta_of_one_le_bg hBg]
/-- Positivity of `fedDROConstSigmaG` under positive smoothness and Lipschitz bounds. -/
theorem fedDROConstSigmaG_pos {L_h B_f L_g B_g L_f : ℝ} (hLh : 0 < L_h) (hBf : 0 < B_f)
    (hLg : 0 < L_g) (hBg : 0 < B_g) (hLf : 0 < L_f) :
    0 < fedDROConstSigmaG L_h B_f L_g B_g L_f := by
  have := barLfg_pos (B_f := B_f) (L_g := L_g) (B_g := B_g) (L_f := L_f) hLh
  have := phiSmoothConst_pos hLh hBf hLg hBg hLf; have := repairedCBeta_pos hBg hLf
  rw [fedDROConstSigmaG_def]; positivity
/-- Heterogeneity constant $C_{\Delta_h} = 6 \bar{L}_{f,g} + 96 B_g^2$. -/
noncomputable def fedDROConstDeltaH (L_h B_f L_g B_g L_f : ℝ) : ℝ :=
  6 * barLfg L_h B_f L_g B_g L_f + 96 * B_g ^ 2
/-- Unfolding lemma for `fedDROConstDeltaH`. -/
theorem fedDROConstDeltaH_def (L_h B_f L_g B_g L_f : ℝ) : fedDROConstDeltaH L_h B_f L_g B_g L_f =
    6 * barLfg L_h B_f L_g B_g L_f + 96 * B_g ^ 2 := by rfl
/-- Reduction of `fedDROConstDeltaH` when $1 \le B_g$. -/
@[simp] theorem fedDROConstDeltaH_of_one_le_bg {B_g : ℝ} (hBg : 1 ≤ B_g) (L_h B_f L_g L_f : ℝ) :
    fedDROConstDeltaH L_h B_f L_g B_g L_f =
      6 * (10 * L_h ^ 2 + B_f ^ 2 * L_g ^ 2 + 40 * B_g ^ 4 * L_f ^ 2) + 96 * B_g ^ 2 := by
  rw [fedDROConstDeltaH_def, barLfg_of_one_le_bg hBg]
/-- Positivity of `fedDROConstDeltaH` when $L_h, B_g > 0$. -/
theorem fedDROConstDeltaH_pos {L_h : ℝ} (hLh : 0 < L_h) (B_f L_g : ℝ) {B_g : ℝ} (hBg : 0 < B_g)
    (L_f : ℝ) : 0 < fedDROConstDeltaH L_h B_f L_g B_g L_f := by
  have := barLfg_pos (B_f := B_f) (L_g := L_g) (B_g := B_g) (L_f := L_f) hLh
  rw [fedDROConstDeltaH_def]; positivity
/-- Heterogeneity constant $C_{\Delta_g} = 6 B_f^2 \bar{L}_{f,g} + 96 B_f^2 B_g^2$. -/
noncomputable def fedDROConstDeltaG (L_h B_f L_g B_g L_f : ℝ) : ℝ :=
  6 * B_f ^ 2 * barLfg L_h B_f L_g B_g L_f + 96 * B_f ^ 2 * B_g ^ 2
/-- Unfolding lemma for `fedDROConstDeltaG`. -/
theorem fedDROConstDeltaG_def (L_h B_f L_g B_g L_f : ℝ) : fedDROConstDeltaG L_h B_f L_g B_g L_f =
    6 * B_f ^ 2 * barLfg L_h B_f L_g B_g L_f + 96 * B_f ^ 2 * B_g ^ 2 := by rfl
/-- Reduction of `fedDROConstDeltaG` when $1 \le B_g$. -/
@[simp] theorem fedDROConstDeltaG_of_one_le_bg {B_g : ℝ} (hBg : 1 ≤ B_g) (L_h B_f L_g L_f : ℝ) :
    fedDROConstDeltaG L_h B_f L_g B_g L_f = 6 * B_f ^ 2 * (10 * L_h ^ 2 + B_f ^ 2 * L_g ^ 2 +
      40 * B_g ^ 4 * L_f ^ 2) + 96 * B_f ^ 2 * B_g ^ 2 := by
  rw [fedDROConstDeltaG_def, barLfg_of_one_le_bg hBg]
/-- Positivity of `fedDROConstDeltaG` when $L_h, B_f, B_g > 0$. -/
theorem fedDROConstDeltaG_pos {L_h B_f : ℝ} (hLh : 0 < L_h) (hBf : 0 < B_f) (L_g : ℝ) {B_g : ℝ}
    (hBg : 0 < B_g) (L_f : ℝ) : 0 < fedDROConstDeltaG L_h B_f L_g B_g L_f := by
  have := barLfg_pos (B_f := B_f) (L_g := L_g) (B_g := B_g) (L_f := L_f) hLh
  rw [fedDROConstDeltaG_def]; positivity
/-! ## Section 3: Uncollapsed, Collapsed, and Deterministic Convergence Theorems -/

section ConvergenceTheorems
variable {K d d_g b : ℕ} {Ω_h : Type u₁} {Ω_g : Type u₂}
  [MeasurableSpace Ω_h] [MeasurableSpace Ω_g]
  {μ_h : Fin K → Measure Ω_h} {μ_g : Fin K → Measure Ω_g}
  [∀ k, IsProbabilityMeasure (μ_h k)] [∀ k, IsProbabilityMeasure (μ_g k)]
  {h : Fin K → ℝ^d → ℝ} {f : ℝ^d_g → ℝ} {g : Fin K → ℝ^d → ℝ^d_g}
  {gradHStoch : Fin K → ℝ^d → Ω_h → ℝ^d} {gStoch : Fin K → ℝ^d → Ω_g → ℝ^d_g}
  {adjJacGStoch : Fin K → ℝ^d → Ω_g → (ℝ^d_g →L[ℝ] ℝ^d)}
  {L_f L_h L_g B_f B_g σ_h σ_g Δ_h Δ_g Φ_low : ℝ}
  {η β : ℕ → ℝ} {I T : ℕ} {x₀ : ℝ^d} {y₀ : ℝ^d_g}

local notation "compObj" => fedCompositeObj h f g
local notation "histMeas" => fedDROHistMeasure b b μ_h μ_g

omit [MeasurableSpace Ω_h] [MeasurableSpace Ω_g] [∀ k, IsProbabilityMeasure (μ_h k)]
  [∀ k, IsProbabilityMeasure (μ_g k)] in
private lemma eta_mul_div_identities (hb : 0 < b) (hK : 0 < K) (hT : 0 < T) :
    let bK : ℝ := ((b * K : ℕ) : ℝ); let η₀ := Real.sqrt (bK / (T : ℝ))
    0 < η₀ ∧ (η₀ / 2) * (T : ℝ) = Real.sqrt (bK * (T : ℝ)) / 2 ∧
      η₀ * (T : ℝ) = Real.sqrt (bK * (T : ℝ)) ∧ η₀ ^ 2 = bK / (T : ℝ) := by
  intro bK η₀
  have hbK : 0 < bK := Nat.cast_pos.mpr (Nat.mul_pos hb hK)
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hη : 0 < η₀ := Real.sqrt_pos.mpr (div_pos hbK hTpos)
  have hsq : η₀ ^ 2 = bK / (T : ℝ) := Real.sq_sqrt (div_pos hbK hTpos).le
  have hmul : η₀ * (T : ℝ) = Real.sqrt (bK * (T : ℝ)) :=
    (sq_eq_sq₀ (mul_nonneg hη.le hTpos.le) (Real.sqrt_nonneg _)).mp
      (by rw [mul_pow, hsq, Real.sq_sqrt (mul_pos hbK hTpos).le]; field_simp [hTpos.ne'])
  exact ⟨hη, by rw [div_mul_eq_mul_div, hmul], hmul, hsq⟩
private lemma fedDROPotVal_ge_low (hSLip : StochLipAssump μ_g h f g gStoch L_f L_h L_g B_f B_g)
    (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g)
    (hK : 0 < K) (hΦ_low : ∀ x, Φ_low ≤ compObj x) (t : ℕ) :
    Φ_low ≤ fedDROPotVal b b f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ μ_h μ_g h g t := by
  rw [fedDROPotVal_def, potentialFn_def]
  have hi : Integrable (fun ω ↦ compObj (clientAverage (fedDROX (b_h := b) (b_g := b) f
      gradHStoch gStoch adjJacGStoch η β I x₀ y₀ t ω))) (histMeas t) := by
    simpa only [← fedDROBarX_def] using integrable_fedCompositeObj_barX hSLip hVar hK t
  have h1 : Φ_low ≤ ∫ ω, compObj (clientAverage (fedDROX (b_h := b) (b_g := b) f gradHStoch
      gStoch adjJacGStoch η β I x₀ y₀ t ω)) ∂histMeas t :=
    (by rw [integral_const, probReal_univ, one_smul] : Φ_low = _).trans_le
      (integral_mono (integrable_const _) hi fun ω ↦ hΦ_low _)
  linarith [show 0 ≤ ∫ ω, ‖fedDROBarY (b_h := b) (b_g := b) f gradHStoch gStoch adjJacGStoch η β I
    x₀ y₀ t ω - clientAverage (fun k ↦ g k (fedDROX (b_h := b) (b_g := b) f gradHStoch gStoch
      adjJacGStoch η β I x₀ y₀ t ω k))‖ ^ 2 ∂histMeas t from integral_nonneg fun _ ↦ sq_nonneg _]
omit [MeasurableSpace Ω_h] [MeasurableSpace Ω_g] [∀ k, IsProbabilityMeasure (μ_h k)]
  [∀ k, IsProbabilityMeasure (μ_g k)] in
private lemma init_rhs_div_identity {b K T : ℕ} (hb : 0 < b) (hK : 0 < K) (hT : 0 < T)
    (Δ_pot : ℝ) : ((Real.sqrt (((b * K : ℕ) : ℝ) / (T : ℝ)) / 2) * (T : ℝ)) *
      (2 * Δ_pot / Real.sqrt (((b * K : ℕ) : ℝ) * (T : ℝ))) = Δ_pot := by
  obtain ⟨_, hden, _, _⟩ := eta_mul_div_identities (b := b) (K := K) (T := T) hb hK hT
  have hsq : 0 < Real.sqrt (((b * K : ℕ) : ℝ) * (T : ℝ)) := by positivity
  rw [hden]; field_simp [hsq.ne']
omit [MeasurableSpace Ω_h] [MeasurableSpace Ω_g] [∀ k, IsProbabilityMeasure (μ_h k)]
  [∀ k, IsProbabilityMeasure (μ_g k)] in
private lemma appG_rhs_div_identity {b K T I : ℕ} (hb : 0 < b) (hK : 0 < K) (hT : 0 < T)
    (L LΦ cB B_f B_g σ_h σ_g Δ_h Δ_g : ℝ) :
    let bK : ℝ := ((b * K : ℕ) : ℝ); let η₀ := Real.sqrt (bK / (T : ℝ))
    let I1 := ((I : ℝ) - 1) ^ 2
    ((η₀ / 2) * (T : ℝ)) *
        (((K : ℝ) * I1 / (T : ℝ)) * (2 * L * σ_h ^ 2 + 2 * B_f ^ 2 * L * σ_g ^ 2) +
          (1 / Real.sqrt (bK * (T : ℝ))) * ((4 * LΦ + 8 * B_g ^ 2) * σ_h ^ 2 +
            (4 * LΦ * B_f ^ 2 + 4 * cB ^ 2 + 8 * B_f ^ 2 * B_g ^ 2) * σ_g ^ 2) +
          (bK * I1 / (T : ℝ)) * (6 * L * Δ_h ^ 2 + 6 * B_f ^ 2 * L * Δ_g ^ 2) +
          (1 / Real.sqrt (bK * (T : ℝ))) * (96 * B_g ^ 2 * Δ_h ^ 2 +
            96 * B_f ^ 2 * B_g ^ 2 * Δ_g ^ 2)) =
      η₀ ^ 3 * I1 * (L / (b : ℝ)) * σ_h ^ 2 * (T : ℝ) +
        (2 * η₀ ^ 2 * LΦ * σ_h ^ 2 / ((K : ℝ) * (b : ℝ))) * (T : ℝ) +
        (4 * η₀ ^ 2 * B_g ^ 2 * σ_h ^ 2 / ((b : ℝ) * (K : ℝ))) * (T : ℝ) +
        η₀ ^ 3 * I1 * (B_f ^ 2 * L / (b : ℝ)) * σ_g ^ 2 * (T : ℝ) +
        (2 * η₀ ^ 2 * LΦ * B_f ^ 2 * σ_g ^ 2 / ((b : ℝ) * (K : ℝ))) * (T : ℝ) +
        (η₀ ^ 2 * (2 * cB ^ 2 + 4 * B_f ^ 2 * B_g ^ 2) * σ_g ^ 2 / ((b : ℝ) * (K : ℝ))) *
          (T : ℝ) + η₀ ^ 3 * I1 * (3 * L) * Δ_h ^ 2 * (T : ℝ) +
        (48 * η₀ ^ 2 * B_g ^ 2 * Δ_h ^ 2 / ((b : ℝ) * (K : ℝ))) * (T : ℝ) +
        η₀ ^ 3 * I1 * (3 * B_f ^ 2 * L) * Δ_g ^ 2 * (T : ℝ) +
        (48 * η₀ ^ 2 * B_f ^ 2 * B_g ^ 2 * Δ_g ^ 2 / ((b : ℝ) * (K : ℝ))) * (T : ℝ) := by
  intro bK η₀ I1
  obtain ⟨hη, hden, hmul, hsq⟩ := eta_mul_div_identities (b := b) (K := K) (T := T) hb hK hT
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hη2T : (b : ℝ) * (K : ℝ) = η₀ ^ 2 * (T : ℝ) := by
    have hsq' : η₀ ^ 2 = ((b * K : ℕ) : ℝ) / (T : ℝ) := hsq
    rw [hsq', Nat.cast_mul, div_mul_cancel₀ _ hT_ne]
  rw [hden, ← hmul, show bK = (b : ℝ) * (K : ℝ) from by dsimp only [bK]; push_cast; rfl]
  field_simp [hb_ne, hK_ne, hT_ne, hη.ne']
  rw [show (K : ℝ) * (b : ℝ) = (b : ℝ) * (K : ℝ) from mul_comm _ _, hη2T]; ring
omit [MeasurableSpace Ω_h] [MeasurableSpace Ω_g] [∀ k, IsProbabilityMeasure (μ_h k)]
  [∀ k, IsProbabilityMeasure (μ_g k)] in
private lemma sync_rhs_div_identity {b K T I : ℕ} (hb : 0 < b) (hK : 0 < K) (hI : 0 < I)
    (hT : 0 < T) (C : ℝ) :
    let bK : ℝ := ((b * K : ℕ) : ℝ); let η₀ := Real.sqrt (bK / (T : ℝ))
    let I1 := ((I : ℝ) - 1) ^ 2
    ((η₀ / 2) * (T : ℝ)) * ((2 * I1 / ((I : ℝ) * Real.sqrt (bK * (T : ℝ)))) * C) =
      η₀ ^ 2 * I1 / ((b : ℝ) * (K : ℝ) * (I : ℝ)) * C * (T : ℝ) := by
  intro bK η₀ I1
  obtain ⟨hη, hden, hmul, hsq⟩ := eta_mul_div_identities (b := b) (K := K) (T := T) hb hK hT
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hη2T : η₀ ^ 2 * (T : ℝ) = (b : ℝ) * (K : ℝ) := by
    have hsq' : η₀ ^ 2 = ((b * K : ℕ) : ℝ) / (T : ℝ) := hsq
    rw [hsq', Nat.cast_mul, div_mul_cancel₀ _ hT_ne]
  rw [hden, ← hmul]; field_simp [hb.ne', hK.ne', hI.ne', hT_ne, hη.ne']
  rw [mul_assoc (I1 * C), ← hη2T]; ring
omit [MeasurableSpace Ω_h] [MeasurableSpace Ω_g] [∀ k, IsProbabilityMeasure (μ_h k)]
  [∀ k, IsProbabilityMeasure (μ_g k)] in
private lemma appG_le_thm5_rhs {b K T I : ℕ} (hb : 0 < b)
    (L_f L_h L_g B_f B_g σ_h σ_g Δ_h Δ_g : ℝ)
    (hLf : 0 < L_f) (hLh : 0 < L_h) (hLg : 0 < L_g) (hBf : 0 < B_f) (hBg : 0 < B_g) :
    let bK : ℝ := ((b * K : ℕ) : ℝ); let L := barLfg L_h B_f L_g B_g L_f
    let LΦ := phiSmoothConst L_h B_f L_g B_g L_f; let cB := repairedCBeta B_g L_f
    let I1 := ((I : ℝ) - 1) ^ 2
    ((K : ℝ) * I1 / (T : ℝ)) * (2 * L * σ_h ^ 2 + 2 * B_f ^ 2 * L * σ_g ^ 2) +
        (1 / Real.sqrt (bK * (T : ℝ))) * ((4 * LΦ + 8 * B_g ^ 2) * σ_h ^ 2 +
          (4 * LΦ * B_f ^ 2 + 4 * cB ^ 2 + 8 * B_f ^ 2 * B_g ^ 2) * σ_g ^ 2) +
        (bK * I1 / (T : ℝ)) * (6 * L * Δ_h ^ 2 + 6 * B_f ^ 2 * L * Δ_g ^ 2) +
        (1 / Real.sqrt (bK * (T : ℝ))) * (96 * B_g ^ 2 * Δ_h ^ 2 +
          96 * B_f ^ 2 * B_g ^ 2 * Δ_g ^ 2) ≤
      fedDRORateCoeff b K T I * (fedDROConstSigmaH L_h B_f L_g B_g L_f * σ_h ^ 2 +
          fedDROConstSigmaG L_h B_f L_g B_g L_f * σ_g ^ 2) +
        fedDRORateCoeff b K T I * (fedDROConstDeltaH L_h B_f L_g B_g L_f * Δ_h ^ 2 +
          fedDROConstDeltaG L_h B_f L_g B_g L_f * Δ_g ^ 2) := by
  intro bK L LΦ cB I1
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb
  have := barLfg_pos (B_f := B_f) (L_g := L_g) (B_g := B_g) (L_f := L_f) hLh
  have := phiSmoothConst_pos hLh hBf hLg hBg hLf; have := repairedCBeta_pos hBg hLf
  have hC1 : (K : ℝ) * I1 / (T : ℝ) ≤ fedDRORateCoeff b K T I :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by
      simpa only [Nat.cast_mul] using le_mul_of_one_le_left (Nat.cast_nonneg K) hb1)
      (sq_nonneg _)) (Nat.cast_nonneg T)).trans (le_max_left _ _)
  have hC2 : bK * I1 / (T : ℝ) ≤ fedDRORateCoeff b K T I := by
    rw [fedDRORateCoeff_def]; exact le_max_left _ _
  have hC3 : 1 / Real.sqrt (bK * (T : ℝ)) ≤ fedDRORateCoeff b K T I := by
    rw [fedDRORateCoeff_def]; exact le_max_right _ _
  have hm1 := mul_le_mul_of_nonneg_right hC1 (by positivity : 0 ≤ 2 * L * σ_h ^ 2 +
    2 * B_f ^ 2 * L * σ_g ^ 2)
  have hm2 := mul_le_mul_of_nonneg_right hC3 (by positivity : 0 ≤ (4 * LΦ + 8 * B_g ^ 2) *
    σ_h ^ 2 + (4 * LΦ * B_f ^ 2 + 4 * cB ^ 2 + 8 * B_f ^ 2 * B_g ^ 2) * σ_g ^ 2)
  have hm3 := mul_le_mul_of_nonneg_right hC2 (by positivity : 0 ≤ 6 * L * Δ_h ^ 2 +
    6 * B_f ^ 2 * L * Δ_g ^ 2)
  have hm4 := mul_le_mul_of_nonneg_right hC3 (by positivity : 0 ≤ 96 * B_g ^ 2 * Δ_h ^ 2 +
    96 * B_f ^ 2 * B_g ^ 2 * Δ_g ^ 2)
  dsimp only [bK, L, LΦ, cB, I1] at hm1 hm2 hm3 hm4 ⊢
  rw [fedDROConstSigmaH_def, fedDROConstSigmaG_def, fedDROConstDeltaH_def, fedDROConstDeltaG_def]
  linarith

private lemma convergence_avg_of_telescope (hK : 0 < K) (hb : 0 < b) (hT : 0 < T)
    (hSLip : StochLipAssump μ_g h f g gStoch L_f L_h L_g B_f B_g)
    (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g)
    (hΦ_low : ∀ x, Φ_low ≤ compObj x) {rhsCore syncRHS telCore syncTerm : ℝ}
    (htel : fedDROPotVal b b f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ μ_h μ_g h g T -
        fedDROPotVal b b f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ μ_h μ_g h g 0 ≤
      -(Real.sqrt (((b * K : ℕ) : ℝ) / (T : ℝ)) / 2) * (∑ t ∈ Finset.range T, ∫ ω,
          ‖gradient compObj (fedDROBarX (b_h := b) (b_g := b) f gradHStoch gStoch adjJacGStoch η
            β I x₀ y₀ t ω)‖ ^ 2 ∂(histMeas t)) + telCore + syncTerm)
    (hCore : ((Real.sqrt (((b * K : ℕ) : ℝ) / (T : ℝ)) / 2) * (T : ℝ)) * rhsCore = telCore)
    (hSync : ((Real.sqrt (((b * K : ℕ) : ℝ) / (T : ℝ)) / 2) * (T : ℝ)) * syncRHS = syncTerm) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient compObj (fedDROBarX (b_h := b) (b_g := b)
        f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ t ω)‖ ^ 2 ∂(histMeas t) ≤
      2 * (compObj x₀ - Φ_low + ‖y₀ - globalInnerObj g x₀‖ ^ 2) /
          Real.sqrt (((b * K : ℕ) : ℝ) * (T : ℝ)) + rhsCore + syncRHS := by
  let η₀ := Real.sqrt (((b * K : ℕ) : ℝ) / (T : ℝ))
  obtain ⟨hη₀, _, _, _⟩ := eta_mul_div_identities (b := b) (K := K) (T := T) hb hK hT
  have hVlow := fedDROPotVal_ge_low (b := b) (η := η) (β := β) (I := I) (x₀ := x₀) (y₀ := y₀)
    hSLip hVar hK hΦ_low T
  have hV0 := fedDROPotVal_zero (b_h := b) (b_g := b) (f := f) (gradHStoch := gradHStoch)
    (gStoch := gStoch) (adjJacGStoch := adjJacGStoch) (η := η) (β := β) (I := I) (x₀ := x₀)
    (y₀ := y₀) (μ_h := μ_h) (μ_g := μ_g) (h := h) (g := g) hK
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hInit := init_rhs_div_identity (b := b) (K := K) (T := T) hb hK hT
    (compObj x₀ - Φ_low + ‖y₀ - globalInnerObj g x₀‖ ^ 2)
  let S : ℝ := ∑ t ∈ Finset.range T, ∫ ω, ‖gradient compObj (fedDROBarX (b_h := b) (b_g := b) f
    gradHStoch gStoch adjJacGStoch η β I x₀ y₀ t ω)‖ ^ 2 ∂(histMeas t)
  have hS : (η₀ / 2) * S ≤ ((η₀ / 2) * (T : ℝ)) *
      (2 * (compObj x₀ - Φ_low + ‖y₀ - globalInnerObj g x₀‖ ^ 2) /
        Real.sqrt (((b * K : ℕ) : ℝ) * (T : ℝ)) + rhsCore + syncRHS) := by
    dsimp only [η₀] at htel ⊢
    rw [mul_add, mul_add, hInit, hCore, hSync]; linarith [htel, hVlow, hV0]
  have hdiv := (div_le_iff₀ (mul_pos (half_pos hη₀) hTpos)).mpr (hS.trans_eq (mul_comm _ _))
  rwa [show ((η₀ / 2) * S) / ((η₀ / 2) * (T : ℝ)) = (T : ℝ)⁻¹ * S by
    dsimp only [η₀]; field_simp [hη₀.ne', hTpos.ne']] at hdiv

private lemma avg_and_stat_of_le
    (hSLip : StochLipAssump μ_g h f g gStoch L_f L_h L_g B_f B_g)
    (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g)
    (hK : 0 < K) (hT : 0 < T) {r₁ r₂ : ℝ}
    (h1 : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient compObj (fedDROBarX (b_h := b)
        (b_g := b) f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ t ω)‖ ^ 2 ∂(histMeas t) ≤ r₁)
    (h12 : r₁ ≤ r₂) :
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient compObj (fedDROBarX (b_h := b) (b_g := b)
        f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ t ω)‖ ^ 2 ∂(histMeas t) ≤ r₂) ∧
      IsEpsStationaryPoint ((histMeas T).prod (uniformFinMeasure T hT)) compObj
        (fedDRORandomOutput f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ T) r₂ :=
  let havg := h1.trans h12
  ⟨havg, isEpsStationaryPoint_fedDRORandomOutput_of_avg_le hSLip hVar hK hT havg⟩

/-- Uncollapsed convergence bound for `FedDRO` under `IsStateIndepInnerNoise` for all $T > 0$
and $B_g > 0$ when $T \ge \max(T_{\mathrm{th}}, T_\beta)$. -/
theorem fedDRO_convergence_stateIndep
    (hK : 0 < K) (hb : 0 < b) (hI : 0 < I) (hT : 0 < T)
    (hIndep : IsStateIndepInnerNoise g gStoch)
    (hη : ∀ r, η r = Real.sqrt (((b * K : ℕ) : ℝ) / (T : ℝ)))
    (hβ : ∀ r, β r = repairedCBeta B_g L_f * η r)
    (hThresh : max (fedDROHorizonThresh b K I L_f L_h L_g B_f B_g)
      (fedDROBetaThresh b K B_g L_f) ≤ (T : ℝ))
    (hSLip : StochLipAssump μ_g h f g gStoch L_f L_h L_g B_f B_g)
    (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g)
    (hHet : BoundedHeteroAssump h g Δ_h Δ_g)
    (hΦ_low : ∀ x, Φ_low ≤ compObj x) :
    let rhs :=
      2 * (compObj x₀ - Φ_low + ‖y₀ - globalInnerObj g x₀‖ ^ 2) /
          Real.sqrt (((b * K : ℕ) : ℝ) * (T : ℝ)) +
        ((K : ℝ) * ((I : ℝ) - 1) ^ 2 / (T : ℝ)) * (2 * barLfg L_h B_f L_g B_g L_f * σ_h ^ 2 +
            2 * B_f ^ 2 * barLfg L_h B_f L_g B_g L_f * σ_g ^ 2) +
        (1 / Real.sqrt (((b * K : ℕ) : ℝ) * (T : ℝ))) *
          ((4 * phiSmoothConst L_h B_f L_g B_g L_f + 8 * B_g ^ 2) * σ_h ^ 2 +
            (4 * phiSmoothConst L_h B_f L_g B_g L_f * B_f ^ 2 +
              4 * (repairedCBeta B_g L_f) ^ 2 + 8 * B_f ^ 2 * B_g ^ 2) * σ_g ^ 2) +
        (((b * K : ℕ) : ℝ) * ((I : ℝ) - 1) ^ 2 / (T : ℝ)) *
          (6 * barLfg L_h B_f L_g B_g L_f * Δ_h ^ 2 +
            6 * B_f ^ 2 * barLfg L_h B_f L_g B_g L_f * Δ_g ^ 2) +
        (1 / Real.sqrt (((b * K : ℕ) : ℝ) * (T : ℝ))) *
          (96 * B_g ^ 2 * Δ_h ^ 2 + 96 * B_f ^ 2 * B_g ^ 2 * Δ_g ^ 2)
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient compObj (fedDROBarX (b_h := b) (b_g := b)
        f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ t ω)‖ ^ 2 ∂(histMeas t) ≤ rhs) ∧
      IsEpsStationaryPoint ((histMeas T).prod (uniformFinMeasure T hT)) compObj
        (fedDRORandomOutput f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ T) rhs := by
  intro rhs
  have hHT := (le_max_left _ _).trans hThresh; have hBT := (le_max_right _ _).trans hThresh
  have hLf := hSLip.smooth_f.2.1; have hLh := (hSLip.smooth_h ⟨0, hK⟩).2.1
  have hLg := (hSLip.smooth_g ⟨0, hK⟩).2.1; have hBf := hSLip.lip_f.1
  have hBg := (hSLip.msLip_g ⟨0, hK⟩).1
  have htel := potential_telescope_stateIndep (b_h := b) (b_g := b) (η := η) (β := β) (I := I)
    (x₀ := x₀) (y₀ := y₀) (μ_h := μ_h) (μ_g := μ_g) (h := h) (f := f) (g := g)
    (gradHStoch := gradHStoch) (gStoch := gStoch) (adjJacGStoch := adjJacGStoch)
    hSLip hVar hHet hK hb hb hI hIndep hη (fun r ↦ by rw [hβ (r + 1), hη (r + 1)])
    (Real.sqrt_nonneg _) (repairedCBeta_mul_eta_le_one_of_thresh hT hBg hLf hBT)
    (eta_le_etaBd1_of_thresh hb hK hT hLf hLh hLg hBf hBg hHT)
    (eta_le_etaBd2_of_thresh hb hK hT hLf hLh hLg hBf hBg hHT)
    (eta_le_etaBdD_of_thresh hb hK hI hT hLh hHT) T
  have hCore := appG_rhs_div_identity (b := b) (K := K) (T := T) (I := I) hb hK hT
    (barLfg L_h B_f L_g B_g L_f) (phiSmoothConst L_h B_f L_g B_g L_f) (repairedCBeta B_g L_f)
    B_f B_g σ_h σ_g Δ_h Δ_g
  exact avg_and_stat_of_le hSLip hVar hK hT
    (convergence_avg_of_telescope hK hb hT hSLip hVar hΦ_low (syncRHS := 0) (syncTerm := 0)
      (by linarith only [htel]) hCore (mul_zero _))
    (le_of_eq (by dsimp only [rhs]; ring))

/-- Collapsed $\mathcal{C}(|b|, K, T, I)$ convergence bound for `FedDRO` under
`IsStateIndepInnerNoise`. -/
theorem fedDRO_convergence_thm5_stateIndep
    (hK : 0 < K) (hb : 0 < b) (hI : 0 < I) (hT : 0 < T)
    (hIndep : IsStateIndepInnerNoise g gStoch)
    (hη : ∀ r, η r = Real.sqrt (((b * K : ℕ) : ℝ) / (T : ℝ)))
    (hβ : ∀ r, β r = repairedCBeta B_g L_f * η r)
    (hThresh : max (fedDROHorizonThresh b K I L_f L_h L_g B_f B_g)
      (fedDROBetaThresh b K B_g L_f) ≤ (T : ℝ))
    (hSLip : StochLipAssump μ_g h f g gStoch L_f L_h L_g B_f B_g)
    (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g)
    (hHet : BoundedHeteroAssump h g Δ_h Δ_g)
    (hΦ_low : ∀ x, Φ_low ≤ compObj x) :
    let rhs :=
      2 * (compObj x₀ - Φ_low + ‖y₀ - globalInnerObj g x₀‖ ^ 2) /
          Real.sqrt (((b * K : ℕ) : ℝ) * (T : ℝ)) +
        fedDRORateCoeff b K T I * (fedDROConstSigmaH L_h B_f L_g B_g L_f * σ_h ^ 2 +
            fedDROConstSigmaG L_h B_f L_g B_g L_f * σ_g ^ 2) +
        fedDRORateCoeff b K T I * (fedDROConstDeltaH L_h B_f L_g B_g L_f * Δ_h ^ 2 +
            fedDROConstDeltaG L_h B_f L_g B_g L_f * Δ_g ^ 2)
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient compObj (fedDROBarX (b_h := b) (b_g := b)
        f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ t ω)‖ ^ 2 ∂(histMeas t) ≤ rhs) ∧
      IsEpsStationaryPoint ((histMeas T).prod (uniformFinMeasure T hT)) compObj
        (fedDRORandomOutput f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ T) rhs := by
  intro rhs
  obtain ⟨havg, _⟩ := fedDRO_convergence_stateIndep (η := η) (β := β) (I := I) (x₀ := x₀)
    (y₀ := y₀) hK hb hI hT hIndep hη hβ hThresh hSLip hVar hHet hΦ_low
  have hle := appG_le_thm5_rhs (b := b) (K := K) (T := T) (I := I) hb L_f L_h L_g B_f B_g σ_h
    σ_g Δ_h Δ_g hSLip.smooth_f.2.1 (hSLip.smooth_h ⟨0, hK⟩).2.1 (hSLip.smooth_g ⟨0, hK⟩).2.1
    hSLip.lip_f.1 (hSLip.msLip_g ⟨0, hK⟩).1
  exact avg_and_stat_of_le hSLip hVar hK hT havg (by dsimp only [rhs]; linarith [hle])

/-- Repaired uncollapsed convergence bound for `FedDRO` under general state-dependent inner
stochastic noise (without `IsStateIndepInnerNoise`), retaining the synchronization-step tracking
correction which vanishes when $I = 1$. -/
theorem fedDRO_convergence_repaired
    (hK : 0 < K) (hb : 0 < b) (hI : 0 < I) (hT : 0 < T)
    (hη : ∀ r, η r = Real.sqrt (((b * K : ℕ) : ℝ) / (T : ℝ)))
    (hβ : ∀ r, β r = repairedCBeta B_g L_f * η r)
    (hThresh : max (fedDROHorizonThresh b K I L_f L_h L_g B_f B_g)
      (fedDROBetaThresh b K B_g L_f) ≤ (T : ℝ))
    (hSLip : StochLipAssump μ_g h f g gStoch L_f L_h L_g B_f B_g)
    (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g)
    (hHet : BoundedHeteroAssump h g Δ_h Δ_g)
    (hΦ_low : ∀ x, Φ_low ≤ compObj x) :
    let rhs :=
      2 * (compObj x₀ - Φ_low + ‖y₀ - globalInnerObj g x₀‖ ^ 2) /
          Real.sqrt (((b * K : ℕ) : ℝ) * (T : ℝ)) +
        ((K : ℝ) * ((I : ℝ) - 1) ^ 2 / (T : ℝ)) * (2 * barLfg L_h B_f L_g B_g L_f * σ_h ^ 2 +
            2 * B_f ^ 2 * barLfg L_h B_f L_g B_g L_f * σ_g ^ 2) +
        (1 / Real.sqrt (((b * K : ℕ) : ℝ) * (T : ℝ))) *
          ((4 * phiSmoothConst L_h B_f L_g B_g L_f + 8 * B_g ^ 2) * σ_h ^ 2 +
            (4 * phiSmoothConst L_h B_f L_g B_g L_f * B_f ^ 2 +
              4 * (repairedCBeta B_g L_f) ^ 2 + 8 * B_f ^ 2 * B_g ^ 2) * σ_g ^ 2) +
        (((b * K : ℕ) : ℝ) * ((I : ℝ) - 1) ^ 2 / (T : ℝ)) *
          (6 * barLfg L_h B_f L_g B_g L_f * Δ_h ^ 2 +
            6 * B_f ^ 2 * barLfg L_h B_f L_g B_g L_f * Δ_g ^ 2) +
        (1 / Real.sqrt (((b * K : ℕ) : ℝ) * (T : ℝ))) *
          (96 * B_g ^ 2 * Δ_h ^ 2 + 96 * B_f ^ 2 * B_g ^ 2 * Δ_g ^ 2) +
        (2 * ((I : ℝ) - 1) ^ 2 / ((I : ℝ) * Real.sqrt (((b * K : ℕ) : ℝ) * (T : ℝ)))) *
          (10 * B_g ^ 2 / (b : ℝ) * σ_h ^ 2 + 10 * B_f ^ 2 * B_g ^ 2 / (b : ℝ) * σ_g ^ 2 +
            30 * B_g ^ 2 * Δ_h ^ 2 + 30 * B_f ^ 2 * B_g ^ 2 * Δ_g ^ 2)
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient compObj (fedDROBarX (b_h := b) (b_g := b)
        f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ t ω)‖ ^ 2 ∂(histMeas t) ≤ rhs) ∧
      IsEpsStationaryPoint ((histMeas T).prod (uniformFinMeasure T hT)) compObj
        (fedDRORandomOutput f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ T) rhs := by
  intro rhs
  have hHT := (le_max_left _ _).trans hThresh; have hBT := (le_max_right _ _).trans hThresh
  have hLf := hSLip.smooth_f.2.1; have hLh := (hSLip.smooth_h ⟨0, hK⟩).2.1
  have hLg := (hSLip.smooth_g ⟨0, hK⟩).2.1; have hBf := hSLip.lip_f.1
  have hBg := (hSLip.msLip_g ⟨0, hK⟩).1
  have htel := potential_telescope_repaired (b_h := b) (b_g := b) (η := η) (β := β) (I := I)
    (x₀ := x₀) (y₀ := y₀) (μ_h := μ_h) (μ_g := μ_g) (h := h) (f := f) (g := g)
    (gradHStoch := gradHStoch) (gStoch := gStoch) (adjJacGStoch := adjJacGStoch)
    hSLip hVar hHet hK hb hb hI hη (fun r ↦ by rw [hβ (r + 1), hη (r + 1)])
    (Real.sqrt_nonneg _) (repairedCBeta_mul_eta_le_one_of_thresh hT hBg hLf hBT)
    (eta_le_etaBd1_of_thresh hb hK hT hLf hLh hLg hBf hBg hHT)
    (eta_le_etaBd2_of_thresh hb hK hT hLf hLh hLg hBf hBg hHT)
    (eta_le_etaBdD_of_thresh hb hK hI hT hLh hHT) T
  have hCore := appG_rhs_div_identity (b := b) (K := K) (T := T) (I := I) hb hK hT
    (barLfg L_h B_f L_g B_g L_f) (phiSmoothConst L_h B_f L_g B_g L_f) (repairedCBeta B_g L_f)
    B_f B_g σ_h σ_g Δ_h Δ_g
  have hSync := sync_rhs_div_identity (b := b) (K := K) (T := T) (I := I) hb hK hI hT
    (10 * B_g ^ 2 / (b : ℝ) * σ_h ^ 2 + 10 * B_f ^ 2 * B_g ^ 2 / (b : ℝ) * σ_g ^ 2 +
      30 * B_g ^ 2 * Δ_h ^ 2 + 30 * B_f ^ 2 * B_g ^ 2 * Δ_g ^ 2)
  exact avg_and_stat_of_le hSLip hVar hK hT (convergence_avg_of_telescope hK hb hT hSLip hVar
    hΦ_low (by linarith only [htel]) hCore hSync) (le_of_eq (by dsimp only [rhs]; ring))

/-- Repaired $\mathcal{C}(|b|, K, T, I)$ convergence bound for `FedDRO` under general
state-dependent inner stochastic noise (without `IsStateIndepInnerNoise`), retaining the
synchronization-step tracking correction which vanishes when $I = 1$. -/
theorem fedDRO_convergence_thm5_repaired
    (hK : 0 < K) (hb : 0 < b) (hI : 0 < I) (hT : 0 < T)
    (hη : ∀ r, η r = Real.sqrt (((b * K : ℕ) : ℝ) / (T : ℝ)))
    (hβ : ∀ r, β r = repairedCBeta B_g L_f * η r)
    (hThresh : max (fedDROHorizonThresh b K I L_f L_h L_g B_f B_g)
      (fedDROBetaThresh b K B_g L_f) ≤ (T : ℝ))
    (hSLip : StochLipAssump μ_g h f g gStoch L_f L_h L_g B_f B_g)
    (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g)
    (hHet : BoundedHeteroAssump h g Δ_h Δ_g)
    (hΦ_low : ∀ x, Φ_low ≤ compObj x) :
    let rhs :=
      2 * (compObj x₀ - Φ_low + ‖y₀ - globalInnerObj g x₀‖ ^ 2) /
          Real.sqrt (((b * K : ℕ) : ℝ) * (T : ℝ)) +
        fedDRORateCoeff b K T I * (fedDROConstSigmaH L_h B_f L_g B_g L_f * σ_h ^ 2 +
            fedDROConstSigmaG L_h B_f L_g B_g L_f * σ_g ^ 2) +
        fedDRORateCoeff b K T I * (fedDROConstDeltaH L_h B_f L_g B_g L_f * Δ_h ^ 2 +
            fedDROConstDeltaG L_h B_f L_g B_g L_f * Δ_g ^ 2) +
        (2 * ((I : ℝ) - 1) ^ 2 / ((I : ℝ) * Real.sqrt (((b * K : ℕ) : ℝ) * (T : ℝ)))) *
          (10 * B_g ^ 2 / (b : ℝ) * σ_h ^ 2 + 10 * B_f ^ 2 * B_g ^ 2 / (b : ℝ) * σ_g ^ 2 +
            30 * B_g ^ 2 * Δ_h ^ 2 + 30 * B_f ^ 2 * B_g ^ 2 * Δ_g ^ 2)
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient compObj (fedDROBarX (b_h := b) (b_g := b)
        f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ t ω)‖ ^ 2 ∂(histMeas t) ≤ rhs) ∧
      IsEpsStationaryPoint ((histMeas T).prod (uniformFinMeasure T hT)) compObj
        (fedDRORandomOutput f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ T) rhs := by
  intro rhs
  obtain ⟨havg, _⟩ := fedDRO_convergence_repaired (η := η) (β := β) (I := I) (x₀ := x₀)
    (y₀ := y₀) hK hb hI hT hη hβ hThresh hSLip hVar hHet hΦ_low
  have hle := appG_le_thm5_rhs (b := b) (K := K) (T := T) (I := I) hb L_f L_h L_g B_f B_g σ_h
    σ_g Δ_h Δ_g hSLip.smooth_f.2.1 (hSLip.smooth_h ⟨0, hK⟩).2.1 (hSLip.smooth_g ⟨0, hK⟩).2.1
    hSLip.lip_f.1 (hSLip.msLip_g ⟨0, hK⟩).1
  exact avg_and_stat_of_le hSLip hVar hK hT havg (by dsimp only [rhs]; linarith [hle])

/-- Deterministic `FedDRO` convergence bound when $h_k = 0$ (Modified FedAvg with exact
embedding sharing), achieving zero stochastic variance terms. -/
theorem fedDRO_deterministic_convergence
    (hK : 0 < K) (hb : 0 < b) (hI : 0 < I) (hT : 0 < T)
    (hLip : LipAssump (fun _ _ ↦ 0) f g L_f L_h L_g B_f B_g)
    (hHet : BoundedHeteroAssump (fun _ _ ↦ 0) g Δ_h Δ_g)
    (hΦ_low : ∀ x, Φ_low ≤ fedCompositeObj (fun _ _ ↦ 0) f g x)
    (hη : ∀ r, η r = Real.sqrt (((b * K : ℕ) : ℝ) / (T : ℝ)))
    (hβ : ∀ r, β r = repairedCBeta B_g L_f * η r)
    (hThresh : max (fedDROHorizonThresh b K I L_f L_h L_g B_f B_g)
      (fedDROBetaThresh b K B_g L_f) ≤ (T : ℝ)) :
    let h0 : Fin K → ℝ^d → ℝ := fun _ _ ↦ 0
    let gradH0 : Fin K → ℝ^d → Unit → ℝ^d := fun k x _ ↦ gradient (h0 k) x
    let g0 : Fin K → ℝ^d → Unit → ℝ^d_g := fun k x _ ↦ g k x
    let adjG0 : Fin K → ℝ^d → Unit → (ℝ^d_g →L[ℝ] ℝ^d) := fun k x _ ↦ adjointJacobian (g k) x
    let μ0 : Fin K → Measure Unit := fun _ ↦ Measure.dirac ()
    let rhs :=
      2 * (fedCompositeObj h0 f g x₀ - Φ_low + ‖y₀ - globalInnerObj g x₀‖ ^ 2) /
          Real.sqrt (((b * K : ℕ) : ℝ) * (T : ℝ)) +
        fedDRORateCoeff b K T I * (fedDROConstDeltaH L_h B_f L_g B_g L_f * Δ_h ^ 2 +
            fedDROConstDeltaG L_h B_f L_g B_g L_f * Δ_g ^ 2)
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient (fedCompositeObj h0 f g) (fedDROBarX
        (b_h := b) (b_g := b) f gradH0 g0 adjG0 η β I x₀ y₀ t ω)‖ ^ 2
        ∂(fedDROHistMeasure b b μ0 μ0 t) ≤ rhs) ∧ IsEpsStationaryPoint
      ((fedDROHistMeasure b b μ0 μ0 T).prod (uniformFinMeasure T hT)) (fedCompositeObj h0 f g)
      (fedDRORandomOutput f gradH0 g0 adjG0 η β I x₀ y₀ T) rhs := by
  intro h0 gradH0 g0 adjG0 μ0 rhs
  have hsLip := hLip.toStochLipAssump_dirac
  have hLf := hLip.smooth_f.2.1; have hLh := (hLip.smooth_h ⟨0, hK⟩).2.1
  have hLg := (hLip.smooth_g ⟨0, hK⟩).2.1; have hBf := hLip.lip_f.1
  have hBg := (hLip.lip_g ⟨0, hK⟩).1
  have := fedDROConstSigmaH_pos (L_f := L_f) hLh hBf hLg hBg hLf
  have := fedDROConstSigmaG_pos (L_f := L_f) hLh hBf hLg hBg hLf
  have := fedDRORateCoeff_pos hb hK hT I
  refine avg_and_stat_of_le hsLip (hLip.boundedVarAssump_dirac zero_lt_one zero_lt_one) hK hT
    (r₁ := rhs) (le_of_forall_pos_lt_add fun δ hδ ↦ ?_) le_rfl
  let A := fedDRORateCoeff b K T I *
    (fedDROConstSigmaH L_h B_f L_g B_g L_f + fedDROConstSigmaG L_h B_f L_g B_g L_f)
  have hA : 0 < A := by positivity
  let σ := Real.sqrt (δ / (2 * A))
  have hσ : 0 < σ := Real.sqrt_pos.mpr (div_pos hδ (by positivity))
  have hσ2 : σ ^ 2 = δ / (2 * A) := Real.sq_sqrt (div_pos hδ (by positivity)).le
  obtain ⟨havgσ, _⟩ := fedDRO_convergence_thm5_stateIndep (η := η) (β := β) (I := I) (x₀ := x₀)
    (y₀ := y₀) hK hb hI hT (isStateIndepInnerNoise_of_det (Ω_g := Unit) g) hη hβ hThresh hsLip
    (hLip.boundedVarAssump_dirac hσ hσ) hHet hΦ_low
  have hvar_lt : fedDRORateCoeff b K T I * (fedDROConstSigmaH L_h B_f L_g B_g L_f * σ ^ 2 +
      fedDROConstSigmaG L_h B_f L_g B_g L_f * σ ^ 2) < δ := by
    rw [show fedDRORateCoeff b K T I * (fedDROConstSigmaH L_h B_f L_g B_g L_f * σ ^ 2 +
        fedDROConstSigmaG L_h B_f L_g B_g L_f * σ ^ 2) = A * σ ^ 2 by dsimp only [A]; ring,
      hσ2, mul_div_assoc', show A * δ / (2 * A) = δ / 2 by field_simp [hA.ne']]; linarith
  dsimp only [rhs] at havgσ ⊢; linarith

end ConvergenceTheorems
/-! ## Section 4: Local-Update Rate Scaling ($I \le \mathcal{O}(T^{1/4} / (|b| K)^{3/4})$) -/
/-- When $1 \le I$ and $I^4 (|b| K)^3 \le T$, $\mathcal{C}(|b|, K, T, I) = (|b| K T)^{-1/2}$. -/
theorem fedDRORateCoeff_eq_inv_sqrt_of_pow {b K T I : ℕ} (hb : 0 < b) (hK : 0 < K) (hT : 0 < T)
    (hI : 1 ≤ I) (hpow : (I : ℝ) ^ 4 * ((b * K : ℕ) : ℝ) ^ 3 ≤ (T : ℝ)) :
    fedDRORateCoeff b K T I = 1 / Real.sqrt (((b * K : ℕ) : ℝ) * (T : ℝ)) := by
  have hbK : (0 : ℝ) < ((b * K : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hb hK)
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hIsub : ((I : ℝ) - 1) ^ 4 ≤ (I : ℝ) ^ 4 :=
    pow_le_pow_left₀ (sub_nonneg.mpr (Nat.one_le_cast.mpr hI)) (by linarith) 4
  rw [fedDRORateCoeff_def, max_eq_right_iff]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [div_pow, one_div, inv_pow, Real.sq_sqrt (mul_pos hbK hTpos).le, mul_pow,
    show (((I : ℝ) - 1) ^ 2) ^ 2 = ((I : ℝ) - 1) ^ 4 by ring,
    div_le_iff₀ (sq_pos_of_pos hTpos), inv_mul_eq_div, le_div_iff₀ (mul_pos hbK hTpos)]
  calc (((b * K : ℕ) : ℝ) ^ 2 * ((I : ℝ) - 1) ^ 4) * (((b * K : ℕ) : ℝ) * (T : ℝ))
      ≤ (((b * K : ℕ) : ℝ) ^ 2 * (I : ℝ) ^ 4) * (((b * K : ℕ) : ℝ) * (T : ℝ)) := by gcongr
    _ = ((I : ℝ) ^ 4 * ((b * K : ℕ) : ℝ) ^ 3) * (T : ℝ) := by ring
    _ ≤ (T : ℝ) ^ 2 := (mul_le_mul_of_nonneg_right hpow hTpos.le).trans_eq (sq _).symm
private lemma pow_four_le_of_le_quarter {x t a C_I : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hx0 : 0 ≤ x) (hx : x ≤ C_I * t ^ (1 / 4 : ℝ) / a ^ (3 / 4 : ℝ)) :
    x ^ 4 * a ^ 3 ≤ C_I ^ 4 * t := by
  have h1 := pow_le_pow_left₀ hx0 hx 4
  rw [div_pow, mul_pow, ← Real.rpow_natCast (t ^ _), ← Real.rpow_mul ht.le,
    ← Real.rpow_natCast (a ^ _), ← Real.rpow_mul ha.le] at h1
  norm_num at h1
  exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq
    (div_mul_cancel₀ _ (pow_ne_zero 3 ha.ne'))
/-- When $1 \le I \le T^{1/4} / (|b| K)^{3/4}$, $\mathcal{C}(|b|, K, T, I) = (|b| K T)^{-1/2}$. -/
theorem fedDRORateCoeff_eq_inv_sqrt {b K T I : ℕ} (hb : 0 < b) (hK : 0 < K) (hT : 0 < T)
    (hI : 1 ≤ I)
    (hI_le : (I : ℝ) ≤ (T : ℝ) ^ (1 / 4 : ℝ) / (((b * K : ℕ) : ℝ) ^ (3 / 4 : ℝ))) :
    fedDRORateCoeff b K T I = 1 / Real.sqrt (((b * K : ℕ) : ℝ) * (T : ℝ)) := by
  have hbK : (0 : ℝ) < ((b * K : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hb hK)
  refine fedDRORateCoeff_eq_inv_sqrt_of_pow hb hK hT hI ?_
  simpa using pow_four_le_of_le_quarter (Nat.cast_pos.mpr hT) hbK (Nat.cast_nonneg I)
    (by rwa [one_mul] : (I : ℝ) ≤ 1 * (T : ℝ) ^ (1 / 4 : ℝ) / (((b * K : ℕ) : ℝ) ^ (3 / 4 : ℝ)))
/-- General local-update rate scaling: when $1 \le I \le C_I T^{1/4} / (|b| K)^{3/4}$ ($C_I \ge
0$), $\mathcal{C}(|b|, K, T, I) \le \max(C_I^2, 1) (|b| K T)^{-1/2}$. -/
theorem fedDRORateCoeff_le_of_le_quarter {b K T I : ℕ} (hb : 0 < b) (hK : 0 < K) (hT : 0 < T)
    (hI : 1 ≤ I) {C_I : ℝ} (_hCI : 0 ≤ C_I)
    (hI_le : (I : ℝ) ≤ C_I * (T : ℝ) ^ (1 / 4 : ℝ) / (((b * K : ℕ) : ℝ) ^ (3 / 4 : ℝ))) :
    fedDRORateCoeff b K T I ≤ max (C_I ^ 2) 1 / Real.sqrt (((b * K : ℕ) : ℝ) * (T : ℝ)) := by
  have hbK : (0 : ℝ) < ((b * K : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hb hK)
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hpow := pow_four_le_of_le_quarter hTpos hbK (Nat.cast_nonneg I) hI_le
  have hIsub : ((I : ℝ) - 1) ^ 4 ≤ (I : ℝ) ^ 4 :=
    pow_le_pow_left₀ (sub_nonneg.mpr (Nat.one_le_cast.mpr hI)) (by linarith) 4
  rw [fedDRORateCoeff_def]
  refine max_le ?_ (div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  have hle1 : (((b * K : ℕ) : ℝ) * ((I : ℝ) - 1) ^ 2 / (T : ℝ)) ^ 2 ≤
      (C_I ^ 2 / Real.sqrt (((b * K : ℕ) : ℝ) * (T : ℝ))) ^ 2 := by
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (mul_pos hbK hTpos).le,
      show (((I : ℝ) - 1) ^ 2) ^ 2 = ((I : ℝ) - 1) ^ 4 by ring,
      div_le_div_iff₀ (sq_pos_of_pos hTpos) (mul_pos hbK hTpos)]
    calc (((b * K : ℕ) : ℝ) ^ 2 * ((I : ℝ) - 1) ^ 4) * (((b * K : ℕ) : ℝ) * (T : ℝ))
        ≤ (((b * K : ℕ) : ℝ) ^ 2 * (I : ℝ) ^ 4) * (((b * K : ℕ) : ℝ) * (T : ℝ)) := by gcongr
      _ = ((I : ℝ) ^ 4 * ((b * K : ℕ) : ℝ) ^ 3) * (T : ℝ) := by ring
      _ ≤ (C_I ^ 4 * (T : ℝ)) * (T : ℝ) := mul_le_mul_of_nonneg_right hpow hTpos.le
      _ = (C_I ^ 2) ^ 2 * (T : ℝ) ^ 2 := by ring
  exact (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hle1).trans
    (div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
section LocalAndComplexity
variable {K d d_g b : ℕ} {Ω_h : Type u₁} {Ω_g : Type u₂}
  [MeasurableSpace Ω_h] [MeasurableSpace Ω_g]
  {μ_h : Fin K → Measure Ω_h} {μ_g : Fin K → Measure Ω_g}
  [∀ k, IsProbabilityMeasure (μ_h k)] [∀ k, IsProbabilityMeasure (μ_g k)]
  {h : Fin K → ℝ^d → ℝ} {f : ℝ^d_g → ℝ} {g : Fin K → ℝ^d → ℝ^d_g}
  {gradHStoch : Fin K → ℝ^d → Ω_h → ℝ^d} {gStoch : Fin K → ℝ^d → Ω_g → ℝ^d_g}
  {adjJacGStoch : Fin K → ℝ^d → Ω_g → (ℝ^d_g →L[ℝ] ℝ^d)}
  {L_f L_h L_g B_f B_g σ_h σ_g Δ_h Δ_g Φ_low : ℝ}
/-- Local-update $\mathcal{O}(1 / \sqrt{|b| K T})$ rate under `IsStateIndepInnerNoise` when
$1 \le I \le T^{1/4} / (|b| K)^{3/4}$. -/
theorem fedDRO_localUpdates_stateIndep {I T : ℕ} {η β : ℕ → ℝ} {x₀ : ℝ^d} {y₀ : ℝ^d_g}
    (hK : 0 < K) (hb : 0 < b) (hI : 1 ≤ I) (hT : 0 < T)
    (hI_le : (I : ℝ) ≤ (T : ℝ) ^ (1 / 4 : ℝ) / (((b * K : ℕ) : ℝ) ^ (3 / 4 : ℝ)))
    (hIndep : IsStateIndepInnerNoise g gStoch)
    (hη : ∀ r, η r = Real.sqrt (((b * K : ℕ) : ℝ) / (T : ℝ)))
    (hβ : ∀ r, β r = repairedCBeta B_g L_f * η r)
    (hThresh : max (fedDROHorizonThresh b K I L_f L_h L_g B_f B_g)
      (fedDROBetaThresh b K B_g L_f) ≤ (T : ℝ))
    (hSLip : StochLipAssump μ_g h f g gStoch L_f L_h L_g B_f B_g)
    (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g)
    (hHet : BoundedHeteroAssump h g Δ_h Δ_g)
    (hΦ_low : ∀ x, Φ_low ≤ fedCompositeObj h f g x) :
    IsEpsStationaryPoint
      ((fedDROHistMeasure b b μ_h μ_g T).prod (uniformFinMeasure T hT))
      (fedCompositeObj h f g)
      (fedDRORandomOutput f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ T)
      ((2 * (fedCompositeObj h f g x₀ - Φ_low + ‖y₀ - globalInnerObj g x₀‖ ^ 2) +
          fedDROConstSigmaH L_h B_f L_g B_g L_f * σ_h ^ 2 +
          fedDROConstSigmaG L_h B_f L_g B_g L_f * σ_g ^ 2 +
          fedDROConstDeltaH L_h B_f L_g B_g L_f * Δ_h ^ 2 +
          fedDROConstDeltaG L_h B_f L_g B_g L_f * Δ_g ^ 2) /
        Real.sqrt (((b * K : ℕ) : ℝ) * (T : ℝ))) := by
  obtain ⟨_, hstat⟩ := fedDRO_convergence_thm5_stateIndep (η := η) (β := β) (I := I) (x₀ := x₀)
    (y₀ := y₀) hK hb (lt_of_lt_of_le Nat.zero_lt_one hI) hT hIndep hη hβ hThresh hSLip hVar hHet
    hΦ_low
  rw [fedDRORateCoeff_eq_inv_sqrt hb hK hT hI hI_le] at hstat; convert hstat using 2; ring
/-- Repaired local-update $\mathcal{O}(1 / \sqrt{|b| K T})$ rate for arbitrary state-dependent
inner stochastic noise when $I = 1$ (synchronization every step). -/
theorem fedDRO_localUpdates_repaired {T : ℕ} {η β : ℕ → ℝ} {x₀ : ℝ^d} {y₀ : ℝ^d_g}
    (hK : 0 < K) (hb : 0 < b) (hT : 0 < T)
    (hη : ∀ r, η r = Real.sqrt (((b * K : ℕ) : ℝ) / (T : ℝ)))
    (hβ : ∀ r, β r = repairedCBeta B_g L_f * η r)
    (hThresh : max (fedDROHorizonThresh b K 1 L_f L_h L_g B_f B_g)
      (fedDROBetaThresh b K B_g L_f) ≤ (T : ℝ))
    (hSLip : StochLipAssump μ_g h f g gStoch L_f L_h L_g B_f B_g)
    (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g)
    (hHet : BoundedHeteroAssump h g Δ_h Δ_g)
    (hΦ_low : ∀ x, Φ_low ≤ fedCompositeObj h f g x) :
    IsEpsStationaryPoint
      ((fedDROHistMeasure b b μ_h μ_g T).prod (uniformFinMeasure T hT))
      (fedCompositeObj h f g)
      (fedDRORandomOutput f gradHStoch gStoch adjJacGStoch η β 1 x₀ y₀ T)
      ((2 * (fedCompositeObj h f g x₀ - Φ_low + ‖y₀ - globalInnerObj g x₀‖ ^ 2) +
          fedDROConstSigmaH L_h B_f L_g B_g L_f * σ_h ^ 2 +
          fedDROConstSigmaG L_h B_f L_g B_g L_f * σ_g ^ 2 +
          fedDROConstDeltaH L_h B_f L_g B_g L_f * Δ_h ^ 2 +
          fedDROConstDeltaG L_h B_f L_g B_g L_f * Δ_g ^ 2) /
        Real.sqrt (((b * K : ℕ) : ℝ) * (T : ℝ))) := by
  obtain ⟨_, hstat⟩ := fedDRO_convergence_thm5_repaired (η := η) (β := β) (I := 1) (x₀ := x₀)
    (y₀ := y₀) hK hb Nat.one_pos hT hη hβ hThresh hSLip hVar hHet hΦ_low
  rw [fedDRORateCoeff_one hb hK hT] at hstat
  simp only [Nat.cast_one, sub_self, zero_pow two_ne_zero, mul_zero, zero_div] at hstat
  convert hstat using 2; ring
/-- General repaired local-update convergence rate for arbitrary state-dependent inner stochastic
noise (without `IsStateIndepInnerNoise`) for all $1 \le I \le T^{1/4} / (|b| K)^{3/4}$, retaining
the explicit synchronization-step tracking correction. -/
theorem fedDRO_localUpdates_repaired_general {I T : ℕ} {η β : ℕ → ℝ} {x₀ : ℝ^d} {y₀ : ℝ^d_g}
    (hK : 0 < K) (hb : 0 < b) (hI : 1 ≤ I) (hT : 0 < T)
    (hI_le : (I : ℝ) ≤ (T : ℝ) ^ (1 / 4 : ℝ) / (((b * K : ℕ) : ℝ) ^ (3 / 4 : ℝ)))
    (hη : ∀ r, η r = Real.sqrt (((b * K : ℕ) : ℝ) / (T : ℝ)))
    (hβ : ∀ r, β r = repairedCBeta B_g L_f * η r)
    (hThresh : max (fedDROHorizonThresh b K I L_f L_h L_g B_f B_g)
      (fedDROBetaThresh b K B_g L_f) ≤ (T : ℝ))
    (hSLip : StochLipAssump μ_g h f g gStoch L_f L_h L_g B_f B_g)
    (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g)
    (hHet : BoundedHeteroAssump h g Δ_h Δ_g)
    (hΦ_low : ∀ x, Φ_low ≤ fedCompositeObj h f g x) :
    IsEpsStationaryPoint
      ((fedDROHistMeasure b b μ_h μ_g T).prod (uniformFinMeasure T hT))
      (fedCompositeObj h f g)
      (fedDRORandomOutput f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ T)
      ((2 * (fedCompositeObj h f g x₀ - Φ_low + ‖y₀ - globalInnerObj g x₀‖ ^ 2) +
          fedDROConstSigmaH L_h B_f L_g B_g L_f * σ_h ^ 2 +
          fedDROConstSigmaG L_h B_f L_g B_g L_f * σ_g ^ 2 +
          fedDROConstDeltaH L_h B_f L_g B_g L_f * Δ_h ^ 2 +
          fedDROConstDeltaG L_h B_f L_g B_g L_f * Δ_g ^ 2 +
          (2 * ((I : ℝ) - 1) ^ 2 / (I : ℝ)) *
            (10 * B_g ^ 2 / (b : ℝ) * σ_h ^ 2 + 10 * B_f ^ 2 * B_g ^ 2 / (b : ℝ) * σ_g ^ 2 +
              30 * B_g ^ 2 * Δ_h ^ 2 + 30 * B_f ^ 2 * B_g ^ 2 * Δ_g ^ 2)) /
        Real.sqrt (((b * K : ℕ) : ℝ) * (T : ℝ))) := by
  obtain ⟨_, hstat⟩ := fedDRO_convergence_thm5_repaired (η := η) (β := β) (I := I) (x₀ := x₀)
    (y₀ := y₀) hK hb (lt_of_lt_of_le Nat.zero_lt_one hI) hT hη hβ hThresh hSLip hVar hHet hΦ_low
  rw [fedDRORateCoeff_eq_inv_sqrt hb hK hT hI hI_le] at hstat
  convert hstat using 2; ring
/-- Repaired $\mathcal{O}(1 / \sqrt{|b| K T})$ rate for arbitrary state-dependent inner
stochastic noise (without `IsStateIndepInnerNoise`) whenever $1 \le I \le C_I$ for a constant
local-update bound $C_I$ and $I^4 (|b| K)^3 \le T$. -/
theorem fedDRO_localUpdates_repaired_of_le {I T : ℕ} {C_I : ℝ} {η β : ℕ → ℝ}
    {x₀ : ℝ^d} {y₀ : ℝ^d_g}
    (hK : 0 < K) (hb : 0 < b) (hI : 1 ≤ I) (hT : 0 < T) (hICI : (I : ℝ) ≤ C_I)
    (hpow : (I : ℝ) ^ 4 * ((b * K : ℕ) : ℝ) ^ 3 ≤ (T : ℝ))
    (hη : ∀ r, η r = Real.sqrt (((b * K : ℕ) : ℝ) / (T : ℝ)))
    (hβ : ∀ r, β r = repairedCBeta B_g L_f * η r)
    (hThresh : max (fedDROHorizonThresh b K I L_f L_h L_g B_f B_g)
      (fedDROBetaThresh b K B_g L_f) ≤ (T : ℝ))
    (hSLip : StochLipAssump μ_g h f g gStoch L_f L_h L_g B_f B_g)
    (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g)
    (hHet : BoundedHeteroAssump h g Δ_h Δ_g)
    (hΦ_low : ∀ x, Φ_low ≤ fedCompositeObj h f g x) :
    IsEpsStationaryPoint
      ((fedDROHistMeasure b b μ_h μ_g T).prod (uniformFinMeasure T hT))
      (fedCompositeObj h f g)
      (fedDRORandomOutput f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ T)
      ((2 * (fedCompositeObj h f g x₀ - Φ_low + ‖y₀ - globalInnerObj g x₀‖ ^ 2) +
          fedDROConstSigmaH L_h B_f L_g B_g L_f * σ_h ^ 2 +
          fedDROConstSigmaG L_h B_f L_g B_g L_f * σ_g ^ 2 +
          fedDROConstDeltaH L_h B_f L_g B_g L_f * Δ_h ^ 2 +
          fedDROConstDeltaG L_h B_f L_g B_g L_f * Δ_g ^ 2 +
          2 * C_I *
            (10 * B_g ^ 2 / (b : ℝ) * σ_h ^ 2 + 10 * B_f ^ 2 * B_g ^ 2 / (b : ℝ) * σ_g ^ 2 +
              30 * B_g ^ 2 * Δ_h ^ 2 + 30 * B_f ^ 2 * B_g ^ 2 * Δ_g ^ 2)) /
        Real.sqrt (((b * K : ℕ) : ℝ) * (T : ℝ))) := by
  have hI1 : (1 : ℝ) ≤ (I : ℝ) := Nat.one_le_cast.mpr hI
  have hIpos : (0 : ℝ) < (I : ℝ) := lt_of_lt_of_le zero_lt_one hI1
  have hfrac : ((I : ℝ) - 1) ^ 2 / (I : ℝ) ≤ C_I := by
    rw [div_le_iff₀ hIpos]
    calc ((I : ℝ) - 1) ^ 2 ≤ (I : ℝ) ^ 2 := pow_le_pow_left₀ (sub_nonneg.mpr hI1) (by linarith) 2
      _ = (I : ℝ) * (I : ℝ) := by ring
      _ ≤ C_I * (I : ℝ) := mul_le_mul_of_nonneg_right hICI hIpos.le
  have hSync_nn : 0 ≤ 10 * B_g ^ 2 / (b : ℝ) * σ_h ^ 2 +
      10 * B_f ^ 2 * B_g ^ 2 / (b : ℝ) * σ_g ^ 2 + 30 * B_g ^ 2 * Δ_h ^ 2 +
      30 * B_f ^ 2 * B_g ^ 2 * Δ_g ^ 2 := by
    have := (hSLip.msLip_g ⟨0, hK⟩).1; have := hSLip.lip_f.1; positivity
  have hden_pos : 0 < Real.sqrt (((b * K : ℕ) : ℝ) * (T : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨_, hstat⟩ := fedDRO_convergence_thm5_repaired (η := η) (β := β) (I := I) (x₀ := x₀)
    (y₀ := y₀) hK hb (lt_of_lt_of_le Nat.zero_lt_one hI) hT hη hβ hThresh hSLip hVar hHet hΦ_low
  rw [fedDRORateCoeff_eq_inv_sqrt_of_pow hb hK hT hI hpow] at hstat
  rw [isEpsStationaryPoint_iff] at hstat ⊢
  refine ⟨hstat.1, hstat.2.trans ?_⟩
  set S := 10 * B_g ^ 2 / (b : ℝ) * σ_h ^ 2 + 10 * B_f ^ 2 * B_g ^ 2 / (b : ℝ) * σ_g ^ 2 +
    30 * B_g ^ 2 * Δ_h ^ 2 + 30 * B_f ^ 2 * B_g ^ 2 * Δ_g ^ 2
  set M := 2 * (fedCompositeObj h f g x₀ - Φ_low + ‖y₀ - globalInnerObj g x₀‖ ^ 2) +
    fedDROConstSigmaH L_h B_f L_g B_g L_f * σ_h ^ 2 +
    fedDROConstSigmaG L_h B_f L_g B_g L_f * σ_g ^ 2 +
    fedDROConstDeltaH L_h B_f L_g B_g L_f * Δ_h ^ 2 +
    fedDROConstDeltaG L_h B_f L_g B_g L_f * Δ_g ^ 2
  set D := Real.sqrt (((b * K : ℕ) : ℝ) * (T : ℝ))
  have hmul : (2 * ((I : ℝ) - 1) ^ 2 / ((I : ℝ) * D)) * S ≤ (2 * C_I * S) / D := by
    rw [show (2 * ((I : ℝ) - 1) ^ 2 / ((I : ℝ) * D)) * S =
      (2 * (((I : ℝ) - 1) ^ 2 / (I : ℝ)) * S) / D by ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac zero_le_two) hSync_nn)
      hden_pos.le
  calc _ = M / D + (2 * ((I : ℝ) - 1) ^ 2 / ((I : ℝ) * D)) * S := by ring
    _ ≤ M / D + (2 * C_I * S) / D := add_le_add le_rfl hmul
    _ = (M + 2 * C_I * S) / D := (add_div M (2 * C_I * S) D).symm

/-! ## Section 5: Sample and Communication Complexity Bounds -/
private lemma complexity_thresh_from_Tmin {b K T : ℕ} (hb : 0 < b) (hK : 0 < K)
    {L_f L_h L_g B_f B_g : ℝ}
    (hT_ge1 : 4 * (phiSmoothConst L_h B_f L_g B_g L_f * ((b * K : ℕ) : ℝ) + 8 * B_g ^ 2) ^ 2 /
        ((b * K : ℕ) : ℝ) ≤ (T : ℝ))
    (hT_ge2 : B_g ^ 4 * (96 * L_h ^ 2 + 96 * B_f ^ 2 * L_g ^ 2) ^ 2 / (((b * K : ℕ) : ℝ) *
        (L_h ^ 2 + 2 * B_f ^ 2 * L_g ^ 2 + 4 * max (B_g ^ 2) (B_g ^ 4) * L_f ^ 2) ^ 2) ≤ (T : ℝ))
    (hT_ge3 : (216 * L_h ^ 2 + 216 * B_f ^ 2 * L_g ^ 2) ^ 2 / ((b * K : ℕ) : ℝ) ≤ (T : ℝ))
    (hT_geBeta : fedDROBetaThresh b K B_g L_f ≤ (T : ℝ))
    (hT_geBK3 : ((b * K : ℕ) : ℝ) ^ 3 ≤ (T : ℝ)) :
    let I := Nat.floor ((T : ℝ) ^ (1 / 4 : ℝ) / (((b * K : ℕ) : ℝ) ^ (3 / 4 : ℝ)))
    0 < T ∧ 1 ≤ I ∧ (I : ℝ) ≤ (T : ℝ) ^ (1 / 4 : ℝ) / (((b * K : ℕ) : ℝ) ^ (3 / 4 : ℝ)) ∧
      max (fedDROHorizonThresh b K I L_f L_h L_g B_f B_g)
        (fedDROBetaThresh b K B_g L_f) ≤ (T : ℝ) := by
  intro I
  have hbK_one : (1 : ℝ) ≤ ((b * K : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.mul_pos hb hK)
  have hbK : (0 : ℝ) < ((b * K : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hbK_one
  have hT_pos : (0 : ℝ) < (T : ℝ) :=
    lt_of_lt_of_le zero_lt_one ((one_le_pow₀ hbK_one).trans hT_geBK3)
  have hI_le : (I : ℝ) ≤ (T : ℝ) ^ (1 / 4 : ℝ) / (((b * K : ℕ) : ℝ) ^ (3 / 4 : ℝ)) :=
    Nat.floor_le (by positivity)
  have hI_ge1 : 1 ≤ I := Nat.le_floor <| by
    rw [Nat.cast_one, one_le_div (Real.rpow_pos_of_pos hbK _)]
    calc ((b * K : ℕ) : ℝ) ^ (3 / 4 : ℝ) = (((b * K : ℕ) : ℝ) ^ (3 : ℕ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hbK.le]; norm_num
      _ ≤ (T : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hT_geBK3 (by norm_num)
  have hpow : (I : ℝ) ^ 4 * ((b * K : ℕ) : ℝ) ^ 3 ≤ (T : ℝ) := by
    simpa only [one_pow, one_mul] using pow_four_le_of_le_quarter hT_pos hbK (Nat.cast_nonneg I)
      (by simpa only [one_mul] using hI_le :
        (I : ℝ) ≤ 1 * (T : ℝ) ^ (1 / 4 : ℝ) / (((b * K : ℕ) : ℝ) ^ (3 / 4 : ℝ)))
  have hCD_le : (216 * L_h ^ 2 + 216 * B_f ^ 2 * L_g ^ 2) * (I : ℝ) ^ 2 * ((b * K : ℕ) : ℝ) ≤
      (T : ℝ) := by
    refine le_of_pow_le_pow_left₀ two_ne_zero hT_pos.le ?_
    rw [show ((216 * L_h ^ 2 + 216 * B_f ^ 2 * L_g ^ 2) * (I : ℝ) ^ 2 * ((b * K : ℕ) : ℝ)) ^ 2 =
        ((216 * L_h ^ 2 + 216 * B_f ^ 2 * L_g ^ 2) ^ 2 / ((b * K : ℕ) : ℝ)) *
          ((I : ℝ) ^ 4 * ((b * K : ℕ) : ℝ) ^ 3) by field_simp [hbK.ne']]
    exact (mul_le_mul hT_ge3 hpow (by positivity) hT_pos.le).trans_eq (sq _).symm
  refine ⟨Nat.cast_pos.mp hT_pos, hI_ge1, hI_le, max_le ?_ hT_geBeta⟩
  rw [fedDROHorizonThresh_def]; exact max_le hT_ge1 (max_le hT_ge2 hCD_le)
private lemma complexity_eps_algebra {b K : ℕ} (hb : 0 < b) (hK : 0 < K) {M_num T_min ε : ℝ}
    (hM : 0 < M_num) (hTmin1 : 1 ≤ T_min) (hε : 0 < ε)
    (hε₀ : ε ≤ M_num / Real.sqrt (((b * K : ℕ) : ℝ) * T_min)) :
    let T := Nat.ceil (M_num ^ 2 / (((b * K : ℕ) : ℝ) * ε ^ 2))
    0 < T ∧ T_min ≤ (T : ℝ) ∧ M_num / Real.sqrt (((b * K : ℕ) : ℝ) * (T : ℝ)) ≤ ε ∧
      (T : ℝ) ≤ 2 * M_num ^ 2 / (((b * K : ℕ) : ℝ) * ε ^ 2) ∧
      (totalSampleComplexity K b T : ℝ) ≤ (2 * M_num ^ 2) * ε ^ (-2 : ℤ) ∧
      (clientSampleComplexity b T : ℝ) ≤ (2 * M_num ^ 2) * (K : ℝ)⁻¹ * ε ^ (-2 : ℤ) := by
  intro T
  have hbK : (0 : ℝ) < ((b * K : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hb hK)
  have hTmin_pos : 0 < T_min := lt_of_lt_of_le zero_lt_one hTmin1
  have hε_sq : ε ^ 2 ≤ M_num ^ 2 / (((b * K : ℕ) : ℝ) * T_min) := by
    have h1 := pow_le_pow_left₀ hε.le hε₀ 2
    rwa [div_pow, Real.sq_sqrt (mul_pos hbK hTmin_pos).le] at h1
  have hTmin_le_ratio : T_min ≤ M_num ^ 2 / (((b * K : ℕ) : ℝ) * ε ^ 2) := by
    rw [le_div_iff₀ (mul_pos hbK (sq_pos_of_pos hε))]
    linarith [(le_div_iff₀ (mul_pos hbK hTmin_pos)).mp hε_sq]
  have hratio_le_T : M_num ^ 2 / (((b * K : ℕ) : ℝ) * ε ^ 2) ≤ (T : ℝ) := Nat.le_ceil _
  have hTmin_le_T : T_min ≤ (T : ℝ) := hTmin_le_ratio.trans hratio_le_T
  have hT : 0 < T := Nat.cast_pos.mp (lt_of_lt_of_le zero_lt_one (hTmin1.trans hTmin_le_T))
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hstat_le : M_num / Real.sqrt (((b * K : ℕ) : ℝ) * (T : ℝ)) ≤ ε := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hbK hTpos))]
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hε.le (Real.sqrt_nonneg _)) ?_
    rw [mul_pow, Real.sq_sqrt (mul_pos hbK hTpos).le]
    have := (div_le_iff₀ (mul_pos hbK (sq_pos_of_pos hε))).mp hratio_le_T; nlinarith
  have hT_ub : (T : ℝ) ≤ 2 * M_num ^ 2 / (((b * K : ℕ) : ℝ) * ε ^ 2) := by
    have hceil := Nat.ceil_lt_add_one (a := M_num ^ 2 / (((b * K : ℕ) : ℝ) * ε ^ 2))
      (by positivity)
    linarith [hTmin1.trans hTmin_le_ratio, show 2 * M_num ^ 2 / (((b * K : ℕ) : ℝ) * ε ^ 2) =
      2 * (M_num ^ 2 / (((b * K : ℕ) : ℝ) * ε ^ 2)) by ring]
  have htot_samp : (totalSampleComplexity K b T : ℝ) ≤ (2 * M_num ^ 2) * ε ^ (-2 : ℤ) := by
    rw [totalSampleComplexity_eq_mul_clientSampleComplexity, clientSampleComplexity_def,
      show ((K * (b * T) : ℕ) : ℝ) = ((b * K : ℕ) : ℝ) * (T : ℝ) by push_cast; ring,
      zpow_neg, zpow_two, ← sq]
    exact (mul_le_mul_of_nonneg_left hT_ub hbK.le).trans_eq (by field_simp [hbK.ne', hε.ne'])
  have hcli_samp :
      (clientSampleComplexity b T : ℝ) ≤ (2 * M_num ^ 2) * (K : ℝ)⁻¹ * ε ^ (-2 : ℤ) := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    rw [show (clientSampleComplexity b T : ℝ) = (K : ℝ)⁻¹ * (totalSampleComplexity K b T : ℝ) by
      rw [totalSampleComplexity_eq_mul_clientSampleComplexity]; push_cast
      field_simp [hK_pos.ne']]
    exact (mul_le_mul_of_nonneg_left htot_samp (inv_nonneg.mpr hK_pos.le)).trans_eq (by ring)
  exact ⟨hT, hTmin_le_T, hstat_le, hT_ub, htot_samp, hcli_samp⟩
omit [MeasurableSpace Ω_h] [MeasurableSpace Ω_g] [∀ k, IsProbabilityMeasure (μ_h k)]
  [∀ k, IsProbabilityMeasure (μ_g k)] in
private lemma comm_rounds_le_of_floor {b K T : ℕ} {M_num ε : ℝ} (hb : 0 < b) (hK : 0 < K)
    (hT : 0 < T) (hε : 0 < ε) (hI_ge1 : 1 ≤ Nat.floor ((T : ℝ) ^ (1 / 4 : ℝ) /
      (((b * K : ℕ) : ℝ) ^ (3 / 4 : ℝ))))
    (hT_ub : (T : ℝ) ≤ 2 * M_num ^ 2 / (((b * K : ℕ) : ℝ) * ε ^ 2)) :
    (commRounds T (Nat.floor ((T : ℝ) ^ (1 / 4 : ℝ) / (((b * K : ℕ) : ℝ) ^ (3 / 4 : ℝ)))) : ℝ) ≤
      2 * (2 * M_num ^ 2) ^ (3 / 4 : ℝ) * ε ^ (-(3 / 2 : ℝ)) := by
  let I := Nat.floor ((T : ℝ) ^ (1 / 4 : ℝ) / (((b * K : ℕ) : ℝ) ^ (3 / 4 : ℝ)))
  have hbK : (0 : ℝ) < ((b * K : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hb hK)
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  let x := (T : ℝ) ^ (1 / 4 : ℝ) / (((b * K : ℕ) : ℝ) ^ (3 / 4 : ℝ))
  have hx_lt : x < (I : ℝ) + 1 := Nat.lt_floor_add_one x
  have hI1 : (1 : ℝ) ≤ (I : ℝ) := Nat.one_le_cast.mpr hI_ge1
  have hT_div_I : (T : ℝ) / (I : ℝ) ≤ 2 * (((b * K : ℕ) : ℝ) * (T : ℝ)) ^ (3 / 4 : ℝ) := by
    have hx_pos : 0 < x := div_pos (Real.rpow_pos_of_pos hTpos _) (Real.rpow_pos_of_pos hbK _)
    have h2 := div_le_div_of_nonneg_left hTpos.le (half_pos hx_pos)
      (by linarith : x / 2 ≤ (I : ℝ))
    have hpow_split : (T : ℝ) = (T : ℝ) ^ (3 / 4 : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hTpos]; norm_num
    refine h2.trans_eq ?_; dsimp only [x]; rw [Real.mul_rpow hbK.le hTpos.le]
    conv_lhs => lhs; rw [hpow_split]
    field_simp [(Real.rpow_pos_of_pos hTpos _).ne', (Real.rpow_pos_of_pos hbK _).ne']
  have hbKT_ub : ((b * K : ℕ) : ℝ) * (T : ℝ) ≤ 2 * M_num ^ 2 / ε ^ 2 :=
    (mul_le_mul_of_nonneg_left hT_ub hbK.le).trans_eq (by field_simp [hbK.ne', hε.ne'])
  have hrpow_ub : (((b * K : ℕ) : ℝ) * (T : ℝ)) ^ (3 / 4 : ℝ) ≤
      (2 * M_num ^ 2) ^ (3 / 4 : ℝ) * ε ^ (-(3 / 2 : ℝ)) := by
    calc (((b * K : ℕ) : ℝ) * (T : ℝ)) ^ (3 / 4 : ℝ)
        ≤ (2 * M_num ^ 2 / ε ^ 2) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow (mul_nonneg hbK.le hTpos.le) hbKT_ub (by norm_num)
      _ = (2 * M_num ^ 2) ^ (3 / 4 : ℝ) * ε ^ (-(3 / 2 : ℝ)) := by
          rw [Real.div_rpow (by positivity) (sq_nonneg ε), div_eq_mul_inv,
            ← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le, ← Real.rpow_neg hε.le]; norm_num
  rw [commRounds_def]
  exact (Nat.cast_div_le : ((T / I : ℕ) : ℝ) ≤ (T : ℝ) / (I : ℝ)).trans
    (hT_div_I.trans ((mul_le_mul_of_nonneg_left hrpow_ub zero_le_two).trans_eq (by ring)))
omit [∀ k, IsProbabilityMeasure (μ_h k)] [∀ k, IsProbabilityMeasure (μ_g k)] in
private lemma mNum_pos_of_assumps {x₀ : ℝ^d} {y₀ : ℝ^d_g} (hK : 0 < K)
    (hSLip : StochLipAssump μ_g h f g gStoch L_f L_h L_g B_f B_g)
    (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g)
    (hHet : BoundedHeteroAssump h g Δ_h Δ_g) (hΦ_low : ∀ x, Φ_low ≤ fedCompositeObj h f g x) :
    0 < 2 * (fedCompositeObj h f g x₀ - Φ_low + ‖y₀ - globalInnerObj g x₀‖ ^ 2) +
        fedDROConstSigmaH L_h B_f L_g B_g L_f * σ_h ^ 2 +
        fedDROConstSigmaG L_h B_f L_g B_g L_f * σ_g ^ 2 +
        fedDROConstDeltaH L_h B_f L_g B_g L_f * Δ_h ^ 2 +
        fedDROConstDeltaG L_h B_f L_g B_g L_f * Δ_g ^ 2 := by
  have hLf := hSLip.smooth_f.2.1; have hLh := (hSLip.smooth_h ⟨0, hK⟩).2.1
  have hLg := (hSLip.smooth_g ⟨0, hK⟩).2.1; have hBf := hSLip.lip_f.1
  have hBg := (hSLip.msLip_g ⟨0, hK⟩).1
  have := fedDROConstSigmaH_pos hLh hBf hLg hBg hLf
  have := fedDROConstSigmaG_pos hLh hBf hLg hBg hLf
  have := fedDROConstDeltaH_pos hLh B_f L_g hBg L_f
  have := fedDROConstDeltaG_pos hLh hBf L_g hBg L_f
  have := sub_nonneg.mpr (hΦ_low x₀); have := hVar.sigma_h_pos; have := hVar.sigma_g_pos
  have := hHet.delta_h_pos; have := hHet.delta_g_pos; positivity
/-- Sample and communication complexity bounds under `IsStateIndepInnerNoise`:
$\mathcal{O}(\epsilon^{-2})$ total samples ($\mathcal{O}(K^{-1} \epsilon^{-2})$ per client,
linear speedup) and $\mathcal{O}(\epsilon^{-3/2})$ communication rounds. -/
theorem fedDRO_complexity_stateIndep (x₀ : ℝ^d) (y₀ : ℝ^d_g) (hK : 0 < K) (hb : 0 < b)
    (hIndep : IsStateIndepInnerNoise g gStoch)
    (hSLip : StochLipAssump μ_g h f g gStoch L_f L_h L_g B_f B_g)
    (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g)
    (hHet : BoundedHeteroAssump h g Δ_h Δ_g)
    (hΦ_low : ∀ x, Φ_low ≤ fedCompositeObj h f g x) :
    let M_num :=
      2 * (fedCompositeObj h f g x₀ - Φ_low + ‖y₀ - globalInnerObj g x₀‖ ^ 2) +
        fedDROConstSigmaH L_h B_f L_g B_g L_f * σ_h ^ 2 +
        fedDROConstSigmaG L_h B_f L_g B_g L_f * σ_g ^ 2 +
        fedDROConstDeltaH L_h B_f L_g B_g L_f * Δ_h ^ 2 +
        fedDROConstDeltaG L_h B_f L_g B_g L_f * Δ_g ^ 2
    ∃ ε₀ > 0, ∃ C_samp > 0, ∃ C_comm > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let T := Nat.ceil (M_num ^ 2 / (((b * K : ℕ) : ℝ) * ε ^ 2))
      let I := Nat.floor ((T : ℝ) ^ (1 / 4 : ℝ) / (((b * K : ℕ) : ℝ) ^ (3 / 4 : ℝ)))
      let η : ℕ → ℝ := fun _ ↦ Real.sqrt (((b * K : ℕ) : ℝ) / (T : ℝ))
      let β : ℕ → ℝ := fun r ↦ repairedCBeta B_g L_f * η r
      ∃ (hT : 0 < T), 1 ≤ I ∧
        IsEpsStationaryPoint
          ((fedDROHistMeasure b b μ_h μ_g T).prod (uniformFinMeasure T hT))
          (fedCompositeObj h f g)
          (fedDRORandomOutput f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ T) ε ∧
        (totalSampleComplexity K b T : ℝ) ≤ C_samp * ε ^ (-2 : ℤ) ∧
        (clientSampleComplexity b T : ℝ) ≤ C_samp * (K : ℝ)⁻¹ * ε ^ (-2 : ℤ) ∧
        (commRounds T I : ℝ) ≤ C_comm * ε ^ (-(3 / 2 : ℝ)) := by
  intro M_num
  have hbK_one : (1 : ℝ) ≤ ((b * K : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.mul_pos hb hK)
  have hbK : (0 : ℝ) < ((b * K : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hbK_one
  have hM_pos : 0 < M_num := mNum_pos_of_assumps hK hSLip hVar hHet hΦ_low
  let T_min := max (4 * (phiSmoothConst L_h B_f L_g B_g L_f * ((b * K : ℕ) : ℝ) + 8 * B_g ^ 2) ^ 2
    / ((b * K : ℕ) : ℝ)) (max (B_g ^ 4 * (96 * L_h ^ 2 + 96 * B_f ^ 2 * L_g ^ 2) ^ 2 /
      (((b * K : ℕ) : ℝ) * (L_h ^ 2 + 2 * B_f ^ 2 * L_g ^ 2 + 4 * max (B_g ^ 2) (B_g ^ 4) *
        L_f ^ 2) ^ 2)) (max ((216 * L_h ^ 2 + 216 * B_f ^ 2 * L_g ^ 2) ^ 2 / ((b * K : ℕ) : ℝ))
      (max (fedDROBetaThresh b K B_g L_f) (((b * K : ℕ) : ℝ) ^ 3))))
  have hTmin_one : 1 ≤ T_min := le_trans (one_le_pow₀ hbK_one) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  refine ⟨M_num / Real.sqrt (((b * K : ℕ) : ℝ) * T_min), div_pos hM_pos (Real.sqrt_pos.mpr
    (mul_pos hbK (lt_of_lt_of_le zero_lt_one hTmin_one))), 2 * M_num ^ 2, by positivity,
    2 * (2 * M_num ^ 2) ^ (3 / 4 : ℝ), by positivity, fun ε hε hε₀ ↦ ?_⟩
  intro T I η β
  obtain ⟨hT, hTmin_le_T, hstat_le, hT_ub, htot_samp, hcli_samp⟩ :=
    complexity_eps_algebra hb hK hM_pos hTmin_one hε hε₀
  simp only [T_min, max_le_iff] at hTmin_le_T
  obtain ⟨hT1, hT2, hT3, hTBeta, hTBK3⟩ := hTmin_le_T
  obtain ⟨_, hI_ge1, hI_le, hThresh⟩ := complexity_thresh_from_Tmin hb hK hT1 hT2 hT3 hTBeta hTBK3
  have hstat_raw := fedDRO_localUpdates_stateIndep (η := η) (β := β) (x₀ := x₀) (y₀ := y₀)
    hK hb hI_ge1 hT hI_le hIndep (fun _ ↦ rfl) (fun _ ↦ rfl) hThresh hSLip hVar hHet hΦ_low
  rw [isEpsStationaryPoint_iff] at hstat_raw
  exact ⟨hT, hI_ge1, (isEpsStationaryPoint_iff _ _ _ _).mpr ⟨hstat_raw.1,
    hstat_raw.2.trans hstat_le⟩, htot_samp, hcli_samp, comm_rounds_le_of_floor hb hK hT hε hI_ge1
    hT_ub⟩
/-- Repaired sample complexity bound ($I = 1$, general state-dependent noise without
`IsStateIndepInnerNoise`): $\mathcal{O}(\epsilon^{-2})$ total samples and $\mathcal{O}(K^{-1}
\epsilon^{-2})$ samples per client. -/
theorem fedDRO_complexity_repaired (x₀ : ℝ^d) (y₀ : ℝ^d_g) (hK : 0 < K) (hb : 0 < b)
    (hSLip : StochLipAssump μ_g h f g gStoch L_f L_h L_g B_f B_g)
    (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g)
    (hHet : BoundedHeteroAssump h g Δ_h Δ_g)
    (hΦ_low : ∀ x, Φ_low ≤ fedCompositeObj h f g x) :
    let M_num :=
      2 * (fedCompositeObj h f g x₀ - Φ_low + ‖y₀ - globalInnerObj g x₀‖ ^ 2) +
        fedDROConstSigmaH L_h B_f L_g B_g L_f * σ_h ^ 2 +
        fedDROConstSigmaG L_h B_f L_g B_g L_f * σ_g ^ 2 +
        fedDROConstDeltaH L_h B_f L_g B_g L_f * Δ_h ^ 2 +
        fedDROConstDeltaG L_h B_f L_g B_g L_f * Δ_g ^ 2
    ∃ ε₀ > 0, ∃ C_samp > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let T := Nat.ceil (M_num ^ 2 / (((b * K : ℕ) : ℝ) * ε ^ 2))
      let η : ℕ → ℝ := fun _ ↦ Real.sqrt (((b * K : ℕ) : ℝ) / (T : ℝ))
      let β : ℕ → ℝ := fun r ↦ repairedCBeta B_g L_f * η r
      ∃ (hT : 0 < T),
        IsEpsStationaryPoint
          ((fedDROHistMeasure b b μ_h μ_g T).prod (uniformFinMeasure T hT))
          (fedCompositeObj h f g)
          (fedDRORandomOutput f gradHStoch gStoch adjJacGStoch η β 1 x₀ y₀ T) ε ∧
        (totalSampleComplexity K b T : ℝ) ≤ C_samp * ε ^ (-2 : ℤ) ∧
        (clientSampleComplexity b T : ℝ) ≤ C_samp * (K : ℝ)⁻¹ * ε ^ (-2 : ℤ) := by
  intro M_num
  have hbK : (0 : ℝ) < ((b * K : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hb hK)
  have hM_pos : 0 < M_num := mNum_pos_of_assumps hK hSLip hVar hHet hΦ_low
  let T_min := max (max (fedDROHorizonThresh b K 1 L_f L_h L_g B_f B_g)
    (fedDROBetaThresh b K B_g L_f)) 1
  have hTmin_one : 1 ≤ T_min := le_max_right _ _
  refine ⟨M_num / Real.sqrt (((b * K : ℕ) : ℝ) * T_min), div_pos hM_pos (Real.sqrt_pos.mpr
    (mul_pos hbK (lt_of_lt_of_le zero_lt_one hTmin_one))), 2 * M_num ^ 2, by positivity,
    fun ε hε hε₀ ↦ ?_⟩
  intro T η β
  obtain ⟨hT, hTmin_le_T, hstat_le, _, htot_samp, hcli_samp⟩ :=
    complexity_eps_algebra hb hK hM_pos hTmin_one hε hε₀
  have hstat_raw := fedDRO_localUpdates_repaired (η := η) (β := β) (x₀ := x₀) (y₀ := y₀)
    hK hb hT (fun _ ↦ rfl) (fun _ ↦ rfl) ((le_max_left _ _).trans hTmin_le_T) hSLip hVar hHet
    hΦ_low
  rw [isEpsStationaryPoint_iff] at hstat_raw
  exact ⟨hT, (isEpsStationaryPoint_iff _ _ _ _).mpr ⟨hstat_raw.1, hstat_raw.2.trans hstat_le⟩,
    htot_samp, hcli_samp⟩
/-- Repaired sample and communication complexity bound for any fixed local-update frequency
$I \ge 1$ under general state-dependent inner noise (without `IsStateIndepInnerNoise`):
$\mathcal{O}(\epsilon^{-2})$ total samples, $\mathcal{O}(K^{-1} \epsilon^{-2})$ samples per client
(linear speedup), and $\mathcal{O}(\epsilon^{-2})$ communication rounds. -/
theorem fedDRO_complexity_repaired_fixed_I (x₀ : ℝ^d) (y₀ : ℝ^d_g) (hK : 0 < K) (hb : 0 < b)
    {I : ℕ} (hI : 1 ≤ I)
    (hSLip : StochLipAssump μ_g h f g gStoch L_f L_h L_g B_f B_g)
    (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g)
    (hHet : BoundedHeteroAssump h g Δ_h Δ_g)
    (hΦ_low : ∀ x, Φ_low ≤ fedCompositeObj h f g x) :
    let M_eff :=
      2 * (fedCompositeObj h f g x₀ - Φ_low + ‖y₀ - globalInnerObj g x₀‖ ^ 2) +
        fedDROConstSigmaH L_h B_f L_g B_g L_f * σ_h ^ 2 +
        fedDROConstSigmaG L_h B_f L_g B_g L_f * σ_g ^ 2 +
        fedDROConstDeltaH L_h B_f L_g B_g L_f * Δ_h ^ 2 +
        fedDROConstDeltaG L_h B_f L_g B_g L_f * Δ_g ^ 2 +
        2 * (I : ℝ) *
          (10 * B_g ^ 2 / (b : ℝ) * σ_h ^ 2 + 10 * B_f ^ 2 * B_g ^ 2 / (b : ℝ) * σ_g ^ 2 +
            30 * B_g ^ 2 * Δ_h ^ 2 + 30 * B_f ^ 2 * B_g ^ 2 * Δ_g ^ 2)
    ∃ ε₀ > 0, ∃ C_samp > 0, ∃ C_comm > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let T := Nat.ceil (M_eff ^ 2 / (((b * K : ℕ) : ℝ) * ε ^ 2))
      let η : ℕ → ℝ := fun _ ↦ Real.sqrt (((b * K : ℕ) : ℝ) / (T : ℝ))
      let β : ℕ → ℝ := fun r ↦ repairedCBeta B_g L_f * η r
      ∃ (hT : 0 < T),
        IsEpsStationaryPoint
          ((fedDROHistMeasure b b μ_h μ_g T).prod (uniformFinMeasure T hT))
          (fedCompositeObj h f g)
          (fedDRORandomOutput f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ T) ε ∧
        (totalSampleComplexity K b T : ℝ) ≤ C_samp * ε ^ (-2 : ℤ) ∧
        (clientSampleComplexity b T : ℝ) ≤ C_samp * (K : ℝ)⁻¹ * ε ^ (-2 : ℤ) ∧
        (commRounds T I : ℝ) ≤ C_comm * ε ^ (-2 : ℤ) := by
  intro M_eff
  have hbK : (0 : ℝ) < ((b * K : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hb hK)
  have hIpos : (0 : ℝ) < (I : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hI)
  have hM0_pos := mNum_pos_of_assumps (x₀ := x₀) (y₀ := y₀) hK hSLip hVar hHet hΦ_low
  have hSync_nn : 0 ≤ 2 * (I : ℝ) *
      (10 * B_g ^ 2 / (b : ℝ) * σ_h ^ 2 + 10 * B_f ^ 2 * B_g ^ 2 / (b : ℝ) * σ_g ^ 2 +
        30 * B_g ^ 2 * Δ_h ^ 2 + 30 * B_f ^ 2 * B_g ^ 2 * Δ_g ^ 2) := by
    have := (hSLip.msLip_g ⟨0, hK⟩).1; have := hSLip.lip_f.1; positivity
  have hMeff_pos : 0 < M_eff := by dsimp only [M_eff]; linarith
  let T_min := max (max (fedDROHorizonThresh b K I L_f L_h L_g B_f B_g)
    (fedDROBetaThresh b K B_g L_f)) (max ((I : ℝ) ^ 4 * ((b * K : ℕ) : ℝ) ^ 3) 1)
  have hTmin_one : 1 ≤ T_min := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨M_eff / Real.sqrt (((b * K : ℕ) : ℝ) * T_min), div_pos hMeff_pos (Real.sqrt_pos.mpr
    (mul_pos hbK (lt_of_lt_of_le zero_lt_one hTmin_one))), 2 * M_eff ^ 2, by positivity,
    2 * M_eff ^ 2 / (((b * K : ℕ) : ℝ) * (I : ℝ)), by positivity, fun ε hε hε₀ ↦ ?_⟩
  intro T η β
  obtain ⟨hT, hTmin_le_T, hstat_le, hT_ub, htot_samp, hcli_samp⟩ :=
    complexity_eps_algebra hb hK hMeff_pos hTmin_one hε hε₀
  have hThresh : max (fedDROHorizonThresh b K I L_f L_h L_g B_f B_g)
      (fedDROBetaThresh b K B_g L_f) ≤ (T : ℝ) := (le_max_left _ _).trans hTmin_le_T
  have hpow : (I : ℝ) ^ 4 * ((b * K : ℕ) : ℝ) ^ 3 ≤ (T : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hTmin_le_T
  have hstat_raw := fedDRO_localUpdates_repaired_of_le (C_I := (I : ℝ)) (η := η) (β := β)
    (x₀ := x₀) (y₀ := y₀) hK hb hI hT le_rfl hpow (fun _ ↦ rfl) (fun _ ↦ rfl) hThresh hSLip hVar
    hHet hΦ_low
  rw [isEpsStationaryPoint_iff] at hstat_raw
  have hcomm : (commRounds T I : ℝ) ≤
      (2 * M_eff ^ 2 / (((b * K : ℕ) : ℝ) * (I : ℝ))) * ε ^ (-2 : ℤ) := by
    rw [commRounds_def, zpow_neg, zpow_two, ← sq]
    refine (Nat.cast_div_le : ((T / I : ℕ) : ℝ) ≤ (T : ℝ) / (I : ℝ)).trans ?_
    refine (div_le_div_of_nonneg_right hT_ub hIpos.le).trans_eq ?_
    field_simp [hbK.ne', hIpos.ne', hε.ne']
  exact ⟨hT, (isEpsStationaryPoint_iff _ _ _ _).mpr ⟨hstat_raw.1, hstat_raw.2.trans hstat_le⟩,
    htot_samp, hcli_samp, hcomm⟩
end LocalAndComplexity
/-! ## Section 6: Joint Non-Vacuity / Intended-Domain Rademacher Instantiations -/
attribute [local instance] isProbabilityMeasure_rademacherMeasure
private lemma rademacher_thresh_le {T : ℕ} (hT : 8640 ≤ T) :
    max (fedDROHorizonThresh 1 2 2 1 2 1 1 1) (fedDROBetaThresh 1 2 1 1) ≤ (T : ℝ) := by
  have h8640 : max (fedDROHorizonThresh 1 2 2 1 2 1 1 1) (fedDROBetaThresh 1 2 1 1) ≤
      (8640 : ℝ) := by
    rw [fedDROHorizonThresh_def, fedDROBetaThresh_def, phiSmoothConst_def, repairedCBeta_def]
    norm_num
  exact h8640.trans (Nat.cast_le.mpr hT)
/-- Joint non-vacuity instantiation of `fedDRO_convergence_thm5_stateIndep` on the
additive-noise two-client Rademacher model (`radNonDegH`, `radNonDegF`, `radNonDegG`,
`radNonDegGradHStoch`, `radAddGStoch`, `radAddAdjJacGStoch`) with $I = 2$ local updates for
every horizon $T \ge 8640$. -/
theorem fedDRO_convergence_radAdd {T : ℕ} (hT : 8640 ≤ T) :
    let μ : Fin 2 → Measure Bool := fun _ ↦ rademacherMeasure
    let η : ℕ → ℝ := fun _ ↦ Real.sqrt (((1 * 2 : ℕ) : ℝ) / (T : ℝ))
    let β : ℕ → ℝ := fun r ↦ repairedCBeta 1 1 * η r
    IsEpsStationaryPoint
      ((fedDROHistMeasure 1 1 μ μ T).prod
        (uniformFinMeasure T (lt_of_lt_of_le (by decide) hT)))
      (fedCompositeObj radNonDegH radNonDegF radNonDegG)
      (fedDRORandomOutput radNonDegF radNonDegGradHStoch radAddGStoch radAddAdjJacGStoch η β 2 0 0
        T)
      (2 * (fedCompositeObj radNonDegH radNonDegF radNonDegG 0 - 0 +
            ‖(0 : ℝ^1) - globalInnerObj radNonDegG 0‖ ^ 2) /
          Real.sqrt (((1 * 2 : ℕ) : ℝ) * (T : ℝ)) +
        fedDRORateCoeff 1 2 T 2 *
          (fedDROConstSigmaH 2 1 1 1 1 * 1 ^ 2 + fedDROConstSigmaG 2 1 1 1 1 * 1 ^ 2) +
        fedDRORateCoeff 1 2 T 2 *
          (fedDROConstDeltaH 2 1 1 1 1 * 1 ^ 2 + fedDROConstDeltaG 2 1 1 1 1 * 1 ^ 2)) :=
  (fedDRO_convergence_thm5_stateIndep (K := 2) (b := 1) (I := 2) (T := T) (Φ_low := 0) (x₀ := 0)
    (y₀ := 0) (μ_h := fun _ ↦ rademacherMeasure) (μ_g := fun _ ↦ rademacherMeasure)
    (by decide) (by decide) (by decide) (lt_of_lt_of_le (by decide) hT)
    ((isStateIndepInnerNoise_iff radNonDegG radAddGStoch).mpr radAddGStoch_sub_eq) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (rademacher_thresh_le hT) stochLipAssump_radAdd boundedVarAssump_radAdd
    boundedHeteroAssump_radNonDeg fedCompositeObj_radNonDeg_nonneg).2
/-- Joint non-vacuity instantiation of `fedDRO_complexity_stateIndep` on the additive-noise
two-client Rademacher model (`radAdd*`). -/
theorem fedDRO_complexity_radAdd :
    let μ : Fin 2 → Measure Bool := fun _ ↦ rademacherMeasure
    let M_num :=
      2 * (fedCompositeObj radNonDegH radNonDegF radNonDegG 0 - 0 +
            ‖(0 : ℝ^1) - globalInnerObj radNonDegG 0‖ ^ 2) +
        fedDROConstSigmaH 2 1 1 1 1 * 1 ^ 2 +
        fedDROConstSigmaG 2 1 1 1 1 * 1 ^ 2 +
        fedDROConstDeltaH 2 1 1 1 1 * 1 ^ 2 +
        fedDROConstDeltaG 2 1 1 1 1 * 1 ^ 2
    ∃ ε₀ > 0, ∃ C_samp > 0, ∃ C_comm > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let T := Nat.ceil (M_num ^ 2 / (((1 * 2 : ℕ) : ℝ) * ε ^ 2))
      let I := Nat.floor ((T : ℝ) ^ (1 / 4 : ℝ) / (((1 * 2 : ℕ) : ℝ) ^ (3 / 4 : ℝ)))
      let η : ℕ → ℝ := fun _ ↦ Real.sqrt (((1 * 2 : ℕ) : ℝ) / (T : ℝ))
      let β : ℕ → ℝ := fun r ↦ repairedCBeta 1 1 * η r
      ∃ (hT : 0 < T), 1 ≤ I ∧
        IsEpsStationaryPoint
          ((fedDROHistMeasure 1 1 μ μ T).prod (uniformFinMeasure T hT))
          (fedCompositeObj radNonDegH radNonDegF radNonDegG)
          (fedDRORandomOutput radNonDegF radNonDegGradHStoch radAddGStoch radAddAdjJacGStoch η β
            I 0 0 T) ε ∧
        (totalSampleComplexity 2 1 T : ℝ) ≤ C_samp * ε ^ (-2 : ℤ) ∧
        (clientSampleComplexity 1 T : ℝ) ≤ C_samp * (2 : ℝ)⁻¹ * ε ^ (-2 : ℤ) ∧
        (commRounds T I : ℝ) ≤ C_comm * ε ^ (-(3 / 2 : ℝ)) :=
  fedDRO_complexity_stateIndep (K := 2) (b := 1) (Φ_low := 0) (0 : ℝ^1) (0 : ℝ^1)
    (by decide) (by decide)
    ((isStateIndepInnerNoise_iff radNonDegG radAddGStoch).mpr radAddGStoch_sub_eq)
    stochLipAssump_radAdd boundedVarAssump_radAdd boundedHeteroAssump_radNonDeg
    fedCompositeObj_radNonDeg_nonneg
/-- Joint non-vacuity instantiation of `fedDRO_convergence_thm5_repaired` on the genuinely
state-dependent non-degenerate two-client Rademacher model (`radNonDeg*`) with $I = 2$ local
updates for every horizon $T \ge 8640$. -/
theorem fedDRO_convergence_radNonDeg {T : ℕ} (hT : 8640 ≤ T) :
    let μ : Fin 2 → Measure Bool := fun _ ↦ rademacherMeasure
    let η : ℕ → ℝ := fun _ ↦ Real.sqrt (((1 * 2 : ℕ) : ℝ) / (T : ℝ))
    let β : ℕ → ℝ := fun r ↦ repairedCBeta 1 1 * η r
    IsEpsStationaryPoint
      ((fedDROHistMeasure 1 1 μ μ T).prod
        (uniformFinMeasure T (lt_of_lt_of_le (by decide) hT)))
      (fedCompositeObj radNonDegH radNonDegF radNonDegG)
      (fedDRORandomOutput radNonDegF radNonDegGradHStoch radNonDegGStoch radNonDegAdjJacGStoch η β
        2 0 0 T)
      (2 * (fedCompositeObj radNonDegH radNonDegF radNonDegG 0 - 0 +
            ‖(0 : ℝ^1) - globalInnerObj radNonDegG 0‖ ^ 2) /
          Real.sqrt (((1 * 2 : ℕ) : ℝ) * (T : ℝ)) +
        fedDRORateCoeff 1 2 T 2 *
          (fedDROConstSigmaH 2 1 1 1 1 * 1 ^ 2 + fedDROConstSigmaG 2 1 1 1 1 * 1 ^ 2) +
        fedDRORateCoeff 1 2 T 2 *
          (fedDROConstDeltaH 2 1 1 1 1 * 1 ^ 2 + fedDROConstDeltaG 2 1 1 1 1 * 1 ^ 2) +
        (2 * ((2 : ℝ) - 1) ^ 2 / ((2 : ℝ) * Real.sqrt (((1 * 2 : ℕ) : ℝ) * (T : ℝ)))) *
          (10 * 1 ^ 2 / (1 : ℝ) * 1 ^ 2 + 10 * 1 ^ 2 * 1 ^ 2 / (1 : ℝ) * 1 ^ 2 +
            30 * 1 ^ 2 * 1 ^ 2 + 30 * 1 ^ 2 * 1 ^ 2 * 1 ^ 2)) := by
  convert (fedDRO_convergence_thm5_repaired (K := 2) (b := 1) (I := 2) (T := T)
    (Φ_low := 0) (x₀ := 0) (y₀ := 0) (μ_h := fun _ ↦ rademacherMeasure)
    (μ_g := fun _ ↦ rademacherMeasure) (by decide) (by decide) (by decide)
    (lt_of_lt_of_le (by decide) hT) (fun _ ↦ rfl) (fun _ ↦ rfl) (rademacher_thresh_le hT)
    stochLipAssump_radNonDeg boundedVarAssump_radNonDeg boundedHeteroAssump_radNonDeg
    fedCompositeObj_radNonDeg_nonneg).2 using 2
  norm_num
end Papers.arxiv_2311_12652
