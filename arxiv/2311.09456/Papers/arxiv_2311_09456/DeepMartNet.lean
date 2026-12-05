module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Cai, Andrew He, Daniel Margolis,
   "DeepMartNet: A Martingale-Based Deep Neural Network Learning Method for Dirichlet BVPs and
   Eigenvalue Problems of Elliptic PDEs in \(\mathbb{R}\)\(^{d}\)", arXiv:2311.09456v2,
   https://arxiv.org/abs/2311.09456v2, DOI: https://doi.org/10.1137/24m1630773. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import PaperLib.Probability.Diffusion.MartingaleProblem
public import PaperLib.Probability.Martingale.OptionalStopping.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Martingale.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import TauCeti.MeasureTheory.Function.ConditionalExpectation.UniformIntegrable
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.CountableStopping
import TauCeti.Probability.Process.StoppingApproximation

/-!
# DeepMartNet: Martingale Formulations, Quadrature, Losses, and Mini-Batch Factorization

This module formalizes the mathematical foundations of the DeepMartNet algorithm from
`arXiv:2311.09456v2` (`DeepMartDirichlet.tex`, Sections 4–5):

1. **Martingale increment and conditional-average characterizations**: vanishing conditional
   expectations and set integrals on $\mathcal{F}_s$-measurable events, conditional-average
   invariance, the Dynkin pathwise increment identity, and an explicit continuous-time process with
   constant zero expectation that is not a martingale.
2. **Optional stopping characterization**: sufficiency of equal expectations across bounded
   stopping times $S \le T$ (with unbounded and extended stopped-value corollaries) together with
   the two-way equivalence for right-continuous martingales on finite measure spaces via dyadic
   upward stopping-time approximation and uniform integrability.
3. **Composite trapezoidal quadrature, stopped exit vanishing, and drift-free formulation**:
   exact weights and sum identities, bridge to `intervalIntegral.compositeTrapezoidal` with
   $O(\Delta t^2)$ error bound, stopped exit vanishing, and drift-free martingale $M_t^*$.
4. **Multivariate Euler–Maruyama discretization and DeepMartNet losses**: vector-matrix
   Euler–Maruyama stepping on $\mathbb{R}^d$, BVP and eigenvalue Martingale, boundary,
   Feynman–Kac, normalization, total, and fractional-power losses, nonnegativity, exact zero-loss
   characterizations, eigenvalue anti-collapse, scale normalization, and mini-batch sizing.
5. **Markov transition kernel factorization of mini-batch increments**: exact integral
   factorization against `Measure.compProd` and `Measure.bind` for Markov transition kernels.

## Main declarations

* `Papers.arxiv_2311_09456.setIntegral_sub_eq_zero_of_martingale`,
  `Papers.arxiv_2311_09456.condAverage_sub_eq_zero_of_martingale`,
  `Papers.arxiv_2311_09456.martingale_iff_forall_setIntegral_sub_eq_zero`,
  `Papers.arxiv_2311_09456.exists_constant_expectation_not_martingale`.
* `Papers.arxiv_2311_09456.martingale_of_forall_bounded_stoppingTime_integral_eq`,
  `Papers.arxiv_2311_09456.martingale_iff_forall_bounded_stoppingTime_integral_eq`.
* `Papers.arxiv_2311_09456.trapezoidalWeight`,
  `Papers.arxiv_2311_09456.trapezoidalMartingaleIncrement`,
  `Papers.arxiv_2311_09456.trapezoidalMartingaleIncrement_eq_sub_compositeTrapezoidal`,
  `Papers.arxiv_2311_09456.abs_dynkinIncrement_sub_trapezoidal_le`,
  `Papers.arxiv_2311_09456.driftFreeMartingaleProcess`,
  `Papers.arxiv_2311_09456.op_add_potential_eq_iff_driftFree_eq`.
* `Papers.arxiv_2311_09456.eulerMaruyamaMultiStep`,
  `Papers.arxiv_2311_09456.eulerMaruyamaMultiPath`,
  `Papers.arxiv_2311_09456.deepMartBVPTotalLoss`,
  `Papers.arxiv_2311_09456.deepMartFKPointLoss`,
  `Papers.arxiv_2311_09456.deepMartEigTotalLoss`,
  `Papers.arxiv_2311_09456.deepMartFractionalTotalLoss`,
  `Papers.arxiv_2311_09456.eigStabilizationPenalty`,
  `Papers.arxiv_2311_09456.deepMartEigTotalLoss_zero_func_pos`,
  `Papers.arxiv_2311_09456.exists_pos_smul_deepMartNormalLoss_eq_zero`,
  `Papers.arxiv_2311_09456.exists_minibatch_card_between`.
* `Papers.arxiv_2311_09456.remark_batch_kernel_compProd_factorization`,
  `Papers.arxiv_2311_09456.remark_batch_kernel_factorization`.

## Source correspondence

Corresponds to `DeepMartDirichlet.tex` (`arXiv:2311.09456v2`):
* Conditional-average and increment identities: `setIntegral_sub_eq_zero_of_martingale`,
  `condAverage_sub_eq_zero_of_martingale`, `martingale_iff_forall_setIntegral_sub_eq_zero`,
  `exists_constant_expectation_not_martingale`.
* Bounded stopping-time characterization of martingales:
  `martingale_of_forall_bounded_stoppingTime_integral_eq`,
  `martingale_iff_forall_bounded_stoppingTime_integral_eq`.
* Composite trapezoidal increment quadrature and drift-free martingale: `trapezoidalWeight`,
  `trapezoidalMartingaleIncrement`, `abs_dynkinIncrement_sub_trapezoidal_le`,
  `driftFreeMartingaleProcess`.
* Euler--Maruyama discretization and DeepMartNet losses: `eulerMaruyamaMultiStep`,
  `deepMartBVPTotalLoss`, `deepMartFKPointLoss`, `deepMartEigTotalLoss`,
  `deepMartFractionalTotalLoss`, `eigStabilizationPenalty`, `exists_minibatch_card_between`.
* Markov transition kernel mini-batch factorization:
  `remark_batch_kernel_compProd_factorization`, `remark_batch_kernel_factorization`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_09456

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Martingale Increment and Conditional-Average Characterizations -/

section MartingaleCharacterizations

variable {Ω ι E : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {ℱ : Filtration ι mΩ}

/-- For an $\mathcal{F}$-martingale $M$ and times $s \le t$, the conditional expectation of
$M_t - M_s$ given $\mathcal{F}_s$ vanishes $P$-almost surely. -/
theorem condExp_sub_ae_eq_zero_of_martingale [SigmaFiniteFiltration P ℱ]
    {M : ι → Ω → E} (hM : Martingale M ℱ P) {s t : ι} (hst : s ≤ t) :
    P[M t - M s | ℱ s] =ᵐ[P] 0 := by
  have hself := condExp_of_stronglyMeasurable (ℱ.le s) (hM.stronglyMeasurable s) (hM.integrable s)
  filter_upwards [condExp_sub (m := ℱ s) (hM.integrable t) (hM.integrable s),
    hM.condExp_ae_eq hst] with ω h₁ h₂
  simp only [Pi.sub_apply, Pi.zero_apply] at h₁ h₂ ⊢
  rw [h₁, hself, h₂, sub_self]

/-- For an $\mathcal{F}$-martingale $M$, times $s \le t$, and any $\mathcal{F}_s$-measurable
event $A$, the set integral of $M_t - M_s$ over $A$ equals zero. -/
theorem setIntegral_sub_eq_zero_of_martingale [SigmaFiniteFiltration P ℱ]
    {M : ι → Ω → E} (hM : Martingale M ℱ P) {s t : ι} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, (M t ω - M s ω) ∂P = 0 := by
  rw [integral_sub (hM.integrable t).integrableOn (hM.integrable s).integrableOn,
    hM.setIntegral_eq hst hA, sub_self]

/-- For a real $\mathcal{F}$-martingale $M$, times $s \le t$, and any $\mathcal{F}_s$-measurable
event $A$ with $P(A) \ne 0$, $(P(A))^{-1} \int_A (M_t - M_s)\,\mathrm{d}P = 0$. -/
theorem condAverage_sub_eq_zero_of_martingale [SigmaFiniteFiltration P ℱ]
    {M : ι → Ω → ℝ} (hM : Martingale M ℱ P) {s t : ι} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) (hAne : P.real A ≠ 0) :
    (P.real A)⁻¹ * ∫ ω in A, (M t ω - M s ω) ∂P = 0 := by
  refine (inv_mul_eq_iff_eq_mul₀ hAne).mpr ?_
  rw [mul_zero]
  exact setIntegral_sub_eq_zero_of_martingale hM hst hA

/-- For a real $\mathcal{F}$-martingale $M$, times $s \le t$, and any $\mathcal{F}_s$-measurable
event $A$ with $P(A) \ne 0$, the conditional averages of $M_t$ and $M_s$ given $A$ agree. -/
theorem condAverage_eq_of_martingale [SigmaFiniteFiltration P ℱ]
    {M : ι → Ω → ℝ} (hM : Martingale M ℱ P) {s t : ι} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) (hAne : P.real A ≠ 0) :
    (P.real A)⁻¹ * ∫ ω in A, M t ω ∂P = (P.real A)⁻¹ * ∫ ω in A, M s ω ∂P := by
  have hsub := condAverage_sub_eq_zero_of_martingale hM hst hA hAne
  rw [integral_sub (hM.integrable t).integrableOn (hM.integrable s).integrableOn,
    mul_sub, sub_eq_zero] at hsub
  exact hsub

/-- An adapted integrable process is an $\mathcal{F}$-martingale if and only if for all $s \le t$
and $A \in \mathcal{F}_s$, the set integral of $M_t - M_s$ over $A$ is zero. -/
theorem martingale_iff_forall_setIntegral_sub_eq_zero [SigmaFiniteFiltration P ℱ]
    {M : ι → Ω → E} (hM : StronglyAdapted ℱ M) (hint : ∀ t, Integrable (M t) P) :
    Martingale M ℱ P ↔
      ∀ s t, s ≤ t → ∀ A, MeasurableSet[ℱ s] A → ∫ ω in A, (M t ω - M s ω) ∂P = 0 := by
  rw [hM.martingale_iff_setIntegral_eq hint]
  refine ⟨fun h s t hst A hA ↦ ?_, fun h s t hst A hA ↦ ?_⟩
  · rw [integral_sub (hint t).integrableOn (hint s).integrableOn, h s t hst A hA, sub_self]
  · have hsub := h s t hst A hA
    rw [integral_sub (hint t).integrableOn (hint s).integrableOn, sub_eq_zero] at hsub
    exact hsub.symm

/-- Every $\mathcal{F}$-martingale has zero expected increment $\int (M_t - M_s)\,\mathrm{d}P = 0$
for $s \le t$. -/
theorem integral_sub_eq_zero_of_martingale [SigmaFiniteFiltration P ℱ]
    {M : ι → Ω → E} (hM : Martingale M ℱ P) {s t : ι} (hst : s ≤ t) :
    ∫ ω, (M t ω - M s ω) ∂P = 0 := by
  simpa only [Measure.restrict_univ] using
    setIntegral_sub_eq_zero_of_martingale hM hst (@MeasurableSet.univ Ω (ℱ s))

/-- Every $\mathcal{F}$-martingale has constant expectation $\int M_t\,\mathrm{d}P =
\int M_s\,\mathrm{d}P$ for $s \le t$. -/
theorem integral_eq_of_martingale [SigmaFiniteFiltration P ℱ]
    {M : ι → Ω → E} (hM : Martingale M ℱ P) {s t : ι} (hst : s ≤ t) :
    ∫ ω, M t ω ∂P = ∫ ω, M s ω ∂P := by
  have hsub := integral_sub_eq_zero_of_martingale hM hst
  rw [integral_sub (hM.integrable t) (hM.integrable s), sub_eq_zero] at hsub
  exact hsub

/-- Pathwise Dynkin increment formula when $L u(x) = f(x, u(x)) - v(x)$ under interval
integrability on $[0, s]$ and $[s, t]$. -/
theorem dynkinProcess_sub_eq_of_pde_rhs {E' : Type*} (L : (E' → ℝ) → E' → ℝ)
    (X : ℝ≥0 → Ω → E') (u : E' → ℝ) (f : E' → ℝ → ℝ) (v : E' → ℝ) {s t : ℝ≥0} {ω : Ω}
    (hL : ∀ x, L u x = f x (u x) - v x)
    (hs : IntervalIntegrable
      (fun z : ℝ ↦ f (X z.toNNReal ω) (u (X z.toNNReal ω)) - v (X z.toNNReal ω))
      volume 0 (s : ℝ))
    (hst : IntervalIntegrable
      (fun z : ℝ ↦ f (X z.toNNReal ω) (u (X z.toNNReal ω)) - v (X z.toNNReal ω))
      volume (s : ℝ) (t : ℝ)) :
    dynkinProcess L X u t ω - dynkinProcess L X u s ω =
      u (X t ω) - u (X s ω) -
        ∫ z in (s : ℝ)..(t : ℝ),
          (f (X z.toNNReal ω) (u (X z.toNNReal ω)) - v (X z.toNNReal ω)) := by
  have hfun : (fun z : ℝ ↦ L u (X z.toNNReal ω)) =
      fun z : ℝ ↦ f (X z.toNNReal ω) (u (X z.toNNReal ω)) - v (X z.toNNReal ω) :=
    funext fun z ↦ hL (X z.toNNReal ω)
  have h1 := dynkinProcess_sub L X u (hfun ▸ hs) (hfun ▸ hst)
  rwa [intervalIntegral.integral_congr fun z _ ↦ hL (X z.toNNReal ω)] at h1

/-- **Constant expectation does not imply martingale**: there exists a probability space, a
filtration indexed by $\mathbb{R}_{\ge 0}$, and an adapted integrable process $M$ with
$\int M_t\,\mathrm{d}P = 0$ for every $t \ge 0$ that is not a martingale. -/
theorem exists_constant_expectation_not_martingale :
    ∃ (P : Measure Bool) (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool))
      (M : ℝ≥0 → Bool → ℝ),
      IsProbabilityMeasure P ∧ StronglyAdapted ℱ M ∧ (∀ t, Integrable (M t) P) ∧
        (∀ t, ∫ ω, M t ω ∂P = 0) ∧ (∀ s t, ∫ ω, (M t ω - M s ω) ∂P = 0) ∧
        ¬ Martingale M ℱ P := by
  let P : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool) :=
    ⟨fun _ ↦ ⊤, fun _ _ _ ↦ le_rfl, fun _ ↦ le_top⟩
  let M : ℝ≥0 → Bool → ℝ := fun t ω ↦ if ω then (t : ℝ) else -(t : ℝ)
  have hPprob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply, Set.mem_univ,
      Set.indicator_of_mem, Pi.one_apply, mul_one]
    exact ENNReal.add_halves 1
  have hP1fin : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  have hP2fin : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
  have hAd : StronglyAdapted ℱ M := fun t ↦
    (stronglyMeasurable_const (b := (t : ℝ))).ite
      (trivial : MeasurableSet[ℱ t] {ω : Bool | ω = true}) stronglyMeasurable_const
  have hint : ∀ t, Integrable (M t) P := fun _ ↦ Integrable.of_finite
  have hzero : ∀ t, ∫ ω, M t ω ∂P = 0 := fun t ↦ by
    dsimp only [P]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp [M]
  have hdiff : ∀ s t, ∫ ω, (M t ω - M s ω) ∂P = 0 := fun s t ↦ by
    rw [integral_sub (hint t) (hint s), hzero t, hzero s, sub_zero]
  refine ⟨P, ℱ, M, hPprob, hAd, hint, hzero, hdiff, fun hMart ↦ ?_⟩
  have hA : MeasurableSet[ℱ 0] ({true} : Set Bool) := trivial
  have hset := hMart.setIntegral_eq (by norm_num : (0 : ℝ≥0) ≤ 1) hA
  have h0 : ∫ ω in ({true} : Set Bool), M 0 ω ∂P = 0 := by
    simp only [M, NNReal.coe_zero, neg_zero, ite_self, integral_zero]
  have h1 : ∫ ω in ({true} : Set Bool), M 1 ω ∂P = 1 / 2 := by
    rw [← integral_indicator (measurableSet_singleton true)]
    dsimp only [P]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp [M]
  linarith

end MartingaleCharacterizations

/-! ### 2. Optional Stopping Characterization of Continuous-Time Martingales -/

section OptionalStoppingCharacterization

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {ℱ : Filtration ℝ≥0 mΩ}

/-- **Sufficiency of bounded optional stopping**: an adapted integrable process $M$ on
$[0, \infty)$ is an $\mathcal{F}$-martingale whenever $\mathbb{E}[M_S] = \mathbb{E}[M_T]$ for
all bounded $\mathcal{F}$-stopping times $S \le T$. -/
theorem martingale_of_forall_bounded_stoppingTime_integral_eq [SigmaFiniteFiltration P ℱ]
    {M : ℝ≥0 → Ω → E} (hM : StronglyAdapted ℱ M) (hint : ∀ t : ℝ≥0, Integrable (M t) P)
    (hstop : ∀ S T : Ω → WithTop ℝ≥0, IsStoppingTime ℱ S → IsStoppingTime ℱ T → S ≤ T →
      (∃ K : ℝ≥0, ∀ ω, T ω ≤ K) →
      ∫ ω, stoppedValue M S ω ∂P = ∫ ω, stoppedValue M T ω ∂P) :
    Martingale M ℱ P := by
  refine (hM.martingale_iff_setIntegral_eq hint).2 fun s t hst A hA ↦ ?_
  classical
  let S : Ω → WithTop ℝ≥0 := fun ω ↦ if ω ∈ A then (s : WithTop ℝ≥0) else (t : WithTop ℝ≥0)
  let T : Ω → WithTop ℝ≥0 := fun _ ↦ (t : WithTop ℝ≥0)
  have hS : IsStoppingTime ℱ S := by
    intro u
    rcases lt_or_ge u s with hus | hsu
    · have hemp : {ω | S ω ≤ u} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, S]
        split_ifs
        · exact WithTop.coe_lt_coe.mpr hus
        · exact WithTop.coe_lt_coe.mpr (hus.trans_le hst)
      rw [hemp]
      exact @MeasurableSet.empty Ω (ℱ u)
    · rcases lt_or_ge u t with hut | htu
      · have heqA : {ω | S ω ≤ u} = A := by
          ext ω
          simp only [Set.mem_ofPred_eq, S]
          split_ifs with hω
          · exact iff_of_true (WithTop.coe_le_coe.mpr hsu) hω
          · exact iff_of_false (not_le.mpr (WithTop.coe_lt_coe.mpr hut)) hω
        rw [heqA]
        exact ℱ.mono hsu A hA
      · have huniv : {ω | S ω ≤ u} = Set.univ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, S]
          split_ifs
          · exact WithTop.coe_le_coe.mpr (hst.trans htu)
          · exact WithTop.coe_le_coe.mpr htu
        rw [huniv]
        exact @MeasurableSet.univ Ω (ℱ u)
  have hT : IsStoppingTime ℱ T := isStoppingTime_const ℱ t
  have hST : S ≤ T := fun ω ↦ by
    dsimp only [S, T]
    split_ifs
    · exact WithTop.coe_le_coe.mpr hst
    · exact le_rfl
  have heq := hstop S T hS hT hST ⟨t, fun _ ↦ le_rfl⟩
  have hAm : MeasurableSet A := ℱ.le s A hA
  have hSval : stoppedValue M S = fun ω ↦ A.indicator (M s) ω + Aᶜ.indicator (M t) ω := by
    ext ω
    by_cases hω : ω ∈ A
    · have hSω : S ω = (s : WithTop ℝ≥0) := ite_eq_left_iff.mpr fun h ↦ absurd hω h
      rw [stoppedValue_of_eq hSω, Set.indicator_of_mem hω,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω), add_zero]
    · have hSω : S ω = (t : WithTop ℝ≥0) := ite_eq_right_iff.mpr fun h ↦ absurd h hω
      rw [stoppedValue_of_eq hSω, Set.indicator_of_notMem hω,
        Set.indicator_of_mem (Set.mem_compl hω), zero_add]
  have hTval : stoppedValue M T = M t := rfl
  rw [hSval, hTval,
    integral_add ((hint s).indicator hAm) ((hint t).indicator hAm.compl),
    integral_indicator hAm, integral_indicator hAm.compl,
    ← integral_add_compl hAm (hint t)] at heq
  exact add_right_cancel heq

/-- If $\mathbb{E}[M_S] = \mathbb{E}[M_T]$ for all stopping times $S \le T$ with `stoppedValue`,
then an adapted integrable process $M$ is an $\mathcal{F}$-martingale. -/
theorem martingale_of_forall_stoppingTime_integral_eq [SigmaFiniteFiltration P ℱ]
    {M : ℝ≥0 → Ω → E} (hM : StronglyAdapted ℱ M) (hint : ∀ t : ℝ≥0, Integrable (M t) P)
    (hstop : ∀ S T : Ω → WithTop ℝ≥0, IsStoppingTime ℱ S → IsStoppingTime ℱ T → S ≤ T →
      ∫ ω, stoppedValue M S ω ∂P = ∫ ω, stoppedValue M T ω ∂P) :
    Martingale M ℱ P :=
  martingale_of_forall_bounded_stoppingTime_integral_eq hM hint
    fun S T hS hT hST _ ↦ hstop S T hS hT hST

/-- If $\mathbb{E}[M_S] = \mathbb{E}[M_T]$ for all stopping times $S \le T$ evaluated via
`MeasureTheory.stoppedValueAtTop`, then an adapted integrable process $M$ is an
$\mathcal{F}$-martingale. -/
theorem martingale_of_forall_stoppingTime_stoppedValueAtTop_integral_eq
    [SigmaFiniteFiltration P ℱ] {M : ℝ≥0 → Ω → E}
    (hM : StronglyAdapted ℱ M) (hint : ∀ t : ℝ≥0, Integrable (M t) P)
    (hstop : ∀ S T : Ω → WithTop ℝ≥0, IsStoppingTime ℱ S → IsStoppingTime ℱ T → S ≤ T →
      ∫ ω, stoppedValueAtTop M ℱ P S ω ∂P = ∫ ω, stoppedValueAtTop M ℱ P T ω ∂P) :
    Martingale M ℱ P := by
  refine martingale_of_forall_bounded_stoppingTime_integral_eq hM hint fun S T hS hT hST hK ↦ ?_
  obtain ⟨K, hTK⟩ := hK
  have hSK : ∀ ω, S ω ≤ K := fun ω ↦ (hST ω).trans (hTK ω)
  have hS_eq := stoppedValueAtTop_eq_stoppedValue_of_le_const (X := M) (ℱ := ℱ) (μ := P) hSK
  have hT_eq := stoppedValueAtTop_eq_stoppedValue_of_le_const (X := M) (ℱ := ℱ) (μ := P) hTK
  simpa only [hS_eq, hT_eq] using hstop S T hS hT hST

/-- Optional stopping expectation identity for a right-continuous martingale at any bounded
stopping time $S \le K$ on a finite measure space. -/
theorem integral_stoppedValue_eq_integral_zero_of_le_const [IsFiniteMeasure P]
    {M : ℝ≥0 → Ω → E} (hM : Martingale M ℱ P)
    (hcont : ∀ ω t, ContinuousWithinAt (fun r : ℝ≥0 ↦ M r ω) (Set.Ici t) t)
    {S : Ω → WithTop ℝ≥0} (hS : IsStoppingTime ℱ S) {K : ℝ≥0} (hSK : ∀ ω, S ω ≤ K) :
    ∫ ω, stoppedValue M S ω ∂P = ∫ ω, M 0 ω ∂P := by
  let Sn : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ TauCeti.dyadicCeilTime n (S ω)
  let K0 : ℝ≥0 := (⌈K⌉₊ : ℝ≥0)
  have hK0_eq : TauCeti.dyadicCeilTime 0 (K : WithTop ℝ≥0) = (K0 : WithTop ℝ≥0) := by
    rw [TauCeti.dyadicCeilTime_coe]
    simp [K0]
  have hSn_stop : ∀ n, IsStoppingTime ℱ (Sn n) := fun n ↦ hS.dyadicCeilTime n
  have hSn_cnt : ∀ n, (Set.range (Sn n)).Countable :=
    fun n ↦ TauCeti.countable_range_dyadicCeilTime S n
  have hSn_le : ∀ n ω, Sn n ω ≤ K0 := fun n ω ↦ by
    have h1 : Sn n ω ≤ TauCeti.dyadicCeilTime n (K : WithTop ℝ≥0) :=
      TauCeti.monotone_dyadicCeilTime n (hSK ω)
    have h2 : TauCeti.dyadicCeilTime n (K : WithTop ℝ≥0) ≤ TauCeti.dyadicCeilTime 0 K :=
      TauCeti.antitone_dyadicCeilTime (K : WithTop ℝ≥0) (Nat.zero_le n)
    exact (h1.trans h2).trans_eq hK0_eq
  have h_int_eq : ∀ n, ∫ ω, stoppedValue M (Sn n) ω ∂P = ∫ ω, M 0 ω ∂P := fun n ↦ by
    have hmin_eq :
        (fun ω ↦ min ((0 : ℝ≥0) : WithTop ℝ≥0) (Sn n ω)) = fun _ ↦ (0 : WithTop ℝ≥0) := by
      ext ω
      cases h : Sn n ω with
      | top => simp
      | coe x =>
        rw [← WithTop.coe_zero]
        exact min_eq_left (WithTop.coe_le_coe.mpr (zero_le (a := x)))
    have hc0 : (Set.range (fun _ : Ω ↦ (0 : WithTop ℝ≥0))).Countable :=
      (Set.countable_singleton _).mono Set.range_const_subset
    have hae := hM.stoppedValue_min_ae_eq_condExp_of_countable_range (hSn_stop n)
      (isStoppingTime_const ℱ 0) (hSn_cnt n) hc0 (hSn_le n)
    rw [hmin_eq, IsStoppingTime.measurableSpace_const] at hae
    have hstopped0 : stoppedValue M (fun _ : Ω ↦ (0 : WithTop ℝ≥0)) = M 0 := rfl
    rw [hstopped0] at hae
    calc
      ∫ ω, stoppedValue M (Sn n) ω ∂P
          = ∫ ω, P[stoppedValue M (Sn n) | ℱ 0] ω ∂P := (integral_condExp (ℱ.le 0)).symm
      _ = ∫ ω, M 0 ω ∂P := integral_congr_ae hae.symm
  have hui_cond :
      UniformIntegrable (fun n : ℕ ↦ P[M K0 | (hSn_stop n).measurableSpace]) 1 P :=
    (memLp_one_iff_integrable.mpr (hM.integrable K0)).uniformIntegrable_condExp
      le_rfl ENNReal.one_ne_top fun n ↦ (hSn_stop n).measurableSpace_le
  have hui : UniformIntegrable (fun n : ℕ ↦ stoppedValue M (Sn n)) 1 P :=
    hui_cond.ae_eq fun n ↦
      (hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
        (hSn_stop n) (hSn_le n) (hSn_cnt n)).symm
  have htend_ae :
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ stoppedValue M (Sn n) ω) atTop (𝓝 (stoppedValue M S ω)) := by
    refine ae_of_all P fun ω ↦ ?_
    have hSne : S ω ≠ ⊤ := ((hSK ω).trans_lt (WithTop.coe_lt_top K)).ne
    exact TauCeti.tendsto_stoppedValue_dyadicCeilTime M S ω hSne (hcont ω _)
  have hmem : MemLp (stoppedValue M S) 1 P := hui.memLp_of_ae_tendsto htend_ae
  have hl1 : Tendsto (fun n ↦ eLpNorm (stoppedValue M (Sn n) - stoppedValue M S) 1 P)
      atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
      (fun n ↦ hui.aestronglyMeasurable n) hmem hui.1 htend_ae
  have hnorm_tend :
      Tendsto (fun n ↦ ‖(∫ ω, stoppedValue M (Sn n) ω ∂P) - ∫ ω, stoppedValue M S ω ∂P‖)
        atTop (𝓝 0) := by
    have hl1_real :
        Tendsto (fun n ↦ (eLpNorm (stoppedValue M (Sn n) - stoppedValue M S) 1 P).toReal)
          atTop (𝓝 0) :=
      ENNReal.toReal_zero ▸ (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl1_real
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hdiff_int : Integrable (stoppedValue M (Sn n) - stoppedValue M S) P :=
      (memLp_one_iff_integrable.mp (hui.memLp n)).sub (memLp_one_iff_integrable.mp hmem)
    rw [← integral_sub (memLp_one_iff_integrable.mp (hui.memLp n))
      (memLp_one_iff_integrable.mp hmem)]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    rw [eLpNorm_one_eq_lintegral_eNorm]
    · exact integral_norm_eq_lintegral_eNorm hdiff_int.aestronglyMeasurable
    · exact hdiff_int.aestronglyMeasurable
  have hint_tend :
      Tendsto (fun n ↦ ∫ ω, stoppedValue M (Sn n) ω ∂P) atTop (𝓝 (∫ ω, stoppedValue M S ω ∂P)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tend
  have hconst_tend :
      Tendsto (fun n ↦ ∫ ω, stoppedValue M (Sn n) ω ∂P) atTop (𝓝 (∫ ω, M 0 ω ∂P)) := by
    simp_rw [h_int_eq]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hint_tend hconst_tend

/-- **Optional stopping characterization of right-continuous martingales**: on a finite measure
space, an adapted integrable process $M$ with right-continuous paths is an
$\mathcal{F}$-martingale if and only if $\mathbb{E}[M_S] = \mathbb{E}[M_T]$ for every pair of
bounded $\mathcal{F}$-stopping times $S \le T$. -/
theorem martingale_iff_forall_bounded_stoppingTime_integral_eq [IsFiniteMeasure P]
    {M : ℝ≥0 → Ω → E} (hM : StronglyAdapted ℱ M) (hint : ∀ t : ℝ≥0, Integrable (M t) P)
    (hcont : ∀ ω t, ContinuousWithinAt (fun r : ℝ≥0 ↦ M r ω) (Set.Ici t) t) :
    Martingale M ℱ P ↔
      ∀ S T : Ω → WithTop ℝ≥0, IsStoppingTime ℱ S → IsStoppingTime ℱ T → S ≤ T →
        (∃ K : ℝ≥0, ∀ ω, T ω ≤ K) →
        ∫ ω, stoppedValue M S ω ∂P = ∫ ω, stoppedValue M T ω ∂P := by
  refine ⟨fun hMart S T hS hT hST ⟨K, hTK⟩ ↦ ?_,
    martingale_of_forall_bounded_stoppingTime_integral_eq hM hint⟩
  have hSK : ∀ ω, S ω ≤ K := fun ω ↦ (hST ω).trans (hTK ω)
  exact (integral_stoppedValue_eq_integral_zero_of_le_const hMart hcont hS hSK).trans
    (integral_stoppedValue_eq_integral_zero_of_le_const hMart hcont hT hTK).symm

end OptionalStoppingCharacterization

/-! ### 3. Composite Trapezoidal Quadrature, Stopped Vanishing, and Drift-Free Generator -/

section TrapezoidalAndStopped

/-- Composite trapezoidal weights $\omega_l$ on $k + 1$ grid points $l = 0, \dots, k$:
$\omega_0 = 1$ when $k = 0$; endpoint weights $\frac{1}{2}$ and interior weights $1$ when
$k \ge 1$. -/
noncomputable def trapezoidalWeight (k l : ℕ) : ℝ :=
  if k = 0 then if l = 0 then 1 else 0
  else if l = 0 ∨ l = k then 1 / 2
  else if l < k then 1
  else 0

/-- Definitional unfolding of `trapezoidalWeight`. -/
theorem trapezoidalWeight_def (k l : ℕ) :
    trapezoidalWeight k l =
      if k = 0 then if l = 0 then 1 else 0
      else if l = 0 ∨ l = k then 1 / 2
      else if l < k then 1
      else 0 := rfl

@[simp]
theorem trapezoidalWeight_zero_zero : trapezoidalWeight 0 0 = 1 := by simp [trapezoidalWeight]

/-- For $k = 0$ and any positive index $l + 1$, `trapezoidalWeight` vanishes. -/
theorem trapezoidalWeight_zero_succ (l : ℕ) : trapezoidalWeight 0 (l + 1) = 0 := by
  simp [trapezoidalWeight]

@[simp]
theorem trapezoidalWeight_left_end {k : ℕ} (hk : 1 ≤ k) : trapezoidalWeight k 0 = 1 / 2 := by
  simp [trapezoidalWeight, Nat.ne_of_gt hk]

@[simp]
theorem trapezoidalWeight_right_end {k : ℕ} (hk : 1 ≤ k) : trapezoidalWeight k k = 1 / 2 := by
  simp [trapezoidalWeight, Nat.ne_of_gt hk]

@[simp]
theorem trapezoidalWeight_interior {k l : ℕ} (hl0 : 0 < l) (hlk : l < k) :
    trapezoidalWeight k l = 1 := by
  have hk0 : k ≠ 0 := by omega
  simp [trapezoidalWeight, hk0, Nat.ne_of_gt hl0, Nat.ne_of_lt hlk, hlk]

@[simp]
theorem trapezoidalWeight_of_lt {k l : ℕ} (hkl : k < l) : trapezoidalWeight k l = 0 := by
  by_cases hk0 : k = 0
  · subst hk0; simp [trapezoidalWeight, show l ≠ 0 by omega]
  · simp [trapezoidalWeight, hk0, show l ≠ 0 by omega, show l ≠ k by omega, show ¬ l < k by omega]

/-- Nonnegativity of `trapezoidalWeight`. -/
theorem trapezoidalWeight_nonneg (k l : ℕ) : 0 ≤ trapezoidalWeight k l := by
  unfold trapezoidalWeight; split_ifs <;> norm_num

/-- Sum of `trapezoidalWeight k l` over $l = 0, \dots, k$: equals $1$ when $k = 0$ and $k$ when
$k \ge 1$. -/
theorem sum_trapezoidalWeight_range (k : ℕ) :
    ∑ l ∈ Finset.range (k + 1), trapezoidalWeight k l = if k = 0 then 1 else (k : ℝ) := by
  cases k with
  | zero => simp
  | succ m =>
    have hk : 1 ≤ m + 1 := Nat.succ_pos m
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), Finset.sum_range_succ,
      trapezoidalWeight_right_end hk, Finset.sum_range_succ', trapezoidalWeight_left_end hk]
    have hinter : ∑ j ∈ Finset.range m, trapezoidalWeight (m + 1) (j + 1) = (m : ℝ) := by
      calc
        ∑ j ∈ Finset.range m, trapezoidalWeight (m + 1) (j + 1)
            = ∑ _j ∈ Finset.range m, (1 : ℝ) := Finset.sum_congr rfl fun j hj ↦
              trapezoidalWeight_interior (Nat.succ_pos j)
                (Nat.succ_lt_succ (Finset.mem_range.mp hj))
        _ = (m : ℝ) := by simp
    rw [hinter]; push_cast; ring

/-- Composite trapezoidal martingale increment over $[t_i, t_{i+k}]$ along sample path $X$:
$u(X_{i+k}) - u(X_i) - \Delta t \sum_{l=0}^k \omega_l (f(X_{i+l}, u(X_{i+l})) - v(X_{i+l}))$. -/
noncomputable def trapezoidalMartingaleIncrement {E : Type*} (u : E → ℝ) (f : E → ℝ → ℝ)
    (v : E → ℝ) (X : ℕ → E) (Δt : ℝ) (i k : ℕ) : ℝ :=
  u (X (i + k)) - u (X i) -
    Δt * ∑ l ∈ Finset.range (k + 1),
      trapezoidalWeight k l * (f (X (i + l)) (u (X (i + l))) - v (X (i + l)))

/-- Definitional unfolding of `trapezoidalMartingaleIncrement`. -/
theorem trapezoidalMartingaleIncrement_def {E : Type*} (u : E → ℝ) (f : E → ℝ → ℝ) (v : E → ℝ)
    (X : ℕ → E) (Δt : ℝ) (i k : ℕ) :
    trapezoidalMartingaleIncrement u f v X Δt i k =
      u (X (i + k)) - u (X i) -
        Δt * ∑ l ∈ Finset.range (k + 1),
          trapezoidalWeight k l * (f (X (i + l)) (u (X (i + l))) - v (X (i + l))) := rfl

/-- Exact bridge expressing `trapezoidalMartingaleIncrement` for $k \ge 1$ in terms of
`intervalIntegral.compositeTrapezoidal` on $[t_i, t_i + k \Delta t]$. -/
theorem trapezoidalMartingaleIncrement_eq_sub_compositeTrapezoidal {E : Type*} (u : E → ℝ)
    (f : E → ℝ → ℝ) (v : E → ℝ) (X : ℕ → E) (X_path : ℝ → E) (t_i Δt : ℝ) {i k : ℕ}
    (hk : 1 ≤ k) (hX : ∀ l ≤ k, X (i + l) = X_path (t_i + (l : ℝ) * Δt)) :
    trapezoidalMartingaleIncrement u f v X Δt i k =
      u (X_path (t_i + (k : ℝ) * Δt)) - u (X_path t_i) -
        intervalIntegral.compositeTrapezoidal
          (fun z ↦ f (X_path z) (u (X_path z)) - v (X_path z))
          t_i (t_i + (k : ℝ) * Δt) k := by
  let g : ℝ → ℝ := fun z ↦ f (X_path z) (u (X_path z)) - v (X_path z)
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  have hstep : intervalIntegral.trapezoidalStep t_i (t_i + (k : ℝ) * Δt) k = Δt := by
    rw [intervalIntegral.trapezoidalStep_def]; field_simp; ring
  have hnode : ∀ l, intervalIntegral.trapezoidalNode t_i (t_i + (k : ℝ) * Δt) k l =
      t_i + (l : ℝ) * Δt := fun l ↦ by rw [intervalIntegral.trapezoidalNode_def, hstep]
  have hcomp := intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico g t_i
    (t_i + (k : ℝ) * Δt) hk0
  rw [hstep] at hcomp
  have hsum_eq :
      ∑ l ∈ Finset.range (k + 1),
          trapezoidalWeight k l * (f (X (i + l)) (u (X (i + l))) - v (X (i + l))) =
        (g t_i + g (t_i + (k : ℝ) * Δt)) / 2 +
          ∑ l ∈ Finset.Ico 1 k,
            g (intervalIntegral.trapezoidalNode t_i (t_i + (k : ℝ) * Δt) k l) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    rw [Finset.sum_range_succ, Finset.sum_range_succ',
      trapezoidalWeight_right_end hk, trapezoidalWeight_left_end hk]
    have hx0 : X (i + 0) = X_path t_i := by simpa using hX 0 (Nat.zero_le _)
    have hxk : X (i + (m + 1)) = X_path (t_i + ((m + 1 : ℕ) : ℝ) * Δt) := hX (m + 1) le_rfl
    have hinter :
        ∑ l ∈ Finset.range m,
            trapezoidalWeight (m + 1) (l + 1) *
              (f (X (i + (l + 1))) (u (X (i + (l + 1)))) - v (X (i + (l + 1)))) =
          ∑ l ∈ Finset.Ico 1 (m + 1),
            g (intervalIntegral.trapezoidalNode t_i (t_i + ((m + 1 : ℕ) : ℝ) * Δt) (m + 1) l) := by
      refine Finset.sum_bij (fun l _ ↦ l + 1)
        (fun l hl ↦ Finset.mem_Ico.mpr ⟨Nat.succ_le_succ (Nat.zero_le l),
          Nat.succ_lt_succ (Finset.mem_range.mp hl)⟩)
        (fun _ _ _ _ h ↦ Nat.succ.inj h)
        (fun l hl ↦ ⟨l - 1, Finset.mem_range.mpr (by
          rcases Finset.mem_Ico.mp hl with ⟨_, hlm⟩; omega), by
          rcases Finset.mem_Ico.mp hl with ⟨hl1, _⟩; omega⟩)
        fun l hl ↦ ?_
      have hlm : l < m := Finset.mem_range.mp hl
      rw [trapezoidalWeight_interior (Nat.succ_pos l) (Nat.succ_lt_succ hlm), one_mul,
        hX (l + 1) (Nat.succ_le_succ hlm.le), hnode (l + 1)]
    rw [hinter, hx0, hxk]; dsimp only [g]; ring
  rw [trapezoidalMartingaleIncrement_def, hcomp, hsum_eq, hX k le_rfl,
    show X i = X_path t_i by simpa using hX 0 (Nat.zero_le k)]

/-- Single-window $O(\Delta t^2)$ quadrature error bound between the exact Dynkin process
increment on $[t_i, t_i + k \Delta t]$ and `trapezoidalMartingaleIncrement` for a $C^2$ integrand
along a path. -/
theorem abs_dynkinIncrement_sub_trapezoidal_le {Ω E' : Type*} (L : (E' → ℝ) → E' → ℝ)
    (X_cont : ℝ≥0 → Ω → E') (X_disc : ℕ → E') (u : E' → ℝ) (f : E' → ℝ → ℝ) (v : E' → ℝ)
    (t_i Δt : ℝ≥0) {i k : ℕ} (hk : 1 ≤ k) (ω : Ω) (hL : ∀ x, L u x = f x (u x) - v x)
    (hX : ∀ l ≤ k, X_disc (i + l) = X_cont (t_i + (l : ℝ≥0) * Δt) ω)
    {g' g'' : ℝ → ℝ} {M_bound : ℝ}
    (hs : IntervalIntegrable (fun z : ℝ ↦ L u (X_cont z.toNNReal ω)) volume 0 (t_i : ℝ))
    (hst : IntervalIntegrable (fun z : ℝ ↦ L u (X_cont z.toNNReal ω)) volume
      (t_i : ℝ) ((t_i + (k : ℝ≥0) * Δt : ℝ≥0) : ℝ))
    (hg : ∀ z ∈ Set.Icc (t_i : ℝ) ((t_i + (k : ℝ≥0) * Δt : ℝ≥0) : ℝ),
      HasDerivAt (fun y : ℝ ↦ f (X_cont y.toNNReal ω) (u (X_cont y.toNNReal ω)) -
        v (X_cont y.toNNReal ω)) (g' z) z)
    (hg' : ∀ z ∈ Set.Icc (t_i : ℝ) ((t_i + (k : ℝ≥0) * Δt : ℝ≥0) : ℝ), HasDerivAt g' (g'' z) z)
    (hg'' : IntervalIntegrable g'' volume (t_i : ℝ) ((t_i + (k : ℝ≥0) * Δt : ℝ≥0) : ℝ))
    (hM : ∀ z ∈ Set.Icc (t_i : ℝ) ((t_i + (k : ℝ≥0) * Δt : ℝ≥0) : ℝ), |g'' z| ≤ M_bound) :
    |(dynkinProcess L X_cont u (t_i + (k : ℝ≥0) * Δt) ω - dynkinProcess L X_cont u t_i ω) -
        trapezoidalMartingaleIncrement u f v X_disc (Δt : ℝ) i k| ≤
      M_bound * ((k : ℝ) * (Δt : ℝ)) * (Δt : ℝ) ^ 2 / 12 := by
  let g : ℝ → ℝ :=
    fun z ↦ f (X_cont z.toNNReal ω) (u (X_cont z.toNNReal ω)) - v (X_cont z.toNNReal ω)
  have hdyn : dynkinProcess L X_cont u (t_i + (k : ℝ≥0) * Δt) ω - dynkinProcess L X_cont u t_i ω =
      u (X_cont (t_i + (k : ℝ≥0) * Δt) ω) - u (X_cont t_i ω) -
        ∫ z in (t_i : ℝ)..((t_i + (k : ℝ≥0) * Δt : ℝ≥0) : ℝ), g z := by
    have hfun : (fun z : ℝ ↦ L u (X_cont z.toNNReal ω)) = g := funext fun z ↦ hL _
    simpa only [hfun] using dynkinProcess_sub L X_cont u hs hst
  have hX_path : ∀ l ≤ k, X_disc (i + l) = X_cont ((t_i : ℝ) + (l : ℝ) * (Δt : ℝ)).toNNReal ω :=
    fun l hl ↦ by
      rw [hX l hl]
      congr 2
      apply NNReal.coe_injective
      simp [Real.coe_toNNReal _ (by positivity : 0 ≤ (t_i : ℝ) + (l : ℝ) * (Δt : ℝ))]
  have htrap := trapezoidalMartingaleIncrement_eq_sub_compositeTrapezoidal u f v X_disc
    (fun z : ℝ ↦ X_cont z.toNNReal ω) (t_i : ℝ) (Δt : ℝ) hk hX_path
  have hcast : ((t_i + (k : ℝ≥0) * Δt : ℝ≥0) : ℝ) = (t_i : ℝ) + (k : ℝ) * (Δt : ℝ) := by
    push_cast; rfl
  have hle : (t_i : ℝ) ≤ (t_i : ℝ) + (k : ℝ) * (Δt : ℝ) := by
    have : 0 ≤ (k : ℝ) * (Δt : ℝ) := by positivity
    linarith
  have hsub_eq :
      (dynkinProcess L X_cont u (t_i + (k : ℝ≥0) * Δt) ω - dynkinProcess L X_cont u t_i ω) -
          trapezoidalMartingaleIncrement u f v X_disc (Δt : ℝ) i k =
        -((∫ z in (t_i : ℝ)..((t_i + (k : ℝ≥0) * Δt : ℝ≥0) : ℝ), g z) -
          intervalIntegral.compositeTrapezoidal g (t_i : ℝ)
            ((t_i + (k : ℝ≥0) * Δt : ℝ≥0) : ℝ) k) := by
    rw [hdyn, htrap, ← hcast, Real.toNNReal_coe, Real.toNNReal_coe]
    ring
  rw [hsub_eq, hcast, abs_neg]
  have herr := intervalIntegral.abs_integral_sub_compositeTrapezoidal_le hle hk
    (hcast ▸ hg) (hcast ▸ hg') (hcast ▸ hg'') (hcast ▸ hM)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  refine herr.trans_eq ?_
  rw [show (t_i : ℝ) + (k : ℝ) * (Δt : ℝ) - (t_i : ℝ) = (k : ℝ) * (Δt : ℝ) by ring]
  field_simp

/-- Once $\tau(\omega) \le t_i \le t_j$, the stopped process increment
$M^{\tau}_{t_j}(\omega) - M^{\tau}_{t_i}(\omega)$ vanishes identically. -/
theorem stoppedProcess_sub_eq_zero_of_le {Ω E' : Type*} [AddCommGroup E']
    (M : ℝ≥0 → Ω → E') (τ : Ω → WithTop ℝ≥0) {t_i t_j : ℝ≥0} {ω : Ω}
    (hτ : τ ω ≤ (t_i : WithTop ℝ≥0)) (hij : t_i ≤ t_j) :
    stoppedProcess M τ t_j ω - stoppedProcess M τ t_i ω = 0 := by
  have hτj : τ ω ≤ (t_j : WithTop ℝ≥0) := hτ.trans (WithTop.coe_le_coe.mpr hij)
  simp only [stoppedProcess]
  rw [min_eq_right hτj, min_eq_right hτ, sub_self]

/-- Stopped Dirichlet martingale increment vanishing after exit: when $\tau(\omega) = r \le t_i \le
t_j$, the stopped Dynkin increment vanishes identically. -/
theorem stoppedDynkinIncrement_eq_zero_of_le {Ω E' : Type*} (L : (E' → ℝ) → E' → ℝ)
    (X : ℝ≥0 → Ω → E') (u : E' → ℝ) {r t_i t_j : ℝ≥0} {ω : Ω}
    (hr : r ≤ t_i) (hij : t_i ≤ t_j) :
    u (X (min t_j r) ω) - u (X (min t_i r) ω) -
        ∫ z in ((min t_i r : ℝ≥0) : ℝ)..((min t_j r : ℝ≥0) : ℝ), L u (X z.toNNReal ω) = 0 := by
  rw [min_eq_right (hr.trans hij), min_eq_right hr, sub_self, intervalIntegral.integral_same,
    sub_zero]

/-- Drift-free martingale process $M_t^*$ associated with generator decomposition
$L u = L_0 u + \langle \mu, \nabla u \rangle$ and eigenvalue PDE $L u + v = \lambda u$. -/
noncomputable def driftFreeMartingaleProcess {F Ω : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (X : ℝ≥0 → Ω → F) (μ : F → F) (v : F → ℝ) (lam : ℝ) (u : F → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  u (X t ω) - u (X 0 ω) -
    ∫ s in (0 : ℝ)..(t : ℝ),
      (lam * u (X s.toNNReal ω) - ⟪μ (X s.toNNReal ω), gradient u (X s.toNNReal ω)⟫_ℝ -
        v (X s.toNNReal ω))

/-- Definitional function equality for `driftFreeMartingaleProcess`. -/
theorem driftFreeMartingaleProcess_def {F Ω : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (X : ℝ≥0 → Ω → F) (μ : F → F) (v : F → ℝ) (lam : ℝ) (u : F → ℝ) :
    driftFreeMartingaleProcess X μ v lam u = fun t ω ↦
      u (X t ω) - u (X 0 ω) -
        ∫ s in (0 : ℝ)..(t : ℝ),
          (lam * u (X s.toNNReal ω) - ⟪μ (X s.toNNReal ω), gradient u (X s.toNNReal ω)⟫_ℝ -
            v (X s.toNNReal ω)) := rfl

/-- Pointwise evaluation of `driftFreeMartingaleProcess`. -/
@[simp, grind =]
theorem driftFreeMartingaleProcess_apply {F Ω : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (X : ℝ≥0 → Ω → F) (μ : F → F) (v : F → ℝ) (lam : ℝ) (u : F → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    driftFreeMartingaleProcess X μ v lam u t ω =
      u (X t ω) - u (X 0 ω) -
        ∫ s in (0 : ℝ)..(t : ℝ),
          (lam * u (X s.toNNReal ω) - ⟪μ (X s.toNNReal ω), gradient u (X s.toNNReal ω)⟫_ℝ -
            v (X s.toNNReal ω)) := rfl

/-- When $L u(x) = L_0 u(x) + \langle \mu(x), \nabla u(x) \rangle$, the eigenvalue PDE
$L u(x) + v(x) = \lambda u(x)$ holds iff $L_0 u(x) = \lambda u(x) - \langle \mu(x), \nabla u(x)
\rangle - v(x)$. -/
theorem op_add_potential_eq_iff_driftFree_eq {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (L L₀ : (F → ℝ) → F → ℝ) (μ : F → F) (v : F → ℝ) (lam : ℝ) (u : F → ℝ) (x : F)
    (hdecomp : L u x = L₀ u x + ⟪μ x, gradient u x⟫_ℝ) :
    L u x + v x = lam * u x ↔ L₀ u x = lam * u x - ⟪μ x, gradient u x⟫_ℝ - v x := by
  rw [hdecomp]; constructor <;> intro h <;> linarith

/-- Along any trajectory solving $L u + v = \lambda u$ on $[0, t]$, the Dynkin process for the
drift-free operator $L_0$ equals `driftFreeMartingaleProcess`. -/
theorem dynkinProcess_driftFree_eq_driftFreeMartingaleProcess {F Ω : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (L L₀ : (F → ℝ) → F → ℝ) (X : ℝ≥0 → Ω → F) (μ : F → F) (v : F → ℝ) (lam : ℝ) (u : F → ℝ)
    (t : ℝ≥0) (ω : Ω) (hdecomp : ∀ x, L u x = L₀ u x + ⟪μ x, gradient u x⟫_ℝ)
    (hpde : ∀ s ∈ Set.Icc (0 : ℝ) (t : ℝ),
      L u (X s.toNNReal ω) + v (X s.toNNReal ω) = lam * u (X s.toNNReal ω)) :
    dynkinProcess L₀ X u t ω = driftFreeMartingaleProcess X μ v lam u t ω := by
  rw [dynkinProcess_apply, driftFreeMartingaleProcess_apply]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le t.coe_nonneg] at hs
  exact (op_add_potential_eq_iff_driftFree_eq L L₀ μ v lam u (X s.toNNReal ω)
    (hdecomp (X s.toNNReal ω))).mp (hpde s hs)

end TrapezoidalAndStopped

/-! ### 4. Multivariate Euler–Maruyama and DeepMartNet Loss Functionals -/

section DiscretizationAndLosses

/-- Single multivariate Euler–Maruyama step on $\mathbb{R}^d$:
$X_{i+1} = X_i + \Delta t \cdot \mu(X_i) + \sigma(X_i) \Delta B$. -/
def eulerMaruyamaMultiStep {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Δt : ℝ) (ΔB x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x + Δt • μ x + WithLp.toLp 2 (Matrix.mulVec (σ x) (WithLp.ofLp ΔB))

/-- Definitional unfolding of `eulerMaruyamaMultiStep`. -/
theorem eulerMaruyamaMultiStep_def {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Δt : ℝ) (ΔB x : EuclideanSpace ℝ (Fin d)) :
    eulerMaruyamaMultiStep μ σ Δt ΔB x =
      x + Δt • μ x + WithLp.toLp 2 (Matrix.mulVec (σ x) (WithLp.ofLp ΔB)) := rfl

/-- Zero-noise reduction of `eulerMaruyamaMultiStep` to a forward Euler ODE step. -/
theorem eulerMaruyamaMultiStep_zero_diffusion {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Δt : ℝ) (ΔB x : EuclideanSpace ℝ (Fin d)) :
    eulerMaruyamaMultiStep μ 0 Δt ΔB x = x + Δt • μ x := by
  simp [eulerMaruyamaMultiStep]

/-- Discrete-time multivariate Euler–Maruyama trajectory on $\mathbb{R}^d$ starting at $x_0$. -/
def eulerMaruyamaMultiPath {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Δt : ℕ → ℝ) (ΔB : ℕ → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | i + 1 => eulerMaruyamaMultiStep μ σ (Δt i) (ΔB i) (eulerMaruyamaMultiPath μ σ Δt ΔB x₀ i)

/-- Initial value of `eulerMaruyamaMultiPath` at index $0$. -/
@[simp, grind =]
theorem eulerMaruyamaMultiPath_zero {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Δt : ℕ → ℝ) (ΔB : ℕ → EuclideanSpace ℝ (Fin d)) (x₀ : EuclideanSpace ℝ (Fin d)) :
    eulerMaruyamaMultiPath μ σ Δt ΔB x₀ 0 = x₀ := rfl

/-- Step recurrence of `eulerMaruyamaMultiPath` at index $i + 1$. -/
@[simp, grind =]
theorem eulerMaruyamaMultiPath_succ {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Δt : ℕ → ℝ) (ΔB : ℕ → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (i : ℕ) :
    eulerMaruyamaMultiPath μ σ Δt ΔB x₀ (i + 1) =
      eulerMaruyamaMultiStep μ σ (Δt i) (ΔB i) (eulerMaruyamaMultiPath μ σ Δt ΔB x₀ i) := rfl

/-- Zero-noise reduction of `eulerMaruyamaMultiPath` to the forward Euler ODE scheme. -/
theorem eulerMaruyamaMultiPath_zero_diffusion {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Δt : ℕ → ℝ) (ΔB : ℕ → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (i : ℕ) :
    eulerMaruyamaMultiPath μ 0 Δt ΔB x₀ (i + 1) =
      eulerMaruyamaMultiPath μ 0 Δt ΔB x₀ i + Δt i • μ (eulerMaruyamaMultiPath μ 0 Δt ΔB x₀ i) := by
  rw [eulerMaruyamaMultiPath_succ, eulerMaruyamaMultiStep_zero_diffusion]

/-- Empirical Martingale loss for the Dirichlet BVP with trapezoidal window length $k$ and exit
time cutoff $\tau$. -/
noncomputable def deepMartBVPMartLoss {E : Type*} {M : ℕ} (u : E → ℝ) (f : E → ℝ → ℝ)
    (v : E → ℝ) (X : Fin M → ℕ → E) (A : ℕ → Finset (Fin M)) (tGrid : ℕ → ℝ≥0)
    (τ : WithTop ℝ≥0) (Δt : ℝ) (N k : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N,
    (if (tGrid i : WithTop ℝ≥0) ≤ τ then (1 : ℝ) else 0) * (((A i).card : ℝ) ^ 2)⁻¹ *
      (∑ m ∈ A i, trapezoidalMartingaleIncrement u f v (X m) Δt i k) ^ 2

/-- Definitional unfolding of `deepMartBVPMartLoss`. -/
theorem deepMartBVPMartLoss_def {E : Type*} {M : ℕ} (u : E → ℝ) (f : E → ℝ → ℝ) (v : E → ℝ)
    (X : Fin M → ℕ → E) (A : ℕ → Finset (Fin M)) (tGrid : ℕ → ℝ≥0) (τ : WithTop ℝ≥0)
    (Δt : ℝ) (N k : ℕ) :
    deepMartBVPMartLoss u f v X A tGrid τ Δt N k = (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N,
      (if (tGrid i : WithTop ℝ≥0) ≤ τ then (1 : ℝ) else 0) * (((A i).card : ℝ) ^ 2)⁻¹ *
        (∑ m ∈ A i, trapezoidalMartingaleIncrement u f v (X m) Δt i k) ^ 2 := rfl

/-- Empirical mean-squared boundary sample loss
$\frac{1}{N_{\mathrm{bdry}}} \sum_{j=1}^{N_{\mathrm{bdry}}} |u(x_j) - g(x_j)|^2$. -/
noncomputable def deepMartBoundarySampleLoss {E : Type*} {N_bdry : ℕ}
    (pts : Fin N_bdry → E) (u g : E → ℝ) : ℝ :=
  (N_bdry : ℝ)⁻¹ * ∑ j : Fin N_bdry, (u (pts j) - g (pts j)) ^ 2

/-- Definitional unfolding of `deepMartBoundarySampleLoss`. -/
theorem deepMartBoundarySampleLoss_def {E : Type*} {N_bdry : ℕ}
    (pts : Fin N_bdry → E) (u g : E → ℝ) :
    deepMartBoundarySampleLoss pts u g =
      (N_bdry : ℝ)⁻¹ * ∑ j : Fin N_bdry, (u (pts j) - g (pts j)) ^ 2 := rfl

/-- Total empirical DeepMartNet loss for the Dirichlet BVP. -/
noncomputable def deepMartBVPTotalLoss {E : Type*} {M N_bdry : ℕ} (u : E → ℝ) (f : E → ℝ → ℝ)
    (v g : E → ℝ) (X : Fin M → ℕ → E) (A : ℕ → Finset (Fin M)) (tGrid : ℕ → ℝ≥0)
    (τ : WithTop ℝ≥0) (Δt : ℝ) (N k : ℕ) (bdryPts : Fin N_bdry → E) (α_bdry : ℝ) : ℝ :=
  deepMartBVPMartLoss u f v X A tGrid τ Δt N k + α_bdry * deepMartBoundarySampleLoss bdryPts u g

/-- Definitional unfolding of `deepMartBVPTotalLoss`. -/
theorem deepMartBVPTotalLoss_def {E : Type*} {M N_bdry : ℕ} (u : E → ℝ) (f : E → ℝ → ℝ)
    (v g : E → ℝ) (X : Fin M → ℕ → E) (A : ℕ → Finset (Fin M)) (tGrid : ℕ → ℝ≥0)
    (τ : WithTop ℝ≥0) (Δt : ℝ) (N k : ℕ) (bdryPts : Fin N_bdry → E) (α_bdry : ℝ) :
    deepMartBVPTotalLoss u f v g X A tGrid τ Δt N k bdryPts α_bdry =
      deepMartBVPMartLoss u f v X A tGrid τ Δt N k +
        α_bdry * deepMartBoundarySampleLoss bdryPts u g := rfl

/-- Feynman–Kac single-point residual loss $(u(x_0) - u_{\mathrm{FK}})^2$. -/
def deepMartFKPointLoss {E : Type*} (u : E → ℝ) (x₀ : E) (u_fk : ℝ) : ℝ := (u x₀ - u_fk) ^ 2

/-- Definitional unfolding of `deepMartFKPointLoss`. -/
theorem deepMartFKPointLoss_def {E : Type*} (u : E → ℝ) (x₀ : E) (u_fk : ℝ) :
    deepMartFKPointLoss u x₀ u_fk = (u x₀ - u_fk) ^ 2 := rfl

/-- Empirical Martingale loss for the elliptic eigenvalue problem $L u + v = \lambda u$. -/
noncomputable def deepMartEigMartLoss {E : Type*} {M : ℕ} (u v : E → ℝ) (X : Fin M → ℕ → E)
    (A : ℕ → Finset (Fin M)) (Δt : ℝ) (N k : ℕ) (lam : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, (((A i).card : ℝ) ^ 2)⁻¹ *
    (∑ m ∈ A i, trapezoidalMartingaleIncrement u (fun _ y ↦ lam * y) v (X m) Δt i k) ^ 2

/-- Definitional unfolding of `deepMartEigMartLoss`. -/
theorem deepMartEigMartLoss_def {E : Type*} {M : ℕ} (u v : E → ℝ) (X : Fin M → ℕ → E)
    (A : ℕ → Finset (Fin M)) (Δt : ℝ) (N k : ℕ) (lam : ℝ) :
    deepMartEigMartLoss u v X A Δt N k lam = (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N,
      (((A i).card : ℝ) ^ 2)⁻¹ *
        (∑ m ∈ A i, trapezoidalMartingaleIncrement u (fun _ y ↦ lam * y) v (X m) Δt i k) ^ 2 :=
  rfl

/-- Eigenfunction scale-normalization penalty
$\bigl(\frac{1}{m} \sum_{r=1}^m |u(x_r)|^p - c\bigr)^2$. -/
noncomputable def deepMartNormalLoss {E : Type*} {m : ℕ} (pts : Fin m → E) (p c : ℝ)
    (u : E → ℝ) : ℝ :=
  ((m : ℝ)⁻¹ * ∑ r : Fin m, |u (pts r)| ^ p - c) ^ 2

/-- Definitional unfolding of `deepMartNormalLoss`. -/
theorem deepMartNormalLoss_def {E : Type*} {m : ℕ} (pts : Fin m → E) (p c : ℝ) (u : E → ℝ) :
    deepMartNormalLoss pts p c u = ((m : ℝ)⁻¹ * ∑ r : Fin m, |u (pts r)| ^ p - c) ^ 2 := rfl

/-- Total DeepMartNet loss for the Dirichlet eigenvalue problem. -/
noncomputable def deepMartEigTotalLoss {E : Type*} {M N_bdry m : ℕ} (u v : E → ℝ)
    (X : Fin M → ℕ → E) (A : ℕ → Finset (Fin M)) (Δt : ℝ) (N k : ℕ) (lam : ℝ)
    (bdryPts : Fin N_bdry → E) (normPts : Fin m → E) (p c α_bdry α_normal : ℝ) : ℝ :=
  deepMartEigMartLoss u v X A Δt N k lam + α_bdry * deepMartBoundarySampleLoss bdryPts u 0 +
    α_normal * deepMartNormalLoss normPts p c u

/-- Definitional unfolding of `deepMartEigTotalLoss`. -/
theorem deepMartEigTotalLoss_def {E : Type*} {M N_bdry m : ℕ} (u v : E → ℝ)
    (X : Fin M → ℕ → E) (A : ℕ → Finset (Fin M)) (Δt : ℝ) (N k : ℕ) (lam : ℝ)
    (bdryPts : Fin N_bdry → E) (normPts : Fin m → E) (p c α_bdry α_normal : ℝ) :
    deepMartEigTotalLoss u v X A Δt N k lam bdryPts normPts p c α_bdry α_normal =
      deepMartEigMartLoss u v X A Δt N k lam + α_bdry * deepMartBoundarySampleLoss bdryPts u 0 +
        α_normal * deepMartNormalLoss normPts p c u := rfl

/-- Fractional-power total loss for eigenvalue problems:
$\bigl((\mathrm{Loss}_{\mathrm{mart}})^p +
\alpha_{\mathrm{normal}} (\mathrm{Loss}_{\mathrm{normal}})^q\bigr)^r$. -/
noncomputable def deepMartFractionalTotalLoss {E : Type*} {M m : ℕ} (u v : E → ℝ)
    (X : Fin M → ℕ → E) (A : ℕ → Finset (Fin M)) (Δt : ℝ) (N k : ℕ) (lam : ℝ)
    (normPts : Fin m → E) (p_norm c α_normal p q r : ℝ) : ℝ :=
  ((deepMartEigMartLoss u v X A Δt N k lam) ^ p +
    α_normal * (deepMartNormalLoss normPts p_norm c u) ^ q) ^ r

/-- Definitional unfolding of `deepMartFractionalTotalLoss`. -/
theorem deepMartFractionalTotalLoss_def {E : Type*} {M m : ℕ} (u v : E → ℝ)
    (X : Fin M → ℕ → E) (A : ℕ → Finset (Fin M)) (Δt : ℝ) (N k : ℕ) (lam : ℝ)
    (normPts : Fin m → E) (p_norm c α_normal p q r : ℝ) :
    deepMartFractionalTotalLoss u v X A Δt N k lam normPts p_norm c α_normal p q r =
      ((deepMartEigMartLoss u v X A Δt N k lam) ^ p +
        α_normal * (deepMartNormalLoss normPts p_norm c u) ^ q) ^ r := rfl

/-- Nonnegativity of `deepMartBVPMartLoss`. -/
theorem deepMartBVPMartLoss_nonneg {E : Type*} {M : ℕ} (u : E → ℝ) (f : E → ℝ → ℝ) (v : E → ℝ)
    (X : Fin M → ℕ → E) (A : ℕ → Finset (Fin M)) (tGrid : ℕ → ℝ≥0) (τ : WithTop ℝ≥0)
    (Δt : ℝ) (N k : ℕ) :
    0 ≤ deepMartBVPMartLoss u f v X A tGrid τ Δt N k := by
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ ?_)
  refine mul_nonneg (mul_nonneg ?_ (inv_nonneg.mpr (sq_nonneg _))) (sq_nonneg _)
  split_ifs <;> norm_num

/-- Nonnegativity of `deepMartBoundarySampleLoss`. -/
theorem deepMartBoundarySampleLoss_nonneg {E : Type*} {N_bdry : ℕ}
    (pts : Fin N_bdry → E) (u g : E → ℝ) :
    0 ≤ deepMartBoundarySampleLoss pts u g :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N_bdry))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of `deepMartBVPTotalLoss` for $\alpha_{\mathrm{bdry}} \ge 0$. -/
theorem deepMartBVPTotalLoss_nonneg {E : Type*} {M N_bdry : ℕ} (u : E → ℝ) (f : E → ℝ → ℝ)
    (v g : E → ℝ) (X : Fin M → ℕ → E) (A : ℕ → Finset (Fin M)) (tGrid : ℕ → ℝ≥0)
    (τ : WithTop ℝ≥0) (Δt : ℝ) (N k : ℕ) (bdryPts : Fin N_bdry → E) {α_bdry : ℝ}
    (hα : 0 ≤ α_bdry) :
    0 ≤ deepMartBVPTotalLoss u f v g X A tGrid τ Δt N k bdryPts α_bdry :=
  add_nonneg (deepMartBVPMartLoss_nonneg _ _ _ _ _ _ _ _ _ _)
    (mul_nonneg hα (deepMartBoundarySampleLoss_nonneg _ _ _))

/-- Nonnegativity of `deepMartFKPointLoss`. -/
theorem deepMartFKPointLoss_nonneg {E : Type*} (u : E → ℝ) (x₀ : E) (u_fk : ℝ) :
    0 ≤ deepMartFKPointLoss u x₀ u_fk := sq_nonneg _

/-- Nonnegativity of `deepMartEigMartLoss`. -/
theorem deepMartEigMartLoss_nonneg {E : Type*} {M : ℕ} (u v : E → ℝ) (X : Fin M → ℕ → E)
    (A : ℕ → Finset (Fin M)) (Δt : ℝ) (N k : ℕ) (lam : ℝ) :
    0 ≤ deepMartEigMartLoss u v X A Δt N k lam :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _))

/-- Nonnegativity of `deepMartNormalLoss`. -/
theorem deepMartNormalLoss_nonneg {E : Type*} {m : ℕ} (pts : Fin m → E) (p c : ℝ) (u : E → ℝ) :
    0 ≤ deepMartNormalLoss pts p c u := sq_nonneg _

/-- Nonnegativity of `deepMartEigTotalLoss` for $\alpha_{\mathrm{bdry}}, \alpha_{\mathrm{normal}}
\ge 0$. -/
theorem deepMartEigTotalLoss_nonneg {E : Type*} {M N_bdry m : ℕ} (u v : E → ℝ)
    (X : Fin M → ℕ → E) (A : ℕ → Finset (Fin M)) (Δt : ℝ) (N k : ℕ) (lam : ℝ)
    (bdryPts : Fin N_bdry → E) (normPts : Fin m → E) (p c : ℝ) {α_bdry α_normal : ℝ}
    (hbdry : 0 ≤ α_bdry) (hnorm : 0 ≤ α_normal) :
    0 ≤ deepMartEigTotalLoss u v X A Δt N k lam bdryPts normPts p c α_bdry α_normal :=
  add_nonneg
    (add_nonneg (deepMartEigMartLoss_nonneg _ _ _ _ _ _ _ _)
      (mul_nonneg hbdry (deepMartBoundarySampleLoss_nonneg _ _ _)))
    (mul_nonneg hnorm (deepMartNormalLoss_nonneg _ _ _ _))

/-- Nonnegativity of `deepMartFractionalTotalLoss` for $\alpha_{\mathrm{normal}} \ge 0$. -/
theorem deepMartFractionalTotalLoss_nonneg {E : Type*} {M m : ℕ} (u v : E → ℝ)
    (X : Fin M → ℕ → E) (A : ℕ → Finset (Fin M)) (Δt : ℝ) (N k : ℕ) (lam : ℝ)
    (normPts : Fin m → E) (p_norm c : ℝ) {α_normal : ℝ} (hnorm : 0 ≤ α_normal) (p q r : ℝ) :
    0 ≤ deepMartFractionalTotalLoss u v X A Δt N k lam normPts p_norm c α_normal p q r :=
  Real.rpow_nonneg
    (add_nonneg (Real.rpow_nonneg (deepMartEigMartLoss_nonneg _ _ _ _ _ _ _ _) p)
      (mul_nonneg hnorm (Real.rpow_nonneg (deepMartNormalLoss_nonneg _ _ _ _) q))) r

/-- Zero-loss characterization of `deepMartBVPMartLoss` under $N > 0$ and nonempty mini-batches. -/
theorem deepMartBVPMartLoss_eq_zero_iff {E : Type*} {M : ℕ} (u : E → ℝ) (f : E → ℝ → ℝ)
    (v : E → ℝ) (X : Fin M → ℕ → E) (A : ℕ → Finset (Fin M)) (tGrid : ℕ → ℝ≥0)
    (τ : WithTop ℝ≥0) (Δt : ℝ) {N : ℕ} (k : ℕ) (hN : 0 < N) (hA : ∀ i < N, (A i).Nonempty) :
    deepMartBVPMartLoss u f v X A tGrid τ Δt N k = 0 ↔
      ∀ i < N, (tGrid i : WithTop ℝ≥0) ≤ τ →
        ∑ m ∈ A i, trapezoidalMartingaleIncrement u f v (X m) Δt i k = 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [deepMartBVPMartLoss_def, mul_eq_zero, inv_eq_zero, or_iff_right hNpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg]
  · refine ⟨fun h i hi hact ↦ ?_, fun h i hi ↦ ?_⟩
    · have hi' := h i (Finset.mem_range.mpr hi)
      have hcard : (0 : ℝ) < ((A i).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (hA i hi))
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hact hn), one_mul, mul_eq_zero, inv_eq_zero,
        pow_eq_zero_iff (by norm_num), pow_eq_zero_iff (by norm_num)] at hi'
      exact hi'.resolve_left hcard.ne'
    · have hi' : i < N := Finset.mem_range.mp hi
      by_cases hact : (tGrid i : WithTop ℝ≥0) ≤ τ
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hact hn), one_mul, h i hi' hact,
          zero_pow (by norm_num), mul_zero]
      · rw [ite_eq_right_iff.mpr (fun h_le ↦ absurd h_le hact), zero_mul, zero_mul]
  · intro i _
    refine mul_nonneg (mul_nonneg ?_ (inv_nonneg.mpr (sq_nonneg _))) (sq_nonneg _)
    split_ifs <;> norm_num

/-- Zero-loss characterization of `deepMartBoundarySampleLoss` under $N_{\mathrm{bdry}} > 0$. -/
theorem deepMartBoundarySampleLoss_eq_zero_iff {E : Type*} {N_bdry : ℕ}
    (pts : Fin N_bdry → E) (u g : E → ℝ) (hN : 0 < N_bdry) :
    deepMartBoundarySampleLoss pts u g = 0 ↔ ∀ j : Fin N_bdry, u (pts j) = g (pts j) := by
  have hNpos : (0 : ℝ) < (N_bdry : ℝ) := Nat.cast_pos.mpr hN
  rw [deepMartBoundarySampleLoss_def, mul_eq_zero, inv_eq_zero, or_iff_right hNpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp [sub_eq_zero]

/-- Zero-loss characterization of `deepMartBVPTotalLoss`. -/
theorem deepMartBVPTotalLoss_eq_zero_iff {E : Type*} {M N_bdry : ℕ} (u : E → ℝ) (f : E → ℝ → ℝ)
    (v g : E → ℝ) (X : Fin M → ℕ → E) (A : ℕ → Finset (Fin M)) (tGrid : ℕ → ℝ≥0)
    (τ : WithTop ℝ≥0) (Δt : ℝ) {N : ℕ} (k : ℕ) (bdryPts : Fin N_bdry → E) {α_bdry : ℝ}
    (hN : 0 < N) (hA : ∀ i < N, (A i).Nonempty) (hNbd : 0 < N_bdry) (hα : 0 < α_bdry) :
    deepMartBVPTotalLoss u f v g X A tGrid τ Δt N k bdryPts α_bdry = 0 ↔
      (∀ i < N, (tGrid i : WithTop ℝ≥0) ≤ τ →
        ∑ m ∈ A i, trapezoidalMartingaleIncrement u f v (X m) Δt i k = 0) ∧
        (∀ j : Fin N_bdry, u (bdryPts j) = g (bdryPts j)) := by
  rw [deepMartBVPTotalLoss_def,
    add_eq_zero_iff_of_nonneg (deepMartBVPMartLoss_nonneg _ _ _ _ _ _ _ _ _ _)
      (mul_nonneg hα.le (deepMartBoundarySampleLoss_nonneg _ _ _)),
    mul_eq_zero, or_iff_right hα.ne',
    deepMartBVPMartLoss_eq_zero_iff u f v X A tGrid τ Δt k hN hA,
    deepMartBoundarySampleLoss_eq_zero_iff bdryPts u g hNbd]

/-- Zero-loss characterization of `deepMartFKPointLoss`. -/
theorem deepMartFKPointLoss_eq_zero_iff {E : Type*} (u : E → ℝ) (x₀ : E) (u_fk : ℝ) :
    deepMartFKPointLoss u x₀ u_fk = 0 ↔ u x₀ = u_fk := by
  rw [deepMartFKPointLoss_def, sq_eq_zero_iff, sub_eq_zero]

/-- Zero-loss characterization of `deepMartEigMartLoss` under $N > 0$ and nonempty mini-batches. -/
theorem deepMartEigMartLoss_eq_zero_iff {E : Type*} {M : ℕ} (u v : E → ℝ) (X : Fin M → ℕ → E)
    (A : ℕ → Finset (Fin M)) (Δt : ℝ) {N : ℕ} (k : ℕ) (lam : ℝ)
    (hN : 0 < N) (hA : ∀ i < N, (A i).Nonempty) :
    deepMartEigMartLoss u v X A Δt N k lam = 0 ↔
      ∀ i < N,
        ∑ m ∈ A i, trapezoidalMartingaleIncrement u (fun _ y ↦ lam * y) v (X m) Δt i k = 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [deepMartEigMartLoss_def, mul_eq_zero, inv_eq_zero, or_iff_right hNpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg
      fun _ _ ↦ mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _)]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · have hi' := h i (Finset.mem_range.mpr hi)
    have hcard : (0 : ℝ) < ((A i).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (hA i hi))
    rw [mul_eq_zero, inv_eq_zero, pow_eq_zero_iff (by norm_num),
      pow_eq_zero_iff (by norm_num)] at hi'
    exact hi'.resolve_left hcard.ne'
  · simp [h i (Finset.mem_range.mp hi)]

/-- Zero-loss characterization of `deepMartNormalLoss`. -/
theorem deepMartNormalLoss_eq_zero_iff {E : Type*} {m : ℕ}
    (pts : Fin m → E) (p c : ℝ) (u : E → ℝ) :
    deepMartNormalLoss pts p c u = 0 ↔ (m : ℝ)⁻¹ * ∑ r : Fin m, |u (pts r)| ^ p = c := by
  rw [deepMartNormalLoss_def, sq_eq_zero_iff, sub_eq_zero]

/-- Zero-loss characterization of `deepMartEigTotalLoss`. -/
theorem deepMartEigTotalLoss_eq_zero_iff {E : Type*} {M N_bdry m : ℕ} (u v : E → ℝ)
    (X : Fin M → ℕ → E) (A : ℕ → Finset (Fin M)) (Δt : ℝ) {N : ℕ} (k : ℕ) (lam : ℝ)
    (bdryPts : Fin N_bdry → E) (normPts : Fin m → E) (p c : ℝ) {α_bdry α_normal : ℝ}
    (hN : 0 < N) (hA : ∀ i < N, (A i).Nonempty) (hNbd : 0 < N_bdry)
    (hbdry : 0 < α_bdry) (hnorm : 0 < α_normal) :
    deepMartEigTotalLoss u v X A Δt N k lam bdryPts normPts p c α_bdry α_normal = 0 ↔
      (∀ i < N,
        ∑ m ∈ A i, trapezoidalMartingaleIncrement u (fun _ y ↦ lam * y) v (X m) Δt i k = 0) ∧
        (∀ j : Fin N_bdry, u (bdryPts j) = 0) ∧
        (m : ℝ)⁻¹ * ∑ r : Fin m, |u (normPts r)| ^ p = c := by
  have hm_nn := deepMartEigMartLoss_nonneg u v X A Δt N k lam
  have hbd_nn := mul_nonneg hbdry.le (deepMartBoundarySampleLoss_nonneg bdryPts u 0)
  have hn_nn := mul_nonneg hnorm.le (deepMartNormalLoss_nonneg normPts p c u)
  rw [deepMartEigTotalLoss_def, add_eq_zero_iff_of_nonneg (add_nonneg hm_nn hbd_nn) hn_nn,
    add_eq_zero_iff_of_nonneg hm_nn hbd_nn, mul_eq_zero, or_iff_right hbdry.ne',
    mul_eq_zero, or_iff_right hnorm.ne',
    deepMartEigMartLoss_eq_zero_iff u v X A Δt k lam hN hA,
    deepMartBoundarySampleLoss_eq_zero_iff bdryPts u 0 hNbd,
    deepMartNormalLoss_eq_zero_iff normPts p c u, and_assoc]
  rfl

/-- Zero-loss characterization of `deepMartFractionalTotalLoss` when $N > 0$, every mini-batch is
nonempty, $p, q, r > 0$, and $\alpha_{\mathrm{normal}} > 0$. -/
theorem deepMartFractionalTotalLoss_eq_zero_iff {E : Type*} {M m : ℕ} (u v : E → ℝ)
    (X : Fin M → ℕ → E) (A : ℕ → Finset (Fin M)) (Δt : ℝ) {N : ℕ} (k : ℕ) (lam : ℝ)
    (normPts : Fin m → E) (p_norm c : ℝ) {α_normal p q r : ℝ} (hN : 0 < N)
    (hA : ∀ i < N, (A i).Nonempty) (hnorm : 0 < α_normal) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) :
    deepMartFractionalTotalLoss u v X A Δt N k lam normPts p_norm c α_normal p q r = 0 ↔
      (∀ i < N,
        ∑ j ∈ A i, trapezoidalMartingaleIncrement u (fun _ y ↦ lam * y) v (X j) Δt i k = 0) ∧
        (m : ℝ)⁻¹ * ∑ s : Fin m, |u (normPts s)| ^ p_norm = c := by
  have hm_nn := deepMartEigMartLoss_nonneg u v X A Δt N k lam
  have hn_nn := deepMartNormalLoss_nonneg normPts p_norm c u
  have hmp_nn : 0 ≤ (deepMartEigMartLoss u v X A Δt N k lam) ^ p := Real.rpow_nonneg hm_nn p
  have hnq_nn : 0 ≤ (deepMartNormalLoss normPts p_norm c u) ^ q := Real.rpow_nonneg hn_nn q
  rw [deepMartFractionalTotalLoss_def,
    Real.rpow_eq_zero (add_nonneg hmp_nn (mul_nonneg hnorm.le hnq_nn)) hr.ne',
    add_eq_zero_iff_of_nonneg hmp_nn (mul_nonneg hnorm.le hnq_nn),
    mul_eq_zero, or_iff_right hnorm.ne',
    Real.rpow_eq_zero hm_nn hp.ne', Real.rpow_eq_zero hn_nn hq.ne',
    deepMartEigMartLoss_eq_zero_iff u v X A Δt k lam hN hA,
    deepMartNormalLoss_eq_zero_iff normPts p_norm c u]

/-- Homogeneous eigenvalue Martingale loss vanishes on $u = 0$ when $v = 0$. -/
theorem deepMartEigMartLoss_zero_func_eq_zero {E : Type*} {M : ℕ}
    (X : Fin M → ℕ → E) (A : ℕ → Finset (Fin M)) (Δt : ℝ) (N k : ℕ) (lam : ℝ) :
    deepMartEigMartLoss (0 : E → ℝ) (0 : E → ℝ) X A Δt N k lam = 0 := by
  simp [deepMartEigMartLoss, trapezoidalMartingaleIncrement]

/-- Boundary sample loss vanishes on $u = 0$ for homogeneous data $g = 0$. -/
theorem deepMartBoundarySampleLoss_zero_func_eq_zero {E : Type*} {N_bdry : ℕ}
    (pts : Fin N_bdry → E) :
    deepMartBoundarySampleLoss pts (0 : E → ℝ) (0 : E → ℝ) = 0 := by
  simp [deepMartBoundarySampleLoss]

/-- **Normalization value on the zero candidate**: for $p > 0$, `deepMartNormalLoss pts p c 0`
equals $c^2$. -/
theorem deepMartNormalLoss_zero_func_eq_sq {E : Type*} {m : ℕ}
    (pts : Fin m → E) {p : ℝ} (hp : 0 < p) (c : ℝ) :
    deepMartNormalLoss pts p c (0 : E → ℝ) = c ^ 2 := by
  simp [deepMartNormalLoss, Real.zero_rpow hp.ne']

/-- **Eigenvalue anti-collapse theorem**: for homogeneous $v = 0$, $p > 0$, $c \ne 0$, and
$\alpha_{\mathrm{normal}} > 0$, the zero candidate $u = 0$ incurs total loss
$\alpha_{\mathrm{normal}} c^2 > 0$. -/
theorem deepMartEigTotalLoss_zero_func_pos {E : Type*} {M N_bdry m : ℕ}
    (X : Fin M → ℕ → E) (A : ℕ → Finset (Fin M)) (Δt : ℝ) (N k : ℕ) (lam : ℝ)
    (bdryPts : Fin N_bdry → E) (normPts : Fin m → E)
    {p c α_bdry α_normal : ℝ} (hp : 0 < p) (hc : c ≠ 0) (hnorm : 0 < α_normal) :
    deepMartEigTotalLoss (0 : E → ℝ) (0 : E → ℝ) X A Δt N k lam bdryPts normPts p c α_bdry
        α_normal = α_normal * c ^ 2 ∧
      0 < deepMartEigTotalLoss (0 : E → ℝ) (0 : E → ℝ) X A Δt N k lam bdryPts normPts p c α_bdry
        α_normal := by
  have heq :
      deepMartEigTotalLoss (0 : E → ℝ) (0 : E → ℝ) X A Δt N k lam bdryPts normPts p c α_bdry
          α_normal = α_normal * c ^ 2 := by
    rw [deepMartEigTotalLoss_def, deepMartEigMartLoss_zero_func_eq_zero,
      deepMartBoundarySampleLoss_zero_func_eq_zero,
      deepMartNormalLoss_zero_func_eq_sq normPts hp c]
    ring
  refine ⟨heq, heq.symm ▸ mul_pos hnorm (sq_pos_of_ne_zero hc)⟩

/-- **Scale-normalization attainability**: if $m > 0$, $p > 0$, $c > 0$, and $u$ is nonzero at
some normalization point, some $\kappa > 0$ makes `deepMartNormalLoss pts p c (κ • u) = 0`. -/
theorem exists_pos_smul_deepMartNormalLoss_eq_zero {E : Type*} {m : ℕ}
    (pts : Fin m → E) {p c : ℝ} (hm : 0 < m) (hp : 0 < p) (hc : 0 < c)
    {u : E → ℝ} (hne : ∃ r : Fin m, u (pts r) ≠ 0) :
    ∃ κ : ℝ, 0 < κ ∧ deepMartNormalLoss pts p c (κ • u) = 0 := by
  let S : ℝ := (m : ℝ)⁻¹ * ∑ r : Fin m, |u (pts r)| ^ p
  obtain ⟨r₀, hr₀⟩ := hne
  have hsum_pos : 0 < ∑ r : Fin m, |u (pts r)| ^ p :=
    Finset.sum_pos' (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
      ⟨r₀, Finset.mem_univ r₀, Real.rpow_pos_of_pos (abs_pos.mpr hr₀) p⟩
  have hS_pos : 0 < S := mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hm)) hsum_pos
  let κ : ℝ := (c / S) ^ p⁻¹
  have hκ_pos : 0 < κ := Real.rpow_pos_of_pos (div_pos hc hS_pos) p⁻¹
  refine ⟨κ, hκ_pos, ?_⟩
  rw [deepMartNormalLoss_eq_zero_iff]
  have hpow : κ ^ p = c / S := by
    dsimp only [κ]
    rw [← Real.rpow_mul (div_pos hc hS_pos).le, inv_mul_cancel₀ hp.ne', Real.rpow_one]
  calc
    (m : ℝ)⁻¹ * ∑ r : Fin m, |(κ • u) (pts r)| ^ p
        = (m : ℝ)⁻¹ * ∑ r : Fin m, κ ^ p * |u (pts r)| ^ p :=
          congrArg ((m : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun r _ ↦ by
            rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hκ_pos,
              Real.mul_rpow hκ_pos.le (abs_nonneg _)])
    _ = κ ^ p * S := by rw [← Finset.mul_sum]; dsimp only [S]; ring
    _ = c := by rw [hpow, div_mul_cancel₀ c hS_pos.ne']

/-- **Mini-batch size feasibility**: whenever $0 < m_2 < m_1$ with $1 \le m_1$ and total path
count $M \ge \frac{m_1 m_2}{m_1 - m_2}$, there exists a nonempty mini-batch
$A \subseteq \mathrm{Fin}\,M$ satisfying $M / m_1 \le |A| \le M / m_2$. -/
theorem exists_minibatch_card_between {M : ℕ} {m₁ m₂ : ℝ}
    (hm₂ : 0 < m₂) (hm₁₂ : m₂ < m₁) (hm₁ : 1 ≤ m₁) (hM : m₁ * m₂ / (m₁ - m₂) ≤ (M : ℝ)) :
    ∃ A : Finset (Fin M),
      A.Nonempty ∧ (M : ℝ) / m₁ ≤ (A.card : ℝ) ∧ (A.card : ℝ) ≤ (M : ℝ) / m₂ := by
  have hm₁_pos : 0 < m₁ := hm₂.trans hm₁₂
  have hdiff_pos : 0 < m₁ - m₂ := sub_pos.mpr hm₁₂
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (div_pos (mul_pos hm₁_pos hm₂) hdiff_pos) hM
  have hM_nat_pos : 0 < M := Nat.cast_pos.mp hM_pos
  by_cases hm₂_le : m₂ ≤ 1
  · refine ⟨Finset.univ, Finset.univ_nonempty_iff.mpr ⟨⟨0, hM_nat_pos⟩⟩, ?_, ?_⟩
    · rw [Finset.card_fin]; exact div_le_self hM_pos.le hm₁
    · rw [Finset.card_fin]
      exact (le_div_iff₀ hm₂).mpr (mul_le_of_le_one_right hM_pos.le hm₂_le)
  · have hm₂_gt : 1 < m₂ := not_le.mp hm₂_le
    let k : ℕ := ⌈(M : ℝ) / m₁⌉₊
    have hk_low : (M : ℝ) / m₁ ≤ (k : ℝ) := Nat.le_ceil _
    have hk_pos : 0 < k := Nat.ceil_pos.mpr (div_pos hM_pos hm₁_pos)
    have hk_lt : (k : ℝ) < (M : ℝ) / m₁ + 1 := Nat.ceil_lt_add_one (div_nonneg hM_pos.le hm₁_pos.le)
    have hgap : 1 ≤ (M : ℝ) / m₂ - (M : ℝ) / m₁ := by
      have h1 : m₁ * m₂ ≤ (M : ℝ) * (m₁ - m₂) := (div_le_iff₀ hdiff_pos).mp hM
      have h2 : (M : ℝ) / m₂ - (M : ℝ) / m₁ = (M : ℝ) * (m₁ - m₂) / (m₁ * m₂) := by field_simp
      rw [h2, le_div_iff₀ (mul_pos hm₁_pos hm₂), one_mul]
      exact h1
    have hk_high : (k : ℝ) ≤ (M : ℝ) / m₂ := by linarith
    have hk_le_M : k ≤ M := Nat.cast_le.mp (hk_high.trans (div_le_self hM_pos.le hm₂_gt.le))
    let A : Finset (Fin M) := Finset.univ.filter fun j : Fin M ↦ (j : ℕ) < k
    have hcard : A.card = k := by
      have hbij :
          A = Finset.image (fun j : Fin k ↦ ⟨j.1, lt_of_lt_of_le j.2 hk_le_M⟩) Finset.univ := by
        ext ⟨j, hj⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.mk.injEq]
        exact ⟨fun hjk ↦ ⟨⟨j, hjk⟩, rfl⟩, fun ⟨⟨_, hlk⟩, hlj⟩ ↦ hlj ▸ hlk⟩
      rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ by
        cases a; cases b; simp only [Fin.mk.injEq] at h ⊢; exact h), Finset.card_fin]
    refine ⟨A, Finset.card_pos.mp (hcard ▸ hk_pos), ?_, ?_⟩ <;> rwa [hcard]

/-- Asymptotic mini-batch size feasibility for $0 < m_2 < m_1$ with $1 \le m_1$. -/
theorem eventually_exists_minibatch_card_between {m₁ m₂ : ℝ}
    (hm₂ : 0 < m₂) (hm₁₂ : m₂ < m₁) (hm₁ : 1 ≤ m₁) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∃ A : Finset (Fin M),
      A.Nonempty ∧ (M : ℝ) / m₁ ≤ (A.card : ℝ) ∧ (A.card : ℝ) ≤ (M : ℝ) / m₂ := by
  refine ⟨⌈m₁ * m₂ / (m₁ - m₂)⌉₊, fun M hM ↦ exists_minibatch_card_between hm₂ hm₁₂ hm₁ ?_⟩
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hM)

/-- Lagged eigenvalue stabilization penalty $\alpha_{\mathrm{eig}} |\lambda^{(i)} -
\lambda^{(i - L)}|^2$. -/
def eigStabilizationPenalty (α_eig lam_curr lam_prev : ℝ) : ℝ :=
  α_eig * (lam_curr - lam_prev) ^ 2

/-- Definitional unfolding of `eigStabilizationPenalty`. -/
theorem eigStabilizationPenalty_def (α_eig lam_curr lam_prev : ℝ) :
    eigStabilizationPenalty α_eig lam_curr lam_prev = α_eig * (lam_curr - lam_prev) ^ 2 := rfl

/-- Nonnegativity of `eigStabilizationPenalty` for $\alpha_{\mathrm{eig}} \ge 0$. -/
theorem eigStabilizationPenalty_nonneg {α_eig : ℝ} (hα : 0 ≤ α_eig) (lam_curr lam_prev : ℝ) :
    0 ≤ eigStabilizationPenalty α_eig lam_curr lam_prev :=
  mul_nonneg hα (sq_nonneg _)

/-- Zero characterization of `eigStabilizationPenalty` for $\alpha_{\mathrm{eig}} > 0$. -/
theorem eigStabilizationPenalty_eq_zero_iff {α_eig : ℝ} (hα : 0 < α_eig) (lam_curr lam_prev : ℝ) :
    eigStabilizationPenalty α_eig lam_curr lam_prev = 0 ↔ lam_curr = lam_prev := by
  rw [eigStabilizationPenalty_def, mul_eq_zero, or_iff_right hα.ne', sq_eq_zero_iff, sub_eq_zero]

end DiscretizationAndLosses

/-! ### 5. Markov Transition Kernel Factorization of Mini-Batch Increments -/

section MarkovKernelFactorization

/-- Euler drift-step evaluation $g(z) = u(z) + (f(z, u(z)) - v(z)) (t - s)$. -/
def eulerDriftStep {E : Type*} (u : E → ℝ) (f : E → ℝ → ℝ) (v : E → ℝ) (s t : ℝ)
    (z : E) : ℝ :=
  u z + (f z (u z) - v z) * (t - s)

/-- Definitional unfolding of `eulerDriftStep`. -/
theorem eulerDriftStep_def {E : Type*} (u : E → ℝ) (f : E → ℝ → ℝ) (v : E → ℝ) (s t : ℝ)
    (z : E) :
    eulerDriftStep u f v s t z = u z + (f z (u z) - v z) * (t - s) := rfl

private lemma compProd_restrict_left_eq {E : Type*} {mE : MeasurableSpace E}
    (ν : Measure E) [SFinite ν] (κ : Kernel E E) [IsSFiniteKernel κ]
    {B : Set E} (hB : MeasurableSet B) :
    (ν.restrict B).compProd κ = (ν.compProd κ).restrict (B ×ˢ Set.univ) := by
  ext S hS
  rw [Measure.compProd_apply hS, Measure.restrict_apply' (hB.prod MeasurableSet.univ),
    Measure.compProd_apply (hS.inter (hB.prod MeasurableSet.univ)), ← lintegral_indicator hB]
  congr with z
  by_cases hz : z ∈ B
  · have hpre : Prod.mk z ⁻¹' (S ∩ B ×ˢ Set.univ) = Prod.mk z ⁻¹' S := by ext y; simp [hz]
    rw [Set.indicator_of_mem hz, hpre]
  · have hpre : Prod.mk z ⁻¹' (S ∩ B ×ˢ Set.univ) = ∅ := by ext y; simp [hz]
    rw [Set.indicator_of_notMem hz, hpre, measure_empty]

/-- **Transition-kernel factorization (double-integral form)**: given a finite measure space
$(\Omega, P)$, measurable state samples $X_s, X_t : \Omega \to \mathbb{R}^d$ with joint law
`P.map (fun ω ↦ (X_s ω, X_t ω)) = (P.map X_s).compProd κ`, and a measurable event
$B \subseteq \mathbb{R}^d$, the set integral of the Euler increment over $A_i = X_s^{-1}(B)$
factors as the double integral against $\kappa(z)$ and $\nu_s = P \circ X_s^{-1}$ over $B$. -/
theorem remark_batch_kernel_compProd_factorization {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {X_s X_t : Ω → EuclideanSpace ℝ (Fin d)}
    (hXs : Measurable X_s) (hXt : Measurable X_t)
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) [IsSFiniteKernel κ]
    (hjoint : P.map (fun ω ↦ (X_s ω, X_t ω)) = (P.map X_s).compProd κ)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (s t : ℝ)
    (hu_m : Measurable u) (hg_m : Measurable (eulerDriftStep u f v s t))
    (hsub_int : IntegrableOn
      (fun ω ↦ u (X_t ω) - eulerDriftStep u f v s t (X_s ω)) (X_s ⁻¹' B) P) :
    ∫ ω in X_s ⁻¹' B, (u (X_t ω) - eulerDriftStep u f v s t (X_s ω)) ∂P =
      ∫ z in B, (∫ y, (u y - eulerDriftStep u f v s t z) ∂(κ z)) ∂(P.map X_s) := by
  let E := EuclideanSpace ℝ (Fin d)
  let g := eulerDriftStep u f v s t
  let φ : Ω → E × E := fun ω ↦ (X_s ω, X_t ω)
  let F : E × E → ℝ := fun p ↦ u p.2 - g p.1
  have hφ_m : Measurable φ := hXs.prodMk hXt
  have hF_m : Measurable F := (hu_m.comp measurable_snd).sub (hg_m.comp measurable_fst)
  have hpre : φ ⁻¹' (B ×ˢ Set.univ) = X_s ⁻¹' B := by ext ω; simp [φ]
  have hmap_int : IntegrableOn F (B ×ˢ Set.univ) ((P.map X_s).compProd κ) := by
    rw [IntegrableOn, ← hjoint, Measure.restrict_map hφ_m (hB.prod MeasurableSet.univ),
      integrable_map_measure hF_m.aestronglyMeasurable hφ_m.aemeasurable.restrict]
    rwa [hpre]
  calc
    ∫ ω in X_s ⁻¹' B, (u (X_t ω) - g (X_s ω)) ∂P
        = ∫ ω in φ ⁻¹' (B ×ˢ Set.univ), F (φ ω) ∂P := by rw [hpre]
    _ = ∫ p in B ×ˢ Set.univ, F p ∂(P.map φ) :=
          (setIntegral_map (hB.prod MeasurableSet.univ) hF_m.aestronglyMeasurable
            hφ_m.aemeasurable).symm
    _ = ∫ p in B ×ˢ Set.univ, F p ∂((P.map X_s).compProd κ) := by rw [hjoint]
    _ = ∫ z in B, (∫ y, (u y - g z) ∂(κ z)) ∂(P.map X_s) := by
          simpa only [Measure.restrict_univ, F] using
            Measure.setIntegral_compProd hB MeasurableSet.univ hmap_int

/-- **Transition-kernel factorization (both DeepMartNet forms)**: under the hypotheses of
`remark_batch_kernel_compProd_factorization` with a Markov kernel $\kappa$ and separate
integrability of $u(X_t)$ and $g(X_s)$ on $A_i = X_s^{-1}(B)$, the set integral over $A_i$
equals both the $\kappa$-nested integral over $z \in B$ and
$\int_{\mathbb{R}^d} u(y)\,\mathrm{d}(((\nu_s|_B).\mathrm{bind}\,\kappa)(y)) -
\int_B g(z)\,\mathrm{d}\nu_s(z)$. -/
theorem remark_batch_kernel_factorization {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {X_s X_t : Ω → EuclideanSpace ℝ (Fin d)}
    (hXs : Measurable X_s) (hXt : Measurable X_t)
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) [IsMarkovKernel κ]
    (hjoint : P.map (fun ω ↦ (X_s ω, X_t ω)) = (P.map X_s).compProd κ)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (s t : ℝ)
    (hu_m : Measurable u) (hg_m : Measurable (eulerDriftStep u f v s t))
    (hu_int : IntegrableOn (fun ω ↦ u (X_t ω)) (X_s ⁻¹' B) P)
    (hg_int : IntegrableOn (fun ω ↦ eulerDriftStep u f v s t (X_s ω)) (X_s ⁻¹' B) P) :
    ∫ ω in X_s ⁻¹' B, (u (X_t ω) - eulerDriftStep u f v s t (X_s ω)) ∂P =
        ∫ z in B, (∫ y, (u y - eulerDriftStep u f v s t z) ∂(κ z)) ∂(P.map X_s) ∧
      ∫ ω in X_s ⁻¹' B, (u (X_t ω) - eulerDriftStep u f v s t (X_s ω)) ∂P =
        (∫ y, u y ∂(((P.map X_s).restrict B).bind κ)) -
          ∫ z in B, eulerDriftStep u f v s t z ∂(P.map X_s) := by
  let E := EuclideanSpace ℝ (Fin d)
  let ν_s : Measure E := P.map X_s
  let g := eulerDriftStep u f v s t
  let φ : Ω → E × E := fun ω ↦ (X_s ω, X_t ω)
  have hφ_m : Measurable φ := hXs.prodMk hXt
  have hpre : φ ⁻¹' (B ×ˢ Set.univ) = X_s ⁻¹' B := by ext ω; simp [φ]
  have hu2_m : Measurable (fun p : E × E ↦ u p.2) := hu_m.comp measurable_snd
  have hg1_m : Measurable (fun p : E × E ↦ g p.1) := hg_m.comp measurable_fst
  have hu_prod_int : IntegrableOn (fun p : E × E ↦ u p.2) (B ×ˢ Set.univ) (ν_s.compProd κ) := by
    rw [IntegrableOn, ← hjoint, Measure.restrict_map hφ_m (hB.prod MeasurableSet.univ),
      integrable_map_measure hu2_m.aestronglyMeasurable hφ_m.aemeasurable.restrict]
    rwa [hpre]
  have hg_prod_int : IntegrableOn (fun p : E × E ↦ g p.1) (B ×ˢ Set.univ) (ν_s.compProd κ) := by
    rw [IntegrableOn, ← hjoint, Measure.restrict_map hφ_m (hB.prod MeasurableSet.univ),
      integrable_map_measure hg1_m.aestronglyMeasurable hφ_m.aemeasurable.restrict]
    rwa [hpre]
  have hpart1 := remark_batch_kernel_compProd_factorization hXs hXt κ hjoint hB u f v s t
    hu_m hg_m (hu_int.sub hg_int)
  have hu_bind_eq :
      ∫ y, u y ∂((ν_s.restrict B).bind κ) =
        ∫ p in B ×ˢ Set.univ, u p.2 ∂(ν_s.compProd κ) := by
    have hsnd : ((ν_s.restrict B).compProd κ).snd = (ν_s.restrict B).bind κ :=
      Measure.snd_compProd (ν_s.restrict B) κ
    rw [← hsnd, Measure.snd, integral_map measurable_snd.aemeasurable
      hu_m.aestronglyMeasurable, compProd_restrict_left_eq ν_s κ hB]
  have hg_left_eq :
      ∫ p in B ×ˢ Set.univ, g p.1 ∂(ν_s.compProd κ) = ∫ z in B, g z ∂ν_s := by
    have hcomp := Measure.setIntegral_compProd hB MeasurableSet.univ hg_prod_int
    simp only [Measure.restrict_univ, integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul] at hcomp
    exact hcomp
  have hpart2 :
      ∫ ω in X_s ⁻¹' B, (u (X_t ω) - g (X_s ω)) ∂P =
        (∫ y, u y ∂((ν_s.restrict B).bind κ)) - ∫ z in B, g z ∂ν_s := by
    calc
      ∫ ω in X_s ⁻¹' B, (u (X_t ω) - g (X_s ω)) ∂P
          = ∫ ω in φ ⁻¹' (B ×ˢ Set.univ), (fun p : E × E ↦ u p.2 - g p.1) (φ ω) ∂P := by
            rw [hpre]
      _ = ∫ p in B ×ˢ Set.univ, (u p.2 - g p.1) ∂(P.map φ) :=
            (setIntegral_map (hB.prod MeasurableSet.univ)
              (hu2_m.sub hg1_m).aestronglyMeasurable hφ_m.aemeasurable).symm
      _ = ∫ p in B ×ˢ Set.univ, (u p.2 - g p.1) ∂(ν_s.compProd κ) := by rw [hjoint]
      _ = (∫ p in B ×ˢ Set.univ, u p.2 ∂(ν_s.compProd κ)) -
            ∫ p in B ×ˢ Set.univ, g p.1 ∂(ν_s.compProd κ) :=
          integral_sub hu_prod_int hg_prod_int
      _ = (∫ y, u y ∂((ν_s.restrict B).bind κ)) - ∫ z in B, g z ∂ν_s := by
          rw [hu_bind_eq, hg_left_eq]
  exact ⟨hpart1, hpart2⟩

end MarkovKernelFactorization

end Papers.arxiv_2311_09456
