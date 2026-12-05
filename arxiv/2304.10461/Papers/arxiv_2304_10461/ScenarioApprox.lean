module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polina Alexeenko, Vasileios Charisopoulos,
   "Reducing Aggregate Electric Vehicle Battery Capacity through Sharing", arXiv:2304.10461
   (v1), https://arxiv.org/abs/2304.10461. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_10461.InnerApprox
public import PaperLib.Optimization.ChanceConstrained.ConvexScenario
public import PaperLib.Optimization.Stochastic.ScenarioOptimization.BinomialTail
import PaperLib.Optimization.ChanceConstrained.ConvexScenarioMeasurability

/-!
# Scenario Approximation and Calafiore–Campi Sample Complexity for `(P-SI)`

Formalizes the sampled convex scenario program (`\label{eq:inner-scenario}`,
`results.tex:71-87`) and its finite-sample feasibility guarantees
for the tractable inner approximation `(P-SI)` and the shared battery problem `(P-S)`:

- **Scenario formulation on a closed convex constraint domain**: `innerCapacityObj`,
  `innerConstraintFun`, `convex_nonnegCapacitySet`, `isClosed_nonnegCapacitySet`,
  `scenarioInnerSolutionOn`, `IsScenarioInnerOptimalOn`, and
  `isScenarioInnerOptimalOn_scenarioInnerSolutionOn`.
- **Non-uniqueness on `Set.univ`**: `not_exists_isScenarioUniqueMinimizer_univ_innerCapacityObj`,
  proving that without domain restriction or regularization, shifting `(x, s) ↦ (x - 1, s + N)`
  preserves objective and feasibility for `1 ≤ N`, so no unique minimizer exists on `Set.univ`.
- **Chance-constraint bridge**: `violationProb_innerConstraintFun_le_iff`, identifying
  `violationProb Phat (innerConstraintFun N) p ≤ 1 - α` with `IsFeasibleInnerApprox` for the
  coordinate random vector `ξ_i(ω) = ω_i` on `Fin N → ℝ`.
- **Calafiore–Campi finite-sample complexity**:
  `scenario_innerApprox_prob_feasible_of_scenarioSampleBound_on` and
  `scenario_innerApprox_sample_complexity_on` (`O((N / (1 - α)) log(1 / δ))` scenarios).
- **Quadratically regularized scenario approximation**: `regularizedInnerObj`,
  `scenarioInnerRegSolution`, `exists_isScenarioUniqueMinimizer_regularizedInner`,
  `isScenarioUniqueMinimizer_scenarioInnerRegSolution`,
  `sharedCapacity_scenarioInnerRegSolution_le`, and `scenario_innerApprox_reg_sample_complexity`,
  removing the almost-sure unique-minimizer hypothesis for every probability distribution on
  `Fin N → ℝ`.
- **Transfer to `(P-S)`**: `scenario_shared_sample_complexity_on` and
  `scenario_shared_reg_sample_complexity` (non-degenerate witnesses, arbitrary-space pushforward
  lifting, and conservatism-reduction wiring live in `ConservatismReduction`).

## Source correspondence

- `results.tex:71-87` (`\label{eq:inner-scenario}`,
  Calafiore–Campi `O((N / (1 - α)) log(1 / δ))` sample complexity)
- Paper version: `arXiv:2304.10461v1`.

## Formalization notes

None in this module; see `Papers/arxiv_2304_10461/README.md` (`## Formalization Notes`).
-/

namespace Papers.arxiv_2304_10461

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

public section

/-! ### Scenario formulation for `(P-SI)` -/

/-- Aggregate battery capacity objective `p = (x, s) ↦ s + ∑ i, x_i` on `(Fin N → ℝ) × ℝ`
for the scenario inner approximation. -/
def innerCapacityObj (N : ℕ) : (Fin N → ℝ) × ℝ → ℝ :=
  fun p ↦ sharedCapacity p.1 p.2

theorem innerCapacityObj_def (N : ℕ) :
    innerCapacityObj N = fun p ↦ sharedCapacity p.1 p.2 := by rfl

@[simp]
theorem innerCapacityObj_apply (N : ℕ) (p : (Fin N → ℝ) × ℝ) :
    innerCapacityObj N p = sharedCapacity p.1 p.2 := by rfl

/-- Aggregate-shortfall constraint function `(x, s) ↦ ∑ i, (ξ_i - x_i)_+ - s` for the scenario
inner approximation. -/
def innerConstraintFun (N : ℕ) : (Fin N → ℝ) × ℝ → (Fin N → ℝ) → ℝ :=
  fun p ξ ↦ totalShortfall p.1 ξ - p.2

theorem innerConstraintFun_def (N : ℕ) :
    innerConstraintFun N = fun p ξ ↦ totalShortfall p.1 ξ - p.2 := by rfl

@[simp]
theorem innerConstraintFun_apply (N : ℕ) (p : (Fin N → ℝ) × ℝ) (ξ : Fin N → ℝ) :
    innerConstraintFun N p ξ = totalShortfall p.1 ξ - p.2 := by rfl

/-- Convexity of the nonnegative battery capacity domain `nonnegCapacitySet N`. -/
theorem convex_nonnegCapacitySet (N : ℕ) : Convex ℝ (nonnegCapacitySet N) := by
  intro p hp q hq a b ha hb _
  rw [mem_nonnegCapacitySet_iff] at hp hq ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i))
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hp.2) (mul_nonneg hb hq.2)

/-- Topological closedness of the nonnegative battery capacity domain `nonnegCapacitySet N`. -/
theorem isClosed_nonnegCapacitySet (N : ℕ) : IsClosed (nonnegCapacitySet N) := by
  have heq : nonnegCapacitySet N =
      (⋂ i : Fin N, {p : (Fin N → ℝ) × ℝ | 0 ≤ p.1 i}) ∩
        {p : (Fin N → ℝ) × ℝ | 0 ≤ p.2} := by
    ext p
    simp [mem_nonnegCapacitySet_iff]
  rw [heq]
  exact IsClosed.inter
    (isClosed_iInter fun i ↦
      isClosed_le continuous_const ((continuous_apply i).comp continuous_fst))
    (isClosed_le continuous_const continuous_snd)

/-- Selected optimal solution `(x^*, s^*)` to the scenario inner approximation over sample
family `D : Fin M → Fin N → ℝ` restricted to a
constraint domain `Xset : Set ((Fin N → ℝ) × ℝ)`. -/
noncomputable def scenarioInnerSolutionOn (N M : ℕ) (Xset : Set ((Fin N → ℝ) × ℝ))
    (D : Fin M → Fin N → ℝ) : (Fin N → ℝ) × ℝ :=
  ChanceConstrained.scenarioSolution Xset (innerCapacityObj N) (innerConstraintFun N)
    D Finset.univ

theorem scenarioInnerSolutionOn_def (N M : ℕ) (Xset : Set ((Fin N → ℝ) × ℝ))
    (D : Fin M → Fin N → ℝ) :
    scenarioInnerSolutionOn N M Xset D =
      ChanceConstrained.scenarioSolution Xset (innerCapacityObj N) (innerConstraintFun N)
        D Finset.univ := by rfl

/-- Optimality predicate for `p = (x, s)` in the scenario inner approximation over sample family
`D : Fin M → Fin N → ℝ` on domain `Xset`. -/
def IsScenarioInnerOptimalOn (N M : ℕ) (Xset : Set ((Fin N → ℝ) × ℝ))
    (D : Fin M → Fin N → ℝ) (p : (Fin N → ℝ) × ℝ) : Prop :=
  p ∈ Xset ∧ IsFeasibleScenario D p.1 p.2 ∧
    ∀ q ∈ Xset, IsFeasibleScenario D q.1 q.2 →
      sharedCapacity p.1 p.2 ≤ sharedCapacity q.1 q.2

theorem isScenarioInnerOptimalOn_def (N M : ℕ) (Xset : Set ((Fin N → ℝ) × ℝ))
    (D : Fin M → Fin N → ℝ) (p : (Fin N → ℝ) × ℝ) :
    IsScenarioInnerOptimalOn N M Xset D p ↔
      p ∈ Xset ∧ IsFeasibleScenario D p.1 p.2 ∧
        ∀ q ∈ Xset, IsFeasibleScenario D q.1 q.2 →
          sharedCapacity p.1 p.2 ≤ sharedCapacity q.1 q.2 := by rfl

@[simp]
theorem isScenarioInnerOptimalOn_iff (N M : ℕ) (Xset : Set ((Fin N → ℝ) × ℝ))
    (D : Fin M → Fin N → ℝ) (p : (Fin N → ℝ) × ℝ) :
    IsScenarioInnerOptimalOn N M Xset D p ↔
      p ∈ Xset ∧ IsFeasibleScenario D p.1 p.2 ∧
        ∀ q ∈ Xset, IsFeasibleScenario D q.1 q.2 →
          sharedCapacity p.1 p.2 ≤ sharedCapacity q.1 q.2 := by rfl

/-- Quadratically regularized aggregate capacity objective
`p = (x, s) ↦ s + ∑ i, x_i + η * (s ^ 2 + ∑ i, x_i ^ 2)` with regularization weight `η`. -/
def regularizedInnerObj (N : ℕ) (η : ℝ) : (Fin N → ℝ) × ℝ → ℝ :=
  fun p ↦ sharedCapacity p.1 p.2 + η * (p.2 ^ 2 + ∑ i, p.1 i ^ 2)

theorem regularizedInnerObj_def (N : ℕ) (η : ℝ) :
    regularizedInnerObj N η =
      fun p ↦ sharedCapacity p.1 p.2 + η * (p.2 ^ 2 + ∑ i, p.1 i ^ 2) := by rfl

@[simp]
theorem regularizedInnerObj_apply (N : ℕ) (η : ℝ) (p : (Fin N → ℝ) × ℝ) :
    regularizedInnerObj N η p =
      sharedCapacity p.1 p.2 + η * (p.2 ^ 2 + ∑ i, p.1 i ^ 2) := by rfl

/-- Selected unique optimal solution to the `η`-regularized scenario inner approximation over
sample family `D : Fin M → Fin N → ℝ`. -/
noncomputable def scenarioInnerRegSolution (N M : ℕ) (η : ℝ) (D : Fin M → Fin N → ℝ) :
    (Fin N → ℝ) × ℝ :=
  ChanceConstrained.scenarioSolution Set.univ (regularizedInnerObj N η)
    (innerConstraintFun N) D Finset.univ

theorem scenarioInnerRegSolution_def (N M : ℕ) (η : ℝ) (D : Fin M → Fin N → ℝ) :
    scenarioInnerRegSolution N M η D =
      ChanceConstrained.scenarioSolution Set.univ (regularizedInnerObj N η)
        (innerConstraintFun N) D Finset.univ := by rfl

theorem mem_scenarioFeasibleSet_innerConstraintFun_on_iff {N M : ℕ}
    (Xset : Set ((Fin N → ℝ) × ℝ)) (D : Fin M → Fin N → ℝ) (p : (Fin N → ℝ) × ℝ) :
    p ∈ ChanceConstrained.scenarioFeasibleSet Xset (innerConstraintFun N) D Finset.univ ↔
      p ∈ Xset ∧ IsFeasibleScenario D p.1 p.2 := by
  simp [ChanceConstrained.mem_scenarioFeasibleSet_iff, innerConstraintFun_apply,
    isFeasibleScenario_iff]

theorem mem_scenarioFeasibleSet_innerConstraintFun_iff {N M : ℕ} (D : Fin M → Fin N → ℝ)
    (p : (Fin N → ℝ) × ℝ) :
    p ∈ ChanceConstrained.scenarioFeasibleSet Set.univ (innerConstraintFun N) D Finset.univ ↔
      IsFeasibleScenario D p.1 p.2 := by
  simpa using mem_scenarioFeasibleSet_innerConstraintFun_on_iff Set.univ D p

/-- Whenever the scenario inner approximation restricted to `Xset` admits a unique minimizer on
`D`, `scenarioInnerSolutionOn N M Xset D` is optimal for `\label{eq:inner-scenario}` on `Xset`. -/
theorem isScenarioInnerOptimalOn_scenarioInnerSolutionOn {N M : ℕ}
    {Xset : Set ((Fin N → ℝ) × ℝ)} (D : Fin M → Fin N → ℝ)
    (huniq : ∃ p, ChanceConstrained.IsScenarioUniqueMinimizer
      Xset (innerCapacityObj N) (innerConstraintFun N) D Finset.univ p) :
    IsScenarioInnerOptimalOn N M Xset D (scenarioInnerSolutionOn N M Xset D) := by
  have hspec := ChanceConstrained.scenarioSolution_spec huniq
  rw [scenarioInnerSolutionOn_def, isScenarioInnerOptimalOn_iff]
  have hmem := (mem_scenarioFeasibleSet_innerConstraintFun_on_iff Xset D _).mp hspec.1
  refine ⟨hmem.1, hmem.2, fun q hqX hq ↦ ?_⟩
  exact hspec.cost_le ((mem_scenarioFeasibleSet_innerConstraintFun_on_iff Xset D q).mpr ⟨hqX, hq⟩)

/-- For `1 ≤ N`, the unregularized scenario inner approximation on the unconstrained space
`Set.univ` never admits a unique minimizer: shifting `(x, s) ↦ (x - 1, s + N)` preserves
scenario feasibility and leaves `sharedCapacity x s = s + ∑ i, x_i` invariant. Consequently,
Calafiore–Campi uniqueness requires restricting to a closed convex domain `Xset` (such as
`nonnegCapacitySet N`) or adding quadratic regularization `regularizedInnerObj N η`. -/
theorem not_exists_isScenarioUniqueMinimizer_univ_innerCapacityObj {N : ℕ} (hN : 1 ≤ N)
    (M : ℕ) (D : Fin M → Fin N → ℝ) (p : (Fin N → ℝ) × ℝ) :
    ¬ ChanceConstrained.IsScenarioUniqueMinimizer
      Set.univ (innerCapacityObj N) (innerConstraintFun N) D Finset.univ p := by
  intro huniq
  let q : (Fin N → ℝ) × ℝ := (fun i ↦ p.1 i - 1, p.2 + (N : ℝ))
  have hq_ne : q ≠ p := by
    intro heq
    have h0 : q.1 ⟨0, hN⟩ = p.1 ⟨0, hN⟩ := congrFun (congrArg Prod.fst heq) ⟨0, hN⟩
    simp only [q] at h0
    linarith
  have hp_feas : IsFeasibleScenario D p.1 p.2 :=
    (mem_scenarioFeasibleSet_innerConstraintFun_iff D p).mp huniq.1
  have hq_feas : IsFeasibleScenario D q.1 q.2 := by
    rw [isFeasibleScenario_iff] at hp_feas ⊢
    intro j
    have hstep : totalShortfall q.1 (D j) ≤ totalShortfall p.1 (D j) + (N : ℝ) := by
      simp only [totalShortfall_def, shortfall_def, q]
      have hterm : ∀ i : Fin N,
          max (D j i - (p.1 i - 1)) 0 ≤ max (D j i - p.1 i) 0 + 1 := by
        intro i
        refine max_le ?_ (by linarith [le_max_right (D j i - p.1 i) 0])
        linarith [le_max_left (D j i - p.1 i) 0]
      calc ∑ i : Fin N, max (D j i - (p.1 i - 1)) 0
          ≤ ∑ i : Fin N, (max (D j i - p.1 i) 0 + 1) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (∑ i : Fin N, max (D j i - p.1 i) 0) + (N : ℝ) := by
            simp [Finset.sum_add_distrib]
    have hpj := hp_feas j
    dsimp only [q]
    linarith
  have hq_mem :
      q ∈ ChanceConstrained.scenarioFeasibleSet Set.univ (innerConstraintFun N) D Finset.univ :=
    (mem_scenarioFeasibleSet_innerConstraintFun_iff D q).mpr hq_feas
  have hlt := huniq.2 q hq_mem hq_ne
  have heq_obj : innerCapacityObj N q = innerCapacityObj N p := by
    simp only [innerCapacityObj_apply, sharedCapacity_def, q, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  linarith

/-! ### Convexity, measurability, and chance-constraint equivalence -/

private lemma finrank_prod_fin_real (N : ℕ) :
    Module.finrank ℝ ((Fin N → ℝ) × ℝ) = N + 1 := by
  rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]

theorem continuous_innerConstraintFun (N : ℕ) (ξ : Fin N → ℝ) :
    Continuous (fun p : (Fin N → ℝ) × ℝ ↦ innerConstraintFun N p ξ) := by
  have hfn : (fun p : (Fin N → ℝ) × ℝ ↦ innerConstraintFun N p ξ) =
      fun p ↦ (∑ i : Fin N, max (ξ i - p.1 i) 0) - p.2 := by
    ext p
    simp [innerConstraintFun_apply, totalShortfall_def, shortfall_def]
  rw [hfn]
  fun_prop

theorem measurable_innerConstraintFun (N : ℕ) (p : (Fin N → ℝ) × ℝ) :
    Measurable (innerConstraintFun N p) := by
  have hfn : innerConstraintFun N p =
      fun ξ : Fin N → ℝ ↦ (∑ i : Fin N, max (ξ i - p.1 i) 0) - p.2 := by
    ext ξ
    simp [innerConstraintFun_apply, totalShortfall_def, shortfall_def]
  rw [hfn]
  fun_prop

theorem convexOn_innerCapacityObj (N : ℕ) :
    ConvexOn ℝ Set.univ (innerCapacityObj N) := by
  refine ⟨convex_univ, fun p _ q _ a b _ _ _ ↦ ?_⟩
  simp only [innerCapacityObj_apply, sharedCapacity_def, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact le_of_eq (by ring)

theorem continuous_innerCapacityObj (N : ℕ) :
    Continuous (innerCapacityObj N) := by
  have hfn : innerCapacityObj N = fun p : (Fin N → ℝ) × ℝ ↦ p.2 + ∑ i : Fin N, p.1 i := by
    ext p
    simp [innerCapacityObj_apply, sharedCapacity_def]
  rw [hfn]
  fun_prop

/-- Equivalence between `violationProb Phat (innerConstraintFun N) p ≤ 1 - α` and feasibility
of `p` for `(P-SI)` under the coordinate random vector `ξ_i(ω) = ω_i` on `Fin N → ℝ`. -/
theorem violationProb_innerConstraintFun_le_iff {N : ℕ} (Phat : Measure (Fin N → ℝ))
    [IsProbabilityMeasure Phat] {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (p : (Fin N → ℝ) × ℝ) :
    ChanceConstrained.violationProb Phat (innerConstraintFun N) p ≤ 1 - α ↔
      IsFeasibleInnerApprox Phat (fun i ω ↦ ω i) α p.1 p.2 := by
  have hm : MeasurableSet (ChanceConstrained.violationEvent (innerConstraintFun N) p) :=
    ChanceConstrained.measurableSet_violationEvent (innerConstraintFun N) p
      (measurable_innerConstraintFun N p)
  have hcompl_set :
      (ChanceConstrained.violationEvent (innerConstraintFun N) p)ᶜ =
        {ω : Fin N → ℝ | totalShortfall p.1 ω ≤ p.2} := by
    rw [ChanceConstrained.compl_violationEvent]
    ext ω
    simp [innerConstraintFun_apply]
  have hsub_eq : ENNReal.ofReal (1 - α) = 1 - ENNReal.ofReal α := by
    rw [ENNReal.ofReal_sub 1 hα.1, ENNReal.ofReal_one]
  have hcompl_prob :
      Phat (ChanceConstrained.violationEvent (innerConstraintFun N) p) =
        1 - Phat {ω : Fin N → ℝ | totalShortfall p.1 ω ≤ p.2} := by
    rw [← hcompl_set]
    have hsum :
        Phat (ChanceConstrained.violationEvent (innerConstraintFun N) p) +
          Phat (ChanceConstrained.violationEvent (innerConstraintFun N) p)ᶜ = 1 := by
      simpa using measure_add_measure_compl hm (μ := Phat)
    exact ENNReal.eq_sub_of_add_eq (measure_ne_top Phat _) hsum
  rw [ChanceConstrained.violationProb_def, isFeasibleInnerApprox_iff,
    ← ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hα.2),
    MeasureTheory.ofReal_measureReal (measure_ne_top Phat _),
    hsub_eq, hcompl_prob]
  have hle1 : Phat {ω : Fin N → ℝ | totalShortfall p.1 ω ≤ p.2} ≤ 1 :=
    (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  constructor <;> intro h
  · have hadd :
        ENNReal.ofReal α + (1 - ENNReal.ofReal α) ≤
          Phat {ω : Fin N → ℝ | totalShortfall p.1 ω ≤ p.2} + (1 - ENNReal.ofReal α) := by
      calc ENNReal.ofReal α + (1 - ENNReal.ofReal α)
          = 1 := add_tsub_cancel_of_le (ENNReal.ofReal_le_one.mpr hα.2)
        _ = Phat {ω : Fin N → ℝ | totalShortfall p.1 ω ≤ p.2} +
              (1 - Phat {ω : Fin N → ℝ | totalShortfall p.1 ω ≤ p.2}) :=
            (add_tsub_cancel_of_le hle1).symm
        _ ≤ Phat {ω : Fin N → ℝ | totalShortfall p.1 ω ≤ p.2} + (1 - ENNReal.ofReal α) :=
            add_le_add le_rfl h
    exact WithTop.le_of_add_le_add_right (ENNReal.sub_ne_top ENNReal.one_ne_top) hadd
  · exact tsub_le_tsub_left h 1

/-! ### Finite-sample complexity of the scenario inner approximation -/

private lemma prob_innerApprox_feasible_of_convex_on {N M : ℕ}
    {Xset : Set ((Fin N → ℝ) × ℝ)} (hX_conv : Convex ℝ Xset) (hX_closed : IsClosed Xset)
    (Phat : Measure (Fin N → ℝ)) [IsProbabilityMeasure Phat]
    {J : (Fin N → ℝ) × ℝ → ℝ} (hJ_conv : ConvexOn ℝ Xset J)
    (hJ_cont : ContinuousOn J Xset) {α δ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (huniq : ∀ m ≥ N + 1, ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ Phat),
      ∃ p, ChanceConstrained.IsScenarioUniqueMinimizer
        Xset J (innerConstraintFun N) D Finset.univ p)
    (htail : PaperLib.ChanceConstrained.scenarioBinomialTail M (N + 1) (1 - α) ≤ δ) :
    1 - δ ≤ (Measure.pi fun _ : Fin M ↦ Phat).real
      {D : Fin M → Fin N → ℝ |
        IsFeasibleInnerApprox Phat (fun i ω ↦ ω i) α
          (ChanceConstrained.scenarioSolution Xset J (innerConstraintFun N) D Finset.univ).1
          (ChanceConstrained.scenarioSolution Xset J (innerConstraintFun N) D
            Finset.univ).2} := by
  let _ : MeasurableSpace ((Fin N → ℝ) × ℝ) := borel ((Fin N → ℝ) × ℝ)
  have : BorelSpace ((Fin N → ℝ) × ℝ) := ⟨rfl⟩
  have hfin : Module.finrank ℝ ((Fin N → ℝ) × ℝ) = N + 1 := finrank_prod_fin_real N
  have huniq' : ∀ m ≥ Module.finrank ℝ ((Fin N → ℝ) × ℝ),
      ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ Phat),
        ∃ p, ChanceConstrained.IsScenarioUniqueMinimizer
          Xset J (innerConstraintFun N) D Finset.univ p := by
    rw [hfin]
    exact huniq
  have hε : 1 - α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hg_conv : ∀ ξ : Fin N → ℝ,
      ConvexOn ℝ Xset (fun p : (Fin N → ℝ) × ℝ ↦ innerConstraintFun N p ξ) :=
    fun ξ ↦ (convexOn_innerConstraint ξ).subset (Set.subset_univ _) hX_conv
  have hg_cont : ∀ ξ : Fin N → ℝ,
      ContinuousOn (fun p : (Fin N → ℝ) × ℝ ↦ innerConstraintFun N p ξ) Xset :=
    fun ξ ↦ (continuous_innerConstraintFun N ξ).continuousOn
  have hg_meas : ∀ p ∈ Xset, Measurable (innerConstraintFun N p) :=
    fun p _ ↦ measurable_innerConstraintFun N p
  have hbound := ChanceConstrained.prob_violationProb_gt_le_scenarioTailBound_convex
    hX_conv hX_closed hJ_conv hJ_cont hg_conv hg_cont hg_meas Phat M huniq' hε
  rw [hfin] at hbound
  have htail_eq :
      ChanceConstrained.scenarioTailBound M (N + 1) (1 - α) =
        PaperLib.ChanceConstrained.scenarioBinomialTail M (N + 1) (1 - α) := by
    rw [PaperLib.ChanceConstrained.scenarioBinomialTail_def]
    rfl
  have hbad_le : (Measure.pi fun _ : Fin M ↦ Phat).real
      {D : Fin M → Fin N → ℝ |
        1 - α < ChanceConstrained.violationProb Phat (innerConstraintFun N)
          (ChanceConstrained.scenarioSolution Xset J (innerConstraintFun N) D
            Finset.univ)} ≤ δ :=
    hbound.trans (htail_eq ▸ htail)
  have hm_joint : Measurable (Function.uncurry (innerConstraintFun N)) := by
    have heq : Function.uncurry (innerConstraintFun N) =
        Function.uncurry (ChanceConstrained.gRestr Set.univ (innerConstraintFun N)) := by
      ext ⟨p, ξ⟩
      exact (ChanceConstrained.gRestr_eq_of_mem (Set.mem_univ p) ξ).symm
    rw [heq]
    exact ChanceConstrained.measurable_uncurry_on_closed isClosed_univ
      (fun ξ ↦ (continuous_innerConstraintFun N ξ).continuousOn)
      (fun p _ ↦ measurable_innerConstraintFun N p)
  have hsol_meas : Measurable (fun D : Fin M → Fin N → ℝ ↦
      ChanceConstrained.scenarioSolution Xset J (innerConstraintFun N) D Finset.univ) :=
    ChanceConstrained.measurable_scenarioSolution_of_convex hX_conv hX_closed
      hJ_conv hJ_cont hg_conv hg_cont hg_meas Finset.univ
  have hv_meas : Measurable (fun D : Fin M → Fin N → ℝ ↦
      ChanceConstrained.violationProb Phat (innerConstraintFun N)
        (ChanceConstrained.scenarioSolution Xset J (innerConstraintFun N) D
          Finset.univ)) :=
    ChanceConstrained.measurable_violationProb_scenarioSolution Xset J
      (innerConstraintFun N) Phat hm_joint Finset.univ hsol_meas
  have hbad_meas : MeasurableSet
      {D : Fin M → Fin N → ℝ |
        1 - α < ChanceConstrained.violationProb Phat (innerConstraintFun N)
          (ChanceConstrained.scenarioSolution Xset J (innerConstraintFun N) D
            Finset.univ)} :=
    measurableSet_lt measurable_const hv_meas
  have hcompl :
      {D : Fin M → Fin N → ℝ |
        1 - α < ChanceConstrained.violationProb Phat (innerConstraintFun N)
          (ChanceConstrained.scenarioSolution Xset J (innerConstraintFun N) D
            Finset.univ)}ᶜ =
      {D : Fin M → Fin N → ℝ |
        IsFeasibleInnerApprox Phat (fun i ω ↦ ω i) α
          (ChanceConstrained.scenarioSolution Xset J (innerConstraintFun N) D Finset.univ).1
          (ChanceConstrained.scenarioSolution Xset J (innerConstraintFun N) D
            Finset.univ).2} := by
    ext D
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt,
      violationProb_innerConstraintFun_le_iff Phat ⟨hα0.le, hα1.le⟩]
  rw [← hcompl, probReal_compl_eq_one_sub hbad_meas]
  linarith

/-- Calafiore–Campi finite-sample feasibility guarantee for `scenarioInnerSolutionOn` over a
closed convex domain `Xset` under the exact Chernoff sample bound
`(2 / (1 - α)) * (N + 1 + log (1 / δ)) ≤ M`. -/
theorem scenario_innerApprox_prob_feasible_of_scenarioSampleBound_on {N M : ℕ}
    {Xset : Set ((Fin N → ℝ) × ℝ)} (hX_conv : Convex ℝ Xset) (hX_closed : IsClosed Xset)
    (Phat : Measure (Fin N → ℝ)) [IsProbabilityMeasure Phat] {α δ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (huniq : ∀ m ≥ N + 1, ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ Phat),
      ∃ p, ChanceConstrained.IsScenarioUniqueMinimizer
        Xset (innerCapacityObj N) (innerConstraintFun N) D Finset.univ p)
    (hM : (2 / (1 - α)) * ((N + 1 : ℝ) + Real.log (1 / δ)) ≤ (M : ℝ)) :
    1 - δ ≤ (Measure.pi fun _ : Fin M ↦ Phat).real
      {D | IsFeasibleInnerApprox Phat (fun i ω ↦ ω i) α
        (scenarioInnerSolutionOn N M Xset D).1 (scenarioInnerSolutionOn N M Xset D).2} := by
  have hsb : PaperLib.ChanceConstrained.scenarioSampleBound (N + 1) (1 - α) δ ≤ (M : ℝ) := by
    rw [PaperLib.ChanceConstrained.scenarioSampleBound_def]
    simpa [Nat.cast_add, Nat.cast_one] using hM
  have htail := PaperLib.ChanceConstrained.scenarioBinomialTail_le_of_scenarioSampleBound_le
    (sub_pos.mpr hα1) (by linarith) hδ0 hδ1 hsb
  exact prob_innerApprox_feasible_of_convex_on hX_conv hX_closed Phat
    ((convexOn_innerCapacityObj N).subset (Set.subset_univ _) hX_conv)
    (continuous_innerCapacityObj N).continuousOn hα0 hα1 huniq htail

private lemma scenarioBinomialTail_succ_le_of_log_bound {N M : ℕ} {α δ : ℝ}
    (hN : 1 ≤ N) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hM : (6 / (1 - α)) * (N : ℝ) * Real.log (1 / δ) ≤ (M : ℝ)) :
    PaperLib.ChanceConstrained.scenarioBinomialTail M (N + 1) (1 - α) ≤ δ := by
  have h1mα : 0 < 1 - α := sub_pos.mpr hα1
  have h2_le : (2 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
  have hlog2_le : Real.log 2 ≤ Real.log (1 / δ) := Real.log_le_log (by norm_num) h2_le
  have hhalf_le_log2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hhalf_le : (1 / 2 : ℝ) ≤ Real.log (1 / δ) := hhalf_le_log2.trans hlog2_le
  have hN_real : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hdiv_ge : (1 : ℝ) ≤ 1 / (1 - α) := (one_le_div h1mα).mpr (by linarith)
  have hM_ge_3N : 3 * (N : ℝ) ≤ (M : ℝ) := by
    have h6 : 6 * (N : ℝ) * Real.log (1 / δ) ≤ (6 / (1 - α)) * (N : ℝ) * Real.log (1 / δ) := by
      have h6_div : 6 ≤ 6 / (1 - α) := by
        rw [div_eq_mul_one_div]
        linarith
      have hNlog : 0 ≤ (N : ℝ) * Real.log (1 / δ) :=
        mul_nonneg (Nat.cast_nonneg N) (by linarith)
      rw [mul_assoc (6 : ℝ), mul_assoc (6 / (1 - α))]
      exact mul_le_mul_of_nonneg_right h6_div hNlog
    have h3 : 3 * (N : ℝ) ≤ 6 * (N : ℝ) * Real.log (1 / δ) := by
      calc 3 * (N : ℝ) = 6 * (N : ℝ) * (1 / 2) := by ring
        _ ≤ 6 * (N : ℝ) * Real.log (1 / δ) :=
          mul_le_mul_of_nonneg_left hhalf_le (by positivity)
    linarith
  have hNd_le_M : N + 1 ≤ M := by
    have hreal : ((N + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_le.mp hreal
  have hexp := PaperLib.ChanceConstrained.scenarioBinomialTail_le_exp
    (by omega : 1 ≤ N + 1) hNd_le_M h1mα.le (by linarith)
  have hM_half : 3 * (N : ℝ) * Real.log (1 / δ) ≤ (M : ℝ) * (1 - α) / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ (1 - α) / 2)
    have hsimp : (6 / (1 - α)) * (N : ℝ) * Real.log (1 / δ) * ((1 - α) / 2) =
        3 * (N : ℝ) * Real.log (1 / δ) := by
      field_simp [h1mα.ne']
      ring
    linarith
  have hN_log2 : (N : ℝ) * Real.log 2 ≤ (N : ℝ) * Real.log (1 / δ) :=
    mul_le_mul_of_nonneg_left hlog2_le (Nat.cast_nonneg N)
  have hexp_le : (((N + 1 - 1 : ℕ) : ℝ) * Real.log 2 - (M : ℝ) * (1 - α) / 2) ≤ Real.log δ := by
    have hsub : ((N + 1 - 1 : ℕ) : ℝ) = (N : ℝ) := by simp
    rw [hsub]
    simp only [one_div, Real.log_inv] at hM_half hN_log2 hhalf_le ⊢
    calc (N : ℝ) * Real.log 2 - (M : ℝ) * (1 - α) / 2
        ≤ (N : ℝ) * (-Real.log δ) - 3 * (N : ℝ) * (-Real.log δ) :=
          sub_le_sub hN_log2 hM_half
      _ = -(2 * ((N : ℝ) * (-Real.log δ))) := by ring
      _ ≤ -(-Real.log δ) := neg_le_neg (by nlinarith)
      _ = Real.log δ := neg_neg _
  calc PaperLib.ChanceConstrained.scenarioBinomialTail M (N + 1) (1 - α)
      ≤ Real.exp (((N + 1 - 1 : ℕ) : ℝ) * Real.log 2 - (M : ℝ) * (1 - α) / 2) := hexp
    _ ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr hexp_le
    _ = δ := Real.exp_log hδ0

/-- Calafiore–Campi `O((N / (1 - α)) log(1 / δ))` sample-complexity guarantee for the scenario
inner approximation over a closed convex domain `Xset`
(`results.tex:85-87`, `\cite{calafiore2006scenario}`): for
`1 ≤ N`, `0 < α < 1`, `0 < δ ≤ 1 / 2`, and `(6 / (1 - α)) * N * log(1 / δ) ≤ M`,
`scenarioInnerSolutionOn N M Xset D` is `(P-SI)`-feasible with probability at least `1 - δ`. -/
theorem scenario_innerApprox_sample_complexity_on {N M : ℕ}
    {Xset : Set ((Fin N → ℝ) × ℝ)} (hX_conv : Convex ℝ Xset) (hX_closed : IsClosed Xset)
    (Phat : Measure (Fin N → ℝ)) [IsProbabilityMeasure Phat] {α δ : ℝ}
    (hN : 1 ≤ N) (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (huniq : ∀ m ≥ N + 1, ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ Phat),
      ∃ p, ChanceConstrained.IsScenarioUniqueMinimizer
        Xset (innerCapacityObj N) (innerConstraintFun N) D Finset.univ p)
    (hM : (6 / (1 - α)) * (N : ℝ) * Real.log (1 / δ) ≤ (M : ℝ)) :
    1 - δ ≤ (Measure.pi fun _ : Fin M ↦ Phat).real
      {D | IsFeasibleInnerApprox Phat (fun i ω ↦ ω i) α
        (scenarioInnerSolutionOn N M Xset D).1 (scenarioInnerSolutionOn N M Xset D).2} :=
  prob_innerApprox_feasible_of_convex_on hX_conv hX_closed Phat
    ((convexOn_innerCapacityObj N).subset (Set.subset_univ _) hX_conv)
    (continuous_innerCapacityObj N).continuousOn hα0 hα1 huniq
    (scenarioBinomialTail_succ_le_of_log_bound hN hα0 hα1 hδ0 hδ1 hM)

/-! ### Quadratically regularized scenario approximation (unconditional uniqueness) -/

private lemma strictConvexOn_quadSum (N : ℕ) :
    StrictConvexOn ℝ Set.univ (fun p : (Fin N → ℝ) × ℝ ↦ p.2 ^ 2 + ∑ i, p.1 i ^ 2) := by
  refine ⟨convex_univ, fun p _ q _ hpq a b ha hb hab ↦ ?_⟩
  have hid : ∀ u v : ℝ, (a * u + b * v) ^ 2 =
      a * u ^ 2 + b * v ^ 2 - a * b * (u - v) ^ 2 := fun u v ↦ by
    have h1 : a * u ^ 2 + b * v ^ 2 - a * b * (u - v) ^ 2 =
        (a + b) * (a * u ^ 2 + b * v ^ 2) - a * b * (u - v) ^ 2 := by
      rw [hab, one_mul]
    rw [h1]
    ring
  have hsum : (a • p + b • q).2 ^ 2 + ∑ i, (a • p + b • q).1 i ^ 2 =
      a * (p.2 ^ 2 + ∑ i, p.1 i ^ 2) + b * (q.2 ^ 2 + ∑ i, q.1 i ^ 2) -
        a * b * ((p.2 - q.2) ^ 2 + ∑ i, (p.1 i - q.1 i) ^ 2) := by
    simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hid, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    ring
  have hdiff_pos : 0 < (p.2 - q.2) ^ 2 + ∑ i, (p.1 i - q.1 i) ^ 2 := by
    by_contra hle
    push Not at hle
    have hsum_nn : 0 ≤ ∑ i : Fin N, (p.1 i - q.1 i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hs_zero : p.2 - q.2 = 0 := by
      nlinarith [sq_nonneg (p.2 - q.2)]
    have hx_zero : ∑ i : Fin N, (p.1 i - q.1 i) ^ 2 = 0 := by
      nlinarith [sq_nonneg (p.2 - q.2)]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (p.1 i - q.1 i))] at hx_zero
    apply hpq
    refine Prod.ext (funext fun i ↦ ?_) (sub_eq_zero.mp hs_zero)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hx_zero i (Finset.mem_univ i)))
  have hpos : 0 < a * b * ((p.2 - q.2) ^ 2 + ∑ i, (p.1 i - q.1 i) ^ 2) :=
    mul_pos (mul_pos ha hb) hdiff_pos
  simp only [smul_eq_mul]
  linarith

theorem strictConvexOn_regularizedInnerObj {N : ℕ} {η : ℝ} (hη : 0 < η) :
    StrictConvexOn ℝ Set.univ (regularizedInnerObj N η) := by
  have hquad : StrictConvexOn ℝ Set.univ
      (fun p : (Fin N → ℝ) × ℝ ↦ η * (p.2 ^ 2 + ∑ i, p.1 i ^ 2)) := by
    refine ⟨convex_univ, fun p _ q _ hpq a b ha hb hab ↦ ?_⟩
    have hsc := (strictConvexOn_quadSum N).2 (Set.mem_univ p) (Set.mem_univ q) hpq ha hb hab
    simp only [smul_eq_mul] at hsc ⊢
    nlinarith
  convert (convexOn_innerCapacityObj N).add_strictConvexOn hquad using 1
  ext p
  simp [regularizedInnerObj_apply, innerCapacityObj_apply]

theorem continuous_regularizedInnerObj (N : ℕ) (η : ℝ) :
    Continuous (regularizedInnerObj N η) := by
  have hfn : regularizedInnerObj N η =
      fun p : (Fin N → ℝ) × ℝ ↦ p.2 + ∑ i : Fin N, p.1 i + η * (p.2 ^ 2 + ∑ i, p.1 i ^ 2) := by
    ext p
    simp [regularizedInnerObj_apply, sharedCapacity_def]
  rw [hfn]
  fun_prop

private lemma norm_sq_le_quadSum {N : ℕ} (p : (Fin N → ℝ) × ℝ) :
    ‖p‖ ^ 2 ≤ p.2 ^ 2 + ∑ i, p.1 i ^ 2 := by
  have hq_nn : 0 ≤ p.2 ^ 2 + ∑ i, p.1 i ^ 2 :=
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hp1_le : ‖p.1‖ ≤ Real.sqrt (p.2 ^ 2 + ∑ i, p.1 i ^ 2) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    refine (Real.le_sqrt_of_sq_le ?_).trans_eq rfl
    rw [Real.norm_eq_abs, sq_abs]
    have hi : p.1 i ^ 2 ≤ ∑ j, p.1 j ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (p.1 j)) (Finset.mem_univ i)
    linarith [sq_nonneg p.2]
  have hp2_le : ‖p.2‖ ≤ Real.sqrt (p.2 ^ 2 + ∑ i, p.1 i ^ 2) := by
    refine (Real.le_sqrt_of_sq_le ?_).trans_eq rfl
    rw [Real.norm_eq_abs, sq_abs]
    have hs_nn : 0 ≤ ∑ j : Fin N, p.1 j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hp_le : ‖p‖ ≤ Real.sqrt (p.2 ^ 2 + ∑ i, p.1 i ^ 2) := by
    rw [Prod.norm_def]
    exact max_le hp1_le hp2_le
  have hsq := pow_le_pow_left₀ (norm_nonneg p) hp_le 2
  rwa [Real.sq_sqrt hq_nn] at hsq

private lemma bddSublevel_regularizedInnerObj {N : ℕ} {η : ℝ} (hη : 0 < η) (R : ℝ) :
    Bornology.IsBounded
      {p ∈ (Set.univ : Set ((Fin N → ℝ) × ℝ)) | regularizedInnerObj N η p ≤ R} := by
  let lin : ((Fin N → ℝ) × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := innerCapacityObj N
      map_add' := fun p q ↦ by
        simp only [innerCapacityObj_apply, sharedCapacity_def, Prod.fst_add, Prod.snd_add,
          Pi.add_apply, Finset.sum_add_distrib]
        ring
      map_smul' := fun c p ↦ by
        simp only [innerCapacityObj_apply, sharedCapacity_def, Prod.smul_fst, Prod.smul_snd,
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
        ring }
  let l : ((Fin N → ℝ) × ℝ) →L[ℝ] ℝ := lin.toContinuousLinearMap
  refine ChanceConstrained.bddSublevel_of_norm_sq_le hη l 0 (fun p _ ↦ ?_) R
  have hl : l p = sharedCapacity p.1 p.2 := by rfl
  have hnorm := mul_le_mul_of_nonneg_left (norm_sq_le_quadSum p) hη.le
  rw [hl, regularizedInnerObj_apply]
  linarith

private lemma nonempty_scenarioFeasibleSet_innerConstraintFun {N M : ℕ}
    (D : Fin M → Fin N → ℝ) :
    (ChanceConstrained.scenarioFeasibleSet
      Set.univ (innerConstraintFun N) D Finset.univ).Nonempty := by
  refine ⟨(0, ∑ j : Fin M, totalShortfall 0 (D j)), Set.mem_univ _, fun j _ ↦ ?_⟩
  rw [innerConstraintFun_apply, sub_nonpos]
  exact Finset.single_le_sum (fun k _ ↦ totalShortfall_nonneg 0 (D k)) (Finset.mem_univ j)

/-- For every `η > 0` and every scenario sample `D : Fin M → Fin N → ℝ`, the `η`-regularized
scenario inner approximation admits a unique minimizer. -/
theorem exists_isScenarioUniqueMinimizer_regularizedInner {N M : ℕ} {η : ℝ}
    (hη : 0 < η) (D : Fin M → Fin N → ℝ) :
    ∃ p, ChanceConstrained.IsScenarioUniqueMinimizer
      Set.univ (regularizedInnerObj N η) (innerConstraintFun N) D Finset.univ p :=
  ChanceConstrained.exists_isScenarioUniqueMinimizer_of_strictConvexOn_of_bddSublevel
    convex_univ isClosed_univ (strictConvexOn_regularizedInnerObj hη)
    (continuous_regularizedInnerObj N η).continuousOn (bddSublevel_regularizedInnerObj hη)
    (fun ξ ↦ convexOn_innerConstraint ξ)
    (fun ξ ↦ (continuous_innerConstraintFun N ξ).continuousOn)
    (nonempty_scenarioFeasibleSet_innerConstraintFun D)

/-- For every `η > 0` and every scenario sample `D : Fin M → Fin N → ℝ`,
`scenarioInnerRegSolution N M η D` is the unique minimizer of the `η`-regularized scenario
inner approximation. -/
theorem isScenarioUniqueMinimizer_scenarioInnerRegSolution {N M : ℕ} {η : ℝ}
    (hη : 0 < η) (D : Fin M → Fin N → ℝ) :
    ChanceConstrained.IsScenarioUniqueMinimizer
      Set.univ (regularizedInnerObj N η) (innerConstraintFun N) D Finset.univ
      (scenarioInnerRegSolution N M η D) :=
  ChanceConstrained.scenarioSolution_spec (exists_isScenarioUniqueMinimizer_regularizedInner hη D)

/-- Suboptimality bound for the `η`-regularized scenario solution (`0 < η`): for any `p` feasible
for `\eqref{eq:inner-scenario}` (`IsFeasibleScenario D p.1 p.2`), the aggregate capacity of
`scenarioInnerRegSolution N M η D` exceeds `sharedCapacity p.1 p.2` by at most
`η * (p.2 ^ 2 + ∑ i, p.1 i ^ 2)`. -/
theorem sharedCapacity_scenarioInnerRegSolution_le {N M : ℕ} {η : ℝ} (hη : 0 < η)
    (D : Fin M → Fin N → ℝ) (p : (Fin N → ℝ) × ℝ) (hp : IsFeasibleScenario D p.1 p.2) :
    sharedCapacity (scenarioInnerRegSolution N M η D).1
        (scenarioInnerRegSolution N M η D).2 ≤
      sharedCapacity p.1 p.2 + η * (p.2 ^ 2 + ∑ i, p.1 i ^ 2) := by
  have huniq := isScenarioUniqueMinimizer_scenarioInnerRegSolution hη D
  have hmem :
      p ∈ ChanceConstrained.scenarioFeasibleSet Set.univ (innerConstraintFun N) D Finset.univ :=
    (mem_scenarioFeasibleSet_innerConstraintFun_iff D p).mpr hp
  have hcost := huniq.cost_le hmem
  simp only [regularizedInnerObj_apply] at hcost
  have hquad_nn : 0 ≤ η * ((scenarioInnerRegSolution N M η D).2 ^ 2 +
      ∑ i, (scenarioInnerRegSolution N M η D).1 i ^ 2) :=
    mul_nonneg hη.le (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  linarith

/-- Unconditional Calafiore–Campi `O((N / (1 - α)) log(1 / δ))` sample-complexity guarantee for
the `η`-regularized scenario solution `scenarioInnerRegSolution` (`0 < η`): holds for every
probability measure `Phat` on `Fin N → ℝ` without any almost-sure uniqueness assumption. -/
theorem scenario_innerApprox_reg_sample_complexity {N M : ℕ}
    (Phat : Measure (Fin N → ℝ)) [IsProbabilityMeasure Phat] {η α δ : ℝ}
    (hN : 1 ≤ N) (hη : 0 < η) (hα0 : 0 < α) (hα1 : α < 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hM : (6 / (1 - α)) * (N : ℝ) * Real.log (1 / δ) ≤ (M : ℝ)) :
    1 - δ ≤ (Measure.pi fun _ : Fin M ↦ Phat).real
      {D | IsFeasibleInnerApprox Phat (fun i ω ↦ ω i) α
        (scenarioInnerRegSolution N M η D).1 (scenarioInnerRegSolution N M η D).2} :=
  prob_innerApprox_feasible_of_convex_on convex_univ isClosed_univ Phat
    (strictConvexOn_regularizedInnerObj hη).convexOn
    (continuous_regularizedInnerObj N η).continuousOn hα0 hα1
    (fun _ _ ↦ Filter.Eventually.of_forall
      (exists_isScenarioUniqueMinimizer_regularizedInner hη))
    (scenarioBinomialTail_succ_le_of_log_bound hN hα0 hα1 hδ0 hδ1 hM)

/-! ### Corollaries for the shared battery sizing problem `(P-S)` -/

/-- Sample-complexity guarantee for the shared battery sizing problem `(P-S)` on a closed convex
domain `Xset` under any shortfall-minimizing allocation rule `f`: whenever
`M ≥ (6 / (1 - α₀)) * N * log(1 / δ)` with `∀ i, α_i ≤ α₀`,
`scenarioInnerSolutionOn N M Xset D` is `(P-S)`-feasible with probability at least `1 - δ`. -/
theorem scenario_shared_sample_complexity_on {N M : ℕ}
    {Xset : Set ((Fin N → ℝ) × ℝ)} (hX_conv : Convex ℝ Xset) (hX_closed : IsClosed Xset)
    (Phat : Measure (Fin N → ℝ)) [IsProbabilityMeasure Phat]
    {f : AllocationRule (Fin N)} (hf : IsShortfallMinimizing f)
    {α : Fin N → ℝ} {α₀ δ : ℝ} (hN : 1 ≤ N) (hα0 : 0 < α₀) (hα1 : α₀ < 1)
    (hα : ∀ i, α i ≤ α₀) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (huniq : ∀ m ≥ N + 1, ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ Phat),
      ∃ p, ChanceConstrained.IsScenarioUniqueMinimizer
        Xset (innerCapacityObj N) (innerConstraintFun N) D Finset.univ p)
    (hM : (6 / (1 - α₀)) * (N : ℝ) * Real.log (1 / δ) ≤ (M : ℝ)) :
    1 - δ ≤ (Measure.pi fun _ : Fin M ↦ Phat).real
      {D | IsFeasibleShared Phat (fun i ω ↦ ω i) α f
        (scenarioInnerSolutionOn N M Xset D).1 (scenarioInnerSolutionOn N M Xset D).2} := by
  have hinner := scenario_innerApprox_sample_complexity_on hX_conv hX_closed
    Phat hN hα0 hα1 hδ0 hδ1 huniq hM
  refine hinner.trans (measureReal_mono (fun D hD ↦ ?_) (measure_ne_top _ _))
  exact inner_approx_feasible hf hD hα

/-- Unconditional regularized sample-complexity guarantee for `(P-S)` under any
shortfall-minimizing allocation rule `f` and any `η > 0`. -/
theorem scenario_shared_reg_sample_complexity {N M : ℕ}
    (Phat : Measure (Fin N → ℝ)) [IsProbabilityMeasure Phat]
    {f : AllocationRule (Fin N)} (hf : IsShortfallMinimizing f)
    {α : Fin N → ℝ} {η α₀ δ : ℝ} (hN : 1 ≤ N) (hη : 0 < η) (hα0 : 0 < α₀) (hα1 : α₀ < 1)
    (hα : ∀ i, α i ≤ α₀) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hM : (6 / (1 - α₀)) * (N : ℝ) * Real.log (1 / δ) ≤ (M : ℝ)) :
    1 - δ ≤ (Measure.pi fun _ : Fin M ↦ Phat).real
      {D | IsFeasibleShared Phat (fun i ω ↦ ω i) α f
        (scenarioInnerRegSolution N M η D).1 (scenarioInnerRegSolution N M η D).2} := by
  have hinner := scenario_innerApprox_reg_sample_complexity Phat hN hη hα0 hα1 hδ0 hδ1 hM
  refine hinner.trans (measureReal_mono (fun D hD ↦ ?_) (measure_ne_top _ _))
  exact inner_approx_feasible hf hD hα

end

end Papers.arxiv_2304_10461

