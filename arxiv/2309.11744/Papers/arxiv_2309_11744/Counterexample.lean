module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ali D. Kara, "Infinite
   Horizon Average Cost Optimality Criteria for Mean-Field Control", arXiv:2309.11744,
   https://arxiv.org/abs/2309.11744, DOI: https://doi.org/10.1137/23m1603649. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11744.ModelRegularity
public import Papers.arxiv_2309_11744.MDP
public import Papers.arxiv_2309_11744.FiniteMinorization

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Example 1 (Suboptimality of Symmetric Policies) and Intended-Domain Regularity Witnesses

Formalizes Section 4.3 Example 1 of Bayraktar and Kara (`arXiv:2309.11744`,
SICON 2024, DOI `10.1137/23m1603649`), continuous `[0, 1]` non-vacuity witnesses for
`LipschitzRegularity` and `MinorizationAssumption`, and a counterexample to the literal RHS index
typo in Eq. under standard Lean axioms:

1. **Example 1 (`TwoPt`, `exF`, `exMuBar`, `exC`, `exTeamCost`, `exKernel`)**: 2-agent MDP on
   `{0, 1} ⊂ ℝ` with $x_{t+1} = u_t$, cost $W_1(\mu_{\mathbf{x}}, \frac{1}{2}\delta_0 +
   \frac{1}{2}\delta_1)$, connected to `finiteStageCost`, `vectorKernel`, and
   `finiteTransitionKernel`.
2. **Asymmetric optimality (`exG`, `exAsymmetricPolicy`)**: `averageCost = 0` and
   `discountedCost = 1 / 2` from `(exZero, exZero)`.
3. **Symmetric suboptimality (`IsSymmetricTeamPolicy`, `exAgentSymKernel`)**: every symmetric team
   policy has $t \ge 1$ cost `≥ 1 / 4`, `averageCost ≥ 1 / 4 > 0`, and
   `discountedCost ≥ 1 / 2 + β / (4 * (1 - β))`; any agent-level rule `exAgentSymKernel γ` from
   `(exZero, exZero)` has $t = 1$ cost `≥ 1 / 4`, `finiteHorizonCost ... 2 ≥ 3 / 4 > 1 / 2`, and
   `discountedCost ≥ 1 / 2 + β / 4`.
4. **Continuous `[0, 1]` witnesses and `cauchy_tv` counterexample**:
   `witness_lipschitzRegularity_Icc`, `witness_minorizationAssumption_Icc`,
   `witness_joint_regularity_minorization_Icc`, and
   `exists_teamStateKernel_tvDist_self_contraction_false`.

## Formalization Notes

`exists_teamStateKernel_tvDist_self_contraction_false` constructs a concrete `N = 1` model on
`[0, 1]` satisfying `MinorizationAssumption` and `LipschitzRegularity` where the literal repeated
`t + 1` RHS of Eq. fails at `t = 0` (the valid bound uses `t` on the RHS, as
proved in `FiniteMinorization.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2309_11744

open Filter Finset MeasureTheory PaperLib.MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Example 1 Binary Space, Model, and Exact $W_1$ Stage Cost -/

section ExampleModel

/-- Binary state and action space $\mathbb{X} = \mathbb{U} = \{0, 1\} \subset \mathbb{R}$. -/
abbrev TwoPt : Type := ↥({(0 : ℝ), 1} : Set ℝ)
/-- State/action element `0` in `TwoPt`. -/
def exZero : TwoPt := ⟨0, by simp⟩
/-- State/action element `1` in `TwoPt`. -/
def exOne : TwoPt := ⟨1, by simp⟩
lemma exZero_ne_exOne : exZero ≠ exOne := fun h ↦ by
  have := congrArg Subtype.val h; norm_num [exZero, exOne] at this
lemma twoPt_eq_zero_or_one (x : TwoPt) : x = exZero ∨ x = exOne := by
  rcases x.2 with h | h <;> [left; right] <;> exact Subtype.ext h
@[simp] lemma dist_exZero_exOne : dist exZero exOne = 1 := by
  change dist (0 : ℝ) 1 = 1; norm_num
@[simp] lemma dist_exOne_exZero : dist exOne exZero = 1 := by
  change dist (1 : ℝ) 0 = 1; norm_num

private lemma perm_finTwo_eq_one_or_swap (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  rcases h01 (σ 0) with h0 | h0 <;> [left; right] <;> ext i <;> fin_cases i
  · simp [h0]
  · exact (h01 (σ 1)).elim (fun h1 ↦ absurd (σ.injective (h1.trans h0.symm)) (by decide))
      fun h1 ↦ by simp [h1]
  · simp [h0]
  · exact (h01 (σ 1)).elim (fun h1 ↦ by simp [h1])
      fun h1 ↦ absurd (σ.injective (h1.trans h0.symm)) (by decide)

private lemma sum_twoPt (g : TwoPt → ℝ) : ∑ x : TwoPt, g x = g exZero + g exOne := by
  have hu : (Finset.univ : Finset TwoPt) = {exZero, exOne} := by
    ext x; simpa using twoPt_eq_zero_or_one x
  rw [hu, Finset.sum_pair exZero_ne_exOne]

/-- Empirical state measure $\mu_{\mathbf{x}}$ of `z : TwoPt × TwoPt`. -/
def exEmp (z : TwoPt × TwoPt) : TauCeti.WassersteinSpace 1 TwoPt :=
  empiricalMeasureToWassersteinSpace 1 ![z.1, z.2]
lemma exEmp_def :
    exEmp = fun z : TwoPt × TwoPt ↦ empiricalMeasureToWassersteinSpace 1 ![z.1, z.2] := by rfl
lemma exEmp_mem (z : TwoPt × TwoPt) : exEmp z ∈ empiricalSimplex 2 1 TwoPt := by
  rw [exEmp_def]; exact empiricalMeasureToWassersteinSpace_mem_empiricalSimplex 1 ![z.1, z.2]

/-- Joint state-action empirical measure $\Theta$ of `(z, a)` in `(TwoPt × TwoPt)²`. -/
def exJointEmp (z a : TwoPt × TwoPt) : TauCeti.WassersteinSpace 1 (TwoPt × TwoPt) :=
  empiricalMeasureToWassersteinSpace 1 ![(a.1, z.1), (a.2, z.2)]
lemma exJointEmp_def : exJointEmp = fun z a : TwoPt × TwoPt ↦
    empiricalMeasureToWassersteinSpace 1 ![(a.1, z.1), (a.2, z.2)] := by rfl
lemma exJointEmp_mem (z a : TwoPt × TwoPt) :
    exJointEmp z a ∈ empiricalSimplex 2 1 (TwoPt × TwoPt) := by
  rw [exJointEmp_def]
  exact empiricalMeasureToWassersteinSpace_mem_empiricalSimplex 1 ![(a.1, z.1), (a.2, z.2)]

/-- Target balanced distribution $\bar{\mu} = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$. -/
def exMuBar : TauCeti.WassersteinSpace 1 TwoPt :=
  empiricalMeasureToWassersteinSpace 1 ![exZero, exOne]
lemma exMuBar_def : exMuBar = empiricalMeasureToWassersteinSpace 1 ![exZero, exOne] := by rfl
lemma exMuBar_mem : exMuBar ∈ empiricalSimplex 2 1 TwoPt := by
  rw [exMuBar_def]
  exact empiricalMeasureToWassersteinSpace_mem_empiricalSimplex 1 ![exZero, exOne]
theorem coe_exMuBar_toMeasure :
    ((exMuBar : ProbabilityMeasure TwoPt) : Measure TwoPt) =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac exZero + (2⁻¹ : ℝ≥0∞) • Measure.dirac exOne := by
  rw [exMuBar_def, coe_empiricalMeasureToWassersteinSpace,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin, Fin.sum_univ_two]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Deterministic dynamics $f(x, u, \mu, w, w_0) = u$ of Example 1. -/
def exF : TwoPt → TwoPt → TauCeti.WassersteinSpace 1 TwoPt → Unit → Unit → TwoPt :=
  fun _ u _ _ _ ↦ u
lemma exF_def : exF = fun (_ : TwoPt) (u : TwoPt) (_ : TauCeti.WassersteinSpace 1 TwoPt)
    (_ _ : Unit) ↦ u := by rfl
@[simp, grind =] lemma exF_apply (x u : TwoPt) (μ : TauCeti.WassersteinSpace 1 TwoPt)
    (w w₀ : Unit) : exF x u μ w w₀ = u := by rfl
lemma measurable_exF :
    Measurable (fun q : (TwoPt × TwoPt × TauCeti.WassersteinSpace 1 TwoPt) × (Unit × Unit) ↦
      exF q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2) := by
  simp_rw [exF_apply]; exact measurable_fst.comp (measurable_snd.comp measurable_fst)

/-- Stage-wise cost $c(x, u, \mu) = W_1(\mu, \bar{\mu})$ of Example 1. -/
def exC : TwoPt → TwoPt → TauCeti.WassersteinSpace 1 TwoPt → ℝ := fun _ _ μ ↦ dist μ exMuBar
lemma exC_def :
    exC = fun (_ _ : TwoPt) (μ : TauCeti.WassersteinSpace 1 TwoPt) ↦ dist μ exMuBar := by rfl
@[simp, grind =] lemma exC_apply (x u : TwoPt) (μ : TauCeti.WassersteinSpace 1 TwoPt) :
    exC x u μ = dist μ exMuBar := by rfl

/-- State-dependent $W_1$-distance to $\bar{\mu}$ for a 2-agent configuration. -/
def exStateCost (z : TwoPt × TwoPt) : ℝ := dist (exEmp z) exMuBar
lemma exStateCost_def : exStateCost = fun z : TwoPt × TwoPt ↦ dist (exEmp z) exMuBar := by rfl
lemma exStateCost_apply (z : TwoPt × TwoPt) : exStateCost z = dist (exEmp z) exMuBar := by rfl

/-- Exact evaluation $W_1(\mu_{(z^1, z^2)}, \bar{\mu}) = \frac{1}{2}$ on `(0, 0)` and `(1, 1)`,
and `0` on `(0, 1)` and `(1, 0)`. -/
@[simp, grind =]
theorem exStateCost_eq_ite (z : TwoPt × TwoPt) :
    exStateCost z = if z.1 = z.2 then (1 / 2 : ℝ) else 0 := by
  rw [exStateCost_apply, exEmp_def, exMuBar_def,
    dist_empiricalMeasureToWassersteinSpace_one_eq_iInf_perm]
  have hmin : (⨅ σ : Equiv.Perm (Fin 2), ((2 : ℕ) : ℝ)⁻¹ *
      ∑ i : Fin 2, dist (![z.1, z.2] i) (![exZero, exOne] (σ i))) =
      min ((2 : ℝ)⁻¹ * (dist z.1 exZero + dist z.2 exOne))
          ((2 : ℝ)⁻¹ * (dist z.1 exOne + dist z.2 exZero)) :=
    le_antisymm (le_min
      ((ciInf_le (Finite.bddBelow_range _) (1 : Equiv.Perm (Fin 2))).trans_eq
        (by rw [Fin.sum_univ_two]; simp))
      ((ciInf_le (Finite.bddBelow_range _) (Equiv.swap 0 1)).trans_eq
        (by rw [Fin.sum_univ_two]; simp))) (le_ciInf fun σ ↦ by
      rcases perm_finTwo_eq_one_or_swap σ with rfl | rfl <;> rw [Fin.sum_univ_two] <;> simp)
  rw [hmin]
  rcases twoPt_eq_zero_or_one z.1 with h1 | h1 <;>
    rcases twoPt_eq_zero_or_one z.2 with h2 | h2 <;>
    simp [h1, h2, exZero_ne_exOne, exZero_ne_exOne.symm]

lemma dist_exEmp_exMuBar_eval :
    dist (exEmp (exZero, exZero)) exMuBar = 1 / 2 ∧
    dist (exEmp (exOne, exOne)) exMuBar = 1 / 2 ∧
    dist (exEmp (exZero, exOne)) exMuBar = 0 ∧
    dist (exEmp (exOne, exZero)) exMuBar = 0 := by
  simp only [← exStateCost_apply, exStateCost_eq_ite, exZero_ne_exOne, exZero_ne_exOne.symm,
    ite_true, ite_false, and_self]

/-- 2-agent team stage cost realized via `Model.finiteStageCost 2 exC`. -/
def exTeamCost (z a : TwoPt × TwoPt) : ℝ :=
  finiteStageCost 2 exC ⟨exEmp z, exEmp_mem z⟩ ⟨exJointEmp z a, exJointEmp_mem z a⟩
lemma exTeamCost_def : exTeamCost = fun z a : TwoPt × TwoPt ↦
    finiteStageCost 2 exC ⟨exEmp z, exEmp_mem z⟩ ⟨exJointEmp z a, exJointEmp_mem z a⟩ := by rfl

/-- Average-cost expansion $\frac{1}{2}(c(x^1, u^1, \mu_{\mathbf{x}}) + c(x^2, u^2,
\mu_{\mathbf{x}}))$ matching Example 1. -/
theorem exTeamCost_eq_avg (z a : TwoPt × TwoPt) :
    exTeamCost z a = (2 : ℝ)⁻¹ * (exC z.1 a.1 (exEmp z) + exC z.2 a.2 (exEmp z)) := by
  have hpair : ![(a.1, z.1), (a.2, z.2)] = fun i : Fin 2 ↦ (![a.1, a.2] i, ![z.1, z.2] i) := by
    ext i <;> fin_cases i <;> rfl
  rw [exTeamCost_def]; dsimp only; rw [finiteStageCost_apply]
  change stageCost exC (exEmp z) (exJointEmp z a) =
    (2 : ℝ)⁻¹ * (exC z.1 a.1 (exEmp z) + exC z.2 a.2 (exEmp z))
  rw [exJointEmp_def]; dsimp only
  rw [hpair, stageCost_empiricalMeasure (N := 2) exC _ ![a.1, a.2] ![z.1, z.2], Fin.sum_univ_two]
  simp

@[simp, grind =]
theorem exTeamCost_eq (z a : TwoPt × TwoPt) : exTeamCost z a = exStateCost z := by
  rw [exTeamCost_eq_avg, exC_apply, exC_apply, ← exStateCost_apply z]; ring
theorem exTeamCost_eq_ite (z a : TwoPt × TwoPt) :
    exTeamCost z a = if z.1 = z.2 then (1 / 2 : ℝ) else 0 := by
  rw [exTeamCost_eq, exStateCost_eq_ite]
lemma exTeamCost_nonneg (z a : TwoPt × TwoPt) : 0 ≤ exTeamCost z a := by
  rw [exTeamCost_eq_ite]; split_ifs <;> norm_num
lemma abs_exTeamCost_le (z a : TwoPt × TwoPt) : |exTeamCost z a| ≤ 1 / 2 := by
  rw [exTeamCost_eq_ite]; split_ifs <;> norm_num

/-- Deterministic 2-agent state transition kernel $x_{t+1} = u_t$ on `TwoPt × TwoPt`. -/
def exKernel :
    ProbabilityTheory.Kernel ((TwoPt × TwoPt) × (TwoPt × TwoPt)) (TwoPt × TwoPt) :=
  ProbabilityTheory.Kernel.deterministic Prod.snd measurable_snd
lemma exKernel_def : exKernel = ProbabilityTheory.Kernel.deterministic
    (Prod.snd : (TwoPt × TwoPt) × (TwoPt × TwoPt) → TwoPt × TwoPt) measurable_snd := by rfl
@[simp, grind =]
lemma exKernel_apply (z a : TwoPt × TwoPt) : exKernel (z, a) = Measure.dirac a := by
  rw [exKernel_def]; exact ProbabilityTheory.Kernel.deterministic_apply measurable_snd (z, a)
instance isMarkovKernel_exKernel : ProbabilityTheory.IsMarkovKernel exKernel where
  isProbabilityMeasure p := by rw [exKernel_apply p.1 p.2]; infer_instance

private lemma vectorNextState_exF (z a : TwoPt × TwoPt) :
    (fun nw : (Fin 2 → Unit) × Unit ↦ vectorNextState exF ![z.1, z.2] ![a.1, a.2] nw.1 nw.2) =
      fun _ ↦ ![a.1, a.2] := by funext _ i; simp [vectorNextState_apply]

/-- `exKernel` is the coordinate pushforward of `Model.vectorKernel` for `exF`. -/
theorem exKernel_eq_map_vectorKernel (z a : TwoPt × TwoPt) :
    (vectorKernel (Measure.dirac ()) (Measure.dirac ()) exF measurable_exF
        (![z.1, z.2], ![a.1, a.2])).map (fun x : Fin 2 → TwoPt ↦ (x 0, x 1)) =
      exKernel (z, a) := by
  rw [vectorKernel_apply, exKernel_apply,
    Measure.map_map ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
      (measurable_vectorNextState_noise measurable_exF ![z.1, z.2] ![a.1, a.2]),
    vectorNextState_exF, show ((fun x : Fin 2 → TwoPt ↦ (x 0, x 1)) ∘
      fun _ : (Fin 2 → Unit) × Unit ↦ ![a.1, a.2]) = fun _ ↦ a from
        funext fun _ ↦ Prod.ext rfl rfl,
    Measure.map_const, measure_univ, one_smul]

/-- Connection with `Model.finiteTransitionKernel`: `(μ_z, Θ_{(z,a)})` steps to `μ_a`. -/
theorem finiteTransitionKernel_exF_apply (z a : TwoPt × TwoPt) :
    finiteTransitionKernel (Measure.dirac ()) (Measure.dirac ()) exF measurable_exF
        (⟨exEmp z, exEmp_mem z⟩, ⟨exJointEmp z a, exJointEmp_mem z a⟩) =
      Measure.dirac ⟨exEmp a, exEmp_mem a⟩ := by
  have hΘ : empiricalMeasureToWassersteinSpace 1
      (fun i : Fin 2 ↦ (![a.1, a.2] i, ![z.1, z.2] i)) = exJointEmp z a := by
    rw [exJointEmp_def]; congr 1; funext i; fin_cases i <;> rfl
  rw [finiteTransitionKernel_apply_eq (Measure.dirac ()) (Measure.dirac ()) exF measurable_exF _ _
      (x := ![z.1, z.2]) (u := ![a.1, a.2]) hΘ,
    finiteKernelFromVec_apply, vectorKernel_apply, Measure.map_map
      ((measurable_empiricalMeasureToWassersteinSpace 1).subtype_mk)
      (measurable_vectorNextState_noise measurable_exF ![z.1, z.2] ![a.1, a.2])]
  simp only [Function.comp_def, vectorNextState_exF]
  rw [Measure.map_const, measure_univ, one_smul]; congr 1

end ExampleModel

/-! ### 2. Optimality of the Personalized Asymmetric Policy `exG` -/

section AsymmetricOptimal

/-- Agent 1's personalized deterministic Markov policy `g¹` of Example 1. -/
def exG1 (z : TwoPt × TwoPt) : TwoPt := z.1
/-- Agent 2's personalized deterministic Markov policy `g²` of Example 1. -/
def exG2 (z : TwoPt × TwoPt) : TwoPt := if z.1 = exZero then exOne else exZero
/-- Combined personalized policy `z ↦ (g¹ z, g² z)` of Example 1. -/
def exG (z : TwoPt × TwoPt) : TwoPt × TwoPt := (exG1 z, exG2 z)

lemma exG1_def : exG1 = fun z : TwoPt × TwoPt ↦ z.1 := by rfl
lemma exG2_def : exG2 = fun z : TwoPt × TwoPt ↦ if z.1 = exZero then exOne else exZero := by rfl
lemma exG_def : exG = fun z : TwoPt × TwoPt ↦ (exG1 z, exG2 z) := by rfl
lemma exG_eval :
    exG (exZero, exZero) = (exZero, exOne) ∧ exG (exZero, exOne) = (exZero, exOne) ∧
    exG (exOne, exZero) = (exOne, exZero) ∧ exG (exOne, exOne) = (exOne, exZero) := by
  rw [exG_def, exG1_def, exG2_def]; simp [exZero_ne_exOne.symm]
lemma exG1_ne_exG2 (z : TwoPt × TwoPt) : exG1 z ≠ exG2 z := by
  rcases twoPt_eq_zero_or_one z.1 with h | h <;> rw [exG1_def, exG2_def] <;>
    simp [h, exZero_ne_exOne, exZero_ne_exOne.symm]
lemma exStateCost_exG (z : TwoPt × TwoPt) : exStateCost (exG z) = 0 := by
  rw [exStateCost_eq_ite, exG_def]; simp [exG1_ne_exG2 z]

/-- Personalized deterministic Markov `HistoryPolicy` induced by `exG`. -/
def exAsymmetricPolicy : HistoryPolicy (TwoPt × TwoPt) (TwoPt × TwoPt) :=
  HistoryPolicy.ofMarkov exG Measurable.of_discrete
lemma exAsymmetricPolicy_def :
    exAsymmetricPolicy = HistoryPolicy.ofMarkov exG Measurable.of_discrete := by rfl

private lemma integral_stageCost_zero (π : HistoryPolicy (TwoPt × TwoPt) (TwoPt × TwoPt))
    (z₀ : TwoPt × TwoPt) :
    ∫ ω, exTeamCost (ω 0).1 (ω 0).2 ∂(policyTrajMeasure exKernel π z₀) = exStateCost z₀ := by
  simp_rw [exTeamCost_eq]
  exact integral_eval_zero_fst_policyTrajMeasure exKernel π z₀ Measurable.of_discrete

private lemma integral_stageCost_succ_eq (π : HistoryPolicy (TwoPt × TwoPt) (TwoPt × TwoPt))
    (z₀ : TwoPt × TwoPt) (t : ℕ) :
    ∫ ω, exTeamCost (ω (t + 1)).1 (ω (t + 1)).2 ∂(policyTrajMeasure exKernel π z₀) =
      ∫ ω, exStateCost (ω t).2 ∂(policyTrajMeasure exKernel π z₀) := by
  simp_rw [exTeamCost_eq]
  rw [integral_succ_fst_policyTrajMeasure exKernel π z₀ t Measurable.of_discrete (fun z ↦ by
    simpa [exTeamCost_eq] using abs_exTeamCost_le z z)]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  have hk := exKernel_apply (ω t).1 (ω t).2
  dsimp only; rw [hk]; exact integral_dirac exStateCost (ω t).2

/-- At every time `t ≥ 1`, `exAsymmetricPolicy` incurs zero expected stage cost. -/
theorem ex_asymmetric_stageCost_succ (z₀ : TwoPt × TwoPt) (t : ℕ) :
    ∫ ω, exTeamCost (ω (t + 1)).1 (ω (t + 1)).2
        ∂(policyTrajMeasure exKernel exAsymmetricPolicy z₀) = 0 := by
  rw [integral_stageCost_succ_eq]
  let F : (TwoPt × TwoPt) × (TwoPt × TwoPt) → ℝ := fun p ↦ exStateCost p.2
  change ∫ ω, F (ω t) ∂(policyTrajMeasure exKernel exAsymmetricPolicy z₀) = 0
  rw [exAsymmetricPolicy_def, HistoryPolicy.ofMarkov_eq_ofNonstationaryMarkov,
    integral_eval_ofNonstationaryMarkov_of_bound exKernel (fun _ ↦ exG)
      (fun _ ↦ Measurable.of_discrete) z₀ t Measurable.of_discrete.aestronglyMeasurable
      (C := 1 / 2) (fun p ↦ by simpa [F, exTeamCost_eq] using abs_exTeamCost_le p.2 p.2)]
  simp only [F, exStateCost_exG, integral_zero]

/-- Finite-horizon cost of `exAsymmetricPolicy` equals `exStateCost z₀` for all `T ≥ 1`. -/
theorem ex_asymmetric_finiteHorizonCost_eq (z₀ : TwoPt × TwoPt) {T : ℕ} (hT : 0 < T) :
    finiteHorizonCost exKernel exTeamCost exAsymmetricPolicy T z₀ = exStateCost z₀ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
  rw [finiteHorizonCost_def, Finset.sum_range_succ',
    Finset.sum_eq_zero (fun x _ ↦ ex_asymmetric_stageCost_succ z₀ x), zero_add,
    integral_stageCost_zero]

theorem ex_asymmetric_finiteHorizonCost_zero_zero {T : ℕ} (hT : 0 < T) :
    finiteHorizonCost exKernel exTeamCost exAsymmetricPolicy T (exZero, exZero) = 1 / 2 := by
  rw [ex_asymmetric_finiteHorizonCost_eq _ hT, exStateCost_eq_ite]; simp

/-- **Optimality of `exAsymmetricPolicy` under average cost**: `averageCost = 0`. -/
theorem ex_asymmetric_averageCost_eq_zero (z₀ : TwoPt × TwoPt) :
    averageCost exKernel exTeamCost exAsymmetricPolicy z₀ = 0 := by
  rw [averageCost_def, limsup_congr (eventually_atTop.2 ⟨1, fun T hT ↦ by
    rw [ex_asymmetric_finiteHorizonCost_eq z₀ hT]⟩)]
  simpa only [Function.comp_def, zero_mul] using
    ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
      (exStateCost z₀)).limsup_eq

/-- Discounted cost of `exAsymmetricPolicy` equals `exStateCost z₀` for any `0 ≤ β < 1`. -/
theorem ex_asymmetric_discountedCost_eq (z₀ : TwoPt × TwoPt) {β : ℝ} (_hβ₀ : 0 ≤ β)
    (_hβ₁ : β < 1) :
    discountedCost exKernel exTeamCost exAsymmetricPolicy β z₀ = exStateCost z₀ := by
  rw [discountedCost_def, tsum_eq_single 0 (fun t ht ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
    rw [ex_asymmetric_stageCost_succ, mul_zero])]
  rw [pow_zero, one_mul, integral_stageCost_zero]

theorem ex_asymmetric_discountedCost_zero_zero {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    discountedCost exKernel exTeamCost exAsymmetricPolicy β (exZero, exZero) = 1 / 2 := by
  rw [ex_asymmetric_discountedCost_eq _ hβ₀ hβ₁, exStateCost_eq_ite]; simp

/-- Every policy has nonnegative average cost in Example 1. -/
theorem ex_averageCost_nonneg (π : HistoryPolicy (TwoPt × TwoPt) (TwoPt × TwoPt))
    (z₀ : TwoPt × TwoPt) : 0 ≤ averageCost exKernel exTeamCost π z₀ := by
  rw [averageCost_def]
  refine le_limsup_of_frequently_le (Eventually.frequently (eventually_atTop.2 ⟨0, fun T _ ↦
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg T)) (by
      rw [finiteHorizonCost_def]
      exact Finset.sum_nonneg fun t _ ↦ integral_nonneg fun ω ↦ exTeamCost_nonneg _ _)⟩))
    (isBoundedUnder_le_finiteHorizonCost_div exKernel abs_exTeamCost_le π z₀)

/-- Every policy starting at `(exZero, exZero)` has discounted cost at least `1 / 2`. -/
theorem ex_discountedCost_ge_half (π : HistoryPolicy (TwoPt × TwoPt) (TwoPt × TwoPt))
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    1 / 2 ≤ discountedCost exKernel exTeamCost π β (exZero, exZero) := by
  rw [discountedCost_def]
  refine le_trans (le_of_eq ?_) ((summable_discountedCost exKernel abs_exTeamCost_le π hβ₀ hβ₁
    (exZero, exZero)).le_tsum 0 fun t _ ↦ mul_nonneg (pow_nonneg hβ₀ t)
    (integral_nonneg fun ω ↦ exTeamCost_nonneg _ _))
  rw [pow_zero, one_mul, integral_stageCost_zero, exStateCost_eq_ite]; simp

theorem ex_optAverageCost_eq_zero (z₀ : TwoPt × TwoPt) :
    optAverageCost (fun _ ↦ Set.univ) exKernel exTeamCost z₀ = 0 := by
  have : Nonempty {π : HistoryPolicy (TwoPt × TwoPt) (TwoPt × TwoPt) //
      IsAdmissiblePolicy (fun _ ↦ Set.univ) π} :=
    ⟨⟨exAsymmetricPolicy, isAdmissiblePolicy_ofMarkov _ (fun _ ↦ Set.mem_univ _)⟩⟩
  exact le_antisymm ((optAverageCost_le_of_isAdmissiblePolicy exKernel abs_exTeamCost_le
      (isAdmissiblePolicy_ofMarkov _ (fun _ ↦ Set.mem_univ _)) z₀).trans_eq
      (ex_asymmetric_averageCost_eq_zero z₀))
    (by rw [optAverageCost_def]; exact le_ciInf fun π ↦ ex_averageCost_nonneg π.1 z₀)

theorem ex_optDiscountedCost_zero_zero {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    optDiscountedCost (fun _ ↦ Set.univ) exKernel exTeamCost β (exZero, exZero) = 1 / 2 := by
  have : Nonempty {π : HistoryPolicy (TwoPt × TwoPt) (TwoPt × TwoPt) //
      IsAdmissiblePolicy (fun _ ↦ Set.univ) π} :=
    ⟨⟨exAsymmetricPolicy, isAdmissiblePolicy_ofMarkov _ (fun _ ↦ Set.mem_univ _)⟩⟩
  exact le_antisymm ((optDiscountedCost_le_of_isAdmissiblePolicy exKernel abs_exTeamCost_le
      (isAdmissiblePolicy_ofMarkov _ (fun _ ↦ Set.mem_univ _)) hβ₀ hβ₁ _).trans_eq
      (ex_asymmetric_discountedCost_zero_zero hβ₀ hβ₁))
    (by rw [optDiscountedCost_def]; exact le_ciInf fun π ↦ ex_discountedCost_ge_half π.1 hβ₀ hβ₁)

end AsymmetricOptimal

/-! ### 3. Suboptimality of All Symmetric Randomized Policies -/

section SymmetricLowerBound

private lemma integral_exStateCost_prod_self_eq (p : ProbabilityMeasure TwoPt) :
    ∫ a : TwoPt × TwoPt, exStateCost a ∂((p : Measure TwoPt).prod (p : Measure TwoPt)) =
      ((p : Measure TwoPt).real {exZero} ^ 2 + (p : Measure TwoPt).real {exOne} ^ 2) *
        (1 / 2 : ℝ) := by
  rw [MeasureTheory.integral_prod _ .of_finite]
  simp_rw [MeasureTheory.integral_fintype .of_finite, sum_twoPt, smul_eq_mul, exStateCost_eq_ite,
    exZero_ne_exOne, exZero_ne_exOne.symm, ite_true, ite_false]
  ring

private lemma measureReal_twoPt_add_eq_one (p : ProbabilityMeasure TwoPt) :
    (p : Measure TwoPt).real {exZero} + (p : Measure TwoPt).real {exOne} = 1 := by
  have h1 : (1 : ℝ) = ∫ _ : TwoPt, (1 : ℝ) ∂(p : Measure TwoPt) := by simp
  rw [MeasureTheory.integral_fintype .of_finite, sum_twoPt] at h1
  simp only [smul_eq_mul, mul_one] at h1; exact h1.symm

/-- Independent sampling `p ⊗ p` on `{0, 1}` hits the diagonal with probability `≥ 1 / 2`. -/
theorem prob_diag_ge_half (p : ProbabilityMeasure TwoPt) :
    1 / 2 ≤ ((p : Measure TwoPt).prod (p : Measure TwoPt)).real
      {a : TwoPt × TwoPt | a.1 = a.2} := by
  let D : Set (TwoPt × TwoPt) := {a | a.1 = a.2}
  have hfun : (fun a : TwoPt × TwoPt ↦ 2 * exStateCost a) = D.indicator (fun _ ↦ (1 : ℝ)) := by
    funext a; rw [exStateCost_eq_ite, Set.indicator_apply]
    simp only [D, Set.mem_ofPred_eq]; split_ifs <;> norm_num
  have hInt : ((p : Measure TwoPt).prod p).real D =
      2 * ∫ a : TwoPt × TwoPt, exStateCost a ∂((p : Measure TwoPt).prod p) := by
    rw [← integral_const_mul, hfun,
      MeasureTheory.integral_indicator_const (1 : ℝ) MeasurableSet.of_discrete, smul_eq_mul,
      mul_one]
  rw [hInt, integral_exStateCost_prod_self_eq]
  have hsum := measureReal_twoPt_add_eq_one p
  nlinarith [sq_nonneg ((p : Measure TwoPt).real {exZero} - 1 / 2)]

/-- Expected stage cost under independent identical sampling `p ⊗ p` is at least `1 / 4`. -/
theorem integral_exStateCost_prod_self_ge (p : ProbabilityMeasure TwoPt) :
    1 / 4 ≤ ∫ a : TwoPt × TwoPt, exStateCost a
      ∂((p : Measure TwoPt).prod (p : Measure TwoPt)) := by
  rw [integral_exStateCost_prod_self_eq]
  have hsum := measureReal_twoPt_add_eq_one p
  nlinarith [sq_nonneg ((p : Measure TwoPt).real {exZero} - 1 / 2)]

/-- Symmetric randomized history-dependent team policy (`g¹ = g² = g`, including randomized ones):
both agents sample independently from the same distribution `p` at every step `(n, h, z)`. -/
def IsSymmetricTeamPolicy (π : HistoryPolicy (TwoPt × TwoPt) (TwoPt × TwoPt)) : Prop :=
  (∀ z, ∃ p : ProbabilityMeasure TwoPt, π.init z = (p : Measure TwoPt).prod p) ∧
    (∀ n h z, ∃ p : ProbabilityMeasure TwoPt, π.step n (h, z) = (p : Measure TwoPt).prod p)
lemma isSymmetricTeamPolicy_def (π : HistoryPolicy (TwoPt × TwoPt) (TwoPt × TwoPt)) :
    IsSymmetricTeamPolicy π =
      ((∀ z, ∃ p : ProbabilityMeasure TwoPt, π.init z = (p : Measure TwoPt).prod p) ∧
        (∀ n h z, ∃ p : ProbabilityMeasure TwoPt,
          π.step n (h, z) = (p : Measure TwoPt).prod p)) := by rfl
@[simp, grind =]
lemma isSymmetricTeamPolicy_iff {π : HistoryPolicy (TwoPt × TwoPt) (TwoPt × TwoPt)} :
    IsSymmetricTeamPolicy π ↔
      (∀ z, ∃ p : ProbabilityMeasure TwoPt, π.init z = (p : Measure TwoPt).prod p) ∧
        (∀ n h z, ∃ p : ProbabilityMeasure TwoPt,
          π.step n (h, z) = (p : Measure TwoPt).prod p) := by rfl

/-- Every deterministic symmetric policy `z ↦ (g z, g z)` satisfies `IsSymmetricTeamPolicy`. -/
theorem isSymmetricTeamPolicy_ofMarkov_diag (g : TwoPt × TwoPt → TwoPt) :
    IsSymmetricTeamPolicy
      (HistoryPolicy.ofMarkov (fun z ↦ (g z, g z)) Measurable.of_discrete) := by
  refine ⟨fun z ↦ ⟨(⟨Measure.dirac (g z), inferInstance⟩ : ProbabilityMeasure TwoPt), ?_⟩,
    fun _ _ z ↦ ⟨(⟨Measure.dirac (g z), inferInstance⟩ : ProbabilityMeasure TwoPt), ?_⟩⟩
  · rw [HistoryPolicy.ofMarkov_init, ProbabilityTheory.Kernel.deterministic_apply]
    exact (Measure.dirac_prod_dirac).symm
  · rw [HistoryPolicy.ofMarkov_step, ProbabilityTheory.Kernel.comap_apply,
      ProbabilityTheory.Kernel.deterministic_apply]
    exact (Measure.dirac_prod_dirac).symm

/-- At every step `t ≥ 1`, any symmetric team policy `π` incurs expected stage cost `≥ 1 / 4`. -/
theorem ex_symmetric_stageCost_succ_ge {π : HistoryPolicy (TwoPt × TwoPt) (TwoPt × TwoPt)}
    (hπ : IsSymmetricTeamPolicy π) (z₀ : TwoPt × TwoPt) (t : ℕ) :
    1 / 4 ≤ ∫ ω, exTeamCost (ω (t + 1)).1 (ω (t + 1)).2 ∂(policyTrajMeasure exKernel π z₀) := by
  rw [integral_stageCost_succ_eq]
  let φ : (TwoPt × TwoPt) × (TwoPt × TwoPt) → ℝ := fun p ↦ exStateCost p.2
  have hφ_meas : Measurable φ := Measurable.of_discrete
  have hφ_bdd : ∀ p, |φ p| ≤ 1 / 2 := fun p ↦ by
    simpa [φ, exTeamCost_eq] using abs_exTeamCost_le p.2 p.2
  cases t with
  | zero =>
    change 1 / 4 ≤ ∫ ω, φ (ω 0) ∂(policyTrajMeasure exKernel π z₀)
    rw [integral_eval_zero_policyTrajMeasure exKernel π z₀ hφ_meas hφ_bdd]
    obtain ⟨p, hp⟩ := (isSymmetricTeamPolicy_iff.1 hπ).1 z₀
    rw [hp]; exact integral_exStateCost_prod_self_ge p
  | succ n =>
    change 1 / 4 ≤ ∫ ω, φ (ω (n + 1)) ∂(policyTrajMeasure exKernel π z₀)
    rw [integral_succ_policyTrajMeasure exKernel π z₀ n hφ_meas hφ_bdd]
    simp_rw [fun p : (TwoPt × TwoPt) × (TwoPt × TwoPt) ↦ exKernel_apply p.1 p.2, integral_dirac]
    have hsm : StronglyMeasurable
        (fun q : ((Finset.Iic n → (TwoPt × TwoPt) × (TwoPt × TwoPt)) × (TwoPt × TwoPt)) ×
            (TwoPt × TwoPt) ↦ φ (q.1.2, q.2)) :=
      (hφ_meas.comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
    have hint : Integrable
        (fun ω ↦ ∫ a', φ ((ω n).2, a') ∂(π.step n (Preorder.frestrictLe n ω, (ω n).2)))
        (policyTrajMeasure exKernel π z₀) :=
      Integrable.of_bound
        ((hsm.integral_kernel_prod_right' (κ := π.step n)).aestronglyMeasurable.comp_measurable
          ((Preorder.measurable_frestrictLe n).prodMk
            (measurable_snd.comp (measurable_pi_apply n))))
        (1 / 2) (Eventually.of_forall fun ω ↦ abs_integral_le_of_bound
          (π.step n (Preorder.frestrictLe n ω, (ω n).2)) fun a' ↦ hφ_bdd ((ω n).2, a'))
    calc (1 / 4 : ℝ) = ∫ _ : ℕ → (TwoPt × TwoPt) × (TwoPt × TwoPt), (1 / 4 : ℝ)
          ∂(policyTrajMeasure exKernel π z₀) := by simp
      _ ≤ _ := integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by norm_num) hint
          (Eventually.of_forall fun ω ↦ by
            obtain ⟨p, hp⟩ := (isSymmetricTeamPolicy_iff.1 hπ).2 n (Preorder.frestrictLe n ω)
              (ω n).2
            dsimp only; rw [hp]; exact integral_exStateCost_prod_self_ge p)

/-- Finite-horizon lower bound for any symmetric team policy `π` over `T ≥ 1`. -/
theorem ex_symmetric_finiteHorizonCost_ge {π : HistoryPolicy (TwoPt × TwoPt) (TwoPt × TwoPt)}
    (hπ : IsSymmetricTeamPolicy π) (z₀ : TwoPt × TwoPt) {T : ℕ} (hT : 0 < T) :
    exStateCost z₀ + ((T - 1 : ℕ) : ℝ) / 4 ≤ finiteHorizonCost exKernel exTeamCost π T z₀ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
  rw [finiteHorizonCost_def, Finset.sum_range_succ', integral_stageCost_zero, Nat.add_one_sub_one]
  have hsum : (m : ℝ) / 4 ≤ ∑ x ∈ Finset.range m,
      ∫ ω, exTeamCost (ω (x + 1)).1 (ω (x + 1)).2 ∂(policyTrajMeasure exKernel π z₀) :=
    le_trans (le_of_eq (by simp [div_eq_mul_inv]))
      (Finset.sum_le_sum fun x _ ↦ ex_symmetric_stageCost_succ_ge hπ z₀ x)
  linarith

/-- **Suboptimality of all symmetric team policies under average cost**: `averageCost ≥ 1 / 4`. -/
theorem ex_symmetric_averageCost_ge_one_fourth
    {π : HistoryPolicy (TwoPt × TwoPt) (TwoPt × TwoPt)} (hπ : IsSymmetricTeamPolicy π)
    (z₀ : TwoPt × TwoPt) : 1 / 4 ≤ averageCost exKernel exTeamCost π z₀ := by
  have h_ev : ∀ᶠ T : ℕ in Filter.atTop,
      (1 - (T : ℝ)⁻¹) / 4 ≤ (T : ℝ)⁻¹ * finiteHorizonCost exKernel exTeamCost π T z₀ := by
    refine eventually_atTop.2 ⟨1, fun T hT ↦ ?_⟩
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
    have hstate0 : 0 ≤ exStateCost z₀ := by simpa [exTeamCost_eq] using exTeamCost_nonneg z₀ z₀
    have hcast : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by rw [Nat.cast_sub hT, Nat.cast_one]
    have h1 : ((T : ℝ) - 1) / 4 ≤ finiteHorizonCost exKernel exTeamCost π T z₀ := by
      linarith [ex_symmetric_finiteHorizonCost_ge hπ z₀ hT]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hT_pos.le))
    field_simp [hT_pos.ne']
  have h_tend : Tendsto (fun T : ℕ ↦ ((1 : ℝ) - (T : ℝ)⁻¹) / 4) Filter.atTop (𝓝 (1 / 4)) := by
    have h0 : Tendsto (fun T : ℕ ↦ (1 : ℝ) - (T : ℝ)⁻¹) Filter.atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa only [sub_zero] using h0.div_const 4
  rw [averageCost_def, ← h_tend.limsup_eq]
  exact limsup_le_limsup h_ev h_tend.isBoundedUnder_ge.isCoboundedUnder_le
    (isBoundedUnder_le_finiteHorizonCost_div exKernel abs_exTeamCost_le π z₀)

/-- Strict average-cost gap: `exAsymmetricPolicy` (`0`) strictly beats every symmetric policy. -/
theorem ex_asymmetric_lt_symmetric_averageCost
    {π : HistoryPolicy (TwoPt × TwoPt) (TwoPt × TwoPt)} (hπ : IsSymmetricTeamPolicy π)
    (z₀ : TwoPt × TwoPt) :
    averageCost exKernel exTeamCost exAsymmetricPolicy z₀ <
      averageCost exKernel exTeamCost π z₀ := by
  rw [ex_asymmetric_averageCost_eq_zero]
  exact lt_of_lt_of_le (by norm_num) (ex_symmetric_averageCost_ge_one_fourth hπ z₀)

/-- **Discounted-cost lower bound for symmetric team policies** from `(0, 0)`:
`1 / 2 + β / (4 * (1 - β)) ≤ discountedCost`. -/
theorem ex_symmetric_discountedCost_ge
    {π : HistoryPolicy (TwoPt × TwoPt) (TwoPt × TwoPt)} (hπ : IsSymmetricTeamPolicy π)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    1 / 2 + β / (4 * (1 - β)) ≤ discountedCost exKernel exTeamCost π β (exZero, exZero) := by
  let a : ℕ → ℝ := fun t ↦
    β ^ t * ∫ ω, exTeamCost (ω t).1 (ω t).2 ∂(policyTrajMeasure exKernel π (exZero, exZero))
  let b : ℕ → ℝ := fun t ↦ match t with | 0 => 1 / 2 | n + 1 => (β * (1 / 4)) * β ^ n
  have ha_sum := summable_discountedCost exKernel abs_exTeamCost_le π hβ₀ hβ₁ (exZero, exZero)
  have hb_sum : Summable b :=
    (summable_nat_add_iff 1).1 ((summable_geometric_of_lt_one hβ₀ hβ₁).mul_left _)
  have hle : ∀ t, b t ≤ a t := fun t ↦ by
    cases t with
    | zero =>
      simp only [b, a, pow_zero, one_mul, integral_stageCost_zero, exStateCost_eq_ite, ite_true,
        le_refl]
    | succ n =>
      have hpow : (β * (1 / 4 : ℝ)) * β ^ n = β ^ (n + 1) * (1 / 4) := by rw [pow_succ]; ring
      dsimp only [b, a]; rw [hpow]
      exact mul_le_mul_of_nonneg_left (ex_symmetric_stageCost_succ_ge hπ (exZero, exZero) n)
        (pow_nonneg hβ₀ (n + 1))
  have hb_tsum : ∑' t : ℕ, b t = 1 / 2 + β / (4 * (1 - β)) := by
    rw [hb_sum.tsum_eq_zero_add]; dsimp only [b]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hβ₀ hβ₁]
    have h1β : 1 - β ≠ 0 := sub_ne_zero.2 hβ₁.ne'; field_simp [h1β]
  rw [← hb_tsum, discountedCost_def]; exact hb_sum.tsum_le_tsum hle ha_sum

theorem ex_asymmetric_lt_symmetric_discountedCost
    {π : HistoryPolicy (TwoPt × TwoPt) (TwoPt × TwoPt)} (hπ : IsSymmetricTeamPolicy π)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    discountedCost exKernel exTeamCost exAsymmetricPolicy β (exZero, exZero) <
      discountedCost exKernel exTeamCost π β (exZero, exZero) := by
  rw [ex_asymmetric_discountedCost_zero_zero hβ₀.le hβ₁]
  have hpos : 0 < β / (4 * (1 - β)) := div_pos hβ₀ (by linarith)
  linarith [ex_symmetric_discountedCost_ge hπ hβ₀.le hβ₁]

/-- Symmetric agent-level randomized Markov kernel induced by `γ(· | x^i, μ)`. -/
def exAgentSymKernel
    (γ : TwoPt → TauCeti.WassersteinSpace 1 TwoPt → ProbabilityMeasure TwoPt) :
    ProbabilityTheory.Kernel (TwoPt × TwoPt) (TwoPt × TwoPt) where
  toFun z := (γ z.1 (exEmp z) : Measure TwoPt).prod (γ z.2 (exEmp z) : Measure TwoPt)
  measurable' := Measurable.of_discrete
lemma exAgentSymKernel_def
    (γ : TwoPt → TauCeti.WassersteinSpace 1 TwoPt → ProbabilityMeasure TwoPt) :
    (exAgentSymKernel γ : (TwoPt × TwoPt) → Measure (TwoPt × TwoPt)) =
      fun z ↦ (γ z.1 (exEmp z) : Measure TwoPt).prod (γ z.2 (exEmp z) : Measure TwoPt) := by rfl
@[simp, grind =]
lemma exAgentSymKernel_apply
    (γ : TwoPt → TauCeti.WassersteinSpace 1 TwoPt → ProbabilityMeasure TwoPt)
    (z : TwoPt × TwoPt) :
    exAgentSymKernel γ z =
      (γ z.1 (exEmp z) : Measure TwoPt).prod (γ z.2 (exEmp z) : Measure TwoPt) := by rfl
instance isMarkovKernel_exAgentSymKernel
    (γ : TwoPt → TauCeti.WassersteinSpace 1 TwoPt → ProbabilityMeasure TwoPt) :
    ProbabilityTheory.IsMarkovKernel (exAgentSymKernel γ) where
  isProbabilityMeasure z := by rw [exAgentSymKernel_apply]; infer_instance

/-- From `(x, x)`, any agent-level symmetric rule `γ(· | x^i, μ)` incurs `t = 1` cost
at least `1 / 4`. -/
theorem ex_agentSym_stageCost_one_ge
    (γ : TwoPt → TauCeti.WassersteinSpace 1 TwoPt → ProbabilityMeasure TwoPt) (x : TwoPt) :
    1 / 4 ≤ ∫ ω, exTeamCost (ω 1).1 (ω 1).2
      ∂(policyTrajMeasure exKernel (HistoryPolicy.ofKernel (exAgentSymKernel γ)) (x, x)) := by
  let π := HistoryPolicy.ofKernel (exAgentSymKernel γ)
  rw [integral_stageCost_succ_eq]
  let φ : (TwoPt × TwoPt) × (TwoPt × TwoPt) → ℝ := fun p ↦ exStateCost p.2
  change 1 / 4 ≤ ∫ ω, φ (ω 0) ∂(policyTrajMeasure exKernel π (x, x))
  rw [integral_eval_zero_policyTrajMeasure exKernel π (x, x) Measurable.of_discrete
    (fun p ↦ by simpa [φ, exTeamCost_eq] using abs_exTeamCost_le p.2 p.2)]
  simp only [π, HistoryPolicy.ofKernel_init, exAgentSymKernel_apply]
  exact integral_exStateCost_prod_self_ge (γ x (exEmp (x, x)))

/-- Finite-horizon `T = 2` suboptimality from `(0, 0)` for any agent-level symmetric rule. -/
theorem ex_agentSym_finiteHorizonCost_two_ge
    (γ : TwoPt → TauCeti.WassersteinSpace 1 TwoPt → ProbabilityMeasure TwoPt) :
    3 / 4 ≤ finiteHorizonCost exKernel exTeamCost
      (HistoryPolicy.ofKernel (exAgentSymKernel γ)) 2 (exZero, exZero) := by
  rw [finiteHorizonCost_def, Finset.sum_range_succ, Finset.sum_range_one,
    integral_stageCost_zero, exStateCost_eq_ite]
  simp only [ite_true]; linarith [ex_agentSym_stageCost_one_ge γ exZero]

/-- Discounted-cost lower bound from `(0, 0)` for any agent-level symmetric rule
`γ(· | x^i, μ)`. -/
theorem ex_agentSym_discountedCost_ge
    (γ : TwoPt → TauCeti.WassersteinSpace 1 TwoPt → ProbabilityMeasure TwoPt)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    1 / 2 + β / 4 ≤ discountedCost exKernel exTeamCost
      (HistoryPolicy.ofKernel (exAgentSymKernel γ)) β (exZero, exZero) := by
  let π := HistoryPolicy.ofKernel (exAgentSymKernel γ)
  have hsum2 := (summable_discountedCost exKernel abs_exTeamCost_le π hβ₀ hβ₁
    (exZero, exZero)).sum_le_tsum (Finset.range 2) fun t _ ↦
    mul_nonneg (pow_nonneg hβ₀ t) (integral_nonneg fun ω ↦ exTeamCost_nonneg _ _)
  rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_mul, pow_one,
    integral_stageCost_zero, exStateCost_eq_ite] at hsum2
  simp only [ite_true] at hsum2; rw [discountedCost_def]
  linarith [mul_le_mul_of_nonneg_left (ex_agentSym_stageCost_one_ge γ exZero) hβ₀]

theorem ex_asymmetric_lt_agentSym_discountedCost
    (γ : TwoPt → TauCeti.WassersteinSpace 1 TwoPt → ProbabilityMeasure TwoPt)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    discountedCost exKernel exTeamCost exAsymmetricPolicy β (exZero, exZero) <
      discountedCost exKernel exTeamCost (HistoryPolicy.ofKernel (exAgentSymKernel γ)) β
        (exZero, exZero) := by
  rw [ex_asymmetric_discountedCost_zero_zero hβ₀.le hβ₁]
  have hpos : 0 < β / 4 := div_pos hβ₀ (by norm_num)
  linarith [ex_agentSym_discountedCost_ge γ hβ₀.le hβ₁]

/-- At `(0, 0)`, $\Theta^* = \frac{1}{2}\delta_{(0,0)} + \frac{1}{2}\delta_{(1,0)}$ belongs to
$U_2(\delta_0)$ and transitions deterministically to $\bar{\mu}$. -/
theorem exOptJointAtZero_mem_finiteAdmissibleActions :
    (⟨exJointEmp (exZero, exZero) (exZero, exOne),
        exJointEmp_mem (exZero, exZero) (exZero, exOne)⟩ :
        ↥(empiricalSimplex 2 1 (TwoPt × TwoPt))) ∈
      finiteAdmissibleActions 2 ⟨exEmp (exZero, exZero), exEmp_mem (exZero, exZero)⟩ ∧
    finiteTransitionKernel (Measure.dirac ()) (Measure.dirac ()) exF measurable_exF
        (⟨exEmp (exZero, exZero), exEmp_mem (exZero, exZero)⟩,
          ⟨exJointEmp (exZero, exZero) (exZero, exOne),
            exJointEmp_mem (exZero, exZero) (exZero, exOne)⟩) =
      Measure.dirac ⟨exMuBar, exMuBar_mem⟩ := by
  refine ⟨?_, finiteTransitionKernel_exF_apply (exZero, exZero) (exZero, exOne)⟩
  rw [mem_finiteAdmissibleActions_iff]; dsimp only; rw [exJointEmp_def, exEmp_def]; dsimp only
  rw [show ![(exZero, exZero), (exOne, exZero)] =
      fun i : Fin 2 ↦ (![exZero, exOne] i, ![exZero, exZero] i) from by
        ext i <;> fin_cases i <;> rfl,
    sndMarginal_empiricalMeasureToWassersteinSpace]

end SymmetricLowerBound

/-! ### 4. Intended-Domain Continuous `[0, 1]` Non-Vacuity Witnesses -/

section ContinuousWitnesses

/-- Compact unit interval `[0, 1]` as a canonical continuous Polish metric Borel space. -/
abbrev UnitInterval : Type := ↥(Set.Icc (0 : ℝ) 1)

/-- Mean value $\int_{[0, 1]} y\,\mu(dy)$ on `TauCeti.WassersteinSpace 1 UnitInterval`. -/
def witMean (μ : TauCeti.WassersteinSpace 1 UnitInterval) : ℝ :=
  ∫ y : UnitInterval, (y : ℝ) ∂((μ : ProbabilityMeasure UnitInterval) : Measure UnitInterval)
lemma witMean_def : witMean = fun μ : TauCeti.WassersteinSpace 1 UnitInterval ↦
    ∫ y : UnitInterval, (y : ℝ) ∂((μ : ProbabilityMeasure UnitInterval) : Measure UnitInterval) :=
  by rfl

private lemma integrable_coe_unitInterval (μ : TauCeti.WassersteinSpace 1 UnitInterval) :
    Integrable (fun y : UnitInterval ↦ (y : ℝ))
      ((μ : ProbabilityMeasure UnitInterval) : Measure UnitInterval) :=
  Integrable.of_bound continuous_subtype_val.measurable.aestronglyMeasurable 1
    (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs, abs_of_nonneg y.2.1]; exact y.2.2)

lemma witMean_mem_Icc (μ : TauCeti.WassersteinSpace 1 UnitInterval) :
    witMean μ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun y ↦ y.2.1, ?_⟩
  simpa [witMean_def] using
    integral_mono (integrable_coe_unitInterval μ) (integrable_const (1 : ℝ)) fun y ↦ y.2.2

lemma abs_witMean_sub_le (μ μ' : TauCeti.WassersteinSpace 1 UnitInterval) :
    |witMean μ - witMean μ'| ≤ dist μ μ' := by
  have hle : ∀ ν₁ ν₂ : TauCeti.WassersteinSpace 1 UnitInterval,
      witMean ν₁ - witMean ν₂ ≤ dist ν₁ ν₂ := fun ν₁ ν₂ ↦ by
    have hLip : LipschitzWith 1 (fun y : UnitInterval ↦ (y : ℝ)) :=
      LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by rw [NNReal.coe_one, one_mul]; rfl
    rw [dist_edist, TauCeti.WassersteinSpace.edist_def]
    exact (ENNReal.ofReal_le_iff_le_toReal
      (TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist ν₁ ν₂)).1
      (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hLip
        (integrable_coe_unitInterval ν₁) (integrable_coe_unitInterval ν₂))
  exact abs_sub_le_iff.2 ⟨hle μ μ', by rw [dist_comm]; exact hle μ' μ⟩

lemma continuous_witMean : Continuous witMean :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun μ μ' ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq]; exact abs_witMean_sub_le μ μ').continuous

/-- Fair Bernoulli noise law `witPw` on `Bool`. -/
def witPw : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
/-- Fair Bernoulli common noise law `witP0` on `Bool`. -/
abbrev witP0 : Measure Bool := witPw
/-- Minorizing common-noise event `witB = {true}` with `witP0.real witB = 1 / 2`. -/
def witB : Set Bool := {true}
/-- Nontrivial minorizing measure `witPi = (1 / 2) δ_{1 / 2}` on `UnitInterval`. -/
def witPi : Measure UnitInterval := (2⁻¹ : ℝ≥0∞) • Measure.dirac ⟨1 / 2, by norm_num⟩
lemma witPw_def :
    witPw = (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true := by rfl
lemma witB_def : witB = ({true} : Set Bool) := by rfl
lemma witPi_def :
    witPi = (2⁻¹ : ℝ≥0∞) • Measure.dirac (⟨1 / 2, by norm_num⟩ : UnitInterval) := by rfl
instance isProbabilityMeasure_witPw : IsProbabilityMeasure witPw := ⟨by
  rw [witPw_def]; simp [ENNReal.inv_two_add_inv_two]⟩

/-- Contractive linear-mean-field dynamics on `[0, 1]` with `1 / 2`-reset on `w₀ && w`. -/
def witF (x u : UnitInterval) (μ : TauCeti.WassersteinSpace 1 UnitInterval) (w w₀ : Bool) :
    UnitInterval :=
  if w₀ && w then ⟨1 / 2, by norm_num⟩
  else ⟨(1 / 6 : ℝ) * ((x : ℝ) + (u : ℝ) + witMean μ), by
    have hμ := witMean_mem_Icc μ
    constructor <;> linarith [x.2.1, x.2.2, u.2.1, u.2.2, hμ.1, hμ.2]⟩

/-- Lipschitz stage cost `c(x, u, μ) = x + u + ∫ y μ(dy)` on `[0, 1]` with `Kc = 1`. -/
def witC (x u : UnitInterval) (μ : TauCeti.WassersteinSpace 1 UnitInterval) : ℝ :=
  (x : ℝ) + (u : ℝ) + witMean μ

lemma witF_def :
    witF = fun (x u : UnitInterval) (μ : TauCeti.WassersteinSpace 1 UnitInterval) (w w₀ : Bool) ↦
      if w₀ && w then ⟨1 / 2, by norm_num⟩
      else ⟨(1 / 6 : ℝ) * ((x : ℝ) + (u : ℝ) + witMean μ), by
        have hμ := witMean_mem_Icc μ
        constructor <;> linarith [x.2.1, x.2.2, u.2.1, u.2.2, hμ.1, hμ.2]⟩ := by rfl
lemma witC_def : witC = fun (x u : UnitInterval) (μ : TauCeti.WassersteinSpace 1 UnitInterval) ↦
    (x : ℝ) + (u : ℝ) + witMean μ := by rfl
@[simp, grind =]
lemma witC_apply (x u : UnitInterval) (μ : TauCeti.WassersteinSpace 1 UnitInterval) :
    witC x u μ = (x : ℝ) + (u : ℝ) + witMean μ := by rfl

lemma measurable_witF :
    Measurable (fun q : (UnitInterval × UnitInterval × TauCeti.WassersteinSpace 1 UnitInterval) ×
        (Bool × Bool) ↦ witF q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2) := by
  have : BorelSpace (TauCeti.WassersteinSpace 1 UnitInterval) := borelSpace_wassersteinSpace_one
  have : PolishSpace (TauCeti.WassersteinSpace 1 UnitInterval) := polishSpace_wassersteinSpace_one
  have hlin : Continuous (fun q : (UnitInterval × UnitInterval ×
      TauCeti.WassersteinSpace 1 UnitInterval) × (Bool × Bool) ↦
      (⟨(1 / 6 : ℝ) * ((q.1.1 : ℝ) + (q.1.2.1 : ℝ) + witMean q.1.2.2), by
        have hμ := witMean_mem_Icc q.1.2.2
        constructor <;> linarith [q.1.1.2.1, q.1.1.2.2, q.1.2.1.2.1, q.1.2.1.2.2, hμ.1, hμ.2]⟩ :
        UnitInterval)) :=
    Continuous.subtype_mk (continuous_const.mul
      (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).add
        (continuous_subtype_val.comp
          (continuous_fst.comp (continuous_snd.comp continuous_fst)))).add
        (continuous_witMean.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))))) _
  have hcond : MeasurableSet {q : (UnitInterval × UnitInterval ×
      TauCeti.WassersteinSpace 1 UnitInterval) × (Bool × Bool) | (q.2.2 && q.2.1) = true} :=
    ((Measurable.of_discrete (f := fun p : Bool × Bool ↦ p.2 && p.1)).comp measurable_snd)
      (measurableSet_singleton true)
  have heq : (fun q : (UnitInterval × UnitInterval × TauCeti.WassersteinSpace 1 UnitInterval) ×
      (Bool × Bool) ↦ witF q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2) = fun q ↦
      if (q.2.2 && q.2.1) = true then (⟨1 / 2, by norm_num⟩ : UnitInterval)
      else ⟨(1 / 6 : ℝ) * ((q.1.1 : ℝ) + (q.1.2.1 : ℝ) + witMean q.1.2.2), by
        have hμ := witMean_mem_Icc q.1.2.2
        constructor <;> linarith [q.1.1.2.1, q.1.1.2.2, q.1.2.1.2.1, q.1.2.1.2.2, hμ.1, hμ.2]⟩ :=
    by funext q; rw [witF_def]
  rw [heq]; exact Measurable.ite hcond measurable_const hlin.measurable

private lemma abs_witC_sub_le (x x' u u' : UnitInterval)
    (μ μ' : TauCeti.WassersteinSpace 1 UnitInterval) :
    |((x : ℝ) + (u : ℝ) + witMean μ) - ((x' : ℝ) + (u' : ℝ) + witMean μ')| ≤
      dist x x' + dist u u' + dist μ μ' := by
  have hsub : ((x : ℝ) + (u : ℝ) + witMean μ) - ((x' : ℝ) + (u' : ℝ) + witMean μ') =
      (((x : ℝ) - x') + ((u : ℝ) - u')) + (witMean μ - witMean μ') := by ring
  have h1 := abs_add_le ((x : ℝ) - x') ((u : ℝ) - u')
  have h2 := abs_add_le (((x : ℝ) - x') + ((u : ℝ) - u')) (witMean μ - witMean μ')
  have h3 := abs_witMean_sub_le μ μ'
  simp only [Subtype.dist_eq, Real.dist_eq] at *
  rw [hsub]; linarith

/-- Non-degenerate `[0, 1]` witness for `LipschitzRegularity` (`Kf = 1 / 6`, `Kc = 1`). -/
theorem witness_lipschitzRegularity_Icc :
    LipschitzRegularity witF witC (1 / 6) 1 ∧ (0 : ℝ) < 1 / 6 ∧
      ∀ x : UnitInterval, 0 < (x : ℝ) →
        0 < witC x x (TauCeti.WassersteinSpace.mk
          (⟨Measure.dirac x, inferInstance⟩ : ProbabilityMeasure UnitInterval)
          (TauCeti.hasFiniteMoment_dirac 1 x)) := by
  refine ⟨⟨by norm_num, by norm_num, ?_, by norm_num, fun x x' u u' μ μ' ↦ ?_⟩,
    by norm_num, fun x hx ↦ ?_⟩
  · intro x x' u u' μ μ' w w₀
    rw [witF_def]; dsimp only
    by_cases h : (w₀ && w) = true
    · simp only [h, ↓reduceIte, dist_self]
      exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg dist_nonneg dist_nonneg) dist_nonneg)
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      change |(1 / 6 : ℝ) * ((x : ℝ) + (u : ℝ) + witMean μ) -
          (1 / 6 : ℝ) * ((x' : ℝ) + (u' : ℝ) + witMean μ')| ≤
        (1 / 6 : ℝ) * (dist x x' + dist u u' + dist μ μ')
      rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num)]
      exact mul_le_mul_of_nonneg_left (abs_witC_sub_le x x' u u' μ μ') (by norm_num)
  · rw [witC_apply, witC_apply, one_mul]; exact abs_witC_sub_le x x' u u' μ μ'
  · rw [witC_apply, witMean_def]; dsimp only
    have hcoe : ((TauCeti.WassersteinSpace.mk
        (⟨Measure.dirac x, inferInstance⟩ : ProbabilityMeasure UnitInterval)
        (TauCeti.hasFiniteMoment_dirac 1 x) : ProbabilityMeasure UnitInterval) :
        Measure UnitInterval) = Measure.dirac x :=
      congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)
    rw [hcoe, integral_dirac]; linarith

/-- Non-degenerate `[0, 1]` witness for `MinorizationAssumption` with `witP0.real witB = 1 / 2`
and `witPi.real Set.univ = 1 / 2`. -/
theorem witness_minorizationAssumption_Icc :
    MinorizationAssumption witPw witP0 witF witPi witB ∧
      0 < witP0.real witB ∧ witP0.real witB < 1 ∧
      0 < witPi.real Set.univ ∧ witPi.real Set.univ < 1 := by
  have hP0_val : witP0 witB = 2⁻¹ := by
    change witPw witB = 2⁻¹; rw [witPw_def, witB_def]; simp [Measure.dirac_apply']
  have hPi_val : witPi Set.univ = 2⁻¹ := by rw [witPi_def]; simp
  have hMin : MinorizationAssumption witPw witP0 witF witPi witB := by
    refine ⟨by rw [hPi_val]; norm_num, by rw [witB_def]; exact measurableSet_singleton true,
      by rw [hP0_val]; norm_num, fun x u μ w₀ hw₀ ↦ Measure.le_iff.2 fun s hs ↦ ?_⟩
    rw [witB_def, Set.mem_singleton_iff] at hw₀; subst hw₀
    rw [agentKernel_apply, Measure.map_apply Measurable.of_discrete hs, witPw_def, add_apply,
      smul_apply, smul_apply, Measure.dirac_apply' _ (Measurable.of_discrete hs),
      Measure.dirac_apply' _ (Measurable.of_discrete hs)]
    have htrue : witF x u μ true true = ⟨1 / 2, by norm_num⟩ := by rw [witF_def]; simp
    rw [show witPi s = (2⁻¹ : ℝ≥0∞) • s.indicator 1 ⟨1 / 2, by norm_num⟩ from by
      rw [witPi_def, smul_apply, Measure.dirac_apply' _ hs]]
    refine le_add_of_nonneg_of_le zero_le ?_; rw [smul_eq_mul]
    by_cases hmem : (⟨1 / 2, by norm_num⟩ : UnitInterval) ∈ s
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (show true ∈ _ from by
        simpa [Set.mem_preimage, htrue] using hmem)]; simp
    · rw [Set.indicator_of_notMem hmem, mul_zero]; exact zero_le
  have hP0_real : witP0.real witB = 1 / 2 := by rw [measureReal_def, hP0_val]; norm_num
  have hPi_real : witPi.real Set.univ = 1 / 2 := by rw [measureReal_def, hPi_val]; norm_num
  refine ⟨hMin, by rw [hP0_real, hPi_real]; norm_num⟩

/-- Joint `[0, 1]` non-vacuity witness for `LipschitzRegularity`, `MinorizationAssumption`,
measurability of `witF`, nontrivial constants, and strictly positive `stageCost`. -/
theorem witness_joint_regularity_minorization_Icc :
    ∃ (μ : TauCeti.WassersteinSpace 1 UnitInterval)
      (Θ : TauCeti.WassersteinSpace 1 (UnitInterval × UnitInterval)),
      LipschitzRegularity witF witC (1 / 6) 1 ∧
      MinorizationAssumption witPw witP0 witF witPi witB ∧
      Measurable (fun q :
        (UnitInterval × UnitInterval × TauCeti.WassersteinSpace 1 UnitInterval) × (Bool × Bool) ↦
        witF q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2) ∧
      (0 : ℝ) < 1 / 6 ∧
      0 < witP0.real witB ∧ witP0.real witB < 1 ∧
      0 < witPi.real Set.univ ∧ witPi.real Set.univ < 1 ∧
      0 < stageCost witC μ Θ := by
  let x₀ : UnitInterval := ⟨1 / 2, by norm_num⟩
  let μ₀ : TauCeti.WassersteinSpace 1 UnitInterval :=
    TauCeti.WassersteinSpace.mk (⟨Measure.dirac x₀, inferInstance⟩ : ProbabilityMeasure _)
      (TauCeti.hasFiniteMoment_dirac 1 x₀)
  let Θ₀ : TauCeti.WassersteinSpace 1 (UnitInterval × UnitInterval) :=
    TauCeti.WassersteinSpace.mk (⟨Measure.dirac (x₀, x₀), inferInstance⟩ : ProbabilityMeasure _)
      (TauCeti.hasFiniteMoment_dirac 1 (x₀, x₀))
  have hLip := witness_lipschitzRegularity_Icc
  have hMin := witness_minorizationAssumption_Icc
  refine ⟨μ₀, Θ₀, hLip.1, hMin.1, measurable_witF, hLip.2.1, hMin.2.1, hMin.2.2.1,
    hMin.2.2.2.1, hMin.2.2.2.2, ?_⟩
  have hcoe : ((Θ₀ : ProbabilityMeasure (UnitInterval × UnitInterval)) :
      Measure (UnitInterval × UnitInterval)) = Measure.dirac (x₀, x₀) :=
    congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)
  rw [stageCost_apply, hcoe, integral_dirac]; exact hLip.2.2 x₀ (by norm_num [x₀])

/-- **Counterexample to the literal RHS index `t + 1` in Eq.**: on the
continuous `[0, 1]` model `(witPw, witP0, witF, witPi, witB)` with `N = 1` (satisfying both
`MinorizationAssumption` and `LipschitzRegularity`), there exist a stationary policy `γ` and
initial distributions `μ₁, μ₂` such that for
`α := 1 - finiteMinorizationConstant witP0 witPi witB 1 < 1` and
`Q := teamStateKernel witPw witP0 witF measurable_witF γ`, `tvDist (Q ∘ₘ μ₁) (Q ∘ₘ μ₂) > 0`,
so the literal inequality `tvDist (Q ∘ₘ μ₁) (Q ∘ₘ μ₂) ≤ α * tvDist (Q ∘ₘ μ₁) (Q ∘ₘ μ₂)` fails
at `t = 0` (the valid contraction uses `t` on the RHS, proved in
`teamStateKernel_tvDist_contraction`). -/
theorem exists_teamStateKernel_tvDist_self_contraction_false :
    let x₀ : UnitInterval := ⟨0, by norm_num⟩
    let x₁ : UnitInterval := ⟨1, by norm_num⟩
    let y₀ : Fin 1 → UnitInterval := fun _ ↦ x₀
    let y₁ : Fin 1 → UnitInterval := fun _ ↦ x₁
    let γ : ProbabilityTheory.Kernel (Fin 1 → UnitInterval) (Fin 1 → UnitInterval) :=
      ProbabilityTheory.Kernel.const _ (Measure.dirac y₀)
    let Q := teamStateKernel witPw witP0 witF measurable_witF γ
    let α := 1 - finiteMinorizationConstant witP0 witPi witB 1
    let μ₁ : Measure (Fin 1 → UnitInterval) := Measure.dirac y₀
    let μ₂ : Measure (Fin 1 → UnitInterval) := Measure.dirac y₁
    MinorizationAssumption witPw witP0 witF witPi witB ∧
      α < 1 ∧
      0 < tvDist (Q ∘ₘ μ₁) (Q ∘ₘ μ₂) ∧
      ¬ (tvDist (Q ∘ₘ μ₁) (Q ∘ₘ μ₂) ≤ α * tvDist (Q ∘ₘ μ₁) (Q ∘ₘ μ₂)) := by
  let x₀ : UnitInterval := ⟨0, by norm_num⟩
  let x₁ : UnitInterval := ⟨1, by norm_num⟩
  let y₀ : Fin 1 → UnitInterval := fun _ ↦ x₀
  let y₁ : Fin 1 → UnitInterval := fun _ ↦ x₁
  let γ : ProbabilityTheory.Kernel (Fin 1 → UnitInterval) (Fin 1 → UnitInterval) :=
    ProbabilityTheory.Kernel.const _ (Measure.dirac y₀)
  let Q := teamStateKernel witPw witP0 witF measurable_witF γ
  let α := 1 - finiteMinorizationConstant witP0 witPi witB 1
  let μ₁ : Measure (Fin 1 → UnitInterval) := Measure.dirac y₀
  let μ₂ : Measure (Fin 1 → UnitInterval) := Measure.dirac y₁
  have hMin : MinorizationAssumption witPw witP0 witF witPi witB :=
    witness_minorizationAssumption_Icc.1
  have hα_lt : α < 1 := sub_lt_self 1 (finiteMinorizationConstant_pos hMin 1).1
  have hy₀_sing : MeasurableSet ({y₀} : Set (Fin 1 → UnitInterval)) := measurableSet_singleton y₀
  have hQ_eval : ∀ y : Fin 1 → UnitInterval,
      Q y {y₀} = ∫⁻ w₀ : Bool,
        (Measure.pi fun _ : Fin 1 ↦ witPw) {w | vectorNextState witF y y₀ w w₀ = y₀} ∂witP0 := by
    intro y
    dsimp only [Q]
    rw [teamStateKernel_apply, ProbabilityTheory.Kernel.comp_apply' _ _ _ hy₀_sing,
      ProbabilityTheory.Kernel.lintegral_id_prod
        ((vectorKernel witPw witP0 witF measurable_witF).measurable_coe hy₀_sing)]
    simp only [γ, ProbabilityTheory.Kernel.const_apply]
    have hm_dirac : Measurable (fun b : Fin 1 → UnitInterval ↦
        (vectorKernel witPw witP0 witF measurable_witF (y, b)) {y₀}) :=
      ((vectorKernel witPw witP0 witF measurable_witF).measurable_coe hy₀_sing).comp
        measurable_prodMk_left
    rw [lintegral_dirac' (f := fun b ↦
          (vectorKernel witPw witP0 witF measurable_witF (y, b)) {y₀}) y₀ hm_dirac,
      vectorKernel_apply,
      Measure.map_apply (measurable_vectorNextState_noise measurable_witF y y₀) hy₀_sing,
      Measure.prod_apply_symm ((measurable_vectorNextState_noise measurable_witF y y₀) hy₀_sing)]
    rfl
  have h_emp_zero :
      witMean (empiricalMeasureToWassersteinSpace 1 y₀) = 0 := by
    rw [witMean_def]
    dsimp only
    rw [coe_empiricalMeasureToWassersteinSpace,
      TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin,
      Nat.cast_one, inv_one, Finset.univ_unique, Finset.sum_singleton, one_smul, integral_dirac]
  have h_half_le : (2⁻¹ : ℝ≥0∞) ≤ (Q ∘ₘ μ₁) {y₀} := by
    rw [Measure.bind_apply hy₀_sing Q.aemeasurable]
    change (2⁻¹ : ℝ≥0∞) ≤ ∫⁻ y, Q y {y₀} ∂(Measure.dirac y₀)
    rw [lintegral_dirac' _ (Q.measurable_coe hy₀_sing), hQ_eval y₀]
    have hfalse : ∀ w : Fin 1 → Bool, vectorNextState witF y₀ y₀ w false = y₀ := fun w ↦ by
      ext i
      rw [Subsingleton.elim i 0, vectorNextState_apply, witF_def]
      change (if (false && w 0) = true then (1 / 2 : ℝ) else
        (1 / 6 : ℝ) * ((x₀ : ℝ) + (x₀ : ℝ) + witMean (empiricalMeasureToWassersteinSpace 1 y₀))) =
        (x₀ : ℝ)
      rw [h_emp_zero]
      simp [x₀]
    have hset_false :
        (Measure.pi fun _ : Fin 1 ↦ witPw) {w | vectorNextState witF y₀ y₀ w false = y₀} = 1 := by
      have huniv : {w : Fin 1 → Bool | vectorNextState witF y₀ y₀ w false = y₀} = Set.univ :=
        Set.eq_univ_iff_forall.2 hfalse
      rw [huniv, measure_univ]
    calc (2⁻¹ : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) * 1 := (mul_one _).symm
      _ = witP0 {false} * 1 := by
          have hw0 : witP0 {false} = 2⁻¹ := by
            change witPw {false} = 2⁻¹
            rw [witPw_def, add_apply, smul_apply, smul_apply,
              Measure.dirac_apply' _ (measurableSet_singleton false),
              Measure.dirac_apply' _ (measurableSet_singleton false)]
            simp
          rw [hw0]
      _ = ∫⁻ _ in ({false} : Set Bool), (1 : ℝ≥0∞) ∂witP0 := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ w₀ in ({false} : Set Bool),
            (Measure.pi fun _ : Fin 1 ↦ witPw) {w | vectorNextState witF y₀ y₀ w w₀ = y₀}
            ∂witP0 := by
          refine setLIntegral_mono' (measurableSet_singleton false) fun w₀ hw₀ ↦ ?_
          rw [Set.mem_singleton_iff.1 hw₀, hset_false]
      _ ≤ ∫⁻ w₀,
            (Measure.pi fun _ : Fin 1 ↦ witPw) {w | vectorNextState witF y₀ y₀ w w₀ = y₀}
            ∂witP0 :=
          lintegral_mono' Measure.restrict_le_self le_rfl
  have h_zero : (Q ∘ₘ μ₂) {y₀} = 0 := by
    rw [Measure.bind_apply hy₀_sing Q.aemeasurable]
    change ∫⁻ y, Q y {y₀} ∂(Measure.dirac y₁) = 0
    rw [lintegral_dirac' _ (Q.measurable_coe hy₀_sing), hQ_eval y₁]
    have hne : ∀ w₀ : Bool, ∀ w : Fin 1 → Bool, vectorNextState witF y₁ y₀ w w₀ ≠ y₀ :=
      fun w₀ w h ↦ by
        have h0 := congrArg (fun z : Fin 1 → UnitInterval ↦ (z 0 : ℝ)) h
        rw [vectorNextState_apply, witF_def] at h0
        have hμ_mem := (witMean_mem_Icc (empiricalMeasureToWassersteinSpace 1 y₁)).1
        by_cases hb : (w₀ && w 0) = true
        · simp [hb, y₀, x₀] at h0
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, y₁, y₀, x₁, x₀] at h0
          change (1 / 6 : ℝ) * ((1 : ℝ) + 0 +
            witMean (empiricalMeasureToWassersteinSpace 1 y₁)) = 0 at h0
          linarith
    have hemp : ∀ w₀ : Bool,
        {w : Fin 1 → Bool | vectorNextState witF y₁ y₀ w w₀ = y₀} = ∅ := fun w₀ ↦
      Set.eq_empty_iff_forall_notMem.2 fun w hw ↦ hne w₀ w hw
    simp [hemp]
  have hreal₁ : (1 / 2 : ℝ) ≤ (Q ∘ₘ μ₁).real {y₀} := by
    have h2 : (2⁻¹ : ℝ≥0∞).toReal ≤ ((Q ∘ₘ μ₁) {y₀}).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) h_half_le
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat, ← measureReal_def] at h2
    linarith
  have hreal₂ : (Q ∘ₘ μ₂).real {y₀} = 0 := by
    rw [measureReal_def, h_zero, ENNReal.toReal_zero]
  have h_tv_pos : 0 < tvDist (Q ∘ₘ μ₁) (Q ∘ₘ μ₂) := by
    have habs := abs_measureReal_sub_le_tvDist (μ := Q ∘ₘ μ₁) (ν := Q ∘ₘ μ₂) hy₀_sing
    rw [hreal₂, sub_zero, abs_of_nonneg measureReal_nonneg] at habs
    linarith
  exact ⟨hMin, hα_lt, h_tv_pos, fun hle ↦ by nlinarith⟩

end ContinuousWitnesses

end Papers.arxiv_2309_11744
