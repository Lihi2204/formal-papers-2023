module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Galanis, Alkis Kalavasis, Anthimos
   Vardis Kandiros, "Learning Hard-Constrained Models with One Sample", arXiv:2311.03332 (v1),
   https://arxiv.org/abs/2311.03332. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# General Pseudo-Likelihood, Exponential Families, and the Hard-SAT Model (`arXiv:2311.03332v1`)

This module formalizes the foundational statistical and combinatorial definitions for the general
Maximum Pseudo-Likelihood (MPL) framework, finite exponential families, and the Hard-SAT model from
Andreas Galanis, Alkis Kalavasis, and Anthimos Vardis Kandiros,
*"Learning Hard-Constrained Models with One Sample"* (`arXiv:2311.03332v1`), under standard Lean
axioms:

## Main declarations

- `Papers.«arxiv-2311.03332».siteCondProb`, `Papers.«arxiv-2311.03332».mplObjective`,
  `Papers.«arxiv-2311.03332».IsMPLEstimate`: general single-site conditional probability, negative
  log-pseudo-likelihood objective, and constrained MPL minimizer predicate.
- `Papers.«arxiv-2311.03332».expFamilyZ`, `Papers.«arxiv-2311.03332».expFamilyPMF`,
  `Papers.«arxiv-2311.03332».expFamilyMeasure`: partition function, probability mass function, and
  probability measure of a finite exponential family.
- `Papers.«arxiv-2311.03332».CNFClause`, `Papers.«arxiv-2311.03332».CNFFormula`,
  `Papers.«arxiv-2311.03332».CNFFormula.IsKSAT`,
  `Papers.«arxiv-2311.03332».CNFFormula.IsBoundedClauseSAT`: CNF clauses, formulas, and degree- and
  width-bounded SAT predicates.
- `Papers.«arxiv-2311.03332».trueCount`, `Papers.«arxiv-2311.03332».hardSatZ`,
  `Papers.«arxiv-2311.03332».hardSatPMF`, `Papers.«arxiv-2311.03332».hardSatMeasure`: Hard-SAT
  Gibbs distribution weighted by $e^{\beta C(\sigma)}$.
- `Papers.«arxiv-2311.03332».CNFFormula.IsFlippable`, `Papers.«arxiv-2311.03332».flippableInd`,
  `Papers.«arxiv-2311.03332».CNFFormula.IsMarkedFlippable`,
  `Papers.«arxiv-2311.03332».markedFlippableInd`: flippable and marked-flippable variable
  predicates and `{0, 1}` indicators.
- `Papers.«arxiv-2311.03332».hardSatNPL`, `Papers.«arxiv-2311.03332».hardSatNPLDeriv1`,
  `Papers.«arxiv-2311.03332».hardSatNPLDeriv2`, `Papers.«arxiv-2311.03332».hardSatMPLEstimator`:
  Hard-SAT negative log-pseudo-likelihood, its first and second derivatives, and the constrained
  MPL estimator on $[-B, B]$.
- `Papers.«arxiv-2311.03332».hardSatLambda`,
  `Papers.«arxiv-2311.03332».seven_lt_two_div_hardSatLambda`,
  `Papers.«arxiv-2311.03332».two_div_hardSatLambda_lt`,
  `Papers.«arxiv-2311.03332».not_two_div_hardSatLambda_le_645`: unique marking threshold root
  $\lambda \in (0, 1/2)$ solving $\mathrm{KL}(\lambda \parallel 1/2)\log_2 e = \lambda / 2$ and
  rigorous rational enclosure $7 < 2 / \lambda < 78 / 11$.

## Source correspondence

- `output.tex` (`arXiv:2311.03332v1`):
  - `def:mpl`, `eq:mpl` (lines 655–671): `siteCondProb`, `mplObjective`, `IsMPLEstimate`.
  - `lemma:exp family kl` setup (lines 1443–1448): `expFamilyZ`, `expFamilyPMF`,
    `expFamilyMeasure`.
  - `eq:hard_sat`, `eq:MPLkSAT` (lines 448–453, 695–702): `CNFClause`, `CNFFormula`, `trueCount`,
    `hardSatPMF`, `hardSatMeasure`, `hardSatNPL`, `mplObjective_hardSatPMF_eq_hardSatNPL`,
    `hardSatNPLDeriv1`, `hardSatNPLDeriv2`, `hardSatMPLEstimator`.
  - Section 3.1 threshold $\lambda$ (line 762, line 790): `hardSatLambda`, `hardSatLambda_spec`,
    `seven_lt_two_div_hardSatLambda`, `not_two_div_hardSatLambda_le_645`.
-/

public section

open Finset Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2311_03332

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. General Maximum Pseudo-Likelihood (`def:mpl`, `eq:mpl`) -/

section GeneralMPL

variable {E ι α : Type*}

/-- Single-site conditional probability $f_i(P, \sigma) = \Pr_{\tau \sim P}[\tau_i = \sigma_i \mid
\tau_{-i} = \sigma_{-i}]$ of coordinate `i` under a discrete probability mass function
`P : PMF (ι → α)`. -/
noncomputable def siteCondProb [Fintype α] (P : PMF (ι → α)) (i : ι) (σ : ι → α) : ℝ :=
  (P σ).toReal / ∑ x : α, (P (updateCoord σ i x)).toReal

theorem siteCondProb_def [Fintype α] (P : PMF (ι → α)) (i : ι) (σ : ι → α) :
    siteCondProb P i σ = (P σ).toReal / ∑ x : α, (P (updateCoord σ i x)).toReal := by rfl

@[simp]
theorem siteCondProb_nonneg [Fintype α] (P : PMF (ι → α)) (i : ι) (σ : ι → α) :
    0 ≤ siteCondProb P i σ :=
  div_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)

theorem siteCondProb_le_one [Fintype α] (P : PMF (ι → α)) (i : ι) (σ : ι → α) :
    siteCondProb P i σ ≤ 1 := by
  rw [siteCondProb]
  by_cases hden : (∑ x : α, (P (updateCoord σ i x)).toReal) = 0
  · simp [hden]
  · have hpos : 0 < ∑ x : α, (P (updateCoord σ i x)).toReal :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (Ne.symm hden)
    rw [div_le_one hpos]
    have hmem : σ i ∈ (Finset.univ : Finset α) := Finset.mem_univ _
    have hle := Finset.single_le_sum (f := fun x : α ↦ (P (updateCoord σ i x)).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) hmem
    simpa [updateCoord_self] using hle

theorem siteCondProb_pos_of_ne_zero [Fintype α] {P : PMF (ι → α)} {i : ι} {σ : ι → α}
    (hP : P σ ≠ 0) : 0 < siteCondProb P i σ := by
  have hnum : 0 < (P σ).toReal := ENNReal.toReal_pos hP (P.apply_lt_top σ).ne
  have hle : (P σ).toReal ≤ ∑ x : α, (P (updateCoord σ i x)).toReal := by
    have h := Finset.single_le_sum (f := fun x : α ↦ (P (updateCoord σ i x)).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ (σ i))
    simpa [updateCoord_self] using h
  exact div_pos hnum (lt_of_lt_of_le hnum hle)

/-- `siteCondProb P i σ` coincides with the measure-theoretic conditional probability
$\Pr_{\tau \sim P}[\tau_i = \sigma_i \mid \forall j \ne i,\; \tau_j = \sigma_j]$ on finite product
spaces. -/
theorem siteCondProb_eq_cond_measureReal [Finite ι] [Fintype α] [MeasurableSpace (ι → α)]
    [DiscreteMeasurableSpace (ι → α)] (P : PMF (ι → α)) (i : ι) (σ : ι → α) :
    (P.toMeasure[|{τ : ι → α | ∀ j, j ≠ i → τ j = σ j}]).real {τ : ι → α | τ i = σ i} =
      siteCondProb P i σ := by
  classical
  cases nonempty_fintype ι
  let μ : Measure (ι → α) := P.toMeasure
  let F : Set (ι → α) := {τ | ∀ j, j ≠ i → τ j = σ j}
  have hinter : F ∩ {τ : ι → α | τ i = σ i} = {σ} := by
    ext τ
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, F]
    refine ⟨fun ⟨h1, h2⟩ ↦ funext fun j ↦ ?_, fun h ↦ ?_⟩
    · by_cases hji : j = i
      · exact hji ▸ h2
      · exact h1 j hji
    · subst h; exact ⟨fun _ _ ↦ rfl, rfl⟩
  have hF_img : Finset.univ.filter (fun τ : ι → α ↦ ∀ j, j ≠ i → τ j = σ j) =
      Finset.univ.image (updateCoord σ i) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun h ↦ ⟨τ i, (eq_updateCoord_of_eq_outside h).symm⟩, ?_⟩
    rintro ⟨x, rfl⟩ j hji
    exact updateCoord_of_ne hji
  have hinj : Function.Injective (updateCoord σ i) := fun x y hxy ↦ by
    have := congrFun hxy i
    simpa [updateCoord_same] using this
  have heval : ∀ s : Set (ι → α), μ.real s =
      ∑ τ : ι → α, if τ ∈ s then (P τ).toReal else 0 := fun s ↦ by
    rw [measureReal_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply P MeasurableSet.of_discrete,
      PMF.toOuterMeasure_apply_fintype,
      ENNReal.toReal_sum fun τ _ ↦ ((Set.indicator_le_self _ _ τ).trans_lt (P.apply_lt_top τ)).ne]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    by_cases hτ : τ ∈ s <;> simp [hτ]
  rw [measureReal_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, hinter, inv_mul_eq_div]
  have hnum_eq : μ.real {σ} = (P σ).toReal := by
    rw [heval]; simp
  have hden_eq : μ.real F = ∑ x : α, (P (updateCoord σ i x)).toReal := by
    rw [heval]
    have himg : (∑ x : α, (P (updateCoord σ i x)).toReal) =
        ∑ τ ∈ Finset.univ.image (updateCoord σ i), (P τ).toReal := by
      rw [Finset.sum_image (f := fun τ : ι → α ↦ (P τ).toReal) fun x _ y _ h ↦ hinj h]
    rw [himg, ← hF_img, Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    dsimp only [F, Set.mem_ofPred_eq]
    split_ifs <;> rfl
  rw [hnum_eq, hden_eq, siteCondProb]

/-- General negative log-pseudo-likelihood objective
$\phi(\bm\beta, \sigma) = -\log \prod_{i \in \iota} f_i(P_{\bm\beta}, \sigma)$ for a parameterized
family `P : E → PMF (ι → α)` of discrete distributions. -/
noncomputable def mplObjective [Fintype ι] [Fintype α] (P : E → PMF (ι → α)) (β : E)
    (σ : ι → α) : ℝ :=
  -Real.log (∏ i : ι, siteCondProb (P β) i σ)

theorem mplObjective_def [Fintype ι] [Fintype α] (P : E → PMF (ι → α)) (β : E) (σ : ι → α) :
    mplObjective P β σ = -Real.log (∏ i : ι, siteCondProb (P β) i σ) := by rfl

theorem mplObjective_eq_neg_sum_log [Fintype ι] [Fintype α] {P : E → PMF (ι → α)} {β : E}
    {σ : ι → α} (hP : P β σ ≠ 0) :
    mplObjective P β σ = -∑ i : ι, Real.log (siteCondProb (P β) i σ) := by
  rw [mplObjective, Real.log_prod fun i _ ↦ (siteCondProb_pos_of_ne_zero hP).ne']

/-- `βHat` is a Maximum Pseudo-Likelihood (MPL) estimate over parameter region `R ⊆ E` given sample
`σ` if `βHat ∈ R` minimizes `mplObjective P · σ` on `R`. -/
def IsMPLEstimate [Fintype ι] [Fintype α] (P : E → PMF (ι → α)) (R : Set E) (σ : ι → α)
    (βHat : E) : Prop :=
  βHat ∈ R ∧ ∀ β ∈ R, mplObjective P βHat σ ≤ mplObjective P β σ

@[simp]
theorem isMPLEstimate_iff [Fintype ι] [Fintype α] {P : E → PMF (ι → α)} {R : Set E}
    {σ : ι → α} {βHat : E} :
    IsMPLEstimate P R σ βHat ↔ βHat ∈ R ∧ ∀ β ∈ R, mplObjective P βHat σ ≤ mplObjective P β σ :=
  Iff.rfl

end GeneralMPL

/-! ### 2. Finite Exponential Families (`lemma:exp family kl`) -/

section ExponentialFamily

variable {Ω : Type*} {q : ℕ}

/-- Partition function $Z(\bm\beta) = \sum_{\sigma \in S} \exp(\langle \bm\beta, \bm H(\sigma)
\rangle)$ of a finite exponential family supported on `S : Finset Ω`. -/
noncomputable def expFamilyZ (S : Finset Ω) (H : Ω → Fin q → ℝ) (β : Fin q → ℝ) : ℝ :=
  ∑ σ ∈ S, Real.exp (∑ s : Fin q, β s * H σ s)

theorem expFamilyZ_def (S : Finset Ω) (H : Ω → Fin q → ℝ) (β : Fin q → ℝ) :
    expFamilyZ S H β = ∑ σ ∈ S, Real.exp (∑ s : Fin q, β s * H σ s) := by rfl

theorem expFamilyZ_pos {S : Finset Ω} (hS : S.Nonempty) (H : Ω → Fin q → ℝ) (β : Fin q → ℝ) :
    0 < expFamilyZ S H β :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hS

private noncomputable def expFamilyMass (S : Finset Ω) (H : Ω → Fin q → ℝ) (β : Fin q → ℝ)
    (σ : Ω) : ℝ≥0∞ :=
  @ite _ (σ ∈ S) (Classical.propDecidable _)
    (ENNReal.ofReal (Real.exp (∑ s : Fin q, β s * H σ s) / expFamilyZ S H β)) 0

private lemma hasSum_expFamilyMass {S : Finset Ω} (hS : S.Nonempty) (H : Ω → Fin q → ℝ)
    (β : Fin q → ℝ) : HasSum (expFamilyMass S H β) 1 := by
  have hZ : 0 < expFamilyZ S H β := expFamilyZ_pos hS H β
  have hsum_real : (∑ σ ∈ S, Real.exp (∑ s : Fin q, β s * H σ s) / expFamilyZ S H β) = 1 := by
    rw [← Finset.sum_div, ← expFamilyZ_def, div_self hZ.ne']
  have hsum_enn : (∑ σ ∈ S, expFamilyMass S H β σ) = 1 := by
    have hcongr : (∑ σ ∈ S, expFamilyMass S H β σ) =
        ∑ σ ∈ S, ENNReal.ofReal (Real.exp (∑ s : Fin q, β s * H σ s) / expFamilyZ S H β) := by
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      dsimp [expFamilyMass]; split_ifs; rfl
    rw [hcongr, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ div_nonneg (Real.exp_pos _).le hZ.le,
      hsum_real, ENNReal.ofReal_one]
  rw [← hsum_enn]
  refine hasSum_sum_of_ne_finset_zero fun σ hσ ↦ ?_
  dsimp [expFamilyMass]; split_ifs; rfl

/-- Finite exponential-family probability mass function $P_{\bm\beta}(\sigma) \propto
\exp(\langle \bm\beta, \bm H(\sigma) \rangle) \mathbf{1}\{\sigma \in S\}$. -/
noncomputable def expFamilyPMF {S : Finset Ω} (hS : S.Nonempty) (H : Ω → Fin q → ℝ)
    (β : Fin q → ℝ) : PMF Ω :=
  ⟨expFamilyMass S H β, hasSum_expFamilyMass hS H β⟩

@[simp]
theorem expFamilyPMF_apply_of_mem {S : Finset Ω} (hS : S.Nonempty) (H : Ω → Fin q → ℝ)
    (β : Fin q → ℝ) {σ : Ω} (hσ : σ ∈ S) :
    expFamilyPMF hS H β σ =
      ENNReal.ofReal (Real.exp (∑ s : Fin q, β s * H σ s) / expFamilyZ S H β) := by
  change expFamilyMass S H β σ = _
  dsimp [expFamilyMass]; split_ifs; rfl

@[simp]
theorem expFamilyPMF_apply_of_notMem {S : Finset Ω} (hS : S.Nonempty) (H : Ω → Fin q → ℝ)
    (β : Fin q → ℝ) {σ : Ω} (hσ : σ ∉ S) :
    expFamilyPMF hS H β σ = 0 := by
  change expFamilyMass S H β σ = _
  dsimp [expFamilyMass]; split_ifs; rfl

/-- Probability measure associated to `expFamilyPMF hS H β`. -/
noncomputable def expFamilyMeasure [MeasurableSpace Ω] {S : Finset Ω} (hS : S.Nonempty)
    (H : Ω → Fin q → ℝ) (β : Fin q → ℝ) : Measure Ω :=
  (expFamilyPMF hS H β).toMeasure

theorem expFamilyMeasure_def [MeasurableSpace Ω] {S : Finset Ω} (hS : S.Nonempty)
    (H : Ω → Fin q → ℝ) (β : Fin q → ℝ) :
    expFamilyMeasure hS H β = (expFamilyPMF hS H β).toMeasure := by rfl

/-- `expFamilyMeasure hS H β` is a probability measure. -/
instance instIsProbabilityMeasureExpFamily [MeasurableSpace Ω] {S : Finset Ω} (hS : S.Nonempty)
    (H : Ω → Fin q → ℝ) (β : Fin q → ℝ) :
    IsProbabilityMeasure (expFamilyMeasure hS H β) := by
  rw [expFamilyMeasure_def]; infer_instance

end ExponentialFamily

/-! ### 3. Hard-SAT Model (`eq:hard_sat`, `eq:MPLkSAT`, `l:marked_unmarked`, `l:coupling`) -/

section HardSAT

/-- A CNF clause over variable type `V`, consisting of a finite set of literals `(v, b)` (`b = true`
for positive literal $x_v$, `b = false` for negated literal $\overline{x}_v$) with at most one
literal per variable. -/
@[ext]
structure CNFClause (V : Type*) where
  /-- Finite set of `(variable, polarity)` literals in the clause. -/
  lits : Finset (V × Bool)
  /-- Every variable appears with at most one polarity in the clause. -/
  nodupVars : ∀ ⦃v : V⦄ ⦃b₁ b₂ : Bool⦄, (v, b₁) ∈ lits → (v, b₂) ∈ lits → b₁ = b₂

/-- Variable `v` appears in clause `c` if `(v, b) ∈ c.lits` for some polarity `b`. -/
def CNFClause.Appears {V : Type*} (c : CNFClause V) (v : V) : Prop :=
  ∃ b : Bool, (v, b) ∈ c.lits

theorem CNFClause.appears_iff {V : Type*} {c : CNFClause V} {v : V} :
    c.Appears v ↔ ∃ b : Bool, (v, b) ∈ c.lits := Iff.rfl

/-- Finite set of variables occurring in clause `c`. -/
noncomputable def CNFClause.vars {V : Type*} (c : CNFClause V) : Finset V :=
  @Finset.image _ _ (Classical.decEq V) Prod.fst c.lits

@[simp]
theorem CNFClause.mem_vars {V : Type*} {c : CNFClause V} {v : V} :
    v ∈ c.vars ↔ c.Appears v := by
  classical
  simp [CNFClause.vars, CNFClause.Appears]

@[simp]
theorem CNFClause.card_vars {V : Type*} (c : CNFClause V) :
    c.vars.card = c.lits.card := by
  classical
  exact Finset.card_image_of_injOn fun _ hp₁ _ hp₂ h ↦
    Prod.ext h (c.nodupVars hp₁ (h ▸ hp₂))

/-- Assignment `σ : V → Bool` satisfies clause `c` if at least one literal `(v, b) ∈ c.lits` has
`σ v = b`. -/
def CNFClause.SatisfiedBy {V : Type*} (c : CNFClause V) (σ : V → Bool) : Prop :=
  ∃ p ∈ c.lits, σ p.1 = p.2

theorem CNFClause.satisfiedBy_iff {V : Type*} {c : CNFClause V} {σ : V → Bool} :
    c.SatisfiedBy σ ↔ ∃ p ∈ c.lits, σ p.1 = p.2 := Iff.rfl

/-- A CNF formula over variable type `V` as a finite set of clauses. -/
@[ext]
structure CNFFormula (V : Type*) where
  /-- Finite set of clauses in the CNF formula. -/
  clauses : Finset (CNFClause V)

/-- Assignment `σ : V → Bool` satisfies CNF formula `Φ` if it satisfies every clause of `Φ`. -/
def CNFFormula.Satisfies {V : Type*} (Φ : CNFFormula V) (σ : V → Bool) : Prop :=
  ∀ c ∈ Φ.clauses, c.SatisfiedBy σ

theorem CNFFormula.satisfies_iff {V : Type*} {Φ : CNFFormula V} {σ : V → Bool} :
    Φ.Satisfies σ ↔ ∀ c ∈ Φ.clauses, c.SatisfiedBy σ := Iff.rfl

/-- Degree of variable `v` in formula `Φ`: the number of clauses in `Φ` containing `v`. -/
noncomputable def CNFFormula.varDegree {V : Type*} (Φ : CNFFormula V) (v : V) : ℕ :=
  (@Finset.filter _ (fun c ↦ c.Appears v) (Classical.decPred _) Φ.clauses).card

theorem CNFFormula.varDegree_def {V : Type*} (Φ : CNFFormula V) (v : V) :
    Φ.varDegree v =
      (@Finset.filter _ (fun c ↦ c.Appears v) (Classical.decPred _) Φ.clauses).card := by rfl

/-- `Φ.IsKSAT k d` ($\Phi = \Phi_{n, k, d}$): every clause of `Φ` contains `k` distinct variables
and every variable appears in at most `d` clauses. -/
def CNFFormula.IsKSAT {V : Type*} (Φ : CNFFormula V) (k d : ℕ) : Prop :=
  (∀ c ∈ Φ.clauses, c.lits.card = k) ∧ ∀ v : V, Φ.varDegree v ≤ d

@[simp]
theorem CNFFormula.isKSAT_iff {V : Type*} {Φ : CNFFormula V} {k d : ℕ} :
    Φ.IsKSAT k d ↔ (∀ c ∈ Φ.clauses, c.lits.card = k) ∧ ∀ v : V, Φ.varDegree v ≤ d := Iff.rfl

/-- `Φ.IsBoundedClauseSAT m k d`: every clause of `Φ` has size in `[m, k]` and every variable has
degree at most `d`. -/
def CNFFormula.IsBoundedClauseSAT {V : Type*} (Φ : CNFFormula V) (m : ℝ) (k d : ℕ) : Prop :=
  (∀ c ∈ Φ.clauses, m ≤ (c.lits.card : ℝ) ∧ c.lits.card ≤ k) ∧ ∀ v : V, Φ.varDegree v ≤ d

@[simp]
theorem CNFFormula.isBoundedClauseSAT_iff {V : Type*} {Φ : CNFFormula V} {m : ℝ} {k d : ℕ} :
    Φ.IsBoundedClauseSAT m k d ↔
      (∀ c ∈ Φ.clauses, m ≤ (c.lits.card : ℝ) ∧ c.lits.card ≤ k) ∧
        ∀ v : V, Φ.varDegree v ≤ d := Iff.rfl

/-- Finite set $\Omega(\Phi) \subseteq \{0, 1\}^V$ of satisfying assignments of `Φ`. -/
noncomputable def CNFFormula.satFinset {V : Type*} [Fintype V] (Φ : CNFFormula V) :
    Finset (V → Bool) :=
  let _ : DecidableEq V := Classical.decEq V
  @Finset.filter _ Φ.Satisfies (Classical.decPred _) Finset.univ

@[simp]
theorem CNFFormula.mem_satFinset {V : Type*} [Fintype V] {Φ : CNFFormula V} {σ : V → Bool} :
    σ ∈ Φ.satFinset ↔ Φ.Satisfies σ := by
  classical
  rw [CNFFormula.satFinset, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ σ)

theorem CNFFormula.satFinset_nonempty {V : Type*} [Fintype V] {Φ : CNFFormula V}
    (hΩ : ∃ σ, Φ.Satisfies σ) : Φ.satFinset.Nonempty := by
  rcases hΩ with ⟨σ, hσ⟩
  exact ⟨σ, Φ.mem_satFinset.mpr hσ⟩

/-- Number of true variables $C(\sigma) = |\{v \in V : \sigma(v) = \mathrm{true}\}|$. -/
def trueCount {V : Type*} [Fintype V] (σ : V → Bool) : ℕ :=
  (Finset.univ.filter fun v : V ↦ σ v = true).card

theorem trueCount_def {V : Type*} [Fintype V] (σ : V → Bool) :
    trueCount σ = (Finset.univ.filter fun v : V ↦ σ v = true).card := by rfl

theorem trueCount_eq_sum_toNat {V : Type*} [Fintype V] (σ : V → Bool) :
    trueCount σ = ∑ v : V, (σ v).toNat := by
  rw [trueCount, Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  cases σ v <;> simp

theorem trueCount_updateCoord_true_eq_succ {V : Type*} [Fintype V] (σ : V → Bool) (i : V) :
    trueCount (updateCoord σ i true) = trueCount (updateCoord σ i false) + 1 := by
  classical
  rw [trueCount_eq_sum_toNat, trueCount_eq_sum_toNat,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun v : V ↦ (updateCoord σ i false v).toNat)
      (Finset.mem_univ i)]
  have hsum : (∑ v ∈ Finset.univ.erase i, (updateCoord σ i true v).toNat) =
      ∑ v ∈ Finset.univ.erase i, (updateCoord σ i false v).toNat := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hne : v ≠ i := (Finset.mem_erase.mp hv).1
    rw [updateCoord_of_ne hne, updateCoord_of_ne hne]
  rw [hsum, updateCoord_same, updateCoord_same]
  simp [Bool.toNat, add_comm]

/-- Partition function $Z_{\Phi}(\beta) = \sum_{\sigma \in \Omega(\Phi)} e^{\beta C(\sigma)}$ of
the Hard-SAT model. -/
noncomputable def hardSatZ {V : Type*} [Fintype V] (Φ : CNFFormula V) (β : ℝ) : ℝ :=
  ∑ σ ∈ Φ.satFinset, Real.exp (β * (trueCount σ : ℝ))

theorem hardSatZ_def {V : Type*} [Fintype V] (Φ : CNFFormula V) (β : ℝ) :
    hardSatZ Φ β = ∑ σ ∈ Φ.satFinset, Real.exp (β * (trueCount σ : ℝ)) := by rfl

theorem hardSatZ_pos {V : Type*} [Fintype V] {Φ : CNFFormula V} (hΩ : ∃ σ, Φ.Satisfies σ)
    (β : ℝ) : 0 < hardSatZ Φ β :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) (Φ.satFinset_nonempty hΩ)

private noncomputable def hardSatMass {V : Type*} [Fintype V] (Φ : CNFFormula V) (β : ℝ)
    (σ : V → Bool) : ℝ≥0∞ :=
  @ite _ (Φ.Satisfies σ) (Classical.propDecidable _)
    (ENNReal.ofReal (Real.exp (β * (trueCount σ : ℝ)) / hardSatZ Φ β)) 0

private lemma hasSum_hardSatMass {V : Type*} [Fintype V] {Φ : CNFFormula V}
    (hΩ : ∃ σ, Φ.Satisfies σ) (β : ℝ) : HasSum (hardSatMass Φ β) 1 := by
  classical
  have hZ : 0 < hardSatZ Φ β := hardSatZ_pos hΩ β
  suffices (∑ σ : V → Bool, hardSatMass Φ β σ) = 1 by
    exact this ▸ hasSum_fintype _
  have hcongr : (∑ σ : V → Bool, hardSatMass Φ β σ) =
      ∑ σ ∈ Φ.satFinset, ENNReal.ofReal (Real.exp (β * (trueCount σ : ℝ)) / hardSatZ Φ β) := by
    rw [CNFFormula.satFinset, Finset.sum_filter]
    rfl
  rw [hcongr, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ div_nonneg (Real.exp_pos _).le hZ.le,
    ← Finset.sum_div, ← hardSatZ_def, div_self hZ.ne', ENNReal.ofReal_one]

/-- Hard-SAT Gibbs probability mass function $\Pr_{\Phi, \beta}[\sigma] \propto e^{\beta C(\sigma)}
\mathbf{1}\{\sigma \in \Omega(\Phi)\}$. -/
noncomputable def hardSatPMF {V : Type*} [Fintype V] (Φ : CNFFormula V)
    (hΩ : ∃ σ, Φ.Satisfies σ) (β : ℝ) : PMF (V → Bool) :=
  ⟨hardSatMass Φ β, hasSum_hardSatMass hΩ β⟩

@[simp]
theorem hardSatPMF_apply_of_satisfies {V : Type*} [Fintype V] (Φ : CNFFormula V)
    (hΩ : ∃ σ, Φ.Satisfies σ) (β : ℝ) {σ : V → Bool} (hσ : Φ.Satisfies σ) :
    hardSatPMF Φ hΩ β σ = ENNReal.ofReal (Real.exp (β * (trueCount σ : ℝ)) / hardSatZ Φ β) := by
  classical exact ite_eq_left_iff.mpr fun h' ↦ absurd hσ h'

@[simp]
theorem hardSatPMF_apply_of_not_satisfies {V : Type*} [Fintype V] (Φ : CNFFormula V)
    (hΩ : ∃ σ, Φ.Satisfies σ) (β : ℝ) {σ : V → Bool} (hσ : ¬ Φ.Satisfies σ) :
    hardSatPMF Φ hΩ β σ = 0 := by
  classical exact ite_eq_right_iff.mpr fun h' ↦ absurd h' hσ

/-- Hard-SAT Gibbs probability measure on `V → Bool`. -/
noncomputable def hardSatMeasure {V : Type*} [Fintype V] (Φ : CNFFormula V)
    (hΩ : ∃ σ, Φ.Satisfies σ) (β : ℝ) : Measure (V → Bool) :=
  (hardSatPMF Φ hΩ β).toMeasure

theorem hardSatMeasure_def {V : Type*} [Fintype V] (Φ : CNFFormula V)
    (hΩ : ∃ σ, Φ.Satisfies σ) (β : ℝ) :
    hardSatMeasure Φ hΩ β = (hardSatPMF Φ hΩ β).toMeasure := by rfl

/-- `hardSatMeasure Φ hΩ β` is a probability measure. -/
instance instIsProbabilityMeasureHardSat {V : Type*} [Fintype V] (Φ : CNFFormula V)
    (hΩ : ∃ σ, Φ.Satisfies σ) (β : ℝ) :
    IsProbabilityMeasure (hardSatMeasure Φ hΩ β) := by
  rw [hardSatMeasure_def]; infer_instance

/-- Variable `i` is flippable in `σ` under `Φ` if both `(i ↦ true, σ_{-i})` and
`(i ↦ false, σ_{-i})` satisfy `Φ`. -/
def CNFFormula.IsFlippable {V : Type*} (Φ : CNFFormula V) (σ : V → Bool) (i : V) : Prop :=
  Φ.Satisfies (updateCoord σ i true) ∧ Φ.Satisfies (updateCoord σ i false)

theorem CNFFormula.isFlippable_iff {V : Type*} {Φ : CNFFormula V} {σ : V → Bool} {i : V} :
    Φ.IsFlippable σ i ↔
      Φ.Satisfies (updateCoord σ i true) ∧ Φ.Satisfies (updateCoord σ i false) := Iff.rfl

/-- Real indicator $e_i(\sigma) \in \{0, 1\}$ of whether variable `i` is flippable in `σ`. -/
noncomputable def flippableInd {V : Type*} (Φ : CNFFormula V) (σ : V → Bool) (i : V) : ℝ :=
  @ite ℝ (Φ.IsFlippable σ i) (Classical.propDecidable _) 1 0

@[simp]
theorem flippableInd_of_isFlippable {V : Type*} {Φ : CNFFormula V} {σ : V → Bool} {i : V}
    (h : Φ.IsFlippable σ i) : flippableInd Φ σ i = 1 := by
  classical exact ite_eq_left_iff.mpr fun h' ↦ absurd h h'

@[simp]
theorem flippableInd_of_not_isFlippable {V : Type*} {Φ : CNFFormula V} {σ : V → Bool} {i : V}
    (h : ¬ Φ.IsFlippable σ i) : flippableInd Φ σ i = 0 := by
  classical exact ite_eq_right_iff.mpr fun h' ↦ absurd h' h

/-- Marked-flippable predicate: every clause of `Φ` containing `i` is satisfied in `σ` by a marked
variable (`M v = true`) distinct from `i`. -/
def CNFFormula.IsMarkedFlippable {V : Type*} (Φ : CNFFormula V) (M : V → Bool)
    (σ : V → Bool) (i : V) : Prop :=
  ∀ c ∈ Φ.clauses, c.Appears i → ∃ p ∈ c.lits, p.1 ≠ i ∧ M p.1 = true ∧ σ p.1 = p.2

theorem CNFFormula.isMarkedFlippable_iff {V : Type*} {Φ : CNFFormula V} {M : V → Bool}
    {σ : V → Bool} {i : V} :
    Φ.IsMarkedFlippable M σ i ↔
      ∀ c ∈ Φ.clauses, c.Appears i → ∃ p ∈ c.lits, p.1 ≠ i ∧ M p.1 = true ∧ σ p.1 = p.2 :=
  Iff.rfl

/-- Real indicator $g_i(\sigma) \in \{0, 1\}$ of `Φ.IsMarkedFlippable M σ i`. -/
noncomputable def markedFlippableInd {V : Type*} (Φ : CNFFormula V) (M : V → Bool)
    (σ : V → Bool) (i : V) : ℝ :=
  @ite ℝ (Φ.IsMarkedFlippable M σ i) (Classical.propDecidable _) 1 0

@[simp]
theorem markedFlippableInd_of_true {V : Type*} {Φ : CNFFormula V} {M : V → Bool}
    {σ : V → Bool} {i : V} (h : Φ.IsMarkedFlippable M σ i) :
    markedFlippableInd Φ M σ i = 1 := by
  classical exact ite_eq_left_iff.mpr fun h' ↦ absurd h h'

@[simp]
theorem markedFlippableInd_of_false {V : Type*} {Φ : CNFFormula V} {M : V → Bool}
    {σ : V → Bool} {i : V} (h : ¬ Φ.IsMarkedFlippable M σ i) :
    markedFlippableInd Φ M σ i = 0 := by
  classical exact ite_eq_right_iff.mpr fun h' ↦ absurd h' h

/-- If `σ` satisfies `Φ` and `i` is marked-flippable in `σ`, then `i` is flippable in `σ`. -/
theorem CNFFormula.IsMarkedFlippable.isFlippable {V : Type*} {Φ : CNFFormula V} {M : V → Bool}
    {σ : V → Bool} {i : V} (hσ : Φ.Satisfies σ) (hg : Φ.IsMarkedFlippable M σ i) :
    Φ.IsFlippable σ i := by
  have hupd : ∀ b : Bool, Φ.Satisfies (updateCoord σ i b) := fun b c hc ↦ by
    by_cases hci : c.Appears i
    · rcases hg c hc hci with ⟨p, hp, hne, _, hsat⟩
      exact ⟨p, hp, by rw [updateCoord_of_ne hne, hsat]⟩
    · rcases hσ c hc with ⟨p, hp, hsat⟩
      have hne : p.1 ≠ i := fun heq ↦ hci ⟨p.2, heq ▸ hp⟩
      exact ⟨p, hp, by rw [updateCoord_of_ne hne, hsat]⟩
  exact ⟨hupd true, hupd false⟩

theorem markedFlippableInd_le_flippableInd {V : Type*} {Φ : CNFFormula V} {M : V → Bool}
    {σ : V → Bool} (hσ : Φ.Satisfies σ) (i : V) :
    markedFlippableInd Φ M σ i ≤ flippableInd Φ σ i := by
  by_cases hg : Φ.IsMarkedFlippable M σ i
  · rw [markedFlippableInd_of_true hg, flippableInd_of_isFlippable (hg.isFlippable hσ)]
  · rw [markedFlippableInd_of_false hg]
    by_cases hf : Φ.IsFlippable σ i
    · rw [flippableInd_of_isFlippable hf]; norm_num
    · rw [flippableInd_of_not_isFlippable hf]

/-- Negative log-pseudo-likelihood $\phi(\beta; \sigma)$ for the Hard-SAT model. -/
noncomputable def hardSatNPL {V : Type*} [Fintype V] (Φ : CNFFormula V) (β : ℝ)
    (σ : V → Bool) : ℝ :=
  ∑ i : V, @ite ℝ (Φ.IsFlippable σ i) (Classical.propDecidable _)
    (Real.log (Real.exp (β * (trueCount (updateCoord σ i true) : ℝ)) +
      Real.exp (β * (trueCount (updateCoord σ i false) : ℝ))) - β * (trueCount σ : ℝ)) 0

theorem hardSatNPL_def {V : Type*} [Fintype V] (Φ : CNFFormula V) (β : ℝ) (σ : V → Bool) :
    hardSatNPL Φ β σ = ∑ i : V, @ite ℝ (Φ.IsFlippable σ i) (Classical.propDecidable _)
      (Real.log (Real.exp (β * (trueCount (updateCoord σ i true) : ℝ)) +
        Real.exp (β * (trueCount (updateCoord σ i false) : ℝ))) - β * (trueCount σ : ℝ)) 0 := by rfl

/-- On any satisfying assignment `σ`, the general MPL objective `mplObjective (hardSatPMF Φ hΩ) β σ`
equals the explicit sum `hardSatNPL Φ β σ` over flippable variables. -/
theorem mplObjective_hardSatPMF_eq_hardSatNPL {V : Type*} [Fintype V] {Φ : CNFFormula V}
    (hΩ : ∃ σ, Φ.Satisfies σ) (β : ℝ) {σ : V → Bool} (hσ : Φ.Satisfies σ) :
    mplObjective (hardSatPMF Φ hΩ) β σ = hardSatNPL Φ β σ := by
  classical
  have hZ : 0 < hardSatZ Φ β := hardSatZ_pos hΩ β
  have hmass_pos : 0 < Real.exp (β * (trueCount σ : ℝ)) / hardSatZ Φ β :=
    div_pos (Real.exp_pos _) hZ
  have hP_ne : hardSatPMF Φ hΩ β σ ≠ 0 := by
    rw [hardSatPMF_apply_of_satisfies Φ hΩ β hσ]
    exact (ENNReal.ofReal_pos.mpr hmass_pos).ne'
  rw [mplObjective_eq_neg_sum_log hP_ne, hardSatNPL_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnum : (hardSatPMF Φ hΩ β σ).toReal =
      Real.exp (β * (trueCount σ : ℝ)) / hardSatZ Φ β := by
    rw [hardSatPMF_apply_of_satisfies Φ hΩ β hσ, ENNReal.toReal_ofReal hmass_pos.le]
  by_cases hf : Φ.IsFlippable σ i
  · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hf h']
    have hden : (∑ x : Bool, (hardSatPMF Φ hΩ β (updateCoord σ i x)).toReal) =
        (Real.exp (β * (trueCount (updateCoord σ i true) : ℝ)) +
          Real.exp (β * (trueCount (updateCoord σ i false) : ℝ))) / hardSatZ Φ β := by
      rw [Fintype.sum_bool, hardSatPMF_apply_of_satisfies Φ hΩ β hf.1,
        hardSatPMF_apply_of_satisfies Φ hΩ β hf.2,
        ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ.le),
        ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ.le), add_div]
    rw [siteCondProb_def, hnum, hden, div_div_div_cancel_right₀ hZ.ne',
      Real.log_div (Real.exp_pos _).ne' (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne',
      Real.log_exp]
    ring
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hf]
    have hden : (∑ x : Bool, (hardSatPMF Φ hΩ β (updateCoord σ i x)).toReal) =
        Real.exp (β * (trueCount σ : ℝ)) / hardSatZ Φ β := by
      rw [Fintype.sum_bool]
      cases hσi : σ i
      · have h_false : Φ.Satisfies (updateCoord σ i false) := by
          rwa [← hσi, updateCoord_self]
        have h_not_true : ¬ Φ.Satisfies (updateCoord σ i true) := fun ht ↦ hf ⟨ht, h_false⟩
        rw [hardSatPMF_apply_of_not_satisfies Φ hΩ β h_not_true,
          show updateCoord σ i false = σ by rw [← hσi, updateCoord_self], hnum]
        simp
      · have h_true : Φ.Satisfies (updateCoord σ i true) := by
          rwa [← hσi, updateCoord_self]
        have h_not_false : ¬ Φ.Satisfies (updateCoord σ i false) := fun hfl ↦ hf ⟨h_true, hfl⟩
        rw [hardSatPMF_apply_of_not_satisfies Φ hΩ β h_not_false,
          show updateCoord σ i true = σ by rw [← hσi, updateCoord_self], hnum]
        simp
    rw [siteCondProb_def, hnum, hden, div_self hmass_pos.ne', Real.log_one, neg_zero]

/-- `hardSatNPL Φ · σ` is continuous on `ℝ`. -/
theorem continuous_hardSatNPL {V : Type*} [Fintype V] (Φ : CNFFormula V) (σ : V → Bool) :
    Continuous fun β : ℝ ↦ hardSatNPL Φ β σ := by
  classical
  unfold hardSatNPL
  refine continuous_sum_finset Finset.univ fun i _ ↦ ?_
  by_cases hf : Φ.IsFlippable σ i
  · simp_rw [ite_eq_left_iff.mpr fun h' ↦ absurd hf h']
    refine Continuous.sub ?_ (continuous_id.mul continuous_const)
    refine Continuous.log ?_ fun β ↦ (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
    exact (Real.continuous_exp.comp (continuous_id.mul continuous_const)).add
      (Real.continuous_exp.comp (continuous_id.mul continuous_const))
  · simp_rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hf]
    exact continuous_const

private lemma exists_hardSatMPLEstimator {V : Type*} [Fintype V] (B : ℝ) (Φ : CNFFormula V)
    (σ : V → Bool) :
    ∃ βHat : ℝ, (0 ≤ B → βHat ∈ Set.Icc (-B) B ∧
      ∀ β ∈ Set.Icc (-B) B, hardSatNPL Φ βHat σ ≤ hardSatNPL Φ β σ) := by
  by_cases hB : 0 ≤ B
  · have hne : (Set.Icc (-B) B).Nonempty := Set.nonempty_Icc.mpr (by linarith)
    rcases isCompact_Icc.exists_isMinOn hne (continuous_hardSatNPL Φ σ).continuousOn with
      ⟨βHat, hmem, hmin⟩
    exact ⟨βHat, fun _ ↦ ⟨hmem, fun β hβ ↦ hmin hβ⟩⟩
  · exact ⟨0, fun h ↦ absurd h hB⟩

/-- Constrained Maximum Pseudo-Likelihood estimator $\widehat{\beta}_\sigma \in [-B, B]$ minimizing
`hardSatNPL Φ · σ` over `[-B, B]`. -/
noncomputable def hardSatMPLEstimator {V : Type*} [Fintype V] (B : ℝ) (Φ : CNFFormula V)
    (σ : V → Bool) : ℝ :=
  (exists_hardSatMPLEstimator B Φ σ).choose

theorem hardSatMPLEstimator_mem_Icc {V : Type*} [Fintype V] {B : ℝ} (hB : 0 ≤ B)
    (Φ : CNFFormula V) (σ : V → Bool) :
    hardSatMPLEstimator B Φ σ ∈ Set.Icc (-B) B :=
  ((exists_hardSatMPLEstimator B Φ σ).choose_spec hB).1

theorem hardSatNPL_hardSatMPLEstimator_le {V : Type*} [Fintype V] {B : ℝ} (hB : 0 ≤ B)
    (Φ : CNFFormula V) (σ : V → Bool) {β : ℝ} (hβ : β ∈ Set.Icc (-B) B) :
    hardSatNPL Φ (hardSatMPLEstimator B Φ σ) σ ≤ hardSatNPL Φ β σ :=
  ((exists_hardSatMPLEstimator B Φ σ).choose_spec hB).2 β hβ

/-- On every satisfying assignment `σ`, `hardSatMPLEstimator B Φ σ` is a constrained MPL estimate of
`hardSatPMF Φ hΩ` on `[-B, B]`. -/
theorem isMPLEstimate_hardSatMPLEstimator {V : Type*} [Fintype V] {B : ℝ} (hB : 0 ≤ B)
    {Φ : CNFFormula V} (hΩ : ∃ σ, Φ.Satisfies σ) {σ : V → Bool} (hσ : Φ.Satisfies σ) :
    IsMPLEstimate (hardSatPMF Φ hΩ) (Set.Icc (-B) B) σ (hardSatMPLEstimator B Φ σ) := by
  refine ⟨hardSatMPLEstimator_mem_Icc hB Φ σ, fun β hβ ↦ ?_⟩
  rw [mplObjective_hardSatPMF_eq_hardSatNPL hΩ _ hσ,
    mplObjective_hardSatPMF_eq_hardSatNPL hΩ _ hσ]
  exact hardSatNPL_hardSatMPLEstimator_le hB Φ σ hβ

/-- First derivative $\phi_1(\beta; \sigma) = \frac{d}{d\beta}\phi(\beta; \sigma)$ of the Hard-SAT
negative log-pseudo-likelihood. -/
noncomputable def hardSatNPLDeriv1 {V : Type*} [Fintype V] (Φ : CNFFormula V) (β : ℝ)
    (σ : V → Bool) : ℝ :=
  deriv (fun b : ℝ ↦ hardSatNPL Φ b σ) β

theorem hardSatNPLDeriv1_def {V : Type*} [Fintype V] (Φ : CNFFormula V) (β : ℝ) (σ : V → Bool) :
    hardSatNPLDeriv1 Φ β σ = deriv (fun b : ℝ ↦ hardSatNPL Φ b σ) β := by rfl

/-- Second derivative $\phi_2(\beta; \sigma) = \frac{d^2}{d\beta^2}\phi(\beta; \sigma)$ of the
Hard-SAT negative log-pseudo-likelihood. -/
noncomputable def hardSatNPLDeriv2 {V : Type*} [Fintype V] (Φ : CNFFormula V) (β : ℝ)
    (σ : V → Bool) : ℝ :=
  deriv (fun b : ℝ ↦ hardSatNPLDeriv1 Φ b σ) β

theorem hardSatNPLDeriv2_def {V : Type*} [Fintype V] (Φ : CNFFormula V) (β : ℝ) (σ : V → Bool) :
    hardSatNPLDeriv2 Φ β σ = deriv (fun b : ℝ ↦ hardSatNPLDeriv1 Φ b σ) β := by rfl

private noncomputable def hardSatLambdaGap (r : ℝ) : ℝ :=
  binaryKLDiv r (1 / 2) * Real.logb 2 (Real.exp 1) - r / 2

private lemma logb_two_exp_one : Real.logb 2 (Real.exp 1) = 1 / Real.log 2 := by
  rw [Real.logb, Real.log_exp]

private lemma hardSatLambdaGap_quarter_pos : 0 < hardSatLambdaGap (1 / 4) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold hardSatLambdaGap
  rw [logb_two_exp_one, binaryKLDiv_def,
    show (1 / 4 : ℝ) / (1 / 2) = (2 : ℝ)⁻¹ by norm_num,
    show (1 - 1 / 4 : ℝ) / (1 - 1 / 2) = (3 : ℝ) / 2 by norm_num,
    Real.log_inv, Real.log_div (by norm_num) (by norm_num)]
  have h98 : Real.log ((2 : ℝ) ^ 3) < Real.log ((3 : ℝ) ^ 2) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h98
  push_cast at h98
  have hpos : 0 < (6 * Real.log 3 - 9 * Real.log 2) / (8 * Real.log 2) :=
    div_pos (by linarith) (by positivity)
  convert hpos using 1
  field_simp [hlog2_pos.ne']
  ring

private lemma strictAntiOn_hardSatLambdaGap :
    StrictAntiOn hardSatLambdaGap (Set.Ioo (0 : ℝ) (1 / 2)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hderiv : ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt hardSatLambdaGap ((Real.log r - Real.log (1 - r)) / Real.log 2 - 1 / 2) r := by
    intro r hr
    have hr0 : r ≠ 0 := hr.1.ne'
    have hr1 : 1 - r ≠ 0 := by linarith [hr.2]
    have hmem01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, by linarith [hr.2]⟩
    have heq : ∀ᶠ x in 𝓝 r, binaryKLDiv x (1 / 2) =
        x * Real.log x + (1 - x) * Real.log (1 - x) + Real.log 2 := by
      filter_upwards [isOpen_Ioo.mem_nhds hmem01] with x hx
      rw [binaryKLDiv_def, show x / (1 / 2 : ℝ) = 2 * x by ring,
        show (1 - x) / (1 - 1 / 2 : ℝ) = 2 * (1 - x) by ring,
        Real.log_mul (by norm_num) hx.1.ne',
        Real.log_mul (by norm_num) (sub_pos.mpr hx.2).ne']
      ring
    have hd1 : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (Real.log r + 1) r :=
      Real.hasDerivAt_mul_log hr0
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) r := by
      have hs := (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)
      rw [show (0 : ℝ) - 1 = -1 by ring] at hs
      exact hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hd2 : HasDerivAt (fun x : ℝ ↦ (1 - x) * Real.log (1 - x)) (-(Real.log (1 - r) + 1)) r := by
      have hm := hsub.mul (hsub.log hr1)
      have heqm : (-1 : ℝ) * Real.log (1 - r) + (1 - r) * (-1 / (1 - r)) =
          -(Real.log (1 - r) + 1) := by field_simp [hr1]; ring
      rw [heqm] at hm
      exact hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hd_sum : HasDerivAt (fun x : ℝ ↦ x * Real.log x + (1 - x) * Real.log (1 - x) + Real.log 2)
        (Real.log r - Real.log (1 - r)) r := by
      have ha := (hd1.add hd2).add_const (Real.log 2)
      have heqa : Real.log r + 1 + -(Real.log (1 - r) + 1) = Real.log r - Real.log (1 - r) := by
        ring
      rw [heqa] at ha
      exact ha.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hd_kl : HasDerivAt (fun x : ℝ ↦ binaryKLDiv x (1 / 2))
        (Real.log r - Real.log (1 - r)) r :=
      hd_sum.congr_of_eventuallyEq heq
    have hd_gap := (hd_kl.div_const (Real.log 2)).sub ((hasDerivAt_id r).div_const 2)
    refine hd_gap.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [hardSatLambdaGap, logb_two_exp_one, div_eq_mul_inv]
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (1 / 2))
    (fun r hr ↦ (hderiv r hr).continuousAt.continuousWithinAt) fun r hr ↦ ?_
  rw [isOpen_Ioo.interior_eq] at hr
  rw [(hderiv r hr).deriv]
  have hlt : Real.log r < Real.log (1 - r) :=
    Real.log_lt_log hr.1 (by linarith [hr.2])
  have hdiv_neg : (Real.log r - Real.log (1 - r)) / Real.log 2 < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr hlt) hlog2_pos
  linarith

private lemma hardSatLambdaGap_two_sevenths_neg : hardSatLambdaGap (2 / 7) < 0 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold hardSatLambdaGap
  rw [logb_two_exp_one, binaryKLDiv_def,
    show (2 / 7 : ℝ) / (1 / 2) = (4 : ℝ) / 7 by norm_num,
    show (1 - 2 / 7 : ℝ) / (1 - 1 / 2) = (10 : ℝ) / 7 by norm_num,
    Real.log_div (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num)]
  have hpow : Real.log ((4 : ℝ) ^ 4 * (10 : ℝ) ^ 10) < Real.log ((2 : ℝ) ^ 2 * (7 : ℝ) ^ 14) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hpow
  push_cast at hpow
  have hneg : (4 * Real.log 4 + 10 * Real.log 10 - 14 * Real.log 7 - 2 * Real.log 2) /
      (14 * Real.log 2) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by positivity)
  convert hneg using 1
  field_simp [hlog2_pos.ne']
  ring

private lemma hardSatLambdaGap_eleven_thirtyninths_pos : 0 < hardSatLambdaGap (11 / 39) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold hardSatLambdaGap
  rw [logb_two_exp_one, binaryKLDiv_def,
    show (11 / 39 : ℝ) / (1 / 2) = (22 : ℝ) / 39 by norm_num,
    show (1 - 11 / 39 : ℝ) / (1 - 1 / 2) = (56 : ℝ) / 39 by norm_num,
    Real.log_div (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num)]
  have hpow : Real.log ((2 : ℝ) ^ 11 * (39 : ℝ) ^ 78) <
      Real.log ((22 : ℝ) ^ 22 * (56 : ℝ) ^ 56) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hpow
  push_cast at hpow
  have hpos : 0 < (22 * Real.log 22 + 56 * Real.log 56 - 78 * Real.log 39 - 11 * Real.log 2) /
      (78 * Real.log 2) :=
    div_pos (by linarith) (by positivity)
  convert hpos using 1
  field_simp [hlog2_pos.ne']
  ring

private lemma exists_unique_hardSatLambda :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      binaryKLDiv r (1 / 2) * Real.logb 2 (Real.exp 1) = r / 2 := by
  have hcont : ContinuousOn hardSatLambdaGap (Set.Icc (1 / 4 : ℝ) (2 / 7)) := by
    refine ContinuousOn.sub ?_ (continuousOn_id.div_const 2)
    refine ContinuousOn.mul ?_ continuousOn_const
    exact (continuousOn_binaryKLDiv_prod.comp_continuous
      (continuous_id.prodMk continuous_const)
      fun _ ↦ ⟨trivial, by norm_num, by norm_num⟩).continuousOn
  have hivt := intermediate_value_Icc' (by norm_num : (1 / 4 : ℝ) ≤ 2 / 7) hcont
    ⟨hardSatLambdaGap_two_sevenths_neg.le, hardSatLambdaGap_quarter_pos.le⟩
  rcases hivt with ⟨r, hr_mem, hr0⟩
  have hr_ioo : r ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨by linarith [hr_mem.1], by linarith [hr_mem.2]⟩
  refine ⟨r, ⟨hr_ioo, sub_eq_zero.mp hr0⟩, ?_⟩
  rintro y ⟨hy_ioo, hy_eq⟩
  have hy0 : hardSatLambdaGap y = 0 := sub_eq_zero.mpr hy_eq
  exact strictAntiOn_hardSatLambdaGap.injOn hy_ioo hr_ioo (hy0.trans hr0.symm)

/-- The marking threshold constant $\lambda \in (0, 1/2)$ defined as the unique solution to
$\mathrm{KL}(\lambda \parallel 1/2) \log_2 e = \lambda / 2$. -/
noncomputable def hardSatLambda : ℝ :=
  exists_unique_hardSatLambda.choose

theorem hardSatLambda_mem_Ioo : hardSatLambda ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
  exists_unique_hardSatLambda.choose_spec.1.1

theorem hardSatLambda_pos : 0 < hardSatLambda :=
  hardSatLambda_mem_Ioo.1

theorem hardSatLambda_lt_half : hardSatLambda < 1 / 2 :=
  hardSatLambda_mem_Ioo.2

theorem hardSatLambda_spec :
    binaryKLDiv hardSatLambda (1 / 2) * Real.logb 2 (Real.exp 1) = hardSatLambda / 2 :=
  exists_unique_hardSatLambda.choose_spec.1.2

theorem hardSatLambda_unique {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (heq : binaryKLDiv r (1 / 2) * Real.logb 2 (Real.exp 1) = r / 2) :
    r = hardSatLambda :=
  exists_unique_hardSatLambda.choose_spec.2 r ⟨hr, heq⟩

theorem hardSatLambda_lt_two_sevenths : hardSatLambda < 2 / 7 := by
  by_contra! hge
  have hmem : (2 / 7 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hanti : hardSatLambdaGap hardSatLambda ≤ hardSatLambdaGap (2 / 7) := by
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [heq]
    · exact (strictAntiOn_hardSatLambdaGap hmem hardSatLambda_mem_Ioo hlt).le
  have hzero : hardSatLambdaGap hardSatLambda = 0 := sub_eq_zero.mpr hardSatLambda_spec
  linarith [hardSatLambdaGap_two_sevenths_neg]

theorem eleven_thirtyninths_lt_hardSatLambda : 11 / 39 < hardSatLambda := by
  by_contra! hle
  have hmem : (11 / 39 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hanti : hardSatLambdaGap (11 / 39) ≤ hardSatLambdaGap hardSatLambda := by
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq]
    · exact (strictAntiOn_hardSatLambdaGap hardSatLambda_mem_Ioo hmem hlt).le
  have hzero : hardSatLambdaGap hardSatLambda = 0 := sub_eq_zero.mpr hardSatLambda_spec
  linarith [hardSatLambdaGap_eleven_thirtyninths_pos]

/-- Strict lower bound $7 < 2 / \lambda$ on the reciprocal marking constant. -/
theorem seven_lt_two_div_hardSatLambda : 7 < 2 / hardSatLambda := by
  rw [lt_div_iff₀ hardSatLambda_pos]
  linarith [hardSatLambda_lt_two_sevenths]

/-- Tight rational upper bound $2 / \lambda < 78 / 11 < 7.1$ on the reciprocal marking constant. -/
theorem two_div_hardSatLambda_lt : 2 / hardSatLambda < 78 / 11 := by
  rw [div_lt_iff₀ hardSatLambda_pos]
  linarith [eleven_thirtyninths_lt_hardSatLambda]

/-- Refutation of the numerical bound $2 / \lambda \le 6.45$ stated in `output.tex` lines 762 and
790 (`arXiv:2311.03332v1`). -/
theorem not_two_div_hardSatLambda_le_645 : ¬ (2 / hardSatLambda ≤ (645 / 100 : ℝ)) := by
  linarith [seven_lt_two_div_hardSatLambda]

end HardSAT

end Papers.arxiv_2311_03332
