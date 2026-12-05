module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diptarka Chakraborty, Sourav Chakraborty,
   Gunjan Kumar, Kuldeep S. Meel, "Approximate Model Counting: Is SAT Oracle More Powerful than
   NP Oracle?", arXiv:2306.10281, https://arxiv.org/abs/2306.10281, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2023.129. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Computability.Circuit.Formula
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Approximate Model Counting Query Lower Bounds

This module defines the foundational objects for the query complexity lower bound on approximate
model counting under standard Lean axioms: Boolean formula solution sets, exact Boole--Shannon
formula synthesis from subsets, permutation actions on solution sets,
$(1 + \varepsilon)$-approximate model count estimates, the $\mathsf{SAT\textrm{-}Sample}$ and
$\mathsf{SAT}$ oracles, and adaptive $q$-query deterministic and randomized model counters.

## Main declarations

- `Papers.arxiv_2306_10281.sol`, `Papers.arxiv_2306_10281.formulaOfSet`,
  `Papers.arxiv_2306_10281.permuteSet`: solution sets of De Morgan Boolean formulas over `Fin n`,
  exact Boole--Shannon formula synthesis from a solution set, and solution-set relabeling by
  permutations of `Fin n → Bool`.
- `Papers.arxiv_2306_10281.IsApproxEst`: multiplicative $(1 + \varepsilon)$-approximation
  predicate for a model count.
- `Papers.arxiv_2306_10281.uniformFinsetPMF`, `Papers.arxiv_2306_10281.satSampleOracle`,
  `Papers.arxiv_2306_10281.IsSatOracle`: the uniform distribution on a nonempty finite set, the
  uniform $\mathsf{SAT\textrm{-}Sample}$ oracle returning a uniform random satisfying assignment of
  $\varphi \wedge \psi$ (or `none` if unsatisfiable), and the deterministic arbitrary
  $\mathsf{SAT}$ oracle predicate.
- `Papers.arxiv_2306_10281.DetQueryCounter`,
  `Papers.arxiv_2306_10281.DetQueryCounter.runSatSamplePrefix`,
  `Papers.arxiv_2306_10281.DetQueryCounter.runSatSampleTrace`,
  `Papers.arxiv_2306_10281.DetQueryCounter.runSatSample`,
  `Papers.arxiv_2306_10281.DetQueryCounter.satSampleErrorProb`,
  `Papers.arxiv_2306_10281.DetQueryCounter.runSatOraclePrefix`,
  `Papers.arxiv_2306_10281.DetQueryCounter.runSatOracleTrace`,
  `Papers.arxiv_2306_10281.DetQueryCounter.runSatOracle`,
  `Papers.arxiv_2306_10281.RandQueryCounter`,
  `Papers.arxiv_2306_10281.RandQueryCounter.IsSatSampleApproxCounter`,
  `Papers.arxiv_2306_10281.RandQueryCounter.IsSatOracleApproxCounter`: adaptive $q$-query
  deterministic and randomized counters under $\mathsf{SAT\textrm{-}Sample}$ and $\mathsf{SAT}$
  oracles.

## Source correspondence

Formalizes the core definitions from Diptarka Chakraborty, Sourav Chakraborty, Gunjan Kumar, and
Kuldeep S. Meel, *Approximate Model Counting: Is SAT Oracle More Powerful than NP Oracle?*
(`arXiv:2306.10281v1`):

- Section 1 (`introduction.tex`, Approximate Model Counting & Technical Overview):
  `IsApproxEst`, `IsSatOracle`, `RandQueryCounter.IsSatOracleApproxCounter`,
  `RandQueryCounter.IsSatSampleApproxCounter`.
- Section 2 (`mainfile.tex`, Notations and Preliminaries — solution sets, oracles and query model):
  `sol`, `formulaOfSet`, `sol_formulaOfSet`, `satSampleOracle`, `DetQueryCounter`,
  `RandQueryCounter`.

## Formalization Notes

None.
-/

public section

universe u

open scoped ENNReal

namespace Papers.arxiv_2306_10281

/-! ### Boolean Formulas, Solution Sets, and Permutations -/

section SolutionSets

/-- The finite set of satisfying assignments of a De Morgan Boolean formula $\varphi$ over
`Fin n`. -/
def sol {n : ℕ} (φ : BooleanCircuit.Formula (Fin n)) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun τ ↦ φ.eval τ = true

/-- Definitional unfolding of `sol`. -/
lemma sol_def {n : ℕ} (φ : BooleanCircuit.Formula (Fin n)) :
    sol φ = Finset.univ.filter fun τ ↦ φ.eval τ = true := by rfl

/-- Membership characterization for the solution set `sol`. -/
@[simp, grind =]
lemma mem_sol_iff {n : ℕ} {φ : BooleanCircuit.Formula (Fin n)} {τ : Fin n → Bool} :
    τ ∈ sol φ ↔ φ.eval τ = true := by
  simp only [sol_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The solution set of a conjunction $\varphi \wedge \psi$ is the intersection of their solution
sets. -/
@[simp]
lemma sol_inf {n : ℕ} (φ ψ : BooleanCircuit.Formula (Fin n)) :
    sol (φ.inf ψ) = sol φ ∩ sol ψ := by
  ext τ
  simp only [mem_sol_iff, BooleanCircuit.Formula.eval_inf, Finset.mem_inter, Bool.inf_eq_band,
    Bool.and_eq_true]

/-- The solution set of `Formula.top` is `Finset.univ`. -/
@[simp]
lemma sol_top {n : ℕ} : sol (BooleanCircuit.Formula.top : BooleanCircuit.Formula (Fin n)) =
    Finset.univ := by
  ext τ
  simp only [mem_sol_iff, BooleanCircuit.Formula.eval_top, Finset.mem_univ, iff_true]
  rfl

/-- The solution set of `Formula.bot` is the empty finset. -/
@[simp]
lemma sol_bot {n : ℕ} : sol (BooleanCircuit.Formula.bot : BooleanCircuit.Formula (Fin n)) = ∅ := by
  ext τ
  simp only [mem_sol_iff, BooleanCircuit.Formula.eval_bot, Finset.notMem_empty, iff_false]
  exact Bool.false_ne_true

/-- The solution set of a disjunction $\varphi \vee \psi$ is the union of their solution sets. -/
@[simp]
lemma sol_sup {n : ℕ} (φ ψ : BooleanCircuit.Formula (Fin n)) :
    sol (φ.sup ψ) = sol φ ∪ sol ψ := by
  ext τ
  simp only [mem_sol_iff, BooleanCircuit.Formula.eval_sup, Finset.mem_union, Bool.sup_eq_bor,
    Bool.or_eq_true]

/-- A canonical De Morgan Boolean formula over `Fin n` whose solution set is exactly $A$,
constructed via Boole--Shannon cofactor synthesis. -/
def formulaOfSet {n : ℕ} (A : Finset (Fin n → Bool)) : BooleanCircuit.Formula (Fin n) :=
  BooleanCircuit.shannonFormula (fun τ ↦ decide (τ ∈ A))

/-- Definitional unfolding of `formulaOfSet`. -/
lemma formulaOfSet_def {n : ℕ} (A : Finset (Fin n → Bool)) :
    formulaOfSet A = BooleanCircuit.shannonFormula (fun τ ↦ decide (τ ∈ A)) := by rfl

/-- The solution set of `formulaOfSet A` is exactly $A$. -/
@[simp]
lemma sol_formulaOfSet {n : ℕ} (A : Finset (Fin n → Bool)) :
    sol (formulaOfSet A) = A := by
  ext τ
  simp only [mem_sol_iff, formulaOfSet_def, BooleanCircuit.eval_shannonFormula, decide_eq_true_eq]

/-- Applies a permutation $\sigma$ of `Fin n → Bool` pointwise to a finite set of assignments. -/
def permuteSet {n : ℕ} (σ : Equiv.Perm (Fin n → Bool)) (A : Finset (Fin n → Bool)) :
    Finset (Fin n → Bool) :=
  A.map σ.toEmbedding

/-- Definitional unfolding of `permuteSet`. -/
lemma permuteSet_def {n : ℕ} (σ : Equiv.Perm (Fin n → Bool)) (A : Finset (Fin n → Bool)) :
    permuteSet σ A = A.map σ.toEmbedding := by rfl

/-- Permuting a set of assignments preserves its cardinality. -/
@[simp]
lemma card_permuteSet {n : ℕ} (σ : Equiv.Perm (Fin n → Bool)) (A : Finset (Fin n → Bool)) :
    (permuteSet σ A).card = A.card := by
  rw [permuteSet_def, Finset.card_map]

/-- Membership characterization for `permuteSet`: $x \in \sigma(A)$ iff
$\sigma^{-1}(x) \in A$. -/
@[simp]
lemma mem_permuteSet_iff {n : ℕ} {σ : Equiv.Perm (Fin n → Bool)} {A : Finset (Fin n → Bool)}
    {x : Fin n → Bool} : x ∈ permuteSet σ A ↔ σ.symm x ∈ A := by
  simp only [permuteSet_def, Finset.mem_map_equiv]

/-- Permuting a set of assignments distributes over intersection. -/
@[simp]
lemma permuteSet_inter {n : ℕ} (σ : Equiv.Perm (Fin n → Bool)) (A B : Finset (Fin n → Bool)) :
    permuteSet σ (A ∩ B) = permuteSet σ A ∩ permuteSet σ B := by
  ext x
  simp only [mem_permuteSet_iff, Finset.mem_inter]

/-- Applying $\sigma^{-1}$ after $\sigma$ to a set of assignments recovers the original set. -/
@[simp]
lemma permuteSet_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin n → Bool)) (A : Finset (Fin n → Bool)) :
    permuteSet σ.symm (permuteSet σ A) = A := by
  ext x
  simp only [mem_permuteSet_iff, Equiv.symm_symm, Equiv.symm_apply_apply]

/-- Applying $\sigma$ after $\sigma^{-1}$ to a set of assignments recovers the original set. -/
@[simp]
lemma permuteSet_apply_symm {n : ℕ} (σ : Equiv.Perm (Fin n → Bool)) (A : Finset (Fin n → Bool)) :
    permuteSet σ (permuteSet σ.symm A) = A := by
  ext x
  simp only [mem_permuteSet_iff, Equiv.symm_symm, Equiv.apply_symm_apply]

end SolutionSets

/-! ### Approximate Model Counting Predicate -/

section ApproxEst

/-- A real estimate $\mathrm{est}$ is a $(1 + \varepsilon)$-multiplicative approximation of a
natural model count $c$ if $c / (1 + \varepsilon) \le \mathrm{est} \le (1 + \varepsilon) c$. -/
def IsApproxEst (c : ℕ) (ε est : ℝ) : Prop :=
  (c : ℝ) / (1 + ε) ≤ est ∧ est ≤ (1 + ε) * c

/-- Definitional unfolding of `IsApproxEst`. -/
lemma isApproxEst_def (c : ℕ) (ε est : ℝ) :
    IsApproxEst c ε est = ((c : ℝ) / (1 + ε) ≤ est ∧ est ≤ (1 + ε) * c) := by rfl

/-- Equivalence unfolding `IsApproxEst`. -/
@[simp, grind =]
lemma isApproxEst_iff {c : ℕ} {ε est : ℝ} :
    IsApproxEst c ε est ↔ (c : ℝ) / (1 + ε) ≤ est ∧ est ≤ (1 + ε) * c := by rfl

/-- For any $\varepsilon \ge 0$, the exact count $c$ satisfies `IsApproxEst`. -/
lemma isApproxEst_self (c : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsApproxEst c ε (c : ℝ) := by
  rw [isApproxEst_iff]
  have h1 : (1 : ℝ) ≤ 1 + ε := by linarith
  have hpos : (0 : ℝ) < 1 + ε := by linarith
  have hc : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  constructor
  · rw [div_le_iff₀ hpos]; nlinarith
  · nlinarith

end ApproxEst

/-! ### $\mathsf{SAT\textrm{-}Sample}$ and $\mathsf{SAT}$ Oracles -/

section Oracles

/-- The uniform `PMF` over a nonempty finite set $S$, assigning mass $|S|^{-1}$ to each
$x \in S$ and $0$ outside $S$. -/
noncomputable def uniformFinsetPMF {α : Type*} (S : Finset α) (hS : S.Nonempty) : PMF α :=
  PMF.ofFinset (fun x ↦ @ite ℝ≥0∞ (x ∈ S) (Classical.propDecidable _) (S.card : ℝ≥0∞)⁻¹ 0) S
    (by
      classical
      have hcard0 : (S.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
      have hcardTop : (S.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top S.card
      calc
        ∑ x ∈ S, @ite ℝ≥0∞ (x ∈ S) (Classical.propDecidable _) (S.card : ℝ≥0∞)⁻¹ 0
            = ∑ _x ∈ S, (S.card : ℝ≥0∞)⁻¹ :=
          Finset.sum_congr rfl fun x hx ↦ ite_eq_left hx
        _ = (S.card : ℝ≥0∞) * (S.card : ℝ≥0∞)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ = 1 := ENNReal.mul_inv_cancel hcard0 hcardTop)
    (fun x hx ↦ ite_eq_right hx)

/-- Pointwise evaluation of `uniformFinsetPMF`. -/
lemma uniformFinsetPMF_apply {α : Type*} (S : Finset α) (hS : S.Nonempty) (x : α) :
    uniformFinsetPMF S hS x =
      @ite ℝ≥0∞ (x ∈ S) (Classical.propDecidable _) (S.card : ℝ≥0∞)⁻¹ 0 := by rfl

/-- The $\mathsf{SAT\textrm{-}Sample}$ oracle on input formula $\varphi$ and query formula $\psi$:
if $\varphi \wedge \psi$ is satisfiable, returns a uniformly random satisfying assignment wrapped in
`some`; otherwise returns `none` with probability $1$. -/
noncomputable def satSampleOracle {n : ℕ} (φ ψ : BooleanCircuit.Formula (Fin n)) :
    PMF (Option (Fin n → Bool)) :=
  if h : (sol (φ.inf ψ)).Nonempty then
    (uniformFinsetPMF (sol (φ.inf ψ)) h).map some
  else
    PMF.pure none

/-- Definitional unfolding of `satSampleOracle`. -/
lemma satSampleOracle_def {n : ℕ} (φ ψ : BooleanCircuit.Formula (Fin n)) :
    satSampleOracle φ ψ =
      if h : (sol (φ.inf ψ)).Nonempty then
        (uniformFinsetPMF (sol (φ.inf ψ)) h).map some
      else
        PMF.pure none := by rfl

/-- When $\varphi \wedge \psi$ has no satisfying assignments, `satSampleOracle φ ψ` is
`PMF.pure none`. -/
lemma satSampleOracle_eq_pure_none {n : ℕ} {φ ψ : BooleanCircuit.Formula (Fin n)}
    (h : sol (φ.inf ψ) = ∅) :
    satSampleOracle φ ψ = PMF.pure none := by
  rw [satSampleOracle_def]
  have hne : ¬ (sol (φ.inf ψ)).Nonempty := by rw [h]; exact Finset.not_nonempty_empty
  exact dite_eq_right hne

/-- Probability that `satSampleOracle φ ψ` returns `none`: $1$ if $\varphi \wedge \psi$ is
unsatisfiable and $0$ otherwise. -/
lemma satSampleOracle_apply_none {n : ℕ} (φ ψ : BooleanCircuit.Formula (Fin n)) :
    satSampleOracle φ ψ none = if sol (φ.inf ψ) = ∅ then 1 else 0 := by
  rw [satSampleOracle_def]
  by_cases hne : (sol (φ.inf ψ)).Nonempty
  · rw [dite_eq_left hne, ite_eq_right hne.ne_empty, PMF.map_apply]
    simpa only [reduceCtorEq, ↓reduceIte] using (tsum_zero (α := ℝ≥0∞) (β := Fin n → Bool))
  · have hemp : sol (φ.inf ψ) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [dite_eq_right hne, ite_eq_left hemp]
    simp only [PMF.pure_apply, ↓reduceIte]

/-- Probability that `satSampleOracle φ ψ` returns `some τ`:
$|\mathsf{sol}(\varphi \wedge \psi)|^{-1}$ when $\tau \in \mathsf{sol}(\varphi \wedge \psi)$ and
$0$ otherwise. -/
lemma satSampleOracle_apply_some {n : ℕ} (φ ψ : BooleanCircuit.Formula (Fin n))
    (τ : Fin n → Bool) :
    satSampleOracle φ ψ (some τ) =
      if τ ∈ sol (φ.inf ψ) then ((sol (φ.inf ψ)).card : ℝ≥0∞)⁻¹ else 0 := by
  rw [satSampleOracle_def]
  by_cases hne : (sol (φ.inf ψ)).Nonempty
  · rw [dite_eq_left hne, PMF.map_apply, tsum_eq_single τ]
    · simp only [↓reduceIte, uniformFinsetPMF_apply]
      by_cases hmem : τ ∈ sol (φ.inf ψ)
      · rw [ite_eq_left hmem, ite_eq_left hmem]
      · rw [ite_eq_right hmem, ite_eq_right hmem]
    · intro x hx
      simp only [Option.some.injEq, ite_eq_right hx.symm]
  · have hemp : sol (φ.inf ψ) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hnot : τ ∉ sol (φ.inf ψ) := by rw [hemp]; exact Finset.notMem_empty τ
    rw [dite_eq_right hne, ite_eq_right hnot]
    simp only [PMF.pure_apply, reduceCtorEq, ↓reduceIte]

/-- `satSampleOracle φ ψ` depends on $\varphi$ and $\psi$ only through the solution set
$\mathsf{sol}(\varphi \wedge \psi)$. -/
lemma satSampleOracle_eq_of_sol_eq {n : ℕ} {φ₁ φ₂ ψ₁ ψ₂ : BooleanCircuit.Formula (Fin n)}
    (h : sol (φ₁.inf ψ₁) = sol (φ₂.inf ψ₂)) :
    satSampleOracle φ₁ ψ₁ = satSampleOracle φ₂ ψ₂ := by
  ext o
  cases o with
  | none => rw [satSampleOracle_apply_none, satSampleOracle_apply_none, h]
  | some τ => rw [satSampleOracle_apply_some, satSampleOracle_apply_some, h]

/-- Equivariance of `satSampleOracle` under permutations of `Fin n → Bool`: pushing forward
`satSampleOracle φ ψ` along `Option.map σ` yields `satSampleOracle φ' ψ'` whenever
$\mathsf{sol}(\varphi' \wedge \psi') = \sigma(\mathsf{sol}(\varphi \wedge \psi))$. -/
lemma satSampleOracle_permute {n : ℕ} (σ : Equiv.Perm (Fin n → Bool))
    {φ ψ φ' ψ' : BooleanCircuit.Formula (Fin n)}
    (h : sol (φ'.inf ψ') = permuteSet σ (sol (φ.inf ψ))) :
    (satSampleOracle φ ψ).map (Option.map σ) = satSampleOracle φ' ψ' := by
  ext o
  cases o with
  | none =>
    rw [PMF.map_apply, satSampleOracle_apply_none, tsum_eq_single (none : Option (Fin n → Bool))]
    · simp only [Option.map_none, ↓reduceIte, satSampleOracle_apply_none, h, permuteSet_def,
        Finset.map_eq_empty]
    · intro x hx
      cases x with
      | none => exact absurd rfl hx
      | some _ => simp only [Option.map_some, reduceCtorEq, ↓reduceIte]
  | some τ =>
    rw [PMF.map_apply, satSampleOracle_apply_some, tsum_eq_single (some (σ.symm τ))]
    · simp only [Option.map_some, Equiv.apply_symm_apply, ↓reduceIte,
        satSampleOracle_apply_some, h, mem_permuteSet_iff, card_permuteSet]
    · intro x hx
      cases x with
      | none => simp only [Option.map_none, reduceCtorEq, ↓reduceIte]
      | some τ' =>
        simp only [Option.map_some, Option.some.injEq]
        refine ite_eq_right fun hEq ↦ hx ?_
        congr 1; rw [hEq, Equiv.symm_apply_apply]

/-- A deterministic $\mathsf{SAT}$ oracle takes a Boolean formula $\psi$ over `Fin n` and returns
an arbitrary satisfying assignment `some s` with $s \in \mathsf{sol}(\psi)$ when $\psi$ is
satisfiable, and `none` when $\mathsf{sol}(\psi) = \emptyset$. -/
def IsSatOracle (n : ℕ) (O : BooleanCircuit.Formula (Fin n) → Option (Fin n → Bool)) : Prop :=
  ∀ ψ, (∀ s, O ψ = some s → s ∈ sol ψ) ∧ (O ψ = none ↔ sol ψ = ∅)

/-- Definitional unfolding of `IsSatOracle`. -/
lemma isSatOracle_def (n : ℕ) (O : BooleanCircuit.Formula (Fin n) → Option (Fin n → Bool)) :
    IsSatOracle n O = ∀ ψ, (∀ s, O ψ = some s → s ∈ sol ψ) ∧ (O ψ = none ↔ sol ψ = ∅) := by rfl

/-- Equivalence unfolding `IsSatOracle`. -/
@[simp, grind =]
lemma isSatOracle_iff {n : ℕ} {O : BooleanCircuit.Formula (Fin n) → Option (Fin n → Bool)} :
    IsSatOracle n O ↔ ∀ ψ, (∀ s, O ψ = some s → s ∈ sol ψ) ∧ (O ψ = none ↔ sol ψ = ∅) := by rfl

end Oracles

/-! ### Adaptive $q$-Query Model Counters -/

section QueryCounters

/-- A deterministic adaptive $q$-query model counter on $n$-variable Boolean formulas. At step
$i \in \mathrm{Fin}\, q$, given the length-$i$ transcript of previous oracle answers, it selects a
query formula `query i hist` (queried as $\varphi \wedge \psi$ against the oracle). After all $q$
answers are collected, it produces a real-valued count estimate `output trace`. -/
structure DetQueryCounter (n q : ℕ) where
  /-- Adaptive query selection at step $i \in \mathrm{Fin}\, q$ given the first $i$ answers. -/
  query : (i : Fin q) → (Fin i.val → Option (Fin n → Bool)) → BooleanCircuit.Formula (Fin n)
  /-- Final real-valued estimate produced from the length-$q$ transcript of oracle answers. -/
  output : (Fin q → Option (Fin n → Bool)) → ℝ

namespace DetQueryCounter

/-- Distribution over length-$i$ answer transcripts produced by running a deterministic $q$-query
counter $D$ for $i \le q$ steps on input $\varphi$ against `satSampleOracle`. -/
noncomputable def runSatSamplePrefix {n q : ℕ} (D : DetQueryCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) :
    (i : ℕ) → (hi : i ≤ q) → PMF (Fin i → Option (Fin n → Bool))
  | 0, _ => PMF.pure Fin.elim0
  | i + 1, hi =>
    (D.runSatSamplePrefix φ i (Nat.le_of_succ_le hi)).bind fun hist ↦
      (satSampleOracle φ (D.query ⟨i, hi⟩ hist)).map fun a ↦ Fin.snoc hist a

/-- Base-case ($i = 0$) equation for `DetQueryCounter.runSatSamplePrefix`. -/
@[simp]
lemma runSatSamplePrefix_zero {n q : ℕ} (D : DetQueryCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) :
    D.runSatSamplePrefix φ 0 (Nat.zero_le q) = PMF.pure Fin.elim0 := by rfl

/-- Inductive-step equation for `DetQueryCounter.runSatSamplePrefix`. -/
@[simp]
lemma runSatSamplePrefix_succ {n q : ℕ} (D : DetQueryCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) (i : ℕ) (hi : i + 1 ≤ q) :
    D.runSatSamplePrefix φ (i + 1) hi =
      (D.runSatSamplePrefix φ i (Nat.le_of_succ_le hi)).bind fun hist ↦
        (satSampleOracle φ (D.query ⟨i, hi⟩ hist)).map fun a ↦ Fin.snoc hist a := by rfl

/-- Exact point mass of `DetQueryCounter.runSatSamplePrefix` at a length-$(i+1)$ transcript:
the mass of its length-$i$ prefix `Fin.init tr` times the step-$i$ oracle probability of
`tr (Fin.last i)`. -/
lemma runSatSamplePrefix_succ_apply {n q : ℕ} (D : DetQueryCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) (i : ℕ) (hi : i + 1 ≤ q)
    (tr : Fin (i + 1) → Option (Fin n → Bool)) :
    D.runSatSamplePrefix φ (i + 1) hi tr =
      D.runSatSamplePrefix φ i (Nat.le_of_succ_le hi) (Fin.init tr) *
        satSampleOracle φ (D.query ⟨i, hi⟩ (Fin.init tr)) (tr (Fin.last i)) := by
  rw [runSatSamplePrefix_succ, PMF.bind_apply, tsum_eq_single (Fin.init tr)]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single (tr (Fin.last i))]
    · simp only [Fin.snoc_init_self, ↓reduceIte]
    · intro a ha
      refine ite_eq_right fun hEq ↦ ha ?_
      have hlast := congr_fun hEq (Fin.last i)
      simpa only [Fin.snoc_last] using hlast.symm
  · intro hist hne
    suffices ((satSampleOracle φ (D.query ⟨i, hi⟩ hist)).map fun a ↦ Fin.snoc hist a) tr = 0 by
      rw [this, mul_zero]
    rw [PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun a ↦ ?_
    refine ite_eq_right fun hEq ↦ hne ?_
    funext j
    have hj := congr_fun hEq j.castSucc
    simp only [Fin.snoc_castSucc] at hj
    exact hj.symm

/-- Distribution over full length-$q$ answer transcripts of $D$ on input $\varphi$ against
`satSampleOracle`. -/
noncomputable def runSatSampleTrace {n q : ℕ} (D : DetQueryCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) : PMF (Fin q → Option (Fin n → Bool)) :=
  D.runSatSamplePrefix φ q le_rfl

/-- Definitional unfolding of `DetQueryCounter.runSatSampleTrace`. -/
lemma runSatSampleTrace_def {n q : ℕ} (D : DetQueryCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) :
    D.runSatSampleTrace φ = D.runSatSamplePrefix φ q le_rfl := by rfl

/-- Output distribution of $D$ on input $\varphi$ against `satSampleOracle`. -/
noncomputable def runSatSample {n q : ℕ} (D : DetQueryCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) : PMF ℝ :=
  (D.runSatSampleTrace φ).map D.output

/-- Definitional unfolding of `DetQueryCounter.runSatSample`. -/
lemma runSatSample_def {n q : ℕ} (D : DetQueryCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) :
    D.runSatSample φ = (D.runSatSampleTrace φ).map D.output := by rfl

/-- Probability (in `ℝ≥0∞`) that $D$ fails to output a $(1 + \varepsilon)$-approximation of
$|\mathsf{sol}(\varphi)|$ when interacting with `satSampleOracle`. -/
noncomputable def satSampleErrorProb {n q : ℕ} (D : DetQueryCounter n q) (ε : ℝ)
    (φ : BooleanCircuit.Formula (Fin n)) : ℝ≥0∞ :=
  (D.runSatSample φ).toOuterMeasure {est : ℝ | ¬ IsApproxEst (sol φ).card ε est}

/-- Definitional unfolding of `DetQueryCounter.satSampleErrorProb`. -/
lemma satSampleErrorProb_def {n q : ℕ} (D : DetQueryCounter n q) (ε : ℝ)
    (φ : BooleanCircuit.Formula (Fin n)) :
    D.satSampleErrorProb ε φ =
      (D.runSatSample φ).toOuterMeasure {est : ℝ | ¬ IsApproxEst (sol φ).card ε est} := by rfl

/-- `satSampleErrorProb` expressed as a sum over all length-$q$ oracle answer transcripts. -/
lemma satSampleErrorProb_eq_tsum {n q : ℕ} (D : DetQueryCounter n q) (ε : ℝ)
    (φ : BooleanCircuit.Formula (Fin n)) :
    D.satSampleErrorProb ε φ =
      ∑' tr,
        @ite ℝ≥0∞ (IsApproxEst (sol φ).card ε (D.output tr)) (Classical.propDecidable _)
          0 (D.runSatSampleTrace φ tr) := by
  classical
  rw [satSampleErrorProb_def, runSatSample_def, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_apply]
  refine tsum_congr fun tr ↦ ?_
  by_cases h : IsApproxEst (sol φ).card ε (D.output tr)
  · have hnot : tr ∉ D.output ⁻¹' {est : ℝ | ¬ IsApproxEst (sol φ).card ε est} := by
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_not]
      exact h
    rw [Set.indicator_of_notMem hnot, ite_eq_left h]
  · have hmem : tr ∈ D.output ⁻¹' {est : ℝ | ¬ IsApproxEst (sol φ).card ε est} := h
    rw [Set.indicator_of_mem hmem, ite_eq_right h]

/-- `satSampleErrorProb` expressed as a finite sum over all length-$q$ answer transcripts. -/
lemma satSampleErrorProb_eq_sum {n q : ℕ} (D : DetQueryCounter n q) (ε : ℝ)
    (φ : BooleanCircuit.Formula (Fin n)) :
    D.satSampleErrorProb ε φ =
      ∑ tr : Fin q → Option (Fin n → Bool),
        D.runSatSampleTrace φ tr *
          @ite ℝ≥0∞ (IsApproxEst (sol φ).card ε (D.output tr)) (Classical.propDecidable _) 0 1 := by
  rw [satSampleErrorProb_eq_tsum, tsum_fintype]
  refine Finset.sum_congr rfl fun tr _ ↦ ?_
  by_cases h : IsApproxEst (sol φ).card ε (D.output tr)
  · rw [ite_eq_left h, ite_eq_left h, mul_zero]
  · rw [ite_eq_right h, ite_eq_right h, mul_one]

/-- `satSampleErrorProb` is always at most $1$. -/
lemma satSampleErrorProb_le_one {n q : ℕ} (D : DetQueryCounter n q) (ε : ℝ)
    (φ : BooleanCircuit.Formula (Fin n)) :
    D.satSampleErrorProb ε φ ≤ 1 := by
  rw [satSampleErrorProb_eq_tsum, ← (D.runSatSampleTrace φ).tsum_coe]
  refine tsum_le_tsum fun tr ↦ ?_
  by_cases h : IsApproxEst (sol φ).card ε (D.output tr)
  · rw [ite_eq_left h]; exact zero_le
  · rw [ite_eq_right h]

/-- `runSatSamplePrefix` depends on $\varphi$ only through its solution set `sol φ`. -/
lemma runSatSamplePrefix_eq_of_sol_eq {n q : ℕ} (D : DetQueryCounter n q)
    {φ₁ φ₂ : BooleanCircuit.Formula (Fin n)} (h : sol φ₁ = sol φ₂) :
    ∀ (i : ℕ) (hi : i ≤ q), D.runSatSamplePrefix φ₁ i hi = D.runSatSamplePrefix φ₂ i hi
  | 0, _ => by rw [runSatSamplePrefix_zero, runSatSamplePrefix_zero]
  | i + 1, hi => by
    rw [runSatSamplePrefix_succ, runSatSamplePrefix_succ,
      D.runSatSamplePrefix_eq_of_sol_eq h i (Nat.le_of_succ_le hi)]
    congr 1; funext hist; congr 1
    exact satSampleOracle_eq_of_sol_eq (by simp only [sol_inf, h])

/-- `satSampleErrorProb` depends on $\varphi$ only through its solution set `sol φ`. -/
lemma satSampleErrorProb_eq_of_sol_eq {n q : ℕ} (D : DetQueryCounter n q) (ε : ℝ)
    {φ₁ φ₂ : BooleanCircuit.Formula (Fin n)} (h : sol φ₁ = sol φ₂) :
    D.satSampleErrorProb ε φ₁ = D.satSampleErrorProb ε φ₂ := by
  rw [satSampleErrorProb_def, satSampleErrorProb_def, runSatSample_def, runSatSample_def,
    runSatSampleTrace_def, runSatSampleTrace_def,
    D.runSatSamplePrefix_eq_of_sol_eq h q le_rfl, h]

/-- Length-$i$ answer transcript produced by running $D$ for $i \le q$ steps on input $\varphi$
against a deterministic SAT oracle $O$. -/
def runSatOraclePrefix {n q : ℕ} (D : DetQueryCounter n q)
    (O : BooleanCircuit.Formula (Fin n) → Option (Fin n → Bool))
    (φ : BooleanCircuit.Formula (Fin n)) :
    (i : ℕ) → (hi : i ≤ q) → (Fin i → Option (Fin n → Bool))
  | 0, _ => Fin.elim0
  | i + 1, hi =>
    let hist := D.runSatOraclePrefix O φ i (Nat.le_of_succ_le hi)
    Fin.snoc hist (O (φ.inf (D.query ⟨i, hi⟩ hist)))

/-- Base-case ($i = 0$) equation for `DetQueryCounter.runSatOraclePrefix`. -/
@[simp]
lemma runSatOraclePrefix_zero {n q : ℕ} (D : DetQueryCounter n q)
    (O : BooleanCircuit.Formula (Fin n) → Option (Fin n → Bool))
    (φ : BooleanCircuit.Formula (Fin n)) :
    D.runSatOraclePrefix O φ 0 (Nat.zero_le q) = Fin.elim0 := by rfl

/-- Inductive-step equation for `DetQueryCounter.runSatOraclePrefix`. -/
@[simp]
lemma runSatOraclePrefix_succ {n q : ℕ} (D : DetQueryCounter n q)
    (O : BooleanCircuit.Formula (Fin n) → Option (Fin n → Bool))
    (φ : BooleanCircuit.Formula (Fin n)) (i : ℕ) (hi : i + 1 ≤ q) :
    D.runSatOraclePrefix O φ (i + 1) hi =
      Fin.snoc (D.runSatOraclePrefix O φ i (Nat.le_of_succ_le hi))
        (O (φ.inf (D.query ⟨i, hi⟩ (D.runSatOraclePrefix O φ i (Nat.le_of_succ_le hi))))) := by rfl

/-- Full length-$q$ answer transcript of $D$ on input $\varphi$ against deterministic SAT oracle
$O$. -/
def runSatOracleTrace {n q : ℕ} (D : DetQueryCounter n q)
    (O : BooleanCircuit.Formula (Fin n) → Option (Fin n → Bool))
    (φ : BooleanCircuit.Formula (Fin n)) : Fin q → Option (Fin n → Bool) :=
  D.runSatOraclePrefix O φ q le_rfl

/-- Definitional unfolding of `DetQueryCounter.runSatOracleTrace`. -/
lemma runSatOracleTrace_def {n q : ℕ} (D : DetQueryCounter n q)
    (O : BooleanCircuit.Formula (Fin n) → Option (Fin n → Bool))
    (φ : BooleanCircuit.Formula (Fin n)) :
    D.runSatOracleTrace O φ = D.runSatOraclePrefix O φ q le_rfl := by rfl

/-- Real-valued estimate produced by $D$ on input $\varphi$ against deterministic SAT oracle
$O$. -/
def runSatOracle {n q : ℕ} (D : DetQueryCounter n q)
    (O : BooleanCircuit.Formula (Fin n) → Option (Fin n → Bool))
    (φ : BooleanCircuit.Formula (Fin n)) : ℝ :=
  D.output (D.runSatOracleTrace O φ)

/-- Definitional unfolding of `DetQueryCounter.runSatOracle`. -/
lemma runSatOracle_def {n q : ℕ} (D : DetQueryCounter n q)
    (O : BooleanCircuit.Formula (Fin n) → Option (Fin n → Bool))
    (φ : BooleanCircuit.Formula (Fin n)) :
    D.runSatOracle O φ = D.output (D.runSatOracleTrace O φ) := by rfl

end DetQueryCounter

/-- A randomized adaptive $q$-query model counter on $n$-variable Boolean formulas, represented as
a `PMF` over a seed type `Seed` indexing deterministic $q$-query counters `det`. -/
structure RandQueryCounter (n q : ℕ) : Type (u + 1) where
  /-- Random seed space indexing the deterministic counters. -/
  Seed : Type u
  /-- Probability distribution over random seeds. -/
  seedDist : PMF Seed
  /-- Family of deterministic adaptive $q$-query counters indexed by `Seed`. -/
  det : Seed → DetQueryCounter n q

namespace RandQueryCounter

/-- A randomized $q$-query counter is an $(\varepsilon, \delta)$-approximate
$\mathsf{SAT\textrm{-}Sample}$ counter if, on every formula $\varphi$ over `Fin n`, its expected
error probability under `satSampleOracle` is at most $\delta$. -/
def IsSatSampleApproxCounter {n q : ℕ} (Alg : RandQueryCounter.{u} n q) (ε δ : ℝ) : Prop :=
  ∀ φ : BooleanCircuit.Formula (Fin n),
    (∑' r, Alg.seedDist r * (Alg.det r).satSampleErrorProb ε φ) ≤ ENNReal.ofReal δ

/-- Definitional unfolding of `RandQueryCounter.IsSatSampleApproxCounter`. -/
lemma isSatSampleApproxCounter_def {n q : ℕ} (Alg : RandQueryCounter.{u} n q) (ε δ : ℝ) :
    Alg.IsSatSampleApproxCounter ε δ =
      ∀ φ : BooleanCircuit.Formula (Fin n),
        (∑' r, Alg.seedDist r * (Alg.det r).satSampleErrorProb ε φ) ≤ ENNReal.ofReal δ := by rfl

/-- Equivalence unfolding `RandQueryCounter.IsSatSampleApproxCounter`. -/
@[simp, grind =]
lemma isSatSampleApproxCounter_iff {n q : ℕ} {Alg : RandQueryCounter.{u} n q} {ε δ : ℝ} :
    Alg.IsSatSampleApproxCounter ε δ ↔
      ∀ φ : BooleanCircuit.Formula (Fin n),
        (∑' r, Alg.seedDist r * (Alg.det r).satSampleErrorProb ε φ) ≤ ENNReal.ofReal δ := by rfl

/-- A randomized $q$-query counter is an $(\varepsilon, \delta)$-approximate $\mathsf{SAT}$-oracle
counter if, for every valid deterministic SAT oracle $O$ (`IsSatOracle n O`) and every formula
$\varphi$ over `Fin n`, the error probability over seeds is at most $\delta$. -/
def IsSatOracleApproxCounter {n q : ℕ} (Alg : RandQueryCounter.{u} n q) (ε δ : ℝ) : Prop :=
  ∀ O, IsSatOracle n O → ∀ φ : BooleanCircuit.Formula (Fin n),
    (∑' r, Alg.seedDist r *
      @ite ℝ≥0∞ (IsApproxEst (sol φ).card ε ((Alg.det r).runSatOracle O φ))
        (Classical.propDecidable _) 0 1) ≤ ENNReal.ofReal δ

/-- Definitional unfolding of `RandQueryCounter.IsSatOracleApproxCounter`. -/
lemma isSatOracleApproxCounter_def {n q : ℕ} (Alg : RandQueryCounter.{u} n q) (ε δ : ℝ) :
    Alg.IsSatOracleApproxCounter ε δ =
      ∀ O, IsSatOracle n O → ∀ φ : BooleanCircuit.Formula (Fin n),
        (∑' r, Alg.seedDist r *
          @ite ℝ≥0∞ (IsApproxEst (sol φ).card ε ((Alg.det r).runSatOracle O φ))
            (Classical.propDecidable _) 0 1) ≤ ENNReal.ofReal δ := by rfl

/-- Equivalence unfolding `RandQueryCounter.IsSatOracleApproxCounter`. -/
@[simp, grind =]
lemma isSatOracleApproxCounter_iff {n q : ℕ} {Alg : RandQueryCounter.{u} n q} {ε δ : ℝ} :
    Alg.IsSatOracleApproxCounter ε δ ↔
      ∀ O, IsSatOracle n O → ∀ φ : BooleanCircuit.Formula (Fin n),
        (∑' r, Alg.seedDist r *
          @ite ℝ≥0∞ (IsApproxEst (sol φ).card ε ((Alg.det r).runSatOracle O φ))
            (Classical.propDecidable _) 0 1) ≤ ENNReal.ofReal δ := by rfl

end RandQueryCounter

end QueryCounters

end Papers.arxiv_2306_10281

end
