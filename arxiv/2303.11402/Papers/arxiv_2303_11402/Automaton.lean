module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayar Karmakar, Moumanti Podder, Souvik
   Roy, Soumyarup Sadhukhan, "Phase transition in percolation games on rooted Galton-Watson
   trees", arXiv:2303.11402, https://arxiv.org/abs/2303.11402. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11402.Defs
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
public import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.ConditionalProbability
import PaperLib.Probability.Coupling.MaximalCoupling
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Finite-State Probabilistic Tree Automata and the Bond Percolation Automaton

This module formalizes finite-state probabilistic tree automata (PTAs) on the rooted $d$-regular
tree $T_d$, total variation distance and its coupling characterization, ergodicity of a PTA, and
the stochastic update rule $B_{p,q}$ associated with the bond percolation game on $T_d$, under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_11402.RegTreeGen`, `Papers.arxiv_2303_11402.regRoot`,
  `Papers.arxiv_2303_11402.regChild`, `Papers.arxiv_2303_11402.regToUlamHarris`:
  finite generations $L_n$ of $T_d$ of cardinality $d^n$, parent-child bijection, and Ulam–Harris
  embedding.
- `Papers.arxiv_2303_11402.ProbTreeAutomaton`,
  `Papers.arxiv_2303_11402.ProbTreeAutomaton.stepMeasure`,
  `Papers.arxiv_2303_11402.ProbTreeAutomaton.genStepMeasure`,
  `Papers.arxiv_2303_11402.ProbTreeAutomaton.genConfigLaw`,
  `Papers.arxiv_2303_11402.ProbTreeAutomaton.truncTreeMeasure`,
  `Papers.arxiv_2303_11402.ProbTreeAutomaton.nodeLaw`,
  `Papers.arxiv_2303_11402.ProbTreeAutomaton.rootLaw`,
  `Papers.arxiv_2303_11402.ProbTreeAutomaton.mixtureRootLaw`:
  stochastic transition matrices, joint truncated-tree probability space on $T_d^n$, conditional
  Markov transition laws, bottom-up vertex laws $\mu_A(\sigma, u)$, root laws $\mu_A(\sigma)$,
  and random boundary mixture laws $\mu_A(\nu)$.
- `Papers.arxiv_2303_11402.tvNorm`, `Papers.arxiv_2303_11402.tvNorm_eq_iSup`,
  `Papers.arxiv_2303_11402.tvNorm_eq_half_tsum`,
  `Papers.arxiv_2303_11402.tvNorm_eq_sInf_coupling`: total variation norm in $[0, 1]$, eventwise
  supremum and $\ell^1$ characterizations, coupling upper bound, maximal coupling construction, and
  infimum-over-couplings identity.
- `Papers.arxiv_2303_11402.ProbTreeAutomaton.IsErgodic`,
  `Papers.arxiv_2303_11402.ProbTreeAutomaton.isErgodic_iff_tendsto`,
  `Papers.arxiv_2303_11402.ProbTreeAutomaton.tvNorm_mixtureRootLaw_le_iSup`: ergodicity of a PTA,
  equivalence with convergence of boundary diameter to $0$, and convex-combination bound for random
  boundary laws.
- `Papers.arxiv_2303_11402.countOutcome`, `Papers.arxiv_2303_11402.bondGameTransition`,
  `Papers.arxiv_2303_11402.bondGamePTA`, `Papers.arxiv_2303_11402.constLoseConfig`:
  stochastic update rule of $B_{p,q}$ on $\{W, L, D\}$ and zero draw-mass invariance under
  draw-free boundary configurations.

## Source correspondence

- `Paper_draft_4.tex`:
  - §5.1: `RegTreeGen`, `ProbTreeAutomaton`, `truncTreeMeasure`,
    `truncTreeMeasure_cond_eq`, `nodeLaw`, `nodeLaw_real_singleton_step`, `mixtureRootLaw`,
    `tvNorm`, `tvNorm_eq_iSup`, `tvNorm_eq_half_tsum`, `tvNorm_eq_sInf_coupling`,
    `ProbTreeAutomaton.IsErgodic`.
  - §5.2 (`\label{subsec:game_PTA}`, `\label{B_{p}}`): `countOutcome`, `bondGameTransition`,
    `bondGamePTA`, `constLoseConfig`, `bondGamePTA_rootLaw_draw_eq_zero_of_ne_draw`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_11402

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal MeasureTheory Topology

/-! ### 1. Generations of the rooted $d$-regular tree -/

/-- Generation-$n$ vertices $L_n$ of the rooted $d$-regular tree $T_d$, encoded as words of
length $n$ over `Fin d`. -/
abbrev RegTreeGen (d n : ℕ) : Type :=
  {u : List (Fin d) // u.length = n}

/-- Canonical bijection between generation-$n$ vertices of $T_d$ and tuples `Fin n → Fin d`. -/
def regTreeGenEquivFun (d n : ℕ) : RegTreeGen d n ≃ (Fin n → Fin d) where
  toFun u j := u.val[j.val]'(by rw [u.property]; exact j.isLt)
  invFun f := ⟨List.ofFn f, List.length_ofFn⟩
  left_inv u := Subtype.ext <| by
    refine List.ext_getElem (by simp [u.property]) fun i hi₁ hi₂ ↦ ?_
    simp
  right_inv f := funext fun j ↦ by simp

/-- Evaluation of `regTreeGenEquivFun`. -/
@[simp, grind =]
theorem regTreeGenEquivFun_apply (d n : ℕ) (u : RegTreeGen d n) (j : Fin n) :
    regTreeGenEquivFun d n u j = u.val[j.val]'(by rw [u.property]; exact j.isLt) := rfl

/-- Evaluation of the inverse of `regTreeGenEquivFun`. -/
@[simp, grind =]
theorem regTreeGenEquivFun_symm_apply (d n : ℕ) (f : Fin n → Fin d) :
    ((regTreeGenEquivFun d n).symm f).val = List.ofFn f := rfl

/-- Finite enumeration of generation-$n$ vertices `RegTreeGen d n`. -/
instance instFintypeRegTreeGen (d n : ℕ) : Fintype (RegTreeGen d n) :=
  Fintype.ofEquiv (Fin n → Fin d) (regTreeGenEquivFun d n).symm

/-- Cardinality of generation $n$ in the rooted $d$-regular tree: $|L_n| = d^n$. -/
@[simp]
theorem card_regTreeGen (d n : ℕ) : Fintype.card (RegTreeGen d n) = d ^ n := by
  rw [Fintype.card_congr (regTreeGenEquivFun d n), Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]

/-- Root vertex $\phi$ of $T_d$ in generation $0$. -/
def regRoot (d : ℕ) : RegTreeGen d 0 := ⟨[], rfl⟩

/-- Definitional unfolding of `regRoot`. -/
theorem regRoot_def (d : ℕ) : regRoot d = ⟨[], rfl⟩ := rfl

/-- Every generation-$0$ vertex of $T_d$ equals the root `regRoot d`. -/
theorem eq_regRoot {d : ℕ} (u : RegTreeGen d 0) : u = regRoot d :=
  Subtype.ext (List.length_eq_zero_iff.mp u.property)

/-- Generation $0$ of $T_d$ has a unique element `regRoot d`. -/
instance instUniqueRegTreeGenZero (d : ℕ) : Unique (RegTreeGen d 0) where
  default := regRoot d
  uniq := eq_regRoot

/-- The $k$-th child of a generation-$i$ vertex $u \in L_i$, lying in generation $i + 1$. -/
def regChild {d i : ℕ} (u : RegTreeGen d i) (k : Fin d) : RegTreeGen d (i + 1) :=
  ⟨u.val ++ [k], by simp [u.property]⟩

/-- Underlying list of `regChild u k`. -/
@[simp, grind =]
theorem regChild_val {d i : ℕ} (u : RegTreeGen d i) (k : Fin d) :
    (regChild u k).val = u.val ++ [k] := rfl

/-- Every vertex in generation `i + 1` of $T_d$ has a nonempty underlying list. -/
theorem regChild_ne_nil {d i : ℕ} (v : RegTreeGen d (i + 1)) : v.val ≠ [] := by
  intro h
  have hlen := v.property
  rw [h, List.length_nil] at hlen
  exact Nat.zero_ne_add_one i hlen

/-- Canonical bijection `RegTreeGen d i × Fin d ≃ RegTreeGen d (i + 1)`. -/
def regChildEquiv (d i : ℕ) : RegTreeGen d i × Fin d ≃ RegTreeGen d (i + 1) where
  toFun p := regChild p.1 p.2
  invFun v :=
    (⟨v.val.dropLast, by simp [v.property]⟩, v.val.getLast (regChild_ne_nil v))
  left_inv p := by ext1 <;> [ext1; skip] <;> simp
  right_inv v := Subtype.ext (List.dropLast_append_getLast (regChild_ne_nil v))

/-- Evaluation of `regChildEquiv`. -/
@[simp, grind =]
theorem regChildEquiv_apply {d i : ℕ} (p : RegTreeGen d i × Fin d) :
    regChildEquiv d i p = regChild p.1 p.2 := rfl

/-- Injectivity of `regChild` in both parent and child index. -/
theorem regChild_inj {d i : ℕ} {u₁ u₂ : RegTreeGen d i} {k₁ k₂ : Fin d} :
    regChild u₁ k₁ = regChild u₂ k₂ ↔ u₁ = u₂ ∧ k₁ = k₂ := by
  simpa using (regChildEquiv d i).injective.eq_iff (a := (u₁, k₁)) (b := (u₂, k₂))

/-- Canonical embedding of `RegTreeGen d n` into the Ulam–Harris word space `List ℕ`. -/
def regToUlamHarris {d n : ℕ} (u : RegTreeGen d n) : List ℕ :=
  u.val.map Fin.val

/-- Definitional unfolding of `regToUlamHarris`. -/
theorem regToUlamHarris_def {d n : ℕ} (u : RegTreeGen d n) :
    regToUlamHarris u = u.val.map Fin.val := rfl

/-- Word length of `regToUlamHarris u` equals the generation index $n$. -/
@[simp, grind =]
theorem regToUlamHarris_length {d n : ℕ} (u : RegTreeGen d n) :
    (regToUlamHarris u).length = n := by
  simp [regToUlamHarris, u.property]

/-- `regToUlamHarris` sends the root `regRoot d` to the empty word `[]`. -/
@[simp, grind =]
theorem regToUlamHarris_regRoot (d : ℕ) : regToUlamHarris (regRoot d) = [] := rfl

/-- `regToUlamHarris` maps `regChild u k` to `(regToUlamHarris u) ++ [k.val]`. -/
@[simp, grind =]
theorem regToUlamHarris_regChild {d i : ℕ} (u : RegTreeGen d i) (k : Fin d) :
    regToUlamHarris (regChild u k) = regToUlamHarris u ++ [k.val] := by
  simp [regToUlamHarris]

/-- `regToUlamHarris` is injective on `RegTreeGen d n`. -/
theorem regToUlamHarris_injective (d n : ℕ) :
    Function.Injective (regToUlamHarris (d := d) (n := n)) := fun _ _ h ↦
  Subtype.ext (List.map_injective_iff.mpr Fin.val_injective h)

/-- Every generation-$n$ vertex of $T_d$ embeds as an alive word of the constant-$d$ Ulam–Harris
tree. -/
theorem regToUlamHarris_mem_ulamHarrisAliveSet {d n : ℕ} (u : RegTreeGen d n) :
    regToUlamHarris u ∈ ProbabilityTheory.ulamHarrisAliveSet (fun _ ↦ d) := by
  induction n with
  | zero =>
    rw [eq_regRoot u, regToUlamHarris_regRoot]
    exact ProbabilityTheory.nil_mem_ulamHarrisAliveSet _
  | succ n ih =>
    obtain ⟨⟨v, k⟩, rfl⟩ := (regChildEquiv d n).surjective u
    rw [regChildEquiv_apply, regToUlamHarris_regChild,
      ProbabilityTheory.mem_ulamHarrisAliveSet_snoc_iff]
    exact ⟨ih v, k.isLt⟩

/-! ### 2. Finite-state probabilistic tree automata -/

/-- A finite-state probabilistic tree automaton (PTA) on the rooted $d$-regular tree $T_d$ with
finite state alphabet $S$, specified by a stochastic update matrix $\vartheta_A$ of dimension
$|S|^d \times |S|$. -/
@[ext]
structure ProbTreeAutomaton (d : ℕ) (S : Type*) [Fintype S] where
  /-- Stochastic update matrix entry $\vartheta_A(a, b)$ giving the probability that a vertex
  takes state $b$ when its $d$ children carry state tuple $a : \mathrm{Fin}\;d \to S$. -/
  transition : (Fin d → S) → S → ℝ
  /-- Nonnegativity of transition probabilities. -/
  transition_nonneg : ∀ a b, 0 ≤ transition a b
  /-- Rows of the transition matrix sum to $1$. -/
  sum_transition_eq_one : ∀ a, ∑ b : S, transition a b = 1

section AutomatonSemantics

variable {d : ℕ} {S : Type*} [Fintype S] [MeasurableSpace S]

/-- Single-vertex transition probability distribution $\vartheta_A(a, \cdot)$ on $S$ given child
states $a : \mathrm{Fin}\;d \to S$. -/
noncomputable def ProbTreeAutomaton.stepMeasure (A : ProbTreeAutomaton d S) (a : Fin d → S) :
    Measure S :=
  Measure.sum fun b : S ↦ ENNReal.ofReal (A.transition a b) • Measure.dirac b

/-- Definitional unfolding of `ProbTreeAutomaton.stepMeasure`. -/
theorem ProbTreeAutomaton.stepMeasure_def (A : ProbTreeAutomaton d S) (a : Fin d → S) :
    A.stepMeasure a = Measure.sum fun b : S ↦ ENNReal.ofReal (A.transition a b) • Measure.dirac b :=
  rfl

/-- Singleton mass of `ProbTreeAutomaton.stepMeasure`. -/
@[simp, grind =]
theorem ProbTreeAutomaton.stepMeasure_singleton [DiscreteMeasurableSpace S]
    (A : ProbTreeAutomaton d S) (a : Fin d → S) (b : S) :
    A.stepMeasure a {b} = ENNReal.ofReal (A.transition a b) := by
  rw [stepMeasure_def, Measure.sum_smul_dirac_singleton]

/-- Real-valued singleton probability of `ProbTreeAutomaton.stepMeasure`. -/
@[simp, grind =]
theorem ProbTreeAutomaton.stepMeasure_real_singleton [DiscreteMeasurableSpace S]
    (A : ProbTreeAutomaton d S) (a : Fin d → S) (b : S) :
    (A.stepMeasure a).real {b} = A.transition a b := by
  rw [Measure.real, stepMeasure_singleton, ENNReal.toReal_ofReal (A.transition_nonneg a b)]

/-- `ProbTreeAutomaton.stepMeasure` is a probability measure. -/
instance ProbTreeAutomaton.instIsProbabilityMeasureStepMeasure (A : ProbTreeAutomaton d S)
    (a : Fin d → S) : IsProbabilityMeasure (A.stepMeasure a) := by
  refine ⟨?_⟩
  rw [stepMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one, tsum_fintype]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ A.transition_nonneg a b),
    A.sum_transition_eq_one a, ENNReal.ofReal_one]

/-- One-step conditional layer distribution on $L_i$ given a configuration $\sigma$ on $L_{i+1}$,
making states at distinct vertices in $L_i$ independent. -/
noncomputable def ProbTreeAutomaton.genStepMeasure (A : ProbTreeAutomaton d S) (i : ℕ)
    (σ : RegTreeGen d (i + 1) → S) : Measure (RegTreeGen d i → S) :=
  Measure.pi fun u ↦ A.stepMeasure fun k ↦ σ (regChild u k)

/-- Definitional unfolding of `ProbTreeAutomaton.genStepMeasure`. -/
theorem ProbTreeAutomaton.genStepMeasure_def (A : ProbTreeAutomaton d S) (i : ℕ)
    (σ : RegTreeGen d (i + 1) → S) :
    A.genStepMeasure i σ = Measure.pi fun u ↦ A.stepMeasure fun k ↦ σ (regChild u k) := rfl

/-- `ProbTreeAutomaton.genStepMeasure` is a probability measure. -/
instance ProbTreeAutomaton.instIsProbabilityMeasureGenStepMeasure (A : ProbTreeAutomaton d S)
    (i : ℕ) (σ : RegTreeGen d (i + 1) → S) :
    IsProbabilityMeasure (A.genStepMeasure i σ) := by
  rw [ProbTreeAutomaton.genStepMeasure_def]
  infer_instance

/-- Singleton probability mass under `ProbTreeAutomaton.genStepMeasure`. -/
theorem ProbTreeAutomaton.genStepMeasure_singleton [DiscreteMeasurableSpace S]
    (A : ProbTreeAutomaton d S) (i : ℕ) (σ : RegTreeGen d (i + 1) → S) (τ : RegTreeGen d i → S) :
    A.genStepMeasure i σ {τ} =
      ∏ u : RegTreeGen d i, ENNReal.ofReal (A.transition (fun k ↦ σ (regChild u k)) (τ u)) := by
  rw [genStepMeasure_def, Measure.pi_singleton]
  simp

/-- Marginal law of a single vertex state under `ProbTreeAutomaton.genStepMeasure`. -/
theorem ProbTreeAutomaton.genStepMeasure_map_eval (A : ProbTreeAutomaton d S) (i : ℕ)
    (σ : RegTreeGen d (i + 1) → S) (u : RegTreeGen d i) :
    (A.genStepMeasure i σ).map (fun τ ↦ τ u) = A.stepMeasure fun k ↦ σ (regChild u k) :=
  (measurePreserving_eval (fun v ↦ A.stepMeasure fun k ↦ σ (regChild v k)) u).map_eq

/-- Iterative level-$i$ configuration distribution induced by `A` starting from boundary
configuration $\sigma$ on $L_n$. -/
noncomputable def ProbTreeAutomaton.genConfigLaw (A : ProbTreeAutomaton d S) :
    ∀ (n : ℕ), (RegTreeGen d n → S) → ∀ (i : ℕ), i ≤ n → Measure (RegTreeGen d i → S)
  | 0, σ, _, hi => Measure.dirac fun u ↦ σ ⟨u.1, u.2.trans (Nat.le_zero.mp hi)⟩
  | n + 1, σ, i, hi =>
      if h : i = n + 1 then
        Measure.dirac fun u ↦ σ ⟨u.1, u.2.trans h⟩
      else
        (A.genStepMeasure n σ).bind fun τ ↦
          A.genConfigLaw n τ i (Nat.le_of_lt_succ (lt_of_le_of_ne hi h))

/-- At the boundary generation $i = n$, `ProbTreeAutomaton.genConfigLaw` is `Measure.dirac σ`. -/
@[simp, grind =]
theorem ProbTreeAutomaton.genConfigLaw_self (A : ProbTreeAutomaton d S) (n : ℕ)
    (σ : RegTreeGen d n → S) :
    A.genConfigLaw n σ n le_rfl = Measure.dirac σ := by
  cases n with
  | zero => simp [genConfigLaw]
  | succ n => simp [genConfigLaw]

/-- Peeling off the bottom layer step $n + 1 \to n$ in `ProbTreeAutomaton.genConfigLaw`. -/
theorem ProbTreeAutomaton.genConfigLaw_succ_eq_bind (A : ProbTreeAutomaton d S) (n : ℕ)
    (σ : RegTreeGen d (n + 1) → S) {i : ℕ} (hi : i ≤ n) :
    A.genConfigLaw (n + 1) σ i (Nat.le_succ_of_le hi) =
      (A.genStepMeasure n σ).bind fun τ ↦ A.genConfigLaw n τ i hi := by
  have hne : i ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hi)
  simp [genConfigLaw, hne]

/-- `ProbTreeAutomaton.genConfigLaw` is always a probability measure. -/
instance ProbTreeAutomaton.instIsProbabilityMeasureGenConfigLaw [DiscreteMeasurableSpace S]
    (A : ProbTreeAutomaton d S) (n : ℕ) (σ : RegTreeGen d n → S) (i : ℕ) (hi : i ≤ n) :
    IsProbabilityMeasure (A.genConfigLaw n σ i hi) := by
  induction n generalizing i with
  | zero =>
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    rw [genConfigLaw_self]
    infer_instance
  | succ n ih =>
    by_cases h : i = n + 1
    · subst h; rw [genConfigLaw_self]; infer_instance
    · have hi' : i ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne hi h)
      rw [A.genConfigLaw_succ_eq_bind n σ hi']
      refine ⟨?_⟩
      have : ∀ τ : RegTreeGen d n → S, IsProbabilityMeasure (A.genConfigLaw n τ i hi') :=
        fun τ ↦ ih τ i hi'
      rw [Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]
      simp

/-- One-step downward recurrence for `ProbTreeAutomaton.genConfigLaw` from $i + 1$ to $i$. -/
theorem ProbTreeAutomaton.genConfigLaw_step [DiscreteMeasurableSpace S]
    (A : ProbTreeAutomaton d S) {n i : ℕ} (σ : RegTreeGen d n → S) (hi : i < n) :
    A.genConfigLaw n σ i hi.le = (A.genConfigLaw n σ (i + 1) hi).bind (A.genStepMeasure i) := by
  induction n generalizing i with
  | zero => cases hi
  | succ n ih =>
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp hi
    rw [A.genConfigLaw_succ_eq_bind n σ hi_le]
    by_cases hin : i = n
    · subst hin
      rw [A.genConfigLaw_self, Measure.dirac_bind (measurable_of_countable _),
        Measure.bind_congr_right (ae_of_all _ fun τ ↦ A.genConfigLaw_self i τ),
        Measure.bind_dirac]
    · have hi' : i < n := lt_of_le_of_ne hi_le hin
      rw [A.genConfigLaw_succ_eq_bind n σ hi',
        Measure.bind_bind (measurable_of_countable _).aemeasurable
          (measurable_of_countable _).aemeasurable]
      refine Measure.bind_congr_right (ae_of_all _ fun τ ↦ ih τ hi')

/-- Joint probability distribution on the level-$n$ truncated tree $T_d^n$ obtained by starting
from deterministic boundary configuration $\sigma$ on $L_n$ and iteratively applying `A`. -/
noncomputable def ProbTreeAutomaton.truncTreeMeasure (A : ProbTreeAutomaton d S) :
    ∀ n : ℕ, (RegTreeGen d n → S) → Measure (∀ i : Fin (n + 1), RegTreeGen d i.val → S)
  | 0, σ => Measure.dirac fun i u ↦ σ ⟨u.1, by rw [u.2, Fin.val_eq_zero i]⟩
  | n + 1, σ =>
      (A.genStepMeasure n σ).bind fun τ ↦
        (A.truncTreeMeasure n τ).map
          (Fin.snoc (α := fun i : Fin (n + 2) ↦ RegTreeGen d i.val → S) · σ)

/-- Definitional equation for `ProbTreeAutomaton.truncTreeMeasure` at $n = 0$. -/
@[simp, grind =]
theorem ProbTreeAutomaton.truncTreeMeasure_zero (A : ProbTreeAutomaton d S)
    (σ : RegTreeGen d 0 → S) :
    A.truncTreeMeasure 0 σ =
      Measure.dirac fun i u ↦ σ ⟨u.1, by rw [u.2, Fin.val_eq_zero i]⟩ := rfl

/-- Recursive step equation for `ProbTreeAutomaton.truncTreeMeasure` at $n + 1$. -/
theorem ProbTreeAutomaton.truncTreeMeasure_succ (A : ProbTreeAutomaton d S) (n : ℕ)
    (σ : RegTreeGen d (n + 1) → S) :
    A.truncTreeMeasure (n + 1) σ =
      (A.genStepMeasure n σ).bind fun τ ↦
        (A.truncTreeMeasure n τ).map
          (Fin.snoc (α := fun i : Fin (n + 2) ↦ RegTreeGen d i.val → S) · σ) := rfl

/-- `ProbTreeAutomaton.truncTreeMeasure` is a probability measure on the truncated tree $T_d^n$. -/
instance ProbTreeAutomaton.instIsProbabilityMeasureTruncTreeMeasure [DiscreteMeasurableSpace S]
    (A : ProbTreeAutomaton d S) (n : ℕ) (σ : RegTreeGen d n → S) :
    IsProbabilityMeasure (A.truncTreeMeasure n σ) := by
  induction n with
  | zero => rw [ProbTreeAutomaton.truncTreeMeasure_zero]; infer_instance
  | succ n ih =>
    rw [ProbTreeAutomaton.truncTreeMeasure_succ]
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]
    have hmap : ∀ τ : RegTreeGen d n → S,
        ((A.truncTreeMeasure n τ).map
          (Fin.snoc (α := fun i : Fin (n + 2) ↦ RegTreeGen d i.val → S) · σ)) Set.univ = 1 := by
      intro τ
      have := ih τ
      rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, Set.preimage_univ,
        measure_univ]
    simp_rw [hmap]
    simp

/-- The marginal distribution of generation $i$ under `ProbTreeAutomaton.truncTreeMeasure` coincides
with `ProbTreeAutomaton.genConfigLaw`. -/
theorem ProbTreeAutomaton.truncTreeMeasure_map_level [DiscreteMeasurableSpace S]
    (A : ProbTreeAutomaton d S) {n i : ℕ} (hi : i ≤ n) (σ : RegTreeGen d n → S) :
    (A.truncTreeMeasure n σ).map (fun ω ↦ ω ⟨i, Nat.lt_succ_of_le hi⟩) =
      A.genConfigLaw n σ i hi := by
  induction n generalizing i with
  | zero =>
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    rw [truncTreeMeasure_zero, Measure.map_dirac' (measurable_of_countable _), genConfigLaw_self]
  | succ n ih =>
    rw [truncTreeMeasure_succ, Measure.map_bind (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aemeasurable]
    by_cases hin : i = n + 1
    · subst hin
      have hfn : ∀ τ : RegTreeGen d n → S,
          ((A.truncTreeMeasure n τ).map
            (Fin.snoc (α := fun j : Fin (n + 2) ↦ RegTreeGen d j.val → S) · σ)).map
            (fun ω ↦ ω ⟨n + 1, Nat.lt_succ_of_le hi⟩) = Measure.dirac σ := fun τ ↦ by
        rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
        have hcomp : ((fun ω : ∀ j : Fin (n + 2), RegTreeGen d j.val → S ↦
              ω ⟨n + 1, Nat.lt_succ_of_le hi⟩) ∘
            (Fin.snoc (α := fun j : Fin (n + 2) ↦ RegTreeGen d j.val → S) · σ)) =
            fun _ : (∀ j : Fin (n + 1), RegTreeGen d j.val → S) ↦ σ := by
          funext ω'
          exact Fin.snoc_last (α := fun j : Fin (n + 2) ↦ RegTreeGen d j.val → S) σ ω'
        have := instIsProbabilityMeasureTruncTreeMeasure A n τ
        rw [hcomp, Measure.map_const (A.truncTreeMeasure n τ) σ, measure_univ, one_smul]
      rw [Measure.bind_congr_right (ae_of_all _ hfn),
        Measure.bind_const (m := A.genStepMeasure n σ) (ν := Measure.dirac σ),
        measure_univ, one_smul, genConfigLaw_self]
    · have hi' : i ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne hi hin)
      have hfn : ∀ τ : RegTreeGen d n → S,
          ((A.truncTreeMeasure n τ).map
            (Fin.snoc (α := fun j : Fin (n + 2) ↦ RegTreeGen d j.val → S) · σ)).map
            (fun ω ↦ ω ⟨i, Nat.lt_succ_of_le hi⟩) = A.genConfigLaw n τ i hi' := fun τ ↦ by
        rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
        have hcomp : ((fun ω : ∀ j : Fin (n + 2), RegTreeGen d j.val → S ↦
              ω ⟨i, Nat.lt_succ_of_le hi⟩) ∘
            (Fin.snoc (α := fun j : Fin (n + 2) ↦ RegTreeGen d j.val → S) · σ)) =
            fun ω' : (∀ j : Fin (n + 1), RegTreeGen d j.val → S) ↦
              ω' ⟨i, Nat.lt_succ_of_le hi'⟩ := by
          funext ω'
          exact Fin.snoc_castSucc (α := fun j : Fin (n + 2) ↦ RegTreeGen d j.val → S)
            σ ω' ⟨i, Nat.lt_succ_of_le hi'⟩
        rw [hcomp, ih hi' τ]
      rw [Measure.bind_congr_right (ae_of_all _ hfn), ← A.genConfigLaw_succ_eq_bind n σ hi']

/-- On the boundary generation $L_n$, $A(\sigma, u) = \sigma(u)$ almost surely under
`ProbTreeAutomaton.truncTreeMeasure`. -/
theorem ProbTreeAutomaton.truncTreeMeasure_boundary_ae [DiscreteMeasurableSpace S]
    (A : ProbTreeAutomaton d S) (n : ℕ) (σ : RegTreeGen d n → S) :
    ∀ᵐ ω ∂A.truncTreeMeasure n σ, ∀ u : RegTreeGen d n,
      ω ⟨n, Nat.lt_succ_self n⟩ u = σ u := by
  have hmap : (A.truncTreeMeasure n σ).map (fun ω ↦ ω ⟨n, Nat.lt_succ_self n⟩) =
      Measure.dirac σ := by
    rw [A.truncTreeMeasure_map_level le_rfl σ, A.genConfigLaw_self]
  refine ae_of_ae_map
    (f := fun ω : (∀ j : Fin (n + 1), RegTreeGen d j.val → S) ↦ ω ⟨n, Nat.lt_succ_self n⟩)
    (p := fun η : RegTreeGen d n → S ↦ ∀ u, η u = σ u)
    (measurable_of_countable _).aemeasurable ?_
  rw [hmap, ae_dirac_iff MeasurableSet.of_discrete]
  intro u; rfl

/-- Joint distribution of two consecutive levels `(ω i, ω (i + 1))` under
`ProbTreeAutomaton.truncTreeMeasure`. -/
theorem ProbTreeAutomaton.truncTreeMeasure_map_pair [DiscreteMeasurableSpace S]
    (A : ProbTreeAutomaton d S) {n i : ℕ} (hi : i < n) (σ : RegTreeGen d n → S) :
    (A.truncTreeMeasure n σ).map
        (fun ω ↦ (ω ⟨i, Nat.lt_succ_of_le hi.le⟩, ω ⟨i + 1, Nat.lt_succ_of_le hi⟩)) =
      (A.genConfigLaw n σ (i + 1) hi).bind
        fun τ ↦ (A.genStepMeasure i τ).map fun η ↦ (η, τ) := by
  induction n generalizing i with
  | zero => cases hi
  | succ n ih =>
    rw [truncTreeMeasure_succ, Measure.map_bind (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aemeasurable]
    by_cases hin : i = n
    · subst hin
      have hmap_fn : ∀ τ : RegTreeGen d i → S,
          ((A.truncTreeMeasure i τ).map
            (Fin.snoc (α := fun j : Fin (i + 2) ↦ RegTreeGen d j.val → S) · σ)).map
            (fun ω ↦ (ω ⟨i, Nat.lt_succ_of_le hi.le⟩, ω ⟨i + 1, Nat.lt_succ_of_le hi⟩)) =
          Measure.dirac (τ, σ) := by
        intro τ
        rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
        have hcomp : ((fun ω : ∀ j : Fin (i + 2), RegTreeGen d j.val → S ↦
              (ω ⟨i, Nat.lt_succ_of_le hi.le⟩, ω ⟨i + 1, Nat.lt_succ_of_le hi⟩)) ∘
            (Fin.snoc (α := fun j : Fin (i + 2) ↦ RegTreeGen d j.val → S) · σ)) =
            ((fun η ↦ (η, σ)) ∘ fun ω' : ∀ j : Fin (i + 1), RegTreeGen d j.val → S ↦
              ω' ⟨i, Nat.lt_succ_self i⟩) := by
          funext ω'
          exact Prod.ext
            (Fin.snoc_castSucc (α := fun j : Fin (i + 2) ↦ RegTreeGen d j.val → S)
              σ ω' (Fin.last i))
            (Fin.snoc_last (α := fun j : Fin (i + 2) ↦ RegTreeGen d j.val → S) σ ω')
        rw [hcomp, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
          A.truncTreeMeasure_map_level (n := i) (i := i) le_rfl τ, A.genConfigLaw_self,
          Measure.map_dirac' (measurable_of_countable _)]
      rw [Measure.bind_congr_right (ae_of_all _ hmap_fn),
        Measure.bind_dirac_eq_map _ (measurable_of_countable _),
        A.genConfigLaw_self, Measure.dirac_bind (measurable_of_countable _)]
    · have hi' : i < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hin
      have hmap_fn : ∀ τ : RegTreeGen d n → S,
          ((A.truncTreeMeasure n τ).map
            (Fin.snoc (α := fun j : Fin (n + 2) ↦ RegTreeGen d j.val → S) · σ)).map
            (fun ω ↦ (ω ⟨i, Nat.lt_succ_of_le hi.le⟩, ω ⟨i + 1, Nat.lt_succ_of_le hi⟩)) =
          (A.genConfigLaw n τ (i + 1) hi').bind
            fun η' ↦ (A.genStepMeasure i η').map fun η ↦ (η, η') := fun τ ↦ by
        rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
        have hcomp : ((fun ω : ∀ j : Fin (n + 2), RegTreeGen d j.val → S ↦
              (ω ⟨i, Nat.lt_succ_of_le hi.le⟩, ω ⟨i + 1, Nat.lt_succ_of_le hi⟩)) ∘
            (Fin.snoc (α := fun j : Fin (n + 2) ↦ RegTreeGen d j.val → S) · σ)) =
            fun ω' : ∀ j : Fin (n + 1), RegTreeGen d j.val → S ↦
              (ω' ⟨i, Nat.lt_succ_of_le hi'.le⟩, ω' ⟨i + 1, Nat.lt_succ_of_le hi'⟩) := by
          funext ω'
          exact Prod.ext
            (Fin.snoc_castSucc (α := fun j : Fin (n + 2) ↦ RegTreeGen d j.val → S)
              σ ω' ⟨i, Nat.lt_succ_of_le hi'.le⟩)
            (Fin.snoc_castSucc (α := fun j : Fin (n + 2) ↦ RegTreeGen d j.val → S)
              σ ω' ⟨i + 1, Nat.lt_succ_of_le hi'⟩)
        rw [hcomp, ih hi' τ]
      rw [Measure.bind_congr_right (ae_of_all _ hmap_fn),
        ← Measure.bind_bind (measurable_of_countable _).aemeasurable
          (measurable_of_countable _).aemeasurable,
        ← A.genConfigLaw_succ_eq_bind n σ hi']

/-- Conditional one-step transition law on the truncated tree $T_d^n$: conditioned on the $d$
children of $v \in L_i$ having states $a_1, \dots, a_d$ in generation $L_{i+1}$, the state of $v$
takes value $b \in S$ with probability $\vartheta_A(a, b)$. -/
theorem ProbTreeAutomaton.truncTreeMeasure_cond_eq [DiscreteMeasurableSpace S]
    (A : ProbTreeAutomaton d S) {n i : ℕ} (hi : i < n) (σ : RegTreeGen d n → S)
    (v : RegTreeGen d i) (a : Fin d → S) (b : S)
    (hcond : A.truncTreeMeasure n σ
      {ω | ∀ k : Fin d, ω ⟨i + 1, Nat.lt_succ_of_le hi⟩ (regChild v k) = a k} ≠ 0) :
    (A.truncTreeMeasure n σ)[{ω | ω ⟨i, Nat.lt_succ_of_le hi.le⟩ v = b} |
        {ω | ∀ k : Fin d, ω ⟨i + 1, Nat.lt_succ_of_le hi⟩ (regChild v k) = a k}] =
      ENNReal.ofReal (A.transition a b) := by
  let f : (∀ j : Fin (n + 1), RegTreeGen d j.val → S) →
      (RegTreeGen d i → S) × (RegTreeGen d (i + 1) → S) :=
    fun ω ↦ (ω ⟨i, Nat.lt_succ_of_le hi.le⟩, ω ⟨i + 1, Nat.lt_succ_of_le hi⟩)
  let E₀ : Set (RegTreeGen d (i + 1) → S) := {τ | ∀ k : Fin d, τ (regChild v k) = a k}
  let F₀ : Set (RegTreeGen d i → S) := {η | η v = b}
  let E : Set (∀ j : Fin (n + 1), RegTreeGen d j.val → S) :=
    {ω | ∀ k : Fin d, ω ⟨i + 1, Nat.lt_succ_of_le hi⟩ (regChild v k) = a k}
  let F : Set (∀ j : Fin (n + 1), RegTreeGen d j.val → S) :=
    {ω | ω ⟨i, Nat.lt_succ_of_le hi.le⟩ v = b}
  change (A.truncTreeMeasure n σ)[F | E] = ENNReal.ofReal (A.transition a b)
  have hEF_eq : E ∩ F = f ⁻¹' (F₀ ×ˢ E₀) := by ext ω; simp [E, F, E₀, F₀, f, and_comm]
  have hE_val : A.truncTreeMeasure n σ E = A.genConfigLaw n σ (i + 1) hi E₀ := by
    rw [← A.truncTreeMeasure_map_level hi σ,
      Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
    rfl
  have hstep_val : ∀ τ ∈ E₀, (A.genStepMeasure i τ) F₀ = ENNReal.ofReal (A.transition a b) := by
    intro τ hτ
    have hτa : (fun k : Fin d ↦ τ (regChild v k)) = a := funext hτ
    have hF₀ : F₀ = (fun η : RegTreeGen d i → S ↦ η v) ⁻¹' {b} := rfl
    rw [hF₀, ← Measure.map_apply (measurable_of_countable _) (measurableSet_singleton b),
      A.genStepMeasure_map_eval i τ v, hτa, A.stepMeasure_singleton]
  have hEF_val : A.truncTreeMeasure n σ (E ∩ F) =
      A.truncTreeMeasure n σ E * ENNReal.ofReal (A.transition a b) := by
    rw [hEF_eq, ← Measure.map_apply (measurable_of_countable f) MeasurableSet.of_discrete,
      A.truncTreeMeasure_map_pair hi σ,
      Measure.bind_apply MeasurableSet.of_discrete (measurable_of_countable _).aemeasurable]
    have hint : ∀ τ : RegTreeGen d (i + 1) → S,
        ((A.genStepMeasure i τ).map fun η ↦ (η, τ)) (F₀ ×ˢ E₀) =
          E₀.indicator (fun _ ↦ ENNReal.ofReal (A.transition a b)) τ := fun τ ↦ by
      rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
      by_cases hτ : τ ∈ E₀
      · have hpre : (fun η ↦ (η, τ)) ⁻¹' (F₀ ×ˢ E₀) = F₀ := by ext η; simp [hτ]
        rw [hpre, Set.indicator_of_mem hτ, hstep_val τ hτ]
      · have hpre : (fun η ↦ (η, τ)) ⁻¹' (F₀ ×ˢ E₀) = ∅ := by ext η; simp [hτ]
        rw [hpre, Set.indicator_of_notMem hτ, measure_empty]
    simp_rw [hint, lintegral_indicator MeasurableSet.of_discrete, lintegral_const,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, ← hE_val, mul_comm]
  rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete, hEF_val, ← mul_assoc,
    ENNReal.inv_mul_cancel hcond (measure_ne_top _ _), one_mul]

/-- Real-valued version of the conditional one-step transition law on $T_d^n$. -/
theorem ProbTreeAutomaton.truncTreeMeasure_cond_real_eq [DiscreteMeasurableSpace S]
    (A : ProbTreeAutomaton d S) {n i : ℕ} (hi : i < n) (σ : RegTreeGen d n → S)
    (v : RegTreeGen d i) (a : Fin d → S) (b : S)
    (hcond : A.truncTreeMeasure n σ
      {ω | ∀ k : Fin d, ω ⟨i + 1, Nat.lt_succ_of_le hi⟩ (regChild v k) = a k} ≠ 0) :
    ((A.truncTreeMeasure n σ)[|{ω | ∀ k : Fin d,
        ω ⟨i + 1, Nat.lt_succ_of_le hi⟩ (regChild v k) = a k}]).real
      {ω | ω ⟨i, Nat.lt_succ_of_le hi.le⟩ v = b} = A.transition a b := by
  rw [Measure.real, A.truncTreeMeasure_cond_eq hi σ v a b hcond,
    ENNReal.toReal_ofReal (A.transition_nonneg a b)]

/-- Marginal probability law $\mu_A(\sigma, u)$ of the state $A(\sigma, u)$ at vertex $u \in L_i$
given deterministic boundary configuration $\sigma$ on $L_n$. -/
noncomputable def ProbTreeAutomaton.nodeLaw (A : ProbTreeAutomaton d S) (n : ℕ)
    (σ : RegTreeGen d n → S) {i : ℕ} (hi : i ≤ n) (u : RegTreeGen d i) : Measure S :=
  (A.truncTreeMeasure n σ).map fun ω ↦ ω ⟨i, Nat.lt_succ_of_le hi⟩ u

/-- Definitional unfolding of `ProbTreeAutomaton.nodeLaw`. -/
theorem ProbTreeAutomaton.nodeLaw_def (A : ProbTreeAutomaton d S) (n : ℕ)
    (σ : RegTreeGen d n → S) {i : ℕ} (hi : i ≤ n) (u : RegTreeGen d i) :
    A.nodeLaw n σ hi u = (A.truncTreeMeasure n σ).map fun ω ↦ ω ⟨i, Nat.lt_succ_of_le hi⟩ u :=
  rfl

/-- `ProbTreeAutomaton.nodeLaw` is a probability measure. -/
instance ProbTreeAutomaton.instIsProbabilityMeasureNodeLaw [DiscreteMeasurableSpace S]
    (A : ProbTreeAutomaton d S) (n : ℕ) (σ : RegTreeGen d n → S) {i : ℕ} (hi : i ≤ n)
    (u : RegTreeGen d i) : IsProbabilityMeasure (A.nodeLaw n σ hi u) := by
  rw [ProbTreeAutomaton.nodeLaw_def]
  infer_instance

/-- `ProbTreeAutomaton.nodeLaw` is the single-coordinate marginal of
`ProbTreeAutomaton.genConfigLaw`. -/
theorem ProbTreeAutomaton.nodeLaw_eq_map_genConfigLaw [DiscreteMeasurableSpace S]
    (A : ProbTreeAutomaton d S) (n : ℕ) (σ : RegTreeGen d n → S) {i : ℕ} (hi : i ≤ n)
    (u : RegTreeGen d i) :
    A.nodeLaw n σ hi u = (A.genConfigLaw n σ i hi).map fun η ↦ η u := by
  rw [nodeLaw_def, ← A.truncTreeMeasure_map_level hi σ,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

/-- On the boundary generation $i = n$, `ProbTreeAutomaton.nodeLaw` is the Dirac mass at
$\sigma(u)$. -/
@[simp, grind =]
theorem ProbTreeAutomaton.nodeLaw_top [DiscreteMeasurableSpace S] (A : ProbTreeAutomaton d S)
    (n : ℕ) (σ : RegTreeGen d n → S) (u : RegTreeGen d n) :
    A.nodeLaw n σ le_rfl u = Measure.dirac (σ u) := by
  rw [nodeLaw_eq_map_genConfigLaw, genConfigLaw_self,
    Measure.map_dirac' (measurable_of_countable _)]

private noncomputable def configChildrenEquiv (d i : ℕ) (S : Type*) :
    (RegTreeGen d (i + 1) → S) ≃ (RegTreeGen d i → Fin d → S) where
  toFun τ u k := τ (regChild u k)
  invFun f v := f ((regChildEquiv d i).symm v).1 ((regChildEquiv d i).symm v).2
  left_inv τ := funext fun v ↦ by
    dsimp only
    exact congrArg τ ((regChildEquiv d i).apply_symm_apply v)
  right_inv f := funext fun u ↦ funext fun k ↦ by
    dsimp only
    have huk : (regChildEquiv d i).symm (regChild u k) = (u, k) :=
      (regChildEquiv d i).symm_apply_apply (u, k)
    rw [huk]

private lemma bind_genStepMeasure_pi [DiscreteMeasurableSpace S] (A : ProbTreeAutomaton d S)
    (i : ℕ) (ν : RegTreeGen d (i + 1) → Measure S) [∀ v, IsProbabilityMeasure (ν v)] :
    (Measure.pi ν).bind (A.genStepMeasure i) =
      Measure.pi fun u : RegTreeGen d i ↦
        (Measure.pi fun k : Fin d ↦ ν (regChild u k)).bind A.stepMeasure := by
  have hprob : ∀ u : RegTreeGen d i,
      IsProbabilityMeasure ((Measure.pi fun k : Fin d ↦ ν (regChild u k)).bind A.stepMeasure) :=
    fun u ↦ ⟨by
      rw [Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]; simp⟩
  refine Measure.ext_of_singleton fun η ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton η) (measurable_of_countable _).aemeasurable,
    lintegral_fintype, Measure.pi_singleton]
  simp only [A.genStepMeasure_singleton, Measure.pi_singleton]
  have hprod_split : ∀ τ : RegTreeGen d (i + 1) → S,
      (∏ v : RegTreeGen d (i + 1), ν v {τ v}) =
        ∏ u : RegTreeGen d i, ∏ k : Fin d, ν (regChild u k) {τ (regChild u k)} := fun τ ↦ by
    rw [← Fintype.prod_equiv (regChildEquiv d i)
      (fun p : RegTreeGen d i × Fin d ↦ ν (regChild p.1 p.2) {τ (regChild p.1 p.2)})
      (fun v ↦ ν v {τ v}) (fun _ ↦ rfl), Fintype.prod_prod_type]
  simp_rw [hprod_split, ← Finset.prod_mul_distrib]
  have hsum_eq :
      (∑ τ : RegTreeGen d (i + 1) → S, ∏ u : RegTreeGen d i,
        (ENNReal.ofReal (A.transition (fun k ↦ τ (regChild u k)) (η u)) *
          ∏ k : Fin d, ν (regChild u k) {τ (regChild u k)})) =
      ∑ f : RegTreeGen d i → Fin d → S, ∏ u : RegTreeGen d i,
        (ENNReal.ofReal (A.transition (f u) (η u)) *
          ∏ k : Fin d, ν (regChild u k) {f u k}) :=
    Fintype.sum_equiv (configChildrenEquiv d i S) _ _ fun _ ↦ rfl
  have hprod_sum :
      (∑ f : RegTreeGen d i → Fin d → S, ∏ u : RegTreeGen d i,
        (ENNReal.ofReal (A.transition (f u) (η u)) *
          ∏ k : Fin d, ν (regChild u k) {f u k})) =
      ∏ u : RegTreeGen d i, ∑ a : Fin d → S,
        (ENNReal.ofReal (A.transition a (η u)) *
          ∏ k : Fin d, ν (regChild u k) {a k}) :=
    (Fintype.prod_sum fun (u : RegTreeGen d i) (a : Fin d → S) ↦
      ENNReal.ofReal (A.transition a (η u)) * ∏ k : Fin d, ν (regChild u k) {a k}).symm
  rw [hsum_eq, hprod_sum]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton (η u)) (measurable_of_countable _).aemeasurable,
    lintegral_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [A.stepMeasure_singleton, Measure.pi_singleton]

private lemma pi_dirac_eq_dirac {ι α : Type*} [Fintype ι] [Countable α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (σ : ι → α) :
    Measure.pi (fun u : ι ↦ Measure.dirac (σ u)) = Measure.dirac σ := by
  refine Measure.ext_of_singleton fun τ ↦ ?_
  rw [Measure.pi_singleton]
  by_cases hτ : τ = σ
  · subst hτ; simp
  · obtain ⟨u₀, hu₀⟩ : ∃ u : ι, τ u ≠ σ u := by by_contra! hall; exact hτ (funext hall)
    have hnot : σ ∉ ({τ} : Set (ι → α)) := by simpa [Set.mem_singleton_iff, eq_comm] using hτ
    rw [Measure.dirac_apply' _ (measurableSet_singleton τ), Set.indicator_of_notMem hnot]
    exact Finset.prod_eq_zero (Finset.mem_univ u₀) (by simp [hu₀.symm])

private lemma genConfigLaw_eq_pi_exists [DiscreteMeasurableSpace S] (A : ProbTreeAutomaton d S)
    (n : ℕ) (σ : RegTreeGen d n → S) (i : ℕ) (hi : i ≤ n) :
    ∃ ν : RegTreeGen d i → Measure S,
      (∀ u, IsProbabilityMeasure (ν u)) ∧ A.genConfigLaw n σ i hi = Measure.pi ν := by
  suffices ∀ (k m : ℕ) (hm : m + k = n),
      ∃ ν : RegTreeGen d m → Measure S,
        (∀ u, IsProbabilityMeasure (ν u)) ∧
          A.genConfigLaw n σ m (by omega) = Measure.pi ν from
    this (n - i) i (Nat.add_sub_of_le hi)
  intro k
  induction k with
  | zero =>
    intro m hm
    obtain rfl : m = n := by omega
    exact ⟨fun u ↦ Measure.dirac (σ u), fun _ ↦ inferInstance,
      by rw [A.genConfigLaw_self, pi_dirac_eq_dirac]⟩
  | succ k ihk =>
    intro m hm
    obtain ⟨ν, hν, hpi⟩ := ihk (m + 1) (by omega)
    have hm_lt : m < n := by omega
    refine ⟨fun u ↦ (Measure.pi fun j : Fin d ↦ ν (regChild u j)).bind A.stepMeasure,
      fun u ↦ ⟨by
        rw [Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]
        simp⟩,
      ?_⟩
    rw [A.genConfigLaw_step σ hm_lt, hpi, bind_genStepMeasure_pi]

/-- At every generation $i \le n$, `ProbTreeAutomaton.genConfigLaw` is the product measure of the
marginal vertex laws `ProbTreeAutomaton.nodeLaw`. -/
theorem ProbTreeAutomaton.genConfigLaw_eq_pi_nodeLaw [DiscreteMeasurableSpace S]
    (A : ProbTreeAutomaton d S) (n : ℕ) (σ : RegTreeGen d n → S) {i : ℕ} (hi : i ≤ n) :
    A.genConfigLaw n σ i hi = Measure.pi fun u : RegTreeGen d i ↦ A.nodeLaw n σ hi u := by
  obtain ⟨ν, hν, hpi⟩ := genConfigLaw_eq_pi_exists A n σ i hi
  have hν_eq : ∀ u, A.nodeLaw n σ hi u = ν u := fun u ↦ by
    rw [nodeLaw_eq_map_genConfigLaw, hpi, (measurePreserving_eval ν u).map_eq]
  simp_rw [hν_eq]
  exact hpi

/-- Measure-level bottom-up recursion for `ProbTreeAutomaton.nodeLaw`. -/
theorem ProbTreeAutomaton.nodeLaw_step [DiscreteMeasurableSpace S] (A : ProbTreeAutomaton d S)
    {n i : ℕ} (σ : RegTreeGen d n → S) (hi : i < n) (u : RegTreeGen d i) :
    A.nodeLaw n σ hi.le u =
      (Measure.pi fun k : Fin d ↦ A.nodeLaw n σ hi (regChild u k)).bind A.stepMeasure := by
  have hprob : ∀ v : RegTreeGen d i,
      IsProbabilityMeasure
        ((Measure.pi fun k : Fin d ↦ A.nodeLaw n σ hi (regChild v k)).bind A.stepMeasure) :=
    fun v ↦ ⟨by
      rw [Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]; simp⟩
  rw [A.nodeLaw_eq_map_genConfigLaw, A.genConfigLaw_step σ hi, A.genConfigLaw_eq_pi_nodeLaw,
    bind_genStepMeasure_pi]
  exact (measurePreserving_eval _ u).map_eq

/-- Bottom-up recursion for the singleton probabilities of `ProbTreeAutomaton.nodeLaw`. -/
theorem ProbTreeAutomaton.nodeLaw_real_singleton_step [DiscreteMeasurableSpace S]
    (A : ProbTreeAutomaton d S) {n i : ℕ} (σ : RegTreeGen d n → S) (hi : i < n)
    (u : RegTreeGen d i) (b : S) :
    (A.nodeLaw n σ hi.le u).real {b} =
      ∑ a : Fin d → S,
        (∏ k : Fin d, (A.nodeLaw n σ hi (regChild u k)).real {a k}) * A.transition a b := by
  rw [Measure.real, A.nodeLaw_step σ hi u,
    Measure.bind_apply (measurableSet_singleton b) (measurable_of_countable _).aemeasurable,
    lintegral_fintype,
    ENNReal.toReal_sum (fun a _ ↦ ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [A.stepMeasure_singleton, Measure.pi_singleton, ENNReal.toReal_mul, mul_comm,
    ENNReal.toReal_ofReal (A.transition_nonneg a b), ENNReal.toReal_prod]
  rfl

/-- Marginal probability law $\mu_A(\sigma)$ of the root state $A(\sigma, \phi)$ given a
deterministic boundary configuration $\sigma$ on $L_n$. -/
noncomputable def ProbTreeAutomaton.rootLaw (A : ProbTreeAutomaton d S) (n : ℕ)
    (σ : RegTreeGen d n → S) : Measure S :=
  A.nodeLaw n σ (Nat.zero_le n) (regRoot d)

/-- Definitional unfolding of `ProbTreeAutomaton.rootLaw`. -/
theorem ProbTreeAutomaton.rootLaw_def (A : ProbTreeAutomaton d S) (n : ℕ)
    (σ : RegTreeGen d n → S) :
    A.rootLaw n σ = A.nodeLaw n σ (Nat.zero_le n) (regRoot d) := rfl

/-- `ProbTreeAutomaton.rootLaw` is a probability measure. -/
instance ProbTreeAutomaton.instIsProbabilityMeasureRootLaw [DiscreteMeasurableSpace S]
    (A : ProbTreeAutomaton d S) (n : ℕ) (σ : RegTreeGen d n → S) :
    IsProbabilityMeasure (A.rootLaw n σ) := by
  rw [ProbTreeAutomaton.rootLaw_def]
  infer_instance

/-- At generation $n = 0$, the root law is the Dirac mass at $\sigma(\phi)$. -/
@[simp, grind =]
theorem ProbTreeAutomaton.rootLaw_zero [DiscreteMeasurableSpace S] (A : ProbTreeAutomaton d S)
    (σ : RegTreeGen d 0 → S) :
    A.rootLaw 0 σ = Measure.dirac (σ (regRoot d)) :=
  A.nodeLaw_top 0 σ (regRoot d)

/-- Peeling off the bottom layer at $n + 1$ for `ProbTreeAutomaton.rootLaw`. -/
theorem ProbTreeAutomaton.rootLaw_succ_eq_bind [DiscreteMeasurableSpace S]
    (A : ProbTreeAutomaton d S) (n : ℕ) (σ : RegTreeGen d (n + 1) → S) :
    A.rootLaw (n + 1) σ = (A.genStepMeasure n σ).bind (A.rootLaw n) := by
  rw [rootLaw_def, nodeLaw_eq_map_genConfigLaw, A.genConfigLaw_succ_eq_bind n σ (Nat.zero_le n),
    Measure.map_bind (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aemeasurable]
  simp_rw [← nodeLaw_eq_map_genConfigLaw]
  rfl

/-- Marginal vertex law $\mu_A(\nu, u)$ for a random boundary configuration $\pmb{\sigma}$ on
$L_n$ distributed according to $\nu$. -/
noncomputable def ProbTreeAutomaton.mixtureNodeLaw (A : ProbTreeAutomaton d S) (n : ℕ)
    (ν : Measure (RegTreeGen d n → S)) {i : ℕ} (hi : i ≤ n) (u : RegTreeGen d i) : Measure S :=
  ν.bind fun σ ↦ A.nodeLaw n σ hi u

/-- Definitional unfolding of `ProbTreeAutomaton.mixtureNodeLaw`. -/
theorem ProbTreeAutomaton.mixtureNodeLaw_def (A : ProbTreeAutomaton d S) (n : ℕ)
    (ν : Measure (RegTreeGen d n → S)) {i : ℕ} (hi : i ≤ n) (u : RegTreeGen d i) :
    A.mixtureNodeLaw n ν hi u = ν.bind fun σ ↦ A.nodeLaw n σ hi u := rfl

/-- Root state law $\mu_A(\nu)$ for a random boundary configuration $\pmb{\sigma}$ on $L_n$
distributed according to $\nu$. -/
noncomputable def ProbTreeAutomaton.mixtureRootLaw (A : ProbTreeAutomaton d S) (n : ℕ)
    (ν : Measure (RegTreeGen d n → S)) : Measure S :=
  ν.bind (A.rootLaw n)

/-- Definitional unfolding of `ProbTreeAutomaton.mixtureRootLaw`. -/
theorem ProbTreeAutomaton.mixtureRootLaw_def (A : ProbTreeAutomaton d S) (n : ℕ)
    (ν : Measure (RegTreeGen d n → S)) :
    A.mixtureRootLaw n ν = ν.bind (A.rootLaw n) := rfl

/-- `ProbTreeAutomaton.mixtureRootLaw` coincides with `ProbTreeAutomaton.mixtureNodeLaw` at the
root `regRoot d`. -/
theorem ProbTreeAutomaton.mixtureRootLaw_eq_mixtureNodeLaw (A : ProbTreeAutomaton d S) (n : ℕ)
    (ν : Measure (RegTreeGen d n → S)) :
    A.mixtureRootLaw n ν = A.mixtureNodeLaw n ν (Nat.zero_le n) (regRoot d) := rfl

/-- `ProbTreeAutomaton.mixtureNodeLaw` is a probability measure whenever $\nu$ is. -/
instance ProbTreeAutomaton.instIsProbabilityMeasureMixtureNodeLaw [DiscreteMeasurableSpace S]
    (A : ProbTreeAutomaton d S) (n : ℕ) (ν : Measure (RegTreeGen d n → S))
    [IsProbabilityMeasure ν] {i : ℕ} (hi : i ≤ n) (u : RegTreeGen d i) :
    IsProbabilityMeasure (A.mixtureNodeLaw n ν hi u) := by
  refine ⟨?_⟩
  rw [mixtureNodeLaw_def,
    Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]
  simp

/-- `ProbTreeAutomaton.mixtureRootLaw` is a probability measure whenever $\nu$ is. -/
instance ProbTreeAutomaton.instIsProbabilityMeasureMixtureRootLaw [DiscreteMeasurableSpace S]
    (A : ProbTreeAutomaton d S) (n : ℕ) (ν : Measure (RegTreeGen d n → S))
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (A.mixtureRootLaw n ν) := by
  rw [mixtureRootLaw_eq_mixtureNodeLaw]
  infer_instance

/-- Mixture root law probability of a singleton `{b}` expressed as the expectation of
$\mu_A(\sigma)(\{b\})$ with respect to $\nu$. -/
theorem ProbTreeAutomaton.mixtureRootLaw_real_singleton [DiscreteMeasurableSpace S]
    (A : ProbTreeAutomaton d S) (n : ℕ) (ν : Measure (RegTreeGen d n → S)) [IsFiniteMeasure ν]
    (b : S) :
    (A.mixtureRootLaw n ν).real {b} = ∫ σ, (A.rootLaw n σ).real {b} ∂ν := by
  rw [Measure.real, mixtureRootLaw_def,
    Measure.bind_apply (measurableSet_singleton b) (measurable_of_countable _).aemeasurable,
    lintegral_fintype,
    ENNReal.toReal_sum (fun σ _ ↦ ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)),
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [ENNReal.toReal_mul, smul_eq_mul, mul_comm, Measure.real, Measure.real]

end AutomatonSemantics

/-! ### 3. Total variation distance and coupling characterization -/

/-- Total variation distance `tvNorm μ₁ μ₂ = (1 / 2) * tvDist μ₁ μ₂` normalized so that the
distance between probability measures lies in $[0, 1]$. -/
noncomputable def tvNorm {α : Type*} [MeasurableSpace α] (μ₁ μ₂ : Measure α) : ℝ :=
  (1 / 2 : ℝ) * MeasureTheory.tvDist μ₁ μ₂

/-- Definitional unfolding of `tvNorm`. -/
theorem tvNorm_def {α : Type*} [MeasurableSpace α] (μ₁ μ₂ : Measure α) :
    tvNorm μ₁ μ₂ = (1 / 2 : ℝ) * MeasureTheory.tvDist μ₁ μ₂ := rfl

section TVNorm

variable {α : Type*} [MeasurableSpace α]

/-- `tvNorm` is always nonnegative. -/
@[simp]
theorem tvNorm_nonneg (μ₁ μ₂ : Measure α) : 0 ≤ tvNorm μ₁ μ₂ :=
  mul_nonneg (by norm_num) MeasureTheory.tvDist_nonneg

/-- `tvNorm` from a measure to itself is $0$. -/
@[simp]
theorem tvNorm_self (μ : Measure α) : tvNorm μ μ = 0 := by simp [tvNorm_def]

/-- Symmetry of `tvNorm`. -/
theorem tvNorm_comm (μ₁ μ₂ : Measure α) : tvNorm μ₁ μ₂ = tvNorm μ₂ μ₁ := by
  simp [tvNorm_def, MeasureTheory.tvDist_comm]

/-- For finite measures, `tvNorm μ₁ μ₂ = 0` iff `μ₁ = μ₂`. -/
@[simp]
theorem tvNorm_eq_zero_iff {μ₁ μ₂ : Measure α} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    tvNorm μ₁ μ₂ = 0 ↔ μ₁ = μ₂ := by simp [tvNorm_def]

/-- Triangle inequality for `tvNorm` with a finite intermediate measure. -/
theorem tvNorm_triangle (μ₁ μ₂ μ₃ : Measure α) [IsFiniteMeasure μ₂] :
    tvNorm μ₁ μ₃ ≤ tvNorm μ₁ μ₂ + tvNorm μ₂ μ₃ := by
  rw [tvNorm_def, tvNorm_def, tvNorm_def, ← mul_add]
  exact mul_le_mul_of_nonneg_left (MeasureTheory.tvDist_triangle μ₁ μ₂ μ₃) (by norm_num)

/-- For probability measures, `tvNorm μ₁ μ₂ ≤ 1`. -/
theorem tvNorm_le_one (μ₁ μ₂ : Measure α) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    tvNorm μ₁ μ₂ ≤ 1 := by
  have hle : MeasureTheory.tvDist μ₁ μ₂ ≤ 2 := by
    calc MeasureTheory.tvDist μ₁ μ₂
        ≤ μ₁.real Set.univ + μ₂.real Set.univ := MeasureTheory.tvDist_le_add
      _ = 2 := by simp [MeasureTheory.probReal_univ]; norm_num
  rw [tvNorm_def]
  linarith

/-- Eventwise bound: for probability measures $\mu_1, \mu_2$ and every measurable event $E$,
$|\mu_1(E) - \mu_2(E)| \le \|\mu_1 - \mu_2\|_{\mathrm{TV}}$. -/
theorem abs_measureReal_sub_le_tvNorm {μ₁ μ₂ : Measure α} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] {E : Set α} (hE : MeasurableSet E) :
    |μ₁.real E - μ₂.real E| ≤ tvNorm μ₁ μ₂ := by
  have hsub : ∀ {ν₁ ν₂ : Measure α} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂],
      ν₁.real E - ν₂.real E ≤ tvNorm ν₁ ν₂ := fun {ν₁ ν₂} _ _ ↦ by
    have h2 : 2 * (ν₁ E - ν₂ E) ≤ MeasureTheory.etvDist ν₁ ν₂ := by
      rw [MeasureTheory.etvDist_eq_two_mul_iSup_sub (by simp)]
      exact mul_le_mul_right (le_iSup₂ (f := fun (A : Set α) (_ : MeasurableSet A) ↦ ν₁ A - ν₂ A)
        E hE) 2
    have h2r : ENNReal.toReal (2 * (ν₁ E - ν₂ E)) ≤ MeasureTheory.tvDist ν₁ ν₂ :=
      ENNReal.toReal_mono (MeasureTheory.etvDist_ne_top ν₁ ν₂) h2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h2r
    by_cases hle : ν₂.real E ≤ ν₁.real E
    · have hle' : ν₂ E ≤ ν₁ E := by
        rwa [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
      rw [ENNReal.toReal_sub_of_le hle' (measure_ne_top _ _)] at h2r
      change 2 * (ν₁.real E - ν₂.real E) ≤ MeasureTheory.tvDist ν₁ ν₂ at h2r
      rw [tvNorm_def]
      linarith
    · push Not at hle
      linarith [tvNorm_nonneg ν₁ ν₂]
  rw [abs_le]
  exact ⟨by rw [tvNorm_comm]; linarith [hsub (ν₁ := μ₂) (ν₂ := μ₁)], hsub⟩

/-- Supremum-over-events characterization of `tvNorm` between probability measures:
$\|\mu_1 - \mu_2\|_{\mathrm{TV}} = \sup_{E \in \mathcal{F}} |\mu_1(E) - \mu_2(E)|$. -/
theorem tvNorm_eq_iSup (μ₁ μ₂ : Measure α) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    tvNorm μ₁ μ₂ = ⨆ (E : Set α) (_ : MeasurableSet E), |μ₁.real E - μ₂.real E| := by
  refine le_antisymm ?_ ?_
  · let S := ⨆ (E : Set α) (_ : MeasurableSet E), |μ₁.real E - μ₂.real E|
    have hbdd : BddAbove (Set.range fun E : Set α ↦
        ⨆ (_ : MeasurableSet E), |μ₁.real E - μ₂.real E|) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨E, rfl⟩
      dsimp only
      by_cases hE : MeasurableSet E
      · rw [ciSup_pos hE]
        exact abs_sub_le_iff.mpr
          ⟨by linarith [measureReal_le_one (μ := μ₁) (s := E),
              measureReal_nonneg (μ := μ₂) (s := E)],
           by linarith [measureReal_le_one (μ := μ₂) (s := E),
              measureReal_nonneg (μ := μ₁) (s := E)]⟩
      · rw [ciSup_neg hE, Real.sSup_empty]; norm_num
    have hS_nonneg : 0 ≤ S := by
      calc (0 : ℝ) = |μ₁.real ∅ - μ₂.real ∅| := by simp
        _ = ⨆ (_ : MeasurableSet (∅ : Set α)), |μ₁.real ∅ - μ₂.real ∅| :=
            (ciSup_pos (f := fun _ : MeasurableSet (∅ : Set α) ↦ |μ₁.real ∅ - μ₂.real ∅|)
              MeasurableSet.empty).symm
        _ ≤ S := le_ciSup hbdd ∅
    have hev : MeasureTheory.etvDist μ₁ μ₂ ≤ 2 * ENNReal.ofReal S := by
      rw [MeasureTheory.etvDist_le_two_mul_iff (by simp)]
      intro E hE
      have hleS : |μ₁.real E - μ₂.real E| ≤ S := by
        simpa only [ciSup_pos hE] using le_ciSup hbdd E
      have hsub : μ₁.real E ≤ μ₂.real E + S := by linarith [(abs_le.mp hleS).2]
      have hof : ENNReal.ofReal (μ₁.real E) ≤ ENNReal.ofReal (μ₂.real E + S) :=
        ENNReal.ofReal_le_ofReal hsub
      rwa [ENNReal.ofReal_add measureReal_nonneg hS_nonneg, Measure.real, Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top _ _),
        ENNReal.ofReal_toReal (measure_ne_top _ _)] at hof
    have hev_real : MeasureTheory.tvDist μ₁ μ₂ ≤ 2 * S := by
      have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hev
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hS_nonneg] at hr
    rw [tvNorm_def]; linarith
  · refine ciSup_le fun E ↦ ?_
    by_cases hE : MeasurableSet E
    · rw [ciSup_pos hE]; exact abs_measureReal_sub_le_tvNorm hE
    · rw [ciSup_neg hE, Real.sSup_empty]; exact tvNorm_nonneg μ₁ μ₂

/-- On a countable measurable space with measurable singletons, `tvNorm` equals half the $\ell^1$
sum of singleton mass differences. -/
theorem tvNorm_eq_half_tsum [Countable α] [MeasurableSingletonClass α] (μ₁ μ₂ : Measure α)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    tvNorm μ₁ μ₂ = (1 / 2 : ℝ) * ∑' x : α, |μ₁.real {x} - μ₂.real {x}| := by
  rw [tvNorm_def, MeasureTheory.tvDist_eq_tsum_abs_singleton]

/-- Finite-sum form of `tvNorm_eq_half_tsum` on a `Fintype`. -/
theorem tvNorm_eq_half_sum [Fintype α] [MeasurableSingletonClass α] (μ₁ μ₂ : Measure α)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    tvNorm μ₁ μ₂ = (1 / 2 : ℝ) * ∑ x : α, |μ₁.real {x} - μ₂.real {x}| := by
  rw [tvNorm_eq_half_tsum, tsum_fintype]

/-- Coupling upper bound on `tvNorm`: for any coupling $\pi$ of a probability measure $\mu_1$ and
a measure $\mu_2$, $\|\mu_1 - \mu_2\|_{\mathrm{TV}} \le \pi(\{(x, y) : x \neq y\})$. -/
theorem tvNorm_le_coupling {μ₁ μ₂ : Measure α} {π : Measure (α × α)}
    [IsProbabilityMeasure μ₁] (hπ : TauCeti.IsCoupling π μ₁ μ₂) :
    tvNorm μ₁ μ₂ ≤ π.real {p : α × α | p.1 ≠ p.2} := by
  have h := ProbabilityTheory.tvDist_le_two_mul_measureReal_compl_diagonal hπ
  have hset : (Set.diagonal α)ᶜ = {p : α × α | p.1 ≠ p.2} := rfl
  rw [hset] at h
  rw [tvNorm_def]
  linarith

/-- Random-variable coupling inequality: for measurable $X_1, X_2 : \Omega \to \alpha$ on a
probability space $(\Omega, P)$,
$\|\mathrm{law}(X_1) - \mathrm{law}(X_2)\|_{\mathrm{TV}} \le P(X_1 \neq X_2)$. -/
theorem tvNorm_map_le_measureReal_ne [MeasurableEq α] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₁ X₂ : Ω → α}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) :
    tvNorm (P.map X₁) (P.map X₂) ≤ P.real {ω | X₁ ω ≠ X₂ ω} := by
  have h := ProbabilityTheory.tvDist_le_two_mul_measureReal_ne_of_hasLaw (P := P)
    ⟨hX₁.aemeasurable, rfl⟩ ⟨hX₂.aemeasurable, rfl⟩
  rw [tvNorm_def]
  linarith

/-- Existence of a maximal coupling on a countable measurable space with measurable singletons,
attaining $\pi(\{(x, y) : x \neq y\}) = \|\mu_1 - \mu_2\|_{\mathrm{TV}}$. -/
theorem exists_maximal_coupling [Countable α] [MeasurableSingletonClass α]
    (μ₁ μ₂ : Measure α) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    ∃ π : Measure (α × α),
      TauCeti.IsCoupling π μ₁ μ₂ ∧ π.real {p : α × α | p.1 ≠ p.2} = tvNorm μ₁ μ₂ := by
  obtain ⟨π, hmax⟩ := ProbabilityTheory.exists_isMaximalCoupling_of_univ_eq (μ := μ₁) (ν := μ₂)
    (by simp)
  have h2 := (ProbabilityTheory.isMaximalCoupling_iff_two_mul_real_compl_diagonal_eq_tvDist
    hmax.isCoupling).mp hmax
  have hset : (Set.diagonal α)ᶜ = {p : α × α | p.1 ≠ p.2} := rfl
  rw [hset] at h2
  exact ⟨π, hmax.isCoupling, by rw [tvNorm_def]; linarith⟩

/-- Coupling characterization of `tvNorm`: on a countable measurable space with measurable
singletons, $\|\mu_1 - \mu_2\|_{\mathrm{TV}} = \inf \{\pi(X_1 \neq X_2) : \pi \text{ couples }
\mu_1, \mu_2\}$. -/
theorem tvNorm_eq_sInf_coupling [Countable α] [MeasurableSingletonClass α]
    (μ₁ μ₂ : Measure α) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    tvNorm μ₁ μ₂ = sInf {r : ℝ | ∃ π : Measure (α × α),
      TauCeti.IsCoupling π μ₁ μ₂ ∧ r = π.real {p : α × α | p.1 ≠ p.2}} := by
  let S : Set ℝ := {r : ℝ | ∃ π : Measure (α × α),
    TauCeti.IsCoupling π μ₁ μ₂ ∧ r = π.real {p : α × α | p.1 ≠ p.2}}
  have hne : S.Nonempty := ⟨_, μ₁.prod μ₂, TauCeti.isCoupling_prod μ₁ μ₂, rfl⟩
  have hbdd : BddBelow S := ⟨0, by rintro _ ⟨π, _, rfl⟩; exact measureReal_nonneg⟩
  refine le_antisymm (le_csInf hne ?_) ?_
  · rintro _ ⟨π, hπ, rfl⟩
    exact tvNorm_le_coupling hπ
  · obtain ⟨π₀, hπ₀, hr₀⟩ := exists_maximal_coupling μ₁ μ₂
    exact csInf_le hbdd ⟨π₀, hπ₀, hr₀.symm⟩

end TVNorm

/-! ### 4. Ergodicity of a probabilistic tree automaton -/

section Ergodicity

variable {d : ℕ} {S : Type*} [Fintype S] [MeasurableSpace S]

/-- A finite-state probabilistic tree automaton `A` is ergodic if the worst-case total variation
distance between root laws $\mu_A(\sigma)$ and $\mu_A(\tau)$ across boundary configurations on
$L_n$ has $\limsup$ equal to $0$ as $n \to \infty$. -/
def ProbTreeAutomaton.IsErgodic (A : ProbTreeAutomaton d S) : Prop :=
  Filter.limsup (fun n : ℕ ↦
    ⨆ (σ : RegTreeGen d n → S) (τ : RegTreeGen d n → S),
      tvNorm (A.rootLaw n σ) (A.rootLaw n τ)) Filter.atTop = 0

/-- Definitional unfolding of `ProbTreeAutomaton.IsErgodic`. -/
theorem ProbTreeAutomaton.isErgodic_def (A : ProbTreeAutomaton d S) :
    A.IsErgodic = (Filter.limsup (fun n : ℕ ↦
      ⨆ (σ : RegTreeGen d n → S) (τ : RegTreeGen d n → S),
        tvNorm (A.rootLaw n σ) (A.rootLaw n τ)) Filter.atTop = 0) := rfl

/-- Nonnegativity of the generation-$n$ total variation boundary diameter of `A`. -/
theorem ProbTreeAutomaton.iSup_tvNorm_rootLaw_nonneg
    (A : ProbTreeAutomaton d S) (n : ℕ) :
    0 ≤ ⨆ (σ : RegTreeGen d n → S) (τ : RegTreeGen d n → S),
      tvNorm (A.rootLaw n σ) (A.rootLaw n τ) := by
  by_cases hne : Nonempty (RegTreeGen d n → S)
  · obtain ⟨σ₀⟩ := hne
    refine le_trans ?_ (le_ciSup (Finite.bddAbove_range
      (fun σ ↦ ⨆ τ : RegTreeGen d n → S, tvNorm (A.rootLaw n σ) (A.rootLaw n τ))) σ₀)
    exact le_trans (tvNorm_nonneg _ _) (le_ciSup (Finite.bddAbove_range
      (fun τ : RegTreeGen d n → S ↦ tvNorm (A.rootLaw n σ₀) (A.rootLaw n τ))) σ₀)
  · rw [not_nonempty_iff] at hne
    rw [Real.iSup_of_isEmpty]

/-- Upper bound of $1$ on the generation-$n$ total variation boundary diameter of `A`. -/
theorem ProbTreeAutomaton.iSup_tvNorm_rootLaw_le_one [DiscreteMeasurableSpace S]
    (A : ProbTreeAutomaton d S) (n : ℕ) :
    (⨆ (σ : RegTreeGen d n → S) (τ : RegTreeGen d n → S),
      tvNorm (A.rootLaw n σ) (A.rootLaw n τ)) ≤ 1 := by
  by_cases hne : Nonempty (RegTreeGen d n → S)
  · exact ciSup_le fun σ ↦ ciSup_le fun τ ↦ tvNorm_le_one _ _
  · rw [not_nonempty_iff] at hne
    rw [Real.iSup_of_isEmpty]
    norm_num

/-- Each pairwise boundary total variation distance is bounded by the generation-$n$ supremum. -/
theorem ProbTreeAutomaton.tvNorm_rootLaw_le_iSup (A : ProbTreeAutomaton d S) {n : ℕ}
    (σ τ : RegTreeGen d n → S) :
    tvNorm (A.rootLaw n σ) (A.rootLaw n τ) ≤
      ⨆ (σ' : RegTreeGen d n → S) (τ' : RegTreeGen d n → S),
        tvNorm (A.rootLaw n σ') (A.rootLaw n τ') :=
  (le_ciSup (Finite.bddAbove_range
      (fun τ' : RegTreeGen d n → S ↦ tvNorm (A.rootLaw n σ) (A.rootLaw n τ'))) τ).trans
    (le_ciSup (Finite.bddAbove_range
      (fun σ' : RegTreeGen d n → S ↦ ⨆ τ' : RegTreeGen d n → S,
        tvNorm (A.rootLaw n σ') (A.rootLaw n τ'))) σ)

/-- Equivalence between `ProbTreeAutomaton.IsErgodic` and convergence of the boundary total
variation diameter to $0$. -/
theorem ProbTreeAutomaton.isErgodic_iff_tendsto [DiscreteMeasurableSpace S]
    (A : ProbTreeAutomaton d S) :
    A.IsErgodic ↔ Filter.Tendsto (fun n : ℕ ↦
      ⨆ (σ : RegTreeGen d n → S) (τ : RegTreeGen d n → S),
        tvNorm (A.rootLaw n σ) (A.rootLaw n τ)) Filter.atTop (𝓝 0) := by
  let u : ℕ → ℝ := fun n ↦
    ⨆ (σ : RegTreeGen d n → S) (τ : RegTreeGen d n → S), tvNorm (A.rootLaw n σ) (A.rootLaw n τ)
  have hbdd_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u :=
    ⟨1, eventually_atTop.mpr ⟨0, fun n _ ↦ A.iSup_tvNorm_rootLaw_le_one n⟩⟩
  have hbdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop u :=
    ⟨0, eventually_atTop.mpr ⟨0, fun n _ ↦ A.iSup_tvNorm_rootLaw_nonneg n⟩⟩
  constructor
  · intro h
    have hinf : 0 ≤ Filter.liminf u Filter.atTop :=
      le_liminf_of_le hbdd_above.isCoboundedUnder_ge
        (Eventually.of_forall fun n ↦ A.iSup_tvNorm_rootLaw_nonneg n)
    exact tendsto_of_le_liminf_of_limsup_le hinf (le_of_eq h) hbdd_above hbdd_below
  · intro h
    exact h.limsup_eq

private lemma sum_measureReal_singleton_eq_one {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (ν : Measure ι) [IsProbabilityMeasure ν] :
    ∑ x : ι, ν.real {x} = 1 := by
  have heq : (∑ x : ι, ν {x}) = 1 := by
    rw [← tsum_fintype (L := SummationFilter.unconditional _), ← measure_univ (μ := ν)]
    simp
  simp only [Measure.real]
  rw [← ENNReal.toReal_sum (fun x _ ↦ measure_ne_top _ _), heq, ENNReal.toReal_one]

/-- Convex-combination bound for random boundary laws $\nu$: total variation distance from
`A.mixtureRootLaw n ν` to any probability measure $\mu_0$ is bounded by the $\nu$-expectation of
pointwise total variation distances. -/
theorem ProbTreeAutomaton.tvNorm_mixtureRootLaw_le_sum [DiscreteMeasurableSpace S]
    (A : ProbTreeAutomaton d S) (n : ℕ) (ν : Measure (RegTreeGen d n → S))
    [IsProbabilityMeasure ν] (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    tvNorm (A.mixtureRootLaw n ν) μ₀ ≤
      ∑ σ : RegTreeGen d n → S, ν.real {σ} * tvNorm (A.rootLaw n σ) μ₀ := by
  rw [tvNorm_eq_iSup]
  refine ciSup_le fun E ↦ ?_
  by_cases hE : MeasurableSet E
  · rw [ciSup_pos hE]
    have hsum_nu : (∑ σ : RegTreeGen d n → S, ν.real {σ}) = 1 :=
      sum_measureReal_singleton_eq_one ν
    have hmix_E : (A.mixtureRootLaw n ν).real E =
        ∑ σ : RegTreeGen d n → S, ν.real {σ} * (A.rootLaw n σ).real E := by
      rw [Measure.real, mixtureRootLaw_def,
        Measure.bind_apply hE (measurable_of_countable _).aemeasurable, lintegral_fintype,
        ENNReal.toReal_sum (fun σ _ ↦
          ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [ENNReal.toReal_mul, mul_comm, Measure.real, Measure.real]
    have hμ₀_E : μ₀.real E = ∑ σ : RegTreeGen d n → S, ν.real {σ} * μ₀.real E := by
      rw [← Finset.sum_mul, hsum_nu, one_mul]
    rw [hmix_E, hμ₀_E, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    calc |∑ σ : RegTreeGen d n → S, ν.real {σ} * ((A.rootLaw n σ).real E - μ₀.real E)|
        ≤ ∑ σ : RegTreeGen d n → S, |ν.real {σ} * ((A.rootLaw n σ).real E - μ₀.real E)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ σ : RegTreeGen d n → S, ν.real {σ} * |(A.rootLaw n σ).real E - μ₀.real E| := by
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [abs_mul, abs_of_nonneg measureReal_nonneg]
      _ ≤ ∑ σ : RegTreeGen d n → S, ν.real {σ} * tvNorm (A.rootLaw n σ) μ₀ :=
            Finset.sum_le_sum fun σ _ ↦
              mul_le_mul_of_nonneg_left (abs_measureReal_sub_le_tvNorm hE) measureReal_nonneg
  · rw [ciSup_neg hE, Real.sSup_empty]
    exact Finset.sum_nonneg fun σ _ ↦ mul_nonneg measureReal_nonneg (tvNorm_nonneg _ _)

/-- Convex-combination diameter bound: for any probability distribution $\nu$ on
$L_n$-configurations and any deterministic boundary configuration $\tau$, the total variation
distance between `A.mixtureRootLaw n ν` and `A.rootLaw n τ` is at most the generation-$n$ boundary
diameter. -/
theorem ProbTreeAutomaton.tvNorm_mixtureRootLaw_le_iSup [DiscreteMeasurableSpace S]
    (A : ProbTreeAutomaton d S) (n : ℕ) (ν : Measure (RegTreeGen d n → S))
    [IsProbabilityMeasure ν] (τ : RegTreeGen d n → S) :
    tvNorm (A.mixtureRootLaw n ν) (A.rootLaw n τ) ≤
      ⨆ (σ : RegTreeGen d n → S) (τ' : RegTreeGen d n → S),
        tvNorm (A.rootLaw n σ) (A.rootLaw n τ') := by
  calc tvNorm (A.mixtureRootLaw n ν) (A.rootLaw n τ)
      ≤ ∑ σ : RegTreeGen d n → S, ν.real {σ} * tvNorm (A.rootLaw n σ) (A.rootLaw n τ) :=
          A.tvNorm_mixtureRootLaw_le_sum n ν (A.rootLaw n τ)
    _ ≤ ∑ σ : RegTreeGen d n → S, ν.real {σ} *
          ⨆ (σ' : RegTreeGen d n → S) (τ' : RegTreeGen d n → S),
            tvNorm (A.rootLaw n σ') (A.rootLaw n τ') :=
          Finset.sum_le_sum fun σ _ ↦
            mul_le_mul_of_nonneg_left (A.tvNorm_rootLaw_le_iSup σ τ) measureReal_nonneg
    _ = ⨆ (σ' : RegTreeGen d n → S) (τ' : RegTreeGen d n → S),
          tvNorm (A.rootLaw n σ') (A.rootLaw n τ') := by
          rw [← Finset.sum_mul, sum_measureReal_singleton_eq_one ν, one_mul]

end Ergodicity

/-! ### 5. The bond percolation game automaton $B_{p,q}$ -/

/-- Number of indices $\ell \in \mathrm{Fin}\;d$ at which child state tuple `a` takes outcome
`c`. -/
def countOutcome (d : ℕ) (a : Fin d → GameOutcome) (c : GameOutcome) : ℕ :=
  (Finset.univ.filter fun ℓ ↦ a ℓ = c).card

/-- Definitional unfolding of `countOutcome`. -/
theorem countOutcome_def (d : ℕ) (a : Fin d → GameOutcome) (c : GameOutcome) :
    countOutcome d a c = (Finset.univ.filter fun ℓ ↦ a ℓ = c).card := rfl

/-- The combined count of `.lose` and `.draw` children never exceeds $d$. -/
theorem countOutcome_lose_add_draw_le (d : ℕ) (a : Fin d → GameOutcome) :
    countOutcome d a .lose + countOutcome d a .draw ≤ d := by
  have hdisj : Disjoint (Finset.univ.filter fun ℓ ↦ a ℓ = .lose)
      (Finset.univ.filter fun ℓ ↦ a ℓ = .draw) := by
    rw [Finset.disjoint_left]
    intro ℓ h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    rw [h₁] at h₂
    cases h₂
  rw [countOutcome_def, countOutcome_def, ← Finset.card_union_of_disjoint hdisj]
  calc (Finset.univ.filter (fun ℓ ↦ a ℓ = .lose) ∪
        Finset.univ.filter (fun ℓ ↦ a ℓ = .draw)).card
      ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_univ _
    _ = d := Finset.card_fin d

/-- `countOutcome d a .draw = 0` iff no child carries `.draw`. -/
theorem countOutcome_draw_eq_zero_iff (d : ℕ) (a : Fin d → GameOutcome) :
    countOutcome d a .draw = 0 ↔ ∀ ℓ : Fin d, a ℓ ≠ .draw := by
  simp [countOutcome_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- Stochastic update rule $\vartheta_{B_{p,q}}(a, b)$ of the bond percolation game automaton on
$T_d$ with alphabet `GameOutcome` $= \{W, L, D\}$. -/
def bondGameTransition (d : ℕ) (p q : ℝ) (a : Fin d → GameOutcome) (b : GameOutcome) : ℝ :=
  let i := countOutcome d a .lose
  let j := countOutcome d a .draw
  match b with
  | .win => 1 - p ^ i * (1 - q) ^ (d - i)
  | .draw => p ^ i * (1 - q) ^ (d - i) - p ^ (i + j) * (1 - q) ^ (d - i - j)
  | .lose => p ^ (i + j) * (1 - q) ^ (d - i - j)

/-- Definitional unfolding of `bondGameTransition`. -/
theorem bondGameTransition_def (d : ℕ) (p q : ℝ) (a : Fin d → GameOutcome) (b : GameOutcome) :
    bondGameTransition d p q a b =
      let i := countOutcome d a .lose
      let j := countOutcome d a .draw
      match b with
      | .win => 1 - p ^ i * (1 - q) ^ (d - i)
      | .draw => p ^ i * (1 - q) ^ (d - i) - p ^ (i + j) * (1 - q) ^ (d - i - j)
      | .lose => p ^ (i + j) * (1 - q) ^ (d - i - j) := rfl

/-- Evaluation of `bondGameTransition` at `.win`. -/
@[simp, grind =]
theorem bondGameTransition_win (d : ℕ) (p q : ℝ) (a : Fin d → GameOutcome) :
    bondGameTransition d p q a .win =
      1 - p ^ (countOutcome d a .lose) * (1 - q) ^ (d - countOutcome d a .lose) := rfl

/-- Evaluation of `bondGameTransition` at `.draw`. -/
@[simp, grind =]
theorem bondGameTransition_draw (d : ℕ) (p q : ℝ) (a : Fin d → GameOutcome) :
    bondGameTransition d p q a .draw =
      p ^ (countOutcome d a .lose) * (1 - q) ^ (d - countOutcome d a .lose) -
        p ^ (countOutcome d a .lose + countOutcome d a .draw) *
          (1 - q) ^ (d - countOutcome d a .lose - countOutcome d a .draw) := rfl

/-- Evaluation of `bondGameTransition` at `.lose`. -/
@[simp, grind =]
theorem bondGameTransition_lose (d : ℕ) (p q : ℝ) (a : Fin d → GameOutcome) :
    bondGameTransition d p q a .lose =
      p ^ (countOutcome d a .lose + countOutcome d a .draw) *
        (1 - q) ^ (d - countOutcome d a .lose - countOutcome d a .draw) := rfl

private lemma pow_mul_one_sub_antitone {d : ℕ} {p q : ℝ} (hpq : MemGameParams p q)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hk₂ : k₂ ≤ d) :
    p ^ k₂ * (1 - q) ^ (d - k₂) ≤ p ^ k₁ * (1 - q) ^ (d - k₁) := by
  have hpow_le : p ^ (k₂ - k₁) ≤ (1 - q) ^ (k₂ - k₁) :=
    pow_le_pow_left₀ hpq.p_nonneg (by linarith [hpq.add_lt_one]) (k₂ - k₁)
  calc p ^ k₂ * (1 - q) ^ (d - k₂)
      = p ^ k₁ * p ^ (k₂ - k₁) * (1 - q) ^ (d - k₂) := by
          rw [← pow_add, Nat.add_sub_of_le hk]
    _ ≤ p ^ k₁ * (1 - q) ^ (k₂ - k₁) * (1 - q) ^ (d - k₂) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le (pow_nonneg hpq.p_nonneg _))
            (pow_nonneg hpq.one_sub_q_pos.le _)
    _ = p ^ k₁ * (1 - q) ^ (d - k₁) := by
          rw [mul_assoc, ← pow_add, show (k₂ - k₁) + (d - k₂) = d - k₁ by omega]

/-- Nonnegativity of `bondGameTransition` for every admissible parameter pair `(p, q)`. -/
theorem bondGameTransition_nonneg {d : ℕ} {p q : ℝ} (hpq : MemGameParams p q)
    (a : Fin d → GameOutcome) (b : GameOutcome) :
    0 ≤ bondGameTransition d p q a b := by
  set i := countOutcome d a .lose
  set j := countOutcome d a .draw
  have hij : i + j ≤ d := countOutcome_lose_add_draw_le d a
  have h1q_nonneg : 0 ≤ 1 - q := hpq.one_sub_q_pos.le
  have h0_le : 0 ≤ p ^ (i + j) * (1 - q) ^ (d - i - j) :=
    mul_nonneg (pow_nonneg hpq.p_nonneg _) (pow_nonneg h1q_nonneg _)
  have hmid_le : p ^ (i + j) * (1 - q) ^ (d - i - j) ≤ p ^ i * (1 - q) ^ (d - i) := by
    rw [Nat.sub_sub]; exact pow_mul_one_sub_antitone hpq (Nat.le_add_right i j) hij
  have htop_le : p ^ i * (1 - q) ^ (d - i) ≤ 1 := by
    calc p ^ i * (1 - q) ^ (d - i)
        ≤ p ^ 0 * (1 - q) ^ (d - 0) :=
            pow_mul_one_sub_antitone hpq (Nat.zero_le i) (le_trans (Nat.le_add_right i j) hij)
      _ = (1 - q) ^ d := by simp
      _ ≤ 1 := pow_le_one₀ h1q_nonneg (by linarith [hpq.q_nonneg])
  cases b with
  | win => rw [bondGameTransition_win]; linarith
  | draw => rw [bondGameTransition_draw]; linarith
  | lose => rw [bondGameTransition_lose]; exact h0_le

/-- Row-sum identity for `bondGameTransition`. -/
theorem sum_bondGameTransition_eq_one (d : ℕ) (p q : ℝ) (a : Fin d → GameOutcome) :
    ∑ b : GameOutcome, bondGameTransition d p q a b = 1 := by
  have huniv : (Finset.univ : Finset GameOutcome) = {.win, .lose, .draw} := rfl
  rw [huniv, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
    bondGameTransition_win, bondGameTransition_lose, bondGameTransition_draw]
  ring

/-- The finite-state probabilistic tree automaton $B_{p,q}$ on `GameOutcome` capturing the
one-step recurrence relations of the bond percolation game on $T_d$. -/
def bondGamePTA (d : ℕ) (p q : ℝ) (hpq : MemGameParams p q) : ProbTreeAutomaton d GameOutcome where
  transition := bondGameTransition d p q
  transition_nonneg := bondGameTransition_nonneg hpq
  sum_transition_eq_one := sum_bondGameTransition_eq_one d p q

/-- Transition matrix of `bondGamePTA` equals `bondGameTransition`. -/
@[simp, grind =]
theorem bondGamePTA_transition (d : ℕ) (p q : ℝ) (hpq : MemGameParams p q) :
    (bondGamePTA d p q hpq).transition = bondGameTransition d p q := rfl

/-- Constant-losing boundary configuration $\delta_L^n$ assigning `.lose` to every vertex in
$L_n$. -/
def constLoseConfig (d n : ℕ) : RegTreeGen d n → GameOutcome :=
  fun _ ↦ .lose

/-- Definitional unfolding of `constLoseConfig`. -/
theorem constLoseConfig_def (d n : ℕ) :
    constLoseConfig d n = fun _ ↦ GameOutcome.lose := rfl

/-- Evaluation of `constLoseConfig`. -/
@[simp, grind =]
theorem constLoseConfig_apply (d n : ℕ) (u : RegTreeGen d n) :
    constLoseConfig d n u = .lose := rfl

/-- Under any draw-free boundary configuration $\sigma$ on $L_n$, every vertex $u \in L_i$ ($i \le
n$) has draw probability $0$ under `bondGamePTA`. -/
theorem bondGamePTA_nodeLaw_draw_eq_zero_of_ne_draw (d : ℕ) {p q : ℝ} (hpq : MemGameParams p q)
    {n : ℕ} {σ : RegTreeGen d n → GameOutcome} (hσ : ∀ u : RegTreeGen d n, σ u ≠ .draw) :
    ∀ {i : ℕ} (hi : i ≤ n) (u : RegTreeGen d i),
      ((bondGamePTA d p q hpq).nodeLaw n σ hi u).real {.draw} = 0 := by
  have haux : ∀ k i (hi : i + k = n) (u : RegTreeGen d i),
      ((bondGamePTA d p q hpq).nodeLaw n σ (by omega) u).real {.draw} = 0 := by
    intro k
    induction k with
    | zero =>
      intro i hi u
      obtain rfl : i = n := by omega
      simp [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton _), (hσ u).symm]
    | succ k ih =>
      intro i hi u
      have hi_lt : i < n := by omega
      rw [ProbTreeAutomaton.nodeLaw_real_singleton_step _ σ hi_lt u .draw]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases hex : ∃ ℓ : Fin d, a ℓ = .draw
      · obtain ⟨ℓ, hℓ⟩ := hex
        have hzero : ((bondGamePTA d p q hpq).nodeLaw n σ hi_lt (regChild u ℓ)).real {a ℓ} =
            0 := by
          rw [hℓ]; exact ih (i + 1) (by omega) (regChild u ℓ)
        rw [Finset.prod_eq_zero (Finset.mem_univ ℓ) hzero, zero_mul]
      · push Not at hex
        have hj : countOutcome d a .draw = 0 := (countOutcome_draw_eq_zero_iff d a).mpr hex
        simp [hj]
  intro i hi u
  exact haux (n - i) i (Nat.add_sub_of_le hi) u

/-- Under any draw-free boundary configuration $\sigma$ on $L_n$, the root draw probability
$\mu_{B_{p,q}}(\sigma)(\{D\})$ is $0$. -/
theorem bondGamePTA_rootLaw_draw_eq_zero_of_ne_draw (d : ℕ) {p q : ℝ} (hpq : MemGameParams p q)
    {n : ℕ} {σ : RegTreeGen d n → GameOutcome} (hσ : ∀ u : RegTreeGen d n, σ u ≠ .draw) :
    ((bondGamePTA d p q hpq).rootLaw n σ).real {.draw} = 0 :=
  bondGamePTA_nodeLaw_draw_eq_zero_of_ne_draw d hpq hσ (Nat.zero_le n) (regRoot d)

/-- Under the constant-losing boundary configuration $\delta_L^n$, the root draw probability
$\mu_{B_{p,q}}(\delta_L^n)(\{D\})$ equals $0$ for every $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem bondGamePTA_rootLaw_constLose_draw_eq_zero (d : ℕ) {p q : ℝ} (hpq : MemGameParams p q)
    (n : ℕ) :
    ((bondGamePTA d p q hpq).rootLaw n (constLoseConfig d n)).real {.draw} = 0 :=
  bondGamePTA_rootLaw_draw_eq_zero_of_ne_draw d hpq fun _ ↦ by simp

end Papers.arxiv_2303_11402
