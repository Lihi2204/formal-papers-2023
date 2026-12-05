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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2306_10281.SetAtoms

import Mathlib.Tactic.Linarith

/-!
# Semi-Oblivious Model Counters and Concentration Interfaces

This module defines under standard Lean axioms the randomized and deterministic semi-oblivious
$q$-query model counters of Section 3.1 of *Approximate Model Counting: Is SAT
Oracle More Powerful than NP Oracle?* (`arXiv:2306.10281v1`), proves the trace-support structural
invariant tracking unseen atom sizes and canonical sample roots from configurations alone, and
defines the expected preimage counts $\mathsf{N}_\ell(S)$, concentration-regime indicators
$Y_i$, and tracewise concentration interface.

## Main declarations

- `Papers.arxiv_2306_10281.unseenAtomCardAux`,
  `Papers.arxiv_2306_10281.SemiObliviousPolicy`,
  `Papers.arxiv_2306_10281.RandSemiObliviousCounter`,
  `Papers.arxiv_2306_10281.DetSemiObliviousCounter`,
  `Papers.arxiv_2306_10281.DetSemiObliviousCounter.runTracePrefix_support_invariant`:
  randomized and deterministic semi-oblivious $q$-query counters and trace-support invariants.
- `Papers.arxiv_2306_10281.expectedModelCount`, `Papers.arxiv_2306_10281.expectedCount`,
  `Papers.arxiv_2306_10281.concRegimeIndicator`,
  `Papers.arxiv_2306_10281.SatisfiesSetConc`,
  `Papers.arxiv_2306_10281.DetSemiObliviousCounter.SatisfiesTraceConc`:
  expected counts $f_\ell$ and $\mathsf{N}_\ell(S)$, indicator $Y_i$, and tracewise concentration
  predicates.

## Source correspondence

Formalizes definitions from Diptarka Chakraborty, Sourav Chakraborty, Gunjan Kumar, and Kuldeep S.
Meel, *Approximate Model Counting: Is SAT Oracle More Powerful than NP Oracle?*
(`arXiv:2306.10281v1`):

- Section 3.1 (`core-adaptive.tex:47-69, 111-120`):
  `unseenAtomCardAux`, `SemiObliviousPolicy`, `RandSemiObliviousCounter`,
  `DetSemiObliviousCounter`, `DetSemiObliviousCounter.runTracePrefix_support_invariant`.
- Section 3.2 (`mainfile.tex:536, 562-567, 573-586`):
  `expectedModelCount`, `expectedCount`, `SatisfiesSetConc`,
  `DetSemiObliviousCounter.SatisfiesTraceConc`.
- Section 3.3 (`mainfile.tex:669-680`):
  `concRegimeIndicator`.

## Formalization Notes

None.
-/

public section

universe u

open scoped BigOperators ENNReal

namespace Papers.arxiv_2306_10281

/-! ### Semi-Oblivious Policies and Randomized / Deterministic Counters -/

section SemiObliviousCounters

/-- Computes the deterministic unseen-atom cardinality $|\mathrm{atom}(A, b) \setminus S_i|$ at
step $i \le q$ purely from the configuration prefix `c` and previous `kChoice` values. -/
def unseenAtomCardAux {q : ℕ} (n : ℕ)
    (kFn : (i : Fin q) → ((t : Fin i.val) → StepConfig t.val) → (Fin i.val → Bool) → ℕ) :
    (i : ℕ) → (hi : i ≤ q) → ((t : Fin i) → StepConfig t.val) → (Fin i → Bool) → ℕ
  | 0, _, _, _ => 2 ^ n
  | i + 1, hi, c, b =>
    let cInit : (t : Fin i) → StepConfig t.val := fun t ↦ c t.castSucc
    let bInit : Fin i → Bool := Fin.init b
    let uPrev := unseenAtomCardAux n kFn i (Nat.le_of_succ_le hi) cInit bInit
    let kCur := kFn ⟨i, hi⟩ cInit bInit
    if b (Fin.last i) = true then
      if c (Fin.last i) = StepConfig.unseenAtom bInit then kCur - 1 else kCur
    else
      uPrev - kCur

@[simp]
lemma unseenAtomCardAux_zero {q : ℕ} (n : ℕ)
    (kFn : (i : Fin q) → ((t : Fin i.val) → StepConfig t.val) → (Fin i.val → Bool) → ℕ)
    (h0 : 0 ≤ q) (c : (t : Fin 0) → StepConfig t.val) (b : Fin 0 → Bool) :
    unseenAtomCardAux n kFn 0 h0 c b = 2 ^ n := by rfl

@[simp]
lemma unseenAtomCardAux_succ {q : ℕ} (n : ℕ)
    (kFn : (i : Fin q) → ((t : Fin i.val) → StepConfig t.val) → (Fin i.val → Bool) → ℕ)
    (i : ℕ) (hi : i + 1 ≤ q) (c : (t : Fin (i + 1)) → StepConfig t.val)
    (b : Fin (i + 1) → Bool) :
    unseenAtomCardAux n kFn (i + 1) hi c b =
      let cInit : (t : Fin i) → StepConfig t.val := fun t ↦ c t.castSucc
      let bInit : Fin i → Bool := Fin.init b
      let uPrev := unseenAtomCardAux n kFn i (Nat.le_of_succ_le hi) cInit bInit
      let kCur := kFn ⟨i, hi⟩ cInit bInit
      if b (Fin.last i) = true then
        if c (Fin.last i) = StepConfig.unseenAtom bInit then kCur - 1 else kCur
      else
        uPrev - kCur := by rfl

/-- A deterministic semi-oblivious choice policy (`\label{def:core}` Phase 1 + output estimator):
at each step $i < q$, looking only at the configuration prefix $C_i$, it selects valid unseen atom
counts `kChoice i c b ≤ |atom A b \ S_i|` and a history subset `KChoice i c ⊆ Fin i`, and after
$q$ queries produces a real estimate from $C_q$. -/
structure SemiObliviousPolicy (n q : ℕ) where
  /-- Number $k^A_i$ of unseen elements of each atom `b` to include in the $i$-th query set. -/
  kChoice : (i : Fin q) → ((t : Fin i.val) → StepConfig t.val) → (Fin i.val → Bool) → ℕ
  /-- Index set $K_i \subseteq \mathrm{Fin}\, i$ of previous samples to include in $O_i$. -/
  KChoice : (i : Fin q) → ((t : Fin i.val) → StepConfig t.val) → Finset (Fin i.val)
  /-- Final count estimate computed solely from the $q$ configurations $C_q$. -/
  output : ((i : Fin q) → StepConfig i.val) → ℝ
  /-- Validity bound ensuring $0 \le k^A_i \le |A \setminus S_i|$ on every configuration prefix. -/
  kChoice_le : ∀ (i : Fin q) (c : (t : Fin i.val) → StepConfig t.val) (b : Fin i.val → Bool),
    kChoice i c b ≤ unseenAtomCardAux n kChoice i.val (Nat.le_of_lt i.isLt) c b

namespace SemiObliviousPolicy

/-- Total unseen query-set size $|U_i| = \sum_b k_i(b)$ determined by configuration prefix `c`. -/
def unseenTotalCard {n q : ℕ} (P : SemiObliviousPolicy n q) (i : Fin q)
    (c : (t : Fin i.val) → StepConfig t.val) : ℕ :=
  ∑ b : Fin i.val → Bool, P.kChoice i c b

/-- Definitional unfolding of `SemiObliviousPolicy.unseenTotalCard`. -/
lemma unseenTotalCard_def {n q : ℕ} (P : SemiObliviousPolicy n q) (i : Fin q)
    (c : (t : Fin i.val) → StepConfig t.val) :
    P.unseenTotalCard i c = ∑ b : Fin i.val → Bool, P.kChoice i c b := by rfl

/-- Step-by-step execution of a `SemiObliviousPolicy` on input $\varphi$ following
`\label{def:core}` directly: at step $i$, draws $U_i$ uniformly from `candidateUnseenFamily` and
queries `satSampleOracle φ (formulaOfSet (O_i ∪ U_i))`. -/
noncomputable def runTracePrefix {n q : ℕ} (P : SemiObliviousPolicy n q)
    (φ : BooleanCircuit.Formula (Fin n)) :
    (i : ℕ) → (hi : i ≤ q) → PMF (StepTrace n i)
  | 0, _ => PMF.pure (Fin.elim0, Fin.elim0)
  | i + 1, hi =>
    (P.runTracePrefix φ i (Nat.le_of_succ_le hi)).bind fun tr ↦
      let c := configPrefix tr
      let k := P.kChoice ⟨i, hi⟩ c
      let O := selectedSeenSet tr.2 (P.KChoice ⟨i, hi⟩ c)
      let Upmf : PMF (Finset (Fin n → Bool)) :=
        if hne : (candidateUnseenFamily tr.1 tr.2 k).Nonempty then
          uniformFinsetPMF (candidateUnseenFamily tr.1 tr.2 k) hne
        else
          PMF.pure ∅
      Upmf.bind fun U ↦
        let Ai := O ∪ U
        (satSampleOracle φ (formulaOfSet Ai)).map fun ai ↦
          (Fin.snoc tr.1 Ai, Fin.snoc tr.2 ai)

@[simp]
lemma runTracePrefix_zero {n q : ℕ} (P : SemiObliviousPolicy n q)
    (φ : BooleanCircuit.Formula (Fin n)) :
    P.runTracePrefix φ 0 (Nat.zero_le q) = PMF.pure (Fin.elim0, Fin.elim0) := by rfl

@[simp]
lemma runTracePrefix_succ {n q : ℕ} (P : SemiObliviousPolicy n q)
    (φ : BooleanCircuit.Formula (Fin n)) (i : ℕ) (hi : i + 1 ≤ q) :
    P.runTracePrefix φ (i + 1) hi =
      (P.runTracePrefix φ i (Nat.le_of_succ_le hi)).bind fun tr ↦
        let c := configPrefix tr
        let k := P.kChoice ⟨i, hi⟩ c
        let O := selectedSeenSet tr.2 (P.KChoice ⟨i, hi⟩ c)
        let Upmf : PMF (Finset (Fin n → Bool)) :=
          if hne : (candidateUnseenFamily tr.1 tr.2 k).Nonempty then
            uniformFinsetPMF (candidateUnseenFamily tr.1 tr.2 k) hne
          else
            PMF.pure ∅
        Upmf.bind fun U ↦
          let Ai := O ∪ U
          (satSampleOracle φ (formulaOfSet Ai)).map fun ai ↦
            (Fin.snoc tr.1 Ai, Fin.snoc tr.2 ai) := by rfl

/-- Full length-$q$ trace distribution of `P` on input $\varphi$. -/
noncomputable def runTrace {n q : ℕ} (P : SemiObliviousPolicy n q)
    (φ : BooleanCircuit.Formula (Fin n)) : PMF (StepTrace n q) :=
  P.runTracePrefix φ q le_rfl

/-- Definitional unfolding of `SemiObliviousPolicy.runTrace`. -/
lemma runTrace_def {n q : ℕ} (P : SemiObliviousPolicy n q)
    (φ : BooleanCircuit.Formula (Fin n)) :
    P.runTrace φ = P.runTracePrefix φ q le_rfl := by rfl

/-- Output estimate distribution of `P` on input $\varphi$. -/
noncomputable def run {n q : ℕ} (P : SemiObliviousPolicy n q)
    (φ : BooleanCircuit.Formula (Fin n)) : PMF ℝ :=
  (P.runTrace φ).map fun tr ↦ P.output (configPrefix tr)

/-- Definitional unfolding of `SemiObliviousPolicy.run`. -/
lemma run_def {n q : ℕ} (P : SemiObliviousPolicy n q)
    (φ : BooleanCircuit.Formula (Fin n)) :
    P.run φ = (P.runTrace φ).map fun tr ↦ P.output (configPrefix tr) := by rfl

/-- Failure probability (in `ℝ≥0∞`) of `P` to output a $(1 + \varepsilon)$-approximation of
$|\mathsf{sol}(\varphi)|$. -/
noncomputable def errorProb {n q : ℕ} (P : SemiObliviousPolicy n q) (ε : ℝ)
    (φ : BooleanCircuit.Formula (Fin n)) : ℝ≥0∞ :=
  (P.run φ).toOuterMeasure {est : ℝ | ¬ IsApproxEst (sol φ).card ε est}

/-- Definitional unfolding of `SemiObliviousPolicy.errorProb`. -/
lemma errorProb_def {n q : ℕ} (P : SemiObliviousPolicy n q) (ε : ℝ)
    (φ : BooleanCircuit.Formula (Fin n)) :
    P.errorProb ε φ =
      (P.run φ).toOuterMeasure {est : ℝ | ¬ IsApproxEst (sol φ).card ε est} := by rfl

end SemiObliviousPolicy

/-- A randomized semi-oblivious $q$-query model counter, combining a `PMF`
over internal choice seeds `Seed` with uniform random sampling from `candidateUnseenFamily` in
Phase 2 of each query step. -/
structure RandSemiObliviousCounter (n q : ℕ) : Type (u + 1) where
  /-- Internal coin-toss space for Phase-1 choice selection and final estimation. -/
  Seed : Type u
  /-- Probability distribution over internal seeds. -/
  seedDist : PMF Seed
  /-- Semi-oblivious policy indexed by internal seed. -/
  policy : Seed → SemiObliviousPolicy n q

namespace RandSemiObliviousCounter

/-- A randomized semi-oblivious counter is an $(\varepsilon, \delta)$-approximate counter if on
every formula $\varphi$ over `Fin n`, its expected failure probability is at most $\delta$. -/
def IsApproxCounter {n q : ℕ} (T : RandSemiObliviousCounter.{u} n q) (ε δ : ℝ) : Prop :=
  ∀ φ : BooleanCircuit.Formula (Fin n),
    (∑' r, T.seedDist r * (T.policy r).errorProb ε φ) ≤ ENNReal.ofReal δ

/-- Definitional unfolding of `RandSemiObliviousCounter.IsApproxCounter`. -/
lemma isApproxCounter_def {n q : ℕ} (T : RandSemiObliviousCounter.{u} n q) (ε δ : ℝ) :
    T.IsApproxCounter ε δ =
      ∀ φ : BooleanCircuit.Formula (Fin n),
        (∑' r, T.seedDist r * (T.policy r).errorProb ε φ) ≤ ENNReal.ofReal δ := by rfl

@[simp, grind =]
lemma isApproxCounter_iff {n q : ℕ} {T : RandSemiObliviousCounter.{u} n q} {ε δ : ℝ} :
    T.IsApproxCounter ε δ ↔
      ∀ φ : BooleanCircuit.Formula (Fin n),
        (∑' r, T.seedDist r * (T.policy r).errorProb ε φ) ≤ ENNReal.ofReal δ := by rfl

end RandSemiObliviousCounter

/-- A deterministic semi-oblivious $q$-query counter (`core-adaptive.tex:111-120`), obtained by
fixing all internal randomness of a semi-oblivious counter: both the `SemiObliviousPolicy` and the
stepwise permutations `perm : Fin q → Equiv.Perm (Fin n → Bool)` used to generate $U_i$. -/
structure DetSemiObliviousCounter (n q : ℕ) where
  /-- Underlying deterministic semi-oblivious choice policy. -/
  policy : SemiObliviousPolicy n q
  /-- Fixed stepwise permutations selecting `unseenQuerySet (perm i)` in Phase 2. -/
  perm : Fin q → Equiv.Perm (Fin n → Bool)

namespace DetSemiObliviousCounter

/-- Step-$i$ unseen query set $U_i$ produced by `D` on trace `tr : StepTrace n i.val`. -/
noncomputable def stepUnseenSet {n q : ℕ} (D : DetSemiObliviousCounter n q) (i : Fin q)
    (tr : StepTrace n i.val) : Finset (Fin n → Bool) :=
  unseenQuerySet (D.perm i) tr.1 tr.2 (D.policy.kChoice i (configPrefix tr))

/-- Definitional unfolding of `DetSemiObliviousCounter.stepUnseenSet`. -/
lemma stepUnseenSet_def {n q : ℕ} (D : DetSemiObliviousCounter n q) (i : Fin q)
    (tr : StepTrace n i.val) :
    D.stepUnseenSet i tr =
      unseenQuerySet (D.perm i) tr.1 tr.2 (D.policy.kChoice i (configPrefix tr)) := by rfl

/-- Step-$i$ selected seen set $O_i$ produced by `D` on trace `tr : StepTrace n i.val`. -/
def stepSelectedSet {n q : ℕ} (D : DetSemiObliviousCounter n q) (i : Fin q)
    (tr : StepTrace n i.val) : Finset (Fin n → Bool) :=
  selectedSeenSet tr.2 (D.policy.KChoice i (configPrefix tr))

/-- Definitional unfolding of `DetSemiObliviousCounter.stepSelectedSet`. -/
lemma stepSelectedSet_def {n q : ℕ} (D : DetSemiObliviousCounter n q) (i : Fin q)
    (tr : StepTrace n i.val) :
    D.stepSelectedSet i tr = selectedSeenSet tr.2 (D.policy.KChoice i (configPrefix tr)) := by rfl

/-- Step-$i$ full query set $A_i = O_i \cup U_i$ produced by `D` on trace `tr`. -/
noncomputable def stepQuerySet {n q : ℕ} (D : DetSemiObliviousCounter n q) (i : Fin q)
    (tr : StepTrace n i.val) : Finset (Fin n → Bool) :=
  D.stepSelectedSet i tr ∪ D.stepUnseenSet i tr

/-- Definitional unfolding of `DetSemiObliviousCounter.stepQuerySet`. -/
lemma stepQuerySet_def {n q : ℕ} (D : DetSemiObliviousCounter n q) (i : Fin q)
    (tr : StepTrace n i.val) :
    D.stepQuerySet i tr = D.stepSelectedSet i tr ∪ D.stepUnseenSet i tr := by rfl

/-- Distribution over length-$i$ traces `(A_{< i}, s_{< i})` produced by running a deterministic
semi-oblivious counter `D` on input $\varphi$ against `satSampleOracle`. -/
noncomputable def runTracePrefix {n q : ℕ} (D : DetSemiObliviousCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) :
    (i : ℕ) → (hi : i ≤ q) → PMF (StepTrace n i)
  | 0, _ => PMF.pure (Fin.elim0, Fin.elim0)
  | i + 1, hi =>
    (D.runTracePrefix φ i (Nat.le_of_succ_le hi)).bind fun tr ↦
      let Ai := D.stepQuerySet ⟨i, hi⟩ tr
      (satSampleOracle φ (formulaOfSet Ai)).map fun ai ↦
        (Fin.snoc tr.1 Ai, Fin.snoc tr.2 ai)

@[simp]
lemma runTracePrefix_zero {n q : ℕ} (D : DetSemiObliviousCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) :
    D.runTracePrefix φ 0 (Nat.zero_le q) = PMF.pure (Fin.elim0, Fin.elim0) := by rfl

@[simp]
lemma runTracePrefix_succ {n q : ℕ} (D : DetSemiObliviousCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) (i : ℕ) (hi : i + 1 ≤ q) :
    D.runTracePrefix φ (i + 1) hi =
      (D.runTracePrefix φ i (Nat.le_of_succ_le hi)).bind fun tr ↦
        let Ai := D.stepQuerySet ⟨i, hi⟩ tr
        (satSampleOracle φ (formulaOfSet Ai)).map fun ai ↦
          (Fin.snoc tr.1 Ai, Fin.snoc tr.2 ai) := by rfl

/-- Full length-$q$ trace distribution of `D` on input $\varphi$. -/
noncomputable def runTrace {n q : ℕ} (D : DetSemiObliviousCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) : PMF (StepTrace n q) :=
  D.runTracePrefix φ q le_rfl

/-- Definitional unfolding of `DetSemiObliviousCounter.runTrace`. -/
lemma runTrace_def {n q : ℕ} (D : DetSemiObliviousCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) :
    D.runTrace φ = D.runTracePrefix φ q le_rfl := by rfl

/-- Configuration-sequence distribution `(Z_0, ..., Z_{q-1})` of `D` on input $\varphi$. -/
noncomputable def runConfigTrace {n q : ℕ} (D : DetSemiObliviousCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) : PMF ((i : Fin q) → StepConfig i.val) :=
  (D.runTrace φ).map configPrefix

/-- Definitional unfolding of `DetSemiObliviousCounter.runConfigTrace`. -/
lemma runConfigTrace_def {n q : ℕ} (D : DetSemiObliviousCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) :
    D.runConfigTrace φ = (D.runTrace φ).map configPrefix := by rfl

/-- Output estimate distribution of `D` on input $\varphi$. -/
noncomputable def run {n q : ℕ} (D : DetSemiObliviousCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) : PMF ℝ :=
  (D.runTrace φ).map fun tr ↦ D.policy.output (configPrefix tr)

/-- Definitional unfolding of `DetSemiObliviousCounter.run`. -/
lemma run_def {n q : ℕ} (D : DetSemiObliviousCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) :
    D.run φ = (D.runTrace φ).map fun tr ↦ D.policy.output (configPrefix tr) := by rfl

/-- Failure probability (in `ℝ≥0∞`) of `D` on input $\varphi$. -/
noncomputable def errorProb {n q : ℕ} (D : DetSemiObliviousCounter n q) (ε : ℝ)
    (φ : BooleanCircuit.Formula (Fin n)) : ℝ≥0∞ :=
  (D.run φ).toOuterMeasure {est : ℝ | ¬ IsApproxEst (sol φ).card ε est}

/-- Definitional unfolding of `DetSemiObliviousCounter.errorProb`. -/
lemma errorProb_def {n q : ℕ} (D : DetSemiObliviousCounter n q) (ε : ℝ)
    (φ : BooleanCircuit.Formula (Fin n)) :
    D.errorProb ε φ =
      (D.run φ).toOuterMeasure {est : ℝ | ¬ IsApproxEst (sol φ).card ε est} := by rfl

private lemma atom_snoc_sdiff_unchanged {n i : ℕ} (A : Fin i → Finset (Fin n → Bool))
    (S O U : Finset (Fin n → Bool)) (hO : O ⊆ S) (hU : Disjoint U S)
    (b : Fin (i + 1) → Bool) :
    atom (Fin.snoc A (O ∪ U)) b \ S =
      if b (Fin.last i) = true then
        U ∩ atom A (Fin.init b)
      else
        (atom A (Fin.init b) \ S) \ (U ∩ atom A (Fin.init b)) := by
  have hsplit : ∀ y ∉ S, y ∈ atom (Fin.snoc A (O ∪ U)) b ↔
      y ∈ atom A (Fin.init b) ∧ (b (Fin.last i) = true ↔ y ∈ U) := by
    intro y hyS
    have hyO : y ∉ O := fun hy ↦ hyS (hO hy)
    have hyOU : y ∈ O ∪ U ↔ y ∈ U := by
      rw [Finset.mem_union]
      exact ⟨fun h ↦ h.resolve_left hyO, Or.inr⟩
    simp only [mem_atom_iff]
    constructor
    · intro hall
      refine ⟨fun r ↦ by simpa [Fin.init] using hall r.castSucc, ?_⟩
      have hlast := hall (Fin.last i)
      simp only [Fin.snoc_last] at hlast
      rw [← hlast, decide_eq_true_eq, hyOU]
    · rintro ⟨hb₀, hlast⟩ j
      refine Fin.lastCases ?_ (fun r ↦ by simpa [Fin.init] using hb₀ r) j
      simp only [Fin.snoc_last]
      cases hbl : b (Fin.last i)
      · simp only [hbl, Bool.false_eq_true, false_iff] at hlast
        simp [hyOU, hlast]
      · simp only [hbl, true_iff] at hlast
        simp [hyOU, hlast]
  cases hbl : b (Fin.last i)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ⟨hyA, hyS⟩
      have hs := (hsplit y hyS).mp hyA
      rw [hbl] at hs
      exact ⟨⟨hs.1, hyS⟩, fun ⟨hyU, _⟩ ↦ Bool.false_ne_true (hs.2.mpr hyU)⟩
    · rintro ⟨⟨hyB, hyS⟩, hnot⟩
      refine ⟨(hsplit y hyS).mpr ⟨hyB, ?_⟩, hyS⟩
      rw [hbl]; simp only [Bool.false_eq_true, false_iff]
      exact fun hyU ↦ hnot ⟨hyU, hyB⟩
  · simp only [↓reduceIte]
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ⟨hyA, hyS⟩
      have hs := (hsplit y hyS).mp hyA
      rw [hbl] at hs
      exact ⟨hs.2.mp rfl, hs.1⟩
    · rintro ⟨hyU, hyB⟩
      have hyS : y ∉ S := Finset.disjoint_left.mp hU hyU
      refine ⟨(hsplit y hyS).mpr ⟨hyB, ?_⟩, hyS⟩
      rw [hbl]; exact ⟨fun _ ↦ hyU, fun _ ↦ rfl⟩

/-- Structural invariant for every trace `tr` in the support of `D.runTracePrefix φ i hi`:
1. every non-$\bot$ sample `tr.2 m = some x` lies in `tr.1 m ∩ sol φ`,
2. `canonSampleRoot (configPrefix tr)` characterizes `none` vs `some` and sample equality,
3. `canonSampleRoot` identifies the unique minimum index `< i` where each sample first appeared,
4. every unseen atom `atom tr.1 b \ seenSet tr.2` has exact cardinality `unseenAtomCardAux`. -/
lemma runTracePrefix_support_invariant {n q : ℕ} (D : DetSemiObliviousCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) :
    ∀ (i : ℕ) (hi : i ≤ q) (tr : StepTrace n i),
      D.runTracePrefix φ i hi tr ≠ 0 →
      (∀ (m : Fin i) (x : Fin n → Bool), tr.2 m = some x → x ∈ tr.1 m ∧ x ∈ sol φ) ∧
      (∀ m : Fin i, canonSampleRoot (configPrefix tr) m = none ↔ tr.2 m = none) ∧
      (∀ (m : Fin i) (j : Fin i), canonSampleRoot (configPrefix tr) m = some j →
        j.val ≤ m.val ∧ tr.2 j = tr.2 m ∧ tr.2 j ≠ none ∧
        ∀ r : Fin i, r < j → tr.2 r ≠ tr.2 j) ∧
      (∀ b : Fin i → Bool,
        (atom tr.1 b \ seenSet tr.2).card =
          unseenAtomCardAux n D.policy.kChoice i hi (configPrefix tr) b) := by
  intro i hi
  induction i with
  | zero =>
    intro tr hpos
    rw [runTracePrefix_zero, PMF.pure_apply] at hpos
    have hEq : tr = (Fin.elim0, Fin.elim0) := by
      by_contra hne; rw [ite_eq_right hne] at hpos; exact hpos rfl
    subst hEq
    refine ⟨fun m ↦ Fin.elim0 m, fun m ↦ Fin.elim0 m, fun m ↦ Fin.elim0 m, fun b ↦ ?_⟩
    rw [atom_zero, seenSet_zero, Finset.sdiff_empty, unseenAtomCardAux_zero]
    simp
  | succ i ih =>
    intro tr hpos
    rw [runTracePrefix_succ, PMF.bind_apply] at hpos
    obtain ⟨tr₀, htr₀⟩ := not_forall.mp (mt tsum_eq_zero_iff.mpr hpos)
    have htr₀_pos : D.runTracePrefix φ i (Nat.le_of_succ_le hi) tr₀ ≠ 0 :=
      left_ne_zero_of_mul htr₀
    have hmap_pos := right_ne_zero_of_mul htr₀
    rw [PMF.map_apply] at hmap_pos
    obtain ⟨ai, hai⟩ := not_forall.mp (mt tsum_eq_zero_iff.mpr hmap_pos)
    by_cases hEq : tr = (Fin.snoc tr₀.1 (D.stepQuerySet ⟨i, hi⟩ tr₀), Fin.snoc tr₀.2 ai)
    · rw [ite_eq_left hEq] at hai
      subst hEq
      obtain ⟨hsol₀, hnone₀, hroot₀, hcard₀⟩ := ih (Nat.le_of_succ_le hi) tr₀ htr₀_pos
      set c₀ := configPrefix tr₀
      set k₀ := D.policy.kChoice ⟨i, hi⟩ c₀
      set O₀ := D.stepSelectedSet ⟨i, hi⟩ tr₀
      set U₀ := D.stepUnseenSet ⟨i, hi⟩ tr₀
      set A_i := D.stepQuerySet ⟨i, hi⟩ tr₀
      have hAi_eq : A_i = O₀ ∪ U₀ := rfl
      have hk₀_le : ∀ b : Fin i → Bool, k₀ b ≤ (atom tr₀.1 b \ seenSet tr₀.2).card := fun b ↦ by
        rw [hcard₀ b]; exact D.policy.kChoice_le ⟨i, hi⟩ c₀ b
      have hU₀_mem : U₀ ∈ candidateUnseenFamily tr₀.1 tr₀.2 k₀ :=
        unseenQuerySet_mem_candidateUnseenFamily (D.perm ⟨i, hi⟩) hk₀_le
      have hU₀_disj : Disjoint U₀ (seenSet tr₀.2) :=
        (mem_candidateUnseenFamily_iff.mp hU₀_mem).1
      have hU₀_card : ∀ b : Fin i → Bool, (U₀ ∩ atom tr₀.1 b).card = k₀ b :=
        (mem_candidateUnseenFamily_iff.mp hU₀_mem).2
      have hO₀_sub : O₀ ⊆ seenSet tr₀.2 := selectedSeenSet_subset_seenSet _ _
      have hU₀_sub_sdiff : ∀ b₀, U₀ ∩ atom tr₀.1 b₀ ⊆ atom tr₀.1 b₀ \ seenSet tr₀.2 :=
        fun b₀ y hy ↦ Finset.mem_sdiff.mpr
          ⟨(Finset.mem_inter.mp hy).2, Finset.disjoint_left.mp hU₀_disj (Finset.mem_inter.mp hy).1⟩
      have hai_valid : ∀ x, ai = some x → x ∈ A_i ∧ x ∈ sol φ := by
        intro x hx
        rw [hx, satSampleOracle_apply_some, sol_inf, sol_formulaOfSet] at hai
        have hmem : x ∈ sol φ ∩ A_i := by
          by_contra hnot; rw [ite_eq_right hnot] at hai; exact hai rfl
        exact ⟨(Finset.mem_inter.mp hmem).2, (Finset.mem_inter.mp hmem).1⟩
      have hcfg_cast : ∀ r : Fin i,
          configPrefix (Fin.snoc tr₀.1 A_i, Fin.snoc tr₀.2 ai) r.castSucc = c₀ r :=
        configPrefix_snoc_castSucc tr₀ A_i ai
      have hcfg_last :
          configPrefix (Fin.snoc tr₀.1 A_i, Fin.snoc tr₀.2 ai) (Fin.last i) =
            stepConfigOfSample tr₀.1 tr₀.2 ai :=
        configPrefix_snoc_last tr₀ A_i ai
      have hroot_cast : ∀ r : Fin i,
          canonSampleRoot (configPrefix (Fin.snoc tr₀.1 A_i, Fin.snoc tr₀.2 ai)) r.castSucc =
            (canonSampleRoot c₀ r).map Fin.castSucc := by
        intro r
        simp only [canonSampleRoot_def, hcfg_cast r]
        cases c₀ r <;> rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro m x hmx
        dsimp only at hmx ⊢
        refine Fin.lastCases (fun h ↦ ?_) (fun r h ↦ ?_) m hmx
        · simp only [Fin.snoc_last] at h ⊢
          exact hai_valid x h
        · simp only [Fin.snoc_castSucc] at h ⊢
          exact hsol₀ r x h
      · intro m
        dsimp only
        refine Fin.lastCases ?_ (fun r ↦ ?_) m
        · simp only [canonSampleRoot_def, hcfg_last, Fin.snoc_last]
          cases hai_eq : ai with
          | none => simp
          | some x =>
            by_cases hx : x ∈ seenSet tr₀.2
            · obtain ⟨j, _, _, hsc⟩ := stepConfigOfSample_some_of_mem tr₀.1 tr₀.2 hx
              rw [hsc]; simp
            · rw [stepConfigOfSample_some_of_notMem tr₀.1 tr₀.2 hx]; simp
        · rw [hroot_cast r, Fin.snoc_castSucc, ← hnone₀ r]
          cases canonSampleRoot c₀ r <;> simp
      · intro m j hmj
        dsimp only
        refine Fin.lastCases (fun hm_last ↦ ?_) (fun r hm_cast ↦ ?_) m hmj
        · simp only [canonSampleRoot_def, hcfg_last] at hm_last
          cases hai_eq : ai with
          | none => rw [hai_eq] at hm_last; simp at hm_last
          | some x =>
            rw [hai_eq] at hm_last
            by_cases hx : x ∈ seenSet tr₀.2
            · obtain ⟨j₀, hj₀_eq, hj₀_min, hsc⟩ := stepConfigOfSample_some_of_mem tr₀.1 tr₀.2 hx
              rw [hsc] at hm_last
              simp only [Option.some.injEq] at hm_last
              subst hm_last
              have hj_cast : ∀ h : j₀.val < i + 1,
                  (⟨j₀.val, h⟩ : Fin (i + 1)) = j₀.castSucc := fun _ ↦ rfl
              rw [hj_cast]
              refine ⟨Nat.le_of_lt j₀.isLt, ?_, ?_, ?_⟩
              · simp [hj₀_eq]
              · simp [hj₀_eq]
              · intro r' hr'
                have hr'_lt : r'.val < i := lt_trans hr' j₀.isLt
                have hr'_eq : r' = (⟨r'.val, hr'_lt⟩ : Fin i).castSucc := by ext; rfl
                rw [hr'_eq]
                simp only [Fin.snoc_castSucc, hj₀_eq]
                exact hj₀_min ⟨r'.val, hr'_lt⟩ hr'
            · rw [stepConfigOfSample_some_of_notMem tr₀.1 tr₀.2 hx] at hm_last
              simp only [Option.some.injEq] at hm_last
              subst hm_last
              refine ⟨le_rfl, rfl, by simp, fun r' hr' ↦ ?_⟩
              have hr'_lt : r'.val < i := hr'
              have hr'_eq : r' = (⟨r'.val, hr'_lt⟩ : Fin i).castSucc := by ext; rfl
              rw [hr'_eq, Fin.snoc_castSucc, Fin.snoc_last]
              intro hEq_r
              exact hx (mem_seenSet_iff.mpr ⟨⟨r'.val, hr'_lt⟩, hEq_r⟩)
        · rw [hroot_cast r] at hm_cast
          cases hc_r : canonSampleRoot c₀ r with
          | none => rw [hc_r] at hm_cast; simp at hm_cast
          | some j₀ =>
            rw [hc_r] at hm_cast
            simp only [Option.map_some, Option.some.injEq] at hm_cast
            subst hm_cast
            obtain ⟨hle, heq_jm, hne_none, hmin⟩ := hroot₀ r j₀ hc_r
            refine ⟨hle, ?_, ?_, ?_⟩
            · simp only [Fin.snoc_castSucc, heq_jm]
            · simp only [Fin.snoc_castSucc]; exact hne_none
            · intro r' hr'
              have hr'_lt : r'.val < i := lt_trans hr' j₀.isLt
              have hr'_eq : r' = (⟨r'.val, hr'_lt⟩ : Fin i).castSucc := by ext; rfl
              rw [hr'_eq, Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact hmin ⟨r'.val, hr'_lt⟩ hr'
      · intro b
        dsimp only
        rw [unseenAtomCardAux_succ]
        have hinit_cfg : (fun t : Fin i ↦
            configPrefix (Fin.snoc tr₀.1 A_i, Fin.snoc tr₀.2 ai) t.castSucc) = c₀ :=
          funext hcfg_cast
        simp only [hinit_cfg, hcfg_last]
        have hbase := atom_snoc_sdiff_unchanged tr₀.1 (seenSet tr₀.2) O₀ U₀ hO₀_sub hU₀_disj b
        cases hai_eq : ai with
        | none =>
          rw [seenSet_snoc_none, stepConfigOfSample_none, hAi_eq, hbase]
          cases hbl : b (Fin.last i)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [Finset.card_sdiff_of_subset (hU₀_sub_sdiff (Fin.init b)), hcard₀, hU₀_card]
          · simp only [↓reduceIte, reduceCtorEq]
            rw [hU₀_card]
        | some x =>
          rw [seenSet_snoc_some]
          by_cases hxS : x ∈ seenSet tr₀.2
          · obtain ⟨j₀, _, _, hsc⟩ := stepConfigOfSample_some_of_mem tr₀.1 tr₀.2 hxS
            rw [Finset.insert_eq_of_mem hxS, hsc, hAi_eq, hbase]
            cases hbl : b (Fin.last i)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [Finset.card_sdiff_of_subset (hU₀_sub_sdiff (Fin.init b)), hcard₀, hU₀_card]
            · simp only [↓reduceIte, reduceCtorEq]
              rw [hU₀_card]
          · have hsdiff_ins : atom (Fin.snoc tr₀.1 A_i) b \ insert x (seenSet tr₀.2) =
                (atom (Fin.snoc tr₀.1 A_i) b \ seenSet tr₀.2) \ {x} := by
              ext y; simp [and_assoc, and_comm]
            rw [stepConfigOfSample_some_of_notMem tr₀.1 tr₀.2 hxS, hsdiff_ins, hAi_eq, hbase]
            have hxAi : x ∈ O₀ ∪ U₀ := hAi_eq ▸ (hai_valid x hai_eq).1
            have hxU : x ∈ U₀ :=
              (Finset.mem_union.mp hxAi).resolve_left fun hxO ↦ hxS (hO₀_sub hxO)
            let bx : Fin i → Bool := fun j ↦ decide (x ∈ tr₀.1 j)
            have hxbx : x ∈ atom tr₀.1 bx := mem_atom_iff.mpr fun _ ↦ rfl
            cases hbl : b (Fin.last i)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hx_not : x ∉ (atom tr₀.1 (Fin.init b) \ seenSet tr₀.2) \
                  (U₀ ∩ atom tr₀.1 (Fin.init b)) := by
                simp only [Finset.mem_sdiff, Finset.mem_inter, not_and]
                intro h1 hnot
                exact hnot hxU h1.1
              rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hx_not,
                Finset.card_sdiff_of_subset (hU₀_sub_sdiff (Fin.init b)), hcard₀, hU₀_card]
            · simp only [↓reduceIte, StepConfig.unseenAtom.injEq]
              by_cases hbx : bx = Fin.init b
              · rw [ite_eq_left hbx, ← hbx]
                have hx_in : x ∈ U₀ ∩ atom tr₀.1 bx := Finset.mem_inter.mpr ⟨hxU, hxbx⟩
                rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hx_in),
                  Finset.card_singleton, hU₀_card bx]
              · rw [ite_eq_right hbx]
                have hx_not : x ∉ U₀ ∩ atom tr₀.1 (Fin.init b) := by
                  rw [Finset.mem_inter]
                  rintro ⟨_, hxb₀⟩
                  exact hbx (by funext j; rw [← mem_atom_iff.mp hxb₀ j])
                rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hx_not, hU₀_card]
    · rw [ite_eq_right hEq] at hai; exact absurd rfl hai

end DetSemiObliviousCounter

end SemiObliviousCounters

/-! ### Expected Preimage Counts, Indicator $Y_i$, and Tracewise Concentration -/

section ConcentrationInterface

/-- Expected model count $f_\ell = 2^n / 2^\ell$ of the hard formula $\varphi_\ell$
(`mainfile.tex:536`). -/
noncomputable def expectedModelCount (n ℓ : ℕ) : ℝ :=
  (2 : ℝ) ^ n / (2 : ℝ) ^ ℓ

/-- Definitional unfolding of `expectedModelCount`. -/
lemma expectedModelCount_def (n ℓ : ℕ) :
    expectedModelCount n ℓ = (2 : ℝ) ^ n / (2 : ℝ) ^ ℓ := by rfl

/-- Expected satisfying-assignment count $\mathsf{N}_\ell(S) = |S| / 2^\ell$ in a subset
$S \subseteq \{T, F\}^n$ (`mainfile.tex:562-567`). -/
noncomputable def expectedCount {n : ℕ} (S : Finset (Fin n → Bool)) (ℓ : ℕ) : ℝ :=
  (S.card : ℝ) / (2 : ℝ) ^ ℓ

/-- Definitional unfolding of `expectedCount`. -/
lemma expectedCount_def {n : ℕ} (S : Finset (Fin n → Bool)) (ℓ : ℕ) :
    expectedCount S ℓ = (S.card : ℝ) / (2 : ℝ) ^ ℓ := by rfl

/-- Concentration-regime indicator $Y_i \in \mathrm{Bool}$ (`\label{eq:defY}`,
`mainfile.tex:671-680`): `true` ($1$) iff
$n^{-(\log n)^4} \le |U_i| / 2^\ell \le n^{(\log n)^4}$, and `false` ($0$) otherwise. -/
noncomputable def concRegimeIndicator (n ℓ uCard : ℕ) : Bool :=
  decide (((n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ)))⁻¹ ≤ (uCard : ℝ) / (2 : ℝ) ^ ℓ ∧
    (uCard : ℝ) / (2 : ℝ) ^ ℓ ≤ (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ)))

/-- Definitional unfolding of `concRegimeIndicator`. -/
lemma concRegimeIndicator_def (n ℓ uCard : ℕ) :
    concRegimeIndicator n ℓ uCard =
      decide (((n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ)))⁻¹ ≤ (uCard : ℝ) / (2 : ℝ) ^ ℓ ∧
        (uCard : ℝ) / (2 : ℝ) ^ ℓ ≤ (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ))) := by rfl

@[simp, grind =]
lemma concRegimeIndicator_eq_true_iff {n ℓ uCard : ℕ} :
    concRegimeIndicator n ℓ uCard = true ↔
      ((n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ)))⁻¹ ≤ (uCard : ℝ) / (2 : ℝ) ^ ℓ ∧
        (uCard : ℝ) / (2 : ℝ) ^ ℓ ≤ (n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ)) := by
  rw [concRegimeIndicator_def, decide_eq_true_eq]

/-- Three-regime concentration property of `\label{lem:conc-ine}` (`mainfile.tex:581-585`) for a
subset $W \subseteq \{T, F\}^n$ against formula $\varphi$ at level $\ell$:
1. if $\mathsf{N}_\ell(W) < n^{-(\log n)^4}$, then $|W \cap \mathsf{sol}(\varphi)| = 0$;
2. if $\mathsf{N}_\ell(W) \ge (\log n)^5$, then
   $\frac{1}{2} \mathsf{N}_\ell(W) \le |W \cap \mathsf{sol}(\varphi)| \le
   \frac{3}{2} \mathsf{N}_\ell(W)$;
3. if $\mathsf{N}_\ell(W) \le (\log n)^5$, then
   $|W \cap \mathsf{sol}(\varphi)| \le 2 (\log n)^5$. -/
def SatisfiesSetConc {n : ℕ} (φ : BooleanCircuit.Formula (Fin n)) (ℓ : ℕ)
    (W : Finset (Fin n → Bool)) : Prop :=
  (expectedCount W ℓ < ((n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ)))⁻¹ →
    (W ∩ sol φ).card = 0) ∧
  ((Real.log (n : ℝ)) ^ (5 : ℕ) ≤ expectedCount W ℓ →
    (1 / 2 : ℝ) * expectedCount W ℓ ≤ ((W ∩ sol φ).card : ℝ) ∧
      ((W ∩ sol φ).card : ℝ) ≤ (3 / 2 : ℝ) * expectedCount W ℓ) ∧
  (expectedCount W ℓ ≤ (Real.log (n : ℝ)) ^ (5 : ℕ) →
    ((W ∩ sol φ).card : ℝ) ≤ 2 * (Real.log (n : ℝ)) ^ (5 : ℕ))

/-- Definitional unfolding of `SatisfiesSetConc`. -/
lemma satisfiesSetConc_def {n : ℕ} (φ : BooleanCircuit.Formula (Fin n)) (ℓ : ℕ)
    (W : Finset (Fin n → Bool)) :
    SatisfiesSetConc φ ℓ W =
      ((expectedCount W ℓ < ((n : ℝ) ^ ((Real.log (n : ℝ)) ^ (4 : ℕ)))⁻¹ →
        (W ∩ sol φ).card = 0) ∧
      ((Real.log (n : ℝ)) ^ (5 : ℕ) ≤ expectedCount W ℓ →
        (1 / 2 : ℝ) * expectedCount W ℓ ≤ ((W ∩ sol φ).card : ℝ) ∧
          ((W ∩ sol φ).card : ℝ) ≤ (3 / 2 : ℝ) * expectedCount W ℓ) ∧
      (expectedCount W ℓ ≤ (Real.log (n : ℝ)) ^ (5 : ℕ) →
        ((W ∩ sol φ).card : ℝ) ≤ 2 * (Real.log (n : ℝ)) ^ (5 : ℕ))) := by rfl

/-- Tracewise concentration property for a deterministic semi-oblivious
counter `D` on formula $\varphi$ at level $\ell$: at every step $i < q$ and on every trace `tr` in
the support of `D.runTracePrefix φ i`, both $U_i$ and every atom $U_i \cap A \in \mathsf{At}(U_i)$
satisfy `SatisfiesSetConc φ ℓ`. -/
def DetSemiObliviousCounter.SatisfiesTraceConc {n q : ℕ} (D : DetSemiObliviousCounter n q)
    (ℓ : ℕ) (φ : BooleanCircuit.Formula (Fin n)) : Prop :=
  ∀ (i : Fin q) (tr : StepTrace n i.val),
    D.runTracePrefix φ i.val (Nat.le_of_lt i.isLt) tr ≠ 0 →
      SatisfiesSetConc φ ℓ (D.stepUnseenSet i tr) ∧
        ∀ b : Fin i.val → Bool, SatisfiesSetConc φ ℓ (D.stepUnseenSet i tr ∩ atom tr.1 b)

/-- Definitional unfolding of `DetSemiObliviousCounter.SatisfiesTraceConc`. -/
lemma DetSemiObliviousCounter.satisfiesTraceConc_def {n q : ℕ} (D : DetSemiObliviousCounter n q)
    (ℓ : ℕ) (φ : BooleanCircuit.Formula (Fin n)) :
    D.SatisfiesTraceConc ℓ φ =
      ∀ (i : Fin q) (tr : StepTrace n i.val),
        D.runTracePrefix φ i.val (Nat.le_of_lt i.isLt) tr ≠ 0 →
          SatisfiesSetConc φ ℓ (D.stepUnseenSet i tr) ∧
            ∀ b : Fin i.val → Bool,
              SatisfiesSetConc φ ℓ (D.stepUnseenSet i tr ∩ atom tr.1 b) := by rfl

end ConcentrationInterface

end Papers.arxiv_2306_10281

end
