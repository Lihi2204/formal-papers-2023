module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laszlo E. Szabo, Marton Gomori, Zalan
   Gyenis, "Questionable and Unquestionable in Quantum Mechanics", arXiv:2309.01928 (v3),
   https://arxiv.org/abs/2309.01928v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.ContinuousOn
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Core Definitions for the General Operational Schema and State Space (`arXiv:2309.01928v3`)

This module formalizes the foundational mathematical objects of Sections 2, 3, 3.1, 4, and 5 of
László E. Szabó, Márton Gömöri, and Zalán Gyenis, *Questionable and Unquestionable in Quantum
Mechanics* (`arXiv:2309.01928v3`):

1. **Operational setups** (`OperationalSetup`) and outcome/conjunction index sets (`OutcomeIdx`,
   `totalOutcomes`, `possibleMeas`, `maxConjSet`, `conjMeasOf`, `possibleOutcomeConj`,
   `impossibleOutcomeConj`, `conflictConj`, `fiberOutcomeConj`, `ChoiceIdx`).
2. **Event algebras $\mathcal{A}$ and $\mathcal{A}'$**: `Atom`, `Event`, `ExtendedAtom`,
   `ExtendedEvent`, `liftEvent`, `hiddenEvent`, `conjHiddenEvent`, generator events, and relative
   frequency functions `RelFreqFunc` and `ExtendedRelFreqFunc` backed by `Convexity.StdSimplex`.
3. **Operational axioms and state space**: `SatisfiesE1`, `SatisfiesE2`, `StateIdx`, `StateVec`,
   `stateOfFreq`, `SatisfiesE3With`, `SubconjMono`, `lPolytope`, `phiPolytope`, `IsBinaryVec`,
   `binaryVertices`, `binaryVertexOfChoice`, `vertexHullPolytope`, `OutcomeLabeling`, and
   `OneParamGroup`.

## Source correspondence

* Section 2 (`\label{eq:jeloles-I^M}`, `\label{eq:nem-a}`–`\label{eq:1d}`):
  `OperationalSetup`, `OutcomeIdx`, `totalOutcomes`, `possibleMeas`, `Atom`, `Event`,
  `RelFreqFunc`, `SatisfiesE1`, `SatisfiesE2`, `OutcomeLabeling`.
* Section 3:
  `maxConjSet`, `conjMeasOf`, `possibleOutcomeConj`, `impossibleOutcomeConj`, `conflictConj`,
  `fiberOutcomeConj`, `StateIdx`, `StateVec`, `stateOfFreq`, `SatisfiesE3With`.
* Section 3.1 (`\label{sec:The-State-Space-polytope}`, `\label{eq:elso=000020ineq-1}`–
  `\label{eq:utolso+-1}`): `SubconjMono`, `lPolytope`, `phiPolytope`, `IsBinaryVec`,
  `binaryVertices`, `binaryVertexOfChoice`, `vertexHullPolytope`.
* Section 4 (`(E4)`): `OneParamGroup`.
* Section 5, Case 3: `ExtendedAtom`, `ExtendedEvent`,
  `ExtendedRelFreqFunc`, `liftEvent`, `hiddenEvent`, `conjHiddenEvent`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_01928

/-- An operational measurement-outcome setup consisting of `numMeas` measurements ($N$), where the
$r$-th measurement has `numOutcomes r` possible outcomes ($m_r \ge 1$), together with a family
`impossibleMeas` ($\mathfrak{I}$) of impossible conjunctions of two or more measurements closed
under supersets. -/
@[ext]
structure OperationalSetup where
  /-- The number $N$ of measurements in the setup. -/
  numMeas : ℕ
  /-- The number $m_r$ of outcomes of the $r$-th measurement. -/
  numOutcomes : Fin numMeas → ℕ
  /-- Every measurement has at least one outcome ($m_r \ge 1$). -/
  numOutcomes_pos : ∀ r, 0 < numOutcomes r
  /-- The family $\mathfrak{I}$ of impossible measurement conjunctions. -/
  impossibleMeas : Finset (Finset (Fin numMeas))
  /-- Every impossible measurement conjunction has cardinality at least $2$. -/
  impossibleMeas_card : ∀ P ∈ impossibleMeas, 2 ≤ P.card
  /-- Any superset of an impossible measurement conjunction is also impossible. -/
  impossibleMeas_upward :
    ∀ P ∈ impossibleMeas, ∀ Q : Finset (Fin numMeas), P ⊆ Q → Q ∈ impossibleMeas

section ProbHelpers

/-- Constructs a standard simplex point (classical finite probability distribution) from a
nonnegative real-valued function on a finite type summing to $1$. -/
noncomputable def simplexOfFun {α : Type*} [Fintype α] (f : α → ℝ) (hf₀ : ∀ a, 0 ≤ f a)
    (hf₁ : ∑ a : α, f a = 1) : Convexity.StdSimplex ℝ α where
  weights := Finsupp.equivFunOnFinite.symm f
  nonneg a := by simpa using hf₀ a
  total := by simpa [Finsupp.sum_fintype] using hf₁

@[simp, grind =]
lemma simplexOfFun_weights {α : Type*} [Fintype α] (f : α → ℝ) (hf₀ : ∀ a, 0 ≤ f a)
    (hf₁ : ∑ a : α, f a = 1) (a : α) :
    (simplexOfFun f hf₀ hf₁).weights a = f a := by
  simp [simplexOfFun]

/-- The probability (relative frequency) $p(E) = \sum_{a \in E} p(a)$ of a finite event $E$ under
a distribution $p \in \mathrm{StdSimplex}(\mathbb{R}, \alpha)$. -/
def eventProb {α : Type*} (p : Convexity.StdSimplex ℝ α) (E : Finset α) : ℝ :=
  ∑ a ∈ E, p.weights a

lemma eventProb_def {α : Type*} (p : Convexity.StdSimplex ℝ α) (E : Finset α) :
    eventProb p E = ∑ a ∈ E, p.weights a := rfl

@[simp]
lemma eventProb_empty {α : Type*} (p : Convexity.StdSimplex ℝ α) :
    eventProb p ∅ = 0 := by
  simp [eventProb]

@[simp]
lemma eventProb_univ {α : Type*} [Fintype α] (p : Convexity.StdSimplex ℝ α) :
    eventProb p Finset.univ = 1 :=
  p.total_of_fintype

@[simp]
lemma eventProb_singleton {α : Type*} (p : Convexity.StdSimplex ℝ α) (a : α) :
    eventProb p {a} = p.weights a := by
  simp [eventProb]

/-- Event probabilities under a standard simplex distribution are nonnegative. -/
lemma eventProb_nonneg {α : Type*} (p : Convexity.StdSimplex ℝ α) (E : Finset α) :
    0 ≤ eventProb p E :=
  Finset.sum_nonneg (fun a _ ↦ p.weights_nonneg a)

/-- Event probability is monotone with respect to event inclusion. -/
lemma eventProb_mono {α : Type*} (p : Convexity.StdSimplex ℝ α) {E₁ E₂ : Finset α}
    (h : E₁ ⊆ E₂) : eventProb p E₁ ≤ eventProb p E₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun a _ _ ↦ p.weights_nonneg a)

/-- Every event has probability at most $1$. -/
lemma eventProb_le_one {α : Type*} [Finite α] (p : Convexity.StdSimplex ℝ α) (E : Finset α) :
    eventProb p E ≤ 1 := by
  have := Fintype.ofFinite α
  exact (eventProb_mono p (Finset.subset_univ E)).trans_eq (eventProb_univ p)

/-- Additivity of event probability on disjoint events. -/
lemma eventProb_union_of_disjoint {α : Type*} [DecidableEq α] (p : Convexity.StdSimplex ℝ α)
    {E₁ E₂ : Finset α} (h : Disjoint E₁ E₂) :
    eventProb p (E₁ ∪ E₂) = eventProb p E₁ + eventProb p E₂ :=
  Finset.sum_union h

/-- The conditional probability (conditional relative frequency)
$p(A \mid B) = p(A \cap B) / p(B)$ of event $A$ given event $B$. -/
noncomputable def condEventProb {α : Type*} [DecidableEq α] (p : Convexity.StdSimplex ℝ α)
    (A B : Finset α) : ℝ :=
  eventProb p (A ∩ B) / eventProb p B

lemma condEventProb_def {α : Type*} [DecidableEq α] (p : Convexity.StdSimplex ℝ α)
    (A B : Finset α) :
    condEventProb p A B = eventProb p (A ∩ B) / eventProb p B := rfl

end ProbHelpers

namespace OperationalSetup

/-- The index set $I^M = \{ (r, i) \mid 0 \le r < N,\, 0 \le i < m_r \}$ of all individual
measurement outcomes. -/
abbrev OutcomeIdx (S : OperationalSetup) : Type :=
  Σ r : Fin S.numMeas, Fin (S.numOutcomes r)

/-- A deterministic outcome choice function selecting one outcome $c(r) \in \{0, \ldots, m_r - 1\}$
for each measurement $r$. -/
abbrev ChoiceIdx (S : OperationalSetup) : Type :=
  (r : Fin S.numMeas) → Fin (S.numOutcomes r)

instance instNonemptyChoiceIdx (S : OperationalSetup) : Nonempty S.ChoiceIdx :=
  ⟨fun r ↦ ⟨0, S.numOutcomes_pos r⟩⟩

/-- The total number $M = \sum_{r} m_r$ of individual measurement outcomes across all
measurements. -/
def totalOutcomes (S : OperationalSetup) : ℕ :=
  ∑ r : Fin S.numMeas, S.numOutcomes r

lemma totalOutcomes_def (S : OperationalSetup) :
    S.totalOutcomes = ∑ r : Fin S.numMeas, S.numOutcomes r := rfl

lemma card_outcomeIdx (S : OperationalSetup) :
    Fintype.card S.OutcomeIdx = S.totalOutcomes := by
  simp [totalOutcomes]

/-- The family $\mathfrak{P}$ of possible measurement conjunctions of cardinality at least $2$. -/
def possibleMeas (S : OperationalSetup) : Finset (Finset (Fin S.numMeas)) :=
  Finset.univ.filter (fun P ↦ 2 ≤ P.card ∧ P ∉ S.impossibleMeas)

lemma possibleMeas_def (S : OperationalSetup) :
    S.possibleMeas = Finset.univ.filter (fun P ↦ 2 ≤ P.card ∧ P ∉ S.impossibleMeas) := rfl

@[simp, grind =]
lemma mem_possibleMeas {S : OperationalSetup} {P : Finset (Fin S.numMeas)} :
    P ∈ S.possibleMeas ↔ 2 ≤ P.card ∧ P ∉ S.impossibleMeas := by
  simp [possibleMeas]

/-- The family $S_{\max}^M$ of all subsets of $I^M$ of cardinality at least $2$. -/
def maxConjSet (S : OperationalSetup) : Finset (Finset S.OutcomeIdx) :=
  Finset.univ.filter (fun s ↦ 2 ≤ s.card)

@[simp, grind =]
lemma mem_maxConjSet {S : OperationalSetup} {s : Finset S.OutcomeIdx} :
    s ∈ S.maxConjSet ↔ 2 ≤ s.card := by
  simp [maxConjSet]

/-- The set of measurements involved in a finite set $s \subseteq I^M$ of outcomes, obtained by
projecting onto the first component. -/
def conjMeasOf (S : OperationalSetup) (s : Finset S.OutcomeIdx) : Finset (Fin S.numMeas) :=
  s.image Sigma.fst

lemma conjMeasOf_def (S : OperationalSetup) (s : Finset S.OutcomeIdx) :
    S.conjMeasOf s = s.image Sigma.fst := rfl

@[simp, grind =]
lemma mem_conjMeasOf {S : OperationalSetup} {s : Finset S.OutcomeIdx} {r : Fin S.numMeas} :
    r ∈ S.conjMeasOf s ↔ ∃ x ∈ s, x.1 = r := by
  simp [conjMeasOf]

/-- Projecting outcome conjunctions to their underlying measurement sets is monotone with respect
to inclusion. -/
lemma conjMeasOf_mono {S : OperationalSetup} {s s' : Finset S.OutcomeIdx} (h : s' ⊆ s) :
    S.conjMeasOf s' ⊆ S.conjMeasOf s :=
  Finset.image_subset_image h

/-- The family $S \subseteq S_{\max}^M$ of outcome conjunctions of cardinality at least $2$ whose
underlying measurement set is not in $\mathfrak{I}$. -/
def possibleOutcomeConj (S : OperationalSetup) : Finset (Finset S.OutcomeIdx) :=
  S.maxConjSet.filter (fun s ↦ S.conjMeasOf s ∉ S.impossibleMeas)

@[simp, grind =]
lemma mem_possibleOutcomeConj {S : OperationalSetup} {s : Finset S.OutcomeIdx} :
    s ∈ S.possibleOutcomeConj ↔ 2 ≤ s.card ∧ S.conjMeasOf s ∉ S.impossibleMeas := by
  simp [possibleOutcomeConj]

/-- The family $S_{\mathfrak{I}} \subseteq S_{\max}^M$ of outcome conjunctions of cardinality at
least $2$ whose underlying measurement set belongs to $\mathfrak{I}$. -/
def impossibleOutcomeConj (S : OperationalSetup) : Finset (Finset S.OutcomeIdx) :=
  S.maxConjSet.filter (fun s ↦ S.conjMeasOf s ∈ S.impossibleMeas)

@[simp, grind =]
lemma mem_impossibleOutcomeConj {S : OperationalSetup} {s : Finset S.OutcomeIdx} :
    s ∈ S.impossibleOutcomeConj ↔ 2 ≤ s.card ∧ S.conjMeasOf s ∈ S.impossibleMeas := by
  simp [impossibleOutcomeConj]

/-- The possible and impossible outcome conjunctions of cardinality at least $2$ partition
$S_{\max}^M$. -/
lemma possibleOutcomeConj_union_impossibleOutcomeConj (S : OperationalSetup) :
    S.possibleOutcomeConj ∪ S.impossibleOutcomeConj = S.maxConjSet := by
  ext s
  simp only [Finset.mem_union, mem_possibleOutcomeConj, mem_impossibleOutcomeConj, mem_maxConjSet]
  tauto

/-- The possible and impossible outcome conjunction families $S$ and $S_{\mathfrak{I}}$ are
disjoint. -/
lemma disjoint_possibleOutcomeConj_impossibleOutcomeConj (S : OperationalSetup) :
    Disjoint S.possibleOutcomeConj S.impossibleOutcomeConj := by
  rw [Finset.disjoint_left]
  intro s hs himp
  exact (mem_possibleOutcomeConj.1 hs).2 (mem_impossibleOutcomeConj.1 himp).2

/-- Downward closure of $S$: any subset $s' \subseteq s$ of a possible outcome conjunction $s \in S$
with $|s'| \ge 2$ also belongs to $S$. -/
lemma subconj_mem_possibleOutcomeConj {S : OperationalSetup} {s s' : Finset S.OutcomeIdx}
    (hs : s ∈ S.possibleOutcomeConj) (hsub : s' ⊆ s) (hcard : 2 ≤ s'.card) :
    s' ∈ S.possibleOutcomeConj := by
  rw [mem_possibleOutcomeConj] at hs ⊢
  exact ⟨hcard, fun himp ↦ hs.2 <|
    S.impossibleMeas_upward (S.conjMeasOf s') himp (S.conjMeasOf s) (S.conjMeasOf_mono hsub)⟩

/-- The subset $S_0 \subseteq S$ of conflicting possible outcome conjunctions containing two
distinct outcomes of the same measurement. -/
def conflictConj (S : OperationalSetup) : Finset (Finset S.OutcomeIdx) :=
  S.possibleOutcomeConj.filter (fun s ↦ ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x.1 = y.1)

@[simp, grind =]
lemma mem_conflictConj {S : OperationalSetup} {s : Finset S.OutcomeIdx} :
    s ∈ S.conflictConj ↔ s ∈ S.possibleOutcomeConj ∧ ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x.1 = y.1 := by
  simp [conflictConj]

/-- The fiber of non-conflicting possible outcome conjunctions $s \in S \setminus S_0$ whose
underlying measurement set is $P$. -/
def fiberOutcomeConj (S : OperationalSetup) (P : Finset (Fin S.numMeas)) :
    Finset (Finset S.OutcomeIdx) :=
  (S.possibleOutcomeConj \ S.conflictConj).filter (fun s ↦ S.conjMeasOf s = P)

@[simp, grind =]
lemma mem_fiberOutcomeConj {S : OperationalSetup} {P : Finset (Fin S.numMeas)}
    {s : Finset S.OutcomeIdx} :
    s ∈ S.fiberOutcomeConj P ↔
      s ∈ S.possibleOutcomeConj ∧ s ∉ S.conflictConj ∧ S.conjMeasOf s = P := by
  simp [fiberOutcomeConj, and_assoc]

/-- An atomic truth assignment $\Delta_{\vec{\varepsilon}, \vec{\eta}}$ on the generators
$\{X_i^r\}_{(r, i) \in I^M} \cup \{a_r\}_{1 \le r \le N}$ of the event algebra $\mathcal{A}$. -/
abbrev Atom (S : OperationalSetup) : Type :=
  (S.OutcomeIdx → Bool) × (Fin S.numMeas → Bool)

/-- An event in the finite Boolean algebra $\mathcal{A}$, represented as a finite set of atoms. -/
abbrev Event (S : OperationalSetup) : Type :=
  Finset S.Atom

/-- The event $a_r \in \mathcal{A}$ that the $r$-th measurement is performed. -/
def measEvent (S : OperationalSetup) (r : Fin S.numMeas) : S.Event :=
  Finset.univ.filter (fun a ↦ a.2 r = true)

@[simp, grind =]
lemma mem_measEvent {S : OperationalSetup} {r : Fin S.numMeas} {a : S.Atom} :
    a ∈ S.measEvent r ↔ a.2 r = true := by
  simp [measEvent]

/-- The event $X_i^r \in \mathcal{A}$ that outcome $x = (r, i)$ occurs. -/
def outcomeEvent (S : OperationalSetup) (x : S.OutcomeIdx) : S.Event :=
  Finset.univ.filter (fun a ↦ a.1 x = true)

@[simp, grind =]
lemma mem_outcomeEvent {S : OperationalSetup} {x : S.OutcomeIdx} {a : S.Atom} :
    a ∈ S.outcomeEvent x ↔ a.1 x = true := by
  simp [outcomeEvent]

/-- The conjunction event $\bigwedge_{r \in P} a_r \in \mathcal{A}$ that all measurements in $P$
are performed simultaneously. -/
def conjMeasEvent (S : OperationalSetup) (P : Finset (Fin S.numMeas)) : S.Event :=
  Finset.univ.filter (fun a ↦ ∀ r ∈ P, a.2 r = true)

@[simp, grind =]
lemma mem_conjMeasEvent {S : OperationalSetup} {P : Finset (Fin S.numMeas)} {a : S.Atom} :
    a ∈ S.conjMeasEvent P ↔ ∀ r ∈ P, a.2 r = true := by
  simp [conjMeasEvent]

@[simp]
lemma conjMeasEvent_singleton (S : OperationalSetup) (r : Fin S.numMeas) :
    S.conjMeasEvent {r} = S.measEvent r := by
  ext a; simp

/-- The conjunction event $\bigwedge_{x \in s} X_x \in \mathcal{A}$ that all outcomes in $s$ occur
simultaneously. -/
def conjOutcomeEvent (S : OperationalSetup) (s : Finset S.OutcomeIdx) : S.Event :=
  Finset.univ.filter (fun a ↦ ∀ x ∈ s, a.1 x = true)

lemma conjOutcomeEvent_def (S : OperationalSetup) (s : Finset S.OutcomeIdx) :
    S.conjOutcomeEvent s = Finset.univ.filter (fun a ↦ ∀ x ∈ s, a.1 x = true) := rfl

@[simp, grind =]
lemma mem_conjOutcomeEvent {S : OperationalSetup} {s : Finset S.OutcomeIdx} {a : S.Atom} :
    a ∈ S.conjOutcomeEvent s ↔ ∀ x ∈ s, a.1 x = true := by
  simp [conjOutcomeEvent]

@[simp]
lemma conjOutcomeEvent_singleton (S : OperationalSetup) (x : S.OutcomeIdx) :
    S.conjOutcomeEvent {x} = S.outcomeEvent x := by
  ext a; simp

/-- Larger outcome conjunctions yield smaller conjunction events: if $s' \subseteq s$, then
$\bigwedge_{x \in s} X_x \subseteq \bigwedge_{x \in s'} X_x$. -/
lemma conjOutcomeEvent_anti {S : OperationalSetup} {s s' : Finset S.OutcomeIdx} (h : s' ⊆ s) :
    S.conjOutcomeEvent s ⊆ S.conjOutcomeEvent s' := by
  intro a ha
  rw [mem_conjOutcomeEvent] at ha ⊢
  exact fun x hx ↦ ha x (h hx)

/-- The singleton event $\{\Delta_{\vec{\varepsilon}, \vec{\eta}}\} \in \mathcal{A}$ corresponding
to a single atom $(\varepsilon, \eta)$. -/
def atomEvent (S : OperationalSetup) (ε : S.OutcomeIdx → Bool) (η : Fin S.numMeas → Bool) :
    S.Event :=
  {(ε, η)}

@[simp, grind =]
lemma mem_atomEvent {S : OperationalSetup} {ε : S.OutcomeIdx → Bool} {η : Fin S.numMeas → Bool}
    {a : S.Atom} :
    a ∈ S.atomEvent ε η ↔ a = (ε, η) := by
  simp [atomEvent]

/-- An atomic truth assignment of the extended free Boolean algebra $\mathcal{A}'$ generated by
$G' = \{a_r\}_{1 \le r \le N} \cup \{X_i^r\}_{(r, i) \in I^M} \cup \{\#X_j^s\}_{(s, j) \in I^M}$
(Section 5, Case 3, equation `\label{eq:generator-1}`). -/
abbrev ExtendedAtom (S : OperationalSetup) : Type :=
  S.Atom × (S.OutcomeIdx → Bool)

/-- An event in the extended Boolean event algebra $\mathcal{A}'$, represented as a finite set of
extended atoms. -/
abbrev ExtendedEvent (S : OperationalSetup) : Type :=
  Finset S.ExtendedAtom

/-- The canonical embedding $\mathcal{A} \hookrightarrow \mathcal{A}'$ lifting an event
$E \in \mathcal{A}$ to the extended algebra $\mathcal{A}'$. -/
def liftEvent (S : OperationalSetup) (E : S.Event) : S.ExtendedEvent :=
  Finset.univ.filter (fun a ↦ a.1 ∈ E)

@[simp, grind =]
lemma mem_liftEvent {S : OperationalSetup} {E : S.Event} {a : S.ExtendedAtom} :
    a ∈ S.liftEvent E ↔ a.1 ∈ E := by
  simp [liftEvent]

@[simp]
lemma liftEvent_inter (S : OperationalSetup) (E₁ E₂ : S.Event) :
    S.liftEvent (E₁ ∩ E₂) = S.liftEvent E₁ ∩ S.liftEvent E₂ := by
  ext a; simp

/-- The event $\#X_i^r \in \mathcal{A}'$ that the element of reality corresponding to outcome
$x = (r, i) \in I^M$ is present in a run of the experiment (Section 5, Case 3). -/
def hiddenEvent (S : OperationalSetup) (x : S.OutcomeIdx) : S.ExtendedEvent :=
  Finset.univ.filter (fun a ↦ a.2 x = true)

lemma hiddenEvent_def (S : OperationalSetup) (x : S.OutcomeIdx) :
    S.hiddenEvent x = Finset.univ.filter (fun a ↦ a.2 x = true) := rfl

@[simp, grind =]
lemma mem_hiddenEvent {S : OperationalSetup} {x : S.OutcomeIdx} {a : S.ExtendedAtom} :
    a ∈ S.hiddenEvent x ↔ a.2 x = true := by
  simp [hiddenEvent]

/-- The conjunction event $\bigwedge_{x \in s} \#X_x \in \mathcal{A}'$ that all elements of reality
in $s \subseteq I^M$ are simultaneously present (Section 5, Case 3). -/
def conjHiddenEvent (S : OperationalSetup) (s : Finset S.OutcomeIdx) : S.ExtendedEvent :=
  Finset.univ.filter (fun a ↦ ∀ x ∈ s, a.2 x = true)

lemma conjHiddenEvent_def (S : OperationalSetup) (s : Finset S.OutcomeIdx) :
    S.conjHiddenEvent s = Finset.univ.filter (fun a ↦ ∀ x ∈ s, a.2 x = true) := rfl

@[simp, grind =]
lemma mem_conjHiddenEvent {S : OperationalSetup} {s : Finset S.OutcomeIdx}
    {a : S.ExtendedAtom} :
    a ∈ S.conjHiddenEvent s ↔ ∀ x ∈ s, a.2 x = true := by
  simp [conjHiddenEvent]

/-- A classical relative frequency function $p$ on the finite Boolean event algebra $\mathcal{A}$,
represented as a point in the canonical standard simplex `Convexity.StdSimplex ℝ S.Atom`. -/
abbrev RelFreqFunc (S : OperationalSetup) : Type :=
  Convexity.StdSimplex ℝ S.Atom

/-- A classical relative frequency function $p'$ on the extended Boolean algebra $\mathcal{A}'$,
represented as a point in `Convexity.StdSimplex ℝ S.ExtendedAtom` (Section 5, Case 3). -/
abbrev ExtendedRelFreqFunc (S : OperationalSetup) : Type :=
  Convexity.StdSimplex ℝ S.ExtendedAtom

/-- Operational condition (E1) on a relative frequency function $p$: impossible measurement
conjunctions $P \in \mathfrak{I}$ have zero probability, possible measurement conjunctions
$P \in \mathfrak{P}$ have strictly positive probability, and every single measurement $a_r$ has
strictly positive probability. -/
def SatisfiesE1 {S : OperationalSetup} (p : S.RelFreqFunc) : Prop :=
  (∀ P ∈ S.impossibleMeas, eventProb p (S.conjMeasEvent P) = 0) ∧
  (∀ P ∈ S.possibleMeas, 0 < eventProb p (S.conjMeasEvent P)) ∧
  (∀ r : Fin S.numMeas, 0 < eventProb p (S.measEvent r))

lemma SatisfiesE1_def {S : OperationalSetup} (p : S.RelFreqFunc) :
    S.SatisfiesE1 p ↔
      (∀ P ∈ S.impossibleMeas, eventProb p (S.conjMeasEvent P) = 0) ∧
      (∀ P ∈ S.possibleMeas, 0 < eventProb p (S.conjMeasEvent P)) ∧
      (∀ r : Fin S.numMeas, 0 < eventProb p (S.measEvent r)) := Iff.rfl

/-- Operational condition (E2) on a relative frequency function $p$:
1. $p(a_r \wedge X_i^r) = p(X_i^r)$ for every outcome $x = (r, i)$;
2. distinct outcomes of the same measurement have zero joint probability;
3. the conditional outcome probabilities for each single measurement sum to $1$;
4. the conditional joint outcome probabilities over each possible measurement conjunction
   $P \in \mathfrak{P}$ sum to $1$. -/
def SatisfiesE2 {S : OperationalSetup} (p : S.RelFreqFunc) : Prop :=
  (∀ x : S.OutcomeIdx,
    eventProb p (S.measEvent x.1 ∩ S.outcomeEvent x) = eventProb p (S.outcomeEvent x)) ∧
  (∀ x y : S.OutcomeIdx, x.1 = y.1 → x ≠ y →
    eventProb p (S.outcomeEvent x ∩ S.outcomeEvent y) = 0) ∧
  (∀ r : Fin S.numMeas,
    ∑ i : Fin (S.numOutcomes r), condEventProb p (S.outcomeEvent ⟨r, i⟩) (S.measEvent r) = 1) ∧
  (∀ P ∈ S.possibleMeas,
    ∑ s ∈ S.fiberOutcomeConj P, condEventProb p (S.conjOutcomeEvent s) (S.conjMeasEvent P) = 1)

lemma SatisfiesE2_def {S : OperationalSetup} (p : S.RelFreqFunc) :
    S.SatisfiesE2 p ↔
      (∀ x : S.OutcomeIdx,
        eventProb p (S.measEvent x.1 ∩ S.outcomeEvent x) = eventProb p (S.outcomeEvent x)) ∧
      (∀ x y : S.OutcomeIdx, x.1 = y.1 → x ≠ y →
        eventProb p (S.outcomeEvent x ∩ S.outcomeEvent y) = 0) ∧
      (∀ r : Fin S.numMeas,
        ∑ i : Fin (S.numOutcomes r),
          condEventProb p (S.outcomeEvent ⟨r, i⟩) (S.measEvent r) = 1) ∧
      (∀ P ∈ S.possibleMeas,
        ∑ s ∈ S.fiberOutcomeConj P,
          condEventProb p (S.conjOutcomeEvent s) (S.conjMeasEvent P) = 1) := Iff.rfl

/-- Under `SatisfiesE2`, two outcomes $x, y \in I^M$ of the same measurement with distinct outcome
indices have zero joint probability. -/
lemma SatisfiesE2.prob_outcomeEvent_inter_eq_zero_of_val_ne {S : OperationalSetup}
    {p : S.RelFreqFunc} (hE2 : S.SatisfiesE2 p) {x y : S.OutcomeIdx}
    (hr : x.1 = y.1) (hi : (x.2 : ℕ) ≠ (y.2 : ℕ)) :
    eventProb p (S.outcomeEvent x ∩ S.outcomeEvent y) = 0 :=
  hE2.2.1 x y hr (fun hxy ↦ hi (by rw [hxy]))

/-- Under `SatisfiesE2`, two distinct outcomes $i \ne j$ of measurement $r$ have zero joint
probability. -/
lemma SatisfiesE2.prob_outcomeEvent_mk_inter_eq_zero {S : OperationalSetup}
    {p : S.RelFreqFunc} (hE2 : S.SatisfiesE2 p) (r : Fin S.numMeas)
    {i j : Fin (S.numOutcomes r)} (hij : i ≠ j) :
    eventProb p (S.outcomeEvent ⟨r, i⟩ ∩ S.outcomeEvent ⟨r, j⟩) = 0 :=
  hE2.2.1 ⟨r, i⟩ ⟨r, j⟩ rfl (fun h ↦ hij (eq_of_heq (Sigma.mk.inj_iff.1 h).2))

/-- The coordinate index type $I^M \sqcup S$ of the state space $\mathbb{R}^{M + |S|}$. -/
abbrev StateIdx (S : OperationalSetup) : Type :=
  S.OutcomeIdx ⊕ S.possibleOutcomeConj

/-- A vector in the state space $\mathbb{R}^{M + |S|}$. -/
abbrev StateVec (S : OperationalSetup) : Type :=
  S.StateIdx → ℝ

/-- The state vector $\vec{Z} \in \mathbb{R}^{M + |S|}$ induced by a relative frequency function
$p$, with single-outcome coordinates $Z_i^r = p(X_i^r \mid a_r)$ and conjunction coordinates
$Z_s = p(\bigwedge_{x \in s} X_x \mid \bigwedge_{r \in \mathrm{meas}(s)} a_r)$ for $s \in S$. -/
noncomputable def stateOfFreq {S : OperationalSetup} (p : S.RelFreqFunc) : S.StateVec
  | Sum.inl x => condEventProb p (S.outcomeEvent x) (S.measEvent x.1)
  | Sum.inr s => condEventProb p (S.conjOutcomeEvent s.1) (S.conjMeasEvent (S.conjMeasOf s.1))

@[simp, grind =]
lemma stateOfFreq_inl {S : OperationalSetup} (p : S.RelFreqFunc) (x : S.OutcomeIdx) :
    S.stateOfFreq p (Sum.inl x) = condEventProb p (S.outcomeEvent x) (S.measEvent x.1) := rfl

@[simp, grind =]
lemma stateOfFreq_inr {S : OperationalSetup} (p : S.RelFreqFunc) (s : S.possibleOutcomeConj) :
    S.stateOfFreq p (Sum.inr s) =
      condEventProb p (S.conjOutcomeEvent s.1) (S.conjMeasEvent (S.conjMeasOf s.1)) := rfl

/-- Operational condition (E3) relating a relative frequency function $p$ to a state vector
$\vec{Z} \in \mathbb{R}^{M + |S|}$. -/
def SatisfiesE3With {S : OperationalSetup} (p : S.RelFreqFunc) (Z : S.StateVec) : Prop :=
  (∀ x : S.OutcomeIdx,
    eventProb p (S.outcomeEvent x) = Z (Sum.inl x) * eventProb p (S.measEvent x.1)) ∧
  (∀ s : S.possibleOutcomeConj,
    eventProb p (S.conjOutcomeEvent s.1) =
      Z (Sum.inr s) * eventProb p (S.conjMeasEvent (S.conjMeasOf s.1))) ∧
  (∀ s ∈ S.impossibleOutcomeConj, eventProb p (S.conjOutcomeEvent s) = 0)

lemma SatisfiesE3With_def {S : OperationalSetup} (p : S.RelFreqFunc) (Z : S.StateVec) :
    S.SatisfiesE3With p Z ↔
      (∀ x : S.OutcomeIdx,
        eventProb p (S.outcomeEvent x) = Z (Sum.inl x) * eventProb p (S.measEvent x.1)) ∧
      (∀ s : S.possibleOutcomeConj,
        eventProb p (S.conjOutcomeEvent s.1) =
          Z (Sum.inr s) * eventProb p (S.conjMeasEvent (S.conjMeasOf s.1))) ∧
      (∀ s ∈ S.impossibleOutcomeConj, eventProb p (S.conjOutcomeEvent s) = 0) := Iff.rfl

/-- Sub-conjunction monotonicity of a vector $f \in \mathbb{R}^{M + |S|}$: every $2$-element
conjunction coordinate is bounded above by its constituent single-outcome coordinates, and every
$L$-element conjunction coordinate is bounded above by each of its $(L - 1)$-element
sub-conjunction coordinates. -/
def SubconjMono {S : OperationalSetup} (f : S.StateVec) : Prop :=
  (∀ s : S.possibleOutcomeConj, ∀ x ∈ s.1, s.1.card = 2 → f (Sum.inr s) ≤ f (Sum.inl x)) ∧
  (∀ s s' : S.possibleOutcomeConj,
    s'.1 ⊆ s.1 → s'.1.card + 1 = s.1.card → f (Sum.inr s) ≤ f (Sum.inr s'))

lemma SubconjMono_def {S : OperationalSetup} (f : S.StateVec) :
    S.SubconjMono f ↔
      (∀ s : S.possibleOutcomeConj, ∀ x ∈ s.1, s.1.card = 2 → f (Sum.inr s) ≤ f (Sum.inl x)) ∧
      (∀ s s' : S.possibleOutcomeConj,
        s'.1 ⊆ s.1 → s'.1.card + 1 = s.1.card → f (Sum.inr s) ≤ f (Sum.inr s')) := Iff.rfl

private lemma subconjMono_le_subconj_aux {S : OperationalSetup} {f : S.StateVec}
    (hf : S.SubconjMono f) :
    ∀ (k : ℕ) {s s' : S.possibleOutcomeConj},
      s'.1 ⊆ s.1 → s.1.card - s'.1.card = k → f (Sum.inr s) ≤ f (Sum.inr s')
  | 0, s, s', hsub, hk => by
    have hcard_le : s'.1.card ≤ s.1.card := Finset.card_le_card hsub
    have heq : s' = s := Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by omega))
    subst heq; exact le_rfl
  | k + 1, s, s', hsub, hk => by
    have hnot : ¬ s.1 ⊆ s'.1 := fun h ↦ by have := Finset.card_le_card h; omega
    obtain ⟨y, hy_s, hy_not_s'⟩ := Finset.not_subset.1 hnot
    let t0 : Finset S.OutcomeIdx := s.1.erase y
    have ht0_sub_s : t0 ⊆ s.1 := Finset.erase_subset y s.1
    have hs'_sub_t0 : s'.1 ⊆ t0 := fun z hz ↦
      Finset.mem_erase.2 ⟨fun hzy ↦ hy_not_s' (hzy ▸ hz), hsub hz⟩
    have ht0_card_add : t0.card + 1 = s.1.card := Finset.card_erase_add_one hy_s
    have hs'_card : 2 ≤ s'.1.card := (mem_possibleOutcomeConj.1 s'.2).1
    have ht0_mem : t0 ∈ S.possibleOutcomeConj := S.subconj_mem_possibleOutcomeConj s.2 ht0_sub_s
      (le_trans hs'_card (Finset.card_le_card hs'_sub_t0))
    exact le_trans (hf.2 s ⟨t0, ht0_mem⟩ ht0_sub_s ht0_card_add)
      (subconjMono_le_subconj_aux hf k hs'_sub_t0 (by change t0.card - s'.1.card = k; omega))

/-- Under `SubconjMono`, inclusion $s' \subseteq s$ between any two possible outcome conjunctions
implies $f(s) \le f(s')$. -/
lemma SubconjMono.le_subconj {S : OperationalSetup} {f : S.StateVec} (hf : S.SubconjMono f)
    {s s' : S.possibleOutcomeConj} (hsub : s'.1 ⊆ s.1) :
    f (Sum.inr s) ≤ f (Sum.inr s') :=
  subconjMono_le_subconj_aux hf (s.1.card - s'.1.card) hsub rfl

/-- Under `SubconjMono`, every conjunction coordinate $f(s)$ ($s \in S$) is bounded above by
$f(x)$ for every individual outcome $x \in s$. -/
lemma SubconjMono.le_single {S : OperationalSetup} {f : S.StateVec} (hf : S.SubconjMono f)
    (s : S.possibleOutcomeConj) {x : S.OutcomeIdx} (hx : x ∈ s.1) :
    f (Sum.inr s) ≤ f (Sum.inl x) := by
  have hs_card : 2 ≤ s.1.card := (mem_possibleOutcomeConj.1 s.2).1
  have herase_card : 0 < (s.1.erase x).card := by
    have := Finset.card_erase_add_one hx; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.1 herase_card
  have hxy : x ≠ y := (Finset.mem_erase.1 hy).1.symm
  have hy_s : y ∈ s.1 := (Finset.mem_erase.1 hy).2
  let p0 : Finset S.OutcomeIdx := {x, y}
  have hp0_sub : p0 ⊆ s.1 := fun z hz ↦ by
    simp only [p0, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hp0_card : p0.card = 2 := Finset.card_pair hxy
  have hp0_mem : p0 ∈ S.possibleOutcomeConj :=
    S.subconj_mem_possibleOutcomeConj s.2 hp0_sub (by omega)
  exact le_trans (hf.le_subconj (s' := ⟨p0, hp0_mem⟩) hp0_sub)
    (hf.1 ⟨p0, hp0_mem⟩ x (by simp [p0]) hp0_card)

/-- The polytope $l(M, S) \subseteq \mathbb{R}^{M + |S|}$ defined by single-outcome bounds
$0 \le f_i^r \le 1$, conjunction nonnegativity $0 \le f_s$, and sub-conjunction monotonicity. -/
def lPolytope (S : OperationalSetup) : Set S.StateVec :=
  { f : S.StateVec |
    (∀ x : S.OutcomeIdx, 0 ≤ f (Sum.inl x) ∧ f (Sum.inl x) ≤ 1) ∧
    (∀ s : S.possibleOutcomeConj, 0 ≤ f (Sum.inr s)) ∧
    S.SubconjMono f }

@[simp, grind =]
lemma mem_lPolytope_iff {S : OperationalSetup} {f : S.StateVec} :
    f ∈ S.lPolytope ↔
      (∀ x : S.OutcomeIdx, 0 ≤ f (Sum.inl x) ∧ f (Sum.inl x) ≤ 1) ∧
      (∀ s : S.possibleOutcomeConj, 0 ≤ f (Sum.inr s)) ∧
      S.SubconjMono f := Iff.rfl

/-- The state polytope $\varphi(M, S) \subseteq l(M, S)$ cut out by single-measurement
normalization, joint-outcome fiber normalization, and vanishing on conflicting conjunctions
$s \in S_0$. -/
def phiPolytope (S : OperationalSetup) : Set S.StateVec :=
  { f : S.StateVec |
    f ∈ S.lPolytope ∧
    (∀ r : Fin S.numMeas, ∑ i : Fin (S.numOutcomes r), f (Sum.inl ⟨r, i⟩) = 1) ∧
    (∀ P ∈ S.possibleMeas,
      ∑ s : S.possibleOutcomeConj with s.1 ∈ S.fiberOutcomeConj P, f (Sum.inr s) = 1) ∧
    (∀ s : S.possibleOutcomeConj, s.1 ∈ S.conflictConj → f (Sum.inr s) = 0) }

@[simp, grind =]
lemma mem_phiPolytope_iff {S : OperationalSetup} {f : S.StateVec} :
    f ∈ S.phiPolytope ↔
      f ∈ S.lPolytope ∧
      (∀ r : Fin S.numMeas, ∑ i : Fin (S.numOutcomes r), f (Sum.inl ⟨r, i⟩) = 1) ∧
      (∀ P ∈ S.possibleMeas,
        ∑ s : S.possibleOutcomeConj with s.1 ∈ S.fiberOutcomeConj P, f (Sum.inr s) = 1) ∧
      (∀ s : S.possibleOutcomeConj, s.1 ∈ S.conflictConj → f (Sum.inr s) = 0) := Iff.rfl

/-- Every vector in $\varphi(M, S)$ belongs to $l(M, S)$. -/
lemma phiPolytope_subset_lPolytope (S : OperationalSetup) :
    S.phiPolytope ⊆ S.lPolytope :=
  fun _ hf ↦ hf.1

/-- A state vector $f \in \mathbb{R}^{M + |S|}$ is binary ($\{0, 1\}$-valued) if every coordinate
equals $0$ or $1$. -/
def IsBinaryVec {S : OperationalSetup} (f : S.StateVec) : Prop :=
  ∀ idx : S.StateIdx, f idx = 0 ∨ f idx = 1

lemma IsBinaryVec_def {S : OperationalSetup} (f : S.StateVec) :
    S.IsBinaryVec f ↔ ∀ idx : S.StateIdx, f idx = 0 ∨ f idx = 1 := Iff.rfl

/-- The set of $\{0, 1\}$-valued vectors in $\varphi(M, S)$. -/
def binaryVertices (S : OperationalSetup) : Set S.StateVec :=
  { w ∈ S.phiPolytope | S.IsBinaryVec w }

@[simp, grind =]
lemma mem_binaryVertices_iff {S : OperationalSetup} {w : S.StateVec} :
    w ∈ S.binaryVertices ↔ w ∈ S.phiPolytope ∧ S.IsBinaryVec w := Iff.rfl

/-- The canonical binary vertex $\vec{w}_c \in \mathbb{R}^{M + |S|}$ associated with a
deterministic choice function $c \in \mathrm{ChoiceIdx}(S)$, setting $w_i^r = 1$ iff $i = c(r)$ and
$w_s = 1$ iff every $x = (r, i) \in s$ satisfies $i = c(r)$. -/
def binaryVertexOfChoice (S : OperationalSetup) (choice : S.ChoiceIdx) : S.StateVec
  | Sum.inl ⟨r, i⟩ => if i = choice r then 1 else 0
  | Sum.inr s => if ∀ x ∈ s.1, x.2 = choice x.1 then 1 else 0

@[simp, grind =]
lemma binaryVertexOfChoice_inl (S : OperationalSetup) (choice : S.ChoiceIdx) (r : Fin S.numMeas)
    (i : Fin (S.numOutcomes r)) :
    S.binaryVertexOfChoice choice (Sum.inl ⟨r, i⟩) = if i = choice r then 1 else 0 := rfl

@[simp, grind =]
lemma binaryVertexOfChoice_inr (S : OperationalSetup) (choice : S.ChoiceIdx)
    (s : S.possibleOutcomeConj) :
    S.binaryVertexOfChoice choice (Sum.inr s) =
      if ∀ x ∈ s.1, x.2 = choice x.1 then 1 else 0 := rfl

/-- The convex hull $\nu^*(M, S) = \mathrm{conv}(\mathrm{binaryVertices}(S))$ of the
$\{0, 1\}$-valued vectors in $\varphi(M, S)$. -/
def vertexHullPolytope (S : OperationalSetup) : Set S.StateVec :=
  convexHull ℝ S.binaryVertices

lemma vertexHullPolytope_def (S : OperationalSetup) :
    S.vertexHullPolytope = convexHull ℝ S.binaryVertices := rfl

@[simp, grind =]
lemma mem_vertexHullPolytope_iff {S : OperationalSetup} {Z : S.StateVec} :
    Z ∈ S.vertexHullPolytope ↔ Z ∈ convexHull ℝ S.binaryVertices := Iff.rfl

/-- An injective real-valued labeling $\alpha_r : X_i^r \mapsto \alpha_i^r \in \mathbb{R}$ of the
outcomes of the $r$-th measurement. -/
@[ext]
structure OutcomeLabeling (S : OperationalSetup) (r : Fin S.numMeas) where
  /-- The real label $\alpha_i^r$ assigned to the $i$-th outcome of measurement $r$. -/
  val : Fin (S.numOutcomes r) → ℝ
  /-- Distinct outcomes of measurement $r$ receive distinct real labels. -/
  injective : Function.Injective val

namespace OutcomeLabeling

/-- The expected value $\sum_{i=1}^{m_r} \alpha_i^r Z_i^r$ of the $r$-th measurement in state
$\vec{Z}$ under the outcome labeling $L$. -/
def expectedVal {S : OperationalSetup} {r : Fin S.numMeas}
    (L : S.OutcomeLabeling r) (Z : S.StateVec) : ℝ :=
  ∑ i : Fin (S.numOutcomes r), L.val i * Z (Sum.inl ⟨r, i⟩)

lemma expectedVal_def {S : OperationalSetup} {r : Fin S.numMeas}
    (L : S.OutcomeLabeling r) (Z : S.StateVec) :
    L.expectedVal Z = ∑ i : Fin (S.numOutcomes r), L.val i * Z (Sum.inl ⟨r, i⟩) := rfl

end OutcomeLabeling

end OperationalSetup

/-- A one-parameter group of continuous bijections $F_t : X \to X$ on a subset $X$ of a
topological space $\alpha$, representing operational dynamics condition **(E4)** (Section 4). -/
@[ext]
structure OneParamGroup {α : Type*} [TopologicalSpace α] (X : Set α) where
  /-- The time-evolution map $(t, x) \mapsto F_t(x)$. -/
  flow : ℝ → α → α
  /-- For each $t \in \mathbb{R}$, $F_t$ maps $X$ into $X$. -/
  mapsTo : ∀ t : ℝ, Set.MapsTo (flow t) X X
  /-- For each $t \in \mathbb{R}$, $F_t$ is injective on $X$. -/
  injOn : ∀ t : ℝ, Set.InjOn (flow t) X
  /-- For each $t \in \mathbb{R}$, $F_t$ maps $X$ onto $X$. -/
  surjOn : ∀ t : ℝ, Set.SurjOn (flow t) X X
  /-- The joint map $(t, x) \mapsto F_t(x)$ is continuous on $\mathbb{R} \times X$. -/
  continuousOn : ContinuousOn (fun p : ℝ × α ↦ flow p.1 p.2) (Set.univ ×ˢ X)
  /-- At $t = 0$, $F_0$ is the identity on $X$. -/
  flow_zero : ∀ x ∈ X, flow 0 x = x
  /-- The group law $F_{t + s} = F_s \circ F_t$ on $X$. -/
  flow_add : ∀ s t : ℝ, ∀ x ∈ X, flow (t + s) x = flow s (flow t x)

namespace OneParamGroup

variable {α : Type*} [TopologicalSpace α] {X : Set α}

/-- Every time-evolution map $F_t$ preserves membership in $X$. -/
theorem flow_mem (F : OneParamGroup X) (t : ℝ) {x : α} (hx : x ∈ X) :
    F.flow t x ∈ X :=
  F.mapsTo t hx

/-- The inverse relation $F_{-t}(F_t(x)) = x$ for all $x \in X$ and $t \in \mathbb{R}$. -/
theorem flow_neg_apply (F : OneParamGroup X) (t : ℝ) {x : α} (hx : x ∈ X) :
    F.flow (-t) (F.flow t x) = x := by
  rw [← F.flow_add (-t) t x hx, add_neg_cancel, F.flow_zero x hx]

/-- The inverse relation $F_t(F_{-t}(x)) = x$ for all $x \in X$ and $t \in \mathbb{R}$. -/
theorem flow_apply_neg (F : OneParamGroup X) (t : ℝ) {x : α} (hx : x ∈ X) :
    F.flow t (F.flow (-t) x) = x := by
  rw [← F.flow_add t (-t) x hx, neg_add_cancel, F.flow_zero x hx]

/-- Each $F_t$ is a bijection from $X$ onto $X$. -/
theorem bijOn (F : OneParamGroup X) (t : ℝ) :
    Set.BijOn (F.flow t) X X :=
  ⟨F.mapsTo t, F.injOn t, F.surjOn t⟩

end OneParamGroup

end Papers.arxiv_2309_01928
