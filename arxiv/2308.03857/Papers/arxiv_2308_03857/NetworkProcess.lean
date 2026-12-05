module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiran R. Bhutani, Ravi Kalpathy, Hosam
   Mahmoud, "Degrees in random $m$-ary hooking networks", arXiv:2308.03857 (v1),
   https://arxiv.org/abs/2308.03857v1, DOI: https://doi.org/10.32408/compositionality-5-6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Papers.arxiv_2308_03857.Defs
public import Papers.arxiv_2308_03857.ReplacementMatrix
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# Concrete Random Multigraph Hooking Process and Trajectory Probability Measure

This module constructs the concrete growing multigraph sequence `(Gₙ)_{n ≥ 0}` and the canonical
Ionescu-Tulcea trajectory probability measure for random `m`-ary hooking networks from Bhutani,
Kalpathy, and Mahmoud (`arXiv:2308.03857v1`, Sections 1.1, 3, and 4) under standard Lean axioms.

Starting from a finite connected seed multigraph `S : HookingSeed V E` of size `τ₀ ≥ 2` and a
recruitment quota `m ≥ 1`, each step `n → n + 1` selects one of the active virtual insertion
positions `ActiveVirtualPos h` uniformly at random and fuses a fresh copy of `S` at its designated
hook into the chosen latch vertex via `HookingSeed.hookGraph`. We establish exact pathwise
invariants on every finite history `NetworkHistory S m n` (connectedness, vertex count `τₙ`,
admissible vertex degrees `dⱼ + s h`, exact degree counts in `Gₙ` accounting for possible degree
collisions across classes, active virtual insertion counts, and reduction to
`ValidHookingTrajectory`), construct the Markov transition kernels `hookingStepKernel` and infinite
trajectory measure `hookingNetworkMeasure`, and prove the exact conditional color-draw law given
`Filtration.piLE n`.

## Main declarations

* `Papers.arxiv_2308_03857.NetworkVertex`, `NetworkEdge`: vertex and edge carrier types of the
  `m`-ary hooking multigraph at age `n`.
* `Papers.arxiv_2308_03857.HookingSeed.seedDegreeClass`, `origClass`: initial seed degree-class
  index `j ∈ Fin S.numDistinctDegrees` of seed and network vertices.
* `Papers.arxiv_2308_03857.RawNetworkLatchSeq`, `NetworkHistory`: raw and quota-bounded `n`-step
  latch histories carrying their fused multigraph `graph`, recruitment counts `recCount`, cumulative
  color draws `drawCount`, and induced `HookingState` `hookingState`.
* `Papers.arxiv_2308_03857.NetworkHistory.degree_eq`,
  `NetworkHistory.card_filter_degree_eq`, `NetworkHistory.hookingState_step`,
  `NetworkHistory.toValidHookingTrajectory`: exact multigraph degree and urn state invariants.
* `Papers.arxiv_2308_03857.ActiveVirtualPos`, `card_filter_activeVirtualPos_color`,
  `card_activeVirtualPos`: active virtual insertion positions and their color-stratified and total
  cardinalities.
* `Papers.arxiv_2308_03857.hookingStepKernel`, `NetworkSampleSpace`, `hookingNetworkMeasure`:
  Markov step kernels and Ionescu-Tulcea trajectory probability measure of the uniform-insertion
  `m`-ary hooking network process.
* `Papers.arxiv_2308_03857.ae_zero_eq_init`, `ae_step_hookingState`, `ae_virtualVec_succ`,
  `condExp_chosenColor_indicator`: almost-sure initial condition, stepwise urn state transitions,
  and exact conditional color-draw probability given `Filtration.piLE n`.

## Source correspondence

Source file: `main.tex` (`arXiv:2308.03857v1`):

* Section 1.1 (`The m-ary hooking network`, lines 320--366): `NetworkVertex`, `NetworkEdge`,
  `NetworkHistory`, `ActiveVirtualPos`, `hookingStepKernel`, `hookingNetworkMeasure`.
* Section 3 (`\label{Sec:urnunderlying}`, lines 835--997):
  `HookingSeed.seedDegreeClass`, `origClass`, `NetworkHistory.hookingState`,
  `NetworkHistory.hookingState_step`, `NetworkHistory.card_filter_degree_eq`,
  `condExp_chosenColor_indicator`.
* Section 4 (`\label{Sec:Gaussian}`, lines 1246--1345):
  `NetworkHistory.toValidHookingTrajectory`,
  `NetworkHistory.virtualVec_eq_transpose_mulVec_drawVec_add`, `ae_virtualVec_succ`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Graph Matrix

namespace Papers.arxiv_2308_03857

universe u v

/-! ### Growing Multigraph Vertex and Edge Carriers and Seed Degree Classes -/

section Carriers

variable {V : Type u} {E : Type v}

/-- Vertex type of the growing `m`-ary hooking multigraph at age `n`, starting from `V` at `n = 0`
and adjoining `{w : V // w ≠ S.hook}` at each step. -/
@[expose]
def NetworkVertex (S : HookingSeed V E) : ℕ → Type u
  | 0 => V
  | n + 1 => NetworkVertex S n ⊕ {w : V // w ≠ S.hook}

/-- Edge type of the growing `m`-ary hooking multigraph at age `n`, starting from `E` at `n = 0`
and adjoining a fresh copy of `E` at each step. -/
@[expose]
def NetworkEdge (_S : HookingSeed V E) : ℕ → Type v
  | 0 => E
  | n + 1 => NetworkEdge _S n ⊕ E

/-- Decidable equality on `NetworkVertex S n`, induced recursively from `V`. -/
scoped instance instDecidableEqNetworkVertex (S : HookingSeed V E) [DecidableEq V] :
    ∀ n : ℕ, DecidableEq (NetworkVertex S n)
  | 0 => inferInstanceAs (DecidableEq V)
  | n + 1 =>
    let _ := instDecidableEqNetworkVertex S n
    inferInstanceAs (DecidableEq (NetworkVertex S n ⊕ {w : V // w ≠ S.hook}))

/-- `Fintype` instance on `NetworkVertex S n`, induced recursively from `V`. -/
scoped instance instFintypeNetworkVertex (S : HookingSeed V E) [Fintype V] [DecidableEq V] :
    ∀ n : ℕ, Fintype (NetworkVertex S n)
  | 0 => inferInstanceAs (Fintype V)
  | n + 1 =>
    let _ := instFintypeNetworkVertex S n
    inferInstanceAs (Fintype (NetworkVertex S n ⊕ {w : V // w ≠ S.hook}))

/-- Decidable equality on `NetworkEdge S n`, induced recursively from `E`. -/
scoped instance instDecidableEqNetworkEdge (S : HookingSeed V E) [DecidableEq E] :
    ∀ n : ℕ, DecidableEq (NetworkEdge S n)
  | 0 => inferInstanceAs (DecidableEq E)
  | n + 1 =>
    let _ := instDecidableEqNetworkEdge S n
    inferInstanceAs (DecidableEq (NetworkEdge S n ⊕ E))

/-- `Fintype` instance on `NetworkEdge S n`, induced recursively from `E`. -/
scoped instance instFintypeNetworkEdge (S : HookingSeed V E) [Fintype E] :
    ∀ n : ℕ, Fintype (NetworkEdge S n)
  | 0 => inferInstanceAs (Fintype E)
  | n + 1 =>
    let _ := instFintypeNetworkEdge S n
    inferInstanceAs (Fintype (NetworkEdge S n ⊕ E))

/-- `Finite` instance on `NetworkEdge S n`, induced recursively from `E`. -/
scoped instance instFiniteNetworkEdge (S : HookingSeed V E) [Finite E] :
    ∀ n : ℕ, Finite (NetworkEdge S n)
  | 0 => inferInstanceAs (Finite E)
  | n + 1 =>
    let _ := instFiniteNetworkEdge S n
    inferInstanceAs (Finite (NetworkEdge S n ⊕ E))

/-- Cardinality of `NetworkVertex S n` equals `S.vertexCount n = (τ₀ - 1)n + τ₀`. -/
@[simp]
theorem card_networkVertex (S : HookingSeed V E) [Fintype V] [DecidableEq V] (n : ℕ) :
    Fintype.card (NetworkVertex S n) = S.vertexCount n := by
  induction n with
  | zero =>
    change Fintype.card V = S.vertexCount 0
    rw [S.vertexCount_zero, S.tau0_eq_card]
  | succ n ih =>
    change Fintype.card (NetworkVertex S n ⊕ {w : V // w ≠ S.hook}) = S.vertexCount (n + 1)
    rw [Fintype.card_sum, ih, S.vertexCount_succ]
    have hsub : Fintype.card {w : V // w ≠ S.hook} = S.tau0 - 1 := by
      rw [S.tau0_eq_card]
      simp
    rw [hsub]

/-- Unique degree-class index `j : Fin S.numDistinctDegrees` of a seed vertex `x : V` satisfying
`S.deg j = S.G.degree x`. -/
noncomputable def HookingSeed.seedDegreeClass (S : HookingSeed V E) [Finite V] (x : V) :
    Fin S.numDistinctDegrees :=
  (S.exists_deg_eq x).choose

@[simp]
theorem HookingSeed.deg_seedDegreeClass (S : HookingSeed V E) [Finite V] (x : V) :
    S.deg (S.seedDegreeClass x) = S.G.degree x :=
  (S.exists_deg_eq x).choose_spec

theorem HookingSeed.seedDegreeClass_eq_iff (S : HookingSeed V E) [Finite V] (x : V)
    (j : Fin S.numDistinctDegrees) :
    S.seedDegreeClass x = j ↔ S.G.degree x = S.deg j := by
  constructor
  · rintro rfl
    exact (S.deg_seedDegreeClass x).symm
  · intro h
    exact S.deg_strictMono.injective ((S.deg_seedDegreeClass x).trans h)

@[simp]
theorem HookingSeed.seedDegreeClass_hook (S : HookingSeed V E) [Finite V] :
    S.seedDegreeClass S.hook = S.hookIdx :=
  (S.seedDegreeClass_eq_iff S.hook S.hookIdx).mpr S.degree_hook

/-- Exactly `S.mult j` vertices in `V` belong to seed degree class `j`. -/
theorem HookingSeed.card_filter_seedDegreeClass_eq (S : HookingSeed V E) [Fintype V]
    (j : Fin S.numDistinctDegrees) :
    (Finset.univ.filter fun x : V ↦ S.seedDegreeClass x = j).card = S.mult j := by
  have hfilt : (Finset.univ.filter fun x : V ↦ S.seedDegreeClass x = j) =
      Finset.univ.filter fun x : V ↦ S.G.degree x = S.deg j := by
    ext x
    simp [S.seedDegreeClass_eq_iff]
  rw [hfilt, S.degree_card_eq (S.deg j), Finset.sum_eq_single j]
  · simp
  · intro l _ hlj
    rw [ite_eq_right_iff]
    intro hdeg
    exact absurd (S.deg_strictMono.injective hdeg) hlj
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Among non-hook seed vertices `{w : V // w ≠ S.hook}`, the number in degree class `j` is
`S.mult j - 1` when `j = S.hookIdx` and `S.mult j` otherwise. -/
theorem HookingSeed.card_filter_ne_hook_seedDegreeClass_eq (S : HookingSeed V E)
    [Fintype V] [DecidableEq V] (j : Fin S.numDistinctDegrees) :
    (Finset.univ.filter fun w : {u : V // u ≠ S.hook} ↦ S.seedDegreeClass w.1 = j).card =
      if j = S.hookIdx then S.mult j - 1 else S.mult j := by
  let A : Finset V := Finset.univ.filter fun x : V ↦ S.seedDegreeClass x = j
  have hcard :
      (Finset.univ.filter fun w : {u : V // u ≠ S.hook} ↦ S.seedDegreeClass w.1 = j).card =
        (A.erase S.hook).card := by
    refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact Finset.mem_erase.mpr ⟨w.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
    · intro w₁ _ w₂ _ hval
      exact Subtype.ext hval
    · intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hxne, hxA⟩
      have hxj : S.seedDegreeClass x = j := (Finset.mem_filter.mp hxA).2
      exact ⟨⟨x, hxne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩, rfl⟩
  rw [hcard]
  by_cases hj : j = S.hookIdx
  · subst hj
    have hmem : S.hook ∈ A := by
      simp [A, S.seedDegreeClass_hook]
    simp only [↓reduceIte, Finset.card_erase_of_mem hmem]
    exact congrArg (· - 1) (S.card_filter_seedDegreeClass_eq S.hookIdx)
  · have hnotmem : S.hook ∉ A := by
      simp [A, S.seedDegreeClass_hook, Ne.symm hj]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, Finset.erase_eq_of_notMem hnotmem]
    exact S.card_filter_seedDegreeClass_eq j

/-- Initial seed degree class `j : Fin S.numDistinctDegrees` of a vertex in `NetworkVertex S n` at
the time its seed copy entered the network. -/
noncomputable def origClass (S : HookingSeed V E) [Finite V] :
    ∀ {n : ℕ}, NetworkVertex S n → Fin S.numDistinctDegrees
  | 0 => S.seedDegreeClass
  | _ + 1 => Sum.elim (origClass S) (fun w ↦ S.seedDegreeClass w.1)

@[simp]
theorem origClass_zero (S : HookingSeed V E) [Finite V] (x : NetworkVertex S 0) :
    origClass S x = S.seedDegreeClass x := by rfl

@[simp]
theorem origClass_inl (S : HookingSeed V E) [Finite V] {n : ℕ} (u : NetworkVertex S n) :
    origClass S (n := n + 1) (Sum.inl u) = origClass S u := by rfl

@[simp]
theorem origClass_inr (S : HookingSeed V E) [Finite V] {n : ℕ} (w : {u : V // u ≠ S.hook}) :
    origClass S (n := n + 1) (Sum.inr w) = S.seedDegreeClass w.1 := by rfl

end Carriers

open scoped Papers.arxiv_2308_03857

/-! ### Raw and Quota-Bounded Network Histories and Multigraph Invariants -/

section Histories

variable {V : Type u} {E : Type v}

/-- Unconstrained `n`-step sequence of latch vertex choices prior to imposing the `m`-recruitment
quota. -/
@[expose]
def RawNetworkLatchSeq (S : HookingSeed V E) : ℕ → Type u
  | 0 => PUnit.{u + 1}
  | n + 1 => RawNetworkLatchSeq S n × NetworkVertex S n

/-- Decidable equality on `RawNetworkLatchSeq S n`, induced recursively from `V`. -/
scoped instance instDecidableEqRawNetworkLatchSeq (S : HookingSeed V E) [DecidableEq V] :
    ∀ n : ℕ, DecidableEq (RawNetworkLatchSeq S n)
  | 0 => inferInstanceAs (DecidableEq PUnit.{u + 1})
  | n + 1 =>
    let _ := instDecidableEqRawNetworkLatchSeq S n
    inferInstanceAs (DecidableEq (RawNetworkLatchSeq S n × NetworkVertex S n))

/-- `Fintype` instance on `RawNetworkLatchSeq S n`, induced recursively from `V`. -/
scoped instance instFintypeRawNetworkLatchSeq (S : HookingSeed V E) [Fintype V] [DecidableEq V] :
    ∀ n : ℕ, Fintype (RawNetworkLatchSeq S n)
  | 0 => inferInstanceAs (Fintype PUnit.{u + 1})
  | n + 1 =>
    let _ := instFintypeRawNetworkLatchSeq S n
    inferInstanceAs (Fintype (RawNetworkLatchSeq S n × NetworkVertex S n))

namespace RawNetworkLatchSeq

/-- Concrete multigraph `Gₙ` obtained by iterating `S.hookGraph` along `seq`. -/
noncomputable def graph {S : HookingSeed V E} :
    ∀ {n : ℕ}, RawNetworkLatchSeq S n → Graph (NetworkVertex S n) (NetworkEdge S n)
  | 0, _ => S.G
  | _ + 1, seq => S.hookGraph seq.1.graph seq.2

/-- Number of times each vertex `u : NetworkVertex S n` has served as latch along `seq`. -/
noncomputable def recCount {S : HookingSeed V E} :
    ∀ {n : ℕ}, RawNetworkLatchSeq S n → NetworkVertex S n → ℕ
  | 0, _, _ => 0
  | _ + 1, seq, Sum.inl u =>
    by classical exact seq.1.recCount u + if u = seq.2 then 1 else 0
  | _ + 1, _, Sum.inr _ => 0

/-- Cumulative number of times color `(s, j)` has been selected as latch along `seq`. -/
noncomputable def drawCount {S : HookingSeed V E} [Finite V] (m : ℕ) :
    ∀ {n : ℕ}, RawNetworkLatchSeq S n → Fin m → Fin S.numDistinctDegrees → ℕ
  | 0, _, _, _ => 0
  | _ + 1, seq, s, j =>
    seq.1.drawCount m s j +
      if seq.1.recCount seq.2 = s.val ∧ origClass S seq.2 = j then 1 else 0

/-- Recruitment-quota predicate requiring each chosen latch vertex to have recruited strictly fewer
than `m` times prior to its selection. -/
def QuotaBounded {S : HookingSeed V E} (m : ℕ) : ∀ {n : ℕ}, RawNetworkLatchSeq S n → Prop
  | 0, _ => True
  | _ + 1, seq => seq.1.QuotaBounded m ∧ seq.1.recCount seq.2 < m

end RawNetworkLatchSeq

/-- Valid `n`-step network growth history of an `m`-ary hooking network built from seed `S`. -/
@[expose]
def NetworkHistory (S : HookingSeed V E) (m n : ℕ) : Type u :=
  {seq : RawNetworkLatchSeq S n // seq.QuotaBounded m}

/-- Decidable equality on `NetworkHistory S m n`, inherited from `RawNetworkLatchSeq S n`. -/
scoped instance instDecidableEqNetworkHistory (S : HookingSeed V E) [DecidableEq V] (m n : ℕ) :
    DecidableEq (NetworkHistory S m n) :=
  inferInstanceAs (DecidableEq {seq : RawNetworkLatchSeq S n // seq.QuotaBounded m})

private def recCountDec {S : HookingSeed V E} [DecidableEq V] :
    ∀ {n : ℕ}, RawNetworkLatchSeq S n → NetworkVertex S n → ℕ
  | 0, _, _ => 0
  | n + 1, seq, Sum.inl u =>
    let _ := instDecidableEqNetworkVertex S n
    recCountDec seq.1 u + if u = seq.2 then 1 else 0
  | _ + 1, _, Sum.inr _ => 0

private lemma recCountDec_eq_recCount {S : HookingSeed V E} [DecidableEq V] :
    ∀ {n : ℕ} (seq : RawNetworkLatchSeq S n) (u : NetworkVertex S n),
      recCountDec seq u = seq.recCount u
  | 0, _, _ => rfl
  | n + 1, seq, Sum.inl u => by
    simp only [recCountDec, RawNetworkLatchSeq.recCount, recCountDec_eq_recCount seq.1 u]
    congr 1
    by_cases h : u = seq.2 <;> simp [h]
  | _ + 1, _, Sum.inr _ => rfl

private def quotaBoundedDec {S : HookingSeed V E} [DecidableEq V] (m : ℕ) :
    ∀ {n : ℕ}, RawNetworkLatchSeq S n → Bool
  | 0, _ => true
  | _ + 1, seq => quotaBoundedDec m seq.1 && decide (recCountDec seq.1 seq.2 < m)

private lemma quotaBoundedDec_eq_true_iff {S : HookingSeed V E} [DecidableEq V] (m : ℕ) :
    ∀ {n : ℕ} (seq : RawNetworkLatchSeq S n),
      quotaBoundedDec m seq = true ↔ seq.QuotaBounded m
  | 0, _ => by simp [quotaBoundedDec, RawNetworkLatchSeq.QuotaBounded]
  | _ + 1, seq => by
    simp only [quotaBoundedDec, RawNetworkLatchSeq.QuotaBounded, Bool.and_eq_true,
      decide_eq_true_eq, recCountDec_eq_recCount, quotaBoundedDec_eq_true_iff m seq.1]

/-- Computable `Fintype` instance implementation for `NetworkHistory S m n` via boolean
quota-boundedness equivalence. -/
@[instance_reducible]
def fintypeNetworkHistoryAux (S : HookingSeed V E) [Fintype V] [DecidableEq V]
    (m n : ℕ) : Fintype (NetworkHistory S m n) :=
  Fintype.ofEquiv {seq : RawNetworkLatchSeq S n // quotaBoundedDec m seq = true}
    { toFun := fun ⟨seq, h⟩ ↦ ⟨seq, (quotaBoundedDec_eq_true_iff m seq).mp h⟩
      invFun := fun ⟨seq, h⟩ ↦ ⟨seq, (quotaBoundedDec_eq_true_iff m seq).mpr h⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Computable `Fintype` instance on `NetworkHistory S m n`. -/
scoped instance instFintypeNetworkHistory (S : HookingSeed V E) [Fintype V] [DecidableEq V]
    (m n : ℕ) : Fintype (NetworkHistory S m n) :=
  fintypeNetworkHistoryAux S m n

/-- Discrete (`⊤`) `MeasurableSpace` instance on `NetworkHistory S m n`. -/
scoped instance instMeasurableSpaceNetworkHistory (S : HookingSeed V E) (m n : ℕ) :
    MeasurableSpace (NetworkHistory S m n) := ⊤

/-- Discrete measurable space witness for `NetworkHistory S m n`. -/
scoped instance instDiscreteMeasurableSpaceNetworkHistory (S : HookingSeed V E) (m n : ℕ) :
    DiscreteMeasurableSpace (NetworkHistory S m n) := ⟨fun _ ↦ trivial⟩

namespace NetworkHistory

/-- Initial history at age `0` representing the seed multigraph `G₀`. -/
def init (S : HookingSeed V E) (m : ℕ) : NetworkHistory S m 0 :=
  ⟨PUnit.unit, trivial⟩

/-- `NetworkHistory S m 0` has `init S m` as its unique element. -/
theorem eq_init {S : HookingSeed V E} {m : ℕ} (h : NetworkHistory S m 0) :
    h = init S m := by
  rcases h with ⟨⟨⟩, _⟩
  rfl

/-- Concrete multigraph `Gₙ` at age `n` associated with history `h`. -/
noncomputable def graph {S : HookingSeed V E} {m n : ℕ} (h : NetworkHistory S m n) :
    Graph (NetworkVertex S n) (NetworkEdge S n) :=
  h.1.graph

/-- Number of times vertex `u` has recruited along history `h`. -/
noncomputable def recCount {S : HookingSeed V E} {m n : ℕ} (h : NetworkHistory S m n) :
    NetworkVertex S n → ℕ :=
  h.1.recCount

/-- Cumulative draw counts `Yₙ` along history `h`. -/
noncomputable def drawCount {S : HookingSeed V E} [Finite V] {m n : ℕ}
    (h : NetworkHistory S m n) : Fin m → Fin S.numDistinctDegrees → ℕ :=
  h.1.drawCount m

/-- Extend an `n`-step history `h` by fusing a copy of `S` at active latch vertex `v`. -/
def step {S : HookingSeed V E} {m n : ℕ} (h : NetworkHistory S m n)
    (v : NetworkVertex S n) (hv : h.recCount v < m) : NetworkHistory S m (n + 1) :=
  ⟨(h.1, v), ⟨h.2, hv⟩⟩

/-- Prefix `n`-step history of an `(n + 1)`-step history. -/
def prev {S : HookingSeed V E} {m n : ℕ} (h : NetworkHistory S m (n + 1)) :
    NetworkHistory S m n :=
  ⟨h.1.1, h.2.1⟩

/-- Latch vertex in `NetworkVertex S n` chosen at the final step of `h : NetworkHistory S m (n+1)`.
-/
def chosenLatch {S : HookingSeed V E} {m n : ℕ} (h : NetworkHistory S m (n + 1)) :
    NetworkVertex S n :=
  h.1.2

/-- Recruitment-quota bound `h.prev.recCount h.chosenLatch < m` at the final step of `h`. -/
theorem chosenLatch_recCount_lt {S : HookingSeed V E} {m n : ℕ}
    (h : NetworkHistory S m (n + 1)) :
    h.prev.recCount h.chosenLatch < m :=
  h.2.2

/-- Urn ball color `(s, j) : Fin m × Fin S.numDistinctDegrees` of the latch chosen at step `n + 1`.
-/
noncomputable def chosenColor {S : HookingSeed V E} [Finite V] {m n : ℕ}
    (h : NetworkHistory S m (n + 1)) : Fin m × Fin S.numDistinctDegrees :=
  (⟨h.prev.recCount h.chosenLatch, h.chosenLatch_recCount_lt⟩, origClass S h.chosenLatch)

@[simp]
theorem prev_step {S : HookingSeed V E} {m n : ℕ} (h : NetworkHistory S m n)
    (v : NetworkVertex S n) (hv : h.recCount v < m) :
    (h.step v hv).prev = h := by rfl

@[simp]
theorem chosenLatch_step {S : HookingSeed V E} {m n : ℕ} (h : NetworkHistory S m n)
    (v : NetworkVertex S n) (hv : h.recCount v < m) :
    (h.step v hv).chosenLatch = v := by rfl

@[simp]
theorem chosenColor_step {S : HookingSeed V E} [Finite V] {m n : ℕ} (h : NetworkHistory S m n)
    (v : NetworkVertex S n) (hv : h.recCount v < m) :
    (h.step v hv).chosenColor = (⟨h.recCount v, hv⟩, origClass S v) := by rfl

@[simp]
theorem step_prev_chosenLatch {S : HookingSeed V E} {m n : ℕ} (h : NetworkHistory S m (n + 1)) :
    h.prev.step h.chosenLatch h.chosenLatch_recCount_lt = h := by
  rcases h with ⟨⟨_, _⟩, ⟨_, _⟩⟩
  rfl

@[simp]
theorem graph_init (S : HookingSeed V E) (m : ℕ) :
    (init S m).graph = S.G := by rfl

@[simp]
theorem graph_step {S : HookingSeed V E} {m n : ℕ} (h : NetworkHistory S m n)
    (v : NetworkVertex S n) (hv : h.recCount v < m) :
    (h.step v hv).graph = S.hookGraph h.graph v := by rfl

@[simp]
theorem recCount_init (S : HookingSeed V E) (m : ℕ) (u : NetworkVertex S 0) :
    (init S m).recCount u = 0 := by rfl

theorem recCount_step_inl {S : HookingSeed V E} {m n : ℕ} (h : NetworkHistory S m n)
    (v u : NetworkVertex S n) (hv : h.recCount v < m) :
    (h.step v hv).recCount (Sum.inl u) =
      by classical exact h.recCount u + if u = v then 1 else 0 := by rfl

@[simp]
theorem recCount_step_latch {S : HookingSeed V E} {m n : ℕ} (h : NetworkHistory S m n)
    (v : NetworkVertex S n) (hv : h.recCount v < m) :
    (h.step v hv).recCount (Sum.inl v) = h.recCount v + 1 := by
  rw [recCount_step_inl]
  simp

theorem recCount_step_inl_of_ne {S : HookingSeed V E} {m n : ℕ} (h : NetworkHistory S m n)
    {v u : NetworkVertex S n} (huv : u ≠ v) (hv : h.recCount v < m) :
    (h.step v hv).recCount (Sum.inl u) = h.recCount u := by
  rw [recCount_step_inl]
  simp [huv]

@[simp]
theorem recCount_step_inr {S : HookingSeed V E} {m n : ℕ} (h : NetworkHistory S m n)
    (v : NetworkVertex S n) (hv : h.recCount v < m) (w : {u : V // u ≠ S.hook}) :
    (h.step v hv).recCount (Sum.inr w) = 0 := by rfl

@[simp]
theorem drawCount_init (S : HookingSeed V E) [Finite V] (m : ℕ)
    (s : Fin m) (j : Fin S.numDistinctDegrees) :
    (init S m).drawCount s j = 0 := by rfl

theorem drawCount_step {S : HookingSeed V E} [Finite V] {m n : ℕ} (h : NetworkHistory S m n)
    (v : NetworkVertex S n) (hv : h.recCount v < m)
    (s : Fin m) (j : Fin S.numDistinctDegrees) :
    (h.step v hv).drawCount s j =
      h.drawCount s j +
        if s = (⟨h.recCount v, hv⟩ : Fin m) ∧ j = origClass S v then 1 else 0 := by
  change h.drawCount s j +
      (if h.recCount v = s.val ∧ origClass S v = j then 1 else 0) = _
  congr 1
  have hiff : (h.recCount v = s.val ∧ origClass S v = j) ↔
      (s = (⟨h.recCount v, hv⟩ : Fin m) ∧ j = origClass S v) := by
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Fin.ext h1.symm, h2.symm⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(congrArg Fin.val h1).symm, h2.symm⟩
  exact if_congr hiff rfl rfl

/-- Every element of `NetworkVertex S n` belongs to `V(h.graph)`. -/
@[simp]
theorem vertexSet_eq_univ {S : HookingSeed V E} {m n : ℕ} (h : NetworkHistory S m n) :
    V(h.graph) = Set.univ := by
  induction n with
  | zero =>
    rw [h.eq_init, graph_init]
    exact S.vertexSet_eq_univ
  | succ n ih =>
    rw [← h.step_prev_chosenLatch, graph_step]
    exact S.hookGraph_vertexSet_of_univ _ (ih h.prev) _

/-- The multigraph `h.graph` at age `n` is connected for every valid history `h`. -/
theorem graph_connected {S : HookingSeed V E} {m n : ℕ} (h : NetworkHistory S m n) :
    h.graph.Connected := by
  induction n with
  | zero =>
    rw [h.eq_init, graph_init]
    exact S.connected
  | succ n ih =>
    rw [← h.step_prev_chosenLatch, graph_step]
    exact S.hookGraph_connected _ (vertexSet_eq_univ h.prev) (ih h.prev) _

/-- Every vertex in `h : NetworkHistory S m n` has recruited at most `m` times. -/
theorem recCount_le {S : HookingSeed V E} {m n : ℕ} (h : NetworkHistory S m n)
    (u : NetworkVertex S n) :
    h.recCount u ≤ m := by
  induction n with
  | zero =>
    rw [h.eq_init, recCount_init]
    exact Nat.zero_le m
  | succ n ih =>
    rw [← h.step_prev_chosenLatch]
    rcases u with x | w
    · by_cases hxv : x = h.chosenLatch
      · subst hxv
        rw [recCount_step_latch]
        exact h.chosenLatch_recCount_lt
      · rw [recCount_step_inl_of_ne _ hxv]
        exact ih h.prev x
    · rw [recCount_step_inr]
      exact Nat.zero_le m

/-- Exact multigraph degree formula: every vertex `u : NetworkVertex S n` in `h.graph` has degree
`S.admissibleDegree (origClass S u) (h.recCount u) = d_{origClass u} + recCount(u) * h`. -/
theorem degree_eq {S : HookingSeed V E} [Finite V] [Finite E] {m n : ℕ}
    (h : NetworkHistory S m n) (u : NetworkVertex S n) :
    h.graph.degree u = S.admissibleDegree (origClass S u) (h.recCount u) := by
  induction n with
  | zero =>
    rw [h.eq_init, recCount_init, origClass_zero, S.admissibleDegree_apply, zero_mul, add_zero]
    change S.G.degree (u : V) = S.deg (S.seedDegreeClass u)
    exact (S.deg_seedDegreeClass u).symm
  | succ n ih =>
    rw [← h.step_prev_chosenLatch]
    rcases u with x | w
    · by_cases hxv : x = h.chosenLatch
      · subst hxv
        rw [recCount_step_latch, origClass_inl, S.admissibleDegree_apply]
        change (S.hookGraph h.prev.graph h.chosenLatch).degree (Sum.inl h.chosenLatch) = _
        rw [S.hookGraph_degree_latch, ih h.prev, S.admissibleDegree_apply]
        ring
      · rw [recCount_step_inl_of_ne _ hxv, origClass_inl]
        change (S.hookGraph h.prev.graph h.chosenLatch).degree (Sum.inl x) = _
        rw [S.hookGraph_degree_inl_of_ne _ hxv, ih h.prev]
    · rw [recCount_step_inr, origClass_inr, S.admissibleDegree_apply,
        S.deg_seedDegreeClass, zero_mul, add_zero]
      change (S.hookGraph h.prev.graph h.chosenLatch).degree (Sum.inr w) = S.G.degree w.1
      exact S.hookGraph_degree_inr h.prev.graph h.chosenLatch w

/-! ### Induced `HookingState`, Step Dynamics, and Degree/Virtual Counts -/

/-- Exact vertex-type and urn-ball state `HookingState m S.numDistinctDegrees` induced by `h`. -/
noncomputable def hookingState {S : HookingSeed V E} [Fintype V] [DecidableEq V] {m n : ℕ}
    (h : NetworkHistory S m n) : HookingState m S.numDistinctDegrees where
  activeCount s j :=
    (Finset.univ.filter fun u : NetworkVertex S n ↦
      h.recCount u = s.val ∧ origClass S u = j).card
  inactiveCount j :=
    (Finset.univ.filter fun u : NetworkVertex S n ↦
      h.recCount u = m ∧ origClass S u = j).card
  drawCount := h.drawCount

@[simp]
theorem hookingState_activeCount {S : HookingSeed V E} [Fintype V] [DecidableEq V] {m n : ℕ}
    (h : NetworkHistory S m n) (s : Fin m) (j : Fin S.numDistinctDegrees) :
    h.hookingState.activeCount s j =
      (Finset.univ.filter fun u : NetworkVertex S n ↦
        h.recCount u = s.val ∧ origClass S u = j).card := by rfl

@[simp]
theorem hookingState_inactiveCount {S : HookingSeed V E} [Fintype V] [DecidableEq V] {m n : ℕ}
    (h : NetworkHistory S m n) (j : Fin S.numDistinctDegrees) :
    h.hookingState.inactiveCount j =
      (Finset.univ.filter fun u : NetworkVertex S n ↦
        h.recCount u = m ∧ origClass S u = j).card := by rfl

@[simp]
theorem hookingState_drawCount {S : HookingSeed V E} [Fintype V] [DecidableEq V] {m n : ℕ}
    (h : NetworkHistory S m n) (s : Fin m) (j : Fin S.numDistinctDegrees) :
    h.hookingState.drawCount s j = h.drawCount s j := by rfl

/-- At `n = 0` (when `0 < m`), `(init S m).hookingState` equals `initialState S.mult m`. -/
theorem hookingState_init (S : HookingSeed V E) [Fintype V] [DecidableEq V]
    {m : ℕ} (hm : 0 < m) :
    (init S m).hookingState = initialState S.mult m := by
  cases hst : (init S m).hookingState
  cases hinit : initialState S.mult m
  have hact : (init S m).hookingState.activeCount = (initialState S.mult m).activeCount := by
    ext s j
    simp only [hookingState_activeCount, recCount_init, origClass_zero, initialState_activeCount]
    by_cases hs : s.val = 0
    · simp only [hs, ↓reduceIte]
      change (Finset.univ.filter fun x : V ↦ 0 = 0 ∧ S.seedDegreeClass x = j).card = S.mult j
      simpa using S.card_filter_seedDegreeClass_eq j
    · have hne : 0 ≠ s.val := Ne.symm hs
      simp [hs, hne]
  have hinact : (init S m).hookingState.inactiveCount = (initialState S.mult m).inactiveCount := by
    ext j
    have hne : 0 ≠ m := Nat.ne_of_lt hm
    simp [hookingState_inactiveCount, hne]
  have hdraw : (init S m).hookingState.drawCount = (initialState S.mult m).drawCount := by
    ext s j
    simp
  rw [hst, hinit] at hact hinact hdraw
  subst hact hinact hdraw
  rfl

/-- Choosing an active latch vertex `v` (`hv : h.recCount v < m`) witnesses positivity of the
corresponding active color count in `h.hookingState`. -/
theorem activeCount_pos_of_recCount_lt {S : HookingSeed V E} [Fintype V] [DecidableEq V]
    {m n : ℕ} (h : NetworkHistory S m n) (v : NetworkVertex S n) (hv : h.recCount v < m) :
    0 < h.hookingState.activeCount ⟨h.recCount v, hv⟩ (origClass S v) := by
  rw [hookingState_activeCount, Finset.card_pos]
  exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl, rfl⟩⟩

private theorem card_filter_sum {α β : Type*} [Fintype α] [Fintype β]
    (P : α ⊕ β → Prop) {instP : DecidablePred P}
    {instL : DecidablePred fun a : α ↦ P (Sum.inl a)}
    {instR : DecidablePred fun b : β ↦ P (Sum.inr b)} :
    (@Finset.filter _ P instP Finset.univ).card =
      (@Finset.filter _ _ instL Finset.univ).card +
        (@Finset.filter _ _ instR Finset.univ).card := by
  classical
  let L : Finset (α ⊕ β) := (@Finset.filter _ _ instL Finset.univ).image Sum.inl
  let R : Finset (α ⊕ β) := (@Finset.filter _ _ instR Finset.univ).image Sum.inr
  have hdisj : Disjoint L R := by
    refine Finset.disjoint_left.mpr fun u hl hr ↦ ?_
    rcases Finset.mem_image.mp hl with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hr with ⟨b, _, hab⟩
    cases hab
  have hunion : @Finset.filter _ P instP Finset.univ = L ∪ R := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, L, R,
      Finset.mem_image]
    rcases u with a | b <;> simp
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective]

private theorem card_filter_step_recCount_origClass {S : HookingSeed V E}
    [Fintype V] [DecidableEq V] {m n : ℕ} (h : NetworkHistory S m n)
    (v : NetworkVertex S n) (hv : h.recCount v < m) (r : ℕ) (l : Fin S.numDistinctDegrees) :
    (Finset.univ.filter fun u : NetworkVertex S (n + 1) ↦
      (h.step v hv).recCount u = r ∧ origClass S u = l).card =
      (Finset.univ.filter fun x : NetworkVertex S n ↦
        h.recCount x = r ∧ origClass S x = l).card -
        (if r = h.recCount v ∧ l = origClass S v then 1 else 0) +
        (if r = h.recCount v + 1 ∧ l = origClass S v then 1 else 0) +
        (if r = 0 then (if l = S.hookIdx then S.mult l - 1 else S.mult l) else 0) := by
  let A : Finset (NetworkVertex S n) :=
    Finset.univ.filter fun x : NetworkVertex S n ↦ h.recCount x = r ∧ origClass S x = l
  let L : Finset (NetworkVertex S n) :=
    Finset.univ.filter fun x : NetworkVertex S n ↦
      (h.step v hv).recCount (Sum.inl x) = r ∧ origClass S (n := n + 1) (Sum.inl x) = l
  have hsplit :
      (Finset.univ.filter fun u : NetworkVertex S (n + 1) ↦
        (h.step v hv).recCount u = r ∧ origClass S u = l).card =
      L.card +
        (Finset.univ.filter fun w : {u : V // u ≠ S.hook} ↦
          (h.step v hv).recCount (Sum.inr w) = r ∧
            origClass S (n := n + 1) (Sum.inr w) = l).card :=
    card_filter_sum (α := NetworkVertex S n) (β := {w : V // w ≠ S.hook})
      (fun u ↦ (h.step v hv).recCount (u : NetworkVertex S (n + 1)) = r ∧
        origClass S (n := n + 1) u = l)
  rw [hsplit]
  have hright :
      (Finset.univ.filter fun w : {u : V // u ≠ S.hook} ↦
        (h.step v hv).recCount (Sum.inr w) = r ∧ origClass S (n := n + 1) (Sum.inr w) = l).card =
        if r = 0 then (if l = S.hookIdx then S.mult l - 1 else S.mult l) else 0 := by
    by_cases hr0 : r = 0
    · subst hr0
      simp only [recCount_step_inr, origClass_inr, true_and, ↓reduceIte]
      exact S.card_filter_ne_hook_seedDegreeClass_eq l
    · have h0r : 0 ≠ r := Ne.symm hr0
      simp [hr0, h0r]
  have hleft : L.card = A.card -
      (if r = h.recCount v ∧ l = origClass S v then 1 else 0) +
      (if r = h.recCount v + 1 ∧ l = origClass S v then 1 else 0) := by
    by_cases hc1 : r = h.recCount v ∧ l = origClass S v
    · rcases hc1 with ⟨hr, hl⟩
      have hvA : v ∈ A := by simp [A, hr, hl]
      have hLeq : L = A.erase v := by
        ext x
        by_cases hxv : x = v
        · subst hxv
          simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, recCount_step_latch,
            origClass_inl, Finset.mem_erase, ne_eq, not_true_eq_false, false_and, iff_false]
          omega
        · simp [L, A, hxv, recCount_step_inl_of_ne h hxv hv]
      rw [hLeq, Finset.card_erase_of_mem hvA]
      simp [hr, hl]
    · by_cases hc2 : r = h.recCount v + 1 ∧ l = origClass S v
      · rcases hc2 with ⟨hr, hl⟩
        have hvnotA : v ∉ A := by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have hLeq : L = insert v A := by
          ext x
          by_cases hxv : x = v
          · subst hxv
            simp [L, hr, hl]
          · simp [L, A, hxv, recCount_step_inl_of_ne h hxv hv]
        rw [hLeq, Finset.card_insert_of_notMem hvnotA]
        simp [hr, hl]
      · have hLeq : L = A := by
          ext x
          by_cases hxv : x = v
          · subst hxv
            simp only [L, A, Finset.mem_filter, Finset.mem_univ, true_and, recCount_step_latch,
              origClass_inl]
            constructor <;> (rintro ⟨h1, h2⟩; exfalso)
            · exact hc2 ⟨h1.symm, h2.symm⟩
            · exact hc1 ⟨h1.symm, h2.symm⟩
          · simp [L, A, recCount_step_inl_of_ne h hxv hv]
        rw [hLeq]
        simp [hc1, hc2]
  change L.card + _ = _
  rw [hleft, hright]

/-- Stepping `h` at an active latch vertex `v` (`hv : h.recCount v < m`) updates `hookingState`
by the deterministic urn step `hookingStep S.mult S.hookIdx`. -/
theorem hookingState_step {S : HookingSeed V E} [Fintype V] [DecidableEq V]
    {m n : ℕ} (hm : 0 < m) (h : NetworkHistory S m n)
    (v : NetworkVertex S n) (hv : h.recCount v < m) :
    (h.step v hv).hookingState =
      hookingStep S.mult S.hookIdx h.hookingState (⟨h.recCount v, hv⟩, origClass S v) := by
  let c : Fin m × Fin S.numDistinctDegrees := (⟨h.recCount v, hv⟩, origClass S v)
  have hact : (h.step v hv).hookingState.activeCount =
      (hookingStep S.mult S.hookIdx h.hookingState c).activeCount := by
    ext s l
    rw [hookingState_activeCount, card_filter_step_recCount_origClass, hookingStep_activeCount,
      hookingState_activeCount]
    have hiff : (s.val = h.recCount v ∧ l = origClass S v) ↔ (s = c.1 ∧ l = c.2) := by
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨Fin.ext h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨congrArg Fin.val h1, h2⟩
    rw [if_congr hiff rfl rfl]
  have hinact : (h.step v hv).hookingState.inactiveCount =
      (hookingStep S.mult S.hookIdx h.hookingState c).inactiveCount := by
    ext l
    rw [hookingState_inactiveCount, card_filter_step_recCount_origClass, hookingStep_inactiveCount,
      hookingState_inactiveCount]
    have hne1 : ¬ (m = h.recCount v ∧ l = origClass S v) := by omega
    have hm0 : m ≠ 0 := Nat.ne_of_gt hm
    have hiff2 : (m = h.recCount v + 1 ∧ l = origClass S v) ↔ (c.1.val + 1 = m ∧ l = c.2) :=
      ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩⟩
    rw [if_congr hiff2 rfl rfl]
    simp [hne1, hm0]
  have hdraw : (h.step v hv).hookingState.drawCount =
      (hookingStep S.mult S.hookIdx h.hookingState c).drawCount := by
    ext s l
    rw [hookingState_drawCount, drawCount_step, hookingStep_drawCount, hookingState_drawCount]
  rcases h1 : (h.step v hv).hookingState with ⟨a1, i1, d1⟩
  rcases h2 : hookingStep S.mult S.hookIdx h.hookingState c with ⟨a2, i2, d2⟩
  rw [h1, h2] at hact hinact hdraw
  dsimp only at hact hinact hdraw
  rw [hact, hinact, hdraw]

private noncomputable def toValidHookingTrajectoryAux {S : HookingSeed V E}
    [Fintype V] [DecidableEq V] {m : ℕ} (hm : 0 < m) :
    ∀ {n : ℕ} (h : NetworkHistory S m n),
      {T : ValidHookingTrajectory S.mult S.hookIdx m n // T.state (Fin.last n) = h.hookingState}
  | 0, h =>
    ⟨{ choice := Fin.elim0
       state := fun _ ↦ h.hookingState
       init_eq := by rw [h.eq_init, hookingState_init S hm]
       valid_choice := fun t ↦ Fin.elim0 t
       step_eq := fun t ↦ Fin.elim0 t }, rfl⟩
  | n + 1, h =>
    let prevPair := toValidHookingTrajectoryAux hm h.prev
    let T₀ := prevPair.1
    ⟨{ choice := Fin.snoc T₀.choice h.chosenColor
       state := Fin.snoc T₀.state h.hookingState
       init_eq := by
         have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
         rw [h0, Fin.snoc_castSucc]
         exact T₀.init_eq
       valid_choice := fun t ↦ by
         refine Fin.lastCases ?_ ?_ t
         · rw [Fin.snoc_last, Fin.snoc_castSucc, prevPair.2]
           exact activeCount_pos_of_recCount_lt h.prev h.chosenLatch h.chosenLatch_recCount_lt
         · intro j
           rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
           exact T₀.valid_choice j
       step_eq := fun t ↦ by
         refine Fin.lastCases ?_ ?_ t
         · have hsucc : (Fin.last n).succ = Fin.last (n + 1) := by ext; rfl
           rw [hsucc, Fin.snoc_last, Fin.snoc_last, Fin.snoc_castSucc, prevPair.2]
           conv_lhs => rw [← h.step_prev_chosenLatch]
           exact hookingState_step hm h.prev h.chosenLatch h.chosenLatch_recCount_lt
         · intro j
           have hsucc : j.castSucc.succ = j.succ.castSucc := by ext; rfl
           rw [hsucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
           exact T₀.step_eq j },
     by simp [Fin.snoc_last]⟩

/-- Every valid network history `h : NetworkHistory S m n` (`0 < m`) induces a canonical
`ValidHookingTrajectory S.mult S.hookIdx m n` ending at `h.hookingState`. -/
noncomputable def toValidHookingTrajectory {S : HookingSeed V E} [Fintype V] [DecidableEq V]
    {m n : ℕ} (h : NetworkHistory S m n) (hm : 0 < m) :
    ValidHookingTrajectory S.mult S.hookIdx m n :=
  (toValidHookingTrajectoryAux hm h).1

@[simp]
theorem toValidHookingTrajectory_state_last {S : HookingSeed V E} [Fintype V] [DecidableEq V]
    {m n : ℕ} (h : NetworkHistory S m n) (hm : 0 < m) :
    (h.toValidHookingTrajectory hm).state (Fin.last n) = h.hookingState :=
  (toValidHookingTrajectoryAux hm h).2

/-- Pathwise Pólya urn balance equation `Xₙ = Aᵀ Yₙ + X₀` on `h.hookingState`. -/
theorem virtualVec_eq_transpose_mulVec_drawVec_add {S : HookingSeed V E}
    [Fintype V] [DecidableEq V] {m n : ℕ} (h : NetworkHistory S m n) (hm : 0 < m) :
    h.hookingState.virtualVec =
      (replacementMatrix (R := ℝ) S.mult S.hookIdx m)ᵀ *ᵥ h.hookingState.drawVec +
        (initialState S.mult m).virtualVec := by
  have hbal := (h.toValidHookingTrajectory hm).virtualVec_eq_transpose_mulVec_drawVec_add
    S.mult_pos (Fin.last n)
  rwa [toValidHookingTrajectory_state_last] at hbal

/-- Saturated vertex counts in `h.hookingState` equal cumulative draws of color `(m - 1, j)`. -/
theorem inactiveCount_eq_drawCount {S : HookingSeed V E} [Fintype V] [DecidableEq V]
    {m n : ℕ} (h : NetworkHistory S m n) (hm : 0 < m) (j : Fin S.numDistinctDegrees) :
    h.hookingState.inactiveCount j =
      h.hookingState.drawCount ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ j := by
  have hin := (h.toValidHookingTrajectory hm).inactiveCount_eq_drawCount hm (Fin.last n) j
  rwa [toValidHookingTrajectory_state_last] at hin

/-- Exact actual count of vertices of multigraph degree `d` in `h.graph`, summing over all pairs
`(s, j) : Fin (m + 1) × Fin S.numDistinctDegrees` with `S.admissibleDegree j s = d` (covering both
distinct admissible degrees and degree collisions across classes). -/
theorem card_filter_degree_eq {S : HookingSeed V E} [Fintype V] [DecidableEq V] [Finite E]
    {m n : ℕ} (h : NetworkHistory S m n) (d : ℕ) :
    ((Finset.univ.filter fun u : NetworkVertex S n ↦ h.graph.degree u = d).card : ℝ) =
      ∑ p : Fin (m + 1) × Fin S.numDistinctDegrees,
        if S.admissibleDegree p.2 p.1.val = d then h.hookingState.degreeVec p else 0 := by
  let φ : NetworkVertex S n → Fin (m + 1) × Fin S.numDistinctDegrees :=
    fun u ↦ (⟨h.recCount u, Nat.lt_succ_of_le (h.recCount_le u)⟩, origClass S u)
  have hpart :
      (Finset.univ.filter fun u : NetworkVertex S n ↦ h.graph.degree u = d).card =
        ∑ p : Fin (m + 1) × Fin S.numDistinctDegrees,
          if S.admissibleDegree p.2 p.1.val = d then
            (Finset.univ.filter fun u : NetworkVertex S n ↦ φ u = p).card
          else 0 := by
    have hrew : (Finset.univ.filter fun u : NetworkVertex S n ↦ h.graph.degree u = d) =
        Finset.biUnion
          (Finset.univ.filter fun p : Fin (m + 1) × Fin S.numDistinctDegrees ↦
            S.admissibleDegree p.2 p.1.val = d)
          (fun p ↦ Finset.univ.filter fun u : NetworkVertex S n ↦ φ u = p) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hu
        refine ⟨φ u, ?_, rfl⟩
        simpa [φ, h.degree_eq u] using hu
      · rintro ⟨p, hp, rfl⟩
        simpa [φ, h.degree_eq u] using hp
    rw [hrew, Finset.card_biUnion, Finset.sum_filter]
    intro p₁ _ p₂ _ hne
    exact Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  rw [hpart, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ⟨s, j⟩ _ ↦ ?_
  dsimp only
  by_cases hsd : S.admissibleDegree j s.val = d
  · simp only [hsd, ↓reduceIte, HookingState.degreeVec_def]
    by_cases hs : s.val < m
    · simp only [hs, ↓reduceDIte, hookingState_activeCount]
      exact congrArg Nat.cast (congrArg Finset.card (by ext u; simp [φ, Prod.ext_iff, Fin.ext_iff]))
    · have hsm : s.val = m := by omega
      simp only [hs, ↓reduceDIte, hookingState_inactiveCount]
      exact congrArg Nat.cast
        (congrArg Finset.card (by ext u; simp [φ, Prod.ext_iff, Fin.ext_iff, hsm]))
  · rw [S.admissibleDegree_apply] at hsd
    simp [hsd]

end NetworkHistory

/-! ### Active Virtual Insertion Positions (`ActiveVirtualPos`) -/

/-- Active virtual insertion positions in `h : NetworkHistory S m n`: pairs `(u, r)` consisting of
a vertex `u : NetworkVertex S n` and one of its `m - h.recCount u` remaining recruitment slots. -/
abbrev ActiveVirtualPos {S : HookingSeed V E} {m n : ℕ} (h : NetworkHistory S m n) : Type u :=
  Σ u : NetworkVertex S n, Fin (m - h.recCount u)

/-- Every active virtual insertion position sits at a vertex with `h.recCount pos.1 < m`. -/
theorem ActiveVirtualPos.recCount_lt {S : HookingSeed V E} {m n : ℕ}
    {h : NetworkHistory S m n} (pos : ActiveVirtualPos h) :
    h.recCount pos.1 < m := by
  have hpos : 0 < m - h.recCount pos.1 := pos.2.pos
  omega

/-- Urn color `(⟨h.recCount pos.1, _⟩, origClass S pos.1)` of an active virtual insertion position.
-/
noncomputable def ActiveVirtualPos.color {S : HookingSeed V E} [Finite V] {m n : ℕ}
    {h : NetworkHistory S m n} (pos : ActiveVirtualPos h) :
    Fin m × Fin S.numDistinctDegrees :=
  (⟨h.recCount pos.1, pos.recCount_lt⟩, origClass S pos.1)

/-- Number of active virtual insertion positions of color `c = (s, j)` equals
`(m - s) * h.hookingState.activeCount s j`. -/
theorem card_filter_activeVirtualPos_color {S : HookingSeed V E} [Fintype V] [DecidableEq V]
    {m n : ℕ} (h : NetworkHistory S m n) (c : Fin m × Fin S.numDistinctDegrees) :
    (Finset.univ.filter fun pos : ActiveVirtualPos h ↦
      ∃ hv : h.recCount pos.1 < m,
        (⟨h.recCount pos.1, hv⟩ : Fin m) = c.1 ∧ origClass S pos.1 = c.2).card =
      (m - c.1.val) * h.hookingState.activeCount c.1 c.2 := by
  let U : Finset (NetworkVertex S n) :=
    Finset.univ.filter fun u : NetworkVertex S n ↦
      h.recCount u = c.1.val ∧ origClass S u = c.2
  have hrew :
      (Finset.univ.filter fun pos : ActiveVirtualPos h ↦
        ∃ hv : h.recCount pos.1 < m,
          (⟨h.recCount pos.1, hv⟩ : Fin m) = c.1 ∧ origClass S pos.1 = c.2) =
      U.sigma fun u ↦ (Finset.univ : Finset (Fin (m - h.recCount u))) := by
    ext ⟨u, r⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma, and_true, U,
      Fin.ext_iff]
    constructor
    · rintro ⟨_, h1, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1.symm ▸ c.1.isLt, h1, h2⟩
  rw [hrew, Finset.card_sigma]
  have hconst : ∀ u ∈ U,
      (Finset.univ : Finset (Fin (m - h.recCount u))).card = m - c.1.val := by
    intro u hu
    rw [Finset.card_univ, Fintype.card_fin, (Finset.mem_filter.mp hu).2.1]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm,
    NetworkHistory.hookingState_activeCount]

/-- Real-valued count of active virtual insertion positions of color `c` equals
`h.hookingState.virtualVec c`. -/
theorem card_filter_activeVirtualPos_color_cast {S : HookingSeed V E}
    [Fintype V] [DecidableEq V] {m n : ℕ} (h : NetworkHistory S m n)
    (c : Fin m × Fin S.numDistinctDegrees) :
    ((Finset.univ.filter fun pos : ActiveVirtualPos h ↦
      ActiveVirtualPos.color pos = c).card : ℝ) =
      h.hookingState.virtualVec c := by
  have hfilt :
      (Finset.univ.filter fun pos : ActiveVirtualPos h ↦ ActiveVirtualPos.color pos = c) =
      Finset.univ.filter fun pos : ActiveVirtualPos h ↦
        ∃ hv : h.recCount pos.1 < m,
          (⟨h.recCount pos.1, hv⟩ : Fin m) = c.1 ∧ origClass S pos.1 = c.2 := by
    ext pos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ActiveVirtualPos.color, Prod.ext_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨pos.recCount_lt, h1, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [hfilt, card_filter_activeVirtualPos_color, Nat.cast_mul, HookingState.virtualVec_apply]

/-- Sum of `h.hookingState.virtualVec` over all `mk` colors equals
`Fintype.card (ActiveVirtualPos h)`. -/
theorem sum_virtualVec_eq_card_activeVirtualPos {S : HookingSeed V E}
    [Fintype V] [DecidableEq V] {m n : ℕ} (h : NetworkHistory S m n) :
    ∑ c : Fin m × Fin S.numDistinctDegrees, h.hookingState.virtualVec c =
      (Fintype.card (ActiveVirtualPos h) : ℝ) := by
  simp_rw [← card_filter_activeVirtualPos_color_cast, ← Nat.cast_sum]
  congr 1
  rw [← Finset.card_biUnion]
  · rw [← Finset.card_univ]
    congr 1
    ext pos
    simp
  · intro c₁ _ c₂ _ hne
    exact Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)

/-- Total active virtual insertion count `Fintype.card (ActiveVirtualPos h)` equals
`S.activeVirtualCount m n = (m τ₀ - m - 1)n + m τ₀` whenever `2 ≤ S.tau0`. -/
theorem card_activeVirtualPos {S : HookingSeed V E} [Fintype V] [DecidableEq V]
    (htau : 2 ≤ S.tau0) {m n : ℕ} (h : NetworkHistory S m n) :
    Fintype.card (ActiveVirtualPos h) = S.activeVirtualCount m n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [ActiveVirtualPos, S.activeVirtualCount_def]
  · induction n with
    | zero =>
      rw [h.eq_init, S.activeVirtualCount_zero]
      simp only [ActiveVirtualPos, Fintype.card_sigma, NetworkHistory.recCount_init, Nat.sub_zero,
        Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      rw [card_networkVertex, S.vertexCount_zero, mul_comm]
    | succ n ih =>
      rw [← h.step_prev_chosenLatch, S.activeVirtualCount_succ]
      have hv : h.prev.recCount h.chosenLatch < m := h.chosenLatch_recCount_lt
      have ih₀ := ih h.prev
      simp only [ActiveVirtualPos, Fintype.card_sigma, Fintype.card_fin] at ih₀ ⊢
      change (∑ x : NetworkVertex S n ⊕ {u : V // u ≠ S.hook},
          (m - (h.prev.step h.chosenLatch hv).recCount x)) = _
      rw [Fintype.sum_sum_type]
      have hright :
          (∑ w : {u : V // u ≠ S.hook},
            (m - (h.prev.step h.chosenLatch hv).recCount (Sum.inr w))) = m * S.tau0 - m := by
        simp only [NetworkHistory.recCount_step_inr, Nat.sub_zero, Finset.sum_const,
          Finset.card_univ, smul_eq_mul]
        have hsub : Fintype.card {u : V // u ≠ S.hook} = S.tau0 - 1 := by
          rw [S.tau0_eq_card]
          simp
        rw [hsub, mul_comm, Nat.mul_sub_left_distrib, mul_one]
      have hleft :
          (∑ x : NetworkVertex S n,
            (m - (h.prev.step h.chosenLatch hv).recCount (Sum.inl x))) + 1 =
          ∑ x : NetworkVertex S n, (m - h.prev.recCount x) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h.chosenLatch),
          ← Finset.add_sum_erase (a := h.chosenLatch) _ _ (Finset.mem_univ h.chosenLatch)]
        have herase :
            ∑ x ∈ Finset.univ.erase h.chosenLatch,
                (m - (h.prev.step h.chosenLatch hv).recCount (Sum.inl x)) =
              ∑ x ∈ Finset.univ.erase h.chosenLatch, (m - h.prev.recCount x) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [NetworkHistory.recCount_step_inl_of_ne _ (Finset.ne_of_mem_erase hx)]
        rw [herase, NetworkHistory.recCount_step_latch]
        omega
      have hm_le : m + 1 ≤ m * S.tau0 := by
        have h2m : 2 * m ≤ m * S.tau0 := by
          calc 2 * m = m * 2 := mul_comm 2 m
            _ ≤ m * S.tau0 := Nat.mul_le_mul_left m htau
        omega
      omega

/-- When `2 ≤ S.tau0` and `0 < m`, every valid history has `0 < Fintype.card (ActiveVirtualPos h)`.
-/
theorem card_activeVirtualPos_pos {S : HookingSeed V E} [Fintype V] [DecidableEq V]
    (htau : 2 ≤ S.tau0) {m n : ℕ} (hm : 0 < m) (h : NetworkHistory S m n) :
    0 < Fintype.card (ActiveVirtualPos h) := by
  rw [card_activeVirtualPos htau h, S.activeVirtualCount_def]
  have hm0 : 0 < m * S.tau0 := Nat.mul_pos hm (lt_of_lt_of_le (by decide : 0 < 2) htau)
  omega

/-- Nonemptiness of `ActiveVirtualPos h` whenever `2 ≤ S.tau0` and `0 < m`. -/
theorem nonempty_activeVirtualPos {S : HookingSeed V E} [Finite V]
    (htau : 2 ≤ S.tau0) {m n : ℕ} (hm : 0 < m) (h : NetworkHistory S m n) :
    Nonempty (ActiveVirtualPos h) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact Fintype.card_pos_iff.mp (card_activeVirtualPos_pos htau hm h)

/-- Sum of `h.hookingState.virtualVec` equals `balanceFactor S.mult m * n + m * S.tau0` for every
valid history with `0 < m`. -/
theorem NetworkHistory.sum_virtualVec_eq {S : HookingSeed V E} [Fintype V] [DecidableEq V]
    {m n : ℕ} (h : NetworkHistory S m n) (hm : 0 < m) :
    ∑ p : Fin m × Fin S.numDistinctDegrees, h.hookingState.virtualVec p =
      balanceFactor (R := ℝ) S.mult m * (n : ℝ) + (m : ℝ) * (S.tau0 : ℝ) := by
  induction n with
  | zero =>
    rw [h.eq_init, NetworkHistory.hookingState_init S hm]
    simp only [initialState_virtualVec, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single ⟨0, hm⟩]
    · simp only [↓reduceIte, ← Finset.mul_sum, S.tau0_def, Nat.cast_sum, Nat.cast_zero, mul_zero,
        zero_add]
    · intro s _ hs
      have hs0 : s.val ≠ 0 := fun h0 ↦ hs (Fin.ext h0)
      simp [hs0]
    · intro h0
      exact absurd (Finset.mem_univ _) h0
  | succ n ih =>
    rw [← h.step_prev_chosenLatch, NetworkHistory.hookingState_step hm]
    let c := h.chosenColor
    change ∑ p : Fin m × Fin S.numDistinctDegrees,
        (hookingStep S.mult S.hookIdx h.prev.hookingState c).virtualVec p = _
    have hc : 0 < h.prev.hookingState.activeCount c.1 c.2 :=
      NetworkHistory.activeCount_pos_of_recCount_lt h.prev h.chosenLatch h.chosenLatch_recCount_lt
    have hdiff : ∀ p : Fin m × Fin S.numDistinctDegrees,
        (hookingStep S.mult S.hookIdx h.prev.hookingState c).virtualVec p =
          h.prev.hookingState.virtualVec p +
            replacementMatrix (R := ℝ) S.mult S.hookIdx m c p := by
      intro p
      have hsub := virtualVec_hookingStep_sub (i := S.hookIdx) S.mult_pos hc p
      rw [Matrix.transpose_apply] at hsub
      linarith
    simp_rw [hdiff, Finset.sum_add_distrib]
    rw [ih h.prev, replacementMatrix_rowSum S.mult S.hookIdx hm c, Nat.cast_add, Nat.cast_one]
    ring

end Histories

open scoped Papers.arxiv_2308_03857

/-! ### Canonical Uniform-Insertion Markov Kernels and Trajectory Probability Measure -/

section ProbabilityProcess

variable {V : Type u} {E : Type v} {m : ℕ}

private theorem measure_finset_sum_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (ν : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, ν i) t = ∑ i ∈ s, ν i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih]

/-- One-step transition measure from `h : NetworkHistory S m n` pushing forward the uniform
distribution on `ActiveVirtualPos h` along `pos ↦ h.step pos.1 pos.recCount_lt`. -/
noncomputable def hookingStepMeasure (S : HookingSeed V E) [Fintype V] [DecidableEq V]
    {n : ℕ} (h : NetworkHistory S m n) : Measure (NetworkHistory S m (n + 1)) :=
  ((Fintype.card (ActiveVirtualPos h) : ℝ≥0∞)⁻¹) •
    ∑ pos : ActiveVirtualPos h, Measure.dirac (h.step pos.1 pos.recCount_lt)

theorem isProbabilityMeasure_hookingStepMeasure (S : HookingSeed V E)
    [Fintype V] [DecidableEq V] (htau : 2 ≤ S.tau0) {n : ℕ} (hm : 0 < m)
    (h : NetworkHistory S m n) :
    IsProbabilityMeasure (hookingStepMeasure S h) := by
  refine ⟨?_⟩
  rw [hookingStepMeasure, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, measure_finset_sum_apply]
  have hsum : (∑ pos : ActiveVirtualPos h,
      Measure.dirac (h.step pos.1 pos.recCount_lt) Set.univ) =
      (Fintype.card (ActiveVirtualPos h) : ℝ≥0∞) := by
    simp
  rw [hsum]
  have hpos : 0 < Fintype.card (ActiveVirtualPos h) := card_activeVirtualPos_pos htau hm h
  have hne0 : (Fintype.card (ActiveVirtualPos h) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  exact ENNReal.inv_mul_cancel hne0 (ENNReal.natCast_ne_top _)

/-- Step transition kernel from trajectories up to age `n` to `NetworkHistory S m (n + 1)` under
the uniform active-insertion-position model. -/
noncomputable def hookingStepKernel (S : HookingSeed V E) [Fintype V] [DecidableEq V]
    (_htau : 2 ≤ S.tau0) (_hm : 0 < m) (n : ℕ) :
    Kernel (Π i : Finset.Iic n, NetworkHistory S m i) (NetworkHistory S m (n + 1)) where
  toFun x := hookingStepMeasure S (x ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
  measurable' := Measurable.of_discrete

@[simp]
theorem hookingStepKernel_apply (S : HookingSeed V E) [Fintype V] [DecidableEq V]
    (htau : 2 ≤ S.tau0) (hm : 0 < m) (n : ℕ)
    (x : Π i : Finset.Iic n, NetworkHistory S m i) :
    hookingStepKernel S htau hm n x =
      hookingStepMeasure S (x ⟨n, Finset.mem_Iic.mpr le_rfl⟩) := by rfl

scoped instance instIsMarkovKernelHookingStepKernel (S : HookingSeed V E)
    [Fintype V] [DecidableEq V] (htau : 2 ≤ S.tau0) (hm : 0 < m) (n : ℕ) :
    IsMarkovKernel (hookingStepKernel S htau hm n) :=
  ⟨fun x ↦ isProbabilityMeasure_hookingStepMeasure S htau hm (x ⟨n, Finset.mem_Iic.mpr le_rfl⟩)⟩

/-- Infinite trajectory sample space `∀ n : ℕ, NetworkHistory S m n` of an `m`-ary hooking network.
-/
abbrev NetworkSampleSpace (S : HookingSeed V E) (m : ℕ) : Type u :=
  ∀ n : ℕ, NetworkHistory S m n

/-- Initial length-`0` prefix `(init S m)` on `Finset.Iic 0`. -/
def initPrefix0 (S : HookingSeed V E) (m : ℕ) : Π i : Finset.Iic 0, NetworkHistory S m i :=
  fun i ↦ (Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp i.2)).symm ▸ NetworkHistory.init S m

/-- Canonical Ionescu-Tulcea trajectory probability measure on `NetworkSampleSpace S m` started
at `NetworkHistory.init S m` and evolving via `hookingStepKernel S htau hm`. -/
noncomputable def hookingNetworkMeasure (S : HookingSeed V E) [Fintype V] [DecidableEq V]
    (htau : 2 ≤ S.tau0) (hm : 0 < m) : Measure (NetworkSampleSpace S m) :=
  Kernel.traj (hookingStepKernel S htau hm) 0 (initPrefix0 S m)

theorem hookingNetworkMeasure_def (S : HookingSeed V E) [Fintype V] [DecidableEq V]
    (htau : 2 ≤ S.tau0) (hm : 0 < m) :
    hookingNetworkMeasure S htau hm =
      Kernel.traj (hookingStepKernel S htau hm) 0 (initPrefix0 S m) := by rfl

scoped instance instIsProbabilityMeasureHookingNetworkMeasure (S : HookingSeed V E)
    [Fintype V] [DecidableEq V] (htau : 2 ≤ S.tau0) (hm : 0 < m) :
    IsProbabilityMeasure (hookingNetworkMeasure S htau hm) := by
  rw [hookingNetworkMeasure_def]
  infer_instance

/-- Any observable depending on `ω i` for `i ≤ n` is measurable with respect to
`Filtration.piLE n`. -/
theorem measurable_piLE_of_le {S : HookingSeed V E} {i n : ℕ} (hin : i ≤ n)
    {α : Type*} [MeasurableSpace α] (f : NetworkHistory S m i → α) :
    Measurable[Filtration.piLE n] (fun ω : NetworkSampleSpace S m ↦ f (ω i)) := by
  have hfactor : (fun ω : NetworkSampleSpace S m ↦ f (ω i)) =
      (f ∘ fun x : Π j : Finset.Iic n, NetworkHistory S m j ↦ x ⟨i, Finset.mem_Iic.mpr hin⟩) ∘
        Preorder.frestrictLe (π := NetworkHistory S m) n := rfl
  rw [hfactor]
  let idx : Finset.Iic n := ⟨i, Finset.mem_Iic.mpr hin⟩
  exact ((Measurable.of_discrete (f := f)).comp
    (measurable_pi_apply idx)).comp
      (Measurable.of_comap_le (Filtration.piLE_eq_comap_frestrictLe n).ge)

/-- Almost surely (in fact pointwise) under `hookingNetworkMeasure S htau hm`, the initial state at
age `0` is `NetworkHistory.init S m`. -/
theorem ae_zero_eq_init (S : HookingSeed V E) [Fintype V] [DecidableEq V]
    (htau : 2 ≤ S.tau0) (hm : 0 < m) :
    ∀ᵐ ω ∂hookingNetworkMeasure S htau hm, ω 0 = NetworkHistory.init S m :=
  Filter.Eventually.of_forall fun ω ↦ (ω 0).eq_init

private theorem integral_hookingStepMeasure (S : HookingSeed V E) [Fintype V] [DecidableEq V]
    {n : ℕ} (h : NetworkHistory S m n) (f : NetworkHistory S m (n + 1) → ℝ) :
    ∫ h', f h' ∂hookingStepMeasure S h =
      ((Fintype.card (ActiveVirtualPos h) : ℝ)⁻¹) *
        ∑ pos : ActiveVirtualPos h, f (h.step pos.1 pos.recCount_lt) := by
  have hsum_meas : ∀ (s : Finset (ActiveVirtualPos h)),
      Integrable f (∑ pos ∈ s, Measure.dirac (h.step pos.1 pos.recCount_lt)) ∧
        ∫ h', f h' ∂(∑ pos ∈ s, Measure.dirac (h.step pos.1 pos.recCount_lt)) =
          ∑ pos ∈ s, f (h.step pos.1 pos.recCount_lt) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨integrable_zero_measure, by simp⟩
    | insert a s ha ih =>
      have hdir : Integrable f (Measure.dirac (h.step a.1 a.recCount_lt)) :=
        integrable_dirac (by simp)
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact ⟨hdir.add_measure ih.1,
        by rw [integral_add_measure hdir ih.1, integral_dirac, ih.2]⟩
  rw [hookingStepMeasure, integral_smul_measure, (hsum_meas Finset.univ).2, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul]

/-- Almost-sure stepwise coherence under `hookingNetworkMeasure S htau hm`: at every step `n`,
`(ω (n + 1)).prev = ω n`, the chosen latch color has positive active count in `(ω n).hookingState`,
and `(ω (n + 1)).hookingState` follows `hookingStep S.mult S.hookIdx`. -/
theorem ae_step_hookingState (S : HookingSeed V E) [Fintype V] [DecidableEq V]
    (htau : 2 ≤ S.tau0) (hm : 0 < m) (n : ℕ) :
    ∀ᵐ ω ∂hookingNetworkMeasure S htau hm,
      (ω (n + 1)).prev = ω n ∧
        0 < (ω n).hookingState.activeCount
          (ω (n + 1)).chosenColor.1 (ω (n + 1)).chosenColor.2 ∧
        (ω (n + 1)).hookingState =
          hookingStep S.mult S.hookIdx (ω n).hookingState (ω (n + 1)).chosenColor := by
  let κ := hookingStepKernel S htau hm
  have hprev_ae : ∀ᵐ ω ∂hookingNetworkMeasure S htau hm, (ω (n + 1)).prev = ω n := by
    let B : Set (NetworkSampleSpace S m) := {ω | (ω (n + 1)).prev ≠ ω n}
    have hB_meas : MeasurableSet B := by
      have hm_prev : Measurable (fun ω : NetworkSampleSpace S m ↦ (ω (n + 1)).prev) :=
        (Measurable.of_discrete (f := NetworkHistory.prev)).comp (measurable_pi_apply (n + 1))
      have hm_pair : Measurable (fun ω : NetworkSampleSpace S m ↦ ((ω (n + 1)).prev, ω n)) :=
        hm_prev.prodMk (measurable_pi_apply n)
      exact hm_pair (t := {p : NetworkHistory S m n × NetworkHistory S m n | p.1 ≠ p.2})
        MeasurableSet.of_discrete
    rw [ae_iff]
    change hookingNetworkMeasure S htau hm B = 0
    rw [hookingNetworkMeasure_def, ← Kernel.traj_comp_partialTraj (Nat.zero_le n),
      Kernel.comp_apply' _ _ _ hB_meas]
    refine (lintegral_eq_zero_iff (Kernel.measurable_coe _ hB_meas)).mpr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    let idxN : Finset.Iic n := ⟨n, Finset.mem_Iic.mpr le_rfl⟩
    let h : NetworkHistory S m n := x idxN
    have hsub : B ⊆ {ω : NetworkSampleSpace S m | ω n ≠ h} ∪
        {ω : NetworkSampleSpace S m | (ω (n + 1)).prev ≠ h} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
      exact hω (hnot.2.trans hnot.1.symm)
    have hnull1 : Kernel.traj κ n x {ω : NetworkSampleSpace S m | ω n ≠ h} = 0 := by
      let S_eval : Set (Π i : Finset.Iic n, NetworkHistory S m i) :=
        (fun y : Π i : Finset.Iic n, NetworkHistory S m i ↦ y idxN) ⁻¹'
          {h' : NetworkHistory S m n | h' ≠ h}
      have hm_eval : MeasurableSet S_eval :=
        (measurable_pi_apply idxN) MeasurableSet.of_discrete
      have hpre : {ω : NetworkSampleSpace S m | ω n ≠ h} =
          Preorder.frestrictLe (π := NetworkHistory S m) n ⁻¹' S_eval := rfl
      rw [hpre, ← Measure.map_apply (Preorder.measurable_frestrictLe n) hm_eval,
        ← Kernel.map_apply _ (Preorder.measurable_frestrictLe n),
        Kernel.traj_map_frestrictLe_of_le le_rfl, Kernel.deterministic_apply]
      simp [S_eval, h, idxN]
    have hnull2 : Kernel.traj κ n x {ω : NetworkSampleSpace S m | (ω (n + 1)).prev ≠ h} = 0 := by
      have hpre : {ω : NetworkSampleSpace S m | (ω (n + 1)).prev ≠ h} =
          (fun ω : NetworkSampleSpace S m ↦ ω (n + 1)) ⁻¹'
            {h' : NetworkHistory S m (n + 1) | h'.prev ≠ h} := rfl
      rw [hpre, ← Measure.map_apply (measurable_pi_apply (n + 1)) MeasurableSet.of_discrete,
        ← Kernel.map_apply _ (measurable_pi_apply (n + 1)), Kernel.map_traj_succ_self,
        hookingStepKernel_apply]
      change hookingStepMeasure S h {h' : NetworkHistory S m (n + 1) | h'.prev ≠ h} = 0
      rw [hookingStepMeasure, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        measure_finset_sum_apply, mul_eq_zero]
      right
      refine Finset.sum_eq_zero fun pos _ ↦ ?_
      rw [Measure.dirac_apply' _ MeasurableSet.of_discrete]
      simp
    exact measure_mono_null hsub (measure_union_null hnull1 hnull2)
  filter_upwards [hprev_ae] with ω hprev
  refine ⟨hprev, ?_, ?_⟩
  · rw [← hprev]
    exact NetworkHistory.activeCount_pos_of_recCount_lt
      (ω (n + 1)).prev (ω (n + 1)).chosenLatch (ω (n + 1)).chosenLatch_recCount_lt
  · rw [← hprev]
    conv_lhs => rw [← (ω (n + 1)).step_prev_chosenLatch]
    exact NetworkHistory.hookingState_step hm
      (ω (n + 1)).prev (ω (n + 1)).chosenLatch (ω (n + 1)).chosenLatch_recCount_lt

/-- Almost-sure Pólya urn ball-vector update `(ω (n + 1)).hookingState.virtualVec p =
(ω n).hookingState.virtualVec p + A (ω (n + 1)).chosenColor p` at every step `n`. -/
theorem ae_virtualVec_succ (S : HookingSeed V E) [Fintype V] [DecidableEq V]
    (htau : 2 ≤ S.tau0) (hm : 0 < m) (n : ℕ) :
    ∀ᵐ ω ∂hookingNetworkMeasure S htau hm,
      ∀ p : Fin m × Fin S.numDistinctDegrees,
        (ω (n + 1)).hookingState.virtualVec p =
          (ω n).hookingState.virtualVec p +
            replacementMatrix (R := ℝ) S.mult S.hookIdx m (ω (n + 1)).chosenColor p := by
  filter_upwards [ae_step_hookingState S htau hm n] with ω ⟨_, hc, hstep⟩ p
  rw [hstep]
  have hsub := virtualVec_hookingStep_sub (i := S.hookIdx) S.mult_pos hc p
  rw [Matrix.transpose_apply] at hsub
  linarith

/-- Exact conditional probability of drawing color `c : Fin m × Fin S.numDistinctDegrees` at step
`n + 1` given the history `Filtration.piLE n` up to age `n`:
`𝔼[𝟙_{(ω (n + 1)).chosenColor = c} | ℱₙ] = X_{n, c} / ∑_q X_{n, q}` almost surely. -/
theorem condExp_chosenColor_indicator (S : HookingSeed V E) [Fintype V] [DecidableEq V]
    (htau : 2 ≤ S.tau0) (hm : 0 < m) (n : ℕ) (c : Fin m × Fin S.numDistinctDegrees) :
    (hookingNetworkMeasure S htau hm)[
        fun ω ↦ if (ω (n + 1)).chosenColor = c then (1 : ℝ) else 0 |
          Filtration.piLE n] =ᵐ[hookingNetworkMeasure S htau hm]
      fun ω ↦ (ω n).hookingState.virtualVec c /
        ∑ q : Fin m × Fin S.numDistinctDegrees, (ω n).hookingState.virtualVec q := by
  let f : NetworkHistory S m (n + 1) → ℝ :=
    fun h' ↦ if h'.chosenColor = c then 1 else 0
  have hf_meas : Measurable (fun ω : NetworkSampleSpace S m ↦ f (ω (n + 1))) :=
    (Measurable.of_discrete (f := f)).comp (measurable_pi_apply (n + 1))
  have hf_int : Integrable (fun ω : NetworkSampleSpace S m ↦ f (ω (n + 1)))
      (hookingNetworkMeasure S htau hm) := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp [f]
    split_ifs <;> norm_num
  rw [hookingNetworkMeasure_def]
  filter_upwards [Kernel.condExp_traj (Nat.zero_le n) hf_int] with ω hcond
  rw [hcond]
  have hmap : ∫ y, f (y (n + 1)) ∂Kernel.traj (hookingStepKernel S htau hm) n
      (Preorder.frestrictLe n ω) =
      ∫ h', f h' ∂hookingStepMeasure S (ω n) := by
    have hm_proj : Measurable (fun y : NetworkSampleSpace S m ↦ y (n + 1)) :=
      measurable_pi_apply (n + 1)
    have hpush : (Kernel.traj (hookingStepKernel S htau hm) n (Preorder.frestrictLe n ω)).map
        (fun y ↦ y (n + 1)) = hookingStepMeasure S (ω n) := by
      rw [← Kernel.map_apply _ hm_proj, Kernel.map_traj_succ_self, hookingStepKernel_apply]
      rfl
    rw [← hpush, integral_map hm_proj.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  rw [hmap, integral_hookingStepMeasure]
  have hsum : (∑ pos : ActiveVirtualPos (ω n),
      f ((ω n).step pos.1 pos.recCount_lt)) =
      (ω n).hookingState.virtualVec c := by
    have hterm : ∀ pos : ActiveVirtualPos (ω n),
        f ((ω n).step pos.1 pos.recCount_lt) =
          if ActiveVirtualPos.color pos = c then (1 : ℝ) else 0 := fun _ ↦ rfl
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_filter_activeVirtualPos_color_cast]
  rw [hsum, ← sum_virtualVec_eq_card_activeVirtualPos, inv_mul_eq_div]

end ProbabilityProcess

end Papers.arxiv_2308_03857
