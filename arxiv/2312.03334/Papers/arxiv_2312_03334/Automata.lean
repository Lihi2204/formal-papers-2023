module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hartnick, Merlin Incerti-Medici,
   "Automorphisms of self-similar trees", arXiv:2312.03334, https://arxiv.org/abs/2312.03334.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Quiver.Subquiver
public import Mathlib.Computability.Language
public import Papers.arxiv_2312_03334.Covering

import Mathlib.Combinatorics.Quiver.Arborescence
import Mathlib.Logic.Function.Basic

/-!
# Deterministic Finite Automata, Labelled Coverings, and Path Language Trees

Formalization under standard Lean axioms of Sections 2.1 (automata, edge labellings, and path
labellings) and 2.3 (label-preserving coverings and path language trees) of Tobias Hartnick and
Merlin Incerti-Medici, *Automorphisms of self-similar trees* (`arXiv:2312.03334`).

## Main declarations

* `PartialDFA`, `PartialDFA.eval?`, `PartialDFA.language`, `PartialDFA.stateReached`,
  `PartialDFA.IsReachable`, `PartialDFA.IsReduced`, `PartialDFA.reachableClosure`,
  `PartialDFA.isReduced_reachableClosure`, `PartialDFA.language_reachableClosure_start`:
  partial deterministic finite automata, accepted languages, reached states, reachability,
  reduced automata, and reachable closures `A[q]`.
* `EdgeLabelling`, `IsAdmissibleLabelling`, `canonicalOptionLabelling`, `canonicalLabelling`,
  `PartialDFA.toRootedGraph`, `PartialDFA.inducedLabelling`,
  `PartialDFA.isAdmissibleLabelling_inducedLabelling`,
  `PartialDFA.isConnected_toRootedGraph_iff_isReduced`, `PartialDFA.ofAdmissibleLabelling`,
  `PartialDFA.toRootedGraph_ofAdmissibleLabelling`, `pathLabelling`,
  `pathLabelling_star_injective`:
  admissible edge labellings, the correspondence between partial DFAs and labelled rooted
  directed multigraphs, and path labellings.
* `IsLabelPreserving`, `eq_of_isLabelPreserving_of_obj_eq`, `existsUnique_lift_labelling`,
  `PathLanguageTree`, `isTree_pathLanguageTree`, `pathLanguageTreeProj`,
  `isLabelPreserving_pathLanguageTreeProj`, `isCovering_pathLanguageTreeProj`,
  `universalCoverEquivPathLanguageTree`:
  label-preserving graph morphisms, unique lifting of admissible labellings along coverings, the
  path language tree `T_A`, and its isomorphism with the universal covering tree of `A`.

## Source correspondence

* Section 2.1 (Graphs and automata):
  - Definition (DFA and regular language): `PartialDFA`, `PartialDFA.eval?`,
    `PartialDFA.language`, `PartialDFA.stateReached`.
  - Definition (Edge labelling & admissible labelling): `EdgeLabelling`, `IsAdmissibleLabelling`.
  - Example (Canonical labelling): `canonicalOptionLabelling`, `canonicalLabelling`.
  - Example `\label{AutoGraph}`: `PartialDFA.toRootedGraph`, `PartialDFA.inducedLabelling`,
    `PartialDFA.isAdmissibleLabelling_inducedLabelling`, `PartialDFA.ofAdmissibleLabelling`,
    `PartialDFA.toRootedGraph_ofAdmissibleLabelling`.
  - Definition & Construction (Reachable closure): `PartialDFA.IsReachable`,
    `PartialDFA.IsReduced`, `PartialDFA.isConnected_toRootedGraph_iff_isReduced`,
    `PartialDFA.reachableClosure`, `PartialDFA.isReduced_reachableClosure`,
    `PartialDFA.language_reachableClosure_start`.
  - Remark (Path labelling), equations `\eqref{Paths}` and `\eqref{Lang1}`: `pathLabelling`,
    `totalLabelling_injective`, `pathTriple_injective`, `pathLabelling_star_injective`.
* Section 2.3 (Coverings of automata):
  - Definition (Label-preserving morphism): `IsLabelPreserving`.
  - Remark (Label preserving morphisms): `eq_of_isLabelPreserving_of_obj_eq`.
  - Proposition `\label{ColorLift}`: `existsUnique_lift_labelling`.
  - Example `\label{LUC}` & Example `\label{PLT}`: `PathLanguageTree`, `isTree_pathLanguageTree`,
    `pathLanguageTreeProj`, `isLabelPreserving_pathLanguageTreeProj`,
    `isCovering_pathLanguageTreeProj`, `universalCoverEquivPathLanguageTree`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_03334

universe u v w u₁ v₁ u₂ v₂

/-! ### Partial DFAs and reachable closure (Section 2.1) -/

/-- A deterministic finite (partial) automaton `A = (Q, δ, ε)` over an alphabet `Σ`, consisting
of a state type `Q`, a partial transition function `step : Q → Alph → Option Q`, and an initial
state `start : Q`. -/
@[ext]
structure PartialDFA (Q : Type u) (Alph : Type v) : Type (max u v) where
  /-- The partial transition function. -/
  step : Q → Alph → Option Q
  /-- The initial state. -/
  start : Q

namespace PartialDFA

section

variable {Q : Type u} {Alph : Type v}

/-- Evaluate a partial DFA from a given state `q` along a word `w : List Alph`. -/
def eval? (A : PartialDFA Q Alph) : Q → List Alph → Option Q
  | q, [] => some q
  | q, a :: w => (A.step q a).bind fun q' ↦ A.eval? q' w

@[simp, grind =]
theorem eval?_nil (A : PartialDFA Q Alph) (q : Q) : A.eval? q [] = some q := rfl

@[simp, grind =]
theorem eval?_cons (A : PartialDFA Q Alph) (q : Q) (a : Alph) (w : List Alph) :
    A.eval? q (a :: w) = (A.step q a).bind fun q' ↦ A.eval? q' w := rfl

@[grind =]
theorem eval?_singleton (A : PartialDFA Q Alph) (q : Q) (a : Alph) :
    A.eval? q [a] = A.step q a := by rw [eval?_cons]; cases A.step q a <;> rfl

theorem eval?_append (A : PartialDFA Q Alph) (q : Q) (u w : List Alph) :
    A.eval? q (u ++ w) = (A.eval? q u).bind fun q' ↦ A.eval? q' w := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    simp only [List.cons_append, eval?_cons]
    cases h : A.step q a with
    | none => rfl
    | some q' => exact ih q'

@[simp, grind =]
theorem eval?_append_singleton (A : PartialDFA Q Alph) (q : Q) (u : List Alph) (a : Alph) :
    A.eval? q (u ++ [a]) = (A.eval? q u).bind fun q' ↦ A.step q' a := by
  rw [eval?_append]; simp only [eval?_singleton]

/-- The language `L_A ⊆ Σ*` accepted by a partial DFA `A`, consisting of all words for which
evaluation from `A.start` succeeds. -/
def language (A : PartialDFA Q Alph) : Language Alph :=
  { w | (A.eval? A.start w).isSome }

@[simp, grind =]
theorem mem_language_iff (A : PartialDFA Q Alph) (w : List Alph) :
    w ∈ A.language ↔ (A.eval? A.start w).isSome := Iff.rfl

theorem nil_mem_language (A : PartialDFA Q Alph) : [] ∈ A.language := rfl

theorem prefix_mem_language {A : PartialDFA Q Alph} {u w : List Alph} (h : u ++ w ∈ A.language) :
    u ∈ A.language := by
  rw [mem_language_iff, eval?_append] at h
  cases hu : A.eval? A.start u with
  | none => simp [hu] at h
  | some _ => simp [hu]

/-- The state `q(w) ∈ Q` reached from `A.start` after reading an accepted word
`w ∈ A.language`. -/
def stateReached (A : PartialDFA Q Alph) (w : List Alph) (hw : w ∈ A.language) : Q :=
  Option.get (A.eval? A.start w) hw

@[simp]
theorem eval?_eq_some_stateReached (A : PartialDFA Q Alph) (w : List Alph) (hw : w ∈ A.language) :
    A.eval? A.start w = some (A.stateReached w hw) := (Option.some_get hw).symm

theorem stateReached_eq_of_eval? {A : PartialDFA Q Alph} {w : List Alph} {q : Q}
    (h : A.eval? A.start w = some q) (hw : w ∈ A.language := Option.isSome_iff_exists.mpr ⟨q, h⟩) :
    A.stateReached w hw = q :=
  Option.some.inj ((eval?_eq_some_stateReached A w hw).symm.trans h)

@[simp, grind =]
theorem stateReached_nil (A : PartialDFA Q Alph) (hw : [] ∈ A.language := A.nil_mem_language) :
    A.stateReached [] hw = A.start := rfl

theorem step_stateReached_of_append_singleton {A : PartialDFA Q Alph} {u : List Alph} {a : Alph}
    (hua : u ++ [a] ∈ A.language) (hu : u ∈ A.language := prefix_mem_language hua) :
    A.step (A.stateReached u hu) a = some (A.stateReached (u ++ [a]) hua) := by
  have hev := eval?_eq_some_stateReached A (u ++ [a]) hua
  rw [eval?_append_singleton, eval?_eq_some_stateReached A u hu] at hev
  exact hev

theorem mem_language_append_singleton_iff (A : PartialDFA Q Alph) (u : List Alph)
    (hu : u ∈ A.language) (a : Alph) :
    u ++ [a] ∈ A.language ↔ (A.step (A.stateReached u hu) a).isSome := by
  rw [mem_language_iff, eval?_append_singleton, eval?_eq_some_stateReached A u hu]
  rfl

/-- State `q'` is reachable from `q` in `A` if some finite word leads from `q` to `q'`. -/
def IsReachable (A : PartialDFA Q Alph) (q q' : Q) : Prop :=
  ∃ w : List Alph, A.eval? q w = some q'

theorem isReachable_refl (A : PartialDFA Q Alph) (q : Q) : A.IsReachable q q :=
  ⟨[], rfl⟩

theorem isReachable_trans {A : PartialDFA Q Alph} {q₁ q₂ q₃ : Q}
    (h₁ : A.IsReachable q₁ q₂) (h₂ : A.IsReachable q₂ q₃) : A.IsReachable q₁ q₃ := by
  obtain ⟨w₁, hw₁⟩ := h₁
  obtain ⟨w₂, hw₂⟩ := h₂
  exact ⟨w₁ ++ w₂, by rw [eval?_append, hw₁]; exact hw₂⟩

/-- A partial DFA `A` is reduced if every state is reachable from `A.start`. -/
def IsReduced (A : PartialDFA Q Alph) : Prop :=
  ∀ q : Q, A.IsReachable A.start q

/-- The reachable closure `A[q]` of a state `q` in `A`, obtained by restricting states to those
reachable from `q` and setting the initial state to `q`. -/
def reachableClosure (A : PartialDFA Q Alph) (q : Q) :
    PartialDFA { q' : Q // A.IsReachable q q' } Alph where
  step s a :=
    match h : A.step s.1 a with
    | none => none
    | some q'' => some ⟨q'', A.isReachable_trans s.2 ⟨[a], by simpa using h⟩⟩
  start := ⟨q, A.isReachable_refl q⟩

private theorem map_eval?_reachableClosure (A : PartialDFA Q Alph) (q : Q)
    (s : { q' : Q // A.IsReachable q q' }) (w : List Alph) :
    ((A.reachableClosure q).eval? s w).map Subtype.val = A.eval? s.1 w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    rw [eval?_cons, eval?_cons]
    dsimp only [reachableClosure]
    split
    · rename_i h
      change none = (A.step s.1 a).bind (fun q' ↦ A.eval? q' w)
      rw [h]; rfl
    · rename_i q'' h
      exact (ih _).trans (by dsimp only; rw [h]; rfl)

/-- The reachable closure `A[q]` is always a reduced partial DFA. -/
theorem isReduced_reachableClosure (A : PartialDFA Q Alph) (q : Q) :
    (A.reachableClosure q).IsReduced := by
  rintro ⟨q', w, hw⟩
  refine ⟨w, Option.map_injective Subtype.val_injective ?_⟩
  rw [map_eval?_reachableClosure]
  exact hw

/-- The reachable closure `A[A.start]` accepts the exact same language as `A`. -/
theorem language_reachableClosure_start (A : PartialDFA Q Alph) :
    (A.reachableClosure A.start).language = A.language := by
  ext w
  rw [mem_language_iff, mem_language_iff, ← Option.isSome_map (f := Subtype.val),
    map_eval?_reachableClosure]
  rfl

end

end PartialDFA

/-! ### Edge labellings and graph-automaton correspondence (Section 2.1) -/

/-- An edge labelling of a rooted directed multigraph `A` over an alphabet `Alph`. -/
abbrev EdgeLabelling (A : RootedGraph.{u, v}) (Alph : Type w) : Type (max u v w) :=
  Quiver.Total A → Alph

/-- An edge labelling `ℓ` of `A` is admissible if its restriction to the outgoing edges of
every vertex `q : A` is injective. -/
def IsAdmissibleLabelling (A : RootedGraph.{u, v}) {Alph : Type w}
    (ℓ : EdgeLabelling A Alph) : Prop :=
  ∀ q : A, Function.Injective (fun s : Quiver.Star q ↦ ℓ ⟨q, s.1, s.2⟩)

theorem IsAdmissibleLabelling.star_eq_of_eq {A : RootedGraph.{u, v}} {Alph : Type w}
    {ℓ : EdgeLabelling A Alph} (hℓ : IsAdmissibleLabelling A ℓ) {q : A}
    {s₁ s₂ : Quiver.Star q} (h : ℓ ⟨q, s₁.1, s₁.2⟩ = ℓ ⟨q, s₂.1, s₂.2⟩) : s₁ = s₂ :=
  hℓ q h

/-- Canonical admissible labelling of any rooted graph `A` into `Option (Quiver.Total A)`,
which is always inhabited even when `A` has no edges. -/
def canonicalOptionLabelling (A : RootedGraph.{u, v}) :
    EdgeLabelling A (Option (Quiver.Total A)) :=
  some

/-- `canonicalOptionLabelling A` is always an admissible labelling. -/
theorem isAdmissibleLabelling_canonicalOptionLabelling (A : RootedGraph.{u, v}) :
    IsAdmissibleLabelling A (canonicalOptionLabelling A) := by
  intro q ⟨v₁, e₁⟩ ⟨v₂, e₂⟩ h
  cases Option.some.inj h
  rfl

/-- Canonical admissible labelling of a rooted graph `A` into `Quiver.Total A`. -/
def canonicalLabelling (A : RootedGraph.{u, v}) :
    EdgeLabelling A (Quiver.Total A) :=
  id

/-- `canonicalLabelling A` is an admissible labelling. -/
theorem isAdmissibleLabelling_canonicalLabelling (A : RootedGraph.{u, v}) :
    IsAdmissibleLabelling A (canonicalLabelling A) := by
  intro q ⟨v₁, e₁⟩ ⟨v₂, e₂⟩ h
  cases h
  rfl

namespace PartialDFA

section

variable {Q : Type u} {Alph : Type v}

/-- The underlying rooted directed multigraph of a partial DFA `A`, with vertex type `Q`, root
`A.start`, and arrows `q ⟶ q'` given by `{ a : Alph // A.step q a = some q' }`. -/
def toRootedGraph (A : PartialDFA Q Alph) : RootedGraph.{u, v} where
  V := Q
  quiver := ⟨fun q q' ↦ { a : Alph // A.step q a = some q' }⟩
  root := A.start

@[simp, grind =]
theorem toRootedGraph_root (A : PartialDFA Q Alph) : A.toRootedGraph.root = A.start :=
  rfl

/-- The edge labelling of `A.toRootedGraph` induced by the transition labels of `A`. -/
def inducedLabelling (A : PartialDFA Q Alph) : EdgeLabelling A.toRootedGraph Alph :=
  fun e ↦ e.hom.1

@[simp, grind =]
theorem inducedLabelling_apply (A : PartialDFA Q Alph) (e : Quiver.Total A.toRootedGraph) :
    A.inducedLabelling e = e.hom.1 :=
  rfl

/-- The induced labelling of a partial DFA is always admissible. -/
theorem isAdmissibleLabelling_inducedLabelling (A : PartialDFA Q Alph) :
    IsAdmissibleLabelling A.toRootedGraph A.inducedLabelling := by
  intro q ⟨q₁, a₁, h₁⟩ ⟨q₂, a₂, h₂⟩ ha
  change a₁ = a₂ at ha
  subst ha
  obtain rfl : q₁ = q₂ := Option.some.inj (h₁.symm.trans h₂)
  rfl

/-- Word read along a directed path in `A.toRootedGraph`. -/
def toWord (A : PartialDFA Q Alph) {q : A.toRootedGraph} :
    ∀ {q' : A.toRootedGraph}, Quiver.Path q q' → List Alph
  | _, .nil => []
  | _, .cons p e => A.toWord p ++ [e.1]

@[simp, grind =]
theorem toWord_nil (A : PartialDFA Q Alph) (q : A.toRootedGraph) :
    A.toWord (.nil : Quiver.Path q q) = [] := rfl

@[simp, grind =]
theorem toWord_cons (A : PartialDFA Q Alph) {q q₁ q₂ : A.toRootedGraph}
    (p : Quiver.Path q q₁) (e : q₁ ⟶ q₂) :
    A.toWord (p.cons e) = A.toWord p ++ [e.1] := rfl

theorem toWord_comp (A : PartialDFA Q Alph) {q₁ q₂ : A.toRootedGraph}
    (p : Quiver.Path q₁ q₂) :
    ∀ {q₃ : A.toRootedGraph} (r : Quiver.Path q₂ q₃),
      A.toWord (p.comp r) = A.toWord p ++ A.toWord r
  | _, .nil => by simp
  | _, .cons r e => by
    rw [Quiver.Path.comp_cons, toWord_cons, toWord_cons, toWord_comp A p r, List.append_assoc]

theorem eval?_toWord (A : PartialDFA Q Alph) {q : A.toRootedGraph} :
    ∀ {q' : A.toRootedGraph} (p : Quiver.Path q q'),
      A.eval? q (A.toWord p) = some q'
  | _, .nil => rfl
  | _, .cons p e =>
    (eval?_append_singleton A q (A.toWord p) e.1).trans (by rw [eval?_toWord A p]; exact e.2)

/-- Directed path in `A.toRootedGraph` determined by a word `w` with `A.eval? q w = some q'`. -/
def ofWord (A : PartialDFA Q Alph) :
    ∀ (q : A.toRootedGraph) (w : List Alph) {q' : A.toRootedGraph},
      A.eval? q w = some q' → Quiver.Path q q'
  | q, [], _, hw => Quiver.Path.nil.cast rfl (Option.some.inj hw)
  | q, a :: w, q', hw =>
    match h : A.step q a with
    | none => False.elim (by simp [eval?, h] at hw)
    | some q₁ =>
      have hw' : A.eval? q₁ w = some q' := by simpa [eval?, h] using hw
      (Quiver.Hom.toPath (⟨a, h⟩ : q ⟶ (q₁ : A.toRootedGraph))).comp (A.ofWord q₁ w hw')

private theorem ofWord_cons (A : PartialDFA Q Alph) (q q₁ q' : A.toRootedGraph) (a : Alph)
    (w : List Alph) (h : A.step q a = some q₁) (hw' : A.eval? q₁ w = some q')
    (hw : A.eval? q (a :: w) = some q') :
    A.ofWord q (a :: w) hw =
      (Quiver.Hom.toPath (⟨a, h⟩ : q ⟶ q₁)).comp (A.ofWord q₁ w hw') := by
  conv_lhs => unfold ofWord
  split
  · rename_i h'; exact absurd (h'.symm.trans h) (by simp)
  · rename_i q₂ h'
    obtain rfl : q₂ = q₁ := Option.some.inj (h'.symm.trans h)
    rfl

@[simp]
theorem toWord_ofWord (A : PartialDFA Q Alph) (q : A.toRootedGraph) (w : List Alph)
    {q' : A.toRootedGraph} (hw : A.eval? q w = some q') :
    A.toWord (A.ofWord q w hw) = w := by
  induction w generalizing q with
  | nil =>
    obtain rfl : q = q' := Option.some.inj hw
    rfl
  | cons a w ih =>
    cases h : A.step q a with
    | none => simp [eval?, h] at hw
    | some q₁ =>
      let q₁' : A.toRootedGraph := q₁
      have hw' : A.eval? q₁' w = some q' := by simpa [eval?, h] using hw
      rw [ofWord_cons A q q₁' q' a w h hw' hw, toWord_comp, ih]
      rfl

private theorem ofWord_append_singleton (A : PartialDFA Q Alph) :
    ∀ (u : List Alph) (q q₁ q' : A.toRootedGraph) (a : Alph) (hu : A.eval? q u = some q₁)
      (hstep : A.step q₁ a = some q')
      (hua : A.eval? q (u ++ [a]) = some q' :=
        (eval?_append_singleton A q u a).trans (by rw [hu]; exact hstep)),
      A.ofWord q (u ++ [a]) hua = (A.ofWord q u hu).cons (⟨a, hstep⟩ : q₁ ⟶ q')
  | [], q, q₁, q', a, hu, hstep, hua => by
    obtain rfl : q = q₁ := Option.some.inj hu
    exact (ofWord_cons A q q' q' a [] hstep rfl hua).trans rfl
  | b :: u, q, q₁, q', a, hu, hstep, hua => by
    cases h : A.step q b with
    | none => simp [eval?, h] at hu
    | some q₀ =>
      let q₀' : A.toRootedGraph := q₀
      have hu' : A.eval? q₀' u = some q₁ := by simpa [eval?, h] using hu
      have hua' : A.eval? q₀' (u ++ [a]) = some q' :=
        (eval?_append_singleton A q₀' u a).trans (by rw [hu']; exact hstep)
      have ih := ofWord_append_singleton A u q₀' q₁ q' a hu' hstep hua'
      exact (ofWord_cons A q q₀' q' b (u ++ [a]) h hua' hua).trans
        (by rw [ofWord_cons A q q₀' q₁ b u h hu' hu, ih]; rfl)

@[simp]
theorem ofWord_toWord (A : PartialDFA Q Alph) {q : A.toRootedGraph} :
    ∀ {q' : A.toRootedGraph} (p : Quiver.Path q q'),
      A.ofWord q (A.toWord p) (A.eval?_toWord p) = p
  | _, .nil => rfl
  | _, .cons p e =>
    (ofWord_append_singleton A (A.toWord p) q _ _ e.1 (A.eval?_toWord p) e.2
      (A.eval?_toWord (p.cons e))).trans (congrArg (Quiver.Path.cons · e) (ofWord_toWord A p))

/-- A partial DFA `A` is reduced if and only if its underlying rooted graph `A.toRootedGraph` is
connected. -/
theorem isConnected_toRootedGraph_iff_isReduced (A : PartialDFA Q Alph) :
    IsConnected A.toRootedGraph ↔ A.IsReduced := by
  refine ⟨fun h q ↦ ?_, fun h q ↦ ?_⟩
  · obtain ⟨p⟩ := h q
    exact ⟨A.toWord p, A.eval?_toWord p⟩
  · obtain ⟨w, hw⟩ := h q
    exact ⟨A.ofWord A.start w hw⟩

/-- Construct a partial DFA on the vertex set of a rooted graph `A` from an edge labelling `ℓ`. -/
noncomputable def ofAdmissibleLabelling (A : RootedGraph.{u, v}) {Alph : Type w}
    (ℓ : EdgeLabelling A Alph) : PartialDFA A Alph where
  step q a := by
    classical
    exact if h : ∃ s : Quiver.Star q, ℓ ⟨q, s.1, s.2⟩ = a then some h.choose.1 else none
  start := A.root

/-- Recovering a partial DFA from its underlying rooted graph and induced labelling returns `A`. -/
theorem ofAdmissibleLabelling_inducedLabelling (A : PartialDFA Q Alph) :
    ofAdmissibleLabelling A.toRootedGraph A.inducedLabelling = A := by
  refine PartialDFA.ext (funext fun q ↦ funext fun a ↦ ?_) rfl
  classical
  dsimp only [ofAdmissibleLabelling]
  split_ifs with h
  · have hlab : h.choose.2.1 = a := h.choose_spec
    have ha' : A.step q h.choose.2.1 = some h.choose.1 := h.choose.2.2
    rw [hlab] at ha'
    exact ha'.symm
  · cases hstep : A.step q a with
    | none => rfl
    | some q' => exact False.elim (h ⟨⟨q', ⟨a, hstep⟩⟩, rfl⟩)

theorem exists_star_of_ofAdmissibleLabelling_step {A : RootedGraph.{u, v}}
    {Alph : Type w} {ℓ : EdgeLabelling A Alph} {q q' : A} {a : Alph}
    (ha : (ofAdmissibleLabelling A ℓ).step q a = some q') :
    ∃ s : @Quiver.Star A A.quiver q, ℓ ⟨q, s.1, s.2⟩ = a := by
  classical
  have ha' : (if h : ∃ s : Quiver.Star q, ℓ ⟨q, s.1, s.2⟩ = a then some h.choose.1 else none) =
      some q' := ha
  split_ifs at ha' with h
  exact h

theorem hq'_of_ofAdmissibleLabelling_step {A : RootedGraph.{u, v}}
    {Alph : Type w} {ℓ : EdgeLabelling A Alph} {q q' : A} {a : Alph}
    (ha : (ofAdmissibleLabelling A ℓ).step q a = some q')
    (hex : ∃ s : @Quiver.Star A A.quiver q, ℓ ⟨q, s.1, s.2⟩ = a) :
    hex.choose.1 = q' := by
  classical
  have ha' : (if h : ∃ s : Quiver.Star q, ℓ ⟨q, s.1, s.2⟩ = a then some h.choose.1 else none) =
      some q' := ha
  rw [dite_eq_left hex] at ha'
  exact Option.some.inj ha'

theorem ofAdmissibleLabelling_step_self (A : RootedGraph.{u, v}) {Alph : Type w}
    (ℓ : EdgeLabelling A Alph) (hℓ : IsAdmissibleLabelling A ℓ) {q q' : A} (e : q ⟶ q') :
    (ofAdmissibleLabelling A ℓ).step q (ℓ ⟨q, q', e⟩) = some q' := by
  classical
  have hex : ∃ s : Quiver.Star q, ℓ ⟨q, s.1, s.2⟩ = ℓ ⟨q, q', e⟩ := ⟨⟨q', e⟩, rfl⟩
  have hchoose : hex.choose = ⟨q', e⟩ := hℓ.star_eq_of_eq hex.choose_spec
  change (if h : ∃ s : Quiver.Star q, ℓ ⟨q, s.1, s.2⟩ = ℓ ⟨q, q', e⟩ then
    some h.choose.1 else none) = some q'
  rw [dite_eq_left hex, hchoose]

theorem homOfEq_star_eq {A : RootedGraph.{u, v}} {q q' w : A}
    (s : @Quiver.Star A A.quiver q) (hs : s.1 = q') (f : q ⟶ w) (hw : w = q')
    (h : s = ⟨w, f⟩) :
    (Quiver.homOfEq s.2 rfl hs : id q ⟶ id q') = Quiver.homOfEq f rfl hw := by
  subst h; rfl

theorem invHom_map_homOfEq_star {A : RootedGraph.{u, v}} {Alph : Type w}
    (ℓ : EdgeLabelling A Alph) {q q' : A} (s : @Quiver.Star A A.quiver q) (hs : s.1 = q') :
    ℓ ⟨id q, id q', (Quiver.homOfEq s.2 rfl hs : id q ⟶ id q')⟩ = ℓ ⟨q, s.1, s.2⟩ := by
  cases hs; rfl

/-- Forward rooted graph morphism from `(ofAdmissibleLabelling A ℓ).toRootedGraph` to `A`. -/
noncomputable def toRootedGraphOfAdmissibleLabellingHom (A : RootedGraph.{u, v})
    {Alph : Type w} (ℓ : EdgeLabelling A Alph) :
    (ofAdmissibleLabelling A ℓ).toRootedGraph →rq A where
  toPrefunctor :=
    { obj := id
      map := fun {_ _} ⟨_, ha⟩ ↦
        Quiver.homOfEq (exists_star_of_ofAdmissibleLabelling_step ha).choose.2 rfl
          (hq'_of_ofAdmissibleLabelling_step ha _) }
  map_root := rfl

/-- When `ℓ` is an admissible edge labelling of `A`, the underlying rooted graph of
`ofAdmissibleLabelling A ℓ` is canonically isomorphic to `A`. -/
noncomputable def toRootedGraph_ofAdmissibleLabelling (A : RootedGraph.{u, v}) {Alph : Type w}
    (ℓ : EdgeLabelling A Alph) (hℓ : IsAdmissibleLabelling A ℓ) :
    (ofAdmissibleLabelling A ℓ).toRootedGraph ≃rq A where
  toRootedHom := toRootedGraphOfAdmissibleLabellingHom A ℓ
  invRootedHom :=
    { toPrefunctor :=
        { obj := id
          map := fun {q q'} e ↦ ⟨ℓ ⟨q, q', e⟩, ofAdmissibleLabelling_step_self A ℓ hℓ e⟩ }
      map_root := rfl }
  left_inv := RootedHom.ext' (fun _ ↦ rfl) fun q q' ⟨a, ha⟩ ↦ by
    apply Subtype.ext
    exact (invHom_map_homOfEq_star ℓ _ _).trans
      (exists_star_of_ofAdmissibleLabelling_step ha).choose_spec
  right_inv := RootedHom.ext' (fun _ ↦ rfl) fun q q' e ↦
    homOfEq_star_eq _ _ e rfl
      (hℓ.star_eq_of_eq
        (exists_star_of_ofAdmissibleLabelling_step
          (ofAdmissibleLabelling_step_self A ℓ hℓ e)).choose_spec)

end

end PartialDFA

/-- Extension of an edge labelling `ℓ` of `A` to finite directed paths `Quiver.Path u v`. -/
def pathLabelling {A : RootedGraph.{u, v}} {Alph : Type w} (ℓ : EdgeLabelling A Alph)
    {u : A} : ∀ {v : A}, Quiver.Path u v → List Alph
  | _, .nil => []
  | _, .cons p e => pathLabelling ℓ p ++ [ℓ ⟨_, _, e⟩]

@[simp, grind =]
theorem pathLabelling_nil {A : RootedGraph.{u, v}} {Alph : Type w} (ℓ : EdgeLabelling A Alph)
    (u : A) : pathLabelling ℓ (.nil : Quiver.Path u u) = [] := rfl

@[simp, grind =]
theorem pathLabelling_cons {A : RootedGraph.{u, v}} {Alph : Type w} (ℓ : EdgeLabelling A Alph)
    {u v w : A} (p : Quiver.Path u v) (e : v ⟶ w) :
    pathLabelling ℓ (p.cons e) = pathLabelling ℓ p ++ [ℓ ⟨v, w, e⟩] := rfl

@[simp, grind =]
theorem pathLabelling_toPath {A : RootedGraph.{u, v}} {Alph : Type w} (ℓ : EdgeLabelling A Alph)
    {u v : A} (e : u ⟶ v) : pathLabelling ℓ e.toPath = [ℓ ⟨u, v, e⟩] := rfl

theorem pathLabelling_comp {A : RootedGraph.{u, v}} {Alph : Type w} (ℓ : EdgeLabelling A Alph)
    {u v : A} (p : Quiver.Path u v) :
    ∀ {w : A} (q : Quiver.Path v w),
      pathLabelling ℓ (p.comp q) = pathLabelling ℓ p ++ pathLabelling ℓ q
  | _, .nil => by simp
  | _, .cons q e => by
    rw [Quiver.Path.comp_cons, pathLabelling_cons, pathLabelling_cons,
      pathLabelling_comp ℓ p q, List.append_assoc]

@[simp, grind =]
theorem length_pathLabelling {A : RootedGraph.{u, v}} {Alph : Type w} (ℓ : EdgeLabelling A Alph)
    {u : A} : ∀ {v : A} (p : Quiver.Path u v), (pathLabelling ℓ p).length = p.length
  | _, .nil => rfl
  | _, .cons p _ => by simp [length_pathLabelling ℓ p]

@[simp]
theorem pathLabelling_cast {A : RootedGraph.{u, v}} {Alph : Type w} (ℓ : EdgeLabelling A Alph)
    {u₁ u₂ v₁ v₂ : A} (hu : u₁ = u₂) (hv : v₁ = v₂) (p : Quiver.Path u₁ v₁) :
    pathLabelling ℓ (p.cast hu hv) = pathLabelling ℓ p := by subst hu hv; rfl

@[simp]
theorem pathLabelling_inducedLabelling {Q : Type u} {Alph : Type v} (A : PartialDFA Q Alph)
    {q : A.toRootedGraph} : ∀ {q' : A.toRootedGraph} (p : Quiver.Path q q'),
      pathLabelling A.inducedLabelling p = A.toWord p
  | _, .nil => rfl
  | _, .cons p _ => by simp [pathLabelling_inducedLabelling A p]

/-- For an admissible edge labelling `ℓ` and any vertex `q : A`, the extended path labelling
map `Quiver.PathStar q → List Alph` is injective. -/
theorem pathLabelling_star_injective {A : RootedGraph.{u, v}} {Alph : Type w}
    {ℓ : EdgeLabelling A Alph} (hℓ : IsAdmissibleLabelling A ℓ) (q : A) :
    Function.Injective (fun x : Quiver.PathStar q ↦ pathLabelling ℓ x.2) := by
  rintro ⟨v₁, p₁⟩ ⟨v₂, p₂⟩ h
  induction p₁ generalizing v₂ p₂ with
  | nil =>
    cases p₂ with
    | nil => rfl
    | cons p₂' e₂ => simp at h
  | cons p₁' e₁ ih =>
    cases p₂ with
    | nil => simp at h
    | cons p₂' e₂ =>
      simp only [pathLabelling_cons] at h
      have hlen : (pathLabelling ℓ p₁').length = (pathLabelling ℓ p₂').length := by
        have h1 := congrArg List.length h
        simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at h1
        exact h1
      obtain ⟨hp, he⟩ := List.append_inj h hlen
      obtain ⟨rfl, hp'⟩ := Sigma.mk.inj_iff.mp (ih _ _ hp)
      obtain rfl := eq_of_heq hp'
      have hstar : (⟨_, e₁⟩ : Quiver.Star _) = ⟨_, e₂⟩ :=
        hℓ.star_eq_of_eq (List.singleton_inj.mp he)
      rcases Sigma.mk.inj_iff.mp hstar with ⟨rfl, he'⟩
      obtain rfl := eq_of_heq he'
      rfl

/-- For an admissible edge labelling `ℓ`, assigning `(e.left, ℓ e, e.right)` to each edge
`e : Quiver.Total A` is injective. -/
theorem totalLabelling_injective {A : RootedGraph.{u, v}} {Alph : Type w}
    {ℓ : EdgeLabelling A Alph} (hℓ : IsAdmissibleLabelling A ℓ) :
    Function.Injective (fun e : Quiver.Total A ↦ (e.left, ℓ e, e.right)) := by
  rintro ⟨u₁, v₁, e₁⟩ ⟨u₂, v₂, e₂⟩ h
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, hlab, rfl⟩
  have hstar : (⟨v₁, e₁⟩ : Quiver.Star u₁) = ⟨v₁, e₂⟩ := hℓ.star_eq_of_eq hlab
  obtain rfl := eq_of_heq (Sigma.mk.inj_iff.mp hstar).2
  rfl

/-- For an admissible edge labelling `ℓ`, assigning `(u, pathLabelling ℓ p, v)` to each path
`p : Quiver.Path u v` is injective. -/
theorem pathTriple_injective {A : RootedGraph.{u, v}} {Alph : Type w}
    {ℓ : EdgeLabelling A Alph} (hℓ : IsAdmissibleLabelling A ℓ) :
    Function.Injective
      (fun x : Σ u v : A, Quiver.Path u v ↦ (x.1, pathLabelling ℓ x.2.2, x.2.1)) := by
  rintro ⟨u₁, v₁, p₁⟩ ⟨u₂, v₂, p₂⟩ h
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, hlab, rfl⟩
  have hstar : (⟨v₁, p₁⟩ : Quiver.PathStar u₁) = ⟨v₁, p₂⟩ :=
    pathLabelling_star_injective hℓ u₁ hlab
  obtain rfl := eq_of_heq (Sigma.mk.inj_iff.mp hstar).2
  rfl

/-! ### Coverings of automata and path language tree (Section 2.3) -/

/-- A morphism `p : A →rq B` between edge-labelled rooted graphs is label-preserving if
`ℓB (p e) = ℓA e` for every directed edge `e` of `A`. -/
def IsLabelPreserving {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    {Alph : Type w} (ℓA : EdgeLabelling A Alph) (ℓB : EdgeLabelling B Alph)
    (p : A →rq B) : Prop :=
  ∀ {u v : A} (e : u ⟶ v), ℓB ⟨p.obj u, p.obj v, p.map e⟩ = ℓA ⟨u, v, e⟩

/-- For an admissible edge labelling `ℓ` of `A`, the canonical isomorphism
`toRootedGraph_ofAdmissibleLabelling A ℓ hℓ` is label-preserving. -/
theorem isLabelPreserving_toRootedGraph_ofAdmissibleLabelling (A : RootedGraph.{u, v})
    {Alph : Type w} (ℓ : EdgeLabelling A Alph) (_hℓ : IsAdmissibleLabelling A ℓ) :
    IsLabelPreserving (PartialDFA.ofAdmissibleLabelling A ℓ).inducedLabelling ℓ
      (PartialDFA.toRootedGraph_ofAdmissibleLabelling A ℓ _hℓ).toRootedHom := by
  intro u v ⟨a, ha⟩
  let hex := PartialDFA.exists_star_of_ofAdmissibleLabelling_step ha
  have hq' : hex.choose.1 = v := PartialDFA.hq'_of_ofAdmissibleLabelling_step ha hex
  change ℓ ⟨id u, id v, (@Quiver.homOfEq A A.quiver _ _ _ _ hex.choose.2 rfl hq')⟩ = a
  exact (PartialDFA.invHom_map_homOfEq_star ℓ hex.choose hq').trans hex.choose_spec

theorem pathLabelling_mapPath_of_isLabelPreserving {A : RootedGraph.{u₁, v₁}}
    {B : RootedGraph.{u₂, v₂}} {Alph : Type w} {ℓA : EdgeLabelling A Alph}
    {ℓB : EdgeLabelling B Alph} {p : A →rq B} (hp : IsLabelPreserving ℓA ℓB p)
    {u : A} : ∀ {v : A} (γ : Quiver.Path u v),
      pathLabelling ℓB (p.toPrefunctor.mapPath γ) = pathLabelling ℓA γ
  | _, .nil => rfl
  | _, .cons γ e => by
    rw [Prefunctor.mapPath_cons, pathLabelling_cons, pathLabelling_cons,
      pathLabelling_mapPath_of_isLabelPreserving hp γ, hp e]

/-- Two label-preserving morphisms into a graph with an admissible labelling that agree on all
vertices are equal. -/
theorem eq_of_isLabelPreserving_of_obj_eq {A : RootedGraph.{u₁, v₁}}
    {B : RootedGraph.{u₂, v₂}} {Alph : Type w} {ℓA : EdgeLabelling A Alph}
    {ℓB : EdgeLabelling B Alph} (hℓB : IsAdmissibleLabelling B ℓB) {p q : A →rq B}
    (hp : IsLabelPreserving ℓA ℓB p) (hq : IsLabelPreserving ℓA ℓB q)
    (hobj : ∀ v : A, p.obj v = q.obj v) : p = q := by
  refine RootedHom.ext' hobj fun u v e ↦ ?_
  have hu : p.obj u = q.obj u := hobj u
  have hv : p.obj v = q.obj v := hobj v
  let e' : p.obj u ⟶ p.obj v := Quiver.homOfEq (q.map e) hu.symm hv.symm
  have hlab : ℓB ⟨p.obj u, p.obj v, p.map e⟩ = ℓB ⟨p.obj u, p.obj v, e'⟩ := by
    rw [hp e]
    have hq' : ℓB ⟨p.obj u, p.obj v, e'⟩ = ℓB ⟨q.obj u, q.obj v, q.map e⟩ := by
      dsimp only [e']
      generalize p.obj u = x at hu ⊢
      generalize p.obj v = y at hv ⊢
      subst hu hv
      rfl
    rw [hq', hq e]
  exact eq_of_heq (Sigma.mk.inj_iff.mp (hℓB.star_eq_of_eq hlab)).2

/-- Any label-preserving covering morphism lifts an admissible labelling of the target to an
admissible labelling of the source. -/
theorem isAdmissibleLabelling_of_isLabelPreserving {A : RootedGraph.{u₁, v₁}}
    {B : RootedGraph.{u₂, v₂}} {Alph : Type w} {ℓA : EdgeLabelling A Alph}
    {ℓB : EdgeLabelling B Alph} {p : A →rq B} (hp : IsCovering p)
    (hℓB : IsAdmissibleLabelling B ℓB) (hpres : IsLabelPreserving ℓA ℓB p) :
    IsAdmissibleLabelling A ℓA := by
  intro q s₁ s₂ h
  have hB : ℓB ⟨p.obj q, p.obj s₁.1, p.map s₁.2⟩ =
      ℓB ⟨p.obj q, p.obj s₂.1, p.map s₂.2⟩ := by
    rw [hpres s₁.2, hpres s₂.2]
    exact h
  exact (hp.star_bijective q).injective (hℓB.star_eq_of_eq hB)

/-- Lifting labels along a covering: if `p : A →rq B` is a covering morphism and `ℓB` is an
admissible edge labelling of `B`, there exists a unique admissible edge labelling `ℓA` of `A`
making `p` label-preserving. -/
theorem existsUnique_lift_labelling {A : RootedGraph.{u₁, v₁}} {B : RootedGraph.{u₂, v₂}}
    {Alph : Type w} {p : A →rq B} (hp : IsCovering p) {ℓB : EdgeLabelling B Alph}
    (hℓB : IsAdmissibleLabelling B ℓB) :
    ∃! ℓA : EdgeLabelling A Alph, IsAdmissibleLabelling A ℓA ∧ IsLabelPreserving ℓA ℓB p := by
  let ℓA : EdgeLabelling A Alph := fun e ↦ ℓB ⟨p.obj e.left, p.obj e.right, p.map e.hom⟩
  have hpres : IsLabelPreserving ℓA ℓB p := fun _ ↦ rfl
  refine ⟨ℓA, ⟨isAdmissibleLabelling_of_isLabelPreserving hp hℓB hpres, hpres⟩, ?_⟩
  rintro ℓA' ⟨_, hpres'⟩
  ext ⟨u, v, e⟩
  exact (hpres' e).symm

section

variable {Q : Type u} {Alph : Type v}

/-- The path language tree `T_A` of a partial DFA `A`: vertices are accepted words
`w ∈ A.language`, the root is `[]`, and arrows `u ⟶ v` are letters `a : Alph` with
`v = u ++ [a]`. -/
def PathLanguageTree (A : PartialDFA Q Alph) : RootedGraph.{v, v} where
  V := { w : List Alph // w ∈ A.language }
  quiver := ⟨fun u v ↦ { a : Alph // v.1 = u.1 ++ [a] }⟩
  root := ⟨[], A.nil_mem_language⟩

@[simp, grind =]
theorem pathLanguageTree_root (A : PartialDFA Q Alph) :
    (PathLanguageTree A).root = ⟨[], A.nil_mem_language⟩ :=
  rfl

/-- The path language tree `PathLanguageTree A` is always a tree. -/
theorem isTree_pathLanguageTree (A : PartialDFA Q Alph) : IsTree (PathLanguageTree A) := by
  let arb : Quiver.Arborescence (PathLanguageTree A) :=
    Quiver.arborescenceMk (PathLanguageTree A).root (fun x ↦ x.1.length)
      (fun _ _ e ↦ by simp [e.2])
      (fun a b c e f ↦ by
        have hcat : a.1 ++ [e.1] = b.1 ++ [f.1] := e.2.symm.trans f.2
        have hlen : a.1.length = b.1.length := by
          have h1 := congrArg List.length hcat
          simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at h1
          exact h1
        obtain ⟨ha, he⟩ := List.append_inj hcat hlen
        obtain rfl : a = b := Subtype.ext ha
        refine ⟨rfl, ?_⟩
        obtain rfl : e = f := Subtype.ext (List.singleton_inj.mp he)
        rfl)
      (fun ⟨w, hw⟩ ↦ by
        induction w using List.reverseRecOn with
        | nil => exact Or.inl rfl
        | append_singleton u a _ =>
          exact Or.inr ⟨⟨u, A.prefix_mem_language hw⟩, ⟨⟨a, rfl⟩⟩⟩)
  exact fun b ↦ ⟨arb.uniquePath b⟩

/-- Canonical edge labelling of `PathLanguageTree A`, assigning to each edge `(u, a, u ++ [a])`
its appended letter `a`. -/
def pathLanguageTreeLabelling (A : PartialDFA Q Alph) :
    EdgeLabelling (PathLanguageTree A) Alph :=
  fun e ↦ e.hom.1

@[simp, grind =]
theorem pathLanguageTreeLabelling_apply (A : PartialDFA Q Alph)
    (e : Quiver.Total (PathLanguageTree A)) :
    pathLanguageTreeLabelling A e = e.hom.1 :=
  rfl

/-- `pathLanguageTreeLabelling A` is an admissible edge labelling. -/
theorem isAdmissibleLabelling_pathLanguageTreeLabelling (A : PartialDFA Q Alph) :
    IsAdmissibleLabelling (PathLanguageTree A) (pathLanguageTreeLabelling A) := by
  intro u ⟨v₁, a₁, h₁⟩ ⟨v₂, a₂, h₂⟩ ha
  change a₁ = a₂ at ha
  subst ha
  obtain rfl : v₁ = v₂ := Subtype.ext (h₁.trans h₂.symm)
  rfl

/-- The canonical projection `π : PathLanguageTree A →rq A.toRootedGraph`, mapping each
accepted word `v ∈ A.language` to the state reached after reading `v`. -/
def pathLanguageTreeProj (A : PartialDFA Q Alph) : PathLanguageTree A →rq A.toRootedGraph where
  toPrefunctor :=
    { obj := fun v ↦ A.stateReached v.1 v.2
      map := fun {u v} e ↦
        ⟨e.1, by
          have hv : u.1 ++ [e.1] ∈ A.language := e.2 ▸ v.2
          have hstep := A.step_stateReached_of_append_singleton hv u.2
          have hst : A.stateReached (u.1 ++ [e.1]) hv = A.stateReached v.1 v.2 := by
            congr 1; exact e.2.symm
          exact hstep.trans (congrArg some hst)⟩ }
  map_root := rfl

@[simp, grind =]
theorem pathLanguageTreeProj_obj (A : PartialDFA Q Alph) (v : PathLanguageTree A) :
    (pathLanguageTreeProj A).obj v = A.stateReached v.1 v.2 :=
  rfl

@[simp, grind =]
theorem pathLanguageTreeProj_map (A : PartialDFA Q Alph) {u v : PathLanguageTree A}
    (e : u ⟶ v) :
    ((pathLanguageTreeProj A).map e).1 = e.1 :=
  rfl

/-- `pathLanguageTreeProj A` is label-preserving with respect to `pathLanguageTreeLabelling A`
and `A.inducedLabelling`. -/
theorem isLabelPreserving_pathLanguageTreeProj (A : PartialDFA Q Alph) :
    IsLabelPreserving (pathLanguageTreeLabelling A) A.inducedLabelling
      (pathLanguageTreeProj A) :=
  fun _ ↦ rfl

private theorem dfa_hom_heq_of_eq {A : PartialDFA Q Alph} {q q₁ q₂ : A.toRootedGraph}
    (hq : q₁ = q₂) (f₁ : q ⟶ q₁) (f₂ : q ⟶ q₂) (h : f₁.1 = f₂.1) : f₁ ≍ f₂ := by
  subst hq; cases Subtype.ext h; rfl

/-- Outgoing-edge equivalence induced by `pathLanguageTreeProj A` at any vertex `v`. -/
def pathLanguageTreeStarEquiv (A : PartialDFA Q Alph) (v : PathLanguageTree A) :
    Quiver.Star v ≃ Quiver.Star ((pathLanguageTreeProj A).obj v) where
  toFun s := ⟨(pathLanguageTreeProj A).obj s.1, (pathLanguageTreeProj A).map s.2⟩
  invFun s :=
    have hw : v.1 ++ [s.2.1] ∈ A.language :=
      (A.mem_language_append_singleton_iff v.1 v.2 s.2.1).mpr
        (Option.isSome_iff_exists.mpr ⟨s.1, s.2.2⟩)
    ⟨⟨v.1 ++ [s.2.1], hw⟩, ⟨s.2.1, rfl⟩⟩
  left_inv s := by
    rcases s with ⟨⟨w, _⟩, a, hw⟩
    dsimp only at hw; subst hw; rfl
  right_inv s := by
    rcases s with ⟨q', a, ha⟩
    have hw : v.1 ++ [a] ∈ A.language :=
      (A.mem_language_append_singleton_iff v.1 v.2 a).mpr
        (Option.isSome_iff_exists.mpr ⟨q', ha⟩)
    have hst : A.stateReached (v.1 ++ [a]) hw = q' :=
      Option.some.inj ((A.step_stateReached_of_append_singleton hw v.2).symm.trans ha)
    exact Sigma.ext hst (dfa_hom_heq_of_eq hst _ _ rfl)

theorem pathLanguageTreeStarEquiv_coe (A : PartialDFA Q Alph) (v : PathLanguageTree A) :
    ⇑(pathLanguageTreeStarEquiv A v) = (pathLanguageTreeProj A).toPrefunctor.star v :=
  rfl

/-- When `A` is reduced, `pathLanguageTreeProj A` is a covering morphism. -/
theorem isCovering_pathLanguageTreeProj {A : PartialDFA Q Alph} (hA : A.IsReduced) :
    IsCovering (pathLanguageTreeProj A) := by
  refine (isCovering_iff_star_bijective_of_isConnected (pathLanguageTreeProj A)
    (A.isConnected_toRootedGraph_iff_isReduced.mpr hA)).mpr fun v ↦ ?_
  rw [← pathLanguageTreeStarEquiv_coe]
  exact (pathLanguageTreeStarEquiv A v).bijective

private theorem plt_homOfEq_val {A : PartialDFA Q Alph} {u₁ u₂ v₁ v₂ : PathLanguageTree A}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (f : u₁ ⟶ v₁) : (Quiver.homOfEq f hu hv).1 = f.1 := by
  subst hu hv; rfl

private theorem dfa_homOfEq_val {A : PartialDFA Q Alph} {q₁ q₂ q₁' q₂' : A.toRootedGraph}
    (hq : q₁ = q₂) (hq' : q₁' = q₂') (f : q₁ ⟶ q₁') :
    (Quiver.homOfEq f hq hq').1 = f.1 := by
  subst hq hq'; rfl

private theorem uc_homOfEq_val {A : PartialDFA Q Alph}
    {x₁ x₂ y₁ y₂ : universalCover A.toRootedGraph}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (f : x₁ ⟶ y₁) : (Quiver.homOfEq f hx hy).1.1 = f.1.1 := by
  subst hx hy; rfl

theorem ofWord_pathLanguageTree_edge (A : PartialDFA Q Alph)
    {u v : PathLanguageTree A} (e : u ⟶ v)
    (hstep : A.step (A.stateReached u.1 u.2) e.1 = some (A.stateReached v.1 v.2)) :
    A.ofWord A.start v.1 (A.eval?_eq_some_stateReached v.1 v.2) =
      (A.ofWord A.start u.1 (A.eval?_eq_some_stateReached u.1 u.2)).cons
        (⟨e.1, hstep⟩ : Quiver.Hom (V := A.toRootedGraph)
          (A.stateReached u.1 u.2) (A.stateReached v.1 v.2)) := by
  rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩; rcases e with ⟨a, ha⟩
  dsimp only at ha hstep ⊢; subst ha
  exact A.ofWord_append_singleton u A.start (A.stateReached u hu)
    (A.stateReached (u ++ [a]) hv) a (A.eval?_eq_some_stateReached u hu) hstep
    (A.eval?_eq_some_stateReached (u ++ [a]) hv)

/-- Explicit rooted isomorphism between the universal covering tree of `A.toRootedGraph` and the
path language tree `PathLanguageTree A`. -/
def universalCoverEquivPathLanguageTree (A : PartialDFA Q Alph) :
    universalCover A.toRootedGraph ≃rq PathLanguageTree A where
  toRootedHom :=
    { toPrefunctor :=
        { obj := fun x ↦ ⟨A.toWord x.2, Option.isSome_iff_exists.mpr ⟨x.1, A.eval?_toWord x.2⟩⟩
          map := fun {x y} e ↦
            ⟨e.1.1, (congrArg A.toWord e.2).trans (A.toWord_cons x.2 e.1)⟩ }
      map_root := rfl }
  invRootedHom :=
    { toPrefunctor :=
        { obj := fun v ↦
            ⟨A.stateReached v.1 v.2,
              A.ofWord A.start v.1 (A.eval?_eq_some_stateReached v.1 v.2)⟩
          map := fun {u v} e ↦
            ⟨⟨e.1, ((pathLanguageTreeProj A).map e).2⟩,
              ofWord_pathLanguageTree_edge A e ((pathLanguageTreeProj A).map e).2⟩ }
      map_root := rfl }
  left_inv := RootedHom.ext'
    (fun ⟨q, p⟩ ↦ Sigma.ext (A.stateReached_eq_of_eval? (A.eval?_toWord p)) (by
      have hheq : ∀ (r : A.toRootedGraph) (hr : A.eval? A.start (A.toWord p) = some r),
          r = q → A.ofWord A.start (A.toWord p) hr ≍
            A.ofWord A.start (A.toWord p) (A.eval?_toWord p) := by
        rintro r hr rfl; exact HEq.rfl
      exact (hheq _ (A.eval?_eq_some_stateReached (A.toWord p) _)
        (A.stateReached_eq_of_eval? (A.eval?_toWord p))).trans (heq_of_eq (A.ofWord_toWord p))))
    fun ⟨q₁, p₁⟩ ⟨q₂, p₂⟩ ⟨e, he⟩ ↦ by
      apply Subtype.ext; apply Subtype.ext; rw [uc_homOfEq_val]; rfl
  right_inv := RootedHom.ext'
    (fun ⟨w, hw⟩ ↦ Subtype.ext (A.toWord_ofWord A.start w (A.eval?_eq_some_stateReached w hw)))
    fun u v ⟨a, ha⟩ ↦ by apply Subtype.ext; rw [plt_homOfEq_val]; rfl

/-- `universalCoverEquivPathLanguageTree A` intertwines `pathLanguageTreeProj A` with
`universalCoverProj A.toRootedGraph`. -/
theorem pathLanguageTreeProj_comp_universalCoverEquivPathLanguageTree (A : PartialDFA Q Alph) :
    (pathLanguageTreeProj A).comp (universalCoverEquivPathLanguageTree A).toRootedHom =
      universalCoverProj A.toRootedGraph := by
  refine RootedHom.ext'
    (fun ⟨q, p⟩ ↦ A.stateReached_eq_of_eval? (A.eval?_toWord p))
    fun ⟨q₁, p₁⟩ ⟨q₂, p₂⟩ ⟨e, he⟩ ↦ by apply Subtype.ext; rw [dfa_homOfEq_val]; rfl

end

end Papers.arxiv_2312_03334
