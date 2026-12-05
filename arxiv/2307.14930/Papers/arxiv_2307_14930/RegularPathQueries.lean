module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Arroyuelo, Adrián Gómez-Brandón,
   Gonzalo Navarro, "Evaluating Regular Path Queries on Compressed Adjacency Matrices",
   arXiv:2307.14930, https://arxiv.org/abs/2307.14930. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Computability.RegularExpressions
public import Papers.arxiv_2307_14930.BooleanMatrix
public import Papers.arxiv_2307_14930.RestrictedClosures

import Cslib.Computability.Languages.Language
import Mathlib.Data.List.Perm.Basic

/-!
# Labeled Graphs, Two-Way Regular Path Queries, and Query-Plan Optimization

Formalizes Sections 2.1, 3, 4.6, and Appendix A of Arroyuelo, Gómez-Brandón, and Navarro
(*Evaluating Regular Path Queries on Compressed Adjacency Matrices*, `arXiv:2307.14930`,
`main.tex:110-112, 147-170, 281-316, 424-449`).

## Main definitions

* `LabeledGraph`, `TwoWayLabel`, `completionEdge`, `labelMatrix`, `HasLabeledPath`:
  directed edge-labeled graphs, inverse-edge completion `G↔ = G ∪ Ĝ`, label adjacency
  matrices `M_p`, and labeled paths (`main.tex:149, 426-429`).
* `TwoWayRegex`, `toRegularExpression`, `lang`, `eval2RE`: two-way regular expressions (2REs),
  their canonical language semantics via Mathlib's `RegularExpression` and `Language`, and the
  Boolean matrix translation `ℳ` (`main.tex:150-162, 430-438`).
* `QueryTerm`, `TwoWayRPQ`, `PartialAssign`, `eval2RPQ`, `matrixEval2RPQ`: two-way regular
  path queries (2RPQs), partial-assignment evaluation `(s, E, o)(G↔)`, and matrix-based
  evaluation `ℛ(R)` (`main.tex:163-169, 440-447`).
* `huffmanSumPlan`, `greedyMulPlan`, `rowRestrictedChainMul`, `colRestrictedChainMul`,
  `simplifyClosures`, `evalOptimizedPlan`: the query-plan optimizations of Section 4.6
  (`main.tex:285, 296, 302, 311-315`).

## Main results

* `eval2RE_eq_true_iff_exists_path`: exact soundness and completeness of `ℳ(E)` against
  matching paths in `G↔` (`main.tex:149-162, 438`).
* `matrixEval2RPQ_eq_true_iff_exists_assign`: exact correctness of `ℛ(R)` for all 2RPQs
  without repeated variables (`main.tex:163-169, 443-447`).
* `diagRestrict_eval2RE_eq_true_iff_same_var` and `same_var_matrixEval2RPQ_counterexample`:
  exact diagonal characterization and counterexample for repeated-variable queries `(?x, E, ?x)`.
* `huffmanSumPlan_eq_listBAdd`, `greedyMulPlan_eq_listBMul`, and
  `evalOptimizedPlan_eq_optRestrict_eval2RE`: exact semantic preservation of all Section 4.6
  query-plan optimizations.
-/

public section

namespace Papers.arxiv_2307_14930

open scoped Matrix

/-! ### Labeled graphs, completion, and labeled paths (Appendix A, `main.tex:426-429`) -/

/-- A directed edge-labeled graph `G` as a finite set of `(subject, predicate, object)` triples
(Appendix A, `main.tex:426`). -/
@[ext]
public structure LabeledGraph (V P : Type*) where
  /-- The finite set of directed labeled edges `(s, p, o)` in `G`. -/
  edges : Finset (V × P × V)

/-- Edge labels `P↔ = P ∪ P̂` consisting of forward labels `p` and inverse labels `p̂`
(Appendix A, `main.tex:429`). -/
public inductive TwoWayLabel (P : Type*) : Type _
  /-- A forward label `p ∈ P`. -/
  | fwd (p : P)
  /-- An inverse (reversed) label `p̂ ∈ P̂`. -/
  | inv (p : P)
  deriving DecidableEq

/-- The set of active edge labels occurring in `G` (`main.tex:428`). -/
public def LabeledGraph.labelSet {V P : Type*} [DecidableEq P]
    (G : LabeledGraph V P) : Finset P :=
  G.edges.image fun e ↦ e.2.1

/-- The set of active vertices occurring as source or target in `G` (`main.tex:428`). -/
public def LabeledGraph.vertexSet {V P : Type*} [DecidableEq V]
    (G : LabeledGraph V P) : Finset V :=
  G.edges.image (fun e ↦ e.1) ∪ G.edges.image (fun e ↦ e.2.2)

/-- Single-step traversal in the completed graph `G↔ = G ∪ Ĝ` (`main.tex:429`):
forward labels traverse `(x, p, y) ∈ G`, inverse labels traverse `(y, p, x) ∈ G`. -/
public def completionEdge {V P : Type*} (G : LabeledGraph V P)
    (x : V) (c : TwoWayLabel P) (y : V) : Prop :=
  match c with
  | .fwd p => (x, p, y) ∈ G.edges
  | .inv p => (y, p, x) ∈ G.edges

/-- Forward-label characterization of `completionEdge`. -/
@[simp]
public theorem completionEdge_fwd_iff {V P : Type*} (G : LabeledGraph V P)
    (x : V) (p : P) (y : V) :
    completionEdge G x (.fwd p) y ↔ (x, p, y) ∈ G.edges :=
  Iff.rfl

/-- Inverse-label characterization of `completionEdge`. -/
@[simp]
public theorem completionEdge_inv_iff {V P : Type*} (G : LabeledGraph V P)
    (x : V) (p : P) (y : V) :
    completionEdge G x (.inv p) y ↔ (y, p, x) ∈ G.edges :=
  Iff.rfl

/-- Boolean adjacency matrix `M_p` for predicate `p`, where `M_p[x][y] = 1 ↔ (x, p, y) ∈ G`
(Section 3, `main.tex:149`). -/
public def labelMatrix {V P : Type*} [DecidableEq V] [DecidableEq P]
    (G : LabeledGraph V P) (p : P) : BoolMatrix V :=
  Matrix.of fun x y ↦ decide ((x, p, y) ∈ G.edges)

/-- Entrywise characterization of `labelMatrix`. -/
public theorem labelMatrix_eq_true_iff {V P : Type*} [DecidableEq V] [DecidableEq P]
    (G : LabeledGraph V P) (p : P) (x y : V) :
    labelMatrix G p x y = true ↔ (x, p, y) ∈ G.edges := by
  simp [labelMatrix]

/-- Entrywise characterization of the transposed label matrix `M_pᵀ` (`main.tex:154`). -/
public theorem transpose_labelMatrix_eq_true_iff {V P : Type*} [DecidableEq V] [DecidableEq P]
    (G : LabeledGraph V P) (p : P) (x y : V) :
    (labelMatrix G p)ᵀ x y = true ↔ (y, p, x) ∈ G.edges := by
  simp [Matrix.transpose_apply, labelMatrix_eq_true_iff]

/-- Existence of a directed path `ρ` from `x` to `y` in `G↔` whose label word `word(ρ)` is `w`
(Appendix A, `main.tex:429`). -/
public inductive HasLabeledPath {V P : Type*} (G : LabeledGraph V P) :
    V → V → List (TwoWayLabel P) → Prop
  /-- Empty path from `x` to `x` with empty word `ε`. -/
  | nil (x : V) : HasLabeledPath G x x []
  /-- Prepending a single edge `x -c-> y` in `G↔` to a path from `y` to `z`. -/
  | cons {x y z : V} {c : TwoWayLabel P} {w : List (TwoWayLabel P)} :
      completionEdge G x c y → HasLabeledPath G y z w → HasLabeledPath G x z (c :: w)

/-- Single-edge labeled path characterization. -/
public theorem hasLabeledPath_singleton_iff {V P : Type*} (G : LabeledGraph V P)
    (x y : V) (c : TwoWayLabel P) :
    HasLabeledPath G x y [c] ↔ completionEdge G x c y := by
  constructor
  · intro h
    cases h with
    | cons hstep hrest =>
      cases hrest
      exact hstep
  · intro h
    exact HasLabeledPath.cons h (HasLabeledPath.nil y)

/-- Empty-word labeled path characterization. -/
public theorem hasLabeledPath_nil_iff {V P : Type*} (G : LabeledGraph V P) (x y : V) :
    HasLabeledPath G x y [] ↔ x = y := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact HasLabeledPath.nil x

/-- Concatenation of two labeled paths. -/
public theorem HasLabeledPath.append {V P : Type*} {G : LabeledGraph V P}
    {x y z : V} {w₁ w₂ : List (TwoWayLabel P)}
    (h₁ : HasLabeledPath G x y w₁) (h₂ : HasLabeledPath G y z w₂) :
    HasLabeledPath G x z (w₁ ++ w₂) := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hstep _ ih => exact HasLabeledPath.cons hstep (ih h₂)

/-- Splitting a labeled path along a word concatenation `w₁ ++ w₂`. -/
public theorem hasLabeledPath_append_iff {V P : Type*} (G : LabeledGraph V P)
    (x z : V) (w₁ w₂ : List (TwoWayLabel P)) :
    HasLabeledPath G x z (w₁ ++ w₂) ↔
      ∃ y : V, HasLabeledPath G x y w₁ ∧ HasLabeledPath G y z w₂ := by
  induction w₁ generalizing x with
  | nil =>
    constructor
    · intro h
      exact ⟨x, HasLabeledPath.nil x, h⟩
    · rintro ⟨y, h₁, h₂⟩
      rw [hasLabeledPath_nil_iff] at h₁
      subst h₁
      exact h₂
  | cons c w₁ ih =>
    constructor
    · intro h
      cases h with
      | cons hstep hrest =>
        rcases (ih _).mp hrest with ⟨y, h₁, h₂⟩
        exact ⟨y, HasLabeledPath.cons hstep h₁, h₂⟩
    · rintro ⟨y, h₁, h₂⟩
      cases h₁ with
      | cons hstep hrest =>
        exact HasLabeledPath.cons hstep ((ih _).mpr ⟨y, hrest, h₂⟩)

/-! ### Two-way regular expressions and matrix translation `ℳ` (`main.tex:150-162, 430-438`) -/

/-- Two-way regular expressions (2REs) over alphabet `P↔` (Appendix A `main.tex:430-436`,
Section 3 `main.tex:150-162`). -/
public inductive TwoWayRegex (P : Type*) : Type _
  /-- Empty string `ε`. -/
  | eps
  /-- Atomic forward or inverse label `c ∈ P↔`. -/
  | atom (c : TwoWayLabel P)
  /-- Disjunction `E₁ | E₂`. -/
  | alt (e₁ e₂ : TwoWayRegex P)
  /-- Concatenation `E₁ / E₂`. -/
  | concat (e₁ e₂ : TwoWayRegex P)
  /-- Kleene star `E*`. -/
  | star (e : TwoWayRegex P)
  /-- Kleene plus `E⁺` (abbreviating `E* / E`, `main.tex:160, 436`). -/
  | plus (e : TwoWayRegex P)
  deriving DecidableEq

/-- Optional abbreviation `E? := ε | E` (Appendix A, `main.tex:436`). -/
public def TwoWayRegex.opt {P : Type*} (e : TwoWayRegex P) : TwoWayRegex P :=
  .alt .eps e

/-- Canonical embedding of a 2RE into Mathlib's `RegularExpression (TwoWayLabel P)`
(Appendix A, `main.tex:436-438`). -/
public def TwoWayRegex.toRegularExpression {P : Type*} :
    TwoWayRegex P → RegularExpression (TwoWayLabel P)
  | .eps => .epsilon
  | .atom c => .char c
  | .alt e₁ e₂ => .plus e₁.toRegularExpression e₂.toRegularExpression
  | .concat e₁ e₂ => .comp e₁.toRegularExpression e₂.toRegularExpression
  | .star e => .star e.toRegularExpression
  | .plus e => .comp (.star e.toRegularExpression) e.toRegularExpression

/-- Formal language `L(E)` of a 2RE via Mathlib's `RegularExpression.matches'`
(Appendix A, `main.tex:438`). -/
public def TwoWayRegex.lang {P : Type*} (e : TwoWayRegex P) : Language (TwoWayLabel P) :=
  e.toRegularExpression.matches'

/-- Language equation for `ε`. -/
@[simp]
public theorem TwoWayRegex.lang_eps {P : Type*} :
    (TwoWayRegex.eps : TwoWayRegex P).lang = 1 := by
  simp [TwoWayRegex.lang, TwoWayRegex.toRegularExpression, RegularExpression.one_def]

/-- Language equation for an atomic label `c`. -/
@[simp]
public theorem TwoWayRegex.lang_atom {P : Type*} (c : TwoWayLabel P) :
    (TwoWayRegex.atom c).lang = {[c]} := by
  simp [TwoWayRegex.lang, TwoWayRegex.toRegularExpression]

/-- Language equation for disjunction `E₁ | E₂`. -/
@[simp]
public theorem TwoWayRegex.lang_alt {P : Type*} (e₁ e₂ : TwoWayRegex P) :
    (TwoWayRegex.alt e₁ e₂).lang = e₁.lang + e₂.lang := by
  simp [TwoWayRegex.lang, TwoWayRegex.toRegularExpression, RegularExpression.plus_def]

/-- Language equation for concatenation `E₁ / E₂`. -/
@[simp]
public theorem TwoWayRegex.lang_concat {P : Type*} (e₁ e₂ : TwoWayRegex P) :
    (TwoWayRegex.concat e₁ e₂).lang = e₁.lang * e₂.lang := by
  simp [TwoWayRegex.lang, TwoWayRegex.toRegularExpression, RegularExpression.comp_def]

/-- Language equation for Kleene star `E*`. -/
@[simp]
public theorem TwoWayRegex.lang_star {P : Type*} (e : TwoWayRegex P) :
    (TwoWayRegex.star e).lang = KStar.kstar e.lang := by
  simp [TwoWayRegex.lang, TwoWayRegex.toRegularExpression]

/-- Language equation for Kleene plus `E⁺` (`L(E⁺) = L(E)* * L(E)`, `main.tex:436`). -/
@[simp]
public theorem TwoWayRegex.lang_plus {P : Type*} (e : TwoWayRegex P) :
    (TwoWayRegex.plus e).lang = KStar.kstar e.lang * e.lang := by
  simp [TwoWayRegex.lang, TwoWayRegex.toRegularExpression, RegularExpression.comp_def]

/-- Recursive translation `ℳ(E)` from 2REs to Boolean adjacency matrices
(Section 3, `main.tex:150-162`). -/
public def eval2RE {V P : Type*} [Fintype V] [DecidableEq V] [DecidableEq P]
    (G : LabeledGraph V P) : TwoWayRegex P → BoolMatrix V
  | .eps => bId
  | .atom (.fwd p) => labelMatrix G p
  | .atom (.inv p) => (labelMatrix G p)ᵀ
  | .alt e₁ e₂ => bAdd (eval2RE G e₁) (eval2RE G e₂)
  | .concat e₁ e₂ => bMul (eval2RE G e₁) (eval2RE G e₂)
  | .star e => bReflTransClosure (eval2RE G e)
  | .plus e => bTransClosure (eval2RE G e)

/-- `eval2RE` on `E⁺` coincides with `eval2RE` on `E* / E`, reconciling `main.tex:160` and
`main.tex:436`. -/
public theorem eval2RE_plus_eq_concat_star {V P : Type*} [Fintype V] [DecidableEq V] [DecidableEq P]
    (G : LabeledGraph V P) (e : TwoWayRegex P) :
    eval2RE G (.plus e) = eval2RE G (.concat (.star e) e) :=
  bTransClosure_eq_bMul_bReflTransClosure (eval2RE G e)

private theorem reflTransGen_iff_kstar_path {V P : Type*}
    {G : LabeledGraph V P} {A : BoolMatrix V} {L : Language (TwoWayLabel P)}
    (hA : ∀ u v, A u v = true ↔ ∃ w ∈ L, HasLabeledPath G u v w) (x y : V) :
    Relation.ReflTransGen (toRel A) x y ↔ ∃ w ∈ KStar.kstar L, HasLabeledPath G x y w := by
  constructor
  · intro h
    induction h with
    | refl =>
      exact ⟨[], Language.nil_mem_kstar L, HasLabeledPath.nil x⟩
    | tail _ hstep hrec =>
      rcases hrec with ⟨w₁, hw₁, hp₁⟩
      rcases (hA _ _).mp hstep with ⟨w₂, hw₂, hp₂⟩
      refine ⟨w₁ ++ w₂, ?_, hp₁.append hp₂⟩
      rcases Language.mem_kstar.mp hw₁ with ⟨S, rfl, hS⟩
      refine Language.mem_kstar.mpr ⟨S ++ [w₂], by simp, ?_⟩
      intro u hu
      simp only [List.mem_append, List.mem_singleton] at hu
      exact hu.elim (hS u) (fun hEq ↦ hEq ▸ hw₂)
  · rintro ⟨w, hw, hp⟩
    rcases Language.mem_kstar.mp hw with ⟨S, rfl, hS⟩
    clear hw
    induction S generalizing x with
    | nil =>
      have hxy : x = y := (hasLabeledPath_nil_iff G x y).mp hp
      subst hxy
      exact Relation.ReflTransGen.refl
    | cons u S ihS =>
      simp only [List.flatten_cons] at hp
      rcases (hasLabeledPath_append_iff G x y u S.flatten).mp hp with ⟨m, hp₁, hp₂⟩
      have hu : u ∈ L := hS u List.mem_cons_self
      have hstep : toRel A x m := (hA x m).mpr ⟨u, hu, hp₁⟩
      have hrest : Relation.ReflTransGen (toRel A) m y :=
        ihS m (fun v hv ↦ hS v (List.mem_cons_of_mem u hv)) hp₂
      exact Relation.ReflTransGen.head hstep hrest

/-- Soundness and completeness of the Boolean-matrix translation `ℳ`
(Section 3 `main.tex:149-162`, Appendix A `main.tex:438`):
`ℳ(E)[x][y] = 1` iff there exists a path in `G↔` from `x` to `y` matching `E`. -/
public theorem eval2RE_eq_true_iff_exists_path {V P : Type*}
    [Fintype V] [DecidableEq V] [DecidableEq P]
    (G : LabeledGraph V P) (e : TwoWayRegex P) (x y : V) :
    eval2RE G e x y = true ↔ ∃ w ∈ e.lang, HasLabeledPath G x y w := by
  induction e generalizing x y with
  | eps =>
    rw [eval2RE, bId_eq_true_iff, TwoWayRegex.lang_eps]
    constructor
    · rintro rfl
      refine ⟨[], ?_, HasLabeledPath.nil x⟩
      simp [Language.mem_one]
    · rintro ⟨w, hw, hpath⟩
      simp only [Language.mem_one] at hw
      subst hw
      exact (hasLabeledPath_nil_iff G x y).mp hpath
  | atom c =>
    rw [TwoWayRegex.lang_atom]
    cases c with
    | fwd p =>
      rw [eval2RE, labelMatrix_eq_true_iff]
      constructor
      · intro h
        exact ⟨[.fwd p], (Language.mem_singleton _ _).mpr rfl,
          (hasLabeledPath_singleton_iff G x y (.fwd p)).mpr h⟩
      · rintro ⟨w, hw, hpath⟩
        rw [Language.mem_singleton] at hw
        subst hw
        exact (hasLabeledPath_singleton_iff G x y (.fwd p)).mp hpath
    | inv p =>
      rw [eval2RE, transpose_labelMatrix_eq_true_iff]
      constructor
      · intro h
        exact ⟨[.inv p], (Language.mem_singleton _ _).mpr rfl,
          (hasLabeledPath_singleton_iff G x y (.inv p)).mpr h⟩
      · rintro ⟨w, hw, hpath⟩
        rw [Language.mem_singleton] at hw
        subst hw
        exact (hasLabeledPath_singleton_iff G x y (.inv p)).mp hpath
  | alt e₁ e₂ ih₁ ih₂ =>
    rw [eval2RE, bAdd_eq_true_iff, TwoWayRegex.lang_alt, ih₁, ih₂]
    constructor
    · rintro (⟨w, hw, hp⟩ | ⟨w, hw, hp⟩)
      · exact ⟨w, Or.inl hw, hp⟩
      · exact ⟨w, Or.inr hw, hp⟩
    · rintro ⟨w, hw | hw, hp⟩
      · exact Or.inl ⟨w, hw, hp⟩
      · exact Or.inr ⟨w, hw, hp⟩
  | concat e₁ e₂ ih₁ ih₂ =>
    rw [eval2RE, bMul_eq_true_iff, TwoWayRegex.lang_concat]
    constructor
    · rintro ⟨m, h₁, h₂⟩
      rcases (ih₁ x m).mp h₁ with ⟨w₁, hw₁, hp₁⟩
      rcases (ih₂ m y).mp h₂ with ⟨w₂, hw₂, hp₂⟩
      exact ⟨w₁ ++ w₂, Language.append_mem_mul hw₁ hw₂, hp₁.append hp₂⟩
    · rintro ⟨w, hw, hp⟩
      rcases Language.mem_mul.mp hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      rcases (hasLabeledPath_append_iff G x y w₁ w₂).mp hp with ⟨m, hp₁, hp₂⟩
      exact ⟨m, (ih₁ x m).mpr ⟨w₁, hw₁, hp₁⟩, (ih₂ m y).mpr ⟨w₂, hw₂, hp₂⟩⟩
  | star e ih =>
    rw [eval2RE, bReflTransClosure_eq_true_iff_reflTransGen, TwoWayRegex.lang_star]
    exact reflTransGen_iff_kstar_path ih x y
  | plus e ih =>
    rw [eval2RE_plus_eq_concat_star, eval2RE, bMul_eq_true_iff, TwoWayRegex.lang_plus]
    have ihStar : ∀ u v, eval2RE G (.star e) u v = true ↔
        ∃ w ∈ KStar.kstar e.lang, HasLabeledPath G u v w := by
      intro u v
      rw [eval2RE, bReflTransClosure_eq_true_iff_reflTransGen]
      exact reflTransGen_iff_kstar_path ih u v
    constructor
    · rintro ⟨m, h₁, h₂⟩
      rcases (ihStar x m).mp h₁ with ⟨w₁, hw₁, hp₁⟩
      rcases (ih m y).mp h₂ with ⟨w₂, hw₂, hp₂⟩
      exact ⟨w₁ ++ w₂, Language.append_mem_mul hw₁ hw₂, hp₁.append hp₂⟩
    · rintro ⟨w, hw, hp⟩
      rcases Language.mem_mul.mp hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      rcases (hasLabeledPath_append_iff G x y w₁ w₂).mp hp with ⟨m, hp₁, hp₂⟩
      exact ⟨m, (ihStar x m).mpr ⟨w₁, hw₁, hp₁⟩, (ih m y).mpr ⟨w₂, hw₂, hp₂⟩⟩

/-! ### Two-way regular path queries (2RPQs) and matrix evaluation `ℛ`
(`main.tex:163-169, 440-447`) -/

/-- A 2RPQ endpoint term: either a variable in `ϕ` or a constant vertex in `V`
(Appendix A, `main.tex:440`). -/
public inductive QueryTerm (ϕ V : Type*) : Type _
  /-- A query variable. -/
  | var (v : ϕ)
  /-- A constant graph node. -/
  | const (c : V)
  deriving DecidableEq

/-- A two-way regular path query `R = (s, E, o)` (Appendix A, `main.tex:440`). -/
@[ext]
public structure TwoWayRPQ (ϕ V P : Type*) where
  /-- Subject endpoint `s ∈ ϕ ∪ V`. -/
  src : QueryTerm ϕ V
  /-- Regular path expression `E`. -/
  regex : TwoWayRegex P
  /-- Object endpoint `o ∈ ϕ ∪ V`. -/
  dst : QueryTerm ϕ V

/-- A partial mapping `μ : ϕ ⇀ V` from variables to constants (`main.tex:440`). -/
public abbrev PartialAssign (ϕ V : Type*) : Type _ := ϕ → Option V

/-- The domain `dom(μ)` of a partial variable mapping (`main.tex:440`). -/
public def assignDom {ϕ V : Type*} (μ : PartialAssign ϕ V) : Set ϕ :=
  { v : ϕ | (μ v).isSome }

/-- Variable substitution `x_μ`: evaluates a constant to itself and a variable via `μ`
(`main.tex:441`). -/
public def evalTerm {ϕ V : Type*} (μ : PartialAssign ϕ V) : QueryTerm ϕ V → Option V
  | .var v => μ v
  | .const c => some c

/-- Evaluating a variable term returns its assignment. -/
@[simp]
public theorem evalTerm_var {ϕ V : Type*} (μ : PartialAssign ϕ V) (v : ϕ) :
    evalTerm μ (.var v) = μ v := by rfl

/-- Evaluating a constant term returns `some c`. -/
@[simp]
public theorem evalTerm_const {ϕ V : Type*} (μ : PartialAssign ϕ V) (c : V) :
    evalTerm μ (.const c) = some c := by rfl

/-- The set of query variables `{s, o} ∩ ϕ` appearing in a 2RPQ (`main.tex:443`). -/
public def TwoWayRPQ.queryVars {ϕ V P : Type*} (R : TwoWayRPQ ϕ V P) : Set ϕ :=
  { v : ϕ | R.src = .var v ∨ R.dst = .var v }

/-- Predicate stating that `R` does not repeat the same variable in both endpoints. -/
public def TwoWayRPQ.HasDistinctVars {ϕ V P : Type*} (R : TwoWayRPQ ϕ V P) : Prop :=
  ∀ u v : ϕ, R.src = .var u → R.dst = .var v → u ≠ v

/-- Characterization of `TwoWayRPQ.HasDistinctVars`. -/
public theorem TwoWayRPQ.hasDistinctVars_iff {ϕ V P : Type*} (R : TwoWayRPQ ϕ V P) :
    R.HasDistinctVars ↔ ∀ u v : ϕ, R.src = .var u → R.dst = .var v → u ≠ v :=
  Iff.rfl

/-- Formal set-theoretic evaluation `(s, E, o)(G↔)` of a 2RPQ
(Appendix A, `main.tex:443-444`). -/
public def eval2RPQ {ϕ V P : Type*} (G : LabeledGraph V P) (R : TwoWayRPQ ϕ V P) :
    Set (PartialAssign ϕ V) :=
  { μ | assignDom μ = R.queryVars ∧
    ∃ a b : V, evalTerm μ R.src = some a ∧ evalTerm μ R.dst = some b ∧
      ∃ w ∈ R.regex.lang, HasLabeledPath G a b w }

/-- Matrix-based evaluation `ℛ(R)` of a 2RPQ `R = (x, E, y)` via the four cases of
Section 3 (`main.tex:163-169`). -/
public def matrixEval2RPQ {ϕ V P : Type*} [Fintype V] [DecidableEq V] [DecidableEq P]
    (G : LabeledGraph V P) (R : TwoWayRPQ ϕ V P) : BoolMatrix V :=
  match R.src, R.dst with
  | .var _, .var _ => eval2RE G R.regex
  | .var _, .const y => colRestrict y (eval2RE G R.regex)
  | .const x, .var _ => rowRestrict x (eval2RE G R.regex)
  | .const x, .const y => cellRestrict x y (eval2RE G R.regex)

/-- `matrixEval2RPQ` on two variable endpoints (`main.tex:165`). -/
@[simp]
public theorem matrixEval2RPQ_var_var {ϕ V P : Type*} [Fintype V] [DecidableEq V] [DecidableEq P]
    (G : LabeledGraph V P) (x y : ϕ) (e : TwoWayRegex P) :
    matrixEval2RPQ G ⟨.var x, e, .var y⟩ = eval2RE G e := by rfl

/-- `matrixEval2RPQ` on variable source and constant destination (`main.tex:166`). -/
@[simp]
public theorem matrixEval2RPQ_var_const {ϕ V P : Type*} [Fintype V] [DecidableEq V] [DecidableEq P]
    (G : LabeledGraph V P) (x : ϕ) (y : V) (e : TwoWayRegex P) :
    matrixEval2RPQ G ⟨.var x, e, .const y⟩ = colRestrict y (eval2RE G e) := by rfl

/-- `matrixEval2RPQ` on constant source and variable destination (`main.tex:167`). -/
@[simp]
public theorem matrixEval2RPQ_const_var {ϕ V P : Type*} [Fintype V] [DecidableEq V] [DecidableEq P]
    (G : LabeledGraph V P) (x : V) (y : ϕ) (e : TwoWayRegex P) :
    matrixEval2RPQ G ⟨.const x, e, .var y⟩ = rowRestrict x (eval2RE G e) := by rfl

/-- `matrixEval2RPQ` on two constant endpoints (`main.tex:168`). -/
@[simp]
public theorem matrixEval2RPQ_const_const {ϕ V P : Type*}
    [Fintype V] [DecidableEq V] [DecidableEq P]
    (G : LabeledGraph V P) (x y : V) (e : TwoWayRegex P) :
    matrixEval2RPQ G (⟨.const x, e, .const y⟩ : TwoWayRPQ ϕ V P) =
      cellRestrict x y (eval2RE G e) := by rfl

/-- Exact correctness of `matrixEval2RPQ` against `eval2RPQ` for every 2RPQ whose endpoints
do not repeat the same variable (Section 3 `main.tex:163-169`, Appendix A `main.tex:443-447`). -/
public theorem matrixEval2RPQ_eq_true_iff_exists_assign {ϕ V P : Type*}
    [Fintype V] [DecidableEq V] [DecidableEq P]
    (G : LabeledGraph V P) (R : TwoWayRPQ ϕ V P) (hdist : R.HasDistinctVars) (a b : V) :
    matrixEval2RPQ G R a b = true ↔
      ∃ μ ∈ eval2RPQ G R, evalTerm μ R.src = some a ∧ evalTerm μ R.dst = some b := by
  classical
  rcases R with ⟨src, e, dst⟩
  cases src with
  | var u =>
    cases dst with
    | var v =>
      have huv : u ≠ v := hdist u v rfl rfl
      simp only [matrixEval2RPQ, eval2RE_eq_true_iff_exists_path, eval2RPQ, evalTerm]
      constructor
      · intro hpath
        let μ : PartialAssign ϕ V := fun z ↦
          if z = u then some a else if z = v then some b else none
        refine ⟨μ, ⟨?_, a, b, ?_, ?_, hpath⟩, ?_, ?_⟩
        · ext z
          simp only [assignDom, Set.mem_ofPred_eq, TwoWayRPQ.queryVars, QueryTerm.var.injEq, μ]
          by_cases hzu : z = u
          · subst hzu; simp
          · by_cases hzv : z = v
            · subst hzv; simp [hzu]
            · simp [hzu, hzv, Ne.symm hzu, Ne.symm hzv]
        · simp [μ]
        · simp [μ, Ne.symm huv]
        · simp [μ]
        · simp [μ, Ne.symm huv]
      · rintro ⟨μ, ⟨_, a', b', ha', hb', hpath⟩, ha, hb⟩
        have h1 : a' = a := Option.some.inj (ha'.symm.trans ha)
        have h2 : b' = b := Option.some.inj (hb'.symm.trans hb)
        subst h1; subst h2
        exact hpath
    | const y =>
      simp only [matrixEval2RPQ, colRestrict_eq_true_iff, eval2RE_eq_true_iff_exists_path,
        eval2RPQ, evalTerm]
      constructor
      · rintro ⟨hpath, rfl⟩
        let μ : PartialAssign ϕ V := fun z ↦ if z = u then some a else none
        refine ⟨μ, ⟨?_, a, b, ?_, rfl, hpath⟩, ?_, rfl⟩
        · ext z
          simp only [assignDom, Set.mem_ofPred_eq, TwoWayRPQ.queryVars, μ]
          by_cases hzu : z = u
          · subst hzu; simp
          · simp [hzu, Ne.symm hzu]
        · simp [μ]
        · simp [μ]
      · rintro ⟨μ, ⟨_, a', b', ha', hb', hpath⟩, ha, hb⟩
        have h1 : a' = a := Option.some.inj (ha'.symm.trans ha)
        have h2 : b' = y := Option.some.inj hb'.symm
        have h3 : y = b := Option.some.inj hb
        subst h1; subst h2; subst h3
        exact ⟨hpath, rfl⟩
  | const x =>
    cases dst with
    | var v =>
      simp only [matrixEval2RPQ, rowRestrict_eq_true_iff, eval2RE_eq_true_iff_exists_path,
        eval2RPQ, evalTerm]
      constructor
      · rintro ⟨rfl, hpath⟩
        let μ : PartialAssign ϕ V := fun z ↦ if z = v then some b else none
        refine ⟨μ, ⟨?_, a, b, rfl, ?_, hpath⟩, rfl, ?_⟩
        · ext z
          simp only [assignDom, Set.mem_ofPred_eq, TwoWayRPQ.queryVars, μ]
          by_cases hzv : z = v
          · subst hzv; simp
          · simp [hzv, Ne.symm hzv]
        · simp [μ]
        · simp [μ]
      · rintro ⟨μ, ⟨_, a', b', ha', hb', hpath⟩, ha, hb⟩
        have h1 : x = a := Option.some.inj ha
        have h2 : a' = x := Option.some.inj ha'.symm
        have h3 : b' = b := Option.some.inj (hb'.symm.trans hb)
        subst h1; subst h2; subst h3
        exact ⟨rfl, hpath⟩
    | const y =>
      simp only [matrixEval2RPQ, cellRestrict_eq_true_iff, eval2RE_eq_true_iff_exists_path,
        eval2RPQ, evalTerm]
      constructor
      · rintro ⟨rfl, hpath, rfl⟩
        let μ : PartialAssign ϕ V := fun _ ↦ none
        refine ⟨μ, ⟨?_, a, b, rfl, rfl, hpath⟩, rfl, rfl⟩
        ext z
        simp [assignDom, TwoWayRPQ.queryVars, μ]
      · rintro ⟨μ, ⟨_, a', b', ha', hb', hpath⟩, ha, hb⟩
        have h1 : x = a := Option.some.inj ha
        have h2 : a' = x := Option.some.inj ha'.symm
        have h3 : y = b := Option.some.inj hb
        have h4 : b' = y := Option.some.inj hb'.symm
        subst h1; subst h2; subst h3; subst h4
        exact ⟨rfl, hpath, rfl⟩

/-- Exact diagonal characterization for a repeated-variable 2RPQ `(?v, E, ?v)`:
assignments in `eval2RPQ` correspond to diagonal entries `diagRestrict (eval2RE G e)`. -/
public theorem diagRestrict_eval2RE_eq_true_iff_same_var {ϕ V P : Type*}
    [Fintype V] [DecidableEq V] [DecidableEq P]
    (G : LabeledGraph V P) (v : ϕ) (e : TwoWayRegex P) (a b : V) :
    diagRestrict (eval2RE G e) a b = true ↔
      ∃ μ ∈ eval2RPQ G ⟨.var v, e, .var v⟩,
        evalTerm μ (.var v) = some a ∧ evalTerm μ (.var v) = some b := by
  classical
  simp only [diagRestrict_eq_true_iff, eval2RE_eq_true_iff_exists_path, eval2RPQ, evalTerm]
  constructor
  · rintro ⟨rfl, hpath⟩
    let μ : PartialAssign ϕ V := fun z ↦ if z = v then some a else none
    refine ⟨μ, ⟨?_, a, a, ?_, ?_, hpath⟩, ?_, ?_⟩
    · ext z
      simp only [assignDom, Set.mem_ofPred_eq, TwoWayRPQ.queryVars, μ]
      by_cases hzv : z = v
      · subst hzv; simp
      · simp [hzv, Ne.symm hzv]
    · simp [μ]
    · simp [μ]
    · simp [μ]
    · simp [μ]
  · rintro ⟨μ, ⟨_, a', b', ha', hb', hpath⟩, ha, hb⟩
    have hab : a = b := Option.some.inj (ha.symm.trans hb)
    have h1 : a' = a := Option.some.inj (ha'.symm.trans ha)
    have h2 : b' = b := Option.some.inj (hb'.symm.trans hb)
    subst hab; subst h1; subst h2
    exact ⟨rfl, hpath⟩

/-- Counterexample for repeated-variable 2RPQ evaluation (`main.tex:164-165` vs `main.tex:443-444`):
on a 2-vertex graph with a single directed edge `(0, 0, 1)`, `ℛ(?x, p, ?x) = M_p` has entry
`(0, 1) = true`, whereas `(?x, p, ?x)(G↔) = ∅` because `x_μ = y_μ` forces equal endpoints. -/
public theorem same_var_matrixEval2RPQ_counterexample :
    ∃ (G : LabeledGraph (Fin 2) (Fin 1)) (R : TwoWayRPQ (Fin 1) (Fin 2) (Fin 1)),
      matrixEval2RPQ G R 0 1 = true ∧ eval2RPQ G R = ∅ := by
  let G : LabeledGraph (Fin 2) (Fin 1) := ⟨{(0, 0, 1)}⟩
  let R : TwoWayRPQ (Fin 1) (Fin 2) (Fin 1) := ⟨.var 0, .atom (.fwd 0), .var 0⟩
  refine ⟨G, R, ?_, ?_⟩
  · simp [matrixEval2RPQ, eval2RE, labelMatrix, G, R]
  · ext μ
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, a, b, ha, hb, w, hw, hpath⟩
    have hab : a = b := Option.some.inj (ha.symm.trans hb)
    subst hab
    simp only [R, TwoWayRegex.lang_atom] at hw
    rw [Language.mem_singleton] at hw
    subst hw
    have hedge : (a, (0 : Fin 1), a) ∈ G.edges :=
      (hasLabeledPath_singleton_iff G a a (.fwd 0)).mp hpath
    simp only [G, Finset.mem_singleton, Prod.mk.injEq] at hedge
    exact absurd (hedge.1.symm.trans hedge.2.2) (by decide)

/-! ### Query-plan optimizations (Section 4.6, `main.tex:281-316`) -/

section SumPlan

variable {V : Type*} [Fintype V]

/-- Extract the element with minimum `nnz` from a nonempty list, returning `(minElem, rest)`. -/
private def extractMinNnz : (A : BoolMatrix V) → List (BoolMatrix V) →
    BoolMatrix V × List (BoolMatrix V)
  | A, [] => (A, [])
  | A, B :: rest =>
    let (m, tl) := extractMinNnz B rest
    if nnz A ≤ nnz m then (A, m :: tl) else (m, A :: tl)

private theorem extractMinNnz_perm (A : BoolMatrix V) (rest : List (BoolMatrix V)) :
    List.Perm ((extractMinNnz A rest).1 :: (extractMinNnz A rest).2) (A :: rest) := by
  induction rest generalizing A with
  | nil => simp [extractMinNnz]
  | cons B rest ih =>
    simp only [extractMinNnz]
    have hih := ih B
    split_ifs
    · exact List.Perm.cons A hih
    · exact (List.Perm.swap A _ _).trans (List.Perm.cons A hih)

private theorem extractMinNnz_length (A : BoolMatrix V) (rest : List (BoolMatrix V)) :
    (extractMinNnz A rest).2.length = rest.length := by
  have h := (extractMinNnz_perm A rest).length_eq
  simpa using h

/-- `listBAdd` is invariant under list permutations (`main.tex:296`). -/
public theorem listBAdd_perm {W : Type*} {l₁ l₂ : List (BoolMatrix W)} (h : List.Perm l₁ l₂) :
    listBAdd l₁ = listBAdd l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l =>
    simp only [listBAdd_cons]
    rw [← bAdd_assoc, bAdd_comm y x, bAdd_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def extractTwoMinNnz (A B : BoolMatrix V) (rest : List (BoolMatrix V)) :
    BoolMatrix V × BoolMatrix V × List (BoolMatrix V) :=
  let p₁ := extractMinNnz A (B :: rest)
  match p₁.2 with
  | [] => (p₁.1, bZero, [])
  | C :: r₂ =>
    let p₂ := extractMinNnz C r₂
    (p₁.1, p₂.1, p₂.2)

private theorem extractTwoMinNnz_perm (A B : BoolMatrix V) (rest : List (BoolMatrix V)) :
    let t := extractTwoMinNnz A B rest
    List.Perm (t.1 :: t.2.1 :: t.2.2) (A :: B :: rest) := by
  dsimp only [extractTwoMinNnz]
  have hp1 := extractMinNnz_perm A (B :: rest)
  have hlen1 := extractMinNnz_length A (B :: rest)
  generalize h : extractMinNnz A (B :: rest) = p₁ at hp1 hlen1 ⊢
  cases hr : p₁.2 with
  | nil =>
    rw [hr] at hlen1
    simp at hlen1
  | cons C r₂ =>
    rw [hr] at hp1
    exact (List.Perm.cons p₁.1 (extractMinNnz_perm C r₂)).trans hp1

private theorem extractTwoMinNnz_length (A B : BoolMatrix V) (rest : List (BoolMatrix V)) :
    (extractTwoMinNnz A B rest).2.2.length = rest.length := by
  have h := (extractTwoMinNnz_perm A B rest).length_eq
  simpa using h

/-- Greedy Huffman-like sum planner (Section 4.6, `main.tex:296`): repeatedly removes the two
matrices of smallest support size `|A|`, sums them, and reinserts their sum until one remains. -/
public def huffmanSumPlan : List (BoolMatrix V) → BoolMatrix V
  | [] => bZero
  | [A] => A
  | A :: B :: rest =>
    let t := extractTwoMinNnz A B rest
    huffmanSumPlan (bAdd t.1 t.2.1 :: t.2.2)
termination_by l => l.length
decreasing_by
  have hlen := extractTwoMinNnz_length A B rest
  simp only [List.length_cons]
  omega

/-- Correctness of the Huffman-like greedy sum planner (Section 4.6, `main.tex:296`):
for every list of Boolean matrices, `huffmanSumPlan l = listBAdd l`. -/
public theorem huffmanSumPlan_eq_listBAdd (l : List (BoolMatrix V)) :
    huffmanSumPlan l = listBAdd l := by
  fun_induction huffmanSumPlan l with
  | case1 => simp
  | case2 A => simp
  | case3 A B rest t ih =>
    rw [ih]
    have hpAll : List.Perm (t.1 :: t.2.1 :: t.2.2) (A :: B :: rest) :=
      extractTwoMinNnz_perm A B rest
    calc
      listBAdd (bAdd t.1 t.2.1 :: t.2.2) = bAdd (bAdd t.1 t.2.1) (listBAdd t.2.2) :=
        listBAdd_cons _ _
      _ = bAdd t.1 (bAdd t.2.1 (listBAdd t.2.2)) := bAdd_assoc _ _ _
      _ = listBAdd (t.1 :: t.2.1 :: t.2.2) := by simp
      _ = listBAdd (A :: B :: rest) := listBAdd_perm hpAll

/-- Contract the adjacent pair `(A_i, A_{i+1})` minimizing `|A_i| + |A_{i+1}|` inside a list
of length `≥ 2` (Section 4.6, `main.tex:302`). -/
private def contractBestAdjacent :
    BoolMatrix V → BoolMatrix V → List (BoolMatrix V) → ℕ × List (BoolMatrix V)
  | A, B, [] => (nnz A + nnz B, [bMul A B])
  | A, B, C :: rest =>
    let (bestCost, bestTail) := contractBestAdjacent B C rest
    let curCost := nnz A + nnz B
    if curCost ≤ bestCost then
      (curCost, bMul A B :: C :: rest)
    else
      (bestCost, A :: bestTail)

private theorem contractBestAdjacent_length (A B : BoolMatrix V) (rest : List (BoolMatrix V)) :
    (contractBestAdjacent A B rest).2.length = rest.length + 1 := by
  induction rest generalizing A B with
  | nil => simp [contractBestAdjacent]
  | cons C rest ih =>
    simp only [contractBestAdjacent]
    split_ifs
    · simp
    · simp [ih B C]

end SumPlan

section QueryPlan

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem listBMul_contractBestAdjacent (A B : BoolMatrix V) (rest : List (BoolMatrix V)) :
    listBMul (contractBestAdjacent A B rest).2 = listBMul (A :: B :: rest) := by
  induction rest generalizing A B with
  | nil => simp [contractBestAdjacent]
  | cons C rest ih =>
    simp only [contractBestAdjacent]
    split_ifs
    · simp [bMul_assoc]
    · simp only [listBMul_cons, ih B C]

/-- Greedy adjacent product planner (Section 4.6, `main.tex:302`): repeatedly contracts the
adjacent pair `(A_i, A_{i+1})` minimizing `|A_i| + |A_{i+1}|` until one matrix remains. -/
public def greedyMulPlan : List (BoolMatrix V) → BoolMatrix V
  | [] => bId
  | [A] => A
  | A :: B :: rest => greedyMulPlan (contractBestAdjacent A B rest).2
termination_by l => l.length
decreasing_by
  have hlen := contractBestAdjacent_length A B rest
  simp only [List.length_cons]
  omega

/-- Correctness of the greedy adjacent product planner (Section 4.6, `main.tex:302`):
for every list of Boolean matrices, `greedyMulPlan l = listBMul l`. -/
public theorem greedyMulPlan_eq_listBMul (l : List (BoolMatrix V)) :
    greedyMulPlan l = listBMul l := by
  fun_induction greedyMulPlan l with
  | case1 => simp
  | case2 A => simp
  | case3 A B rest ih =>
    rw [ih, listBMul_contractBestAdjacent]

/-- Left-to-right row-restricted product chain `(⟨r⟩A₁ × A₂) × ⋯ × A_m` (`main.tex:311`). -/
public def rowRestrictedChainMul (r : V) : List (BoolMatrix V) → BoolMatrix V
  | [] => rowRestrict r bId
  | A :: As => As.foldl bMul (rowRestrict r A)

private theorem foldl_bMul_eq (acc : BoolMatrix V) (As : List (BoolMatrix V)) :
    As.foldl bMul acc = bMul acc (listBMul As) := by
  induction As generalizing acc with
  | nil => simp
  | cons B Bs ih =>
    simp only [List.foldl_cons, ih, listBMul_cons, bMul_assoc]

/-- Correctness of the left-to-right row-restricted product chain (`main.tex:311`). -/
public theorem rowRestrictedChainMul_eq (r : V) (As : List (BoolMatrix V)) :
    rowRestrictedChainMul r As = rowRestrict r (listBMul As) := by
  cases As with
  | nil => simp [rowRestrictedChainMul]
  | cons A As =>
    simp only [rowRestrictedChainMul, foldl_bMul_eq, listBMul_cons, rowRestrict_bMul]

/-- Row-sparsity preservation along left-to-right multiplication: multiplying a row-`r`-restricted
matrix on the right keeps all other rows zero (`main.tex:311`). -/
public theorem rowRestrict_rowRestrictedChainMul (r : V) (As : List (BoolMatrix V)) :
    rowRestrict r (rowRestrictedChainMul r As) = rowRestrictedChainMul r As := by
  rw [rowRestrictedChainMul_eq, rowRestrict_idem]

/-- Right-to-left column-restricted product chain `A₁ × ⋯ × (A_{m-1} × A_m⟨c⟩)`
(`main.tex:311`). -/
public def colRestrictedChainMul (c : V) : List (BoolMatrix V) → BoolMatrix V
  | [] => colRestrict c bId
  | [A] => colRestrict c A
  | A :: B :: As => bMul A (colRestrictedChainMul c (B :: As))

/-- Correctness of the right-to-left column-restricted product chain (`main.tex:311`). -/
public theorem colRestrictedChainMul_eq (c : V) (As : List (BoolMatrix V)) :
    colRestrictedChainMul c As = colRestrict c (listBMul As) := by
  match As with
  | [] => simp [colRestrictedChainMul]
  | [A] => simp [colRestrictedChainMul]
  | A :: B :: As =>
    simp only [colRestrictedChainMul, colRestrictedChainMul_eq c (B :: As), listBMul_cons,
      colRestrict_bMul]

/-- Closure-idempotence simplification on 2RE syntax trees (Section 4.6, `main.tex:285`):
reduces `(E*)*`, `(E*)⁺`, and `(E⁺)*` to `E*`, and `(E⁺)⁺` to `E⁺`. -/
public def simplifyClosures {P : Type*} : TwoWayRegex P → TwoWayRegex P
  | .eps => .eps
  | .atom c => .atom c
  | .alt e₁ e₂ => .alt (simplifyClosures e₁) (simplifyClosures e₂)
  | .concat e₁ e₂ => .concat (simplifyClosures e₁) (simplifyClosures e₂)
  | .star e =>
    match simplifyClosures e with
    | .star e' => .star e'
    | .plus e' => .star e'
    | e' => .star e'
  | .plus e =>
    match simplifyClosures e with
    | .star e' => .star e'
    | .plus e' => .plus e'
    | e' => .plus e'

/-- `simplifyClosures` preserves exact Boolean-matrix semantics (`main.tex:285`). -/
public theorem eval2RE_simplifyClosures {P : Type*} [DecidableEq P]
    (G : LabeledGraph V P) (e : TwoWayRegex P) :
    eval2RE G (simplifyClosures e) = eval2RE G e := by
  induction e with
  | eps => rfl
  | atom c => rfl
  | alt e₁ e₂ ih₁ ih₂ => simp [simplifyClosures, eval2RE, ih₁, ih₂]
  | concat e₁ e₂ ih₁ ih₂ => simp [simplifyClosures, eval2RE, ih₁, ih₂]
  | star e ih =>
    simp only [simplifyClosures]
    cases hs : simplifyClosures e with
    | star e' =>
      simp only [eval2RE]
      rw [← ih, hs, eval2RE, bReflTransClosure_bReflTransClosure]
    | plus e' =>
      simp only [eval2RE]
      rw [← ih, hs, eval2RE, bReflTransClosure_bTransClosure]
    | atom _ =>
      simp only [eval2RE]
      rw [← ih, hs]
    | eps | alt _ _ | concat _ _ =>
      simp only [eval2RE]
      rw [← ih, hs]
      rfl
  | plus e ih =>
    simp only [simplifyClosures]
    cases hs : simplifyClosures e with
    | star e' =>
      simp only [eval2RE]
      rw [← ih, hs, eval2RE, bTransClosure_bReflTransClosure]
    | plus e' =>
      simp only [eval2RE]
      rw [← ih, hs, eval2RE, bTransClosure_bTransClosure]
    | atom _ =>
      simp only [eval2RE]
      rw [← ih, hs]
    | eps | alt _ _ | concat _ _ =>
      simp only [eval2RE]
      rw [← ih, hs]
      rfl

/-- Optimized query-plan evaluator combining closure simplification (`main.tex:285`),
Furman's squaring closure (`main.tex:256-258`), linear restricted closures (`main.tex:273-279`),
restriction inheritance (`main.tex:313`), and fused closure-product iterations
(`main.tex:315`). -/
public def evalOptimizedPlan {P : Type*} [DecidableEq P]
    (G : LabeledGraph V P) (r? c? : Option V) : TwoWayRegex P → BoolMatrix V
  | .eps => optRestrict r? c? bId
  | .atom (.fwd p) => optRestrict r? c? (labelMatrix G p)
  | .atom (.inv p) => optRestrict r? c? (labelMatrix G p)ᵀ
  | .alt e₁ e₂ =>
    bAdd (evalOptimizedPlan G r? c? e₁) (evalOptimizedPlan G r? c? e₂)
  | .concat e₁ e₂ =>
    match r?, c?, e₁, e₂ with
    | none, some c, .plus a, b =>
      fusedLeftTransColIter (evalOptimizedPlan G none none a)
        (evalOptimizedPlan G none none b) c (Fintype.card V)
    | none, some c, .star a, b =>
      fusedLeftReflTransColIter (evalOptimizedPlan G none none a)
        (evalOptimizedPlan G none none b) c (Fintype.card V)
    | some r, none, a, .plus b =>
      fusedRightTransRowIter (evalOptimizedPlan G none none a)
        (evalOptimizedPlan G none none b) r (Fintype.card V)
    | some r, none, a, .star b =>
      fusedRightReflTransRowIter (evalOptimizedPlan G none none a)
        (evalOptimizedPlan G none none b) r (Fintype.card V)
    | some r, some c, .plus a, b =>
      rowRestrict r (fusedLeftTransColIter (evalOptimizedPlan G none none a)
        (evalOptimizedPlan G none none b) c (Fintype.card V))
    | some r, some c, .star a, b =>
      rowRestrict r (fusedLeftReflTransColIter (evalOptimizedPlan G none none a)
        (evalOptimizedPlan G none none b) c (Fintype.card V))
    | _, _, a, b =>
      bMul (evalOptimizedPlan G r? none a) (evalOptimizedPlan G none c? b)
  | .star e =>
    let A := evalOptimizedPlan G none none e
    match r?, c? with
    | none, none => bAdd bId (furmanIter (Nat.clog 2 (Fintype.card V)) A)
    | none, some c => colReflTransClosureIter A c (Fintype.card V)
    | some r, none => rowReflTransClosureIter A r (Fintype.card V)
    | some r, some c => rowRestrict r (colReflTransClosureIter A c (Fintype.card V))
  | .plus e =>
    let A := evalOptimizedPlan G none none e
    match r?, c? with
    | none, none => furmanIter (Nat.clog 2 (Fintype.card V)) A
    | none, some c => colTransClosureIter A c (Fintype.card V)
    | some r, none => rowTransClosureIter A r (Fintype.card V)
    | some r, some c => rowRestrict r (colTransClosureIter A c (Fintype.card V))

/-- Main query-plan equivalence theorem (Sections 4.4–4.6, `main.tex:256-315`):
the optimized restricted query plan computes the exact same Boolean matrix as restricting
`ℳ(E)` by `(r?, c?)`. -/
public theorem evalOptimizedPlan_eq_optRestrict_eval2RE {P : Type*} [DecidableEq P]
    (G : LabeledGraph V P) (r? c? : Option V) (e : TwoWayRegex P) :
    evalOptimizedPlan G r? c? e = optRestrict r? c? (eval2RE G e) := by
  fun_induction evalOptimizedPlan G r? c? e with
  | case1 => rfl
  | case2 => rfl
  | case3 => rfl
  | case4 r? c? e₁ e₂ ih₁ ih₂ =>
    rw [ih₁, ih₂, eval2RE, optRestrict_bAdd]
  | case5 c a b iha ihb =>
    rw [iha, ihb]
    simp only [optRestrict_none_none, optRestrict_none_some, eval2RE]
    exact fusedLeftTransColIter_eq _ _ c le_rfl
  | case6 c a b iha ihb =>
    rw [iha, ihb]
    simp only [optRestrict_none_none, optRestrict_none_some, eval2RE]
    exact fusedLeftReflTransColIter_eq _ _ c le_rfl
  | case7 r a b iha ihb =>
    rw [iha, ihb]
    simp only [optRestrict_none_none, optRestrict_some_none, eval2RE]
    exact fusedRightTransRowIter_eq _ _ r le_rfl
  | case8 r a b iha ihb =>
    rw [iha, ihb]
    simp only [optRestrict_none_none, optRestrict_some_none, eval2RE]
    exact fusedRightReflTransRowIter_eq _ _ r le_rfl
  | case9 r c a b iha ihb =>
    rw [iha, ihb]
    simp only [optRestrict_none_none, optRestrict_some_some, eval2RE]
    rw [fusedLeftTransColIter_eq _ _ c le_rfl, rowRestrict_colRestrict_comm,
      cellRestrict_eq_colRestrict_rowRestrict]
  | case10 r c a b iha ihb =>
    rw [iha, ihb]
    simp only [optRestrict_none_none, optRestrict_some_some, eval2RE]
    rw [fusedLeftReflTransColIter_eq _ _ c le_rfl, rowRestrict_colRestrict_comm,
      cellRestrict_eq_colRestrict_rowRestrict]
  | case11 r? c? a b _ _ _ _ _ _ iha ihb =>
    rw [iha, ihb, eval2RE, optRestrict_bMul]
  | case12 e A ihe =>
    simp only [optRestrict_none_none] at ihe ⊢
    rw [show A = eval2RE G e from ihe, eval2RE, furmanIter_clog_eq_bTransClosure,
      bReflTransClosure_eq_bAdd]
  | case13 e A c ihe =>
    simp only [optRestrict_none_none] at ihe
    rw [show A = eval2RE G e from ihe, eval2RE, optRestrict_none_some]
    exact colReflTransClosureIter_eq_colRestrict_bReflTransClosure _ _ le_rfl
  | case14 e A r ihe =>
    simp only [optRestrict_none_none] at ihe
    rw [show A = eval2RE G e from ihe, eval2RE, optRestrict_some_none]
    exact rowReflTransClosureIter_eq_rowRestrict_bReflTransClosure _ _ le_rfl
  | case15 e A r c ihe =>
    simp only [optRestrict_none_none] at ihe
    rw [show A = eval2RE G e from ihe, eval2RE, optRestrict_some_some,
      colReflTransClosureIter_eq_colRestrict_bReflTransClosure _ _ le_rfl,
      rowRestrict_colRestrict_comm, cellRestrict_eq_colRestrict_rowRestrict]
  | case16 e A ihe =>
    simp only [optRestrict_none_none] at ihe ⊢
    rw [show A = eval2RE G e from ihe, eval2RE, furmanIter_clog_eq_bTransClosure]
  | case17 e A c ihe =>
    simp only [optRestrict_none_none] at ihe
    rw [show A = eval2RE G e from ihe, eval2RE, optRestrict_none_some]
    exact colTransClosureIter_eq_colRestrict_bTransClosure _ _ le_rfl
  | case18 e A r ihe =>
    simp only [optRestrict_none_none] at ihe
    rw [show A = eval2RE G e from ihe, eval2RE, optRestrict_some_none]
    exact rowTransClosureIter_eq_rowRestrict_bTransClosure _ _ le_rfl
  | case19 e A r c ihe =>
    simp only [optRestrict_none_none] at ihe
    rw [show A = eval2RE G e from ihe, eval2RE, optRestrict_some_some,
      colTransClosureIter_eq_colRestrict_bTransClosure _ _ le_rfl,
      rowRestrict_colRestrict_comm, cellRestrict_eq_colRestrict_rowRestrict]

/-- End-to-end optimized 2RPQ evaluator applying closure simplification followed by
`evalOptimizedPlan` (`main.tex:163-169, 281-315`). -/
public def evalOptimized2RPQ {ϕ P : Type*} [DecidableEq P]
    (G : LabeledGraph V P) (R : TwoWayRPQ ϕ V P) : BoolMatrix V :=
  let r? := match R.src with | .const x => some x | .var _ => none
  let c? := match R.dst with | .const y => some y | .var _ => none
  evalOptimizedPlan G r? c? (simplifyClosures R.regex)

/-- End-to-end correctness of the optimized 2RPQ query planner (`main.tex:163-169, 281-315`). -/
public theorem evalOptimized2RPQ_eq_matrixEval2RPQ {ϕ P : Type*} [DecidableEq P]
    (G : LabeledGraph V P) (R : TwoWayRPQ ϕ V P) :
    evalOptimized2RPQ G R = matrixEval2RPQ G R := by
  rcases R with ⟨src, e, dst⟩
  cases src <;> cases dst <;>
    simp [evalOptimized2RPQ, evalOptimizedPlan_eq_optRestrict_eval2RE, eval2RE_simplifyClosures,
      matrixEval2RPQ]

end QueryPlan

end Papers.arxiv_2307_14930
