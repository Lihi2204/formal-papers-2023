module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: DARÍO GARCÍA, MELISSA ROBLES,
   "PSEUDOFINITENESS AND MEASURABILITY OF THE EVERYWHERE INFINITE FOREST", arXiv:2309.00991,
   https://arxiv.org/abs/2309.00991, DOI: https://doi.org/10.1017/jsl.2025.10172. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.ModelTheory.Graph
public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.ModelTheory.Ultraproducts
public import Mathlib.Order.CompleteLattice.Finset
public import PaperLib.Combinatorics.SimpleGraph.AvoidBranchSphere
public import PaperLib.Combinatorics.SimpleGraph.EdgeLift
public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import PaperLib.ModelTheory.Classification.Forking
public import PaperLib.ModelTheory.Counting.ExactClass
public import PaperLib.ModelTheory.LinearOrder.QuantifierElimination
public import PaperLib.ModelTheory.Stability.DefinableClosure
public import PaperLib.ModelTheory.Stability.OrdinalMorleyRank
public import PaperLib.SetTheory.Ordinal.Hessenberg

/-!
# Core Definitions for the Everywhere Infinite Forest (`arXiv:2309.00991v1`)

Shared definitions and `@[simp]` API lemmas for Darío García & Melissa Robles,
*"Pseudofiniteness and measurability of the everywhere infinite forest"*,
*Journal of Symbolic Logic* (2025), DOI `10.1017/jsl.2025.10172` (`arXiv:2309.00991v1`),
verified under standard Lean axioms:

* **Section 1**: General pseudofiniteness predicates `IsPseudofiniteStructure` and
  `IsPseudofiniteTheory`, degree formulas `degAtLeastFormula`, `degExactFormula`, and the
  sentence `sigmaRT3` (`\sigma` / `\sigma_{(1,3;4)}`) satisfied by the rooted $3$-branching tree
  $\textsc{RT}_3$.
* **Section 2**: Path vertex sets `pathSet` ($P(a, b)$), connected closure `connClosure`
  ($\mathrm{conn}(A)$), convex closure `convClosure` ($\mathrm{conv}(A)$), relative degree
  `convDeg` ($\deg_A(c)$), the distance language `distLang` ($\mathcal{L}' = \{D_k : k < \omega\}$),
  and first-order path-distance formulas `graphPathFormula`, `graphDistFormula` in
  `Language.graph`.
* **Section 3**: First-order sentences `degAtLeastSentence` ($\sigma_n$), `degExactSentence`,
  `noCycleSentence` ($\tau_n$), theories `T_infty` ($\mathcal{T}_\infty$) and `T_reg`
  ($\mathcal{T}_r$) in both `Language.graph` and `distLang`, `IsTrivialPregeometry`,
  `SURankGe` / `HasSURank`, `ordinalDist` ($D(b/A)$), and `NonForkingSets`
  ($A \mathrel{\downarrow}_C B$).
* **Section 4**: High-girth increasing-degree ultraproduct predicate `IsForestUltraproduct`
  and nonstandard evaluation helpers `nonstdAlpha`, `nonstdBeta`, `evalNonstdPoly`,
  `nonstdCardGraph`, and `nonstdCardDist` in $\mathbb{Z}^{\mathcal{U}}$.
* **Section 6**: Bivariate monomial pair-degree `monomialPairDeg`, lexicographic leading degree
  `leadingPairDeg`, leading coefficient `leadingCoeffLex`, and leading monomial
  `leadingMonomialLex` in $\mathbb{Z}[t_1, t_2]$.

## Main declarations

- `IsPseudofiniteStructure`, `IsPseudofiniteTheory`, `degAtLeastFormula`, `degExactFormula`,
  `sigmaRT3`
- `pathSet`, `connClosure`, `convClosure`, `convDeg`, `distLang`, `distStructure`,
  `graphPathFormula`, `graphDistFormula`
- `degAtLeastSentence`, `degExactSentence`, `noCycleSentence`, `T_infty`, `T_reg`, `T_reg_inf`,
  `T_infty_dist`, `T_reg_dist`, `T_reg_inf_dist`, `IsTrivialPregeometry`, `SURankGe`, `HasSURank`,
  `HasTypeOrdMorleyRank`, `ordinalDist`, `tupleOrdinalDist`, `NonForkingSets`
- `IsForestUltraproduct`, `nonstdAlpha`, `nonstdBeta`, `evalNonstdPoly`, `nonstdCardGraph`,
  `nonstdCardDist`
- `monomialPairDeg`, `leadingPairDeg`, `leadingExpLex`, `leadingCoeffLex`, `leadingMonomialLex`

## Source correspondence

- `main.tex` (`arXiv:2309.00991v1`):
  - §1 (`L195`, `L456`): `IsPseudofiniteStructure`, `IsPseudofiniteTheory`, `sigmaRT3`
  - `\label{unique-path-v0}` & §2 defs (`L483–515`): `pathSet`, `connClosure`, `convClosure`,
    `convDeg`, `distLang`, `distStructure`, `graphPathFormula`, `graphDistFormula`
  - `\label{def:Tinfty}`, §3.2 defs (`L739–881`, `L936`): `T_infty`, `T_reg`,
    `T_infty_dist`, `T_reg_dist`, `SURankGe`, `ordinalDist`, `tupleOrdinalDist`, `NonForkingSets`
  - `\label{def-ultraprod-Tinfty}` (`L1042`): `IsForestUltraproduct`, `nonstdAlpha`, `nonstdBeta`,
    `evalNonstdPoly`, `nonstdCardGraph`
  - §6 def (`L1251–1254`): `monomialPairDeg`, `leadingPairDeg`, `leadingCoeffLex`,
    `leadingMonomialLex`

## Formalization notes

- In `\label{def:Tr}` (`L745–751`), the infinity axiom scheme on `L747` is commented out in the
  compiled TeX; both the literal theory `T_reg r` and its infinite-model counterpart `T_reg_inf r`
  are provided here (for `r ≥ 2`, every nonempty model of `T_reg r` is automatically infinite).
-/

public section

namespace Papers.arxiv_2309_00991

open FirstOrder FirstOrder.Language SimpleGraph Set Cardinal Ordinal

universe u v w uO

/-! ## Section 1: Pseudofiniteness and the Sentence $\sigma$ -/

/-- An `L`-structure `M` is **pseudofinite** if every `L`-sentence satisfied by `M` has a nonempty
finite `L`-model. -/
def IsPseudofiniteStructure (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ σ : L.Sentence, M ⊨ σ →
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (_ : L.Structure W), W ⊨ σ

/-- Unfolding lemma for `IsPseudofiniteStructure`. -/
theorem isPseudofiniteStructure_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsPseudofiniteStructure L M =
      (∀ σ : L.Sentence, M ⊨ σ →
        ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (_ : L.Structure W), W ⊨ σ) := by
  rfl

@[simp]
theorem isPseudofiniteStructure_iff {L : Language.{u, v}} {M : Type w} [L.Structure M] :
    IsPseudofiniteStructure L M ↔
      ∀ σ : L.Sentence, M ⊨ σ →
        ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (_ : L.Structure W), W ⊨ σ := Iff.rfl

/-- An `L`-theory `T` is **pseudofinite** if it is modeled by an infinite ultraproduct of nonempty
finite `L`-structures with respect to a non-principal (cofinite) ultrafilter on `ℕ`. -/
def IsPseudofiniteTheory (L : Language.{u, v}) (T : L.Theory) : Prop :=
  ∃ (V : ℕ → Type) (_ : ∀ k, Fintype (V k)) (_ : ∀ k, Nonempty (V k))
    (_ : ∀ k, L.Structure (V k)) (U : Ultrafilter ℕ),
    (U : Filter ℕ) ≤ Filter.cofinite ∧
      Infinite ((U : Filter ℕ).Product V) ∧
      ((U : Filter ℕ).Product V) ⊨ T

/-- Unfolding lemma for `IsPseudofiniteTheory`. -/
theorem isPseudofiniteTheory_def (L : Language.{u, v}) (T : L.Theory) :
    IsPseudofiniteTheory L T =
      ∃ (V : ℕ → Type) (_ : ∀ k, Fintype (V k)) (_ : ∀ k, Nonempty (V k))
        (_ : ∀ k, L.Structure (V k)) (U : Ultrafilter ℕ),
        (U : Filter ℕ) ≤ Filter.cofinite ∧
          Infinite ((U : Filter ℕ).Product V) ∧
          ((U : Filter ℕ).Product V) ⊨ T := by
  rfl

theorem isPseudofiniteTheory_iff {L : Language.{u, v}} {T : L.Theory} :
    IsPseudofiniteTheory L T ↔
      ∃ (V : ℕ → Type) (_ : ∀ k, Fintype (V k)) (_ : ∀ k, Nonempty (V k))
        (_ : ∀ k, L.Structure (V k)) (U : Ultrafilter ℕ),
        (U : Filter ℕ) ≤ Filter.cofinite ∧
          Infinite ((U : Filter ℕ).Product V) ∧
          ((U : Filter ℕ).Product V) ⊨ T := Iff.rfl

private lemma realize_pairwise_ne_iff (L : Language.{u, v}) {M : Type w} [L.Structure M]
    {α : Type*} {n : ℕ} (v : α → M) (y : Fin n → M) :
    (∀ i j : Fin n,
      Formula.Realize (L := L)
        (if i < j then ∼(Term.equal (Term.var (.inr i)) (Term.var (.inr j)))
          else (⊤ : L.Formula (α ⊕ Fin n)))
        (Sum.elim v y)) ↔
      Function.Injective y := by
  constructor
  · intro h i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hi := h i j
      simp only [hlt, ↓reduceIte, Formula.realize_not, Formula.realize_equal,
        Term.realize_var, Sum.elim_inr] at hi
      exact absurd hij hi
    · rfl
    · have hj := h j i
      simp only [hgt, ↓reduceIte, Formula.realize_not, Formula.realize_equal,
        Term.realize_var, Sum.elim_inr] at hj
      exact absurd hij.symm hj
  · intro hinj i j
    split_ifs with hlt
    · simp only [Formula.realize_not, Formula.realize_equal, Term.realize_var, Sum.elim_inr]
      exact fun heq ↦ hlt.ne (hinj heq)
    · simp

/-- `Language.graph` formula in one free variable `Unit` asserting that `x` has at least `n`
distinct neighbors:
$\exists y_1, \dots, y_n (\bigwedge_{i < j} y_i \neq y_j \wedge \bigwedge_i x R y_i)$. -/
noncomputable def degAtLeastFormula (n : ℕ) : Language.graph.Formula Unit :=
  Formula.iExs (Fin n) <|
    (Formula.iInf fun i : Fin n ↦ Formula.iInf fun j : Fin n ↦
      if i < j then ∼(Term.equal (Term.var (.inr i)) (Term.var (.inr j))) else ⊤) ⊓
    (Formula.iInf fun i : Fin n ↦
      Relations.formula₂ adj (Term.var (.inl ())) (Term.var (.inr i)))

@[simp]
theorem realize_degAtLeastFormula {V : Type*} (G : SimpleGraph V) (n : ℕ) (x : Unit → V) :
    @Formula.Realize _ V G.structure _ (degAtLeastFormula n) x ↔
      ∃ y : Fin n → V, Function.Injective y ∧ ∀ i : Fin n, G.Adj (x ()) (y i) := by
  let _ : Language.graph.Structure V := G.structure
  simp only [degAtLeastFormula, Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf,
    Formula.realize_rel₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  exact exists_congr fun y ↦
    and_congr (realize_pairwise_ne_iff Language.graph x y) (forall_congr' fun _ ↦ Iff.rfl)

/-- `Language.graph` formula in one free variable `Unit` asserting that `x` has exact degree `r`:
$\exists y_1,\dots,y_r (\bigwedge_{i<j} y_i \neq y_j \wedge \bigwedge_i x R y_i \wedge
  \forall z (x R z \to \bigvee_i z = y_i))$. -/
noncomputable def degExactFormula (r : ℕ) : Language.graph.Formula Unit :=
  Formula.iExs (Fin r) <|
    (Formula.iInf fun i : Fin r ↦ Formula.iInf fun j : Fin r ↦
      if i < j then ∼(Term.equal (Term.var (.inr i)) (Term.var (.inr j))) else ⊤) ⊓
    (Formula.iInf fun i : Fin r ↦
      Relations.formula₂ adj (Term.var (.inl ())) (Term.var (.inr i))) ⊓
    Formula.iAlls Unit (
      (Relations.formula₂ adj (Term.var (.inl (.inl ()))) (Term.var (.inr ()))).imp
      (Formula.iSup fun i : Fin r ↦
        Term.equal (Term.var (.inr ())) (Term.var (.inl (.inr i)))))

@[simp]
theorem realize_degExactFormula {V : Type*} (G : SimpleGraph V) (r : ℕ) (x : Unit → V) :
    @Formula.Realize _ V G.structure _ (degExactFormula r) x ↔
      ∃ y : Fin r → V, Function.Injective y ∧ (∀ i : Fin r, G.Adj (x ()) (y i)) ∧
        ∀ z : V, G.Adj (x ()) z → ∃ i : Fin r, z = y i := by
  let _ : Language.graph.Structure V := G.structure
  simp only [degExactFormula, Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf,
    Formula.realize_iAlls, Formula.realize_imp, Formula.realize_iSup, Formula.realize_equal,
    Formula.realize_rel₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  refine exists_congr fun y ↦ ?_
  rw [and_assoc, realize_pairwise_ne_iff Language.graph x y]
  refine and_congr_right fun _ ↦ and_congr (forall_congr' fun _ ↦ Iff.rfl) ?_
  exact ⟨fun h z hz ↦ h (fun _ ↦ z) hz, fun h z hz ↦ h (z ()) hz⟩

/-- The sentence $\sigma$:
$\exists x (\deg(x) = 3 \wedge \forall y (y \neq x \to \deg(y) = 4))$. -/
noncomputable def sigmaRT3 : Language.graph.Sentence :=
  Formula.iExs Unit <|
    Formula.relabel Sum.inr (degExactFormula 3) ⊓
    Formula.iAlls Unit (
      (∼(Term.equal (Term.var (.inr ())) (Term.var (.inl (.inr ()))))).imp
      (Formula.relabel (fun _ ↦ .inr ()) (degExactFormula 4)))

@[simp]
theorem realize_sigmaRT3 {V : Type*} (G : SimpleGraph V) :
    @Sentence.Realize _ V G.structure sigmaRT3 ↔
      ∃ x : V,
        (∃ y : Fin 3 → V, Function.Injective y ∧ (∀ i, G.Adj x (y i)) ∧
          ∀ z, G.Adj x z → ∃ i, z = y i) ∧
        ∀ y : V, y ≠ x →
          (∃ w : Fin 4 → V, Function.Injective w ∧ (∀ i, G.Adj y (w i)) ∧
            ∀ z, G.Adj y z → ∃ i, z = w i) := by
  let _ : Language.graph.Structure V := G.structure
  simp only [sigmaRT3, Sentence.Realize, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_relabel, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_not,
    Formula.realize_equal, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨x, hx3, hy4⟩
    refine ⟨x (), (realize_degExactFormula G 3 _).mp hx3, fun y hy ↦ ?_⟩
    exact (realize_degExactFormula G 4 _).mp (hy4 (fun _ ↦ y) hy)
  · rintro ⟨x, hx3, hy4⟩
    refine ⟨fun _ ↦ x, (realize_degExactFormula G 3 _).mpr hx3, fun y hy ↦ ?_⟩
    exact (realize_degExactFormula G 4 _).mpr (hy4 (y ()) hy)

/-! ## Section 2: Acyclic Graph Closures and the Distance Language $\mathcal{L}'$ -/

/-- The path vertex set $P(a, b)$: the set of vertices lying on some simple path between `a` and `b`
in `G` (empty if `a` and `b` lie in different connected components; equal to the support of the
unique simple path from `a` to `b` when `G` is acyclic and `edist a b < ⊤`). -/
def pathSet {V : Type*} (G : SimpleGraph V) (a b : V) : Set V :=
  {v : V | ∃ p : G.Walk a b, p.IsPath ∧ v ∈ p.support}

/-- Unfolding lemma for `pathSet`. -/
theorem pathSet_def {V : Type*} (G : SimpleGraph V) (a b : V) :
    pathSet G a b = {v : V | ∃ p : G.Walk a b, p.IsPath ∧ v ∈ p.support} := by
  rfl

@[simp]
theorem mem_pathSet_iff {V : Type*} {G : SimpleGraph V} {a b v : V} :
    v ∈ pathSet G a b ↔ ∃ p : G.Walk a b, p.IsPath ∧ v ∈ p.support := Iff.rfl

/-- Connected closure $\mathrm{conn}(A)$: vertices at finite distance from some element of `A`. -/
def connClosure {V : Type*} (G : SimpleGraph V) (A : Set V) : Set V :=
  {b : V | ∃ a ∈ A, G.edist b a < ⊤}

/-- Unfolding lemma for `connClosure`. -/
theorem connClosure_def {V : Type*} (G : SimpleGraph V) (A : Set V) :
    connClosure G A = {b : V | ∃ a ∈ A, G.edist b a < ⊤} := by
  rfl

@[simp]
theorem mem_connClosure_iff {V : Type*} {G : SimpleGraph V} {A : Set V} {b : V} :
    b ∈ connClosure G A ↔ ∃ a ∈ A, G.edist b a < ⊤ := Iff.rfl

/-- Convex closure $\mathrm{conv}(A)$:
$A \cup \bigcup \{P(a, a') : a, a' \in A \text{ and } \mathrm{dist}(a, a') < \infty\}$. -/
def convClosure {V : Type*} (G : SimpleGraph V) (A : Set V) : Set V :=
  A ∪ {v : V | ∃ a ∈ A, ∃ a' ∈ A, v ∈ pathSet G a a'}

/-- Unfolding lemma for `convClosure`. -/
theorem convClosure_def {V : Type*} (G : SimpleGraph V) (A : Set V) :
    convClosure G A = A ∪ {v : V | ∃ a ∈ A, ∃ a' ∈ A, v ∈ pathSet G a a'} := by
  rfl

@[simp]
theorem mem_convClosure_iff {V : Type*} {G : SimpleGraph V} {A : Set V} {v : V} :
    v ∈ convClosure G A ↔ ∃ a ∈ A, ∃ a' ∈ A, v ∈ pathSet G a a' := by
  simp only [convClosure, mem_union, mem_ofPred_eq, mem_pathSet_iff]
  refine ⟨?_, fun h ↦ Or.inr h⟩
  rintro (hv | h)
  · exact ⟨v, hv, v, hv, Walk.nil, Walk.IsPath.nil, by simp⟩
  · exact h

/-- Relative degree $\deg_A(c) = |N_G(c) \cap \mathrm{conv}(A)|$. -/
noncomputable def convDeg {V : Type*} (G : SimpleGraph V) (A : Set V) (c : V) : ℕ :=
  (G.neighborSet c ∩ convClosure G A).ncard

/-- Unfolding lemma for `convDeg`. -/
theorem convDeg_def {V : Type*} (G : SimpleGraph V) (A : Set V) (c : V) :
    convDeg G A c = (G.neighborSet c ∩ convClosure G A).ncard := by
  rfl

/-- Relation symbols of the distance language $\mathcal{L}' = \{D_k(x, y) : k < \omega\}$. -/
inductive DistRel : ℕ → Type
  | dist (k : ℕ) : DistRel 2
  deriving DecidableEq

/-- The distance language $\mathcal{L}' = \{D_k(x, y) : k < \omega\}$. -/
@[expose]
def distLang : Language.{0, 0} := ⟨fun _ ↦ Empty, DistRel⟩
  deriving IsRelational

/-- Binary relation symbol $D_k$ in `distLang`. -/
abbrev distRelSym (k : ℕ) : distLang.Relations 2 := DistRel.dist k

/-- Atomic `distLang`-formula $D_k(t_1, t_2)$. -/
def distAtomFormula {α : Type*} (k : ℕ) (t₁ t₂ : distLang.Term α) : distLang.Formula α :=
  Relations.formula₂ (distRelSym k) t₁ t₂

/-- Unfolding lemma for `distAtomFormula`. -/
theorem distAtomFormula_def {α : Type*} (k : ℕ) (t₁ t₂ : distLang.Term α) :
    distAtomFormula k t₁ t₂ = Relations.formula₂ (distRelSym k) t₁ t₂ := by
  rfl

/-- Realization of `distAtomFormula` in an arbitrary `distLang`-structure. -/
theorem realize_distAtomFormula_eq_relMap {M : Type*} [distLang.Structure M] {α : Type*}
    (k : ℕ) (t₁ t₂ : distLang.Term α) (v : α → M) :
    (distAtomFormula k t₁ t₂).Realize v ↔
      Structure.RelMap (distRelSym k) ![t₁.realize v, t₂.realize v] := by
  simp [distAtomFormula]

/-- Atomic `distLang`-bounded formula $D_k(t_1, t_2)$. -/
def distAtomBoundedFormula {α : Type*} {n : ℕ} (k : ℕ)
    (t₁ t₂ : distLang.Term (α ⊕ Fin n)) : distLang.BoundedFormula α n :=
  Relations.boundedFormula₂ (distRelSym k) t₁ t₂

/-- Unfolding lemma for `distAtomBoundedFormula`. -/
theorem distAtomBoundedFormula_def {α : Type*} {n : ℕ} (k : ℕ)
    (t₁ t₂ : distLang.Term (α ⊕ Fin n)) :
    distAtomBoundedFormula k t₁ t₂ = Relations.boundedFormula₂ (distRelSym k) t₁ t₂ := by
  rfl

/-- Realization of `distAtomBoundedFormula` in an arbitrary `distLang`-structure. -/
theorem realize_distAtomBoundedFormula_eq_relMap {M : Type*} [distLang.Structure M]
    {α : Type*} {n : ℕ} (k : ℕ) (t₁ t₂ : distLang.Term (α ⊕ Fin n)) (v : α → M)
    (xs : Fin n → M) :
    (distAtomBoundedFormula k t₁ t₂).Realize v xs ↔
      Structure.RelMap (distRelSym k)
        ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by
  simp [distAtomBoundedFormula]

/-- Canonical `distLang.Structure V` induced by a simple graph `G : SimpleGraph V`, interpreting
$D_k(a, b)$ as `G.edist a b = k`. -/
@[instance_reducible]
def distStructure {V : Type*} (G : SimpleGraph V) : distLang.Structure V where
  RelMap
    | .dist k => fun x ↦ G.edist (x 0) (x 1) = k

@[simp]
theorem relMap_distStructure {V : Type*} (G : SimpleGraph V) (k : ℕ) (x : Fin 2 → V) :
    @Structure.RelMap distLang V (distStructure G) 2 (DistRel.dist k) x ↔
      G.edist (x 0) (x 1) = k := by
  rfl

@[simp]
theorem realize_distAtomFormula {V : Type*} (G : SimpleGraph V) {α : Type*} (k : ℕ)
    (t₁ t₂ : distLang.Term α) (v : α → V) :
    @Formula.Realize distLang V (distStructure G) α (distAtomFormula k t₁ t₂) v ↔
      G.edist (@Term.realize distLang V (distStructure G) α v t₁)
        (@Term.realize distLang V (distStructure G) α v t₂) = k := by
  let _ : distLang.Structure V := distStructure G
  simp [distAtomFormula]

/-- First-order `Language.graph`-formula expressing the existence of a simple path of length `k`
between `x` and `y`:
$\exists z_0,\dots,z_k (x = z_0 \wedge y = z_k \wedge \bigwedge_{i < j} z_i \neq z_j \wedge
  \bigwedge_{i=0}^{k-1} z_i R z_{i+1})$. -/
noncomputable def graphPathFormula {α : Type*} (k : ℕ) (x y : α) : Language.graph.Formula α :=
  Formula.iExs (Fin (k + 1)) <|
    Term.equal (Term.var (.inl x)) (Term.var (.inr ⟨0, Nat.zero_lt_succ k⟩)) ⊓
    Term.equal (Term.var (.inl y)) (Term.var (.inr ⟨k, Nat.lt_succ_self k⟩)) ⊓
    (Formula.iInf fun i : Fin (k + 1) ↦ Formula.iInf fun j : Fin (k + 1) ↦
      if i < j then ∼(Term.equal (Term.var (.inr i)) (Term.var (.inr j))) else ⊤) ⊓
    (Formula.iInf fun i : Fin k ↦
      Relations.formula₂ adj
        (Term.var (.inr (Fin.castSucc i))) (Term.var (.inr (Fin.succ i))))

/-- Unfolding lemma for `graphPathFormula`. -/
theorem graphPathFormula_def {α : Type*} (k : ℕ) (x y : α) :
    graphPathFormula k x y =
      Formula.iExs (Fin (k + 1)) (
        Term.equal (Term.var (.inl x)) (Term.var (.inr ⟨0, Nat.zero_lt_succ k⟩)) ⊓
        Term.equal (Term.var (.inl y)) (Term.var (.inr ⟨k, Nat.lt_succ_self k⟩)) ⊓
        (Formula.iInf fun i : Fin (k + 1) ↦ Formula.iInf fun j : Fin (k + 1) ↦
          if i < j then ∼(Term.equal (Term.var (.inr i)) (Term.var (.inr j))) else ⊤) ⊓
        (Formula.iInf fun i : Fin k ↦
          Relations.formula₂ adj
            (Term.var (.inr (Fin.castSucc i))) (Term.var (.inr (Fin.succ i))))) := by
  rfl

@[simp]
theorem realize_graphPathFormula {V : Type*} (G : SimpleGraph V) {α : Type*} (k : ℕ)
    (x y : α) (v : α → V) :
    @Formula.Realize _ V G.structure α (graphPathFormula k x y) v ↔
      ∃ z : Fin (k + 1) → V, z ⟨0, Nat.zero_lt_succ k⟩ = v x ∧
        z ⟨k, Nat.lt_succ_self k⟩ = v y ∧
        Function.Injective z ∧
        ∀ i : Fin k, G.Adj (z (Fin.castSucc i)) (z (Fin.succ i)) := by
  let _ : Language.graph.Structure V := G.structure
  simp only [graphPathFormula, Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf,
    Formula.realize_equal, Formula.realize_rel₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  refine exists_congr fun z ↦ ?_
  rw [realize_pairwise_ne_iff Language.graph v z]
  exact ⟨fun ⟨⟨⟨hx, hy⟩, hinj⟩, hadj⟩ ↦ ⟨hx.symm, hy.symm, hinj, hadj⟩,
    fun ⟨hx, hy, hinj, hadj⟩ ↦ ⟨⟨⟨hx.symm, hy.symm⟩, hinj⟩, hadj⟩⟩

/-- First-order `Language.graph`-formula expressing exact graph distance $\mathrm{dist}_G(x, y) = k$
in arbitrary graphs: there exists a path of length `k` from `x` to `y` and no path of length `< k`.
-/
noncomputable def graphDistFormula {α : Type*} (k : ℕ) (x y : α) : Language.graph.Formula α :=
  graphPathFormula k x y ⊓
    Formula.iInf fun j : Fin k ↦ ∼(graphPathFormula j.1 x y)

/-- Unfolding lemma for `graphDistFormula`. -/
theorem graphDistFormula_def {α : Type*} (k : ℕ) (x y : α) :
    graphDistFormula k x y =
      graphPathFormula k x y ⊓ Formula.iInf fun j : Fin k ↦ ∼(graphPathFormula j.1 x y) := by
  rfl

/-! ## Section 3: Theories $\mathcal{T}_\infty$ and $\mathcal{T}_r$, Ranks, and Non-Forking -/

/-- Sentence $\sigma_n$: every vertex has degree at least $n$. -/
noncomputable def degAtLeastSentence (n : ℕ) : Language.graph.Sentence :=
  Formula.iAlls Unit (Formula.relabel Sum.inr (degAtLeastFormula n))

@[simp]
theorem realize_degAtLeastSentence {V : Type*} (G : SimpleGraph V) (n : ℕ) :
    @Sentence.Realize _ V G.structure (degAtLeastSentence n) ↔
      ∀ x : V, ∃ y : Fin n → V, Function.Injective y ∧ ∀ i : Fin n, G.Adj x (y i) := by
  let _ : Language.graph.Structure V := G.structure
  simp only [degAtLeastSentence, Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel]
  exact ⟨fun h x ↦ (realize_degAtLeastFormula G n (fun _ ↦ x)).mp (h (fun _ ↦ x)),
    fun h x ↦ (realize_degAtLeastFormula G n _).mpr (h (x ()))⟩

/-- Sentence asserting every vertex has exact degree $r$. -/
noncomputable def degExactSentence (r : ℕ) : Language.graph.Sentence :=
  Formula.iAlls Unit (Formula.relabel Sum.inr (degExactFormula r))

@[simp]
theorem realize_degExactSentence {V : Type*} (G : SimpleGraph V) (r : ℕ) :
    @Sentence.Realize _ V G.structure (degExactSentence r) ↔
      ∀ x : V, ∃ y : Fin r → V, Function.Injective y ∧ (∀ i : Fin r, G.Adj x (y i)) ∧
        ∀ z : V, G.Adj x z → ∃ i : Fin r, z = y i := by
  let _ : Language.graph.Structure V := G.structure
  simp only [degExactSentence, Sentence.Realize, Formula.realize_iAlls, Formula.realize_relabel]
  exact ⟨fun h x ↦ (realize_degExactFormula G r (fun _ ↦ x)).mp (h (fun _ ↦ x)),
    fun h x ↦ (realize_degExactFormula G r _).mpr (h (x ()))⟩

/-- Sentence $\tau_n$ (for $n \ge 3$): there is no simple cycle of length $n$,
$\forall y_1,\dots,y_n \neg (\bigwedge_{i<j} y_i \neq y_j \wedge
  \bigwedge_{i=0}^{n-2} y_i R y_{i+1} \wedge y_{n-1} R y_0)$. -/
noncomputable def noCycleSentence (n : ℕ) : Language.graph.Sentence :=
  if h : 3 ≤ n then
    Formula.iAlls (Fin n) <| ∼(
      (Formula.iInf fun i : Fin n ↦ Formula.iInf fun j : Fin n ↦
        if i < j then ∼(Term.equal (Term.var (.inr i)) (Term.var (.inr j))) else ⊤) ⊓
      (Formula.iInf fun i : Fin (n - 1) ↦
        Relations.formula₂ adj
          (Term.var (.inr ⟨i.1, by omega⟩))
          (Term.var (.inr ⟨i.1 + 1, by omega⟩))) ⊓
      Relations.formula₂ adj
        (Term.var (.inr ⟨n - 1, by omega⟩))
        (Term.var (.inr ⟨0, by omega⟩)))
  else ⊤

/-- Realization of `noCycleSentence n` on `G.structure` for `3 ≤ n`. -/
theorem realize_noCycleSentence_of_three_le {V : Type*} (G : SimpleGraph V) {n : ℕ}
    (hn : 3 ≤ n) :
    @Sentence.Realize _ V G.structure (noCycleSentence n) ↔
      ∀ y : Fin n → V, Function.Injective y →
        (∀ i : Fin (n - 1), G.Adj (y ⟨i.1, by omega⟩) (y ⟨i.1 + 1, by omega⟩)) →
        ¬ G.Adj (y ⟨n - 1, by omega⟩) (y ⟨0, by omega⟩) := by
  let _ : Language.graph.Structure V := G.structure
  simp only [noCycleSentence, hn, ↓reduceDIte, Sentence.Realize, Formula.realize_iAlls,
    Formula.realize_not, Formula.realize_inf, Formula.realize_iInf, Formula.realize_rel₂,
    Term.realize_var, Sum.elim_inr]
  refine forall_congr' fun y ↦ ?_
  have hinj := realize_pairwise_ne_iff Language.graph (default : Empty → V) y
  have heta : (fun a ↦ Sum.elim (default : Empty → V) y a) = Sum.elim default y := rfl
  rw [heta, hinj]
  tauto

/-- Realization of `noCycleSentence n` when `n < 3` (trivially true). -/
theorem realize_noCycleSentence_of_lt_three {V : Type*} (G : SimpleGraph V) {n : ℕ}
    (hn : n < 3) :
    @Sentence.Realize _ V G.structure (noCycleSentence n) := by
  let _ : Language.graph.Structure V := G.structure
  have h : ¬ 3 ≤ n := by omega
  simp [noCycleSentence, h]

/-- Theory $\mathcal{T}_\infty$ of the **everywhere infinite forest** (infinite-branching tree) in
`Language.graph`: simple graph axioms together with $\{\sigma_n : n < \omega\}$ and
$\{\tau_n : n < \omega\}$. -/
noncomputable def T_infty : Language.graph.Theory :=
  Theory.simpleGraph ∪
    Set.range degAtLeastSentence ∪
    Set.range noCycleSentence

/-- Unfolding lemma for `T_infty`. -/
theorem T_infty_def :
    T_infty =
      Theory.simpleGraph ∪ Set.range degAtLeastSentence ∪ Set.range noCycleSentence := by
  rfl

/-- Theory $\mathcal{T}_r$ of the **$r$-regular acyclic graph**: simple graph axioms, exact degree
$r$ at every vertex, and $\{\tau_n : n < \omega\}$. -/
noncomputable def T_reg (r : ℕ) : Language.graph.Theory :=
  Theory.simpleGraph ∪ {degExactSentence r} ∪ Set.range noCycleSentence

/-- Unfolding lemma for `T_reg`. -/
theorem T_reg_def (r : ℕ) :
    T_reg r = Theory.simpleGraph ∪ {degExactSentence r} ∪ Set.range noCycleSentence := by
  rfl

/-- Sentence asserting there exist at least `n` distinct elements. -/
noncomputable def cardAtLeastSentence (L : Language.{u, v}) (n : ℕ) : L.Sentence :=
  Formula.iExs (Fin n) <|
    Formula.iInf fun i : Fin n ↦ Formula.iInf fun j : Fin n ↦
      if i < j then ∼(Term.equal (Term.var (.inr i)) (Term.var (.inr j))) else ⊤

@[simp]
theorem realize_cardAtLeastSentence {L : Language.{u, v}} {M : Type w} [L.Structure M] (n : ℕ) :
    M ⊨ cardAtLeastSentence L n ↔ ∃ x : Fin n → M, Function.Injective x := by
  simp only [cardAtLeastSentence, Sentence.Realize, Formula.realize_iExs, Formula.realize_iInf]
  exact exists_congr fun x ↦ realize_pairwise_ne_iff L (default : Empty → M) x

/-- Infinite-model counterpart $\mathcal{T}_r^{\mathrm{inf}}$ of $\mathcal{T}_r$ adjoining the
infinity axiom scheme; coincides with `T_reg r` on all nonempty models whenever `r ≥ 2`. -/
noncomputable def T_reg_inf (r : ℕ) : Language.graph.Theory :=
  T_reg r ∪ Set.range (cardAtLeastSentence Language.graph)

/-- Unfolding lemma for `T_reg_inf`. -/
theorem T_reg_inf_def (r : ℕ) :
    T_reg_inf r = T_reg r ∪ Set.range (cardAtLeastSentence Language.graph) := by
  rfl

/-- Canonical language homomorphism `graphToDistLHom : Language.graph →ᴸ distLang` mapping the
edge relation `adj` to `D_1` (`DistRel.dist 1`). -/
@[expose]
def graphToDistLHom : Language.graph →ᴸ distLang where
  onFunction {_} f := Empty.elim f
  onRelation
    | _, graphRel.adj => DistRel.dist 1

/-- Explicit `distLang`-sentence defining $D_k$ in terms of simple $D_1$-paths of length `k`:
$\forall x, y (D_k(x, y) \leftrightarrow \varphi_{\mathrm{path}, k}(x, y))$. -/
noncomputable def distDefSentence (k : ℕ) : distLang.Sentence :=
  Formula.iAlls (Fin 2) <|
    (distAtomFormula k (Term.var (.inr 0)) (Term.var (.inr 1))).iff
      (Formula.relabel Sum.inr (graphToDistLHom.onFormula (graphPathFormula k 0 1)))

/-- Unfolding lemma for `distDefSentence`. -/
theorem distDefSentence_def (k : ℕ) :
    distDefSentence k =
      Formula.iAlls (Fin 2) (
        (distAtomFormula k (Term.var (.inr 0)) (Term.var (.inr 1))).iff
          (Formula.relabel Sum.inr (graphToDistLHom.onFormula (graphPathFormula k 0 1)))) := by
  rfl

/-- Explicit first-order theory `T_infty_dist` of $\mathcal{T}_\infty$ in the language
$\mathcal{L}' = \{D_k : k < \omega\}$: the image of `T_infty` under `graphToDistLHom`
($R \mapsto D_1$) together with `distDefSentence k` for all $k < \omega$. -/
noncomputable def T_infty_dist : distLang.Theory :=
  graphToDistLHom.onTheory T_infty ∪ Set.range distDefSentence

/-- Unfolding lemma for `T_infty_dist`. -/
theorem T_infty_dist_def :
    T_infty_dist = graphToDistLHom.onTheory T_infty ∪ Set.range distDefSentence := by
  rfl

/-- Explicit first-order theory `T_reg_dist r` of $\mathcal{T}_r$ in the language
$\mathcal{L}' = \{D_k : k < \omega\}$. -/
noncomputable def T_reg_dist (r : ℕ) : distLang.Theory :=
  graphToDistLHom.onTheory (T_reg r) ∪ Set.range distDefSentence

/-- Unfolding lemma for `T_reg_dist`. -/
theorem T_reg_dist_def (r : ℕ) :
    T_reg_dist r = graphToDistLHom.onTheory (T_reg r) ∪ Set.range distDefSentence := by
  rfl

/-- Infinite-model version `T_reg_inf_dist r` of $\mathcal{T}_r$ in $\mathcal{L}'$. -/
noncomputable def T_reg_inf_dist (r : ℕ) : distLang.Theory :=
  graphToDistLHom.onTheory (T_reg_inf r) ∪ Set.range distDefSentence

/-- Unfolding lemma for `T_reg_inf_dist`. -/
theorem T_reg_inf_dist_def (r : ℕ) :
    T_reg_inf_dist r = graphToDistLHom.onTheory (T_reg_inf r) ∪ Set.range distDefSentence := by
  rfl

/-- A closure operator `c : ClosureOperator (Set α)` is a **trivial** (or **degenerate**)
pregeometry if it is a pregeometry and satisfies
$c(A) = c(\emptyset) \cup \bigcup_{a \in A} c(\{a\})$ for every $A \subseteq \alpha$. -/
def IsTrivialPregeometry {α : Type*} (c : ClosureOperator (Set α)) : Prop :=
  c.IsPregeometry ∧ ∀ A : Set α, c A = c ∅ ∪ ⋃ a ∈ A, c {a}

@[simp]
theorem isTrivialPregeometry_iff {α : Type*} {c : ClosureOperator (Set α)} :
    IsTrivialPregeometry c ↔ c.IsPregeometry ∧ ∀ A : Set α, c A = c ∅ ∪ ⋃ a ∈ A, c {a} :=
  Iff.rfl

/-- A complete type `q` over `B` is a **forking extension** of a complete type `p` over `A ⊆ B`
inside ambient structure `M` if `q` extends `p` along `A ⊆ B` and some formula in `q` forks over `A`
in `M`. -/
def IsForkingTypeExtension {L : Language.{u, v}} (M : Type w) [L.Structure M]
    {α : Type*} {A B : Set M} (hAB : A ⊆ B)
    (p : (L[[A]].completeTheory M).CompleteType α)
    (q : (L[[B]].completeTheory M).CompleteType α) : Prop :=
  (∀ ψ : L[[A]].Formula α, Formula.equivSentence ψ ∈ p →
    Formula.equivSentence ((L.lhomWithConstantsMap (Set.inclusion hAB)).onFormula ψ) ∈ q) ∧
  ∃ χ : L[[B]].Formula α, Formula.equivSentence χ ∈ q ∧ (χ.toAmbient).ForksOver A

private def suRankStep {L : Language.{u, v}} (M : Type w) [L.Structure M] {α : Type*}
    (γ : Ordinal.{uO})
    (ih : ∀ β < γ, ∀ (A : Set M), (L[[A]].completeTheory M).CompleteType α → Prop)
    (A : Set M) (p : (L[[A]].completeTheory M).CompleteType α) : Prop :=
  ∀ β (hβ : β < γ),
    ∃ (B : Set M) (hAB : A ⊆ B) (q : (L[[B]].completeTheory M).CompleteType α),
      IsForkingTypeExtension M hAB p q ∧ ih β hβ B q

/-- Transfinite **SU-rank** relation $\mathrm{SU}(p(\bar{x})) \ge \gamma$ inside an ambient
structure `M`:
- $\mathrm{SU}(p) \ge 0$ always;
- $\mathrm{SU}(p) \ge \gamma$ iff for every $\beta < \gamma$, there exist a parameter superset
  $B \supseteq A$ in `M` and a forking extension $q \in S(B)$ of $p$ with
  $\mathrm{SU}(q) \ge \beta$. -/
def SURankGe {L : Language.{u, v}} (M : Type w) [L.Structure M] {α : Type*}
    (γ : Ordinal.{uO}) {A : Set M}
    (p : (L[[A]].completeTheory M).CompleteType α) : Prop :=
  WellFounded.fix (C := fun _ ↦ ∀ (A : Set M), (L[[A]].completeTheory M).CompleteType α → Prop)
    (wellFounded_lt (α := Ordinal.{uO})) (suRankStep M) γ A p

/-- Unfolding characterization of `SURankGe`: $\mathrm{SU}(p) \ge \gamma$ iff for every
$\beta < \gamma$ there is a forking extension $q$ of $p$ with $\mathrm{SU}(q) \ge \beta$. -/
theorem suRankGe_iff {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type*}
    {γ : Ordinal.{uO}} {A : Set M} {p : (L[[A]].completeTheory M).CompleteType α} :
    SURankGe M γ p ↔
      ∀ β < γ,
        ∃ (B : Set M) (hAB : A ⊆ B) (q : (L[[B]].completeTheory M).CompleteType α),
          IsForkingTypeExtension M hAB p q ∧ SURankGe M β q := by
  dsimp only [SURankGe]
  rw [WellFounded.fix_eq]
  rfl

@[simp]
theorem suRankGe_zero {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type*}
    {A : Set M} (p : (L[[A]].completeTheory M).CompleteType α) :
    SURankGe M (0 : Ordinal.{uO}) p := by
  rw [suRankGe_iff]
  intro β hβ
  exact absurd hβ not_lt_bot

/-- Exact SU-rank predicate $\mathrm{SU}(p) = \gamma$ in `M`. -/
def HasSURank {L : Language.{u, v}} (M : Type w) [L.Structure M] {α : Type*}
    {A : Set M} (p : (L[[A]].completeTheory M).CompleteType α) (γ : Ordinal.{uO}) : Prop :=
  SURankGe M γ p ∧ ¬ SURankGe M (γ + 1) p

@[simp]
theorem hasSURank_iff {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type*}
    {A : Set M} {p : (L[[A]].completeTheory M).CompleteType α} {γ : Ordinal.{uO}} :
    HasSURank M p γ ↔ SURankGe M γ p ∧ ¬ SURankGe M (γ + 1) p := Iff.rfl

/-- Exact ordinal Morley rank predicate $\mathrm{RM}(p) = \gamma$ for a complete type `p` in `M`. -/
def HasTypeOrdMorleyRank {L : Language.{u, v}} (M : Type w) [L.Structure M] {α : Type*}
    (A : Set M) (p : (L[[A]].completeTheory M).CompleteType α) (γ : Ordinal.{uO}) : Prop :=
  p.OrdMorleyRankGeIn M A γ ∧ ¬ p.OrdMorleyRankGeIn M A (γ + 1)

@[simp]
theorem hasTypeOrdMorleyRank_iff {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type*}
    {A : Set M} {p : (L[[A]].completeTheory M).CompleteType α} {γ : Ordinal.{uO}} :
    HasTypeOrdMorleyRank M A p γ ↔
      p.OrdMorleyRankGeIn M A γ ∧ ¬ p.OrdMorleyRankGeIn M A (γ + 1) := Iff.rfl

/-- Ordinal distance $D(b / A)$ in a graph `G`: equals `(d : Ordinal)` if
$\mathrm{dist}(b, \mathrm{conv}(A)) = d < \infty$, and $\omega$ if
$\mathrm{dist}(b, \mathrm{conv}(A)) = \infty$. -/
noncomputable def ordinalDist {V : Type*} (G : SimpleGraph V) (b : V) (A : Set V) : Ordinal.{0} :=
  if G.edistToSet b (convClosure G A) = ⊤ then ω
  else ((G.edistToSet b (convClosure G A)).toNat : Ordinal.{0})

@[simp]
theorem ordinalDist_of_coe {V : Type*} {G : SimpleGraph V} {b : V} {A : Set V} {d : ℕ}
    (h : G.edistToSet b (convClosure G A) = d) :
    ordinalDist G b A = (d : Ordinal.{0}) := by
  simp [ordinalDist, h]

@[simp]
theorem ordinalDist_of_top {V : Type*} {G : SimpleGraph V} {b : V} {A : Set V}
    (h : G.edistToSet b (convClosure G A) = ⊤) :
    ordinalDist G b A = ω := by
  simp [ordinalDist, h]

/-- Iterated Hessenberg sum $\bigoplus_{i=0}^{n-1} D(b_i / A \cup \{b_0, \dots, b_{i-1}\})$. -/
noncomputable def tupleOrdinalDist {V : Type*} (G : SimpleGraph V) (A : Set V) :
    ∀ {n : ℕ}, (Fin n → V) → Ordinal.{0}
  | 0, _ => 0
  | n + 1, b =>
    Ordinal.nadd (tupleOrdinalDist G A (b ∘ Fin.castSucc))
      (ordinalDist G (b (Fin.last n))
        (A ∪ Set.range (b ∘ Fin.castSucc)))

@[simp]
theorem tupleOrdinalDist_zero {V : Type*} (G : SimpleGraph V) (A : Set V) (b : Fin 0 → V) :
    tupleOrdinalDist G A b = 0 := by
  rfl

@[simp]
theorem tupleOrdinalDist_succ {V : Type*} (G : SimpleGraph V) (A : Set V) {n : ℕ}
    (b : Fin (n + 1) → V) :
    tupleOrdinalDist G A b =
      Ordinal.nadd (tupleOrdinalDist G A (b ∘ Fin.castSucc))
        (ordinalDist G (b (Fin.last n)) (A ∪ Set.range (b ∘ Fin.castSucc))) := by
  rfl

/-- Set-level non-forking independence $A \mathrel{\downarrow}_C B$ inside an `L`-structure `M`:
every finite tuple `a : Fin n → M` taking values in `A` satisfies `L.NonForking C a B`. -/
def NonForkingSets (L : Language.{u, v}) {M : Type w} [L.Structure M]
    (A C B : Set M) : Prop :=
  ∀ (n : ℕ) (a : Fin n → M), (∀ i, a i ∈ A) → L.NonForking C a B

@[simp]
theorem nonForkingSets_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {A C B : Set M} :
    NonForkingSets L A C B ↔
      ∀ (n : ℕ) (a : Fin n → M), (∀ i, a i ∈ A) → L.NonForking C a B := Iff.rfl

/-! ## Section 4: Ultraproduct Models of $\mathcal{T}_\infty$ -/

/-- Property that a sequence of finite simple graphs `H : ∀ k, SimpleGraph (V k)` with regularity
degrees `d : ℕ → ℕ` and ultrafilter `U : Ultrafilter ℕ` forms an infinite ultraproduct of nonempty
$d(k)$-regular finite graphs with both $d(k) \to \infty$ and $\mathrm{egirth}(H_k) \to \infty$
along `U`. -/
def IsForestUltraproduct {V : ℕ → Type*} [∀ k, Fintype (V k)]
    (H : ∀ k, SimpleGraph (V k)) [∀ k, DecidableRel (H k).Adj]
    (d : ℕ → ℕ) (U : Ultrafilter ℕ) : Prop :=
  (∀ k, Nonempty (V k)) ∧
    (∀ k, (H k).IsRegularOfDegree (d k)) ∧
    (U : Filter ℕ) ≤ Filter.cofinite ∧
    (∀ N : ℕ, ∀ᶠ k in (U : Filter ℕ), N ≤ d k) ∧
    (∀ N : ℕ, ∀ᶠ k in (U : Filter ℕ), (N : ℕ∞) ≤ (H k).egirth)

@[simp]
theorem isForestUltraproduct_iff {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {H : ∀ k, SimpleGraph (V k)} [∀ k, DecidableRel (H k).Adj]
    {d : ℕ → ℕ} {U : Ultrafilter ℕ} :
    IsForestUltraproduct H d U ↔
      (∀ k, Nonempty (V k)) ∧
        (∀ k, (H k).IsRegularOfDegree (d k)) ∧
        (U : Filter ℕ) ≤ Filter.cofinite ∧
        (∀ N : ℕ, ∀ᶠ k in (U : Filter ℕ), N ≤ d k) ∧
        (∀ N : ℕ, ∀ᶠ k in (U : Filter ℕ), (N : ℕ∞) ≤ (H k).egirth) := Iff.rfl

/-- Nonstandard vertex cardinality $\alpha = [|H_k|]_{\mathcal{U}} \in \mathbb{Z}^{\mathcal{U}}$. -/
def nonstdAlpha (V : ℕ → Type*) [∀ k, Fintype (V k)] (U : Ultrafilter ℕ) :
    Filter.Germ (U : Filter ℕ) ℤ :=
  toFilterGerm (U : Filter ℕ) (fun k : ℕ ↦ (Fintype.card (V k) : ℤ))

/-- Unfolding lemma for `nonstdAlpha`. -/
theorem nonstdAlpha_def (V : ℕ → Type*) [∀ k, Fintype (V k)] (U : Ultrafilter ℕ) :
    nonstdAlpha V U = toFilterGerm (U : Filter ℕ) (fun k : ℕ ↦ (Fintype.card (V k) : ℤ)) := by
  rfl

/-- Nonstandard regularity degree $\beta = [d(k)]_{\mathcal{U}} \in \mathbb{Z}^{\mathcal{U}}$. -/
def nonstdBeta (d : ℕ → ℕ) (U : Ultrafilter ℕ) :
    Filter.Germ (U : Filter ℕ) ℤ :=
  toFilterGerm (U : Filter ℕ) (fun k : ℕ ↦ (d k : ℤ))

/-- Unfolding lemma for `nonstdBeta`. -/
theorem nonstdBeta_def (d : ℕ → ℕ) (U : Ultrafilter ℕ) :
    nonstdBeta d U = toFilterGerm (U : Filter ℕ) (fun k : ℕ ↦ (d k : ℤ)) := by
  rfl

/-- Evaluation $p(\alpha, \beta) \in \mathbb{Z}^{\mathcal{U}}$ of a two-variable integer polynomial
$p \in \mathbb{Z}[t_1, t_2]$ at $(\alpha, \beta)$. -/
noncomputable def evalNonstdPoly {U : Ultrafilter ℕ}
    (α β : Filter.Germ (U : Filter ℕ) ℤ) (p : MvPolynomial (Fin 2) ℤ) :
    Filter.Germ (U : Filter ℕ) ℤ :=
  MvPolynomial.eval₂ (Int.castRingHom (Filter.Germ (U : Filter ℕ) ℤ)) ![α, β] p

/-- Unfolding lemma for `evalNonstdPoly`. -/
theorem evalNonstdPoly_def {U : Ultrafilter ℕ}
    (α β : Filter.Germ (U : Filter ℕ) ℤ) (p : MvPolynomial (Fin 2) ℤ) :
    evalNonstdPoly α β p =
      MvPolynomial.eval₂ (Int.castRingHom (Filter.Germ (U : Filter ℕ) ℤ)) ![α, β] p := by
  rfl

@[simp]
theorem evalNonstdPoly_X_zero {U : Ultrafilter ℕ} (α β : Filter.Germ (U : Filter ℕ) ℤ) :
    evalNonstdPoly α β (MvPolynomial.X 0) = α := by
  simp [evalNonstdPoly]

@[simp]
theorem evalNonstdPoly_X_one {U : Ultrafilter ℕ} (α β : Filter.Germ (U : Filter ℕ) ℤ) :
    evalNonstdPoly α β (MvPolynomial.X 1) = β := by
  simp [evalNonstdPoly]

/-- Pointwise germ characterization of `evalNonstdPoly`. -/
theorem evalNonstdPoly_eq_germ (V : ℕ → Type*) [∀ k, Fintype (V k)] (d : ℕ → ℕ)
    (U : Ultrafilter ℕ) (p : MvPolynomial (Fin 2) ℤ) :
    evalNonstdPoly (nonstdAlpha V U) (nonstdBeta d U) p =
      toFilterGerm (U : Filter ℕ) (fun k : ℕ ↦
        MvPolynomial.eval ![(Fintype.card (V k) : ℤ), (d k : ℤ)] p) := by
  dsimp only [evalNonstdPoly, nonstdAlpha, nonstdBeta]
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval₂_C, MvPolynomial.eval_C, Int.coe_castRingHom, toFilterGerm_def]
    rfl
  | add p q ihp ihq =>
    simp only [MvPolynomial.eval₂_add, map_add]
    rw [ihp, ihq]
    rfl
  | mul_X p i ih =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, MvPolynomial.eval_X]
    rw [ih]
    fin_cases i <;> rfl

/-- Nonstandard cardinality $|\varphi(\mathcal{M}, \bar{a})| \in \mathbb{Z}^{\mathcal{U}}$ of a
`Language.graph`-formula fiber in the ultraproduct `(U : Filter ℕ).Product V`. -/
noncomputable def nonstdCardGraph {V : ℕ → Type*} (H : ∀ k, SimpleGraph (V k))
    (U : Ultrafilter ℕ) {n m : ℕ}
    (φ : Language.graph.Formula (Fin n ⊕ Fin m))
    (a : Fin m → (U : Filter ℕ).Product V) :
    Filter.Germ (U : Filter ℕ) ℤ :=
  let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (H k).structure
  toFilterGerm (U : Filter ℕ)
    (fun k : ℕ ↦
      (fiberCard (M := V k) φ (fun r : Fin m ↦ Quotient.out (a r) k) : ℤ))

/-- Agreement of `nonstdCardGraph` with any representative tuple `a_rep : Fin m → ∀ k, V k`. -/
theorem nonstdCardGraph_cast {V : ℕ → Type*} (H : ∀ k, SimpleGraph (V k))
    (U : Ultrafilter ℕ) {n m : ℕ}
    (φ : Language.graph.Formula (Fin n ⊕ Fin m)) (a_rep : Fin m → ∀ k : ℕ, V k) :
    nonstdCardGraph H U φ (fun r ↦ (a_rep r : (U : Filter ℕ).Product V)) =
      let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (H k).structure
      toFilterGerm (U : Filter ℕ)
        (fun k : ℕ ↦ (fiberCard (M := V k) φ (fun r ↦ a_rep r k) : ℤ)) := by
  let _ : ∀ k, Language.graph.Structure (V k) := fun k ↦ (H k).structure
  dsimp only [nonstdCardGraph]
  rw [toFilterGerm_eq_iff]
  have hall : ∀ r : Fin m, ∀ᶠ k in (U : Filter ℕ),
      Quotient.out ((a_rep r : (U : Filter ℕ).Product V)) k = a_rep r k := by
    intro r
    exact Quotient.exact (Quotient.out_eq (a_rep r : (U : Filter ℕ).Product V))
  rw [← Filter.eventually_all] at hall
  exact hall.mono fun k hk ↦ by
    dsimp only
    rw [show (fun r : Fin m ↦ Quotient.out ((a_rep r : (U : Filter ℕ).Product V)) k) =
      fun r ↦ a_rep r k from funext hk]

/-- Nonstandard cardinality $|\varphi(\mathcal{M}, \bar{a})| \in \mathbb{Z}^{\mathcal{U}}$ of a
`distLang`-formula fiber in the ultraproduct `(U : Filter ℕ).Product V`. -/
noncomputable def nonstdCardDist {V : ℕ → Type*} (H : ∀ k, SimpleGraph (V k))
    (U : Ultrafilter ℕ) {n m : ℕ}
    (φ : distLang.Formula (Fin n ⊕ Fin m))
    (a : Fin m → (U : Filter ℕ).Product V) :
    Filter.Germ (U : Filter ℕ) ℤ :=
  let _ : ∀ k, distLang.Structure (V k) := fun k ↦ distStructure (H k)
  toFilterGerm (U : Filter ℕ)
    (fun k : ℕ ↦
      (fiberCard (M := V k) φ (fun r : Fin m ↦ Quotient.out (a r) k) : ℤ))

/-- Agreement of `nonstdCardDist` with any representative tuple `a_rep : Fin m → ∀ k, V k`. -/
theorem nonstdCardDist_cast {V : ℕ → Type*} (H : ∀ k, SimpleGraph (V k))
    (U : Ultrafilter ℕ) {n m : ℕ}
    (φ : distLang.Formula (Fin n ⊕ Fin m)) (a_rep : Fin m → ∀ k : ℕ, V k) :
    nonstdCardDist H U φ (fun r ↦ (a_rep r : (U : Filter ℕ).Product V)) =
      let _ : ∀ k, distLang.Structure (V k) := fun k ↦ distStructure (H k)
      toFilterGerm (U : Filter ℕ)
        (fun k : ℕ ↦ (fiberCard (M := V k) φ (fun r ↦ a_rep r k) : ℤ)) := by
  let _ : ∀ k, distLang.Structure (V k) := fun k ↦ distStructure (H k)
  dsimp only [nonstdCardDist]
  rw [toFilterGerm_eq_iff]
  have hall : ∀ r : Fin m, ∀ᶠ k in (U : Filter ℕ),
      Quotient.out ((a_rep r : (U : Filter ℕ).Product V)) k = a_rep r k := by
    intro r
    exact Quotient.exact (Quotient.out_eq (a_rep r : (U : Filter ℕ).Product V))
  rw [← Filter.eventually_all] at hall
  exact hall.mono fun k hk ↦ by
    dsimp only
    rw [show (fun r : Fin m ↦ Quotient.out ((a_rep r : (U : Filter ℕ).Product V)) k) =
      fun r ↦ a_rep r k from funext hk]

/-! ## Section 6: Pair-Degree and Lexicographic Leading Monomial -/

/-- Pair-degree $(m, n) \in \mathbb{N} \times \mathbb{N}$ of an exponent function
`s : Fin 2 →₀ ℕ` corresponding to $t_1^m t_2^n$. -/
def monomialPairDeg (s : Fin 2 →₀ ℕ) : ℕ ×ₗ ℕ :=
  toLex (s 0, s 1)

theorem ofLex_monomialPairDeg (s : Fin 2 →₀ ℕ) :
    ofLex (monomialPairDeg s) = (s 0, s 1) := by
  rfl

/-- Injective reconstruction of `s : Fin 2 →₀ ℕ` from `monomialPairDeg s`. -/
theorem monomialPairDeg_injective : Function.Injective monomialPairDeg := by
  intro s₁ s₂ h
  have hp : (s₁ 0, s₁ 1) = (s₂ 0, s₂ 1) := congrArg ofLex h
  ext i
  fin_cases i
  · exact (Prod.mk.inj hp).1
  · exact (Prod.mk.inj hp).2

/-- Lexicographic **leading pair-degree** $(m, n) \in \mathbb{N} \times \mathbb{N}$ of a nonzero
polynomial $p \in \mathbb{Z}[t_1, t_2]$; evaluates to `(0, 0)` on `p = 0`. -/
noncomputable def leadingPairDeg (p : MvPolynomial (Fin 2) ℤ) : ℕ × ℕ :=
  if hp : p.support.Nonempty then
    ofLex (p.support.sup' hp monomialPairDeg)
  else
    (0, 0)

/-- Unfolding lemma for `leadingPairDeg`. -/
theorem leadingPairDeg_def (p : MvPolynomial (Fin 2) ℤ) :
    leadingPairDeg p =
      if hp : p.support.Nonempty then ofLex (p.support.sup' hp monomialPairDeg) else (0, 0) := by
  rfl

/-- Exponent `Fin 2 →₀ ℕ` realizing `leadingPairDeg p`. -/
noncomputable def leadingExpLex (p : MvPolynomial (Fin 2) ℤ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![((leadingPairDeg p).1), ((leadingPairDeg p).2)]

@[simp]
theorem leadingExpLex_zero (p : MvPolynomial (Fin 2) ℤ) :
    leadingExpLex p 0 = (leadingPairDeg p).1 := by
  rfl

@[simp]
theorem leadingExpLex_one (p : MvPolynomial (Fin 2) ℤ) :
    leadingExpLex p 1 = (leadingPairDeg p).2 := by
  rfl

/-- Coefficient $A \in \mathbb{Z}$ of the lexicographic leading monomial $A t_1^m t_2^n$ of
$p \in \mathbb{Z}[t_1, t_2]$. -/
noncomputable def leadingCoeffLex (p : MvPolynomial (Fin 2) ℤ) : ℤ :=
  p.coeff (leadingExpLex p)

/-- Unfolding lemma for `leadingCoeffLex`. -/
theorem leadingCoeffLex_def (p : MvPolynomial (Fin 2) ℤ) :
    leadingCoeffLex p = p.coeff (leadingExpLex p) := by
  rfl

/-- The **leading monomial** $A t_1^m t_2^n \in \mathbb{Z}[t_1, t_2]$ of
$p \in \mathbb{Z}[t_1, t_2]$. -/
noncomputable def leadingMonomialLex (p : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.monomial (leadingExpLex p) (leadingCoeffLex p)

/-- Unfolding lemma for `leadingMonomialLex`. -/
theorem leadingMonomialLex_def (p : MvPolynomial (Fin 2) ℤ) :
    leadingMonomialLex p = MvPolynomial.monomial (leadingExpLex p) (leadingCoeffLex p) := by
  rfl

end Papers.arxiv_2309_00991
