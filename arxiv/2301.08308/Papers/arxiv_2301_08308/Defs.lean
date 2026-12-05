module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Gustavson and Sarah Rosen,
   "A Reduction Algorithm for Volterra Integral Equations", arXiv:2301.08308 (v1),
   https://arxiv.org/abs/2301.08308. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.RingTheory.RotaBaxter.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.ContinuousMap.Units

/-!
# Core Definitions for Volterra Integral Equations and Decorated Rooted Trees

Core paper-local types, predicates, and algebraic definitions for Gustavson and Rosen,
*"A Reduction Algorithm for Volterra Integral Equations"* (`arXiv:2301.08308v1`):
`IsTwistedRotaBaxterOp`, `IsMatchingTwistedRotaBaxter`, `DecoratedTree`, `DecoratedForest`,
`IntegralExpr`, `IntegralExpr.IsChainExpr`, `IntegralExpr.IsOperatorLinear`,
`MonomialIntegralPoly`, and `VolterraEquation`.
-/

public section

namespace Papers.arxiv_2301_08308

/-! ### 1. Twisted and Matching Twisted Rota–Baxter Operators -/

section TwistedRotaBaxter

variable {R A : Type*} [CommSemiring R] [Semiring A] [Module R A]

/-- Given a unit $\tau \in A^\times$ in a semiring $A$ with an $R$-module structure, an $R$-linear
endomorphism $P : A \to_R A$ is a twisted Rota–Baxter operator with twist $\tau$ if
$P(f) P(g) = \tau P(\tau^{-1} f P(g)) + \tau P(\tau^{-1} P(f) g)$ for all $f, g \in A$. -/
def IsTwistedRotaBaxterOp (τ : Aˣ) (P : A →ₗ[R] A) : Prop :=
  ∀ f g : A, P f * P g = ↑τ * P (↑τ⁻¹ * f * P g) + ↑τ * P (↑τ⁻¹ * P f * g)

@[simp, grind =]
theorem isTwistedRotaBaxterOp_iff (τ : Aˣ) (P : A →ₗ[R] A) :
    IsTwistedRotaBaxterOp τ P ↔
      ∀ f g : A, P f * P g = ↑τ * P (↑τ⁻¹ * f * P g) + ↑τ * P (↑τ⁻¹ * P f * g) :=
  Iff.rfl

/-- Given an index type $\Omega$, a family of units $\tau : \Omega \to A^\times$, and a family of
$R$-linear maps $P : \Omega \to (A \to_R A)$, the family $P$ is a matching twisted Rota–Baxter
operator with twist $\tau$ if
$P_\alpha(f) P_\beta(g) = \tau_\alpha P_\beta(\tau_\alpha^{-1} P_\alpha(f) g) +
\tau_\beta P_\alpha(\tau_\beta^{-1} f P_\beta(g))$ for all $\alpha, \beta \in \Omega$ and
$f, g \in A$. -/
def IsMatchingTwistedRotaBaxter {Ω : Type*} (τ : Ω → Aˣ) (P : Ω → A →ₗ[R] A) : Prop :=
  ∀ (α β : Ω) (f g : A),
    P α f * P β g =
      ↑(τ α) * P β (↑(τ α)⁻¹ * P α f * g) + ↑(τ β) * P α (↑(τ β)⁻¹ * f * P β g)

@[simp, grind =]
theorem isMatchingTwistedRotaBaxter_iff {Ω : Type*} (τ : Ω → Aˣ) (P : Ω → A →ₗ[R] A) :
    IsMatchingTwistedRotaBaxter τ P ↔ ∀ (α β : Ω) (f g : A),
      P α f * P β g =
        ↑(τ α) * P β (↑(τ α)⁻¹ * P α f * g) + ↑(τ β) * P α (↑(τ β)⁻¹ * f * P β g) :=
  Iff.rfl

end TwistedRotaBaxter

/-! ### 2. Vertex-Edge Decorated Rooted Trees and Forests -/

/-- A planar vertex-edge decorated rooted tree ($\mathcal{E}(\Omega)$) with vertex labels in `B`
and edge labels in `Ω`. -/
inductive DecoratedTree (B Ω : Type*) : Type _
  | node (label : B) (branches : List (Ω × DecoratedTree B Ω)) : DecoratedTree B Ω

/-- A vertex-edge decorated forest ($\mathfrak{E}(\Omega)$): a multiset of decorated trees. -/
abbrev DecoratedForest (B Ω : Type*) := Multiset (DecoratedTree B Ω)

namespace DecoratedTree

variable {B Ω : Type*}

/-- Strong structural induction principle for `DecoratedTree`. -/
@[induction_eliminator]
theorem ind {motive : DecoratedTree B Ω → Prop}
    (node : ∀ (b : B) (bs : List (Ω × DecoratedTree B Ω)),
      (∀ x ∈ bs, motive x.2) → motive (.node b bs)) :
    (T : DecoratedTree B Ω) → motive T
  | .node b bs => node b bs (indBranches bs)
where
  indBranches : (bs : List (Ω × DecoratedTree B Ω)) → ∀ x ∈ bs, motive x.2
    | [], _, hx => nomatch hx
    | (_, c) :: rest, _, hx =>
      (List.mem_cons.mp hx).elim (fun h ↦ h ▸ ind node c) (indBranches rest _)

/-- The root vertex label of a decorated tree. -/
@[expose] def label : DecoratedTree B Ω → B | .node b _ => b

/-- The list of `(edgeLabel, childSubtree)` branches emanating from the root. -/
@[expose] def branches : DecoratedTree B Ω → List (Ω × DecoratedTree B Ω) | .node _ bs => bs

@[simp, grind =] theorem label_node (b : B) (bs : List (Ω × DecoratedTree B Ω)) :
    (DecoratedTree.node b bs).label = b := rfl
@[simp, grind =] theorem branches_node (b : B) (bs : List (Ω × DecoratedTree B Ω)) :
    (DecoratedTree.node b bs).branches = bs := rfl
@[simp] theorem node_label_branches (T : DecoratedTree B Ω) :
    DecoratedTree.node T.label T.branches = T := by cases T; rfl

/-- The singleton decorated tree with root label `b` and no edges. -/
@[expose] def single (b : B) : DecoratedTree B Ω := .node b []

@[simp, grind =] theorem label_single (b : B) : (single b : DecoratedTree B Ω).label = b := rfl
@[simp, grind =] theorem branches_single (b : B) :
    (single b : DecoratedTree B Ω).branches = [] := rfl

/-- Construct a chain tree with root label `b` and successive `(edgeLabel, vertexLabel)` steps. -/
@[expose] def chainOfList (b : B) : List (Ω × B) → DecoratedTree B Ω
  | [] => .node b []
  | (ω, c) :: rest => .node b [(ω, chainOfList c rest)]

@[simp, grind =] theorem chainOfList_nil (b : B) :
    (chainOfList b [] : DecoratedTree B Ω) = .node b [] := rfl
@[simp, grind =] theorem chainOfList_cons (b : B) (ω : Ω) (c : B) (rest : List (Ω × B)) :
    chainOfList b ((ω, c) :: rest) = .node b [(ω, chainOfList c rest)] := rfl

/-- Lookup the descendant subtree $T(v)$ at tree address `p : List ℕ`. -/
@[expose] def subtreeAt (T : DecoratedTree B Ω) : List ℕ → Option (DecoratedTree B Ω)
  | [] => some T
  | i :: p => match T.branches[i]? with | some (_, c) => c.subtreeAt p | none => none

@[simp, grind =] theorem subtreeAt_nil (T : DecoratedTree B Ω) : T.subtreeAt [] = some T := rfl
@[simp, grind =] theorem subtreeAt_cons (T : DecoratedTree B Ω) (i : ℕ) (p : List ℕ) :
    T.subtreeAt (i :: p) =
      match T.branches[i]? with | some (_, c) => c.subtreeAt p | none => none := rfl

/-- A tree address `p : List ℕ` is a valid vertex position in `T` if `T.subtreeAt p` is defined. -/
@[expose] def ValidPos (T : DecoratedTree B Ω) (p : List ℕ) : Prop := (T.subtreeAt p).isSome

@[simp, grind =] theorem validPos_iff (T : DecoratedTree B Ω) (p : List ℕ) :
    T.ValidPos p ↔ (T.subtreeAt p).isSome := Iff.rfl

instance instDecidablePredValidPos (T : DecoratedTree B Ω) : DecidablePred T.ValidPos :=
  fun p ↦ inferInstanceAs (Decidable ((T.subtreeAt p).isSome))

/-- The trunk tree $B(v)$ obtained by pruning strict descendants at position `p`. -/
@[expose] def trunkAt (T : DecoratedTree B Ω) : List ℕ → DecoratedTree B Ω
  | [] => .node T.label []
  | i :: p =>
    match T.branches[i]? with
    | some (ω, c) => .node T.label (T.branches.set i (ω, c.trunkAt p))
    | none => T

@[simp, grind =] theorem trunkAt_nil (T : DecoratedTree B Ω) :
    T.trunkAt [] = .node T.label [] := rfl
@[simp, grind =] theorem trunkAt_cons (T : DecoratedTree B Ω) (i : ℕ) (p : List ℕ) :
    T.trunkAt (i :: p) =
      match T.branches[i]? with
      | some (ω, c) => .node T.label (T.branches.set i (ω, c.trunkAt p))
      | none => T := rfl

/-- Replace the subtree $T(v)$ at position `p` in `T` by `U`. -/
@[expose] def replaceAt (T : DecoratedTree B Ω) : List ℕ → DecoratedTree B Ω → DecoratedTree B Ω
  | [], U => U
  | i :: p, U =>
    match T.branches[i]? with
    | some (ω, c) => .node T.label (T.branches.set i (ω, c.replaceAt p U))
    | none => T

@[simp, grind =] theorem replaceAt_nil (T U : DecoratedTree B Ω) : T.replaceAt [] U = U := rfl
@[simp, grind =] theorem replaceAt_cons (T : DecoratedTree B Ω) (i : ℕ) (p : List ℕ)
    (U : DecoratedTree B Ω) :
    T.replaceAt (i :: p) U =
      match T.branches[i]? with
      | some (ω, c) => .node T.label (T.branches.set i (ω, c.replaceAt p U))
      | none => T := rfl

/-- The grafting product $T \veebar U$ merging roots by multiplying labels and appending
branches. -/
@[expose] def graft [Mul B] : DecoratedTree B Ω → DecoratedTree B Ω → DecoratedTree B Ω
  | .node a bs₁, .node c bs₂ => .node (a * c) (bs₁ ++ bs₂)

@[simp, grind =] theorem graft_node [Mul B] (a c : B) (bs₁ bs₂ : List (Ω × DecoratedTree B Ω)) :
    graft (.node a bs₁) (.node c bs₂) = .node (a * c) (bs₁ ++ bs₂) := rfl

/-- The extension operator $\Lambda_\omega(T)$ adding a new root `1` with an `ω`-labeled edge. -/
@[expose] def extend [One B] (ω : Ω) (T : DecoratedTree B Ω) : DecoratedTree B Ω := .node 1 [(ω, T)]

theorem extend_def [One B] (ω : Ω) (T : DecoratedTree B Ω) :
    T.extend ω = .node 1 [(ω, T)] := rfl
@[simp, grind =] theorem label_extend [One B] (ω : Ω) (T : DecoratedTree B Ω) :
    (T.extend ω).label = 1 := rfl
@[simp, grind =] theorem branches_extend [One B] (ω : Ω) (T : DecoratedTree B Ω) :
    (T.extend ω).branches = [(ω, T)] := rfl

/-- Negate the root vertex label of a decorated tree. -/
@[expose] def negRoot [Neg B] : DecoratedTree B Ω → DecoratedTree B Ω | .node b bs => .node (-b) bs

@[simp, grind =] theorem negRoot_node [Neg B] (b : B) (bs : List (Ω × DecoratedTree B Ω)) :
    (DecoratedTree.node b bs).negRoot = .node (-b) bs := rfl

end DecoratedTree

/-! ### 3. Integral Polynomials, Syntactic Monomials, and Volterra Equations -/

/-- Algebraic syntax of integral polynomials over coefficients `B` and operator labels `Ω`. -/
inductive IntegralExpr (B Ω : Type*) : Type _
  | coeff (b : B) : IntegralExpr B Ω
  | zero : IntegralExpr B Ω
  | add (e₁ e₂ : IntegralExpr B Ω) : IntegralExpr B Ω
  | neg (e : IntegralExpr B Ω) : IntegralExpr B Ω
  | mul (e₁ e₂ : IntegralExpr B Ω) : IntegralExpr B Ω
  | intOp (ω : Ω) (e : IntegralExpr B Ω) : IntegralExpr B Ω

namespace IntegralExpr

/-- Chain expressions: single iterated-integral terms without products of integrals. -/
inductive IsChainExpr {B Ω : Type*} : IntegralExpr B Ω → Prop
  | coeff (b : B) : IsChainExpr (.coeff b)
  | intOp (ω : Ω) {e : IntegralExpr B Ω} : IsChainExpr e → IsChainExpr (.intOp ω e)
  | mul_coeff_intOp (b : B) (ω : Ω) {e : IntegralExpr B Ω} :
      IsChainExpr e → IsChainExpr (.mul (.coeff b) (.intOp ω e))

/-- Operator-linear expressions: additive combinations of chain expressions. -/
inductive IsOperatorLinear {B Ω : Type*} : IntegralExpr B Ω → Prop
  | of_chain {e : IntegralExpr B Ω} : IsChainExpr e → IsOperatorLinear e
  | zero : IsOperatorLinear .zero
  | add {e₁ e₂ : IntegralExpr B Ω} :
      IsOperatorLinear e₁ → IsOperatorLinear e₂ → IsOperatorLinear (.add e₁ e₂)
  | neg {e : IntegralExpr B Ω} : IsOperatorLinear e → IsOperatorLinear (.neg e)

end IntegralExpr

/-- Syntactic operated monomials $P_{\omega_1}(M_1) \cdots P_{\omega_k}(M_k) \cdot b$, in canonical
bijection with planar vertex-edge decorated rooted trees. -/
inductive MonomialIntegralPoly (B Ω : Type*) : Type _
  | coeff (b : B) : MonomialIntegralPoly B Ω
  | consIntOp (ω : Ω) (arg rest : MonomialIntegralPoly B Ω) : MonomialIntegralPoly B Ω

/-- A Volterra integral equation $P = 0$ in `Υ`-indexed unknown continuous functions
$u : \Upsilon \to C(\mathbb{R}, \mathbb{R})$, consisting of an `Ω`-indexed family of continuous
kernels $K : \Omega \to C(\mathbb{R} \times \mathbb{R}, \mathbb{R})$ and an integral polynomial
expression with coefficients in $C(\mathbb{R}, \mathbb{R})[\Upsilon]$. -/
@[ext]
structure VolterraEquation (Υ Ω : Type*) where
  /-- Continuous Volterra kernels $K_\omega \in C(\mathbb{R} \times \mathbb{R}, \mathbb{R})$. -/
  kernel : Ω → C(ℝ × ℝ, ℝ)
  /-- Integral polynomial expression equated to zero. -/
  poly : IntegralExpr (MvPolynomial Υ C(ℝ, ℝ)) Ω

end Papers.arxiv_2301_08308
