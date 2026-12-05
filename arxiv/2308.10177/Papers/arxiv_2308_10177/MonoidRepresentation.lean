module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlotte Aten, "A partition formula from
   idempotents", arXiv:2308.10177v1, https://arxiv.org/abs/2308.10177v1. Original paper copyright
   (c) 2023 Charlotte Aten, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
   Disclaimer of Warranties and Limitation of Liability). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.GroupTheory.Congruence.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient

import Mathlib.Tactic.FinCases

/-!
# Set-Theoretic Monoid Representations, Idempotent Transformations, and Conjugation Actions

This module formalizes Sections 2 and 3 of Charlotte Aten, *A partition formula from idempotents*
(`arXiv:2308.10177v1`, `idempotents2023.tex`, lines 83–150) under
standard Lean axioms.

Given a set $X$, we characterize idempotent transformations $f \in \mathbf{T}(X)$ both functionally
and via relational graphs as piecewise unions $f = \mathrm{id}_{\mathrm{Im}(f)} \cup g$ with
$g : X \setminus \mathrm{Im}(f) \to \mathrm{Im}(f)$. We introduce the carrier
`MonoidRepresentation A X` ($R_{\mathbf{A}}(X)$) of monoid homomorphisms
$\rho : \mathbf{A} \to \mathbf{T}(X)$ and the carrier `IdempotentEnd X` ($I(X)$) of idempotent
transformations of $X$, equip both with their conjugation actions by the symmetric group
$\mathbf{\Sigma}(X) = \mathrm{Perm}(X)$, construct the free idempotent monoid on one generator
$\mathbf{B} = \mathbf{M}(\{x\}) / \langle (x, x^2) \rangle$ (`FreeIdempotentMonoidOne`) of order
$2$, and establish the $\mathbf{\Sigma}(X)$-equivariant bijection
$\gamma : \mathbf{G}_{R_{\mathbf{B}}(X)} \xrightarrow{\sim} \mathbf{G}_{I(X)}$.

## Main declarations

- `Function.End.piecewiseIdUnion`, `Function.End.isIdempotentElem_iff_exists_piecewiseIdUnion`:
  piecewise union of $\mathrm{id}_S$ with $g : X \setminus S \to S$, and the functional
  characterization of idempotents in $\mathbf{T}(X)$.
- `Function.End.relGraph`, `Function.End.idOnGraph`, `Function.End.subMapGraph`,
  `Function.End.isIdempotentElem_iff_exists_relGraph_eq_union`: relational-graph characterization
  of idempotents as $f = \mathrm{id}_{\mathrm{Im}(f)} \cup g$.
- `MonoidRepresentation`, `MonoidRepresentation.instMulActionPerm`,
  `MonoidRepresentation.conjPermHom`: set-theoretic representations $R_{\mathbf{A}}(X)$ of a monoid
  $\mathbf{A}$ on $X$ and the conjugation action $\alpha : \Sigma(X) \to \Sigma(R_{\mathbf{A}}(X))$.
- `IdempotentEnd`, `IdempotentEnd.instMulActionPerm`, `IdempotentEnd.conjPermHom`: idempotent
  endomorphisms $I(X)$ of $X$ and the conjugation action $\beta : \Sigma(X) \to \Sigma(I(X))$.
- `FreeIdempotentMonoidOne`, `FreeIdempotentMonoidOne.gen`, `FreeIdempotentMonoidOne.card_eq_two`,
  `FreeIdempotentMonoidOne.liftEquiv`: the free idempotent monoid on one generator
  $\mathbf{B} = \mathbf{M}(\{x\}) / \langle (x, x^2) \rangle$, its two-element structure
  $\{1, b\}$, and its universal property.
- `MonoidRepresentation.freeIdempotentMulActionEquiv`: the $\mathrm{Perm}(X)$-equivariant bijection
  $\gamma : R_{\mathbf{B}}(X) \simeq_{\Sigma(X)} I(X)$ evaluating a representation at the
  idempotent generator $b$.

## Source correspondence

Corresponds to `idempotents2023.tex` (`arXiv:2308.10177v1`):
- Section 2 (`\label{sec:monoid_representation}`, lines 83–115):
  - Monoid representations and conjugation (lines 85, 99): `MonoidRepresentation`,
    `MonoidRepresentation.equivMonoidHom`, `MonoidRepresentation.apply_one`
  - Free idempotent monoid $\mathbf{B} \coloneqq \mathbf{M}(\{x\}) / \langle (x, x^2) \rangle$
    (line 87): `FreeIdempotentMonoidOne.rel`, `FreeIdempotentMonoidOne.con`,
    `FreeIdempotentMonoidOne`, `FreeIdempotentMonoidOne.gen`,
    `FreeIdempotentMonoidOne.isIdempotentElem_gen`, `FreeIdempotentMonoidOne.gen_ne_one`,
    `FreeIdempotentMonoidOne.eq_one_or_eq_gen`, `FreeIdempotentMonoidOne.card_eq_two`,
    `FreeIdempotentMonoidOne.liftEquiv`
  - Proposition 1 (lines 89–97): `Function.End.piecewiseIdUnion`,
    `Function.End.isIdempotentElem_piecewiseIdUnion`,
    `Function.End.isIdempotentElem_iff_exists_piecewiseIdUnion`,
    `Function.End.relGraph`, `Function.End.idOnGraph`, `Function.End.subMapGraph`,
    `Function.End.isIdempotentElem_iff_exists_relGraph_eq_union`
  - Proposition 2 (lines 101–115): `MonoidRepresentation.instMulActionPerm`,
    `MonoidRepresentation.conjPermHom`, `MonoidRepresentation.smul_apply_apply`
- Section 3 (`\label{sec:idempotents}`, lines 117–150):
  - Idempotent transformations $I(X)$ (line 119): `IdempotentEnd`, `IdempotentEnd.equivSubtype`,
    `IdempotentEnd.mem_range_iff`
  - Proposition 3 (lines 121–136): `IdempotentEnd.instMulActionPerm`,
    `IdempotentEnd.conjPermHom`, `IdempotentEnd.smul_apply`
  - Proposition 4 (lines 137–150): `MonoidRepresentation.freeIdempotentMulActionEquiv`,
    `MonoidRepresentation.freeIdempotentMulActionEquiv_apply`,
    `MonoidRepresentation.freeIdempotentMulActionEquiv_symm_apply`
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2308_10177

/-! ### Piecewise Identity Unions and Relational Graphs of Endomorphisms -/

namespace Function.End

section PiecewiseIdUnion

variable {X : Type u}

/-- The endomorphism of $X$ that acts as the identity on $S \subseteq X$ and sends each
$x \in X \setminus S$ to $g(x) \in S$. -/
noncomputable def piecewiseIdUnion (S : Set X) (g : ↥Sᶜ → ↥S) : Function.End X :=
  fun x ↦ @dite X (x ∈ S) (Classical.decPred (· ∈ S) x) (fun _ ↦ x) (fun hx ↦ (g ⟨x, hx⟩ : X))

/-- Definitional formula for `Function.End.piecewiseIdUnion`. -/
theorem piecewiseIdUnion_def (S : Set X) (g : ↥Sᶜ → ↥S) (x : X) :
    piecewiseIdUnion S g x =
      @dite X (x ∈ S) (Classical.decPred (· ∈ S) x) (fun _ ↦ x) (fun hx ↦ (g ⟨x, hx⟩ : X)) :=
  rfl

/-- `Function.End.piecewiseIdUnion S g` fixes every element of `S`. -/
@[simp, grind =]
theorem piecewiseIdUnion_of_mem {S : Set X} (g : ↥Sᶜ → ↥S) {x : X} (hx : x ∈ S) :
    piecewiseIdUnion S g x = x := by
  simp [piecewiseIdUnion_def, hx]

/-- On the complement of `S`, `Function.End.piecewiseIdUnion S g` evaluates `g`. -/
@[simp, grind =]
theorem piecewiseIdUnion_of_notMem {S : Set X} (g : ↥Sᶜ → ↥S) {x : X} (hx : x ∉ S) :
    piecewiseIdUnion S g x = (g ⟨x, hx⟩ : X) := by
  simp [piecewiseIdUnion_def, hx]

/-- The range of `Function.End.piecewiseIdUnion S g` is contained in `S`. -/
theorem range_piecewiseIdUnion_subset (S : Set X) (g : ↥Sᶜ → ↥S) :
    Set.range (piecewiseIdUnion S g) ⊆ S := by
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ S <;> simp [hx]

/-- The range of `Function.End.piecewiseIdUnion S g` is equal to `S`. -/
@[simp, grind =]
theorem range_piecewiseIdUnion (S : Set X) (g : ↥Sᶜ → ↥S) :
    Set.range (piecewiseIdUnion S g) = S :=
  Set.Subset.antisymm (range_piecewiseIdUnion_subset S g) fun x hx ↦
    ⟨x, piecewiseIdUnion_of_mem g hx⟩

/-- Every endomorphism of the form `Function.End.piecewiseIdUnion S g` is idempotent in
`Function.End X`. -/
theorem isIdempotentElem_piecewiseIdUnion (S : Set X) (g : ↥Sᶜ → ↥S) :
    IsIdempotentElem (piecewiseIdUnion S g) := by
  funext x
  change piecewiseIdUnion S g (piecewiseIdUnion S g x) = piecewiseIdUnion S g x
  by_cases hx : x ∈ S <;> simp [hx]

/-- An endomorphism $f \in \mathbf{T}(X)$ is idempotent if and only if $f$ equals the piecewise
union of the identity on $\mathrm{Im}(f)$ with some map
$g : X \setminus \mathrm{Im}(f) \to \mathrm{Im}(f)$. -/
theorem isIdempotentElem_iff_exists_piecewiseIdUnion (f : Function.End X) :
    IsIdempotentElem f ↔
      ∃ g : ↥(Set.range f)ᶜ → ↥(Set.range f),
        f = piecewiseIdUnion (Set.range f) g := by
  constructor
  · intro hf
    let g : ↥(Set.range f)ᶜ → ↥(Set.range f) := fun x ↦ ⟨f x.1, Set.mem_range_self x.1⟩
    refine ⟨g, funext fun x ↦ ?_⟩
    by_cases hx : x ∈ Set.range f
    · rw [piecewiseIdUnion_of_mem g hx]
      obtain ⟨z, rfl⟩ := hx
      exact congrFun hf.eq z
    · exact (piecewiseIdUnion_of_notMem g hx).symm
  · rintro ⟨g, hg⟩
    exact hg ▸ isIdempotentElem_piecewiseIdUnion (Set.range f) g

/-- The relational graph $\{(x, y) \in X \times X \mid y = f(x)\}$ of an endomorphism
$f : X \to X$. -/
def relGraph (f : Function.End X) : Set (X × X) :=
  {p | p.2 = f p.1}

/-- Definitional formula for `Function.End.relGraph`. -/
theorem relGraph_def (f : Function.End X) :
    relGraph f = {p | p.2 = f p.1} :=
  rfl

/-- Membership in `Function.End.relGraph f`. -/
@[simp, grind =]
theorem mem_relGraph (f : Function.End X) (p : X × X) :
    p ∈ relGraph f ↔ p.2 = f p.1 :=
  Iff.rfl

/-- Two endomorphisms of $X$ have equal relational graphs if and only if they are equal. -/
@[simp, grind =]
theorem relGraph_eq_relGraph_iff {f₁ f₂ : Function.End X} :
    relGraph f₁ = relGraph f₂ ↔ f₁ = f₂ :=
  ⟨fun h ↦ funext fun x ↦ (Set.ext_iff.mp h (x, f₁ x)).mp rfl, fun h ↦ h ▸ rfl⟩

/-- The relational graph $\{(x, y) \in X \times X \mid x \in S \wedge y = x\}$ of the partial
identity map $\mathrm{id}_S$ on $S \subseteq X$. -/
def idOnGraph (S : Set X) : Set (X × X) :=
  {p | p.1 ∈ S ∧ p.2 = p.1}

/-- Definitional formula for `Function.End.idOnGraph`. -/
theorem idOnGraph_def (S : Set X) :
    idOnGraph S = {p | p.1 ∈ S ∧ p.2 = p.1} :=
  rfl

/-- Membership in `Function.End.idOnGraph S`. -/
@[simp, grind =]
theorem mem_idOnGraph (S : Set X) (p : X × X) :
    p ∈ idOnGraph S ↔ p.1 ∈ S ∧ p.2 = p.1 :=
  Iff.rfl

/-- The relational graph in $X \times X$ of a map $g : S \to T$ between subsets of $X$. -/
def subMapGraph {S T : Set X} (g : ↥S → ↥T) : Set (X × X) :=
  {p | ∃ h : p.1 ∈ S, p.2 = (g ⟨p.1, h⟩ : X)}

/-- Definitional formula for `Function.End.subMapGraph`. -/
theorem subMapGraph_def {S T : Set X} (g : ↥S → ↥T) :
    subMapGraph g = {p | ∃ h : p.1 ∈ S, p.2 = (g ⟨p.1, h⟩ : X)} :=
  rfl

/-- Membership in `Function.End.subMapGraph g`. -/
@[simp, grind =]
theorem mem_subMapGraph {S T : Set X} (g : ↥S → ↥T) (p : X × X) :
    p ∈ subMapGraph g ↔ ∃ h : p.1 ∈ S, p.2 = (g ⟨p.1, h⟩ : X) :=
  Iff.rfl

/-- The relational graph of `Function.End.piecewiseIdUnion S g` is the union of the partial
identity graph on `S` and the graph of `g`. -/
theorem relGraph_piecewiseIdUnion (S : Set X) (g : ↥Sᶜ → ↥S) :
    relGraph (piecewiseIdUnion S g) = idOnGraph S ∪ subMapGraph g := by
  ext ⟨x, y⟩
  by_cases hx : x ∈ S <;> simp [hx]

/-- Set-theoretic graph characterization of idempotent endomorphisms: $f \in \mathbf{T}(X)$ is
idempotent if and only if its graph is the union $\mathrm{id}_{\mathrm{Im}(f)} \cup g$ for some
map $g : X \setminus \mathrm{Im}(f) \to \mathrm{Im}(f)$. -/
theorem isIdempotentElem_iff_exists_relGraph_eq_union (f : Function.End X) :
    IsIdempotentElem f ↔
      ∃ g : ↥(Set.range f)ᶜ → ↥(Set.range f),
        relGraph f = idOnGraph (Set.range f) ∪ subMapGraph g := by
  rw [isIdempotentElem_iff_exists_piecewiseIdUnion]
  refine exists_congr fun g ↦ ?_
  rw [← relGraph_piecewiseIdUnion, relGraph_eq_relGraph_iff]

end PiecewiseIdUnion

end Function.End

/-! ### Set-Theoretic Monoid Representations and Permutation Conjugation -/

/-- A set-theoretic representation $\rho : \mathbf{A} \to \mathbf{T}(X)$ of a monoid $A$ on a type
$X$, i.e., a monoid homomorphism from $A$ into the full transformation monoid `Function.End X`. -/
@[ext]
structure MonoidRepresentation (A : Type u) [Monoid A] (X : Type v) where
  /-- The underlying monoid homomorphism $A \to* \mathrm{End}(X)$. -/
  toMonoidHom : A →* Function.End X

namespace MonoidRepresentation

section GeneralMonoid

variable {A : Type u} [Monoid A] {X : Type v}

/-- Coercion from `MonoidRepresentation A X` to functions `A → Function.End X`. -/
instance instFunLike : FunLike (MonoidRepresentation A X) A (Function.End X) where
  coe ρ := ρ.toMonoidHom
  coe_injective ρ₁ ρ₂ h := by
    cases ρ₁
    cases ρ₂
    congr
    exact DFunLike.coe_injective h

/-- `MonoidRepresentation A X` satisfies `MonoidHomClass` into `Function.End X`. -/
instance instMonoidHomClass : MonoidHomClass (MonoidRepresentation A X) A (Function.End X) where
  map_mul ρ := ρ.toMonoidHom.map_mul'
  map_one ρ := ρ.toMonoidHom.map_one'

/-- The trivial representation sending every element of $A$ to $\mathrm{id}_X$. -/
instance instOne : One (MonoidRepresentation A X) :=
  ⟨⟨1⟩⟩

/-- `MonoidRepresentation A X` is inhabited by the trivial representation. -/
instance instInhabited : Inhabited (MonoidRepresentation A X) :=
  ⟨1⟩

/-- Coercing `ρ.toMonoidHom` agrees with coercing `ρ`. -/
@[simp, grind =]
theorem coe_toMonoidHom (ρ : MonoidRepresentation A X) : ⇑ρ.toMonoidHom = ⇑ρ :=
  rfl

/-- Evaluating a constructed `MonoidRepresentation` applies the underlying `MonoidHom`. -/
@[simp, grind =]
theorem mk_apply (f : A →* Function.End X) (a : A) :
    (⟨f⟩ : MonoidRepresentation A X) a = f a :=
  rfl

/-- The trivial representation maps every $a \in A$ to $1 = \mathrm{id}_X$. -/
@[simp, grind =]
theorem one_apply (a : A) : (1 : MonoidRepresentation A X) a = 1 :=
  rfl

/-- Every representation maps the identity $1 \in A$ to the identity transformation
$1 = \mathrm{id}_X \in \mathrm{End}(X)$. -/
theorem apply_one (ρ : MonoidRepresentation A X) : ρ 1 = 1 :=
  map_one ρ

/-- Evaluating $\rho(1)$ on $x \in X$ returns $x$. -/
@[simp, grind =]
theorem apply_one_apply (ρ : MonoidRepresentation A X) (x : X) : ρ 1 x = x := by
  rw [apply_one]
  rfl

/-- Every representation preserves multiplication in $A$. -/
theorem apply_mul (ρ : MonoidRepresentation A X) (a b : A) : ρ (a * b) = ρ a * ρ b :=
  map_mul ρ a b

/-- Pointwise composition law $\rho(ab)(x) = \rho(a)(\rho(b)(x))$. -/
@[simp, grind =]
theorem apply_mul_apply (ρ : MonoidRepresentation A X) (a b : A) (x : X) :
    ρ (a * b) x = ρ a (ρ b x) := by
  rw [apply_mul]
  rfl

/-- Pointwise extensionality for monoid representations. -/
theorem ext_apply {ρ₁ ρ₂ : MonoidRepresentation A X} (h : ∀ (a : A) (x : X), ρ₁ a x = ρ₂ a x) :
    ρ₁ = ρ₂ :=
  DFunLike.ext ρ₁ ρ₂ fun a ↦ funext (h a)

variable (A X) in
/-- Canonical equivalence between `MonoidRepresentation A X` and `A →* Function.End X`. -/
def equivMonoidHom : MonoidRepresentation A X ≃ (A →* Function.End X) where
  toFun := toMonoidHom
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `equivMonoidHom` extracts `toMonoidHom`. -/
@[simp, grind =]
theorem equivMonoidHom_apply (ρ : MonoidRepresentation A X) :
    equivMonoidHom A X ρ = ρ.toMonoidHom :=
  rfl

/-- `(equivMonoidHom A X).symm` wraps a monoid homomorphism as a `MonoidRepresentation`. -/
@[simp, grind =]
theorem equivMonoidHom_symm_apply (f : A →* Function.End X) (a : A) :
    (equivMonoidHom A X).symm f a = f a :=
  rfl

/-- `MonoidRepresentation A X` is finite whenever both `A` and `X` are finite. -/
instance instFinite [Finite A] [Finite X] : Finite (MonoidRepresentation A X) :=
  Finite.of_injective (fun (ρ : MonoidRepresentation A X) (a : A) (x : X) ↦ ρ a x)
    fun _ _ h ↦ ext_apply fun a x ↦ congrFun (congrFun h a) x

/-- Equality of representations of a `Fintype` monoid on a `Fintype` with decidable equality is
decidable. -/
instance instDecidableEq [Fintype A] [Fintype X] [DecidableEq X] :
    DecidableEq (MonoidRepresentation A X) :=
  fun ρ₁ ρ₂ ↦ decidable_of_iff ((fun (a : A) (x : X) ↦ ρ₁ a x) = fun a x ↦ ρ₂ a x)
    ⟨fun h ↦ ext_apply fun a x ↦ congrFun (congrFun h a) x, fun h ↦ h ▸ rfl⟩

/-- Conjugation action of `Equiv.Perm X` on `MonoidRepresentation A X`, given by
$\rho^\sigma(a)(x) = \sigma(\rho(a)(\sigma^{-1}(x)))$. -/
instance instMulActionPerm : MulAction (Equiv.Perm X) (MonoidRepresentation A X) where
  smul σ ρ :=
    ⟨{ toFun := fun a x ↦ σ (ρ a (σ⁻¹ x))
       map_one' := funext fun x ↦ by
         change σ (ρ 1 (σ⁻¹ x)) = x
         simp
       map_mul' := fun a b ↦ funext fun x ↦ by
         change σ (ρ (a * b) (σ⁻¹ x)) = σ (ρ a (σ⁻¹ (σ (ρ b (σ⁻¹ x)))))
         simp }⟩
  one_smul ρ := ext_apply fun _ _ ↦ rfl
  mul_smul τ σ ρ := ext_apply fun a x ↦ by
    change (τ * σ) (ρ a ((τ * σ)⁻¹ x)) = τ (σ (ρ a (σ⁻¹ (τ⁻¹ x))))
    simp [Equiv.Perm.mul_apply]

/-- Pointwise formula for the conjugate representation:
$((\sigma \cdot \rho)(a))(x) = \sigma(\rho(a)(\sigma^{-1}(x)))$. -/
@[simp, grind =]
theorem smul_apply_apply (σ : Equiv.Perm X) (ρ : MonoidRepresentation A X) (a : A) (x : X) :
    ((σ • ρ) a) x = σ (ρ a (σ⁻¹ x)) :=
  rfl

/-- Endomorphism-level formula $(\sigma \cdot \rho)(a) = \sigma \circ \rho(a) \circ \sigma^{-1}$ in
`Function.End X`. -/
theorem smul_apply (σ : Equiv.Perm X) (ρ : MonoidRepresentation A X) (a : A) :
    (σ • ρ) a = ⇑σ ∘ ρ a ∘ ⇑σ⁻¹ :=
  rfl

/-- Group homomorphism $\alpha : \mathrm{Perm}(X) \to* \mathrm{Perm}(R_{\mathbf{A}}(X))$ induced by
the conjugation action of `Equiv.Perm X` on `MonoidRepresentation A X`. -/
def conjPermHom : Equiv.Perm X →* Equiv.Perm (MonoidRepresentation A X) :=
  MulAction.toPermHom (Equiv.Perm X) (MonoidRepresentation A X)

/-- Definitional formula for `MonoidRepresentation.conjPermHom` via `MulAction.toPermHom`. -/
theorem conjPermHom_def :
    (conjPermHom : Equiv.Perm X →* Equiv.Perm (MonoidRepresentation A X)) =
      MulAction.toPermHom (Equiv.Perm X) (MonoidRepresentation A X) :=
  rfl

/-- Evaluating `MonoidRepresentation.conjPermHom σ` on `ρ` computes `σ • ρ`. -/
@[simp, grind =]
theorem conjPermHom_apply (σ : Equiv.Perm X) (ρ : MonoidRepresentation A X) :
    conjPermHom σ ρ = σ • ρ :=
  rfl

end GeneralMonoid

end MonoidRepresentation

/-! ### Idempotent Transformations and Permutation Conjugation -/

/-- An idempotent transformation $f \in I(X) \subseteq \mathbf{T}(X)$ of a type $X$, satisfying
$f \circ f = f$. -/
@[ext]
structure IdempotentEnd (X : Type u) where
  /-- The underlying transformation $f \in \mathrm{End}(X)$. -/
  toEnd : Function.End X
  /-- Idempotence witness $f * f = f$ in `Function.End X`. -/
  isIdempotent' : IsIdempotentElem toEnd

namespace IdempotentEnd

section GeneralType

variable {X : Type u}

/-- Coercion from `IdempotentEnd X` to functions `X → X`. -/
instance instFunLike : FunLike (IdempotentEnd X) X X where
  coe f := f.toEnd
  coe_injective f g h := by
    cases f
    cases g
    congr

/-- The identity transformation $\mathrm{id}_X$ as an element of `IdempotentEnd X`. -/
instance instOne : One (IdempotentEnd X) :=
  ⟨⟨1, IsIdempotentElem.one⟩⟩

/-- `IdempotentEnd X` is inhabited by the identity transformation. -/
instance instInhabited : Inhabited (IdempotentEnd X) :=
  ⟨1⟩

/-- The underlying transformation `f.toEnd` of `f : IdempotentEnd X` is idempotent. -/
theorem isIdempotent (f : IdempotentEnd X) : IsIdempotentElem f.toEnd :=
  f.isIdempotent'

/-- Coercing `f.toEnd` to a function `X → X` agrees with coercing `f`. -/
@[simp, grind =]
theorem coe_toEnd (f : IdempotentEnd X) : (f.toEnd : X → X) = ⇑f :=
  rfl

/-- Evaluating a constructed `IdempotentEnd` applies the underlying endomorphism. -/
@[simp, grind =]
theorem mk_apply (f : Function.End X) (hf : IsIdempotentElem f) (x : X) :
    (⟨f, hf⟩ : IdempotentEnd X) x = f x :=
  rfl

/-- The underlying endomorphism of `1 : IdempotentEnd X` is `1 : Function.End X`. -/
theorem toEnd_one : (1 : IdempotentEnd X).toEnd = 1 :=
  rfl

/-- The identity idempotent `(1 : IdempotentEnd X)` fixes every `x : X`. -/
@[simp, grind =]
theorem one_apply (x : X) : (1 : IdempotentEnd X) x = x :=
  rfl

/-- Pointwise idempotence $f(f(x)) = f(x)$ for `f : IdempotentEnd X`. -/
@[simp, grind =]
theorem apply_apply (f : IdempotentEnd X) (x : X) : f (f x) = f x :=
  congrFun f.isIdempotent'.eq x

/-- Pointwise extensionality for idempotent transformations. -/
theorem ext_apply {f g : IdempotentEnd X} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Every element in the range of an idempotent transformation `f` is fixed by `f`. -/
theorem apply_eq_self_of_mem_range {f : IdempotentEnd X} {y : X} (hy : y ∈ Set.range f) :
    f y = y := by
  obtain ⟨x, rfl⟩ := hy
  exact apply_apply f x

/-- An element `y : X` lies in `Set.range f` if and only if `f y = y`. -/
@[simp high, grind =]
theorem mem_range_iff {f : IdempotentEnd X} {y : X} : y ∈ Set.range f ↔ f y = y :=
  ⟨apply_eq_self_of_mem_range, fun h ↦ ⟨y, h⟩⟩

variable (X) in
/-- Canonical equivalence between `IdempotentEnd X` and
`{f : Function.End X // IsIdempotentElem f}`. -/
def equivSubtype : IdempotentEnd X ≃ {f : Function.End X // IsIdempotentElem f} where
  toFun f := ⟨f.toEnd, f.isIdempotent'⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Underlying endomorphism of `equivSubtype X f`. -/
@[simp, grind =]
theorem coe_equivSubtype_apply (f : IdempotentEnd X) :
    ((equivSubtype X f : {g : Function.End X // IsIdempotentElem g}) : Function.End X) = f.toEnd :=
  rfl

/-- Evaluating `(equivSubtype X).symm` on a subtype element returns the corresponding
`IdempotentEnd`. -/
@[simp, grind =]
theorem equivSubtype_symm_apply (f : {g : Function.End X // IsIdempotentElem g}) (x : X) :
    (equivSubtype X).symm f x = f.1 x :=
  rfl

/-- `IdempotentEnd X` is finite whenever `X` is finite. -/
instance instFinite [Finite X] : Finite (IdempotentEnd X) :=
  FunLike.finite (IdempotentEnd X)

/-- Decidable equality on `IdempotentEnd X` for a finite type `X` with decidable equality. -/
instance instDecidableEq [Fintype X] [DecidableEq X] : DecidableEq (IdempotentEnd X) :=
  FunLike.toDecidableEq

/-- `Fintype` structure on `IdempotentEnd X` for a `Fintype` `X` with decidable equality. -/
instance instFintype [Fintype X] [DecidableEq X] : Fintype (IdempotentEnd X) :=
  Fintype.ofEquiv {f : X → X // ∀ x : X, f (f x) = f x}
    { toFun := fun f ↦ ⟨f.1, funext f.2⟩
      invFun := fun f ↦ ⟨⇑f, apply_apply f⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Conjugation action of `Equiv.Perm X` on `IdempotentEnd X`, given by
$f^\sigma(x) = \sigma(f(\sigma^{-1}(x)))$. -/
instance instMulActionPerm : MulAction (Equiv.Perm X) (IdempotentEnd X) where
  smul σ f :=
    ⟨fun x ↦ σ (f (σ⁻¹ x)), funext fun x ↦ by
      change σ (f (σ⁻¹ (σ (f (σ⁻¹ x))))) = σ (f (σ⁻¹ x))
      simp⟩
  one_smul f := ext_apply fun _ ↦ rfl
  mul_smul τ σ f := ext_apply fun x ↦ by
    change (τ * σ) (f ((τ * σ)⁻¹ x)) = τ (σ (f (σ⁻¹ (τ⁻¹ x))))
    simp [Equiv.Perm.mul_apply]

/-- Pointwise formula for the conjugate idempotent:
$(\sigma \cdot f)(x) = \sigma(f(\sigma^{-1}(x)))$. -/
@[simp, grind =]
theorem smul_apply (σ : Equiv.Perm X) (f : IdempotentEnd X) (x : X) :
    (σ • f) x = σ (f (σ⁻¹ x)) :=
  rfl

/-- Endomorphism-level formula $(\sigma \cdot f).\mathrm{toEnd} = \sigma \circ f \circ \sigma^{-1}$
in `Function.End X`. -/
theorem toEnd_smul (σ : Equiv.Perm X) (f : IdempotentEnd X) :
    (σ • f).toEnd = ⇑σ ∘ f.toEnd ∘ ⇑σ⁻¹ :=
  rfl

/-- Group homomorphism $\beta : \mathrm{Perm}(X) \to* \mathrm{Perm}(I(X))$ induced by the
conjugation action of `Equiv.Perm X` on `IdempotentEnd X`. -/
def conjPermHom : Equiv.Perm X →* Equiv.Perm (IdempotentEnd X) :=
  MulAction.toPermHom (Equiv.Perm X) (IdempotentEnd X)

/-- Definitional formula for `IdempotentEnd.conjPermHom` via `MulAction.toPermHom`. -/
theorem conjPermHom_def :
    (conjPermHom : Equiv.Perm X →* Equiv.Perm (IdempotentEnd X)) =
      MulAction.toPermHom (Equiv.Perm X) (IdempotentEnd X) :=
  rfl

/-- Evaluating `IdempotentEnd.conjPermHom σ` on `f` computes `σ • f`. -/
@[simp, grind =]
theorem conjPermHom_apply (σ : Equiv.Perm X) (f : IdempotentEnd X) :
    conjPermHom σ f = σ • f :=
  rfl

end GeneralType

end IdempotentEnd

/-! ### The Free Idempotent Monoid on One Generator -/

namespace FreeIdempotentMonoidOne

/-- Defining relation $(x, x^2)$ on the free monoid `FreeMonoid Unit` on one generator. -/
def rel : FreeMonoid Unit → FreeMonoid Unit → Prop :=
  fun u v ↦ u = FreeMonoid.of () ∧ v = FreeMonoid.of () * FreeMonoid.of ()

/-- Definitional formula for `FreeIdempotentMonoidOne.rel`. -/
theorem rel_def (u v : FreeMonoid Unit) :
    rel u v ↔ u = FreeMonoid.of () ∧ v = FreeMonoid.of () * FreeMonoid.of () :=
  Iff.rfl

/-- Multiplicative congruence $\langle (x, x^2) \rangle$ generated by
`FreeIdempotentMonoidOne.rel` on `FreeMonoid Unit`. -/
def con : Con (FreeMonoid Unit) :=
  conGen rel

/-- Definitional formula for `FreeIdempotentMonoidOne.con`. -/
theorem con_def : con = conGen rel :=
  rfl

end FreeIdempotentMonoidOne

/-- The free idempotent monoid on one generator
$\mathbf{B} \coloneqq \mathbf{M}(\{x\}) / \langle (x, x^2) \rangle$, constructed as the quotient of
`FreeMonoid Unit` by `FreeIdempotentMonoidOne.con`. -/
def FreeIdempotentMonoidOne : Type :=
  FreeIdempotentMonoidOne.con.Quotient

namespace FreeIdempotentMonoidOne

/-- Quotient monoid structure on `FreeIdempotentMonoidOne`. -/
instance instMonoid : Monoid FreeIdempotentMonoidOne :=
  inferInstanceAs (Monoid con.Quotient)

/-- `FreeIdempotentMonoidOne` is inhabited by `1`. -/
instance instInhabited : Inhabited FreeIdempotentMonoidOne :=
  ⟨1⟩

/-- The canonical idempotent generator $b \in \mathbf{B}$, defined as the congruence class of
`FreeMonoid.of ()`. -/
def gen : FreeIdempotentMonoidOne :=
  con.mk' (FreeMonoid.of ())

/-- Definitional formula for `FreeIdempotentMonoidOne.gen`. -/
theorem gen_def : gen = con.mk' (FreeMonoid.of ()) :=
  rfl

/-- The generator $b$ satisfies $b \cdot b = b$ in `FreeIdempotentMonoidOne`. -/
@[simp, grind =]
theorem gen_mul_gen : gen * gen = gen := by
  change con.mk' (FreeMonoid.of () * FreeMonoid.of ()) = con.mk' (FreeMonoid.of ())
  exact (Con.eq con).mpr (con.symm (ConGen.Rel.of _ _ ⟨rfl, rfl⟩))

/-- The generator `FreeIdempotentMonoidOne.gen` is an idempotent element. -/
theorem isIdempotentElem_gen : IsIdempotentElem gen :=
  gen_mul_gen

/-- Every element of `FreeIdempotentMonoidOne` is equal either to `1` or to `gen`. -/
theorem eq_one_or_eq_gen (z : FreeIdempotentMonoidOne) : z = 1 ∨ z = gen := by
  let q : FreeMonoid Unit →* FreeIdempotentMonoidOne := con.mk'
  refine Con.induction_on z fun w ↦ ?_
  change q w = 1 ∨ q w = gen
  induction w with
  | one => exact Or.inl rfl
  | of u =>
    rcases u with ⟨⟩
    exact Or.inr rfl
  | mul x y hx hy =>
    rw [map_mul]
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy]

/-- Two monoid homomorphisms out of `FreeIdempotentMonoidOne` are equal if they agree on `gen`. -/
@[ext]
theorem hom_ext {M : Type u} [Monoid M] {φ ψ : FreeIdempotentMonoidOne →* M}
    (h : φ gen = ψ gen) : φ = ψ := by
  ext z
  rcases eq_one_or_eq_gen z with rfl | rfl
  · simp
  · exact h

/-- Universal property of `FreeIdempotentMonoidOne`: idempotent elements of any monoid $M$
correspond bijectively to monoid homomorphisms `FreeIdempotentMonoidOne →* M` via evaluation at
`gen`. -/
def liftEquiv {M : Type u} [Monoid M] :
    {m : M // IsIdempotentElem m} ≃ (FreeIdempotentMonoidOne →* M) where
  toFun m :=
    Con.lift con (FreeMonoid.lift fun _ ↦ m.1) <|
      Con.conGen_le.mpr fun u v ⟨hu, hv⟩ ↦ by
        subst hu hv
        simp [m.2.eq]
  invFun φ := ⟨φ gen, isIdempotentElem_gen.map φ⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := hom_ext rfl

/-- `liftEquiv m` maps the generator `gen` to `m.1`. -/
@[simp, grind =]
theorem liftEquiv_apply_gen {M : Type u} [Monoid M] (m : {m : M // IsIdempotentElem m}) :
    liftEquiv m gen = m.1 :=
  rfl

/-- `liftEquiv.symm φ` evaluates `φ` at `gen`. -/
@[simp, grind =]
theorem liftEquiv_symm_apply {M : Type u} [Monoid M] (φ : FreeIdempotentMonoidOne →* M) :
    (liftEquiv.symm φ : M) = φ gen :=
  rfl

/-- Canonical two-element bijection between `FreeIdempotentMonoidOne` and `Bool` sending `1 ↦ true`
and `gen ↦ false`. -/
def equivBool : FreeIdempotentMonoidOne ≃ Bool where
  toFun z := liftEquiv (M := Function.End Bool) ⟨fun _ ↦ false, rfl⟩ z true
  invFun b := if b then 1 else gen
  left_inv z := by
    rcases eq_one_or_eq_gen z with rfl | rfl <;> rfl
  right_inv b := by
    cases b <;> rfl

/-- `equivBool` maps `1` to `true`. -/
@[simp, grind =]
theorem equivBool_one : equivBool 1 = true :=
  rfl

/-- `equivBool` maps `gen` to `false`. -/
@[simp, grind =]
theorem equivBool_gen : equivBool gen = false :=
  rfl

/-- The generator `gen` is distinct from the identity `1` in `FreeIdempotentMonoidOne`. -/
theorem gen_ne_one : gen ≠ 1 :=
  fun h ↦ Bool.noConfusion (equivBool_gen.symm.trans ((congrArg equivBool h).trans equivBool_one))

/-- `FreeIdempotentMonoidOne` has at least two distinct elements (`gen ≠ 1`). -/
instance instNontrivial : Nontrivial FreeIdempotentMonoidOne :=
  ⟨⟨gen, 1, gen_ne_one⟩⟩

/-- Computable decidable equality on `FreeIdempotentMonoidOne`. -/
instance instDecidableEq : DecidableEq FreeIdempotentMonoidOne :=
  Equiv.decidableEq equivBool

/-- Computable `Fintype` structure on `FreeIdempotentMonoidOne` of cardinality $2$. -/
instance instFintype : Fintype FreeIdempotentMonoidOne :=
  Fintype.ofEquiv Bool equivBool.symm

/-- The free idempotent monoid on one generator has cardinality $2$. -/
@[simp, grind =]
theorem card_eq_two : Fintype.card FreeIdempotentMonoidOne = 2 :=
  Fintype.card_congr equivBool

end FreeIdempotentMonoidOne

/-! ### Equivariant Bijections of `M`-Sets -/

/-- An $M$-equivariant bijection between two types equipped with an action of $M$. -/
structure MulActionEquiv (M : Type*) (α : Type*) (β : Type*) [SMul M α] [SMul M β]
    extends α ≃ β where
  /-- The underlying bijection commutes with the scalar action of `M`. -/
  map_smul' : ∀ (m : M) (a : α), toFun (m • a) = m • toFun a

namespace MulActionEquiv

scoped notation:25 α " ≃[" M "] " β => MulActionEquiv M α β

section Basic

variable {M : Type*} {α : Type*} {β : Type*} [SMul M α] [SMul M β]

/-- `MulActionEquiv M α β` satisfies `EquivLike`. -/
instance instEquivLike : EquivLike (α ≃[M] β) α β where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    rcases e₁ with ⟨⟨f₁, g₁, _, _⟩, _⟩
    rcases e₂ with ⟨⟨f₂, g₂, _, _⟩, _⟩
    dsimp only at h₁ h₂
    subst h₁ h₂
    rfl

/-- Evaluating the underlying equivalence of an $M$-equivariant bijection agrees with coercion. -/
@[simp]
theorem apply_eq_toEquiv (e : α ≃[M] β) (a : α) : e.toEquiv a = e a :=
  rfl

/-- An $M$-equivariant bijection commutes with the scalar action of `M`. -/
@[simp]
theorem map_smul (e : α ≃[M] β) (m : M) (a : α) : e (m • a) = m • e a :=
  e.map_smul' m a

/-- Inverse of an $M$-equivariant bijection. -/
def symm (e : α ≃[M] β) : β ≃[M] α where
  toEquiv := e.toEquiv.symm
  map_smul' m b := e.toEquiv.injective <| by
    change e.toFun (e.toEquiv.symm (m • b)) = e.toFun (m • e.toEquiv.symm b)
    rw [e.map_smul']
    change e.toEquiv (e.toEquiv.symm (m • b)) = m • e.toEquiv (e.toEquiv.symm b)
    rw [e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply]

/-- The underlying equivalence of `e.symm` is `e.toEquiv.symm`. -/
@[simp]
theorem toEquiv_symm (e : α ≃[M] β) : e.symm.toEquiv = e.toEquiv.symm :=
  rfl

/-- Right-inverse cancellation for `MulActionEquiv`. -/
@[simp]
theorem apply_symm_apply (e : α ≃[M] β) (b : β) : e (e.symm b) = b :=
  e.right_inv b

/-- Left-inverse cancellation for `MulActionEquiv`. -/
@[simp]
theorem symm_apply_apply (e : α ≃[M] β) (a : α) : e.symm (e a) = a :=
  e.left_inv a

end Basic

end MulActionEquiv

open scoped MulActionEquiv

/-! ### Equivariant Isomorphism Between Representations of `B` and Idempotents -/

namespace MonoidRepresentation

/-- The $\mathrm{Perm}(X)$-equivariant bijection
$\gamma : R_{\mathbf{B}}(X) \simeq_{\Sigma(X)} I(X)$ sending a representation
$\rho : \mathbf{B} \to \mathbf{T}(X)$ of `FreeIdempotentMonoidOne` to the idempotent transformation
$f_\rho = \rho(b) \in I(X)$. -/
def freeIdempotentMulActionEquiv (X : Type u) :
    MonoidRepresentation FreeIdempotentMonoidOne X ≃[Equiv.Perm X] IdempotentEnd X where
  toFun ρ := ⟨ρ FreeIdempotentMonoidOne.gen, FreeIdempotentMonoidOne.isIdempotentElem_gen.map ρ⟩
  invFun f := ⟨FreeIdempotentMonoidOne.liftEquiv ⟨f.toEnd, f.isIdempotent⟩⟩
  left_inv _ := MonoidRepresentation.ext (FreeIdempotentMonoidOne.hom_ext rfl)
  right_inv _ := IdempotentEnd.ext rfl
  map_smul' _ _ := IdempotentEnd.ext rfl

/-- Underlying endomorphism of `freeIdempotentMulActionEquiv X ρ` is
`ρ FreeIdempotentMonoidOne.gen`. -/
@[grind =]
theorem toEnd_freeIdempotentMulActionEquiv_apply (X : Type u)
    (ρ : MonoidRepresentation FreeIdempotentMonoidOne X) :
    (freeIdempotentMulActionEquiv X ρ).toEnd = ρ FreeIdempotentMonoidOne.gen :=
  rfl

/-- Pointwise evaluation of `freeIdempotentMulActionEquiv X ρ` at `x : X`. -/
@[simp, grind =]
theorem freeIdempotentMulActionEquiv_apply (X : Type u)
    (ρ : MonoidRepresentation FreeIdempotentMonoidOne X) (x : X) :
    freeIdempotentMulActionEquiv X ρ x = ρ FreeIdempotentMonoidOne.gen x :=
  rfl

/-- Evaluating the inverse `(freeIdempotentMulActionEquiv X).symm f` at the generator `gen`
recovers `f.toEnd`. -/
@[simp, grind =]
theorem freeIdempotentMulActionEquiv_symm_apply (X : Type u) (f : IdempotentEnd X) :
    (freeIdempotentMulActionEquiv X).symm f FreeIdempotentMonoidOne.gen = f.toEnd :=
  congrArg IdempotentEnd.toEnd ((freeIdempotentMulActionEquiv X).apply_symm_apply f)

/-- `Fintype` structure on representations of `FreeIdempotentMonoidOne` on a finite decidable type
`X`, transported from `IdempotentEnd X`. -/
instance instFintypeFreeIdempotentMonoidOne {X : Type u} [Fintype X] [DecidableEq X] :
    Fintype (MonoidRepresentation FreeIdempotentMonoidOne X) :=
  Fintype.ofEquiv (IdempotentEnd X) (freeIdempotentMulActionEquiv X).symm.toEquiv

end MonoidRepresentation

/-! ### Concrete Benchmark Witnesses on `Fin 3` -/

namespace IdempotentEnd

/-- There exists a non-identity idempotent transformation on `Fin 3` that is not fixed by
conjugation under `Equiv.Perm (Fin 3)`. -/
theorem exists_ne_one_and_smul_ne_fin_three :
    ∃ (f : IdempotentEnd (Fin 3)) (σ : Equiv.Perm (Fin 3)), f ≠ 1 ∧ σ • f ≠ f := by
  let f : IdempotentEnd (Fin 3) :=
    ⟨fun i ↦ if i = 1 then 1 else 0, by
      funext i
      fin_cases i <;> rfl⟩
  refine ⟨f, Equiv.swap 0 1, ?_, ?_⟩
  · intro h1
    have h2 : f 2 = (1 : IdempotentEnd (Fin 3)) 2 := congrArg (fun g ↦ g 2) h1
    exact absurd h2 (by decide)
  · intro hfix
    have h2 : (Equiv.swap (0 : Fin 3) 1 • f) 2 = f 2 := congrArg (fun g ↦ g 2) hfix
    exact absurd h2 (by decide)

/-- The set $I(\mathrm{Fin}\,3)$ of idempotent transformations on a $3$-element set has cardinality
$10$ ($1$ identity, $6$ projections of rank $2$, and $3$ constant maps). -/
theorem card_fin_three : Fintype.card (IdempotentEnd (Fin 3)) = 10 := by
  decide

end IdempotentEnd

namespace MonoidRepresentation

/-- The set $R_{\mathbf{B}}(\mathrm{Fin}\,3)$ of representations of `FreeIdempotentMonoidOne` on
`Fin 3` has cardinality $10$, matching `IdempotentEnd (Fin 3)`. -/
theorem card_freeIdempotentMonoidOne_fin_three :
    Fintype.card (MonoidRepresentation FreeIdempotentMonoidOne (Fin 3)) = 10 := by
  rw [Fintype.card_congr (freeIdempotentMulActionEquiv (Fin 3)).toEquiv]
  exact IdempotentEnd.card_fin_three

end MonoidRepresentation

end Papers.arxiv_2308_10177
