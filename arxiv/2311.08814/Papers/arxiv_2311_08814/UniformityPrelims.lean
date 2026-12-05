module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li-Hong Xie, Hai-Hua Lin, Piyu Li, "The
   quotient spaces of topological groups with a $q$-point", arXiv:2311.08814 (v1),
   https://arxiv.org/abs/2311.08814. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Metrizable.Uniformity

/-!
# Uniformity and Double Coset Space Preliminaries

This module formalizes the preliminary concepts and results on diagonal entourages, uniformities,
bases, induced topologies, metrization, and coset/double coset spaces under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_08814.relInv`, `Papers.arxiv_2311_08814.relComp`,
  `Papers.arxiv_2311_08814.twoRel`: inverse, composition, and self-composition of binary
  relations on a type.
* `Papers.arxiv_2311_08814.diagEntourages`, `Papers.arxiv_2311_08814.entourageBall`:
  symmetric entourages of the diagonal $\mathcal{D}_X$ and entourage balls $V[x_0]$.
* `Papers.arxiv_2311_08814.IsDiagUniformity`,
  `Papers.arxiv_2311_08814.IsSeparatedDiagUniformity`,
  `Papers.arxiv_2311_08814.IsDiagUniformityBase`,
  `Papers.arxiv_2311_08814.IsDiagBaseCandidate`,
  `Papers.arxiv_2311_08814.diagUniformityOfBase`: families of symmetric diagonal entourages
  forming uniformities, separated uniformities, bases, and base candidates.
* `Papers.arxiv_2311_08814.inducedTopOfDiagUniformity`,
  `Papers.arxiv_2311_08814.uniformSpaceOfDiagUniformity`,
  `Papers.arxiv_2311_08814.diagUniformityOfUniformSpace`: the topology induced by a diagonal
  uniformity and its equivalence with `UniformSpace`.
* `Papers.arxiv_2311_08814.pseudoMetrizableSpace_iff_exists_countable_diagUniformityBase`,
  `Papers.arxiv_2311_08814.metrizableSpace_iff_exists_countable_separatedDiagUniformityBase`:
  characterization of pseudometrizable and metrizable topologies via uniformities with a countable
  base.
* `Papers.arxiv_2311_08814.RightCosetSpace`, `Papers.arxiv_2311_08814.DoubleCosetSpace`,
  `Papers.arxiv_2311_08814.openSymmNhdsOne`,
  `Papers.arxiv_2311_08814.rightDoubleCosetEntourage`,
  `Papers.arxiv_2311_08814.leftDoubleCosetEntourage`,
  `Papers.arxiv_2311_08814.rightDoubleCosetBase`,
  `Papers.arxiv_2311_08814.leftDoubleCosetBase`: right coset spaces $K \backslash G$, double
  coset spaces $K \backslash G / H$, open symmetric neighborhoods of the identity
  $\mathscr{N}_s(e)$, and right/left entourages and bases on double coset spaces.

## Source correspondence

* `main.tex`, Section 2:
  - Relation and diagonal entourage definitions: `relInv`, `relComp`, `twoRel`, `diagEntourages`,
    `entourageBall`, `IsDiagUniformity`, `IsSeparatedDiagUniformity`, `IsDiagUniformityBase`.
  - `\label{p1}`: `isDiagUniformity_diagUniformityOfBase`,
    `isDiagUniformityBase_diagUniformityOfBase`, `eq_diagUniformityOfBase_of_isDiagUniformityBase`,
    `isSeparatedDiagUniformity_diagUniformityOfBase`.
  - `\label{t1}`: `inducedTopOfDiagUniformity`, `isOpen_inducedTopOfDiagUniformity_iff`,
    `uniformSpaceOfDiagUniformity`, `uniformSpaceOfDiagUniformity_toTopologicalSpace`.
  - `\label{T1}`: `pseudoMetrizableSpace_iff_exists_countable_diagUniformityBase`,
    `metrizableSpace_iff_exists_countable_separatedDiagUniformityBase`.
  - Coset and double coset preliminaries: `RightCosetSpace`, `DoubleCosetSpace`, `openSymmNhdsOne`,
    `rightDoubleCosetEntourage`, `leftDoubleCosetEntourage`, `rightDoubleCosetBase`,
    `leftDoubleCosetBase`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped Pointwise Relator SetRel Uniformity

namespace Papers.arxiv_2311_08814

/-! ### Symmetric diagonal entourages and relation operations -/

section Relations

variable {X : Type*}

/-- The inverse relation $-A = \{(x, y) : (y, x) \in A\}$ of a binary relation $A \subseteq X^2$. -/
def relInv (A : Set (X × X)) : Set (X × X) := SetRel.inv A

lemma relInv_def (A : Set (X × X)) : relInv A = SetRel.inv A := rfl

@[simp, grind =]
lemma mem_relInv {A : Set (X × X)} {p : X × X} : p ∈ relInv A ↔ (p.2, p.1) ∈ A := Iff.rfl

@[simp] lemma relInv_relInv (A : Set (X × X)) : relInv (relInv A) = A := rfl

lemma relInv_mono {A B : Set (X × X)} (h : A ⊆ B) : relInv A ⊆ relInv B := SetRel.inv_mono h

/-- Composition $A + B = \{(x, z) : \exists y, (x, y) \in A \wedge (y, z) \in B\}$ of relations. -/
def relComp (A B : Set (X × X)) : Set (X × X) := SetRel.comp A B

lemma relComp_def (A B : Set (X × X)) : relComp A B = SetRel.comp A B := rfl

@[simp, grind =]
lemma mem_relComp {A B : Set (X × X)} {p : X × X} :
    p ∈ relComp A B ↔ ∃ y : X, (p.1, y) ∈ A ∧ (y, p.2) ∈ B := Iff.rfl

lemma relComp_mono {A₁ A₂ B₁ B₂ : Set (X × X)} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    relComp A₁ B₁ ⊆ relComp A₂ B₂ := SetRel.comp_subset_comp hA hB

/-- Self-composition $2A = A + A$ of a binary relation $A \subseteq X \times X$. -/
def twoRel (A : Set (X × X)) : Set (X × X) := relComp A A

lemma twoRel_def (A : Set (X × X)) : twoRel A = relComp A A := rfl

@[simp, grind =]
lemma mem_twoRel {A : Set (X × X)} {p : X × X} :
    p ∈ twoRel A ↔ ∃ y : X, (p.1, y) ∈ A ∧ (y, p.2) ∈ A := Iff.rfl

lemma twoRel_mono {A B : Set (X × X)} (h : A ⊆ B) : twoRel A ⊆ twoRel B := relComp_mono h h

/-- The family $\mathcal{D}_X$ of symmetric entourages of the diagonal $\Delta_X$. -/
def diagEntourages (X : Type*) : Set (Set (X × X)) := {V | Set.diagonal X ⊆ V ∧ V = relInv V}

lemma diagEntourages_def (X : Type*) :
    diagEntourages X = {V | Set.diagonal X ⊆ V ∧ V = relInv V} := rfl

@[simp, grind =]
lemma mem_diagEntourages {V : Set (X × X)} :
    V ∈ diagEntourages X ↔ Set.diagonal X ⊆ V ∧ V = relInv V := Iff.rfl

lemma univ_mem_diagEntourages : (Set.univ : Set (X × X)) ∈ diagEntourages X :=
  ⟨subset_univ _, rfl⟩

lemma diagonal_mem_diagEntourages : Set.diagonal X ∈ diagEntourages X :=
  ⟨Subset.rfl, Set.ext fun ⟨_, _⟩ ↦ by simp [eq_comm]⟩

lemma refl_of_mem_diagEntourages {V : Set (X × X)} (hV : V ∈ diagEntourages X) (x : X) :
    (x, x) ∈ V := hV.1 rfl

lemma symm_of_mem_diagEntourages {V : Set (X × X)} (hV : V ∈ diagEntourages X) {x y : X}
    (h : (x, y) ∈ V) : (y, x) ∈ V := by
  have h' : (x, y) ∈ relInv V := hV.2 ▸ h
  exact h'

lemma isSymm_of_mem_diagEntourages {V : Set (X × X)} (hV : V ∈ diagEntourages X) :
    SetRel.IsSymm V := ⟨fun _ _ h ↦ symm_of_mem_diagEntourages hV h⟩

lemma inter_mem_diagEntourages {V₁ V₂ : Set (X × X)} (h₁ : V₁ ∈ diagEntourages X)
    (h₂ : V₂ ∈ diagEntourages X) : V₁ ∩ V₂ ∈ diagEntourages X :=
  ⟨subset_inter h₁.1 h₂.1, Set.ext fun ⟨_, _⟩ ↦
    ⟨fun ⟨hx₁, hx₂⟩ ↦ ⟨symm_of_mem_diagEntourages h₁ hx₁, symm_of_mem_diagEntourages h₂ hx₂⟩,
     fun ⟨hx₁, hx₂⟩ ↦ ⟨symm_of_mem_diagEntourages h₁ hx₁, symm_of_mem_diagEntourages h₂ hx₂⟩⟩⟩

/-- The ball $V[x_0] = \{x \in X : (x_0, x) \in V\}$ with center $x_0$ and radius $V$. -/
def entourageBall (V : Set (X × X)) (x₀ : X) : Set X := {x | (x₀, x) ∈ V}

lemma entourageBall_def (V : Set (X × X)) (x₀ : X) : entourageBall V x₀ = {x | (x₀, x) ∈ V} := rfl

@[simp, grind =]
lemma mem_entourageBall {V : Set (X × X)} {x₀ x : X} : x ∈ entourageBall V x₀ ↔ (x₀, x) ∈ V :=
  Iff.rfl

/-- For symmetric diagonal entourages $V \in \mathcal{D}_X$, `entourageBall V x₀` agrees with
`SetRel.ball V x₀`. -/
lemma entourageBall_eq_ball {V : Set (X × X)} (hV : V ∈ diagEntourages X) (x₀ : X) :
    entourageBall V x₀ = SetRel.ball V x₀ :=
  Set.ext fun _ ↦ ⟨symm_of_mem_diagEntourages hV, symm_of_mem_diagEntourages hV⟩

lemma entourageBall_eq_inv_ball (V : Set (X × X)) (x₀ : X) :
    entourageBall V x₀ = SetRel.ball (SetRel.inv V) x₀ := rfl

lemma self_mem_entourageBall_of_mem_diagEntourages {V : Set (X × X)}
    (hV : V ∈ diagEntourages X) (x₀ : X) : x₀ ∈ entourageBall V x₀ :=
  refl_of_mem_diagEntourages hV x₀

lemma entourageBall_mono {V W : Set (X × X)} (h : V ⊆ W) (x₀ : X) :
    entourageBall V x₀ ⊆ entourageBall W x₀ := fun _ hx ↦ h hx

@[simp] lemma entourageBall_inter (V₁ V₂ : Set (X × X)) (x₀ : X) :
    entourageBall (V₁ ∩ V₂) x₀ = entourageBall V₁ x₀ ∩ entourageBall V₂ x₀ := rfl

end Relations

/-! ### Uniformities, separated uniformities, and bases in $\mathcal{D}_X$ -/

section DiagUniformity

variable {X : Type*}

/-- A uniformity on $X$ presented as a nonempty subfamily $\mathcal{U} \subseteq \mathcal{D}_X$
closed under supersets in $\mathcal{D}_X$, finite intersections, and relation halving. -/
def IsDiagUniformity (𝒰 : Set (Set (X × X))) : Prop :=
  𝒰.Nonempty ∧ 𝒰 ⊆ diagEntourages X ∧
  (∀ V ∈ 𝒰, ∀ W ∈ diagEntourages X, V ⊆ W → W ∈ 𝒰) ∧
  (∀ V₁ ∈ 𝒰, ∀ V₂ ∈ 𝒰, V₁ ∩ V₂ ∈ 𝒰) ∧ (∀ V ∈ 𝒰, ∃ W ∈ 𝒰, twoRel W ⊆ V)

lemma isDiagUniformity_def (𝒰 : Set (Set (X × X))) :
    IsDiagUniformity 𝒰 ↔ 𝒰.Nonempty ∧ 𝒰 ⊆ diagEntourages X ∧
      (∀ V ∈ 𝒰, ∀ W ∈ diagEntourages X, V ⊆ W → W ∈ 𝒰) ∧
      (∀ V₁ ∈ 𝒰, ∀ V₂ ∈ 𝒰, V₁ ∩ V₂ ∈ 𝒰) ∧ (∀ V ∈ 𝒰, ∃ W ∈ 𝒰, twoRel W ⊆ V) := Iff.rfl

/-- Under upward closure in $\mathcal{D}_X$, nonemptiness of $\mathcal{U}$ is equivalent to
$X \times X \in \mathcal{U}$. -/
theorem isDiagUniformity_iff_univ_mem {𝒰 : Set (Set (X × X))} :
    IsDiagUniformity 𝒰 ↔ Set.univ ∈ 𝒰 ∧ 𝒰 ⊆ diagEntourages X ∧
      (∀ V ∈ 𝒰, ∀ W ∈ diagEntourages X, V ⊆ W → W ∈ 𝒰) ∧
      (∀ V₁ ∈ 𝒰, ∀ V₂ ∈ 𝒰, V₁ ∩ V₂ ∈ 𝒰) ∧ (∀ V ∈ 𝒰, ∃ W ∈ 𝒰, twoRel W ⊆ V) :=
  ⟨fun ⟨⟨V, hV⟩, hsub, hup, hinter, htwo⟩ ↦
    ⟨hup V hV Set.univ univ_mem_diagEntourages (subset_univ V), hsub, hup, hinter, htwo⟩,
   fun ⟨huniv, hsub, hup, hinter, htwo⟩ ↦ ⟨⟨Set.univ, huniv⟩, hsub, hup, hinter, htwo⟩⟩

lemma IsDiagUniformity.univ_mem {𝒰 : Set (Set (X × X))} (h𝒰 : IsDiagUniformity 𝒰) :
    Set.univ ∈ 𝒰 := (isDiagUniformity_iff_univ_mem.mp h𝒰).1

/-- A separated uniformity on $X$, satisfying $\bigcap \mathcal{U} = \Delta_X$. -/
def IsSeparatedDiagUniformity (𝒰 : Set (Set (X × X))) : Prop :=
  IsDiagUniformity 𝒰 ∧ ⋂₀ 𝒰 = Set.diagonal X

lemma isSeparatedDiagUniformity_def (𝒰 : Set (Set (X × X))) :
    IsSeparatedDiagUniformity 𝒰 ↔ IsDiagUniformity 𝒰 ∧ ⋂₀ 𝒰 = Set.diagonal X := Iff.rfl

/-- A subfamily $\mathcal{B} \subseteq \mathcal{U}$ is a base for the uniformity $\mathcal{U}$ if
every member of $\mathcal{U}$ contains a member of $\mathcal{B}$. -/
def IsDiagUniformityBase (ℬ 𝒰 : Set (Set (X × X))) : Prop :=
  ℬ ⊆ 𝒰 ∧ ∀ V ∈ 𝒰, ∃ W ∈ ℬ, W ⊆ V

lemma isDiagUniformityBase_def (ℬ 𝒰 : Set (Set (X × X))) :
    IsDiagUniformityBase ℬ 𝒰 ↔ ℬ ⊆ 𝒰 ∧ ∀ V ∈ 𝒰, ∃ W ∈ ℬ, W ⊆ V := Iff.rfl

/-- Conditions on a nonempty subfamily $\mathcal{B} \subseteq \mathcal{D}_X$ to form a base for a
uniformity on $X$. -/
def IsDiagBaseCandidate (ℬ : Set (Set (X × X))) : Prop :=
  ℬ.Nonempty ∧ ℬ ⊆ diagEntourages X ∧
  (∀ V₁ ∈ ℬ, ∀ V₂ ∈ ℬ, ∃ V ∈ ℬ, V ⊆ V₁ ∩ V₂) ∧ (∀ V ∈ ℬ, ∃ W ∈ ℬ, twoRel W ⊆ V)

lemma isDiagBaseCandidate_def (ℬ : Set (Set (X × X))) :
    IsDiagBaseCandidate ℬ ↔ ℬ.Nonempty ∧ ℬ ⊆ diagEntourages X ∧
      (∀ V₁ ∈ ℬ, ∀ V₂ ∈ ℬ, ∃ V ∈ ℬ, V ⊆ V₁ ∩ V₂) ∧ (∀ V ∈ ℬ, ∃ W ∈ ℬ, twoRel W ⊆ V) := Iff.rfl

/-- The diagonal uniformity generated by a base family $\mathcal{B}$ in $\mathcal{D}_X$. -/
def diagUniformityOfBase (X : Type*) (ℬ : Set (Set (X × X))) : Set (Set (X × X)) :=
  {W ∈ diagEntourages X | ∃ V ∈ ℬ, V ⊆ W}

lemma diagUniformityOfBase_def (X : Type*) (ℬ : Set (Set (X × X))) :
    diagUniformityOfBase X ℬ = {W ∈ diagEntourages X | ∃ V ∈ ℬ, V ⊆ W} := rfl

@[simp, grind =]
lemma mem_diagUniformityOfBase {ℬ : Set (Set (X × X))} {W : Set (X × X)} :
    W ∈ diagUniformityOfBase X ℬ ↔ W ∈ diagEntourages X ∧ ∃ V ∈ ℬ, V ⊆ W := Iff.rfl

/-- If $\mathcal{B} \subseteq \mathcal{D}_X$ satisfies the base axioms, then the upward closure of
$\mathcal{B}$ in $\mathcal{D}_X$ is a uniformity on $X$. -/
theorem isDiagUniformity_diagUniformityOfBase {ℬ : Set (Set (X × X))}
    (hℬ : IsDiagBaseCandidate ℬ) : IsDiagUniformity (diagUniformityOfBase X ℬ) := by
  obtain ⟨⟨V₀, hV₀⟩, hsub, hinter, htwo⟩ := hℬ
  refine ⟨⟨V₀, hsub hV₀, V₀, hV₀, Subset.rfl⟩, fun W hW ↦ hW.1, ?_, ?_, ?_⟩
  · rintro V ⟨-, U, hU, hUV⟩ W hW hVW
    exact ⟨hW, U, hU, hUV.trans hVW⟩
  · rintro V₁ ⟨hV₁, U₁, hU₁, hU₁V₁⟩ V₂ ⟨hV₂, U₂, hU₂, hU₂V₂⟩
    obtain ⟨U, hU, hUU⟩ := hinter U₁ hU₁ U₂ hU₂
    exact ⟨inter_mem_diagEntourages hV₁ hV₂, U, hU, hUU.trans (inter_subset_inter hU₁V₁ hU₂V₂)⟩
  · rintro V ⟨-, U, hU, hUV⟩
    obtain ⟨W, hW, hWU⟩ := htwo U hU
    exact ⟨W, ⟨hsub hW, W, hW, Subset.rfl⟩, hWU.trans hUV⟩

/-- If $\mathcal{B} \subseteq \mathcal{D}_X$ satisfies the base axioms, then $\mathcal{B}$ is a
base for `diagUniformityOfBase X ℬ`. -/
theorem isDiagUniformityBase_diagUniformityOfBase {ℬ : Set (Set (X × X))}
    (hℬ : IsDiagBaseCandidate ℬ) : IsDiagUniformityBase ℬ (diagUniformityOfBase X ℬ) :=
  ⟨fun V hV ↦ ⟨hℬ.2.1 hV, V, hV, Subset.rfl⟩, fun _ hW ↦ hW.2⟩

/-- Any uniformity $\mathcal{U}$ admitting $\mathcal{B}$ as a base coincides with
`diagUniformityOfBase X ℬ`. -/
theorem eq_diagUniformityOfBase_of_isDiagUniformityBase {ℬ 𝒰 : Set (Set (X × X))}
    (h𝒰 : IsDiagUniformity 𝒰) (hB : IsDiagUniformityBase ℬ 𝒰) :
    𝒰 = diagUniformityOfBase X ℬ :=
  Set.ext fun W ↦ ⟨fun hW ↦ ⟨h𝒰.2.1 hW, hB.2 W hW⟩,
    fun ⟨hW, V, hV, hVW⟩ ↦ h𝒰.2.2.1 V (hB.1 hV) W hW hVW⟩

lemma sInter_eq_of_isDiagUniformityBase {ℬ 𝒰 : Set (Set (X × X))}
    (hB : IsDiagUniformityBase ℬ 𝒰) : ⋂₀ 𝒰 = ⋂₀ ℬ :=
  Subset.antisymm (sInter_subset_sInter hB.1) fun _ hp V hV ↦
    let ⟨W, hW, hWV⟩ := hB.2 V hV; hWV (hp W hW)

/-- If $\mathcal{B}$ satisfies the base candidate axioms together with
$\bigcap \mathcal{B} = \Delta_X$, then `diagUniformityOfBase X ℬ` is a separated uniformity. -/
theorem isSeparatedDiagUniformity_diagUniformityOfBase {ℬ : Set (Set (X × X))}
    (hℬ : IsDiagBaseCandidate ℬ) (hsep : ⋂₀ ℬ = Set.diagonal X) :
    IsSeparatedDiagUniformity (diagUniformityOfBase X ℬ) :=
  ⟨isDiagUniformity_diagUniformityOfBase hℬ,
    (sInter_eq_of_isDiagUniformityBase (isDiagUniformityBase_diagUniformityOfBase hℬ)).trans hsep⟩

end DiagUniformity

/-! ### Induced topology, `UniformSpace` equivalence, and metrization -/

section InducedTopologyAndMetrization

variable {X : Type*}

/-- Every uniformity $\mathcal{U} \subseteq \mathcal{D}_X$ induces a topology on $X$ in which
$U \subseteq X$ is open iff every $x \in U$ admits $V \in \mathcal{U}$ with $V[x] \subseteq U$. -/
@[instance_reducible]
def inducedTopOfDiagUniformity (𝒰 : Set (Set (X × X))) (h𝒰 : IsDiagUniformity 𝒰) :
    TopologicalSpace X where
  IsOpen U := ∀ x ∈ U, ∃ V ∈ 𝒰, entourageBall V x ⊆ U
  isOpen_univ := fun _ _ ↦ ⟨Set.univ, h𝒰.univ_mem, subset_univ _⟩
  isOpen_inter U₁ U₂ h₁ h₂ x hx := by
    obtain ⟨V₁, hV₁, hsub₁⟩ := h₁ x hx.1
    obtain ⟨V₂, hV₂, hsub₂⟩ := h₂ x hx.2
    exact ⟨V₁ ∩ V₂, h𝒰.2.2.2.1 V₁ hV₁ V₂ hV₂, subset_inter
      ((entourageBall_mono inter_subset_left x).trans hsub₁)
      ((entourageBall_mono inter_subset_right x).trans hsub₂)⟩
  isOpen_sUnion := by
    rintro _ hS x ⟨U, hUS, hxU⟩
    obtain ⟨V, hV, hsub⟩ := hS U hUS x hxU
    exact ⟨V, hV, hsub.trans (subset_sUnion_of_mem hUS)⟩

lemma isOpen_inducedTopOfDiagUniformity_iff {𝒰 : Set (Set (X × X))} (h𝒰 : IsDiagUniformity 𝒰)
    {U : Set X} : @IsOpen X (inducedTopOfDiagUniformity 𝒰 h𝒰) U ↔
      ∀ x ∈ U, ∃ V ∈ 𝒰, entourageBall V x ⊆ U := Iff.rfl

/-- Filter basis on $X \times X$ attached to a diagonal uniformity $\mathcal{U}$. -/
def diagFilterBasis (𝒰 : Set (Set (X × X))) (h𝒰 : IsDiagUniformity 𝒰) : FilterBasis (X × X) where
  sets := 𝒰
  nonempty := h𝒰.1
  inter_sets {_ _} h₁ h₂ := ⟨_, h𝒰.2.2.2.1 _ h₁ _ h₂, Subset.rfl⟩

/-- `UniformSpace.Core` associated to a diagonal uniformity $\mathcal{U}$. -/
def uniformCoreOfDiagUniformity (𝒰 : Set (Set (X × X))) (h𝒰 : IsDiagUniformity 𝒰) :
    UniformSpace.Core X :=
  UniformSpace.Core.mkOfBasis (diagFilterBasis 𝒰 h𝒰)
    (fun _ hr x ↦ refl_of_mem_diagEntourages (h𝒰.2.1 hr) x)
    (fun r hr ↦ ⟨r, hr, fun ⟨_, _⟩ hxy ↦ symm_of_mem_diagEntourages (h𝒰.2.1 hr) hxy⟩)
    (fun r hr ↦ h𝒰.2.2.2.2 r hr)

/-- The canonical `UniformSpace X` structure associated to a diagonal uniformity $\mathcal{U}$. -/
@[instance_reducible]
def uniformSpaceOfDiagUniformity (𝒰 : Set (Set (X × X))) (h𝒰 : IsDiagUniformity 𝒰) :
    UniformSpace X := UniformSpace.ofCore (uniformCoreOfDiagUniformity 𝒰 h𝒰)

/-- The uniformity filter of `uniformSpaceOfDiagUniformity 𝒰 h𝒰` has $\mathcal{U}$ as a basis. -/
theorem hasBasis_uniformity_ofDiagUniformity {𝒰 : Set (Set (X × X))} (h𝒰 : IsDiagUniformity 𝒰) :
    Filter.HasBasis 𝓤[uniformSpaceOfDiagUniformity 𝒰 h𝒰] (· ∈ 𝒰) id :=
  (diagFilterBasis 𝒰 h𝒰).hasBasis

/-- If $\mathcal{B}$ is a base for $\mathcal{U}$, then the uniformity filter of
`uniformSpaceOfDiagUniformity 𝒰 h𝒰` has $\mathcal{B}$ as a basis. -/
theorem hasBasis_uniformity_ofDiagUniformityBase {ℬ 𝒰 : Set (Set (X × X))}
    (h𝒰 : IsDiagUniformity 𝒰) (hB : IsDiagUniformityBase ℬ 𝒰) :
    Filter.HasBasis 𝓤[uniformSpaceOfDiagUniformity 𝒰 h𝒰] (· ∈ ℬ) id :=
  (hasBasis_uniformity_ofDiagUniformity h𝒰).to_hasBasis
    (fun V hV ↦ hB.2 V hV) (fun W hW ↦ ⟨W, hB.1 hW, Subset.rfl⟩)

lemma mem_uniformity_ofDiagUniformity_iff {𝒰 : Set (Set (X × X))} (h𝒰 : IsDiagUniformity 𝒰)
    {S : Set (X × X)} : S ∈ 𝓤[uniformSpaceOfDiagUniformity 𝒰 h𝒰] ↔ ∃ V ∈ 𝒰, V ⊆ S :=
  (hasBasis_uniformity_ofDiagUniformity h𝒰).mem_iff

lemma mem_uniformity_ofDiagUniformity_diagEntourages_iff {𝒰 : Set (Set (X × X))}
    (h𝒰 : IsDiagUniformity 𝒰) {W : Set (X × X)} (hW : W ∈ diagEntourages X) :
    W ∈ 𝓤[uniformSpaceOfDiagUniformity 𝒰 h𝒰] ↔ W ∈ 𝒰 :=
  (mem_uniformity_ofDiagUniformity_iff h𝒰).trans
    ⟨fun ⟨V, hV, hVW⟩ ↦ h𝒰.2.2.1 V hV W hW hVW, fun hW𝒰 ↦ ⟨W, hW𝒰, Subset.rfl⟩⟩

/-- The topology of `uniformSpaceOfDiagUniformity 𝒰 h𝒰` coincides with
`inducedTopOfDiagUniformity 𝒰 h𝒰`. -/
theorem uniformSpaceOfDiagUniformity_toTopologicalSpace {𝒰 : Set (Set (X × X))}
    (h𝒰 : IsDiagUniformity 𝒰) :
    (uniformSpaceOfDiagUniformity 𝒰 h𝒰).toTopologicalSpace =
      inducedTopOfDiagUniformity 𝒰 h𝒰 := by
  let u : UniformSpace X := uniformSpaceOfDiagUniformity 𝒰 h𝒰
  ext U
  rw [@isOpen_iff_ball_subset X u U, isOpen_inducedTopOfDiagUniformity_iff]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨S, hS, hSU⟩ := h x hx
    obtain ⟨V, hV, hVS⟩ := (mem_uniformity_ofDiagUniformity_iff h𝒰).mp hS
    exact ⟨V, hV, (entourageBall_eq_ball (h𝒰.2.1 hV) x).symm ▸ (SetRel.ball_mono hVS x).trans hSU⟩
  · obtain ⟨V, hV, hVU⟩ := h x hx
    exact ⟨V, (hasBasis_uniformity_ofDiagUniformity h𝒰).mem_of_mem hV,
      (entourageBall_eq_ball (h𝒰.2.1 hV) x) ▸ hVU⟩

private lemma ker_uniformity_ofDiagUniformity {𝒰 : Set (Set (X × X))} (h𝒰 : IsDiagUniformity 𝒰) :
    (𝓤[uniformSpaceOfDiagUniformity 𝒰 h𝒰]).ker = ⋂₀ 𝒰 := by
  ext p
  simp only [Filter.mem_ker, mem_sInter, mem_uniformity_ofDiagUniformity_iff]
  exact ⟨fun h V hV ↦ h V ⟨V, hV, Subset.rfl⟩, fun h _ ⟨V, hV, hVS⟩ ↦ hVS (h V hV)⟩

/-- The topology induced by a diagonal uniformity $\mathcal{U}$ is $T_0$ if and only if
$\mathcal{U}$ is separated. -/
theorem t0Space_ofDiagUniformity_iff {𝒰 : Set (Set (X × X))} (h𝒰 : IsDiagUniformity 𝒰) :
    @T0Space X (uniformSpaceOfDiagUniformity 𝒰 h𝒰).toTopologicalSpace ↔
      IsSeparatedDiagUniformity 𝒰 := by
  let u : UniformSpace X := uniformSpaceOfDiagUniformity 𝒰 h𝒰
  rw [@t0Space_iff_ker_uniformity X u, ker_uniformity_ofDiagUniformity h𝒰,
    isSeparatedDiagUniformity_def]
  exact ⟨fun h ↦ ⟨h𝒰, h⟩, fun h ↦ h.2⟩

/-- The topology induced by a diagonal uniformity $\mathcal{U}$ is Hausdorff ($T_2$) if and only if
$\mathcal{U}$ is separated. -/
theorem t2Space_ofDiagUniformity_iff {𝒰 : Set (Set (X × X))} (h𝒰 : IsDiagUniformity 𝒰) :
    @T2Space X (uniformSpaceOfDiagUniformity 𝒰 h𝒰).toTopologicalSpace ↔
      IsSeparatedDiagUniformity 𝒰 := by
  let _ : UniformSpace X := uniformSpaceOfDiagUniformity 𝒰 h𝒰
  exact R1Space.t2Space_iff_t0Space.trans (t0Space_ofDiagUniformity_iff h𝒰)

/-- The family of symmetric diagonal entourages belonging to the uniformity filter of a
`UniformSpace`. -/
def diagUniformityOfUniformSpace (X : Type*) [UniformSpace X] : Set (Set (X × X)) :=
  {V ∈ 𝓤 X | V ∈ diagEntourages X}

lemma diagUniformityOfUniformSpace_def (X : Type*) [UniformSpace X] :
    diagUniformityOfUniformSpace X = {V ∈ 𝓤 X | V ∈ diagEntourages X} := rfl

@[simp, grind =]
lemma mem_diagUniformityOfUniformSpace [UniformSpace X] {V : Set (X × X)} :
    V ∈ diagUniformityOfUniformSpace X ↔ V ∈ 𝓤 X ∧ V ∈ diagEntourages X := Iff.rfl

private lemma mem_diagEntourages_iff_refl_isSymm [UniformSpace X] {V : Set (X × X)}
    (hV : V ∈ 𝓤 X) : V ∈ diagEntourages X ↔ SetRel.IsSymm V := by
  refine ⟨isSymm_of_mem_diagEntourages, fun _ ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨x, y⟩ hxy
    have heq : x = y := hxy
    exact heq ▸ refl_mem_uniformity hV
  · ext ⟨_, _⟩
    exact ⟨fun h ↦ SetRel.symm V h, fun h ↦ SetRel.symm V h⟩

/-- For any `UniformSpace X`, the symmetric entourages `{V ∈ 𝓤 X | V ∈ diagEntourages X}` form a
diagonal uniformity on $X$. -/
theorem isDiagUniformity_diagUniformityOfUniformSpace [UniformSpace X] :
    IsDiagUniformity (diagUniformityOfUniformSpace X) := by
  refine ⟨⟨Set.univ, univ_mem, univ_mem_diagEntourages⟩, fun _ hV ↦ hV.2,
    fun _ hV _ hW hVW ↦ ⟨mem_of_superset hV.1 hVW, hW⟩,
    fun _ h₁ _ h₂ ↦ ⟨inter_mem h₁.1 h₂.1, inter_mem_diagEntourages h₁.2 h₂.2⟩, ?_⟩
  rintro V ⟨hV, -⟩
  obtain ⟨W, hW, hsymm, hWV⟩ := comp_symm_mem_uniformity_sets hV
  exact ⟨W, ⟨hW, (mem_diagEntourages_iff_refl_isSymm hW).mpr hsymm⟩, hWV⟩

/-- Reconstructing a `UniformSpace X` from `diagUniformityOfUniformSpace X` recovers the original
uniform structure. -/
theorem uniformSpaceOfDiagUniformity_diagUniformityOfUniformSpace [u : UniformSpace X] :
    uniformSpaceOfDiagUniformity (diagUniformityOfUniformSpace X)
      isDiagUniformity_diagUniformityOfUniformSpace = u := by
  ext S
  rw [mem_uniformity_ofDiagUniformity_iff]
  refine ⟨fun ⟨_, hV, hVS⟩ ↦ mem_of_superset hV.1 hVS, fun hS ↦ ?_⟩
  obtain ⟨V, ⟨hV, hsymm⟩, hVS⟩ := UniformSpace.hasBasis_symmetric.mem_iff.mp hS
  exact ⟨V, ⟨hV, (mem_diagEntourages_iff_refl_isSymm hV).mpr hsymm⟩, hVS⟩

/-- For any `UniformSpace X`, `diagUniformityOfUniformSpace X` is separated iff `X` is $T_0$. -/
theorem isSeparatedDiagUniformity_diagUniformityOfUniformSpace_iff_t0Space [u : UniformSpace X] :
    IsSeparatedDiagUniformity (diagUniformityOfUniformSpace X) ↔ T0Space X := by
  have ht0 := t0Space_ofDiagUniformity_iff (isDiagUniformity_diagUniformityOfUniformSpace (X := X))
  rw [uniformSpaceOfDiagUniformity_diagUniformityOfUniformSpace (u := u)] at ht0
  exact ht0.symm

/-- For any `UniformSpace X`, `diagUniformityOfUniformSpace X` is separated iff `X` is $T_2$. -/
theorem isSeparatedDiagUniformity_diagUniformityOfUniformSpace_iff_t2Space [UniformSpace X] :
    IsSeparatedDiagUniformity (diagUniformityOfUniformSpace X) ↔ T2Space X :=
  isSeparatedDiagUniformity_diagUniformityOfUniformSpace_iff_t0Space.trans
    R1Space.t2Space_iff_t0Space.symm

/-- A topological space is pseudometrizable if and only if its topology is induced by a diagonal
uniformity admitting a countable base. -/
theorem pseudoMetrizableSpace_iff_exists_countable_diagUniformityBase [t : TopologicalSpace X] :
    TopologicalSpace.PseudoMetrizableSpace X ↔
      ∃ (𝒰 ℬ : Set (Set (X × X))) (h𝒰 : IsDiagUniformity 𝒰),
        IsDiagUniformityBase ℬ 𝒰 ∧ ℬ.Countable ∧ inducedTopOfDiagUniformity 𝒰 h𝒰 = t := by
  constructor
  · intro hpm
    obtain ⟨u, hut, hcg⟩ := hpm.exists_countably_generated
    let 𝒰 := @diagUniformityOfUniformSpace X u
    have h𝒰 : IsDiagUniformity 𝒰 := @isDiagUniformity_diagUniformityOfUniformSpace X u
    obtain ⟨V, hVbasis, hVsymm⟩ := @UniformSpace.has_seq_basis X u hcg
    refine ⟨𝒰, Set.range V, h𝒰, ⟨?_, fun W hW ↦ ?_⟩, Set.countable_range V, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact ⟨hVbasis.mem n, (@mem_diagEntourages_iff_refl_isSymm X u _ (hVbasis.mem n)).mpr
        (hVsymm n)⟩
    · obtain ⟨n, hn⟩ := hVbasis.mem_iff.mp hW.1
      exact ⟨V n, ⟨n, rfl⟩, hn⟩
    · rw [← uniformSpaceOfDiagUniformity_toTopologicalSpace h𝒰,
        @uniformSpaceOfDiagUniformity_diagUniformityOfUniformSpace X u, hut]
  · rintro ⟨𝒰, ℬ, h𝒰, hB, hBc, htop⟩
    exact ⟨⟨uniformSpaceOfDiagUniformity 𝒰 h𝒰,
      (uniformSpaceOfDiagUniformity_toTopologicalSpace h𝒰).trans htop,
      Filter.HasCountableBasis.isCountablyGenerated
        ⟨hasBasis_uniformity_ofDiagUniformityBase h𝒰 hB, hBc⟩⟩⟩

/-- A topological space is metrizable if and only if its topology is induced by a separated
diagonal uniformity admitting a countable base. -/
theorem metrizableSpace_iff_exists_countable_separatedDiagUniformityBase [t : TopologicalSpace X] :
    TopologicalSpace.MetrizableSpace X ↔
      ∃ (𝒰 ℬ : Set (Set (X × X))) (h𝒰 : IsSeparatedDiagUniformity 𝒰),
        IsDiagUniformityBase ℬ 𝒰 ∧ ℬ.Countable ∧ inducedTopOfDiagUniformity 𝒰 h𝒰.1 = t := by
  constructor
  · intro hm
    obtain ⟨𝒰, ℬ, h𝒰, hB, hBc, htop⟩ :=
      pseudoMetrizableSpace_iff_exists_countable_diagUniformityBase.mp hm.toPseudoMetrizableSpace
    have hsep : IsSeparatedDiagUniformity 𝒰 := by
      rw [← t0Space_ofDiagUniformity_iff h𝒰, uniformSpaceOfDiagUniformity_toTopologicalSpace h𝒰,
        htop]
      exact hm.toT0Space
    exact ⟨𝒰, ℬ, hsep, hB, hBc, htop⟩
  · rintro ⟨𝒰, ℬ, h𝒰, hB, hBc, htop⟩
    have hpm : TopologicalSpace.PseudoMetrizableSpace X :=
      pseudoMetrizableSpace_iff_exists_countable_diagUniformityBase.mpr ⟨𝒰, ℬ, h𝒰.1, hB, hBc, htop⟩
    have ht0 : T0Space X := by
      have h := (t0Space_ofDiagUniformity_iff h𝒰.1).mpr h𝒰
      rwa [uniformSpaceOfDiagUniformity_toTopologicalSpace h𝒰.1, htop] at h
    exact @TopologicalSpace.PseudoMetrizableSpace.toMetrizableSpace X t ht0 hpm

end InducedTopologyAndMetrization

/-! ### Right coset spaces $K \backslash G$ and double coset spaces $K \backslash G / H$ -/

section CosetSpaces

section AbstractGroup

variable {G : Type*} [Group G]

/-- The right coset space $K \backslash G$ of a group $G$ by a subgroup $K$. -/
abbrev RightCosetSpace (K : Subgroup G) : Type _ := Quotient (QuotientGroup.rightRel K)

/-- The canonical projection $G \to K \backslash G$ sending $x \mapsto Kx$. -/
def rightCosetMk (K : Subgroup G) (x : G) : RightCosetSpace K := Quotient.mk'' x

lemma rightCosetMk_def (K : Subgroup G) (x : G) : rightCosetMk K x = Quotient.mk'' x := rfl

lemma rightCosetMk_surjective (K : Subgroup G) : Function.Surjective (rightCosetMk K) :=
  Quotient.mk''_surjective

@[simp, grind =]
lemma rightCosetMk_eq_iff {K : Subgroup G} {x y : G} :
    rightCosetMk K x = rightCosetMk K y ↔ y ∈ (K : Set G) * {x} := by
  rw [rightCosetMk, rightCosetMk, Quotient.eq'', QuotientGroup.rightRel_apply, Set.mul_singleton,
    Set.mem_image]
  exact ⟨fun h ↦ ⟨y * x⁻¹, h, inv_mul_cancel_right y x⟩,
    fun ⟨_, hk, hkx⟩ ↦ hkx ▸ by simpa using hk⟩

lemma preimage_rightCosetMk_image (K : Subgroup G) (S : Set G) :
    rightCosetMk K ⁻¹' (rightCosetMk K '' S) = (K : Set G) * S := by
  ext y
  simp only [Set.mem_preimage, Set.mem_image, rightCosetMk_eq_iff, Set.mem_mul,
    Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hxS, k, hk, u, rfl, hy⟩
    exact ⟨k, hk, u, hxS, hy⟩
  · rintro ⟨k, hk, x, hxS, hy⟩
    exact ⟨x, hxS, k, hk, x, rfl, hy⟩

lemma preimage_rightCosetMk_singleton (K : Subgroup G) (x : G) :
    rightCosetMk K ⁻¹' {rightCosetMk K x} = (K : Set G) * {x} := by
  rw [← Set.image_singleton, preimage_rightCosetMk_image]

/-- The double coset space $K \backslash G / H$ of a group $G$ by subgroups $K$ and $H$. -/
abbrev DoubleCosetSpace (K H : Subgroup G) : Type _ := Quotient (DoubleCoset.setoid (K : Set G) H)

/-- The canonical projection $\pi : G \to K \backslash G / H$ sending $x \mapsto KxH$. -/
def doubleCosetMk (K H : Subgroup G) (x : G) : DoubleCosetSpace K H := DoubleCoset.mk K H x

lemma doubleCosetMk_def (K H : Subgroup G) (x : G) :
    doubleCosetMk K H x = DoubleCoset.mk K H x := rfl

lemma doubleCosetMk_surjective (K H : Subgroup G) : Function.Surjective (doubleCosetMk K H) :=
  Quotient.mk''_surjective

@[simp, grind =]
lemma doubleCosetMk_eq_iff {K H : Subgroup G} {x y : G} :
    doubleCosetMk K H x = doubleCosetMk K H y ↔ y ∈ (K : Set G) * {x} * (H : Set G) := by
  change DoubleCoset.mk K H x = DoubleCoset.mk K H y ↔
    y ∈ DoubleCoset.doubleCoset x (K : Set G) (H : Set G)
  rw [DoubleCoset.eq, DoubleCoset.mem_doubleCoset]
  rfl

lemma preimage_doubleCosetMk_image (K H : Subgroup G) (S : Set G) :
    doubleCosetMk K H ⁻¹' (doubleCosetMk K H '' S) = (K : Set G) * S * (H : Set G) := by
  ext y
  simp only [Set.mem_preimage, Set.mem_image, doubleCosetMk_eq_iff, Set.mem_mul,
    Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hxS, a, ⟨k, hk, u, rfl, ha⟩, h, hh, hy⟩
    exact ⟨k * u, ⟨k, hk, u, hxS, rfl⟩, h, hh, ha ▸ hy⟩
  · rintro ⟨a, ⟨k, hk, x, hxS, ha⟩, h, hh, hy⟩
    exact ⟨x, hxS, k * x, ⟨k, hk, x, rfl, rfl⟩, h, hh, ha ▸ hy⟩

lemma preimage_doubleCosetMk_singleton (K H : Subgroup G) (x : G) :
    doubleCosetMk K H ⁻¹' {doubleCosetMk K H x} = (K : Set G) * {x} * (H : Set G) := by
  rw [← Set.image_singleton, preimage_doubleCosetMk_image]

@[simp] lemma image_doubleCosetMk_mul_left (K H : Subgroup G) (S : Set G) :
    doubleCosetMk K H '' ((K : Set G) * S) = doubleCosetMk K H '' S := by
  refine Set.Subset.antisymm ?_ (Set.image_mono fun s hs ↦ ⟨1, K.one_mem, s, hs, one_mul s⟩)
  rintro _ ⟨_, ⟨k, hk, s, hs, rfl⟩, rfl⟩
  exact ⟨s, hs, doubleCosetMk_eq_iff.mpr ⟨k * s, ⟨k, hk, s, rfl, rfl⟩, 1, H.one_mem, mul_one _⟩⟩

@[simp] lemma image_doubleCosetMk_mul_right (K H : Subgroup G) (S : Set G) :
    doubleCosetMk K H '' (S * (H : Set G)) = doubleCosetMk K H '' S := by
  refine Set.Subset.antisymm ?_ (Set.image_mono fun s hs ↦ ⟨s, hs, 1, H.one_mem, mul_one s⟩)
  rintro _ ⟨_, ⟨s, hs, h, hh, rfl⟩, rfl⟩
  exact ⟨s, hs, doubleCosetMk_eq_iff.mpr ⟨1 * s, ⟨1, K.one_mem, s, rfl, rfl⟩, h, hh, by simp⟩⟩

lemma doubleCoset_inv_rel {K H : Subgroup G} {x y : G}
    (h : DoubleCoset.setoid (K : Set G) H x y) : DoubleCoset.setoid (H : Set G) K x⁻¹ y⁻¹ := by
  rw [DoubleCoset.rel_iff] at h ⊢
  obtain ⟨k, hk, b, hb, rfl⟩ := h
  exact ⟨b⁻¹, H.inv_mem hb, k⁻¹, K.inv_mem hk, by simp [mul_assoc]⟩

end AbstractGroup

section TopologicalGroup

variable {G : Type*} [Group G] [TopologicalSpace G]

@[continuity, fun_prop]
lemma continuous_rightCosetMk (K : Subgroup G) : Continuous (rightCosetMk K) := continuous_quot_mk

lemma isQuotientMap_rightCosetMk (K : Subgroup G) : IsQuotientMap (rightCosetMk K) :=
  isQuotientMap_quot_mk

@[continuity, fun_prop]
lemma continuous_doubleCosetMk (K H : Subgroup G) : Continuous (doubleCosetMk K H) :=
  continuous_quot_mk

lemma isQuotientMap_doubleCosetMk (K H : Subgroup G) : IsQuotientMap (doubleCosetMk K H) :=
  isQuotientMap_quot_mk

/-- Canonical homeomorphism $\{e\} \backslash G / H \simeq G / H$ sending
`doubleCosetMk ⊥ H x` to `QuotientGroup.mk x`. -/
def doubleCosetBotLeftHomeomorph (H : Subgroup G) : DoubleCosetSpace ⊥ H ≃ₜ G ⧸ H where
  toFun := Quotient.map' id fun x y h ↦
    (Eq.to_iff (congr_fun₂ (DoubleCoset.bot_rel_eq_leftRel H) x y)).mp h
  invFun := Quotient.map' id fun x y h ↦
    (Eq.to_iff (congr_fun₂ (DoubleCoset.bot_rel_eq_leftRel H) x y)).mpr h
  left_inv := Quotient.ind' fun _ ↦ rfl
  right_inv := Quotient.ind' fun _ ↦ rfl
  continuous_toFun := by exact continuous_id.quotient_map' _
  continuous_invFun := by exact continuous_id.quotient_map' _

@[simp, grind =] lemma doubleCosetBotLeftHomeomorph_mk (H : Subgroup G) (x : G) :
    doubleCosetBotLeftHomeomorph H (doubleCosetMk ⊥ H x) = QuotientGroup.mk x := rfl

@[simp, grind =] lemma doubleCosetBotLeftHomeomorph_symm_mk (H : Subgroup G) (x : G) :
    (doubleCosetBotLeftHomeomorph H).symm (QuotientGroup.mk x) = doubleCosetMk ⊥ H x := rfl

/-- Canonical homeomorphism $K \backslash G / \{e\} \simeq K \backslash G$ sending
`doubleCosetMk K ⊥ x` to `rightCosetMk K x`. -/
def doubleCosetBotRightHomeomorph (K : Subgroup G) :
    DoubleCosetSpace K ⊥ ≃ₜ RightCosetSpace K where
  toFun := Quotient.map' id fun x y h ↦
    (Eq.to_iff (congr_fun₂ (DoubleCoset.rel_bot_eq_right_group_rel K) x y)).mp h
  invFun := Quotient.map' id fun x y h ↦
    (Eq.to_iff (congr_fun₂ (DoubleCoset.rel_bot_eq_right_group_rel K) x y)).mpr h
  left_inv := Quotient.ind' fun _ ↦ rfl
  right_inv := Quotient.ind' fun _ ↦ rfl
  continuous_toFun := by exact continuous_id.quotient_map' _
  continuous_invFun := by exact continuous_id.quotient_map' _

@[simp, grind =] lemma doubleCosetBotRightHomeomorph_mk (K : Subgroup G) (x : G) :
    doubleCosetBotRightHomeomorph K (doubleCosetMk K ⊥ x) = rightCosetMk K x := rfl

@[simp, grind =] lemma doubleCosetBotRightHomeomorph_symm_mk (K : Subgroup G) (x : G) :
    (doubleCosetBotRightHomeomorph K).symm (rightCosetMk K x) = doubleCosetMk K ⊥ x := rfl

section IsTopologicalGroupHomeomorphs

variable [IsTopologicalGroup G]

/-- Canonical inversion homeomorphism $K \backslash G / H \simeq H \backslash G / K$ sending
`doubleCosetMk K H x` to `doubleCosetMk H K x⁻¹`. -/
def doubleCosetInvHomeomorph (K H : Subgroup G) :
    DoubleCosetSpace K H ≃ₜ DoubleCosetSpace H K where
  toFun := Quotient.map' (·⁻¹) fun _ _ h ↦ doubleCoset_inv_rel h
  invFun := Quotient.map' (·⁻¹) fun _ _ h ↦ doubleCoset_inv_rel h
  left_inv := Quotient.ind' fun x ↦ congr_arg (doubleCosetMk K H) (inv_inv x)
  right_inv := Quotient.ind' fun x ↦ congr_arg (doubleCosetMk H K) (inv_inv x)
  continuous_toFun := by exact continuous_inv.quotient_map' _
  continuous_invFun := by exact continuous_inv.quotient_map' _

@[simp, grind =] lemma doubleCosetInvHomeomorph_mk (K H : Subgroup G) (x : G) :
    doubleCosetInvHomeomorph K H (doubleCosetMk K H x) = doubleCosetMk H K x⁻¹ := rfl

@[simp, grind =] lemma doubleCosetInvHomeomorph_symm_mk (K H : Subgroup G) (x : G) :
    (doubleCosetInvHomeomorph K H).symm (doubleCosetMk H K x) = doubleCosetMk K H x⁻¹ := rfl

/-- Canonical inversion homeomorphism $K \backslash G \simeq G / K$ sending
`rightCosetMk K x` to `QuotientGroup.mk x⁻¹`. -/
def rightCosetHomeomorphQuotientGroup (K : Subgroup G) : RightCosetSpace K ≃ₜ G ⧸ K where
  toFun := Quotient.map' (·⁻¹) fun _ _ h ↦ by
    rw [QuotientGroup.rightRel_apply] at h; rw [QuotientGroup.leftRel_apply, inv_inv]
    simpa [mul_inv_rev] using K.inv_mem h
  invFun := Quotient.map' (·⁻¹) fun _ _ h ↦ by
    rw [QuotientGroup.leftRel_apply] at h; rw [QuotientGroup.rightRel_apply, inv_inv]
    simpa [mul_inv_rev] using K.inv_mem h
  left_inv := Quotient.ind' fun x ↦ congr_arg (rightCosetMk K) (inv_inv x)
  right_inv := Quotient.ind' fun x ↦ congr_arg QuotientGroup.mk (inv_inv x)
  continuous_toFun := by exact continuous_inv.quotient_map' _
  continuous_invFun := by exact continuous_inv.quotient_map' _

@[simp, grind =] lemma rightCosetHomeomorphQuotientGroup_mk (K : Subgroup G) (x : G) :
    rightCosetHomeomorphQuotientGroup K (rightCosetMk K x) = QuotientGroup.mk x⁻¹ := rfl

@[simp, grind =] lemma rightCosetHomeomorphQuotientGroup_symm_mk (K : Subgroup G) (x : G) :
    (rightCosetHomeomorphQuotientGroup K).symm (QuotientGroup.mk x) = rightCosetMk K x⁻¹ := rfl

/-- Right-translation homeomorphism $K \backslash G \simeq K \backslash G$ sending
`rightCosetMk K x` to `rightCosetMk K (x * g)`. -/
def rightCosetMulRightHomeomorph (K : Subgroup G) (g : G) :
    RightCosetSpace K ≃ₜ RightCosetSpace K where
  toFun := Quotient.map' (· * g) fun _ _ h ↦ by
    rw [QuotientGroup.rightRel_apply] at h ⊢; simpa [mul_assoc] using h
  invFun := Quotient.map' (· * g⁻¹) fun _ _ h ↦ by
    rw [QuotientGroup.rightRel_apply] at h ⊢; simpa [mul_assoc] using h
  left_inv := Quotient.ind' fun x ↦ congr_arg (rightCosetMk K) (mul_inv_cancel_right x g)
  right_inv := Quotient.ind' fun x ↦ congr_arg (rightCosetMk K) (inv_mul_cancel_right x g)
  continuous_toFun := by exact (continuous_mul_const g).quotient_map' _
  continuous_invFun := by exact (continuous_mul_const g⁻¹).quotient_map' _

@[simp, grind =] lemma rightCosetMulRightHomeomorph_mk (K : Subgroup G) (g x : G) :
    rightCosetMulRightHomeomorph K g (rightCosetMk K x) = rightCosetMk K (x * g) := rfl

@[simp, grind =] lemma rightCosetMulRightHomeomorph_symm_mk (K : Subgroup G) (g x : G) :
    (rightCosetMulRightHomeomorph K g).symm (rightCosetMk K x) = rightCosetMk K (x * g⁻¹) := rfl

end IsTopologicalGroupHomeomorphs

/-! ### Open symmetric neighborhoods of $1$ -/

variable (G) in
/-- The family $\mathscr{N}_s(e)$ of open symmetric neighborhoods of the identity in $G$. -/
def openSymmNhdsOne : Set (Set G) := {V : Set G | IsOpen V ∧ (1 : G) ∈ V ∧ V⁻¹ = V}

variable (G) in
lemma openSymmNhdsOne_def :
    openSymmNhdsOne G = {V : Set G | IsOpen V ∧ (1 : G) ∈ V ∧ V⁻¹ = V} := rfl

@[simp, grind =] lemma mem_openSymmNhdsOne {V : Set G} :
    V ∈ openSymmNhdsOne G ↔ IsOpen V ∧ (1 : G) ∈ V ∧ V⁻¹ = V := Iff.rfl

lemma univ_mem_openSymmNhdsOne : (Set.univ : Set G) ∈ openSymmNhdsOne G :=
  ⟨isOpen_univ, trivial, Set.inv_univ⟩

lemma inv_mem_of_mem_openSymmNhdsOne {V : Set G} (hV : V ∈ openSymmNhdsOne G) {x : G}
    (hx : x ∈ V) : x⁻¹ ∈ V := hV.2.2 ▸ Set.inv_mem_inv.mpr hx

lemma inter_mem_openSymmNhdsOne {V₁ V₂ : Set G} (h₁ : V₁ ∈ openSymmNhdsOne G)
    (h₂ : V₂ ∈ openSymmNhdsOne G) : V₁ ∩ V₂ ∈ openSymmNhdsOne G :=
  ⟨h₁.1.inter h₂.1, ⟨h₁.2.1, h₂.2.1⟩, by rw [Set.inter_inv, h₁.2.2, h₂.2.2]⟩

/-- For any open neighborhood $U$ of $1$ in a topological group $G$, there exists an open symmetric
neighborhood $W \in \mathscr{N}_s(e)$ with $W \cdot W \subseteq U$ and $W \subseteq U$. -/
theorem exists_openSymmNhdsOne_mul_self_subset [IsTopologicalGroup G] {U : Set G}
    (hUopen : IsOpen U) (hU1 : (1 : G) ∈ U) :
    ∃ W ∈ openSymmNhdsOne G, W * W ⊆ U ∧ W ⊆ U := by
  have hmul : (fun p : G × G ↦ p.1 * p.2) ⁻¹' U ∈ 𝓝 ((1, 1) : G × G) :=
    continuous_mul.continuousAt.preimage_mem_nhds (by simpa using hUopen.mem_nhds hU1)
  rw [nhds_prod_eq] at hmul
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp hmul
  obtain ⟨A₀, hA₀sub, hA₀open, hA₀1⟩ := mem_nhds_iff.mp hA
  obtain ⟨B₀, hB₀sub, hB₀open, hB₀1⟩ := mem_nhds_iff.mp hB
  let W : Set G := (A₀ ∩ B₀) ∩ (A₀ ∩ B₀)⁻¹
  have hABopen : IsOpen (A₀ ∩ B₀) := hA₀open.inter hB₀open
  have h1AB : (1 : G) ∈ A₀ ∩ B₀ := ⟨hA₀1, hB₀1⟩
  have hW1 : (1 : G) ∈ W := ⟨h1AB, by simpa using h1AB⟩
  have hWW : W * W ⊆ U := fun _ ⟨x, hx, y, hy, hxy⟩ ↦
    hxy ▸ @hAB (x, y) ⟨hA₀sub hx.1.1, hB₀sub hy.1.2⟩
  exact ⟨W, ⟨hABopen.inter hABopen.inv, hW1, by simp [W, Set.inter_inv, Set.inter_comm]⟩, hWW,
    fun x hx ↦ by simpa using hWW ⟨x, hx, 1, hW1, mul_one x⟩⟩

lemma exists_openSymmNhdsOne_subset [IsTopologicalGroup G] {U : Set G}
    (hUopen : IsOpen U) (hU1 : (1 : G) ∈ U) : ∃ W ∈ openSymmNhdsOne G, W ⊆ U := by
  obtain ⟨W, hW, -, hWU⟩ := exists_openSymmNhdsOne_mul_self_subset hUopen hU1
  exact ⟨W, hW, hWU⟩

end TopologicalGroup

/-! ### Double coset entourages and bases -/

section DoubleCosetEntourages

variable {G : Type*} [Group G]

/-- The right entourage $E_V^r = \{(\pi(x), \pi(y)) : \pi(y) \in \pi(Vx)\}$ on the double coset
space $Z = K \backslash G / H$. -/
def rightDoubleCosetEntourage (K H : Subgroup G) (V : Set G) :
    Set (DoubleCosetSpace K H × DoubleCosetSpace K H) :=
  {p | ∃ x y : G, doubleCosetMk K H x = p.1 ∧ doubleCosetMk K H y = p.2 ∧
    doubleCosetMk K H y ∈ doubleCosetMk K H '' (V * {x})}

lemma rightDoubleCosetEntourage_def (K H : Subgroup G) (V : Set G) :
    rightDoubleCosetEntourage K H V =
      {p | ∃ x y : G, doubleCosetMk K H x = p.1 ∧ doubleCosetMk K H y = p.2 ∧
        doubleCosetMk K H y ∈ doubleCosetMk K H '' (V * {x})} := rfl

/-- The left entourage $E_V^l = \{(\pi(x), \pi(y)) : \pi(y) \in \pi(xV)\}$ on the double coset
space $Z = K \backslash G / H$. -/
def leftDoubleCosetEntourage (K H : Subgroup G) (V : Set G) :
    Set (DoubleCosetSpace K H × DoubleCosetSpace K H) :=
  {p | ∃ x y : G, doubleCosetMk K H x = p.1 ∧ doubleCosetMk K H y = p.2 ∧
    doubleCosetMk K H y ∈ doubleCosetMk K H '' ({x} * V)}

lemma leftDoubleCosetEntourage_def (K H : Subgroup G) (V : Set G) :
    leftDoubleCosetEntourage K H V =
      {p | ∃ x y : G, doubleCosetMk K H x = p.1 ∧ doubleCosetMk K H y = p.2 ∧
        doubleCosetMk K H y ∈ doubleCosetMk K H '' ({x} * V)} := rfl

/-- The family $\mathscr{B}_Z^r = \{E_V^r : V \in \mathscr{N}_s(e)\}$ of right entourages on
$Z = K \backslash G / H$. -/
def rightDoubleCosetBase [TopologicalSpace G] (K H : Subgroup G) :
    Set (Set (DoubleCosetSpace K H × DoubleCosetSpace K H)) :=
  {E | ∃ V ∈ openSymmNhdsOne G, E = rightDoubleCosetEntourage K H V}

lemma rightDoubleCosetBase_def [TopologicalSpace G] (K H : Subgroup G) :
    rightDoubleCosetBase K H =
      {E | ∃ V ∈ openSymmNhdsOne G, E = rightDoubleCosetEntourage K H V} := rfl

@[simp, grind =] lemma mem_rightDoubleCosetBase [TopologicalSpace G] {K H : Subgroup G}
    {E : Set (DoubleCosetSpace K H × DoubleCosetSpace K H)} :
    E ∈ rightDoubleCosetBase K H ↔
      ∃ V ∈ openSymmNhdsOne G, E = rightDoubleCosetEntourage K H V := Iff.rfl

/-- The family $\mathscr{B}_Z^l = \{E_V^l : V \in \mathscr{N}_s(e)\}$ of left entourages on
$Z = K \backslash G / H$. -/
def leftDoubleCosetBase [TopologicalSpace G] (K H : Subgroup G) :
    Set (Set (DoubleCosetSpace K H × DoubleCosetSpace K H)) :=
  {E | ∃ V ∈ openSymmNhdsOne G, E = leftDoubleCosetEntourage K H V}

lemma leftDoubleCosetBase_def [TopologicalSpace G] (K H : Subgroup G) :
    leftDoubleCosetBase K H =
      {E | ∃ V ∈ openSymmNhdsOne G, E = leftDoubleCosetEntourage K H V} := rfl

@[simp, grind =] lemma mem_leftDoubleCosetBase [TopologicalSpace G] {K H : Subgroup G}
    {E : Set (DoubleCosetSpace K H × DoubleCosetSpace K H)} :
    E ∈ leftDoubleCosetBase K H ↔
      ∃ V ∈ openSymmNhdsOne G, E = leftDoubleCosetEntourage K H V := Iff.rfl

private lemma mem_doubleCoset_iff_exists {K H : Subgroup G} {S : Set G} {y : G} :
    y ∈ (K : Set G) * S * (H : Set G) ↔ ∃ k ∈ K, ∃ s ∈ S, ∃ h ∈ H, y = k * s * h := by
  simp only [Set.mem_mul]
  exact ⟨fun ⟨_, ⟨k, hk, s, hs, rfl⟩, h, hh, hyeq⟩ ↦ ⟨k, hk, s, hs, h, hh, hyeq.symm⟩,
    fun ⟨k, hk, s, hs, h, hh, hyeq⟩ ↦ ⟨k * s, ⟨k, hk, s, hs, rfl⟩, h, hh, hyeq.symm⟩⟩

/-- Characterization of membership in $E_V^r$ in terms of double coset multiplication:
$(\pi(x), \pi(y)) \in E_V^r \iff y \in KVKxH$. -/
theorem mem_rightDoubleCosetEntourage_mk_iff {K H : Subgroup G} {V : Set G} {x y : G} :
    (doubleCosetMk K H x, doubleCosetMk K H y) ∈ rightDoubleCosetEntourage K H V ↔
      y ∈ (K : Set G) * V * (K : Set G) * {x} * (H : Set G) := by
  have hrhs : y ∈ (K : Set G) * V * (K : Set G) * {x} * (H : Set G) ↔
      ∃ k₂ ∈ K, ∃ v ∈ V, ∃ k₁ ∈ K, ∃ h ∈ H, y = k₂ * v * k₁ * x * h := by
    rw [show (K : Set G) * V * (K : Set G) * {x} * (H : Set G) =
      (K : Set G) * (V * (K : Set G) * {x}) * (H : Set G) by simp only [mul_assoc],
      mem_doubleCoset_iff_exists]
    simp only [Set.mem_mul, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨k₂, hk₂, s, ⟨a, ⟨v, hv, k₁, hk₁, ha⟩, u, hu, hs⟩, h, hh, hy⟩
      exact ⟨k₂, hk₂, v, hv, k₁, hk₁, h, hh, by rw [hy, ← hs, ← ha, hu]; simp [mul_assoc]⟩
    · rintro ⟨k₂, hk₂, v, hv, k₁, hk₁, h, hh, hy⟩
      exact ⟨k₂, hk₂, v * k₁ * x, ⟨v * k₁, ⟨v, hv, k₁, hk₁, rfl⟩, x, rfl, rfl⟩, h, hh,
        by rw [hy]; simp [mul_assoc]⟩
  rw [hrhs]
  constructor
  · rintro ⟨x', y', hx', hy', hy'mem⟩
    dsimp only at hx' hy'
    obtain ⟨k₁, hk₁, u₁, hu₁, h₁, hh₁, hx'eq⟩ :=
      mem_doubleCoset_iff_exists.mp (doubleCosetMk_eq_iff.mp hx'.symm)
    rw [Set.mem_singleton_iff.mp hu₁] at hx'eq
    rw [hx'eq] at hy'mem
    have hy'eq : doubleCosetMk K H y ∈ doubleCosetMk K H '' (V * {k₁ * x * h₁}) := hy' ▸ hy'mem
    rw [← Set.mem_preimage, preimage_doubleCosetMk_image, mem_doubleCoset_iff_exists] at hy'eq
    obtain ⟨k₂, hk₂, s, ⟨v, hv, u₂, hu₂, hs⟩, h₂, hh₂, hyeq⟩ := hy'eq
    rw [Set.mem_singleton_iff.mp hu₂] at hs
    exact ⟨k₂, hk₂, v, hv, k₁, hk₁, h₁ * h₂, H.mul_mem hh₁ hh₂,
      by rw [hyeq, ← hs]; simp [mul_assoc]⟩
  · rintro ⟨k₂, hk₂, v, hv, k₁, hk₁, h, hh, hy⟩
    refine ⟨k₁ * x, y, ?_, rfl, ⟨v * (k₁ * x), ⟨v, hv, k₁ * x, rfl, rfl⟩, ?_⟩⟩
    · rw [doubleCosetMk_eq_iff, mem_doubleCoset_iff_exists]
      exact ⟨k₁⁻¹, K.inv_mem hk₁, k₁ * x, rfl, 1, H.one_mem, by simp⟩
    · rw [doubleCosetMk_eq_iff, mem_doubleCoset_iff_exists]
      exact ⟨k₂, hk₂, v * (k₁ * x), rfl, h, hh, by rw [hy]; simp [mul_assoc]⟩

/-- Characterization of membership in $E_V^l$ in terms of double coset multiplication:
$(\pi(x), \pi(y)) \in E_V^l \iff y \in KxHVH$. -/
theorem mem_leftDoubleCosetEntourage_mk_iff {K H : Subgroup G} {V : Set G} {x y : G} :
    (doubleCosetMk K H x, doubleCosetMk K H y) ∈ leftDoubleCosetEntourage K H V ↔
      y ∈ (K : Set G) * {x} * (H : Set G) * V * (H : Set G) := by
  have hrhs : y ∈ (K : Set G) * {x} * (H : Set G) * V * (H : Set G) ↔
      ∃ k ∈ K, ∃ h₁ ∈ H, ∃ v ∈ V, ∃ h₂ ∈ H, y = k * x * h₁ * v * h₂ := by
    rw [show (K : Set G) * {x} * (H : Set G) * V * (H : Set G) =
      (K : Set G) * ({x} * (H : Set G) * V) * (H : Set G) by simp only [mul_assoc],
      mem_doubleCoset_iff_exists]
    simp only [Set.mem_mul, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, hk, s, ⟨a, ⟨u, hu, h₁, hh₁, ha⟩, v, hv, hs⟩, h₂, hh₂, hy⟩
      exact ⟨k, hk, h₁, hh₁, v, hv, h₂, hh₂, by rw [hy, ← hs, ← ha, hu]; simp [mul_assoc]⟩
    · rintro ⟨k, hk, h₁, hh₁, v, hv, h₂, hh₂, hy⟩
      exact ⟨k, hk, x * h₁ * v, ⟨x * h₁, ⟨x, rfl, h₁, hh₁, rfl⟩, v, hv, rfl⟩, h₂, hh₂,
        by rw [hy]; simp [mul_assoc]⟩
  rw [hrhs]
  constructor
  · rintro ⟨x', y', hx', hy', hy'mem⟩
    dsimp only at hx' hy'
    obtain ⟨k₁, hk₁, u₁, hu₁, h₁, hh₁, hx'eq⟩ :=
      mem_doubleCoset_iff_exists.mp (doubleCosetMk_eq_iff.mp hx'.symm)
    rw [Set.mem_singleton_iff.mp hu₁] at hx'eq
    rw [hx'eq] at hy'mem
    have hy'eq : doubleCosetMk K H y ∈ doubleCosetMk K H '' ({k₁ * x * h₁} * V) := hy' ▸ hy'mem
    rw [← Set.mem_preimage, preimage_doubleCosetMk_image, mem_doubleCoset_iff_exists] at hy'eq
    obtain ⟨k₂, hk₂, s, ⟨u₂, hu₂, v, hv, hs⟩, h₂, hh₂, hyeq⟩ := hy'eq
    rw [Set.mem_singleton_iff.mp hu₂] at hs
    exact ⟨k₂ * k₁, K.mul_mem hk₂ hk₁, h₁, hh₁, v, hv, h₂, hh₂,
      by rw [hyeq, ← hs]; simp [mul_assoc]⟩
  · rintro ⟨k, hk, h₁, hh₁, v, hv, h₂, hh₂, hy⟩
    refine ⟨x * h₁, y, ?_, rfl, ⟨(x * h₁) * v, ⟨x * h₁, rfl, v, hv, rfl⟩, ?_⟩⟩
    · rw [doubleCosetMk_eq_iff, mem_doubleCoset_iff_exists]
      exact ⟨1, K.one_mem, x * h₁, rfl, h₁⁻¹, H.inv_mem hh₁, by simp⟩
    · rw [doubleCosetMk_eq_iff, mem_doubleCoset_iff_exists]
      exact ⟨k, hk, (x * h₁) * v, rfl, h₂, hh₂, by rw [hy]; simp [mul_assoc]⟩

/-- Explicit formula for the entourage ball $E_V^r[\pi(x)] = \pi(VKx)$. -/
theorem entourageBall_rightDoubleCosetEntourage_mk (K H : Subgroup G) (V : Set G) (x : G) :
    entourageBall (rightDoubleCosetEntourage K H V) (doubleCosetMk K H x) =
      doubleCosetMk K H '' (V * (K : Set G) * {x}) := by
  ext z
  obtain ⟨y, rfl⟩ := doubleCosetMk_surjective K H z
  rw [mem_entourageBall, mem_rightDoubleCosetEntourage_mk_iff,
    ← Set.mem_preimage, preimage_doubleCosetMk_image]
  simp only [mul_assoc]

/-- Explicit formula for the entourage ball $E_V^l[\pi(x)] = \pi(xHV)$. -/
theorem entourageBall_leftDoubleCosetEntourage_mk (K H : Subgroup G) (V : Set G) (x : G) :
    entourageBall (leftDoubleCosetEntourage K H V) (doubleCosetMk K H x) =
      doubleCosetMk K H '' ({x} * (H : Set G) * V) := by
  ext z
  obtain ⟨y, rfl⟩ := doubleCosetMk_surjective K H z
  rw [mem_entourageBall, mem_leftDoubleCosetEntourage_mk_iff,
    ← Set.mem_preimage, preimage_doubleCosetMk_image]
  simp only [mul_assoc]

/-- Monotonicity of $V \mapsto E_V^r$ with respect to inclusion. -/
theorem rightDoubleCosetEntourage_mono (K H : Subgroup G) {V₁ V₂ : Set G} (h : V₁ ⊆ V₂) :
    rightDoubleCosetEntourage K H V₁ ⊆ rightDoubleCosetEntourage K H V₂ :=
  fun _ ⟨x, y, hx, hy, hymem⟩ ↦ ⟨x, y, hx, hy, Set.image_mono (Set.mul_subset_mul_right h) hymem⟩

/-- Monotonicity of $V \mapsto E_V^l$ with respect to inclusion. -/
theorem leftDoubleCosetEntourage_mono (K H : Subgroup G) {V₁ V₂ : Set G} (h : V₁ ⊆ V₂) :
    leftDoubleCosetEntourage K H V₁ ⊆ leftDoubleCosetEntourage K H V₂ :=
  fun _ ⟨x, y, hx, hy, hymem⟩ ↦ ⟨x, y, hx, hy, Set.image_mono (Set.mul_subset_mul_left h) hymem⟩

/-- Whenever $V \in \mathscr{N}_s(e)$, the right entourage $E_V^r$ is a symmetric diagonal
entourage on $K \backslash G / H$. -/
theorem rightDoubleCosetEntourage_mem_diagEntourages [TopologicalSpace G] (K H : Subgroup G)
    {V : Set G} (hV : V ∈ openSymmNhdsOne G) :
    rightDoubleCosetEntourage K H V ∈ diagEntourages (DoubleCosetSpace K H) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨z, w⟩ hzw
    have heq : z = w := hzw
    rw [← heq]
    obtain ⟨x, rfl⟩ := doubleCosetMk_surjective K H z
    rw [mem_rightDoubleCosetEntourage_mk_iff]
    exact ⟨1 * 1 * 1 * x, ⟨1 * 1 * 1, ⟨1 * 1, ⟨1, K.one_mem, 1, hV.2.1, rfl⟩, 1, K.one_mem, rfl⟩,
      x, rfl, rfl⟩, 1, H.one_mem, by simp⟩
  · ext ⟨z₁, z₂⟩
    obtain ⟨x, rfl⟩ := doubleCosetMk_surjective K H z₁
    obtain ⟨y, rfl⟩ := doubleCosetMk_surjective K H z₂
    simp only [mem_relInv, mem_rightDoubleCosetEntourage_mk_iff]
    suffices ∀ {a b : G}, b ∈ (K : Set G) * V * (K : Set G) * {a} * (H : Set G) →
        a ∈ (K : Set G) * V * (K : Set G) * {b} * (H : Set G) from ⟨this, this⟩
    intro a b ⟨_, ⟨_, ⟨_, ⟨k₁, hk₁, v, hv, rfl⟩, k₂, hk₂, rfl⟩, u, hu, rfl⟩, h, hh, hbeq⟩
    rw [Set.mem_singleton_iff.mp hu] at hbeq
    refine ⟨k₂⁻¹ * v⁻¹ * k₁⁻¹ * b, ⟨k₂⁻¹ * v⁻¹ * k₁⁻¹,
      ⟨k₂⁻¹ * v⁻¹, ⟨k₂⁻¹, K.inv_mem hk₂, v⁻¹, inv_mem_of_mem_openSymmNhdsOne hV hv, rfl⟩,
        k₁⁻¹, K.inv_mem hk₁, rfl⟩, b, rfl, rfl⟩, h⁻¹, H.inv_mem hh, ?_⟩
    rw [← hbeq]; simp [mul_assoc]

/-- Whenever $V \in \mathscr{N}_s(e)$, the left entourage $E_V^l$ is a symmetric diagonal
entourage on $K \backslash G / H$. -/
theorem leftDoubleCosetEntourage_mem_diagEntourages [TopologicalSpace G] (K H : Subgroup G)
    {V : Set G} (hV : V ∈ openSymmNhdsOne G) :
    leftDoubleCosetEntourage K H V ∈ diagEntourages (DoubleCosetSpace K H) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨z, w⟩ hzw
    have heq : z = w := hzw
    rw [← heq]
    obtain ⟨x, rfl⟩ := doubleCosetMk_surjective K H z
    rw [mem_leftDoubleCosetEntourage_mk_iff]
    exact ⟨1 * x * 1 * 1, ⟨1 * x * 1, ⟨1 * x, ⟨1, K.one_mem, x, rfl, rfl⟩, 1, H.one_mem, rfl⟩,
      1, hV.2.1, rfl⟩, 1, H.one_mem, by simp⟩
  · ext ⟨z₁, z₂⟩
    obtain ⟨x, rfl⟩ := doubleCosetMk_surjective K H z₁
    obtain ⟨y, rfl⟩ := doubleCosetMk_surjective K H z₂
    simp only [mem_relInv, mem_leftDoubleCosetEntourage_mk_iff]
    suffices ∀ {a b : G}, b ∈ (K : Set G) * {a} * (H : Set G) * V * (H : Set G) →
        a ∈ (K : Set G) * {b} * (H : Set G) * V * (H : Set G) from ⟨this, this⟩
    intro a b ⟨_, ⟨_, ⟨_, ⟨k, hk, u, hu, rfl⟩, h₁, hh₁, rfl⟩, v, hv, rfl⟩, h₂, hh₂, hbeq⟩
    rw [Set.mem_singleton_iff.mp hu] at hbeq
    refine ⟨k⁻¹ * b * h₂⁻¹ * v⁻¹, ⟨k⁻¹ * b * h₂⁻¹,
      ⟨k⁻¹ * b, ⟨k⁻¹, K.inv_mem hk, b, rfl, rfl⟩, h₂⁻¹, H.inv_mem hh₂, rfl⟩,
      v⁻¹, inv_mem_of_mem_openSymmNhdsOne hV hv, rfl⟩, h₁⁻¹, H.inv_mem hh₁, ?_⟩
    rw [← hbeq]; simp [mul_assoc]

lemma rightDoubleCosetBase_subset_diagEntourages [TopologicalSpace G] (K H : Subgroup G) :
    rightDoubleCosetBase K H ⊆ diagEntourages (DoubleCosetSpace K H) :=
  fun _ ⟨_, hV, hE⟩ ↦ hE ▸ rightDoubleCosetEntourage_mem_diagEntourages K H hV

lemma leftDoubleCosetBase_subset_diagEntourages [TopologicalSpace G] (K H : Subgroup G) :
    leftDoubleCosetBase K H ⊆ diagEntourages (DoubleCosetSpace K H) :=
  fun _ ⟨_, hV, hE⟩ ↦ hE ▸ leftDoubleCosetEntourage_mem_diagEntourages K H hV

lemma rightDoubleCosetBase_nonempty [TopologicalSpace G] (K H : Subgroup G) :
    (rightDoubleCosetBase K H).Nonempty :=
  ⟨rightDoubleCosetEntourage K H Set.univ, Set.univ, univ_mem_openSymmNhdsOne, rfl⟩

lemma leftDoubleCosetBase_nonempty [TopologicalSpace G] (K H : Subgroup G) :
    (leftDoubleCosetBase K H).Nonempty :=
  ⟨leftDoubleCosetEntourage K H Set.univ, Set.univ, univ_mem_openSymmNhdsOne, rfl⟩

end DoubleCosetEntourages

end CosetSpaces

end Papers.arxiv_2311_08814
