module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: YR. Bai, S. Migorski, VT. Nguyen, JW. Peng,
   "Existence of solution to a new class of coupled variational-hemivariational inequalities",
   arXiv:2309.04597 (v1), https://arxiv.org/abs/2309.04597. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.ClarkeCalculus
public import PaperLib.Topology.FixedPoint.FanGlicksberg
public import Mathlib.Analysis.Normed.Module.WeakDual
public import TauCeti.Analysis.Convex.FenchelMoreau
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
public import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian

import TauCeti.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.LocallyConvex.Mazur

/-!
# Mathematical Background and Decoupled Variational-Hemivariational Engine

This module formalizes the preliminary nonlinear and nonsmooth analysis framework in Lean with
standard axioms for the coupled variational-hemivariational inequality system of Bai, Migórski,
Nguyen, and Peng (`arXiv:2309.04597v1`), together with the existence, boundedness, closedness,
convexity, and Minty characterization engine for a single decoupled variational-hemivariational
inequality.

## Main declarations

* **Multivalued upper semicontinuity and closed graphs**:
  `multivaluedGraph`, `IsMultivaluedClosedAt`, `IsMultivaluedSeqClosed`,
  `isClosed_multivaluedGraph_iff`, `IsSeqWeaklyWeaklyClosed`, `IsMultivaluedUSCOn`,
  `lowerInverse`, `upperInverse`, `lowerInverseOn`, `upperInverseOn`, `usc_tfae`,
  `upperHemicontinuous_iff_isClosed_lowerInverse`, `upperHemicontinuous_iff_isOpen_upperInverse`,
  `upperHemicontinuousOn_iff_isClosed_subspace_lowerInverse`,
  `upperHemicontinuousOn_iff_isClosed_lowerInverseOn`.
* **Convex potentials and generalized monotonicity**:
  `effectiveDom`, `IsPsiPseudomonotone`, `IsStablePsiPseudomonotone`, `ereal_shift_nonneg_iff`,
  `isStablePsiPseudomonotone_of_monotone`, `exists_norm_affine_minorant_of_convex_lsc`.
* **Clarke directional derivatives and generalized gradients**:
  `clarkeDirDeriv_posHom`, `clarkeDirDeriv_subadd`, `nonempty_clarkeSubdiff_of_locallyLipschitz`,
  `norm_le_of_mem_clarkeSubdiff`, `isCompact_weakDual_clarkeSubdiff`,
  `exists_mem_clarkeSubdiff_eq`, `upperSemicontinuous_clarkeDirDeriv`,
  `mem_clarkeSubdiff_of_tendsto_weakDual`, `mem_clarkeSubdiff_of_tendsto_weakSpace`.
* **Multivalued Tychonoff fixed-point principle and Eberlein–Šmulian weak criteria**:
  `tychonoff_multivalued_fixedPoint`, `isCompact_toWeakSpace_of_isBounded_of_isWeakSeqClosed`,
  `isClosed_toWeakSpace_of_isBounded_of_isWeakSeqClosed`,
  `upperHemicontinuousOn_weakSpace_of_seq_closed_graph`,
  `isSeqWeaklyWeaklyClosed_on_of_upperHemicontinuousOn`.
* **Decoupled variational-hemivariational inequality engine**:
  `decoupledVHISolutionSet`, `mem_decoupledVHISolutionSet_iff_minty`,
  `mem_decoupledVHISolutionSet_iff_linearized_minty`,
  `decoupled_vhi_nonempty_bounded_closed_convex`.

## Source correspondence

* `main.tex`, Section 2 (`\label{Section2}`, lines 227–346):
  Definition 2.1, sequential weak-weak closedness (line 257),
  Proposition 2.1, Definition 2.2 ($\psi$-pseudomonotonicity and stable
  $\psi$-pseudomonotonicity), Definition 2.3, Proposition 2.2,
  and Theorem 1.
* `main.tex`, Section 3, Steps 1–2 and 4–5 of
  Theorem 2: affine minorants of proper convex lower semicontinuous
  potentials, single decoupled variational-hemivariational inequality existence/Minty/convexity
  engine, and Eberlein–Šmulian sequential-to-topological weak compactness and closed-graph lemmas.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function Metric Set Topology
open scoped NNReal Pointwise

namespace Papers.arxiv_2309_04597

/-! ### 1. Multivalued upper semicontinuity, closed graphs, and inverse-image criteria -/

section MultivaluedSetDefs

/-- The graph $\mathrm{Gr}(G) := \{(y, z) \in Y \times Z \mid z \in G(y)\}$ of a multivalued map
$G : Y \to \mathcal{P}(Z)$. -/
def multivaluedGraph {Y Z : Type*} (G : Y → Set Z) : Set (Y × Z) :=
  {p : Y × Z | p.2 ∈ G p.1}

/-- Definitional unfolding of `multivaluedGraph`. -/
theorem multivaluedGraph_def {Y Z : Type*} (G : Y → Set Z) :
    multivaluedGraph G = {p : Y × Z | p.2 ∈ G p.1} := rfl

/-- Membership characterization for `multivaluedGraph`. -/
@[simp, grind =]
theorem mem_multivaluedGraph_iff {Y Z : Type*} {G : Y → Set Z} {p : Y × Z} :
    p ∈ multivaluedGraph G ↔ p.2 ∈ G p.1 := Iff.rfl

/-- The lower inverse $F^-(C) := \{x \in X \mid F(x) \cap C \ne \emptyset\}$ of a subset
$C \subseteq Y$ under a multivalued map $F : X \to \mathcal{P}(Y)$. -/
def lowerInverse {X Y : Type*} (F : X → Set Y) (C : Set Y) : Set X :=
  {x : X | (F x ∩ C).Nonempty}

/-- Definitional unfolding of `lowerInverse`. -/
theorem lowerInverse_def {X Y : Type*} (F : X → Set Y) (C : Set Y) :
    lowerInverse F C = {x : X | (F x ∩ C).Nonempty} := rfl

/-- Membership characterization for `lowerInverse`. -/
@[simp, grind =]
theorem mem_lowerInverse_iff {X Y : Type*} {F : X → Set Y} {C : Set Y} {x : X} :
    x ∈ lowerInverse F C ↔ (F x ∩ C).Nonempty := Iff.rfl

/-- The upper inverse $F^+(O) := \{x \in X \mid F(x) \subseteq O\}$ of a subset $O \subseteq Y$
under a multivalued map $F : X \to \mathcal{P}(Y)$. -/
def upperInverse {X Y : Type*} (F : X → Set Y) (O : Set Y) : Set X :=
  {x : X | F x ⊆ O}

/-- Definitional unfolding of `upperInverse`. -/
theorem upperInverse_def {X Y : Type*} (F : X → Set Y) (O : Set Y) :
    upperInverse F O = {x : X | F x ⊆ O} := rfl

/-- Membership characterization for `upperInverse`. -/
@[simp, grind =]
theorem mem_upperInverse_iff {X Y : Type*} {F : X → Set Y} {O : Set Y} {x : X} :
    x ∈ upperInverse F O ↔ F x ⊆ O := Iff.rfl

/-- Complement duality `(upperInverse F O)ᶜ = lowerInverse F Oᶜ`. -/
@[simp]
theorem compl_upperInverse {X Y : Type*} (F : X → Set Y) (O : Set Y) :
    (upperInverse F O)ᶜ = lowerInverse F Oᶜ := by
  ext x; simp [upperInverse, lowerInverse, Set.not_subset, Set.Nonempty]

/-- Complement duality `(lowerInverse F C)ᶜ = upperInverse F Cᶜ`. -/
@[simp]
theorem compl_lowerInverse {X Y : Type*} (F : X → Set Y) (C : Set Y) :
    (lowerInverse F C)ᶜ = upperInverse F Cᶜ := by
  ext x; exact ⟨fun h y hy hyC ↦ h ⟨y, hy, hyC⟩, fun h ⟨y, hy, hyC⟩ ↦ h hy hyC⟩

/-- Domain-restricted lower inverse $F^-|_D(C) := \{x \in D \mid F(x) \cap C \ne \emptyset\}$. -/
def lowerInverseOn {X Y : Type*} (D : Set X) (F : X → Set Y) (C : Set Y) : Set X :=
  {x ∈ D | (F x ∩ C).Nonempty}

/-- Definitional unfolding of `lowerInverseOn`. -/
theorem lowerInverseOn_def {X Y : Type*} (D : Set X) (F : X → Set Y) (C : Set Y) :
    lowerInverseOn D F C = {x ∈ D | (F x ∩ C).Nonempty} := rfl

/-- Membership characterization for `lowerInverseOn`. -/
@[simp, grind =]
theorem mem_lowerInverseOn_iff {X Y : Type*} {D : Set X} {F : X → Set Y} {C : Set Y} {x : X} :
    x ∈ lowerInverseOn D F C ↔ x ∈ D ∧ (F x ∩ C).Nonempty := Iff.rfl

/-- Domain-restricted upper inverse $F^+|_D(O) := \{x \in D \mid F(x) \subseteq O\}$. -/
def upperInverseOn {X Y : Type*} (D : Set X) (F : X → Set Y) (O : Set Y) : Set X :=
  {x ∈ D | F x ⊆ O}

/-- Definitional unfolding of `upperInverseOn`. -/
theorem upperInverseOn_def {X Y : Type*} (D : Set X) (F : X → Set Y) (O : Set Y) :
    upperInverseOn D F O = {x ∈ D | F x ⊆ O} := rfl

/-- Membership characterization for `upperInverseOn`. -/
@[simp, grind =]
theorem mem_upperInverseOn_iff {X Y : Type*} {D : Set X} {F : X → Set Y} {O : Set Y} {x : X} :
    x ∈ upperInverseOn D F O ↔ x ∈ D ∧ F x ⊆ O := Iff.rfl

end MultivaluedSetDefs

section MultivaluedUSC

/-- Sequential closedness of a multivalued map $G : Y \to \mathcal{P}(Z)$ at $y \in Y$: whenever
$z_n \in G(y_n)$ for all $n$ and $(y_n, z_n) \to (y, z)$ in $Y \times Z$, one has $z \in G(y)$. -/
def IsMultivaluedClosedAt {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (G : Y → Set Z) (y : Y) : Prop :=
  ∀ (u : ℕ → Y) (v : ℕ → Z) (z : Z),
    (∀ n, v n ∈ G (u n)) → Tendsto (fun n ↦ (u n, v n)) atTop (𝓝 (y, z)) → z ∈ G y

/-- Definitional unfolding of `IsMultivaluedClosedAt`. -/
theorem isMultivaluedClosedAt_def {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (G : Y → Set Z) (y : Y) :
    IsMultivaluedClosedAt G y ↔
      ∀ (u : ℕ → Y) (v : ℕ → Z) (z : Z),
        (∀ n, v n ∈ G (u n)) → Tendsto (fun n ↦ (u n, v n)) atTop (𝓝 (y, z)) → z ∈ G y :=
  Iff.rfl

/-- Global sequential graph closedness of a multivalued map $G : Y \to \mathcal{P}(Z)$. -/
def IsMultivaluedSeqClosed {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (G : Y → Set Z) : Prop :=
  ∀ y : Y, IsMultivaluedClosedAt G y

/-- Definitional unfolding of `IsMultivaluedSeqClosed`. -/
theorem isMultivaluedSeqClosed_def {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (G : Y → Set Z) :
    IsMultivaluedSeqClosed G ↔ ∀ y : Y, IsMultivaluedClosedAt G y := Iff.rfl

/-- Uncurried sequential characterization of `IsMultivaluedSeqClosed`. -/
@[simp, grind =]
theorem isMultivaluedSeqClosed_iff {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {G : Y → Set Z} :
    IsMultivaluedSeqClosed G ↔ IsSeqClosed (multivaluedGraph G) :=
  ⟨fun h pseq p hp hlim ↦ h p.1 (fun n ↦ (pseq n).1) (fun n ↦ (pseq n).2) p.2 hp hlim,
    fun h _ _ _ _ huv hlim ↦ h huv hlim⟩

/-- In first-countable product spaces, topological closedness of `multivaluedGraph G` agrees with
`IsMultivaluedSeqClosed G`. -/
theorem isClosed_multivaluedGraph_iff {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [FirstCountableTopology Y] [FirstCountableTopology Z] {G : Y → Set Z} :
    IsClosed (multivaluedGraph G) ↔ IsMultivaluedSeqClosed G := by
  rw [← isSeqClosed_iff_isClosed, isMultivaluedSeqClosed_iff]

/-- Sequential weak-weak graph closedness of a multivalued map $F : X_1 \to \mathcal{P}(X_2)$
between real seminormed spaces: whenever $y_n \in F(x_n)$, $x_n \rightharpoonup x_0$, and
$y_n \rightharpoonup y_0$, one has $y_0 \in F(x_0)$. -/
def IsSeqWeaklyWeaklyClosed {X₁ X₂ : Type*}
    [SeminormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [SeminormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    (F : X₁ → Set X₂) : Prop :=
  ∀ (x : ℕ → X₁) (y : ℕ → X₂) (x₀ : X₁) (y₀ : X₂),
    (∀ n, y n ∈ F (x n)) →
    Tendsto (toWeakSpace ℝ X₁ ∘ x) atTop (𝓝 (toWeakSpace ℝ X₁ x₀)) →
    Tendsto (toWeakSpace ℝ X₂ ∘ y) atTop (𝓝 (toWeakSpace ℝ X₂ y₀)) →
    y₀ ∈ F x₀

/-- Definitional unfolding of `IsSeqWeaklyWeaklyClosed`. -/
theorem isSeqWeaklyWeaklyClosed_def {X₁ X₂ : Type*}
    [SeminormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [SeminormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    (F : X₁ → Set X₂) :
    IsSeqWeaklyWeaklyClosed F ↔
      ∀ (x : ℕ → X₁) (y : ℕ → X₂) (x₀ : X₁) (y₀ : X₂),
        (∀ n, y n ∈ F (x n)) →
        Tendsto (toWeakSpace ℝ X₁ ∘ x) atTop (𝓝 (toWeakSpace ℝ X₁ x₀)) →
        Tendsto (toWeakSpace ℝ X₂ ∘ y) atTop (𝓝 (toWeakSpace ℝ X₂ y₀)) →
        y₀ ∈ F x₀ :=
  Iff.rfl

/-- Equivalence between `IsSeqWeaklyWeaklyClosed` and `IsMultivaluedSeqClosed` of the conjugated
correspondence between weak spaces. -/
theorem isSeqWeaklyWeaklyClosed_iff_weakSpace {X₁ X₂ : Type*}
    [SeminormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [SeminormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    {F : X₁ → Set X₂} :
    IsSeqWeaklyWeaklyClosed F ↔
      IsMultivaluedSeqClosed
        (fun w : WeakSpace ℝ X₁ ↦ toWeakSpace ℝ X₂ '' F ((toWeakSpace ℝ X₁).symm w)) := by
  refine ⟨fun h w₀ u v z₀ huv hlim ↦ ?_, fun h x y x₀ y₀ hxy hx hy ↦ ?_⟩
  · have hu : Tendsto (toWeakSpace ℝ X₁ ∘ fun n ↦ (toWeakSpace ℝ X₁).symm (u n)) atTop
        (𝓝 (toWeakSpace ℝ X₁ ((toWeakSpace ℝ X₁).symm w₀))) := by
      simpa [Function.comp_def] using (continuous_fst.tendsto (w₀, z₀)).comp hlim
    have hv : Tendsto (toWeakSpace ℝ X₂ ∘ fun n ↦ (toWeakSpace ℝ X₂).symm (v n)) atTop
        (𝓝 (toWeakSpace ℝ X₂ ((toWeakSpace ℝ X₂).symm z₀))) := by
      simpa [Function.comp_def] using (continuous_snd.tendsto (w₀, z₀)).comp hlim
    have hmem : ∀ n, (toWeakSpace ℝ X₂).symm (v n) ∈ F ((toWeakSpace ℝ X₁).symm (u n)) := by
      intro n
      rcases huv n with ⟨y, hy, hy_eq⟩
      simpa [← hy_eq] using hy
    exact ⟨(toWeakSpace ℝ X₂).symm z₀, h _ _ _ _ hmem hu hv, by simp⟩
  · have hmem : ∀ n, toWeakSpace ℝ X₂ (y n) ∈
        toWeakSpace ℝ X₂ '' F ((toWeakSpace ℝ X₁).symm (toWeakSpace ℝ X₁ (x n))) :=
      fun n ↦ ⟨y n, by simpa using hxy n, rfl⟩
    have hres := h (toWeakSpace ℝ X₁ x₀) (toWeakSpace ℝ X₁ ∘ x) (toWeakSpace ℝ X₂ ∘ y)
      (toWeakSpace ℝ X₂ y₀) hmem (hx.prodMk_nhds hy)
    rcases hres with ⟨z, hz, hz_eq⟩
    rwa [(toWeakSpace ℝ X₂).injective hz_eq] at hz

/-- Upper semicontinuity of a multivalued map $G : X \to \mathcal{P}(Y)$ in a domain $D \subseteq
X$: for each $y \in D$ and open $O \supseteq G(y)$, there exists an ambient neighborhood
$N \in \mathcal{N}(y)$ satisfying $\bigcup_{z \in N} G(z) \subseteq O$. -/
def IsMultivaluedUSCOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (D : Set X) (G : X → Set Y) : Prop :=
  ∀ y ∈ D, UpperHemicontinuousAt G y

/-- Definitional unfolding of `IsMultivaluedUSCOn`. -/
theorem isMultivaluedUSCOn_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (D : Set X) (G : X → Set Y) :
    IsMultivaluedUSCOn D G ↔ ∀ y ∈ D, UpperHemicontinuousAt G y := Iff.rfl

/-- Pointwise neighborhood characterization matching the multivalued upper semicontinuity
definition: $F$ is upper hemicontinuous at $x$ iff for every open $O \supseteq F(x)$ there is
$N \in \mathcal{N}(x)$ with $\bigcup_{z \in N} F(z) \subseteq O$. -/
theorem upperHemicontinuousAt_iff_exists_nhds_iUnion {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {F : X → Set Y} {x : X} :
    UpperHemicontinuousAt F x ↔
      ∀ O : Set Y, IsOpen O → F x ⊆ O → ∃ N ∈ 𝓝 x, (⋃ z ∈ N, F z) ⊆ O := by
  rw [upperHemicontinuousAt_iff_forall_isOpen]
  refine ⟨fun h O hO hFO ↦ ⟨{z | F z ⊆ O}, h O hO hFO, by simp⟩, fun h O hO hFO ↦ ?_⟩
  rcases h O hO hFO with ⟨N, hN, hsub⟩
  exact Filter.mem_of_superset hN fun z hz ↦ (Set.subset_biUnion_of_mem hz).trans hsub

/-- Characterization of `IsMultivaluedUSCOn D G` by ambient neighborhoods and containment in
`UpperHemicontinuousOn G D`. -/
theorem isMultivaluedUSCOn_iff_exists_nhds_iUnion {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {D : Set X} {G : X → Set Y} :
    IsMultivaluedUSCOn D G ↔
      ∀ y ∈ D, ∀ O : Set Y, IsOpen O → G y ⊆ O → ∃ N ∈ 𝓝 y, (⋃ z ∈ N, G z) ⊆ O :=
  forall₂_congr fun _ _ ↦ upperHemicontinuousAt_iff_exists_nhds_iUnion

/-- Upper hemicontinuity is equivalent to openness of `upperInverse F O` for every open `O`. -/
theorem upperHemicontinuous_iff_isOpen_upperInverse {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {F : X → Set Y} :
    UpperHemicontinuous F ↔ ∀ O : Set Y, IsOpen O → IsOpen (upperInverse F O) :=
  upperHemicontinuous_iff_isOpen_preimage_Iic

/-- Upper hemicontinuity is equivalent to closedness of `lowerInverse F C` for every closed `C`. -/
theorem upperHemicontinuous_iff_isClosed_lowerInverse {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {F : X → Set Y} :
    UpperHemicontinuous F ↔ ∀ C : Set Y, IsClosed C → IsClosed (lowerInverse F C) := by
  rw [upperHemicontinuous_iff_isClosed_compl_preimage_Iic_compl]
  refine forall₂_congr fun C _ ↦ ?_
  have heq : (F ⁻¹' Iic Cᶜ)ᶜ = lowerInverse F C := by
    ext x; simp [lowerInverse, Iic, Set.not_subset, Set.Nonempty]
  rw [heq]

/-- Three-way equivalence between upper hemicontinuity, closedness of lower inverses of closed
sets, and openness of upper inverses of open sets. -/
theorem usc_tfae {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (F : X → Set Y) :
    List.TFAE
      [UpperHemicontinuous F,
       ∀ C : Set Y, IsClosed C → IsClosed (lowerInverse F C),
       ∀ O : Set Y, IsOpen O → IsOpen (upperInverse F O)] := by
  tfae_have 1 ↔ 2 := upperHemicontinuous_iff_isClosed_lowerInverse
  tfae_have 1 ↔ 3 := upperHemicontinuous_iff_isOpen_upperInverse
  tfae_finish

/-- Relative closed-set characterization of `UpperHemicontinuousOn` on a subset $D \subseteq X$:
$F$ is upper hemicontinuous on $D$ iff for every closed $M \subseteq Y$, `lowerInverseOn D F M` is
relatively closed in $D$. -/
theorem upperHemicontinuousOn_iff_isClosed_subspace_lowerInverse {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {D : Set X} {F : X → Set Y} :
    UpperHemicontinuousOn F D ↔
      ∀ M : Set Y, IsClosed M → ∃ K : Set X, IsClosed K ∧ lowerInverseOn D F M = D ∩ K := by
  rw [← upperHemicontinuousOn_iff_restrict, upperHemicontinuous_iff_isClosed_lowerInverse]
  refine forall₂_congr fun M _ ↦ ⟨fun h ↦ ?_, fun ⟨K, hK, hEq⟩ ↦ ?_⟩
  · rcases isClosed_induced_iff.mp h with ⟨K, hK, hpre⟩
    refine ⟨K, hK, ?_⟩
    ext x
    refine ⟨fun ⟨hxD, hne⟩ ↦ ⟨hxD, ?_⟩, fun ⟨hxD, hxK⟩ ↦ ⟨hxD, ?_⟩⟩
    · have hmem : (⟨x, hxD⟩ : D) ∈ lowerInverse (D.domRestrict F) M := hne
      rwa [← hpre] at hmem
    · have hmem : (⟨x, hxD⟩ : D) ∈ Subtype.val ⁻¹' K := hxK
      rwa [hpre] at hmem
  · rw [isClosed_induced_iff]
    refine ⟨K, hK, ?_⟩
    ext ⟨x, hxD⟩
    have hx := Set.ext_iff.mp hEq x
    simpa [lowerInverse, lowerInverseOn, hxD] using hx.symm

/-- On a closed domain $D \subseteq X$, `UpperHemicontinuousOn F D` holds iff `lowerInverseOn D F M`
is closed in $X$ for every closed $M \subseteq Y$. -/
theorem upperHemicontinuousOn_iff_isClosed_lowerInverseOn {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {D : Set X} {F : X → Set Y} (hD : IsClosed D) :
    UpperHemicontinuousOn F D ↔ ∀ M : Set Y, IsClosed M → IsClosed (lowerInverseOn D F M) := by
  rw [upperHemicontinuousOn_iff_isClosed_subspace_lowerInverse]
  refine forall₂_congr fun M _ ↦ ⟨fun ⟨K, hK, hEq⟩ ↦ hEq ▸ hD.inter hK, fun h ↦ ⟨_, h, ?_⟩⟩
  ext x
  exact ⟨fun hx ↦ ⟨hx.1, hx⟩, fun hx ↦ hx.2⟩

end MultivaluedUSC

/-! ### 2. Proper convex lower semicontinuous potentials and $\psi$-pseudomonotonicity -/

section EffectiveDomAndEReal

/-- The effective domain $\mathrm{dom}(\psi) := \{u \in V \mid \psi(u) < +\infty\}$ of an
extended-real functional $\psi : V \to \overline{\mathbb{R}}$. -/
def effectiveDom {V : Type*} (ψ : V → EReal) : Set V :=
  {u : V | ψ u < ⊤}

/-- Definitional unfolding of `effectiveDom`. -/
theorem effectiveDom_def {V : Type*} (ψ : V → EReal) :
    effectiveDom ψ = {u : V | ψ u < ⊤} := rfl

/-- Membership characterization for `effectiveDom`. -/
@[simp, grind =]
theorem mem_effectiveDom_iff {V : Type*} {ψ : V → EReal} {u : V} :
    u ∈ effectiveDom ψ ↔ ψ u < ⊤ := Iff.rfl

/-- Equivalent non-top characterization of `effectiveDom`. -/
theorem mem_effectiveDom_iff_ne_top {V : Type*} {ψ : V → EReal} {u : V} :
    u ∈ effectiveDom ψ ↔ ψ u ≠ ⊤ := by
  rw [mem_effectiveDom_iff, lt_top_iff_ne_top]

/-- Shifting equivalence in $\overline{\mathbb{R}}$ when $\psi$ never takes $\perp$. -/
theorem ereal_le_add_sub_iff {V : Type*} {ψ : V → EReal} (hψ_bot : ∀ x, ψ x ≠ ⊥)
    (a b : ℝ) (u v : V) :
    (b : EReal) ≤ (a : EReal) + ψ v - ψ u ↔
      (0 : EReal) ≤ ((a - b : ℝ) : EReal) + ψ v - ψ u := by
  have hbu := hψ_bot u
  have hbv := hψ_bot v
  generalize ψ u = eu at hbu
  generalize ψ v = ev at hbv
  induction eu with
  | bot => exact absurd rfl hbu
  | top =>
    induction ev with
    | bot => exact absurd rfl hbv
    | top => simp
    | coe rv => simp [← EReal.coe_add]
  | coe ru =>
    induction ev with
    | bot => exact absurd rfl hbv
    | top =>
      have h1 : (a : EReal) + ⊤ - (ru : EReal) = ⊤ := by
        rw [EReal.coe_add_top, EReal.top_sub_coe]
      have h2 : ((a - b : ℝ) : EReal) + ⊤ - (ru : EReal) = ⊤ := by
        rw [EReal.coe_add_top, EReal.top_sub_coe]
      rw [h1, h2]
      simp
    | coe rv =>
      rw [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_sub,
        ← EReal.coe_zero, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      constructor <;> intro h <;> linarith

/-- Sublevel rearrangement when $v \in \mathrm{dom}(\psi)$ and $\psi$ never takes $\perp$. -/
theorem ereal_le_add_sub_iff_le_coe {V : Type*} {ψ : V → EReal} (hψ_bot : ∀ x, ψ x ≠ ⊥)
    (a b : ℝ) {u v : V} (hv : v ∈ effectiveDom ψ) :
    (b : EReal) ≤ (a : EReal) + ψ v - ψ u ↔
      ψ u ≤ ((a - b + (ψ v).toReal : ℝ) : EReal) := by
  have hbu := hψ_bot u
  rw [← EReal.coe_toReal hv.ne (hψ_bot v), EReal.toReal_coe]
  generalize ψ u = eu at hbu
  induction eu with
  | bot => exact absurd rfl hbu
  | top => simp [← EReal.coe_add]
  | coe ru =>
    rw [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith

/-- Finite-value simplification of `(b : EReal) ≤ (a : EReal) + ψ v - ψ u`. -/
theorem ereal_le_add_sub_iff_real {V : Type*} {ψ : V → EReal} (hψ_bot : ∀ x, ψ x ≠ ⊥)
    (a b : ℝ) {u v : V} (hu : u ∈ effectiveDom ψ) (hv : v ∈ effectiveDom ψ) :
    (b : EReal) ≤ (a : EReal) + ψ v - ψ u ↔
      b ≤ a + (ψ v).toReal - (ψ u).toReal := by
  conv_lhs => rw [← EReal.coe_toReal hu.ne (hψ_bot u), ← EReal.coe_toReal hv.ne (hψ_bot v)]
  rw [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]

/-- Any $u$ satisfying `(b : EReal) ≤ (a : EReal) + ψ v₀ - ψ u` at a point $v_0 \in
\mathrm{dom}(\psi)$ automatically belongs to $\mathrm{dom}(\psi)$. -/
theorem mem_effectiveDom_of_ereal_le {V : Type*} {ψ : V → EReal} (hψ_bot : ∀ x, ψ x ≠ ⊥)
    {a b : ℝ} {u v₀ : V} (hv₀ : v₀ ∈ effectiveDom ψ)
    (hle : (b : EReal) ≤ (a : EReal) + ψ v₀ - ψ u) :
    u ∈ effectiveDom ψ :=
  ((ereal_le_add_sub_iff_le_coe hψ_bot a b hv₀).mp hle).trans_lt (EReal.coe_lt_top _)

end EffectiveDomAndEReal

section PsiPseudomonotone

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- Chord inequality for convex epigraphs: if $\psi : V \to \overline{\mathbb{R}}$ never takes the
value $\perp$, has convex real epigraph, and is finite at $u$ and $v$, then for $a, b \ge 0$ with
$a + b = 1$ one has $\psi(a u + b v) \le a\,\psi(u) + b\,\psi(v)$. -/
theorem ereal_convex_comb_le {ψ : V → EReal}
    (hψ_conv : Convex ℝ {p : V × ℝ | ψ p.1 ≤ p.2}) (hψ_bot : ∀ x, ψ x ≠ ⊥)
    {u v : V} (hu : u ∈ effectiveDom ψ) (hv : v ∈ effectiveDom ψ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ψ (a • u + b • v) ≤ ((a * (ψ u).toReal + b * (ψ v).toReal : ℝ) : EReal) := by
  have hu' : ψ u ≤ ((ψ u).toReal : EReal) := by rw [EReal.coe_toReal hu.ne (hψ_bot u)]
  have hv' : ψ v ≤ ((ψ v).toReal : EReal) := by rw [EReal.coe_toReal hv.ne (hψ_bot v)]
  simpa using hψ_conv (x := (u, (ψ u).toReal)) (y := (v, (ψ v).toReal)) hu' hv' ha hb hab

/-- Convexity of `effectiveDom ψ` when `ψ` has convex real epigraph and never takes `⊥`. -/
theorem convex_effectiveDom {ψ : V → EReal}
    (hψ_conv : Convex ℝ {p : V × ℝ | ψ p.1 ≤ p.2}) (hψ_bot : ∀ x, ψ x ≠ ⊥) :
    Convex ℝ (effectiveDom ψ) := fun _ hu _ hv _ _ ha hb hab ↦
  (ereal_convex_comb_le hψ_conv hψ_bot hu hv ha hb hab).trans_lt (EReal.coe_lt_top _)

/-- Norm-linear minorant of a proper convex lower semicontinuous functional: if
$\psi : V \to \overline{\mathbb{R}}$ has convex real epigraph, is lower semicontinuous, never takes
$\perp$, and is finite at some $u_0 \in V$, then there exist $\alpha_\psi, \beta_\psi \ge 0$ such
that $\psi(u) \ge -\alpha_\psi \|u\| - \beta_\psi$ for all $u \in V$. -/
theorem exists_norm_affine_minorant_of_convex_lsc {ψ : V → EReal}
    (hψ_conv : Convex ℝ {p : V × ℝ | ψ p.1 ≤ p.2})
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_bot : ∀ u, ψ u ≠ ⊥)
    (hdom : (effectiveDom ψ).Nonempty) :
    ∃ αψ βψ : ℝ, 0 ≤ αψ ∧ 0 ≤ βψ ∧
      ∀ u : V, ((-αψ * ‖u‖ - βψ : ℝ) : EReal) ≤ ψ u := by
  rcases hdom with ⟨u₀, hu₀⟩
  have hlt : (((ψ u₀).toReal - 1 : ℝ) : EReal) < ψ u₀ := by
    conv_rhs => rw [← EReal.coe_toReal hu₀.ne (hψ_bot u₀)]
    exact EReal.coe_lt_coe_iff.mpr (sub_one_lt _)
  obtain ⟨ℓ, c, hle, -⟩ := TauCeti.exists_affine_le_of_lt hψ_conv hψ_lsc hψ_bot hlt
  refine ⟨‖ℓ‖, |c|, norm_nonneg ℓ, abs_nonneg c,
    fun u ↦ (EReal.coe_le_coe_iff.mpr ?_).trans (hle u)⟩
  have habs : |ℓ u| ≤ ‖ℓ‖ * ‖u‖ := by simpa [Real.norm_eq_abs] using ℓ.le_opNorm u
  linarith [(abs_le.mp habs).1, neg_abs_le c]

/-- A multivalued operator $F : V \to \mathcal{P}(V^*)$ is $\psi$-pseudomonotone if whenever there
exists $u^* \in F(u)$ with $\langle u^*, v - u\rangle + \psi(v) - \psi(u) \ge 0$, every
$v^* \in F(v)$ satisfies $\langle v^*, v - u\rangle + \psi(v) - \psi(u) \ge 0$. -/
def IsPsiPseudomonotone (ψ : V → EReal) (F : V → Set (StrongDual ℝ V)) : Prop :=
  ∀ u v : V,
    (∃ uStar ∈ F u, (0 : EReal) ≤ (uStar (v - u) : EReal) + ψ v - ψ u) →
    ∀ vStar ∈ F v, (0 : EReal) ≤ (vStar (v - u) : EReal) + ψ v - ψ u

/-- Definitional unfolding of `IsPsiPseudomonotone`. -/
theorem isPsiPseudomonotone_def (ψ : V → EReal) (F : V → Set (StrongDual ℝ V)) :
    IsPsiPseudomonotone ψ F ↔
      ∀ u v : V,
        (∃ uStar ∈ F u, (0 : EReal) ≤ (uStar (v - u) : EReal) + ψ v - ψ u) →
        ∀ vStar ∈ F v, (0 : EReal) ≤ (vStar (v - u) : EReal) + ψ v - ψ u := Iff.rfl

/-- Stable $\psi$-pseudomonotonicity of $F : V \to \mathcal{P}(V^*)$ with respect to a subset
$W \subseteq V^*$: both $F$ and every translated operator $u \mapsto F(u) - w^*$ ($w^* \in W$) are
$\psi$-pseudomonotone. -/
def IsStablePsiPseudomonotone (ψ : V → EReal) (W : Set (StrongDual ℝ V))
    (F : V → Set (StrongDual ℝ V)) : Prop :=
  IsPsiPseudomonotone ψ F ∧ ∀ wStar ∈ W, IsPsiPseudomonotone ψ (fun u ↦ (· - wStar) '' F u)

/-- Definitional unfolding of `IsStablePsiPseudomonotone`. -/
theorem isStablePsiPseudomonotone_def (ψ : V → EReal) (W : Set (StrongDual ℝ V))
    (F : V → Set (StrongDual ℝ V)) :
    IsStablePsiPseudomonotone ψ W F ↔
      IsPsiPseudomonotone ψ F ∧ ∀ wStar ∈ W, IsPsiPseudomonotone ψ (fun u ↦ (· - wStar) '' F u) :=
  Iff.rfl

/-- Shifting equivalence for dual pairings in `IsStablePsiPseudomonotone`. -/
theorem ereal_shift_nonneg_iff {ψ : V → EReal} (hψ_bot : ∀ x, ψ x ≠ ⊥)
    (uStar h : StrongDual ℝ V) (u v : V) :
    (0 : EReal) ≤ ((uStar - h) (v - u) : EReal) + ψ v - ψ u ↔
      (h (v - u) : EReal) ≤ (uStar (v - u) : EReal) + ψ v - ψ u :=
  (ereal_le_add_sub_iff hψ_bot (uStar (v - u)) (h (v - u)) u v).symm

/-- Unpacked shifting rule for `IsStablePsiPseudomonotone`: if $w^* \in W$ and some
$u^* \in F(u)$ satisfies $\langle w^*, v - u\rangle \le \langle u^*, v - u\rangle + \psi(v) -
\psi(u)$, then every $v^* \in F(v)$ satisfies the same inequality. -/
theorem IsStablePsiPseudomonotone.forall_le_of_exists_le {ψ : V → EReal}
    {W : Set (StrongDual ℝ V)} {F : V → Set (StrongDual ℝ V)}
    (hF : IsStablePsiPseudomonotone ψ W F) (hψ_bot : ∀ x, ψ x ≠ ⊥)
    {wStar : StrongDual ℝ V} (hw : wStar ∈ W) {u v : V}
    (hex : ∃ uStar ∈ F u, (wStar (v - u) : EReal) ≤ (uStar (v - u) : EReal) + ψ v - ψ u) :
    ∀ vStar ∈ F v, (wStar (v - u) : EReal) ≤ (vStar (v - u) : EReal) + ψ v - ψ u := by
  rcases hex with ⟨uStar, huStar, hle⟩
  intro vStar hvStar
  rw [← ereal_shift_nonneg_iff hψ_bot] at hle ⊢
  exact hF.2 wStar hw u v ⟨uStar - wStar, ⟨uStar, huStar, rfl⟩, hle⟩
    (vStar - wStar) ⟨vStar, hvStar, rfl⟩

/-- Every monotone multivalued operator $F : V \to \mathcal{P}(V^*)$ is stably
$\psi$-pseudomonotone with respect to every subset $W \subseteq V^*$ whenever $\psi$ never takes
the value $\perp$. -/
theorem isStablePsiPseudomonotone_of_monotone {ψ : V → EReal} (hψ_bot : ∀ x, ψ x ≠ ⊥)
    (W : Set (StrongDual ℝ V)) {F : V → Set (StrongDual ℝ V)}
    (hmono : ∀ u v : V, ∀ uStar ∈ F u, ∀ vStar ∈ F v, 0 ≤ (vStar - uStar) (v - u)) :
    IsStablePsiPseudomonotone ψ W F := by
  have hbase : ∀ wStar : StrongDual ℝ V,
      IsPsiPseudomonotone ψ (fun u ↦ (· - wStar) '' F u) := by
    intro wStar u v
    rintro ⟨_, ⟨uStar, huStar, rfl⟩, hle⟩ _ ⟨vStar, hvStar, rfl⟩
    rw [ereal_shift_nonneg_iff hψ_bot] at hle ⊢
    have hbu := hψ_bot u
    have hbv := hψ_bot v
    have hm : uStar (v - u) ≤ vStar (v - u) := by
      have h0 := hmono u v uStar huStar vStar hvStar
      rw [sub_apply] at h0; linarith
    generalize ψ u = eu at hbu hle
    generalize ψ v = ev at hbv hle
    induction eu with
    | bot => exact absurd rfl hbu
    | top =>
      rw [EReal.sub_top, le_bot_iff] at hle
      exact absurd hle (EReal.coe_ne_bot _)
    | coe ru =>
      induction ev with
      | bot => exact absurd rfl hbv
      | top =>
        rw [EReal.coe_add_top, EReal.top_sub_coe]
        exact le_top
      | coe rv =>
        rw [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle ⊢
        linarith
  refine ⟨?_, fun wStar _ ↦ hbase wStar⟩
  simpa using hbase 0

end PsiPseudomonotone

/-! ### 3. Locally Lipschitz Clarke directional derivatives and generalized gradients -/

section ClarkeProperties

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Positive homogeneity of the Clarke directional derivative $v \mapsto J^0(x; v)$ for globally
locally Lipschitz $J : X \to \mathbb{R}$ and $\lambda \ge 0$. -/
theorem clarkeDirDeriv_posHom {J : X → ℝ} (hJ : LocallyLipschitz J) (x v : X)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    TauCeti.clarkeDirDeriv J x (lam • v) = lam * TauCeti.clarkeDirDeriv J x v :=
  TauCeti.clarkeDirDeriv_smul_nonneg isOpen_univ hJ.locallyLipschitzOn (mem_univ x) v hlam

/-- Subadditivity of the Clarke directional derivative $v \mapsto J^0(x; v)$ for globally locally
Lipschitz $J : X \to \mathbb{R}$. -/
theorem clarkeDirDeriv_subadd {J : X → ℝ} (hJ : LocallyLipschitz J) (x v₁ v₂ : X) :
    TauCeti.clarkeDirDeriv J x (v₁ + v₂) ≤
      TauCeti.clarkeDirDeriv J x v₁ + TauCeti.clarkeDirDeriv J x v₂ :=
  TauCeti.clarkeDirDeriv_add_le isOpen_univ hJ.locallyLipschitzOn (mem_univ x) v₁ v₂

/-- Nonemptiness of the Clarke generalized subgradient $\partial J(x)$ for globally locally
Lipschitz $J : X \to \mathbb{R}$. -/
theorem nonempty_clarkeSubdiff_of_locallyLipschitz {J : X → ℝ} (hJ : LocallyLipschitz J)
    (x : X) :
    (TauCeti.clarkeSubdiff J x).Nonempty :=
  TauCeti.nonempty_clarkeSubdiff isOpen_univ hJ.locallyLipschitzOn (mem_univ x)

/-- Hahn–Banach directional attainment in $\partial J(x)$ for globally locally Lipschitz
$J : X \to \mathbb{R}$: for each $x, v \in X$ there exists $\xi \in \partial J(x)$ with
$\langle \xi, v\rangle = J^0(x; v)$. -/
theorem exists_mem_clarkeSubdiff_eq {J : X → ℝ} (hJ : LocallyLipschitz J) (x v : X) :
    ∃ ξ ∈ TauCeti.clarkeSubdiff J x, ξ v = TauCeti.clarkeDirDeriv J x v :=
  TauCeti.exists_mem_clarkeSubdiff_apply_eq isOpen_univ hJ.locallyLipschitzOn (mem_univ x) v

/-- Dual-norm bound $\|\xi\|_{X^*} \le K$ for $\xi \in \partial J(x)$ whenever $J$ is
$K$-Lipschitz on a neighborhood $U \in \mathcal{N}(x)$. -/
theorem norm_le_of_mem_clarkeSubdiff {K : ℝ≥0} {U : Set X} {J : X → ℝ} {x : X}
    (hU : U ∈ 𝓝 x) (hlip : LipschitzOnWith K J U) {ξ : StrongDual ℝ X}
    (hξ : ξ ∈ TauCeti.clarkeSubdiff J x) :
    ‖ξ‖ ≤ K :=
  TauCeti.norm_le_of_mem_clarkeSubdiff_of_lipschitzOnWith hU hlip hξ

/-- Joint upper semicontinuity of $(x, v) \mapsto J^0(x; v)$ on $X \times X$ for globally locally
Lipschitz $J : X \to \mathbb{R}$. -/
theorem upperSemicontinuous_clarkeDirDeriv {J : X → ℝ} (hJ : LocallyLipschitz J) :
    UpperSemicontinuous (fun p : X × X ↦ TauCeti.clarkeDirDeriv J p.1 p.2) :=
  fun p ↦ TauCeti.upperSemicontinuousAt_clarkeDirDeriv isOpen_univ hJ.locallyLipschitzOn
    (mem_univ p.1) p.2

/-- Weak* closedness of the Clarke generalized subgradient $\partial J(x)$ in `WeakDual ℝ X`. -/
theorem isClosed_weakDual_clarkeSubdiff (J : X → ℝ) (x : X) :
    IsClosed (StrongDual.toWeakDual '' TauCeti.clarkeSubdiff J x) := by
  have heq : StrongDual.toWeakDual '' TauCeti.clarkeSubdiff J x =
      ⋂ v : X, {ξ : WeakDual ℝ X | ξ v ≤ TauCeti.clarkeDirDeriv J x v} := by
    ext ξ
    refine ⟨?_, fun h ↦ ⟨WeakDual.toStrongDual ξ, fun v ↦ Set.mem_iInter.mp h v, by simp⟩⟩
    rintro ⟨ζ, hζ, rfl⟩
    exact Set.mem_iInter.mpr fun v ↦ TauCeti.mem_clarkeSubdiff_iff.mp hζ v
  rw [heq]
  exact isClosed_iInter fun v ↦ isClosed_le (WeakDual.eval_continuous v) continuous_const

/-- Weak* compactness of $\partial J(x)$ in `WeakDual ℝ X` for globally locally Lipschitz
$J : X \to \mathbb{R}$ (Banach–Alaoglu combined with weak* closedness and dual-norm boundedness). -/
theorem isCompact_weakDual_clarkeSubdiff {J : X → ℝ} (hJ : LocallyLipschitz J) (x : X) :
    IsCompact (StrongDual.toWeakDual '' TauCeti.clarkeSubdiff J x) := by
  have hbd : IsBounded (StrongDual.toWeakDual '' TauCeti.clarkeSubdiff J x) := by
    rw [← WeakDual.isBounded_toWeakDual_preimage_iff_isBounded,
      Set.preimage_image_eq _ StrongDual.toWeakDual.injective]
    exact TauCeti.isBounded_clarkeSubdiff isOpen_univ hJ.locallyLipschitzOn (mem_univ x)
  exact WeakDual.isCompact_of_bounded_of_closed hbd (isClosed_weakDual_clarkeSubdiff J x)

/-- Norm-to-weak* sequential graph closedness of $\partial J$: if $J : X \to \mathbb{R}$ is locally
Lipschitz, $\xi_n \in \partial J(x_n)$, $x_n \to x_0$ in $X$, and $\xi_n \stackrel{w^*}{\to}
\xi_0$ in `WeakDual ℝ X`, then $\xi_0 \in \partial J(x_0)$. -/
theorem mem_clarkeSubdiff_of_tendsto_weakDual {J : X → ℝ} (hJ : LocallyLipschitz J)
    {x : ℕ → X} {ξ : ℕ → StrongDual ℝ X} {x₀ : X} {ξ₀ : StrongDual ℝ X}
    (hmem : ∀ n, ξ n ∈ TauCeti.clarkeSubdiff J (x n))
    (hx : Tendsto x atTop (𝓝 x₀))
    (hξ : Tendsto (fun n ↦ StrongDual.toWeakDual (ξ n)) atTop (𝓝 (StrongDual.toWeakDual ξ₀))) :
    ξ₀ ∈ TauCeti.clarkeSubdiff J x₀ := by
  rw [TauCeti.mem_clarkeSubdiff_iff]
  intro v
  by_contra hlt
  push Not at hlt
  set r : ℝ := (TauCeti.clarkeDirDeriv J x₀ v + ξ₀ v) / 2
  have hr₁ : TauCeti.clarkeDirDeriv J x₀ v < r := by dsimp [r]; linarith
  have hr₂ : r < ξ₀ v := by dsimp [r]; linarith
  have hev_usc : ∀ᶠ n in atTop, TauCeti.clarkeDirDeriv J (x n) v < r :=
    (hx.prodMk_nhds tendsto_const_nhds).eventually
      (TauCeti.eventually_clarkeDirDeriv_lt isOpen_univ hJ.locallyLipschitzOn (mem_univ x₀) hr₁)
  have hev_eval : ∀ᶠ n in atTop, r < ξ n v :=
    (((WeakDual.eval_continuous v).tendsto (StrongDual.toWeakDual ξ₀)).comp hξ).eventually
      (Ioi_mem_nhds hr₂)
  rcases (hev_usc.and hev_eval).exists with ⟨n, hn₁, hn₂⟩
  linarith [TauCeti.mem_clarkeSubdiff_iff.mp (hmem n) v]

/-- Norm-to-weak sequential graph closedness of $\partial J$ when `StrongDual ℝ X` carries its weak
topology `WeakSpace ℝ (StrongDual ℝ X)` (since weak convergence in $X^*$ implies weak* convergence
in $X^*$). -/
theorem mem_clarkeSubdiff_of_tendsto_weakSpace {J : X → ℝ} (hJ : LocallyLipschitz J)
    {x : ℕ → X} {ξ : ℕ → StrongDual ℝ X} {x₀ : X} {ξ₀ : StrongDual ℝ X}
    (hmem : ∀ n, ξ n ∈ TauCeti.clarkeSubdiff J (x n))
    (hx : Tendsto x atTop (𝓝 x₀))
    (hξ : Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ X) (ξ n)) atTop
      (𝓝 (toWeakSpace ℝ (StrongDual ℝ X) ξ₀))) :
    ξ₀ ∈ TauCeti.clarkeSubdiff J x₀ := by
  refine mem_clarkeSubdiff_of_tendsto_weakDual hJ hmem hx ?_
  have hcont : Continuous (fun w : WeakSpace ℝ (StrongDual ℝ X) ↦
      StrongDual.toWeakDual ((toWeakSpace ℝ (StrongDual ℝ X)).symm w)) :=
    WeakDual.continuous_of_continuous_eval fun v ↦
      WeakBilin.eval_continuous (topDualPairing ℝ (StrongDual ℝ X)).flip
        (NormedSpace.inclusionInDoubleDual ℝ X v)
  simpa [Function.comp_def] using
    (hcont.tendsto (toWeakSpace ℝ (StrongDual ℝ X) ξ₀)).comp hξ

end ClarkeProperties

/-! ### 4. Multivalued Tychonoff fixed-point principle and Eberlein–Šmulian weak criteria -/

section TychonoffAndEberleinSmulian

/-- **Eberlein–Šmulian weak compactness of bounded sequentially weakly closed sets**: in a
reflexive real normed space $F$, any norm-bounded subset $S \subseteq F$ that is sequentially
weakly closed has weakly compact (and hence weakly closed) image in `WeakSpace ℝ F`. -/
theorem isCompact_toWeakSpace_of_isBounded_of_isWeakSeqClosed
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hF : Surjective (NormedSpace.inclusionInDoubleDual ℝ F))
    {S : Set F} (hbd : IsBounded S)
    (hseq : ∀ (u : ℕ → F) (x : F),
      (∀ n, u n ∈ S) →
      Tendsto (fun n ↦ toWeakSpace ℝ F (u n)) atTop (𝓝 (toWeakSpace ℝ F x)) →
      x ∈ S) :
    IsCompact (toWeakSpace ℝ F '' S) := by
  rw [TauCeti.isCompact_toWeakSpace_iff_isSeqCompact]
  obtain ⟨R, hsub⟩ := Metric.isBounded_iff_subset_closedBall (0 : F) |>.mp hbd
  have hcptB : IsSeqCompact (toWeakSpace ℝ F '' closedBall (0 : F) R) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact (TauCeti.isCompact_toWeakSpace_closedBall hF 0 R)
  intro w hw
  choose u huS huw using hw
  obtain ⟨_, ⟨x₀, _, rfl⟩, σ, hσ, hlim⟩ :=
    hcptB (fun n ↦ huw n ▸ mem_image_of_mem (toWeakSpace ℝ F) (hsub (huS n)))
  have hlim' : Tendsto (fun k ↦ toWeakSpace ℝ F (u (σ k))) atTop (𝓝 (toWeakSpace ℝ F x₀)) :=
    hlim.congr fun k ↦ (huw (σ k)).symm
  exact ⟨toWeakSpace ℝ F x₀, mem_image_of_mem _ (hseq (u ∘ σ) x₀ (fun k ↦ huS (σ k)) hlim'),
    σ, hσ, hlim⟩

/-- Weak closedness corollary of `isCompact_toWeakSpace_of_isBounded_of_isWeakSeqClosed`. -/
theorem isClosed_toWeakSpace_of_isBounded_of_isWeakSeqClosed
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hF : Surjective (NormedSpace.inclusionInDoubleDual ℝ F))
    {S : Set F} (hbd : IsBounded S)
    (hseq : ∀ (u : ℕ → F) (x : F),
      (∀ n, u n ∈ S) →
      Tendsto (fun n ↦ toWeakSpace ℝ F (u n)) atTop (𝓝 (toWeakSpace ℝ F x)) →
      x ∈ S) :
    IsClosed (toWeakSpace ℝ F '' S) :=
  (isCompact_toWeakSpace_of_isBounded_of_isWeakSeqClosed hF hbd hseq).isClosed

/-- **Sequential weak-weak closed-graph criterion for weak-weak upper hemicontinuity**: if $K_1$
is a bounded, closed, convex subset of a reflexive real normed space $F_1$, and $S : F_1 \to
\mathcal{P}(F_2)$ (into a reflexive real normed space $F_2$) maps $K_1$ into a bounded set $B_2$
and has sequentially weakly-weakly closed graph over $K_1$, then $S$ is weakly-weakly upper
hemicontinuous on $K_1$. -/
theorem upperHemicontinuousOn_weakSpace_of_seq_closed_graph
    {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (hF₁ : Surjective (NormedSpace.inclusionInDoubleDual ℝ F₁))
    (hF₂ : Surjective (NormedSpace.inclusionInDoubleDual ℝ F₂))
    {K₁ : Set F₁} {B₂ : Set F₂} {S : F₁ → Set F₂}
    (hK₁_bd : IsBounded K₁) (hK₁_cl : IsClosed K₁) (hK₁_conv : Convex ℝ K₁)
    (hB₂_bd : IsBounded B₂) (hSB₂ : ∀ x ∈ K₁, S x ⊆ B₂)
    (hseq : ∀ (x : ℕ → F₁) (y : ℕ → F₂) (x₀ : F₁) (y₀ : F₂),
      (∀ n, x n ∈ K₁) → (∀ n, y n ∈ S (x n)) →
      Tendsto (toWeakSpace ℝ F₁ ∘ x) atTop (𝓝 (toWeakSpace ℝ F₁ x₀)) →
      Tendsto (toWeakSpace ℝ F₂ ∘ y) atTop (𝓝 (toWeakSpace ℝ F₂ y₀)) →
      y₀ ∈ S x₀) :
    UpperHemicontinuousOn
      (fun w : WeakSpace ℝ F₁ ↦ toWeakSpace ℝ F₂ '' S ((toWeakSpace ℝ F₁).symm w))
      (toWeakSpace ℝ F₁ '' K₁) := by
  have hK₁_wcpt : IsCompact (toWeakSpace ℝ F₁ '' K₁) :=
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hF₁ hK₁_cl hK₁_conv hK₁_bd
  rw [upperHemicontinuousOn_iff_isClosed_lowerInverseOn hK₁_wcpt.isClosed]
  intro M hM
  set L : Set F₁ := {x ∈ K₁ | (toWeakSpace ℝ F₂ '' S x ∩ M).Nonempty}
  have hLw : lowerInverseOn (toWeakSpace ℝ F₁ '' K₁)
      (fun w : WeakSpace ℝ F₁ ↦ toWeakSpace ℝ F₂ '' S ((toWeakSpace ℝ F₁).symm w)) M =
      toWeakSpace ℝ F₁ '' L := by
    ext w
    constructor
    · rintro ⟨⟨x, hxK₁, rfl⟩, hne⟩
      exact ⟨x, ⟨hxK₁, by simpa using hne⟩, rfl⟩
    · rintro ⟨x, ⟨hxK₁, hne⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hxK₁, by simpa using hne⟩
  rw [hLw]
  refine isClosed_toWeakSpace_of_isBounded_of_isWeakSeqClosed hF₁
    (hK₁_bd.subset fun _ hx ↦ hx.1) fun x x₀ hxL hx_lim ↦ ?_
  have hx₀K₁ : x₀ ∈ K₁ := hK₁_conv.mem_of_tendsto_weak hK₁_cl (fun n ↦ (hxL n).1) hx_lim
  have hy_ex : ∀ n, ∃ y ∈ S (x n), toWeakSpace ℝ F₂ y ∈ M := fun n ↦ by
    rcases (hxL n).2 with ⟨_, ⟨y, hyS, rfl⟩, hyM⟩
    exact ⟨y, hyS, hyM⟩
  choose y hyS hyM using hy_ex
  obtain ⟨R, hsubB⟩ := Metric.isBounded_iff_subset_closedBall (0 : F₂) |>.mp hB₂_bd
  have hcpt₂ : IsSeqCompact (toWeakSpace ℝ F₂ '' closedBall (0 : F₂) R) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (TauCeti.isCompact_toWeakSpace_closedBall hF₂ 0 R)
  obtain ⟨_, ⟨y₀, _, rfl⟩, σ, hσ, hy_lim⟩ := hcpt₂
    (fun n ↦ mem_image_of_mem (toWeakSpace ℝ F₂) (hsubB (hSB₂ (x n) (hxL n).1 (hyS n))))
  have hy₀S : y₀ ∈ S x₀ := hseq (x ∘ σ) (y ∘ σ) x₀ y₀ (fun k ↦ (hxL (σ k)).1)
    (fun k ↦ hyS (σ k)) (hx_lim.comp hσ.tendsto_atTop) hy_lim
  have hy₀M : toWeakSpace ℝ F₂ y₀ ∈ M :=
    hM.mem_of_tendsto hy_lim (Eventually.of_forall fun k ↦ hyM (σ k))
  exact ⟨hx₀K₁, ⟨toWeakSpace ℝ F₂ y₀, mem_image_of_mem _ hy₀S, hy₀M⟩⟩

/-- **Multivalued Tychonoff fixed-point principle in reflexive Banach spaces**: if $C$ is a
nonempty, bounded, norm-closed, convex subset of a reflexive real normed space $E$, and
$S : E \to \mathcal{P}(E)$ maps each $x \in C$ to a nonempty, bounded, norm-closed, convex subset
$S(x) \subseteq C$ and is weakly-weakly upper hemicontinuous on $C$, then $S$ admits a fixed point
$x \in C$ with $x \in S(x)$. -/
theorem tychonoff_multivalued_fixedPoint
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {C : Set E} {S : E → Set E}
    (hC_ne : C.Nonempty) (hC_bd : IsBounded C) (hC_cl : IsClosed C) (hC_conv : Convex ℝ C)
    (hS_ne : ∀ x ∈ C, (S x).Nonempty)
    (hS_val : ∀ x ∈ C, IsBounded (S x) ∧ IsClosed (S x) ∧ Convex ℝ (S x))
    (hS_sub : ∀ x ∈ C, S x ⊆ C)
    (hS_uhc : UpperHemicontinuousOn
      (fun w : WeakSpace ℝ E ↦ toWeakSpace ℝ E '' S ((toWeakSpace ℝ E).symm w))
      (toWeakSpace ℝ E '' C)) :
    ∃ x ∈ C, x ∈ S x := by
  let : LocallyConvexSpace ℝ (WeakSpace ℝ E) :=
    (topDualPairing ℝ E).flip.weakBilin_withSeminorms.toLocallyConvexSpace
  let Kw : Set (WeakSpace ℝ E) := toWeakSpace ℝ E '' C
  let Φ : WeakSpace ℝ E → Set (WeakSpace ℝ E) :=
    fun w ↦ toWeakSpace ℝ E '' S ((toWeakSpace ℝ E).symm w)
  have hKw_ne : Kw.Nonempty := hC_ne.image (toWeakSpace ℝ E)
  have hKw_cpt : IsCompact Kw :=
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hE hC_cl hC_conv hC_bd
  have hKw_conv : Convex ℝ Kw := hC_conv.linear_image (toWeakSpace ℝ E).toLinearMap
  have hΦ_cl : ∀ w ∈ Kw, IsClosed (Φ w) := by
    rintro _ ⟨x, hxC, rfl⟩
    dsimp only [Φ]; rw [LinearEquiv.symm_apply_apply]
    rcases hS_val x hxC with ⟨hbd, hcl, hconv⟩
    exact (TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hE hcl hconv
      hbd).isClosed
  have hΦ_ne : ∀ w ∈ Kw, (Φ w).Nonempty := by
    rintro _ ⟨x, hxC, rfl⟩
    dsimp only [Φ]; rw [LinearEquiv.symm_apply_apply]
    exact (hS_ne x hxC).image (toWeakSpace ℝ E)
  have hΦ_conv : ∀ w ∈ Kw, Convex ℝ (Φ w) := by
    rintro _ ⟨x, hxC, rfl⟩
    dsimp only [Φ]; rw [LinearEquiv.symm_apply_apply]
    exact (hS_val x hxC).2.2.linear_image (toWeakSpace ℝ E).toLinearMap
  have hΦ_sub : ∀ w ∈ Kw, Φ w ⊆ Kw := by
    rintro _ ⟨x, hxC, rfl⟩
    dsimp only [Φ, Kw]; rw [LinearEquiv.symm_apply_apply]
    exact Set.image_mono (hS_sub x hxC)
  obtain ⟨wStar, hwStar⟩ := exists_isKakutaniFixedPtOn_of_upperHemicontinuousOn
    hKw_ne hKw_cpt hKw_conv hS_uhc hΦ_cl hΦ_ne hΦ_conv hΦ_sub
  rcases hwStar.mem with ⟨x, hxC, rfl⟩
  have hmem : toWeakSpace ℝ E x ∈ Φ (toWeakSpace ℝ E x) := hwStar.mem_apply
  dsimp only [Φ] at hmem; rw [LinearEquiv.symm_apply_apply] at hmem
  exact ⟨x, hxC, (toWeakSpace ℝ E).injective.mem_set_image.mp hmem⟩

/-- **Weak-weak closed-graph property of weakly-weakly upper hemicontinuous maps with bounded
closed convex values**: if $S : F_1 \to \mathcal{P}(F_2)$ (with $F_2$ reflexive) is weakly-weakly
upper hemicontinuous on $D \subseteq F_1$ and has bounded, norm-closed, convex values on $D$, then
for any sequences $x_n \in D$, $y_n \in S(x_n)$ converging weakly to $x_0 \in D$ and $y_0 \in F_2$,
one has $y_0 \in S(x_0)$. -/
theorem isSeqWeaklyWeaklyClosed_on_of_upperHemicontinuousOn
    {F₁ F₂ : Type*}
    [SeminormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (hF₂ : Surjective (NormedSpace.inclusionInDoubleDual ℝ F₂))
    {D : Set F₁} {S : F₁ → Set F₂}
    (huhc : UpperHemicontinuousOn
      (fun w : WeakSpace ℝ F₁ ↦ toWeakSpace ℝ F₂ '' S ((toWeakSpace ℝ F₁).symm w))
      (toWeakSpace ℝ F₁ '' D))
    (hval : ∀ x ∈ D, IsBounded (S x) ∧ IsClosed (S x) ∧ Convex ℝ (S x))
    {x : ℕ → F₁} {y : ℕ → F₂} {x₀ : F₁} {y₀ : F₂}
    (hxD : ∀ n, x n ∈ D) (hx₀D : x₀ ∈ D) (hyS : ∀ n, y n ∈ S (x n))
    (hx_lim : Tendsto (toWeakSpace ℝ F₁ ∘ x) atTop (𝓝 (toWeakSpace ℝ F₁ x₀)))
    (hy_lim : Tendsto (toWeakSpace ℝ F₂ ∘ y) atTop (𝓝 (toWeakSpace ℝ F₂ y₀))) :
    y₀ ∈ S x₀ := by
  have hcpt : ∀ w ∈ toWeakSpace ℝ F₁ '' D,
      IsCompact (toWeakSpace ℝ F₂ '' S ((toWeakSpace ℝ F₁).symm w)) := by
    rintro _ ⟨z, hzD, rfl⟩
    rw [LinearEquiv.symm_apply_apply]
    rcases hval z hzD with ⟨hbd, hcl, hconv⟩
    exact TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hF₂ hcl hconv hbd
  have hcl_gr := isClosed_subspace_graph_of_upperHemicontinuousOn_of_isCompact
    (L := Set.univ) huhc hcpt
  let pseq : ℕ → (toWeakSpace ℝ F₁ '' D) × (Set.univ : Set (WeakSpace ℝ F₂)) :=
    fun n ↦ (⟨toWeakSpace ℝ F₁ (x n), mem_image_of_mem _ (hxD n)⟩,
      ⟨toWeakSpace ℝ F₂ (y n), mem_univ _⟩)
  let p₀ : (toWeakSpace ℝ F₁ '' D) × (Set.univ : Set (WeakSpace ℝ F₂)) :=
    (⟨toWeakSpace ℝ F₁ x₀, mem_image_of_mem _ hx₀D⟩, ⟨toWeakSpace ℝ F₂ y₀, mem_univ _⟩)
  have hx_sub : Tendsto (fun n ↦ (⟨toWeakSpace ℝ F₁ (x n), mem_image_of_mem _ (hxD n)⟩ :
      toWeakSpace ℝ F₁ '' D)) atTop (𝓝 ⟨toWeakSpace ℝ F₁ x₀, mem_image_of_mem _ hx₀D⟩) :=
    tendsto_subtype_rng.mpr hx_lim
  have hy_sub : Tendsto (fun n ↦ (⟨toWeakSpace ℝ F₂ (y n), mem_univ _⟩ :
      (Set.univ : Set (WeakSpace ℝ F₂)))) atTop (𝓝 ⟨toWeakSpace ℝ F₂ y₀, mem_univ _⟩) :=
    tendsto_subtype_rng.mpr hy_lim
  have hp_mem : ∀ n, pseq n ∈
      {p : (toWeakSpace ℝ F₁ '' D) × (Set.univ : Set (WeakSpace ℝ F₂)) |
        (p.2 : WeakSpace ℝ F₂) ∈
          toWeakSpace ℝ F₂ '' S ((toWeakSpace ℝ F₁).symm (p.1 : WeakSpace ℝ F₁))} := fun n ↦ by
    dsimp only [pseq, Set.mem_ofPred_eq]; rw [LinearEquiv.symm_apply_apply]
    exact mem_image_of_mem _ (hyS n)
  have hp₀ := hcl_gr.mem_of_tendsto (hx_sub.prodMk_nhds hy_sub) (Eventually.of_forall hp_mem)
  dsimp only [p₀, Set.mem_ofPred_eq] at hp₀; rw [LinearEquiv.symm_apply_apply] at hp₀
  exact (toWeakSpace ℝ F₂).injective.mem_set_image.mp hp₀

end TychonoffAndEberleinSmulian

/-! ### 5. Single decoupled variational-hemivariational inequality existence & Minty engine -/

section DecoupledVHIEngine

/-- Solution set of the single decoupled variational-hemivariational inequality on a subset
$C \subseteq V$:
$$S_0 = \bigl\{u \in C \;\big|\; \forall v \in C,\; \langle h, v - u\rangle_V \le
\langle A_0(u), v - u\rangle_V + \Phi^0(\gamma u; \gamma(v - u)) + \psi(v) - \psi(u)\bigr\}.$$ -/
def decoupledVHISolutionSet
    {V X : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (C : Set V) (A₀ : V → StrongDual ℝ V) (Φ : X → ℝ) (γ : V →L[ℝ] X)
    (ψ : V → EReal) (h : StrongDual ℝ V) : Set V :=
  {u ∈ C | ∀ v ∈ C,
    (h (v - u) : EReal) ≤
      ((A₀ u (v - u) + TauCeti.clarkeDirDeriv Φ (γ u) (γ (v - u)) : ℝ) : EReal) + ψ v - ψ u}

/-- Definitional unfolding of `decoupledVHISolutionSet`. -/
theorem decoupledVHISolutionSet_def
    {V X : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (C : Set V) (A₀ : V → StrongDual ℝ V) (Φ : X → ℝ) (γ : V →L[ℝ] X)
    (ψ : V → EReal) (h : StrongDual ℝ V) :
    decoupledVHISolutionSet C A₀ Φ γ ψ h =
      {u ∈ C | ∀ v ∈ C,
        (h (v - u) : EReal) ≤
          ((A₀ u (v - u) + TauCeti.clarkeDirDeriv Φ (γ u) (γ (v - u)) : ℝ) : EReal) +
            ψ v - ψ u} := rfl

/-- Membership characterization for `decoupledVHISolutionSet`. -/
@[simp, grind =]
theorem mem_decoupledVHISolutionSet_iff
    {V X : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Set V} {A₀ : V → StrongDual ℝ V} {Φ : X → ℝ} {γ : V →L[ℝ] X}
    {ψ : V → EReal} {h : StrongDual ℝ V} {u : V} :
    u ∈ decoupledVHISolutionSet C A₀ Φ γ ψ h ↔
      u ∈ C ∧ ∀ v ∈ C,
        (h (v - u) : EReal) ≤
          ((A₀ u (v - u) + TauCeti.clarkeDirDeriv Φ (γ u) (γ (v - u)) : ℝ) : EReal) +
            ψ v - ψ u := Iff.rfl

/-- Segment retraction lemma (Minty backward step): if $C \subseteq V$ is convex, $\psi$ has convex
real epigraph and never takes $\perp$, $\mathrm{dom}(\psi) \cap C \ne \emptyset$, $\Phi$ is locally
Lipschitz, $A_0$ is hemicontinuous along segments as $t \to 0^+$, and $u \in C$ satisfies the
nonlinear Minty inequality on $C$, then $u \in \mathrm{decoupledVHISolutionSet}$. -/
theorem mem_decoupledVHISolutionSet_of_minty
    {V X : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Set V} (hC_conv : Convex ℝ C)
    {A₀ : V → StrongDual ℝ V} {Φ : X → ℝ} (hΦ : LocallyLipschitz Φ)
    {γ : V →L[ℝ] X} {ψ : V → EReal}
    (hψ_conv : Convex ℝ {p : V × ℝ | ψ p.1 ≤ p.2}) (hψ_bot : ∀ u, ψ u ≠ ⊥)
    (hdom : (effectiveDom ψ ∩ C).Nonempty)
    {h : StrongDual ℝ V}
    (hhemi : ∀ v u : V,
      Filter.limsup (fun t : ℝ ↦ ((A₀ (t • v + (1 - t) • u) (v - u) : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) ≤ (A₀ u (v - u) : EReal))
    {u : V} (huC : u ∈ C)
    (hminty : ∀ v ∈ C,
      (h (v - u) : EReal) ≤
        ((A₀ v (v - u) + TauCeti.clarkeDirDeriv Φ (γ v) (γ (v - u)) : ℝ) : EReal) + ψ v - ψ u) :
    u ∈ decoupledVHISolutionSet C A₀ Φ γ ψ h := by
  rcases hdom with ⟨u₀, hu₀_dom, hu₀C⟩
  have hu_dom : u ∈ effectiveDom ψ :=
    mem_effectiveDom_of_ereal_le hψ_bot hu₀_dom (hminty u₀ hu₀C)
  refine ⟨huC, fun r hrC ↦ ?_⟩
  rcases eq_or_ne (ψ r) ⊤ with hr_top | hr_fin
  · rw [hr_top, ← EReal.coe_toReal hu_dom.ne (hψ_bot u), EReal.coe_add_top, EReal.top_sub_coe]
    exact le_top
  have hr_dom : r ∈ effectiveDom ψ := lt_top_iff_ne_top.mpr hr_fin
  rw [ereal_le_add_sub_iff_real hψ_bot _ _ hu_dom hr_dom]
  have hstep : ∀ t : ℝ, 0 < t → t < 1 →
      h (r - u) ≤ A₀ (t • r + (1 - t) • u) (r - u) +
        TauCeti.clarkeDirDeriv Φ (γ (t • r + (1 - t) • u)) (γ (r - u)) +
        (ψ r).toReal - (ψ u).toReal := by
    intro t ht₀ ht₁
    set xt : V := t • r + (1 - t) • u
    have hxtC : xt ∈ C := hC_conv hrC huC ht₀.le (sub_nonneg.mpr ht₁.le) (add_sub_cancel _ _)
    have hψ_xt : ψ xt ≤ ((t * (ψ r).toReal + (1 - t) * (ψ u).toReal : ℝ) : EReal) :=
      ereal_convex_comb_le hψ_conv hψ_bot hr_dom hu_dom ht₀.le (sub_nonneg.mpr ht₁.le)
        (add_sub_cancel _ _)
    have hxt_dom : xt ∈ effectiveDom ψ := hψ_xt.trans_lt (EReal.coe_lt_top _)
    have hm := (ereal_le_add_sub_iff_real hψ_bot _ _ hu_dom hxt_dom).mp (hminty xt hxtC)
    have hdiff : xt - u = t • (r - u) := by
      dsimp [xt]; rw [sub_smul, one_smul, smul_sub]; abel
    have hψ_tr : (ψ xt).toReal ≤ t * (ψ r).toReal + (1 - t) * (ψ u).toReal := by
      have hle := EReal.toReal_le_toReal hψ_xt (hψ_bot xt) (EReal.coe_ne_top _)
      rwa [EReal.toReal_coe] at hle
    rw [hdiff, map_smul, smul_eq_mul, map_smul, map_smul, smul_eq_mul,
      clarkeDirDeriv_posHom hΦ (γ xt) (γ (r - u)) ht₀.le] at hm
    have hmul : t * h (r - u) ≤ t * (A₀ xt (r - u) +
        TauCeti.clarkeDirDeriv Φ (γ xt) (γ (r - u)) + (ψ r).toReal - (ψ u).toReal) := by
      nlinarith
    exact le_of_mul_le_mul_left hmul ht₀
  by_contra hlt
  push Not at hlt
  set ε : ℝ := (h (r - u) - (A₀ u (r - u) + TauCeti.clarkeDirDeriv Φ (γ u) (γ (r - u)) +
    (ψ r).toReal - (ψ u).toReal)) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hevA : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      A₀ (t • r + (1 - t) • u) (r - u) < A₀ u (r - u) + ε := by
    have hltE : Filter.limsup (fun t : ℝ ↦ ((A₀ (t • r + (1 - t) • u) (r - u) : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) < ((A₀ u (r - u) + ε : ℝ) : EReal) :=
      (hhemi r u).trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
    exact (Filter.eventually_lt_of_limsup_lt hltE).mono fun _ ht ↦ EReal.coe_lt_coe_iff.mp ht
  have hevΦ : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      TauCeti.clarkeDirDeriv Φ (γ (t • r + (1 - t) • u)) (γ (r - u)) <
        TauCeti.clarkeDirDeriv Φ (γ u) (γ (r - u)) + ε := by
    have hcont : Continuous (fun t : ℝ ↦ (γ (t • r + (1 - t) • u), γ (r - u))) := by fun_prop
    have htend : Tendsto (fun t : ℝ ↦ (γ (t • r + (1 - t) • u), γ (r - u)))
        (𝓝[>] (0 : ℝ)) (𝓝 (γ u, γ (r - u))) := by
      have h0 : (γ ((0 : ℝ) • r + (1 - (0 : ℝ)) • u), γ (r - u)) = (γ u, γ (r - u)) := by simp
      exact h0 ▸ (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact htend.eventually (TauCeti.eventually_clarkeDirDeriv_lt isOpen_univ
      hΦ.locallyLipschitzOn (mem_univ (γ u)) (by linarith))
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot 0
  rcases ((hevA.and hevΦ).and (Ioo_mem_nhdsGT zero_lt_one)).exists with
    ⟨t, ⟨htA, htΦ⟩, ht₀, ht₁⟩
  have hst := hstep t ht₀ ht₁
  dsimp [ε] at htA htΦ
  linarith

/-- **Linearized Minty characterization** of `decoupledVHISolutionSet` under segment
hemicontinuity and stable $\psi$-pseudomonotonicity with respect to $\{h\}$. -/
theorem mem_decoupledVHISolutionSet_iff_linearized_minty
    {V X : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Set V} (hC_conv : Convex ℝ C)
    {A₀ : V → StrongDual ℝ V} {Φ : X → ℝ} (hΦ : LocallyLipschitz Φ)
    {γ : V →L[ℝ] X} {ψ : V → EReal}
    (hψ_conv : Convex ℝ {p : V × ℝ | ψ p.1 ≤ p.2}) (hψ_bot : ∀ u, ψ u ≠ ⊥)
    (hdom : (effectiveDom ψ ∩ C).Nonempty)
    {h : StrongDual ℝ V}
    (hhemi : ∀ v u : V,
      Filter.limsup (fun t : ℝ ↦ ((A₀ (t • v + (1 - t) • u) (v - u) : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) ≤ (A₀ u (v - u) : EReal))
    (hpseudo : IsStablePsiPseudomonotone ψ {h}
      (fun u ↦ {f : StrongDual ℝ V | ∃ ξ ∈ TauCeti.clarkeSubdiff Φ (γ u), f = A₀ u + ξ.comp γ}))
    {u : V} :
    u ∈ decoupledVHISolutionSet C A₀ Φ γ ψ h ↔
      u ∈ C ∧ u ∈ effectiveDom ψ ∧
        ∀ v ∈ effectiveDom ψ ∩ C, ∀ α ∈ TauCeti.clarkeSubdiff Φ (γ v),
          (h (v - u) : EReal) ≤ ((A₀ v + α.comp γ) (v - u) : EReal) + ψ v - ψ u := by
  refine ⟨fun ⟨huC, hsol⟩ ↦ ?_, fun ⟨huC, hu_dom, hlin⟩ ↦ ?_⟩
  · rcases hdom with ⟨u₀, hu₀_dom, hu₀C⟩
    have hu_dom : u ∈ effectiveDom ψ :=
      mem_effectiveDom_of_ereal_le hψ_bot hu₀_dom (hsol u₀ hu₀C)
    refine ⟨huC, hu_dom, fun v ⟨hv_dom, hvC⟩ α hα ↦ ?_⟩
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_mem_clarkeSubdiff_eq hΦ (γ u) (γ (v - u))
    have hex : ∃ uStar ∈ {f : StrongDual ℝ V |
        ∃ ζ ∈ TauCeti.clarkeSubdiff Φ (γ u), f = A₀ u + ζ.comp γ},
        (h (v - u) : EReal) ≤ (uStar (v - u) : EReal) + ψ v - ψ u := by
      refine ⟨A₀ u + ξ.comp γ, ⟨ξ, hξ, rfl⟩, ?_⟩
      rw [add_apply, ContinuousLinearMap.comp_apply, hξ_eq]
      exact hsol v hvC
    exact hpseudo.forall_le_of_exists_le hψ_bot (Set.mem_singleton h) hex
      (A₀ v + α.comp γ) ⟨α, hα, rfl⟩
  · refine mem_decoupledVHISolutionSet_of_minty hC_conv hΦ hψ_conv hψ_bot hdom hhemi huC
      fun v hvC ↦ ?_
    rcases eq_or_ne (ψ v) ⊤ with hv_top | hv_fin
    · rw [hv_top, ← EReal.coe_toReal hu_dom.ne (hψ_bot u), EReal.coe_add_top, EReal.top_sub_coe]
      exact le_top
    have hv_dom : v ∈ effectiveDom ψ := lt_top_iff_ne_top.mpr hv_fin
    obtain ⟨α, hα⟩ := nonempty_clarkeSubdiff_of_locallyLipschitz hΦ (γ v)
    have h1 := (ereal_le_add_sub_iff_real hψ_bot _ _ hu_dom hv_dom).mp (hlin v ⟨hv_dom, hvC⟩ α hα)
    have h2 : α (γ (v - u)) ≤ TauCeti.clarkeDirDeriv Φ (γ v) (γ (v - u)) :=
      TauCeti.mem_clarkeSubdiff_iff.mp hα (γ (v - u))
    rw [add_apply, ContinuousLinearMap.comp_apply] at h1
    rw [ereal_le_add_sub_iff_real hψ_bot _ _ hu_dom hv_dom]
    linarith

/-- **Nonlinear Minty equivalence** for `decoupledVHISolutionSet`. -/
theorem mem_decoupledVHISolutionSet_iff_minty
    {V X : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Set V} (hC_conv : Convex ℝ C)
    {A₀ : V → StrongDual ℝ V} {Φ : X → ℝ} (hΦ : LocallyLipschitz Φ)
    {γ : V →L[ℝ] X} {ψ : V → EReal}
    (hψ_conv : Convex ℝ {p : V × ℝ | ψ p.1 ≤ p.2}) (hψ_bot : ∀ u, ψ u ≠ ⊥)
    (hdom : (effectiveDom ψ ∩ C).Nonempty)
    {h : StrongDual ℝ V}
    (hhemi : ∀ v u : V,
      Filter.limsup (fun t : ℝ ↦ ((A₀ (t • v + (1 - t) • u) (v - u) : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) ≤ (A₀ u (v - u) : EReal))
    (hpseudo : IsStablePsiPseudomonotone ψ {h}
      (fun u ↦ {f : StrongDual ℝ V | ∃ ξ ∈ TauCeti.clarkeSubdiff Φ (γ u), f = A₀ u + ξ.comp γ}))
    {u : V} :
    u ∈ decoupledVHISolutionSet C A₀ Φ γ ψ h ↔
      u ∈ C ∧ ∀ v ∈ C,
        (h (v - u) : EReal) ≤
          ((A₀ v (v - u) + TauCeti.clarkeDirDeriv Φ (γ v) (γ (v - u)) : ℝ) : EReal) +
            ψ v - ψ u := by
  refine ⟨fun hu ↦ ?_, fun ⟨huC, hm⟩ ↦
    mem_decoupledVHISolutionSet_of_minty hC_conv hΦ hψ_conv hψ_bot hdom hhemi huC hm⟩
  rcases (mem_decoupledVHISolutionSet_iff_linearized_minty hC_conv hΦ hψ_conv hψ_bot hdom
    hhemi hpseudo).mp hu with ⟨huC, hu_dom, hlin⟩
  refine ⟨huC, fun v hvC ↦ ?_⟩
  rcases eq_or_ne (ψ v) ⊤ with hv_top | hv_fin
  · rw [hv_top, ← EReal.coe_toReal hu_dom.ne (hψ_bot u), EReal.coe_add_top, EReal.top_sub_coe]
    exact le_top
  have hv_dom : v ∈ effectiveDom ψ := lt_top_iff_ne_top.mpr hv_fin
  obtain ⟨α, hα⟩ := nonempty_clarkeSubdiff_of_locallyLipschitz hΦ (γ v)
  have h1 := (ereal_le_add_sub_iff_real hψ_bot _ _ hu_dom hv_dom).mp (hlin v ⟨hv_dom, hvC⟩ α hα)
  have h2 : α (γ (v - u)) ≤ TauCeti.clarkeDirDeriv Φ (γ v) (γ (v - u)) :=
    TauCeti.mem_clarkeSubdiff_iff.mp hα (γ (v - u))
  rw [add_apply, ContinuousLinearMap.comp_apply] at h1
  rw [ereal_le_add_sub_iff_real hψ_bot _ _ hu_dom hv_dom]
  linarith

private lemma isClosed_and_convex_mintySlice
    {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {C : Set V} (hC_cl : IsClosed C) (hC_conv : Convex ℝ C)
    {ψ : V → EReal} (hψ_conv : Convex ℝ {p : V × ℝ | ψ p.1 ≤ p.2})
    (hψ_lsc : LowerSemicontinuous ψ) (hψ_bot : ∀ u, ψ u ≠ ⊥)
    (g : StrongDual ℝ V) (v : V) (rv : ℝ) :
    IsClosed {u ∈ C | ψ u ≤ ((g (v - u) + rv : ℝ) : EReal)} ∧
      Convex ℝ {u ∈ C | ψ u ≤ ((g (v - u) + rv : ℝ) : EReal)} := by
  constructor
  · have hEq : {u ∈ C | ψ u ≤ ((g (v - u) + rv : ℝ) : EReal)} =
        C ∩ {u : V | (u, g (v - u) + rv) ∈ {p : V × ℝ | ψ p.1 ≤ (p.2 : EReal)}} := by
      ext u; simp
    rw [hEq]
    have hcl_epi : IsClosed {p : V × ℝ | ψ p.1 ≤ (p.2 : EReal)} :=
      hψ_lsc.isClosed_epigraph.preimage
        (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))
    exact hC_cl.inter (hcl_epi.preimage (continuous_id.prodMk (by fun_prop)))
  · intro u₁ ⟨hu₁C, hu₁⟩ u₂ ⟨hu₂C, hu₂⟩ a b ha hb hab
    refine ⟨hC_conv hu₁C hu₂C ha hb hab, ?_⟩
    have hu₁_dom : u₁ ∈ effectiveDom ψ := hu₁.trans_lt (EReal.coe_lt_top _)
    have hu₂_dom : u₂ ∈ effectiveDom ψ := hu₂.trans_lt (EReal.coe_lt_top _)
    refine (ereal_convex_comb_le hψ_conv hψ_bot hu₁_dom hu₂_dom ha hb hab).trans
      (EReal.coe_le_coe_iff.mpr ?_)
    have hr₁ : (ψ u₁).toReal ≤ g (v - u₁) + rv := by
      have h' := EReal.toReal_le_toReal hu₁ (hψ_bot u₁) (EReal.coe_ne_top _)
      rwa [EReal.toReal_coe] at h'
    have hr₂ : (ψ u₂).toReal ≤ g (v - u₂) + rv := by
      have h' := EReal.toReal_le_toReal hu₂ (hψ_bot u₂) (EReal.coe_ne_top _)
      rwa [EReal.toReal_coe] at h'
    have hlin : g (v - (a • u₁ + b • u₂)) + rv =
        a * (g (v - u₁) + rv) + b * (g (v - u₂) + rv) := by
      have hv : v - (a • u₁ + b • u₂) = a • (v - u₁) + b • (v - u₂) := by
        conv_lhs => rw [← one_smul ℝ v, ← hab, add_smul]
        simp only [smul_sub]; abel
      rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hrv : rv = (a + b) * rv := by rw [hab, one_mul]
      linarith
    rw [hlin]
    nlinarith [mul_le_mul_of_nonneg_left hr₁ ha, mul_le_mul_of_nonneg_left hr₂ hb]

/-- Coercivity-growth a priori bound at a single test point $u_0 \in \mathrm{dom}(\psi)$: under
affine-linear dual-norm bounds on $A_0$ and $\partial\Phi$, convex lower semicontinuity of $\psi$,
and coercivity $r_0(\|u\|)\|u\| \le \langle A_0(u), u\rangle - \Phi^0(\gamma u; -\gamma u)$ with
$r_0(t) \to +\infty$, there exists $R > \|u_0\|$ strictly bounding the norm of every $u$ satisfying
the single inequality against $u_0$. -/
theorem exists_strict_norm_bound_of_test_point
    {V X : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {A₀ : V → StrongDual ℝ V} {Φ : X → ℝ} (hΦ : LocallyLipschitz Φ)
    {γ : V →L[ℝ] X} {ψ : V → EReal}
    (hψ_conv : Convex ℝ {p : V × ℝ | ψ p.1 ≤ p.2})
    (hψ_lsc : LowerSemicontinuous ψ) (hψ_bot : ∀ u, ψ u ≠ ⊥)
    {h : StrongDual ℝ V} {u₀ : V} (hu₀_dom : u₀ ∈ effectiveDom ψ)
    (hΦ_gr : ∃ cΦ₀ cΦ₁ : ℝ, 0 ≤ cΦ₀ ∧ 0 ≤ cΦ₁ ∧
      ∀ x : X, ∀ ξ ∈ TauCeti.clarkeSubdiff Φ x, ‖ξ‖ ≤ cΦ₀ + cΦ₁ * ‖x‖)
    (hA_gr : ∃ bA₀ bA₁ : ℝ, 0 ≤ bA₀ ∧ 0 ≤ bA₁ ∧ ∀ u : V, ‖A₀ u‖ ≤ bA₀ + bA₁ * ‖u‖)
    {r₀ : ℝ → ℝ} (hr₀_tend : Tendsto r₀ atTop atTop)
    (hcoerc : ∀ u : V, r₀ ‖u‖ * ‖u‖ ≤ A₀ u u - TauCeti.clarkeDirDeriv Φ (γ u) (-γ u)) :
    ∃ R : ℝ, ‖u₀‖ < R ∧ 0 < R ∧
      ∀ u : V,
        (h (u₀ - u) : EReal) ≤
          ((A₀ u (u₀ - u) + TauCeti.clarkeDirDeriv Φ (γ u) (γ (u₀ - u)) : ℝ) : EReal) +
            ψ u₀ - ψ u →
        ‖u‖ < R := by
  obtain ⟨αψ, βψ, hαψ, hβψ, hmin⟩ :=
    exists_norm_affine_minorant_of_convex_lsc hψ_conv hψ_lsc hψ_bot ⟨u₀, hu₀_dom⟩
  rcases hΦ_gr with ⟨cΦ₀, cΦ₁, hcΦ₀, hcΦ₁, hξ_bd⟩
  rcases hA_gr with ⟨bA₀, bA₁, hbA₀, hbA₁, hA_bd⟩
  set K₁ : ℝ := bA₁ * ‖u₀‖ + cΦ₁ * ‖γ‖ * ‖γ u₀‖ + αψ + ‖h‖
  set K₀ : ℝ := bA₀ * ‖u₀‖ + cΦ₀ * ‖γ u₀‖ + |(ψ u₀).toReal| + βψ + ‖h‖ * ‖u₀‖
  have hK₁_nn : 0 ≤ K₁ := by positivity
  have hK₀_nn : 0 ≤ K₀ := by positivity
  obtain ⟨M, hM⟩ := (tendsto_atTop.mp hr₀_tend (K₁ + K₀ + 1)).exists_forall_of_atTop
  set R : ℝ := max (max (‖u₀‖ + 1) 1) (max M 1)
  have hR_u₀ : ‖u₀‖ < R := by
    linarith [(le_max_left (‖u₀‖ + 1) 1).trans (le_max_left _ (max M 1))]
  have hR_one : 1 ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hR_M : M ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨R, hR_u₀, by linarith, fun u hineq ↦ ?_⟩
  have hu_dom : u ∈ effectiveDom ψ := mem_effectiveDom_of_ereal_le hψ_bot hu₀_dom hineq
  have hreal := (ereal_le_add_sub_iff_real hψ_bot _ _ hu_dom hu₀_dom).mp hineq
  have hsubadd : TauCeti.clarkeDirDeriv Φ (γ u) (γ (u₀ - u)) ≤
      TauCeti.clarkeDirDeriv Φ (γ u) (γ u₀) + TauCeti.clarkeDirDeriv Φ (γ u) (-γ u) := by
    rw [show γ (u₀ - u) = γ u₀ + (-γ u) by rw [map_sub, sub_eq_add_neg]]
    exact clarkeDirDeriv_subadd hΦ (γ u) (γ u₀) (-γ u)
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_mem_clarkeSubdiff_eq hΦ (γ u) (γ u₀)
  have hξ_apply : ξ (γ u₀) ≤ (cΦ₀ + cΦ₁ * ‖γ‖ * ‖u‖) * ‖γ u₀‖ := by
    calc ξ (γ u₀) ≤ ‖ξ‖ * ‖γ u₀‖ := by
          simpa [Real.norm_eq_abs] using (le_abs_self _).trans (ξ.le_opNorm _)
      _ ≤ (cΦ₀ + cΦ₁ * ‖γ u‖) * ‖γ u₀‖ :=
          mul_le_mul_of_nonneg_right (hξ_bd (γ u) ξ hξ) (norm_nonneg _)
      _ ≤ (cΦ₀ + cΦ₁ * (‖γ‖ * ‖u‖)) * ‖γ u₀‖ := by gcongr; exact γ.le_opNorm u
      _ = (cΦ₀ + cΦ₁ * ‖γ‖ * ‖u‖) * ‖γ u₀‖ := by ring
  have hA_apply : A₀ u u₀ ≤ (bA₀ + bA₁ * ‖u‖) * ‖u₀‖ := by
    calc A₀ u u₀ ≤ ‖A₀ u‖ * ‖u₀‖ := by
          simpa [Real.norm_eq_abs] using (le_abs_self _).trans ((A₀ u).le_opNorm u₀)
      _ ≤ (bA₀ + bA₁ * ‖u‖) * ‖u₀‖ := mul_le_mul_of_nonneg_right (hA_bd u) (norm_nonneg _)
  have hh_apply : -h (u₀ - u) ≤ ‖h‖ * (‖u₀‖ + ‖u‖) := by
    have habs : |h (u₀ - u)| ≤ ‖h‖ * ‖u₀ - u‖ := by
      simpa [Real.norm_eq_abs] using h.le_opNorm (u₀ - u)
    nlinarith [norm_sub_le u₀ u, neg_le_abs (h (u₀ - u)), norm_nonneg h]
  have hψ_min : -(ψ u).toReal ≤ αψ * ‖u‖ + βψ := by
    have hm := EReal.toReal_le_toReal (hmin u) (EReal.coe_ne_bot _) hu_dom.ne
    rw [EReal.toReal_coe] at hm; linarith
  have hlhs_le : r₀ ‖u‖ * ‖u‖ ≤ K₀ + K₁ * ‖u‖ := by
    have hc := hcoerc u
    have hAu_sub : A₀ u (u₀ - u) = A₀ u u₀ - A₀ u u := map_sub (A₀ u) u₀ u
    have hψ_u₀ : (ψ u₀).toReal ≤ |(ψ u₀).toReal| := le_abs_self _
    dsimp [K₀, K₁]; nlinarith
  by_contra hge
  push Not at hge
  have hu_ge_one : 1 ≤ ‖u‖ := hR_one.trans hge
  have hr₀_gt : K₁ + K₀ + 1 ≤ r₀ ‖u‖ := hM ‖u‖ (hR_M.trans hge)
  have hmul_gt : (K₁ + K₀ + 1) * ‖u‖ ≤ K₀ + K₁ * ‖u‖ :=
    (mul_le_mul_of_nonneg_right hr₀_gt (by positivity)).trans hlhs_le
  nlinarith

/-- **Single decoupled variational-hemivariational inequality existence, boundedness, closedness &
convexity theorem**: in a reflexive real normed space $V$, under closed convexity of $C$, proper
convex lower semicontinuous $\psi$ with $\mathrm{dom}(\psi) \cap C \ne \emptyset$, locally
Lipschitz $\Phi$ with affine subgradient growth, segment hemicontinuity, stable
$\psi$-pseudomonotonicity with respect to $\{h\}$, affine dual-norm growth of $A_0$, and
coercivity, the solution set `decoupledVHISolutionSet C A₀ Φ γ ψ h` is nonempty, norm-bounded,
norm-closed, and convex. -/
theorem decoupled_vhi_nonempty_bounded_closed_convex
    {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (hV : Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    {C : Set V} (hC_cl : IsClosed C) (hC_conv : Convex ℝ C)
    {A₀ : V → StrongDual ℝ V} {Φ : X → ℝ} (hΦ : LocallyLipschitz Φ)
    {γ : V →L[ℝ] X} {ψ : V → EReal}
    (hψ_conv : Convex ℝ {p : V × ℝ | ψ p.1 ≤ p.2})
    (hψ_lsc : LowerSemicontinuous ψ) (hψ_bot : ∀ u, ψ u ≠ ⊥)
    (hdom : (effectiveDom ψ ∩ C).Nonempty)
    {h : StrongDual ℝ V}
    (hΦ_gr : ∃ cΦ₀ cΦ₁ : ℝ, 0 ≤ cΦ₀ ∧ 0 ≤ cΦ₁ ∧
      ∀ x : X, ∀ ξ ∈ TauCeti.clarkeSubdiff Φ x, ‖ξ‖ ≤ cΦ₀ + cΦ₁ * ‖x‖)
    (hhemi : ∀ v u : V,
      Filter.limsup (fun t : ℝ ↦ ((A₀ (t • v + (1 - t) • u) (v - u) : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) ≤ (A₀ u (v - u) : EReal))
    (hpseudo : IsStablePsiPseudomonotone ψ {h}
      (fun u ↦ {f : StrongDual ℝ V | ∃ ξ ∈ TauCeti.clarkeSubdiff Φ (γ u), f = A₀ u + ξ.comp γ}))
    (hA_gr : ∃ bA₀ bA₁ : ℝ, 0 ≤ bA₀ ∧ 0 ≤ bA₁ ∧ ∀ u : V, ‖A₀ u‖ ≤ bA₀ + bA₁ * ‖u‖)
    (hcoerc : ∃ r₀ : ℝ → ℝ, Tendsto r₀ atTop atTop ∧
      ∀ u : V, r₀ ‖u‖ * ‖u‖ ≤ A₀ u u - TauCeti.clarkeDirDeriv Φ (γ u) (-γ u)) :
    let S₀ := decoupledVHISolutionSet C A₀ Φ γ ψ h
    S₀.Nonempty ∧ IsBounded S₀ ∧ IsClosed S₀ ∧ Convex ℝ S₀ := by
  intro S₀
  rcases hdom with ⟨u₀, hu₀_dom, hu₀C⟩
  rcases hcoerc with ⟨r₀, hr₀_tend, hcoerc_ineq⟩
  obtain ⟨R, hu₀_lt_R, hR_pos, hR_strict⟩ := exists_strict_norm_bound_of_test_point hΦ
    hψ_conv hψ_lsc hψ_bot hu₀_dom hΦ_gr hA_gr hr₀_tend hcoerc_ineq
  have hS₀_eq_inter : S₀ =
      ⋂ (v : {x : V // x ∈ effectiveDom ψ ∩ C}) (α : {ζ : StrongDual ℝ X //
        ζ ∈ TauCeti.clarkeSubdiff Φ (γ v.1)}),
        {u ∈ C | ψ u ≤ (((A₀ v.1 + α.1.comp γ - h) (v.1 - u) + (ψ v.1).toReal : ℝ) : EReal)} := by
    ext u
    rw [show u ∈ S₀ ↔ u ∈ decoupledVHISolutionSet C A₀ Φ γ ψ h from Iff.rfl,
      mem_decoupledVHISolutionSet_iff_linearized_minty hC_conv hΦ hψ_conv hψ_bot
        ⟨u₀, hu₀_dom, hu₀C⟩ hhemi hpseudo]
    obtain ⟨α₀, hα₀⟩ := nonempty_clarkeSubdiff_of_locallyLipschitz hΦ (γ u₀)
    refine ⟨fun ⟨huC, _, hlin⟩ ↦ Set.mem_iInter₂.mpr fun v α ↦ ⟨huC, ?_⟩, fun hmem ↦ ?_⟩
    · have hl := (ereal_le_add_sub_iff_le_coe hψ_bot _ _ v.2.1).mp (hlin v.1 v.2 α.1 α.2)
      rwa [sub_apply]
    · have hu₀_mem := Set.mem_iInter₂.mp hmem ⟨u₀, hu₀_dom, hu₀C⟩ ⟨α₀, hα₀⟩
      refine ⟨hu₀_mem.1, hu₀_mem.2.trans_lt (EReal.coe_lt_top _), fun v hv α hα ↦ ?_⟩
      have hv_mem := (Set.mem_iInter₂.mp hmem ⟨v, hv⟩ ⟨α, hα⟩).2
      rw [sub_apply] at hv_mem
      exact (ereal_le_add_sub_iff_le_coe hψ_bot _ _ hv.1).mpr hv_mem
  have hS₀_cl : IsClosed S₀ := by
    rw [hS₀_eq_inter]
    exact isClosed_iInter fun v ↦ isClosed_iInter fun α ↦
      (isClosed_and_convex_mintySlice hC_cl hC_conv hψ_conv hψ_lsc hψ_bot
        (A₀ v.1 + α.1.comp γ - h) v.1 (ψ v.1).toReal).1
  have hS₀_conv : Convex ℝ S₀ := by
    rw [hS₀_eq_inter]
    exact convex_iInter fun v ↦ convex_iInter fun α ↦
      (isClosed_and_convex_mintySlice hC_cl hC_conv hψ_conv hψ_lsc hψ_bot
        (A₀ v.1 + α.1.comp γ - h) v.1 (ψ v.1).toReal).2
  have hS₀_bd : IsBounded S₀ := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : V)]
    exact ⟨R, fun u hu ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using (hR_strict u (hu.2 u₀ hu₀C)).le⟩
  let K : Set V := C ∩ closedBall (0 : V) R
  have hu₀K : u₀ ∈ K := ⟨hu₀C, by simpa [Metric.mem_closedBall, dist_zero_right] using hu₀_lt_R.le⟩
  have hK_cl : IsClosed K := hC_cl.inter isClosed_closedBall
  have hK_conv : Convex ℝ K := hC_conv.inter (convex_closedBall 0 R)
  have hK_bd : IsBounded K := isBounded_closedBall.subset inter_subset_right
  let Kw : Set (WeakSpace ℝ V) := toWeakSpace ℝ V '' K
  have hKw_ne : Kw.Nonempty := ⟨toWeakSpace ℝ V u₀, mem_image_of_mem _ hu₀K⟩
  have hKw_cpt : IsCompact Kw :=
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hV hK_cl hK_conv hK_bd
  have hKw_conv : Convex ℝ Kw := hK_conv.linear_image (toWeakSpace ℝ V).toLinearMap
  let G : V → Set V := fun v ↦
    {u ∈ K | v ∈ effectiveDom ψ → ∀ α ∈ TauCeti.clarkeSubdiff Φ (γ v),
      ψ u ≤ (((A₀ v + α.comp γ - h) (v - u) + (ψ v).toReal : ℝ) : EReal)}
  let Fw : WeakSpace ℝ V → Set (WeakSpace ℝ V) :=
    fun w ↦ toWeakSpace ℝ V '' G ((toWeakSpace ℝ V).symm w)
  have hG_cl_conv : ∀ v ∈ K, IsClosed (G v) ∧ Convex ℝ (G v) := by
    intro v _
    by_cases hv : v ∈ effectiveDom ψ
    · have hEq : G v = ⋂ α : {ζ : StrongDual ℝ X // ζ ∈ TauCeti.clarkeSubdiff Φ (γ v)},
          {u ∈ K | ψ u ≤ (((A₀ v + α.1.comp γ - h) (v - u) + (ψ v).toReal : ℝ) : EReal)} := by
        ext u
        obtain ⟨α₀, hα₀⟩ := nonempty_clarkeSubdiff_of_locallyLipschitz hΦ (γ v)
        exact ⟨fun ⟨huK, hall⟩ ↦ Set.mem_iInter.mpr fun α ↦ ⟨huK, hall hv α.1 α.2⟩,
          fun hmem ↦ ⟨(Set.mem_iInter.mp hmem ⟨α₀, hα₀⟩).1,
            fun _ α hα ↦ (Set.mem_iInter.mp hmem ⟨α, hα⟩).2⟩⟩
      rw [hEq]
      exact ⟨isClosed_iInter fun α ↦
          (isClosed_and_convex_mintySlice hK_cl hK_conv hψ_conv hψ_lsc hψ_bot
            (A₀ v + α.1.comp γ - h) v (ψ v).toReal).1,
        convex_iInter fun α ↦
          (isClosed_and_convex_mintySlice hK_cl hK_conv hψ_conv hψ_lsc hψ_bot
            (A₀ v + α.1.comp γ - h) v (ψ v).toReal).2⟩
    · have hEq : G v = K := by
        ext u
        exact ⟨fun hu ↦ hu.1, fun huK ↦ ⟨huK, fun hv' ↦ False.elim (hv hv')⟩⟩
      rw [hEq]; exact ⟨hK_cl, hK_conv⟩
  have hFw_closed : ∀ w ∈ Kw, IsClosed (((↑) : Kw → WeakSpace ℝ V) ⁻¹' Fw w) := by
    rintro _ ⟨v, hvK, rfl⟩
    have hcl_amb : IsClosed (Fw (toWeakSpace ℝ V v)) := by
      dsimp only [Fw]; rw [LinearEquiv.symm_apply_apply]
      rcases hG_cl_conv v hvK with ⟨hcl, hconv⟩
      exact (TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hV hcl hconv
        (hK_bd.subset fun _ hu ↦ hu.1)).isClosed
    exact hcl_amb.preimage continuous_subtype_val
  have hFw_kkm : IsKKMMapOn Kw Fw := by
    rw [isKKMMapOn_iff_finset]
    intro A hAKw hAne w hw_hull
    by_contra hw_not
    have hAw : ∀ z ∈ A, (toWeakSpace ℝ V).symm z ∈ K := by
      intro z hz; rcases hAKw hz with ⟨v, hvK, rfl⟩; simpa using hvK
    have hw_hull_V : (toWeakSpace ℝ V).symm w ∈
        convexHull ℝ ((toWeakSpace ℝ V).symm '' (A : Set (WeakSpace ℝ V))) := by
      simpa using LinearMap.image_convexHull (toWeakSpace ℝ V).symm.toLinearMap (A : Set _) ▸
        mem_image_of_mem ((toWeakSpace ℝ V).symm.toLinearMap) hw_hull
    set u : V := (toWeakSpace ℝ V).symm w
    have huK : u ∈ K := convexHull_min (by rintro _ ⟨z, hz, rfl⟩; exact hAw z hz) hK_conv hw_hull_V
    rw [convexHull_eq] at hw_hull_V
    rcases hw_hull_V with ⟨ι, t, wt, zt, hwt_nn, hwt_sum, hzt_mem, hu_comb⟩
    have hnotG : ∀ i ∈ t, u ∉ G (zt i) := by
      intro i hi huG
      rcases hzt_mem i hi with ⟨z, hzA, hzeq⟩
      exact hw_not (Set.mem_biUnion hzA
        (by dsimp only [Fw]; rw [hzeq]; exact ⟨u, huG, by simp [u]⟩))
    have hzt_viol : ∀ i ∈ t, zt i ∈ effectiveDom ψ ∧
        ∃ α ∈ TauCeti.clarkeSubdiff Φ (γ (zt i)),
          (((A₀ (zt i) + α.comp γ - h) (zt i - u) + (ψ (zt i)).toReal : ℝ) : EReal) < ψ u := by
      intro i hi
      have hni := hnotG i hi
      simp only [G, Set.mem_ofPred_eq, huK, true_and, not_imp, not_forall, not_le] at hni
      exact hni
    have hu_le_sum : ψ u ≤ ((∑ i ∈ t, wt i * (ψ (zt i)).toReal : ℝ) : EReal) := by
      have hcomb_pair : (u, ∑ i ∈ t, wt i * (ψ (zt i)).toReal) =
          t.centerMass wt (fun i ↦ (zt i, (ψ (zt i)).toReal)) := by
        have hcm :=
          Finset.centerMass_eq_of_sum_1 t (fun i ↦ (zt i, (ψ (zt i)).toReal)) hwt_sum
        have hcm_u := Finset.centerMass_eq_of_sum_1 t zt hwt_sum
        rw [hcm, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
        exact ⟨by simpa [hcm_u] using hu_comb.symm, by simp [smul_eq_mul]⟩
      have hep : (u, ∑ i ∈ t, wt i * (ψ (zt i)).toReal) ∈ {p : V × ℝ | ψ p.1 ≤ p.2} := by
        rw [hcomb_pair]
        refine hψ_conv.centerMass_mem hwt_nn (by linarith) fun i hi ↦ ?_
        simp [EReal.coe_toReal (hzt_viol i hi).1.ne (hψ_bot (zt i))]
      exact hep
    have hu_dom : u ∈ effectiveDom ψ := hu_le_sum.trans_lt (EReal.coe_lt_top _)
    have h_all_ξ : ∀ i ∈ t, ∀ ξ ∈ TauCeti.clarkeSubdiff Φ (γ u),
        (A₀ u + ξ.comp γ - h) (zt i - u) + (ψ (zt i)).toReal - (ψ u).toReal < 0 := by
      intro i hi ξ hξ
      by_contra hge; push Not at hge
      rcases hzt_viol i hi with ⟨hdom_i, α, hα, hlt_i⟩
      have hex : ∃ uStar ∈ {f : StrongDual ℝ V |
          ∃ ζ ∈ TauCeti.clarkeSubdiff Φ (γ u), f = A₀ u + ζ.comp γ},
          (h (zt i - u) : EReal) ≤ (uStar (zt i - u) : EReal) + ψ (zt i) - ψ u := by
        refine ⟨A₀ u + ξ.comp γ, ⟨ξ, hξ, rfl⟩, ?_⟩
        rw [ereal_le_add_sub_iff_real hψ_bot _ _ hu_dom hdom_i]
        rw [sub_apply] at hge; linarith
      have hall := hpseudo.forall_le_of_exists_le hψ_bot (Set.mem_singleton h) hex
        (A₀ (zt i) + α.comp γ) ⟨α, hα, rfl⟩
      have hle_u := (ereal_le_add_sub_iff_le_coe hψ_bot _ _ hdom_i).mp hall
      rw [sub_apply] at hlt_i
      exact not_le_of_gt hlt_i hle_u
    obtain ⟨ξ₀, hξ₀⟩ := nonempty_clarkeSubdiff_of_locallyLipschitz hΦ (γ u)
    set L : StrongDual ℝ V := A₀ u + ξ₀.comp γ - h
    have hsum_neg : ∑ i ∈ t, wt i * (L (zt i - u) + (ψ (zt i)).toReal - (ψ u).toReal) < 0 := by
      have hex_pos : ∃ i ∈ t, 0 < wt i := by
        by_contra hall_le; push Not at hall_le
        have h0 : ∑ i ∈ t, wt i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ le_antisymm (hall_le i hi) (hwt_nn i hi)
        linarith
      rcases hex_pos with ⟨i₀, hi₀, hwi₀⟩
      have hlt0 := Finset.sum_lt_sum (g := fun _ : ι ↦ (0 : ℝ)) (fun i hi ↦
        mul_nonpos_of_nonneg_of_nonpos (hwt_nn i hi) (h_all_ξ i hi ξ₀ hξ₀).le)
        ⟨i₀, hi₀, mul_neg_of_pos_of_neg hwi₀ (h_all_ξ i₀ hi₀ ξ₀ hξ₀)⟩
      rwa [Finset.sum_const_zero] at hlt0
    have hL_zero : ∑ i ∈ t, wt i * L (zt i - u) = 0 := by
      have hcomb_eq : ∑ i ∈ t, wt i • zt i = u := by
        simpa [Finset.centerMass_eq_of_sum_1 t zt hwt_sum] using hu_comb
      calc ∑ i ∈ t, wt i * L (zt i - u)
          = L (∑ i ∈ t, wt i • (zt i - u)) := by simp [map_sum, map_smul, smul_eq_mul]
        _ = L ((∑ i ∈ t, wt i • zt i) - (∑ i ∈ t, wt i) • u) := by
            congr 1; simp [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
        _ = 0 := by rw [hcomb_eq, hwt_sum, one_smul, sub_self, map_zero]
    have hψ_nonneg : 0 ≤ ∑ i ∈ t, wt i * ((ψ (zt i)).toReal - (ψ u).toReal) := by
      have hr := EReal.toReal_le_toReal hu_le_sum (hψ_bot u) (EReal.coe_ne_top _)
      rw [EReal.toReal_coe] at hr
      have hsplit : ∑ i ∈ t, wt i * ((ψ (zt i)).toReal - (ψ u).toReal) =
          (∑ i ∈ t, wt i * (ψ (zt i)).toReal) - (∑ i ∈ t, wt i) * (ψ u).toReal := by
        simp [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      rw [hsplit, hwt_sum, one_mul]; linarith
    have hdecomp : ∑ i ∈ t, wt i * (L (zt i - u) + (ψ (zt i)).toReal - (ψ u).toReal) =
        (∑ i ∈ t, wt i * L (zt i - u)) +
          ∑ i ∈ t, wt i * ((ψ (zt i)).toReal - (ψ u).toReal) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  obtain ⟨wK, ⟨uK, huK_K, rfl⟩, hwK_all⟩ :=
    hFw_kkm.exists_mem_forall_mem_of_isCompact Subset.rfl hKw_ne hKw_cpt hKw_conv hFw_closed
  have huK_G : ∀ v ∈ K, uK ∈ G v := fun v hvK ↦ by
    have hm := hwK_all (toWeakSpace ℝ V v) (mem_image_of_mem _ hvK)
    dsimp only [Fw] at hm; rw [LinearEquiv.symm_apply_apply] at hm
    exact (toWeakSpace ℝ V).injective.mem_set_image.mp hm
  have huK_dom : uK ∈ effectiveDom ψ := by
    obtain ⟨α₀, hα₀⟩ := nonempty_clarkeSubdiff_of_locallyLipschitz hΦ (γ u₀)
    exact ((huK_G u₀ hu₀K).2 hu₀_dom α₀ hα₀).trans_lt (EReal.coe_lt_top _)
  have huK_sol_K : uK ∈ decoupledVHISolutionSet K A₀ Φ γ ψ h := by
    rw [mem_decoupledVHISolutionSet_iff_linearized_minty hK_conv hΦ hψ_conv hψ_bot
      ⟨u₀, hu₀_dom, hu₀K⟩ hhemi hpseudo]
    refine ⟨huK_K, huK_dom, fun v ⟨hv_dom, hvK⟩ α hα ↦ ?_⟩
    have hle := (huK_G v hvK).2 hv_dom α hα
    rw [sub_apply] at hle
    exact (ereal_le_add_sub_iff_le_coe hψ_bot _ _ hv_dom).mpr hle
  have huK_lt_R : ‖uK‖ < R := hR_strict uK (huK_sol_K.2 u₀ hu₀K)
  have huK_S₀ : uK ∈ S₀ := by
    refine ⟨huK_K.1, fun v hvC ↦ ?_⟩
    rcases eq_or_ne (ψ v) ⊤ with hv_top | hv_fin
    · rw [hv_top, ← EReal.coe_toReal huK_dom.ne (hψ_bot uK), EReal.coe_add_top, EReal.top_sub_coe]
      exact le_top
    have hv_dom : v ∈ effectiveDom ψ := lt_top_iff_ne_top.mpr hv_fin
    let t : ℝ := min (1 / 2) ((R - ‖uK‖) / (‖v - uK‖ + 1))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (sub_pos.mpr huK_lt_R) (by positivity))
    have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    set wt : V := t • v + (1 - t) • uK
    have hwt_sub : wt - uK = t • (v - uK) := by
      dsimp [wt]; rw [sub_smul, one_smul, smul_sub]; abel
    have hwt_K : wt ∈ K := by
      refine ⟨hC_conv hvC huK_K.1 ht_pos.le (sub_nonneg.mpr ht_lt_one.le) (add_sub_cancel _ _), ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, show wt = uK + (wt - uK) by abel, hwt_sub]
      have ht_norm : ‖t • (v - uK)‖ ≤ R - ‖uK‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        calc t * ‖v - uK‖ ≤ t * (‖v - uK‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
          _ ≤ ((R - ‖uK‖) / (‖v - uK‖ + 1)) * (‖v - uK‖ + 1) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
          _ = R - ‖uK‖ := div_mul_cancel₀ _ (by positivity)
      exact (norm_add_le _ _).trans (by linarith)
    have hψ_wt : ψ wt ≤ ((t * (ψ v).toReal + (1 - t) * (ψ uK).toReal : ℝ) : EReal) :=
      ereal_convex_comb_le hψ_conv hψ_bot hv_dom huK_dom ht_pos.le
        (sub_nonneg.mpr ht_lt_one.le) (add_sub_cancel _ _)
    have hwt_dom : wt ∈ effectiveDom ψ := hψ_wt.trans_lt (EReal.coe_lt_top _)
    have hsol_wt := (ereal_le_add_sub_iff_real hψ_bot _ _ huK_dom hwt_dom).mp
      (huK_sol_K.2 wt hwt_K)
    have hψ_tr : (ψ wt).toReal ≤ t * (ψ v).toReal + (1 - t) * (ψ uK).toReal := by
      have hle := EReal.toReal_le_toReal hψ_wt (hψ_bot wt) (EReal.coe_ne_top _)
      rwa [EReal.toReal_coe] at hle
    rw [hwt_sub, map_smul, smul_eq_mul, map_smul, smul_eq_mul, map_smul,
      clarkeDirDeriv_posHom hΦ (γ uK) (γ (v - uK)) ht_pos.le] at hsol_wt
    rw [ereal_le_add_sub_iff_real hψ_bot _ _ huK_dom hv_dom]
    have hmul : t * h (v - uK) ≤ t * (A₀ uK (v - uK) +
        TauCeti.clarkeDirDeriv Φ (γ uK) (γ (v - uK)) + (ψ v).toReal - (ψ uK).toReal) := by
      nlinarith
    exact le_of_mul_le_mul_left hmul ht_pos
  exact ⟨⟨uK, huK_S₀⟩, hS₀_bd, hS₀_cl, hS₀_conv⟩

end DecoupledVHIEngine

end Papers.arxiv_2309_04597
