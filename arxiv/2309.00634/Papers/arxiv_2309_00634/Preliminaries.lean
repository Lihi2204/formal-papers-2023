module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melih İs, "Topological Group Construction
   In Proximity And Descriptive Proximity Spaces", arXiv:2309.00634,
   https://arxiv.org/abs/2309.00634. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2309.00634/README.md.
-/

public import PaperLib.Topology.Proximity.Descriptive
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Preliminaries on Proximity Spaces, Group Isomorphism Theorems, and Descriptive Proximity

This module formalizes Section 2 (`\label{sec:1}`) of Melih İs, *Topological Group Construction
In Proximity And Descriptive Proximity Spaces* (`arXiv:2309.00634`), establishing the background
notions and foundational results used in the study of proximal groups and descriptive proximal
groups under standard Lean axioms.

## Main declarations

### Proximity spaces
- `Papers.«arxiv-2309.00634».IsLodatoProximity`,
  `Papers.«arxiv-2309.00634».efremovic_isLodatoProximity`:
  Lodato's transitivity axiom (L5) on a Čech proximity space and the proof that every Efremovič
  proximity is a Lodato proximity.
- `Papers.«arxiv-2309.00634».discreteProximity`, `Papers.«arxiv-2309.00634».proximityClosure`,
  `Papers.«arxiv-2309.00634».proximityTopology`:
  the discrete proximity, proximity closure $B^{\delta} = \{y \in Y \mid \{y\}\,\delta\,B\}$,
  and the induced topology $\tau(\delta)$.
- `Papers.«arxiv-2309.00634».IsPcont`, `Papers.«arxiv-2309.00634».isPcont_comp`,
  `Papers.«arxiv-2309.00634».ProximalIso`:
  proximally continuous maps (`pcont`), closure under composition, and proximal isomorphisms.
- `Papers.«arxiv-2309.00634».prodProximity`, `Papers.«arxiv-2309.00634».rel_prodProximity_rect`,
  `Papers.«arxiv-2309.00634».subspaceProximity`,
  `Papers.«arxiv-2309.00634».rel_subspaceProximity_iff`:
  Cartesian product proximity (with its characterization on rectangles) and subspace proximity.

### Group isomorphism theorems
- `Papers.«arxiv-2309.00634».firstIsomorphismTheorem`,
  `Papers.«arxiv-2309.00634».secondIsomorphismTheorem`,
  `Papers.«arxiv-2309.00634».thirdIsomorphismTheorem`:
  the first, second, and third isomorphism theorems for groups (`\label{teo3}`).

### Descriptive proximity spaces
- `Papers.«arxiv-2309.00634».probeVector`, `Papers.«arxiv-2309.00634».descriptiveProximity`,
  `Papers.«arxiv-2309.00634».descriptiveEfremovicProximity`,
  `Papers.«arxiv-2309.00634».descriptiveInter`:
  real-valued probe feature vectors, feature-induced Čech and Efremovič descriptive proximities
  $\delta_\Phi$, and descriptive intersection $B_1 \cap_\Phi B_2$.
- `Papers.«arxiv-2309.00634».IsDescriptiveLodatoProximity`,
  `Papers.«arxiv-2309.00634».descriptiveProximity_isDescriptiveLodato`:
  descriptive Lodato proximity axioms (DL1–DL5) and verification for $\delta_\Phi$.
- `Papers.«arxiv-2309.00634».IsDpcont`, `Papers.«arxiv-2309.00634».isDpcont_comp`,
  `Papers.«arxiv-2309.00634».DescriptiveProximalIso`,
  `Papers.«arxiv-2309.00634».prodDescriptiveProximity`,
  `Papers.«arxiv-2309.00634».rel_prodDescriptiveProximity_rect`,
  `Papers.«arxiv-2309.00634».subspaceDescriptiveProximity`,
  `Papers.«arxiv-2309.00634».descriptiveMapSpaceRel`,
  `Papers.«arxiv-2309.00634».DpcontMap`, `Papers.«arxiv-2309.00634».dpcontMapRel`:
  descriptive proximal continuity (`dpcont`), descriptive proximal isomorphisms, Cartesian product
  and subspace descriptive proximities, and the descriptive proximal mapping space relation.

## Source correspondence

- Source file: `11.tex` (Section 2, `\label{sec:1}`, lines 92–164).
- Definition 2.1 (Lodato proximity): `IsLodatoProximity`, `efremovic_isLodatoProximity`.
- Proximity basics: `discreteProximity`, `proximityClosure`, `proximityTopology`, `IsPcont`,
  `isPcont_comp`, `ProximalIso`, `prodProximity`, `rel_prodProximity_rect`, `subspaceProximity`.
- Theorem 2.2 (`\label{teo3}`): `firstIsomorphismTheorem`, `secondIsomorphismTheorem`,
  `thirdIsomorphismTheorem`.
- Definition 2.3 (descriptive Lodato proximity) & descriptive proximity basics:
  `probeVector`, `descriptiveProximity`, `descriptiveEfremovicProximity`, `descriptiveInter`,
  `IsDescriptiveLodatoProximity`, `descriptiveProximity_isDescriptiveLodato`, `IsDpcont`,
  `isDpcont_comp`, `DescriptiveProximalIso`, `prodDescriptiveProximity`,
  `rel_prodDescriptiveProximity_rect`, `subspaceDescriptiveProximity`, `descriptiveMapSpaceRel`,
  `DpcontMap`, `dpcontMapRel`.
-/

public section

namespace Papers.arxiv_2309_00634

open Set

/-! ### Lodato, Čech, and Efremovič Proximities -/

/-- A Čech proximity relation $\zeta$ on $Y$ (which already satisfies symmetry L1,
nonemptiness L2, intersection nearness L3, and binary union distributivity L4) is a
**Lodato proximity** if it additionally satisfies Lodato's transitivity axiom L5:
whenever $B_1\,\zeta\,B_2$ and $\{b_2\}\,\zeta\,B_3$ for every $b_2 \in B_2$, we have
$B_1\,\zeta\,B_3$. -/
def IsLodatoProximity {Y : Type*} (ζ : CechProximity Y) : Prop :=
  ∀ ⦃B₁ B₂ B₃ : Set Y⦄, ζ.Rel B₁ B₂ → (∀ b₂ ∈ B₂, ζ.Rel {b₂} B₃) → ζ.Rel B₁ B₃

/-- Definitional unfolding of `IsLodatoProximity`. -/
lemma isLodatoProximity_def {Y : Type*} (ζ : CechProximity Y) :
    IsLodatoProximity ζ =
      ∀ ⦃B₁ B₂ B₃ : Set Y⦄, ζ.Rel B₁ B₂ → (∀ b₂ ∈ B₂, ζ.Rel {b₂} B₃) → ζ.Rel B₁ B₃ := by
  rfl

/-- Characterization of `IsLodatoProximity`. -/
lemma isLodatoProximity_iff {Y : Type*} {ζ : CechProximity Y} :
    IsLodatoProximity ζ ↔
      ∀ ⦃B₁ B₂ B₃ : Set Y⦄, ζ.Rel B₁ B₂ → (∀ b₂ ∈ B₂, ζ.Rel {b₂} B₃) → ζ.Rel B₁ B₃ := by
  rfl

/-- Every Efremovič proximity is a Lodato proximity on its underlying Čech proximity. -/
theorem efremovic_isLodatoProximity {Y : Type*} (δ : EfremovicProximity Y) :
    IsLodatoProximity δ.toCechProximity := by
  intro B₁ B₂ B₃ h₁₂ h₂₃
  change δ.Rel B₁ B₂ at h₁₂
  change δ.Rel B₁ B₃
  by_contra h₁₃
  obtain ⟨E, hE₁, hE₂⟩ := δ.exists_split h₁₃
  have hB₂E : B₂ ⊆ E := by
    intro b₂ hb₂
    by_contra hb₂E
    have hb₂_rel : δ.Rel {b₂} B₃ := h₂₃ b₂ hb₂
    exact hE₂ (hb₂_rel.mono (singleton_subset_iff.mpr hb₂E) Subset.rfl)
  exact hE₁ (h₁₂.mono Subset.rfl hB₂E)

/-- The Efremovič separation axiom: if $B_1$ is far from $B_2$, there exists $K \subseteq Y$
such that $B_1$ is far from $K$ and $Y \setminus K$ is far from $B_2$. -/
theorem efremovic_exists_split {Y : Type*} (δ : EfremovicProximity Y) {B₁ B₂ : Set Y}
    (h : ¬ δ.Rel B₁ B₂) : ∃ K : Set Y, ¬ δ.Rel B₁ K ∧ ¬ δ.Rel Kᶜ B₂ :=
  δ.exists_split h

/-! ### Proximity Space Basics: Discrete Proximity, Closure, Continuity, Products, Subspaces -/

/-- The **discrete proximity** on $Y$, in which $B_1\,\delta\,B_2$ if and only if
$B_1 \cap B_2 \neq \emptyset$. -/
def discreteProximity (Y : Type*) : CechProximity Y :=
  CechProximity.discrete Y

/-- Definitional unfolding of `discreteProximity`. -/
lemma discreteProximity_def (Y : Type*) :
    discreteProximity Y = CechProximity.discrete Y := by
  rfl

/-- Two subsets of $Y$ are related in the discrete proximity if and only if their intersection is
nonempty. -/
@[simp]
lemma discreteProximity_rel_iff {Y : Type*} {B₁ B₂ : Set Y} :
    (discreteProximity Y).Rel B₁ B₂ ↔ (B₁ ∩ B₂).Nonempty :=
  CechProximity.rel_discrete_iff

/-- The discrete proximity on any type $Y$ is a Lodato proximity. -/
theorem discreteProximity_isLodatoProximity (Y : Type*) :
    IsLodatoProximity (discreteProximity Y) := by
  have h : discreteProximity Y = (EfremovicProximity.discrete Y).toCechProximity :=
    EfremovicProximity.toCechProximity_discrete.symm
  rw [h]
  exact efremovic_isLodatoProximity (EfremovicProximity.discrete Y)

/-- The **proximity closure** $B^{\delta} = \{y \in Y \mid \{y\}\,\delta\,B\}$ of a subset
$B \subseteq Y$ with respect to a Čech proximity $\zeta$. -/
def proximityClosure {Y : Type*} (ζ : CechProximity Y) (B : Set Y) : Set Y :=
  ζ.closure B

/-- Definitional unfolding of `proximityClosure`. -/
lemma proximityClosure_def {Y : Type*} (ζ : CechProximity Y) (B : Set Y) :
    proximityClosure ζ B = {y : Y | ζ.Rel {y} B} := by
  rfl

/-- Membership characterization for `proximityClosure`. -/
@[simp]
lemma mem_proximityClosure_iff {Y : Type*} {ζ : CechProximity Y} {B : Set Y} {y : Y} :
    y ∈ proximityClosure ζ B ↔ ζ.Rel {y} B := by
  rfl

/-- The topology $\tau(\delta)$ associated with a proximity space $(Y, \delta)$ via its
proximity closure operator. -/
@[instance_reducible]
def proximityTopology {Y : Type*} (ζ : CechProximity Y) : TopologicalSpace Y :=
  ζ.toTopologicalSpace

/-- Definitional unfolding of `proximityTopology`. -/
lemma proximityTopology_def {Y : Type*} (ζ : CechProximity Y) :
    proximityTopology ζ = ζ.toTopologicalSpace := by
  rfl

/-- For an Efremovič proximity $\delta$, the proximity closure operator satisfies the Kuratowski
closure axioms. -/
theorem efremovic_proximityClosure_isKuratowski {Y : Type*} (δ : EfremovicProximity Y) :
    TopologicalSpace.IsKuratowskiClosureOp (proximityClosure δ.toCechProximity) := by
  have h : proximityClosure δ.toCechProximity = δ.closure := by
    funext A
    exact δ.closure_toCechProximity A
  rw [h]
  exact δ.isKuratowskiClosureOp_closure

/-- A map $k : Y_1 \to Y_2$ between proximity spaces is **proximally continuous** (`pcont`) if
$B_1\,\zeta_1\,B_2$ implies $k(B_1)\,\zeta_2\,k(B_2)$ for all $B_1, B_2 \subseteq Y_1$. -/
def IsPcont {Y₁ Y₂ : Type*} (ζ₁ : CechProximity Y₁) (ζ₂ : CechProximity Y₂)
    (k : Y₁ → Y₂) : Prop :=
  ζ₁.IsProximalContinuous ζ₂ k

/-- Definitional unfolding of `IsPcont`. -/
lemma isPcont_def {Y₁ Y₂ : Type*} (ζ₁ : CechProximity Y₁) (ζ₂ : CechProximity Y₂)
    (k : Y₁ → Y₂) :
    IsPcont ζ₁ ζ₂ k = ∀ ⦃B₁ B₂ : Set Y₁⦄, ζ₁.Rel B₁ B₂ → ζ₂.Rel (k '' B₁) (k '' B₂) := by
  rfl

/-- Characterization of proximal continuity (`pcont`). -/
@[simp]
lemma isPcont_iff {Y₁ Y₂ : Type*} {ζ₁ : CechProximity Y₁} {ζ₂ : CechProximity Y₂}
    {k : Y₁ → Y₂} :
    IsPcont ζ₁ ζ₂ k ↔ ∀ ⦃B₁ B₂ : Set Y₁⦄, ζ₁.Rel B₁ B₂ → ζ₂.Rel (k '' B₁) (k '' B₂) := by
  rfl

/-- The identity map on any proximity space is proximally continuous. -/
lemma isPcont_id {Y : Type*} (ζ : CechProximity Y) : IsPcont ζ ζ id :=
  ζ.isProximalContinuous_id

/-- The composition $k_1 \circ k_2$ of two proximally continuous maps is proximally continuous. -/
lemma isPcont_comp {Y₁ Y₂ Y₃ : Type*} {ζ₁ : CechProximity Y₁} {ζ₂ : CechProximity Y₂}
    {ζ₃ : CechProximity Y₃} {k₁ : Y₂ → Y₃} {k₂ : Y₁ → Y₂}
    (hk₁ : IsPcont ζ₂ ζ₃ k₁) (hk₂ : IsPcont ζ₁ ζ₂ k₂) :
    IsPcont ζ₁ ζ₃ (k₁ ∘ k₂) := by
  intro B₁ B₂ h
  rw [image_comp, image_comp]
  exact hk₁ (hk₂ h)

/-- A **proximal isomorphism** between proximity spaces $(Y_1, \zeta_1)$ and $(Y_2, \zeta_2)$:
a bijection whose forward and inverse maps are both proximally continuous. -/
abbrev ProximalIso {Y₁ Y₂ : Type*} (ζ₁ : CechProximity Y₁) (ζ₂ : CechProximity Y₂) :=
  ProximalEquiv ζ₁ ζ₂

/-- The forward map of a proximal isomorphism is proximally continuous. -/
lemma proximalIso_pcont_toFun {Y₁ Y₂ : Type*} {ζ₁ : CechProximity Y₁} {ζ₂ : CechProximity Y₂}
    (e : ProximalIso ζ₁ ζ₂) : IsPcont ζ₁ ζ₂ e :=
  e.proximalContinuous_toFun

/-- The inverse map of a proximal isomorphism is proximally continuous. -/
lemma proximalIso_pcont_invFun {Y₁ Y₂ : Type*} {ζ₁ : CechProximity Y₁} {ζ₂ : CechProximity Y₂}
    (e : ProximalIso ζ₁ ζ₂) : IsPcont ζ₂ ζ₁ e.symm :=
  e.proximalContinuous_invFun

/-- The **Cartesian product proximity** on $Y_1 \times Y_2$. -/
def prodProximity {Y₁ Y₂ : Type*} (ζ₁ : CechProximity Y₁) (ζ₂ : CechProximity Y₂) :
    CechProximity (Y₁ × Y₂) :=
  ζ₁.prod ζ₂

/-- Definitional unfolding of `prodProximity`. -/
lemma prodProximity_def {Y₁ Y₂ : Type*} (ζ₁ : CechProximity Y₁) (ζ₂ : CechProximity Y₂) :
    prodProximity ζ₁ ζ₂ = ζ₁.prod ζ₂ := by
  rfl

/-- Characterization of the Cartesian product proximity on rectangles:
$(B_1 \times B_2)\,\delta\,(C_1 \times C_2) \iff B_1\,\delta_1\,C_1 \land B_2\,\delta_2\,C_2$. -/
theorem rel_prodProximity_rect {Y₁ Y₂ : Type*} {ζ₁ : CechProximity Y₁} {ζ₂ : CechProximity Y₂}
    {B₁ C₁ : Set Y₁} {B₂ C₂ : Set Y₂} :
    (prodProximity ζ₁ ζ₂).Rel (B₁ ×ˢ B₂) (C₁ ×ˢ C₂) ↔ ζ₁.Rel B₁ C₁ ∧ ζ₂.Rel B₂ C₂ :=
  CechProximity.rel_prod_prod

/-- The **induced (subspace) proximity** $\delta_V$ on a subset $V \subseteq Y$. -/
def subspaceProximity {Y : Type*} (ζ : CechProximity Y) (V : Set Y) : CechProximity V :=
  ζ.comap Subtype.val

/-- Definitional unfolding of `subspaceProximity`. -/
lemma subspaceProximity_def {Y : Type*} (ζ : CechProximity Y) (V : Set Y) :
    subspaceProximity ζ V = ζ.comap Subtype.val := by
  rfl

/-- Two subsets of $V \subseteq Y$ are near in the subspace proximity if and only if their
images in $Y$ are near in $\zeta$. -/
@[simp]
lemma rel_subspaceProximity_iff {Y : Type*} {ζ : CechProximity Y} {V : Set Y}
    {B₁ B₂ : Set V} :
    (subspaceProximity ζ V).Rel B₁ B₂ ↔ ζ.Rel (Subtype.val '' B₁) (Subtype.val '' B₂) :=
  CechProximity.rel_comap_iff

/-! ### Group Isomorphism Theorems -/

/-- **First Isomorphism Theorem** for groups: for any group homomorphism $\beta : G_1 \to H_1$,
the quotient $G_1 / \ker(\beta)$ is isomorphic to $\mathrm{Im}(\beta)$. -/
noncomputable def firstIsomorphismTheorem {G₁ H₁ : Type*} [Group G₁] [Group H₁]
    (β : G₁ →* H₁) : (G₁ ⧸ β.ker) ≃* β.range :=
  QuotientGroup.quotientKerEquivRange β

/-- **Second Isomorphism Theorem** for groups: for subgroups $H_1, N_1 \le G_1$ with $N_1$
normal in $G_1$, the quotient $(H_1 N_1) / N_1$ is isomorphic to $H_1 / (H_1 \cap N_1)$. -/
noncomputable def secondIsomorphismTheorem {G₁ : Type*} [Group G₁]
    (H₁ N₁ : Subgroup G₁) [N₁.Normal] :
    (H₁ ⊔ N₁ : Subgroup G₁) ⧸ (N₁.subgroupOf (H₁ ⊔ N₁)) ≃* H₁ ⧸ (N₁.subgroupOf H₁) :=
  (QuotientGroup.quotientInfEquivProdNormalQuotient H₁ N₁).symm

/-- **Third Isomorphism Theorem** for groups: for normal subgroups $N_1, K_1 \trianglelefteq G_1$
with $N_1 \le K_1$, $(G_1 / N_1) / (K_1 / N_1)$ is isomorphic to $G_1 / K_1$. -/
def thirdIsomorphismTheorem {G₁ : Type*} [Group G₁]
    (N₁ K₁ : Subgroup G₁) [N₁.Normal] [K₁.Normal] (hNK : N₁ ≤ K₁) :
    (G₁ ⧸ N₁) ⧸ (K₁.map (QuotientGroup.mk' N₁)) ≃* G₁ ⧸ K₁ :=
  QuotientGroup.quotientQuotientEquivQuotient N₁ K₁ hNK

/-- Evaluation of `thirdIsomorphismTheorem` on doubly projected elements. -/
@[simp]
lemma thirdIsomorphismTheorem_apply_mk {G₁ : Type*} [Group G₁]
    (N₁ K₁ : Subgroup G₁) [N₁.Normal] [K₁.Normal] (hNK : N₁ ≤ K₁) (g : G₁) :
    thirdIsomorphismTheorem N₁ K₁ hNK (g : G₁ ⧸ N₁) = (g : G₁ ⧸ K₁) := by
  rfl

/-! ### Descriptive Proximity Spaces -/

/-- The **feature vector** $\Phi(y) = (\phi_j(y))_{j \in J} \in \mathbb{R}^J$ determined by a
family of real-valued probe functions $\Phi = \{\phi_j\}_{j \in J}$ on $Y$. -/
def probeVector {Y J : Type*} (φ : J → Y → ℝ) (y : Y) : J → ℝ :=
  fun j ↦ φ j y

/-- Definitional unfolding of `probeVector`. -/
lemma probeVector_def {Y J : Type*} (φ : J → Y → ℝ) (y : Y) :
    probeVector φ y = fun j ↦ φ j y := by
  rfl

/-- Evaluation of `probeVector` at a probe index $j \in J$. -/
@[simp]
lemma probeVector_apply {Y J : Type*} (φ : J → Y → ℝ) (y : Y) (j : J) :
    probeVector φ y j = φ j y := by
  rfl

/-- The **descriptive proximity relation** $\delta_\Phi$ on $Y$ induced by a feature map
$\Phi : Y \to F$, defined by $B_1\,\delta_\Phi\,B_2 \iff \Phi(B_1) \cap \Phi(B_2) \neq \emptyset$.
-/
def descriptiveProximity {Y F : Type*} (Φ : Y → F) : CechProximity Y :=
  CechProximity.ofFeature Φ

/-- Definitional unfolding of `descriptiveProximity`. -/
lemma descriptiveProximity_def {Y F : Type*} (Φ : Y → F) :
    descriptiveProximity Φ = CechProximity.ofFeature Φ := by
  rfl

/-- Characterization of the descriptive proximity relation $\delta_\Phi$:
$B_1\,\delta_\Phi\,B_2 \iff \Phi(B_1) \cap \Phi(B_2) \neq \emptyset$. -/
@[simp]
lemma descriptiveProximity_rel_iff {Y F : Type*} {Φ : Y → F} {B₁ B₂ : Set Y} :
    (descriptiveProximity Φ).Rel B₁ B₂ ↔ ((Φ '' B₁) ∩ (Φ '' B₂)).Nonempty := by
  rfl

/-- The **descriptive Efremovič proximity** on $Y$ induced by a feature map $\Phi : Y \to F$. -/
def descriptiveEfremovicProximity {Y F : Type*} (Φ : Y → F) : EfremovicProximity Y :=
  EfremovicProximity.ofFeature Φ

/-- Definitional unfolding of `descriptiveEfremovicProximity`. -/
lemma descriptiveEfremovicProximity_def {Y F : Type*} (Φ : Y → F) :
    descriptiveEfremovicProximity Φ = EfremovicProximity.ofFeature Φ := by
  rfl

/-- Characterization of the descriptive Efremovič proximity relation. -/
@[simp]
lemma descriptiveEfremovicProximity_rel_iff {Y F : Type*} {Φ : Y → F} {B₁ B₂ : Set Y} :
    (descriptiveEfremovicProximity Φ).Rel B₁ B₂ ↔ ((Φ '' B₁) ∩ (Φ '' B₂)).Nonempty := by
  rfl

/-- Forgetting the Efremovič axiom on `descriptiveEfremovicProximity Φ` yields
`descriptiveProximity Φ`. -/
lemma descriptiveEfremovicProximity_toCech {Y F : Type*} (Φ : Y → F) :
    (descriptiveEfremovicProximity Φ).toCechProximity = descriptiveProximity Φ :=
  EfremovicProximity.toCechProximity_ofFeature Φ

/-- The **descriptive intersection**
$B_1 \bigcap_\Phi B_2 = \{b \in B_1 \cup B_2 \mid \Phi(b) \in \Phi(B_1) \cap \Phi(B_2)\}$. -/
def descriptiveInter {Y F : Type*} (Φ : Y → F) (B₁ B₂ : Set Y) : Set Y :=
  CechProximity.descriptiveInter Φ B₁ B₂

/-- Definitional unfolding of `descriptiveInter`. -/
lemma descriptiveInter_def {Y F : Type*} (Φ : Y → F) (B₁ B₂ : Set Y) :
    descriptiveInter Φ B₁ B₂ = {b ∈ B₁ ∪ B₂ | Φ b ∈ (Φ '' B₁) ∩ (Φ '' B₂)} := by
  rfl

/-- Membership characterization for `descriptiveInter`. -/
@[simp]
lemma mem_descriptiveInter_iff {Y F : Type*} {Φ : Y → F} {B₁ B₂ : Set Y} {b : Y} :
    b ∈ descriptiveInter Φ B₁ B₂ ↔ b ∈ B₁ ∪ B₂ ∧ Φ b ∈ (Φ '' B₁) ∩ (Φ '' B₂) := by
  rfl

/-- A relation $\zeta$ on $2^Y$ is a **descriptive Lodato proximity** with respect to
$\Phi : Y \to F$ if it satisfies properties DL1–DL5: symmetry (DL1), emptiness farness (DL2),
nonempty descriptive intersection implies nearness (DL3), binary union distributivity (DL4),
and Lodato transitivity (DL5). -/
def IsDescriptiveLodatoProximity {Y F : Type*} (Φ : Y → F) (ζ : CechProximity Y) : Prop :=
  (∀ ⦃B₁ B₂ : Set Y⦄, ζ.Rel B₁ B₂ → ζ.Rel B₂ B₁) ∧
  (∀ B₁ : Set Y, ¬ ζ.Rel B₁ ∅) ∧
  (∀ ⦃B₁ B₂ : Set Y⦄, (descriptiveInter Φ B₁ B₂).Nonempty → ζ.Rel B₁ B₂) ∧
  (∀ ⦃B₁ B₂ B₃ : Set Y⦄, ζ.Rel B₁ (B₂ ∪ B₃) ↔ ζ.Rel B₁ B₂ ∨ ζ.Rel B₁ B₃) ∧
  (∀ ⦃B₁ B₂ B₃ : Set Y⦄, ζ.Rel B₁ B₂ → (∀ b₂ ∈ B₂, ζ.Rel {b₂} B₃) → ζ.Rel B₁ B₃)

/-- Definitional unfolding of `IsDescriptiveLodatoProximity`. -/
lemma isDescriptiveLodatoProximity_def {Y F : Type*} (Φ : Y → F) (ζ : CechProximity Y) :
    IsDescriptiveLodatoProximity Φ ζ =
      ((∀ ⦃B₁ B₂ : Set Y⦄, ζ.Rel B₁ B₂ → ζ.Rel B₂ B₁) ∧
       (∀ B₁ : Set Y, ¬ ζ.Rel B₁ ∅) ∧
       (∀ ⦃B₁ B₂ : Set Y⦄, (descriptiveInter Φ B₁ B₂).Nonempty → ζ.Rel B₁ B₂) ∧
       (∀ ⦃B₁ B₂ B₃ : Set Y⦄, ζ.Rel B₁ (B₂ ∪ B₃) ↔ ζ.Rel B₁ B₂ ∨ ζ.Rel B₁ B₃) ∧
       (∀ ⦃B₁ B₂ B₃ : Set Y⦄, ζ.Rel B₁ B₂ → (∀ b₂ ∈ B₂, ζ.Rel {b₂} B₃) → ζ.Rel B₁ B₃)) := by
  rfl

/-- The feature-induced descriptive proximity `descriptiveProximity Φ` satisfies all five
descriptive Lodato proximity axioms DL1–DL5. -/
theorem descriptiveProximity_isDescriptiveLodato {Y F : Type*} (Φ : Y → F) :
    IsDescriptiveLodatoProximity Φ (descriptiveProximity Φ) :=
  ⟨fun _ _ h ↦ (descriptiveProximity Φ).symm h,
   fun _ ↦ (descriptiveProximity Φ).empty_right,
   fun _ _ h ↦ CechProximity.rel_ofFeature_of_descriptiveInter_nonempty h,
   fun _ _ _ ↦ (descriptiveProximity Φ).union_iff,
   fun _ _ _ h₁₂ h₂₃ ↦ CechProximity.rel_ofFeature_lodato h₁₂ h₂₃⟩

/-- A map $k : Y_1 \to Y_2$ between descriptive proximity spaces $(Y_1, \delta_{\Phi_1})$ and
$(Y_2, \delta_{\Phi_2})$ is **descriptive proximally continuous** (`dpcont`) if
$B_1\,\delta_{\Phi_1}\,B_2$ implies $k(B_1)\,\delta_{\Phi_2}\,k(B_2)$ for all
$B_1, B_2 \subseteq Y_1$. -/
def IsDpcont {Y₁ Y₂ F₁ F₂ : Type*} (Φ₁ : Y₁ → F₁) (Φ₂ : Y₂ → F₂) (k : Y₁ → Y₂) : Prop :=
  (descriptiveProximity Φ₁).IsProximalContinuous (descriptiveProximity Φ₂) k

/-- Definitional unfolding of `IsDpcont`. -/
lemma isDpcont_def {Y₁ Y₂ F₁ F₂ : Type*} (Φ₁ : Y₁ → F₁) (Φ₂ : Y₂ → F₂) (k : Y₁ → Y₂) :
    IsDpcont Φ₁ Φ₂ k = IsPcont (descriptiveProximity Φ₁) (descriptiveProximity Φ₂) k := by
  rfl

/-- Characterization of descriptive proximal continuity (`dpcont`). -/
lemma isDpcont_iff {Y₁ Y₂ F₁ F₂ : Type*} {Φ₁ : Y₁ → F₁} {Φ₂ : Y₂ → F₂} {k : Y₁ → Y₂} :
    IsDpcont Φ₁ Φ₂ k ↔
      ∀ ⦃B₁ B₂ : Set Y₁⦄, (descriptiveProximity Φ₁).Rel B₁ B₂ →
        (descriptiveProximity Φ₂).Rel (k '' B₁) (k '' B₂) := by
  rfl

/-- Fiberwise characterization of `IsDpcont`: $k$ is `dpcont` if and only if
$\Phi_1(y_1) = \Phi_1(y_2)$ implies $\Phi_2(k(y_1)) = \Phi_2(k(y_2))$. -/
lemma isDpcont_iff_forall_eq {Y₁ Y₂ F₁ F₂ : Type*} {Φ₁ : Y₁ → F₁} {Φ₂ : Y₂ → F₂}
    {k : Y₁ → Y₂} :
    IsDpcont Φ₁ Φ₂ k ↔ ∀ y₁ y₂ : Y₁, Φ₁ y₁ = Φ₁ y₂ → Φ₂ (k y₁) = Φ₂ (k y₂) :=
  CechProximity.isProximalContinuous_ofFeature_iff_forall_eq Φ₁ Φ₂ k

/-- The identity map on any descriptive proximity space is descriptive proximally continuous. -/
lemma isDpcont_id {Y F : Type*} (Φ : Y → F) : IsDpcont Φ Φ id :=
  isPcont_id (descriptiveProximity Φ)

/-- The composition $k_1 \circ k_2$ of two descriptive proximally continuous maps is
descriptive proximally continuous. -/
lemma isDpcont_comp {Y₁ Y₂ Y₃ F₁ F₂ F₃ : Type*} {Φ₁ : Y₁ → F₁} {Φ₂ : Y₂ → F₂}
    {Φ₃ : Y₃ → F₃} {k₁ : Y₂ → Y₃} {k₂ : Y₁ → Y₂}
    (hk₁ : IsDpcont Φ₂ Φ₃ k₁) (hk₂ : IsDpcont Φ₁ Φ₂ k₂) :
    IsDpcont Φ₁ Φ₃ (k₁ ∘ k₂) :=
  isPcont_comp hk₁ hk₂

/-- A **descriptive proximal isomorphism** between $(Y_1, \delta_{\Phi_1})$ and
$(Y_2, \delta_{\Phi_2})$: a bijection whose forward and inverse maps are both `dpcont`. -/
abbrev DescriptiveProximalIso {Y₁ Y₂ F₁ F₂ : Type*} (Φ₁ : Y₁ → F₁) (Φ₂ : Y₂ → F₂) :=
  ProximalEquiv (descriptiveProximity Φ₁) (descriptiveProximity Φ₂)

/-- The **Cartesian product descriptive proximity** on $Y_1 \times Y_2$. -/
def prodDescriptiveProximity {Y₁ Y₂ F₁ F₂ : Type*} (Φ₁ : Y₁ → F₁) (Φ₂ : Y₂ → F₂) :
    CechProximity (Y₁ × Y₂) :=
  (descriptiveProximity Φ₁).prod (descriptiveProximity Φ₂)

/-- Definitional unfolding of `prodDescriptiveProximity`. -/
lemma prodDescriptiveProximity_def {Y₁ Y₂ F₁ F₂ : Type*} (Φ₁ : Y₁ → F₁) (Φ₂ : Y₂ → F₂) :
    prodDescriptiveProximity Φ₁ Φ₂ = (descriptiveProximity Φ₁).prod (descriptiveProximity Φ₂) := by
  rfl

/-- Characterization of the Cartesian product descriptive proximity on rectangles:
$(B_1 \times B_2)\,\delta_\Phi\,(C_1 \times C_2) \iff
B_1\,\delta_{\Phi_1}\,C_1 \land B_2\,\delta_{\Phi_2}\,C_2$. -/
theorem rel_prodDescriptiveProximity_rect {Y₁ Y₂ F₁ F₂ : Type*} (Φ₁ : Y₁ → F₁) (Φ₂ : Y₂ → F₂)
    {B₁ C₁ : Set Y₁} {B₂ C₂ : Set Y₂} :
    (prodDescriptiveProximity Φ₁ Φ₂).Rel (B₁ ×ˢ B₂) (C₁ ×ˢ C₂) ↔
      (descriptiveProximity Φ₁).Rel B₁ C₁ ∧ (descriptiveProximity Φ₂).Rel B₂ C₂ :=
  CechProximity.rel_prod_prod

/-- The **descriptive induced (subspace) proximity** $\delta_{\Phi_V}$ on a subset
$V \subseteq Y$. -/
def subspaceDescriptiveProximity {Y F : Type*} (Φ : Y → F) (V : Set Y) : CechProximity V :=
  (descriptiveProximity Φ).comap (Subtype.val : V → Y)

/-- Definitional unfolding of `subspaceDescriptiveProximity`. -/
lemma subspaceDescriptiveProximity_def {Y F : Type*} (Φ : Y → F) (V : Set Y) :
    subspaceDescriptiveProximity Φ V = (descriptiveProximity Φ).comap (Subtype.val : V → Y) := by
  rfl

/-- Two subsets of $V \subseteq Y$ are near in the subspace descriptive proximity if and only if
their images in $Y$ are near in $\delta_\Phi$. -/
lemma rel_subspaceDescriptiveProximity_iff {Y F : Type*} {Φ : Y → F} {V : Set Y}
    {B₁ B₂ : Set V} :
    (subspaceDescriptiveProximity Φ V).Rel B₁ B₂ ↔
      (descriptiveProximity Φ).Rel (Subtype.val '' B₁) (Subtype.val '' B₂) :=
  CechProximity.rel_comap_iff

/-- The **descriptive proximal mapping space relation** on sets of maps $Y_1 \to Y_2$:
$\Gamma_1\,\delta_\Phi\,\Gamma_2$ holds whenever $B_1\,\delta_{\Phi_1}\,B_2$ implies
$\gamma(B_1)\,\delta_{\Phi_2}\,\gamma'(B_2)$ for all $\gamma \in \Gamma_1$ and
$\gamma' \in \Gamma_2$. -/
def descriptiveMapSpaceRel {Y₁ Y₂ F₁ F₂ : Type*} (Φ₁ : Y₁ → F₁) (Φ₂ : Y₂ → F₂)
    (Γ₁ Γ₂ : Set (Y₁ → Y₂)) : Prop :=
  CechProximity.descriptiveMapRel (descriptiveProximity Φ₁) (descriptiveProximity Φ₂) Γ₁ Γ₂

/-- Definitional unfolding of `descriptiveMapSpaceRel`. -/
lemma descriptiveMapSpaceRel_def {Y₁ Y₂ F₁ F₂ : Type*} (Φ₁ : Y₁ → F₁) (Φ₂ : Y₂ → F₂)
    (Γ₁ Γ₂ : Set (Y₁ → Y₂)) :
    descriptiveMapSpaceRel Φ₁ Φ₂ Γ₁ Γ₂ =
      ∀ ⦃B₁ B₂ : Set Y₁⦄, (descriptiveProximity Φ₁).Rel B₁ B₂ →
        ∀ γ ∈ Γ₁, ∀ γ' ∈ Γ₂, (descriptiveProximity Φ₂).Rel (γ '' B₁) (γ' '' B₂) := by
  rfl

/-- Characterization of `descriptiveMapSpaceRel`. -/
lemma descriptiveMapSpaceRel_iff {Y₁ Y₂ F₁ F₂ : Type*} {Φ₁ : Y₁ → F₁} {Φ₂ : Y₂ → F₂}
    {Γ₁ Γ₂ : Set (Y₁ → Y₂)} :
    descriptiveMapSpaceRel Φ₁ Φ₂ Γ₁ Γ₂ ↔
      ∀ ⦃B₁ B₂ : Set Y₁⦄, (descriptiveProximity Φ₁).Rel B₁ B₂ →
        ∀ γ ∈ Γ₁, ∀ γ' ∈ Γ₂, (descriptiveProximity Φ₂).Rel (γ '' B₁) (γ' '' B₂) := by
  rfl

/-- The **descriptive proximal mapping space** $Y_2^{Y_1}$ of all descriptive proximally
continuous maps $\beta : Y_1 \to Y_2$. -/
abbrev DpcontMap {Y₁ Y₂ F₁ F₂ : Type*} (Φ₁ : Y₁ → F₁) (Φ₂ : Y₂ → F₂) :=
  {β : Y₁ → Y₂ // IsDpcont Φ₁ Φ₂ β}

/-- The descriptive proximity relation on subsets of the descriptive proximal mapping space
$Y_2^{Y_1}$. -/
def dpcontMapRel {Y₁ Y₂ F₁ F₂ : Type*} (Φ₁ : Y₁ → F₁) (Φ₂ : Y₂ → F₂)
    (Γ₁ Γ₂ : Set (DpcontMap Φ₁ Φ₂)) : Prop :=
  descriptiveMapSpaceRel Φ₁ Φ₂ (Subtype.val '' Γ₁) (Subtype.val '' Γ₂)

/-- Definitional unfolding of `dpcontMapRel`. -/
lemma dpcontMapRel_def {Y₁ Y₂ F₁ F₂ : Type*} (Φ₁ : Y₁ → F₁) (Φ₂ : Y₂ → F₂)
    (Γ₁ Γ₂ : Set (DpcontMap Φ₁ Φ₂)) :
    dpcontMapRel Φ₁ Φ₂ Γ₁ Γ₂ =
      descriptiveMapSpaceRel Φ₁ Φ₂ (Subtype.val '' Γ₁) (Subtype.val '' Γ₂) := by
  rfl

end Papers.arxiv_2309_00634
