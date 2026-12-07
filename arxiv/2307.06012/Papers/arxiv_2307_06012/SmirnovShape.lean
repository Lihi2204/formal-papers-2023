module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel S. Gevorgyan, "Yu. M. Smirnov's
   General Equivariant Shape Theory", arXiv:2307.06012 (v4), https://arxiv.org/abs/2307.06012,
   DOI: https://doi.org/10.1016/j.topol.2013.04.015. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06012.EquivariantRetractDefs
public import Papers.arxiv_2307_06012.PseudometricQuotient
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Papers.arxiv_2307_06012.EquivariantRetractExtension

/-!
# Smirnov's Associated Inverse System and Density of $\mathrm{H}\text{-}G\text{-}\mathrm{ANR}$

This module formalizes Section 4 (lines 377–436) and Section 5 (lines 437–456,
Theorem 6) of P. S. Gevorgyan, *Yu. M. Smirnov's General Equivariant Shape Theory*
(`arXiv:2307.06012v4`), together with concrete non-vacuity verification on the continuous rotation
action of `Circle` on itself:

1. **Smirnov's index poset $\Lambda(G, X)$** (`SmirnovIndex`): pairs $(\mu, U)$ where
   $\mu \in P(X)$ is a continuous $G$-invariant pseudometric on $X$ and $U \subseteq E_\mu(X)$ is
   an open $G$-invariant neighborhood of the embedded metric quotient $j_\mu(X_\mu)$, ordered by
   $\lambda \le \lambda' \iff \mu \le \mu' \land \bar{p}_{\mu\mu'}(U') \subseteq U$, proved to be a
   nonempty directed partial order.
2. **Smirnov's $\mathrm{H}\text{-}G\text{-}\mathrm{ANR}$ inverse system**
   (`smirnovInverseSystem`, `smirnovProj`): the inverse system
   $\{X_\lambda, [p_{\lambda\lambda'}], \Lambda\}$ in `EquivariantANRCat G` and its
   canonical projections $[p_\lambda] : X \to X_\lambda$.
3. **Main Theorem (Theorem 5)** (`isAssociatedInverseSystem_smirnov`):
   Smirnov's inverse system $\{X_\lambda, [p_{\lambda\lambda'}], \Lambda\}$ in
   $\mathrm{H}\text{-}G\text{-}\mathrm{ANR}$ is associated with $X$ in the sense of Morita.
4. **Density of $\mathrm{H}\text{-}G\text{-}\mathrm{ANR}$ in
   $\mathrm{H}\text{-}G\text{-}\mathrm{TOP}$ (Section 5, Theorem 6)**
   (`isDenseSubcategory_equivariantANR`):
   `isEquivariantANRObjectProperty G` is a dense full subcategory of
   `EquivariantHomotopyCat G`.
5. **Intended-domain non-vacuity witness** (`CircleWitness.smirnov_circle_witness`):
   joint satisfaction of all standing compact-group hypotheses and nontriviality of the associated
   inverse system on the continuous non-discrete group `Circle` acting freely on `Circle`.

## Main declarations

* `Papers.arxiv_2307_06012.SmirnovIndex`: Smirnov's directed index poset $\Lambda(G, X)$ of
  pairs $(\mu, U)$.
* `Papers.arxiv_2307_06012.smirnovInverseSystem`, `Papers.arxiv_2307_06012.smirnovProj`:
  the inverse system functor `Λᵒᵖ ⥤ EquivariantANRCat G` and cone maps `X ⟶ X_λ`.
* `Papers.arxiv_2307_06012.isAssociatedInverseSystem_smirnov`: main theorem (Theorem 5)
  proving Morita's conditions $1^\circ$, $2^\circ$, and $3^\circ$.
* `Papers.arxiv_2307_06012.isDenseSubcategory_equivariantANR`: Section 5 Theorem 6 proving that
  $\mathrm{H}\text{-}G\text{-}\mathrm{ANR}$ is a dense subcategory of
  $\mathrm{H}\text{-}G\text{-}\mathrm{TOP}$.
* `Papers.arxiv_2307_06012.CircleWitness.smirnov_circle_witness`: intended-domain non-vacuity
  verification on `G = Circle`, `X = Circle`.

## Source correspondence

* Source file: `main.tex` (`arXiv:2307.06012v4`):
  * Section 4, index set $\Lambda$ and inverse system
    $\{X_\lambda, [p_{\lambda\lambda'}], \Lambda\}$ (lines 377–390):
    `SmirnovIndex`, `SmirnovIndex.instPartialOrder`, `SmirnovIndex.instIsDirectedOrder`,
    `smirnovStageMap`, `smirnovInverseSystem`, `smirnovProj`.
  * Theorem 5 (`main.tex:392-435`): `isAssociatedInverseSystem_smirnov`.
  * Section 5, Theorem 6 (lines 448–450): `isDenseSubcategory_equivariantANR`.

## Formalization Notes

Each open invariant neighborhood $U$ in `SmirnovIndex G X` is taken inside the right-shift normed
$G$-AE envelope $E_\mu(X) = C(G, M(X_\mu^+))$ from `PseudometricQuotient.lean` so that every stage
$X_\lambda = U$ is unconditionally a $G$-ANR space for arbitrary compact topological groups $G$
(see `README.md#formalization-notes`, Item 3).
-/

public section

open CategoryTheory MulAction Opposite OptimalTransport PaperLib Set TopologicalSpace Topology
open PaperLib.MulAction (RightShiftSpace)
open PaperLib.TopologicalSpace (FixedBasepoint)

noncomputable section

universe u v

namespace Papers.arxiv_2307_06012

/-! ### 1. Smirnov's Directed Index Poset $\Lambda(G, X)$ -/

section SmirnovSystem

variable (G : Type v) (X : Type u) [Group G] [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

attribute [local instance] ContinuousInvariantPseudometric.fixedBasepointMetric

/-- Smirnov's index set $\Lambda(G, X)$ consisting of pairs $\lambda = (\mu, U)$ where
$\mu \in P(X)$ is a continuous $G$-invariant pseudometric on `X` and $U \subseteq E_\mu(X)$ is an
open $G$-invariant neighborhood of the embedded quotient $j_\mu(X_\mu)$. -/
structure SmirnovIndex : Type (max u v) where
  /-- Continuous $G$-invariant pseudometric $\mu \in P(X)$. -/
  μ : ContinuousInvariantPseudometric G X
  /-- $G$-invariant neighborhood $U \subseteq E_\mu(X)$. -/
  U : SubMulAction G μ.Envelope
  /-- Openness of $U$ in $E_\mu(X)$. -/
  isOpen_U : IsOpen (U : Set μ.Envelope)
  /-- Containment $j_\mu(X_\mu) \subseteq U$. -/
  range_subset : Set.range μ.embedEquivariantMap ⊆ (U : Set μ.Envelope)

namespace SmirnovIndex

variable {G X}

@[ext]
theorem ext {k₁ k₂ : SmirnovIndex G X} (hμ : k₁.μ = k₂.μ)
    (hU : HEq k₁.U k₂.U) : k₁ = k₂ := by
  cases k₁; cases k₂
  cases hμ
  cases eq_of_heq hU
  rfl

/-- Natural order on $\Lambda(G, X)$: $\lambda \le \lambda'$ iff $\mu \le \mu'$ and
$\bar{p}_{\mu\mu'}(U') \subseteq U$. -/
instance instPartialOrder : PartialOrder (SmirnovIndex G X) where
  le k₁ k₂ := ∃ h : k₁.μ ≤ k₂.μ,
    ∀ u : k₂.U,
      ContinuousInvariantPseudometric.envelopeTransition h u.1 ∈ (k₁.U : Set k₁.μ.Envelope)
  le_refl k := ⟨le_rfl, fun u ↦ by
    rw [ContinuousInvariantPseudometric.envelopeTransition_id]
    exact u.2⟩
  le_trans k₁ k₂ k₃ := fun ⟨h₁₂, hU₁₂⟩ ⟨h₂₃, hU₂₃⟩ ↦
    ⟨h₁₂.trans h₂₃, fun u ↦ by
      have hcomp := congrArg (fun φ : EquivariantMap G k₃.μ.Envelope k₁.μ.Envelope ↦ φ u.1)
        (ContinuousInvariantPseudometric.envelopeTransition_comp h₁₂ h₂₃)
      rw [← hcomp]
      exact hU₁₂ ⟨_, hU₂₃ u⟩⟩
  le_antisymm k₁ k₂ := fun ⟨h₁₂, hU₁₂⟩ ⟨h₂₁, hU₂₁⟩ ↦ by
    have hμ : k₁.μ = k₂.μ := le_antisymm h₁₂ h₂₁
    cases k₁ with | mk μ₁ U₁ ho₁ hr₁ =>
    cases k₂ with | mk μ₂ U₂ ho₂ hr₂ =>
    dsimp at hμ
    subst hμ
    have hU : U₁ = U₂ := by
      ext z
      constructor
      · intro hz
        have h := hU₂₁ ⟨z, hz⟩
        rwa [ContinuousInvariantPseudometric.envelopeTransition_id] at h
      · intro hz
        have h := hU₁₂ ⟨z, hz⟩
        rwa [ContinuousInvariantPseudometric.envelopeTransition_id] at h
    subst hU
    rfl

@[grind =]
theorem le_iff {k₁ k₂ : SmirnovIndex G X} :
    k₁ ≤ k₂ ↔ ∃ h : k₁.μ ≤ k₂.μ,
      ∀ u : k₂.U,
        ContinuousInvariantPseudometric.envelopeTransition h u.1 ∈ (k₁.U : Set k₁.μ.Envelope) :=
  Iff.rfl

/-- Canonical base index $(\perp, \top) \in \Lambda(G, X)$. -/
@[expose] def base : SmirnovIndex G X where
  μ := ⊥
  U := ⊤
  isOpen_U := isOpen_univ
  range_subset := Set.subset_univ _

instance instInhabited : Inhabited (SmirnovIndex G X) := ⟨base⟩

/-- $\Lambda(G, X)$ is directed: any $\lambda_1, \lambda_2 \in \Lambda(G, X)$ admit the common
upper bound $(\mu_1 \sqcup \mu_2, \bar{p}_1^{-1}(U_1) \cap \bar{p}_2^{-1}(U_2))$. -/
instance instIsDirectedOrder : IsDirectedOrder (SmirnovIndex G X) where
  directed k₁ k₂ := by
    let μ := k₁.μ ⊔ k₂.μ
    let p₁ := ContinuousInvariantPseudometric.envelopeTransition (le_sup_left : k₁.μ ≤ μ)
    let p₂ := ContinuousInvariantPseudometric.envelopeTransition (le_sup_right : k₂.μ ≤ μ)
    let U_set : Set μ.Envelope := p₁ ⁻¹' (k₁.U : Set k₁.μ.Envelope) ∩
      p₂ ⁻¹' (k₂.U : Set k₂.μ.Envelope)
    have hU_open : IsOpen U_set :=
      (k₁.isOpen_U.preimage p₁.continuous).inter (k₂.isOpen_U.preimage p₂.continuous)
    have hU_inv : ∀ (g : G) (z : μ.Envelope), z ∈ U_set → g • z ∈ U_set := by
      rintro g z ⟨hz₁, hz₂⟩
      refine ⟨?_, ?_⟩
      · change p₁ (g • z) ∈ (k₁.U : Set k₁.μ.Envelope)
        rw [p₁.map_smul]
        exact k₁.U.smul_mem g hz₁
      · change p₂ (g • z) ∈ (k₂.U : Set k₂.μ.Envelope)
        rw [p₂.map_smul]
        exact k₂.U.smul_mem g hz₂
    have hrange : Set.range μ.embedEquivariantMap ⊆ U_set := by
      rintro _ ⟨q, rfl⟩
      refine ⟨?_, ?_⟩
      · have h1 := congrArg (fun φ : EquivariantMap G μ.MetricQuotient k₁.μ.Envelope ↦ φ q)
          (ContinuousInvariantPseudometric.envelopeTransition_comp_embed (le_sup_left : k₁.μ ≤ μ))
        change (p₁.comp μ.embedEquivariantMap) q ∈ (k₁.U : Set k₁.μ.Envelope)
        rw [h1]
        exact k₁.range_subset ⟨_, rfl⟩
      · have h2 := congrArg (fun φ : EquivariantMap G μ.MetricQuotient k₂.μ.Envelope ↦ φ q)
          (ContinuousInvariantPseudometric.envelopeTransition_comp_embed (le_sup_right : k₂.μ ≤ μ))
        change (p₂.comp μ.embedEquivariantMap) q ∈ (k₂.U : Set k₂.μ.Envelope)
        rw [h2]
        exact k₂.range_subset ⟨_, rfl⟩
    refine ⟨⟨μ, ⟨U_set, hU_inv⟩, hU_open, hrange⟩,
      ⟨le_sup_left, fun u ↦ u.2.1⟩, ⟨le_sup_right, fun u ↦ u.2.2⟩⟩

end SmirnovIndex

variable {G X}

/-- Every stage $X_\lambda = U \subseteq E_\mu(X)$ of Smirnov's inverse system is a $G$-ANR
space. -/
theorem isEquivariantANR_smirnovStage (k : SmirnovIndex G X) :
    IsEquivariantANR G k.U :=
  isEquivariantANR_rightShiftSpace_open k.isOpen_U

/-- Stage embedding $i_\lambda : X_\mu \to X_\lambda = U$. -/
@[expose]
def smirnovEmbedStage (k : SmirnovIndex G X) : EquivariantMap G k.μ.MetricQuotient k.U where
  toContinuousMap :=
    ⟨fun q ↦ ⟨k.μ.embedEquivariantMap q, k.range_subset ⟨q, rfl⟩⟩,
      k.μ.embedEquivariantMap.continuous.subtype_mk _⟩
  map_smul' g q := Subtype.ext (k.μ.embedEquivariantMap.map_smul g q)

@[simp, grind =]
theorem smirnovEmbedStage_coe (k : SmirnovIndex G X) (q : k.μ.MetricQuotient) :
    (smirnovEmbedStage k q : k.μ.Envelope) = k.μ.embedEquivariantMap q := rfl

/-- Canonical equivariant projection $p_\lambda = i_\lambda \circ p_\mu : X \to X_\lambda$. -/
@[expose]
def smirnovProjMap (k : SmirnovIndex G X) : EquivariantMap G X k.U :=
  (smirnovEmbedStage k).comp k.μ.quotientMap

@[simp, grind =]
theorem smirnovProjMap_coe (k : SmirnovIndex G X) (x : X) :
    (smirnovProjMap k x : k.μ.Envelope) = k.μ.embedEquivariantMap (k.μ.quotMk x) := rfl

/-- Equivariant transition map
$p_{\lambda\lambda'} = \bar{p}_{\mu\mu'}|_{U'} : X_{\lambda'} \to X_\lambda$
for $\lambda \le \lambda'$. -/
@[expose]
def smirnovStageMap {k₁ k₂ : SmirnovIndex G X} (h : k₁ ≤ k₂) : EquivariantMap G k₂.U k₁.U where
  toContinuousMap :=
    ⟨fun u ↦ ⟨ContinuousInvariantPseudometric.envelopeTransition h.1 u.1, h.2 u⟩,
      ((ContinuousInvariantPseudometric.envelopeTransition h.1).continuous.comp
        continuous_subtype_val).subtype_mk _⟩
  map_smul' g u := Subtype.ext
    ((ContinuousInvariantPseudometric.envelopeTransition h.1).map_smul g u.1)

@[simp, grind =]
theorem smirnovStageMap_coe {k₁ k₂ : SmirnovIndex G X} (h : k₁ ≤ k₂) (u : k₂.U) :
    (smirnovStageMap h u : k₁.μ.Envelope) =
      ContinuousInvariantPseudometric.envelopeTransition h.1 u.1 := rfl

@[simp, grind =]
theorem smirnovStageMap_id (k : SmirnovIndex G X) :
    smirnovStageMap (le_refl k) = EquivariantMap.id G k.U := by
  refine EquivariantMap.ext fun u ↦ Subtype.ext ?_
  change ContinuousInvariantPseudometric.envelopeTransition (le_refl k).1 u.1 = u.1
  have h1 : (le_refl k).1 = le_refl k.μ := Subsingleton.elim _ _
  rw [h1, ContinuousInvariantPseudometric.envelopeTransition_id]
  rfl

@[simp, grind =]
theorem smirnovStageMap_comp {k₁ k₂ k₃ : SmirnovIndex G X} (h₁₂ : k₁ ≤ k₂) (h₂₃ : k₂ ≤ k₃) :
    (smirnovStageMap h₁₂).comp (smirnovStageMap h₂₃) = smirnovStageMap (h₁₂.trans h₂₃) := by
  refine EquivariantMap.ext fun u ↦ Subtype.ext ?_
  change ((ContinuousInvariantPseudometric.envelopeTransition h₁₂.1).comp
    (ContinuousInvariantPseudometric.envelopeTransition h₂₃.1)) u.1 =
    ContinuousInvariantPseudometric.envelopeTransition (h₁₂.trans h₂₃).1 u.1
  rw [ContinuousInvariantPseudometric.envelopeTransition_comp]

/-- When $\mu = \mu'$ and $U' \subseteq U$, the transition $p_{\lambda\lambda'}$ is the subspace
inclusion $U' \hookrightarrow U$. -/
theorem smirnovStageMap_same_pseudometric (μ : ContinuousInvariantPseudometric G X)
    {U U' : SubMulAction G μ.Envelope} (hU : IsOpen (U : Set μ.Envelope))
    (hU' : IsOpen (U' : Set μ.Envelope))
    (hr : Set.range μ.embedEquivariantMap ⊆ (U : Set μ.Envelope))
    (hr' : Set.range μ.embedEquivariantMap ⊆ (U' : Set μ.Envelope))
    (hsub : (U' : Set μ.Envelope) ⊆ (U : Set μ.Envelope)) :
    have hle : (⟨μ, U, hU, hr⟩ : SmirnovIndex G X) ≤ ⟨μ, U', hU', hr'⟩ :=
      ⟨le_rfl, fun u ↦ by
        rw [ContinuousInvariantPseudometric.envelopeTransition_id]
        exact hsub u.2⟩
    ∀ u : U', (smirnovStageMap hle u : μ.Envelope) = u.1 := by
  intro hle u
  change ContinuousInvariantPseudometric.envelopeTransition hle.1 u.1 = u.1
  have h1 : hle.1 = le_refl μ := Subsingleton.elim _ _
  rw [h1, ContinuousInvariantPseudometric.envelopeTransition_id]
  rfl

/-- Pointwise cone compatibility $p_{\lambda\lambda'} \circ p_{\lambda'} = p_\lambda$ for
$\lambda \le \lambda'$. -/
@[simp, grind =]
theorem smirnovStageMap_comp_projMap {k₁ k₂ : SmirnovIndex G X} (h : k₁ ≤ k₂) :
    (smirnovStageMap h).comp (smirnovProjMap k₂) = smirnovProjMap k₁ := by
  refine EquivariantMap.ext fun x ↦ Subtype.ext ?_
  change ((ContinuousInvariantPseudometric.envelopeTransition h.1).comp
    k₂.μ.embedEquivariantMap) (k₂.μ.quotMk x) = k₁.μ.embedEquivariantMap (k₁.μ.quotMk x)
  rw [ContinuousInvariantPseudometric.envelopeTransition_comp_embed]
  rfl

variable (G X) in
/-- Bundled stage object `(X_λ, isEquivariantANR_smirnovStage)` in
`EquivariantANRCat.{max u v, v} G`. -/
abbrev smirnovStageObj (k : SmirnovIndex G X) : EquivariantANRCat.{max u v, v} G where
  obj := ⟨PaperLib.MulAction.TopGSpace.of G k.U⟩
  property := isEquivariantANR_smirnovStage k

variable (G X) in
/-- Smirnov's inverse system $\{X_\lambda, [p_{\lambda\lambda'}], \Lambda\}$ in the category
$\mathrm{H}\text{-}G\text{-}\mathrm{ANR}$. -/
@[expose]
def smirnovInverseSystem : (SmirnovIndex G X)ᵒᵖ ⥤ EquivariantANRCat.{max u v, v} G where
  obj k := smirnovStageObj G X (unop k)
  map {k₂ k₁} f := ObjectProperty.homMk
    (EquivariantHomotopyCat.homMk
      (X := (smirnovStageObj G X (unop k₂)).obj)
      (Y := (smirnovStageObj G X (unop k₁)).obj)
      (smirnovStageMap (leOfHom f.unop)))
  map_id k := by
    apply (isEquivariantANRObjectProperty.{max u v, v} G).hom_ext
    change EquivariantHomotopyCat.homMk
      (X := (smirnovStageObj G X (unop k)).obj)
      (Y := (smirnovStageObj G X (unop k)).obj)
      (smirnovStageMap (le_refl (unop k))) = 𝟙 _
    rw [smirnovStageMap_id]
    exact EquivariantHomotopyCat.homMk_id (smirnovStageObj G X (unop k)).obj
  map_comp {k₃ k₂ k₁} f g := by
    apply (isEquivariantANRObjectProperty.{max u v, v} G).hom_ext
    change EquivariantHomotopyCat.homMk
      (X := (smirnovStageObj G X (unop k₃)).obj)
      (Y := (smirnovStageObj G X (unop k₁)).obj)
      (smirnovStageMap (leOfHom (g.unop ≫ f.unop))) =
      EquivariantHomotopyCat.homMk
        (X := (smirnovStageObj G X (unop k₃)).obj)
        (Y := (smirnovStageObj G X (unop k₂)).obj)
        (smirnovStageMap (leOfHom f.unop)) ≫
        EquivariantHomotopyCat.homMk
          (X := (smirnovStageObj G X (unop k₂)).obj)
          (Y := (smirnovStageObj G X (unop k₁)).obj)
          (smirnovStageMap (leOfHom g.unop))
    rw [← EquivariantHomotopyCat.homMk_comp, smirnovStageMap_comp]

@[simp]
theorem smirnovInverseSystem_obj (k : SmirnovIndex G X) :
    (smirnovInverseSystem G X).obj (op k) = smirnovStageObj G X k := rfl

@[simp]
theorem smirnovInverseSystem_map {k₁ k₂ : SmirnovIndex G X} (f : k₁ ⟶ k₂) :
    (smirnovInverseSystem G X).map f.op = ObjectProperty.homMk
      (EquivariantHomotopyCat.homMk
        (X := (smirnovStageObj G X k₂).obj)
        (Y := (smirnovStageObj G X k₁).obj)
        (smirnovStageMap (leOfHom f))) := rfl

end SmirnovSystem

/-! ### 2. Main Theorem and Subcategory Density -/

section MainTheorem

variable {G : Type v} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]

private def rangeSubMulAction {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [MulAction G Y] [MulAction G Z] (e : EquivariantMap G Y Z) : SubMulAction G Z where
  carrier := Set.range e
  smul_mem' g _ hy := by
    obtain ⟨y, rfl⟩ := hy
    exact ⟨g • y, e.map_smul g y⟩

private noncomputable def rangeEquivariantHomeomorph {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [MulAction G Y] [MulAction G Z]
    (e : EquivariantMap G Y Z) (he : IsClosedEmbedding e) :
    EquivariantHomeomorph G Y (rangeSubMulAction e) where
  toHomeomorph := he.isEmbedding.toHomeomorph
  map_smul' g y := Subtype.ext (e.map_smul g y)

/-- Canonical projection morphism $[p_\lambda] : X \to X_\lambda$ in
`EquivariantHomotopyCat.{max u v, v} G` for `X : EquivariantHomotopyCat.{max u v, v} G`. -/
@[expose]
def smirnovProj (X : EquivariantHomotopyCat.{max u v, v} G)
    (k : SmirnovIndex G X.toTopGSpace) :
    X ⟶ ((smirnovInverseSystem G X.toTopGSpace).obj (op k)).obj :=
  EquivariantHomotopyCat.homMk
    (X := X) (Y := (smirnovStageObj G X.toTopGSpace k).obj)
    (smirnovProjMap k)

@[simp]
theorem smirnovProj_eq (X : EquivariantHomotopyCat.{max u v, v} G)
    (k : SmirnovIndex G X.toTopGSpace) :
    smirnovProj X k = EquivariantHomotopyCat.homMk
      (X := X) (Y := (smirnovStageObj G X.toTopGSpace k).obj)
      (smirnovProjMap k) := rfl

/-- **Main Theorem (Theorem 5)**: for any compact topological group $G$ and any $G$-space
$X$, Smirnov's inverse system $\{X_\lambda, [p_{\lambda\lambda'}], \Lambda\}$ in
$\mathrm{H}\text{-}G\text{-}\mathrm{ANR}$ is associated with $X$. -/
theorem isAssociatedInverseSystem_smirnov (X : EquivariantHomotopyCat.{max u v, v} G) :
    IsAssociatedInverseSystem (isEquivariantANRObjectProperty.{max u v, v} G) X
      (smirnovInverseSystem G X.toTopGSpace) (smirnovProj X) := by
  let XT := X.toTopGSpace
  let _ : ∀ μ : ContinuousInvariantPseudometric G XT,
      MetricSpace (FixedBasepoint μ.MetricQuotient) :=
    ContinuousInvariantPseudometric.fixedBasepointMetric
  rw [isAssociatedInverseSystem_iff]
  refine ⟨?_, ?_, ?_⟩
  · -- Condition 1°: cone compatibility [p_{λλ'}] ∘ [p_{λ'}] = [p_λ]
    intro k₁ k₂ h
    change EquivariantHomotopyCat.homMk
        (X := X) (Y := (smirnovStageObj G XT k₂).obj) (smirnovProjMap k₂) ≫
      EquivariantHomotopyCat.homMk
        (X := (smirnovStageObj G XT k₂).obj) (Y := (smirnovStageObj G XT k₁).obj)
        (smirnovStageMap h) =
      EquivariantHomotopyCat.homMk
        (X := X) (Y := (smirnovStageObj G XT k₁).obj) (smirnovProjMap k₁)
    rw [← EquivariantHomotopyCat.homMk_comp, smirnovStageMap_comp_projMap]
  · -- Condition 2°: factorization of any morphism X ⟶ Q through some stage k = (μ, U)
    intro Q f
    induction f using EquivariantHomotopyCat.hom_ind with | h f₀ =>
    let QT := Q.obj.toTopGSpace
    have hQ : IsEquivariantANR G QT := Q.property
    have : MetrizableSpace QT :=
      PaperLib.TopologicalSpace.IsEquivariantANR.metrizableSpace hQ
    have hcontQ : ContinuousSMul G QT :=
      PaperLib.TopologicalSpace.IsEquivariantANR.continuousSMul hQ
    let mQ₀ : MetricSpace QT := metrizableSpaceMetric QT
    let mQ : MetricSpace QT := @supDistMetricSpace G QT _ _ _ mQ₀ _ hcontQ
    have hIsoQ : @IsIsometricSMul G QT mQ.toPseudoEMetricSpace _ :=
      @isIsometricSMul_supDist G QT _ _ _ mQ₀.toPseudoMetricSpace _ hcontQ
    let μ : ContinuousInvariantPseudometric G XT :=
      @ContinuousInvariantPseudometric.comap G XT _ _ QT mQ _ hIsoQ f₀
    let φ : EquivariantMap G μ.MetricQuotient QT :=
      @ContinuousInvariantPseudometric.descendMap G XT _ _ _ QT mQ _ hIsoQ f₀
    have hφ_comp : φ.comp μ.quotientMap = f₀ :=
      @ContinuousInvariantPseudometric.descendMap_comp_quotientMap G XT _ _ _ QT mQ _ hIsoQ f₀
    let A := rangeSubMulAction μ.embedEquivariantMap
    have hA_cl : IsClosed (A : Set μ.Envelope) :=
      (μ.isClosedEmbedding_embedEquivariantMap).isClosed_range
    let eh := rangeEquivariantHomeomorph μ.embedEquivariantMap
      μ.isClosedEmbedding_embedEquivariantMap
    obtain ⟨U, hU_open, hAU, hExt, hExt_eq⟩ :=
      TopologicalSpace.IsEquivariantANR.exists_extension hQ hA_cl (φ.comp eh.symm.toEquivariantMap)
    let k : SmirnovIndex G XT := ⟨μ, U, hU_open, hAU⟩
    refine ⟨k, ObjectProperty.homMk
      (EquivariantHomotopyCat.homMk (X := (smirnovStageObj G XT k).obj) (Y := Q.obj) hExt), ?_⟩
    change EquivariantHomotopyCat.homMk
        (X := X) (Y := (smirnovStageObj G XT k).obj) (smirnovProjMap k) ≫
      EquivariantHomotopyCat.homMk
        (X := (smirnovStageObj G XT k).obj) (Y := Q.obj) hExt =
      EquivariantHomotopyCat.homMk (X := X) (Y := Q.obj) f₀
    rw [← EquivariantHomotopyCat.homMk_comp]
    congr 1
    ext x
    change hExt ⟨μ.embedEquivariantMap (μ.quotMk x), hAU ⟨μ.quotMk x, rfl⟩⟩ = f₀ x
    have ha : (⟨μ.embedEquivariantMap (μ.quotMk x), hAU ⟨μ.quotMk x, rfl⟩⟩ : U) =
        ⟨(eh (μ.quotMk x)).1, hAU (eh (μ.quotMk x)).2⟩ := rfl
    rw [ha, hExt_eq (eh (μ.quotMk x))]
    change φ (eh.symm (eh (μ.quotMk x))) = f₀ x
    rw [eh.symm_apply_apply]
    exact congrArg (fun ψ : EquivariantMap G XT QT ↦ ψ x) hφ_comp
  · -- Condition 3°: equalizer refinement for fk, gk : X_k ⟶ Q with [p_k] ≫ fk = [p_k] ≫ gk
    intro k Q fk gk heq
    obtain ⟨fk₀ : (smirnovStageObj G XT k).obj ⟶ Q.obj⟩ := fk
    obtain ⟨gk₀ : (smirnovStageObj G XT k).obj ⟶ Q.obj⟩ := gk
    induction fk₀ using EquivariantHomotopyCat.hom_ind with | h h₀ =>
    induction gk₀ using EquivariantHomotopyCat.hom_ind with | h h₁ =>
    change EquivariantHomotopyCat.homMk
        (X := X) (Y := (smirnovStageObj G XT k).obj) (smirnovProjMap k) ≫
      EquivariantHomotopyCat.homMk (X := (smirnovStageObj G XT k).obj) (Y := Q.obj) h₀ =
      EquivariantHomotopyCat.homMk
        (X := X) (Y := (smirnovStageObj G XT k).obj) (smirnovProjMap k) ≫
      EquivariantHomotopyCat.homMk (X := (smirnovStageObj G XT k).obj) (Y := Q.obj) h₁ at heq
    rw [← EquivariantHomotopyCat.homMk_comp, ← EquivariantHomotopyCat.homMk_comp,
      EquivariantHomotopyCat.homMk_eq_iff] at heq
    obtain ⟨F⟩ := heq
    let QT := Q.obj.toTopGSpace
    have hQ : IsEquivariantANR G QT := Q.property
    have : MetrizableSpace QT :=
      PaperLib.TopologicalSpace.IsEquivariantANR.metrizableSpace hQ
    have hcontQ : ContinuousSMul G QT :=
      PaperLib.TopologicalSpace.IsEquivariantANR.continuousSMul hQ
    let mQ₀ : MetricSpace QT := metrizableSpaceMetric QT
    let mQ : MetricSpace QT := @supDistMetricSpace G QT _ _ _ mQ₀ _ hcontQ
    have hIsoQ : @IsIsometricSMul G QT mQ.toPseudoEMetricSpace _ :=
      @isIsometricSMul_supDist G QT _ _ _ mQ₀.toPseudoMetricSpace _ hcontQ
    -- Equip C(unitInterval, QT) with the supremum metric induced by mQ and pointwise G-action
    let mCIQ : MetricSpace C(unitInterval, QT) :=
      @ContinuousMap.instMetricSpace unitInterval _ _ QT mQ
    let actCIQ : MulAction G C(unitInterval, QT) :=
      { smul := fun g γ ↦ ⟨fun t ↦ g • γ t, (continuous_const_smul g).comp γ.continuous⟩
        one_smul := fun γ ↦ by ext t; exact one_smul G (γ t)
        mul_smul := fun g₁ g₂ γ ↦ by ext t; exact mul_smul g₁ g₂ (γ t) }
    have hIsoCIQ : @IsIsometricSMul G C(unitInterval, QT) mCIQ.toPseudoEMetricSpace actCIQ.toSMul :=
      @IsIsometricSMul.mk G C(unitInterval, QT) mCIQ.toPseudoEMetricSpace actCIQ.toSMul fun g ↦
        @Isometry.of_dist_eq _ _ mCIQ.toPseudoMetricSpace mCIQ.toPseudoMetricSpace
          (@SMul.smul _ _ actCIQ.toSMul g) fun γ₁ γ₂ ↦ le_antisymm
          ((@ContinuousMap.dist_le _ _ _ _ mQ.toPseudoMetricSpace _ _ _
            (@dist_nonneg _ mCIQ.toPseudoMetricSpace γ₁ γ₂)).mpr fun t ↦ by
            have hd : @dist QT mQ.toDist (g • γ₁ t) (g • γ₂ t) =
                @dist QT mQ.toDist (γ₁ t) (γ₂ t) :=
              (@isometry_smul G QT mQ.toPseudoEMetricSpace _ hIsoQ g).dist_eq (γ₁ t) (γ₂ t)
            exact hd.trans_le
              (@ContinuousMap.dist_apply_le_dist _ _ _ _ mQ.toPseudoMetricSpace γ₁ γ₂ t))
          ((@ContinuousMap.dist_le _ _ _ _ mQ.toPseudoMetricSpace _ _ _
            (@dist_nonneg _ mCIQ.toPseudoMetricSpace
              (@SMul.smul _ _ actCIQ.toSMul g γ₁) (@SMul.smul _ _ actCIQ.toSMul g γ₂))).mpr
            fun t ↦ by
              have hd : @dist QT mQ.toDist (γ₁ t) (γ₂ t) =
                  @dist QT mQ.toDist (g • γ₁ t) (g • γ₂ t) :=
                ((@isometry_smul G QT mQ.toPseudoEMetricSpace _ hIsoQ g).dist_eq
                  (γ₁ t) (γ₂ t)).symm
              exact hd.trans_le
                (@ContinuousMap.dist_apply_le_dist _ _ _ _ mQ.toPseudoMetricSpace
                  (@SMul.smul _ _ actCIQ.toSMul g γ₁) (@SMul.smul _ _ actCIQ.toSMul g γ₂) t))
    -- Curried homotopy X → C(I, QT) is continuous and G-equivariant
    let Fswap : C(XT × unitInterval, QT) :=
      ⟨fun p ↦ F (p.2, p.1), F.continuous.comp continuous_swap⟩
    let Fhat : @EquivariantMap G XT C(unitInterval, QT) _
        mCIQ.toUniformSpace.toTopologicalSpace _ actCIQ.toSMul :=
      @EquivariantMap.mk G XT C(unitInterval, QT) _
        mCIQ.toUniformSpace.toTopologicalSpace _ actCIQ.toSMul
        Fswap.curry fun g x ↦ ContinuousMap.ext fun t ↦ F.map_smul t g x
    let μF : ContinuousInvariantPseudometric G XT :=
      @ContinuousInvariantPseudometric.comap G XT _ _ C(unitInterval, QT)
        mCIQ actCIQ.toSMul hIsoCIQ Fhat
    let μ' : ContinuousInvariantPseudometric G XT := k.μ ⊔ μF
    have hμμ' : k.μ ≤ μ' := le_sup_left
    have hμFμ' : μF ≤ μ' := le_sup_right
    -- Descend Fhat along X_{μ'} → X_{μF} → C(I, QT)
    let ψ : @EquivariantMap G μ'.MetricQuotient C(unitInterval, QT) _
        mCIQ.toUniformSpace.toTopologicalSpace _ actCIQ.toSMul :=
      (@ContinuousInvariantPseudometric.descendMap G XT _ _ _ C(unitInterval, QT)
        mCIQ actCIQ hIsoCIQ Fhat).comp (ContinuousInvariantPseudometric.transitionMap hμFμ')
    have hψ_quot : ∀ x : XT, ψ (μ'.quotMk x) = Fswap.curry x := fun x ↦ by
      change (@ContinuousInvariantPseudometric.descendMap G XT _ _ _ C(unitInterval, QT)
        mCIQ actCIQ hIsoCIQ Fhat) (ContinuousInvariantPseudometric.transitionMap hμFμ'
          (μ'.quotMk x)) = Fswap.curry x
      rw [ContinuousInvariantPseudometric.transitionMap_quotMk]
      exact @ContinuousInvariantPseudometric.descendMap_quotMk G XT _ _ _ C(unitInterval, QT)
        mCIQ actCIQ hIsoCIQ Fhat x
    -- Form open invariant U₀ = p̄_{μμ'}⁻¹(U) ⊆ E_{μ'}(X)
    let p_env := ContinuousInvariantPseudometric.envelopeTransition hμμ'
    let U₀ : SubMulAction G μ'.Envelope :=
      { carrier := p_env ⁻¹' (k.U : Set k.μ.Envelope)
        smul_mem' := fun g z hz ↦ by
          change p_env (g • z) ∈ (k.U : Set k.μ.Envelope)
          rw [p_env.map_smul]
          exact k.U.smul_mem g hz }
    have hU₀_open : IsOpen (U₀ : Set μ'.Envelope) := k.isOpen_U.preimage p_env.continuous
    have hrange_U₀ : Set.range μ'.embedEquivariantMap ⊆ (U₀ : Set μ'.Envelope) := by
      rintro _ ⟨q, rfl⟩
      change (p_env.comp μ'.embedEquivariantMap) q ∈ (k.U : Set k.μ.Envelope)
      rw [ContinuousInvariantPseudometric.envelopeTransition_comp_embed]
      exact k.range_subset ⟨_, rfl⟩
    let k₀ : SmirnovIndex G XT := ⟨μ', U₀, hU₀_open, hrange_U₀⟩
    have hkk₀ : k ≤ k₀ := ⟨hμμ', fun u ↦ u.2⟩
    let f_U₀ : EquivariantMap G U₀ QT := h₀.comp (smirnovStageMap hkk₀)
    let g_U₀ : EquivariantMap G U₀ QT := h₁.comp (smirnovStageMap hkk₀)
    -- Closed invariant subset A' = range (smirnovEmbedStage k₀) ⊆ U₀
    let j₀ : EquivariantMap G μ'.MetricQuotient U₀ := smirnovEmbedStage k₀
    have hj₀_cl : IsClosedEmbedding j₀ := by
      refine IsClosedEmbedding.of_continuous_injective_isClosedMap j₀.continuous
        (fun q₁ q₂ hq ↦ μ'.isClosedEmbedding_embedEquivariantMap.injective
          (congrArg Subtype.val hq)) fun s hs ↦ ?_
      have himg : j₀ '' s = Subtype.val ⁻¹' (μ'.embedEquivariantMap '' s) := by
        ext u
        constructor
        · rintro ⟨q, hqs, rfl⟩
          exact ⟨q, hqs, rfl⟩
        · rintro ⟨q, hqs, hqu⟩
          exact ⟨q, hqs, Subtype.ext hqu⟩
      rw [himg]
      exact (μ'.isClosedEmbedding_embedEquivariantMap.isClosedMap s hs).preimage
        continuous_subtype_val
    let A' := rangeSubMulAction j₀
    have hA'_cl : IsClosed (A' : Set U₀) := hj₀_cl.isClosed_range
    let eh' := rangeEquivariantHomeomorph j₀ hj₀_cl
    -- Equivariant homotopy H_Q : I × X_{μ'} → QT between f_U₀ ∘ j₀ and g_U₀ ∘ j₀
    let H_Q_fun : unitInterval × μ'.MetricQuotient → QT := fun p ↦ ψ p.2 p.1
    have hH_Q_cont : Continuous H_Q_fun := by
      have h_eval : Continuous (fun p : C(unitInterval, QT) × unitInterval ↦ p.1 p.2) :=
        continuous_eval
      exact h_eval.comp (ψ.continuous.comp continuous_snd |>.prodMk continuous_fst)
    have h_f_j₀ : ∀ q : μ'.MetricQuotient, H_Q_fun (0, q) = (f_U₀.comp j₀) q := by
      intro q
      obtain ⟨x, rfl⟩ := μ'.quotMk_surjective q
      change ψ (μ'.quotMk x) 0 = h₀ (smirnovStageMap hkk₀ (smirnovEmbedStage k₀ (μ'.quotMk x)))
      rw [hψ_quot]
      have hstage : smirnovStageMap hkk₀ (smirnovEmbedStage k₀ (μ'.quotMk x)) =
          smirnovProjMap k x :=
        congrArg (fun φ : EquivariantMap G XT k.U ↦ φ x) (smirnovStageMap_comp_projMap hkk₀)
      rw [hstage]
      exact F.apply_zero x
    have h_g_j₀ : ∀ q : μ'.MetricQuotient, H_Q_fun (1, q) = (g_U₀.comp j₀) q := by
      intro q
      obtain ⟨x, rfl⟩ := μ'.quotMk_surjective q
      change ψ (μ'.quotMk x) 1 = h₁ (smirnovStageMap hkk₀ (smirnovEmbedStage k₀ (μ'.quotMk x)))
      rw [hψ_quot]
      have hstage : smirnovStageMap hkk₀ (smirnovEmbedStage k₀ (μ'.quotMk x)) =
          smirnovProjMap k x :=
        congrArg (fun φ : EquivariantMap G XT k.U ↦ φ x) (smirnovStageMap_comp_projMap hkk₀)
      rw [hstage]
      exact F.apply_one x
    have h_smul_Q : ∀ (t : unitInterval) (g : G) (q : μ'.MetricQuotient),
        H_Q_fun (t, g • q) = g • H_Q_fun (t, q) := fun t g q ↦ by
      change ψ (g • q) t = g • ψ q t
      have hgs := ψ.map_smul g q
      exact congrArg (fun γ : C(unitInterval, QT) ↦ γ t) hgs
    let H_A' : EquivariantHomotopy (f_U₀.comp (PaperLib.EquivariantMap.subtypeVal G A'))
        (g_U₀.comp (PaperLib.EquivariantMap.subtypeVal G A')) :=
      { toFun := fun p ↦ H_Q_fun (p.1, eh'.symm p.2)
        continuous_toFun := hH_Q_cont.comp
          (continuous_fst.prodMk (eh'.symm.continuous.comp continuous_snd))
        map_zero_left := fun a ↦ by
          change H_Q_fun (0, eh'.symm a) = f_U₀ a.1
          rw [h_f_j₀ (eh'.symm a)]
          change f_U₀ (j₀ (eh'.symm a)) = f_U₀ a.1
          have hj : j₀ (eh'.symm a) = a.1 := congrArg Subtype.val (eh'.apply_symm_apply a)
          rw [hj]
        map_one_left := fun a ↦ by
          change H_Q_fun (1, eh'.symm a) = g_U₀ a.1
          rw [h_g_j₀ (eh'.symm a)]
          change g_U₀ (j₀ (eh'.symm a)) = g_U₀ a.1
          have hj : j₀ (eh'.symm a) = a.1 := congrArg Subtype.val (eh'.apply_symm_apply a)
          rw [hj]
        prop' := fun t g a ↦ by
          change H_Q_fun (t, eh'.symm (g • a)) = g • H_Q_fun (t, eh'.symm a)
          rw [eh'.symm.map_smul, h_smul_Q] }
    -- Apply Theorem 1 (equivariant homotopy extension on closed invariant A' ⊆ U₀)
    have : MetrizableSpace U₀ := IsEmbedding.subtypeVal.metrizableSpace
    obtain ⟨V₀, hV₀_open, hA'V₀, Htilde, -⟩ :=
      TopologicalSpace.IsEquivariantANR.exists_equivariantHomotopy_restrict
        hQ hA'_cl f_U₀ g_U₀ H_A'
    -- Push V₀ ⊆ U₀ forward to an open invariant subset V ⊆ E_{μ'}(X)
    let V_set : Set μ'.Envelope := Subtype.val '' (V₀ : Set U₀)
    have hV_open : IsOpen V_set := hU₀_open.isOpenMap_subtype_val _ hV₀_open
    have hV_inv : ∀ (g : G) (z : μ'.Envelope), z ∈ V_set → g • z ∈ V_set := by
      rintro g _ ⟨u, hu, rfl⟩
      exact ⟨g • u, V₀.smul_mem g hu, rfl⟩
    have hrange_V : Set.range μ'.embedEquivariantMap ⊆ V_set := by
      rintro _ ⟨q, rfl⟩
      exact ⟨j₀ q, hA'V₀ ⟨q, rfl⟩, rfl⟩
    let k' : SmirnovIndex G XT := ⟨μ', ⟨V_set, hV_inv⟩, hV_open, hrange_V⟩
    have hVU₀ : ∀ v : k'.U, v.1 ∈ (U₀ : Set μ'.Envelope) := fun v ↦ by
      obtain ⟨u, -, huv⟩ := v.2
      exact huv ▸ u.2
    have hkk' : k ≤ k' := ⟨hμμ', fun v ↦ hVU₀ v⟩
    have hVV₀ : ∀ v : k'.U, (⟨v.1, hVU₀ v⟩ : U₀) ∈ (V₀ : Set U₀) := fun v ↦ by
      obtain ⟨u, hu, huv⟩ := v.2
      have hueq : (⟨v.1, hVU₀ v⟩ : U₀) = u := Subtype.ext huv.symm
      exact hueq ▸ hu
    let ιV : EquivariantMap G k'.U V₀ :=
      { toContinuousMap :=
          ⟨fun v ↦ ⟨⟨v.1, hVU₀ v⟩, hVV₀ v⟩,
            ((continuous_subtype_val.subtype_mk hVU₀).subtype_mk hVV₀)⟩
        map_smul' := fun _ _ ↦ rfl }
    have hf_comp : h₀.comp (smirnovStageMap hkk') =
        (f_U₀.comp (PaperLib.EquivariantMap.subtypeVal G V₀)).comp ιV := by
      ext v; rfl
    have hg_comp : h₁.comp (smirnovStageMap hkk') =
        (g_U₀.comp (PaperLib.EquivariantMap.subtypeVal G V₀)).comp ιV := by
      ext v; rfl
    refine ⟨k', hkk', ?_⟩
    apply (isEquivariantANRObjectProperty.{max u v, v} G).hom_ext
    change EquivariantHomotopyCat.homMk
        (X := (smirnovStageObj G XT k').obj) (Y := (smirnovStageObj G XT k).obj)
        (smirnovStageMap hkk') ≫
      EquivariantHomotopyCat.homMk (X := (smirnovStageObj G XT k).obj) (Y := Q.obj) h₀ =
      EquivariantHomotopyCat.homMk
        (X := (smirnovStageObj G XT k').obj) (Y := (smirnovStageObj G XT k).obj)
        (smirnovStageMap hkk') ≫
      EquivariantHomotopyCat.homMk (X := (smirnovStageObj G XT k).obj) (Y := Q.obj) h₁
    rw [← EquivariantHomotopyCat.homMk_comp, ← EquivariantHomotopyCat.homMk_comp,
      EquivariantHomotopyCat.homMk_eq_iff, hf_comp, hg_comp]
    exact ⟨Htilde.compRight ιV⟩

end MainTheorem

/-- **Section 5, Theorem 6**: for any compact topological group $G$, the full subcategory
$\mathrm{H}\text{-}G\text{-}\mathrm{ANR}$ is a dense subcategory of
$\mathrm{H}\text{-}G\text{-}\mathrm{TOP}$. -/
theorem isDenseSubcategory_equivariantANR (G : Type v) [Group G] [TopologicalSpace G]
    [CompactSpace G] [IsTopologicalGroup G] :
    IsDenseSubcategory.{max u v} (isEquivariantANRObjectProperty.{max u v, v} G) := by
  rw [ObjectProperty.isDenseSubcategory_iff]
  intro X
  exact ⟨SmirnovIndex G X.toTopGSpace, inferInstance, inferInstance, inferInstance,
    smirnovInverseSystem G X.toTopGSpace, smirnovProj X,
    isAssociatedInverseSystem_smirnov X⟩

/-! ### 3. Concrete Non-Vacuity Witness on the Rotation Action of `Circle` -/

namespace CircleWitness

/-- Bundled `EquivariantHomotopyCat Circle` object for `Circle` acting freely on itself by left
multiplication. -/
@[expose]
def circleObj : EquivariantHomotopyCat.{0, 0} Circle :=
  ⟨PaperLib.MulAction.TopGSpace.of Circle Circle⟩

@[simp]
theorem circleObj_toTopGSpace :
    circleObj.toTopGSpace = PaperLib.MulAction.TopGSpace.of Circle Circle := rfl

/-- Open `Circle`-invariant subset of nowhere-vanishing continuous real-valued functions in
`RightShiftSpace Circle ℝ`. -/
@[expose]
def nowhereVanishingSub : SubMulAction Circle (RightShiftSpace Circle ℝ) where
  carrier := {φ : RightShiftSpace Circle ℝ | ∀ g : Circle, φ g ≠ 0}
  smul_mem' h _ hφ g := hφ (g * h)

theorem mem_nowhereVanishingSub (φ : RightShiftSpace Circle ℝ) :
    φ ∈ (nowhereVanishingSub : Set (RightShiftSpace Circle ℝ)) ↔ ∀ g : Circle, φ g ≠ 0 :=
  Iff.rfl

/-- `nowhereVanishingSub` is open in `RightShiftSpace Circle ℝ`. -/
theorem isOpen_nowhereVanishingSub :
    IsOpen (nowhereVanishingSub : Set (RightShiftSpace Circle ℝ)) := by
  rw [Metric.isOpen_iff]
  intro φ hφ
  have hpos : ∀ g : Circle, 0 < |φ g| := fun g ↦ abs_pos.mpr (hφ g)
  obtain ⟨g₀, -, hg₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_abs.comp φ.toContinuousMap.continuous).continuousOn
  have hmin : 0 < |φ g₀| := hpos g₀
  refine ⟨|φ g₀| / 2, half_pos hmin, fun ψ hψ g ↦ ?_⟩
  have hd : dist (ψ g) (φ g) < |φ g₀| / 2 :=
    (ContinuousMap.dist_apply_le_dist g).trans_lt
      (by simpa [RightShiftSpace.dist_toContinuousMap] using Metric.mem_ball.mp hψ)
  rw [Real.dist_eq] at hd
  have hle : |φ g₀| ≤ |φ g| := hg₀ (Set.mem_univ g)
  intro hψ0
  rw [hψ0, zero_sub, abs_neg] at hd
  linarith

/-- `nowhereVanishingSub` is a `Circle`-ANR space. -/
theorem isEquivariantANR_nowhereVanishingSub :
    IsEquivariantANR Circle nowhereVanishingSub :=
  isEquivariantANR_rightShiftSpace_open isOpen_nowhereVanishingSub

/-- Infinite-dimensional `Circle`-ANR object `nowhereVanishingSub` in
`EquivariantANRCat.{0, 0} Circle`. -/
@[expose]
def nowhereVanishingANR : EquivariantANRCat.{0, 0} Circle where
  obj := ⟨PaperLib.MulAction.TopGSpace.of Circle nowhereVanishingSub⟩
  property := isEquivariantANR_nowhereVanishingSub

@[simp]
theorem nowhereVanishingANR_obj :
    nowhereVanishingANR.obj = ⟨PaperLib.MulAction.TopGSpace.of Circle nowhereVanishingSub⟩ :=
  rfl

/-- **Intended-domain non-vacuity verification**: on the non-discrete compact Lie group `Circle`
acting freely by rotations on `Circle`, `circleObj` has a nontrivial hom-set into the
infinite-dimensional `Circle`-ANR target `nowhereVanishingANR`, and satisfies both
`isAssociatedInverseSystem_smirnov` and `isDenseSubcategory_equivariantANR`. -/
theorem smirnov_circle_witness :
    Nontrivial Circle ∧
      ¬ DiscreteTopology Circle ∧
      IsFreeAction Circle Circle ∧
      Nontrivial (circleObj ⟶ nowhereVanishingANR.obj) ∧
      IsAssociatedInverseSystem (isEquivariantANRObjectProperty.{0, 0} Circle) circleObj
        (smirnovInverseSystem Circle circleObj.toTopGSpace) (smirnovProj circleObj) ∧
      IsDenseSubcategory.{0} (isEquivariantANRObjectProperty.{0, 0} Circle) := by
  refine ⟨⟨1, -1, (Circle.neg_ne_self (1 : Circle)).symm⟩, ?_, isFreeAction_self Circle, ?_,
    isAssociatedInverseSystem_smirnov circleObj, isDenseSubcategory_equivariantANR Circle⟩
  · -- Circle is connected and nontrivial, hence not discrete
    intro hdisc
    have : ConnectedSpace Circle := inferInstance
    let f : Circle → Bool := fun z ↦ by classical exact if z = 1 then true else false
    have hf_cont : Continuous f := continuous_of_discreteTopology
    have hconn : (Set.range f).Subsingleton :=
      (isPreconnected_range hf_cont).subsingleton
    have ht : true ∈ Set.range f := ⟨1, by classical simp [f]⟩
    have hf_m1 : false ∈ Set.range f :=
      ⟨-1, by classical simp [f, Circle.neg_ne_self (1 : Circle)]⟩
    exact Bool.noConfusion (hconn ht hf_m1)
  · -- Constant functions +1 and -1 in nowhereVanishingSub define distinct homotopy classes
    let φPos : RightShiftSpace Circle ℝ := ⟨ContinuousMap.const Circle (1 : ℝ)⟩
    let φNeg : RightShiftSpace Circle ℝ := ⟨ContinuousMap.const Circle (-1 : ℝ)⟩
    have hPos_mem : φPos ∈ (nowhereVanishingSub : Set (RightShiftSpace Circle ℝ)) :=
      fun _ ↦ one_ne_zero
    have hNeg_mem : φNeg ∈ (nowhereVanishingSub : Set (RightShiftSpace Circle ℝ)) :=
      fun _ ↦ neg_ne_zero.mpr one_ne_zero
    have hPos_fix : ∀ g : Circle, g • (⟨φPos, hPos_mem⟩ : nowhereVanishingSub) =
        ⟨φPos, hPos_mem⟩ := fun _ ↦ Subtype.ext (RightShiftSpace.ext fun _ ↦ rfl)
    have hNeg_fix : ∀ g : Circle, g • (⟨φNeg, hNeg_mem⟩ : nowhereVanishingSub) =
        ⟨φNeg, hNeg_mem⟩ := fun _ ↦ Subtype.ext (RightShiftSpace.ext fun _ ↦ rfl)
    let cPos : EquivariantMap Circle circleObj.toTopGSpace nowhereVanishingANR.obj.toTopGSpace :=
      EquivariantMap.constOfFixed Circle Circle
        (Y := nowhereVanishingANR.obj.toTopGSpace) ⟨φPos, hPos_mem⟩ hPos_fix
    let cNeg : EquivariantMap Circle circleObj.toTopGSpace nowhereVanishingANR.obj.toTopGSpace :=
      EquivariantMap.constOfFixed Circle Circle
        (Y := nowhereVanishingANR.obj.toTopGSpace) ⟨φNeg, hNeg_mem⟩ hNeg_fix
    refine ⟨⟨EquivariantHomotopyCat.homMk (X := circleObj) (Y := nowhereVanishingANR.obj) cPos,
      EquivariantHomotopyCat.homMk (X := circleObj) (Y := nowhereVanishingANR.obj) cNeg, ?_⟩⟩
    intro heq
    rw [EquivariantHomotopyCat.homMk_eq_iff] at heq
    obtain ⟨H⟩ := heq
    let z₀ : circleObj.toTopGSpace := (1 : Circle)
    let pathR : ℝ → ℝ := fun t ↦ (H (Set.projIcc 0 1 zero_le_one t, z₀)).1 1
    have hpathR_cont : Continuous pathR :=
      RightShiftSpace.evalOne.continuous.comp
        (continuous_subtype_val.comp (H.continuous.comp
          ((continuous_projIcc).prodMk continuous_const)))
    have h0 : pathR 0 = 1 := by
      have hp0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 :=
        Set.projIcc_of_le_left zero_le_one le_rfl
      change (H (Set.projIcc 0 1 zero_le_one 0, z₀)).1 1 = 1
      rw [hp0, H.apply_zero z₀]
      rfl
    have h1 : pathR 1 = -1 := by
      have hp1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 :=
        Set.projIcc_of_right_le zero_le_one le_rfl
      change (H (Set.projIcc 0 1 zero_le_one 1, z₀)).1 1 = -1
      rw [hp1, H.apply_one z₀]
      rfl
    have hmem0 : (0 : ℝ) ∈ Set.Icc (pathR 1) (pathR 0) := by
      rw [h1, h0]
      exact ⟨by norm_num, by norm_num⟩
    obtain ⟨t, -, ht0⟩ := intermediate_value_Icc' zero_le_one hpathR_cont.continuousOn hmem0
    exact (H (Set.projIcc 0 1 zero_le_one t, z₀)).2 1 ht0

end CircleWitness

end Papers.arxiv_2307_06012
