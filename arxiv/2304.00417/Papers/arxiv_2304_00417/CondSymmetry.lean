module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Feldman, "On a characterization of
   shifts of Haar distributions on compact open subgroups of a compact Abelian group",
   arXiv:2304.00417v1, https://arxiv.org/abs/2304.00417. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2304_00417.HarmonicAnalysis
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Conditional Symmetry of Linear Forms, Subgroup/Quotient Duality, and Shift Recovery

This module continues `Papers.arxiv_2304_00417.HarmonicAnalysis` and develops under standard
Lean axioms the conditional-symmetry characterization via `ProbabilityTheory.condDistrib`,
automorphism invariance of subgroups and quotients, localization to the annihilator of
$\{y \in \widehat{X} : \hat{\mu}(y) = 1\}$, shift recovery from $\mu * \bar{\mu} = m_K$, and the
conditional-symmetry criterion for subgroup Haar distributions (`arXiv:2304.00417v1`).

## Main declarations

* `Papers.arxiv_2304_00417.IsSymmetricCondDistrib`,
  `Papers.arxiv_2304_00417.isSymmetricCondDistrib_iff_map_prod_eq`: symmetry of regular
  conditional distributions via `ProbabilityTheory.condDistrib` and joint-law negation invariance.
* `Papers.arxiv_2304_00417.CharFunFunctionalEq`,
  `Papers.arxiv_2304_00417.isSymmetricCondDistrib_linearForms_iff`: the characteristic-function
  functional equation $\hat{\mu}_1(u + v)\,\hat{\mu}_2(u + \tilde{\alpha}v) =
  \hat{\mu}_1(u - v)\,\hat{\mu}_2(u - \tilde{\alpha}v)$ characterizing conditional symmetry of
  $L_2 = \xi_1 + \alpha\xi_2$ given $L_1 = \xi_1 + \xi_2$.
* `Papers.arxiv_2304_00417.map_aut_eq_iff_annihilatorDual`,
  `Papers.arxiv_2304_00417.quotientAut`, `Papers.arxiv_2304_00417.restrictAut`,
  `Papers.arxiv_2304_00417.lcaCharFun_map_quotientMk`: automorphism invariance of closed
  subgroups and annihilators, induced quotient/subgroup automorphisms, and quotient characteristic
  functions.
* `Papers.arxiv_2304_00417.charFunOneSubgroup`,
  `Papers.arxiv_2304_00417.support_subset_annihilatorPrimal_charFunOneSubgroup`,
  `Papers.arxiv_2304_00417.charFunOneSubgroup_comap_eq_bot`: the closed subgroup
  $E = \{y \in \widehat{X} : \hat{\mu}(y) = 1\}$, support containment in $G = A(X, E)$, and
  triviality of $\{y \in \widehat{G} : \widehat{\mu|_G}(y) = 1\}$.
* `Papers.arxiv_2304_00417.exists_eq_subgroupHaar_conv_dirac`,
  `Papers.arxiv_2304_00417.isSymmetricCondDistrib_subgroupHaar_iff`: shift recovery
  $\mu * \bar{\mu} = m_K \implies \mu = m_K * E_x$, and the subgroup Haar conditional-symmetry
  criterion $K \subseteq (I + \alpha)^{-1}(I - \alpha)(K)$.

## Source correspondence

* Section 2 (`arXiv:2304.00417v1`, lines 211–235, 281–296): `IsSymmetricCondDistrib`,
  `CharFunFunctionalEq` (Eq. (3)), `isSymmetricCondDistrib_linearForms_iff`,
  `map_aut_eq_iff_annihilatorDual`, `quotientAut`, `lcaCharFun_map_quotientMk`,
  `charFunOneSubgroup`, `support_subset_annihilatorPrimal_charFunOneSubgroup`,
  `charFunOneSubgroup_comap_eq_bot`, `exists_eq_subgroupHaar_conv_dirac`.
* Section 3 (`arXiv:2304.00417v1`, lines 461–466): `isSymmetricCondDistrib_subgroupHaar_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ComplexConjugate ENNReal MeasureTheory NNReal Pointwise ProbabilityTheory Topology

namespace Papers.arxiv_2304_00417

/-! ### 1. Conditional Symmetry via `ProbabilityTheory.condDistrib` & Joint-Law Equivalence -/

scoped instance (priority := 100) instPolishSpaceOfLCA (X : Type*) [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X]
    [SecondCountableTopology X] : PolishSpace X :=
  polishSpace_of_lca X

scoped instance instSecondCountableTopologyAddSubgroup {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [SecondCountableTopology X] (G : AddSubgroup X) :
    SecondCountableTopology G :=
  TopologicalSpace.secondCountableTopology_induced G X (↑)

/-- The regular conditional distribution of $Y$ given $X$ on $(\Omega, P)$ is **symmetric**
if for $(P \circ X^{-1})$-almost every $x$, the conditional probability distribution
`condDistrib Y X P x` is invariant under reflection $y \mapsto -y$. -/
def IsSymmetricCondDistrib {Ω F E : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
    [AddCommGroup E] [MeasurableSpace E] [StandardBorelSpace E]
    (Y : Ω → E) (X : Ω → F) (P : Measure Ω) [IsFiniteMeasure P] : Prop :=
  ∀ᵐ x ∂(P.map X), reflectMeasure (condDistrib Y X P x) = condDistrib Y X P x

lemma isSymmetricCondDistrib_def {Ω F E : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
    [AddCommGroup E] [MeasurableSpace E] [StandardBorelSpace E]
    (Y : Ω → E) (X : Ω → F) (P : Measure Ω) [IsFiniteMeasure P] :
    IsSymmetricCondDistrib Y X P ↔
      ∀ᵐ x ∂(P.map X), reflectMeasure (condDistrib Y X P x) = condDistrib Y X P x :=
  Iff.rfl

/-- Joint-law characterization of conditional symmetry for a.e.-measurable random variables:
`IsSymmetricCondDistrib L₂ L₁ P` holds if and only if $(L_1, -L_2)$ and $(L_1, L_2)$ have the same
joint distribution under $P$. -/
theorem isSymmetricCondDistrib_iff_map_prod_eq_of_aemeasurable {Ω Z X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Z] [AddCommGroup X] [MeasurableSpace X] [MeasurableNeg X]
    [StandardBorelSpace X] {L₁ : Ω → Z} {L₂ : Ω → X} {P : Measure Ω} [IsFiniteMeasure P]
    (hL₁ : AEMeasurable L₁ P) (hL₂ : AEMeasurable L₂ P) :
    IsSymmetricCondDistrib L₂ L₁ P ↔
      P.map (fun ω ↦ (L₁ ω, -L₂ ω)) = P.map (fun ω ↦ (L₁ ω, L₂ ω)) := by
  have hneg : Measurable (Neg.neg : X → X) := measurable_neg
  have hcomp : (P.map L₁) ⊗ₘ (condDistrib L₂ L₁ P).map Neg.neg =
      P.map (fun ω ↦ (L₁ ω, -L₂ ω)) := by
    have hae := condDistrib_comp hL₁ hL₂ hneg
    rw [← Measure.compProd_congr hae, compProd_map_condDistrib hL₁ (hneg.comp_aemeasurable hL₂)]
    rfl
  have hae_iff : IsSymmetricCondDistrib L₂ L₁ P ↔
      condDistrib L₂ L₁ P =ᵐ[P.map L₁] (condDistrib L₂ L₁ P).map Neg.neg := by
    rw [isSymmetricCondDistrib_def]
    refine eventually_congr (Eventually.of_forall fun z ↦ ?_)
    rw [Kernel.map_apply _ hneg, reflectMeasure_def, eq_comm]
  rw [hae_iff, condDistrib_ae_eq_iff_measure_eq_compProd hL₁ hL₂, hcomp, eq_comm]

/-- Joint-law characterization of conditional symmetry: the regular conditional distribution of
$L_2$ given $L_1$ is symmetric if and only if $(L_1, -L_2)$ and $(L_1, L_2)$ have the same joint
distribution under $P$. -/
theorem isSymmetricCondDistrib_iff_map_prod_eq {Ω Z X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Z] [AddCommGroup X] [MeasurableSpace X] [MeasurableNeg X]
    [StandardBorelSpace X] {L₁ : Ω → Z} {L₂ : Ω → X} {P : Measure Ω} [IsFiniteMeasure P]
    (hL₁ : Measurable L₁) (hL₂ : Measurable L₂) :
    IsSymmetricCondDistrib L₂ L₁ P ↔
      P.map (fun ω ↦ (L₁ ω, -L₂ ω)) = P.map (fun ω ↦ (L₁ ω, L₂ ω)) :=
  isSymmetricCondDistrib_iff_map_prod_eq_of_aemeasurable hL₁.aemeasurable hL₂.aemeasurable

/-! ### 2. Characteristic-Function Functional Equation and Conditional Symmetry of Linear Forms -/

/-- Feldman's characteristic-function functional equation
$\hat{\mu}_1(u + v)\,\hat{\mu}_2(u + \tilde{\alpha}v) =
\hat{\mu}_1(u - v)\,\hat{\mu}_2(u - \tilde{\alpha}v)$ for all $u, v \in \widehat{X}$. -/
@[expose]
def CharFunFunctionalEq {X : Type*} [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X]
    (α : X ≃ₜ+ X) (μ₁ μ₂ : Measure X) : Prop :=
  ∀ u v : DualGroup X,
    lcaCharFun μ₁ (u + v) * lcaCharFun μ₂ (u + adjointAut α v) =
      lcaCharFun μ₁ (u - v) * lcaCharFun μ₂ (u - adjointAut α v)

lemma charFunFunctionalEq_def {X : Type*} [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X]
    (α : X ≃ₜ+ X) (μ₁ μ₂ : Measure X) :
    CharFunFunctionalEq α μ₁ μ₂ ↔
      ∀ u v : DualGroup X,
        lcaCharFun μ₁ (u + v) * lcaCharFun μ₂ (u + adjointAut α v) =
          lcaCharFun μ₁ (u - v) * lcaCharFun μ₂ (u - adjointAut α v) :=
  Iff.rfl

/-- Characteristic function of a product measure $\mu \times \nu$ evaluated at a product character
$(y, z) \in \widehat{X} \times \widehat{Z}$. -/
theorem lcaCharFun_prod {X Z : Type*} [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X]
    [AddCommGroup Z] [TopologicalSpace Z] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Z) [SFinite μ] [SFinite ν] (q : DualGroup X × DualGroup Z) :
    lcaCharFun (μ.prod ν) ((dualProdEquiv X Z).symm q) = lcaCharFun μ q.1 * lcaCharFun ν q.2 := by
  rw [lcaCharFun_def, lcaCharFun_def, lcaCharFun_def]
  have heq : (fun p : X × Z ↦ (charPair p ((dualProdEquiv X Z).symm q) : ℂ)) =
      fun p : X × Z ↦ (charPair p.1 q.1 : ℂ) * (charPair p.2 q.2 : ℂ) := by
    ext p
    rw [charPair_dualProdEquiv_symm, Circle.coe_mul]
  rw [heq]
  exact integral_prod_mul (fun x : X ↦ (charPair x q.1 : ℂ)) (fun z : Z ↦ (charPair z q.2 : ℂ))

/-- Characteristic-function characterization of conditional symmetry of the linear form
$L_2 = \xi_1 + \alpha\xi_2$ given $L_1 = \xi_1 + \xi_2$ for independent $X$-valued random variables
$\xi_1, \xi_2$ on a second-countable locally compact Hausdorff Abelian group $X$. -/
theorem isSymmetricCondDistrib_linearForms_iff {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (α : X ≃ₜ+ X)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ₁ ξ₂ : Ω → X} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂) (hindep : IndepFun ξ₁ ξ₂ P) :
    IsSymmetricCondDistrib (fun ω ↦ ξ₁ ω + α (ξ₂ ω)) (fun ω ↦ ξ₁ ω + ξ₂ ω) P ↔
      ∀ u v : DualGroup X,
        lcaCharFun (P.map ξ₁) (u + v) * lcaCharFun (P.map ξ₂) (u + adjointAut α v) =
          lcaCharFun (P.map ξ₁) (u - v) * lcaCharFun (P.map ξ₂) (u - adjointAut α v) := by
  let L₁ : Ω → X := fun ω ↦ ξ₁ ω + ξ₂ ω
  let L₂ : Ω → X := fun ω ↦ ξ₁ ω + α (ξ₂ ω)
  have hL₁ : Measurable L₁ := hξ₁.add hξ₂
  have hL₂ : Measurable L₂ := hξ₁.add (α.continuous.measurable.comp hξ₂)
  let Φpos : X × X → X × X := fun p ↦ (p.1 + p.2, p.1 + α p.2)
  let Φneg : X × X → X × X := fun p ↦ (p.1 + p.2, -(p.1 + α p.2))
  have hΦpos_cont : Continuous Φpos :=
    (continuous_fst.add continuous_snd).prodMk
      (continuous_fst.add (α.continuous.comp continuous_snd))
  have hΦneg_cont : Continuous Φneg :=
    (continuous_fst.add continuous_snd).prodMk
      (continuous_fst.add (α.continuous.comp continuous_snd)).neg
  have hjoint : P.map (fun ω ↦ (ξ₁ ω, ξ₂ ω)) = (P.map ξ₁).prod (P.map ξ₂) :=
    hindep.map_prod_eq_prod_map_map hξ₁.aemeasurable hξ₂.aemeasurable
  have hmap_pos : P.map (fun ω ↦ (L₁ ω, L₂ ω)) = ((P.map ξ₁).prod (P.map ξ₂)).map Φpos := by
    rw [← hjoint, Measure.map_map hΦpos_cont.measurable (hξ₁.prodMk hξ₂)]
    rfl
  have hmap_neg : P.map (fun ω ↦ (L₁ ω, -L₂ ω)) = ((P.map ξ₁).prod (P.map ξ₂)).map Φneg := by
    rw [← hjoint, Measure.map_map hΦneg_cont.measurable (hξ₁.prodMk hξ₂)]
    rfl
  have hcf_pos : ∀ u v : DualGroup X,
      lcaCharFun (((P.map ξ₁).prod (P.map ξ₂)).map Φpos) ((dualProdEquiv X X).symm (u, v)) =
        lcaCharFun (P.map ξ₁) (u + v) * lcaCharFun (P.map ξ₂) (u + adjointAut α v) := by
    intro u v
    let χ := (dualProdEquiv X X).symm (u, v)
    have hmap := integral_map (μ := (P.map ξ₁).prod (P.map ξ₂)) hΦpos_cont.measurable.aemeasurable
      (f := fun p : X × X ↦ (charPair p χ : ℂ))
      (continuous_subtype_val.comp (continuous_charPair_left χ)).aestronglyMeasurable
    rw [lcaCharFun_def, hmap]
    have hint : (fun p : X × X ↦ (charPair (Φpos p) χ : ℂ)) =
        fun p : X × X ↦
          (charPair p.1 (u + v) : ℂ) * (charPair p.2 (u + adjointAut α v) : ℂ) := by
      ext ⟨x₁, x₂⟩
      rw [← Circle.coe_mul]
      refine congrArg ((↑) : Circle → ℂ) ?_
      dsimp only [Φpos, χ]
      rw [charPair_dualProdEquiv_symm]
      dsimp only
      rw [charPair_add_left, charPair_add_left, ← charPair_adjointAut,
        charPair_add_right, charPair_add_right]
      ac_rfl
    rw [hint, lcaCharFun_def, lcaCharFun_def]
    exact integral_prod_mul
      (fun x : X ↦ (charPair x (u + v) : ℂ))
      (fun x : X ↦ (charPair x (u + adjointAut α v) : ℂ))
  have hcf_neg : ∀ u v : DualGroup X,
      lcaCharFun (((P.map ξ₁).prod (P.map ξ₂)).map Φneg) ((dualProdEquiv X X).symm (u, v)) =
        lcaCharFun (P.map ξ₁) (u - v) * lcaCharFun (P.map ξ₂) (u - adjointAut α v) := by
    intro u v
    let χ := (dualProdEquiv X X).symm (u, v)
    have hmap := integral_map (μ := (P.map ξ₁).prod (P.map ξ₂)) hΦneg_cont.measurable.aemeasurable
      (f := fun p : X × X ↦ (charPair p χ : ℂ))
      (continuous_subtype_val.comp (continuous_charPair_left χ)).aestronglyMeasurable
    rw [lcaCharFun_def, hmap]
    have hint : (fun p : X × X ↦ (charPair (Φneg p) χ : ℂ)) =
        fun p : X × X ↦
          (charPair p.1 (u - v) : ℂ) * (charPair p.2 (u - adjointAut α v) : ℂ) := by
      ext ⟨x₁, x₂⟩
      rw [← Circle.coe_mul]
      refine congrArg ((↑) : Circle → ℂ) ?_
      dsimp only [Φneg, χ]
      rw [charPair_dualProdEquiv_symm]
      dsimp only
      rw [charPair_neg_left, ← charPair_neg_right, charPair_add_left, charPair_add_left,
        ← charPair_adjointAut, sub_eq_add_neg, sub_eq_add_neg,
        charPair_add_right, charPair_add_right, map_neg]
      ac_rfl
    rw [hint, lcaCharFun_def, lcaCharFun_def]
    exact integral_prod_mul
      (fun x : X ↦ (charPair x (u - v) : ℂ))
      (fun x : X ↦ (charPair x (u - adjointAut α v) : ℂ))
  rw [isSymmetricCondDistrib_iff_map_prod_eq hL₁ hL₂, hmap_neg, hmap_pos]
  refine ⟨fun heq u v ↦ ?_, fun hfeq ↦ eq_of_lcaCharFun_eq (funext fun ψ ↦ ?_)⟩
  · rw [← hcf_pos u v, ← hcf_neg u v, heq]
  · obtain ⟨⟨u, v⟩, rfl⟩ := (dualProdEquiv X X).symm.surjective ψ
    rw [hcf_neg u v, hcf_pos u v, hfeq u v]

/-- Bundled `CharFunFunctionalEq` version of `isSymmetricCondDistrib_linearForms_iff`. -/
theorem isSymmetricCondDistrib_linearForms_iff_charFunFunctionalEq {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (α : X ≃ₜ+ X)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ₁ ξ₂ : Ω → X} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂) (hindep : IndepFun ξ₁ ξ₂ P) :
    IsSymmetricCondDistrib (fun ω ↦ ξ₁ ω + α (ξ₂ ω)) (fun ω ↦ ξ₁ ω + ξ₂ ω) P ↔
      CharFunFunctionalEq α (P.map ξ₁) (P.map ξ₂) :=
  isSymmetricCondDistrib_linearForms_iff α P hξ₁ hξ₂ hindep

/-- If $\mu_1, \mu_2$ satisfy `CharFunFunctionalEq α μ₁ μ₂`, then so do their symmetrizations
$\mu_1 * \bar{\mu}_1$ and $\mu_2 * \bar{\mu}_2$. -/
theorem CharFunFunctionalEq.symmetrizeMeasure {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {α : X ≃ₜ+ X} {μ₁ μ₂ : Measure X} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h : CharFunFunctionalEq α μ₁ μ₂) :
    CharFunFunctionalEq α
      (Papers.arxiv_2304_00417.symmetrizeMeasure μ₁)
      (Papers.arxiv_2304_00417.symmetrizeMeasure μ₂) := by
  intro u v
  simp only [lcaCharFun_symmetrizeMeasure, ← Complex.ofReal_mul, ← mul_pow, ← norm_mul]
  rw [h u v]

/-- Coordinate projections on a product probability space $(\mu \times \nu)$ are independent. -/
theorem indepFun_fst_snd_prod {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : X × Z → X) Prod.snd (μ.prod ν) :=
  indepFun_prod measurable_id measurable_id

/-- Canonical product-space realization of conditional symmetry for two probability measures
$\mu_1, \mu_2$ on $X$. -/
theorem isSymmetricCondDistrib_prod_iff {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (α : X ≃ₜ+ X) (μ₁ μ₂ : Measure X)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    IsSymmetricCondDistrib (fun p : X × X ↦ p.1 + α p.2) (fun p : X × X ↦ p.1 + p.2)
        (μ₁.prod μ₂) ↔
      CharFunFunctionalEq α μ₁ μ₂ := by
  have h := isSymmetricCondDistrib_linearForms_iff_charFunFunctionalEq α (μ₁.prod μ₂)
    measurable_fst measurable_snd (indepFun_fst_snd_prod μ₁ μ₂)
  have h₁ : (μ₁.prod μ₂).map Prod.fst = μ₁ := by simp [Measure.map_fst_prod]
  have h₂ : (μ₁.prod μ₂).map Prod.snd = μ₂ := by simp [Measure.map_snd_prod]
  rwa [h₁, h₂] at h

/-! ### 3. Subgroup & Quotient Invariance, Induced Automorphisms, and Quotient Measures -/

/-- Forward invariance $\alpha(K) = K$ implies dual-annihilator invariance
$\tilde{\alpha}(A(Y, K)) = A(Y, K)$ for any subgroup $K \le X$. -/
theorem annihilatorDual_map_adjointAut_of_map_eq {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    {K : AddSubgroup X} {α : X ≃ₜ+ X} (hαK : K.map α.toAddMonoidHom = K) :
    (annihilatorDual K).map (adjointAut α).toAddMonoidHom = annihilatorDual K := by
  ext y
  rw [AddSubgroup.mem_map]
  have hmemK : ∀ x : X, x ∈ K ↔ α.symm x ∈ K := fun x ↦ by
    refine ⟨fun hx ↦ ?_, fun hx ↦ hαK.le ⟨α.symm x, hx, α.apply_symm_apply x⟩⟩
    obtain ⟨z, hz, hzx⟩ := hαK.ge hx
    change α z = x at hzx
    rw [← hzx, α.symm_apply_apply]
    exact hz
  constructor
  · rintro ⟨z, hz, rfl⟩ x hx
    change charPair x (adjointAut α z) = 1
    rw [charPair_adjointAut]
    exact hz (α x) (hαK.le ⟨x, hx, rfl⟩)
  · intro hy
    refine ⟨(adjointAut α).symm y, fun x hx ↦ ?_, (adjointAut α).apply_symm_apply y⟩
    rw [adjointAut_symm, charPair_adjointAut]
    exact hy (α.symm x) ((hmemK x).mp hx)

/-- Automorphism invariance duality for closed subgroups: $\alpha(K) = K$ if and only if
$\tilde{\alpha}(A(Y, K)) = A(Y, K)$. -/
theorem map_aut_eq_iff_annihilatorDual {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X]
    {K : AddSubgroup X} (hK : IsClosed (K : Set X)) (α : X ≃ₜ+ X) :
    K.map α.toAddMonoidHom = K ↔
      (annihilatorDual K).map (adjointAut α).toAddMonoidHom = annihilatorDual K := by
  refine ⟨annihilatorDual_map_adjointAut_of_map_eq, fun hDual ↦ ?_⟩
  have hmemL :
      ∀ y : DualGroup X, y ∈ annihilatorDual K ↔ (adjointAut α).symm y ∈ annihilatorDual K :=
    fun y ↦ by
      refine ⟨fun hy ↦ ?_,
        fun hy ↦ hDual.le ⟨(adjointAut α).symm y, hy, (adjointAut α).apply_symm_apply y⟩⟩
      obtain ⟨z, hz, hzy⟩ := hDual.ge hy
      change adjointAut α z = y at hzy
      rw [← hzy, (adjointAut α).symm_apply_apply]
      exact hz
  have hdoub := annihilatorPrimal_annihilatorDual hK
  ext x
  rw [AddSubgroup.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [← hdoub, mem_annihilatorPrimal] at hz ⊢
    intro y hy
    change charPair (α z) y = 1
    rw [← charPair_adjointAut]
    exact hz (adjointAut α y) (hDual.le ⟨y, hy, rfl⟩)
  · intro hx
    refine ⟨α.symm x, ?_, α.apply_symm_apply x⟩
    rw [← hdoub, mem_annihilatorPrimal] at hx ⊢
    intro y hy
    rw [← charPair_adjointAut, ← adjointAut_symm]
    exact hx _ ((hmemL y).mp hy)

/-- Dual automorphism invariance for closed subgroups $E \le \widehat{X}$:
$\alpha(A(X, E)) = A(X, E) \iff \tilde{\alpha}(E) = E$. -/
theorem map_aut_annihilatorPrimal_eq_iff {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X]
    {E : AddSubgroup (DualGroup X)} (hE : IsClosed (E : Set (DualGroup X))) (α : X ≃ₜ+ X) :
    (annihilatorPrimal E).map α.toAddMonoidHom = annihilatorPrimal E ↔
      E.map (adjointAut α).toAddMonoidHom = E := by
  rw [map_aut_eq_iff_annihilatorDual (isClosed_annihilatorPrimal E) α,
    annihilatorDual_annihilatorPrimal hE]

/-- Forward invariance $\alpha(G) = G$ implies inverse invariance $\alpha^{-1}(G) = G$. -/
theorem map_symm_eq_of_map_eq {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    {α : X ≃ₜ+ X} {G : AddSubgroup X} (hαG : G.map α.toAddMonoidHom = G) :
    G.map α.symm.toAddMonoidHom = G := by
  ext x
  rw [AddSubgroup.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hwz⟩ := hαG.ge hz
    change α w = z at hwz
    change α.symm z ∈ G
    rw [← hwz, α.symm_apply_apply]
    exact hw
  · intro hx
    exact ⟨α x, hαG.le ⟨x, hx, rfl⟩, α.symm_apply_apply x⟩

/-- Restriction of a topological automorphism $\alpha \in \mathrm{Aut}(X)$ to an $\alpha$-invariant
subgroup $G \le X$. -/
@[expose]
def restrictAut {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    (α : X ≃ₜ+ X) (G : AddSubgroup X) (hαG : G.map α.toAddMonoidHom = G) : G ≃ₜ+ G where
  toFun g := ⟨α g.1, hαG.le ⟨g.1, g.2, rfl⟩⟩
  invFun g := ⟨α.symm g.1, (map_symm_eq_of_map_eq hαG).le ⟨g.1, g.2, rfl⟩⟩
  left_inv g := Subtype.ext (α.symm_apply_apply g.1)
  right_inv g := Subtype.ext (α.apply_symm_apply g.1)
  map_add' g₁ g₂ := Subtype.ext (map_add α g₁.1 g₂.1)
  continuous_toFun := (α.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (α.symm.continuous.comp continuous_subtype_val).subtype_mk _

@[simp, grind =]
theorem coe_restrictAut_apply {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    (α : X ≃ₜ+ X) (G : AddSubgroup X) (hαG : G.map α.toAddMonoidHom = G) (g : G) :
    (restrictAut α G hαG g : X) = α g.1 := rfl

@[simp, grind =]
theorem coe_restrictAut_symm_apply {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    (α : X ≃ₜ+ X) (G : AddSubgroup X) (hαG : G.map α.toAddMonoidHom = G) (g : G) :
    ((restrictAut α G hαG).symm g : X) = α.symm g.1 := rfl

/-- If $I + \alpha \in \mathrm{Aut}(X)$ preserves $G$, then $I + \alpha|_G \in \mathrm{Aut}(G)$. -/
theorem isTopAut_id_add_restrictAut {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    {α : X ≃ₜ+ X} {G : AddSubgroup X} (hαG : G.map α.toAddMonoidHom = G)
    (hAdd : IsTopAut (fun x : X ↦ x + α x))
    (hAddG : G.map hAdd.equiv.toAddMonoidHom = G) :
    IsTopAut (fun g : G ↦ g + restrictAut α G hαG g) :=
  ⟨restrictAut hAdd.equiv G hAddG, funext fun g ↦ Subtype.ext (by simp)⟩

/-- If $I - \alpha \in \mathrm{Aut}(X)$ preserves $G$, then $I - \alpha|_G \in \mathrm{Aut}(G)$. -/
theorem isTopAut_id_sub_restrictAut {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    {α : X ≃ₜ+ X} {G : AddSubgroup X} (hαG : G.map α.toAddMonoidHom = G)
    (hSub : IsTopAut (fun x : X ↦ x - α x))
    (hSubG : G.map hSub.equiv.toAddMonoidHom = G) :
    IsTopAut (fun g : G ↦ g - restrictAut α G hαG g) :=
  ⟨restrictAut hSub.equiv G hSubG, funext fun g ↦ Subtype.ext (by simp)⟩

/-- Induced topological automorphism $\hat{\alpha} \in \mathrm{Aut}(X / K)$ defined by
$\hat{\alpha}([x]) = [\alpha(x)]$ when $\alpha(K) = K$. -/
@[expose]
def quotientAut {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    (α : X ≃ₜ+ X) (K : AddSubgroup X) (hαK : K.map α.toAddMonoidHom = K) :
    (X ⧸ K) ≃ₜ+ (X ⧸ K) :=
  let fHom : (X ⧸ K) →+ (X ⧸ K) :=
    QuotientAddGroup.map K K α.toAddMonoidHom (K.map_le_iff_le_comap.mp hαK.le)
  let gHom : (X ⧸ K) →+ (X ⧸ K) :=
    QuotientAddGroup.map K K α.symm.toAddMonoidHom
      (K.map_le_iff_le_comap.mp (map_symm_eq_of_map_eq hαK).le)
  { toFun := fHom
    invFun := gHom
    left_inv := fun q ↦ by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      exact congrArg QuotientAddGroup.mk (α.symm_apply_apply x)
    right_inv := fun q ↦ by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      exact congrArg QuotientAddGroup.mk (α.apply_symm_apply x)
    map_add' := fHom.map_add
    continuous_toFun := (QuotientAddGroup.isQuotientMap_mk K).continuous_iff.mpr
      (QuotientAddGroup.continuous_mk.comp α.continuous)
    continuous_invFun := (QuotientAddGroup.isQuotientMap_mk K).continuous_iff.mpr
      (QuotientAddGroup.continuous_mk.comp α.symm.continuous) }

@[simp, grind =]
theorem quotientAut_mk {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    (α : X ≃ₜ+ X) (K : AddSubgroup X) (hαK : K.map α.toAddMonoidHom = K) (x : X) :
    quotientAut α K hαK (QuotientAddGroup.mk x) = QuotientAddGroup.mk (α x) := rfl

/-- If $I + \alpha \in \mathrm{Aut}(X)$ preserves $K$, then
$I + \hat{\alpha} \in \mathrm{Aut}(X / K)$. -/
theorem isTopAut_id_add_quotientAut {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    {α : X ≃ₜ+ X} {K : AddSubgroup X}
    (hαK : K.map α.toAddMonoidHom = K) (hAdd : IsTopAut (fun x : X ↦ x + α x))
    (hAddK : K.map hAdd.equiv.toAddMonoidHom = K) :
    IsTopAut (fun q : X ⧸ K ↦ q + quotientAut α K hαK q) := by
  refine ⟨quotientAut hAdd.equiv K hAddK, funext fun q ↦ ?_⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  change QuotientAddGroup.mk (hAdd.equiv x) =
    QuotientAddGroup.mk x + QuotientAddGroup.mk (α x)
  rw [hAdd.equiv_apply, QuotientAddGroup.mk_add]

/-- If $I - \alpha \in \mathrm{Aut}(X)$ preserves $K$, then
$I - \hat{\alpha} \in \mathrm{Aut}(X / K)$. -/
theorem isTopAut_id_sub_quotientAut {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    {α : X ≃ₜ+ X} {K : AddSubgroup X}
    (hαK : K.map α.toAddMonoidHom = K) (hSub : IsTopAut (fun x : X ↦ x - α x))
    (hSubK : K.map hSub.equiv.toAddMonoidHom = K) :
    IsTopAut (fun q : X ⧸ K ↦ q - quotientAut α K hαK q) := by
  refine ⟨quotientAut hSub.equiv K hSubK, funext fun q ↦ ?_⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  change QuotientAddGroup.mk (hSub.equiv x) =
    QuotientAddGroup.mk x - QuotientAddGroup.mk (α x)
  rw [hSub.equiv_apply, QuotientAddGroup.mk_sub]

/-- Under `quotientDualEquiv K hK`, the adjoint of `quotientAut α K hαK` is the restriction of
`adjointAut α` to `annihilatorDual K`. -/
theorem adjointAut_quotientAut {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [WeaklyLocallyCompactSpace X]
    (α : X ≃ₜ+ X) (K : AddSubgroup X) (hK : IsClosed (K : Set X))
    (hαK : K.map α.toAddMonoidHom = K) (ψ : DualGroup (X ⧸ K)) :
    quotientDualEquiv K hK (adjointAut (quotientAut α K hαK) ψ) =
      restrictAut (adjointAut α) (annihilatorDual K)
        (annihilatorDual_map_adjointAut_of_map_eq hαK) (quotientDualEquiv K hK ψ) := by
  refine Subtype.ext (dualGroup_ext fun x ↦ ?_)
  rw [charPair_quotientDualEquiv, charPair_adjointAut, quotientAut_mk,
    ← charPair_quotientDualEquiv, coe_restrictAut_apply, charPair_adjointAut]

@[simp, grind =]
theorem coe_quotientDualEquiv_adjointAut_quotientAut {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [WeaklyLocallyCompactSpace X]
    (α : X ≃ₜ+ X) (K : AddSubgroup X) (hK : IsClosed (K : Set X))
    (hαK : K.map α.toAddMonoidHom = K) (ψ : DualGroup (X ⧸ K)) :
    (quotientDualEquiv K hK (adjointAut (quotientAut α K hαK) ψ)).1 =
      adjointAut α (quotientDualEquiv K hK ψ).1 :=
  congrArg Subtype.val (adjointAut_quotientAut α K hK hαK ψ)

@[simp, grind =]
theorem adjointAut_quotientAut_symm_apply {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [WeaklyLocallyCompactSpace X]
    (α : X ≃ₜ+ X) (K : AddSubgroup X) (hK : IsClosed (K : Set X))
    (hαK : K.map α.toAddMonoidHom = K) (y : annihilatorDual K) :
    adjointAut (quotientAut α K hαK) ((quotientDualEquiv K hK).symm y) =
      (quotientDualEquiv K hK).symm
        (restrictAut (adjointAut α) (annihilatorDual K)
          (annihilatorDual_map_adjointAut_of_map_eq hαK) y) := by
  apply (quotientDualEquiv K hK).injective
  rw [adjointAut_quotientAut, (quotientDualEquiv K hK).apply_symm_apply,
    (quotientDualEquiv K hK).apply_symm_apply]

/-- Primal-annihilator version of `adjointAut_quotientAut`: under `primalQuotientDualEquiv E hE`,
the adjoint of `quotientAut` on $X / A(X, E)$ corresponds to `restrictAut (adjointAut α) E`. -/
theorem primalQuotientDualEquiv_adjointAut_quotientAut {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X]
    (α : X ≃ₜ+ X) (E : AddSubgroup (DualGroup X)) (hE : IsClosed (E : Set (DualGroup X)))
    (hαE : E.map (adjointAut α).toAddMonoidHom = E)
    (ψ : DualGroup (X ⧸ annihilatorPrimal E)) :
    primalQuotientDualEquiv E hE
        (adjointAut (quotientAut α (annihilatorPrimal E)
          ((map_aut_annihilatorPrimal_eq_iff hE α).mpr hαE)) ψ) =
      restrictAut (adjointAut α) E hαE (primalQuotientDualEquiv E hE ψ) := by
  refine Subtype.ext (dualGroup_ext fun x ↦ ?_)
  rw [charPair_primalQuotientDualEquiv, charPair_adjointAut, quotientAut_mk,
    ← charPair_primalQuotientDualEquiv, coe_restrictAut_apply, charPair_adjointAut]

/-- Under `subgroupDualEquiv G hG`, the adjoint of `restrictAut α G hαG` corresponds to the
quotient automorphism induced by `adjointAut α` on $\widehat{X} / A(Y, G)$. -/
theorem subgroupDualEquiv_adjointAut_restrictAut {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X]
    (α : X ≃ₜ+ X) (G : AddSubgroup X) (hG : IsClosed (G : Set X))
    (hαG : G.map α.toAddMonoidHom = G) (ψ : DualGroup G) :
    subgroupDualEquiv G hG (adjointAut (restrictAut α G hαG) ψ) =
      quotientAut (adjointAut α) (annihilatorDual G)
        (annihilatorDual_map_adjointAut_of_map_eq hαG) (subgroupDualEquiv G hG ψ) := by
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (subgroupDualEquiv G hG ψ)
  have hψ : ψ = (subgroupDualEquiv G hG).symm (QuotientAddGroup.mk y) := by
    rw [hy, (subgroupDualEquiv G hG).symm_apply_apply]
  rw [hψ, (subgroupDualEquiv G hG).apply_symm_apply, quotientAut_mk]
  apply (subgroupDualEquiv G hG).symm.injective
  rw [(subgroupDualEquiv G hG).symm_apply_apply]
  refine dualGroup_ext fun g ↦ ?_
  rw [charPair_adjointAut, charPair_subgroupDualEquiv_symm_mk,
    charPair_subgroupDualEquiv_symm_mk, coe_restrictAut_apply, charPair_adjointAut]

scoped instance instOpensMeasurableSpaceQuotientAddGroup {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (K : AddSubgroup X) :
    OpensMeasurableSpace (X ⧸ K) :=
  ⟨MeasurableSpace.generateFrom_le fun _ hU ↦
    (IsOpen.preimage QuotientAddGroup.continuous_mk hU).measurableSet⟩

/-- When $K \le X$ is an open subgroup, the quotient measurable space on $X / K$ is a discrete
Borel space. -/
theorem borelSpace_quotient_of_isOpen {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {K : AddSubgroup X} (hK : IsOpen (K : Set X)) :
    BorelSpace (X ⧸ K) := by
  have _ : DiscreteTopology (X ⧸ K) := QuotientAddGroup.discreteTopology hK
  refine ⟨le_antisymm (fun s _ ↦ ?_) (MeasurableSpace.generateFrom_le fun U hU ↦ hU.measurableSet)⟩
  rw [borel_eq_top_of_discrete]
  trivial

private lemma measurable_quotientMkHom {X : Type*} [AddCommGroup X] [MeasurableSpace X]
    (K : AddSubgroup X) :
    Measurable (QuotientAddGroup.mk' K : X → X ⧸ K) :=
  QuotientAddGroup.measurable_coe

scoped instance instIsProbabilityMeasureMapQuotientMk {X : Type*} [AddCommGroup X]
    [MeasurableSpace X] (K : AddSubgroup X) (μ : Measure X) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.map (QuotientAddGroup.mk' K)) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_quotientMkHom K).aemeasurable).mpr inferInstance

/-- Restriction of $\hat{\mu}$ to $A(Y, K)$ equals the characteristic function of the quotient
pushforward measure $\mu \circ \pi_K^{-1}$ on $X / K$. -/
theorem lcaCharFun_map_quotientMk {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [WeaklyLocallyCompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {K : AddSubgroup X} (hK : IsClosed (K : Set X))
    (μ : Measure X) (y : annihilatorDual K) :
    lcaCharFun μ y.1 =
      lcaCharFun (μ.map (QuotientAddGroup.mk' K)) ((quotientDualEquiv K hK).symm y) := by
  let ψ := (quotientDualEquiv K hK).symm y
  have hmap := integral_map (μ := μ) (measurable_quotientMkHom K).aemeasurable
    (f := fun q : X ⧸ K ↦ (charPair q ψ : ℂ))
    (continuous_subtype_val.comp (continuous_charPair_left ψ)).aestronglyMeasurable
  rw [lcaCharFun_def, lcaCharFun_def, hmap]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change (charPair x y.1 : ℂ) = (charPair (QuotientAddGroup.mk x) ψ : ℂ)
  rw [charPair_quotientDualEquiv_symm_mk]

/-- Primal-annihilator form of `lcaCharFun_map_quotientMk`: for closed $E \le \widehat{X}$, the
restriction of $\hat{\mu}$ to $E$ is the characteristic function of $\mu \circ \pi_{A(X, E)}^{-1}$
under `primalQuotientDualEquiv E hE`. -/
theorem lcaCharFun_map_primalQuotientMk {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {E : AddSubgroup (DualGroup X)}
    (hE : IsClosed (E : Set (DualGroup X))) (μ : Measure X) (y : E) :
    lcaCharFun μ y.1 =
      lcaCharFun (μ.map (QuotientAddGroup.mk' (annihilatorPrimal E)))
        ((primalQuotientDualEquiv E hE).symm y) := by
  let ψ := (primalQuotientDualEquiv E hE).symm y
  have hmap := integral_map (μ := μ) (measurable_quotientMkHom (annihilatorPrimal E)).aemeasurable
    (f := fun q : X ⧸ annihilatorPrimal E ↦ (charPair q ψ : ℂ))
    (continuous_subtype_val.comp (continuous_charPair_left ψ)).aestronglyMeasurable
  rw [lcaCharFun_def, lcaCharFun_def, hmap]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change (charPair x y.1 : ℂ) = (charPair (QuotientAddGroup.mk x) ψ : ℂ)
  rw [charPair_primalQuotientDualEquiv_symm_mk]

/-- Descent of `CharFunFunctionalEq` from $X$ to a quotient $X / K$ by an $\alpha$-invariant closed
subgroup $K \le X$. -/
theorem CharFunFunctionalEq.map_quotientMk {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [WeaklyLocallyCompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {α : X ≃ₜ+ X} {K : AddSubgroup X}
    (hK : IsClosed (K : Set X)) (hαK : K.map α.toAddMonoidHom = K)
    {μ₁ μ₂ : Measure X} (h : CharFunFunctionalEq α μ₁ μ₂) :
    CharFunFunctionalEq (quotientAut α K hαK)
      (μ₁.map (QuotientAddGroup.mk' K)) (μ₂.map (QuotientAddGroup.mk' K)) := by
  intro u v
  let uY := quotientDualEquiv K hK u
  let vY := quotientDualEquiv K hK v
  have hu : u = (quotientDualEquiv K hK).symm uY :=
    ((quotientDualEquiv K hK).symm_apply_apply u).symm
  have hv : v = (quotientDualEquiv K hK).symm vY :=
    ((quotientDualEquiv K hK).symm_apply_apply v).symm
  have huv_add : u + v = (quotientDualEquiv K hK).symm (uY + vY) := by
    rw [map_add, ← hu, ← hv]
  have huv_sub : u - v = (quotientDualEquiv K hK).symm (uY - vY) := by
    rw [map_sub, ← hu, ← hv]
  have hαv_add : u + adjointAut (quotientAut α K hαK) v =
      (quotientDualEquiv K hK).symm
        (uY + restrictAut (adjointAut α) (annihilatorDual K)
          (annihilatorDual_map_adjointAut_of_map_eq hαK) vY) := by
    rw [map_add, ← hu, hv, adjointAut_quotientAut_symm_apply]
  have hαv_sub : u - adjointAut (quotientAut α K hαK) v =
      (quotientDualEquiv K hK).symm
        (uY - restrictAut (adjointAut α) (annihilatorDual K)
          (annihilatorDual_map_adjointAut_of_map_eq hαK) vY) := by
    rw [map_sub, ← hu, hv, adjointAut_quotientAut_symm_apply]
  rw [huv_add, huv_sub, hαv_add, hαv_sub,
    ← lcaCharFun_map_quotientMk hK μ₁, ← lcaCharFun_map_quotientMk hK μ₂,
    ← lcaCharFun_map_quotientMk hK μ₁, ← lcaCharFun_map_quotientMk hK μ₂]
  exact h uY.1 vY.1

/-! ### 4. Subgroup Restriction of Measures and Localization to $A(X, \{y : \hat{\mu}(y) = 1\})$ -/

/-- If $\mu(G^{\mathsf{c}}) = 0$ for a closed subgroup $G \le X$, pushing the restricted measure
`μ.comap ((↑) : G → X)` forward along subtype inclusion recovers $\mu$. -/
theorem map_subtype_comap_of_isClosed {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {G : AddSubgroup X} (hG : IsClosed (G : Set X))
    {μ : Measure X} (hsupp : μ (G : Set X)ᶜ = 0) :
    (μ.comap ((↑) : G → X)).map ((↑) : G → X) = μ := by
  have hemb : MeasurableEmbedding ((↑) : G → X) :=
    MeasurableEmbedding.subtype_coe hG.measurableSet
  ext s hs
  rw [Measure.map_apply hemb.measurable hs, hemb.comap_apply]
  have himg : ((↑) : G → X) '' (((↑) : G → X) ⁻¹' s) = s ∩ (G : Set X) := by
    ext x; simp [and_comm]
  rw [himg]
  have hdiff : μ (s \ (G : Set X)) = 0 := measure_mono_null (Set.sdiff_subset_compl s _) hsupp
  exact ((measure_inter_add_sdiff s hG.measurableSet).symm.trans (by rw [hdiff, add_zero])).symm

/-- Restricting a probability measure $\mu$ to a closed subgroup $G \le X$ with
$\mu(G^{\mathsf{c}}) = 0$ produces a probability measure on $G$. -/
theorem isProbabilityMeasure_comap_subtype {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {G : AddSubgroup X} (hG : IsClosed (G : Set X))
    {μ : Measure X} [IsProbabilityMeasure μ] (hsupp : μ (G : Set X)ᶜ = 0) :
    IsProbabilityMeasure (μ.comap ((↑) : G → X)) := by
  have hemb : MeasurableEmbedding ((↑) : G → X) :=
    MeasurableEmbedding.subtype_coe hG.measurableSet
  refine ⟨?_⟩
  rw [hemb.comap_apply, Subtype.coe_image_univ]
  have h1 := prob_add_prob_compl (μ := μ) hG.measurableSet
  rwa [hsupp, add_zero] at h1

/-- Evaluating the characteristic function of `μ.comap ((↑) : G → X)` at a character $\psi$ via any
ambient character $y \in \widehat{X}$ extending $\psi$. -/
theorem lcaCharFun_comap_of_extension {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {G : AddSubgroup X} (hG : IsClosed (G : Set X))
    {μ : Measure X} (hsupp : μ (G : Set X)ᶜ = 0)
    {ψ : DualGroup G} {y : DualGroup X} (hext : ∀ g : G, charPair g.1 y = charPair g ψ) :
    lcaCharFun (μ.comap ((↑) : G → X)) ψ = lcaCharFun μ y := by
  conv_rhs => rw [← map_subtype_comap_of_isClosed hG hsupp]
  have hmap := integral_map (μ := μ.comap ((↑) : G → X))
    continuous_subtype_val.measurable.aemeasurable
    (f := fun x : X ↦ (charPair x y : ℂ))
    (continuous_subtype_val.comp (continuous_charPair_left y)).aestronglyMeasurable
  rw [lcaCharFun_def, lcaCharFun_def, hmap]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  dsimp only
  rw [hext g]

/-- Restriction of `CharFunFunctionalEq` from $X$ to an $\alpha$-invariant closed subgroup $G \le X$
supporting both $\mu_1$ and $\mu_2$. -/
theorem CharFunFunctionalEq.comap_of_isClosed {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {α : X ≃ₜ+ X} {G : AddSubgroup X} (hG : IsClosed (G : Set X))
    (hαG : G.map α.toAddMonoidHom = G) {μ₁ μ₂ : Measure X}
    (hsupp₁ : μ₁ (G : Set X)ᶜ = 0) (hsupp₂ : μ₂ (G : Set X)ᶜ = 0)
    (h : CharFunFunctionalEq α μ₁ μ₂) :
    CharFunFunctionalEq (restrictAut α G hαG)
      (μ₁.comap ((↑) : G → X)) (μ₂.comap ((↑) : G → X)) := by
  intro uG vG
  obtain ⟨u, hu⟩ := exists_charPair_extension_of_isClosed hG uG
  obtain ⟨v, hv⟩ := exists_charPair_extension_of_isClosed hG vG
  have huv_add : ∀ g : G, charPair g.1 (u + v) = charPair g (uG + vG) := fun g ↦ by
    rw [charPair_add_right, charPair_add_right, hu g, hv g]
  have huv_sub : ∀ g : G, charPair g.1 (u - v) = charPair g (uG - vG) := fun g ↦ by
    rw [charPair_sub_right, charPair_sub_right, hu g, hv g]
  have hαv_add : ∀ g : G, charPair g.1 (u + adjointAut α v) =
      charPair g (uG + adjointAut (restrictAut α G hαG) vG) := fun g ↦ by
    rw [charPair_add_right, charPair_add_right, charPair_adjointAut, charPair_adjointAut,
      hu g, ← hv (restrictAut α G hαG g), coe_restrictAut_apply]
  have hαv_sub : ∀ g : G, charPair g.1 (u - adjointAut α v) =
      charPair g (uG - adjointAut (restrictAut α G hαG) vG) := fun g ↦ by
    rw [charPair_sub_right, charPair_sub_right, charPair_adjointAut, charPair_adjointAut,
      hu g, ← hv (restrictAut α G hαG g), coe_restrictAut_apply]
  rw [lcaCharFun_comap_of_extension hG hsupp₁ huv_add,
    lcaCharFun_comap_of_extension hG hsupp₂ hαv_add,
    lcaCharFun_comap_of_extension hG hsupp₁ huv_sub,
    lcaCharFun_comap_of_extension hG hsupp₂ hαv_sub]
  exact h u v

/-- Product-space conditional symmetry inheritance on a closed $\alpha$-invariant subgroup $G \le X$
supporting both probability measures $\mu_1$ and $\mu_2$. -/
theorem isSymmetricCondDistrib_comap_prod_of_isClosed {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {α : X ≃ₜ+ X} {G : AddSubgroup X} [LocallyCompactSpace G] (hG : IsClosed (G : Set X))
    (hαG : G.map α.toAddMonoidHom = G) {μ₁ μ₂ : Measure X}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hsupp₁ : μ₁ (G : Set X)ᶜ = 0) (hsupp₂ : μ₂ (G : Set X)ᶜ = 0)
    [IsProbabilityMeasure (μ₁.comap ((↑) : G → X))]
    [IsProbabilityMeasure (μ₂.comap ((↑) : G → X))]
    (hsym : IsSymmetricCondDistrib (fun p : X × X ↦ p.1 + α p.2) (fun p : X × X ↦ p.1 + p.2)
      (μ₁.prod μ₂)) :
    IsSymmetricCondDistrib
      (fun p : G × G ↦ p.1 + restrictAut α G hαG p.2)
      (fun p : G × G ↦ p.1 + p.2)
      ((μ₁.comap ((↑) : G → X)).prod (μ₂.comap ((↑) : G → X))) := by
  rw [isSymmetricCondDistrib_prod_iff]
  exact ((isSymmetricCondDistrib_prod_iff α μ₁ μ₂).mp hsym).comap_of_isClosed hG hαG hsupp₁ hsupp₂

/-- The subgroup $E = \{y \in \widehat{X} : \hat{\mu}(y) = 1\}$ of characters at which the
characteristic function of a probability measure $\mu$ equals $1$. -/
@[expose]
def charFunOneSubgroup {X : Type*} [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    AddSubgroup (DualGroup X) where
  carrier := {y : DualGroup X | lcaCharFun μ y = 1}
  zero_mem' := lcaCharFun_zero_of_prob μ
  add_mem' {y₁ y₂} h₁ h₂ := by
    have hae := (ae_charPair_eq_one_of_lcaCharFun_eq_one h₁).and
      (ae_charPair_eq_one_of_lcaCharFun_eq_one h₂)
    change lcaCharFun μ (y₁ + y₂) = 1
    rw [lcaCharFun_def]
    have hcongr : ∀ᵐ x ∂μ, (charPair x (y₁ + y₂) : ℂ) = 1 :=
      hae.mono fun x ⟨hx₁, hx₂⟩ ↦ by rw [charPair_add_right, hx₁, hx₂, mul_one, Circle.coe_one]
    rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
  neg_mem' {y} hy := by
    have hae := ae_charPair_eq_one_of_lcaCharFun_eq_one hy
    change lcaCharFun μ (-y) = 1
    rw [lcaCharFun_def]
    have hcongr : ∀ᵐ x ∂μ, (charPair x (-y) : ℂ) = 1 :=
      hae.mono fun x hx ↦ by rw [charPair_neg_right, hx, inv_one, Circle.coe_one]
    rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]

lemma charFunOneSubgroup_def {X : Type*} [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    (charFunOneSubgroup μ : Set (DualGroup X)) = {y : DualGroup X | lcaCharFun μ y = 1} :=
  rfl

@[simp, grind =]
theorem mem_charFunOneSubgroup {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {y : DualGroup X} :
    y ∈ charFunOneSubgroup μ ↔ lcaCharFun μ y = 1 :=
  Iff.rfl

/-- The subgroup $E = \{y \in \widehat{X} : \hat{\mu}(y) = 1\}$ is closed in $\widehat{X}$. -/
theorem isClosed_charFunOneSubgroup {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    IsClosed (charFunOneSubgroup μ : Set (DualGroup X)) :=
  isClosed_singleton.preimage (continuous_lcaCharFun μ)

/-- The closed support $\mathrm{supp}(\mu)$ is contained in $A(X, \{y : \hat{\mu}(y) = 1\})$. -/
theorem support_subset_annihilatorPrimal_charFunOneSubgroup {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    μ.support ⊆ (annihilatorPrimal (charFunOneSubgroup μ) : Set X) := by
  have hsub : ∀ y ∈ charFunOneSubgroup μ, μ.support ⊆ {x : X | charPair x y = 1} := by
    intro y hy
    refine Measure.support_subset_of_isClosed
      (isClosed_singleton.preimage (continuous_charPair_left y)) ?_
    exact ae_charPair_eq_one_of_lcaCharFun_eq_one hy
  intro x hx y hy
  exact hsub y hy hx

/-- On a second-countable group $X$, $\mu$ concentrates on $G = A(X, \{y : \hat{\mu}(y) = 1\})$. -/
theorem measure_compl_annihilatorPrimal_charFunOneSubgroup {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    μ (annihilatorPrimal (charFunOneSubgroup μ) : Set X)ᶜ = 0 :=
  measure_mono_null
    (compl_subset_compl.mpr (support_subset_annihilatorPrimal_charFunOneSubgroup μ))
    Measure.measure_compl_support

scoped instance instIsProbabilityMeasureComapAnnihilatorPrimalCharFunOne
    {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure
      (μ.comap ((↑) : annihilatorPrimal (charFunOneSubgroup μ) → X)) :=
  isProbabilityMeasure_comap_subtype (isClosed_annihilatorPrimal _)
    (measure_compl_annihilatorPrimal_charFunOneSubgroup μ)

/-- If $G \le X$ is a closed subgroup with $\mu(G^{\mathsf{c}}) = 0$ and
$\{y \in \widehat{X} : \hat{\mu}(y) = 1\} \le A(Y, G)$, then the restricted distribution
`μ.comap ((↑) : G → X)` has characteristic function equal to $1$ only at $0 \in \widehat{G}$. -/
theorem charFunOneSubgroup_comap_eq_bot_of_le {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {G : AddSubgroup X} (hG : IsClosed (G : Set X))
    (hsupp : μ (G : Set X)ᶜ = 0) (hGa : charFunOneSubgroup μ ≤ annihilatorDual G)
    [IsProbabilityMeasure (μ.comap ((↑) : G → X))] :
    charFunOneSubgroup (μ.comap ((↑) : G → X)) = ⊥ := by
  rw [eq_bot_iff]
  intro ψ hψ
  rw [AddSubgroup.mem_bot]
  obtain ⟨y, hy⟩ := exists_charPair_extension_of_isClosed hG ψ
  have hy1 : y ∈ charFunOneSubgroup μ := by
    rw [mem_charFunOneSubgroup, ← lcaCharFun_comap_of_extension hG hsupp hy]
    exact hψ
  have hy_ann : y ∈ annihilatorDual G := hGa hy1
  refine dualGroup_ext fun g ↦ ?_
  rw [← hy g, hy_ann g.1 g.2, charPair_zero_right]

/-- Restricting $\mu$ to $G = A(X, \{y \in \widehat{X} : \hat{\mu}(y) = 1\})$ yields a probability
measure whose characteristic function equals $1$ only at $0 \in \widehat{G}$. -/
theorem charFunOneSubgroup_comap_eq_bot {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    charFunOneSubgroup (μ.comap ((↑) : annihilatorPrimal (charFunOneSubgroup μ) → X)) = ⊥ :=
  charFunOneSubgroup_comap_eq_bot_of_le
    (isClosed_annihilatorPrimal _)
    (measure_compl_annihilatorPrimal_charFunOneSubgroup μ)
    (fun _ hy _ hx ↦ hx _ hy)

/-! ### 5. Shift Recovery from $\mu * \bar{\mu} = m_K$ and Subgroup Haar Conditional Symmetry -/

/-- If a probability measure $\mu$ on a second-countable LCA group $X$ satisfies
$\mu * \bar{\mu} = m_K$ for a compact subgroup $K \le X$, then $\mu = m_K * E_x$ for some
$x \in X$. -/
theorem exists_eq_subgroupHaar_conv_dirac {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (K : AddSubgroup X) [CompactSpace K]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (hsym : symmetrizeMeasure μ = subgroupHaar K) :
    ∃ x : X, μ = subgroupHaar K ∗ Measure.dirac x := by
  have hK_closed : IsClosed (K : Set X) :=
    (Subtype.range_coe (s := (K : Set X)) ▸ isCompact_range continuous_subtype_val).isClosed
  have hK_meas : MeasurableSet (K : Set X) := hK_closed.measurableSet
  have hmK_compl : (subgroupHaar K) (K : Set X)ᶜ = 0 := by
    rw [subgroupHaar_def,
      Measure.map_apply (f := (K.subtype : K → X)) continuous_subtype_val.measurable hK_meas.compl]
    have hempty : K.subtype ⁻¹' (K : Set X)ᶜ = ∅ := by ext k; simp
    rw [hempty, measure_empty]
  have hsym_compl : (symmetrizeMeasure μ) (K : Set X)ᶜ = 0 := by rw [hsym]; exact hmK_compl
  have hprod_meas : MeasurableSet ((fun p : X × X ↦ p.1 + p.2) ⁻¹' (K : Set X)ᶜ) :=
    measurable_add hK_meas.compl
  rw [symmetrizeMeasure_def, Measure.conv_comm, Measure.conv,
    Measure.map_apply measurable_add hK_meas.compl, Measure.prod_apply hprod_meas,
    lintegral_eq_zero_iff (measurable_measure_prodMk_left hprod_meas)] at hsym_compl
  obtain ⟨z, hz⟩ := hsym_compl.exists
  let μ' : Measure X := Measure.dirac z ∗ μ
  have hμ'_compl : μ' (K : Set X)ᶜ = 0 := by
    dsimp only [μ']
    rw [Measure.conv, Measure.map_apply measurable_add hK_meas.compl,
      Measure.prod_apply hprod_meas,
      lintegral_dirac' _ (measurable_measure_prodMk_left hprod_meas)]
    exact hz
  have hμ'_eq : μ' = subgroupHaar K := by
    refine eq_of_lcaCharFun_eq (funext fun y ↦ ?_)
    by_cases hy : y ∈ annihilatorDual K
    · rw [(lcaCharFun_subgroupHaar K y).1 hy, lcaCharFun_def]
      have haeK : ∀ᵐ x ∂μ', x ∈ (K : Set X) := ae_iff.mpr hμ'_compl
      have hcongr : ∀ᵐ x ∂μ', (charPair x y : ℂ) = 1 :=
        haeK.mono fun x hx ↦ by rw [hy x hx, Circle.coe_one]
      rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
    · rw [(lcaCharFun_subgroupHaar K y).2 hy]
      have hsq : ((‖lcaCharFun μ y‖ ^ 2 : ℝ) : ℂ) = 0 := by
        rw [← lcaCharFun_symmetrizeMeasure, hsym, (lcaCharFun_subgroupHaar K y).2 hy]
      have hμy0 : lcaCharFun μ y = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp hsq))
      dsimp only [μ']
      rw [lcaCharFun_conv, hμy0, mul_zero]
  refine ⟨-z, ?_⟩
  rw [← hμ'_eq]
  refine eq_of_lcaCharFun_eq (funext fun y ↦ ?_)
  dsimp only [μ']
  rw [lcaCharFun_conv, lcaCharFun_conv, lcaCharFun_dirac, lcaCharFun_dirac,
    mul_comm _ (lcaCharFun μ y), mul_assoc, ← Circle.coe_mul, charPair_neg_left,
    mul_inv_cancel, Circle.coe_one, mul_one]

/-- Subgroup-homomorphism form of the conditional-symmetry criterion for independent random
variables with subgroup Haar distribution $m_K$ (without requiring $I \pm \alpha \in
\mathrm{Aut}(X)$). -/
theorem isSymmetricCondDistrib_subgroupHaar_iff_map_le {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (K : AddSubgroup X) [CompactSpace K] (α : X ≃ₜ+ X)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ₁ ξ₂ : Ω → X} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂) (hindep : IndepFun ξ₁ ξ₂ P)
    (hlaw₁ : P.map ξ₁ = subgroupHaar K) (hlaw₂ : P.map ξ₂ = subgroupHaar K) :
    IsSymmetricCondDistrib (fun ω ↦ ξ₁ ω + α (ξ₂ ω)) (fun ω ↦ ξ₁ ω + ξ₂ ω) P ↔
      K.map (AddMonoidHom.id X + α.toAddMonoidHom) ≤
        K.map (AddMonoidHom.id X - α.toAddMonoidHom) := by
  classical
  let L := annihilatorDual K
  let Kpos := K.map (AddMonoidHom.id X + α.toAddMonoidHom)
  let Kneg := K.map (AddMonoidHom.id X - α.toAddMonoidHom)
  have hcf_prod : ∀ a b : DualGroup X,
      lcaCharFun (subgroupHaar K) a * lcaCharFun (subgroupHaar K) b =
        if a ∈ L ∧ b ∈ L then (1 : ℂ) else 0 := by
    intro a b
    by_cases ha : a ∈ L
    · by_cases hb : b ∈ L
      · simp [(lcaCharFun_subgroupHaar K a).1 ha, (lcaCharFun_subgroupHaar K b).1 hb, ha, hb]
      · simp [(lcaCharFun_subgroupHaar K b).2 hb, hb]
    · simp [(lcaCharFun_subgroupHaar K a).2 ha, ha]
  have hsym_iff_L :
      IsSymmetricCondDistrib (fun ω ↦ ξ₁ ω + α (ξ₂ ω)) (fun ω ↦ ξ₁ ω + ξ₂ ω) P ↔
        ∀ v : DualGroup X, v - adjointAut α v ∈ L → v + adjointAut α v ∈ L := by
    rw [isSymmetricCondDistrib_linearForms_iff α P hξ₁ hξ₂ hindep, hlaw₁, hlaw₂]
    refine ⟨fun h v hv ↦ ?_, fun h u v ↦ ?_⟩
    · specialize h (-v) v
      rw [hcf_prod, hcf_prod] at h
      have hlhs : (-v + v) ∈ L ∧ (-v + adjointAut α v) ∈ L := by
        refine ⟨by simp [L.zero_mem], ?_⟩
        have heq : -v + adjointAut α v = -(v - adjointAut α v) := by abel
        rw [heq]
        exact L.neg_mem hv
      rw [ite_eq_left_iff.mpr fun hc ↦ (hc hlhs).elim] at h
      by_contra hnot
      have hrhs : ¬ ((-v - v) ∈ L ∧ (-v - adjointAut α v) ∈ L) := by
        rintro ⟨-, h2⟩
        have heq : v + adjointAut α v = -(-v - adjointAut α v) := by abel
        exact hnot (heq ▸ L.neg_mem h2)
      rw [ite_eq_right_iff.mpr fun hc ↦ (hrhs hc).elim] at h
      exact one_ne_zero h
    · rw [hcf_prod, hcf_prod]
      have hiff : (u + v ∈ L ∧ u + adjointAut α v ∈ L) ↔
          (u - v ∈ L ∧ u - adjointAut α v ∈ L) := by
        refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
        · have hdiff : v - adjointAut α v ∈ L := by
            have heq : v - adjointAut α v = (u + v) - (u + adjointAut α v) := by abel
            rw [heq]; exact L.sub_mem h1 h2
          have hsum : v + adjointAut α v ∈ L := h v hdiff
          refine ⟨?_, ?_⟩
          · have heq : u - v = (u + adjointAut α v) - (v + adjointAut α v) := by abel
            rw [heq]; exact L.sub_mem h2 hsum
          · have heq : u - adjointAut α v = (u + v) - (v + adjointAut α v) := by abel
            rw [heq]; exact L.sub_mem h1 hsum
        · have hdiff : (-v) - adjointAut α (-v) ∈ L := by
            rw [map_neg]
            have heq : -v - -adjointAut α v = (u - v) - (u - adjointAut α v) := by abel
            rw [heq]; exact L.sub_mem h1 h2
          have hsum : (-v) + adjointAut α (-v) ∈ L := h (-v) hdiff
          rw [map_neg] at hsum
          refine ⟨?_, ?_⟩
          · have heq : u + v = (u - adjointAut α v) - (-v + -adjointAut α v) := by abel
            rw [heq]; exact L.sub_mem h2 hsum
          · have heq : u + adjointAut α v = (u - v) - (-v + -adjointAut α v) := by abel
            rw [heq]; exact L.sub_mem h1 hsum
      by_cases hlhs : u + v ∈ L ∧ u + adjointAut α v ∈ L
      · have hrhs := hiff.mp hlhs
        simp [hlhs, hrhs]
      · have hrhs := mt hiff.mpr hlhs
        simp [hlhs, hrhs]
  have hann_pos : ∀ v : DualGroup X, v ∈ annihilatorDual Kpos ↔ v + adjointAut α v ∈ L := fun v ↦ by
    simp only [Kpos, L, mem_annihilatorDual, AddSubgroup.mem_map, AddMonoidHom.add_apply,
      AddMonoidHom.id_apply]
    constructor
    · intro hv x hx
      rw [charPair_add_right, charPair_adjointAut, ← charPair_add_left]
      exact hv (x + α x) ⟨x, hx, rfl⟩
    · rintro hv _ ⟨k, hk, rfl⟩
      change charPair (k + α k) v = 1
      rw [charPair_add_left, ← charPair_adjointAut, ← charPair_add_right]
      exact hv k hk
  have hann_neg : ∀ v : DualGroup X, v ∈ annihilatorDual Kneg ↔ v - adjointAut α v ∈ L := fun v ↦ by
    simp only [Kneg, L, mem_annihilatorDual, AddSubgroup.mem_map, AddMonoidHom.sub_apply,
      AddMonoidHom.id_apply]
    constructor
    · intro hv x hx
      rw [charPair_sub_right, charPair_adjointAut, ← charPair_sub_left]
      exact hv (x - α x) ⟨x, hx, rfl⟩
    · rintro hv _ ⟨k, hk, rfl⟩
      change charPair (k - α k) v = 1
      rw [charPair_sub_left, ← charPair_adjointAut, ← charPair_sub_right]
      exact hv k hk
  have hKneg_closed : IsClosed (Kneg : Set X) := by
    have heq : (Kneg : Set X) = Set.range (fun k : K ↦ (k : X) - α (k : X)) := by
      ext x
      simp only [Kneg, SetLike.mem_coe, AddSubgroup.mem_map, AddMonoidHom.sub_apply,
        AddMonoidHom.id_apply, Set.mem_range, Subtype.exists]
      exact ⟨fun ⟨a, ha, hax⟩ ↦ ⟨a, ha, hax⟩, fun ⟨a, ha, hax⟩ ↦ ⟨a, ha, hax⟩⟩
    rw [heq]
    exact (isCompact_range (continuous_subtype_val.sub
      (α.continuous.comp continuous_subtype_val))).isClosed
  rw [hsym_iff_L]
  refine ⟨fun hle x hx ↦ ?_, fun hle v hv ↦ ?_⟩
  · have hann_le : annihilatorDual Kneg ≤ annihilatorDual Kpos :=
      fun v hv ↦ (hann_pos v).mpr (hle v ((hann_neg v).mp hv))
    have hx_primal : x ∈ annihilatorPrimal (annihilatorDual Kpos) := fun y hy ↦ hy x hx
    have hx_primal_neg : x ∈ annihilatorPrimal (annihilatorDual Kneg) :=
      annihilatorPrimal_antitone hann_le hx_primal
    rwa [annihilatorPrimal_annihilatorDual hKneg_closed] at hx_primal_neg
  · exact (hann_pos v).mp (annihilatorDual_antitone hle ((hann_neg v).mpr hv))

/-- Conditional-symmetry characterization for independent identically distributed random variables
with compact subgroup Haar distribution $m_K$: under $I \pm \alpha \in \mathrm{Aut}(X)$, the
conditional distribution of $L_2 = \xi_1 + \alpha\xi_2$ given $L_1 = \xi_1 + \xi_2$ is symmetric
if and only if $K \subseteq (I + \alpha)^{-1}(I - \alpha)(K)$. -/
theorem isSymmetricCondDistrib_subgroupHaar_iff {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (K : AddSubgroup X) [CompactSpace K] (α : X ≃ₜ+ X)
    (hAdd : IsTopAut (fun x : X ↦ x + α x)) (hSub : IsTopAut (fun x : X ↦ x - α x))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ₁ ξ₂ : Ω → X} (hξ₁ : Measurable ξ₁) (hξ₂ : Measurable ξ₂) (hindep : IndepFun ξ₁ ξ₂ P)
    (hlaw₁ : P.map ξ₁ = subgroupHaar K) (hlaw₂ : P.map ξ₂ = subgroupHaar K) :
    IsSymmetricCondDistrib (fun ω ↦ ξ₁ ω + α (ξ₂ ω)) (fun ω ↦ ξ₁ ω + ξ₂ ω) P ↔
      (K : Set X) ⊆ hAdd.equiv.symm '' (hSub.equiv '' (K : Set X)) := by
  rw [isSymmetricCondDistrib_subgroupHaar_iff_map_le K α P hξ₁ hξ₂ hindep hlaw₁ hlaw₂]
  constructor
  · intro hle k hk
    have hk_pos : k + α k ∈ K.map (AddMonoidHom.id X + α.toAddMonoidHom) := ⟨k, hk, rfl⟩
    obtain ⟨m, hm, hm_eq⟩ := hle hk_pos
    refine ⟨m - α m, ⟨m, hm, hSub.equiv_apply m⟩, ?_⟩
    have h1 : hAdd.equiv k = m - α m := by
      rw [hAdd.equiv_apply]
      exact hm_eq.symm
    rw [← h1, hAdd.equiv.symm_apply_apply]
  · rintro hsub _ ⟨k, hk, rfl⟩
    obtain ⟨w, ⟨m, hm, rfl⟩, hwk⟩ := hsub hk
    refine ⟨m, hm, ?_⟩
    have h1 := congrArg hAdd.equiv hwk
    rw [hAdd.equiv.apply_symm_apply, hSub.equiv_apply, hAdd.equiv_apply] at h1
    exact h1

end Papers.arxiv_2304_00417
