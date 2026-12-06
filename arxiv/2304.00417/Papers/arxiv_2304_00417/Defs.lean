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

public import PaperLib.Topology.Algebra.Group.PontryaginDuality
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.GroupTheory.Torsion
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Analysis.Fourier.Pontryagin.Continuity
public import TauCeti.Analysis.Fourier.Pontryagin.Uniqueness
public import TauCeti.MeasureTheory.Group.OpenSubgroup.Basic
public import TauCeti.MeasureTheory.Group.TypeTags
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.PontryaginDual

import PaperLib.Analysis.Fourier.IdempotentMeasure.Basic

/-!
# Harmonic-Analytic and Probabilistic Foundations on Locally Compact Abelian Groups

This module develops under standard Lean axioms the harmonic-analytic and probabilistic
infrastructure on locally compact Hausdorff Abelian groups required for Feldman's characterization
of shifts of Haar distributions on compact open subgroups (`arXiv:2304.00417v1`).

## Main declarations

* `Papers.arxiv_2304_00417.DualGroup`, `Papers.arxiv_2304_00417.charPair`: additive character
  group $Y = \widehat{X}$ and bilinear character pairing $(x, y) \in \mathbb{T}$.
* `Papers.arxiv_2304_00417.annihilatorDual`, `Papers.arxiv_2304_00417.annihilatorPrimal`:
  annihilators $A(Y, K)$ and $A(X, E)$, double-annihilator identities, quotient-annihilator and
  subgroup-quotient topological group isomorphisms, and the compact identity-component / dual
  torsion identity $A(Y, c_X) = b_Y$.
* `Papers.arxiv_2304_00417.adjointAut`, `Papers.arxiv_2304_00417.IsTopAut`: adjoint
  automorphism $\tilde{\alpha} \in \mathrm{Aut}(Y)$ of $\alpha \in \mathrm{Aut}(X)$, topological
  automorphism predicate $I \pm \alpha \in \mathrm{Aut}(X)$, and Pontryagin biduality equivalences.
* `Papers.arxiv_2304_00417.lcaCharFun`, `Papers.arxiv_2304_00417.reflectMeasure`,
  `Papers.arxiv_2304_00417.symmetrizeMeasure`, `Papers.arxiv_2304_00417.eq_of_lcaCharFun_eq`:
  characteristic functions $\hat{\mu}(y) = \int_X (x, y)\,d\mu(x)$, reflection $\bar{\mu}$,
  symmetrization $\mu * \bar{\mu}$, and Fourier uniqueness on second-countable LCA groups.
* `Papers.arxiv_2304_00417.IsLCAGaussian`: Parthasarathy Gaussian distributions on LCA groups.
* `Papers.arxiv_2304_00417.subgroupHaar`, `Papers.arxiv_2304_00417.haarDist`: normalized Haar
  distributions $m_K$ on compact subgroups, characteristic function formula, and recovery of shifts
  from $\mu * \bar{\mu} = m_K$.
* `Papers.arxiv_2304_00417.HasNonzeroACPart`: non-vanishing absolutely continuous component with
  respect to Haar measure, positive Haar measure of support, open-subgroup restriction inheritance,
  and Riemann–Lebesgue uniform separation from $1$ on compact groups and $\mathbb{R}^n \times K$.
* `Papers.arxiv_2304_00417.IsSymmetricCondDistrib`: conditional symmetry via
  `ProbabilityTheory.condDistrib`, characteristic-function characterization of conditional symmetry
  of $L_2 = \xi_1 + \alpha\xi_2$ given $L_1 = \xi_1 + \xi_2$, subgroup invariance and quotient
  properties, support localization in $A(X, E)$, and the subgroup Haar conditional symmetry
  criterion $K \subseteq (I + \alpha)^{-1}(I - \alpha)(K)$.

## Source correspondence

* Section 1 (`arXiv:2304.00417v1`, lines 106–170): `DualGroup`, `charPair`, `annihilatorDual`,
  `annihilatorPrimal`, `annihilatorDual_connectedComponentOfZero_eq_torsion`, `adjointAut`,
  `IsTopAut`, `lcaCharFun`, `reflectMeasure`, `IsLCAGaussian`, `subgroupHaar`,
  `lcaCharFun_subgroupHaar`.
* Section 2 (`arXiv:2304.00417v1`, lines 177–296, 375–378): `HasNonzeroACPart`,
  `exists_charFun_re_le_of_compactSpace`, `IsSymmetricCondDistrib`,
  `isSymmetricCondDistrib_linearForms_iff`, `map_aut_eq_iff_annihilatorDual`,
  `quotientAut`, `lcaCharFun_map_quotientMk`, `charFunOneSubgroup`,
  `support_subset_annihilatorPrimal_charFunOneSubgroup`,
  `charFunOneSubgroup_comap_eq_bot`, `exists_eq_subgroupHaar_conv_dirac`.
* Section 3 (`arXiv:2304.00417v1`, lines 461–466): `isSymmetricCondDistrib_subgroupHaar_iff`.
* Section 4 (`arXiv:2304.00417v1`, lines 680–683): `exists_charFun_re_le_of_piReal_prod_compact`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ComplexConjugate ENNReal MeasureTheory NNReal Pointwise ProbabilityTheory Topology

namespace Papers.arxiv_2304_00417

/-! ### 1. Additive Character Group, Pairing, Annihilators, and Adjoint Automorphisms -/

/-- The additive Pontryagin character group $Y = \widehat{X}$ of an additive topological Abelian
group $X$, defined as `Additive (PontryaginDual (Multiplicative X))`. -/
abbrev DualGroup (X : Type*) [AddCommGroup X] [TopologicalSpace X] : Type _ :=
  Additive (PontryaginDual (Multiplicative X))

private def homeomorphOfMul (G : Type*) [TopologicalSpace G] : Additive G ≃ₜ G where
  toFun := Additive.toMul
  invFun := Additive.ofMul
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_toMul
  continuous_invFun := continuous_ofMul

private def homeomorphToAdd (X : Type*) [TopologicalSpace X] : Multiplicative X ≃ₜ X where
  toFun := Multiplicative.toAdd
  invFun := Multiplicative.ofAdd
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_toAdd
  continuous_invFun := continuous_ofAdd

scoped instance instT2SpaceMultiplicative (X : Type*) [TopologicalSpace X] [h : T2Space X] :
    T2Space (Multiplicative X) := h

scoped instance instT2SpaceAdditive (G : Type*) [TopologicalSpace G] [h : T2Space G] :
    T2Space (Additive G) := h

scoped instance instSecondCountableTopologyMultiplicative (X : Type*) [TopologicalSpace X]
    [h : SecondCountableTopology X] : SecondCountableTopology (Multiplicative X) := h

scoped instance instPolishSpaceDualGroup (X : Type*) [AddCommGroup X] [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] : PolishSpace (DualGroup X) :=
  (homeomorphOfMul (PontryaginDual (Multiplicative X))).isClosedEmbedding.polishSpace

/-- Scoped Borel measurable space instance on the Pontryagin dual group `DualGroup X`. -/
scoped instance instMeasurableSpaceDualGroup (X : Type*) [AddCommGroup X] [TopologicalSpace X] :
    MeasurableSpace (DualGroup X) :=
  borel (DualGroup X)

scoped instance instBorelSpaceDualGroup (X : Type*) [AddCommGroup X] [TopologicalSpace X] :
    BorelSpace (DualGroup X) :=
  ⟨rfl⟩

/-- Every second-countable locally compact Hausdorff Abelian group is Polish (via Pontryagin–van
Kampen biduality into the Polish character group of its Polish dual). -/
theorem polishSpace_of_lca (X : Type*) [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X] :
    PolishSpace X := by
  have _ : PolishSpace (PontryaginDual (PontryaginDual (Multiplicative X))) :=
    inferInstance
  exact (PontryaginDual.evalEquiv (Multiplicative X)).toHomeomorph.isClosedEmbedding.polishSpace

theorem standardBorelSpace_of_lca (X : Type*) [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] :
    StandardBorelSpace X := by
  have _ : PolishSpace X := polishSpace_of_lca X
  infer_instance

/-- Transport a continuous multiplicative equivalence between multiplicative topological groups to a
continuous additive equivalence between their `Additive` counterparts. -/
@[expose]
def continuousAddEquivOfMul {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) : Additive G ≃ₜ+ Additive H where
  toFun x := Additive.ofMul (e (Additive.toMul x))
  invFun y := Additive.ofMul (e.symm (Additive.toMul y))
  left_inv x := by simp
  right_inv y := by simp
  map_add' x₁ x₂ := by simp
  continuous_toFun := continuous_ofMul.comp (e.continuous.comp continuous_toMul)
  continuous_invFun := continuous_ofMul.comp (e.symm.continuous.comp continuous_toMul)

/-- Transport a continuous additive equivalence between additive topological groups to a continuous
multiplicative equivalence between their `Multiplicative` counterparts. -/
@[expose]
def continuousMulEquivOfAdd {X Z : Type*} [AddGroup X] [TopologicalSpace X]
    [AddGroup Z] [TopologicalSpace Z] (e : X ≃ₜ+ Z) : Multiplicative X ≃ₜ* Multiplicative Z where
  toFun x := Multiplicative.ofAdd (e (Multiplicative.toAdd x))
  invFun z := Multiplicative.ofAdd (e.symm (Multiplicative.toAdd z))
  left_inv x := by simp
  right_inv z := by simp
  map_mul' x₁ x₂ := by simp
  continuous_toFun := continuous_ofAdd.comp (e.continuous.comp continuous_toAdd)
  continuous_invFun := continuous_ofAdd.comp (e.symm.continuous.comp continuous_toAdd)

/-- The canonical character pairing $(x, y) \in \mathbb{T}$ evaluating $y \in \widehat{X}$ at
$x \in X$. -/
@[expose]
def charPair {X : Type*} [AddCommGroup X] [TopologicalSpace X] (x : X) (y : DualGroup X) : Circle :=
  (Additive.toMul y) (Multiplicative.ofAdd x)

lemma charPair_def {X : Type*} [AddCommGroup X] [TopologicalSpace X] (x : X) (y : DualGroup X) :
    charPair x y = (Additive.toMul y) (Multiplicative.ofAdd x) := rfl

@[ext]
theorem dualGroup_ext {X : Type*} [AddCommGroup X] [TopologicalSpace X] {y₁ y₂ : DualGroup X}
    (h : ∀ x : X, charPair x y₁ = charPair x y₂) : y₁ = y₂ :=
  Additive.toMul.injective (PontryaginDual.ext fun x ↦ h (Multiplicative.toAdd x))

@[simp, grind =]
theorem charPair_zero_left {X : Type*} [AddCommGroup X] [TopologicalSpace X] (y : DualGroup X) :
    charPair (0 : X) y = 1 :=
  _root_.map_one (Additive.toMul y)

@[simp, grind =]
theorem charPair_zero_right {X : Type*} [AddCommGroup X] [TopologicalSpace X] (x : X) :
    charPair x (0 : DualGroup X) = 1 := rfl

@[simp, grind =]
theorem charPair_add_left {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    (x₁ x₂ : X) (y : DualGroup X) :
    charPair (x₁ + x₂) y = charPair x₁ y * charPair x₂ y := by
  rw [charPair_def, ofAdd_add, _root_.map_mul]; rfl

@[simp, grind =]
theorem charPair_add_right {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    (x : X) (y₁ y₂ : DualGroup X) :
    charPair x (y₁ + y₂) = charPair x y₁ * charPair x y₂ := by
  rw [charPair_def, toMul_add]; rfl

@[simp, grind =]
theorem charPair_neg_left {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    (x : X) (y : DualGroup X) :
    charPair (-x) y = (charPair x y)⁻¹ := by
  rw [charPair_def, ofAdd_neg, map_inv]; rfl

@[simp, grind =]
theorem charPair_neg_right {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    (x : X) (y : DualGroup X) :
    charPair x (-y) = (charPair x y)⁻¹ := by
  rw [charPair_def, toMul_neg]; rfl

@[simp, grind =]
theorem charPair_sub_left {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    (x₁ x₂ : X) (y : DualGroup X) :
    charPair (x₁ - x₂) y = charPair x₁ y * (charPair x₂ y)⁻¹ := by
  rw [sub_eq_add_neg, charPair_add_left, charPair_neg_left]

@[simp, grind =]
theorem charPair_sub_right {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    (x : X) (y₁ y₂ : DualGroup X) :
    charPair x (y₁ - y₂) = charPair x y₁ * (charPair x y₂)⁻¹ := by
  rw [sub_eq_add_neg, charPair_add_right, charPair_neg_right]

@[simp, grind =]
theorem charPair_nsmul_left {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    (n : ℕ) (x : X) (y : DualGroup X) :
    charPair (n • x) y = (charPair x y) ^ n := by
  rw [charPair_def, ofAdd_nsmul, map_pow]; rfl

@[simp, grind =]
theorem charPair_nsmul_right {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    (n : ℕ) (x : X) (y : DualGroup X) :
    charPair x (n • y) = (charPair x y) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [succ_nsmul, charPair_add_right, ih, pow_succ]

@[simp, grind =]
theorem charPair_zsmul_left {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    (n : ℤ) (x : X) (y : DualGroup X) :
    charPair (n • x) y = (charPair x y) ^ n := by
  rw [charPair_def, ofAdd_zsmul, map_zpow]; rfl

@[simp, grind =]
theorem charPair_zsmul_right {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    (n : ℤ) (x : X) (y : DualGroup X) :
    charPair x (n • y) = (charPair x y) ^ n := by
  cases n with
  | ofNat k => simp [Int.ofNat_eq_natCast]
  | negSucc k => simp [zpow_negSucc]

theorem continuous_charPair_left {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    (y : DualGroup X) : Continuous (fun x : X ↦ charPair x y) :=
  (Additive.toMul y).continuous.comp continuous_ofAdd

theorem continuous_charPair_right {X : Type*} [AddCommGroup X] [TopologicalSpace X] (x : X) :
    Continuous (fun y : DualGroup X ↦ charPair x y) :=
  (continuous_eval_const (F := Multiplicative X →ₜ* Circle) (Multiplicative.ofAdd x)).comp
    continuous_toMul

theorem continuous_charPair {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] :
    Continuous (fun p : X × DualGroup X ↦ charPair p.1 p.2) :=
  (continuous_eval (F := Multiplicative X →ₜ* Circle)).comp
    ((continuous_toMul.comp continuous_snd).prodMk (continuous_ofAdd.comp continuous_fst))

/-- Canonical Pontryagin–van Kampen biduality $X \simeq_{\mathrm{t}+} \widehat{\widehat{X}}$ for
any locally compact Hausdorff Abelian group $X$. -/
def bidualEquiv (X : Type*) [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [LocallyCompactSpace X] [T2Space X] : X ≃ₜ+ DualGroup (DualGroup X) :=
  let e₁ : Multiplicative X ≃ₜ* PontryaginDual (PontryaginDual (Multiplicative X)) :=
    PontryaginDual.evalEquiv (Multiplicative X)
  let e₂ : Multiplicative (DualGroup X) ≃ₜ* PontryaginDual (Multiplicative X) :=
    { toFun := fun y ↦ Additive.toMul (Multiplicative.toAdd y)
      invFun := fun χ ↦ Multiplicative.ofAdd (Additive.ofMul χ)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_toMul.comp continuous_toAdd
      continuous_invFun := continuous_ofAdd.comp continuous_ofMul }
  let e₃ := e₁.trans (PontryaginDual.congr e₂.symm)
  { toFun := fun x ↦ Additive.ofMul (e₃ (Multiplicative.ofAdd x))
    invFun := fun Φ ↦ Multiplicative.toAdd (e₃.symm (Additive.toMul Φ))
    left_inv := fun x ↦ by
      change Multiplicative.toAdd (e₃.symm (e₃ (Multiplicative.ofAdd x))) = x
      rw [e₃.symm_apply_apply]; rfl
    right_inv := fun Φ ↦ by
      change Additive.ofMul (e₃ (e₃.symm (Additive.toMul Φ))) = Φ
      rw [e₃.apply_symm_apply]; rfl
    map_add' := fun x₁ x₂ ↦ by simp [e₃]
    continuous_toFun := continuous_ofMul.comp (e₃.continuous.comp continuous_ofAdd)
    continuous_invFun := continuous_toAdd.comp (e₃.symm.continuous.comp continuous_toMul) }

@[simp, grind =]
theorem charPair_bidualEquiv {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X] (x : X) (y : DualGroup X) :
    charPair y (bidualEquiv X x) = charPair x y := by
  simp [bidualEquiv, charPair_def]

@[simp, grind =]
theorem charPair_bidualEquiv_symm {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X]
    (Φ : DualGroup (DualGroup X)) (y : DualGroup X) :
    charPair ((bidualEquiv X).symm Φ) y = charPair y Φ := by
  simpa using (charPair_bidualEquiv ((bidualEquiv X).symm Φ) y).symm.trans
    (congrArg (charPair y) ((bidualEquiv X).apply_symm_apply Φ))

/-- Character separation from $0$ on a locally compact Hausdorff Abelian group. -/
theorem exists_charPair_ne_one_of_ne_zero {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X] {x : X} (hx : x ≠ 0) :
    ∃ y : DualGroup X, charPair x y ≠ 1 := by
  have hmul : Multiplicative.ofAdd x ≠ 1 := fun h ↦ hx (Multiplicative.ofAdd.injective h)
  obtain ⟨χ, hχ⟩ := PontryaginDual.exists_apply_ne_one_of_ne_one hmul
  exact ⟨Additive.ofMul χ, hχ⟩

/-- Product decomposition $\widehat{X \times Z} \simeq_{\mathrm{t}+} \widehat{X} \times \widehat{Z}$
of additive character groups. -/
@[expose]
def dualProdEquiv (X Z : Type*) [AddCommGroup X] [TopologicalSpace X]
    [AddCommGroup Z] [TopologicalSpace Z] :
    DualGroup (X × Z) ≃ₜ+ DualGroup X × DualGroup Z :=
  let eMul : Multiplicative (X × Z) ≃ₜ* Multiplicative X × Multiplicative Z :=
    { toFun := fun p ↦ (Multiplicative.ofAdd (Multiplicative.toAdd p).1,
        Multiplicative.ofAdd (Multiplicative.toAdd p).2)
      invFun := fun q ↦ Multiplicative.ofAdd (Multiplicative.toAdd q.1, Multiplicative.toAdd q.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := (continuous_ofAdd.comp (continuous_fst.comp continuous_toAdd)).prodMk
        (continuous_ofAdd.comp (continuous_snd.comp continuous_toAdd))
      continuous_invFun := continuous_ofAdd.comp
        ((continuous_toAdd.comp continuous_fst).prodMk (continuous_toAdd.comp continuous_snd)) }
  let eDual := (PontryaginDual.congr eMul).trans
    (PontryaginDual.prodMulEquiv (Multiplicative X) (Multiplicative Z))
  { toFun := fun χ ↦
      (Additive.ofMul (eDual (Additive.toMul χ)).1, Additive.ofMul (eDual (Additive.toMul χ)).2)
    invFun := fun p ↦ Additive.ofMul (eDual.symm (Additive.toMul p.1, Additive.toMul p.2))
    left_inv := fun χ ↦ by simp
    right_inv := fun ⟨y, z⟩ ↦ by simp
    map_add' := fun χ₁ χ₂ ↦ by
      have h := _root_.map_mul eDual (Additive.toMul χ₁) (Additive.toMul χ₂)
      exact Prod.ext (congrArg (fun p ↦ Additive.ofMul p.1) h)
        (congrArg (fun p ↦ Additive.ofMul p.2) h)
    continuous_toFun :=
      (continuous_ofMul.comp (continuous_fst.comp (eDual.continuous.comp continuous_toMul))).prodMk
        (continuous_ofMul.comp (continuous_snd.comp (eDual.continuous.comp continuous_toMul)))
    continuous_invFun := continuous_ofMul.comp (eDual.symm.continuous.comp
      ((continuous_toMul.comp continuous_fst).prodMk (continuous_toMul.comp continuous_snd))) }

@[simp, grind =]
theorem charPair_dualProdEquiv_symm {X Z : Type*} [AddCommGroup X] [TopologicalSpace X]
    [AddCommGroup Z] [TopologicalSpace Z] (p : X × Z) (q : DualGroup X × DualGroup Z) :
    charPair p ((dualProdEquiv X Z).symm q) = charPair p.1 q.1 * charPair p.2 q.2 := rfl

@[simp, grind =]
theorem charPair_fst_dualProdEquiv {X Z : Type*} [AddCommGroup X] [TopologicalSpace X]
    [AddCommGroup Z] [TopologicalSpace Z] (x : X) (χ : DualGroup (X × Z)) :
    charPair x (dualProdEquiv X Z χ).1 = charPair (x, 0) χ := rfl

@[simp, grind =]
theorem charPair_snd_dualProdEquiv {X Z : Type*} [AddCommGroup X] [TopologicalSpace X]
    [AddCommGroup Z] [TopologicalSpace Z] (z : Z) (χ : DualGroup (X × Z)) :
    charPair z (dualProdEquiv X Z χ).2 = charPair (0, z) χ := rfl

/-- Self-duality $\mathbb{R}^n \simeq_{\mathrm{t}+} \widehat{\mathbb{R}^n}$ sending
$\xi \in \mathbb{R}^n$ to $x \mapsto e^{2\pi i \sum_i \xi_i x_i}$. -/
def piRealDualEquiv (n : ℕ) : (Fin n → ℝ) ≃ₜ+ DualGroup (Fin n → ℝ) where
  toFun ξ := Additive.ofMul (PontryaginDual.piRealMulEquiv n (Multiplicative.ofAdd ξ))
  invFun χ := Multiplicative.toAdd ((PontryaginDual.piRealMulEquiv n).symm (Additive.toMul χ))
  left_inv ξ := by simp
  right_inv χ := by simp
  map_add' ξ₁ ξ₂ := by simp
  continuous_toFun :=
    continuous_ofMul.comp ((PontryaginDual.piRealMulEquiv n).continuous.comp continuous_ofAdd)
  continuous_invFun :=
    continuous_toAdd.comp ((PontryaginDual.piRealMulEquiv n).symm.continuous.comp continuous_toMul)

@[simp, grind =]
theorem charPair_piRealDualEquiv {n : ℕ} (x ξ : Fin n → ℝ) :
    charPair x (piRealDualEquiv n ξ) =
      AddCircle.toCircle ((∑ i : Fin n, ξ i * x i : ℝ) : AddCircle (1 : ℝ)) :=
  PontryaginDual.piRealMulEquiv_apply (Multiplicative.ofAdd ξ) (Multiplicative.ofAdd x)

/-- The **dual annihilator** $A(Y, K) = \{y \in \widehat{X} : \forall x \in K, (x, y) = 1\}$ of a
subgroup $K \le X$. -/
@[expose]
def annihilatorDual {X : Type*} [AddCommGroup X] [TopologicalSpace X] (K : AddSubgroup X) :
    AddSubgroup (DualGroup X) where
  carrier := {y : DualGroup X | ∀ x ∈ K, charPair x y = 1}
  zero_mem' _ _ := rfl
  add_mem' {y₁ y₂} h₁ h₂ x hx := by rw [charPair_add_right, h₁ x hx, h₂ x hx, mul_one]
  neg_mem' {y} hy x hx := by rw [charPair_neg_right, hy x hx, inv_one]

lemma annihilatorDual_def {X : Type*} [AddCommGroup X] [TopologicalSpace X] (K : AddSubgroup X) :
    (annihilatorDual K : Set (DualGroup X)) = {y : DualGroup X | ∀ x ∈ K, charPair x y = 1} := rfl

@[simp, grind =]
theorem mem_annihilatorDual {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    {K : AddSubgroup X} {y : DualGroup X} :
    y ∈ annihilatorDual K ↔ ∀ x ∈ K, charPair x y = 1 := Iff.rfl

/-- The **primal annihilator** $A(X, E) = \{x \in X : \forall y \in E, (x, y) = 1\}$ of a subgroup
$E \le \widehat{X}$. -/
@[expose]
def annihilatorPrimal {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    (E : AddSubgroup (DualGroup X)) : AddSubgroup X where
  carrier := {x : X | ∀ y ∈ E, charPair x y = 1}
  zero_mem' y _ := charPair_zero_left y
  add_mem' {x₁ x₂} h₁ h₂ y hy := by rw [charPair_add_left, h₁ y hy, h₂ y hy, mul_one]
  neg_mem' {x} hx y hy := by rw [charPair_neg_left, hx y hy, inv_one]

lemma annihilatorPrimal_def {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    (E : AddSubgroup (DualGroup X)) :
    (annihilatorPrimal E : Set X) = {x : X | ∀ y ∈ E, charPair x y = 1} := rfl

@[simp, grind =]
theorem mem_annihilatorPrimal {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    {E : AddSubgroup (DualGroup X)} {x : X} :
    x ∈ annihilatorPrimal E ↔ ∀ y ∈ E, charPair x y = 1 := Iff.rfl

lemma mem_annihilatorDual_iff_pontryaginAnnihilator {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] {K : AddSubgroup X} {y : DualGroup X} :
    y ∈ annihilatorDual K ↔ Additive.toMul y ∈ (AddSubgroup.toSubgroup K).pontryaginAnnihilator :=
  ⟨fun hy s hs ↦ hy (Multiplicative.toAdd s) hs, fun hy x hx ↦ hy (Multiplicative.ofAdd x) hx⟩

theorem isClosed_annihilatorDual {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    (K : AddSubgroup X) : IsClosed (annihilatorDual K : Set (DualGroup X)) := by
  have heq : (annihilatorDual K : Set (DualGroup X)) =
      Additive.toMul ⁻¹' ((AddSubgroup.toSubgroup K).pontryaginAnnihilator :
        Set (PontryaginDual (Multiplicative X))) :=
    Set.ext fun _ ↦ mem_annihilatorDual_iff_pontryaginAnnihilator
  rw [heq]
  exact (Subgroup.isClosed_pontryaginAnnihilator _).preimage continuous_toMul

theorem isClosed_annihilatorPrimal {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    (E : AddSubgroup (DualGroup X)) : IsClosed (annihilatorPrimal E : Set X) := by
  have heq : (annihilatorPrimal E : Set X) = ⋂ y ∈ E, {x : X | charPair x y = 1} := by
    ext x; simp
  rw [heq]
  exact isClosed_biInter fun y _ ↦ isClosed_singleton.preimage (continuous_charPair_left y)

@[simp]
theorem annihilatorDual_bot (X : Type*) [AddCommGroup X] [TopologicalSpace X] :
    annihilatorDual (⊥ : AddSubgroup X) = ⊤ := by
  ext y; simp

@[simp]
theorem annihilatorDual_top (X : Type*) [AddCommGroup X] [TopologicalSpace X] :
    annihilatorDual (⊤ : AddSubgroup X) = ⊥ := by
  ext y
  simp only [mem_annihilatorDual, AddSubgroup.mem_top, forall_true_left, AddSubgroup.mem_bot]
  exact ⟨fun h ↦ dualGroup_ext fun x ↦ (h x).trans (charPair_zero_right x).symm,
    fun h x ↦ by rw [h, charPair_zero_right]⟩

@[simp]
theorem annihilatorPrimal_bot (X : Type*) [AddCommGroup X] [TopologicalSpace X] :
    annihilatorPrimal (⊥ : AddSubgroup (DualGroup X)) = ⊤ := by
  ext x; simp

@[simp]
theorem annihilatorPrimal_top (X : Type*) [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X] :
    annihilatorPrimal (⊤ : AddSubgroup (DualGroup X)) = ⊥ := by
  ext x
  simp only [mem_annihilatorPrimal, AddSubgroup.mem_top, forall_true_left, AddSubgroup.mem_bot]
  refine ⟨fun h ↦ ?_, fun h y ↦ by rw [h, charPair_zero_left]⟩
  by_contra hx
  obtain ⟨y, hy⟩ := exists_charPair_ne_one_of_ne_zero hx
  exact hy (h y)

theorem annihilatorDual_antitone {X : Type*} [AddCommGroup X] [TopologicalSpace X] :
    Antitone (annihilatorDual (X := X)) :=
  fun _ _ hle _ hy x hx ↦ hy x (hle hx)

theorem annihilatorPrimal_antitone {X : Type*} [AddCommGroup X] [TopologicalSpace X] :
    Antitone (annihilatorPrimal (X := X)) :=
  fun _ _ hle _ hx y hy ↦ hx y (hle hy)

/-- If $K \le X$ is compact, its dual annihilator $A(Y, K)$ is open in $Y$. -/
theorem isOpen_annihilatorDual_of_isCompact {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    {K : AddSubgroup X} (hK : IsCompact (K : Set X)) :
    IsOpen (annihilatorDual K : Set (DualGroup X)) := by
  have hKm : IsCompact ((AddSubgroup.toSubgroup K : Subgroup (Multiplicative X)) :
      Set (Multiplicative X)) := by
    have heq : ((AddSubgroup.toSubgroup K : Subgroup (Multiplicative X)) :
        Set (Multiplicative X)) = Multiplicative.ofAdd '' (K : Set X) := by
      ext s
      exact ⟨fun hs ↦ ⟨Multiplicative.toAdd s, hs, rfl⟩, by rintro ⟨x, hx, rfl⟩; exact hx⟩
    rw [heq]
    exact hK.image continuous_ofAdd
  have heq : (annihilatorDual K : Set (DualGroup X)) =
      Additive.toMul ⁻¹' ((AddSubgroup.toSubgroup K).pontryaginAnnihilator :
        Set (PontryaginDual (Multiplicative X))) :=
    Set.ext fun _ ↦ mem_annihilatorDual_iff_pontryaginAnnihilator
  rw [heq]
  exact (Subgroup.isOpen_pontryaginAnnihilator_of_isCompact hKm).preimage continuous_toMul

/-- If $E \le Y$ is compact, its primal annihilator $A(X, E)$ is open in $X$. -/
theorem isOpen_annihilatorPrimal_of_isCompact {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X]
    {E : AddSubgroup (DualGroup X)} (hE : IsCompact (E : Set (DualGroup X))) :
    IsOpen (annihilatorPrimal E : Set X) := by
  have heq : (annihilatorPrimal E : Set X) =
      bidualEquiv X ⁻¹' (annihilatorDual E : Set (DualGroup (DualGroup X))) := by
    ext x; simp
  rw [heq]
  exact (isOpen_annihilatorDual_of_isCompact hE).preimage (bidualEquiv X).continuous

/-- If $K \le X$ is an open subgroup of a weakly locally compact Abelian group, its annihilator
$A(Y, K)$ is compact. -/
theorem isCompact_annihilatorDual_of_isOpen {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [WeaklyLocallyCompactSpace X]
    {K : AddSubgroup X} (hK : IsOpen (K : Set X)) :
    IsCompact (annihilatorDual K : Set (DualGroup X)) := by
  let Km : OpenSubgroup (Multiplicative X) :=
    { AddSubgroup.toSubgroup K with
      isOpen' := by
        change IsOpen (Multiplicative.toAdd ⁻¹' (K : Set X))
        exact hK.preimage continuous_toAdd }
  have _ : CompactSpace Km.toSubgroup.pontryaginAnnihilator :=
    Subgroup.compactSpace_pontryaginAnnihilator_of_openSubgroup Km
  have hcomp : IsCompact (Km.toSubgroup.pontryaginAnnihilator :
      Set (PontryaginDual (Multiplicative X))) :=
    isCompact_iff_compactSpace.mpr inferInstance
  have heq : (annihilatorDual K : Set (DualGroup X)) =
      Additive.ofMul '' (Km.toSubgroup.pontryaginAnnihilator :
        Set (PontryaginDual (Multiplicative X))) := by
    ext y
    constructor
    · intro hy
      exact ⟨Additive.toMul y, mem_annihilatorDual_iff_pontryaginAnnihilator.mp hy, rfl⟩
    · rintro ⟨χ, hχ, rfl⟩
      exact mem_annihilatorDual_iff_pontryaginAnnihilator.mpr hχ
  rw [heq]
  exact hcomp.image continuous_ofMul

/-- If $E \le Y$ is open in $Y$, its primal annihilator $A(X, E)$ is compact in $X$. -/
theorem isCompact_annihilatorPrimal_of_isOpen {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X]
    {E : AddSubgroup (DualGroup X)} (hE : IsOpen (E : Set (DualGroup X))) :
    IsCompact (annihilatorPrimal E : Set X) := by
  have hcomp := isCompact_annihilatorDual_of_isOpen hE
  have heq : (annihilatorPrimal E : Set X) =
      (bidualEquiv X).symm '' (annihilatorDual E : Set (DualGroup (DualGroup X))) := by
    ext x
    constructor
    · intro hx
      refine ⟨bidualEquiv X x, fun y hy ↦ ?_, (bidualEquiv X).symm_apply_apply x⟩
      rw [charPair_bidualEquiv]
      exact hx y hy
    · rintro ⟨Φ, hΦ, rfl⟩ y hy
      rw [charPair_bidualEquiv_symm]
      exact hΦ y hy
  rw [heq]
  exact hcomp.image (bidualEquiv X).symm.continuous

/-- **Double annihilator theorem (primal)**: $A(X, A(Y, K)) = K$ for every closed subgroup $K$ of
a locally compact Abelian group $X$. -/
theorem annihilatorPrimal_annihilatorDual {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] {K : AddSubgroup X}
    (hK : IsClosed (K : Set X)) :
    annihilatorPrimal (annihilatorDual K) = K := by
  have hKm : IsClosed ((AddSubgroup.toSubgroup K : Subgroup (Multiplicative X)) :
      Set (Multiplicative X)) := hK.preimage continuous_toAdd
  ext x
  have h := PontryaginDual.forall_apply_eq_one_iff_mem_of_isClosed hKm (Multiplicative.ofAdd x)
  refine ⟨fun hx ↦ h.mp fun χ hχ ↦ hx (Additive.ofMul χ)
      (mem_annihilatorDual_iff_pontryaginAnnihilator.mpr hχ),
    fun hx y hy ↦ hy x hx⟩

/-- **Double annihilator theorem (dual)**: $A(Y, A(X, E)) = E$ for every closed subgroup $E$ of the
dual group $Y$ of a locally compact Hausdorff Abelian group $X$. -/
theorem annihilatorDual_annihilatorPrimal {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X] {E : AddSubgroup (DualGroup X)}
    (hE : IsClosed (E : Set (DualGroup X))) :
    annihilatorDual (annihilatorPrimal E) = E := by
  have hdoub := annihilatorPrimal_annihilatorDual hE
  ext y
  have hmemE : y ∈ E ↔ y ∈ annihilatorPrimal (annihilatorDual E) := by rw [hdoub]
  rw [hmemE, mem_annihilatorPrimal, mem_annihilatorDual]
  refine ⟨fun hy Φ hΦ ↦ ?_, fun hy x hx ↦ ?_⟩
  · have hmem : (bidualEquiv X).symm Φ ∈ annihilatorPrimal E := fun z hz ↦ by
      rw [charPair_bidualEquiv_symm]; exact hΦ z hz
    rw [← charPair_bidualEquiv_symm]
    exact hy _ hmem
  · simpa [charPair_bidualEquiv] using hy (bidualEquiv X x) fun z hz ↦ by
      rw [charPair_bidualEquiv]; exact hx z hz

/-- **Quotient-annihilator duality**: $\widehat{X / K} \simeq_{\mathrm{t}+} A(Y, K)$ for any closed
subgroup $K$ of a weakly locally compact Abelian group $X$. -/
def quotientDualEquiv {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [WeaklyLocallyCompactSpace X] (K : AddSubgroup X) (hK : IsClosed (K : Set X)) :
    DualGroup (X ⧸ K) ≃ₜ+ annihilatorDual K :=
  let Km : Subgroup (Multiplicative X) := AddSubgroup.toSubgroup K
  have hKm : IsClosed (Km : Set (Multiplicative X)) := hK.preimage continuous_toAdd
  let fAdd : (X ⧸ K) →+ Additive (Multiplicative X ⧸ Km) :=
    QuotientAddGroup.lift K
      { toFun := fun x ↦ Additive.ofMul (QuotientGroup.mk (s := Km) (Multiplicative.ofAdd x))
        map_zero' := rfl
        map_add' := fun x₁ x₂ ↦ by rw [ofAdd_add, QuotientGroup.mk_mul, ofMul_mul] }
      fun x hx ↦ by
        change Additive.ofMul (QuotientGroup.mk (s := Km) (Multiplicative.ofAdd x)) = 0
        rw [ofMul_eq_zero, QuotientGroup.eq_one_iff]; exact hx
  let gMul : (Multiplicative X ⧸ Km) →* Multiplicative (X ⧸ K) :=
    QuotientGroup.lift Km
      { toFun := fun x ↦
          Multiplicative.ofAdd (QuotientAddGroup.mk (s := K) (Multiplicative.toAdd x))
        map_one' := rfl
        map_mul' := fun x₁ x₂ ↦ by rw [toAdd_mul, QuotientAddGroup.mk_add, ofAdd_add] }
      fun x hx ↦ by
        change Multiplicative.ofAdd (QuotientAddGroup.mk (s := K) (Multiplicative.toAdd x)) = 1
        rw [ofAdd_eq_one, QuotientAddGroup.eq_zero_iff]; exact hx
  let eQuot : Multiplicative (X ⧸ K) ≃ₜ* (Multiplicative X ⧸ Km) :=
    { toFun := fun q ↦ Additive.toMul (fAdd (Multiplicative.toAdd q))
      invFun := gMul
      left_inv := fun q ↦ by
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd q); rfl
      right_inv := fun q ↦ by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q; rfl
      map_mul' := fun q₁ q₂ ↦ by
        rw [toAdd_mul, map_add, toMul_add]
      continuous_toFun := by
        have hq : IsQuotientMap
            (fun x : X ↦ Multiplicative.ofAdd (QuotientAddGroup.mk (s := K) x)) :=
          Homeomorph.ofAdd.isQuotientMap.comp (QuotientAddGroup.isQuotientMap_mk K)
        exact hq.continuous_iff.mpr (QuotientGroup.continuous_mk.comp continuous_ofAdd)
      continuous_invFun :=
        (QuotientGroup.isQuotientMap_mk Km).continuous_iff.mpr
          (continuous_ofAdd.comp (QuotientAddGroup.continuous_mk.comp continuous_toAdd)) }
  let eDual :=
    (PontryaginDual.congr eQuot).trans (PontryaginDual.quotientDualEquivAnnihilator Km hKm)
  { toFun := fun ψ ↦
      ⟨Additive.ofMul (eDual (Additive.toMul ψ)).1,
        mem_annihilatorDual_iff_pontryaginAnnihilator.mpr (eDual (Additive.toMul ψ)).2⟩
    invFun := fun y ↦
      Additive.ofMul (eDual.symm ⟨Additive.toMul y.1,
        mem_annihilatorDual_iff_pontryaginAnnihilator.mp y.2⟩)
    left_inv := fun ψ ↦ by simp
    right_inv := fun y ↦ Subtype.ext (by simp)
    map_add' := fun ψ₁ ψ₂ ↦ Subtype.ext (congrArg (fun u ↦ Additive.ofMul u.1)
      (_root_.map_mul eDual (Additive.toMul ψ₁) (Additive.toMul ψ₂)))
    continuous_toFun := (continuous_ofMul.comp
      (continuous_subtype_val.comp (eDual.continuous.comp continuous_toMul))).subtype_mk _
    continuous_invFun := continuous_ofMul.comp (eDual.symm.continuous.comp
      ((continuous_toMul.comp continuous_subtype_val).subtype_mk _)) }

@[simp, grind =]
theorem charPair_quotientDualEquiv {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [WeaklyLocallyCompactSpace X] {K : AddSubgroup X}
    (hK : IsClosed (K : Set X)) (ψ : DualGroup (X ⧸ K)) (x : X) :
    charPair x (quotientDualEquiv K hK ψ).1 = charPair (QuotientAddGroup.mk x) ψ := by
  simp only [quotientDualEquiv, charPair_def, ContinuousMulEquiv.trans_apply]
  rfl

@[simp, grind =]
theorem charPair_quotientDualEquiv_symm_mk {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [WeaklyLocallyCompactSpace X] {K : AddSubgroup X}
    (hK : IsClosed (K : Set X)) (y : annihilatorDual K) (x : X) :
    charPair (QuotientAddGroup.mk x) ((quotientDualEquiv K hK).symm y) = charPair x y.1 := by
  have h := charPair_quotientDualEquiv hK ((quotientDualEquiv K hK).symm y) x
  rw [(quotientDualEquiv K hK).apply_symm_apply] at h
  exact h.symm

/-- Primal quotient-annihilator isomorphism $\widehat{X / A(X, E)} \simeq_{\mathrm{t}+} E$ for any
closed subgroup $E \le \widehat{X}$ on an LCA group $X$. -/
def primalQuotientDualEquiv {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X]
    (E : AddSubgroup (DualGroup X)) (hE : IsClosed (E : Set (DualGroup X))) :
    DualGroup (X ⧸ annihilatorPrimal E) ≃ₜ+ E :=
  (quotientDualEquiv (annihilatorPrimal E) (isClosed_annihilatorPrimal E)).trans <|
    let heq := annihilatorDual_annihilatorPrimal hE
    { toFun := fun y ↦ ⟨y.1, SetLike.ext_iff.mp heq y.1 |>.mp y.2⟩
      invFun := fun y ↦ ⟨y.1, SetLike.ext_iff.mp heq y.1 |>.mpr y.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }

@[simp, grind =]
theorem charPair_primalQuotientDualEquiv {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X]
    {E : AddSubgroup (DualGroup X)} (hE : IsClosed (E : Set (DualGroup X)))
    (ψ : DualGroup (X ⧸ annihilatorPrimal E)) (x : X) :
    charPair x (primalQuotientDualEquiv E hE ψ).1 = charPair (QuotientAddGroup.mk x) ψ := by
  simp [primalQuotientDualEquiv]

@[simp, grind =]
theorem charPair_primalQuotientDualEquiv_symm_mk {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X]
    {E : AddSubgroup (DualGroup X)} (hE : IsClosed (E : Set (DualGroup X)))
    (y : E) (x : X) :
    charPair (QuotientAddGroup.mk x) ((primalQuotientDualEquiv E hE).symm y) = charPair x y.1 := by
  have h := charPair_primalQuotientDualEquiv hE ((primalQuotientDualEquiv E hE).symm y) x
  rw [(primalQuotientDualEquiv E hE).apply_symm_apply] at h
  exact h.symm

/-- **Subgroup-quotient duality**: $\widehat{K} \simeq_{\mathrm{t}+} Y / A(Y, K)$ for any closed
subgroup $K \le X$ of a locally compact Hausdorff Abelian group $X$. -/
def subgroupDualEquiv {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [LocallyCompactSpace X] [T2Space X] (K : AddSubgroup X) (hK : IsClosed (K : Set X)) :
    DualGroup K ≃ₜ+ (DualGroup X ⧸ annihilatorDual K) :=
  let Km : Subgroup (Multiplicative X) := AddSubgroup.toSubgroup K
  have hKm : IsClosed (Km : Set (Multiplicative X)) := hK.preimage continuous_toAdd
  let eSub : Multiplicative K ≃ₜ* Km :=
    { toFun := fun k ↦
        ⟨Multiplicative.ofAdd (Multiplicative.toAdd k).1, (Multiplicative.toAdd k).2⟩
      invFun := fun k ↦ Multiplicative.ofAdd ⟨Multiplicative.toAdd k.1, k.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := (continuous_ofAdd.comp
        (continuous_subtype_val.comp continuous_toAdd)).subtype_mk _
      continuous_invFun := continuous_ofAdd.comp
        ((continuous_toAdd.comp continuous_subtype_val).subtype_mk _) }
  let eDual := (PontryaginDual.congr eSub).trans
    (PontryaginDual.subgroupDualEquivQuotientAnnihilator Km hKm)
  let eQ : (PontryaginDual (Multiplicative X) ⧸ Km.pontryaginAnnihilator) ≃ₜ*
      Multiplicative (DualGroup X ⧸ annihilatorDual K) :=
    { toFun := QuotientGroup.lift Km.pontryaginAnnihilator
        { toFun := fun χ ↦ Multiplicative.ofAdd (QuotientAddGroup.mk (Additive.ofMul χ))
          map_one' := rfl
          map_mul' := fun χ₁ χ₂ ↦ by rw [ofMul_mul, QuotientAddGroup.mk_add, ofAdd_add] }
        fun χ hχ ↦ by
          change Multiplicative.ofAdd (QuotientAddGroup.mk (s := annihilatorDual K)
            (Additive.ofMul χ)) = 1
          rw [ofAdd_eq_one, QuotientAddGroup.eq_zero_iff]
          exact mem_annihilatorDual_iff_pontryaginAnnihilator.mpr hχ
      invFun := fun q ↦ QuotientAddGroup.lift (annihilatorDual K)
        { toFun := fun y ↦ Additive.ofMul (QuotientGroup.mk (Additive.toMul y))
          map_zero' := rfl
          map_add' := fun y₁ y₂ ↦ by rw [toMul_add, QuotientGroup.mk_mul, ofMul_mul] }
        (fun y hy ↦ by
          change Additive.ofMul (QuotientGroup.mk (s := Km.pontryaginAnnihilator)
            (Additive.toMul y)) = 0
          rw [ofMul_eq_zero, QuotientGroup.eq_one_iff]
          exact mem_annihilatorDual_iff_pontryaginAnnihilator.mp hy)
        (Multiplicative.toAdd q) |>.toMul
      left_inv := fun q ↦ by obtain ⟨χ, rfl⟩ := QuotientGroup.mk_surjective q; rfl
      right_inv := fun q ↦ by
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd q); rfl
      map_mul' := fun q₁ q₂ ↦ by
        obtain ⟨χ₁, rfl⟩ := QuotientGroup.mk_surjective q₁
        obtain ⟨χ₂, rfl⟩ := QuotientGroup.mk_surjective q₂
        change Multiplicative.ofAdd (QuotientAddGroup.mk (Additive.ofMul (χ₁ * χ₂))) = _
        rw [ofMul_mul, QuotientAddGroup.mk_add, ofAdd_add]; rfl
      continuous_toFun := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
        (continuous_ofAdd.comp (QuotientAddGroup.continuous_mk.comp continuous_ofMul))
      continuous_invFun := by
        have hq : IsQuotientMap (fun y : DualGroup X ↦
            Multiplicative.ofAdd (QuotientAddGroup.mk (s := annihilatorDual K) y)) :=
          Homeomorph.ofAdd.isQuotientMap.comp (QuotientAddGroup.isQuotientMap_mk _)
        exact hq.continuous_iff.mpr (QuotientGroup.continuous_mk.comp continuous_toMul) }
  let eAll := eDual.trans eQ
  { toFun := fun ψ ↦ Multiplicative.toAdd (eAll (Additive.toMul ψ))
    invFun := fun q ↦ Additive.ofMul (eAll.symm (Multiplicative.ofAdd q))
    left_inv := fun ψ ↦ by
      change Additive.ofMul (eAll.symm (eAll (Additive.toMul ψ))) = ψ
      rw [eAll.symm_apply_apply]; rfl
    right_inv := fun q ↦ by
      change Multiplicative.toAdd (eAll (eAll.symm (Multiplicative.ofAdd q))) = q
      rw [eAll.apply_symm_apply]; rfl
    map_add' := fun ψ₁ ψ₂ ↦ by simp [eAll]
    continuous_toFun := continuous_toAdd.comp (eAll.continuous.comp continuous_toMul)
    continuous_invFun := continuous_ofMul.comp (eAll.symm.continuous.comp continuous_ofAdd) }

@[simp, grind =]
theorem charPair_subgroupDualEquiv_symm_mk {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X] {K : AddSubgroup X}
    (hK : IsClosed (K : Set X)) (y : DualGroup X) (k : K) :
    charPair k ((subgroupDualEquiv K hK).symm (QuotientAddGroup.mk y)) = charPair k.1 y := by
  let Km : Subgroup (Multiplicative X) := AddSubgroup.toSubgroup K
  have hKm : IsClosed (Km : Set (Multiplicative X)) := hK.preimage continuous_toAdd
  let s : Km := ⟨Multiplicative.ofAdd k.1, k.2⟩
  exact PontryaginDual.subgroupDualEquivQuotientAnnihilator_symm_apply_mk hKm
    (Additive.toMul y) s

/-- Every continuous character on a closed subgroup $K \le X$ extends to $X$. -/
theorem exists_charPair_extension_of_isClosed {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X] {K : AddSubgroup X}
    (hK : IsClosed (K : Set X)) (ψ : DualGroup K) :
    ∃ y : DualGroup X, ∀ k : K, charPair k.1 y = charPair k ψ := by
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (subgroupDualEquiv K hK ψ)
  refine ⟨y, fun k ↦ ?_⟩
  rw [← charPair_subgroupDualEquiv_symm_mk hK y k, hy, (subgroupDualEquiv K hK).symm_apply_apply]

/-- **Connected component / torsion duality** (`§1`, line 114): on any compact Abelian group $X$,
the annihilator $A(Y, c_X)$ of the connected component of zero $c_X$ coincides with the torsion
subgroup $b_Y$ of the discrete character group $Y = \widehat{X}$. -/
theorem annihilatorDual_connectedComponentOfZero_eq_torsion (X : Type*) [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X] :
    annihilatorDual (AddSubgroup.connectedComponentOfZero X) =
      AddCommGroup.torsion (DualGroup X) := by
  let cM := Subgroup.connectedComponentOfOne (Multiplicative X)
  have hcM_eq : (AddSubgroup.toSubgroup (AddSubgroup.connectedComponentOfZero X)) = cM := by
    ext g
    change Multiplicative.toAdd g ∈ connectedComponent (0 : X) ↔
      g ∈ connectedComponent (1 : Multiplicative X)
    exact ⟨fun h ↦ by
        simpa using Homeomorph.ofAdd.continuous.image_connectedComponent_subset (0 : X)
          ⟨Multiplicative.toAdd g, h, rfl⟩,
      fun h ↦ by
        simpa using Homeomorph.ofAdd.symm.continuous.image_connectedComponent_subset
          (1 : Multiplicative X) ⟨g, h, rfl⟩⟩
  ext y
  rw [mem_annihilatorDual_iff_pontryaginAnnihilator, hcM_eq, AddCommGroup.mem_torsion]
  refine ⟨fun hy ↦ ?_, fun hy g hg ↦ ?_⟩
  · let Q := Multiplicative X ⧸ cM
    have hcM_closed : IsClosed (cM : Set (Multiplicative X)) := isClosed_connectedComponent
    have _ : T1Space Q := QuotientGroup.t1Space_iff.mpr hcM_closed
    let ψ : PontryaginDual Q :=
      (PontryaginDual.quotientDualEquivAnnihilator cM hcM_closed).symm ⟨Additive.toMul y, hy⟩
    let U : Set Q := ψ ⁻¹' Circle.centeredArc (Real.pi / 2)
    have hU_open : IsOpen U := (Circle.isOpen_centeredArc (Real.pi / 2)).preimage ψ.continuous
    have h1U : (1 : Q) ∈ U := by
      change ψ 1 ∈ Circle.centeredArc (Real.pi / 2)
      rw [_root_.map_one, Circle.mem_centeredArc (by linarith [Real.pi_pos])]
      simp [Real.pi_pos]
    obtain ⟨V, _, hV_sub⟩ :=
      TopologicalGroup.exists_compact_openSubgroup_subset_of_totallyDisconnectedSpace
        (G := Q) (hU_open.mem_nhds h1U)
    have hV_ann : ∀ v ∈ V.toSubgroup, ψ v = 1 := fun v hv ↦ by
      refine Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun n _ ↦ ?_
      rw [← map_pow]
      exact hV_sub (V.toSubgroup.pow_mem hv n)
    have _ : DiscreteTopology (Q ⧸ V.toSubgroup) := QuotientGroup.discreteTopology V.isOpen
    have _ : Finite (Q ⧸ V.toSubgroup) := finite_of_compact_of_discrete
    let _ : Fintype (Q ⧸ V.toSubgroup) := Fintype.ofFinite (Q ⧸ V.toSubgroup)
    let m : ℕ := Fintype.card (Q ⧸ V.toSubgroup)
    have hm_pos : 0 < m := Fintype.card_pos
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm_pos, dualGroup_ext fun x ↦ ?_⟩
    rw [charPair_zero_right, charPair_nsmul_right, ← charPair_nsmul_left]
    change (Additive.toMul y) (Multiplicative.ofAdd x ^ m) = 1
    have hmk : (Additive.toMul y) (Multiplicative.ofAdd x ^ m) =
        ψ (QuotientGroup.mk (Multiplicative.ofAdd x ^ m) : Q) :=
      (PontryaginDual.quotientDualEquivAnnihilator_symm_apply_mk hcM_closed
        ⟨Additive.toMul y, hy⟩ (Multiplicative.ofAdd x ^ m)).symm
    rw [hmk, QuotientGroup.mk_pow]
    have hmemV : (QuotientGroup.mk (Multiplicative.ofAdd x) : Q) ^ m ∈ V.toSubgroup := by
      let qx : Q := QuotientGroup.mk (Multiplicative.ofAdd x)
      let fbar : Q ⧸ V.toSubgroup := QuotientGroup.mk qx
      have hfbar : fbar ^ m = 1 := pow_card_eq_one
      exact (QuotientGroup.eq_one_iff (qx ^ m)).mp (by rwa [QuotientGroup.mk_pow])
    exact hV_ann _ hmemV
  · obtain ⟨m, hm_pos, hmy⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hy
    have _ : PreconnectedSpace cM :=
      Subtype.preconnectedSpace (s := (cM : Set (Multiplicative X)))
        isPreconnected_connectedComponent
    let χc : PontryaginDual cM :=
      (Additive.toMul y).comp ⟨cM.subtype, continuous_subtype_val⟩
    have hpow_apply : ∀ (n : ℕ) (k : cM), (χc ^ n) k = (χc k) ^ n := by
      intro n k
      induction n with
      | zero => rfl
      | succ d ih => rw [pow_succ, PontryaginDual.mul_apply, ih, pow_succ]
    have hpow : χc ^ m = 1 := PontryaginDual.ext fun k ↦ by
      rw [hpow_apply]
      change (charPair (Multiplicative.toAdd k.1) y) ^ m = 1
      rw [← charPair_nsmul_right, hmy, charPair_zero_right]
    have hχc_one : χc = 1 :=
      (PontryaginDual.instHasUniqueRootsOfPreconnectedSpace cM).pow_left_injective
        hm_pos.ne' (hpow.trans (one_pow m).symm)
    exact DFunLike.congr_fun hχc_one ⟨g, hg⟩

/-- The **adjoint automorphism** $\tilde{\alpha} \in \mathrm{Aut}(Y)$ of a topological automorphism
$\alpha \in \mathrm{Aut}(X)$, characterized by $(\alpha x, y) = (x, \tilde{\alpha} y)$. -/
@[expose]
def adjointAut {X : Type*} [AddCommGroup X] [TopologicalSpace X] (α : X ≃ₜ+ X) :
    DualGroup X ≃ₜ+ DualGroup X :=
  continuousAddEquivOfMul (PontryaginDual.congr (continuousMulEquivOfAdd α)).symm

lemma adjointAut_def {X : Type*} [AddCommGroup X] [TopologicalSpace X] (α : X ≃ₜ+ X) :
    adjointAut α =
      continuousAddEquivOfMul (PontryaginDual.congr (continuousMulEquivOfAdd α)).symm := rfl

@[simp, grind =]
theorem charPair_adjointAut {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    (α : X ≃ₜ+ X) (x : X) (y : DualGroup X) :
    charPair x (adjointAut α y) = charPair (α x) y := rfl

@[simp]
theorem adjointAut_refl (X : Type*) [AddCommGroup X] [TopologicalSpace X] :
    adjointAut (ContinuousAddEquiv.refl X) = ContinuousAddEquiv.refl (DualGroup X) := by
  ext y x; rfl

@[simp]
theorem adjointAut_symm {X : Type*} [AddCommGroup X] [TopologicalSpace X] (α : X ≃ₜ+ X) :
    (adjointAut α).symm = adjointAut α.symm := by
  ext y x; rfl

@[simp]
theorem adjointAut_trans {X : Type*} [AddCommGroup X] [TopologicalSpace X] (α β : X ≃ₜ+ X) :
    adjointAut (α.trans β) = (adjointAut β).trans (adjointAut α) := by
  ext y x; rfl

/-- Predicate $f \in \mathrm{Aut}(X)$ stating that a self-map $f : X \to X$ arises from a
topological group automorphism $X \simeq_{\mathrm{t}+} X$ (used for Feldman's condition
$I \pm \alpha \in \mathrm{Aut}(X)$). -/
@[expose]
def IsTopAut {X : Type*} [AddCommGroup X] [TopologicalSpace X] (f : X → X) : Prop :=
  ∃ β : X ≃ₜ+ X, (β : X → X) = f

lemma isTopAut_def {X : Type*} [AddCommGroup X] [TopologicalSpace X] (f : X → X) :
    IsTopAut f ↔ ∃ β : X ≃ₜ+ X, (β : X → X) = f := Iff.rfl

/-- Extract the bundled topological automorphism witnessing `IsTopAut f`. -/
def IsTopAut.equiv {X : Type*} [AddCommGroup X] [TopologicalSpace X] {f : X → X}
    (hf : IsTopAut f) : X ≃ₜ+ X :=
  Classical.choose hf

@[simp]
theorem IsTopAut.coe_equiv {X : Type*} [AddCommGroup X] [TopologicalSpace X] {f : X → X}
    (hf : IsTopAut f) : (hf.equiv : X → X) = f :=
  Classical.choose_spec hf

@[simp]
theorem IsTopAut.equiv_apply {X : Type*} [AddCommGroup X] [TopologicalSpace X] {f : X → X}
    (hf : IsTopAut f) (x : X) : hf.equiv x = f x :=
  congrFun hf.coe_equiv x

theorem isTopAut_id (X : Type*) [AddCommGroup X] [TopologicalSpace X] :
    IsTopAut (fun x : X ↦ x) :=
  ⟨ContinuousAddEquiv.refl X, rfl⟩

/-- Pontryagin biduality equivalence for $I + \alpha \in \mathrm{Aut}(X) \iff
I + \tilde{\alpha} \in \mathrm{Aut}(Y)$. -/
theorem isTopAut_id_add_iff_adjointAut {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X] (α : X ≃ₜ+ X) :
    IsTopAut (fun x : X ↦ x + α x) ↔ IsTopAut (fun y : DualGroup X ↦ y + adjointAut α y) := by
  refine ⟨fun ⟨β, hβ⟩ ↦ ⟨adjointAut β, funext fun y ↦ dualGroup_ext fun x ↦ ?_⟩,
    fun ⟨γ, hγ⟩ ↦ ?_⟩
  · have hβx : β x = x + α x := congrFun hβ x
    rw [charPair_adjointAut, hβx, charPair_add_left, charPair_add_right, charPair_adjointAut]
  · refine ⟨((bidualEquiv X).trans (adjointAut γ)).trans (bidualEquiv X).symm, funext fun x ↦ ?_⟩
    apply (bidualEquiv X).injective
    rw [ContinuousAddEquiv.trans_apply, ContinuousAddEquiv.trans_apply,
      ContinuousAddEquiv.apply_symm_apply]
    refine dualGroup_ext fun y ↦ ?_
    have hγy : γ y = y + adjointAut α y := congrFun hγ y
    rw [charPair_adjointAut, hγy, _root_.map_add]
    simp

/-- Pontryagin biduality equivalence for $I - \alpha \in \mathrm{Aut}(X) \iff
I - \tilde{\alpha} \in \mathrm{Aut}(Y)$. -/
theorem isTopAut_id_sub_iff_adjointAut {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X] (α : X ≃ₜ+ X) :
    IsTopAut (fun x : X ↦ x - α x) ↔ IsTopAut (fun y : DualGroup X ↦ y - adjointAut α y) := by
  refine ⟨fun ⟨β, hβ⟩ ↦ ⟨adjointAut β, funext fun y ↦ dualGroup_ext fun x ↦ ?_⟩,
    fun ⟨γ, hγ⟩ ↦ ?_⟩
  · have hβx : β x = x - α x := congrFun hβ x
    rw [charPair_adjointAut, hβx, charPair_sub_left, charPair_sub_right, charPair_adjointAut]
  · refine ⟨((bidualEquiv X).trans (adjointAut γ)).trans (bidualEquiv X).symm, funext fun x ↦ ?_⟩
    apply (bidualEquiv X).injective
    rw [ContinuousAddEquiv.trans_apply, ContinuousAddEquiv.trans_apply,
      ContinuousAddEquiv.apply_symm_apply]
    refine dualGroup_ext fun y ↦ ?_
    have hγy : γ y = y - adjointAut α y := congrFun hγ y
    rw [charPair_adjointAut, hγy, map_sub]
    simp

/-! ### 2. Characteristic Functions, Uniqueness, Gaussian & Subgroup Haar, and AC Component -/

/-- The **characteristic function** (Fourier–Stieltjes transform)
$\hat{\mu}(y) = \int_X (x, y)\,d\mu(x)$ of a Borel measure $\mu$ on $X$. -/
@[expose]
def lcaCharFun {X : Type*} [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (y : DualGroup X) : ℂ :=
  ∫ x, (charPair x y : ℂ) ∂μ

lemma lcaCharFun_def {X : Type*} [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (y : DualGroup X) :
    lcaCharFun μ y = ∫ x, (charPair x y : ℂ) ∂μ := rfl

theorem integrable_charPair {X : Type*} [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (y : DualGroup X) :
    Integrable (fun x : X ↦ (charPair x y : ℂ)) μ :=
  Integrable.of_bound
    (continuous_subtype_val.comp (continuous_charPair_left y)).aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by simp [Circle.norm_coe])

@[simp]
theorem lcaCharFun_zero_measure {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [MeasurableSpace X] (y : DualGroup X) :
    lcaCharFun (0 : Measure X) y = 0 := by
  simp [lcaCharFun_def]

@[simp]
theorem lcaCharFun_zero {X : Type*} [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) :
    lcaCharFun μ 0 = (μ.real Set.univ : ℂ) := by
  simp [lcaCharFun_def]

theorem lcaCharFun_zero_of_prob {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    lcaCharFun μ 0 = 1 := by
  simp

theorem lcaCharFun_add_measure {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ₁ μ₂ : Measure X)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (y : DualGroup X) :
    lcaCharFun (μ₁ + μ₂) y = lcaCharFun μ₁ y + lcaCharFun μ₂ y :=
  integral_add_measure (integrable_charPair μ₁ y) (integrable_charPair μ₂ y)

theorem norm_lcaCharFun_le_measureReal_univ {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) (y : DualGroup X) :
    ‖lcaCharFun μ y‖ ≤ μ.real Set.univ := by
  calc ‖∫ x, (charPair x y : ℂ) ∂μ‖
      ≤ ∫ x, ‖(charPair x y : ℂ)‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ _, (1 : ℝ) ∂μ := by simp [Circle.norm_coe]
    _ = μ.real Set.univ := by simp

theorem norm_lcaCharFun_le_one {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (y : DualGroup X) :
    ‖lcaCharFun μ y‖ ≤ 1 := by
  simpa using norm_lcaCharFun_le_measureReal_univ μ y

theorem lcaCharFun_re_le_one {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (y : DualGroup X) :
    (lcaCharFun μ y).re ≤ 1 :=
  (Complex.re_le_norm _).trans (norm_lcaCharFun_le_one μ y)

@[simp, grind =]
theorem lcaCharFun_dirac {X : Type*} [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (x : X) (y : DualGroup X) :
    lcaCharFun (Measure.dirac x) y = (charPair x y : ℂ) :=
  integral_dirac' _ x
    (continuous_subtype_val.comp (continuous_charPair_left y)).stronglyMeasurable

theorem lcaCharFun_map_continuousAddMonoidHom {X Z : Type*}
    [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [AddCommGroup Z] [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (f : X →+ Z) (hf : Continuous f) (μ : Measure X) (z : DualGroup Z) :
    lcaCharFun (μ.map f) z =
      lcaCharFun μ (Additive.ofMul ((Additive.toMul z).comp
        ⟨f.toMultiplicative, continuous_ofAdd.comp (hf.comp continuous_toAdd)⟩)) := by
  rw [lcaCharFun_def]
  exact integral_map hf.measurable.aemeasurable
    ((continuous_subtype_val.comp (continuous_charPair_left z)).aestronglyMeasurable)

@[simp, grind =]
theorem lcaCharFun_map_aut {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (α : X ≃ₜ+ X) (μ : Measure X) (y : DualGroup X) :
    lcaCharFun (μ.map α) y = lcaCharFun μ (adjointAut α y) := by
  rw [lcaCharFun_def]
  exact integral_map α.continuous.measurable.aemeasurable
    ((continuous_subtype_val.comp (continuous_charPair_left y)).aestronglyMeasurable)

private instance instMeasurableSpacePontryaginDual (G : Type*) [Monoid G] [TopologicalSpace G] :
    MeasurableSpace (PontryaginDual G) :=
  borel (PontryaginDual G)

private instance instBorelSpacePontryaginDual (G : Type*) [Monoid G] [TopologicalSpace G] :
    BorelSpace (PontryaginDual G) :=
  ⟨rfl⟩

private def toDualFiniteMeasure {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    FiniteMeasure (PontryaginDual (Multiplicative (DualGroup X))) :=
  let e : X ≃ₜ PontryaginDual (Multiplicative (DualGroup X)) :=
    (bidualEquiv X).toHomeomorph.trans (homeomorphOfMul _)
  ⟨μ.map e, Measure.isFiniteMeasure_map μ e⟩

private lemma lcaCharFun_eq_pontryaginMeasureTransform {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] (y : DualGroup X) :
    lcaCharFun μ y = (toDualFiniteMeasure μ).pontryaginMeasureTransform y := by
  let e : X ≃ₜ PontryaginDual (Multiplicative (DualGroup X)) :=
    (bidualEquiv X).toHomeomorph.trans (homeomorphOfMul _)
  rw [FiniteMeasure.pontryaginMeasureTransform_apply, lcaCharFun_def]
  have hmap := integral_map (μ := μ) e.continuous.measurable.aemeasurable
    (TauCeti.PontryaginDual.continuous_coe_eval_const (Multiplicative.ofAdd y)).aestronglyMeasurable
  exact (integral_congr_ae (Eventually.of_forall fun x ↦ by
    change (charPair x y : ℂ) = (charPair y (bidualEquiv X x) : ℂ)
    rw [charPair_bidualEquiv])).trans hmap.symm

/-- Continuity of the characteristic function $\hat{\mu}$ on $\widehat{X}$ for any inner-regular
finite Borel measure $\mu$ on a locally compact Hausdorff Abelian group $X$. -/
theorem continuous_lcaCharFun_of_innerRegular {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [μ.InnerRegular] :
    Continuous (lcaCharFun μ) := by
  let e : X ≃ₜ PontryaginDual (Multiplicative (DualGroup X)) :=
    (bidualEquiv X).toHomeomorph.trans (homeomorphOfMul _)
  have htight_μ : IsTightMeasureSet {μ} := isTightMeasureSet_singleton_of_innerRegular
  have htight_map : IsTightMeasureSet {(toDualFiniteMeasure μ).toMeasure} := by
    simpa [toDualFiniteMeasure] using htight_μ.map e.continuous
  have hcont := FiniteMeasure.continuous_pontryaginMeasureTransform (toDualFiniteMeasure μ)
    htight_map
  exact hcont.congr fun y ↦ (lcaCharFun_eq_pontryaginMeasureTransform μ y).symm

/-- Continuity of the characteristic function $\hat{\mu}$ on $\widehat{X}$ for any finite Borel
measure $\mu$ on a second-countable locally compact Hausdorff Abelian group $X$. -/
theorem continuous_lcaCharFun {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    Continuous (lcaCharFun μ) := by
  have _ : PolishSpace X := polishSpace_of_lca X
  exact continuous_lcaCharFun_of_innerRegular μ

/-- **Fourier–Stieltjes Uniqueness Theorem** for inner-regular finite Borel measures on any
locally compact Hausdorff Abelian group $X$. -/
theorem eq_of_lcaCharFun_eq_of_innerRegular {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {μ₁ μ₂ : Measure X}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [μ₁.InnerRegular] [μ₂.InnerRegular]
    (h : lcaCharFun μ₁ = lcaCharFun μ₂) : μ₁ = μ₂ := by
  let e : X ≃ₜ PontryaginDual (Multiplicative (DualGroup X)) :=
    (bidualEquiv X).toHomeomorph.trans (homeomorphOfMul _)
  have _ : (μ₁.map e).InnerRegular := Measure.InnerRegular.map e
  have _ : (μ₂.map e).InnerRegular := Measure.InnerRegular.map e
  have _ : (toDualFiniteMeasure μ₁).toMeasure.InnerRegular := ‹_›
  have _ : (toDualFiniteMeasure μ₂).toMeasure.InnerRegular := ‹_›
  have heq : toDualFiniteMeasure μ₁ = toDualFiniteMeasure μ₂ :=
    FiniteMeasure.ext_of_forall_pontryaginMeasureTransform_eq_of_innerRegular fun y ↦ by
      rw [← lcaCharFun_eq_pontryaginMeasureTransform μ₁ y,
        ← lcaCharFun_eq_pontryaginMeasureTransform μ₂ y, congrFun h y]
  have hmap : μ₁.map e = μ₂.map e := congrArg FiniteMeasure.toMeasure heq
  calc μ₁ = (μ₁.map e).map e.symm := by
        rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
        simp [Function.comp_def]
    _ = (μ₂.map e).map e.symm := by rw [hmap]
    _ = μ₂ := by
        rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
        simp [Function.comp_def]

/-- **Fourier–Stieltjes Uniqueness Theorem** on second-countable locally compact Hausdorff Abelian
groups: finite Borel measures with identical characteristic functions are equal. -/
theorem eq_of_lcaCharFun_eq {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {μ₁ μ₂ : Measure X}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h : lcaCharFun μ₁ = lcaCharFun μ₂) : μ₁ = μ₂ := by
  have _ : PolishSpace X := polishSpace_of_lca X
  exact eq_of_lcaCharFun_eq_of_innerRegular h

/-- Characteristic function of a convolution:
$\widehat{\mu_1 * \mu_2}(y) = \widehat{\mu_1}(y)\,\widehat{\mu_2}(y)$. -/
@[simp, grind =]
theorem lcaCharFun_conv {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ₁ μ₂ : Measure X) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (y : DualGroup X) :
    lcaCharFun (μ₁ ∗ μ₂) y = lcaCharFun μ₁ y * lcaCharFun μ₂ y := by
  have hint : Integrable (fun x : X ↦ (charPair x y : ℂ)) (μ₁ ∗ μ₂) := integrable_charPair _ y
  rw [lcaCharFun_def, integral_conv hint]
  simp_rw [charPair_add_left, Circle.coe_mul, integral_const_mul, integral_mul_const]
  rfl

/-- The **reflected measure** $\bar{\mu}$ defined by $\bar{\mu}(B) = \mu(-B)$ (`§1`, line 141). -/
@[expose]
def reflectMeasure {X : Type*} [AddCommGroup X] [MeasurableSpace X] (μ : Measure X) : Measure X :=
  μ.map Neg.neg

lemma reflectMeasure_def {X : Type*} [AddCommGroup X] [MeasurableSpace X] (μ : Measure X) :
    reflectMeasure μ = μ.map Neg.neg := rfl

instance instIsFiniteMeasureReflectMeasure {X : Type*} [AddCommGroup X] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] : IsFiniteMeasure (reflectMeasure μ) :=
  Measure.isFiniteMeasure_map μ Neg.neg

instance instIsProbabilityMeasureReflectMeasure {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] : IsProbabilityMeasure (reflectMeasure μ) :=
  (Measure.isProbabilityMeasure_map_iff continuous_neg.measurable.aemeasurable).mpr ‹_›

@[simp]
theorem reflectMeasure_apply {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) {B : Set X} (hB : MeasurableSet B) :
    reflectMeasure μ B = μ (-B) := by
  rw [reflectMeasure_def, Measure.map_apply continuous_neg.measurable hB]
  rfl

@[simp, grind =]
theorem lcaCharFun_reflectMeasure {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (y : DualGroup X) :
    lcaCharFun (reflectMeasure μ) y = conj (lcaCharFun μ y) := by
  have hmap : ∫ x, (charPair x y : ℂ) ∂(μ.map Neg.neg) = ∫ x, (charPair (-x) y : ℂ) ∂μ :=
    integral_map (μ := μ) continuous_neg.measurable.aemeasurable
      (f := fun x : X ↦ (charPair x y : ℂ))
      (continuous_subtype_val.comp (continuous_charPair_left y)).aestronglyMeasurable
  rw [lcaCharFun_def, reflectMeasure_def, hmap, lcaCharFun_def, ← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    change ((charPair (-x) y : Circle) : ℂ) = conj ((charPair x y : Circle) : ℂ)
    rw [charPair_neg_left, Circle.coe_inv_eq_conj])

/-- The **symmetrized measure** $\mu * \bar{\mu}$ (`§2`, line 289). -/
@[expose]
def symmetrizeMeasure {X : Type*} [AddCommGroup X] [MeasurableSpace X] (μ : Measure X) :
    Measure X :=
  μ ∗ reflectMeasure μ

lemma symmetrizeMeasure_def {X : Type*} [AddCommGroup X] [MeasurableSpace X] (μ : Measure X) :
    symmetrizeMeasure μ = μ ∗ reflectMeasure μ := rfl

instance instIsProbabilityMeasureSymmetrizeMeasure {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] : IsProbabilityMeasure (symmetrizeMeasure μ) := by
  rw [symmetrizeMeasure_def]
  infer_instance

@[simp, grind =]
theorem lcaCharFun_symmetrizeMeasure {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (y : DualGroup X) :
    lcaCharFun (symmetrizeMeasure μ) y = ((‖lcaCharFun μ y‖ ^ 2 : ℝ) : ℂ) := by
  rw [symmetrizeMeasure_def, lcaCharFun_conv, lcaCharFun_reflectMeasure, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

theorem lcaCharFun_symmetrizeMeasure_neg {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (y : DualGroup X) :
    lcaCharFun (symmetrizeMeasure μ) (-y) = lcaCharFun (symmetrizeMeasure μ) y := by
  have hneg : lcaCharFun μ (-y) = conj (lcaCharFun μ y) := by
    rw [lcaCharFun_def, lcaCharFun_def, ← integral_conj]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      change ((charPair x (-y) : Circle) : ℂ) = conj ((charPair x y : Circle) : ℂ)
      rw [charPair_neg_right, Circle.coe_inv_eq_conj])
  rw [lcaCharFun_symmetrizeMeasure, lcaCharFun_symmetrizeMeasure, hneg, RCLike.norm_conj]

/-- **Parthasarathy Gaussian distribution** on a locally compact Abelian group $X$:
a probability measure $\gamma$ whose characteristic function has the form
$\hat{\gamma}(y) = (x, y)\exp(-\varphi(y))$ for some $x \in X$ and continuous nonnegative function
$\varphi : \widehat{X} \to \mathbb{R}$ satisfying the parallelogram functional equation
$\varphi(u + v) + \varphi(u - v) = 2(\varphi(u) + \varphi(v))$. -/
@[expose]
def IsLCAGaussian {X : Type*} [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X]
    (γ : Measure X) : Prop :=
  IsProbabilityMeasure γ ∧
    ∃ (x : X) (φ : DualGroup X → ℝ),
      Continuous φ ∧ (∀ y, 0 ≤ φ y) ∧
      (∀ u v : DualGroup X, φ (u + v) + φ (u - v) = 2 * (φ u + φ v)) ∧
      ∀ y : DualGroup X, lcaCharFun γ y = (charPair x y : ℂ) * Real.exp (-φ y)

lemma isLCAGaussian_def {X : Type*} [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X]
    (γ : Measure X) :
    IsLCAGaussian γ ↔
      IsProbabilityMeasure γ ∧
        ∃ (x : X) (φ : DualGroup X → ℝ),
          Continuous φ ∧ (∀ y, 0 ≤ φ y) ∧
          (∀ u v : DualGroup X, φ (u + v) + φ (u - v) = 2 * (φ u + φ v)) ∧
          ∀ y : DualGroup X, lcaCharFun γ y = (charPair x y : ℂ) * Real.exp (-φ y) := Iff.rfl

/-- A **symmetric Parthasarathy Gaussian distribution** on $X$ (the `x = 0` case of
`IsLCAGaussian`, used in Section 4). -/
@[expose]
def IsSymmetricLCAGaussian {X : Type*} [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X]
    (γ : Measure X) : Prop :=
  IsProbabilityMeasure γ ∧
    ∃ φ : DualGroup X → ℝ,
      Continuous φ ∧ (∀ y, 0 ≤ φ y) ∧
      (∀ u v : DualGroup X, φ (u + v) + φ (u - v) = 2 * (φ u + φ v)) ∧
      ∀ y : DualGroup X, lcaCharFun γ y = Real.exp (-φ y)

lemma isSymmetricLCAGaussian_def {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [MeasurableSpace X] (γ : Measure X) :
    IsSymmetricLCAGaussian γ ↔
      IsProbabilityMeasure γ ∧
        ∃ φ : DualGroup X → ℝ,
          Continuous φ ∧ (∀ y, 0 ≤ φ y) ∧
          (∀ u v : DualGroup X, φ (u + v) + φ (u - v) = 2 * (φ u + φ v)) ∧
          ∀ y : DualGroup X, lcaCharFun γ y = Real.exp (-φ y) := Iff.rfl

theorem IsSymmetricLCAGaussian.isLCAGaussian {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [MeasurableSpace X] {γ : Measure X} (hγ : IsSymmetricLCAGaussian γ) :
    IsLCAGaussian γ := by
  rcases hγ with ⟨hprob, φ, hcont, hnn, hpar, hcf⟩
  exact ⟨hprob, 0, φ, hcont, hnn, hpar, fun y ↦ by rw [hcf y, charPair_zero_left]; simp⟩

/-- Degenerate point masses $E_x$ are Gaussian distributions (`φ = 0`). -/
theorem isLCAGaussian_dirac {X : Type*} [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (x : X) :
    IsLCAGaussian (Measure.dirac x) :=
  ⟨inferInstance, x, fun _ ↦ 0, continuous_const, fun _ ↦ le_rfl,
    fun _ _ ↦ by ring, fun y ↦ by rw [lcaCharFun_dirac]; simp⟩

/-- Convolving two Gaussian distributions produces a Gaussian distribution. -/
theorem IsLCAGaussian.conv {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {γ₁ γ₂ : Measure X} (h₁ : IsLCAGaussian γ₁) (h₂ : IsLCAGaussian γ₂) :
    IsLCAGaussian (γ₁ ∗ γ₂) := by
  rcases h₁ with ⟨hp₁, x₁, φ₁, hc₁, hnn₁, hpar₁, hcf₁⟩
  rcases h₂ with ⟨hp₂, x₂, φ₂, hc₂, hnn₂, hpar₂, hcf₂⟩
  refine ⟨inferInstance, x₁ + x₂, fun y ↦ φ₁ y + φ₂ y, hc₁.add hc₂,
    fun y ↦ add_nonneg (hnn₁ y) (hnn₂ y),
    fun u v ↦ by linear_combination hpar₁ u v + hpar₂ u v, fun y ↦ ?_⟩
  rw [lcaCharFun_conv, hcf₁ y, hcf₂ y, charPair_add_left, Circle.coe_mul,
    neg_add, Real.exp_add, Complex.ofReal_mul]
  ring

/-- Shifting a Gaussian distribution produces a Gaussian distribution. -/
theorem IsLCAGaussian.conv_dirac {X : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {γ : Measure X} (hγ : IsLCAGaussian γ) (x : X) :
    IsLCAGaussian (γ ∗ Measure.dirac x) :=
  hγ.conv (isLCAGaussian_dirac x)

/-- Pushing a Gaussian distribution forward along a continuous additive homomorphism yields a
Gaussian distribution. -/
theorem IsLCAGaussian.map_continuousAddMonoidHom {X Z : Type*}
    [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [AddCommGroup Z] [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {γ : Measure X} (hγ : IsLCAGaussian γ) (f : X →+ Z) (hf : Continuous f) :
    IsLCAGaussian (γ.map f) := by
  rcases hγ with ⟨hp, x, φ, hc, hnn, hpar, hcf⟩
  let fDual : DualGroup Z →+ DualGroup X :=
    { toFun := fun z ↦ Additive.ofMul ((Additive.toMul z).comp
        ⟨f.toMultiplicative, continuous_ofAdd.comp (hf.comp continuous_toAdd)⟩)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hfDual_cont : Continuous fDual :=
    continuous_ofMul.comp ((PontryaginDual.map
      ⟨f.toMultiplicative, continuous_ofAdd.comp (hf.comp continuous_toAdd)⟩).continuous.comp
      continuous_toMul)
  refine ⟨(Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).mpr hp,
    f x, fun z ↦ φ (fDual z), hc.comp hfDual_cont, fun z ↦ hnn (fDual z),
    fun u v ↦ by simpa [map_add, map_sub] using hpar (fDual u) (fDual v), fun z ↦ ?_⟩
  rw [lcaCharFun_map_continuousAddMonoidHom f hf γ z]
  exact hcf (fDual z)


end Papers.arxiv_2304_00417
