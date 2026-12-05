module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Cristina Câmara, André Guimarães,
   Jonathan R. Partington, "Paired operators and paired kernels", arXiv:2304.07252v2,
   https://arxiv.org/abs/2304.07252v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.CanonicalFactorization
public import Papers.arxiv_2304_07252.Basic

import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness

/-!
# Paired Kernels, Uniqueness Criteria, and Smirnov Representations

Formalizes the structure of paired kernels $\ker_{a,b} = \ker S_{a,b}$ on $L^2(\mathbb{T})$,
their relation to Toeplitz kernels via operator equivalence after extension, nontriviality and
triviality criteria for analytic/coanalytic symbols, inclusion and uniqueness relations among
paired kernels, and the Smirnov-class construction of the paired kernel containing a given
$L^2(\mathbb{T})$ vector in Lean with standard axioms, following M. C. Câmara, A. Guimarães, and
J. R. Partington, *Paired operators and paired kernels* (`arXiv:2304.07252`, Section 4).

## Main declarations

- `AreEquivalentOperators`, `AreEquivalentAfterExtension`, `kerEquivOfEquivalent`,
  `kerEquivOfEquivalentAfterExtension`, `areEquivalentOperators_pairedOp_of_isUnit_right`,
  `pairedKernel_eq_pairedKernel_one_of_isUnit_right`,
  `areEquivalentAfterExtension_toeplitz_pairedOp`,
  `areEquivalentAfterExtension_toeplitz_pairedOp_of_isUnit_right`, `kerToeplitzEquivPairedKernel`,
  `ker_toeplitz_map_eq_pairedKernelPlus`.
- `HasNontrivialInnerFactor`, `not_hasNontrivialInnerFactor_zero`,
  `hasNontrivialInnerFactor_iff_not_isOuterHardy`,
  `pairedKernel_eq_bot_of_analytic_coanalytic`,
  `pairedKernel_ne_bot_of_hasNontrivialInnerFactor`, `pairedKernel_ne_bot_of_not_isOuterHardy`,
  `pairedKernel_ne_bot_of_strictCoanalytic_analytic`,
  `eq_zero_of_mem_pairedKernel_of_measure_hardyProj_eq_zero_ne_zero`,
  `eq_zero_of_mem_pairedKernel_of_measure_cohardyProj_eq_zero_ne_zero`,
  `ae_hardyProj_ne_zero_and_cohardyProj_ne_zero_of_mem_pairedKernel`, `pairedKernel_eq_of_ae_mul`.
- `pairedKernel_le_iff_mul_eq`, `pairedKernel_eq_iff_mul_eq_of_ae_ne_zero`,
  `pairedKernel_eq_iff_mul_eq`, `pairedKernel_inf_ne_bot_iff_eq`,
  `pairedKernel_le_iff_eq_or_eq_bot`, `exists_hardyMultiplier_ae_ne_zero_mul_eq`,
  `existsUnique_ae_ne_zero_pairedKernel_mem_iff`, `existsUnique_nondegenerate_pairedKernel_mem_iff`,
  `exists_counterexample_pairedKernel_eq_without_ae_ne_zero`,
  `exists_two_pairedKernels_mem_of_not_ae_ne_zero`,
  `hardyBasis_zero_not_mem_pairedKernel_of_ae_ne_zero`,
  `exists_unique_ae_ne_zero_pairedKernel_mem_not_nondegenerate`,
  `not_pairedKernel_eq_iff_mul_eq_unrestricted`, `not_pairedKernel_inf_ne_bot_iff_eq_unrestricted`,
  `not_pairedKernel_le_iff_eq_or_eq_bot_unrestricted`, `not_existsUnique_pairedKernel_mem`,
  `not_existsUnique_ae_ne_zero_pairedKernel_mem`, `not_existsUnique_nondegenerate_pairedKernel_mem`,
  `exists_nondegenerate_pairedKernel_mem_witness`.

## Source correspondence

- Section 4 (`main.tex` lines 455–620): equivalence after extension (`\label{eq:3.3}`,
  `\label{eq:3.5}`), Proposition 4.1 (`areEquivalentAfterExtension_toeplitz_pairedOp`,
  `areEquivalentAfterExtension_toeplitz_pairedOp_of_isUnit_right`), Remark 4.2 (`\label{rem:3.0}`),
  Eq. (4.7) (`\label{eq:3.7}`), Proposition 4.3 (`\label{prop:3.1}`), Corollaries 4.4–4.5
  (`\label{cor:3.2}`), Theorem 4.6, and negated-universal disproofs (`not_pairedKernel_*`,
  `not_existsUnique_*`). Sharp repaired statements and counterexamples for Proposition 4.3,
  Corollaries 4.4–4.5, and Theorem 4.6 are documented in `README.md#formalization-notes`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2304_07252

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private lemma volume_eq_muT : (volume : Measure UnitAddCircle) = μT := by
  simp [μT, AddCircle.volume_eq_smul_haarAddCircle]

private lemma fourierCoeff_l2_add (f g : CircleL2) (n : ℤ) :
    fourierCoeff (f + g : CircleL2) n = fourierCoeff f n + fourierCoeff g n := by
  simp only [← fourierBasis_repr, HilbertBasis.repr_apply_apply, inner_add_right]

private lemma fourierCoeff_l2_sub (f g : CircleL2) (n : ℤ) :
    fourierCoeff (f - g : CircleL2) n = fourierCoeff f n - fourierCoeff g n := by
  simp only [← fourierBasis_repr, HilbertBasis.repr_apply_apply, inner_sub_right]

private lemma fourierCoeff_l2_smul (c : ℂ) (f : CircleL2) (n : ℤ) :
    fourierCoeff (c • f : CircleL2) n = c * fourierCoeff f n := by
  simp only [← fourierBasis_repr, HilbertBasis.repr_apply_apply, inner_smul_right]

private lemma mulOp_one_apply (f : CircleL2) :
    Lp.multiplicationOperator (1 : CircleLinf) f = f := by
  rw [← map_one (algebraMap ℂ CircleLinf), Lp.multiplicationOperator_algebraMap, one_smul,
    ContinuousLinearMap.id_apply]

private lemma mulOp_mul (a b : CircleLinf) (f : CircleL2) :
    Lp.multiplicationOperator (a * b) f =
      Lp.multiplicationOperator a (Lp.multiplicationOperator b f) :=
  DFunLike.congr_fun (Lp.multiplicationOperator_comp_multiplicationOperator a b).symm f

private lemma mulOp_sub_apply (a b : CircleLinf) (f : CircleL2) :
    Lp.multiplicationOperator (a - b) f =
      Lp.multiplicationOperator a f - Lp.multiplicationOperator b f := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ b, Lp.multiplicationOperator_add,
    Lp.multiplicationOperator_smul, add_apply, smul_apply, neg_one_smul, ← sub_eq_add_neg]

private lemma ne_zero_of_ae_l2_ne_zero {f : CircleL2} (hf : ∀ᵐ t ∂μT, f t ≠ 0) : f ≠ 0 := by
  intro h0; obtain ⟨t, hne, heq⟩ := (hf.and (h0 ▸ Lp.coeFn_zero ℂ 2 μT)).exists; exact hne heq

private def mkCLE {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (f : X →L[ℂ] Y) (g : Y →L[ℂ] X)
    (hl : ∀ x, g (f x) = x) (hr : ∀ y, f (g y) = y) : X ≃L[ℂ] Y where
  toFun := f; map_add' := f.map_add; map_smul' := f.map_smul; invFun := g
  left_inv := hl; right_inv := hr
  continuous_toFun := f.continuous; continuous_invFun := g.continuous
private lemma mkCLE_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (f : X →L[ℂ] Y) (g : Y →L[ℂ] X)
    (hl : ∀ x, g (f x) = x) (hr : ∀ y, f (g y) = y) (x : X) : (mkCLE f g hl hr) x = f x := rfl

/-! ### Operator equivalence, equivalence after extension, and Toeplitz kernels -/

section EquivalenceAndToeplitz

/-- Two bounded linear operators $T : X \to X$ and $S : Y \to Y$ on complex normed spaces are
*equivalent* if $T = E S F$ for topological linear isomorphisms $E : Y \simeq X$ and
$F : X \simeq Y$. -/
def AreEquivalentOperators {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (T : X →L[ℂ] X) (S : Y →L[ℂ] Y) : Prop :=
  ∃ (E : Y ≃L[ℂ] X) (F : X ≃L[ℂ] Y),
    T = E.toContinuousLinearMap ∘L S ∘L F.toContinuousLinearMap

/-- Explicit definition of `AreEquivalentOperators`. -/
theorem areEquivalentOperators_def {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (T : X →L[ℂ] X) (S : Y →L[ℂ] Y) :
    AreEquivalentOperators T S ↔ ∃ (E : Y ≃L[ℂ] X) (F : X ≃L[ℂ] Y),
      T = E.toContinuousLinearMap ∘L S ∘L F.toContinuousLinearMap := by rfl

/-- Unfolding characterization of `AreEquivalentOperators`. -/
@[simp, grind =] theorem areEquivalentOperators_iff {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (T : X →L[ℂ] X) (S : Y →L[ℂ] Y) :
    AreEquivalentOperators T S ↔ ∃ (E : Y ≃L[ℂ] X) (F : X ≃L[ℂ] Y),
      T = E.toContinuousLinearMap ∘L S ∘L F.toContinuousLinearMap := by rfl

/-- Operator equivalence is reflexive. -/
theorem AreEquivalentOperators.refl {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) : AreEquivalentOperators T T :=
  ⟨ContinuousLinearEquiv.refl ℂ X, ContinuousLinearEquiv.refl ℂ X, by ext x; simp⟩

/-- Operator equivalence is symmetric. -/
theorem AreEquivalentOperators.symm {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {T : X →L[ℂ] X} {S : Y →L[ℂ] Y}
    (h : AreEquivalentOperators T S) : AreEquivalentOperators S T := by
  rw [areEquivalentOperators_iff] at h ⊢
  rcases h with ⟨E, F, hTS⟩; exact ⟨E.symm, F.symm, by ext y; simp [hTS]⟩

/-- Operator equivalence is transitive. -/
theorem AreEquivalentOperators.trans {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {T : X →L[ℂ] X} {S : Y →L[ℂ] Y} {R : Z →L[ℂ] Z}
    (hTS : AreEquivalentOperators T S) (hSR : AreEquivalentOperators S R) :
    AreEquivalentOperators T R := by
  rw [areEquivalentOperators_iff] at hTS hSR ⊢
  rcases hTS with ⟨E₁, F₁, rfl⟩; rcases hSR with ⟨E₂, F₂, rfl⟩
  exact ⟨E₂.trans E₁, F₁.trans F₂, by ext x; simp⟩

/-- Equivalent bounded operators have linearly isomorphic kernels via $\ker T = F^{-1}(\ker S)$. -/
theorem kerEquivOfEquivalent {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {T : X →L[ℂ] X} {S : Y →L[ℂ] Y}
    (h : AreEquivalentOperators T S) :
    Nonempty (LinearMap.ker (T : X →ₗ[ℂ] X) ≃ₗ[ℂ] LinearMap.ker (S : Y →ₗ[ℂ] Y)) := by
  rw [areEquivalentOperators_iff] at h; rcases h with ⟨E, F, hTS⟩
  have hmem (x : X) : x ∈ LinearMap.ker (T : X →ₗ[ℂ] X) ↔
      F x ∈ LinearMap.ker (S : Y →ₗ[ℂ] Y) := by
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hTS,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, map_eq_zero_iff E E.injective]
  exact ⟨{
    toFun x := ⟨F x.1, (hmem x.1).mp x.2⟩
    map_add' x₁ x₂ := Subtype.ext (map_add F x₁.1 x₂.1)
    map_smul' c x := Subtype.ext (map_smul F c x.1)
    invFun y := ⟨F.symm y.1, (hmem (F.symm y.1)).mpr (by simp [y.2])⟩
    left_inv x := Subtype.ext (F.symm_apply_apply x.1)
    right_inv y := Subtype.ext (F.apply_symm_apply y.1) }⟩

/-- Two bounded operators $T : X \to X$ and $S : Y \to Y$ on complex normed spaces are
*equivalent after extension* if there exist complex Banach spaces $X'$ and $Y'$ such that
$T \oplus I_{X'}$ and $S \oplus I_{Y'}$ are equivalent operators. -/
def AreEquivalentAfterExtension.{u} {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (T : X →L[ℂ] X) (S : Y →L[ℂ] Y) : Prop :=
  ∃ (X' Y' : Type u) (_ : NormedAddCommGroup X') (_ : NormedSpace ℂ X') (_ : CompleteSpace X')
    (_ : NormedAddCommGroup Y') (_ : NormedSpace ℂ Y') (_ : CompleteSpace Y'),
    AreEquivalentOperators (T.prodMap (ContinuousLinearMap.id ℂ X'))
      (S.prodMap (ContinuousLinearMap.id ℂ Y'))

/-- Explicit definition of `AreEquivalentAfterExtension`. -/
theorem areEquivalentAfterExtension_def.{u} {X Y : Type u} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] (T : X →L[ℂ] X) (S : Y →L[ℂ] Y) :
    AreEquivalentAfterExtension T S ↔
      ∃ (X' Y' : Type u) (_ : NormedAddCommGroup X') (_ : NormedSpace ℂ X') (_ : CompleteSpace X')
        (_ : NormedAddCommGroup Y') (_ : NormedSpace ℂ Y') (_ : CompleteSpace Y'),
        AreEquivalentOperators (T.prodMap (ContinuousLinearMap.id ℂ X'))
          (S.prodMap (ContinuousLinearMap.id ℂ Y')) := by rfl

/-- Unfolding characterization of `AreEquivalentAfterExtension`. -/
@[simp, grind =] theorem areEquivalentAfterExtension_iff.{u} {X Y : Type u}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (T : X →L[ℂ] X) (S : Y →L[ℂ] Y) :
    AreEquivalentAfterExtension T S ↔
      ∃ (X' Y' : Type u) (_ : NormedAddCommGroup X') (_ : NormedSpace ℂ X') (_ : CompleteSpace X')
        (_ : NormedAddCommGroup Y') (_ : NormedSpace ℂ Y') (_ : CompleteSpace Y'),
        AreEquivalentOperators (T.prodMap (ContinuousLinearMap.id ℂ X'))
          (S.prodMap (ContinuousLinearMap.id ℂ Y')) := by rfl

private def kerProdIdEquiv {X X' : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup X'] [NormedSpace ℂ X'] (T : X →L[ℂ] X) :
    LinearMap.ker (T : X →ₗ[ℂ] X) ≃ₗ[ℂ]
      LinearMap.ker (T.prodMap (ContinuousLinearMap.id ℂ X') : (X × X') →ₗ[ℂ] (X × X')) where
  toFun x := ⟨(x.1, 0), Prod.ext x.2 rfl⟩
  map_add' _ _ := Subtype.ext (Prod.ext rfl (add_zero 0).symm)
  map_smul' c _ := Subtype.ext (Prod.ext rfl (smul_zero c).symm)
  invFun p := ⟨p.1.1, (Prod.mk.inj p.2).1⟩
  left_inv _ := Subtype.ext rfl
  right_inv p := Subtype.ext (Prod.ext rfl (Prod.mk.inj p.2).2.symm)

/-- Operators that are equivalent after Banach-space extension have linearly isomorphic kernels. -/
theorem kerEquivOfEquivalentAfterExtension.{u} {X Y : Type u} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {T : X →L[ℂ] X} {S : Y →L[ℂ] Y} (h : AreEquivalentAfterExtension T S) :
    Nonempty (LinearMap.ker (T : X →ₗ[ℂ] X) ≃ₗ[ℂ] LinearMap.ker (S : Y →ₗ[ℂ] Y)) := by
  rw [areEquivalentAfterExtension_iff] at h; rcases h with ⟨X', Y', _, _, _, _, _, _, heq⟩
  obtain ⟨e⟩ := kerEquivOfEquivalent heq
  exact ⟨(kerProdIdEquiv T).trans (e.trans (kerProdIdEquiv S).symm)⟩

private def mulUnitEquiv (u : CircleLinfˣ) : CircleL2 ≃L[ℂ] CircleL2 :=
  mkCLE (Lp.multiplicationOperator (u : CircleLinf)) (Lp.multiplicationOperator (↑u⁻¹ : CircleLinf))
    (fun f ↦ by rw [← mulOp_mul, Units.inv_mul, mulOp_one_apply])
    (fun f ↦ by rw [← mulOp_mul, Units.mul_inv, mulOp_one_apply])

/-- Factoring an invertible second symbol out of `pairedOp`: $S_{a,b} = M_b S_{a b^{-1}, 1}$. -/
theorem pairedOp_eq_mul_comp_pairedOp_one {a b : CircleLinf} (hb : IsUnit b) :
    pairedOp a b = Lp.multiplicationOperator b ∘L pairedOp (a * ↑hb.unit⁻¹) 1 := by
  ext f : 1
  rw [ContinuousLinearMap.comp_apply, pairedOp_apply, pairedOp_apply, map_add, ← mulOp_mul,
    ← mulOp_mul, mul_one, show b * (a * ↑hb.unit⁻¹) = a * (b * ↑hb.unit⁻¹) by ring,
    hb.mul_val_inv, mul_one]

/-- When $b \in \mathcal{G}L^\infty(\mathbb{T})$, $S_{a,b}$ is equivalent to $S_{a b^{-1}, 1}$. -/
theorem areEquivalentOperators_pairedOp_of_isUnit_right {a b : CircleLinf} (hb : IsUnit b) :
    AreEquivalentOperators (pairedOp a b) (pairedOp (a * ↑hb.unit⁻¹) 1) := by
  rw [areEquivalentOperators_iff]
  refine ⟨mulUnitEquiv hb.unit, ContinuousLinearEquiv.refl ℂ CircleL2, ?_⟩
  ext f : 1
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.refl_apply, mulUnitEquiv, mkCLE_apply, IsUnit.unit_spec] using
    DFunLike.congr_fun (pairedOp_eq_mul_comp_pairedOp_one hb) f

/-- When $b \in \mathcal{G}L^\infty(\mathbb{T})$, $\ker_{a,b} = \ker_{a b^{-1}, 1}$. -/
theorem pairedKernel_eq_pairedKernel_one_of_isUnit_right {a b : CircleLinf} (hb : IsUnit b) :
    pairedKernel a b = pairedKernel (a * ↑hb.unit⁻¹) 1 := by
  ext f
  rw [mem_pairedKernel_iff_pairedOp, mem_pairedKernel_iff_pairedOp,
    pairedOp_eq_mul_comp_pairedOp_one hb, ContinuousLinearMap.comp_apply,
    multiplicationOperator_eq_zero_iff_of_ae_ne_zero (ae_ne_zero_of_isUnit hb)]

private def extToCircleL2Map (G : CircleLinf) :
    (TauCeti.HardySpace × ↥TauCeti.hardySubmoduleᗮ) →L[ℂ] (CircleL2 × (Fin 0 → ℂ)) :=
  ContinuousLinearMap.inl ℂ CircleL2 (Fin 0 → ℂ) ∘L
    (TauCeti.hardySubmodule.subtypeL ∘L
        ContinuousLinearMap.fst ℂ TauCeti.HardySpace ↥TauCeti.hardySubmoduleᗮ +
      (TauCeti.hardySubmoduleᗮ).subtypeL ∘L
        (ContinuousLinearMap.snd ℂ TauCeti.HardySpace ↥TauCeti.hardySubmoduleᗮ -
          TauCeti.hankel G ∘L
            ContinuousLinearMap.fst ℂ TauCeti.HardySpace ↥TauCeti.hardySubmoduleᗮ))
private def extToCircleL2Inv (G : CircleLinf) :
    (CircleL2 × (Fin 0 → ℂ)) →L[ℂ] (TauCeti.HardySpace × ↥TauCeti.hardySubmoduleᗮ) :=
  (TauCeti.hardySubmodule.orthogonalProjectionOnto.prod
      (TauCeti.hankel G ∘L TauCeti.hardySubmodule.orthogonalProjectionOnto +
        (TauCeti.hardySubmoduleᗮ).orthogonalProjectionOnto)) ∘L
    ContinuousLinearMap.fst ℂ CircleL2 (Fin 0 → ℂ)
private lemma extToCircleL2Map_apply (G : CircleLinf)
    (u : TauCeti.HardySpace) (w : ↥TauCeti.hardySubmoduleᗮ) :
    extToCircleL2Map G (u, w) =
      ((u : CircleL2) + ((w - TauCeti.hankel G u : ↥TauCeti.hardySubmoduleᗮ) : CircleL2), 0) := rfl
private lemma extToCircleL2Inv_apply (G : CircleLinf) (f : CircleL2) (z : Fin 0 → ℂ) :
    extToCircleL2Inv G (f, z) =
      (TauCeti.hardySubmodule.orthogonalProjectionOnto f,
        TauCeti.hankel G (TauCeti.hardySubmodule.orthogonalProjectionOnto f) +
          (TauCeti.hardySubmoduleᗮ).orthogonalProjectionOnto f) := rfl
private def extEquivToCircleL2 (G : CircleLinf) :
    (TauCeti.HardySpace × ↥TauCeti.hardySubmoduleᗮ) ≃L[ℂ] (CircleL2 × (Fin 0 → ℂ)) :=
  mkCLE (extToCircleL2Map G) (extToCircleL2Inv G)
    (fun ⟨u, w⟩ ↦ by
      have hu : TauCeti.hardySubmodule.orthogonalProjectionOnto
          ((u : CircleL2) + ((w - TauCeti.hankel G u : ↥TauCeti.hardySubmoduleᗮ) : CircleL2)) =
          u := Subtype.ext (by
        rw [Submodule.coe_orthogonalProjectionOnto_apply, ← hardyProj_def]
        exact hardyProj_add_eq_left u.2 (w - TauCeti.hankel G u).2)
      have hw : (TauCeti.hardySubmoduleᗮ).orthogonalProjectionOnto
          ((u : CircleL2) + ((w - TauCeti.hankel G u : ↥TauCeti.hardySubmoduleᗮ) : CircleL2)) =
          w - TauCeti.hankel G u := Subtype.ext (by
        rw [Submodule.coe_orthogonalProjectionOnto_apply, ← cohardyProj_def]
        exact cohardyProj_add_eq_right u.2 (w - TauCeti.hankel G u).2)
      rw [extToCircleL2Map_apply, extToCircleL2Inv_apply, hu, hw, add_sub_cancel])
    (fun ⟨f, _⟩ ↦ Prod.ext (by
      rw [extToCircleL2Inv_apply, extToCircleL2Map_apply]
      change (TauCeti.hardySubmodule.orthogonalProjectionOnto f : CircleL2) +
        ((TauCeti.hankel G (TauCeti.hardySubmodule.orthogonalProjectionOnto f) +
          (TauCeti.hardySubmoduleᗮ).orthogonalProjectionOnto f -
          TauCeti.hankel G (TauCeti.hardySubmodule.orthogonalProjectionOnto f) :
          ↥TauCeti.hardySubmoduleᗮ) : CircleL2) = f
      rw [add_sub_cancel_left, Submodule.coe_orthogonalProjectionOnto_apply,
        Submodule.coe_orthogonalProjectionOnto_apply, ← hardyProj_def, ← cohardyProj_def,
        hardyProj_apply_add_cohardyProj_apply]) (Subsingleton.elim _ _))
private def extFromCircleL2Map :
    (CircleL2 × (Fin 0 → ℂ)) →L[ℂ] (TauCeti.HardySpace × ↥TauCeti.hardySubmoduleᗮ) :=
  (TauCeti.hardySubmodule.orthogonalProjectionOnto.prod
      (TauCeti.hardySubmoduleᗮ).orthogonalProjectionOnto) ∘L
    ContinuousLinearMap.fst ℂ CircleL2 (Fin 0 → ℂ)
private def extFromCircleL2Inv :
    (TauCeti.HardySpace × ↥TauCeti.hardySubmoduleᗮ) →L[ℂ] (CircleL2 × (Fin 0 → ℂ)) :=
  ContinuousLinearMap.inl ℂ CircleL2 (Fin 0 → ℂ) ∘L
    TauCeti.hardySubmodule.subtypeL.coprod (TauCeti.hardySubmoduleᗮ).subtypeL
private lemma extFromCircleL2Map_apply (f : CircleL2) (z : Fin 0 → ℂ) :
    extFromCircleL2Map (f, z) = (TauCeti.hardySubmodule.orthogonalProjectionOnto f,
      (TauCeti.hardySubmoduleᗮ).orthogonalProjectionOnto f) := rfl
private lemma extFromCircleL2Inv_apply (u : TauCeti.HardySpace) (w : ↥TauCeti.hardySubmoduleᗮ) :
    extFromCircleL2Inv (u, w) = ((u : CircleL2) + (w : CircleL2), 0) := rfl
private def extEquivFromCircleL2 :
    (CircleL2 × (Fin 0 → ℂ)) ≃L[ℂ] (TauCeti.HardySpace × ↥TauCeti.hardySubmoduleᗮ) :=
  mkCLE extFromCircleL2Map extFromCircleL2Inv
    (fun ⟨f, _⟩ ↦ Prod.ext (by
      rw [extFromCircleL2Map_apply, extFromCircleL2Inv_apply,
        Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_orthogonalProjectionOnto_apply,
        ← hardyProj_def, ← cohardyProj_def, hardyProj_apply_add_cohardyProj_apply])
      (Subsingleton.elim _ _))
    (fun ⟨u, w⟩ ↦ by
      rw [extFromCircleL2Inv_apply, extFromCircleL2Map_apply]
      exact Prod.ext
        (Subtype.ext (by rw [Submodule.coe_orthogonalProjectionOnto_apply, ← hardyProj_def]
                         exact hardyProj_add_eq_left u.2 w.2))
        (Subtype.ext (by rw [Submodule.coe_orthogonalProjectionOnto_apply, ← cohardyProj_def]
                         exact cohardyProj_add_eq_right u.2 w.2)))

private lemma hardyOrthoProj_coe_orthogonal {v : CircleL2} (hv : v ∈ TauCeti.hardySubmoduleᗮ) :
    TauCeti.hardySubmodule.orthogonalProjectionOnto v = 0 := by
  apply Subtype.ext; rw [Submodule.coe_orthogonalProjectionOnto_apply, ← hardyProj_def,
    Submodule.coe_zero]; exact (mem_hardySubmodule_orthogonal_iff_hardyProj_eq_zero _).mp hv
private lemma cohardyOrthoProj_mem (v : ↥TauCeti.hardySubmoduleᗮ) :
    (TauCeti.hardySubmoduleᗮ).orthogonalProjectionOnto (v : CircleL2) = v := by
  apply Subtype.ext; rw [Submodule.coe_orthogonalProjectionOnto_apply, ← cohardyProj_def]
  exact cohardyProj_eq_self_iff.mpr v.2

/-- Every Toeplitz operator $T_G : H^2(\mathbb{T}) \to H^2(\mathbb{T})$ ($G \in L^\infty$) is
equivalent after extension to the paired operator $S_{G,1}$ on $L^2(\mathbb{T})$. -/
theorem areEquivalentAfterExtension_toeplitz_pairedOp (G : CircleLinf) :
    AreEquivalentAfterExtension (TauCeti.toeplitz G) (pairedOp G 1) := by
  rw [areEquivalentAfterExtension_iff]
  refine ⟨↥TauCeti.hardySubmoduleᗮ, Fin 0 → ℂ, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ?_⟩
  rw [areEquivalentOperators_iff]; refine ⟨extEquivFromCircleL2, extEquivToCircleL2 G, ?_⟩
  apply ContinuousLinearMap.ext; rintro ⟨u, w⟩
  have hS : pairedOp G 1 ((u : CircleL2) +
      ((w - TauCeti.hankel G u : ↥TauCeti.hardySubmoduleᗮ) : CircleL2)) =
      Lp.multiplicationOperator G (u : CircleL2) +
        ((w - TauCeti.hankel G u : ↥TauCeti.hardySubmoduleᗮ) : CircleL2) := by
    rw [map_add, pairedOp_eq_of_mem_hardySubmodule G 1 u.2,
      pairedOp_eq_of_mem_orthogonal G 1 (w - TauCeti.hankel G u).2, mulOp_one_apply]
  have hlhs : ((TauCeti.toeplitz G).prodMap (ContinuousLinearMap.id ℂ ↥TauCeti.hardySubmoduleᗮ))
      (u, w) = (TauCeti.toeplitz G u, w) := rfl
  have hrhs : (extEquivFromCircleL2.toContinuousLinearMap ∘L
      ((pairedOp G 1).prodMap (ContinuousLinearMap.id ℂ (Fin 0 → ℂ))) ∘L
      (extEquivToCircleL2 G).toContinuousLinearMap) (u, w) =
      extFromCircleL2Map (pairedOp G 1 (extToCircleL2Map G (u, w)).1, 0) := rfl
  have hT : TauCeti.hardySubmodule.orthogonalProjectionOnto
      (Lp.multiplicationOperator G (u : CircleL2)) = TauCeti.toeplitz G u := by
    rw [TauCeti.toeplitz_apply]; rfl
  have hH : (TauCeti.hardySubmoduleᗮ).orthogonalProjectionOnto
      (Lp.multiplicationOperator G (u : CircleL2)) = TauCeti.hankel G u := by
    rw [TauCeti.hankel_apply]; rfl
  rw [hlhs, hrhs, extToCircleL2Map_apply, hS, extFromCircleL2Map_apply, map_add, map_add,
    hardyOrthoProj_coe_orthogonal (w - TauCeti.hankel G u).2, add_zero, hT,
    cohardyOrthoProj_mem (w - TauCeti.hankel G u), hH, add_sub_cancel]

private def prodIdCLE {Y Z Y' : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedAddCommGroup Y'] [NormedSpace ℂ Y']
    (E : Y ≃L[ℂ] Z) : (Y × Y') ≃L[ℂ] (Z × Y') :=
  mkCLE (E.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℂ Y'))
    (E.symm.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℂ Y'))
    (fun ⟨y, _⟩ ↦ Prod.ext (E.symm_apply_apply y) rfl)
    (fun ⟨z, _⟩ ↦ Prod.ext (E.apply_symm_apply z) rfl)

/-- When $b \in \mathcal{G}L^\infty(\mathbb{T})$, the Toeplitz operator $T_{a b^{-1}}$ is
equivalent after extension to the paired operator $S_{a,b}$. -/
theorem areEquivalentAfterExtension_toeplitz_pairedOp_of_isUnit_right
    {a b : CircleLinf} (hb : IsUnit b) :
    AreEquivalentAfterExtension (TauCeti.toeplitz (a * ↑hb.unit⁻¹)) (pairedOp a b) := by
  have hTS := (areEquivalentAfterExtension_iff _ _).mp
    (areEquivalentAfterExtension_toeplitz_pairedOp (a * ↑hb.unit⁻¹))
  have hSR := (areEquivalentOperators_iff _ _).mp
    (areEquivalentOperators_pairedOp_of_isUnit_right (a := a) hb).symm
  rcases hTS with ⟨X', Y', _, _, _, _, _, _, heq⟩; rcases hSR with ⟨E, F, hSR'⟩
  rw [areEquivalentAfterExtension_iff]
  refine ⟨X', Y', inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, heq.trans ⟨prodIdCLE E, prodIdCLE F, ?_⟩⟩
  apply ContinuousLinearMap.ext; rintro ⟨y, y'⟩
  change (pairedOp (a * ↑hb.unit⁻¹) 1 y, y') = (E (pairedOp a b (F y)), y')
  rw [hSR']; rfl

private lemma toeplitz_ker_mul_mem_orthogonal {G : CircleLinf} {f : TauCeti.HardySpace}
    (hf : TauCeti.toeplitz G f = 0) :
    -Lp.multiplicationOperator G (f : CircleL2) ∈ TauCeti.hardySubmoduleᗮ := by
  refine Submodule.neg_mem _ ((mem_hardySubmodule_orthogonal_iff_hardyProj_eq_zero _).mpr ?_)
  have hcoe := congrArg (Subtype.val : TauCeti.HardySpace → CircleL2) hf
  rwa [TauCeti.coe_toeplitz_apply, Submodule.coe_zero, ← Lp.multiplicationOperator_apply,
    ← hardyProj_def] at hcoe
private lemma ker_toeplitz_to_pairedKernel_mem (G : CircleLinf)
    (f : LinearMap.ker (TauCeti.toeplitz G : TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace)) :
    (f.1 : CircleL2) - Lp.multiplicationOperator G (f.1 : CircleL2) ∈ pairedKernel G 1 := by
  have horth := toeplitz_ker_mul_mem_orthogonal (f := f.1) f.2
  rw [mem_pairedKernel_iff, sub_eq_add_neg, hardyProj_add_eq_left f.1.2 horth,
    cohardyProj_add_eq_right f.1.2 horth, mulOp_one_apply, add_neg_cancel]
private lemma pairedKernel_to_ker_toeplitz_mem (G : CircleLinf) (φ : pairedKernel G 1) :
    TauCeti.hardySubmodule.orthogonalProjectionOnto φ.1 ∈
      LinearMap.ker (TauCeti.toeplitz G : TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace) := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]; apply Subtype.ext
  rw [TauCeti.coe_toeplitz_apply, Submodule.coe_zero, ← Lp.multiplicationOperator_apply,
    Submodule.coe_orthogonalProjectionOnto_apply, ← hardyProj_def]
  have hker := (mem_pairedKernel_iff G 1 φ.1).mp φ.2; rw [mulOp_one_apply] at hker
  rw [eq_neg_of_add_eq_zero_left hker, map_neg, hardyProj_cohardyProj, neg_zero]

/-- Explicit linear isomorphism $\ker T_G \simeq \ker_{G,1}$ whose inverse is induced by the
orthogonal projection $P^+$ onto $H^2(\mathbb{T})$. -/
def kerToeplitzEquivPairedKernel (G : CircleLinf) :
    LinearMap.ker (TauCeti.toeplitz G : TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace) ≃ₗ[ℂ]
      pairedKernel G 1 where
  toFun f := ⟨(f.1 : CircleL2) - Lp.multiplicationOperator G (f.1 : CircleL2),
    ker_toeplitz_to_pairedKernel_mem G f⟩
  map_add' _ _ := Subtype.ext (by simp only [Submodule.coe_add, map_add]; abel)
  map_smul' _ _ := Subtype.ext
    (by simp only [RingHom.id_apply, SetLike.val_smul, map_smul, smul_sub])
  invFun φ := ⟨TauCeti.hardySubmodule.orthogonalProjectionOnto φ.1,
    pairedKernel_to_ker_toeplitz_mem G φ⟩
  left_inv f := by
    ext1; apply Subtype.ext
    have horth := toeplitz_ker_mul_mem_orthogonal (f := f.1) f.2
    change (TauCeti.hardySubmodule.orthogonalProjectionOnto
      ((f.1 : CircleL2) - Lp.multiplicationOperator G (f.1 : CircleL2)) : CircleL2) = f.1
    rw [Submodule.coe_orthogonalProjectionOnto_apply, ← hardyProj_def, sub_eq_add_neg]
    exact hardyProj_add_eq_left f.1.2 horth
  right_inv φ := by
    ext1; have hker := (mem_pairedKernel_iff G 1 φ.1).mp φ.2; rw [mulOp_one_apply] at hker
    change (TauCeti.hardySubmodule.orthogonalProjectionOnto φ.1 : CircleL2) -
      Lp.multiplicationOperator G (TauCeti.hardySubmodule.orthogonalProjectionOnto φ.1 :
        CircleL2) = φ.1
    rw [Submodule.coe_orthogonalProjectionOnto_apply, ← hardyProj_def,
      eq_neg_of_add_eq_zero_left hker, sub_neg_eq_add, hardyProj_apply_add_cohardyProj_apply]

/-- Forward action of `kerToeplitzEquivPairedKernel`: $f \mapsto f - G f$. -/
theorem coe_kerToeplitzEquivPairedKernel_apply (G : CircleLinf)
    (f : LinearMap.ker (TauCeti.toeplitz G : TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace)) :
    ((kerToeplitzEquivPairedKernel G f : pairedKernel G 1) : CircleL2) =
      (f.1 : CircleL2) - Lp.multiplicationOperator G (f.1 : CircleL2) := by rfl

/-- Inverse action of `kerToeplitzEquivPairedKernel` induced by $P^+$. -/
theorem coe_kerToeplitzEquivPairedKernel_symm_apply (G : CircleLinf) (φ : pairedKernel G 1) :
    (((kerToeplitzEquivPairedKernel G).symm φ :
        LinearMap.ker (TauCeti.toeplitz G : TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace)).1 :
      CircleL2) = hardyProj φ.1 := by rw [hardyProj_def]; rfl

/-- Ambient identification $\ker T_G = P^+(\ker_{G,1}) = \ker^+_{G,1}$ inside $L^2(\mathbb{T})$. -/
theorem ker_toeplitz_map_eq_pairedKernelPlus (G : CircleLinf) :
    (LinearMap.ker (TauCeti.toeplitz G : TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace)).map
      TauCeti.hardySubmodule.subtypeL.toLinearMap = pairedKernelPlus G 1 := by
  ext g
  simp only [Submodule.mem_map, pairedKernelPlus_def, ContinuousLinearMap.coe_coe,
    Submodule.subtypeL_apply]
  constructor
  · rintro ⟨f, hf, rfl⟩; let φ := kerToeplitzEquivPairedKernel G ⟨f, hf⟩
    refine ⟨φ.1, φ.2, ?_⟩
    rw [← coe_kerToeplitzEquivPairedKernel_symm_apply G φ, LinearEquiv.symm_apply_apply]
  · rintro ⟨φ, hφ, rfl⟩; let f := (kerToeplitzEquivPairedKernel G).symm ⟨φ, hφ⟩
    exact ⟨f.1, f.2, coe_kerToeplitzEquivPairedKernel_symm_apply G ⟨φ, hφ⟩⟩

end EquivalenceAndToeplitz

/-! ### Boundary uniqueness helpers, multiplier criteria, Remark 4.2, and Eq. (4.7) -/

section MultiplierCriteriaAndBoundaryUniqueness

private lemma ae_ne_zero_of_mem_orthogonal_ne_zero {g : CircleL2}
    (hg : g ∈ TauCeti.hardySubmoduleᗮ) (hne : g ≠ 0) : ∀ᵐ t ∂μT, g t ≠ 0 := by
  let h : TauCeti.HardySpace :=
    ⟨Lp.multiplicationOperator circleZBar (star g),
      multiplicationOperator_circleZBar_star_mem_hardy hg⟩
  have hh_ne : h ≠ 0 := fun hh0 ↦ hne <| by
    have hnorm : ‖(h : CircleL2)‖ = ‖g‖ := by
      change ‖Lp.multiplicationOperator circleZBar (star g)‖ = ‖g‖
      rw [norm_multiplicationOperator_circleZBar, norm_star]
    rw [congrArg (Subtype.val : TauCeti.HardySpace → CircleL2) hh0, Submodule.coe_zero,
      norm_zero, eq_comm, norm_eq_zero] at hnorm
    exact hnorm
  filter_upwards [TauCeti.HardySpace.ae_ne_zero hh_ne,
    Lp.multiplicationOperator_ae circleZBar (star g), Lp.coeFn_star g] with t ht hmul hst
  change (Lp.multiplicationOperator circleZBar (star g)) t ≠ 0 at ht
  rw [hmul, smul_eq_mul, hst, Pi.star_apply] at ht
  exact star_ne_zero.mp (right_ne_zero_of_mul ht)
private lemma ae_ne_zero_of_mem_hardyMultiplierAlgebra {a : CircleLinf}
    (ha_an : a ∈ TauCeti.hardyMultiplierAlgebra) (ha : a ≠ 0) : ∀ᵐ t ∂μT, a t ≠ 0 := by
  let x : TauCeti.HardySpace := ⟨linftyToL2 a, (linftyToL2_mem_hardySubmodule_iff a).mpr ha_an⟩
  have hx_ne : x ≠ 0 := fun hx0 ↦ ha <| (linftyToL2_eq_zero_iff a).mp
    (congrArg (Subtype.val : TauCeti.HardySpace → CircleL2) hx0)
  filter_upwards [TauCeti.HardySpace.ae_ne_zero hx_ne, coeFn_linftyToL2 a] with t ht hcoe
  rwa [← hcoe]
private lemma ae_ne_zero_of_mem_coanalyticMultiplierAlgebra {b : CircleLinf}
    (hb_co : b ∈ coanalyticMultiplierAlgebra) (hb : b ≠ 0) : ∀ᵐ t ∂μT, b t ≠ 0 := by
  filter_upwards [ae_ne_zero_of_mem_hardyMultiplierAlgebra
    ((mem_coanalyticMultiplierAlgebra_iff b).mp hb_co) (star_ne_zero.mpr hb),
    Lp.coeFn_star b] with t ht hst
  rwa [hst, Pi.star_apply, star_ne_zero] at ht
private lemma innerMultiplier_mul_star {θ : CircleLinf} (hθ : TauCeti.IsInnerMultiplier θ) :
    θ * star θ = 1 := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_mul θ (star θ), Lp.coeFn_star θ, hθ.ae_norm_eq_one,
    Lp.coeFn_one (E := ℂ) (μ := μT)] with t hmul hst h1 hone
  rw [hmul, Pi.mul_apply, hst, Pi.star_apply, hone, Pi.one_apply, RCLike.star_def,
    mul_comm, Complex.conj_mul', h1]; norm_num

/-- When $a \in H^\infty(\mathbb{T}) \setminus \{0\}$ and
$b \in \overline{H^\infty(\mathbb{T})} \setminus \{0\}$, the paired kernel $\ker_{a,b}$ is
trivial. -/
theorem pairedKernel_eq_bot_of_analytic_coanalytic {a b : CircleLinf}
    (ha : a ≠ 0) (hb : b ≠ 0) (ha_an : a ∈ TauCeti.hardyMultiplierAlgebra)
    (hb_co : b ∈ coanalyticMultiplierAlgebra) : pairedKernel a b = ⊥ := by
  rw [eq_bot_iff]; intro f hf; rw [Submodule.mem_bot]
  have hker := (mem_pairedKernel_iff a b f).mp hf
  have ha0 : Lp.multiplicationOperator a (hardyProj f) = 0 :=
    eq_zero_of_mem_hardySubmodule_of_mem_orthogonal
      (multiplicationOperator_mem_hardySubmodule ha_an (hardyProj_mem f))
      (eq_neg_of_add_eq_zero_left hker ▸ Submodule.neg_mem _
        (multiplicationOperator_mem_hardySubmodule_orthogonal hb_co (cohardyProj_mem f)))
  rw [ha0, zero_add] at hker
  have hf_pos : hardyProj f = 0 := (multiplicationOperator_eq_zero_iff_of_ae_ne_zero
    (ae_ne_zero_of_mem_hardyMultiplierAlgebra ha_an ha) _).mp ha0
  have hf_neg : cohardyProj f = 0 := (multiplicationOperator_eq_zero_iff_of_ae_ne_zero
    (ae_ne_zero_of_mem_coanalyticMultiplierAlgebra hb_co hb) _).mp hker
  rw [← hardyProj_apply_add_cohardyProj_apply f, hf_pos, hf_neg, add_zero]

/-- A symbol $b \in L^\infty(\mathbb{T})$ *has a nontrivial inner factor* in $H^\infty(\mathbb{T})$
if $b = \theta h$ for a nonconstant inner multiplier $\theta$ and a nonzero
$h \in H^\infty(\mathbb{T})$. -/
def HasNontrivialInnerFactor (b : CircleLinf) : Prop :=
  ∃ θ h : CircleLinf, TauCeti.IsInnerMultiplier θ ∧
    (∀ c : ℂ, θ ≠ algebraMap ℂ CircleLinf c) ∧ h ∈ TauCeti.hardyMultiplierAlgebra ∧ h ≠ 0 ∧
    b = θ * h
/-- Explicit definition of `HasNontrivialInnerFactor`. -/
theorem hasNontrivialInnerFactor_def (b : CircleLinf) :
    HasNontrivialInnerFactor b ↔ ∃ θ h : CircleLinf, TauCeti.IsInnerMultiplier θ ∧
      (∀ c : ℂ, θ ≠ algebraMap ℂ CircleLinf c) ∧ h ∈ TauCeti.hardyMultiplierAlgebra ∧ h ≠ 0 ∧
      b = θ * h :=
  Iff.rfl
/-- Unfolding characterization of `HasNontrivialInnerFactor`. -/
@[simp, grind =] theorem hasNontrivialInnerFactor_iff {b : CircleLinf} :
    HasNontrivialInnerFactor b ↔ ∃ θ h : CircleLinf, TauCeti.IsInnerMultiplier θ ∧
      (∀ c : ℂ, θ ≠ algebraMap ℂ CircleLinf c) ∧ h ∈ TauCeti.hardyMultiplierAlgebra ∧ h ≠ 0 ∧
      b = θ * h :=
  Iff.rfl

/-- The zero symbol does not have a nontrivial inner factor. -/
theorem not_hasNontrivialInnerFactor_zero : ¬ HasNontrivialInnerFactor 0 := by
  rintro ⟨θ, h, hθ, -, -, hh_ne, h0⟩
  have h1 : (0 : CircleLinf) = h := by
    rw [show (0 : CircleLinf) = star θ * 0 by simp, h0, ← mul_assoc, mul_comm (star θ) θ,
      innerMultiplier_mul_star hθ, one_mul]
  exact hh_ne h1.symm

/-- For a nonzero symbol $b \in H^\infty(\mathbb{T})$, $b$ has a nontrivial inner factor if and
only if $T_b e_0 \in H^2(\mathbb{T})$ is not outer. -/
theorem hasNontrivialInnerFactor_iff_not_isOuterHardy {b : CircleLinf}
    (hb : b ≠ 0) (hb_an : b ∈ TauCeti.hardyMultiplierAlgebra) :
    HasNontrivialInnerFactor b ↔
      ¬ TauCeti.IsOuterHardy (TauCeti.toeplitz b (TauCeti.hardyBasis 0)) := by
  rw [hasNontrivialInnerFactor_iff]
  let fb : TauCeti.HardySpace := TauCeti.toeplitz b (TauCeti.hardyBasis 0)
  have hfb_coe : (fb : CircleL2) = linftyToL2 b := by
    rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hb_an,
      TauCeti.coe_hardyBasis, Nat.cast_zero, linftyToL2_apply, Lp.multiplicationOperator_apply]
  have hfb_ne : fb ≠ 0 := fun h0 ↦ hb <| (linftyToL2_eq_zero_iff b).mp
    (hfb_coe.symm.trans (congrArg (Subtype.val : TauCeti.HardySpace → CircleL2) h0))
  constructor
  · rintro ⟨θ, h, hθ, hθ_nc, hh_an, -, rfl⟩ hout
    have hfb_fac : fb = TauCeti.toeplitz θ (TauCeti.toeplitz h (TauCeti.hardyBasis 0)) := by
      dsimp only [fb]; rw [← ContinuousLinearMap.comp_apply, TauCeti.toeplitz_comp_of_analytic θ h
        ((TauCeti.mem_hardyMultiplierAlgebra_iff h).mp hh_an)]
    have hcomm : ∀ n : ℕ, Commute (TauCeti.toeplitz θ) (TauCeti.hardyShift ^ n) := fun n ↦ by
      rw [TauCeti.hardyShift_def]
      exact ((TauCeti.commute_toeplitz_fourierLp_one_iff θ).mpr
        hθ.mem_hardyMultiplierAlgebra).pow_right n
    have htop : (⊤ : Submodule ℂ TauCeti.HardySpace) ≤ (TauCeti.toeplitz θ).range := by
      rw [← (TauCeti.isOuterHardy_iff.mp hout).2]
      exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr <| by
        rintro _ ⟨n, rfl⟩
        refine ⟨(TauCeti.hardyShift ^ n) (TauCeti.toeplitz h (TauCeti.hardyBasis 0)), ?_⟩
        change TauCeti.toeplitz θ ((TauCeti.hardyShift ^ n) _) = (TauCeti.hardyShift ^ n) fb
        rw [hfb_fac, ← mul_apply_eq_comp, (hcomm n).eq, mul_apply_eq_comp])
        (TauCeti.isClosed_range_toeplitz_of_isInnerMultiplier hθ)
    obtain ⟨g, hg⟩ := htop (Submodule.mem_top : TauCeti.hardyBasis 0 ∈ ⊤)
    have hg_coe : (g : CircleL2) = linftyToL2 (star θ) := by
      have hcoe := congrArg (Subtype.val : TauCeti.HardySpace → CircleL2) hg
      rw [ContinuousLinearMap.coe_coe,
        TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ.mem_hardyMultiplierAlgebra,
        TauCeti.coe_hardyBasis, Nat.cast_zero, ← linftyToL2_one] at hcoe
      have hmul := congrArg (Lp.multiplicationOperator (star θ)) hcoe
      rwa [← mulOp_mul, mul_comm (star θ) θ, innerMultiplier_mul_star hθ, mulOp_one_apply,
        multiplicationOperator_linftyToL2, mul_one] at hmul
    obtain ⟨c, hc⟩ := (mem_hardyMultiplierAlgebra_and_coanalyticMultiplierAlgebra_iff θ).mp
      ⟨hθ.mem_hardyMultiplierAlgebra, (mem_coanalyticMultiplierAlgebra_iff θ).mpr
        ((linftyToL2_mem_hardySubmodule_iff (star θ)).mp (hg_coe ▸ g.2))⟩
    exact hθ_nc c hc
  · intro hnot_out
    obtain ⟨b_bl, s, g, hb_bl, hs, hg, hfac⟩ := TauCeti.exists_canonical_factorization hfb_ne
    let θ : CircleLinf := b_bl * s
    have hθ : TauCeti.IsInnerMultiplier θ := hb_bl.isInnerMultiplier.mul hs.isInnerMultiplier
    have hfb_θ : fb = TauCeti.toeplitz θ g := by
      rw [hfac, ← ContinuousLinearMap.comp_apply, TauCeti.toeplitz_comp_of_analytic b_bl s
        ((TauCeti.mem_hardyMultiplierAlgebra_iff s).mp
          hs.isInnerMultiplier.mem_hardyMultiplierAlgebra)]
    let h : CircleLinf := star θ * b
    have hbh : b = θ * h := by
      dsimp only [h]; rw [← mul_assoc, innerMultiplier_mul_star hθ, one_mul]
    have hl2_h : linftyToL2 h = (g : CircleL2) := by
      dsimp only [h]
      rw [← multiplicationOperator_linftyToL2, ← hfb_coe, hfb_θ,
        TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ.mem_hardyMultiplierAlgebra,
        ← mulOp_mul, mul_comm (star θ) θ, innerMultiplier_mul_star hθ, mulOp_one_apply]
    refine ⟨θ, h, hθ, fun c hc ↦ hnot_out ?_,
      (linftyToL2_mem_hardySubmodule_iff h).mp (hl2_h.symm ▸ g.2),
      right_ne_zero_of_mul (hbh ▸ hb), hbh⟩
    have hc_ne : c ≠ 0 := fun hc0 ↦ by
      rw [hc0, map_zero] at hc; exact TauCeti.not_isInnerMultiplier_zero (hc ▸ hθ)
    change TauCeti.IsOuterHardy fb
    rw [hfb_θ, hc, TauCeti.toeplitz_algebraMap, smul_apply, ContinuousLinearMap.id_apply]
    exact hg.smul hc_ne

/-- Canonical-factorization form: when $a \in \overline{H^\infty(\mathbb{T})}$ and
$b \in H^\infty(\mathbb{T}) \setminus \{0\}$ is such that $T_b e_0$ is not outer, $\ker_{a,b}$ is
nontrivial. -/
theorem pairedKernel_ne_bot_of_not_isOuterHardy {a b : CircleLinf}
    (hb : b ≠ 0) (ha_co : a ∈ coanalyticMultiplierAlgebra)
    (hb_an : b ∈ TauCeti.hardyMultiplierAlgebra)
    (hb_not_out : ¬ TauCeti.IsOuterHardy (TauCeti.toeplitz b (TauCeti.hardyBasis 0))) :
    pairedKernel a b ≠ ⊥ := by
  obtain ⟨θ, h, hθ, hθ_nc, hh_an, hh_ne, rfl⟩ :=
    (hasNontrivialInnerFactor_iff_not_isOuterHardy hb hb_an).mpr hb_not_out
  let c₀ : ℂ := fourierCoeff θ 0; let θ₀ : CircleLinf := θ - algebraMap ℂ CircleLinf c₀
  have hθ₀_ne : θ₀ ≠ 0 := sub_ne_zero.mpr (hθ_nc c₀)
  have hθ₀_an : θ₀ ∈ TauCeti.hardyMultiplierAlgebra :=
    Subalgebra.sub_mem _ hθ.mem_hardyMultiplierAlgebra (Subalgebra.algebraMap_mem _ c₀)
  have hfc0 : fourierCoeff θ₀ 0 = 0 := by
    rw [← fourierCoeff_linftyToL2, map_sub, fourierCoeff_l2_sub, fourierCoeff_linftyToL2,
      Algebra.algebraMap_eq_smul_one, map_smul, linftyToL2_one, fourierCoeff_l2_smul,
      coe_fourierBasis, TauCeti.fourierCoeff_fourierLp, ite_eq_left rfl, mul_one, sub_self]
  have hzb_θ₀_an : circleZBar * θ₀ ∈ TauCeti.hardyMultiplierAlgebra := by
    rw [TauCeti.mem_hardyMultiplierAlgebra_iff]; intro n hn
    rw [circleZBar_def, ← Lp.smul_eq_mul, TauCeti.fourierCoeff_fourierLp_smul]
    rcases lt_or_eq_of_le (by omega : n - -1 ≤ 0) with hlt | heq
    · exact (TauCeti.mem_hardyMultiplierAlgebra_iff θ₀).mp hθ₀_an _ hlt
    · rw [heq]; exact hfc0
  let q_pos : CircleLinf := circleZBar * θ₀ * h
  have hq_pos_ne : q_pos ≠ 0 := by
    apply ne_zero_of_ae_ne_zero
    filter_upwards [Lp.coeFn_mul (circleZBar * θ₀) h, Lp.coeFn_mul circleZBar θ₀,
      ae_ne_zero_of_isUnit isUnit_circleZBar,
      ae_ne_zero_of_mem_hardyMultiplierAlgebra hθ₀_an hθ₀_ne,
      ae_ne_zero_of_mem_hardyMultiplierAlgebra hh_an hh_ne] with t hm1 hm2 hzb ht0 hht
    rw [hm1, Pi.mul_apply, hm2, Pi.mul_apply]; exact mul_ne_zero (mul_ne_zero hzb ht0) hht
  let q_neg : CircleLinf := -(a * (1 - algebraMap ℂ CircleLinf c₀ * star θ) * circleZBar)
  have hq_neg_co0 : q_neg ∈ strictCoanalyticMultiplierSubmodule :=
    Submodule.neg_mem _ (mul_mem_strictCoanalyticMultiplierSubmodule
      (mul_mem ha_co (Subalgebra.sub_mem _ (one_mem _) (mul_mem (Subalgebra.algebraMap_mem _ c₀)
        ((star_mem_coanalyticMultiplierAlgebra_iff θ).mpr hθ.mem_hardyMultiplierAlgebra))))
      circleZBar_mem_strictCoanalyticMultiplierSubmodule)
  let φ : CircleL2 := linftyToL2 q_pos + linftyToL2 q_neg
  have hpos_mem : linftyToL2 q_pos ∈ TauCeti.hardySubmodule :=
    (linftyToL2_mem_hardySubmodule_iff q_pos).mpr (mul_mem hzb_θ₀_an hh_an)
  have hneg_mem : linftyToL2 q_neg ∈ TauCeti.hardySubmoduleᗮ :=
    (linftyToL2_mem_hardySubmodule_orthogonal_iff q_neg).mpr hq_neg_co0
  have hφ_mem : φ ∈ pairedKernel a (θ * h) := by
    rw [mem_pairedKernel_iff, hardyProj_add_eq_left hpos_mem hneg_mem,
      cohardyProj_add_eq_right hpos_mem hneg_mem, multiplicationOperator_linftyToL2,
      multiplicationOperator_linftyToL2, ← map_add]
    suffices a * q_pos + θ * h * q_neg = 0 by rw [this, map_zero]
    calc a * (circleZBar * (θ - algebraMap ℂ CircleLinf c₀) * h) +
          θ * h * -(a * (1 - algebraMap ℂ CircleLinf c₀ * star θ) * circleZBar)
        = a * circleZBar * h * (algebraMap ℂ CircleLinf c₀ * (θ * star θ - 1)) := by ring
      _ = 0 := by rw [innerMultiplier_mul_star hθ, sub_self, mul_zero, mul_zero]
  intro hbot; rw [hbot, Submodule.mem_bot] at hφ_mem
  have hp0 := congrArg hardyProj hφ_mem
  rw [hardyProj_add_eq_left hpos_mem hneg_mem, map_zero, linftyToL2_eq_zero_iff] at hp0
  exact hq_pos_ne hp0

/-- When $a \in \overline{H^\infty(\mathbb{T})}$ and $b \in H^\infty(\mathbb{T}) \setminus \{0\}$
has a nontrivial inner factor, the paired kernel $\ker_{a,b}$ is nontrivial. -/
theorem pairedKernel_ne_bot_of_hasNontrivialInnerFactor {a b : CircleLinf}
    (hb : b ≠ 0) (ha_co : a ∈ coanalyticMultiplierAlgebra)
    (hb_an : b ∈ TauCeti.hardyMultiplierAlgebra) (hb_in : HasNontrivialInnerFactor b) :
    pairedKernel a b ≠ ⊥ :=
  pairedKernel_ne_bot_of_not_isOuterHardy hb ha_co hb_an
    ((hasNontrivialInnerFactor_iff_not_isOuterHardy hb hb_an).mp hb_in)

/-- When $a \in \overline{H^\infty_0(\mathbb{T})}$ and
$b \in H^\infty(\mathbb{T}) \setminus \{0\}$, the paired kernel $\ker_{a,b}$ is nontrivial
(witnessed by $f = b - a$). -/
theorem pairedKernel_ne_bot_of_strictCoanalytic_analytic {a b : CircleLinf}
    (hb : b ≠ 0) (ha_co0 : a ∈ strictCoanalyticMultiplierSubmodule)
    (hb_an : b ∈ TauCeti.hardyMultiplierAlgebra) : pairedKernel a b ≠ ⊥ := by
  let φ : CircleL2 := linftyToL2 b + -linftyToL2 a
  have hpos : linftyToL2 b ∈ TauCeti.hardySubmodule :=
    (linftyToL2_mem_hardySubmodule_iff b).mpr hb_an
  have hneg : -linftyToL2 a ∈ TauCeti.hardySubmoduleᗮ :=
    Submodule.neg_mem _ ((linftyToL2_mem_hardySubmodule_orthogonal_iff a).mpr ha_co0)
  have hφ_mem : φ ∈ pairedKernel a b := by
    rw [mem_pairedKernel_iff, hardyProj_add_eq_left hpos hneg, cohardyProj_add_eq_right hpos hneg,
      map_neg, multiplicationOperator_linftyToL2, multiplicationOperator_linftyToL2, mul_comm b a,
      add_neg_cancel]
  intro hbot; rw [hbot, Submodule.mem_bot] at hφ_mem
  have hp0 := congrArg hardyProj hφ_mem
  rw [hardyProj_add_eq_left hpos hneg, map_zero, linftyToL2_eq_zero_iff] at hp0; exact hb hp0

/-- Boundary uniqueness for $\ker_{a,b}$ when $b \ne 0$ a.e.: if $\phi \in \ker_{a,b}$ and
$P^+ \phi$ vanishes on a set of positive Haar measure, then $\phi = 0$. -/
theorem eq_zero_of_mem_pairedKernel_of_measure_hardyProj_eq_zero_ne_zero_of_ae_ne_zero
    {a b : CircleLinf} (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0) {φ : CircleL2}
    (hφ : φ ∈ pairedKernel a b)
    (hmeas : (AddCircle.haarAddCircle (T := 1)) {t | hardyProj φ t = 0} ≠ 0) : φ = 0 := by
  have hpos0 : hardyProj φ = 0 := by
    by_contra hp_ne
    let x : TauCeti.HardySpace := ⟨hardyProj φ, hardyProj_mem φ⟩
    have hx_ne : x ≠ 0 := fun h0 ↦ hp_ne (congrArg (Subtype.val : TauCeti.HardySpace → CircleL2) h0)
    have hae := TauCeti.HardySpace.ae_ne_zero hx_ne; rw [ae_iff] at hae
    exact hmeas (by simpa using hae)
  have hker := (mem_pairedKernel_iff a b φ).mp hφ
  rw [hpos0, map_zero, zero_add, multiplicationOperator_eq_zero_iff_of_ae_ne_zero hb] at hker
  rw [← hardyProj_apply_add_cohardyProj_apply φ, hpos0, hker, add_zero]

/-- Boundary uniqueness for $\ker_{a,b}$ when $a \ne 0$ a.e.: if $\phi \in \ker_{a,b}$ and
$P^- \phi$ vanishes on a set of positive Haar measure, then $\phi = 0$. -/
theorem eq_zero_of_mem_pairedKernel_of_measure_cohardyProj_eq_zero_ne_zero_of_ae_ne_zero
    {a b : CircleLinf} (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0) {φ : CircleL2}
    (hφ : φ ∈ pairedKernel a b)
    (hmeas : (AddCircle.haarAddCircle (T := 1)) {t | cohardyProj φ t = 0} ≠ 0) : φ = 0 := by
  have hneg0 : cohardyProj φ = 0 := by
    by_contra hn_ne
    have hae := ae_ne_zero_of_mem_orthogonal_ne_zero (cohardyProj_mem φ) hn_ne
    rw [ae_iff] at hae; exact hmeas (by simpa using hae)
  have hker := (mem_pairedKernel_iff a b φ).mp hφ
  rw [hneg0, map_zero, add_zero, multiplicationOperator_eq_zero_iff_of_ae_ne_zero ha] at hker
  rw [← hardyProj_apply_add_cohardyProj_apply φ, hker, hneg0, add_zero]

/-- For a nondegenerate pair $\{a, b\}$, if $\phi \in \ker_{a,b}$ and $P^+ \phi = 0$ on a set of
positive measure, then $\phi = 0$. -/
theorem eq_zero_of_mem_pairedKernel_of_measure_hardyProj_eq_zero_ne_zero {a b : CircleLinf}
    (hab : IsNondegeneratePair a b) {φ : CircleL2} (hφ : φ ∈ pairedKernel a b)
    (hmeas : (AddCircle.haarAddCircle (T := 1)) {t | hardyProj φ t = 0} ≠ 0) : φ = 0 :=
  eq_zero_of_mem_pairedKernel_of_measure_hardyProj_eq_zero_ne_zero_of_ae_ne_zero
    hab.ae_right_ne_zero hφ hmeas
/-- For a nondegenerate pair $\{a, b\}$, if $\phi \in \ker_{a,b}$ and $P^- \phi = 0$ on a set of
positive measure, then $\phi = 0$. -/
theorem eq_zero_of_mem_pairedKernel_of_measure_cohardyProj_eq_zero_ne_zero {a b : CircleLinf}
    (hab : IsNondegeneratePair a b) {φ : CircleL2} (hφ : φ ∈ pairedKernel a b)
    (hmeas : (AddCircle.haarAddCircle (T := 1)) {t | cohardyProj φ t = 0} ≠ 0) : φ = 0 :=
  eq_zero_of_mem_pairedKernel_of_measure_cohardyProj_eq_zero_ne_zero_of_ae_ne_zero
    hab.ae_left_ne_zero hφ hmeas
/-- Almost-everywhere nonvanishing of $P^+ \phi$ and $P^- \phi$ for any nonzero
$\phi \in \ker_{a,b}$ when $a \ne 0$ a.e. and $b \ne 0$ a.e. -/
theorem ae_hardyProj_ne_zero_and_cohardyProj_ne_zero_of_mem_pairedKernel_of_ae_ne_zero
    {a b : CircleLinf} (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0)
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0) {φ : CircleL2}
    (hφ : φ ∈ pairedKernel a b) (hne : φ ≠ 0) :
    (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), hardyProj φ t ≠ 0) ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), cohardyProj φ t ≠ 0) :=
  ⟨by rw [ae_iff]; by_contra hm
      exact hne (eq_zero_of_mem_pairedKernel_of_measure_hardyProj_eq_zero_ne_zero_of_ae_ne_zero
        hb hφ (by simpa using hm)),
   by rw [ae_iff]; by_contra hm
      exact hne (eq_zero_of_mem_pairedKernel_of_measure_cohardyProj_eq_zero_ne_zero_of_ae_ne_zero
        ha hφ (by simpa using hm))⟩
/-- Almost-everywhere nonvanishing of $P^+ \phi$ and $P^- \phi$ for any nonzero
$\phi \in \ker_{a,b}$ when $\{a, b\}$ is nondegenerate. -/
theorem ae_hardyProj_ne_zero_and_cohardyProj_ne_zero_of_mem_pairedKernel {a b : CircleLinf}
    (hab : IsNondegeneratePair a b) {φ : CircleL2} (hφ : φ ∈ pairedKernel a b) (hne : φ ≠ 0) :
    (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), hardyProj φ t ≠ 0) ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), cohardyProj φ t ≠ 0) :=
  ae_hardyProj_ne_zero_and_cohardyProj_ne_zero_of_mem_pairedKernel_of_ae_ne_zero
    hab.ae_left_ne_zero hab.ae_right_ne_zero hφ hne
/-- Scaling both symbols $a, b$ almost everywhere by an a.e.-nonzero complex function $\eta$
leaves the paired kernel unchanged: $\tilde a = \eta a, \tilde b = \eta b \implies
\ker_{a,b} = \ker_{\tilde a, \tilde b}$. -/
theorem pairedKernel_eq_of_ae_mul {a b a' b' : CircleLinf} {η : UnitAddCircle → ℂ}
    (hη : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), η t ≠ 0)
    (ha' : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a' t = η t * a t)
    (hb' : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b' t = η t * b t) :
    pairedKernel a b = pairedKernel a' b' := by
  ext φ; rw [mem_pairedKernel_iff_pairedOp, mem_pairedKernel_iff_pairedOp,
    Lp.eq_zero_iff_ae_eq_zero, Lp.eq_zero_iff_ae_eq_zero]
  have hrel : ∀ᵐ t ∂μT, pairedOp a' b' φ t = η t * pairedOp a b φ t := by
    filter_upwards [ha', hb', Lp.coeFn_add (Lp.multiplicationOperator a' (hardyProj φ))
        (Lp.multiplicationOperator b' (cohardyProj φ)),
      Lp.coeFn_add (Lp.multiplicationOperator a (hardyProj φ))
        (Lp.multiplicationOperator b (cohardyProj φ)),
      Lp.multiplicationOperator_ae a' (hardyProj φ),
      Lp.multiplicationOperator_ae b' (cohardyProj φ),
      Lp.multiplicationOperator_ae a (hardyProj φ), Lp.multiplicationOperator_ae b (cohardyProj φ)]
      with t ha't hb't hadd' hadd hm1' hm2' hm1 hm2
    rw [pairedOp_apply, pairedOp_apply, hadd', hadd, Pi.add_apply, Pi.add_apply,
      hm1', hm2', hm1, hm2, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, ha't, hb't]; ring
  constructor <;> intro h0
  · filter_upwards [hrel, h0] with t ht ht0; rw [Pi.zero_apply] at ht0 ⊢; rw [ht, ht0, mul_zero]
  · filter_upwards [hrel, hη, h0] with t ht hηt ht0
    rw [Pi.zero_apply] at ht0 ⊢; rw [ht] at ht0; exact (mul_eq_zero.mp ht0).resolve_left hηt

end MultiplierCriteriaAndBoundaryUniqueness

/-! ### Inclusion, equality, uniqueness of paired kernels, and counterexamples -/

section InclusionEqualityAndUniqueness

private lemma pairedKernel_le_of_mul_eq_of_ae_ne_zero {a b a' b' : CircleLinf}
    (ha : ∀ᵐ t ∂μT, a t ≠ 0) (hmul : a * b' = a' * b) :
    pairedKernel a b ≤ pairedKernel a' b' := by
  intro φ hφ
  rw [mem_pairedKernel_iff_pairedOp, Lp.eq_zero_iff_ae_eq_zero] at hφ ⊢
  have hprod : ∀ᵐ t ∂μT, a t * b' t = a' t * b t := by
    filter_upwards [Lp.coeFn_mul a b', Lp.coeFn_mul a' b] with t hm1 hm2
    rw [← Pi.mul_apply, ← hm1, hmul, hm2, Pi.mul_apply]
  filter_upwards [ha, hprod, hφ,
    Lp.coeFn_add (Lp.multiplicationOperator a (hardyProj φ))
      (Lp.multiplicationOperator b (cohardyProj φ)),
    Lp.coeFn_add (Lp.multiplicationOperator a' (hardyProj φ))
      (Lp.multiplicationOperator b' (cohardyProj φ)),
    Lp.multiplicationOperator_ae a (hardyProj φ), Lp.multiplicationOperator_ae b (cohardyProj φ),
    Lp.multiplicationOperator_ae a' (hardyProj φ), Lp.multiplicationOperator_ae b' (cohardyProj φ)]
    with t hat hpt h0 hadd hadd' hm1 hm2 hm1' hm2'
  rw [Pi.zero_apply] at h0 ⊢
  rw [pairedOp_apply, hadd, Pi.add_apply, hm1, hm2, smul_eq_mul, smul_eq_mul] at h0
  rw [pairedOp_apply, hadd', Pi.add_apply, hm1', hm2', smul_eq_mul, smul_eq_mul]
  have key : a t * (a' t * hardyProj φ t + b' t * cohardyProj φ t) = 0 := by
    calc a t * (a' t * hardyProj φ t + b' t * cohardyProj φ t)
        = a' t * (a t * hardyProj φ t) + (a t * b' t) * cohardyProj φ t := by ring
      _ = a' t * (a t * hardyProj φ t + b t * cohardyProj φ t) := by rw [hpt]; ring
      _ = 0 := by rw [h0, mul_zero]
  exact (mul_eq_zero.mp key).resolve_left hat

private lemma mul_eq_of_ne_zero_of_mem_pairedKernel {a b a' b' : CircleLinf} {φ : CircleL2}
    (ha : ∀ᵐ t ∂μT, a t ≠ 0) (hb : ∀ᵐ t ∂μT, b t ≠ 0) (hne : φ ≠ 0)
    (h1 : φ ∈ pairedKernel a b) (h2 : φ ∈ pairedKernel a' b') : a * b' = a' * b := by
  have hpos_ae :=
    (ae_hardyProj_ne_zero_and_cohardyProj_ne_zero_of_mem_pairedKernel_of_ae_ne_zero ha hb h1 hne).1
  rw [mem_pairedKernel_iff_pairedOp, Lp.eq_zero_iff_ae_eq_zero] at h1 h2; apply Lp.ext
  filter_upwards [hpos_ae, h1, h2, Lp.coeFn_mul a b', Lp.coeFn_mul a' b,
    Lp.coeFn_add (Lp.multiplicationOperator a (hardyProj φ))
      (Lp.multiplicationOperator b (cohardyProj φ)),
    Lp.coeFn_add (Lp.multiplicationOperator a' (hardyProj φ))
      (Lp.multiplicationOperator b' (cohardyProj φ)),
    Lp.multiplicationOperator_ae a (hardyProj φ), Lp.multiplicationOperator_ae b (cohardyProj φ),
    Lp.multiplicationOperator_ae a' (hardyProj φ), Lp.multiplicationOperator_ae b' (cohardyProj φ)]
    with t hpt h01 h02 hmb1 hmb2 hadd1 hadd2 hm1 hm2 hm1' hm2'
  rw [Pi.zero_apply, pairedOp_apply, hadd1, Pi.add_apply, hm1, hm2, smul_eq_mul,
    smul_eq_mul] at h01
  rw [Pi.zero_apply, pairedOp_apply, hadd2, Pi.add_apply, hm1', hm2', smul_eq_mul,
    smul_eq_mul] at h02
  rw [hmb1, hmb2, Pi.mul_apply, Pi.mul_apply, ← sub_eq_zero]
  have hdet : (a t * b' t - a' t * b t) * hardyProj φ t = 0 := by
    linear_combination b' t * h01 - b t * h02
  exact (mul_eq_zero.mp hdet).resolve_right hpt

/-- Unconditional inclusion characterization: for a nondegenerate pair $\{a, b\}$ with
$\ker_{a,b} \ne \{0\}$ and arbitrary $\tilde a, \tilde b \in L^\infty(\mathbb{T})$,
$\ker_{a,b} \subseteq \ker_{\tilde a, \tilde b} \iff a \tilde b = \tilde a b$. -/
theorem pairedKernel_le_iff_mul_eq {a b a' b' : CircleLinf}
    (hab : IsNondegeneratePair a b) (hne : pairedKernel a b ≠ ⊥) :
    pairedKernel a b ≤ pairedKernel a' b' ↔ a * b' = a' * b :=
  ⟨fun hle ↦ let ⟨_, hm, hne'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    mul_eq_of_ne_zero_of_mem_pairedKernel hab.ae_left_ne_zero hab.ae_right_ne_zero hne' hm
      (hle hm),
   pairedKernel_le_of_mul_eq_of_ae_ne_zero hab.ae_left_ne_zero⟩

/-- Sharp equality characterization for paired kernels: if $\{a, b\}$ is nondegenerate with
$\ker_{a,b} \ne \{0\}$ and $\tilde a \ne 0$ a.e. on $\mathbb{T}$, then
$\ker_{a,b} = \ker_{\tilde a, \tilde b} \iff a \tilde b = \tilde a b$. -/
theorem pairedKernel_eq_iff_mul_eq_of_ae_ne_zero {a b a' b' : CircleLinf}
    (hab : IsNondegeneratePair a b) (hne : pairedKernel a b ≠ ⊥)
    (ha' : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a' t ≠ 0) :
    pairedKernel a b = pairedKernel a' b' ↔ a * b' = a' * b :=
  ⟨fun heq ↦ (pairedKernel_le_iff_mul_eq hab hne).mp heq.le,
   fun hmul ↦ le_antisymm (pairedKernel_le_of_mul_eq_of_ae_ne_zero hab.ae_left_ne_zero hmul)
     (pairedKernel_le_of_mul_eq_of_ae_ne_zero ha' hmul.symm)⟩

/-- Equality characterization for two nondegenerate pairs $\{a, b\}$ and $\{\tilde a, \tilde b\}$
when $\ker_{a,b} \ne \{0\}$: $\ker_{a,b} = \ker_{\tilde a, \tilde b} \iff a \tilde b = \tilde a b$.
-/
theorem pairedKernel_eq_iff_mul_eq {a b a' b' : CircleLinf}
    (hab : IsNondegeneratePair a b) (hne : pairedKernel a b ≠ ⊥)
    (ha'b' : IsNondegeneratePair a' b') :
    pairedKernel a b = pairedKernel a' b' ↔ a * b' = a' * b :=
  pairedKernel_eq_iff_mul_eq_of_ae_ne_zero hab hne ha'b'.ae_left_ne_zero

/-- Any nonzero vector $\phi \in \ker_{a,b} \cap \ker_{\tilde a, \tilde b}$ uniquely determines
the paired kernel when $a, b, \tilde a \ne 0$ a.e. on $\mathbb{T}$. -/
theorem pairedKernel_eq_of_mem_of_ne_zero_of_ae_ne_zero {a b a' b' : CircleLinf} {φ : CircleL2}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0)
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0)
    (ha' : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a' t ≠ 0)
    (hφ : φ ≠ 0) (h1 : φ ∈ pairedKernel a b) (h2 : φ ∈ pairedKernel a' b') :
    pairedKernel a b = pairedKernel a' b' :=
  have hmul := mul_eq_of_ne_zero_of_mem_pairedKernel ha hb hφ h1 h2
  le_antisymm (pairedKernel_le_of_mul_eq_of_ae_ne_zero ha hmul)
    (pairedKernel_le_of_mul_eq_of_ae_ne_zero ha' hmul.symm)

/-- Any nonzero element uniquely determines a nondegenerate paired kernel: if $\{a, b\}$ and
$\{\tilde a, \tilde b\}$ are nondegenerate and $0 \ne \phi \in \ker_{a,b} \cap
\ker_{\tilde a, \tilde b}$, then $\ker_{a,b} = \ker_{\tilde a, \tilde b}$. -/
theorem pairedKernel_eq_of_mem_of_ne_zero {a b a' b' : CircleLinf} {φ : CircleL2}
    (hab : IsNondegeneratePair a b) (ha'b' : IsNondegeneratePair a' b')
    (hφ : φ ≠ 0) (h1 : φ ∈ pairedKernel a b) (h2 : φ ∈ pairedKernel a' b') :
    pairedKernel a b = pairedKernel a' b' :=
  pairedKernel_eq_of_mem_of_ne_zero_of_ae_ne_zero hab.ae_left_ne_zero hab.ae_right_ne_zero
    ha'b'.ae_left_ne_zero hφ h1 h2

/-- Nonzero intersection criterion with $\tilde a \ne 0$ a.e.: for nondegenerate $\{a, b\}$ with
$\ker_{a,b} \ne \{0\}$, $\ker_{a,b} \cap \ker_{\tilde a, \tilde b} \ne \{0\} \iff
\ker_{a,b} = \ker_{\tilde a, \tilde b}$. -/
theorem pairedKernel_inf_ne_bot_iff_eq_of_ae_ne_zero {a b a' b' : CircleLinf}
    (hab : IsNondegeneratePair a b) (hne : pairedKernel a b ≠ ⊥)
    (ha' : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a' t ≠ 0) :
    (pairedKernel a b ⊓ pairedKernel a' b') ≠ ⊥ ↔ pairedKernel a b = pairedKernel a' b' :=
  ⟨fun hinf ↦ let ⟨_, ⟨h1, h2⟩, hne'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
    pairedKernel_eq_of_mem_of_ne_zero_of_ae_ne_zero hab.ae_left_ne_zero hab.ae_right_ne_zero
      ha' hne' h1 h2,
   fun heq ↦ by rwa [← heq, inf_idem]⟩

/-- Nonzero intersection criterion for two nondegenerate pairs $\{a, b\}$ and
$\{\tilde a, \tilde b\}$ when $\ker_{a,b} \ne \{0\}$:
$\ker_{a,b} \cap \ker_{\tilde a, \tilde b} \ne \{0\} \iff
\ker_{a,b} = \ker_{\tilde a, \tilde b}$. -/
theorem pairedKernel_inf_ne_bot_iff_eq {a b a' b' : CircleLinf}
    (hab : IsNondegeneratePair a b) (hne : pairedKernel a b ≠ ⊥)
    (ha'b' : IsNondegeneratePair a' b') :
    (pairedKernel a b ⊓ pairedKernel a' b') ≠ ⊥ ↔ pairedKernel a b = pairedKernel a' b' :=
  pairedKernel_inf_ne_bot_iff_eq_of_ae_ne_zero hab hne ha'b'.ae_left_ne_zero

/-- Inclusion dichotomy with $\tilde a \ne 0$ a.e.: for nondegenerate $\{a, b\}$,
$\ker_{a,b} \subseteq \ker_{\tilde a, \tilde b} \iff
\ker_{a,b} = \ker_{\tilde a, \tilde b} \vee \ker_{a,b} = \{0\}$. -/
theorem pairedKernel_le_iff_eq_or_eq_bot_of_ae_ne_zero {a b a' b' : CircleLinf}
    (hab : IsNondegeneratePair a b) (ha' : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a' t ≠ 0) :
    pairedKernel a b ≤ pairedKernel a' b' ↔
      pairedKernel a b = pairedKernel a' b' ∨ pairedKernel a b = ⊥ := by
  rcases eq_or_ne (pairedKernel a b) ⊥ with hbot | hne
  · simp [hbot]
  · simp only [hne, or_false]
    rw [pairedKernel_le_iff_mul_eq hab hne, pairedKernel_eq_iff_mul_eq_of_ae_ne_zero hab hne ha']

/-- Inclusion dichotomy for nondegenerate pairs $\{a, b\}$ and $\{\tilde a, \tilde b\}$:
$\ker_{a,b} \subseteq \ker_{\tilde a, \tilde b} \iff
\ker_{a,b} = \ker_{\tilde a, \tilde b} \vee \ker_{a,b} = \{0\}$. -/
theorem pairedKernel_le_iff_eq_or_eq_bot {a b a' b' : CircleLinf}
    (hab : IsNondegeneratePair a b) (ha'b' : IsNondegeneratePair a' b') :
    pairedKernel a b ≤ pairedKernel a' b' ↔
      pairedKernel a b = pairedKernel a' b' ∨ pairedKernel a b = ⊥ :=
  pairedKernel_le_iff_eq_or_eq_bot_of_ae_ne_zero hab ha'b'.ae_left_ne_zero

/-! #### Half-circle indicator helpers and counterexamples -/

private def halfArc : Set UnitAddCircle := Metric.closedBall (0 : UnitAddCircle) (1 / 4)
private lemma muT_halfArc : μT halfArc = ENNReal.ofReal (1 / 2) := by
  rw [← volume_eq_muT, halfArc, AddCircle.volume_closedBall]; congr 1; norm_num
private lemma muT_halfArc_ne_zero : μT halfArc ≠ 0 := by
  rw [muT_halfArc]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
private lemma muT_halfArc_compl_ne_zero : μT halfArcᶜ ≠ 0 := by
  intro hc0
  have huniv : μT halfArc + μT halfArcᶜ = 1 :=
    (measure_add_measure_compl measurableSet_closedBall).trans measure_univ
  rw [muT_halfArc, hc0, add_zero, ← ENNReal.ofReal_one] at huniv
  have h12 : (1 / 2 : ℝ) = 1 := (ENNReal.ofReal_eq_ofReal_iff (by norm_num) zero_le_one).mp huniv
  norm_num at h12
private lemma memLp_halfArc_indicator : MemLp (halfArc.indicator (1 : UnitAddCircle → ℂ)) ∞ μT :=
  memLp_top_of_bound (measurable_const.indicator measurableSet_closedBall).aestronglyMeasurable 1
    (Eventually.of_forall fun t ↦ by
      by_cases ht : t ∈ halfArc <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, ht])
private def halfArcInd : CircleLinf :=
  memLp_halfArc_indicator.toLp (halfArc.indicator (1 : UnitAddCircle → ℂ))
private lemma coeFn_halfArcInd : ⇑halfArcInd =ᵐ[μT] halfArc.indicator (1 : UnitAddCircle → ℂ) :=
  memLp_halfArc_indicator.coeFn_toLp
private lemma halfArcInd_ne_zero : halfArcInd ≠ 0 := fun h0 ↦ by
  have hae : halfArc.indicator (1 : UnitAddCircle → ℂ) =ᵐ[μT] 0 :=
    coeFn_halfArcInd.symm.trans (h0 ▸ Lp.coeFn_zero ℂ ∞ μT)
  rw [Filter.EventuallyEq, ae_iff] at hae
  exact muT_halfArc_ne_zero (measure_mono_null (fun t ht ↦ by simp [ht]) hae)
private lemma one_sub_halfArcInd_ne_zero : (1 : CircleLinf) - halfArcInd ≠ 0 := fun h0 ↦ by
  have hae : halfArc.indicator (1 : UnitAddCircle → ℂ) =ᵐ[μT] (1 : UnitAddCircle → ℂ) :=
    coeFn_halfArcInd.symm.trans ((sub_eq_zero.mp h0).symm ▸ Lp.coeFn_one (E := ℂ) (μ := μT))
  rw [Filter.EventuallyEq, ae_iff] at hae
  refine muT_halfArc_compl_ne_zero (measure_mono_null (fun t ht ↦ ?_) hae)
  rw [Set.mem_compl_iff] at ht; simp [ht]
private lemma halfArcInd_mul_one_sub : halfArcInd * (1 - halfArcInd) = 0 := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_mul halfArcInd (1 - halfArcInd), Lp.coeFn_sub 1 halfArcInd,
    Lp.coeFn_one (E := ℂ) (μ := μT), coeFn_halfArcInd, Lp.coeFn_zero ℂ ∞ μT]
    with t hmul hsub hone hind hzero
  rw [hmul, Pi.mul_apply, hsub, Pi.sub_apply, hone, Pi.one_apply, hind, hzero, Pi.zero_apply]
  by_cases ht : t ∈ halfArc <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, ht]
private lemma isNondegeneratePair_circleZBar_one : IsNondegeneratePair circleZBar 1 := by
  have hst := isNondegeneratePair_one_circleZ.star.symm; rwa [star_one, star_circleZ] at hst
private lemma mem_pairedKernel_circleZBar_one_one_sub_circleZBar :
    linftyToL2 (1 - circleZBar) ∈ pairedKernel circleZBar 1 := by
  have hpos : linftyToL2 1 ∈ TauCeti.hardySubmodule :=
    (linftyToL2_mem_hardySubmodule_iff 1).mpr (one_mem _)
  have hneg : -linftyToL2 circleZBar ∈ TauCeti.hardySubmoduleᗮ :=
    Submodule.neg_mem _ ((linftyToL2_mem_hardySubmodule_orthogonal_iff circleZBar).mpr
      circleZBar_mem_strictCoanalyticMultiplierSubmodule)
  rw [sub_eq_add_neg, map_add, map_neg, mem_pairedKernel_iff,
    hardyProj_add_eq_left hpos hneg, cohardyProj_add_eq_right hpos hneg,
    multiplicationOperator_linftyToL2, mulOp_one_apply, mul_one, add_neg_cancel]

private lemma halfArc_pair_facts :
    halfArcInd * circleZBar ≠ 0 ∧ halfArcInd * circleZBar - halfArcInd ≠ 0 ∧
      pairedKernel circleZBar 1 ≤ pairedKernel (halfArcInd * circleZBar) halfArcInd ∧
      pairedKernel circleZBar 1 ≠ pairedKernel (halfArcInd * circleZBar) halfArcInd := by
  have hab := isNondegeneratePair_circleZBar_one
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_,
    pairedKernel_le_of_mul_eq_of_ae_ne_zero hab.ae_left_ne_zero (by ring), fun heq ↦ ?_⟩
  · have h1 : (halfArcInd * circleZBar) * circleZ = halfArcInd := by
      rw [mul_assoc, circleZBar_mul_circleZ, mul_one]
    rw [h0, zero_mul] at h1; exact halfArcInd_ne_zero h1.symm
  · have hfac : halfArcInd * (circleZBar - 1) = 0 := by linear_combination h0
    have hind0 : halfArcInd = 0 := by
      apply Lp.ext
      filter_upwards [hab.ae_sub_ne_zero, Lp.coeFn_mul halfArcInd (circleZBar - 1),
        Lp.coeFn_zero ℂ ∞ μT] with t hzt hmul hzero
      rw [hfac, hzero, Pi.zero_apply, Pi.mul_apply] at hmul; rw [hzero, Pi.zero_apply]
      exact (mul_eq_zero.mp hmul.symm).resolve_right hzt
    exact halfArcInd_ne_zero hind0
  · let g : CircleL2 := linftyToL2 (1 - halfArcInd)
    have hg_ne : g ≠ 0 := (linftyToL2_eq_zero_iff _).not.mpr one_sub_halfArcInd_ne_zero
    let ψ : CircleL2 := Lp.multiplicationOperator circleZ (hardyProj g) + cohardyProj g
    have hψ_pos : Lp.multiplicationOperator circleZ (hardyProj g) ∈ TauCeti.hardySubmodule :=
      multiplicationOperator_mem_hardySubmodule circleZ_mem_hardyMultiplierAlgebra (hardyProj_mem g)
    have hSab_ψ : pairedOp circleZBar 1 ψ = g := by
      dsimp only [ψ]; rw [pairedOp_apply, hardyProj_add_eq_left hψ_pos (cohardyProj_mem g),
        cohardyProj_add_eq_right hψ_pos (cohardyProj_mem g),
        multiplicationOperator_circleZBar_circleZ, mulOp_one_apply,
        hardyProj_apply_add_cohardyProj_apply]
    have hψ_mem' : ψ ∈ pairedKernel (halfArcInd * circleZBar) halfArcInd := by
      have hmul_op : pairedOp (halfArcInd * circleZBar) halfArcInd ψ =
          Lp.multiplicationOperator halfArcInd (pairedOp circleZBar 1 ψ) := by
        rw [pairedOp_apply, pairedOp_apply, mulOp_mul, mulOp_one_apply]
        exact (map_add (Lp.multiplicationOperator halfArcInd) _ _).symm
      rw [mem_pairedKernel_iff_pairedOp, hmul_op, hSab_ψ]
      dsimp only [g]; rw [multiplicationOperator_linftyToL2, halfArcInd_mul_one_sub, map_zero]
    rw [← heq, mem_pairedKernel_iff_pairedOp, hSab_ψ] at hψ_mem'; exact hg_ne hψ_mem'

/-- Counterexample on genuine $L^\infty(\mathbb{T})$ carriers showing that without a.e.
nonvanishing of $\tilde a$, $a \tilde b = \tilde a b$, $\ker_{a,b} \cap
\ker_{\tilde a, \tilde b} \ne \{0\}$, and $\ker_{a,b} \subseteq \ker_{\tilde a, \tilde b}$ can
all hold simultaneously with $\tilde a \ne 0$, $\tilde b \ne 0$, $\tilde a - \tilde b \ne 0$, and
$\ker_{a,b} \ne \ker_{\tilde a, \tilde b}$. -/
theorem exists_counterexample_pairedKernel_eq_without_ae_ne_zero :
    ∃ a b a' b' : CircleLinf,
      IsNondegeneratePair a b ∧ pairedKernel a b ≠ ⊥ ∧ a' ≠ 0 ∧ b' ≠ 0 ∧ a' - b' ≠ 0 ∧
      a * b' = a' * b ∧ (pairedKernel a b ⊓ pairedKernel a' b') ≠ ⊥ ∧
      pairedKernel a b ≤ pairedKernel a' b' ∧ pairedKernel a b ≠ pairedKernel a' b' := by
  obtain ⟨ha'_ne, hsub_ne, hle, hneq⟩ := halfArc_pair_facts
  have hφ₀_mem := mem_pairedKernel_circleZBar_one_one_sub_circleZBar
  have hφ₀_ne : linftyToL2 (1 - circleZBar) ≠ 0 := by
    rw [ne_eq, linftyToL2_eq_zero_iff, sub_eq_zero, eq_comm]
    exact sub_ne_zero.mp isNondegeneratePair_circleZBar_one.sub_ne_zero
  have hne : pairedKernel circleZBar 1 ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Submodule.mem_bot] at hφ₀_mem; exact hφ₀_ne hφ₀_mem
  exact ⟨circleZBar, 1, halfArcInd * circleZBar, halfArcInd, isNondegeneratePair_circleZBar_one,
    hne, ha'_ne, halfArcInd_ne_zero, hsub_ne, by ring,
    by rwa [inf_eq_left.mpr hle], hle, hneq⟩

/-! ### Smirnov bounded-ratio representation and unique paired kernel containing $\phi$ -/

private def radialSeqAux (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)
private lemma radialSeqAux_pos (n : ℕ) : 0 < radialSeqAux n := by
  have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  dsimp only [radialSeqAux]; linarith
private lemma radialSeqAux_lt_one (n : ℕ) : radialSeqAux n < 1 := sub_lt_self 1 (by positivity)
private lemma tendsto_radialSeqAux : Tendsto radialSeqAux atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
private lemma tendsto_radialSeqAux_nhdsLT : Tendsto radialSeqAux atTop (𝓝[<] (1 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_radialSeqAux
    (Eventually.of_forall radialSeqAux_lt_one)

/-- **Smirnov bounded-ratio representation for $H^2(\mathbb{T})$**: every nonzero Hardy function
$\psi \in H^2(\mathbb{T})$ admits bounded analytic multipliers $h_1, h_2 \in H^\infty(\mathbb{T})$
that are both nonzero almost everywhere on $\mathbb{T}$ and satisfy $h_1 \psi = h_2$ in
$L^2(\mathbb{T})$. -/
theorem exists_hardyMultiplier_ae_ne_zero_mul_eq {ψ : TauCeti.HardySpace} (hψ : ψ ≠ 0) :
    ∃ h₁ h₂ : CircleLinf,
      h₁ ∈ TauCeti.hardyMultiplierAlgebra ∧ h₂ ∈ TauCeti.hardyMultiplierAlgebra ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), h₁ t ≠ 0) ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), h₂ t ≠ 0) ∧
      Lp.multiplicationOperator h₁ (ψ : CircleL2) = linftyToL2 h₂ := by
  let ψ₂ : CircleL2 := (ψ : CircleL2)
  let w : UnitAddCircle → ℝ := fun t ↦ Real.log (max 1 ‖ψ₂ t‖)
  have hw_nn : ∀ t, 0 ≤ w t := fun t ↦ Real.log_nonneg (le_max_left 1 ‖ψ₂ t‖)
  have hw_le : ∀ t, w t ≤ ‖ψ₂ t‖ := fun t ↦ by
    dsimp only [w]; rcases le_or_gt ‖ψ₂ t‖ 1 with hle | hgt
    · rw [max_eq_left hle, Real.log_one]; exact norm_nonneg _
    · rw [max_eq_right hgt.le]; linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans hgt)]
  have hψ_int : Integrable (fun t : UnitAddCircle ↦ ‖ψ₂ t‖) volume := by
    rw [volume_eq_muT]; exact ((Lp.memLp ψ₂).integrable one_le_two).norm
  have hw_meas : AEStronglyMeasurable w volume := (Real.measurable_log.comp_aemeasurable
    (aemeasurable_const.max hψ_int.aemeasurable)).aestronglyMeasurable
  have hu_int : Integrable (fun t ↦ -w t) volume := (hψ_int.mono' hw_meas
    (Eventually.of_forall fun t ↦ by rw [Real.norm_of_nonneg (hw_nn t)]; exact hw_le t)).neg
  obtain ⟨v, -, hv_bd, -⟩ := Complex.exists_outer_exp_radialBoundaryValue_eq hu_int (M := 0)
    (Eventually.of_forall fun t ↦ neg_nonpos.mpr (hw_nn t))
  have hmem₁ : MemLp (Complex.radialBoundaryValue v) ∞ μT := memLp_top_of_bound
    (volume_eq_muT ▸ (Complex.integrable_radialBoundaryValue_hInfty v).aestronglyMeasurable)
    ‖v‖ (Eventually.of_forall (Complex.norm_radialBoundaryValue_le_norm v))
  let h₁ : CircleLinf := hmem₁.toLp (Complex.radialBoundaryValue v)
  have hh₁_an : h₁ ∈ TauCeti.hardyMultiplierAlgebra :=
    (TauCeti.mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae
      (Complex.isBoundedHolomorphicOn_bcfZeroExtend v).1
      (fun z _ ↦ Complex.norm_bcfZeroExtend_le_norm v z)
      radialSeqAux_pos radialSeqAux_lt_one tendsto_radialSeqAux (a := h₁) (by
        filter_upwards [volume_eq_muT ▸ Complex.fatouRadialLimitProperty v, hmem₁.coeFn_toLp]
          with t ⟨L, hL⟩ ha
        rw [ha, hL.radialBoundaryValue_eq]
        exact (Complex.hasRadialBoundaryLimitAt_iff.mp hL).comp tendsto_radialSeqAux_nhdsLT)).1
  have hh₁_norm : ∀ᵐ t ∂μT, ‖h₁ t‖ = Real.exp (-w t) := by
    filter_upwards [hmem₁.coeFn_toLp, volume_eq_muT ▸ hv_bd] with t ht hbd; rw [ht, hbd]
  have hh₁_ne : ∀ᵐ t ∂μT, h₁ t ≠ 0 :=
    hh₁_norm.mono fun t ht ↦ norm_ne_zero_iff.mp (ht.trans_ne (Real.exp_ne_zero _))
  let q : CircleL2 := Lp.multiplicationOperator h₁ ψ₂
  have hq_bound : ∀ᵐ t ∂μT, ‖q t‖ ≤ 1 := by
    filter_upwards [Lp.multiplicationOperator_ae h₁ ψ₂, hh₁_norm] with t hmul hnt
    rw [hmul, smul_eq_mul, norm_mul, hnt]
    have hm_pos : 0 < max 1 ‖ψ₂ t‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    change Real.exp (-Real.log (max 1 ‖ψ₂ t‖)) * ‖ψ₂ t‖ ≤ 1
    rw [Real.exp_neg, Real.exp_log hm_pos, inv_mul_le_iff₀ hm_pos, mul_one]
    exact le_max_right 1 ‖ψ₂ t‖
  have hmem₂ : MemLp (q : UnitAddCircle → ℂ) ∞ μT :=
    memLp_top_of_bound (Lp.aestronglyMeasurable q) 1 hq_bound
  let h₂ : CircleLinf := hmem₂.toLp (q : UnitAddCircle → ℂ)
  have hl2_eq : q = linftyToL2 h₂ :=
    Lp.ext (hmem₂.coeFn_toLp.symm.trans (coeFn_linftyToL2 h₂).symm)
  have hh₂_an : h₂ ∈ TauCeti.hardyMultiplierAlgebra :=
    (linftyToL2_mem_hardySubmodule_iff h₂).mp
      (hl2_eq ▸ multiplicationOperator_mem_hardySubmodule hh₁_an ψ.2)
  have hh₂_ne : ∀ᵐ t ∂μT, h₂ t ≠ 0 := by
    filter_upwards [hmem₂.coeFn_toLp, Lp.multiplicationOperator_ae h₁ ψ₂, hh₁_ne,
      TauCeti.HardySpace.ae_ne_zero hψ] with t ht2 hmul h1t hψt
    rw [ht2, hmul, smul_eq_mul]; exact mul_ne_zero h1t hψt
  exact ⟨h₁, h₂, hh₁_an, hh₂_an, hh₁_ne, hh₂_ne, hl2_eq⟩

private lemma exists_ae_ne_zero_symbols_mem_pairedKernel_of_proj_ne_zero {φ : CircleL2}
    (hpos : hardyProj φ ≠ 0) (hneg : cohardyProj φ ≠ 0) :
    ∃ a b : CircleLinf, (∀ᵐ t ∂μT, a t ≠ 0) ∧ (∀ᵐ t ∂μT, b t ≠ 0) ∧ φ ∈ pairedKernel a b := by
  let ψ_pos : TauCeti.HardySpace := ⟨hardyProj φ, hardyProj_mem φ⟩
  have hψ_pos_ne : ψ_pos ≠ 0 :=
    fun h0 ↦ hpos (congrArg (Subtype.val : TauCeti.HardySpace → CircleL2) h0)
  obtain ⟨A₁, A₂, -, -, hA₁_ne, hA₂_ne, hA_eq⟩ := exists_hardyMultiplier_ae_ne_zero_mul_eq hψ_pos_ne
  let ψ_neg : TauCeti.HardySpace := ⟨Lp.multiplicationOperator circleZBar (star (cohardyProj φ)),
    multiplicationOperator_circleZBar_star_mem_hardy (cohardyProj_mem φ)⟩
  have hψ_neg_ne : ψ_neg ≠ 0 := fun h0 ↦ hneg <| by
    have hn : ‖(ψ_neg : CircleL2)‖ = ‖cohardyProj φ‖ := by
      change ‖Lp.multiplicationOperator circleZBar (star (cohardyProj φ))‖ = ‖cohardyProj φ‖
      rw [norm_multiplicationOperator_circleZBar, norm_star]
    rw [congrArg (Subtype.val : TauCeti.HardySpace → CircleL2) h0, Submodule.coe_zero,
      norm_zero, eq_comm, norm_eq_zero] at hn; exact hn
  obtain ⟨B₁, B₂, -, -, hB₁_ne, hB₂_ne, hB_eq⟩ := exists_hardyMultiplier_ae_ne_zero_mul_eq hψ_neg_ne
  have hB_star : Lp.multiplicationOperator (star B₁ * circleZ) (cohardyProj φ) =
      linftyToL2 (star B₂) := by
    have hst := congrArg star hB_eq
    change star (Lp.multiplicationOperator B₁
      (Lp.multiplicationOperator circleZBar (star (cohardyProj φ)))) = star (linftyToL2 B₂) at hst
    rwa [star_multiplicationOperator, star_multiplicationOperator, star_circleZBar, star_star,
      ← mulOp_mul, star_linftyToL2] at hst
  let a : CircleLinf := star B₂ * A₁; let b : CircleLinf := -(A₂ * (star B₁ * circleZ))
  have ha_ne : ∀ᵐ t ∂μT, a t ≠ 0 := by
    filter_upwards [Lp.coeFn_mul (star B₂) A₁, Lp.coeFn_star B₂, hB₂_ne, hA₁_ne]
      with t hmul hst hb2 ha1
    rw [hmul, Pi.mul_apply, hst, Pi.star_apply]; exact mul_ne_zero (star_ne_zero.mpr hb2) ha1
  have hb_ne : ∀ᵐ t ∂μT, b t ≠ 0 := by
    filter_upwards [Lp.coeFn_neg (A₂ * (star B₁ * circleZ)),
      Lp.coeFn_mul A₂ (star B₁ * circleZ), Lp.coeFn_mul (star B₁) circleZ,
      Lp.coeFn_star B₁, hA₂_ne, hB₁_ne, ae_ne_zero_of_isUnit isUnit_circleZ]
      with t hneg_t hm1 hm2 hst ha2 hb1 hz
    rw [hneg_t, Pi.neg_apply, hm1, Pi.mul_apply, hm2, Pi.mul_apply, hst, Pi.star_apply]
    exact neg_ne_zero.mpr (mul_ne_zero ha2 (mul_ne_zero (star_ne_zero.mpr hb1) hz))
  refine ⟨a, b, ha_ne, hb_ne, ?_⟩; rw [mem_pairedKernel_iff]
  have hA' : Lp.multiplicationOperator a (hardyProj φ) = linftyToL2 (star B₂ * A₂) := by
    dsimp only [a]; rw [mulOp_mul]
    change Lp.multiplicationOperator (star B₂) (Lp.multiplicationOperator A₁ (ψ_pos : CircleL2)) =
      linftyToL2 (star B₂ * A₂); rw [hA_eq, multiplicationOperator_linftyToL2]
  have hB' : Lp.multiplicationOperator b (cohardyProj φ) = linftyToL2 (-A₂ * star B₂) := by
    dsimp only [b]; rw [show -(A₂ * (star B₁ * circleZ)) = (-A₂) * (star B₁ * circleZ) by ring,
      mulOp_mul, hB_star, multiplicationOperator_linftyToL2]
  rw [hA', hB', ← map_add, show star B₂ * A₂ + -A₂ * star B₂ = 0 by ring, map_zero]

/-- Direct existence and uniqueness of an a.e.-nonzero paired kernel containing $\phi \in L^2$
whenever $P^+ \phi \ne 0$ and $P^- \phi \ne 0$. -/
theorem existsUnique_ae_ne_zero_pairedKernel_of_proj_ne_zero {φ : CircleL2}
    (hpos : hardyProj φ ≠ 0) (hneg : cohardyProj φ ≠ 0) :
    ∃! K : Submodule ℂ CircleL2,
      (∃ a b : CircleLinf, (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0) ∧
        (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0) ∧ K = pairedKernel a b) ∧ φ ∈ K := by
  have hφ_ne : φ ≠ 0 := fun h0 ↦ hpos (by rw [h0, map_zero])
  obtain ⟨a, b, ha, hb, hmem⟩ :=
    exists_ae_ne_zero_symbols_mem_pairedKernel_of_proj_ne_zero hpos hneg
  refine ⟨pairedKernel a b, ⟨⟨a, b, ha, hb, rfl⟩, hmem⟩, ?_⟩
  rintro K' ⟨⟨a', b', ha', -, heq'⟩, hmem'⟩
  rw [heq'] at hmem' ⊢
  exact (pairedKernel_eq_of_mem_of_ne_zero_of_ae_ne_zero ha hb ha' hφ_ne hmem hmem').symm

/-- Necessary and sufficient condition for a vector $\phi \in L^2(\mathbb{T})$ to belong to a
unique paired kernel $\ker_{a,b}$ with $a \ne 0$ a.e. and $b \ne 0$ a.e.:
both projections $P^+ \phi$ and $P^- \phi$ are nonzero. -/
theorem existsUnique_ae_ne_zero_pairedKernel_mem_iff (φ : CircleL2) :
    (∃! K : Submodule ℂ CircleL2,
      (∃ a b : CircleLinf, (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0) ∧
        (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0) ∧
        K = pairedKernel a b) ∧ φ ∈ K) ↔ hardyProj φ ≠ 0 ∧ cohardyProj φ ≠ 0 := by
  constructor
  · rintro ⟨K, ⟨⟨a, b, ha, hb, rfl⟩, hmem⟩, hunique⟩
    have hφ_ne : φ ≠ 0 := fun h0 ↦ by
      subst h0
      have h1_ne : ∀ᵐ t ∂μT, (1 : CircleLinf) t ≠ 0 := by
        filter_upwards [Lp.coeFn_one (E := ℂ) (μ := μT)] with t ht
        rw [ht, Pi.one_apply]; exact one_ne_zero
      have hzb_ne : ∀ᵐ t ∂μT, circleZBar t ≠ 0 := ae_ne_zero_of_isUnit isUnit_circleZBar
      have heq : pairedKernel circleZBar 1 = pairedKernel 1 1 :=
        (hunique _ ⟨⟨circleZBar, 1, hzb_ne, h1_ne, rfl⟩, zero_mem _⟩).trans
          (hunique _ ⟨⟨1, 1, h1_ne, h1_ne, rfl⟩, zero_mem _⟩).symm
      have hmem0 := mem_pairedKernel_circleZBar_one_one_sub_circleZBar
      rw [heq, mem_pairedKernel_iff_pairedOp, pairedOp_one_one, ContinuousLinearMap.id_apply,
        linftyToL2_eq_zero_iff, sub_eq_zero] at hmem0
      exact isNondegeneratePair_circleZBar_one.sub_ne_zero (sub_eq_zero.mpr hmem0.symm)
    have hae := ae_hardyProj_ne_zero_and_cohardyProj_ne_zero_of_mem_pairedKernel_of_ae_ne_zero
      ha hb hmem hφ_ne
    exact ⟨ne_zero_of_ae_l2_ne_zero hae.1, ne_zero_of_ae_l2_ne_zero hae.2⟩
  · rintro ⟨hpos, hneg⟩; exact existsUnique_ae_ne_zero_pairedKernel_of_proj_ne_zero hpos hneg

/-- Necessary and sufficient condition for a vector $\phi \in L^2(\mathbb{T})$ to belong to a
unique paired kernel $\ker_{a,b}$ with $\{a, b\}$ nondegenerate:
$P^+ \phi \ne 0$, $P^- \phi \ne 0$, and $\phi \ne 0$ almost everywhere on $\mathbb{T}$. -/
theorem existsUnique_nondegenerate_pairedKernel_mem_iff (φ : CircleL2) :
    (∃! K : Submodule ℂ CircleL2,
      (∃ a b : CircleLinf, IsNondegeneratePair a b ∧ K = pairedKernel a b) ∧ φ ∈ K) ↔
      hardyProj φ ≠ 0 ∧ cohardyProj φ ≠ 0 ∧ (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), φ t ≠ 0) := by
  have hrel_sub (a b : CircleLinf) (hmem : φ ∈ pairedKernel a b) :
      Lp.multiplicationOperator (a - b) (hardyProj φ) = -Lp.multiplicationOperator b φ := by
    have hker := (mem_pairedKernel_iff a b φ).mp hmem
    rw [cohardyProj_apply_eq_sub, map_sub] at hker; rw [mulOp_sub_apply, sub_eq_iff_eq_add]
    calc Lp.multiplicationOperator a (hardyProj φ)
        = Lp.multiplicationOperator a (hardyProj φ) +
            (Lp.multiplicationOperator b φ - Lp.multiplicationOperator b (hardyProj φ)) +
            (-Lp.multiplicationOperator b φ + Lp.multiplicationOperator b (hardyProj φ)) := by abel
      _ = -Lp.multiplicationOperator b φ + Lp.multiplicationOperator b (hardyProj φ) := by
            rw [hker, zero_add]
  constructor
  · rintro ⟨K, ⟨⟨a, b, hab, rfl⟩, hmem⟩, hunique⟩
    have hφ_ne : φ ≠ 0 := fun h0 ↦ by
      subst h0
      have hab1 : IsNondegeneratePair 1 circleZBar := isNondegeneratePair_circleZBar_one.symm
      have heq : pairedKernel circleZBar 1 = pairedKernel 1 circleZBar :=
        (hunique _ ⟨⟨circleZBar, 1, isNondegeneratePair_circleZBar_one, rfl⟩, zero_mem _⟩).trans
          (hunique _ ⟨⟨1, circleZBar, hab1, rfl⟩, zero_mem _⟩).symm
      have hbot : pairedKernel 1 circleZBar = ⊥ := pairedKernel_eq_bot_of_analytic_coanalytic
        hab1.left_ne_zero hab1.right_ne_zero (one_mem _) circleZBar_mem_coanalyticMultiplierAlgebra
      exact (pairedKernel_ne_bot_of_strictCoanalytic_analytic
        isNondegeneratePair_circleZBar_one.right_ne_zero
        circleZBar_mem_strictCoanalyticMultiplierSubmodule (one_mem _)) (heq.trans hbot)
    have hae := ae_hardyProj_ne_zero_and_cohardyProj_ne_zero_of_mem_pairedKernel hab hmem hφ_ne
    refine ⟨ne_zero_of_ae_l2_ne_zero hae.1, ne_zero_of_ae_l2_ne_zero hae.2, ?_⟩
    have hsub := hrel_sub a b hmem
    filter_upwards [hab.ae_sub_ne_zero, hae.1, Lp.multiplicationOperator_ae (a - b) (hardyProj φ),
      Lp.coeFn_neg (Lp.multiplicationOperator b φ), Lp.multiplicationOperator_ae b φ]
      with t hsub_t hpt hm1 hneg_t hm2 hφ0
    have hlhs : (Lp.multiplicationOperator (a - b) (hardyProj φ)) t ≠ 0 := by
      rw [hm1, smul_eq_mul]; exact mul_ne_zero hsub_t hpt
    rw [hsub, hneg_t, Pi.neg_apply, hm2, smul_eq_mul, hφ0, mul_zero, neg_zero] at hlhs
    exact hlhs rfl
  · rintro ⟨hpos, hneg, hφ_ae⟩
    have hφ_ne : φ ≠ 0 := fun h0 ↦ hpos (by rw [h0, map_zero])
    obtain ⟨a, b, ha, hb, hmem⟩ :=
      exists_ae_ne_zero_symbols_mem_pairedKernel_of_proj_ne_zero hpos hneg
    have hsub_ae : ∀ᵐ t ∂μT, (a - b) t ≠ 0 := by
      have hsub := hrel_sub a b hmem
      filter_upwards [hb, hφ_ae, Lp.multiplicationOperator_ae (a - b) (hardyProj φ),
        Lp.coeFn_neg (Lp.multiplicationOperator b φ), Lp.multiplicationOperator_ae b φ]
        with t hbt hφt hm1 hneg_t hm2 h0
      have hrhs : (-Lp.multiplicationOperator b φ) t ≠ 0 := by
        rw [hneg_t, Pi.neg_apply, hm2, smul_eq_mul]; exact neg_ne_zero.mpr (mul_ne_zero hbt hφt)
      rw [← hsub, hm1, smul_eq_mul, h0, zero_mul] at hrhs; exact hrhs rfl
    have hab : IsNondegeneratePair a b := (isNondegeneratePair_iff a b).mpr ⟨ha, hb, hsub_ae⟩
    refine ⟨pairedKernel a b, ⟨⟨a, b, hab, rfl⟩, hmem⟩, ?_⟩
    rintro K' ⟨⟨a', b', ha'b', heq'⟩, hmem'⟩; rw [heq'] at hmem' ⊢
    exact (pairedKernel_eq_of_mem_of_ne_zero hab ha'b' hφ_ne hmem hmem').symm

/-- Counterexample showing that without a.e.-nonvanishing on $\{\tilde a, \tilde b\}$, a nonzero
vector $\phi = 1 - \bar z \in L^2(\mathbb{T})$ (with $P^+ \phi \ne 0$, $P^- \phi \ne 0$, and
$\phi \ne 0$ a.e.) belongs to at least two distinct paired kernels, even with $\tilde a \ne 0$,
$\tilde b \ne 0$, and $\tilde a - \tilde b \ne 0$. -/
theorem exists_two_pairedKernels_mem_of_not_ae_ne_zero :
    let φ : CircleL2 := linftyToL2 (1 - circleZBar)
    φ ≠ 0 ∧ hardyProj φ ≠ 0 ∧ cohardyProj φ ≠ 0 ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), φ t ≠ 0) ∧
      ∃ a b a' b' : CircleLinf,
        IsNondegeneratePair a b ∧ a' ≠ 0 ∧ b' ≠ 0 ∧ a' - b' ≠ 0 ∧
        φ ∈ pairedKernel a b ∧ φ ∈ pairedKernel a' b' ∧
        pairedKernel a b ≠ pairedKernel a' b' := by
  intro φ; have hab := isNondegeneratePair_circleZBar_one
  have hmem := mem_pairedKernel_circleZBar_one_one_sub_circleZBar
  have hφ_ne : φ ≠ 0 := by
    rw [ne_eq, linftyToL2_eq_zero_iff, sub_eq_zero, eq_comm]; exact sub_ne_zero.mp hab.sub_ne_zero
  have hae := ae_hardyProj_ne_zero_and_cohardyProj_ne_zero_of_mem_pairedKernel hab hmem hφ_ne
  have hφ_ae : ∀ᵐ t ∂μT, φ t ≠ 0 := by
    filter_upwards [coeFn_linftyToL2 (1 - circleZBar), Lp.coeFn_sub 1 circleZBar,
      Lp.coeFn_sub circleZBar 1, hab.ae_sub_ne_zero] with t hc hs1 hs2 hzt
    rw [hc, hs1, Pi.sub_apply, sub_ne_zero, ne_comm, ← sub_ne_zero, ← Pi.sub_apply, ← hs2]
    exact hzt
  obtain ⟨ha'_ne, hsub_ne, hle, hneq⟩ := halfArc_pair_facts
  exact ⟨hφ_ne, ne_zero_of_ae_l2_ne_zero hae.1, ne_zero_of_ae_l2_ne_zero hae.2, hφ_ae,
    circleZBar, 1, halfArcInd * circleZBar, halfArcInd, hab, ha'_ne, halfArcInd_ne_zero,
    hsub_ne, hmem, hle hmem, hneq⟩

/-- Counterexample showing that a nonzero analytic vector $\phi = 1 \in H^2(\mathbb{T}) \subseteq
L^2(\mathbb{T})$ belongs to no paired kernel $\ker_{a,b}$ with $a \ne 0$ a.e. (and in particular
to no nondegenerate paired kernel). -/
theorem hardyBasis_zero_not_mem_pairedKernel_of_ae_ne_zero :
    let φ : CircleL2 := fourierBasis (T := 1) 0
    φ ≠ 0 ∧ (∀ a b : CircleLinf, (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0) →
        φ ∉ pairedKernel a b) ∧
      (∀ a b : CircleLinf, IsNondegeneratePair a b → φ ∉ pairedKernel a b) := by
  intro φ
  have hφ_ne : φ ≠ 0 := fun h0 ↦ zero_ne_one <| by
    have hn : ‖φ‖ = 1 := (fourierBasis (T := 1)).orthonormal.1 0; rwa [h0, norm_zero] at hn
  have hnot_mem : ∀ a b : CircleLinf, (∀ᵐ t ∂μT, a t ≠ 0) → φ ∉ pairedKernel a b :=
    fun a b ha hmem ↦ hφ_ne <| by
      rw [mem_pairedKernel_iff_pairedOp] at hmem
      have hfb : (fourierBasis (T := 1) 0 : CircleL2) ∈ TauCeti.hardySubmodule :=
        TauCeti.fourierBasis_mem_hardySubmodule 0
      change pairedOp a b (fourierBasis (T := 1) 0) = 0 at hmem
      rw [pairedOp_eq_of_mem_hardySubmodule a b hfb,
        multiplicationOperator_eq_zero_iff_of_ae_ne_zero ha] at hmem; exact hmem
  exact ⟨hφ_ne, hnot_mem, fun a b hab ↦ hnot_mem a b hab.ae_left_ne_zero⟩

private lemma linftyToL2_halfArcInd_not_ae_ne_zero :
    ¬ (∀ᵐ t ∂μT, (linftyToL2 halfArcInd) t ≠ 0) := by
  intro hae
  have heq : ∀ᵐ t ∂μT, (linftyToL2 halfArcInd) t = halfArc.indicator (1 : UnitAddCircle → ℂ) t :=
    (coeFn_linftyToL2 halfArcInd).trans coeFn_halfArcInd
  have hind_ne : ∀ᵐ t ∂μT, halfArc.indicator (1 : UnitAddCircle → ℂ) t ≠ 0 := by
    filter_upwards [hae, heq] with t ht h1; rwa [← h1]
  rw [ae_iff] at hind_ne
  refine muT_halfArc_compl_ne_zero (measure_mono_null (fun t ht ↦ ?_) hind_ne)
  rw [Set.mem_compl_iff] at ht; simp [ht]
private lemma ae_ne_zero_of_mem_hardySubmodule_ne_zero {g : CircleL2}
    (hg : g ∈ TauCeti.hardySubmodule) (hne : g ≠ 0) : ∀ᵐ t ∂μT, g t ≠ 0 :=
  TauCeti.HardySpace.ae_ne_zero (x := ⟨g, hg⟩) (fun h0 ↦ hne (Subtype.mk.inj h0))
private lemma halfArcInd_proj_ne_zero :
    hardyProj (linftyToL2 halfArcInd) ≠ 0 ∧ cohardyProj (linftyToL2 halfArcInd) ≠ 0 := by
  have hne : linftyToL2 halfArcInd ≠ 0 :=
    (linftyToL2_eq_zero_iff halfArcInd).not.mpr halfArcInd_ne_zero
  exact ⟨fun hp0 ↦ linftyToL2_halfArcInd_not_ae_ne_zero (ae_ne_zero_of_mem_orthogonal_ne_zero
      ((mem_hardySubmodule_orthogonal_iff_hardyProj_eq_zero _).mpr hp0) hne),
    fun hn0 ↦ linftyToL2_halfArcInd_not_ae_ne_zero (ae_ne_zero_of_mem_hardySubmodule_ne_zero
      ((mem_hardySubmodule_iff_cohardyProj_eq_zero _).mpr hn0) hne)⟩

/-- Counterexample showing that a half-circle indicator $\phi \in L^2(\mathbb{T}) \setminus \{0\}$
satisfies $P^+ \phi \ne 0$ and $P^- \phi \ne 0$ (hence belongs to a unique a.e.-nonzero paired
kernel), yet belongs to zero nondegenerate paired kernels because $\phi$ vanishes on a complementary
arc of positive measure. -/
theorem exists_unique_ae_ne_zero_pairedKernel_mem_not_nondegenerate :
    ∃ φ : CircleL2, φ ≠ 0 ∧ hardyProj φ ≠ 0 ∧ cohardyProj φ ≠ 0 ∧
      (∃! K : Submodule ℂ CircleL2,
        (∃ a b : CircleLinf, (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0) ∧
          (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0) ∧ K = pairedKernel a b) ∧ φ ∈ K) ∧
      (∀ a b : CircleLinf, IsNondegeneratePair a b → φ ∉ pairedKernel a b) := by
  let φ : CircleL2 := linftyToL2 halfArcInd
  have hφ_ne : φ ≠ 0 := (linftyToL2_eq_zero_iff halfArcInd).not.mpr halfArcInd_ne_zero
  obtain ⟨hpos_ne, hneg_ne⟩ := halfArcInd_proj_ne_zero
  refine ⟨φ, hφ_ne, hpos_ne, hneg_ne,
    existsUnique_ae_ne_zero_pairedKernel_of_proj_ne_zero hpos_ne hneg_ne, fun a b hab hmem ↦ ?_⟩
  have hex : ∃! K : Submodule ℂ CircleL2,
      (∃ a' b' : CircleLinf, IsNondegeneratePair a' b' ∧ K = pairedKernel a' b') ∧ φ ∈ K := by
    refine ⟨pairedKernel a b, ⟨⟨a, b, hab, rfl⟩, hmem⟩, ?_⟩
    rintro K' ⟨⟨a', b', ha'b', heq'⟩, hmem'⟩; rw [heq'] at hmem' ⊢
    exact (pairedKernel_eq_of_mem_of_ne_zero hab ha'b' hφ_ne hmem hmem').symm
  exact linftyToL2_halfArcInd_not_ae_ne_zero
    ((existsUnique_nondegenerate_pairedKernel_mem_iff φ).mp hex).2.2

/-- Refutation of the unrestricted reverse implication in Proposition 4.3 (`\label{prop:3.1}`). -/
theorem not_pairedKernel_eq_iff_mul_eq_unrestricted :
    ¬ ∀ a b : CircleLinf, IsNondegeneratePair a b → pairedKernel a b ≠ ⊥ →
      ∀ a' b' : CircleLinf, (pairedKernel a b = pairedKernel a' b' ↔ a * b' = a' * b) := fun h ↦ by
  obtain ⟨a, b, a', b', hab, hne, -, -, -, hmul, -, -, hneq⟩ :=
    exists_counterexample_pairedKernel_eq_without_ae_ne_zero
  exact hneq ((h a b hab hne a' b').mpr hmul)
/-- Refutation of the unrestricted intersection criterion in Corollary 4.4 (`\label{cor:3.2}`). -/
theorem not_pairedKernel_inf_ne_bot_iff_eq_unrestricted :
    ¬ ∀ a b : CircleLinf, IsNondegeneratePair a b → pairedKernel a b ≠ ⊥ →
      ∀ a' b' : CircleLinf,
        ((pairedKernel a b ⊓ pairedKernel a' b') ≠ ⊥ ↔ pairedKernel a b = pairedKernel a' b') :=
  fun h ↦ by
    obtain ⟨a, b, a', b', hab, hne, -, -, -, -, hinf, -, hneq⟩ :=
      exists_counterexample_pairedKernel_eq_without_ae_ne_zero
    exact hneq ((h a b hab hne a' b').mp hinf)
/-- Refutation of the unrestricted inclusion dichotomy in Corollary 4.5. -/
theorem not_pairedKernel_le_iff_eq_or_eq_bot_unrestricted :
    ¬ ∀ a b : CircleLinf, IsNondegeneratePair a b → pairedKernel a b ≠ ⊥ →
      ∀ a' b' : CircleLinf,
        (pairedKernel a b ≤ pairedKernel a' b' ↔
          pairedKernel a b = pairedKernel a' b' ∨ pairedKernel a b = ⊥) := fun h ↦ by
  obtain ⟨a, b, a', b', hab, hne, -, -, -, -, -, hle, hneq⟩ :=
    exists_counterexample_pairedKernel_eq_without_ae_ne_zero
  exact ((h a b hab hne a' b').mp hle).elim hneq hne
/-- Refutation of unrestricted uniqueness in Theorem 4.6 over arbitrary $L^\infty$ symbols. -/
theorem not_existsUnique_pairedKernel_mem :
    ¬ ∀ φ : CircleL2, φ ≠ 0 →
      ∃! K : Submodule ℂ CircleL2, (∃ a b : CircleLinf, K = pairedKernel a b) ∧ φ ∈ K := fun h ↦ by
  obtain ⟨hφ_ne, -, -, -, a, b, a', b', -, -, -, -, hmem1, hmem2, hneq⟩ :=
    exists_two_pairedKernels_mem_of_not_ae_ne_zero
  let ⟨_, _, hunique⟩ := h _ hφ_ne
  exact hneq ((hunique _ ⟨⟨a, b, rfl⟩, hmem1⟩).trans (hunique _ ⟨⟨a', b', rfl⟩, hmem2⟩).symm)
/-- Refutation of universal existence in Theorem 4.6 over a.e.-nonzero $L^\infty$ symbols. -/
theorem not_existsUnique_ae_ne_zero_pairedKernel_mem :
    ¬ ∀ φ : CircleL2, φ ≠ 0 →
      ∃! K : Submodule ℂ CircleL2,
        (∃ a b : CircleLinf, (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0) ∧
          (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0) ∧ K = pairedKernel a b) ∧ φ ∈ K :=
  fun h ↦ by
    obtain ⟨hφ_ne, hnot, -⟩ := hardyBasis_zero_not_mem_pairedKernel_of_ae_ne_zero
    obtain ⟨_, ⟨⟨a, b, ha, -, rfl⟩, hm⟩, -⟩ := h _ hφ_ne; exact hnot a b ha hm
/-- Refutation of universal existence in Theorem 4.6 over nondegenerate pairs $\{a, b\}$. -/
theorem not_existsUnique_nondegenerate_pairedKernel_mem :
    ¬ ∀ φ : CircleL2, φ ≠ 0 →
      ∃! K : Submodule ℂ CircleL2,
        (∃ a b : CircleLinf, IsNondegeneratePair a b ∧ K = pairedKernel a b) ∧ φ ∈ K := fun h ↦ by
  obtain ⟨hφ_ne, -, hnot⟩ := hardyBasis_zero_not_mem_pairedKernel_of_ae_ne_zero
  obtain ⟨_, ⟨⟨a, b, hab, rfl⟩, hm⟩, -⟩ := h _ hφ_ne; exact hnot a b hab hm
/-- Standing-hypothesis non-vacuity witness for Proposition 4.3, Corollaries 4.4–4.5, and
Theorem 4.6. -/
theorem exists_nondegenerate_pairedKernel_mem_witness :
    ∃ (a b : CircleLinf) (φ : CircleL2),
      IsNondegeneratePair a b ∧ φ ≠ 0 ∧ φ ∈ pairedKernel a b :=
  ⟨circleZBar, 1, linftyToL2 (1 - circleZBar), isNondegeneratePair_circleZBar_one,
    exists_two_pairedKernels_mem_of_not_ae_ne_zero.1,
    mem_pairedKernel_circleZBar_one_one_sub_circleZBar⟩

end InclusionEqualityAndUniqueness

end Papers.arxiv_2304_07252
