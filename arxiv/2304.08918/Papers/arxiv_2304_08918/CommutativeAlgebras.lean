module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwalombota Ilwale, "Symmetric
   $(\sigma,\tau)$-algebras and $(\sigma,\tau)$-Hochschild cohomology", arXiv:2304.08918v1,
   https://arxiv.org/abs/2304.08918v1. Original paper copyright (c) 2023 Kwalombota Ilwale,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08918.UfdDerivations
public import Papers.arxiv_2304_08918.SigmaTauAlgebras

import Mathlib.Algebra.GroupWithZero.Regular
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Commutative $(\sigma,\tau)$-algebras and quotient derivations

This file formalizes the first half of Section 6.2 of Kwalombota Ilwale,
*Symmetric $(\sigma,\tau)$-algebras and $(\sigma,\tau)$-Hochschild cohomology*
(arXiv:2304.08918), covering common divisors of $\delta(A) = (\tau - \sigma)(A)$ over a
commutative algebra `A`.

## Main declarations

* `isRegular_of_isRegularPair_of_dvd`: regularity of any common divisor `gHat` of `(τ - σ)(A)`
  when `(σ, τ)` is a regular pair.
* `deltaQuotDerivation`, `scaledDeltaQuot`: the quotient $(\sigma,\tau)$-derivation
  $X_1 = \delta / \hat{g}$ and the family $X_f = f \cdot (\delta / \hat{g})$ of symmetric
  $(\sigma,\tau)$-derivations on a commutative algebra `A`.
* `sigmaTauDerivation_existsUnique_of_commonDivisor`, `sigmaTauDerivationEquivOfCommonDivisor`,
  `sigmaTauDerivationBasisOfCommonDivisor`, `free_sigmaTauDerivation_of_commonDivisor`,
  `finrank_sigmaTauDerivation_of_commonDivisor`: Proposition 6.4 (when `gHat ∈ Im(τ - σ)` and
  `(σ, τ)` is regular, `SigmaTauDerivation K A A σ τ` is free of rank `1`).
* `sigmaTauAlgebraDiv`, `mem_tangentSpace_sigmaTauAlgebraDiv_iff`: the symmetric
  $(\sigma,\tau)$-algebra $\Sigma_{\hat{g}} = (A, M_{\hat{g}})$ and tangent space
  $T\Sigma_{\hat{g}} = M_{\hat{g}}$.
* `DivTangentSpace`, `DivTangentSpace.vec`, `DivTangentSpace.toTangentSpaceEquiv`,
  `DivTangentSpace.toDerivationHom`: bundled model of $T\Sigma_{\hat{g}}$ with compatible
  diamond-free `K`-module and `A`-module structures.
* `divTangentSpace_vec_injective`, `divTangentSpaceEquivA`, `divTangentSpaceBasis`,
  `free_divTangentSpace`, `finrank_divTangentSpace`: Proposition 6.5 (`prop regular`), proving
  `DivTangentSpace` is free of rank `1` over `A` with basis `δ / gHat`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2304_08918

/-! ### Quotient derivations by a common divisor of $\delta(A)$ -/

section DeltaQuotient

variable {K A : Type*} [CommSemiring K] [CommRing A] [Algebra K A] {σ τ : A →ₐ[K] A}

/-- If `(σ, τ)` is a regular pair on a commutative ring algebra `A` and `gHat` divides
`τ a - σ a` for every `a : A`, then `gHat` is regular. -/
theorem isRegular_of_isRegularPair_of_dvd {gHat : A} (hreg : IsRegularPair σ τ)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) : IsRegular gHat := by
  rcases (isRegularPair_iff σ τ).mp hreg with ⟨a₀, ha₀⟩
  rcases hdvd a₀ with ⟨k, hk⟩
  rw [hk] at ha₀; exact ha₀.of_mul_left

private noncomputable def deltaQuotFun {gHat : A} (hdvd : ∀ a : A, gHat ∣ τ a - σ a)
    (a : A) : A := Classical.choose (hdvd a)

private theorem gHat_mul_deltaQuotFun {gHat : A} (hdvd : ∀ a : A, gHat ∣ τ a - σ a) (a : A) :
    gHat * deltaQuotFun hdvd a = τ a - σ a := (Classical.choose_spec (hdvd a)).symm

/-- The quotient $(\sigma,\tau)$-derivation $X_1 = \delta / \hat{g}$ associated to a regular
common divisor `gHat` of `(τ - σ)(A)`. -/
noncomputable def deltaQuotDerivation {gHat : A} (hgHat : IsRegular gHat)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) : SigmaTauDerivation K A A σ τ where
  toLinearMap :=
    { toFun := deltaQuotFun hdvd
      map_add' := fun a b ↦ by
        refine hgHat.left ?_; dsimp only
        rw [mul_add, gHat_mul_deltaQuotFun, gHat_mul_deltaQuotFun, gHat_mul_deltaQuotFun,
          map_add, map_add]; ring
      map_smul' := fun r a ↦ by
        refine hgHat.left ?_; dsimp only
        rw [RingHom.id_apply, Algebra.mul_smul_comm, gHat_mul_deltaQuotFun,
          gHat_mul_deltaQuotFun, map_smul, map_smul, smul_sub] }
  leibniz' f g := by
    refine hgHat.left ?_
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    simp only [smul_eq_mul, op_smul_eq_mul, mul_add]
    rw [gHat_mul_deltaQuotFun]
    have hmul : gHat * (σ f * deltaQuotFun hdvd g) = σ f * (τ g - σ g) := by
      rw [mul_left_comm, gHat_mul_deltaQuotFun]
    have hmul' : gHat * (deltaQuotFun hdvd f * τ g) = (τ f - σ f) * τ g := by
      rw [← mul_assoc, gHat_mul_deltaQuotFun]
    rw [hmul, hmul', map_mul, map_mul]; ring

/-- Multiplying `deltaQuotDerivation hgHat hdvd a` on the left by `gHat` recovers `τ a - σ a`. -/
@[simp] theorem gHat_mul_deltaQuotDerivation {gHat : A} (hgHat : IsRegular gHat)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) (a : A) :
    gHat * deltaQuotDerivation hgHat hdvd a = τ a - σ a := gHat_mul_deltaQuotFun hdvd a

/-- Multiplying `deltaQuotDerivation hgHat hdvd a` on the right by `gHat` recovers `τ a - σ a`. -/
@[simp] theorem deltaQuotDerivation_mul_gHat {gHat : A} (hgHat : IsRegular gHat)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) (a : A) :
    deltaQuotDerivation hgHat hdvd a * gHat = τ a - σ a := by
  rw [mul_comm, gHat_mul_deltaQuotDerivation]

/-- Any `q` solving `gHat * q = τ a - σ a` equals `deltaQuotDerivation hgHat hdvd a`. -/
theorem deltaQuotDerivation_unique {gHat : A} (hgHat : IsRegular gHat)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) {a q : A} (hq : gHat * q = τ a - σ a) :
    deltaQuotDerivation hgHat hdvd a = q :=
  hgHat.left ((gHat_mul_deltaQuotDerivation hgHat hdvd a).trans hq.symm)

/-- A derivation `X` with `gHat * X a = τ a - σ a` for all `a` is `deltaQuotDerivation`. -/
theorem deltaQuotDerivation_eq_of_mul_eq {gHat : A} (hgHat : IsRegular gHat)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) {X : SigmaTauDerivation K A A σ τ}
    (hX : ∀ a : A, gHat * X a = τ a - σ a) : X = deltaQuotDerivation hgHat hdvd :=
  SigmaTauDerivation.ext fun a ↦ (deltaQuotDerivation_unique hgHat hdvd (hX a)).symm

/-- If `τ a₀ - σ a₀` is regular, then `deltaQuotDerivation hgHat hdvd a₀` is regular. -/
theorem isRegular_deltaQuotDerivation_apply {gHat : A} (hgHat : IsRegular gHat)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) {a₀ : A} (ha₀ : IsRegular (τ a₀ - σ a₀)) :
    IsRegular (deltaQuotDerivation hgHat hdvd a₀) := by
  rw [← gHat_mul_deltaQuotDerivation hgHat hdvd a₀] at ha₀; exact ha₀.of_mul_right

/-- `deltaQuotDerivation hgHat hdvd` is symmetric since `A` is commutative. -/
theorem isSymmetric_deltaQuotDerivation {gHat : A} (hgHat : IsRegular gHat)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) : (deltaQuotDerivation hgHat hdvd).IsSymmetric :=
  isSymmetric_of_commRing _

/-- The scaled quotient $(\sigma,\tau)$-derivation $X_f = f \cdot (\delta / \hat{g})$. -/
noncomputable def scaledDeltaQuot {gHat : A} (hgHat : IsRegular gHat)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) (f : A) : SigmaTauDerivation K A A σ τ :=
  f • deltaQuotDerivation hgHat hdvd

/-- Definitional formula for `scaledDeltaQuot`. -/
theorem scaledDeltaQuot_def {gHat : A} (hgHat : IsRegular gHat)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) (f : A) :
    scaledDeltaQuot hgHat hdvd f = f • deltaQuotDerivation hgHat hdvd := by rfl

/-- Evaluating `scaledDeltaQuot hgHat hdvd f` at `a` gives `f * X₁ a`. -/
@[simp] theorem scaledDeltaQuot_apply {gHat : A} (hgHat : IsRegular gHat)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) (f a : A) :
    scaledDeltaQuot hgHat hdvd f a = f * deltaQuotDerivation hgHat hdvd a := by rfl

/-- Multiplying `scaledDeltaQuot hgHat hdvd f a` by `gHat` yields `f * (τ a - σ a)`. -/
theorem gHat_mul_scaledDeltaQuot {gHat : A} (hgHat : IsRegular gHat)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) (f a : A) :
    gHat * scaledDeltaQuot hgHat hdvd f a = f * (τ a - σ a) := by
  rw [scaledDeltaQuot_apply, mul_left_comm, gHat_mul_deltaQuotDerivation]

/-- `scaledDeltaQuot hgHat hdvd 0` is `0`. -/
@[simp] theorem scaledDeltaQuot_zero {gHat : A} (hgHat : IsRegular gHat)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) : scaledDeltaQuot hgHat hdvd 0 = 0 := by
  rw [scaledDeltaQuot_def, zero_smul]

/-- `scaledDeltaQuot hgHat hdvd 1` is `deltaQuotDerivation hgHat hdvd`. -/
@[simp] theorem scaledDeltaQuot_one {gHat : A} (hgHat : IsRegular gHat)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) :
    scaledDeltaQuot hgHat hdvd 1 = deltaQuotDerivation hgHat hdvd := by
  rw [scaledDeltaQuot_def, one_smul]

/-- Negating the scalar in `scaledDeltaQuot` negates the derivation. -/
theorem scaledDeltaQuot_neg {gHat : A} (hgHat : IsRegular gHat)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) (f : A) :
    scaledDeltaQuot hgHat hdvd (-f) = -scaledDeltaQuot hgHat hdvd f := by
  rw [scaledDeltaQuot_def, scaledDeltaQuot_def, neg_smul]

/-- Subtracting scalars in `scaledDeltaQuot` corresponds to subtraction of derivations. -/
theorem scaledDeltaQuot_sub {gHat : A} (hgHat : IsRegular gHat)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) (f g : A) :
    scaledDeltaQuot hgHat hdvd (f - g) =
      scaledDeltaQuot hgHat hdvd f - scaledDeltaQuot hgHat hdvd g := by
  rw [scaledDeltaQuot_def, scaledDeltaQuot_def, scaledDeltaQuot_def, sub_smul]

/-- Adding scalars in `scaledDeltaQuot` corresponds to addition of derivations. -/
theorem scaledDeltaQuot_add {gHat : A} (hgHat : IsRegular gHat)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) (f g : A) :
    scaledDeltaQuot hgHat hdvd (f + g) =
      scaledDeltaQuot hgHat hdvd f + scaledDeltaQuot hgHat hdvd g := by
  rw [scaledDeltaQuot_def, scaledDeltaQuot_def, scaledDeltaQuot_def, add_smul]

/-- Left `A`-scaling on `scaledDeltaQuot` multiplies coefficients: `f • X_g = X_{fg}`. -/
theorem scaledDeltaQuot_smul {gHat : A} (hgHat : IsRegular gHat)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) (f g : A) :
    f • scaledDeltaQuot hgHat hdvd g = scaledDeltaQuot hgHat hdvd (f * g) := by
  rw [scaledDeltaQuot_def, smul_smul]; rfl

/-- `scaledDeltaQuot hgHat hdvd f` is symmetric for every `f : A`. -/
theorem isSymmetric_scaledDeltaQuot {gHat : A} (hgHat : IsRegular gHat)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) (f : A) :
    (scaledDeltaQuot hgHat hdvd f).IsSymmetric := isSymmetric_of_commRing _

end DeltaQuotient

/-! ### Proposition 6.4: common divisor in the image of $\delta$ -/

section Proposition64

variable {K A : Type*} [CommSemiring K] [CommRing A] [Algebra K A] {σ τ : A →ₐ[K] A} {gHat : A}

private theorem eq_zero_of_smul_deltaQuotDerivation_eq_zero (hreg : IsRegularPair σ τ)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) {c : A}
    (hc : c • deltaQuotDerivation (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd = 0) :
    c = 0 := by
  rcases (isRegularPair_iff σ τ).mp hreg with ⟨a₀, ha₀⟩
  have hmul : c * (τ a₀ - σ a₀) = 0 := by
    have ha := congrArg (fun D : SigmaTauDerivation K A A σ τ ↦ D a₀) hc
    simp only [SigmaTauDerivation.smul_selfComm_apply, zero_apply] at ha
    calc c * (τ a₀ - σ a₀)
        = gHat * (c * deltaQuotDerivation
            (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd a₀) := by
          rw [← gHat_mul_deltaQuotDerivation (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd]
          ring
      _ = 0 := by rw [ha, mul_zero]
  exact ha₀.right (hmul.trans (zero_mul _).symm)

/-- Proposition 6.4 (uniqueness and existence): if `(σ, τ)` is a regular pair and `gHat` is a
common divisor of `(τ - σ)(A)` lying in the image of `τ - σ`, then every
$(\sigma,\tau)$-derivation `X` is uniquely of the form `c • deltaQuotDerivation ...`. -/
theorem sigmaTauDerivation_existsUnique_of_commonDivisor (hreg : IsRegularPair σ τ)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) (him : ∃ g₀ : A, τ g₀ - σ g₀ = gHat)
    (X : SigmaTauDerivation K A A σ τ) :
    ∃! c : A,
      X = c • deltaQuotDerivation (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd := by
  rcases him with ⟨g₀, hg₀⟩
  have hgHat : IsRegular gHat := isRegular_of_isRegularPair_of_dvd hreg hdvd
  have hX : X = X g₀ • deltaQuotDerivation hgHat hdvd := by
    ext f; refine hgHat.left ?_
    have hleib := sigmaTauDerivation_delta_mul_eq X f g₀
    rw [hg₀] at hleib
    calc gHat * X f = X g₀ * (τ f - σ f) := hleib
      _ = X g₀ * (gHat * deltaQuotDerivation hgHat hdvd f) := by rw [gHat_mul_deltaQuotDerivation]
      _ = gHat * (X g₀ • deltaQuotDerivation hgHat hdvd) f := by
        rw [SigmaTauDerivation.smul_selfComm_apply]; ring
  refine ⟨X g₀, hX, fun c hc ↦ ?_⟩
  have hdiff : (X g₀ - c) • deltaQuotDerivation hgHat hdvd = 0 := by
    rw [sub_smul, ← hX, ← hc, sub_self]
  exact (sub_eq_zero.mp (eq_zero_of_smul_deltaQuotDerivation_eq_zero hreg hdvd hdiff)).symm

/-- Proposition 6.4 (`A`-linear equivalence): `A ≃ₗ[A] SigmaTauDerivation K A A σ τ`. -/
noncomputable def sigmaTauDerivationEquivOfCommonDivisor (hreg : IsRegularPair σ τ)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) (him : ∃ g₀ : A, τ g₀ - σ g₀ = gHat) :
    A ≃ₗ[A] SigmaTauDerivation K A A σ τ :=
  LinearEquiv.ofBijective
    { toFun := fun c ↦
        c • deltaQuotDerivation (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd
      map_add' := fun c₁ c₂ ↦
        add_smul c₁ c₂ (deltaQuotDerivation (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd)
      map_smul' := fun r c ↦ by simp only [RingHom.id_apply, smul_eq_mul, mul_smul] }
    ⟨fun c₁ c₂ h ↦ by
        obtain ⟨c, _, hu⟩ := sigmaTauDerivation_existsUnique_of_commonDivisor hreg hdvd him
          (c₁ • deltaQuotDerivation (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd)
        exact (hu c₁ rfl).trans (hu c₂ h).symm,
     fun X ↦ let ⟨c, hc, _⟩ := sigmaTauDerivation_existsUnique_of_commonDivisor hreg hdvd him X
       ⟨c, hc.symm⟩⟩

/-- Evaluating `sigmaTauDerivationEquivOfCommonDivisor` at `c` gives `c • X₁`. -/
@[simp] theorem sigmaTauDerivationEquivOfCommonDivisor_apply (hreg : IsRegularPair σ τ)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) (him : ∃ g₀ : A, τ g₀ - σ g₀ = gHat) (c : A) :
    sigmaTauDerivationEquivOfCommonDivisor hreg hdvd him c =
      c • deltaQuotDerivation (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd := by rfl

/-- Evaluating `(sigmaTauDerivationEquivOfCommonDivisor hreg hdvd him).symm` at `X₁` gives `1`. -/
@[simp] theorem sigmaTauDerivationEquivOfCommonDivisor_symm_apply_generator
    (hreg : IsRegularPair σ τ) (hdvd : ∀ a : A, gHat ∣ τ a - σ a)
    (him : ∃ g₀ : A, τ g₀ - σ g₀ = gHat) :
    (sigmaTauDerivationEquivOfCommonDivisor hreg hdvd him).symm
      (deltaQuotDerivation (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd) = 1 := by
  simpa using (sigmaTauDerivationEquivOfCommonDivisor hreg hdvd him).symm_apply_apply (1 : A)

/-- Evaluating `(sigmaTauDerivationEquivOfCommonDivisor hreg hdvd him).symm` at `c • X₁`. -/
theorem sigmaTauDerivationEquivOfCommonDivisor_symm_apply_smul
    (hreg : IsRegularPair σ τ) (hdvd : ∀ a : A, gHat ∣ τ a - σ a)
    (him : ∃ g₀ : A, τ g₀ - σ g₀ = gHat) (c : A) :
    (sigmaTauDerivationEquivOfCommonDivisor hreg hdvd him).symm
      (c • deltaQuotDerivation (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd) = c := by simp

/-- Proposition 6.4 (basis): the singleton `A`-basis of `SigmaTauDerivation K A A σ τ`. -/
noncomputable def sigmaTauDerivationBasisOfCommonDivisor (hreg : IsRegularPair σ τ)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) (him : ∃ g₀ : A, τ g₀ - σ g₀ = gHat) :
    Module.Basis (Fin 1) A (SigmaTauDerivation K A A σ τ) :=
  (Module.Basis.singleton (Fin 1) A).map (sigmaTauDerivationEquivOfCommonDivisor hreg hdvd him)

/-- Definitional formula for `sigmaTauDerivationBasisOfCommonDivisor`. -/
theorem sigmaTauDerivationBasisOfCommonDivisor_def (hreg : IsRegularPair σ τ)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) (him : ∃ g₀ : A, τ g₀ - σ g₀ = gHat) :
    sigmaTauDerivationBasisOfCommonDivisor hreg hdvd him =
      (Module.Basis.singleton (Fin 1) A).map
        (sigmaTauDerivationEquivOfCommonDivisor hreg hdvd him) := by rfl

/-- Every basis vector of `sigmaTauDerivationBasisOfCommonDivisor` equals `X₁`. -/
@[simp] theorem sigmaTauDerivationBasisOfCommonDivisor_apply (hreg : IsRegularPair σ τ)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) (him : ∃ g₀ : A, τ g₀ - σ g₀ = gHat) (i : Fin 1) :
    sigmaTauDerivationBasisOfCommonDivisor hreg hdvd him i =
      deltaQuotDerivation (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd := by
  rw [sigmaTauDerivationBasisOfCommonDivisor_def]; simp [Module.Basis.singleton_apply]

/-- The unique basis element `sigmaTauDerivationBasisOfCommonDivisor ... 0` is `X₁`. -/
theorem sigmaTauDerivationBasisOfCommonDivisor_zero (hreg : IsRegularPair σ τ)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) (him : ∃ g₀ : A, τ g₀ - σ g₀ = gHat) :
    sigmaTauDerivationBasisOfCommonDivisor hreg hdvd him 0 =
      deltaQuotDerivation (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd :=
  sigmaTauDerivationBasisOfCommonDivisor_apply hreg hdvd him 0

/-- Proposition 6.4 (freeness): `SigmaTauDerivation K A A σ τ` is a free `A`-module. -/
theorem free_sigmaTauDerivation_of_commonDivisor (hreg : IsRegularPair σ τ)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) (him : ∃ g₀ : A, τ g₀ - σ g₀ = gHat) :
    Module.Free A (SigmaTauDerivation K A A σ τ) :=
  Module.Free.of_basis (sigmaTauDerivationBasisOfCommonDivisor hreg hdvd him)

/-- Proposition 6.4 (rank): `SigmaTauDerivation K A A σ τ` has `A`-rank `1`. -/
theorem finrank_sigmaTauDerivation_of_commonDivisor (hreg : IsRegularPair σ τ)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) (him : ∃ g₀ : A, τ g₀ - σ g₀ = gHat) :
    Module.finrank A (SigmaTauDerivation K A A σ τ) = 1 :=
  (sigmaTauDerivationEquivOfCommonDivisor hreg hdvd him).symm.finrank_eq.trans
    (CommSemiring.finrank_self A)

end Proposition64

/-! ### The $(\sigma,\tau)$-algebra $\Sigma_{\hat{g}}$ and $T\Sigma_{\hat{g}}$ -/

section SigmaTauAlgebraDiv

variable {K A : Type*} [CommSemiring K] [CommRing A] [Algebra K A] {σ τ : A →ₐ[K] A} {gHat : A}

/-- The symmetric $(\sigma,\tau)$-algebra $\Sigma_{\hat{g}} = (A, M_{\hat{g}})$ indexed by
`A`, with constant endomorphisms `σ, τ` and derivations `f ↦ scaledDeltaQuot hgHat hdvd f`. -/
noncomputable def sigmaTauAlgebraDiv (hgHat : IsRegular gHat)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) : SigmaTauAlgebra K A A where
  sigma _ := σ
  tau _ := τ
  der f := scaledDeltaQuot hgHat hdvd f

/-- Every `sigma` of `sigmaTauAlgebraDiv` equals `σ`. -/
@[simp] theorem sigmaTauAlgebraDiv_sigma (hgHat : IsRegular gHat)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) (f : A) :
    (sigmaTauAlgebraDiv hgHat hdvd).sigma f = σ := by rfl

/-- Every `tau` of `sigmaTauAlgebraDiv` equals `τ`. -/
@[simp] theorem sigmaTauAlgebraDiv_tau (hgHat : IsRegular gHat)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) (f : A) :
    (sigmaTauAlgebraDiv hgHat hdvd).tau f = τ := by rfl

/-- The underlying `K`-linear map of `(sigmaTauAlgebraDiv hgHat hdvd).der f` is
`(scaledDeltaQuot hgHat hdvd f : A →ₗ[K] A)`. -/
@[simp] theorem coe_sigmaTauAlgebraDiv_der (hgHat : IsRegular gHat)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) (f : A) :
    ((sigmaTauAlgebraDiv hgHat hdvd).der f : A →ₗ[K] A) =
      (scaledDeltaQuot hgHat hdvd f : A →ₗ[K] A) := by rfl

/-- Evaluating `(sigmaTauAlgebraDiv hgHat hdvd).der f` at `a` yields `f * X₁ a`. -/
@[simp] theorem sigmaTauAlgebraDiv_der_apply (hgHat : IsRegular gHat)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) (f a : A) :
    (sigmaTauAlgebraDiv hgHat hdvd).der f a = f * deltaQuotDerivation hgHat hdvd a := by rfl

/-- `sigmaTauAlgebraDiv hgHat hdvd` is symmetric since `A` is commutative. -/
theorem isSymmetric_sigmaTauAlgebraDiv (hgHat : IsRegular gHat)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) : (sigmaTauAlgebraDiv hgHat hdvd).IsSymmetric :=
  SigmaTauAlgebra.isSymmetric_of_commSemiring _

/-- `sigmaTauAlgebraDiv hgHat hdvd` is regular whenever `(σ, τ)` is a regular pair. -/
theorem isRegular_sigmaTauAlgebraDiv (hgHat : IsRegular gHat)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) (hreg : IsRegularPair σ τ) :
    (sigmaTauAlgebraDiv hgHat hdvd).IsRegular := by
  rw [SigmaTauAlgebra.isRegular_iff]; intro _
  rw [sigmaTauAlgebraDiv_sigma, sigmaTauAlgebraDiv_tau]; exact hreg

/-- Characterization of $T\Sigma_{\hat{g}} = M_{\hat{g}}$: the $K$-span of `{X_f | f : A}`
consists precisely of the maps `scaledDeltaQuot hgHat hdvd f`. -/
theorem mem_tangentSpace_sigmaTauAlgebraDiv_iff (hgHat : IsRegular gHat)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) (φ : A →ₗ[K] A) :
    φ ∈ (sigmaTauAlgebraDiv hgHat hdvd).tangentSpace ↔
      ∃ f : A, φ = (scaledDeltaQuot hgHat hdvd f : A →ₗ[K] A) := by
  constructor
  · intro hφ
    rw [SigmaTauAlgebra.mem_tangentSpace_iff] at hφ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
    · rintro _ ⟨f, rfl⟩; exact ⟨f, coe_sigmaTauAlgebraDiv_der hgHat hdvd f⟩
    · refine ⟨0, ?_⟩; simp only [scaledDeltaQuot_zero, SigmaTauDerivation.coe_zero_toLinearMap]
    · rintro _ _ _ _ ⟨f₁, rfl⟩ ⟨f₂, rfl⟩
      refine ⟨f₁ + f₂, ?_⟩
      simp only [scaledDeltaQuot_add, SigmaTauDerivation.coe_add_toLinearMap]
    · rintro r _ _ ⟨f, rfl⟩
      refine ⟨r • f, ?_⟩
      rw [← SigmaTauDerivation.coe_smul_toLinearMap]; congr 1; ext a
      rw [FunLike.coe_smul, Pi.smul_apply, scaledDeltaQuot_apply, scaledDeltaQuot_apply,
        Algebra.smul_mul_assoc]
  · rintro ⟨f, rfl⟩
    rw [← coe_sigmaTauAlgebraDiv_der hgHat hdvd f]
    exact (sigmaTauAlgebraDiv hgHat hdvd).tangentVec_mem_tangentSpace f

end SigmaTauAlgebraDiv

/-! ### Bundled tangent space `DivTangentSpace` with $A$-module and $K$-module structures -/

/-- The tangent space $T\Sigma_{\hat{g}} = \{ f \cdot (\delta / \hat{g}) \mid f \in A \}$
bundled as a subtype of `SigmaTauDerivation K A A σ τ` so that it carries compatible
`K`-module and `A`-module structures without scalar-action diamonds. -/
structure DivTangentSpace {K A : Type*} [CommSemiring K] [CommRing A] [Algebra K A]
    {σ τ : A →ₐ[K] A} {gHat : A} (hgHat : IsRegular gHat)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) where
  /-- The underlying $(\sigma,\tau)$-derivation. -/
  toDerivation : SigmaTauDerivation K A A σ τ
  /-- Witness that the derivation lies in $M_{\hat{g}} = \{ X_f \mid f \in A \}$. -/
  mem' : ∃ f : A, toDerivation = scaledDeltaQuot hgHat hdvd f

namespace DivTangentSpace

section Basic

variable {K A : Type*} [CommSemiring K] [CommRing A] [Algebra K A]
  {σ τ : A →ₐ[K] A} {gHat : A} {hgHat : IsRegular gHat}
  {hdvd : ∀ a : A, gHat ∣ τ a - σ a}

/-- Two elements of `DivTangentSpace` are equal iff their underlying derivations are equal. -/
@[ext] theorem ext {x y : DivTangentSpace hgHat hdvd} (h : x.toDerivation = y.toDerivation) :
    x = y := by
  cases x; cases y; congr

variable (hgHat hdvd) in
/-- The generator multiple $X_f = f \cdot (\delta / \hat{g})$ viewed as an element of
`DivTangentSpace hgHat hdvd`. -/
noncomputable def vec (f : A) : DivTangentSpace hgHat hdvd where
  toDerivation := scaledDeltaQuot hgHat hdvd f
  mem' := ⟨f, rfl⟩

/-- Definitional formula for `DivTangentSpace.vec`. -/
theorem vec_def (f : A) :
    vec hgHat hdvd f = ⟨scaledDeltaQuot hgHat hdvd f, ⟨f, rfl⟩⟩ := by rfl

/-- The underlying derivation of `vec hgHat hdvd f` is `scaledDeltaQuot hgHat hdvd f`. -/
@[simp] theorem toDerivation_vec (f : A) :
    (vec hgHat hdvd f).toDerivation = scaledDeltaQuot hgHat hdvd f := by rfl

/-- Every element of `DivTangentSpace hgHat hdvd` is of the form `vec hgHat hdvd f`. -/
theorem exists_vec (x : DivTangentSpace hgHat hdvd) : ∃ f : A, x = vec hgHat hdvd f :=
  let ⟨f, hf⟩ := x.mem'; ⟨f, ext hf⟩

noncomputable instance instZero : Zero (DivTangentSpace hgHat hdvd) :=
  ⟨⟨0, ⟨0, (scaledDeltaQuot_zero hgHat hdvd).symm⟩⟩⟩

noncomputable instance instInhabited : Inhabited (DivTangentSpace hgHat hdvd) := ⟨0⟩

noncomputable instance instAdd : Add (DivTangentSpace hgHat hdvd) :=
  ⟨fun x y ↦ ⟨x.toDerivation + y.toDerivation, by
    rcases x.mem' with ⟨f, hf⟩; rcases y.mem' with ⟨g, hg⟩
    exact ⟨f + g, by rw [hf, hg, scaledDeltaQuot_add]⟩⟩⟩

noncomputable instance instNeg : Neg (DivTangentSpace hgHat hdvd) :=
  ⟨fun x ↦ ⟨-x.toDerivation, by
    rcases x.mem' with ⟨f, hf⟩; exact ⟨-f, by rw [hf, scaledDeltaQuot_neg]⟩⟩⟩

noncomputable instance instSub : Sub (DivTangentSpace hgHat hdvd) :=
  ⟨fun x y ↦ ⟨x.toDerivation - y.toDerivation, by
    rcases x.mem' with ⟨f, hf⟩; rcases y.mem' with ⟨g, hg⟩
    exact ⟨f - g, by rw [hf, hg, scaledDeltaQuot_sub]⟩⟩⟩

/-- The underlying derivation of `0` is `0`. -/
@[simp] theorem toDerivation_zero : (0 : DivTangentSpace hgHat hdvd).toDerivation = 0 := by rfl

/-- The underlying derivation of `x + y` is `x.toDerivation + y.toDerivation`. -/
@[simp] theorem toDerivation_add (x y : DivTangentSpace hgHat hdvd) :
    (x + y).toDerivation = x.toDerivation + y.toDerivation := by rfl

/-- The underlying derivation of `-x` is `-x.toDerivation`. -/
@[simp] theorem toDerivation_neg (x : DivTangentSpace hgHat hdvd) :
    (-x).toDerivation = -x.toDerivation := by rfl

/-- The underlying derivation of `x - y` is `x.toDerivation - y.toDerivation`. -/
@[simp] theorem toDerivation_sub (x y : DivTangentSpace hgHat hdvd) :
    (x - y).toDerivation = x.toDerivation - y.toDerivation := by rfl

/-- `vec hgHat hdvd 0` equals `0`. -/
@[simp] theorem vec_zero : vec hgHat hdvd 0 = 0 := ext (scaledDeltaQuot_zero hgHat hdvd)

/-- Addition of `vec` adds the coefficients: `vec (f + g) = vec f + vec g`. -/
@[simp] theorem vec_add (f g : A) :
    vec hgHat hdvd (f + g) = vec hgHat hdvd f + vec hgHat hdvd g :=
  ext (scaledDeltaQuot_add hgHat hdvd f g)

/-- Negation in `vec` negates the coefficient: `vec (-f) = -vec f`. -/
@[simp] theorem vec_neg (f : A) : vec hgHat hdvd (-f) = -vec hgHat hdvd f :=
  ext (scaledDeltaQuot_neg hgHat hdvd f)

/-- Subtraction in `vec` subtracts the coefficients: `vec (f - g) = vec f - vec g`. -/
@[simp] theorem vec_sub (f g : A) :
    vec hgHat hdvd (f - g) = vec hgHat hdvd f - vec hgHat hdvd g :=
  ext (scaledDeltaQuot_sub hgHat hdvd f g)

section ScalarActions

noncomputable instance instSMul {R : Type*} [Monoid R] [DistribMulAction R A]
    [SMulCommClass K R A] [SMulCommClass R A A] :
    SMul R (DivTangentSpace hgHat hdvd) :=
  ⟨fun r x ↦
    ⟨{ toLinearMap :=
         { toFun := fun a ↦ r • x.toDerivation a
           map_add' := fun a b ↦ by rw [map_add, smul_add]
           map_smul' := fun k a ↦ by
             rw [SigmaTauDerivation.map_smul, RingHom.id_apply]
             exact (smul_comm k r (x.toDerivation a)).symm }
       leibniz' := fun f g ↦ by
         simp only [LinearMap.coe_mk, AddHom.coe_mk, SigmaTauDerivation.leibniz_self, smul_add,
           smul_eq_mul, op_smul_eq_mul]
         have h1 : r • (σ f * x.toDerivation g) = σ f * (r • x.toDerivation g) :=
           smul_comm r (σ f) (x.toDerivation g)
         have h2 : r • (x.toDerivation f * τ g) = (r • x.toDerivation f) * τ g := by
           rw [mul_comm (x.toDerivation f) (τ g), mul_comm (r • x.toDerivation f) (τ g)]
           exact smul_comm r (τ g) (x.toDerivation f)
         rw [h1, h2] },
     by
       rcases x.mem' with ⟨f, hf⟩
       refine ⟨r • f, ?_⟩; ext a
       change r • x.toDerivation a = scaledDeltaQuot hgHat hdvd (r • f) a
       rw [hf, scaledDeltaQuot_apply, scaledDeltaQuot_apply, mul_comm f, mul_comm (r • f)]
       exact smul_comm r (deltaQuotDerivation hgHat hdvd a) f⟩⟩

/-- Evaluating `(r • x).toDerivation` at `a` gives `r • x.toDerivation a`. -/
@[simp] theorem toDerivation_smul_apply {R : Type*} [Monoid R] [DistribMulAction R A]
    [SMulCommClass K R A] [SMulCommClass R A A]
    (r : R) (x : DivTangentSpace hgHat hdvd) (a : A) :
    (r • x).toDerivation a = r • x.toDerivation a := by rfl

noncomputable instance instAddCommMonoid : AddCommMonoid (DivTangentSpace hgHat hdvd) where
  add := (· + ·)
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero := 0
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul n x := n • x
  nsmul_zero x := ext (SigmaTauDerivation.ext fun a ↦ by simp)
  nsmul_succ n x := ext (SigmaTauDerivation.ext fun a ↦ by simp; ring)
  add_comm _ _ := ext (add_comm _ _)

noncomputable instance instAddCommGroup : AddCommGroup (DivTangentSpace hgHat hdvd) where
  __ := instAddCommMonoid
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  zsmul z x := z • x
  zsmul_zero' x := ext (SigmaTauDerivation.ext fun a ↦ by simp)
  zsmul_succ' n x := ext (SigmaTauDerivation.ext fun a ↦ by simp; ring)
  zsmul_neg' n x := ext (SigmaTauDerivation.ext fun a ↦ by
    simpa only [toDerivation_smul_apply, toDerivation_neg, neg_apply] using
      SubNegMonoid.zsmul_neg' n (x.toDerivation a))
  neg_add_cancel _ := ext (neg_add_cancel _)

noncomputable instance instModule {R : Type*} [Semiring R] [Module R A]
    [SMulCommClass K R A] [SMulCommClass R A A] :
    Module R (DivTangentSpace hgHat hdvd) where
  smul := (· • ·)
  one_smul x := ext (SigmaTauDerivation.ext fun a ↦ by simp)
  mul_smul r s x := ext (SigmaTauDerivation.ext fun a ↦ by simp [mul_smul])
  smul_zero r := ext (SigmaTauDerivation.ext fun a ↦ by simp)
  smul_add r x y := ext (SigmaTauDerivation.ext fun a ↦ by simp [smul_add])
  add_smul r s x := ext (SigmaTauDerivation.ext fun a ↦ by simp [add_smul])
  zero_smul x := ext (SigmaTauDerivation.ext fun a ↦ by simp)

instance instIsScalarTower {R S : Type*} [Semiring R] [Semiring S]
    [Module R A] [Module S A] [SMulCommClass K R A] [SMulCommClass R A A]
    [SMulCommClass K S A] [SMulCommClass S A A] [SMul R S] [IsScalarTower R S A] :
    IsScalarTower R S (DivTangentSpace hgHat hdvd) where
  smul_assoc r s x := ext (SigmaTauDerivation.ext fun a ↦ by simp [smul_assoc])

instance instSMulCommClass {R S : Type*} [Semiring R] [Semiring S]
    [Module R A] [Module S A] [SMulCommClass K R A] [SMulCommClass R A A]
    [SMulCommClass K S A] [SMulCommClass S A A] [SMulCommClass R S A] :
    SMulCommClass R S (DivTangentSpace hgHat hdvd) where
  smul_comm r s x := ext (SigmaTauDerivation.ext fun a ↦ by simp [smul_comm])

/-- General scalar multiplication on `vec`: `r • vec g = vec (r • g)`. -/
@[simp] theorem rsmul_vec {R : Type*} [Semiring R] [Module R A]
    [SMulCommClass K R A] [SMulCommClass R A A] (r : R) (g : A) :
    r • vec hgHat hdvd g = vec hgHat hdvd (r • g) := by
  ext a
  rw [toDerivation_smul_apply, toDerivation_vec, toDerivation_vec, scaledDeltaQuot_apply,
    scaledDeltaQuot_apply, mul_comm g, mul_comm (r • g)]
  exact smul_comm r (deltaQuotDerivation hgHat hdvd a) g

/-- Left `A`-module multiplication on `vec`: `f • X_g = X_{fg}` (eq. L1740). -/
theorem smul_vec (f g : A) : f • vec hgHat hdvd g = vec hgHat hdvd (f * g) := rsmul_vec f g

end ScalarActions

section TangentSpaceEquiv

variable (hgHat hdvd)

/-- The canonical `K`-linear isomorphism between `DivTangentSpace hgHat hdvd` and
`(sigmaTauAlgebraDiv hgHat hdvd).tangentSpace`, sending `vec f` to `tangentVec f`. -/
noncomputable def toTangentSpaceEquiv :
    DivTangentSpace hgHat hdvd ≃ₗ[K] (sigmaTauAlgebraDiv hgHat hdvd).tangentSpace where
  toFun x :=
    ⟨(x.toDerivation : A →ₗ[K] A), by
      rcases x.mem' with ⟨f, hf⟩
      rw [mem_tangentSpace_sigmaTauAlgebraDiv_iff]
      exact ⟨f, congrArg SigmaTauDerivation.toLinearMap hf⟩⟩
  invFun φ :=
    ⟨{ toLinearMap := (φ : A →ₗ[K] A)
       leibniz' := fun a b ↦ by
         obtain ⟨f, hf⟩ := (mem_tangentSpace_sigmaTauAlgebraDiv_iff hgHat hdvd φ.1).mp φ.2
         have hfa : ∀ x : A, (φ : A →ₗ[K] A) x = scaledDeltaQuot hgHat hdvd f x :=
           fun x ↦ congrArg (fun ψ : A →ₗ[K] A ↦ ψ x) hf
         simpa only [SigmaTauDerivation.toLinearMap_apply, SigmaTauDerivation.coe_toLinearMap,
           hfa] using (scaledDeltaQuot hgHat hdvd f).leibniz a b },
     by
       obtain ⟨f, hf⟩ := (mem_tangentSpace_sigmaTauAlgebraDiv_iff hgHat hdvd φ.1).mp φ.2
       exact ⟨f, SigmaTauDerivation.ext fun a ↦ congrArg (fun ψ : A →ₗ[K] A ↦ ψ a) hf⟩⟩
  left_inv x := ext (SigmaTauDerivation.ext fun _ ↦ rfl)
  right_inv φ := Subtype.ext (LinearMap.ext fun _ ↦ rfl)
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ rfl)

/-- `toTangentSpaceEquiv` sends `vec f` to `tangentVec f`. -/
@[simp] theorem toTangentSpaceEquiv_vec (f : A) :
    toTangentSpaceEquiv hgHat hdvd (vec hgHat hdvd f) =
      (sigmaTauAlgebraDiv hgHat hdvd).tangentVec f := by
  refine Subtype.ext ?_
  change (scaledDeltaQuot hgHat hdvd f : A →ₗ[K] A) =
    (((sigmaTauAlgebraDiv hgHat hdvd).tangentVec f :
      (sigmaTauAlgebraDiv hgHat hdvd).tangentSpace) : A →ₗ[K] A)
  rw [SigmaTauAlgebra.coe_tangentVec, coe_sigmaTauAlgebraDiv_der]

/-- `(toTangentSpaceEquiv hgHat hdvd).symm` sends `tangentVec f` to `vec f`. -/
@[simp] theorem toTangentSpaceEquiv_symm_tangentVec (f : A) :
    (toTangentSpaceEquiv hgHat hdvd).symm ((sigmaTauAlgebraDiv hgHat hdvd).tangentVec f) =
      vec hgHat hdvd f :=
  (toTangentSpaceEquiv hgHat hdvd).symm_apply_eq.mpr (toTangentSpaceEquiv_vec hgHat hdvd f).symm

/-- Coercing `toTangentSpaceEquiv hgHat hdvd x` to `A →ₗ[K] A` recovers `x.toDerivation`. -/
@[simp] theorem coe_toTangentSpaceEquiv_apply (x : DivTangentSpace hgHat hdvd) :
    ((toTangentSpaceEquiv hgHat hdvd x : (sigmaTauAlgebraDiv hgHat hdvd).tangentSpace) :
      A →ₗ[K] A) = (x.toDerivation : A →ₗ[K] A) := by rfl

/-- Coercing `((toTangentSpaceEquiv hgHat hdvd).symm φ).toDerivation` to `A →ₗ[K] A` gives `φ`. -/
@[simp] theorem toLinearMap_toDerivation_toTangentSpaceEquiv_symm
    (φ : (sigmaTauAlgebraDiv hgHat hdvd).tangentSpace) :
    (((toTangentSpaceEquiv hgHat hdvd).symm φ).toDerivation : A →ₗ[K] A) =
      (φ : A →ₗ[K] A) := by rfl

/-- The canonical injective `A`-linear inclusion into `SigmaTauDerivation K A A σ τ`. -/
noncomputable def toDerivationHom :
    DivTangentSpace hgHat hdvd →ₗ[A] SigmaTauDerivation K A A σ τ where
  toFun x := x.toDerivation
  map_add' _ _ := rfl
  map_smul' _ _ := SigmaTauDerivation.ext fun _ ↦ rfl

/-- Evaluating `toDerivationHom hgHat hdvd` at `x` returns `x.toDerivation`. -/
@[simp] theorem toDerivationHom_apply (x : DivTangentSpace hgHat hdvd) :
    toDerivationHom hgHat hdvd x = x.toDerivation := by rfl

/-- `toDerivationHom hgHat hdvd` is injective. -/
theorem toDerivationHom_injective : Function.Injective (toDerivationHom hgHat hdvd) :=
  fun _ _ h ↦ ext h

end TangentSpaceEquiv

end Basic

end DivTangentSpace

/-! ### Proposition 6.5: freeness and rank of $T\Sigma_{\hat{g}}$ -/

section Proposition65

variable {K A : Type*} [CommSemiring K] [CommRing A] [Algebra K A] {σ τ : A →ₐ[K] A} {gHat : A}

/-- Proposition 6.5 (injectivity of `f ↦ f • X₁`): `DivTangentSpace.vec ...` is injective. -/
theorem divTangentSpace_vec_injective (hreg : IsRegularPair σ τ)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) :
    Function.Injective
      (DivTangentSpace.vec (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd) := by
  intro f₁ f₂ h
  rcases (isRegularPair_iff σ τ).mp hreg with ⟨a₀, ha₀⟩
  have hreg_quot := isRegular_deltaQuotDerivation_apply
    (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd ha₀
  have hev := congrArg (fun x ↦ x.toDerivation a₀) h
  simp only [DivTangentSpace.toDerivation_vec, scaledDeltaQuot_apply] at hev
  exact hreg_quot.right hev

/-- Proposition 6.5 (`A`-linear isomorphism): `A ≃ₗ[A] DivTangentSpace ...`. -/
noncomputable def divTangentSpaceEquivA (hreg : IsRegularPair σ τ)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) :
    A ≃ₗ[A] DivTangentSpace (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd :=
  LinearEquiv.ofBijective
    { toFun := DivTangentSpace.vec (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd
      map_add' := fun f g ↦ DivTangentSpace.vec_add f g
      map_smul' := fun r f ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, DivTangentSpace.smul_vec] }
    ⟨divTangentSpace_vec_injective hreg hdvd, fun x ↦ by
      rcases x.exists_vec with ⟨f, rfl⟩; exact ⟨f, rfl⟩⟩

/-- Evaluating `divTangentSpaceEquivA` at `f` yields `DivTangentSpace.vec ... f`. -/
@[simp] theorem divTangentSpaceEquivA_apply (hreg : IsRegularPair σ τ)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) (f : A) :
    divTangentSpaceEquivA hreg hdvd f =
      DivTangentSpace.vec (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd f := by rfl

/-- Evaluating `(divTangentSpaceEquivA hreg hdvd).symm` at `DivTangentSpace.vec ... f`. -/
@[simp] theorem divTangentSpaceEquivA_symm_apply (hreg : IsRegularPair σ τ)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) (f : A) :
    (divTangentSpaceEquivA hreg hdvd).symm
      (DivTangentSpace.vec (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd f) = f := by
  simpa using (divTangentSpaceEquivA hreg hdvd).symm_apply_apply f

/-- Proposition 6.5 (`prop regular`): the singleton `A`-basis of `DivTangentSpace`. -/
noncomputable def divTangentSpaceBasis (hreg : IsRegularPair σ τ)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) :
    Module.Basis (Fin 1) A
      (DivTangentSpace (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd) :=
  (Module.Basis.singleton (Fin 1) A).map (divTangentSpaceEquivA hreg hdvd)

/-- Definitional formula for `divTangentSpaceBasis`. -/
theorem divTangentSpaceBasis_def (hreg : IsRegularPair σ τ) (hdvd : ∀ a : A, gHat ∣ τ a - σ a) :
    divTangentSpaceBasis hreg hdvd =
      (Module.Basis.singleton (Fin 1) A).map (divTangentSpaceEquivA hreg hdvd) := by rfl

/-- Every basis vector of `divTangentSpaceBasis` equals `DivTangentSpace.vec ... 1`. -/
@[simp] theorem divTangentSpaceBasis_apply (hreg : IsRegularPair σ τ)
    (hdvd : ∀ a : A, gHat ∣ τ a - σ a) (i : Fin 1) :
    divTangentSpaceBasis hreg hdvd i =
      DivTangentSpace.vec (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd 1 := by
  rw [divTangentSpaceBasis_def]; simp [Module.Basis.singleton_apply]

/-- The unique basis element `divTangentSpaceBasis hreg hdvd 0` is `vec ... 1`. -/
theorem divTangentSpaceBasis_zero (hreg : IsRegularPair σ τ) (hdvd : ∀ a : A, gHat ∣ τ a - σ a) :
    divTangentSpaceBasis hreg hdvd 0 =
      DivTangentSpace.vec (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd 1 :=
  divTangentSpaceBasis_apply hreg hdvd 0

/-- Proposition 6.5 (freeness): `DivTangentSpace ...` is a free `A`-module. -/
theorem free_divTangentSpace (hreg : IsRegularPair σ τ) (hdvd : ∀ a : A, gHat ∣ τ a - σ a) :
    Module.Free A (DivTangentSpace (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd) :=
  Module.Free.of_basis (divTangentSpaceBasis hreg hdvd)

/-- Proposition 6.5 (rank): `DivTangentSpace ...` has `A`-rank `1`. -/
theorem finrank_divTangentSpace (hreg : IsRegularPair σ τ) (hdvd : ∀ a : A, gHat ∣ τ a - σ a) :
    Module.finrank A (DivTangentSpace (isRegular_of_isRegularPair_of_dvd hreg hdvd) hdvd) = 1 :=
  (divTangentSpaceEquivA hreg hdvd).symm.finrank_eq.trans (CommSemiring.finrank_self A)

end Proposition65

end Papers.arxiv_2304_08918
