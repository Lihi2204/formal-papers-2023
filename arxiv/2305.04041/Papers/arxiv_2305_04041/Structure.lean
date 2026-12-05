module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Zahari, "Classification,
   \alpha^k-Derivations and Centroids of 4-dimensional Complex Hom-associative Dialgebras",
   arXiv:2305.04041 (v1), https://arxiv.org/abs/2305.04041. Original paper copyright (c) 2023
   Ahmed Zahari, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Dialgebra.HomDialgebra
public import PaperLib.Algebra.Dialgebra.RelatedAlgebras
public import Mathlib.Basic.Complex.Basic

/-!
# Structure of Hom-Associative Dialgebras (`arXiv:2305.04041v1`, Section 2)

Formalizes Section 2 (`\section{Structure of Hom-associative dialgebras}`, lines 191–457) of
`main.tex` by Ahmed Zahari under standard Lean axioms only:
Hom-associative dialgebras, subdialgebras, ideals, homomorphisms, strict bar-units,
Hom-dendriform algebras, Hom-Zinbiel algebras, left and right Hom-dipterous algebras, concrete
2D and 3D basis algebras, Yau twisting and untwisting, linear base-change transport, and
automorphism conjugation. All declarations live in `namespace Papers.arxiv_2305_04041`.

## Main declarations

- **Subdialgebras, ideals, morphisms, and strict bar-units**: `IsSubdialgebra`, `IsIdeal`,
  `IsIdeal.isSubdialgebra`, `isIdeal_ker`, `isSubdialgebra_range`,
  `homMap_eq_id_of_isStrictBarUnit`, `isMultiplicative_of_isStrictBarUnit`,
  `toDialgebraOfStrictBarUnit`, `existsUnique_dialgebra_of_isStrictBarUnit`.
- **Hom-dendriform algebras and 2D/3D examples**: `IsLiteralLine237HomDendriform`,
  `homDendriform_exampleTwoDim`, `homDendriform_exampleTwoDimComplex`,
  `isMultiplicative_homDendriform_exampleTwoDim`, `homDendriform_exampleThreeDim`,
  `homDendriform_exampleThreeDimComplex`, `isMultiplicative_homDendriform_exampleThreeDim`,
  `not_isLiteralLine237HomDendriform_exampleThreeDim`,
  `not_isLiteralLine237HomDendriform_exampleThreeDimComplex`.
- **Hom-Zinbiel 2D basis tables, symmetric Hom-dendriform bijection, and symmetrized dialgebra**:
  `homZinbiel_tableOnePrec`, `not_isHomZinbiel_tableOne`, `homZinbiel_tableTwoPrec`,
  `not_isHomZinbiel_tableTwo`, `not_isMultiplicative_homZinbiel_tableTwo`,
  `homZinbiel_tableThreePrec`, `not_isHomZinbiel_tableThree`,
  `not_isMultiplicative_homZinbiel_tableThree`, `homZinbiel_repairedTwoDim`,
  `homZinbiel_repairedTwoDimComplex`, `homZinbiel_repairedTwoDimComplex_properties`,
  `isMultiplicative_toHomDendriformAlgebra_iff`, `isMultiplicative_toHomZinbielAlgebra_iff`,
  `equivMultiplicativeSymmetricHomDendriform`, `homZinbiel_toCommHomDialgebra`,
  `isMultiplicative_homZinbiel_toCommHomDialgebra`.
- **Hom-dipterous 3D basis examples and Yau twists**:
  `leftHomDipterous_exampleThreeDimOne`, `leftHomDipterous_exampleThreeDimTwo`,
  `rightHomDipterous_exampleThreeDimOne`, `rightHomDipterous_exampleThreeDimTwo`,
  `leftDipterous_yauTwist_homDipterous`, `rightDipterous_yauTwist_homDipterous`.
- **Untwisting, base-change transport, and automorphism conjugation**:
  `existsUnique_untwist_iff`, `isDialgebraPair_homMap_comp_of_involutive`,
  `untwistOfDialgebraPair`, `invUntwist`, `yauTwist_invUntwist`, `selfTransport`,
  `selfTransportEquiv`, `isMultiplicative_selfTransport_iff`, `autConjSelfTransport`,
  `autConjSelfMulEquiv`, `isUntwist_yauTwist_of_involutive`,
  `not_isMultiplicative_selfTransport_nonMultTwoDimComplex`,
  `not_isHomDialgebraHom_unprimed_conj_projScaleAutComplex`.

## Source correspondence

- `main.tex` (Section 2, lines 191–457):
  - Definitions 2.1–2.3 (`\label{dia}`, `\label{eq4}`–`\label{eq8}`, lines 192–229):
    `HomDialgebra`, `HomDialgebra.IsMultiplicative`, `IsSubdialgebra`, `IsIdeal`,
    `HomDialgebraHom`, `HomDialgebraEquiv`, `isIdeal_ker`, `isSubdialgebra_range`,
    `HomDialgebra.IsStrictBarUnit`, `existsUnique_dialgebra_of_isStrictBarUnit`,
    `HomDialgebra.IsHomBarUnit`.
  - Definition 2.4 & Example 2.5 (lines 231–250): `Dialgebra.HomDendriformAlgebra`,
    `IsLiteralLine237HomDendriform`, `homDendriform_exampleTwoDim`,
    `homDendriform_exampleThreeDim`, `not_isLiteralLine237HomDendriform_exampleThreeDim`.
  - Definition 2.6, Example 2.7, Propositions 2.8–2.9 (lines 251–303):
    `Dialgebra.HomZinbielAlgebra`, `homZinbiel_tableOnePrec`, `homZinbiel_tableTwoPrec`,
    `homZinbiel_tableThreePrec`, `homZinbiel_repairedTwoDim`,
    `Dialgebra.HomZinbielAlgebra.equivSymmetricHomDendriform`,
    `equivMultiplicativeSymmetricHomDendriform`, `homZinbiel_toCommHomDialgebra`,
    `isMultiplicative_homZinbiel_toCommHomDialgebra`.
  - Definition 2.10, Example 2.11, Proposition 2.12 (`\label{eq01}`,
    lines 305–347): `Dialgebra.LeftHomDipterousAlgebra`, `Dialgebra.RightHomDipterousAlgebra`,
    `leftHomDipterous_exampleThreeDimOne`, `leftHomDipterous_exampleThreeDimTwo`,
    `rightHomDipterous_exampleThreeDimOne`, `rightHomDipterous_exampleThreeDimTwo`,
    `leftDipterous_yauTwist_homDipterous`, `rightDipterous_yauTwist_homDipterous`.
  - Definition 2.13, Proposition 2.14, Proposition 2.15 (lines 349–456):
    `HomDialgebra.IsUntwist`, `existsUnique_untwist_iff`, `untwistOfDialgebraPair`, `invUntwist`,
    `yauTwist_invUntwist`, `selfTransport`, `selfTransportEquiv`,
    `isMultiplicative_selfTransport_iff`, `autConjSelfMulEquiv`,
    `isUntwist_yauTwist_of_involutive`,
    `not_isMultiplicative_selfTransport_nonMultTwoDimComplex`,
    `not_isHomDialgebraHom_unprimed_conj_projScaleAutComplex`.

## Formalization notes

- **Definition 2.4 (line 237)**: Prints $(x \prec y + x \succ y) \prec \alpha(z)$ instead of
  $(x \prec y + x \succ y) \succ \alpha(z)$ (see line 278); the 3D example on line 249 satisfies
  `Dialgebra.HomDendriformAlgebra` while refuting `IsLiteralLine237HomDendriform`.
- **Example 2.7 (lines 262–264)**: None of the three 2D tables satisfies `Dialgebra.IsHomZinbiel`
  over $\mathbb{C}$, and (2)–(3) fail multiplicativity; `homZinbiel_repairedTwoDim` gives a
  nonzero multiplicative 2D Hom-Zinbiel algebra with $\alpha(e_2) = e_1 + e_2$ and
  $e_2 \circ e_2 = e_1$.
- **Propositions 2.14–2.15 (lines 399, 431)**: Multiplicativity of `selfTransport` holds iff the
  source is multiplicative (`not_isMultiplicative_selfTransport_nonMultTwoDimComplex`); line 431
  omits primes on $\dashv, \vdash$ (`not_isHomDialgebraHom_unprimed_conj_projScaleAutComplex`,
  restored on line 455).
-/

public section

namespace Papers.arxiv_2305_04041

open Dialgebra

private def singleBilinear {K : Type*} [CommSemiring K] {n : ℕ} (i : Fin n)
    (B : (Fin n → K) → (Fin n → K) → K)
    (h₁ : ∀ x₁ x₂ y, B (x₁ + x₂) y = B x₁ y + B x₂ y) (h₂ : ∀ c x y, B (c • x) y = c * B x y)
    (h₃ : ∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂) (h₄ : ∀ c x y, B x (c • y) = c * B x y) :
    (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K) :=
  LinearMap.mk₂ K (fun x y ↦ Pi.single i (B x y)) (fun x₁ x₂ y ↦ by rw [h₁, Pi.single_add])
    (fun c x y ↦ by rw [h₂, ← smul_eq_mul, Pi.single_smul])
    (fun x y₁ y₂ ↦ by rw [h₃, Pi.single_add])
    (fun c x y ↦ by rw [h₄, ← smul_eq_mul, Pi.single_smul])

@[local simp] private theorem singleBilinear_apply {K : Type*} [CommSemiring K] {n : ℕ}
    (i : Fin n) (B : (Fin n → K) → (Fin n → K) → K)
    (h₁ : ∀ x₁ x₂ y, B (x₁ + x₂) y = B x₁ y + B x₂ y) (h₂ : ∀ c x y, B (c • x) y = c * B x y)
    (h₃ : ∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂) (h₄ : ∀ c x y, B x (c • y) = c * B x y)
    (x y : Fin n → K) : singleBilinear i B h₁ h₂ h₃ h₄ x y = Pi.single i (B x y) := by rfl

private def coordProjSingle {K : Type*} [CommSemiring K] {n : ℕ} (i j : Fin n) :
    (Fin n → K) →ₗ[K] (Fin n → K) :=
  ⟨⟨fun x ↦ Pi.single i (x j), fun _ _ ↦ by simp only [Pi.add_apply, Pi.single_add]⟩,
    fun _ _ ↦ by simp only [Pi.smul_apply, Pi.single_smul, RingHom.id_apply]⟩

@[local simp] private theorem coordProjSingle_apply {K : Type*} [CommSemiring K] {n : ℕ}
    (i j : Fin n) (x : Fin n → K) :
    (coordProjSingle i j : (Fin n → K) →ₗ[K] (Fin n → K)) x = Pi.single i (x j) := by rfl

/-! ### 1. Subdialgebras, ideals, morphisms, and strict bar-units (Definitions 2.1–2.3) -/

section DialgebraStructure
variable {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
  [AddCommMonoid B] [Module R B]

/-- An $R$-submodule $S \subseteq A$ is a Hom-subdialgebra of $H$ if $S$ is invariant under
$\alpha$ and closed under $\dashv$ and $\vdash$. -/
def IsSubdialgebra (H : HomDialgebra R A) (S : Submodule R A) : Prop :=
  (∀ ⦃x : A⦄, x ∈ S → H.homMap x ∈ S) ∧
    (∀ ⦃x y : A⦄, x ∈ S → y ∈ S → H.leftMul x y ∈ S) ∧
    ∀ ⦃x y : A⦄, x ∈ S → y ∈ S → H.rightMul x y ∈ S

theorem isSubdialgebra_def (H : HomDialgebra R A) (S : Submodule R A) :
    IsSubdialgebra H S = ((∀ ⦃x : A⦄, x ∈ S → H.homMap x ∈ S) ∧
      (∀ ⦃x y : A⦄, x ∈ S → y ∈ S → H.leftMul x y ∈ S) ∧
      ∀ ⦃x y : A⦄, x ∈ S → y ∈ S → H.rightMul x y ∈ S) := by rfl

@[simp, grind =] theorem isSubdialgebra_iff {H : HomDialgebra R A} {S : Submodule R A} :
    IsSubdialgebra H S ↔ (∀ ⦃x : A⦄, x ∈ S → H.homMap x ∈ S) ∧
      (∀ ⦃x y : A⦄, x ∈ S → y ∈ S → H.leftMul x y ∈ S) ∧
      ∀ ⦃x y : A⦄, x ∈ S → y ∈ S → H.rightMul x y ∈ S := by rfl

/-- The zero submodule `⊥` is a Hom-subdialgebra of `H`. -/
theorem isSubdialgebra_bot (H : HomDialgebra R A) : IsSubdialgebra H ⊥ :=
  ⟨fun x hx ↦ by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero],
    fun x _ hx _ ↦ by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero, LinearMap.zero_apply],
    fun x _ hx _ ↦ by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero, LinearMap.zero_apply]⟩

/-- The full submodule `⊤` is a Hom-subdialgebra of `H`. -/
theorem isSubdialgebra_top (H : HomDialgebra R A) : IsSubdialgebra H ⊤ :=
  ⟨fun _ _ ↦ Submodule.mem_top, fun _ _ _ _ ↦ Submodule.mem_top, fun _ _ _ _ ↦ Submodule.mem_top⟩

/-- An $R$-submodule $I \subseteq A$ is a two-sided Hom-dialgebra ideal of $H$ if $I$ is invariant
under $\alpha$ and absorbs arbitrary elements of $A$ on both sides under $\dashv$ and $\vdash$. -/
def IsIdeal (H : HomDialgebra R A) (I : Submodule R A) : Prop :=
  (∀ ⦃x : A⦄, x ∈ I → H.homMap x ∈ I) ∧ (∀ ⦃x : A⦄ (y : A), x ∈ I → H.leftMul x y ∈ I) ∧
    (∀ (x : A) ⦃y : A⦄, y ∈ I → H.leftMul x y ∈ I) ∧
    (∀ ⦃x : A⦄ (y : A), x ∈ I → H.rightMul x y ∈ I) ∧
    ∀ (x : A) ⦃y : A⦄, y ∈ I → H.rightMul x y ∈ I

theorem isIdeal_def (H : HomDialgebra R A) (I : Submodule R A) :
    IsIdeal H I = ((∀ ⦃x : A⦄, x ∈ I → H.homMap x ∈ I) ∧
      (∀ ⦃x : A⦄ (y : A), x ∈ I → H.leftMul x y ∈ I) ∧
      (∀ (x : A) ⦃y : A⦄, y ∈ I → H.leftMul x y ∈ I) ∧
      (∀ ⦃x : A⦄ (y : A), x ∈ I → H.rightMul x y ∈ I) ∧
      ∀ (x : A) ⦃y : A⦄, y ∈ I → H.rightMul x y ∈ I) := by rfl

@[simp, grind =] theorem isIdeal_iff {H : HomDialgebra R A} {I : Submodule R A} :
    IsIdeal H I ↔ (∀ ⦃x : A⦄, x ∈ I → H.homMap x ∈ I) ∧
      (∀ ⦃x : A⦄ (y : A), x ∈ I → H.leftMul x y ∈ I) ∧
      (∀ (x : A) ⦃y : A⦄, y ∈ I → H.leftMul x y ∈ I) ∧
      (∀ ⦃x : A⦄ (y : A), x ∈ I → H.rightMul x y ∈ I) ∧
      ∀ (x : A) ⦃y : A⦄, y ∈ I → H.rightMul x y ∈ I := by rfl

/-- Every Hom-dialgebra ideal is in particular a Hom-subdialgebra. -/
theorem IsIdeal.isSubdialgebra {H : HomDialgebra R A} {I : Submodule R A} (hI : IsIdeal H I) :
    IsSubdialgebra H I :=
  ⟨hI.1, fun _ y hx _ ↦ hI.2.1 y hx, fun _ y hx _ ↦ hI.2.2.2.1 y hx⟩

/-- The zero submodule `⊥` is a two-sided Hom-dialgebra ideal of `H`. -/
theorem isIdeal_bot (H : HomDialgebra R A) : IsIdeal H ⊥ :=
  ⟨fun x hx ↦ by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero],
    fun x _ hx ↦ by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero, LinearMap.zero_apply],
    fun _ y hy ↦ by rw [Submodule.mem_bot] at hy ⊢; rw [hy, map_zero],
    fun x _ hx ↦ by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero, LinearMap.zero_apply],
    fun _ y hy ↦ by rw [Submodule.mem_bot] at hy ⊢; rw [hy, map_zero]⟩

/-- The full submodule `⊤` is a two-sided Hom-dialgebra ideal of `H`. -/
theorem isIdeal_top (H : HomDialgebra R A) : IsIdeal H ⊤ :=
  ⟨fun _ _ ↦ Submodule.mem_top, fun _ _ _ ↦ Submodule.mem_top, fun _ _ _ ↦ Submodule.mem_top,
    fun _ _ _ ↦ Submodule.mem_top, fun _ _ _ ↦ Submodule.mem_top⟩

/-- The kernel `LinearMap.ker f.toLinearMap` of a Hom-dialgebra homomorphism $f : H_1 \to H_2$ is
a two-sided Hom-dialgebra ideal of $H_1$. -/
theorem isIdeal_ker {H₁ : HomDialgebra R A} {H₂ : HomDialgebra R B} (f : HomDialgebraHom H₁ H₂) :
    IsIdeal H₁ (LinearMap.ker f.toLinearMap) :=
  ⟨fun x hx ↦ by
      rw [LinearMap.mem_ker, HomDialgebraHom.coe_toLinearMap] at hx ⊢
      rw [f.map_homMap, hx, map_zero],
    fun x y hx ↦ by
      rw [LinearMap.mem_ker, HomDialgebraHom.coe_toLinearMap] at hx ⊢
      simp [f.map_leftMul, hx],
    fun x y hy ↦ by
      rw [LinearMap.mem_ker, HomDialgebraHom.coe_toLinearMap] at hy ⊢
      simp [f.map_leftMul, hy],
    fun x y hx ↦ by
      rw [LinearMap.mem_ker, HomDialgebraHom.coe_toLinearMap] at hx ⊢
      simp [f.map_rightMul, hx],
    fun x y hy ↦ by
      rw [LinearMap.mem_ker, HomDialgebraHom.coe_toLinearMap] at hy ⊢
      simp [f.map_rightMul, hy]⟩

/-- The image `LinearMap.range f.toLinearMap` of a Hom-dialgebra homomorphism $f : H_1 \to H_2$ is
a Hom-subdialgebra of $H_2$. -/
theorem isSubdialgebra_range {H₁ : HomDialgebra R A} {H₂ : HomDialgebra R B}
    (f : HomDialgebraHom H₁ H₂) : IsSubdialgebra H₂ (LinearMap.range f.toLinearMap) :=
  ⟨by rintro _ ⟨x, rfl⟩; exact ⟨H₁.homMap x, f.map_homMap x⟩,
    by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨H₁.leftMul x y, f.map_leftMul x y⟩,
    by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨H₁.rightMul x y, f.map_rightMul x y⟩⟩

/-- If $H$ admits a strict bar-unit $e$, then $\alpha = \mathrm{id}_A$. -/
theorem homMap_eq_id_of_isStrictBarUnit {H : HomDialgebra R A} {e : A}
    (he : H.IsStrictBarUnit e) : H.homMap = LinearMap.id :=
  LinearMap.ext fun x ↦ (he x).2.2

/-- Every Hom-dialgebra admitting a strict bar-unit is multiplicative. -/
theorem isMultiplicative_of_isStrictBarUnit {H : HomDialgebra R A} {e : A}
    (he : H.IsStrictBarUnit e) : H.IsMultiplicative := by
  rw [HomDialgebra.isMultiplicative_iff, homMap_eq_id_of_isStrictBarUnit he]
  exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Extracts the underlying associative dialgebra from $H$ equipped with a strict bar-unit $e$. -/
def toDialgebraOfStrictBarUnit {H : HomDialgebra R A} {e : A} (he : H.IsStrictBarUnit e) :
    Dialgebra R A :=
  have hα := homMap_eq_id_of_isStrictBarUnit he
  ⟨H.leftMul, H.rightMul, fun x y z ↦ by simpa [hα] using H.left_left_homAssoc x y z,
    fun x y z ↦ by simpa [hα] using H.left_right_homAssoc x y z,
    fun x y z ↦ by simpa [hα] using H.right_left_homAssoc x y z,
    fun x y z ↦ by simpa [hα] using H.left_right_right_homAssoc x y z,
    fun x y z ↦ by simpa [hα] using H.right_right_homAssoc x y z⟩

@[simp, grind =] theorem toDialgebraOfStrictBarUnit_leftMul {H : HomDialgebra R A} {e : A}
    (he : H.IsStrictBarUnit e) : (toDialgebraOfStrictBarUnit he).leftMul = H.leftMul := by rfl

@[simp, grind =] theorem toDialgebraOfStrictBarUnit_rightMul {H : HomDialgebra R A} {e : A}
    (he : H.IsStrictBarUnit e) : (toDialgebraOfStrictBarUnit he).rightMul = H.rightMul := by rfl

/-- The strict bar-unit $e$ of $H$ is a Loday bar-unit of `toDialgebraOfStrictBarUnit he`. -/
theorem isBarUnit_toDialgebraOfStrictBarUnit {H : HomDialgebra R A} {e : A}
    (he : H.IsStrictBarUnit e) : (toDialgebraOfStrictBarUnit he).IsBarUnit e :=
  fun x ↦ ⟨(he x).1, (he x).2.1⟩

@[simp, grind =] theorem toHomDialgebra_toDialgebraOfStrictBarUnit {H : HomDialgebra R A} {e : A}
    (he : H.IsStrictBarUnit e) : (toDialgebraOfStrictBarUnit he).toHomDialgebra = H :=
  HomDialgebra.ext rfl rfl (homMap_eq_id_of_isStrictBarUnit he).symm

/-- If $H$ admits a strict bar-unit $e$, then $H = D.\mathrm{toHomDialgebra}$ for a unique
associative dialgebra $D$ on $A$ having $e$ as a bar-unit. -/
theorem existsUnique_dialgebra_of_isStrictBarUnit {H : HomDialgebra R A} {e : A}
    (he : H.IsStrictBarUnit e) :
    ∃! D : Dialgebra R A, D.toHomDialgebra = H ∧ D.IsBarUnit e :=
  ⟨toDialgebraOfStrictBarUnit he,
    ⟨toHomDialgebra_toDialgebraOfStrictBarUnit he, isBarUnit_toDialgebraOfStrictBarUnit he⟩,
    by rintro D ⟨rfl, _⟩; ext x y <;> rfl⟩

end DialgebraStructure

/-! ### 2. Hom-dendriform algebras and 2D/3D basis examples (Definition 2.4 & Example 2.5) -/

section HomDendriformExamples
variable {K A : Type*} [CommSemiring K] [AddCommMonoid A] [Module K A]

/-- Predicate encoding the literal printed three-equation Hom-dendriform system with
$(x \prec y + x \succ y) \prec \alpha(z)$ in the second identity. -/
def IsLiteralLine237HomDendriform (prec succ : A →ₗ[K] A →ₗ[K] A) (homMap : A →ₗ[K] A) : Prop :=
  (∀ x y z : A, prec (prec x y) (homMap z) = prec (homMap x) (prec y z + succ y z)) ∧
    (∀ x y z : A, succ (homMap x) (succ y z) = prec (prec x y + succ x y) (homMap z)) ∧
    ∀ x y z : A, prec (succ x y) (homMap z) = succ (homMap x) (prec y z)

theorem isLiteralLine237HomDendriform_def (prec succ : A →ₗ[K] A →ₗ[K] A) (homMap : A →ₗ[K] A) :
    IsLiteralLine237HomDendriform prec succ homMap =
      ((∀ x y z : A, prec (prec x y) (homMap z) = prec (homMap x) (prec y z + succ y z)) ∧
        (∀ x y z : A, succ (homMap x) (succ y z) = prec (prec x y + succ x y) (homMap z)) ∧
        ∀ x y z : A, prec (succ x y) (homMap z) = succ (homMap x) (prec y z)) := by rfl

@[simp, grind =] theorem isLiteralLine237HomDendriform_iff {prec succ : A →ₗ[K] A →ₗ[K] A}
    {homMap : A →ₗ[K] A} :
    IsLiteralLine237HomDendriform prec succ homMap ↔
      (∀ x y z : A, prec (prec x y) (homMap z) = prec (homMap x) (prec y z + succ y z)) ∧
        (∀ x y z : A, succ (homMap x) (succ y z) = prec (prec x y + succ x y) (homMap z)) ∧
        ∀ x y z : A, prec (succ x y) (homMap z) = succ (homMap x) (prec y z) := by rfl

end HomDendriformExamples

section TwoAndThreeDimHomDendriformExamples
variable (K : Type*) [CommSemiring K]

/-- Concrete 2D Hom-dendriform algebra on `Fin 2 → K`: $e_2 \prec e_1 = e_2 \prec e_2 =
e_1 \succ e_2 = e_2 \succ e_1 = e_2 \succ e_2 = e_1$ and $\alpha(e_2) = e_1$ (zero elsewhere). -/
def homDendriform_exampleTwoDim : HomDendriformAlgebra K (Fin 2 → K) :=
  ⟨singleBilinear 0 (fun x y ↦ x 1 * (y 0 + y 1)) (fun _ _ _ ↦ by simp [add_mul])
      (fun _ _ _ ↦ by simp [mul_assoc]) (fun _ _ _ ↦ by simp [mul_add, add_add_add_comm])
      (fun _ _ _ ↦ by simp [mul_add, mul_left_comm]),
    singleBilinear 0 (fun x y ↦ x 0 * y 1 + x 1 * (y 0 + y 1))
      (fun _ _ _ ↦ by simp [add_mul, add_add_add_comm]) (fun _ _ _ ↦ by simp [mul_add, mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add, add_add_add_comm])
      (fun _ _ _ ↦ by simp [mul_add, mul_left_comm]),
    coordProjSingle 0 1, fun x y z ↦ by ext i; fin_cases i <;> simp,
    fun x y z ↦ by ext i; fin_cases i <;> simp, fun x y z ↦ by ext i; fin_cases i <;> simp⟩

@[simp, grind =] theorem homDendriform_exampleTwoDim_prec_apply (x y : Fin 2 → K) :
    (homDendriform_exampleTwoDim K).prec x y = Pi.single 0 (x 1 * (y 0 + y 1)) := by rfl

@[simp, grind =] theorem homDendriform_exampleTwoDim_succ_apply (x y : Fin 2 → K) :
    (homDendriform_exampleTwoDim K).succ x y = Pi.single 0 (x 0 * y 1 + x 1 * (y 0 + y 1)) := by
  rfl

@[simp, grind =] theorem homDendriform_exampleTwoDim_homMap_apply (x : Fin 2 → K) :
    (homDendriform_exampleTwoDim K).homMap x = Pi.single 0 (x 1) := by rfl

/-- Basis evaluation formulas for `homDendriform_exampleTwoDim K`. -/
theorem homDendriform_exampleTwoDim_basis_relations :
    let e₁ : Fin 2 → K := Pi.single 0 1; let e₂ : Fin 2 → K := Pi.single 1 1
    (homDendriform_exampleTwoDim K).prec e₁ e₁ = 0 ∧
      (homDendriform_exampleTwoDim K).prec e₁ e₂ = 0 ∧
      (homDendriform_exampleTwoDim K).prec e₂ e₁ = e₁ ∧
      (homDendriform_exampleTwoDim K).prec e₂ e₂ = e₁ ∧
      (homDendriform_exampleTwoDim K).succ e₁ e₁ = 0 ∧
      (homDendriform_exampleTwoDim K).succ e₁ e₂ = e₁ ∧
      (homDendriform_exampleTwoDim K).succ e₂ e₁ = e₁ ∧
      (homDendriform_exampleTwoDim K).succ e₂ e₂ = e₁ ∧
      (homDendriform_exampleTwoDim K).homMap e₁ = 0 ∧
      (homDendriform_exampleTwoDim K).homMap e₂ = e₁ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> simp)

/-- `homDendriform_exampleTwoDim K` is multiplicative. -/
theorem isMultiplicative_homDendriform_exampleTwoDim :
    (homDendriform_exampleTwoDim K).IsMultiplicative := by
  rw [HomDendriformAlgebra.isMultiplicative_iff]
  exact ⟨fun x y ↦ by ext i; fin_cases i <;> simp, fun x y ↦ by ext i; fin_cases i <;> simp⟩

/-- Complex specialization of the 2D Hom-dendriform algebra on `Fin 2 → ℂ`. -/
abbrev homDendriform_exampleTwoDimComplex : HomDendriformAlgebra ℂ (Fin 2 → ℂ) :=
  homDendriform_exampleTwoDim ℂ

/-- Twisting linear map $\alpha(e_1) = e_1$, $\alpha(e_2) = \alpha(e_3) = 0$ on `Fin 3 → K`. -/
def projZeroThreeHomMap : (Fin 3 → K) →ₗ[K] (Fin 3 → K) := coordProjSingle 0 0

@[simp, grind =] theorem projZeroThreeHomMap_apply (x : Fin 3 → K) :
    projZeroThreeHomMap K x = Pi.single 0 (x 0) := by rfl

/-- Concrete 3D Hom-dendriform algebra on `Fin 3 → K`: $e_1 \prec e_1 = e_1$,
$e_3 \prec e_2 = e_3 \prec e_3 = e_2 \succ e_3 = e_3 \succ e_3 = e_3$, $\alpha(e_1) = e_1$. -/
def homDendriform_exampleThreeDim : HomDendriformAlgebra K (Fin 3 → K) :=
  ⟨singleBilinear 0 (fun x y ↦ x 0 * y 0) (fun _ _ _ ↦ by simp [add_mul])
      (fun _ _ _ ↦ by simp [mul_assoc]) (fun _ _ _ ↦ by simp [mul_add])
      (fun _ _ _ ↦ by simp [mul_left_comm]) +
    singleBilinear 2 (fun x y ↦ x 2 * (y 1 + y 2)) (fun _ _ _ ↦ by simp [add_mul])
      (fun _ _ _ ↦ by simp [mul_assoc]) (fun _ _ _ ↦ by simp [mul_add, add_add_add_comm])
      (fun _ _ _ ↦ by simp [mul_add, mul_left_comm]),
    singleBilinear 2 (fun x y ↦ (x 1 + x 2) * y 2)
      (fun _ _ _ ↦ by simp [add_mul, add_add_add_comm])
      (fun _ _ _ ↦ by simp [add_mul, mul_add, mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm]),
    projZeroThreeHomMap K, fun x y z ↦ by ext i; fin_cases i <;> simp [mul_assoc],
    fun x y z ↦ by ext i; fin_cases i <;> simp, fun x y z ↦ by ext i; fin_cases i <;> simp⟩

@[simp, grind =] theorem homDendriform_exampleThreeDim_prec_apply (x y : Fin 3 → K) :
    (homDendriform_exampleThreeDim K).prec x y =
      Pi.single 0 (x 0 * y 0) + Pi.single 2 (x 2 * (y 1 + y 2)) := by rfl

@[simp, grind =] theorem homDendriform_exampleThreeDim_succ_apply (x y : Fin 3 → K) :
    (homDendriform_exampleThreeDim K).succ x y = Pi.single 2 ((x 1 + x 2) * y 2) := by rfl

@[simp, grind =] theorem homDendriform_exampleThreeDim_homMap_apply (x : Fin 3 → K) :
    (homDendriform_exampleThreeDim K).homMap x = Pi.single 0 (x 0) := by rfl

/-- Basis evaluation formulas for `homDendriform_exampleThreeDim K`. -/
theorem homDendriform_exampleThreeDim_basis_relations :
    let e₁ : Fin 3 → K := Pi.single 0 1; let e₂ : Fin 3 → K := Pi.single 1 1
    let e₃ : Fin 3 → K := Pi.single 2 1
    (homDendriform_exampleThreeDim K).prec e₁ e₁ = e₁ ∧
      (homDendriform_exampleThreeDim K).prec e₃ e₂ = e₃ ∧
      (homDendriform_exampleThreeDim K).prec e₃ e₃ = e₃ ∧
      (homDendriform_exampleThreeDim K).succ e₂ e₃ = e₃ ∧
      (homDendriform_exampleThreeDim K).succ e₃ e₃ = e₃ ∧
      (homDendriform_exampleThreeDim K).homMap e₁ = e₁ ∧
      (homDendriform_exampleThreeDim K).homMap e₂ = 0 ∧
      (homDendriform_exampleThreeDim K).homMap e₃ = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> simp)

/-- `homDendriform_exampleThreeDim K` is multiplicative. -/
theorem isMultiplicative_homDendriform_exampleThreeDim :
    (homDendriform_exampleThreeDim K).IsMultiplicative := by
  rw [HomDendriformAlgebra.isMultiplicative_iff]
  exact ⟨fun x y ↦ by ext i; fin_cases i <;> simp, fun x y ↦ by ext i; fin_cases i <;> simp⟩

/-- Complex specialization of the 3D Hom-dendriform algebra on `Fin 3 → ℂ`. -/
abbrev homDendriform_exampleThreeDimComplex : HomDendriformAlgebra ℂ (Fin 3 → ℂ) :=
  homDendriform_exampleThreeDim ℂ

/-- Over any nontrivial commutative semiring $K$, `homDendriform_exampleThreeDim K` refutes
`IsLiteralLine237HomDendriform` at $(e_1, e_1, e_1)$ ($0 \neq e_1$). -/
theorem not_isLiteralLine237HomDendriform_exampleThreeDim [Nontrivial K] :
    ¬ IsLiteralLine237HomDendriform (homDendriform_exampleThreeDim K).prec
        (homDendriform_exampleThreeDim K).succ (homDendriform_exampleThreeDim K).homMap := by
  intro h; have h1 := congr_fun (h.2.1 (Pi.single 0 1) (Pi.single 0 1) (Pi.single 0 1)) 0
  simp only [homDendriform_exampleThreeDim_prec_apply, homDendriform_exampleThreeDim_succ_apply,
    homDendriform_exampleThreeDim_homMap_apply, Pi.add_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0), add_zero, mul_zero, mul_one] at h1
  exact zero_ne_one h1

/-- Over $\mathbb{C}$, `homDendriform_exampleThreeDimComplex` refutes
`IsLiteralLine237HomDendriform`. -/
theorem not_isLiteralLine237HomDendriform_exampleThreeDimComplex :
    ¬ IsLiteralLine237HomDendriform homDendriform_exampleThreeDimComplex.prec
        homDendriform_exampleThreeDimComplex.succ homDendriform_exampleThreeDimComplex.homMap :=
  not_isLiteralLine237HomDendriform_exampleThreeDim ℂ

end TwoAndThreeDimHomDendriformExamples

/-! ### 3. Hom-Zinbiel algebras, 2D basis tables, and Hom-dendriform/Hom-dialgebra bridges
(Definition 2.6, Example 2.7, Propositions 2.8–2.9) -/

section HomZinbielTwoDimBasisTables
variable (K : Type*)

/-- First printed 2D basis multiplication on `Fin 2 → K`: $e_1 \circ e_2 = e_2 \circ e_2 = e_1$. -/
def homZinbiel_tableOnePrec [CommSemiring K] :
    (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
  singleBilinear 0 (fun x y ↦ (x 0 + x 1) * y 1)
    (fun _ _ _ ↦ by simp [add_mul, add_add_add_comm])
    (fun _ _ _ ↦ by simp [add_mul, mul_add, mul_assoc])
    (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm])

@[simp, grind =] theorem homZinbiel_tableOnePrec_apply [CommSemiring K] (x y : Fin 2 → K) :
    homZinbiel_tableOnePrec K x y = Pi.single 0 ((x 0 + x 1) * y 1) := by rfl

/-- Twisting linear map $\alpha(e_1) = e_1$, $\alpha(e_2) = e_2$ for the first 2D basis table. -/
abbrev homZinbiel_tableOneHomMap [CommSemiring K] : (Fin 2 → K) →ₗ[K] (Fin 2 → K) := LinearMap.id

/-- The first 2D basis table `(homZinbiel_tableOnePrec K, homZinbiel_tableOneHomMap K)` is
multiplicative. -/
theorem isMultiplicative_homZinbiel_tableOne [CommSemiring K] :
    ∀ x y : Fin 2 → K, homZinbiel_tableOneHomMap K (homZinbiel_tableOnePrec K x y) =
      homZinbiel_tableOnePrec K (homZinbiel_tableOneHomMap K x)
        (homZinbiel_tableOneHomMap K y) := fun _ _ ↦ rfl

/-- Over any nontrivial commutative semiring $K$, the first 2D basis table refutes `IsHomZinbiel`
at $(e_1, e_2, e_2)$ ($(e_1 \circ e_2) \circ e_2 = e_1 \neq 0$). -/
theorem not_isHomZinbiel_tableOne_of_nontrivial [CommSemiring K] [Nontrivial K] :
    ¬ IsHomZinbiel (homZinbiel_tableOnePrec K) (homZinbiel_tableOneHomMap K) := by
  intro h
  have h1 := congr_fun (isHomZinbiel_iff.mp h (Pi.single 0 1) (Pi.single 1 1) (Pi.single 1 1)) 0
  simp only [homZinbiel_tableOnePrec_apply, LinearMap.id_apply, Pi.add_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add, mul_zero, mul_one] at h1
  exact one_ne_zero h1

/-- Over $\mathbb{C}$, the first 2D basis table refutes `IsHomZinbiel`. -/
theorem not_isHomZinbiel_tableOne :
    ¬ IsHomZinbiel (homZinbiel_tableOnePrec ℂ) (homZinbiel_tableOneHomMap ℂ) :=
  not_isHomZinbiel_tableOne_of_nontrivial ℂ

/-- Unipotent Jordan block $\alpha(e_1) = e_1$, $\alpha(e_2) = e_1 + e_2$ on `Fin 2 → K`. -/
def jordanTwoHomMap [CommSemiring K] : (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
  LinearMap.id + coordProjSingle 0 1

@[simp, grind =] theorem jordanTwoHomMap_apply [CommSemiring K] (x : Fin 2 → K) :
    jordanTwoHomMap K x = x + Pi.single 0 (x 1) := by rfl

/-- Second printed 2D basis multiplication on `Fin 2 → K`:
$e_1 \circ e_1 = e_2 \circ e_2 = e_1$. -/
def homZinbiel_tableTwoPrec [CommSemiring K] :
    (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
  singleBilinear 0 (fun x y ↦ x 0 * y 0 + x 1 * y 1)
    (fun _ _ _ ↦ by simp [add_mul, add_add_add_comm]) (fun _ _ _ ↦ by simp [mul_add, mul_assoc])
    (fun _ _ _ ↦ by simp [mul_add, add_add_add_comm]) (fun _ _ _ ↦ by simp [mul_add, mul_left_comm])

@[simp, grind =] theorem homZinbiel_tableTwoPrec_apply [CommSemiring K] (x y : Fin 2 → K) :
    homZinbiel_tableTwoPrec K x y = Pi.single 0 (x 0 * y 0 + x 1 * y 1) := by rfl

/-- Over any characteristic-zero commutative ring $K$, the second 2D basis table refutes
`IsHomZinbiel` at $(e_1, e_1, e_1)$ ($e_1 \neq 2 e_1$). -/
theorem not_isHomZinbiel_tableTwo_of_charZero [CommRing K] [CharZero K] :
    ¬ IsHomZinbiel (homZinbiel_tableTwoPrec K) (jordanTwoHomMap K) := by
  intro h
  have h1 := congr_fun (isHomZinbiel_iff.mp h (Pi.single 0 1) (Pi.single 0 1) (Pi.single 0 1)) 0
  simp only [homZinbiel_tableTwoPrec_apply, jordanTwoHomMap_apply, Pi.add_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, mul_zero, mul_one] at h1
  norm_num at h1

/-- Over $\mathbb{C}$, the second 2D basis table refutes `IsHomZinbiel`. -/
theorem not_isHomZinbiel_tableTwo :
    ¬ IsHomZinbiel (homZinbiel_tableTwoPrec ℂ) (jordanTwoHomMap ℂ) :=
  not_isHomZinbiel_tableTwo_of_charZero ℂ

/-- Over any characteristic-zero commutative ring $K$, the second 2D basis table fails
multiplicativity at $(e_2, e_2)$ ($\alpha(e_2 \circ e_2) = e_1 \neq 2 e_1$). -/
theorem not_isMultiplicative_homZinbiel_tableTwo_of_charZero [CommRing K] [CharZero K] :
    ¬ ∀ x y : Fin 2 → K, jordanTwoHomMap K (homZinbiel_tableTwoPrec K x y) =
        homZinbiel_tableTwoPrec K (jordanTwoHomMap K x) (jordanTwoHomMap K y) := by
  intro h; have h1 := congr_fun (h (Pi.single 1 1) (Pi.single 1 1)) 0
  simp only [homZinbiel_tableTwoPrec_apply, jordanTwoHomMap_apply, Pi.add_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add, add_zero, mul_zero, mul_one] at h1
  norm_num at h1

/-- Over $\mathbb{C}$, the second 2D basis table fails multiplicativity. -/
theorem not_isMultiplicative_homZinbiel_tableTwo :
    ¬ ∀ x y : Fin 2 → ℂ, jordanTwoHomMap ℂ (homZinbiel_tableTwoPrec ℂ x y) =
        homZinbiel_tableTwoPrec ℂ (jordanTwoHomMap ℂ x) (jordanTwoHomMap ℂ y) :=
  not_isMultiplicative_homZinbiel_tableTwo_of_charZero ℂ

/-- Third printed 2D basis multiplication on `Fin 2 → K`: $e_1 \circ e_1 = e_2$,
$e_2 \circ e_1 = -e_2$. -/
def homZinbiel_tableThreePrec [CommRing K] :
    (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
  singleBilinear 1 (fun x y ↦ (x 0 - x 1) * y 0)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

@[simp, grind =] theorem homZinbiel_tableThreePrec_apply [CommRing K] (x y : Fin 2 → K) :
    homZinbiel_tableThreePrec K x y = Pi.single 1 ((x 0 - x 1) * y 0) := by rfl

/-- Over any nontrivial commutative ring $K$, the third 2D basis table refutes `IsHomZinbiel`
at $(e_1, e_1, e_1)$ ($(e_1 \circ e_1) \circ \alpha(e_1) = -e_2 \neq 0$). -/
theorem not_isHomZinbiel_tableThree_of_nontrivial [CommRing K] [Nontrivial K] :
    ¬ IsHomZinbiel (homZinbiel_tableThreePrec K) (jordanTwoHomMap K) := by
  intro h
  have h1 := congr_fun (isHomZinbiel_iff.mp h (Pi.single 0 1) (Pi.single 0 1) (Pi.single 0 1)) 1
  simp only [homZinbiel_tableThreePrec_apply, jordanTwoHomMap_apply, Pi.add_apply,
    Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_sub, sub_zero, add_zero, mul_zero,
    mul_one] at h1
  exact one_ne_zero (neg_eq_zero.mp h1)

/-- Over $\mathbb{C}$, the third 2D basis table refutes `IsHomZinbiel`. -/
theorem not_isHomZinbiel_tableThree :
    ¬ IsHomZinbiel (homZinbiel_tableThreePrec ℂ) (jordanTwoHomMap ℂ) :=
  not_isHomZinbiel_tableThree_of_nontrivial ℂ

/-- Over any nontrivial commutative ring $K$, the third 2D basis table fails multiplicativity at
$(e_1, e_1)$ ($\alpha(e_1 \circ e_1) = e_1 + e_2 \neq e_2$). -/
theorem not_isMultiplicative_homZinbiel_tableThree_of_nontrivial [CommRing K] [Nontrivial K] :
    ¬ ∀ x y : Fin 2 → K, jordanTwoHomMap K (homZinbiel_tableThreePrec K x y) =
        homZinbiel_tableThreePrec K (jordanTwoHomMap K x) (jordanTwoHomMap K y) := by
  intro h; have h1 := congr_fun (h (Pi.single 0 1) (Pi.single 0 1)) 0
  simp only [homZinbiel_tableThreePrec_apply, jordanTwoHomMap_apply, Pi.add_apply,
    Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero, zero_add, add_zero, mul_one] at h1
  exact one_ne_zero h1

/-- Over $\mathbb{C}$, the third 2D basis table fails multiplicativity. -/
theorem not_isMultiplicative_homZinbiel_tableThree :
    ¬ ∀ x y : Fin 2 → ℂ, jordanTwoHomMap ℂ (homZinbiel_tableThreePrec ℂ x y) =
        homZinbiel_tableThreePrec ℂ (jordanTwoHomMap ℂ x) (jordanTwoHomMap ℂ y) :=
  not_isMultiplicative_homZinbiel_tableThree_of_nontrivial ℂ

/-- Repaired 2D multiplicative Hom-Zinbiel algebra on `Fin 2 → K` with $\alpha(e_1) = e_1$,
$\alpha(e_2) = e_1 + e_2$ and $e_2 \circ e_2 = e_1$ (zero elsewhere). -/
def homZinbiel_repairedTwoDim [CommSemiring K] : HomZinbielAlgebra K (Fin 2 → K) :=
  ⟨singleBilinear 0 (fun x y ↦ x 1 * y 1)
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm]),
    jordanTwoHomMap K, fun x y z ↦ by ext i; fin_cases i <;> simp⟩

@[simp, grind =] theorem homZinbiel_repairedTwoDim_prec_apply [CommSemiring K] (x y : Fin 2 → K) :
    (homZinbiel_repairedTwoDim K).prec x y = Pi.single 0 (x 1 * y 1) := by rfl

@[simp, grind =] theorem homZinbiel_repairedTwoDim_homMap_apply [CommSemiring K] (x : Fin 2 → K) :
    (homZinbiel_repairedTwoDim K).homMap x = x + Pi.single 0 (x 1) := by rfl

/-- `homZinbiel_repairedTwoDim K` is multiplicative for every commutative semiring $K$. -/
theorem isMultiplicative_homZinbiel_repairedTwoDim [CommSemiring K] :
    (homZinbiel_repairedTwoDim K).IsMultiplicative := by
  rw [HomZinbielAlgebra.isMultiplicative_iff]
  intro x y; ext i; fin_cases i <;> simp

/-- Over a nontrivial commutative semiring $K$, `homZinbiel_repairedTwoDim K` has nonzero
multiplication. -/
theorem homZinbiel_repairedTwoDim_prec_ne_zero [CommSemiring K] [Nontrivial K] :
    (homZinbiel_repairedTwoDim K).prec ≠ 0 := by
  intro h
  have h1 := congr_fun (DFunLike.congr_fun (DFunLike.congr_fun h (Pi.single 1 1)) (Pi.single 1 1)) 0
  simp only [homZinbiel_repairedTwoDim_prec_apply, Pi.single_eq_same, mul_one,
    LinearMap.zero_apply, Pi.zero_apply] at h1
  exact one_ne_zero h1

/-- Complex specialization of the repaired 2D multiplicative Hom-Zinbiel algebra on
`Fin 2 → ℂ`. -/
abbrev homZinbiel_repairedTwoDimComplex : HomZinbielAlgebra ℂ (Fin 2 → ℂ) :=
  homZinbiel_repairedTwoDim ℂ

/-- On `Fin 2 → ℂ`, `homZinbiel_repairedTwoDimComplex` is nonzero, multiplicative, and satisfies
$e_2 \circ e_2 = e_1$, $\alpha(e_1) = e_1$, and $\alpha(e_2) = e_1 + e_2$. -/
theorem homZinbiel_repairedTwoDimComplex_properties :
    let e₁ : Fin 2 → ℂ := Pi.single 0 1; let e₂ : Fin 2 → ℂ := Pi.single 1 1
    homZinbiel_repairedTwoDimComplex.prec ≠ 0 ∧ homZinbiel_repairedTwoDimComplex.IsMultiplicative ∧
      homZinbiel_repairedTwoDimComplex.prec e₂ e₂ = e₁ ∧
      homZinbiel_repairedTwoDimComplex.homMap e₁ = e₁ ∧
      homZinbiel_repairedTwoDimComplex.homMap e₂ = e₁ + e₂ := by
  refine ⟨homZinbiel_repairedTwoDim_prec_ne_zero ℂ, isMultiplicative_homZinbiel_repairedTwoDim ℂ,
    ?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> simp)

end HomZinbielTwoDimBasisTables

section HomZinbielSymmetrizedDialgebra
variable {K A : Type*} [CommSemiring K] [AddCommMonoid A] [Module K A]

/-- A Hom-Zinbiel algebra $Z$ is multiplicative iff `Z.toHomDendriformAlgebra` is
multiplicative. -/
theorem isMultiplicative_toHomDendriformAlgebra_iff (Z : HomZinbielAlgebra K A) :
    Z.toHomDendriformAlgebra.IsMultiplicative ↔ Z.IsMultiplicative := by
  rw [HomDendriformAlgebra.isMultiplicative_iff, HomZinbielAlgebra.isMultiplicative_iff]
  simp only [HomZinbielAlgebra.toHomDendriformAlgebra_homMap,
    HomZinbielAlgebra.toHomDendriformAlgebra_prec_apply,
    HomZinbielAlgebra.toHomDendriformAlgebra_succ_apply]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun x y ↦ h y x⟩⟩

/-- For a symmetric Hom-dendriform algebra $D$, `hD.toHomZinbielAlgebra` is multiplicative iff $D$
is multiplicative. -/
theorem isMultiplicative_toHomZinbielAlgebra_iff {D : HomDendriformAlgebra K A}
    (hD : D.IsSymmetric) : hD.toHomZinbielAlgebra.IsMultiplicative ↔ D.IsMultiplicative := by
  rw [HomZinbielAlgebra.isMultiplicative_iff, HomDendriformAlgebra.isMultiplicative_iff]
  simp only [HomDendriformAlgebra.IsSymmetric.toHomZinbielAlgebra_homMap,
    HomDendriformAlgebra.IsSymmetric.toHomZinbielAlgebra_prec]
  have hsym := HomDendriformAlgebra.isSymmetric_iff.mp hD
  exact ⟨fun h ↦ ⟨h, fun x y ↦ by rw [← hsym y x, ← hsym (D.homMap y) (D.homMap x)]; exact h y x⟩,
    fun h ↦ h.1⟩

/-- Canonical bijection between multiplicative Hom-Zinbiel algebras and multiplicative symmetric
Hom-dendriform algebras on $A$ via $x \prec y = x \circ y$, $x \succ y = y \circ x$. -/
def equivMultiplicativeSymmetricHomDendriform :
    { Z : HomZinbielAlgebra K A // Z.IsMultiplicative } ≃
      { D : HomDendriformAlgebra K A // D.IsSymmetric ∧ D.IsMultiplicative } :=
  ⟨fun Z ↦ ⟨Z.1.toHomDendriformAlgebra, Z.1.isSymmetric_toHomDendriformAlgebra,
      (isMultiplicative_toHomDendriformAlgebra_iff Z.1).mpr Z.2⟩,
    fun D ↦ ⟨D.2.1.toHomZinbielAlgebra,
      (isMultiplicative_toHomZinbielAlgebra_iff D.2.1).mpr D.2.2⟩,
    fun Z ↦ Subtype.ext Z.1.toHomZinbielAlgebra_toHomDendriformAlgebra,
    fun D ↦ Subtype.ext D.2.1.toHomDendriformAlgebra_toHomZinbielAlgebra⟩

@[simp, grind =] theorem equivMultiplicativeSymmetricHomDendriform_apply_coe
    (Z : { Z : HomZinbielAlgebra K A // Z.IsMultiplicative }) :
    (equivMultiplicativeSymmetricHomDendriform Z).1 = Z.1.toHomDendriformAlgebra := by rfl

@[simp, grind =] theorem equivMultiplicativeSymmetricHomDendriform_symm_apply_coe
    (D : { D : HomDendriformAlgebra K A // D.IsSymmetric ∧ D.IsMultiplicative }) :
    (equivMultiplicativeSymmetricHomDendriform.symm D).1 = D.2.1.toHomZinbielAlgebra := by rfl

/-- Commutative Hom-associative dialgebra induced by the symmetrized product
$x \cdot y = x \circ y + y \circ x$ (`Z.totalMul`) of a Hom-Zinbiel algebra $Z$. -/
def homZinbiel_toCommHomDialgebra (Z : HomZinbielAlgebra K A) : HomDialgebra K A :=
  ⟨Z.totalMul, Z.totalMul, Z.homMap, Z.totalMul_homAssoc, Z.totalMul_homAssoc, Z.totalMul_homAssoc,
    Z.totalMul_homAssoc, Z.totalMul_homAssoc⟩

theorem homZinbiel_toCommHomDialgebra_def (Z : HomZinbielAlgebra K A) :
    homZinbiel_toCommHomDialgebra Z = ⟨Z.totalMul, Z.totalMul, Z.homMap, Z.totalMul_homAssoc,
      Z.totalMul_homAssoc, Z.totalMul_homAssoc, Z.totalMul_homAssoc, Z.totalMul_homAssoc⟩ := by rfl

@[simp, grind =] theorem homZinbiel_toCommHomDialgebra_leftMul (Z : HomZinbielAlgebra K A) :
    (homZinbiel_toCommHomDialgebra Z).leftMul = Z.totalMul := by rfl

@[simp, grind =] theorem homZinbiel_toCommHomDialgebra_rightMul (Z : HomZinbielAlgebra K A) :
    (homZinbiel_toCommHomDialgebra Z).rightMul = Z.totalMul := by rfl

@[simp, grind =] theorem homZinbiel_toCommHomDialgebra_homMap (Z : HomZinbielAlgebra K A) :
    (homZinbiel_toCommHomDialgebra Z).homMap = Z.homMap := by rfl

/-- Both products of `homZinbiel_toCommHomDialgebra Z` coincide and are commutative. -/
theorem homZinbiel_toCommHomDialgebra_comm (Z : HomZinbielAlgebra K A) (x y : A) :
    (homZinbiel_toCommHomDialgebra Z).leftMul x y =
        (homZinbiel_toCommHomDialgebra Z).leftMul y x ∧
      (homZinbiel_toCommHomDialgebra Z).rightMul x y =
        (homZinbiel_toCommHomDialgebra Z).leftMul x y :=
  ⟨Z.totalMul_comm x y, rfl⟩

/-- Multiplicativity of $Z$ implies multiplicativity of `homZinbiel_toCommHomDialgebra Z`. -/
theorem isMultiplicative_homZinbiel_toCommHomDialgebra {Z : HomZinbielAlgebra K A}
    (hZ : Z.IsMultiplicative) : (homZinbiel_toCommHomDialgebra Z).IsMultiplicative := by
  have hm := HomZinbielAlgebra.isMultiplicative_iff.mp hZ
  rw [HomDialgebra.isMultiplicative_iff]
  have htot (x y : A) : Z.homMap (Z.totalMul x y) = Z.totalMul (Z.homMap x) (Z.homMap y) := by
    simp only [HomZinbielAlgebra.totalMul_apply, map_add, hm x y, hm y x]
  exact ⟨htot, htot⟩

end HomZinbielSymmetrizedDialgebra

/-! ### 4. Hom-dipterous algebras, 3D basis examples, and Yau twisting
(Definition 2.10, Example 2.11, Proposition 2.12) -/

section HomDipterousOps
variable (K : Type*) [CommSemiring K]

/-- Associative product $*$ of the first 3D Hom-dipterous example on `Fin 3 → K`:
$e_1 * e_2 = e_3 * e_2 = e_3 * e_3 = e_3$ (zero elsewhere). -/
def dipterousThreeDimMulOne : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  singleBilinear 2 (fun x y ↦ x 0 * y 1 + x 2 * (y 1 + y 2))
    (fun _ _ _ ↦ by simp [add_mul, add_add_add_comm]) (fun _ _ _ ↦ by simp [mul_add, mul_assoc])
    (fun _ _ _ ↦ by simp [mul_add, add_add_add_comm]) (fun _ _ _ ↦ by simp [mul_add, mul_left_comm])

@[simp, grind =] theorem dipterousThreeDimMulOne_apply (x y : Fin 3 → K) :
    dipterousThreeDimMulOne K x y = Pi.single 2 (x 0 * y 1 + x 2 * (y 1 + y 2)) := by rfl

/-- Associative product $*$ of the second 3D Hom-dipterous example on `Fin 3 → K`:
$e_1 * e_1 = e_1$, $e_1 * e_2 = e_3 * e_2 = e_3 * e_3 = e_3$ (zero elsewhere). -/
def dipterousThreeDimMulTwo : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  singleBilinear 0 (fun x y ↦ x 0 * y 0) (fun _ _ _ ↦ by simp [add_mul])
    (fun _ _ _ ↦ by simp [mul_assoc]) (fun _ _ _ ↦ by simp [mul_add])
    (fun _ _ _ ↦ by simp [mul_left_comm]) + dipterousThreeDimMulOne K

@[simp, grind =] theorem dipterousThreeDimMulTwo_apply (x y : Fin 3 → K) :
    dipterousThreeDimMulTwo K x y =
      Pi.single 0 (x 0 * y 0) + Pi.single 2 (x 0 * y 1 + x 2 * (y 1 + y 2)) := by rfl

/-- Shared dipterous operation $\prec$ of the 3D Hom-dipterous examples on `Fin 3 → K`:
$e_1 \prec e_2 = e_2 \prec e_3 = e_3$ (zero elsewhere). -/
def dipterousThreeDimPrec : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  singleBilinear 2 (fun x y ↦ x 0 * y 1 + x 1 * y 2)
    (fun _ _ _ ↦ by simp [add_mul, add_add_add_comm]) (fun _ _ _ ↦ by simp [mul_add, mul_assoc])
    (fun _ _ _ ↦ by simp [mul_add, add_add_add_comm]) (fun _ _ _ ↦ by simp [mul_add, mul_left_comm])

@[simp, grind =] theorem dipterousThreeDimPrec_apply (x y : Fin 3 → K) :
    dipterousThreeDimPrec K x y = Pi.single 2 (x 0 * y 1 + x 1 * y 2) := by rfl

/-- First 3-dimensional left Hom-dipterous algebra on `Fin 3 → K` (taking $\succ := \prec$). -/
def leftHomDipterous_exampleThreeDimOne : LeftHomDipterousAlgebra K (Fin 3 → K) :=
  ⟨dipterousThreeDimMulOne K, dipterousThreeDimPrec K, projZeroThreeHomMap K,
    fun x y z ↦ by ext i; fin_cases i <;> simp, fun x y z ↦ by ext i; fin_cases i <;> simp⟩

@[simp, grind =] theorem leftHomDipterous_exampleThreeDimOne_mul_apply (x y : Fin 3 → K) :
    (leftHomDipterous_exampleThreeDimOne K).mul x y =
      Pi.single 2 (x 0 * y 1 + x 2 * (y 1 + y 2)) := by rfl

@[simp, grind =] theorem leftHomDipterous_exampleThreeDimOne_succ_apply (x y : Fin 3 → K) :
    (leftHomDipterous_exampleThreeDimOne K).succ x y =
      Pi.single 2 (x 0 * y 1 + x 1 * y 2) := by rfl

@[simp, grind =] theorem leftHomDipterous_exampleThreeDimOne_homMap_apply (x : Fin 3 → K) :
    (leftHomDipterous_exampleThreeDimOne K).homMap x = Pi.single 0 (x 0) := by rfl

/-- `leftHomDipterous_exampleThreeDimOne K` is multiplicative. -/
theorem isMultiplicative_leftHomDipterous_exampleThreeDimOne :
    (leftHomDipterous_exampleThreeDimOne K).IsMultiplicative := by
  rw [LeftHomDipterousAlgebra.isMultiplicative_iff]
  exact ⟨fun x y ↦ by ext i; fin_cases i <;> simp, fun x y ↦ by ext i; fin_cases i <;> simp⟩

/-- Second 3-dimensional left Hom-dipterous algebra on `Fin 3 → K` (taking $\succ := \prec$). -/
def leftHomDipterous_exampleThreeDimTwo : LeftHomDipterousAlgebra K (Fin 3 → K) :=
  ⟨dipterousThreeDimMulTwo K, dipterousThreeDimPrec K, projZeroThreeHomMap K,
    fun x y z ↦ by ext i; fin_cases i <;> simp,
    fun x y z ↦ by ext i; fin_cases i <;> simp [mul_assoc]⟩

@[simp, grind =] theorem leftHomDipterous_exampleThreeDimTwo_mul_apply (x y : Fin 3 → K) :
    (leftHomDipterous_exampleThreeDimTwo K).mul x y =
      Pi.single 0 (x 0 * y 0) + Pi.single 2 (x 0 * y 1 + x 2 * (y 1 + y 2)) := by rfl

@[simp, grind =] theorem leftHomDipterous_exampleThreeDimTwo_succ_apply (x y : Fin 3 → K) :
    (leftHomDipterous_exampleThreeDimTwo K).succ x y =
      Pi.single 2 (x 0 * y 1 + x 1 * y 2) := by rfl

@[simp, grind =] theorem leftHomDipterous_exampleThreeDimTwo_homMap_apply (x : Fin 3 → K) :
    (leftHomDipterous_exampleThreeDimTwo K).homMap x = Pi.single 0 (x 0) := by rfl

/-- `leftHomDipterous_exampleThreeDimTwo K` is multiplicative. -/
theorem isMultiplicative_leftHomDipterous_exampleThreeDimTwo :
    (leftHomDipterous_exampleThreeDimTwo K).IsMultiplicative := by
  rw [LeftHomDipterousAlgebra.isMultiplicative_iff]
  exact ⟨fun x y ↦ by ext i; fin_cases i <;> simp, fun x y ↦ by ext i; fin_cases i <;> simp⟩

/-- Over any nontrivial commutative semiring $K$, `leftHomDipterous_exampleThreeDimOne K` and
`leftHomDipterous_exampleThreeDimTwo K` are distinct ($e_1 * e_1 = 0$ vs. $e_1 * e_1 = e_1$). -/
theorem leftHomDipterous_exampleThreeDimOne_ne_Two [Nontrivial K] :
    leftHomDipterous_exampleThreeDimOne K ≠ leftHomDipterous_exampleThreeDimTwo K := by
  intro h
  have hmul : (leftHomDipterous_exampleThreeDimOne K).mul (Pi.single 0 1) (Pi.single 0 1) 0 =
      (leftHomDipterous_exampleThreeDimTwo K).mul (Pi.single 0 1) (Pi.single 0 1) 0 := by rw [h]
  simp only [leftHomDipterous_exampleThreeDimOne_mul_apply,
    leftHomDipterous_exampleThreeDimTwo_mul_apply, Pi.add_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2), mul_one, add_zero] at hmul
  exact zero_ne_one hmul

/-- Complex specialization of the first 3D left Hom-dipterous algebra on `Fin 3 → ℂ`. -/
abbrev leftHomDipterous_exampleThreeDimOneComplex : LeftHomDipterousAlgebra ℂ (Fin 3 → ℂ) :=
  leftHomDipterous_exampleThreeDimOne ℂ

/-- Complex specialization of the second 3D left Hom-dipterous algebra on `Fin 3 → ℂ`. -/
abbrev leftHomDipterous_exampleThreeDimTwoComplex : LeftHomDipterousAlgebra ℂ (Fin 3 → ℂ) :=
  leftHomDipterous_exampleThreeDimTwo ℂ

/-- First 3-dimensional right Hom-dipterous algebra on `Fin 3 → K`. -/
def rightHomDipterous_exampleThreeDimOne : RightHomDipterousAlgebra K (Fin 3 → K) :=
  ⟨dipterousThreeDimPrec K, dipterousThreeDimMulOne K, projZeroThreeHomMap K,
    fun x y z ↦ by ext i; fin_cases i <;> simp, fun x y z ↦ by ext i; fin_cases i <;> simp⟩

@[simp, grind =] theorem rightHomDipterous_exampleThreeDimOne_prec_apply (x y : Fin 3 → K) :
    (rightHomDipterous_exampleThreeDimOne K).prec x y =
      Pi.single 2 (x 0 * y 1 + x 1 * y 2) := by rfl

@[simp, grind =] theorem rightHomDipterous_exampleThreeDimOne_mul_apply (x y : Fin 3 → K) :
    (rightHomDipterous_exampleThreeDimOne K).mul x y =
      Pi.single 2 (x 0 * y 1 + x 2 * (y 1 + y 2)) := by rfl

@[simp, grind =] theorem rightHomDipterous_exampleThreeDimOne_homMap_apply (x : Fin 3 → K) :
    (rightHomDipterous_exampleThreeDimOne K).homMap x = Pi.single 0 (x 0) := by rfl

/-- `rightHomDipterous_exampleThreeDimOne K` is multiplicative. -/
theorem isMultiplicative_rightHomDipterous_exampleThreeDimOne :
    (rightHomDipterous_exampleThreeDimOne K).IsMultiplicative := by
  rw [RightHomDipterousAlgebra.isMultiplicative_iff]
  exact ⟨fun x y ↦ by ext i; fin_cases i <;> simp, fun x y ↦ by ext i; fin_cases i <;> simp⟩

/-- Second 3-dimensional right Hom-dipterous algebra on `Fin 3 → K`. -/
def rightHomDipterous_exampleThreeDimTwo : RightHomDipterousAlgebra K (Fin 3 → K) :=
  ⟨dipterousThreeDimPrec K, dipterousThreeDimMulTwo K, projZeroThreeHomMap K,
    fun x y z ↦ by ext i; fin_cases i <;> simp,
    fun x y z ↦ by ext i; fin_cases i <;> simp [mul_assoc]⟩

@[simp, grind =] theorem rightHomDipterous_exampleThreeDimTwo_prec_apply (x y : Fin 3 → K) :
    (rightHomDipterous_exampleThreeDimTwo K).prec x y =
      Pi.single 2 (x 0 * y 1 + x 1 * y 2) := by rfl

@[simp, grind =] theorem rightHomDipterous_exampleThreeDimTwo_mul_apply (x y : Fin 3 → K) :
    (rightHomDipterous_exampleThreeDimTwo K).mul x y =
      Pi.single 0 (x 0 * y 0) + Pi.single 2 (x 0 * y 1 + x 2 * (y 1 + y 2)) := by rfl

@[simp, grind =] theorem rightHomDipterous_exampleThreeDimTwo_homMap_apply (x : Fin 3 → K) :
    (rightHomDipterous_exampleThreeDimTwo K).homMap x = Pi.single 0 (x 0) := by rfl

/-- `rightHomDipterous_exampleThreeDimTwo K` is multiplicative. -/
theorem isMultiplicative_rightHomDipterous_exampleThreeDimTwo :
    (rightHomDipterous_exampleThreeDimTwo K).IsMultiplicative := by
  rw [RightHomDipterousAlgebra.isMultiplicative_iff]
  exact ⟨fun x y ↦ by ext i; fin_cases i <;> simp, fun x y ↦ by ext i; fin_cases i <;> simp⟩

/-- Over any nontrivial commutative semiring $K$, `rightHomDipterous_exampleThreeDimOne K` and
`rightHomDipterous_exampleThreeDimTwo K` are distinct. -/
theorem rightHomDipterous_exampleThreeDimOne_ne_Two [Nontrivial K] :
    rightHomDipterous_exampleThreeDimOne K ≠ rightHomDipterous_exampleThreeDimTwo K := by
  intro h
  have hmul : (rightHomDipterous_exampleThreeDimOne K).mul (Pi.single 0 1) (Pi.single 0 1) 0 =
      (rightHomDipterous_exampleThreeDimTwo K).mul (Pi.single 0 1) (Pi.single 0 1) 0 := by rw [h]
  simp only [rightHomDipterous_exampleThreeDimOne_mul_apply,
    rightHomDipterous_exampleThreeDimTwo_mul_apply, Pi.add_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2), mul_one, add_zero] at hmul
  exact zero_ne_one hmul

/-- Complex specialization of the first 3D right Hom-dipterous algebra on `Fin 3 → ℂ`. -/
abbrev rightHomDipterous_exampleThreeDimOneComplex : RightHomDipterousAlgebra ℂ (Fin 3 → ℂ) :=
  rightHomDipterous_exampleThreeDimOne ℂ

/-- Complex specialization of the second 3D right Hom-dipterous algebra on `Fin 3 → ℂ`. -/
abbrev rightHomDipterous_exampleThreeDimTwoComplex : RightHomDipterousAlgebra ℂ (Fin 3 → ℂ) :=
  rightHomDipterous_exampleThreeDimTwo ℂ

end HomDipterousOps

section HomDipterousYauTwist
variable {K A : Type*} [CommSemiring K] [AddCommMonoid A] [Module K A]

/-- Twisting a left dipterous algebra $(A, *, \succ)$ by a left dipterous endomorphism $\alpha$
produces a multiplicative left Hom-dipterous algebra with $*_\alpha = \alpha \circ *$ and
$\succ_\alpha = \alpha \circ \succ$. -/
theorem leftDipterous_yauTwist_homDipterous (D : LeftDipterousAlgebra K A) (α : A →ₗ[K] A)
    (hα : IsLeftDipterousHom D D α) :
    IsLeftHomDipterous (D.yauTwist α hα).mul (D.yauTwist α hα).succ α ∧
      (D.yauTwist α hα).IsMultiplicative :=
  ⟨by simpa only [D.yauTwist_homMap α hα] using (D.yauTwist α hα).isLeftHomDipterous,
    D.isMultiplicative_yauTwist α hα⟩

/-- Twisting a right dipterous algebra $(A, \prec, *)$ by a right dipterous endomorphism $\alpha$
produces a multiplicative right Hom-dipterous algebra with $\prec_\alpha = \alpha \circ \prec$ and
$*_\alpha = \alpha \circ *$. -/
theorem rightDipterous_yauTwist_homDipterous (D : RightDipterousAlgebra K A) (α : A →ₗ[K] A)
    (hα : IsRightDipterousHom D D α) :
    IsRightHomDipterous (D.yauTwist α hα).prec (D.yauTwist α hα).mul α ∧
      (D.yauTwist α hα).IsMultiplicative :=
  ⟨by simpa only [D.yauTwist_homMap α hα] using (D.yauTwist α hα).isRightHomDipterous,
    D.isMultiplicative_yauTwist α hα⟩

end HomDipterousYauTwist

/-! ### 5. Untwisting, base-change structure transport, and automorphism conjugation
(Definition 2.13, Propositions 2.14–2.15) -/

section UntwistAndSelfTransport
variable {K A : Type*} [CommSemiring K] [AddCommMonoid A] [Module K A]

/-- Left bilinear operation $x \dashv_\alpha y = \alpha(x \dashv y)$. -/
def homMapCompLeftMul (H : HomDialgebra K A) : A →ₗ[K] A →ₗ[K] A := H.leftMul.compr₂ H.homMap

@[simp, grind =] theorem homMapCompLeftMul_apply (H : HomDialgebra K A) (x y : A) :
    homMapCompLeftMul H x y = H.homMap (H.leftMul x y) := by rfl

/-- Right bilinear operation $x \vdash_\alpha y = \alpha(x \vdash y)$. -/
def homMapCompRightMul (H : HomDialgebra K A) : A →ₗ[K] A →ₗ[K] A := H.rightMul.compr₂ H.homMap

@[simp, grind =] theorem homMapCompRightMul_apply (H : HomDialgebra K A) (x y : A) :
    homMapCompRightMul H x y = H.homMap (H.rightMul x y) := by rfl

/-- A Hom-dialgebra $H$ admits an untwist $D$ (unique when it exists) if and only if
$(\alpha \circ \dashv, \alpha \circ \vdash)$ satisfies Loday's associative dialgebra axioms. -/
theorem existsUnique_untwist_iff (H : HomDialgebra K A) :
    (∃! D : Dialgebra K A, H.IsUntwist D) ↔
      IsDialgebraPair (homMapCompLeftMul H) (homMapCompRightMul H) := by
  refine ⟨?_, fun hP ↦ ⟨⟨homMapCompLeftMul H, homMapCompRightMul H, hP.1, hP.2.1, hP.2.2.1,
    hP.2.2.2.1, hP.2.2.2.2⟩, ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
    fun D ⟨hL, hR⟩ ↦ Dialgebra.ext (LinearMap.ext₂ hL) (LinearMap.ext₂ hR)⟩⟩
  rintro ⟨D, hD, _⟩
  have hL : D.leftMul = homMapCompLeftMul H := LinearMap.ext₂ hD.1
  have hR : D.rightMul = homMapCompRightMul H := LinearMap.ext₂ hD.2
  rw [← hL, ← hR]; exact D.isDialgebraPair

/-- If $H$ is multiplicative and $\alpha$ is involutive, then $(\alpha \circ \dashv,
\alpha \circ \vdash)$ forms an associative dialgebra pair. -/
theorem isDialgebraPair_homMap_comp_of_involutive {H : HomDialgebra K A}
    (hMult : H.IsMultiplicative) (hInv : Function.Involutive H.homMap) :
    IsDialgebraPair (homMapCompLeftMul H) (homMapCompRightMul H) := by
  rcases hMult with ⟨mL, mR⟩
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩ <;>
    simp only [homMapCompLeftMul_apply, homMapCompRightMul_apply]
  · rw [mL, hInv, ← hInv z, H.left_left_homAssoc, hInv, mL, hInv]
  · rw [mL, hInv, ← hInv z, H.left_right_homAssoc, hInv, mL, hInv]
  · rw [mL, hInv, ← hInv z, H.right_left_homAssoc, hInv, mR, hInv]
  · rw [mR, hInv, ← hInv z, H.left_right_right_homAssoc, hInv, mR, hInv]
  · rw [mR, hInv, ← hInv z, H.right_right_homAssoc, hInv, mR, hInv]

/-- Canonical untwist associative dialgebra $(A, \alpha \circ \dashv, \alpha \circ \vdash)$ when
`IsDialgebraPair (homMapCompLeftMul H) (homMapCompRightMul H)` holds. -/
def untwistOfDialgebraPair (H : HomDialgebra K A)
    (hPair : IsDialgebraPair (homMapCompLeftMul H) (homMapCompRightMul H)) : Dialgebra K A :=
  ⟨homMapCompLeftMul H, homMapCompRightMul H, hPair.1, hPair.2.1, hPair.2.2.1, hPair.2.2.2.1,
    hPair.2.2.2.2⟩

@[simp, grind =] theorem untwistOfDialgebraPair_leftMul_apply (H : HomDialgebra K A)
    (hPair : IsDialgebraPair (homMapCompLeftMul H) (homMapCompRightMul H)) (x y : A) :
    (untwistOfDialgebraPair H hPair).leftMul x y = H.homMap (H.leftMul x y) := by rfl

@[simp, grind =] theorem untwistOfDialgebraPair_rightMul_apply (H : HomDialgebra K A)
    (hPair : IsDialgebraPair (homMapCompLeftMul H) (homMapCompRightMul H)) (x y : A) :
    (untwistOfDialgebraPair H hPair).rightMul x y = H.homMap (H.rightMul x y) := by rfl

/-- `untwistOfDialgebraPair H hPair` satisfies `H.IsUntwist`. -/
theorem isUntwist_untwistOfDialgebraPair (H : HomDialgebra K A)
    (hPair : IsDialgebraPair (homMapCompLeftMul H) (homMapCompRightMul H)) :
    H.IsUntwist (untwistOfDialgebraPair H hPair) := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

private theorem inv_comp_assoc_of_homAssoc {m₁ m₂ m₃ m₄ : A →ₗ[K] A →ₗ[K] A} (α : A ≃ₗ[K] A)
    (hm₁ : ∀ u v : A, α (m₁ u v) = m₁ (α u) (α v))
    (hm₃ : ∀ u v : A, α (m₃ u v) = m₃ (α u) (α v))
    (hAssoc : ∀ u v w : A, m₁ (m₂ u v) (α w) = m₃ (α u) (m₄ v w)) (x y z : A) :
    α.symm (m₁ (α.symm (m₂ x y)) z) = α.symm (m₃ x (α.symm (m₄ y z))) := by
  apply α.injective; rw [α.apply_symm_apply, α.apply_symm_apply]
  apply α.injective; rw [hm₁, hm₃, α.apply_symm_apply, α.apply_symm_apply]; exact hAssoc x y z

/-- Inverse-untwisted associative dialgebra $(A, \alpha^{-1} \circ \dashv,
\alpha^{-1} \circ \vdash)$ recovered from a multiplicative Hom-dialgebra $H$ with invertible
twisting map $\alpha : A \simeq_K A$. -/
def invUntwist (H : HomDialgebra K A) (hMult : H.IsMultiplicative) (α : A ≃ₗ[K] A)
    (hα : H.homMap = α.toLinearMap) : Dialgebra K A :=
  have hmL (u v : A) : α (H.leftMul u v) = H.leftMul (α u) (α v) := by simpa [hα] using hMult.1 u v
  have hmR (u v : A) : α (H.rightMul u v) = H.rightMul (α u) (α v) := by
    simpa [hα] using hMult.2 u v
  ⟨H.leftMul.compr₂ α.symm.toLinearMap, H.rightMul.compr₂ α.symm.toLinearMap,
    inv_comp_assoc_of_homAssoc α hmL hmL fun u v w ↦ by simpa [hα] using H.left_left_homAssoc u v w,
    inv_comp_assoc_of_homAssoc α hmL hmL fun u v w ↦ by
      simpa [hα] using H.left_right_homAssoc u v w,
    inv_comp_assoc_of_homAssoc α hmL hmR fun u v w ↦ by
      simpa [hα] using H.right_left_homAssoc u v w,
    inv_comp_assoc_of_homAssoc α hmR hmR fun u v w ↦ by
      simpa [hα] using H.left_right_right_homAssoc u v w,
    inv_comp_assoc_of_homAssoc α hmR hmR fun u v w ↦ by
      simpa [hα] using H.right_right_homAssoc u v w⟩

@[simp, grind =] theorem invUntwist_leftMul_apply (H : HomDialgebra K A)
    (hMult : H.IsMultiplicative) (α : A ≃ₗ[K] A) (hα : H.homMap = α.toLinearMap) (x y : A) :
    (invUntwist H hMult α hα).leftMul x y = α.symm (H.leftMul x y) := by rfl

@[simp, grind =] theorem invUntwist_rightMul_apply (H : HomDialgebra K A)
    (hMult : H.IsMultiplicative) (α : A ≃ₗ[K] A) (hα : H.homMap = α.toLinearMap) (x y : A) :
    (invUntwist H hMult α hα).rightMul x y = α.symm (H.rightMul x y) := by rfl

/-- The linear equivalence $\alpha$ is a dialgebra endomorphism of `invUntwist H hMult α hα`, and
its Yau twist recovers $H$. -/
theorem yauTwist_invUntwist (H : HomDialgebra K A) (hMult : H.IsMultiplicative) (α : A ≃ₗ[K] A)
    (hα : H.homMap = α.toLinearMap) :
    ∃ hEnd : IsDialgebraHom (invUntwist H hMult α hα) (invUntwist H hMult α hα) α.toLinearMap,
      (invUntwist H hMult α hα).yauTwist α.toLinearMap hEnd = H := by
  have hmL (x y : A) : α (H.leftMul x y) = H.leftMul (α x) (α y) := by simpa [hα] using hMult.1 x y
  have hmR (x y : A) : α (H.rightMul x y) = H.rightMul (α x) (α y) := by
    simpa [hα] using hMult.2 x y
  exact ⟨⟨fun x y ↦ by simp [← hmL], fun x y ↦ by simp [← hmR]⟩, HomDialgebra.ext
    (LinearMap.ext₂ fun x y ↦ α.apply_symm_apply _)
    (LinearMap.ext₂ fun x y ↦ α.apply_symm_apply _) hα.symm⟩

/-- Base-change transport on $A$ along an invertible linear self-map $\Phi : A \simeq_K A$. -/
abbrev selfTransport (H : HomDialgebra K A) (Φ : A ≃ₗ[K] A) : HomDialgebra K A := H.transport Φ

/-- Explicit Hom-dialgebra isomorphism $\Phi : H \simeq \mathrm{selfTransport}\ H\ \Phi$. -/
abbrev selfTransportEquiv (H : HomDialgebra K A) (Φ : A ≃ₗ[K] A) :
    HomDialgebraEquiv H (selfTransport H Φ) := H.transportEquiv Φ

/-- Exact multiplicativity equivalence for base-change transport along $\Phi : A \simeq_K A$. -/
theorem isMultiplicative_selfTransport_iff (H : HomDialgebra K A) (Φ : A ≃ₗ[K] A) :
    (selfTransport H Φ).IsMultiplicative ↔ H.IsMultiplicative := H.isMultiplicative_transport_iff Φ

/-- Conjugation $\psi \mapsto \Phi \circ \psi \circ \Phi^{-1}$ sends every automorphism
$\psi \in \mathrm{Aut}(H)$ to an automorphism of `selfTransport H Φ`. -/
abbrev autConjSelfTransport (H : HomDialgebra K A) (Φ : A ≃ₗ[K] A) (ψ : HomDialgebra.Aut H) :
    HomDialgebra.Aut (selfTransport H Φ) := ψ.conjTransport Φ

/-- Group isomorphism $\mathrm{Aut}(H) \simeq^* \mathrm{Aut}(\mathrm{selfTransport}\ H\ \Phi)$
given by $\psi \mapsto \Phi \circ \psi \circ \Phi^{-1}$. -/
abbrev autConjSelfMulEquiv (H : HomDialgebra K A) (Φ : A ≃ₗ[K] A) :
    HomDialgebra.Aut H ≃* HomDialgebra.Aut (selfTransport H Φ) := H.autConjMulEquiv Φ

/-- If $\alpha$ is an involutive dialgebra endomorphism of $D$, then $D$ is the untwist of
`D.yauTwist α hα`. -/
theorem isUntwist_yauTwist_of_involutive (D : Dialgebra K A) (α : A →ₗ[K] A)
    (hα : IsDialgebraHom D D α) (hInv : Function.Involutive α) :
    (D.yauTwist α hα).IsUntwist D :=
  ⟨fun x y ↦ (hInv (D.leftMul x y)).symm, fun x y ↦ (hInv (D.rightMul x y)).symm⟩

end UntwistAndSelfTransport

section TransportCounterexamples

/-- Non-multiplicative 2D Hom-dialgebra on `Fin 2 → ℂ`: $e_1 \dashv e_1 = e_2$, $\alpha(e_1) = e_1$
(all other basis products and $\alpha(e_2)$ zero). -/
def nonMultTwoDimComplex : HomDialgebra ℂ (Fin 2 → ℂ) :=
  ⟨singleBilinear 1 (fun x y ↦ x 0 * y 0) (fun _ _ _ ↦ by simp [add_mul])
      (fun _ _ _ ↦ by simp [mul_assoc]) (fun _ _ _ ↦ by simp [mul_add])
      (fun _ _ _ ↦ by simp [mul_left_comm]),
    0, coordProjSingle 0 0,
    fun x y z ↦ by ext i; fin_cases i <;> simp,
    fun x y z ↦ by ext i; fin_cases i <;> simp,
    fun x y z ↦ by ext i; fin_cases i <;> simp,
    fun x y z ↦ by ext i; fin_cases i <;> simp,
    fun x y z ↦ by ext i; fin_cases i <;> simp⟩

@[simp, grind =] theorem nonMultTwoDimComplex_leftMul_apply (x y : Fin 2 → ℂ) :
    nonMultTwoDimComplex.leftMul x y = Pi.single 1 (x 0 * y 0) := by rfl

@[simp, grind =] theorem nonMultTwoDimComplex_rightMul_apply (x y : Fin 2 → ℂ) :
    nonMultTwoDimComplex.rightMul x y = 0 := by rfl

@[simp, grind =] theorem nonMultTwoDimComplex_homMap_apply (x : Fin 2 → ℂ) :
    nonMultTwoDimComplex.homMap x = Pi.single 0 (x 0) := by rfl

/-- Transporting `nonMultTwoDimComplex` along `LinearEquiv.refl` yields a non-multiplicative 2D
complex Hom-dialgebra, showing `selfTransport` is not unconditionally multiplicative. -/
theorem not_isMultiplicative_selfTransport_nonMultTwoDimComplex :
    ¬ (selfTransport nonMultTwoDimComplex (LinearEquiv.refl ℂ (Fin 2 → ℂ))).IsMultiplicative := by
  rw [isMultiplicative_selfTransport_iff, HomDialgebra.isMultiplicative_iff]
  rintro ⟨hL, _⟩
  have h1 := congr_fun (hL (Pi.single 0 1) (Pi.single 0 1)) 1
  simp only [nonMultTwoDimComplex_leftMul_apply, nonMultTwoDimComplex_homMap_apply,
    Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_one] at h1
  exact zero_ne_one h1

/-- Scaling automorphism $\psi(x_1, x_2) = (x_1, 2 x_2)$ of `Prod.projDialgebra` on
$\mathbb{C} \times \mathbb{C}$, whose conjugate by coordinate swap `LinearEquiv.prodComm` fails to
preserve the unprimed right product $\vdash$ even though $\Phi \circ \alpha \circ \Phi^{-1} =
\alpha = \mathrm{id}$. -/
noncomputable def projScaleAutComplex :
    HomDialgebra.Aut (Prod.projDialgebra : Dialgebra ℂ (ℂ × ℂ)).toHomDialgebra where
  toLinearEquiv := LinearEquiv.ofLinearMap
    ⟨⟨fun x ↦ (x.1, 2 * x.2), fun _ _ ↦ Prod.ext rfl (by dsimp; ring)⟩,
      fun _ _ ↦ Prod.ext rfl (by dsimp; ring)⟩
    ⟨⟨fun x ↦ (x.1, (2⁻¹ : ℂ) * x.2), fun _ _ ↦ Prod.ext rfl (by dsimp; ring)⟩,
      fun _ _ ↦ Prod.ext rfl (by dsimp; ring)⟩
    (LinearMap.ext fun _ ↦ Prod.ext rfl (by simp))
    (LinearMap.ext fun _ ↦ Prod.ext rfl (by simp))
  map_leftMul' _ _ := Prod.ext rfl (by dsimp; ring)
  map_rightMul' _ _ := Prod.ext rfl (by dsimp; ring)
  map_homMap' _ := rfl

@[simp, grind =] theorem projScaleAutComplex_apply (x : ℂ × ℂ) :
    projScaleAutComplex x = (x.1, 2 * x.2) := by rfl

/-- Conjugating `projScaleAutComplex` by `LinearEquiv.prodComm ℂ ℂ ℂ` does not yield an
automorphism of the unprimed Hom-dialgebra `(Prod.projDialgebra : Dialgebra ℂ (ℂ × ℂ))`. -/
theorem not_isHomDialgebraHom_unprimed_conj_projScaleAutComplex :
    let H := (Prod.projDialgebra : Dialgebra ℂ (ℂ × ℂ)).toHomDialgebra
    let Φ := LinearEquiv.prodComm ℂ ℂ ℂ
    H.homMap = Φ.toLinearMap ∘ₗ H.homMap ∘ₗ Φ.symm.toLinearMap ∧
      ¬ IsHomDialgebraHom H H (Φ.toLinearMap ∘ₗ
          projScaleAutComplex.toLinearEquiv.toLinearMap ∘ₗ Φ.symm.toLinearMap) := by
  refine ⟨LinearMap.ext fun _ ↦ rfl, fun h ↦ ?_⟩
  have hR := congr_arg Prod.snd (h.2.1 (1, 0) (0, 1))
  change (1 : ℂ) * 1 = (2 * 1) * 1 at hR
  norm_num at hR

end TransportCounterexamples

end Papers.arxiv_2305_04041
