module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emzar Khmaladze, Manuel Ladra, "$q$-crossed
   modules and $q$-capability of Lie algebras", arXiv:2306.01380v1,
   https://arxiv.org/abs/2306.01380v1, DOI: https://doi.org/10.1142/s0219498825501233. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01380.HeisenbergSl2
public import Papers.arxiv_2306_01380.QCapability
public import Papers.arxiv_2306_01380.QCenters

import PaperLib.Algebra.Lie.Abelianization

/-!
# Strong $q$-Capability and Ellis $q$-Tensor/Exterior Centers of Lie Algebras

This module formalizes Section `\ref{S:Strongly}` of Emzar Khmaladze and Manuel Ladra,
*$q$-crossed modules and $q$-capability of Lie algebras* (`arXiv:2306.01380`,
`main.tex`, lines 813–990), over an arbitrary commutative ring `R`
and `q : ℕ`:

1. **The Lie ideals `qBox` (`H ⊠^q L`) and `qCurlywedge` (`H ⋎^q L`)**: images of the canonical
   homomorphisms `qTensorZeroToQTensor : QTensor R 0 L H →ₗ⁅R⁆ QTensor R q L H` and
   `qExteriorZeroToQExterior : QExterior R 0 L H →ₗ⁅R⁆ QExterior R q L H`, together with the
   functorial maps `mapQCurlywedge`, `qCurlywedgeMap`, and `qCurlywedgeQuot`.
2. **Exactness properties of `qCurlywedge` (`\label{propE1}`)**: surjectivity of
   `qCurlywedgeQuot q H`, vanishing of `(qCurlywedgeQuot q H).comp (qCurlywedgeMap q H)`, exactness
   at `q = 0` (`exact_qCurlywedgeMap_qCurlywedgeQuot_zero`), sharp kernel characterization
   `(qCurlywedgeQuot q H).ker` for all `q : ℕ` (`mem_ker_qCurlywedgeQuot_iff`), and a concrete
   counterexample at `R = ℤ`, `q = 2`, `L = TauCeti.heisenberg ℤ`, `H = center ℤ L` refuting literal
   middle exactness for `q > 0` (`not_exact_propE1_heisenberg_int_two`).
3. **Free Lie algebras and induced $q$-central extensions (`\label{lemmaE1}`, `\label{lemmaE2}`)**:
   under `q = 0 ∨ IsQTorsionFree R q`, `freeQCurlywedgeEquivDerivedSeries` identifies
   `qCurlywedge R q F ⊤ ≃ₗ⁅R⁆ derivedSeries R F 1`, and for any free presentation
   `π : F →ₗ⁅R⁆ L`, `derivedSeries_inducedQCentralQuot_equiv_qCurlywedge` identifies
   `derivedSeries R (inducedQCentralQuot q π) 1 ≃ₗ⁅R⁆ qCurlywedge R q L ⊤`.
4. **Ellis centers and strong $q$-capability (`\label{corE1}`, `\label{theoremE1}`)**:
   `qBoxCenter` and `qCurlywedgeCenter`, inclusions and strict separation on `AbelianLie R`, the
   center characterization `mem_center_inducedQCentralQuot_iff`, and the main criterion
   `isStronglyQCapable_iff_qCurlywedgeCenter_eq_bot : IsStronglyQCapable R q L ↔
   qCurlywedgeCenter R q L = ⊥`.
5. **Perfect Lie algebras**: when `derivedSeries R L 1 = ⊤`, `qBoxCenter R q L =
   qCurlywedgeCenter R q L = center R L` for all `q : ℕ`, giving the sharp equivalence
   `isStronglyQCapable_iff_center_eq_bot_of_perfect`, a positive witness on
   `SpecialLinear.sl (Fin 2) ℚ`, and a counterexample on `heisenbergSemidirectSl2 ℚ` at `q = 2`
   refuting the literal §6 Corollary (`not_literal_perfect_qCapable_iff_center_eq_bot`).

## Main declarations

* `Papers.«arxiv-2306.01380».qTensorZeroToQTensor`,
  `Papers.«arxiv-2306.01380».qExteriorZeroToQExterior`, `Papers.«arxiv-2306.01380».qBox`,
  `Papers.«arxiv-2306.01380».qCurlywedge`, `Papers.«arxiv-2306.01380».qCurlywedgeMap`,
  `Papers.«arxiv-2306.01380».qCurlywedgeQuot`.
* `Papers.«arxiv-2306.01380».qCurlywedgeQuot_surjective`,
  `Papers.«arxiv-2306.01380».mem_ker_qCurlywedgeQuot_iff`,
  `Papers.«arxiv-2306.01380».exact_qCurlywedgeMap_qCurlywedgeQuot_zero`,
  `Papers.«arxiv-2306.01380».not_exact_propE1_heisenberg_int_two`: Proposition `\label{propE1}`.
* `Papers.«arxiv-2306.01380».freeQCurlywedgeEquivDerivedSeries`,
  `Papers.«arxiv-2306.01380».derivedSeries_inducedQCentralQuot_equiv_qCurlywedge`: Lemmas
  `\label{lemmaE1}` and `\label{lemmaE2}`.
* `Papers.«arxiv-2306.01380».qBoxCenter`, `Papers.«arxiv-2306.01380».qCurlywedgeCenter`,
  `Papers.«arxiv-2306.01380».qTensorCenter_le_qBoxCenter`,
  `Papers.«arxiv-2306.01380».qExteriorCenter_le_qCurlywedgeCenter`,
  `Papers.«arxiv-2306.01380».qCurlywedgeCenter_abelianLie_eq_top`,
  `Papers.«arxiv-2306.01380».qExteriorCenter_abelianLie_eq_bot`,
  `Papers.«arxiv-2306.01380».isQCapable_abelianLie_of_isQTorsionFree`,
  `Papers.«arxiv-2306.01380».not_isStronglyQCapable_abelianLie`.
* `Papers.«arxiv-2306.01380».mem_center_inducedQCentralQuot_iff`,
  `Papers.«arxiv-2306.01380».center_inducedQCentralQuot_eq_ker_iff`: Corollary `\label{corE1}`.
* `Papers.«arxiv-2306.01380».isStronglyQCapable_iff_qCurlywedgeCenter_eq_bot`: Theorem
  `\label{theoremE1}`.
* `Papers.«arxiv-2306.01380».qBoxCenter_eq_qCurlywedgeCenter_of_derivedSeries_one_eq_top`,
  `Papers.«arxiv-2306.01380».qCurlywedgeCenter_eq_center_of_derivedSeries_one_eq_top`,
  `Papers.«arxiv-2306.01380».isStronglyQCapable_iff_center_eq_bot_of_perfect`,
  `Papers.«arxiv-2306.01380».isStronglyQCapable_sl_fin_two_rat`,
  `Papers.«arxiv-2306.01380».heisenbergSemidirectSl2_rat_perfect_qCapable_ne_bot`,
  `Papers.«arxiv-2306.01380».not_literal_perfect_qCapable_iff_center_eq_bot`.

## Source correspondence

In `main.tex` (`arXiv:2306.01380`, Section `\ref{S:Strongly}`):
* Lines 833–841: `qTensorZeroToQTensor`, `qExteriorZeroToQExterior`, `qBox`, `qCurlywedge`,
  `qCurlywedgeMap`, `qCurlywedgeQuot`.
* Proposition `\label{propE1}` (lines 843–849): `qCurlywedgeQuot_surjective`,
  `mem_ker_qCurlywedgeQuot_iff`, `exact_qCurlywedgeMap_qCurlywedgeQuot_zero`,
  `not_exact_propE1_heisenberg_int_two`.
* Lemma `\label{lemmaE1}` (lines 854–859): `freeQCurlywedgeEquivDerivedSeries`.
* Lemma `\label{lemmaE2}` (lines 861–870): `derivedSeries_inducedQCentralQuot_equiv_qCurlywedge`.
* Lines 872–885 and 970: `qBoxCenter`, `qCurlywedgeCenter`,
  `qExteriorCenter_le_qCurlywedgeCenter`, `qCurlywedgeCenter_abelianLie_eq_top`,
  `qExteriorCenter_abelianLie_eq_bot`, `isQCapable_abelianLie_of_isQTorsionFree`,
  `not_isStronglyQCapable_abelianLie`.
* Corollary `\label{corE1}` (lines 887–891): `mem_center_inducedQCentralQuot_iff`,
  `center_inducedQCentralQuot_eq_ker_iff`.
* Theorem `\label{theoremE1}` (lines 897–955): `isStronglyQCapable_iff_qCurlywedgeCenter_eq_bot`.
* Lines 964–989: `qBoxCenter_eq_qCurlywedgeCenter_of_derivedSeries_one_eq_top`,
  `qCurlywedgeCenter_eq_center_of_derivedSeries_one_eq_top`,
  `isStronglyQCapable_iff_center_eq_bot_of_perfect`,
  `not_literal_perfect_qCapable_iff_center_eq_bot`.

## Formalization notes

* Proposition `\label{propE1}` (`main.tex:843–849`): middle exactness holds at `q = 0`
  (`exact_qCurlywedgeMap_qCurlywedgeQuot_zero`), whereas for `q = 2` on `TauCeti.heisenberg ℤ`
  with `H = center ℤ L`, `2 • (x ∧ y)` lies in `(qCurlywedgeQuot 2 H).ker` (its image equals
  `{⁅mk x, mk y⁆} = {0}`) without lying in `(qCurlywedgeMap 2 H).range`
  (`not_exact_propE1_heisenberg_int_two`).
* Section 6 Corollary (`main.tex:988–989`): omits "strongly", stating `IsQCapable` instead of
  `IsStronglyQCapable`; `heisenbergSemidirectSl2 ℚ` at `q = 2` is perfect and `2`-capable with
  nontrivial center (`not_literal_perfect_qCapable_iff_center_eq_bot`). The sharp repair holds for
  `IsStronglyQCapable` (`isStronglyQCapable_iff_center_eq_bot_of_perfect`), and Lemmas
  `\label{lemmaE1}`, `\label{lemmaE2}`, Corollary `\label{corE1}`, and Theorem `\label{theoremE1}`
  hold for `q = 0` as well as for `q`-torsion-free rings `R`.
-/

public section

namespace Papers.arxiv_2306_01380

open LieAlgebra

universe uR uL uL' uM uF

/-- Every commutator `⁅x, y⁆` in a Lie algebra `L` belongs to `derivedSeries R L 1`. -/
theorem lie_mem_derivedSeries_one {R : Type uR} [CommRing R] {L : Type uL}
    [LieRing L] [LieAlgebra R L] (x y : L) : ⁅x, y⁆ ∈ derivedSeries R L 1 := by
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)

/-! ### 1. Construction of `H ⊠^q L` (`qBox`) and `H ⋎^q L` (`qCurlywedge`) -/

section QBoxAndQCurlywedge

variable (R : Type uR) [CommRing R] (q : ℕ)
variable (L : Type uL) [LieRing L] [LieAlgebra R L] (H : LieIdeal R L)

/-- Natural Lie homomorphism `H ⊗ L →ₗ⁅R⁆ H ⊗^q L` sending `tm 0 h g ↦ tm q h g`. -/
noncomputable def qTensorZeroToQTensor : QTensor R 0 L H →ₗ⁅R⁆ QTensor R q L H :=
  qTensorLiftZero (fun h g ↦ tm q h g)
    (fun r h g ↦ t1a r h g)
    (fun r h g ↦ t1b r h g)
    (fun h h' g ↦ t2 h h' g)
    (fun h g g' ↦ t3 h g g')
    (fun h h' g ↦ t4 h h' g)
    (fun h g g' ↦ t5 h g g')
    (fun h h' g g' ↦ t6 h h' g g')

section
variable {R q L H}

@[simp, grind =]
theorem qTensorZeroToQTensor_tm (h : H) (g : L) :
    qTensorZeroToQTensor R q L H (tm 0 h g) = tm q h g :=
  qTensorLiftZero_tm _ _ _ _ _ _ _ _ h g

end

/-- Natural Lie homomorphism `H ∧ L →ₗ⁅R⁆ H ∧^q L` sending `wedge 0 h g ↦ wedge q h g`. -/
noncomputable def qExteriorZeroToQExterior : QExterior R 0 L H →ₗ⁅R⁆ QExterior R q L H :=
  qExteriorLiftOfQTensor ((qExteriorMk R q L H).comp (qTensorZeroToQTensor R q L H)) fun h ↦ by
    rw [LieHom.comp_apply, qTensorZeroToQTensor_tm, qExteriorMk_tm, wedge_self_eq_zero]

variable {R q L H}

@[simp, grind =]
theorem qExteriorZeroToQExterior_qExteriorMk (x : QTensor R 0 L H) :
    qExteriorZeroToQExterior R q L H (qExteriorMk R 0 L H x) =
      qExteriorMk R q L H (qTensorZeroToQTensor R q L H x) :=
  qExteriorLiftOfQTensor_qExteriorMk _ _ x

@[simp, grind =]
theorem qExteriorZeroToQExterior_wedge (h : H) (g : L) :
    qExteriorZeroToQExterior R q L H (wedge 0 h g) = wedge q h g := by
  rw [← qExteriorMk_tm, qExteriorZeroToQExterior_qExteriorMk, qTensorZeroToQTensor_tm,
    qExteriorMk_tm]

/-- At `q = 0`, `qTensorZeroToQTensor` is the identity. -/
theorem qTensorZeroToQTensor_zero :
    qTensorZeroToQTensor R 0 L H = LieHom.id :=
  QTensor.hom_ext (fun _ _ ↦ by simp) (fun hq ↦ absurd hq (Nat.lt_irrefl 0))

/-- At `q = 0`, `qExteriorZeroToQExterior` is the identity. -/
theorem qExteriorZeroToQExterior_zero :
    qExteriorZeroToQExterior R 0 L H = LieHom.id :=
  QExterior.hom_ext (fun _ _ ↦ by simp) (fun hq ↦ absurd hq (Nat.lt_irrefl 0))

@[simp, grind =]
theorem xiTensor_qTensorZeroToQTensor (x : QTensor R 0 L H) :
    xiTensor R q L H (qTensorZeroToQTensor R q L H x) = xiTensor R 0 L H x := by
  refine DFunLike.congr_fun (QTensor.hom_ext
    (f₁ := (xiTensor R q L H).comp (qTensorZeroToQTensor R q L H)) (f₂ := xiTensor R 0 L H)
    (fun h g ↦ by simp) (fun hq ↦ absurd hq (Nat.lt_irrefl 0))) x

@[simp, grind =]
theorem xiExterior_qExteriorZeroToQExterior (y : QExterior R 0 L H) :
    xiExterior R q L H (qExteriorZeroToQExterior R q L H y) = xiExterior R 0 L H y := by
  obtain ⟨x, rfl⟩ := qExteriorMk_surjective R 0 L H y
  rw [qExteriorZeroToQExterior_qExteriorMk, xiExterior_qExteriorMk, xiExterior_qExteriorMk,
    xiTensor_qTensorZeroToQTensor]

/-- Naturality of `qTensorZeroToQTensor` with respect to `mapQTensor`. -/
theorem qTensorZeroToQTensor_comp_mapQTensor {L' : Type uL'} [LieRing L'] [LieAlgebra R L']
    {f : L →ₗ⁅R⁆ L'} {H' : LieIdeal R L'} (hH : H.map f ≤ H') :
    (qTensorZeroToQTensor R q L' H').comp (mapQTensor 0 hH) =
      (mapQTensor q hH).comp (qTensorZeroToQTensor R q L H) :=
  QTensor.hom_ext (fun _ _ ↦ by simp) (fun hq ↦ absurd hq (Nat.lt_irrefl 0))

/-- Naturality of `qExteriorZeroToQExterior` with respect to `mapQExterior`. -/
theorem qExteriorZeroToQExterior_comp_mapQExterior {L' : Type uL'} [LieRing L'] [LieAlgebra R L']
    {f : L →ₗ⁅R⁆ L'} {H' : LieIdeal R L'} (hH : H.map f ≤ H') :
    (qExteriorZeroToQExterior R q L' H').comp (mapQExterior 0 hH) =
      (mapQExterior q hH).comp (qExteriorZeroToQExterior R q L H) :=
  QExterior.hom_ext (fun _ _ ↦ by simp) (fun hq ↦ absurd hq (Nat.lt_irrefl 0))

variable (R q L H)

/-- The Lie ideal `H ⊠^q L := Im(H ⊗ L → H ⊗^q L)` inside `QTensor R q L H`. -/
noncomputable def qBox : LieIdeal R (QTensor R q L H) where
  __ := (qTensorZeroToQTensor R q L H).range
  lie_mem {x y} hy := by
    let rng := (qTensorZeroToQTensor R q L H).range
    change y ∈ rng at hy
    rw [LieHom.mem_range] at hy
    obtain ⟨y₀, hy₀⟩ := hy
    rw [← hy₀]
    clear hy₀
    change ⁅x, qTensorZeroToQTensor R q L H y₀⁆ ∈ rng
    induction x using QTensor.induction_on generalizing y₀ with
    | tm_mem h₁ g₁ =>
      induction y₀ using QTensor.induction_on with
      | tm_mem h₂ g₂ =>
        rw [qTensorZeroToQTensor_tm, t6]
        exact ⟨tm 0 ⟨⁅(h₁ : L), g₁⁆, lie_mem_left R L H _ _ h₁.2⟩ ⁅(h₂ : L), g₂⁆,
          qTensorZeroToQTensor_tm _ _⟩
      | qBrace_mem h₂ =>
        rw [qBrace_zero_param, map_zero, lie_zero]
        exact rng.zero_mem
      | zero_mem =>
        rw [map_zero, lie_zero]
        exact rng.zero_mem
      | add_mem _ _ ih₁ ih₂ =>
        rw [map_add, lie_add]
        exact rng.add_mem ih₁ ih₂
      | smul_mem r _ ih =>
        rw [map_smul, lie_smul]
        exact rng.smul_mem r ih
    | qBrace_mem h₁ =>
      induction y₀ using QTensor.induction_on with
      | tm_mem h₂ g₂ =>
        rw [qTensorZeroToQTensor_tm, t7]
        exact rng.add_mem
          ⟨tm 0 ⁅q • h₁, h₂⁆ g₂, qTensorZeroToQTensor_tm _ _⟩
          ⟨tm 0 h₂ ⁅q • (h₁ : L), g₂⁆, qTensorZeroToQTensor_tm _ _⟩
      | qBrace_mem h₂ =>
        rw [qBrace_zero_param, map_zero, lie_zero]
        exact rng.zero_mem
      | zero_mem =>
        rw [map_zero, lie_zero]
        exact rng.zero_mem
      | add_mem _ _ ih₁ ih₂ =>
        rw [map_add, lie_add]
        exact rng.add_mem ih₁ ih₂
      | smul_mem r _ ih =>
        rw [map_smul, lie_smul]
        exact rng.smul_mem r ih
    | zero_mem =>
      rw [zero_lie]
      exact rng.zero_mem
    | add_mem _ _ ih₁ ih₂ =>
      rw [add_lie]
      exact rng.add_mem (ih₁ y₀) (ih₂ y₀)
    | smul_mem r _ ih =>
      rw [smul_lie]
      exact rng.smul_mem r (ih y₀)

/-- Definitional formula for `qBox` as a Lie subalgebra. -/
theorem qBox_def :
    (qBox R q L H).toLieSubalgebra = (qTensorZeroToQTensor R q L H).range := by
  rfl

variable {R q L H}

@[simp, grind =]
theorem mem_qBox_iff {x : QTensor R q L H} :
    x ∈ qBox R q L H ↔ x ∈ (qTensorZeroToQTensor R q L H).range :=
  Iff.rfl

/-- Every elementary tensor `tm q h g` lies in `qBox R q L H`. -/
theorem tm_mem_qBox (h : H) (g : L) : tm q h g ∈ qBox R q L H :=
  ⟨tm 0 h g, qTensorZeroToQTensor_tm h g⟩

/-- For `q = 0`, `qBox R 0 L H` is the whole `QTensor R 0 L H`. -/
@[simp, grind =]
theorem qBox_zero : qBox R 0 L H = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [mem_qBox_iff, qTensorZeroToQTensor_zero, LieHom.mem_range]
  exact ⟨x, rfl⟩

variable (R q L H)

/-- The Lie ideal `H ⋎^q L := Im(H ∧ L → H ∧^q L)` inside `QExterior R q L H`. -/
noncomputable def qCurlywedge : LieIdeal R (QExterior R q L H) where
  __ := (qExteriorZeroToQExterior R q L H).range
  lie_mem {x y} hy := by
    change y ∈ (qExteriorZeroToQExterior R q L H).range at hy
    rw [LieHom.mem_range] at hy
    obtain ⟨y₀, hy₀⟩ := hy
    rw [← hy₀]
    obtain ⟨x', rfl⟩ := qExteriorMk_surjective R q L H x
    obtain ⟨y', rfl⟩ := qExteriorMk_surjective R 0 L H y₀
    change ⁅qExteriorMk R q L H x', qExteriorZeroToQExterior R q L H (qExteriorMk R 0 L H y')⁆ ∈
      (qExteriorZeroToQExterior R q L H).range
    rw [qExteriorZeroToQExterior_qExteriorMk, ← LieHom.map_lie]
    have hmem : ⁅x', qTensorZeroToQTensor R q L H y'⁆ ∈ qBox R q L H :=
      (qBox R q L H).lie_mem ((qTensorZeroToQTensor R q L H).mem_range_self y')
    have hmem' : ⁅x', qTensorZeroToQTensor R q L H y'⁆ ∈ (qTensorZeroToQTensor R q L H).range :=
      mem_qBox_iff.mp hmem
    rw [LieHom.mem_range] at hmem'
    obtain ⟨z', hz'⟩ := hmem'
    change qTensorZeroToQTensor R q L H z' = _ at hz'
    rw [← hz', ← qExteriorZeroToQExterior_qExteriorMk]
    exact (qExteriorZeroToQExterior R q L H).mem_range_self _

/-- Definitional formula for `qCurlywedge` as a Lie subalgebra. -/
theorem qCurlywedge_def :
    (qCurlywedge R q L H).toLieSubalgebra = (qExteriorZeroToQExterior R q L H).range := by
  rfl

variable {R q L H}

@[simp, grind =]
theorem mem_qCurlywedge_iff {y : QExterior R q L H} :
    y ∈ qCurlywedge R q L H ↔ y ∈ (qExteriorZeroToQExterior R q L H).range :=
  Iff.rfl

/-- Every elementary wedge `wedge q h g` lies in `qCurlywedge R q L H`. -/
theorem wedge_mem_qCurlywedge (h : H) (g : L) : wedge q h g ∈ qCurlywedge R q L H :=
  ⟨wedge 0 h g, qExteriorZeroToQExterior_wedge h g⟩

/-- For `q = 0`, `qCurlywedge R 0 L H` is the whole `QExterior R 0 L H`. -/
@[simp, grind =]
theorem qCurlywedge_zero : qCurlywedge R 0 L H = ⊤ := by
  rw [eq_top_iff]
  intro y _
  rw [mem_qCurlywedge_iff, qExteriorZeroToQExterior_zero, LieHom.mem_range]
  exact ⟨y, rfl⟩

/-- The underlying `R`-submodule of `qCurlywedge R q L H` is the `R`-span of all wedges
`wedge q h g`. -/
theorem qCurlywedge_toSubmodule :
    (qCurlywedge R q L H).toSubmodule =
      Submodule.span R {y : QExterior R q L H | ∃ (h : H) (g : L), wedge q h g = y} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro y hy
    change y ∈ qCurlywedge R q L H at hy
    rw [mem_qCurlywedge_iff, LieHom.mem_range] at hy
    obtain ⟨z, hz⟩ := hy
    rw [← hz]
    clear hz
    change qExteriorZeroToQExterior R q L H z ∈ _
    induction z using QExterior.induction_on with
    | wedge_mem h g =>
      rw [qExteriorZeroToQExterior_wedge]
      exact Submodule.subset_span ⟨h, g, rfl⟩
    | qBraceExt_mem h =>
      rw [qBraceExt_zero_param, map_zero]
      exact Submodule.zero_mem _
    | zero_mem =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add_mem _ _ ih₁ ih₂ =>
      rw [map_add]
      exact Submodule.add_mem _ ih₁ ih₂
    | smul_mem r _ ih =>
      rw [map_smul]
      exact Submodule.smul_mem _ r ih
  · rintro _ ⟨h, g, rfl⟩
    exact wedge_mem_qCurlywedge h g

/-- Linear induction principle on `qCurlywedge R q L H`. -/
@[elab_as_elim]
theorem qCurlywedge.induction_on {p : qCurlywedge R q L H → Prop}
    (wedge_mem : ∀ (h : H) (g : L), p ⟨wedge q h g, wedge_mem_qCurlywedge h g⟩)
    (zero_mem : p 0) (add_mem : ∀ x y, p x → p y → p (x + y))
    (smul_mem : ∀ (r : R) x, p x → p (r • x)) (y : qCurlywedge R q L H) : p y := by
  rcases y with ⟨yval, hyorig⟩
  have hy : yval ∈
      Submodule.span R {y : QExterior R q L H | ∃ (h : H) (g : L), wedge q h g = y} := by
    rw [← qCurlywedge_toSubmodule]
    exact hyorig
  induction hy using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨h, g, rfl⟩
    exact wedge_mem h g
  | zero => exact zero_mem
  | add a b ha hb iha ihb =>
    have ha' : a ∈ qCurlywedge R q L H := qCurlywedge_toSubmodule.ge ha
    have hb' : b ∈ qCurlywedge R q L H := qCurlywedge_toSubmodule.ge hb
    exact add_mem ⟨a, ha'⟩ ⟨b, hb'⟩ (iha ha') (ihb hb')
  | smul r a ha iha =>
    have ha' : a ∈ qCurlywedge R q L H := qCurlywedge_toSubmodule.ge ha
    exact smul_mem r ⟨a, ha'⟩ (iha ha')

/-- Canonical inclusion homomorphism `qCurlywedge R q L H →ₗ⁅R⁆ QExterior R q L H`. -/
noncomputable def qCurlywedgeVal (q : ℕ) (H : LieIdeal R L) :
    qCurlywedge R q L H →ₗ⁅R⁆ QExterior R q L H where
  toFun := Subtype.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

@[simp, grind =]
theorem qCurlywedgeVal_apply (q : ℕ) (H : LieIdeal R L) (y : qCurlywedge R q L H) :
    qCurlywedgeVal q H y = (y : QExterior R q L H) := by
  rfl

/-- Functorial map `qCurlywedge R q L H →ₗ⁅R⁆ qCurlywedge R q L' H'` induced by `f : L →ₗ⁅R⁆ L'`
with `H.map f ≤ H'`. -/
noncomputable def mapQCurlywedge (q : ℕ) {L' : Type uL'} [LieRing L'] [LieAlgebra R L']
    {f : L →ₗ⁅R⁆ L'} {H : LieIdeal R L} {H' : LieIdeal R L'} (hH : H.map f ≤ H') :
    qCurlywedge R q L H →ₗ⁅R⁆ qCurlywedge R q L' H' where
  toFun y := ⟨mapQExterior q hH y, by
    have hy := mem_qCurlywedge_iff.mp y.2
    rw [LieHom.mem_range] at hy
    obtain ⟨z, hz⟩ := hy
    have hz' : mapQExterior q hH y =
        ((mapQExterior q hH).comp (qExteriorZeroToQExterior R q L H)) z := by
      rw [LieHom.comp_apply, ← hz]
    rw [hz', ← qExteriorZeroToQExterior_comp_mapQExterior hH, LieHom.comp_apply]
    exact (qExteriorZeroToQExterior R q L' H').mem_range_self _⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  map_lie' := Subtype.ext (LieHom.map_lie _ _ _)

@[simp, grind =]
theorem coe_mapQCurlywedge_apply (q : ℕ) {L' : Type uL'} [LieRing L'] [LieAlgebra R L']
    {f : L →ₗ⁅R⁆ L'} {H : LieIdeal R L} {H' : LieIdeal R L'} (hH : H.map f ≤ H')
    (y : qCurlywedge R q L H) :
    (mapQCurlywedge q hH y : QExterior R q L' H') = mapQExterior q hH y := by
  rfl

/-- Canonical homomorphism `qCurlywedge R q L H →ₗ⁅R⁆ qCurlywedge R q L ⊤` induced by the
inclusion `H ↪ L`. -/
noncomputable def qCurlywedgeMap (q : ℕ) (H : LieIdeal R L) :
    qCurlywedge R q L H →ₗ⁅R⁆ qCurlywedge R q L ⊤ :=
  mapQCurlywedge q (f := (LieHom.id : L →ₗ⁅R⁆ L)) (H := H) (H' := ⊤) le_top

/-- Definitional formula for `qCurlywedgeMap`. -/
theorem qCurlywedgeMap_def (q : ℕ) (H : LieIdeal R L) :
    qCurlywedgeMap q H =
      mapQCurlywedge (R := R) q (f := (LieHom.id : L →ₗ⁅R⁆ L)) (H := H) (H' := ⊤) le_top := by
  rfl

@[simp, grind =]
theorem coe_qCurlywedgeMap_apply (q : ℕ) (H : LieIdeal R L) (y : qCurlywedge R q L H) :
    (qCurlywedgeMap q H y : QExterior R q L ⊤) = qExteriorIncl q H y := by
  rw [qCurlywedgeMap_def, coe_mapQCurlywedge_apply, ← qExteriorIncl_def]

@[simp, grind =]
theorem qCurlywedgeMap_wedge (q : ℕ) (H : LieIdeal R L) (h : H) (g : L) :
    qCurlywedgeMap q H ⟨wedge q h g, wedge_mem_qCurlywedge h g⟩ =
      ⟨wedge q ⟨(h : L), LieSubmodule.mem_top _⟩ g, wedge_mem_qCurlywedge _ _⟩ := by
  apply Subtype.ext
  rw [coe_qCurlywedgeMap_apply, qExteriorIncl_wedge]

/-- Canonical quotient homomorphism `qCurlywedge R q L ⊤ →ₗ⁅R⁆ qCurlywedge R q (L ⧸ H) ⊤`
induced by `H.mkQ : L →ₗ⁅R⁆ L ⧸ H`. -/
noncomputable def qCurlywedgeQuot (q : ℕ) (H : LieIdeal R L) :
    qCurlywedge R q L ⊤ →ₗ⁅R⁆ qCurlywedge R q (L ⧸ H) ⊤ :=
  mapQCurlywedge q (f := H.mkQ) (H := ⊤) (H' := ⊤) le_top

/-- Definitional formula for `qCurlywedgeQuot`. -/
theorem qCurlywedgeQuot_def (q : ℕ) (H : LieIdeal R L) :
    qCurlywedgeQuot q H =
      mapQCurlywedge (R := R) q (f := H.mkQ) (H := ⊤) (H' := ⊤) le_top := by
  rfl

@[simp, grind =]
theorem coe_qCurlywedgeQuot_apply (q : ℕ) (H : LieIdeal R L) (y : qCurlywedge R q L ⊤) :
    (qCurlywedgeQuot q H y : QExterior R q (L ⧸ H) ⊤) = qExteriorQuot q H y := by
  rw [qCurlywedgeQuot_def, coe_mapQCurlywedge_apply, ← qExteriorQuot_def]

@[simp, grind =]
theorem qCurlywedgeQuot_wedge (q : ℕ) (H : LieIdeal R L) (h : (⊤ : LieIdeal R L)) (g : L) :
    qCurlywedgeQuot q H ⟨wedge q h g, wedge_mem_qCurlywedge h g⟩ =
      ⟨wedge q ⟨H.mkQ (h : L), LieSubmodule.mem_top _⟩ (H.mkQ g), wedge_mem_qCurlywedge _ _⟩ := by
  apply Subtype.ext
  rw [coe_qCurlywedgeQuot_apply, qExteriorQuot_wedge]

end QBoxAndQCurlywedge

/-! ### 2. Proposition `propE1`, sharp kernel, and `TauCeti.heisenberg ℤ` counterexample -/

section PropE1

variable {R : Type uR} [CommRing R] {L : Type uL} [LieRing L] [LieAlgebra R L]

/-- The quotient homomorphism `qCurlywedgeQuot q H : qCurlywedge R q L ⊤ →ₗ⁅R⁆
qCurlywedge R q (L ⧸ H) ⊤` is surjective for every `q : ℕ` (`\label{propE1}`). -/
theorem qCurlywedgeQuot_surjective (q : ℕ) (H : LieIdeal R L) :
    Function.Surjective (qCurlywedgeQuot q H) := by
  intro y
  have hy := mem_qCurlywedge_iff.mp y.2
  rw [LieHom.mem_range] at hy
  obtain ⟨z, hz⟩ := hy
  obtain ⟨z₀, rfl⟩ := qExteriorQuot_surjective 0 H z
  refine ⟨⟨qExteriorZeroToQExterior R q L ⊤ z₀,
    (qExteriorZeroToQExterior R q L ⊤).mem_range_self z₀⟩, Subtype.ext ?_⟩
  rw [coe_qCurlywedgeQuot_apply]
  change qExteriorQuot q H (qExteriorZeroToQExterior R q L ⊤ z₀) = y
  rw [qExteriorQuot_def, ← LieHom.comp_apply, ← qExteriorZeroToQExterior_comp_mapQExterior le_top,
    LieHom.comp_apply, ← qExteriorQuot_def]
  exact hz

/-- The composite `(qCurlywedgeQuot q H).comp (qCurlywedgeMap q H)` vanishes for every `q : ℕ`. -/
theorem qCurlywedgeQuot_comp_qCurlywedgeMap (q : ℕ) (H : LieIdeal R L) :
    (qCurlywedgeQuot q H).comp (qCurlywedgeMap q H) = 0 := by
  refine LieHom.ext fun y ↦ Subtype.ext ?_
  rw [LieHom.comp_apply, zero_apply, coe_qCurlywedgeQuot_apply, coe_qCurlywedgeMap_apply,
    ZeroMemClass.coe_zero]
  have hmem : qExteriorIncl q H (y : QExterior R q L H) ∈ (qExteriorIncl q H).range :=
    (qExteriorIncl q H).mem_range_self _
  rw [← qExteriorInclIdeal_toLieSubalgebra, qExteriorInclIdeal_eq_ker_qExteriorQuot] at hmem
  exact hmem

/-- Sharp kernel characterization for `\label{propE1}` holding for every `q : ℕ`: an element
`x : qCurlywedge R q L ⊤` lies in `(qCurlywedgeQuot q H).ker` if and only if
`(x : QExterior R q L ⊤) ∈ (qExteriorIncl q H).range`. -/
theorem mem_ker_qCurlywedgeQuot_iff (q : ℕ) (H : LieIdeal R L) (x : qCurlywedge R q L ⊤) :
    x ∈ (qCurlywedgeQuot q H).ker ↔ (x : QExterior R q L ⊤) ∈ (qExteriorIncl q H).range := by
  rw [LieHom.mem_ker, Subtype.ext_iff, coe_qCurlywedgeQuot_apply, ZeroMemClass.coe_zero,
    ← LieHom.mem_ker (f := qExteriorQuot q H), ← qExteriorInclIdeal_eq_ker_qExteriorQuot q H,
    mem_qExteriorInclIdeal_iff]

/-- Ideal form of the sharp kernel of `qCurlywedgeQuot q H` for all `q : ℕ`. -/
theorem ker_qCurlywedgeQuot (q : ℕ) (H : LieIdeal R L) :
    (qCurlywedgeQuot q H).ker = (qExteriorInclIdeal q H).comap (qCurlywedgeVal q ⊤) := by
  ext x
  rw [mem_ker_qCurlywedgeQuot_iff, LieIdeal.mem_comap, qCurlywedgeVal_apply,
    mem_qExteriorInclIdeal_iff]

/-- At `q = 0`, `qCurlywedgeMap 0 H` and `qCurlywedgeQuot 0 H` form an exact sequence
(`\label{propE1}` at `q = 0`). -/
theorem exact_qCurlywedgeMap_qCurlywedgeQuot_zero (H : LieIdeal R L) :
    Function.Exact (qCurlywedgeMap 0 H) (qCurlywedgeQuot 0 H) := by
  intro x
  rw [← LieHom.mem_ker, mem_ker_qCurlywedgeQuot_iff, LieHom.mem_range, Set.mem_range]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨⟨w, qCurlywedge_zero (R := R) (L := L) (H := H) ▸ trivial⟩, Subtype.ext ?_⟩
    rw [coe_qCurlywedgeMap_apply]
    exact hw
  · rintro ⟨w, rfl⟩
    exact ⟨(w : QExterior R 0 L H), (coe_qCurlywedgeMap_apply 0 H w).symm⟩

private def heisenbergDetZMod4 (u v : TauCeti.heisenberg ℤ) : ZMod 4 :=
  ((((u : Matrix (Fin 3) (Fin 3) ℤ) 0 1 * (v : Matrix (Fin 3) (Fin 3) ℤ) 1 2 -
    (v : Matrix (Fin 3) (Fin 3) ℤ) 0 1 * (u : Matrix (Fin 3) (Fin 3) ℤ) 1 2 : ℤ) : ZMod 4))

private lemma heisenbergDetZMod4_lie_left (a b c : TauCeti.heisenberg ℤ) :
    heisenbergDetZMod4 ⁅a, b⁆ c = 0 := by
  rw [TauCeti.lie_eq_smul_heisenbergZ]
  simp [heisenbergDetZMod4]

private lemma heisenbergDetZMod4_lie_right (a b c : TauCeti.heisenberg ℤ) :
    heisenbergDetZMod4 a ⁅b, c⁆ = 0 := by
  rw [TauCeti.lie_eq_smul_heisenbergZ]
  simp [heisenbergDetZMod4]

private noncomputable def heisenbergQExtToZMod4 :
    QExterior ℤ 2 (TauCeti.heisenberg ℤ) ⊤ →ₗ⁅ℤ⁆ AbelianLie (ZMod 4) :=
  let fw : (⊤ : LieIdeal ℤ (TauCeti.heisenberg ℤ)) → TauCeti.heisenberg ℤ →
      AbelianLie (ZMod 4) :=
    fun u v ↦ ⟨heisenbergDetZMod4 u.1 v⟩
  let fbrace : (⊤ : LieIdeal ℤ (TauCeti.heisenberg ℤ)) → AbelianLie (ZMod 4) :=
    fun u ↦ ⟨((2 * (u.1 : Matrix (Fin 3) (Fin 3) ℤ) 0 2 : ℤ) : ZMod 4)⟩
  qExteriorLift fw fbrace
    (fun r h g ↦ AbelianLie.ext <| by
      change r • heisenbergDetZMod4 h.1 g = heisenbergDetZMod4 (r • h.1) g
      simp only [heisenbergDetZMod4, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]
      simp only [zsmul_eq_mul]
      push_cast
      ring)
    (fun r h g ↦ AbelianLie.ext <| by
      change r • heisenbergDetZMod4 h.1 g = heisenbergDetZMod4 h.1 (r • g)
      simp only [heisenbergDetZMod4, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]
      simp only [zsmul_eq_mul]
      push_cast
      ring)
    (fun h h' g ↦ AbelianLie.ext <| by
      change heisenbergDetZMod4 (h.1 + h'.1) g =
        heisenbergDetZMod4 h.1 g + heisenbergDetZMod4 h'.1 g
      simp only [heisenbergDetZMod4, AddMemClass.coe_add, Matrix.add_apply]
      push_cast
      ring)
    (fun h g g' ↦ AbelianLie.ext <| by
      change heisenbergDetZMod4 h.1 (g + g') =
        heisenbergDetZMod4 h.1 g + heisenbergDetZMod4 h.1 g'
      simp only [heisenbergDetZMod4, AddMemClass.coe_add, Matrix.add_apply]
      push_cast
      ring)
    (fun h h' g ↦ AbelianLie.ext <| by
      change heisenbergDetZMod4 ⁅h.1, h'.1⁆ g =
        heisenbergDetZMod4 h.1 ⁅h'.1, g⁆ - heisenbergDetZMod4 h'.1 ⁅h.1, g⁆
      rw [heisenbergDetZMod4_lie_left, heisenbergDetZMod4_lie_right,
        heisenbergDetZMod4_lie_right, sub_zero])
    (fun h g g' ↦ AbelianLie.ext <| by
      change heisenbergDetZMod4 h.1 ⁅g, g'⁆ =
        heisenbergDetZMod4 ⁅g', h.1⁆ g - heisenbergDetZMod4 ⁅g, h.1⁆ g'
      rw [heisenbergDetZMod4_lie_right, heisenbergDetZMod4_lie_left,
        heisenbergDetZMod4_lie_left, sub_zero])
    (fun h h' g g' ↦ AbelianLie.ext <| by
      change (0 : ZMod 4) = heisenbergDetZMod4 ⁅h.1, g⁆ ⁅h'.1, g'⁆
      rw [heisenbergDetZMod4_lie_left])
    (fun _ h' h g ↦ AbelianLie.ext <| by
      change (0 : ZMod 4) =
        heisenbergDetZMod4 ⁅(2 : ℕ) • h'.1, h.1⁆ g + heisenbergDetZMod4 h.1 ⁅(2 : ℕ) • h'.1, g⁆
      rw [heisenbergDetZMod4_lie_left, heisenbergDetZMod4_lie_right, add_zero])
    (fun _ r r' h h' ↦ AbelianLie.ext <| by
      change ((2 * ((r • h.1 + r' • h'.1 : TauCeti.heisenberg ℤ) :
          Matrix (Fin 3) (Fin 3) ℤ) 0 2 : ℤ) : ZMod 4) =
        r • ((2 * (h.1 : Matrix (Fin 3) (Fin 3) ℤ) 0 2 : ℤ) : ZMod 4) +
          r' • ((2 * (h'.1 : Matrix (Fin 3) (Fin 3) ℤ) 0 2 : ℤ) : ZMod 4)
      simp only [AddMemClass.coe_add, SetLike.val_smul, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]
      simp only [zsmul_eq_mul]
      push_cast
      ring)
    (fun _ h h' ↦ AbelianLie.ext <| by
      change (0 : ZMod 4) = heisenbergDetZMod4 ((2 : ℕ) • h.1) ((2 : ℕ) • h'.1)
      simp only [heisenbergDetZMod4, ← Nat.cast_smul_eq_nsmul ℤ, SetLike.val_smul,
        Matrix.smul_apply, smul_eq_mul]
      have h4 : (4 : ZMod 4) = 0 := by decide
      calc (0 : ZMod 4)
          = (4 : ZMod 4) * (((h.1 : Matrix (Fin 3) (Fin 3) ℤ) 0 1 : ZMod 4) *
              ((h'.1 : Matrix (Fin 3) (Fin 3) ℤ) 1 2) -
              ((h'.1 : Matrix (Fin 3) (Fin 3) ℤ) 0 1) *
              ((h.1 : Matrix (Fin 3) (Fin 3) ℤ) 1 2)) := by rw [h4, zero_mul]
        _ = _ := by push_cast; ring)
    (fun _ h g ↦ AbelianLie.ext <| by
      change ((2 * ((⁅(h : TauCeti.heisenberg ℤ), g⁆ : TauCeti.heisenberg ℤ) :
          Matrix (Fin 3) (Fin 3) ℤ) 0 2 : ℤ) : ZMod 4) =
        (2 : ℕ) • heisenbergDetZMod4 h.1 g
      rw [TauCeti.lie_eq_smul_heisenbergZ]
      simp only [heisenbergDetZMod4, SetLike.val_smul, TauCeti.coe_heisenbergZ,
        Matrix.smul_apply, Matrix.single_apply_same, smul_eq_mul, mul_one, nsmul_eq_mul]
      push_cast
      ring)
    (fun h ↦ AbelianLie.ext <| by
      change heisenbergDetZMod4 h.1 h.1 = 0
      simp [heisenbergDetZMod4])

private lemma heisenbergQExtToZMod4_wedge (h : (⊤ : LieIdeal ℤ (TauCeti.heisenberg ℤ)))
    (g : TauCeti.heisenberg ℤ) :
    heisenbergQExtToZMod4 (wedge 2 h g) = ⟨heisenbergDetZMod4 h.1 g⟩ :=
  qExteriorLift_wedge _ _ _ _ _ _ _ _ _ _ _ _ _ _ h g

private lemma heisenbergQExtToZMod4_map_qCurlywedge_eq_zero
    (w : qCurlywedge ℤ 2 (TauCeti.heisenberg ℤ) (center ℤ (TauCeti.heisenberg ℤ))) :
    heisenbergQExtToZMod4
      (qCurlywedgeMap 2 (center ℤ (TauCeti.heisenberg ℤ)) w :
        QExterior ℤ 2 (TauCeti.heisenberg ℤ) ⊤) = 0 := by
  induction w using qCurlywedge.induction_on with
  | wedge_mem h g =>
    have hmap : (qCurlywedgeMap 2 (center ℤ (TauCeti.heisenberg ℤ))
          ⟨wedge 2 h g, wedge_mem_qCurlywedge h g⟩ :
        QExterior ℤ 2 (TauCeti.heisenberg ℤ) ⊤) =
        wedge 2 ⟨(h : TauCeti.heisenberg ℤ), LieSubmodule.mem_top _⟩ g := by
      rw [qCurlywedgeMap_wedge]
    rw [hmap, heisenbergQExtToZMod4_wedge]
    have hh : (h : TauCeti.heisenberg ℤ) ∈
        (center ℤ (TauCeti.heisenberg ℤ)).toSubmodule := h.2
    rw [TauCeti.center_heisenberg_toSubmodule_eq_span_heisenbergZ,
      Submodule.mem_span_singleton] at hh
    obtain ⟨c, hc⟩ := hh
    apply AbelianLie.ext
    change heisenbergDetZMod4 (h : TauCeti.heisenberg ℤ) g = 0
    rw [← hc]
    simp [heisenbergDetZMod4]
  | zero_mem =>
    rw [map_zero, ZeroMemClass.coe_zero, map_zero]
  | add_mem a b ha hb =>
    rw [map_add, LieSubmodule.coe_add, map_add, ha, hb, add_zero]
  | smul_mem r a ha =>
    rw [map_smul, SetLike.val_smul, map_smul, ha, smul_zero]

private noncomputable def heisenbergCounterexampleElem :
    qCurlywedge ℤ 2 (TauCeti.heisenberg ℤ) ⊤ :=
  (2 : ℕ) • ⟨wedge 2 ⟨TauCeti.heisenbergX ℤ, LieSubmodule.mem_top _⟩ (TauCeti.heisenbergY ℤ),
    wedge_mem_qCurlywedge _ _⟩

private lemma heisenbergCounterexampleElem_coe :
    (heisenbergCounterexampleElem : QExterior ℤ 2 (TauCeti.heisenberg ℤ) ⊤) =
      (2 : ℕ) • wedge 2 ⟨TauCeti.heisenbergX ℤ, LieSubmodule.mem_top _⟩
        (TauCeti.heisenbergY ℤ) := by
  dsimp [heisenbergCounterexampleElem]

private lemma qCurlywedgeQuot_nsmul_wedge_eq_zero (q : ℕ) (H : LieIdeal R L) {x y : L}
    (hxy : ⁅x, y⁆ ∈ H) :
    qCurlywedgeQuot (R := R) q H
      (q • ⟨wedge q ⟨x, LieSubmodule.mem_top _⟩ y, wedge_mem_qCurlywedge _ _⟩) = 0 := by
  apply Subtype.ext
  rw [coe_qCurlywedgeQuot_apply, ZeroMemClass.coe_zero, ← qCurlywedgeVal_apply, map_nsmul]
  change qExteriorQuot q H (q • wedge q ⟨x, LieSubmodule.mem_top _⟩ y) = 0
  rw [map_nsmul, qExteriorQuot_wedge]
  have hbr : (⟨⁅((⟨H.mkQ x, LieSubmodule.mem_top _⟩ : (⊤ : LieIdeal R (L ⧸ H))) : L ⧸ H),
        H.mkQ y⁆, lie_mem_left R (L ⧸ H) ⊤ _ _ trivial⟩ : (⊤ : LieIdeal R (L ⧸ H))) = 0 := by
    apply Subtype.ext
    change ⁅H.mkQ x, H.mkQ y⁆ = 0
    rw [← LieHom.map_lie, LieIdeal.mkQ_eq_zero]
    exact hxy
  rw [← qBraceExt_lie ⟨H.mkQ x, LieSubmodule.mem_top _⟩ (H.mkQ y), hbr, qBraceExt_zero]

private lemma heisenbergCounterexampleElem_mem_ker :
    qCurlywedgeQuot 2 (center ℤ (TauCeti.heisenberg ℤ))
      heisenbergCounterexampleElem = 0 :=
  qCurlywedgeQuot_nsmul_wedge_eq_zero 2 (center ℤ (TauCeti.heisenberg ℤ))
    (by rw [TauCeti.lie_heisenbergX_heisenbergY]; exact heisenbergZ_mem_center_heisenberg ℤ)

/-- Counterexample refuting literal middle exactness of `\label{propE1}` for `q > 0`: at
`R = ℤ`, `q = 2`, `L = TauCeti.heisenberg ℤ`, and `H = center ℤ L`, `2 • (x ∧ y)` belongs to
`(qCurlywedgeQuot 2 H).ker` without lying in `(qCurlywedgeMap 2 H).range`. -/
theorem not_exact_propE1_heisenberg_int_two :
    ¬ Function.Exact
        (qCurlywedgeMap (R := ℤ) (L := TauCeti.heisenberg ℤ) 2
          (center ℤ (TauCeti.heisenberg ℤ)))
        (qCurlywedgeQuot (R := ℤ) (L := TauCeti.heisenberg ℤ) 2
          (center ℤ (TauCeti.heisenberg ℤ))) := by
  intro hex
  obtain ⟨z, hz⟩ :=
    (hex heisenbergCounterexampleElem).mp heisenbergCounterexampleElem_mem_ker
  have hzero := heisenbergQExtToZMod4_map_qCurlywedge_eq_zero z
  rw [hz, heisenbergCounterexampleElem_coe, map_nsmul] at hzero
  have hval : (2 : ℕ) • heisenbergQExtToZMod4
      (wedge 2 ⟨TauCeti.heisenbergX ℤ, LieSubmodule.mem_top _⟩
        (TauCeti.heisenbergY ℤ)) = ⟨(2 : ZMod 4)⟩ := by
    rw [heisenbergQExtToZMod4_wedge]
    apply AbelianLie.ext
    change (2 : ℕ) • heisenbergDetZMod4 (TauCeti.heisenbergX ℤ) (TauCeti.heisenbergY ℤ) = 2
    simp [heisenbergDetZMod4, TauCeti.coe_heisenbergX, TauCeti.coe_heisenbergY]
  rw [hval] at hzero
  exact (by decide : (2 : ZMod 4) ≠ 0) (congrArg AbelianLie.val hzero)

end PropE1

/-! ### 3. Free Lie algebras and induced $q$-central extensions (`lemmaE1`, `lemmaE2`) -/

section LemmaE1AndLemmaE2

variable {R : Type uR} [CommRing R] {q : ℕ}

/-- **Lemma (`\label{lemmaE1}`)**: when `q = 0` or `R` is `q`-torsion-free, for any free Lie
algebra `F`, `xiExterior R q F ⊤` restricts to an isomorphism
`qCurlywedge R q F ⊤ ≃ₗ⁅R⁆ derivedSeries R F 1`. -/
noncomputable def freeQCurlywedgeEquivDerivedSeries (hq : q = 0 ∨ IsQTorsionFree R q)
    {F : Type uF} [LieRing F] [LieAlgebra R F] [IsFreeLieAlgebra R F] :
    qCurlywedge R q F ⊤ ≃ₗ⁅R⁆ derivedSeries R F 1 :=
  let hmem : ∀ y : qCurlywedge R q F ⊤,
      xiExterior R q F ⊤ (y : QExterior R q F ⊤) ∈ derivedSeries R F 1 := fun y ↦ by
    induction y using qCurlywedge.induction_on with
    | wedge_mem h g =>
      change xiExterior R q F ⊤ (wedge q h g) ∈ derivedSeries R F 1
      rw [xiExterior_wedge]
      exact lie_mem_derivedSeries_one (h : F) g
    | zero_mem => simp
    | add_mem _ _ ih₁ ih₂ =>
      rw [LieSubmodule.coe_add, map_add]
      exact (derivedSeries R F 1).add_mem ih₁ ih₂
    | smul_mem r _ ih =>
      rw [SetLike.val_smul, map_smul]
      exact (derivedSeries R F 1).smul_mem r ih
  let φ : qCurlywedge R q F ⊤ →ₗ⁅R⁆ derivedSeries R F 1 :=
    { toFun := fun y ↦ ⟨xiExterior R q F ⊤ (y : QExterior R q F ⊤), hmem y⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
      map_lie' := Subtype.ext (LieHom.map_lie _ _ _) }
  LieEquiv.ofBijective φ
    ⟨fun _ _ h ↦ Subtype.ext
        (xiExterior_injective_of_isFreeLieAlgebra hq (congrArg Subtype.val h)),
      fun ⟨d, hd⟩ ↦ by
        have hd' : d ∈ (derivedSeries R F 1).toSubmodule := hd
        rw [show (derivedSeries R F 1).toSubmodule = ↑(derivedSeries R F 1) from rfl,
          coe_derivedSeries_one_eq] at hd'
        induction hd' using Submodule.span_induction with
        | mem _ hx =>
          rcases hx with ⟨a, b, rfl⟩
          exact ⟨⟨wedge q ⟨a, trivial⟩ b, wedge_mem_qCurlywedge _ _⟩,
            Subtype.ext (xiExterior_wedge _ _)⟩
        | zero => exact ⟨0, map_zero _⟩
        | add u v hu hv ihu ihv =>
          have hu' : u ∈ derivedSeries R F 1 := by
            rw [← LieSubmodule.mem_toSubmodule,
              show (derivedSeries R F 1).toSubmodule = ↑(derivedSeries R F 1) from rfl,
              coe_derivedSeries_one_eq]
            exact hu
          have hv' : v ∈ derivedSeries R F 1 := by
            rw [← LieSubmodule.mem_toSubmodule,
              show (derivedSeries R F 1).toSubmodule = ↑(derivedSeries R F 1) from rfl,
              coe_derivedSeries_one_eq]
            exact hv
          obtain ⟨y₁, hy₁⟩ := ihu hu'
          obtain ⟨y₂, hy₂⟩ := ihv hv'
          exact ⟨y₁ + y₂, by rw [map_add, hy₁, hy₂]; rfl⟩
        | smul r u hu ihu =>
          have hu' : u ∈ derivedSeries R F 1 := by
            rw [← LieSubmodule.mem_toSubmodule,
              show (derivedSeries R F 1).toSubmodule = ↑(derivedSeries R F 1) from rfl,
              coe_derivedSeries_one_eq]
            exact hu
          obtain ⟨y₁, hy₁⟩ := ihu hu'
          exact ⟨r • y₁, by rw [map_smul, hy₁]; rfl⟩⟩

@[simp, grind =]
theorem coe_freeQCurlywedgeEquivDerivedSeries_apply (hq : q = 0 ∨ IsQTorsionFree R q)
    {F : Type uF} [LieRing F] [LieAlgebra R F] [IsFreeLieAlgebra R F]
    (y : qCurlywedge R q F ⊤) :
    (freeQCurlywedgeEquivDerivedSeries hq y : F) = xiExterior R q F ⊤ (y : QExterior R q F ⊤) := by
  rfl

@[simp, grind =]
theorem freeQCurlywedgeEquivDerivedSeries_wedge (hq : q = 0 ∨ IsQTorsionFree R q)
    {F : Type uF} [LieRing F] [LieAlgebra R F] [IsFreeLieAlgebra R F] (x y : F) :
    freeQCurlywedgeEquivDerivedSeries hq ⟨wedge q ⟨x, trivial⟩ y, wedge_mem_qCurlywedge _ _⟩ =
      ⟨⁅x, y⁆, lie_mem_derivedSeries_one x y⟩ :=
  Subtype.ext (xiExterior_wedge ⟨x, trivial⟩ y)

@[simp, grind =]
theorem freeQCurlywedgeEquivDerivedSeries_symm_bracket (hq : q = 0 ∨ IsQTorsionFree R q)
    {F : Type uF} [LieRing F] [LieAlgebra R F] [IsFreeLieAlgebra R F] (x y : F) :
    (freeQCurlywedgeEquivDerivedSeries hq).symm ⟨⁅x, y⁆, lie_mem_derivedSeries_one x y⟩ =
      ⟨wedge q ⟨x, trivial⟩ y, wedge_mem_qCurlywedge _ _⟩ := by
  apply (freeQCurlywedgeEquivDerivedSeries hq).injective
  simp

/-- The derived ideal `derivedSeries R L 1` is contained in `qHash R q L ⊤`. -/
theorem derivedSeries_one_le_qHash_top {L : Type uL} [LieRing L] [LieAlgebra R L] :
    derivedSeries R L 1 ≤ qHash R q L ⊤ := by
  rw [← LieSubmodule.toSubmodule_le_toSubmodule,
    show (derivedSeries R L 1).toSubmodule = ↑(derivedSeries R L 1) from rfl,
    coe_derivedSeries_one_eq, Submodule.span_le]
  rintro _ ⟨a, b, rfl⟩
  exact lie_mem_qHash ⟨a, trivial⟩ b

/-- **Lemma (`\label{lemmaE2}`)**: when `q = 0` or `R` is `q`-torsion-free, for any free
presentation `π : F →ₗ⁅R⁆ L` (`hπ : Function.Surjective π`), there is a natural Lie algebra
isomorphism `derivedSeries R (inducedQCentralQuot q π) 1 ≃ₗ⁅R⁆ qCurlywedge R q L ⊤` sending
`⁅c₁, c₂⁆ ↦ wedge q ⟨inducedQCentralProj q π c₁, trivial⟩ (inducedQCentralProj q π c₂)`. -/
noncomputable def derivedSeries_inducedQCentralQuot_equiv_qCurlywedge
    (hq : q = 0 ∨ IsQTorsionFree R q) {L : Type uL} [LieRing L] [LieAlgebra R L]
    {F : Type uF} [LieRing F] [LieAlgebra R F] [IsFreeLieAlgebra R F]
    (π : F →ₗ⁅R⁆ L) (hπ : Function.Surjective π) :
    derivedSeries R (inducedQCentralQuot q π) 1 ≃ₗ⁅R⁆ qCurlywedge R q L ⊤ :=
  let C := inducedQCentralQuot q π
  let Φ := qHashInducedEquivQExterior hq π hπ
  let hmem_fwd : ∀ d : derivedSeries R C 1,
      Φ ⟨d.1, derivedSeries_one_le_qHash_top d.2⟩ ∈ qCurlywedge R q L ⊤ := by
    rintro ⟨d, hd⟩
    have hd' : d ∈ (derivedSeries R C 1).toSubmodule := hd
    rw [show (derivedSeries R C 1).toSubmodule = ↑(derivedSeries R C 1) from rfl,
      coe_derivedSeries_one_eq] at hd'
    induction hd' using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨c₁, c₂, rfl⟩
      rw [qHashInducedEquivQExterior_bracket hq π hπ c₁ c₂]
      exact wedge_mem_qCurlywedge _ _
    | zero =>
      change Φ 0 ∈ qCurlywedge R q L ⊤
      rw [map_zero]
      exact (qCurlywedge R q L ⊤).zero_mem
    | add u v hu hv ihu ihv =>
      have hu' : u ∈ derivedSeries R C 1 := by
        rw [← LieSubmodule.mem_toSubmodule,
          show (derivedSeries R C 1).toSubmodule = ↑(derivedSeries R C 1) from rfl,
          coe_derivedSeries_one_eq]
        exact hu
      have hv' : v ∈ derivedSeries R C 1 := by
        rw [← LieSubmodule.mem_toSubmodule,
          show (derivedSeries R C 1).toSubmodule = ↑(derivedSeries R C 1) from rfl,
          coe_derivedSeries_one_eq]
        exact hv
      rw [show (⟨(⟨u + v, (derivedSeries R C 1).add_mem hu' hv'⟩ : derivedSeries R C 1).1,
            derivedSeries_one_le_qHash_top ((derivedSeries R C 1).add_mem hu' hv')⟩ :
            qHash R q C ⊤) =
          ⟨u, derivedSeries_one_le_qHash_top hu'⟩ +
            ⟨v, derivedSeries_one_le_qHash_top hv'⟩ from rfl,
        map_add]
      exact (qCurlywedge R q L ⊤).add_mem (ihu hu') (ihv hv')
    | smul r u hu ihu =>
      have hu' : u ∈ derivedSeries R C 1 := by
        rw [← LieSubmodule.mem_toSubmodule,
          show (derivedSeries R C 1).toSubmodule = ↑(derivedSeries R C 1) from rfl,
          coe_derivedSeries_one_eq]
        exact hu
      rw [show (⟨(⟨r • u, (derivedSeries R C 1).smul_mem r hu'⟩ : derivedSeries R C 1).1,
            derivedSeries_one_le_qHash_top ((derivedSeries R C 1).smul_mem r hu')⟩ :
            qHash R q C ⊤) =
          r • ⟨u, derivedSeries_one_le_qHash_top hu'⟩ from rfl,
        map_smul]
      exact (qCurlywedge R q L ⊤).smul_mem r (ihu hu')
  let hmem_bwd : ∀ y : qCurlywedge R q L ⊤,
      (Φ.symm (y : QExterior R q L ⊤) : C) ∈ derivedSeries R C 1 := fun y ↦ by
    induction y using qCurlywedge.induction_on with
    | wedge_mem h g =>
      obtain ⟨c₁, hc₁⟩ := inducedQCentralProj_surjective q π hπ (h : L)
      obtain ⟨c₂, hc₂⟩ := inducedQCentralProj_surjective q π hπ g
      have hh : h = ⟨inducedQCentralProj q π c₁, trivial⟩ := Subtype.ext hc₁.symm
      change (Φ.symm (wedge q h g) : C) ∈ derivedSeries R C 1
      rw [hh, ← hc₂, qHashInducedEquivQExterior_symm_wedge hq π hπ c₁ c₂]
      exact lie_mem_derivedSeries_one c₁ c₂
    | zero_mem =>
      change (Φ.symm 0 : C) ∈ derivedSeries R C 1
      rw [map_zero]
      exact (derivedSeries R C 1).zero_mem
    | add_mem a b ha hb =>
      change (Φ.symm ((a : QExterior R q L ⊤) + b) : C) ∈ derivedSeries R C 1
      rw [map_add]
      exact (derivedSeries R C 1).add_mem ha hb
    | smul_mem r a ha =>
      change (Φ.symm (r • (a : QExterior R q L ⊤)) : C) ∈ derivedSeries R C 1
      rw [map_smul]
      exact (derivedSeries R C 1).smul_mem r ha
  { toFun := fun d ↦ ⟨Φ ⟨d.1, derivedSeries_one_le_qHash_top d.2⟩, hmem_fwd d⟩
    invFun := fun y ↦ ⟨(Φ.symm (y : QExterior R q L ⊤) : C), hmem_bwd y⟩
    map_add' := fun x y ↦ Subtype.ext
      (map_add Φ ⟨x.1, derivedSeries_one_le_qHash_top x.2⟩
        ⟨y.1, derivedSeries_one_le_qHash_top y.2⟩)
    map_smul' := fun r x ↦ Subtype.ext
      (map_smul Φ r ⟨x.1, derivedSeries_one_le_qHash_top x.2⟩)
    map_lie' := fun {x y} ↦ Subtype.ext
      (Φ.map_lie ⟨x.1, derivedSeries_one_le_qHash_top x.2⟩
        ⟨y.1, derivedSeries_one_le_qHash_top y.2⟩)
    left_inv := fun d ↦ Subtype.ext (by
      change (Φ.symm (Φ ⟨d.1, derivedSeries_one_le_qHash_top d.2⟩) : C) = d.1
      rw [Φ.symm_apply_apply])
    right_inv := fun y ↦ Subtype.ext (Φ.apply_symm_apply (y : QExterior R q L ⊤)) }

@[simp, grind =]
theorem coe_derivedSeries_inducedQCentralQuot_equiv_qCurlywedge_apply
    (hq : q = 0 ∨ IsQTorsionFree R q) {L : Type uL} [LieRing L] [LieAlgebra R L]
    {F : Type uF} [LieRing F] [LieAlgebra R F] [IsFreeLieAlgebra R F]
    (π : F →ₗ⁅R⁆ L) (hπ : Function.Surjective π)
    (d : derivedSeries R (inducedQCentralQuot q π) 1) :
    (derivedSeries_inducedQCentralQuot_equiv_qCurlywedge hq π hπ d : QExterior R q L ⊤) =
      qHashInducedEquivQExterior hq π hπ ⟨d.1, derivedSeries_one_le_qHash_top d.2⟩ := by
  rfl

@[simp, grind =]
theorem derivedSeries_inducedQCentralQuot_equiv_qCurlywedge_bracket
    (hq : q = 0 ∨ IsQTorsionFree R q) {L : Type uL} [LieRing L] [LieAlgebra R L]
    {F : Type uF} [LieRing F] [LieAlgebra R F] [IsFreeLieAlgebra R F]
    (π : F →ₗ⁅R⁆ L) (hπ : Function.Surjective π) (c₁ c₂ : inducedQCentralQuot q π) :
    derivedSeries_inducedQCentralQuot_equiv_qCurlywedge hq π hπ
        ⟨⁅c₁, c₂⁆, lie_mem_derivedSeries_one c₁ c₂⟩ =
      ⟨wedge q ⟨inducedQCentralProj q π c₁, LieSubmodule.mem_top _⟩
        (inducedQCentralProj q π c₂), wedge_mem_qCurlywedge _ _⟩ :=
  Subtype.ext (qHashInducedEquivQExterior_bracket hq π hπ c₁ c₂)

@[simp, grind =]
theorem derivedSeries_inducedQCentralQuot_equiv_qCurlywedge_symm_wedge
    (hq : q = 0 ∨ IsQTorsionFree R q) {L : Type uL} [LieRing L] [LieAlgebra R L]
    {F : Type uF} [LieRing F] [LieAlgebra R F] [IsFreeLieAlgebra R F]
    (π : F →ₗ⁅R⁆ L) (hπ : Function.Surjective π) (c₁ c₂ : inducedQCentralQuot q π) :
    (derivedSeries_inducedQCentralQuot_equiv_qCurlywedge hq π hπ).symm
        ⟨wedge q ⟨inducedQCentralProj q π c₁, LieSubmodule.mem_top _⟩
          (inducedQCentralProj q π c₂), wedge_mem_qCurlywedge _ _⟩ =
      ⟨⁅c₁, c₂⁆, lie_mem_derivedSeries_one c₁ c₂⟩ := by
  apply (derivedSeries_inducedQCentralQuot_equiv_qCurlywedge hq π hπ).injective
  simp

end LemmaE1AndLemmaE2

/-! ### 4. Ellis centers, Remark, `corE1`, and `theoremE1` -/

section EllisCenters

variable (R : Type uR) [CommRing R] (q : ℕ)
variable (L : Type uL) [LieRing L] [LieAlgebra R L]

/-- The Ellis `q`-tensor center `Z^⊠_q(L) = {g ∈ L | ∀ x : L, g ⊗ x = 0}` of an `R`-Lie
algebra `L`, as a Lie ideal. -/
def qBoxCenter : LieIdeal R L where
  carrier := {g : L | ∀ x : L, tm q (⟨g, trivial⟩ : (⊤ : LieIdeal R L)) x = (0 : QTensor R q L ⊤)}
  zero_mem' x := tm_zero_left x
  add_mem' {a b} ha hb x := by
    change tm q ((⟨a, trivial⟩ : (⊤ : LieIdeal R L)) + ⟨b, trivial⟩) x = 0
    rw [t2, ha x, hb x, add_zero]
  smul_mem' r a ha x := by
    change tm q (r • (⟨a, trivial⟩ : (⊤ : LieIdeal R L))) x = 0
    rw [← t1a, ha x, smul_zero]
  lie_mem {y g} hg := by
    have h0 : ⁅y, g⁆ = 0 := by
      rw [← lie_skew, ← xiTensor_tm (R := R) (q := q) (L := L) (H := ⊤) ⟨g, trivial⟩ y,
        hg y, map_zero, neg_zero]
    rw [Set.mem_ofPred_eq, h0]
    exact fun x ↦ tm_zero_left x

/-- The Ellis `q`-exterior center `Z^⋎_q(L) = {g ∈ L | ∀ x : L, g ∧ x = 0}` of an `R`-Lie
algebra `L`, as a Lie ideal. -/
def qCurlywedgeCenter : LieIdeal R L where
  carrier :=
    {g : L | ∀ x : L, wedge q (⟨g, trivial⟩ : (⊤ : LieIdeal R L)) x = (0 : QExterior R q L ⊤)}
  zero_mem' x := wedge_zero_left x
  add_mem' {a b} ha hb x := by
    change wedge q ((⟨a, trivial⟩ : (⊤ : LieIdeal R L)) + ⟨b, trivial⟩) x = 0
    rw [wedge_add_left, ha x, hb x, add_zero]
  smul_mem' r a ha x := by
    change wedge q (r • (⟨a, trivial⟩ : (⊤ : LieIdeal R L))) x = 0
    rw [wedge_smul_left, ha x, smul_zero]
  lie_mem {y g} hg := by
    have h0 : ⁅y, g⁆ = 0 := by
      rw [← lie_skew, ← xiExterior_wedge (R := R) (q := q) (L := L) (H := ⊤) ⟨g, trivial⟩ y,
        hg y, map_zero, neg_zero]
    rw [Set.mem_ofPred_eq, h0]
    exact fun x ↦ wedge_zero_left x

variable {R q L}

@[simp, grind =]
theorem mem_qBoxCenter_iff {g : L} :
    g ∈ qBoxCenter R q L ↔
      ∀ x : L, tm q (⟨g, trivial⟩ : (⊤ : LieIdeal R L)) x = (0 : QTensor R q L ⊤) :=
  Iff.rfl

@[simp, grind =]
theorem mem_qCurlywedgeCenter_iff {g : L} :
    g ∈ qCurlywedgeCenter R q L ↔
      ∀ x : L, wedge q (⟨g, trivial⟩ : (⊤ : LieIdeal R L)) x = (0 : QExterior R q L ⊤) :=
  Iff.rfl

variable (R q L)

/-- The Ellis `q`-tensor center is contained in the Ellis `q`-exterior center. -/
theorem qBoxCenter_le_qCurlywedgeCenter : qBoxCenter R q L ≤ qCurlywedgeCenter R q L := by
  intro g hg x
  rw [← qExteriorMk_tm, hg x, map_zero]

/-- The Ellis `q`-exterior center is contained in the center. -/
theorem qCurlywedgeCenter_le_center : qCurlywedgeCenter R q L ≤ center R L := by
  intro g hg y
  rw [← lie_skew, ← xiExterior_wedge (R := R) (q := q) (L := L) (H := ⊤) ⟨g, trivial⟩ y,
    hg y, map_zero, neg_zero]

/-- The Ellis `q`-tensor center is contained in the center. -/
theorem qBoxCenter_le_center : qBoxCenter R q L ≤ center R L :=
  (qBoxCenter_le_qCurlywedgeCenter R q L).trans (qCurlywedgeCenter_le_center R q L)

/-- The `q`-tensor center is contained in the Ellis `q`-tensor center. -/
theorem qTensorCenter_le_qBoxCenter : qTensorCenter R q L ≤ qBoxCenter R q L :=
  fun _ hg ↦ (mem_qTensorCenter_iff.mp hg).2

/-- The `q`-exterior center is contained in the Ellis `q`-exterior center. -/
theorem qExteriorCenter_le_qCurlywedgeCenter : qExteriorCenter R q L ≤ qCurlywedgeCenter R q L :=
  fun _ hg ↦ (mem_qExteriorCenter_iff.mp hg).2

/-- At `q = 0`, the `0`-tensor center and the Ellis `0`-tensor center coincide. -/
@[simp, grind =]
theorem qBoxCenter_zero : qBoxCenter R 0 L = qTensorCenter R 0 L := by
  ext g
  simp [mem_qBoxCenter_iff, mem_qTensorCenter_iff]

/-- At `q = 0`, the `0`-exterior center and the Ellis `0`-exterior center coincide. -/
@[simp, grind =]
theorem qCurlywedgeCenter_zero : qCurlywedgeCenter R 0 L = qExteriorCenter R 0 L := by
  ext g
  simp [mem_qCurlywedgeCenter_iff, mem_qExteriorCenter_iff]

end EllisCenters

/-- On `AbelianLie R`, the Ellis `q`-exterior center is the whole Lie algebra for every `q : ℕ`. -/
theorem qCurlywedgeCenter_abelianLie_eq_top (R : Type uR) [CommRing R] (q : ℕ) :
    qCurlywedgeCenter R q (AbelianLie R) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨a⟩ _ ⟨b⟩
  have ha : (⟨a⟩ : AbelianLie R) = a • (⟨1⟩ : AbelianLie R) :=
    AbelianLie.ext (by change a = a • (1 : R); simp [smul_eq_mul])
  have hb : (⟨b⟩ : AbelianLie R) = b • (⟨1⟩ : AbelianLie R) :=
    AbelianLie.ext (by change b = b • (1 : R); simp [smul_eq_mul])
  rw [show (⟨⟨a⟩, trivial⟩ : (⊤ : LieIdeal R (AbelianLie R))) =
      a • ⟨⟨1⟩, trivial⟩ from Subtype.ext ha,
    hb, wedge_smul_left, wedge_smul_right, wedge_self_eq_zero, smul_zero, smul_zero]

/-- For every `0 < q`, the `q`-exterior center of `AbelianLie R` vanishes. -/
theorem qExteriorCenter_abelianLie_eq_bot_of_pos (R : Type uR) [CommRing R] {q : ℕ}
    (hq : 0 < q) : qExteriorCenter R q (AbelianLie R) = ⊥ := by
  rw [LieSubmodule.eq_bot_iff]
  intro g hg
  have hbr : qBraceExt q (⟨g, trivial⟩ : (⊤ : LieIdeal R (AbelianLie R))) = 0 :=
    (mem_qExteriorCenter_iff.mp hg).1
  have he := congrArg (fun p ↦ p.1)
    (congrArg (qExteriorAbelianEquiv (R := R) (q := q) (L := AbelianLie R) hq) hbr)
  simpa [qExteriorAbelianEquiv_qBraceExt] using he

/-- When `R` is nontrivial and `q`-torsion-free, the `q`-exterior center of `AbelianLie R`
vanishes (`Remark` at `ll. 882–885`). -/
theorem qExteriorCenter_abelianLie_eq_bot {R : Type uR} [CommRing R] [Nontrivial R] {q : ℕ}
    (hq : IsQTorsionFree R q) : qExteriorCenter R q (AbelianLie R) = ⊥ :=
  qExteriorCenter_abelianLie_eq_bot_of_pos R (pos_of_isQTorsionFree hq)

/-- When `R` is nontrivial and `q`-torsion-free, `qExteriorCenter R q (AbelianLie R)` is strictly
contained in `qCurlywedgeCenter R q (AbelianLie R)` (`Remark` at `ll. 882–885`). -/
theorem qExteriorCenter_abelianLie_lt_qCurlywedgeCenter {R : Type uR} [CommRing R] [Nontrivial R]
    {q : ℕ} (hq : IsQTorsionFree R q) :
    qExteriorCenter R q (AbelianLie R) < qCurlywedgeCenter R q (AbelianLie R) := by
  rw [qExteriorCenter_abelianLie_eq_bot hq, qCurlywedgeCenter_abelianLie_eq_top]
  refine bot_lt_iff_ne_bot.mpr ?_
  intro hbot
  have hmem : (⟨1⟩ : AbelianLie R) ∈ (⊥ : LieIdeal R (AbelianLie R)) := hbot ▸ trivial
  rw [LieSubmodule.mem_bot] at hmem
  exact one_ne_zero (congrArg AbelianLie.val hmem)

/-- When `R` is `q`-torsion-free, `AbelianLie R` is `q`-capable (`l. 970`). -/
theorem isQCapable_abelianLie_of_isQTorsionFree {R : Type uR} [CommRing R] {q : ℕ}
    (hq : IsQTorsionFree R q) : IsQCapable R q (AbelianLie R) := by
  rw [isQCapable_iff_qExteriorCenter_eq_bot (Or.inr hq)]
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [LieSubmodule.eq_bot_iff]
    intro g _
    exact AbelianLie.ext (Subsingleton.elim _ _)
  · exact qExteriorCenter_abelianLie_eq_bot hq

/-- Over any nontrivial commutative ring `R`, `AbelianLie R` is not strongly `q`-capable for any
`q : ℕ` (`l. 970`). -/
theorem not_isStronglyQCapable_abelianLie {R : Type uR} [CommRing R] [Nontrivial R] (q : ℕ) :
    ¬ IsStronglyQCapable R q (AbelianLie R) := by
  intro h
  obtain ⟨M, _, _, _, ⟨e⟩⟩ := (isStronglyQCapable_iff R q (AbelianLie R)).mp h
  obtain ⟨m₁, hm₁⟩ := (center R M).surjective_mkQ (e ⟨1⟩)
  have hdiff_mem (x : M) :
      x - (e.symm ((center R M).mkQ x)).val • m₁ ∈ center R M := by
    let a : R := (e.symm ((center R M).mkQ x)).val
    have heq : e.symm ((center R M).mkQ x) = a • ⟨(1 : R)⟩ :=
      AbelianLie.ext (by change a = a • (1 : R); simp [smul_eq_mul])
    have hmk : (center R M).mkQ x = (center R M).mkQ (a • m₁) := by
      calc (center R M).mkQ x
          = e (e.symm ((center R M).mkQ x)) := (e.apply_symm_apply _).symm
        _ = e (a • ⟨(1 : R)⟩) := by rw [heq]
        _ = a • e ⟨1⟩ := map_smul e a ⟨1⟩
        _ = a • (center R M).mkQ m₁ := by rw [hm₁]
        _ = (center R M).mkQ (a • m₁) := (map_smul _ a m₁).symm
    rw [← LieIdeal.mkQ_eq_zero, map_sub, sub_eq_zero]
    exact hmk
  have hlie_zero (x y : M) : ⁅x, y⁆ = 0 := by
    let a : R := (e.symm ((center R M).mkQ x)).val
    let b : R := (e.symm ((center R M).mkQ y)).val
    have hx : x - a • m₁ ∈ center R M := hdiff_mem x
    have hy : y - b • m₁ ∈ center R M := hdiff_mem y
    have hx0 : ⁅x - a • m₁, y⁆ = 0 := by
      rw [← lie_skew, hx y, neg_zero]
    have hy0 : ⁅m₁, y - b • m₁⁆ = 0 := hy m₁
    have hx_eq : ⁅x, y⁆ = a • ⁅m₁, y⁆ := by
      rw [sub_lie, sub_eq_zero] at hx0
      rw [hx0, smul_lie]
    have hy_eq : ⁅m₁, y⁆ = 0 := by
      rw [lie_sub, sub_eq_zero] at hy0
      rw [hy0, lie_smul, lie_self, smul_zero]
    rw [hx_eq, hy_eq, smul_zero]
  have htop : center R M = ⊤ := by
    rw [eq_top_iff]
    intro x _ y
    exact hlie_zero y x
  have hm₁0 : (center R M).mkQ m₁ = 0 := by
    rw [LieIdeal.mkQ_eq_zero, htop]
    trivial
  rw [hm₁] at hm₁0
  have h10 : (⟨1⟩ : AbelianLie R) = 0 := (map_eq_zero_iff e e.injective).mp hm₁0
  exact one_ne_zero (congrArg AbelianLie.val h10)

/-- Over a nontrivial `q`-torsion-free commutative ring `R`, `AbelianLie R` is `q`-capable yet not
strongly `q`-capable (`l. 970`). -/
theorem isQCapable_and_not_isStronglyQCapable_abelianLie {R : Type uR} [CommRing R] [Nontrivial R]
    {q : ℕ} (hq : IsQTorsionFree R q) :
    IsQCapable R q (AbelianLie R) ∧ ¬ IsStronglyQCapable R q (AbelianLie R) :=
  ⟨isQCapable_abelianLie_of_isQTorsionFree hq, not_isStronglyQCapable_abelianLie q⟩

section CorE1

variable {R : Type uR} [CommRing R] {q : ℕ}
variable {L : Type uL} [LieRing L] [LieAlgebra R L]
variable {F : Type uF} [LieRing F] [LieAlgebra R F] [IsFreeLieAlgebra R F]

/-- **Corollary (`\label{corE1}`)**: when `q = 0` or `R` is `q`-torsion-free, for any free
presentation `π : F →ₗ⁅R⁆ L`, an element `c : inducedQCentralQuot q π` lies in the center of
`inducedQCentralQuot q π` if and only if `inducedQCentralProj q π c` lies in
`qCurlywedgeCenter R q L`. -/
theorem mem_center_inducedQCentralQuot_iff (hq : q = 0 ∨ IsQTorsionFree R q)
    (π : F →ₗ⁅R⁆ L) (hπ : Function.Surjective π) (c : inducedQCentralQuot q π) :
    c ∈ center R (inducedQCentralQuot q π) ↔
      inducedQCentralProj q π c ∈ qCurlywedgeCenter R q L := by
  let C := inducedQCentralQuot q π
  let e := derivedSeries_inducedQCentralQuot_equiv_qCurlywedge hq π hπ
  have hproj : Function.Surjective (inducedQCentralProj q π) :=
    inducedQCentralProj_surjective q π hπ
  rw [LieModule.mem_maxTrivSubmodule, mem_qCurlywedgeCenter_iff]
  constructor
  · intro hc x
    obtain ⟨y, rfl⟩ := hproj x
    have hyc : ⁅c, y⁆ = 0 := by
      rw [← lie_skew, hc y, neg_zero]
    have h0 : (⟨⁅c, y⁆, lie_mem_derivedSeries_one c y⟩ : derivedSeries R C 1) = 0 :=
      Subtype.ext hyc
    have he := congrArg Subtype.val (congrArg e h0)
    rw [derivedSeries_inducedQCentralQuot_equiv_qCurlywedge_bracket, map_zero,
      ZeroMemClass.coe_zero] at he
    exact he
  · intro hw y
    have hw' := hw (inducedQCentralProj q π y)
    have h0 : (⟨wedge q ⟨inducedQCentralProj q π c, LieSubmodule.mem_top _⟩
        (inducedQCentralProj q π y), wedge_mem_qCurlywedge _ _⟩ : qCurlywedge R q L ⊤) = 0 :=
      Subtype.ext hw'
    have he := congrArg Subtype.val (congrArg e.symm h0)
    rw [derivedSeries_inducedQCentralQuot_equiv_qCurlywedge_symm_wedge, map_zero,
      ZeroMemClass.coe_zero] at he
    change ⁅c, y⁆ = 0 at he
    rw [← lie_skew, he, neg_zero]

/-- **Corollary (`\label{corE1}`) ideal form**: when `q = 0` or `R` is `q`-torsion-free, for any
free presentation `π : F →ₗ⁅R⁆ L`, the center of `inducedQCentralQuot q π` equals the kernel of
`inducedQCentralProj q π` if and only if `qCurlywedgeCenter R q L = ⊥`. -/
theorem center_inducedQCentralQuot_eq_ker_iff (hq : q = 0 ∨ IsQTorsionFree R q)
    (π : F →ₗ⁅R⁆ L) (hπ : Function.Surjective π) :
    center R (inducedQCentralQuot q π) = (inducedQCentralProj q π).ker ↔
      qCurlywedgeCenter R q L = ⊥ := by
  have hker : (inducedQCentralProj q π).ker ≤ center R (inducedQCentralQuot q π) :=
    (isQCentralExtension_inducedQCentralProj q π hπ).ker_le_center
  have hproj : Function.Surjective (inducedQCentralProj q π) :=
    inducedQCentralProj_surjective q π hπ
  constructor
  · intro heq
    rw [LieSubmodule.eq_bot_iff]
    intro g hg
    obtain ⟨c, rfl⟩ := hproj g
    have hc : c ∈ center R (inducedQCentralQuot q π) :=
      (mem_center_inducedQCentralQuot_iff hq π hπ c).mpr hg
    rw [heq, LieHom.mem_ker] at hc
    exact hc
  · intro hbot
    refine le_antisymm ?_ hker
    intro c hc
    have hmem := (mem_center_inducedQCentralQuot_iff hq π hπ c).mp hc
    rw [hbot, LieSubmodule.mem_bot] at hmem
    exact hmem

end CorE1

/-- **Theorem (`\label{theoremE1}`)**: when `q = 0` or `R` is `q`-torsion-free, an `R`-Lie algebra
`L` is strongly `q`-capable if and only if its Ellis `q`-exterior center
`qCurlywedgeCenter R q L` is trivial. -/
theorem isStronglyQCapable_iff_qCurlywedgeCenter_eq_bot {R : Type uR} [CommRing R] {q : ℕ}
    (hq : q = 0 ∨ IsQTorsionFree R q) {L : Type uL} [LieRing L] [LieAlgebra R L] :
    IsStronglyQCapable R q L ↔ qCurlywedgeCenter R q L = ⊥ := by
  constructor
  · intro hcap
    obtain ⟨M, _, _, hZM, ⟨e⟩⟩ := (isStronglyQCapable_iff R q L).mp hcap
    let p : M →ₗ⁅R⁆ L := e.symm.toLieHom.comp (center R M).mkQ
    have hp_surj : Function.Surjective p := e.symm.surjective.comp (center R M).surjective_mkQ
    have hp_ker : p.ker = center R M := by
      ext m
      rw [LieHom.mem_ker]
      change e.symm ((center R M).mkQ m) = 0 ↔ m ∈ center R M
      rw [map_eq_zero_iff e.symm e.symm.injective, LieIdeal.mkQ_eq_zero]
    let τ : FreeLieAlgebra R M →ₗ⁅R⁆ M := freePresentation R M
    have hτ_surj : Function.Surjective τ := surjective_freePresentation R M
    let π : FreeLieAlgebra R M →ₗ⁅R⁆ L := p.comp τ
    have hπ_surj : Function.Surjective π := hp_surj.comp hτ_surj
    have hhash_le : qHash R q (FreeLieAlgebra R M) π.ker ≤ τ.ker := by
      rw [qHash_le_iff]
      refine ⟨fun r f ↦ ?_, fun r ↦ ?_⟩
      · have hr : τ (r : FreeLieAlgebra R M) ∈ center R M := by
          rw [← hp_ker, LieHom.mem_ker]
          exact r.2
        rw [LieHom.mem_ker, LieHom.map_lie, ← lie_skew, hr (τ f), neg_zero]
      · have hr : τ (r : FreeLieAlgebra R M) ∈ qCenter R q M := by
          rw [← hZM, ← hp_ker, LieHom.mem_ker]
          exact r.2
        rw [LieHom.mem_ker, map_nsmul, ((mem_qCenter_iff R q M).mp hr).2]
    let C := inducedQCentralQuot q π
    let τBar : C →ₗ⁅R⁆ M := (qHash R q (FreeLieAlgebra R M) π.ker).liftQ τ hhash_le
    have hτBar_surj : Function.Surjective τBar := fun m ↦
      let ⟨f, hf⟩ := hτ_surj m
      ⟨(qHash R q (FreeLieAlgebra R M) π.ker).mkQ f, by
        rw [LieIdeal.mkQ_apply, LieIdeal.liftQ_apply, hf]⟩
    have hcomp : p.comp τBar = inducedQCentralProj q π := by
      refine LieHom.ext fun c ↦ ?_
      obtain ⟨f, rfl⟩ := (qHash R q (FreeLieAlgebra R M) π.ker).surjective_mkQ c
      change p (τBar ((qHash R q (FreeLieAlgebra R M) π.ker).mkQ f)) =
        inducedQCentralProj q π ((qHash R q (FreeLieAlgebra R M) π.ker).mkQ f)
      rw [LieIdeal.mkQ_apply, LieIdeal.liftQ_apply, inducedQCentralProj_mk]
      rfl
    have hker_eq : center R C = (inducedQCentralProj q π).ker := by
      refine le_antisymm ?_ (isQCentralExtension_inducedQCentralProj q π hπ_surj).ker_le_center
      intro c hc
      have hτc : τBar c ∈ center R M :=
        map_center_le_of_surjective hτBar_surj (LieIdeal.mem_map hc)
      rw [← hp_ker, LieHom.mem_ker] at hτc
      rw [LieHom.mem_ker, ← hcomp, LieHom.comp_apply]
      exact hτc
    exact (center_inducedQCentralQuot_eq_ker_iff hq π hπ_surj).mp hker_eq
  · intro hbot
    let π : FreeLieAlgebra R L →ₗ⁅R⁆ L := freePresentation R L
    have hπ : Function.Surjective π := surjective_freePresentation R L
    let C := inducedQCentralQuot q π
    have hker_eq : center R C = (inducedQCentralProj q π).ker :=
      (center_inducedQCentralQuot_eq_ker_iff hq π hπ).mpr hbot
    have hqce := isQCentralExtension_inducedQCentralProj q π hπ
    have hZ : center R C = qCenter R q C :=
      le_antisymm (hker_eq.symm ▸ hqce.ker_le_qCenter) (qCenter_le_center R q C)
    exact isStronglyQCapable_of_surjective_ker_eq_center (inducedQCentralProj q π)
      (inducedQCentralProj_surjective q π hπ) hZ hker_eq.symm

/-! ### 5. Perfect Lie algebras and §6 Corollary disproof and sharp repair -/

section PerfectLieAlgebras

variable {R : Type uR} [CommRing R] {q : ℕ} {L : Type uL} [LieRing L] [LieAlgebra R L]

/-- For a perfect Lie algebra `L` (`derivedSeries R L 1 = ⊤`), the center of `L` is contained in
its Ellis `q`-tensor center `qBoxCenter R q L` for every `q : ℕ`. -/
theorem center_le_qBoxCenter_of_derivedSeries_one_eq_top (hL : derivedSeries R L 1 = ⊤) :
    center R L ≤ qBoxCenter R q L := by
  intro x hx g
  have hg : g ∈ (derivedSeries R L 1).toSubmodule := by
    rw [hL]
    exact Submodule.mem_top
  rw [show (derivedSeries R L 1).toSubmodule = ↑(derivedSeries R L 1) from rfl,
    coe_derivedSeries_one_eq] at hg
  induction hg using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨a, b, rfl⟩
    rw [t5, hx b, hx a]
    change tm q (0 : (⊤ : LieIdeal R L)) a - tm q (0 : (⊤ : LieIdeal R L)) b = 0
    rw [tm_zero_left, tm_zero_left, sub_zero]
  | zero => exact tm_zero_right _
  | add u v _ _ ihu ihv => rw [t3, ihu, ihv, add_zero]
  | smul r u _ ih => rw [← t1b, ih, smul_zero]

/-- For a perfect Lie algebra `L` (`derivedSeries R L 1 = ⊤`), `qBoxCenter R q L` and
`qCurlywedgeCenter R q L` coincide for every `q : ℕ` (`ll. 964–968`). -/
theorem qBoxCenter_eq_qCurlywedgeCenter_of_derivedSeries_one_eq_top
    (hL : derivedSeries R L 1 = ⊤) :
    qBoxCenter R q L = qCurlywedgeCenter R q L :=
  le_antisymm (qBoxCenter_le_qCurlywedgeCenter R q L)
    ((qCurlywedgeCenter_le_center R q L).trans
      (center_le_qBoxCenter_of_derivedSeries_one_eq_top hL))

/-- For a perfect Lie algebra `L` (`derivedSeries R L 1 = ⊤`), `qCurlywedgeCenter R q L` coincides
with `center R L` for every `q : ℕ` (`ll. 964–968`). -/
theorem qCurlywedgeCenter_eq_center_of_derivedSeries_one_eq_top
    (hL : derivedSeries R L 1 = ⊤) :
    qCurlywedgeCenter R q L = center R L :=
  le_antisymm (qCurlywedgeCenter_le_center R q L)
    ((center_le_qBoxCenter_of_derivedSeries_one_eq_top hL).trans
      (qBoxCenter_le_qCurlywedgeCenter R q L))

/-- For a perfect Lie algebra `L` (`derivedSeries R L 1 = ⊤`), `qBoxCenter R q L` coincides with
`center R L` for every `q : ℕ` (`ll. 964–968`). -/
theorem qBoxCenter_eq_center_of_derivedSeries_one_eq_top (hL : derivedSeries R L 1 = ⊤) :
    qBoxCenter R q L = center R L :=
  (qBoxCenter_eq_qCurlywedgeCenter_of_derivedSeries_one_eq_top hL).trans
    (qCurlywedgeCenter_eq_center_of_derivedSeries_one_eq_top hL)

/-- **Sharp repair of §6 Corollary (`l. 988`)**: when `q = 0` or `R` is `q`-torsion-free, a
perfect Lie algebra (`derivedSeries R L 1 = ⊤`) is strongly `q`-capable if and only if its center
`center R L` is trivial. -/
theorem isStronglyQCapable_iff_center_eq_bot_of_perfect (hq : q = 0 ∨ IsQTorsionFree R q)
    (hL : derivedSeries R L 1 = ⊤) :
    IsStronglyQCapable R q L ↔ center R L = ⊥ := by
  rw [isStronglyQCapable_iff_qCurlywedgeCenter_eq_bot hq,
    qCurlywedgeCenter_eq_center_of_derivedSeries_one_eq_top hL]

/-- Over `ℚ`, the center of `SpecialLinear.sl (Fin 2) ℚ` is trivial. -/
theorem center_sl_fin_two_rat_eq_bot :
    center ℚ (SpecialLinear.sl (Fin 2) ℚ) = ⊥ := by
  rw [LieSubmodule.eq_bot_iff]
  intro A hA
  have hmem : ∀ B : SpecialLinear.sl (Fin 2) ℚ, ⁅B, A⁆ = 0 := hA
  have h1 := hmem (SpecialLinear.singleSubSingle 0 1 (1 : ℚ))
  have h2 := hmem (SpecialLinear.single 0 1 zero_ne_one (1 : ℚ))
  have hAexp := TauCeti.eq_smul_single_add_smul_single_add_smul_singleSubSingle A zero_ne_one
  rw [hAexp, lie_add, lie_add, lie_smul, lie_smul, lie_smul,
    TauCeti.lie_singleSubSingle_single zero_ne_one (1 : ℚ),
    TauCeti.lie_singleSubSingle_single_swap zero_ne_one (1 : ℚ), lie_self, smul_zero, add_zero]
    at h1
  have c01 : A.val 0 1 = 0 := by
    have h1' := congrArg (fun M : SpecialLinear.sl (Fin 2) ℚ ↦ M.val 0 1) h1
    simpa [SpecialLinear.val_single, Matrix.single_apply, smul_eq_mul] using h1'
  have c10 : A.val 1 0 = 0 := by
    have h1' := congrArg (fun M : SpecialLinear.sl (Fin 2) ℚ ↦ M.val 1 0) h1
    simpa [SpecialLinear.val_single, Matrix.single_apply, smul_eq_mul] using h1'
  rw [c01, c10, zero_smul, zero_smul, zero_add, zero_add] at hAexp
  rw [hAexp, lie_smul, ← lie_skew, TauCeti.lie_singleSubSingle_single zero_ne_one (1 : ℚ)] at h2
  have c00 : A.val 0 0 = 0 := by
    have h2' := congrArg (fun M : SpecialLinear.sl (Fin 2) ℚ ↦ M.val 0 1) h2
    simpa [SpecialLinear.val_single, Matrix.single_apply, smul_eq_mul] using h2'
  rw [hAexp, c00, zero_smul]

/-- Joint non-vacuity witness: `SpecialLinear.sl (Fin 2) ℚ` is perfect and centerless, hence
strongly `q`-capable for every `q : ℕ`. -/
theorem isStronglyQCapable_sl_fin_two_rat (q : ℕ) :
    IsStronglyQCapable ℚ q (SpecialLinear.sl (Fin 2) ℚ) := by
  have hq : q = 0 ∨ IsQTorsionFree ℚ q :=
    Nat.eq_zero_or_pos q |>.imp_right isQTorsionFree_rat
  have hperf : derivedSeries ℚ (SpecialLinear.sl (Fin 2) ℚ) 1 = ⊤ :=
    SpecialLinear.derivedSeries_sl_fin_two_eq_top (isUnit_iff_ne_zero.mpr two_ne_zero)
  exact (isStronglyQCapable_iff_center_eq_bot_of_perfect hq hperf).mpr
    center_sl_fin_two_rat_eq_bot

/-- Concrete witness refuting the literal §6 Corollary (`l. 988`): `heisenbergSemidirectSl2 ℚ` is
perfect and `2`-capable while having nontrivial center. -/
theorem heisenbergSemidirectSl2_rat_perfect_qCapable_ne_bot :
    derivedSeries ℚ (heisenbergSemidirectSl2 ℚ) 1 = ⊤ ∧
      IsQCapable ℚ 2 (heisenbergSemidirectSl2 ℚ) ∧
      center ℚ (heisenbergSemidirectSl2 ℚ) ≠ ⊥ :=
  ⟨derivedSeries_heisenbergSemidirectSl2_rat_one_eq_top,
    isQCapable_heisenbergSemidirectSl2_rat (by norm_num),
    center_heisenbergSemidirectSl2_ne_bot ℚ⟩

/-- Disproof of the literal §6 Corollary (`l. 988`, missing "strongly") on
`heisenbergSemidirectSl2 ℚ` even under the standing `q`-torsion-free assumption (`l. 852`). -/
theorem not_literal_perfect_qCapable_iff_center_eq_bot :
    ¬ (∀ (R : Type) [CommRing R] (q : ℕ), IsQTorsionFree R q →
        ∀ (L : Type) [LieRing L] [LieAlgebra R L],
          derivedSeries R L 1 = ⊤ → (IsQCapable R q L ↔ center R L = ⊥)) := by
  intro h
  have ⟨hperf, hcap, hne⟩ := heisenbergSemidirectSl2_rat_perfect_qCapable_ne_bot
  exact hne ((h ℚ 2 (isQTorsionFree_rat (by norm_num)) (heisenbergSemidirectSl2 ℚ) hperf).mp hcap)

/-- Explicit instance-level form of the literal §6 Corollary disproof at `R = ℚ`, `q = 2`,
`L = heisenbergSemidirectSl2 ℚ`. -/
theorem not_literal_perfect_qCapable_iff_center_eq_bot_heisenbergSemidirectSl2 :
    ¬ (IsQCapable ℚ 2 (heisenbergSemidirectSl2 ℚ) ↔ center ℚ (heisenbergSemidirectSl2 ℚ) = ⊥) := by
  intro h
  have ⟨_, hcap, hne⟩ := heisenbergSemidirectSl2_rat_perfect_qCapable_ne_bot
  exact hne (h.mp hcap)

/-- Over `ℚ`, `heisenbergSemidirectSl2 ℚ` is not strongly `q`-capable for any `q : ℕ`. -/
theorem not_isStronglyQCapable_heisenbergSemidirectSl2_rat (q : ℕ) :
    ¬ IsStronglyQCapable ℚ q (heisenbergSemidirectSl2 ℚ) := by
  have hq : q = 0 ∨ IsQTorsionFree ℚ q :=
    Nat.eq_zero_or_pos q |>.imp_right isQTorsionFree_rat
  intro h
  exact (center_heisenbergSemidirectSl2_ne_bot ℚ)
    ((isStronglyQCapable_iff_center_eq_bot_of_perfect hq
      derivedSeries_heisenbergSemidirectSl2_rat_one_eq_top).mp h)

end PerfectLieAlgebras

end Papers.arxiv_2306_01380
