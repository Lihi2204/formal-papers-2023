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

public import Mathlib.Algebra.Exact.Basic
public import Papers.arxiv_2306_01380.QTensorProduct

import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Exactness of $q$-Exterior Sequences and Free Lie Algebras

Formalizes Section `\ref{S:additional}` results `\ref{prop1}`, `\ref{lemma1}`, and `\ref{lemma2}`
(together with the induced `q`-central extension construction) from Emzar Khmaladze and Manuel
Ladra, *$q$-crossed modules and $q$-capability of Lie algebras*, `arXiv:2306.01380`
(`main.tex`, lines 401–415 and 505–540), over an arbitrary
commutative ring `R` and `q : ℕ`:

1. **Right-exact sequence of $q$-exterior products (`\label{prop1}`)**: for any ideal `H` of `L`,
   the canonical maps `qExteriorIncl q H : QExterior R q L H →ₗ⁅R⁆ QExterior R q L ⊤` and
   `qExteriorQuot q H : QExterior R q L ⊤ →ₗ⁅R⁆ QExterior R q (L ⧸ H) ⊤` form an exact sequence
   `(qExteriorIncl q H) → (qExteriorQuot q H) → 0`, where `(qExteriorIncl q H).range` is a Lie
   ideal `qExteriorInclIdeal q H` and `(QExterior R q L ⊤ ⧸ qExteriorInclIdeal q H) ≃ₗ⁅R⁆
   QExterior R q (L ⧸ H) ⊤`.
2. **Free Lie algebra isomorphism (`\label{lemma1}`)**: characteristic-free over any commutative
   ring `R` with `q = 0 ∨ IsQTorsionFree R q`, for every free Lie algebra `F`, `xiExterior R q F ⊤`
   is injective (`xiExterior_injective_freeLieAlgebra`, `xiExterior_injective_of_isFreeLieAlgebra`),
   yielding `QExterior R q F ⊤ ≃ₗ⁅R⁆ qHash R q F ⊤` (`freeQExteriorEquivQHash` and
   `isFreeLieAlgebraQExteriorEquivQHash`).
3. **Induced $q$-central extensions (`\label{lemma2}`)**: for any Lie algebra homomorphism
   `π : E →ₗ⁅R⁆ L`, `inducedQCentralQuot q π := E ⧸ qHash R q E π.ker` carries the induced
   homomorphism `inducedQCentralProj q π`, which is a `q`-central extension whenever `π` is
   surjective. When `π : F →ₗ⁅R⁆ L` is a free presentation (`[IsFreeLieAlgebra R F]`) and
   `q = 0 ∨ IsQTorsionFree R q`, `qHashInducedEquivQExterior hq π hπ` gives the natural Lie algebra
   isomorphism `qHash R q (inducedQCentralQuot q π) ⊤ ≃ₗ⁅R⁆ QExterior R q L ⊤` sending
   `⁅c₁, c₂⁆ ↦ wedge q ⟨inducedQCentralProj q π c₁, trivial⟩ (inducedQCentralProj q π c₂)` and
   `q • c ↦ qBraceExt q ⟨inducedQCentralProj q π c, trivial⟩`.

## Main declarations

* `Papers.«arxiv-2306.01380».qExteriorIncl`, `Papers.«arxiv-2306.01380».qExteriorQuot`,
  `Papers.«arxiv-2306.01380».qExteriorQuot_surjective`,
  `Papers.«arxiv-2306.01380».qExteriorIncl_range_isIdeal`,
  `Papers.«arxiv-2306.01380».qExteriorInclIdeal`,
  `Papers.«arxiv-2306.01380».qExteriorInclIdeal_eq_ker_qExteriorQuot`,
  `Papers.«arxiv-2306.01380».range_qExteriorIncl_eq_ker_qExteriorQuot`,
  `Papers.«arxiv-2306.01380».exact_qExteriorIncl_qExteriorQuot`,
  `Papers.«arxiv-2306.01380».qExterior_quotIncl_equiv`: Proposition `\label{prop1}`.
* `Papers.«arxiv-2306.01380».wedge_xiExterior`,
  `Papers.«arxiv-2306.01380».wedge_right_xiExterior`,
  `Papers.«arxiv-2306.01380».wedge_jacobi`, `Papers.«arxiv-2306.01380».act_wedge_jacobi`,
  `Papers.«arxiv-2306.01380».xiExterior_injective_freeLieAlgebra`,
  `Papers.«arxiv-2306.01380».xiExterior_injective_of_isFreeLieAlgebra`,
  `Papers.«arxiv-2306.01380».freeQExteriorEquivQHash`,
  `Papers.«arxiv-2306.01380».isFreeLieAlgebraQExteriorEquivQHash`: Lemma `\label{lemma1}`.
* `Papers.«arxiv-2306.01380».inducedQCentralQuot`, `Papers.«arxiv-2306.01380».inducedQCentralProj`,
  `Papers.«arxiv-2306.01380».inducedQCentralProj_surjective`,
  `Papers.«arxiv-2306.01380».isQCentralExtension_inducedQCentralProj`,
  `Papers.«arxiv-2306.01380».qHashInducedEquivQExterior`: Lemma `\label{lemma2}`.

## Source correspondence

In `main.tex` (`arXiv:2306.01380`, Section `\ref{S:additional}`):
* Proposition `\label{prop1}` (lines 401–408): `qExteriorIncl`, `qExteriorQuot`,
  `qExteriorQuot_surjective`, `qExteriorIncl_range_isIdeal`, `qExteriorInclIdeal`,
  `range_qExteriorIncl_eq_ker_qExteriorQuot`, `exact_qExteriorIncl_qExteriorQuot`,
  `qExterior_quotIncl_equiv`.
* Lemma `\label{lemma1}` (lines 412–415): `xiExterior_injective_freeLieAlgebra`,
  `xiExterior_injective_of_isFreeLieAlgebra`, `freeQExteriorEquivQHash`,
  `isFreeLieAlgebraQExteriorEquivQHash`.
* Lines 505–512: `inducedQCentralQuot`, `inducedQCentralProj`, `inducedQCentralProj_surjective`,
  `isQCentralExtension_inducedQCentralProj`.
* Lemma `\label{lemma2}` (lines 515–540): `qHashInducedEquivQExterior` and its generator formulas
  (holding uniformly for `q = 0` as well as for `q`-torsion-free ground rings `R`).
-/

public section

namespace Papers.arxiv_2306_01380

open LieAlgebra

universe uR uL uH uE uF uX

section PrivateWedgeHelpers

variable {R : Type uR} [CommRing R] {q : ℕ} {L : Type uL} [LieRing L] [LieAlgebra R L]
  {H : LieIdeal R L}

private lemma wedge_neg_left (h : H) (g : L) : wedge (R := R) q (-h) g = -wedge q h g := by
  rw [← neg_one_smul R h, wedge_smul_left, neg_one_smul]

private lemma wedge_neg_right (h : H) (g : L) : wedge (R := R) q h (-g) = -wedge q h g := by
  rw [← neg_one_smul R g, wedge_smul_right, neg_one_smul]

private lemma wedge_sub_left (h₁ h₂ : H) (g : L) :
    wedge (R := R) q (h₁ - h₂) g = wedge q h₁ g - wedge q h₂ g := by
  rw [sub_eq_add_neg, wedge_add_left, wedge_neg_left, sub_eq_add_neg]

private lemma wedge_sub_right (h : H) (g₁ g₂ : L) :
    wedge (R := R) q h (g₁ - g₂) = wedge q h g₁ - wedge q h g₂ := by
  rw [sub_eq_add_neg, wedge_add_right, wedge_neg_right, sub_eq_add_neg]

private lemma wedge_nsmul_right (n : ℕ) (h : H) (g : L) :
    wedge (R := R) q h (n • g) = n • wedge q h g := by
  rw [← Nat.cast_smul_eq_nsmul R, wedge_smul_right, Nat.cast_smul_eq_nsmul]

private lemma qBraceExt_sub (h₁ h₂ : H) :
    qBraceExt (R := R) q (h₁ - h₂) = qBraceExt q h₁ - qBraceExt q h₂ := by
  rw [sub_eq_add_neg, qBraceExt_add, qBraceExt_neg, sub_eq_add_neg]

end PrivateWedgeHelpers

/-! ### 1. Exact sequence of $q$-exterior products (`Proposition prop1`) -/

section Prop1

variable {R : Type uR} [CommRing R] {L : Type uL} [LieRing L] [LieAlgebra R L]

/-- Canonical Lie algebra homomorphism `H ∧^q L →ₗ⁅R⁆ L ∧^q L` induced by the inclusion of `H`
into `L`. -/
noncomputable def qExteriorIncl (q : ℕ) (H : LieIdeal R L) :
    QExterior R q L H →ₗ⁅R⁆ QExterior R q L ⊤ :=
  mapQExterior q (f := (LieHom.id : L →ₗ⁅R⁆ L)) (H := H) (H' := ⊤) le_top

/-- Definitional formula for `qExteriorIncl`. -/
theorem qExteriorIncl_def (q : ℕ) (H : LieIdeal R L) :
    qExteriorIncl q H = mapQExterior (R := R) q (f := LieHom.id) (H := H) (H' := ⊤) le_top := by
  rfl

@[simp, grind =]
theorem qExteriorIncl_wedge (q : ℕ) (H : LieIdeal R L) (h : H) (g : L) :
    qExteriorIncl q H (wedge q h g) = wedge q ⟨(h : L), LieSubmodule.mem_top _⟩ g :=
  mapQExterior_wedge q (f := (LieHom.id : L →ₗ⁅R⁆ L)) (H := H) (H' := ⊤) le_top h g

@[simp, grind =]
theorem qExteriorIncl_qBraceExt (q : ℕ) (H : LieIdeal R L) (h : H) :
    qExteriorIncl q H (qBraceExt q h) = qBraceExt q ⟨(h : L), LieSubmodule.mem_top _⟩ :=
  mapQExterior_qBraceExt q (f := (LieHom.id : L →ₗ⁅R⁆ L)) (H := H) (H' := ⊤) le_top h

@[simp, grind =]
theorem xiExterior_qExteriorIncl (q : ℕ) (H : LieIdeal R L) (y : QExterior R q L H) :
    xiExterior R q L ⊤ (qExteriorIncl q H y) = xiExterior R q L H y :=
  DFunLike.congr_fun
    (xiExterior_comp_mapQExterior (f := (LieHom.id : L →ₗ⁅R⁆ L)) (H := H) (H' := ⊤) le_top) y

/-- Canonical Lie algebra homomorphism `L ∧^q L →ₗ⁅R⁆ (L ⧸ H) ∧^q (L ⧸ H)` induced by the
quotient projection `H.mkQ : L →ₗ⁅R⁆ L ⧸ H`. -/
noncomputable def qExteriorQuot (q : ℕ) (H : LieIdeal R L) :
    QExterior R q L ⊤ →ₗ⁅R⁆ QExterior R q (L ⧸ H) ⊤ :=
  mapQExterior q (f := H.mkQ) (H := ⊤) (H' := ⊤) le_top

/-- Definitional formula for `qExteriorQuot`. -/
theorem qExteriorQuot_def (q : ℕ) (H : LieIdeal R L) :
    qExteriorQuot q H = mapQExterior (R := R) q (f := H.mkQ) (H := ⊤) (H' := ⊤) le_top := by
  rfl

@[simp, grind =]
theorem qExteriorQuot_wedge (q : ℕ) (H : LieIdeal R L) (h : (⊤ : LieIdeal R L)) (g : L) :
    qExteriorQuot q H (wedge q h g) =
      wedge q ⟨H.mkQ (h : L), LieSubmodule.mem_top _⟩ (H.mkQ g) :=
  mapQExterior_wedge q (f := H.mkQ) (H := ⊤) (H' := ⊤) le_top h g

@[simp, grind =]
theorem qExteriorQuot_qBraceExt (q : ℕ) (H : LieIdeal R L) (h : (⊤ : LieIdeal R L)) :
    qExteriorQuot q H (qBraceExt q h) = qBraceExt q ⟨H.mkQ (h : L), LieSubmodule.mem_top _⟩ :=
  mapQExterior_qBraceExt q (f := H.mkQ) (H := ⊤) (H' := ⊤) le_top h

/-- The quotient homomorphism `qExteriorQuot q H : QExterior R q L ⊤ →ₗ⁅R⁆ QExterior R q (L ⧸ H) ⊤`
is surjective. -/
theorem qExteriorQuot_surjective (q : ℕ) (H : LieIdeal R L) :
    Function.Surjective (qExteriorQuot q H) :=
  mapQExterior_surjective q (f := H.mkQ) (H := ⊤) (H' := ⊤) H.surjective_mkQ le_top fun x _ ↦
    let ⟨a, ha⟩ := H.surjective_mkQ x
    ha ▸ LieIdeal.mem_map (LieSubmodule.mem_top a)

/-- The image `(qExteriorIncl q H).range` is a Lie ideal of `QExterior R q L ⊤`. -/
theorem qExteriorIncl_range_isIdeal (q : ℕ) (H : LieIdeal R L) (x : QExterior R q L ⊤)
    {y : QExterior R q L ⊤} (hy : y ∈ (qExteriorIncl q H).range) :
    ⁅x, y⁆ ∈ (qExteriorIncl q H).range := by
  let rng := (qExteriorIncl q H).range
  have mem_rng (w : QExterior R q L H) : qExteriorIncl q H w ∈ rng :=
    (qExteriorIncl q H).mem_range_self w
  induction x using QExterior.induction_on with
  | wedge_mem a b =>
    rw [LieHom.mem_range] at hy
    obtain ⟨w, rfl⟩ := hy
    induction w using QExterior.induction_on with
    | wedge_mem h g =>
      rw [qExteriorIncl_wedge, ← lie_skew, bracket_wedge]
      have hmem : ⁅(h : L), g⁆ ∈ H := lie_mem_left R L H _ _ h.2
      have heq : -wedge q ⟨⁅(h : L), g⁆, LieSubmodule.mem_top _⟩ ⁅(a : L), b⁆ =
          qExteriorIncl q H (-wedge q ⟨⁅(h : L), g⁆, hmem⟩ ⁅(a : L), b⁆) := by
        rw [map_neg, qExteriorIncl_wedge]
      rw [heq]
      exact mem_rng _
    | qBraceExt_mem h =>
      rw [qExteriorIncl_qBraceExt, ← lie_skew, bracket_qBraceExt_wedge]
      have h1 : ⁅q • (h : L), (a : L)⁆ ∈ H :=
        lie_mem_left R L H _ _ (H.toSubmodule.nsmul_mem h.2 q)
      have h2 : ⁅q • (h : L), b⁆ ∈ H :=
        lie_mem_left R L H _ _ (H.toSubmodule.nsmul_mem h.2 q)
      rw [wedge_skew a ⟨⁅q • (h : L), b⁆, LieSubmodule.mem_top _⟩]
      have heq : -(wedge q ⁅q • (⟨(h : L), LieSubmodule.mem_top _⟩ : (⊤ : LieIdeal R L)), a⁆ b +
            -wedge q ⟨⁅q • (h : L), b⁆, LieSubmodule.mem_top _⟩ (a : L)) =
          qExteriorIncl q H (-(wedge q ⟨⁅q • (h : L), (a : L)⁆, h1⟩ b -
            wedge q ⟨⁅q • (h : L), b⁆, h2⟩ (a : L))) := by
        rw [map_neg, map_sub, qExteriorIncl_wedge, qExteriorIncl_wedge, sub_eq_add_neg]
        rfl
      rw [heq]
      exact mem_rng _
    | zero_mem => simp only [map_zero, lie_zero]; exact rng.zero_mem
    | add_mem _ _ ih₁ ih₂ => rw [map_add, lie_add]; exact rng.add_mem ih₁ ih₂
    | smul_mem r _ ih => rw [map_smul, lie_smul]; exact rng.smul_mem r ih
  | qBraceExt_mem a =>
    rw [LieHom.mem_range] at hy
    obtain ⟨w, rfl⟩ := hy
    induction w using QExterior.induction_on with
    | wedge_mem h g =>
      rw [qExteriorIncl_wedge, bracket_qBraceExt_wedge]
      have h1 : ⁅q • (a : L), (h : L)⁆ ∈ H := H.lie_mem h.2
      have heq : wedge q ⁅q • a, ⟨(h : L), LieSubmodule.mem_top _⟩⁆ g +
            wedge q ⟨(h : L), LieSubmodule.mem_top _⟩ ⁅q • (a : L), g⁆ =
          qExteriorIncl q H (wedge q ⟨⁅q • (a : L), (h : L)⁆, h1⟩ g +
            wedge q h ⁅q • (a : L), g⁆) := by
        rw [map_add, qExteriorIncl_wedge, qExteriorIncl_wedge]
        rfl
      rw [heq]
      exact mem_rng _
    | qBraceExt_mem h =>
      rw [qExteriorIncl_qBraceExt, bracket_qBraceExt,
        wedge_skew (q • a) ⟨q • (h : L), LieSubmodule.mem_top _⟩]
      have heq : -wedge q ⟨q • (h : L), LieSubmodule.mem_top _⟩ ((q • a : (⊤ : LieIdeal R L)) : L) =
          qExteriorIncl q H (-wedge q (q • h) (q • (a : L))) := by
        rw [map_neg, qExteriorIncl_wedge]
        rfl
      rw [heq]
      exact mem_rng _
    | zero_mem => simp only [map_zero, lie_zero]; exact rng.zero_mem
    | add_mem _ _ ih₁ ih₂ => rw [map_add, lie_add]; exact rng.add_mem ih₁ ih₂
    | smul_mem r _ ih => rw [map_smul, lie_smul]; exact rng.smul_mem r ih
  | zero_mem => rw [zero_lie]; exact rng.zero_mem
  | add_mem _ _ ih₁ ih₂ => rw [add_lie]; exact rng.add_mem ih₁ ih₂
  | smul_mem r _ ih => rw [smul_lie]; exact rng.smul_mem r ih

/-- `qExteriorIncl q H` is an ideal morphism of Lie algebras. -/
theorem qExteriorIncl_isIdealMorphism (q : ℕ) (H : LieIdeal R L) :
    (qExteriorIncl q H).IsIdealMorphism := by
  rw [LieHom.isIdealMorphism_iff]
  intro x y
  obtain ⟨z, hz⟩ := qExteriorIncl_range_isIdeal q H x ((qExteriorIncl q H).mem_range_self y)
  exact ⟨z, hz.symm⟩

/-- The image of `qExteriorIncl q H` as a Lie ideal of `QExterior R q L ⊤`. -/
noncomputable def qExteriorInclIdeal (q : ℕ) (H : LieIdeal R L) :
    LieIdeal R (QExterior R q L ⊤) where
  __ := (qExteriorIncl q H).range
  lie_mem := fun {x _} hy ↦ qExteriorIncl_range_isIdeal q H x hy

@[simp, grind =]
theorem mem_qExteriorInclIdeal_iff (q : ℕ) (H : LieIdeal R L) {y : QExterior R q L ⊤} :
    y ∈ qExteriorInclIdeal q H ↔ y ∈ (qExteriorIncl q H).range :=
  Iff.rfl

/-- As a Lie subalgebra, `qExteriorInclIdeal q H` equals `(qExteriorIncl q H).range`. -/
theorem qExteriorInclIdeal_toLieSubalgebra (q : ℕ) (H : LieIdeal R L) :
    (qExteriorInclIdeal q H : LieSubalgebra R (QExterior R q L ⊤)) = (qExteriorIncl q H).range := by
  ext x
  exact mem_qExteriorInclIdeal_iff q H

private lemma mkQ_wedge_eq_of_sub_mem (q : ℕ) (H : LieIdeal R L) {a₁ a₂ b₁ b₂ : L}
    (ha : a₁ - a₂ ∈ H) (hb : b₁ - b₂ ∈ H) :
    (qExteriorInclIdeal q H).mkQ (wedge q ⟨a₁, LieSubmodule.mem_top _⟩ b₁) =
      (qExteriorInclIdeal q H).mkQ (wedge q ⟨a₂, LieSubmodule.mem_top _⟩ b₂) := by
  rw [← sub_eq_zero, ← map_sub]
  refine (LieIdeal.mkQ_eq_zero (I := qExteriorInclIdeal q H)).mpr ?_
  have hsplit : wedge (R := R) q ⟨a₁, LieSubmodule.mem_top a₁⟩ b₁ -
        wedge (R := R) q ⟨a₂, LieSubmodule.mem_top a₂⟩ b₂ =
      wedge (R := R) q ⟨a₁ - a₂, LieSubmodule.mem_top (a₁ - a₂)⟩ b₁ +
        wedge (R := R) q ⟨a₂, LieSubmodule.mem_top a₂⟩ (b₁ - b₂) := by
    rw [show (⟨a₁ - a₂, LieSubmodule.mem_top (a₁ - a₂)⟩ : (⊤ : LieIdeal R L)) =
        ⟨a₁, LieSubmodule.mem_top a₁⟩ - ⟨a₂, LieSubmodule.mem_top a₂⟩ from rfl,
      wedge_sub_left, wedge_sub_right]
    abel
  rw [hsplit, mem_qExteriorInclIdeal_iff]
  have h1 : wedge (R := R) q ⟨a₁ - a₂, LieSubmodule.mem_top (a₁ - a₂)⟩ b₁ =
      qExteriorIncl q H (wedge q ⟨a₁ - a₂, ha⟩ b₁) := by
    rw [qExteriorIncl_wedge]
  have h2 : wedge (R := R) q ⟨a₂, LieSubmodule.mem_top a₂⟩ (b₁ - b₂) =
      qExteriorIncl q H (-wedge q ⟨b₁ - b₂, hb⟩ a₂) := by
    rw [map_neg, qExteriorIncl_wedge,
      ← wedge_skew ⟨a₂, LieSubmodule.mem_top a₂⟩ ⟨b₁ - b₂, LieSubmodule.mem_top (b₁ - b₂)⟩]
  rw [h1, h2]
  exact (qExteriorIncl q H).range.add_mem ((qExteriorIncl q H).mem_range_self _)
    ((qExteriorIncl q H).mem_range_self _)

private lemma mkQ_qBraceExt_eq_of_sub_mem (q : ℕ) (H : LieIdeal R L) {a₁ a₂ : L}
    (ha : a₁ - a₂ ∈ H) :
    (qExteriorInclIdeal q H).mkQ (qBraceExt q ⟨a₁, LieSubmodule.mem_top _⟩) =
      (qExteriorInclIdeal q H).mkQ (qBraceExt q ⟨a₂, LieSubmodule.mem_top _⟩) := by
  rw [← sub_eq_zero, ← map_sub]
  refine (LieIdeal.mkQ_eq_zero (I := qExteriorInclIdeal q H)).mpr ?_
  rw [← qBraceExt_sub, show (⟨a₁, LieSubmodule.mem_top a₁⟩ -
      ⟨a₂, LieSubmodule.mem_top a₂⟩ : (⊤ : LieIdeal R L)) =
    ⟨a₁ - a₂, LieSubmodule.mem_top (a₁ - a₂)⟩ from rfl, mem_qExteriorInclIdeal_iff,
    LieHom.mem_range]
  refine ⟨qBraceExt q ⟨a₁ - a₂, ha⟩, ?_⟩
  rw [qExteriorIncl_qBraceExt]

/-- The Lie ideal `qExteriorInclIdeal q H` equals the kernel of `qExteriorQuot q H`
(`\label{prop1}`). -/
theorem qExteriorInclIdeal_eq_ker_qExteriorQuot (q : ℕ) (H : LieIdeal R L) :
    qExteriorInclIdeal q H = (qExteriorQuot q H).ker := by
  let I := qExteriorInclIdeal q H
  have hcomp : (qExteriorQuot q H).comp (qExteriorIncl q H) = 0 := by
    refine QExterior.hom_ext (fun h g ↦ ?_) (fun _ h ↦ ?_)
    · have hh : H.mkQ (h : L) = 0 := (LieIdeal.mkQ_eq_zero H).mpr h.2
      simp only [LieHom.comp_apply, qExteriorIncl_wedge, qExteriorQuot_wedge, zero_apply]
      rw [show (⟨H.mkQ (h : L), LieSubmodule.mem_top _⟩ : (⊤ : LieIdeal R (L ⧸ H))) = 0 from
        Subtype.ext hh, wedge_zero_left]
    · have hh : H.mkQ (h : L) = 0 := (LieIdeal.mkQ_eq_zero H).mpr h.2
      simp only [LieHom.comp_apply, qExteriorIncl_qBraceExt, qExteriorQuot_qBraceExt, zero_apply]
      rw [show (⟨H.mkQ (h : L), LieSubmodule.mem_top _⟩ : (⊤ : LieIdeal R (L ⧸ H))) = 0 from
        Subtype.ext hh, qBraceExt_zero]
  refine le_antisymm ?_ ?_
  · intro y hy
    rw [mem_qExteriorInclIdeal_iff, LieHom.mem_range] at hy
    obtain ⟨w, rfl⟩ := hy
    rw [LieHom.mem_ker, ← LieHom.comp_apply, hcomp, zero_apply]
  · let s : (L ⧸ H) → L := fun u ↦ (H.surjective_mkQ u).choose
    have hs (u : L ⧸ H) : H.mkQ (s u) = u := (H.surjective_mkQ u).choose_spec
    have hs_sub (a : L) : s (H.mkQ a) - a ∈ H := by
      rw [← LieIdeal.mkQ_eq_zero, map_sub, hs, sub_self]
    let fw : (⊤ : LieIdeal R (L ⧸ H)) → (L ⧸ H) → (QExterior R q L ⊤ ⧸ I) :=
      fun u v ↦ I.mkQ (wedge q ⟨s (u : L ⧸ H), LieSubmodule.mem_top _⟩ (s v))
    let fbrace : (⊤ : LieIdeal R (L ⧸ H)) → (QExterior R q L ⊤ ⧸ I) :=
      fun u ↦ I.mkQ (qBraceExt q ⟨s (u : L ⧸ H), LieSubmodule.mem_top _⟩)
    have hfw (a b : L) :
        fw ⟨H.mkQ a, LieSubmodule.mem_top _⟩ (H.mkQ b) =
          I.mkQ (wedge q ⟨a, LieSubmodule.mem_top _⟩ b) :=
      mkQ_wedge_eq_of_sub_mem q H (hs_sub a) (hs_sub b)
    have hfbrace (a : L) :
        fbrace ⟨H.mkQ a, LieSubmodule.mem_top _⟩ =
          I.mkQ (qBraceExt q ⟨a, LieSubmodule.mem_top _⟩) :=
      mkQ_qBraceExt_eq_of_sub_mem q H (hs_sub a)
    let ψ : QExterior R q (L ⧸ H) ⊤ →ₗ⁅R⁆ (QExterior R q L ⊤ ⧸ I) :=
      qExteriorLift fw fbrace
        (fun r u v ↦ by
          obtain ⟨a, ha⟩ := H.surjective_mkQ (u : L ⧸ H)
          obtain ⟨b, rfl⟩ := H.surjective_mkQ v
          obtain rfl : u = ⟨H.mkQ a, LieSubmodule.mem_top _⟩ := Subtype.ext ha.symm
          rw [show r • (⟨H.mkQ a, LieSubmodule.mem_top _⟩ : (⊤ : LieIdeal R (L ⧸ H))) =
            ⟨H.mkQ (r • a), LieSubmodule.mem_top _⟩ from Subtype.ext (map_smul H.mkQ r a).symm,
            hfw, hfw, ← map_smul, ← wedge_smul_left]; rfl)
        (fun r u v ↦ by
          obtain ⟨a, ha⟩ := H.surjective_mkQ (u : L ⧸ H)
          obtain ⟨b, rfl⟩ := H.surjective_mkQ v
          obtain rfl : u = ⟨H.mkQ a, LieSubmodule.mem_top _⟩ := Subtype.ext ha.symm
          rw [← map_smul H.mkQ r b, hfw, hfw, ← map_smul, wedge_smul_right])
        (fun u₁ u₂ v ↦ by
          obtain ⟨a₁, ha₁⟩ := H.surjective_mkQ (u₁ : L ⧸ H)
          obtain ⟨a₂, ha₂⟩ := H.surjective_mkQ (u₂ : L ⧸ H)
          obtain ⟨b, rfl⟩ := H.surjective_mkQ v
          obtain rfl : u₁ = ⟨H.mkQ a₁, LieSubmodule.mem_top _⟩ := Subtype.ext ha₁.symm
          obtain rfl : u₂ = ⟨H.mkQ a₂, LieSubmodule.mem_top _⟩ := Subtype.ext ha₂.symm
          rw [show (⟨H.mkQ a₁, LieSubmodule.mem_top _⟩ +
              ⟨H.mkQ a₂, LieSubmodule.mem_top _⟩ : (⊤ : LieIdeal R (L ⧸ H))) =
            ⟨H.mkQ (a₁ + a₂), LieSubmodule.mem_top _⟩ from Subtype.ext (map_add H.mkQ a₁ a₂).symm,
            hfw, hfw, hfw, ← map_add, ← wedge_add_left]; rfl)
        (fun u v₁ v₂ ↦ by
          obtain ⟨a, ha⟩ := H.surjective_mkQ (u : L ⧸ H)
          obtain ⟨b₁, rfl⟩ := H.surjective_mkQ v₁
          obtain ⟨b₂, rfl⟩ := H.surjective_mkQ v₂
          obtain rfl : u = ⟨H.mkQ a, LieSubmodule.mem_top _⟩ := Subtype.ext ha.symm
          rw [← map_add H.mkQ b₁ b₂, hfw, hfw, hfw, ← map_add, wedge_add_right])
        (fun u₁ u₂ v ↦ by
          obtain ⟨a₁, ha₁⟩ := H.surjective_mkQ (u₁ : L ⧸ H)
          obtain ⟨a₂, ha₂⟩ := H.surjective_mkQ (u₂ : L ⧸ H)
          obtain ⟨b, rfl⟩ := H.surjective_mkQ v
          obtain rfl : u₁ = ⟨H.mkQ a₁, LieSubmodule.mem_top _⟩ := Subtype.ext ha₁.symm
          obtain rfl : u₂ = ⟨H.mkQ a₂, LieSubmodule.mem_top _⟩ := Subtype.ext ha₂.symm
          rw [show ⁅(⟨H.mkQ a₁, LieSubmodule.mem_top _⟩ : (⊤ : LieIdeal R (L ⧸ H))),
              ⟨H.mkQ a₂, LieSubmodule.mem_top _⟩⁆ =
            ⟨H.mkQ ⁅a₁, a₂⁆, LieSubmodule.mem_top _⟩ from
              Subtype.ext (LieHom.map_lie H.mkQ a₁ a₂).symm,
            hfw, ← LieHom.map_lie H.mkQ a₂ b, ← LieHom.map_lie H.mkQ a₁ b, hfw, hfw, ← map_sub,
            ← wedge_lie_left ⟨a₁, LieSubmodule.mem_top _⟩ ⟨a₂, LieSubmodule.mem_top _⟩ b]; rfl)
        (fun u v₁ v₂ ↦ by
          obtain ⟨a, ha⟩ := H.surjective_mkQ (u : L ⧸ H)
          obtain ⟨b₁, rfl⟩ := H.surjective_mkQ v₁
          obtain ⟨b₂, rfl⟩ := H.surjective_mkQ v₂
          obtain rfl : u = ⟨H.mkQ a, LieSubmodule.mem_top _⟩ := Subtype.ext ha.symm
          rw [← LieHom.map_lie H.mkQ b₁ b₂, hfw, wedge_lie_right ⟨a, LieSubmodule.mem_top _⟩ b₁ b₂,
            map_sub,
            show (⟨⁅H.mkQ b₂, ((⟨H.mkQ a, LieSubmodule.mem_top _⟩ :
              (⊤ : LieIdeal R (L ⧸ H))) : L ⧸ H)⁆, LieSubmodule.mem_top _⟩ :
              (⊤ : LieIdeal R (L ⧸ H))) = ⟨H.mkQ ⁅b₂, a⁆, LieSubmodule.mem_top _⟩ from
                Subtype.ext (LieHom.map_lie H.mkQ b₂ a).symm,
            show (⟨⁅H.mkQ b₁, ((⟨H.mkQ a, LieSubmodule.mem_top _⟩ :
              (⊤ : LieIdeal R (L ⧸ H))) : L ⧸ H)⁆, LieSubmodule.mem_top _⟩ :
              (⊤ : LieIdeal R (L ⧸ H))) = ⟨H.mkQ ⁅b₁, a⁆, LieSubmodule.mem_top _⟩ from
                Subtype.ext (LieHom.map_lie H.mkQ b₁ a).symm,
            hfw, hfw])
        (fun u₁ u₂ v₁ v₂ ↦ by
          obtain ⟨a₁, ha₁⟩ := H.surjective_mkQ (u₁ : L ⧸ H)
          obtain ⟨a₂, ha₂⟩ := H.surjective_mkQ (u₂ : L ⧸ H)
          obtain ⟨b₁, rfl⟩ := H.surjective_mkQ v₁
          obtain ⟨b₂, rfl⟩ := H.surjective_mkQ v₂
          obtain rfl : u₁ = ⟨H.mkQ a₁, LieSubmodule.mem_top _⟩ := Subtype.ext ha₁.symm
          obtain rfl : u₂ = ⟨H.mkQ a₂, LieSubmodule.mem_top _⟩ := Subtype.ext ha₂.symm
          rw [hfw, hfw, ← LieHom.map_lie, bracket_wedge,
            show (⟨⁅((⟨H.mkQ a₁, LieSubmodule.mem_top _⟩ :
              (⊤ : LieIdeal R (L ⧸ H))) : L ⧸ H), H.mkQ b₁⁆, LieSubmodule.mem_top _⟩ :
              (⊤ : LieIdeal R (L ⧸ H))) = ⟨H.mkQ ⁅a₁, b₁⁆, LieSubmodule.mem_top _⟩ from
                Subtype.ext (LieHom.map_lie H.mkQ a₁ b₁).symm,
            ← LieHom.map_lie H.mkQ a₂ b₂, hfw])
        (fun _ u' u v ↦ by
          obtain ⟨a', ha'⟩ := H.surjective_mkQ (u' : L ⧸ H)
          obtain ⟨a, ha⟩ := H.surjective_mkQ (u : L ⧸ H)
          obtain ⟨b, rfl⟩ := H.surjective_mkQ v
          obtain rfl : u' = ⟨H.mkQ a', LieSubmodule.mem_top _⟩ := Subtype.ext ha'.symm
          obtain rfl : u = ⟨H.mkQ a, LieSubmodule.mem_top _⟩ := Subtype.ext ha.symm
          rw [hfbrace, hfw, ← LieHom.map_lie, bracket_qBraceExt_wedge, map_add,
            show ⁅q • (⟨H.mkQ a', LieSubmodule.mem_top _⟩ : (⊤ : LieIdeal R (L ⧸ H))),
              ⟨H.mkQ a, LieSubmodule.mem_top _⟩⁆ = ⟨H.mkQ ⁅q • a', a⁆, LieSubmodule.mem_top _⟩ from
                Subtype.ext (by
                  change ⁅q • H.mkQ a', H.mkQ a⁆ = H.mkQ ⁅q • a', a⁆
                  rw [← map_nsmul H.mkQ q a', LieHom.map_lie]),
            show ⁅q • ((⟨H.mkQ a', LieSubmodule.mem_top _⟩ :
              (⊤ : LieIdeal R (L ⧸ H))) : L ⧸ H), H.mkQ b⁆ = H.mkQ ⁅q • a', b⁆ from by
                change ⁅q • H.mkQ a', H.mkQ b⁆ = H.mkQ ⁅q • a', b⁆
                rw [← map_nsmul H.mkQ q a', LieHom.map_lie],
            hfw, hfw]; rfl)
        (fun _ r r' u₁ u₂ ↦ by
          obtain ⟨a₁, ha₁⟩ := H.surjective_mkQ (u₁ : L ⧸ H)
          obtain ⟨a₂, ha₂⟩ := H.surjective_mkQ (u₂ : L ⧸ H)
          obtain rfl : u₁ = ⟨H.mkQ a₁, LieSubmodule.mem_top _⟩ := Subtype.ext ha₁.symm
          obtain rfl : u₂ = ⟨H.mkQ a₂, LieSubmodule.mem_top _⟩ := Subtype.ext ha₂.symm
          rw [show r • (⟨H.mkQ a₁, LieSubmodule.mem_top _⟩ : (⊤ : LieIdeal R (L ⧸ H))) +
              r' • ⟨H.mkQ a₂, LieSubmodule.mem_top _⟩ =
                ⟨H.mkQ (r • a₁ + r' • a₂), LieSubmodule.mem_top _⟩ from
                  Subtype.ext (by simp [map_add, map_smul]),
            hfbrace, hfbrace, hfbrace, ← map_smul, ← map_smul, ← map_add,
            show (⟨r • a₁ + r' • a₂, LieSubmodule.mem_top _⟩ : (⊤ : LieIdeal R L)) =
              r • ⟨a₁, LieSubmodule.mem_top _⟩ + r' • ⟨a₂, LieSubmodule.mem_top _⟩ from rfl,
            qBraceExt_add, qBraceExt_smul, qBraceExt_smul])
        (fun _ u₁ u₂ ↦ by
          obtain ⟨a₁, ha₁⟩ := H.surjective_mkQ (u₁ : L ⧸ H)
          obtain ⟨a₂, ha₂⟩ := H.surjective_mkQ (u₂ : L ⧸ H)
          obtain rfl : u₁ = ⟨H.mkQ a₁, LieSubmodule.mem_top _⟩ := Subtype.ext ha₁.symm
          obtain rfl : u₂ = ⟨H.mkQ a₂, LieSubmodule.mem_top _⟩ := Subtype.ext ha₂.symm
          rw [hfbrace, hfbrace, ← LieHom.map_lie, bracket_qBraceExt,
            show q • (⟨H.mkQ a₁, LieSubmodule.mem_top _⟩ : (⊤ : LieIdeal R (L ⧸ H))) =
              ⟨H.mkQ (q • a₁), LieSubmodule.mem_top _⟩ from
                Subtype.ext (map_nsmul H.mkQ q a₁).symm,
            show q • ((⟨H.mkQ a₂, LieSubmodule.mem_top _⟩ :
              (⊤ : LieIdeal R (L ⧸ H))) : L ⧸ H) = H.mkQ (q • a₂) from
                (map_nsmul H.mkQ q a₂).symm,
            hfw]; rfl)
        (fun _ u v ↦ by
          obtain ⟨a, ha⟩ := H.surjective_mkQ (u : L ⧸ H)
          obtain ⟨b, rfl⟩ := H.surjective_mkQ v
          obtain rfl : u = ⟨H.mkQ a, LieSubmodule.mem_top _⟩ := Subtype.ext ha.symm
          rw [show (⟨⁅((⟨H.mkQ a, LieSubmodule.mem_top _⟩ :
              (⊤ : LieIdeal R (L ⧸ H))) : L ⧸ H), H.mkQ b⁆, LieSubmodule.mem_top _⟩ :
              (⊤ : LieIdeal R (L ⧸ H))) = ⟨H.mkQ ⁅a, b⁆, LieSubmodule.mem_top _⟩ from
                Subtype.ext (LieHom.map_lie H.mkQ a b).symm,
            hfbrace, hfw, ← map_nsmul, ← qBraceExt_lie ⟨a, LieSubmodule.mem_top _⟩ b])
        (fun u ↦ by
          obtain ⟨a, ha⟩ := H.surjective_mkQ (u : L ⧸ H)
          obtain rfl : u = ⟨H.mkQ a, LieSubmodule.mem_top _⟩ := Subtype.ext ha.symm
          change fw ⟨H.mkQ a, LieSubmodule.mem_top _⟩ (H.mkQ a) = 0
          rw [hfw, wedge_self_eq_zero, map_zero])
    have hψ_comp : ψ.comp (qExteriorQuot q H) = I.mkQ := by
      refine QExterior.hom_ext (fun h g ↦ ?_) (fun hq h ↦ ?_)
      · simp only [LieHom.comp_apply, qExteriorQuot_wedge, ψ, qExteriorLift_wedge]
        exact hfw (h : L) g
      · simp only [LieHom.comp_apply, qExteriorQuot_qBraceExt, ψ,
          qExteriorLift_qBraceExt_of_pos (hq := hq)]
        exact hfbrace (h : L)
    intro y hy
    rw [LieHom.mem_ker] at hy
    rw [← LieIdeal.mkQ_eq_zero (I := I), ← DFunLike.congr_fun hψ_comp y, LieHom.comp_apply, hy,
      map_zero]

/-- Exactness in ideal/subalgebra form: `(qExteriorIncl q H).range = (qExteriorQuot q H).ker`. -/
theorem range_qExteriorIncl_eq_ker_qExteriorQuot (q : ℕ) (H : LieIdeal R L) :
    (qExteriorIncl q H).range = (qExteriorQuot q H).ker.toLieSubalgebra := by
  rw [← qExteriorInclIdeal_toLieSubalgebra, qExteriorInclIdeal_eq_ker_qExteriorQuot]

/-- **Proposition (`\label{prop1}`)**: the sequence `qExteriorIncl q H` followed by
`qExteriorQuot q H` is exact (`Function.Exact`). -/
theorem exact_qExteriorIncl_qExteriorQuot (q : ℕ) (H : LieIdeal R L) :
    Function.Exact (qExteriorIncl q H) (qExteriorQuot q H) := fun y ↦ by
  rw [← LieHom.mem_ker, ← qExteriorInclIdeal_eq_ker_qExteriorQuot q H, mem_qExteriorInclIdeal_iff,
    LieHom.mem_range, Set.mem_range]

/-- Canonical Lie algebra equivalence `(QExterior R q L ⊤ ⧸ qExteriorInclIdeal q H) ≃ₗ⁅R⁆
QExterior R q (L ⧸ H) ⊤` (`\label{prop1}`). -/
noncomputable def qExterior_quotIncl_equiv (q : ℕ) (H : LieIdeal R L) :
    (QExterior R q L ⊤ ⧸ qExteriorInclIdeal q H) ≃ₗ⁅R⁆ QExterior R q (L ⧸ H) ⊤ :=
  (quotientIdealEquivOfEq (qExteriorInclIdeal_eq_ker_qExteriorQuot q H)).trans
    ((qExteriorQuot q H).quotKerEquivOfSurjective (qExteriorQuot_surjective q H))

@[simp, grind =]
theorem qExterior_quotIncl_equiv_mk (q : ℕ) (H : LieIdeal R L) (x : QExterior R q L ⊤) :
    qExterior_quotIncl_equiv q H (LieSubmodule.Quotient.mk x) = qExteriorQuot q H x := by
  dsimp [qExterior_quotIncl_equiv]
  rw [quotientIdealEquivOfEq_mk, LieHom.quotKerEquivOfSurjective_apply_mk]

@[simp, grind =]
theorem qExterior_quotIncl_equiv_symm_apply (q : ℕ) (H : LieIdeal R L) (x : QExterior R q L ⊤) :
    (qExterior_quotIncl_equiv q H).symm (qExteriorQuot q H x) = LieSubmodule.Quotient.mk x := by
  rw [← qExterior_quotIncl_equiv_mk q H x, LieEquiv.symm_apply_apply]

end Prop1

/-! ### 2. Injectivity of $\xi^\wedge$ on free Lie algebras (`Lemma lemma1`) -/

section WedgeIdentities

variable {R : Type uR} [CommRing R] {q : ℕ} {L : Type uL} [LieRing L] [LieAlgebra R L]

/-- Bilinear identity `ξ^∧(m₁) ∧ ξ^∧(m₂) = [m₁, m₂]` in `QExterior R q L ⊤`. -/
theorem wedge_xiExterior (m₁ m₂ : QExterior R q L ⊤) :
    wedge q ⟨xiExterior R q L ⊤ m₁, LieSubmodule.mem_top _⟩ (xiExterior R q L ⊤ m₂) = ⁅m₁, m₂⁆ := by
  obtain ⟨x₁, rfl⟩ := qExteriorMk_surjective R q L ⊤ m₁
  obtain ⟨x₂, rfl⟩ := qExteriorMk_surjective R q L ⊤ m₂
  rw [← LieHom.map_lie, ← tm_xiTensor x₁ x₂, qExteriorMk_tm]
  congr 1
  · exact Subtype.ext (xiExterior_qExteriorMk x₁)
  · exact xiExterior_qExteriorMk x₂

/-- Action-wedge identity `a ∧ ξ^∧(m) = qExteriorAct R q L ⊤ a m` in `QExterior R q L ⊤`. -/
theorem wedge_right_xiExterior (a : L) (m : QExterior R q L ⊤) :
    wedge q ⟨a, LieSubmodule.mem_top _⟩ (xiExterior R q L ⊤ m) = qExteriorAct R q L ⊤ a m := by
  induction m using QExterior.induction_on with
  | wedge_mem h g =>
    rw [xiExterior_wedge, wedge_lie_right, qExteriorAct_wedge]
    have h1 : wedge (R := R) q ⟨⁅g, a⁆, LieSubmodule.mem_top ⁅g, a⁆⟩ (h : L) =
        wedge (R := R) q h ⁅a, g⁆ := by
      rw [wedge_skew ⟨⁅g, a⁆, LieSubmodule.mem_top ⁅g, a⁆⟩ h, ← wedge_neg_right]
      congr 1
      exact lie_skew a g
    have h2 : wedge (R := R) q ⟨⁅(h : L), a⁆, LieSubmodule.mem_top ⁅(h : L), a⁆⟩ g =
        -wedge (R := R) q ⟨⁅a, (h : L)⁆, LieSubmodule.mem_top ⁅a, (h : L)⁆⟩ g := by
      rw [show (⟨⁅(h : L), a⁆, LieSubmodule.mem_top ⁅(h : L), a⁆⟩ : (⊤ : LieIdeal R L)) =
        -⟨⁅a, (h : L)⁆, LieSubmodule.mem_top ⁅a, (h : L)⁆⟩ from
          Subtype.ext (lie_skew (h : L) a).symm,
        wedge_neg_left]
    rw [h1, h2, sub_neg_eq_add, add_comm]
  | qBraceExt_mem h =>
    rw [xiExterior_qBraceExt, wedge_nsmul_right, qExteriorAct_qBraceExt,
      wedge_skew ⟨a, LieSubmodule.mem_top a⟩ h, smul_neg, ← qBraceExt_lie h a, ← qBraceExt_neg]
    congr 1
    exact Subtype.ext (lie_skew a (h : L))
  | zero_mem => simp
  | add_mem _ _ ih₁ ih₂ => rw [map_add, wedge_add_right, map_add, ih₁, ih₂]
  | smul_mem _ _ ih => rw [map_smul, wedge_smul_right, map_smul, ih]

/-- Jacobi-like cyclic wedge identity `[a₁, a₂] ∧ a₃ + [a₂, a₃] ∧ a₁ + [a₃, a₁] ∧ a₂ = 0`. -/
theorem wedge_jacobi (a₁ a₂ a₃ : L) :
    wedge (R := R) q ⟨⁅a₁, a₂⁆, LieSubmodule.mem_top ⁅a₁, a₂⁆⟩ a₃ +
      wedge (R := R) q ⟨⁅a₂, a₃⁆, LieSubmodule.mem_top ⁅a₂, a₃⁆⟩ a₁ +
      wedge (R := R) q ⟨⁅a₃, a₁⁆, LieSubmodule.mem_top ⁅a₃, a₁⁆⟩ a₂ = 0 := by
  have h := wedge_lie_left (R := R) (q := q) (H := ⊤)
    ⟨a₁, LieSubmodule.mem_top a₁⟩ ⟨a₂, LieSubmodule.mem_top a₂⟩ a₃
  have hbr : (⟨⁅a₁, a₂⁆, LieSubmodule.mem_top ⁅a₁, a₂⁆⟩ : (⊤ : LieIdeal R L)) =
      ⁅(⟨a₁, LieSubmodule.mem_top a₁⟩ : (⊤ : LieIdeal R L)),
        (⟨a₂, LieSubmodule.mem_top a₂⟩ : (⊤ : LieIdeal R L))⁆ := rfl
  rw [hbr, h,
    wedge_skew ⟨a₁, LieSubmodule.mem_top a₁⟩ ⟨⁅a₂, a₃⁆, LieSubmodule.mem_top ⁅a₂, a₃⁆⟩,
    wedge_skew ⟨a₂, LieSubmodule.mem_top a₂⟩ ⟨⁅a₁, a₃⁆, LieSubmodule.mem_top ⁅a₁, a₃⁆⟩,
    show (⟨⁅a₁, a₃⁆, LieSubmodule.mem_top ⁅a₁, a₃⁆⟩ : (⊤ : LieIdeal R L)) =
      -⟨⁅a₃, a₁⁆, LieSubmodule.mem_top ⁅a₃, a₁⁆⟩ from
        Subtype.ext (lie_skew a₁ a₃).symm,
    wedge_neg_left]
  abel

/-- Cyclic action-wedge identity in `QExterior R q L ⊤`. -/
theorem act_wedge_jacobi (a₁ a₂ a₃ : L) :
    qExteriorAct R q L ⊤ a₁ (wedge (R := R) q ⟨a₂, LieSubmodule.mem_top a₂⟩ a₃) +
      qExteriorAct R q L ⊤ a₂ (wedge (R := R) q ⟨a₃, LieSubmodule.mem_top a₃⟩ a₁) +
      qExteriorAct R q L ⊤ a₃ (wedge (R := R) q ⟨a₁, LieSubmodule.mem_top a₁⟩ a₂) = 0 := by
  have hswap (x y z : L) :
      wedge (R := R) q ⟨y, LieSubmodule.mem_top y⟩ ⁅x, z⁆ =
        wedge (R := R) q ⟨⁅z, x⁆, LieSubmodule.mem_top ⁅z, x⁆⟩ y := by
    rw [wedge_skew ⟨y, LieSubmodule.mem_top y⟩ ⟨⁅x, z⁆, LieSubmodule.mem_top ⁅x, z⁆⟩,
      show (⟨⁅x, z⁆, LieSubmodule.mem_top ⁅x, z⁆⟩ : (⊤ : LieIdeal R L)) =
        -⟨⁅z, x⁆, LieSubmodule.mem_top ⁅z, x⁆⟩ from
          Subtype.ext (lie_skew x z).symm,
      wedge_neg_left, neg_neg]
  simp only [qExteriorAct_wedge, hswap]
  have hj := wedge_jacobi (R := R) (q := q) a₁ a₂ a₃
  calc
    wedge (R := R) q ⟨⁅a₁, a₂⁆, LieSubmodule.mem_top ⁅a₁, a₂⁆⟩ a₃ +
        wedge (R := R) q ⟨⁅a₃, a₁⁆, LieSubmodule.mem_top ⁅a₃, a₁⁆⟩ a₂ +
      (wedge (R := R) q ⟨⁅a₂, a₃⁆, LieSubmodule.mem_top ⁅a₂, a₃⁆⟩ a₁ +
        wedge (R := R) q ⟨⁅a₁, a₂⁆, LieSubmodule.mem_top ⁅a₁, a₂⁆⟩ a₃) +
      (wedge (R := R) q ⟨⁅a₃, a₁⁆, LieSubmodule.mem_top ⁅a₃, a₁⁆⟩ a₂ +
        wedge (R := R) q ⟨⁅a₂, a₃⁆, LieSubmodule.mem_top ⁅a₂, a₃⁆⟩ a₁)
      = (wedge (R := R) q ⟨⁅a₁, a₂⁆, LieSubmodule.mem_top ⁅a₁, a₂⁆⟩ a₃ +
          wedge (R := R) q ⟨⁅a₂, a₃⁆, LieSubmodule.mem_top ⁅a₂, a₃⁆⟩ a₁ +
          wedge (R := R) q ⟨⁅a₃, a₁⁆, LieSubmodule.mem_top ⁅a₃, a₁⁆⟩ a₂) +
        (wedge (R := R) q ⟨⁅a₁, a₂⁆, LieSubmodule.mem_top ⁅a₁, a₂⁆⟩ a₃ +
          wedge (R := R) q ⟨⁅a₂, a₃⁆, LieSubmodule.mem_top ⁅a₂, a₃⁆⟩ a₁ +
          wedge (R := R) q ⟨⁅a₃, a₁⁆, LieSubmodule.mem_top ⁅a₃, a₁⁆⟩ a₂) := by abel
    _ = 0 := by rw [hj, zero_add]

end WedgeIdentities

section FreeLieTwistExt

private noncomputable def freeGenLin (R : Type uR) [CommRing R] (X : Type uX) :
    (X →₀ R) →ₗ[R] FreeLieAlgebra R X :=
  Finsupp.llift (FreeLieAlgebra R X) R R X (FreeLieAlgebra.of R)

private lemma freeGenLin_single (R : Type uR) [CommRing R] (X : Type uX) (x : X) :
    freeGenLin R X (Finsupp.single x 1) = FreeLieAlgebra.of R x := by
  simp [freeGenLin, Finsupp.sum_single_index]

@[ext]
private structure TwistExt (R : Type uR) [CommRing R] (q : ℕ) (X : Type uX) where
  fst : QExterior R q (FreeLieAlgebra R X) ⊤
  snd : X →₀ R

namespace TwistExt

section TwistExtLie

variable {R : Type uR} [CommRing R] {q : ℕ} {X : Type uX}

private noncomputable instance instZero : Zero (TwistExt R q X) := ⟨⟨0, 0⟩⟩
private noncomputable instance instAdd : Add (TwistExt R q X) :=
  ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
private noncomputable instance instNeg : Neg (TwistExt R q X) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
private noncomputable instance instSub : Sub (TwistExt R q X) :=
  ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
private noncomputable instance instSMulR : SMul R (TwistExt R q X) :=
  ⟨fun r x ↦ ⟨r • x.fst, r • x.snd⟩⟩

private noncomputable instance instAddCommGroup : AddCommGroup (TwistExt R q X) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul := nsmulRec
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  zsmul := zsmulRec
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  add_comm _ _ := by ext <;> exact add_comm _ _

private noncomputable instance instModule : Module R (TwistExt R q X) where
  one_smul _ := by ext <;> exact one_smul R _
  mul_smul _ _ _ := by ext <;> exact mul_smul _ _ _
  smul_zero _ := by ext <;> exact smul_zero _
  smul_add _ _ _ := by ext <;> exact smul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_smul _ _ _
  zero_smul _ := by ext <;> exact zero_smul R _

@[simp] private lemma zero_fst : (0 : TwistExt R q X).fst = 0 := rfl
@[simp] private lemma zero_snd : (0 : TwistExt R q X).snd = 0 := rfl
@[simp] private lemma add_fst (x y : TwistExt R q X) : (x + y).fst = x.fst + y.fst := rfl
@[simp] private lemma add_snd (x y : TwistExt R q X) : (x + y).snd = x.snd + y.snd := rfl
@[simp] private lemma neg_fst (x : TwistExt R q X) : (-x).fst = -x.fst := rfl
@[simp] private lemma neg_snd (x : TwistExt R q X) : (-x).snd = -x.snd := rfl
@[simp] private lemma sub_fst (x y : TwistExt R q X) : (x - y).fst = x.fst - y.fst := rfl
@[simp] private lemma sub_snd (x y : TwistExt R q X) : (x - y).snd = x.snd - y.snd := rfl
@[simp] private lemma smul_fst (r : R) (x : TwistExt R q X) : (r • x).fst = r • x.fst := rfl
@[simp] private lemma smul_snd (r : R) (x : TwistExt R q X) : (r • x).snd = r • x.snd := rfl
@[simp] private lemma nsmul_fst (n : ℕ) (x : TwistExt R q X) : (n • x).fst = n • x.fst := by
  induction n with | zero => simp | succ _ ih => simp [succ_nsmul, ih]
@[simp] private lemma nsmul_snd (n : ℕ) (x : TwistExt R q X) : (n • x).snd = n • x.snd := by
  induction n with | zero => simp | succ _ ih => simp [succ_nsmul, ih]

private noncomputable instance instBracket : Bracket (TwistExt R q X) (TwistExt R q X) where
  bracket x y :=
    ⟨⁅x.fst, y.fst⁆ + qExteriorAct R q (FreeLieAlgebra R X) ⊤ (freeGenLin R X x.snd) y.fst -
        qExteriorAct R q (FreeLieAlgebra R X) ⊤ (freeGenLin R X y.snd) x.fst +
        wedge q ⟨freeGenLin R X x.snd, LieSubmodule.mem_top _⟩ (freeGenLin R X y.snd),
      0⟩

@[simp]
private lemma bracket_fst (x y : TwistExt R q X) :
    ⁅x, y⁆.fst =
      ⁅x.fst, y.fst⁆ + qExteriorAct R q (FreeLieAlgebra R X) ⊤ (freeGenLin R X x.snd) y.fst -
        qExteriorAct R q (FreeLieAlgebra R X) ⊤ (freeGenLin R X y.snd) x.fst +
        wedge q ⟨freeGenLin R X x.snd, LieSubmodule.mem_top _⟩ (freeGenLin R X y.snd) :=
  rfl

@[simp] private lemma bracket_snd (x y : TwistExt R q X) : ⁅x, y⁆.snd = 0 := rfl

private lemma bracket_skew (x y : TwistExt R q X) : ⁅x, y⁆ = -⁅y, x⁆ := by
  ext
  · simp only [bracket_fst, neg_fst]
    rw [← lie_skew y.fst x.fst,
      wedge_skew ⟨freeGenLin R X x.snd, LieSubmodule.mem_top _⟩
        ⟨freeGenLin R X y.snd, LieSubmodule.mem_top _⟩]
    abel
  · simp

private lemma act_bdry_free (m n : QExterior R q (FreeLieAlgebra R X) ⊤) :
    qExteriorAct R q (FreeLieAlgebra R X) ⊤ (xiExterior R q (FreeLieAlgebra R X) ⊤ m) n =
      ⁅m, n⁆ := by
  have h := (qExteriorCrossedModule R q (FreeLieAlgebra R X) ⊤).act_bdry m n
  rwa [qExteriorCrossedModule_bdry_def, qExteriorCrossedModule_act_def] at h

private lemma bdry_act_free (a : FreeLieAlgebra R X) (m : QExterior R q (FreeLieAlgebra R X) ⊤) :
    xiExterior R q (FreeLieAlgebra R X) ⊤ (qExteriorAct R q (FreeLieAlgebra R X) ⊤ a m) =
      ⁅a, xiExterior R q (FreeLieAlgebra R X) ⊤ m⁆ := by
  have h := (qExteriorCrossedModule R q (FreeLieAlgebra R X) ⊤).bdry_act a m
  rwa [qExteriorCrossedModule_bdry_def, qExteriorCrossedModule_act_def] at h

private lemma bracket_right_snd_zero (x y : TwistExt R q X) (hy : y.snd = 0) :
    ⁅x, y⁆.fst =
      qExteriorAct R q (FreeLieAlgebra R X) ⊤
        (xiExterior R q (FreeLieAlgebra R X) ⊤ x.fst + freeGenLin R X x.snd) y.fst := by
  rw [bracket_fst, hy, map_zero, map_zero, LieDerivation.zero_apply, wedge_zero_right, sub_zero,
    add_zero, map_add, LieDerivation.add_apply, act_bdry_free]

private noncomputable instance instLieRing : LieRing (TwistExt R q X) where
  add_lie x y z := by
    ext
    · simp only [bracket_fst, add_fst, add_snd, map_add, add_lie, LieDerivation.add_apply,
        show (⟨freeGenLin R X x.snd + freeGenLin R X y.snd, LieSubmodule.mem_top _⟩ :
          (⊤ : LieIdeal R (FreeLieAlgebra R X))) =
            ⟨freeGenLin R X x.snd, LieSubmodule.mem_top _⟩ +
              ⟨freeGenLin R X y.snd, LieSubmodule.mem_top _⟩ from rfl,
        wedge_add_left]
      abel
    · simp
  lie_add x y z := by
    ext
    · simp only [bracket_fst, add_fst, add_snd, map_add, lie_add, LieDerivation.add_apply,
        wedge_add_right]
      abel
    · simp
  lie_self x := by
    ext
    · rw [bracket_fst, lie_self, zero_add, sub_self, zero_add]
      exact wedge_self_eq_zero ⟨freeGenLin R X x.snd, LieSubmodule.mem_top _⟩
    · simp
  leibniz_lie x y z := by
    let F := FreeLieAlgebra R X
    let M := QExterior R q F ⊤
    let μ := xiExterior R q F ⊤
    let act := qExteriorAct R q F ⊤
    let σ := freeGenLin R X
    let dx : F := μ x.fst + σ x.snd
    let dy : F := μ y.fst + σ y.snd
    let dz : F := μ z.fst + σ z.snd
    have h1 : ⁅x, ⁅y, z⁆⁆.fst = act dx ⁅y, z⁆.fst :=
      bracket_right_snd_zero x ⁅y, z⁆ (bracket_snd y z)
    have h2 : ⁅⁅x, y⁆, z⁆.fst = -act dz ⁅x, y⁆.fst := by
      rw [bracket_skew ⁅x, y⁆ z, neg_fst, bracket_right_snd_zero z ⁅x, y⁆ (bracket_snd x y)]
    have h3 : ⁅y, ⁅x, z⁆⁆.fst = -act dy ⁅z, x⁆.fst := by
      rw [bracket_skew x z, bracket_right_snd_zero y (-⁅z, x⁆) (by simp), neg_fst, map_neg]
    have hact_deriv (a : F) (m n : M) : act a ⁅m, n⁆ = ⁅act a m, n⁆ + ⁅m, act a n⁆ := by
      rw [LieDerivation.apply_lie_eq_add, add_comm]
    have ht1 : act (μ x.fst) ⁅y.fst, z.fst⁆ + act (μ y.fst) ⁅z.fst, x.fst⁆ +
        act (μ z.fst) ⁅x.fst, y.fst⁆ = 0 := by
      dsimp only [F, M, act, μ]
      simp only [act_bdry_free]
      rw [leibniz_lie x.fst y.fst z.fst, ← lie_skew ⁅x.fst, y.fst⁆ z.fst,
        ← lie_skew x.fst z.fst, lie_neg]
      abel
    have ht2 :
        (act (μ x.fst) (act (σ y.snd) z.fst - act (σ z.snd) y.fst) +
          act (σ x.snd) ⁅y.fst, z.fst⁆) +
        (act (μ y.fst) (act (σ z.snd) x.fst - act (σ x.snd) z.fst) +
          act (σ y.snd) ⁅z.fst, x.fst⁆) +
        (act (μ z.fst) (act (σ x.snd) y.fst - act (σ y.snd) x.fst) +
          act (σ z.snd) ⁅x.fst, y.fst⁆) = 0 := by
      simp only [map_sub, hact_deriv]
      dsimp only [F, M, act, μ, σ]
      simp only [act_bdry_free]
      rw [← lie_skew
          (qExteriorAct R q (FreeLieAlgebra R X) ⊤ (freeGenLin R X x.snd) y.fst) z.fst,
        ← lie_skew
          (qExteriorAct R q (FreeLieAlgebra R X) ⊤ (freeGenLin R X y.snd) z.fst) x.fst,
        ← lie_skew
          (qExteriorAct R q (FreeLieAlgebra R X) ⊤ (freeGenLin R X z.snd) x.fst) y.fst]
      abel
    have ht3 (a : M) (b c : F) :
        act (μ a) (wedge (R := R) q ⟨b, LieSubmodule.mem_top b⟩ c) +
          (act b (act c a) - act c (act b a)) = 0 := by
      have h : act (μ a) (wedge (R := R) q ⟨b, LieSubmodule.mem_top b⟩ c) =
          -act ⁅b, c⁆ a := by
        dsimp only [act, μ]
        rw [act_bdry_free, ← lie_skew, ← act_bdry_free, xiExterior_wedge]
      rw [h, LieHom.map_lie, LieDerivation.lie_apply, neg_add_cancel]
    have ht4 :
        act (σ x.snd) (wedge (R := R) q ⟨σ y.snd, LieSubmodule.mem_top _⟩ (σ z.snd)) +
        act (σ y.snd) (wedge (R := R) q ⟨σ z.snd, LieSubmodule.mem_top _⟩ (σ x.snd)) +
        act (σ z.snd) (wedge (R := R) q ⟨σ x.snd, LieSubmodule.mem_top _⟩ (σ y.snd)) = 0 :=
      act_wedge_jacobi (σ x.snd) (σ y.snd) (σ z.snd)
    have hsum : act dx ⁅y, z⁆.fst + act dy ⁅z, x⁆.fst + act dz ⁅x, y⁆.fst = 0 := by
      have hexp : act dx ⁅y, z⁆.fst + act dy ⁅z, x⁆.fst + act dz ⁅x, y⁆.fst =
          (act (μ x.fst) ⁅y.fst, z.fst⁆ + act (μ y.fst) ⁅z.fst, x.fst⁆ +
            act (μ z.fst) ⁅x.fst, y.fst⁆) +
          ((act (μ x.fst) (act (σ y.snd) z.fst - act (σ z.snd) y.fst) +
              act (σ x.snd) ⁅y.fst, z.fst⁆) +
            (act (μ y.fst) (act (σ z.snd) x.fst - act (σ x.snd) z.fst) +
              act (σ y.snd) ⁅z.fst, x.fst⁆) +
            (act (μ z.fst) (act (σ x.snd) y.fst - act (σ y.snd) x.fst) +
              act (σ z.snd) ⁅x.fst, y.fst⁆)) +
          (act (μ x.fst) (wedge (R := R) q ⟨σ y.snd, LieSubmodule.mem_top _⟩ (σ z.snd)) +
            (act (σ y.snd) (act (σ z.snd) x.fst) - act (σ z.snd) (act (σ y.snd) x.fst))) +
          (act (μ y.fst) (wedge (R := R) q ⟨σ z.snd, LieSubmodule.mem_top _⟩ (σ x.snd)) +
            (act (σ z.snd) (act (σ x.snd) y.fst) - act (σ x.snd) (act (σ z.snd) y.fst))) +
          (act (μ z.fst) (wedge (R := R) q ⟨σ x.snd, LieSubmodule.mem_top _⟩ (σ y.snd)) +
            (act (σ x.snd) (act (σ y.snd) z.fst) - act (σ y.snd) (act (σ x.snd) z.fst))) +
          (act (σ x.snd) (wedge (R := R) q ⟨σ y.snd, LieSubmodule.mem_top _⟩ (σ z.snd)) +
            act (σ y.snd) (wedge (R := R) q ⟨σ z.snd, LieSubmodule.mem_top _⟩ (σ x.snd)) +
            act (σ z.snd) (wedge (R := R) q ⟨σ x.snd, LieSubmodule.mem_top _⟩ (σ y.snd))) := by
        simp only [dx, dy, dz, map_add, LieDerivation.add_apply, bracket_fst, map_sub]
        abel
      rw [hexp, ht1, ht2, ht3 x.fst (σ y.snd) (σ z.snd), ht3 y.fst (σ z.snd) (σ x.snd),
        ht3 z.fst (σ x.snd) (σ y.snd), ht4, zero_add, zero_add, zero_add, zero_add, zero_add]
    ext
    · rw [add_fst, h1, h2, h3, ← sub_eq_zero]
      calc
        act dx ⁅y, z⁆.fst - (-act dz ⁅x, y⁆.fst + -act dy ⁅z, x⁆.fst) =
            act dx ⁅y, z⁆.fst + act dy ⁅z, x⁆.fst + act dz ⁅x, y⁆.fst := by abel
        _ = 0 := hsum
    · simp

private noncomputable instance instLieAlgebra : LieAlgebra R (TwistExt R q X) where
  lie_smul r x y := by
    ext
    · simp only [bracket_fst, smul_fst, smul_snd, map_smul, lie_smul, LieDerivation.smul_apply,
        wedge_smul_right, smul_add, smul_sub]
    · simp

end TwistExtLie

private noncomputable def piD (R : Type uR) [CommRing R] (q : ℕ) (X : Type uX) :
    TwistExt R q X →ₗ⁅R⁆ FreeLieAlgebra R X where
  toFun x := xiExterior R q (FreeLieAlgebra R X) ⊤ x.fst + freeGenLin R X x.snd
  map_add' _ _ := by simp only [add_fst, add_snd, map_add]; abel
  map_smul' _ _ := by simp only [smul_fst, smul_snd, map_smul, RingHom.id_apply, smul_add]
  map_lie' {x y} := by
    simp only [bracket_fst, bracket_snd, map_zero, add_zero, map_add, map_sub, LieHom.map_lie,
      bdry_act_free, xiExterior_wedge, ← lie_skew (freeGenLin R X y.snd) _]
    rw [add_lie, lie_add, lie_add]
    abel

private noncomputable def phiN (R : Type uR) [CommRing R] (q : ℕ) (X : Type uX) :
    (X →₀ R) →ₗ[R] TwistExt R q X where
  toFun w := ⟨qBraceExt q ⟨freeGenLin R X w, LieSubmodule.mem_top _⟩, -(q • w)⟩
  map_add' w₁ w₂ := by
    apply TwistExt.ext
    · simp only [add_fst, map_add]
      rw [← qBraceExt_add]; rfl
    · simp only [add_snd, smul_add, neg_add]
  map_smul' r w := by
    apply TwistExt.ext
    · simp only [smul_fst, map_smul, RingHom.id_apply]
      rw [← qBraceExt_smul]; rfl
    · simp only [smul_snd, RingHom.id_apply, smul_neg, ← Nat.cast_smul_eq_nsmul R,
        smul_comm (q : R) r w]

private noncomputable def idealN (R : Type uR) [CommRing R] (q : ℕ) (X : Type uX) :
    LieIdeal R (TwistExt R q X) where
  __ := LinearMap.range (phiN R q X)
  lie_mem {x _} hy := by
    obtain ⟨w, rfl⟩ := hy
    have hzero : ⁅x, phiN R q X w⁆ = 0 := by
      ext
      · simp only [bracket_fst, phiN, LinearMap.coe_mk, AddHom.coe_mk, map_neg, map_nsmul,
          zero_fst]
        have h1 : ⁅x.fst, qBraceExt (R := R) q ⟨freeGenLin R X w, LieSubmodule.mem_top _⟩⁆ =
            -(q • qExteriorAct R q (FreeLieAlgebra R X) ⊤ (freeGenLin R X w) x.fst) := by
          rw [← lie_skew, ← act_bdry_free, xiExterior_qBraceExt, ← Nat.cast_smul_eq_nsmul R,
            map_smul, LieDerivation.smul_apply, Nat.cast_smul_eq_nsmul]
        have h2 : qExteriorAct R q (FreeLieAlgebra R X) ⊤ (freeGenLin R X x.snd)
            (qBraceExt (R := R) q ⟨freeGenLin R X w, LieSubmodule.mem_top _⟩) =
            q • wedge (R := R) q ⟨freeGenLin R X x.snd, LieSubmodule.mem_top _⟩
              (freeGenLin R X w) := by
          rw [qExteriorAct_qBraceExt,
            show (⟨⁅freeGenLin R X x.snd, (⟨freeGenLin R X w, LieSubmodule.mem_top _⟩ :
              (⊤ : LieIdeal R (FreeLieAlgebra R X)))⁆, LieSubmodule.mem_top _⟩ :
              (⊤ : LieIdeal R (FreeLieAlgebra R X))) =
              ⟨⁅freeGenLin R X x.snd, freeGenLin R X w⁆, LieSubmodule.mem_top _⟩ from rfl,
            qBraceExt_lie ⟨freeGenLin R X x.snd, LieSubmodule.mem_top _⟩ (freeGenLin R X w)]
        have h3 : wedge (R := R) q ⟨freeGenLin R X x.snd, LieSubmodule.mem_top _⟩
            (-(q • freeGenLin R X w)) =
            -(q • wedge (R := R) q ⟨freeGenLin R X x.snd, LieSubmodule.mem_top _⟩
              (freeGenLin R X w)) := by
          rw [wedge_neg_right, wedge_nsmul_right]
        rw [h1, h2, h3, LieDerivation.neg_apply, ← Nat.cast_smul_eq_nsmul R,
          LieDerivation.smul_apply, Nat.cast_smul_eq_nsmul, sub_neg_eq_add]
        abel
      · simp
    rw [hzero]
    exact (LinearMap.range (phiN R q X)).zero_mem

private lemma idealN_le_ker_piD (R : Type uR) [CommRing R] (q : ℕ) (X : Type uX) :
    idealN R q X ≤ (piD R q X).ker := by
  rintro _ ⟨w, rfl⟩
  rw [LieHom.mem_ker]
  simp [piD, phiN, xiExterior_qBraceExt]

private noncomputable def piQuot (R : Type uR) [CommRing R] (q : ℕ) (X : Type uX) :
    (TwistExt R q X ⧸ idealN R q X) →ₗ⁅R⁆ FreeLieAlgebra R X :=
  (idealN R q X).liftQ (piD R q X) (idealN_le_ker_piD R q X)

private noncomputable def secHom (R : Type uR) [CommRing R] (q : ℕ) (X : Type uX) :
    FreeLieAlgebra R X →ₗ⁅R⁆ (TwistExt R q X ⧸ idealN R q X) :=
  FreeLieAlgebra.lift R fun x ↦ (idealN R q X).mkQ ⟨0, Finsupp.single x 1⟩

private lemma piQuot_comp_secHom (R : Type uR) [CommRing R] (q : ℕ) (X : Type uX) :
    (piQuot R q X).comp (secHom R q X) = LieHom.id :=
  FreeLieAlgebra.hom_ext fun x ↦ by
    simp [piQuot, secHom, piD, freeGenLin_single]

private noncomputable def incHom (R : Type uR) [CommRing R] (q : ℕ) (X : Type uX) :
    QExterior R q (FreeLieAlgebra R X) ⊤ →ₗ⁅R⁆ (TwistExt R q X ⧸ idealN R q X) :=
  let j0 : QExterior R q (FreeLieAlgebra R X) ⊤ →ₗ⁅R⁆ TwistExt R q X :=
    { toFun := fun m ↦ ⟨m, 0⟩
      map_add' := fun _ _ ↦ TwistExt.ext rfl (add_zero (0 : X →₀ R)).symm
      map_smul' := fun _ _ ↦ by apply TwistExt.ext <;> simp
      map_lie' := fun {m₁ m₂} ↦ by
        apply TwistExt.ext
        · simp [bracket_fst]
        · simp }
  (idealN R q X).mkQ.comp j0

private lemma incHom_apply (R : Type uR) [CommRing R] (q : ℕ) (X : Type uX)
    (m : QExterior R q (FreeLieAlgebra R X) ⊤) :
    incHom R q X m = (idealN R q X).mkQ ⟨m, 0⟩ := by
  dsimp [incHom]

private lemma incHom_eq_secHom_comp_xiExterior (R : Type uR) [CommRing R] (q : ℕ) (X : Type uX) :
    incHom R q X = (secHom R q X).comp (xiExterior R q (FreeLieAlgebra R X) ⊤) := by
  refine QExterior.hom_ext (fun h g ↦ ?_) (fun _ h ↦ ?_)
  · obtain ⟨⟨ma, va⟩, ha⟩ := (idealN R q X).surjective_mkQ (secHom R q X (h : FreeLieAlgebra R X))
    obtain ⟨⟨mb, vb⟩, hb⟩ := (idealN R q X).surjective_mkQ (secHom R q X g)
    have hpa :
        xiExterior R q (FreeLieAlgebra R X) ⊤ ma + freeGenLin R X va =
          (h : FreeLieAlgebra R X) := by
      have h0 := DFunLike.congr_fun (piQuot_comp_secHom R q X) (h : FreeLieAlgebra R X)
      rw [LieHom.comp_apply, LieHom.id_apply, ← ha, piQuot, ← LieHom.comp_apply,
        LieIdeal.liftQ_mkQ] at h0
      dsimp only [piD] at h0
      exact h0
    have hpb : xiExterior R q (FreeLieAlgebra R X) ⊤ mb + freeGenLin R X vb = g := by
      have h0 := DFunLike.congr_fun (piQuot_comp_secHom R q X) g
      rw [LieHom.comp_apply, LieHom.id_apply, ← hb, piQuot, ← LieHom.comp_apply,
        LieIdeal.liftQ_mkQ] at h0
      dsimp only [piD] at h0
      exact h0
    have hw : wedge (R := R) q h g =
        ⁅ma, mb⁆ + qExteriorAct R q (FreeLieAlgebra R X) ⊤ (freeGenLin R X va) mb -
          qExteriorAct R q (FreeLieAlgebra R X) ⊤ (freeGenLin R X vb) ma +
          wedge (R := R) q ⟨freeGenLin R X va, LieSubmodule.mem_top _⟩ (freeGenLin R X vb) := by
      have hh : h = ⟨xiExterior R q (FreeLieAlgebra R X) ⊤ ma, LieSubmodule.mem_top _⟩ +
          ⟨freeGenLin R X va, LieSubmodule.mem_top _⟩ := Subtype.ext hpa.symm
      rw [hh, ← hpb, wedge_add_left, wedge_add_right, wedge_add_right, wedge_xiExterior,
        wedge_right_xiExterior,
        wedge_skew (H := (⊤ : LieIdeal R (FreeLieAlgebra R X)))
          ⟨xiExterior R q (FreeLieAlgebra R X) ⊤ ma, LieSubmodule.mem_top _⟩
          ⟨freeGenLin R X vb, LieSubmodule.mem_top _⟩,
        wedge_right_xiExterior]
      abel
    rw [incHom_apply, LieHom.comp_apply, xiExterior_wedge, LieHom.map_lie, ← ha, ← hb,
      ← LieHom.map_lie (idealN R q X).mkQ]
    congr 1
    ext
    · exact hw
    · rfl
  · obtain ⟨⟨ma, va⟩, ha⟩ := (idealN R q X).surjective_mkQ (secHom R q X (h : FreeLieAlgebra R X))
    have hpa :
        xiExterior R q (FreeLieAlgebra R X) ⊤ ma + freeGenLin R X va =
          (h : FreeLieAlgebra R X) := by
      have h0 := DFunLike.congr_fun (piQuot_comp_secHom R q X) (h : FreeLieAlgebra R X)
      rw [LieHom.comp_apply, LieHom.id_apply, ← ha, piQuot, ← LieHom.comp_apply,
        LieIdeal.liftQ_mkQ] at h0
      dsimp only [piD] at h0
      exact h0
    have hdiff : (⟨q • ma + qBraceExt q ⟨freeGenLin R X va, LieSubmodule.mem_top _⟩, 0⟩ :
        TwistExt R q X) - q • ⟨ma, va⟩ = phiN R q X va := by
      ext
      · simp [phiN]
      · simp [phiN]
    have hmk :
        (idealN R q X).mkQ ⟨q • ma + qBraceExt q ⟨freeGenLin R X va, LieSubmodule.mem_top _⟩, 0⟩ =
          (idealN R q X).mkQ (q • ⟨ma, va⟩) := by
      rw [← sub_eq_zero, ← map_sub, hdiff, LieIdeal.mkQ_eq_zero]
      exact ⟨va, rfl⟩
    rw [incHom_apply, LieHom.comp_apply, xiExterior_qBraceExt, map_nsmul, ← ha,
      ← map_nsmul (idealN R q X).mkQ, ← hmk]
    congr 1
    ext
    · have hh : h = ⟨xiExterior R q (FreeLieAlgebra R X) ⊤ ma, LieSubmodule.mem_top _⟩ +
          ⟨freeGenLin R X va, LieSubmodule.mem_top _⟩ := Subtype.ext hpa.symm
      rw [hh, qBraceExt_add, qBrace_xiExterior]
    · rfl

end TwistExt

end FreeLieTwistExt

section Lemma1

/-- **Lemma (`\label{lemma1}`)** for explicit free Lie algebras `FreeLieAlgebra R X`: over any
commutative ring `R`, if `q = 0` or `R` is `q`-torsion-free, then
`xiExterior R q (FreeLieAlgebra R X) ⊤` is injective. -/
theorem xiExterior_injective_freeLieAlgebra {R : Type uR} [CommRing R] {q : ℕ}
    (hq : q = 0 ∨ IsQTorsionFree R q) {X : Type uX} :
    Function.Injective (xiExterior R q (FreeLieAlgebra R X) ⊤) := by
  rw [← LieHom.ker_eq_bot, LieSubmodule.eq_bot_iff]
  intro k hk
  rw [LieHom.mem_ker] at hk
  have hmk : (TwistExt.idealN R q X).mkQ ⟨k, 0⟩ = 0 := by
    have h0 := DFunLike.congr_fun (TwistExt.incHom_eq_secHom_comp_xiExterior R q X) k
    rw [TwistExt.incHom_apply, LieHom.comp_apply, hk, map_zero] at h0
    exact h0
  rw [LieIdeal.mkQ_eq_zero] at hmk
  obtain ⟨w, hw⟩ := hmk
  have hfst : qBraceExt (R := R) q ⟨freeGenLin R X w, LieSubmodule.mem_top _⟩ = k :=
    congrArg TwistExt.fst hw
  have hsnd : -(q • w) = 0 := congrArg TwistExt.snd hw
  rcases hq with rfl | htf
  · rw [← hfst, qBraceExt_zero_param]
  · have hq0 : q • w = 0 := neg_eq_zero.mp hsnd
    have hw0 : w = 0 := Finsupp.ext fun x ↦
      (isQTorsionFree_iff R q).mp htf (w x) (by simpa using DFunLike.congr_fun hq0 x)
    rw [← hfst, hw0, map_zero]
    exact qBraceExt_zero

private noncomputable def qExteriorEquivQHashOfInjective {R : Type uR} [CommRing R] {q : ℕ}
    {L : Type uL} [LieRing L] [LieAlgebra R L] (hinj : Function.Injective (xiExterior R q L ⊤)) :
    QExterior R q L ⊤ ≃ₗ⁅R⁆ qHash R q L ⊤ :=
  let f : QExterior R q L ⊤ →ₗ⁅R⁆ qHash R q L ⊤ :=
    { toFun := fun y ↦ ⟨xiExterior R q L ⊤ y, xiExterior_mem_qHash y⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
      map_lie' := Subtype.ext (LieHom.map_lie _ _ _) }
  LieEquiv.ofBijective f
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
      fun ⟨z, hz⟩ ↦ by
        have hzr : z ∈ (xiExterior R q L ⊤).range := by
          rw [xiExterior_range_eq_qHash]; exact hz
        rw [LieHom.mem_range] at hzr
        obtain ⟨y, hy⟩ := hzr
        exact ⟨y, Subtype.ext hy⟩⟩

/-- Canonical Lie algebra isomorphism `QExterior R q (FreeLieAlgebra R X) ⊤ ≃ₗ⁅R⁆
qHash R q (FreeLieAlgebra R X) ⊤` (`\label{lemma1}`). -/
noncomputable def freeQExteriorEquivQHash {R : Type uR} [CommRing R] {q : ℕ}
    (hq : q = 0 ∨ IsQTorsionFree R q) {X : Type uX} :
    QExterior R q (FreeLieAlgebra R X) ⊤ ≃ₗ⁅R⁆ qHash R q (FreeLieAlgebra R X) ⊤ :=
  qExteriorEquivQHashOfInjective (xiExterior_injective_freeLieAlgebra hq)

@[simp, grind =]
theorem coe_freeQExteriorEquivQHash_apply {R : Type uR} [CommRing R] {q : ℕ}
    (hq : q = 0 ∨ IsQTorsionFree R q) {X : Type uX}
    (y : QExterior R q (FreeLieAlgebra R X) ⊤) :
    (freeQExteriorEquivQHash hq y : FreeLieAlgebra R X) =
      xiExterior R q (FreeLieAlgebra R X) ⊤ y := by
  rfl

@[simp, grind =]
theorem freeQExteriorEquivQHash_wedge {R : Type uR} [CommRing R] {q : ℕ}
    (hq : q = 0 ∨ IsQTorsionFree R q) {X : Type uX}
    (h : (⊤ : LieIdeal R (FreeLieAlgebra R X))) (g : FreeLieAlgebra R X) :
    freeQExteriorEquivQHash hq (wedge q h g) =
      ⟨⁅(h : FreeLieAlgebra R X), g⁆, lie_mem_qHash h g⟩ :=
  Subtype.ext (xiExterior_wedge h g)

@[simp, grind =]
theorem freeQExteriorEquivQHash_qBraceExt {R : Type uR} [CommRing R] {q : ℕ}
    (hq : q = 0 ∨ IsQTorsionFree R q) {X : Type uX}
    (h : (⊤ : LieIdeal R (FreeLieAlgebra R X))) :
    freeQExteriorEquivQHash hq (qBraceExt q h) =
      ⟨q • (h : FreeLieAlgebra R X), nsmul_mem_qHash h⟩ :=
  Subtype.ext (xiExterior_qBraceExt h)

/-- **Lemma (`\label{lemma1}`)** for an arbitrary free `R`-Lie algebra `[IsFreeLieAlgebra R F]`:
if `q = 0` or `R` is `q`-torsion-free, then `xiExterior R q F ⊤` is injective. -/
theorem xiExterior_injective_of_isFreeLieAlgebra {R : Type uR} [CommRing R] {q : ℕ}
    (hq : q = 0 ∨ IsQTorsionFree R q) {F : Type uF} [LieRing F] [LieAlgebra R F]
    [IsFreeLieAlgebra R F] :
    Function.Injective (xiExterior R q F ⊤) := by
  obtain ⟨X, ⟨e⟩⟩ := IsFreeLieAlgebra.exists_equiv (R := R) (F := F)
  have hmap : (⊤ : LieIdeal R F).map e.toLieHom = ⊤ :=
    eq_top_iff.mpr fun z _ ↦ let ⟨y, hy⟩ := e.surjective z; hy ▸ LieIdeal.mem_map trivial
  have hcomp := xiExterior_comp_mapQExterior (q := q) hmap.le
  have hcongr : (congrQExterior q e hmap).toLieHom = mapQExterior q hmap.le :=
    QExterior.hom_ext (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have hinj_lhs : Function.Injective
      ((xiExterior R q (FreeLieAlgebra R X) ⊤).comp (mapQExterior q hmap.le)) := by
    rw [← hcongr]
    exact (xiExterior_injective_freeLieAlgebra hq).comp (congrQExterior q e hmap).injective
  rw [hcomp] at hinj_lhs
  exact Function.Injective.of_comp hinj_lhs

/-- Canonical Lie algebra isomorphism `QExterior R q F ⊤ ≃ₗ⁅R⁆ qHash R q F ⊤` for any
free `R`-Lie algebra `[IsFreeLieAlgebra R F]` (`\label{lemma1}`). -/
noncomputable def isFreeLieAlgebraQExteriorEquivQHash {R : Type uR} [CommRing R] {q : ℕ}
    (hq : q = 0 ∨ IsQTorsionFree R q) {F : Type uF} [LieRing F] [LieAlgebra R F]
    [IsFreeLieAlgebra R F] :
    QExterior R q F ⊤ ≃ₗ⁅R⁆ qHash R q F ⊤ :=
  qExteriorEquivQHashOfInjective (xiExterior_injective_of_isFreeLieAlgebra hq)

@[simp, grind =]
theorem coe_isFreeLieAlgebraQExteriorEquivQHash_apply {R : Type uR} [CommRing R] {q : ℕ}
    (hq : q = 0 ∨ IsQTorsionFree R q) {F : Type uF} [LieRing F] [LieAlgebra R F]
    [IsFreeLieAlgebra R F] (y : QExterior R q F ⊤) :
    (isFreeLieAlgebraQExteriorEquivQHash hq y : F) = xiExterior R q F ⊤ y := by
  rfl

@[simp, grind =]
theorem isFreeLieAlgebraQExteriorEquivQHash_wedge {R : Type uR} [CommRing R] {q : ℕ}
    (hq : q = 0 ∨ IsQTorsionFree R q) {F : Type uF} [LieRing F] [LieAlgebra R F]
    [IsFreeLieAlgebra R F] (h : (⊤ : LieIdeal R F)) (g : F) :
    isFreeLieAlgebraQExteriorEquivQHash hq (wedge q h g) = ⟨⁅(h : F), g⁆, lie_mem_qHash h g⟩ :=
  Subtype.ext (xiExterior_wedge h g)

@[simp, grind =]
theorem isFreeLieAlgebraQExteriorEquivQHash_qBraceExt {R : Type uR} [CommRing R] {q : ℕ}
    (hq : q = 0 ∨ IsQTorsionFree R q) {F : Type uF} [LieRing F] [LieAlgebra R F]
    [IsFreeLieAlgebra R F] (h : (⊤ : LieIdeal R F)) :
    isFreeLieAlgebraQExteriorEquivQHash hq (qBraceExt q h) = ⟨q • (h : F), nsmul_mem_qHash h⟩ :=
  Subtype.ext (xiExterior_qBraceExt h)

end Lemma1

/-! ### 3. Induced $q$-central extensions and `Lemma lemma2` -/

section Lemma2

variable {R : Type uR} [CommRing R] {E : Type uE} [LieRing E] [LieAlgebra R E]
  {L : Type uL} [LieRing L] [LieAlgebra R L]

/-- The quotient Lie algebra `E ⧸ (π.ker #_q E)` underlying the `q`-central extension induced by
a Lie algebra homomorphism `π : E →ₗ⁅R⁆ L`. -/
abbrev inducedQCentralQuot (q : ℕ) (π : E →ₗ⁅R⁆ L) : Type uE :=
  E ⧸ qHash R q E π.ker

/-- The induced Lie algebra homomorphism `inducedQCentralQuot q π →ₗ⁅R⁆ L` factoring `π`. -/
def inducedQCentralProj (q : ℕ) (π : E →ₗ⁅R⁆ L) : inducedQCentralQuot q π →ₗ⁅R⁆ L :=
  (qHash R q E π.ker).liftQ π (qHash_le_ideal R q E π.ker)

/-- Definitional formula for `inducedQCentralProj`. -/
theorem inducedQCentralProj_def (q : ℕ) (π : E →ₗ⁅R⁆ L) :
    inducedQCentralProj q π = (qHash R q E π.ker).liftQ π (qHash_le_ideal R q E π.ker) := by
  rfl

@[simp, grind =]
theorem inducedQCentralProj_mk (q : ℕ) (π : E →ₗ⁅R⁆ L) (e : E) :
    inducedQCentralProj q π (LieSubmodule.Quotient.mk e) = π e :=
  (qHash R q E π.ker).liftQ_apply π (qHash_le_ideal R q E π.ker) e

@[simp, grind =]
theorem inducedQCentralProj_comp_mkQ (q : ℕ) (π : E →ₗ⁅R⁆ L) :
    (inducedQCentralProj q π).comp (qHash R q E π.ker).mkQ = π :=
  (qHash R q E π.ker).liftQ_mkQ π (qHash_le_ideal R q E π.ker)

/-- Whenever `π` is surjective, `inducedQCentralProj q π` is surjective. -/
theorem inducedQCentralProj_surjective (q : ℕ) (π : E →ₗ⁅R⁆ L) (hπ : Function.Surjective π) :
    Function.Surjective (inducedQCentralProj q π) :=
  fun y ↦ let ⟨x, hx⟩ := hπ y; ⟨LieSubmodule.Quotient.mk x, by rw [inducedQCentralProj_mk, hx]⟩

/-- Whenever `π : E →ₗ⁅R⁆ L` is surjective, `inducedQCentralProj q π` is a `q`-central extension
of `L`. -/
theorem isQCentralExtension_inducedQCentralProj (q : ℕ) (π : E →ₗ⁅R⁆ L)
    (hπ : Function.Surjective π) :
    IsQCentralExtension q (inducedQCentralProj q π) := by
  rw [isQCentralExtension_iff]
  refine ⟨inducedQCentralProj_surjective q π hπ, ?_⟩
  intro c hc
  obtain ⟨e, rfl⟩ := (qHash R q E π.ker).surjective_mkQ c
  rw [LieHom.mem_ker, LieIdeal.mkQ_apply, inducedQCentralProj_mk] at hc
  have he : e ∈ π.ker := hc
  rw [mem_qCenter_iff]
  refine ⟨fun y ↦ ?_, ?_⟩
  · obtain ⟨e', rfl⟩ := (qHash R q E π.ker).surjective_mkQ y
    rw [← LieHom.map_lie, LieIdeal.mkQ_eq_zero, ← lie_skew]
    exact (qHash R q E π.ker).neg_mem (lie_mem_qHash ⟨e, he⟩ e')
  · rw [← map_nsmul, LieIdeal.mkQ_eq_zero]
    exact nsmul_mem_qHash ⟨e, he⟩

private noncomputable def inducedRes (q : ℕ) {F : Type uF} [LieRing F] [LieAlgebra R F]
    (π : F →ₗ⁅R⁆ L) :
    qHash R q F ⊤ →ₗ⁅R⁆ qHash R q (inducedQCentralQuot q π) ⊤ where
  toFun x := ⟨(qHash R q F π.ker).mkQ x, qHash_map_le le_top (LieIdeal.mem_map x.2)⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  map_lie' := Subtype.ext (LieHom.map_lie _ _ _)

private noncomputable def inducedPhi {q : ℕ} (hq : q = 0 ∨ IsQTorsionFree R q)
    {F : Type uF} [LieRing F] [LieAlgebra R F] [IsFreeLieAlgebra R F]
    (π : F →ₗ⁅R⁆ L) :
    QExterior R q F ⊤ →ₗ⁅R⁆ qHash R q (inducedQCentralQuot q π) ⊤ :=
  (inducedRes q π).comp (isFreeLieAlgebraQExteriorEquivQHash hq).toLieHom

private lemma inducedPhi_surjective {q : ℕ} (hq : q = 0 ∨ IsQTorsionFree R q)
    {F : Type uF} [LieRing F] [LieAlgebra R F] [IsFreeLieAlgebra R F]
    (π : F →ₗ⁅R⁆ L) :
    Function.Surjective (inducedPhi hq π) := by
  let I := qHash R q F π.ker
  have hmap_top : (⊤ : LieIdeal R F).map I.mkQ = ⊤ :=
    eq_top_iff.mpr fun c _ ↦ let ⟨a, ha⟩ := I.surjective_mkQ c; ha ▸ LieIdeal.mem_map trivial
  have hqHash_map : (qHash R q F ⊤).map I.mkQ = qHash R q (inducedQCentralQuot q π) ⊤ :=
    qHash_map_eq I.surjective_mkQ le_top hmap_top.ge
  have hres_surj : Function.Surjective (inducedRes q π) := fun ⟨y, hy⟩ ↦ by
    rw [← hqHash_map] at hy
    obtain ⟨x, hx⟩ := LieIdeal.mem_map_of_surjective I.surjective_mkQ hy
    exact ⟨x, Subtype.ext hx⟩
  exact hres_surj.comp (isFreeLieAlgebraQExteriorEquivQHash hq).surjective

private lemma inducedPhi_ker {q : ℕ} (hq : q = 0 ∨ IsQTorsionFree R q)
    {F : Type uF} [LieRing F] [LieAlgebra R F] [IsFreeLieAlgebra R F]
    (π : F →ₗ⁅R⁆ L) :
    (inducedPhi hq π).ker = qExteriorInclIdeal q π.ker := by
  ext y
  rw [LieHom.mem_ker, mem_qExteriorInclIdeal_iff, LieHom.mem_range]
  change (⟨(qHash R q F π.ker).mkQ (xiExterior R q F ⊤ y), _⟩ :
    qHash R q (inducedQCentralQuot q π) ⊤) = 0 ↔ _
  rw [Subtype.ext_iff, ZeroMemClass.coe_zero, LieIdeal.mkQ_eq_zero]
  constructor
  · intro hy
    have hyr : xiExterior R q F ⊤ y ∈ (xiExterior R q F π.ker).range := by
      rw [xiExterior_range_eq_qHash]; exact hy
    rw [LieHom.mem_range] at hyr
    obtain ⟨w, hw⟩ := hyr
    refine ⟨w, xiExterior_injective_of_isFreeLieAlgebra hq ?_⟩
    rw [xiExterior_qExteriorIncl, hw]
  · rintro ⟨w, rfl⟩
    rw [xiExterior_qExteriorIncl]
    exact xiExterior_mem_qHash w

private noncomputable def inducedEquivLeft {q : ℕ} (hq : q = 0 ∨ IsQTorsionFree R q)
    {F : Type uF} [LieRing F] [LieAlgebra R F] [IsFreeLieAlgebra R F]
    (π : F →ₗ⁅R⁆ L) :
    qHash R q (inducedQCentralQuot q π) ⊤ ≃ₗ⁅R⁆
      (QExterior R q F ⊤ ⧸ qExteriorInclIdeal q π.ker) :=
  ((quotientIdealEquivOfEq (inducedPhi_ker hq π).symm).trans
    ((inducedPhi hq π).quotKerEquivOfSurjective (inducedPhi_surjective hq π))).symm

private lemma inducedEquivLeft_symm_mk {q : ℕ} (hq : q = 0 ∨ IsQTorsionFree R q)
    {F : Type uF} [LieRing F] [LieAlgebra R F] [IsFreeLieAlgebra R F]
    (π : F →ₗ⁅R⁆ L) (y : QExterior R q F ⊤) :
    (inducedEquivLeft hq π).symm (LieSubmodule.Quotient.mk y) = inducedPhi hq π y := by
  dsimp [inducedEquivLeft]
  rw [quotientIdealEquivOfEq_mk, LieHom.quotKerEquivOfSurjective_apply_mk]

/-- **Lemma (`\label{lemma2}`)**: given a free presentation `π : F →ₗ⁅R⁆ L`
(`hπ : Function.Surjective π`, `[IsFreeLieAlgebra R F]`) over `R` with
`q = 0 ∨ IsQTorsionFree R q`, there is a natural Lie algebra equivalence
`qHash R q (inducedQCentralQuot q π) ⊤ ≃ₗ⁅R⁆ QExterior R q L ⊤` sending
`⁅c₁, c₂⁆ ↦ wedge q ⟨inducedQCentralProj q π c₁, trivial⟩ (inducedQCentralProj q π c₂)` and
`q • c ↦ qBraceExt q ⟨inducedQCentralProj q π c, trivial⟩`. -/
noncomputable def qHashInducedEquivQExterior {q : ℕ} (hq : q = 0 ∨ IsQTorsionFree R q)
    {F : Type uF} [LieRing F] [LieAlgebra R F] [IsFreeLieAlgebra R F]
    (π : F →ₗ⁅R⁆ L) (hπ : Function.Surjective π) :
    qHash R q (inducedQCentralQuot q π) ⊤ ≃ₗ⁅R⁆ QExterior R q L ⊤ :=
  let e₂ : (QExterior R q F ⊤ ⧸ qExteriorInclIdeal q π.ker) ≃ₗ⁅R⁆ QExterior R q (F ⧸ π.ker) ⊤ :=
    qExterior_quotIncl_equiv q π.ker
  let qπ := π.quotKerEquivOfSurjective hπ
  let hmap_qπ : (⊤ : LieIdeal R (F ⧸ π.ker)).map qπ.toLieHom = ⊤ :=
    eq_top_iff.mpr fun l _ ↦ let ⟨_, hu⟩ := qπ.surjective l; hu ▸ LieIdeal.mem_map trivial
  let e₃ : QExterior R q (F ⧸ π.ker) ⊤ ≃ₗ⁅R⁆ QExterior R q L ⊤ :=
    congrQExterior q qπ hmap_qπ
  (inducedEquivLeft hq π).trans (e₂.trans e₃)

@[simp, grind =]
theorem qHashInducedEquivQExterior_symm_wedge {q : ℕ} (hq : q = 0 ∨ IsQTorsionFree R q)
    {F : Type uF} [LieRing F] [LieAlgebra R F] [IsFreeLieAlgebra R F]
    (π : F →ₗ⁅R⁆ L) (hπ : Function.Surjective π) (c₁ c₂ : inducedQCentralQuot q π) :
    (qHashInducedEquivQExterior hq π hπ).symm
        (wedge q ⟨inducedQCentralProj q π c₁, LieSubmodule.mem_top _⟩
          (inducedQCentralProj q π c₂)) =
      ⟨⁅c₁, c₂⁆, lie_mem_qHash ⟨c₁, LieSubmodule.mem_top _⟩ c₂⟩ := by
  obtain ⟨a₁, rfl⟩ := (qHash R q F π.ker).surjective_mkQ c₁
  obtain ⟨a₂, rfl⟩ := (qHash R q F π.ker).surjective_mkQ c₂
  rw [LieEquiv.symm_apply_eq]
  have h1 : inducedEquivLeft hq π
      ⟨⁅(qHash R q F π.ker).mkQ a₁, (qHash R q F π.ker).mkQ a₂⁆,
        lie_mem_qHash ⟨(qHash R q F π.ker).mkQ a₁, LieSubmodule.mem_top _⟩ _⟩ =
      LieSubmodule.Quotient.mk (wedge q ⟨a₁, LieSubmodule.mem_top a₁⟩ a₂) := by
    rw [← LieEquiv.eq_symm_apply, inducedEquivLeft_symm_mk]
    apply Subtype.ext
    dsimp [inducedPhi, inducedRes]
    rw [isFreeLieAlgebraQExteriorEquivQHash_wedge]
    exact (LieHom.map_lie _ a₁ a₂).symm
  dsimp [qHashInducedEquivQExterior]
  rw [h1, qExterior_quotIncl_equiv_mk, qExteriorQuot_wedge, congrQExterior_wedge]
  simp only [LieIdeal.mkQ_apply, inducedQCentralProj_mk]
  congr 1
  · exact Subtype.ext (LieHom.quotKerEquivOfSurjective_apply_mk π hπ a₁).symm
  · exact (LieHom.quotKerEquivOfSurjective_apply_mk π hπ a₂).symm

@[simp, grind =]
theorem qHashInducedEquivQExterior_bracket {q : ℕ} (hq : q = 0 ∨ IsQTorsionFree R q)
    {F : Type uF} [LieRing F] [LieAlgebra R F] [IsFreeLieAlgebra R F]
    (π : F →ₗ⁅R⁆ L) (hπ : Function.Surjective π) (c₁ c₂ : inducedQCentralQuot q π) :
    qHashInducedEquivQExterior hq π hπ
        ⟨⁅c₁, c₂⁆, lie_mem_qHash ⟨c₁, LieSubmodule.mem_top _⟩ c₂⟩ =
      wedge q ⟨inducedQCentralProj q π c₁, LieSubmodule.mem_top _⟩
        (inducedQCentralProj q π c₂) :=
  (LieEquiv.eq_symm_apply _).mp (qHashInducedEquivQExterior_symm_wedge hq π hπ c₁ c₂).symm

@[simp, grind =]
theorem qHashInducedEquivQExterior_symm_qBraceExt {q : ℕ} (hq : q = 0 ∨ IsQTorsionFree R q)
    {F : Type uF} [LieRing F] [LieAlgebra R F] [IsFreeLieAlgebra R F]
    (π : F →ₗ⁅R⁆ L) (hπ : Function.Surjective π) (c : inducedQCentralQuot q π) :
    (qHashInducedEquivQExterior hq π hπ).symm
        (qBraceExt q ⟨inducedQCentralProj q π c, LieSubmodule.mem_top _⟩) =
      ⟨q • c, nsmul_mem_qHash ⟨c, LieSubmodule.mem_top _⟩⟩ := by
  obtain ⟨a, rfl⟩ := (qHash R q F π.ker).surjective_mkQ c
  rw [LieEquiv.symm_apply_eq]
  have h1 : inducedEquivLeft hq π
      ⟨q • (qHash R q F π.ker).mkQ a,
        nsmul_mem_qHash ⟨(qHash R q F π.ker).mkQ a, LieSubmodule.mem_top _⟩⟩ =
      LieSubmodule.Quotient.mk (qBraceExt q ⟨a, LieSubmodule.mem_top a⟩) := by
    rw [← LieEquiv.eq_symm_apply, inducedEquivLeft_symm_mk]
    apply Subtype.ext
    dsimp [inducedPhi, inducedRes]
    rw [isFreeLieAlgebraQExteriorEquivQHash_qBraceExt]
    exact (map_nsmul _ q a).symm
  dsimp [qHashInducedEquivQExterior]
  rw [h1, qExterior_quotIncl_equiv_mk, qExteriorQuot_qBraceExt, congrQExterior_qBraceExt]
  simp only [LieIdeal.mkQ_apply, inducedQCentralProj_mk]
  congr 1
  exact Subtype.ext (LieHom.quotKerEquivOfSurjective_apply_mk π hπ a).symm

@[simp, grind =]
theorem qHashInducedEquivQExterior_nsmul {q : ℕ} (hq : q = 0 ∨ IsQTorsionFree R q)
    {F : Type uF} [LieRing F] [LieAlgebra R F] [IsFreeLieAlgebra R F]
    (π : F →ₗ⁅R⁆ L) (hπ : Function.Surjective π) (c : inducedQCentralQuot q π) :
    qHashInducedEquivQExterior hq π hπ
        ⟨q • c, nsmul_mem_qHash ⟨c, LieSubmodule.mem_top _⟩⟩ =
      qBraceExt q ⟨inducedQCentralProj q π c, LieSubmodule.mem_top _⟩ :=
  (LieEquiv.eq_symm_apply _).mp (qHashInducedEquivQExterior_symm_qBraceExt hq π hπ c).symm

/-- Compatibility of `qHashInducedEquivQExterior.symm` with `inducedQCentralProj` and
`xiExterior`. -/
theorem inducedQCentralProj_qHashInducedEquivQExterior_symm {q : ℕ}
    (hq : q = 0 ∨ IsQTorsionFree R q) {F : Type uF} [LieRing F] [LieAlgebra R F]
    [IsFreeLieAlgebra R F] (π : F →ₗ⁅R⁆ L) (hπ : Function.Surjective π)
    (y : QExterior R q L ⊤) :
    inducedQCentralProj q π (((qHashInducedEquivQExterior hq π hπ).symm y :
      inducedQCentralQuot q π)) = xiExterior R q L ⊤ y := by
  induction y using QExterior.induction_on with
  | wedge_mem h g =>
    obtain ⟨c₁, hc₁⟩ := inducedQCentralProj_surjective q π hπ (h : L)
    obtain ⟨c₂, hc₂⟩ := inducedQCentralProj_surjective q π hπ g
    have hh : h = ⟨inducedQCentralProj q π c₁, LieSubmodule.mem_top _⟩ := Subtype.ext hc₁.symm
    rw [hh, ← hc₂, qHashInducedEquivQExterior_symm_wedge, xiExterior_wedge]
    change inducedQCentralProj q π ⁅c₁, c₂⁆ =
      ⁅inducedQCentralProj q π c₁, inducedQCentralProj q π c₂⁆
    exact LieHom.map_lie _ c₁ c₂
  | qBraceExt_mem h =>
    obtain ⟨c, hc⟩ := inducedQCentralProj_surjective q π hπ (h : L)
    have hh : h = ⟨inducedQCentralProj q π c, LieSubmodule.mem_top _⟩ := Subtype.ext hc.symm
    rw [hh, qHashInducedEquivQExterior_symm_qBraceExt, xiExterior_qBraceExt]
    change inducedQCentralProj q π (q • c) = q • inducedQCentralProj q π c
    exact map_nsmul _ q c
  | zero_mem => simp
  | add_mem _ _ ih₁ ih₂ =>
    simp only [map_add, LieSubmodule.coe_add, ih₁, ih₂]
  | smul_mem r _ ih =>
    simp only [map_smul, SetLike.val_smul, ih]

end Lemma2

end Papers.arxiv_2306_01380
