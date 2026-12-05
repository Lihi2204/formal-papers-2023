module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Asrorov, U. Bekbaev, I. Rakhimov, "A
   Complete classification of two-dimensional endo-commutative algebras over an arbitrary
   field", arXiv:2304.00491, https://arxiv.org/abs/2304.00491v3. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00491.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classification of Two-Dimensional Algebras ($\mathrm{Char}(\mathbb{F}) \neq 2, 3$)

Formalizes Theorem 1 of Asrorov–Bekbaev–Rakhimov (`arXiv:2304.00491v3`) over
any field `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0`, proved under standard Lean axioms. Every
two-dimensional nonassociative `F`-algebra `A` with nonzero multiplication is isomorphic to
`StructConst2Alg c.matrix` for some `c : CatalogChar0 F`, unique up to `EquivChar0` (and hence
determining a unique equivalence class in `Quot (@EquivChar0 F _)`).
-/

public section

namespace Papers.arxiv_2304_00491

open NonAssocRing

section ClassificationCharNeTwoThree

variable {F : Type*} [Field F]

private theorem matA1_def (α₁ α₂ α₄ β₁ : F) :
    matA1 α₁ α₂ α₄ β₁ = ⟨α₁, α₂, 1 + α₂, α₄, β₁, -α₁, 1 - α₁, -α₂⟩ := rfl
private theorem matA2_def (α₁ α₄ β₂ : F) :
    matA2 α₁ α₄ β₂ = ⟨α₁, 0, 0, α₄, 1, β₂, 1 - α₁, 0⟩ := rfl
private theorem matA3_def (α₁ α₄ β₂ : F) :
    matA3 α₁ α₄ β₂ = ⟨α₁, 0, 0, α₄, 0, β₂, 1 - α₁, 0⟩ := rfl
private theorem matA4_def (β₁ β₂ : F) : matA4 β₁ β₂ = ⟨0, 1, 1, 0, β₁, β₂, 1, -1⟩ := rfl
private theorem matA5_def (α₁ : F) : matA5 α₁ = ⟨α₁, 0, 0, 0, 1, 2 * α₁ - 1, 1 - α₁, 0⟩ := rfl
private theorem matA6_def (α₁ α₄ : F) : matA6 α₁ α₄ = ⟨α₁, 0, 0, α₄, 1, 1 - α₁, -α₁, 0⟩ := rfl
private theorem matA7_def (α₁ α₄ : F) : matA7 α₁ α₄ = ⟨α₁, 0, 0, α₄, 0, 1 - α₁, -α₁, 0⟩ := rfl
private theorem matA8_def (β₁ : F) : matA8 β₁ = ⟨0, 1, 1, 0, β₁, 1, 0, -1⟩ := rfl
private theorem matA9_def : matA9 F = ⟨(3 : F)⁻¹, 0, 0, 0, 1, 2 * (3 : F)⁻¹, -(3 : F)⁻¹, 0⟩ := rfl
private theorem matA10_def (β₁ : F) : matA10 β₁ = ⟨0, 1, 1, 1, β₁, 0, 0, -1⟩ := rfl
private theorem matA11_def (β₁ : F) : matA11 β₁ = ⟨0, 0, 0, 1, β₁, 0, 0, 0⟩ := rfl
private theorem matA12_def (β₁ : F) : matA12 β₁ = ⟨0, 1, 1, 0, β₁, 0, 0, -1⟩ := rfl
private theorem matA13_def : matA13 F = ⟨0, 0, 0, 0, 1, 0, 0, 0⟩ := rfl
private theorem cat_a1 (a b c d : F) : (CatalogChar0.a1 a b c d).matrix = matA1 a b c d := rfl
private theorem cat_a2 (a b c : F) (h : b ≠ 0) :
    (CatalogChar0.a2 a b c h).matrix = matA2 a b c := rfl
private theorem cat_a3 (a b c : F) : (CatalogChar0.a3 a b c).matrix = matA3 a b c := rfl
private theorem cat_a4 (a b : F) : (CatalogChar0.a4 a b).matrix = matA4 a b := rfl
private theorem cat_a5 (a : F) : (CatalogChar0.a5 a).matrix = matA5 a := rfl
private theorem cat_a6 (a b : F) (h : b ≠ 0) : (CatalogChar0.a6 a b h).matrix = matA6 a b := rfl
private theorem cat_a7 (a b : F) : (CatalogChar0.a7 a b).matrix = matA7 a b := rfl
private theorem cat_a8 (a : F) : (CatalogChar0.a8 a).matrix = matA8 a := rfl
private theorem cat_a9 : (CatalogChar0.a9 : CatalogChar0 F).matrix = matA9 F := rfl
private theorem cat_a10 (a : F) (h : NoRootA10 a) : (CatalogChar0.a10 a h).matrix = matA10 a := rfl
private theorem cat_a11 (a : F) (h0 : a ≠ 0) (h : NoRootA11 a) :
    (CatalogChar0.a11 a h0 h).matrix = matA11 a := rfl
private theorem cat_a12 (a : F) : (CatalogChar0.a12 a).matrix = matA12 a := rfl
private theorem cat_a13 : (CatalogChar0.a13 : CatalogChar0 F).matrix = matA13 F := rfl
private theorem beta1Prime0_def (β₁ t : F) :
    beta1Prime0 β₁ t = (β₁ ^ 2 * t ^ 3 + 6 * β₁ * t ^ 2 + 3 * β₁ * t + β₁ - 2) ^ 2 /
      (β₁ * t ^ 2 + β₁ * t + 1) ^ 3 := rfl
private theorem noRootA10_def (β₁ : F) :
    NoRootA10 β₁ ↔ ∀ t : F, (β₁ * t ^ 3 - 3 * t - 1) * (β₁ * t ^ 2 + β₁ * t + 1) *
      (β₁ ^ 2 * t ^ 3 + 6 * β₁ * t ^ 2 + 3 * β₁ * t + β₁ - 2) ≠ 0 := Iff.rfl

/-- Transformed $2 \times 4$ matrix of structure constants under change of basis
$e_1' = \langle p, q \rangle$, $e_2' = \langle r, s \rangle$ with $ps - qr \neq 0$. -/
private def changeBasisMSC (M : StructConst2 F) (p q r s : F) : StructConst2 F :=
  let d := (p * s - q * r)⁻¹
  let x11 := M.a₁ * p * p + (M.a₂ + M.a₃) * p * q + M.a₄ * q * q
  let y11 := M.b₁ * p * p + (M.b₂ + M.b₃) * p * q + M.b₄ * q * q
  let x12 := M.a₁ * p * r + M.a₂ * p * s + M.a₃ * q * r + M.a₄ * q * s
  let y12 := M.b₁ * p * r + M.b₂ * p * s + M.b₃ * q * r + M.b₄ * q * s
  let x21 := M.a₁ * r * p + M.a₂ * r * q + M.a₃ * s * p + M.a₄ * s * q
  let y21 := M.b₁ * r * p + M.b₂ * r * q + M.b₃ * s * p + M.b₄ * s * q
  let x22 := M.a₁ * r * r + (M.a₂ + M.a₃) * r * s + M.a₄ * s * s
  let y22 := M.b₁ * r * r + (M.b₂ + M.b₃) * r * s + M.b₄ * s * s
  { a₁ := d * (s * x11 - r * y11)
    a₂ := d * (s * x12 - r * y12)
    a₃ := d * (s * x21 - r * y21)
    a₄ := d * (s * x22 - r * y22)
    b₁ := d * (-q * x11 + p * y11)
    b₂ := d * (-q * x12 + p * y12)
    b₃ := d * (-q * x21 + p * y21)
    b₄ := d * (-q * x22 + p * y22) }

/-- Explicit $\mathrm{GL}_2(F)$ isomorphism equations between `M` and `M'` via `(p, q, r, s)`. -/
private def IsGL2Iso (M M' : StructConst2 F) (p q r s : F) : Prop :=
  p * s - q * r ≠ 0 ∧
  M'.a₁ * p + M'.b₁ * r =
    M.a₁ * p * p + (M.a₂ + M.a₃) * p * q + M.a₄ * q * q ∧
  M'.a₁ * q + M'.b₁ * s =
    M.b₁ * p * p + (M.b₂ + M.b₃) * p * q + M.b₄ * q * q ∧
  M'.a₂ * p + M'.b₂ * r =
    M.a₁ * p * r + M.a₂ * p * s + M.a₃ * q * r + M.a₄ * q * s ∧
  M'.a₂ * q + M'.b₂ * s =
    M.b₁ * p * r + M.b₂ * p * s + M.b₃ * q * r + M.b₄ * q * s ∧
  M'.a₃ * p + M'.b₃ * r =
    M.a₁ * r * p + M.a₂ * r * q + M.a₃ * s * p + M.a₄ * s * q ∧
  M'.a₃ * q + M'.b₃ * s =
    M.b₁ * r * p + M.b₂ * r * q + M.b₃ * s * p + M.b₄ * s * q ∧
  M'.a₄ * p + M'.b₄ * r =
    M.a₁ * r * r + (M.a₂ + M.a₃) * r * s + M.a₄ * s * s ∧
  M'.a₄ * q + M'.b₄ * s =
    M.b₁ * r * r + (M.b₂ + M.b₃) * r * s + M.b₄ * s * s

private theorem isGL2Iso_changeBasisMSC (M : StructConst2 F) {p q r s : F}
    (hdet : p * s - q * r ≠ 0) :
    IsGL2Iso M (changeBasisMSC M p q r s) p q r s := by
  have hd : (p * s - q * r)⁻¹ * (p * s - q * r) = 1 := inv_mul_cancel₀ hdet
  refine ⟨hdet, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [changeBasisMSC]
    first
    | linear_combination (M.a₁ * p * p + (M.a₂ + M.a₃) * p * q + M.a₄ * q * q) * hd
    | linear_combination (M.b₁ * p * p + (M.b₂ + M.b₃) * p * q + M.b₄ * q * q) * hd
    | linear_combination (M.a₁ * p * r + M.a₂ * p * s + M.a₃ * q * r + M.a₄ * q * s) * hd
    | linear_combination (M.b₁ * p * r + M.b₂ * p * s + M.b₃ * q * r + M.b₄ * q * s) * hd
    | linear_combination (M.a₁ * r * p + M.a₂ * r * q + M.a₃ * s * p + M.a₄ * s * q) * hd
    | linear_combination (M.b₁ * r * p + M.b₂ * r * q + M.b₃ * s * p + M.b₄ * s * q) * hd
    | linear_combination (M.a₁ * r * r + (M.a₂ + M.a₃) * r * s + M.a₄ * s * s) * hd
    | linear_combination (M.b₁ * r * r + (M.b₂ + M.b₃) * r * s + M.b₄ * s * s) * hd

private theorem nonempty_iso_changeBasisMSC (M : StructConst2 F) {p q r s : F}
    (hdet : p * s - q * r ≠ 0) :
    Nonempty (NonUnitalAlgEquiv F (StructConst2Alg M)
      (StructConst2Alg (changeBasisMSC M p q r s))) := by
  rw [StructConst2Alg.nonempty_iso_iff_exists_gl2]
  rcases isGL2Iso_changeBasisMSC M hdet with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨p, q, r, s, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
private theorem iso_trans {A B C : Type*} [NonUnitalNonAssocRing A] [Module F A]
    [NonUnitalNonAssocRing B] [Module F B] [NonUnitalNonAssocRing C] [Module F C]
    (h1 : Nonempty (NonUnitalAlgEquiv F A B))
    (h2 : Nonempty (NonUnitalAlgEquiv F B C)) :
    Nonempty (NonUnitalAlgEquiv F A C) :=
  let ⟨e1⟩ := h1
  let ⟨e2⟩ := h2
  ⟨e1.trans e2⟩
private theorem iso_symm {A B : Type*} [NonUnitalNonAssocRing A] [Module F A]
    [NonUnitalNonAssocRing B] [Module F B]
    (h : Nonempty (NonUnitalAlgEquiv F A B)) :
    Nonempty (NonUnitalAlgEquiv F B A) :=
  let ⟨e⟩ := h
  ⟨e.symm⟩
private theorem matrix_ne_zero_of_iso {A : Type*} [NonUnitalNonAssocRing A] [Module F A]
    (hnontriv : ∃ x y : A, x * y ≠ 0) {M : StructConst2 F}
    (hiso : Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg M))) : M ≠ 0 := by
  rw [← StructConst2Alg.nontrivialMul_iff]
  rcases hnontriv with ⟨x, y, hxy⟩
  rcases hiso with ⟨e⟩
  refine ⟨e x, e y, fun h0 ↦ hxy ?_⟩
  rw [← map_mul] at h0
  exact e.injective (h0.trans (map_zero e).symm)
/-! ### Trace linear forms and GL₂ invariance -/
private def trL1 (M : StructConst2 F) : F := M.a₁ + M.b₃
private def trL2 (M : StructConst2 F) : F := M.a₂ + M.b₄
private def trR1 (M : StructConst2 F) : F := M.a₁ + M.b₂
private def trR2 (M : StructConst2 F) : F := M.a₃ + M.b₄
private def trDet (M : StructConst2 F) : F := trL1 M * trR2 M - trL2 M * trR1 M
private theorem isGL2Iso_trL1 {M M' : StructConst2 F} {p q r s : F}
    (h : IsGL2Iso M M' p q r s) :
    trL1 M' = p * trL1 M + q * trL2 M := by
  rcases h with ⟨hdet, h11f, h11s, _, _, h21f, h21s, _, _⟩
  apply mul_left_cancel₀ hdet
  simp only [trL1, trL2]
  linear_combination s * h11f - r * h11s - q * h21f + p * h21s
private theorem isGL2Iso_trL2 {M M' : StructConst2 F} {p q r s : F}
    (h : IsGL2Iso M M' p q r s) :
    trL2 M' = r * trL1 M + s * trL2 M := by
  rcases h with ⟨hdet, _, _, h12f, h12s, _, _, h22f, h22s⟩
  apply mul_left_cancel₀ hdet
  simp only [trL1, trL2]
  linear_combination s * h12f - r * h12s - q * h22f + p * h22s
private theorem isGL2Iso_trR1 {M M' : StructConst2 F} {p q r s : F}
    (h : IsGL2Iso M M' p q r s) :
    trR1 M' = p * trR1 M + q * trR2 M := by
  rcases h with ⟨hdet, h11f, h11s, h12f, h12s, _, _, _, _⟩
  apply mul_left_cancel₀ hdet
  simp only [trR1, trR2]
  linear_combination s * h11f - r * h11s - q * h12f + p * h12s
private theorem isGL2Iso_trR2 {M M' : StructConst2 F} {p q r s : F}
    (h : IsGL2Iso M M' p q r s) :
    trR2 M' = r * trR1 M + s * trR2 M := by
  rcases h with ⟨hdet, _, _, _, _, h21f, h21s, h22f, h22s⟩
  apply mul_left_cancel₀ hdet
  simp only [trR1, trR2]
  linear_combination s * h21f - r * h21s - q * h22f + p * h22s
private theorem isGL2Iso_trDet {M M' : StructConst2 F} {p q r s : F}
    (h : IsGL2Iso M M' p q r s) :
    trDet M' = (p * s - q * r) * trDet M := by
  have h1 := isGL2Iso_trL1 h
  have h2 := isGL2Iso_trL2 h
  have h3 := isGL2Iso_trR1 h
  have h4 := isGL2Iso_trR2 h
  simp only [trDet]
  linear_combination trR2 M' * h1 - trR1 M' * h2 +
    (p * trL1 M + q * trL2 M) * h4 - (r * trL1 M + s * trL2 M) * h3
private theorem isGL2Iso_trL_eq_zero {M M' : StructConst2 F} {p q r s : F}
    (h : IsGL2Iso M M' p q r s) :
    (trL1 M' = 0 ∧ trL2 M' = 0) ↔ (trL1 M = 0 ∧ trL2 M = 0) := by
  have h1 := isGL2Iso_trL1 h
  have h2 := isGL2Iso_trL2 h
  constructor
  · rintro ⟨h1', h2'⟩
    constructor
    · apply mul_left_cancel₀ h.1
      linear_combination s * h1' - q * h2' - s * h1 + q * h2
    · apply mul_left_cancel₀ h.1
      linear_combination -r * h1' + p * h2' + r * h1 - p * h2
  · rintro ⟨hz1, hz2⟩
    exact ⟨by simp [h1, hz1, hz2], by simp [h2, hz1, hz2]⟩
private theorem isGL2Iso_trR_eq_zero {M M' : StructConst2 F} {p q r s : F}
    (h : IsGL2Iso M M' p q r s) :
    (trR1 M' = 0 ∧ trR2 M' = 0) ↔ (trR1 M = 0 ∧ trR2 M = 0) := by
  have h1 := isGL2Iso_trR1 h
  have h2 := isGL2Iso_trR2 h
  constructor
  · rintro ⟨h1', h2'⟩
    constructor
    · apply mul_left_cancel₀ h.1
      linear_combination s * h1' - q * h2' - s * h1 + q * h2
    · apply mul_left_cancel₀ h.1
      linear_combination -r * h1' + p * h2' + r * h1 - p * h2
  · rintro ⟨hz1, hz2⟩
    exact ⟨by simp [h1, hz1, hz2], by simp [h2, hz1, hz2]⟩
private theorem isGL2Iso_trZero {M M' : StructConst2 F} {p q r s : F}
    (h : IsGL2Iso M M' p q r s)
    (hM : trL1 M = 0 ∧ trL2 M = 0 ∧ trR1 M = 0 ∧ trR2 M = 0) :
    trL1 M' = 0 ∧ trL2 M' = 0 ∧ trR1 M' = 0 ∧ trR2 M' = 0 :=
  ⟨((isGL2Iso_trL_eq_zero h).mpr ⟨hM.1, hM.2.1⟩).1,
   ((isGL2Iso_trL_eq_zero h).mpr ⟨hM.1, hM.2.1⟩).2,
   ((isGL2Iso_trR_eq_zero h).mpr ⟨hM.2.2.1, hM.2.2.2⟩).1,
   ((isGL2Iso_trR_eq_zero h).mpr ⟨hM.2.2.1, hM.2.2.2⟩).2⟩

/-! ### Normal-form existence reductions (Cases 1–3) -/

private theorem exists_case1 (M : StructConst2 F) (hdet : trDet M ≠ 0) :
    ∃ c : CatalogChar0 F,
      Nonempty (NonUnitalAlgEquiv F (StructConst2Alg M) (StructConst2Alg c.matrix)) := by
  let p := (trDet M)⁻¹ * trR2 M
  let q := -(trDet M)⁻¹ * trR1 M
  let r := -(trDet M)⁻¹ * trL2 M
  let s := (trDet M)⁻¹ * trL1 M
  have hΔ : (trDet M)⁻¹ * trDet M = 1 := inv_mul_cancel₀ hdet
  have hpqrs : p * s - q * r ≠ 0 := by
    have heq : p * s - q * r = (trDet M)⁻¹ := by
      have h' : p * s - q * r = (trDet M)⁻¹ * ((trDet M)⁻¹ * trDet M) := by
        simp only [p, q, r, s, trDet]; ring
      rw [h', hΔ, mul_one]
    rw [heq]
    exact inv_ne_zero hdet
  let M' := changeBasisMSC M p q r s
  have hgl := isGL2Iso_changeBasisMSC M hpqrs
  have hL1 : trL1 M' = 1 := by
    rw [isGL2Iso_trL1 hgl]
    simp only [p, q, trDet] at hΔ ⊢
    linear_combination hΔ
  have hL2 : trL2 M' = 0 := by
    rw [isGL2Iso_trL2 hgl]; simp only [r, s]; ring
  have hR1 : trR1 M' = 0 := by
    rw [isGL2Iso_trR1 hgl]; simp only [p, q]; ring
  have hR2 : trR2 M' = 1 := by
    rw [isGL2Iso_trR2 hgl]
    simp only [r, s, trDet] at hΔ ⊢
    linear_combination hΔ
  have hmat : M' = (CatalogChar0.a1 M'.a₁ M'.a₂ M'.a₄ M'.b₁).matrix := by
    simp only [trL1, trL2, trR1, trR2] at hL1 hL2 hR1 hR2
    ext <;> simp only [cat_a1, matA1_def] <;>
      first
      | linear_combination hR2 - hL2
      | linear_combination hR1
      | linear_combination hL1
      | linear_combination hL2
  refine ⟨.a1 M'.a₁ M'.a₂ M'.a₄ M'.b₁, ?_⟩
  rw [← hmat]
  exact nonempty_iso_changeBasisMSC M hpqrs

private theorem exists_normalize_vec (a b : F) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ p q r s : F, p * s - q * r ≠ 0 ∧ p * a + q * b = 1 ∧ r * a + s * b = 0 := by
  by_cases ha : a ≠ 0
  · refine ⟨a⁻¹, 0, -b, a, by simp [inv_mul_cancel₀ ha], ?_, ?_⟩
    · simp [inv_mul_cancel₀ ha]
    · ring
  · push Not at ha
    have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha)
    refine ⟨0, b⁻¹, 1, 0, by simp [inv_ne_zero hb], ?_, ?_⟩
    · simp [inv_mul_cancel₀ hb]
    · simp [ha]

private theorem exists_normalize_trL (M : StructConst2 F) (hL : trL1 M ≠ 0 ∨ trL2 M ≠ 0) :
    ∃ M₁ : StructConst2 F,
      Nonempty (NonUnitalAlgEquiv F (StructConst2Alg M) (StructConst2Alg M₁)) ∧
      trL1 M₁ = 1 ∧ trL2 M₁ = 0 := by
  obtain ⟨p, q, r, s, hdet, h1, h2⟩ := exists_normalize_vec (trL1 M) (trL2 M) hL
  have hgl := isGL2Iso_changeBasisMSC M hdet
  exact ⟨changeBasisMSC M p q r s, nonempty_iso_changeBasisMSC M hdet,
    (isGL2Iso_trL1 hgl).trans h1, (isGL2Iso_trL2 hgl).trans h2⟩

private theorem case2_step {M₁ M' : StructConst2 F}
    (hb3 : M₁.b₃ = 1 - M₁.a₁) (hb4 : M₁.b₄ = -M₁.a₂) (ha3 : M₁.a₃ = M₁.a₂)
    {q s : F} (hs : s ≠ 0) (hM' : M' = changeBasisMSC M₁ 1 q 0 s) :
    M'.a₁ = M₁.a₁ + 2 * M₁.a₂ * q + M₁.a₄ * q ^ 2 ∧
    M'.a₂ = s * (M₁.a₂ + M₁.a₄ * q) ∧ M'.a₃ = M'.a₂ ∧ M'.a₄ = M₁.a₄ * s ^ 2 ∧
    M'.b₁ = s⁻¹ * (M₁.b₁ + (1 - 2 * M₁.a₁ + M₁.b₂) * q -
      3 * M₁.a₂ * q ^ 2 - M₁.a₄ * q ^ 3) ∧
    M'.b₂ = M₁.b₂ - 2 * M₁.a₂ * q - M₁.a₄ * q ^ 2 ∧
    M'.b₃ = 1 - M'.a₁ ∧ M'.b₄ = -M'.a₂ := by
  subst hM'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [changeBasisMSC, hb3, hb4, ha3]; field_simp [hs]; ring

private theorem exists_case2 (h2 : (2 : F) ≠ 0) (M : StructConst2 F)
    (hdet : trDet M = 0) (hL : trL1 M ≠ 0 ∨ trL2 M ≠ 0) :
    ∃ c : CatalogChar0 F,
      Nonempty (NonUnitalAlgEquiv F (StructConst2Alg M) (StructConst2Alg c.matrix)) := by
  obtain ⟨M₁, hiso1, hL1, hL2⟩ := exists_normalize_trL M hL
  have hR2 : trR2 M₁ = 0 := by
    obtain ⟨p, q, r, s, hgl⟩ := (StructConst2Alg.nonempty_iso_iff_exists_gl2 M M₁).mp hiso1
    have hdet1 := isGL2Iso_trDet hgl
    rw [hdet, mul_zero] at hdet1
    simpa [trDet, hL1, hL2] using hdet1
  simp only [trL1, trL2, trR2] at hL1 hL2 hR2
  have hb3 : M₁.b₃ = 1 - M₁.a₁ := by linear_combination hL1
  have hb4 : M₁.b₄ = -M₁.a₂ := by linear_combination hL2
  have ha3 : M₁.a₃ = M₁.a₂ := by linear_combination hR2 - hL2
  by_cases ha4 : M₁.a₄ ≠ 0
  · let q := -M₁.a₂ / M₁.a₄
    let b1t := M₁.b₁ + (1 - 2 * M₁.a₁ + M₁.b₂) * q - 3 * M₁.a₂ * q ^ 2 - M₁.a₄ * q ^ 3
    have hq : M₁.a₂ + M₁.a₄ * q = 0 := by simp only [q]; field_simp [ha4]; ring
    by_cases hb1t : b1t ≠ 0
    · have hdet2 : (1 : F) * b1t - q * 0 ≠ 0 := by simpa using hb1t
      let M' := changeBasisMSC M₁ 1 q 0 b1t
      obtain ⟨_, ha2', ha3', ha4', hb1', _, hb3', hb4'⟩ :=
        case2_step hb3 hb4 ha3 hb1t (rfl : M' = _)
      have ha4_ne : M'.a₄ ≠ 0 := by rw [ha4']; exact mul_ne_zero ha4 (pow_ne_zero 2 hb1t)
      have hb1_eq : M'.b₁ = 1 := by rw [hb1']; exact inv_mul_cancel₀ hb1t
      have hmat : M' = (CatalogChar0.a2 M'.a₁ M'.a₄ M'.b₂ ha4_ne).matrix := by
        ext <;> simp [cat_a2, matA2_def, ha2', hq, ha3', hb1_eq, hb3', hb4']
      refine ⟨.a2 M'.a₁ M'.a₄ M'.b₂ ha4_ne, iso_trans hiso1 ?_⟩
      rw [← hmat]; exact nonempty_iso_changeBasisMSC M₁ hdet2
    · push Not at hb1t
      have hdet2 : (1 : F) * 1 - q * 0 ≠ 0 := by simp
      let M' := changeBasisMSC M₁ 1 q 0 1
      obtain ⟨_, ha2', ha3', _, hb1', _, hb3', hb4'⟩ :=
        case2_step hb3 hb4 ha3 one_ne_zero (rfl : M' = _)
      have hb1_eq : M'.b₁ = 0 := by rw [hb1']; change 1⁻¹ * b1t = 0; rw [hb1t, mul_zero]
      have hmat : M' = (CatalogChar0.a3 M'.a₁ M'.a₄ M'.b₂).matrix := by
        ext <;> simp [cat_a3, matA3_def, ha2', hq, ha3', hb1_eq, hb3', hb4']
      refine ⟨.a3 M'.a₁ M'.a₄ M'.b₂, iso_trans hiso1 ?_⟩
      rw [← hmat]; exact nonempty_iso_changeBasisMSC M₁ hdet2
  · push Not at ha4
    by_cases ha2 : M₁.a₂ ≠ 0
    · let q := -M₁.a₁ / (2 * M₁.a₂)
      let s := (M₁.a₂)⁻¹
      have hs : s ≠ 0 := inv_ne_zero ha2
      have hdet2 : (1 : F) * s - q * 0 ≠ 0 := by simpa using hs
      let M' := changeBasisMSC M₁ 1 q 0 s
      obtain ⟨ha1', ha2', ha3', ha4', _, _, hb3', hb4'⟩ :=
        case2_step hb3 hb4 ha3 hs (rfl : M' = _)
      have ha1_eq : M'.a₁ = 0 := by rw [ha1', ha4]; simp only [q]; field_simp [h2, ha2]; ring
      have ha2_eq : M'.a₂ = 1 := by rw [ha2', ha4]; simp [s, inv_mul_cancel₀ ha2]
      have hmat : M' = (CatalogChar0.a4 M'.b₁ M'.b₂).matrix := by
        ext <;> simp [cat_a4, matA4_def, ha1_eq, ha2_eq, ha3', ha4', ha4, hb3', hb4']
      refine ⟨.a4 M'.b₁ M'.b₂, iso_trans hiso1 ?_⟩
      rw [← hmat]; exact nonempty_iso_changeBasisMSC M₁ hdet2
    · push Not at ha2
      let c0 := 1 - 2 * M₁.a₁ + M₁.b₂
      by_cases hc0 : c0 ≠ 0
      · let q := -M₁.b₁ / c0
        have hdet2 : (1 : F) * 1 - q * 0 ≠ 0 := by simp
        let M' := changeBasisMSC M₁ 1 q 0 1
        obtain ⟨ha1', ha2', ha3', ha4', hb1', hb2', hb3', hb4'⟩ :=
          case2_step hb3 hb4 ha3 one_ne_zero (rfl : M' = _)
        have hb1_eq : M'.b₁ = 0 := by
          rw [hb1', ha2, ha4]
          have hq' : c0 * q = -M₁.b₁ := mul_div_cancel₀ (-M₁.b₁) hc0
          simp only [c0] at hq'; linear_combination hq'
        have hmat : M' = (CatalogChar0.a3 M₁.a₁ 0 M₁.b₂).matrix := by
          ext <;>
            simp [cat_a3, matA3_def, ha1', ha2', ha3', ha4', hb1_eq, hb2', ha2, ha4, hb3', hb4']
        refine ⟨.a3 M₁.a₁ 0 M₁.b₂, iso_trans hiso1 ?_⟩
        rw [← hmat]; exact nonempty_iso_changeBasisMSC M₁ hdet2
      · push Not at hc0
        have hb2_eq : M₁.b₂ = 2 * M₁.a₁ - 1 := by simp only [c0] at hc0; linear_combination hc0
        by_cases hb1 : M₁.b₁ = 0
        · have hmat : M₁ = (CatalogChar0.a3 M₁.a₁ 0 M₁.b₂).matrix := by
            ext <;> simp [cat_a3, matA3_def, ha2, ha3, ha4, hb1, hb3, hb4]
          refine ⟨.a3 M₁.a₁ 0 M₁.b₂, ?_⟩; rw [← hmat]; exact hiso1
        · have hdet2 : (1 : F) * M₁.b₁ - 0 * 0 ≠ 0 := by simpa using hb1
          let M' := changeBasisMSC M₁ 1 0 0 M₁.b₁
          obtain ⟨ha1', ha2', ha3', ha4', hb1', hb2', hb3', hb4'⟩ :=
            case2_step hb3 hb4 ha3 hb1 (rfl : M' = _)
          have hmat : M' = (CatalogChar0.a5 M₁.a₁).matrix := by
            ext <;> simp [cat_a5, matA5_def, ha1', ha2', ha3', ha4', hb1',
              inv_mul_cancel₀ hb1, hb2', hb2_eq, ha2, ha4, hb3', hb4']
          refine ⟨.a5 M₁.a₁, iso_trans hiso1 ?_⟩
          rw [← hmat]; exact nonempty_iso_changeBasisMSC M₁ hdet2

private theorem exists_normalize_trR (M : StructConst2 F) (hR : trR1 M ≠ 0 ∨ trR2 M ≠ 0) :
    ∃ M₁ : StructConst2 F,
      Nonempty (NonUnitalAlgEquiv F (StructConst2Alg M) (StructConst2Alg M₁)) ∧
      trR1 M₁ = 1 ∧ trR2 M₁ = 0 := by
  obtain ⟨p, q, r, s, hdet, h1, h2⟩ := exists_normalize_vec (trR1 M) (trR2 M) hR
  have hgl := isGL2Iso_changeBasisMSC M hdet
  exact ⟨changeBasisMSC M p q r s, nonempty_iso_changeBasisMSC M hdet,
    (isGL2Iso_trR1 hgl).trans h1, (isGL2Iso_trR2 hgl).trans h2⟩

private theorem case3_step {M₁ M' : StructConst2 F}
    (hb2 : M₁.b₂ = 1 - M₁.a₁) (hb3 : M₁.b₃ = -M₁.a₁) (hb4 : M₁.b₄ = -M₁.a₂)
    (ha3 : M₁.a₃ = M₁.a₂) {q s : F} (hs : s ≠ 0) (hM' : M' = changeBasisMSC M₁ 1 q 0 s) :
    M'.a₁ = M₁.a₁ + 2 * M₁.a₂ * q + M₁.a₄ * q ^ 2 ∧
    M'.a₂ = s * (M₁.a₂ + M₁.a₄ * q) ∧ M'.a₃ = M'.a₂ ∧ M'.a₄ = M₁.a₄ * s ^ 2 ∧
    M'.b₁ = s⁻¹ * (M₁.b₁ + (1 - 3 * M₁.a₁) * q - 3 * M₁.a₂ * q ^ 2 - M₁.a₄ * q ^ 3) ∧
    M'.b₂ = 1 - M'.a₁ ∧ M'.b₃ = -M'.a₁ ∧ M'.b₄ = -M'.a₂ := by
  subst hM'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [changeBasisMSC, hb2, hb3, hb4, ha3]; field_simp [hs]; ring

private theorem exists_case3 (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (M : StructConst2 F)
    (hL1 : trL1 M = 0) (hL2 : trL2 M = 0) (hR : trR1 M ≠ 0 ∨ trR2 M ≠ 0) :
    ∃ c : CatalogChar0 F,
      Nonempty (NonUnitalAlgEquiv F (StructConst2Alg M) (StructConst2Alg c.matrix)) := by
  obtain ⟨M₁, hiso1, hR1, hR2⟩ := exists_normalize_trR M hR
  obtain ⟨hL1', hL2'⟩ : trL1 M₁ = 0 ∧ trL2 M₁ = 0 := by
    obtain ⟨p, q, r, s, hgl⟩ := (StructConst2Alg.nonempty_iso_iff_exists_gl2 M M₁).mp hiso1
    exact (isGL2Iso_trL_eq_zero hgl).mpr ⟨hL1, hL2⟩
  simp only [trL1, trL2, trR1, trR2] at hL1' hL2' hR1 hR2
  have hb3 : M₁.b₃ = -M₁.a₁ := by linear_combination hL1'
  have hb4 : M₁.b₄ = -M₁.a₂ := by linear_combination hL2'
  have hb2 : M₁.b₂ = 1 - M₁.a₁ := by linear_combination hR1
  have ha3 : M₁.a₃ = M₁.a₂ := by linear_combination hR2 - hL2'
  by_cases ha4 : M₁.a₄ ≠ 0
  · let q := -M₁.a₂ / M₁.a₄
    let b1t := M₁.b₁ + (1 - 3 * M₁.a₁) * q - 3 * M₁.a₂ * q ^ 2 - M₁.a₄ * q ^ 3
    have hq : M₁.a₂ + M₁.a₄ * q = 0 := by simp only [q]; field_simp [ha4]; ring
    by_cases hb1t : b1t ≠ 0
    · have hdet2 : (1 : F) * b1t - q * 0 ≠ 0 := by simpa using hb1t
      let M' := changeBasisMSC M₁ 1 q 0 b1t
      obtain ⟨_, ha2', ha3', ha4', hb1', hb2', hb3', hb4'⟩ :=
        case3_step hb2 hb3 hb4 ha3 hb1t (rfl : M' = _)
      have ha4_ne : M'.a₄ ≠ 0 := by rw [ha4']; exact mul_ne_zero ha4 (pow_ne_zero 2 hb1t)
      have hb1_eq : M'.b₁ = 1 := by rw [hb1']; exact inv_mul_cancel₀ hb1t
      have hmat : M' = (CatalogChar0.a6 M'.a₁ M'.a₄ ha4_ne).matrix := by
        ext <;> simp [cat_a6, matA6_def, ha2', hq, ha3', hb1_eq, hb2', hb3', hb4']
      refine ⟨.a6 M'.a₁ M'.a₄ ha4_ne, iso_trans hiso1 ?_⟩
      rw [← hmat]; exact nonempty_iso_changeBasisMSC M₁ hdet2
    · push Not at hb1t
      have hdet2 : (1 : F) * 1 - q * 0 ≠ 0 := by simp
      let M' := changeBasisMSC M₁ 1 q 0 1
      obtain ⟨_, ha2', ha3', _, hb1', hb2', hb3', hb4'⟩ :=
        case3_step hb2 hb3 hb4 ha3 one_ne_zero (rfl : M' = _)
      have hb1_eq : M'.b₁ = 0 := by rw [hb1']; change 1⁻¹ * b1t = 0; rw [hb1t, mul_zero]
      have hmat : M' = (CatalogChar0.a7 M'.a₁ M'.a₄).matrix := by
        ext <;> simp [cat_a7, matA7_def, ha2', hq, ha3', hb1_eq, hb2', hb3', hb4']
      refine ⟨.a7 M'.a₁ M'.a₄, iso_trans hiso1 ?_⟩
      rw [← hmat]; exact nonempty_iso_changeBasisMSC M₁ hdet2
  · push Not at ha4
    by_cases ha2 : M₁.a₂ ≠ 0
    · let q := -M₁.a₁ / (2 * M₁.a₂)
      let s := (M₁.a₂)⁻¹
      have hs : s ≠ 0 := inv_ne_zero ha2
      have hdet2 : (1 : F) * s - q * 0 ≠ 0 := by simpa using hs
      let M' := changeBasisMSC M₁ 1 q 0 s
      obtain ⟨ha1', ha2', ha3', ha4', _, hb2', hb3', hb4'⟩ :=
        case3_step hb2 hb3 hb4 ha3 hs (rfl : M' = _)
      have ha1_eq : M'.a₁ = 0 := by rw [ha1', ha4]; simp only [q]; field_simp [h2, ha2]; ring
      have ha2_eq : M'.a₂ = 1 := by rw [ha2', ha4]; simp [s, inv_mul_cancel₀ ha2]
      have hmat : M' = (CatalogChar0.a8 M'.b₁).matrix := by
        ext <;> simp [cat_a8, matA8_def, ha1_eq, ha2_eq, ha3', ha4', ha4, hb2', hb3', hb4']
      refine ⟨.a8 M'.b₁, iso_trans hiso1 ?_⟩
      rw [← hmat]; exact nonempty_iso_changeBasisMSC M₁ hdet2
    · push Not at ha2
      let c0 := 1 - 3 * M₁.a₁
      by_cases hc0 : c0 ≠ 0
      · let q := -M₁.b₁ / c0
        have hdet2 : (1 : F) * 1 - q * 0 ≠ 0 := by simp
        let M' := changeBasisMSC M₁ 1 q 0 1
        obtain ⟨ha1', ha2', ha3', ha4', hb1', hb2', hb3', hb4'⟩ :=
          case3_step hb2 hb3 hb4 ha3 one_ne_zero (rfl : M' = _)
        have hb1_eq : M'.b₁ = 0 := by
          rw [hb1', ha2, ha4]
          have hq' : c0 * q = -M₁.b₁ := mul_div_cancel₀ (-M₁.b₁) hc0
          simp only [c0] at hq'; linear_combination hq'
        have hmat : M' = (CatalogChar0.a7 M₁.a₁ 0).matrix := by
          ext <;>
            simp [cat_a7, matA7_def, ha1', ha2', ha3', ha4', hb1_eq, hb2', ha2, ha4, hb3', hb4']
        refine ⟨.a7 M₁.a₁ 0, iso_trans hiso1 ?_⟩
        rw [← hmat]; exact nonempty_iso_changeBasisMSC M₁ hdet2
      · push Not at hc0
        have ha1_eq : M₁.a₁ = (3 : F)⁻¹ := by
          have h1 : 3 * M₁.a₁ = 1 := by simp only [c0] at hc0; linear_combination -hc0
          calc M₁.a₁ = (3 : F)⁻¹ * (3 * M₁.a₁) := by rw [← mul_assoc, inv_mul_cancel₀ h3, one_mul]
            _ = (3 : F)⁻¹ := by rw [h1, mul_one]
        by_cases hb1 : M₁.b₁ = 0
        · have hmat : M₁ = (CatalogChar0.a7 M₁.a₁ 0).matrix := by
            ext <;> simp [cat_a7, matA7_def, ha2, ha3, ha4, hb1, hb2, hb3, hb4]
          refine ⟨.a7 M₁.a₁ 0, ?_⟩; rw [← hmat]; exact hiso1
        · have hdet2 : (1 : F) * M₁.b₁ - 0 * 0 ≠ 0 := by simpa using hb1
          let M' := changeBasisMSC M₁ 1 0 0 M₁.b₁
          obtain ⟨ha1', ha2', ha3', ha4', hb1', hb2', hb3', hb4'⟩ :=
            case3_step hb2 hb3 hb4 ha3 hb1 (rfl : M' = _)
          have h23 : 1 - (3 : F)⁻¹ = 2 * (3 : F)⁻¹ := by
            have h3' : (3 : F)⁻¹ * 3 = 1 := inv_mul_cancel₀ h3
            linear_combination -h3'
          have hmat : M' = (CatalogChar0.a9).matrix := by
            ext <;> simp [cat_a9, matA9_def, ha1', ha1_eq, ha2', ha3', ha4', hb1',
              inv_mul_cancel₀ hb1, hb2', ha2, ha4, hb3', hb4', h23]
          refine ⟨.a9, iso_trans hiso1 ?_⟩
          rw [← hmat]; exact nonempty_iso_changeBasisMSC M₁ hdet2

/-! ### Case 4: Both trace linear forms vanish ($\ell_L = \ell_R = 0$) -/

/-- Binary cubic form $C_M(x, y) = b_1 x^3 - 3 a_1 x^2 y - 3 a_2 x y^2 - a_4 y^3$
governing collinearity of $v^2$ and $v$ when $\ell_L = \ell_R = 0$. -/
private def cubic4 (M : StructConst2 F) (x y : F) : F :=
  M.b₁ * x ^ 3 - 3 * M.a₁ * x ^ 2 * y - 3 * M.a₂ * x * y ^ 2 - M.a₄ * y ^ 3

private theorem trZero_eqs {M : StructConst2 F}
    (hL1 : trL1 M = 0) (hL2 : trL2 M = 0) (hR1 : trR1 M = 0) (hR2 : trR2 M = 0) :
    M.b₃ = -M.a₁ ∧ M.b₄ = -M.a₂ ∧ M.b₂ = -M.a₁ ∧ M.a₃ = M.a₂ := by
  simp only [trL1, trL2, trR1, trR2] at hL1 hL2 hR1 hR2
  exact ⟨by linear_combination hL1, by linear_combination hL2,
    by linear_combination hR1, by linear_combination hR2 - hL2⟩

private theorem changeBasisMSC_a4_of_trZero {M : StructConst2 F}
    (hL1 : trL1 M = 0) (hL2 : trL2 M = 0) (hR1 : trR1 M = 0) (hR2 : trR2 M = 0)
    (p q r s : F) :
    (changeBasisMSC M p q r s).a₄ = -(p * s - q * r)⁻¹ * cubic4 M r s := by
  obtain ⟨hb3, hb4, hb2, ha3⟩ := trZero_eqs hL1 hL2 hR1 hR2
  simp only [changeBasisMSC, cubic4, hb2, hb3, hb4, ha3]
  ring

private theorem cubic4_gl2 {M M' : StructConst2 F} {p q r s : F}
    (hM : trL1 M = 0 ∧ trL2 M = 0 ∧ trR1 M = 0 ∧ trR2 M = 0)
    (hM' : trL1 M' = 0 ∧ trL2 M' = 0 ∧ trR1 M' = 0 ∧ trR2 M' = 0)
    (hgl : IsGL2Iso M M' p q r s) (u v : F) :
    cubic4 M (p * u + r * v) (q * u + s * v) = (p * s - q * r) * cubic4 M' u v := by
  obtain ⟨hb3, hb4, hb2, ha3⟩ := trZero_eqs hM.1 hM.2.1 hM.2.2.1 hM.2.2.2
  obtain ⟨hb3', hb4', hb2', ha3'⟩ := trZero_eqs hM'.1 hM'.2.1 hM'.2.2.1 hM'.2.2.2
  rcases hgl with ⟨_, h11f, h11s, h12f, h12s, _, _, h22f, h22s⟩
  simp only [hb2, hb3, hb4, ha3, hb2', hb4'] at h11f h11s h12f h12s h22f h22s
  have e11f : M'.a₁ * p + M'.b₁ * r = M.a₁ * p * p + 2 * M.a₂ * p * q + M.a₄ * q * q := by
    linear_combination h11f
  have e11s : M'.a₁ * q + M'.b₁ * s = M.b₁ * p * p - 2 * M.a₁ * p * q - M.a₂ * q * q := by
    linear_combination h11s
  have e12f : M'.a₂ * p - M'.a₁ * r = M.a₁ * p * r + M.a₂ * (p * s + q * r) + M.a₄ * q * s := by
    linear_combination h12f
  have e12s : M'.a₂ * q - M'.a₁ * s = M.b₁ * p * r - M.a₁ * (p * s + q * r) - M.a₂ * q * s := by
    linear_combination h12s
  have e22f : M'.a₄ * p - M'.a₂ * r = M.a₁ * r * r + 2 * M.a₂ * r * s + M.a₄ * s * s := by
    linear_combination h22f
  have e22s : M'.a₄ * q - M'.a₂ * s = M.b₁ * r * r - 2 * M.a₁ * r * s - M.a₂ * s * s := by
    linear_combination h22s
  simp only [cubic4]
  linear_combination
    (u ^ 3 * q + 2 * u ^ 2 * v * s) * e11f - (u ^ 3 * p + 2 * u ^ 2 * v * r) * e11s +
    (u ^ 2 * v * q + 2 * u * v ^ 2 * s) * e12f - (u ^ 2 * v * p + 2 * u * v ^ 2 * r) * e12s +
    (u * v ^ 2 * q + v ^ 3 * s) * e22f - (u * v ^ 2 * p + v ^ 3 * r) * e22s

private theorem cubic4_ne_zero_of_iso {M M' : StructConst2 F}
    (hM : trL1 M = 0 ∧ trL2 M = 0 ∧ trR1 M = 0 ∧ trR2 M = 0)
    (hiso : Nonempty (NonUnitalAlgEquiv F (StructConst2Alg M) (StructConst2Alg M')))
    (hno : ∀ u v : F, (u ≠ 0 ∨ v ≠ 0) → cubic4 M u v ≠ 0) :
    ∀ u v : F, (u ≠ 0 ∨ v ≠ 0) → cubic4 M' u v ≠ 0 := by
  obtain ⟨p, q, r, s, hgl⟩ := (StructConst2Alg.nonempty_iso_iff_exists_gl2 M M').mp hiso
  have hM' := isGL2Iso_trZero hgl hM
  intro u v huv hcub
  have huv' : p * u + r * v ≠ 0 ∨ q * u + s * v ≠ 0 := by
    by_contra! h0
    apply huv.elim <;> intro hnz <;> apply hnz <;> apply mul_left_cancel₀ hgl.1
    · linear_combination s * h0.1 - r * h0.2
    · linear_combination -q * h0.1 + p * h0.2
  apply hno (p * u + r * v) (q * u + s * v) huv'
  rw [cubic4_gl2 hM hM' hgl u v, hcub, mul_zero]

private theorem exists_case4_of_a4_zero_a2_ne_zero (h2 : (2 : F) ≠ 0) (M : StructConst2 F)
    (ha4 : M.a₄ = 0) (ha2 : M.a₂ ≠ 0)
    (hL1 : trL1 M = 0) (hL2 : trL2 M = 0) (hR1 : trR1 M = 0) (hR2 : trR2 M = 0) :
    ∃ c : CatalogChar0 F,
      Nonempty (NonUnitalAlgEquiv F (StructConst2Alg M) (StructConst2Alg c.matrix)) := by
  obtain ⟨hb3, hb4, hb2, ha3⟩ := trZero_eqs hL1 hL2 hR1 hR2
  let q := -M.a₁ / (2 * M.a₂)
  have hdet1 : (1 : F) * 1 - q * 0 ≠ 0 := by simp
  let M₁ := changeBasisMSC M 1 q 0 1
  have hM₁ : M₁.a₁ = 0 ∧ M₁.a₂ = M.a₂ ∧ M₁.a₃ = M.a₂ ∧ M₁.a₄ = 0 ∧
      M₁.b₂ = 0 ∧ M₁.b₃ = 0 ∧ M₁.b₄ = -M.a₂ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [M₁, changeBasisMSC, ha4, hb2, hb3, hb4, ha3, q]; field_simp [h2, ha2]; ring
  let s := (M.a₂)⁻¹
  have hs : s ≠ 0 := inv_ne_zero ha2
  have hdet2 : s * s - 0 * 0 ≠ 0 := by simpa using mul_ne_zero hs hs
  let M₂ := changeBasisMSC M₁ s 0 0 s
  have hM₂ : M₂.a₂ = 1 ∧ M₂.a₃ = 1 ∧ M₂.b₄ = -1 := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [M₂, changeBasisMSC, hM₁.1, hM₁.2.1, hM₁.2.2.1, hM₁.2.2.2.1,
        hM₁.2.2.2.2.1, hM₁.2.2.2.2.2.1, hM₁.2.2.2.2.2.2, s]; field_simp [ha2, hs]; ring
  have hmat : M₂ = (CatalogChar0.a12 M₂.b₁).matrix := by
    ext <;> simp only [cat_a12, matA12_def, hM₂.1, hM₂.2.1, hM₂.2.2] <;>
      simp only [M₂, changeBasisMSC, hM₁.1, hM₁.2.1, hM₁.2.2.1, hM₁.2.2.2.1,
        hM₁.2.2.2.2.1, hM₁.2.2.2.2.2.1, hM₁.2.2.2.2.2.2] <;> ring
  refine ⟨.a12 M₂.b₁, iso_trans (nonempty_iso_changeBasisMSC M hdet1) ?_⟩
  rw [← hmat]; exact nonempty_iso_changeBasisMSC M₁ hdet2

private theorem exists_case4_of_a4_a2_zero_b1_ne_zero (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (M : StructConst2 F) (ha4 : M.a₄ = 0) (ha2 : M.a₂ = 0) (hb1 : M.b₁ ≠ 0)
    (hL1 : trL1 M = 0) (hL2 : trL2 M = 0) (hR1 : trR1 M = 0) (hR2 : trR2 M = 0) :
    ∃ c : CatalogChar0 F,
      Nonempty (NonUnitalAlgEquiv F (StructConst2Alg M) (StructConst2Alg c.matrix)) := by
  obtain ⟨hb3, hb4, hb2, ha3⟩ := trZero_eqs hL1 hL2 hR1 hR2
  by_cases ha1 : M.a₁ = 0
  · let s := (M.b₁)⁻¹
    have hs : s ≠ 0 := inv_ne_zero hb1
    have hdet : s * s - 0 * 0 ≠ 0 := by simpa using mul_ne_zero hs hs
    let M₁ := changeBasisMSC M s 0 0 s
    have hb1_1 : M₁.b₁ = 1 := by
      simp only [M₁, changeBasisMSC, ha1, ha2, ha3, ha4, hb2, hb3, hb4, s]; field_simp [hb1]; ring
    have hmat : M₁ = (CatalogChar0.a13).matrix := by
      ext <;> simp only [cat_a13, matA13_def, hb1_1] <;>
        simp only [M₁, changeBasisMSC, ha1, ha2, ha3, ha4, hb2, hb3, hb4] <;> ring
    refine ⟨.a13, ?_⟩; rw [← hmat]; exact nonempty_iso_changeBasisMSC M hdet
  · have hdet : (1 : F) * M.b₁ - 0 * (3 * M.a₁) ≠ 0 := by simpa using hb1
    let M₁ := changeBasisMSC M 1 0 (3 * M.a₁) M.b₁
    have hgl := isGL2Iso_changeBasisMSC M hdet
    have ha4_1 : M₁.a₄ = 0 := by
      rw [changeBasisMSC_a4_of_trZero hL1 hL2 hR1 hR2]; simp only [cubic4, ha2, ha4]; ring
    have ha2_1 : M₁.a₂ = -3 * M.a₁ ^ 2 := by
      simp only [M₁, changeBasisMSC, ha2, ha3, ha4, hb2, hb3, hb4]
      have hb1' : M.b₁⁻¹ * M.b₁ = 1 := inv_mul_cancel₀ hb1
      linear_combination (-3 * M.a₁ ^ 2) * hb1'
    have ha2_ne : M₁.a₂ ≠ 0 := by
      rw [ha2_1]; exact mul_ne_zero (neg_ne_zero.mpr h3) (pow_ne_zero 2 ha1)
    have hL' := (isGL2Iso_trL_eq_zero hgl).mpr ⟨hL1, hL2⟩
    have hR' := (isGL2Iso_trR_eq_zero hgl).mpr ⟨hR1, hR2⟩
    obtain ⟨c, hc⟩ := exists_case4_of_a4_zero_a2_ne_zero h2 M₁ ha4_1 ha2_ne hL'.1 hL'.2 hR'.1 hR'.2
    exact ⟨c, iso_trans (nonempty_iso_changeBasisMSC M hdet) hc⟩

private theorem exists_case4_of_a4_zero (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (M : StructConst2 F)
    (hMne : M ≠ 0) (ha4 : M.a₄ = 0)
    (hL1 : trL1 M = 0) (hL2 : trL2 M = 0) (hR1 : trR1 M = 0) (hR2 : trR2 M = 0) :
    ∃ c : CatalogChar0 F,
      Nonempty (NonUnitalAlgEquiv F (StructConst2Alg M) (StructConst2Alg c.matrix)) := by
  by_cases ha2 : M.a₂ ≠ 0
  · exact exists_case4_of_a4_zero_a2_ne_zero h2 M ha4 ha2 hL1 hL2 hR1 hR2
  · push Not at ha2
    by_cases hb1 : M.b₁ ≠ 0
    · exact exists_case4_of_a4_a2_zero_b1_ne_zero h2 h3 M ha4 ha2 hb1 hL1 hL2 hR1 hR2
    · push Not at hb1
      obtain ⟨hb3, hb4, hb2, ha3⟩ := trZero_eqs hL1 hL2 hR1 hR2
      have ha1 : M.a₁ ≠ 0 := fun ha1 ↦ hMne (by
        ext <;> simp [ha1, ha2, ha3, ha4, hb1, hb2, hb3, hb4])
      have hdet : (1 : F) * 1 - 1 * 0 ≠ 0 := by simp
      let M₁ := changeBasisMSC M 1 1 0 1
      have hgl := isGL2Iso_changeBasisMSC M hdet
      have hM₁ : M₁.a₄ = 0 ∧ M₁.a₂ = 0 ∧ M₁.b₁ = -3 * M.a₁ := by
        refine ⟨?_, ?_, ?_⟩ <;>
        · simp only [M₁, changeBasisMSC, ha2, ha3, ha4, hb1, hb2, hb3, hb4]; ring
      have hb1_ne : M₁.b₁ ≠ 0 := by
        rw [hM₁.2.2]; exact mul_ne_zero (neg_ne_zero.mpr h3) ha1
      have hL' := (isGL2Iso_trL_eq_zero hgl).mpr ⟨hL1, hL2⟩
      have hR' := (isGL2Iso_trR_eq_zero hgl).mpr ⟨hR1, hR2⟩
      obtain ⟨c, hc⟩ :=
        exists_case4_of_a4_a2_zero_b1_ne_zero h2 h3 M₁ hM₁.1 hM₁.2.1 hb1_ne hL'.1 hL'.2 hR'.1 hR'.2
      exact ⟨c, iso_trans (nonempty_iso_changeBasisMSC M hdet) hc⟩

private theorem exists_case4_of_matA10 (h2 : (2 : F) ≠ 0) (β₁ : F)
    (hno : ∀ u v : F, (u ≠ 0 ∨ v ≠ 0) → cubic4 (matA10 β₁) u v ≠ 0) :
    ∃ c : CatalogChar0 F,
      Nonempty (NonUnitalAlgEquiv F (StructConst2Alg (matA10 β₁)) (StructConst2Alg c.matrix)) := by
  by_cases hnr : NoRootA10 β₁
  · exact ⟨.a10 β₁ hnr, ⟨NonUnitalAlgEquiv.refl F _⟩⟩
  · simp only [noRootA10_def, not_forall, not_not] at hnr
    obtain ⟨t, hprod⟩ := hnr
    have htr : trL1 (matA10 β₁) = 0 ∧ trL2 (matA10 β₁) = 0 ∧
        trR1 (matA10 β₁) = 0 ∧ trR2 (matA10 β₁) = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [trL1, trL2, trR1, trR2, matA10_def]
    by_cases hD : β₁ * t ^ 2 + β₁ * t + 1 = 0
    · have h2t : 2 + β₁ * t ≠ 0 := by
        intro h2t
        have hbt : β₁ * t = -2 := by linear_combination h2t
        have h3' : 2 * t + 1 = 0 := by linear_combination -hD + t * hbt + hbt
        have hβ₁_eq : β₁ = 4 := by linear_combination -2 * hbt + β₁ * h3'
        apply hno 1 (-2) (Or.inl one_ne_zero)
        simp only [cubic4, matA10_def, hβ₁_eq]; ring
      have hdet : t * (β₁ * t) - 1 * 1 ≠ 0 := fun h0 ↦ h2t (by linear_combination hD - h0)
      let M₃ := changeBasisMSC (matA10 β₁) t 1 1 (β₁ * t)
      have hM₃_zero : M₃.a₁ = 0 ∧ M₃.a₂ = 0 ∧ M₃.a₃ = 0 ∧
          M₃.b₂ = 0 ∧ M₃.b₃ = 0 ∧ M₃.b₄ = 0 := by
        have hzero : ∀ x : F, x = 0 → (t * (β₁ * t) - 1 * 1)⁻¹ * x = 0 := fun x hx ↦ by
          rw [hx, mul_zero]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        · simp only [M₃, changeBasisMSC, matA10_def]; apply hzero
          first | linear_combination hD | linear_combination (β₁ * t) * hD
                | linear_combination -hD | linear_combination -(β₁ * t) * hD
      have ha4_3 : M₃.a₄ ≠ 0 := by
        rw [changeBasisMSC_a4_of_trZero htr.1 htr.2.1 htr.2.2.1 htr.2.2.2]
        simp only [cubic4, matA10_def]
        intro h0
        rcases mul_eq_zero.mp h0 with hinv | hcub
        · exact inv_ne_zero hdet (neg_eq_zero.mp hinv)
        · exact hno 1 (β₁ * t) (Or.inl one_ne_zero)
            (by simp only [cubic4, matA10_def]; exact hcub)
      have htr₃ : trL1 M₃ = 0 ∧ trL2 M₃ = 0 ∧ trR1 M₃ = 0 ∧ trR2 M₃ = 0 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp [trL1, trL2, trR1, trR2, hM₃_zero.1, hM₃_zero.2.1, hM₃_zero.2.2.1,
            hM₃_zero.2.2.2.1, hM₃_zero.2.2.2.2.1, hM₃_zero.2.2.2.2.2]
      have hno₃ := cubic4_ne_zero_of_iso htr (nonempty_iso_changeBasisMSC (matA10 β₁) hdet) hno
      have hdet4 : M₃.a₄ * 1 - 0 * 0 ≠ 0 := by simpa using ha4_3
      let M₄ := changeBasisMSC M₃ M₃.a₄ 0 0 1
      have hM₄ : M₄.a₁ = 0 ∧ M₄.a₂ = 0 ∧ M₄.a₃ = 0 ∧ M₄.a₄ = 1 ∧
          M₄.b₂ = 0 ∧ M₄.b₃ = 0 ∧ M₄.b₄ = 0 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [M₄, changeBasisMSC, hM₃_zero.1, hM₃_zero.2.1, hM₃_zero.2.2.1,
            hM₃_zero.2.2.2.1, hM₃_zero.2.2.2.2.1, hM₃_zero.2.2.2.2.2]; ring
        · simp only [M₄, changeBasisMSC, hM₃_zero.1, hM₃_zero.2.1, hM₃_zero.2.2.1,
            hM₃_zero.2.2.2.1, hM₃_zero.2.2.2.2.1, hM₃_zero.2.2.2.2.2]; ring
        · simp only [M₄, changeBasisMSC, hM₃_zero.1, hM₃_zero.2.1, hM₃_zero.2.2.1,
            hM₃_zero.2.2.2.1, hM₃_zero.2.2.2.2.1, hM₃_zero.2.2.2.2.2]; ring
        · simpa [M₄, changeBasisMSC, hM₃_zero.1, hM₃_zero.2.1, hM₃_zero.2.2.1,
            hM₃_zero.2.2.2.1, hM₃_zero.2.2.2.2.1, hM₃_zero.2.2.2.2.2] using inv_mul_cancel₀ ha4_3
        · simp only [M₄, changeBasisMSC, hM₃_zero.1, hM₃_zero.2.1, hM₃_zero.2.2.1,
            hM₃_zero.2.2.2.1, hM₃_zero.2.2.2.2.1, hM₃_zero.2.2.2.2.2]; ring
        · simp only [M₄, changeBasisMSC, hM₃_zero.1, hM₃_zero.2.1, hM₃_zero.2.2.1,
            hM₃_zero.2.2.2.1, hM₃_zero.2.2.2.2.1, hM₃_zero.2.2.2.2.2]; ring
        · simp only [M₄, changeBasisMSC, hM₃_zero.1, hM₃_zero.2.1, hM₃_zero.2.2.1,
            hM₃_zero.2.2.2.1, hM₃_zero.2.2.2.2.1, hM₃_zero.2.2.2.2.2]; ring
      have hno₄ := cubic4_ne_zero_of_iso htr₃ (nonempty_iso_changeBasisMSC M₃ hdet4) hno₃
      have hb1_4 : M₄.b₁ ≠ 0 := by simpa [cubic4] using hno₄ 1 0 (Or.inl one_ne_zero)
      have hnr11 : NoRootA11 M₄.b₁ := fun u ↦ by
        simpa [M₄, cubic4, hM₄.1, hM₄.2.1, hM₄.2.2.2.1] using hno₄ 1 u (Or.inl one_ne_zero)
      have hmat : M₄ = (CatalogChar0.a11 M₄.b₁ hb1_4 hnr11).matrix := by
        ext <;> simp [cat_a11, matA11_def, hM₄.1, hM₄.2.1, hM₄.2.2.1, hM₄.2.2.2.1,
          hM₄.2.2.2.2.1, hM₄.2.2.2.2.2.1, hM₄.2.2.2.2.2.2]
      refine ⟨.a11 M₄.b₁ hb1_4 hnr11,
        iso_trans (nonempty_iso_changeBasisMSC (matA10 β₁) hdet) ?_⟩
      rw [← hmat]; exact nonempty_iso_changeBasisMSC M₃ hdet4
    · exfalso
      rcases mul_eq_zero.mp hprod with h12 | hN
      · rcases mul_eq_zero.mp h12 with hK | hD'
        · apply hno t 1 (Or.inr one_ne_zero)
          simp only [cubic4, matA10_def]; linear_combination hK
        · exact hD hD'
      · apply hno (2 * t + 1) (β₁ * t ^ 2 - 1)
        · by_contra! h0
          apply hD
          have h4 : (4 : F) ≠ 0 := by
            have : (4 : F) = 2 * 2 := by norm_num
            rw [this]; exact mul_ne_zero h2 h2
          apply mul_left_cancel₀ h4
          linear_combination 4 * β₁ * t * h0.1 - 4 * h0.2
        · simp only [cubic4, matA10_def]
          have hid : β₁ * (2 * t + 1) ^ 3 - 3 * 0 * (2 * t + 1) ^ 2 * (β₁ * t ^ 2 - 1) -
              3 * 1 * (2 * t + 1) * (β₁ * t ^ 2 - 1) ^ 2 - 1 * (β₁ * t ^ 2 - 1) ^ 3 =
              (-β₁ * t ^ 3 + 3 * t + 1) *
                (β₁ ^ 2 * t ^ 3 + 6 * β₁ * t ^ 2 + 3 * β₁ * t + β₁ - 2) := by ring
          rw [hid, hN, mul_zero]

private theorem exists_case4_no_root (h2 : (2 : F) ≠ 0) (M : StructConst2 F)
    (hL1 : trL1 M = 0) (hL2 : trL2 M = 0) (hR1 : trR1 M = 0) (hR2 : trR2 M = 0)
    (hno : ∀ r s : F, (r ≠ 0 ∨ s ≠ 0) → cubic4 M r s ≠ 0) :
    ∃ c : CatalogChar0 F,
      Nonempty (NonUnitalAlgEquiv F (StructConst2Alg M) (StructConst2Alg c.matrix)) := by
  obtain ⟨hb3, hb4, hb2, ha3⟩ := trZero_eqs hL1 hL2 hR1 hR2
  have ha4 : M.a₄ ≠ 0 := by simpa [cubic4] using hno 0 1 (Or.inr one_ne_zero)
  have hdet1 : M.a₄ * 1 - (-M.a₂) * 0 ≠ 0 := by simpa using ha4
  let M₁ := changeBasisMSC M M.a₄ (-M.a₂) 0 1
  have htr₁ : trL1 M₁ = 0 ∧ trL2 M₁ = 0 ∧ trR1 M₁ = 0 ∧ trR2 M₁ = 0 :=
    isGL2Iso_trZero (isGL2Iso_changeBasisMSC M hdet1) ⟨hL1, hL2, hR1, hR2⟩
  obtain ⟨hb3_1, hb4_1, hb2_1, ha3_1⟩ := trZero_eqs htr₁.1 htr₁.2.1 htr₁.2.2.1 htr₁.2.2.2
  have ha4_1 : M₁.a₄ = 1 := by
    simp only [M₁, changeBasisMSC, hb2, hb3, hb4, ha3]
    have ha4' : (M.a₄ * 1 - -M.a₂ * 0)⁻¹ * M.a₄ = 1 := by simp [inv_mul_cancel₀ ha4]
    linear_combination ha4'
  have ha2_1 : M₁.a₂ = 0 := by simp only [M₁, changeBasisMSC, hb2, hb3, hb4, ha3]; ring
  have hno₁ := cubic4_ne_zero_of_iso ⟨hL1, hL2, hR1, hR2⟩ (nonempty_iso_changeBasisMSC M hdet1) hno
  have hb1_1 : M₁.b₁ ≠ 0 := by simpa [cubic4] using hno₁ 1 0 (Or.inl one_ne_zero)
  by_cases ha1_1 : M₁.a₁ = 0
  · have hnr11 : NoRootA11 M₁.b₁ := fun t ↦ by
      simpa [M₁, cubic4, ha1_1, ha2_1, ha4_1] using hno₁ 1 t (Or.inl one_ne_zero)
    have hmat : M₁ = (CatalogChar0.a11 M₁.b₁ hb1_1 hnr11).matrix := by
      ext <;>
        simp [cat_a11, matA11_def, ha1_1, ha2_1, ha3_1, ha4_1, hb2_1, hb3_1, hb4_1]
    refine ⟨.a11 M₁.b₁ hb1_1 hnr11, ?_⟩; rw [← hmat]; exact nonempty_iso_changeBasisMSC M hdet1
  · let α := M₁.a₁; let β := M₁.b₁
    let p := 2 / α; let q := β / α ^ 2; let r := 1 / α
    have hdet2 : p * 0 - q * r ≠ 0 := by
      have heq : p * 0 - q * r = -β * (α ^ 3)⁻¹ := by simp only [p, q, r]; field_simp [ha1_1]; ring
      rw [heq]; exact mul_ne_zero (neg_ne_zero.mpr hb1_1) (inv_ne_zero (pow_ne_zero 3 ha1_1))
    let M₂ := changeBasisMSC M₁ p q r 0
    have hM₂ : M₂.a₁ = 0 ∧ M₂.a₂ = 1 ∧ M₂.a₄ = 1 := by
      refine ⟨?_, ?_, ?_⟩ <;>
      · simp only [M₂, changeBasisMSC, ha2_1, ha3_1, ha4_1, hb2_1, hb3_1, hb4_1, p, q, r, α, β]
        field_simp [ha1_1, hb1_1]; ring
    have htr₂ : trL1 M₂ = 0 ∧ trL2 M₂ = 0 ∧ trR1 M₂ = 0 ∧ trR2 M₂ = 0 :=
      isGL2Iso_trZero (isGL2Iso_changeBasisMSC M₁ hdet2) htr₁
    obtain ⟨hb3_2, hb4_2, hb2_2, ha3_2⟩ := trZero_eqs htr₂.1 htr₂.2.1 htr₂.2.2.1 htr₂.2.2.2
    have hmat : M₂ = matA10 M₂.b₁ := by
      ext <;> simp [matA10_def, hM₂.1, hM₂.2.1, ha3_2, hM₂.2.2, hb2_2, hb3_2, hb4_2]
    have hno₂ : ∀ u v : F, (u ≠ 0 ∨ v ≠ 0) → cubic4 (matA10 M₂.b₁) u v ≠ 0 := by
      rw [← hmat]; exact cubic4_ne_zero_of_iso htr₁ (nonempty_iso_changeBasisMSC M₁ hdet2) hno₁
    obtain ⟨c, hc⟩ := exists_case4_of_matA10 h2 M₂.b₁ hno₂
    have hc' : Nonempty (NonUnitalAlgEquiv F (StructConst2Alg M₂) (StructConst2Alg c.matrix)) := by
      rw [hmat]; exact hc
    exact ⟨c, iso_trans (nonempty_iso_changeBasisMSC M hdet1)
      (iso_trans (nonempty_iso_changeBasisMSC M₁ hdet2) hc')⟩

private theorem exists_case4 (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (M : StructConst2 F)
    (hMne : M ≠ 0)
    (hL1 : trL1 M = 0) (hL2 : trL2 M = 0) (hR1 : trR1 M = 0) (hR2 : trR2 M = 0) :
    ∃ c : CatalogChar0 F,
      Nonempty (NonUnitalAlgEquiv F (StructConst2Alg M) (StructConst2Alg c.matrix)) := by
  by_cases hroot : ∃ r s : F, (r ≠ 0 ∨ s ≠ 0) ∧ cubic4 M r s = 0
  · obtain ⟨r, s, hrs, hcub⟩ := hroot
    obtain ⟨p, q, hdet⟩ : ∃ p q : F, p * s - q * r ≠ 0 := by
      by_cases hs : s ≠ 0
      · exact ⟨1, 0, by simpa using hs⟩
      · push Not at hs
        have hr : r ≠ 0 := hrs.resolve_right (not_not.mpr hs)
        exact ⟨0, 1, by simpa using neg_ne_zero.mpr hr⟩
    let M₁ := changeBasisMSC M p q r s
    have hgl := isGL2Iso_changeBasisMSC M hdet
    have ha4_1 : M₁.a₄ = 0 := by
      rw [changeBasisMSC_a4_of_trZero hL1 hL2 hR1 hR2, hcub, mul_zero]
    have hM₁ne : M₁ ≠ 0 :=
      matrix_ne_zero_of_iso (StructConst2Alg.nontrivialMul_iff.mpr hMne)
        (nonempty_iso_changeBasisMSC M hdet)
    have hL' := (isGL2Iso_trL_eq_zero hgl).mpr ⟨hL1, hL2⟩
    have hR' := (isGL2Iso_trR_eq_zero hgl).mpr ⟨hR1, hR2⟩
    obtain ⟨c, hc⟩ := exists_case4_of_a4_zero h2 h3 M₁ hM₁ne ha4_1 hL'.1 hL'.2 hR'.1 hR'.2
    exact ⟨c, iso_trans (nonempty_iso_changeBasisMSC M hdet) hc⟩
  · push Not at hroot
    exact exists_case4_no_root h2 M hL1 hL2 hR1 hR2 hroot

/-! ### Uniqueness up to `EquivChar0` -/

private theorem cube_eq_zero {x : F} (h : x ^ 3 = 0) : x = 0 := by
  have h1 : x * (x * x) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h1 with hx | hxx
  · exact hx
  · rcases mul_eq_zero.mp hxx with hx | hx <;> exact hx

private def bucketIndex : CatalogChar0 F → Fin 4
  | .a1 _ _ _ _ => 0
  | .a2 _ _ _ _ | .a3 _ _ _ | .a4 _ _ | .a5 _ => 1
  | .a6 _ _ _ | .a7 _ _ | .a8 _ | .a9 => 2
  | .a10 _ _ | .a11 _ _ _ | .a12 _ | .a13 => 3

private theorem bucketIndex_tr (h3 : (3 : F) ≠ 0) (c : CatalogChar0 F) :
    (bucketIndex c = 0 ∧ trDet c.matrix = 1) ∨
    (bucketIndex c = 1 ∧ trDet c.matrix = 0 ∧ trL1 c.matrix = 1 ∧ trL2 c.matrix = 0) ∨
    (bucketIndex c = 2 ∧ trL1 c.matrix = 0 ∧ trL2 c.matrix = 0 ∧
      trR1 c.matrix = 1 ∧ trR2 c.matrix = 0) ∨
    (bucketIndex c = 3 ∧ trL1 c.matrix = 0 ∧ trL2 c.matrix = 0 ∧
      trR1 c.matrix = 0 ∧ trR2 c.matrix = 0) := by
  have h3' : (3 : F)⁻¹ * 3 = 1 := inv_mul_cancel₀ h3
  cases c with
  | a1 _ _ _ _ =>
    left; refine ⟨rfl, ?_⟩
    simp only [cat_a1, matA1_def, trDet, trL1, trL2, trR1, trR2]; ring
  | a2 _ _ _ _ | a3 _ _ _ | a4 _ _ | a5 _ =>
    right; left; refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      (simp only [cat_a2, cat_a3, cat_a4, cat_a5, matA2_def, matA3_def, matA4_def, matA5_def,
        trDet, trL1, trL2, trR1, trR2]; ring)
  | a6 _ _ _ | a7 _ _ | a8 _ =>
    right; right; left; refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [cat_a6, cat_a7, cat_a8, matA6_def, matA7_def, matA8_def,
        trL1, trL2, trR1, trR2]; ring)
  | a9 =>
    right; right; left; refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [cat_a9, matA9_def, trL1, trL2, trR1, trR2];
        first | ring1 | linear_combination h3')
  | a10 _ _ | a11 _ _ _ | a12 _ | a13 =>
    right; right; right; refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [cat_a10, cat_a11, cat_a12, cat_a13, matA10_def, matA11_def,
        matA12_def, matA13_def, trL1, trL2, trR1, trR2]; ring)
private theorem bucketIndex_invariants (h3 : (3 : F) ≠ 0) (c : CatalogChar0 F) :
    (bucketIndex c = 0 ↔ trDet c.matrix ≠ 0) ∧
    ((bucketIndex c = 2 ∨ bucketIndex c = 3) ↔ (trL1 c.matrix = 0 ∧ trL2 c.matrix = 0)) ∧
    (bucketIndex c = 3 ↔
      (trL1 c.matrix = 0 ∧ trL2 c.matrix = 0 ∧ trR1 c.matrix = 0 ∧ trR2 c.matrix = 0)) := by
  rcases bucketIndex_tr h3 c with
    ⟨hb, hd⟩ | ⟨hb, hd, hL1, _⟩ | ⟨hb, hL1, hL2, hR1, _⟩ | ⟨hb, hL1, hL2, hR1, hR2⟩
  · refine ⟨⟨fun _ ↦ by simp [hd], fun _ ↦ hb⟩,
      ⟨fun h ↦ by simp [hb] at h, fun h ↦ by simp [trDet, h.1, h.2] at hd⟩,
      ⟨fun h ↦ by simp [hb] at h, fun h ↦ by simp [trDet, h.1, h.2.1] at hd⟩⟩
  · refine ⟨⟨fun h ↦ by simp [hb] at h, fun h ↦ absurd hd h⟩,
      ⟨fun h ↦ by simp [hb] at h, fun h ↦ absurd h.1 (by simp [hL1])⟩,
      ⟨fun h ↦ by simp [hb] at h, fun h ↦ absurd h.1 (by simp [hL1])⟩⟩
  · refine ⟨⟨fun h ↦ by simp [hb] at h, fun h ↦ by simp [trDet, hL1, hL2] at h⟩,
      ⟨fun _ ↦ ⟨hL1, hL2⟩, fun _ ↦ Or.inl hb⟩,
      ⟨fun h ↦ by simp [hb] at h, fun h ↦ absurd h.2.2.1 (by simp [hR1])⟩⟩
  · refine ⟨⟨fun h ↦ by simp [hb] at h, fun h ↦ by simp [trDet, hL1, hL2] at h⟩,
      ⟨fun _ ↦ ⟨hL1, hL2⟩, fun _ ↦ Or.inr hb⟩,
      ⟨fun _ ↦ ⟨hL1, hL2, hR1, hR2⟩, fun _ ↦ hb⟩⟩
private theorem bucketIndex_eq_of_isGL2Iso (h3 : (3 : F) ≠ 0) {c₁ c₂ : CatalogChar0 F}
    {p q r s : F} (hgl : IsGL2Iso c₁.matrix c₂.matrix p q r s) :
    bucketIndex c₁ = bucketIndex c₂ := by
  obtain ⟨h0_1, h23_1, h3_1⟩ := bucketIndex_invariants h3 c₁
  obtain ⟨h0_2, h23_2, h3_2⟩ := bucketIndex_invariants h3 c₂
  have hdet := isGL2Iso_trDet hgl
  have hL := isGL2Iso_trL_eq_zero hgl
  have hR := isGL2Iso_trR_eq_zero hgl
  have eq0 : bucketIndex c₁ = 0 ↔ bucketIndex c₂ = 0 := by
    rw [h0_1, h0_2, hdet]
    exact ⟨fun h h2' ↦ h ((mul_eq_zero.mp h2').resolve_left hgl.1), fun h h1' ↦ h (by simp [h1'])⟩
  have eq23 : (bucketIndex c₁ = 2 ∨ bucketIndex c₁ = 3) ↔
      (bucketIndex c₂ = 2 ∨ bucketIndex c₂ = 3) := by
    rw [h23_1, h23_2]; exact hL.symm
  have eq3 : bucketIndex c₁ = 3 ↔ bucketIndex c₂ = 3 := by
    rw [h3_1, h3_2]
    exact ⟨fun ⟨a, b, c, d⟩ ↦
        ⟨(hL.mpr ⟨a, b⟩).1, (hL.mpr ⟨a, b⟩).2, (hR.mpr ⟨c, d⟩).1, (hR.mpr ⟨c, d⟩).2⟩,
      fun ⟨a, b, c, d⟩ ↦
        ⟨(hL.mp ⟨a, b⟩).1, (hL.mp ⟨a, b⟩).2, (hR.mp ⟨c, d⟩).1, (hR.mp ⟨c, d⟩).2⟩⟩
  have hfin : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases hfin (bucketIndex c₁) with h1 | h1 | h1 | h1 <;>
  rcases hfin (bucketIndex c₂) with h2 | h2 | h2 | h2 <;>
    simp_all
private theorem unique_bucket1 {α₁ α₂ α₄ β₁ α₁' α₂' α₄' β₁' p q r s : F}
    (hgl : IsGL2Iso (matA1 α₁ α₂ α₄ β₁) (matA1 α₁' α₂' α₄' β₁') p q r s) :
    α₁ = α₁' ∧ α₂ = α₂' ∧ α₄ = α₄' ∧ β₁ = β₁' := by
  have hL1 := isGL2Iso_trL1 hgl; have hL2 := isGL2Iso_trL2 hgl
  have hR1 := isGL2Iso_trR1 hgl; have hR2 := isGL2Iso_trR2 hgl
  simp only [matA1_def, trL1, trL2, trR1, trR2] at hL1 hL2 hR1 hR2
  have hp : p = 1 := by linear_combination -hL1
  have hr : r = 0 := by linear_combination -hL2
  have hq : q = 0 := by linear_combination -hR1
  have hs : s = 1 := by linear_combination -hR2
  rcases hgl with ⟨_, h11f, h11s, h12f, _, _, _, h22f, _⟩
  simp only [matA1_def, hp, hq, hr, hs] at h11f h11s h12f h22f
  exact ⟨by linear_combination -h11f, by linear_combination -h12f,
    by linear_combination -h22f, by linear_combination -h11s⟩
private theorem gl2_upper_of_e1 {p q r s : F}
    (hdet : p * s - q * r ≠ 0) (h1 : 1 = p * 1 + q * 0) (h2 : 0 = r * 1 + s * 0) :
    p = 1 ∧ r = 0 ∧ s ≠ 0 := by
  have hp : p = 1 := by linear_combination -h1
  have hr : r = 0 := by linear_combination -h2
  refine ⟨hp, hr, ?_⟩
  rw [hp, hr] at hdet
  simpa using hdet
private theorem upper_diag_eqs {M M' : StructConst2 F} {q s : F}
    (hs : s ≠ 0) (hgl : IsGL2Iso M M' 1 q 0 s)
    (ha2 : M.a₂ = 0) (ha3 : M.a₃ = 0) (hb4 : M.b₄ = 0) (ha2' : M'.a₂ = 0) :
    M.a₄ * q = 0 ∧ M'.a₁ = M.a₁ ∧ M'.a₄ = s ^ 2 * M.a₄ ∧
    M'.b₂ = M.b₂ ∧ M'.b₁ * s = M.b₁ + (M.b₂ + M.b₃ - M.a₁) * q := by
  rcases hgl with ⟨_, h11f, h11s, h12f, h12s, _, _, h22f, _⟩
  have ha4q : M.a₄ * q = 0 := by
    have h0 : M.a₄ * q * s = 0 := by rw [ha2', ha2, ha3] at h12f; linear_combination -h12f
    exact (mul_eq_zero.mp h0).resolve_right hs
  have ha1' : M'.a₁ = M.a₁ := by rw [ha2, ha3] at h11f; linear_combination h11f + q * ha4q
  have ha4' : M'.a₄ = s ^ 2 * M.a₄ := by linear_combination h22f
  have hb2' : M'.b₂ = M.b₂ := by
    have h0 : M'.b₂ * s = M.b₂ * s := by rw [ha2', hb4] at h12s; linear_combination h12s
    exact mul_right_cancel₀ hs h0
  have hb1' : M'.b₁ * s = M.b₁ + (M.b₂ + M.b₃ - M.a₁) * q := by
    rw [hb4] at h11s; linear_combination h11s - q * ha1'
  exact ⟨ha4q, ha1', ha4', hb2', hb1'⟩
private theorem upper_a4_contra {M M' : StructConst2 F} {q s : F} (hs : s ≠ 0)
    (hgl : IsGL2Iso M M' 1 q 0 s) (ha2 : M.a₂ = 0) (ha3 : M.a₃ = 0)
    (ha2' : M'.a₂ = 1) (ha4' : M'.a₄ = 0) : False := by
  rcases hgl with ⟨_, _, _, h12f, _, _, _, h22f, _⟩
  rw [ha2', ha2, ha3] at h12f
  rw [ha4'] at h22f
  exact hs (by linear_combination s * h12f - q * h22f)

private theorem unique_bucket2 (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) {c₁ c₂ : CatalogChar0 F}
    (hb1 : bucketIndex c₁ = 1) (hb2 : bucketIndex c₂ = 1) {p q r s : F}
    (hgl : IsGL2Iso c₁.matrix c₂.matrix p q r s) :
    EquivChar0 c₁ c₂ := by
  have hL1c : trL1 c₁.matrix = 1 ∧ trL2 c₁.matrix = 0 := by
    rcases bucketIndex_tr h3 c₁ with ⟨h, _⟩ | ⟨_, _, h1, h2'⟩ | ⟨h, _⟩ | ⟨h, _⟩
    all_goals first | exact absurd (h.symm.trans hb1) (by decide) | exact ⟨h1, h2'⟩
  have hL2c : trL1 c₂.matrix = 1 ∧ trL2 c₂.matrix = 0 := by
    rcases bucketIndex_tr h3 c₂ with ⟨h, _⟩ | ⟨_, _, h1, h2'⟩ | ⟨h, _⟩ | ⟨h, _⟩
    all_goals first | exact absurd (h.symm.trans hb2) (by decide) | exact ⟨h1, h2'⟩
  have hL1 := isGL2Iso_trL1 hgl; have hL2 := isGL2Iso_trL2 hgl
  rw [hL1c.1, hL1c.2, hL2c.1] at hL1; rw [hL1c.1, hL1c.2, hL2c.2] at hL2
  obtain ⟨rfl, rfl, hs⟩ := gl2_upper_of_e1 hgl.1 hL1 hL2
  cases c₁ <;>
    (try (simp only [bucketIndex] at hb1; exact absurd hb1 (by decide))) <;>
  cases c₂ <;>
    (try (simp only [bucketIndex] at hb2; exact absurd hb2 (by decide))) <;>
  simp only [cat_a2, cat_a3, cat_a4, cat_a5] at hgl ⊢
  · rename_i α₁ α₄ β₂ hα₄ α₁' α₄' β₂' _
    obtain ⟨ha4q, ha1', ha4', hb2', hb1'⟩ := upper_diag_eqs hs hgl rfl rfl rfl rfl
    have hq : q = 0 := (mul_eq_zero.mp ha4q).resolve_left hα₄
    have hs1 : s = 1 := by simpa [matA2_def, hq] using hb1'
    exact ⟨ha1'.symm, by simpa [matA2_def, hs1] using ha4'.symm,
      by simpa [matA2_def] using hb2'.symm⟩
  · rename_i α₁ α₄ β₂ hα₄ α₁' α₄' β₂'
    obtain ⟨ha4q, _, _, _, hb1'⟩ := upper_diag_eqs hs hgl rfl rfl rfl rfl
    have hq : q = 0 := (mul_eq_zero.mp ha4q).resolve_left hα₄
    simp [matA2_def, matA3_def, hq] at hb1'
  · rename_i α₁ α₄ β₂ hα₄ β₁' β₂'
    exact absurd (upper_a4_contra hs hgl rfl rfl rfl rfl) False.elim
  · rename_i α₁ α₄ β₂ hα₄ α₁'
    obtain ⟨_, _, ha4', _, _⟩ := upper_diag_eqs hs hgl rfl rfl rfl rfl
    simp only [matA2_def, matA5_def] at ha4'
    exact absurd ha4'.symm (mul_ne_zero (pow_ne_zero 2 hs) hα₄)
  · rename_i α₁ α₄ β₂ α₁' α₄' β₂' hα₄'
    obtain ⟨ha4q, _, ha4', _, hb1'⟩ := upper_diag_eqs hs hgl rfl rfl rfl rfl
    simp only [matA3_def, matA2_def] at ha4q ha4' hb1'
    have hα₄ : α₄ ≠ 0 := fun h ↦ hα₄' (by simp [ha4', h])
    have hq : q = 0 := (mul_eq_zero.mp ha4q).resolve_left hα₄
    rw [hq, mul_zero, add_zero] at hb1'; exact hs (by linear_combination hb1')
  · rename_i α₁ α₄ β₂ α₁' α₄' β₂'
    obtain ⟨_, ha1', ha4', hb2', _⟩ := upper_diag_eqs hs hgl rfl rfl rfl rfl
    exact ⟨ha1'.symm, by simpa [matA3_def] using hb2'.symm, s, hs, ha4'⟩
  · exact absurd (upper_a4_contra hs hgl rfl rfl rfl rfl) False.elim
  · rename_i α₁ α₄ β₂ α₁'
    obtain ⟨_, ha1', _, hb2', hb1'⟩ := upper_diag_eqs hs hgl rfl rfl rfl rfl
    simp only [matA3_def, matA5_def] at ha1' hb2' hb1'
    have h0 : β₂ + (1 - α₁) - α₁ = 0 := by linear_combination -hb2' + 2 * ha1'
    rw [h0, zero_mul, add_zero] at hb1'
    exact hs (by linear_combination hb1')
  · exact absurd (by simpa [matA4_def, matA2_def] using hgl.2.2.2.1.symm) hs
  · exact absurd (by simpa [matA4_def, matA3_def] using hgl.2.2.2.1.symm) hs
  · rename_i β₁ β₂ β₁' β₂'
    rcases hgl with ⟨_, h11f, h11s, h12f, h12s, _, _, _, _⟩
    simp only [matA4_def] at h11f h11s h12f h12s
    have hq : q = 0 := (mul_eq_zero.mp (by linear_combination -h11f : 2 * q = 0)).resolve_left h2
    have hs1 : s = 1 := by linear_combination -h12f
    rw [hq, hs1] at h11s h12s
    exact ⟨by simpa using h11s.symm, by simpa using h12s.symm⟩
  · exact absurd (by simpa [matA4_def, matA5_def] using hgl.2.2.2.1.symm) hs
  · rename_i α₁ α₁' α₄' β₂' hα₄'
    obtain ⟨_, _, ha4', _, _⟩ := upper_diag_eqs hs hgl rfl rfl rfl rfl
    simp only [matA5_def, matA2_def] at ha4'
    exact absurd ha4' (by simpa using hα₄')
  · rename_i α₁ α₁' α₄' β₂'
    obtain ⟨_, _, _, _, hb1'⟩ := upper_diag_eqs hs hgl rfl rfl rfl rfl
    simp only [matA5_def, matA3_def] at hb1'
    exact zero_ne_one (by linear_combination hb1')
  · exact absurd (upper_a4_contra hs hgl rfl rfl rfl rfl) False.elim
  · rename_i α₁ α₁'
    obtain ⟨_, ha1', _, _, _⟩ := upper_diag_eqs hs hgl rfl rfl rfl rfl
    exact ha1'.symm

private theorem unique_bucket3 (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) {c₁ c₂ : CatalogChar0 F}
    (hb1 : bucketIndex c₁ = 2) (hb2 : bucketIndex c₂ = 2) {p q r s : F}
    (hgl : IsGL2Iso c₁.matrix c₂.matrix p q r s) :
    EquivChar0 c₁ c₂ := by
  have hR1c : trR1 c₁.matrix = 1 ∧ trR2 c₁.matrix = 0 := by
    rcases bucketIndex_tr h3 c₁ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, h1, h2'⟩ | ⟨h, _⟩
    all_goals first | exact absurd (h.symm.trans hb1) (by decide) | exact ⟨h1, h2'⟩
  have hR2c : trR1 c₂.matrix = 1 ∧ trR2 c₂.matrix = 0 := by
    rcases bucketIndex_tr h3 c₂ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, h1, h2'⟩ | ⟨h, _⟩
    all_goals first | exact absurd (h.symm.trans hb2) (by decide) | exact ⟨h1, h2'⟩
  have hR1 := isGL2Iso_trR1 hgl; have hR2 := isGL2Iso_trR2 hgl
  rw [hR1c.1, hR1c.2, hR2c.1] at hR1; rw [hR1c.1, hR1c.2, hR2c.2] at hR2
  obtain ⟨rfl, rfl, hs⟩ := gl2_upper_of_e1 hgl.1 hR1 hR2
  cases c₁ <;>
    (try (simp only [bucketIndex] at hb1; exact absurd hb1 (by decide))) <;>
  cases c₂ <;>
    (try (simp only [bucketIndex] at hb2; exact absurd hb2 (by decide))) <;>
  simp only [cat_a6, cat_a7, cat_a8, cat_a9] at hgl ⊢
  · rename_i α₁ α₄ hα₄ α₁' α₄' _
    obtain ⟨ha4q, ha1', ha4', _, hb1'⟩ := upper_diag_eqs hs hgl rfl rfl rfl rfl
    have hq : q = 0 := (mul_eq_zero.mp ha4q).resolve_left hα₄
    have hs1 : s = 1 := by simpa [matA6_def, hq] using hb1'
    exact ⟨ha1'.symm, by simpa [matA6_def, hs1] using ha4'.symm⟩
  · rename_i α₁ α₄ hα₄ α₁' α₄'
    obtain ⟨ha4q, _, _, _, hb1'⟩ := upper_diag_eqs hs hgl rfl rfl rfl rfl
    have hq : q = 0 := (mul_eq_zero.mp ha4q).resolve_left hα₄
    simp [matA6_def, matA7_def, hq] at hb1'
  · exact absurd (upper_a4_contra hs hgl rfl rfl rfl rfl) False.elim
  · rename_i α₁ α₄ hα₄
    obtain ⟨_, _, ha4', _, _⟩ := upper_diag_eqs hs hgl rfl rfl rfl rfl
    simp only [matA6_def, matA9_def] at ha4'
    exact absurd ha4'.symm (mul_ne_zero (pow_ne_zero 2 hs) hα₄)
  · rename_i α₁ α₄ α₁' α₄' hα₄'
    obtain ⟨ha4q, _, ha4', _, hb1'⟩ := upper_diag_eqs hs hgl rfl rfl rfl rfl
    simp only [matA7_def, matA6_def] at ha4q ha4' hb1'
    have hα₄ : α₄ ≠ 0 := fun h ↦ hα₄' (by simp [ha4', h])
    have hq : q = 0 := (mul_eq_zero.mp ha4q).resolve_left hα₄
    rw [hq, mul_zero, add_zero] at hb1'; exact hs (by linear_combination hb1')
  · rename_i α₁ α₄ α₁' α₄'
    obtain ⟨_, ha1', ha4', _, _⟩ := upper_diag_eqs hs hgl rfl rfl rfl rfl
    exact ⟨ha1'.symm, s, hs, ha4'⟩
  · exact absurd (upper_a4_contra hs hgl rfl rfl rfl rfl) False.elim
  · rename_i α₁ α₄
    obtain ⟨_, ha1', _, _, hb1'⟩ := upper_diag_eqs hs hgl rfl rfl rfl rfl
    simp only [matA7_def, matA9_def] at ha1' hb1'
    have h3' : 3 * (3 : F)⁻¹ = 1 := mul_inv_cancel₀ h3
    have h0 : 1 - α₁ + -α₁ - α₁ = 0 := by linear_combination -h3' + 3 * ha1'
    rw [h0, zero_mul, add_zero] at hb1'
    exact hs (by linear_combination hb1')
  · exact absurd (by simpa [matA8_def, matA6_def] using hgl.2.2.2.1.symm) hs
  · exact absurd (by simpa [matA8_def, matA7_def] using hgl.2.2.2.1.symm) hs
  · rename_i β₁ β₁'
    rcases hgl with ⟨_, h11f, h11s, h12f, _, _, _, _, _⟩
    simp only [matA8_def] at h11f h11s h12f
    have hq : q = 0 := (mul_eq_zero.mp (by linear_combination -h11f : 2 * q = 0)).resolve_left h2
    have hs1 : s = 1 := by linear_combination -h12f
    rw [hq, hs1] at h11s
    exact (by simpa using h11s : β₁' = β₁).symm
  · exact absurd (by simpa [matA8_def, matA9_def] using hgl.2.2.2.1.symm) hs
  · rename_i α₁' α₄' hα₄'
    obtain ⟨_, _, ha4', _, _⟩ := upper_diag_eqs hs hgl rfl rfl rfl rfl
    simp only [matA9_def, matA6_def] at ha4'
    exact absurd ha4' (by simpa using hα₄')
  · rename_i α₁' α₄'
    obtain ⟨_, _, _, _, hb1'⟩ := upper_diag_eqs hs hgl rfl rfl rfl rfl
    simp only [matA9_def, matA7_def] at hb1'
    exact zero_ne_one (by linear_combination hb1')
  · exact absurd (upper_a4_contra hs hgl rfl rfl rfl rfl) False.elim
  · exact trivial

private theorem beta1_ne_zero_of_noRootA10 (h3 : (3 : F) ≠ 0) {β₁ : F}
    (hβ₁ : NoRootA10 β₁) : β₁ ≠ 0 := by
  intro h0
  have ht := hβ₁ (-(3 : F)⁻¹)
  have hf : β₁ * (-(3 : F)⁻¹) ^ 3 - 3 * -(3 : F)⁻¹ - 1 = 0 := by
    rw [h0]
    have h3' : (3 : F) * (3 : F)⁻¹ = 1 := mul_inv_cancel₀ h3
    linear_combination h3'
  exact ht (by rw [hf, zero_mul, zero_mul])

private theorem cubic4_no_root_matA10 (h3 : (3 : F) ≠ 0) {β₁ : F} (hβ₁ : NoRootA10 β₁)
    (u v : F) (huv : u ≠ 0 ∨ v ≠ 0) :
    cubic4 (matA10 β₁) u v ≠ 0 := by
  intro h0
  simp only [cubic4, matA10_def] at h0
  have h1 : β₁ * u ^ 3 - 3 * u * v ^ 2 - v ^ 3 = 0 := by linear_combination h0
  by_cases hv : v = 0
  · have hu : u ≠ 0 := huv.resolve_right (not_not.mpr hv)
    have hβ₁0 : β₁ ≠ 0 := beta1_ne_zero_of_noRootA10 h3 hβ₁
    have h2' : β₁ * u ^ 3 = 0 := by linear_combination h1 + (3 * u * v + v ^ 2) * hv
    exact pow_ne_zero 3 hu ((mul_eq_zero.mp h2').resolve_left hβ₁0)
  · apply hβ₁ (u / v)
    have h2' : (β₁ * (u / v) ^ 3 - 3 * (u / v) - 1) * v ^ 3 = 0 := by
      field_simp [hv]; linear_combination h1
    simp [(mul_eq_zero.mp h2').resolve_right (pow_ne_zero 3 hv)]

private theorem cubic4_no_root_matA11 {β₁ : F} (hβ₁ : NoRootA11 β₁)
    (u v : F) (huv : u ≠ 0 ∨ v ≠ 0) :
    cubic4 (matA11 β₁) u v ≠ 0 := by
  intro h0
  simp only [cubic4, matA11_def] at h0
  have h1 : β₁ * u ^ 3 - v ^ 3 = 0 := by linear_combination h0
  by_cases hu : u = 0
  · have hv : v ≠ 0 := huv.resolve_left (not_not.mpr hu)
    exact hv (cube_eq_zero (by linear_combination -h1 + β₁ * u ^ 2 * hu))
  · apply hβ₁ (v / u)
    have h2' : (β₁ - (v / u) ^ 3) * u ^ 3 = 0 := by
      field_simp [hu]; linear_combination h1
    exact (mul_eq_zero.mp h2').resolve_right (pow_ne_zero 3 hu)

private theorem not_iso_a10_a11 {β₁ β₁' : F} (hβ₁ : NoRootA10 β₁)
    (hiso : Nonempty (NonUnitalAlgEquiv F (StructConst2Alg (matA10 β₁))
      (StructConst2Alg (matA11 β₁')))) : False := by
  obtain ⟨p, q, r, s, hdet, _, _, h12f, h12s, _, _, _, _⟩ :=
    (StructConst2Alg.nonempty_iso_iff_exists_gl2 (matA10 β₁) (matA11 β₁')).mp hiso
  simp only [matA10_def, matA11_def] at h12f h12s
  have h0 : r * (β₁ * p ^ 2 + β₁ * p * q + q ^ 2) = 0 := by
    have h12f' : p * s + q * r + q * s = 0 := by linear_combination -h12f
    have h12s' : β₁ * p * r - q * s = 0 := by linear_combination -h12s
    linear_combination q * h12f' + (p + q) * h12s'
  by_cases hq : q = 0
  · have hs0 : s = 0 := by
      have hp0 : p ≠ 0 := fun h0' ↦ hdet (by simp [h0', hq])
      rw [hq] at h12f
      have h1 : p * s = 0 := by linear_combination -h12f
      exact (mul_eq_zero.mp h1).resolve_left hp0
    exact hdet (by simp [hq, hs0])
  · have hquad : β₁ * p ^ 2 + β₁ * p * q + q ^ 2 ≠ 0 := by
      intro hq0
      apply hβ₁ (p / q)
      have h1 : (β₁ * (p / q) ^ 2 + β₁ * (p / q) + 1) * q ^ 2 = 0 := by
        field_simp [hq]; linear_combination hq0
      simp [(mul_eq_zero.mp h1).resolve_right (pow_ne_zero 2 hq)]
    have hr0 : r = 0 := (mul_eq_zero.mp h0).resolve_right hquad
    have hs0 : s = 0 := by
      rw [hr0] at h12s
      have h1 : q * s = 0 := by linear_combination h12s
      exact (mul_eq_zero.mp h1).resolve_left hq
    exact hdet (by simp [hr0, hs0])

private theorem not_iso_of_no_root_a4_zero {M M' : StructConst2 F}
    (hM : trL1 M = 0 ∧ trL2 M = 0 ∧ trR1 M = 0 ∧ trR2 M = 0)
    (hno : ∀ u v : F, (u ≠ 0 ∨ v ≠ 0) → cubic4 M u v ≠ 0) (ha4' : M'.a₄ = 0)
    (hiso : Nonempty (NonUnitalAlgEquiv F (StructConst2Alg M) (StructConst2Alg M'))) : False :=
  cubic4_ne_zero_of_iso hM hiso hno 0 1 (Or.inr one_ne_zero) (by simp [cubic4, ha4'])

private theorem unique_bucket4 (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) {c₁ c₂ : CatalogChar0 F}
    (hb1 : bucketIndex c₁ = 3) (hb2 : bucketIndex c₂ = 3) {p q r s : F}
    (hgl : IsGL2Iso c₁.matrix c₂.matrix p q r s) :
    EquivChar0 c₁ c₂ := by
  have hiso : Nonempty (NonUnitalAlgEquiv F (StructConst2Alg c₁.matrix)
      (StructConst2Alg c₂.matrix)) :=
    (StructConst2Alg.nonempty_iso_iff_exists_gl2 c₁.matrix c₂.matrix).mpr ⟨p, q, r, s, hgl⟩
  have htr₁ : trL1 c₁.matrix = 0 ∧ trL2 c₁.matrix = 0 ∧
      trR1 c₁.matrix = 0 ∧ trR2 c₁.matrix = 0 :=
    (bucketIndex_invariants h3 c₁).2.2.mp hb1
  have htr₂ : trL1 c₂.matrix = 0 ∧ trL2 c₂.matrix = 0 ∧
      trR1 c₂.matrix = 0 ∧ trR2 c₂.matrix = 0 :=
    (bucketIndex_invariants h3 c₂).2.2.mp hb2
  rcases hgl with ⟨hdet, h11f, h11s, h12f, h12s, h21f, h21s, h22f, h22s⟩
  cases c₁ <;>
    (try (simp only [bucketIndex] at hb1; exact absurd hb1 (by decide))) <;>
  cases c₂ <;>
    (try (simp only [bucketIndex] at hb2; exact absurd hb2 (by decide))) <;>
  simp only [cat_a10, cat_a11, cat_a12, cat_a13,
    matA10_def, matA11_def, matA12_def, matA13_def]
    at htr₁ htr₂ hiso h11f h11s h12f h12s h22f h22s ⊢
  · -- a10 vs a10
    rename_i β₁ hβ₁ β₁' hβ₁'
    have eq_a1 : s * (2 * p * q + q ^ 2) - r * (β₁ * p ^ 2 - q ^ 2) = 0 := by
      linear_combination -s * h11f + r * h11s
    have eq_a2 : s * (p * s + q * r + q * s) - r * (β₁ * p * r - q * s) = p * s - q * r := by
      linear_combination -s * h12f + r * h12s
    have eq_a4 : s * (2 * r * s + s ^ 2) - r * (β₁ * r ^ 2 - s ^ 2) = p * s - q * r := by
      linear_combination -s * h22f + r * h22s
    by_cases hq : q = 0
    · left
      have hp0 : p ≠ 0 := fun h0 ↦ hdet (by simp [h0, hq])
      have hs0 : s ≠ 0 := fun h0 ↦ hdet (by simp [h0, hq])
      have hr0 : r = 0 := by
        have h0 : r * (β₁ * p ^ 2) = 0 := by rw [hq] at eq_a1; linear_combination -eq_a1
        exact (mul_eq_zero.mp h0).resolve_right
          (mul_ne_zero (beta1_ne_zero_of_noRootA10 h3 hβ₁) (pow_ne_zero 2 hp0))
      have hs1 : s = 1 := by
        have h0 : p * s * (s - 1) = 0 := by rw [hq, hr0] at eq_a2; linear_combination eq_a2
        exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero hp0 hs0))
      have hp1 : p = 1 := by rw [hq, hr0, hs1] at eq_a4; linear_combination -eq_a4
      rw [hq, hp1, hs1] at h11s; linear_combination h11s
    · right
      let a := p / q
      have hp : p = a * q := (div_mul_cancel₀ p hq).symm
      have hrel : (2 * a + 1) * s = (β₁ * a ^ 2 - 1) * r := by
        have h0 : q ^ 2 * ((2 * a + 1) * s - (β₁ * a ^ 2 - 1) * r) = 0 := by
          rw [hp] at eq_a1; linear_combination eq_a1
        exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hq))
      have h4 : (4 : F) ≠ 0 := by
        have : (4 : F) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h2 h2
      by_cases h2a1 : 2 * a + 1 = 0
      · have hr0 : r = 0 := by
          refine (mul_eq_zero.mp (by linear_combination -hrel + s * h2a1 :
            (β₁ * a ^ 2 - 1) * r = 0)).resolve_left fun hba ↦ hβ₁ a ?_
          have hD0 : β₁ * a ^ 2 + β₁ * a + 1 = 0 := by
            apply mul_left_cancel₀ h4; linear_combination 4 * β₁ * a * h2a1 - 4 * hba
          simp [hD0]
        have hs1 : s = -1 := by
          rw [hr0] at h12s
          exact eq_neg_of_add_eq_zero_left
            ((mul_eq_zero.mp (by linear_combination h12s : q * (s + 1) = 0)).resolve_left hq)
        have hq2 : q = -2 := by rw [hr0, hs1] at h22s; linear_combination h22s
        have hp1 : p = 1 := by rw [hr0, hs1] at h22f; linear_combination h22f
        have hβ₁' : β₁' = 4 - β₁ := by rw [hp1, hq2, hs1] at h11s; linear_combination -h11s
        let t := -(2 : F)⁻¹
        have h2t : 2 * t + 1 = 0 := by
          have h2' : (2 : F) * (2 : F)⁻¹ = 1 := mul_inv_cancel₀ h2
          dsimp only [t]; linear_combination -h2'
        let D := β₁ * t ^ 2 + β₁ * t + 1
        let N := β₁ ^ 2 * t ^ 3 + 6 * β₁ * t ^ 2 + 3 * β₁ * t + β₁ - 2
        have hD : D ≠ 0 := fun h ↦ hβ₁ t (by simp [D, h])
        have h4D : 4 * D = 4 - β₁ := by dsimp only [D]; linear_combination β₁ * (2 * t + 1) * h2t
        have h8N : 8 * N = -(4 - β₁) ^ 2 := by
          dsimp only [N]; linear_combination (β₁ ^ 2 * (4 * t ^ 2 - 2 * t + 1) + 24 * β₁ * t) * h2t
        have h64 : (64 : F) ≠ 0 := by
          have : (64 : F) = 4 * 4 * 4 := by norm_num
          rw [this]; exact mul_ne_zero (mul_ne_zero h4 h4) h4
        have hnum : N ^ 2 = (4 - β₁) * D ^ 3 := by
          apply mul_left_cancel₀ h64
          calc 64 * N ^ 2 = (8 * N) ^ 2 := by ring
            _ = (4 - β₁) * (4 * D) ^ 3 := by rw [h8N, h4D]; ring
            _ = 64 * ((4 - β₁) * D ^ 3) := by ring
        refine ⟨t, ?_⟩
        simp only [beta1Prime0_def]; change β₁' = N ^ 2 / D ^ 3
        rw [hβ₁', eq_div_iff (pow_ne_zero 3 hD), hnum]
      · let lam := r / (2 * a + 1)
        have hr : r = lam * (2 * a + 1) := (div_mul_cancel₀ r h2a1).symm
        have hs : s = lam * (β₁ * a ^ 2 - 1) := by
          apply mul_left_cancel₀ h2a1; linear_combination hrel + (β₁ * a ^ 2 - 1) * hr
        have hK : β₁ * a ^ 3 - 3 * a - 1 ≠ 0 := fun h ↦ hβ₁ a (by simp [h])
        have hD : β₁ * a ^ 2 + β₁ * a + 1 ≠ 0 := fun h ↦ hβ₁ a (by simp [h])
        have hdet' : p * s - q * r = q * lam * (β₁ * a ^ 3 - 3 * a - 1) := by rw [hp, hr, hs]; ring
        have hlam0 : lam ≠ 0 := fun h0 ↦ hdet (by simp [hdet', h0])
        have hlamD : lam * (β₁ * a ^ 2 + β₁ * a + 1) = 1 := by
          have h0 : q * lam * (β₁ * a ^ 3 - 3 * a - 1) *
              (lam * (β₁ * a ^ 2 + β₁ * a + 1) - 1) = 0 := by
            have hid : s * (p * s + q * r + q * s) - r * (β₁ * p * r - q * s) - (p * s - q * r) =
                q * lam * (β₁ * a ^ 3 - 3 * a - 1) *
                  (lam * (β₁ * a ^ 2 + β₁ * a + 1) - 1) := by rw [hp, hr, hs]; ring
            linear_combination eq_a2 - hid
          exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
            (mul_ne_zero (mul_ne_zero hq hlam0) hK))
        let N := β₁ ^ 2 * a ^ 3 + 6 * β₁ * a ^ 2 + 3 * β₁ * a + β₁ - 2
        let D := β₁ * a ^ 2 + β₁ * a + 1
        have hq_eq : q = lam ^ 2 * N := by
          have hid : -(lam * (β₁ * a ^ 3 - 3 * a - 1) * (q - lam ^ 2 * N)) =
              s * (2 * r * s + s ^ 2) - r * (β₁ * r ^ 2 - s ^ 2) - (p * s - q * r) := by
            rw [hp, hr, hs]; dsimp only [N]; ring
          have h0 : -(lam * (β₁ * a ^ 3 - 3 * a - 1) * (q - lam ^ 2 * N)) = 0 := by
            rw [hid, eq_a4, sub_self]
          exact sub_eq_zero.mp ((mul_eq_zero.mp (neg_eq_zero.mp h0)).resolve_left
            (mul_ne_zero hlam0 hK))
        have hr0 : r ≠ 0 := by rw [hr]; exact mul_ne_zero hlam0 h2a1
        have h11f' : β₁' * r = 2 * p * q + q ^ 2 := by linear_combination h11f
        refine ⟨a, ?_⟩
        simp only [beta1Prime0_def]; change β₁' = N ^ 2 / D ^ 3
        rw [eq_div_iff (pow_ne_zero 3 hD)]
        apply mul_left_cancel₀ hr0
        calc r * (β₁' * D ^ 3) = (β₁' * r) * D ^ 3 := by ring
          _ = lam * (2 * a + 1) * (lam * D) ^ 3 * N ^ 2 := by rw [h11f', hp, hq_eq]; ring
          _ = r * N ^ 2 := by rw [← hr, (hlamD : lam * D = 1)]; ring
  · rename_i β₁ hβ₁ _ _ _; exact absurd (not_iso_a10_a11 hβ₁ hiso) False.elim
  · rename_i β₁ hβ₁ _
    exact absurd (not_iso_of_no_root_a4_zero htr₁ (cubic4_no_root_matA10 h3 hβ₁) rfl hiso)
      False.elim
  · rename_i β₁ hβ₁
    exact absurd (not_iso_of_no_root_a4_zero htr₁ (cubic4_no_root_matA10 h3 hβ₁) rfl hiso)
      False.elim
  · rename_i _ _ _ β₁' hβ₁'; exact absurd (not_iso_a10_a11 hβ₁' (iso_symm hiso)) False.elim
  · -- a11 vs a11
    rename_i β₁ hβ₁0 _ β₁' _ _
    have hqs : q * s = 0 := by linear_combination -h12f
    have hpr : p * r = 0 :=
      (mul_eq_zero.mp (by linear_combination -h12s : β₁ * (p * r) = 0)).resolve_left hβ₁0
    rcases mul_eq_zero.mp hqs with hq0 | hs0
    · have hp0 : p ≠ 0 := fun h ↦ hdet (by simp [h, hq0])
      have hs0 : s ≠ 0 := fun h ↦ hdet (by simp [h, hq0])
      have hr0 : r = 0 := (mul_eq_zero.mp hpr).resolve_left hp0
      have hp_eq : p = s ^ 2 := by rw [hr0] at h22f; linear_combination h22f
      refine ⟨s, hs0, Or.inl ?_⟩
      apply mul_left_cancel₀ hs0; rw [hq0, hp_eq] at h11s; linear_combination h11s
    · have hq0 : q ≠ 0 := fun h ↦ hdet (by simp [h, hs0])
      have hr0 : r ≠ 0 := fun h ↦ hdet (by simp [h, hs0])
      have hp0 : p = 0 := (mul_eq_zero.mp hpr).resolve_right hr0
      have hq_eq : q = β₁ * r ^ 2 := by rw [hs0] at h22s; linear_combination h22s
      refine ⟨r * β₁, mul_ne_zero hr0 hβ₁0, Or.inr ?_⟩
      apply mul_left_cancel₀ hr0
      have hβ₁_inv : β₁ * β₁⁻¹ = 1 := mul_inv_cancel₀ hβ₁0
      rw [hp0, hq_eq] at h11f
      have hid : r * β₁' - r * ((r * β₁) ^ 3 * β₁⁻¹) =
          (β₁' * r - (β₁ * r ^ 2) ^ 2) + r ^ 4 * β₁ ^ 2 * (1 - β₁ * β₁⁻¹) := by ring
      rw [← sub_eq_zero, hid, hβ₁_inv, sub_self, mul_zero, add_zero]; linear_combination h11f
  · rename_i β₁ _ hβ₁ _
    exact absurd (not_iso_of_no_root_a4_zero htr₁ (cubic4_no_root_matA11 hβ₁) rfl hiso) False.elim
  · rename_i β₁ _ hβ₁
    exact absurd (not_iso_of_no_root_a4_zero htr₁ (cubic4_no_root_matA11 hβ₁) rfl hiso) False.elim
  · rename_i _ β₁' hβ₁'
    exact absurd (not_iso_of_no_root_a4_zero htr₂ (cubic4_no_root_matA10 h3 hβ₁') rfl
      (iso_symm hiso)) False.elim
  · rename_i _ β₁' _ hβ₁'
    exact absurd (not_iso_of_no_root_a4_zero htr₂ (cubic4_no_root_matA11 hβ₁') rfl
      (iso_symm hiso)) False.elim
  · -- a12 vs a12
    rename_i β₁ β₁'
    have hrs : r * (2 * s + 1) = 0 := by linear_combination -h22f
    rcases mul_eq_zero.mp hrs with hr0 | hs21
    · have hp0 : p ≠ 0 := fun h ↦ hdet (by simp [h, hr0])
      have hs0 : s ≠ 0 := fun h ↦ hdet (by simp [h, hr0])
      have hs1 : s = 1 := by
        rw [hr0] at h22s
        exact sub_eq_zero.mp
          ((mul_eq_zero.mp (by linear_combination h22s : s * (s - 1) = 0)).resolve_left hs0)
      have hq0 : q = 0 := by
        rw [hr0, hs1] at h12s
        exact (mul_eq_zero.mp (by linear_combination h12s : 2 * q = 0)).resolve_left h2
      refine ⟨p, hp0, ?_⟩
      rw [hq0, hs1] at h11s; linear_combination h11s
    · have hr0 : r ≠ 0 := fun hr0 ↦ by
        have hs0 : s = 0 := by
          rw [hr0] at h22s
          rcases mul_eq_zero.mp (by linear_combination h22s : s * (s - 1) = 0) with hs0 | hs1
          · exact hs0
          · have hs_eq : s = 1 := sub_eq_zero.mp hs1
            rw [hs_eq] at hs21; exact absurd (by linear_combination hs21 : (3 : F) = 0) h3
        exact hdet (by simp [hr0, hs0])
      have h4br : 4 * β₁ * r ^ 2 - 3 = 0 := by linear_combination -4 * h22s + (2 * s - 3) * hs21
      have h3p : 3 * p - 2 * q * r = 0 := by linear_combination 2 * h12f + p * hs21
      have hp0 : p ≠ 0 := fun hp0 ↦ by
        have hq0 : q = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp
          (by linear_combination -h3p + 3 * hp0 : 2 * (q * r) = 0)).resolve_left h2)).resolve_right
          hr0
        exact hdet (by simp [hp0, hq0])
      refine ⟨2 * p, mul_ne_zero h2 hp0, ?_⟩
      apply mul_right_cancel₀ (pow_ne_zero 2 hr0)
      linear_combination r * h11f - p * h3p - p ^ 2 * h4br
  · -- a12 vs a13
    exfalso
    have hrs : r * s = 0 :=
      (mul_eq_zero.mp (by linear_combination -h22f : 2 * (r * s) = 0)).resolve_left h2
    rcases mul_eq_zero.mp hrs with hr0 | hs0
    · rw [hr0] at h22s
      have hs0 : s = 0 := sq_eq_zero_iff.mp (by linear_combination h22s : s ^ 2 = 0)
      exact hdet (by simp [hr0, hs0])
    · have hqr : q * r = 0 := by linear_combination -h12f - p * hs0
      rcases mul_eq_zero.mp hqr with hq0 | hr0 <;> exact hdet (by simp [*])
  · rename_i β₁' hβ₁'
    exact absurd (not_iso_of_no_root_a4_zero htr₂ (cubic4_no_root_matA10 h3 hβ₁') rfl
      (iso_symm hiso)) False.elim
  · rename_i β₁' _ hβ₁'
    exact absurd (not_iso_of_no_root_a4_zero htr₂ (cubic4_no_root_matA11 hβ₁') rfl
      (iso_symm hiso)) False.elim
  · -- a13 vs a12
    exfalso
    have hp0 : p = 0 := by simpa using h12f
    rw [hp0] at h12s
    have hq0 : q = 0 := by simpa using h12s
    exact hdet (by simp [hp0, hq0])
  · exact trivial
private theorem unique_catalog (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (c₁ c₂ : CatalogChar0 F)
    (hiso : Nonempty (NonUnitalAlgEquiv F
      (StructConst2Alg c₁.matrix) (StructConst2Alg c₂.matrix))) :
    EquivChar0 c₁ c₂ := by
  obtain ⟨p, q, r, s, hgl⟩ :=
    (StructConst2Alg.nonempty_iso_iff_exists_gl2 c₁.matrix c₂.matrix).mp hiso
  have hb := bucketIndex_eq_of_isGL2Iso h3 hgl
  have hfin : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases hfin (bucketIndex c₁) with h0 | h1 | h2' | h3'
  · have h0' : bucketIndex c₂ = 0 := hb.symm.trans h0
    cases c₁ <;> (try (simp only [bucketIndex] at h0; exact absurd h0 (by decide)));
    cases c₂ <;> (try (simp only [bucketIndex] at h0'; exact absurd h0' (by decide)))
    simp only [cat_a1] at hgl ⊢; exact unique_bucket1 hgl
  · exact unique_bucket2 h2 h3 h1 (hb.symm.trans h1) hgl
  · exact unique_bucket3 h2 h3 h2' (hb.symm.trans h2') hgl
  · exact unique_bucket4 h2 h3 h3' (hb.symm.trans h3') hgl

end ClassificationCharNeTwoThree

/-! ### Main classification theorem (Theorem 1, $\mathrm{Char}(\mathbb{F}) \neq 2, 3$) -/

/-- Classification of all non-trivial two-dimensional algebras over a field `F` with
$\mathrm{Char}(\mathbb{F}) \neq 2, 3$ (Theorem 1 of Asrorov–Bekbaev–Rakhimov). -/
theorem classification_char_ne_two_three {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (A : Type*) [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    (hdim : Module.finrank F A = 2)
    (hnontriv : ∃ x y : A, x * y ≠ 0) :
    (∃ c : CatalogChar0 F,
      Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg c.matrix))) ∧
    (∀ c₁ c₂ : CatalogChar0 F,
      Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg c₁.matrix)) →
      Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg c₂.matrix)) →
      EquivChar0 c₁ c₂) := by
  constructor
  · obtain ⟨M, hM⟩ := StructConst2Alg.exists_iso_of_finrank_eq_two (F := F) hdim
    have hMne : M ≠ 0 := matrix_ne_zero_of_iso hnontriv hM
    by_cases hdet : trDet M ≠ 0
    · obtain ⟨c, hc⟩ := exists_case1 M hdet
      exact ⟨c, iso_trans hM hc⟩
    · push Not at hdet
      by_cases hL : trL1 M ≠ 0 ∨ trL2 M ≠ 0
      · obtain ⟨c, hc⟩ := exists_case2 h2 M hdet hL
        exact ⟨c, iso_trans hM hc⟩
      · push Not at hL
        by_cases hR : trR1 M ≠ 0 ∨ trR2 M ≠ 0
        · obtain ⟨c, hc⟩ := exists_case3 h2 h3 M hL.1 hL.2 hR
          exact ⟨c, iso_trans hM hc⟩
        · push Not at hR
          obtain ⟨c, hc⟩ := exists_case4 h2 h3 M hMne hL.1 hL.2 hR.1 hR.2
          exact ⟨c, iso_trans hM hc⟩
  · intro c₁ c₂ hc₁ hc₂
    exact unique_catalog h2 h3 c₁ c₂ (iso_trans (iso_symm hc₁) hc₂)

/-- Quotient formulation of Theorem 1: every non-trivial two-dimensional `F`-algebra `A`
($\mathrm{Char}(\mathbb{F}) \neq 2, 3$) determines a unique equivalence class in
`Quot (@EquivChar0 F _)`. -/
theorem classification_char_ne_two_three_quot {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (A : Type*) [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    (hdim : Module.finrank F A = 2)
    (hnontriv : ∃ x y : A, x * y ≠ 0) :
    ∃! cl : Quot (@EquivChar0 F _),
      Quot.liftOn cl
        (fun c ↦ Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg c.matrix)))
        (fun _ _ h ↦ propext
          ⟨fun ⟨e1⟩ ↦ let ⟨e2⟩ := h.nonempty_iso; ⟨e1.trans e2⟩,
           fun ⟨e1⟩ ↦ let ⟨e2⟩ := h.nonempty_iso; ⟨e1.trans e2.symm⟩⟩) := by
  obtain ⟨⟨c, hc⟩, huniq⟩ := classification_char_ne_two_three h2 h3 A hdim hnontriv
  refine ⟨Quot.mk _ c, hc, ?_⟩
  intro cl hcl
  induction cl using Quot.ind with
  | _ c' => exact Quot.sound (huniq c' c hcl hc)

end Papers.arxiv_2304_00491
