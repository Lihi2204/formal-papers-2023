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
# Classification of Two-Dimensional Algebras in Characteristic 3 (Theorem 3)

Formalizes the complete normal-form classification of two-dimensional non-trivial algebras over
an arbitrary field `F` of characteristic $3$ (`(3 : F) = 0`) from Theorem 3 of
Asrorov–Bekbaev–Rakhimov (`arXiv:2304.00491v3`) under standard Lean axioms:
- `classification_char_eq_three`: existence of an isomorphism to `StructConst2Alg c.matrix` for
  some `c : CatalogChar3 F` and uniqueness up to `EquivChar3`.
- `classification_char_eq_three_quot`: unique existence of an equivalence class in
  `Quot (@EquivChar3 F _)`.
-/

public section

namespace Papers.arxiv_2304_00491

open NonAssocRing

section Helpers

private theorem matA12_3_eq (F : Type*) [Field F] :
    matA12_3 F = ⟨1, 0, 0, 0, 1, -1, -1, 0⟩ := rfl
private theorem matA13_3_eq (F : Type*) [Field F] :
    matA13_3 F = ⟨0, 0, 0, 0, 1, 0, 0, 0⟩ := rfl
private theorem cat_mat_a12 (F : Type*) [Field F] :
    (CatalogChar3.a12 : CatalogChar3 F).matrix = matA12_3 F := rfl
private theorem cat_mat_a13 (F : Type*) [Field F] :
    (CatalogChar3.a13 : CatalogChar3 F).matrix = matA13_3 F := rfl

variable {F : Type*} [Field F]

private theorem matA1_3_eq (α₁ α₂ α₄ β₁ : F) :
    matA1_3 α₁ α₂ α₄ β₁ = ⟨α₁, α₂, α₂ + 1, α₄, β₁, -α₁, 1 - α₁, -α₂⟩ := rfl
private theorem matA2_3_eq (α₁ α₄ β₂ : F) :
    matA2_3 α₁ α₄ β₂ = ⟨α₁, 0, 0, α₄, 1, β₂, 1 - α₁, 0⟩ := rfl
private theorem matA3_3_eq (α₁ α₄ β₂ : F) :
    matA3_3 α₁ α₄ β₂ = ⟨α₁, 0, 0, α₄, 0, β₂, 1 - α₁, 0⟩ := rfl
private theorem matA4_3_eq (β₁ β₂ : F) :
    matA4_3 β₁ β₂ = ⟨0, 1, 1, 0, β₁, β₂, 1, -1⟩ := rfl
private theorem matA5_3_eq (α₁ : F) :
    matA5_3 α₁ = ⟨α₁, 0, 0, 0, 1, 2 * α₁ - 1, 1 - α₁, 0⟩ := rfl
private theorem matA6_3_eq (α₁ α₄ : F) :
    matA6_3 α₁ α₄ = ⟨α₁, 0, 0, α₄, 1, 1 - α₁, -α₁, 0⟩ := rfl
private theorem matA7_3_eq (α₁ α₄ : F) :
    matA7_3 α₁ α₄ = ⟨α₁, 0, 0, α₄, 0, 1 - α₁, -α₁, 0⟩ := rfl
private theorem matA8_3_eq (β₁ : F) :
    matA8_3 β₁ = ⟨0, 1, 1, 0, β₁, 1, 0, -1⟩ := rfl
private theorem matA9_3_eq (β₁ : F) :
    matA9_3 β₁ = ⟨0, 1, 1, 1, β₁, 0, 0, -1⟩ := rfl
private theorem matA10_3_eq (β₁ : F) :
    matA10_3 β₁ = ⟨0, 0, 0, 1, β₁, 0, 0, 0⟩ := rfl
private theorem matA11_3_eq (β₁ : F) :
    matA11_3 β₁ = ⟨0, 1, 1, 0, β₁, 0, 0, -1⟩ := rfl
private theorem cat_mat_a1 (α₁ α₂ α₄ β₁ : F) :
    (CatalogChar3.a1 α₁ α₂ α₄ β₁).matrix = matA1_3 α₁ α₂ α₄ β₁ := rfl
private theorem cat_mat_a2 (α₁ α₄ β₂ : F) (h : α₄ ≠ 0) :
    (CatalogChar3.a2 α₁ α₄ β₂ h).matrix = matA2_3 α₁ α₄ β₂ := rfl
private theorem cat_mat_a3 (α₁ α₄ β₂ : F) :
    (CatalogChar3.a3 α₁ α₄ β₂).matrix = matA3_3 α₁ α₄ β₂ := rfl
private theorem cat_mat_a4 (β₁ β₂ : F) :
    (CatalogChar3.a4 β₁ β₂).matrix = matA4_3 β₁ β₂ := rfl
private theorem cat_mat_a5 (α₁ : F) :
    (CatalogChar3.a5 α₁).matrix = matA5_3 α₁ := rfl
private theorem cat_mat_a6 (α₁ α₄ : F) (h : α₄ ≠ 0) :
    (CatalogChar3.a6 α₁ α₄ h).matrix = matA6_3 α₁ α₄ := rfl
private theorem cat_mat_a7 (α₁ α₄ : F) :
    (CatalogChar3.a7 α₁ α₄).matrix = matA7_3 α₁ α₄ := rfl
private theorem cat_mat_a8 (β₁ : F) :
    (CatalogChar3.a8 β₁).matrix = matA8_3 β₁ := rfl
private theorem cat_mat_a9 (β₁ : F) (h : NoRootA9_3 β₁) :
    (CatalogChar3.a9 β₁ h).matrix = matA9_3 β₁ := rfl
private theorem cat_mat_a10 (β₁ : F) (h0 : β₁ ≠ 0) (h : NoRootA10_3 β₁) :
    (CatalogChar3.a10 β₁ h0 h).matrix = matA10_3 β₁ := rfl
private theorem cat_mat_a11 (β₁ : F) :
    (CatalogChar3.a11 β₁).matrix = matA11_3 β₁ := rfl
private theorem beta1Prime3_eq (β₁ t : F) :
    beta1Prime3 β₁ t = (β₁ ^ 2 * t ^ 3 + β₁ - 2) ^ 2 / (β₁ * t ^ 2 + β₁ * t + 1) ^ 3 := rfl

/-! ### 1. $\mathrm{GL}_2(F)$ action, trace linear forms, and cubic form in characteristic 3 -/

/-- Explicit action of an invertible change of basis $e_1' = (p, q), e_2' = (r, s)$ on a
$2 \times 4$ structure constant matrix `M`. -/
private def gl2Act (p q r s : F) (M : StructConst2 F) : StructConst2 F :=
  let d := (p * s - q * r)⁻¹
  let u11 := M.a₁ * p * p + (M.a₂ + M.a₃) * p * q + M.a₄ * q * q
  let v11 := M.b₁ * p * p + (M.b₂ + M.b₃) * p * q + M.b₄ * q * q
  let u12 := M.a₁ * p * r + M.a₂ * p * s + M.a₃ * q * r + M.a₄ * q * s
  let v12 := M.b₁ * p * r + M.b₂ * p * s + M.b₃ * q * r + M.b₄ * q * s
  let u21 := M.a₁ * r * p + M.a₂ * r * q + M.a₃ * s * p + M.a₄ * s * q
  let v21 := M.b₁ * r * p + M.b₂ * r * q + M.b₃ * s * p + M.b₄ * s * q
  let u22 := M.a₁ * r * r + (M.a₂ + M.a₃) * r * s + M.a₄ * s * s
  let v22 := M.b₁ * r * r + (M.b₂ + M.b₃) * r * s + M.b₄ * s * s
  { a₁ := d * (s * u11 - r * v11)
    a₂ := d * (s * u12 - r * v12)
    a₃ := d * (s * u21 - r * v21)
    a₄ := d * (s * u22 - r * v22)
    b₁ := d * (-q * u11 + p * v11)
    b₂ := d * (-q * u12 + p * v12)
    b₃ := d * (-q * u21 + p * v21)
    b₄ := d * (-q * u22 + p * v22) }

private theorem nonempty_iso_gl2Act (M : StructConst2 F) (p q r s : F)
    (hdet : p * s - q * r ≠ 0) :
    Nonempty (NonUnitalAlgEquiv F (StructConst2Alg M)
      (StructConst2Alg (gl2Act p q r s M))) := by
  rw [StructConst2Alg.nonempty_iso_iff_exists_gl2]
  refine ⟨p, q, r, s, hdet, ?_⟩
  simp only [gl2Act]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> · field_simp [hdet]; ring

private theorem eq_gl2Act_of_gl2_eqs {M M' : StructConst2 F} {p q r s : F}
    (hdet : p * s - q * r ≠ 0)
    (h11f : M'.a₁ * p + M'.b₁ * r = M.a₁ * p * p + (M.a₂ + M.a₃) * p * q + M.a₄ * q * q)
    (h11s : M'.a₁ * q + M'.b₁ * s = M.b₁ * p * p + (M.b₂ + M.b₃) * p * q + M.b₄ * q * q)
    (h12f : M'.a₂ * p + M'.b₂ * r = M.a₁ * p * r + M.a₂ * p * s + M.a₃ * q * r + M.a₄ * q * s)
    (h12s : M'.a₂ * q + M'.b₂ * s = M.b₁ * p * r + M.b₂ * p * s + M.b₃ * q * r + M.b₄ * q * s)
    (h21f : M'.a₃ * p + M'.b₃ * r = M.a₁ * r * p + M.a₂ * r * q + M.a₃ * s * p + M.a₄ * s * q)
    (h21s : M'.a₃ * q + M'.b₃ * s = M.b₁ * r * p + M.b₂ * r * q + M.b₃ * s * p + M.b₄ * s * q)
    (h22f : M'.a₄ * p + M'.b₄ * r = M.a₁ * r * r + (M.a₂ + M.a₃) * r * s + M.a₄ * s * s)
    (h22s : M'.a₄ * q + M'.b₄ * s = M.b₁ * r * r + (M.b₂ + M.b₃) * r * s + M.b₄ * s * s) :
    M' = gl2Act p q r s M := by
  ext <;> simp only [gl2Act] <;> field_simp [hdet]
  · linear_combination s * h11f - r * h11s
  · linear_combination s * h12f - r * h12s
  · linear_combination s * h21f - r * h21s
  · linear_combination s * h22f - r * h22s
  · linear_combination -q * h11f + p * h11s
  · linear_combination -q * h12f + p * h12s
  · linear_combination -q * h21f + p * h21s
  · linear_combination -q * h22f + p * h22s

private theorem iso_trans {M₁ M₂ M₃ : StructConst2 F}
    (h1 : Nonempty (NonUnitalAlgEquiv F (StructConst2Alg M₁) (StructConst2Alg M₂)))
    (h2 : Nonempty (NonUnitalAlgEquiv F (StructConst2Alg M₂) (StructConst2Alg M₃))) :
    Nonempty (NonUnitalAlgEquiv F (StructConst2Alg M₁) (StructConst2Alg M₃)) :=
  let ⟨e1⟩ := h1; let ⟨e2⟩ := h2; ⟨e1.trans e2⟩

private theorem iso_of_eq {M₁ M₂ : StructConst2 F} (h : M₁ = M₂) :
    Nonempty (NonUnitalAlgEquiv F (StructConst2Alg M₁) (StructConst2Alg M₂)) :=
  h ▸ ⟨NonUnitalAlgEquiv.refl F _⟩

private theorem gl2Act_ne_zero {M : StructConst2 F} (hM : M ≠ 0) {p q r s : F}
    (hdet : p * s - q * r ≠ 0) : gl2Act p q r s M ≠ 0 := by
  rw [← StructConst2Alg.nontrivialMul_iff] at hM ⊢
  obtain ⟨x, y, hxy⟩ := hM
  obtain ⟨e⟩ := nonempty_iso_gl2Act M p q r s hdet
  refine ⟨e x, e y, fun h0 ↦
    hxy (e.injective ((map_mul e x y).trans (h0.trans (map_zero e).symm)))⟩

private def tL1 (M : StructConst2 F) : F := M.a₁ + M.b₃
private def tL2 (M : StructConst2 F) : F := M.a₂ + M.b₄
private def tR1 (M : StructConst2 F) : F := M.a₁ + M.b₂
private def tR2 (M : StructConst2 F) : F := M.a₃ + M.b₄

private theorem tL1_gl2Act (M : StructConst2 F) (p q r s : F) (hdet : p * s - q * r ≠ 0) :
    tL1 (gl2Act p q r s M) = p * tL1 M + q * tL2 M := by
  simp only [gl2Act, tL1, tL2]; field_simp [hdet]; ring

private theorem tL2_gl2Act (M : StructConst2 F) (p q r s : F) (hdet : p * s - q * r ≠ 0) :
    tL2 (gl2Act p q r s M) = r * tL1 M + s * tL2 M := by
  simp only [gl2Act, tL1, tL2]; field_simp [hdet]; ring

private theorem tR1_gl2Act (M : StructConst2 F) (p q r s : F) (hdet : p * s - q * r ≠ 0) :
    tR1 (gl2Act p q r s M) = p * tR1 M + q * tR2 M := by
  simp only [gl2Act, tR1, tR2]; field_simp [hdet]; ring

private theorem tR2_gl2Act (M : StructConst2 F) (p q r s : F) (hdet : p * s - q * r ≠ 0) :
    tR2 (gl2Act p q r s M) = r * tR1 M + s * tR2 M := by
  simp only [gl2Act, tR1, tR2]; field_simp [hdet]; ring

private theorem traceDet_gl2Act (M : StructConst2 F) (p q r s : F) (hdet : p * s - q * r ≠ 0) :
    tL1 (gl2Act p q r s M) * tR2 (gl2Act p q r s M) -
      tL2 (gl2Act p q r s M) * tR1 (gl2Act p q r s M) =
    (p * s - q * r) * (tL1 M * tR2 M - tL2 M * tR1 M) := by
  rw [tL1_gl2Act _ _ _ _ _ hdet, tL2_gl2Act _ _ _ _ _ hdet,
    tR1_gl2Act _ _ _ _ _ hdet, tR2_gl2Act _ _ _ _ _ hdet]; ring

private theorem tL_eq_zero_iff_gl2Act (M : StructConst2 F) (p q r s : F)
    (hdet : p * s - q * r ≠ 0) :
    (tL1 (gl2Act p q r s M) = 0 ∧ tL2 (gl2Act p q r s M) = 0) ↔
      (tL1 M = 0 ∧ tL2 M = 0) := by
  rw [tL1_gl2Act _ _ _ _ _ hdet, tL2_gl2Act _ _ _ _ _ hdet]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ by simp [h1, h2]⟩
  · exact (mul_eq_zero.mp (by linear_combination s * h1 - q * h2 :
      (p * s - q * r) * tL1 M = 0)).resolve_left hdet
  · exact (mul_eq_zero.mp (by linear_combination -r * h1 + p * h2 :
      (p * s - q * r) * tL2 M = 0)).resolve_left hdet

private theorem tR_eq_zero_iff_gl2Act (M : StructConst2 F) (p q r s : F)
    (hdet : p * s - q * r ≠ 0) :
    (tR1 (gl2Act p q r s M) = 0 ∧ tR2 (gl2Act p q r s M) = 0) ↔
      (tR1 M = 0 ∧ tR2 M = 0) := by
  rw [tR1_gl2Act _ _ _ _ _ hdet, tR2_gl2Act _ _ _ _ _ hdet]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ by simp [h1, h2]⟩
  · exact (mul_eq_zero.mp (by linear_combination s * h1 - q * h2 :
      (p * s - q * r) * tR1 M = 0)).resolve_left hdet
  · exact (mul_eq_zero.mp (by linear_combination -r * h1 + p * h2 :
      (p * s - q * r) * tR2 M = 0)).resolve_left hdet

private def IsTraceFree (M : StructConst2 F) : Prop :=
  tL1 M = 0 ∧ tL2 M = 0 ∧ tR1 M = 0 ∧ tR2 M = 0

private theorem isTraceFree_gl2Act_iff (M : StructConst2 F) (p q r s : F)
    (hdet : p * s - q * r ≠ 0) :
    IsTraceFree (gl2Act p q r s M) ↔ IsTraceFree M := by
  dsimp only [IsTraceFree]
  rw [← and_assoc, tR_eq_zero_iff_gl2Act _ _ _ _ _ hdet,
    ← and_assoc, and_congr_left (fun _ ↦ tL_eq_zero_iff_gl2Act _ _ _ _ _ hdet)]
  simp [and_assoc]

private theorem gl2Act_b₁_of_isTraceFree (h3 : (3 : F) = 0) {M : StructConst2 F}
    (htf : IsTraceFree M) (p q r s : F) (hdet : p * s - q * r ≠ 0) :
    (gl2Act p q r s M).b₁ = (p * s - q * r)⁻¹ * (M.b₁ * p ^ 3 - M.a₄ * q ^ 3) := by
  rcases htf with ⟨hL1, hL2, hR1, hR2⟩
  simp only [tL1, tL2, tR1, tR2] at hL1 hL2 hR1 hR2
  have hb3 : M.b₃ = -M.a₁ := by linear_combination hL1
  have hb2 : M.b₂ = -M.a₁ := by linear_combination hR1
  have hb4 : M.b₄ = -M.a₂ := by linear_combination hL2
  have ha3 : M.a₃ = M.a₂ := by linear_combination hR2 - hL2
  dsimp only [gl2Act]
  rw [hb3, hb2, hb4, ha3]
  field_simp [hdet]
  linear_combination -(M.a₁ * p ^ 2 * q + M.a₂ * p * q ^ 2) * h3

private theorem gl2Act_a₄_of_isTraceFree (h3 : (3 : F) = 0) {M : StructConst2 F}
    (htf : IsTraceFree M) (p q r s : F) (hdet : p * s - q * r ≠ 0) :
    (gl2Act p q r s M).a₄ = (p * s - q * r)⁻¹ * (M.a₄ * s ^ 3 - M.b₁ * r ^ 3) := by
  rcases htf with ⟨hL1, hL2, hR1, hR2⟩
  simp only [tL1, tL2, tR1, tR2] at hL1 hL2 hR1 hR2
  have hb3 : M.b₃ = -M.a₁ := by linear_combination hL1
  have hb2 : M.b₂ = -M.a₁ := by linear_combination hR1
  have hb4 : M.b₄ = -M.a₂ := by linear_combination hL2
  have ha3 : M.a₃ = M.a₂ := by linear_combination hR2 - hL2
  dsimp only [gl2Act]
  rw [hb3, hb2, hb4, ha3]
  field_simp [hdet]
  linear_combination (M.a₁ * r ^ 2 * s + M.a₂ * r * s ^ 2) * h3

private theorem noCubicRoot_iff_gl2Act (h3 : (3 : F) = 0) {M : StructConst2 F}
    (htf : IsTraceFree M) (p q r s : F) (hdet : p * s - q * r ≠ 0) :
    (∀ x y : F, (x ≠ 0 ∨ y ≠ 0) → M.b₁ * x ^ 3 - M.a₄ * y ^ 3 ≠ 0) ↔
      (∀ x y : F, (x ≠ 0 ∨ y ≠ 0) →
        (gl2Act p q r s M).b₁ * x ^ 3 - (gl2Act p q r s M).a₄ * y ^ 3 ≠ 0) := by
  have hb1' := gl2Act_b₁_of_isTraceFree h3 htf p q r s hdet
  have ha4' := gl2Act_a₄_of_isTraceFree h3 htf p q r s hdet
  have hform : ∀ x y : F,
      (gl2Act p q r s M).b₁ * x ^ 3 - (gl2Act p q r s M).a₄ * y ^ 3 =
        (p * s - q * r)⁻¹ * (M.b₁ * (p * x + r * y) ^ 3 - M.a₄ * (q * x + s * y) ^ 3) := by
    intro x y
    rw [hb1', ha4']
    linear_combination (p * s - q * r)⁻¹ *
      (M.a₄ * (q ^ 2 * s * x ^ 2 * y + q * s ^ 2 * x * y ^ 2) -
        M.b₁ * (p ^ 2 * r * x ^ 2 * y + p * r ^ 2 * x * y ^ 2)) * h3
  constructor
  · intro h x y hxy
    rw [hform]
    apply mul_ne_zero (inv_ne_zero hdet)
    apply h
    by_contra! hall
    rcases hall with ⟨h1, h2⟩
    rcases hxy with hx | hy
    · have h0 : (p * s - q * r) * x = 0 := by linear_combination s * h1 - r * h2
      exact hx ((mul_eq_zero.mp h0).resolve_left hdet)
    · have h0 : (p * s - q * r) * y = 0 := by linear_combination -q * h1 + p * h2
      exact hy ((mul_eq_zero.mp h0).resolve_left hdet)
  · intro h u v huv
    set x := (p * s - q * r)⁻¹ * (s * u - r * v)
    set y := (p * s - q * r)⁻¹ * (-q * u + p * v)
    have hpx : p * x + r * y = u := by
      dsimp only [x, y]; field_simp [hdet]; ring
    have hqy : q * x + s * y = v := by
      dsimp only [x, y]; field_simp [hdet]; ring
    have hxy : x ≠ 0 ∨ y ≠ 0 := by
      by_contra! hall
      rcases hall with ⟨hx0, hy0⟩
      simp only [hx0, hy0, mul_zero, add_zero] at hpx hqy
      rcases huv with hu | hv
      · exact hu hpx.symm
      · exact hv hqy.symm
    have h0 := h x y hxy
    rw [hform, hpx, hqy] at h0
    exact right_ne_zero_of_mul h0

private theorem two_ne_zero_of_three_eq_zero (h3 : (3 : F) = 0) : (2 : F) ≠ 0 := by
  intro h2
  exact one_ne_zero (by linear_combination h3 - h2 : (1 : F) = 0)

/-! ### 2. Existence reductions across the four trace regimes -/

private theorem exists_regime1 {M : StructConst2 F}
    (hdet : tL1 M * tR2 M - tL2 M * tR1 M ≠ 0) :
    ∃ c : CatalogChar3 F,
      Nonempty (NonUnitalAlgEquiv F (StructConst2Alg M) (StructConst2Alg c.matrix)) := by
  set d := (tL1 M * tR2 M - tL2 M * tR1 M)⁻¹
  set p := d * tR2 M
  set q := -d * tR1 M
  set r := -d * tL2 M
  set s := d * tL1 M
  have hps : p * s - q * r ≠ 0 := by
    have hval : p * s - q * r = d := by
      dsimp only [p, q, r, s, d]
      field_simp [hdet]
    rw [hval]
    exact inv_ne_zero hdet
  set M' := gl2Act p q r s M
  have htL1 : tL1 M' = 1 := by
    rw [tL1_gl2Act _ _ _ _ _ hps]
    dsimp only [p, q, d]; field_simp [hdet]; ring
  have htL2 : tL2 M' = 0 := by
    rw [tL2_gl2Act _ _ _ _ _ hps]
    dsimp only [r, s, d]; field_simp [hdet]; ring
  have htR1 : tR1 M' = 0 := by
    rw [tR1_gl2Act _ _ _ _ _ hps]
    dsimp only [p, q, d]; field_simp [hdet]; ring
  have htR2 : tR2 M' = 1 := by
    rw [tR2_gl2Act _ _ _ _ _ hps]
    dsimp only [r, s, d]; field_simp [hdet]; ring
  have hM' : M' = matA1_3 M'.a₁ M'.a₂ M'.a₄ M'.b₁ := by
    simp only [tL1, tL2, tR1, tR2] at htL1 htL2 htR1 htR2
    rw [matA1_3_eq]; ext <;> try rfl
    · linear_combination htR2 - htL2
    · linear_combination htR1
    · linear_combination htL1
    · linear_combination htL2
  refine ⟨.a1 M'.a₁ M'.a₂ M'.a₄ M'.b₁,
    iso_trans (nonempty_iso_gl2Act M p q r s hps) (iso_of_eq hM')⟩

private theorem normalize_tL_unit {M : StructConst2 F} (hL : tL1 M ≠ 0 ∨ tL2 M ≠ 0) :
    ∃ M' : StructConst2 F,
      Nonempty (NonUnitalAlgEquiv F (StructConst2Alg M) (StructConst2Alg M')) ∧
      tL1 M' = 1 ∧ tL2 M' = 0 := by
  by_cases h1 : tL1 M ≠ 0
  · refine ⟨gl2Act (tL1 M)⁻¹ 0 (-tL2 M) (tL1 M) M,
      nonempty_iso_gl2Act M _ _ _ _ (by simp [h1]), ?_, ?_⟩
    · rw [tL1_gl2Act _ _ _ _ _ (by simp [h1])]; field_simp [h1]; ring
    · rw [tL2_gl2Act _ _ _ _ _ (by simp [h1])]; ring
  · push Not at h1
    have h2 : tL2 M ≠ 0 := hL.resolve_left (not_not.mpr h1)
    refine ⟨gl2Act 0 (tL2 M)⁻¹ 1 0 M,
      nonempty_iso_gl2Act M _ _ _ _ (by simp [h2]), ?_, ?_⟩
    · rw [tL1_gl2Act _ _ _ _ _ (by simp [h2])]; field_simp [h2]; ring
    · rw [tL2_gl2Act _ _ _ _ _ (by simp [h2])]; simp [h1]

private theorem exists_regime2 (h3 : (3 : F) = 0) {M : StructConst2 F}
    (hL : tL1 M ≠ 0 ∨ tL2 M ≠ 0) (hdet0 : tL1 M * tR2 M - tL2 M * tR1 M = 0) :
    ∃ c : CatalogChar3 F,
      Nonempty (NonUnitalAlgEquiv F (StructConst2Alg M) (StructConst2Alg c.matrix)) := by
  obtain ⟨M₁, hiso1, htL1, htL2⟩ := normalize_tL_unit hL
  have htR2 : tR2 M₁ = 0 := by
    rcases hiso1 with ⟨e⟩
    obtain ⟨p, q, r, s, hps, _, _, _, _, _, _, _, _⟩ :=
      (StructConst2Alg.nonempty_iso_iff_exists_gl2 M M₁).mp ⟨e⟩
    have hM₁ : M₁ = gl2Act p q r s M := eq_gl2Act_of_gl2_eqs hps ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
    have h0 := traceDet_gl2Act M p q r s hps
    rw [← hM₁, htL1, htL2, hdet0] at h0
    linear_combination h0
  have hb3_1 : M₁.b₃ = 1 - M₁.a₁ := by simp only [tL1] at htL1; linear_combination htL1
  have hb4_1 : M₁.b₄ = -M₁.a₂ := by simp only [tL2] at htL2; linear_combination htL2
  have ha3_1 : M₁.a₃ = M₁.a₂ := by simp only [tL2, tR2] at htL2 htR2; linear_combination htR2 - htL2
  by_cases ha4 : M₁.a₄ ≠ 0
  · set c := -M₁.a₂ * M₁.a₄⁻¹
    set M₂ := gl2Act 1 c 0 1 M₁
    have hiso2 := iso_trans hiso1 (nonempty_iso_gl2Act M₁ 1 c 0 1 (by simp))
    have hM₂ : M₂ = ⟨M₂.a₁, 0, 0, M₁.a₄, M₂.b₁, M₂.b₂, 1 - M₂.a₁, 0⟩ := by
      ext <;> dsimp only [M₂, gl2Act, c] <;> rw [hb3_1, hb4_1, ha3_1] <;> field_simp [ha4] <;> ring
    by_cases hb1 : M₂.b₁ = 0
    · have hM₂_eq : M₂ = matA3_3 M₂.a₁ M₁.a₄ M₂.b₂ := by
        rw [hM₂, matA3_3_eq]; ext <;> simp [hb1]
      exact ⟨.a3 M₂.a₁ M₁.a₄ M₂.b₂, iso_trans hiso2 (iso_of_eq hM₂_eq)⟩
    · set M₃ := gl2Act 1 0 0 M₂.b₁ M₂
      have hiso3 := iso_trans hiso2 (nonempty_iso_gl2Act M₂ 1 0 0 M₂.b₁ (by simpa using hb1))
      have ha2_2 : M₂.a₂ = 0 := by rw [hM₂]
      have ha3_2 : M₂.a₃ = 0 := by rw [hM₂]
      have ha4_2 : M₂.a₄ = M₁.a₄ := by rw [hM₂]
      have hb3_2 : M₂.b₃ = 1 - M₂.a₁ := by rw [hM₂]
      have hb4_2 : M₂.b₄ = 0 := by rw [hM₂]
      have hM₃ : M₃ = matA2_3 M₂.a₁ (M₁.a₄ * M₂.b₁ ^ 2) M₂.b₂ := by
        rw [matA2_3_eq]; ext <;> dsimp only [M₃, gl2Act] <;>
          rw [ha2_2, ha3_2, ha4_2, hb3_2, hb4_2] <;> field_simp [hb1] <;> ring
      exact ⟨.a2 M₂.a₁ (M₁.a₄ * M₂.b₁ ^ 2) M₂.b₂ (mul_ne_zero ha4 (pow_ne_zero 2 hb1)),
        iso_trans hiso3 (iso_of_eq hM₃)⟩
  · push Not at ha4
    by_cases ha2 : M₁.a₂ ≠ 0
    · set M₂ := gl2Act 1 0 0 M₁.a₂⁻¹ M₁
      have hiso2 := iso_trans hiso1
        (nonempty_iso_gl2Act M₁ 1 0 0 M₁.a₂⁻¹ (by simp [ha2]))
      have ha1_2 : M₂.a₁ = M₁.a₁ := by dsimp only [M₂, gl2Act]; field_simp [ha2]; ring
      have ha2_2 : M₂.a₂ = 1 := by dsimp only [M₂, gl2Act]; field_simp [ha2]; ring
      have ha3_2 : M₂.a₃ = 1 := by dsimp only [M₂, gl2Act]; rw [ha3_1]; field_simp [ha2]; ring
      have ha4_2 : M₂.a₄ = 0 := by dsimp only [M₂, gl2Act]; rw [ha4]; ring
      have hb3_2 : M₂.b₃ = 1 - M₁.a₁ := by
        dsimp only [M₂, gl2Act]; rw [hb3_1]; field_simp [ha2]; ring
      have hb4_2 : M₂.b₄ = -1 := by
        dsimp only [M₂, gl2Act]; rw [hb4_1]; field_simp [ha2]; ring
      set M₃ := gl2Act 1 M₁.a₁ 0 1 M₂
      have hiso3 := iso_trans hiso2 (nonempty_iso_gl2Act M₂ 1 M₁.a₁ 0 1 (by simp))
      have hM₃ : M₃ = matA4_3 M₃.b₁ M₃.b₂ := by
        rw [matA4_3_eq]; ext <;> dsimp only [M₃, gl2Act] <;>
          rw [ha1_2, ha2_2, ha3_2, ha4_2, hb3_2, hb4_2]
        · linear_combination M₁.a₁ * h3
        · ring
        · ring
        · ring
        · linear_combination -M₁.a₁ * h3
        · ring
      exact ⟨.a4 M₃.b₁ M₃.b₂, iso_trans hiso3 (iso_of_eq hM₃)⟩
    · push Not at ha2
      by_cases hmu : M₁.b₂ + 1 - 2 * M₁.a₁ ≠ 0
      · set c := -M₁.b₁ * (M₁.b₂ + 1 - 2 * M₁.a₁)⁻¹
        set M₂ := gl2Act 1 c 0 1 M₁
        have hiso2 := iso_trans hiso1 (nonempty_iso_gl2Act M₁ 1 c 0 1 (by simp))
        have hM₂ : M₂ = matA3_3 M₁.a₁ 0 M₁.b₂ := by
          rw [matA3_3_eq]; ext <;> dsimp only [M₂, gl2Act, c] <;>
            rw [ha3_1, hb3_1, hb4_1, ha2, ha4] <;> field_simp [hmu] <;> ring
        exact ⟨.a3 M₁.a₁ 0 M₁.b₂, iso_trans hiso2 (iso_of_eq hM₂)⟩
      · push Not at hmu
        have hb2_1 : M₁.b₂ = 2 * M₁.a₁ - 1 := by linear_combination hmu
        by_cases hb1 : M₁.b₁ = 0
        · have hM₁_eq : M₁ = matA3_3 M₁.a₁ 0 (2 * M₁.a₁ - 1) := by
            rw [matA3_3_eq]; ext <;>
              simp [ha2, ha3_1, ha4, hb1, hb2_1, hb3_1, hb4_1]
          exact ⟨.a3 M₁.a₁ 0 (2 * M₁.a₁ - 1), iso_trans hiso1 (iso_of_eq hM₁_eq)⟩
        · set M₂ := gl2Act 1 0 0 M₁.b₁ M₁
          have hiso2 := iso_trans hiso1 (nonempty_iso_gl2Act M₁ 1 0 0 M₁.b₁ (by simpa using hb1))
          have hM₂ : M₂ = matA5_3 M₁.a₁ := by
            rw [matA5_3_eq]; ext <;> dsimp only [M₂, gl2Act] <;>
              rw [ha3_1, hb2_1, hb3_1, hb4_1, ha2, ha4] <;> field_simp [hb1] <;> ring
          exact ⟨.a5 M₁.a₁, iso_trans hiso2 (iso_of_eq hM₂)⟩

private theorem normalize_tR_unit {M : StructConst2 F} (hR : tR1 M ≠ 0 ∨ tR2 M ≠ 0) :
    ∃ M' : StructConst2 F,
      Nonempty (NonUnitalAlgEquiv F (StructConst2Alg M) (StructConst2Alg M')) ∧
      tR1 M' = 1 ∧ tR2 M' = 0 := by
  by_cases h1 : tR1 M ≠ 0
  · refine ⟨gl2Act (tR1 M)⁻¹ 0 (-tR2 M) (tR1 M) M,
      nonempty_iso_gl2Act M _ _ _ _ (by simp [h1]), ?_, ?_⟩
    · rw [tR1_gl2Act _ _ _ _ _ (by simp [h1])]; field_simp [h1]; ring
    · rw [tR2_gl2Act _ _ _ _ _ (by simp [h1])]; ring
  · push Not at h1
    have h2 : tR2 M ≠ 0 := hR.resolve_left (not_not.mpr h1)
    refine ⟨gl2Act 0 (tR2 M)⁻¹ 1 0 M,
      nonempty_iso_gl2Act M _ _ _ _ (by simp [h2]), ?_, ?_⟩
    · rw [tR1_gl2Act _ _ _ _ _ (by simp [h2])]; field_simp [h2]; ring
    · rw [tR2_gl2Act _ _ _ _ _ (by simp [h2])]; simp [h1]

private theorem exists_regime3 (h3 : (3 : F) = 0) {M : StructConst2 F}
    (htL1 : tL1 M = 0) (htL2 : tL2 M = 0) (hR : tR1 M ≠ 0 ∨ tR2 M ≠ 0) :
    ∃ c : CatalogChar3 F,
      Nonempty (NonUnitalAlgEquiv F (StructConst2Alg M) (StructConst2Alg c.matrix)) := by
  obtain ⟨M₁, hiso1, htR1, htR2⟩ := normalize_tR_unit hR
  have htL_M₁ : tL1 M₁ = 0 ∧ tL2 M₁ = 0 := by
    rcases hiso1 with ⟨e⟩
    obtain ⟨p, q, r, s, hps, _, _, _, _, _, _, _, _⟩ :=
      (StructConst2Alg.nonempty_iso_iff_exists_gl2 M M₁).mp ⟨e⟩
    have hM₁ : M₁ = gl2Act p q r s M := eq_gl2Act_of_gl2_eqs hps ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
    rw [hM₁, tL_eq_zero_iff_gl2Act _ _ _ _ _ hps]
    exact ⟨htL1, htL2⟩
  have hb3_1 : M₁.b₃ = -M₁.a₁ := by
    have h := htL_M₁.1; simp only [tL1] at h; linear_combination h
  have hb4_1 : M₁.b₄ = -M₁.a₂ := by
    have h := htL_M₁.2; simp only [tL2] at h; linear_combination h
  have ha3_1 : M₁.a₃ = M₁.a₂ := by
    have h := htL_M₁.2; simp only [tL2, tR2] at h htR2; linear_combination htR2 - h
  have hb2_1 : M₁.b₂ = 1 - M₁.a₁ := by simp only [tR1] at htR1; linear_combination htR1
  by_cases ha4 : M₁.a₄ ≠ 0
  · set c := -M₁.a₂ * M₁.a₄⁻¹
    set M₂ := gl2Act 1 c 0 1 M₁
    have hiso2 := iso_trans hiso1 (nonempty_iso_gl2Act M₁ 1 c 0 1 (by simp))
    have hM₂ : M₂ = ⟨M₂.a₁, 0, 0, M₁.a₄, M₂.b₁, 1 - M₂.a₁, -M₂.a₁, 0⟩ := by
      ext <;> dsimp only [M₂, gl2Act, c] <;>
        rw [hb2_1, hb3_1, hb4_1, ha3_1] <;> field_simp [ha4] <;> ring
    by_cases hb1 : M₂.b₁ = 0
    · have hM₂_eq : M₂ = matA7_3 M₂.a₁ M₁.a₄ := by
        rw [hM₂, matA7_3_eq]; ext <;> simp [hb1]
      exact ⟨.a7 M₂.a₁ M₁.a₄, iso_trans hiso2 (iso_of_eq hM₂_eq)⟩
    · set M₃ := gl2Act 1 0 0 M₂.b₁ M₂
      have hiso3 := iso_trans hiso2 (nonempty_iso_gl2Act M₂ 1 0 0 M₂.b₁ (by simpa using hb1))
      have ha2_2 : M₂.a₂ = 0 := by rw [hM₂]
      have ha3_2 : M₂.a₃ = 0 := by rw [hM₂]
      have ha4_2 : M₂.a₄ = M₁.a₄ := by rw [hM₂]
      have hb2_2 : M₂.b₂ = 1 - M₂.a₁ := by rw [hM₂]
      have hb3_2 : M₂.b₃ = -M₂.a₁ := by rw [hM₂]
      have hb4_2 : M₂.b₄ = 0 := by rw [hM₂]
      have hM₃ : M₃ = matA6_3 M₂.a₁ (M₁.a₄ * M₂.b₁ ^ 2) := by
        rw [matA6_3_eq]; ext <;> dsimp only [M₃, gl2Act] <;>
          rw [ha2_2, ha3_2, ha4_2, hb2_2, hb3_2, hb4_2] <;> field_simp [hb1] <;> ring
      exact ⟨.a6 M₂.a₁ (M₁.a₄ * M₂.b₁ ^ 2) (mul_ne_zero ha4 (pow_ne_zero 2 hb1)),
        iso_trans hiso3 (iso_of_eq hM₃)⟩
  · push Not at ha4
    by_cases ha2 : M₁.a₂ ≠ 0
    · set M₂ := gl2Act 1 0 0 M₁.a₂⁻¹ M₁
      have hiso2 := iso_trans hiso1 (nonempty_iso_gl2Act M₁ 1 0 0 M₁.a₂⁻¹ (by simp [ha2]))
      have ha1_2 : M₂.a₁ = M₁.a₁ := by dsimp only [M₂, gl2Act]; field_simp [ha2]; ring
      have ha2_2 : M₂.a₂ = 1 := by dsimp only [M₂, gl2Act]; field_simp [ha2]; ring
      have ha3_2 : M₂.a₃ = 1 := by dsimp only [M₂, gl2Act]; rw [ha3_1]; field_simp [ha2]; ring
      have ha4_2 : M₂.a₄ = 0 := by dsimp only [M₂, gl2Act]; rw [ha4]; ring
      have hb2_2 : M₂.b₂ = 1 - M₁.a₁ := by
        dsimp only [M₂, gl2Act]; rw [hb2_1]; field_simp [ha2]; ring
      have hb3_2 : M₂.b₃ = -M₁.a₁ := by
        dsimp only [M₂, gl2Act]; rw [hb3_1]; field_simp [ha2]; ring
      have hb4_2 : M₂.b₄ = -1 := by dsimp only [M₂, gl2Act]; rw [hb4_1]; field_simp [ha2]; ring
      set M₃ := gl2Act 1 M₁.a₁ 0 1 M₂
      have hiso3 := iso_trans hiso2 (nonempty_iso_gl2Act M₂ 1 M₁.a₁ 0 1 (by simp))
      have hM₃ : M₃ = matA8_3 M₃.b₁ := by
        rw [matA8_3_eq]; ext <;> dsimp only [M₃, gl2Act] <;>
          rw [ha1_2, ha2_2, ha3_2, ha4_2, hb2_2, hb3_2, hb4_2]
        · linear_combination M₁.a₁ * h3
        · ring
        · ring
        · ring
        · linear_combination -M₁.a₁ * h3
        · linear_combination -M₁.a₁ * h3
        · ring
      exact ⟨.a8 M₃.b₁, iso_trans hiso3 (iso_of_eq hM₃)⟩
    · push Not at ha2
      set M₂ := gl2Act 1 (-M₁.b₁) 0 1 M₁
      have hiso2 := iso_trans hiso1 (nonempty_iso_gl2Act M₁ 1 (-M₁.b₁) 0 1 (by simp))
      have hM₂ : M₂ = matA7_3 M₁.a₁ 0 := by
        rw [matA7_3_eq]; ext <;> dsimp only [M₂, gl2Act] <;>
          rw [ha3_1, hb2_1, hb3_1, hb4_1, ha2, ha4]
        · ring
        · ring
        · ring
        · ring
        · ring_nf; rw [h3]; ring
        · ring
        · ring
        · ring
      exact ⟨.a7 M₁.a₁ 0, iso_trans hiso2 (iso_of_eq hM₂)⟩

private theorem matA9_noCubicRoot {β₁ : F} (hβ₁ : NoRootA10_3 β₁) :
    ∀ x y : F, (x ≠ 0 ∨ y ≠ 0) → (matA9_3 β₁).b₁ * x ^ 3 - (matA9_3 β₁).a₄ * y ^ 3 ≠ 0 := by
  intro x y hxy h0
  rw [matA9_3_eq] at h0
  by_cases hx : x = 0
  · subst hx
    have hy := hxy.resolve_left (not_not.mpr rfl)
    exact hy (eq_zero_of_pow_eq_zero (by linear_combination -h0 : y ^ 3 = 0))
  · exact hβ₁ (y / x) (by field_simp [hx]; linear_combination h0)

private theorem matA10_noCubicRoot {δ : F} (hδ : NoRootA10_3 δ) :
    ∀ x y : F, (x ≠ 0 ∨ y ≠ 0) → (matA10_3 δ).b₁ * x ^ 3 - (matA10_3 δ).a₄ * y ^ 3 ≠ 0 := by
  intro x y hxy h0
  rw [matA10_3_eq] at h0
  by_cases hx : x = 0
  · subst hx
    have hy := hxy.resolve_left (not_not.mpr rfl)
    exact hy (eq_zero_of_pow_eq_zero (by linear_combination -h0 : y ^ 3 = 0))
  · exact hδ (y / x) (by field_simp [hx]; linear_combination h0)

private theorem not_noCubicRoot_of_a4_zero {M : StructConst2 F} (ha4 : M.a₄ = 0) :
    ¬ ∀ x y : F, (x ≠ 0 ∨ y ≠ 0) → M.b₁ * x ^ 3 - M.a₄ * y ^ 3 ≠ 0 :=
  fun h ↦ h 0 1 (Or.inr one_ne_zero) (by simp [ha4])

private theorem exists_matA10_of_matA9_quad_root (h3 : (3 : F) = 0) {β₁ t : F}
    (hβ₁ : NoRootA10_3 β₁) (ht : β₁ * t ^ 2 + β₁ * t + 1 = 0) :
    ∃ δ : F, δ ≠ 0 ∧ NoRootA10_3 δ ∧
      Nonempty (NonUnitalAlgEquiv F (StructConst2Alg (matA9_3 β₁))
        (StructConst2Alg (matA10_3 δ))) := by
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  have ht1 : t - 1 ≠ 0 := by
    intro h
    have ht' : t = 1 := sub_eq_zero.mp h
    subst ht'
    exact hβ₁ 1 (by linear_combination -ht + β₁ * h3)
  have ht_neg1 : t + 1 ≠ 0 := by
    intro h
    have ht' : t = -1 := eq_neg_of_add_eq_zero_left h
    subst ht'
    simp only [neg_sq, mul_one, mul_neg] at ht
    exact one_ne_zero (by linear_combination ht : (1 : F) = 0)
  have h2t1 : 2 * t + 1 ≠ 0 := fun h ↦
    ht1 (sub_eq_zero.mpr (by linear_combination -h + t * h3 : t = 1))
  set δ := (t - 1) ^ 3 / (t ^ 2 * (t + 1))
  set p := t - 1
  set q := (t - 1) / t
  set r := -(t + 1)
  have hdet : p * 1 - q * r ≠ 0 := by
    have hval : p * 1 - q * r = (t - 1) * (2 * t + 1) / t := by
      dsimp only [p, q, r]; field_simp [ht0]; ring
    rw [hval]
    exact div_ne_zero (mul_ne_zero ht1 h2t1) ht0
  have hiso : Nonempty (NonUnitalAlgEquiv F (StructConst2Alg (matA9_3 β₁))
      (StructConst2Alg (matA10_3 δ))) := by
    rw [StructConst2Alg.nonempty_iso_iff_exists_gl2]
    refine ⟨p, q, r, 1, hdet, ?_⟩
    rw [matA9_3_eq, matA10_3_eq]
    dsimp only [δ, p, q, r]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · field_simp [ht0, ht_neg1]; linear_combination -(t * (t - 1) ^ 2) * h3
    · field_simp [ht0, ht_neg1]
      linear_combination -t * (t - 1) ^ 2 * ht + t * (t - 1) ^ 2 * h3
    · field_simp [ht0]; ring
    · field_simp [ht0]; linear_combination (t - 1) * ht
    · field_simp [ht0]; ring
    · field_simp [ht0]; linear_combination (t - 1) * ht
    · linear_combination t * h3
    · field_simp [ht0]; linear_combination -(t + 1) * ht + t * h3
  have htf9 : IsTraceFree (matA9_3 β₁) := by
    rw [matA9_3_eq]
    exact ⟨by dsimp [tL1]; ring, by dsimp [tL2]; ring,
      by dsimp [tR1]; ring, by dsimp [tR2]; ring⟩
  have hδ : NoRootA10_3 δ := by
    rcases hiso with ⟨e⟩
    obtain ⟨p', q', r', s', hps', h11f, h11s, h12f, h12s, h21f, h21s, h22f, h22s⟩ :=
      (StructConst2Alg.nonempty_iso_iff_exists_gl2 (matA9_3 β₁) (matA10_3 δ)).mp ⟨e⟩
    have hM' := eq_gl2Act_of_gl2_eqs hps' h11f h11s h12f h12s h21f h21s h22f h22s
    have hcub10 := (noCubicRoot_iff_gl2Act h3 htf9 p' q' r' s' hps').mp (matA9_noCubicRoot hβ₁)
    rw [← hM'] at hcub10
    intro u
    have h0 := hcub10 1 u (Or.inl one_ne_zero)
    rw [matA10_3_eq] at h0
    simpa using h0
  exact ⟨δ, fun h0 ↦ hδ 0 (by simpa using h0), hδ, hiso⟩

private theorem iso_matA9_3_one_sub (h3 : (3 : F) = 0) (β₁ : F) :
    Nonempty (NonUnitalAlgEquiv F (StructConst2Alg (matA9_3 β₁))
      (StructConst2Alg (matA9_3 (1 - β₁)))) := by
  rw [StructConst2Alg.nonempty_iso_iff_exists_gl2]
  refine ⟨1, 1, 0, -1, by simp, ?_⟩
  rw [matA9_3_eq, matA9_3_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination -h3
  · ring
  · linear_combination h3
  · ring
  · linear_combination h3
  · ring
  · ring
  · linear_combination h3

private theorem not_iso_a9_a10 {β₁ δ : F} (hβ₁ : NoRootA9_3 β₁) (hδ0 : δ ≠ 0)
    (hiso : Nonempty (NonUnitalAlgEquiv F (StructConst2Alg (matA9_3 β₁))
      (StructConst2Alg (matA10_3 δ)))) :
    False := by
  obtain ⟨e⟩ := hiso
  obtain ⟨p, q, r, s, hps, h11f, _, h12f, h12s, _, _, _, _⟩ :=
    (StructConst2Alg.nonempty_iso_iff_exists_gl2 (matA9_3 β₁) (matA10_3 δ)).mp ⟨e⟩
  rw [matA9_3_eq, matA10_3_eq] at h11f h12f h12s
  have hq0 : q ≠ 0 := by
    intro hq0
    have hr0 : r = 0 :=
      (mul_eq_zero.mp (by linear_combination h11f + (2 * p + q) * hq0 : δ * r = 0)).resolve_left
        hδ0
    have hps0 : p * s = 0 := by linear_combination -h12f - (r + s) * hq0
    exact hps (by rw [hq0, hr0, hps0]; ring)
  have hr0 : r ≠ 0 := by
    intro hr0
    have h12s' : q * s = 0 := by linear_combination h12s + β₁ * p * hr0
    have hs0 : s = 0 := (mul_eq_zero.mp h12s').resolve_left hq0
    exact hps (by rw [hr0, hs0]; ring)
  have hrel : β₁ * p ^ 2 + β₁ * p * q + q ^ 2 = 0 :=
    (mul_eq_zero.mp (by
      linear_combination -(p + q) * h12s - q * h12f :
        r * (β₁ * p ^ 2 + β₁ * p * q + q ^ 2) = 0)).resolve_left hr0
  have hquad : β₁ * (p / q) ^ 2 + β₁ * (p / q) + 1 = 0 := by
    field_simp [hq0]; linear_combination hrel
  exact hβ₁ (p / q) (by simp [hquad])

private theorem exists_a9_of_noRootA10_3 (h3 : (3 : F) = 0) {β₁ : F} (hβ₁ : NoRootA10_3 β₁) :
    ∃ c : CatalogChar3 F,
      Nonempty (NonUnitalAlgEquiv F (StructConst2Alg (matA9_3 β₁)) (StructConst2Alg c.matrix)) := by
  by_cases hquad : ∃ t : F, β₁ * t ^ 2 + β₁ * t + 1 = 0
  · obtain ⟨t, ht⟩ := hquad
    obtain ⟨δ, hδ0, hδ, hiso⟩ := exists_matA10_of_matA9_quad_root h3 hβ₁ ht
    exact ⟨.a10 δ hδ0 hδ, hiso⟩
  · push Not at hquad
    by_cases hcub : ∃ t : F, β₁ ^ 2 * t ^ 3 + β₁ - 2 = 0
    · obtain ⟨t, ht⟩ := hcub
      set γ := 1 - β₁
      have hβ₁0 : β₁ ≠ 0 := fun h ↦ hβ₁ 0 (by simp [h])
      have hγ0 : γ ≠ 0 := fun h ↦ hβ₁ 1 (by dsimp only [γ] at h; linear_combination -h)
      have ht0 : t ≠ 0 := by rintro rfl; exact hβ₁ (-1) (by linear_combination ht + h3)
      by_cases hγ2 : ∃ u : F, γ * u ^ 2 + γ * u + 1 = 0
      · obtain ⟨u, hu⟩ := hγ2
        have hnoγ10 : NoRootA10_3 γ := fun w hw ↦ by
          apply hβ₁ (1 - w); dsimp only [γ] at hw
          linear_combination -hw + (w - w ^ 2) * h3
        obtain ⟨δ, hδ0, hδ, hiso10⟩ := exists_matA10_of_matA9_quad_root h3 hnoγ10 hu
        exact ⟨.a10 δ hδ0 hδ, iso_trans (iso_matA9_3_one_sub h3 β₁) hiso10⟩
      · push Not at hγ2
        have hnoγ : NoRootA9_3 γ := by
          intro u hu
          rcases mul_eq_zero.mp hu with h12 | h3'
          · rcases mul_eq_zero.mp h12 with h1 | h2
            · apply hβ₁ (1 - u); dsimp only [γ] at h1
              linear_combination -h1 + (u - u ^ 2) * h3
            · exact hγ2 u h2
          · have hrel1 : β₁ + 1 = -β₁ ^ 2 * t ^ 3 := by linear_combination ht + h3
            have hrel2 : β₁ + 1 = γ ^ 2 * u ^ 3 := by
              dsimp only [γ] at h3'; linear_combination -h3'
            set v := u ^ 2 * γ / (β₁ * t ^ 2)
            have hv3 : v ^ 3 = β₁ / γ := by
              have hnum : (u ^ 2 * γ) ^ 3 * γ = β₁ * (β₁ * t ^ 2) ^ 3 := by
                have hsq : (γ ^ 2 * u ^ 3) ^ 2 = (-β₁ ^ 2 * t ^ 3) ^ 2 := by rw [← hrel2, hrel1]
                linear_combination hsq
              dsimp only [v]; field_simp [hβ₁0, hγ0, ht0]; linear_combination hnum
            have hv1 : 1 + v ≠ 0 := by
              intro hv
              have hv' : v = -1 := eq_neg_of_add_eq_zero_right hv
              have h1 : β₁ / γ = -1 := by rw [← hv3, hv']; ring
              have h2 : β₁ = -γ := by
                calc β₁ = (β₁ / γ) * γ := (div_mul_cancel₀ β₁ hγ0).symm
                  _ = (-1) * γ := by rw [h1]
                  _ = -γ := by ring
              dsimp only [γ] at h2
              exact one_ne_zero (by linear_combination h2 : (1 : F) = 0)
            apply hβ₁ (v / (1 + v))
            have hv1_3 : (1 + v) ^ 3 = 1 + v ^ 3 := by linear_combination (v + v ^ 2) * h3
            field_simp [hv1]; rw [hv1_3, hv3]; field_simp [hγ0]; dsimp only [γ]; ring
        exact ⟨.a9 γ hnoγ, iso_matA9_3_one_sub h3 β₁⟩
    · push Not at hcub
      refine ⟨.a9 β₁ ?_, ⟨NonUnitalAlgEquiv.refl F _⟩⟩
      intro t
      exact mul_ne_zero (mul_ne_zero (hβ₁ t) (hquad t)) (hcub t)

private theorem exists_regime4 (h3 : (3 : F) = 0) {M : StructConst2 F}
    (htf : IsTraceFree M) (hM : M ≠ 0) :
    ∃ c : CatalogChar3 F,
      Nonempty (NonUnitalAlgEquiv F (StructConst2Alg M) (StructConst2Alg c.matrix)) := by
  by_cases hroot : ∃ r s : F, (r ≠ 0 ∨ s ≠ 0) ∧ M.b₁ * r ^ 3 - M.a₄ * s ^ 3 = 0
  · obtain ⟨M₁, hiso1, ha4_1⟩ : ∃ M₁ : StructConst2 F,
        Nonempty (NonUnitalAlgEquiv F (StructConst2Alg M) (StructConst2Alg M₁)) ∧ M₁.a₄ = 0 := by
      by_cases ha4 : M.a₄ = 0
      · exact ⟨M, ⟨NonUnitalAlgEquiv.refl F _⟩, ha4⟩
      · obtain ⟨r, s, hrs, hcube⟩ := hroot
        have hr : r ≠ 0 := by
          rintro rfl
          have hs := hrs.resolve_left (not_not.mpr rfl)
          refine ha4 ((mul_eq_zero.mp ?_).resolve_right (pow_ne_zero 3 hs))
          linear_combination -hcube
        refine ⟨gl2Act 0 1 r s M, nonempty_iso_gl2Act M 0 1 r s (by simp [hr]), ?_⟩
        rw [gl2Act_a₄_of_isTraceFree h3 htf 0 1 r s (by simp [hr])]
        simp [show M.a₄ * s ^ 3 - M.b₁ * r ^ 3 = 0 by linear_combination -hcube]
    have htf1 : IsTraceFree M₁ := by
      rcases hiso1 with ⟨e⟩
      obtain ⟨p, q, r, s, hps, h11f, h11s, h12f, h12s, h21f, h21s, h22f, h22s⟩ :=
        (StructConst2Alg.nonempty_iso_iff_exists_gl2 M M₁).mp ⟨e⟩
      rw [eq_gl2Act_of_gl2_eqs hps h11f h11s h12f h12s h21f h21s h22f h22s]
      exact (isTraceFree_gl2Act_iff M p q r s hps).mpr htf
    have hM₁_ne : M₁ ≠ 0 := by
      rcases hiso1 with ⟨e⟩
      obtain ⟨p, q, r, s, hps, h11f, h11s, h12f, h12s, h21f, h21s, h22f, h22s⟩ :=
        (StructConst2Alg.nonempty_iso_iff_exists_gl2 M M₁).mp ⟨e⟩
      rw [eq_gl2Act_of_gl2_eqs hps h11f h11s h12f h12s h21f h21s h22f h22s]
      exact gl2Act_ne_zero hM hps
    rcases htf1 with ⟨hL1, hL2, hR1, hR2⟩
    simp only [tL1, tL2, tR1, tR2] at hL1 hL2 hR1 hR2
    have hb3_1 : M₁.b₃ = -M₁.a₁ := by linear_combination hL1
    have hb2_1 : M₁.b₂ = -M₁.a₁ := by linear_combination hR1
    have hb4_1 : M₁.b₄ = -M₁.a₂ := by linear_combination hL2
    have ha3_1 : M₁.a₃ = M₁.a₂ := by linear_combination hR2 - hL2
    by_cases ha2 : M₁.a₂ ≠ 0
    · set M₂ := gl2Act 1 0 0 M₁.a₂⁻¹ M₁
      have hiso2 := iso_trans hiso1 (nonempty_iso_gl2Act M₁ 1 0 0 M₁.a₂⁻¹ (by simp [ha2]))
      have ha1_2 : M₂.a₁ = M₁.a₁ := by dsimp only [M₂, gl2Act]; field_simp [ha2]; ring
      have ha2_2 : M₂.a₂ = 1 := by dsimp only [M₂, gl2Act]; field_simp [ha2]; ring
      have ha3_2 : M₂.a₃ = 1 := by dsimp only [M₂, gl2Act]; rw [ha3_1]; field_simp [ha2]; ring
      have ha4_2 : M₂.a₄ = 0 := by dsimp only [M₂, gl2Act]; rw [ha4_1]; ring
      have hb2_2 : M₂.b₂ = -M₁.a₁ := by
        dsimp only [M₂, gl2Act]; rw [hb2_1]; field_simp [ha2]; ring
      have hb3_2 : M₂.b₃ = -M₁.a₁ := by
        dsimp only [M₂, gl2Act]; rw [hb3_1]; field_simp [ha2]; ring
      have hb4_2 : M₂.b₄ = -1 := by dsimp only [M₂, gl2Act]; rw [hb4_1]; field_simp [ha2]; ring
      set M₃ := gl2Act 1 M₁.a₁ 0 1 M₂
      have hiso3 := iso_trans hiso2 (nonempty_iso_gl2Act M₂ 1 M₁.a₁ 0 1 (by simp))
      have hM₃ : M₃ = matA11_3 M₃.b₁ := by
        rw [matA11_3_eq]; ext <;> dsimp only [M₃, gl2Act] <;>
          rw [ha1_2, ha2_2, ha3_2, ha4_2, hb2_2, hb3_2, hb4_2]
        · linear_combination M₁.a₁ * h3
        · ring
        · ring
        · ring
        · linear_combination -M₁.a₁ * h3
        · linear_combination -M₁.a₁ * h3
        · ring
      exact ⟨.a11 M₃.b₁, iso_trans hiso3 (iso_of_eq hM₃)⟩
    · push Not at ha2
      by_cases ha1 : M₁.a₁ = 0
      · have hb1 : M₁.b₁ ≠ 0 := by
          intro hb1; apply hM₁_ne
          ext <;> simp [ha1, ha2, ha3_1, ha4_1, hb1, hb2_1, hb3_1, hb4_1]
        set M₂ := gl2Act 1 0 0 M₁.b₁ M₁
        have hiso2 := iso_trans hiso1 (nonempty_iso_gl2Act M₁ 1 0 0 M₁.b₁ (by simpa using hb1))
        have hM₂ : M₂ = matA13_3 F := by
          rw [matA13_3_eq]; ext <;> dsimp only [M₂, gl2Act] <;>
            rw [ha3_1, hb2_1, hb3_1, hb4_1, ha1, ha2, ha4_1] <;> field_simp [hb1] <;> ring
        exact ⟨.a13, iso_trans hiso2 (iso_of_eq hM₂)⟩
      · set M₂ := gl2Act M₁.a₁⁻¹ 0 0 1 M₁
        have hiso2 := iso_trans hiso1 (nonempty_iso_gl2Act M₁ M₁.a₁⁻¹ 0 0 1 (by simp [ha1]))
        have ha1_2 : M₂.a₁ = 1 := by dsimp only [M₂, gl2Act]; field_simp [ha1]; ring
        have ha2_2 : M₂.a₂ = 0 := by dsimp only [M₂, gl2Act]; rw [ha2]; ring
        have ha3_2 : M₂.a₃ = 0 := by dsimp only [M₂, gl2Act]; rw [ha3_1, ha2]; ring
        have ha4_2 : M₂.a₄ = 0 := by dsimp only [M₂, gl2Act]; rw [ha4_1]; ring
        have hb2_2 : M₂.b₂ = -1 := by
          dsimp only [M₂, gl2Act]; rw [hb2_1]; field_simp [ha1]; ring
        have hb3_2 : M₂.b₃ = -1 := by
          dsimp only [M₂, gl2Act]; rw [hb3_1]; field_simp [ha1]; ring
        have hb4_2 : M₂.b₄ = 0 := by dsimp only [M₂, gl2Act]; rw [hb4_1, ha2]; ring
        by_cases hb1 : M₂.b₁ ≠ 0
        · set M₃ := gl2Act 1 0 0 M₂.b₁ M₂
          have hiso3 := iso_trans hiso2 (nonempty_iso_gl2Act M₂ 1 0 0 M₂.b₁ (by simpa using hb1))
          have hM₃ : M₃ = matA12_3 F := by
            rw [matA12_3_eq]; ext <;> dsimp only [M₃, gl2Act] <;>
              rw [ha1_2, ha2_2, ha3_2, ha4_2, hb2_2, hb3_2, hb4_2] <;>
              field_simp [hb1] <;> ring
          exact ⟨.a12, iso_trans hiso3 (iso_of_eq hM₃)⟩
        · push Not at hb1
          set M₃ := gl2Act 0 1 (-1) 0 M₂
          have hiso3 := iso_trans hiso2 (nonempty_iso_gl2Act M₂ 0 1 (-1) 0 (by simp))
          have hM₃ : M₃ = matA11_3 0 := by
            rw [matA11_3_eq]; ext <;> dsimp only [M₃, gl2Act] <;>
              rw [ha1_2, ha2_2, ha3_2, ha4_2, hb1, hb2_2, hb3_2, hb4_2] <;> ring
          exact ⟨.a11 0, iso_trans hiso3 (iso_of_eq hM₃)⟩
  · push Not at hroot
    have ha4 : M.a₄ ≠ 0 := fun ha40 ↦
      hroot 0 1 (Or.inr one_ne_zero) (by simp [ha40])
    set M₁ := gl2Act 1 (-M.a₂ * M.a₄⁻¹) 0 1 M
    have hiso1 := nonempty_iso_gl2Act M 1 (-M.a₂ * M.a₄⁻¹) 0 1 (by simp)
    have htf1 : IsTraceFree M₁ := (isTraceFree_gl2Act_iff M _ _ _ _ (by simp)).mpr htf
    have hroot1 : ∀ r s : F, (r ≠ 0 ∨ s ≠ 0) → M₁.b₁ * r ^ 3 - M₁.a₄ * s ^ 3 ≠ 0 :=
      (noCubicRoot_iff_gl2Act h3 htf _ _ _ _ (by simp)).mp hroot
    have ha4_1 : M₁.a₄ = M.a₄ := by
      rw [gl2Act_a₄_of_isTraceFree h3 htf _ _ _ _ (by simp)]; simp
    have ha2_1 : M₁.a₂ = 0 := by
      rcases htf with ⟨_, hL2, _, hR2⟩
      simp only [tL2, tR2] at hL2 hR2
      have hb4 : M.b₄ = -M.a₂ := by linear_combination hL2
      have ha3 : M.a₃ = M.a₂ := by linear_combination hR2 - hL2
      dsimp only [M₁, gl2Act]; rw [hb4, ha3]; field_simp [ha4]; ring
    set M₂ := gl2Act M₁.a₄ 0 0 1 M₁
    have hdet2 : M₁.a₄ * 1 - 0 * 0 ≠ 0 := by simpa [ha4_1] using ha4
    have hiso2 := iso_trans hiso1 (nonempty_iso_gl2Act M₁ M₁.a₄ 0 0 1 hdet2)
    have htf2 : IsTraceFree M₂ := (isTraceFree_gl2Act_iff M₁ _ _ _ _ hdet2).mpr htf1
    have hroot2 : ∀ r s : F, (r ≠ 0 ∨ s ≠ 0) → M₂.b₁ * r ^ 3 - M₂.a₄ * s ^ 3 ≠ 0 :=
      (noCubicRoot_iff_gl2Act h3 htf1 _ _ _ _ hdet2).mp hroot1
    have ha4_2 : M₂.a₄ = 1 := by
      rw [gl2Act_a₄_of_isTraceFree h3 htf1 _ _ _ _ hdet2]; field_simp [ha4_1, ha4]; ring
    have ha2_2 : M₂.a₂ = 0 := by
      dsimp only [M₂, gl2Act]; rw [ha2_1]; field_simp [ha4_1, ha4]; ring
    rcases htf2 with ⟨hL1, hL2, hR1, hR2⟩
    simp only [tL1, tL2, tR1, tR2] at hL1 hL2 hR1 hR2
    have hb3_2 : M₂.b₃ = -M₂.a₁ := by linear_combination hL1
    have hb2_2 : M₂.b₂ = -M₂.a₁ := by linear_combination hR1
    have hb4_2 : M₂.b₄ = 0 := by linear_combination hL2 - ha2_2
    have ha3_2 : M₂.a₃ = 0 := by linear_combination hR2 - hL2 + ha2_2
    have hno10 : NoRootA10_3 M₂.b₁ := by
      intro t
      have h0 := hroot2 1 t (Or.inl one_ne_zero)
      rw [ha4_2] at h0
      simpa using h0
    by_cases ha1 : M₂.a₁ = 0
    · have hM₂_eq : M₂ = matA10_3 M₂.b₁ := by
        rw [matA10_3_eq]; ext <;>
          simp [ha1, ha2_2, ha3_2, ha4_2, hb2_2, hb3_2, hb4_2]
      exact ⟨.a10 M₂.b₁ (fun h ↦ hno10 0 (by simp [h])) hno10,
        iso_trans hiso2 (iso_of_eq hM₂_eq)⟩
    · have hb10 : M₂.b₁ ≠ 0 := fun h ↦ hno10 0 (by simp [h])
      have hdiff : M₂.a₁ ^ 3 - M₂.b₁ ^ 2 ≠ 0 := by
        intro h
        apply hno10 (M₂.a₁ ^ 2 / M₂.b₁)
        field_simp [hb10]
        linear_combination -(M₂.a₁ ^ 3 + M₂.b₁ ^ 2) * h
      set p := (M₂.b₁ ^ 2 - M₂.a₁ ^ 3) / M₂.a₁ ^ 4
      set r := M₂.a₁⁻¹
      set s := M₂.b₁ / M₂.a₁ ^ 2
      have hdet3 : p * s - 0 * r ≠ 0 := by
        have hval : p * s - 0 * r = M₂.b₁ * (M₂.b₁ ^ 2 - M₂.a₁ ^ 3) / M₂.a₁ ^ 6 := by
          dsimp only [p, r, s]; field_simp [ha1]; ring
        rw [hval]
        exact div_ne_zero
          (mul_ne_zero hb10 (fun h ↦ hdiff (by linear_combination -h)))
          (pow_ne_zero 6 ha1)
      set u := (M₂.a₁ ^ 3 - M₂.b₁ ^ 2) / M₂.a₁ ^ 3
      set β := u ^ 2
      have hiso3 : Nonempty (NonUnitalAlgEquiv F (StructConst2Alg M₂)
          (StructConst2Alg (matA9_3 β))) := by
        rw [StructConst2Alg.nonempty_iso_iff_exists_gl2]
        refine ⟨p, 0, r, s, hdet3, ?_⟩
        rw [matA9_3_eq]
        dsimp only [p, r, s, β, u]
        rw [ha2_2, ha3_2, ha4_2, hb2_2, hb3_2, hb4_2]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · field_simp [ha1]; ring
        · field_simp [ha1]; ring
        · field_simp [ha1]; ring
        · field_simp [ha1]; ring
        · field_simp [ha1]; ring
        · field_simp [ha1]; ring
        · field_simp [ha1]; linear_combination -M₂.a₁ ^ 3 * h3
        · field_simp [ha1]; ring
      have hno10_β : NoRootA10_3 β := by
        intro t ht
        have hu0 : u ≠ 0 := div_ne_zero hdiff (pow_ne_zero 3 ha1)
        have hu2 : u ^ 2 = t ^ 3 := by linear_combination ht
        set c := t ^ 2 / u
        have huc : u = c ^ 3 := by
          dsimp only [c]
          rw [div_pow, show (t ^ 2) ^ 3 = (t ^ 3) ^ 2 by ring, ← hu2]
          field_simp [hu0]
        have hwb : M₂.b₁ ^ 2 = (M₂.a₁ * (1 - c)) ^ 3 := by
          rw [mul_pow, show (1 - c) ^ 3 = 1 - c ^ 3 by linear_combination -(c - c ^ 2) * h3,
            ← huc]
          dsimp only [u]; field_simp [ha1]; ring
        apply hno10 ((M₂.a₁ * (1 - c)) ^ 2 / M₂.b₁)
        field_simp [hb10]
        have hwb2 : M₂.b₁ ^ 4 = (M₂.a₁ * (1 - c)) ^ 6 := by
          calc M₂.b₁ ^ 4 = (M₂.b₁ ^ 2) ^ 2 := by ring
            _ = ((M₂.a₁ * (1 - c)) ^ 3) ^ 2 := by rw [hwb]
            _ = (M₂.a₁ * (1 - c)) ^ 6 := by ring
        linear_combination hwb2
      obtain ⟨c, hiso4⟩ := exists_a9_of_noRootA10_3 h3 hno10_β
      exact ⟨c, iso_trans (iso_trans hiso2 hiso3) hiso4⟩

/-! ### 3. Uniqueness across all thirteen normal-form families -/

private def regimeIdx : CatalogChar3 F → Fin 4
  | .a1 _ _ _ _ => 0
  | .a2 _ _ _ _ | .a3 _ _ _ | .a4 _ _ | .a5 _ => 1
  | .a6 _ _ _ | .a7 _ _ | .a8 _ => 2
  | .a9 _ _ | .a10 _ _ _ | .a11 _ | .a12 | .a13 => 3

private theorem tL1_tL2_tR2_catalog (c : CatalogChar3 F) :
    tL1 c.matrix = (match c with
      | .a1 _ _ _ _ | .a2 _ _ _ _ | .a3 _ _ _ | .a4 _ _ | .a5 _ => 1 | _ => 0) ∧
    tL2 c.matrix = 0 ∧
    tR2 c.matrix = (match c with | .a1 _ _ _ _ => 1 | _ => 0) := by
  cases c
  · rw [cat_mat_a1, matA1_3_eq]; dsimp only [tL1, tL2, tR2]; exact ⟨by ring, by ring, by ring⟩
  · rw [cat_mat_a2, matA2_3_eq]; dsimp only [tL1, tL2, tR2]; exact ⟨by ring, by ring, by ring⟩
  · rw [cat_mat_a3, matA3_3_eq]; dsimp only [tL1, tL2, tR2]; exact ⟨by ring, by ring, by ring⟩
  · rw [cat_mat_a4, matA4_3_eq]; dsimp only [tL1, tL2, tR2]; exact ⟨by ring, by ring, by ring⟩
  · rw [cat_mat_a5, matA5_3_eq]; dsimp only [tL1, tL2, tR2]; exact ⟨by ring, by ring, by ring⟩
  · rw [cat_mat_a6, matA6_3_eq]; dsimp only [tL1, tL2, tR2]; exact ⟨by ring, by ring, by ring⟩
  · rw [cat_mat_a7, matA7_3_eq]; dsimp only [tL1, tL2, tR2]; exact ⟨by ring, by ring, by ring⟩
  · rw [cat_mat_a8, matA8_3_eq]; dsimp only [tL1, tL2, tR2]; exact ⟨by ring, by ring, by ring⟩
  · rw [cat_mat_a9, matA9_3_eq]; dsimp only [tL1, tL2, tR2]; exact ⟨by ring, by ring, by ring⟩
  · rw [cat_mat_a10, matA10_3_eq]; dsimp only [tL1, tL2, tR2]; exact ⟨by ring, by ring, by ring⟩
  · rw [cat_mat_a11, matA11_3_eq]; dsimp only [tL1, tL2, tR2]; exact ⟨by ring, by ring, by ring⟩
  · rw [cat_mat_a12, matA12_3_eq]; dsimp only [tL1, tL2, tR2]; exact ⟨by ring, by ring, by ring⟩
  · rw [cat_mat_a13, matA13_3_eq]; dsimp only [tL1, tL2, tR2]; exact ⟨by ring, by ring, by ring⟩

private theorem tR1_catalog_of_regime23 (c : CatalogChar3 F) :
    match c with
    | .a6 _ _ _ | .a7 _ _ | .a8 _ => tR1 c.matrix = 1
    | .a9 _ _ | .a10 _ _ _ | .a11 _ | .a12 | .a13 => tR1 c.matrix = 0
    | _ => True := by
  cases c
  all_goals try exact trivial
  · rw [cat_mat_a6, matA6_3_eq]; dsimp only [tR1]; ring
  · rw [cat_mat_a7, matA7_3_eq]; dsimp only [tR1]; ring
  · rw [cat_mat_a8, matA8_3_eq]; dsimp only [tR1]; ring
  · rw [cat_mat_a9, matA9_3_eq]; dsimp only [tR1]; ring
  · rw [cat_mat_a10, matA10_3_eq]; dsimp only [tR1]; ring
  · rw [cat_mat_a11, matA11_3_eq]; dsimp only [tR1]; ring
  · rw [cat_mat_a12, matA12_3_eq]; dsimp only [tR1]; ring
  · rw [cat_mat_a13, matA13_3_eq]; dsimp only [tR1]; ring

private theorem traceDet_nz_catalog (c : CatalogChar3 F) :
    (tL1 c.matrix * tR2 c.matrix - tL2 c.matrix * tR1 c.matrix ≠ 0) ↔ regimeIdx c = 0 := by
  obtain ⟨hL1, hL2, hR2⟩ := tL1_tL2_tR2_catalog c
  rw [hL1, hL2, hR2]; cases c <;> simp [regimeIdx]

private theorem tL_zero_catalog (c : CatalogChar3 F) :
    (tL1 c.matrix = 0 ∧ tL2 c.matrix = 0) ↔ (regimeIdx c = 2 ∨ regimeIdx c = 3) := by
  obtain ⟨hL1, hL2, _⟩ := tL1_tL2_tR2_catalog c
  rw [hL1, hL2]; cases c <;> simp [regimeIdx]

private theorem isTraceFree_catalog (c : CatalogChar3 F) :
    IsTraceFree c.matrix ↔ regimeIdx c = 3 := by
  obtain ⟨hL1, hL2, hR2⟩ := tL1_tL2_tR2_catalog c
  have hR1 := tR1_catalog_of_regime23 c
  change (tL1 c.matrix = 0 ∧ tL2 c.matrix = 0 ∧ tR1 c.matrix = 0 ∧ tR2 c.matrix = 0) ↔
    regimeIdx c = 3
  rw [hL1, hL2, hR2]; cases c <;> simp_all [regimeIdx]

private theorem regimeIdx_eq_of_iso {c₁ c₂ : CatalogChar3 F}
    (hiso : Nonempty (NonUnitalAlgEquiv F (StructConst2Alg c₁.matrix)
      (StructConst2Alg c₂.matrix))) :
    regimeIdx c₁ = regimeIdx c₂ := by
  obtain ⟨e⟩ := hiso
  obtain ⟨p, q, r, s, hps, h11f, h11s, h12f, h12s, h21f, h21s, h22f, h22s⟩ :=
    (StructConst2Alg.nonempty_iso_iff_exists_gl2 c₁.matrix c₂.matrix).mp ⟨e⟩
  have hM := eq_gl2Act_of_gl2_eqs hps h11f h11s h12f h12s h21f h21s h22f h22s
  have hdet := traceDet_gl2Act c₁.matrix p q r s hps
  have htL := tL_eq_zero_iff_gl2Act c₁.matrix p q r s hps
  have htf := isTraceFree_gl2Act_iff c₁.matrix p q r s hps
  rw [← hM] at hdet htL htf
  have hd : (tL1 c₂.matrix * tR2 c₂.matrix - tL2 c₂.matrix * tR1 c₂.matrix = 0) ↔
      (tL1 c₁.matrix * tR2 c₁.matrix - tL2 c₁.matrix * tR1 c₁.matrix = 0) := by
    rw [hdet, mul_eq_zero, or_iff_right hps]
  have hd0 : regimeIdx c₁ = 0 ↔ regimeIdx c₂ = 0 := by
    rw [← traceDet_nz_catalog c₁, ← traceDet_nz_catalog c₂, not_iff_not, hd]
  have hl : (regimeIdx c₁ = 2 ∨ regimeIdx c₁ = 3) ↔ (regimeIdx c₂ = 2 ∨ regimeIdx c₂ = 3) := by
    rw [← tL_zero_catalog c₁, ← tL_zero_catalog c₂, htL]
  have hf : regimeIdx c₁ = 3 ↔ regimeIdx c₂ = 3 := by
    rw [← isTraceFree_catalog c₁, ← isTraceFree_catalog c₂, htf]
  rcases Fin.eq_or_lt_of_le (Fin.le_last (regimeIdx c₁)) with h1 | h1 <;>
    rcases Fin.eq_or_lt_of_le (Fin.le_last (regimeIdx c₂)) with h2 | h2 <;>
    omega

private theorem unique_regime2 (h3 : (3 : F) = 0) {c₁ c₂ : CatalogChar3 F}
    (hr1 : regimeIdx c₁ = 1) (hr2 : regimeIdx c₂ = 1)
    (hiso : Nonempty (NonUnitalAlgEquiv F (StructConst2Alg c₁.matrix)
      (StructConst2Alg c₂.matrix))) :
    EquivChar3 c₁ c₂ := by
  obtain ⟨e⟩ := hiso
  obtain ⟨p, q, r, s, hps, h11f, h11s, h12f, h12s, h21f, h21s, h22f, h22s⟩ :=
    (StructConst2Alg.nonempty_iso_iff_exists_gl2 c₁.matrix c₂.matrix).mp ⟨e⟩
  have hM := eq_gl2Act_of_gl2_eqs hps h11f h11s h12f h12s h21f h21s h22f h22s
  have hp : p = 1 ∧ r = 0 := by
    have h1 := tL1_gl2Act c₁.matrix p q r s hps
    have h2 := tL2_gl2Act c₁.matrix p q r s hps
    obtain ⟨hL1, hL2, _⟩ := tL1_tL2_tR2_catalog c₁
    obtain ⟨hL1', hL2', _⟩ := tL1_tL2_tR2_catalog c₂
    cases c₁ <;> cases c₂ <;> dsimp only [regimeIdx] at hr1 hr2 <;> try contradiction
    all_goals
      dsimp only at hL1 hL2 hL1' hL2'
      rw [← hM, hL1, hL1', hL2] at h1
      rw [← hM, hL2, hL2', hL1] at h2
      exact ⟨by linear_combination -h1, by linear_combination -h2⟩
  rcases hp with ⟨rfl, rfl⟩
  have hs : s ≠ 0 := by simpa using hps
  cases c₁ <;> cases c₂ <;> dsimp only [regimeIdx] at hr1 hr2 <;> try contradiction
  all_goals
    try (repeat rw [cat_mat_a2] at h11f h11s h12f h12s h22f h22s)
    try (repeat rw [cat_mat_a3] at h11f h11s h12f h12s h22f h22s)
    try (repeat rw [cat_mat_a4] at h11f h11s h12f h12s h22f h22s)
    try (repeat rw [cat_mat_a5] at h11f h11s h12f h12s h22f h22s)
    try (repeat rw [matA2_3_eq] at h11f h11s h12f h12s h22f h22s)
    try (repeat rw [matA3_3_eq] at h11f h11s h12f h12s h22f h22s)
    try (repeat rw [matA4_3_eq] at h11f h11s h12f h12s h22f h22s)
    try (repeat rw [matA5_3_eq] at h11f h11s h12f h12s h22f h22s)
  · rename_i α₁ α₄ β₂ hα₄ α₁' α₄' β₂' hα₄'
    change α₁ = α₁' ∧ α₄ = α₄' ∧ β₂ = β₂'
    have hq0 : q = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination -h12f : (α₄ * q) * s = 0)).resolve_right hs)).resolve_left hα₄
    subst hq0; have hs1 : s = 1 := by linear_combination h11s
    subst hs1; exact ⟨by linear_combination -h11f, by linear_combination -h22f,
      by linear_combination -h12s⟩
  · rename_i α₁ α₄ β₂ hα₄ α₁' α₄' β₂'
    have hq0 : q = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination -h12f : (α₄ * q) * s = 0)).resolve_right hs)).resolve_left hα₄
    subst hq0; exact one_ne_zero (by linear_combination -h11s : (1 : F) = 0)
  · rename_i α₁ α₄ β₂ hα₄ β₁' β₂'
    exact hα₄ ((mul_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination -h22f : (α₄ * s) * s = 0)).resolve_right hs)).resolve_right hs)
  · rename_i α₁ α₄ β₂ hα₄ α₁'
    have hq0 : q = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination -h12f : (α₄ * q) * s = 0)).resolve_right hs)).resolve_left hα₄
    subst hq0; have hs1 : s = 1 := by linear_combination h11s
    subst hs1; exact hα₄ (by linear_combination -h22f)
  · rename_i α₁ α₄ β₂ α₁' α₄' β₂' hα₄'
    have hq0 : q = 0 := by
      rcases mul_eq_zero.mp ((mul_eq_zero.mp
        (by linear_combination -h12f : (α₄ * q) * s = 0)).resolve_right hs) with ha40 | hq0
      · exact False.elim (hα₄' (by linear_combination h22f + s ^ 2 * ha40))
      · exact hq0
    subst hq0; exact hs (by linear_combination h11s)
  · rename_i α₁ α₄ β₂ α₁' α₄' β₂'
    change α₁ = α₁' ∧ β₂ = β₂' ∧ ∃ a : F, a ≠ 0 ∧ α₄' = a ^ 2 * α₄
    have ha4q : α₄ * q = 0 :=
      (mul_eq_zero.mp (by linear_combination -h12f : (α₄ * q) * s = 0)).resolve_right hs
    refine ⟨by linear_combination -h11f - q * ha4q, ?_, s, hs, by linear_combination h22f⟩
    exact sub_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination -h12s : s * (β₂ - β₂') = 0)).resolve_left hs)
  · rename_i α₁ α₄ β₂ β₁' β₂'
    have ha40 : α₄ = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination -h22f : (α₄ * s) * s = 0)).resolve_right hs)).resolve_right hs
    exact one_ne_zero (by linear_combination h12f + (q * s) * ha40 : (1 : F) = 0)
  · rename_i α₁ α₄ β₂ α₁'
    have ha4q : α₄ * q = 0 :=
      (mul_eq_zero.mp (by linear_combination -h12f : (α₄ * q) * s = 0)).resolve_right hs
    have hα : α₁ = α₁' := by linear_combination -h11f - q * ha4q
    subst hα
    have hβ : β₂ = 2 * α₁ - 1 := sub_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination -h12s : s * (β₂ - (2 * α₁ - 1)) = 0)).resolve_left hs)
    subst hβ; exact hs (by linear_combination h11s)
  · exact hs (by linear_combination -h12f)
  · exact hs (by linear_combination -h12f)
  · rename_i β₁ β₂ β₁' β₂'
    change β₁ = β₁' ∧ β₂ = β₂'
    have hs1 : s = 1 := by linear_combination -h12f
    subst hs1
    have hq0 : q = 0 := (mul_eq_zero.mp (by linear_combination -h11f : 2 * q = 0)).resolve_left
      (two_ne_zero_of_three_eq_zero h3)
    subst hq0; exact ⟨by linear_combination -h11s, by linear_combination -h12s⟩
  · exact hs (by linear_combination -h12f)
  · rename_i α₁ α₁' α₄' β₂' hα₄'
    exact hα₄' (by linear_combination h22f)
  · exact one_ne_zero (by linear_combination -h11s + q * h11f : (1 : F) = 0)
  · exact one_ne_zero (by linear_combination h12f : (1 : F) = 0)
  · rename_i α₁ α₁'
    change α₁ = α₁'
    linear_combination -h11f

private theorem unique_regime3 (h3 : (3 : F) = 0) {c₁ c₂ : CatalogChar3 F}
    (hr1 : regimeIdx c₁ = 2) (hr2 : regimeIdx c₂ = 2)
    (hiso : Nonempty (NonUnitalAlgEquiv F (StructConst2Alg c₁.matrix)
      (StructConst2Alg c₂.matrix))) :
    EquivChar3 c₁ c₂ := by
  obtain ⟨e⟩ := hiso
  obtain ⟨p, q, r, s, hps, h11f, h11s, h12f, h12s, h21f, h21s, h22f, h22s⟩ :=
    (StructConst2Alg.nonempty_iso_iff_exists_gl2 c₁.matrix c₂.matrix).mp ⟨e⟩
  have hM := eq_gl2Act_of_gl2_eqs hps h11f h11s h12f h12s h21f h21s h22f h22s
  have hp : p = 1 ∧ r = 0 := by
    have h1 := tR1_gl2Act c₁.matrix p q r s hps
    have h2 := tR2_gl2Act c₁.matrix p q r s hps
    have hR1 := tR1_catalog_of_regime23 c₁
    have hR1' := tR1_catalog_of_regime23 c₂
    have hR2 := (tL1_tL2_tR2_catalog c₁).2.2
    have hR2' := (tL1_tL2_tR2_catalog c₂).2.2
    cases c₁ <;> cases c₂ <;> dsimp only [regimeIdx] at hr1 hr2 <;> try contradiction
    all_goals
      dsimp only at hR1 hR1' hR2 hR2'
      rw [← hM, hR1, hR1', hR2] at h1
      rw [← hM, hR2, hR2', hR1] at h2
      exact ⟨by linear_combination -h1, by linear_combination -h2⟩
  rcases hp with ⟨rfl, rfl⟩
  have hs : s ≠ 0 := by simpa using hps
  cases c₁ <;> cases c₂ <;> dsimp only [regimeIdx] at hr1 hr2 <;> try contradiction
  all_goals
    try (repeat rw [cat_mat_a6] at h11f h11s h12f h12s h22f h22s)
    try (repeat rw [cat_mat_a7] at h11f h11s h12f h12s h22f h22s)
    try (repeat rw [cat_mat_a8] at h11f h11s h12f h12s h22f h22s)
    try (repeat rw [matA6_3_eq] at h11f h11s h12f h12s h22f h22s)
    try (repeat rw [matA7_3_eq] at h11f h11s h12f h12s h22f h22s)
    try (repeat rw [matA8_3_eq] at h11f h11s h12f h12s h22f h22s)
  · rename_i α₁ α₄ hα₄ α₁' α₄' hα₄'
    change α₁ = α₁' ∧ α₄ = α₄'
    have hq0 : q = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination -h12f : (α₄ * q) * s = 0)).resolve_right hs)).resolve_left hα₄
    subst hq0; have hs1 : s = 1 := by linear_combination h11s
    subst hs1; exact ⟨by linear_combination -h11f, by linear_combination -h22f⟩
  · rename_i α₁ α₄ hα₄ α₁' α₄'
    have hq0 : q = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination -h12f : (α₄ * q) * s = 0)).resolve_right hs)).resolve_left hα₄
    subst hq0; exact one_ne_zero (by linear_combination -h11s : (1 : F) = 0)
  · rename_i α₁ α₄ hα₄ β₁'
    exact hα₄ ((mul_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination -h22f : (α₄ * s) * s = 0)).resolve_right hs)).resolve_right hs)
  · rename_i α₁ α₄ α₁' α₄' hα₄'
    have hq0 : q = 0 := by
      rcases mul_eq_zero.mp ((mul_eq_zero.mp
        (by linear_combination -h12f : (α₄ * q) * s = 0)).resolve_right hs) with ha40 | hq0
      · exact False.elim (hα₄' (by linear_combination h22f + s ^ 2 * ha40))
      · exact hq0
    subst hq0; exact hs (by linear_combination h11s)
  · rename_i α₁ α₄ α₁' α₄'
    change α₁ = α₁' ∧ ∃ a : F, a ≠ 0 ∧ α₄' = a ^ 2 * α₄
    have ha4q : α₄ * q = 0 :=
      (mul_eq_zero.mp (by linear_combination -h12f : (α₄ * q) * s = 0)).resolve_right hs
    exact ⟨by linear_combination -h11f - q * ha4q, s, hs, by linear_combination h22f⟩
  · rename_i α₁ α₄ β₁'
    have ha40 : α₄ = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination -h22f : (α₄ * s) * s = 0)).resolve_right hs)).resolve_right hs
    exact one_ne_zero (by linear_combination h12f + (q * s) * ha40 : (1 : F) = 0)
  · exact hs (by linear_combination -h12f)
  · exact hs (by linear_combination -h12f)
  · rename_i β₁ β₁'
    change β₁ = β₁'
    have hs1 : s = 1 := by linear_combination -h12f
    subst hs1
    have hq0 : q = 0 := (mul_eq_zero.mp (by linear_combination -h11f : 2 * q = 0)).resolve_left
      (two_ne_zero_of_three_eq_zero h3)
    subst hq0; linear_combination -h11s

private theorem unique_a9_a9 (h3 : (3 : F) = 0) {β₁ β₁' : F} (hβ₁ : NoRootA9_3 β₁)
    (hiso : Nonempty (NonUnitalAlgEquiv F (StructConst2Alg (matA9_3 β₁))
      (StructConst2Alg (matA9_3 β₁')))) :
    β₁' = β₁ ∨ ∃ a : F, β₁' = beta1Prime3 β₁ a := by
  obtain ⟨e⟩ := hiso
  obtain ⟨p, q, r, s, hps, h11f, h11s, h12f, h12s, _, _, h22f, h22s⟩ :=
    (StructConst2Alg.nonempty_iso_iff_exists_gl2 (matA9_3 β₁) (matA9_3 β₁')).mp ⟨e⟩
  rw [matA9_3_eq, matA9_3_eq] at h11f h11s h12f h12s h22f h22s
  by_cases hr0 : r = 0
  · subst hr0
    have hp0 : p ≠ 0 := fun h ↦ hps (by simp [h])
    have hqp : q * (q - p) = 0 := by linear_combination -h11f - p * q * h3
    rcases mul_eq_zero.mp hqp with hq0 | hqp0
    · subst hq0
      have hs1 : s = 1 := (sub_eq_zero.mp ((mul_eq_zero.mp
        (by linear_combination h12f : p * (1 - s) = 0)).resolve_left hp0)).symm
      subst hs1; have hp1 : p = 1 := by linear_combination h22f
      subst hp1; left; linear_combination h11s
    · have hp_eq : p = q := (sub_eq_zero.mp hqp0).symm
      rw [hp_eq] at hps h11f h11s h12f h12s h22f hp0
      have hq0 : q ≠ 0 := hp0
      have hs1 : s = -1 := eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp
        (by linear_combination h12s : q * (1 + s) = 0)).resolve_left hq0)
      subst hs1; have hq1 : q = 1 := by linear_combination h22s - h3
      subst hq1; right; refine ⟨1, ?_⟩
      set D := β₁ * 1 ^ 2 + β₁ * 1 + 1
      have hD : D ≠ 0 := fun h ↦ by
        dsimp only [D] at h
        exact hβ₁ 1 (mul_eq_zero.mpr (Or.inl (mul_eq_zero.mpr (Or.inr h))))
      rw [beta1Prime3_eq]
      change β₁' = (β₁ ^ 2 * 1 ^ 3 + β₁ - 2) ^ 2 / D ^ 3
      field_simp [hD]; dsimp only [D]
      linear_combination (-h11s) * (2 * β₁ + 1) ^ 3 +
        (-3 * β₁ ^ 4 - 2 * β₁ ^ 3 + 3 * β₁ ^ 2 + 3 * β₁ - 1) * h3
  · have hq0 : q ≠ 0 := by
      intro hq0; subst hq0
      have hβ₁'0 : β₁' = 0 :=
        (mul_eq_zero.mp (by linear_combination h11f : β₁' * r = 0)).resolve_right hr0
      subst hβ₁'0
      have hβ₁0 : β₁ ≠ 0 := fun h ↦ hβ₁ 0 (by simp [h])
      have hp2 : p ^ 2 = 0 :=
        (mul_eq_zero.mp (by linear_combination -h11s : β₁ * p ^ 2 = 0)).resolve_left hβ₁0
      exact hps (by simp [eq_zero_of_pow_eq_zero hp2])
    obtain ⟨a, hp_eq⟩ : ∃ a : F, p = a * q := ⟨p / q, (div_mul_cancel₀ p hq0).symm⟩
    subst hp_eq
    set D := β₁ * a ^ 2 + β₁ * a + 1
    have hD : D ≠ 0 := fun h ↦ by
      dsimp only [D] at h
      exact hβ₁ a (mul_eq_zero.mpr (Or.inl (mul_eq_zero.mpr (Or.inr h))))
    have ha1 : 2 * a + 1 ≠ 0 := by
      intro ha1
      have ha : a = 1 := by linear_combination -ha1 + a * h3
      subst ha
      have hr2s : r = 1 - 2 * s := sub_eq_zero.mp ((mul_eq_zero.mp
        (by linear_combination -h12f : q * (r - (1 - 2 * s)) = 0)).resolve_left hq0)
      have hq1 : q = 1 := by rw [hr2s] at h22f; linear_combination h22f - s ^ 2 * h3
      subst hq1
      have hβ₁1 : β₁ = 1 := by
        have hβ'0 : β₁' = 0 :=
          (mul_eq_zero.mp (by linear_combination h11f + ha1 : β₁' * r = 0)).resolve_right hr0
        subst hβ'0; linear_combination -h11s
      subst hβ₁1; exact hβ₁ 1 (by simp)
    right; refine ⟨a, ?_⟩
    have h12f' : r = a * (1 - s) - s := sub_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination -h12f : q * (r - (a * (1 - s) - s)) = 0)).resolve_left hq0)
    have h12s' : 1 + s = β₁ * a * r := sub_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination h12s : q * (1 + s - β₁ * a * r) = 0)).resolve_left hq0)
    have hs_eq : s = (β₁ * a ^ 2 - 1) / D := by
      rw [h12f'] at h12s'; field_simp [hD]; dsimp only [D]; linear_combination h12s'
    have hr_eq : r = (2 * a + 1) / D := by
      rw [h12f', hs_eq]; field_simp [hD]; dsimp only [D]; ring
    have hq_eq : q = (β₁ ^ 2 * a ^ 3 + β₁ - 2) / D ^ 2 := by
      have hq' : q = s + β₁ * r ^ 2 - s ^ 2 := by linear_combination h22s
      rw [hq', hr_eq, hs_eq]; field_simp [hD]; dsimp only [D]
      linear_combination (β₁ * a + 2 * β₁ * a ^ 2) * h3
    have hβ₁'_eq : β₁' = q ^ 2 * D := by
      have h0 : β₁' * r = q ^ 2 * (2 * a + 1) := by linear_combination h11f
      rw [hr_eq] at h0
      have h0' : (2 * a + 1) * β₁' = (2 * a + 1) * (q ^ 2 * D) := by
        calc (2 * a + 1) * β₁' = (β₁' * ((2 * a + 1) / D)) * D := by field_simp [hD]
          _ = q ^ 2 * (2 * a + 1) * D := by rw [h0]
          _ = (2 * a + 1) * (q ^ 2 * D) := by ring
      exact mul_left_cancel₀ ha1 h0'
    rw [hβ₁'_eq, hq_eq, beta1Prime3_eq]
    change ((β₁ ^ 2 * a ^ 3 + β₁ - 2) / D ^ 2) ^ 2 * D = (β₁ ^ 2 * a ^ 3 + β₁ - 2) ^ 2 / D ^ 3
    field_simp [hD]

private theorem r_eq_zero_of_gl2Act_a4_zero {p q r s β : F} (hps : p * s - q * r ≠ 0)
    (hβ : β ≠ 0) (ha4 : (0 : F) = (p * s - q * r)⁻¹ * (0 * s ^ 3 - β * r ^ 3)) :
    r = 0 := by
  have h1 : β * r ^ 3 = 0 := by
    have h2 : (0 : F) = -(β * r ^ 3) := by
      calc (0 : F) = (p * s - q * r) * 0 := by ring
        _ = (p * s - q * r) * ((p * s - q * r)⁻¹ * (0 * s ^ 3 - β * r ^ 3)) := by rw [← ha4]
        _ = -(β * r ^ 3) := by field_simp [hps]; ring
    linear_combination h2
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h1).resolve_left hβ)

private theorem unique_regime4 (h3 : (3 : F) = 0) {c₁ c₂ : CatalogChar3 F}
    (hr1 : regimeIdx c₁ = 3) (hr2 : regimeIdx c₂ = 3)
    (hiso : Nonempty (NonUnitalAlgEquiv F (StructConst2Alg c₁.matrix)
      (StructConst2Alg c₂.matrix))) :
    EquivChar3 c₁ c₂ := by
  obtain ⟨e⟩ := hiso
  obtain ⟨p, q, r, s, hps, h11f, h11s, h12f, h12s, h21f, h21s, h22f, h22s⟩ :=
    (StructConst2Alg.nonempty_iso_iff_exists_gl2 c₁.matrix c₂.matrix).mp ⟨e⟩
  have hM := eq_gl2Act_of_gl2_eqs hps h11f h11s h12f h12s h21f h21s h22f h22s
  have htf1 : IsTraceFree c₁.matrix := (isTraceFree_catalog c₁).mpr hr1
  have hcub := noCubicRoot_iff_gl2Act h3 htf1 p q r s hps
  rw [← hM] at hcub
  have ha4_1 := gl2Act_a₄_of_isTraceFree h3 htf1 p q r s hps
  have hb1_1 := gl2Act_b₁_of_isTraceFree h3 htf1 p q r s hps
  rw [← hM] at ha4_1 hb1_1
  have ha9_10 : ∀ (β₁ : F), NoRootA9_3 β₁ → NoRootA10_3 β₁ :=
    fun _ h t ht ↦ h t (mul_eq_zero.mpr (Or.inl (mul_eq_zero.mpr (Or.inl ht))))
  have hno9 : ∀ (β₁ : F), NoRootA9_3 β₁ →
      ∀ x y : F, (x ≠ 0 ∨ y ≠ 0) → (matA9_3 β₁).b₁ * x ^ 3 - (matA9_3 β₁).a₄ * y ^ 3 ≠ 0 :=
    fun _ h ↦ matA9_noCubicRoot (ha9_10 _ h)
  cases c₁ <;> cases c₂ <;> dsimp only [regimeIdx] at hr1 hr2 <;> try contradiction
  · rename_i β₁ hβ₁ β₁' _; exact unique_a9_a9 h3 hβ₁ ⟨e⟩
  · rename_i β₁ hβ₁ δ hδ0 hδ; exact not_iso_a9_a10 hβ₁ hδ0 ⟨e⟩
  · rename_i β₁ hβ₁ _; exact not_noCubicRoot_of_a4_zero rfl (hcub.mp (hno9 _ hβ₁))
  · rename_i β₁ hβ₁; exact not_noCubicRoot_of_a4_zero rfl (hcub.mp (hno9 _ hβ₁))
  · rename_i β₁ hβ₁; exact not_noCubicRoot_of_a4_zero rfl (hcub.mp (hno9 _ hβ₁))
  · rename_i δ hδ0 hδ β₁ hβ₁; exact not_iso_a9_a10 hβ₁ hδ0 ⟨e.symm⟩
  · rename_i β₁ hβ₁0 _ β₁' _ _
    rw [cat_mat_a10, cat_mat_a10, matA10_3_eq, matA10_3_eq] at h11f h11s h12f h12s h22f h22s
    change ∃ a : F, a ≠ 0 ∧ (β₁' = a ^ 3 * β₁ ∨ β₁' = a ^ 3 * β₁⁻¹)
    have hpr : p * r = 0 :=
      (mul_eq_zero.mp (by linear_combination -h12s : β₁ * (p * r) = 0)).resolve_left hβ₁0
    have hqs : q * s = 0 := by linear_combination -h12f
    rcases mul_eq_zero.mp hqs with hq0 | hs0
    · subst hq0; have hp0 : p ≠ 0 := fun h ↦ hps (by simp [h])
      have hs0 : s ≠ 0 := fun h ↦ hps (by simp [h])
      have hr0 : r = 0 := (mul_eq_zero.mp hpr).resolve_left hp0
      subst hr0; refine ⟨s, hs0, Or.inl ?_⟩
      have hp_eq : p = s ^ 2 := by linear_combination h22f
      rw [hp_eq] at h11s
      exact sub_eq_zero.mp ((mul_eq_zero.mp
        (by linear_combination h11s : s * (β₁' - s ^ 3 * β₁) = 0)).resolve_left hs0)
    · subst hs0; have hq0 : q ≠ 0 := fun h ↦ hps (by simp [h])
      have hr0 : r ≠ 0 := fun h ↦ hps (by simp [h])
      have hp0 : p = 0 := (mul_eq_zero.mp hpr).resolve_right hr0
      subst hp0; refine ⟨β₁ * r, mul_ne_zero hβ₁0 hr0, Or.inr ?_⟩
      have hq_eq : q = β₁ * r ^ 2 := by linear_combination h22s
      rw [hq_eq] at h11f
      have h0 : r * (β₁' - (β₁ * r) ^ 3 * β₁⁻¹) = 0 := by
        field_simp [hβ₁0]; linear_combination h11f
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hr0)
  · rename_i δ _ hδ _; exact not_noCubicRoot_of_a4_zero rfl (hcub.mp (matA10_noCubicRoot hδ))
  · rename_i δ _ hδ; exact not_noCubicRoot_of_a4_zero rfl (hcub.mp (matA10_noCubicRoot hδ))
  · rename_i δ _ hδ; exact not_noCubicRoot_of_a4_zero rfl (hcub.mp (matA10_noCubicRoot hδ))
  · rename_i _ β₁ hβ₁; exact not_noCubicRoot_of_a4_zero rfl (hcub.mpr (hno9 _ hβ₁))
  · rename_i _ δ _ hδ; exact not_noCubicRoot_of_a4_zero rfl (hcub.mpr (matA10_noCubicRoot hδ))
  · rename_i β₁ β₁'
    rw [cat_mat_a11, cat_mat_a11, matA11_3_eq, matA11_3_eq] at h11f h11s h12f ha4_1 hb1_1
    change ∃ a : F, a ≠ 0 ∧ β₁' = a ^ 2 * β₁
    by_cases hβ₁ : β₁ = 0
    · subst hβ₁; have hβ₁' : β₁' = 0 := by linear_combination hb1_1
      exact ⟨1, one_ne_zero, by simp [hβ₁']⟩
    · have hr0 : r = 0 := r_eq_zero_of_gl2Act_a4_zero hps hβ₁ ha4_1
      subst hr0; have hp0 : p ≠ 0 := fun h ↦ hps (by simp [h])
      have hs1 : s = 1 := (sub_eq_zero.mp ((mul_eq_zero.mp
        (by linear_combination h12f : p * (1 - s) = 0)).resolve_left hp0)).symm
      subst hs1
      have hq0 : q = 0 := (mul_eq_zero.mp
        (by linear_combination -h11f : 2 * p * q = 0)).resolve_left
        (mul_ne_zero (two_ne_zero_of_three_eq_zero h3) hp0)
      subst hq0; exact ⟨p, hp0, by linear_combination h11s⟩
  · rename_i β₁
    rw [cat_mat_a11, cat_mat_a12, matA11_3_eq, matA12_3_eq] at h22s ha4_1 hb1_1
    by_cases hβ₁ : β₁ = 0
    · subst hβ₁; dsimp only at hb1_1; exact one_ne_zero (by linear_combination hb1_1 : (1 : F) = 0)
    · have hr0 : r = 0 := r_eq_zero_of_gl2Act_a4_zero hps hβ₁ ha4_1
      subst hr0
      exact hps (by simp [eq_zero_of_pow_eq_zero (by linear_combination h22s : s ^ 2 = 0)])
  · rename_i β₁
    rw [cat_mat_a11, cat_mat_a13, matA11_3_eq, matA13_3_eq] at h22s ha4_1 hb1_1
    by_cases hβ₁ : β₁ = 0
    · subst hβ₁; dsimp only at hb1_1; exact one_ne_zero (by linear_combination hb1_1 : (1 : F) = 0)
    · have hr0 : r = 0 := r_eq_zero_of_gl2Act_a4_zero hps hβ₁ ha4_1
      subst hr0
      exact hps (by simp [eq_zero_of_pow_eq_zero (by linear_combination h22s : s ^ 2 = 0)])
  · rename_i β₁ hβ₁; exact not_noCubicRoot_of_a4_zero rfl (hcub.mpr (hno9 _ hβ₁))
  · rename_i δ _ hδ; exact not_noCubicRoot_of_a4_zero rfl (hcub.mpr (matA10_noCubicRoot hδ))
  · rw [cat_mat_a12, cat_mat_a11, matA12_3_eq, matA11_3_eq] at h12f ha4_1
    have hr0 : r = 0 := r_eq_zero_of_gl2Act_a4_zero hps one_ne_zero ha4_1; subst hr0
    exact hps (by simp [(by linear_combination h12f : p = 0)])
  · trivial
  · rw [cat_mat_a12, cat_mat_a13, matA12_3_eq, matA13_3_eq] at h12s ha4_1
    have hr0 : r = 0 := r_eq_zero_of_gl2Act_a4_zero hps one_ne_zero ha4_1; subst hr0
    exact hps (by linear_combination h12s : p * s - q * 0 = 0)
  · rename_i β₁ hβ₁; exact not_noCubicRoot_of_a4_zero rfl (hcub.mpr (hno9 _ hβ₁))
  · rename_i δ _ hδ; exact not_noCubicRoot_of_a4_zero rfl (hcub.mpr (matA10_noCubicRoot hδ))
  · rw [cat_mat_a13, cat_mat_a11, matA13_3_eq, matA11_3_eq] at h12f h12s
    have hp0 : p = 0 := by linear_combination h12f
    subst hp0; exact hps (by simp [(by linear_combination h12s : q = 0)])
  · rw [cat_mat_a13, cat_mat_a12, matA13_3_eq, matA12_3_eq] at h12f h12s
    have hr0 : r = 0 := by linear_combination -h12f
    subst hr0; exact hps (by simp [(by linear_combination -h12s : s = 0)])
  · trivial

end Helpers

/-! ### 4. Main classification theorems (Theorem 3) -/

section Main

/-- **Theorem 3:** Complete normal-form classification of two-dimensional
non-trivial algebras over an arbitrary field `F` of characteristic $3$ (`(3 : F) = 0`).
Every two-dimensional non-trivial `F`-algebra `A` is isomorphic to `StructConst2Alg c.matrix`
for some catalog entry `c : CatalogChar3 F`, and two entries represent isomorphic algebras if and
only if they are related by `EquivChar3`. -/
theorem classification_char_eq_three {F : Type*} [Field F] (h3 : (3 : F) = 0)
    (A : Type*) [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    (hdim : Module.finrank F A = 2)
    (hnontriv : ∃ x y : A, x * y ≠ 0) :
    (∃ c : CatalogChar3 F,
      Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg c.matrix))) ∧
    (∀ c₁ c₂ : CatalogChar3 F,
      Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg c₁.matrix)) →
      Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg c₂.matrix)) →
      EquivChar3 c₁ c₂) := by
  constructor
  · obtain ⟨M, ⟨e⟩⟩ := StructConst2Alg.exists_iso_of_finrank_eq_two (F := F) hdim
    have hM : M ≠ 0 := by
      rw [← StructConst2Alg.nontrivialMul_iff]
      obtain ⟨x, y, hxy⟩ := hnontriv
      refine ⟨e x, e y, ?_⟩
      rw [← map_mul]; intro h0
      exact hxy (e.injective (h0.trans (map_zero e).symm))
    have hex : ∃ c : CatalogChar3 F,
        Nonempty (NonUnitalAlgEquiv F (StructConst2Alg M) (StructConst2Alg c.matrix)) := by
      by_cases hdet : tL1 M * tR2 M - tL2 M * tR1 M ≠ 0
      · exact exists_regime1 hdet
      · push Not at hdet; by_cases hL : tL1 M ≠ 0 ∨ tL2 M ≠ 0
        · exact exists_regime2 h3 hL hdet
        · push Not at hL; by_cases hR : tR1 M ≠ 0 ∨ tR2 M ≠ 0
          · exact exists_regime3 h3 hL.1 hL.2 hR
          · push Not at hR; exact exists_regime4 h3 ⟨hL.1, hL.2, hR.1, hR.2⟩ hM
    obtain ⟨c, ⟨e'⟩⟩ := hex; exact ⟨c, ⟨e.trans e'⟩⟩
  · intro c₁ c₂ ⟨e₁⟩ ⟨e₂⟩
    have hiso : Nonempty (NonUnitalAlgEquiv F (StructConst2Alg c₁.matrix)
        (StructConst2Alg c₂.matrix)) := ⟨e₁.symm.trans e₂⟩
    have hr := regimeIdx_eq_of_iso hiso
    obtain ⟨e⟩ := hiso
    obtain ⟨p, q, r, s, hps, h11f, h11s, h12f, h12s, h21f, h21s, h22f, h22s⟩ :=
      (StructConst2Alg.nonempty_iso_iff_exists_gl2 c₁.matrix c₂.matrix).mp ⟨e⟩
    have hM := eq_gl2Act_of_gl2_eqs hps h11f h11s h12f h12s h21f h21s h22f h22s
    cases c₁ with
    | a1 α₁ α₂ α₄ β₁ =>
      cases c₂ with
      | a1 α₁' α₂' α₄' β₁' =>
        rw [cat_mat_a1, cat_mat_a1, matA1_3_eq, matA1_3_eq] at h11f h11s h12f h12s h22f h22s
        change α₁ = α₁' ∧ α₂ = α₂' ∧ α₄ = α₄' ∧ β₁ = β₁'
        have hp : p = 1 ∧ r = 0 := by
          have h1 := tL1_gl2Act (matA1_3 α₁ α₂ α₄ β₁) p q r s hps
          have h2 := tL2_gl2Act (matA1_3 α₁ α₂ α₄ β₁) p q r s hps
          rw [cat_mat_a1, cat_mat_a1] at hM
          rw [← hM, matA1_3_eq, matA1_3_eq] at h1 h2
          dsimp only [tL1, tL2] at h1 h2
          exact ⟨by linear_combination -h1, by linear_combination -h2⟩
        rcases hp with ⟨rfl, rfl⟩
        have hq : q = 0 ∧ s = 1 := by
          have h1 := tR1_gl2Act (matA1_3 α₁ α₂ α₄ β₁) 1 q 0 s hps
          have h2 := tR2_gl2Act (matA1_3 α₁ α₂ α₄ β₁) 1 q 0 s hps
          rw [cat_mat_a1, cat_mat_a1] at hM
          rw [← hM, matA1_3_eq, matA1_3_eq] at h1 h2
          dsimp only [tR1, tR2] at h1 h2
          exact ⟨by linear_combination -h1, by linear_combination -h2⟩
        rcases hq with ⟨rfl, rfl⟩
        exact ⟨by linear_combination -h11f, by linear_combination -h12f,
          by linear_combination -h22f, by linear_combination -h11s⟩
      | _ => simp [regimeIdx] at hr
    | a2 _ _ _ _ | a3 _ _ _ | a4 _ _ | a5 _ =>
      exact unique_regime2 h3 rfl hr.symm ⟨e⟩
    | a6 _ _ _ | a7 _ _ | a8 _ =>
      exact unique_regime3 h3 rfl hr.symm ⟨e⟩
    | a9 _ _ | a10 _ _ _ | a11 _ | a12 | a13 =>
      exact unique_regime4 h3 rfl hr.symm ⟨e⟩

/-- **Quotient formulation of Theorem 3:** Every two-dimensional non-trivial
algebra `A` over a field `F` with `(3 : F) = 0` determines a unique equivalence class in
`Quot (@EquivChar3 F _)`. -/
theorem classification_char_eq_three_quot {F : Type*} [Field F] (h3 : (3 : F) = 0)
    (A : Type*) [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    (hdim : Module.finrank F A = 2)
    (hnontriv : ∃ x y : A, x * y ≠ 0) :
    ∃! cl : Quot (@EquivChar3 F _),
      Quot.lift
        (fun c : CatalogChar3 F ↦ Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg c.matrix)))
        (fun _ _ h ↦ propext
          ⟨fun ⟨e⟩ ↦ let ⟨e'⟩ := EquivChar3.nonempty_iso h3 h; ⟨e.trans e'⟩,
           fun ⟨e⟩ ↦ let ⟨e'⟩ := EquivChar3.nonempty_iso h3 h; ⟨e.trans e'.symm⟩⟩) cl := by
  obtain ⟨⟨c, hc⟩, huniq⟩ := classification_char_eq_three h3 A hdim hnontriv
  refine ⟨Quot.mk _ c, hc, ?_⟩
  intro cl; exact Quot.inductionOn cl fun c' hcl ↦ Quot.sound (huniq c' c hcl hc)

end Main

end Papers.arxiv_2304_00491
