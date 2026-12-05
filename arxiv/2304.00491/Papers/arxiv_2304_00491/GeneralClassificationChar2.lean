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
import Mathlib.Tactic.Tauto

/-!
# Complete Classification of Two-Dimensional Algebras in Characteristic 2

Formalizes Theorem 2 of Asrorov–Bekbaev–Rakhimov (`arXiv:2304.00491v3`),
classifying every non-trivial two-dimensional nonassociative algebra over an arbitrary field `F`
with `(2 : F) = 0` up to non-unital algebra isomorphism into the fourteen canonical families of
`CatalogChar2 F` (`A_{1,2}` through `A_{12,2}`), together with the exact parameter equivalence
classes.

## Main declarations

- `Papers.arxiv_2304_00491.classification_char_eq_two`: existence and uniqueness up to parameter
  equivalence of a canonical normal form in `CatalogChar2 F` for every non-trivial two-dimensional
  algebra over a field `F` of characteristic `2`.
- `Papers.arxiv_2304_00491.classification_char_eq_two_quot`: quotient-class uniqueness corollary.
-/

public section

namespace Papers.arxiv_2304_00491

open NonAssocRing

section Helpers

variable {F : Type*} [Field F]

/-- The eight quadratic change-of-basis equations relating structure constant matrices `M` and
`M'` under the basis change `e₁' = (p, q)`, `e₂' = (r, s)`. -/
private def IsGL2Transform (M M' : StructConst2 F) (p q r s : F) : Prop :=
  M'.a₁ * p + M'.b₁ * r = M.a₁ * p * p + (M.a₂ + M.a₃) * p * q + M.a₄ * q * q ∧
  M'.a₁ * q + M'.b₁ * s = M.b₁ * p * p + (M.b₂ + M.b₃) * p * q + M.b₄ * q * q ∧
  M'.a₂ * p + M'.b₂ * r = M.a₁ * p * r + M.a₂ * p * s + M.a₃ * q * r + M.a₄ * q * s ∧
  M'.a₂ * q + M'.b₂ * s = M.b₁ * p * r + M.b₂ * p * s + M.b₃ * q * r + M.b₄ * q * s ∧
  M'.a₃ * p + M'.b₃ * r = M.a₁ * r * p + M.a₂ * r * q + M.a₃ * s * p + M.a₄ * s * q ∧
  M'.a₃ * q + M'.b₃ * s = M.b₁ * r * p + M.b₂ * r * q + M.b₃ * s * p + M.b₄ * s * q ∧
  M'.a₄ * p + M'.b₄ * r = M.a₁ * r * r + (M.a₂ + M.a₃) * r * s + M.a₄ * s * s ∧
  M'.a₄ * q + M'.b₄ * s = M.b₁ * r * r + (M.b₂ + M.b₃) * r * s + M.b₄ * s * s

private abbrev IsoMat (M M' : StructConst2 F) : Prop :=
  Nonempty (NonUnitalAlgEquiv F (StructConst2Alg M) (StructConst2Alg M'))

private lemma isoMat_symm {M M' : StructConst2 F} (h : IsoMat M M') : IsoMat M' M := by
  rcases h with ⟨e⟩
  exact ⟨e.symm⟩

private lemma isoMat_trans {M₁ M₂ M₃ : StructConst2 F}
    (h₁ : IsoMat M₁ M₂) (h₂ : IsoMat M₂ M₃) : IsoMat M₁ M₃ := by
  rcases h₁ with ⟨e₁⟩
  rcases h₂ with ⟨e₂⟩
  exact ⟨e₁.trans e₂⟩

private lemma isoMat_iff_exists_gl2 (M M' : StructConst2 F) :
    IsoMat M M' ↔ ∃ p q r s : F, p * s - q * r ≠ 0 ∧ IsGL2Transform M M' p q r s := by
  dsimp only [IsoMat]
  rw [StructConst2Alg.nonempty_iso_iff_exists_gl2]
  simp only [IsGL2Transform]

private lemma isoMat_of_gl2 {M M' : StructConst2 F} {p q r s : F}
    (hdet : p * s - q * r ≠ 0) (ht : IsGL2Transform M M' p q r s) : IsoMat M M' :=
  (isoMat_iff_exists_gl2 M M').mpr ⟨p, q, r, s, hdet, ht⟩

private lemma isoMat_ne_zero {M M' : StructConst2 F} (hiso : IsoMat M M') (hM : M ≠ 0) :
    M' ≠ 0 := by
  rw [← StructConst2Alg.nontrivialMul_iff] at hM ⊢
  rcases hiso with ⟨e⟩
  rcases hM with ⟨x, y, hxy⟩
  refine ⟨e x, e y, fun h0 ↦ hxy (e.injective ?_)⟩
  rw [map_mul, map_zero]
  exact h0

/-- Explicit structure constant matrix obtained from `M` under the change of basis
`e₁' = (p, q)`, `e₂' = (r, s)` when `p * s - q * r ≠ 0`. -/
private def gl2Transform (M : StructConst2 F) (p q r s : F) : StructConst2 F :=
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
    b₁ := d * (-q * u11 + p * v11)
    a₂ := d * (s * u12 - r * v12)
    b₂ := d * (-q * u12 + p * v12)
    a₃ := d * (s * u21 - r * v21)
    b₃ := d * (-q * u21 + p * v21)
    a₄ := d * (s * u22 - r * v22)
    b₄ := d * (-q * u22 + p * v22) }

private lemma isGL2Transform_gl2Transform (M : StructConst2 F) {p q r s : F}
    (hdet : p * s - q * r ≠ 0) : IsGL2Transform M (gl2Transform M p q r s) p q r s := by
  dsimp only [IsGL2Transform, gl2Transform]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · field_simp [hdet]
    ring

private lemma isoMat_gl2Transform (M : StructConst2 F) {p q r s : F}
    (hdet : p * s - q * r ≠ 0) : IsoMat M (gl2Transform M p q r s) :=
  isoMat_of_gl2 hdet (isGL2Transform_gl2Transform M hdet)

/-- First coordinate of the left-multiplication trace form `ℓ_L`. -/
private def l1 (M : StructConst2 F) : F := M.a₁ + M.b₃

/-- Second coordinate of the left-multiplication trace form `ℓ_L`. -/
private def l2 (M : StructConst2 F) : F := M.a₂ + M.b₄

/-- First coordinate of the right-multiplication trace form `ℓ_R`. -/
private def r1 (M : StructConst2 F) : F := M.a₁ + M.b₂

/-- Second coordinate of the right-multiplication trace form `ℓ_R`. -/
private def r2 (M : StructConst2 F) : F := M.a₃ + M.b₄

/-- Determinant of the pair `(ℓ_L, ℓ_R)`. -/
private def traceDet (M : StructConst2 F) : F := l1 M * r2 M - l2 M * r1 M

private lemma l1_of_gl2 {M M' : StructConst2 F} {p q r s : F}
    (hdet : p * s - q * r ≠ 0) (ht : IsGL2Transform M M' p q r s) :
    l1 M' = l1 M * p + l2 M * q := by
  rcases ht with ⟨h1, h2, _, _, h5, h6, _, _⟩
  apply mul_left_cancel₀ hdet
  dsimp only [l1, l2]
  linear_combination s * h1 - r * h2 - q * h5 + p * h6

private lemma l2_of_gl2 {M M' : StructConst2 F} {p q r s : F}
    (hdet : p * s - q * r ≠ 0) (ht : IsGL2Transform M M' p q r s) :
    l2 M' = l1 M * r + l2 M * s := by
  rcases ht with ⟨_, _, h3, h4, _, _, h7, h8⟩
  apply mul_left_cancel₀ hdet
  dsimp only [l1, l2]
  linear_combination s * h3 - r * h4 - q * h7 + p * h8

private lemma r1_of_gl2 {M M' : StructConst2 F} {p q r s : F}
    (hdet : p * s - q * r ≠ 0) (ht : IsGL2Transform M M' p q r s) :
    r1 M' = r1 M * p + r2 M * q := by
  rcases ht with ⟨h1, h2, h3, h4, _, _, _, _⟩
  apply mul_left_cancel₀ hdet
  dsimp only [r1, r2]
  linear_combination s * h1 - r * h2 - q * h3 + p * h4

private lemma r2_of_gl2 {M M' : StructConst2 F} {p q r s : F}
    (hdet : p * s - q * r ≠ 0) (ht : IsGL2Transform M M' p q r s) :
    r2 M' = r1 M * r + r2 M * s := by
  rcases ht with ⟨_, _, _, _, h5, h6, h7, h8⟩
  apply mul_left_cancel₀ hdet
  dsimp only [r1, r2]
  linear_combination s * h5 - r * h6 - q * h7 + p * h8

private lemma traceDet_of_gl2 {M M' : StructConst2 F} {p q r s : F}
    (hdet : p * s - q * r ≠ 0) (ht : IsGL2Transform M M' p q r s) :
    traceDet M' = (p * s - q * r) * traceDet M := by
  dsimp only [traceDet]
  rw [l1_of_gl2 hdet ht, l2_of_gl2 hdet ht, r1_of_gl2 hdet ht, r2_of_gl2 hdet ht]
  ring

private lemma trace_zero_of_gl2 {M M' : StructConst2 F} {p q r s : F}
    (hdet : p * s - q * r ≠ 0) (ht : IsGL2Transform M M' p q r s)
    (hl : l1 M = 0 ∧ l2 M = 0 ∧ r1 M = 0 ∧ r2 M = 0) :
    l1 M' = 0 ∧ l2 M' = 0 ∧ r1 M' = 0 ∧ r2 M' = 0 := by
  rcases hl with ⟨hl1, hl2, hr1, hr2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [l1_of_gl2 hdet ht, hl1, hl2]; ring
  · rw [l2_of_gl2 hdet ht, hl1, hl2]; ring
  · rw [r1_of_gl2 hdet ht, hr1, hr2]; ring
  · rw [r2_of_gl2 hdet ht, hr1, hr2]; ring

/-- Binary cubic form `b₁ x³ + a₁ x² y + a₂ x y² + a₄ y³` in the commutative regime. -/
private def cubic (M : StructConst2 F) (x y : F) : F :=
  M.b₁ * x ^ 3 + M.a₁ * x ^ 2 * y + M.a₂ * x * y ^ 2 + M.a₄ * y ^ 3

private lemma cubic_of_gl2 (h2 : (2 : F) = 0) {M M' : StructConst2 F} {p q r s : F}
    (hdet : p * s - q * r ≠ 0) (ht : IsGL2Transform M M' p q r s)
    (hl : l1 M = 0 ∧ l2 M = 0 ∧ r1 M = 0 ∧ r2 M = 0) (u v : F) :
    cubic M (p * u + r * v) (q * u + s * v) = (p * s - q * r) * cubic M' u v := by
  obtain ⟨hl1', hl2', hr1', hr2'⟩ := trace_zero_of_gl2 hdet ht hl
  rcases hl with ⟨hl1, hl2, hr1, hr2⟩
  rcases ht with ⟨e1, e2, e3, e4, -, -, e7, e8⟩
  dsimp only [l1, l2, r1, r2] at hl1 hl2 hr1 hr2 hl1' hl2' hr1' hr2'
  dsimp only [cubic]
  have hb3 : M.b₃ = M.a₁ := by linear_combination hl1 - M.a₁ * h2
  have hb2 : M.b₂ = M.a₁ := by linear_combination hr1 - M.a₁ * h2
  have hb4 : M.b₄ = M.a₂ := by linear_combination hl2 - M.a₂ * h2
  have ha3 : M.a₃ = M.a₂ := by linear_combination hr2 - hb4 - M.a₂ * h2
  have hb3' : M'.b₃ = M'.a₁ := by linear_combination hl1' - M'.a₁ * h2
  have hb2' : M'.b₂ = M'.a₁ := by linear_combination hr1' - M'.a₁ * h2
  have hb4' : M'.b₄ = M'.a₂ := by linear_combination hl2' - M'.a₂ * h2
  have ha3' : M'.a₃ = M'.a₂ := by linear_combination hr2' - hb4' - M'.a₂ * h2
  rw [hb2'] at e3 e4
  rw [hb4'] at e7 e8
  rw [ha3] at e1 e3 e7
  rw [hb2, hb3, hb4] at e2 e4 e8
  linear_combination
    q * u ^ 3 * e1 - p * u ^ 3 * e2 +
    (q * u ^ 2 * v - s * u * v ^ 2) * e3 +
    (-p * u ^ 2 * v + r * u * v ^ 2) * e4 -
    s * v ^ 3 * e7 + r * v ^ 3 * e8 +
    (M.b₁ * (p ^ 2 * r * u ^ 2 * v + 2 * p * r ^ 2 * u * v ^ 2 + r ^ 3 * v ^ 3) +
     M.a₁ * (p * q * r * u ^ 2 * v + (p * r * s + q * r ^ 2) * u * v ^ 2 + r ^ 2 * s * v ^ 3) +
     M.a₂ * (p * q ^ 2 * u ^ 3 + (p * q * s + q ^ 2 * r) * u ^ 2 * v + q * r * s * u * v ^ 2) +
     M.a₄ * (q ^ 3 * u ^ 3 + 2 * q ^ 2 * s * u ^ 2 * v + q * s ^ 2 * u * v ^ 2)) * h2

private lemma hasNonzeroRoot_of_isoMat (h2 : (2 : F) = 0) {M M' : StructConst2 F}
    (hiso : IsoMat M M') (hl : l1 M = 0 ∧ l2 M = 0 ∧ r1 M = 0 ∧ r2 M = 0)
    (hroot : ∃ x y : F, (x ≠ 0 ∨ y ≠ 0) ∧ cubic M x y = 0) :
    ∃ u v : F, (u ≠ 0 ∨ v ≠ 0) ∧ cubic M' u v = 0 := by
  rw [isoMat_iff_exists_gl2] at hiso
  rcases hiso with ⟨p, q, r, s, hdet, ht⟩
  rcases hroot with ⟨x, y, hxy, hcub⟩
  obtain ⟨d, hd⟩ : ∃ d : F, d * (p * s - q * r) = 1 := ⟨(p * s - q * r)⁻¹, inv_mul_cancel₀ hdet⟩
  let u := d * (s * x - r * y)
  let v := d * (-q * x + p * y)
  have hpu : p * u + r * v = x := by dsimp only [u, v]; linear_combination x * hd
  have hqv : q * u + s * v = y := by dsimp only [u, v]; linear_combination y * hd
  refine ⟨u, v, ?_, ?_⟩
  · by_contra! huv
    rcases huv with ⟨hu0, hv0⟩
    simp [hu0, hv0] at hpu hqv
    rcases hxy with hx | hy
    · exact hx hpu.symm
    · exact hy hqv.symm
  · have h1 := cubic_of_gl2 h2 hdet ht hl u v
    rw [hpu, hqv, hcub] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hdet

/-! ### Existence of canonical normal forms -/

/-- Regime 1: `ℓ_L` and `ℓ_R` are linearly independent (`traceDet M ≠ 0`), reducing to `A_{1,2}`. -/
private lemma exists_of_traceDet_ne_zero (h2 : (2 : F) = 0) {M : StructConst2 F}
    (hD : traceDet M ≠ 0) : ∃ c : CatalogChar2 F, IsoMat M c.matrix := by
  let D := traceDet M
  let p := r2 M / D
  let q := -r1 M / D
  let r := -l2 M / D
  let s := l1 M / D
  have hD_eq : l1 M * r2 M - l2 M * r1 M = D := rfl
  have hdet : p * s - q * r ≠ 0 := by
    intro h0
    apply one_ne_zero (α := F)
    calc
      (1 : F) = D / D := (div_self hD).symm
      _ = (l1 M * r2 M - l2 M * r1 M) / D := by rw [hD_eq]
      _ = ((p * s - q * r) * D) := by
        dsimp only [p, q, r, s]
        field_simp [hD]
      _ = 0 := by rw [h0, zero_mul]
  let M' := gl2Transform M p q r s
  have ht := isGL2Transform_gl2Transform M hdet
  have hl1 : l1 M' = 1 := by
    rw [l1_of_gl2 hdet ht]
    dsimp only [p, q]
    calc
      l1 M * (r2 M / D) + l2 M * (-r1 M / D) = (l1 M * r2 M - l2 M * r1 M) / D := by ring
      _ = D / D := by rw [hD_eq]
      _ = 1 := div_self hD
  have hl2 : l2 M' = 0 := by
    rw [l2_of_gl2 hdet ht]; dsimp only [r, s]; ring
  have hr1 : r1 M' = 0 := by
    rw [r1_of_gl2 hdet ht]; dsimp only [p, q]; ring
  have hr2 : r2 M' = 1 := by
    rw [r2_of_gl2 hdet ht]
    dsimp only [r, s]
    calc
      r1 M * (-l2 M / D) + r2 M * (l1 M / D) = (l1 M * r2 M - l2 M * r1 M) / D := by ring
      _ = D / D := by rw [hD_eq]
      _ = 1 := div_self hD
  dsimp only [l1, l2, r1, r2] at hl1 hl2 hr1 hr2
  have hb3 : M'.b₃ = 1 + M'.a₁ := by linear_combination hl1 - M'.a₁ * h2
  have hb4 : M'.b₄ = M'.a₂ := by linear_combination hl2 - M'.a₂ * h2
  have hb2 : M'.b₂ = M'.a₁ := by linear_combination hr1 - M'.a₁ * h2
  have ha3 : M'.a₃ = 1 + M'.a₂ := by linear_combination hr2 - hb4 - M'.a₂ * h2
  have hmat : M' = ⟨M'.a₁, M'.a₂, 1 + M'.a₂, M'.a₄, M'.b₁, M'.a₁, 1 + M'.a₁, M'.a₂⟩ := by
    ext <;> (first | rfl | exact hb2 | exact hb3 | exact hb4 | exact ha3)
  refine ⟨.a1 M'.a₁ M'.a₂ M'.a₄ M'.b₁, ?_⟩
  change IsoMat M ⟨M'.a₁, M'.a₂, 1 + M'.a₂, M'.a₄, M'.b₁, M'.a₁, 1 + M'.a₁, M'.a₂⟩
  exact hmat ▸ isoMat_gl2Transform M hdet

private lemma normalize_l_vec {M : StructConst2 F} (hl : l1 M ≠ 0 ∨ l2 M ≠ 0) :
    ∃ M' : StructConst2 F, IsoMat M M' ∧ l1 M' = 1 ∧ l2 M' = 0 := by
  by_cases hl1 : l1 M ≠ 0
  · have hdet : (l1 M)⁻¹ * l1 M - 0 * (-l2 M) ≠ 0 := by
      rw [inv_mul_cancel₀ hl1, zero_mul, sub_zero]; exact one_ne_zero
    have ht := isGL2Transform_gl2Transform M hdet
    refine ⟨gl2Transform M (l1 M)⁻¹ 0 (-l2 M) (l1 M), isoMat_gl2Transform M hdet, ?_, ?_⟩
    · rw [l1_of_gl2 hdet ht, mul_zero, add_zero, mul_inv_cancel₀ hl1]
    · rw [l2_of_gl2 hdet ht]; ring
  · push Not at hl1
    have hl2 : l2 M ≠ 0 := hl.resolve_left (not_not.mpr hl1)
    have hdet : (0 : F) * 0 - (l2 M)⁻¹ * 1 ≠ 0 := by simp [hl2]
    have ht := isGL2Transform_gl2Transform M hdet
    refine ⟨gl2Transform M 0 (l2 M)⁻¹ 1 0, isoMat_gl2Transform M hdet, ?_, ?_⟩
    · rw [l1_of_gl2 hdet ht, hl1, zero_mul, zero_add, mul_inv_cancel₀ hl2]
    · rw [l2_of_gl2 hdet ht, hl1]; ring

/-- Regime 2: `ℓ_L ≠ 0` and `ℓ_R = μ • ℓ_L`, reducing to `A_{2,2}`, `A_{3,2}`, or `A_{4,2}`. -/
private lemma exists_of_l_ne_zero (h2 : (2 : F) = 0) {M : StructConst2 F}
    (hD : traceDet M = 0) (hl : l1 M ≠ 0 ∨ l2 M ≠ 0) :
    ∃ c : CatalogChar2 F, IsoMat M c.matrix := by
  have h11 : (1 : F) + 1 = 0 := by rw [one_add_one_eq_two, h2]
  have h4 : (4 : F) = 0 := by linear_combination 2 * h2
  have h6 : (6 : F) = 0 := by linear_combination 3 * h2
  obtain ⟨M₁, hM₁, hl1, hl2⟩ := normalize_l_vec hl
  have hD₁ : traceDet M₁ = 0 := by
    rw [isoMat_iff_exists_gl2] at hM₁
    rcases hM₁ with ⟨p, q, r, s, hdet, ht⟩
    rw [traceDet_of_gl2 hdet ht, hD, mul_zero]
  have hr2 : r2 M₁ = 0 := by
    dsimp only [traceDet] at hD₁; rw [hl1, hl2] at hD₁; linear_combination hD₁
  dsimp only [l1, l2, r2] at hl1 hl2 hr2
  have hb3 : M₁.b₃ = 1 + M₁.a₁ := by linear_combination hl1 - M₁.a₁ * h2
  have hb4 : M₁.b₄ = M₁.a₂ := by linear_combination hl2 - M₁.a₂ * h2
  have ha3 : M₁.a₃ = M₁.a₂ := by linear_combination hr2 - hb4 - M₁.a₂ * h2
  by_cases ha4 : M₁.a₄ ≠ 0
  · let c := M₁.a₂ * M₁.a₄⁻¹
    have hdet2 : (1 : F) * 1 - c * 0 ≠ 0 := by simp
    let M₂ := gl2Transform M₁ 1 c 0 1
    have hM₂ : IsoMat M M₂ := isoMat_trans hM₁ (isoMat_gl2Transform M₁ hdet2)
    have hM₂_fields :
        M₂.a₂ = 0 ∧ M₂.a₃ = 0 ∧ M₂.a₄ = M₁.a₄ ∧ M₂.b₃ = 1 + M₂.a₁ ∧ M₂.b₄ = 0 := by
      dsimp only [M₂, gl2Transform, c]
      rw [ha3, hb3, hb4]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · field_simp [ha4]; rw [← sub_eq_zero]; ring_nf; simp [h2]
      · field_simp [ha4]; rw [← sub_eq_zero]; ring_nf; simp [h2]
      · field_simp [ha4]; ring
      · field_simp [ha4]; rw [← sub_eq_zero]; ring_nf; simp [h4]
      · field_simp [ha4]; ring
    rcases hM₂_fields with ⟨ha2', ha3', ha4', hb3', hb4'⟩
    by_cases hb1 : M₂.b₁ = 0
    · have hmat : M₂ = ⟨M₂.a₁, 0, 0, M₁.a₄, 0, M₂.b₂, 1 + M₂.a₁, 0⟩ := by
        ext <;> simp only [ha2', ha3', ha4', hb1, hb3', hb4']
      refine ⟨.a3 M₂.a₁ M₁.a₄ M₂.b₂, ?_⟩
      change IsoMat M ⟨M₂.a₁, 0, 0, M₁.a₄, 0, M₂.b₂, 1 + M₂.a₁, 0⟩
      exact hmat ▸ hM₂
    · have hdet3 : (1 : F) * M₂.b₁ - 0 * 0 ≠ 0 := by simpa using hb1
      let M₃ := gl2Transform M₂ 1 0 0 M₂.b₁
      have hM₃ : IsoMat M M₃ := isoMat_trans hM₂ (isoMat_gl2Transform M₂ hdet3)
      have hmat : M₃ = ⟨M₂.a₁, 0, 0, M₂.b₁ ^ 2 * M₁.a₄, 1, M₂.b₂, 1 + M₂.a₁, 0⟩ := by
        dsimp only [M₃, gl2Transform]
        ext <;> simp only [ha2', ha3', ha4', hb3', hb4'] <;> · field_simp [hb1]; ring
      refine ⟨.a2 M₂.a₁ (M₂.b₁ ^ 2 * M₁.a₄) M₂.b₂ (mul_ne_zero (pow_ne_zero 2 hb1) ha4), ?_⟩
      change IsoMat M ⟨M₂.a₁, 0, 0, M₂.b₁ ^ 2 * M₁.a₄, 1, M₂.b₂, 1 + M₂.a₁, 0⟩
      exact hmat ▸ hM₃
  · push Not at ha4
    by_cases ha2 : M₁.a₂ ≠ 0
    · have hdet2 : (1 : F) * M₁.a₂⁻¹ - 0 * 0 ≠ 0 := by simpa using ha2
      let M₂ := gl2Transform M₁ 1 0 0 M₁.a₂⁻¹
      have hM₂ : IsoMat M M₂ := isoMat_trans hM₁ (isoMat_gl2Transform M₁ hdet2)
      have hmat : M₂ = ⟨M₁.a₁, 1, 1, 0, M₁.a₂ * M₁.b₁, M₁.b₂, 1 + M₁.a₁, 1⟩ := by
        dsimp only [M₂, gl2Transform]
        ext <;> simp only [ha3, ha4, hb3, hb4] <;> · field_simp [ha2]; ring
      refine ⟨.a4 M₁.a₁ (M₁.a₂ * M₁.b₁) M₁.b₂, ?_⟩
      change IsoMat M ⟨M₁.a₁, 1, 1, 0, M₁.a₂ * M₁.b₁, M₁.b₂, 1 + M₁.a₁, 1⟩
      exact hmat ▸ hM₂
    · push Not at ha2
      by_cases hb1 : M₁.b₁ = 0
      · have hmat : M₁ = ⟨M₁.a₁, 0, 0, 0, 0, M₁.b₂, 1 + M₁.a₁, 0⟩ := by
          ext <;> simp only [ha2, ha3, ha4, hb1, hb3, hb4]
        refine ⟨.a3 M₁.a₁ 0 M₁.b₂, ?_⟩
        change IsoMat M ⟨M₁.a₁, 0, 0, 0, 0, M₁.b₂, 1 + M₁.a₁, 0⟩
        exact hmat ▸ hM₁
      · by_cases hb2 : M₁.b₂ = 1
        · have hdet2 : (1 : F) * M₁.b₁ - 0 * 0 ≠ 0 := by simpa using hb1
          let M₂ := gl2Transform M₁ 1 0 0 M₁.b₁
          have hM₂ : IsoMat M M₂ := isoMat_trans hM₁ (isoMat_gl2Transform M₁ hdet2)
          have hmat : M₂ = ⟨M₁.a₁, 0, 0, 0, 1, 1, 1 + M₁.a₁, 0⟩ := by
            dsimp only [M₂, gl2Transform]
            ext <;> simp only [ha2, ha3, ha4, hb2, hb3, hb4] <;> · field_simp [hb1]; ring
          refine ⟨.a2Zero M₁.a₁, ?_⟩
          change IsoMat M ⟨M₁.a₁, 0, 0, 0, 1, 1, 1 + M₁.a₁, 0⟩
          exact hmat ▸ hM₂
        · have h1b2 : 1 + M₁.b₂ ≠ 0 := fun h ↦ hb2 (by linear_combination h - h11)
          let c := M₁.b₁ * (1 + M₁.b₂)⁻¹
          have hdet2 : (1 : F) * 1 - c * 0 ≠ 0 := by simp
          let M₂ := gl2Transform M₁ 1 c 0 1
          have hM₂ : IsoMat M M₂ := isoMat_trans hM₁ (isoMat_gl2Transform M₁ hdet2)
          have hmat : M₂ = ⟨M₁.a₁, 0, 0, 0, 0, M₁.b₂, 1 + M₁.a₁, 0⟩ := by
            dsimp only [M₂, gl2Transform, c]
            ext <;> simp only [ha2, ha3, ha4, hb3, hb4]
            all_goals field_simp [h1b2]; try (rw [← sub_eq_zero]; ring_nf; simp [h2, h6])
            all_goals ring
          refine ⟨.a3 M₁.a₁ 0 M₁.b₂, ?_⟩
          change IsoMat M ⟨M₁.a₁, 0, 0, 0, 0, M₁.b₂, 1 + M₁.a₁, 0⟩
          exact hmat ▸ hM₂

private lemma normalize_r_vec {M : StructConst2 F} (hr : r1 M ≠ 0 ∨ r2 M ≠ 0) :
    ∃ M' : StructConst2 F, IsoMat M M' ∧ r1 M' = 1 ∧ r2 M' = 0 := by
  by_cases hr1 : r1 M ≠ 0
  · have hdet : (r1 M)⁻¹ * r1 M - 0 * (-r2 M) ≠ 0 := by
      rw [inv_mul_cancel₀ hr1, zero_mul, sub_zero]; exact one_ne_zero
    have ht := isGL2Transform_gl2Transform M hdet
    refine ⟨gl2Transform M (r1 M)⁻¹ 0 (-r2 M) (r1 M), isoMat_gl2Transform M hdet, ?_, ?_⟩
    · rw [r1_of_gl2 hdet ht, mul_zero, add_zero, mul_inv_cancel₀ hr1]
    · rw [r2_of_gl2 hdet ht]; ring
  · push Not at hr1
    have hr2 : r2 M ≠ 0 := hr.resolve_left (not_not.mpr hr1)
    have hdet : (0 : F) * 0 - (r2 M)⁻¹ * 1 ≠ 0 := by simp [hr2]
    have ht := isGL2Transform_gl2Transform M hdet
    refine ⟨gl2Transform M 0 (r2 M)⁻¹ 1 0, isoMat_gl2Transform M hdet, ?_, ?_⟩
    · rw [r1_of_gl2 hdet ht, hr1, zero_mul, zero_add, mul_inv_cancel₀ hr2]
    · rw [r2_of_gl2 hdet ht, hr1]; ring

/-- Regime 3: `ℓ_L = 0` and `ℓ_R ≠ 0`, reducing to `A_{5,2}`, `A_{6,2}`, or `A_{7,2}`. -/
private lemma exists_of_r_ne_zero (h2 : (2 : F) = 0) {M : StructConst2 F}
    (hl1 : l1 M = 0) (hl2 : l2 M = 0) (hr : r1 M ≠ 0 ∨ r2 M ≠ 0) :
    ∃ c : CatalogChar2 F, IsoMat M c.matrix := by
  have h11 : (1 : F) + 1 = 0 := by rw [one_add_one_eq_two, h2]
  have h4 : (4 : F) = 0 := by linear_combination 2 * h2
  have h6 : (6 : F) = 0 := by linear_combination 3 * h2
  obtain ⟨M₁, hM₁, hr1, hr2⟩ := normalize_r_vec hr
  have hl1' : l1 M₁ = 0 := by
    rw [isoMat_iff_exists_gl2] at hM₁
    rcases hM₁ with ⟨p, q, r, s, hdet, ht⟩
    rw [l1_of_gl2 hdet ht, hl1, hl2]; ring
  have hl2' : l2 M₁ = 0 := by
    rw [isoMat_iff_exists_gl2] at hM₁
    rcases hM₁ with ⟨p, q, r, s, hdet, ht⟩
    rw [l2_of_gl2 hdet ht, hl1, hl2]; ring
  dsimp only [l1, l2, r1, r2] at hl1' hl2' hr1 hr2
  have hb3 : M₁.b₃ = M₁.a₁ := by linear_combination hl1' - M₁.a₁ * h2
  have hb4 : M₁.b₄ = M₁.a₂ := by linear_combination hl2' - M₁.a₂ * h2
  have hb2 : M₁.b₂ = 1 + M₁.a₁ := by linear_combination hr1 - M₁.a₁ * h2
  have ha3 : M₁.a₃ = M₁.a₂ := by linear_combination hr2 - hb4 - M₁.a₂ * h2
  by_cases ha4 : M₁.a₄ ≠ 0
  · let c := M₁.a₂ * M₁.a₄⁻¹
    have hdet2 : (1 : F) * 1 - c * 0 ≠ 0 := by simp
    let M₂ := gl2Transform M₁ 1 c 0 1
    have hM₂ : IsoMat M M₂ := isoMat_trans hM₁ (isoMat_gl2Transform M₁ hdet2)
    have hM₂_fields :
        M₂.a₂ = 0 ∧ M₂.a₃ = 0 ∧ M₂.a₄ = M₁.a₄ ∧
        M₂.b₂ = 1 + M₂.a₁ ∧ M₂.b₃ = M₂.a₁ ∧ M₂.b₄ = 0 := by
      dsimp only [M₂, gl2Transform, c]
      rw [ha3, hb2, hb3, hb4]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · field_simp [ha4]; rw [← sub_eq_zero]; ring_nf; simp [h2]
      · field_simp [ha4]; rw [← sub_eq_zero]; ring_nf; simp [h2]
      · field_simp [ha4]; ring
      · field_simp [ha4]; rw [← sub_eq_zero]; ring_nf; simp [h4]
      · field_simp [ha4]; rw [← sub_eq_zero]; ring_nf; simp [h4]
      · field_simp [ha4]; ring
    rcases hM₂_fields with ⟨ha2', ha3', ha4', hb2', hb3', hb4'⟩
    by_cases hb1 : M₂.b₁ = 0
    · have hmat : M₂ = ⟨M₂.a₁, 0, 0, M₁.a₄, 0, 1 + M₂.a₁, M₂.a₁, 0⟩ := by
        ext <;> simp only [ha2', ha3', ha4', hb1, hb2', hb3', hb4']
      refine ⟨.a6 M₂.a₁ M₁.a₄, ?_⟩
      change IsoMat M ⟨M₂.a₁, 0, 0, M₁.a₄, 0, 1 + M₂.a₁, M₂.a₁, 0⟩
      exact hmat ▸ hM₂
    · have hdet3 : (1 : F) * M₂.b₁ - 0 * 0 ≠ 0 := by simpa using hb1
      let M₃ := gl2Transform M₂ 1 0 0 M₂.b₁
      have hM₃ : IsoMat M M₃ := isoMat_trans hM₂ (isoMat_gl2Transform M₂ hdet3)
      have hmat : M₃ = ⟨M₂.a₁, 0, 0, M₂.b₁ ^ 2 * M₁.a₄, 1, 1 + M₂.a₁, M₂.a₁, 0⟩ := by
        dsimp only [M₃, gl2Transform]
        ext <;> simp only [ha2', ha3', ha4', hb2', hb3', hb4'] <;> · field_simp [hb1]; ring
      refine ⟨.a5 M₂.a₁ (M₂.b₁ ^ 2 * M₁.a₄) (mul_ne_zero (pow_ne_zero 2 hb1) ha4), ?_⟩
      change IsoMat M ⟨M₂.a₁, 0, 0, M₂.b₁ ^ 2 * M₁.a₄, 1, 1 + M₂.a₁, M₂.a₁, 0⟩
      exact hmat ▸ hM₃
  · push Not at ha4
    by_cases ha2 : M₁.a₂ ≠ 0
    · have hdet2 : (1 : F) * M₁.a₂⁻¹ - 0 * 0 ≠ 0 := by simpa using ha2
      let M₂ := gl2Transform M₁ 1 0 0 M₁.a₂⁻¹
      have hM₂ : IsoMat M M₂ := isoMat_trans hM₁ (isoMat_gl2Transform M₁ hdet2)
      have hmat : M₂ = ⟨M₁.a₁, 1, 1, 0, M₁.a₂ * M₁.b₁, 1 + M₁.a₁, M₁.a₁, 1⟩ := by
        dsimp only [M₂, gl2Transform]
        ext <;> simp only [ha3, ha4, hb2, hb3, hb4] <;> · field_simp [ha2]; ring
      refine ⟨.a7 M₁.a₁ (M₁.a₂ * M₁.b₁), ?_⟩
      change IsoMat M ⟨M₁.a₁, 1, 1, 0, M₁.a₂ * M₁.b₁, 1 + M₁.a₁, M₁.a₁, 1⟩
      exact hmat ▸ hM₂
    · push Not at ha2
      by_cases hb1 : M₁.b₁ = 0
      · have hmat : M₁ = ⟨M₁.a₁, 0, 0, 0, 0, 1 + M₁.a₁, M₁.a₁, 0⟩ := by
          ext <;> simp only [ha2, ha3, ha4, hb1, hb2, hb3, hb4]
        refine ⟨.a6 M₁.a₁ 0, ?_⟩
        change IsoMat M ⟨M₁.a₁, 0, 0, 0, 0, 1 + M₁.a₁, M₁.a₁, 0⟩
        exact hmat ▸ hM₁
      · by_cases ha1 : M₁.a₁ = 1
        · have hdet2 : (1 : F) * M₁.b₁ - 0 * 0 ≠ 0 := by simpa using hb1
          let M₂ := gl2Transform M₁ 1 0 0 M₁.b₁
          have hM₂ : IsoMat M M₂ := isoMat_trans hM₁ (isoMat_gl2Transform M₁ hdet2)
          have hmat : M₂ = ⟨1, 0, 0, 0, 1, 1 + 1, 1, 0⟩ := by
            dsimp only [M₂, gl2Transform]
            ext <;> simp only [ha1, ha2, ha3, ha4, hb2, hb3, hb4] <;>
            · field_simp [hb1]; ring
          refine ⟨.a5OneZero, ?_⟩
          change IsoMat M ⟨1, 0, 0, 0, 1, 1 + 1, 1, 0⟩
          exact hmat ▸ hM₂
        · have h1a1 : 1 + M₁.a₁ ≠ 0 := fun h ↦ ha1 (by linear_combination h - h11)
          let c := M₁.b₁ * (1 + M₁.a₁)⁻¹
          have hdet2 : (1 : F) * 1 - c * 0 ≠ 0 := by simp
          let M₂ := gl2Transform M₁ 1 c 0 1
          have hM₂ : IsoMat M M₂ := isoMat_trans hM₁ (isoMat_gl2Transform M₁ hdet2)
          have hmat : M₂ = ⟨M₁.a₁, 0, 0, 0, 0, 1 + M₁.a₁, M₁.a₁, 0⟩ := by
            dsimp only [M₂, gl2Transform, c]
            ext <;> simp only [ha2, ha3, ha4, hb2, hb3, hb4]
            all_goals field_simp [h1a1]; try (rw [← sub_eq_zero]; ring_nf; simp [h2, h6])
            all_goals ring
          refine ⟨.a6 M₁.a₁ 0, ?_⟩
          change IsoMat M ⟨M₁.a₁, 0, 0, 0, 0, 1 + M₁.a₁, M₁.a₁, 0⟩
          exact hmat ▸ hM₂

/-- Helper sending `⟨1, 0, 0, 0, β, 1, 1, 0⟩` (`β ≠ 0`) to `matA11_2 1` via `(1, 0, 1, β)`. -/
private lemma iso_unit_b_to_matA11_2_one (h2 : (2 : F) = 0) {β : F} (hβ : β ≠ 0) :
    IsoMat ⟨1, 0, 0, 0, β, 1, 1, 0⟩ (matA11_2 1) := by
  have hdet : (1 : F) * β - 0 * 1 ≠ 0 := by simpa using hβ
  change IsoMat ⟨1, 0, 0, 0, β, 1, 1, 0⟩ ⟨0, 1, 1, 0, 1, 0, 0, 1⟩
  refine isoMat_of_gl2 hdet ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ring
  · ring
  · ring
  · linear_combination -β * h2
  · ring
  · linear_combination -β * h2
  · ring
  · linear_combination -β * h2

/-- Helper sending `⟨a₁, 0, 0, 1, b₁, a₁, a₁, 0⟩` (`a₁ ≠ 0, b₁ ≠ 0`) to
`matA8_2 (b₁ ^ 4 * a₁⁻¹ ^ 6)`. -/
private lemma iso_reduced_no_root_to_matA8_2 (h2 : (2 : F) = 0) {a₁ b₁ : F}
    (ha1 : a₁ ≠ 0) (hb1 : b₁ ≠ 0) :
    IsoMat ⟨a₁, 0, 0, 1, b₁, a₁, a₁, 0⟩ (matA8_2 (b₁ ^ 4 * a₁⁻¹ ^ 6)) := by
  let p := b₁ ^ 2 * a₁⁻¹ ^ 4
  let r := a₁⁻¹
  let s := b₁ * a₁⁻¹ ^ 2
  have hdet : p * s - 0 * r ≠ 0 := by
    rw [zero_mul, sub_zero]; dsimp only [p, s]
    exact mul_ne_zero
      (mul_ne_zero (pow_ne_zero 2 hb1) (pow_ne_zero 4 (inv_ne_zero ha1)))
      (mul_ne_zero hb1 (pow_ne_zero 2 (inv_ne_zero ha1)))
  change IsoMat ⟨a₁, 0, 0, 1, b₁, a₁, a₁, 0⟩ ⟨0, 1, 1, 1, b₁ ^ 4 * a₁⁻¹ ^ 6, 0, 0, 1⟩
  refine isoMat_of_gl2 hdet ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only [p, r, s]; field_simp [ha1, hb1]
  · ring
  · ring
  · ring
  · linear_combination -b₁ ^ 3 * h2
  · ring
  · linear_combination -b₁ ^ 3 * h2
  · ring
  · linear_combination -(a₁ ^ 2 * b₁) * h2

/-- Helper sending `matA8_2 β₁` to `matA9_2 (β₁ ^ 4 * t ^ 2)` when `β₁ * t ^ 2 + β₁ * t + 1 = 0`. -/
private lemma iso_matA8_2_to_matA9_2 (h2 : (2 : F) = 0) {β₁ t : F}
    (ht : β₁ * t ^ 2 + β₁ * t + 1 = 0) :
    IsoMat (matA8_2 β₁) (matA9_2 (β₁ ^ 4 * t ^ 2)) := by
  have hβ₁t : β₁ * t ≠ 0 := by
    intro h0; apply one_ne_zero (α := F); linear_combination ht - (t + 1) * h0
  have hdet : (β₁ ^ 2 * t ^ 2) * (β₁ * t) - (β₁ ^ 2 * t) * 1 ≠ 0 := by
    have hfac : (β₁ ^ 2 * t ^ 2) * (β₁ * t) - (β₁ ^ 2 * t) * 1 = β₁ ^ 2 * t * (β₁ * t) := by
      linear_combination β₁ ^ 2 * t * ht - (β₁ ^ 3 * t ^ 2 + β₁ ^ 2 * t) * h2
    rw [hfac]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (left_ne_zero_of_mul hβ₁t))
      (right_ne_zero_of_mul hβ₁t)) hβ₁t
  change IsoMat ⟨0, 1, 1, 1, β₁, 0, 0, 1⟩ ⟨0, 0, 0, 1, β₁ ^ 4 * t ^ 2, 0, 0, 0⟩
  refine isoMat_of_gl2 hdet ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination -(β₁ ^ 4 * t ^ 3) * h2
  · linear_combination (β₁ ^ 4 * t ^ 2) * ht - (β₁ ^ 4 * t ^ 2 + β₁ ^ 5 * t ^ 4) * h2
  · linear_combination (β₁ ^ 2 * t) * ht - (β₁ ^ 3 * t ^ 3 + β₁ ^ 3 * t ^ 2 + β₁ ^ 2 * t) * h2
  · linear_combination -(β₁ ^ 3 * t ^ 2) * h2
  · linear_combination (β₁ ^ 2 * t) * ht - (β₁ ^ 3 * t ^ 3 + β₁ ^ 3 * t ^ 2 + β₁ ^ 2 * t) * h2
  · linear_combination -(β₁ ^ 3 * t ^ 2) * h2
  · linear_combination -(β₁ * t) * h2
  · linear_combination β₁ * ht - (β₁ ^ 2 * t ^ 2 + β₁) * h2

/-- Regime 4 with a nonzero cubic root: reduces to `A_{10,2}`, `A_{11,2}`, or `A_{12,2}`. -/
private lemma exists_of_trace_zero_root (h2 : (2 : F) = 0) {M : StructConst2 F} (hM : M ≠ 0)
    (hl : l1 M = 0 ∧ l2 M = 0 ∧ r1 M = 0 ∧ r2 M = 0)
    (hroot : ∃ r s : F, (r ≠ 0 ∨ s ≠ 0) ∧ cubic M r s = 0) :
    ∃ c : CatalogChar2 F, IsoMat M c.matrix := by
  rcases hroot with ⟨r, s, hrs, hcub⟩
  obtain ⟨p, q, hdet1⟩ : ∃ p q : F, p * s - q * r ≠ 0 := by
    by_cases hs : s ≠ 0
    · exact ⟨1, 0, by simpa using hs⟩
    · push Not at hs
      exact ⟨0, 1, by simp [hs, hrs.resolve_right (not_not.mpr hs)]⟩
  let M₁ := gl2Transform M p q r s
  have hM₁ : IsoMat M M₁ := isoMat_gl2Transform M hdet1
  have ht1 := isGL2Transform_gl2Transform M hdet1
  obtain ⟨hl1', hl2', hr1', hr2'⟩ := trace_zero_of_gl2 hdet1 ht1 hl
  have ha4' : M₁.a₄ = 0 := by
    have hc1 := cubic_of_gl2 h2 hdet1 ht1 hl 0 1
    have hcub01 : cubic M₁ 0 1 = M₁.a₄ := by dsimp only [cubic]; ring
    rw [show p * 0 + r * 1 = r by ring, show q * 0 + s * 1 = s by ring, hcub, hcub01] at hc1
    exact (mul_eq_zero.mp hc1.symm).resolve_left hdet1
  dsimp only [l1, l2, r1, r2] at hl1' hl2' hr1' hr2'
  have hb3' : M₁.b₃ = M₁.a₁ := by linear_combination hl1' - M₁.a₁ * h2
  have hb2' : M₁.b₂ = M₁.a₁ := by linear_combination hr1' - M₁.a₁ * h2
  have hb4' : M₁.b₄ = M₁.a₂ := by linear_combination hl2' - M₁.a₂ * h2
  have ha3' : M₁.a₃ = M₁.a₂ := by linear_combination hr2' - hb4' - M₁.a₂ * h2
  by_cases ha2' : M₁.a₂ ≠ 0
  · have hdet2 : (1 : F) * M₁.a₂⁻¹ - 0 * 0 ≠ 0 := by simpa using ha2'
    let M₂ := gl2Transform M₁ 1 0 0 M₁.a₂⁻¹
    have hM₂ : IsoMat M M₂ := isoMat_trans hM₁ (isoMat_gl2Transform M₁ hdet2)
    by_cases ha1' : M₁.a₁ = 0
    · have hmat : M₂ = ⟨0, 1, 1, 0, M₁.a₂ * M₁.b₁, 0, 0, 1⟩ := by
        dsimp only [M₂, gl2Transform]
        ext <;> simp only [ha1', ha3', ha4', hb2', hb3', hb4'] <;> · field_simp [ha2']; ring
      refine ⟨.a11 (M₁.a₂ * M₁.b₁), ?_⟩
      change IsoMat M ⟨0, 1, 1, 0, M₁.a₂ * M₁.b₁, 0, 0, 1⟩
      exact hmat ▸ hM₂
    · have hdet3 : M₁.a₁⁻¹ * 1 - 0 * 0 ≠ 0 := by simpa using inv_ne_zero ha1'
      let M₃ := gl2Transform M₂ M₁.a₁⁻¹ 0 0 1
      have hM₃ : IsoMat M M₃ := isoMat_trans hM₂ (isoMat_gl2Transform M₂ hdet3)
      have hmat : M₃ = ⟨1, 1, 1, 0, M₁.a₁⁻¹ ^ 2 * (M₁.a₂ * M₁.b₁), 1, 1, 1⟩ := by
        dsimp only [M₃, M₂, gl2Transform]
        ext <;> simp only [ha3', ha4', hb2', hb3', hb4'] <;> · field_simp [ha1', ha2']; ring
      refine ⟨.a10 (M₁.a₁⁻¹ ^ 2 * (M₁.a₂ * M₁.b₁)), ?_⟩
      change IsoMat M ⟨1, 1, 1, 0, M₁.a₁⁻¹ ^ 2 * (M₁.a₂ * M₁.b₁), 1, 1, 1⟩
      exact hmat ▸ hM₃
  · push Not at ha2'
    by_cases ha1' : M₁.a₁ = 0
    · have hb1' : M₁.b₁ ≠ 0 := by
        intro h0
        apply isoMat_ne_zero hM₁ hM
        ext <;> simp [ha1', ha2', ha3', ha4', h0, hb2', hb3', hb4']
      have hdet2 : (1 : F) * M₁.b₁ - 0 * 0 ≠ 0 := by simpa using hb1'
      let M₂ := gl2Transform M₁ 1 0 0 M₁.b₁
      have hM₂ : IsoMat M M₂ := isoMat_trans hM₁ (isoMat_gl2Transform M₁ hdet2)
      have hmat : M₂ = ⟨0, 0, 0, 0, 1, 0, 0, 0⟩ := by
        dsimp only [M₂, gl2Transform]
        ext <;> simp only [ha1', ha2', ha3', ha4', hb2', hb3', hb4'] <;>
        · field_simp [hb1']; ring
      refine ⟨.a12, ?_⟩
      change IsoMat M ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
      exact hmat ▸ hM₂
    · have hdet2 : M₁.a₁⁻¹ * M₁.a₁⁻¹ - 0 * 0 ≠ 0 := by
        rw [zero_mul, sub_zero]; exact mul_ne_zero (inv_ne_zero ha1') (inv_ne_zero ha1')
      let M₂ := gl2Transform M₁ M₁.a₁⁻¹ 0 0 M₁.a₁⁻¹
      have hM₂ : IsoMat M M₂ := isoMat_trans hM₁ (isoMat_gl2Transform M₁ hdet2)
      let β := M₁.a₁⁻¹ * M₁.b₁
      have hM₂_eq : M₂ = ⟨1, 0, 0, 0, β, 1, 1, 0⟩ := by
        dsimp only [M₂, gl2Transform, β]
        ext <;> simp only [ha2', ha3', ha4', hb2', hb3', hb4'] <;>
        · field_simp [ha1']; ring
      by_cases hβ : β = 0
      · have hdet3 : (0 : F) * 0 - 1 * 1 ≠ 0 := by simp
        let M₃ := gl2Transform M₂ 0 1 1 0
        have hM₃ : IsoMat M M₃ := isoMat_trans hM₂ (isoMat_gl2Transform M₂ hdet3)
        have hmat : M₃ = ⟨0, 1, 1, 0, 0, 0, 0, 1⟩ := by
          dsimp only [M₃]; rw [hM₂_eq, hβ]; dsimp only [gl2Transform]; ext <;> simp
        refine ⟨.a11 0, ?_⟩
        change IsoMat M ⟨0, 1, 1, 0, 0, 0, 0, 1⟩
        exact hmat ▸ hM₃
      · exact ⟨.a11 1, isoMat_trans hM₂ (hM₂_eq ▸ iso_unit_b_to_matA11_2_one h2 hβ)⟩

/-- Regime 4 without nonzero cubic roots: reduces to `A_{8,2}` or `A_{9,2}`. -/
private lemma exists_of_trace_zero_no_root (h2 : (2 : F) = 0) {M : StructConst2 F}
    (hl : l1 M = 0 ∧ l2 M = 0 ∧ r1 M = 0 ∧ r2 M = 0)
    (hnoroot : ∀ x y : F, (x ≠ 0 ∨ y ≠ 0) → cubic M x y ≠ 0) :
    ∃ c : CatalogChar2 F, IsoMat M c.matrix := by
  have h11 : (1 : F) + 1 = 0 := by rw [one_add_one_eq_two, h2]
  have h4 : (4 : F) = 0 := by linear_combination 2 * h2
  have ha4 : M.a₄ ≠ 0 := by simpa [cubic] using hnoroot 0 1 (Or.inr one_ne_zero)
  have hdet1 : M.a₄ * 1 - 0 * 0 ≠ 0 := by simpa using ha4
  let M₁ := gl2Transform M M.a₄ 0 0 1
  have hM₁ : IsoMat M M₁ := isoMat_gl2Transform M hdet1
  have hl_M₁ := trace_zero_of_gl2 hdet1 (isGL2Transform_gl2Transform M hdet1) hl
  have hnoroot1 : ∀ x y : F, (x ≠ 0 ∨ y ≠ 0) → cubic M₁ x y ≠ 0 := by
    intro x y hxy hcub
    obtain ⟨u, v, huv, hcub0⟩ :=
      hasNonzeroRoot_of_isoMat h2 (isoMat_symm hM₁) hl_M₁ ⟨x, y, hxy, hcub⟩
    exact hnoroot u v huv hcub0
  rcases hl with ⟨hl1, hl2, hr1, hr2⟩
  dsimp only [l1, l2, r1, r2] at hl1 hl2 hr1 hr2
  have hb3 : M.b₃ = M.a₁ := by linear_combination hl1 - M.a₁ * h2
  have hb2 : M.b₂ = M.a₁ := by linear_combination hr1 - M.a₁ * h2
  have hb4 : M.b₄ = M.a₂ := by linear_combination hl2 - M.a₂ * h2
  have ha3 : M.a₃ = M.a₂ := by linear_combination hr2 - hb4 - M.a₂ * h2
  have hdet2 : (1 : F) * 1 - M₁.a₂ * 0 ≠ 0 := by simp
  let M₂ := gl2Transform M₁ 1 M₁.a₂ 0 1
  have hM₂ : IsoMat M M₂ := isoMat_trans hM₁ (isoMat_gl2Transform M₁ hdet2)
  have hl_M₂ := trace_zero_of_gl2 hdet2 (isGL2Transform_gl2Transform M₁ hdet2) hl_M₁
  have hM₁_fields :
      M₁.a₃ = M₁.a₂ ∧ M₁.a₄ = 1 ∧ M₁.b₂ = M₁.a₁ ∧ M₁.b₃ = M₁.a₁ ∧ M₁.b₄ = M₁.a₂ := by
    dsimp only [M₁, gl2Transform]
    simp only [ha3, hb2, hb3, hb4]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> · field_simp [ha4]; ring
  rcases hM₁_fields with ⟨fa3, fa4, fb2, fb3, fb4⟩
  have hM₂_fields :
      M₂.a₂ = 0 ∧ M₂.a₃ = 0 ∧ M₂.a₄ = 1 ∧
      M₂.b₂ = M₂.a₁ ∧ M₂.b₃ = M₂.a₁ ∧ M₂.b₄ = 0 := by
    dsimp only [M₂, gl2Transform]
    simp only [fa3, fa4, fb2, fb3, fb4]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← sub_eq_zero]; ring_nf; simp [h2]
    · rw [← sub_eq_zero]; ring_nf; simp [h2]
    · ring
    · rw [← sub_eq_zero]; ring_nf; simp [h4]
    · rw [← sub_eq_zero]; ring_nf; simp [h4]
    · ring
  rcases hM₂_fields with ⟨ga2, ga3, ga4, gb2, gb3, gb4⟩
  have hnoroot2 : ∀ x y : F, (x ≠ 0 ∨ y ≠ 0) → cubic M₂ x y ≠ 0 := by
    intro x y hxy hcub
    obtain ⟨u, v, huv, hcub0⟩ := hasNonzeroRoot_of_isoMat h2
      (isoMat_symm (isoMat_gl2Transform M₁ hdet2)) hl_M₂ ⟨x, y, hxy, hcub⟩
    exact hnoroot1 u v huv hcub0
  have hb1_ne : M₂.b₁ ≠ 0 := by simpa [cubic] using hnoroot2 1 0 (Or.inl one_ne_zero)
  by_cases ha1 : M₂.a₁ = 0
  · have hmat : M₂ = ⟨0, 0, 0, 1, M₂.b₁, 0, 0, 0⟩ := by
      ext <;>
      · first | rfl | exact ha1 | exact ga2 | exact ga3 | exact ga4 |
          exact gb2.trans ha1 | exact gb3.trans ha1 | exact gb4
    have hnr9 : NoRootA9_2 M₂.b₁ := by
      intro t ht
      apply hnoroot2 1 t (Or.inl one_ne_zero)
      dsimp only [cubic]; rw [ha1, ga2, ga4]; linear_combination ht
    refine ⟨.a9 M₂.b₁ hb1_ne hnr9, ?_⟩
    change IsoMat M ⟨0, 0, 0, 1, M₂.b₁, 0, 0, 0⟩
    exact hmat ▸ hM₂
  · push Not at ha1
    let β₁ := M₂.b₁ ^ 4 * M₂.a₁⁻¹ ^ 6
    have hM₂_eq : M₂ = ⟨M₂.a₁, 0, 0, 1, M₂.b₁, M₂.a₁, M₂.a₁, 0⟩ := by
      ext <;>
      · first | rfl | exact ga2 | exact ga3 | exact ga4 |
          exact gb2 | exact gb3 | exact gb4
    have hM₃ : IsoMat M (matA8_2 β₁) :=
      isoMat_trans hM₂ (hM₂_eq ▸ iso_reduced_no_root_to_matA8_2 h2 ha1 hb1_ne)
    have hl_A8 : l1 (matA8_2 β₁) = 0 ∧ l2 (matA8_2 β₁) = 0 ∧
        r1 (matA8_2 β₁) = 0 ∧ r2 (matA8_2 β₁) = 0 := by
      change l1 ⟨0, 1, 1, 1, β₁, 0, 0, 1⟩ = 0 ∧ l2 ⟨0, 1, 1, 1, β₁, 0, 0, 1⟩ = 0 ∧
        r1 ⟨0, 1, 1, 1, β₁, 0, 0, 1⟩ = 0 ∧ r2 ⟨0, 1, 1, 1, β₁, 0, 0, 1⟩ = 0
      dsimp only [l1, l2, r1, r2]; exact ⟨by simp, h11, by simp, h11⟩
    have hl_A9 : ∀ γ : F, l1 (matA9_2 γ) = 0 ∧ l2 (matA9_2 γ) = 0 ∧
        r1 (matA9_2 γ) = 0 ∧ r2 (matA9_2 γ) = 0 := by
      intro γ
      change l1 ⟨0, 0, 0, 1, γ, 0, 0, 0⟩ = 0 ∧ l2 ⟨0, 0, 0, 1, γ, 0, 0, 0⟩ = 0 ∧
        r1 ⟨0, 0, 0, 1, γ, 0, 0, 0⟩ = 0 ∧ r2 ⟨0, 0, 0, 1, γ, 0, 0, 0⟩ = 0
      dsimp only [l1, l2, r1, r2]; simp
    have hnoroot3 : ∀ x y : F, (x ≠ 0 ∨ y ≠ 0) → cubic (matA8_2 β₁) x y ≠ 0 := by
      intro x y hxy hcub
      obtain ⟨u, v, huv, hcub0⟩ :=
        hasNonzeroRoot_of_isoMat h2 (isoMat_symm hM₃) hl_A8 ⟨x, y, hxy, hcub⟩
      exact hnoroot u v huv hcub0
    by_cases hquad : ∃ t : F, β₁ * t ^ 2 + β₁ * t + 1 = 0
    · rcases hquad with ⟨t, ht⟩
      have hM₄ : IsoMat M (matA9_2 (β₁ ^ 4 * t ^ 2)) :=
        isoMat_trans hM₃ (iso_matA8_2_to_matA9_2 h2 ht)
      have hnoroot4 : ∀ x y : F, (x ≠ 0 ∨ y ≠ 0) → cubic (matA9_2 (β₁ ^ 4 * t ^ 2)) x y ≠ 0 := by
        intro x y hxy hcub
        obtain ⟨u, v, huv, hcub0⟩ :=
          hasNonzeroRoot_of_isoMat h2 (isoMat_symm (iso_matA8_2_to_matA9_2 h2 ht))
            (hl_A9 (β₁ ^ 4 * t ^ 2)) ⟨x, y, hxy, hcub⟩
        exact hnoroot3 u v huv hcub0
      have hβ₁'_ne : β₁ ^ 4 * t ^ 2 ≠ 0 := by
        have hc0 := hnoroot4 1 0 (Or.inl one_ne_zero)
        change β₁ ^ 4 * t ^ 2 * 1 ^ 3 + 0 * 1 ^ 2 * 0 + 0 * 1 * 0 ^ 2 + 1 * 0 ^ 3 ≠ 0 at hc0
        simpa using hc0
      have hnr9 : NoRootA9_2 (β₁ ^ 4 * t ^ 2) := by
        intro u hu
        apply hnoroot4 1 u (Or.inl one_ne_zero)
        change β₁ ^ 4 * t ^ 2 * 1 ^ 3 + 0 * 1 ^ 2 * u + 0 * 1 * u ^ 2 + 1 * u ^ 3 = 0
        linear_combination hu
      exact ⟨.a9 (β₁ ^ 4 * t ^ 2) hβ₁'_ne hnr9, hM₄⟩
    · push Not at hquad
      have hnr8 : NoRootA8_2 β₁ := fun t ↦ mul_ne_zero
        (by
          have hc0 := hnoroot3 t 1 (Or.inr one_ne_zero)
          change β₁ * t ^ 3 + 0 * t ^ 2 * 1 + 1 * t * 1 ^ 2 + 1 * 1 ^ 3 ≠ 0 at hc0
          simpa using hc0)
        (hquad t)
      exact ⟨.a8 β₁ hnr8, hM₃⟩

/-- Every non-zero structure constant matrix over a field of characteristic `2` is isomorphic to
`c.matrix` for some `c : CatalogChar2 F`. -/
private lemma exists_catalogChar2 (h2 : (2 : F) = 0) {M : StructConst2 F} (hM : M ≠ 0) :
    ∃ c : CatalogChar2 F, IsoMat M c.matrix := by
  by_cases hD : traceDet M ≠ 0
  · exact exists_of_traceDet_ne_zero h2 hD
  · push Not at hD
    by_cases hl : l1 M ≠ 0 ∨ l2 M ≠ 0
    · exact exists_of_l_ne_zero h2 hD hl
    · push Not at hl
      rcases hl with ⟨hl1, hl2⟩
      by_cases hr : r1 M ≠ 0 ∨ r2 M ≠ 0
      · exact exists_of_r_ne_zero h2 hl1 hl2 hr
      · push Not at hr
        rcases hr with ⟨hr1, hr2⟩
        by_cases hroot : ∃ x y : F, (x ≠ 0 ∨ y ≠ 0) ∧ cubic M x y = 0
        · exact exists_of_trace_zero_root h2 hM ⟨hl1, hl2, hr1, hr2⟩ hroot
        · push Not at hroot
          exact exists_of_trace_zero_no_root h2 ⟨hl1, hl2, hr1, hr2⟩ hroot

/-! ### Uniqueness of normal forms up to `EquivChar2` -/

private lemma regime_invariants_of_isoMat {M M' : StructConst2 F} (hiso : IsoMat M M') :
    (traceDet M ≠ 0 ↔ traceDet M' ≠ 0) ∧
    ((l1 M = 0 ∧ l2 M = 0) ↔ (l1 M' = 0 ∧ l2 M' = 0)) ∧
    ((r1 M = 0 ∧ r2 M = 0) ↔ (r1 M' = 0 ∧ r2 M' = 0)) := by
  rw [isoMat_iff_exists_gl2] at hiso
  rcases hiso with ⟨p, q, r, s, hdet, ht⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [traceDet_of_gl2 hdet ht]
    exact ⟨fun h h0 ↦ h ((mul_eq_zero.mp h0).resolve_left hdet),
      fun h h0 ↦ h (by rw [h0, mul_zero])⟩
  · constructor
    · rintro ⟨hl1, hl2⟩
      exact ⟨by rw [l1_of_gl2 hdet ht, hl1, hl2]; ring,
        by rw [l2_of_gl2 hdet ht, hl1, hl2]; ring⟩
    · rintro ⟨hl1', hl2'⟩
      rw [l1_of_gl2 hdet ht] at hl1'; rw [l2_of_gl2 hdet ht] at hl2'
      refine ⟨mul_left_cancel₀ hdet ?_, mul_left_cancel₀ hdet ?_⟩
      · linear_combination s * hl1' - q * hl2'
      · linear_combination -r * hl1' + p * hl2'
  · constructor
    · rintro ⟨hr1, hr2⟩
      exact ⟨by rw [r1_of_gl2 hdet ht, hr1, hr2]; ring,
        by rw [r2_of_gl2 hdet ht, hr1, hr2]; ring⟩
    · rintro ⟨hr1', hr2'⟩
      rw [r1_of_gl2 hdet ht] at hr1'; rw [r2_of_gl2 hdet ht] at hr2'
      refine ⟨mul_left_cancel₀ hdet ?_, mul_left_cancel₀ hdet ?_⟩
      · linear_combination s * hr1' - q * hr2'
      · linear_combination -r * hr1' + p * hr2'

private lemma trace_values_catalog (h2 : (2 : F) = 0) (c : CatalogChar2 F) :
    match c with
    | .a1 _ _ _ _ =>
        traceDet c.matrix ≠ 0 ∧ ¬(l1 c.matrix = 0 ∧ l2 c.matrix = 0)
    | .a2 _ _ _ _ | .a2Zero _ | .a3 _ _ _ | .a4 _ _ _ =>
        traceDet c.matrix = 0 ∧ ¬(l1 c.matrix = 0 ∧ l2 c.matrix = 0)
    | .a5 _ _ _ | .a5OneZero | .a6 _ _ | .a7 _ _ =>
        traceDet c.matrix = 0 ∧ (l1 c.matrix = 0 ∧ l2 c.matrix = 0) ∧
        ¬(r1 c.matrix = 0 ∧ r2 c.matrix = 0)
    | .a8 _ _ | .a9 _ _ _ | .a10 _ | .a11 _ | .a12 =>
        traceDet c.matrix = 0 ∧ (l1 c.matrix = 0 ∧ l2 c.matrix = 0) ∧
        (r1 c.matrix = 0 ∧ r2 c.matrix = 0) := by
  have hself : ∀ x : F, x + x = 0 := fun x ↦ by linear_combination x * h2
  have h1self : ∀ x : F, x + (1 + x) = 1 := fun x ↦ by linear_combination x * h2
  cases c <;> dsimp only
  · rename_i α₁ α₂ _ _; have h1a2 : (1 : F) + α₂ + α₂ = 1 := by linear_combination α₂ * h2
    change ((α₁ + (1 + α₁)) * ((1 + α₂) + α₂) - (α₂ + α₂) * (α₁ + α₁)) ≠ 0 ∧
      ¬(α₁ + (1 + α₁) = 0 ∧ α₂ + α₂ = 0)
    rw [h1self, h1a2, hself]; simp
  · rename_i α₁ _ β₂ _; change ((α₁ + (1 + α₁)) * (0 + 0) - (0 + 0) * (α₁ + β₂)) = 0 ∧
      ¬(α₁ + (1 + α₁) = 0 ∧ 0 + 0 = 0); rw [hself, h1self]; simp
  · rename_i α₁; change ((α₁ + (1 + α₁)) * (0 + 0) - (0 + 0) * (α₁ + 1)) = 0 ∧
      ¬(α₁ + (1 + α₁) = 0 ∧ 0 + 0 = 0); rw [hself, h1self]; simp
  · rename_i α₁ _ β₂; change ((α₁ + (1 + α₁)) * (0 + 0) - (0 + 0) * (α₁ + β₂)) = 0 ∧
      ¬(α₁ + (1 + α₁) = 0 ∧ 0 + 0 = 0); rw [hself, h1self]; simp
  · rename_i α₁ _ β₂; change ((α₁ + (1 + α₁)) * (1 + 1) - (1 + 1) * (α₁ + β₂)) = 0 ∧
      ¬(α₁ + (1 + α₁) = 0 ∧ 1 + 1 = 0); rw [hself, h1self]; simp
  · rename_i α₁ _ _; change ((α₁ + α₁) * (0 + 0) - (0 + 0) * (α₁ + (1 + α₁))) = 0 ∧
      (α₁ + α₁ = 0 ∧ 0 + 0 = 0) ∧ ¬(α₁ + (1 + α₁) = 0 ∧ 0 + 0 = 0); rw [hself, h1self]; simp
  · change ((1 + 1) * (0 + 0) - (0 + 0) * (1 + (1 + 1))) = 0 ∧
      (1 + 1 = 0 ∧ 0 + 0 = 0) ∧ ¬(1 + (1 + 1) = 0 ∧ 0 + 0 = 0); rw [hself]; simp
  · rename_i α₁ _; change ((α₁ + α₁) * (0 + 0) - (0 + 0) * (α₁ + (1 + α₁))) = 0 ∧
      (α₁ + α₁ = 0 ∧ 0 + 0 = 0) ∧ ¬(α₁ + (1 + α₁) = 0 ∧ 0 + 0 = 0); rw [hself, h1self]; simp
  · rename_i α₁ _; change ((α₁ + α₁) * (1 + 1) - (1 + 1) * (α₁ + (1 + α₁))) = 0 ∧
      (α₁ + α₁ = 0 ∧ 1 + 1 = 0) ∧ ¬(α₁ + (1 + α₁) = 0 ∧ 1 + 1 = 0); rw [hself, hself, h1self]; simp
  · change ((0 + 0) * (1 + 1) - (1 + 1) * (0 + 0)) = 0 ∧
      (0 + 0 = 0 ∧ 1 + 1 = 0) ∧ (0 + 0 = 0 ∧ 1 + 1 = 0); rw [hself, hself]; simp
  · change ((0 + 0) * (0 + 0) - (0 + 0) * (0 + 0)) = 0 ∧
      (0 + 0 = 0 ∧ 0 + 0 = 0) ∧ (0 + 0 = 0 ∧ 0 + 0 = 0); simp
  · change ((1 + 1) * (1 + 1) - (1 + 1) * (1 + 1)) = 0 ∧
      (1 + 1 = 0 ∧ 1 + 1 = 0) ∧ (1 + 1 = 0 ∧ 1 + 1 = 0); rw [hself]; simp
  · change ((0 + 0) * (1 + 1) - (1 + 1) * (0 + 0)) = 0 ∧
      (0 + 0 = 0 ∧ 1 + 1 = 0) ∧ (0 + 0 = 0 ∧ 1 + 1 = 0); rw [hself, hself]; simp
  · change ((0 + 0) * (0 + 0) - (0 + 0) * (0 + 0)) = 0 ∧
      (0 + 0 = 0 ∧ 0 + 0 = 0) ∧ (0 + 0 = 0 ∧ 0 + 0 = 0); simp

private lemma unique_regime1 (h2 : (2 : F) = 0) (α₁ α₂ α₄ β₁ α₁' α₂' α₄' β₁' : F)
    (hiso : IsoMat (matA1_2 α₁ α₂ α₄ β₁) (matA1_2 α₁' α₂' α₄' β₁')) :
    α₁ = α₁' ∧ α₂ = α₂' ∧ α₄ = α₄' ∧ β₁ = β₁' := by
  change IsoMat ⟨α₁, α₂, 1 + α₂, α₄, β₁, α₁, 1 + α₁, α₂⟩
    ⟨α₁', α₂', 1 + α₂', α₄', β₁', α₁', 1 + α₁', α₂'⟩ at hiso
  rw [isoMat_iff_exists_gl2] at hiso
  rcases hiso with ⟨p, q, r, s, hdet, ht⟩
  have hl1 := l1_of_gl2 hdet ht
  have hl2 := l2_of_gl2 hdet ht
  have hr1 := r1_of_gl2 hdet ht
  have hr2 := r2_of_gl2 hdet ht
  dsimp only [l1, l2, r1, r2] at hl1 hl2 hr1 hr2
  have hp : p = 1 := by linear_combination -hl1 - (p * α₁ - α₁' + q * α₂) * h2
  have hr : r = 0 := by linear_combination -hl2 - (r * α₁ + s * α₂ - α₂') * h2
  have hq : q = 0 := by linear_combination -hr1 - (p * α₁ - α₁' + q * α₂) * h2
  have hs : s = 1 := by linear_combination -hr2 - (r * α₁ + s * α₂ - α₂') * h2
  subst hp hq hr hs
  rcases ht with ⟨e1, e2, e3, _, _, _, e7, _⟩
  dsimp only at e1 e2 e3 e7
  refine ⟨by linear_combination -e1, by linear_combination -e3,
    by linear_combination -e7, by linear_combination -e2⟩

/-- Helper for Regime 2 (`l1 = 1, l2 = 0, r2 = 0`): any isomorphism between two matrices of the
form `⟨α₁, a₂, a₂, a₄, b₁, β₂, 1 + α₁, a₂⟩` has `p = 1, r = 0, s ≠ 0` and satisfies the five
upper-triangular parameter relations. -/
private lemma regime2_gl2_eqs (h2 : (2 : F) = 0)
    {α₁ a₂ a₄ b₁ β₂ α₁' a₂' a₄' b₁' β₂' : F}
    (hiso : IsoMat ⟨α₁, a₂, a₂, a₄, b₁, β₂, 1 + α₁, a₂⟩
      ⟨α₁', a₂', a₂', a₄', b₁', β₂', 1 + α₁', a₂'⟩) :
    ∃ q s : F, s ≠ 0 ∧
      a₄' = a₄ * s ^ 2 ∧
      a₂' = s * (a₂ + a₄ * q) ∧
      α₁' = α₁ + a₄ * q ^ 2 ∧
      β₂' = β₂ + a₄ * q ^ 2 ∧
      b₁' * s = b₁ + (1 + β₂) * q + a₂ * q ^ 2 + a₄ * q ^ 3 := by
  rw [isoMat_iff_exists_gl2] at hiso
  rcases hiso with ⟨p, q, r, s, hdet, ht⟩
  have hl1 := l1_of_gl2 hdet ht
  have hl2 := l2_of_gl2 hdet ht
  dsimp only [l1, l2] at hl1 hl2
  have hp : p = 1 := by linear_combination -hl1 - (p * α₁ - α₁' + q * a₂) * h2
  have hr : r = 0 := by linear_combination -hl2 - (r * α₁ + s * a₂ - a₂') * h2
  subst hp hr
  have hs : s ≠ 0 := by simpa using hdet
  rcases ht with ⟨e1, e2, e3, e4, _, _, e7, _⟩
  dsimp only at e1 e2 e3 e4 e7
  have ha4' : a₄' = a₄ * s ^ 2 := by linear_combination e7
  have ha2' : a₂' = s * (a₂ + a₄ * q) := by linear_combination e3
  have hα1' : α₁' = α₁ + a₄ * q ^ 2 := by linear_combination e1 + q * a₂ * h2
  have hβ2' : β₂' = β₂ + a₄ * q ^ 2 := by
    apply mul_left_cancel₀ hs
    linear_combination e4 - q * ha2' - s * q ^ 2 * a₄ * h2
  have hb1' : b₁' * s = b₁ + (1 + β₂) * q + a₂ * q ^ 2 + a₄ * q ^ 3 := by
    linear_combination e2 - q * hα1' - q ^ 3 * a₄ * h2
  exact ⟨q, s, hs, ha4', ha2', hα1', hβ2', hb1'⟩

/-- Helper for Regime 3 (`l1 = 0, l2 = 0, r1 = 1, r2 = 0`): any isomorphism between two matrices
of the form `⟨α₁, a₂, a₂, a₄, b₁, 1 + α₁, α₁, a₂⟩` has `p = 1, r = 0, s ≠ 0`. -/
private lemma regime3_gl2_eqs (h2 : (2 : F) = 0)
    {α₁ a₂ a₄ b₁ α₁' a₂' a₄' b₁' : F}
    (hiso : IsoMat ⟨α₁, a₂, a₂, a₄, b₁, 1 + α₁, α₁, a₂⟩
      ⟨α₁', a₂', a₂', a₄', b₁', 1 + α₁', α₁', a₂'⟩) :
    ∃ q s : F, s ≠ 0 ∧
      a₄' = a₄ * s ^ 2 ∧
      a₂' = s * (a₂ + a₄ * q) ∧
      α₁' = α₁ + a₄ * q ^ 2 ∧
      b₁' * s = b₁ + (1 + α₁) * q + a₂ * q ^ 2 + a₄ * q ^ 3 := by
  rw [isoMat_iff_exists_gl2] at hiso
  rcases hiso with ⟨p, q, r, s, hdet, ht⟩
  have hr1 := r1_of_gl2 hdet ht
  have hr2 := r2_of_gl2 hdet ht
  dsimp only [r1, r2] at hr1 hr2
  have hp : p = 1 := by linear_combination -hr1 - (p * α₁ - α₁' + q * a₂) * h2
  have hr : r = 0 := by linear_combination -hr2 - (r * α₁ + s * a₂ - a₂') * h2
  subst hp hr
  have hs : s ≠ 0 := by simpa using hdet
  rcases ht with ⟨e1, e2, e3, _, _, _, e7, _⟩
  dsimp only at e1 e2 e3 e7
  have ha4' : a₄' = a₄ * s ^ 2 := by linear_combination e7
  have ha2' : a₂' = s * (a₂ + a₄ * q) := by linear_combination e3
  have hα1' : α₁' = α₁ + a₄ * q ^ 2 := by linear_combination e1 + q * a₂ * h2
  have hb1' : b₁' * s = b₁ + (1 + α₁) * q + a₂ * q ^ 2 + a₄ * q ^ 3 := by
    linear_combination e2 - q * hα1' - q ^ 3 * a₄ * h2
  exact ⟨q, s, hs, ha4', ha2', hα1', hb1'⟩

private lemma unique_regime2 (h2 : (2 : F) = 0) {c₁ c₂ : CatalogChar2 F}
    (hc₁ : ¬(l1 c₁.matrix = 0 ∧ l2 c₁.matrix = 0))
    (hc₂ : ¬(l1 c₂.matrix = 0 ∧ l2 c₂.matrix = 0))
    (hD₁ : traceDet c₁.matrix = 0)
    (hiso : IsoMat c₁.matrix c₂.matrix) : EquivChar2 c₁ c₂ := by
  have ht₁ := trace_values_catalog h2 c₁
  have ht₂ := trace_values_catalog h2 c₂
  have hD₂ : traceDet c₂.matrix = 0 :=
    not_ne_iff.mp (fun h ↦ (regime_invariants_of_isoMat hiso).1.mpr h hD₁)
  cases c₁ <;> cases c₂
  all_goals try exact False.elim (ht₁.1 hD₁)
  all_goals try exact False.elim (hc₁ ht₁.2.1)
  all_goals try exact False.elim (ht₂.1 hD₂)
  all_goals try exact False.elim (hc₂ ht₂.2.1)
  · rename_i α₁ α₄ β₂ hα₄ α₁' α₄' β₂' hα₄'
    obtain ⟨q, s, hs, ha4', ha2', hα1', hβ2', hb1'⟩ := regime2_gl2_eqs h2 hiso
    have hq : q = 0 :=
      (mul_eq_zero.mp (by linear_combination -ha2' : s * α₄ * q = 0)).resolve_left
        (mul_ne_zero hs hα₄)
    subst hq; have hs1 : s = 1 := by linear_combination -hb1' + (s - 1) * h2
    subst hs1
    exact ⟨by linear_combination -hα1', by linear_combination -ha4',
      by linear_combination -hβ2'⟩
  · rename_i α₁ α₄ β₂ hα₄ α₁'
    obtain ⟨_, s, hs, ha4', _, _, _, _⟩ := regime2_gl2_eqs h2 hiso
    exact False.elim (mul_ne_zero hα₄ (pow_ne_zero 2 hs) (by linear_combination -ha4'))
  · rename_i α₁ α₄ β₂ hα₄ α₁' α₄' β₂'
    obtain ⟨q, s, hs, _, ha2', _, _, hb1'⟩ := regime2_gl2_eqs h2 hiso
    have hq : q = 0 :=
      (mul_eq_zero.mp (by linear_combination -ha2' : s * α₄ * q = 0)).resolve_left
        (mul_ne_zero hs hα₄)
    subst hq; exact False.elim (one_ne_zero (α := F) (by linear_combination -hb1'))
  · rename_i α₁ α₄ β₂ hα₄ α₁' β₁' β₂'
    obtain ⟨_, s, hs, ha4', _, _, _, _⟩ := regime2_gl2_eqs h2 hiso
    exact False.elim (mul_ne_zero hα₄ (pow_ne_zero 2 hs) (by linear_combination -ha4'))
  · rename_i α₁ α₁' α₄' β₂' hα₄'
    obtain ⟨_, _, _, ha4', _, _, _, _⟩ := regime2_gl2_eqs h2 hiso
    exact False.elim (hα₄' (by linear_combination ha4'))
  · rename_i α₁ α₁'
    obtain ⟨_, _, _, _, _, hα1', _, _⟩ := regime2_gl2_eqs h2 hiso
    exact (by linear_combination -hα1' : α₁ = α₁')
  · rename_i α₁ α₁' α₄' β₂'
    obtain ⟨q, _, _, _, _, _, hβ2', hb1'⟩ := regime2_gl2_eqs h2 hiso
    have hβ2 : β₂' = 1 := by linear_combination hβ2'
    subst hβ2; exact False.elim (one_ne_zero (α := F) (by linear_combination -hb1' - q * h2))
  · rename_i α₁ α₁' β₁' β₂'
    obtain ⟨_, _, _, _, ha2', _, _, _⟩ := regime2_gl2_eqs h2 hiso
    exact False.elim (one_ne_zero (α := F) (by linear_combination ha2'))
  · rename_i α₁ α₄ β₂ α₁' α₄' β₂' hα₄'
    obtain ⟨q, s, hs, ha4', ha2', _, _, hb1'⟩ := regime2_gl2_eqs h2 hiso
    have hα4 : α₄ ≠ 0 := fun h0 ↦ hα₄' (by linear_combination ha4' + s ^ 2 * h0)
    have hq : q = 0 :=
      (mul_eq_zero.mp (by linear_combination -ha2' : s * α₄ * q = 0)).resolve_left
        (mul_ne_zero hs hα4)
    subst hq; exact False.elim (hs (by linear_combination hb1'))
  · rename_i α₁ α₄ β₂ α₁'
    obtain ⟨q, s, hs, ha4', _, _, hβ2', hb1'⟩ := regime2_gl2_eqs h2 hiso
    have hα40 : α₄ = 0 :=
      (mul_eq_zero.mp (by linear_combination -ha4')).resolve_right (pow_ne_zero 2 hs)
    subst hα40; have hβ2 : β₂ = 1 := by linear_combination -hβ2'
    exact False.elim (hs (by linear_combination hb1' + q * h2 + q * hβ2))
  · rename_i α₁ α₄ β₂ α₁' α₄' β₂'
    obtain ⟨q, s, hs, ha4', ha2', hα1', hβ2', _⟩ := regime2_gl2_eqs h2 hiso
    have hq2 : α₄ * q ^ 2 = 0 := by
      have h : α₄ * q = 0 := (mul_eq_zero.mp (by linear_combination -ha2')).resolve_left hs
      linear_combination q * h
    exact ⟨by linear_combination -hα1' - hq2, by linear_combination -hβ2' - hq2,
      s, hs, by linear_combination ha4'⟩
  · rename_i α₁ α₄ β₂ α₁' β₁' β₂'
    obtain ⟨_, s, hs, ha4', ha2', _, _, _⟩ := regime2_gl2_eqs h2 hiso
    have hα40 : α₄ = 0 :=
      (mul_eq_zero.mp (by linear_combination -ha4')).resolve_right (pow_ne_zero 2 hs)
    subst hα40; exact False.elim (one_ne_zero (α := F) (by linear_combination ha2'))
  · rename_i α₁ β₁ β₂ α₁' α₄' β₂' hα₄'
    obtain ⟨_, _, _, ha4', _, _, _, _⟩ := regime2_gl2_eqs h2 hiso
    exact False.elim (hα₄' (by linear_combination ha4'))
  · rename_i α₁ β₁ β₂ α₁'
    obtain ⟨_, s, hs, _, ha2', _, _, _⟩ := regime2_gl2_eqs h2 hiso
    exact False.elim (hs (by linear_combination -ha2'))
  · rename_i α₁ β₁ β₂ α₁' α₄' β₂'
    obtain ⟨_, s, hs, _, ha2', _, _, _⟩ := regime2_gl2_eqs h2 hiso
    exact False.elim (hs (by linear_combination -ha2'))
  · rename_i α₁ β₁ β₂ α₁' β₁' β₂'
    obtain ⟨q, s, _, _, ha2', hα1', hβ2', hb1'⟩ := regime2_gl2_eqs h2 hiso
    have hs1 : s = 1 := by linear_combination -ha2'
    subst hs1; exact ⟨by linear_combination -hα1', by linear_combination -hβ2', q,
      by linear_combination hb1'⟩

private lemma unique_regime3 (h2 : (2 : F) = 0) {c₁ c₂ : CatalogChar2 F}
    (hl₁ : l1 c₁.matrix = 0 ∧ l2 c₁.matrix = 0)
    (hl₂ : l1 c₂.matrix = 0 ∧ l2 c₂.matrix = 0)
    (hr₁ : ¬(r1 c₁.matrix = 0 ∧ r2 c₁.matrix = 0))
    (hr₂ : ¬(r1 c₂.matrix = 0 ∧ r2 c₂.matrix = 0))
    (hiso : IsoMat c₁.matrix c₂.matrix) : EquivChar2 c₁ c₂ := by
  have ht₁ := trace_values_catalog h2 c₁
  have ht₂ := trace_values_catalog h2 c₂
  cases c₁ <;> cases c₂
  all_goals try exact False.elim (ht₁.2 hl₁)
  all_goals try exact False.elim (hr₁ ht₁.2.2)
  all_goals try exact False.elim (ht₂.2 hl₂)
  all_goals try exact False.elim (hr₂ ht₂.2.2)
  · rename_i α₁ α₄ hα₄ α₁' α₄' hα₄'
    obtain ⟨q, s, hs, ha4', ha2', hα1', hb1'⟩ := regime3_gl2_eqs h2 hiso
    have hq : q = 0 :=
      (mul_eq_zero.mp (by linear_combination -ha2' : s * α₄ * q = 0)).resolve_left
        (mul_ne_zero hs hα₄)
    subst hq; have hs1 : s = 1 := by linear_combination -hb1' + (s - 1) * h2
    subst hs1; exact ⟨by linear_combination -hα1', by linear_combination -ha4'⟩
  · rename_i α₁ α₄ hα₄
    obtain ⟨_, s, hs, ha4', _, _, _⟩ := regime3_gl2_eqs h2 hiso
    exact False.elim (mul_ne_zero hα₄ (pow_ne_zero 2 hs) (by linear_combination -ha4'))
  · rename_i α₁ α₄ hα₄ α₁' α₄'
    obtain ⟨q, s, hs, _, ha2', _, hb1'⟩ := regime3_gl2_eqs h2 hiso
    have hq : q = 0 :=
      (mul_eq_zero.mp (by linear_combination -ha2' : s * α₄ * q = 0)).resolve_left
        (mul_ne_zero hs hα₄)
    subst hq; exact False.elim (one_ne_zero (α := F) (by linear_combination -hb1'))
  · rename_i α₁ α₄ hα₄ α₁' β₁'
    obtain ⟨_, s, hs, ha4', _, _, _⟩ := regime3_gl2_eqs h2 hiso
    exact False.elim (mul_ne_zero hα₄ (pow_ne_zero 2 hs) (by linear_combination -ha4'))
  · rename_i α₁' α₄' hα₄'
    obtain ⟨_, _, _, ha4', _, _, _⟩ := regime3_gl2_eqs h2 hiso
    exact False.elim (hα₄' (by linear_combination ha4'))
  · trivial
  · rename_i α₁' α₄'
    obtain ⟨q, _, _, _, _, hα1', hb1'⟩ := regime3_gl2_eqs h2 hiso
    have hα1 : α₁' = 1 := by linear_combination hα1'
    subst hα1; exact False.elim (one_ne_zero (α := F) (by linear_combination -hb1' - q * h2))
  · rename_i α₁' β₁'
    obtain ⟨_, _, _, _, ha2', _, _⟩ := regime3_gl2_eqs h2 hiso
    exact False.elim (one_ne_zero (α := F) (by linear_combination ha2'))
  · rename_i α₁ α₄ α₁' α₄' hα₄'
    obtain ⟨q, s, hs, ha4', ha2', _, hb1'⟩ := regime3_gl2_eqs h2 hiso
    have hα4 : α₄ ≠ 0 := fun h0 ↦ hα₄' (by linear_combination ha4' + s ^ 2 * h0)
    have hq : q = 0 :=
      (mul_eq_zero.mp (by linear_combination -ha2' : s * α₄ * q = 0)).resolve_left
        (mul_ne_zero hs hα4)
    subst hq; exact False.elim (hs (by linear_combination hb1'))
  · rename_i α₁ α₄
    obtain ⟨q, s, hs, ha4', _, hα1', hb1'⟩ := regime3_gl2_eqs h2 hiso
    have hα40 : α₄ = 0 :=
      (mul_eq_zero.mp (by linear_combination -ha4')).resolve_right (pow_ne_zero 2 hs)
    subst hα40; have hα1 : α₁ = 1 := by linear_combination -hα1'
    exact False.elim (hs (by linear_combination hb1' + q * h2 + q * hα1))
  · rename_i α₁ α₄ α₁' α₄'
    obtain ⟨q, s, hs, ha4', ha2', hα1', _⟩ := regime3_gl2_eqs h2 hiso
    have hq2 : α₄ * q ^ 2 = 0 := by
      have h : α₄ * q = 0 := (mul_eq_zero.mp (by linear_combination -ha2')).resolve_left hs
      linear_combination q * h
    exact ⟨by linear_combination -hα1' - hq2, s, hs, by linear_combination ha4'⟩
  · rename_i α₁ α₄ α₁' β₁'
    obtain ⟨_, s, hs, ha4', ha2', _, _⟩ := regime3_gl2_eqs h2 hiso
    have hα40 : α₄ = 0 :=
      (mul_eq_zero.mp (by linear_combination -ha4')).resolve_right (pow_ne_zero 2 hs)
    subst hα40; exact False.elim (one_ne_zero (α := F) (by linear_combination ha2'))
  · rename_i α₁ β₁ α₁' α₄' hα₄'
    obtain ⟨_, _, _, ha4', _, _, _⟩ := regime3_gl2_eqs h2 hiso
    exact False.elim (hα₄' (by linear_combination ha4'))
  · rename_i α₁ β₁
    obtain ⟨_, s, hs, _, ha2', _, _⟩ := regime3_gl2_eqs h2 hiso
    exact False.elim (hs (by linear_combination -ha2'))
  · rename_i α₁ β₁ α₁' α₄'
    obtain ⟨_, s, hs, _, ha2', _, _⟩ := regime3_gl2_eqs h2 hiso
    exact False.elim (hs (by linear_combination -ha2'))
  · rename_i α₁ β₁ α₁' β₁'
    obtain ⟨q, s, _, _, ha2', hα1', hb1'⟩ := regime3_gl2_eqs h2 hiso
    have hs1 : s = 1 := by linear_combination -ha2'
    subst hs1; exact ⟨by linear_combination -hα1', q, by linear_combination hb1'⟩

private lemma noRoot_matA8_2_cubic (h2 : (2 : F) = 0) (β₁ : F) (hβ₁ : NoRootA8_2 β₁) :
    ∀ x y : F, (x ≠ 0 ∨ y ≠ 0) → cubic (matA8_2 β₁) x y ≠ 0 := by
  have h11 : (1 : F) + 1 = 0 := by rw [one_add_one_eq_two, h2]
  intro x y hxy hcub
  change β₁ * x ^ 3 + 0 * x ^ 2 * y + 1 * x * y ^ 2 + 1 * y ^ 3 = 0 at hcub
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := hxy.resolve_right (not_not.mpr rfl)
    have hβ₁0 : β₁ = 0 := (mul_eq_zero.mp
      (by linear_combination hcub : β₁ * x ^ 3 = 0)).resolve_right (pow_ne_zero 3 hx)
    have h1 := hβ₁ 1; simp [hβ₁0, h11] at h1
  · apply hβ₁ (x * y⁻¹)
    apply mul_eq_zero_of_left; apply mul_left_cancel₀ (pow_ne_zero 3 hy)
    field_simp [hy]; linear_combination hcub

private lemma noRoot_matA9_2_cubic (β₁ : F) (hβ₁ : NoRootA9_2 β₁) :
    ∀ x y : F, (x ≠ 0 ∨ y ≠ 0) → cubic (matA9_2 β₁) x y ≠ 0 := by
  intro x y hxy hcub
  change β₁ * x ^ 3 + 0 * x ^ 2 * y + 0 * x * y ^ 2 + 1 * y ^ 3 = 0 at hcub
  by_cases hx : x = 0
  · subst hx; exact pow_ne_zero 3 (hxy.resolve_left (not_not.mpr rfl)) (by linear_combination hcub)
  · apply hβ₁ (y * x⁻¹); apply mul_left_cancel₀ (pow_ne_zero 3 hx)
    field_simp [hx]; linear_combination hcub

private lemma unique_a8_a8 (h2 : (2 : F) = 0) {β₁ β₁' : F} (_hβ₁ : NoRootA8_2 β₁)
    (hβ₁' : NoRootA8_2 β₁') (hiso : IsoMat (matA8_2 β₁) (matA8_2 β₁')) :
    β₁' = β₁ ∨ ∃ a : F, β₁' = beta1Prime2 β₁ a := by
  have h11 : (1 : F) + 1 = 0 := by rw [one_add_one_eq_two, h2]
  change IsoMat ⟨0, 1, 1, 1, β₁, 0, 0, 1⟩ ⟨0, 1, 1, 1, β₁', 0, 0, 1⟩ at hiso
  rw [isoMat_iff_exists_gl2] at hiso
  rcases hiso with ⟨p, q, r, s, hdet, e1, e2, e3, e4, _, _, e7, e8⟩
  dsimp only at e1 e2 e3 e4 e7 e8
  by_cases hq : q = 0
  · subst hq
    have ⟨hp, hs⟩ : p ≠ 0 ∧ s ≠ 0 := by simpa using hdet
    have hβ₁'_ne : β₁' ≠ 0 := fun h0 ↦ by have h1 := hβ₁' 1; simp [h0, h11] at h1
    have hr : r = 0 := (mul_eq_zero.mp (by linear_combination e1)).resolve_left hβ₁'_ne
    subst hr
    have hs1 : s = 1 := sub_eq_zero.mp
      ((mul_eq_zero.mp (by linear_combination -e3 : p * (s - 1) = 0)).resolve_left hp)
    subst hs1
    have hp1 : p = 1 := by linear_combination e7
    subst hp1; exact Or.inl (by linear_combination e2)
  · refine Or.inr ⟨p * q⁻¹, ?_⟩
    have hp : p = (p * q⁻¹) * q := by field_simp [hq]
    rw [hp] at hdet e1 e2 e3 e4 e7
    generalize p * q⁻¹ = a at hp hdet e1 e2 e3 e4 e7 ⊢
    have hs_eq : s = 1 + β₁ * a * r := by
      apply mul_left_cancel₀ hq; linear_combination -e4 - (β₁ * a * q * r) * h2
    have hD_eq : (β₁ * a ^ 2 + β₁ * a + 1) * r = 1 := by
      apply mul_left_cancel₀ hq
      linear_combination -e3 + (a * q + q) * hs_eq +
        (β₁ * a ^ 2 * q * r + β₁ * a * q * r - a * q * s - q * s + a * q) * h2
    have hD : β₁ * a ^ 2 + β₁ * a + 1 ≠ 0 := fun h0 ↦
      one_ne_zero (by linear_combination -hD_eq + r * h0 : (1 : F) = 0)
    have hDs : (β₁ * a ^ 2 + β₁ * a + 1) * s = β₁ * a ^ 2 + 1 := by
      linear_combination (β₁ * a ^ 2 + β₁ * a + 1) * hs_eq + (β₁ * a) * hD_eq + (β₁ * a) * h2
    have hDq : (β₁ * a ^ 2 + β₁ * a + 1) ^ 2 * q = β₁ ^ 2 * a ^ 3 + β₁ * a + β₁ := by
      have hq' : q = β₁ * r ^ 2 + s ^ 2 - s := by linear_combination e8
      linear_combination (β₁ * a ^ 2 + β₁ * a + 1) ^ 2 * hq' +
        β₁ * ((β₁ * a ^ 2 + β₁ * a + 1) * r + 1) * hD_eq +
        ((β₁ * a ^ 2 + β₁ * a + 1) * s - β₁ * a) * hDs -
        (β₁ ^ 2 * a ^ 3 + β₁ * a) * h2
    have hD3 : (β₁ * a ^ 2 + β₁ * a + 1) ^ 3 ≠ 0 := pow_ne_zero 3 hD
    change β₁' = (β₁ ^ 2 * a ^ 3 + β₁ * a + β₁) ^ 2 / (β₁ * a ^ 2 + β₁ * a + 1) ^ 3
    apply mul_left_cancel₀ hD3; rw [mul_div_cancel₀ _ hD3]
    have hβ1'_r : β₁' * r = q ^ 2 := by linear_combination e1 + (a * q ^ 2) * h2
    linear_combination (β₁ * a ^ 2 + β₁ * a + 1) ^ 4 * hβ1'_r -
      ((β₁ * a ^ 2 + β₁ * a + 1) ^ 3 * β₁') * hD_eq +
      ((β₁ * a ^ 2 + β₁ * a + 1) ^ 2 * q + β₁ ^ 2 * a ^ 3 + β₁ * a + β₁) * hDq

private lemma unique_a8_a9 (h2 : (2 : F) = 0) {β₁ β₁' : F} (hβ₁ : NoRootA8_2 β₁)
    (hiso : IsoMat (matA8_2 β₁) (matA9_2 β₁')) : False := by
  have h11 : (1 : F) + 1 = 0 := by rw [one_add_one_eq_two, h2]
  change IsoMat ⟨0, 1, 1, 1, β₁, 0, 0, 1⟩ ⟨0, 0, 0, 1, β₁', 0, 0, 0⟩ at hiso
  rw [isoMat_iff_exists_gl2] at hiso
  rcases hiso with ⟨p, q, r, s, hdet, _, _, e3, e4, _, _, _, _⟩
  dsimp only at e3 e4
  have hβ₁0 : β₁ ≠ 0 := fun h0 ↦ by have h1 := hβ₁ 1; simp [h0, h11] at h1
  have hr : r ≠ 0 := by
    intro hr0; subst hr0
    have ⟨_, hs⟩ : p ≠ 0 ∧ s ≠ 0 := by simpa using hdet
    have hq0 : q = 0 := (mul_eq_zero.mp (by linear_combination -e4)).resolve_right hs
    subst hq0; exact hdet (by linear_combination -e3)
  have hq : q ≠ 0 := by
    intro hq0; subst hq0
    have hbp0 : β₁ * p = 0 :=
      (mul_eq_zero.mp (by linear_combination -e4 : (β₁ * p) * r = 0)).resolve_right hr
    have hp0 : p = 0 := (mul_eq_zero.mp hbp0).resolve_left hβ₁0
    subst hp0; simp at hdet
  have hp : p = (p * q⁻¹) * q := by field_simp [hq]
  generalize p * q⁻¹ = t at hp
  have hs : s = β₁ * t * r := by
    apply mul_left_cancel₀ hq
    linear_combination -e4 - β₁ * r * (sub_eq_zero.mpr hp) - (β₁ * q * r * t) * h2
  have hquad : q * r * (β₁ * t ^ 2 + β₁ * t + 1) = 0 := by
    linear_combination -e3 - s * (sub_eq_zero.mpr hp) - (t * q + q) * hs
  have hq0 : β₁ * t ^ 2 + β₁ * t + 1 = 0 :=
    (mul_eq_zero.mp hquad).resolve_left (mul_ne_zero hq hr)
  exact hβ₁ t (by simp [hq0])

private lemma unique_a9_a9 {β₁ β₁' : F} (hβ₁0 : β₁ ≠ 0)
    (hiso : IsoMat (matA9_2 β₁) (matA9_2 β₁')) :
    ∃ a : F, a ≠ 0 ∧ (β₁' = a ^ 3 * β₁ ∨ β₁' = a ^ 3 * β₁⁻¹) := by
  change IsoMat ⟨0, 0, 0, 1, β₁, 0, 0, 0⟩ ⟨0, 0, 0, 1, β₁', 0, 0, 0⟩ at hiso
  rw [isoMat_iff_exists_gl2] at hiso
  rcases hiso with ⟨p, q, r, s, hdet, e1, e2, e3, _, _, _, e7, e8⟩
  dsimp only at e1 e2 e3 e7 e8
  by_cases hq : q = 0
  · subst hq
    have ⟨_, hs⟩ : p ≠ 0 ∧ s ≠ 0 := by simpa using hdet
    have hr2 : r ^ 2 = 0 := (mul_eq_zero.mp (by linear_combination -e8)).resolve_left hβ₁0
    have hr : r = 0 := sq_eq_zero_iff.mp hr2
    subst hr
    have hp : p = s ^ 2 := by linear_combination e7
    subst hp
    refine ⟨s, hs, Or.inl ?_⟩; apply mul_left_cancel₀ hs; linear_combination e2
  · have hs : s = 0 := (mul_eq_zero.mp (by linear_combination -e3)).resolve_left hq
    subst hs
    have hp : p = 0 := by linear_combination e7
    subst hp
    have hr : r ≠ 0 := fun hr0 ↦ by subst hr0; simp at hdet
    have hq_val : q = β₁ * r ^ 2 := by linear_combination e8
    subst hq_val
    refine ⟨β₁ * r, mul_ne_zero hβ₁0 hr, Or.inr ?_⟩
    have h1 : β₁' * r = β₁ ^ 2 * r ^ 4 := by linear_combination e1
    exact mul_left_cancel₀ hr (by rw [mul_comm r β₁', h1]; field_simp [hβ₁0])

private lemma unique_a10_a10 (h2 : (2 : F) = 0) (β₁ β₁' : F)
    (hiso : IsoMat (matA10_2 β₁) (matA10_2 β₁')) :
    ∃ a : F, β₁' = β₁ + a + a ^ 2 := by
  change IsoMat ⟨1, 1, 1, 0, β₁, 1, 1, 1⟩ ⟨1, 1, 1, 0, β₁', 1, 1, 1⟩ at hiso
  rw [isoMat_iff_exists_gl2] at hiso
  rcases hiso with ⟨p, q, r, s, hdet, e1, e2, _, _, _, _, e7, e8⟩
  dsimp only at e1 e2 e7 e8
  have hr_cases : r = 0 ∨ r = 1 := by
    rcases mul_eq_zero.mp (by linear_combination -e7 - (r * s) * h2 : r * (r - 1) = 0) with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases hr_cases with hr0 | hr1
  · subst hr0
    have ⟨hp, hs⟩ : p ≠ 0 ∧ s ≠ 0 := by simpa using hdet
    have hp1 : p = 1 := sub_eq_zero.mp
      ((mul_eq_zero.mp (by linear_combination -e1 - (p * q) * h2 : p * (p - 1) = 0)).resolve_left
        hp)
    have hs1 : s = 1 := sub_eq_zero.mp
      ((mul_eq_zero.mp (by linear_combination -e8 : s * (s - 1) = 0)).resolve_left hs)
    subst hp1 hs1; exact ⟨q, by linear_combination e2⟩
  · subst hr1; exact ⟨p + s, by linear_combination e1 + e8 + (p * q - p * s - p) * h2⟩

private lemma unique_a11_a11 (h2 : (2 : F) = 0) (β₁ β₁' : F)
    (hiso : IsoMat (matA11_2 β₁) (matA11_2 β₁')) :
    ∃ a b : F, b ≠ 0 ∧ β₁' = b ^ 2 * (β₁ + a ^ 2) := by
  change IsoMat ⟨0, 1, 1, 0, β₁, 0, 0, 1⟩ ⟨0, 1, 1, 0, β₁', 0, 0, 1⟩ at hiso
  rw [isoMat_iff_exists_gl2] at hiso
  rcases hiso with ⟨p, q, r, s, hdet, _, e2, e3, _, _, _, e7, _⟩
  dsimp only at e2 e3 e7
  have hr : r = 0 := by linear_combination e7 + (r * s) * h2
  subst hr; have ⟨hp, _⟩ : p ≠ 0 ∧ s ≠ 0 := by simpa using hdet
  have hs1 : s = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -e3 : p * (s - 1) = 0)).resolve_left hp)
  subst hs1; refine ⟨q * p⁻¹, p, hp, ?_⟩; field_simp [hp]; linear_combination e2

private lemma unique_a10_a11 (h2 : (2 : F) = 0) (β₁ β₁' : F)
    (hiso : IsoMat (matA10_2 β₁) (matA11_2 β₁')) : False := by
  change IsoMat ⟨1, 1, 1, 0, β₁, 1, 1, 1⟩ ⟨0, 1, 1, 0, β₁', 0, 0, 1⟩ at hiso
  rw [isoMat_iff_exists_gl2] at hiso
  rcases hiso with ⟨p, q, r, s, hdet, _, _, e3, e4, _, _, e7, e8⟩
  dsimp only at e3 e4 e7 e8
  have hr_cases : r = 0 ∨ r = 1 := by
    rcases mul_eq_zero.mp (by linear_combination -e7 - (r * s) * h2 : r * (r - 1) = 0) with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases hr_cases with hr0 | hr1
  · subst hr0
    have ⟨_, hs⟩ : p ≠ 0 ∧ s ≠ 0 := by simpa using hdet
    have hs1 : s = 1 := sub_eq_zero.mp
      ((mul_eq_zero.mp (by linear_combination -e8 : s * (s - 1) = 0)).resolve_left hs)
    subst hs1
    have hp0 : p = 0 := by linear_combination -e4
    subst hp0; simp at hdet
  · subst hr1; exact hdet (by linear_combination -e3 - q * h2)

private lemma not_isoMat_a12_of_idempotent {M : StructConst2 F}
    (hidem : (⟨0, 1⟩ : StructConst2Alg M) * ⟨0, 1⟩ = ⟨0, 1⟩)
    (hiso : IsoMat M (matA12_2 F)) : False := by
  rcases hiso with ⟨e⟩
  have h0 : ∀ x y z : StructConst2Alg (matA12_2 F), (x * y) * z = 0 := by
    intro x y z
    have hxy : (x * y).fst = 0 := by
      change (0 : F) * x.fst * y.fst + 0 * x.fst * y.snd +
        0 * x.snd * y.fst + 0 * x.snd * y.snd = 0; ring
    ext
    · change (0 : F) * (x * y).fst * z.fst + 0 * (x * y).fst * z.snd +
        0 * (x * y).snd * z.fst + 0 * (x * y).snd * z.snd = 0; ring
    · change (1 : F) * (x * y).fst * z.fst + 0 * (x * y).fst * z.snd +
        0 * (x * y).snd * z.fst + 0 * (x * y).snd * z.snd = 0; rw [hxy]; ring
  have h1 := e.injective (show e ((⟨0, 1⟩ * ⟨0, 1⟩) * ⟨0, 1⟩) = e 0 by
    rw [map_mul, map_mul, h0, map_zero])
  rw [hidem, hidem] at h1
  have h2 := congrArg StructConst2Alg.snd h1; simp at h2

private lemma unique_regime4 (h2 : (2 : F) = 0) {c₁ c₂ : CatalogChar2 F}
    (hl₁ : l1 c₁.matrix = 0 ∧ l2 c₁.matrix = 0)
    (hl₂ : l1 c₂.matrix = 0 ∧ l2 c₂.matrix = 0)
    (hr₁ : r1 c₁.matrix = 0 ∧ r2 c₁.matrix = 0)
    (hr₂ : r1 c₂.matrix = 0 ∧ r2 c₂.matrix = 0)
    (hiso : IsoMat c₁.matrix c₂.matrix) : EquivChar2 c₁ c₂ := by
  have ht₁ := trace_values_catalog h2 c₁
  have ht₂ := trace_values_catalog h2 c₂
  have hcomm₁ : l1 c₁.matrix = 0 ∧ l2 c₁.matrix = 0 ∧ r1 c₁.matrix = 0 ∧ r2 c₁.matrix = 0 :=
    ⟨hl₁.1, hl₁.2, hr₁.1, hr₁.2⟩
  have hcomm₂ : l1 c₂.matrix = 0 ∧ l2 c₂.matrix = 0 ∧ r1 c₂.matrix = 0 ∧ r2 c₂.matrix = 0 :=
    ⟨hl₂.1, hl₂.2, hr₂.1, hr₂.2⟩
  have hnr_imp : (∀ x y : F, (x ≠ 0 ∨ y ≠ 0) → cubic c₁.matrix x y ≠ 0) →
      (∃ u v : F, (u ≠ 0 ∨ v ≠ 0) ∧ cubic c₂.matrix u v = 0) → False := by
    intro hnr hroot
    obtain ⟨x, y, hxy, hcub⟩ := hasNonzeroRoot_of_isoMat h2 (isoMat_symm hiso) hcomm₂ hroot
    exact hnr x y hxy hcub
  have hidem10 : ∀ β₁ : F, (⟨0, 1⟩ : StructConst2Alg (matA10_2 β₁)) * ⟨0, 1⟩ = ⟨0, 1⟩ :=
    fun _ ↦ by ext <;> simp <;> rfl
  have hidem11 : ∀ β₁ : F, (⟨0, 1⟩ : StructConst2Alg (matA11_2 β₁)) * ⟨0, 1⟩ = ⟨0, 1⟩ :=
    fun _ ↦ by ext <;> simp <;> rfl
  have hcub10 : ∀ β₁ : F, cubic (matA10_2 β₁) 0 1 = 0 := fun _ ↦ by simp [cubic]; rfl
  have hcub11 : ∀ β₁ : F, cubic (matA11_2 β₁) 0 1 = 0 := fun _ ↦ by simp [cubic]; rfl
  have hcub12 : cubic (matA12_2 F) 0 1 = 0 := by simp [cubic]; rfl
  cases c₁ <;> cases c₂
  all_goals try exact False.elim (ht₁.2 hl₁)
  all_goals try exact False.elim (ht₁.2.2 hr₁)
  all_goals try exact False.elim (ht₂.2 hl₂)
  all_goals try exact False.elim (ht₂.2.2 hr₂)
  · rename_i β₁ hβ₁ β₁' hβ₁'; exact unique_a8_a8 h2 hβ₁ hβ₁' hiso
  · rename_i β₁ hβ₁ β₁' _ _; exact False.elim (unique_a8_a9 h2 hβ₁ hiso)
  · rename_i β₁ hβ₁ β₁'
    exact False.elim (hnr_imp (noRoot_matA8_2_cubic h2 β₁ hβ₁)
      ⟨0, 1, Or.inr one_ne_zero, hcub10 β₁'⟩)
  · rename_i β₁ hβ₁ β₁'
    exact False.elim (hnr_imp (noRoot_matA8_2_cubic h2 β₁ hβ₁)
      ⟨0, 1, Or.inr one_ne_zero, hcub11 β₁'⟩)
  · rename_i β₁ hβ₁
    exact False.elim (hnr_imp (noRoot_matA8_2_cubic h2 β₁ hβ₁)
      ⟨0, 1, Or.inr one_ne_zero, hcub12⟩)
  · rename_i β₁ _ _ β₁' hβ₁'; exact False.elim (unique_a8_a9 h2 hβ₁' (isoMat_symm hiso))
  · rename_i β₁ hβ₁0 _ β₁' _ _; exact unique_a9_a9 hβ₁0 hiso
  · rename_i β₁ _ hβ₁ β₁'
    exact False.elim (hnr_imp (noRoot_matA9_2_cubic β₁ hβ₁) ⟨0, 1, Or.inr one_ne_zero, hcub10 β₁'⟩)
  · rename_i β₁ _ hβ₁ β₁'
    exact False.elim (hnr_imp (noRoot_matA9_2_cubic β₁ hβ₁) ⟨0, 1, Or.inr one_ne_zero, hcub11 β₁'⟩)
  · rename_i β₁ _ hβ₁
    exact False.elim (hnr_imp (noRoot_matA9_2_cubic β₁ hβ₁) ⟨0, 1, Or.inr one_ne_zero, hcub12⟩)
  · rename_i β₁ β₁' hβ₁'
    obtain ⟨u, v, huv, hcub⟩ := hasNonzeroRoot_of_isoMat h2 hiso hcomm₁
      ⟨0, 1, Or.inr one_ne_zero, hcub10 β₁⟩
    exact False.elim (noRoot_matA8_2_cubic h2 β₁' hβ₁' u v huv hcub)
  · rename_i β₁ β₁' _ hβ₁'
    obtain ⟨u, v, huv, hcub⟩ := hasNonzeroRoot_of_isoMat h2 hiso hcomm₁
      ⟨0, 1, Or.inr one_ne_zero, hcub10 β₁⟩
    exact False.elim (noRoot_matA9_2_cubic β₁' hβ₁' u v huv hcub)
  · rename_i β₁ β₁'; exact unique_a10_a10 h2 β₁ β₁' hiso
  · rename_i β₁ β₁'; exact False.elim (unique_a10_a11 h2 β₁ β₁' hiso)
  · rename_i β₁; exact False.elim (not_isoMat_a12_of_idempotent (hidem10 β₁) hiso)
  · rename_i β₁ β₁' hβ₁'
    obtain ⟨u, v, huv, hcub⟩ := hasNonzeroRoot_of_isoMat h2 hiso hcomm₁
      ⟨0, 1, Or.inr one_ne_zero, hcub11 β₁⟩
    exact False.elim (noRoot_matA8_2_cubic h2 β₁' hβ₁' u v huv hcub)
  · rename_i β₁ β₁' _ hβ₁'
    obtain ⟨u, v, huv, hcub⟩ := hasNonzeroRoot_of_isoMat h2 hiso hcomm₁
      ⟨0, 1, Or.inr one_ne_zero, hcub11 β₁⟩
    exact False.elim (noRoot_matA9_2_cubic β₁' hβ₁' u v huv hcub)
  · rename_i β₁ β₁'; exact False.elim (unique_a10_a11 h2 β₁' β₁ (isoMat_symm hiso))
  · rename_i β₁ β₁'; exact unique_a11_a11 h2 β₁ β₁' hiso
  · rename_i β₁; exact False.elim (not_isoMat_a12_of_idempotent (hidem11 β₁) hiso)
  · rename_i β₁' hβ₁'
    obtain ⟨u, v, huv, hcub⟩ := hasNonzeroRoot_of_isoMat h2 hiso hcomm₁
      ⟨0, 1, Or.inr one_ne_zero, hcub12⟩
    exact False.elim (noRoot_matA8_2_cubic h2 β₁' hβ₁' u v huv hcub)
  · rename_i β₁' _ hβ₁'
    obtain ⟨u, v, huv, hcub⟩ := hasNonzeroRoot_of_isoMat h2 hiso hcomm₁
      ⟨0, 1, Or.inr one_ne_zero, hcub12⟩
    exact False.elim (noRoot_matA9_2_cubic β₁' hβ₁' u v huv hcub)
  · rename_i β₁'
    exact False.elim (not_isoMat_a12_of_idempotent (hidem10 β₁') (isoMat_symm hiso))
  · rename_i β₁'
    exact False.elim (not_isoMat_a12_of_idempotent (hidem11 β₁') (isoMat_symm hiso))
  · trivial

private lemma equivChar2_of_isoMat (h2 : (2 : F) = 0) {c₁ c₂ : CatalogChar2 F}
    (hiso : IsoMat c₁.matrix c₂.matrix) : EquivChar2 c₁ c₂ := by
  obtain ⟨hD_iff, hl_iff, hr_iff⟩ := regime_invariants_of_isoMat hiso
  have ht₁ := trace_values_catalog h2 c₁
  have ht₂ := trace_values_catalog h2 c₂
  by_cases hD₁ : traceDet c₁.matrix ≠ 0
  · have hD₂ : traceDet c₂.matrix ≠ 0 := hD_iff.mp hD₁
    cases c₁ <;> cases c₂
    all_goals try exact False.elim (hD₁ ht₁.1)
    all_goals try exact False.elim (hD₂ ht₂.1)
    rename_i α₁ α₂ α₄ β₁ α₁' α₂' α₄' β₁'
    exact unique_regime1 h2 α₁ α₂ α₄ β₁ α₁' α₂' α₄' β₁' hiso
  · push Not at hD₁
    by_cases hl₁ : l1 c₁.matrix = 0 ∧ l2 c₁.matrix = 0
    · have hl₂ : l1 c₂.matrix = 0 ∧ l2 c₂.matrix = 0 := hl_iff.mp hl₁
      by_cases hr₁ : r1 c₁.matrix = 0 ∧ r2 c₁.matrix = 0
      · have hr₂ : r1 c₂.matrix = 0 ∧ r2 c₂.matrix = 0 := hr_iff.mp hr₁
        exact unique_regime4 h2 hl₁ hl₂ hr₁ hr₂ hiso
      · have hr₂ : ¬(r1 c₂.matrix = 0 ∧ r2 c₂.matrix = 0) := fun h ↦ hr₁ (hr_iff.mpr h)
        exact unique_regime3 h2 hl₁ hl₂ hr₁ hr₂ hiso
    · have hl₂ : ¬(l1 c₂.matrix = 0 ∧ l2 c₂.matrix = 0) := fun h ↦ hl₁ (hl_iff.mpr h)
      exact unique_regime2 h2 hl₁ hl₂ hD₁ hiso

end Helpers

/-! ### Theorem 2: Classification over fields of characteristic 2 -/

/-- **Theorem 2** of Asrorov–Bekbaev–Rakhimov (`arXiv:2304.00491v3`): every
non-trivial two-dimensional nonassociative algebra `A` over a field `F` with `(2 : F) = 0` is
isomorphic to `StructConst2Alg c.matrix` for some catalog entry `c : CatalogChar2 F`, and any two
such catalog entries are related by `EquivChar2`. -/
theorem classification_char_eq_two {F : Type*} [Field F] (h2 : (2 : F) = 0)
    (A : Type*) [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    (hdim : Module.finrank F A = 2)
    (hnontriv : ∃ x y : A, x * y ≠ 0) :
    (∃ c : CatalogChar2 F,
      Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg c.matrix))) ∧
    (∀ c₁ c₂ : CatalogChar2 F,
      Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg c₁.matrix)) →
      Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg c₂.matrix)) →
      EquivChar2 c₁ c₂) := by
  obtain ⟨M, ⟨e₀⟩⟩ := StructConst2Alg.exists_iso_of_finrank_eq_two (F := F) hdim
  have hM : M ≠ 0 := by
    rw [← StructConst2Alg.nontrivialMul_iff]
    rcases hnontriv with ⟨x, y, hxy⟩
    refine ⟨e₀ x, e₀ y, fun h0 ↦ hxy (e₀.injective ?_)⟩
    rw [map_mul, map_zero]; exact h0
  constructor
  · obtain ⟨c, ⟨e₁⟩⟩ := exists_catalogChar2 h2 hM
    exact ⟨c, ⟨e₀.trans e₁⟩⟩
  · intro c₁ c₂ ⟨e₁⟩ ⟨e₂⟩
    exact equivChar2_of_isoMat h2 ⟨e₁.symm.trans e₂⟩

/-- Quotient-class uniqueness corollary of Theorem 2: every non-trivial two-dimensional algebra `A`
over a field `F` with `(2 : F) = 0` determines a unique isomorphism class in
`Quot (@EquivChar2 F _)`. -/
theorem classification_char_eq_two_quot {F : Type*} [Field F] (h2 : (2 : F) = 0)
    (A : Type*) [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    (hdim : Module.finrank F A = 2)
    (hnontriv : ∃ x y : A, x * y ≠ 0) :
    ∃! cl : Quot (@EquivChar2 F _), ∃ c : CatalogChar2 F,
      Quot.mk (@EquivChar2 F _) c = cl ∧
      Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg c.matrix)) := by
  obtain ⟨⟨c, hc⟩, huniq⟩ := classification_char_eq_two h2 A hdim hnontriv
  refine ⟨Quot.mk (@EquivChar2 F _) c, ⟨c, rfl, hc⟩, ?_⟩
  rintro cl' ⟨c', rfl, hc'⟩; exact Quot.sound (huniq c' c hc' hc)

end Papers.arxiv_2304_00491
