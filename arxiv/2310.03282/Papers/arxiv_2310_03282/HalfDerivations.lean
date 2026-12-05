module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henan Wu, Wenting Zhang, "Transposed
   Poisson Structures on the planar Galilean conformal algebra", arXiv:2310.03282,
   https://arxiv.org/abs/2310.03282v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.DeltaDerivation.Graded
public import Papers.arxiv_2310_03282.Algebra

import Papers.arxiv_2310_03282.Recurrence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Half-Derivations of the Planar Galilean Conformal Algebra

Classification of all homogeneous and general $\frac{1}{2}$-derivations on the planar Galilean
conformal algebra `PlanarGalileanConformal K` over any field `K` of characteristic zero: every
nonzero-degree homogeneous $\frac{1}{2}$-derivation vanishes, every degree-zero homogeneous
$\frac{1}{2}$-derivation is a scalar multiple of the identity, and consequently every
$\frac{1}{2}$-derivation of `PlanarGalileanConformal K` is a scalar multiple of `LinearMap.id`.

## Main declarations

* `Papers.arxiv_2310_03282.homogeneousDeltaDerivation_zero_zero`: classification of
  homogeneous $\frac{1}{2}$-derivations of degree `(0, 0, γ)`.
* `Papers.arxiv_2310_03282.homogeneousDeltaDerivation_zero_one_eq_zero`: vanishing of
  homogeneous $\frac{1}{2}$-derivations of degree `(0, 1, γ)`.
* `Papers.arxiv_2310_03282.homogeneousDeltaDerivation_one_zero_eq_zero`: vanishing of
  homogeneous $\frac{1}{2}$-derivations of degree `(1, 0, γ)`.
* `Papers.arxiv_2310_03282.homogeneousDeltaDerivation_one_one_eq_zero`: vanishing of
  homogeneous $\frac{1}{2}$-derivations of degree `(1, 1, γ)`.
* `Papers.arxiv_2310_03282.eq_zero_of_isHomogeneousDeltaDerivation_ne_zero`: vanishing of
  homogeneous $\frac{1}{2}$-derivations of nonzero degree `g ≠ 0`.
* `Papers.arxiv_2310_03282.exists_eq_smul_id_of_isHomogeneousDeltaDerivation_zero`: scalar
  characterization of degree-`0` homogeneous $\frac{1}{2}$-derivations.
* `Papers.arxiv_2310_03282.exists_eq_smul_id_of_isDeltaDerivation_inv_two`,
  `Papers.arxiv_2310_03282.isDeltaDerivation_inv_two_iff`,
  `Papers.arxiv_2310_03282.deltaDerivationSubmodule_inv_two_eq_span_id`: full classification
  and submodule characterization of $\frac{1}{2}$-derivations on `PlanarGalileanConformal K`.

## Source correspondence

From Section 3 of `planar.tex` (`arXiv:2310.03282v1`):
* Subsection 3.1 ($D = D_{(\overline{0}, \overline{0}, \gamma)}$,
  `\label{e1}`–`\label{e4}`): `Papers.arxiv_2310_03282.homogeneousDeltaDerivation_zero_zero`.
* Subsection 3.2 ($D = D_{(\overline{0}, \overline{1}, \gamma)}$,
  `\label{e5}`–`\label{e8}`):
  `Papers.arxiv_2310_03282.homogeneousDeltaDerivation_zero_one_eq_zero`.
* Subsection 3.3 ($D = D_{(\overline{1}, \overline{0}, \gamma)}$, `\label{e9}`–`\label{e12}`):
  `Papers.arxiv_2310_03282.homogeneousDeltaDerivation_one_zero_eq_zero`.
* Subsection 3.4 ($D = D_{(\overline{1}, \overline{1}, \gamma)}$, `\label{e13}`–`\label{e20}`):
  `Papers.arxiv_2310_03282.homogeneousDeltaDerivation_one_one_eq_zero`.
* Summary of Section 3:
  `Papers.arxiv_2310_03282.eq_zero_of_isHomogeneousDeltaDerivation_ne_zero`,
  `Papers.arxiv_2310_03282.exists_eq_smul_id_of_isHomogeneousDeltaDerivation_zero`,
  `Papers.arxiv_2310_03282.exists_eq_smul_id_of_isDeltaDerivation_inv_two`,
  `Papers.arxiv_2310_03282.isDeltaDerivation_inv_two_iff`,
  `Papers.arxiv_2310_03282.deltaDerivationSubmodule_inv_two_eq_span_id`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_03282

variable {K : Type*} [Field K]

/-! ### Private grading and basis helpers -/

private lemma linearMap_ext_generators
    {D₁ D₂ : PlanarGalileanConformal K →ₗ[K] PlanarGalileanConformal K}
    (hL : ∀ m : ℤ, D₁ (genL K m) = D₂ (genL K m))
    (hH : ∀ m : ℤ, D₁ (genH K m) = D₂ (genH K m))
    (hI : ∀ m : ℤ, D₁ (genI K m) = D₂ (genI K m))
    (hJ : ∀ m : ℤ, D₁ (genJ K m) = D₂ (genJ K m)) :
    D₁ = D₂ := by
  refine (basis K).ext fun ⟨k, m⟩ ↦ ?_
  rw [basis_apply]
  cases k with
  | L => exact hL m
  | H => exact hH m
  | I => exact hI m
  | J => exact hJ m

private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private lemma grade_add_zero_zero (a b : ZMod 2) (γ m : ℤ) :
    (a, b, γ) + (0, 0, m) = (a, b, m + γ) :=
  Prod.ext (add_zero a) (Prod.ext (add_zero b) (add_comm γ m))

private lemma grade_add_zero_one (a b : ZMod 2) (γ m : ℤ) :
    (a, b, γ) + (0, 1, m) = (a, b + 1, m + γ) :=
  Prod.ext (add_zero a) (Prod.ext rfl (add_comm γ m))

private lemma grade_add_one_zero (a b : ZMod 2) (γ m : ℤ) :
    (a, b, γ) + (1, 0, m) = (a + 1, b, m + γ) :=
  Prod.ext rfl (Prod.ext (add_zero b) (add_comm γ m))

private lemma grade_add_one_one (a b : ZMod 2) (γ m : ℤ) :
    (a, b, γ) + (1, 1, m) = (a + 1, b + 1, m + γ) :=
  Prod.ext rfl (Prod.ext rfl (add_comm γ m))

private lemma genL_mem_gradeSubmodule (m : ℤ) :
    genL K m ∈ gradeSubmodule K (0, 0, m) :=
  (mem_gradeSubmodule_zero_zero_iff m (genL K m)).mpr ⟨1, one_smul K _⟩

private lemma genI_mem_gradeSubmodule (m : ℤ) :
    genI K m ∈ gradeSubmodule K (0, 1, m) :=
  (mem_gradeSubmodule_zero_one_iff m (genI K m)).mpr ⟨1, one_smul K _⟩

private lemma genJ_mem_gradeSubmodule (m : ℤ) :
    genJ K m ∈ gradeSubmodule K (1, 0, m) :=
  (mem_gradeSubmodule_one_zero_iff m (genJ K m)).mpr ⟨1, one_smul K _⟩

private lemma genH_mem_gradeSubmodule (m : ℤ) :
    genH K m ∈ gradeSubmodule K (1, 1, m) :=
  (mem_gradeSubmodule_one_one_iff m (genH K m)).mpr ⟨1, one_smul K _⟩

private lemma eq_coeff_smul_genL {x : PlanarGalileanConformal K} {m : ℤ}
    (hx : x ∈ gradeSubmodule K (0, 0, m)) :
    x = coeff x (.L, m) • genL K m := by
  obtain ⟨c, rfl⟩ := (mem_gradeSubmodule_zero_zero_iff m x).mp hx
  simp

private lemma eq_coeff_smul_genI {x : PlanarGalileanConformal K} {m : ℤ}
    (hx : x ∈ gradeSubmodule K (0, 1, m)) :
    x = coeff x (.I, m) • genI K m := by
  obtain ⟨c, rfl⟩ := (mem_gradeSubmodule_zero_one_iff m x).mp hx
  simp

private lemma eq_coeff_smul_genJ {x : PlanarGalileanConformal K} {m : ℤ}
    (hx : x ∈ gradeSubmodule K (1, 0, m)) :
    x = coeff x (.J, m) • genJ K m := by
  obtain ⟨c, rfl⟩ := (mem_gradeSubmodule_one_zero_iff m x).mp hx
  simp

private lemma eq_coeff_smul_genH {x : PlanarGalileanConformal K} {m : ℤ}
    (hx : x ∈ gradeSubmodule K (1, 1, m)) :
    x = coeff x (.H, m) • genH K m := by
  obtain ⟨c, rfl⟩ := (mem_gradeSubmodule_one_one_iff m x).mp hx
  simp

variable [CharZero K]

private lemma two_smul_apply_lie
    {D : PlanarGalileanConformal K →ₗ[K] PlanarGalileanConformal K}
    (hD : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) D)
    (x y : PlanarGalileanConformal K) :
    (2 : K) • D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆ := by
  rw [hD.map_lie x y, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]

/-! ### Homogeneous half-derivations by $\mathbb{Z}_2 \times \mathbb{Z}_2$-sector -/

/-- A homogeneous $\frac{1}{2}$-derivation of degree `(0, 0, γ)` on `PlanarGalileanConformal K`
vanishes if `γ ≠ 0`, and is a scalar multiple of `LinearMap.id` if `γ = 0`. -/
theorem homogeneousDeltaDerivation_zero_zero (γ : ℤ)
    {D : PlanarGalileanConformal K →ₗ[K] PlanarGalileanConformal K}
    (hD : LieAlgebra.IsHomogeneousDeltaDerivation (gradeSubmodule K) ((2 : K)⁻¹) (0, 0, γ) D) :
    (γ ≠ 0 → D = 0) ∧ (γ = 0 → ∃ a : K, D = a • LinearMap.id) := by
  let a : ℤ → K := fun m ↦ coeff (D (genL K m)) (.L, m + γ)
  let b : ℤ → K := fun m ↦ coeff (D (genH K m)) (.H, m + γ)
  let c : ℤ → K := fun m ↦ coeff (D (genI K m)) (.I, m + γ)
  let d : ℤ → K := fun m ↦ coeff (D (genJ K m)) (.J, m + γ)
  have hL : ∀ m : ℤ, D (genL K m) = a m • genL K (m + γ) := fun m ↦ by
    have hm := hD.map_mem (genL_mem_gradeSubmodule m)
    rw [grade_add_zero_zero] at hm
    exact eq_coeff_smul_genL hm
  have hH : ∀ m : ℤ, D (genH K m) = b m • genH K (m + γ) := fun m ↦ by
    have hm := hD.map_mem (genH_mem_gradeSubmodule m)
    rw [grade_add_one_one, zero_add] at hm
    exact eq_coeff_smul_genH hm
  have hI : ∀ m : ℤ, D (genI K m) = c m • genI K (m + γ) := fun m ↦ by
    have hm := hD.map_mem (genI_mem_gradeSubmodule m)
    rw [grade_add_zero_one, zero_add] at hm
    exact eq_coeff_smul_genI hm
  have hJ : ∀ m : ℤ, D (genJ K m) = d m • genJ K (m + γ) := fun m ↦ by
    have hm := hD.map_mem (genJ_mem_gradeSubmodule m)
    rw [grade_add_one_zero, zero_add] at hm
    exact eq_coeff_smul_genJ hm
  have ha : ∀ m : ℤ, a m = a 0 := eq_zero_eval_of_add_mul_sub_eq γ a fun m n ↦ by
    have h := congrArg (fun x ↦ coeff x (.L, m + n + γ))
      (two_smul_apply_lie hD.1 (genL K m) (genL K n))
    simp only [lie_genL_genL, map_smul, hL, smul_lie, lie_smul, coeff_add, coeff_smul,
      coeff_genL_self] at h
    have h1 : m + γ + n = m + n + γ := by ring
    have h2 : m + (n + γ) = m + n + γ := by ring
    simp only [↓reduceIte, h1, h2, mul_one] at h
    simp only [Int.cast_sub, Int.cast_add] at h ⊢
    linear_combination h
  have hc : ∀ m : ℤ, c m = a 0 := eq_const_of_shift_eq γ (a 0) c fun m n ↦ by
    have h := congrArg (fun x ↦ coeff x (.I, m + n + γ))
      (two_smul_apply_lie hD.1 (genL K m) (genI K n))
    simp only [lie_genL_genI, map_smul, hL, hI, ha m, smul_lie, lie_smul, coeff_add, coeff_smul,
      coeff_genI_self] at h
    have h1 : m + γ + n = m + n + γ := by ring
    have h2 : m + (n + γ) = m + n + γ := by ring
    simp only [↓reduceIte, h1, h2, mul_one] at h
    simp only [Int.cast_sub, Int.cast_add] at h ⊢
    linear_combination h
  have hd : ∀ m : ℤ, d m = a 0 := eq_const_of_shift_eq γ (a 0) d fun m n ↦ by
    have h := congrArg (fun x ↦ coeff x (.J, m + n + γ))
      (two_smul_apply_lie hD.1 (genL K m) (genJ K n))
    simp only [lie_genL_genJ, map_smul, hL, hJ, ha m, smul_lie, lie_smul, coeff_add, coeff_smul,
      coeff_genJ_self] at h
    have h1 : m + γ + n = m + n + γ := by ring
    have h2 : m + (n + γ) = m + n + γ := by ring
    simp only [↓reduceIte, h1, h2, mul_one] at h
    simp only [Int.cast_sub, Int.cast_add] at h ⊢
    linear_combination h
  have hb := eq_zero_of_weight_zero_eq γ (a 0) b fun m n ↦ by
    have h := congrArg (fun x ↦ coeff x (.H, m + n + γ))
      (two_smul_apply_lie hD.1 (genL K m) (genH K n))
    simp only [lie_genL_genH, map_smul, hL, hH, ha m, smul_lie, lie_smul, coeff_add, coeff_smul,
      coeff_genH_self] at h
    have h1 : m + γ + n = m + n + γ := by ring
    have h2 : m + (n + γ) = m + n + γ := by ring
    simp only [↓reduceIte, h1, h2, mul_one] at h
    simp only [Int.cast_sub, Int.cast_neg, Int.cast_add] at h ⊢
    linear_combination h
  constructor
  · intro hγ
    obtain ⟨ha0, hb0⟩ := hb.1 hγ
    refine linearMap_ext_generators ?_ ?_ ?_ ?_
    · intro m; rw [hL m, ha m, ha0, zero_smul, LinearMap.zero_apply]
    · intro m; rw [hH m, hb0 m, zero_smul, LinearMap.zero_apply]
    · intro m; rw [hI m, hc m, ha0, zero_smul, LinearMap.zero_apply]
    · intro m; rw [hJ m, hd m, ha0, zero_smul, LinearMap.zero_apply]
  · intro hγ
    subst hγ
    have hb0 := hb.2 rfl
    refine ⟨a 0, linearMap_ext_generators ?_ ?_ ?_ ?_⟩
    · intro m; rw [hL m, ha m, add_zero]; rfl
    · intro m; rw [hH m, hb0 m, add_zero]; rfl
    · intro m; rw [hI m, hc m, add_zero]; rfl
    · intro m; rw [hJ m, hd m, add_zero]; rfl

/-- Every homogeneous $\frac{1}{2}$-derivation of degree `(0, 1, γ)` on
`PlanarGalileanConformal K` vanishes identically. -/
theorem homogeneousDeltaDerivation_zero_one_eq_zero (γ : ℤ)
    {D : PlanarGalileanConformal K →ₗ[K] PlanarGalileanConformal K}
    (hD : LieAlgebra.IsHomogeneousDeltaDerivation (gradeSubmodule K) ((2 : K)⁻¹) (0, 1, γ) D) :
    D = 0 := by
  let x : ℤ → K := fun m ↦ coeff (D (genL K m)) (.I, m + γ)
  let y : ℤ → K := fun m ↦ coeff (D (genH K m)) (.J, m + γ)
  let z : ℤ → K := fun m ↦ coeff (D (genI K m)) (.L, m + γ)
  let w : ℤ → K := fun m ↦ coeff (D (genJ K m)) (.H, m + γ)
  have hL : ∀ m : ℤ, D (genL K m) = x m • genI K (m + γ) := fun m ↦ by
    have hm := hD.map_mem (genL_mem_gradeSubmodule m)
    rw [grade_add_zero_zero] at hm
    exact eq_coeff_smul_genI hm
  have hH : ∀ m : ℤ, D (genH K m) = y m • genJ K (m + γ) := fun m ↦ by
    have hm := hD.map_mem (genH_mem_gradeSubmodule m)
    rw [grade_add_one_one, zero_add, zmod2_one_add_one] at hm
    exact eq_coeff_smul_genJ hm
  have hI : ∀ m : ℤ, D (genI K m) = z m • genL K (m + γ) := fun m ↦ by
    have hm := hD.map_mem (genI_mem_gradeSubmodule m)
    rw [grade_add_zero_one, zmod2_one_add_one] at hm
    exact eq_coeff_smul_genL hm
  have hJ : ∀ m : ℤ, D (genJ K m) = w m • genH K (m + γ) := fun m ↦ by
    have hm := hD.map_mem (genJ_mem_gradeSubmodule m)
    rw [grade_add_one_zero, zero_add] at hm
    exact eq_coeff_smul_genH hm
  have hx : ∀ m : ℤ, x m = x 0 := eq_zero_eval_of_add_mul_sub_eq γ x fun m n ↦ by
    have h := congrArg (fun u ↦ coeff u (.I, m + n + γ))
      (two_smul_apply_lie hD.1 (genL K m) (genL K n))
    simp only [lie_genL_genL, map_smul, hL, lie_genI_genL, lie_genL_genI, smul_lie, lie_smul,
      coeff_add, coeff_smul, coeff_genI_self] at h
    have h1 : m + γ + n = m + n + γ := by ring
    have h2 : m + (n + γ) = m + n + γ := by ring
    simp only [↓reduceIte, h1, h2, mul_one] at h
    simp only [Int.cast_sub, Int.cast_add] at h ⊢
    linear_combination h
  have hxy := eq_zero_of_odd_weight_zero_eq γ (-x 0) y fun m n ↦ by
    have h := congrArg (fun u ↦ coeff u (.J, m + n + γ))
      (two_smul_apply_lie hD.1 (genL K m) (genH K n))
    simp only [lie_genL_genH, map_smul, hL, hH, hx m, lie_genI_genH, lie_genL_genJ, smul_lie,
      lie_smul, smul_neg, coeff_add, coeff_neg, coeff_smul, coeff_genJ_self] at h
    have h1 : m + γ + n = m + n + γ := by ring
    have h2 : m + (n + γ) = m + n + γ := by ring
    simp only [↓reduceIte, h1, h2, mul_one] at h
    simp only [Int.cast_neg, Int.cast_sub, Int.cast_add] at h ⊢
    linear_combination h
  have hx0 : ∀ m : ℤ, x m = 0 := fun m ↦ (hx m).trans (neg_eq_zero.mp hxy.1)
  have hy0 : ∀ m : ℤ, y m = 0 := hxy.2
  have hz0 : ∀ m : ℤ, z m = 0 := eq_zero_of_right_shift_eq γ z fun m n ↦ by
    have h := congrArg (fun u ↦ coeff u (.L, m + n + γ))
      (two_smul_apply_lie hD.1 (genL K m) (genI K n))
    simp only [lie_genL_genI, map_smul, hL, hI, lie_genI_genI, lie_genL_genL, smul_lie, lie_smul,
      smul_zero, zero_add, coeff_smul, coeff_genL_self] at h
    have h2 : m + (n + γ) = m + n + γ := by ring
    simp only [↓reduceIte, h2, mul_one] at h
    simp only [Int.cast_sub, Int.cast_add] at h ⊢
    linear_combination h
  have hw0 : ∀ m : ℤ, w m = 0 := eq_zero_of_neg_shift_eq γ w fun m n ↦ by
    have h := congrArg (fun u ↦ coeff u (.H, m + n + γ))
      (two_smul_apply_lie hD.1 (genL K m) (genJ K n))
    simp only [lie_genL_genJ, map_smul, hL, hJ, lie_genI_genJ, lie_genL_genH, smul_lie, lie_smul,
      smul_zero, zero_add, coeff_smul, coeff_genH_self] at h
    have h2 : m + (n + γ) = m + n + γ := by ring
    simp only [↓reduceIte, h2, mul_one] at h
    simp only [Int.cast_neg, Int.cast_sub, Int.cast_add] at h ⊢
    linear_combination h
  refine linearMap_ext_generators ?_ ?_ ?_ ?_
  · intro m; rw [hL m, hx0 m, zero_smul, LinearMap.zero_apply]
  · intro m; rw [hH m, hy0 m, zero_smul, LinearMap.zero_apply]
  · intro m; rw [hI m, hz0 m, zero_smul, LinearMap.zero_apply]
  · intro m; rw [hJ m, hw0 m, zero_smul, LinearMap.zero_apply]

/-- Every homogeneous $\frac{1}{2}$-derivation of degree `(1, 0, γ)` on
`PlanarGalileanConformal K` vanishes identically. -/
theorem homogeneousDeltaDerivation_one_zero_eq_zero (γ : ℤ)
    {D : PlanarGalileanConformal K →ₗ[K] PlanarGalileanConformal K}
    (hD : LieAlgebra.IsHomogeneousDeltaDerivation (gradeSubmodule K) ((2 : K)⁻¹) (1, 0, γ) D) :
    D = 0 := by
  let h : ℤ → K := fun m ↦ coeff (D (genL K m)) (.J, m + γ)
  let e : ℤ → K := fun m ↦ coeff (D (genH K m)) (.I, m + γ)
  let f : ℤ → K := fun m ↦ coeff (D (genI K m)) (.H, m + γ)
  let g' : ℤ → K := fun m ↦ coeff (D (genJ K m)) (.L, m + γ)
  have hL : ∀ m : ℤ, D (genL K m) = h m • genJ K (m + γ) := fun m ↦ by
    have hm := hD.map_mem (genL_mem_gradeSubmodule m)
    rw [grade_add_zero_zero] at hm
    exact eq_coeff_smul_genJ hm
  have hH : ∀ m : ℤ, D (genH K m) = e m • genI K (m + γ) := fun m ↦ by
    have hm := hD.map_mem (genH_mem_gradeSubmodule m)
    rw [grade_add_one_one, zmod2_one_add_one, zero_add] at hm
    exact eq_coeff_smul_genI hm
  have hI : ∀ m : ℤ, D (genI K m) = f m • genH K (m + γ) := fun m ↦ by
    have hm := hD.map_mem (genI_mem_gradeSubmodule m)
    rw [grade_add_zero_one, zero_add] at hm
    exact eq_coeff_smul_genH hm
  have hJ : ∀ m : ℤ, D (genJ K m) = g' m • genL K (m + γ) := fun m ↦ by
    have hm := hD.map_mem (genJ_mem_gradeSubmodule m)
    rw [grade_add_one_zero, zmod2_one_add_one] at hm
    exact eq_coeff_smul_genL hm
  have hh : ∀ m : ℤ, h m = h 0 := eq_zero_eval_of_add_mul_sub_eq γ h fun m n ↦ by
    have eq1 := congrArg (fun u ↦ coeff u (.J, m + n + γ))
      (two_smul_apply_lie hD.1 (genL K m) (genL K n))
    simp only [lie_genL_genL, map_smul, hL, lie_genJ_genL, lie_genL_genJ, smul_lie, lie_smul,
      coeff_add, coeff_smul, coeff_genJ_self] at eq1
    have h1 : m + γ + n = m + n + γ := by ring
    have h2 : m + (n + γ) = m + n + γ := by ring
    simp only [↓reduceIte, h1, h2, mul_one] at eq1
    simp only [Int.cast_sub, Int.cast_add] at eq1 ⊢
    linear_combination eq1
  have hhe := eq_zero_of_odd_weight_zero_eq γ (h 0) e fun m n ↦ by
    have eq1 := congrArg (fun u ↦ coeff u (.I, m + n + γ))
      (two_smul_apply_lie hD.1 (genL K m) (genH K n))
    simp only [lie_genL_genH, map_smul, hL, hH, hh m, lie_genJ_genH, lie_genL_genI, smul_lie,
      lie_smul, coeff_add, coeff_smul, coeff_genI_self] at eq1
    have h1 : m + γ + n = m + n + γ := by ring
    have h2 : m + (n + γ) = m + n + γ := by ring
    simp only [↓reduceIte, h1, h2, mul_one] at eq1
    simp only [Int.cast_neg, Int.cast_sub, Int.cast_add] at eq1 ⊢
    linear_combination eq1
  have hh0 : ∀ m : ℤ, h m = 0 := fun m ↦ (hh m).trans hhe.1
  have he0 : ∀ m : ℤ, e m = 0 := hhe.2
  have hf0 : ∀ m : ℤ, f m = 0 := eq_zero_of_neg_shift_eq γ f fun m n ↦ by
    have eq1 := congrArg (fun u ↦ coeff u (.H, m + n + γ))
      (two_smul_apply_lie hD.1 (genL K m) (genI K n))
    simp only [lie_genL_genI, map_smul, hL, hI, lie_genJ_genI, lie_genL_genH, smul_lie, lie_smul,
      smul_zero, zero_add, coeff_smul, coeff_genH_self] at eq1
    have h2 : m + (n + γ) = m + n + γ := by ring
    simp only [↓reduceIte, h2, mul_one] at eq1
    simp only [Int.cast_neg, Int.cast_sub, Int.cast_add] at eq1 ⊢
    linear_combination eq1
  have hg0 : ∀ m : ℤ, g' m = 0 := eq_zero_of_right_shift_eq γ g' fun m n ↦ by
    have eq1 := congrArg (fun u ↦ coeff u (.L, m + n + γ))
      (two_smul_apply_lie hD.1 (genL K m) (genJ K n))
    simp only [lie_genL_genJ, map_smul, hL, hJ, lie_genJ_genJ, lie_genL_genL, smul_lie, lie_smul,
      smul_zero, zero_add, coeff_smul, coeff_genL_self] at eq1
    have h2 : m + (n + γ) = m + n + γ := by ring
    simp only [↓reduceIte, h2, mul_one] at eq1
    simp only [Int.cast_sub, Int.cast_add] at eq1 ⊢
    linear_combination eq1
  refine linearMap_ext_generators ?_ ?_ ?_ ?_
  · intro m; rw [hL m, hh0 m, zero_smul, LinearMap.zero_apply]
  · intro m; rw [hH m, he0 m, zero_smul, LinearMap.zero_apply]
  · intro m; rw [hI m, hf0 m, zero_smul, LinearMap.zero_apply]
  · intro m; rw [hJ m, hg0 m, zero_smul, LinearMap.zero_apply]

/-- Every homogeneous $\frac{1}{2}$-derivation of degree `(1, 1, γ)` on
`PlanarGalileanConformal K` vanishes identically. -/
theorem homogeneousDeltaDerivation_one_one_eq_zero (γ : ℤ)
    {D : PlanarGalileanConformal K →ₗ[K] PlanarGalileanConformal K}
    (hD : LieAlgebra.IsHomogeneousDeltaDerivation (gradeSubmodule K) ((2 : K)⁻¹) (1, 1, γ) D) :
    D = 0 := by
  let i : ℤ → K := fun m ↦ coeff (D (genL K m)) (.H, m + γ)
  let j : ℤ → K := fun m ↦ coeff (D (genH K m)) (.L, m + γ)
  let k : ℤ → K := fun m ↦ coeff (D (genI K m)) (.J, m + γ)
  let l : ℤ → K := fun m ↦ coeff (D (genJ K m)) (.I, m + γ)
  have hL : ∀ m : ℤ, D (genL K m) = i m • genH K (m + γ) := fun m ↦ by
    have hm := hD.map_mem (genL_mem_gradeSubmodule m)
    rw [grade_add_zero_zero] at hm
    exact eq_coeff_smul_genH hm
  have hH : ∀ m : ℤ, D (genH K m) = j m • genL K (m + γ) := fun m ↦ by
    have hm := hD.map_mem (genH_mem_gradeSubmodule m)
    rw [grade_add_one_one, zmod2_one_add_one] at hm
    exact eq_coeff_smul_genL hm
  have hI : ∀ m : ℤ, D (genI K m) = k m • genJ K (m + γ) := fun m ↦ by
    have hm := hD.map_mem (genI_mem_gradeSubmodule m)
    rw [grade_add_zero_one, zmod2_one_add_one] at hm
    exact eq_coeff_smul_genJ hm
  have hJ : ∀ m : ℤ, D (genJ K m) = l m • genI K (m + γ) := fun m ↦ by
    have hm := hD.map_mem (genJ_mem_gradeSubmodule m)
    rw [grade_add_one_zero, zmod2_one_add_one] at hm
    exact eq_coeff_smul_genI hm
  have hj0 : ∀ m : ℤ, j m = 0 := eq_zero_of_heisenberg_weight_eq γ j fun m n ↦ by
    have eq1 := congrArg (fun u ↦ coeff u (.L, m + n + γ))
      (two_smul_apply_lie hD.1 (genL K m) (genH K n))
    simp only [lie_genL_genH, map_smul, hL, hH, lie_genH_genH, lie_genL_genL, smul_lie, lie_smul,
      smul_zero, zero_add, coeff_smul, coeff_genL_self] at eq1
    have h2 : m + (n + γ) = m + n + γ := by ring
    simp only [↓reduceIte, h2, mul_one] at eq1
    simp only [Int.cast_neg, Int.cast_sub, Int.cast_add] at eq1 ⊢
    linear_combination eq1
  have hk0 : ∀ n : ℤ, k n = 0 := (eq_zero_of_coupled_shift_eq γ i k fun m n ↦ by
    have eq1 := congrArg (fun u ↦ coeff u (.J, m + n + γ))
      (two_smul_apply_lie hD.1 (genL K m) (genI K n))
    simp only [lie_genL_genI, map_smul, hL, hI, lie_genH_genI, lie_genL_genJ, smul_lie, lie_smul,
      coeff_add, coeff_smul, coeff_genJ_self] at eq1
    have h1 : m + γ + n = m + n + γ := by ring
    have h2 : m + (n + γ) = m + n + γ := by ring
    simp only [↓reduceIte, h1, h2, mul_one] at eq1
    simp only [Int.cast_sub, Int.cast_add] at eq1 ⊢
    linear_combination eq1).2
  have hl0 : ∀ n : ℤ, l n = 0 := (eq_zero_of_neg_coupled_shift_eq γ i l fun m n ↦ by
    have eq1 := congrArg (fun u ↦ coeff u (.I, m + n + γ))
      (two_smul_apply_lie hD.1 (genL K m) (genJ K n))
    simp only [lie_genL_genJ, map_smul, hL, hJ, lie_genH_genJ, lie_genL_genI, smul_lie, lie_smul,
      smul_neg, coeff_add, coeff_neg, coeff_smul, coeff_genI_self] at eq1
    have h1 : m + γ + n = m + n + γ := by ring
    have h2 : m + (n + γ) = m + n + γ := by ring
    simp only [↓reduceIte, h1, h2, mul_one] at eq1
    simp only [Int.cast_sub, Int.cast_add] at eq1 ⊢
    linear_combination eq1).2
  have hi0 : ∀ m : ℤ, i m = 0 := eq_zero_of_virasoro_to_heisenberg_eq γ i fun m n ↦ by
    have eq1 := congrArg (fun u ↦ coeff u (.H, m + n + γ))
      (two_smul_apply_lie hD.1 (genL K m) (genL K n))
    simp only [lie_genL_genL, map_smul, hL, lie_genH_genL, lie_genL_genH, smul_lie, lie_smul,
      coeff_add, coeff_smul, coeff_genH_self] at eq1
    have h1 : m + γ + n = m + n + γ := by ring
    have h2 : m + (n + γ) = m + n + γ := by ring
    simp only [↓reduceIte, h1, h2, mul_one] at eq1
    simp only [Int.cast_neg, Int.cast_sub, Int.cast_add] at eq1 ⊢
    linear_combination eq1
  refine linearMap_ext_generators ?_ ?_ ?_ ?_
  · intro m; rw [hL m, hi0 m, zero_smul, LinearMap.zero_apply]
  · intro m; rw [hH m, hj0 m, zero_smul, LinearMap.zero_apply]
  · intro m; rw [hI m, hk0 m, zero_smul, LinearMap.zero_apply]
  · intro m; rw [hJ m, hl0 m, zero_smul, LinearMap.zero_apply]

/-! ### Global classification of half-derivations -/

/-- Every homogeneous $\frac{1}{2}$-derivation of nonzero degree `g ≠ 0` on
`PlanarGalileanConformal K` vanishes identically. -/
theorem eq_zero_of_isHomogeneousDeltaDerivation_ne_zero
    {g : ZMod 2 × ZMod 2 × ℤ} (hg : g ≠ 0)
    {D : PlanarGalileanConformal K →ₗ[K] PlanarGalileanConformal K}
    (hD : LieAlgebra.IsHomogeneousDeltaDerivation (gradeSubmodule K) ((2 : K)⁻¹) g D) :
    D = 0 := by
  rcases g with ⟨a, b, γ⟩
  fin_cases a <;> fin_cases b
  · have hγ : γ ≠ 0 := by
      intro h0
      subst h0
      exact hg rfl
    exact (homogeneousDeltaDerivation_zero_zero γ hD).1 hγ
  · exact homogeneousDeltaDerivation_zero_one_eq_zero γ hD
  · exact homogeneousDeltaDerivation_one_zero_eq_zero γ hD
  · exact homogeneousDeltaDerivation_one_one_eq_zero γ hD

/-- Every degree-`0` homogeneous $\frac{1}{2}$-derivation on `PlanarGalileanConformal K` is a
scalar multiple of `LinearMap.id`. -/
theorem exists_eq_smul_id_of_isHomogeneousDeltaDerivation_zero
    {D : PlanarGalileanConformal K →ₗ[K] PlanarGalileanConformal K}
    (hD : LieAlgebra.IsHomogeneousDeltaDerivation (gradeSubmodule K) ((2 : K)⁻¹) 0 D) :
    ∃ a : K, D = a • LinearMap.id :=
  (homogeneousDeltaDerivation_zero_zero 0 hD).2 rfl

/-- Every $\frac{1}{2}$-derivation on `PlanarGalileanConformal K` over a field `K` of
characteristic zero is a scalar multiple of `LinearMap.id`. -/
theorem exists_eq_smul_id_of_isDeltaDerivation_inv_two
    {D : PlanarGalileanConformal K →ₗ[K] PlanarGalileanConformal K}
    (hD : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) D) :
    ∃ c : K, D = c • LinearMap.id := by
  obtain ⟨T, hT⟩ := hD.exists_finset_sum_gradeProj (gradeSubmodule K)
    (lieSpan_generatorFinset_eq_top K)
  obtain ⟨c, hc⟩ := exists_eq_smul_id_of_isHomogeneousDeltaDerivation_zero
    (hD.isHomogeneousDeltaDerivation_gradeProj (gradeSubmodule K) 0)
  have hmem :
      D ∈ Submodule.span K {(LinearMap.id : Module.End K (PlanarGalileanConformal K))} := by
    rw [hT]
    refine Submodule.sum_mem _ fun g _ ↦ ?_
    by_cases hg : g = 0
    · subst hg
      exact Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩
    · rw [eq_zero_of_isHomogeneousDeltaDerivation_ne_zero hg
        (hD.isHomogeneousDeltaDerivation_gradeProj (gradeSubmodule K) g)]
      exact Submodule.zero_mem _
  obtain ⟨c', hc'⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨c', hc'.symm⟩

/-- An endomorphism of `PlanarGalileanConformal K` is a $\frac{1}{2}$-derivation if and only if
it is a scalar multiple of `LinearMap.id`. -/
theorem isDeltaDerivation_inv_two_iff
    {D : PlanarGalileanConformal K →ₗ[K] PlanarGalileanConformal K} :
    LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) D ↔ ∃ c : K, D = c • LinearMap.id :=
  ⟨exists_eq_smul_id_of_isDeltaDerivation_inv_two, fun ⟨c, hc⟩ ↦
    hc ▸ LieAlgebra.IsDeltaDerivation.smul_id_of_two_mul_eq_one
      (mul_inv_cancel₀ (by norm_num)) c⟩

/-- The `K`-submodule of $\frac{1}{2}$-derivations on `PlanarGalileanConformal K` equals the
one-dimensional span of `LinearMap.id`. -/
theorem deltaDerivationSubmodule_inv_two_eq_span_id :
    LieAlgebra.deltaDerivationSubmodule K (PlanarGalileanConformal K) ((2 : K)⁻¹) =
      Submodule.span K {LinearMap.id} := by
  ext D
  rw [LieAlgebra.mem_deltaDerivationSubmodule_iff, Submodule.mem_span_singleton,
    isDeltaDerivation_inv_two_iff]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩

end Papers.arxiv_2310_03282
