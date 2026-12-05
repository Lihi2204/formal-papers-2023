module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsuhira Nagano, "On Riemann type relations
   for theta functions on bounded symmetric domains of type I", arXiv:2301.09243,
   https://arxiv.org/abs/2301.09243, DOI: https://doi.org/10.1016/j.laa.2023.05.003. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2301_09243.QuadraticTheta

import Mathlib.Analysis.Matrix.PosDef

/-!
# Root-System $A_h$ Cartan Matrix and Theta Expansions

This module formalizes Section 2.2 of Nagano (`arXiv:2301.09243`, lines 987–1112), expressing the
theta function $\Theta^{A_h}\begin{bmatrix} \alpha \\ 0 \end{bmatrix}(W)$ attached to the
Cartan matrix $A_h$ of the root system of type $A_h$ as an explicit sum of $h$-fold products of
one-column Hermitian theta functions `hermitianThetaVec` over an arbitrary imaginary quadratic field
$K = \mathbb{Q}(\sqrt{-d})$:

1. **Cartan matrix $A_h$ and positive definiteness**:
   `cartanMatrixA`, `isHermitian_cartanMatrixA`, and `posDef_cartanMatrixA` construct $A_h$ and
   prove $A_h > 0$ via the explicit congruence $T_h^{\mathsf{T}} P_h T_h = A_h$.
2. **Triangular congruence matrices $T_h, S_h, P_h$ and $\mathrm{GL}_h(K)$ lift**:
   `cartanT`, `cartanS`, `cartanP`, `cartanGL`, `cartanGL_inv_mem_intMat`, and
   `cartanGL_conjTranspose_mul_mul` verify $T^{-1} = \overline{\delta} S_h \in
   \mathrm{Mat}(h, h; \mathfrak{O}_K)$ and $T_{\mathbb{C}}^H (|\delta|^2 P_h) T_{\mathbb{C}} = A_h$.
3. **Root-system $A_h$ theta expansion**:
   `hermitianThetaChar_cartanMatrixA` establishes the $(u_j, v_j)_{1 \le j \le h}$ expansion over
   $\prod_{j=1}^h (\mathbb{Z}/|\delta|^2(h+1-j)\mathbb{Z})^g \times
   (\mathbb{Z}/(h+1-j)\mathbb{Z})^g$.

## Main declarations

* `cartanMatrixA`, `cartanMatrixA_def`, `isHermitian_cartanMatrixA`, `posDef_cartanMatrixA`
* `cartanT`, `cartanS`, `cartanP`, `cartanGL`
* `hermitianThetaChar_cartanMatrixA`

## Source correspondence

* Section 2.2 Cartan matrix $A_h$ proposition (lines 990–1112): `cartanMatrixA`,
  `posDef_cartanMatrixA`, `cartanT`, `cartanS`, `cartanP`, `cartanGL`,
  `hermitianThetaChar_cartanMatrixA`.

## Formalization Notes

None.
-/
public section

open Complex Matrix NumberField
open scoped ComplexOrder Matrix QuadraticAlgebra

namespace Papers.arxiv_2301_09243

open scoped Papers.arxiv_2301_09243

/-! ### 3. Root-System $A_h$ Cartan Matrix and Theta Expansion (Section 2.2) -/

section CartanAH

/-- Cartan matrix $A_h \in \mathrm{Mat}(h, h; \mathbb{C})$ of the root system of type $A_h$, with
diagonal entries $2$, super- and sub-diagonal entries $-1$, and $0$ elsewhere. -/
def cartanMatrixA (h : ℕ) : Matrix (Fin h) (Fin h) ℂ :=
  Matrix.of fun i j ↦
    if i = j then 2
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1
    else 0

/-- Definitional unfolding of `cartanMatrixA`. -/
theorem cartanMatrixA_def (h : ℕ) :
    cartanMatrixA h = Matrix.of fun i j ↦
      if i = j then 2
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1
      else 0 := by
  unfold cartanMatrixA; rfl

/-- The Cartan matrix $A_h$ is Hermitian. -/
theorem isHermitian_cartanMatrixA (h : ℕ) : (cartanMatrixA h).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, cartanMatrixA_def, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, or_comm]
    split_ifs <;> simp

/-- Lower-bidiagonal matrix $T_h \in \mathrm{Mat}(h, h; \mathbb{Q})$ from Section 2.2 with diagonal
entries $(h - j)^{-1}$ and subdiagonal entries $-(h - j)^{-1}$. -/
def cartanT (h : ℕ) : Matrix (Fin h) (Fin h) ℚ :=
  Matrix.of fun i j ↦
    if i = j then ((h - i.val : ℕ) : ℚ)⁻¹
    else if i.val = j.val + 1 then -((h - j.val : ℕ) : ℚ)⁻¹
    else 0

/-- Lower-triangular integral matrix $S_h = T_h^{-1} \in \mathrm{Mat}(h, h; \mathbb{Q})$ from
Section 2.2 with $(S_h)_{i, j} = h - i$ for $j \le i$. -/
def cartanS (h : ℕ) : Matrix (Fin h) (Fin h) ℚ :=
  Matrix.of fun i j ↦ if j.val ≤ i.val then ((h - i.val : ℕ) : ℚ) else 0

/-- Diagonal weight matrix $P_h = \mathrm{diag}((h + 1)h, h(h - 1), \dots, 2 \cdot 1)$ from
Section 2.2. -/
def cartanP (h : ℕ) : Matrix (Fin h) (Fin h) ℂ :=
  Matrix.diagonal fun j : Fin h ↦ (((h + 1 - j.val) * (h - j.val) : ℕ) : ℂ)

/-- $T_h S_h = I_h$ for every $h \in \mathbb{N}$. -/
theorem cartanT_mul_cartanS (h : ℕ) : cartanT h * cartanS h = 1 := by
  ext i k
  rw [Matrix.mul_apply]
  by_cases hi0 : i.val = 0
  · rw [Finset.sum_eq_single i]
    · simp only [cartanT, cartanS, Matrix.of_apply, ↓reduceIte, hi0, Nat.sub_zero, Matrix.one_apply]
      have hh : (h : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      by_cases hik : i = k
      · subst hik; simp [hi0, inv_mul_cancel₀ hh]
      · simp [hik, show ¬ (k.val ≤ 0) from fun hle ↦ hik (Fin.ext (by omega))]
    · intro j _ hji; simp [cartanT, Matrix.of_apply, hji.symm, show i.val ≠ j.val + 1 by omega]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · let i' : Fin h := ⟨i.val - 1, by omega⟩
    have hi'_ne : i' ≠ i := fun heq ↦ by have := congrArg Fin.val heq; dsimp [i'] at this; omega
    have hi_eq : i.val = i'.val + 1 := by dsimp [i']; omega
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Finset.sum_eq_single i']
    · simp only [cartanT, cartanS, Matrix.of_apply, hi'_ne.symm, ↓reduceIte, Matrix.one_apply]
      rw [← hi_eq]
      simp only [↓reduceIte]
      dsimp only [i']
      have h1 : ((h - (i.val - 1) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2 : ((h - i.val : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      by_cases hlt : k.val < i.val
      · have hne : i ≠ k := fun heq ↦ by subst heq; omega
        simp only [show k.val ≤ i.val - 1 by omega, show k.val ≤ i.val by omega, hne, ↓reduceIte]
        rw [neg_mul, inv_mul_cancel₀ h1, inv_mul_cancel₀ h2]; ring
      · by_cases hik : i = k
        · subst hik
          simp only [show ¬ (i.val ≤ i.val - 1) by omega, Nat.le_refl, ↓reduceIte]
          rw [inv_mul_cancel₀ h2]; ring
        · simp [show ¬ (k.val ≤ i.val - 1) by omega,
            show ¬ (k.val ≤ i.val) from fun hle ↦ hik (Fin.ext (by omega)), hik]
    · intro j hj hji'
      simp [cartanT, Matrix.of_apply, (Finset.mem_erase.mp hj).1.symm,
        show i.val ≠ j.val + 1 from fun heq ↦ hji' (Fin.ext (by dsimp [i']; omega))]
    · intro hi'; exact absurd (Finset.mem_erase.mpr ⟨hi'_ne, Finset.mem_univ i'⟩) hi'

/-- $S_h T_h = I_h$ for every $h \in \mathbb{N}$. -/
theorem cartanS_mul_cartanT (h : ℕ) : cartanS h * cartanT h = 1 := by
  ext i k
  rw [Matrix.mul_apply]
  by_cases hk_last : k.val + 1 < h
  · let k' : Fin h := ⟨k.val + 1, hk_last⟩
    have hkk' : k ≠ k' := fun heq ↦ by have := congrArg Fin.val heq; dsimp [k'] at this; omega
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Finset.sum_eq_single k']
    · simp only [cartanS, cartanT, Matrix.of_apply, hkk'.symm, ↓reduceIte, k', Matrix.one_apply]
      have hk_ne : ((h - k.val : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      by_cases hlt : i.val < k.val
      · have hne : i ≠ k := fun heq ↦ by subst heq; omega
        simp [show ¬ (k.val ≤ i.val) by omega, show ¬ (k.val + 1 ≤ i.val) by omega, hne]
      · by_cases hik : i = k
        · subst hik
          simp only [show ¬ (i.val + 1 ≤ i.val) by omega, Nat.le_refl, ↓reduceIte,
            zero_mul, add_zero]
          exact mul_inv_cancel₀ hk_ne
        · have hne_val : i.val ≠ k.val := fun heq ↦ hik (Fin.ext heq)
          simp only [show k.val ≤ i.val by omega, show k.val + 1 ≤ i.val by omega, hik, ↓reduceIte]
          ring
    · intro j hj hjk'
      simp [cartanT, Matrix.of_apply, (Finset.mem_erase.mp hj).1,
        show j.val ≠ k.val + 1 from fun heq ↦ hjk' (Fin.ext (by dsimp [k']; omega))]
    · intro hk'; exact absurd (Finset.mem_erase.mpr ⟨hkk'.symm, Finset.mem_univ k'⟩) hk'
  · rw [Finset.sum_eq_single k]
    · simp only [cartanS, cartanT, Matrix.of_apply, ↓reduceIte, Matrix.one_apply]
      have hk_ne : ((h - k.val : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      by_cases hik : i = k
      · subst hik
        simp only [Nat.le_refl, ↓reduceIte]
        exact mul_inv_cancel₀ hk_ne
      · have hle : ¬ (k.val ≤ i.val) := by
          have : i.val ≠ k.val := fun heq ↦ hik (Fin.ext heq); have := i.isLt; omega
        simp [hle, hik]
    · intro j _ hjk
      simp [cartanT, Matrix.of_apply, hjk, show j.val ≠ k.val + 1 by have := j.isLt; omega]
    · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma cartanT_transpose_mul_diag_mul_cartanT_rat (h : ℕ) :
    (cartanT h)ᵀ * (Matrix.diagonal fun j : Fin h ↦ (((h + 1 - j.val) * (h - j.val) : ℕ) : ℚ)) *
      cartanT h =
    Matrix.of fun i k ↦
      if i = k then 2
      else if i.val + 1 = k.val ∨ k.val + 1 = i.val then -1
      else 0 := by
  ext i k
  rw [Matrix.mul_apply]
  have hdiag : ∀ r : Fin h,
      ((cartanT h)ᵀ * Matrix.diagonal fun j : Fin h ↦ (((h + 1 - j.val) * (h - j.val) : ℕ) : ℚ))
        i r = cartanT h r i * (((h + 1 - r.val) * (h - r.val) : ℕ) : ℚ) := fun r ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single r] <;> simp_all
  simp_rw [hdiag]
  have hi1 : ((h - i.val : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnum1 : (((h + 1 - i.val) * (h - i.val) : ℕ) : ℚ) =
      ((h + 1 - i.val : ℕ) : ℚ) * ((h - i.val : ℕ) : ℚ) := by push_cast; ring
  by_cases hi_last : i.val + 1 < h
  · let i' : Fin h := ⟨i.val + 1, hi_last⟩
    have hii' : i ≠ i' := fun heq ↦ by have := congrArg Fin.val heq; dsimp [i'] at this; omega
    have hi'_eq : i'.val = i.val + 1 := rfl
    have hi'_ne_add : ¬ (i.val = i'.val + 1) := by dsimp [i']; omega
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Finset.sum_eq_single i']
    · simp only [cartanT, Matrix.of_apply, hii'.symm, hi'_eq, ↓reduceIte]
      have hi2 : ((h - (i.val + 1) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hnum2 : (((h + 1 - (i.val + 1)) * (h - (i.val + 1)) : ℕ) : ℚ) =
          ((h - i.val : ℕ) : ℚ) * ((h - (i.val + 1) : ℕ) : ℚ) := by
        rw [show h + 1 - (i.val + 1) = h - i.val by omega]; push_cast; ring
      by_cases hik : i = k
      · subst hik
        simp only [hii'.symm, ↓reduceIte, hnum1, hnum2]
        field_simp [hi1]
        have : ((h + 1 - i.val : ℕ) : ℚ) + ((h - (i.val + 1) : ℕ) : ℚ) =
            2 * ((h - i.val : ℕ) : ℚ) := by exact_mod_cast (by omega : _ = _)
        linarith
      · by_cases hi'k : i' = k
        · subst hi'k
          simp only [hii', hi'_eq, show ¬ (i.val = i.val + 1 + 1) by omega,
            ↓reduceIte, mul_zero, zero_add, hnum2]
          field_simp [hi1, hi2]; simp
        · have hne_k1 : i.val + 1 ≠ k.val := fun heq ↦ hi'k (Fin.ext (by dsimp [i']; exact heq))
          have hne_val : i.val ≠ k.val := fun heq ↦ hik (Fin.ext heq)
          by_cases hadj : k.val + 1 = i.val
          · have hk_ne : ((h - k.val : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            simp only [hik, hi'k, hadj, hne_k1, show i.val + 1 ≠ i.val by omega, or_true,
              ↓reduceIte, mul_zero, add_zero, hnum1]
            rw [show h + 1 - i.val = h - k.val by omega]; field_simp [hi1, hk_ne]
          · simp [hik, hi'k, hne_k1, hne_val, hadj, Ne.symm hadj]
    · intro r hr hri'
      simp [cartanT, Matrix.of_apply, (Finset.mem_erase.mp hr).1,
        show r.val ≠ i.val + 1 from fun heq ↦ hri' (Fin.ext (by dsimp [i']; omega))]
    · intro hi'; exact absurd (Finset.mem_erase.mpr ⟨hii'.symm, Finset.mem_univ i'⟩) hi'
  · rw [Finset.sum_eq_single i]
    · simp only [cartanT, Matrix.of_apply, ↓reduceIte]
      by_cases hik : i = k
      · subst hik; simp only [↓reduceIte, hnum1]; field_simp [hi1]
        exact_mod_cast (by have := i.isLt; omega : h + 1 - i.val = (h - i.val) * 2)
      · by_cases hadj : k.val + 1 = i.val
        · have hk_ne : ((h - k.val : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simp only [hik, hadj, or_true, ↓reduceIte, hnum1]
          rw [show h + 1 - i.val = h - k.val by omega]; field_simp [hi1, hk_ne]
        · simp [hik, hadj, Ne.symm hadj, show i.val + 1 ≠ k.val by have := k.isLt; omega]
    · intro r _ hri
      simp [cartanT, Matrix.of_apply, hri, show r.val ≠ i.val + 1 by have := r.isLt; omega]
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Congruence identity ${}^t T_h P_h T_h = A_h$ over $\mathbb{C}$. -/
theorem cartanT_conjTranspose_mul_cartanP_mul_cartanT (h : ℕ) :
    ((cartanT h).map (Rat.cast : ℚ → ℂ))ᴴ * cartanP h *
      ((cartanT h).map (Rat.cast : ℚ → ℂ)) = cartanMatrixA h := by
  ext i k
  have hstar_rat : ∀ q : ℚ, star (q : ℂ) = (q : ℂ) := fun q ↦ by simp
  have hrat := congrArg (fun M : Matrix (Fin h) (Fin h) ℚ ↦ (M i k : ℂ))
    (cartanT_transpose_mul_diag_mul_cartanT_rat h)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.of_apply,
    Rat.cast_sum, Rat.cast_mul, apply_ite (Rat.cast : ℚ → ℂ), Rat.cast_natCast,
    Rat.cast_zero] at hrat
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
    Matrix.diagonal_apply, cartanP, cartanMatrixA_def, Matrix.of_apply, hstar_rat]
  rw [hrat]
  split_ifs <;> simp

/-- The Cartan matrix $A_h$ is positive definite for every $h \in \mathbb{N}$. -/
theorem posDef_cartanMatrixA (h : ℕ) : (cartanMatrixA h).PosDef := by
  have hP : (cartanP h).PosDef := Matrix.PosDef.diagonal fun j ↦
    RCLike.ofReal_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega)))
  have hmul : ((cartanS h).map (Rat.cast : ℚ → ℂ)) *
      ((cartanT h).map (Rat.cast : ℚ → ℂ)) = 1 := by
    ext i k
    have hE := congrArg (fun M : Matrix (Fin h) (Fin h) ℚ ↦ (M i k : ℂ)) (cartanS_mul_cartanT h)
    simp only [Matrix.mul_apply, Matrix.one_apply, Rat.cast_sum, Rat.cast_mul] at hE
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply]
    rw [hE]
    split_ifs <;> simp
  rw [← cartanT_conjTranspose_mul_cartanP_mul_cartanT h]
  refine hP.conjTranspose_mul_mul_same fun x y hxy ↦ ?_
  have h := congrArg ((cartanS h).map (Rat.cast : ℚ → ℂ)).mulVec hxy
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec,
    Matrix.one_mulVec] at h

private lemma intCast_sub_zmodVal_dvd (n : ℕ) [NeZero n] (a : ℤ) :
    ((n : ℕ) : ℤ) ∣ (((a : ZMod n).val : ℤ) - a) := by
  have h0 : ((((a : ZMod n).val : ℤ) - a : ℤ) : ZMod n) = 0 := by push_cast; simp
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0

private lemma zmod_eq_of_dvd_sub_val {n : ℕ} [NeZero n] {x y : ZMod n}
    (h : ((n : ℕ) : ℤ) ∣ ((x.val : ℤ) - (y.val : ℤ))) : x = y := by
  rw [← sub_eq_zero, ← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y]
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h

private lemma imagQuadToComplex_delta_mul_star (d : ℕ) [NeZero d] (hsf : Squarefree d) :
    imagQuadToComplex d (imagQuadDelta d hsf : ImagQuadField d) *
      star (imagQuadToComplex d (imagQuadDelta d hsf : ImagQuadField d)) =
    ((imagQuadDeltaNormSq d : ℕ) : ℂ) := by
  rw [← imagQuadToComplex_star, ← map_mul, mul_star_coe_imagQuadDelta, map_natCast]

private lemma imagQuadToComplex_delta_ne_zero (d : ℕ) [NeZero d] (hsf : Squarefree d) :
    imagQuadToComplex d (imagQuadDelta d hsf : ImagQuadField d) ≠ 0 := fun h0 ↦
  coe_imagQuadDelta_ne_zero d hsf (imagQuadToComplex_injective d (by simpa using h0))

private lemma star_coe_imagQuadDelta_ne_zero (d : ℕ) [NeZero d] (hsf : Squarefree d) :
    star (imagQuadDelta d hsf : ImagQuadField d) ≠ 0 := by
  rw [ne_eq, star_eq_zero]; exact coe_imagQuadDelta_ne_zero d hsf

local instance instNeZeroSubFinVal (h : ℕ) (j : Fin h) : NeZero (h - j.val) :=
  ⟨by have := j.isLt; omega⟩

/-- Invertible $h \times h$ transformation $T = \overline{\delta}^{-1} T_h \in \mathrm{GL}_h(K)$
for the Cartan $A_h$ theta expansion. -/
noncomputable def cartanGL (d : ℕ) [NeZero d] (hsf : Squarefree d) (h : ℕ) :
    GL (Fin h) (ImagQuadField d) :=
  let δbar : ImagQuadField d := star (imagQuadDelta d hsf : ImagQuadField d)
  have hδbar : δbar ≠ 0 := star_coe_imagQuadDelta_ne_zero d hsf
  ⟨δbar⁻¹ • (cartanT h).map (algebraMap ℚ (ImagQuadField d)),
    δbar • (cartanS h).map (algebraMap ℚ (ImagQuadField d)),
    by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hδbar, one_smul]
      apply Matrix.ext; intro i k
      have hE := congrArg (fun M : Matrix (Fin h) (Fin h) ℚ ↦
        algebraMap ℚ (ImagQuadField d) (M i k)) (cartanT_mul_cartanS h)
      simpa [Matrix.mul_apply, Matrix.one_apply] using hE,
    by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hδbar, one_smul]
      apply Matrix.ext; intro i k
      have hE := congrArg (fun M : Matrix (Fin h) (Fin h) ℚ ↦
        algebraMap ℚ (ImagQuadField d) (M i k)) (cartanS_mul_cartanT h)
      simpa [Matrix.mul_apply, Matrix.one_apply] using hE⟩

private lemma cartanGL_inv_mem_intMat (d : ℕ) [NeZero d] (hsf : Squarefree d) (h : ℕ) :
    (cartanGL d hsf h)⁻¹.val ∈ intMatAddSubgroup d h h := by
  rw [mem_intMatAddSubgroup_iff]; intro i j
  change IsIntegral ℤ ((star (imagQuadDelta d hsf : ImagQuadField d) •
    (cartanS h).map (algebraMap ℚ (ImagQuadField d))) i j)
  simp only [Matrix.smul_apply, Matrix.map_apply, cartanS, Matrix.of_apply, smul_eq_mul]
  split_ifs
  · push_cast
    exact (isIntegral_star_imagQuadDelta d hsf).mul (isIntegral_intCast _)
  · simp [isIntegral_zero]

private lemma cartanGL_conjTranspose_mul_mul (d : ℕ) [NeZero d] (hsf : Squarefree d) (h : ℕ) :
    (mapImagQuadComplex d (cartanGL d hsf h).val)ᴴ *
        (((imagQuadDeltaNormSq d : ℕ) : ℂ) • cartanP h) *
      mapImagQuadComplex d (cartanGL d hsf h).val = cartanMatrixA h := by
  set δℂ : ℂ := imagQuadToComplex d (imagQuadDelta d hsf : ImagQuadField d)
  have hδℂ : δℂ ≠ 0 := imagQuadToComplex_delta_ne_zero d hsf
  have hstar_δℂ : star δℂ ≠ 0 := by rwa [ne_eq, star_eq_zero]
  have hnorm : δℂ * star δℂ = ((imagQuadDeltaNormSq d : ℕ) : ℂ) :=
    imagQuadToComplex_delta_mul_star d hsf
  have hmap : mapImagQuadComplex d (cartanGL d hsf h).val =
      (star δℂ)⁻¹ • ((cartanT h).map (Rat.cast : ℚ → ℂ)) := by
    ext i j; simp [cartanGL, δℂ, mapImagQuadComplex_apply, imagQuadToComplex_star]
  rw [hmap, Matrix.conjTranspose_smul, star_inv₀, star_star, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    ← cartanT_conjTranspose_mul_cartanP_mul_cartanT h]
  have hscalar : (star δℂ)⁻¹ * δℂ⁻¹ * ((imagQuadDeltaNormSq d : ℕ) : ℂ) = 1 := by
    field_simp [hδℂ, hstar_δℂ]; rw [mul_comm, hnorm]
  rw [smul_smul, hscalar, one_smul]

private noncomputable def cartanShiftCol (d : ℕ) [NeZero d] (hsf : Squarefree d) {g h : ℕ}
    (β : Fin h → Fin g → ImagQuadField d) (j : Fin h) (i : Fin g) : ImagQuadField d :=
  let δ : ImagQuadField d := (imagQuadDelta d hsf : ImagQuadField d)
  if hj : j.val = 0 then
    β j i / (((h - j.val : ℕ) : ImagQuadField d) * δ)
  else
    -(β ⟨j.val - 1, by omega⟩ i / (((h - (j.val - 1) : ℕ) : ImagQuadField d) * δ)) +
      β j i / (((h - j.val : ℕ) : ImagQuadField d) * δ)

private noncomputable def cartanRep (d : ℕ) [NeZero d] (hsf : Squarefree d) {g h : ℕ}
    (u : (j : Fin h) → Fin g → ZMod (imagQuadDeltaNormSq d * (h - j.val)))
    (v : (j : Fin h) → Fin g → ZMod (h - j.val)) :
    Matrix (Fin g) (Fin h) (ImagQuadField d) :=
  let δ : ImagQuadField d := (imagQuadDelta d hsf : ImagQuadField d)
  Matrix.of fun i j ↦
    cartanShiftCol d hsf (fun k i' ↦ ((u k i').val : ImagQuadField d) +
      ((v k i').val : ImagQuadField d) * δ) j i

private lemma sum_cartanShiftCol (d : ℕ) [NeZero d] (hsf : Squarefree d) {g h : ℕ}
    (β : Fin h → Fin g → ImagQuadField d) (i : Fin g) :
    ∀ (m : ℕ) (hm : m < h),
      (∑ r ∈ Finset.univ.filter (fun r : Fin h ↦ r.val ≤ m), cartanShiftCol d hsf β r i) =
        β ⟨m, hm⟩ i / (((h - m : ℕ) : ImagQuadField d) *
          (imagQuadDelta d hsf : ImagQuadField d))
  | 0, hm => by
    have hfilt : Finset.univ.filter (fun r : Fin h ↦ r.val ≤ 0) = {⟨0, hm⟩} := by
      ext r; simp [Fin.ext_iff]
    rw [hfilt, Finset.sum_singleton]
    simp [cartanShiftCol]
  | m + 1, hm => by
    have hfilt : Finset.univ.filter (fun r : Fin h ↦ r.val ≤ m + 1) =
        insert ⟨m + 1, hm⟩ (Finset.univ.filter (fun r : Fin h ↦ r.val ≤ m)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨m + 1, hm⟩ : Fin h) ∉
        Finset.univ.filter (fun r : Fin h ↦ r.val ≤ m) := by simp
    rw [hfilt, Finset.sum_insert hnotmem, sum_cartanShiftCol d hsf β i m (by omega)]
    simp only [cartanShiftCol, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      Nat.add_sub_cancel]
    abel

private lemma cartanShiftCol_mul_cartanS (d : ℕ) [NeZero d] (hsf : Squarefree d) {g h : ℕ}
    (β : Fin h → Fin g → ImagQuadField d) :
    (Matrix.of fun i j ↦ cartanShiftCol d hsf β j i) * ((cartanGL d hsf h)⁻¹.val)ᴴ =
      Matrix.of fun i j ↦ β j i := by
  set δ : ImagQuadField d := (imagQuadDelta d hsf : ImagQuadField d)
  have hδ : δ ≠ 0 := coe_imagQuadDelta_ne_zero d hsf
  have hS_conj : ((cartanGL d hsf h)⁻¹.val)ᴴ =
      δ • ((cartanS h)ᵀ.map (algebraMap ℚ (ImagQuadField d))) := by
    apply Matrix.ext; intro r j; simp [cartanGL, Matrix.conjTranspose_apply, δ]
  rw [hS_conj]
  apply Matrix.ext; intro i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.transpose_apply, cartanS, smul_eq_mul]
  have hsum_eq :
      (∑ r : Fin h, cartanShiftCol d hsf β r i *
        (δ * (algebraMap ℚ (ImagQuadField d))
          (if r.val ≤ j.val then ((h - j.val : ℕ) : ℚ) else 0))) =
      (∑ r ∈ Finset.univ.filter (fun r : Fin h ↦ r.val ≤ j.val),
        cartanShiftCol d hsf β r i) * (δ * ((h - j.val : ℕ) : ImagQuadField d)) := by
    rw [Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs <;> simp
  rw [hsum_eq, sum_cartanShiftCol d hsf β i j.val j.isLt]
  have hh : ((h - j.val : ℕ) : ImagQuadField d) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [δ] at hδ ⊢
  field_simp [hδ, hh]

private lemma mul_cartanGL_conjTranspose_eq_cartanShiftCol (d : ℕ) [NeZero d] (hsf : Squarefree d)
    {g h : ℕ} (β : Fin h → Fin g → ImagQuadField d) :
    (Matrix.of fun i j ↦ β j i) * ((cartanGL d hsf h).val)ᴴ =
      Matrix.of fun i j ↦ cartanShiftCol d hsf β j i := by
  have hmul : ((cartanGL d hsf h)⁻¹.val)ᴴ * ((cartanGL d hsf h).val)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one]
  rw [← cartanShiftCol_mul_cartanS d hsf β, Matrix.mul_assoc, hmul, Matrix.mul_one]

private lemma cartanRep_mem (d : ℕ) [NeZero d] (hsf : Squarefree d) {g h : ℕ}
    (u : (j : Fin h) → Fin g → ZMod (imagQuadDeltaNormSq d * (h - j.val)))
    (v : (j : Fin h) → Fin g → ZMod (h - j.val)) :
    cartanRep d hsf u v ∈ rightMulIntMatAddSubgroup d g h ((cartanGL d hsf h).val)ᴴ := by
  rw [mem_rightMulIntMatAddSubgroup_conjTranspose_iff, mem_intMatAddSubgroup_iff]
  have hmul : cartanRep d hsf u v * ((cartanGL d hsf h)⁻¹.val)ᴴ =
      Matrix.of fun i j ↦ (((u j i).val : ℤ) : ImagQuadField d) +
        (((v j i).val : ℤ) : ImagQuadField d) * (imagQuadDelta d hsf : ImagQuadField d) := by
    simpa [cartanRep] using cartanShiftCol_mul_cartanS d hsf
      (fun k i' ↦ ((u k i').val : ImagQuadField d) +
        ((v k i').val : ImagQuadField d) * (imagQuadDelta d hsf : ImagQuadField d))
  rw [hmul]; intro i j; simp only [Matrix.of_apply]
  exact (isIntegral_intCast _).add
    ((isIntegral_intCast _).mul (RingOfIntegers.isIntegral_coe _))

private lemma cartanRep_bijective (d : ℕ) [NeZero d] (hsf : Squarefree d) (g h : ℕ) :
    Function.Bijective fun p :
        ((j : Fin h) → Fin g → ZMod (imagQuadDeltaNormSq d * (h - j.val))) ×
          ((j : Fin h) → Fin g → ZMod (h - j.val)) ↦
      thetaGroupG1Mk d g h (cartanGL d hsf h)
        ⟨cartanRep d hsf p.1 p.2, cartanRep_mem d hsf p.1 p.2⟩ := by
  set N : ℕ := imagQuadDeltaNormSq d
  set δ : ImagQuadField d := (imagQuadDelta d hsf : ImagQuadField d)
  let q (k : ℕ) (u : ℤ) (v : ℤ) : ImagQuadField d :=
    ((u : ImagQuadField d) + (v : ImagQuadField d) * δ) / (((h - k : ℕ) : ImagQuadField d) * δ)
  constructor
  · rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq
    rw [thetaGroupG1Mk_eq_iff, mem_intMatAddSubgroup_iff] at heq
    have huv_rec : ∀ (m : ℕ) (hm : m < h) (i : Fin g),
        u₁ ⟨m, hm⟩ i = u₂ ⟨m, hm⟩ i ∧ v₁ ⟨m, hm⟩ i = v₂ ⟨m, hm⟩ i := by
      intro m; induction m with
      | zero =>
        intro hm i
        have hi0 : IsIntegral ℤ (q 0 (u₁ ⟨0, hm⟩ i).val (v₁ ⟨0, hm⟩ i).val -
            q 0 (u₂ ⟨0, hm⟩ i).val (v₂ ⟨0, hm⟩ i).val) := by
          have hraw := heq i ⟨0, hm⟩
          simp only [Matrix.sub_apply, cartanRep, Matrix.of_apply, cartanShiftCol,
            ↓reduceDIte] at hraw
          simpa only [q, δ, Int.cast_natCast] using hraw
        have hdvd := (isIntegral_div_natCast_mul_imagQuadDelta_sub_iff hsf (by omega : 0 < h - 0)
          ((u₁ ⟨0, hm⟩ i).val : ℤ) ((v₁ ⟨0, hm⟩ i).val : ℤ)
          ((u₂ ⟨0, hm⟩ i).val : ℤ) ((v₂ ⟨0, hm⟩ i).val : ℤ)).mp hi0
        have : NeZero (h - 0) := ⟨by omega⟩
        exact ⟨zmod_eq_of_dvd_sub_val (by simpa [Nat.mul_comm] using hdvd.1),
          zmod_eq_of_dvd_sub_val hdvd.2⟩
      | succ m ih =>
        intro hm i
        obtain ⟨hu_prev, hv_prev⟩ := ih (by omega) i
        have hi_succ : IsIntegral ℤ (q (m + 1) (u₁ ⟨m + 1, hm⟩ i).val (v₁ ⟨m + 1, hm⟩ i).val -
            q (m + 1) (u₂ ⟨m + 1, hm⟩ i).val (v₂ ⟨m + 1, hm⟩ i).val) := by
          have hraw := heq i ⟨m + 1, hm⟩
          simp only [Matrix.sub_apply, cartanRep, Matrix.of_apply, cartanShiftCol,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.succ_sub_one,
            hu_prev, hv_prev] at hraw
          convert hraw using 1; simp only [q, δ, Int.cast_natCast]; ring
        have hdvd := (isIntegral_div_natCast_mul_imagQuadDelta_sub_iff hsf
          (by omega : 0 < h - (m + 1))
          ((u₁ ⟨m + 1, hm⟩ i).val : ℤ) ((v₁ ⟨m + 1, hm⟩ i).val : ℤ)
          ((u₂ ⟨m + 1, hm⟩ i).val : ℤ) ((v₂ ⟨m + 1, hm⟩ i).val : ℤ)).mp hi_succ
        have : NeZero (h - (m + 1)) := ⟨by omega⟩
        exact ⟨zmod_eq_of_dvd_sub_val (by simpa [Nat.mul_comm] using hdvd.1),
          zmod_eq_of_dvd_sub_val hdvd.2⟩
    exact Prod.ext
      (funext fun j ↦ funext fun i ↦ (huv_rec j.val j.isLt i).1)
      (funext fun j ↦ funext fun i ↦ (huv_rec j.val j.isLt i).2)
  · intro γ
    obtain ⟨x, rfl⟩ := thetaGroupG1Mk_surjective d g h (cartanGL d hsf h) γ
    obtain ⟨M, hM, hMT⟩ := mem_rightMulIntMatAddSubgroup_iff.mp x.2
    rw [mem_intMatAddSubgroup_iff] at hM
    choose a b hM_eq using fun j i ↦
      (isIntegral_iff_exists_int_add_mul_imagQuadDelta hsf _).mp (hM i j)
    let u : (j : Fin h) → Fin g → ZMod (N * (h - j.val)) := fun j i ↦ (a j i : ZMod _)
    let v : (j : Fin h) → Fin g → ZMod (h - j.val) := fun j i ↦ (b j i : ZMod _)
    refine ⟨(u, v), ?_⟩
    rw [thetaGroupG1Mk_eq_iff, ← hMT, mem_intMatAddSubgroup_iff]
    have hM_mul : M * ((cartanGL d hsf h).val)ᴴ =
        Matrix.of fun i j ↦ cartanShiftCol d hsf (fun k i' ↦ M i' k) j i :=
      mul_cartanGL_conjTranspose_eq_cartanShiftCol d hsf (fun k i' ↦ M i' k)
    rw [hM_mul]; intro i j
    have hterm_int : ∀ (k : Fin h),
        IsIntegral ℤ (q k.val (u k i).val (v k i).val -
          M i k / (((h - k.val : ℕ) : ImagQuadField d) * δ)) := fun k ↦ by
      rw [hM_eq k i,
        isIntegral_div_natCast_mul_imagQuadDelta_sub_iff hsf (by omega : 0 < h - k.val)]
      exact ⟨by simpa [Nat.mul_comm] using intCast_sub_zmodVal_dvd (N * (h - k.val)) (a k i),
        intCast_sub_zmodVal_dvd (h - k.val) (b k i)⟩
    simp only [Matrix.sub_apply, cartanRep, Matrix.of_apply, cartanShiftCol]
    split_ifs with hj0
    · exact hterm_int j
    · have hsub_eq :
          (-q (j.val - 1) (u ⟨j.val - 1, by omega⟩ i).val (v ⟨j.val - 1, by omega⟩ i).val +
              q j.val (u j i).val (v j i).val) -
            (-(M i ⟨j.val - 1, by omega⟩ / (((h - (j.val - 1) : ℕ) : ImagQuadField d) * δ)) +
              M i j / (((h - j.val : ℕ) : ImagQuadField d) * δ)) =
          -(q (j.val - 1) (u ⟨j.val - 1, by omega⟩ i).val (v ⟨j.val - 1, by omega⟩ i).val -
              M i ⟨j.val - 1, by omega⟩ / (((h - (j.val - 1) : ℕ) : ImagQuadField d) * δ)) +
            (q j.val (u j i).val (v j i).val -
              M i j / (((h - j.val : ℕ) : ImagQuadField d) * δ)) := by dsimp [q]; ring
      simp only [q, Int.cast_natCast] at hsub_eq
      rw [hsub_eq]; exact (hterm_int ⟨j.val - 1, by omega⟩).neg.add (hterm_int j)

/-- **Section 2.2 Cartan $A_h$ theta expansion**: for positive squarefree $d$, $g \in \mathbb{N}$,
$h \ge 1$, $\alpha_1, \ldots, \alpha_h \in K^g$, and $W \in \mathbb{H}_{\mathrm{I}}^{(g)}$,
$\Theta^{A_h}\begin{bmatrix} (\alpha_1, \ldots, \alpha_h) \\ 0 \end{bmatrix}(W)$ equals the
$(u_1, v_1), \ldots, (u_h, v_h)$ sum over $u_j \in (\mathbb{Z}/|\delta|^2(h + 1 - j)\mathbb{Z})^g$
and $v_j \in (\mathbb{Z}/(h + 1 - j)\mathbb{Z})^g$ of the $h$-fold product of column-vector theta
functions at $((h + 2 - j)(h + 1 - j)|\delta|^2) W$. -/
theorem hermitianThetaChar_cartanMatrixA (d : ℕ) [NeZero d] (hsf : Squarefree d)
    {g h : ℕ} (α : Fin h → Fin g → ImagQuadField d)
    {W : Matrix (Fin g) (Fin g) ℂ} (hW : W.IsHermitianUpperHalf) :
    hermitianThetaChar d (cartanMatrixA h) (Matrix.of fun i j ↦ α j i) 0 W =
      ∑ u : (j : Fin h) → Fin g → ZMod (imagQuadDeltaNormSq d * (h - j.val)),
        ∑ v : (j : Fin h) → Fin g → ZMod (h - j.val),
          ∏ j : Fin h,
            hermitianThetaVec d
              (if j.val = 0 then
                fun i ↦ (α j i + ((u j i).val : ImagQuadField d) +
                  ((v j i).val : ImagQuadField d) * (imagQuadDelta d hsf : ImagQuadField d)) /
                  (((h - j.val : ℕ) : ImagQuadField d) *
                    (imagQuadDelta d hsf : ImagQuadField d))
              else
                fun i ↦
                  -(α ⟨j.val - 1, by omega⟩ i +
                      ((u ⟨j.val - 1, by omega⟩ i).val : ImagQuadField d) +
                      ((v ⟨j.val - 1, by omega⟩ i).val : ImagQuadField d) *
                        (imagQuadDelta d hsf : ImagQuadField d)) /
                    (((h - (j.val - 1) : ℕ) : ImagQuadField d) *
                      (imagQuadDelta d hsf : ImagQuadField d)) +
                  (α j i + ((u j i).val : ImagQuadField d) +
                      ((v j i).val : ImagQuadField d) *
                        (imagQuadDelta d hsf : ImagQuadField d)) /
                    (((h - j.val : ℕ) : ImagQuadField d) *
                      (imagQuadDelta d hsf : ImagQuadField d)))
              0 ((((h + 1 - j.val) * (h - j.val) * imagQuadDeltaNormSq d : ℕ) : ℂ) • W) := by
  set N : ℕ := imagQuadDeltaNormSq d
  set δ : ImagQuadField d := (imagQuadDelta d hsf : ImagQuadField d)
  let P : Matrix (Fin h) (Fin h) ℂ := ((N : ℕ) : ℂ) • cartanP h
  have hP_diag : P = Matrix.diagonal fun j : Fin h ↦
      ((((h + 1 - j.val) * (h - j.val) * N : ℕ) : ℚ) : ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [P, cartanP, hij]; ring
  have hP : P.PosDef := by
    rw [hP_diag]
    exact Matrix.PosDef.diagonal fun j ↦ RCLike.ofReal_pos.mpr
      (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
        (imagQuadDeltaNormSq_pos d)))
  let A₀ : Matrix (Fin g) (Fin h) (ImagQuadField d) :=
    Matrix.of fun i j ↦ cartanShiftCol d hsf α j i
  have hbridge := hermitianThetaChar_eq_sum_of_bijective_thetaGroupG1 d (cartanGL d hsf h)
    (cartanGL_inv_mem_intMat d hsf h) hP (cartanGL_conjTranspose_mul_mul d hsf h) A₀ hW
    (fun p : ((j : Fin h) → Fin g → ZMod (N * (h - j.val))) ×
        ((j : Fin h) → Fin g → ZMod (h - j.val)) ↦ cartanRep d hsf p.1 p.2)
    (fun p ↦ cartanRep_mem d hsf p.1 p.2) (cartanRep_bijective d hsf g h)
  rw [cartanShiftCol_mul_cartanS d hsf α] at hbridge
  rw [hbridge, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [hP_diag, hermitianThetaChar_diagonal_rat d
    (α := fun j : Fin h ↦ (((h + 1 - j.val) * (h - j.val) * N : ℕ) : ℚ))
    (fun j ↦ Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
      (imagQuadDeltaNormSq_pos d))) _ 0 hW]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Rat.cast_natCast]
  congr 1; funext i
  simp only [Matrix.add_apply, A₀, cartanRep, Matrix.of_apply, cartanShiftCol, δ]
  split_ifs with hj0
  · field_simp [coe_imagQuadDelta_ne_zero d hsf]; ring
  · have h1 : ((h - (j.val - 1) : ℕ) : ImagQuadField d) * δ ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (coe_imagQuadDelta_ne_zero d hsf)
    have h2 : ((h - j.val : ℕ) : ImagQuadField d) * δ ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (coe_imagQuadDelta_ne_zero d hsf)
    field_simp [h1, h2]; ring

end CartanAH

end Papers.arxiv_2301_09243

end
