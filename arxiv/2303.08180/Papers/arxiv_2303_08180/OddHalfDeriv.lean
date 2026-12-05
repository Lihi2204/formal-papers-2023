module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Yang Yang, Xiaomin Tang, and Abror Khudoyberdiyev,
"Transposed Poisson structures on Schrodinger algebra in (n+1)-dimensional space-time",
arXiv:2303.08180, https://arxiv.org/abs/2303.08180.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2303_08180.Grading

/-!
# Vanishing of Odd-Degree $\frac{1}{2}$-Derivations on the Schrödinger Algebra

This file proves that every odd-degree $\frac{1}{2}$-derivation of the Schrödinger Lie algebra
`Papers.arxiv_2303_08180.Schrodinger n K` over a field `K` of characteristic zero vanishes
identically whenever `1 ≤ n` (covering `n = 1`, `n = 2`, and `3 ≤ n` uniformly).

## Main declarations

* `Papers.arxiv_2303_08180.isHomogeneousDeltaDerivation_schrodingerGrading_one_iff`:
  equivalence between degree-`1` homogeneous `δ`-derivations under `schrodingerGrading n R` and
  `δ`-derivations swapping `(S_n)_0` and `(S_n)_1`.
* `Papers.arxiv_2303_08180.odd_halfDeriv_eq_zero`: every degree-`1` homogeneous
  `2⁻¹`-derivation of `Schrodinger n K` (`1 ≤ n`) over a field `K` of characteristic zero is
  zero.
* `Papers.arxiv_2303_08180.odd_halfDeriv_eq_zero_of_three_le`: explicit `3 ≤ n` specialization.
* `Papers.arxiv_2303_08180.odd_halfDeriv_eq_zero_one`,
  `Papers.arxiv_2303_08180.odd_halfDeriv_eq_zero_two`: explicit `n = 1` and `n = 2`
  specializations.
* `Papers.arxiv_2303_08180.odd_halfDeriv_eq_zero_of_maps`: odd `2⁻¹`-derivation vanishing
  formulated with explicit `(S_n)_0 ↦ (S_n)_1` and `(S_n)_1 ↦ (S_n)_0` inclusion hypotheses.
* `Papers.arxiv_2303_08180.homogeneousDeltaDerivationSubmodule_one_eq_bot`,
  `Papers.arxiv_2303_08180.homogeneousDeltaDerivationEndSubmodule_one_eq_bot`: submodule
  formulations showing the degree-`1` `2⁻¹`-derivation subspace is `⊥`.

## Source correspondence

* Section 3 (`\label{13}`, arXiv:2303.08180):
  `Papers.arxiv_2303_08180.odd_halfDeriv_eq_zero_of_three_le` and
  `Papers.arxiv_2303_08180.odd_halfDeriv_eq_zero_of_maps`, generalized to all `1 ≤ n` in
  `Papers.arxiv_2303_08180.odd_halfDeriv_eq_zero` (with explicit `n = 1` and `n = 2`
  specializations `Papers.arxiv_2303_08180.odd_halfDeriv_eq_zero_one` and
  `Papers.arxiv_2303_08180.odd_halfDeriv_eq_zero_two`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_08180

open LieAlgebra LieAlgebra.Heisenberg

/-! ### 1. Degree-1 homogeneity and coordinate helpers -/

section Helpers

private lemma zmod_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private lemma zmod_two_eq_zero_or_one (g : ZMod 2) : g = 0 ∨ g = 1 := by
  fin_cases g
  · left; rfl
  · right; rfl

private lemma two_smul_map_lie {n : ℕ} {K : Type*} [Field K]
    {φ : Schrodinger n K →ₗ[K] Schrodinger n K} (hφ : IsDeltaDerivation ((2 : K)⁻¹) φ)
    (h2 : (2 : K) ≠ 0) (u v : Schrodinger n K) :
    (2 : K) • φ ⁅u, v⁆ = ⁅φ u, v⁆ + ⁅u, φ v⁆ := by
  rw [hφ.map_lie u v, smul_smul, mul_inv_cancel₀ h2, one_smul]

private lemma mem_grading_one_of_zero {n : ℕ} {R : Type*} [CommRing R] {δ : R}
    {φ₁ : Schrodinger n R →ₗ[R] Schrodinger n R}
    (hφ₁ : IsHomogeneousDeltaDerivation (schrodingerGrading n R) δ 1 φ₁)
    {u : Schrodinger n R} (hu : u ∈ schrodingerGrading n R 0) :
    φ₁ u ∈ schrodingerGrading n R 1 := by
  simpa only [add_zero] using hφ₁.map_mem hu

private lemma mem_grading_zero_of_one {n : ℕ} {R : Type*} [CommRing R] {δ : R}
    {φ₁ : Schrodinger n R →ₗ[R] Schrodinger n R}
    (hφ₁ : IsHomogeneousDeltaDerivation (schrodingerGrading n R) δ 1 φ₁)
    {u : Schrodinger n R} (hu : u ∈ schrodingerGrading n R 1) :
    φ₁ u ∈ schrodingerGrading n R 0 := by
  simpa only [zmod_one_add_one] using hφ₁.map_mem hu

private lemma eq_sum_xEl_add_yEl_of_mem_one {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {u : Schrodinger n K} (hu : u ∈ schrodingerGrading n K 1) :
    u = (∑ j : Fin n, xCoeff j u • (xEl j : Schrodinger n K)) +
      (∑ j : Fin n, yCoeff j u • (yEl j : Schrodinger n K)) := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨he, hf, hh, hz, hs⟩ := mem_schrodingerGrading_one_iff_coeff.mp hu
  have hsum := eq_sum_schrodinger u
  have hs0 : (∑ p : {p : Fin n × Fin n // p.1 < p.2},
      sCoeff p.1.1 p.1.2 u • (sEl p.1.1 p.1.2 : Schrodinger n K)) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ by simp only [hs p, zero_smul]
  rw [he, hf, hh, hz, hs0] at hsum
  simpa only [zero_smul, zero_add, add_zero] using hsum

private lemma eq_sum_even_of_mem_zero {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {u : Schrodinger n K} (hu : u ∈ schrodingerGrading n K 0) :
    u = eCoeff u • eEl + fCoeff u • fEl + hCoeff u • hEl + zCoeff u • zEl +
      ∑ p : {p : Fin n × Fin n // p.1 < p.2},
        sCoeff p.1.1 p.1.2 u • (sEl p.1.1 p.1.2 : Schrodinger n K) := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨hx, hy⟩ := mem_schrodingerGrading_zero_iff.mp hu
  have hsum := eq_sum_schrodinger u
  simp only [hx, hy, zero_smul, Finset.sum_const_zero, add_zero] at hsum
  exact hsum

private lemma eq_zero_of_mem_one {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {u : Schrodinger n K} (hu : u ∈ schrodingerGrading n K 1)
    (hx : ∀ i, xCoeff i u = 0) (hy : ∀ i, yCoeff i u = 0) : u = 0 := by
  rw [eq_sum_xEl_add_yEl_of_mem_one hu]
  simp only [hx, hy, zero_smul, Finset.sum_const_zero, add_zero]

private lemma eq_zero_of_mem_zero {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {u : Schrodinger n K} (hu : u ∈ schrodingerGrading n K 0)
    (he : eCoeff u = 0) (hf : fCoeff u = 0) (hh : hCoeff u = 0) (hz : zCoeff u = 0)
    (hs : ∀ p : {p : Fin n × Fin n // p.1 < p.2}, sCoeff p.1.1 p.1.2 u = 0) : u = 0 := by
  rw [eq_sum_even_of_mem_zero hu, he, hf, hh, hz]
  simp only [zero_smul, hs, Finset.sum_const_zero, add_zero]

private lemma xCoeff_sum_xEl {n : ℕ} {R : Type*} [CommRing R] (c : Fin n → R) (i : Fin n) :
    xCoeff i (∑ j : Fin n, c j • (xEl j : Schrodinger n R)) = c i := by
  simp only [map_sum, map_smul, smul_eq_mul, xCoeff_xEl, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma yCoeff_sum_yEl {n : ℕ} {R : Type*} [CommRing R] (c : Fin n → R) (i : Fin n) :
    yCoeff i (∑ j : Fin n, c j • (yEl j : Schrodinger n R)) = c i := by
  simp only [map_sum, map_smul, smul_eq_mul, yCoeff_yEl, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma xCoeff_sum_yEl {n : ℕ} {R : Type*} [CommRing R] (c : Fin n → R) (i : Fin n) :
    xCoeff i (∑ j : Fin n, c j • (yEl j : Schrodinger n R)) = 0 := by
  simp only [map_sum, map_smul, smul_eq_mul, xCoeff_yEl, mul_zero, Finset.sum_const_zero]

private lemma yCoeff_sum_xEl {n : ℕ} {R : Type*} [CommRing R] (c : Fin n → R) (i : Fin n) :
    yCoeff i (∑ j : Fin n, c j • (xEl j : Schrodinger n R)) = 0 := by
  simp only [map_sum, map_smul, smul_eq_mul, yCoeff_xEl, mul_zero, Finset.sum_const_zero]

private lemma lie_of_mem_one {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (a : Schrodinger n K) {u : Schrodinger n K} (hu : u ∈ schrodingerGrading n K 1) :
    ⁅a, u⁆ = (∑ j : Fin n, xCoeff j u • ⁅a, (xEl j : Schrodinger n K)⁆) +
      (∑ j : Fin n, yCoeff j u • ⁅a, (yEl j : Schrodinger n K)⁆) := by
  conv_lhs => rw [eq_sum_xEl_add_yEl_of_mem_one hu]
  simp only [lie_add, lie_sum, lie_smul]

private lemma lie_left_of_mem_one {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {u : Schrodinger n K} (hu : u ∈ schrodingerGrading n K 1) (a : Schrodinger n K) :
    ⁅u, a⁆ = (∑ j : Fin n, xCoeff j u • ⁅(xEl j : Schrodinger n K), a⁆) +
      (∑ j : Fin n, yCoeff j u • ⁅(yEl j : Schrodinger n K), a⁆) := by
  conv_lhs => rw [eq_sum_xEl_add_yEl_of_mem_one hu]
  simp only [add_lie, sum_lie, smul_lie]

private lemma lie_hEl_of_mem_one {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {u : Schrodinger n K} (hu : u ∈ schrodingerGrading n K 1) :
    ⁅(hEl : Schrodinger n K), u⁆ =
      (∑ j : Fin n, xCoeff j u • (xEl j : Schrodinger n K)) -
        (∑ j : Fin n, yCoeff j u • (yEl j : Schrodinger n K)) := by
  rw [lie_of_mem_one hEl hu]
  simp only [lie_hEl_xEl, lie_hEl_yEl, smul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]

private lemma lie_of_mem_one_eEl {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {u : Schrodinger n K} (hu : u ∈ schrodingerGrading n K 1) :
    ⁅u, (eEl : Schrodinger n K)⁆ = -(∑ j : Fin n, yCoeff j u • (xEl j : Schrodinger n K)) := by
  rw [lie_left_of_mem_one hu eEl]
  simp only [lie_xEl_eEl, smul_zero, Finset.sum_const_zero, zero_add, lie_yEl_eEl, smul_neg,
    Finset.sum_neg_distrib]

private lemma lie_of_mem_one_fEl {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {u : Schrodinger n K} (hu : u ∈ schrodingerGrading n K 1) :
    ⁅u, (fEl : Schrodinger n K)⁆ = -(∑ j : Fin n, xCoeff j u • (yEl j : Schrodinger n K)) := by
  rw [lie_left_of_mem_one hu fEl]
  simp only [lie_xEl_fEl, smul_neg, Finset.sum_neg_distrib, lie_yEl_fEl, smul_zero,
    Finset.sum_const_zero, add_zero]

private lemma lie_eEl_of_mem_one {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {u : Schrodinger n K} (hu : u ∈ schrodingerGrading n K 1) :
    ⁅(eEl : Schrodinger n K), u⁆ = ∑ j : Fin n, yCoeff j u • (xEl j : Schrodinger n K) := by
  rw [lie_of_mem_one eEl hu]
  simp only [lie_eEl_xEl, smul_zero, Finset.sum_const_zero, zero_add, lie_eEl_yEl]

private lemma lie_of_mem_zero {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (a : Schrodinger n K) {u : Schrodinger n K} (hu : u ∈ schrodingerGrading n K 0) :
    ⁅a, u⁆ = eCoeff u • ⁅a, eEl⁆ + fCoeff u • ⁅a, fEl⁆ + hCoeff u • ⁅a, hEl⁆ +
      zCoeff u • ⁅a, zEl⁆ +
      ∑ p : {p : Fin n × Fin n // p.1 < p.2},
        sCoeff p.1.1 p.1.2 u • ⁅a, (sEl p.1.1 p.1.2 : Schrodinger n K)⁆ := by
  conv_lhs => rw [eq_sum_even_of_mem_zero hu]
  simp only [lie_add, lie_sum, lie_smul]

private lemma lie_hEl_of_mem_zero {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {u : Schrodinger n K} (hu : u ∈ schrodingerGrading n K 0) :
    ⁅(hEl : Schrodinger n K), u⁆ =
      (2 * eCoeff u) • (eEl : Schrodinger n K) - (2 * fCoeff u) • (fEl : Schrodinger n K) := by
  rw [lie_of_mem_zero hEl hu]
  simp only [lie_hEl_eEl, lie_hEl_fEl, lie_self, smul_zero, add_zero, lie_zEl, lie_hEl_sEl,
    Finset.sum_const_zero, smul_neg, smul_smul, sub_eq_add_neg]
  rw [_root_.mul_comm (eCoeff u) 2, _root_.mul_comm (fCoeff u) 2]

private lemma lie_eEl_of_mem_zero {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {u : Schrodinger n K} (hu : u ∈ schrodingerGrading n K 0) :
    ⁅(eEl : Schrodinger n K), u⁆ =
      -(2 * hCoeff u) • (eEl : Schrodinger n K) + fCoeff u • (hEl : Schrodinger n K) := by
  rw [lie_of_mem_zero eEl hu]
  simp only [lie_self, smul_zero, zero_add, lie_eEl_fEl, lie_eEl_hEl, smul_neg, smul_smul,
    lie_zEl, lie_eEl_sEl, Finset.sum_const_zero, add_zero, neg_smul]
  rw [_root_.mul_comm (hCoeff u) 2]
  abel

private lemma mul_five_eq_zero {K : Type*} [Field K] [CharZero K] {a : K}
    (ha : (5 : K) * a = 0) : a = 0 :=
  (mul_eq_zero.mp ha).resolve_left (Nat.cast_ne_zero.mpr (by decide))

private lemma mul_two_eq_zero {K : Type*} [Field K] [CharZero K] {a : K}
    (ha : (2 : K) * a = 0) : a = 0 :=
  (mul_eq_zero.mp ha).resolve_left two_ne_zero

private lemma mul_four_eq_zero {K : Type*} [Field K] [CharZero K] {a : K}
    (ha : (4 : K) * a = 0) : a = 0 :=
  (mul_eq_zero.mp ha).resolve_left (Nat.cast_ne_zero.mpr (by decide))

end Helpers

/-! ### 2. Coordinate vanishing steps (`odd_halfDeriv_eq_zero`) -/

section Steps

private lemma odd_halfDeriv_sl2_eq_zero {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {φ₁ : Schrodinger n K →ₗ[K] Schrodinger n K}
    (hφ₁ : IsHomogeneousDeltaDerivation (schrodingerGrading n K) (2⁻¹) 1 φ₁) :
    φ₁ eEl = 0 ∧ φ₁ fEl = 0 ∧ φ₁ hEl = 0 := by
  have he1 : φ₁ eEl ∈ schrodingerGrading n K 1 :=
    mem_grading_one_of_zero hφ₁ eEl_mem_schrodingerGrading_zero
  have hf1 : φ₁ fEl ∈ schrodingerGrading n K 1 :=
    mem_grading_one_of_zero hφ₁ fEl_mem_schrodingerGrading_zero
  have hh1 : φ₁ hEl ∈ schrodingerGrading n K 1 :=
    mem_grading_one_of_zero hφ₁ hEl_mem_schrodingerGrading_zero
  have h_he := two_smul_map_lie hφ₁.isDeltaDerivation two_ne_zero hEl eEl
  rw [lie_hEl_eEl, map_smul, lie_of_mem_one_eEl hh1, lie_hEl_of_mem_one he1] at h_he
  have h_hf := two_smul_map_lie hφ₁.isDeltaDerivation two_ne_zero hEl fEl
  rw [lie_hEl_fEl, map_neg, map_smul, smul_neg, lie_of_mem_one_fEl hh1,
    lie_hEl_of_mem_one hf1] at h_hf
  have h_ef := two_smul_map_lie hφ₁.isDeltaDerivation two_ne_zero eEl fEl
  rw [lie_eEl_fEl, lie_of_mem_one_fEl he1, lie_eEl_of_mem_one hf1] at h_ef
  have hx_he : ∀ i : Fin n,
      (4 : K) * xCoeff i (φ₁ eEl) = -yCoeff i (φ₁ hEl) + xCoeff i (φ₁ eEl) := fun i ↦ by
    have hc := congrArg (xCoeff i) h_he
    simp only [map_smul, smul_eq_mul, map_add, map_neg, map_sub, xCoeff_sum_xEl, xCoeff_sum_yEl,
      sub_zero] at hc
    linear_combination hc
  have hy_he : ∀ i : Fin n, yCoeff i (φ₁ eEl) = 0 := fun i ↦ by
    have hc := congrArg (yCoeff i) h_he
    simp only [map_smul, smul_eq_mul, map_add, map_neg, map_sub, yCoeff_sum_xEl, yCoeff_sum_yEl,
      neg_zero, zero_sub, zero_add] at hc
    exact mul_five_eq_zero (by linear_combination hc)
  have hx_hf : ∀ i : Fin n, xCoeff i (φ₁ fEl) = 0 := fun i ↦ by
    have hc := congrArg (xCoeff i) h_hf
    simp only [map_neg, map_smul, smul_eq_mul, map_add, map_sub, xCoeff_sum_yEl, xCoeff_sum_xEl,
      neg_zero, sub_zero, zero_add] at hc
    exact mul_five_eq_zero (by linear_combination -hc)
  have hy_hf : ∀ i : Fin n,
      -(4 : K) * yCoeff i (φ₁ fEl) = -xCoeff i (φ₁ hEl) - yCoeff i (φ₁ fEl) := fun i ↦ by
    have hc := congrArg (yCoeff i) h_hf
    simp only [map_neg, map_smul, smul_eq_mul, map_add, map_sub, yCoeff_sum_yEl, yCoeff_sum_xEl,
      zero_sub] at hc
    linear_combination hc
  have hx_ef : ∀ i : Fin n, (2 : K) * xCoeff i (φ₁ hEl) = yCoeff i (φ₁ fEl) := fun i ↦ by
    have hc := congrArg (xCoeff i) h_ef
    simp only [map_smul, smul_eq_mul, map_add, map_neg, xCoeff_sum_yEl, xCoeff_sum_xEl,
      neg_zero, zero_add] at hc
    exact hc
  have hy_ef : ∀ i : Fin n, (2 : K) * yCoeff i (φ₁ hEl) = -xCoeff i (φ₁ eEl) := fun i ↦ by
    have hc := congrArg (yCoeff i) h_ef
    simp only [map_smul, smul_eq_mul, map_add, map_neg, yCoeff_sum_xEl, yCoeff_sum_yEl,
      add_zero] at hc
    exact hc
  have hx_h : ∀ i : Fin n, xCoeff i (φ₁ hEl) = 0 := fun i ↦
    mul_five_eq_zero (by linear_combination -hy_hf i + 3 * hx_ef i)
  have hy_f : ∀ i : Fin n, yCoeff i (φ₁ fEl) = 0 := fun i ↦ by
    rw [← hx_ef i, hx_h i, mul_zero]
  have hx_e : ∀ i : Fin n, xCoeff i (φ₁ eEl) = 0 := fun i ↦
    mul_five_eq_zero (by linear_combination 2 * hx_he i - hy_ef i)
  have hy_h : ∀ i : Fin n, yCoeff i (φ₁ hEl) = 0 := fun i ↦
    mul_two_eq_zero (by rw [hy_ef i, hx_e i, neg_zero])
  exact ⟨eq_zero_of_mem_one he1 hx_e hy_he, eq_zero_of_mem_one hf1 hx_hf hy_f,
    eq_zero_of_mem_one hh1 hx_h hy_h⟩

private lemma odd_halfDeriv_sEl_eq_zero {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {φ₁ : Schrodinger n K →ₗ[K] Schrodinger n K}
    (hφ₁ : IsHomogeneousDeltaDerivation (schrodingerGrading n K) (2⁻¹) 1 φ₁)
    (hh : φ₁ hEl = 0) (k l : Fin n) :
    φ₁ (sEl k l) = 0 := by
  have hs1 : φ₁ (sEl k l) ∈ schrodingerGrading n K 1 :=
    mem_grading_one_of_zero hφ₁ (sEl_mem_schrodingerGrading_zero k l)
  have h_hs := two_smul_map_lie hφ₁.isDeltaDerivation two_ne_zero hEl (sEl k l)
  rw [lie_hEl_sEl, map_zero, smul_zero, hh, zero_lie, zero_add, lie_hEl_of_mem_one hs1] at h_hs
  have hx : ∀ i : Fin n, xCoeff i (φ₁ (sEl k l)) = 0 := fun i ↦ by
    have hc := congrArg (xCoeff i) h_hs
    simp only [map_zero, map_sub, xCoeff_sum_xEl, xCoeff_sum_yEl, sub_zero] at hc
    exact hc.symm
  have hy : ∀ i : Fin n, yCoeff i (φ₁ (sEl k l)) = 0 := fun i ↦ by
    have hc := congrArg (yCoeff i) h_hs
    simp only [map_zero, map_sub, yCoeff_sum_xEl, yCoeff_sum_yEl, zero_sub, zero_eq_neg] at hc
    exact hc
  exact eq_zero_of_mem_one hs1 hx hy

private lemma odd_halfDeriv_xEl_yEl_eq_zero {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {φ₁ : Schrodinger n K →ₗ[K] Schrodinger n K}
    (hφ₁ : IsHomogeneousDeltaDerivation (schrodingerGrading n K) (2⁻¹) 1 φ₁)
    (he : φ₁ eEl = 0) (hh : φ₁ hEl = 0) (i : Fin n) :
    φ₁ (xEl i) = 0 ∧ φ₁ (yEl i) = 0 := by
  have hx0 : φ₁ (xEl i) ∈ schrodingerGrading n K 0 :=
    mem_grading_zero_of_one hφ₁ (xEl_mem_schrodingerGrading_one i)
  have hy0 : φ₁ (yEl i) ∈ schrodingerGrading n K 0 :=
    mem_grading_zero_of_one hφ₁ (yEl_mem_schrodingerGrading_one i)
  have h_hx := two_smul_map_lie hφ₁.isDeltaDerivation two_ne_zero hEl (xEl i)
  rw [lie_hEl_xEl, hh, zero_lie, zero_add, lie_hEl_of_mem_zero hx0] at h_hx
  have h_hy := two_smul_map_lie hφ₁.isDeltaDerivation two_ne_zero hEl (yEl i)
  rw [lie_hEl_yEl, map_neg, smul_neg, hh, zero_lie, zero_add, lie_hEl_of_mem_zero hy0] at h_hy
  have h_ey := two_smul_map_lie hφ₁.isDeltaDerivation two_ne_zero eEl (yEl i)
  rw [lie_eEl_yEl, he, zero_lie, zero_add, lie_eEl_of_mem_zero hy0] at h_ey
  have hfx : fCoeff (φ₁ (xEl i)) = 0 := by
    have hc := congrArg fCoeff h_hx
    simp only [map_smul, smul_eq_mul, map_sub, fCoeff_eEl, mul_zero, fCoeff_fEl, mul_one,
      zero_sub] at hc
    exact mul_four_eq_zero (by linear_combination hc)
  have hhx : hCoeff (φ₁ (xEl i)) = 0 := by
    have hc := congrArg hCoeff h_hx
    simp only [map_smul, smul_eq_mul, map_sub, hCoeff_eEl, hCoeff_fEl, mul_zero, sub_self] at hc
    exact mul_two_eq_zero hc
  have hzx : zCoeff (φ₁ (xEl i)) = 0 := by
    have hc := congrArg zCoeff h_hx
    simp only [map_smul, smul_eq_mul, map_sub, zCoeff_eEl, zCoeff_fEl, mul_zero, sub_self] at hc
    exact mul_two_eq_zero hc
  have hsx : ∀ p : {p : Fin n × Fin n // p.1 < p.2}, sCoeff p.1.1 p.1.2 (φ₁ (xEl i)) = 0 :=
    fun p ↦ by
      have hc := congrArg (sCoeff p.1.1 p.1.2) h_hx
      simp only [map_smul, smul_eq_mul, map_sub, sCoeff_eEl, sCoeff_fEl, mul_zero, sub_self] at hc
      exact mul_two_eq_zero hc
  have hey : eCoeff (φ₁ (yEl i)) = 0 := by
    have hc := congrArg eCoeff h_hy
    simp only [map_neg, map_smul, smul_eq_mul, map_sub, eCoeff_eEl, mul_one, eCoeff_fEl,
      mul_zero, sub_zero] at hc
    exact mul_four_eq_zero (by linear_combination -hc)
  have hhy : hCoeff (φ₁ (yEl i)) = 0 := by
    have hc := congrArg hCoeff h_hy
    simp only [map_neg, map_smul, smul_eq_mul, map_sub, hCoeff_eEl, hCoeff_fEl, mul_zero,
      sub_self, neg_eq_zero] at hc
    exact mul_two_eq_zero hc
  have hzy : zCoeff (φ₁ (yEl i)) = 0 := by
    have hc := congrArg zCoeff h_hy
    simp only [map_neg, map_smul, smul_eq_mul, map_sub, zCoeff_eEl, zCoeff_fEl, mul_zero,
      sub_self, neg_eq_zero] at hc
    exact mul_two_eq_zero hc
  have hsy : ∀ p : {p : Fin n × Fin n // p.1 < p.2}, sCoeff p.1.1 p.1.2 (φ₁ (yEl i)) = 0 :=
    fun p ↦ by
      have hc := congrArg (sCoeff p.1.1 p.1.2) h_hy
      simp only [map_neg, map_smul, smul_eq_mul, map_sub, sCoeff_eEl, sCoeff_fEl, mul_zero,
        sub_self, neg_eq_zero] at hc
      exact mul_two_eq_zero hc
  have hex : eCoeff (φ₁ (xEl i)) = 0 := by
    have hc := congrArg eCoeff h_ey
    simp only [map_smul, smul_eq_mul, map_add, eCoeff_eEl, mul_one, eCoeff_hEl, mul_zero,
      add_zero, hhy, neg_zero] at hc
    exact mul_two_eq_zero hc
  have hfy : fCoeff (φ₁ (yEl i)) = 0 := by
    have hc := congrArg hCoeff h_ey
    simp only [map_smul, smul_eq_mul, map_add, hCoeff_eEl, mul_zero, hCoeff_hEl, mul_one,
      zero_add, hhx] at hc
    exact hc.symm
  exact ⟨eq_zero_of_mem_zero hx0 hex hfx hhx hzx hsx, eq_zero_of_mem_zero hy0 hey hfy hhy hzy hsy⟩

private lemma odd_halfDeriv_zEl_eq_zero {n : ℕ} {K : Type*} [Field K]
    (hn : 1 ≤ n) {φ₁ : Schrodinger n K →ₗ[K] Schrodinger n K}
    (hφ₁ : IsHomogeneousDeltaDerivation (schrodingerGrading n K) (2⁻¹) 1 φ₁)
    (hx : φ₁ (xEl ⟨0, hn⟩) = 0) (hy : φ₁ (yEl ⟨0, hn⟩) = 0) :
    φ₁ zEl = 0 := by
  have h_xy := hφ₁.isDeltaDerivation.map_lie (xEl ⟨0, hn⟩) (yEl ⟨0, hn⟩)
  simp only [lie_xEl_yEl, ↓reduceIte, hx, hy, zero_lie, lie_zero, add_zero, smul_zero] at h_xy
  exact h_xy

end Steps

/-! ### 3. Main odd-degree vanishing theorems -/

section MainTheorems

/-- Characterization of degree-`1` homogeneous `δ`-derivations under `schrodingerGrading n R`:
`φ₁` has degree `1` iff it is a `δ`-derivation mapping `(S_n)_0` into `(S_n)_1` and `(S_n)_1`
into `(S_n)_0`. -/
theorem isHomogeneousDeltaDerivation_schrodingerGrading_one_iff
    {n : ℕ} {R : Type*} [CommRing R] {δ : R} {φ₁ : Schrodinger n R →ₗ[R] Schrodinger n R} :
    IsHomogeneousDeltaDerivation (schrodingerGrading n R) δ 1 φ₁ ↔
      IsDeltaDerivation δ φ₁ ∧
        (∀ ⦃u : Schrodinger n R⦄, u ∈ schrodingerGrading n R 0 →
          φ₁ u ∈ schrodingerGrading n R 1) ∧
        (∀ ⦃u : Schrodinger n R⦄, u ∈ schrodingerGrading n R 1 →
          φ₁ u ∈ schrodingerGrading n R 0) := by
  rw [isHomogeneousDeltaDerivation_iff]
  refine ⟨fun ⟨hδ, hmap⟩ ↦ ⟨hδ, fun _ hu ↦ mem_grading_one_of_zero ⟨hδ, hmap⟩ hu,
      fun _ hu ↦ mem_grading_zero_of_one ⟨hδ, hmap⟩ hu⟩,
    fun ⟨hδ, h01, h10⟩ ↦ ⟨hδ, fun h u hu ↦ ?_⟩⟩
  rcases zmod_two_eq_zero_or_one h with rfl | rfl
  · rw [add_zero]; exact h01 hu
  · rw [zmod_one_add_one]; exact h10 hu

/-- **Odd `1/2`-derivation vanishing on `Schrodinger n K` (`1 ≤ n`)**: over any field `K` of
characteristic zero, every degree-`1` homogeneous `2⁻¹`-derivation of `Schrodinger n K` with
respect to `schrodingerGrading n K` is identically zero. -/
theorem odd_halfDeriv_eq_zero {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (hn : 1 ≤ n) {φ₁ : Schrodinger n K →ₗ[K] Schrodinger n K}
    (hφ₁ : IsHomogeneousDeltaDerivation (schrodingerGrading n K) (2⁻¹) 1 φ₁) :
    φ₁ = 0 := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨he, hf, hh⟩ := odd_halfDeriv_sl2_eq_zero hφ₁
  have hs : ∀ k l : Fin n, φ₁ (sEl k l) = 0 := odd_halfDeriv_sEl_eq_zero hφ₁ hh
  have hxy : ∀ i : Fin n, φ₁ (xEl i) = 0 ∧ φ₁ (yEl i) = 0 :=
    odd_halfDeriv_xEl_yEl_eq_zero hφ₁ he hh
  have hz : φ₁ zEl = 0 :=
    odd_halfDeriv_zEl_eq_zero hn hφ₁ (hxy ⟨0, hn⟩).1 (hxy ⟨0, hn⟩).2
  refine (schrodingerBasis n K).ext fun idx ↦ ?_
  cases idx with
  | e => simp only [schrodingerBasis_e, he, LinearMap.zero_apply]
  | f => simp only [schrodingerBasis_f, hf, LinearMap.zero_apply]
  | h => simp only [schrodingerBasis_h, hh, LinearMap.zero_apply]
  | z => simp only [schrodingerBasis_z, hz, LinearMap.zero_apply]
  | x i => simp only [schrodingerBasis_x, (hxy i).1, LinearMap.zero_apply]
  | y i => simp only [schrodingerBasis_y, (hxy i).2, LinearMap.zero_apply]
  | s p => simp only [schrodingerBasis_s, hs p.1.1 p.1.2, LinearMap.zero_apply]

/-- Explicit `3 ≤ n` specialization of `odd_halfDeriv_eq_zero` over a field `K` of characteristic
zero. -/
theorem odd_halfDeriv_eq_zero_of_three_le {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (hn : 3 ≤ n) {φ₁ : Schrodinger n K →ₗ[K] Schrodinger n K}
    (hφ₁ : IsHomogeneousDeltaDerivation (schrodingerGrading n K) (2⁻¹) 1 φ₁) :
    φ₁ = 0 :=
  odd_halfDeriv_eq_zero (by omega) hφ₁

/-- Explicit `n = 1` specialization of `odd_halfDeriv_eq_zero`. -/
theorem odd_halfDeriv_eq_zero_one {K : Type*} [Field K] [CharZero K]
    {φ₁ : Schrodinger 1 K →ₗ[K] Schrodinger 1 K}
    (hφ₁ : IsHomogeneousDeltaDerivation (schrodingerGrading 1 K) (2⁻¹) 1 φ₁) :
    φ₁ = 0 :=
  odd_halfDeriv_eq_zero le_rfl hφ₁

/-- Explicit `n = 2` specialization of `odd_halfDeriv_eq_zero`. -/
theorem odd_halfDeriv_eq_zero_two {K : Type*} [Field K] [CharZero K]
    {φ₁ : Schrodinger 2 K →ₗ[K] Schrodinger 2 K}
    (hφ₁ : IsHomogeneousDeltaDerivation (schrodingerGrading 2 K) (2⁻¹) 1 φ₁) :
    φ₁ = 0 :=
  odd_halfDeriv_eq_zero (by decide) hφ₁

/-- Inclusion form of `odd_halfDeriv_eq_zero`: any `2⁻¹`-derivation `φ₁` of `Schrodinger n K`
(`1 ≤ n`, `CharZero K`) sending `(S_n)_0` into `(S_n)_1` and `(S_n)_1` into `(S_n)_0` is zero. -/
theorem odd_halfDeriv_eq_zero_of_maps {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (hn : 1 ≤ n) {φ₁ : Schrodinger n K →ₗ[K] Schrodinger n K}
    (hφ₁ : IsDeltaDerivation ((2 : K)⁻¹) φ₁)
    (h01 : ∀ ⦃u : Schrodinger n K⦄, u ∈ schrodingerGrading n K 0 →
      φ₁ u ∈ schrodingerGrading n K 1)
    (h10 : ∀ ⦃u : Schrodinger n K⦄, u ∈ schrodingerGrading n K 1 →
      φ₁ u ∈ schrodingerGrading n K 0) :
    φ₁ = 0 :=
  odd_halfDeriv_eq_zero hn
    (isHomogeneousDeltaDerivation_schrodingerGrading_one_iff.mpr ⟨hφ₁, h01, h10⟩)

/-- The submodule of degree-`1` homogeneous `2⁻¹`-derivations inside
`deltaDerivationSubmodule K (Schrodinger n K) 2⁻¹` is `⊥` for `1 ≤ n` over a characteristic-zero
field `K`. -/
theorem homogeneousDeltaDerivationSubmodule_one_eq_bot {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (hn : 1 ≤ n) :
    homogeneousDeltaDerivationSubmodule K (Schrodinger n K) (schrodingerGrading n K) (2⁻¹) 1 =
      ⊥ := by
  rw [eq_bot_iff]
  intro φ₁ hφ₁
  rw [Submodule.mem_bot]
  apply Subtype.ext
  exact odd_halfDeriv_eq_zero hn
    (mem_homogeneousDeltaDerivationSubmodule_iff_isHomogeneous.mp hφ₁)

/-- The submodule of degree-`1` homogeneous `2⁻¹`-derivations inside
`Module.End K (Schrodinger n K)` is `⊥` for `1 ≤ n` over a characteristic-zero field `K`. -/
theorem homogeneousDeltaDerivationEndSubmodule_one_eq_bot {n : ℕ} {K : Type*} [Field K]
    [CharZero K] (hn : 1 ≤ n) :
    homogeneousDeltaDerivationEndSubmodule K (Schrodinger n K) (schrodingerGrading n K) (2⁻¹) 1 =
      ⊥ := by
  rw [eq_bot_iff]
  intro φ₁ hφ₁
  rw [Submodule.mem_bot]
  exact odd_halfDeriv_eq_zero hn
    (mem_homogeneousDeltaDerivationEndSubmodule_iff.mp hφ₁)

end MainTheorems

end Papers.arxiv_2303_08180
