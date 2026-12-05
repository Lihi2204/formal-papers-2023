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
# Even $\frac{1}{2}$-Derivations of the Schrödinger Lie Algebra

This file classifies degree-`0` homogeneous $\frac{1}{2}$-derivations on the Schrödinger Lie
algebra `Papers.arxiv_2303_08180.Schrodinger n K` over a field `K` of characteristic zero:

1. **Degree-0 homogeneity characterization**
   (`isHomogeneousDeltaDerivation_schrodingerGrading_zero_iff`): equivalence between degree-`0`
   homogeneous `δ`-derivations under `schrodingerGrading n R` and `δ`-derivations preserving both
   `(S_n)_0` and `(S_n)_1`.
2. **Steps 1–4 for `1 ≤ n`** (`even_halfDeriv_sl2_heisenberg_eq`): any even
   `2⁻¹`-derivation acts on the `sl₂ ⋉ Heisenberg n K` subalgebra as scalar multiplication by
   `θ := 2⁻¹ * (xCoeff i₀ (φ₀ (xEl i₀)) + yCoeff i₀ (φ₀ (yEl i₀)))`.
3. **Step 5 for `2 ≤ n`** (`even_halfDeriv_sEl_of_two_le`): on the rotation generators
   `sEl k l` (`k < l`), `φ₀ (sEl k l) = θ • sEl k l + zCoeff (φ₀ (sEl k l)) • zEl`.
4. **Dimension specializations and triviality for `n ≥ 3`**:
   - `even_halfDeriv_fin_one`: for `n = 1`, `φ₀ = θ • LinearMap.id`.
   - `even_halfDeriv_fin_two`: for `n = 2`, `φ₀ = θ • LinearMap.id + β • reMap K`.
   - `even_halfDeriv_eq_smul_id_of_three_le` and `even_halfDeriv_eq_smul_id_of_three_le_of_maps`:
     for `3 ≤ n`, `φ₀ = θ • LinearMap.id`.

## Main declarations

* `Papers.arxiv_2303_08180.isHomogeneousDeltaDerivation_schrodingerGrading_zero_iff`
* `Papers.arxiv_2303_08180.even_halfDeriv_sl2_heisenberg_eq`
* `Papers.arxiv_2303_08180.even_halfDeriv_sEl_of_two_le`
* `Papers.arxiv_2303_08180.even_halfDeriv_fin_one`
* `Papers.arxiv_2303_08180.even_halfDeriv_fin_two`
* `Papers.arxiv_2303_08180.even_halfDeriv_eq_smul_id_of_three_le`
* `Papers.arxiv_2303_08180.even_halfDeriv_eq_smul_id_of_three_le_of_maps`

## Source correspondence

* Section 3 (`\label{12}`, `\eqref{ders2}`, `\eqref{dern=2}`,
  arXiv:2303.08180):
  - Steps 1–4 of `\label{12}` (`\eqref{zform}`, `\eqref{xiyiform2}`, `\eqref{eform2}`,
    `\eqref{fform2}`, `\eqref{hform2}`) —
    `Papers.arxiv_2303_08180.even_halfDeriv_sl2_heisenberg_eq`.
  - Step 5 up to `\eqref{sform1}` —
    `Papers.arxiv_2303_08180.even_halfDeriv_sEl_of_two_le`.
  - Specialization at `n = 1` — `Papers.arxiv_2303_08180.even_halfDeriv_fin_one`.
  - Even component of `\label{lmtang}` (`\eqref{dern=2}`) —
    `Papers.arxiv_2303_08180.even_halfDeriv_fin_two`.
  - `\label{12}` (`n ≥ 3`, `\eqref{sform2}`) —
    `Papers.arxiv_2303_08180.even_halfDeriv_eq_smul_id_of_three_le` and
    `Papers.arxiv_2303_08180.even_halfDeriv_eq_smul_id_of_three_le_of_maps`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_08180

open LieAlgebra LieAlgebra.Heisenberg

section Helpers

private lemma zmod_two_eq_zero_or_one (g : ZMod 2) : g = 0 ∨ g = 1 := by
  fin_cases g
  · left; rfl
  · right; rfl

private lemma map_mem_zero {n : ℕ} {R : Type*} [CommRing R] {δ : R}
    {φ₀ : Schrodinger n R →ₗ[R] Schrodinger n R}
    (hφ₀ : IsHomogeneousDeltaDerivation (schrodingerGrading n R) δ 0 φ₀)
    {u : Schrodinger n R} (hu : u ∈ schrodingerGrading n R 0) :
    φ₀ u ∈ schrodingerGrading n R 0 := by
  simpa only [zero_add] using hφ₀.map_mem hu

private lemma map_mem_one {n : ℕ} {R : Type*} [CommRing R] {δ : R}
    {φ₀ : Schrodinger n R →ₗ[R] Schrodinger n R}
    (hφ₀ : IsHomogeneousDeltaDerivation (schrodingerGrading n R) δ 0 φ₀)
    {v : Schrodinger n R} (hv : v ∈ schrodingerGrading n R 1) :
    φ₀ v ∈ schrodingerGrading n R 1 := by
  simpa only [zero_add] using hφ₀.map_mem hv

private lemma eq_sum_of_mem_zero {n : ℕ} {K : Type*} [Field K] [Invertible (2 : K)]
    {u : Schrodinger n K} (hu : u ∈ schrodingerGrading n K 0) :
    u = eCoeff u • eEl + fCoeff u • fEl + hCoeff u • hEl + zCoeff u • zEl +
      ∑ p : {p : Fin n × Fin n // p.1 < p.2},
        sCoeff p.1.1 p.1.2 u • sEl p.1.1 p.1.2 := by
  obtain ⟨hx, hy⟩ := mem_schrodingerGrading_zero_iff.mp hu
  have hsum := eq_sum_schrodinger u
  simp only [hx, hy, zero_smul, Finset.sum_const_zero, add_zero] at hsum
  exact hsum

private lemma eq_sum_of_mem_one {n : ℕ} {K : Type*} [Field K] [Invertible (2 : K)]
    {v : Schrodinger n K} (hv : v ∈ schrodingerGrading n K 1) :
    v = (∑ j : Fin n, xCoeff j v • xEl j) + (∑ j : Fin n, yCoeff j v • yEl j) := by
  obtain ⟨he, hf, hh, hz, hs⟩ := mem_schrodingerGrading_one_iff_coeff.mp hv
  have hsum := eq_sum_schrodinger v
  have hs0 : (∑ p : {p : Fin n × Fin n // p.1 < p.2},
      sCoeff p.1.1 p.1.2 v • (sEl p.1.1 p.1.2 : Schrodinger n K)) = 0 :=
    Finset.sum_eq_zero fun p _ => by simp [hs p]
  rw [he, hf, hh, hz, hs0] at hsum
  simp only [zero_smul, zero_add, add_zero] at hsum
  exact hsum

private lemma sum_sCoeff_ite_eq {n : ℕ} {K : Type*} [Field K] [Invertible (2 : K)]
    (u : Schrodinger n K) (j i : Fin n) :
    (∑ p : {p : Fin n × Fin n // p.1 < p.2}, sCoeff p.1.1 p.1.2 u *
      ((if p.1.2 = i ∧ j = p.1.1 then (1 : K) else 0) -
        (if p.1.1 = i ∧ j = p.1.2 then 1 else 0))) = sCoeff j i u := by
  rcases lt_trichotomy j i with hji | rfl | hij
  · let p₀ : {p : Fin n × Fin n // p.1 < p.2} := ⟨(j, i), hji⟩
    rw [Finset.sum_eq_single p₀]
    · simp [p₀, hji.ne]
    · intro p _ hp
      have h1 : ¬(p.1.2 = i ∧ j = p.1.1) := fun ⟨h2, h1⟩ =>
        hp (Subtype.ext (Prod.ext h1.symm h2))
      have h2 : ¬(p.1.1 = i ∧ j = p.1.2) := fun ⟨h1, h2⟩ =>
        lt_asymm hji (h1 ▸ h2 ▸ p.2)
      simp [h1, h2]
    · intro hp; exact absurd (Finset.mem_univ p₀) hp
  · rw [sCoeff_self_eq_zero]
    refine Finset.sum_eq_zero fun p _ => ?_
    have h1 : ¬(p.1.2 = j ∧ j = p.1.1) := fun ⟨h2, h1⟩ => p.2.ne (h1.symm.trans h2.symm)
    have h2 : ¬(p.1.1 = j ∧ j = p.1.2) := fun ⟨h1, h2⟩ => p.2.ne (h1.trans h2)
    simp [h1, h2]
  · let p₀ : {p : Fin n × Fin n // p.1 < p.2} := ⟨(i, j), hij⟩
    rw [Finset.sum_eq_single p₀]
    · simp only [p₀, hij.ne', and_self, ↓reduceIte, zero_sub, mul_neg, mul_one]
      rw [sCoeff_swap, neg_neg]
    · intro p _ hp
      have h1 : ¬(p.1.2 = i ∧ j = p.1.1) := fun ⟨h2, h1⟩ =>
        lt_asymm hij (h1 ▸ h2 ▸ p.2)
      have h2 : ¬(p.1.1 = i ∧ j = p.1.2) := fun ⟨h1, h2⟩ =>
        hp (Subtype.ext (Prod.ext h1 h2.symm))
      simp [h1, h2]
    · intro hp; exact absurd (Finset.mem_univ p₀) hp

private lemma xCoeff_ite_xEl {n : ℕ} {K : Type*} [Field K]
    (p : Prop) [Decidable p] (j a : Fin n) :
    xCoeff j (if p then (xEl a : Schrodinger n K) else 0) =
      if p ∧ j = a then 1 else 0 := by
  rw [apply_ite (xCoeff j), map_zero, xCoeff_xEl]
  by_cases hp : p <;> by_cases hja : j = a <;> simp [hp, hja]

private lemma yCoeff_ite_yEl {n : ℕ} {K : Type*} [Field K]
    (p : Prop) [Decidable p] (j a : Fin n) :
    yCoeff j (if p then (yEl a : Schrodinger n K) else 0) =
      if p ∧ j = a then 1 else 0 := by
  rw [apply_ite (yCoeff j), map_zero, yCoeff_yEl]
  by_cases hp : p <;> by_cases hja : j = a <;> simp [hp, hja]

private lemma yCoeff_ite_xEl {n : ℕ} {K : Type*} [Field K]
    (p : Prop) [Decidable p] (j a : Fin n) :
    yCoeff j (if p then (xEl a : Schrodinger n K) else 0) = 0 := by
  rw [apply_ite (yCoeff j), map_zero, yCoeff_xEl, ite_self]

private lemma xCoeff_ite_yEl {n : ℕ} {K : Type*} [Field K]
    (p : Prop) [Decidable p] (j a : Fin n) :
    xCoeff j (if p then (yEl a : Schrodinger n K) else 0) = 0 := by
  rw [apply_ite (xCoeff j), map_zero, xCoeff_yEl, ite_self]

private lemma xCoeff_lie_of_mem_zero_xEl {n : ℕ} {K : Type*} [Field K] [Invertible (2 : K)]
    {u : Schrodinger n K} (hu : u ∈ schrodingerGrading n K 0) (j i : Fin n) :
    xCoeff j ⁅u, xEl i⁆ = (if j = i then hCoeff u else 0) + sCoeff j i u := by
  conv_lhs => rw [eq_sum_of_mem_zero hu]
  simp only [add_lie, smul_lie, sum_lie, lie_eEl_xEl, lie_fEl_xEl, lie_hEl_xEl, zEl_lie,
    lie_sEl_xEl, smul_zero, add_zero, zero_add, map_add, map_smul, map_sum, map_sub,
    xCoeff_yEl, xCoeff_xEl, xCoeff_ite_xEl, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [sum_sCoeff_ite_eq]

private lemma yCoeff_lie_of_mem_zero_xEl {n : ℕ} {K : Type*} [Field K] [Invertible (2 : K)]
    {u : Schrodinger n K} (hu : u ∈ schrodingerGrading n K 0) (j i : Fin n) :
    yCoeff j ⁅u, xEl i⁆ = if j = i then fCoeff u else 0 := by
  conv_lhs => rw [eq_sum_of_mem_zero hu]
  simp only [add_lie, smul_lie, sum_lie, lie_eEl_xEl, lie_fEl_xEl, lie_hEl_xEl, zEl_lie,
    lie_sEl_xEl, smul_zero, add_zero, zero_add, map_add, map_smul, map_sum, map_sub,
    yCoeff_yEl, yCoeff_xEl, yCoeff_ite_xEl, smul_eq_mul, mul_ite, mul_one, mul_zero,
    sub_self, Finset.sum_const_zero]

private lemma xCoeff_lie_of_mem_zero_yEl {n : ℕ} {K : Type*} [Field K] [Invertible (2 : K)]
    {u : Schrodinger n K} (hu : u ∈ schrodingerGrading n K 0) (j i : Fin n) :
    xCoeff j ⁅u, yEl i⁆ = if j = i then eCoeff u else 0 := by
  conv_lhs => rw [eq_sum_of_mem_zero hu]
  simp only [add_lie, smul_lie, sum_lie, lie_eEl_yEl, lie_fEl_yEl, lie_hEl_yEl, zEl_lie,
    lie_sEl_yEl, smul_zero, smul_neg, add_zero, map_add, map_neg, map_smul, map_sum,
    map_sub, xCoeff_xEl, xCoeff_yEl, xCoeff_ite_yEl, smul_eq_mul, mul_ite, mul_one, mul_zero,
    neg_zero, sub_self, Finset.sum_const_zero]

private lemma yCoeff_lie_of_mem_zero_yEl {n : ℕ} {K : Type*} [Field K] [Invertible (2 : K)]
    {u : Schrodinger n K} (hu : u ∈ schrodingerGrading n K 0) (j i : Fin n) :
    yCoeff j ⁅u, yEl i⁆ = (if j = i then -hCoeff u else 0) + sCoeff j i u := by
  conv_lhs => rw [eq_sum_of_mem_zero hu]
  simp only [add_lie, smul_lie, sum_lie, lie_eEl_yEl, lie_fEl_yEl, lie_hEl_yEl, zEl_lie,
    lie_sEl_yEl, smul_zero, smul_neg, add_zero, zero_add, map_add, map_neg, map_smul, map_sum,
    map_sub, yCoeff_xEl, yCoeff_yEl, yCoeff_ite_yEl, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [sum_sCoeff_ite_eq]
  by_cases hji : j = i <;> simp [hji]

private lemma lie_of_mem_one_yEl {n : ℕ} {K : Type*} [Field K] [Invertible (2 : K)]
    {v : Schrodinger n K} (hv : v ∈ schrodingerGrading n K 1) (i : Fin n) :
    ⁅v, (yEl i : Schrodinger n K)⁆ = xCoeff i v • zEl := by
  conv_lhs => rw [eq_sum_of_mem_one hv]
  simp only [add_lie, sum_lie, smul_lie, lie_xEl_yEl, lie_yEl_yEl, smul_zero,
    Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma xEl_lie_of_mem_one {n : ℕ} {K : Type*} [Field K] [Invertible (2 : K)]
    {v : Schrodinger n K} (hv : v ∈ schrodingerGrading n K 1) (i : Fin n) :
    ⁅(xEl i : Schrodinger n K), v⁆ = yCoeff i v • zEl := by
  conv_lhs => rw [eq_sum_of_mem_one hv]
  simp only [lie_add, lie_sum, lie_smul, lie_xEl_xEl, lie_xEl_yEl, smul_zero,
    Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma xCoeff_eEl_lie_of_mem_one {n : ℕ} {K : Type*} [Field K] [Invertible (2 : K)]
    {v : Schrodinger n K} (hv : v ∈ schrodingerGrading n K 1) (j : Fin n) :
    xCoeff j ⁅(eEl : Schrodinger n K), v⁆ = yCoeff j v := by
  conv_lhs => rw [eq_sum_of_mem_one hv]
  simp only [lie_add, lie_sum, lie_smul, lie_eEl_xEl, lie_eEl_yEl, smul_zero,
    Finset.sum_const_zero, zero_add, map_sum, map_smul, xCoeff_xEl, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [Ne.symm hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma yCoeff_eEl_lie_of_mem_one {n : ℕ} {K : Type*} [Field K] [Invertible (2 : K)]
    {v : Schrodinger n K} (hv : v ∈ schrodingerGrading n K 1) (j : Fin n) :
    yCoeff j ⁅(eEl : Schrodinger n K), v⁆ = 0 := by
  conv_lhs => rw [eq_sum_of_mem_one hv]
  simp only [lie_add, lie_sum, lie_smul, lie_eEl_xEl, lie_eEl_yEl, smul_zero,
    Finset.sum_const_zero, zero_add, map_sum, map_smul, yCoeff_xEl, smul_eq_mul, mul_zero]

private lemma xCoeff_fEl_lie_of_mem_one {n : ℕ} {K : Type*} [Field K] [Invertible (2 : K)]
    {v : Schrodinger n K} (hv : v ∈ schrodingerGrading n K 1) (j : Fin n) :
    xCoeff j ⁅(fEl : Schrodinger n K), v⁆ = 0 := by
  conv_lhs => rw [eq_sum_of_mem_one hv]
  simp only [lie_add, lie_sum, lie_smul, lie_fEl_xEl, lie_fEl_yEl, smul_zero,
    Finset.sum_const_zero, add_zero, map_sum, map_smul, xCoeff_yEl, smul_eq_mul, mul_zero]

private lemma yCoeff_fEl_lie_of_mem_one {n : ℕ} {K : Type*} [Field K] [Invertible (2 : K)]
    {v : Schrodinger n K} (hv : v ∈ schrodingerGrading n K 1) (j : Fin n) :
    yCoeff j ⁅(fEl : Schrodinger n K), v⁆ = xCoeff j v := by
  conv_lhs => rw [eq_sum_of_mem_one hv]
  simp only [lie_add, lie_sum, lie_smul, lie_fEl_xEl, lie_fEl_yEl, smul_zero,
    Finset.sum_const_zero, add_zero, map_sum, map_smul, yCoeff_yEl, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [Ne.symm hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma eq_zero_of_inv_two_pair {K : Type*} [Field K] [CharZero K] {a b : K}
    (h1 : a = (2 : K)⁻¹ * b) (h2 : (2 : K)⁻¹ * (b + a) = 0) : a = 0 ∧ b = 0 := by
  have h20 : (2 : K) ≠ 0 := two_ne_zero
  have h30 : (3 : K) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  have hb : b = 2 * a := by
    calc b = (2 : K) * ((2 : K)⁻¹ * b) := by
          rw [← mul_assoc, mul_inv_cancel₀ h20, one_mul]
      _ = 2 * a := by rw [← h1]
  have hba : b + a = 0 := by
    have hmul := congrArg ((2 : K) * ·) h2
    rwa [← mul_assoc, mul_inv_cancel₀ h20, one_mul, mul_zero] at hmul
  have h3a : (3 : K) * a = 0 := by linear_combination hba - hb
  have ha0 : a = 0 := (mul_eq_zero.mp h3a).resolve_left h30
  exact ⟨ha0, by rw [hb, ha0, mul_zero]⟩

private lemma eq_zero_of_inv_two_neg_pair {K : Type*} [Field K] [CharZero K] {a b : K}
    (h1 : a = (2 : K)⁻¹ * (-b)) (h2 : (2 : K)⁻¹ * (b + a) = 0) : a = 0 ∧ b = 0 := by
  have h20 : (2 : K) ≠ 0 := two_ne_zero
  have hb : b = -2 * a := by
    have hmul := congrArg ((2 : K) * ·) h1
    rw [← mul_assoc, mul_inv_cancel₀ h20, one_mul] at hmul
    linear_combination hmul
  have hba : b + a = 0 := by
    have hmul := congrArg ((2 : K) * ·) h2
    rwa [← mul_assoc, mul_inv_cancel₀ h20, one_mul, mul_zero] at hmul
  have ha0 : a = 0 := by linear_combination -(hba - hb)
  exact ⟨ha0, by rw [hb, ha0, mul_zero]⟩

private lemma even_halfDeriv_step1 {n : ℕ} (hn : 1 ≤ n) {K : Type*} [Field K] [Invertible (2 : K)]
    {φ₀ : Schrodinger n K →ₗ[K] Schrodinger n K}
    (hφ₀ : IsHomogeneousDeltaDerivation (schrodingerGrading n K) (2⁻¹) 0 φ₀) :
    let i₀ : Fin n := ⟨0, hn⟩
    let θ : K := (2 : K)⁻¹ * (xCoeff i₀ (φ₀ (xEl i₀)) + yCoeff i₀ (φ₀ (yEl i₀)))
    φ₀ zEl = θ • zEl ∧ ∀ i : Fin n, xCoeff i (φ₀ (xEl i)) + yCoeff i (φ₀ (yEl i)) = 2 * θ := by
  have h2inv : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ (two_ne_zero' K)
  let i₀ : Fin n := ⟨0, hn⟩
  let θ : K := (2 : K)⁻¹ * (xCoeff i₀ (φ₀ (xEl i₀)) + yCoeff i₀ (φ₀ (yEl i₀)))
  have hz_step1 : ∀ i : Fin n,
      φ₀ zEl = ((2 : K)⁻¹ * (xCoeff i (φ₀ (xEl i)) + yCoeff i (φ₀ (yEl i)))) • zEl := by
    intro i
    have hxmem := map_mem_one hφ₀ (xEl_mem_schrodingerGrading_one i)
    have hymem := map_mem_one hφ₀ (yEl_mem_schrodingerGrading_one i)
    have hbr : (zEl : Schrodinger n K) = ⁅(xEl i : Schrodinger n K), yEl i⁆ := by
      rw [lie_xEl_yEl]; simp
    conv_lhs => rw [hbr]
    rw [hφ₀.1.map_lie (xEl i) (yEl i), lie_of_mem_one_yEl hxmem i,
      xEl_lie_of_mem_one hymem i, ← add_smul, smul_smul]
  refine ⟨hz_step1 i₀, fun i => ?_⟩
  have hz1 := congrArg zCoeff (hz_step1 i)
  have hz0 := congrArg zCoeff (hz_step1 i₀)
  simp only [map_smul, zCoeff_zEl, smul_eq_mul, mul_one] at hz1 hz0
  have heq : (2 : K)⁻¹ * (xCoeff i (φ₀ (xEl i)) + yCoeff i (φ₀ (yEl i))) = θ := hz1.symm.trans hz0
  have hmul := congrArg ((2 : K) * ·) heq
  rwa [← mul_assoc, h2inv, one_mul] at hmul

private lemma even_halfDeriv_step2_eEl {n : ℕ} (hn : 1 ≤ n) {K : Type*} [Field K] [CharZero K]
    [Invertible (2 : K)] {φ₀ : Schrodinger n K →ₗ[K] Schrodinger n K}
    (hφ₀ : IsHomogeneousDeltaDerivation (schrodingerGrading n K) (2⁻¹) 0 φ₀) :
    (∀ i k : Fin n, yCoeff k (φ₀ (xEl i)) = 0) ∧
      fCoeff (φ₀ eEl) = 0 ∧
      hCoeff (φ₀ eEl) = 0 ∧
      (∀ k i : Fin n, sCoeff k i (φ₀ eEl) = 0) ∧
      (∀ i j : Fin n, xCoeff j (φ₀ (xEl i)) =
        (2 : K)⁻¹ * ((if j = i then eCoeff (φ₀ eEl) else 0) + yCoeff j (φ₀ (yEl i)))) := by
  have h2inv : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero
  let i₀ : Fin n := ⟨0, hn⟩
  have hemem := map_mem_zero hφ₀ (eEl_mem_schrodingerGrading_zero (n := n) (R := K))
  have hey_x : ∀ i j : Fin n,
      xCoeff j (φ₀ (xEl i)) =
        (2 : K)⁻¹ * ((if j = i then eCoeff (φ₀ eEl) else 0) + yCoeff j (φ₀ (yEl i))) := by
    intro i j
    have hbr : (xEl i : Schrodinger n K) = ⁅eEl, yEl i⁆ := (lie_eEl_yEl i).symm
    have h1 := hφ₀.1.map_lie (eEl : Schrodinger n K) (yEl i)
    rw [← hbr] at h1
    have h := congrArg (xCoeff j) h1
    rw [map_smul, map_add, xCoeff_lie_of_mem_zero_yEl hemem j i,
      xCoeff_eEl_lie_of_mem_one (map_mem_one hφ₀ (yEl_mem_schrodingerGrading_one i)) j] at h
    exact h
  have hey_y : ∀ i k : Fin n,
      yCoeff k (φ₀ (xEl i)) =
        (2 : K)⁻¹ * ((if k = i then -hCoeff (φ₀ eEl) else 0) + sCoeff k i (φ₀ eEl)) := by
    intro i k
    have hbr : (xEl i : Schrodinger n K) = ⁅eEl, yEl i⁆ := (lie_eEl_yEl i).symm
    have h1 := hφ₀.1.map_lie (eEl : Schrodinger n K) (yEl i)
    rw [← hbr] at h1
    have h := congrArg (yCoeff k) h1
    rw [map_smul, map_add, yCoeff_lie_of_mem_zero_yEl hemem k i,
      yCoeff_eEl_lie_of_mem_one (map_mem_one hφ₀ (yEl_mem_schrodingerGrading_one i)) k,
      add_zero] at h
    exact h
  have hex_y : ∀ i k : Fin n,
      (0 : K) = (2 : K)⁻¹ * (if k = i then fCoeff (φ₀ eEl) else 0) := by
    intro i k
    have h := congrArg (yCoeff k) (hφ₀.1.map_lie (eEl : Schrodinger n K) (xEl i))
    rw [lie_eEl_xEl, map_zero, map_zero, map_smul, map_add, yCoeff_lie_of_mem_zero_xEl hemem k i,
      yCoeff_eEl_lie_of_mem_one (map_mem_one hφ₀ (xEl_mem_schrodingerGrading_one i)) k,
      add_zero] at h
    exact h
  have hex_x : ∀ i k : Fin n,
      (0 : K) =
        (2 : K)⁻¹ * ((if k = i then hCoeff (φ₀ eEl) else 0) + sCoeff k i (φ₀ eEl) +
          yCoeff k (φ₀ (xEl i))) := by
    intro i k
    have h := congrArg (xCoeff k) (hφ₀.1.map_lie (eEl : Schrodinger n K) (xEl i))
    rw [lie_eEl_xEl, map_zero, map_zero, map_smul, map_add, xCoeff_lie_of_mem_zero_xEl hemem k i,
      xCoeff_eEl_lie_of_mem_one (map_mem_one hφ₀ (xEl_mem_schrodingerGrading_one i)) k] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, hey_x⟩
  · intro i k
    by_cases hki : k = i
    · subst hki
      have h1 := hey_y k k
      have h2 := hex_x k k
      simp only [↓reduceIte, sCoeff_self_eq_zero, add_zero] at h1 h2
      exact (eq_zero_of_inv_two_neg_pair h1 h2.symm).1
    · have h1 := hey_y i k
      have h2 := hex_x i k
      simp only [hki, ↓reduceIte, zero_add] at h1 h2
      exact (eq_zero_of_inv_two_pair h1 h2.symm).1
  · have h := congrArg ((2 : K) * ·) (hex_y i₀ i₀).symm
    simpa [← mul_assoc, h2inv] using h
  · have h1 := hey_y i₀ i₀
    have h2 := hex_x i₀ i₀
    simp only [↓reduceIte, sCoeff_self_eq_zero, add_zero] at h1 h2
    exact (eq_zero_of_inv_two_neg_pair h1 h2.symm).2
  · intro k i
    by_cases hki : k = i
    · subst hki; exact sCoeff_self_eq_zero k (φ₀ eEl)
    · have h1 := hey_y i k
      have h2 := hex_x i k
      simp only [hki, ↓reduceIte, zero_add] at h1 h2
      exact (eq_zero_of_inv_two_pair h1 h2.symm).2

private lemma even_halfDeriv_step2_fEl {n : ℕ} (hn : 1 ≤ n) {K : Type*} [Field K] [CharZero K]
    [Invertible (2 : K)] {φ₀ : Schrodinger n K →ₗ[K] Schrodinger n K}
    (hφ₀ : IsHomogeneousDeltaDerivation (schrodingerGrading n K) (2⁻¹) 0 φ₀) :
    (∀ i j : Fin n, xCoeff j (φ₀ (yEl i)) = 0) ∧
      eCoeff (φ₀ fEl) = 0 ∧
      hCoeff (φ₀ fEl) = 0 ∧
      (∀ j i : Fin n, sCoeff j i (φ₀ fEl) = 0) ∧
      (∀ i j : Fin n, yCoeff j (φ₀ (yEl i)) =
        (2 : K)⁻¹ * ((if j = i then fCoeff (φ₀ fEl) else 0) + xCoeff j (φ₀ (xEl i)))) := by
  have h2inv : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero
  let i₀ : Fin n := ⟨0, hn⟩
  have hfmem := map_mem_zero hφ₀ (fEl_mem_schrodingerGrading_zero (n := n) (R := K))
  have hfx_y : ∀ i j : Fin n,
      yCoeff j (φ₀ (yEl i)) =
        (2 : K)⁻¹ * ((if j = i then fCoeff (φ₀ fEl) else 0) + xCoeff j (φ₀ (xEl i))) := by
    intro i j
    have hbr : (yEl i : Schrodinger n K) = ⁅fEl, xEl i⁆ := (lie_fEl_xEl i).symm
    have h1 := hφ₀.1.map_lie (fEl : Schrodinger n K) (xEl i)
    rw [← hbr] at h1
    have h := congrArg (yCoeff j) h1
    rw [map_smul, map_add, yCoeff_lie_of_mem_zero_xEl hfmem j i,
      yCoeff_fEl_lie_of_mem_one (map_mem_one hφ₀ (xEl_mem_schrodingerGrading_one i)) j] at h
    exact h
  have hfx_x : ∀ i j : Fin n,
      xCoeff j (φ₀ (yEl i)) =
        (2 : K)⁻¹ * ((if j = i then hCoeff (φ₀ fEl) else 0) + sCoeff j i (φ₀ fEl)) := by
    intro i j
    have hbr : (yEl i : Schrodinger n K) = ⁅fEl, xEl i⁆ := (lie_fEl_xEl i).symm
    have h1 := hφ₀.1.map_lie (fEl : Schrodinger n K) (xEl i)
    rw [← hbr] at h1
    have h := congrArg (xCoeff j) h1
    rw [map_smul, map_add, xCoeff_lie_of_mem_zero_xEl hfmem j i,
      xCoeff_fEl_lie_of_mem_one (map_mem_one hφ₀ (xEl_mem_schrodingerGrading_one i)) j,
      add_zero] at h
    exact h
  have hfy_x : ∀ i j : Fin n,
      (0 : K) = (2 : K)⁻¹ * (if j = i then eCoeff (φ₀ fEl) else 0) := by
    intro i j
    have h := congrArg (xCoeff j) (hφ₀.1.map_lie (fEl : Schrodinger n K) (yEl i))
    rw [lie_fEl_yEl, map_zero, map_zero, map_smul, map_add, xCoeff_lie_of_mem_zero_yEl hfmem j i,
      xCoeff_fEl_lie_of_mem_one (map_mem_one hφ₀ (yEl_mem_schrodingerGrading_one i)) j,
      add_zero] at h
    exact h
  have hfy_y : ∀ i j : Fin n,
      (0 : K) =
        (2 : K)⁻¹ * ((if j = i then -hCoeff (φ₀ fEl) else 0) + sCoeff j i (φ₀ fEl) +
          xCoeff j (φ₀ (yEl i))) := by
    intro i j
    have h := congrArg (yCoeff j) (hφ₀.1.map_lie (fEl : Schrodinger n K) (yEl i))
    rw [lie_fEl_yEl, map_zero, map_zero, map_smul, map_add, yCoeff_lie_of_mem_zero_yEl hfmem j i,
      yCoeff_fEl_lie_of_mem_one (map_mem_one hφ₀ (yEl_mem_schrodingerGrading_one i)) j] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, hfx_y⟩
  · intro i j
    by_cases hji : j = i
    · subst hji
      have h1 := hfx_x j j
      have h2 := hfy_y j j
      simp only [↓reduceIte, sCoeff_self_eq_zero, add_zero] at h1 h2
      have h1' : xCoeff j (φ₀ (yEl j)) = (2 : K)⁻¹ * (-(-hCoeff (φ₀ fEl))) := by simpa using h1
      exact (eq_zero_of_inv_two_neg_pair h1' h2.symm).1
    · have h1 := hfx_x i j
      have h2 := hfy_y i j
      simp only [hji, ↓reduceIte, zero_add] at h1 h2
      exact (eq_zero_of_inv_two_pair h1 h2.symm).1
  · have h := congrArg ((2 : K) * ·) (hfy_x i₀ i₀).symm
    simpa [← mul_assoc, h2inv] using h
  · have h1 := hfx_x i₀ i₀
    have h2 := hfy_y i₀ i₀
    simp only [↓reduceIte, sCoeff_self_eq_zero, add_zero] at h1 h2
    have h1' : xCoeff i₀ (φ₀ (yEl i₀)) = (2 : K)⁻¹ * (-(-hCoeff (φ₀ fEl))) := by simpa using h1
    exact neg_eq_zero.mp (eq_zero_of_inv_two_neg_pair h1' h2.symm).2
  · intro j i
    by_cases hji : j = i
    · subst hji; exact sCoeff_self_eq_zero j (φ₀ fEl)
    · have h1 := hfx_x i j
      have h2 := hfy_y i j
      simp only [hji, ↓reduceIte, zero_add] at h1 h2
      exact (eq_zero_of_inv_two_pair h1 h2.symm).2

private lemma even_halfDeriv_step2_diag {n : ℕ} (hn : 1 ≤ n) {K : Type*} [Field K] [CharZero K]
    [Invertible (2 : K)] {φ₀ : Schrodinger n K →ₗ[K] Schrodinger n K}
    (hφ₀ : IsHomogeneousDeltaDerivation (schrodingerGrading n K) (2⁻¹) 0 φ₀) :
    (∀ i : Fin n, φ₀ (xEl i) = xCoeff i (φ₀ (xEl i)) • xEl i) ∧
      (∀ i : Fin n, φ₀ (yEl i) = yCoeff i (φ₀ (yEl i)) • yEl i) := by
  have h20 : (2 : K) ≠ 0 := two_ne_zero
  have h30 : (3 : K) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  have h2inv : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ h20
  obtain ⟨hy_x_zero, _, _, _, hey_x⟩ := even_halfDeriv_step2_eEl hn hφ₀
  obtain ⟨hx_y_zero, _, _, _, hfx_y⟩ := even_halfDeriv_step2_fEl hn hφ₀
  have hx_off : ∀ i j : Fin n, j ≠ i → xCoeff j (φ₀ (xEl i)) = 0 := by
    intro i j hji
    have h1 := hey_x i j
    have h2 := hfx_y i j
    simp only [hji, ↓reduceIte, zero_add] at h1 h2
    rw [h2] at h1
    have hmul := congrArg ((4 : K) * ·) h1
    have h4 : (4 : K) * ((2 : K)⁻¹ * ((2 : K)⁻¹ * xCoeff j (φ₀ (xEl i)))) =
        xCoeff j (φ₀ (xEl i)) := by
      have h422 : (4 : K) = 2 * 2 := by norm_num
      rw [h422]
      calc (2 * 2 : K) * ((2 : K)⁻¹ * ((2 : K)⁻¹ * xCoeff j (φ₀ (xEl i))))
        _ = (2 * (2 : K)⁻¹) * ((2 * (2 : K)⁻¹) * xCoeff j (φ₀ (xEl i))) := by ring
        _ = xCoeff j (φ₀ (xEl i)) := by rw [h2inv, one_mul, one_mul]
    rw [h4] at hmul
    have h3x : (3 : K) * xCoeff j (φ₀ (xEl i)) = 0 := by linear_combination hmul
    exact (mul_eq_zero.mp h3x).resolve_left h30
  have hy_off : ∀ i j : Fin n, j ≠ i → yCoeff j (φ₀ (yEl i)) = 0 := by
    intro i j hji
    have h2 := hfx_y i j
    simp only [hji, ↓reduceIte, zero_add, hx_off i j hji, mul_zero] at h2
    exact h2
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have hmem := mem_schrodingerGrading_one_iff_coeff.mp
      (map_mem_one hφ₀ (xEl_mem_schrodingerGrading_one i))
    apply schrodinger_ext_coeff
    · simp [-SemiDirectSum.smul_eq_mk, hmem.1]
    · simp [-SemiDirectSum.smul_eq_mk, hmem.2.1]
    · simp [-SemiDirectSum.smul_eq_mk, hmem.2.2.1]
    · simp [-SemiDirectSum.smul_eq_mk, hmem.2.2.2.1]
    · intro j
      by_cases hji : j = i
      · subst hji; simp [-SemiDirectSum.smul_eq_mk]
      · simp [-SemiDirectSum.smul_eq_mk, hji, hx_off i j hji]
    · intro j; simp [-SemiDirectSum.smul_eq_mk, hy_x_zero i j]
    · intro p; simp [-SemiDirectSum.smul_eq_mk, hmem.2.2.2.2 p]
  · have hmem := mem_schrodingerGrading_one_iff_coeff.mp
      (map_mem_one hφ₀ (yEl_mem_schrodingerGrading_one i))
    apply schrodinger_ext_coeff
    · simp [-SemiDirectSum.smul_eq_mk, hmem.1]
    · simp [-SemiDirectSum.smul_eq_mk, hmem.2.1]
    · simp [-SemiDirectSum.smul_eq_mk, hmem.2.2.1]
    · simp [-SemiDirectSum.smul_eq_mk, hmem.2.2.2.1]
    · intro j; simp [-SemiDirectSum.smul_eq_mk, hx_y_zero i j]
    · intro j
      by_cases hji : j = i
      · subst hji; simp [-SemiDirectSum.smul_eq_mk]
      · simp [-SemiDirectSum.smul_eq_mk, hji, hy_off i j hji]
    · intro p; simp [-SemiDirectSum.smul_eq_mk, hmem.2.2.2.2 p]

private lemma even_halfDeriv_step3 {n : ℕ} (hn : 1 ≤ n) {K : Type*} [Field K] [CharZero K]
    [Invertible (2 : K)] {φ₀ : Schrodinger n K →ₗ[K] Schrodinger n K}
    (hφ₀ : IsHomogeneousDeltaDerivation (schrodingerGrading n K) (2⁻¹) 0 φ₀) :
    let i₀ : Fin n := ⟨0, hn⟩
    let θ : K := (2 : K)⁻¹ * (xCoeff i₀ (φ₀ (xEl i₀)) + yCoeff i₀ (φ₀ (yEl i₀)))
    (∀ i : Fin n, φ₀ (xEl i) = θ • xEl i) ∧
      (∀ i : Fin n, φ₀ (yEl i) = θ • yEl i) ∧
      φ₀ eEl = θ • eEl + zCoeff (φ₀ eEl) • zEl ∧
      φ₀ fEl = θ • fEl + zCoeff (φ₀ fEl) • zEl ∧
      φ₀ hEl = θ • hEl + zCoeff (φ₀ hEl) • zEl := by
  have h20 : (2 : K) ≠ 0 := two_ne_zero
  have h2inv : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ h20
  let i₀ : Fin n := ⟨0, hn⟩
  let θ : K := (2 : K)⁻¹ * (xCoeff i₀ (φ₀ (xEl i₀)) + yCoeff i₀ (φ₀ (yEl i₀)))
  obtain ⟨_, hdiag_sum⟩ := even_halfDeriv_step1 hn hφ₀
  obtain ⟨_, hf_e, hh_e, hs_e, hey_x⟩ := even_halfDeriv_step2_eEl hn hφ₀
  obtain ⟨_, he_f, hh_f, hs_f, hfx_y⟩ := even_halfDeriv_step2_fEl hn hφ₀
  obtain ⟨hx_form, hy_form⟩ := even_halfDeriv_step2_diag hn hφ₀
  have hemem := map_mem_zero hφ₀ (eEl_mem_schrodingerGrading_zero (n := n) (R := K))
  have hfmem := map_mem_zero hφ₀ (fEl_mem_schrodingerGrading_zero (n := n) (R := K))
  have hhmem := map_mem_zero hφ₀ (hEl_mem_schrodingerGrading_zero (n := n) (R := K))
  have hhx_x : ∀ i : Fin n,
      xCoeff i (φ₀ (xEl i)) = (2 : K)⁻¹ * (hCoeff (φ₀ hEl) + xCoeff i (φ₀ (xEl i))) := by
    intro i
    have hbr : (xEl i : Schrodinger n K) = ⁅hEl, xEl i⁆ := (lie_hEl_xEl i).symm
    have h1 := hφ₀.1.map_lie (hEl : Schrodinger n K) (xEl i)
    rw [← hbr] at h1
    conv_rhs at h1 => rw [hx_form i]
    have h := congrArg (xCoeff i) h1
    rw [map_smul, map_add, xCoeff_lie_of_mem_zero_xEl hhmem i i,
      lie_smul, lie_hEl_xEl, map_smul, xCoeff_xEl] at h
    simpa [sCoeff_self_eq_zero] using h
  have hhx_y : (0 : K) = (2 : K)⁻¹ * fCoeff (φ₀ hEl) := by
    have hbr : (xEl i₀ : Schrodinger n K) = ⁅hEl, xEl i₀⁆ := (lie_hEl_xEl i₀).symm
    have h1 := hφ₀.1.map_lie (hEl : Schrodinger n K) (xEl i₀)
    rw [← hbr, hx_form i₀] at h1
    have h := congrArg (yCoeff i₀) h1
    simp only [map_smul, map_add, yCoeff_lie_of_mem_zero_xEl hhmem i₀ i₀,
      lie_smul, lie_hEl_xEl, yCoeff_xEl, smul_zero, add_zero, ↓reduceIte] at h
    exact h
  have hhx_s : ∀ k i : Fin n, k ≠ i → (0 : K) = (2 : K)⁻¹ * sCoeff k i (φ₀ hEl) := by
    intro k i hki
    have hbr : (xEl i : Schrodinger n K) = ⁅hEl, xEl i⁆ := (lie_hEl_xEl i).symm
    have h1 := hφ₀.1.map_lie (hEl : Schrodinger n K) (xEl i)
    rw [← hbr, hx_form i] at h1
    have h := congrArg (xCoeff k) h1
    simp only [map_smul, map_add, xCoeff_lie_of_mem_zero_xEl hhmem k i,
      lie_smul, lie_hEl_xEl, xCoeff_xEl, hki, ↓reduceIte, zero_add, add_zero, smul_zero] at h
    exact h
  have hhy_y : ∀ i : Fin n,
      -yCoeff i (φ₀ (yEl i)) = (2 : K)⁻¹ * (-hCoeff (φ₀ hEl) - yCoeff i (φ₀ (yEl i))) := by
    intro i
    have hbr : (-yEl i : Schrodinger n K) = ⁅hEl, yEl i⁆ := (lie_hEl_yEl i).symm
    have h1 := hφ₀.1.map_lie (hEl : Schrodinger n K) (yEl i)
    rw [← hbr, map_neg] at h1
    conv_rhs at h1 => rw [hy_form i]
    have h := congrArg (yCoeff i) h1
    rw [map_neg, map_smul, map_add, yCoeff_lie_of_mem_zero_yEl hhmem i i, lie_smul, lie_hEl_yEl,
      smul_neg, map_neg, map_smul, yCoeff_yEl] at h
    simpa [sCoeff_self_eq_zero, sub_eq_add_neg] using h
  have hhy_x : (0 : K) = (2 : K)⁻¹ * eCoeff (φ₀ hEl) := by
    have hbr : (-yEl i₀ : Schrodinger n K) = ⁅hEl, yEl i₀⁆ := (lie_hEl_yEl i₀).symm
    have h1 := hφ₀.1.map_lie (hEl : Schrodinger n K) (yEl i₀)
    rw [← hbr, map_neg, hy_form i₀] at h1
    have h := congrArg (xCoeff i₀) h1
    simp only [map_neg, map_smul, map_add, xCoeff_lie_of_mem_zero_yEl hhmem i₀ i₀,
      lie_smul, lie_hEl_yEl, smul_neg, xCoeff_yEl, smul_zero, neg_zero, add_zero,
      ↓reduceIte] at h
    exact h
  have he_h : eCoeff (φ₀ hEl) = 0 := by
    have h := congrArg ((2 : K) * ·) hhy_x.symm
    simpa [← mul_assoc, h2inv] using h
  have hf_h : fCoeff (φ₀ hEl) = 0 := by
    have h := congrArg ((2 : K) * ·) hhx_y.symm
    simpa [← mul_assoc, h2inv] using h
  have hs_h : ∀ k i : Fin n, sCoeff k i (φ₀ hEl) = 0 := by
    intro k i
    by_cases hki : k = i
    · subst hki; exact sCoeff_self_eq_zero k (φ₀ hEl)
    · have h := congrArg ((2 : K) * ·) (hhx_s k i hki).symm
      simpa [← mul_assoc, h2inv] using h
  have hx_eq_hh : ∀ i : Fin n, xCoeff i (φ₀ (xEl i)) = hCoeff (φ₀ hEl) := by
    intro i
    have hmul := congrArg ((2 : K) * ·) (hhx_x i)
    rw [← mul_assoc, h2inv, one_mul] at hmul
    linear_combination hmul
  have hy_eq_hh : ∀ i : Fin n, yCoeff i (φ₀ (yEl i)) = hCoeff (φ₀ hEl) := by
    intro i
    have hmul := congrArg ((2 : K) * ·) (hhy_y i)
    rw [← mul_assoc, h2inv, one_mul] at hmul
    linear_combination -hmul
  have hh_eq_theta : hCoeff (φ₀ hEl) = θ := by
    have hmul : (2 : K) * hCoeff (φ₀ hEl) = (2 : K) * θ := by
      calc (2 : K) * hCoeff (φ₀ hEl)
        _ = hCoeff (φ₀ hEl) + hCoeff (φ₀ hEl) := two_mul _
        _ = xCoeff i₀ (φ₀ (xEl i₀)) + yCoeff i₀ (φ₀ (yEl i₀)) :=
            congrArg₂ (· + ·) (hx_eq_hh i₀).symm (hy_eq_hh i₀).symm
        _ = 2 * θ := hdiag_sum i₀
    exact mul_left_cancel₀ h20 hmul
  have he_e : eCoeff (φ₀ eEl) = θ := by
    have h := congrArg ((2 : K) * ·) (hey_x i₀ i₀)
    rw [← mul_assoc, h2inv, one_mul] at h
    simp only [↓reduceIte] at h
    rw [hx_eq_hh i₀, hy_eq_hh i₀, hh_eq_theta] at h
    linear_combination -h
  have hf_f : fCoeff (φ₀ fEl) = θ := by
    have h := congrArg ((2 : K) * ·) (hfx_y i₀ i₀)
    rw [← mul_assoc, h2inv, one_mul] at h
    simp only [↓reduceIte] at h
    rw [hx_eq_hh i₀, hy_eq_hh i₀, hh_eq_theta] at h
    linear_combination -h
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_, ?_⟩
  · rw [hx_form i, hx_eq_hh i, hh_eq_theta]
  · rw [hy_form i, hy_eq_hh i, hh_eq_theta]
  · apply schrodinger_ext_coeff
    · simp [-SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk, he_e]; rfl
    · simp [-SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk, hf_e]
    · simp [-SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk, hh_e]
    · simp [-SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk]
    · intro i
      simp [-SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk,
        (mem_schrodingerGrading_zero_iff.mp hemem).1 i]
    · intro i
      simp [-SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk,
        (mem_schrodingerGrading_zero_iff.mp hemem).2 i]
    · intro p
      simp [-SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk, hs_e p.1.1 p.1.2]
  · apply schrodinger_ext_coeff
    · simp [-SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk, he_f]
    · simp [-SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk, hf_f]; rfl
    · simp [-SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk, hh_f]
    · simp [-SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk]
    · intro i
      simp [-SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk,
        (mem_schrodingerGrading_zero_iff.mp hfmem).1 i]
    · intro i
      simp [-SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk,
        (mem_schrodingerGrading_zero_iff.mp hfmem).2 i]
    · intro p
      simp [-SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk, hs_f p.1.1 p.1.2]
  · apply schrodinger_ext_coeff
    · simp [-SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk, he_h]
    · simp [-SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk, hf_h]
    · simp [-SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk, hh_eq_theta]; rfl
    · simp [-SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk]
    · intro i
      simp [-SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk,
        (mem_schrodingerGrading_zero_iff.mp hhmem).1 i]
    · intro i
      simp [-SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk,
        (mem_schrodingerGrading_zero_iff.mp hhmem).2 i]
    · intro p
      simp [-SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk, hs_h p.1.1 p.1.2]

end Helpers

section EvenClassification

/-- Characterization of degree-`0` homogeneous `δ`-derivations under `schrodingerGrading n R`:
`φ₀` has degree `0` iff it is a `δ`-derivation mapping `(S_n)_0` into `(S_n)_0` and `(S_n)_1`
into `(S_n)_1`. -/
theorem isHomogeneousDeltaDerivation_schrodingerGrading_zero_iff
    {n : ℕ} {R : Type*} [CommRing R] {δ : R} {φ₀ : Schrodinger n R →ₗ[R] Schrodinger n R} :
    IsHomogeneousDeltaDerivation (schrodingerGrading n R) δ 0 φ₀ ↔
      IsDeltaDerivation δ φ₀ ∧
        (∀ u ∈ schrodingerGrading n R 0, φ₀ u ∈ schrodingerGrading n R 0) ∧
        (∀ u ∈ schrodingerGrading n R 1, φ₀ u ∈ schrodingerGrading n R 1) := by
  rw [isHomogeneousDeltaDerivation_iff]
  refine ⟨fun ⟨hδ, hmap⟩ ↦ ⟨hδ, fun _ hu ↦ map_mem_zero ⟨hδ, hmap⟩ hu,
      fun _ hu ↦ map_mem_one ⟨hδ, hmap⟩ hu⟩,
    fun ⟨hδ, h00, h11⟩ ↦ ⟨hδ, fun h u hu ↦ ?_⟩⟩
  rcases zmod_two_eq_zero_or_one h with rfl | rfl
  · rw [zero_add]; exact h00 u hu
  · rw [zero_add]; exact h11 u hu

/-- Steps 1–4 for degree-`0` homogeneous `2⁻¹`-derivations of `Schrodinger n K` (`1 ≤ n`):
for `i₀ = ⟨0, hn⟩` and `θ = 2⁻¹ * (xCoeff i₀ (φ₀ (xEl i₀)) + yCoeff i₀ (φ₀ (yEl i₀)))`, the map
`φ₀` acts as scalar multiplication by `θ` on `zEl`, every `xEl i`, every `yEl i`, `eEl`, `fEl`,
and `hEl`. -/
theorem even_halfDeriv_sl2_heisenberg_eq {n : ℕ} (hn : 1 ≤ n) {K : Type*} [Field K] [CharZero K]
    {φ₀ : Schrodinger n K →ₗ[K] Schrodinger n K}
    (hφ₀ : IsHomogeneousDeltaDerivation (schrodingerGrading n K) (2⁻¹) 0 φ₀) :
    let i₀ : Fin n := ⟨0, hn⟩
    let θ : K := (2 : K)⁻¹ * (xCoeff i₀ (φ₀ (xEl i₀)) + yCoeff i₀ (φ₀ (yEl i₀)))
    φ₀ zEl = θ • zEl ∧
      (∀ i : Fin n, φ₀ (xEl i) = θ • xEl i) ∧
      (∀ i : Fin n, φ₀ (yEl i) = θ • yEl i) ∧
      φ₀ eEl = θ • eEl ∧
      φ₀ fEl = θ • fEl ∧
      φ₀ hEl = θ • hEl := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have h20 : (2 : K) ≠ 0 := two_ne_zero
  let i₀ : Fin n := ⟨0, hn⟩
  let θ : K := (2 : K)⁻¹ * (xCoeff i₀ (φ₀ (xEl i₀)) + yCoeff i₀ (φ₀ (yEl i₀)))
  obtain ⟨hz, _⟩ := even_halfDeriv_step1 hn hφ₀
  obtain ⟨hx, hy, he_z, hf_z, hh_z⟩ := even_halfDeriv_step3 hn hφ₀
  have he : φ₀ eEl = θ • eEl := by
    have hbr := hφ₀.1.map_lie (hEl : Schrodinger n K) eEl
    rw [lie_hEl_eEl, map_smul] at hbr
    conv_rhs at hbr => rw [hh_z, he_z]
    simp only [add_lie, smul_lie, lie_add, lie_smul, zEl_lie, lie_zEl, smul_zero, add_zero,
      lie_hEl_eEl, ← add_smul, smul_smul] at hbr
    have hsmul : (2 : K) • φ₀ eEl = (2 : K) • (θ • eEl) := by
      rw [hbr, smul_smul]
      congr 1
      calc (2 : K)⁻¹ * (θ * 2 + θ * 2) = ((2 : K)⁻¹ * 2) * (θ + θ) := by ring
        _ = 1 * (θ + θ) := by rw [inv_mul_cancel₀ h20]
        _ = 2 * θ := by ring
    exact (smul_right_inj h20).mp hsmul
  have hf : φ₀ fEl = θ • fEl := by
    have hbr := hφ₀.1.map_lie (hEl : Schrodinger n K) fEl
    rw [lie_hEl_fEl, map_neg, map_smul] at hbr
    conv_rhs at hbr => rw [hh_z, hf_z]
    simp only [add_lie, smul_lie, lie_add, lie_smul, zEl_lie, lie_zEl, smul_zero, add_zero,
      lie_hEl_fEl, smul_neg, ← neg_add, smul_smul] at hbr
    have hneg : -((2 : K) • φ₀ fEl) = -((2 : K) • (θ • fEl)) := by
      rw [hbr, ← add_smul]
      congr 1
      rw [smul_smul, smul_smul]
      congr 1
      calc (2 : K)⁻¹ * (θ * 2 + θ * 2) = ((2 : K)⁻¹ * 2) * (θ + θ) := by ring
        _ = 1 * (θ + θ) := by rw [inv_mul_cancel₀ h20]
        _ = 2 * θ := by ring
    exact (smul_right_inj h20).mp (neg_inj.mp hneg)
  have hh : φ₀ hEl = θ • hEl := by
    have hbr := hφ₀.1.map_lie (eEl : Schrodinger n K) fEl
    rw [lie_eEl_fEl, he, hf, smul_lie, lie_smul, lie_eEl_fEl, ← add_smul, smul_smul] at hbr
    rw [hbr]
    congr 1
    calc (2 : K)⁻¹ * (θ + θ) = ((2 : K)⁻¹ * 2) * θ := by ring
      _ = 1 * θ := by rw [inv_mul_cancel₀ h20]
      _ = θ := one_mul θ
  exact ⟨hz, hx, hy, he, hf, hh⟩

private lemma exists_mem_pair_diff {n : ℕ} {a b k l : Fin n} (hab : a < b) (hkl : k < l)
    (hne : (a, b) ≠ (k, l)) :
    (a ≠ k ∧ a ≠ l) ∨ (b ≠ k ∧ b ≠ l) := by
  by_contra h
  simp only [not_or, not_and_or, not_not] at h
  rcases h with ⟨rfl | rfl, rfl | rfl⟩
  · exact hab.ne rfl
  · exact hne rfl
  · exact lt_asymm hab hkl
  · exact hab.ne rfl

/-- Step 5 for degree-`0` homogeneous `2⁻¹`-derivations of `Schrodinger n K` (`2 ≤ n`):
for any `k < l`, `φ₀ (sEl k l) = θ • sEl k l + zCoeff (φ₀ (sEl k l)) • zEl`. -/
theorem even_halfDeriv_sEl_of_two_le {n : ℕ} (hn : 2 ≤ n) {K : Type*} [Field K] [CharZero K]
    {φ₀ : Schrodinger n K →ₗ[K] Schrodinger n K}
    (hφ₀ : IsHomogeneousDeltaDerivation (schrodingerGrading n K) (2⁻¹) 0 φ₀)
    {k l : Fin n} (hkl : k < l) :
    let i₀ : Fin n := ⟨0, lt_of_lt_of_le Nat.zero_lt_two hn⟩
    let θ : K := (2 : K)⁻¹ * (xCoeff i₀ (φ₀ (xEl i₀)) + yCoeff i₀ (φ₀ (yEl i₀)))
    φ₀ (sEl k l) = θ • sEl k l + zCoeff (φ₀ (sEl k l)) • zEl := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have h20 : (2 : K) ≠ 0 := two_ne_zero
  have hn1 : 1 ≤ n := le_trans (by decide) hn
  obtain ⟨_, hx, hy, _, _, _⟩ := even_halfDeriv_sl2_heisenberg_eq hn1 hφ₀
  let i₀ : Fin n := ⟨0, lt_of_lt_of_le Nat.zero_lt_two hn⟩
  let θ : K := (2 : K)⁻¹ * (xCoeff i₀ (φ₀ (xEl i₀)) + yCoeff i₀ (φ₀ (yEl i₀)))
  have hsmem : φ₀ (sEl k l) ∈ schrodingerGrading n K 0 :=
    map_mem_zero hφ₀ (sEl_mem_schrodingerGrading_zero k l)
  have hbr_x : ⁅φ₀ (sEl k l), (xEl l : Schrodinger n K)⁆ = θ • xEl k := by
    have h1 := hφ₀.1.map_lie (sEl k l : Schrodinger n K) (xEl l)
    have hsxl : ⁅(sEl k l : Schrodinger n K), (xEl l : Schrodinger n K)⁆ = xEl k := by
      rw [lie_sEl_xEl]; simp [hkl.ne]
    rw [hsxl, hx k, hx l, lie_smul, hsxl] at h1
    have hmul := congrArg ((2 : K) • ·) h1
    rw [smul_smul, smul_smul, mul_inv_cancel₀ h20, one_smul, two_mul, add_smul] at hmul
    exact add_right_cancel hmul.symm
  have hbr_y : ⁅φ₀ (sEl k l), (yEl l : Schrodinger n K)⁆ = θ • yEl k := by
    have h1 := hφ₀.1.map_lie (sEl k l : Schrodinger n K) (yEl l)
    have hsyl : ⁅(sEl k l : Schrodinger n K), (yEl l : Schrodinger n K)⁆ = yEl k := by
      rw [lie_sEl_yEl]; simp [hkl.ne]
    rw [hsyl, hy k, hy l, lie_smul, hsyl] at h1
    have hmul := congrArg ((2 : K) • ·) h1
    rw [smul_smul, smul_smul, mul_inv_cancel₀ h20, one_smul, two_mul, add_smul] at hmul
    exact add_right_cancel hmul.symm
  have he_s : eCoeff (φ₀ (sEl k l)) = 0 := by
    have h := congrArg (xCoeff l) hbr_y
    rw [xCoeff_lie_of_mem_zero_yEl hsmem l l] at h
    simpa [-SemiDirectSum.smul_eq_mk] using h
  have hf_s : fCoeff (φ₀ (sEl k l)) = 0 := by
    have h := congrArg (yCoeff l) hbr_x
    rw [yCoeff_lie_of_mem_zero_xEl hsmem l l] at h
    simpa [-SemiDirectSum.smul_eq_mk] using h
  have hh_s : hCoeff (φ₀ (sEl k l)) = 0 := by
    have h := congrArg (xCoeff l) hbr_x
    rw [xCoeff_lie_of_mem_zero_xEl hsmem l l, sCoeff_self_eq_zero, add_zero] at h
    simpa [-SemiDirectSum.smul_eq_mk, hkl.ne'] using h
  have hs_self : sCoeff k l (φ₀ (sEl k l)) = θ := by
    have h := congrArg (xCoeff k) hbr_x
    rw [xCoeff_lie_of_mem_zero_xEl hsmem k l] at h
    simpa [-SemiDirectSum.smul_eq_mk, hkl.ne] using h
  have hs_off : ∀ a b : Fin n, a < b → (a, b) ≠ (k, l) → sCoeff a b (φ₀ (sEl k l)) = 0 := by
    intro a b hab hne
    have hzero_lie : ∀ i : Fin n, i ≠ k → i ≠ l →
        ⁅φ₀ (sEl k l), (xEl i : Schrodinger n K)⁆ = 0 := by
      intro i hik hil
      have hsxi : ⁅(sEl k l : Schrodinger n K), (xEl i : Schrodinger n K)⁆ = 0 := by
        rw [lie_sEl_xEl]; simp [hik.symm, hil.symm]
      have h1 := hφ₀.1.map_lie (sEl k l : Schrodinger n K) (xEl i)
      rw [hsxi, map_zero, hx i, lie_smul, hsxi, smul_zero, add_zero] at h1
      have hmul := congrArg ((2 : K) • ·) h1.symm
      simpa [smul_smul, mul_inv_cancel₀ h20] using hmul
    rcases exists_mem_pair_diff hab hkl hne with ⟨hak, hal⟩ | ⟨hbk, hbl⟩
    · have h := congrArg (xCoeff b) (hzero_lie a hak hal)
      rw [xCoeff_lie_of_mem_zero_xEl hsmem b a, map_zero] at h
      simp only [hab.ne', ↓reduceIte, zero_add] at h
      rw [sCoeff_swap] at h
      exact neg_eq_zero.mp h
    · have h := congrArg (xCoeff a) (hzero_lie b hbk hbl)
      rw [xCoeff_lie_of_mem_zero_xEl hsmem a b, map_zero] at h
      simpa [hab.ne] using h
  apply schrodinger_ext_coeff
  · simp [-SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk, he_s]
  · simp [-SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk, hf_s]
  · simp [-SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk, hh_s]
  · simp only [map_add, map_smul, zCoeff_sEl, zCoeff_zEl, smul_eq_mul, mul_zero, mul_one, zero_add]
  · intro i
    simp [-SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk,
      (mem_schrodingerGrading_zero_iff.mp hsmem).1 i]
  · intro i
    simp [-SemiDirectSum.add_eq_mk, -SemiDirectSum.smul_eq_mk,
      (mem_schrodingerGrading_zero_iff.mp hsmem).2 i]
  · intro p
    by_cases hp : (p.1.1, p.1.2) = (k, l)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      rw [hs_self]
      simp only [map_add, map_smul, sCoeff_zEl, smul_eq_mul, mul_zero, add_zero]
      rw [sCoeff_sEl_of_lt hkl hkl]
      simp only [and_self, ↓reduceIte, mul_one]
      rfl
    · have hp_ne : ¬(p.1.1 = k ∧ p.1.2 = l) := fun ⟨h1, h2⟩ => hp (Prod.ext h1 h2)
      rw [hs_off p.1.1 p.1.2 p.2 hp]
      simp only [map_add, map_smul, sCoeff_zEl, smul_eq_mul, mul_zero, add_zero]
      rw [sCoeff_sEl_of_lt p.2 hkl]
      simp only [hp_ne, ↓reduceIte, mul_zero]

/-- Every degree-`0` homogeneous `2⁻¹`-derivation on `Schrodinger 1 K` is a scalar multiple of the
identity. -/
theorem even_halfDeriv_fin_one {K : Type*} [Field K] [CharZero K]
    {φ₀ : Schrodinger 1 K →ₗ[K] Schrodinger 1 K}
    (hφ₀ : IsHomogeneousDeltaDerivation (schrodingerGrading 1 K) (2⁻¹) 0 φ₀) :
    ∃ θ : K, φ₀ = θ • LinearMap.id := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨hz, hx, hy, he, hf, hh⟩ := even_halfDeriv_sl2_heisenberg_eq le_rfl hφ₀
  let θ : K := (2 : K)⁻¹ * (xCoeff 0 (φ₀ (xEl 0)) + yCoeff 0 (φ₀ (yEl 0)))
  refine ⟨θ, (schrodingerBasis 1 K).ext fun idx => ?_⟩
  cases idx with
  | e => simpa using he
  | f => simpa using hf
  | h => simpa using hh
  | z => simpa using hz
  | x i => simpa using hx i
  | y i => simpa using hy i
  | s p => exact absurd p.2 (by rw [Subsingleton.elim p.1.1 p.1.2]; exact lt_irrefl _)

/-- Every degree-`0` homogeneous `2⁻¹`-derivation on `Schrodinger 2 K` is a linear combination
`θ • LinearMap.id + β • reMap K`. -/
theorem even_halfDeriv_fin_two {K : Type*} [Field K] [CharZero K]
    {φ₀ : Schrodinger 2 K →ₗ[K] Schrodinger 2 K}
    (hφ₀ : IsHomogeneousDeltaDerivation (schrodingerGrading 2 K) (2⁻¹) 0 φ₀) :
    ∃ θ β : K, φ₀ = θ • LinearMap.id + β • reMap K := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨hz, hx, hy, he, hf, hh⟩ := even_halfDeriv_sl2_heisenberg_eq (by decide : 1 ≤ 2) hφ₀
  have hs01 := even_halfDeriv_sEl_of_two_le le_rfl hφ₀ (show (0 : Fin 2) < 1 by decide)
  let θ : K := (2 : K)⁻¹ * (xCoeff 0 (φ₀ (xEl 0)) + yCoeff 0 (φ₀ (yEl 0)))
  refine ⟨θ, zCoeff (φ₀ (sEl 0 1)), (schrodingerBasis 2 K).ext fun idx => ?_⟩
  cases idx with
  | e => simpa using he
  | f => simpa using hf
  | h => simpa using hh
  | z => simpa using hz
  | x i => simpa using hx i
  | y i => simpa using hy i
  | s p =>
    have hp0 : p.1.1 = 0 := Fin.ext (by have h := p.2; change p.1.1.val < p.1.2.val at h; omega)
    have hp1 : p.1.2 = 1 := Fin.ext (by have h := p.2; change p.1.1.val < p.1.2.val at h; omega)
    simpa [hp0, hp1] using hs01

private lemma exists_third_index {n : ℕ} (hn : 3 ≤ n) (k l : Fin n) :
    ∃ i : Fin n, i ≠ k ∧ i ≠ l := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  by_cases h0 : i0 ≠ k ∧ i0 ≠ l
  · exact ⟨i0, h0⟩
  · by_cases h1 : i1 ≠ k ∧ i1 ≠ l
    · exact ⟨i1, h1⟩
    · refine ⟨i2, ?_, ?_⟩ <;> intro h <;> simp only [Fin.ext_iff, i2] at h <;>
        simp only [not_and_or, not_not, Fin.ext_iff, i0, i1] at h0 h1 <;> omega

/-- Every degree-`0` homogeneous `2⁻¹`-derivation on `Schrodinger n K` (`3 ≤ n`) is a scalar
multiple of the identity. -/
theorem even_halfDeriv_eq_smul_id_of_three_le {n : ℕ} (hn : 3 ≤ n) {K : Type*} [Field K]
    [CharZero K] {φ₀ : Schrodinger n K →ₗ[K] Schrodinger n K}
    (hφ₀ : IsHomogeneousDeltaDerivation (schrodingerGrading n K) (2⁻¹) 0 φ₀) :
    ∃ θ : K, φ₀ = θ • LinearMap.id := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have h20 : (2 : K) ≠ 0 := two_ne_zero
  have hn1 : 1 ≤ n := le_trans (by decide) hn
  have hn2 : 2 ≤ n := le_trans (by decide) hn
  obtain ⟨hz, hx, hy, he, hf, hh⟩ := even_halfDeriv_sl2_heisenberg_eq hn1 hφ₀
  let i₀ : Fin n := ⟨0, hn1⟩
  let θ : K := (2 : K)⁻¹ * (xCoeff i₀ (φ₀ (xEl i₀)) + yCoeff i₀ (φ₀ (yEl i₀)))
  have hs_all : ∀ u v : Fin n, φ₀ (sEl u v) = θ • sEl u v + zCoeff (φ₀ (sEl u v)) • zEl := by
    intro u v
    rcases lt_trichotomy u v with huv | rfl | hvu
    · exact even_halfDeriv_sEl_of_two_le hn2 hφ₀ huv
    · rw [sEl_self, map_zero, smul_zero, map_zero, zero_smul, add_zero]
    · have hneg : φ₀ (sEl u v) = -φ₀ (sEl v u) := by rw [sEl_swap v u, map_neg]
      have hzneg : zCoeff (φ₀ (sEl u v)) = -zCoeff (φ₀ (sEl v u)) := by rw [hneg, map_neg]
      conv_lhs => rw [hneg, even_halfDeriv_sEl_of_two_le hn2 hφ₀ hvu]
      rw [neg_add, ← smul_neg, ← sEl_swap v u, ← neg_smul, ← hzneg]
  have hs_eq : ∀ {k l : Fin n}, k < l → φ₀ (sEl k l) = θ • sEl k l := by
    intro k l hkl
    obtain ⟨i, hik, hil⟩ := exists_third_index hn k l
    have hbr : (sEl k l : Schrodinger n K) =
        ⁅(sEl k i : Schrodinger n K), (sEl i l : Schrodinger n K)⁆ := by
      rw [lie_sEl_sEl]
      simp [hkl.ne, hil.symm, hik]
    have h1 := hφ₀.1.map_lie (sEl k i) (sEl i l)
    rw [← hbr, hs_all k i, hs_all i l] at h1
    simp only [add_lie, smul_lie, lie_add, lie_smul, zEl_lie, lie_zEl, smul_zero, add_zero,
      ← hbr, ← add_smul, smul_smul] at h1
    rw [h1]
    congr 1
    calc (2 : K)⁻¹ * (θ + θ) = ((2 : K)⁻¹ * 2) * θ := by ring
      _ = 1 * θ := by rw [inv_mul_cancel₀ h20]
      _ = θ := one_mul θ
  refine ⟨θ, (schrodingerBasis n K).ext fun idx => ?_⟩
  cases idx with
  | e => simpa using he
  | f => simpa using hf
  | h => simpa using hh
  | z => simpa using hz
  | x i => simpa using hx i
  | y i => simpa using hy i
  | s p => simpa using hs_eq p.2

/-- Inclusion form of `even_halfDeriv_eq_smul_id_of_three_le` (`Lemma \ref{12}`): any
`2⁻¹`-derivation `φ₀` of `Schrodinger n K` (`3 ≤ n`, `CharZero K`) sending `(S_n)_0` into
`(S_n)_0` and `(S_n)_1` into `(S_n)_1` is a scalar multiple of `LinearMap.id`. -/
theorem even_halfDeriv_eq_smul_id_of_three_le_of_maps {n : ℕ} (hn : 3 ≤ n) {K : Type*} [Field K]
    [CharZero K] {φ₀ : Schrodinger n K →ₗ[K] Schrodinger n K}
    (hφ₀ : IsDeltaDerivation ((2 : K)⁻¹) φ₀)
    (h00 : ∀ u ∈ schrodingerGrading n K 0, φ₀ u ∈ schrodingerGrading n K 0)
    (h11 : ∀ u ∈ schrodingerGrading n K 1, φ₀ u ∈ schrodingerGrading n K 1) :
    ∃ θ : K, φ₀ = θ • LinearMap.id :=
  even_halfDeriv_eq_smul_id_of_three_le hn
    (isHomogeneousDeltaDerivation_schrodingerGrading_zero_iff.mpr ⟨hφ₀, h00, h11⟩)

end EvenClassification

end Papers.arxiv_2303_08180
