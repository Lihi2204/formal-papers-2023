module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Bryn Davies,
   Erik Orvehed Hiltunen, Ping Liu, "Stability of the non-Hermitian skin effect",
   arXiv:2308.06124 (v1), https://arxiv.org/abs/2308.06124. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06124.Defs

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Unperturbed Spectrum and Diagonal Similarity of Corner-Perturbed Tridiagonal Matrices

This module establishes the explicit eigenvalues, eigenvectors, characteristic polynomial
factorization, and diagonal similarity of the non-Hermitian tridiagonal matrices `T_N^{(η, β)}`,
`T_N^{(a, b)}`, `T_N^{(0, 0)}`, and `\widehat{T}_N^{(a, b)}` from Sections 2 and 3 of Ammari,
Barandun, Davies, Hiltunen, and Liu (`arXiv:2308.06124v1`).

## Main declarations

- `Papers.arxiv_2308_06124.cornerPerturbedToeplitz_mulVec_ones`,
  `Papers.arxiv_2308_06124.cornerPerturbedToeplitz_mulVec_unperturbedEigvec_of_pos`,
  `Papers.arxiv_2308_06124.cornerPerturbedToeplitz_mulVec_unperturbedEigvec_of_neg`,
  `Papers.arxiv_2308_06124.cornerPerturbedToeplitz_mulVec_unperturbedEigvec`: explicit
  eigenvalue-eigenvector equations for `T_N^{(η, β)}`.
- `Papers.arxiv_2308_06124.signedUnperturbedEig_injective`,
  `Papers.arxiv_2308_06124.unperturbedEig_injective`,
  `Papers.arxiv_2308_06124.charpoly_cornerPerturbedToeplitz_gauge_eq_signed`,
  `Papers.arxiv_2308_06124.charpoly_cornerPerturbedToeplitz_gauge_eq`: distinctness of all `N`
  unperturbed eigenvalues and full factorization of `(T_N^{(η, β)}).charpoly`.
- `Papers.arxiv_2308_06124.cornerPerturbedToeplitz_eigenpair_iff`,
  `Papers.arxiv_2308_06124.cornerPerturbedToeplitz_eigenpair_iff_of_pos`: both directions of
  Lemma 3.2.
- `Papers.arxiv_2308_06124.charpoly_tridiagToeplitz_zero_corners`: characteristic polynomial of
  the pure tridiagonal Toeplitz matrix `T_N^{(0, 0)}`
  (Remark 3.6, `stabilityofskineffect2.tex:532-537`).

## Source correspondence

- `\label{lem:eigenvalues0}` (Lemma 3.2): `cornerPerturbedToeplitz_mulVec_ones`,
  `cornerPerturbedToeplitz_mulVec_unperturbedEigvec`, `cornerPerturbedToeplitz_eigenpair_iff`,
  `cornerPerturbedToeplitz_eigenpair_iff_of_pos`.
- Remark 3.6 on `T_N^{(0, 0)}`: `charpoly_tridiagToeplitz_zero_corners`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2308_06124

/-! ### 1. Explicit Eigenvalues and Eigenvectors of `T_N^{(η, β)}` (Lemma 3.2) -/

section UnperturbedEigenvectors

private lemma cornerPerturbedToeplitz_mulVec_zero {N : ℕ} (hN : 2 ≤ N)
    {η α β a b : ℝ} {v : Fin N → ℝ} (i : Fin N) (hi0 : i.1 = 0) :
    (cornerPerturbedToeplitz N η α β a b *ᵥ v) i =
      (α + a) * v ⟨0, by omega⟩ + β * v ⟨1, by omega⟩ := by
  obtain ⟨ival, hival⟩ := i
  dsimp only at hi0
  subst hi0
  have hiN : (0 : ℕ) + 1 ≠ N := by omega
  let i1 : Fin N := ⟨1, by omega⟩
  simp only [Matrix.mulVec, dotProduct, cornerPerturbedToeplitz_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hival⟩ : Fin N))]
  rw [Finset.sum_eq_single_of_mem i1 (Finset.mem_erase.mpr
    ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [i1] at this; omega, Finset.mem_univ _⟩)]
  · have hne : (⟨0, hival⟩ : Fin N) ≠ i1 :=
      fun h ↦ by have := congrArg Fin.val h; dsimp [i1] at this; omega
    have h3 : (0 : ℕ) + 1 = i1.1 := by dsimp [i1]
    simp only [↓reduceIte, hiN, add_zero, hne, Nat.zero_ne_add_one]
    rw [ite_eq_left h3]
  · intro j hjmem hjne
    have hj0 : j ≠ (⟨0, hival⟩ : Fin N) := (Finset.mem_erase.mp hjmem).1
    have h1' : (⟨0, hival⟩ : Fin N) ≠ j := Ne.symm hj0
    have h3' : (0 : ℕ) + 1 ≠ j.1 := fun h ↦ hjne (Fin.ext (by dsimp [i1] at h ⊢; omega))
    simp only [h1', ↓reduceIte, Nat.zero_ne_add_one, h3', zero_mul]

private lemma cornerPerturbedToeplitz_mulVec_last {N : ℕ} (hN : 2 ≤ N)
    {η α β a b : ℝ} {v : Fin N → ℝ} (i : Fin N) (hiN : i.1 + 1 = N) :
    (cornerPerturbedToeplitz N η α β a b *ᵥ v) i =
      η * v ⟨N - 2, by omega⟩ + (α + b) * v ⟨N - 1, by omega⟩ := by
  obtain ⟨ival, hival⟩ := i
  dsimp only at hiN
  have hval : ival = N - 1 := by omega
  subst hval
  have hi0 : N - 1 ≠ 0 := by omega
  have hiN' : N - 1 + 1 = N := by omega
  let ip : Fin N := ⟨N - 2, by omega⟩
  simp only [Matrix.mulVec, dotProduct, cornerPerturbedToeplitz_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨N - 1, hival⟩ : Fin N))]
  rw [Finset.sum_eq_single_of_mem ip (Finset.mem_erase.mpr
    ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [ip] at this; omega, Finset.mem_univ _⟩)]
  · have hne : (⟨N - 1, hival⟩ : Fin N) ≠ ip :=
      fun h ↦ by have := congrArg Fin.val h; dsimp [ip] at this; omega
    have h2 : N - 1 = ip.1 + 1 := by dsimp [ip]; omega
    simp only [↓reduceIte, hi0, hiN', add_zero, hne]
    rw [ite_eq_left h2]
    change (α + b) * v ⟨N - 1, hival⟩ + η * v ip = _
    ring
  · intro j hjmem hjne
    have hjil : j ≠ (⟨N - 1, hival⟩ : Fin N) := (Finset.mem_erase.mp hjmem).1
    have h1' : (⟨N - 1, hival⟩ : Fin N) ≠ j := Ne.symm hjil
    have h2' : N - 1 ≠ j.1 + 1 := fun h ↦ hjne (Fin.ext (by dsimp [ip] at h ⊢; omega))
    have h3' : N - 1 + 1 ≠ j.1 := by omega
    simp only [h1', ↓reduceIte, h2', h3', zero_mul]

private lemma cornerPerturbedToeplitz_mulVec_mid {N : ℕ} {η α β a b : ℝ} {v : Fin N → ℝ}
    (i : Fin N) (hi0 : i.1 ≠ 0) (hiN : i.1 + 1 ≠ N) :
    (cornerPerturbedToeplitz N η α β a b *ᵥ v) i =
      η * v ⟨i.1 - 1, by omega⟩ + α * v i + β * v ⟨i.1 + 1, by omega⟩ := by
  have hi_lt : i.1 + 1 < N := by omega
  let ip : Fin N := ⟨i.1 - 1, by omega⟩
  let isuc : Fin N := ⟨i.1 + 1, hi_lt⟩
  simp only [Matrix.mulVec, dotProduct, cornerPerturbedToeplitz_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hip_mem : ip ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr
      ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [ip] at this; omega, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hip_mem]
  have hisuc_mem : isuc ∈ (Finset.univ.erase i).erase ip :=
    Finset.mem_erase.mpr
      ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [ip, isuc] at this; omega,
       Finset.mem_erase.mpr
         ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [isuc] at this; omega, Finset.mem_univ _⟩⟩
  have hrest : ((Finset.univ.erase i).erase ip).sum
      (fun j ↦ (if i = j then α + (if i.1 = 0 then a else 0) + (if i.1 + 1 = N then b else 0)
        else if i.1 = j.1 + 1 then η
        else if i.1 + 1 = j.1 then β
        else 0) * v j) = β * v isuc := by
    rw [Finset.sum_eq_single_of_mem isuc hisuc_mem]
    · have hne : i ≠ isuc := fun h ↦ by have := congrArg Fin.val h; dsimp [isuc] at this; omega
      have h2 : i.1 ≠ isuc.1 + 1 := by dsimp [isuc]; omega
      have h3 : i.1 + 1 = isuc.1 := by dsimp [isuc]
      simp [hne, h2, h3]
    · intro j hjmem hjne
      have hjip : j ≠ ip := (Finset.mem_erase.mp hjmem).1
      have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hjmem).2).1
      have h1' : i ≠ j := Ne.symm hji
      have h2' : i.1 ≠ j.1 + 1 := fun h ↦ hjip (Fin.ext (by dsimp [ip] at h ⊢; omega))
      have h3' : i.1 + 1 ≠ j.1 := fun h ↦ hjne (Fin.ext (by dsimp [isuc] at h ⊢; omega))
      simp [h1', h2', h3']
  rw [hrest]
  have hip_ne : i ≠ ip := fun h ↦ by have := congrArg Fin.val h; dsimp [ip] at this; omega
  have hip1 : i.1 = ip.1 + 1 := by dsimp [ip]; omega
  have hdiag : (if i = i then α + (if i.1 = 0 then a else 0) + (if i.1 + 1 = N then b else 0)
      else if i.1 = i.1 + 1 then η else if i.1 + 1 = i.1 then β else 0) = α := by
    simp [hi0, hiN]
  have hoff : (if i = ip then α + (if i.1 = 0 then a else 0) + (if i.1 + 1 = N then b else 0)
      else if i.1 = ip.1 + 1 then η else if i.1 + 1 = ip.1 then β else 0) = η := by
    simp [hip_ne, hip1]
  rw [hdiag, hoff]
  change α * v i + (η * v ⟨i.1 - 1, _⟩ + β * v ⟨i.1 + 1, _⟩) = _
  ring

/-- When `η + α + β = 0` and `2 ≤ N`, the all-ones vector `1` is an eigenvector of
`T_N^{(η, β)}` with eigenvalue `0`. -/
theorem cornerPerturbedToeplitz_mulVec_ones {N : ℕ} (hN : 2 ≤ N)
    {η α β : ℝ} (hsum : η + α + β = 0) :
    cornerPerturbedToeplitz N η α β η β *ᵥ (fun _ : Fin N ↦ (1 : ℝ)) = 0 := by
  ext i
  simp only [Pi.zero_apply]
  by_cases hi0 : i.1 = 0
  · rw [cornerPerturbedToeplitz_mulVec_zero hN i hi0]; linarith
  · by_cases hiN : i.1 + 1 = N
    · rw [cornerPerturbedToeplitz_mulVec_last hN i hiN]; linarith
    · rw [cornerPerturbedToeplitz_mulVec_mid i hi0 hiN]; linarith

private lemma eigPolyFactor_rec (N : ℕ) (η β : ℝ) (k : Fin N) (m : ℕ) :
    eigPolyFactor N η β k m + eigPolyFactor N η β k (m + 2) =
      2 * Real.cos (Real.pi * (k.1 : ℝ) / (N : ℝ)) * eigPolyFactor N η β k (m + 1) := by
  simp only [eigPolyFactor_def]
  set θ : ℝ := Real.pi * (k.1 : ℝ) / (N : ℝ)
  have h1 : (((m + 1 : ℕ) : ℝ) * (k.1 : ℝ) * Real.pi / (N : ℝ)) = (m + 1 : ℝ) * θ := by
    dsimp [θ]; push_cast; ring
  have h2 : (((m + 2 + 1 : ℕ) : ℝ) * (k.1 : ℝ) * Real.pi / (N : ℝ)) = (m + 3 : ℝ) * θ := by
    dsimp [θ]; push_cast; ring
  have h3 : (((m + 1 + 1 : ℕ) : ℝ) * (k.1 : ℝ) * Real.pi / (N : ℝ)) = (m + 2 : ℝ) * θ := by
    dsimp [θ]; push_cast; ring
  have h4 : ((m : ℝ) * (k.1 : ℝ) * Real.pi / (N : ℝ)) = (m : ℝ) * θ := by
    dsimp [θ]; ring
  rw [h1, h2, h3, h4]
  have hs1 : Real.sin ((m + 1 : ℝ) * θ) + Real.sin ((m + 3 : ℝ) * θ) =
      2 * Real.sin ((m + 2 : ℝ) * θ) * Real.cos θ := by
    have ha : (m + 1 : ℝ) * θ = (m + 2 : ℝ) * θ - θ := by ring
    have hb : (m + 3 : ℝ) * θ = (m + 2 : ℝ) * θ + θ := by ring
    rw [ha, hb, Real.sin_sub, Real.sin_add]; ring
  have hs2 : Real.sin ((m : ℝ) * θ) + Real.sin ((m + 2 : ℝ) * θ) =
      2 * Real.sin ((m + 1 : ℝ) * θ) * Real.cos θ := by
    have ha : (m : ℝ) * θ = (m + 1 : ℝ) * θ - θ := by ring
    have hb : (m + 2 : ℝ) * θ = (m + 1 : ℝ) * θ + θ := by ring
    rw [ha, hb, Real.sin_sub, Real.sin_add]; ring
  linear_combination η * hs1 - η * Real.sqrt (η / β) * hs2

private lemma eigPolyFactor_boundary_left (N : ℕ) (η β : ℝ) (k : Fin N) :
    η * eigPolyFactor N η β k 0 + β * Real.sqrt (η / β) * eigPolyFactor N η β k 1 =
      (β * Real.sqrt (η / β) * 2 * Real.cos (Real.pi * (k.1 : ℝ) / (N : ℝ)) +
        (η - β * (Real.sqrt (η / β)) ^ 2)) * eigPolyFactor N η β k 0 := by
  simp only [eigPolyFactor_def, Nat.cast_zero, zero_mul, zero_div, Real.sin_zero, mul_zero,
    sub_zero]
  set θ : ℝ := Real.pi * (k.1 : ℝ) / (N : ℝ)
  have h0 : (((0 + 1 : ℕ) : ℝ) * (k.1 : ℝ) * Real.pi / (N : ℝ)) = θ := by
    dsimp [θ]; push_cast; ring
  have h2 : (((1 + 1 : ℕ) : ℝ) * (k.1 : ℝ) * Real.pi / (N : ℝ)) = 2 * θ := by
    dsimp [θ]; ring
  rw [h0, h2]
  have hs2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  linear_combination β * Real.sqrt (η / β) * η * hs2

private lemma eigPolyFactor_boundary_right {N : ℕ} (hN : 2 ≤ N) {η β : ℝ}
    (hbs2 : β * (Real.sqrt (η / β)) ^ 2 = η) (k : Fin N) :
    η * eigPolyFactor N η β k (N - 2) + β * Real.sqrt (η / β) * eigPolyFactor N η β k (N - 1) =
      η * 2 * Real.cos (Real.pi * (k.1 : ℝ) / (N : ℝ)) * eigPolyFactor N η β k (N - 1) := by
  simp only [eigPolyFactor_def]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : N - 1 + 1 = N := by omega
  have hN2 : N - 2 + 1 = N - 1 := by omega
  rw [hN1, hN2]
  have hsinN : Real.sin ((N : ℝ) * (k.1 : ℝ) * Real.pi / (N : ℝ)) = 0 := by
    have heq : (N : ℝ) * (k.1 : ℝ) * Real.pi / (N : ℝ) = (k.1 : ℕ) * Real.pi := by
      calc (N : ℝ) * (k.1 : ℝ) * Real.pi / (N : ℝ)
          = (k.1 : ℝ) * Real.pi * ((N : ℝ) / (N : ℝ)) := by ring
        _ = (k.1 : ℕ) * Real.pi := by rw [div_self hN0]; ring
    rw [heq]
    exact Real.sin_nat_mul_pi k.1
  rw [hsinN, mul_zero, zero_sub]
  set θ : ℝ := Real.pi * (k.1 : ℝ) / (N : ℝ)
  have hθ1 : (((N - 1 : ℕ) : ℝ) * (k.1 : ℝ) * Real.pi / (N : ℝ)) = (k.1 : ℕ) * Real.pi - θ := by
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      simpa using Nat.cast_sub (by omega : 1 ≤ N)
    rw [hcast]; dsimp [θ]
    calc ((N : ℝ) - 1) * (k.1 : ℝ) * Real.pi / (N : ℝ)
        = (k.1 : ℝ) * Real.pi * ((N : ℝ) / (N : ℝ)) - Real.pi * (k.1 : ℝ) / (N : ℝ) := by ring
      _ = (k.1 : ℕ) * Real.pi - Real.pi * (k.1 : ℝ) / (N : ℝ) := by rw [div_self hN0]; ring
  have hθ2 : (((N - 2 : ℕ) : ℝ) * (k.1 : ℝ) * Real.pi / (N : ℝ)) =
      (k.1 : ℕ) * Real.pi - 2 * θ := by
    have hcast : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by
      simpa using Nat.cast_sub hN
    rw [hcast]; dsimp [θ]
    calc ((N : ℝ) - 2) * (k.1 : ℝ) * Real.pi / (N : ℝ)
        = (k.1 : ℝ) * Real.pi * ((N : ℝ) / (N : ℝ)) -
            2 * (Real.pi * (k.1 : ℝ) / (N : ℝ)) := by ring
      _ = (k.1 : ℕ) * Real.pi - 2 * (Real.pi * (k.1 : ℝ) / (N : ℝ)) := by rw [div_self hN0]; ring
  rw [hθ1, hθ2]
  have hs1 : Real.sin ((k.1 : ℕ) * Real.pi - θ) = -((-1 : ℝ) ^ k.1 * Real.sin θ) := by
    rw [Real.sin_nat_mul_pi_sub]
  have hs2 : Real.sin ((k.1 : ℕ) * Real.pi - 2 * θ) = -((-1 : ℝ) ^ k.1 * Real.sin (2 * θ)) := by
    rw [Real.sin_nat_mul_pi_sub]
  rw [hs1, hs2, Real.sin_two_mul]
  linear_combination (-1 : ℝ) ^ k.1 * η * Real.sin θ * hbs2

private lemma cornerPerturbedToeplitz_mulVec_unperturbedEigvec_aux {N : ℕ} (hN : 2 ≤ N)
    {η : ℝ} (α : ℝ) {β : ℝ} (hβ : β ≠ 0) (hsq : (Real.sqrt (η / β)) ^ 2 = η / β)
    {k : Fin N} (hk : k.1 ≠ 0) :
    cornerPerturbedToeplitz N η α β η β *ᵥ unperturbedEigvec N η β k =
      (α + β * Real.sqrt (η / β) * 2 * Real.cos (Real.pi * (k.1 : ℝ) / (N : ℝ))) •
        unperturbedEigvec N η β k := by
  have hbs2 : β * (Real.sqrt (η / β)) ^ 2 = η := by
    rw [hsq]; exact mul_div_cancel₀ η hβ
  ext i
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hi0 : i.1 = 0
  · rw [cornerPerturbedToeplitz_mulVec_zero hN i hi0]
    simp only [unperturbedEigvec_of_ne_zero N η β hk, pow_zero, one_mul, pow_one, hi0]
    have hbl := eigPolyFactor_boundary_left N η β k
    rw [hbs2, sub_self, add_zero] at hbl
    linear_combination hbl
  · by_cases hiN : i.1 + 1 = N
    · rw [cornerPerturbedToeplitz_mulVec_last hN i hiN]
      have hi_eq : i.1 = N - 1 := by omega
      simp only [unperturbedEigvec_of_ne_zero N η β hk, hi_eq]
      have hbr := eigPolyFactor_boundary_right hN hbs2 k
      have hpow : (Real.sqrt (η / β)) ^ (N - 1) =
          (Real.sqrt (η / β)) ^ (N - 2) * Real.sqrt (η / β) := by
        rw [← pow_succ]; congr 1; omega
      rw [hpow]
      linear_combination (Real.sqrt (η / β)) ^ (N - 2) * hbr -
        (Real.sqrt (η / β)) ^ (N - 2) * 2 * Real.cos (Real.pi * (k.1 : ℝ) / (N : ℝ)) *
          eigPolyFactor N η β k (N - 1) * hbs2
    · rw [cornerPerturbedToeplitz_mulVec_mid i hi0 hiN]
      simp only [unperturbedEigvec_of_ne_zero N η β hk]
      have hrec := eigPolyFactor_rec N η β k (i.1 - 1)
      have hidx1 : i.1 - 1 + 1 = i.1 := by omega
      have hidx2 : i.1 - 1 + 2 = i.1 + 1 := by omega
      rw [hidx1, hidx2] at hrec
      have hpow1 : (Real.sqrt (η / β)) ^ i.1 =
          (Real.sqrt (η / β)) ^ (i.1 - 1) * Real.sqrt (η / β) := by
        rw [← pow_succ]; congr 1; omega
      have hpow2 : (Real.sqrt (η / β)) ^ (i.1 + 1) =
          (Real.sqrt (η / β)) ^ (i.1 - 1) * (Real.sqrt (η / β)) ^ 2 := by
        rw [← pow_add]; congr 1; omega
      have hβpow2 : β * ((Real.sqrt (η / β)) ^ (i.1 + 1) * eigPolyFactor N η β k (i.1 + 1)) =
          (Real.sqrt (η / β)) ^ (i.1 - 1) * η * eigPolyFactor N η β k (i.1 + 1) := by
        rw [hpow2]
        linear_combination (Real.sqrt (η / β)) ^ (i.1 - 1) * eigPolyFactor N η β k (i.1 + 1) * hbs2
      rw [hβpow2, hpow1]
      linear_combination (Real.sqrt (η / β)) ^ (i.1 - 1) * η * hrec -
        (Real.sqrt (η / β)) ^ (i.1 - 1) * 2 * Real.cos (Real.pi * (k.1 : ℝ) / (N : ℝ)) *
          eigPolyFactor N η β k i.1 * hbs2

/-- When `0 < η`, `0 < β`, `2 ≤ N`, and `k.1 ≠ 0`, `unperturbedEigvec N η β k` is an eigenvector
of `T_N^{(η, β)}` with eigenvalue `unperturbedEig N η α β k`. -/
theorem cornerPerturbedToeplitz_mulVec_unperturbedEigvec_of_pos {N : ℕ} (hN : 2 ≤ N)
    {η α β : ℝ} (hη : 0 < η) (hβ : 0 < β) {k : Fin N} (hk : k.1 ≠ 0) :
    cornerPerturbedToeplitz N η α β η β *ᵥ unperturbedEigvec N η β k =
      unperturbedEig N η α β k • unperturbedEigvec N η β k := by
  have hdiv_nonneg : 0 ≤ η / β := div_nonneg (le_of_lt hη) (le_of_lt hβ)
  have haux := cornerPerturbedToeplitz_mulVec_unperturbedEigvec_aux hN α (ne_of_gt hβ)
    (Real.sq_sqrt hdiv_nonneg) hk
  rw [unperturbedEig_of_ne_zero N η α β hk]
  have hcoeff : β * Real.sqrt (η / β) = Real.sqrt (η * β) := by
    rw [Real.sqrt_div (le_of_lt hη), Real.sqrt_mul (le_of_lt hη)]
    have hsq : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt (le_of_lt hβ)
    have hsβ : Real.sqrt β ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hβ)
    calc β * (Real.sqrt η / Real.sqrt β)
        = (Real.sqrt β * Real.sqrt β) * (Real.sqrt η / Real.sqrt β) := by rw [hsq]
      _ = Real.sqrt η * Real.sqrt β := by field_simp
  rw [hcoeff] at haux
  convert haux using 2
  ring

/-- When `η < 0`, `β < 0`, `2 ≤ N`, and `k.1 ≠ 0`, `unperturbedEigvec N η β k` is an eigenvector
of `T_N^{(η, β)}` with eigenvalue `α - 2 * √(η * β) * cos (π * k / N)`. -/
theorem cornerPerturbedToeplitz_mulVec_unperturbedEigvec_of_neg {N : ℕ} (hN : 2 ≤ N)
    {η α β : ℝ} (hη : η < 0) (hβ : β < 0) {k : Fin N} (hk : k.1 ≠ 0) :
    cornerPerturbedToeplitz N η α β η β *ᵥ unperturbedEigvec N η β k =
      (α - 2 * Real.sqrt (η * β) * Real.cos (Real.pi * (k.1 : ℝ) / (N : ℝ))) •
        unperturbedEigvec N η β k := by
  have hdiv_nonneg : 0 ≤ η / β := by
    rw [← neg_div_neg_eq]
    exact div_nonneg (neg_nonneg.mpr (le_of_lt hη)) (neg_nonneg.mpr (le_of_lt hβ))
  have haux := cornerPerturbedToeplitz_mulVec_unperturbedEigvec_aux hN α (ne_of_lt hβ)
    (Real.sq_sqrt hdiv_nonneg) hk
  have hcoeff : β * Real.sqrt (η / β) = -Real.sqrt (η * β) := by
    have hneg_β : 0 < -β := neg_pos.mpr hβ
    have hneg_η : 0 < -η := neg_pos.mpr hη
    have hdiv_eq : η / β = (-η) / (-β) := (neg_div_neg_eq η β).symm
    have hprod_eq : η * β = (-η) * (-β) := (neg_mul_neg η β).symm
    rw [hdiv_eq, hprod_eq, Real.sqrt_div (le_of_lt hneg_η), Real.sqrt_mul (le_of_lt hneg_η)]
    have hβ_eq : β = -(Real.sqrt (-β) * Real.sqrt (-β)) := by
      rw [Real.mul_self_sqrt (le_of_lt hneg_β)]; ring
    have hsβ : Real.sqrt (-β) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hneg_β)
    nth_rw 1 [hβ_eq]
    field_simp
  rw [hcoeff] at haux
  convert haux using 2
  ring

/-- Uniform eigenvector equation: when `0 < η * β`, `2 ≤ N`, and `k.1 ≠ 0`,
`unperturbedEigvec N η β k` is an eigenvector of `T_N^{(η, β)}` with eigenvalue
`signedUnperturbedEig N η α β k`. -/
theorem cornerPerturbedToeplitz_mulVec_unperturbedEigvec {N : ℕ} (hN : 2 ≤ N)
    {η α β : ℝ} (hηβ : 0 < η * β) {k : Fin N} (hk : k.1 ≠ 0) :
    cornerPerturbedToeplitz N η α β η β *ᵥ unperturbedEigvec N η β k =
      signedUnperturbedEig N η α β k • unperturbedEigvec N η β k := by
  rcases mul_pos_iff.mp hηβ with ⟨hηp, hβp⟩ | ⟨hηn, hβn⟩
  · rw [signedUnperturbedEig_of_pos N hηp]
    exact cornerPerturbedToeplitz_mulVec_unperturbedEigvec_of_pos hN hηp hβp hk
  · have hnot : ¬0 < η := not_lt.mpr (le_of_lt hηn)
    simp only [signedUnperturbedEig_def, hk, hnot, ↓reduceIte]
    convert cornerPerturbedToeplitz_mulVec_unperturbedEigvec_of_neg hN hηn hβn hk using 2
    ring

/-- For `η ≠ 0` and `1 ≤ k.1 < N`, `unperturbedEigvec N η β k` is nonzero. -/
theorem unperturbedEigvec_ne_zero {N : ℕ} {η β : ℝ} (hη : η ≠ 0) {k : Fin N} (hk : k.1 ≠ 0) :
    unperturbedEigvec N η β k ≠ 0 := by
  have hNpos_nat : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le k.1) k.2
  intro hzero
  have h0 := congrFun hzero ⟨0, hNpos_nat⟩
  simp only [unperturbedEigvec_of_ne_zero N η β hk, eigPolyFactor_def, pow_zero, one_mul,
    Nat.cast_zero, zero_mul, zero_div, Real.sin_zero, mul_zero, sub_zero,
    Pi.zero_apply, mul_eq_zero, hη, false_or] at h0
  have h1 : (((0 + 1 : ℕ) : ℝ) * (k.1 : ℝ) * Real.pi / (N : ℝ)) =
      (k.1 : ℝ) * Real.pi / (N : ℝ) := by
    push_cast; ring
  rw [h1] at h0
  have hpos : 0 < (k.1 : ℝ) * Real.pi / (N : ℝ) := by
    have hkpos : (0 : ℝ) < k.1 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos_nat
    positivity
  have hlt : (k.1 : ℝ) * Real.pi / (N : ℝ) < Real.pi := by
    have hklt : (k.1 : ℝ) < N := Nat.cast_lt.mpr k.2
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos_nat
    rw [div_lt_iff₀ hNpos]
    nlinarith [Real.pi_pos]
  exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hlt) h0

end UnperturbedEigenvectors

/-! ### 2. Distinctness, Characteristic Polynomials, and Classification (Lemma 3.2) -/

section SpectrumClassification

private lemma isRoot_charpoly_of_mulVec_eq_smul {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    {μ : ℝ} {v : Fin N → ℝ} (hv : v ≠ 0) (hmv : M *ᵥ v = μ • v) :
    M.charpoly.IsRoot μ := by
  have hker : (Matrix.scalar (Fin N) μ - M) *ᵥ v = 0 := by
    ext i
    have hi := congrFun hmv i
    have hscal : (Matrix.scalar (Fin N) μ *ᵥ v) i = μ * v i := by
      simp [Matrix.scalar_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
    simp only [Matrix.sub_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hi ⊢
    linarith
  rw [Polynomial.IsRoot, Matrix.eval_charpoly]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hker⟩

private lemma injective_cos_branch {N : ℕ} (hN : 2 ≤ N) {η α β : ℝ}
    (hsum : η + α + β = 0) (hηβ : 0 < η * β) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Function.Injective (fun k : Fin N ↦
      if k.1 = 0 then (0 : ℝ)
      else α + 2 * s * Real.sqrt (η * β) * Real.cos (Real.pi * (k.1 : ℝ) / (N : ℝ))) := by
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hnonzero_ne0 : ∀ k : Fin N, k.1 ≠ 0 →
      α + 2 * s * Real.sqrt (η * β) * Real.cos (Real.pi * (k.1 : ℝ) / (N : ℝ)) ≠ 0 := by
    intro k hk
    set θ : ℝ := Real.pi * (k.1 : ℝ) / (N : ℝ)
    have hθ_pos : 0 < θ := by
      have : (0 : ℝ) < k.1 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      dsimp [θ]; positivity
    have hθ_lt : θ < Real.pi := by
      have hklt : (k.1 : ℝ) < N := Nat.cast_lt.mpr k.2
      dsimp [θ]; rw [div_lt_iff₀ hNpos]; nlinarith [Real.pi_pos]
    have hcos_lt : Real.cos θ < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
        ⟨le_of_lt hθ_pos, le_of_lt hθ_lt⟩ hθ_pos
    have hcos_gt : -1 < Real.cos θ := by
      rw [← Real.cos_pi]
      exact Real.strictAntiOn_cos ⟨le_of_lt hθ_pos, le_of_lt hθ_lt⟩
        (Set.right_mem_Icc.mpr Real.pi_pos.le) hθ_lt
    have hcos_abs : |Real.cos θ| < 1 := abs_lt.mpr ⟨hcos_gt, hcos_lt⟩
    have h2sqrt : 2 * Real.sqrt (η * β) ≤ |η| + |β| := by
      have hsq : 0 ≤ (Real.sqrt |η| - Real.sqrt |β|) ^ 2 := sq_nonneg _
      have hm : Real.sqrt |η| * Real.sqrt |β| = Real.sqrt (η * β) := by
        rw [← Real.sqrt_mul (abs_nonneg η), ← abs_mul, abs_of_pos hηβ]
      have h1 : Real.sqrt |η| ^ 2 = |η| := Real.sq_sqrt (abs_nonneg η)
      have h2 : Real.sqrt |β| ^ 2 = |β| := Real.sq_sqrt (abs_nonneg β)
      nlinarith
    have hα_abs : |α| = |η| + |β| := by
      have hα_eq : α = -(η + β) := by linarith
      rw [hα_eq, abs_neg]
      rcases mul_pos_iff.mp hηβ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_pos (add_pos h1 h2), abs_of_pos h1, abs_of_pos h2]
      · rw [abs_of_neg (add_neg h1 h2), abs_of_neg h1, abs_of_neg h2]; ring
    have hterm_lt : |2 * s * Real.sqrt (η * β) * Real.cos θ| < |α| := by
      rw [abs_mul, abs_mul, abs_mul, hs_abs, abs_of_pos two_pos, mul_one,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have hsp : 0 < 2 * Real.sqrt (η * β) := mul_pos two_pos (Real.sqrt_pos.mpr hηβ)
      calc 2 * Real.sqrt (η * β) * |Real.cos θ|
          < 2 * Real.sqrt (η * β) * 1 := mul_lt_mul_of_pos_left hcos_abs hsp
        _ ≤ |η| + |β| := by linarith
        _ = |α| := hα_abs.symm
    intro h0
    have heq : |α| = |2 * s * Real.sqrt (η * β) * Real.cos θ| := by
      have : α = -(2 * s * Real.sqrt (η * β) * Real.cos θ) := eq_neg_of_add_eq_zero_left h0
      rw [this, abs_neg]
    linarith
  intro k₁ k₂ heq
  by_cases h1 : k₁.1 = 0 <;> by_cases h2 : k₂.1 = 0
  · exact Fin.ext (by omega)
  · simp only [h1, h2, ↓reduceIte] at heq
    exact absurd heq.symm (hnonzero_ne0 k₂ h2)
  · simp only [h1, h2, ↓reduceIte] at heq
    exact absurd heq (hnonzero_ne0 k₁ h1)
  · simp only [h1, h2, ↓reduceIte] at heq
    have hcos_eq : Real.cos (Real.pi * (k₁.1 : ℝ) / (N : ℝ)) =
        Real.cos (Real.pi * (k₂.1 : ℝ) / (N : ℝ)) := by
      have hc : 2 * s * Real.sqrt (η * β) ≠ 0 := by positivity
      exact mul_left_cancel₀ hc (add_left_cancel heq)
    have hmem : ∀ k : Fin N, Real.pi * (k.1 : ℝ) / (N : ℝ) ∈ Set.Icc 0 Real.pi := fun k ↦ by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hNpos]
      have hk : (k.1 : ℝ) ≤ N := Nat.cast_le.mpr (le_of_lt k.2)
      nlinarith [Real.pi_pos]
    have hinj := Real.strictAntiOn_cos.injOn
    have hθ_eq := hinj (hmem k₁) (hmem k₂) hcos_eq
    have hval : (k₁.1 : ℝ) = (k₂.1 : ℝ) := by
      have hmul := congrArg (· * (N : ℝ)) hθ_eq
      rw [div_mul_cancel₀ _ (ne_of_gt hNpos), div_mul_cancel₀ _ (ne_of_gt hNpos)] at hmul
      exact mul_left_cancel₀ Real.pi_ne_zero hmul
    exact Fin.ext (Nat.cast_injective hval)

/-- All `N` eigenvalues `signedUnperturbedEig N η α β k` (`k : Fin N`) are pairwise distinct
when `2 ≤ N`, `η + α + β = 0`, and `0 < η * β`. -/
theorem signedUnperturbedEig_injective {N : ℕ} (hN : 2 ≤ N)
    {η α β : ℝ} (hsum : η + α + β = 0) (hηβ : 0 < η * β) :
    Function.Injective (signedUnperturbedEig N η α β) := by
  have hinj := injective_cos_branch hN hsum hηβ (s := if 0 < η then 1 else -1)
    (by split_ifs <;> simp)
  intro k₁ k₂ h
  simp only [signedUnperturbedEig_def] at h
  exact hinj h

/-- All `N` eigenvalues `unperturbedEig N η α β k` (`k : Fin N`) are pairwise distinct
when `2 ≤ N`, `η + α + β = 0`, and `0 < η * β`. -/
theorem unperturbedEig_injective {N : ℕ} (hN : 2 ≤ N)
    {η α β : ℝ} (hsum : η + α + β = 0) (hηβ : 0 < η * β) :
    Function.Injective (unperturbedEig N η α β) := by
  have hinj := injective_cos_branch hN hsum hηβ (s := 1) (Or.inl rfl)
  intro k₁ k₂ h
  simp only [unperturbedEig_def] at h
  exact hinj (by simpa only [mul_one] using h)

private lemma prod_X_sub_C_dvd_of_isRoot {N : ℕ} {p : Polynomial ℝ} {f : Fin N → ℝ}
    (hf : Function.Injective f) (s : Finset (Fin N)) (hs : ∀ k ∈ s, p.IsRoot (f k)) :
    (∏ k ∈ s, (Polynomial.X - Polynomial.C (f k))) ∣ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    rw [Finset.prod_insert hks]
    have hdvd_s : (∏ j ∈ s, (Polynomial.X - Polynomial.C (f j))) ∣ p :=
      ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
    have hdvd_k : (Polynomial.X - Polynomial.C (f k)) ∣ p :=
      Polynomial.dvd_iff_isRoot.mpr (hs k (Finset.mem_insert_self _ _))
    have hcop : IsCoprime (Polynomial.X - Polynomial.C (f k))
        (∏ j ∈ s, (Polynomial.X - Polynomial.C (f j))) := by
      refine IsCoprime.prod_right fun j hj ↦ ?_
      have hne : f k ≠ f j := fun h ↦ hks (hf h ▸ hj)
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit
    exact hcop.mul_dvd hdvd_k hdvd_s

private lemma charpoly_eq_prod_of_isRoot {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    {f : Fin N → ℝ} (hf : Function.Injective f) (hroot : ∀ k : Fin N, M.charpoly.IsRoot (f k)) :
    M.charpoly = ∏ k : Fin N, (Polynomial.X - Polynomial.C (f k)) := by
  set Q := ∏ k : Fin N, (Polynomial.X - Polynomial.C (f k))
  have hdvd : Q ∣ M.charpoly :=
    prod_X_sub_C_dvd_of_isRoot hf Finset.univ fun k _ ↦ hroot k
  have hQ_monic : Q.Monic :=
    Polynomial.monic_prod_of_monic Finset.univ _ fun k _ ↦ Polynomial.monic_X_sub_C (f k)
  have hP_monic : M.charpoly.Monic := M.charpoly_monic
  have hQ_deg : Q.natDegree = N := by
    rw [Polynomial.natDegree_prod_of_monic (s := Finset.univ)
      (f := fun k : Fin N ↦ Polynomial.X - Polynomial.C (f k))
      fun k _ ↦ Polynomial.monic_X_sub_C (f k)]
    simp
  have hP_deg : M.charpoly.natDegree = N := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rcases hdvd with ⟨R, hPR⟩
  have hQ_ne : Q ≠ 0 := hQ_monic.ne_zero
  have hR_ne : R ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hPR; exact hP_monic.ne_zero hPR
  have hdeg : M.charpoly.natDegree = Q.natDegree + R.natDegree := by
    rw [hPR, Polynomial.natDegree_mul hQ_ne hR_ne]
  have hR_deg : R.natDegree = 0 := by omega
  have hR_monic : R.Monic := by
    have hlead : M.charpoly.leadingCoeff = Q.leadingCoeff * R.leadingCoeff := by
      rw [hPR, Polynomial.leadingCoeff_mul]
    rw [hP_monic.leadingCoeff, hQ_monic.leadingCoeff, one_mul] at hlead
    exact hlead.symm
  have hR_one : R = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg]
    have hc : R.coeff 0 = 1 := by
      simpa only [Polynomial.Monic, Polynomial.leadingCoeff, hR_deg] using hR_monic
    rw [hc, map_one]
  rw [hPR, hR_one, mul_one]

/-- Every `signedUnperturbedEig N η α β k` is a root of the characteristic polynomial of
`T_N^{(η, β)}` when `2 ≤ N`, `η + α + β = 0`, and `0 < η * β`. -/
theorem isRoot_charpoly_signedUnperturbedEig {N : ℕ} (hN : 2 ≤ N)
    {η α β : ℝ} (hsum : η + α + β = 0) (hηβ : 0 < η * β) (k : Fin N) :
    (cornerPerturbedToeplitz N η α β η β).charpoly.IsRoot
      (signedUnperturbedEig N η α β k) := by
  have hη_ne : η ≠ 0 := left_ne_zero_of_mul (ne_of_gt hηβ)
  by_cases hk : k.1 = 0
  · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk
    rw [hk_eq, signedUnperturbedEig_zero]
    refine isRoot_charpoly_of_mulVec_eq_smul _ (v := fun _ ↦ 1) ?_ ?_
    · intro h0; have := congrFun h0 ⟨0, by omega⟩; norm_num at this
    · rw [zero_smul]; exact cornerPerturbedToeplitz_mulVec_ones hN hsum
  · exact isRoot_charpoly_of_mulVec_eq_smul _ (unperturbedEigvec_ne_zero hη_ne hk)
      (cornerPerturbedToeplitz_mulVec_unperturbedEigvec hN hηβ hk)

/-- Full characteristic polynomial factorization of `T_N^{(η, β)}` in terms of
`signedUnperturbedEig`. -/
theorem charpoly_cornerPerturbedToeplitz_gauge_eq_signed {N : ℕ} (hN : 2 ≤ N)
    {η α β : ℝ} (hsum : η + α + β = 0) (hηβ : 0 < η * β) :
    (cornerPerturbedToeplitz N η α β η β).charpoly =
      ∏ k : Fin N, (Polynomial.X - Polynomial.C (signedUnperturbedEig N η α β k)) :=
  charpoly_eq_prod_of_isRoot _ (signedUnperturbedEig_injective hN hsum hηβ)
    (isRoot_charpoly_signedUnperturbedEig hN hsum hηβ)

/-- Full characteristic polynomial factorization of `T_N^{(η, β)}` in terms of
`unperturbedEig`. -/
theorem charpoly_cornerPerturbedToeplitz_gauge_eq {N : ℕ} (hN : 2 ≤ N)
    {η α β : ℝ} (hsum : η + α + β = 0) (hηβ : 0 < η * β) :
    (cornerPerturbedToeplitz N η α β η β).charpoly =
      ∏ k : Fin N, (Polynomial.X - Polynomial.C (unperturbedEig N η α β k)) := by
  rw [charpoly_cornerPerturbedToeplitz_gauge_eq_signed hN hsum hηβ]
  by_cases hη : 0 < η
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [signedUnperturbedEig_of_pos N hη]
  · let σFun : Fin N → Fin N := fun k ↦ if hk : k.1 = 0 then k else ⟨N - k.1, by omega⟩
    have hσ_invol : Function.Involutive σFun := by
      intro k
      by_cases hk : k.1 = 0
      · simp [σFun, hk]
      · have hne : N - k.1 ≠ 0 := by omega
        have h1 : σFun k = ⟨N - k.1, by omega⟩ := by simp [σFun, hk]
        have h2 : σFun ⟨N - k.1, by omega⟩ = ⟨N - (N - k.1), by omega⟩ := by
          simp [σFun, hne]
        rw [h1, h2]
        ext; dsimp; omega
    let σ : Equiv.Perm (Fin N) := hσ_invol.toPerm σFun
    rw [← Equiv.prod_comp σ]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    congr 2
    by_cases hk : k.1 = 0
    · have hσ0 : (σ k).1 = 0 := by dsimp [σ, σFun]; simp [hk]
      rw [signedUnperturbedEig_def, unperturbedEig_def]
      simp [hσ0, hk]
    · have hNsub : N - k.1 ≠ 0 := by omega
      have hσ_val : (σ k).1 = N - k.1 := by dsimp [σ, σFun]; simp [hk]
      rw [signedUnperturbedEig_def, unperturbedEig_def]
      simp only [hσ_val, hNsub, hk, hη, ↓reduceIte]
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcast : ((N - k.1 : ℕ) : ℝ) = (N : ℝ) - (k.1 : ℝ) := by
        simp [Nat.cast_sub (le_of_lt k.2)]
      have hang : Real.pi * ((N - k.1 : ℕ) : ℝ) / (N : ℝ) =
          Real.pi - Real.pi * (k.1 : ℝ) / (N : ℝ) := by
        rw [hcast]
        calc Real.pi * ((N : ℝ) - (k.1 : ℝ)) / (N : ℝ)
            = Real.pi * ((N : ℝ) / (N : ℝ)) - Real.pi * (k.1 : ℝ) / (N : ℝ) := by ring
          _ = Real.pi - Real.pi * (k.1 : ℝ) / (N : ℝ) := by rw [div_self hN0]; ring
      rw [hang, Real.cos_pi_sub]
      ring

/-- Every unperturbed eigenvalue `unperturbedEig N η α β k` is a root of the characteristic
polynomial of `T_N^{(η, β)}` when `2 ≤ N`, `η + α + β = 0`, and `0 < η * β`. -/
theorem isRoot_charpoly_unperturbedEig {N : ℕ} (hN : 2 ≤ N)
    {η α β : ℝ} (hsum : η + α + β = 0) (hηβ : 0 < η * β) (k : Fin N) :
    (cornerPerturbedToeplitz N η α β η β).charpoly.IsRoot (unperturbedEig N η α β k) := by
  rw [charpoly_cornerPerturbedToeplitz_gauge_eq hN hsum hηβ, Polynomial.isRoot_prod]
  exact ⟨k, Finset.mem_univ k, by simp⟩

/-- Complete eigenpair classification (`\label{lem:eigenvalues0}`, both directions, valid for all
`0 < η * β`): `(μ, v)` is an eigenpair of `T_N^{(η, β)}` (`v ≠ 0`) if and only if
`μ = signedUnperturbedEig N η α β k` for some `k : Fin N` and `v` is a nonzero scalar multiple
of `1` (when `k = 0`) or `unperturbedEigvec N η β k` (when `k ≠ 0`). -/
theorem cornerPerturbedToeplitz_eigenpair_iff {N : ℕ} (hN : 2 ≤ N)
    {η α β : ℝ} (hsum : η + α + β = 0) (hηβ : 0 < η * β)
    (μ : ℝ) (v : Fin N → ℝ) :
    (v ≠ 0 ∧ cornerPerturbedToeplitz N η α β η β *ᵥ v = μ • v) ↔
      ∃ k : Fin N, μ = signedUnperturbedEig N η α β k ∧
        ∃ c : ℝ, c ≠ 0 ∧
          v = c • (if k.1 = 0 then (fun _ : Fin N ↦ (1 : ℝ))
            else unperturbedEigvec N η β k) := by
  have hη_ne : η ≠ 0 := left_ne_zero_of_mul (ne_of_gt hηβ)
  have hβ_ne : β ≠ 0 := right_ne_zero_of_mul (ne_of_gt hηβ)
  constructor
  · rintro ⟨hv_ne, hmv⟩
    have hroot := isRoot_charpoly_of_mulVec_eq_smul _ hv_ne hmv
    rw [charpoly_cornerPerturbedToeplitz_gauge_eq_signed hN hsum hηβ,
      Polynomial.isRoot_prod] at hroot
    rcases hroot with ⟨k, -, hk_eq⟩
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hk_eq
    let u : Fin N → ℝ :=
      if k.1 = 0 then (fun _ ↦ 1) else unperturbedEigvec N η β k
    have hu_ne : u ≠ 0 := by
      dsimp [u]
      split_ifs with hk0
      · intro h0; have := congrFun h0 ⟨0, by omega⟩; norm_num at this
      · exact unperturbedEigvec_ne_zero hη_ne hk0
    have hu_mv : cornerPerturbedToeplitz N η α β η β *ᵥ u = μ • u := by
      rw [hk_eq]
      dsimp [u]
      split_ifs with hk0
      · have hk_zero : k = ⟨0, by omega⟩ := Fin.ext hk0
        rw [hk_zero, signedUnperturbedEig_zero, zero_smul]
        exact cornerPerturbedToeplitz_mulVec_ones hN hsum
      · exact cornerPerturbedToeplitz_mulVec_unperturbedEigvec hN hηβ hk0
    have hband : ∀ i j : Fin N, i.1 + 1 < j.1 →
        cornerPerturbedToeplitz N η α β η β i j = 0 := by
      intro i j hij
      have hne : i ≠ j := Fin.ne_of_val_ne (by omega)
      have h1 : i.1 ≠ j.1 + 1 := by omega
      have h2 : i.1 + 1 ≠ j.1 := by omega
      simp [cornerPerturbedToeplitz_apply, hne, h1, h2]
    have hsuper : ∀ i : Fin (N - 1),
        cornerPerturbedToeplitz N η α β η β ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ ≠ 0 := by
      intro i
      have hne : (⟨i.1, by omega⟩ : Fin N) ≠ ⟨i.1 + 1, by omega⟩ :=
        Fin.ne_of_val_ne (by simp)
      have h1 : (i.1 : ℕ) ≠ (i.1 + 1) + 1 := by omega
      simp [cornerPerturbedToeplitz_apply, hne, h1, hβ_ne]
    obtain ⟨c, hc⟩ :=
      Matrix.exists_smul_eq_of_upperHessenberg_mulVec_eq_smul hband hsuper hmv hu_mv hu_ne
    refine ⟨k, hk_eq, c, ?_, hc⟩
    intro hc0
    apply hv_ne
    rw [hc, hc0, zero_smul]
  · rintro ⟨k, rfl, c, hc_ne, rfl⟩
    let u : Fin N → ℝ :=
      if k.1 = 0 then (fun _ ↦ 1) else unperturbedEigvec N η β k
    have hu_ne : u ≠ 0 := by
      dsimp [u]
      split_ifs with hk0
      · intro h0; have := congrFun h0 ⟨0, by omega⟩; norm_num at this
      · exact unperturbedEigvec_ne_zero hη_ne hk0
    have hu_mv : cornerPerturbedToeplitz N η α β η β *ᵥ u =
        signedUnperturbedEig N η α β k • u := by
      dsimp [u]
      split_ifs with hk0
      · have hk_zero : k = ⟨0, by omega⟩ := Fin.ext hk0
        rw [hk_zero, signedUnperturbedEig_zero, zero_smul]
        exact cornerPerturbedToeplitz_mulVec_ones hN hsum
      · exact cornerPerturbedToeplitz_mulVec_unperturbedEigvec hN hηβ hk0
    refine ⟨smul_ne_zero hc_ne hu_ne, ?_⟩
    change cornerPerturbedToeplitz N η α β η β *ᵥ (c • u) =
      signedUnperturbedEig N η α β k • (c • u)
    rw [Matrix.mulVec_smul, hu_mv, smul_comm]

/-- Positive-parameter eigenpair classification (`\label{lem:eigenvalues0}`, `0 < η, 0 < β`):
every eigenpair `(μ, v)` (`v ≠ 0`) of `T_N^{(η, β)}` satisfies `μ = unperturbedEig N η α β k`
and `v = c • unperturbedEigvec N η β k` (`c ≠ 0`), and conversely. -/
theorem cornerPerturbedToeplitz_eigenpair_iff_of_pos {N : ℕ} (hN : 2 ≤ N)
    {η α β : ℝ} (hsum : η + α + β = 0) (hη : 0 < η) (hβ : 0 < β)
    (μ : ℝ) (v : Fin N → ℝ) :
    (v ≠ 0 ∧ cornerPerturbedToeplitz N η α β η β *ᵥ v = μ • v) ↔
      ∃ k : Fin N, μ = unperturbedEig N η α β k ∧
        ∃ c : ℝ, c ≠ 0 ∧ v = c • unperturbedEigvec N η β k := by
  have hiff := cornerPerturbedToeplitz_eigenpair_iff hN hsum (mul_pos hη hβ) μ v
  refine hiff.trans ⟨?_, ?_⟩
  · rintro ⟨k, hμ, c, hc, rfl⟩
    refine ⟨k, hμ.trans (signedUnperturbedEig_of_pos N hη α β k), c, hc, ?_⟩
    by_cases hk : k.1 = 0
    · have hk0 : k = ⟨0, by omega⟩ := Fin.ext hk
      simp [hk0]
    · simp [hk]
  · rintro ⟨k, hμ, c, hc, rfl⟩
    refine ⟨k, hμ.trans (signedUnperturbedEig_of_pos N hη α β k).symm, c, hc, ?_⟩
    by_cases hk : k.1 = 0
    · have hk0 : k = ⟨0, by omega⟩ := Fin.ext hk
      simp [hk0]
    · simp [hk]

/-- Explicit characteristic polynomial factorization of the unperturbed tridiagonal Toeplitz
matrix `T_N^{(0, 0)}` (`stabilityofskineffect2.tex:532-537`), splitting over `ℝ` with
eigenvalues `α + 2 √(η β) cos(k π / (N + 1))` (`k = 1, ..., N`). -/
theorem charpoly_tridiagToeplitz_zero_corners (N : ℕ) {η α β : ℝ} (hηβ : 0 ≤ η * β) :
    (cornerPerturbedToeplitz N η α β 0 0).charpoly =
      ∏ j : Fin N, (Polynomial.X - Polynomial.C
        (α + 2 * Real.sqrt (η * β) *
          Real.cos (((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1)))) := by
  rw [cornerPerturbedToeplitz_zero_corners]
  have hs : ((Real.sqrt (η * β) : ℂ)) ^ 2 = (η : ℂ) * (β : ℂ) := by
    exact_mod_cast Real.sq_sqrt hηβ
  have hmap : (Matrix.tridiagToeplitz N η α β).map Complex.ofRealHom =
      Matrix.tridiagToeplitz N (η : ℂ) (α : ℂ) (β : ℂ) := by
    ext i j
    rw [Matrix.map_apply]
    by_cases hij : i = j
    · subst hij; simp [Matrix.tridiagToeplitz_apply_self]
    · by_cases hup : i.1 + 1 = j.1
      · simp [Matrix.tridiagToeplitz_apply_upper _ _ _ hup]
      · by_cases hlo : j.1 + 1 = i.1
        · simp [Matrix.tridiagToeplitz_apply_lower _ _ _ hlo]
        · have hgt : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 := by
            have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
            omega
          simp [Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ hgt]
  have hcp_c : ((Matrix.tridiagToeplitz N η α β).charpoly).map Complex.ofRealHom =
      (∏ j : Fin N, (Polynomial.X - Polynomial.C
        (α + 2 * Real.sqrt (η * β) *
          Real.cos (((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((N : ℝ) + 1))))).map
        Complex.ofRealHom := by
    rw [← Matrix.charpoly_map, hmap,
      Matrix.charpoly_tridiagToeplitz_complex N (η : ℂ) (α : ℂ) (β : ℂ) (Real.sqrt (η * β) : ℂ) hs]
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  exact AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ by
    have hcoeff := congrArg (fun p : Polynomial ℂ ↦ p.coeff n) hcp_c
    simp only [Polynomial.coeff_map] at hcoeff
    exact Complex.ofReal_injective hcoeff

end SpectrumClassification

end Papers.arxiv_2308_06124
