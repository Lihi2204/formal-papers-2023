module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Belousov, S. Derkachov, S. Kharchev, S.
   Khoroshkin, "Hypergeometric identities related to Ruijsenaars systems", arXiv:2303.07350,
   https://arxiv.org/abs/2303.07350, DOI: https://doi.org/10.1016/j.jalgebra.2023.09.033.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/-
Copyright (c) 2026 The Formal Papers contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2303_07350.Combinatorics
public import Papers.arxiv_2303_07350.SymmetricQPochhammer

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Elliptic Hypergeometric Sums, Quasi-Periodicity, and Diagonal Residue Cancellation

Foundational definitions, symmetries, quasi-periodicity, holomorphic vanishing on
`ℂ \ {0}`, and diagonal residue cancellation for the elliptic hypergeometric
identity in N. Belousov, S. Derkachov, S. Kharchev, and S. Khoroshkin,
*Hypergeometric identities related to Ruijsenaars systems* (`arXiv:2303.07350`, Section 3,
Comment 2).

## Main declarations

* `ellTermU`, `ellTermV`, `ellSumU`, `ellSumV`, `ellDiffW` and `_def` lemmas.
* `ellTermU_inv_swap`, `ellTermV_inv_swap`, `ellSumU_inv_swap`, `ellSumV_inv_swap`,
  `ellDiffW_inv_swap`, `ellTermU_comp_perm`, `ellTermV_comp_perm`, `ellSumU_comp_perm`,
  `ellSumV_comp_perm`, `ellDiffW_comp_perm`: inversion-swap and permutation symmetries.
* `ellSumU_zero_right`, `ellSumV_zero_right`, `ellDiffW_zero_right`, `ellSumU_zero_left_succ`,
  `ellSumV_zero_left_succ`, `ellDiffW_zero_left_succ`: base cases at `K = 0` and `n = 0`.
* `ellTermU_vanish_plane`, `ellTermV_vanish_plane`, `ellSumU_vanish_plane`,
  `ellSumV_vanish_plane`, `ellDiffW_vanish_plane`: plane vanishing.
* `ellTermU_mul_p_u`, `ellTermV_mul_p_u`, `ellSumU_mul_p_u`, `ellSumV_mul_p_u`,
  `ellDiffW_mul_p_u`, `ellTermU_mul_p_v`, `ellTermV_mul_p_v`, `ellSumU_mul_p_v`,
  `ellSumV_mul_p_v`, `ellDiffW_mul_p_v`, `ellSumU_zpow_p_u`, `ellSumV_zpow_p_u`,
  `ellDiffW_zpow_p_u`, `ellSumU_zpow_p_v`, `ellSumV_zpow_p_v`, `ellDiffW_zpow_p_v`:
  quasi-periodicity.
* `elliptic_vanish_of_quasiperiodic`: vanishing of holomorphic quasi-periodic functions on `ℂ\{0}`.
* `ellTermU_analyticAt_of_ne`, `ellTermV_analyticAt_of_ne`,
  `ellTermU_paired_analyticAt_extension`, `ellSumU_analyticAt_extension_diag`,
  `ellSumV_analyticAt_extension_diag`, `ell_lemmap1_residue_u`, `ell_lemmap1_residue_v`:
  analyticity and elliptic diagonal residue cancellation.

## Source correspondence

Source file: `main.tex`: `\label{A6}`,
`\label{lemmap1}` (elliptic analog).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset Topology
open Complex Filter Metric

namespace Papers.arxiv_2303_07350

/-! ### Elliptic summands and sums -/

/-- The `k`-th summand of the LHS of the elliptic hypergeometric identity. -/
noncomputable def ellTermU (p q t : ℂ) {n : ℕ} (u v : Fin n → ℂ) (k : Fin n → ℕ) : ℂ :=
  (∏ i : Fin n, ellipticQPochhammer (q * t) p q (k i) / ellipticQPochhammer q p q (k i)) *
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
      ellipticQPochhammer (t⁻¹ * q ^ (-(k j : ℤ)) * (u i / u j)) p q (k i) /
        ellipticQPochhammer (q ^ (-(k j : ℤ)) * (u i / u j)) p q (k i)) *
    ∏ a : Fin n, ∏ j : Fin n,
      ellipticQPochhammer (t * (u j / v a)) p q (k j) / ellipticQPochhammer (u j / v a) p q (k j)
/-- Definitional unfolding of `Papers.arxiv_2303_07350.ellTermU`. -/
theorem ellTermU_def (p q t : ℂ) {n : ℕ} (u v : Fin n → ℂ) (k : Fin n → ℕ) :
    ellTermU p q t u v k =
      (∏ i : Fin n, ellipticQPochhammer (q * t) p q (k i) / ellipticQPochhammer q p q (k i)) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
          ellipticQPochhammer (t⁻¹ * q ^ (-(k j : ℤ)) * (u i / u j)) p q (k i) /
            ellipticQPochhammer (q ^ (-(k j : ℤ)) * (u i / u j)) p q (k i)) *
        ∏ a : Fin n, ∏ j : Fin n,
          ellipticQPochhammer (t * (u j / v a)) p q (k j) /
            ellipticQPochhammer (u j / v a) p q (k j) := rfl
/-- The `k`-th summand of the RHS of the elliptic hypergeometric identity. -/
noncomputable def ellTermV (p q t : ℂ) {n : ℕ} (u v : Fin n → ℂ) (k : Fin n → ℕ) : ℂ :=
  (∏ a : Fin n, ellipticQPochhammer (q * t) p q (k a) / ellipticQPochhammer q p q (k a)) *
    (∏ a : Fin n, ∏ b ∈ Finset.univ.erase a,
      ellipticQPochhammer (t⁻¹ * q ^ (-(k a : ℤ)) * (v a / v b)) p q (k b) /
        ellipticQPochhammer (q ^ (-(k a : ℤ)) * (v a / v b)) p q (k b)) *
    ∏ a : Fin n, ∏ j : Fin n,
      ellipticQPochhammer (t * (u j / v a)) p q (k a) / ellipticQPochhammer (u j / v a) p q (k a)
/-- Definitional unfolding of `Papers.arxiv_2303_07350.ellTermV`. -/
theorem ellTermV_def (p q t : ℂ) {n : ℕ} (u v : Fin n → ℂ) (k : Fin n → ℕ) :
    ellTermV p q t u v k =
      (∏ a : Fin n, ellipticQPochhammer (q * t) p q (k a) / ellipticQPochhammer q p q (k a)) *
        (∏ a : Fin n, ∏ b ∈ Finset.univ.erase a,
          ellipticQPochhammer (t⁻¹ * q ^ (-(k a : ℤ)) * (v a / v b)) p q (k b) /
            ellipticQPochhammer (q ^ (-(k a : ℤ)) * (v a / v b)) p q (k b)) *
        ∏ a : Fin n, ∏ j : Fin n,
          ellipticQPochhammer (t * (u j / v a)) p q (k a) /
            ellipticQPochhammer (u j / v a) p q (k a) := rfl
/-- Left-hand side sum of the elliptic hypergeometric identity. -/
noncomputable def ellSumU (p q t : ℂ) (n K : ℕ) (u v : Fin n → ℂ) : ℂ :=
  ∑ k ∈ weakCompositions n K, ellTermU p q t u v k
/-- Definitional unfolding of `Papers.arxiv_2303_07350.ellSumU`. -/
theorem ellSumU_def (p q t : ℂ) (n K : ℕ) (u v : Fin n → ℂ) :
    ellSumU p q t n K u v = ∑ k ∈ weakCompositions n K, ellTermU p q t u v k := rfl
/-- Right-hand side sum of the elliptic hypergeometric identity. -/
noncomputable def ellSumV (p q t : ℂ) (n K : ℕ) (u v : Fin n → ℂ) : ℂ :=
  ∑ k ∈ weakCompositions n K, ellTermV p q t u v k
/-- Definitional unfolding of `Papers.arxiv_2303_07350.ellSumV`. -/
theorem ellSumV_def (p q t : ℂ) (n K : ℕ) (u v : Fin n → ℂ) :
    ellSumV p q t n K u v = ∑ k ∈ weakCompositions n K, ellTermV p q t u v k := rfl
/-- Difference `W_K(u; v) = ellSumU - ellSumV` between the two sides of `\label{A6}`. -/
noncomputable def ellDiffW (p q t : ℂ) (n K : ℕ) (u v : Fin n → ℂ) : ℂ :=
  ellSumU p q t n K u v - ellSumV p q t n K u v
/-- Definitional unfolding of `Papers.arxiv_2303_07350.ellDiffW`. -/
theorem ellDiffW_def (p q t : ℂ) (n K : ℕ) (u v : Fin n → ℂ) :
    ellDiffW p q t n K u v = ellSumU p q t n K u v - ellSumV p q t n K u v := rfl

/-! ### Symmetries, base cases, and plane vanishing -/

private theorem prod_erase_comm {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin n → Fin n → M) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, f i j) =
      ∏ j : Fin n, ∏ i ∈ Finset.univ.erase j, f i j := by
  have h1 : ∀ (i : Fin n) (g : Fin n → M),
      (∏ j ∈ Finset.univ.erase i, g j) = ∏ j : Fin n, if j = i then 1 else g j := fun i g ↦ by
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ if j = i then 1 else g j) (Finset.mem_univ i)]
    simp only [↓reduceIte, one_mul]
    exact (Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]).symm
  simp_rw [h1]; trans ∏ j : Fin n, ∏ i : Fin n, if j = i then 1 else f i j
  · exact Finset.prod_comm
  · exact Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i _ ↦ by
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]

/-- The involution `u i ↦ (v i)⁻¹`, `v a ↦ (u a)⁻¹` sends `ellTermU` to `ellTermV`. -/
theorem ellTermU_inv_swap (p q t : ℂ) {n : ℕ} (u v : Fin n → ℂ) (k : Fin n → ℕ) :
    ellTermU p q t (fun i ↦ (v i)⁻¹) (fun a ↦ (u a)⁻¹) k = ellTermV p q t u v k := by
  rw [ellTermU_def, ellTermV_def]; congr 1
  · congr 1; rw [prod_erase_comm]
    exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by rw [inv_div_inv]
  · rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by rw [inv_div_inv]
/-- The involution `u i ↦ (v i)⁻¹`, `v a ↦ (u a)⁻¹` sends `ellTermV` to `ellTermU`. -/
theorem ellTermV_inv_swap (p q t : ℂ) {n : ℕ} (u v : Fin n → ℂ) (k : Fin n → ℕ) :
    ellTermV p q t (fun i ↦ (v i)⁻¹) (fun a ↦ (u a)⁻¹) k = ellTermU p q t u v k := by
  simpa only [inv_inv] using (ellTermU_inv_swap p q t (fun i ↦ (v i)⁻¹) (fun a ↦ (u a)⁻¹) k).symm
/-- The involution `u i ↦ (v i)⁻¹`, `v a ↦ (u a)⁻¹` sends `ellSumU` to `ellSumV`. -/
theorem ellSumU_inv_swap (p q t : ℂ) (n K : ℕ) (u v : Fin n → ℂ) :
    ellSumU p q t n K (fun i ↦ (v i)⁻¹) (fun a ↦ (u a)⁻¹) = ellSumV p q t n K u v :=
  Finset.sum_congr rfl fun k _ ↦ ellTermU_inv_swap p q t u v k
/-- The involution `u i ↦ (v i)⁻¹`, `v a ↦ (u a)⁻¹` sends `ellSumV` to `ellSumU`. -/
theorem ellSumV_inv_swap (p q t : ℂ) (n K : ℕ) (u v : Fin n → ℂ) :
    ellSumV p q t n K (fun i ↦ (v i)⁻¹) (fun a ↦ (u a)⁻¹) = ellSumU p q t n K u v :=
  Finset.sum_congr rfl fun k _ ↦ ellTermV_inv_swap p q t u v k
/-- The involution `u i ↦ (v i)⁻¹`, `v a ↦ (u a)⁻¹` negates `ellDiffW`. -/
theorem ellDiffW_inv_swap (p q t : ℂ) (n K : ℕ) (u v : Fin n → ℂ) :
    ellDiffW p q t n K (fun i ↦ (v i)⁻¹) (fun a ↦ (u a)⁻¹) = -ellDiffW p q t n K u v := by
  rw [ellDiffW_def, ellDiffW_def, ellSumU_inv_swap, ellSumV_inv_swap, neg_sub]

/-- Permuting `u` by `σ` and `v` by `τ` while permuting `k` by `σ` leaves `ellTermU` invariant. -/
theorem ellTermU_comp_perm (p q t : ℂ) {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (u v : Fin n → ℂ)
    (k : Fin n → ℕ) : ellTermU p q t (u ∘ σ) (v ∘ τ) (k ∘ σ) = ellTermU p q t u v k := by
  rw [ellTermU_def, ellTermU_def]; congr 1
  · congr 1
    · exact Fintype.prod_equiv σ _ _ fun _ ↦ rfl
    · refine Fintype.prod_equiv σ _ _ fun i ↦ Finset.prod_bij (fun j _ ↦ σ j) ?_
        (fun _ _ _ _ h ↦ σ.injective h) ?_ (fun _ _ ↦ rfl)
      · intro j hj; rw [Finset.mem_erase] at hj ⊢
        exact ⟨fun h ↦ hj.1 (σ.injective h), Finset.mem_univ _⟩
      · intro j hj; rw [Finset.mem_erase] at hj
        exact ⟨σ.symm j, Finset.mem_erase.mpr
          ⟨fun h ↦ hj.1 (by simpa using congrArg σ h), Finset.mem_univ _⟩, by simp⟩
  · exact Fintype.prod_equiv τ _ _ fun _ ↦ Fintype.prod_equiv σ _ _ fun _ ↦ rfl
/-- Permuting `u` by `σ` and `v` by `τ` while permuting `k` by `τ` leaves `ellTermV` invariant. -/
theorem ellTermV_comp_perm (p q t : ℂ) {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (u v : Fin n → ℂ)
    (k : Fin n → ℕ) : ellTermV p q t (u ∘ σ) (v ∘ τ) (k ∘ τ) = ellTermV p q t u v k := by
  rw [← ellTermU_inv_swap, ← ellTermU_inv_swap]; simpa only [Function.comp_def] using
    ellTermU_comp_perm p q t τ σ (fun i ↦ (v i)⁻¹) (fun a ↦ (u a)⁻¹) k

/-- Symmetry of `ellSumU` under permutations of `u` and `v`. -/
theorem ellSumU_comp_perm (p q t : ℂ) (n K : ℕ) (σ τ : Equiv.Perm (Fin n)) (u v : Fin n → ℂ) :
    ellSumU p q t n K (u ∘ σ) (v ∘ τ) = ellSumU p q t n K u v := by
  rw [ellSumU_def, ellSumU_def, ← sum_weakCompositions_comp_perm n K σ]
  exact Finset.sum_congr rfl fun k _ ↦ ellTermU_comp_perm p q t σ τ u v k
/-- Symmetry of `ellSumV` under permutations of `u` and `v`. -/
theorem ellSumV_comp_perm (p q t : ℂ) (n K : ℕ) (σ τ : Equiv.Perm (Fin n)) (u v : Fin n → ℂ) :
    ellSumV p q t n K (u ∘ σ) (v ∘ τ) = ellSumV p q t n K u v := by
  rw [ellSumV_def, ellSumV_def, ← sum_weakCompositions_comp_perm n K τ]
  exact Finset.sum_congr rfl fun k _ ↦ ellTermV_comp_perm p q t σ τ u v k
/-- Symmetry of `ellDiffW` under permutations of `u` and `v`. -/
theorem ellDiffW_comp_perm (p q t : ℂ) (n K : ℕ) (σ τ : Equiv.Perm (Fin n)) (u v : Fin n → ℂ) :
    ellDiffW p q t n K (u ∘ σ) (v ∘ τ) = ellDiffW p q t n K u v := by
  rw [ellDiffW_def, ellDiffW_def, ellSumU_comp_perm, ellSumV_comp_perm]

/-- At `K = 0`, `ellSumU` equals `1`. -/
@[simp] theorem ellSumU_zero_right (p q t : ℂ) (n : ℕ) (u v : Fin n → ℂ) :
    ellSumU p q t n 0 u v = 1 := by simp [ellSumU_def, ellTermU_def]
/-- At `K = 0`, `ellSumV` equals `1`. -/
@[simp] theorem ellSumV_zero_right (p q t : ℂ) (n : ℕ) (u v : Fin n → ℂ) :
    ellSumV p q t n 0 u v = 1 := by simp [ellSumV_def, ellTermV_def]
/-- At `K = 0`, `ellDiffW` equals `0`. -/
@[simp] theorem ellDiffW_zero_right (p q t : ℂ) (n : ℕ) (u v : Fin n → ℂ) :
    ellDiffW p q t n 0 u v = 0 := by simp [ellDiffW_def]
/-- At `n = 0` and `K + 1`, `ellSumU` equals `0`. -/
@[simp] theorem ellSumU_zero_left_succ (p q t : ℂ) (K : ℕ) (u v : Fin 0 → ℂ) :
    ellSumU p q t 0 (K + 1) u v = 0 := by simp [ellSumU_def]
/-- At `n = 0` and `K + 1`, `ellSumV` equals `0`. -/
@[simp] theorem ellSumV_zero_left_succ (p q t : ℂ) (K : ℕ) (u v : Fin 0 → ℂ) :
    ellSumV p q t 0 (K + 1) u v = 0 := by simp [ellSumV_def]
/-- At `n = 0` and `K + 1`, `ellDiffW` equals `0`. -/
@[simp] theorem ellDiffW_zero_left_succ (p q t : ℂ) (K : ℕ) (u v : Fin 0 → ℂ) :
    ellDiffW p q t 0 (K + 1) u v = 0 := by simp [ellDiffW_def]

private theorem vanish_plane_aux {p q t : ℂ} (ht : t ≠ 0) {n K : ℕ} (hK : 1 ≤ K)
    {u v : Fin n → ℂ} (hv : ∀ a, v a ≠ 0) (huv : ∀ i, u i = t⁻¹ * v i)
    {k : Fin n → ℕ} (hk : k ∈ weakCompositions n K) :
    ∃ j₀ : Fin n, ellipticQPochhammer (t * (u j₀ / v j₀)) p q (k j₀) /
        ellipticQPochhammer (u j₀ / v j₀) p q (k j₀) = 0 := by
  rw [mem_weakCompositions] at hk
  have hne0 : ∃ j : Fin n, 0 < k j := by
    by_contra h; push Not at h
    have h0 : ∑ i, k i = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (h i); omega
  obtain ⟨j₀, hj₀⟩ := hne0; obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj₀.ne'
  refine ⟨j₀, ?_⟩
  rw [show t * (u j₀ / v j₀) = 1 by rw [huv j₀]; field_simp [ht, hv j₀],
    hm, ellipticQPochhammer_succ_left, TauCeti.qTheta_one, zero_mul, zero_div]
/-- Vanishing of `ellTermU` on `u i = t⁻¹ * v i` for `1 ≤ K`, `t ≠ 0`, `v a ≠ 0`. -/
theorem ellTermU_vanish_plane {p q t : ℂ} (ht : t ≠ 0) {n K : ℕ} (hK : 1 ≤ K)
    {u v : Fin n → ℂ} (hv : ∀ a, v a ≠ 0) (huv : ∀ i, u i = t⁻¹ * v i)
    {k : Fin n → ℕ} (hk : k ∈ weakCompositions n K) : ellTermU p q t u v k = 0 := by
  obtain ⟨j₀, hfac⟩ := vanish_plane_aux (p := p) (q := q) ht hK hv huv hk
  have hp : (∏ a : Fin n, ∏ j : Fin n, ellipticQPochhammer (t * (u j / v a)) p q (k j) /
      ellipticQPochhammer (u j / v a) p q (k j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j₀) (Finset.prod_eq_zero (Finset.mem_univ j₀) hfac)
  rw [ellTermU_def, hp, mul_zero]
/-- Vanishing of `ellTermV` on `u i = t⁻¹ * v i` for `1 ≤ K`, `t ≠ 0`, `v a ≠ 0`. -/
theorem ellTermV_vanish_plane {p q t : ℂ} (ht : t ≠ 0) {n K : ℕ} (hK : 1 ≤ K)
    {u v : Fin n → ℂ} (hv : ∀ a, v a ≠ 0) (huv : ∀ i, u i = t⁻¹ * v i)
    {k : Fin n → ℕ} (hk : k ∈ weakCompositions n K) : ellTermV p q t u v k = 0 := by
  obtain ⟨a₀, hfac⟩ := vanish_plane_aux (p := p) (q := q) ht hK hv huv hk
  have hp : (∏ a : Fin n, ∏ j : Fin n, ellipticQPochhammer (t * (u j / v a)) p q (k a) /
      ellipticQPochhammer (u j / v a) p q (k a)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ a₀) (Finset.prod_eq_zero (Finset.mem_univ a₀) hfac)
  rw [ellTermV_def, hp, mul_zero]
/-- Vanishing of `ellSumU` on the plane `u i = t⁻¹ * v i` for `1 ≤ K`. -/
theorem ellSumU_vanish_plane {p q t : ℂ} (ht : t ≠ 0) {n K : ℕ} (hK : 1 ≤ K)
    {u v : Fin n → ℂ} (hv : ∀ a, v a ≠ 0) (huv : ∀ i, u i = t⁻¹ * v i) :
    ellSumU p q t n K u v = 0 := Finset.sum_eq_zero fun _ hk ↦ ellTermU_vanish_plane ht hK hv huv hk
/-- Vanishing of `ellSumV` on the plane `u i = t⁻¹ * v i` for `1 ≤ K`. -/
theorem ellSumV_vanish_plane {p q t : ℂ} (ht : t ≠ 0) {n K : ℕ} (hK : 1 ≤ K)
    {u v : Fin n → ℂ} (hv : ∀ a, v a ≠ 0) (huv : ∀ i, u i = t⁻¹ * v i) :
    ellSumV p q t n K u v = 0 := Finset.sum_eq_zero fun _ hk ↦ ellTermV_vanish_plane ht hK hv huv hk
/-- Vanishing of `ellDiffW` on the plane `u i = t⁻¹ * v i` for `1 ≤ K`. -/
theorem ellDiffW_vanish_plane {p q t : ℂ} (ht : t ≠ 0) {n K : ℕ} (hK : 1 ≤ K)
    {u v : Fin n → ℂ} (hv : ∀ a, v a ≠ 0) (huv : ∀ i, u i = t⁻¹ * v i) :
    ellDiffW p q t n K u v = 0 := by
  rw [ellDiffW_def, ellSumU_vanish_plane ht hK hv huv, ellSumV_vanish_plane ht hK hv huv, sub_self]

/-! ### Quasi-periodicity -/

private theorem ellPoch_ratio_mul_p (a z p q : ℂ) (hp : ‖p‖ < 1) (hp₀ : p ≠ 0) (hq : q ≠ 0)
    (ha : a ≠ 0) (hz : z ≠ 0) (k : ℕ) :
    ellipticQPochhammer (p * (a * z)) p q k / ellipticQPochhammer (p * z) p q k =
      a⁻¹ ^ k * (ellipticQPochhammer (a * z) p q k / ellipticQPochhammer z p q k) := by
  rw [ellipticQPochhammer_mul_p hp hp₀ hq (mul_ne_zero ha hz) k,
    ellipticQPochhammer_mul_p hp hp₀ hq hz k]
  have hc : (-1 : ℂ) ^ k * z⁻¹ ^ k * q⁻¹ ^ (k * (k - 1) / 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero k (inv_ne_zero hz))) (pow_ne_zero _ (inv_ne_zero hq))
  rw [mul_inv, mul_pow, show (-1 : ℂ) ^ k * (a⁻¹ ^ k * z⁻¹ ^ k) * q⁻¹ ^ (k * (k - 1) / 2) *
      ellipticQPochhammer (a * z) p q k = ((-1 : ℂ) ^ k * z⁻¹ ^ k * q⁻¹ ^ (k * (k - 1) / 2)) *
        (a⁻¹ ^ k * ellipticQPochhammer (a * z) p q k) by ring,
    mul_div_mul_left _ _ hc, mul_div_assoc']
private theorem ellPoch_ratio_inv_mul_p (a z p q : ℂ) (hp : ‖p‖ < 1) (hp₀ : p ≠ 0) (hq : q ≠ 0)
    (ha : a ≠ 0) (hz : z ≠ 0) (k : ℕ) :
    ellipticQPochhammer (p⁻¹ * (a * z)) p q k / ellipticQPochhammer (p⁻¹ * z) p q k =
      a ^ k * (ellipticQPochhammer (a * z) p q k / ellipticQPochhammer z p q k) := by
  have h := ellPoch_ratio_mul_p a (p⁻¹ * z) p q hp hp₀ hq ha (mul_ne_zero (inv_ne_zero hp₀) hz) k
  rw [show p * (a * (p⁻¹ * z)) = a * z by field_simp [hp₀],
    show p * (p⁻¹ * z) = z by field_simp [hp₀],
    show a * (p⁻¹ * z) = p⁻¹ * (a * z) by ring] at h
  calc ellipticQPochhammer (p⁻¹ * (a * z)) p q k / ellipticQPochhammer (p⁻¹ * z) p q k
      = (a ^ k * a⁻¹ ^ k) * (ellipticQPochhammer (p⁻¹ * (a * z)) p q k /
          ellipticQPochhammer (p⁻¹ * z) p q k) := by
          rw [← mul_pow, mul_inv_cancel₀ ha, one_pow, one_mul]
    _ = a ^ k * (a⁻¹ ^ k * (ellipticQPochhammer (p⁻¹ * (a * z)) p q k /
          ellipticQPochhammer (p⁻¹ * z) p q k)) := by ring
    _ = _ := by rw [← h]
private theorem prod_zpow_neg {ι : Type*} {t : ℂ} (ht : t ≠ 0) (s : Finset ι) (f : ι → ℕ) :
    (∏ i ∈ s, t ^ (-(f i : ℤ))) = t ^ (-∑ i ∈ s, (f i : ℤ)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, neg_add, zpow_add₀ ht]

/-- Quasi-periodicity of `ellTermU` under `u i₀ ↦ p * u i₀`. -/
theorem ellTermU_mul_p_u {p q t : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0)
    {n K : ℕ} {u v : Fin n → ℂ} (hu : ∀ i, u i ≠ 0) (hv : ∀ a, v a ≠ 0)
    {k : Fin n → ℕ} (hk : k ∈ weakCompositions n K) (i₀ : Fin n) :
    ellTermU p q t (Function.update u i₀ (p * u i₀)) v k =
      t ^ (-(K : ℤ)) * ellTermU p q t u v k := by
  rw [mem_weakCompositions] at hk; let u' := Function.update u i₀ (p * u i₀)
  let g : (Fin n → ℂ) → Fin n → Fin n → ℂ := fun w i j ↦
    ellipticQPochhammer (t⁻¹ * q ^ (-(k j : ℤ)) * (w i / w j)) p q (k i) /
      ellipticQPochhammer (q ^ (-(k j : ℤ)) * (w i / w j)) p q (k i)
  let h : (Fin n → ℂ) → Fin n → Fin n → ℂ := fun w a j ↦
    ellipticQPochhammer (t * (w j / v a)) p q (k j) / ellipticQPochhammer (w j / v a) p q (k j)
  have hi₀ : (∏ j ∈ Finset.univ.erase i₀, g u' i₀ j) =
      t ^ ((k i₀ : ℤ) * ((n : ℤ) - 1)) * ∏ j ∈ Finset.univ.erase i₀, g u i₀ j := by
    have ht' : ∀ j ∈ Finset.univ.erase i₀, g u' i₀ j = t ^ (k i₀ : ℤ) * g u i₀ j := fun j hj ↦ by
      have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      have hrat := ellPoch_ratio_mul_p t⁻¹ (q ^ (-(k j : ℤ)) * (u i₀ / u j)) p q hp hp₀ hq
        (inv_ne_zero ht) (mul_ne_zero (zpow_ne_zero _ hq) (div_ne_zero (hu i₀) (hu j))) (k i₀)
      simp only [g, u', Function.update_self, Function.update_of_ne hne]
      rw [show p * u i₀ / u j = p * (u i₀ / u j) by ring,
        show t⁻¹ * q ^ (-(k j : ℤ)) * (p * (u i₀ / u j)) =
          p * (t⁻¹ * (q ^ (-(k j : ℤ)) * (u i₀ / u j))) by ring,
        show q ^ (-(k j : ℤ)) * (p * (u i₀ / u j)) =
          p * (q ^ (-(k j : ℤ)) * (u i₀ / u j)) by ring, hrat, inv_inv, zpow_natCast]; ring_nf
    rw [Finset.prod_congr rfl ht', Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
      ← zpow_natCast, ← zpow_mul, show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by have := Fin.pos i₀; omega]
  have hrest : (∏ i ∈ Finset.univ.erase i₀, ∏ j ∈ Finset.univ.erase i, g u' i j) =
      t ^ (-∑ i ∈ Finset.univ.erase i₀, (k i : ℤ)) *
        ∏ i ∈ Finset.univ.erase i₀, ∏ j ∈ Finset.univ.erase i, g u i j := by
    have hrow : ∀ i ∈ Finset.univ.erase i₀, (∏ j ∈ Finset.univ.erase i, g u' i j) =
        t ^ (-(k i : ℤ)) * ∏ j ∈ Finset.univ.erase i, g u i j := fun i hi ↦ by
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      have hm : i₀ ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hm,
        ← Finset.mul_prod_erase (Finset.univ.erase i) _ hm]
      have hg0 : g u' i i₀ = t ^ (-(k i : ℤ)) * g u i i₀ := by
        have hrat := ellPoch_ratio_inv_mul_p t⁻¹ (q ^ (-(k i₀ : ℤ)) * (u i / u i₀)) p q hp hp₀ hq
          (inv_ne_zero ht) (mul_ne_zero (zpow_ne_zero _ hq) (div_ne_zero (hu i) (hu i₀))) (k i)
        simp only [g, u', Function.update_of_ne hne, Function.update_self]
        rw [show u i / (p * u i₀) = p⁻¹ * (u i / u i₀) by field_simp [hp₀, hu i₀],
          show t⁻¹ * q ^ (-(k i₀ : ℤ)) * (p⁻¹ * (u i / u i₀)) =
            p⁻¹ * (t⁻¹ * (q ^ (-(k i₀ : ℤ)) * (u i / u i₀))) by ring,
          show q ^ (-(k i₀ : ℤ)) * (p⁻¹ * (u i / u i₀)) =
            p⁻¹ * (q ^ (-(k i₀ : ℤ)) * (u i / u i₀)) by ring,
          hrat, inv_pow, ← zpow_natCast, ← zpow_neg]; ring_nf
      have hr : (∏ j ∈ (Finset.univ.erase i).erase i₀, g u' i j) =
          ∏ j ∈ (Finset.univ.erase i).erase i₀, g u i j := Finset.prod_congr rfl fun j hj ↦ by
        simp [g, u', Function.update_of_ne hne, Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [hg0, hr, mul_assoc]
    rw [Finset.prod_congr rfl hrow, Finset.prod_mul_distrib, prod_zpow_neg ht]
  have hmid : (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, g u' i j) =
      t ^ ((k i₀ : ℤ) * ((n : ℤ) - 1) - ∑ i ∈ Finset.univ.erase i₀, (k i : ℤ)) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, g u i j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hi₀, hrest,
      show (k i₀ : ℤ) * ((n : ℤ) - 1) - ∑ i ∈ Finset.univ.erase i₀, (k i : ℤ) =
        (k i₀ : ℤ) * ((n : ℤ) - 1) + -∑ i ∈ Finset.univ.erase i₀, (k i : ℤ) by ring,
      zpow_add₀ ht]; ring
  have hright : (∏ a : Fin n, ∏ j : Fin n, h u' a j) =
      t ^ (-((n : ℤ) * (k i₀ : ℤ))) * ∏ a : Fin n, ∏ j : Fin n, h u a j := by
    have hrow : ∀ a ∈ (Finset.univ : Finset (Fin n)),
        (∏ j : Fin n, h u' a j) = t ^ (-(k i₀ : ℤ)) * ∏ j : Fin n, h u a j := fun a _ ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hh0 : h u' a i₀ = t ^ (-(k i₀ : ℤ)) * h u a i₀ := by
        have hrat := ellPoch_ratio_mul_p t (u i₀ / v a) p q hp hp₀ hq ht
          (div_ne_zero (hu i₀) (hv a)) (k i₀)
        simp only [h, u', Function.update_self]
        rw [show p * u i₀ / v a = p * (u i₀ / v a) by ring,
          show t * (p * (u i₀ / v a)) = p * (t * (u i₀ / v a)) by ring, hrat, inv_pow,
          ← zpow_natCast, ← zpow_neg]
      have hr : (∏ j ∈ Finset.univ.erase i₀, h u' a j) =
          ∏ j ∈ Finset.univ.erase i₀, h u a j := Finset.prod_congr rfl fun j hj ↦ by
        simp [h, u', Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [hh0, hr, mul_assoc]
    rw [Finset.prod_congr rfl hrow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← zpow_natCast, ← zpow_mul]; congr 2; ring
  have hexp : ((k i₀ : ℤ) * ((n : ℤ) - 1) - ∑ i ∈ Finset.univ.erase i₀, (k i : ℤ)) +
      -((n : ℤ) * (k i₀ : ℤ)) = -(K : ℤ) := by
    have hnat := Finset.add_sum_erase Finset.univ k (Finset.mem_univ i₀)
    have hsum : (k i₀ : ℤ) + ∑ i ∈ Finset.univ.erase i₀, (k i : ℤ) = (K : ℤ) := by
      rw [hk] at hnat; exact_mod_cast hnat
    linarith
  change _ * (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, g u' i j) *
      (∏ a : Fin n, ∏ j : Fin n, h u' a j) = t ^ (-(K : ℤ)) *
    (_ * (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, g u i j) * (∏ a : Fin n, ∏ j : Fin n, h u a j))
  rw [hmid, hright, ← hexp, zpow_add₀ ht]; ring

/-- Quasi-periodicity of `ellTermV` under `u i₀ ↦ p * u i₀`. -/
theorem ellTermV_mul_p_u {p q t : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0)
    {n K : ℕ} {u v : Fin n → ℂ} (hu : ∀ i, u i ≠ 0) (hv : ∀ a, v a ≠ 0)
    {k : Fin n → ℕ} (hk : k ∈ weakCompositions n K) (i₀ : Fin n) :
    ellTermV p q t (Function.update u i₀ (p * u i₀)) v k =
      t ^ (-(K : ℤ)) * ellTermV p q t u v k := by
  rw [mem_weakCompositions] at hk; rw [ellTermV_def, ellTermV_def]
  have hrow : ∀ a ∈ (Finset.univ : Finset (Fin n)),
      (∏ j : Fin n, ellipticQPochhammer (t * (Function.update u i₀ (p * u i₀) j / v a)) p q (k a) /
          ellipticQPochhammer (Function.update u i₀ (p * u i₀) j / v a) p q (k a)) =
      t ^ (-(k a : ℤ)) * ∏ j : Fin n, ellipticQPochhammer (t * (u j / v a)) p q (k a) /
          ellipticQPochhammer (u j / v a) p q (k a) := fun a _ ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hh0 : ellipticQPochhammer (t * (Function.update u i₀ (p * u i₀) i₀ / v a)) p q (k a) /
          ellipticQPochhammer (Function.update u i₀ (p * u i₀) i₀ / v a) p q (k a) =
        t ^ (-(k a : ℤ)) * (ellipticQPochhammer (t * (u i₀ / v a)) p q (k a) /
          ellipticQPochhammer (u i₀ / v a) p q (k a)) := by
      simp only [Function.update_self]
      have hrat := ellPoch_ratio_mul_p t (u i₀ / v a) p q hp hp₀ hq ht
        (div_ne_zero (hu i₀) (hv a)) (k a)
      rw [show p * u i₀ / v a = p * (u i₀ / v a) by ring,
        show t * (p * (u i₀ / v a)) = p * (t * (u i₀ / v a)) by ring, hrat, inv_pow,
        ← zpow_natCast, ← zpow_neg]
    have hr : (∏ j ∈ Finset.univ.erase i₀,
          ellipticQPochhammer (t * (Function.update u i₀ (p * u i₀) j / v a)) p q (k a) /
            ellipticQPochhammer (Function.update u i₀ (p * u i₀) j / v a) p q (k a)) =
        ∏ j ∈ Finset.univ.erase i₀, ellipticQPochhammer (t * (u j / v a)) p q (k a) /
          ellipticQPochhammer (u j / v a) p q (k a) := Finset.prod_congr rfl fun j hj ↦ by
      simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hh0, hr, mul_assoc]
  rw [Finset.prod_congr rfl hrow, Finset.prod_mul_distrib, prod_zpow_neg ht,
    show ∑ a : Fin n, (k a : ℤ) = (K : ℤ) by exact_mod_cast hk]; ring

/-- Quasi-periodicity of `ellSumU` under `u i₀ ↦ p * u i₀`. -/
theorem ellSumU_mul_p_u {p q t : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0)
    {n K : ℕ} {u v : Fin n → ℂ} (hu : ∀ i, u i ≠ 0) (hv : ∀ a, v a ≠ 0) (i₀ : Fin n) :
    ellSumU p q t n K (Function.update u i₀ (p * u i₀)) v =
      t ^ (-(K : ℤ)) * ellSumU p q t n K u v := by
  simp only [ellSumU_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk ↦ ellTermU_mul_p_u hp hp₀ hq ht hu hv hk i₀
/-- Quasi-periodicity of `ellSumV` under `u i₀ ↦ p * u i₀`. -/
theorem ellSumV_mul_p_u {p q t : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0)
    {n K : ℕ} {u v : Fin n → ℂ} (hu : ∀ i, u i ≠ 0) (hv : ∀ a, v a ≠ 0) (i₀ : Fin n) :
    ellSumV p q t n K (Function.update u i₀ (p * u i₀)) v =
      t ^ (-(K : ℤ)) * ellSumV p q t n K u v := by
  simp only [ellSumV_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk ↦ ellTermV_mul_p_u hp hp₀ hq ht hu hv hk i₀
/-- Quasi-periodicity of `ellDiffW` under `u i₀ ↦ p * u i₀`. -/
theorem ellDiffW_mul_p_u {p q t : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0)
    {n K : ℕ} {u v : Fin n → ℂ} (hu : ∀ i, u i ≠ 0) (hv : ∀ a, v a ≠ 0) (i₀ : Fin n) :
    ellDiffW p q t n K (Function.update u i₀ (p * u i₀)) v =
      t ^ (-(K : ℤ)) * ellDiffW p q t n K u v := by
  rw [ellDiffW_def, ellDiffW_def, ellSumU_mul_p_u hp hp₀ hq ht hu hv i₀,
    ellSumV_mul_p_u hp hp₀ hq ht hu hv i₀, mul_sub]

private theorem mul_p_v_of_mul_p_u {n K : ℕ} (F G : (Fin n → ℂ) → (Fin n → ℂ) → ℂ)
    {p t : ℂ} (hp₀ : p ≠ 0) (ht : t ≠ 0) {u v : Fin n → ℂ} (hu : ∀ i, u i ≠ 0)
    (hv : ∀ a, v a ≠ 0) (a₀ : Fin n)
    (hswap : ∀ u' v', F u' v' = G (fun i ↦ (v' i)⁻¹) (fun a ↦ (u' a)⁻¹))
    (hG : ∀ w z, (∀ i, w i ≠ 0) → (∀ a, z a ≠ 0) →
      G (Function.update w a₀ (p * w a₀)) z = t ^ (-(K : ℤ)) * G w z) :
    F u (Function.update v a₀ (p * v a₀)) = t ^ (K : ℤ) * F u v := by
  let w : Fin n → ℂ := fun i ↦ (Function.update v a₀ (p * v a₀) i)⁻¹
  have hw : ∀ i, w i ≠ 0 := fun i ↦ by
    rcases eq_or_ne i a₀ with rfl | hi
    · simp [w, hp₀, hv]
    · simp [w, Function.update_of_ne hi, hv]
  have hupd : (fun i ↦ (v i)⁻¹) = Function.update w a₀ (p * w a₀) := by
    funext i; rcases eq_or_ne i a₀ with rfl | hi
    · simp only [w, Function.update_self]; field_simp [hp₀, hv i]
    · simp [w, Function.update_of_ne hi]
  rw [hswap u v, hupd, hG w _ hw (fun a ↦ inv_ne_zero (hu a)),
    ← hswap u (Function.update v a₀ (p * v a₀)), ← mul_assoc, ← zpow_add₀ ht,
    add_neg_cancel, zpow_zero, one_mul]
/-- Quasi-periodicity of `ellTermU` under `v a₀ ↦ p * v a₀`. -/
theorem ellTermU_mul_p_v {p q t : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0)
    {n K : ℕ} {u v : Fin n → ℂ} (hu : ∀ i, u i ≠ 0) (hv : ∀ a, v a ≠ 0)
    {k : Fin n → ℕ} (hk : k ∈ weakCompositions n K) (a₀ : Fin n) :
    ellTermU p q t u (Function.update v a₀ (p * v a₀)) k = t ^ (K : ℤ) * ellTermU p q t u v k :=
  mul_p_v_of_mul_p_u (fun u' v' ↦ ellTermU p q t u' v' k) (fun w z ↦ ellTermV p q t w z k)
    hp₀ ht hu hv a₀ (fun u' v' ↦ (ellTermV_inv_swap p q t u' v' k).symm)
    (fun _ _ hw hz ↦ ellTermV_mul_p_u hp hp₀ hq ht hw hz hk a₀)
/-- Quasi-periodicity of `ellTermV` under `v a₀ ↦ p * v a₀`. -/
theorem ellTermV_mul_p_v {p q t : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0)
    {n K : ℕ} {u v : Fin n → ℂ} (hu : ∀ i, u i ≠ 0) (hv : ∀ a, v a ≠ 0)
    {k : Fin n → ℕ} (hk : k ∈ weakCompositions n K) (a₀ : Fin n) :
    ellTermV p q t u (Function.update v a₀ (p * v a₀)) k = t ^ (K : ℤ) * ellTermV p q t u v k :=
  mul_p_v_of_mul_p_u (fun u' v' ↦ ellTermV p q t u' v' k) (fun w z ↦ ellTermU p q t w z k)
    hp₀ ht hu hv a₀ (fun u' v' ↦ (ellTermU_inv_swap p q t u' v' k).symm)
    (fun _ _ hw hz ↦ ellTermU_mul_p_u hp hp₀ hq ht hw hz hk a₀)
/-- Quasi-periodicity of `ellSumU` under `v a₀ ↦ p * v a₀`. -/
theorem ellSumU_mul_p_v {p q t : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0)
    {n K : ℕ} {u v : Fin n → ℂ} (hu : ∀ i, u i ≠ 0) (hv : ∀ a, v a ≠ 0) (a₀ : Fin n) :
    ellSumU p q t n K u (Function.update v a₀ (p * v a₀)) =
      t ^ (K : ℤ) * ellSumU p q t n K u v := by
  simp only [ellSumU_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk ↦ ellTermU_mul_p_v hp hp₀ hq ht hu hv hk a₀
/-- Quasi-periodicity of `ellSumV` under `v a₀ ↦ p * v a₀`. -/
theorem ellSumV_mul_p_v {p q t : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0)
    {n K : ℕ} {u v : Fin n → ℂ} (hu : ∀ i, u i ≠ 0) (hv : ∀ a, v a ≠ 0) (a₀ : Fin n) :
    ellSumV p q t n K u (Function.update v a₀ (p * v a₀)) =
      t ^ (K : ℤ) * ellSumV p q t n K u v := by
  simp only [ellSumV_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk ↦ ellTermV_mul_p_v hp hp₀ hq ht hu hv hk a₀
/-- Quasi-periodicity of `ellDiffW` under `v a₀ ↦ p * v a₀`. -/
theorem ellDiffW_mul_p_v {p q t : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0)
    {n K : ℕ} {u v : Fin n → ℂ} (hu : ∀ i, u i ≠ 0) (hv : ∀ a, v a ≠ 0) (a₀ : Fin n) :
    ellDiffW p q t n K u (Function.update v a₀ (p * v a₀)) =
      t ^ (K : ℤ) * ellDiffW p q t n K u v := by
  rw [ellDiffW_def, ellDiffW_def, ellSumU_mul_p_v hp hp₀ hq ht hu hv a₀,
    ellSumV_mul_p_v hp hp₀ hq ht hu hv a₀, mul_sub]

private theorem zpow_update_aux {n : ℕ} (F : (Fin n → ℂ) → ℂ) {p lam : ℂ} (hp₀ : p ≠ 0)
    (hlam : lam ≠ 0) {x : Fin n → ℂ} {i₀ : Fin n} (hx : ∀ j ≠ i₀, x j ≠ 0) {z : ℂ} (hz : z ≠ 0)
    (m : ℤ) (hmul : ∀ w : Fin n → ℂ, (∀ j, w j ≠ 0) →
      F (Function.update w i₀ (p * w i₀)) = lam * F w) :
    F (Function.update x i₀ (p ^ m * z)) = lam ^ m * F (Function.update x i₀ z) := by
  have hstep : ∀ w ≠ 0, F (Function.update x i₀ (p * w)) = lam * F (Function.update x i₀ w) :=
    fun w hw ↦ by
      have hxw : ∀ j, Function.update x i₀ w j ≠ 0 := fun j ↦ by
        rcases eq_or_ne j i₀ with rfl | hj
        · simpa
        · simpa [Function.update_of_ne hj] using hx j hj
      simpa [Function.update_idem] using hmul (Function.update x i₀ w) hxw
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [show p ^ ((i : ℤ) + 1) * z = p * (p ^ (i : ℤ) * z) by rw [zpow_add₀ hp₀, zpow_one]; ring,
      hstep _ (mul_ne_zero (zpow_ne_zero _ hp₀) hz), ih, zpow_add₀ hlam, zpow_one]; ring
  | pred i ih =>
    have hpz : p ^ (-(i : ℤ) - 1) * z ≠ 0 := mul_ne_zero (zpow_ne_zero _ hp₀) hz
    have h := hstep _ hpz
    rw [show p * (p ^ (-(i : ℤ) - 1) * z) = p ^ (-(i : ℤ)) * z by
      rw [← mul_assoc, ← zpow_one_add₀ hp₀]; congr 2; ring, ih] at h
    rw [show lam ^ (-(i : ℤ)) = lam * lam ^ (-(i : ℤ) - 1) by
      rw [← zpow_one_add₀ hlam]; congr 1; ring, mul_assoc] at h
    exact (mul_left_cancel₀ hlam h).symm
/-- Integer-shift quasi-periodicity of `ellSumU` under `u i₀ ↦ p ^ m * z`. -/
theorem ellSumU_zpow_p_u {p q t : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0)
    {n K : ℕ} {u v : Fin n → ℂ} {i₀ : Fin n} (hu : ∀ j ≠ i₀, u j ≠ 0) (hv : ∀ a, v a ≠ 0)
    {z : ℂ} (hz : z ≠ 0) (m : ℤ) :
    ellSumU p q t n K (Function.update u i₀ (p ^ m * z)) v =
      (t ^ (-(K : ℤ))) ^ m * ellSumU p q t n K (Function.update u i₀ z) v :=
  zpow_update_aux (fun w ↦ ellSumU p q t n K w v) hp₀ (zpow_ne_zero _ ht) hu hz m fun _ hw ↦
    ellSumU_mul_p_u hp hp₀ hq ht hw hv i₀
/-- Integer-shift quasi-periodicity of `ellSumV` under `u i₀ ↦ p ^ m * z`. -/
theorem ellSumV_zpow_p_u {p q t : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0)
    {n K : ℕ} {u v : Fin n → ℂ} {i₀ : Fin n} (hu : ∀ j ≠ i₀, u j ≠ 0) (hv : ∀ a, v a ≠ 0)
    {z : ℂ} (hz : z ≠ 0) (m : ℤ) :
    ellSumV p q t n K (Function.update u i₀ (p ^ m * z)) v =
      (t ^ (-(K : ℤ))) ^ m * ellSumV p q t n K (Function.update u i₀ z) v :=
  zpow_update_aux (fun w ↦ ellSumV p q t n K w v) hp₀ (zpow_ne_zero _ ht) hu hz m fun _ hw ↦
    ellSumV_mul_p_u hp hp₀ hq ht hw hv i₀
/-- Integer-shift quasi-periodicity of `ellDiffW` under `u i₀ ↦ p ^ m * z`. -/
theorem ellDiffW_zpow_p_u {p q t : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0)
    {n K : ℕ} {u v : Fin n → ℂ} {i₀ : Fin n} (hu : ∀ j ≠ i₀, u j ≠ 0) (hv : ∀ a, v a ≠ 0)
    {z : ℂ} (hz : z ≠ 0) (m : ℤ) :
    ellDiffW p q t n K (Function.update u i₀ (p ^ m * z)) v =
      (t ^ (-(K : ℤ))) ^ m * ellDiffW p q t n K (Function.update u i₀ z) v := by
  rw [ellDiffW_def, ellDiffW_def, ellSumU_zpow_p_u hp hp₀ hq ht hu hv hz m,
    ellSumV_zpow_p_u hp hp₀ hq ht hu hv hz m, mul_sub]
/-- Integer-shift quasi-periodicity of `ellSumU` under `v a₀ ↦ p ^ m * z`. -/
theorem ellSumU_zpow_p_v {p q t : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0)
    {n K : ℕ} {u v : Fin n → ℂ} (hu : ∀ i, u i ≠ 0) {a₀ : Fin n} (hv : ∀ b ≠ a₀, v b ≠ 0)
    {z : ℂ} (hz : z ≠ 0) (m : ℤ) :
    ellSumU p q t n K u (Function.update v a₀ (p ^ m * z)) =
      (t ^ (K : ℤ)) ^ m * ellSumU p q t n K u (Function.update v a₀ z) :=
  zpow_update_aux (ellSumU p q t n K u) hp₀ (zpow_ne_zero _ ht) hv hz m fun _ hw ↦
    ellSumU_mul_p_v hp hp₀ hq ht hu hw a₀
/-- Integer-shift quasi-periodicity of `ellSumV` under `v a₀ ↦ p ^ m * z`. -/
theorem ellSumV_zpow_p_v {p q t : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0)
    {n K : ℕ} {u v : Fin n → ℂ} (hu : ∀ i, u i ≠ 0) {a₀ : Fin n} (hv : ∀ b ≠ a₀, v b ≠ 0)
    {z : ℂ} (hz : z ≠ 0) (m : ℤ) :
    ellSumV p q t n K u (Function.update v a₀ (p ^ m * z)) =
      (t ^ (K : ℤ)) ^ m * ellSumV p q t n K u (Function.update v a₀ z) :=
  zpow_update_aux (ellSumV p q t n K u) hp₀ (zpow_ne_zero _ ht) hv hz m fun _ hw ↦
    ellSumV_mul_p_v hp hp₀ hq ht hu hw a₀
/-- Integer-shift quasi-periodicity of `ellDiffW` under `v a₀ ↦ p ^ m * z`. -/
theorem ellDiffW_zpow_p_v {p q t : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0)
    {n K : ℕ} {u v : Fin n → ℂ} (hu : ∀ i, u i ≠ 0) {a₀ : Fin n} (hv : ∀ b ≠ a₀, v b ≠ 0)
    {z : ℂ} (hz : z ≠ 0) (m : ℤ) :
    ellDiffW p q t n K u (Function.update v a₀ (p ^ m * z)) =
      (t ^ (K : ℤ)) ^ m * ellDiffW p q t n K u (Function.update v a₀ z) := by
  rw [ellDiffW_def, ellDiffW_def, ellSumU_zpow_p_v hp hp₀ hq ht hu hv hz m,
    ellSumV_zpow_p_v hp hp₀ hq ht hu hv hz m, mul_sub]

/-! ### Vanishing of holomorphic quasi-periodic functions on `ℂ \ {0}` -/

private theorem circleIntegral_zpow_mul_eq_zero {p lam : ℂ} {f : ℂ → ℂ}
    (hp₀ : p ≠ 0) (hp₁ : ‖p‖ < 1) (hlam : ∀ m : ℤ, lam ≠ p ^ m)
    (hf_diff : DifferentiableOn ℂ f {0}ᶜ) (hf_qp : ∀ z ≠ 0, f (p * z) = lam * f z)
    {ρ : ℝ} (hρ : 0 < ρ) (m : ℤ) : (∮ z in C(0, ρ), z ^ (-m - 1) * f z) = 0 := by
  have hpρ : 0 < ‖p‖ * ρ := mul_pos (norm_pos_iff.mpr hp₀) hρ
  let g : ℂ → ℂ := fun z ↦ z ^ (-m - 1) * f z
  have hg : DifferentiableOn ℂ g {0}ᶜ := (differentiableOn_id.zpow (Or.inl fun _ h ↦ h)).mul hf_diff
  have hsub : closedBall (0 : ℂ) ρ \ ball (0 : ℂ) (‖p‖ * ρ) ⊆ {0}ᶜ := fun z hz h0 ↦ by
    simp only [Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt] at hz
    rw [h0, norm_zero] at hz; linarith [hz.2, hpρ]
  have hann : (∮ z in C(0, ρ), g z) = ∮ z in C(0, ‖p‖ * ρ), g z :=
    circleIntegral_eq_of_differentiable_on_annulus_off_countable hpρ
      (mul_le_of_le_one_left hρ.le hp₁.le) Set.countable_empty (hg.continuousOn.mono hsub)
      fun z hz ↦ hg.differentiableAt (isOpen_compl_singleton.mem_nhds (hsub
        ⟨ball_subset_closedBall hz.1.1, fun h ↦ hz.1.2 (ball_subset_closedBall h)⟩))
  have hshift : (∮ z in C(0, ‖p‖ * ρ), g z) = (p ^ (-m) * lam) * ∮ z in C(0, ρ), g z := by
    let H : ℂ → ℂ := fun z ↦ (z * I) * g z; let G : ℝ → ℂ := H ∘ circleMap 0 (‖p‖ * ρ)
    have hcomp := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * Real.pi) G
      (Complex.arg p)
    have hper := ((periodic_circleMap 0 (‖p‖ * ρ)).comp H).intervalIntegral_add_eq 0 (Complex.arg p)
    rw [zero_add] at hper hcomp
    have harg : ∀ θ : ℝ, circleMap 0 (‖p‖ * ρ) (θ + Complex.arg p) = p * circleMap 0 ρ θ := by
      intro θ; simp only [circleMap, zero_add, ofReal_mul, ofReal_add, add_mul, Complex.exp_add]
      rw [show ((‖p‖ : ℂ) * (ρ : ℂ)) * (cexp ((θ : ℂ) * I) * cexp ((Complex.arg p : ℂ) * I)) =
          ((‖p‖ : ℂ) * cexp ((Complex.arg p : ℂ) * I)) * ((ρ : ℂ) * cexp ((θ : ℂ) * I)) by ring,
        Complex.norm_mul_exp_arg_mul_I]
    have hGs : ∀ θ : ℝ, G (θ + Complex.arg p) =
        (p ^ (-m) * lam) * ((circleMap 0 ρ θ * I) * g (circleMap 0 ρ θ)) := fun θ ↦ by
      simp only [G, Function.comp_apply, H, g, harg θ, mul_zpow,
        hf_qp _ (circleMap_ne_center hρ.ne')]
      have hp_e : p * p ^ (-m - 1) = p ^ (-m) := by
        nth_rw 1 [← zpow_one p]; rw [← zpow_add₀ hp₀]; congr 1; ring
      rw [show p * circleMap 0 ρ θ * I * (p ^ (-m - 1) * circleMap 0 ρ θ ^ (-m - 1) *
          (lam * f (circleMap 0 ρ θ))) = (p * p ^ (-m - 1) * lam) *
          (circleMap 0 ρ θ * I * (circleMap 0 ρ θ ^ (-m - 1) * f (circleMap 0 ρ θ))) by ring, hp_e]
    have hGi : (∫ θ in (0 : ℝ)..2 * Real.pi, G θ) = ∮ z in C(0, ‖p‖ * ρ), g z := by
      simp only [circleIntegral, deriv_circleMap, smul_eq_mul, G, Function.comp_apply, H]
    have hRi : (∫ θ in (0 : ℝ)..2 * Real.pi, (circleMap 0 ρ θ * I) * g (circleMap 0 ρ θ)) =
        ∮ z in C(0, ρ), g z := by simp only [circleIntegral, deriv_circleMap, smul_eq_mul]
    rw [← hGi, hper, add_comm (Complex.arg p) (2 * Real.pi), ← hcomp]
    simp_rw [hGs, intervalIntegral.integral_const_mul, hRi]
  have hmul : (1 - p ^ (-m) * lam) * ∮ z in C(0, ρ), g z = 0 := by
    linear_combination hann.trans hshift
  refine (mul_eq_zero.mp hmul).resolve_left fun h0 ↦ hlam m ?_
  calc lam = p ^ m * (p ^ (-m) * lam) := by
        rw [← mul_assoc, ← zpow_add₀ hp₀, add_neg_cancel, zpow_zero, one_mul]
    _ = p ^ m := by rw [(sub_eq_zero.mp h0).symm, mul_one]

/-- A function holomorphic on `ℂ \ {0}` satisfying `f (p * z) = lam * f z` with `0 < ‖p‖ < 1`
and `∀ m : ℤ, lam ≠ p ^ m` vanishes identically on `ℂ \ {0}`. -/
theorem elliptic_vanish_of_quasiperiodic {p lam : ℂ} {f : ℂ → ℂ}
    (hp₀ : p ≠ 0) (hp₁ : ‖p‖ < 1) (hlam : ∀ m : ℤ, lam ≠ p ^ m)
    (hf_diff : DifferentiableOn ℂ f {0}ᶜ) (hf_qp : ∀ z ≠ 0, f (p * z) = lam * f z) :
    ∀ z ≠ 0, f z = 0 := by
  intro w hw; have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let r : ℝ := ‖w‖ / 2; let R : ℝ := 2 * ‖w‖
  have hr_pos : 0 < r := by positivity
  have hR_pos : 0 < R := by positivity
  have hr_lt : r < ‖w‖ := by dsimp [r]; linarith
  have hw_lt_R : ‖w‖ < R := by dsimp [R]; linarith
  have hc_sph : ∀ {ρ : ℝ}, 0 < ρ → ContinuousOn f (sphere 0 ρ) := fun hρ ↦
    hf_diff.continuousOn.mono fun z hz h0 ↦ by
      rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hz; exact hρ.ne' hz.symm
  have hsplit : ∀ {ρ : ℝ}, 0 < ρ → ρ ≠ ‖w‖ → (∮ z in C(0, ρ), dslope f w z) =
      (∮ z in C(0, ρ), (z - w)⁻¹ * f z) - ∮ z in C(0, ρ), (z - w)⁻¹ * f w := by
    intro ρ hρ hρw
    have hne : ∀ z ∈ sphere (0 : ℂ) ρ, z ≠ w := fun z hz hzw ↦ by
      rw [mem_sphere_zero_iff_norm, hzw] at hz; exact hρw hz.symm
    have hci : ContinuousOn (fun z : ℂ ↦ (z - w)⁻¹) (sphere 0 ρ) :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun z hz ↦ sub_ne_zero.mpr (hne z hz)
    have hcg : (∮ z in C(0, ρ), dslope f w z) =
        ∮ z in C(0, ρ), ((z - w)⁻¹ * f z - (z - w)⁻¹ * f w) :=
      circleIntegral.integral_congr hρ.le fun z hz ↦ by
        rw [dslope_of_ne f (hne z hz), slope_def_field]; ring
    rw [hcg, circleIntegral.integral_sub ((hci.fun_mul (hc_sph hρ)).circleIntegrable hρ.le)
      ((hci.fun_mul continuousOn_const).circleIntegrable hρ.le)]
  have h_ann : (∮ z in C(0, R), (z - w)⁻¹ * f z) - 2 * Real.pi * I * f w =
      ∮ z in C(0, r), (z - w)⁻¹ * f z := by
    have hcF : ContinuousOn (dslope f w) (closedBall (0 : ℂ) R \ ball (0 : ℂ) r) :=
      ((continuousOn_dslope (isOpen_compl_singleton.mem_nhds hw)).2
        ⟨hf_diff.continuousOn, hf_diff.differentiableAt (isOpen_compl_singleton.mem_nhds hw)⟩).mono
        fun z hz h0 ↦ by
          simp only [Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt] at hz
          rw [h0, norm_zero] at hz; linarith [hz.2, hr_pos]
    have hdF : ∀ z ∈ (ball (0 : ℂ) R \ closedBall (0 : ℂ) r) \ {w},
        DifferentiableAt ℂ (dslope f w) z := fun z hz ↦ (differentiableAt_dslope_of_ne hz.2).2 <|
      hf_diff.differentiableAt <| isOpen_compl_singleton.mem_nhds fun h0 ↦ hz.1.2 <| by
        rw [h0, mem_closedBall, dist_zero_right, norm_zero]; exact hr_pos.le
    have hFeq := circleIntegral_eq_of_differentiable_on_annulus_off_countable hr_pos
      (hr_lt.le.trans hw_lt_R.le) (Set.countable_singleton w) hcF hdF
    have hR_c : (∮ z in C(0, R), (z - w)⁻¹ * f w) = 2 * Real.pi * I * f w := by
      have hball : w ∈ ball (0 : ℂ) R := by simpa [mem_ball, dist_zero_right] using hw_lt_R
      simpa only [smul_eq_mul, circleIntegral.integral_sub_inv_of_mem_ball hball] using
        circleIntegral.integral_smul_const (fun z ↦ (z - w)⁻¹) (f w) 0 R
    have hr_c : (∮ z in C(0, r), (z - w)⁻¹ * f w) = 0 := by
      have hd : DifferentiableOn ℂ (fun z : ℂ ↦ (z - w)⁻¹ * f w) (closedBall 0 r) :=
        (DifferentiableOn.inv (differentiableOn_id.sub_const w) fun z hz h0 ↦ by
          rw [mem_closedBall, dist_zero_right] at hz; dsimp at h0
          rw [sub_eq_zero.mp h0] at hz; linarith).mul_const _
      exact circleIntegral_eq_zero_of_differentiable_on_off_countable hr_pos.le Set.countable_empty
        hd.continuousOn fun z hz ↦ hd.differentiableAt (closedBall_mem_nhds_of_mem hz.1)
    rwa [hsplit hR_pos hw_lt_R.ne', hR_c, hsplit hr_pos hr_lt.ne, hr_c, sub_zero] at hFeq
  have hR_zero : (∮ z in C(0, R), (z - w)⁻¹ * f z) = 0 := by
    have hsum := hasSum_two_pi_I_cauchyPowerSeries_integral
      ((hc_sph hR_pos).circleIntegrable hR_pos.le) hw_lt_R
    simp only [sub_zero, zero_add, smul_eq_mul] at hsum
    have hterm : ∀ n : ℕ, (∮ z in C(0, R), (w / z) ^ n * (z⁻¹ * f z)) = 0 := fun n ↦ by
      have hcg : (∮ z in C(0, R), (w / z) ^ n * (z⁻¹ * f z)) =
          ∮ z in C(0, R), w ^ n * (z ^ (-(n : ℤ) - 1) * f z) :=
        circleIntegral.integral_congr hR_pos.le fun z hz ↦ by
          have hz0 : z ≠ 0 := fun h0 ↦ by
            rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hz; linarith
          have hzpow : (z ^ n)⁻¹ * z⁻¹ = z ^ (-(n : ℤ) - 1) := by
            rw [← zpow_natCast, ← zpow_neg, zpow_sub₀ hz0, zpow_one, div_eq_mul_inv]
          rw [show (w / z) ^ n * (z⁻¹ * f z) = w ^ n * (((z ^ n)⁻¹ * z⁻¹) * f z) by
              rw [div_pow]; ring, hzpow]
      rw [hcg, circleIntegral.integral_const_mul,
        circleIntegral_zpow_mul_eq_zero hp₀ hp₁ hlam hf_diff hf_qp hR_pos (n : ℤ), mul_zero]
    simp_rw [hterm] at hsum; exact hsum.unique (hasSum_zero : HasSum (fun _ : ℕ ↦ (0 : ℂ)) 0)
  have hr_zero : (∮ z in C(0, r), (z - w)⁻¹ * f z) = 0 := by
    have hfi : CircleIntegrable f 0 r := (hc_sph hr_pos).circleIntegrable hr_pos.le
    have hsum : HasSum (fun n : ℕ ↦ ∮ z in C(0, r), (z / w) ^ n * (-w⁻¹ * f z))
        (∮ z in C(0, r), (z - w)⁻¹ * f z) := by
      simp only [circleIntegral, deriv_circleMap, smul_eq_mul]
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun n θ ↦ (r / ‖w‖) ^ n * (r * ‖w‖⁻¹ * ‖f (circleMap 0 r θ)‖))
        (fun n ↦ ((continuous_circleMap 0 r).aestronglyMeasurable.mul_const I).mul
          ((((continuous_circleMap 0 r).div_const w).pow n).aestronglyMeasurable.mul
            (MeasureTheory.aestronglyMeasurable_const.mul hfi.def'.1)))
        (fun n ↦ Eventually.of_forall fun θ _ ↦ le_of_eq (by
          rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, norm_circleMap_zero,
            abs_of_pos hr_pos, norm_pow, norm_div, norm_circleMap_zero, abs_of_pos hr_pos,
            norm_neg, norm_inv]; ring))
        (Eventually.of_forall fun θ _ ↦
          (summable_geometric_of_lt_one (by positivity) ((div_lt_one hw_pos).2 hr_lt)).mul_right _)
        (by
          have ht : (fun θ ↦ ∑' n : ℕ, (r / ‖w‖) ^ n * (r * ‖w‖⁻¹ * ‖f (circleMap 0 r θ)‖)) =
              fun θ ↦ (∑' n : ℕ, (r / ‖w‖) ^ n) * (r * ‖w‖⁻¹ * ‖f (circleMap 0 r θ)‖) := by
            funext θ; rw [tsum_mul_right]
          rw [ht]; exact (hfi.norm.const_mul (r * ‖w‖⁻¹)).const_mul _) ?_
      refine Eventually.of_forall fun θ _ ↦ ?_
      have hlt : ‖circleMap 0 r θ / w‖ < 1 := by
        rw [norm_div, norm_circleMap_zero, abs_of_pos hr_pos]; exact (div_lt_one hw_pos).2 hr_lt
      have hgeo := ((hasSum_geometric_of_norm_lt_one hlt).mul_right
        (-w⁻¹ * f (circleMap 0 r θ))).mul_left (circleMap 0 r θ * I)
      have hinv : (1 - circleMap 0 r θ / w)⁻¹ * (-w⁻¹) = (circleMap 0 r θ - w)⁻¹ := by
        have hsub : 1 - circleMap 0 r θ / w ≠ 0 := fun h0 ↦ by
          have heq := (div_eq_one_iff_eq hw).mp (sub_eq_zero.mp h0).symm
          have hnorm : ‖circleMap 0 r θ‖ = r := by simp [abs_of_pos hr_pos]
          rw [heq] at hnorm; linarith
        field_simp [hw, hsub]; rw [one_div, one_div, ← inv_neg, neg_sub]
      rwa [← mul_assoc (1 - circleMap 0 r θ / w)⁻¹, hinv] at hgeo
    have hterm : ∀ n : ℕ, (∮ z in C(0, r), (z / w) ^ n * (-w⁻¹ * f z)) = 0 := fun n ↦ by
      let m : ℤ := -((n : ℤ) + 1)
      have hcg : (∮ z in C(0, r), (z / w) ^ n * (-w⁻¹ * f z)) =
          ∮ z in C(0, r), (-w ^ m) * (z ^ (-m - 1) * f z) :=
        circleIntegral.integral_congr hr_pos.le fun z _ ↦ by
          rw [show -m - 1 = (n : ℤ) by dsimp [m]; omega, zpow_natCast, div_pow,
            show m = -((n : ℤ) + 1) by rfl, zpow_neg, zpow_add₀ hw, zpow_natCast, zpow_one]; ring
      rw [hcg, circleIntegral.integral_const_mul,
        circleIntegral_zpow_mul_eq_zero hp₀ hp₁ hlam hf_diff hf_qp hr_pos m, mul_zero]
    simp_rw [hterm] at hsum; exact hsum.unique (hasSum_zero : HasSum (fun _ : ℕ ↦ (0 : ℂ)) 0)
  rw [hR_zero, hr_zero, zero_sub] at h_ann
  have hpi : -(2 * (Real.pi : ℂ) * I) ≠ 0 := neg_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
  have hmul : -(2 * (Real.pi : ℂ) * I) * f w = 0 := by linear_combination h_ann
  exact (mul_eq_zero.mp hmul).resolve_left hpi

end Papers.arxiv_2303_07350

end
