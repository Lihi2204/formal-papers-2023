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

public import Papers.arxiv_2303_07350.EllipticDefs

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Elliptic Diagonal Analyticity and Residue Cancellation

Analyticity along same-group diagonals `u_{i₁} = p^m q^r u_{i₂}` and `v_{a₁} = p^m q^r v_{a₂}`
and elliptic diagonal residue cancellation for the elliptic hypergeometric
series in N. Belousov, S. Derkachov, S. Kharchev, and S. Khoroshkin,
*Hypergeometric identities related to Ruijsenaars systems* (`arXiv:2303.07350`).

## Main declarations

* `Papers.arxiv_2303_07350.ellTermU_analyticAt_of_ne`,
  `Papers.arxiv_2303_07350.ellTermV_analyticAt_of_ne`: local analyticity away from vanishing
  elliptic $q$-Pochhammer denominator factors.
* `Papers.arxiv_2303_07350.ellTermU_paired_analyticAt_extension`: paired cancellation of simple
  diagonal poles across the involution `swapShift`.
* `Papers.arxiv_2303_07350.ellSumU_analyticAt_extension_diag`,
  `Papers.arxiv_2303_07350.ellSumV_analyticAt_extension_diag`: local analytic extensions of
  `ellSumU` and `ellSumV` across same-group diagonals.
* `Papers.arxiv_2303_07350.ell_lemmap1_residue_u`,
  `Papers.arxiv_2303_07350.ell_lemmap1_residue_v`:
  vanishing of diagonal residues.

## Source correspondence

Source file: `main.tex`: `\label{lemmap1}` (elliptic analog,
Section 3 Comment 2).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset Topology
open Complex Filter Metric

namespace Papers.arxiv_2303_07350

/-! ### Analyticity and elliptic diagonal residue cancellation -/

private theorem analyticAt_fun_id (z₀ : ℂ) : AnalyticAt ℂ (fun z ↦ z) z₀ := analyticAt_id
private theorem ellPoch_comp_analyticAt {p q z₀ : ℂ} (hp : ‖p‖ < 1) (hq : q ≠ 0)
    {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) (hg0 : g z₀ ≠ 0) (k : ℕ) :
    AnalyticAt ℂ (fun z ↦ ellipticQPochhammer (g z) p q k) z₀ :=
  (analyticAt_ellipticQPochhammer hp hq hg0 k).fun_comp hg
private theorem ellPoch_ratio_analyticAt {p q z₀ : ℂ} (hp : ‖p‖ < 1) (hq : q ≠ 0) (a : ℂ)
    {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) (hg0 : g z₀ ≠ 0) (k : ℕ)
    (hden : ellipticQPochhammer (g z₀) p q k ≠ 0) :
    AnalyticAt ℂ
      (fun z ↦ ellipticQPochhammer (a * g z) p q k / ellipticQPochhammer (g z) p q k) z₀ := by
  have hnum : AnalyticAt ℂ (fun z ↦ ellipticQPochhammer (a * g z) p q k) z₀ := by
    by_cases ha0 : a = 0
    · simp only [ha0, zero_mul]; exact analyticAt_const
    · exact ellPoch_comp_analyticAt hp hq (analyticAt_const.fun_mul hg) (mul_ne_zero ha0 hg0) k
  exact hnum.fun_div (ellPoch_comp_analyticAt hp hq hg hg0 k) hden
private theorem ellMix_analyticAt {p q t : ℂ} (hp : ‖p‖ < 1) (hq : q ≠ 0) {n : ℕ}
    {u v : Fin n → ℂ} {i₁ : Fin n} (hv : ∀ a, v a ≠ 0) {z : ℂ} (hz : z ≠ 0) (m : Fin n → Fin n → ℕ)
    (hv_den : ∀ a : Fin n, ellipticQPochhammer (z / v a) p q (m a i₁) ≠ 0) :
    AnalyticAt ℂ (fun w ↦ ∏ a : Fin n, ∏ j : Fin n,
      ellipticQPochhammer (t * (Function.update u i₁ w j / v a)) p q (m a j) /
        ellipticQPochhammer (Function.update u i₁ w j / v a) p q (m a j)) z := by
  refine Finset.analyticAt_fun_prod _ fun a _ ↦ Finset.analyticAt_fun_prod _ fun j _ ↦ ?_
  rcases eq_or_ne j i₁ with rfl | hj
  · simpa only [Function.update_self] using ellPoch_ratio_analyticAt hp hq t
      ((analyticAt_fun_id z).fun_div analyticAt_const (hv a))
      (div_ne_zero hz (hv a)) (m a j) (hv_den a)
  · simp_rw [Function.update_of_ne hj]; exact analyticAt_const

/-- Analyticity of `z ↦ ellTermU p q t (Function.update u i₁ z) v k` at any `z ≠ 0` where all
denominator factors depending on `z` are nonzero. -/
theorem ellTermU_analyticAt_of_ne {p q t : ℂ} (hp : ‖p‖ < 1) (hq : q ≠ 0)
    {n : ℕ} {u v : Fin n → ℂ} {i₁ : Fin n} (hu : ∀ j ≠ i₁, u j ≠ 0) (hv : ∀ a, v a ≠ 0)
    {k : Fin n → ℕ} {z : ℂ} (hz : z ≠ 0)
    (hu_den₁ : ∀ j ≠ i₁, ellipticQPochhammer (q ^ (-(k j : ℤ)) * (z / u j)) p q (k i₁) ≠ 0)
    (hu_den₂ : ∀ j ≠ i₁, ellipticQPochhammer (q ^ (-(k i₁ : ℤ)) * (u j / z)) p q (k j) ≠ 0)
    (hv_den : ∀ a : Fin n, ellipticQPochhammer (z / v a) p q (k i₁) ≠ 0) :
    AnalyticAt ℂ (fun w ↦ ellTermU p q t (Function.update u i₁ w) v k) z := by
  have h2 : AnalyticAt ℂ (fun w ↦ ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
      ellipticQPochhammer (t⁻¹ * q ^ (-(k j : ℤ)) *
          (Function.update u i₁ w i / Function.update u i₁ w j)) p q (k i) /
        ellipticQPochhammer (q ^ (-(k j : ℤ)) *
          (Function.update u i₁ w i / Function.update u i₁ w j)) p q (k i)) z := by
    refine Finset.analyticAt_fun_prod _ fun i _ ↦ Finset.analyticAt_fun_prod _ fun j hj ↦ ?_
    have hij : j ≠ i := (Finset.mem_erase.mp hj).1
    rcases eq_or_ne i i₁ with rfl | hi
    · simpa only [Function.update_self, Function.update_of_ne hij, mul_assoc] using
        ellPoch_ratio_analyticAt hp hq t⁻¹
          (analyticAt_const.fun_mul ((analyticAt_fun_id z).fun_div analyticAt_const (hu j hij)))
          (mul_ne_zero (zpow_ne_zero _ hq) (div_ne_zero hz (hu j hij))) (k i) (hu_den₁ j hij)
    · rcases eq_or_ne j i₁ with rfl | hj1
      · simpa only [Function.update_of_ne hi, Function.update_self, mul_assoc] using
          ellPoch_ratio_analyticAt hp hq t⁻¹
            (analyticAt_const.fun_mul (analyticAt_const.fun_div (analyticAt_fun_id z) hz))
            (mul_ne_zero (zpow_ne_zero _ hq) (div_ne_zero (hu i hi) hz)) (k i) (hu_den₂ i hi)
      · simp_rw [Function.update_of_ne hi, Function.update_of_ne hj1]; exact analyticAt_const
  simpa only [ellTermU_def] using
    (analyticAt_const.fun_mul h2).fun_mul (ellMix_analyticAt hp hq hv hz (fun _ j ↦ k j) hv_den)

/-- Analyticity of `z ↦ ellTermV p q t (Function.update u i₁ z) v k` at any `z ≠ 0` where all
denominator factors `ellipticQPochhammer (z / v a) p q (k a)` are nonzero. -/
theorem ellTermV_analyticAt_of_ne {p q t : ℂ} (hp : ‖p‖ < 1) (hq : q ≠ 0)
    {n : ℕ} {u v : Fin n → ℂ} {i₁ : Fin n} (hv : ∀ a, v a ≠ 0)
    {k : Fin n → ℕ} {z : ℂ} (hz : z ≠ 0)
    (hv_den : ∀ a : Fin n, ellipticQPochhammer (z / v a) p q (k a) ≠ 0) :
    AnalyticAt ℂ (fun w ↦ ellTermV p q t (Function.update u i₁ w) v k) z := by
  simpa only [ellTermV_def] using
    analyticAt_const.fun_mul (ellMix_analyticAt hp hq hv hz (fun a _ ↦ k a) hv_den)

private noncomputable def ellFactorA (p q t : ℂ) (k₁ k₂ : ℕ) (z u₂ : ℂ) : ℂ :=
  (ellipticQPochhammer (q * t) p q k₁ / ellipticQPochhammer q p q k₁) *
    (ellipticQPochhammer (q * t) p q k₂ / ellipticQPochhammer q p q k₂) *
    (ellipticQPochhammer (t⁻¹ * q ^ (-(k₂ : ℤ)) * (z / u₂)) p q k₁ /
      ellipticQPochhammer (q ^ (-(k₂ : ℤ)) * (z / u₂)) p q k₁) *
    (ellipticQPochhammer (t⁻¹ * q ^ (-(k₁ : ℤ)) * (u₂ / z)) p q k₂ /
      ellipticQPochhammer (q ^ (-(k₁ : ℤ)) * (u₂ / z)) p q k₂)
private noncomputable def ellFactorB (p q t : ℂ) (k₁ k₂ kj : ℕ) (z u₂ uj : ℂ) : ℂ :=
  (ellipticQPochhammer (t⁻¹ * q ^ (-(kj : ℤ)) * (z / uj)) p q k₁ /
      ellipticQPochhammer (q ^ (-(kj : ℤ)) * (z / uj)) p q k₁) *
    (ellipticQPochhammer (t⁻¹ * q ^ (-(kj : ℤ)) * (u₂ / uj)) p q k₂ /
      ellipticQPochhammer (q ^ (-(kj : ℤ)) * (u₂ / uj)) p q k₂) *
    (ellipticQPochhammer (t⁻¹ * q ^ (-(k₁ : ℤ)) * (uj / z)) p q kj /
      ellipticQPochhammer (q ^ (-(k₁ : ℤ)) * (uj / z)) p q kj) *
    (ellipticQPochhammer (t⁻¹ * q ^ (-(k₂ : ℤ)) * (uj / u₂)) p q kj /
      ellipticQPochhammer (q ^ (-(k₂ : ℤ)) * (uj / u₂)) p q kj)
private noncomputable def ellFactorC (p q t : ℂ) (k₁ k₂ : ℕ) (z u₂ va : ℂ) : ℂ :=
  (ellipticQPochhammer (t * (z / va)) p q k₁ / ellipticQPochhammer (z / va) p q k₁) *
    (ellipticQPochhammer (t * (u₂ / va)) p q k₂ / ellipticQPochhammer (u₂ / va) p q k₂)
private noncomputable def ellRestConst {n : ℕ} (p q t : ℂ) (u v : Fin n → ℂ) (k : Fin n → ℕ)
    (i₁ i₂ : Fin n) : ℂ :=
  let S := (Finset.univ.erase i₁).erase i₂
  (∏ i ∈ S, ellipticQPochhammer (q * t) p q (k i) / ellipticQPochhammer q p q (k i)) *
    (∏ i ∈ S, ∏ j ∈ S.erase i,
      ellipticQPochhammer (t⁻¹ * q ^ (-(k j : ℤ)) * (u i / u j)) p q (k i) /
        ellipticQPochhammer (q ^ (-(k j : ℤ)) * (u i / u j)) p q (k i)) *
    (∏ a : Fin n, ∏ j ∈ S,
      ellipticQPochhammer (t * (u j / v a)) p q (k j) / ellipticQPochhammer (u j / v a) p q (k j))
private theorem prod_split_pair {n : ℕ} {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂) (f : Fin n → ℂ) :
    (∏ i : Fin n, f i) = f i₁ * f i₂ * ∏ i ∈ (Finset.univ.erase i₁).erase i₂, f i := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₁),
    ← Finset.mul_prod_erase (Finset.univ.erase i₁) f
      (Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ _⟩), mul_assoc]
private theorem ellTermU_split {n : ℕ} (p q t : ℂ) (u v : Fin n → ℂ) (k : Fin n → ℕ)
    {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂) (z : ℂ) :
    ellTermU p q t (Function.update u i₁ z) v k = ellRestConst p q t u v k i₁ i₂ *
      (∏ j ∈ (Finset.univ.erase i₁).erase i₂, ellFactorB p q t (k i₁) (k i₂) (k j) z (u i₂) (u j)) *
      (∏ a : Fin n, ellFactorC p q t (k i₁) (k i₂) z (u i₂) (v a)) *
      ellFactorA p q t (k i₁) (k i₂) z (u i₂) := by
  let S := (Finset.univ.erase i₁).erase i₂; let u' := Function.update u i₁ z
  let f1 : Fin n → ℂ := fun i ↦
    ellipticQPochhammer (q * t) p q (k i) / ellipticQPochhammer q p q (k i)
  let g : Fin n → Fin n → ℂ := fun i j ↦
    ellipticQPochhammer (t⁻¹ * q ^ (-(k j : ℤ)) * (u' i / u' j)) p q (k i) /
      ellipticQPochhammer (q ^ (-(k j : ℤ)) * (u' i / u' j)) p q (k i)
  let h : Fin n → Fin n → ℂ := fun a j ↦
    ellipticQPochhammer (t * (u' j / v a)) p q (k j) / ellipticQPochhammer (u' j / v a) p q (k j)
  have h2 : (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, g i j) = g i₁ i₂ * g i₂ i₁ *
      (∏ j ∈ S, (g i₁ j * g i₂ j * g j i₁ * g j i₂)) * (∏ i ∈ S, ∏ j ∈ S.erase i, g i j) := by
    have h21 : (∏ j ∈ Finset.univ.erase i₁, g i₁ j) = g i₁ i₂ * ∏ j ∈ S, g i₁ j :=
      (Finset.mul_prod_erase (Finset.univ.erase i₁) (g i₁)
        (Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ _⟩)).symm
    have h22 : (∏ j ∈ Finset.univ.erase i₂, g i₂ j) = g i₂ i₁ * ∏ j ∈ S, g i₂ j := by
      rw [← Finset.mul_prod_erase (Finset.univ.erase i₂) (g i₂)
        (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩), show (Finset.univ.erase i₂).erase i₁ = S by
          ext x; simp only [S, Finset.mem_erase, ne_eq]; tauto]
    have hrow : ∀ i ∈ S,
        (∏ j ∈ Finset.univ.erase i, g i j) = (g i i₁ * g i i₂) * ∏ j ∈ S.erase i, g i j := by
      intro i hiS
      have hm1 : i₁ ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hiS).2).1.symm,
          Finset.mem_univ _⟩
      have hm2 : i₂ ∈ (Finset.univ.erase i).erase i₁ := Finset.mem_erase.mpr
        ⟨hi.symm, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hiS).1.symm, Finset.mem_univ _⟩⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) (g i) hm1,
        ← Finset.mul_prod_erase ((Finset.univ.erase i).erase i₁) (g i) hm2,
        show ((Finset.univ.erase i).erase i₁).erase i₂ = S.erase i by
          ext x; simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]; tauto, mul_assoc]
    rw [prod_split_pair hi, h21, h22, Finset.prod_congr rfl hrow, Finset.prod_mul_distrib]
    simp only [Finset.prod_mul_distrib]; ring
  have h3 : (∏ a : Fin n, ∏ j : Fin n, h a j) =
      (∏ a : Fin n, (h a i₁ * h a i₂)) * (∏ a : Fin n, ∏ j ∈ S, h a j) := by
    rw [Finset.prod_congr rfl fun a _ ↦ prod_split_pair hi (h a), Finset.prod_mul_distrib]
  have hB : (∏ j ∈ S, (g i₁ j * g i₂ j * g j i₁ * g j i₂)) =
      ∏ j ∈ S, ellFactorB p q t (k i₁) (k i₂) (k j) z (u i₂) (u j) :=
    Finset.prod_congr rfl fun j hj ↦ by
      dsimp only [g, u', ellFactorB]; rw [Function.update_self, Function.update_of_ne hi.symm,
        Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1]
  have hC : (∏ a : Fin n, (h a i₁ * h a i₂)) =
      ∏ a : Fin n, ellFactorC p q t (k i₁) (k i₂) z (u i₂) (v a) :=
    Finset.prod_congr rfl fun a _ ↦ by
      dsimp only [h, u', ellFactorC]; rw [Function.update_self, Function.update_of_ne hi.symm]
  have hA : f1 i₁ * f1 i₂ * (g i₁ i₂ * g i₂ i₁) = ellFactorA p q t (k i₁) (k i₂) z (u i₂) := by
    dsimp only [f1, g, u', ellFactorA]
    rw [Function.update_self, Function.update_of_ne hi.symm]; ring
  have hc : (∏ i ∈ S, f1 i) * (∏ i ∈ S, ∏ j ∈ S.erase i, g i j) *
      (∏ a : Fin n, ∏ j ∈ S, h a j) = ellRestConst p q t u v k i₁ i₂ := by
    dsimp only [ellRestConst]; congr 1
    · congr 1; refine Finset.prod_congr rfl fun i hiS ↦ Finset.prod_congr rfl fun j hjS ↦ ?_
      simp [g, u', Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hiS).2).1,
        Function.update_of_ne
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_of_mem_erase hjS)).2).1]
    · refine Finset.prod_congr rfl fun a _ ↦ Finset.prod_congr rfl fun j hjS ↦ ?_
      simp [h, u', Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hjS).2).1]
  rw [ellTermU_def]
  change (∏ i : Fin n, f1 i) * (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, g i j) *
      (∏ a : Fin n, ∏ j : Fin n, h a j) = _
  rw [prod_split_pair hi f1, h2, h3, hB, hC, ← hc, ← hA]; ring
private theorem ellRestConst_swapShift {n : ℕ} (p q t : ℂ) (u v : Fin n → ℂ) (k : Fin n → ℕ)
    {i₁ i₂ : Fin n} (r : ℤ) :
    ellRestConst p q t u v (swapShift i₁ i₂ r k) i₁ i₂ = ellRestConst p q t u v k i₁ i₂ := by
  dsimp only [ellRestConst]; congr 1
  · congr 1
    · refine Finset.prod_congr rfl fun i hiS ↦ ?_
      rw [swapShift_apply_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hiS).2).1
        (Finset.mem_erase.mp hiS).1]
    · refine Finset.prod_congr rfl fun i hiS ↦ Finset.prod_congr rfl fun j hjS ↦ ?_
      have hm := Finset.mem_of_mem_erase hjS
      rw [swapShift_apply_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hiS).2).1
          (Finset.mem_erase.mp hiS).1,
        swapShift_apply_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
          (Finset.mem_erase.mp hm).1]
  · refine Finset.prod_congr rfl fun a _ ↦ Finset.prod_congr rfl fun j hjS ↦ ?_
    rw [swapShift_apply_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hjS).2).1
      (Finset.mem_erase.mp hjS).1]
private theorem ellPoch_ratio_shift_mul {p q : ℂ} (hq : q ≠ 0) (a u : ℂ)
    {m n : ℕ} {s : ℤ} (hm : 0 ≤ (m : ℤ) + s) (hn : 0 ≤ (n : ℤ) - s) :
    (ellipticQPochhammer (a * (q ^ s * u)) p q m / ellipticQPochhammer (q ^ s * u) p q m) *
        (ellipticQPochhammer (a * u) p q n / ellipticQPochhammer u p q n) =
      (ellipticQPochhammer (a * (q ^ s * u)) p q ((n : ℤ) - s).toNat /
          ellipticQPochhammer (q ^ s * u) p q ((n : ℤ) - s).toNat) *
        (ellipticQPochhammer (a * u) p q ((m : ℤ) + s).toNat /
          ellipticQPochhammer u p q ((m : ℤ) + s).toNat) := by
  have hnum := ellipticQPochhammer_shift_mul (u := a * u) (p := p) hq hm hn
  rw [show q ^ s * (a * u) = a * (q ^ s * u) by ring] at hnum
  rw [div_mul_div_comm, div_mul_div_comm, hnum,
    ellipticQPochhammer_shift_mul (u := u) (p := p) hq hm hn]
private theorem ellFactorB_analyticAt {p q t : ℂ} (hp : ‖p‖ < 1) (hq : q ≠ 0)
    (k₁ k₂ kj : ℕ) {z₀ u₂ uj : ℂ} (hz₀ : z₀ ≠ 0) (huj : uj ≠ 0)
    (hd1 : ellipticQPochhammer (q ^ (-(kj : ℤ)) * (z₀ / uj)) p q k₁ ≠ 0)
    (hd2 : ellipticQPochhammer (q ^ (-(k₁ : ℤ)) * (uj / z₀)) p q kj ≠ 0) :
    AnalyticAt ℂ (fun z ↦ ellFactorB p q t k₁ k₂ kj z u₂ uj) z₀ := by
  have h1 : AnalyticAt ℂ (fun z ↦ ellipticQPochhammer (t⁻¹ * q ^ (-(kj : ℤ)) * (z / uj)) p q k₁ /
      ellipticQPochhammer (q ^ (-(kj : ℤ)) * (z / uj)) p q k₁) z₀ := by
    simpa only [mul_assoc t⁻¹] using ellPoch_ratio_analyticAt hp hq t⁻¹
      (analyticAt_const.fun_mul ((analyticAt_fun_id z₀).fun_div analyticAt_const huj))
      (mul_ne_zero (zpow_ne_zero _ hq) (div_ne_zero hz₀ huj)) k₁ hd1
  have h3 : AnalyticAt ℂ (fun z ↦ ellipticQPochhammer (t⁻¹ * q ^ (-(k₁ : ℤ)) * (uj / z)) p q kj /
      ellipticQPochhammer (q ^ (-(k₁ : ℤ)) * (uj / z)) p q kj) z₀ := by
    simpa only [mul_assoc t⁻¹] using ellPoch_ratio_analyticAt hp hq t⁻¹
      (analyticAt_const.fun_mul (analyticAt_const.fun_div (analyticAt_fun_id z₀) hz₀))
      (mul_ne_zero (zpow_ne_zero _ hq) (div_ne_zero huj hz₀)) kj hd2
  exact ((h1.fun_mul analyticAt_const).fun_mul h3).fun_mul analyticAt_const
private theorem ellFactorB_eq_swapShift {p q t : ℂ} (hq : q ≠ 0)
    {k₁ k₂ kj : ℕ} {r : ℤ} (hm : 0 ≤ (k₁ : ℤ) + r) (hn : 0 ≤ (k₂ : ℤ) - r)
    {u₂ uj : ℂ} (hu₂ : u₂ ≠ 0) (huj : uj ≠ 0) :
    ellFactorB p q t k₁ k₂ kj (q ^ r * u₂) u₂ uj =
      ellFactorB p q t ((k₂ : ℤ) - r).toNat ((k₁ : ℤ) + r).toNat kj (q ^ r * u₂) u₂ uj := by
  have h1 := ellPoch_ratio_shift_mul (p := p) hq t⁻¹ (q ^ (-(kj : ℤ)) * (u₂ / uj)) hm hn
  simp only [show q ^ r * (q ^ (-(kj : ℤ)) * (u₂ / uj)) = q ^ (-(kj : ℤ)) * (q ^ r * u₂ / uj) by
      ring,
    show t⁻¹ * (q ^ (-(kj : ℤ)) * (q ^ r * u₂ / uj)) = t⁻¹ * q ^ (-(kj : ℤ)) * (q ^ r * u₂ / uj)
      by ring,
    show t⁻¹ * (q ^ (-(kj : ℤ)) * (u₂ / uj)) = t⁻¹ * q ^ (-(kj : ℤ)) * (u₂ / uj) by ring] at h1
  have h2a : q ^ (-(k₁ : ℤ)) * (uj / (q ^ r * u₂)) =
      q ^ (-(((k₁ : ℤ) + r).toNat : ℤ)) * (uj / u₂) := by
    rw [Int.toNat_of_nonneg hm]; field_simp [hq, hu₂, huj]; rw [← zpow_add₀ hq]; congr 1; ring
  have h2b : q ^ (-(((k₂ : ℤ) - r).toNat : ℤ)) * (uj / (q ^ r * u₂)) =
      q ^ (-(k₂ : ℤ)) * (uj / u₂) := by
    rw [Int.toNat_of_nonneg hn]; field_simp [hq, hu₂, huj]; rw [← zpow_add₀ hq]; congr 1; ring
  have h2a' : t⁻¹ * q ^ (-(k₁ : ℤ)) * (uj / (q ^ r * u₂)) =
      t⁻¹ * q ^ (-(((k₁ : ℤ) + r).toNat : ℤ)) * (uj / u₂) := by rw [mul_assoc t⁻¹, h2a, ← mul_assoc]
  have h2b' : t⁻¹ * q ^ (-(((k₂ : ℤ) - r).toNat : ℤ)) * (uj / (q ^ r * u₂)) =
      t⁻¹ * q ^ (-(k₂ : ℤ)) * (uj / u₂) := by rw [mul_assoc t⁻¹, h2b, ← mul_assoc]
  simp only [ellFactorB]; rw [h1, h2a, h2b, h2a', h2b']; ring
private theorem ellPoch_erase_factor (z p q : ℂ) {m s : ℕ} (hs : s < m) :
    ellipticQPochhammer z p q m =
      TauCeti.qTheta p (q ^ s * z) *
        ∏ j ∈ (Finset.range m).erase s, TauCeti.qTheta p (q ^ j * z) := by
  rw [ellipticQPochhammer_def, ← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hs)]
private theorem eventually_qTheta_ne_zero_nhdsNE_one {p : ℂ} (hp : ‖p‖ < 1) :
    ∀ᶠ w in 𝓝[≠] (1 : ℂ), TauCeti.qTheta p w ≠ 0 := by
  have hL : -(∏' n : ℕ, (1 - p ^ (n + 1))) ^ 2 ≠ 0 :=
    neg_ne_zero.mpr (pow_ne_zero 2 (TauCeti.tprod_one_sub_pow_ne_zero hp))
  filter_upwards [(TauCeti.hasDerivAt_qTheta_one hp).tendsto_slope.eventually_ne hL,
    self_mem_nhdsWithin] with w hw _ h0
  exact hw (by simp [slope_def_field, h0])
private theorem continuousAt_ellFactorA_aux {p q : ℂ} (hp : ‖p‖ < 1) (hq : q ≠ 0)
    {a₁ a₂ a₃ a₄ b₁ b₂ b₃ : ℂ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (ha₄ : a₄ ≠ 0)
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hb₃ : b₃ ≠ 0) (k₁ k₂ : ℕ) (c : ℤ) (s : Finset ℕ)
    (hden : ellipticQPochhammer b₁ p q k₁ * ellipticQPochhammer b₂ p q k₂ *
      ellipticQPochhammer b₃ p q k₂ * ∏ j ∈ s, TauCeti.qTheta p (q ^ j * q ^ c) ≠ 0) :
    ContinuousAt (fun w : ℂ ↦
      (ellipticQPochhammer (a₁ * w) p q k₁ * ellipticQPochhammer (a₂ * w⁻¹) p q k₂ *
        ellipticQPochhammer (a₃ * w⁻¹) p q k₂ * ellipticQPochhammer (a₄ * w) p q k₁) /
      (ellipticQPochhammer (b₁ * w) p q k₁ * ellipticQPochhammer (b₂ * w⁻¹) p q k₂ *
        ellipticQPochhammer (b₃ * w⁻¹) p q k₂ *
        ∏ j ∈ s, TauCeti.qTheta p (q ^ j * (q ^ c * w)))) 1 := by
  have hfwd : ∀ (a : ℂ), a ≠ 0 → ∀ m : ℕ,
      ContinuousAt (fun w : ℂ ↦ ellipticQPochhammer (a * w) p q m) 1 := fun a ha m ↦
    (ellPoch_comp_analyticAt hp hq (analyticAt_const.fun_mul analyticAt_id)
      (by simpa using ha) m).continuousAt
  have hinv : ∀ (a : ℂ), a ≠ 0 → ∀ m : ℕ,
      ContinuousAt (fun w : ℂ ↦ ellipticQPochhammer (a * w⁻¹) p q m) 1 := fun a ha m ↦
    (ellPoch_comp_analyticAt hp hq (analyticAt_const.fun_mul (analyticAt_id.inv one_ne_zero))
      (by simpa using ha) m).continuousAt
  have hP : ContinuousAt (fun w : ℂ ↦ ∏ j ∈ s, TauCeti.qTheta p (q ^ j * (q ^ c * w))) 1 :=
    (Finset.analyticAt_fun_prod s fun j _ ↦
      ((TauCeti.differentiableOn_qTheta hp).analyticAt (isOpen_compl_singleton.mem_nhds
        (by simp [pow_ne_zero j hq, zpow_ne_zero _ hq]))).fun_comp
        (analyticAt_const.fun_mul (analyticAt_const.fun_mul analyticAt_id))).continuousAt
  refine ((((hfwd a₁ ha₁ k₁).mul (hinv a₂ ha₂ k₂)).mul (hinv a₃ ha₃ k₂)).mul
    (hfwd a₄ ha₄ k₁)).div
    ((((hfwd b₁ hb₁ k₁).mul (hinv b₂ hb₂ k₂)).mul (hinv b₃ hb₃ k₂)).mul hP) ?_
  simpa only [mul_one, inv_one] using hden
private theorem ellPoch_q_ne_zero {p q : ℂ} (hp : ‖p‖ < 1)
    (hq_pow : ∀ s : ℤ, s ≠ 0 → ∀ m : ℤ, q ^ s ≠ p ^ m) (m : ℕ) :
    ellipticQPochhammer q p q m ≠ 0 :=
  ellipticQPochhammer_ne_zero hp fun j _ m' ↦ by
    rw [← pow_succ, ← zpow_natCast]; exact hq_pow (j + 1 : ℕ) (by positivity) m'
private theorem ellPoch_zpow_ne_zero {p q : ℂ} (hp : ‖p‖ < 1) (hq : q ≠ 0)
    (hq_pow : ∀ s : ℤ, s ≠ 0 → ∀ m : ℤ, q ^ s ≠ p ^ m)
    {a : ℕ} {b : ℤ} (hne : ∀ j < a, (j : ℤ) + b ≠ 0) :
    ellipticQPochhammer (q ^ b) p q a ≠ 0 :=
  ellipticQPochhammer_ne_zero hp fun j hj m' ↦ by
    rw [← zpow_natCast, ← zpow_add₀ hq]; exact hq_pow _ (hne j hj) m'
private theorem ellFactorA_reflect_limit {p q t : ℂ} (hp : ‖p‖ < 1) (hq : q ≠ 0) (ht : t ≠ 0)
    (hq_pow : ∀ s : ℤ, s ≠ 0 → ∀ m : ℤ, q ^ s ≠ p ^ m)
    {k₁ k₂ : ℕ} {r : ℤ} (hm : 0 ≤ (k₁ : ℤ) + r) (hn : 0 ≤ (k₂ : ℤ) - r)
    (hs0_lt : ((k₂ : ℤ) - r).toNat < k₁) :
    let k₁' := ((k₂ : ℤ) - r).toNat; let k₂' := ((k₁ : ℤ) + r).toNat
    let s₀ := ((k₂ : ℤ) - r).toNat; let s₁ := k₂
    let P₁ := ∏ j ∈ (Finset.range k₁).erase s₀,
      TauCeti.qTheta p (q ^ j * (q ^ (-(k₂ : ℤ)) * q ^ r))
    let P₂ := ∏ j ∈ (Finset.range k₂').erase s₁,
      TauCeti.qTheta p (q ^ j * (q ^ (-(k₁' : ℤ)) * q ^ (-r)))
    (ellipticQPochhammer (q * t) p q k₁ * ellipticQPochhammer (q * t) p q k₂ *
        ellipticQPochhammer (t⁻¹ * q ^ (-(k₂ : ℤ)) * q ^ r) p q k₁ *
        ellipticQPochhammer (t⁻¹ * q ^ (-(k₁ : ℤ)) * q ^ (-r)) p q k₂) /
      (ellipticQPochhammer q p q k₁ * ellipticQPochhammer q p q k₂ *
        P₁ * ellipticQPochhammer (q ^ (-(k₁ : ℤ)) * q ^ (-r)) p q k₂) =
      (ellipticQPochhammer (q * t) p q k₁' * ellipticQPochhammer (q * t) p q k₂' *
          ellipticQPochhammer (t⁻¹ * q ^ (-(k₂' : ℤ)) * q ^ r) p q k₁' *
          ellipticQPochhammer (t⁻¹ * q ^ (-(k₁' : ℤ)) * q ^ (-r)) p q k₂') /
        (ellipticQPochhammer q p q k₁' * ellipticQPochhammer q p q k₂' *
          ellipticQPochhammer (q ^ (-(k₂' : ℤ)) * q ^ r) p q k₁' * P₂) := by
  intro k₁' k₂' s₀ s₁ P₁ P₂; have hs1_lt : s₁ < k₂' := by dsimp [s₁, k₂']; omega
  have hpow_q := ellPoch_q_ne_zero hp hq_pow; let E := fun a m ↦ ellipticQPochhammer a p q m
  let LHS_fn : ℂ → ℂ := fun w ↦
    (E (t * q * w) k₁ * E (t⁻¹ * q ^ (-((k₁ : ℤ) + r)) * w⁻¹) k₂ *
        E (t * q * w⁻¹) k₂ * E (t⁻¹ * q ^ (-((k₂ : ℤ) - r)) * w) k₁) /
      (E (q * w) k₁ * E (q ^ (-((k₁ : ℤ) + r)) * w⁻¹) k₂ * E (q * w⁻¹) k₂ *
        ∏ j ∈ (Finset.range k₁).erase s₀, TauCeti.qTheta p (q ^ j * (q ^ (-((k₂ : ℤ) - r)) * w)))
  let RHS_fn : ℂ → ℂ := fun w ↦
    (E (t * q * w) k₂' * E (t⁻¹ * q ^ (-(k₁ : ℤ)) * w⁻¹) k₁' *
        E (t * q * w⁻¹) k₁' * E (t⁻¹ * q ^ (-(k₂ : ℤ)) * w) k₂') /
      (E (q * w) k₂' * E (q ^ (-(k₁ : ℤ)) * w⁻¹) k₁' * E (q * w⁻¹) k₁' *
        ∏ j ∈ (Finset.range k₂').erase s₁, TauCeti.qTheta p (q ^ j * (q ^ (-(k₂ : ℤ)) * w)))
  have hev_eq : ∀ᶠ w in 𝓝[≠] (1 : ℂ), LHS_fn w = RHS_fn w := by
    filter_upwards [eventually_qTheta_ne_zero_nhdsNE_one hp,
      (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).eventually_ne one_ne_zero] with
      w hqw hw0
    have hr1 := ellipticQPochhammer_ratio_reflect (p := p) ht hw0 hq hm hn (m := k₁) (n := k₂)
      (s := r)
    have hr2 := ellipticQPochhammer_ratio_reflect (p := p) ht (inv_ne_zero hw0) hq
      (show 0 ≤ (k₂ : ℤ) + (-r) by omega) (show 0 ≤ (k₁ : ℤ) - (-r) by omega)
      (m := k₂) (n := k₁) (s := -r)
    rw [inv_inv, neg_neg, show (k₂ : ℤ) + (-r) = (k₂ : ℤ) - r by ring,
      show (k₁ : ℤ) - (-r) = (k₁ : ℤ) + r by ring] at hr2
    have hsp : ∀ {m s : ℕ} {b : ℤ}, s < m → (s : ℤ) + b = 0 → E (q ^ b * w) m =
        TauCeti.qTheta p w * ∏ j ∈ (Finset.range m).erase s,
          TauCeti.qTheta p (q ^ j * (q ^ b * w)) := fun hs hsb ↦ by
      dsimp only [E]; rw [ellPoch_erase_factor _ p q hs]; congr 1
      rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hq, hsb, zpow_zero, one_mul]
    have h12 := congrArg (fun x : ℂ ↦ x * TauCeti.qTheta p w) (congrArg₂ (· * ·) hr1 hr2)
    change ((E _ k₁ * E _ k₂) / (E _ k₁ * E _ k₂)) * ((E _ k₂ * E _ k₁) / (E _ k₂ * E _ k₁)) * _ =
      (t ^ (-r) * ((E _ k₂' * E _ k₁') / (E _ k₂' * E _ k₁'))) *
        (t ^ r * ((E _ k₁' * E _ k₂') / (E _ k₁' * E _ k₂'))) * _ at h12
    simp only [id_eq] at h12
    rw [hsp hs0_lt (by omega), hsp hs1_lt (by omega)] at h12
    have hcancel : ∀ {c₁ c₂ a₁ a₂ a₃ a₄ b₁ b₂ d : ℂ}, c₁ * c₂ = 1 →
        (c₁ * ((a₁ * a₂) / b₁)) * (c₂ * ((a₃ * a₄) / (b₂ * (TauCeti.qTheta p w * d)))) *
          TauCeti.qTheta p w = (a₁ * a₂ * a₃ * a₄) / (b₁ * b₂ * d) :=
      fun {c₁ c₂ a₁ a₂ a₃ a₄ b₁ b₂ d} hs ↦ by
        rw [show (c₁ * ((a₁ * a₂) / b₁)) * (c₂ * ((a₃ * a₄) / (b₂ * (TauCeti.qTheta p w * d)))) *
              TauCeti.qTheta p w = (c₁ * c₂) * (((a₁ * a₂ * a₃ * a₄) * TauCeti.qTheta p w) /
              ((b₁ * b₂ * d) * TauCeti.qTheta p w)) by ring, hs, one_mul, mul_div_mul_right _ _ hqw]
    have hL_eq : ((E (t * q * w) k₁ * E (t⁻¹ * q ^ (-((k₁ : ℤ) + r)) * w⁻¹) k₂) /
          (E (q * w) k₁ * E (q ^ (-((k₁ : ℤ) + r)) * w⁻¹) k₂)) *
        ((E (t * q * w⁻¹) k₂ * E (t⁻¹ * q ^ (-((k₂ : ℤ) - r)) * w) k₁) /
          (E (q * w⁻¹) k₂ * (TauCeti.qTheta p w * ∏ j ∈ (Finset.range k₁).erase s₀,
            TauCeti.qTheta p (q ^ j * (q ^ (-((k₂ : ℤ) - r)) * w))))) *
        TauCeti.qTheta p w = LHS_fn w := by
      simpa only [one_mul] using hcancel (c₁ := 1) (c₂ := 1) (one_mul 1)
    have hR_eq : (t ^ (-r) * ((E (t * q * w) k₂' * E (t⁻¹ * q ^ (-(k₁ : ℤ)) * w⁻¹) k₁') /
          (E (q * w) k₂' * E (q ^ (-(k₁ : ℤ)) * w⁻¹) k₁'))) *
        (t ^ r * ((E (t * q * w⁻¹) k₁' * E (t⁻¹ * q ^ (-(k₂ : ℤ)) * w) k₂') /
          (E (q * w⁻¹) k₁' * (TauCeti.qTheta p w * ∏ j ∈ (Finset.range k₂').erase s₁,
            TauCeti.qTheta p (q ^ j * (q ^ (-(k₂ : ℤ)) * w)))))) *
        TauCeti.qTheta p w = RHS_fn w :=
      hcancel (by rw [← zpow_add₀ ht, neg_add_cancel, zpow_zero])
    exact (hL_eq.symm.trans h12).trans hR_eq
  have hP_ne : ∀ (m s : ℕ) (b : ℤ), (∀ j ∈ (Finset.range m).erase s, (j : ℤ) + b ≠ 0) →
      (∏ j ∈ (Finset.range m).erase s, TauCeti.qTheta p (q ^ j * q ^ b)) ≠ 0 :=
    fun m s b hne ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ TauCeti.qTheta_ne_zero hp fun m' ↦ by
      rw [← zpow_natCast, ← zpow_add₀ hq]; exact hq_pow _ (hne j hj) m'
  have hcL : ContinuousAt LHS_fn 1 := continuousAt_ellFactorA_aux hp hq
    (mul_ne_zero ht hq) (mul_ne_zero (inv_ne_zero ht) (zpow_ne_zero _ hq)) (mul_ne_zero ht hq)
    (mul_ne_zero (inv_ne_zero ht) (zpow_ne_zero _ hq)) hq (zpow_ne_zero _ hq) hq k₁ k₂
    (-((k₂ : ℤ) - r)) ((Finset.range k₁).erase s₀)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (hpow_q k₁)
      (ellPoch_zpow_ne_zero hp hq hq_pow fun j hj ↦ by omega)) (hpow_q k₂))
      (hP_ne _ _ _ fun j hj ↦ by
        rw [Finset.mem_erase, Finset.mem_range] at hj; dsimp [s₀] at hj; omega))
  have hcR : ContinuousAt RHS_fn 1 := continuousAt_ellFactorA_aux hp hq
    (mul_ne_zero ht hq) (mul_ne_zero (inv_ne_zero ht) (zpow_ne_zero _ hq)) (mul_ne_zero ht hq)
    (mul_ne_zero (inv_ne_zero ht) (zpow_ne_zero _ hq)) hq (zpow_ne_zero _ hq) hq k₂' k₁'
    (-(k₂ : ℤ)) ((Finset.range k₂').erase s₁)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (hpow_q k₂')
      (ellPoch_zpow_ne_zero hp hq hq_pow fun j hj ↦ by dsimp [k₁'] at hj; omega)) (hpow_q k₁'))
      (hP_ne _ _ _ fun j hj ↦ by
        rw [Finset.mem_erase, Finset.mem_range] at hj; dsimp [s₁] at hj; omega))
  have heq1 : LHS_fn 1 = RHS_fn 1 :=
    tendsto_nhds_unique (hcL.tendsto.mono_left nhdsWithin_le_nhds)
      ((hcR.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev_eq.mono fun _ h ↦ h.symm))
  have hpow : ∀ a b : ℤ, q ^ (a + b) = q ^ a * q ^ b := fun _ _ ↦ zpow_add₀ hq _ _
  have h1L : q ^ (-((k₁ : ℤ) + r)) = q ^ (-(k₁ : ℤ)) * q ^ (-r) := by rw [neg_add, hpow]
  have h2L : q ^ (-((k₂ : ℤ) - r)) = q ^ (-(k₂ : ℤ)) * q ^ r := by
    rw [neg_sub, sub_eq_add_neg, add_comm, hpow]
  have h1R : q ^ (-(k₁ : ℤ)) = q ^ (-(k₂' : ℤ)) * q ^ r := by
    rw [show (k₂' : ℤ) = (k₁ : ℤ) + r from Int.toNat_of_nonneg hm, ← hpow]; congr 1; ring
  have h2R : q ^ (-(k₂ : ℤ)) = q ^ (-(k₁' : ℤ)) * q ^ (-r) := by
    rw [show (k₁' : ℤ) = (k₂ : ℤ) - r from Int.toNat_of_nonneg hn, ← hpow]; congr 1; ring
  have hL_eval : LHS_fn 1 = (E (q * t) k₁ * E (q * t) k₂ * E (t⁻¹ * q ^ (-(k₂ : ℤ)) * q ^ r) k₁ *
        E (t⁻¹ * q ^ (-(k₁ : ℤ)) * q ^ (-r)) k₂) /
      (E q k₁ * E q k₂ * P₁ * E (q ^ (-(k₁ : ℤ)) * q ^ (-r)) k₂) := by
    dsimp only [LHS_fn, P₁]; simp only [mul_one, inv_one, h1L, h2L, mul_comm t q]
    rw [← mul_assoc t⁻¹, ← mul_assoc t⁻¹]; ring
  have hR_eval : RHS_fn 1 = (E (q * t) k₁' * E (q * t) k₂' *
        E (t⁻¹ * q ^ (-(k₂' : ℤ)) * q ^ r) k₁' * E (t⁻¹ * q ^ (-(k₁' : ℤ)) * q ^ (-r)) k₂') /
      (E q k₁' * E q k₂' * E (q ^ (-(k₂' : ℤ)) * q ^ r) k₁' * P₂) := by
    dsimp only [RHS_fn, P₂]; simp only [mul_one, inv_one, h1R, h2R, mul_comm t q]
    rw [← mul_assoc t⁻¹, ← mul_assoc t⁻¹]; ring
  exact (hL_eval.symm.trans heq1).trans hR_eval
private theorem q_zpow_mul_ne_p {p q u : ℂ} (v : ℂ) (hq : q ≠ 0)
    (huv : ∀ s m : ℤ, q ^ s * (u / v) ≠ p ^ m) (a b : ℤ) (s : ℕ) (m : ℤ) :
    q ^ s * (q ^ a * (q ^ b * u / v)) ≠ p ^ m := by
  rw [show q ^ s * (q ^ a * (q ^ b * u / v)) = q ^ ((s : ℤ) + a + b) * (u / v) by
    rw [← zpow_natCast, mul_div_assoc (q ^ b), ← mul_assoc (q ^ a), ← zpow_add₀ hq,
      ← mul_assoc (q ^ (s : ℤ)), ← zpow_add₀ hq, add_assoc]]
  exact huv _ m
private theorem q_zpow_div_ne_p {p q u z : ℂ} (hq : q ≠ 0)
    (huv : ∀ s m : ℤ, q ^ s * (u / z) ≠ p ^ m) (a b : ℤ) (s : ℕ) (m : ℤ) :
    q ^ s * (q ^ a * (u / (q ^ b * z))) ≠ p ^ m := by
  rw [show q ^ s * (q ^ a * (u / (q ^ b * z))) = q ^ ((s : ℤ) + a - b) * (u / z) by
    rw [← zpow_natCast, mul_comm (q ^ b) z, div_mul_eq_div_div, div_eq_mul_inv (u / z),
      ← zpow_neg, mul_comm (u / z) (q ^ (-b)), ← mul_assoc (q ^ a), ← zpow_add₀ hq,
      ← mul_assoc (q ^ (s : ℤ)), ← zpow_add₀ hq, ← add_assoc, ← sub_eq_add_neg]]
  exact huv _ m
private theorem qTheta_prod_analyticAt {p q z₀ u₂ : ℂ} (hp : ‖p‖ < 1) (hq : q ≠ 0)
    (hz₀ : z₀ ≠ 0) (hu₂ : u₂ ≠ 0) (b : ℤ) (s : Finset ℕ) (fwd : Bool) :
    AnalyticAt ℂ (fun z ↦ ∏ j ∈ s, TauCeti.qTheta p
      (q ^ j * (q ^ b * (if fwd then z / u₂ else u₂ / z)))) z₀ := by
  refine Finset.analyticAt_fun_prod s fun j _ ↦ ?_
  have harg : AnalyticAt ℂ (fun z ↦ q ^ j * (q ^ b * (if fwd then z / u₂ else u₂ / z))) z₀ := by
    cases fwd
    · exact analyticAt_const.fun_mul (analyticAt_const.fun_mul
        (analyticAt_const.fun_div (analyticAt_fun_id z₀) hz₀))
    · exact analyticAt_const.fun_mul (analyticAt_const.fun_mul
        ((analyticAt_fun_id z₀).fun_div analyticAt_const hu₂))
  have h0 : q ^ j * (q ^ b * (if fwd then z₀ / u₂ else u₂ / z₀)) ≠ 0 := by
    cases fwd <;> exact mul_ne_zero (pow_ne_zero j hq) (mul_ne_zero (zpow_ne_zero _ hq)
      (by first | exact div_ne_zero hz₀ hu₂ | exact div_ne_zero hu₂ hz₀))
  exact AnalyticAt.fun_comp (g := TauCeti.qTheta p)
    (f := fun z ↦ q ^ j * (q ^ b * (if fwd then z / u₂ else u₂ / z)))
    ((TauCeti.differentiableOn_qTheta hp).analyticAt (isOpen_compl_singleton.mem_nhds h0)) harg
private theorem ellPairedH_analyticAt {n : ℕ} {p q t z₀ : ℂ} (hp : ‖p‖ < 1) (hq : q ≠ 0)
    (ht : t ≠ 0) (hz₀ : z₀ ≠ 0) {u v : Fin n → ℂ} {i₁ i₂ : Fin n} (hu₂ : u i₂ ≠ 0)
    (S : Finset (Fin n)) (k : Fin n → ℕ)
    (hB : ∀ j ∈ S, AnalyticAt ℂ (fun z ↦ ellFactorB p q t (k i₁) (k i₂) (k j) z (u i₂) (u j)) z₀)
    (hC : ∀ a : Fin n, AnalyticAt ℂ (fun z ↦ ellFactorC p q t (k i₁) (k i₂) z (u i₂) (v a)) z₀)
    {D : ℂ → ℂ} (hD_ana : AnalyticAt ℂ D z₀) (hD_ne : D z₀ ≠ 0) :
    AnalyticAt ℂ (fun z ↦ (ellRestConst p q t u v k i₁ i₂ *
        (∏ j ∈ S, ellFactorB p q t (k i₁) (k i₂) (k j) z (u i₂) (u j)) *
        (∏ a : Fin n, ellFactorC p q t (k i₁) (k i₂) z (u i₂) (v a)) *
        (ellipticQPochhammer (q * t) p q (k i₁) * ellipticQPochhammer (q * t) p q (k i₂) *
          ellipticQPochhammer (t⁻¹ * q ^ (-(k i₂ : ℤ)) * (z / u i₂)) p q (k i₁) *
          ellipticQPochhammer (t⁻¹ * q ^ (-(k i₁ : ℤ)) * (u i₂ / z)) p q (k i₂))) / D z) z₀ := by
  have hazu : AnalyticAt ℂ
      (fun z ↦ ellipticQPochhammer (t⁻¹ * q ^ (-(k i₂ : ℤ)) * (z / u i₂)) p q (k i₁)) z₀ :=
    ellPoch_comp_analyticAt hp hq
      (analyticAt_const.fun_mul ((analyticAt_fun_id z₀).fun_div analyticAt_const hu₂))
      (mul_ne_zero (mul_ne_zero (inv_ne_zero ht) (zpow_ne_zero _ hq)) (div_ne_zero hz₀ hu₂)) _
  have hauz : AnalyticAt ℂ
      (fun z ↦ ellipticQPochhammer (t⁻¹ * q ^ (-(k i₁ : ℤ)) * (u i₂ / z)) p q (k i₂)) z₀ :=
    ellPoch_comp_analyticAt hp hq
      (analyticAt_const.fun_mul (analyticAt_const.fun_div (analyticAt_fun_id z₀) hz₀))
      (mul_ne_zero (mul_ne_zero (inv_ne_zero ht) (zpow_ne_zero _ hq)) (div_ne_zero hu₂ hz₀)) _
  exact (((analyticAt_const.fun_mul (Finset.analyticAt_fun_prod S hB)).fun_mul
    (Finset.analyticAt_fun_prod Finset.univ fun a _ ↦ hC a)).fun_mul
    ((analyticAt_const.fun_mul hazu).fun_mul hauz)).fun_div hD_ana hD_ne
private theorem removable_qTheta_quot {p z₀ : ℂ} (hp : ‖p‖ < 1) (hz₀ : z₀ ≠ 0) {h1 h2 : ℂ → ℂ}
    (hh1 : AnalyticAt ℂ h1 z₀) (hh2 : AnalyticAt ℂ h2 z₀) (heq : h1 z₀ = h2 z₀) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G z₀ ∧ ∀ᶠ z in 𝓝[≠] z₀,
      (h1 z - (z / z₀) * h2 z) / TauCeti.qTheta p (z / z₀) = G z := by
  let H : ℂ → ℂ := fun z ↦ h1 z - (z / z₀) * h2 z
  let D : ℂ → ℂ := fun z ↦ TauCeti.qTheta p (z / z₀)
  have hH_ana : AnalyticAt ℂ H z₀ :=
    hh1.fun_sub (((analyticAt_fun_id z₀).fun_div analyticAt_const hz₀).fun_mul hh2)
  have hD_ana : AnalyticAt ℂ D z₀ :=
    ((TauCeti.differentiableOn_qTheta hp).analyticAt
      (isOpen_compl_singleton.mem_nhds one_ne_zero)).fun_comp_of_eq
      ((analyticAt_fun_id z₀).fun_div analyticAt_const hz₀) (div_self hz₀)
  have hD_deriv_ne : deriv D z₀ ≠ 0 := by
    have hdiv : HasDerivAt (fun z : ℂ ↦ z / z₀) (1 / z₀) z₀ := by
      simpa only [id] using (hasDerivAt_id z₀).div_const z₀
    have h : HasDerivAt D (-(∏' m : ℕ, (1 - p ^ (m + 1))) ^ 2 * (1 / z₀)) z₀ :=
      (TauCeti.hasDerivAt_qTheta_one hp).comp_of_eq z₀ hdiv (div_self hz₀).symm
    rw [h.deriv]; exact mul_ne_zero
      (neg_ne_zero.mpr (pow_ne_zero 2 (TauCeti.tprod_one_sub_pow_ne_zero hp))) (by simp [hz₀])
  refine ⟨fun z ↦ dslope H z₀ z / dslope D z₀ z, (hH_ana.dslope z₀).fun_div (hD_ana.dslope z₀)
    (by simpa only [dslope_same] using hD_deriv_ne), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hzz0
  rw [dslope_of_ne H hzz0, dslope_of_ne D hzz0, slope_def_field, slope_def_field,
    show H z₀ = 0 by simp [H, div_self hz₀, heq], show D z₀ = 0 by simp [D, hz₀],
    sub_zero, sub_zero, div_div_div_cancel_right₀ (sub_ne_zero.mpr hzz0)]

/-- **Elliptic Lemma 1 (paired terms)**: for `k ∈ groupI n K i₁ i₂ r`, the sum of the `k`-th and
`(swapShift i₁ i₂ r k)`-th terms of `ellSumU` has an analytic extension at `u i₁ = q ^ r * u i₂`. -/
theorem ellTermU_paired_analyticAt_extension {p q t : ℂ} (hp : ‖p‖ < 1)
    (hq : q ≠ 0) (ht : t ≠ 0) (hq_pow : ∀ s : ℤ, s ≠ 0 → ∀ m : ℤ, q ^ s ≠ p ^ m)
    {n K : ℕ} {u v : Fin n → ℂ} {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂)
    (hu_ne : ∀ j ≠ i₁, u j ≠ 0)
    (hu_diag : ∀ i ≠ i₁, ∀ j ≠ i₁, i ≠ j → ∀ s m : ℤ, q ^ s * (u i / u j) ≠ p ^ m)
    (hv_ne : ∀ a, v a ≠ 0)
    (huv : ∀ j ≠ i₁, ∀ a : Fin n, ∀ s m : ℤ, q ^ s * (u j / v a) ≠ p ^ m)
    (r : ℤ) {k : Fin n → ℕ} (hk : k ∈ groupI n K i₁ i₂ r) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G (q ^ r * u i₂) ∧
      ∀ᶠ z in 𝓝[≠] (q ^ r * u i₂),
        ellTermU p q t (Function.update u i₁ z) v k +
          ellTermU p q t (Function.update u i₁ z) v (swapShift i₁ i₂ r k) = G z := by
  rw [mem_groupI] at hk; rcases hk with ⟨_, hlo, hhi⟩
  have hm : 0 ≤ (k i₁ : ℤ) + r := by omega
  have hn : 0 ≤ (k i₂ : ℤ) - r := by omega
  let z₀ : ℂ := q ^ r * u i₂; have hu₂_ne : u i₂ ≠ 0 := hu_ne i₂ hi.symm
  have hz₀ : z₀ ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq) hu₂_ne
  let k' := swapShift i₁ i₂ r k
  have hk'1 : k' i₁ = ((k i₂ : ℤ) - r).toNat := swapShift_apply_left hi r k
  have hk'2 : k' i₂ = ((k i₁ : ℤ) + r).toNat := swapShift_apply_right i₁ i₂ r k
  have hs0_lt : ((k i₂ : ℤ) - r).toNat < k i₁ := by omega
  let s₀ := ((k i₂ : ℤ) - r).toNat; let s₁ := k i₂
  have hs1_lt : s₁ < k' i₂ := by dsimp [s₁, hk'2]; omega
  let S := (Finset.univ.erase i₁).erase i₂; have hpow_q := ellPoch_q_ne_zero hp hq_pow
  have hB_ana : ∀ k0 : Fin n → ℕ, ∀ j ∈ S, AnalyticAt ℂ
      (fun z ↦ ellFactorB p q t (k0 i₁) (k0 i₂) (k0 j) z (u i₂) (u j)) z₀ := fun k0 j hj ↦ by
    have hj2 : j ≠ i₂ := (Finset.mem_erase.mp hj).1
    have hj1 : j ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    exact ellFactorB_analyticAt hp hq (k0 i₁) (k0 i₂) (k0 j) hz₀ (hu_ne j hj1)
      (ellipticQPochhammer_ne_zero hp fun s _ m' ↦
        q_zpow_mul_ne_p (u j) hq (hu_diag i₂ hi.symm j hj1 hj2.symm) (-(k0 j : ℤ)) r s m')
      (ellipticQPochhammer_ne_zero hp fun s _ m' ↦
        q_zpow_div_ne_p hq (hu_diag j hj1 i₂ hi.symm hj2) (-(k0 i₁ : ℤ)) r s m')
  have hC_ana : ∀ k0 : Fin n → ℕ, ∀ a : Fin n, AnalyticAt ℂ
      (fun z ↦ ellFactorC p q t (k0 i₁) (k0 i₂) z (u i₂) (v a)) z₀ := fun k0 a ↦
    (ellPoch_ratio_analyticAt hp hq t ((analyticAt_fun_id z₀).fun_div analyticAt_const (hv_ne a))
      (div_ne_zero hz₀ (hv_ne a)) (k0 i₁)
      (ellipticQPochhammer_ne_zero hp fun s _ m' ↦ by
        simpa only [zpow_zero, one_mul] using
          q_zpow_mul_ne_p (v a) hq (huv i₂ hi.symm a) 0 r s m')).fun_mul analyticAt_const
  let P1 : ℂ → ℂ := fun z ↦ ∏ j ∈ (Finset.range (k i₁)).erase s₀,
    TauCeti.qTheta p (q ^ j * (q ^ (-(k i₂ : ℤ)) * (z / u i₂)))
  let P2 : ℂ → ℂ := fun z ↦ ∏ j ∈ (Finset.range (k' i₂)).erase s₁,
    TauCeti.qTheta p (q ^ j * (q ^ (-(k' i₁ : ℤ)) * (u i₂ / z)))
  have hz_u : z₀ / u i₂ = q ^ r := by dsimp only [z₀]; rw [mul_div_cancel_right₀ _ hu₂_ne]
  have hu_z : u i₂ / z₀ = q ^ (-r) := by
    dsimp only [z₀]; rw [mul_comm (q ^ r), div_mul_eq_div_div, div_self hu₂_ne, one_div, ← zpow_neg]
  have hP1_ne : P1 z₀ ≠ 0 := by
    change (∏ j ∈ (Finset.range (k i₁)).erase s₀,
      TauCeti.qTheta p (q ^ j * (q ^ (-(k i₂ : ℤ)) * (z₀ / u i₂)))) ≠ 0
    rw [hz_u]; refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ TauCeti.qTheta_ne_zero hp fun m' ↦ ?_
    rw [Finset.mem_erase, Finset.mem_range] at hj
    rw [show q ^ j * (q ^ (-(k i₂ : ℤ)) * q ^ r) = q ^ ((j : ℤ) - k i₂ + r) by
      rw [← zpow_natCast, ← mul_assoc, ← zpow_add₀ hq, ← zpow_add₀ hq, sub_eq_add_neg]]
    exact hq_pow _ (by dsimp [s₀] at hj; omega) m'
  have hP2_ne : P2 z₀ ≠ 0 := by
    change (∏ j ∈ (Finset.range (k' i₂)).erase s₁,
      TauCeti.qTheta p (q ^ j * (q ^ (-(k' i₁ : ℤ)) * (u i₂ / z₀)))) ≠ 0
    rw [hu_z]; refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ TauCeti.qTheta_ne_zero hp fun m' ↦ ?_
    rw [Finset.mem_erase, Finset.mem_range] at hj
    have hk1' : (k' i₁ : ℤ) = (k i₂ : ℤ) - r := by rw [hk'1]; exact Int.toNat_of_nonneg hn
    rw [show q ^ j * (q ^ (-(k' i₁ : ℤ)) * q ^ (-r)) = q ^ ((j : ℤ) - k i₂) by
      rw [← zpow_natCast, hk1', ← mul_assoc, ← zpow_add₀ hq, ← zpow_add₀ hq]; congr 1; ring]
    exact hq_pow _ (by dsimp [s₁] at hj; omega) m'
  have hden_k2 : ellipticQPochhammer (q ^ (-(k i₁ : ℤ)) * (u i₂ / z₀)) p q (k i₂) ≠ 0 := by
    rw [hu_z, ← zpow_add₀ hq]; exact ellPoch_zpow_ne_zero hp hq hq_pow fun j hj ↦ by omega
  have hden_k1' : ellipticQPochhammer (q ^ (-(k' i₂ : ℤ)) * (z₀ / u i₂)) p q (k' i₁) ≠ 0 := by
    rw [hz_u, ← zpow_add₀ hq]; refine ellPoch_zpow_ne_zero hp hq hq_pow fun j hj ↦ ?_
    rw [hk'1] at hj; rw [hk'2, Int.toNat_of_nonneg hm]; omega
  let E := fun a m ↦ ellipticQPochhammer a p q m
  let h1 : ℂ → ℂ := fun z ↦ (ellRestConst p q t u v k i₁ i₂ *
      (∏ j ∈ S, ellFactorB p q t (k i₁) (k i₂) (k j) z (u i₂) (u j)) *
      (∏ a : Fin n, ellFactorC p q t (k i₁) (k i₂) z (u i₂) (v a)) *
      (E (q * t) (k i₁) * E (q * t) (k i₂) * E (t⁻¹ * q ^ (-(k i₂ : ℤ)) * (z / u i₂)) (k i₁) *
        E (t⁻¹ * q ^ (-(k i₁ : ℤ)) * (u i₂ / z)) (k i₂))) /
    (E q (k i₁) * E q (k i₂) * P1 z * E (q ^ (-(k i₁ : ℤ)) * (u i₂ / z)) (k i₂))
  let h2 : ℂ → ℂ := fun z ↦ (ellRestConst p q t u v k' i₁ i₂ *
      (∏ j ∈ S, ellFactorB p q t (k' i₁) (k' i₂) (k' j) z (u i₂) (u j)) *
      (∏ a : Fin n, ellFactorC p q t (k' i₁) (k' i₂) z (u i₂) (v a)) *
      (E (q * t) (k' i₁) * E (q * t) (k' i₂) * E (t⁻¹ * q ^ (-(k' i₂ : ℤ)) * (z / u i₂)) (k' i₁) *
        E (t⁻¹ * q ^ (-(k' i₁ : ℤ)) * (u i₂ / z)) (k' i₂))) /
    (E q (k' i₁) * E q (k' i₂) * E (q ^ (-(k' i₂ : ℤ)) * (z / u i₂)) (k' i₁) * P2 z)
  have hh1_ana : AnalyticAt ℂ h1 z₀ := ellPairedH_analyticAt hp hq ht hz₀ hu₂_ne S k (hB_ana k)
    (hC_ana k) ((analyticAt_const.fun_mul (qTheta_prod_analyticAt hp hq hz₀ hu₂_ne (-(k i₂ : ℤ))
      ((Finset.range (k i₁)).erase s₀) true)).fun_mul (ellPoch_comp_analyticAt hp hq
      (analyticAt_const.fun_mul (analyticAt_const.fun_div (analyticAt_fun_id z₀) hz₀))
      (mul_ne_zero (zpow_ne_zero _ hq) (div_ne_zero hu₂_ne hz₀)) (k i₂)))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (hpow_q (k i₁)) (hpow_q (k i₂))) hP1_ne) hden_k2)
  have hh2_ana : AnalyticAt ℂ h2 z₀ := ellPairedH_analyticAt hp hq ht hz₀ hu₂_ne S k' (hB_ana k')
    (hC_ana k') ((analyticAt_const.fun_mul (ellPoch_comp_analyticAt hp hq
      (analyticAt_const.fun_mul ((analyticAt_fun_id z₀).fun_div analyticAt_const hu₂_ne))
      (mul_ne_zero (zpow_ne_zero _ hq) (div_ne_zero hz₀ hu₂_ne)) (k' i₁))).fun_mul
      (qTheta_prod_analyticAt hp hq hz₀ hu₂_ne (-(k' i₁ : ℤ))
        ((Finset.range (k' i₂)).erase s₁) false))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (hpow_q (k' i₁)) (hpow_q (k' i₂))) hden_k1') hP2_ne)
  have hh_eq : h1 z₀ = h2 z₀ := by
    have hconst_eq := ellRestConst_swapShift p q t u v k (i₁ := i₁) (i₂ := i₂) r
    have hB_eq : (∏ j ∈ S, ellFactorB p q t (k i₁) (k i₂) (k j) z₀ (u i₂) (u j)) =
        ∏ j ∈ S, ellFactorB p q t (k' i₁) (k' i₂) (k' j) z₀ (u i₂) (u j) :=
      Finset.prod_congr rfl fun j hj ↦ by
        have hj1 : j ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        rw [hk'1, hk'2]; dsimp only [k']; rw [swapShift_apply_of_ne hj1 (Finset.mem_erase.mp hj).1]
        exact ellFactorB_eq_swapShift hq hm hn hu₂_ne (hu_ne j hj1)
    have hC_eq : (∏ a : Fin n, ellFactorC p q t (k i₁) (k i₂) z₀ (u i₂) (v a)) =
        ∏ a : Fin n, ellFactorC p q t (k' i₁) (k' i₂) z₀ (u i₂) (v a) :=
      Finset.prod_congr rfl fun a _ ↦ by
        rw [hk'1, hk'2]
        simpa only [ellFactorC, show q ^ r * (u i₂ / v a) = q ^ r * u i₂ / v a by ring] using
          ellPoch_ratio_shift_mul (p := p) hq t (u i₂ / v a) hm hn
    have hA_eq := ellFactorA_reflect_limit hp hq ht hq_pow hm hn hs0_lt
    have hmul_div : ∀ a b c : ℂ, a * b / c = a * (b / c) := mul_div_assoc
    have h1_rw : h1 z₀ = (ellRestConst p q t u v k i₁ i₂ *
          (∏ j ∈ S, ellFactorB p q t (k i₁) (k i₂) (k j) z₀ (u i₂) (u j)) *
          (∏ a : Fin n, ellFactorC p q t (k i₁) (k i₂) z₀ (u i₂) (v a))) *
        ((E (q * t) (k i₁) * E (q * t) (k i₂) *
          E (t⁻¹ * q ^ (-(k i₂ : ℤ)) * q ^ r) (k i₁) *
          E (t⁻¹ * q ^ (-(k i₁ : ℤ)) * q ^ (-r)) (k i₂)) /
        (E q (k i₁) * E q (k i₂) * (∏ j ∈ (Finset.range (k i₁)).erase s₀,
          TauCeti.qTheta p (q ^ j * (q ^ (-(k i₂ : ℤ)) * q ^ r))) *
          E (q ^ (-(k i₁ : ℤ)) * q ^ (-r)) (k i₂))) := by
      dsimp only [h1, P1]; rw [hz_u, hu_z]; exact hmul_div _ _ _
    have h2_rw : h2 z₀ = (ellRestConst p q t u v k' i₁ i₂ *
          (∏ j ∈ S, ellFactorB p q t (k' i₁) (k' i₂) (k' j) z₀ (u i₂) (u j)) *
          (∏ a : Fin n, ellFactorC p q t (k' i₁) (k' i₂) z₀ (u i₂) (v a))) *
        ((E (q * t) (k' i₁) * E (q * t) (k' i₂) *
          E (t⁻¹ * q ^ (-(k' i₂ : ℤ)) * q ^ r) (k' i₁) *
          E (t⁻¹ * q ^ (-(k' i₁ : ℤ)) * q ^ (-r)) (k' i₂)) /
        (E q (k' i₁) * E q (k' i₂) * E (q ^ (-(k' i₂ : ℤ)) * q ^ r) (k' i₁) *
          ∏ j ∈ (Finset.range (k' i₂)).erase s₁,
            TauCeti.qTheta p (q ^ j * (q ^ (-(k' i₁ : ℤ)) * q ^ (-r))))) := by
      dsimp only [h2, P2]; rw [hz_u, hu_z]; exact hmul_div _ _ _
    rw [h1_rw, h2_rw, hconst_eq, hB_eq, hC_eq]; congr 1; dsimp only [E, s₀, s₁]; rw [hk'1, hk'2]
    exact hA_eq
  obtain ⟨G, hG_ana, hG_eq⟩ := removable_qTheta_quot hp hz₀ hh1_ana hh2_ana hh_eq
  refine ⟨G, hG_ana, ?_⟩
  have hev_ne0 : ∀ᶠ z in 𝓝[≠] z₀, z ≠ 0 :=
    (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).eventually_ne hz₀
  have hev_qth : ∀ᶠ z in 𝓝[≠] z₀, TauCeti.qTheta p (z / z₀) ≠ 0 := by
    have hcont : ContinuousAt (fun z : ℂ ↦ z / z₀) z₀ :=
      (continuousAt_id : ContinuousAt (fun z : ℂ ↦ z) z₀).div_const z₀
    have hdiv_tend : Tendsto (fun z : ℂ ↦ z / z₀) (𝓝[≠] z₀) (𝓝[≠] (1 : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa only [div_self hz₀] using hcont.tendsto.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun z hz hdiv ↦ hz ((div_eq_one_iff_eq hz₀).mp hdiv)⟩
    exact hdiv_tend.eventually (eventually_qTheta_ne_zero_nhdsNE_one hp)
  filter_upwards [hev_ne0, hev_qth, hG_eq] with z hz hqz hGz
  have hterm1 : ellTermU p q t (Function.update u i₁ z) v k = h1 z / TauCeti.qTheta p (z / z₀) := by
    rw [ellTermU_split p q t u v k hi z]; dsimp only [ellFactorA, h1, E]
    have hsplit : ellipticQPochhammer (q ^ (-(k i₂ : ℤ)) * (z / u i₂)) p q (k i₁) =
        TauCeti.qTheta p (z / z₀) * P1 z := by
      rw [ellPoch_erase_factor _ p q hs0_lt]; congr 1
      have hzu : z / u i₂ = (z / z₀) * q ^ r := by dsimp only [z₀]; field_simp [hq, hu₂_ne]
      rw [hzu, show q ^ s₀ * (q ^ (-(k i₂ : ℤ)) * (z / z₀ * q ^ r)) =
          (q ^ (s₀ : ℤ) * q ^ (-(k i₂ : ℤ)) * q ^ r) * (z / z₀) by rw [zpow_natCast]; ring,
        ← zpow_add₀ hq, ← zpow_add₀ hq, Int.toNat_of_nonneg hn,
        show ((k i₂ : ℤ) - r) + -(k i₂ : ℤ) + r = 0 by ring, zpow_zero, one_mul]
    rw [hsplit]; ring
  have hterm2 : ellTermU p q t (Function.update u i₁ z) v k' =
      (-(z / z₀) * h2 z) / TauCeti.qTheta p (z / z₀) := by
    rw [ellTermU_split p q t u v k' hi z]; dsimp only [ellFactorA, h2, E]
    have hsplit : ellipticQPochhammer (q ^ (-(k' i₁ : ℤ)) * (u i₂ / z)) p q (k' i₂) =
        TauCeti.qTheta p ((z / z₀)⁻¹) * P2 z := by
      rw [ellPoch_erase_factor _ p q hs1_lt]; congr 1
      have hk1' : (k' i₁ : ℤ) = (k i₂ : ℤ) - r := by rw [hk'1]; exact Int.toNat_of_nonneg hn
      have huz : u i₂ / z = (z / z₀)⁻¹ * q ^ (-r) := by
        dsimp only [z₀]; field_simp [hq, hu₂_ne, hz]; rw [← zpow_add₀ hq]; simp
      rw [huz, show q ^ s₁ * (q ^ (-(k' i₁ : ℤ)) * ((z / z₀)⁻¹ * q ^ (-r))) =
          (q ^ (s₁ : ℤ) * q ^ (-(k' i₁ : ℤ)) * q ^ (-r)) * (z / z₀)⁻¹ by rw [zpow_natCast]; ring,
        ← zpow_add₀ hq, ← zpow_add₀ hq, hk1']; simp [s₁]
    rw [hsplit, qTheta_inv (div_ne_zero hz hz₀)]; field_simp [hqz, hz, hz₀]; ring
  rw [hterm1, hterm2, ← hGz]; ring

/-- **Elliptic Lemma 1 (full sum in `u`)**: at `u i₁ = p ^ m * q ^ r * u i₂` (`i₁ ≠ i₂`),
`z ↦ ellSumU p q t n K (Function.update u i₁ z) v` admits a local analytic extension. -/
theorem ellSumU_analyticAt_extension_diag {p q t : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0)
    (hq : q ≠ 0) (ht : t ≠ 0) (hq_pow : ∀ s : ℤ, s ≠ 0 → ∀ m : ℤ, q ^ s ≠ p ^ m)
    {n K : ℕ} {u v : Fin n → ℂ} {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂)
    (hu_ne : ∀ j ≠ i₁, u j ≠ 0)
    (hu_diag : ∀ i ≠ i₁, ∀ j ≠ i₁, i ≠ j → ∀ s m : ℤ, q ^ s * (u i / u j) ≠ p ^ m)
    (hv_ne : ∀ a, v a ≠ 0)
    (huv : ∀ j ≠ i₁, ∀ a : Fin n, ∀ s m : ℤ, q ^ s * (u j / v a) ≠ p ^ m) (m r : ℤ) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G (p ^ m * q ^ r * u i₂) ∧
      ∀ᶠ z in 𝓝[≠] (p ^ m * q ^ r * u i₂),
        ellSumU p q t n K (Function.update u i₁ z) v = G z := by
  let z₀ : ℂ := q ^ r * u i₂
  have hz₀ : z₀ ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq) (hu_ne i₂ hi.symm)
  have hbase : ∃ G₀ : ℂ → ℂ, AnalyticAt ℂ G₀ z₀ ∧
      ∀ᶠ z in 𝓝[≠] z₀, ellSumU p q t n K (Function.update u i₁ z) v = G₀ z := by
    have hpair : ∀ k ∈ groupI n K i₁ i₂ r, ∃ Gk : ℂ → ℂ, AnalyticAt ℂ Gk z₀ ∧
        ∀ᶠ z in 𝓝[≠] z₀, ellTermU p q t (Function.update u i₁ z) v k +
            ellTermU p q t (Function.update u i₁ z) v (swapShift i₁ i₂ r k) = Gk z :=
      fun k hk ↦ ellTermU_paired_analyticAt_extension hp hq ht hq_pow hi hu_ne hu_diag hv_ne
        huv r hk
    choose Gk hGk_ana hGk_eq using hpair
    have hrest : ∀ k ∈ (weakCompositions n K) \ (groupI n K i₁ i₂ r ∪ groupII n K i₁ i₂ r),
        AnalyticAt ℂ (fun z ↦ ellTermU p q t (Function.update u i₁ z) v k) z₀ := by
      intro k hk; rw [Finset.mem_sdiff, Finset.mem_union] at hk
      rcases hk with ⟨hkW, hknot⟩; push Not at hknot
      refine ellTermU_analyticAt_of_ne hp hq hu_ne hv_ne hz₀ ?_ ?_ ?_
      · intro j hj; refine ellipticQPochhammer_ne_zero hp fun s hs m' ↦ ?_
        rcases eq_or_ne j i₂ with rfl | hj2
        · rw [show q ^ s * (q ^ (-(k j : ℤ)) * (z₀ / u j)) = q ^ ((s : ℤ) - k j + r) by
            dsimp only [z₀]; rw [mul_div_cancel_right₀ _ (hu_ne j hj), ← zpow_natCast,
              ← mul_assoc, ← zpow_add₀ hq, ← zpow_add₀ hq, sub_eq_add_neg]]
          exact hq_pow _ ((not_mem_groupI_iff hkW).mp hknot.1 s hs) m'
        · exact q_zpow_mul_ne_p (u j) hq (hu_diag i₂ hi.symm j hj hj2.symm) (-(k j : ℤ)) r s m'
      · intro j hj; refine ellipticQPochhammer_ne_zero hp fun s hs m' ↦ ?_
        rcases eq_or_ne j i₂ with rfl | hj2
        · rw [show q ^ s * (q ^ (-(k i₁ : ℤ)) * (u j / z₀)) = q ^ ((s : ℤ) - k i₁ - r) by
            dsimp only [z₀]; rw [mul_comm (q ^ r), div_mul_eq_div_div, div_self (hu_ne j hj),
              one_div, ← zpow_neg, ← zpow_natCast, ← mul_assoc, ← zpow_add₀ hq, ← zpow_add₀ hq,
              sub_eq_add_neg, sub_eq_add_neg]]
          exact hq_pow _ ((not_mem_groupII_iff hkW).mp hknot.2 s hs) m'
        · exact q_zpow_div_ne_p hq (hu_diag j hj i₂ hi.symm hj2) (-(k i₁ : ℤ)) r s m'
      · intro a; refine ellipticQPochhammer_ne_zero hp fun s _ m' ↦ ?_
        simpa only [zpow_zero, one_mul] using q_zpow_mul_ne_p (v a) hq (huv i₂ hi.symm a) 0 r s m'
    refine ⟨fun z ↦ (∑ k ∈ groupI n K i₁ i₂ r, if hk : k ∈ groupI n K i₁ i₂ r then Gk k hk z
        else 0) + ∑ k ∈ (weakCompositions n K) \ (groupI n K i₁ i₂ r ∪ groupII n K i₁ i₂ r),
          ellTermU p q t (Function.update u i₁ z) v k,
      (Finset.analyticAt_fun_sum _ fun k hk ↦ by simpa [hk] using hGk_ana k hk).fun_add
        (Finset.analyticAt_fun_sum _ hrest), ?_⟩
    have hev_all : ∀ᶠ z in 𝓝[≠] z₀, ∀ k ∈ groupI n K i₁ i₂ r,
        ellTermU p q t (Function.update u i₁ z) v k +
          ellTermU p q t (Function.update u i₁ z) v (swapShift i₁ i₂ r k) =
          if hk : k ∈ groupI n K i₁ i₂ r then Gk k hk z else 0 :=
      (eventually_all_finset (groupI n K i₁ i₂ r)).mpr fun k hk ↦
        (hGk_eq k hk).mono fun _ hz ↦ by simp [hk, hz]
    filter_upwards [hev_all] with z hz
    rw [ellSumU_def, sum_weakCompositions_eq_sum_groupI_add_rest n K hi r]
    exact congrArg (· + _) (Finset.sum_congr rfl hz)
  rcases hbase with ⟨G₀, hG₀_ana, hG₀_eq⟩; let z₀' : ℂ := p ^ m * q ^ r * u i₂
  have hval : p ^ (-m) * z₀' = z₀ := by
    dsimp only [z₀', z₀]
    rw [mul_assoc (p ^ m), ← mul_assoc (p ^ (-m)), ← zpow_add₀ hp₀, neg_add_cancel, zpow_zero,
      one_mul]
  refine ⟨fun z ↦ (t ^ (-(K : ℤ))) ^ m * G₀ (p ^ (-m) * z), analyticAt_const.fun_mul
    ((hval ▸ hG₀_ana).fun_comp (analyticAt_const.fun_mul (analyticAt_fun_id z₀'))), ?_⟩
  have hcont : ContinuousAt (fun z : ℂ ↦ p ^ (-m) * z) z₀' :=
    continuousAt_const.mul (continuousAt_id : ContinuousAt (fun z : ℂ ↦ z) z₀')
  have htend : Tendsto (fun z : ℂ ↦ p ^ (-m) * z) (𝓝[≠] z₀') (𝓝[≠] z₀) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun z hz heq ↦
          hz (mul_left_cancel₀ (zpow_ne_zero _ hp₀) (heq.trans hval.symm))⟩
  filter_upwards [htend.eventually hG₀_eq,
    (htend.mono_right nhdsWithin_le_nhds).eventually_ne hz₀] with z hz_eq hnz
  simpa only [show p ^ m * (p ^ (-m) * z) = z by
      rw [← mul_assoc, ← zpow_add₀ hp₀, add_neg_cancel, zpow_zero, one_mul], hz_eq] using
    ellSumU_zpow_p_u hp hp₀ hq ht hu_ne hv_ne hnz m (K := K)

/-- **Elliptic Lemma 1 (full sum in `v`)**: at `v a₁ = p ^ m * q ^ r * v a₂` (`a₁ ≠ a₂`),
`z ↦ ellSumV p q t n K u (Function.update v a₁ z)` admits a local analytic extension. -/
theorem ellSumV_analyticAt_extension_diag {p q t : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0)
    (hq : q ≠ 0) (ht : t ≠ 0) (hq_pow : ∀ s : ℤ, s ≠ 0 → ∀ m : ℤ, q ^ s ≠ p ^ m)
    {n K : ℕ} {u v : Fin n → ℂ} {a₁ a₂ : Fin n} (ha : a₁ ≠ a₂)
    (hu_ne : ∀ i, u i ≠ 0) (hv_ne : ∀ b ≠ a₁, v b ≠ 0)
    (hv_diag : ∀ a ≠ a₁, ∀ b ≠ a₁, a ≠ b → ∀ s m : ℤ, q ^ s * (v a / v b) ≠ p ^ m)
    (huv : ∀ b ≠ a₁, ∀ i : Fin n, ∀ s m : ℤ, q ^ s * (u i / v b) ≠ p ^ m) (m r : ℤ) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G (p ^ m * q ^ r * v a₂) ∧
      ∀ᶠ z in 𝓝[≠] (p ^ m * q ^ r * v a₂),
        ellSumV p q t n K u (Function.update v a₁ z) = G z := by
  let u' : Fin n → ℂ := fun i ↦ (v i)⁻¹; let v' : Fin n → ℂ := fun a ↦ (u a)⁻¹
  obtain ⟨G₀, hG₀_ana, hG₀_eq⟩ := ellSumU_analyticAt_extension_diag hp hp₀ hq ht hq_pow ha
    (fun b hb ↦ inv_ne_zero (hv_ne b hb))
    (fun a ha1 b hb1 hab s m' ↦ by
      simpa only [u', inv_div_inv] using hv_diag b hb1 a ha1 hab.symm s m')
    (fun i ↦ inv_ne_zero (hu_ne i))
    (fun b hb i s m' ↦ by simpa only [u', v', inv_div_inv] using huv b hb i s m')
    (-m) (-r) (K := K)
  let z₀ : ℂ := p ^ m * q ^ r * v a₂
  have hz₀ : z₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hp₀) (zpow_ne_zero _ hq)) (hv_ne a₂ ha.symm)
  have hz₀_inv : z₀⁻¹ = p ^ (-m) * q ^ (-r) * u' a₂ := by
    dsimp only [z₀, u']; rw [mul_inv, mul_inv, zpow_neg, zpow_neg, mul_assoc]
  refine ⟨fun z ↦ G₀ z⁻¹, (hz₀_inv ▸ hG₀_ana).fun_comp ((analyticAt_fun_id z₀).inv hz₀), ?_⟩
  have htend : Tendsto Inv.inv (𝓝[≠] z₀) (𝓝[≠] (p ^ (-m) * q ^ (-r) * u' a₂)) := by
    rw [← hz₀_inv]; exact tendsto_nhdsWithin_iff.mpr
      ⟨(continuousAt_inv₀ hz₀).tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun z hz hinv ↦ hz (inv_inj.mp hinv)⟩
  filter_upwards [htend.eventually hG₀_eq] with z hz
  rw [← ellSumU_inv_swap, show (fun i ↦ (Function.update v a₁ z i)⁻¹) =
      Function.update u' a₁ z⁻¹ by
    funext i; rcases eq_or_ne i a₁ with rfl | hi <;> simp [u', Function.update_of_ne, *], hz]

private theorem tendsto_mul_sub_zero_of_analyticAt {f G : ℂ → ℂ} {z₀ : ℂ}
    (hG_ana : AnalyticAt ℂ G z₀) (hG_eq : ∀ᶠ z in 𝓝[≠] z₀, f z = G z) :
    Tendsto (fun z ↦ (z - z₀) * f z) (𝓝[≠] z₀) (𝓝 0) := by
  have hc : ContinuousAt (fun z ↦ (z - z₀) * G z) z₀ :=
    (continuousAt_id.sub continuousAt_const).mul hG_ana.continuousAt
  have hlim : Tendsto (fun z ↦ (z - z₀) * G z) (𝓝[≠] z₀) (𝓝 0) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact hlim.congr' (hG_eq.mono fun _ hz ↦ by dsimp only; rw [hz])
/-- **Elliptic Lemma 1 (zero residue in `u`)**: the residue of
`z ↦ ellSumU p q t n K (Function.update u i₁ z) v` at `p ^ m * q ^ r * u i₂` (`i₁ ≠ i₂`) is `0`. -/
theorem ell_lemmap1_residue_u {p q t : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0)
    (hq : q ≠ 0) (ht : t ≠ 0) (hq_pow : ∀ s : ℤ, s ≠ 0 → ∀ m : ℤ, q ^ s ≠ p ^ m)
    {n K : ℕ} {u v : Fin n → ℂ} {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂)
    (hu_ne : ∀ j ≠ i₁, u j ≠ 0)
    (hu_diag : ∀ i ≠ i₁, ∀ j ≠ i₁, i ≠ j → ∀ s m : ℤ, q ^ s * (u i / u j) ≠ p ^ m)
    (hv_ne : ∀ a, v a ≠ 0)
    (huv : ∀ j ≠ i₁, ∀ a : Fin n, ∀ s m : ℤ, q ^ s * (u j / v a) ≠ p ^ m) (m r : ℤ) :
    Tendsto (fun z ↦ (z - p ^ m * q ^ r * u i₂) * ellSumU p q t n K (Function.update u i₁ z) v)
      (𝓝[≠] (p ^ m * q ^ r * u i₂)) (𝓝 0) := by
  obtain ⟨G, hG_ana, hG_eq⟩ := ellSumU_analyticAt_extension_diag hp hp₀ hq ht hq_pow hi hu_ne
    hu_diag hv_ne huv m r (K := K)
  exact tendsto_mul_sub_zero_of_analyticAt hG_ana hG_eq
/-- **Elliptic Lemma 1 (zero residue in `v`)**: the residue of
`z ↦ ellSumV p q t n K u (Function.update v a₁ z)` at `p ^ m * q ^ r * v a₂` (`a₁ ≠ a₂`) is `0`. -/
theorem ell_lemmap1_residue_v {p q t : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0)
    (hq : q ≠ 0) (ht : t ≠ 0) (hq_pow : ∀ s : ℤ, s ≠ 0 → ∀ m : ℤ, q ^ s ≠ p ^ m)
    {n K : ℕ} {u v : Fin n → ℂ} {a₁ a₂ : Fin n} (ha : a₁ ≠ a₂)
    (hu_ne : ∀ i, u i ≠ 0) (hv_ne : ∀ b ≠ a₁, v b ≠ 0)
    (hv_diag : ∀ a ≠ a₁, ∀ b ≠ a₁, a ≠ b → ∀ s m : ℤ, q ^ s * (v a / v b) ≠ p ^ m)
    (huv : ∀ b ≠ a₁, ∀ i : Fin n, ∀ s m : ℤ, q ^ s * (u i / v b) ≠ p ^ m) (m r : ℤ) :
    Tendsto (fun z ↦ (z - p ^ m * q ^ r * v a₂) * ellSumV p q t n K u (Function.update v a₁ z))
      (𝓝[≠] (p ^ m * q ^ r * v a₂)) (𝓝 0) := by
  obtain ⟨G, hG_ana, hG_eq⟩ := ellSumV_analyticAt_extension_diag hp hp₀ hq ht hq_pow ha hu_ne
    hv_ne hv_diag huv m r (K := K)
  exact tendsto_mul_sub_zero_of_analyticAt hG_ana hG_eq

end Papers.arxiv_2303_07350

end
