module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueqi Sheng, Qiang Wu, "Central limit
   theorem of overlap for the mean field Ghatak–Sherrington model", arXiv:2312.15774 (v1),
   https://arxiv.org/abs/2312.15774, DOI: https://doi.org/10.1063/5.0213436. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15774.Basis

import Mathlib.Tactic

/-!
# Fresh-Replica Overlap Rewrites for the Talagrand Basis

This module formalizes the fresh-replica overlap representation identities replacing quenched and
annealed products of site-wise centered Talagrand basis variables by auxiliary-replica overlap
differences (`\label{claim: basis to overlap}` and `\label{eq: general rewrite}`).

## Main declarations

- **Quenched single-factor overlap replacements**: `quenchedExpect_overlap_Tkl_mul`,
  `quenchedExpect_overlap_Tk_mul`, `quenchedExpect_overlap_Sl_mul`,
  `quenchedExpect_overlap_TGen_mul`, `quenchedExpect_overlap_SGen_mul`.
- **Single-basis and general product rewrites**: `claim_basis_to_overlap`,
  `basisOverlapFactor`, `quenchedExpect_basisEvalGen_mul`, `nuDisorderReplica_prod_basisEvalGen`.

## Source correspondence

- `main.tex`:
  - Section 3 (`\label{claim: basis to overlap}`, lines 521–526): `claim_basis_to_overlap`.
  - Section 4 (`\label{eq: general rewrite}`, lines 1303–1314): `basisOverlapFactor`,
    `quenchedExpect_basisEvalGen_mul`, `nuDisorderReplica_prod_basisEvalGen`.

## Formalization notes

- In `\label{eq: general rewrite}` (lines 1308–1309), the display swaps $p$ and $q$ in the cases
  for $T$ and $S$ relative to `\label{def:basis}` (lines 314, 317) and
  `\label{claim: basis to overlap}` (line 525); `basisOverlapFactor` uses $R_{v_1, v_2} - q$ for
  $T$ and $R_{v_1, v_1} - p$ for $S$.
-/

public section

open Finset Filter MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2312_15774

open ProbabilityTheory

private lemma quenchedExpect_single_site_mul_eq_mean_mul {N S n : ℕ} (β D h : ℝ)
    (g : Disorder N) (v : Fin n) (i : Fin N) (Ψ : (Fin n → Config N S) → ℝ)
    (hΨ : ∀ σ τ : Fin n → Config N S, (∀ r ≠ v, σ r = τ r) → Ψ σ = Ψ τ) :
    quenchedExpect β D h g (fun σ : Fin n → Config N S ↦ Spin.toReal (σ v i) * Ψ σ) =
      quenchedExpect β D h g
        (fun σ : Fin n → Config N S ↦ quenchedSiteMean (S := S) β D h g i * Ψ σ) := by
  have hsub := quenchedExpect_single_site_sub_mean_mul β D h g v i Ψ hΨ
  have heq : (fun σ : Fin n → Config N S ↦
      (Spin.toReal (σ v i) - quenchedSiteMean (S := S) β D h g i) * Ψ σ) =
      fun σ ↦ Spin.toReal (σ v i) * Ψ σ - quenchedSiteMean (S := S) β D h g i * Ψ σ := by
    ext σ; ring
  rw [heq, quenchedExpect_sub] at hsub
  exact sub_eq_zero.mp hsub

private lemma quenchedExpect_single_site_sq_mul_eq_mean_mul {N S n : ℕ} (β D h : ℝ)
    (g : Disorder N) (v : Fin n) (i : Fin N) (Ψ : (Fin n → Config N S) → ℝ)
    (hΨ : ∀ σ τ : Fin n → Config N S, (∀ r ≠ v, σ r = τ r) → Ψ σ = Ψ τ) :
    quenchedExpect β D h g (fun σ : Fin n → Config N S ↦ (Spin.toReal (σ v i)) ^ 2 * Ψ σ) =
      quenchedExpect β D h g
        (fun σ : Fin n → Config N S ↦ quenchedSiteSqMean (S := S) β D h g i * Ψ σ) := by
  have hsub := quenchedExpect_single_site_sq_sub_mean_mul β D h g v i Ψ hΨ
  have heq : (fun σ : Fin n → Config N S ↦
      ((Spin.toReal (σ v i)) ^ 2 - quenchedSiteSqMean (S := S) β D h g i) * Ψ σ) =
      fun σ ↦ (Spin.toReal (σ v i)) ^ 2 * Ψ σ -
        quenchedSiteSqMean (S := S) β D h g i * Ψ σ := by
    ext σ; ring
  rw [heq, quenchedExpect_sub] at hsub
  exact sub_eq_zero.mp hsub

/-- Quenched fresh-replica replacement for $T_{v_1, v_2}$ (`\label{eq: general rewrite}`): when
`v₃, v₄` are distinct fresh replicas not appearing in `Ψ` (with `v₁ ≠ v₄` and `v₂ ≠ v₃`),
integrating out `v₃, v₄` converts
$(R_{v_1, v_2} - R_{v_1, v_4} - R_{v_3, v_2} + R_{v_3, v_4}) \Psi$ into $T_{v_1, v_2} \Psi$. -/
theorem quenchedExpect_overlap_Tkl_mul {N S n : ℕ} (β D h : ℝ) (g : Disorder N)
    {v₁ v₂ v₃ v₄ : Fin n} (h34 : v₃ ≠ v₄) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (Ψ : (Fin n → Config N S) → ℝ)
    (hΨ3 : ∀ σ τ : Fin n → Config N S, (∀ r ≠ v₃, σ r = τ r) → Ψ σ = Ψ τ)
    (hΨ4 : ∀ σ τ : Fin n → Config N S, (∀ r ≠ v₄, σ r = τ r) → Ψ σ = Ψ τ) :
    quenchedExpect β D h g
        (fun σ ↦
          (overlap v₁ v₂ σ - overlap v₁ v₄ σ - overlap v₃ v₂ σ + overlap v₃ v₄ σ) * Ψ σ) =
      quenchedExpect β D h g (fun σ ↦ basisTkl β D h v₁ v₂ g σ * Ψ σ) := by
  have heq_lhs : (fun σ : Fin n → Config N S ↦
      (overlap v₁ v₂ σ - overlap v₁ v₄ σ - overlap v₃ v₂ σ + overlap v₃ v₄ σ) * Ψ σ) =
      fun σ ↦ (∑ i : Fin N,
        (Spin.toReal (σ v₁ i) - Spin.toReal (σ v₃ i)) *
          (Spin.toReal (σ v₂ i) - Spin.toReal (σ v₄ i)) * Ψ σ) / (N : ℝ) := by
    ext σ
    simp only [overlap_def]
    rw [div_sub_div_same, div_sub_div_same, ← add_div, div_mul_eq_mul_div,
      add_mul, sub_mul, sub_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have heq_rhs : (fun σ : Fin n → Config N S ↦ basisTkl β D h v₁ v₂ g σ * Ψ σ) =
      fun σ ↦ (∑ i : Fin N,
        (Spin.toReal (σ v₁ i) - quenchedSiteMean (S := S) β D h g i) *
          (Spin.toReal (σ v₂ i) - quenchedSiteMean (S := S) β D h g i) * Ψ σ) / (N : ℝ) := by
    ext σ
    rw [basisTkl_def, div_mul_eq_mul_div, Finset.sum_mul]
  rw [heq_lhs, heq_rhs, quenchedExpect_div_const, quenchedExpect_div_const,
    quenchedExpect_finset_sum, quenchedExpect_finset_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hstep3 :
      quenchedExpect β D h g (fun σ : Fin n → Config N S ↦
        (Spin.toReal (σ v₁ i) - Spin.toReal (σ v₃ i)) *
          (Spin.toReal (σ v₂ i) - Spin.toReal (σ v₄ i)) * Ψ σ) =
      quenchedExpect β D h g (fun σ : Fin n → Config N S ↦
        (Spin.toReal (σ v₁ i) - quenchedSiteMean (S := S) β D h g i) *
          (Spin.toReal (σ v₂ i) - Spin.toReal (σ v₄ i)) * Ψ σ) := by
    have ha : (fun σ : Fin n → Config N S ↦
        (Spin.toReal (σ v₁ i) - Spin.toReal (σ v₃ i)) *
          (Spin.toReal (σ v₂ i) - Spin.toReal (σ v₄ i)) * Ψ σ) =
        fun σ ↦ Spin.toReal (σ v₁ i) * ((Spin.toReal (σ v₂ i) - Spin.toReal (σ v₄ i)) * Ψ σ) -
          Spin.toReal (σ v₃ i) * ((Spin.toReal (σ v₂ i) - Spin.toReal (σ v₄ i)) * Ψ σ) := by
      ext σ; ring
    have hb : (fun σ : Fin n → Config N S ↦
        (Spin.toReal (σ v₁ i) - quenchedSiteMean (S := S) β D h g i) *
          (Spin.toReal (σ v₂ i) - Spin.toReal (σ v₄ i)) * Ψ σ) =
        fun σ ↦ Spin.toReal (σ v₁ i) * ((Spin.toReal (σ v₂ i) - Spin.toReal (σ v₄ i)) * Ψ σ) -
          quenchedSiteMean (S := S) β D h g i *
            ((Spin.toReal (σ v₂ i) - Spin.toReal (σ v₄ i)) * Ψ σ) := by
      ext σ; ring
    rw [ha, hb, quenchedExpect_sub, quenchedExpect_sub]
    congr 1
    exact quenchedExpect_single_site_mul_eq_mean_mul β D h g v₃ i _ fun σ τ hst ↦ by
      rw [hst v₂ h23, hst v₄ h34.symm, hΨ3 σ τ hst]
  rw [hstep3]
  have ha' : (fun σ : Fin n → Config N S ↦
      (Spin.toReal (σ v₁ i) - quenchedSiteMean (S := S) β D h g i) *
        (Spin.toReal (σ v₂ i) - Spin.toReal (σ v₄ i)) * Ψ σ) =
      fun σ ↦ Spin.toReal (σ v₂ i) *
          ((Spin.toReal (σ v₁ i) - quenchedSiteMean (S := S) β D h g i) * Ψ σ) -
        Spin.toReal (σ v₄ i) *
          ((Spin.toReal (σ v₁ i) - quenchedSiteMean (S := S) β D h g i) * Ψ σ) := by
    ext σ; ring
  have hb' : (fun σ : Fin n → Config N S ↦
      (Spin.toReal (σ v₁ i) - quenchedSiteMean (S := S) β D h g i) *
        (Spin.toReal (σ v₂ i) - quenchedSiteMean (S := S) β D h g i) * Ψ σ) =
      fun σ ↦ Spin.toReal (σ v₂ i) *
          ((Spin.toReal (σ v₁ i) - quenchedSiteMean (S := S) β D h g i) * Ψ σ) -
        quenchedSiteMean (S := S) β D h g i *
          ((Spin.toReal (σ v₁ i) - quenchedSiteMean (S := S) β D h g i) * Ψ σ) := by
    ext σ; ring
  rw [ha', hb', quenchedExpect_sub, quenchedExpect_sub]
  congr 1
  exact quenchedExpect_single_site_mul_eq_mean_mul β D h g v₄ i _ fun σ τ hst ↦ by
    rw [hst v₁ h14, hΨ4 σ τ hst]

/-- Quenched fresh-replica replacement for $T_{v_1}$: when `v₂, v₃` are distinct fresh replicas not
appearing in `Ψ` (with `v₁ ≠ v₃`), $(R_{v_1, v_3} - R_{v_2, v_3}) \Psi$ has the same quenched
expectation as $T_{v_1} \Psi$. -/
theorem quenchedExpect_overlap_Tk_mul {N S n : ℕ} (β D h : ℝ) (g : Disorder N)
    {v₁ v₂ v₃ : Fin n} (h23 : v₂ ≠ v₃) (h13 : v₁ ≠ v₃)
    (Ψ : (Fin n → Config N S) → ℝ)
    (hΨ2 : ∀ σ τ : Fin n → Config N S, (∀ r ≠ v₂, σ r = τ r) → Ψ σ = Ψ τ)
    (hΨ3 : ∀ σ τ : Fin n → Config N S, (∀ r ≠ v₃, σ r = τ r) → Ψ σ = Ψ τ) :
    quenchedExpect β D h g (fun σ ↦ (overlap v₁ v₃ σ - overlap v₂ v₃ σ) * Ψ σ) =
      quenchedExpect β D h g (fun σ ↦ basisTk β D h v₁ g σ * Ψ σ) := by
  have heq_lhs : (fun σ : Fin n → Config N S ↦ (overlap v₁ v₃ σ - overlap v₂ v₃ σ) * Ψ σ) =
      fun σ ↦ (∑ i : Fin N,
        (Spin.toReal (σ v₁ i) - Spin.toReal (σ v₂ i)) * Spin.toReal (σ v₃ i) * Ψ σ) /
          (N : ℝ) := by
    ext σ
    simp only [overlap_def]
    rw [div_sub_div_same, div_mul_eq_mul_div, sub_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have heq_rhs : (fun σ : Fin n → Config N S ↦ basisTk β D h v₁ g σ * Ψ σ) =
      fun σ ↦ (∑ i : Fin N,
        (Spin.toReal (σ v₁ i) - quenchedSiteMean (S := S) β D h g i) *
          quenchedSiteMean (S := S) β D h g i * Ψ σ) / (N : ℝ) := by
    ext σ
    rw [basisTk_def, div_mul_eq_mul_div, Finset.sum_mul]
  rw [heq_lhs, heq_rhs, quenchedExpect_div_const, quenchedExpect_div_const,
    quenchedExpect_finset_sum, quenchedExpect_finset_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hstep2 :
      quenchedExpect β D h g (fun σ : Fin n → Config N S ↦
        (Spin.toReal (σ v₁ i) - Spin.toReal (σ v₂ i)) * Spin.toReal (σ v₃ i) * Ψ σ) =
      quenchedExpect β D h g (fun σ : Fin n → Config N S ↦
        (Spin.toReal (σ v₁ i) - quenchedSiteMean (S := S) β D h g i) *
          Spin.toReal (σ v₃ i) * Ψ σ) := by
    have ha : (fun σ : Fin n → Config N S ↦
        (Spin.toReal (σ v₁ i) - Spin.toReal (σ v₂ i)) * Spin.toReal (σ v₃ i) * Ψ σ) =
        fun σ ↦ Spin.toReal (σ v₁ i) * (Spin.toReal (σ v₃ i) * Ψ σ) -
          Spin.toReal (σ v₂ i) * (Spin.toReal (σ v₃ i) * Ψ σ) := by
      ext σ; ring
    have hb : (fun σ : Fin n → Config N S ↦
        (Spin.toReal (σ v₁ i) - quenchedSiteMean (S := S) β D h g i) *
          Spin.toReal (σ v₃ i) * Ψ σ) =
        fun σ ↦ Spin.toReal (σ v₁ i) * (Spin.toReal (σ v₃ i) * Ψ σ) -
          quenchedSiteMean (S := S) β D h g i * (Spin.toReal (σ v₃ i) * Ψ σ) := by
      ext σ; ring
    rw [ha, hb, quenchedExpect_sub, quenchedExpect_sub]
    congr 1
    exact quenchedExpect_single_site_mul_eq_mean_mul β D h g v₂ i _ fun σ τ hst ↦ by
      rw [hst v₃ h23.symm, hΨ2 σ τ hst]
  rw [hstep2]
  have ha' : (fun σ : Fin n → Config N S ↦
      (Spin.toReal (σ v₁ i) - quenchedSiteMean (S := S) β D h g i) *
        Spin.toReal (σ v₃ i) * Ψ σ) =
      fun σ ↦ Spin.toReal (σ v₃ i) *
        ((Spin.toReal (σ v₁ i) - quenchedSiteMean (S := S) β D h g i) * Ψ σ) := by
    ext σ; ring
  have hb' : (fun σ : Fin n → Config N S ↦
      (Spin.toReal (σ v₁ i) - quenchedSiteMean (S := S) β D h g i) *
        quenchedSiteMean (S := S) β D h g i * Ψ σ) =
      fun σ ↦ quenchedSiteMean (S := S) β D h g i *
        ((Spin.toReal (σ v₁ i) - quenchedSiteMean (S := S) β D h g i) * Ψ σ) := by
    ext σ; ring
  rw [ha', hb']
  exact quenchedExpect_single_site_mul_eq_mean_mul β D h g v₃ i _ fun σ τ hst ↦ by
    rw [hst v₁ h13, hΨ3 σ τ hst]

/-- Quenched fresh-replica replacement for $S_{v_1}$: when `v₂` is a fresh replica not appearing
in `Ψ`, $(R_{v_1, v_1} - R_{v_2, v_2}) \Psi$ has the same quenched expectation as $S_{v_1} \Psi$. -/
theorem quenchedExpect_overlap_Sl_mul {N S n : ℕ} (β D h : ℝ) (g : Disorder N)
    (v₁ v₂ : Fin n) (Ψ : (Fin n → Config N S) → ℝ)
    (hΨ2 : ∀ σ τ : Fin n → Config N S, (∀ r ≠ v₂, σ r = τ r) → Ψ σ = Ψ τ) :
    quenchedExpect β D h g (fun σ ↦ (overlap v₁ v₁ σ - overlap v₂ v₂ σ) * Ψ σ) =
      quenchedExpect β D h g (fun σ ↦ basisSl β D h v₁ g σ * Ψ σ) := by
  have heq_lhs : (fun σ : Fin n → Config N S ↦ (overlap v₁ v₁ σ - overlap v₂ v₂ σ) * Ψ σ) =
      fun σ ↦ (∑ i : Fin N,
        ((Spin.toReal (σ v₁ i)) ^ 2 - (Spin.toReal (σ v₂ i)) ^ 2) * Ψ σ) / (N : ℝ) := by
    ext σ
    simp only [overlap_def]
    rw [div_sub_div_same, div_mul_eq_mul_div, sub_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have heq_rhs : (fun σ : Fin n → Config N S ↦ basisSl β D h v₁ g σ * Ψ σ) =
      fun σ ↦ (∑ i : Fin N,
        ((Spin.toReal (σ v₁ i)) ^ 2 - quenchedSiteSqMean (S := S) β D h g i) * Ψ σ) / (N : ℝ) := by
    ext σ
    rw [basisSl_def, div_mul_eq_mul_div, Finset.sum_mul]
  rw [heq_lhs, heq_rhs, quenchedExpect_div_const, quenchedExpect_div_const,
    quenchedExpect_finset_sum, quenchedExpect_finset_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have ha : (fun σ : Fin n → Config N S ↦
      ((Spin.toReal (σ v₁ i)) ^ 2 - (Spin.toReal (σ v₂ i)) ^ 2) * Ψ σ) =
      fun σ ↦ (Spin.toReal (σ v₁ i)) ^ 2 * Ψ σ - (Spin.toReal (σ v₂ i)) ^ 2 * Ψ σ := by
    ext σ; ring
  have hb : (fun σ : Fin n → Config N S ↦
      ((Spin.toReal (σ v₁ i)) ^ 2 - quenchedSiteSqMean (S := S) β D h g i) * Ψ σ) =
      fun σ ↦ (Spin.toReal (σ v₁ i)) ^ 2 * Ψ σ -
        quenchedSiteSqMean (S := S) β D h g i * Ψ σ := by
    ext σ; ring
  rw [ha, hb, quenchedExpect_sub, quenchedExpect_sub]
  congr 1
  exact quenchedExpect_single_site_sq_mul_eq_mean_mul β D h g v₂ i Ψ hΨ2

/-- Quenched fresh-replica replacement for $T(q)$: when `v₁ ≠ v₂` are fresh replicas not appearing
in `Ψ`, $(R_{v_1, v_2} - q) \Psi$ has the same quenched expectation as $T(q) \Psi$. -/
theorem quenchedExpect_overlap_TGen_mul {N S n : ℕ} (β D h q : ℝ) (g : Disorder N)
    {v₁ v₂ : Fin n} (h12 : v₁ ≠ v₂) (Ψ : (Fin n → Config N S) → ℝ)
    (hΨ1 : ∀ σ τ : Fin n → Config N S, (∀ r ≠ v₁, σ r = τ r) → Ψ σ = Ψ τ)
    (hΨ2 : ∀ σ τ : Fin n → Config N S, (∀ r ≠ v₂, σ r = τ r) → Ψ σ = Ψ τ) :
    quenchedExpect β D h g (fun σ ↦ (overlap v₁ v₂ σ - q) * Ψ σ) =
      quenchedExpect β D h g (fun σ ↦ basisTGen (S := S) β D h q g * Ψ σ) := by
  have heq_lhs : (fun σ : Fin n → Config N S ↦ (overlap v₁ v₂ σ - q) * Ψ σ) =
      fun σ ↦ (∑ i : Fin N, Spin.toReal (σ v₁ i) * Spin.toReal (σ v₂ i) * Ψ σ) / (N : ℝ) -
        q * Ψ σ := by
    ext σ
    rw [overlap_def, sub_mul, div_mul_eq_mul_div, Finset.sum_mul]
  have heq_rhs : (fun σ : Fin n → Config N S ↦ basisTGen (S := S) β D h q g * Ψ σ) =
      fun σ ↦ (∑ i : Fin N, (quenchedSiteMean (S := S) β D h g i) ^ 2 * Ψ σ) / (N : ℝ) -
        q * Ψ σ := by
    ext σ
    rw [basisTGen_def, sub_mul, div_mul_eq_mul_div, Finset.sum_mul]
  rw [heq_lhs, heq_rhs, quenchedExpect_sub, quenchedExpect_sub, quenchedExpect_div_const,
    quenchedExpect_div_const, quenchedExpect_finset_sum, quenchedExpect_finset_sum]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have ha : (fun σ : Fin n → Config N S ↦ Spin.toReal (σ v₁ i) * Spin.toReal (σ v₂ i) * Ψ σ) =
      fun σ ↦ Spin.toReal (σ v₁ i) * (Spin.toReal (σ v₂ i) * Ψ σ) := by ext σ; ring
  have hb : (fun σ : Fin n → Config N S ↦
      quenchedSiteMean (S := S) β D h g i * (Spin.toReal (σ v₂ i) * Ψ σ)) =
      fun σ ↦ Spin.toReal (σ v₂ i) * (quenchedSiteMean (S := S) β D h g i * Ψ σ) := by
    ext σ; ring
  have hc : (fun σ : Fin n → Config N S ↦ (quenchedSiteMean (S := S) β D h g i) ^ 2 * Ψ σ) =
      fun σ ↦ quenchedSiteMean (S := S) β D h g i *
        (quenchedSiteMean (S := S) β D h g i * Ψ σ) := by
    ext σ; ring
  rw [ha]
  rw [quenchedExpect_single_site_mul_eq_mean_mul β D h g v₁ i _
    (fun σ τ hst ↦ by rw [hst v₂ h12.symm, hΨ1 σ τ hst]),
    hb, hc]
  exact quenchedExpect_single_site_mul_eq_mean_mul β D h g v₂ i _
    (fun σ τ hst ↦ by rw [hΨ2 σ τ hst])

/-- Quenched fresh-replica replacement for $S(p)$: when `v₁` is a fresh replica not appearing in
`Ψ`, $(R_{v_1, v_1} - p) \Psi$ has the same quenched expectation as $S(p) \Psi$. -/
theorem quenchedExpect_overlap_SGen_mul {N S n : ℕ} (β D h p : ℝ) (g : Disorder N)
    (v₁ : Fin n) (Ψ : (Fin n → Config N S) → ℝ)
    (hΨ1 : ∀ σ τ : Fin n → Config N S, (∀ r ≠ v₁, σ r = τ r) → Ψ σ = Ψ τ) :
    quenchedExpect β D h g (fun σ ↦ (overlap v₁ v₁ σ - p) * Ψ σ) =
      quenchedExpect β D h g (fun σ ↦ basisSGen (S := S) β D h p g * Ψ σ) := by
  have heq_lhs : (fun σ : Fin n → Config N S ↦ (overlap v₁ v₁ σ - p) * Ψ σ) =
      fun σ ↦ (∑ i : Fin N, (Spin.toReal (σ v₁ i)) ^ 2 * Ψ σ) / (N : ℝ) - p * Ψ σ := by
    ext σ
    rw [overlap_def, sub_mul, div_mul_eq_mul_div, Finset.sum_mul]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have heq_rhs : (fun σ : Fin n → Config N S ↦ basisSGen (S := S) β D h p g * Ψ σ) =
      fun σ ↦ (∑ i : Fin N, quenchedSiteSqMean (S := S) β D h g i * Ψ σ) / (N : ℝ) - p * Ψ σ := by
    ext σ
    rw [basisSGen_def, sub_mul, div_mul_eq_mul_div, Finset.sum_mul]
  rw [heq_lhs, heq_rhs, quenchedExpect_sub, quenchedExpect_sub, quenchedExpect_div_const,
    quenchedExpect_div_const, quenchedExpect_finset_sum, quenchedExpect_finset_sum]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact quenchedExpect_single_site_sq_mul_eq_mean_mul β D h g v₁ i Ψ hΨ1

/-- Fresh-replica overlap representation of the five single-basis annealed expectations
(`\label{claim: basis to overlap}`, lines 521–526). -/
theorem claim_basis_to_overlap {N S n : ℕ} (β D h p q : ℝ) {i₁ i₂ k l : Fin n}
    (hkl : k ≠ l) (h1l : i₁ ≠ l) (h2k : i₂ ≠ k) :
    nuDisorderReplica (N := N) (S := S) β D h
          (fun g (σ : Fin n → Config N S) ↦ basisTkl β D h i₁ i₂ g σ) =
        nu (N := N) (S := S) β D h
          (fun σ ↦ overlap i₁ i₂ σ - overlap i₁ l σ - overlap k i₂ σ + overlap k l σ) ∧
      nuDisorderReplica (N := N) (S := S) β D h
          (fun g (σ : Fin n → Config N S) ↦ basisTk β D h i₁ g σ) =
        nu (N := N) (S := S) β D h (fun σ ↦ overlap i₁ l σ - overlap k l σ) ∧
      nuDisorderReplica (N := N) (S := S) β D h
          (fun g (σ : Fin n → Config N S) ↦ basisSl β D h i₁ g σ) =
        nu (N := N) (S := S) β D h (fun σ ↦ overlap i₁ i₁ σ - overlap k k σ) ∧
      nuDisorderReplica (N := N) (S := S) β D h
          (fun g (_ : Fin n → Config N S) ↦ basisTGen (S := S) β D h q g) =
        nu (N := N) (S := S) β D h (fun σ ↦ overlap k l σ - q) ∧
      nuDisorderReplica (N := N) (S := S) β D h
          (fun g (_ : Fin n → Config N S) ↦ basisSGen (S := S) β D h p g) =
        nu (N := N) (S := S) β D h (fun σ ↦ overlap k k σ - p) := by
  have hΨ : ∀ r : Fin n, ∀ σ τ : Fin n → Config N S, (∀ j ≠ r, σ j = τ j) → (1 : ℝ) = 1 :=
    fun _ _ _ _ ↦ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [nuDisorderReplica_def, nu_def]
    refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    have hq := quenchedExpect_overlap_Tkl_mul (N := N) (S := S) β D h g hkl h1l h2k
      (fun _ ↦ (1 : ℝ)) (hΨ k) (hΨ l)
    simpa only [mul_one] using hq.symm
  · rw [nuDisorderReplica_def, nu_def]
    refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    have hq := quenchedExpect_overlap_Tk_mul (N := N) (S := S) β D h g hkl h1l
      (fun _ ↦ (1 : ℝ)) (hΨ k) (hΨ l)
    simpa only [mul_one] using hq.symm
  · rw [nuDisorderReplica_def, nu_def]
    refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    have hq := quenchedExpect_overlap_Sl_mul (N := N) (S := S) β D h g i₁ k
      (fun _ ↦ (1 : ℝ)) (hΨ k)
    simpa only [mul_one] using hq.symm
  · rw [nuDisorderReplica_def, nu_def]
    refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    have hq := quenchedExpect_overlap_TGen_mul (N := N) (S := S) β D h q g hkl
      (fun _ ↦ (1 : ℝ)) (hΨ k) (hΨ l)
    simpa only [mul_one] using hq.symm
  · rw [nuDisorderReplica_def, nu_def]
    refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    have hq := quenchedExpect_overlap_SGen_mul (N := N) (S := S) β D h p g k
      (fun _ ↦ (1 : ℝ)) (hΨ k)
    simpa only [mul_one] using hq.symm

/-- Fresh-replica overlap factor $U_v$ (`\label{eq: general rewrite}`, repaired `p`/`q`
assignment) corresponding to a single Talagrand basis element `idx` using explicit auxiliary fresh
replicas `(r₁, r₂)`. -/
noncomputable def basisOverlapFactor {N S n m : ℕ} (p q : ℝ) (e : Fin n ↪ Fin m)
    (idx : BasisIdx n) (r₁ r₂ : Fin m) (σ : Fin m → Config N S) : ℝ :=
  match idx with
  | .tkl pair =>
    overlap (e pair.1.1) (e pair.1.2) σ - overlap (e pair.1.1) r₂ σ -
      overlap r₁ (e pair.1.2) σ + overlap r₁ r₂ σ
  | .tk k => overlap (e k) r₂ σ - overlap r₁ r₂ σ
  | .t => overlap r₁ r₂ σ - q
  | .sk k => overlap (e k) (e k) σ - overlap r₁ r₁ σ
  | .s => overlap r₁ r₁ σ - p

@[simp] theorem basisOverlapFactor_tkl {N S n m : ℕ} (p q : ℝ) (e : Fin n ↪ Fin m)
    (pair : {p : Fin n × Fin n // p.1 < p.2}) (r₁ r₂ : Fin m) (σ : Fin m → Config N S) :
    basisOverlapFactor p q e (.tkl pair) r₁ r₂ σ =
      overlap (e pair.1.1) (e pair.1.2) σ - overlap (e pair.1.1) r₂ σ -
        overlap r₁ (e pair.1.2) σ + overlap r₁ r₂ σ := by rfl

@[simp] theorem basisOverlapFactor_tk {N S n m : ℕ} (p q : ℝ) (e : Fin n ↪ Fin m)
    (k : Fin n) (r₁ r₂ : Fin m) (σ : Fin m → Config N S) :
    basisOverlapFactor p q e (.tk k) r₁ r₂ σ =
      overlap (e k) r₂ σ - overlap r₁ r₂ σ := by rfl

@[simp] theorem basisOverlapFactor_t {N S n m : ℕ} (p q : ℝ) (e : Fin n ↪ Fin m)
    (r₁ r₂ : Fin m) (σ : Fin m → Config N S) :
    basisOverlapFactor p q e .t r₁ r₂ σ = overlap r₁ r₂ σ - q := by rfl

@[simp] theorem basisOverlapFactor_sk {N S n m : ℕ} (p q : ℝ) (e : Fin n ↪ Fin m)
    (k : Fin n) (r₁ r₂ : Fin m) (σ : Fin m → Config N S) :
    basisOverlapFactor p q e (.sk k) r₁ r₂ σ =
      overlap (e k) (e k) σ - overlap r₁ r₁ σ := by rfl

@[simp] theorem basisOverlapFactor_s {N S n m : ℕ} (p q : ℝ) (e : Fin n ↪ Fin m)
    (r₁ r₂ : Fin m) (σ : Fin m → Config N S) :
    basisOverlapFactor p q e .s r₁ r₂ σ = overlap r₁ r₁ σ - p := by rfl

/-- General quenched single-factor replacement (`\label{eq: general rewrite}`): replacing a single
basis factor `basisEvalGen idx g (σ ∘ e)` by `basisOverlapFactor p q e idx r₁ r₂ σ` preserves
`quenchedExpect` whenever `r₁ ≠ r₂` are outside `range e` and `Ψ` does not depend on `r₁, r₂`. -/
theorem quenchedExpect_basisEvalGen_mul {N S n m : ℕ} (β D h p q : ℝ) (g : Disorder N)
    (e : Fin n ↪ Fin m) (idx : BasisIdx n) {r₁ r₂ : Fin m} (hr : r₁ ≠ r₂)
    (hr₁ : r₁ ∉ Set.range e) (hr₂ : r₂ ∉ Set.range e) (Ψ : (Fin m → Config N S) → ℝ)
    (hΨ1 : ∀ σ τ : Fin m → Config N S, (∀ j ≠ r₁, σ j = τ j) → Ψ σ = Ψ τ)
    (hΨ2 : ∀ σ τ : Fin m → Config N S, (∀ j ≠ r₂, σ j = τ j) → Ψ σ = Ψ τ) :
    quenchedExpect β D h g (fun σ ↦ basisOverlapFactor p q e idx r₁ r₂ σ * Ψ σ) =
      quenchedExpect β D h g (fun σ ↦ basisEvalGen β D h p q idx g (σ ∘ e) * Ψ σ) := by
  have hne1 : ∀ k : Fin n, e k ≠ r₁ := fun k hk ↦ hr₁ ⟨k, hk⟩
  have hne2 : ∀ k : Fin n, e k ≠ r₂ := fun k hk ↦ hr₂ ⟨k, hk⟩
  cases idx with
  | tkl pair =>
    have hrhs : (fun σ : Fin m → Config N S ↦
        basisEvalGen β D h p q (.tkl pair) g (σ ∘ e) * Ψ σ) =
        fun σ ↦ basisTkl β D h (e pair.1.1) (e pair.1.2) g σ * Ψ σ := by
      ext σ
      simp only [basisEvalGen_tkl, basisTkl_def, Function.comp_apply]
    rw [hrhs]
    exact quenchedExpect_overlap_Tkl_mul β D h g hr (hne2 _) (hne1 _) Ψ hΨ1 hΨ2
  | tk k =>
    have hrhs : (fun σ : Fin m → Config N S ↦
        basisEvalGen β D h p q (.tk k) g (σ ∘ e) * Ψ σ) =
        fun σ ↦ basisTk β D h (e k) g σ * Ψ σ := by
      ext σ
      simp only [basisEvalGen_tk, basisTk_def, Function.comp_apply]
    rw [hrhs]
    exact quenchedExpect_overlap_Tk_mul β D h g hr (hne2 _) Ψ hΨ1 hΨ2
  | t =>
    simpa only [basisOverlapFactor, basisEvalGen_t] using
      quenchedExpect_overlap_TGen_mul β D h q g hr Ψ hΨ1 hΨ2
  | sk k =>
    have hrhs : (fun σ : Fin m → Config N S ↦
        basisEvalGen β D h p q (.sk k) g (σ ∘ e) * Ψ σ) =
        fun σ ↦ basisSl β D h (e k) g σ * Ψ σ := by
      ext σ
      simp only [basisEvalGen_sk, basisSl_def, Function.comp_apply]
    rw [hrhs]
    exact quenchedExpect_overlap_Sl_mul β D h g (e k) r₁ Ψ hΨ1
  | s =>
    simpa only [basisOverlapFactor, basisEvalGen_s] using
      quenchedExpect_overlap_SGen_mul β D h p g r₁ Ψ hΨ1

/-- Inductive fresh-replica product identity (`\label{eq: general rewrite}`, lines 1311–1314):
for any finite list `factors : List (BasisIdx n)` of length `H`, allocating two fresh auxiliary
replicas `(r₁ v, r₂ v)` for each factor `v` transforms the disorder-replica expectation of
$\prod_{v} \mathrm{basisEvalGen}(v)$ on `n` replicas into the annealed expectation `nu` of
$\prod_{v} U_v$ on `n + 2 * H` replicas. -/
theorem nuDisorderReplica_prod_basisEvalGen {N S n : ℕ} (β D h p q : ℝ)
    (factors : List (BasisIdx n)) :
    let e : Fin n ↪ Fin (n + 2 * factors.length) := Fin.castAddEmb (2 * factors.length)
    let r₁ : Fin factors.length → Fin (n + 2 * factors.length) :=
      fun v ↦ ⟨n + 2 * v.1, by omega⟩
    let r₂ : Fin factors.length → Fin (n + 2 * factors.length) :=
      fun v ↦ ⟨n + 2 * v.1 + 1, by omega⟩
    nuDisorderReplica (N := N) (S := S) β D h
        (fun g (σ : Fin n → Config N S) ↦
          ∏ v : Fin factors.length, basisEvalGen β D h p q (factors.get v) g σ) =
      nu (N := N) (S := S) β D h
        (fun σ : Fin (n + 2 * factors.length) → Config N S ↦
          ∏ v : Fin factors.length,
            basisOverlapFactor p q e (factors.get v) (r₁ v) (r₂ v) σ) := by
  dsimp only
  rw [nuDisorderReplica_def, nu_def]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  let H := factors.length
  let e : Fin n ↪ Fin (n + 2 * H) := Fin.castAddEmb (2 * H)
  let r₁ : Fin H → Fin (n + 2 * H) := fun v ↦ ⟨n + 2 * v.1, by omega⟩
  let r₂ : Fin H → Fin (n + 2 * H) := fun v ↦ ⟨n + 2 * v.1 + 1, by omega⟩
  have hr_ne : ∀ v : Fin H, r₁ v ≠ r₂ v := by
    intro v hv
    have := congrArg Fin.val hv
    dsimp [r₁, r₂] at this
    omega
  have hr₁_not : ∀ v : Fin H, r₁ v ∉ Set.range e := by
    intro v ⟨k, hk⟩
    have := congrArg Fin.val hk
    dsimp [e, r₁] at this
    omega
  have hr₂_not : ∀ v : Fin H, r₂ v ∉ Set.range e := by
    intro v ⟨k, hk⟩
    have := congrArg Fin.val hk
    dsimp [e, r₂] at this
    omega
  have hre : quenchedExpect β D h g
      (fun σ : Fin n → Config N S ↦ ∏ v : Fin H, basisEvalGen β D h p q (factors.get v) g σ) =
      quenchedExpect β D h g
        (fun σ : Fin (n + 2 * H) → Config N S ↦
          ∏ v : Fin H, basisEvalGen β D h p q (factors.get v) g (σ ∘ e)) :=
    (quenchedExpect_reindex β D h g e
      (fun τ : Fin n → Config N S ↦
        ∏ v : Fin H, basisEvalGen β D h p q (factors.get v) g τ)).symm
  change quenchedExpect β D h g
      (fun σ : Fin n → Config N S ↦ ∏ v : Fin H, basisEvalGen β D h p q (factors.get v) g σ) =
    quenchedExpect β D h g
      (fun σ : Fin (n + 2 * H) → Config N S ↦
        ∏ v : Fin H, basisOverlapFactor p q e (factors.get v) (r₁ v) (r₂ v) σ)
  rw [hre]
  have hstep : ∀ k : ℕ, k ≤ H →
      quenchedExpect β D h g
          (fun σ : Fin (n + 2 * H) → Config N S ↦
            (∏ v : Fin H, if v.1 < k
              then basisOverlapFactor p q e (factors.get v) (r₁ v) (r₂ v) σ
              else basisEvalGen β D h p q (factors.get v) g (σ ∘ e))) =
        quenchedExpect β D h g
          (fun σ : Fin (n + 2 * H) → Config N S ↦
            ∏ v : Fin H, basisEvalGen β D h p q (factors.get v) g (σ ∘ e)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.not_lt_zero, ↓reduceIte]
    | succ k ih =>
      have hk' : k < H := hk
      let v₀ : Fin H := ⟨k, hk'⟩
      let rest : (Fin (n + 2 * H) → Config N S) → ℝ := fun σ ↦
        ∏ v ∈ Finset.univ.erase v₀,
          (if v.1 < k
            then basisOverlapFactor p q e (factors.get v) (r₁ v) (r₂ v) σ
            else basisEvalGen β D h p q (factors.get v) g (σ ∘ e))
      have hfactor_eq : ∀ σ : Fin (n + 2 * H) → Config N S,
          (∏ v : Fin H, if v.1 < k + 1
              then basisOverlapFactor p q e (factors.get v) (r₁ v) (r₂ v) σ
              else basisEvalGen β D h p q (factors.get v) g (σ ∘ e)) =
            basisOverlapFactor p q e (factors.get v₀) (r₁ v₀) (r₂ v₀) σ * rest σ := by
        intro σ
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)]
        have hv₀ : v₀.1 < k + 1 := by simp [v₀]
        simp only [hv₀, ↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun v hv ↦ ?_
        have hne : v.1 ≠ k := fun hvk ↦ (Finset.mem_erase.mp hv).1 (Fin.ext hvk)
        have hiff : v.1 < k + 1 ↔ v.1 < k := by omega
        simp only [hiff]
      have hfactor_old : ∀ σ : Fin (n + 2 * H) → Config N S,
          (∏ v : Fin H, if v.1 < k
              then basisOverlapFactor p q e (factors.get v) (r₁ v) (r₂ v) σ
              else basisEvalGen β D h p q (factors.get v) g (σ ∘ e)) =
            basisEvalGen β D h p q (factors.get v₀) g (σ ∘ e) * rest σ := by
        intro σ
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)]
        have hv₀ : ¬ (v₀.1 < k) := by simp [v₀]
        simp only [hv₀, ↓reduceIte]
        rfl
      have hrest_indep : ∀ (r : Fin (n + 2 * H)),
          (r = r₁ v₀ ∨ r = r₂ v₀) →
          ∀ σ τ : Fin (n + 2 * H) → Config N S,
            (∀ j ≠ r, σ j = τ j) → rest σ = rest τ := by
        intro r hr_eq σ τ hst
        refine Finset.prod_congr rfl fun v hv ↦ ?_
        have hne_v : v ≠ v₀ := (Finset.mem_erase.mp hv).1
        have hne_val : v.1 ≠ v₀.1 := fun h0 ↦ hne_v (Fin.ext h0)
        have hne_r1 : r₁ v ≠ r := by
          rcases hr_eq with h_r1 | h_r2
          · rw [h_r1]
            intro h0
            have := congrArg Fin.val h0
            dsimp [r₁] at this
            omega
          · rw [h_r2]
            intro h0
            have := congrArg Fin.val h0
            dsimp [r₁, r₂] at this
            omega
        have hne_r2 : r₂ v ≠ r := by
          rcases hr_eq with h_r1 | h_r2
          · rw [h_r1]
            intro h0
            have := congrArg Fin.val h0
            dsimp [r₁, r₂] at this
            omega
          · rw [h_r2]
            intro h0
            have := congrArg Fin.val h0
            dsimp [r₂] at this
            omega
        have hne_e : ∀ m : Fin n, e m ≠ r := by
          intro m hm
          rcases hr_eq with h_r1 | h_r2
          · exact hr₁_not v₀ ⟨m, h_r1 ▸ hm⟩
          · exact hr₂_not v₀ ⟨m, h_r2 ▸ hm⟩
        split_ifs
        · cases factors.get v with
          | tkl pair =>
            simp only [basisOverlapFactor, overlap_def]
            rw [show σ (e pair.1.1) = τ (e pair.1.1) from hst _ (hne_e _),
              show σ (e pair.1.2) = τ (e pair.1.2) from hst _ (hne_e _),
              show σ (r₁ v) = τ (r₁ v) from hst _ hne_r1,
              show σ (r₂ v) = τ (r₂ v) from hst _ hne_r2]
          | tk a =>
            simp only [basisOverlapFactor, overlap_def]
            rw [show σ (e a) = τ (e a) from hst _ (hne_e _),
              show σ (r₁ v) = τ (r₁ v) from hst _ hne_r1,
              show σ (r₂ v) = τ (r₂ v) from hst _ hne_r2]
          | t =>
            simp only [basisOverlapFactor, overlap_def]
            rw [show σ (r₁ v) = τ (r₁ v) from hst _ hne_r1,
              show σ (r₂ v) = τ (r₂ v) from hst _ hne_r2]
          | sk a =>
            simp only [basisOverlapFactor, overlap_def]
            rw [show σ (e a) = τ (e a) from hst _ (hne_e _),
              show σ (r₁ v) = τ (r₁ v) from hst _ hne_r1]
          | s =>
            simp only [basisOverlapFactor, overlap_def]
            rw [show σ (r₁ v) = τ (r₁ v) from hst _ hne_r1]
        · have hcomp : σ ∘ e = τ ∘ e := funext fun m ↦ hst (e m) (hne_e m)
          rw [hcomp]
      simp_rw [hfactor_eq]
      rw [quenchedExpect_basisEvalGen_mul β D h p q g e (factors.get v₀) (hr_ne v₀)
        (hr₁_not v₀) (hr₂_not v₀) rest
        (hrest_indep (r₁ v₀) (Or.inl rfl)) (hrest_indep (r₂ v₀) (Or.inr rfl))]
      simp_rw [← hfactor_old]
      exact ih (by omega)
  have hfinal := hstep H le_rfl
  have htrue : (fun σ : Fin (n + 2 * H) → Config N S ↦
      ∏ v : Fin H, if v.1 < H
        then basisOverlapFactor p q e (factors.get v) (r₁ v) (r₂ v) σ
        else basisEvalGen β D h p q (factors.get v) g (σ ∘ e)) =
      fun σ : Fin (n + 2 * H) → Config N S ↦
        ∏ v : Fin H, basisOverlapFactor p q e (factors.get v) (r₁ v) (r₂ v) σ := by
    ext σ
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    simp only [v.isLt, ↓reduceIte]
  rw [← hfinal, htrue]

end Papers.arxiv_2312_15774
