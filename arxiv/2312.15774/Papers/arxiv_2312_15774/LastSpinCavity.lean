module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueqi Sheng, Qiang Wu, "Central limit
   theorem of overlap for the mean field Ghatak–Sherrington model", arXiv:2312.15774 (v2),
   https://arxiv.org/abs/2312.15774, DOI: https://doi.org/10.1063/5.0213436. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15774.BasisCavity

import Mathlib.Tactic

/-!
# Last-Spin Replacement and General Cavity Decomposition

This module formalizes the last-spin overlap replacement (`lem_last_spin`,
`\label{lemma:last spin}`), its decoupled expectation corollary (`cor_last_spin`,
`\label{cor: last spin}`), the second-order derivative initialization (`nu0_lastSpin_decomp`,
`\label{eq: deriv init}`), and the general cavity decomposition (`general_cavity_decomp`,
`\label{eq: general rewrite2}`) together with its decoupled form
(`general_cavity_decomp_decoupled`).

## Main declarations

- **Last-spin replacement**: `lem_last_spin_overlap_basis_mixed`,
  `cor_last_spin_overlap_basis_mixed`, `lem_last_spin_general`, `lem_last_spin`,
  `cor_last_spin_general`, `cor_last_spin`.
- **Derivative initialization and general cavity decomposition**: `nu0_lastSpin_decomp_general`,
  `nu0_lastSpin_decomp`, `general_cavity_decomp`, `general_cavity_decomp_decoupled`,
  `general_cavity_decomp_decoupled_fresh`.

## Source correspondence

- `main.tex` (`arXiv:2312.15774v2`):
  - Section 3 (`\label{lemma:last spin}`, `\label{cor: last spin}`, lines 669–691).
  - Section 4 (`\label{eq: general rewrite2}`, lines 1326–1329; `\label{eq: deriv init}`,
    lines 2270–2273).
-/

public section

open Finset Filter MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2312_15774

open ProbabilityTheory

/-! ### 1. Site-Symmetry and First-`(N - 1)`-Sites Helpers -/

private lemma basisOverlapFactor_sitePerm {N S n m : ℕ} (p q : ℝ) (e : Fin n ↪ Fin m)
    (idx : BasisIdx n) (r₁ r₂ : Fin m) (π : Equiv.Perm (Fin N)) (σ : Fin m → Config N S) :
    basisOverlapFactor p q e idx r₁ r₂ (fun r ↦ Config.sitePerm π (σ r)) =
      basisOverlapFactor p q e idx r₁ r₂ σ := by
  cases idx <;> simp only [basisOverlapFactor_tkl, basisOverlapFactor_tk, basisOverlapFactor_t,
    basisOverlapFactor_sk, basisOverlapFactor_s, overlap_sitePerm]

private lemma prod_basisOverlapFactor_sitePerm {N S n m : ℕ} {ι : Type*} (s : Finset ι)
    (p q : ℝ) (e : ι → Fin n ↪ Fin m) (idx : ι → BasisIdx n) (r₁ r₂ : ι → Fin m)
    (π : Equiv.Perm (Fin N)) (σ : Fin m → Config N S) :
    (∏ v ∈ s, basisOverlapFactor p q (e v) (idx v) (r₁ v) (r₂ v)
        (fun r ↦ Config.sitePerm π (σ r))) =
      ∏ v ∈ s, basisOverlapFactor p q (e v) (idx v) (r₁ v) (r₂ v) σ :=
  Finset.prod_congr rfl fun v _ ↦ basisOverlapFactor_sitePerm p q (e v) (idx v) (r₁ v) (r₂ v) π σ

private lemma prod_basisOverlapFactorMinus_eq_of_eq_init {N S n m : ℕ} {ι : Type*} (s : Finset ι)
    (hN : 1 ≤ N) (p q : ℝ) (e : ι → Fin n ↪ Fin m) (idx : ι → BasisIdx n) (r₁ r₂ : ι → Fin m)
    {σ τ : Fin m → Config N S} (hinit : ∀ r : Fin m, ∀ i : Fin N, i.1 < N - 1 → σ r i = τ r i) :
    (∏ v ∈ s, basisOverlapFactorMinus hN p q (e v) (idx v) (r₁ v) (r₂ v) σ) =
      ∏ v ∈ s, basisOverlapFactorMinus hN p q (e v) (idx v) (r₁ v) (r₂ v) τ :=
  Finset.prod_congr rfl fun v _ ↦
    basisOverlapFactorMinus_eq_of_eq_init hN p q (e v) (idx v) (r₁ v) (r₂ v) hinit

private lemma prod_list_cons' {α : Type*} (x : α) (xs : List α) (f : α → ℝ) :
    (∏ v : Fin (x :: xs).length, f ((x :: xs).get v)) =
      f x * ∏ v : Fin xs.length, f (xs.get v) := by
  simpa using Fin.prod_univ_succ (fun v : Fin (x :: xs).length ↦ f ((x :: xs).get v))

/-! ### 2. Last-Spin Replacement (`\label{lemma:last spin}`, `\label{cor: last spin}`) -/

private lemma lem_last_spin_overlap_part {S n m : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    {ι₁ ι₂ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (e₁ : ι₁ → Fin n ↪ Fin m) (idx₁ : ι₁ → BasisIdx n) (r₁₁ r₁₂ : ι₁ → Fin m)
    (hr₁_ne : ∀ v ∈ s₁, r₁₁ v ≠ r₁₂ v)
    (hr₁_n1 : ∀ v ∈ s₁, r₁₁ v ∉ Set.range (e₁ v))
    (hr₁_n2 : ∀ v ∈ s₁, r₁₂ v ∉ Set.range (e₁ v))
    (e₂ : ι₂ → Fin n ↪ Fin m) (idx₂ : ι₂ → BasisIdx n) (r₂₁ r₂₂ : ι₂ → Fin m)
    (hr₂_ne : ∀ v ∈ s₂, r₂₁ v ≠ r₂₂ v)
    (hr₂_n1 : ∀ v ∈ s₂, r₂₁ v ∉ Set.range (e₂ v))
    (hr₂_n2 : ∀ v ∈ s₂, r₂₂ v ∉ Set.range (e₂ v))
    (mp₀ p₀ : List (Fin m × Fin m))
    (B : ∀ N : ℕ, (Fin m → Config N S) → ℝ)
    (C : ℝ) (hC : ∀ N : ℕ, 1 ≤ N → ∀ σ, |B N σ| ≤ C) :
    isOrderNO ((mp₀.length + p₀.length + s₁.card + s₂.card : ℕ) + 1 : ℝ) (fun N ↦
      if hN : 1 ≤ N then
        nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
          B N σ *
            (∏ v : Fin mp₀.length,
              (overlap (mp₀.get v).1 (mp₀.get v).2 σ -
                targetOverlap S β D h (mp₀.get v).1 (mp₀.get v).2)) *
            (∏ v : Fin p₀.length,
              (overlap (p₀.get v).1 (p₀.get v).2 σ -
                targetOverlap S β D h (p₀.get v).1 (p₀.get v).2)) *
            (∏ v ∈ s₁, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
              (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
            (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
              (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ)) -
        nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
          B N σ *
            (∏ v : Fin mp₀.length,
              (overlapMinus hN (mp₀.get v).1 (mp₀.get v).2 σ -
                targetOverlap S β D h (mp₀.get v).1 (mp₀.get v).2)) *
            (∏ v : Fin p₀.length,
              (overlap (p₀.get v).1 (p₀.get v).2 σ -
                targetOverlap S β D h (p₀.get v).1 (p₀.get v).2)) *
            (∏ v ∈ s₁, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
              (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
            (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
              (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ))
      else 0) := by
  induction mp₀ generalizing p₀ B C with
  | nil =>
    exact (isOrderNO_congr fun N hN ↦ by simp [hN]).mpr
      (isOrderNO_zero ((0 + p₀.length + s₁.card + s₂.card : ℕ) + 1 : ℝ))
  | cons q qs ih =>
    have hih := ih (q :: p₀) B C hC
    let B' : ∀ N : ℕ, (Fin m → Config N S) → ℝ := fun N σ ↦
      if hN : 1 ≤ N then B N σ * lastSpinProd hN q.1 q.2 σ else 0
    have hC' : ∀ N : ℕ, 1 ≤ N → ∀ σ, |B' N σ| ≤ max C 0 * (S : ℝ) ^ 2 := fun N hN σ ↦ by
      simp only [B', hN, ↓reduceDIte, abs_mul]
      exact mul_le_mul ((hC N hN σ).trans (le_max_left _ _))
        (abs_lastSpinProd_le hN q.1 q.2 σ) (abs_nonneg _) (le_max_right _ _)
    have hlast := isOrderNO_nu_abs_overlap_basis_mixed (S := S) (n := n) (m := m) D h hβ0 hβ
      s₁ s₂ e₁ idx₁ r₁₁ r₁₂ hr₁_ne hr₁_n1 hr₁_n2 e₂ idx₂ r₂₁ r₂₂ hr₂_ne hr₂_n1 hr₂_n2
      qs p₀ B' (max C 0 * (S : ℝ) ^ 2) hC'
    have hdiv := isOrderNO_div_nat hlast
    let k : ℝ := ((q :: qs).length + p₀.length + s₁.card + s₂.card : ℕ) + 1
    have hih' : isOrderNO k _ := isOrderNO_mono (by
      simp only [k, List.length_cons, Nat.cast_add, Nat.cast_one]; linarith) hih
    have hdiv' : isOrderNO k _ := isOrderNO_mono (by
      simp only [k, List.length_cons, Nat.cast_add, Nat.cast_one]; linarith) hdiv
    have hsum := isOrderNO_add hih' hdiv'
    refine (isOrderNO_congr fun N hN ↦ ?_).mp hsum
    simp only [hN, ↓reduceDIte]
    have hexp :
        nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
            B N σ *
              (∏ v : Fin (q :: qs).length,
                (overlap ((q :: qs).get v).1 ((q :: qs).get v).2 σ -
                  targetOverlap S β D h ((q :: qs).get v).1 ((q :: qs).get v).2)) *
              (∏ v : Fin p₀.length,
                (overlap (p₀.get v).1 (p₀.get v).2 σ -
                  targetOverlap S β D h (p₀.get v).1 (p₀.get v).2)) *
              (∏ v ∈ s₁, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
                (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
              (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
                (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ)) -
          nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
            B N σ *
              (∏ v : Fin (q :: qs).length,
                (overlapMinus hN ((q :: qs).get v).1 ((q :: qs).get v).2 σ -
                  targetOverlap S β D h ((q :: qs).get v).1 ((q :: qs).get v).2)) *
              (∏ v : Fin p₀.length,
                (overlap (p₀.get v).1 (p₀.get v).2 σ -
                  targetOverlap S β D h (p₀.get v).1 (p₀.get v).2)) *
              (∏ v ∈ s₁, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
                (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
              (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
                (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ)) =
          nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
            B N σ *
              (∏ v : Fin (q :: qs).length,
                (overlap ((q :: qs).get v).1 ((q :: qs).get v).2 σ -
                  targetOverlap S β D h ((q :: qs).get v).1 ((q :: qs).get v).2)) *
              (∏ v : Fin p₀.length,
                (overlap (p₀.get v).1 (p₀.get v).2 σ -
                  targetOverlap S β D h (p₀.get v).1 (p₀.get v).2)) *
              (∏ v ∈ s₁, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
                (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
              (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
                (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ)) -
          nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
            B N σ *
              (∏ v : Fin qs.length,
                (overlapMinus hN (qs.get v).1 (qs.get v).2 σ -
                  targetOverlap S β D h (qs.get v).1 (qs.get v).2)) *
              (∏ v : Fin (q :: p₀).length,
                (overlap ((q :: p₀).get v).1 ((q :: p₀).get v).2 σ -
                  targetOverlap S β D h ((q :: p₀).get v).1 ((q :: p₀).get v).2)) *
              (∏ v ∈ s₁, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
                (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
              (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
                (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ)) +
          nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
            B' N σ *
              (∏ v : Fin qs.length,
                (overlapMinus hN (qs.get v).1 (qs.get v).2 σ -
                  targetOverlap S β D h (qs.get v).1 (qs.get v).2)) *
              (∏ v : Fin p₀.length,
                (overlap (p₀.get v).1 (p₀.get v).2 σ -
                  targetOverlap S β D h (p₀.get v).1 (p₀.get v).2)) *
              (∏ v ∈ s₁, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
                (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
              (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
                (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ)) / (N : ℝ) := by
      have hsub :
          nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
            B N σ *
              (∏ v : Fin qs.length,
                (overlapMinus hN (qs.get v).1 (qs.get v).2 σ -
                  targetOverlap S β D h (qs.get v).1 (qs.get v).2)) *
              (∏ v : Fin (q :: p₀).length,
                (overlap ((q :: p₀).get v).1 ((q :: p₀).get v).2 σ -
                  targetOverlap S β D h ((q :: p₀).get v).1 ((q :: p₀).get v).2)) *
              (∏ v ∈ s₁, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
                (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
              (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
                (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ)) -
          nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
            B N σ *
              (∏ v : Fin (q :: qs).length,
                (overlapMinus hN ((q :: qs).get v).1 ((q :: qs).get v).2 σ -
                  targetOverlap S β D h ((q :: qs).get v).1 ((q :: qs).get v).2)) *
              (∏ v : Fin p₀.length,
                (overlap (p₀.get v).1 (p₀.get v).2 σ -
                  targetOverlap S β D h (p₀.get v).1 (p₀.get v).2)) *
              (∏ v ∈ s₁, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
                (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
              (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
                (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ)) =
          nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
            B' N σ *
              (∏ v : Fin qs.length,
                (overlapMinus hN (qs.get v).1 (qs.get v).2 σ -
                  targetOverlap S β D h (qs.get v).1 (qs.get v).2)) *
              (∏ v : Fin p₀.length,
                (overlap (p₀.get v).1 (p₀.get v).2 σ -
                  targetOverlap S β D h (p₀.get v).1 (p₀.get v).2)) *
              (∏ v ∈ s₁, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
                (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
              (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
                (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ)) / (N : ℝ) := by
        rw [← nu_div_const, ← nu_sub]
        refine congrArg (nu β D h) (funext fun σ ↦ ?_)
        rw [prod_list_cons' q p₀ (fun p ↦ overlap p.1 p.2 σ - targetOverlap S β D h p.1 p.2),
          prod_list_cons' q qs
            (fun p ↦ overlapMinus hN p.1 p.2 σ - targetOverlap S β D h p.1 p.2)]
        simp only [B', hN, ↓reduceDIte, overlapMinus_def]
        ring
      linarith
    rw [hexp]
    have heq1 : ∀ σ : Fin m → Config N S,
        B N σ *
            (∏ v : Fin (q :: qs).length,
              (overlap ((q :: qs).get v).1 ((q :: qs).get v).2 σ -
                targetOverlap S β D h ((q :: qs).get v).1 ((q :: qs).get v).2)) *
            (∏ v : Fin p₀.length,
              (overlap (p₀.get v).1 (p₀.get v).2 σ -
                targetOverlap S β D h (p₀.get v).1 (p₀.get v).2)) =
          B N σ *
            (∏ v : Fin qs.length,
              (overlap (qs.get v).1 (qs.get v).2 σ -
                targetOverlap S β D h (qs.get v).1 (qs.get v).2)) *
            (∏ v : Fin (q :: p₀).length,
              (overlap ((q :: p₀).get v).1 ((q :: p₀).get v).2 σ -
                targetOverlap S β D h ((q :: p₀).get v).1 ((q :: p₀).get v).2)) := fun σ ↦ by
      rw [prod_list_cons' q qs (fun p ↦ overlap p.1 p.2 σ - targetOverlap S β D h p.1 p.2),
        prod_list_cons' q p₀ (fun p ↦ overlap p.1 p.2 σ - targetOverlap S β D h p.1 p.2)]
      ring
    simp_rw [heq1]

private lemma lem_last_spin_basis_part {S n m : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    {ι₁ ι₂ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (e₁ : ι₁ → Fin n ↪ Fin m) (idx₁ : ι₁ → BasisIdx n) (r₁₁ r₁₂ : ι₁ → Fin m)
    (hr₁_ne : ∀ v ∈ s₁, r₁₁ v ≠ r₁₂ v)
    (hr₁_n1 : ∀ v ∈ s₁, r₁₁ v ∉ Set.range (e₁ v))
    (hr₁_n2 : ∀ v ∈ s₁, r₁₂ v ∉ Set.range (e₁ v))
    (e₂ : ι₂ → Fin n ↪ Fin m) (idx₂ : ι₂ → BasisIdx n) (r₂₁ r₂₂ : ι₂ → Fin m)
    (hr₂_ne : ∀ v ∈ s₂, r₂₁ v ≠ r₂₂ v)
    (hr₂_n1 : ∀ v ∈ s₂, r₂₁ v ∉ Set.range (e₂ v))
    (hr₂_n2 : ∀ v ∈ s₂, r₂₂ v ∉ Set.range (e₂ v))
    (p₀ : List (Fin m × Fin m))
    (B : ∀ N : ℕ, (Fin m → Config N S) → ℝ)
    (C : ℝ) (hC : ∀ N : ℕ, 1 ≤ N → ∀ σ, |B N σ| ≤ C) :
    isOrderNO ((p₀.length + s₁.card + s₂.card : ℕ) + 1 : ℝ) (fun N ↦
      if hN : 1 ≤ N then
        nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
          B N σ *
            (∏ v : Fin p₀.length,
              (overlap (p₀.get v).1 (p₀.get v).2 σ -
                targetOverlap S β D h (p₀.get v).1 (p₀.get v).2)) *
            (∏ v ∈ s₁, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
              (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
            (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
              (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ)) -
        nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
          B N σ *
            (∏ v : Fin p₀.length,
              (overlap (p₀.get v).1 (p₀.get v).2 σ -
                targetOverlap S β D h (p₀.get v).1 (p₀.get v).2)) *
            (∏ v ∈ s₁, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
              (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
            (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
              (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ))
      else 0) := by
  classical
  have hgen : ∀ (t₁ t₂ : Finset ι₁),
      t₁ ⊆ s₁ → t₂ ⊆ s₁ → Disjoint t₁ t₂ →
      isOrderNO ((p₀.length + t₁.card + t₂.card + s₂.card : ℕ) + 1 : ℝ) (fun N ↦
        if hN : 1 ≤ N then
          nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
            B N σ *
              (∏ v : Fin p₀.length,
                (overlap (p₀.get v).1 (p₀.get v).2 σ -
                  targetOverlap S β D h (p₀.get v).1 (p₀.get v).2)) *
              (∏ v ∈ t₁ ∪ t₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
                (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
              (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
                (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ)) -
          nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
            B N σ *
              (∏ v : Fin p₀.length,
                (overlap (p₀.get v).1 (p₀.get v).2 σ -
                  targetOverlap S β D h (p₀.get v).1 (p₀.get v).2)) *
              (∏ v ∈ t₁, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
                (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
              (∏ v ∈ t₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
                (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
              (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
                (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ))
        else 0) := by
    intro t₁
    induction t₁ using Finset.induction_on with
    | empty =>
      intro t₂ _ _ _
      exact (isOrderNO_congr fun N hN ↦ by simp [hN]).mpr
        (isOrderNO_zero ((p₀.length + 0 + t₂.card + s₂.card : ℕ) + 1 : ℝ))
    | @insert v₀ t₁ hv₀ ih =>
      intro t₂ ht₁ ht₂ hdisj
      have hv₀_s₁ : v₀ ∈ s₁ := ht₁ (Finset.mem_insert_self v₀ t₁)
      have hv₀_t₂ : v₀ ∉ t₂ := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self v₀ t₁)
      have hdisj' : Disjoint t₁ (insert v₀ t₂) :=
        Finset.disjoint_insert_right.mpr ⟨hv₀, (Finset.disjoint_insert_left.mp hdisj).2⟩
      have ht₁' : t₁ ⊆ s₁ := Finset.Subset.trans (Finset.subset_insert v₀ t₁) ht₁
      have ht₂' : insert v₀ t₂ ⊆ s₁ := Finset.insert_subset_iff.mpr ⟨hv₀_s₁, ht₂⟩
      have hih := ih (insert v₀ t₂) ht₁' ht₂' hdisj'
      let p := fixedPointP S β D h
      let q := fixedPointQ S β D h
      let B' : ∀ N : ℕ, (Fin m → Config N S) → ℝ := fun N σ ↦
        if hN : 1 ≤ N then
          B N σ * (basisLastSpinFactor hN p q (e₁ v₀) (idx₁ v₀) (r₁₁ v₀) (r₁₂ v₀) σ +
            basisTargetConst p q (idx₁ v₀))
        else 0
      let C' : ℝ := max C 0 * ((4 * (S : ℝ) ^ 2 + |p| + |q|) + (|p| + |q|))
      have hC' : ∀ N : ℕ, 1 ≤ N → ∀ σ, |B' N σ| ≤ C' := fun N hN σ ↦ by
        simp only [B', hN, ↓reduceDIte, abs_mul]
        have hc1 : |basisLastSpinFactor hN p q (e₁ v₀) (idx₁ v₀) (r₁₁ v₀) (r₁₂ v₀) σ +
              basisTargetConst p q (idx₁ v₀)| ≤
            (4 * (S : ℝ) ^ 2 + |p| + |q|) + (|p| + |q|) := by
          have hbc : |basisTargetConst p q (idx₁ v₀)| ≤ |p| + |q| := by
            cases idx₁ v₀ <;> simp <;> linarith [abs_nonneg p, abs_nonneg q]
          exact (abs_add_le _ _).trans (add_le_add
            (abs_basisLastSpinFactor_le hN p q (e₁ v₀) (idx₁ v₀) (r₁₁ v₀) (r₁₂ v₀) σ) hbc)
        exact mul_le_mul ((hC N hN σ).trans (le_max_left _ _)) hc1 (abs_nonneg _)
          (le_max_right _ _)
      let s₂' : Finset (Sum ι₁ ι₂) := t₂.image Sum.inl ∪ s₂.image Sum.inr
      let e₂' : Sum ι₁ ι₂ → Fin n ↪ Fin m := Sum.elim e₁ e₂
      let idx₂' : Sum ι₁ ι₂ → BasisIdx n := Sum.elim idx₁ idx₂
      let r₂₁' : Sum ι₁ ι₂ → Fin m := Sum.elim r₁₁ r₂₁
      let r₂₂' : Sum ι₁ ι₂ → Fin m := Sum.elim r₁₂ r₂₂
      have hs₂'_ne : ∀ v ∈ s₂', r₂₁' v ≠ r₂₂' v := fun v hv ↦ by
        rcases Finset.mem_union.mp hv with hv | hv
        · rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
          exact hr₁_ne w (ht₂ hw)
        · rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
          exact hr₂_ne w hw
      have hs₂'_n1 : ∀ v ∈ s₂', r₂₁' v ∉ Set.range (e₂' v) := fun v hv ↦ by
        rcases Finset.mem_union.mp hv with hv | hv
        · rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
          exact hr₁_n1 w (ht₂ hw)
        · rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
          exact hr₂_n1 w hw
      have hs₂'_n2 : ∀ v ∈ s₂', r₂₂' v ∉ Set.range (e₂' v) := fun v hv ↦ by
        rcases Finset.mem_union.mp hv with hv | hv
        · rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
          exact hr₁_n2 w (ht₂ hw)
        · rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
          exact hr₂_n2 w hw
      have hcard_s₂' : s₂'.card = t₂.card + s₂.card := by
        rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective]
        refine Finset.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
        rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hz2 with ⟨_, _, hcon⟩
        cases hcon
      have hlast := isOrderNO_nu_abs_overlap_basis_mixed (S := S) (n := n) (m := m) D h hβ0 hβ
        t₁ s₂' e₁ idx₁ r₁₁ r₁₂ (fun v hv ↦ hr₁_ne v (ht₁' hv)) (fun v hv ↦ hr₁_n1 v (ht₁' hv))
        (fun v hv ↦ hr₁_n2 v (ht₁' hv)) e₂' idx₂' r₂₁' r₂₂' hs₂'_ne hs₂'_n1 hs₂'_n2
        [] p₀ B' C' hC'
      have hdiv := isOrderNO_div_nat hlast
      let k : ℝ := ((p₀.length + (insert v₀ t₁).card + t₂.card + s₂.card : ℕ) : ℝ) + 1
      have hih' : isOrderNO k _ := isOrderNO_mono (by
        simp only [k, Finset.card_insert_of_notMem hv₀, Finset.card_insert_of_notMem hv₀_t₂,
          Nat.cast_add, Nat.cast_one]
        linarith) hih
      have hdiv' : isOrderNO k _ := isOrderNO_mono (by
        simp only [k, List.length_nil, zero_add, hcard_s₂', Finset.card_insert_of_notMem hv₀,
          Nat.cast_add, Nat.cast_one]
        linarith) hdiv
      have hsum := isOrderNO_add hih' hdiv'
      refine (isOrderNO_congr fun N hN ↦ ?_).mp hsum
      simp only [hN, ↓reduceDIte]
      have hprod_s₂' : ∀ σ : Fin m → Config N S,
          (∏ v ∈ s₂', basisOverlapFactor p q (e₂' v) (idx₂' v) (r₂₁' v) (r₂₂' v) σ) =
            (∏ v ∈ t₂, basisOverlapFactor p q (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
              (∏ v ∈ s₂, basisOverlapFactor p q (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ) := fun σ ↦ by
        rw [Finset.prod_union, Finset.prod_image, Finset.prod_image]
        · rfl
        · intro _ _ _ _ h1; exact Sum.inr_injective h1
        · intro _ _ _ _ h1; exact Sum.inl_injective h1
        · refine Finset.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
          rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hz2 with ⟨_, _, hcon⟩
          cases hcon
      have hdiff :
          nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
            B N σ *
              (∏ v : Fin p₀.length,
                (overlap (p₀.get v).1 (p₀.get v).2 σ -
                  targetOverlap S β D h (p₀.get v).1 (p₀.get v).2)) *
              (∏ v ∈ t₁, basisOverlapFactorMinus hN p q (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
              (∏ v ∈ insert v₀ t₂, basisOverlapFactor p q (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
              (∏ v ∈ s₂, basisOverlapFactor p q (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ)) -
          nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
            B N σ *
              (∏ v : Fin p₀.length,
                (overlap (p₀.get v).1 (p₀.get v).2 σ -
                  targetOverlap S β D h (p₀.get v).1 (p₀.get v).2)) *
              (∏ v ∈ insert v₀ t₁,
                basisOverlapFactorMinus hN p q (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
              (∏ v ∈ t₂, basisOverlapFactor p q (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
              (∏ v ∈ s₂, basisOverlapFactor p q (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ)) =
          nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
            B' N σ * (∏ v : Fin ([] : List (Fin m × Fin m)).length,
                (overlapMinus hN (([]:List _).get v).1 (([]:List _).get v).2 σ -
                  targetOverlap S β D h (([]:List _).get v).1 (([]:List _).get v).2)) *
              (∏ v : Fin p₀.length,
                (overlap (p₀.get v).1 (p₀.get v).2 σ -
                  targetOverlap S β D h (p₀.get v).1 (p₀.get v).2)) *
              (∏ v ∈ t₁, basisOverlapFactorMinus hN p q (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
              (∏ v ∈ s₂', basisOverlapFactor p q (e₂' v) (idx₂' v) (r₂₁' v) (r₂₂' v) σ)) /
            (N : ℝ) := by
        rw [← nu_div_const, ← nu_sub]
        refine congrArg (nu β D h) (funext fun σ ↦ ?_)
        rw [Finset.prod_insert hv₀, Finset.prod_insert hv₀_t₂, hprod_s₂' σ]
        simp only [List.length_nil, Fin.prod_univ_zero, mul_one]
        have hsub_u := basisOverlapFactor_sub_minus hN p q (e₁ v₀) (idx₁ v₀) (r₁₁ v₀) (r₁₂ v₀) σ
        simp only [B', hN, ↓reduceDIte]
        calc
          _ = B N σ * (∏ v : Fin p₀.length,
                (overlap (p₀.get v).1 (p₀.get v).2 σ -
                  targetOverlap S β D h (p₀.get v).1 (p₀.get v).2)) *
              (basisOverlapFactor p q (e₁ v₀) (idx₁ v₀) (r₁₁ v₀) (r₁₂ v₀) σ -
                basisOverlapFactorMinus hN p q (e₁ v₀) (idx₁ v₀) (r₁₁ v₀) (r₁₂ v₀) σ) *
              (∏ v ∈ t₁, basisOverlapFactorMinus hN p q (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
              (∏ v ∈ t₂, basisOverlapFactor p q (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
              (∏ v ∈ s₂, basisOverlapFactor p q (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ) := by ring
          _ = _ := by rw [hsub_u]; ring
      rw [Finset.insert_union, ← Finset.union_insert]
      linarith [hdiff]
  have hspec := hgen s₁ ∅ (Finset.Subset.refl s₁) (Finset.empty_subset s₁)
    (Finset.disjoint_empty_right s₁)
  have hspec' : isOrderNO ((p₀.length + s₁.card + s₂.card : ℕ) + 1 : ℝ) _ :=
    isOrderNO_mono (by simp only [Finset.card_empty, add_zero, le_refl]) hspec
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hspec'
  simp only [hN, ↓reduceDIte, Finset.union_empty, Finset.prod_empty, mul_one]

/-- General last-spin replacement (`\label{lemma:last spin}`): replacing truncated overlaps
$R^- - Q$ and truncated basis factors $U^-_v$ by full overlaps $R - Q$ and full basis factors
$U_v$ under $\nu$ changes the expectation by $O_N(H + 1)$. -/
theorem lem_last_spin_overlap_basis_mixed {S n m : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    {ι₁ ι₂ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (e₁ : ι₁ → Fin n ↪ Fin m) (idx₁ : ι₁ → BasisIdx n) (r₁₁ r₁₂ : ι₁ → Fin m)
    (hr₁_ne : ∀ v ∈ s₁, r₁₁ v ≠ r₁₂ v)
    (hr₁_n1 : ∀ v ∈ s₁, r₁₁ v ∉ Set.range (e₁ v))
    (hr₁_n2 : ∀ v ∈ s₁, r₁₂ v ∉ Set.range (e₁ v))
    (e₂ : ι₂ → Fin n ↪ Fin m) (idx₂ : ι₂ → BasisIdx n) (r₂₁ r₂₂ : ι₂ → Fin m)
    (hr₂_ne : ∀ v ∈ s₂, r₂₁ v ≠ r₂₂ v)
    (hr₂_n1 : ∀ v ∈ s₂, r₂₁ v ∉ Set.range (e₂ v))
    (hr₂_n2 : ∀ v ∈ s₂, r₂₂ v ∉ Set.range (e₂ v))
    (mp₀ p₀ : List (Fin m × Fin m))
    (B : ∀ N : ℕ, (Fin m → Config N S) → ℝ)
    (C : ℝ) (hC : ∀ N : ℕ, 1 ≤ N → ∀ σ, |B N σ| ≤ C) :
    isOrderNO ((mp₀.length + p₀.length + s₁.card + s₂.card : ℕ) + 1 : ℝ) (fun N ↦
      if hN : 1 ≤ N then
        nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
          B N σ *
            (∏ v : Fin mp₀.length,
              (overlap (mp₀.get v).1 (mp₀.get v).2 σ -
                targetOverlap S β D h (mp₀.get v).1 (mp₀.get v).2)) *
            (∏ v : Fin p₀.length,
              (overlap (p₀.get v).1 (p₀.get v).2 σ -
                targetOverlap S β D h (p₀.get v).1 (p₀.get v).2)) *
            (∏ v ∈ s₁, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
              (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
            (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
              (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ)) -
        nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
          B N σ *
            (∏ v : Fin mp₀.length,
              (overlapMinus hN (mp₀.get v).1 (mp₀.get v).2 σ -
                targetOverlap S β D h (mp₀.get v).1 (mp₀.get v).2)) *
            (∏ v : Fin p₀.length,
              (overlap (p₀.get v).1 (p₀.get v).2 σ -
                targetOverlap S β D h (p₀.get v).1 (p₀.get v).2)) *
            (∏ v ∈ s₁, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
              (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
            (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
              (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ))
      else 0) := by
  classical
  have h1 := lem_last_spin_basis_part (S := S) (n := n) (m := m) D h hβ0 hβ s₁ s₂
    e₁ idx₁ r₁₁ r₁₂ hr₁_ne hr₁_n1 hr₁_n2 e₂ idx₂ r₂₁ r₂₂ hr₂_ne hr₂_n1 hr₂_n2
    (mp₀ ++ p₀) B C hC
  have h2 := lem_last_spin_overlap_part (S := S) (n := n) (m := m) D h hβ0 hβ s₁ s₂
    e₁ idx₁ r₁₁ r₁₂ hr₁_ne hr₁_n1 hr₁_n2 e₂ idx₂ r₂₁ r₂₂ hr₂_ne hr₂_n1 hr₂_n2
    mp₀ p₀ B C hC
  have h1' : isOrderNO ((mp₀.length + p₀.length + s₁.card + s₂.card : ℕ) + 1 : ℝ) _ :=
    isOrderNO_mono (by simp only [List.length_append, Nat.cast_add]; linarith) h1
  have hsum := isOrderNO_add h1' h2
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hsum
  simp only [hN, ↓reduceDIte]
  have ha : ∀ σ : Fin m → Config N S, (∏ v : Fin (mp₀ ++ p₀).length,
      (overlap ((mp₀ ++ p₀).get v).1 ((mp₀ ++ p₀).get v).2 σ -
        targetOverlap S β D h ((mp₀ ++ p₀).get v).1 ((mp₀ ++ p₀).get v).2)) =
      (∏ v : Fin mp₀.length,
        (overlap (mp₀.get v).1 (mp₀.get v).2 σ -
          targetOverlap S β D h (mp₀.get v).1 (mp₀.get v).2)) *
      (∏ v : Fin p₀.length,
        (overlap (p₀.get v).1 (p₀.get v).2 σ -
          targetOverlap S β D h (p₀.get v).1 (p₀.get v).2)) := fun σ ↦ by
    let g : Fin (mp₀ ++ p₀).length → ℝ := fun v ↦
      overlap ((mp₀ ++ p₀).get v).1 ((mp₀ ++ p₀).get v).2 σ -
        targetOverlap S β D h ((mp₀ ++ p₀).get v).1 ((mp₀ ++ p₀).get v).2
    have h' : (∏ v : Fin (mp₀ ++ p₀).length, g v) =
        ∏ v : Fin (mp₀.length + p₀.length), g ((finCongr List.length_append).symm v) :=
      Fintype.prod_equiv (finCongr List.length_append) g
        (fun v ↦ g ((finCongr List.length_append).symm v)) fun i ↦ by simp
    change (∏ v : Fin (mp₀ ++ p₀).length, g v) = _
    rw [h', Fin.prod_univ_add]
    congr 1 <;> refine Finset.prod_congr rfl fun v _ ↦ ?_
    · simp [g, List.get_eq_getElem, List.getElem_append_left v.isLt]
    · simp [g, List.get_eq_getElem, List.getElem_append_right]
  have hnu1 :
      nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
        B N σ *
          (∏ v : Fin (mp₀ ++ p₀).length,
            (overlap ((mp₀ ++ p₀).get v).1 ((mp₀ ++ p₀).get v).2 σ -
              targetOverlap S β D h ((mp₀ ++ p₀).get v).1 ((mp₀ ++ p₀).get v).2)) *
          (∏ v ∈ s₁, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
            (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
          (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
            (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ)) =
      nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
        B N σ *
          (∏ v : Fin mp₀.length,
            (overlap (mp₀.get v).1 (mp₀.get v).2 σ -
              targetOverlap S β D h (mp₀.get v).1 (mp₀.get v).2)) *
          (∏ v : Fin p₀.length,
            (overlap (p₀.get v).1 (p₀.get v).2 σ -
              targetOverlap S β D h (p₀.get v).1 (p₀.get v).2)) *
          (∏ v ∈ s₁, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
            (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
          (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
            (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ)) :=
    congrArg (nu β D h) (funext fun σ ↦ by rw [ha σ]; ring)
  have hnu2 :
      nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
        B N σ *
          (∏ v : Fin (mp₀ ++ p₀).length,
            (overlap ((mp₀ ++ p₀).get v).1 ((mp₀ ++ p₀).get v).2 σ -
              targetOverlap S β D h ((mp₀ ++ p₀).get v).1 ((mp₀ ++ p₀).get v).2)) *
          (∏ v ∈ s₁, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
            (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
          (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
            (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ)) =
      nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
        B N σ *
          (∏ v : Fin mp₀.length,
            (overlap (mp₀.get v).1 (mp₀.get v).2 σ -
              targetOverlap S β D h (mp₀.get v).1 (mp₀.get v).2)) *
          (∏ v : Fin p₀.length,
            (overlap (p₀.get v).1 (p₀.get v).2 σ -
              targetOverlap S β D h (p₀.get v).1 (p₀.get v).2)) *
          (∏ v ∈ s₁, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
            (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
          (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
            (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ)) :=
    congrArg (nu β D h) (funext fun σ ↦ by rw [ha σ]; ring)
  rw [hnu1, hnu2]
  ring

/-- General decoupled last-spin corollary (`\label{cor: last spin}`): comparing $\nu_0$ on
truncated overlaps/basis factors against $\nu$ on full overlaps/basis factors yields an
$O_N(H + 1)$ error. -/
theorem cor_last_spin_overlap_basis_mixed {S n m : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    {ι₁ ι₂ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (e₁ : ι₁ → Fin n ↪ Fin m) (idx₁ : ι₁ → BasisIdx n) (r₁₁ r₁₂ : ι₁ → Fin m)
    (hr₁_ne : ∀ v ∈ s₁, r₁₁ v ≠ r₁₂ v)
    (hr₁_n1 : ∀ v ∈ s₁, r₁₁ v ∉ Set.range (e₁ v))
    (hr₁_n2 : ∀ v ∈ s₁, r₁₂ v ∉ Set.range (e₁ v))
    (e₂ : ι₂ → Fin n ↪ Fin m) (idx₂ : ι₂ → BasisIdx n) (r₂₁ r₂₂ : ι₂ → Fin m)
    (hr₂_ne : ∀ v ∈ s₂, r₂₁ v ≠ r₂₂ v)
    (hr₂_n1 : ∀ v ∈ s₂, r₂₁ v ∉ Set.range (e₂ v))
    (hr₂_n2 : ∀ v ∈ s₂, r₂₂ v ∉ Set.range (e₂ v))
    (mp₀ p₀ : List (Fin m × Fin m))
    (B : ∀ N : ℕ, (Fin m → Config N S) → ℝ)
    (C : ℝ) (hC : ∀ N : ℕ, 1 ≤ N → ∀ σ, |B N σ| ≤ C) :
    isOrderNO ((mp₀.length + p₀.length + s₁.card + s₂.card : ℕ) + 1 : ℝ) (fun N ↦
      if hN : 1 ≤ N then
        nu0 (N := N) (S := S) hN β D h (fun σ : Fin m → Config N S ↦
          B N σ *
            (∏ v : Fin mp₀.length,
              (overlapMinus hN (mp₀.get v).1 (mp₀.get v).2 σ -
                targetOverlap S β D h (mp₀.get v).1 (mp₀.get v).2)) *
            (∏ v : Fin p₀.length,
              (overlap (p₀.get v).1 (p₀.get v).2 σ -
                targetOverlap S β D h (p₀.get v).1 (p₀.get v).2)) *
            (∏ v ∈ s₁, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
              (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
            (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
              (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ)) -
        nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
          B N σ *
            (∏ v : Fin mp₀.length,
              (overlap (mp₀.get v).1 (mp₀.get v).2 σ -
                targetOverlap S β D h (mp₀.get v).1 (mp₀.get v).2)) *
            (∏ v : Fin p₀.length,
              (overlap (p₀.get v).1 (p₀.get v).2 σ -
                targetOverlap S β D h (p₀.get v).1 (p₀.get v).2)) *
            (∏ v ∈ s₁, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
              (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
            (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
              (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ))
      else 0) := by
  have happrox := prop_approx_first_overlap_basis_mixed_bdd (S := S) (n := n) (m := m) D h hβ0 hβ
    s₁ s₂ e₁ idx₁ r₁₁ r₁₂ hr₁_ne hr₁_n1 hr₁_n2 e₂ idx₂ r₂₁ r₂₂ hr₂_ne hr₂_n1 hr₂_n2
    mp₀ p₀ B C hC
  have hlast := lem_last_spin_overlap_basis_mixed (S := S) (n := n) (m := m) D h hβ0 hβ
    s₁ s₂ e₁ idx₁ r₁₁ r₁₂ hr₁_ne hr₁_n1 hr₁_n2 e₂ idx₂ r₂₁ r₂₂ hr₂_ne hr₂_n1 hr₂_n2
    mp₀ p₀ B C hC
  refine (isOrderNO_congr fun N hN ↦ ?_).mp (isOrderNO_sub happrox hlast)
  simp only [hN, ↓reduceDIte]
  ring

/-- General last-spin replacement for a bounded factor times a mixed basis product (`U^-_v` vs
`U_v`). -/
theorem lem_last_spin_general {S n m : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    {ι₁ ι₂ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (e₁ : ι₁ → Fin n ↪ Fin m) (idx₁ : ι₁ → BasisIdx n) (r₁₁ r₁₂ : ι₁ → Fin m)
    (hr₁_ne : ∀ v ∈ s₁, r₁₁ v ≠ r₁₂ v)
    (hr₁_n1 : ∀ v ∈ s₁, r₁₁ v ∉ Set.range (e₁ v))
    (hr₁_n2 : ∀ v ∈ s₁, r₁₂ v ∉ Set.range (e₁ v))
    (e₂ : ι₂ → Fin n ↪ Fin m) (idx₂ : ι₂ → BasisIdx n) (r₂₁ r₂₂ : ι₂ → Fin m)
    (hr₂_ne : ∀ v ∈ s₂, r₂₁ v ≠ r₂₂ v)
    (hr₂_n1 : ∀ v ∈ s₂, r₂₁ v ∉ Set.range (e₂ v))
    (hr₂_n2 : ∀ v ∈ s₂, r₂₂ v ∉ Set.range (e₂ v))
    (B : ∀ N : ℕ, (Fin m → Config N S) → ℝ)
    (C : ℝ) (hC : ∀ N : ℕ, 1 ≤ N → ∀ σ, |B N σ| ≤ C) :
    isOrderNO ((s₁.card + s₂.card : ℕ) + 1 : ℝ) (fun N ↦
      if hN : 1 ≤ N then
        nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
          B N σ *
            (∏ v ∈ s₁, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
              (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
            (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
              (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ)) -
        nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
          B N σ *
            (∏ v ∈ s₁, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
              (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
            (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
              (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ))
      else 0) := by
  have h1 := lem_last_spin_overlap_basis_mixed (S := S) (n := n) (m := m) D h hβ0 hβ
    s₁ s₂ e₁ idx₁ r₁₁ r₁₂ hr₁_ne hr₁_n1 hr₁_n2 e₂ idx₂ r₂₁ r₂₂ hr₂_ne hr₂_n1 hr₂_n2 [] []
    B C hC
  refine (isOrderNO_congr fun N hN ↦ ?_).mp (by simpa using h1)
  simp only [hN, ↓reduceDIte]

/-- Last-spin replacement (`\label{lemma:last spin}`): $|\nu(f) - \nu(f^-)| = O_N(H + 1)$ for a
product $f = \prod_{v \in s} U_v$. -/
theorem lem_last_spin {S n m : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    {ι : Type*} (s : Finset ι)
    (e : ι → Fin n ↪ Fin m) (idx : ι → BasisIdx n) (r₁ r₂ : ι → Fin m)
    (hr_ne : ∀ v ∈ s, r₁ v ≠ r₂ v)
    (hr_n1 : ∀ v ∈ s, r₁ v ∉ Set.range (e v))
    (hr_n2 : ∀ v ∈ s, r₂ v ∉ Set.range (e v)) :
    isOrderNO ((s.card : ℝ) + 1) (fun N ↦
      if hN : 1 ≤ N then
        nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
          ∏ v ∈ s, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
            (e v) (idx v) (r₁ v) (r₂ v) σ) -
        nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
          ∏ v ∈ s, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
            (e v) (idx v) (r₁ v) (r₂ v) σ)
      else 0) := by
  have h1 := lem_last_spin_general (S := S) (n := n) (m := m) D h hβ0 hβ
    s (∅ : Finset ι) e idx r₁ r₂ hr_ne hr_n1 hr_n2 e idx r₁ r₂
    (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx))
    (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx))
    (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx))
    (fun _ _ ↦ 1) 1 (fun _ _ _ ↦ by norm_num)
  refine (isOrderNO_congr fun N hN ↦ ?_).mp (by simpa using h1)
  simp only [hN, ↓reduceDIte]

/-- General decoupled last-spin corollary for a bounded factor times a mixed basis product. -/
theorem cor_last_spin_general {S n m : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    {ι₁ ι₂ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (e₁ : ι₁ → Fin n ↪ Fin m) (idx₁ : ι₁ → BasisIdx n) (r₁₁ r₁₂ : ι₁ → Fin m)
    (hr₁_ne : ∀ v ∈ s₁, r₁₁ v ≠ r₁₂ v)
    (hr₁_n1 : ∀ v ∈ s₁, r₁₁ v ∉ Set.range (e₁ v))
    (hr₁_n2 : ∀ v ∈ s₁, r₁₂ v ∉ Set.range (e₁ v))
    (e₂ : ι₂ → Fin n ↪ Fin m) (idx₂ : ι₂ → BasisIdx n) (r₂₁ r₂₂ : ι₂ → Fin m)
    (hr₂_ne : ∀ v ∈ s₂, r₂₁ v ≠ r₂₂ v)
    (hr₂_n1 : ∀ v ∈ s₂, r₂₁ v ∉ Set.range (e₂ v))
    (hr₂_n2 : ∀ v ∈ s₂, r₂₂ v ∉ Set.range (e₂ v))
    (B : ∀ N : ℕ, (Fin m → Config N S) → ℝ)
    (C : ℝ) (hC : ∀ N : ℕ, 1 ≤ N → ∀ σ, |B N σ| ≤ C) :
    isOrderNO ((s₁.card + s₂.card : ℕ) + 1 : ℝ) (fun N ↦
      if hN : 1 ≤ N then
        nu0 (N := N) (S := S) hN β D h (fun σ : Fin m → Config N S ↦
          B N σ *
            (∏ v ∈ s₁, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
              (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
            (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
              (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ)) -
        nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
          B N σ *
            (∏ v ∈ s₁, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
              (e₁ v) (idx₁ v) (r₁₁ v) (r₁₂ v) σ) *
            (∏ v ∈ s₂, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
              (e₂ v) (idx₂ v) (r₂₁ v) (r₂₂ v) σ))
      else 0) := by
  have h1 := cor_last_spin_overlap_basis_mixed (S := S) (n := n) (m := m) D h hβ0 hβ
    s₁ s₂ e₁ idx₁ r₁₁ r₁₂ hr₁_ne hr₁_n1 hr₁_n2 e₂ idx₂ r₂₁ r₂₂ hr₂_ne hr₂_n1 hr₂_n2 [] []
    B C hC
  refine (isOrderNO_congr fun N hN ↦ ?_).mp (by simpa using h1)
  simp only [hN, ↓reduceDIte]

/-- Decoupled last-spin corollary (`\label{cor: last spin}`): $\nu_0(f^-) = \nu(f) + O_N(H + 1)$
for a product $f = \prod_{v \in s} U_v$. -/
theorem cor_last_spin {S n m : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    {ι : Type*} (s : Finset ι)
    (e : ι → Fin n ↪ Fin m) (idx : ι → BasisIdx n) (r₁ r₂ : ι → Fin m)
    (hr_ne : ∀ v ∈ s, r₁ v ≠ r₂ v)
    (hr_n1 : ∀ v ∈ s, r₁ v ∉ Set.range (e v))
    (hr_n2 : ∀ v ∈ s, r₂ v ∉ Set.range (e v)) :
    isOrderNO ((s.card : ℝ) + 1) (fun N ↦
      if hN : 1 ≤ N then
        nu0 (N := N) (S := S) hN β D h (fun σ : Fin m → Config N S ↦
          ∏ v ∈ s, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
            (e v) (idx v) (r₁ v) (r₂ v) σ) -
        nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
          ∏ v ∈ s, basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
            (e v) (idx v) (r₁ v) (r₂ v) σ)
      else 0) := by
  have h1 := cor_last_spin_general (S := S) (n := n) (m := m) D h hβ0 hβ
    s (∅ : Finset ι) e idx r₁ r₂ hr_ne hr_n1 hr_n2 e idx r₁ r₂
    (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx))
    (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx))
    (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx))
    (fun _ _ ↦ 1) 1 (fun _ _ _ ↦ by norm_num)
  refine (isOrderNO_congr fun N hN ↦ ?_).mp (by simpa using h1)
  simp only [hN, ↓reduceDIte]

/-! ### 3. Derivative Initialization and General Cavity Decomposition -/

/-- General second-order derivative initialization (`\label{eq: deriv init}`): for any bounded
multiplier `B` depending only on the first `N - 1` sites,
$\nu(B \cdot \epsilon(v_0) \prod_{v \in s} U^-_v) =$
$\nu'_0(B \cdot \epsilon(v_0) \prod_{v \in s} U^-_v) + O_N(|s| + 2)$. -/
theorem nu0_lastSpin_decomp_general {S n m : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    {ι : Type*} (s : Finset ι)
    (e : ι → Fin n ↪ Fin m) (idx : ι → BasisIdx n) (r₁ r₂ : ι → Fin m)
    (hr_ne : ∀ v ∈ s, r₁ v ≠ r₂ v)
    (hr_n1 : ∀ v ∈ s, r₁ v ∉ Set.range (e v))
    (hr_n2 : ∀ v ∈ s, r₂ v ∉ Set.range (e v))
    (e₀ : Fin n ↪ Fin m) (idx₀ : BasisIdx n) (r₀₁ r₀₂ : Fin m)
    (hr₀_ne : r₀₁ ≠ r₀₂) (hr₀_n1 : r₀₁ ∉ Set.range e₀) (hr₀_n2 : r₀₂ ∉ Set.range e₀)
    (B : ∀ N : ℕ, (Fin m → Config N S) → ℝ)
    (C : ℝ) (hC : ∀ N : ℕ, 1 ≤ N → ∀ σ, |B N σ| ≤ C)
    (hB_init : ∀ (N : ℕ), 1 ≤ N → ∀ σ τ : Fin m → Config N S,
      (∀ r : Fin m, ∀ i : Fin N, i.1 < N - 1 → σ r i = τ r i) → B N σ = B N τ) :
    isOrderNO ((s.card : ℝ) + 2) (fun N ↦
      if hN : 1 ≤ N then
        let f : (Fin m → Config N S) → ℝ := fun σ ↦
          B N σ *
            basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
              e₀ idx₀ r₀₁ r₀₂ σ *
            (∏ v ∈ s, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
              (e v) (idx v) (r₁ v) (r₂ v) σ)
        nu (N := N) (S := S) β D h f - nu0Deriv hN β D h f
      else 0) := by
  let p := fixedPointP S β D h
  let q := fixedPointQ S β D h
  let B' : ∀ N : ℕ, (Fin m → Config N S) → ℝ := fun N σ ↦
    if hN : 1 ≤ N then B N σ * basisLastSpinFactor hN p q e₀ idx₀ r₀₁ r₀₂ σ else 0
  let C' : ℝ := max C 0 * (4 * (S : ℝ) ^ 2 + |p| + |q|)
  have hC' : ∀ N : ℕ, 1 ≤ N → ∀ σ, |B' N σ| ≤ C' := fun N hN σ ↦ by
    simp only [B', hN, ↓reduceDIte, abs_mul]
    exact mul_le_mul ((hC N hN σ).trans (le_max_left _ _))
      (abs_basisLastSpinFactor_le hN p q e₀ idx₀ r₀₁ r₀₂ σ) (abs_nonneg _) (le_max_right _ _)
  have h2 := prop_approx_second_basis_mixed_bdd (S := S) (n := n) (m := m) D h hβ0 hβ
    s (∅ : Finset ι) e idx r₁ r₂ hr_ne hr_n1 hr_n2 e idx r₁ r₂
    (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx))
    (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx))
    (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx)) B' C' hC'
  refine (isOrderNO_congr fun N hN ↦ ?_).mp (isOrderNO_neg (by simpa using h2))
  simp only [hN, ↓reduceDIte]
  have hnu0_zero : nu0 (N := N) (S := S) hN β D h (fun σ : Fin m → Config N S ↦
      B N σ * basisLastSpinFactor hN p q e₀ idx₀ r₀₁ r₀₂ σ *
        ∏ v ∈ s, basisOverlapFactorMinus hN p q (e v) (idx v) (r₁ v) (r₂ v) σ) = 0 := by
    let G : (Fin m → Config N S) → ℝ := fun σ ↦
      B N σ * ∏ v ∈ s, basisOverlapFactorMinus hN p q (e v) (idx v) (r₁ v) (r₂ v) σ
    have hG : ∀ σ τ : Fin m → Config N S,
        (∀ r : Fin m, ∀ i : Fin N, i.1 < N - 1 → σ r i = τ r i) → G σ = G τ := fun σ τ hinit ↦ by
      dsimp only [G]
      rw [hB_init N hN σ τ hinit,
        prod_basisOverlapFactorMinus_eq_of_eq_init s hN p q e idx r₁ r₂ hinit]
    have hmul : (fun σ : Fin m → Config N S ↦
        B N σ * basisLastSpinFactor hN p q e₀ idx₀ r₀₁ r₀₂ σ *
          ∏ v ∈ s, basisOverlapFactorMinus hN p q (e v) (idx v) (r₁ v) (r₂ v) σ) =
        fun σ ↦ basisLastSpinFactor hN p q e₀ idx₀ r₀₁ r₀₂ σ * G σ := by
      ext σ; dsimp only [G]; ring
    rw [hmul]
    exact nu0_basisLastSpinFactor_mul_eq_zero hN D h hβ0 hβ e₀ idx₀ hr₀_ne hr₀_n1 hr₀_n2 G hG
  have hB'eq : (fun σ : Fin m → Config N S ↦
      B' N σ * ∏ v ∈ s, basisOverlapFactorMinus hN p q (e v) (idx v) (r₁ v) (r₂ v) σ) =
      fun σ ↦ B N σ * basisLastSpinFactor hN p q e₀ idx₀ r₀₁ r₀₂ σ *
        ∏ v ∈ s, basisOverlapFactorMinus hN p q (e v) (idx v) (r₁ v) (r₂ v) σ := by
    ext σ; simp [B', hN]
  rw [hB'eq, hnu0_zero, zero_add]
  ring

/-- Derivative initialization (`\label{eq: deriv init}`):
$\nu(\epsilon(v_0) \prod_{v \neq v_0} U^-_v) =$
$\nu'_0(\epsilon(v_0) \prod_{v \neq v_0} U^-_v) + O_N(|s| + 1)$. -/
theorem nu0_lastSpin_decomp {S n m : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) {v₀ : ι} (hv₀ : v₀ ∈ s)
    (e : ι → Fin n ↪ Fin m) (idx : ι → BasisIdx n) (r₁ r₂ : ι → Fin m)
    (hr_ne : ∀ v ∈ s, r₁ v ≠ r₂ v)
    (hr_n1 : ∀ v ∈ s, r₁ v ∉ Set.range (e v))
    (hr_n2 : ∀ v ∈ s, r₂ v ∉ Set.range (e v)) :
    isOrderNO ((s.card : ℝ) + 1) (fun N ↦
      if hN : 1 ≤ N then
        let f : (Fin m → Config N S) → ℝ := fun σ ↦
          basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
              (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ *
            (∏ v ∈ s.erase v₀, basisOverlapFactorMinus hN (fixedPointP S β D h)
              (fixedPointQ S β D h) (e v) (idx v) (r₁ v) (r₂ v) σ)
        nu (N := N) (S := S) β D h f - nu0Deriv hN β D h f
      else 0) := by
  have hs_pos : 1 ≤ s.card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
  have hs_card : ((s.erase v₀).card : ℝ) + 2 = (s.card : ℝ) + 1 := by
    rw [Finset.card_erase_of_mem hv₀, Nat.cast_sub hs_pos, Nat.cast_one]
    ring
  have h1 := nu0_lastSpin_decomp_general (S := S) (n := n) (m := m) D h hβ0 hβ (s.erase v₀)
    e idx r₁ r₂ (fun v hv ↦ hr_ne v (Finset.mem_of_mem_erase hv))
    (fun v hv ↦ hr_n1 v (Finset.mem_of_mem_erase hv))
    (fun v hv ↦ hr_n2 v (Finset.mem_of_mem_erase hv))
    (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) (hr_ne v₀ hv₀) (hr_n1 v₀ hv₀) (hr_n2 v₀ hv₀)
    (fun _ _ ↦ 1) 1 (fun _ _ _ ↦ by norm_num) (fun _ _ _ _ _ ↦ rfl)
  rw [hs_card] at h1
  refine (isOrderNO_congr fun N hN ↦ ?_).mp h1
  simp only [hN, ↓reduceDIte, one_mul]

private lemma sum_powerset_split {α : Type*} (s : Finset α)
    (g : Finset α → ℝ) :
    (∑ I ∈ s.powerset, g I) = g ∅ + (∑ u ∈ s, g {u}) +
      ∑ I ∈ s.powerset.filter (fun I ↦ 2 ≤ I.card), g I := by
  classical
  have hsp1 := (Finset.sum_filter_add_sum_filter_not s.powerset (fun I ↦ I.card = 0) g).symm
  have hf0 : s.powerset.filter (fun I ↦ I.card = 0) = {∅} := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.card_eq_zero, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ Finset.empty_subset s, h⟩⟩
  have hsp2 := (Finset.sum_filter_add_sum_filter_not
    (s.powerset.filter (fun I ↦ ¬I.card = 0)) (fun I ↦ I.card = 1) g).symm
  have hf1 : (s.powerset.filter (fun I ↦ ¬I.card = 0)).filter (fun I ↦ I.card = 1) =
      s.image singleton := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image, Finset.card_eq_one]
    constructor
    · rintro ⟨⟨hsub, _⟩, ⟨u, rfl⟩⟩
      exact ⟨u, hsub (Finset.mem_singleton_self u), rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨Finset.singleton_subset_iff.mpr hu, by simp⟩, ⟨u, rfl⟩⟩
  have hf2 : (s.powerset.filter (fun I ↦ ¬I.card = 0)).filter (fun I ↦ ¬I.card = 1) =
      s.powerset.filter (fun I ↦ 2 ≤ I.card) := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hsub, h0⟩, h1⟩; exact ⟨hsub, by omega⟩
    · rintro ⟨hsub, h2⟩; exact ⟨⟨hsub, by omega⟩, by omega⟩
  rw [hsp1, hf0, Finset.sum_singleton, hsp2, hf1, hf2,
    Finset.sum_image (fun a _ b _ hab ↦ Finset.singleton_injective hab)]
  ring

/-- General cavity decomposition (`\label{eq: general rewrite2}`):
$\nu(\prod_{v \in s} U_v) = \nu(\epsilon(v_0) \prod_{v \neq v_0} U^-_v)$
$+ \frac{1}{N} \sum_{u \neq v_0} \nu(\epsilon(v_0)\epsilon(u) \prod_{v \neq v_0, u} U^-_v)$
$+ O_N(|s| + 1)$. -/
theorem general_cavity_decomp {S n m : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) {v₀ : ι} (hv₀ : v₀ ∈ s)
    (e : ι → Fin n ↪ Fin m) (idx : ι → BasisIdx n) (r₁ r₂ : ι → Fin m)
    (hr_ne : ∀ v ∈ s, r₁ v ≠ r₂ v)
    (hr_n1 : ∀ v ∈ s, r₁ v ∉ Set.range (e v))
    (hr_n2 : ∀ v ∈ s, r₂ v ∉ Set.range (e v)) :
    isOrderNO ((s.card : ℝ) + 1) (fun N ↦
      if hN : 1 ≤ N then
        let p := fixedPointP S β D h
        let q := fixedPointQ S β D h
        nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
            ∏ v ∈ s, basisOverlapFactor p q (e v) (idx v) (r₁ v) (r₂ v) σ) -
          (nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
              basisLastSpinFactor hN p q (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ *
                (∏ v ∈ s.erase v₀, basisOverlapFactorMinus hN p q (e v) (idx v) (r₁ v) (r₂ v) σ)) +
            (1 / (N : ℝ)) * ∑ u ∈ s.erase v₀, nu (N := N) (S := S) β D h
              (fun σ : Fin m → Config N S ↦
                basisLastSpinFactor hN p q (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ *
                  basisLastSpinFactor hN p q (e u) (idx u) (r₁ u) (r₂ u) σ *
                  (∏ v ∈ (s.erase v₀).erase u,
                    basisOverlapFactorMinus hN p q (e v) (idx v) (r₁ v) (r₂ v) σ)))
      else 0) := by
  let p := fixedPointP S β D h
  let q := fixedPointQ S β D h
  let s' := s.erase v₀
  have hs_pos : 1 ≤ s.card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
  have hconst_err : ∀ u ∈ s', isOrderNO ((s.card : ℝ) + 1) (fun N ↦
      if hN : 1 ≤ N then
        (basisTargetConst p q (idx u) / (N : ℝ)) *
          nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
            basisLastSpinFactor hN p q (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ *
              (∏ v ∈ s'.erase u, basisOverlapFactorMinus hN p q (e v) (idx v) (r₁ v) (r₂ v) σ))
      else 0) := fun u hu ↦ by
    let B : ∀ N : ℕ, (Fin m → Config N S) → ℝ := fun N σ ↦
      if hN : 1 ≤ N then basisLastSpinFactor hN p q (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ else 0
    let C : ℝ := 4 * (S : ℝ) ^ 2 + |p| + |q|
    have hC : ∀ N : ℕ, 1 ≤ N → ∀ σ, |B N σ| ≤ C := fun N hN σ ↦ by
      simp only [B, hN, ↓reduceDIte]
      exact abs_basisLastSpinFactor_le hN p q (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ
    have h1 := prop_approx_first_basis_mixed_bdd (S := S) (n := n) (m := m) D h hβ0 hβ
      (s'.erase u) (∅ : Finset ι) e idx r₁ r₂
      (fun v hv ↦ hr_ne v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)))
      (fun v hv ↦ hr_n1 v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)))
      (fun v hv ↦ hr_n2 v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)))
      e idx r₁ r₂
      (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx))
      (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx))
      (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx))
      B C hC
    have hnu_ord : isOrderNO ((s.card : ℝ) - 1) (fun N ↦
        if hN : 1 ≤ N then
          nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
            basisLastSpinFactor hN p q (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ *
              (∏ v ∈ s'.erase u,
                basisOverlapFactorMinus hN p q (e v) (idx v) (r₁ v) (r₂ v) σ))
        else 0) := by
      have hs2_card : (((s'.erase u).card + (∅ : Finset ι).card : ℕ) : ℝ) + 1 =
          (s.card : ℝ) - 1 := by
        have hsc : s'.card = s.card - 1 := Finset.card_erase_of_mem hv₀
        have hs'_pos' : 1 ≤ s.card - 1 := hsc ▸ Finset.card_pos.mpr ⟨u, hu⟩
        rw [Finset.card_erase_of_mem hu, hsc, Finset.card_empty, add_zero,
          Nat.cast_sub hs'_pos', Nat.cast_sub hs_pos, Nat.cast_one]
        ring
      have h1' : isOrderNO ((s.card : ℝ) - 1) _ :=
        isOrderNO_mono (by linarith [hs2_card]) (isOrderNO_neg h1)
      refine (isOrderNO_congr fun N hN ↦ ?_).mp h1'
      simp only [hN, ↓reduceDIte, Finset.prod_empty, mul_one, B]
      let G : (Fin m → Config N S) → ℝ := fun σ ↦
        ∏ v ∈ s'.erase u, basisOverlapFactorMinus hN p q (e v) (idx v) (r₁ v) (r₂ v) σ
      have hG : ∀ σ τ : Fin m → Config N S,
          (∀ r : Fin m, ∀ i : Fin N, i.1 < N - 1 → σ r i = τ r i) → G σ = G τ :=
        fun σ τ hinit ↦ prod_basisOverlapFactorMinus_eq_of_eq_init (s'.erase u) hN p q e idx r₁ r₂
          hinit
      have h0 : nu0 (N := N) (S := S) hN β D h (fun σ ↦
          basisLastSpinFactor hN p q (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ * G σ) = 0 :=
        nu0_basisLastSpinFactor_mul_eq_zero hN D h hβ0 hβ (e v₀) (idx v₀) (hr_ne v₀ hv₀)
          (hr_n1 v₀ hv₀) (hr_n2 v₀ hv₀) G hG
      change nu0 hN β D h (fun σ ↦ basisLastSpinFactor hN (fixedPointP S β D h)
          (fixedPointQ S β D h) (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ *
        ∏ v ∈ s'.erase u, basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
          (e v) (idx v) (r₁ v) (r₂ v) σ) = 0 at h0
      rw [h0, zero_sub, neg_neg]
    have hdiv := isOrderNO_const_mul (basisTargetConst p q (idx u)) (isOrderNO_div_nat hnu_ord)
    have hdiv' : isOrderNO ((s.card : ℝ) + 1) _ := isOrderNO_mono (by linarith) hdiv
    refine (isOrderNO_congr fun N hN ↦ ?_).mp hdiv'
    simp only [hN, ↓reduceDIte]
    ring
  have hge2_err : ∀ I ∈ s'.powerset.filter (fun I ↦ 2 ≤ I.card),
      isOrderNO ((s.card : ℝ) + 1) (fun N ↦
        if hN : 1 ≤ N then
          nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
            basisLastSpinFactor hN p q (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ *
              (∏ u ∈ I,
                ((basisLastSpinFactor hN p q (e u) (idx u) (r₁ u) (r₂ u) σ +
                  basisTargetConst p q (idx u)) / (N : ℝ))) *
              (∏ v ∈ s' \ I, basisOverlapFactorMinus hN p q (e v) (idx v) (r₁ v) (r₂ v) σ))
        else 0) := fun I hI ↦ by
    obtain ⟨hIp, hI2⟩ := Finset.mem_filter.mp hI
    have hIs : I ⊆ s' := Finset.mem_powerset.mp hIp
    let C₀ : ℝ := 4 * (S : ℝ) ^ 2 + 2 * |p| + 2 * |q|
    have hC₀_nn : 0 ≤ C₀ := by positivity
    let B : ∀ N : ℕ, (Fin m → Config N S) → ℝ := fun N σ ↦
      if hN : 1 ≤ N then
        basisLastSpinFactor hN p q (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ *
          ∏ u ∈ I, (basisLastSpinFactor hN p q (e u) (idx u) (r₁ u) (r₂ u) σ +
            basisTargetConst p q (idx u))
      else 0
    have hC : ∀ N : ℕ, 1 ≤ N → ∀ σ, |B N σ| ≤ C₀ ^ (I.card + 1) := fun N hN σ ↦ by
      simp only [B, hN, ↓reduceDIte, abs_mul, Finset.abs_prod]
      have h0 : |basisLastSpinFactor hN p q (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ| ≤ C₀ := by
        have hb := abs_basisLastSpinFactor_le hN p q (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ
        linarith [abs_nonneg p, abs_nonneg q]
      have hI_le : (∏ u ∈ I, |basisLastSpinFactor hN p q (e u) (idx u) (r₁ u) (r₂ u) σ +
          basisTargetConst p q (idx u)|) ≤ C₀ ^ I.card := by
        calc
          _ ≤ ∏ _u ∈ I, C₀ := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun u _ ↦ by
              have hbc : |basisTargetConst p q (idx u)| ≤ |p| + |q| := by
                cases idx u <;> simp <;> linarith [abs_nonneg p, abs_nonneg q]
              have hb := abs_basisLastSpinFactor_le hN p q (e u) (idx u) (r₁ u) (r₂ u) σ
              exact (abs_add_le _ _).trans (by linarith)
          _ = C₀ ^ I.card := by simp
      rw [pow_succ']
      exact mul_le_mul h0 hI_le (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hC₀_nn
    have hord := isOrderNO_nu_abs_prod_basis_mixed (S := S) (n := n) (m := m) D h hβ0 hβ
      (s' \ I) (∅ : Finset ι) e idx r₁ r₂
      (fun v hv ↦ hr_ne v (Finset.mem_of_mem_erase (Finset.sdiff_subset hv)))
      (fun v hv ↦ hr_n1 v (Finset.mem_of_mem_erase (Finset.sdiff_subset hv)))
      (fun v hv ↦ hr_n2 v (Finset.mem_of_mem_erase (Finset.sdiff_subset hv)))
      e idx r₁ r₂
      (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx))
      (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx))
      (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx))
      B (C₀ ^ (I.card + 1)) hC
    obtain ⟨K, hK, hbd⟩ := hord
    refine ⟨K, hK, fun N hN ↦ ?_⟩
    simp only [hN, ↓reduceDIte]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    have hrewrite :
        nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
            basisLastSpinFactor hN p q (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ *
              (∏ u ∈ I,
                ((basisLastSpinFactor hN p q (e u) (idx u) (r₁ u) (r₂ u) σ +
                  basisTargetConst p q (idx u)) / (N : ℝ))) *
              (∏ v ∈ s' \ I, basisOverlapFactorMinus hN p q (e v) (idx v) (r₁ v) (r₂ v) σ)) =
          (1 / (N : ℝ) ^ I.card) *
            nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
              B N σ *
                (∏ v ∈ s' \ I, basisOverlapFactorMinus hN p q (e v) (idx v) (r₁ v) (r₂ v) σ) *
                (∏ v ∈ (∅ : Finset ι), basisOverlapFactor p q (e v) (idx v) (r₁ v) (r₂ v) σ)) := by
      rw [← nu_const_mul]
      refine congrArg (nu β D h) (funext fun σ ↦ ?_)
      simp only [B, hN, ↓reduceDIte, Finset.prod_empty, mul_one, Finset.prod_div_distrib,
        Finset.prod_const]
      ring
    rw [hrewrite, abs_mul, abs_of_nonneg (by positivity)]
    have hbdN := hbd N hN
    simp only [hN, ↓reduceDIte, Finset.card_empty, add_zero] at hbdN
    have hpow_le : (1 / (N : ℝ) ^ I.card) * (N : ℝ) ^ (-(((s' \ I).card : ℕ) : ℝ) / 2) ≤
        (N : ℝ) ^ (-((s.card : ℝ) + 1) / 2) := by
      rw [one_div, ← Real.rpow_natCast (N : ℝ) I.card, ← Real.rpow_neg hN_pos.le,
        ← Real.rpow_add hN_pos]
      refine Real.rpow_le_rpow_of_exponent_le hN_ge1 ?_
      have hcard_sdiff : (s' \ I).card = s'.card - I.card := Finset.card_sdiff_of_subset hIs
      have hcard_s' : s'.card = s.card - 1 := Finset.card_erase_of_mem hv₀
      have hI_le_s' : I.card ≤ s'.card := Finset.card_le_card hIs
      have hexp : s.card + 1 ≤ (s' \ I).card + 2 * I.card := by omega
      have hexp' : ((s.card : ℝ) + 1) ≤ (((s' \ I).card : ℕ) : ℝ) + 2 * (I.card : ℝ) := by
        exact_mod_cast hexp
      linarith
    calc
      (1 / (N : ℝ) ^ I.card) * |nu β D h _|
        ≤ (1 / (N : ℝ) ^ I.card) * (K * (N : ℝ) ^ (-(((s' \ I).card : ℕ) : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hbdN (by positivity)
      _ = K * ((1 / (N : ℝ) ^ I.card) * (N : ℝ) ^ (-(((s' \ I).card : ℕ) : ℝ) / 2)) := by ring
      _ ≤ K * (N : ℝ) ^ (-((s.card : ℝ) + 1) / 2) := mul_le_mul_of_nonneg_left hpow_le hK
  have hsum_err := isOrderNO_add (isOrderNO_sum s' hconst_err)
    (isOrderNO_sum (s'.powerset.filter (fun I ↦ 2 ≤ I.card)) hge2_err)
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hsum_err
  simp only [hN, ↓reduceDIte]
  have hprod_eq :
      nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
          ∏ v ∈ s, basisOverlapFactor p q (e v) (idx v) (r₁ v) (r₂ v) σ) =
        nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
          basisLastSpinFactor hN p q (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ *
            ∏ v ∈ s', basisOverlapFactor p q (e v) (idx v) (r₁ v) (r₂ v) σ) := by
    have hsplit : (fun σ : Fin m → Config N S ↦
          ∏ v ∈ s, basisOverlapFactor p q (e v) (idx v) (r₁ v) (r₂ v) σ) =
        fun σ ↦ basisOverlapFactor p q (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ *
          ∏ v ∈ s', basisOverlapFactor p q (e v) (idx v) (r₁ v) (r₂ v) σ := by
      ext σ; rw [← Finset.mul_prod_erase s _ hv₀]
    rw [hsplit]
    exact nu_basisOverlapFactor_mul_eq_lastSpinFactor_mul hN β D h p q (e v₀) (idx v₀) (r₁ v₀)
      (r₂ v₀) fun π σ ↦ prod_basisOverlapFactor_sitePerm s' p q e idx r₁ r₂ π σ
  have hexpand :
      (fun σ : Fin m → Config N S ↦
          basisLastSpinFactor hN p q (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ *
            ∏ v ∈ s', basisOverlapFactor p q (e v) (idx v) (r₁ v) (r₂ v) σ) =
        fun σ ↦ ∑ I ∈ s'.powerset,
          basisLastSpinFactor hN p q (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ *
            (∏ u ∈ I,
              ((basisLastSpinFactor hN p q (e u) (idx u) (r₁ u) (r₂ u) σ +
                basisTargetConst p q (idx u)) / (N : ℝ))) *
            (∏ v ∈ s' \ I, basisOverlapFactorMinus hN p q (e v) (idx v) (r₁ v) (r₂ v) σ) := by
    ext σ
    have hadd : (∏ v ∈ s', basisOverlapFactor p q (e v) (idx v) (r₁ v) (r₂ v) σ) =
        ∏ v ∈ s', ((basisLastSpinFactor hN p q (e v) (idx v) (r₁ v) (r₂ v) σ +
            basisTargetConst p q (idx v)) / (N : ℝ) +
          basisOverlapFactorMinus hN p q (e v) (idx v) (r₁ v) (r₂ v) σ) := by
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      linarith [basisOverlapFactor_sub_minus hN p q (e v) (idx v) (r₁ v) (r₂ v) σ]
    rw [hadd, Finset.prod_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    ring
  rw [hprod_eq, hexpand, nu_finset_sum,
    sum_powerset_split s' fun I ↦ nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
      basisLastSpinFactor hN p q (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ *
        (∏ u ∈ I,
          ((basisLastSpinFactor hN p q (e u) (idx u) (r₁ u) (r₂ u) σ +
            basisTargetConst p q (idx u)) / (N : ℝ))) *
        (∏ v ∈ s' \ I, basisOverlapFactorMinus hN p q (e v) (idx v) (r₁ v) (r₂ v) σ))]
  simp only [Finset.prod_empty, mul_one, Finset.sdiff_empty, Finset.prod_singleton,
    Finset.sdiff_singleton_eq_erase]
  have hsingle : (∑ u ∈ s', nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
      basisLastSpinFactor hN p q (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ *
        ((basisLastSpinFactor hN p q (e u) (idx u) (r₁ u) (r₂ u) σ +
          basisTargetConst p q (idx u)) / (N : ℝ)) *
        (∏ v ∈ s'.erase u, basisOverlapFactorMinus hN p q (e v) (idx v) (r₁ v) (r₂ v) σ))) =
      (1 / (N : ℝ)) * (∑ u ∈ s', nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
          basisLastSpinFactor hN p q (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ *
            basisLastSpinFactor hN p q (e u) (idx u) (r₁ u) (r₂ u) σ *
            (∏ v ∈ s'.erase u, basisOverlapFactorMinus hN p q (e v) (idx v) (r₁ v) (r₂ v) σ))) +
        ∑ u ∈ s', (basisTargetConst p q (idx u) / (N : ℝ)) *
          nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
            basisLastSpinFactor hN p q (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ *
              (∏ v ∈ s'.erase u,
                basisOverlapFactorMinus hN p q (e v) (idx v) (r₁ v) (r₂ v) σ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← nu_const_mul, ← nu_const_mul, ← nu_add]
    refine congrArg (nu β D h) (funext fun σ ↦ ?_)
    ring
  rw [hsingle]
  ring

/-- Decoupled general cavity decomposition: combines `general_cavity_decomp` with
`nu0_lastSpin_decomp` and decouples each $\frac{1}{N} \nu(\epsilon(v_0)\epsilon(u) \prod U^-_v)$
term into $\frac{1}{N} \nu_0(\epsilon(v_0)\epsilon(u)) \nu(\prod U_v)$ up to $O_N(|s| + 1)$. -/
theorem general_cavity_decomp_decoupled {S n m : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) {v₀ : ι} (hv₀ : v₀ ∈ s)
    (e : ι → Fin n ↪ Fin m) (idx : ι → BasisIdx n) (r₁ r₂ : ι → Fin m)
    (hr_ne : ∀ v ∈ s, r₁ v ≠ r₂ v)
    (hr_n1 : ∀ v ∈ s, r₁ v ∉ Set.range (e v))
    (hr_n2 : ∀ v ∈ s, r₂ v ∉ Set.range (e v)) :
    isOrderNO ((s.card : ℝ) + 1) (fun N ↦
      if hN : 1 ≤ N then
        let p := fixedPointP S β D h
        let q := fixedPointQ S β D h
        nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
            ∏ v ∈ s, basisOverlapFactor p q (e v) (idx v) (r₁ v) (r₂ v) σ) -
          (nu0Deriv hN β D h (fun σ : Fin m → Config N S ↦
              basisLastSpinFactor hN p q (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ *
                (∏ v ∈ s.erase v₀, basisOverlapFactorMinus hN p q (e v) (idx v) (r₁ v) (r₂ v) σ)) +
            (1 / (N : ℝ)) * ∑ u ∈ s.erase v₀,
              nu0 (N := N) (S := S) hN β D h (fun σ : Fin m → Config N S ↦
                basisLastSpinFactor hN p q (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ *
                  basisLastSpinFactor hN p q (e u) (idx u) (r₁ u) (r₂ u) σ) *
              nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
                ∏ v ∈ (s.erase v₀).erase u,
                  basisOverlapFactor p q (e v) (idx v) (r₁ v) (r₂ v) σ))
      else 0) := by
  let p := fixedPointP S β D h
  let q := fixedPointQ S β D h
  let s' := s.erase v₀
  have hs_pos : 1 ≤ s.card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
  have hdecomp := general_cavity_decomp D h hβ0 hβ s hv₀ e idx r₁ r₂ hr_ne hr_n1 hr_n2
  have hderiv := nu0_lastSpin_decomp D h hβ0 hβ s hv₀ e idx r₁ r₂ hr_ne hr_n1 hr_n2
  have hu_err : ∀ u ∈ s', isOrderNO ((s.card : ℝ) + 1) (fun N ↦
      if hN : 1 ≤ N then
        (1 / (N : ℝ)) *
          (nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
              basisLastSpinFactor hN p q (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ *
                basisLastSpinFactor hN p q (e u) (idx u) (r₁ u) (r₂ u) σ *
                (∏ v ∈ s'.erase u, basisOverlapFactorMinus hN p q (e v) (idx v) (r₁ v) (r₂ v) σ)) -
            nu0 (N := N) (S := S) hN β D h (fun σ : Fin m → Config N S ↦
              basisLastSpinFactor hN p q (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ *
                basisLastSpinFactor hN p q (e u) (idx u) (r₁ u) (r₂ u) σ) *
              nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
                ∏ v ∈ s'.erase u, basisOverlapFactor p q (e v) (idx v) (r₁ v) (r₂ v) σ))
      else 0) := fun u hu ↦ by
    have hs'_card : s'.card = s.card - 1 := Finset.card_erase_of_mem hv₀
    have hs'_pos : 1 ≤ s'.card := Finset.card_pos.mpr ⟨u, hu⟩
    have hs2_card : ((s'.erase u).card : ℝ) + 1 = (s.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hu, Nat.cast_sub hs'_pos, hs'_card,
        Nat.cast_sub hs_pos, Nat.cast_one]
      ring
    let B : ∀ N : ℕ, (Fin m → Config N S) → ℝ := fun N σ ↦
      if hN : 1 ≤ N then
        basisLastSpinFactor hN p q (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ *
          basisLastSpinFactor hN p q (e u) (idx u) (r₁ u) (r₂ u) σ
      else 0
    let C : ℝ := (4 * (S : ℝ) ^ 2 + |p| + |q|) ^ 2
    have hC : ∀ N : ℕ, 1 ≤ N → ∀ σ, |B N σ| ≤ C := fun N hN σ ↦ by
      simp only [B, C, hN, ↓reduceDIte, abs_mul]
      rw [show (4 * (S : ℝ) ^ 2 + |p| + |q|) ^ 2 =
        (4 * (S : ℝ) ^ 2 + |p| + |q|) * (4 * (S : ℝ) ^ 2 + |p| + |q|) by ring]
      exact mul_le_mul (abs_basisLastSpinFactor_le hN p q (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ)
        (abs_basisLastSpinFactor_le hN p q (e u) (idx u) (r₁ u) (r₂ u) σ)
        (abs_nonneg _) (add_nonneg (add_nonneg (by positivity) (abs_nonneg _)) (abs_nonneg _))
    have happrox := prop_approx_first_basis_mixed_bdd (S := S) (n := n) (m := m) D h hβ0 hβ
      (s'.erase u) (∅ : Finset ι) e idx r₁ r₂
      (fun v hv ↦ hr_ne v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)))
      (fun v hv ↦ hr_n1 v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)))
      (fun v hv ↦ hr_n2 v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)))
      e idx r₁ r₂
      (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx))
      (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx))
      (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx))
      B C hC
    have hcor := cor_last_spin D h hβ0 hβ (s'.erase u) e idx r₁ r₂
      (fun v hv ↦ hr_ne v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)))
      (fun v hv ↦ hr_n1 v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)))
      (fun v hv ↦ hr_n2 v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)))
    let coefN : ℕ → ℝ := fun N ↦
      if hN : 1 ≤ N then
        nu0 (N := N) (S := S) hN β D h (fun σ : Fin m → Config N S ↦
          basisLastSpinFactor hN p q (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ *
            basisLastSpinFactor hN p q (e u) (idx u) (r₁ u) (r₂ u) σ)
      else 0
    have hcoef_bdd : ∃ M ≥ 0, ∀ N, 1 ≤ N → |coefN N| ≤ M := by
      refine ⟨C, by positivity, fun N hN ↦ ?_⟩
      simp only [coefN, hN, ↓reduceDIte]
      exact abs_nu0_le_of_bdd hN β D h fun σ ↦ by simpa [B, hN] using hC N hN σ
    have happrox' : isOrderNO ((s.card : ℝ) - 1) (fun N ↦
        if hN : 1 ≤ N then
          let f : (Fin m → Config N S) → ℝ := fun σ ↦ B N σ *
            (∏ v ∈ s'.erase u,
              basisOverlapFactorMinus hN p q (e v) (idx v) (r₁ v) (r₂ v) σ) *
            (∏ v ∈ (∅ : Finset ι), basisOverlapFactor p q (e v) (idx v) (r₁ v) (r₂ v) σ)
          nu0 hN β D h f - nu β D h f
        else 0) :=
      isOrderNO_mono (by simp only [Finset.card_empty, add_zero]; linarith [hs2_card]) happrox
    have hcor' : isOrderNO ((s.card : ℝ) - 1) (fun N ↦
        if hN : 1 ≤ N then
          nu0 (N := N) (S := S) hN β D h (fun σ : Fin m → Config N S ↦
            ∏ v ∈ s'.erase u, basisOverlapFactorMinus hN p q (e v) (idx v) (r₁ v) (r₂ v) σ) -
          nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
            ∏ v ∈ s'.erase u, basisOverlapFactor p q (e v) (idx v) (r₁ v) (r₂ v) σ)
        else 0) := by
      rw [← hs2_card]
      exact hcor
    have hpart2 := isOrderNO_mul_bdd hcor' hcoef_bdd
    have hcomb := isOrderNO_add (isOrderNO_neg happrox') hpart2
    have hdiv := isOrderNO_div_nat hcomb
    have hdiv' : isOrderNO ((s.card : ℝ) + 1) _ :=
      isOrderNO_mono (by linarith) hdiv
    refine (isOrderNO_congr fun N hN ↦ ?_).mp hdiv'
    dsimp only [B, coefN]
    simp only [hN, ↓reduceDIte, Finset.prod_empty, mul_one]
    let F : (Fin m → Spin S) → ℝ := fun τ ↦
      basisLastSpinFun p q (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) τ *
        basisLastSpinFun p q (e u) (idx u) (r₁ u) (r₂ u) τ
    let G : (Fin m → Config N S) → ℝ := fun σ ↦
      ∏ v ∈ s'.erase u, basisOverlapFactorMinus hN p q (e v) (idx v) (r₁ v) (r₂ v) σ
    have hF_eq : ∀ σ : Fin m → Config N S,
        basisLastSpinFactor hN p q (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ *
            basisLastSpinFactor hN p q (e u) (idx u) (r₁ u) (r₂ u) σ =
          F (fun r ↦ σ r (lastSiteIdx hN)) := fun σ ↦ by
      dsimp only [F]
      rw [basisLastSpinFactor_eq_lastSpinFun, basisLastSpinFactor_eq_lastSpinFun]
    have hG_init : ∀ σ τ : Fin m → Config N S,
        (∀ r : Fin m, ∀ i : Fin N, i.1 < N - 1 → σ r i = τ r i) → G σ = G τ :=
      fun σ τ hinit ↦ prod_basisOverlapFactorMinus_eq_of_eq_init (s'.erase u) hN p q e idx r₁ r₂
        hinit
    have hnu0_split :
        nu0 (N := N) (S := S) hN β D h (fun σ : Fin m → Config N S ↦
          basisLastSpinFactor hN p q (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ *
            basisLastSpinFactor hN p q (e u) (idx u) (r₁ u) (r₂ u) σ * G σ) =
          nu0 (N := N) (S := S) hN β D h (fun σ : Fin m → Config N S ↦
            basisLastSpinFactor hN p q (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ *
              basisLastSpinFactor hN p q (e u) (idx u) (r₁ u) (r₂ u) σ) *
          nu0 (N := N) (S := S) hN β D h G := by
      simp_rw [hF_eq]
      rw [nu0_lastSpin_mul_eq hN β D h F G hG_init, nu0_lastSpin_eq hN β D h F]
    dsimp only [G] at hnu0_split
    have hprod_comm :
        (nu0 (N := N) (S := S) hN β D h (fun σ : Fin m → Config N S ↦
            ∏ v ∈ s'.erase u, basisOverlapFactorMinus hN p q (e v) (idx v) (r₁ v) (r₂ v) σ) -
          nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
            ∏ v ∈ s'.erase u, basisOverlapFactor p q (e v) (idx v) (r₁ v) (r₂ v) σ)) *
          nu0 (N := N) (S := S) hN β D h (fun σ : Fin m → Config N S ↦
            basisLastSpinFactor hN p q (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ *
              basisLastSpinFactor hN p q (e u) (idx u) (r₁ u) (r₂ u) σ) =
        nu0 (N := N) (S := S) hN β D h (fun σ : Fin m → Config N S ↦
            basisLastSpinFactor hN p q (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ *
              basisLastSpinFactor hN p q (e u) (idx u) (r₁ u) (r₂ u) σ *
              ∏ v ∈ s'.erase u,
                basisOverlapFactorMinus hN p q (e v) (idx v) (r₁ v) (r₂ v) σ) -
          nu0 (N := N) (S := S) hN β D h (fun σ : Fin m → Config N S ↦
              basisLastSpinFactor hN p q (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ *
                basisLastSpinFactor hN p q (e u) (idx u) (r₁ u) (r₂ u) σ) *
            nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
              ∏ v ∈ s'.erase u, basisOverlapFactor p q (e v) (idx v) (r₁ v) (r₂ v) σ) := by
      rw [hnu0_split]
      ring
    rw [hprod_comm]
    ring
  have htot := isOrderNO_add (isOrderNO_add hdecomp hderiv) (isOrderNO_sum s' hu_err)
  refine (isOrderNO_congr fun N hN ↦ ?_).mp htot
  dsimp only [p, q, s']
  simp only [hN, ↓reduceDIte]
  rw [Finset.mul_sum, Finset.mul_sum]
  have hsum_split :
      (∑ x ∈ s.erase v₀,
        1 / (N : ℝ) *
          (nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
              basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
                (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ *
                basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
                  (e x) (idx x) (r₁ x) (r₂ x) σ *
                ∏ v ∈ (s.erase v₀).erase x,
                  basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
                    (e v) (idx v) (r₁ v) (r₂ v) σ) -
            nu0 (N := N) (S := S) hN β D h (fun σ : Fin m → Config N S ↦
              basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
                (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ *
                basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
                  (e x) (idx x) (r₁ x) (r₂ x) σ) *
              nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
                ∏ v ∈ (s.erase v₀).erase x,
                  basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
                    (e v) (idx v) (r₁ v) (r₂ v) σ))) =
      (∑ x ∈ s.erase v₀,
        1 / (N : ℝ) *
          nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
            basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
              (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ *
              basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
                (e x) (idx x) (r₁ x) (r₂ x) σ *
              ∏ v ∈ (s.erase v₀).erase x,
                basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
                  (e v) (idx v) (r₁ v) (r₂ v) σ)) -
      ∑ x ∈ s.erase v₀,
        1 / (N : ℝ) *
          (nu0 (N := N) (S := S) hN β D h (fun σ : Fin m → Config N S ↦
              basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
                (e v₀) (idx v₀) (r₁ v₀) (r₂ v₀) σ *
                basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
                  (e x) (idx x) (r₁ x) (r₂ x) σ) *
            nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
              ∏ v ∈ (s.erase v₀).erase x,
                basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
                  (e v) (idx v) (r₁ v) (r₂ v) σ)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ mul_sub _ _ _
  rw [hsum_split]
  ring

/-- Fresh-replica `nuDisorderReplica` form of `general_cavity_decomp_decoupled`. -/
theorem general_cavity_decomp_decoupled_fresh {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (factors : List (BasisIdx n)) (s : Finset (Fin factors.length))
    {v₀ : Fin factors.length} (hv₀ : v₀ ∈ s) :
    let e : Fin n ↪ Fin (n + 2 * factors.length) := Fin.castAddEmb (2 * factors.length)
    let r₁ : Fin factors.length → Fin (n + 2 * factors.length) :=
      fun v ↦ ⟨n + 2 * v.1, by omega⟩
    let r₂ : Fin factors.length → Fin (n + 2 * factors.length) :=
      fun v ↦ ⟨n + 2 * v.1 + 1, by omega⟩
    isOrderNO ((s.card : ℝ) + 1) (fun N ↦
      if hN : 1 ≤ N then
        let p := fixedPointP S β D h
        let q := fixedPointQ S β D h
        nuDisorderReplica (N := N) (S := S) β D h
            (fun g (σ : Fin n → Config N S) ↦
              ∏ v ∈ s, basisEvalGen β D h p q (factors.get v) g σ) -
          (nu0Deriv hN β D h (fun σ : Fin (n + 2 * factors.length) → Config N S ↦
              basisLastSpinFactor hN p q e (factors.get v₀) (r₁ v₀) (r₂ v₀) σ *
                (∏ v ∈ s.erase v₀,
                  basisOverlapFactorMinus hN p q e (factors.get v) (r₁ v) (r₂ v) σ)) +
            (1 / (N : ℝ)) * ∑ u ∈ s.erase v₀,
              nu0 (N := N) (S := S) hN β D h (fun σ : Fin (n + 2 * factors.length) → Config N S ↦
                basisLastSpinFactor hN p q e (factors.get v₀) (r₁ v₀) (r₂ v₀) σ *
                  basisLastSpinFactor hN p q e (factors.get u) (r₁ u) (r₂ u) σ) *
              nuDisorderReplica (N := N) (S := S) β D h
                (fun g (σ : Fin n → Config N S) ↦
                  ∏ v ∈ (s.erase v₀).erase u, basisEvalGen β D h p q (factors.get v) g σ))
      else 0) := by
  dsimp only
  let e : Fin n ↪ Fin (n + 2 * factors.length) := Fin.castAddEmb (2 * factors.length)
  let r₁ : Fin factors.length → Fin (n + 2 * factors.length) := fun v ↦ ⟨n + 2 * v.1, by omega⟩
  let r₂ : Fin factors.length → Fin (n + 2 * factors.length) :=
    fun v ↦ ⟨n + 2 * v.1 + 1, by omega⟩
  have hr_ne : ∀ v ∈ s, r₁ v ≠ r₂ v := fun v _ hv ↦ by
    have := congrArg Fin.val hv; dsimp [r₁, r₂] at this; omega
  have hr₁_not : ∀ v ∈ s, r₁ v ∉ Set.range e := fun v _ ⟨k, hk⟩ ↦ by
    have := congrArg Fin.val hk; dsimp [e, r₁] at this; omega
  have hr₂_not : ∀ v ∈ s, r₂ v ∉ Set.range e := fun v _ ⟨k, hk⟩ ↦ by
    have := congrArg Fin.val hk; dsimp [e, r₂] at this; omega
  have h1 := general_cavity_decomp_decoupled (S := S) (n := n) (m := n + 2 * factors.length)
    D h hβ0 hβ s hv₀ (fun _ ↦ e) (fun v ↦ factors.get v) r₁ r₂ hr_ne hr₁_not hr₂_not
  refine (isOrderNO_congr fun N hN ↦ ?_).mp h1
  simp only [hN, ↓reduceDIte]
  dsimp only [e, r₁, r₂]
  rw [nu_prod_basisOverlapFactor_eq_nuDisorderReplica β D h
    (fixedPointP S β D h) (fixedPointQ S β D h) factors s]
  congr 1; congr 1; congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [nu_prod_basisOverlapFactor_eq_nuDisorderReplica β D h
    (fixedPointP S β D h) (fixedPointQ S β D h) factors ((s.erase v₀).erase u)]

end Papers.arxiv_2312_15774
