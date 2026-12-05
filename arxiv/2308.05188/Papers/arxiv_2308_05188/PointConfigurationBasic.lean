/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murray Child, Martin Widmer, "On Mahler's
   inequality and small integral generators of totally complex number fields", arXiv:2308.05188,
   https://arxiv.org/abs/2308.05188, DOI: https://doi.org/10.4064/aa230601-18-9. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite

/-!
# Configuration Mahler Measure and Discriminant Magnitude

This module defines the configuration Mahler measure and discriminant magnitude for finite point
configurations in $\mathbb{R}^k$ (`Fin d → EuclideanSpace ℝ (Fin k)`), corresponding to Section 2
of Murray Child and Martin Widmer, *On Mahler's inequality and small integral generators of totally
complex number fields* (`arXiv:2308.05188`, `main.tex`).

## Main declarations

* `Papers.arxiv_2308_05188.EuclideanConfig.mahlerMeasure`: configuration Mahler measure
  $\mathfrak{M}(\boldsymbol{\alpha}) = \prod_{i=1}^d \max(1, \|\mathbf{a}_i\|)$.
* `Papers.arxiv_2308_05188.EuclideanConfig.discrAbs`: discriminant magnitude
  $|\Delta_{\boldsymbol{\alpha}}| = \prod_{1 \le i < j \le d} \|\mathbf{a}_i - \mathbf{a}_j\|^2$.
* `Papers.arxiv_2308_05188.EuclideanConfig.mahlerMeasure_comp_equiv`,
  `Papers.arxiv_2308_05188.EuclideanConfig.discrAbs_comp_finEquiv`: permutation invariance.
* `Papers.arxiv_2308_05188.EuclideanConfig.discrAbs_cons`,
  `Papers.arxiv_2308_05188.EuclideanConfig.discrAbs_closedBall_le`: inductive decomposition and
  closed-ball upper bound $(2r)^{q(q-1)}$.

## Source correspondence

* `main.tex`, Section 2, lines 501–510 and 555–565:
  * Definition of $\mathfrak{M}(\boldsymbol{\alpha})$:
    `Papers.arxiv_2308_05188.EuclideanConfig.mahlerMeasure`.
  * Definition of $|\Delta_{\boldsymbol{\alpha}}|$:
    `Papers.arxiv_2308_05188.EuclideanConfig.discrAbs`.
  * Closed-ball discriminant bound:
    `Papers.arxiv_2308_05188.EuclideanConfig.discrAbs_closedBall_le`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2308_05188

namespace EuclideanConfig

section Definitions

variable {k d : ℕ}

/-- The Mahler measure $\mathfrak{M}(\boldsymbol{\alpha}) :=
\prod_{i=1}^d \max(1, \|\mathbf{a}_i\|)$
of a $d$-point configuration $\boldsymbol{\alpha} : \mathrm{Fin}\, d \to \mathbb{R}^k$. -/
noncomputable def mahlerMeasure (α : Fin d → EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∏ i : Fin d, max 1 ‖α i‖

/-- Defining formula for `EuclideanConfig.mahlerMeasure`. -/
theorem mahlerMeasure_def (α : Fin d → EuclideanSpace ℝ (Fin k)) :
    mahlerMeasure α = ∏ i : Fin d, max 1 ‖α i‖ := by
  rw [mahlerMeasure]

/-- The configuration Mahler measure is at least `1`. -/
theorem one_le_mahlerMeasure (α : Fin d → EuclideanSpace ℝ (Fin k)) : 1 ≤ mahlerMeasure α :=
  Finset.one_le_prod₀ fun i _ ↦ le_max_left 1 ‖α i‖

/-- The configuration Mahler measure is strictly positive. -/
theorem mahlerMeasure_pos (α : Fin d → EuclideanSpace ℝ (Fin k)) : 0 < mahlerMeasure α :=
  zero_lt_one.trans_le (one_le_mahlerMeasure α)

/-- The configuration Mahler measure is nonnegative. -/
theorem mahlerMeasure_nonneg (α : Fin d → EuclideanSpace ℝ (Fin k)) : 0 ≤ mahlerMeasure α :=
  (mahlerMeasure_pos α).le

/-- Reindexing a point configuration by an equivalence preserves `mahlerMeasure`. -/
@[simp]
theorem mahlerMeasure_comp_equiv {k d₁ d₂ : ℕ} (α : Fin d₂ → EuclideanSpace ℝ (Fin k))
    (e : Fin d₁ ≃ Fin d₂) :
    mahlerMeasure (α ∘ e) = mahlerMeasure α := by
  rw [mahlerMeasure, mahlerMeasure]
  exact Equiv.prod_comp e fun i ↦ max 1 ‖α i‖

/-- The discriminant magnitude
$|\Delta_{\boldsymbol{\alpha}}| := \prod_{i < j} \|\mathbf{a}_i - \mathbf{a}_j\|^2$
of a $d$-point configuration $\boldsymbol{\alpha} : \mathrm{Fin}\, d \to \mathbb{R}^k$. -/
noncomputable def discrAbs (α : Fin d → EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ ^ 2

/-- Defining formula for `EuclideanConfig.discrAbs`. -/
theorem discrAbs_def (α : Fin d → EuclideanSpace ℝ (Fin k)) :
    discrAbs α = ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ ^ 2 := by
  rw [discrAbs]

/-- The discriminant magnitude is nonnegative. -/
theorem discrAbs_nonneg (α : Fin d → EuclideanSpace ℝ (Fin k)) : 0 ≤ discrAbs α :=
  Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _

end Definitions

section StructuralLemmas

private lemma prod_Ioi_eq_prod_succ {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∏ j ∈ Finset.Ioi (0 : Fin (n + 1)), f j = ∏ j : Fin n, f j.succ := by
  have hmap : Finset.Ioi (0 : Fin (n + 1)) = Finset.univ.map (Fin.succEmb n) := by
    ext x
    simp only [Finset.mem_Ioi, Finset.mem_map, Finset.mem_univ, Fin.coe_succEmb, true_and]
    constructor
    · intro hx
      refine ⟨x.pred (Fin.pos_iff_ne_zero.mp hx), Fin.succ_pred _ _⟩
    · rintro ⟨j, rfl⟩
      exact Fin.succ_pos j
  rw [hmap, Finset.prod_map]
  rfl

private lemma prod_Ioi_succ_eq_prod_succ {n : ℕ} (i : Fin n) (f : Fin (n + 1) → ℝ) :
    ∏ j ∈ Finset.Ioi i.succ, f j = ∏ j ∈ Finset.Ioi i, f j.succ := by
  have hmap : Finset.Ioi i.succ = (Finset.Ioi i).map (Fin.succEmb n) := by
    ext x
    simp only [Finset.mem_Ioi, Finset.mem_map, Fin.coe_succEmb]
    constructor
    · intro hx
      have hx0 : x ≠ 0 := Fin.pos_iff_ne_zero.mp (lt_trans (Fin.succ_pos i) hx)
      refine ⟨x.pred hx0, ?_, Fin.succ_pred _ _⟩
      rwa [← Fin.succ_lt_succ_iff, Fin.succ_pred]
    · rintro ⟨j, hj, rfl⟩
      exact Fin.succ_lt_succ_iff.mpr hj
  rw [hmap, Finset.prod_map]
  rfl

/-- Prepending a point `x` to a configuration `α` multiplies `discrAbs α` by
`∏ j, ‖x - α j‖ ^ 2`. -/
theorem discrAbs_cons {k n : ℕ} (x : EuclideanSpace ℝ (Fin k))
    (α : Fin n → EuclideanSpace ℝ (Fin k)) :
    discrAbs (Fin.cons x α) = (∏ j : Fin n, ‖x - α j‖ ^ 2) * discrAbs α := by
  rw [discrAbs, discrAbs, Fin.prod_univ_succ]
  congr 1
  · rw [prod_Ioi_eq_prod_succ]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [prod_Ioi_succ_eq_prod_succ]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp

private lemma discrAbs_sq_eq_prod_erase {k d : ℕ} (α : Fin d → EuclideanSpace ℝ (Fin k)) :
    discrAbs α ^ 2 = ∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, ‖α i - α j‖ ^ 2 := by
  have hsym : ∀ i j : Fin d, ‖α i - α j‖ ^ 2 = ‖α j - α i‖ ^ 2 := fun i j ↦ by
    rw [norm_sub_rev]
  have hsplit : (∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, ‖α i - α j‖ ^ 2) =
      (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ ^ 2) *
        ∏ i : Fin d, ∏ j ∈ Finset.Iio i, ‖α i - α j‖ ^ 2 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hunion : Finset.univ.erase i = Finset.Ioi i ∪ Finset.Iio i := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_Ioi, Finset.mem_Iio]
      simpa [or_comm] using ne_iff_lt_or_gt (a := j) (b := i)
    have hdisj : Disjoint (Finset.Ioi i) (Finset.Iio i) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_Ioi] at hj1
      simp only [Finset.mem_Iio] at hj2
      exact lt_asymm hj1 hj2
    rw [hunion, Finset.prod_union hdisj]
  have hswap : (∏ i : Fin d, ∏ j ∈ Finset.Iio i, ‖α i - α j‖ ^ 2) = discrAbs α := by
    rw [discrAbs]
    calc ∏ i : Fin d, ∏ j ∈ Finset.Iio i, ‖α i - α j‖ ^ 2
        = ∏ i : Fin d, ∏ j : Fin d, (if j < i then ‖α i - α j‖ ^ 2 else 1) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← Finset.prod_filter]
          congr 1
          ext j
          simp
      _ = ∏ j : Fin d, ∏ i : Fin d, (if j < i then ‖α i - α j‖ ^ 2 else 1) :=
          Finset.prod_comm
      _ = ∏ j : Fin d, ∏ i ∈ Finset.Ioi j, ‖α j - α i‖ ^ 2 := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [← Finset.prod_filter]
          have hf : Finset.univ.filter (fun i ↦ j < i) = Finset.Ioi j := by
            ext i; simp
          rw [hf]
          exact Finset.prod_congr rfl fun i _ ↦ hsym i j
  rw [hsplit, ← discrAbs_def, hswap, sq]

/-- Reindexing a point configuration by a permutation preserves `discrAbs`. -/
@[simp]
theorem discrAbs_comp_finEquiv {k d₁ d₂ : ℕ} (α : Fin d₂ → EuclideanSpace ℝ (Fin k))
    (e : Fin d₁ ≃ Fin d₂) :
    discrAbs (α ∘ e) = discrAbs α := by
  have hsq : discrAbs (α ∘ e) ^ 2 = discrAbs α ^ 2 := by
    rw [discrAbs_sq_eq_prod_erase, discrAbs_sq_eq_prod_erase]
    have hcomp1 : (∏ i : Fin d₁, ∏ j ∈ Finset.univ.erase i, ‖α (e i) - α (e j)‖ ^ 2) =
        ∏ i : Fin d₂, ∏ j ∈ Finset.univ.erase (e.symm i), ‖α i - α (e j)‖ ^ 2 := by
      refine (Equiv.prod_comp e.symm fun i ↦
        ∏ j ∈ Finset.univ.erase i, ‖α (e i) - α (e j)‖ ^ 2).symm.trans ?_
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [e.apply_symm_apply]
    dsimp only [Function.comp_apply]
    rw [hcomp1]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hmap : Finset.univ.erase i = (Finset.univ.erase (e.symm i)).map e.toEmbedding := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
        Equiv.toEmbedding_apply]
      constructor
      · intro hji
        refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
        exact fun h ↦ hji (e.symm.injective h)
      · rintro ⟨a, ha, rfl⟩ heq
        exact ha (by simpa using congrArg e.symm heq)
    rw [hmap, Finset.prod_map]
    rfl
  exact (sq_eq_sq₀ (discrAbs_nonneg _) (discrAbs_nonneg _)).mp hsq

/-- Discriminant upper bound for `q` points inside the closed ball of radius `r`:
$|\Delta_w| \le (2r)^{q(q - 1)}$. -/
theorem discrAbs_closedBall_le {k q : ℕ} {r : ℝ}
    (w : Fin q → EuclideanSpace ℝ (Fin k)) (hw : ∀ j, ‖w j‖ ≤ r) :
    discrAbs w ≤ (2 * r) ^ (q * (q - 1)) := by
  induction q with
  | zero => simp [discrAbs]
  | succ q ih =>
    have htail : ∀ j : Fin q, ‖Fin.tail w j‖ ≤ r := fun j ↦ hw j.succ
    have hw_cons : w = Fin.cons (w 0) (Fin.tail w) := (Fin.cons_self_tail w).symm
    rw [hw_cons, discrAbs_cons]
    have hfirst : (∏ j : Fin q, ‖w 0 - Fin.tail w j‖ ^ 2) ≤ ((2 * r) ^ 2) ^ q := by
      calc ∏ j : Fin q, ‖w 0 - Fin.tail w j‖ ^ 2
          ≤ ∏ _j : Fin q, (2 * r) ^ 2 :=
            Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun j _ ↦ by
              have hle : ‖w 0 - Fin.tail w j‖ ≤ 2 * r :=
                (norm_sub_le (w 0) (Fin.tail w j)).trans (by linarith [hw 0, htail j])
              exact pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = ((2 * r) ^ 2) ^ q := by simp
    have hrest : discrAbs (Fin.tail w) ≤ (2 * r) ^ (q * (q - 1)) := ih (Fin.tail w) htail
    have hexp : 2 * q + q * (q - 1) = (q + 1) * ((q + 1) - 1) := by
      cases q with
      | zero => simp
      | succ q' =>
        simp only [Nat.add_sub_cancel]
        ring
    calc (∏ j : Fin q, ‖w 0 - Fin.tail w j‖ ^ 2) * discrAbs (Fin.tail w)
        ≤ ((2 * r) ^ 2) ^ q * (2 * r) ^ (q * (q - 1)) :=
          mul_le_mul hfirst hrest (discrAbs_nonneg _) (by positivity)
      _ = (2 * r) ^ (2 * q + q * (q - 1)) := by rw [← pow_mul, ← pow_add]
      _ = (2 * r) ^ ((q + 1) * ((q + 1) - 1)) := by rw [hexp]

end StructuralLemmas

end EuclideanConfig

end Papers.arxiv_2308_05188
