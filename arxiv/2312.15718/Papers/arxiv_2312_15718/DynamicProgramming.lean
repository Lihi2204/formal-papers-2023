module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqia Wu, Shaohua Pan, Xiaoqi Yang, "An
   Inexact Projected Regularized Newton Method for Fused Zero-norms Regularization Problems",
   arXiv:2312.15718v1, https://arxiv.org/abs/2312.15718. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15718.Defs
public import Papers.arxiv_2312_15718.DynamicProgrammingPieces
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Data.EReal.Operations

/-!
# Dynamic Programming for the Proximal Mapping of Fused Zero-Norms

Formalizes Section 3.3 of Wu–Pan–Yang (`arXiv:2312.15718v1`), developing the
exact dynamic programming decomposition for the proximal mapping of the fused `ℓ₀`-norms
regularizer with a box constraint, Proposition 3.1, Algorithm 1 (`pruning`), and Lemma 3.4 on the
piecewise linear-quadratic piece complexity of `P_s^*` via an elementary `abab`-free
Davenport–Schinzel bound (building on `Papers/arxiv_2312_15718/DynamicProgrammingPieces.lean`).

## Source correspondence

Formalizes compiled Section 3.3 (`\label{sec3.2}`, `main.tex:361-545`):
`\eqref{fusedl0-prox}`–`\eqref{Ps-fun}`, Lemma `\ref{prop-transform}` (Lemma 3.3),
`\eqref{prox-overview}`, Proposition `\ref{prop-Ps}` (Proposition 3.1), Algorithm `\ref{pruning}`
(Algorithm 1), and Lemma `\ref{lemma-pieceofPs}` (Lemma 3.4).

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2312_15718

/-! ### 1. Single-Piece Candidate Minimizer -/

section DPDefinitions

/-- Candidate minimizer lemma: for `i < s ≤ n`, `α ↦ dpP ... s i α` attains its global minimum
on `ℝ` at one of `0`, the segment average `(∑_{j=i}^{s-1} z_j)/(s-i)`, `max_{j ∈ [i..s-1]} l_j`,
or `min_{j ∈ [i..s-1]} u_j`. -/
theorem dp_cand_argmin {n : ℕ} {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    {l u z : EuclideanSpace ℝ (Fin n)} (hlu : ∀ j, l j ≤ u j)
    {s : ℕ} (hs : s ≤ n) {i : ℕ} (hi : i < s) :
    let S := Finset.Ico i s
    let hS : S.Nonempty := Finset.nonempty_Ico.mpr hi
    let avg : ℝ := (∑ j ∈ S, if h : j < n then z ⟨j, h⟩ else 0) / ((s - i : ℕ) : ℝ)
    let Lmax : ℝ := S.sup' hS fun j ↦ if h : j < n then l ⟨j, h⟩ else 0
    let Umin : ℝ := S.inf' hS fun j ↦ if h : j < n then u ⟨j, h⟩ else 0
    ∃ αStar : ℝ,
      (αStar = 0 ∨ αStar = avg ∨ αStar = Lmax ∨ αStar = Umin) ∧
      IsMinOn (dpP lam1 lam2 l u z s hs i (hi.le.trans hs)) Set.univ αStar := by
  intro S hS avg Lmax Umin
  have h_mem_Icc : ∀ α : ℝ,
      (∀ j ∈ S, ∀ hj : j < n, α ∈ Set.Icc (l ⟨j, hj⟩) (u ⟨j, hj⟩)) →
      α ∈ Set.Icc Lmax Umin := fun α hmem ↦
    ⟨Finset.sup'_le hS _ fun j hj ↦ by
      have hjn := Nat.lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hs
      rw [dite_eq_left hjn]; exact (hmem j hj hjn).1,
    Finset.le_inf' hS _ fun j hj ↦ by
      have hjn := Nat.lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hs
      rw [dite_eq_left hjn]; exact (hmem j hj hjn).2⟩
  by_cases hLU : Lmax ≤ Umin
  · let α₁ : ℝ := max Lmax (min Umin avg)
    have hα₁_cand : α₁ = avg ∨ α₁ = Lmax ∨ α₁ = Umin := by
      dsimp [α₁]
      rcases le_total Umin avg with h1 | h1
      · rw [min_eq_left h1, max_eq_right hLU]; exact Or.inr (Or.inr rfl)
      · rw [min_eq_right h1]
        rcases le_total Lmax avg with h2 | h2
        · rw [max_eq_right h2]; exact Or.inl rfl
        · rw [max_eq_left h2]; exact Or.inr (Or.inl rfl)
    have hα₁_mem : ∀ j ∈ S, ∀ hj : j < n, α₁ ∈ Set.Icc (l ⟨j, hj⟩) (u ⟨j, hj⟩) := by
      intro j hj hjn
      have hLj : l ⟨j, hjn⟩ ≤ Lmax := by
        simpa [dite_eq_left hjn] using Finset.le_sup' (fun k ↦ if h : k < n then l ⟨k, h⟩ else 0) hj
      have hUj : Umin ≤ u ⟨j, hjn⟩ := by
        simpa [dite_eq_left hjn] using Finset.inf'_le (fun k ↦ if h : k < n then u ⟨k, h⟩ else 0) hj
      have hIcc : α₁ ∈ Set.Icc Lmax Umin := ⟨le_max_left _ _, max_le hLU (min_le_left _ _)⟩
      exact ⟨hLj.trans hIcc.1, hIcc.2.trans hUj⟩
    have hquad_le : ∀ α ∈ Set.Icc Lmax Umin,
        (∑ j ∈ S, if h : j < n then (α₁ - z ⟨j, h⟩) ^ 2 else 0) ≤
          (∑ j ∈ S, if h : j < n then (α - z ⟨j, h⟩) ^ 2 else 0) := by
      intro α hα
      have hsum_z : ∑ j ∈ S, (if h : j < n then z ⟨j, h⟩ else 0) = ((s - i : ℕ) : ℝ) * avg := by
        have hpos : ((s - i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp [avg]; field_simp [hpos]
      have hsq : ∀ β : ℝ, (∑ j ∈ S, if h : j < n then (β - z ⟨j, h⟩) ^ 2 else 0) =
          ((s - i : ℕ) : ℝ) * (β - avg) ^ 2 +
            ((∑ j ∈ S, if h : j < n then (z ⟨j, h⟩) ^ 2 else 0) -
              ((s - i : ℕ) : ℝ) * avg ^ 2) := fun β ↦ by
        have hcongr : ∀ j ∈ S, (if h : j < n then (β - z ⟨j, h⟩) ^ 2 else 0) =
            β ^ 2 - 2 * β * (if h : j < n then z ⟨j, h⟩ else 0) +
              (if h : j < n then (z ⟨j, h⟩) ^ 2 else 0) := fun j hj ↦ by
          have hjn := Nat.lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hs
          rw [dite_eq_left hjn, dite_eq_left hjn, dite_eq_left hjn]; ring
        rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← Finset.mul_sum, hsum_z]; ring
      rw [hsq α₁, hsq α]
      have hdist : (α₁ - avg) ^ 2 ≤ (α - avg) ^ 2 := by
        dsimp [α₁]
        rcases le_total avg Lmax with h1 | h1
        · rw [min_eq_right (h1.trans hLU), max_eq_left h1]; nlinarith [hα.1]
        · rcases le_total Umin avg with h2 | h2
          · rw [min_eq_left h2, max_eq_right hLU]; nlinarith [hα.2]
          · rw [min_eq_right h2, max_eq_right h1, sub_self, zero_pow two_ne_zero]
            exact sq_nonneg _
      nlinarith [show (0 : ℝ) ≤ ((s - i : ℕ) : ℝ) from Nat.cast_nonneg _]
    have hmin₁ : ∀ α : ℝ, α ≠ 0 →
        dpP lam1 lam2 l u z s hs i (hi.le.trans hs) α₁ ≤
          dpP lam1 lam2 l u z s hs i (hi.le.trans hs) α := fun α hα0 ↦ by
      by_cases hmem : ∀ j ∈ S, ∀ hj : j < n, α ∈ Set.Icc (l ⟨j, hj⟩) (u ⟨j, hj⟩)
      · rw [dpP_eq_of_lt hlam1 hlam2 hlu hs hi α₁ hα₁_mem,
          dpP_eq_of_lt hlam1 hlam2 hlu hs hi α hmem, EReal.coe_le_coe_iff]
        have hq := hquad_le α (h_mem_Icc α hmem)
        have hω : (if α₁ = 0 then (0 : ℝ) else ((s - i : ℕ) : ℝ) * lam2) ≤
            (if α = 0 then (0 : ℝ) else ((s - i : ℕ) : ℝ) * lam2) := by
          rw [ite_eq_right hα0]; split_ifs <;> nlinarith [show (0 : ℝ) ≤ ((s - i : ℕ) : ℝ) from
            Nat.cast_nonneg _]
        linarith
      · push Not at hmem
        rw [dpP_eq_top_of_notMem hlam1 hlam2 hlu hs (hi.le.trans hs) α hmem]
        exact le_top
    by_cases h0 : dpP lam1 lam2 l u z s hs i (hi.le.trans hs) 0 ≤
        dpP lam1 lam2 l u z s hs i (hi.le.trans hs) α₁
    · refine ⟨0, Or.inl rfl, isMinOn_univ_iff.mpr fun α ↦ ?_⟩
      by_cases hα0 : α = 0
      · subst hα0; exact le_rfl
      · exact h0.trans (hmin₁ α hα0)
    · refine ⟨α₁, Or.inr hα₁_cand, isMinOn_univ_iff.mpr fun α ↦ ?_⟩
      by_cases hα0 : α = 0
      · subst hα0; exact (not_le.mp h0).le
      · exact hmin₁ α hα0
  · refine ⟨0, Or.inl rfl, isMinOn_univ_iff.mpr fun α ↦ ?_⟩
    have hnot : ∃ j ∈ S, ∃ hj : j < n, α ∉ Set.Icc (l ⟨j, hj⟩) (u ⟨j, hj⟩) := by
      by_contra hall; push Not at hall
      have hIcc := h_mem_Icc α hall
      exact hLU (hIcc.1.trans hIcc.2)
    rw [dpP_eq_top_of_notMem hlam1 hlam2 hlu hs (hi.le.trans hs) α hnot]
    exact le_top

end DPDefinitions

/-! ### 2. Lemma 3.3: Dynamic Programming Value Transformation -/

section Lemma33

/-- Concatenates a prefix vector `v ∈ ℝ^i` (`i ≤ s`) with the constant value `α` on
coordinates `[i .. s - 1]`. -/
noncomputable def dpConcat {s : ℕ} (i : ℕ) (_hi : i ≤ s) (v : EuclideanSpace ℝ (Fin i))
    (α : ℝ) : EuclideanSpace ℝ (Fin s) :=
  WithLp.toLp 2 (fun j : Fin s ↦ if h : j.1 < i then v ⟨j.1, h⟩ else α)

/-- Definitional unfolding of `dpConcat`. -/
theorem dpConcat_def {s : ℕ} (i : ℕ) (hi : i ≤ s) (v : EuclideanSpace ℝ (Fin i)) (α : ℝ) :
    dpConcat i hi v α =
      WithLp.toLp 2 (fun j : Fin s ↦ if h : j.1 < i then v ⟨j.1, h⟩ else α) := by rfl

/-- Evaluation of `dpConcat` on prefix indices `j < i`. -/
@[simp]
theorem dpConcat_apply_lt {s : ℕ} {i : ℕ} (hi : i ≤ s) (v : EuclideanSpace ℝ (Fin i)) (α : ℝ)
    {j : Fin s} (hj : j.1 < i) :
    dpConcat i hi v α j = v ⟨j.1, hj⟩ := by
  change (if h : j.1 < i then v ⟨j.1, h⟩ else α) = v ⟨j.1, hj⟩
  exact dite_eq_left hj

/-- Evaluation of `dpConcat` on tail indices `i ≤ j`. -/
@[simp]
theorem dpConcat_apply_ge {s : ℕ} {i : ℕ} (hi : i ≤ s) (v : EuclideanSpace ℝ (Fin i)) (α : ℝ)
    {j : Fin s} (hj : i ≤ j.1) :
    dpConcat i hi v α j = α := by
  change (if h : j.1 < i then v ⟨j.1, h⟩ else α) = α
  exact dite_eq_right (Nat.not_lt.mpr hj)

/-- Restricting `dpConcat i hi v α` back to the first `i` coordinates recovers `v`. -/
@[simp]
theorem prefixVec_dpConcat {s : ℕ} {i : ℕ} (hi : i ≤ s) (v : EuclideanSpace ℝ (Fin i))
    (α : ℝ) :
    prefixVec hi (dpConcat i hi v α) = v := by
  ext j; rw [prefixVec_apply, dpConcat_apply_lt hi v α j.2]

private lemma fin_sum_split {M : Type*} [AddCommMonoid M] {s i : ℕ} (hi : i ≤ s) (f : ℕ → M) :
    (∑ j : Fin s, f j.1) = (∑ j : Fin i, f j.1) + ∑ j ∈ Finset.Ico i s, f j := by
  rw [Fin.sum_univ_eq_sum_range f s, Fin.sum_univ_eq_sum_range f i,
    ← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
  exact (Finset.sum_Ico_consecutive f (Nat.zero_le i) hi).symm

private lemma l0Norm_fusedDiffMat_dpConcat_zero {s : ℕ} (v : EuclideanSpace ℝ (Fin 0)) (α : ℝ) :
    EuclideanSpace.l0Norm (matMulLin (fusedDiffMat s) (dpConcat 0 (Nat.zero_le s) v α)) = 0 := by
  rw [EuclideanSpace.l0Norm_eq_zero_iff]; ext r
  rw [matMulLin_fusedDiffMat_apply, dpConcat_apply_ge _ _ _ (Nat.zero_le _),
    dpConcat_apply_ge _ _ _ (Nat.zero_le _), sub_self, PiLp.zero_apply]

private lemma l0Norm_fusedDiffMat_dpConcat_pos {s i : ℕ} (hi0 : 0 < i) (hi : i ≤ s)
    (v : EuclideanSpace ℝ (Fin i)) (α : ℝ) :
    EuclideanSpace.l0Norm (matMulLin (fusedDiffMat s) (dpConcat i hi v α)) ≤
      EuclideanSpace.l0Norm (matMulLin (fusedDiffMat i) v) + 1 := by
  classical
  let A := Finset.univ.filter fun r : Fin (s - 1) ↦
    (matMulLin (fusedDiffMat s) (dpConcat i hi v α)) r ≠ 0
  let B := Finset.univ.filter fun r : Fin (i - 1) ↦ (matMulLin (fusedDiffMat i) v) r ≠ 0
  rw [EuclideanSpace.l0Norm_def, EuclideanSpace.l0Norm_def]; change A.card ≤ B.card + 1
  let f : Fin (s - 1) → Option (Fin (i - 1)) := fun r ↦
    if h : r.1 + 1 < i then some ⟨r.1, by omega⟩ else none
  have hf_map : ∀ r ∈ A, f r ∈ insert none (B.image some) := fun r hr ↦ by
    have hne := (Finset.mem_filter.mp hr).2
    rw [matMulLin_fusedDiffMat_apply] at hne; dsimp [f]
    by_cases h1 : r.1 + 1 < i
    · rw [dite_eq_left h1, Finset.mem_insert]
      right
      refine Finset.mem_image.mpr ⟨⟨r.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        rfl⟩
      rw [matMulLin_fusedDiffMat_apply]
      rwa [dpConcat_apply_lt hi v α (by dsimp; omega),
        dpConcat_apply_lt hi v α (by dsimp; omega)] at hne
    · rw [dite_eq_right h1, Finset.mem_insert]; exact Or.inl rfl
  have hf_inj : Set.InjOn f A := fun r₁ hr₁ r₂ hr₂ heq ↦ by
    have hle_i : ∀ r ∈ A, r.1 + 1 ≤ i := fun r hr ↦ by
      have hne := (Finset.mem_filter.mp hr).2
      rw [matMulLin_fusedDiffMat_apply] at hne; by_contra hlt
      rw [dpConcat_apply_ge hi v α (by dsimp; omega),
        dpConcat_apply_ge hi v α (by dsimp; omega), sub_self] at hne
      exact hne rfl
    have h1 := hle_i r₁ hr₁; have h2 := hle_i r₂ hr₂
    dsimp [f] at heq
    by_cases hr1 : r₁.1 + 1 < i <;> by_cases hr2 : r₂.1 + 1 < i
    · rw [dite_eq_left hr1, dite_eq_left hr2, Option.some.injEq, Fin.ext_iff] at heq
      exact Fin.ext heq
    · rw [dite_eq_left hr1, dite_eq_right hr2] at heq; exact absurd heq (by simp)
    · rw [dite_eq_right hr1, dite_eq_left hr2] at heq; exact absurd heq (by simp)
    · exact Fin.ext (by omega)
  calc A.card ≤ (insert (none : Option (Fin (i - 1))) (B.image some)).card :=
        Finset.card_le_card_of_injOn f hf_map hf_inj
    _ ≤ (B.image some).card + 1 := Finset.card_insert_le _ _
    _ ≤ B.card + 1 := Nat.add_le_add_right Finset.card_image_le 1

private lemma l0Norm_fusedDiffMat_dpConcat_eq {s i : ℕ} (hi0 : 0 < i) (his : i < s)
    (v : EuclideanSpace ℝ (Fin i)) (α : ℝ) (hne : v ⟨i - 1, by omega⟩ ≠ α) :
    EuclideanSpace.l0Norm (matMulLin (fusedDiffMat s) (dpConcat i his.le v α)) =
      EuclideanSpace.l0Norm (matMulLin (fusedDiffMat i) v) + 1 := by
  classical
  refine le_antisymm (l0Norm_fusedDiffMat_dpConcat_pos hi0 his.le v α) ?_
  let A := Finset.univ.filter fun r : Fin (s - 1) ↦
    (matMulLin (fusedDiffMat s) (dpConcat i his.le v α)) r ≠ 0
  let B := Finset.univ.filter fun r : Fin (i - 1) ↦ (matMulLin (fusedDiffMat i) v) r ≠ 0
  rw [EuclideanSpace.l0Norm_def, EuclideanSpace.l0Norm_def]; change B.card + 1 ≤ A.card
  let g : Option (Fin (i - 1)) → Fin (s - 1)
    | none => ⟨i - 1, by omega⟩
    | some r => ⟨r.1, by omega⟩
  let T : Finset (Option (Fin (i - 1))) := insert none (B.image some)
  have hg_map : ∀ o ∈ T, g o ∈ A := fun o ho ↦ by
    rcases Finset.mem_insert.mp ho with rfl | himg
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [matMulLin_fusedDiffMat_apply, dpConcat_apply_lt his.le v α (by dsimp [g]; omega),
        dpConcat_apply_ge his.le v α (by dsimp [g]; omega)]
      exact sub_ne_zero.mpr (by convert hne)
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp himg
      have hrb := (Finset.mem_filter.mp hr).2
      rw [matMulLin_fusedDiffMat_apply] at hrb
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [matMulLin_fusedDiffMat_apply, dpConcat_apply_lt his.le v α (by dsimp [g]; omega),
        dpConcat_apply_lt his.le v α (by dsimp [g]; omega)]
      exact hrb
  have hg_inj : Set.InjOn g T := fun o₁ _ o₂ _ heq ↦ by
    rcases o₁ with _ | r₁ <;> rcases o₂ with _ | r₂
    · rfl
    · simp only [g, Fin.ext_iff] at heq; omega
    · simp only [g, Fin.ext_iff] at heq; omega
    · simp only [g, Fin.ext_iff] at heq; congr 1; exact Fin.ext heq
  have hle := Finset.card_le_card_of_injOn g hg_map hg_inj
  have hcard : T.card = B.card + 1 := by
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective B (Option.some_injective _)]
  rwa [hcard] at hle

private lemma norm_sq_dpConcat_sub_prefixVec {n s i : ℕ} (hs : s ≤ n) (hi : i ≤ s)
    (v : EuclideanSpace ℝ (Fin i)) (α : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    ‖dpConcat i hi v α - prefixVec hs z‖ ^ 2 =
      (if i = 0 then 0 else ‖v - prefixVec (hi.trans hs) z‖ ^ 2) +
        ∑ j ∈ Finset.Ico i s, if h : j < n then (α - z ⟨j, h⟩) ^ 2 else 0 := by
  let x := dpConcat i hi v α
  rw [EuclideanSpace.real_norm_sq_eq]; simp_rw [PiLp.sub_apply]
  have hL : (∑ j : Fin s, (x j - prefixVec hs z j) ^ 2) =
      ∑ j : Fin s, if h : j.1 < s then (x ⟨j.1, h⟩ - prefixVec hs z ⟨j.1, h⟩) ^ 2 else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [dite_eq_left j.2]
  have hsplit := fin_sum_split hi fun j ↦
    if h : j < s then (x ⟨j, h⟩ - prefixVec hs z ⟨j, h⟩) ^ 2 else 0
  have h1 : (∑ j : Fin i, if h : j.1 < s then (x ⟨j.1, h⟩ - prefixVec hs z ⟨j.1, h⟩) ^ 2 else 0) =
      if i = 0 then 0 else ‖v - prefixVec (hi.trans hs) z‖ ^ 2 := by
    rcases eq_or_ne i 0 with rfl | hi0
    · simp
    · rw [ite_eq_right hi0, EuclideanSpace.real_norm_sq_eq]; simp_rw [PiLp.sub_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [dite_eq_left (Nat.lt_of_lt_of_le j.2 hi), dpConcat_apply_lt hi v α j.2,
          prefixVec_apply, prefixVec_apply]
  have h2 : (∑ j ∈ Finset.Ico i s,
        if h : j < s then (x ⟨j, h⟩ - prefixVec hs z ⟨j, h⟩) ^ 2 else 0) =
      ∑ j ∈ Finset.Ico i s, if h : j < n then (α - z ⟨j, h⟩) ^ 2 else 0 :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hjs := (Finset.mem_Ico.mp hj).2
      rw [dite_eq_left hjs, dite_eq_left (Nat.lt_of_lt_of_le hjs hs),
        dpConcat_apply_ge hi v α (Finset.mem_Ico.mp hj).1, prefixVec_apply]
  rw [hL, hsplit, h1, h2]

private lemma sum_omegaTerm_dpConcat {n s i : ℕ} (hs : s ≤ n) (hi : i ≤ s)
    (lam2 : ℝ) (l u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin i)) (α : ℝ) :
    (∑ j : Fin s, omegaTerm lam2 (l ⟨j.1, Nat.lt_of_lt_of_le j.2 hs⟩)
        (u ⟨j.1, Nat.lt_of_lt_of_le j.2 hs⟩) (dpConcat i hi v α j)) =
      (if i = 0 then (0 : EReal)
       else ∑ j : Fin i, omegaTerm lam2 (l ⟨j.1, Nat.lt_of_lt_of_le j.2 (hi.trans hs)⟩)
         (u ⟨j.1, Nat.lt_of_lt_of_le j.2 (hi.trans hs)⟩) (v j)) +
        ∑ j ∈ Finset.Ico i s,
          if h : j < n then omegaTerm lam2 (l ⟨j, h⟩) (u ⟨j, h⟩) α else 0 := by
  let x := dpConcat i hi v α
  have hL : (∑ j : Fin s, omegaTerm lam2 (l ⟨j.1, Nat.lt_of_lt_of_le j.2 hs⟩)
      (u ⟨j.1, Nat.lt_of_lt_of_le j.2 hs⟩) (x j)) =
      ∑ j : Fin s, if h : j.1 < s then omegaTerm lam2 (l ⟨j.1, Nat.lt_of_lt_of_le h hs⟩)
        (u ⟨j.1, Nat.lt_of_lt_of_le h hs⟩) (x ⟨j.1, h⟩) else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [dite_eq_left j.2]
  have hsplit := fin_sum_split hi fun j ↦
    if h : j < s then omegaTerm lam2 (l ⟨j, Nat.lt_of_lt_of_le h hs⟩)
      (u ⟨j, Nat.lt_of_lt_of_le h hs⟩) (x ⟨j, h⟩) else 0
  have h1 : (∑ j : Fin i, if h : j.1 < s then omegaTerm lam2 (l ⟨j.1, Nat.lt_of_lt_of_le h hs⟩)
      (u ⟨j.1, Nat.lt_of_lt_of_le h hs⟩) (x ⟨j.1, h⟩) else 0) =
      if i = 0 then (0 : EReal)
      else ∑ j : Fin i, omegaTerm lam2 (l ⟨j.1, Nat.lt_of_lt_of_le j.2 (hi.trans hs)⟩)
        (u ⟨j.1, Nat.lt_of_lt_of_le j.2 (hi.trans hs)⟩) (v j) := by
    rcases eq_or_ne i 0 with rfl | hi0
    · simp
    · rw [ite_eq_right hi0]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [dite_eq_left (Nat.lt_of_lt_of_le j.2 hi), dpConcat_apply_lt hi v α j.2]
  have h2 : (∑ j ∈ Finset.Ico i s, if h : j < s then omegaTerm lam2
      (l ⟨j, Nat.lt_of_lt_of_le h hs⟩) (u ⟨j, Nat.lt_of_lt_of_le h hs⟩) (x ⟨j, h⟩) else 0) =
      ∑ j ∈ Finset.Ico i s, if h : j < n then omegaTerm lam2 (l ⟨j, h⟩) (u ⟨j, h⟩) α else 0 :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hjs := (Finset.mem_Ico.mp hj).2
      rw [dite_eq_left hjs, dite_eq_left (Nat.lt_of_lt_of_le hjs hs),
        dpConcat_apply_ge hi v α (Finset.mem_Ico.mp hj).1]
  rw [hL, hsplit, h1, h2]

private lemma dpPrefixObj_dpConcat_zero {n s : ℕ} (lam1 lam2 : ℝ)
    {l u z : EuclideanSpace ℝ (Fin n)} (hs : s ≤ n) (v : EuclideanSpace ℝ (Fin 0)) (α : ℝ) :
    dpPrefixObj lam1 lam2 l u z s hs (dpConcat 0 (Nat.zero_le s) v α) =
      dpP lam1 lam2 l u z s hs 0 (Nat.zero_le n) α := by
  have hnorm := norm_sq_dpConcat_sub_prefixVec hs (Nat.zero_le s) v α z
  have hω := sum_omegaTerm_dpConcat hs (Nat.zero_le s) lam2 l u v α
  simp only [ite_true, zero_add] at hnorm hω
  rw [dpPrefixObj_def, dpP_def, dpH_zero, hnorm, hω, l0Norm_fusedDiffMat_dpConcat_zero,
    Nat.cast_zero, mul_zero, add_zero]
  have hcanc : (-(lam1 : EReal)) +
      (((1 / 2 : ℝ) *
        (∑ j ∈ Finset.Ico 0 s, if h : j < n then (α - z ⟨j, h⟩) ^ 2 else 0) +
        lam1 : ℝ) : EReal) =
      (((1 / 2 : ℝ) *
        (∑ j ∈ Finset.Ico 0 s, if h : j < n then (α - z ⟨j, h⟩) ^ 2 else 0) : ℝ) : EReal) := by
    rw [← EReal.coe_neg, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
  rw [hcanc]

private lemma dpPrefixObj_dpConcat_pos {n s i : ℕ} (lam1 lam2 : ℝ)
    {l u z : EuclideanSpace ℝ (Fin n)} (hs : s ≤ n) (hi0 : 0 < i) (hi : i ≤ s)
    (v : EuclideanSpace ℝ (Fin i)) (α : ℝ) :
    dpPrefixObj lam1 lam2 l u z s hs (dpConcat i hi v α) =
      dpPrefixObj lam1 lam2 l u z i (hi.trans hs) v +
        (((1 / 2 : ℝ) * (∑ j ∈ Finset.Ico i s, if h : j < n then (α - z ⟨j, h⟩) ^ 2 else 0) +
          lam1 * ((EuclideanSpace.l0Norm (matMulLin (fusedDiffMat s) (dpConcat i hi v α)) : ℝ) -
            (EuclideanSpace.l0Norm (matMulLin (fusedDiffMat i) v) : ℝ)) : ℝ) : EReal) +
        ∑ j ∈ Finset.Ico i s, if h : j < n then omegaTerm lam2 (l ⟨j, h⟩) (u ⟨j, h⟩) α else 0 := by
  have hnorm := norm_sq_dpConcat_sub_prefixVec hs hi v α z
  have hω := sum_omegaTerm_dpConcat hs hi lam2 l u v α
  rw [ite_eq_right hi0.ne'] at hnorm hω
  rw [dpPrefixObj_def, dpPrefixObj_def, hnorm, hω]
  have hreal : (((1 / 2 : ℝ) * (‖v - prefixVec (hi.trans hs) z‖ ^ 2 +
        ∑ j ∈ Finset.Ico i s, if h : j < n then (α - z ⟨j, h⟩) ^ 2 else 0) +
      lam1 * (EuclideanSpace.l0Norm (matMulLin (fusedDiffMat s) (dpConcat i hi v α)) : ℝ) : ℝ) :
        EReal) =
      (((1 / 2 : ℝ) * ‖v - prefixVec (hi.trans hs) z‖ ^ 2 +
        lam1 * (EuclideanSpace.l0Norm (matMulLin (fusedDiffMat i) v) : ℝ) : ℝ) : EReal) +
      (((1 / 2 : ℝ) * (∑ j ∈ Finset.Ico i s, if h : j < n then (α - z ⟨j, h⟩) ^ 2 else 0) +
        lam1 * ((EuclideanSpace.l0Norm (matMulLin (fusedDiffMat s) (dpConcat i hi v α)) : ℝ) -
          (EuclideanSpace.l0Norm (matMulLin (fusedDiffMat i) v) : ℝ)) : ℝ) : EReal) := by
    rw [← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
  rw [hreal]; abel

private lemma dpPrefixObj_dpConcat_pos_le {n s i : ℕ} {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1)
    {l u z : EuclideanSpace ℝ (Fin n)} (hs : s ≤ n) (hi0 : 0 < i) (hi : i ≤ s)
    (v : EuclideanSpace ℝ (Fin i)) (α : ℝ) :
    dpPrefixObj lam1 lam2 l u z s hs (dpConcat i hi v α) ≤
      dpPrefixObj lam1 lam2 l u z i (hi.trans hs) v +
        (((1 / 2 : ℝ) *
          (∑ j ∈ Finset.Ico i s, if h : j < n then (α - z ⟨j, h⟩) ^ 2 else 0) +
          lam1 : ℝ) : EReal) +
        ∑ j ∈ Finset.Ico i s,
          if h : j < n then omegaTerm lam2 (l ⟨j, h⟩) (u ⟨j, h⟩) α else 0 := by
  rw [dpPrefixObj_dpConcat_pos lam1 lam2 hs hi0 hi v α]
  have hl0 : (EuclideanSpace.l0Norm (matMulLin (fusedDiffMat s) (dpConcat i hi v α)) : ℝ) ≤
      (EuclideanSpace.l0Norm (matMulLin (fusedDiffMat i) v) : ℝ) + 1 := by
    exact_mod_cast l0Norm_fusedDiffMat_dpConcat_pos hi0 hi v α
  have hle : (((1 / 2 : ℝ) * (∑ j ∈ Finset.Ico i s, if h : j < n then (α - z ⟨j, h⟩) ^ 2 else 0) +
      lam1 * ((EuclideanSpace.l0Norm (matMulLin (fusedDiffMat s) (dpConcat i hi v α)) : ℝ) -
        (EuclideanSpace.l0Norm (matMulLin (fusedDiffMat i) v) : ℝ)) : ℝ) : EReal) ≤
      (((1 / 2 : ℝ) * (∑ j ∈ Finset.Ico i s, if h : j < n then (α - z ⟨j, h⟩) ^ 2 else 0) +
        lam1 : ℝ) : EReal) := by
    rw [EReal.coe_le_coe_iff]; nlinarith
  exact add_le_add (add_le_add le_rfl hle) le_rfl

/-- Key lower bound: for all `1 ≤ s ≤ n`, `i < s`, and `α : ℝ`, `dpH ... s ≤ dpP ... s i α`. -/
theorem dpH_le_dpP {n : ℕ} {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    {l u z : EuclideanSpace ℝ (Fin n)} (hlu : ∀ j, l j ≤ u j)
    {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n) {i : ℕ} (hi : i < s) (α : ℝ) :
    dpH lam1 lam2 l u z s hs ≤ dpP lam1 lam2 l u z s hs i (hi.le.trans hs) α := by
  rcases eq_or_ne i 0 with rfl | hi0
  · let x := dpConcat 0 hi.le (0 : EuclideanSpace ℝ (Fin 0)) α
    calc dpH lam1 lam2 l u z s hs
        ≤ dpPrefixObj lam1 lam2 l u z s hs x := by
          rw [dpH_eq_iInf lam1 lam2 l u z hs1 hs]; exact iInf_le _ x
      _ = dpP lam1 lam2 l u z s hs 0 (Nat.zero_le n) α :=
          dpPrefixObj_dpConcat_zero lam1 lam2 hs _ α
  · obtain ⟨vStar, hvStar⟩ := (dpH_attained hlam1 hlam2 hlu (Nat.pos_of_ne_zero hi0)
      (hi.le.trans hs) (z := z)).1
    let x := dpConcat i hi.le vStar α
    calc dpH lam1 lam2 l u z s hs
        ≤ dpPrefixObj lam1 lam2 l u z s hs x := by
          rw [dpH_eq_iInf lam1 lam2 l u z hs1 hs]; exact iInf_le _ x
      _ ≤ dpP lam1 lam2 l u z s hs i (hi.le.trans hs) α := by
          have h := dpPrefixObj_dpConcat_pos_le hlam1 hs (Nat.pos_of_ne_zero hi0) hi.le vStar α
            (lam2 := lam2) (l := l) (u := u) (z := z)
          rwa [hvStar, ← dpP_def] at h

/-- Lemma 3.3(i): for all `1 ≤ s ≤ n`, `H(s) = min_{i ∈ [0:s-1], α ∈ ℝ} P_s(i, α)`. -/
theorem dpH_eq_iInf_dpP {n : ℕ} {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    {l u z : EuclideanSpace ℝ (Fin n)} (hlu : ∀ j, l j ≤ u j)
    {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n) :
    dpH lam1 lam2 l u z s hs =
      ⨅ (i : Fin s), ⨅ (α : ℝ), dpP lam1 lam2 l u z s hs i.1 (i.2.le.trans hs) α := by
  refine le_antisymm (le_iInf fun i ↦ le_iInf fun α ↦ dpH_le_dpP hlam1 hlam2 hlu hs1 hs i.2 α) ?_
  obtain ⟨yStar, hyStar⟩ := (dpH_attained hlam1 hlam2 hlu hs1 hs (z := z)).1
  let diffs := Finset.univ.filter fun k : Fin (s - 1) ↦
    yStar ⟨k.1, by omega⟩ ≠ yStar ⟨k.1 + 1, by omega⟩
  by_cases hne : diffs.Nonempty
  · let kMax := diffs.max' hne
    have hk_ne : yStar ⟨kMax.1, by omega⟩ ≠ yStar ⟨kMax.1 + 1, by omega⟩ :=
      (Finset.mem_filter.mp (Finset.max'_mem diffs hne)).2
    let iStar : ℕ := kMax.1 + 1
    have hiStar_pos : 0 < iStar := Nat.succ_pos _
    have hiStar_lt : iStar < s := by omega
    let alphaStar : ℝ := yStar ⟨iStar, hiStar_lt⟩
    have htail_nat : ∀ d : ℕ, ∀ h : iStar + d < s, yStar ⟨iStar + d, h⟩ = alphaStar := by
      intro d; induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro h; have h1 : iStar + d < s := by omega
        have hnot : (⟨iStar + d, by omega⟩ : Fin (s - 1)) ∉ diffs := fun hm ↦ by
          have hle := Finset.le_max' diffs _ hm
          change iStar + d ≤ kMax.1 at hle; omega
        have heq : yStar ⟨iStar + d, h1⟩ = yStar ⟨iStar + (d + 1), h⟩ := by
          by_contra hneq; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneq⟩)
        rw [← heq, ih h1]
    let vStar := prefixVec hiStar_lt.le yStar
    have hy_eq : yStar = dpConcat iStar hiStar_lt.le vStar alphaStar := by
      ext j
      by_cases hj : j.1 < iStar
      · rw [dpConcat_apply_lt hiStar_lt.le vStar alphaStar hj, prefixVec_apply]
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hj)
        rw [dpConcat_apply_ge hiStar_lt.le vStar alphaStar (Nat.not_lt.mp hj)]
        have hj_eq : j = ⟨iStar + d, by omega⟩ := Fin.ext hd
        rw [hj_eq]; exact htail_nat d _
    have hl0_eq := l0Norm_fusedDiffMat_dpConcat_eq hiStar_pos hiStar_lt vStar alphaStar
      (by simpa [vStar, prefixVec_apply, iStar, alphaStar] using hk_ne)
    have hH_le : dpH lam1 lam2 l u z iStar (hiStar_lt.le.trans hs) ≤
        dpPrefixObj lam1 lam2 l u z iStar (hiStar_lt.le.trans hs) vStar := by
      rw [dpH_eq_iInf lam1 lam2 l u z hiStar_pos (hiStar_lt.le.trans hs)]; exact iInf_le _ vStar
    have hP_le : dpP lam1 lam2 l u z s hs iStar (hiStar_lt.le.trans hs) alphaStar ≤
        dpPrefixObj lam1 lam2 l u z s hs yStar := by
      rw [hy_eq, dpPrefixObj_dpConcat_pos lam1 lam2 hs hiStar_pos hiStar_lt.le vStar alphaStar,
        hl0_eq, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, mul_one, dpP_def]
      exact add_le_add (add_le_add hH_le le_rfl) le_rfl
    calc _ ≤ dpP lam1 lam2 l u z s hs iStar (hiStar_lt.le.trans hs) alphaStar :=
          iInf_le_of_le ⟨iStar, hiStar_lt⟩ (iInf_le _ alphaStar)
      _ ≤ dpPrefixObj lam1 lam2 l u z s hs yStar := hP_le
      _ = dpH lam1 lam2 l u z s hs := hyStar
  · let alphaStar : ℝ := yStar ⟨0, hs1⟩
    have hstep : ∀ m : ℕ, ∀ hm : m < s, yStar ⟨m, hm⟩ = alphaStar := fun m ↦ by
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        have heq : yStar ⟨m, by omega⟩ = yStar ⟨m + 1, hm⟩ := by
          by_contra hneq
          exact hne ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneq⟩⟩
        rw [← heq]; exact ih (by omega)
    have hy_eq : yStar = dpConcat 0 (Nat.zero_le s) (0 : EuclideanSpace ℝ (Fin 0)) alphaStar := by
      ext j; rw [dpConcat_apply_ge (Nat.zero_le s) _ alphaStar (Nat.zero_le _)]; exact hstep j.1 j.2
    calc _ ≤ dpP lam1 lam2 l u z s hs 0 (Nat.zero_le n) alphaStar :=
          iInf_le_of_le ⟨0, hs1⟩ (iInf_le _ alphaStar)
      _ = dpPrefixObj lam1 lam2 l u z s hs yStar := by
          rw [hy_eq, dpPrefixObj_dpConcat_zero]
      _ = dpH lam1 lam2 l u z s hs := hyStar

/-- Attainment of the minimum in Lemma 3.3(i): there exist `iStar : Fin s` and `alphaStar : ℝ`
with `P_s(iStar, alphaStar) = H(s)`. -/
theorem exists_dpP_eq_dpH {n : ℕ} {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    {l u z : EuclideanSpace ℝ (Fin n)} (hlu : ∀ j, l j ≤ u j)
    {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n) :
    ∃ (iStar : Fin s) (alphaStar : ℝ),
      dpP lam1 lam2 l u z s hs iStar.1 (iStar.2.le.trans hs) alphaStar =
        dpH lam1 lam2 l u z s hs := by
  have him : ∀ i : Fin s, ∃ α : ℝ,
      IsMinOn (dpP lam1 lam2 l u z s hs i.1 (i.2.le.trans hs)) Set.univ α := fun i ↦ by
    obtain ⟨α, _, hα⟩ := dp_cand_argmin hlam1 hlam2 hlu hs i.2 (z := z)
    exact ⟨α, hα⟩
  choose αOpt hαOpt using him
  have hfin : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs1⟩, Finset.mem_univ _⟩
  obtain ⟨iStar, _, hiStar⟩ := (Finset.univ : Finset (Fin s)).exists_mem_eq_inf' hfin
    fun i ↦ dpP lam1 lam2 l u z s hs i.1 (i.2.le.trans hs) (αOpt i)
  refine ⟨iStar, αOpt iStar, le_antisymm ?_ (dpH_le_dpP hlam1 hlam2 hlu hs1 hs iStar.2 _)⟩
  rw [dpH_eq_iInf_dpP hlam1 hlam2 hlu hs1 hs]
  refine le_iInf fun i ↦ le_iInf fun α ↦ ?_
  calc dpP lam1 lam2 l u z s hs iStar.1 (iStar.2.le.trans hs) (αOpt iStar)
      = (Finset.univ : Finset (Fin s)).inf' hfin
          (fun j ↦ dpP lam1 lam2 l u z s hs j.1 (j.2.le.trans hs) (αOpt j)) := hiStar.symm
    _ ≤ dpP lam1 lam2 l u z s hs i.1 (i.2.le.trans hs) (αOpt i) :=
        Finset.inf'_le _ (Finset.mem_univ i)
    _ ≤ dpP lam1 lam2 l u z s hs i.1 (i.2.le.trans hs) α := hαOpt i (mem_univ α)

/-- Lemma 3.3(ii): extending an optimal prefix `vStar` on `[0 .. iStar - 1]` by `alphaStar` on
`[iStar .. s - 1]` yields a global minimizer of `dpPrefixObj ... s hs`. -/
theorem dp_concat_isMinOn {n : ℕ} {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    {l u z : EuclideanSpace ℝ (Fin n)} (hlu : ∀ j, l j ≤ u j)
    {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n) {iStar : Fin s} {alphaStar : ℝ}
    (hminP : ∀ (i : Fin s) (α : ℝ),
      dpP lam1 lam2 l u z s hs iStar.1 (iStar.2.le.trans hs) alphaStar ≤
        dpP lam1 lam2 l u z s hs i.1 (i.2.le.trans hs) α)
    {vStar : EuclideanSpace ℝ (Fin iStar.1)}
    (hminV : 0 < iStar.1 →
      IsMinOn (dpPrefixObj lam1 lam2 l u z iStar.1 (iStar.2.le.trans hs)) Set.univ vStar) :
    IsMinOn (dpPrefixObj lam1 lam2 l u z s hs) Set.univ
      (dpConcat iStar.1 iStar.2.le vStar alphaStar) := by
  have hP_eq_H : dpP lam1 lam2 l u z s hs iStar.1 (iStar.2.le.trans hs) alphaStar =
      dpH lam1 lam2 l u z s hs := by
    refine le_antisymm ?_ (dpH_le_dpP hlam1 hlam2 hlu hs1 hs iStar.2 alphaStar)
    rw [dpH_eq_iInf_dpP hlam1 hlam2 hlu hs1 hs]
    exact le_iInf fun i ↦ le_iInf fun α ↦ hminP i α
  have hobj_le : dpPrefixObj lam1 lam2 l u z s hs (dpConcat iStar.1 iStar.2.le vStar alphaStar) ≤
      dpH lam1 lam2 l u z s hs := by
    rw [← hP_eq_H]
    rcases eq_or_ne iStar.1 0 with hi0 | hi0
    · cases iStar with
      | mk iv isLt =>
        dsimp at hi0; subst hi0
        exact le_of_eq (dpPrefixObj_dpConcat_zero lam1 lam2 hs vStar alphaStar)
    · have hv_eq : dpPrefixObj lam1 lam2 l u z iStar.1 (iStar.2.le.trans hs) vStar =
          dpH lam1 lam2 l u z iStar.1 (iStar.2.le.trans hs) := by
        rw [dpH_eq_iInf lam1 lam2 l u z (Nat.pos_of_ne_zero hi0) (iStar.2.le.trans hs)]
        exact le_antisymm (le_iInf fun y ↦ hminV (Nat.pos_of_ne_zero hi0) (mem_univ y))
          (iInf_le _ vStar)
      have h := dpPrefixObj_dpConcat_pos_le hlam1 hs (Nat.pos_of_ne_zero hi0) iStar.2.le
        vStar alphaStar (lam2 := lam2) (l := l) (u := u) (z := z)
      rwa [hv_eq, ← dpP_def] at h
  rw [isMinOn_univ_iff]; intro y
  calc dpPrefixObj lam1 lam2 l u z s hs (dpConcat iStar.1 iStar.2.le vStar alphaStar)
      ≤ dpH lam1 lam2 l u z s hs := hobj_le
    _ ≤ dpPrefixObj lam1 lam2 l u z s hs y := by
        rw [dpH_eq_iInf lam1 lam2 l u z hs1 hs]; exact iInf_le _ y

end Lemma33

/-! ### 3. Proposition 3.1: Recursive Envelope `P_s^*` and Interval Partitions `R_s^i` -/

section Proposition31

/-- Minimal piece envelope `P_s^*(α) = min_{i ∈ [0:s-1]} P_s(i, α)` from Proposition 3.1. -/
noncomputable def dpPStar {n : ℕ} (lam1 lam2 : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    (s : ℕ) (hs : s ≤ n) (α : ℝ) : EReal :=
  ⨅ i : Fin s, dpP lam1 lam2 l u z s hs i.1 (i.2.le.trans hs) α

/-- Definitional unfolding of `dpPStar`. -/
theorem dpPStar_def {n : ℕ} (lam1 lam2 : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    (s : ℕ) (hs : s ≤ n) (α : ℝ) :
    dpPStar lam1 lam2 l u z s hs α =
      ⨅ i : Fin s, dpP lam1 lam2 l u z s hs i.1 (i.2.le.trans hs) α := by rfl

/-- `dpPStar` never attains `⊥`. -/
theorem dpPStar_ne_bot {n : ℕ} {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    {l u z : EuclideanSpace ℝ (Fin n)} (hlu : ∀ j, l j ≤ u j)
    {s : ℕ} (hs : s ≤ n) (α : ℝ) :
    dpPStar lam1 lam2 l u z s hs α ≠ ⊥ := by
  rw [dpPStar_def]; intro hbot
  have hlt : ⊥ < ⨅ i : Fin s, dpP lam1 lam2 l u z s hs i.1 (i.2.le.trans hs) α := by
    by_cases hs0 : s = 0
    · subst hs0; simp
    · have hfin : (Finset.univ : Finset (Fin s)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hs0⟩, Finset.mem_univ _⟩
      obtain ⟨i, _, hi⟩ := (Finset.univ : Finset (Fin s)).exists_mem_eq_inf' hfin
        fun j ↦ dpP lam1 lam2 l u z s hs j.1 (j.2.le.trans hs) α
      have heq : (⨅ j : Fin s, dpP lam1 lam2 l u z s hs j.1 (j.2.le.trans hs) α) =
          dpP lam1 lam2 l u z s hs i.1 (i.2.le.trans hs) α :=
        le_antisymm (iInf_le _ i) (le_iInf fun j ↦ by
          rw [← hi]; exact Finset.inf'_le _ (Finset.mem_univ j))
      rw [heq]; exact (dpP_ne_bot hlam1 hlam2 hlu hs (i.2.le.trans hs) α).bot_lt
  exact hlt.ne' hbot

/-- Infimum of `dpPStar` over `α` equals `dpH`. -/
theorem iInf_dpPStar_eq_dpH {n : ℕ} {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    {l u z : EuclideanSpace ℝ (Fin n)} (hlu : ∀ j, l j ≤ u j)
    {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n) :
    (⨅ α : ℝ, dpPStar lam1 lam2 l u z s hs α) = dpH lam1 lam2 l u z s hs := by
  simp only [dpPStar_def]; rw [iInf_comm, dpH_eq_iInf_dpP hlam1 hlam2 hlu hs1 hs]

/-- Recursive formulation of `P_s^*(α)` from Proposition 3.1(i) and Algorithm 1. -/
noncomputable def dpRecPStar {n : ℕ} (lam1 lam2 : ℝ) (l u z : EuclideanSpace ℝ (Fin n)) :
    (s : ℕ) → s ≤ n → ℝ → EReal
  | 0, _, _ => 0
  | 1, hs, α =>
    (((1 / 2 : ℝ) * (α - z ⟨0, hs⟩) ^ 2 : ℝ) : EReal) +
      omegaTerm lam2 (l ⟨0, hs⟩) (u ⟨0, hs⟩) α
  | s + 2, hs, α =>
    min (dpRecPStar lam1 lam2 l u z (s + 1) (Nat.le_of_succ_le hs) α)
      ((⨅ α' : ℝ, dpRecPStar lam1 lam2 l u z (s + 1) (Nat.le_of_succ_le hs) α') +
        (lam1 : EReal)) +
      (((1 / 2 : ℝ) * (α - z ⟨s + 1, hs⟩) ^ 2 : ℝ) : EReal) +
      omegaTerm lam2 (l ⟨s + 1, hs⟩) (u ⟨s + 1, hs⟩) α

/-- Base case `s = 1` of `dpRecPStar`. -/
theorem dpRecPStar_one {n : ℕ} (lam1 lam2 : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    (hs : 1 ≤ n) (α : ℝ) :
    dpRecPStar lam1 lam2 l u z 1 hs α =
      (((1 / 2 : ℝ) * (α - z ⟨0, hs⟩) ^ 2 : ℝ) : EReal) +
        omegaTerm lam2 (l ⟨0, hs⟩) (u ⟨0, hs⟩) α := by rfl

/-- Recursive step `s + 2` of `dpRecPStar`. -/
theorem dpRecPStar_succ_succ {n : ℕ} (lam1 lam2 : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    (s : ℕ) (hs : s + 2 ≤ n) (α : ℝ) :
    dpRecPStar lam1 lam2 l u z (s + 2) hs α =
      min (dpRecPStar lam1 lam2 l u z (s + 1) (Nat.le_of_succ_le hs) α)
        ((⨅ α' : ℝ, dpRecPStar lam1 lam2 l u z (s + 1) (Nat.le_of_succ_le hs) α') +
          (lam1 : EReal)) +
        (((1 / 2 : ℝ) * (α - z ⟨s + 1, hs⟩) ^ 2 : ℝ) : EReal) +
        omegaTerm lam2 (l ⟨s + 1, hs⟩) (u ⟨s + 1, hs⟩) α := by rfl

/-- Proposition 3.1(i): `dpPStar` equals the recursive `dpRecPStar` for `1 ≤ s ≤ n`. -/
theorem dpRecPStar_eq_dpPStar {n : ℕ} {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    {l u z : EuclideanSpace ℝ (Fin n)} (hlu : ∀ j, l j ≤ u j)
    {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n) (α : ℝ) :
    dpPStar lam1 lam2 l u z s hs α = dpRecPStar lam1 lam2 l u z s hs α := by
  induction s, hs1 using Nat.le_induction generalizing α with
  | base =>
    rw [dpPStar_def, dpRecPStar_one]
    have hi : (⨅ i : Fin 1, dpP lam1 lam2 l u z 1 hs i.1 (i.2.le.trans hs) α) =
        dpP lam1 lam2 l u z 1 hs 0 (Nat.zero_le n) α :=
      le_antisymm (iInf_le _ (0 : Fin 1))
        (le_iInf fun i ↦ by have hi0 : i = 0 := Fin.eq_zero i; subst hi0; exact le_rfl)
    rw [hi, dpP_succ_self (s := 0) lam1 lam2 l u z hs α, dpH_zero]
    have hcanc : (-(lam1 : EReal)) + (lam1 : EReal) = 0 := by
      rw [← EReal.coe_neg, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero]
    rw [hcanc, zero_add]
  | succ k hk ih =>
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    rw [Nat.succ_eq_add_one] at hm; subst hm
    have hm_le : m + 1 ≤ n := Nat.le_of_succ_le hs
    have hsplit : dpPStar lam1 lam2 l u z (m + 2) hs α =
        min (⨅ i : Fin (m + 1), dpP lam1 lam2 l u z (m + 2) hs i.1 (i.2.le.trans hm_le) α)
          (dpP lam1 lam2 l u z (m + 2) hs (m + 1) hm_le α) := by
      rw [dpPStar_def]
      refine le_antisymm (le_min (le_iInf fun i ↦ iInf_le _ i.castSucc)
          (iInf_le _ (⟨m + 1, Nat.lt_succ_self (m + 1)⟩ : Fin (m + 2)))) (le_iInf fun i ↦ ?_)
      by_cases hi : i.1 = m + 1
      · simp only [hi]; exact min_le_right _ _
      · have hi' : i.1 < m + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) hi
        exact (min_le_left _ _).trans (iInf_le _ (⟨i.1, hi'⟩ : Fin (m + 1)))
    have h_prefix : (⨅ i : Fin (m + 1),
          dpP lam1 lam2 l u z (m + 2) hs i.1 (i.2.le.trans hm_le) α) =
        dpRecPStar lam1 lam2 l u z (m + 1) hm_le α +
          ((((1 / 2 : ℝ) * (α - z ⟨m + 1, hs⟩) ^ 2 : ℝ) : EReal) +
            omegaTerm lam2 (l ⟨m + 1, hs⟩) (u ⟨m + 1, hs⟩) α) := by
      have hterm : ∀ i : Fin (m + 1),
          dpP lam1 lam2 l u z (m + 2) hs i.1 (i.2.le.trans hm_le) α =
            dpP lam1 lam2 l u z (m + 1) hm_le i.1 (i.2.le.trans hm_le) α +
              ((((1 / 2 : ℝ) * (α - z ⟨m + 1, hs⟩) ^ 2 : ℝ) : EReal) +
                omegaTerm lam2 (l ⟨m + 1, hs⟩) (u ⟨m + 1, hs⟩) α) := fun i ↦
        dpP_succ_of_le lam1 lam2 l u z hs i.2.le α
      simp_rw [hterm]
      by_cases hmem : α ∈ Set.Icc (l ⟨m + 1, hs⟩) (u ⟨m + 1, hs⟩)
      · rw [omegaTerm_of_mem hmem, ← EReal.coe_add]
        set c : ℝ := (1 / 2 : ℝ) * (α - z ⟨m + 1, hs⟩) ^ 2 +
          (if α = 0 then (0 : ℝ) else lam2)
        have hiInf_add : (⨅ i : Fin (m + 1),
            (dpP lam1 lam2 l u z (m + 1) hm_le i.1 (i.2.le.trans hm_le) α + (c : EReal))) =
            (⨅ i : Fin (m + 1),
              dpP lam1 lam2 l u z (m + 1) hm_le i.1 (i.2.le.trans hm_le) α) + (c : EReal) := by
          simpa [sub_eq_add_neg, EReal.coe_neg] using EReal.iInf_sub_coe
            (fun i : Fin (m + 1) ↦ dpP lam1 lam2 l u z (m + 1) hm_le i.1 (i.2.le.trans hm_le) α)
            (-c)
        rw [hiInf_add, ← dpPStar_def, ih hm_le α]
      · rw [omegaTerm_of_notMem hmem, EReal.coe_add_top]
        have htop_left : (⨅ i : Fin (m + 1),
            (dpP lam1 lam2 l u z (m + 1) hm_le i.1 (i.2.le.trans hm_le) α + ⊤)) = ⊤ :=
          eq_top_iff.mpr (le_iInf fun i ↦ by
            rw [EReal.add_top_of_ne_bot (dpP_ne_bot hlam1 hlam2 hlu hm_le _ _)])
        have hrec_ne : dpRecPStar lam1 lam2 l u z (m + 1) hm_le α ≠ ⊥ := by
          rw [← ih hm_le α]; exact dpPStar_ne_bot hlam1 hlam2 hlu hm_le α
        rw [htop_left, EReal.add_top_of_ne_bot hrec_ne]
    have hH_eq : dpH lam1 lam2 l u z (m + 1) hm_le =
        ⨅ α' : ℝ, dpRecPStar lam1 lam2 l u z (m + 1) hm_le α' := by
      rw [← iInf_dpPStar_eq_dpH hlam1 hlam2 hlu hk hm_le]
      exact iInf_congr fun α' ↦ ih hm_le α'
    have h_last : dpP lam1 lam2 l u z (m + 2) hs (m + 1) hm_le α =
        ((⨅ α' : ℝ, dpRecPStar lam1 lam2 l u z (m + 1) hm_le α') + (lam1 : EReal)) +
          ((((1 / 2 : ℝ) * (α - z ⟨m + 1, hs⟩) ^ 2 : ℝ) : EReal) +
            omegaTerm lam2 (l ⟨m + 1, hs⟩) (u ⟨m + 1, hs⟩) α) := by
      rw [dpP_succ_self lam1 lam2 l u z hs α, hH_eq]
    change dpPStar lam1 lam2 l u z (m + 2) hs α = dpRecPStar lam1 lam2 l u z (m + 2) hs α
    rw [hsplit, h_prefix, h_last, dpRecPStar_succ_succ]
    by_cases hmem : α ∈ Set.Icc (l ⟨m + 1, hs⟩) (u ⟨m + 1, hs⟩)
    · rw [omegaTerm_of_mem hmem, ← EReal.coe_add]
      set c : ℝ := (1 / 2 : ℝ) * (α - z ⟨m + 1, hs⟩) ^ 2 +
        (if α = 0 then (0 : ℝ) else lam2)
      set A := dpRecPStar lam1 lam2 l u z (m + 1) hm_le α
      set B := (⨅ α' : ℝ, dpRecPStar lam1 lam2 l u z (m + 1) hm_le α') + (lam1 : EReal)
      have hmin_add : min (A + (c : EReal)) (B + (c : EReal)) = min A B + (c : EReal) := by
        rcases le_total A B with hAB | hBA
        · rw [min_eq_left hAB, min_eq_left (add_le_add_left hAB _)]
        · rw [min_eq_right hBA, min_eq_right (add_le_add_left hBA _)]
      rw [hmin_add, add_assoc, ← EReal.coe_add]
    · rw [omegaTerm_of_notMem hmem, EReal.coe_add_top]
      have hA : dpRecPStar lam1 lam2 l u z (m + 1) hm_le α ≠ ⊥ := by
        rw [← ih hm_le α]; exact dpPStar_ne_bot hlam1 hlam2 hlu hm_le α
      have hB : ((⨅ α' : ℝ, dpRecPStar lam1 lam2 l u z (m + 1) hm_le α') + (lam1 : EReal)) ≠ ⊥ := by
        rw [← hH_eq]
        exact EReal.add_ne_bot_iff.mpr
          ⟨(dpH_ne_bot_ne_top hlam1 hlam2 hlu hm_le (z := z)).1, EReal.coe_ne_bot _⟩
      have hmin_ne : min (dpRecPStar lam1 lam2 l u z (m + 1) hm_le α)
          ((⨅ α' : ℝ, dpRecPStar lam1 lam2 l u z (m + 1) hm_le α') + (lam1 : EReal)) ≠ ⊥ := by
        simp [hA, hB]
      rw [EReal.add_top_of_ne_bot hA, EReal.add_top_of_ne_bot hB, min_self, add_assoc,
        EReal.coe_add_top, EReal.add_top_of_ne_bot hmin_ne]

/-- Active index partition `R_s^i` from Proposition 3.1(ii). -/
noncomputable def dpPartition {n : ℕ} (lam1 lam2 : ℝ) (l u z : EuclideanSpace ℝ (Fin n)) :
    (s : ℕ) → s ≤ n → ℕ → Set ℝ
  | 0, _, _ => ∅
  | 1, _, i => if i = 0 then Set.univ else ∅
  | s + 2, hs, i =>
    let Rtop : Set ℝ :=
      {α | (⨅ α' : ℝ, dpRecPStar lam1 lam2 l u z (s + 1) (Nat.le_of_succ_le hs) α') +
        (lam1 : EReal) ≤ dpRecPStar lam1 lam2 l u z (s + 1) (Nat.le_of_succ_le hs) α}
    if i = s + 1 then Rtop
    else if i < s + 1 then dpPartition lam1 lam2 l u z (s + 1) (Nat.le_of_succ_le hs) i ∩ Rtopᶜ
    else ∅

/-- Base case `R_1^0 = Set.univ`. -/
@[simp]
theorem dpPartition_one_zero {n : ℕ} (lam1 lam2 : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    (hs : 1 ≤ n) :
    dpPartition lam1 lam2 l u z 1 hs 0 = Set.univ := by rfl

/-- Recursive top set `R_{s+2}^{s+1}`. -/
theorem dpPartition_succ_self {n : ℕ} (lam1 lam2 : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    (s : ℕ) (hs : s + 2 ≤ n) :
    dpPartition lam1 lam2 l u z (s + 2) hs (s + 1) =
      {α | (⨅ α' : ℝ, dpRecPStar lam1 lam2 l u z (s + 1) (Nat.le_of_succ_le hs) α') +
        (lam1 : EReal) ≤ dpRecPStar lam1 lam2 l u z (s + 1) (Nat.le_of_succ_le hs) α} := by
  change (if s + 1 = s + 1 then _ else _) = _; exact ite_eq_left rfl

/-- Recursive lower set `R_{s+2}^i` for `i < s + 1`. -/
theorem dpPartition_succ_of_lt {n : ℕ} (lam1 lam2 : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    {s i : ℕ} (hs : s + 2 ≤ n) (hi : i < s + 1) :
    dpPartition lam1 lam2 l u z (s + 2) hs i =
      dpPartition lam1 lam2 l u z (s + 1) (Nat.le_of_succ_le hs) i ∩
        (dpPartition lam1 lam2 l u z (s + 2) hs (s + 1))ᶜ := by
  change (if i = s + 1 then _ else if i < s + 1 then _ else ∅) = _
  rw [ite_eq_right (Nat.ne_of_lt hi), ite_eq_left hi, dpPartition_succ_self]

/-- Proposition 3.1(ii)(a): the sets `R_s^i` cover `ℝ`. -/
theorem dpPartition_iUnion {n : ℕ} (lam1 lam2 : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n) :
    (⋃ i : Fin s, dpPartition lam1 lam2 l u z s hs i.1) = Set.univ := by
  induction s, hs1 using Nat.le_induction with
  | base =>
    ext α; simp only [mem_iUnion, mem_univ, iff_true]; exact ⟨(0 : Fin 1), by simp⟩
  | succ k hk ih =>
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    rw [Nat.succ_eq_add_one] at hm; subst hm
    have hm_le : m + 1 ≤ n := Nat.le_of_succ_le hs
    ext α; simp only [mem_iUnion, mem_univ, iff_true]
    by_cases htop : α ∈ dpPartition lam1 lam2 l u z (m + 2) hs (m + 1)
    · exact ⟨⟨m + 1, Nat.lt_succ_self (m + 1)⟩, htop⟩
    · have hα_prev : α ∈ ⋃ i : Fin (m + 1), dpPartition lam1 lam2 l u z (m + 1) hm_le i.1 := by
        rw [ih hm_le]; trivial
      obtain ⟨i, hi⟩ := mem_iUnion.mp hα_prev
      refine ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, ?_⟩
      change α ∈ dpPartition lam1 lam2 l u z (m + 2) hs i.1
      rw [dpPartition_succ_of_lt lam1 lam2 l u z hs i.2]; exact ⟨hi, htop⟩

/-- Proposition 3.1(ii)(a): the sets `R_s^i` are pairwise disjoint for `i ∈ Fin s`. -/
theorem dpPartition_pairwiseDisjoint {n : ℕ} (lam1 lam2 : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n) :
    Pairwise (fun i j : Fin s ↦
      Disjoint (dpPartition lam1 lam2 l u z s hs i.1)
        (dpPartition lam1 lam2 l u z s hs j.1)) := by
  induction s, hs1 using Nat.le_induction with
  | base => intro i j hij; exact absurd (Subsingleton.elim i j) hij
  | succ k hk ih =>
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    rw [Nat.succ_eq_add_one] at hm; subst hm
    have hm_le : m + 1 ≤ n := Nat.le_of_succ_le hs
    have hprev := ih hm_le
    intro i j hij; rw [Set.disjoint_iff]; intro α ⟨hαi, hαj⟩
    by_cases hi : i.1 = m + 1 <;> by_cases hj : j.1 = m + 1
    · exact hij (Fin.ext (hi.trans hj.symm))
    · rw [hi] at hαi
      have hj_lt : j.1 < m + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) hj
      rw [dpPartition_succ_of_lt lam1 lam2 l u z hs hj_lt] at hαj
      exact hαj.2 hαi
    · rw [hj] at hαj
      have hi_lt : i.1 < m + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) hi
      rw [dpPartition_succ_of_lt lam1 lam2 l u z hs hi_lt] at hαi
      exact hαi.2 hαj
    · have hi_lt : i.1 < m + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) hi
      have hj_lt : j.1 < m + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) hj
      rw [dpPartition_succ_of_lt lam1 lam2 l u z hs hi_lt] at hαi
      rw [dpPartition_succ_of_lt lam1 lam2 l u z hs hj_lt] at hαj
      have hij' : (⟨i.1, hi_lt⟩ : Fin (m + 1)) ≠ ⟨j.1, hj_lt⟩ := fun h ↦
        hij (Fin.ext (by simpa using congrArg Fin.val h))
      exact (Set.disjoint_iff.mp (hprev hij')) ⟨hαi.1, hαj.1⟩

/-- Proposition 3.1(ii)(b): for `α ∈ R_s^i`, `P_s^*(α) = P_s(i, α)`. -/
theorem dpPStar_eq_dpP_on_dpPartition {n : ℕ} {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1)
    (hlam2 : 0 ≤ lam2) {l u z : EuclideanSpace ℝ (Fin n)} (hlu : ∀ j, l j ≤ u j)
    {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n) (i : Fin s) {α : ℝ}
    (hα : α ∈ dpPartition lam1 lam2 l u z s hs i.1) :
    dpPStar lam1 lam2 l u z s hs α =
      dpP lam1 lam2 l u z s hs i.1 (i.2.le.trans hs) α := by
  induction s, hs1 using Nat.le_induction with
  | base =>
    have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    rw [dpPStar_def]
    exact le_antisymm (iInf_le _ (0 : Fin 1))
      (le_iInf fun j ↦ by have hj0 : j = 0 := Fin.eq_zero j; subst hj0; exact le_rfl)
  | succ k hk ih =>
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    rw [Nat.succ_eq_add_one] at hm; subst hm
    have hm_le : m + 1 ≤ n := Nat.le_of_succ_le hs
    rw [dpRecPStar_eq_dpPStar hlam1 hlam2 hlu (by omega) hs α, dpRecPStar_succ_succ]
    have hH_eq : dpH lam1 lam2 l u z (m + 1) hm_le =
        ⨅ α' : ℝ, dpRecPStar lam1 lam2 l u z (m + 1) hm_le α' := by
      rw [← iInf_dpPStar_eq_dpH hlam1 hlam2 hlu hk hm_le]
      exact iInf_congr fun α' ↦ dpRecPStar_eq_dpPStar hlam1 hlam2 hlu hk hm_le α'
    by_cases hi : i.1 = m + 1
    · simp only [hi] at hα ⊢
      rw [dpPartition_succ_self] at hα
      rw [min_eq_right hα, ← hH_eq, add_assoc]
      exact (dpP_succ_self lam1 lam2 l u z hs α).symm
    · have hi_lt : i.1 < m + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) hi
      rw [dpPartition_succ_of_lt lam1 lam2 l u z hs hi_lt] at hα
      have hlt : dpRecPStar lam1 lam2 l u z (m + 1) hm_le α <
          (⨅ α' : ℝ, dpRecPStar lam1 lam2 l u z (m + 1) hm_le α') + (lam1 : EReal) := by
        rw [dpPartition_succ_self] at hα; exact lt_of_not_ge hα.2
      rw [min_eq_left hlt.le, ← dpRecPStar_eq_dpPStar hlam1 hlam2 hlu hk hm_le α,
        ih hm_le ⟨i.1, hi_lt⟩ hα.1, add_assoc]
      exact (dpP_succ_of_le lam1 lam2 l u z hs hi_lt.le α).symm

end Proposition31

/-! ### 4. Algorithm 1: Exact DP Backtracking Solution -/

section Algorithm1

/-- Attainment of the global minimum of `dpRecPStar` on `ℝ` for `1 ≤ s ≤ n`. -/
theorem exists_isMinOn_dpRecPStar {n : ℕ} {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    {l u z : EuclideanSpace ℝ (Fin n)} (hlu : ∀ j, l j ≤ u j)
    {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n) :
    ∃ αStar : ℝ, IsMinOn (dpRecPStar lam1 lam2 l u z s hs) Set.univ αStar := by
  obtain ⟨iStar, αStar, hEq⟩ := exists_dpP_eq_dpH hlam1 hlam2 hlu hs1 hs (z := z)
  refine ⟨αStar, isMinOn_univ_iff.mpr fun α ↦ ?_⟩
  rw [← dpRecPStar_eq_dpPStar hlam1 hlam2 hlu hs1 hs αStar,
    ← dpRecPStar_eq_dpPStar hlam1 hlam2 hlu hs1 hs α]
  have hle : dpPStar lam1 lam2 l u z s hs αStar ≤ dpH lam1 lam2 l u z s hs := by
    rw [dpPStar_def, ← hEq]; exact iInf_le _ iStar
  have hle2 : dpH lam1 lam2 l u z s hs ≤ dpPStar lam1 lam2 l u z s hs α := by
    rw [← iInf_dpPStar_eq_dpH hlam1 hlam2 hlu hs1 hs]; exact iInf_le _ α
  exact hle.trans hle2

/-- Prefix backtracking reconstruction for Algorithm 1 (`pruning`). -/
noncomputable def dpAlg1Prefix {n : ℕ} (lam1 lam2 : ℝ) (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (l u z : EuclideanSpace ℝ (Fin n)) (hlu : ∀ j, l j ≤ u j) :
    (s : ℕ) → s ≤ n → EuclideanSpace ℝ (Fin s)
  | 0, _ => 0
  | s + 1, hs =>
    let αStar := Classical.choose
      (exists_isMinOn_dpRecPStar hlam1 hlam2 hlu (Nat.succ_pos s) hs (z := z))
    let iStar := Classical.choose (mem_iUnion.mp
      ((dpPartition_iUnion lam1 lam2 l u z (Nat.succ_pos s) hs).symm ▸ mem_univ αStar))
    let vStar := dpAlg1Prefix lam1 lam2 hlam1 hlam2 l u z hlu iStar.1 (iStar.2.le.trans hs)
    dpConcat iStar.1 iStar.2.le vStar αStar
termination_by s _ => s
decreasing_by exact iStar.2

/-- Optimality of `dpAlg1Prefix` for `dpPrefixObj` on `1 ≤ s ≤ n`. -/
theorem dpAlg1Prefix_isMinOn {n : ℕ} {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    {l u z : EuclideanSpace ℝ (Fin n)} (hlu : ∀ j, l j ≤ u j) :
    ∀ s : ℕ, 1 ≤ s → ∀ hs : s ≤ n,
      IsMinOn (dpPrefixObj lam1 lam2 l u z s hs) Set.univ
        (dpAlg1Prefix lam1 lam2 hlam1 hlam2 l u z hlu s hs) := by
  intro s; induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs1 hs
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs1)
    let hex := exists_isMinOn_dpRecPStar hlam1 hlam2 hlu (Nat.succ_pos k) hs (z := z)
    let αStar := Classical.choose hex
    have hαStar_min : IsMinOn (dpRecPStar lam1 lam2 l u z (k + 1) hs) Set.univ αStar :=
      Classical.choose_spec hex
    let hpart := mem_iUnion.mp
      ((dpPartition_iUnion lam1 lam2 l u z (Nat.succ_pos k) hs).symm ▸ mem_univ αStar)
    let iStar : Fin (k + 1) := Classical.choose hpart
    have hiStar_mem : αStar ∈ dpPartition lam1 lam2 l u z (k + 1) hs iStar.1 :=
      Classical.choose_spec hpart
    have hminP : ∀ (i : Fin (k + 1)) (α : ℝ),
        dpP lam1 lam2 l u z (k + 1) hs iStar.1 (iStar.2.le.trans hs) αStar ≤
          dpP lam1 lam2 l u z (k + 1) hs i.1 (i.2.le.trans hs) α := fun i α ↦ by
      rw [← dpPStar_eq_dpP_on_dpPartition hlam1 hlam2 hlu (Nat.succ_pos k) hs iStar hiStar_mem,
        dpRecPStar_eq_dpPStar hlam1 hlam2 hlu (Nat.succ_pos k) hs αStar]
      calc dpRecPStar lam1 lam2 l u z (k + 1) hs αStar
          ≤ dpRecPStar lam1 lam2 l u z (k + 1) hs α := hαStar_min (mem_univ α)
        _ = dpPStar lam1 lam2 l u z (k + 1) hs α :=
            (dpRecPStar_eq_dpPStar hlam1 hlam2 hlu (Nat.succ_pos k) hs α).symm
        _ ≤ dpP lam1 lam2 l u z (k + 1) hs i.1 (i.2.le.trans hs) α := by
            rw [dpPStar_def]; exact iInf_le _ i
    have hvStar := dp_concat_isMinOn hlam1 hlam2 hlu (Nat.succ_pos k) hs hminP
      (vStar := dpAlg1Prefix lam1 lam2 hlam1 hlam2 l u z hlu iStar.1 (iStar.2.le.trans hs))
      fun hi0 ↦ ih iStar.1 iStar.2 hi0 (iStar.2.le.trans hs)
    change IsMinOn (dpPrefixObj lam1 lam2 l u z (k + 1) hs) Set.univ
      (dpAlg1Prefix lam1 lam2 hlam1 hlam2 l u z hlu (k + 1) hs) at *
    rwa [dpAlg1Prefix]

/-- Full-dimension exact DP solution produced by Algorithm 1. -/
noncomputable def dpAlg1 {n : ℕ} (lam1 lam2 : ℝ) (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (l u z : EuclideanSpace ℝ (Fin n)) (hlu : ∀ j, l j ≤ u j) :
    EuclideanSpace ℝ (Fin n) :=
  dpAlg1Prefix lam1 lam2 hlam1 hlam2 l u z hlu n le_rfl

/-- Definitional unfolding of `dpAlg1`. -/
theorem dpAlg1_def {n : ℕ} (lam1 lam2 : ℝ) (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (l u z : EuclideanSpace ℝ (Fin n)) (hlu : ∀ j, l j ≤ u j) :
    dpAlg1 lam1 lam2 hlam1 hlam2 l u z hlu =
      dpAlg1Prefix lam1 lam2 hlam1 hlam2 l u z hlu n le_rfl := by rfl

/-- Algorithm 1 produces a global minimizer of `dpFullObj`. -/
theorem dpAlg1_isMinOn_dpFullObj {n : ℕ} {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    {l u z : EuclideanSpace ℝ (Fin n)} (hlu : ∀ j, l j ≤ u j) :
    IsMinOn (dpFullObj lam1 lam2 l u z) Set.univ (dpAlg1 lam1 lam2 hlam1 hlam2 l u z hlu) := by
  rw [isMinOn_univ_iff]; intro x
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [Subsingleton.elim (dpAlg1 lam1 lam2 hlam1 hlam2 l u z hlu) x]
  · rw [← dpPrefixObj_n_eq_dpFullObj, ← dpPrefixObj_n_eq_dpFullObj]
    exact dpAlg1Prefix_isMinOn hlam1 hlam2 hlu n (Nat.pos_of_ne_zero hn0) le_rfl (mem_univ x)

/-- Algorithm 1 computes a point in `proxMap (regFun (fusedDiffMat n) lam1 lam2 l u) μ⁻¹ z`. -/
theorem dpAlg1_mem_proxMap {n : ℕ} {lam1 lam2 μ : ℝ} (hμ : 0 < μ)
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    {l u z : EuclideanSpace ℝ (Fin n)} (hlu : ∀ j, l j ≤ u j) :
    dpAlg1 (μ⁻¹ * lam1) (μ⁻¹ * lam2) (mul_nonneg (inv_nonneg.mpr hμ.le) hlam1)
      (mul_nonneg (inv_nonneg.mpr hμ.le) hlam2) l u z hlu ∈
      proxMap (regFun (fusedDiffMat n) lam1 lam2 l u) μ⁻¹ z :=
  (mem_proxMap_fused_iff_isMinOn hμ).mpr
    (dpAlg1_isMinOn_dpFullObj (mul_nonneg (inv_nonneg.mpr hμ.le) hlam1)
      (mul_nonneg (inv_nonneg.mpr hμ.le) hlam2) hlu)

end Algorithm1

/-! ### 5. Lemma 3.4: Piecewise Linear-Quadratic Piece Complexity of `P_s^*` -/

section Lemma34

private lemma dpP_quad_eq_of_ne_zero {n : ℕ} {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    {l u z : EuclideanSpace ℝ (Fin n)} (hlu : ∀ j, l j ≤ u j)
    {s : ℕ} (hs : s ≤ n) {i : ℕ} (hi : i < s) {α : ℝ} (hα0 : α ≠ 0)
    (hmem : ∀ j ∈ Finset.Ico i s, ∀ hj : j < n, α ∈ Set.Icc (l ⟨j, hj⟩) (u ⟨j, hj⟩)) :
    let a := (1 / 2 : ℝ) * ((s - i : ℕ) : ℝ)
    let b := - ∑ j ∈ Finset.Ico i s, if h : j < n then z ⟨j, h⟩ else 0
    let c := (dpH lam1 lam2 l u z i (hi.le.trans hs)).toReal +
      (1 / 2 : ℝ) * (∑ j ∈ Finset.Ico i s, if h : j < n then (z ⟨j, h⟩) ^ 2 else 0) +
      lam1 + ((s - i : ℕ) : ℝ) * lam2
    dpP lam1 lam2 l u z s hs i (hi.le.trans hs) α = ((a * α ^ 2 + b * α + c : ℝ) : EReal) := by
  intro a b c
  rw [dpP_eq_of_lt hlam1 hlam2 hlu hs hi α hmem, ite_eq_right hα0, EReal.coe_eq_coe_iff]
  have hsum_sq : (∑ j ∈ Finset.Ico i s, if h : j < n then (α - z ⟨j, h⟩) ^ 2 else 0) =
      ((s - i : ℕ) : ℝ) * α ^ 2 -
        2 * α * (∑ j ∈ Finset.Ico i s, if h : j < n then z ⟨j, h⟩ else 0) +
        (∑ j ∈ Finset.Ico i s, if h : j < n then (z ⟨j, h⟩) ^ 2 else 0) := by
    have hcongr : ∀ j ∈ Finset.Ico i s, (if h : j < n then (α - z ⟨j, h⟩) ^ 2 else 0) =
        α ^ 2 - 2 * α * (if h : j < n then z ⟨j, h⟩ else 0) +
          (if h : j < n then (z ⟨j, h⟩) ^ 2 else 0) := fun j hj ↦ by
      have hjn := Nat.lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hs
      rw [dite_eq_left hjn, dite_eq_left hjn, dite_eq_left hjn]; ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hsum_sq]; dsimp [a, b, c]; ring

/-- Lemma 3.4 (sharp `4 * s` bound): for `1 ≤ s ≤ n`, the finite domain `{α | dpRecPStar s α ≠ ⊤}`
partitions into `k ≤ 4 * s` pairwise disjoint `OrdConnected` intervals on each of which
`dpRecPStar s` is an explicit real quadratic polynomial. -/
theorem dpRecPStar_pieces_le {n : ℕ} {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    {l u z : EuclideanSpace ℝ (Fin n)} (hlu : ∀ j, l j ≤ u j)
    {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n) :
    ∃ (k : ℕ) (P : Fin k → Set ℝ) (a b c : Fin k → ℝ),
      k ≤ 4 * s ∧
      (∀ p, (P p).OrdConnected) ∧
      Pairwise (fun p q ↦ Disjoint (P p) (P q)) ∧
      (⋃ p, P p) = {α : ℝ | dpRecPStar lam1 lam2 l u z s hs α ≠ ⊤} ∧
      (∀ p, ∀ α ∈ P p, dpRecPStar lam1 lam2 l u z s hs α =
        ((a p * α ^ 2 + b p * α + c p : ℝ) : EReal)) := by
  let D : Fin s → Set ℝ := fun i ↦
    {α : ℝ | ∀ j ∈ Finset.Ico i.1 s, ∀ hj : j < n, α ∈ Set.Icc (l ⟨j, hj⟩) (u ⟨j, hj⟩)}
  have hD_ord : ∀ i, (D i).OrdConnected := fun i ↦
    ⟨fun _ hx _ hy _ hz j hj hjn ↦ Set.ordConnected_Icc.out (hx j hj hjn) (hy j hj hjn) hz⟩
  have hD_mono : ∀ ⦃i j : Fin s⦄, i ≤ j → D i ⊆ D j := fun _ _ hij _ hα k hk hkn ↦
    hα k (Finset.Ico_subset_Ico_left (Fin.val_le_of_le hij) hk) hkn
  let Dom : Set ℝ := {α : ℝ | dpRecPStar lam1 lam2 l u z s hs α ≠ ⊤}
  let iLast : Fin s := ⟨s - 1, Nat.sub_lt hs1 Nat.zero_lt_one⟩
  have hDom_eq : Dom = D iLast := by
    ext α
    simp only [Dom, mem_ofPred_eq, ne_eq, ← dpRecPStar_eq_dpPStar hlam1 hlam2 hlu hs1 hs α,
      dpPStar_def]
    constructor
    · intro hne
      have hex : ∃ i : Fin s, dpP lam1 lam2 l u z s hs i.1 (i.2.le.trans hs) α ≠ ⊤ := by
        by_contra hall; push Not at hall
        exact hne (eq_top_iff.mpr (le_iInf fun i ↦ (hall i).ge))
      obtain ⟨i, hi⟩ := hex
      have hiD : α ∈ D i := by
        by_contra hnot; simp only [D, mem_ofPred_eq, not_forall] at hnot
        obtain ⟨j, hj, hjn, hαj⟩ := hnot
        exact hi (dpP_eq_top_of_notMem hlam1 hlam2 hlu hs (i.2.le.trans hs) α ⟨j, hj, hjn, hαj⟩)
      exact hD_mono (Nat.le_pred_of_lt i.2) hiD
    · intro hmem htop
      have hle : dpP lam1 lam2 l u z s hs iLast.1 (iLast.2.le.trans hs) α = ⊤ :=
        eq_top_iff.mpr (htop ▸ iInf_le _ iLast)
      rw [dpP_eq_of_lt hlam1 hlam2 hlu hs iLast.2 α hmem] at hle
      exact EReal.coe_ne_top _ hle
  let a_dp : Fin s → ℝ := fun i ↦ (1 / 2 : ℝ) * ((s - i.1 : ℕ) : ℝ)
  let b_dp : Fin s → ℝ := fun i ↦ - ∑ j ∈ Finset.Ico i.1 s, if h : j < n then z ⟨j, h⟩ else 0
  let c_dp : Fin s → ℝ := fun i ↦
    (dpH lam1 lam2 l u z i.1 (i.2.le.trans hs)).toReal +
      (1 / 2 : ℝ) * (∑ j ∈ Finset.Ico i.1 s, if h : j < n then (z ⟨j, h⟩) ^ 2 else 0) +
      lam1 + ((s - i.1 : ℕ) : ℝ) * lam2
  have ha_strict : ∀ ⦃i j : Fin s⦄, i < j → a_dp j < a_dp i := fun i j hij ↦ by
    dsimp [a_dp]
    have hlt : ((s - j.1 : ℕ) : ℝ) < ((s - i.1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_lt_sub_left i.2 hij
    linarith
  let f : Fin s → ℝ → EReal := fun i α ↦ dpP lam1 lam2 l u z s hs i.1 (i.2.le.trans hs) α
  have hf_eq : ∀ {α : ℝ}, (⨅ i : Fin s, f i α) = dpRecPStar lam1 lam2 l u z s hs α := fun {α} ↦ by
    rw [← dpRecPStar_eq_dpPStar hlam1 hlam2 hlu hs1 hs α, dpPStar_def]
  obtain ⟨k, P, a, b, c, hk, hP_ord, hP_disj, hP_uni, hP_val⟩ :=
    ordConnected_quad_min_pieces_split_zero_le hs1 Dom (hDom_eq ▸ hD_ord iLast) D hD_ord hD_mono
      (fun α hα ↦ mem_iUnion.mpr ⟨iLast, hDom_eq ▸ hα⟩) a_dp b_dp c_dp ha_strict f
      (fun i α ⟨_, hiD⟩ hα0 ↦ dpP_quad_eq_of_ne_zero hlam1 hlam2 hlu hs i.2 hα0 hiD)
      (fun i α hα ↦ by
        have hnot := hα.2; simp only [D, mem_ofPred_eq, not_forall] at hnot
        obtain ⟨j, hj, hjn, hαj⟩ := hnot
        exact dpP_eq_top_of_notMem hlam1 hlam2 hlu hs (i.2.le.trans hs) α ⟨j, hj, hjn, hαj⟩)
      (fun h0 ↦ by
        rw [hf_eq]; refine ⟨?_, h0⟩
        rw [← dpRecPStar_eq_dpPStar hlam1 hlam2 hlu hs1 hs 0]
        exact dpPStar_ne_bot hlam1 hlam2 hlu hs 0)
  simp_rw [hf_eq] at hP_val
  exact ⟨k, P, a, b, c, hk, hP_ord, hP_disj, hP_uni, hP_val⟩

/-- Lemma 3.4 (asymptotic form): `dpRecPStar ... s` has at most `O(s^{1+o(1)})` and
`O(s exp(c √(log(3 s))))` quadratic pieces with uniform constants independent of `s`. -/
theorem dpRecPStar_pieces_asymptotic :
    (∀ ε : ℝ, 0 < ε → ∃ C > (0 : ℝ),
      ∀ {n : ℕ} {lam1 lam2 : ℝ}, 0 ≤ lam1 → 0 ≤ lam2 →
        ∀ {l u z : EuclideanSpace ℝ (Fin n)}, (∀ j, l j ≤ u j) →
        ∀ {s : ℕ}, 1 ≤ s → ∀ (hs : s ≤ n),
          ∃ (k : ℕ) (P : Fin k → Set ℝ) (a b c : Fin k → ℝ),
            (k : ℝ) ≤ C * (s : ℝ) ^ (1 + ε) ∧
            (∀ p, (P p).OrdConnected) ∧
            Pairwise (fun p q ↦ Disjoint (P p) (P q)) ∧
            (⋃ p, P p) = {α : ℝ | dpRecPStar lam1 lam2 l u z s hs α ≠ ⊤} ∧
            (∀ p, ∀ α ∈ P p, dpRecPStar lam1 lam2 l u z s hs α =
              ((a p * α ^ 2 + b p * α + c p : ℝ) : EReal))) ∧
    (∃ C > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ {n : ℕ} {lam1 lam2 : ℝ}, 0 ≤ lam1 → 0 ≤ lam2 →
        ∀ {l u z : EuclideanSpace ℝ (Fin n)}, (∀ j, l j ≤ u j) →
        ∀ {s : ℕ}, 1 ≤ s → ∀ (hs : s ≤ n),
          ∃ (k : ℕ) (P : Fin k → Set ℝ) (a b c_coef : Fin k → ℝ),
            (k : ℝ) ≤ C * (s : ℝ) * Real.exp (c * Real.sqrt (Real.log (3 * (s : ℝ)))) ∧
            (∀ p, (P p).OrdConnected) ∧
            Pairwise (fun p q ↦ Disjoint (P p) (P q)) ∧
            (⋃ p, P p) = {α : ℝ | dpRecPStar lam1 lam2 l u z s hs α ≠ ⊤} ∧
            (∀ p, ∀ α ∈ P p, dpRecPStar lam1 lam2 l u z s hs α =
              ((a p * α ^ 2 + b p * α + c_coef p : ℝ) : EReal))) := by
  refine ⟨fun ε hε ↦ ⟨4, by norm_num, ?_⟩, ⟨4, by norm_num, 1, by norm_num, ?_⟩⟩
  · intro n lam1 lam2 hlam1 hlam2 l u z hlu s hs1 hs
    obtain ⟨k, P, a, b, c, hk, h1, h2, h3, h4⟩ := dpRecPStar_pieces_le hlam1 hlam2 hlu hs1 hs
    have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    have hrpow : (s : ℝ) ≤ (s : ℝ) ^ (1 + ε) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hs_ge1 (show (1 : ℝ) ≤ 1 + ε by linarith)
    have hk_real : (k : ℝ) ≤ 4 * (s : ℝ) := by exact_mod_cast hk
    exact ⟨k, P, a, b, c, hk_real.trans (by nlinarith), h1, h2, h3, h4⟩
  · intro n lam1 lam2 hlam1 hlam2 l u z hlu s hs1 hs
    obtain ⟨k, P, a, b, c, hk, h1, h2, h3, h4⟩ := dpRecPStar_pieces_le hlam1 hlam2 hlu hs1 hs
    have hexp : (1 : ℝ) ≤ Real.exp (1 * Real.sqrt (Real.log (3 * (s : ℝ)))) :=
      Real.one_le_exp (mul_nonneg zero_le_one (Real.sqrt_nonneg _))
    have hk_real : (k : ℝ) ≤ 4 * (s : ℝ) := by exact_mod_cast hk
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
    exact ⟨k, P, a, b, c, hk_real.trans (by nlinarith), h1, h2, h3, h4⟩

end Lemma34

end Papers.arxiv_2312_15718
