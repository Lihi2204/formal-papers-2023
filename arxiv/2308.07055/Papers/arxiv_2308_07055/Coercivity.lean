module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Yu. Panov, "On solutions of an
   ill-posed Stefan problem", arXiv:2308.07055, https://arxiv.org/abs/2308.07055. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07055.VariationalEnergy

import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Coercivity of the Variational Energy and Existence of Self-Similar Solutions

This module formalizes Section 2 of Evgeny Yu. Panov, *"On solutions of an ill-posed Stefan
problem"* (`arXiv:2308.07055`), establishing sharp necessary and sufficient conditions for the
coercivity of `stefanEnergy P` on `stefanDomain n` and proving the existence of a self-similar
increasing classical solution:

1. **Coercivity conditions and sublevel sets `Ω_c`**:
   `upperCoercivitySum P j` (`S^j`), `lowerCoercivitySum P j` (`S_j`), `CoercivityCond P`, and
   `sublevelSet P c = {ξ ∈ stefanDomain n | stefanEnergy P ξ ≤ c}`.
2. **Boundedness characterization (`Lemma 1`)**:
   `bounded_sublevelSet_iff` (and `exists_isBounded_sublevelSet_iff`) proves that
   `Bornology.IsBounded (sublevelSet P c)` holds for every (or some) `c : ℝ` if and only if
   `CoercivityCond P` holds.
3. **Compactness and energy minimization (`Theorem 1`)**:
   `isCompact_sublevelSet_iff` and `exists_isMinOn_stefanEnergy` prove that `sublevelSet P c` is
   compact for every `c : ℝ` if and only if `CoercivityCond P` holds, and that `stefanEnergy P`
   attains its global minimum on `stefanDomain n`.
4. **Existence of self-similar Stefan solutions (`Theorem 2`)**:
   `exists_classical_selfSimilar_stefanSolution` proves that under `CoercivityCond P` there
   exists `ξ₀ ∈ stefanDomain n` solving `StefanFreeBoundaryEq P ξ₀`, yielding a classical
   increasing self-similar solution of,,.

## Main declarations

* `Papers.arxiv_2308_07055.upperCoercivitySum`: `S^j`.
* `Papers.arxiv_2308_07055.lowerCoercivitySum`: `S_j`.
* `Papers.arxiv_2308_07055.CoercivityCond`: joint condition `∀ j, 0 ≤ S^j ∧ 0 ≤ S_j`.
* `Papers.arxiv_2308_07055.sublevelSet`: sublevel set `Ω_c = {ξ ∈ Ω | E(ξ) ≤ c}`.
* `Papers.arxiv_2308_07055.bounded_sublevelSet_iff`,
  `Papers.arxiv_2308_07055.exists_isBounded_sublevelSet_iff`: `Lemma 1`.
* `Papers.arxiv_2308_07055.isCompact_sublevelSet_iff`,
  `Papers.arxiv_2308_07055.exists_isMinOn_stefanEnergy`: `Theorem 1`.
* `Papers.arxiv_2308_07055.exists_freeBoundaryEq_of_coercivity`,
  `Papers.arxiv_2308_07055.exists_classical_selfSimilar_stefanSolution`:
  `Theorem 2`.

## Source correspondence (`main.tex`, `arXiv:2308.07055`)

* Section 2: `upperCoercivitySum`, `lowerCoercivitySum`,
  `CoercivityCond`, `sublevelSet`.
* Section 2, `Lemma 1`: `bounded_sublevelSet_iff`,
  `exists_isBounded_sublevelSet_iff`.
* Section 2, `Theorem 1`: `isCompact_sublevelSet_iff`,
  `exists_isMinOn_stefanEnergy`.
* Section 2, `Theorem 2`: `exists_classical_selfSimilar_stefanSolution`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2308_07055

open Filter Set
open scoped InnerProductSpace Topology

/-! ### Coercivity sums and sublevel sets -/

/-- Upper coercivity sum `S^{j+1} = ∑_{i=0}^j [κ_i (u_{i+1} - u_i) + d_i]` (`\label{coer1}` in
0-based indexing on `j : Fin n`). -/
def upperCoercivitySum {n : ℕ} (P : StefanParams n) (j : Fin n) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val ≤ j.val),
    (P.kappa i.castSucc * (P.u i.succ.castSucc - P.u i.castSucc.castSucc) + P.d i)

/-- Unfolding formula for `upperCoercivitySum`. -/
theorem upperCoercivitySum_def {n : ℕ} (P : StefanParams n) (j : Fin n) :
    upperCoercivitySum P j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val ≤ j.val),
        (P.kappa i.castSucc * (P.u i.succ.castSucc - P.u i.castSucc.castSucc) + P.d i) := rfl

/-- Lower coercivity sum `S_{j+1} = ∑_{i=j}^{n-1} [κ_{i+1} (u_{i+2} - u_{i+1}) + d_i]`
(`\label{coer2}` in 0-based indexing on `j : Fin n`). -/
def lowerCoercivitySum {n : ℕ} (P : StefanParams n) (j : Fin n) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ j.val ≤ i.val),
    (P.kappa i.succ * (P.u i.succ.succ - P.u i.succ.castSucc) + P.d i)

/-- Unfolding formula for `lowerCoercivitySum`. -/
theorem lowerCoercivitySum_def {n : ℕ} (P : StefanParams n) (j : Fin n) :
    lowerCoercivitySum P j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ j.val ≤ i.val),
        (P.kappa i.succ * (P.u i.succ.succ - P.u i.succ.castSucc) + P.d i) := rfl

/-- Combined coercivity conditions and:
`0 ≤ S^j` and `0 ≤ S_j` for every `j : Fin n`. -/
def CoercivityCond {n : ℕ} (P : StefanParams n) : Prop :=
  (∀ j : Fin n, 0 ≤ upperCoercivitySum P j) ∧ (∀ j : Fin n, 0 ≤ lowerCoercivitySum P j)

@[simp, grind =]
theorem coercivityCond_iff {n : ℕ} (P : StefanParams n) :
    CoercivityCond P ↔
      (∀ j : Fin n, 0 ≤ upperCoercivitySum P j) ∧
        (∀ j : Fin n, 0 ≤ lowerCoercivitySum P j) := Iff.rfl

/-- Energy sublevel set `Ω_c = {ξ ∈ stefanDomain n | stefanEnergy P ξ ≤ c}`. -/
def sublevelSet {n : ℕ} (P : StefanParams n) (c : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {ξ ∈ stefanDomain n | stefanEnergy P ξ ≤ c}

@[simp, grind =]
theorem mem_sublevelSet_iff {n : ℕ} {P : StefanParams n} {c : ℝ}
    {ξ : EuclideanSpace ℝ (Fin n)} :
    ξ ∈ sublevelSet P c ↔ ξ ∈ stefanDomain n ∧ stefanEnergy P ξ ≤ c := Iff.rfl

/-! ### Subsequence extraction and summation-by-parts helpers -/

private lemma exists_subseq_tendsto_atTop_atBot_or_nhds (f : ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (Tendsto (f ∘ φ) atTop atTop ∨ Tendsto (f ∘ φ) atTop atBot ∨
        ∃ L : ℝ, Tendsto (f ∘ φ) atTop (𝓝 L)) := by
  by_cases htop : ∀ B : ℝ, ∃ m : ℕ, B ≤ f m
  · have hstep : ∀ (N k : ℕ), ∃ m > N, (k : ℝ) ≤ f m := by
      intro N k
      let B : ℝ := max (k : ℝ) (1 + ∑ i ∈ Finset.range (N + 1), |f i|)
      obtain ⟨m, hm⟩ := htop B
      have hm_gt : N < m := by
        by_contra hle
        have hlt : m < N + 1 := Nat.lt_succ_of_le (not_lt.mp hle)
        have hle_sum : f m ≤ ∑ i ∈ Finset.range (N + 1), |f i| :=
          (le_abs_self _).trans
            (Finset.single_le_sum (fun i _ ↦ abs_nonneg (f i)) (Finset.mem_range.mpr hlt))
        linarith [le_max_right (k : ℝ) (1 + ∑ i ∈ Finset.range (N + 1), |f i|)]
      exact ⟨m, hm_gt, (le_max_left _ _).trans hm⟩
    choose next hnext_gt hnext_le using hstep
    let φ : ℕ → ℕ := Nat.rec (next 0 0) fun k prev ↦ next prev (k + 1)
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ hnext_gt (φ k) (k + 1)
    have hφ_ge : ∀ k : ℕ, (k : ℝ) ≤ f (φ k) := fun k ↦ by
      cases k with
      | zero => simpa [φ] using hnext_le 0 0
      | succ k => simpa [φ] using hnext_le (φ k) (k + 1)
    exact ⟨φ, hφ_mono, Or.inl (tendsto_atTop_mono hφ_ge tendsto_natCast_atTop_atTop)⟩
  · by_cases hbot : ∀ A : ℝ, ∃ m : ℕ, f m ≤ A
    · have hstep : ∀ (N k : ℕ), ∃ m > N, f m ≤ -(k : ℝ) := by
        intro N k
        let A : ℝ := min (-(k : ℝ)) (-1 - ∑ i ∈ Finset.range (N + 1), |f i|)
        obtain ⟨m, hm⟩ := hbot A
        have hm_gt : N < m := by
          by_contra hle
          have hlt : m < N + 1 := Nat.lt_succ_of_le (not_lt.mp hle)
          have hle_sum : -(∑ i ∈ Finset.range (N + 1), |f i|) ≤ f m := by
            have h1 : |f m| ≤ ∑ i ∈ Finset.range (N + 1), |f i| :=
              Finset.single_le_sum (fun i _ ↦ abs_nonneg (f i)) (Finset.mem_range.mpr hlt)
            linarith [(abs_le.mp h1).1]
          linarith [min_le_right (-(k : ℝ)) (-1 - ∑ i ∈ Finset.range (N + 1), |f i|)]
        exact ⟨m, hm_gt, hm.trans (min_le_left _ _)⟩
      choose next hnext_gt hnext_le using hstep
      let φ : ℕ → ℕ := Nat.rec (next 0 0) fun k prev ↦ next prev (k + 1)
      have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ hnext_gt (φ k) (k + 1)
      have hφ_le : ∀ k : ℕ, f (φ k) ≤ -(k : ℝ) := fun k ↦ by
        cases k with
        | zero => simpa [φ] using hnext_le 0 0
        | succ k => simpa [φ] using hnext_le (φ k) (k + 1)
      have hbot_lim : Tendsto (fun k : ℕ ↦ -(k : ℝ)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
      exact ⟨φ, hφ_mono, Or.inr (Or.inl (tendsto_atBot_mono hφ_le hbot_lim))⟩
    · push Not at htop hbot
      obtain ⟨B, hB⟩ := htop
      obtain ⟨A, hA⟩ := hbot
      have hmem : ∀ m : ℕ, f m ∈ Set.Icc A B := fun m ↦ ⟨(hA m).le, (hB m).le⟩
      obtain ⟨L, _, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hmem
      exact ⟨φ, hφ_mono, Or.inr (Or.inr ⟨L, hφ_lim⟩)⟩

private lemma exists_subseq_all_coords {n : ℕ} (ξ : ℕ → EuclideanSpace ℝ (Fin n)) :
    ∀ k : ℕ, k ≤ n → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ j : Fin n, j.val < k →
        Tendsto (fun m ↦ (ξ (φ m)).ofLp j) atTop atTop ∨
        Tendsto (fun m ↦ (ξ (φ m)).ofLp j) atTop atBot ∨
        ∃ L : ℝ, Tendsto (fun m ↦ (ξ (φ m)).ofLp j) atTop (𝓝 L) := by
  intro k hk
  induction k with
  | zero => exact ⟨id, strictMono_id, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨φ₀, hφ₀_mono, hφ₀_lim⟩ := ih (Nat.le_of_succ_le hk)
    let jk : Fin n := ⟨k, hk⟩
    obtain ⟨ψ, hψ_mono, hψ_lim⟩ :=
      exists_subseq_tendsto_atTop_atBot_or_nhds (fun m ↦ (ξ (φ₀ m)).ofLp jk)
    refine ⟨φ₀ ∘ ψ, hφ₀_mono.comp hψ_mono, fun j hj ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | hj_eq
    · rcases hφ₀_lim j hj_lt with h1 | h2 | ⟨L, h3⟩
      · exact Or.inl (h1.comp hψ_mono.tendsto_atTop)
      · exact Or.inr (Or.inl (h2.comp hψ_mono.tendsto_atTop))
      · exact Or.inr (Or.inr ⟨L, h3.comp hψ_mono.tendsto_atTop⟩)
    · have hjeq : j = jk := Fin.ext hj_eq
      subst hjeq
      exact hψ_lim

private lemma upper_sum_by_parts_nonneg {n : ℕ} (c : Fin n → ℝ) (w : Fin n → ℝ)
    (hc : ∀ j : Fin n, 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val ≤ j.val), c i)
    (r : ℕ) (hr : r ≤ n)
    (hw_nonneg : ∀ i : Fin n, i.val < r → 0 ≤ w i)
    (hw_anti : ∀ (i : Fin n) (hi : i.val + 1 < r),
      w ⟨i.val + 1, lt_of_lt_of_le hi hr⟩ ≤ w i) :
    0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < r), c i * w i := by
  let W : ℕ → ℝ := fun k ↦ if hk : k < n then w ⟨k, hk⟩ else 0
  let S : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val ≤ k), c i
  have hS : ∀ k : ℕ, k < n → 0 ≤ S k := fun k hk ↦ hc ⟨k, hk⟩
  have hrec : ∀ r' : ℕ, r' ≤ n →
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < r'), c i * w i =
        (if 0 < r' then S (r' - 1) * W (r' - 1) else 0) +
        ∑ k ∈ Finset.range (r' - 1), S k * (W k - W (k + 1)) := by
    intro r'
    induction r' with
    | zero => intro _; simp
    | succ r' ih =>
      intro hr'
      have ih' := ih (Nat.le_of_succ_le hr')
      have hsplit : Finset.univ.filter (fun i : Fin n ↦ i.val < r' + 1) =
          insert ⟨r', hr'⟩ (Finset.univ.filter (fun i : Fin n ↦ i.val < r')) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : (⟨r', hr'⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n ↦ i.val < r') := by
        simp
      have hWr : W r' = w ⟨r', hr'⟩ := dite_eq_left hr'
      rw [hsplit, Finset.sum_insert hnot, ih', ite_eq_left (Nat.succ_pos r'), Nat.add_sub_cancel,
        hWr]
      by_cases hr0 : 0 < r'
      · rw [ite_eq_left hr0]
        have hr_sum : Finset.range r' = insert (r' - 1) (Finset.range (r' - 1)) := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_range]
          omega
        rw [hr_sum, Finset.sum_insert Finset.notMem_range_self]
        have hS_split : Finset.univ.filter (fun i : Fin n ↦ i.val ≤ r') =
            insert ⟨r', hr'⟩ (Finset.univ.filter (fun i : Fin n ↦ i.val ≤ r' - 1)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hS_not : (⟨r', hr'⟩ : Fin n) ∉
            Finset.univ.filter (fun i : Fin n ↦ i.val ≤ r' - 1) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hSc : S r' = c ⟨r', hr'⟩ + S (r' - 1) := by
          dsimp only [S]; rw [hS_split, Finset.sum_insert hS_not]
        have hWr' : W (r' - 1 + 1) = w ⟨r', hr'⟩ := by
          have : r' - 1 + 1 = r' := by omega
          rw [this, hWr]
        rw [hSc, hWr']
        ring
      · have hrz : r' = 0 := by omega
        subst hrz
        rw [ite_eq_right (lt_irrefl 0), zero_add]
        simp only [Nat.zero_sub, Finset.range_zero, Finset.sum_empty, add_zero]
        have hS0 : S 0 = c ⟨0, hr'⟩ := by
          dsimp only [S]
          have hsing : Finset.univ.filter (fun i : Fin n ↦ i.val ≤ 0) = {⟨0, hr'⟩} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]
            omega
          rw [hsing, Finset.sum_singleton]
        rw [hS0]
  rw [hrec r hr]
  refine add_nonneg ?_ (Finset.sum_nonneg fun k hk ↦ ?_)
  · by_cases hr0 : 0 < r
    · rw [ite_eq_left hr0]
      have hk1 : r - 1 < n := by omega
      have hW1 : W (r - 1) = w ⟨r - 1, hk1⟩ := dite_eq_left hk1
      rw [hW1]
      exact mul_nonneg (hS (r - 1) hk1) (hw_nonneg ⟨r - 1, hk1⟩ (by simp; omega))
    · rw [ite_eq_right hr0]
  · rw [Finset.mem_range] at hk
    have hk_lt : k < n := by omega
    have hk1_lt : k + 1 < n := by omega
    have hkr : k + 1 < r := by omega
    have h1 : 0 ≤ S k := hS k hk_lt
    have hWk : W k = w ⟨k, hk_lt⟩ := dite_eq_left hk_lt
    have hWk1 : W (k + 1) = w ⟨k + 1, hk1_lt⟩ := dite_eq_left hk1_lt
    have h2 : 0 ≤ W k - W (k + 1) := by
      rw [hWk, hWk1]
      have h := hw_anti ⟨k, hk_lt⟩ hkr
      have heq : (⟨(⟨k, hk_lt⟩ : Fin n).val + 1, lt_of_lt_of_le hkr hr⟩ : Fin n) =
          ⟨k + 1, hk1_lt⟩ := rfl
      linarith
    exact mul_nonneg h1 h2

private lemma lower_sum_by_parts_nonneg {n : ℕ} (c : Fin n → ℝ) (w : Fin n → ℝ)
    (hc : ∀ j : Fin n, 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ j.val ≤ i.val), c i)
    (l : ℕ) (hl : l ≤ n)
    (hw_nonneg : ∀ i : Fin n, l ≤ i.val → 0 ≤ w i)
    (hw_mono : ∀ (i : Fin n), l ≤ i.val → (hi : i.val + 1 < n) →
      w i ≤ w ⟨i.val + 1, hi⟩) :
    0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ l ≤ i.val), c i * w i := by
  let rev : Fin n → Fin n := fun i ↦ ⟨n - 1 - i.val, by have := i.isLt; omega⟩
  have hrev_inv : Function.Involutive rev := fun i ↦ by
    ext; simp [rev]; have := i.isLt; omega
  let c' : Fin n → ℝ := fun i ↦ c (rev i)
  let w' : Fin n → ℝ := fun i ↦ w (rev i)
  have hc' : ∀ j : Fin n,
      0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val ≤ j.val), c' i := fun j ↦ by
    have heq := Finset.sum_bijective rev hrev_inv.bijective
      (s := Finset.univ.filter (fun i : Fin n ↦ i.val ≤ j.val))
      (t := Finset.univ.filter (fun i : Fin n ↦ (rev j).val ≤ i.val))
      (f := c') (g := c)
      (fun i ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, rev]
        have := i.isLt; have := j.isLt; omega)
      (fun i _ ↦ rfl)
    rw [heq]; exact hc (rev j)
  have heq_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ l ≤ i.val), c i * w i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n - l), c' i * w' i := by
    refine (Finset.sum_bijective rev hrev_inv.bijective
      (fun i ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, rev]
        have := i.isLt; omega)
      (fun _ _ ↦ rfl)).symm
  rw [heq_sum]
  refine upper_sum_by_parts_nonneg c' w' hc' (n - l) (Nat.sub_le n l) ?_ ?_
  · intro i hi
    exact hw_nonneg (rev i) (by simp only [rev]; have := i.isLt; omega)
  · intro i hi
    have hi1 : i.val + 1 < n := lt_of_lt_of_le hi (Nat.sub_le n l)
    have hli : l ≤ (rev ⟨i.val + 1, hi1⟩).val := by simp only [rev]; omega
    have hlt : (rev ⟨i.val + 1, hi1⟩).val + 1 < n := by simp only [rev]; omega
    have h := hw_mono (rev ⟨i.val + 1, hi1⟩) hli hlt
    have heq_rev : (⟨(rev ⟨i.val + 1, hi1⟩).val + 1, hlt⟩ : Fin n) = rev i := by
      ext; simp only [rev]; have := i.isLt; omega
    have heq_idx : (⟨i.val + 1, lt_of_lt_of_le hi (Nat.sub_le n l)⟩ : Fin n) =
        ⟨i.val + 1, hi1⟩ := rfl
    rw [heq_idx]
    dsimp only [w']
    rw [heq_rev] at h
    exact h

private lemma card_fin_lt {n : ℕ} :
    ∀ k : ℕ, k ≤ n → (Finset.univ.filter fun j : Fin n ↦ j.val < k).card = k := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.not_lt_zero, Finset.filter_false, Finset.card_empty]
  | succ k ih =>
    intro hk
    have hsplit : (Finset.univ.filter fun j : Fin n ↦ j.val < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter fun j : Fin n ↦ j.val < k) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨k, hk⟩ : Fin n) ∉ (Finset.univ.filter fun j : Fin n ↦ j.val < k) := by simp
    rw [hsplit, Finset.card_insert_of_notMem hnot, ih (Nat.le_of_succ_le hk)]

private lemma card_fin_ge {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ k ≤ j.val).card = n - k := by
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun j : Fin n ↦ k ≤ j.val)
  have hnot : (Finset.univ.filter fun j : Fin n ↦ ¬ k ≤ j.val) =
      Finset.univ.filter fun j : Fin n ↦ j.val < k := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  rw [Finset.card_univ, Fintype.card_fin, hnot, card_fin_lt k hk] at hsum
  omega

/-! ### Ray constructions when coercivity fails -/

private def upperRay {n : ℕ} (r : Fin n) (σ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm fun j : Fin n ↦
    if j.val ≤ r.val then -σ + (j.val : ℝ) - (r.val : ℝ) else (j.val : ℝ) - (r.val : ℝ)

private lemma upperRay_mem_domain {n : ℕ} (r : Fin n) {σ : ℝ} (hσ : 0 < σ) :
    upperRay r σ ∈ stefanDomain n := mem_stefanDomain_iff.mpr fun j ↦ by
  simp only [upperRay, PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply]
  by_cases hj1 : j.val + 1 ≤ r.val
  · have hj0 : j.val ≤ r.val := by omega
    rw [ite_eq_left hj0, ite_eq_left hj1]; push_cast; linarith
  · by_cases hj0 : j.val ≤ r.val
    · rw [ite_eq_left hj0, ite_eq_right hj1]; push_cast; linarith
    · rw [ite_eq_right hj0, ite_eq_right hj1]; push_cast; linarith

private lemma le_norm_upperRay {n : ℕ} (hn : 1 ≤ n) (r : Fin n) {σ : ℝ} (hσ : 0 < σ) :
    σ ≤ ‖upperRay r σ‖ := by
  have hle : |(upperRay r σ).ofLp ⟨0, hn⟩| ≤ ‖upperRay r σ‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (upperRay r σ) ⟨0, hn⟩
  have hcoord0 : (upperRay r σ).ofLp ⟨0, hn⟩ = -σ - (r.val : ℝ) := by
    simp only [upperRay, PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply, Nat.zero_le,
      ite_eq_left, CharP.cast_eq_zero, add_zero, zero_sub]
  rw [hcoord0, abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) r.val])] at hle
  linarith [Nat.cast_nonneg (α := ℝ) r.val]

private lemma upperRay_term0_bound {n : ℕ} (P : StefanParams n) (r : Fin n) :
    ∃ A₀ B₀ : ℝ, ∀ᶠ σ in atTop,
      stefanEnergyTerm P 0 (upperRay r σ) ≤
        P.kappa 0 * (P.u (0 : Fin (n + 1)).succ - P.u (0 : Fin (n + 1)).castSucc) * σ ^ 2 / 4 +
          A₀ * σ + B₀ := by
  have ht0 : Tendsto (fun σ : ℝ ↦ -σ - (r.val : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.atBot_add tendsto_const_nhds
  have harg : Tendsto (fun σ : ℝ ↦ (-σ - (r.val : ℝ)) / P.a 0) atTop atBot :=
    ht0.atBot_div_const (P.a_pos 0)
  have hass := tendsto_neg_log_stefanCDF_sub_atBot.comp harg
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hass.eventually (Ioo_mem_nhds
    (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)))
  have ha0 : 0 < P.a 0 := P.a_pos 0
  let K₀ : ℝ := P.k 0 * (P.u (0 : Fin (n + 1)).succ - P.u (0 : Fin (n + 1)).castSucc)
  have hK₀ : 0 < K₀ := P.k_mul_u_diff_pos 0
  let A₀ : ℝ := K₀ * ((r.val : ℝ) / (2 * P.a 0 ^ 2) + Real.sqrt Real.pi / P.a 0)
  let B₀ : ℝ := K₀ * ((r.val : ℝ) ^ 2 / (4 * P.a 0 ^ 2) +
    Real.sqrt Real.pi / P.a 0 * (r.val : ℝ) + 1)
  refine ⟨A₀, B₀, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop M] with σ hσ1 hσM
  have hM_bound := (hM σ hσM).2
  have hcdf0 : cdfDiff P (upperRay r σ) 0 = stefanCDF ((-σ - (r.val : ℝ)) / P.a 0) := by
    rw [cdfDiff_zero]
    simp only [upperRay, PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply, Nat.zero_le,
      ite_eq_left, CharP.cast_eq_zero, add_zero, zero_sub]
  rw [stefanEnergyTerm_def, hcdf0]
  have hlog_eq : -Real.log (stefanCDF ((-σ - (r.val : ℝ)) / P.a 0)) ≤
      ((-σ - (r.val : ℝ)) / P.a 0) ^ 2 / 4 +
        Real.log (Real.sqrt Real.pi * (-((-σ - (r.val : ℝ)) / P.a 0))) + 1 := by
    dsimp only [Function.comp_apply] at hM_bound; linarith
  have hpos_arg : 0 < Real.sqrt Real.pi * (-((-σ - (r.val : ℝ)) / P.a 0)) := by
    have : 0 ≤ (r.val : ℝ) := Nat.cast_nonneg _
    have : 0 < σ + (r.val : ℝ) := by linarith
    rw [show -((-σ - (r.val : ℝ)) / P.a 0) = (σ + (r.val : ℝ)) / P.a 0 by ring]
    positivity
  have hlog_le : Real.log (Real.sqrt Real.pi * (-((-σ - (r.val : ℝ)) / P.a 0))) ≤
      Real.sqrt Real.pi / P.a 0 * (σ + (r.val : ℝ)) := by
    rw [show Real.sqrt Real.pi * (-((-σ - (r.val : ℝ)) / P.a 0)) =
        Real.sqrt Real.pi / P.a 0 * (σ + (r.val : ℝ)) by ring]
    linarith [Real.log_le_sub_one_of_pos
      (by positivity : 0 < Real.sqrt Real.pi / P.a 0 * (σ + (r.val : ℝ)))]
  have hterm_eq : -(P.k 0 * (P.u (0 : Fin (n + 1)).succ - P.u (0 : Fin (n + 1)).castSucc) *
      Real.log (stefanCDF ((-σ - (r.val : ℝ)) / P.a 0))) =
      K₀ * (-Real.log (stefanCDF ((-σ - (r.val : ℝ)) / P.a 0))) := by
    dsimp only [K₀]; ring
  rw [hterm_eq]
  have hinner : -Real.log (stefanCDF ((-σ - (r.val : ℝ)) / P.a 0)) ≤
      σ ^ 2 / (4 * P.a 0 ^ 2) +
        ((r.val : ℝ) / (2 * P.a 0 ^ 2) + Real.sqrt Real.pi / P.a 0) * σ +
        ((r.val : ℝ) ^ 2 / (4 * P.a 0 ^ 2) + Real.sqrt Real.pi / P.a 0 * (r.val : ℝ) + 1) := by
    calc -Real.log (stefanCDF ((-σ - (r.val : ℝ)) / P.a 0))
        ≤ ((-σ - (r.val : ℝ)) / P.a 0) ^ 2 / 4 +
            Real.sqrt Real.pi / P.a 0 * (σ + (r.val : ℝ)) + 1 := by linarith
      _ = _ := by ring
  refine (mul_le_mul_of_nonneg_left hinner hK₀.le).trans_eq ?_
  rw [P.kappa_def]; dsimp only [A₀, B₀, K₀]; ring

private lemma upperRay_term_int_bound {n : ℕ} (P : StefanParams n) (r : Fin n)
    (i : Fin (n + 1)) (hi0 : 0 < i.val) (hir : i.val ≤ r.val) :
    ∃ A B : ℝ, ∀ σ ≥ 1,
      stefanEnergyTerm P i (upperRay r σ) ≤
        P.kappa i * (P.u i.succ - P.u i.castSucc) * σ ^ 2 / 4 + A * σ + B := by
  let Ki : ℝ := P.k i * (P.u i.succ - P.u i.castSucc)
  have hKi : 0 < Ki := P.k_mul_u_diff_pos i
  have hai : 0 < P.a i := P.a_pos i
  have hir_n : i.val < n := lt_of_le_of_lt hir r.isLt
  let c₀ : ℝ := (r.val : ℝ) - (i.val : ℝ) + 1
  refine ⟨Ki * (c₀ / (2 * P.a i ^ 2)),
    Ki * (c₀ ^ 2 / (4 * P.a i ^ 2) + Real.log (2 * Real.sqrt Real.pi * P.a i)), fun σ hσ ↦ ?_⟩
  have hdiff_coord : (upperRay r σ).ofLp ⟨i.val, hir_n⟩ -
      (upperRay r σ).ofLp ⟨i.val - 1, by omega⟩ = 1 := by
    have hi2 : i.val - 1 ≤ r.val := by omega
    simp only [upperRay, PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply, ite_eq_left hir,
      ite_eq_left hi2]
    rw [Nat.cast_sub hi0, Nat.cast_one]; ring
  have hleft_val : (upperRay r σ).ofLp ⟨i.val - 1, by omega⟩ = -(σ + c₀) := by
    have hi2 : i.val - 1 ≤ r.val := by omega
    simp only [upperRay, PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply, ite_eq_left hi2]
    rw [Nat.cast_sub hi0, Nat.cast_one]; dsimp only [c₀]; ring
  have hright_nonpos : (upperRay r σ).ofLp ⟨i.val, hir_n⟩ / P.a i ≤ 0 := by
    simp only [upperRay, PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply, ite_eq_left hir]
    have : (i.val : ℝ) ≤ (r.val : ℝ) := Nat.cast_le.mpr hir
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hai.le
  have hle_cd : (1 / P.a i) * deriv stefanCDF (-(σ + c₀) / P.a i) ≤
      cdfDiff P (upperRay r σ) i := by
    rw [cdfDiff_interior P (upperRay r σ) hi0 hir_n]
    have hsub_le : (upperRay r σ).ofLp ⟨i.val - 1, by omega⟩ / P.a i ≤
        (upperRay r σ).ofLp ⟨i.val, hir_n⟩ / P.a i := by
      rw [div_le_div_iff_of_pos_right hai]; linarith [hdiff_coord]
    have hm := mul_deriv_stefanCDF_le_sub hsub_le hright_nonpos
    have hleft_arg : (upperRay r σ).ofLp ⟨i.val - 1, by omega⟩ / P.a i = -(σ + c₀) / P.a i := by
      rw [hleft_val]
    have hm1 : ((upperRay r σ).ofLp ⟨i.val, hir_n⟩ / P.a i -
        (upperRay r σ).ofLp ⟨i.val - 1, by omega⟩ / P.a i) *
        deriv stefanCDF (-(σ + c₀) / P.a i) ≤
        stefanCDF ((upperRay r σ).ofLp ⟨i.val, hir_n⟩ / P.a i) -
          stefanCDF ((upperRay r σ).ofLp ⟨i.val - 1, by omega⟩ / P.a i) := by
      simpa only [hleft_arg] using hm
    have hdiff_arg : (upperRay r σ).ofLp ⟨i.val, hir_n⟩ / P.a i -
        (upperRay r σ).ofLp ⟨i.val - 1, by omega⟩ / P.a i = 1 / P.a i := by
      rw [← sub_div, hdiff_coord]
    rwa [hdiff_arg] at hm1
  have hF'_pos : 0 < deriv stefanCDF (-(σ + c₀) / P.a i) := deriv_stefanCDF_pos _
  have hlow_pos : 0 < (1 / P.a i) * deriv stefanCDF (-(σ + c₀) / P.a i) := by positivity
  have hlog_le : -Real.log (cdfDiff P (upperRay r σ) i) ≤
      -Real.log ((1 / P.a i) * deriv stefanCDF (-(σ + c₀) / P.a i)) :=
    neg_le_neg (Real.log_le_log hlow_pos hle_cd)
  have hlog_eval : -Real.log ((1 / P.a i) * deriv stefanCDF (-(σ + c₀) / P.a i)) =
      (σ + c₀) ^ 2 / (4 * P.a i ^ 2) + Real.log (2 * Real.sqrt Real.pi * P.a i) := by
    rw [deriv_stefanCDF]
    have heq : (1 / P.a i) * (Real.exp (-(-(σ + c₀) / P.a i) ^ 2 / 4) /
        (2 * Real.sqrt Real.pi)) =
        Real.exp (-((σ + c₀) ^ 2 / (4 * P.a i ^ 2))) / (2 * Real.sqrt Real.pi * P.a i) := by
      rw [show -(-(σ + c₀) / P.a i) ^ 2 / 4 = -((σ + c₀) ^ 2 / (4 * P.a i ^ 2)) by ring]; ring
    rw [heq, Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp]; ring
  rw [stefanEnergyTerm_def]
  have hterm_eq : -(P.k i * (P.u i.succ - P.u i.castSucc) * Real.log (cdfDiff P (upperRay r σ) i)) =
      Ki * (-Real.log (cdfDiff P (upperRay r σ) i)) := by dsimp only [Ki]; ring
  rw [hterm_eq]
  refine (mul_le_mul_of_nonneg_left (hlog_le.trans_eq hlog_eval) hKi.le).trans_eq ?_
  rw [P.kappa_def]; dsimp only [Ki]; ring

private lemma upperRay_term_const_bound {n : ℕ} (P : StefanParams n) (r : Fin n)
    (i : Fin (n + 1)) (hir : r.val < i.val) :
    ∃ C : ℝ, ∀ σ > 0, stefanEnergyTerm P i (upperRay r σ) ≤ C := by
  let Ki : ℝ := P.k i * (P.u i.succ - P.u i.castSucc)
  have hKi : 0 < Ki := P.k_mul_u_diff_pos i
  let ξ₀ : EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm fun j : Fin n ↦ (j.val : ℝ) - (r.val : ℝ)
  by_cases hir1 : i.val = r.val + 1
  · have hright_pos : stefanCDF 0 < intervalRightCDF P ξ₀ i := by
      by_cases hin : i.val < n
      · rw [intervalRightCDF_lt P ξ₀ hin]
        refine stefanCDF_strictMono (div_pos ?_ (P.a_pos i))
        simp only [ξ₀, PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply]
        have : (r.val : ℝ) < (i.val : ℝ) := Nat.cast_lt.mpr hir
        linarith
      · have hin_eq : i = Fin.last n := Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega)
        rw [hin_eq, intervalRightCDF_last]
        exact stefanCDF_lt_one 0
    let δ : ℝ := intervalRightCDF P ξ₀ i - stefanCDF 0
    have hδ_pos : 0 < δ := sub_pos.mpr hright_pos
    refine ⟨-(Ki * Real.log δ), fun σ _ ↦ ?_⟩
    have hright_eq : intervalRightCDF P (upperRay r σ) i = intervalRightCDF P ξ₀ i := by
      by_cases hin : i.val < n
      · rw [intervalRightCDF_lt P (upperRay r σ) hin, intervalRightCDF_lt P ξ₀ hin]
        simp only [upperRay, ξ₀, PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply]
        rw [ite_eq_right (not_le.mpr hir)]
      · have hin_eq : i = Fin.last n := Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega)
        rw [hin_eq, intervalRightCDF_last, intervalRightCDF_last]
    have hleft_le : intervalLeftCDF P (upperRay r σ) i ≤ stefanCDF 0 := by
      rw [intervalLeftCDF_pos P (upperRay r σ) (by omega)]
      refine stefanCDF_strictMono.monotone (div_nonpos_of_nonpos_of_nonneg ?_ (P.a_pos i).le)
      simp only [upperRay, PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply]
      have hir_le : i.val - 1 ≤ r.val := by omega
      rw [ite_eq_left hir_le]
      have hle : ((i.val - 1 : ℕ) : ℝ) ≤ (r.val : ℝ) := Nat.cast_le.mpr hir_le
      linarith
    have hcd_ge : δ ≤ cdfDiff P (upperRay r σ) i := by
      rw [cdfDiff_def, hright_eq]; dsimp only [δ]; linarith
    rw [stefanEnergyTerm_def, neg_mul_eq_mul_neg, neg_mul_eq_mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_neg (Real.log_le_log hδ_pos hcd_ge)) hKi.le
  · have hconst_cdf : ∀ σ > 0, cdfDiff P (upperRay r σ) i = cdfDiff P ξ₀ i := fun σ _ ↦ by
      rw [cdfDiff_def, cdfDiff_def]
      congr 1
      · by_cases hin : i.val < n
        · rw [intervalRightCDF_lt P (upperRay r σ) hin, intervalRightCDF_lt P ξ₀ hin]
          simp only [upperRay, ξ₀, PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply]
          rw [ite_eq_right (not_le.mpr hir)]
        · have hin_eq : i = Fin.last n := Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega)
          rw [hin_eq, intervalRightCDF_last, intervalRightCDF_last]
      · rw [intervalLeftCDF_pos P (upperRay r σ) (by omega), intervalLeftCDF_pos P ξ₀ (by omega)]
        simp only [upperRay, ξ₀, PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply]
        rw [ite_eq_right (not_le.mpr (by omega : r.val < i.val - 1))]
    refine ⟨stefanEnergyTerm P i ξ₀, fun σ hσ ↦ ?_⟩
    rw [stefanEnergyTerm_def, stefanEnergyTerm_def, hconst_cdf σ hσ]

private lemma upperRay_log_bound {n : ℕ} (P : StefanParams n) (r : Fin n) :
    ∃ A_log B_log : ℝ, ∀ᶠ σ in atTop,
      ∑ i : Fin (n + 1), stefanEnergyTerm P i (upperRay r σ) ≤
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val ≤ r.val),
          P.kappa i.castSucc * (P.u i.succ.castSucc - P.u i.castSucc.castSucc)) * σ ^ 2 / 4 +
          A_log * σ + B_log := by
  have heach : ∀ i : Fin (n + 1), ∃ A B : ℝ, ∀ᶠ σ in atTop,
      stefanEnergyTerm P i (upperRay r σ) ≤
        (if i.val ≤ r.val then P.kappa i * (P.u i.succ - P.u i.castSucc) else 0) * σ ^ 2 / 4 +
          A * σ + B := by
    intro i
    by_cases hi0 : i.val = 0
    · have hieq : i = 0 := Fin.ext hi0; subst hieq
      obtain ⟨A₀, B₀, h₀⟩ := upperRay_term0_bound P r
      exact ⟨A₀, B₀, h₀.mono fun σ hσ ↦ by simpa using hσ⟩
    · by_cases hir : i.val ≤ r.val
      · obtain ⟨A, B, h⟩ := upperRay_term_int_bound P r i (Nat.pos_of_ne_zero hi0) hir
        refine ⟨A, B, ?_⟩
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with σ hσ
        rw [ite_eq_left hir]; exact h σ hσ
      · obtain ⟨C, h⟩ := upperRay_term_const_bound P r i (Nat.lt_of_not_ge hir)
        refine ⟨0, C, ?_⟩
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
        rw [ite_eq_right hir]; simpa using h σ hσ
  choose A B hAB using heach
  refine ⟨∑ i : Fin (n + 1), A i, ∑ i : Fin (n + 1), B i,
    (eventually_all.mpr hAB).mono fun σ hσ ↦ ?_⟩
  have hsum_le : ∑ i : Fin (n + 1), stefanEnergyTerm P i (upperRay r σ) ≤
      (∑ i : Fin (n + 1),
        (if i.val ≤ r.val then P.kappa i * (P.u i.succ - P.u i.castSucc) else 0)) * σ ^ 2 / 4 +
        (∑ i : Fin (n + 1), A i) * σ + ∑ i : Fin (n + 1), B i := by
    calc ∑ i : Fin (n + 1), stefanEnergyTerm P i (upperRay r σ)
        ≤ ∑ i : Fin (n + 1),
            ((if i.val ≤ r.val then P.kappa i * (P.u i.succ - P.u i.castSucc) else 0) *
              σ ^ 2 / 4 + A i * σ + B i) := Finset.sum_le_sum fun i _ ↦ hσ i
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
  have hterm_eq : ∑ i : Fin (n + 1),
        (if i.val ≤ r.val then P.kappa i * (P.u i.succ - P.u i.castSucc) else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val ≤ r.val),
        P.kappa i.castSucc * (P.u i.succ.castSucc - P.u i.castSucc.castSucc) := by
    rw [Fin.sum_univ_castSucc (n := n)]
    have hlast_r : ¬ (Fin.last n : Fin (n + 1)).val ≤ r.val := by
      rw [Fin.val_last]; exact not_le.mpr r.isLt
    rw [ite_eq_right hlast_r, add_zero, ← Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Fin.succ_castSucc]
  rwa [hterm_eq] at hsum_le

private lemma upperRay_energy_tendsto_atBot {n : ℕ} (P : StefanParams n) (r : Fin n)
    (hr : upperCoercivitySum P r < 0) :
    Tendsto (fun σ ↦ stefanEnergy P (upperRay r σ)) atTop atBot := by
  obtain ⟨A_log, B_log, hlog_ev⟩ := upperRay_log_bound P r
  let cj : Fin n → ℝ := fun j ↦ (j.val : ℝ) - (r.val : ℝ)
  let A_q : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val ≤ r.val), -(P.d j * cj j / 2)
  let B_q : ℝ := ∑ j : Fin n, P.d j * cj j ^ 2 / 4
  have hquad_eq : ∀ σ : ℝ,
      ∑ j : Fin n, P.d j * (upperRay r σ).ofLp j ^ 2 / 4 =
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val ≤ r.val), P.d j) * σ ^ 2 / 4 +
          A_q * σ + B_q := fun σ ↦ by
    have hterm : ∀ j : Fin n, P.d j * (upperRay r σ).ofLp j ^ 2 / 4 =
        (if j.val ≤ r.val then P.d j * σ ^ 2 / 4 else 0) +
          (if j.val ≤ r.val then -(P.d j * cj j / 2) else 0) * σ +
          P.d j * cj j ^ 2 / 4 := fun j ↦ by
      simp only [upperRay, PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply]
      by_cases hj : j.val ≤ r.val
      · rw [ite_eq_left hj, ite_eq_left hj, ite_eq_left hj]; dsimp only [cj]; ring
      · rw [ite_eq_right hj, ite_eq_right hj, ite_eq_right hj]; dsimp only [cj]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
      ← Finset.sum_filter]
    congr 2
    · rw [← Finset.sum_div, ← Finset.sum_mul]
    · rw [Finset.sum_div]
  let C₂ : ℝ := upperCoercivitySum P r
  have hdom : Tendsto (fun σ : ℝ ↦ C₂ * σ ^ 2 / 4 + (A_log + A_q) * σ + (B_log + B_q))
      atTop atBot := by
    rw [tendsto_atBot]
    intro M
    let D : ℝ := max 1 ((4 * (|A_log + A_q| + |B_log + B_q| + |M| + 1)) / (-C₂))
    refine eventually_atTop.mpr ⟨D, fun σ hσ ↦ ?_⟩
    have h1 : 1 ≤ σ := (le_max_left _ _).trans hσ
    have h3 : 4 * (|A_log + A_q| + |B_log + B_q| + |M| + 1) ≤ (-C₂) * σ := by
      linarith [(div_le_iff₀ (neg_pos.mpr hr)).mp ((le_max_right _ _).trans hσ)]
    have h4 : (|A_log + A_q| + |B_log + B_q| + |M| + 1) * σ ≤ (-C₂) * σ ^ 2 / 4 := by
      nlinarith [mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ σ)]
    have h5 : (A_log + A_q) * σ ≤ |A_log + A_q| * σ :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    have h8 : |B_log + B_q| + |M| + 1 ≤ (|B_log + B_q| + |M| + 1) * σ :=
      le_mul_of_one_le_right (by positivity) h1
    linarith [le_abs_self (B_log + B_q), neg_le_abs M]
  refine tendsto_atBot_mono' atTop ?_ hdom
  filter_upwards [hlog_ev] with σ hσ
  rw [stefanEnergy_eq_sum_terms, hquad_eq σ]
  have hC₂_eq : C₂ =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val ≤ r.val),
        P.kappa i.castSucc * (P.u i.succ.castSucc - P.u i.castSucc.castSucc)) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val ≤ r.val), P.d j := by
    rw [show C₂ = upperCoercivitySum P r from rfl, upperCoercivitySum_def, Finset.sum_add_distrib]
  rw [hC₂_eq]; linarith

private lemma ray_upper_unbounded {n : ℕ} (P : StefanParams n) (r : Fin n)
    (hr : upperCoercivitySum P r < 0) (c R : ℝ) :
    ∃ ξ ∈ sublevelSet P c, R ≤ ‖ξ‖ := by
  obtain ⟨σ, hσ_pos, hσ_c, hσ_norm⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (((upperRay_energy_tendsto_atBot P r hr).eventually (eventually_le_atBot c)).and
      (eventually_ge_atTop R))).exists
  exact ⟨upperRay r σ, ⟨upperRay_mem_domain r hσ_pos, hσ_c⟩,
    hσ_norm.trans (le_norm_upperRay P.hn r hσ_pos)⟩

private lemma ray_lower_unbounded {n : ℕ} (P : StefanParams n) (l : Fin n)
    (hl : lowerCoercivitySum P l < 0) (c R : ℝ) :
    ∃ ξ ∈ sublevelSet P c, R ≤ ‖ξ‖ := by
  let P' : StefanParams n :=
    { hn := P.hn
      u := fun k ↦ -P.u (Fin.rev k)
      u_strictMono := fun a b hab ↦ neg_lt_neg (P.u_strictMono (Fin.rev_lt_rev.mpr hab))
      a := fun i ↦ P.a (Fin.rev i)
      a_pos := fun i ↦ P.a_pos (Fin.rev i)
      k := fun i ↦ P.k (Fin.rev i)
      k_pos := fun i ↦ P.k_pos (Fin.rev i)
      d := fun j ↦ P.d (Fin.rev j) }
  have hS'_neg : upperCoercivitySum P' (Fin.rev l) < 0 := by
    rw [upperCoercivitySum_def]
    have h_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val ≤ (Fin.rev l).val),
          (P'.kappa i.castSucc * (P'.u i.succ.castSucc - P'.u i.castSucc.castSucc) + P'.d i) =
        lowerCoercivitySum P l := by
      rw [lowerCoercivitySum_def]
      refine Finset.sum_bijective Fin.rev Fin.rev_involutive.bijective
        (fun i ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev]
          have := i.isLt; have := l.isLt; omega)
        (fun i _ ↦ ?_)
      have hidx : Fin.rev i.castSucc = (Fin.rev i).succ := by
        ext; simp [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; have := i.isLt; omega
      have hκ : P'.kappa i.castSucc = P.kappa (Fin.rev i).succ := by
        rw [P'.kappa_def, P.kappa_def]
        have hk : P'.k i.castSucc = P.k (Fin.rev i.castSucc) := rfl
        have ha : P'.a i.castSucc = P.a (Fin.rev i.castSucc) := rfl
        rw [hk, ha, hidx]
      have hu : P'.u i.succ.castSucc - P'.u i.castSucc.castSucc =
          P.u (Fin.rev i).succ.succ - P.u (Fin.rev i).succ.castSucc := by
        have h1 : Fin.rev i.succ.castSucc = (Fin.rev i).succ.castSucc := by
          ext; simp [Fin.val_rev]; have := i.isLt; omega
        have h2 : Fin.rev i.castSucc.castSucc = (Fin.rev i).succ.succ := by
          ext; simp [Fin.val_rev]; have := i.isLt; omega
        dsimp only [P']
        rw [h1, h2]
        ring
      have hd : P'.d i = P.d (Fin.rev i) := rfl
      rw [hκ, hu, hd]
    rw [h_eq]; exact hl
  obtain ⟨ξ', ⟨hξ'_dom, hξ'_E⟩, hξ'_norm⟩ := ray_upper_unbounded P' (Fin.rev l) hS'_neg c R
  let ξ : EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm fun j ↦ -ξ'.ofLp (Fin.rev j)
  have hξ_dom : ξ ∈ stefanDomain n := mem_stefanDomain_iff.mpr fun j ↦ by
    simp only [ξ, PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply, neg_lt_neg_iff]
    exact stefanDomain_strictMono hξ'_dom (by
      simp only [Fin.lt_def, Fin.val_rev]; have := j.isLt; omega)
  have hξ_norm : ‖ξ‖ = ‖ξ'‖ := by
    have hsq : ‖ξ‖ ^ 2 = ‖ξ'‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, ξ,
        PiLp.continuousLinearEquiv_symm_apply, neg_sq]
      exact Finset.sum_bijective Fin.rev Fin.rev_involutive.bijective
        (fun _ ↦ by simp) (fun _ _ ↦ rfl)
    nlinarith [norm_nonneg ξ, norm_nonneg ξ']
  have hξ_cdf : ∀ i : Fin (n + 1), cdfDiff P ξ (Fin.rev i) = cdfDiff P' ξ' i := by
    intro i
    have hn_pos : 0 < n := P.hn
    by_cases h0 : i.val = 0
    · have hi0 : i = 0 := Fin.ext h0; subst hi0
      have hrev0 : Fin.rev (0 : Fin (n + 1)) = Fin.last n := by ext; simp
      rw [hrev0, cdfDiff_last, cdfDiff_zero]
      have ha : P'.a 0 = P.a (Fin.last n) := by dsimp only [P']; rw [hrev0]
      have hidx : Fin.rev (⟨n - 1, by omega⟩ : Fin n) = ⟨0, hn_pos⟩ := by
        ext; simp only [Fin.val_rev]; omega
      simp only [ξ, PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply, ha, hidx,
        neg_div, stefanCDF_neg, sub_sub_cancel]
    · by_cases hn : i.val = n
      · have hin : i = Fin.last n := Fin.ext hn; subst hin
        have hrevn : Fin.rev (Fin.last n : Fin (n + 1)) = 0 := by ext; simp
        rw [hrevn, cdfDiff_zero, cdfDiff_last]
        have ha : P'.a (Fin.last n) = P.a 0 := by dsimp only [P']; rw [hrevn]
        have hidx : Fin.rev (⟨0, hn_pos⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
          ext; simp only [Fin.val_rev]
        simp only [ξ, PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply, ha, hidx,
          neg_div, stefanCDF_neg]
      · have hi0' : 0 < i.val := Nat.pos_of_ne_zero h0
        have hin' : i.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hn
        have hrev_pos : 0 < (Fin.rev i).val := by simp [Fin.val_rev]; omega
        have hrev_lt : (Fin.rev i).val < n := by
          rw [Fin.val_rev]; omega
        rw [cdfDiff_interior P ξ hrev_pos hrev_lt, cdfDiff_interior P' ξ' hi0' hin']
        have hidx1 : Fin.rev (⟨(Fin.rev i).val, hrev_lt⟩ : Fin n) = ⟨i.val - 1, by omega⟩ := by
          ext; simp [Fin.val_rev]; omega
        have hidx2 : Fin.rev (⟨(Fin.rev i).val - 1, by omega⟩ : Fin n) = ⟨i.val, hin'⟩ := by
          ext; simp [Fin.val_rev]; omega
        simp only [ξ, PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply, P', hidx1, hidx2,
          neg_div, stefanCDF_neg]
        ring
  have hξ_E : stefanEnergy P ξ = stefanEnergy P' ξ' := by
    rw [stefanEnergy_def, stefanEnergy_def]
    congr 1
    · congr 1
      refine (Finset.sum_bijective Fin.rev Fin.rev_involutive.bijective
        (fun _ ↦ by simp) (fun i _ ↦ ?_)).symm
      rw [hξ_cdf i]
      have hu : P.u (Fin.rev i).succ - P.u (Fin.rev i).castSucc =
          P'.u i.succ - P'.u i.castSucc := by
        have h1 : Fin.rev i.succ = (Fin.rev i).castSucc := by
          ext; simp [Fin.val_rev]
        have h2 : Fin.rev i.castSucc = (Fin.rev i).succ := by
          ext; simp [Fin.val_rev]; have := i.isLt; omega
        dsimp only [P']
        rw [h1, h2]; ring
      dsimp only [P'] at *
      rw [hu]
    · refine (Finset.sum_bijective Fin.rev Fin.rev_involutive.bijective
        (fun _ ↦ by simp) (fun j _ ↦ ?_)).symm
      simp only [ξ, PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply, P',
        Fin.rev_rev, neg_sq]
  exact ⟨ξ, ⟨hξ_dom, hξ_E ▸ hξ'_E⟩, hξ_norm ▸ hξ'_norm⟩

private lemma tendsto_neg_log_one_sub_stefanCDF_sub_sq_atTop :
    Tendsto (fun x : ℝ ↦ -Real.log (1 - stefanCDF x) - x ^ 2 / 4) atTop atTop := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log (Real.sqrt Real.pi * x)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop (Real.sqrt_pos.mpr Real.pi_pos))
  have hadd := tendsto_neg_log_one_sub_stefanCDF_sub_atTop.add_atTop hlog
  refine hadd.congr' (Eventually.of_forall fun x ↦ by ring)

private lemma tendsto_neg_log_stefanCDF_sub_sq_atBot :
    Tendsto (fun x : ℝ ↦ -Real.log (stefanCDF x) - x ^ 2 / 4) atBot atTop := by
  have hcomp := tendsto_neg_log_one_sub_stefanCDF_sub_sq_atTop.comp tendsto_neg_atBot_atTop
  refine hcomp.congr' (Eventually.of_forall fun x ↦ ?_)
  simp only [Function.comp_apply, stefanCDF_neg, sub_sub_cancel, neg_sq]

private lemma coercivityCond_of_isBounded_sublevelSet {n : ℕ} (P : StefanParams n) (c : ℝ)
    (hbdd : Bornology.IsBounded (sublevelSet P c)) : CoercivityCond P := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  refine ⟨fun r ↦ ?_, fun l ↦ ?_⟩
  · by_contra hneg
    push Not at hneg
    obtain ⟨ξ, hξ_mem, hξ_norm⟩ := ray_upper_unbounded P r hneg c (max C 0 + 1)
    have hle := hC ξ hξ_mem
    linarith [le_max_left C 0]
  · by_contra hneg
    push Not at hneg
    obtain ⟨ξ, hξ_mem, hξ_norm⟩ := ray_lower_unbounded P l hneg c (max C 0 + 1)
    have hle := hC ξ hξ_mem
    linarith [le_max_left C 0]

private lemma tendsto_add_atTop_atTop {α : Type*} {f g : α → ℝ} {l : Filter α}
    (hf : Tendsto f l atTop) (hg : Tendsto g l atTop) :
    Tendsto (fun x ↦ f x + g x) l atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [hf.eventually (eventually_ge_atTop b), hg.eventually (eventually_ge_atTop 0)]
    with x hx1 hx2
  linarith

private lemma tendsto_sum_atTop {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop atTop) (hs : s.Nonempty) :
    Tendsto (fun m ↦ ∑ i ∈ s, f i m) atTop atTop := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    by_cases hse : s.Nonempty
    · exact tendsto_add_atTop_atTop (hf a (Finset.mem_insert_self a s))
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hse)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hse]
      simpa using hf a (Finset.mem_insert_self a s)

private lemma subseq_tail_partition {n : ℕ} {η : ℕ → EuclideanSpace ℝ (Fin n)}
    (hη_dom : ∀ m : ℕ, η m ∈ stefanDomain n)
    (hη_coord : ∀ j : Fin n,
      Tendsto (fun m ↦ (η m).ofLp j) atTop atTop ∨
      Tendsto (fun m ↦ (η m).ofLp j) atTop atBot ∨
      ∃ L : ℝ, Tendsto (fun m ↦ (η m).ofLp j) atTop (𝓝 L)) :
    ∃ r l : ℕ, r ≤ l ∧ l ≤ n ∧
      (∀ j : Fin n, j.val < r → Tendsto (fun m ↦ (η m).ofLp j) atTop atBot) ∧
      (∀ j : Fin n, l ≤ j.val → Tendsto (fun m ↦ (η m).ofLp j) atTop atTop) ∧
      (∀ j : Fin n, r ≤ j.val → j.val < l →
        ∃ L : ℝ, Tendsto (fun m ↦ (η m).ofLp j) atTop (𝓝 L)) := by
  classical
  let B : Finset (Fin n) :=
    Finset.univ.filter fun j : Fin n ↦ Tendsto (fun m ↦ (η m).ofLp j) atTop atBot
  let T : Finset (Fin n) :=
    Finset.univ.filter fun j : Fin n ↦ Tendsto (fun m ↦ (η m).ofLp j) atTop atTop
  have mem_B : ∀ j : Fin n, j ∈ B ↔ Tendsto (fun m ↦ (η m).ofLp j) atTop atBot := by
    intro j; simp [B]
  have mem_T : ∀ j : Fin n, j ∈ T ↔ Tendsto (fun m ↦ (η m).ofLp j) atTop atTop := by
    intro j; simp [T]
  let r : ℕ := B.card
  let l : ℕ := n - T.card
  have hBT_disj : Disjoint B T := by
    rw [Finset.disjoint_left]
    intro j hjB hjT
    rw [mem_B] at hjB
    rw [mem_T] at hjT
    obtain ⟨m, hm1, hm2⟩ :=
      ((hjB.eventually (eventually_le_atBot (-1))).and
        (hjT.eventually (eventually_ge_atTop 1))).exists
    linarith
  have hr_le_l : r ≤ l := by
    have hcard : B.card + T.card ≤ n := by
      have hu := Finset.card_union_of_disjoint hBT_disj
      have hle : (B ∪ T).card ≤ Finset.univ.card := Finset.card_le_univ _
      rw [Finset.card_univ, Fintype.card_fin] at hle
      omega
    dsimp only [r, l]; omega
  have hl_le_n : l ≤ n := Nat.sub_le n T.card
  have hB_down : ∀ {i j : Fin n}, i ≤ j → j ∈ B → i ∈ B := by
    intro i j hij hjB
    rw [mem_B] at hjB ⊢
    exact tendsto_atBot_mono (fun m ↦ (stefanDomain_strictMono (hη_dom m)).monotone hij) hjB
  have hT_up : ∀ {i j : Fin n}, i ≤ j → i ∈ T → j ∈ T := by
    intro i j hij hiT
    rw [mem_T] at hiT ⊢
    exact tendsto_atTop_mono (fun m ↦ (stefanDomain_strictMono (hη_dom m)).monotone hij) hiT
  have hB_eq : B = Finset.univ.filter (fun i : Fin n ↦ i.val < r) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hiB
      have hsub : Finset.univ.filter (fun j : Fin n ↦ j.val < i.val + 1) ⊆ B := fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact hB_down (Fin.mk_le_mk.mpr (by omega)) hiB
      have hc := Finset.card_le_card hsub
      rw [card_fin_lt (i.val + 1) (by have := i.isLt; omega)] at hc
      dsimp only [r]; omega
    · intro hir
      by_contra hiB
      have hsub : B ⊆ Finset.univ.filter (fun j : Fin n ↦ j.val < i.val) := by
        intro j hjB
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hle
        exact hiB (hB_down (Fin.mk_le_mk.mpr (Nat.le_of_not_lt hle)) hjB)
      have hc := Finset.card_le_card hsub
      rw [card_fin_lt i.val i.isLt.le] at hc
      dsimp only [r] at hir; omega
  have hT_eq : T = Finset.univ.filter (fun i : Fin n ↦ l ≤ i.val) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hT_le_n : T.card ≤ n := by simpa using Finset.card_le_univ T
    constructor
    · intro hiT
      have hsub : Finset.univ.filter (fun j : Fin n ↦ i.val ≤ j.val) ⊆ T := fun j hj ↦
        hT_up (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hj).2) hiT
      have hc := Finset.card_le_card hsub
      rw [card_fin_ge i.val i.isLt.le] at hc
      dsimp only [l]; omega
    · intro hli
      by_contra hiT
      have hsub : T ⊆ Finset.univ.filter (fun j : Fin n ↦ i.val + 1 ≤ j.val) := by
        intro j hjT
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hle
        exact hiT (hT_up (Fin.mk_le_mk.mpr (by omega)) hjT)
      have hc := Finset.card_le_card hsub
      rw [card_fin_ge (i.val + 1) i.isLt] at hc
      dsimp only [l] at hli; omega
  refine ⟨r, l, hr_le_l, hl_le_n, ?_, ?_, ?_⟩
  · intro j hj
    exact (mem_B j).mp (by rw [hB_eq, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hj⟩)
  · intro j hj
    exact (mem_T j).mp (by rw [hT_eq, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hj⟩)
  · intro j hjr hjl
    have hjB : j ∉ B := by rw [hB_eq, Finset.mem_filter]; omega
    have hjT : j ∉ T := by rw [hT_eq, Finset.mem_filter]; omega
    rcases hη_coord j with h1 | h2 | h3
    · exact absurd ((mem_T j).mpr h1) hjT
    · exact absurd ((mem_B j).mpr h2) hjB
    · exact h3

private lemma tail_nonempty_of_norm_atTop {n : ℕ} (hn : 1 ≤ n)
    {η : ℕ → EuclideanSpace ℝ (Fin n)}
    (hη_norm : Tendsto (fun m : ℕ ↦ ‖η m‖) atTop atTop)
    (hmid : ∀ j : Fin n, ∃ L : ℝ, Tendsto (fun m ↦ (η m).ofLp j) atTop (𝓝 L)) :
    False := by
  have hbdd_coord : ∀ j : Fin n, ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ, |(η m).ofLp j| ≤ M := fun j ↦ by
    obtain ⟨L, hL⟩ := hmid j
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hL.eventually (Metric.ball_mem_nhds L one_pos))
    let M₀ : ℝ := |L| + 1
    let M : ℝ := max M₀ (∑ m ∈ Finset.range m₀, |(η m).ofLp j|)
    have hM0 : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
    refine ⟨M, hM0, fun m ↦ ?_⟩
    by_cases hm : m < m₀
    · exact (Finset.single_le_sum (f := fun k ↦ |(η k).ofLp j|) (fun k _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr hm)).trans (le_max_right _ _)
    · have hball := hm₀ m (Nat.le_of_not_lt hm)
      rw [Real.dist_eq] at hball
      have : |(η m).ofLp j| ≤ M₀ := by linarith [(abs_sub_abs_le_abs_sub _ _).trans hball.le]
      exact this.trans (le_max_left _ _)
  have hall : ∃ M : ℝ, 0 ≤ M ∧ ∀ (j : Fin n) (m : ℕ), |(η m).ofLp j| ≤ M := by
    choose M hM0 hM using hbdd_coord
    refine ⟨∑ j : Fin n, M j, Finset.sum_nonneg fun j _ ↦ hM0 j, fun j m ↦ ?_⟩
    exact (hM j m).trans (Finset.single_le_sum (fun k _ ↦ hM0 k) (Finset.mem_univ j))
  obtain ⟨M, hM0, hM⟩ := hall
  have hnorm_bdd : ∀ m : ℕ, ‖η m‖ ≤ (n : ℝ) * M := fun m ↦ by
    have hsq : ‖η m‖ ^ 2 ≤ ((n : ℝ) * M) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum : ∑ j : Fin n, ‖(η m).ofLp j‖ ^ 2 ≤ ∑ _j : Fin n, M ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [Real.norm_eq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg ((η m).ofLp j), hM j m]) (hM j m)
      have hconst : ∑ _j : Fin n, M ^ 2 = (n : ℝ) * M ^ 2 := by simp
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      calc ∑ j : Fin n, ‖(η m).ofLp j‖ ^ 2 ≤ (n : ℝ) * M ^ 2 := hsum.trans_eq hconst
        _ ≤ (n : ℝ) ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_right hn_sq (sq_nonneg M)
        _ = ((n : ℝ) * M) ^ 2 := by ring
    nlinarith [norm_nonneg (η m), mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hM0]
  obtain ⟨m, hm⟩ := (hη_norm.eventually (eventually_gt_atTop ((n : ℝ) * M))).exists
  linarith [hnorm_bdd m]

private lemma tendsto_bottom_excess {n : ℕ} (P : StefanParams n)
    {η : ℕ → EuclideanSpace ℝ (Fin n)}
    (hη_dom : ∀ m : ℕ, η m ∈ stefanDomain n)
    {j : Fin n} (hj_bot : Tendsto (fun m ↦ (η m).ofLp j) atTop atBot) :
    Tendsto (fun m ↦ stefanEnergyTerm P j.castSucc (η m) -
      P.kappa j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc) *
        (η m).ofLp j ^ 2 / 4) atTop atTop := by
  have hlog_sub : ∀ m : ℕ,
      cdfDiff P (η m) j.castSucc ≤ stefanCDF ((η m).ofLp j / P.a j.castSucc) := fun m ↦ by
    by_cases hj0 : j.val = 0
    · have h0 : j.castSucc = 0 := by ext; simp [hj0]
      have hj_eq : j = ⟨0, P.hn⟩ := Fin.ext hj0
      rw [h0, cdfDiff_zero, hj_eq]
    · have hj_pos : 0 < j.castSucc.val := by simp; omega
      have hj_lt : j.castSucc.val < n := by simp
      rw [cdfDiff_interior P (η m) hj_pos hj_lt]
      have hidx1 : (⟨j.castSucc.val, hj_lt⟩ : Fin n) = j := by ext; simp
      rw [hidx1]
      linarith [stefanCDF_pos ((η m).ofLp ⟨j.castSucc.val - 1, by omega⟩ / P.a j.castSucc)]
  have hK : 0 < P.k j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc) := by
    have := P.k_mul_u_diff_pos j.castSucc; rwa [Fin.succ_castSucc] at this
  have ha : 0 < P.a j.castSucc := P.a_pos j.castSucc
  have harg : Tendsto (fun m ↦ (η m).ofLp j / P.a j.castSucc) atTop atBot :=
    hj_bot.atBot_div_const ha
  have htend := (tendsto_neg_log_stefanCDF_sub_sq_atBot.comp harg).const_mul_atTop hK
  refine tendsto_atTop_mono (fun m ↦ ?_) htend
  have hcd_pos : 0 < cdfDiff P (η m) j.castSucc := cdfDiff_pos P (hη_dom m) j.castSucc
  have hlog_le : -Real.log (stefanCDF ((η m).ofLp j / P.a j.castSucc)) ≤
      -Real.log (cdfDiff P (η m) j.castSucc) :=
    neg_le_neg (Real.log_le_log hcd_pos (hlog_sub m))
  rw [stefanEnergyTerm_def, P.kappa_def, Fin.succ_castSucc]
  have h1 : P.k j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc) *
        (-Real.log (stefanCDF ((η m).ofLp j / P.a j.castSucc)) -
          ((η m).ofLp j / P.a j.castSucc) ^ 2 / 4) ≤
      P.k j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc) *
        (-Real.log (cdfDiff P (η m) j.castSucc) -
          ((η m).ofLp j / P.a j.castSucc) ^ 2 / 4) :=
    mul_le_mul_of_nonneg_left (by linarith) hK.le
  refine h1.trans_eq ?_
  ring

private lemma tendsto_top_excess {n : ℕ} (P : StefanParams n)
    {η : ℕ → EuclideanSpace ℝ (Fin n)}
    (hη_dom : ∀ m : ℕ, η m ∈ stefanDomain n)
    {j : Fin n} (hj_top : Tendsto (fun m ↦ (η m).ofLp j) atTop atTop) :
    Tendsto (fun m ↦ stefanEnergyTerm P j.succ (η m) -
      P.kappa j.succ * (P.u j.succ.succ - P.u j.succ.castSucc) *
        (η m).ofLp j ^ 2 / 4) atTop atTop := by
  have hlog_sup : ∀ m : ℕ,
      cdfDiff P (η m) j.succ ≤ 1 - stefanCDF ((η m).ofLp j / P.a j.succ) := fun m ↦ by
    by_cases hjn : j.val = n - 1
    · have hn : j.succ = Fin.last n := by ext; simp [hjn]; have := P.hn; omega
      have hj_eq : j = ⟨n - 1, by have := P.hn; omega⟩ := Fin.ext hjn
      rw [hn, cdfDiff_last, hj_eq]
    · have hj_pos : 0 < j.succ.val := by simp
      have hj_lt : j.succ.val < n := by simp; omega
      rw [cdfDiff_interior P (η m) hj_pos hj_lt]
      have hidx2 : (⟨j.succ.val - 1, by omega⟩ : Fin n) = j := by ext; simp
      rw [hidx2]
      linarith [stefanCDF_lt_one ((η m).ofLp ⟨j.succ.val, hj_lt⟩ / P.a j.succ)]
  have hK : 0 < P.k j.succ * (P.u j.succ.succ - P.u j.succ.castSucc) :=
    P.k_mul_u_diff_pos j.succ
  have ha : 0 < P.a j.succ := P.a_pos j.succ
  have harg : Tendsto (fun m ↦ (η m).ofLp j / P.a j.succ) atTop atTop :=
    hj_top.atTop_div_const ha
  have htend := (tendsto_neg_log_one_sub_stefanCDF_sub_sq_atTop.comp harg).const_mul_atTop hK
  refine tendsto_atTop_mono (fun m ↦ ?_) htend
  have hcd_pos : 0 < cdfDiff P (η m) j.succ := cdfDiff_pos P (hη_dom m) j.succ
  have hlog_le : -Real.log (1 - stefanCDF ((η m).ofLp j / P.a j.succ)) ≤
      -Real.log (cdfDiff P (η m) j.succ) :=
    neg_le_neg (Real.log_le_log hcd_pos (hlog_sup m))
  rw [stefanEnergyTerm_def, P.kappa_def]
  have h1 : P.k j.succ * (P.u j.succ.succ - P.u j.succ.castSucc) *
        (-Real.log (1 - stefanCDF ((η m).ofLp j / P.a j.succ)) -
          ((η m).ofLp j / P.a j.succ) ^ 2 / 4) ≤
      P.k j.succ * (P.u j.succ.succ - P.u j.succ.castSucc) *
        (-Real.log (cdfDiff P (η m) j.succ) -
          ((η m).ofLp j / P.a j.succ) ^ 2 / 4) :=
    mul_le_mul_of_nonneg_left (by linarith) hK.le
  refine h1.trans_eq ?_
  ring

private lemma exists_bddBelow_mid_quad {n : ℕ} (P : StefanParams n)
    {η : ℕ → EuclideanSpace ℝ (Fin n)} (M_set : Finset (Fin n))
    (hmid : ∀ j ∈ M_set, ∃ L : ℝ, Tendsto (fun m ↦ (η m).ofLp j) atTop (𝓝 L)) :
    ∃ K_mid : ℝ, ∀ m : ℕ, K_mid ≤ ∑ j ∈ M_set, P.d j * (η m).ofLp j ^ 2 / 4 := by
  have heach : ∀ j ∈ M_set, ∃ K : ℝ, ∀ m : ℕ, K ≤ P.d j * (η m).ofLp j ^ 2 / 4 := by
    intro j hj
    obtain ⟨L, hL⟩ := hmid j hj
    have hquad : Tendsto (fun m ↦ P.d j * (η m).ofLp j ^ 2 / 4) atTop
        (𝓝 (P.d j * L ^ 2 / 4)) := ((hL.pow 2).const_mul (P.d j)).div_const 4
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp
      (hquad.eventually (Metric.ball_mem_nhds _ one_pos))
    let f : ℕ → ℝ := fun m ↦ P.d j * (η m).ofLp j ^ 2 / 4
    have hne_rng : (Finset.range (m₀ + 1)).Nonempty :=
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos m₀)⟩
    let K := min (P.d j * L ^ 2 / 4 - 1) ((Finset.range (m₀ + 1)).inf' hne_rng f)
    refine ⟨K, fun m ↦ ?_⟩
    by_cases hm : m ≤ m₀
    · exact (min_le_right _ _).trans
        (Finset.inf'_le f (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
    · have hball := hm₀ m (Nat.le_of_not_le hm)
      rw [Real.dist_eq] at hball
      exact (min_le_left _ _).trans (by linarith [(abs_lt.mp hball).1])
  choose! K hK using heach
  refine ⟨∑ j ∈ M_set, K j, fun m ↦ Finset.sum_le_sum fun j hj ↦ hK j hj m⟩

private lemma tendsto_tail_excess_sum {n : ℕ} (P : StefanParams n)
    {η : ℕ → EuclideanSpace ℝ (Fin n)}
    (hη_dom : ∀ m : ℕ, η m ∈ stefanDomain n)
    {r l : ℕ} (hr_or_l : 0 < r ∨ l < n)
    (hr_bot : ∀ j : Fin n, j.val < r → Tendsto (fun m ↦ (η m).ofLp j) atTop atBot)
    (hl_top : ∀ j : Fin n, l ≤ j.val → Tendsto (fun m ↦ (η m).ofLp j) atTop atTop) :
    Tendsto (fun m ↦
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < r),
        (stefanEnergyTerm P j.castSucc (η m) -
          P.kappa j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc) *
            (η m).ofLp j ^ 2 / 4)) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ l ≤ j.val),
        (stefanEnergyTerm P j.succ (η m) -
          P.kappa j.succ * (P.u j.succ.succ - P.u j.succ.castSucc) *
            (η m).ofLp j ^ 2 / 4))) atTop atTop := by
  let B : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < r
  let T : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ l ≤ j.val
  let f_B : Fin n → ℕ → ℝ := fun j m ↦ stefanEnergyTerm P j.castSucc (η m) -
    P.kappa j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc) * (η m).ofLp j ^ 2 / 4
  let f_T : Fin n → ℕ → ℝ := fun j m ↦ stefanEnergyTerm P j.succ (η m) -
    P.kappa j.succ * (P.u j.succ.succ - P.u j.succ.castSucc) * (η m).ofLp j ^ 2 / 4
  let Q_B : ℕ → ℝ := fun m ↦ ∑ j ∈ B, f_B j m
  let Q_T : ℕ → ℝ := fun m ↦ ∑ j ∈ T, f_T j m
  have hB_top_of : B.Nonempty → Tendsto Q_B atTop atTop := fun hBne ↦
    tendsto_sum_atTop B f_B (fun j hj ↦
      tendsto_bottom_excess P hη_dom (hr_bot j (Finset.mem_filter.mp hj).2)) hBne
  have hT_top_of : T.Nonempty → Tendsto Q_T atTop atTop := fun hTne ↦
    tendsto_sum_atTop T f_T (fun j hj ↦
      tendsto_top_excess P hη_dom (hl_top j (Finset.mem_filter.mp hj).2)) hTne
  rcases hr_or_l with hr0 | hln
  · have hBne : B.Nonempty := ⟨⟨0, P.hn⟩, by simp [B, hr0]⟩
    by_cases hTne : T.Nonempty
    · exact tendsto_add_atTop_atTop (hB_top_of hBne) (hT_top_of hTne)
    · have hQT0 : Q_T = 0 := by
        ext m; simp [Q_T, Finset.not_nonempty_iff_eq_empty.mp hTne]
      have hgoal : (fun m ↦ Q_B m + Q_T m) = Q_B := by ext m; simp [hQT0]
      change Tendsto (fun m ↦ Q_B m + Q_T m) atTop atTop
      rw [hgoal]
      exact hB_top_of hBne
  · have hTne : T.Nonempty := ⟨⟨n - 1, by have := P.hn; omega⟩, by simp [T]; omega⟩
    by_cases hBne : B.Nonempty
    · exact tendsto_add_atTop_atTop (hB_top_of hBne) (hT_top_of hTne)
    · have hQB0 : Q_B = 0 := by
        ext m; simp [Q_B, Finset.not_nonempty_iff_eq_empty.mp hBne]
      have hgoal : (fun m ↦ Q_B m + Q_T m) = Q_T := by ext m; simp [hQB0]
      change Tendsto (fun m ↦ Q_B m + Q_T m) atTop atTop
      rw [hgoal]
      exact hT_top_of hTne

private lemma coercivity_subseq_contradiction {n : ℕ} (P : StefanParams n)
    (hcoer : CoercivityCond P) (c : ℝ) {η : ℕ → EuclideanSpace ℝ (Fin n)}
    (hη_dom : ∀ m : ℕ, η m ∈ stefanDomain n)
    (hη_E : ∀ m : ℕ, stefanEnergy P (η m) ≤ c)
    {r l : ℕ} (hr_le_l : r ≤ l) (hl_le_n : l ≤ n) (hr_or_l : 0 < r ∨ l < n)
    (hr_bot : ∀ j : Fin n, j.val < r → Tendsto (fun m ↦ (η m).ofLp j) atTop atBot)
    (hl_top : ∀ j : Fin n, l ≤ j.val → Tendsto (fun m ↦ (η m).ofLp j) atTop atTop)
    (hmid_nhds : ∀ j : Fin n, r ≤ j.val → j.val < l →
      ∃ L : ℝ, Tendsto (fun m ↦ (η m).ofLp j) atTop (𝓝 L)) : False := by
  let B : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < r
  let T : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ l ≤ j.val
  let M_set : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ r ≤ j.val ∧ j.val < l
  have hr_le_n : r ≤ n := hr_le_l.trans hl_le_n
  obtain ⟨K_mid, hK_mid⟩ := exists_bddBelow_mid_quad P M_set fun j hj ↦
    let hj' := (Finset.mem_filter.mp hj).2; hmid_nhds j hj'.1 hj'.2
  have hQ_BT := tendsto_tail_excess_sum P hη_dom hr_or_l hr_bot hl_top
  have hB_neg : ∀ᶠ m in atTop, ∀ j : Fin n, j.val < r → (η m).ofLp j ≤ 0 :=
    eventually_all.mpr fun j ↦ by
      by_cases hj : j.val < r
      · exact ((hr_bot j hj).eventually (eventually_le_atBot 0)).mono fun _ hm _ ↦ hm
      · exact Eventually.of_forall fun _ h ↦ absurd h hj
  have hT_pos : ∀ᶠ m in atTop, ∀ j : Fin n, l ≤ j.val → 0 ≤ (η m).ofLp j :=
    eventually_all.mpr fun j ↦ by
      by_cases hj : l ≤ j.val
      · exact ((hl_top j hj).eventually (eventually_ge_atTop 0)).mono fun _ hm _ ↦ hm
      · exact Eventually.of_forall fun _ h ↦ absurd h hj
  obtain ⟨m, hm_neg, hm_pos, hm_big⟩ :=
    (hB_neg.and (hT_pos.and (hQ_BT.eventually (eventually_gt_atTop (c - K_mid))))).exists
  have hupper_nn : 0 ≤ ∑ j ∈ B,
      (P.kappa j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc) + P.d j) *
        ((η m).ofLp j ^ 2 / 4) := by
    refine upper_sum_by_parts_nonneg _ (fun j ↦ (η m).ofLp j ^ 2 / 4)
      (fun j ↦ by simpa only [← upperCoercivitySum_def] using hcoer.1 j)
      r hr_le_n (fun _ _ ↦ by positivity) fun j hj ↦ ?_
    have h1 : (η m).ofLp j < (η m).ofLp ⟨j.val + 1, lt_of_lt_of_le hj hr_le_n⟩ :=
      stefanDomain_strictMono (hη_dom m) (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
    have h2 : (η m).ofLp ⟨j.val + 1, lt_of_lt_of_le hj hr_le_n⟩ ≤ 0 := hm_neg _ hj
    nlinarith
  have hlower_nn : 0 ≤ ∑ j ∈ T,
      (P.kappa j.succ * (P.u j.succ.succ - P.u j.succ.castSucc) + P.d j) *
        ((η m).ofLp j ^ 2 / 4) := by
    refine lower_sum_by_parts_nonneg _ (fun j ↦ (η m).ofLp j ^ 2 / 4)
      (fun j ↦ by simpa only [← lowerCoercivitySum_def] using hcoer.2 j)
      l hl_le_n (fun _ _ ↦ by positivity) fun j hj1 hj2 ↦ ?_
    have h1 : (η m).ofLp j < (η m).ofLp ⟨j.val + 1, hj2⟩ :=
      stefanDomain_strictMono (hη_dom m) (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
    have h2 : 0 ≤ (η m).ofLp j := hm_pos j hj1
    nlinarith
  let phaseB : Finset (Fin (n + 1)) := B.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩
  let phaseT : Finset (Fin (n + 1)) := T.map ⟨Fin.succ, Fin.succ_injective n⟩
  have hphase_disj : Disjoint phaseB phaseT := by
    rw [Finset.disjoint_left]
    intro p hpB hpT
    simp only [phaseB, phaseT, Finset.mem_map, Function.Embedding.coeFn_mk] at hpB hpT
    obtain ⟨i, hiB, rfl⟩ := hpB
    obtain ⟨j, hjT, hij⟩ := hpT
    simp only [B, T, Finset.mem_filter, Finset.mem_univ, true_and] at hiB hjT
    have hval : i.val = j.val + 1 := congrArg Fin.val hij.symm
    omega
  have hlog_ge : ∑ j ∈ B, stefanEnergyTerm P j.castSucc (η m) +
      ∑ j ∈ T, stefanEnergyTerm P j.succ (η m) ≤
      ∑ i : Fin (n + 1), stefanEnergyTerm P i (η m) := by
    have hsum_le : ∑ i ∈ phaseB ∪ phaseT, stefanEnergyTerm P i (η m) ≤
        ∑ i : Fin (n + 1), stefanEnergyTerm P i (η m) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ by
        rw [stefanEnergyTerm_def, neg_mul_eq_mul_neg]
        exact mul_nonneg (P.k_mul_u_diff_pos i).le (neg_log_cdfDiff_pos P (hη_dom m) i).le
    rwa [Finset.sum_union hphase_disj, Finset.sum_map, Finset.sum_map] at hsum_le
  have hquad_eq : ∑ j : Fin n, P.d j * (η m).ofLp j ^ 2 / 4 =
      ∑ j ∈ B, P.d j * (η m).ofLp j ^ 2 / 4 +
      ∑ j ∈ T, P.d j * (η m).ofLp j ^ 2 / 4 +
      ∑ j ∈ M_set, P.d j * (η m).ofLp j ^ 2 / 4 := by
    have hpart1 : Disjoint B T := by
      rw [Finset.disjoint_left]
      intro j hjB hjT
      simp only [B, T, Finset.mem_filter, Finset.mem_univ, true_and] at hjB hjT
      omega
    have hpart2 : Disjoint (B ∪ T) M_set := by
      rw [Finset.disjoint_left]
      intro j hjBT hjM
      simp only [Finset.mem_union, B, T, M_set, Finset.mem_filter, Finset.mem_univ,
        true_and] at hjBT hjM
      omega
    have huniv : B ∪ T ∪ M_set = Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        B, T, M_set]
      omega
    rw [← huniv, Finset.sum_union hpart2, Finset.sum_union hpart1]
  have hE_gt : c < stefanEnergy P (η m) := by
    have h1 : (∑ j ∈ B, (stefanEnergyTerm P j.castSucc (η m) -
          P.kappa j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc) *
            (η m).ofLp j ^ 2 / 4)) +
        ∑ j ∈ B, (P.kappa j.castSucc * (P.u j.succ.castSucc - P.u j.castSucc.castSucc) + P.d j) *
          ((η m).ofLp j ^ 2 / 4) =
        ∑ j ∈ B, stefanEnergyTerm P j.castSucc (η m) +
          ∑ j ∈ B, P.d j * (η m).ofLp j ^ 2 / 4 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : (∑ j ∈ T, (stefanEnergyTerm P j.succ (η m) -
          P.kappa j.succ * (P.u j.succ.succ - P.u j.succ.castSucc) *
            (η m).ofLp j ^ 2 / 4)) +
        ∑ j ∈ T, (P.kappa j.succ * (P.u j.succ.succ - P.u j.succ.castSucc) + P.d j) *
          ((η m).ofLp j ^ 2 / 4) =
        ∑ j ∈ T, stefanEnergyTerm P j.succ (η m) +
          ∑ j ∈ T, P.d j * (η m).ofLp j ^ 2 / 4 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [stefanEnergy_eq_sum_terms, hquad_eq]
    dsimp only [B, T] at h1 h2 hupper_nn hlower_nn hlog_ge
    linarith [hK_mid m]
  linarith [hη_E m]

private lemma isBounded_sublevelSet_of_coercivityCond {n : ℕ} (P : StefanParams n)
    (hcoer : CoercivityCond P) (c : ℝ) : Bornology.IsBounded (sublevelSet P c) := by
  by_contra hnbdd
  rw [isBounded_iff_forall_norm_le] at hnbdd
  push Not at hnbdd
  have hex : ∀ m : ℕ, ∃ ξ ∈ sublevelSet P c, (m : ℝ) < ‖ξ‖ := fun m ↦ hnbdd (m : ℝ)
  choose ξ hξ_mem hξ_norm using hex
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := exists_subseq_all_coords ξ n le_rfl
  let η : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ ξ (φ m)
  have hη_dom : ∀ m : ℕ, η m ∈ stefanDomain n := fun m ↦ (hξ_mem (φ m)).1
  have hη_E : ∀ m : ℕ, stefanEnergy P (η m) ≤ c := fun m ↦ (hξ_mem (φ m)).2
  have hη_norm : Tendsto (fun m : ℕ ↦ ‖η m‖) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ ((Nat.cast_le (α := ℝ).mpr (hφ_mono.id_le m)).trans
      (hξ_norm (φ m)).le)) tendsto_natCast_atTop_atTop
  obtain ⟨r, l, hr_le_l, hl_le_n, hr_bot, hl_top, hmid_nhds⟩ :=
    subseq_tail_partition hη_dom fun j ↦ hφ_lim j j.isLt
  have hr_or_l : 0 < r ∨ l < n := by
    by_contra hnone
    have hr0 : r = 0 := by omega
    have hln : l = n := by omega
    exact tail_nonempty_of_norm_atTop P.hn hη_norm fun j ↦ hmid_nhds j (by omega) (by omega)
  exact coercivity_subseq_contradiction P hcoer c hη_dom hη_E hr_le_l hl_le_n hr_or_l
    hr_bot hl_top hmid_nhds

/-- **Lemma 1**: for every `c : ℝ`, the sublevel set `sublevelSet P c` is
bounded if and only if `CoercivityCond P` (`\label{coer1}` and `\label{coer2}`) holds. -/
theorem bounded_sublevelSet_iff {n : ℕ} (P : StefanParams n) :
    (∀ c : ℝ, Bornology.IsBounded (sublevelSet P c)) ↔ CoercivityCond P :=
  ⟨fun hbdd ↦ coercivityCond_of_isBounded_sublevelSet P 0 (hbdd 0),
   isBounded_sublevelSet_of_coercivityCond P⟩

/-- Remark following `Lemma 1` (line 173): boundedness of `sublevelSet P c` for *some* `c : ℝ`
already characterizes `CoercivityCond P`. -/
theorem exists_isBounded_sublevelSet_iff {n : ℕ} (P : StefanParams n) :
    (∃ c : ℝ, Bornology.IsBounded (sublevelSet P c)) ↔ CoercivityCond P :=
  ⟨fun ⟨c, hbdd⟩ ↦ coercivityCond_of_isBounded_sublevelSet P c hbdd,
   fun hcoer ↦ ⟨0, isBounded_sublevelSet_of_coercivityCond P hcoer 0⟩⟩

/-! ### Compactness of sublevel sets, global minimization, and existence (Theorems 1–2) -/

/-- **Theorem 1**: for every `c : ℝ`, the sublevel set `sublevelSet P c` is
compact if and only if `CoercivityCond P` (`\label{coer1}` and `\label{coer2}`) holds. -/
theorem isCompact_sublevelSet_iff {n : ℕ} (P : StefanParams n) :
    (∀ c : ℝ, IsCompact (sublevelSet P c)) ↔ CoercivityCond P := by
  refine ⟨fun hcmp ↦ (bounded_sublevelSet_iff P).mp fun c ↦ (hcmp c).isBounded,
    fun hcoer c ↦ ?_⟩
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp
    ((bounded_sublevelSet_iff P).mpr hcoer c)
  let R : ℝ := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right R₀ 0
  have hR : ∀ ξ ∈ sublevelSet P c, ‖ξ‖ ≤ R := fun ξ hξ ↦ (hR₀ ξ hξ).trans (le_max_left R₀ 0)
  let c₁ : ℝ := max (c + R ^ 2 / 4 * ∑ j : Fin n, max (-P.d j) 0) 0
  have hc₁_nonneg : 0 ≤ c₁ := le_max_right _ _
  let α : ℝ := Finset.univ.inf' Finset.univ_nonempty
    fun i : Fin (n + 1) ↦ P.k i * (P.u i.succ - P.u i.castSucc)
  have hα_pos : 0 < α :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ P.k_mul_u_diff_pos i
  let δ : ℝ := Real.exp (-c₁ / α)
  have hδ_pos : 0 < δ := Real.exp_pos _
  let a_min : ℝ := Finset.univ.inf' Finset.univ_nonempty P.a
  have ha_min_pos : 0 < a_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ P.a_pos i
  let δ₁ : ℝ := δ * a_min
  have hδ₁_pos : 0 < δ₁ := mul_pos hδ_pos ha_min_pos
  let K : Set (EuclideanSpace ℝ (Fin n)) :=
    Metric.closedBall 0 R ∩
      {ξ | ∀ j : Fin (n - 1), δ₁ ≤ ξ.ofLp ⟨j.val + 1, by omega⟩ - ξ.ofLp ⟨j.val, by omega⟩}
  have hK_sub_dom : K ⊆ stefanDomain n := fun ξ hξ ↦ mem_stefanDomain_iff.mpr fun j ↦ by
    have h := hξ.2 j
    linarith
  have hsub_K : sublevelSet P c ⊆ K := by
    intro ξ hξ
    refine ⟨by simp [Metric.mem_closedBall, dist_zero_right, hR ξ hξ], fun j ↦ ?_⟩
    have hξ_dom : ξ ∈ stefanDomain n := (mem_sublevelSet_iff.mp hξ).1
    have hξ_E : stefanEnergy P ξ ≤ c := (mem_sublevelSet_iff.mp hξ).2
    have hquad_ge : -(R ^ 2 / 4 * ∑ j : Fin n, max (-P.d j) 0) ≤
        ∑ j : Fin n, P.d j * ξ.ofLp j ^ 2 / 4 := by
      have hrewrite : -(R ^ 2 / 4 * ∑ j : Fin n, max (-P.d j) 0) =
          ∑ j : Fin n, -(max (-P.d j) 0 * R ^ 2 / 4) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hrewrite]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hsq : ξ.ofLp k ^ 2 ≤ R ^ 2 := by
        have hk : |ξ.ofLp k| ≤ R :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ξ k).trans (hR ξ hξ)
        exact sq_le_sq' (neg_le_of_abs_le hk) (le_of_abs_le hk)
      have hd : -P.d k ≤ max (-P.d k) 0 := le_max_left _ _
      have hmul : -P.d k * ξ.ofLp k ^ 2 ≤ max (-P.d k) 0 * R ^ 2 :=
        mul_le_mul hd hsq (sq_nonneg _) (le_max_right _ _)
      linarith
    have hsum_terms : ∑ i : Fin (n + 1), stefanEnergyTerm P i ξ ≤ c₁ := by
      have hE := hξ_E
      rw [stefanEnergy_eq_sum_terms] at hE
      exact le_trans (by linarith) (le_max_left _ _)
    let i : Fin (n + 1) := ⟨j.val + 1, by omega⟩
    have hterm_le : stefanEnergyTerm P i ξ ≤ c₁ :=
      (Finset.single_le_sum (fun m _ ↦ by
        rw [stefanEnergyTerm_def, neg_mul_eq_mul_neg]
        exact mul_nonneg (P.k_mul_u_diff_pos m).le (neg_log_cdfDiff_pos P hξ_dom m).le)
        (Finset.mem_univ i)).trans hsum_terms
    have hcd_ge_δ : δ ≤ cdfDiff P ξ i := by
      have hα_le : α ≤ P.k i * (P.u i.succ - P.u i.castSucc) :=
        Finset.inf'_le _ (Finset.mem_univ i)
      have hlog_pos : 0 < -Real.log (cdfDiff P ξ i) := neg_log_cdfDiff_pos P hξ_dom i
      have hmul_le : α * (-Real.log (cdfDiff P ξ i)) ≤ c₁ := by
        have := mul_le_mul_of_nonneg_right hα_le hlog_pos.le
        rw [stefanEnergyTerm_def, neg_mul_eq_mul_neg] at hterm_le
        exact this.trans hterm_le
      have hlog_le : -c₁ / α ≤ Real.log (cdfDiff P ξ i) := by
        rw [div_le_iff₀ hα_pos]; linarith
      calc δ = Real.exp (-c₁ / α) := rfl
        _ ≤ Real.exp (Real.log (cdfDiff P ξ i)) := Real.exp_le_exp.mpr hlog_le
        _ = cdfDiff P ξ i := Real.exp_log (cdfDiff_pos P hξ_dom i)
    have hi0 : 0 < i.val := by simp [i]
    have hin : i.val < n := by simp [i]; omega
    have hcd_eq := cdfDiff_interior P ξ hi0 hin
    have hyx : ξ.ofLp ⟨j.val, by omega⟩ / P.a i ≤ ξ.ofLp ⟨j.val + 1, by omega⟩ / P.a i :=
      div_le_div_of_nonneg_right (mem_stefanDomain_iff.mp hξ_dom j).le (P.a_pos i).le
    have hlip := stefanCDF_sub_le hyx
    have hidx1 : (⟨i.val, hin⟩ : Fin n) = ⟨j.val + 1, by omega⟩ := rfl
    have hidx2 : (⟨i.val - 1, by omega⟩ : Fin n) = ⟨j.val, by omega⟩ := by ext; simp [i]
    rw [hidx1, hidx2] at hcd_eq
    have ha_le : a_min ≤ P.a i := Finset.inf'_le _ (Finset.mem_univ i)
    have hdiv_ge : δ ≤ (ξ.ofLp ⟨j.val + 1, by omega⟩ - ξ.ofLp ⟨j.val, by omega⟩) / P.a i := by
      linarith [hcd_ge_δ, hcd_eq, hlip, sub_div (ξ.ofLp ⟨j.val + 1, by omega⟩)
        (ξ.ofLp ⟨j.val, by omega⟩) (P.a i)]
    have hmul_ge : δ * P.a i ≤ ξ.ofLp ⟨j.val + 1, by omega⟩ - ξ.ofLp ⟨j.val, by omega⟩ :=
      (le_div_iff₀ (P.a_pos i)).mp hdiv_ge
    exact (mul_le_mul_of_nonneg_left ha_le hδ_pos.le).trans hmul_ge
  have hK_compact : IsCompact K := by
    refine (isCompact_closedBall 0 R).inter_right ?_
    rw [show {ξ : EuclideanSpace ℝ (Fin n) |
        ∀ j : Fin (n - 1), δ₁ ≤ ξ.ofLp ⟨j.val + 1, by omega⟩ - ξ.ofLp ⟨j.val, by omega⟩} =
        ⋂ j : Fin (n - 1), {ξ : EuclideanSpace ℝ (Fin n) |
          δ₁ ≤ ξ.ofLp ⟨j.val + 1, by omega⟩ - ξ.ofLp ⟨j.val, by omega⟩} by
      ext ξ; simp]
    refine isClosed_iInter fun j ↦ isClosed_le continuous_const ?_
    have p1 : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ξ.ofLp ⟨j.val + 1, by omega⟩) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) ⟨j.val + 1, by omega⟩).continuous
    have p0 : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ξ.ofLp ⟨j.val, by omega⟩) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) ⟨j.val, by omega⟩).continuous
    exact p1.sub p0
  have hsub_eq : sublevelSet P c = K ∩ stefanEnergy P ⁻¹' Set.Iic c := by
    ext ξ
    simp only [mem_sublevelSet_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hsub_K ⟨h1, h2⟩, h2⟩, fun ⟨hK, h2⟩ ↦ ⟨hK_sub_dom hK, h2⟩⟩
  rw [hsub_eq]
  have hclosed : IsClosed (K ∩ stefanEnergy P ⁻¹' Set.Iic c) :=
    ((continuousOn_stefanEnergy P).mono hK_sub_dom).preimage_isClosed_of_isClosed
      hK_compact.isClosed isClosed_Iic
  exact hK_compact.of_isClosed_subset hclosed Set.inter_subset_left

/-- Global energy minimization (`Theorem 1`): under `CoercivityCond P`,
`stefanEnergy P` attains its global minimum on `stefanDomain n`. -/
theorem exists_isMinOn_stefanEnergy {n : ℕ} (P : StefanParams n) (hcoer : CoercivityCond P) :
    ∃ ξ₀ ∈ stefanDomain n, IsMinOn (stefanEnergy P) (stefanDomain n) ξ₀ := by
  obtain ⟨ξ₁, hξ₁⟩ := stefanDomain_nonempty n
  let c : ℝ := stefanEnergy P ξ₁
  have hne : (sublevelSet P c).Nonempty := ⟨ξ₁, hξ₁, le_rfl⟩
  have hcmp : IsCompact (sublevelSet P c) := (isCompact_sublevelSet_iff P).mpr hcoer c
  have hcont : ContinuousOn (stefanEnergy P) (sublevelSet P c) :=
    (continuousOn_stefanEnergy P).mono (fun _ h ↦ h.1)
  obtain ⟨ξ₀, hξ₀, hmin⟩ := hcmp.exists_isMinOn hne hcont
  refine ⟨ξ₀, hξ₀.1, fun ξ hξ ↦ ?_⟩
  by_cases hle : stefanEnergy P ξ ≤ c
  · exact hmin ⟨hξ, hle⟩
  · exact hξ₀.2.trans (lt_of_not_ge hle).le

/-- Existence of a solution to the free-boundary system under `CoercivityCond P`. -/
theorem exists_freeBoundaryEq_of_coercivity {n : ℕ} (P : StefanParams n)
    (hcoer : CoercivityCond P) :
    ∃ ξ₀ ∈ stefanDomain n, StefanFreeBoundaryEq P ξ₀ := by
  obtain ⟨ξ₀, hξ₀, hmin⟩ := exists_isMinOn_stefanEnergy P hcoer
  have hloc : IsLocalMin (stefanEnergy P) ξ₀ :=
    hmin.isLocalMin ((isOpen_stefanDomain n).mem_nhds hξ₀)
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
      ((EuclideanSpace.equiv (Fin n) ℝ).symm (stefanEnergyGradCoord P ξ₀)) = 0 :=
    hloc.hasFDerivAt_eq_zero (hasGradientAt_stefanEnergy P hξ₀).hasFDerivAt
  have hgrad_coord : (EuclideanSpace.equiv (Fin n) ℝ).symm (stefanEnergyGradCoord P ξ₀) = 0 :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
      (hdual.trans (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).map_zero.symm)
  have hgrad_zero : gradient (stefanEnergy P) ξ₀ = 0 :=
    (gradient_stefanEnergy P hξ₀).trans hgrad_coord
  exact ⟨ξ₀, hξ₀, (gradient_stefanEnergy_eq_zero_iff P hξ₀).mp hgrad_zero⟩

/-- **Theorem 2**: under `CoercivityCond P` (`\label{coer1}` and `\label{coer2}`),
there exists a self-similar increasing classical solution of the multi-phase Stefan–Riemann
problem,,. -/
theorem exists_classical_selfSimilar_stefanSolution {n : ℕ} (P : StefanParams n)
    (hcoer : CoercivityCond P) :
    ∃ ξ₀ ∈ stefanDomain n,
      IsClassicalStefanSolution P (stefanSelfSimilar P ξ₀) (fun j t ↦ ξ₀.ofLp j * Real.sqrt t) := by
  obtain ⟨ξ₀, hξ₀, hfb⟩ := exists_freeBoundaryEq_of_coercivity P hcoer
  exact ⟨ξ₀, hξ₀, (isClassicalStefanSolution_selfSimilar_iff P hξ₀).mpr hfb⟩

end Papers.arxiv_2308_07055

end
