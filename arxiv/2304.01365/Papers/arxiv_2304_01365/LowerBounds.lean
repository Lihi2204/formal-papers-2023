module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun-Han Li, Ryan Gabrys, Jin Sima, Ilan
   Shomorony, Olgica Milenkovic, "Finding a Burst of Positives via Nonadaptive Semiquantitative
   Group Testing", arXiv:2304.01365 (v1), https://arxiv.org/abs/2304.01365v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2304_01365.Formulation
import Mathlib.Tactic

/-!
# Fundamental Lower Bounds for Nonadaptive Semiquantitative Burst Group Testing

This module formalizes Section III ("Lower Bounds") of Yun-Han Li, Ryan Gabrys, Jin Sima,
Ilan Shomorony, and Olgica Milenkovic, *"Finding a Burst of Positives via Nonadaptive
Semiquantitative Group Testing"* (`arXiv:2304.01365v1`), under standard Lean axioms.

## Main declarations

* Existence of baseline nonadaptive measurement matrices (inhabitation of the measurement count
  sets for `minMeasFixed` and `minMeasBounded`):
  - `fixedWindowMatrix`, `solvesFixedBurst_fixedWindowMatrix`, `exists_solvesFixedBurst`:
    whenever $0 < s$ and $\eta_1 \le \ell$, the $n \times n$ window matrix of width $\eta_1$ solves
    $B(n, \ell, \underline{\eta})$.
  - `idMatrix`, `solvesBoundedBurst_idMatrix`, `exists_solvesBoundedBurst`:
    whenever $0 < s$ and $\eta_1 = 1$, the $n \times n$ identity matrix solves
    $B(n, \le \ell, \underline{\eta})$.
* Fixed-length burst lower bounds:
  - `card_fixedBurst_le_pow_of_solvesFixedBurst`, `clog_le_of_solvesFixedBurst`:
    the $(s+1)$-ary counting lower bound $n - \ell + 1 \le (s + 1)^m$ and
    $\lceil \log_{s+1}(n - \ell + 1) \rceil \le m$.
  - `le_mul_two_eta_of_solvesFixedBurst`, `ceil_div_two_eta_le_of_solvesFixedBurst`:
    the window-shift threshold saturation lower bound $\ell \le m \cdot (2 \eta_s)$ and
    $\lceil \frac{\ell}{2\eta_s} \rceil \le m$ when $2\ell \le n$.
  - `theorem_LB_fix`, `minMeasFixed_ge_max`:
    combined fixed-length lower bound
    $\max(\lceil \log_{s+1}(n - \ell + 1) \rceil, \lceil \frac{\ell}{2\eta_s} \rceil) \le
    m^*_{B(n, \ell, \underline{\eta})}$.
* Bounded-length burst lower bounds:
  - `le_two_pow_of_solvesBoundedBurst`, `clog_two_le_of_solvesBoundedBurst`:
    the binary single-element burst counting lower bound $n \le 2^m$ and
    $\lceil \log_2 n \rceil \le m$.
  - `le_mul_eta_of_solvesBoundedBurst`, `ceil_div_eta_le_of_solvesBoundedBurst`:
    the prefix-burst threshold saturation lower bound $\ell \le m \cdot \eta_s$ and
    $\lceil \frac{\ell}{\eta_s} \rceil \le m$.
  - `theorem_LB_variable`, `minMeasBounded_ge_max`:
    combined bounded-length lower bound
    $\max(\lceil \log_2 n \rceil, \lceil \frac{\ell}{\eta_s} \rceil) \le
    m^*_{B(n, \le \ell, \underline{\eta})}$.

## Source correspondence

* Theorem 1, fixed-length lower bound (`sec_limits.tex`, lines 3–17):
  `card_fixedBurst_le_pow_of_solvesFixedBurst`, `clog_le_of_solvesFixedBurst`,
  `le_mul_two_eta_of_solvesFixedBurst`, `ceil_div_two_eta_le_of_solvesFixedBurst`,
  `theorem_LB_fix`, `minMeasFixed_ge_max`.
* Theorem 1, bounded-length lower bound (`sec_limits.tex`, lines 3–13):
  `le_two_pow_of_solvesBoundedBurst`, `clog_two_le_of_solvesBoundedBurst`,
  `le_mul_eta_of_solvesBoundedBurst`, `ceil_div_eta_le_of_solvesBoundedBurst`,
  `theorem_LB_variable`, `minMeasBounded_ge_max`.
-/

public section

namespace Papers.arxiv_2304_01365

/-! ### Helper Combinatorial Lemmas -/

private theorem ceil_div_le_of_le_mul {a b m : ℕ} (hb : 0 < b) (h : a ≤ m * b) :
    (a + b - 1) / b ≤ m := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hb, Nat.succ_mul]
  omega

private theorem card_filter_Ico_fin (n a len : ℕ) (h : a + len ≤ n) :
    (Finset.univ.filter (fun k : Fin n ↦ a ≤ k.1 ∧ k.1 < a + len)).card = len := by
  have hbij :
      (Finset.univ.filter (fun k : Fin n ↦ a ≤ k.1 ∧ k.1 < a + len)).card =
        (Finset.range len).card := by
    refine Finset.card_bij (fun k _ ↦ k.1 - a) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact Finset.mem_range.mpr (by omega)
    · intro k₁ hk₁ k₂ hk₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      exact Fin.ext (by omega)
    · intro d hd
      rw [Finset.mem_range] at hd
      refine ⟨⟨a + d, by omega⟩, ?_, by dsimp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  simpa using hbij

private theorem sum_comp_le_sum_of_inj {α β : Type*}
    {S : Finset α} {T : Finset β} (f : β → ℕ) (g : α → β)
    (hsub : ∀ a ∈ S, g a ∈ T) (hinj : ∀ a₁ ∈ S, ∀ a₂ ∈ S, g a₁ = g a₂ → a₁ = a₂) :
    ∑ a ∈ S, f (g a) ≤ ∑ b ∈ T, f b := by
  classical
  rw [← Finset.sum_image hinj]
  exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hsub)

private theorem sum_lt_lt_of_lt {ℓ : ℕ} (v : Fin ℓ → ℕ) {j₁ j₂ : Fin ℓ}
    (hj : j₁ < j₂) (hv : 0 < v j₁) :
    (∑ k : Fin ℓ with k < j₁, v k) < ∑ k : Fin ℓ with k < j₂, v k := by
  let S₁ := Finset.univ.filter (fun k : Fin ℓ ↦ k < j₁)
  let S₂ := Finset.univ.filter (fun k : Fin ℓ ↦ k < j₂)
  have hj₁ : j₁ ∉ S₁ := by simp [S₁]
  have hsub : insert j₁ S₁ ⊆ S₂ := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂] at hk ⊢
    rcases hk with rfl | hk
    · exact hj
    · exact lt_trans hk hj
  have hle : ∑ k ∈ insert j₁ S₁, v k ≤ ∑ k ∈ S₂, v k :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_insert hj₁] at hle
  change v j₁ + (∑ k : Fin ℓ with k < j₁, v k) ≤ ∑ k : Fin ℓ with k < j₂, v k at hle
  omega

private theorem sum_gt_lt_of_lt {ℓ : ℕ} (v : Fin ℓ → ℕ) {j₁ j₂ : Fin ℓ}
    (hj : j₁ < j₂) (hv : 0 < v j₂) :
    (∑ k : Fin ℓ with j₂ < k, v k) < ∑ k : Fin ℓ with j₁ < k, v k := by
  let T₁ := Finset.univ.filter (fun k : Fin ℓ ↦ j₁ < k)
  let T₂ := Finset.univ.filter (fun k : Fin ℓ ↦ j₂ < k)
  have hj₂ : j₂ ∉ T₂ := by simp [T₂]
  have hsub : insert j₂ T₂ ⊆ T₁ := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, T₁, T₂] at hk ⊢
    rcases hk with rfl | hk
    · exact hj
    · exact lt_trans hj hk
  have hle : ∑ k ∈ insert j₂ T₂, v k ≤ ∑ k ∈ T₁, v k :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_insert hj₂] at hle
  change v j₂ + (∑ k : Fin ℓ with j₂ < k, v k) ≤ ∑ k : Fin ℓ with j₁ < k, v k at hle
  omega

private theorem card_filter_lt_sum_le {ℓ : ℕ} (v : Fin ℓ → ℕ) (B : ℕ) :
    (Finset.univ.filter
      (fun j : Fin ℓ ↦ 0 < v j ∧ (∑ k : Fin ℓ with k < j, v k) < B)).card ≤ B := by
  calc
    (Finset.univ.filter
      (fun j : Fin ℓ ↦ 0 < v j ∧ (∑ k : Fin ℓ with k < j, v k) < B)).card
      ≤ (Finset.range B).card := by
        refine Finset.card_le_card_of_injOn (fun j ↦ ∑ k : Fin ℓ with k < j, v k) ?_ ?_
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr hj.2
        · intro j₁ hj₁ j₂ hj₂ hEq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
          · exact absurd hEq (ne_of_lt (sum_lt_lt_of_lt v hlt hj₁.1))
          · rfl
          · exact absurd hEq (ne_of_gt (sum_lt_lt_of_lt v hgt hj₂.1))
    _ = B := Finset.card_range B

private theorem card_filter_gt_sum_le {ℓ : ℕ} (v : Fin ℓ → ℕ) (B : ℕ) :
    (Finset.univ.filter
      (fun j : Fin ℓ ↦ 0 < v j ∧ (∑ k : Fin ℓ with j < k, v k) < B)).card ≤ B := by
  calc
    (Finset.univ.filter
      (fun j : Fin ℓ ↦ 0 < v j ∧ (∑ k : Fin ℓ with j < k, v k) < B)).card
      ≤ (Finset.range B).card := by
        refine Finset.card_le_card_of_injOn (fun j ↦ ∑ k : Fin ℓ with j < k, v k) ?_ ?_
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr hj.2
        · intro j₁ hj₁ j₂ hj₂ hEq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
          · exact absurd hEq (ne_of_gt (sum_gt_lt_of_lt v hlt hj₂.1))
          · rfl
          · exact absurd hEq (ne_of_lt (sum_gt_lt_of_lt v hgt hj₁.1))
    _ = B := Finset.card_range B

/-! ### Existence of Solving Measurement Matrices -/

/-- The $n \times n$ sliding-window binary matrix whose row $r$ tests the contiguous window of
width $w$ starting at index $r$. -/
def fixedWindowMatrix (n w : ℕ) : Fin n → Fin n → ℕ :=
  fun r k ↦ if r.1 ≤ k.1 ∧ k.1 < r.1 + w then 1 else 0

@[simp]
theorem fixedWindowMatrix_apply (n w : ℕ) (r k : Fin n) :
    fixedWindowMatrix n w r k = if r.1 ≤ k.1 ∧ k.1 < r.1 + w then 1 else 0 := by
  rfl

theorem isBinaryMatrix_fixedWindowMatrix (n w : ℕ) :
    IsBinaryMatrix (fixedWindowMatrix n w) := by
  intro r k
  simp only [fixedWindowMatrix_apply]
  split_ifs <;> simp

private theorem fixedWindowMatrix_outcome_ne_of_lt {n ℓ s : ℕ} (T : Thresholds s n)
    (hs : 0 < s) (hη : T.η ⟨0, hs⟩ ≤ ℓ) {i j : ℕ}
    (hi : i + ℓ ≤ n) (hij : i < j) :
    measOutcome T (fixedWindowMatrix n (T.η ⟨0, hs⟩)) (fixedBurstVec n ℓ i)
      ≠ measOutcome T (fixedWindowMatrix n (T.η ⟨0, hs⟩)) (fixedBurstVec n ℓ j) := by
  let η₁ := T.η ⟨0, hs⟩
  have hη₁_pos : 0 < η₁ := T.pos ⟨0, hs⟩
  have hi_lt : i < n := by omega
  let r : Fin n := ⟨i, hi_lt⟩
  let S : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ i ≤ k.1 ∧ k.1 < i + η₁)
  have hS_card : S.card = η₁ := card_filter_Ico_fin n i η₁ (by omega)
  have hr_mem : r ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, r]
    omega
  have h_apply_i : η₁ ≤ measApply (fixedWindowMatrix n η₁) (fixedBurstVec n ℓ i) r := by
    calc
      η₁ = ∑ _k ∈ S, 1 := by simp [hS_card]
      _ ≤ ∑ k ∈ S, fixedWindowMatrix n η₁ r k * fixedBurstVec n ℓ i k := by
        apply Finset.sum_le_sum
        intro k hk
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have h1 : fixedWindowMatrix n η₁ r k = 1 := by
          simp only [fixedWindowMatrix_apply, r, ite_eq_left_iff, not_and]
          omega
        have h2 : fixedBurstVec n ℓ i k = 1 := by
          simp only [fixedBurstVec_apply, ite_eq_left_iff, not_and]
          omega
        rw [h1, h2]
      _ ≤ ∑ k : Fin n, fixedWindowMatrix n η₁ r k * fixedBurstVec n ℓ i k :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ S)
  have h_apply_j : measApply (fixedWindowMatrix n η₁) (fixedBurstVec n ℓ j) r < η₁ := by
    have hsub :
        measApply (fixedWindowMatrix n η₁) (fixedBurstVec n ℓ j) r =
          ∑ k ∈ S.erase r, fixedWindowMatrix n η₁ r k * fixedBurstVec n ℓ j k := by
      symm
      apply Finset.sum_subset (Finset.subset_univ (S.erase r))
      intro k _ hk
      simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
        r] at hk
      by_cases hkr : k.1 = i
      · have hburst0 : fixedBurstVec n ℓ j k = 0 := by
          simp only [fixedBurstVec_apply, ite_eq_right_iff]
          omega
        rw [hburst0, mul_zero]
      · have hnot := hk (fun h ↦ hkr (congrArg Fin.val h))
        have hwin0 : fixedWindowMatrix n η₁ r k = 0 := by
          simp only [fixedWindowMatrix_apply, r, ite_eq_right_iff]
          omega
        rw [hwin0, zero_mul]
    have hle :
        ∑ k ∈ S.erase r, fixedWindowMatrix n η₁ r k * fixedBurstVec n ℓ j k ≤
          ∑ _k ∈ S.erase r, 1 := by
      apply Finset.sum_le_sum
      intro k _
      have h1 := (isBinaryMatrix_fixedWindowMatrix n η₁).le_one r k
      have h2 := fixedBurstVec_le_one n ℓ j k
      exact Nat.mul_le_mul h1 h2
    have hcard_erase : (S.erase r).card = η₁ - 1 := by
      rw [Finset.card_erase_of_mem hr_mem, hS_card]
    rw [hsub]
    calc
      ∑ k ∈ S.erase r, fixedWindowMatrix n η₁ r k * fixedBurstVec n ℓ j k
        ≤ ∑ _k ∈ S.erase r, 1 := hle
      _ = (S.erase r).card := by simp
      _ = η₁ - 1 := hcard_erase
      _ < η₁ := by omega
  intro hEq
  have hEq_r := congrFun hEq r
  simp only [measOutcome_apply] at hEq_r
  have hq_j : T.quantize (measApply (fixedWindowMatrix n η₁) (fixedBurstVec n ℓ j) r) = 0 :=
    (T.quantize_eq_zero_iff hs _).mpr h_apply_j
  have hq_i : T.quantize (measApply (fixedWindowMatrix n η₁) (fixedBurstVec n ℓ i) r) ≠ 0 := by
    rw [ne_eq, T.quantize_eq_zero_iff hs]
    omega
  exact hq_i (hEq_r.trans hq_j)

/-- Whenever $0 < s$ and $\eta_1 \le \ell$, the $n \times n$ sliding-window matrix of width
$\eta_1$ solves the fixed-length burst identification problem $B(n, \ell, \underline{\eta})$. -/
theorem solvesFixedBurst_fixedWindowMatrix {n ℓ s : ℕ} (T : Thresholds s n)
    (hs : 0 < s) (hη : T.η ⟨0, hs⟩ ≤ ℓ) :
    SolvesFixedBurst n ℓ T (fixedWindowMatrix n (T.η ⟨0, hs⟩)) := by
  refine ⟨isBinaryMatrix_fixedWindowMatrix n _, fun i j hi hj hij ↦ ?_⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact fixedWindowMatrix_outcome_ne_of_lt T hs hη hi hlt
  · exact absurd rfl hij
  · exact Ne.symm (fixedWindowMatrix_outcome_ne_of_lt T hs hη hj hgt)

/-- Whenever $0 < s$ and $\eta_1 \le \ell$, there exists a binary measurement matrix solving
$B(n, \ell, \underline{\eta})$. -/
theorem exists_solvesFixedBurst {n ℓ s : ℕ} (T : Thresholds s n)
    (hs : 0 < s) (hη : T.η ⟨0, hs⟩ ≤ ℓ) :
    ∃ m : ℕ, ∃ M : Fin m → Fin n → ℕ, SolvesFixedBurst n ℓ T M :=
  ⟨n, fixedWindowMatrix n (T.η ⟨0, hs⟩), solvesFixedBurst_fixedWindowMatrix T hs hη⟩

/-- The $n \times n$ binary identity measurement matrix testing each element individually. -/
def idMatrix (n : ℕ) : Fin n → Fin n → ℕ :=
  fun r k ↦ if r = k then 1 else 0

@[simp]
theorem idMatrix_apply (n : ℕ) (r k : Fin n) :
    idMatrix n r k = if r = k then 1 else 0 := by
  rfl

theorem isBinaryMatrix_idMatrix (n : ℕ) : IsBinaryMatrix (idMatrix n) := by
  intro r k
  simp only [idMatrix_apply]
  split_ifs <;> simp

theorem measApply_idMatrix {n : ℕ} (v : Fin n → ℕ) (r : Fin n) :
    measApply (idMatrix n) v r = v r := by
  simp [measApply_apply, measDot_def, idMatrix_apply]

/-- Whenever $0 < s$ and $\eta_1 = 1$, the $n \times n$ identity matrix solves the bounded-length
burst identification problem $B(n, \le \ell, \underline{\eta})$. -/
theorem solvesBoundedBurst_idMatrix {n ℓ s : ℕ} (T : Thresholds s n)
    (hs : 0 < s) (hη : T.η ⟨0, hs⟩ = 1) :
    SolvesBoundedBurst n ℓ T (idMatrix n) := by
  refine ⟨isBinaryMatrix_idMatrix n, fun b₁ b₂ _ _ hne hEq ↦ hne ?_⟩
  apply Burst.toVec_injective
  ext r
  have hr := congrFun hEq r
  simp only [measOutcome_apply, measApply_idMatrix] at hr
  have hq0 : T.quantize 0 = 0 := (T.quantize_eq_zero_iff hs 0).mpr (by omega)
  have hq1 : T.quantize 1 ≠ 0 := by
    rw [ne_eq, T.quantize_eq_zero_iff hs 1]
    omega
  have hb₁ : b₁.toVec r = 0 ∨ b₁.toVec r = 1 := by
    have := b₁.toVec_le_one r
    omega
  have hb₂ : b₂.toVec r = 0 ∨ b₂.toVec r = 1 := by
    have := b₂.toVec_le_one r
    omega
  rcases hb₁ with h1 | h1 <;> rcases hb₂ with h2 | h2
  · omega
  · rw [h1, h2, hq0] at hr
    exact absurd hr.symm hq1
  · rw [h1, h2, hq0] at hr
    exact absurd hr hq1
  · omega

/-- Whenever $0 < s$ and $\eta_1 = 1$, there exists a binary measurement matrix solving
$B(n, \le \ell, \underline{\eta})$. -/
theorem exists_solvesBoundedBurst {n ℓ s : ℕ} (T : Thresholds s n)
    (hs : 0 < s) (hη : T.η ⟨0, hs⟩ = 1) :
    ∃ m : ℕ, ∃ M : Fin m → Fin n → ℕ, SolvesBoundedBurst n ℓ T M :=
  ⟨n, idMatrix n, solvesBoundedBurst_idMatrix T hs hη⟩

/-! ### Fixed-Length Burst Lower Bounds -/

/-- For any measurement matrix $\mathbf{M} \in \{0, 1\}^{m \times n}$ solving
$B(n, \ell, \underline{\eta})$ with $\ell \le n$, the number of candidate head positions satisfies
$n - \ell + 1 \le (s + 1)^m$. -/
theorem card_fixedBurst_le_pow_of_solvesFixedBurst {n ℓ s m : ℕ} {T : Thresholds s n}
    {M : Fin m → Fin n → ℕ} (hM : SolvesFixedBurst n ℓ T M) (hℓn : ℓ ≤ n) :
    n - ℓ + 1 ≤ (s + 1) ^ m := by
  let f : Fin (n - ℓ + 1) → (Fin m → Fin (s + 1)) :=
    fun i r ↦ ⟨measOutcome T M (fixedBurstVec n ℓ i.1) r, T.quantize_lt_succ _⟩
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hval_ne : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
    have hout :
        measOutcome T M (fixedBurstVec n ℓ i.1) = measOutcome T M (fixedBurstVec n ℓ j.1) := by
      ext r
      exact congrArg Fin.val (congrFun hij r)
    exact hM.2 i.1 j.1 (by omega) (by omega) hval_ne hout
  have hcard := Fintype.card_le_of_injective f hinj
  simpa using hcard

/-- Counting lower bound $\lceil \log_{s+1}(n - \ell + 1) \rceil \le m$ for any $m \times n$
measurement matrix solving $B(n, \ell, \underline{\eta})$ with $\ell \le n$. -/
theorem clog_le_of_solvesFixedBurst {n ℓ s m : ℕ} {T : Thresholds s n}
    {M : Fin m → Fin n → ℕ} (hM : SolvesFixedBurst n ℓ T M) (hℓn : ℓ ≤ n) :
    Nat.clog (s + 1) (n - ℓ + 1) ≤ m := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · rw [Nat.clog_le_iff_le_pow (by omega)]
    exact card_fixedBurst_le_pow_of_solvesFixedBurst hM hℓn

private theorem measApply_fixedBurstVec_eq_filter_sum {m n ℓ : ℕ}
    (M : Fin m → Fin n → ℕ) (i : ℕ) (r : Fin m) :
    measApply M (fixedBurstVec n ℓ i) r =
      ∑ k : Fin n with i ≤ k.1 ∧ k.1 < i + ℓ, M r k := by
  simp only [measApply_apply, measDot_def, fixedBurstVec_apply, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]

private theorem measApply_fixedBurstVec_step {m n ℓ : ℕ}
    (M : Fin m → Fin n → ℕ) (h2ℓ : 2 * ℓ ≤ n) (j : Fin ℓ) (r : Fin m) :
    measApply M (fixedBurstVec n ℓ j.1) r =
      M r ⟨j.1, by omega⟩ +
        (∑ k : Fin n with j.1 + 1 ≤ k.1 ∧ k.1 < j.1 + ℓ, M r k) ∧
      measApply M (fixedBurstVec n ℓ (j.1 + 1)) r =
        M r ⟨j.1 + ℓ, by omega⟩ +
          (∑ k : Fin n with j.1 + 1 ≤ k.1 ∧ k.1 < j.1 + ℓ, M r k) := by
  let C := Finset.univ.filter (fun k : Fin n ↦ j.1 + 1 ≤ k.1 ∧ k.1 < j.1 + ℓ)
  have hA :
      Finset.univ.filter (fun k : Fin n ↦ j.1 ≤ k.1 ∧ k.1 < j.1 + ℓ) =
        insert (⟨j.1, by omega⟩ : Fin n) C := by
    ext k
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hB :
      Finset.univ.filter (fun k : Fin n ↦ j.1 + 1 ≤ k.1 ∧ k.1 < j.1 + 1 + ℓ) =
        insert (⟨j.1 + ℓ, by omega⟩ : Fin n) C := by
    ext k
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hjA : (⟨j.1, by omega⟩ : Fin n) ∉ C := by
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hjB : (⟨j.1 + ℓ, by omega⟩ : Fin n) ∉ C := by
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  constructor
  · rw [measApply_fixedBurstVec_eq_filter_sum, hA, Finset.sum_insert hjA]
  · rw [measApply_fixedBurstVec_eq_filter_sum, hB, Finset.sum_insert hjB]

/-- Window-shift threshold saturation bound $\ell \le m \cdot (2 \eta_s)$ for any $m \times n$
measurement matrix solving $B(n, \ell, \underline{\eta})$ with $0 < s$ and $2\ell \le n$. -/
theorem le_mul_two_eta_of_solvesFixedBurst {n ℓ s m : ℕ} {T : Thresholds s n}
    {M : Fin m → Fin n → ℕ} (hM : SolvesFixedBurst n ℓ T M) (hs : 0 < s) (h2ℓ : 2 * ℓ ≤ n) :
    ℓ ≤ m * (2 * T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩) := by
  let ηs := T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
  let v₁ : Fin m → Fin ℓ → ℕ := fun r k ↦ M r ⟨k.1, by omega⟩
  let v₂ : Fin m → Fin ℓ → ℕ := fun r k ↦ M r ⟨k.1 + ℓ, by omega⟩
  let R₁ : Fin m → Finset (Fin ℓ) :=
    fun r ↦
      Finset.univ.filter (fun j : Fin ℓ ↦ 0 < v₁ r j ∧ (∑ k : Fin ℓ with j < k, v₁ r k) < ηs)
  let R₂ : Fin m → Finset (Fin ℓ) :=
    fun r ↦
      Finset.univ.filter (fun j : Fin ℓ ↦ 0 < v₂ r j ∧ (∑ k : Fin ℓ with k < j, v₂ r k) < ηs)
  have hcov :
      (Finset.univ : Finset (Fin ℓ)) ⊆
        Finset.univ.biUnion (fun r : Fin m ↦ R₁ r ∪ R₂ r) := by
    intro j _
    have hne :=
      hM.2 j.1 (j.1 + 1) (by omega) (by omega) (by omega)
    have hex : ∃ r : Fin m,
        measOutcome T M (fixedBurstVec n ℓ j.1) r ≠
          measOutcome T M (fixedBurstVec n ℓ (j.1 + 1)) r := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨r, hr⟩
    rw [Finset.mem_biUnion]
    refine ⟨r, Finset.mem_univ r, ?_⟩
    let C := Finset.univ.filter (fun k : Fin n ↦ j.1 + 1 ≤ k.1 ∧ k.1 < j.1 + ℓ)
    have hstep := measApply_fixedBurstVec_step M h2ℓ j r
    have hC_lt : ∑ k ∈ C, M r k < ηs := by
      by_contra hge
      have hge' : ηs ≤ (∑ k : Fin n with j.1 + 1 ≤ k.1 ∧ k.1 < j.1 + ℓ, M r k) :=
        Nat.le_of_not_lt hge
      have hq1 : T.quantize (measApply M (fixedBurstVec n ℓ j.1) r) = s := by
        rw [T.quantize_eq_s_iff hs, hstep.1]
        omega
      have hq2 : T.quantize (measApply M (fixedBurstVec n ℓ (j.1 + 1)) r) = s := by
        rw [T.quantize_eq_s_iff hs, hstep.2]
        omega
      exact hr (hq1.trans hq2.symm)
    have hpos : 0 < v₁ r j ∨ 0 < v₂ r j := by
      by_contra hzero
      have h1 : M r ⟨j.1, by omega⟩ = 0 := by
        change v₁ r j = 0
        omega
      have h2 : M r ⟨j.1 + ℓ, by omega⟩ = 0 := by
        change v₂ r j = 0
        omega
      have hEq_apply :
          measApply M (fixedBurstVec n ℓ j.1) r =
            measApply M (fixedBurstVec n ℓ (j.1 + 1)) r := by
        rw [hstep.1, hstep.2, h1, h2]
      exact hr (congrArg T.quantize hEq_apply)
    have hsum₁ : (∑ k : Fin ℓ with j < k, v₁ r k) ≤ ∑ k ∈ C, M r k := by
      refine sum_comp_le_sum_of_inj (M r) (fun k : Fin ℓ ↦ ⟨k.1, by omega⟩) ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, C] at hk ⊢
        have := j.2
        have := k.2
        omega
      · intro k₁ _ k₂ _ hEq
        exact Fin.ext (Fin.mk.inj hEq)
    have hsum₂ : (∑ k : Fin ℓ with k < j, v₂ r k) ≤ ∑ k ∈ C, M r k := by
      refine sum_comp_le_sum_of_inj (M r) (fun k : Fin ℓ ↦ ⟨k.1 + ℓ, by omega⟩) ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, C] at hk ⊢
        have := j.2
        have := k.2
        omega
      · intro k₁ _ k₂ _ hEq
        have hval := Fin.mk.inj hEq
        exact Fin.ext (by omega)
    rw [Finset.mem_union]
    rcases hpos with h1 | h2
    · left
      simp only [R₁, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h1, Nat.lt_of_le_of_lt hsum₁ hC_lt⟩
    · right
      simp only [R₂, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h2, Nat.lt_of_le_of_lt hsum₂ hC_lt⟩
  calc
    ℓ = (Finset.univ : Finset (Fin ℓ)).card := by simp
    _ ≤ (Finset.univ.biUnion (fun r : Fin m ↦ R₁ r ∪ R₂ r)).card := Finset.card_le_card hcov
    _ ≤ ∑ r : Fin m, (R₁ r ∪ R₂ r).card := Finset.card_biUnion_le
    _ ≤ ∑ _r : Fin m, (2 * ηs) := by
      apply Finset.sum_le_sum
      intro r _
      have h1 : (R₁ r).card ≤ ηs := card_filter_gt_sum_le (v₁ r) ηs
      have h2 : (R₂ r).card ≤ ηs := card_filter_lt_sum_le (v₂ r) ηs
      have hu : (R₁ r ∪ R₂ r).card ≤ (R₁ r).card + (R₂ r).card := Finset.card_union_le _ _
      omega
    _ = m * (2 * ηs) := by simp

/-- Window-shift lower bound $\lceil \frac{\ell}{2\eta_s} \rceil \le m$ for any $m \times n$
measurement matrix solving $B(n, \ell, \underline{\eta})$ with $0 < s$ and $2\ell \le n$. -/
theorem ceil_div_two_eta_le_of_solvesFixedBurst {n ℓ s m : ℕ} {T : Thresholds s n}
    {M : Fin m → Fin n → ℕ} (hM : SolvesFixedBurst n ℓ T M) (hs : 0 < s) (h2ℓ : 2 * ℓ ≤ n) :
    (ℓ + 2 * T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ - 1) /
      (2 * T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩) ≤ m := by
  have hpos : 0 < 2 * T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ := by
    have := T.pos ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
    omega
  exact ceil_div_le_of_le_mul hpos (le_mul_two_eta_of_solvesFixedBurst hM hs h2ℓ)

/-- Combined fixed-length lower bound for any $m \times n$ measurement matrix solving
$B(n, \ell, \underline{\eta})$ with $0 < s$ and $2\ell \le n$:
$$\max\left(\lceil \log_{s+1}(n - \ell + 1) \rceil,\;
  \left\lceil \frac{\ell}{2\eta_s} \right\rceil\right) \le m.$$ -/
theorem theorem_LB_fix {n ℓ s m : ℕ} {T : Thresholds s n}
    {M : Fin m → Fin n → ℕ} (hM : SolvesFixedBurst n ℓ T M) (hs : 0 < s) (h2ℓ : 2 * ℓ ≤ n) :
    max (Nat.clog (s + 1) (n - ℓ + 1))
      ((ℓ + 2 * T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ - 1) /
        (2 * T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩)) ≤ m :=
  max_le (clog_le_of_solvesFixedBurst hM (by omega))
    (ceil_div_two_eta_le_of_solvesFixedBurst hM hs h2ℓ)

/-- Optimal measurement count lower bound for the fixed-length burst identification problem
$B(n, \ell, \underline{\eta})$ when $0 < s$, $\eta_1 \le \ell$, and $2\ell \le n$:
$$\max\left(\lceil \log_{s+1}(n - \ell + 1) \rceil,\;
  \left\lceil \frac{\ell}{2\eta_s} \right\rceil\right) \le
  m^*_{B(n, \ell, \underline{\eta})}.$$ -/
theorem minMeasFixed_ge_max {n ℓ s : ℕ} (T : Thresholds s n)
    (hs : 0 < s) (hη : T.η ⟨0, hs⟩ ≤ ℓ) (h2ℓ : 2 * ℓ ≤ n) :
    max (Nat.clog (s + 1) (n - ℓ + 1))
      ((ℓ + 2 * T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ - 1) /
        (2 * T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩)) ≤ minMeasFixed n ℓ T :=
  le_minMeasFixed_of_forall (exists_solvesFixedBurst T hs hη)
    (fun _ _ hM ↦ theorem_LB_fix hM hs h2ℓ)

/-! ### Bounded-Length Burst Lower Bounds -/

private theorem measApply_fixedBurstVec_one {m n : ℕ}
    (M : Fin m → Fin n → ℕ) (i : Fin n) (r : Fin m) :
    measApply M (fixedBurstVec n 1 i.1) r = M r i := by
  have hfilter :
      Finset.univ.filter (fun k : Fin n ↦ i.1 ≤ k.1 ∧ k.1 < i.1 + 1) = {i} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [measApply_fixedBurstVec_eq_filter_sum, hfilter, Finset.sum_singleton]

/-- For any measurement matrix $\mathbf{M} \in \{0, 1\}^{m \times n}$ solving
$B(n, \le \ell, \underline{\eta})$ with $0 < \ell$, distinguishing the $n$ single-element bursts
requires $n \le 2^m$. -/
theorem le_two_pow_of_solvesBoundedBurst {n ℓ s m : ℕ} {T : Thresholds s n}
    {M : Fin m → Fin n → ℕ} (hM : SolvesBoundedBurst n ℓ T M) (hℓ : 0 < ℓ) :
    n ≤ 2 ^ m := by
  let f : Fin n → (Fin m → Fin 2) :=
    fun i r ↦ ⟨M r i, Nat.lt_succ_of_le (hM.1.le_one r i)⟩
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    let b₁ : Burst n := fixedBurst n 1 i.1 Nat.one_pos (by omega)
    let b₂ : Burst n := fixedBurst n 1 j.1 Nat.one_pos (by omega)
    have hb_ne : b₁ ≠ b₂ := by
      intro hEq
      have hhead : b₁.head = b₂.head := congrArg Burst.head hEq
      exact hne (Fin.ext hhead)
    have hout : measOutcome T M b₁.toVec = measOutcome T M b₂.toVec := by
      ext r
      have hcol : M r i = M r j := congrArg Fin.val (congrFun hij r)
      simp only [measOutcome_apply, b₁, b₂, fixedBurst_toVec, measApply_fixedBurstVec_one, hcol]
    exact hM.2 b₁ b₂ (by simp [b₁]; omega) (by simp [b₂]; omega) hb_ne hout
  have hcard := Fintype.card_le_of_injective f hinj
  simpa using hcard

/-- Binary counting lower bound $\lceil \log_2 n \rceil \le m$ for any $m \times n$ measurement
matrix solving $B(n, \le \ell, \underline{\eta})$ with $0 < \ell$. -/
theorem clog_two_le_of_solvesBoundedBurst {n ℓ s m : ℕ} {T : Thresholds s n}
    {M : Fin m → Fin n → ℕ} (hM : SolvesBoundedBurst n ℓ T M) (hℓ : 0 < ℓ) :
    Nat.clog 2 n ≤ m := by
  rw [Nat.clog_le_iff_le_pow Nat.one_lt_two]
  exact le_two_pow_of_solvesBoundedBurst hM hℓ

private theorem measApply_prefixBurst_eq_filter_sum {m n t : ℕ}
    (M : Fin m → Fin n → ℕ) (ht : t < n) (r : Fin m) :
    measApply M (Burst.mk 0 t (Nat.zero_le t) ht).toVec r =
      ∑ k : Fin n with k.1 ≤ t, M r k := by
  simp only [measApply_apply, measDot_def, Burst.toVec_apply, Nat.zero_le, true_and,
    mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]

/-- Prefix-burst threshold saturation bound $\ell \le m \cdot \eta_s$ for any $m \times n$
measurement matrix solving $B(n, \le \ell, \underline{\eta})$ with $0 < s$, $\ell \le n$, and
$2 \le n$. -/
theorem le_mul_eta_of_solvesBoundedBurst {n ℓ s m : ℕ} {T : Thresholds s n}
    {M : Fin m → Fin n → ℕ} (hM : SolvesBoundedBurst n ℓ T M)
    (hs : 0 < s) (hℓn : ℓ ≤ n) (hn2 : 2 ≤ n) :
    ℓ ≤ m * T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ := by
  let ηs := T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
  have hηs_pos : 0 < ηs := T.pos ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
  rcases ( by omega : ℓ = 0 ∨ ℓ = 1 ∨ 2 ≤ ℓ ) with rfl | rfl | hℓ2
  · exact Nat.zero_le _
  · have h2m : 2 ≤ 2 ^ m := hn2.trans (le_two_pow_of_solvesBoundedBurst hM Nat.one_pos)
    have hm1 : 1 ≤ m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      subst hm_eq
      omega
    exact Nat.le_mul_of_pos_left ηs (by omega) |>.trans' hηs_pos
  · let v : Fin m → Fin ℓ → ℕ := fun r k ↦ M r ⟨k.1, by omega⟩
    let R : Fin m → Finset (Fin ℓ) :=
      fun r ↦
        Finset.univ.filter (fun j : Fin ℓ ↦ 0 < v r j ∧ (∑ k : Fin ℓ with k < j, v r k) < ηs)
    have hcov : (Finset.univ : Finset (Fin ℓ)) ⊆ Finset.univ.biUnion R := by
      intro j _
      rw [Finset.mem_biUnion]
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · let b₁ : Burst n := ⟨0, 1, by omega, by omega⟩
        let b₂ : Burst n := ⟨1, 1, by omega, by omega⟩
        have hb_ne : b₁ ≠ b₂ := fun h ↦ by
          have := congrArg Burst.head h
          dsimp [b₁, b₂] at this
          omega
        have hlen₁ : b₁.length ≤ ℓ := by
          change 1 - 0 + 1 ≤ ℓ
          omega
        have hlen₂ : b₂.length ≤ ℓ := by
          change 1 - 1 + 1 ≤ ℓ
          omega
        have hne := hM.2 b₁ b₂ hlen₁ hlen₂ hb_ne
        have hex : ∃ r : Fin m, 0 < M r ⟨0, by omega⟩ := by
          by_contra hall
          push Not at hall
          apply hne
          ext r
          simp only [measOutcome_apply]
          congr 1
          simp only [measApply_apply, measDot_def]
          apply Finset.sum_congr rfl
          intro k _
          rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
          · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
            have hM0 : M r k = 0 := by
              rw [hk_eq]
              exact Nat.le_zero.mp (hall r)
            simp [hM0]
          · have hvec : b₁.toVec k = b₂.toVec k := by
              simp only [Burst.toVec_apply, b₁, b₂]
              split_ifs <;> omega
            rw [hvec]
        rcases hex with ⟨r, hr⟩
        refine ⟨r, Finset.mem_univ r, ?_⟩
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
        have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
        have hemp : Finset.univ.filter (fun k : Fin ℓ ↦ k < j) = ∅ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          change ¬ k.1 < j.1
          omega
        rw [hemp, Finset.sum_empty]
        refine ⟨?_, hηs_pos⟩
        simpa [v, hj_eq] using hr
      · let b₁ : Burst n := ⟨0, j.1 - 1, by omega, by omega⟩
        let b₂ : Burst n := ⟨0, j.1, by omega, by omega⟩
        have hb_ne : b₁ ≠ b₂ := fun h ↦ by
          have := congrArg Burst.tail h
          dsimp [b₁, b₂] at this
          omega
        have hlen₁ : b₁.length ≤ ℓ := by
          change (j.1 - 1) - 0 + 1 ≤ ℓ
          have := j.2
          omega
        have hlen₂ : b₂.length ≤ ℓ := by
          change j.1 - 0 + 1 ≤ ℓ
          have := j.2
          omega
        have hne := hM.2 b₁ b₂ hlen₁ hlen₂ hb_ne
        have hex : ∃ r : Fin m,
            measOutcome T M b₁.toVec r ≠ measOutcome T M b₂.toVec r := by
          by_contra hall
          push Not at hall
          exact hne (funext hall)
        rcases hex with ⟨r, hr⟩
        refine ⟨r, Finset.mem_univ r, ?_⟩
        let D₁ := Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ j.1 - 1)
        let D₂ := Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ j.1)
        have hD₂ : D₂ = insert (⟨j.1, by omega⟩ : Fin n) D₁ := by
          ext k
          simp only [D₁, D₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          omega
        have hjD₁ : (⟨j.1, by omega⟩ : Fin n) ∉ D₁ := by
          simp only [D₁, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have hb₁_sum : measApply M b₁.toVec r = ∑ k ∈ D₁, M r k :=
          measApply_prefixBurst_eq_filter_sum M (by omega) r
        have hb₂_sum : measApply M b₂.toVec r = M r ⟨j.1, by omega⟩ + ∑ k ∈ D₁, M r k := by
          rw [measApply_prefixBurst_eq_filter_sum M (by omega) r]
          change ∑ k ∈ D₂, M r k = _
          rw [hD₂, Finset.sum_insert hjD₁]
        have hD₁_lt : ∑ k ∈ D₁, M r k < ηs := by
          by_contra hge
          have hge' : ηs ≤ ∑ k ∈ D₁, M r k := Nat.le_of_not_lt hge
          have hq1 : T.quantize (measApply M b₁.toVec r) = s := by
            rw [T.quantize_eq_s_iff hs, hb₁_sum]
            exact hge'
          have hq2 : T.quantize (measApply M b₂.toVec r) = s := by
            rw [T.quantize_eq_s_iff hs, hb₂_sum]
            omega
          exact hr (hq1.trans hq2.symm)
        have hpos : 0 < v r j := by
          by_contra hzero
          have h0 : M r ⟨j.1, by omega⟩ = 0 := by
            change v r j = 0
            omega
          have hEq_apply : measApply M b₁.toVec r = measApply M b₂.toVec r := by
            rw [hb₁_sum, hb₂_sum, h0, zero_add]
          exact hr (congrArg T.quantize hEq_apply)
        have hsum_le : (∑ k : Fin ℓ with k < j, v r k) ≤ ∑ k ∈ D₁, M r k := by
          refine sum_comp_le_sum_of_inj (M r) (fun k : Fin ℓ ↦ ⟨k.1, by omega⟩) ?_ ?_
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, D₁] at hk ⊢
            have : k.1 < j.1 := hk
            omega
          · intro k₁ _ k₂ _ hEq
            exact Fin.ext (Fin.mk.inj hEq)
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hpos, Nat.lt_of_le_of_lt hsum_le hD₁_lt⟩
    calc
      ℓ = (Finset.univ : Finset (Fin ℓ)).card := by simp
      _ ≤ (Finset.univ.biUnion R).card := Finset.card_le_card hcov
      _ ≤ ∑ r : Fin m, (R r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r : Fin m, ηs := Finset.sum_le_sum (fun r _ ↦ card_filter_lt_sum_le (v r) ηs)
      _ = m * ηs := by simp

/-- Threshold saturation lower bound $\lceil \frac{\ell}{\eta_s} \rceil \le m$ for any $m \times n$
measurement matrix solving $B(n, \le \ell, \underline{\eta})$ with $0 < s$, $\ell \le n$, and
$2 \le n$. -/
theorem ceil_div_eta_le_of_solvesBoundedBurst {n ℓ s m : ℕ} {T : Thresholds s n}
    {M : Fin m → Fin n → ℕ} (hM : SolvesBoundedBurst n ℓ T M)
    (hs : 0 < s) (hℓn : ℓ ≤ n) (hn2 : 2 ≤ n) :
    (ℓ + T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ - 1) /
      T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ ≤ m :=
  ceil_div_le_of_le_mul (T.pos ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩)
    (le_mul_eta_of_solvesBoundedBurst hM hs hℓn hn2)

/-- Combined bounded-length lower bound for any $m \times n$ measurement matrix solving
$B(n, \le \ell, \underline{\eta})$ with $0 < s$, $0 < \ell$, $\ell \le n$, and $2 \le n$:
$$\max\left(\lceil \log_2 n \rceil,\;
  \left\lceil \frac{\ell}{\eta_s} \right\rceil\right) \le m.$$ -/
theorem theorem_LB_variable {n ℓ s m : ℕ} {T : Thresholds s n}
    {M : Fin m → Fin n → ℕ} (hM : SolvesBoundedBurst n ℓ T M)
    (hs : 0 < s) (hℓ : 0 < ℓ) (hℓn : ℓ ≤ n) (hn2 : 2 ≤ n) :
    max (Nat.clog 2 n)
      ((ℓ + T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ - 1) /
        T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩) ≤ m :=
  max_le (clog_two_le_of_solvesBoundedBurst hM hℓ)
    (ceil_div_eta_le_of_solvesBoundedBurst hM hs hℓn hn2)

/-- Optimal measurement count lower bound for the bounded-length burst identification problem
$B(n, \le \ell, \underline{\eta})$ when $0 < s$, $\eta_1 = 1$, $0 < \ell$, $\ell \le n$, and
$2 \le n$:
$$\max\left(\lceil \log_2 n \rceil,\;
  \left\lceil \frac{\ell}{\eta_s} \right\rceil\right) \le
  m^*_{B(n, \le \ell, \underline{\eta})}.$$ -/
theorem minMeasBounded_ge_max {n ℓ s : ℕ} (T : Thresholds s n)
    (hs : 0 < s) (hη : T.η ⟨0, hs⟩ = 1) (hℓ : 0 < ℓ) (hℓn : ℓ ≤ n) (hn2 : 2 ≤ n) :
    max (Nat.clog 2 n)
      ((ℓ + T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ - 1) /
        T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩) ≤ minMeasBounded n ℓ T :=
  le_minMeasBounded_of_forall (exists_solvesBoundedBurst T hs hη)
    (fun _ _ hM ↦ theorem_LB_variable hM hs hℓ hℓn hn2)

/-! ### Non-Vacuity Benchmarks -/

/-- Non-degenerate benchmark threshold sequence $\underline{\eta} = (1, 2, 4)$ for $s = 3$ and
$n = 16$. -/
def benchmarkThresholds16 : Thresholds 3 16 where
  η i := if i.1 = 0 then 1 else if i.1 = 1 then 2 else 4
  pos i := by fin_cases i <;> decide
  strictMono i j hij := by fin_cases i <;> fin_cases j <;> revert hij <;> decide
  le_n i := by fin_cases i <;> decide

@[simp]
theorem benchmarkThresholds16_η (i : Fin 3) :
    benchmarkThresholds16.η i = if i.1 = 0 then 1 else if i.1 = 1 then 2 else 4 := by
  rfl

/-- Concrete non-vacuity verification of the fixed-length and bounded-length lower bounds on
$n = 16$, $\ell = 6$, $s = 3$, $\underline{\eta} = (1, 2, 4)$, yielding
$2 \le m^*_{B(16, 6, (1, 2, 4))} \le 16$ and $4 \le m^*_{B(16, \le 6, (1, 2, 4))} \le 16$. -/
theorem benchmark_lowerBounds_16_6 :
    2 ≤ minMeasFixed 16 6 benchmarkThresholds16 ∧
      minMeasFixed 16 6 benchmarkThresholds16 ≤ 16 ∧
      4 ≤ minMeasBounded 16 6 benchmarkThresholds16 ∧
      minMeasBounded 16 6 benchmarkThresholds16 ≤ 16 := by
  have hfix_ge :=
    minMeasFixed_ge_max benchmarkThresholds16 (ℓ := 6) (by decide) (by simp) (by decide)
  have hfix_le :=
    minMeasFixed_le_of_solves
      (solvesFixedBurst_fixedWindowMatrix benchmarkThresholds16 (ℓ := 6) (by decide) (by simp))
  have hbnd_ge :=
    minMeasBounded_ge_max benchmarkThresholds16 (ℓ := 6)
      (by decide) (by rfl) (by decide) (by decide) (by decide)
  have hbnd_le :=
    minMeasBounded_le_of_solves
      (solvesBoundedBurst_idMatrix benchmarkThresholds16 (ℓ := 6) (by decide) (by rfl))
  have h1 :
      max (Nat.clog (3 + 1) (16 - 6 + 1))
        ((6 + 2 * benchmarkThresholds16.η ⟨3 - 1, by decide⟩ - 1) /
          (2 * benchmarkThresholds16.η ⟨3 - 1, by decide⟩)) = 2 := by
    simp only [benchmarkThresholds16_η]
    decide
  have h2 :
      max (Nat.clog 2 16)
        ((6 + benchmarkThresholds16.η ⟨3 - 1, by decide⟩ - 1) /
          benchmarkThresholds16.η ⟨3 - 1, by decide⟩) = 4 := by
    simp only [benchmarkThresholds16_η]
    decide
  omega

attribute [nolint defsWithUnderscore] fixedWindowMatrix idMatrix benchmarkThresholds16

end Papers.arxiv_2304_01365
