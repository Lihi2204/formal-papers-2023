module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruce Levin, Erik Learned-Miller,
   "Log-Concavity of Multinomial Likelihood Functions Under Interval Censoring Constraints on
   Frequencies or Their Partial Sums", arXiv:2311.02763, https://arxiv.org/abs/2311.02763.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02763.Defs

/-!
# M-Convexity of Rectangular Subsets and Comparison with Partial Sum Rectangles

Formalizes Theorem 3.1 and the Section 2 structural comparisons between
rectangular subsets $R_{m,n}(l, u)$ and partial sum rectangles $W_{m,n}(l, u)$ from Bruce Levin
and Erik Learned-Miller, *Log-Concavity of Multinomial Likelihood Functions Under Interval Censoring
Constraints on Frequencies or Their Partial Sums* (`arXiv:2311.02763v1`).

## Main declarations

- `Papers.arxiv_2311_02763.isMConvex_rectFinset`:
  **Theorem 3.1**: every rectangular subset
  $R_{m,n}(l, u) \subseteq \Omega_{m,n}$ is M-convex.
- `Papers.arxiv_2311_02763.partialSumFinset_eq_rectFinset_two`,
  `Papers.arxiv_2311_02763.rectFinset_eq_partialSumFinset_two`:
  exact equivalence between rectangles and partial sum rectangles when $m = 2$.
- `Papers.arxiv_2311_02763.partialSumFinset_eq_rectFinset_three`,
  `Papers.arxiv_2311_02763.rectFinset_three_strict_subset_partialSumFinset`:
  for $m = 3$, every partial sum rectangle $W_{3,n}(l, u)$ is a rectangle
  $R_{3,n}(l', u')$, whereas the rectangle $R_{3,8}((1,2,2), (3,4,4))$ is strictly contained in
  every partial sum rectangle $W_{3,8}(l, u) \supseteq R$ (which must admit $(3,1,4)$ and
  $(1,5,2)$).
- `Papers.arxiv_2311_02763.partialSumFinset_four_strict_subset_rectFinset`:
  for $m = 4, n = 5$, the partial sum rectangle $W_{4,5}((2,3,4), (3,4,5))$ is strictly contained
  in every rectangle $R_{4,5}(l', u') \supseteq W$ (which must admit $(2,0,2,1)$ and $(3,2,0,0)$).

## Source correspondence

- `main.tex`:
  - Section 2 comparison for $m = 2$ (line 25): `partialSumFinset_eq_rectFinset_two`,
    `rectFinset_eq_partialSumFinset_two`.
  - Section 2 comparison for $m = 3$ (line 26): `partialSumFinset_eq_rectFinset_three`,
    `rectFinset_three_strict_subset_partialSumFinset`.
  - Section 2 comparison for $m > 3$ (lines 28–29):
    `partialSumFinset_four_strict_subset_rectFinset`.
  - Section 3, Theorem 3.1 `\label{thm:rectangle}` (lines 46–53): `isMConvex_rectFinset`.

## Formalization Notes

- In `main.tex` line 52 (proof of Theorem 3.1), the upper bound
  $l_j \le \alpha_j + 1 \le u_i$ has a typographical subscript $u_i$ in place of $u_j$; the
  formalized proof establishes $l_j \le \alpha_j + 1 \le \beta_j \le u_j$.
-/

public section

open Finset

namespace Papers.arxiv_2311_02763

/-! ### 1. Theorem 3.1: M-Convexity of Rectangular Subsets -/

/-- **Theorem 3.1**: every rectangular subset
$R = R_{m,n}(l, u) \subseteq \Omega_{m,n}$ is M-convex. -/
theorem isMConvex_rectFinset (m n : ℕ) (l u : Fin m → ℕ) :
    IsMConvex (toFinsuppFinset (rectFinset n l u) : Set (Fin m →₀ ℕ)) := by
  rw [isMConvex_toFinsuppFinset_iff]
  intro α hα β hβ i hbi
  obtain ⟨hα_sum, hα_lu⟩ := mem_rectFinset.mp hα
  obtain ⟨hβ_sum, hβ_lu⟩ := mem_rectFinset.mp hβ
  have hi_bounds : l i ≤ α i - 1 ∧ α i - 1 ≤ u i := ⟨by have := (hβ_lu i).1; omega, by
    have := (hα_lu i).2; omega⟩
  have hex_j : ∃ j : Fin m, α j < β j := by
    by_contra hno
    push Not at hno
    have hsplit_α : α i + ∑ k ∈ Finset.univ.erase i, α k = n := by
      rw [← hα_sum]
      exact Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)
    have hsplit_β : β i + ∑ k ∈ Finset.univ.erase i, β k = n := by
      rw [← hβ_sum]
      exact Finset.add_sum_erase Finset.univ β (Finset.mem_univ i)
    have hrest : ∑ k ∈ Finset.univ.erase i, β k ≤ ∑ k ∈ Finset.univ.erase i, α k := by
      refine Finset.sum_le_sum fun k _ ↦ hno k
    omega
  obtain ⟨j, hjlt⟩ := hex_j
  have hji : j ≠ i := fun h ↦ by subst h; omega
  have hj_bounds : l j ≤ α j + 1 ∧ α j + 1 ≤ u j := ⟨by have := (hα_lu j).1; omega, by
    have := (hβ_lu j).2; omega⟩
  let α' : Fin m → ℕ := α - Pi.single i 1 + Pi.single j 1
  refine ⟨j, hjlt, mem_rectFinset.mpr ⟨?_, ?_⟩⟩
  · have h1 : α i + ∑ k ∈ Finset.univ.erase i, α k = n := by
      rw [← hα_sum]; exact Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
    have h2 : α j + ∑ k ∈ (Finset.univ.erase i).erase j, α k =
        ∑ k ∈ Finset.univ.erase i, α k :=
      Finset.add_sum_erase (Finset.univ.erase i) α hj_mem
    have h1' : α' i + ∑ k ∈ Finset.univ.erase i, α' k = ∑ k : Fin m, α' k :=
      Finset.add_sum_erase Finset.univ α' (Finset.mem_univ i)
    have h2' : α' j + ∑ k ∈ (Finset.univ.erase i).erase j, α' k =
        ∑ k ∈ Finset.univ.erase i, α' k :=
      Finset.add_sum_erase (Finset.univ.erase i) α' hj_mem
    have hrest_eq :
        ∑ k ∈ (Finset.univ.erase i).erase j, α' k =
          ∑ k ∈ (Finset.univ.erase i).erase j, α k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [α', hki, hkj]
    have hi_val : α' i = α i - 1 := by simp [α', Ne.symm hji]
    have hj_val : α' j = α j + 1 := by simp [α', hji]
    dsimp only [α'] at h1' h2' hrest_eq hi_val hj_val
    omega
  · intro k
    by_cases hki : k = i
    · subst hki
      simpa [α', Ne.symm hji] using hi_bounds
    · by_cases hkj : k = j
      · subst hkj
        simpa [α', hji] using hj_bounds
      · simpa [α', hki, hkj] using hα_lu k

/-! ### 2. Comparison of Rectangles and Partial Sum Rectangles (`m = 2`, `m = 3`, `m > 3`) -/

/-- For $m = 2$, every partial sum rectangle $W_{2,n}(l, u)$ agrees with the rectangle
$R_{2,n}(l', u')$ with $l'_1 = l_1$, $u'_1 = u_1$, $l'_2 = n - u_1$, and $u'_2 = n - l_1$. -/
theorem partialSumFinset_eq_rectFinset_two (n : ℕ) {l u : Fin 1 → ℕ}
    (hb : @IsPartialSumBounds 2 n l u) :
    partialSumFinset n l u = rectFinset n ![l 0, n - u 0] ![u 0, n - l 0] := by
  obtain ⟨_, _, hlu, hu_le⟩ := hb
  have hl0 : l 0 ≤ u 0 := hlu 0
  have hu0 : u 0 ≤ n := hu_le 0
  ext x
  simp only [mem_partialSumFinset, mem_rectFinset, Fin.sum_univ_two]
  constructor
  · intro ⟨hsum, hps⟩
    have h0 := hps 0
    change l 0 ≤ partialSum x 0 ∧ partialSum x 0 ≤ u 0 at h0
    rw [partialSum_zero] at h0
    refine ⟨hsum, fun j ↦ ?_⟩
    fin_cases j <;> simp <;> omega
  · intro ⟨hsum, hrect⟩
    have hr0 := hrect 0
    have hr1 := hrect 1
    simp at hr0 hr1
    refine ⟨hsum, fun k ↦ ?_⟩
    fin_cases k
    change l 0 ≤ partialSum x 0 ∧ partialSum x 0 ≤ u 0
    rw [partialSum_zero]
    omega

/-- Conversely, for $m = 2$, any rectangle $R_{2,n}(l', u')$ with $l'_j \le u'_j \le n$ agrees
with the partial sum rectangle $W_{2,n}(l, u)$ for $l_1 = \max(l'_1, n - u'_2)$ and
$u_1 = \min(u'_1, n - l'_2)$. -/
theorem rectFinset_eq_partialSumFinset_two (n : ℕ) {l' u' : Fin 2 → ℕ}
    (hb : IsRectBounds n l' u') :
    rectFinset n l' u' =
      partialSumFinset n (fun _ : Fin 1 ↦ max (l' 0) (n - u' 1))
        (fun _ : Fin 1 ↦ min (u' 0) (n - l' 1)) := by
  have hu1 : u' 1 ≤ n := (hb 1).2
  have hl1 : l' 1 ≤ n := (hb 1).1.trans hu1
  have hu0 : u' 0 ≤ n := (hb 0).2
  ext x
  simp only [mem_rectFinset, mem_partialSumFinset, Fin.sum_univ_two, Fin.forall_fin_two]
  constructor
  · intro ⟨hsum, h0, h1⟩
    refine ⟨hsum, fun k ↦ ?_⟩
    fin_cases k
    change max (l' 0) (n - u' 1) ≤ partialSum x 0 ∧ partialSum x 0 ≤ min (u' 0) (n - l' 1)
    rw [partialSum_zero]
    omega
  · intro ⟨hsum, hk⟩
    have h0 := hk 0
    change max (l' 0) (n - u' 1) ≤ partialSum x 0 ∧ partialSum x 0 ≤ min (u' 0) (n - l' 1) at h0
    rw [partialSum_zero] at h0
    simp only [le_min_iff, max_le_iff] at h0
    omega

/-- For $m = 3$, every partial sum rectangle $W_{3,n}(l, u)$ agrees with the rectangle
$R_{3,n}(l', u')$ with $l' = (l_1, (l_2 - u_1)^+, n - u_2)$ and
$u' = (u_1, u_2 - l_1, n - l_2)$. -/
theorem partialSumFinset_eq_rectFinset_three (n : ℕ) {l u : Fin 2 → ℕ}
    (hb : @IsPartialSumBounds 3 n l u) :
    partialSumFinset n l u =
      rectFinset n ![l 0, l 1 - u 0, n - u 1] ![u 0, u 1 - l 0, n - l 1] := by
  obtain ⟨hl_mono, hu_mono, hlu, hu_le⟩ := hb
  have hl01 : l 0 ≤ l 1 := hl_mono (by decide)
  have hu01 : u 0 ≤ u 1 := hu_mono (by decide)
  have hlu0 : l 0 ≤ u 0 := hlu 0
  have hlu1 : l 1 ≤ u 1 := hlu 1
  have hu1n : u 1 ≤ n := hu_le 1
  ext x
  have hps0 : partialSum x (0 : Fin 3) = x 0 := partialSum_zero x
  have hps1 : partialSum x (1 : Fin 3) = x 0 + x 1 := by
    have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
    rw [h1, ← partialSum_castSucc_add_succ x 0]
    simp [partialSum_zero]
  simp only [mem_partialSumFinset, mem_rectFinset, Fin.sum_univ_three]
  constructor
  · intro ⟨hsum, hps⟩
    have h0 := hps 0
    have h1 := hps 1
    change l 0 ≤ partialSum x 0 ∧ partialSum x 0 ≤ u 0 at h0
    change l 1 ≤ partialSum x 1 ∧ partialSum x 1 ≤ u 1 at h1
    rw [hps0] at h0
    rw [hps1] at h1
    refine ⟨hsum, fun j ↦ ?_⟩
    fin_cases j <;> simp <;> omega
  · intro ⟨hsum, hrect⟩
    have hr0 := hrect 0
    have hr1 := hrect 1
    have hr2 := hrect 2
    simp at hr0 hr1 hr2
    refine ⟨hsum, fun k ↦ ?_⟩
    fin_cases k
    · change l 0 ≤ partialSum x 0 ∧ partialSum x 0 ≤ u 0
      rw [hps0]; omega
    · change l 1 ≤ partialSum x 1 ∧ partialSum x 1 ≤ u 1
      rw [hps1]; omega

/-- For $m = 3, n = 8$ and the rectangle $R = R_{3,8}((1,2,2), (3,4,4))$, every partial sum
rectangle $W = W_{3,8}(l, u) \supseteq R$ strictly contains $R$ (admitting $(3,1,4) \notin R$ and
$(1,5,2) \notin R$), so $R$ is not a partial sum rectangle. -/
theorem rectFinset_three_strict_subset_partialSumFinset :
    let l' : Fin 3 → ℕ := ![1, 2, 2]
    let u' : Fin 3 → ℕ := ![3, 4, 4]
    IsRectBounds 8 l' u' ∧
      ∀ (l u : Fin 2 → ℕ), rectFinset 8 l' u' ⊆ partialSumFinset 8 l u →
        (![3, 1, 4] ∈ partialSumFinset 8 l u ∧ ![3, 1, 4] ∉ rectFinset 8 l' u') ∧
        (![1, 5, 2] ∈ partialSumFinset 8 l u ∧ ![1, 5, 2] ∉ rectFinset 8 l' u') ∧
        rectFinset 8 l' u' ≠ partialSumFinset 8 l u := by
  refine ⟨by intro j; fin_cases j <;> simp, fun l u hsub ↦ ?_⟩
  have h134 : ![1, 3, 4] ∈ rectFinset 8 ![1, 2, 2] ![3, 4, 4] := by
    rw [mem_rectFinset]
    refine ⟨by simp [Fin.sum_univ_three], fun j ↦ ?_⟩
    fin_cases j <;> simp
  have h332 : ![3, 3, 2] ∈ rectFinset 8 ![1, 2, 2] ![3, 4, 4] := by
    rw [mem_rectFinset]
    refine ⟨by simp [Fin.sum_univ_three], fun j ↦ ?_⟩
    fin_cases j <;> simp
  have h134W := mem_partialSumFinset.mp (hsub h134)
  have h332W := mem_partialSumFinset.mp (hsub h332)
  have hps_eval : ∀ (y : Fin 3 → ℕ),
      partialSum y 0 = y 0 ∧ partialSum y 1 = y 0 + y 1 := fun y ↦ by
    refine ⟨partialSum_zero y, ?_⟩
    have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
    rw [h1, ← partialSum_castSucc_add_succ y 0]
    simp [partialSum_zero]
  have hl0 : l 0 ≤ 1 := by
    have h := (h134W.2 0).1
    change l 0 ≤ partialSum ![1, 3, 4] 0 at h
    rw [(hps_eval _).1] at h
    simpa using h
  have hu0 : 3 ≤ u 0 := by
    have h := (h332W.2 0).2
    change partialSum ![3, 3, 2] 0 ≤ u 0 at h
    rw [(hps_eval _).1] at h
    simpa using h
  have hl1 : l 1 ≤ 4 := by
    have h := (h134W.2 1).1
    change l 1 ≤ partialSum ![1, 3, 4] 1 at h
    rw [(hps_eval _).2] at h
    simpa using h
  have hu1 : 6 ≤ u 1 := by
    have h := (h332W.2 1).2
    change partialSum ![3, 3, 2] 1 ≤ u 1 at h
    rw [(hps_eval _).2] at h
    simpa using h
  have h314W : ![3, 1, 4] ∈ partialSumFinset 8 l u := by
    rw [mem_partialSumFinset]
    refine ⟨by simp [Fin.sum_univ_three], fun k ↦ ?_⟩
    fin_cases k
    · change l 0 ≤ partialSum ![3, 1, 4] 0 ∧ partialSum ![3, 1, 4] 0 ≤ u 0
      rw [(hps_eval _).1]; simp; omega
    · change l 1 ≤ partialSum ![3, 1, 4] 1 ∧ partialSum ![3, 1, 4] 1 ≤ u 1
      rw [(hps_eval _).2]; simp; omega
  have h314nR : ![3, 1, 4] ∉ rectFinset 8 ![1, 2, 2] ![3, 4, 4] := by
    rw [mem_rectFinset]
    intro ⟨_, hbounds⟩
    have h := (hbounds 1).1
    simp at h
  have h152W : ![1, 5, 2] ∈ partialSumFinset 8 l u := by
    rw [mem_partialSumFinset]
    refine ⟨by simp [Fin.sum_univ_three], fun k ↦ ?_⟩
    fin_cases k
    · change l 0 ≤ partialSum ![1, 5, 2] 0 ∧ partialSum ![1, 5, 2] 0 ≤ u 0
      rw [(hps_eval _).1]; simp; omega
    · change l 1 ≤ partialSum ![1, 5, 2] 1 ∧ partialSum ![1, 5, 2] 1 ≤ u 1
      rw [(hps_eval _).2]; simp; omega
  have h152nR : ![1, 5, 2] ∉ rectFinset 8 ![1, 2, 2] ![3, 4, 4] := by
    rw [mem_rectFinset]
    intro ⟨_, hbounds⟩
    have h := (hbounds 1).2
    simp at h
  exact ⟨⟨h314W, h314nR⟩, ⟨h152W, h152nR⟩, fun heq ↦ h314nR (heq ▸ h314W)⟩

/-- For $m = 4, n = 5$ and the partial sum rectangle $W = W_{4,5}((2,3,4), (3,4,5))$, every
rectangle $R = R_{4,5}(l', u') \supseteq W$ strictly contains $W$ (admitting $(2,0,2,1) \notin W$
and $(3,2,0,0) \notin W$), so $W$ is not a rectangle. -/
theorem partialSumFinset_four_strict_subset_rectFinset :
    let l : Fin 3 → ℕ := ![2, 3, 4]
    let u : Fin 3 → ℕ := ![3, 4, 5]
    @IsPartialSumBounds 4 5 l u ∧
      ∀ (l' u' : Fin 4 → ℕ), partialSumFinset 5 l u ⊆ rectFinset 5 l' u' →
        (![2, 0, 2, 1] ∈ rectFinset 5 l' u' ∧ ![2, 0, 2, 1] ∉ partialSumFinset 5 l u) ∧
        (![3, 2, 0, 0] ∈ rectFinset 5 l' u' ∧ ![3, 2, 0, 0] ∉ partialSumFinset 5 l u) ∧
        partialSumFinset 5 l u ≠ rectFinset 5 l' u' := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun l' u' hsub ↦ ?_⟩
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
  · intro k; fin_cases k <;> simp
  · intro k; fin_cases k <;> simp
  have hps_eval : ∀ (y : Fin 4 → ℕ),
      partialSum y 0 = y 0 ∧ partialSum y 1 = y 0 + y 1 ∧
        partialSum y 2 = y 0 + y 1 + y 2 := fun y ↦ by
    have h0 : partialSum y 0 = y 0 := partialSum_zero y
    have h1 : partialSum y 1 = y 0 + y 1 := by
      have e : (1 : Fin 4) = (0 : Fin 3).succ := rfl
      rw [e, ← partialSum_castSucc_add_succ y 0]
      simp [partialSum_zero]
    have h2 : partialSum y 2 = y 0 + y 1 + y 2 := by
      have e : (2 : Fin 4) = (1 : Fin 3).succ := rfl
      rw [e, ← partialSum_castSucc_add_succ y 1]
      have h1' : partialSum y (1 : Fin 3).castSucc = y 0 + y 1 := h1
      rw [h1']
    exact ⟨h0, h1, h2⟩
  have hmemW : ∀ (y : Fin 4 → ℕ),
      y 0 + y 1 + y 2 + y 3 = 5 →
      2 ≤ y 0 → y 0 ≤ 3 → 3 ≤ y 0 + y 1 → y 0 + y 1 ≤ 4 →
      4 ≤ y 0 + y 1 + y 2 → y 0 + y 1 + y 2 ≤ 5 →
      y ∈ partialSumFinset 5 ![2, 3, 4] ![3, 4, 5] := by
    intro y hs h0l h0u h1l h1u h2l h2u
    rw [mem_partialSumFinset]
    refine ⟨by simpa [Fin.sum_univ_four] using hs, fun k ↦ ?_⟩
    fin_cases k
    · change 2 ≤ partialSum y 0 ∧ partialSum y 0 ≤ 3
      rw [(hps_eval y).1]; omega
    · change 3 ≤ partialSum y 1 ∧ partialSum y 1 ≤ 4
      rw [(hps_eval y).2.1]; omega
    · change 4 ≤ partialSum y 2 ∧ partialSum y 2 ≤ 5
      rw [(hps_eval y).2.2]; omega
  have hw1 : ![2, 1, 1, 1] ∈ partialSumFinset 5 ![2, 3, 4] ![3, 4, 5] :=
    hmemW _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hw2 : ![3, 0, 1, 1] ∈ partialSumFinset 5 ![2, 3, 4] ![3, 4, 5] :=
    hmemW _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hw3 : ![2, 2, 0, 1] ∈ partialSumFinset 5 ![2, 3, 4] ![3, 4, 5] :=
    hmemW _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hw4 : ![2, 1, 2, 0] ∈ partialSumFinset 5 ![2, 3, 4] ![3, 4, 5] :=
    hmemW _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hR1 := (mem_rectFinset.mp (hsub hw1)).2
  have hR2 := (mem_rectFinset.mp (hsub hw2)).2
  have hR3 := (mem_rectFinset.mp (hsub hw3)).2
  have hR4 := (mem_rectFinset.mp (hsub hw4)).2
  have hl'0 : l' 0 ≤ 2 := by simpa using (hR1 0).1
  have hu'0 : 3 ≤ u' 0 := by simpa using (hR2 0).2
  have hl'1 : l' 1 ≤ 0 := by simpa using (hR2 1).1
  have hu'1 : 2 ≤ u' 1 := by simpa using (hR3 1).2
  have hl'2 : l' 2 ≤ 0 := by simpa using (hR3 2).1
  have hu'2 : 2 ≤ u' 2 := by simpa using (hR4 2).2
  have hl'3 : l' 3 ≤ 0 := by simpa using (hR4 3).1
  have hu'3 : 1 ≤ u' 3 := by simpa using (hR1 3).2
  have h2021R : ![2, 0, 2, 1] ∈ rectFinset 5 l' u' := by
    rw [mem_rectFinset]
    refine ⟨by simp [Fin.sum_univ_four], fun j ↦ ?_⟩
    fin_cases j <;> simp <;> omega
  have h2021nW : ![2, 0, 2, 1] ∉ partialSumFinset 5 ![2, 3, 4] ![3, 4, 5] := by
    rw [mem_partialSumFinset]
    intro ⟨_, hps⟩
    have h := (hps 1).1
    change 3 ≤ partialSum ![2, 0, 2, 1] 1 at h
    rw [(hps_eval _).2.1] at h
    simp at h
  have h3200R : ![3, 2, 0, 0] ∈ rectFinset 5 l' u' := by
    rw [mem_rectFinset]
    refine ⟨by simp [Fin.sum_univ_four], fun j ↦ ?_⟩
    fin_cases j <;> simp <;> omega
  have h3200nW : ![3, 2, 0, 0] ∉ partialSumFinset 5 ![2, 3, 4] ![3, 4, 5] := by
    rw [mem_partialSumFinset]
    intro ⟨_, hps⟩
    have h := (hps 1).2
    change partialSum ![3, 2, 0, 0] 1 ≤ 4 at h
    rw [(hps_eval _).2.1] at h
    simp at h
  exact ⟨⟨h2021R, h2021nW⟩, ⟨h3200R, h3200nW⟩, fun heq ↦ h2021nW (heq ▸ h2021R)⟩

end Papers.arxiv_2311_02763
