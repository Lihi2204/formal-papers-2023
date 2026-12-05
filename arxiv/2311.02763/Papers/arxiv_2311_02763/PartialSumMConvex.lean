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
# M-Convexity of Partial Sum Rectangles

Formalizes Definition 3.1, Lemma 3.1,
Lemma 3.2, Theorem 3.2, and Remarks 3.1–3.2 from
Section 3 of Bruce Levin and Erik Learned-Miller, *Log-Concavity of Multinomial Likelihood
Functions Under Interval Censoring Constraints on Frequencies or Their Partial Sums*
(`arXiv:2311.02763v1`).

## Main declarations

- `Papers.arxiv_2311_02763.IsFeasibleIndex`:
  **Definition 3.1**: feasibility of an index $j$ relative to $\alpha,
  \beta \in W_{m,n}(l, u)$ and $i$ with $\alpha_i > \beta_i$.
- `Papers.arxiv_2311_02763.exists_feasibleIndex`:
  **Lemma 3.1**: existence of a feasible index $j$ (covering boundary
  cases $i = 1$, $i = m$, interior consequences `(C1)`–`(C6)`, and the symmetric converse).
- `Papers.arxiv_2311_02763.mem_partialSumFinset_exchange_of_feasible_gt`,
  `Papers.arxiv_2311_02763.mem_partialSumFinset_exchange_of_feasible_lt`,
  `Papers.arxiv_2311_02763.mem_partialSumFinset_exchange`:
  **Lemma 3.2**: for the nearest feasible index $j > i$ (respectively $j < i$),
  the exchanged vector $\alpha' = \alpha - e_i + e_j$ belongs to $W_{m,n}(l, u)$ (via `(C7)`–`(C12)`
  and the symmetric downward adjustment).
- `Papers.arxiv_2311_02763.isMConvex_partialSumFinset`:
  **Theorem 3.2**: every partial sum rectangle
  $W_{m,n}(l, u) \subseteq \Omega_{m,n}$ is M-convex.
- `Papers.arxiv_2311_02763.not_feasible_gt_of_partialSum_eq_lower`,
  `Papers.arxiv_2311_02763.not_feasible_lt_of_partialSum_eq_upper`,
  `Papers.arxiv_2311_02763.partialSum_eq_lower_or_upper_feasible_examples`:
  **Remarks 3.1 and 3.2**: boundary equality behavior of $S_i(\alpha)$ and $S_j(\alpha)$ and
  concrete examples where $S_i(\alpha) = l_i$ or $S_j(\alpha) = u_j$ hold while $\alpha' \in W$.

## Source correspondence

- `main.tex` (Section 3, lines 56–181):
  - Definition 3.1 `\label{def:feasible}` (lines 56–63): `IsFeasibleIndex`.
  - Lemma 3.1 `\label{lem:feasibleIndex}` (lines 73–122): `exists_feasibleIndex_zero`,
    `exists_feasibleIndex_last`, `partialSum_ge_of_no_feasible_lt` `(C1)`,
    `partialSum_gt_at_of_no_feasible_lt` `(C2)`, `lower_lt_partialSum_at_of_no_feasible_lt` `(C3)`,
    `exists_gt_lt_of_no_feasible_lt` `(C4)`, `feasible_min_gt_of_no_feasible_lt` `(C5)`–`(C6)`,
    `feasible_max_lt_of_no_feasible_gt` (symmetric case), `exists_feasibleIndex`.
  - Lemma 3.2 `\label{lem:f2}` (lines 125–172):
    `mem_partialSumFinset_exchange_of_feasible_gt` `(C7)`–`(C12)`,
    `mem_partialSumFinset_exchange_of_feasible_lt` (symmetric case),
    `mem_partialSumFinset_exchange`.
  - Theorem 3.2 `\label{thm:partialSUm}` (lines 66–173): `isMConvex_partialSumFinset`.
  - Remarks 3.1 and 3.2 (lines 175–181): `not_feasible_gt_of_partialSum_eq_lower`,
    `not_feasible_lt_of_partialSum_eq_upper`, `partialSum_eq_lower_or_upper_feasible_examples`.

## Formalization Notes

- In `main.tex` line 81 (Case (b) of Lemma 3.1),
  $S_{m-1}(\alpha) < u_1$ is a typographical subscript for $S_{m-1}(\alpha) < u_{m-1}$, as
  immediately confirmed by the following equation $S_{m-1}(\alpha) = u_{m-1}$.
- In `main.tex` lines 83–91 (Case (c), step `(C1)` of Lemma 3.1),
  when there is no feasible $j < i$, a prefix index $k < i$ with $S_k(\alpha) < u_k$ need not
  satisfy $\alpha_k \ge \beta_k$ if $S_t(\alpha) = u_t$ holds at some intermediate $t$ with
  $k < t < i$ (for instance $\alpha = (0, 2, 3, 0), \beta = (1, 1, 2, 1) \in W_{4,5}((0,0,0),
  (2,2,5))$ at $i = 3$ gives $S_1(\alpha) = 0 < 1 = S_1(\beta)$). However, $S_k(\alpha) \ge
  S_k(\beta)$ holds for all $k < i$ at or above the largest $t < i$ with $S_t(\alpha) = u_t$ (and
  for all $1 \le k < i$ whenever $S_t(\alpha) < u_t$ for all $t < i$), so $S_{i-1}(\alpha) \ge
  S_{i-1}(\beta)$ and `(C2)`–`(C6)` hold unconditionally.
- In `main.tex` line 180 (Remark 3.2), $S_i(\alpha) > u_i$ is a
  typographical direction reversal for $S_i(\alpha) < u_i$.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2311_02763

/-! ### 1. Definition 3.1: Feasible Indices -/

/-- **Definition 3.1**: for $\alpha, \beta \in W_{m,n}(l, u)$ and an index
$i$ with $\alpha_i > \beta_i$, an index $j \in \{1, \dots, m\}$ is *feasible* if either:
(i) $j < i$, $\alpha_j < \beta_j$, and $S_k(\alpha) < u_k$ for every $j \le k < i$, or
(ii) $j > i$, $\alpha_j < \beta_j$, and $S_k(\alpha) > l_k$ for every $i \le k < j$. -/
def IsFeasibleIndex {m : ℕ} (_n : ℕ) (l u : Fin (m - 1) → ℕ)
    (α β : Fin m → ℕ) (i j : Fin m) : Prop :=
  (j < i ∧ α j < β j ∧
    ∀ k : Fin (m - 1), j.val ≤ k.val → k.val < i.val →
      partialSum α ⟨k.val, by omega⟩ < u k) ∨
  (i < j ∧ α j < β j ∧
    ∀ k : Fin (m - 1), i.val ≤ k.val → k.val < j.val →
      l k < partialSum α ⟨k.val, by omega⟩)

lemma isFeasibleIndex_def {m : ℕ} (n : ℕ) (l u : Fin (m - 1) → ℕ)
    (α β : Fin m → ℕ) (i j : Fin m) :
    IsFeasibleIndex n l u α β i j =
      ((j < i ∧ α j < β j ∧
        ∀ k : Fin (m - 1), j.val ≤ k.val → k.val < i.val →
          partialSum α ⟨k.val, by omega⟩ < u k) ∨
      (i < j ∧ α j < β j ∧
        ∀ k : Fin (m - 1), i.val ≤ k.val → k.val < j.val →
          l k < partialSum α ⟨k.val, by omega⟩)) := rfl

@[simp, grind =]
lemma isFeasibleIndex_iff {m n : ℕ} {l u : Fin (m - 1) → ℕ}
    {α β : Fin m → ℕ} {i j : Fin m} :
    IsFeasibleIndex n l u α β i j ↔
      (j < i ∧ α j < β j ∧
        ∀ k : Fin (m - 1), j.val ≤ k.val → k.val < i.val →
          partialSum α ⟨k.val, by omega⟩ < u k) ∨
      (i < j ∧ α j < β j ∧
        ∀ k : Fin (m - 1), i.val ≤ k.val → k.val < j.val →
          l k < partialSum α ⟨k.val, by omega⟩) := Iff.rfl

/-! ### 2. Partial-Sum Identities Under Unit Exchange $\alpha' = \alpha - e_i + e_j$ -/

private lemma partialSum_step {m : ℕ} (x : Fin m → ℕ) {k : ℕ} (hk : k + 1 < m) :
    partialSum x ⟨k, by omega⟩ + x ⟨k + 1, hk⟩ = partialSum x ⟨k + 1, hk⟩ := by
  rw [partialSum_def, partialSum_def]
  have hnot : (⟨k + 1, hk⟩ : Fin m) ∉ Finset.Iic (⟨k, by omega⟩ : Fin m) := by
    simp [Finset.mem_Iic, Fin.le_def]
  have hins : insert (⟨k + 1, hk⟩ : Fin m) (Finset.Iic (⟨k, by omega⟩ : Fin m)) =
      Finset.Iic (⟨k + 1, hk⟩ : Fin m) := by
    ext r
    simp only [Finset.mem_insert, Finset.mem_Iic, Fin.ext_iff, Fin.le_def]
    omega
  rw [← hins, Finset.sum_insert hnot, add_comm]

private lemma partialSum_of_eq_prefix {m : ℕ} (x y : Fin m → ℕ) (r : Fin m)
    (h : ∀ s : Fin m, s ≤ r → x s = y s) :
    partialSum x r = partialSum y r := by
  rw [partialSum_def, partialSum_def]
  exact Finset.sum_congr rfl fun s hs ↦ h s (Finset.mem_Iic.mp hs)

private lemma partialSum_exchange_gt {m : ℕ} {α : Fin m → ℕ} {i j : Fin m}
    (hij : i < j) (hαi : 1 ≤ α i) (r : Fin m) :
    (r < i → partialSum (α - Pi.single i 1 + Pi.single j 1) r = partialSum α r) ∧
    (i ≤ r → r < j → partialSum (α - Pi.single i 1 + Pi.single j 1) r + 1 = partialSum α r) ∧
    (j ≤ r → partialSum (α - Pi.single i 1 + Pi.single j 1) r = partialSum α r) := by
  let α' : Fin m → ℕ := α - Pi.single i 1 + Pi.single j 1
  have hne : i ≠ j := ne_of_lt hij
  have hα'i : α' i = α i - 1 := by simp [α', hne]
  have hα'j : α' j = α j + 1 := by simp [α', Ne.symm hne]
  have hα'other : ∀ s : Fin m, s ≠ i → s ≠ j → α' s = α s := fun s hsi hsj ↦ by
    simp [α', hsi, hsj]
  refine ⟨fun hri ↦ ?_, fun hir hrj ↦ ?_, fun hjr ↦ ?_⟩
  · exact partialSum_of_eq_prefix α' α r fun s hsr ↦
      hα'other s (ne_of_lt (lt_of_le_of_lt hsr hri))
        (ne_of_lt (lt_of_le_of_lt hsr (lt_trans hri hij)))
  · have hi_mem : i ∈ Finset.Iic r := Finset.mem_Iic.mpr hir
    rw [partialSum_def, partialSum_def,
      ← Finset.add_sum_erase (Finset.Iic r) α' hi_mem,
      ← Finset.add_sum_erase (Finset.Iic r) α hi_mem]
    have hrest : ∑ s ∈ (Finset.Iic r).erase i, α' s = ∑ s ∈ (Finset.Iic r).erase i, α s := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsi : s ≠ i := (Finset.mem_erase.mp hs).1
      have hsr : s ≤ r := Finset.mem_Iic.mp (Finset.mem_erase.mp hs).2
      exact hα'other s hsi (ne_of_lt (lt_of_le_of_lt hsr hrj))
    rw [hrest, hα'i]
    omega
  · have hi_mem : i ∈ Finset.Iic r := Finset.mem_Iic.mpr (le_trans (le_of_lt hij) hjr)
    have hj_mem : j ∈ (Finset.Iic r).erase i :=
      Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_Iic.mpr hjr⟩
    rw [partialSum_def, partialSum_def,
      ← Finset.add_sum_erase (Finset.Iic r) α' hi_mem,
      ← Finset.add_sum_erase ((Finset.Iic r).erase i) α' hj_mem,
      ← Finset.add_sum_erase (Finset.Iic r) α hi_mem,
      ← Finset.add_sum_erase ((Finset.Iic r).erase i) α hj_mem]
    have hrest : ∑ s ∈ ((Finset.Iic r).erase i).erase j, α' s =
        ∑ s ∈ ((Finset.Iic r).erase i).erase j, α s := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      exact hα'other s (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
        (Finset.mem_erase.mp hs).1
    rw [hrest, hα'i, hα'j]
    omega

private lemma partialSum_exchange_lt {m : ℕ} {α : Fin m → ℕ} {i j : Fin m}
    (hji : j < i) (hαi : 1 ≤ α i) (r : Fin m) :
    (r < j → partialSum (α - Pi.single i 1 + Pi.single j 1) r = partialSum α r) ∧
    (j ≤ r → r < i → partialSum (α - Pi.single i 1 + Pi.single j 1) r = partialSum α r + 1) ∧
    (i ≤ r → partialSum (α - Pi.single i 1 + Pi.single j 1) r = partialSum α r) := by
  let α' : Fin m → ℕ := α - Pi.single i 1 + Pi.single j 1
  have hne : i ≠ j := Ne.symm (ne_of_lt hji)
  have hα'i : α' i = α i - 1 := by simp [α', hne]
  have hα'j : α' j = α j + 1 := by simp [α', Ne.symm hne]
  have hα'other : ∀ s : Fin m, s ≠ i → s ≠ j → α' s = α s := fun s hsi hsj ↦ by
    simp [α', hsi, hsj]
  refine ⟨fun hrj ↦ ?_, fun hjr hri ↦ ?_, fun hir ↦ ?_⟩
  · exact partialSum_of_eq_prefix α' α r fun s hsr ↦
      hα'other s (ne_of_lt (lt_of_le_of_lt hsr (lt_trans hrj hji)))
        (ne_of_lt (lt_of_le_of_lt hsr hrj))
  · have hj_mem : j ∈ Finset.Iic r := Finset.mem_Iic.mpr hjr
    rw [partialSum_def, partialSum_def,
      ← Finset.add_sum_erase (Finset.Iic r) α' hj_mem,
      ← Finset.add_sum_erase (Finset.Iic r) α hj_mem]
    have hrest : ∑ s ∈ (Finset.Iic r).erase j, α' s = ∑ s ∈ (Finset.Iic r).erase j, α s := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsj : s ≠ j := (Finset.mem_erase.mp hs).1
      have hsr : s ≤ r := Finset.mem_Iic.mp (Finset.mem_erase.mp hs).2
      exact hα'other s (ne_of_lt (lt_of_le_of_lt hsr hri)) hsj
    rw [hrest, hα'j]
    omega
  · have hi_mem : i ∈ Finset.Iic r := Finset.mem_Iic.mpr hir
    have hj_mem : j ∈ (Finset.Iic r).erase i :=
      Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_Iic.mpr (le_trans (le_of_lt hji) hir)⟩
    rw [partialSum_def, partialSum_def,
      ← Finset.add_sum_erase (Finset.Iic r) α' hi_mem,
      ← Finset.add_sum_erase ((Finset.Iic r).erase i) α' hj_mem,
      ← Finset.add_sum_erase (Finset.Iic r) α hi_mem,
      ← Finset.add_sum_erase ((Finset.Iic r).erase i) α hj_mem]
    have hrest : ∑ s ∈ ((Finset.Iic r).erase i).erase j, α' s =
        ∑ s ∈ ((Finset.Iic r).erase i).erase j, α s := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      exact hα'other s (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
        (Finset.mem_erase.mp hs).1
    rw [hrest, hα'i, hα'j]
    omega

private lemma sum_exchange_eq {m : ℕ} {α : Fin m → ℕ} {i j : Fin m}
    (hij : i ≠ j) (hαi : 1 ≤ α i) :
    ∑ r : Fin m, (α - Pi.single i 1 + Pi.single j 1 : Fin m → ℕ) r = ∑ r : Fin m, α r := by
  let α' : Fin m → ℕ := α - Pi.single i 1 + Pi.single j 1
  rcases m with _ | d
  · exact Fin.elim0 i
  · rw [← partialSum_last α', ← partialSum_last α]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (partialSum_exchange_gt hlt hαi (Fin.last d)).2.2 (Fin.le_last j)
    · exact absurd rfl hij
    · exact (partialSum_exchange_lt hgt hαi (Fin.last d)).2.2 (Fin.le_last i)

/-! ### 3. Lemma 3.1: Existence of a Feasible Index -/

/-- **Lemma 3.1, Case (a)**: when $i = 1$ (0-indexed `i = 0`), there exists a feasible index
$j > 0$. -/
theorem exists_feasibleIndex_zero {m n : ℕ} {l u : Fin (m - 1) → ℕ}
    {α β : Fin m → ℕ} (hα : α ∈ partialSumFinset n l u) (hβ : β ∈ partialSumFinset n l u)
    {i : Fin m} (hi0 : i.val = 0) (hbi : β i < α i) :
    ∃ j : Fin m, i < j ∧ IsFeasibleIndex n l u α β i j := by
  obtain ⟨hα_sum, hα_ps⟩ := mem_partialSumFinset.mp hα
  obtain ⟨hβ_sum, hβ_ps⟩ := mem_partialSumFinset.mp hβ
  have hex : ∃ j : Fin m, i < j ∧ α j < β j := by
    by_contra hno
    push Not at hno
    have hsplit_α : α i + ∑ k ∈ Finset.univ.erase i, α k = n := by
      rw [← hα_sum]; exact Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)
    have hsplit_β : β i + ∑ k ∈ Finset.univ.erase i, β k = n := by
      rw [← hβ_sum]; exact Finset.add_sum_erase Finset.univ β (Finset.mem_univ i)
    have hrest : ∑ k ∈ Finset.univ.erase i, β k ≤ ∑ k ∈ Finset.univ.erase i, α k := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      have hne_val : k.val ≠ i.val := fun h ↦ hki (Fin.ext h)
      have hik : i < k := Fin.lt_def.mpr (by omega)
      exact hno k hik
    omega
  let S : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ i < k ∧ α k < β k
  have hS : S.Nonempty := by
    obtain ⟨j, hij, hjlt⟩ := hex
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij, hjlt⟩⟩
  let j := S.min' hS
  have hjS := Finset.mem_filter.mp (Finset.min'_mem S hS)
  have hj_min : ∀ k : Fin m, i < k → k < j → β k ≤ α k := by
    intro k hik hkj
    by_contra hlt
    push Not at hlt
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hik, hlt⟩
    exact not_lt_of_ge (Finset.min'_le S k hkS) hkj
  have hps_gt : ∀ (k : ℕ) (hk : k < m - 1), k < j.val →
      partialSum β ⟨k, by omega⟩ < partialSum α ⟨k, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro _ _
      have heq0 : (⟨0, by omega⟩ : Fin m) = i := Fin.ext hi0.symm
      rw [heq0, partialSum_def, partialSum_def]
      have hIic : Finset.Iic i = {i} := by
        ext r
        simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff, Fin.le_def]
        omega
      rw [hIic, Finset.sum_singleton, Finset.sum_singleton]
      exact hbi
    | succ k ih =>
      intro hk hkj
      have hk' : k < m - 1 := by omega
      have hkj' : k < j.val := by omega
      rw [← partialSum_step α (by omega : k + 1 < m), ← partialSum_step β (by omega : k + 1 < m)]
      have hik : i < (⟨k + 1, by omega⟩ : Fin m) := Fin.lt_def.mpr (by dsimp only; omega)
      have hkj_fin : (⟨k + 1, by omega⟩ : Fin m) < j := Fin.lt_def.mpr (by dsimp only; omega)
      have hge := hj_min ⟨k + 1, by omega⟩ hik hkj_fin
      have hprev := ih hk' hkj'
      omega
  refine ⟨j, hjS.2.1, Or.inr ⟨hjS.2.1, hjS.2.2, fun k _ hkj ↦ ?_⟩⟩
  have hβ_low := (hβ_ps k).1
  have hgt := hps_gt k.val k.isLt hkj
  omega

/-- **Lemma 3.1, Case (b)**: when $i = m$ (0-indexed `i = m - 1`), there exists a feasible index
$j < i$. -/
theorem exists_feasibleIndex_last {m n : ℕ} {l u : Fin (m - 1) → ℕ}
    {α β : Fin m → ℕ} (hα : α ∈ partialSumFinset n l u) (hβ : β ∈ partialSumFinset n l u)
    {i : Fin m} (him : i.val + 1 = m) (hbi : β i < α i) :
    ∃ j : Fin m, j < i ∧ IsFeasibleIndex n l u α β i j := by
  obtain ⟨hα_sum, hα_ps⟩ := mem_partialSumFinset.mp hα
  obtain ⟨hβ_sum, hβ_ps⟩ := mem_partialSumFinset.mp hβ
  have hex : ∃ j : Fin m, j < i ∧ α j < β j := by
    by_contra hno
    push Not at hno
    have hsplit_α : α i + ∑ k ∈ Finset.univ.erase i, α k = n := by
      rw [← hα_sum]; exact Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)
    have hsplit_β : β i + ∑ k ∈ Finset.univ.erase i, β k = n := by
      rw [← hβ_sum]; exact Finset.add_sum_erase Finset.univ β (Finset.mem_univ i)
    have hrest : ∑ k ∈ Finset.univ.erase i, β k ≤ ∑ k ∈ Finset.univ.erase i, α k := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      have hne_val : k.val ≠ i.val := fun h ↦ hki (Fin.ext h)
      have hki_lt : k < i := Fin.lt_def.mpr (by have := k.isLt; omega)
      exact hno k hki_lt
    omega
  let S : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ k < i ∧ α k < β k
  have hS : S.Nonempty := by
    obtain ⟨j, hji, hjlt⟩ := hex
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji, hjlt⟩⟩
  let j := S.max' hS
  have hjS := Finset.mem_filter.mp (Finset.max'_mem S hS)
  have hj_max : ∀ k : Fin m, j < k → k < i → β k ≤ α k := by
    intro k hjk hki
    by_contra hlt
    push Not at hlt
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki, hlt⟩
    exact not_lt_of_ge (Finset.le_max' S k hkS) hjk
  have hps_lt : ∀ k : Fin (m - 1), j.val ≤ k.val →
      partialSum α ⟨k.val, by omega⟩ < partialSum β ⟨k.val, by omega⟩ := by
    intro k hjk
    have hcompl_α := partialSum_add_compl α ⟨k.val, by omega⟩
    have hcompl_β := partialSum_add_compl β ⟨k.val, by omega⟩
    rw [hα_sum] at hcompl_α
    rw [hβ_sum] at hcompl_β
    have hi_mem : i ∈ Finset.Ioi (⟨k.val, by omega⟩ : Fin m) :=
      Finset.mem_Ioi.mpr (Fin.lt_def.mpr (by dsimp only; have := k.isLt; omega))
    have hsplit_α := Finset.add_sum_erase (Finset.Ioi ⟨k.val, by omega⟩) α hi_mem
    have hsplit_β := Finset.add_sum_erase (Finset.Ioi ⟨k.val, by omega⟩) β hi_mem
    have htail : ∑ r ∈ (Finset.Ioi ⟨k.val, by omega⟩).erase i, β r ≤
        ∑ r ∈ (Finset.Ioi ⟨k.val, by omega⟩).erase i, α r := by
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hri : r ≠ i := (Finset.mem_erase.mp hr).1
      have hne_val : r.val ≠ i.val := fun h ↦ hri (Fin.ext h)
      have hkr : (⟨k.val, by omega⟩ : Fin m) < r := Finset.mem_Ioi.mp (Finset.mem_erase.mp hr).2
      have hjr : j < r := lt_of_le_of_lt (Fin.le_def.mpr hjk) hkr
      have hri_lt : r < i := Fin.lt_def.mpr (by have := r.isLt; omega)
      exact hj_max r hjr hri_lt
    omega
  refine ⟨j, hjS.2.1, Or.inl ⟨hjS.2.1, hjS.2.2, fun k hjk _ ↦ ?_⟩⟩
  have hβ_up := (hβ_ps k).2
  have hlt := hps_lt k hjk
  omega

/-- **Lemma 3.1, Case (c), step `(C1)` (strictly below upper bounds)**: when there is no
feasible $j < i$ and $S_t(\alpha) < u_t$ holds for all $t$ with $r \le t < i$, we have
$\alpha_r \ge \beta_r$, and consequently $S_k(\alpha) \ge S_k(\beta)$ holds for all $k < i$
whenever $S_t(\alpha) < u_t$ for all $t < i$, as well as for all $k < i$ at or above the largest
$t < i$ with $S_t(\alpha) = u_t$. -/
theorem partialSum_ge_of_no_feasible_lt {m n : ℕ} {l u : Fin (m - 1) → ℕ}
    {α β : Fin m → ℕ} (hα : α ∈ partialSumFinset n l u) (hβ : β ∈ partialSumFinset n l u)
    {i : Fin m} (hno : ∀ j : Fin m, j < i → ¬ IsFeasibleIndex n l u α β i j) :
    (∀ k : Fin (m - 1), k.val < i.val →
      (∀ t : Fin (m - 1), k.val ≤ t.val → t.val < i.val →
        partialSum α ⟨t.val, by omega⟩ < u t) →
      partialSum β ⟨k.val, by omega⟩ ≤ partialSum α ⟨k.val, by omega⟩) ∧
    (∀ k : Fin (m - 1), k.val < i.val →
      (∀ t : Fin (m - 1), k.val < t.val → t.val < i.val →
        partialSum α ⟨t.val, by omega⟩ < u t) →
      partialSum β ⟨k.val, by omega⟩ ≤ partialSum α ⟨k.val, by omega⟩) := by
  obtain ⟨_, hα_ps⟩ := mem_partialSumFinset.mp hα
  obtain ⟨_, hβ_ps⟩ := mem_partialSumFinset.mp hβ
  have hge_of_strict_suffix : ∀ r : Fin (m - 1), r.val < i.val →
      (∀ t : Fin (m - 1), r.val ≤ t.val → t.val < i.val →
        partialSum α ⟨t.val, by omega⟩ < u t) →
      β ⟨r.val, by omega⟩ ≤ α ⟨r.val, by omega⟩ := by
    intro r hri hstrict
    by_contra hlt
    push Not at hlt
    exact hno ⟨r.val, by omega⟩ (Fin.lt_def.mpr hri)
      (Or.inl ⟨Fin.lt_def.mpr hri, hlt, hstrict⟩)
  have hpart1 : ∀ (k : ℕ) (hk : k < m - 1), k < i.val →
      (∀ t : Fin (m - 1), k ≤ t.val → t.val < i.val →
        partialSum α ⟨t.val, by omega⟩ < u t) →
      partialSum β ⟨k, by omega⟩ ≤ partialSum α ⟨k, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk h0i hstrict
      rw [partialSum_def, partialSum_def]
      have hIic : Finset.Iic (⟨0, by omega⟩ : Fin m) = {⟨0, by omega⟩} := by
        ext r; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff, Fin.le_def]
        omega
      rw [hIic, Finset.sum_singleton, Finset.sum_singleton]
      exact hge_of_strict_suffix ⟨0, hk⟩ h0i hstrict
    | succ k ih =>
      intro hk hki hstrict
      have hk' : k < m - 1 := by omega
      have hki' : k < i.val := by omega
      rw [← partialSum_step α (by omega : k + 1 < m), ← partialSum_step β (by omega : k + 1 < m)]
      have hprev : partialSum β ⟨k, by omega⟩ ≤ partialSum α ⟨k, by omega⟩ := by
        rcases eq_or_lt_of_le (hα_ps ⟨k, hk'⟩).2 with heq_u | hlt_u
        · have hβ_le := (hβ_ps ⟨k, hk'⟩).2
          dsimp only at heq_u hβ_le
          omega
        · exact ih hk' hki' fun t hkt hti ↦ by
            rcases eq_or_lt_of_le hkt with h_eq | h_gt
            · have ht_eq : t = ⟨k, hk'⟩ := Fin.ext h_eq.symm
              rw [ht_eq]; exact hlt_u
            · exact hstrict t h_gt hti
      have hcur := hge_of_strict_suffix ⟨k + 1, hk⟩ hki hstrict
      dsimp only at hcur
      change partialSum β ⟨k, by omega⟩ + β ⟨k + 1, by omega⟩ ≤
        partialSum α ⟨k, by omega⟩ + α ⟨k + 1, by omega⟩
      omega
  refine ⟨fun k hki hstrict ↦ hpart1 k.val k.isLt hki hstrict, fun k hki htail ↦ ?_⟩
  rcases eq_or_lt_of_le (hα_ps k).2 with heq | hlt
  · have hβ_le := (hβ_ps k).2
    omega
  · refine hpart1 k.val k.isLt hki fun t hkt hti ↦ ?_
    rcases eq_or_lt_of_le hkt with h_eq | h_gt
    · have ht_eq : t = k := Fin.ext h_eq.symm
      rw [ht_eq]; exact hlt
    · exact htail t h_gt hti

/-- **Lemma 3.1, Case (c), step `(C2)`**: if $0 < i < m - 1$ and there is no feasible $j < i$, then
$S_i(\alpha) > S_i(\beta)$. -/
theorem partialSum_gt_at_of_no_feasible_lt {m n : ℕ} {l u : Fin (m - 1) → ℕ}
    {α β : Fin m → ℕ} (hα : α ∈ partialSumFinset n l u) (hβ : β ∈ partialSumFinset n l u)
    {i : Fin m} (hi0 : 0 < i.val) (him : i.val + 1 < m) (hbi : β i < α i)
    (hno : ∀ j : Fin m, j < i → ¬ IsFeasibleIndex n l u α β i j) :
    partialSum β i < partialSum α i := by
  let im1 : Fin (m - 1) := ⟨i.val - 1, by omega⟩
  have hprev : partialSum β ⟨im1.val, by omega⟩ ≤ partialSum α ⟨im1.val, by omega⟩ := by
    refine (partialSum_ge_of_no_feasible_lt hα hβ hno).2 im1 (by dsimp [im1]; omega) ?_
    intro t hkt hti
    dsimp [im1] at hkt
    omega
  have hi_eq : (⟨(i.val - 1) + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
  have hstep_α := partialSum_step α (k := i.val - 1) (by omega)
  have hstep_β := partialSum_step β (k := i.val - 1) (by omega)
  rw [hi_eq] at hstep_α hstep_β
  change partialSum α ⟨im1.val, by omega⟩ + α i = partialSum α i at hstep_α
  change partialSum β ⟨im1.val, by omega⟩ + β i = partialSum β i at hstep_β
  omega

/-- **Lemma 3.1, Case (c), step `(C3)`**: if $0 < i < m - 1$ and there is no feasible $j < i$, then
$S_i(\alpha) > l_i$. -/
theorem lower_lt_partialSum_at_of_no_feasible_lt {m n : ℕ} {l u : Fin (m - 1) → ℕ}
    {α β : Fin m → ℕ} (hα : α ∈ partialSumFinset n l u) (hβ : β ∈ partialSumFinset n l u)
    {i : Fin m} (hi0 : 0 < i.val) (him : i.val + 1 < m) (hbi : β i < α i)
    (hno : ∀ j : Fin m, j < i → ¬ IsFeasibleIndex n l u α β i j) :
    l ⟨i.val, by omega⟩ < partialSum α i := by
  obtain ⟨_, hβ_ps⟩ := mem_partialSumFinset.mp hβ
  have hlow := (hβ_ps ⟨i.val, by omega⟩).1
  change l ⟨i.val, by omega⟩ ≤ partialSum β i at hlow
  have hgt := partialSum_gt_at_of_no_feasible_lt hα hβ hi0 him hbi hno
  omega

/-- **Lemma 3.1, Case (c), step `(C4)`**: if $0 < i < m - 1$ and there is no feasible $j < i$, then
there exists an index $j > i$ with $\alpha_j < \beta_j$. -/
theorem exists_gt_lt_of_no_feasible_lt {m n : ℕ} {l u : Fin (m - 1) → ℕ}
    {α β : Fin m → ℕ} (hα : α ∈ partialSumFinset n l u) (hβ : β ∈ partialSumFinset n l u)
    {i : Fin m} (hi0 : 0 < i.val) (him : i.val + 1 < m) (hbi : β i < α i)
    (hno : ∀ j : Fin m, j < i → ¬ IsFeasibleIndex n l u α β i j) :
    ∃ j : Fin m, i < j ∧ α j < β j := by
  obtain ⟨hα_sum, _⟩ := mem_partialSumFinset.mp hα
  obtain ⟨hβ_sum, _⟩ := mem_partialSumFinset.mp hβ
  have hgt := partialSum_gt_at_of_no_feasible_lt hα hβ hi0 him hbi hno
  by_contra hno_j
  push Not at hno_j
  have hcompl_α := partialSum_add_compl α i
  have hcompl_β := partialSum_add_compl β i
  rw [hα_sum] at hcompl_α
  rw [hβ_sum] at hcompl_β
  have htail : ∑ r ∈ Finset.Ioi i, β r ≤ ∑ r ∈ Finset.Ioi i, α r :=
    Finset.sum_le_sum fun r hr ↦ hno_j r (Finset.mem_Ioi.mp hr)
  omega

/-- **Lemma 3.1, Case (c), steps `(C5)`–`(C6)`**: if $0 < i < m - 1$ and there is no feasible
$j < i$, then the least $j > i$ with $\alpha_j < \beta_j$ satisfies $S_k(\alpha) > S_k(\beta) \ge
l_k$ for all $i \le k < j$, and hence is feasible under Definition 3.1(ii). -/
theorem feasible_min_gt_of_no_feasible_lt {m n : ℕ} {l u : Fin (m - 1) → ℕ}
    {α β : Fin m → ℕ} (hα : α ∈ partialSumFinset n l u) (hβ : β ∈ partialSumFinset n l u)
    {i : Fin m} (hi0 : 0 < i.val) (him : i.val + 1 < m) (hbi : β i < α i)
    (hno : ∀ j : Fin m, j < i → ¬ IsFeasibleIndex n l u α β i j) :
    ∃ j : Fin m, i < j ∧ IsFeasibleIndex n l u α β i j ∧
      ∀ k : Fin m, i < k → k < j → β k ≤ α k := by
  obtain ⟨_, hβ_ps⟩ := mem_partialSumFinset.mp hβ
  have hex := exists_gt_lt_of_no_feasible_lt hα hβ hi0 him hbi hno
  let S : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ i < k ∧ α k < β k
  have hS : S.Nonempty := by
    obtain ⟨j, hij, hjlt⟩ := hex
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij, hjlt⟩⟩
  let j := S.min' hS
  have hjS := Finset.mem_filter.mp (Finset.min'_mem S hS)
  have hj_min : ∀ k : Fin m, i < k → k < j → β k ≤ α k := by
    intro k hik hkj
    by_contra hlt
    push Not at hlt
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hik, hlt⟩
    exact not_lt_of_ge (Finset.min'_le S k hkS) hkj
  have hC5 : ∀ (k : ℕ) (hk : k < m - 1), i.val ≤ k → k < j.val →
      partialSum β ⟨k, by omega⟩ < partialSum α ⟨k, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro _ hik _
      omega
    | succ k ih =>
      intro hk hik hkj
      rcases eq_or_lt_of_le hik with heq | hgt
      · have heq_i : (⟨k + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
        rw [heq_i]
        exact partialSum_gt_at_of_no_feasible_lt hα hβ hi0 him hbi hno
      · have hk' : k < m - 1 := by omega
        have hik' : i.val ≤ k := by omega
        have hkj' : k < j.val := by omega
        rw [← partialSum_step α (by omega : k + 1 < m), ← partialSum_step β (by omega : k + 1 < m)]
        have hprev := ih hk' hik' hkj'
        have hik_fin : i < (⟨k + 1, by omega⟩ : Fin m) := Fin.lt_def.mpr (by dsimp only; omega)
        have hkj_fin : (⟨k + 1, by omega⟩ : Fin m) < j := Fin.lt_def.mpr (by dsimp only; omega)
        have hge := hj_min ⟨k + 1, by omega⟩ hik_fin hkj_fin
        change partialSum β ⟨k, by omega⟩ + β ⟨k + 1, by omega⟩ <
          partialSum α ⟨k, by omega⟩ + α ⟨k + 1, by omega⟩
        omega
  refine ⟨j, hjS.2.1, Or.inr ⟨hjS.2.1, hjS.2.2, fun k hik hkj ↦ ?_⟩, hj_min⟩
  have hlow := (hβ_ps k).1
  have hgt := hC5 k.val k.isLt hik hkj
  omega

/-- **Lemma 3.1, Symmetric Case (c')**: if $0 < i < m - 1$ and there is no feasible $j > i$, then
the greatest $j < i$ with $\alpha_j < \beta_j$ satisfies $S_k(\alpha) < S_k(\beta) \le u_k$ for all
$j \le k < i$, and hence is feasible under Definition 3.1(i). -/
theorem feasible_max_lt_of_no_feasible_gt {m n : ℕ} {l u : Fin (m - 1) → ℕ}
    {α β : Fin m → ℕ} (hα : α ∈ partialSumFinset n l u) (hβ : β ∈ partialSumFinset n l u)
    {i : Fin m} (hi0 : 0 < i.val) (him : i.val + 1 < m) (hbi : β i < α i)
    (hno : ∀ j : Fin m, i < j → ¬ IsFeasibleIndex n l u α β i j) :
    ∃ j : Fin m, j < i ∧ IsFeasibleIndex n l u α β i j ∧
      ∀ k : Fin m, j < k → k < i → β k ≤ α k := by
  obtain ⟨hα_sum, hα_ps⟩ := mem_partialSumFinset.mp hα
  obtain ⟨hβ_sum, hβ_ps⟩ := mem_partialSumFinset.mp hβ
  have hge_of_strict_prefix : ∀ r : Fin (m - 1), i.val ≤ r.val →
      (∀ t : Fin (m - 1), i.val ≤ t.val → t.val ≤ r.val →
        l t < partialSum α ⟨t.val, by omega⟩) →
      β ⟨r.val + 1, by omega⟩ ≤ α ⟨r.val + 1, by omega⟩ := by
    intro r hir hstrict
    by_contra hlt
    push Not at hlt
    let jcand : Fin m := ⟨r.val + 1, by omega⟩
    have hij : i < jcand := Fin.lt_def.mpr (by dsimp [jcand]; omega)
    exact hno jcand hij (Or.inr ⟨hij, hlt, fun t hit htj ↦ by
      dsimp [jcand] at htj
      exact hstrict t hit (by omega)⟩)
  have hdown : ∀ (d : ℕ) (k : Fin (m - 1)),
      k.val + d = m - 2 → i.val ≤ k.val →
      (∀ t : Fin (m - 1), i.val ≤ t.val → t.val < k.val →
        l t < partialSum α ⟨t.val, by omega⟩) →
      partialSum α ⟨k.val, by omega⟩ ≤ partialSum β ⟨k.val, by omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro k hkd hik hpref
      rcases eq_or_lt_of_le (hα_ps k).1 with heq | hgt
      · have hβ_low := (hβ_ps k).1
        omega
      · have hstrict_all : ∀ t : Fin (m - 1), i.val ≤ t.val → t.val ≤ k.val →
            l t < partialSum α ⟨t.val, by omega⟩ := by
          intro t hit htk
          rcases eq_or_lt_of_le htk with h_eq | h_lt
          · have ht_eq : t = k := Fin.ext h_eq
            rw [ht_eq]; exact hgt
          · exact hpref t hit h_lt
        have hlast_ge := hge_of_strict_prefix k hik hstrict_all
        have hlast_idx : (⟨k.val + 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hlast_idx] at hlast_ge
        have hstep_α := partialSum_step α (k := m - 2) (by omega)
        have hstep_β := partialSum_step β (k := m - 2) (by omega)
        have hcompl_α := partialSum_add_compl α ⟨m - 2, by omega⟩
        have hcompl_β := partialSum_add_compl β ⟨m - 2, by omega⟩
        rw [hα_sum] at hcompl_α
        rw [hβ_sum] at hcompl_β
        have hIoi : Finset.Ioi (⟨m - 2, by omega⟩ : Fin m) = {⟨m - 1, by omega⟩} := by
          ext s
          simp only [Finset.mem_Ioi, Finset.mem_singleton, Fin.ext_iff, Fin.lt_def]
          have hs := s.isLt
          omega
        rw [hIoi, Finset.sum_singleton] at hcompl_α hcompl_β
        have hk_eq : (⟨k.val, by omega⟩ : Fin m) = ⟨m - 2, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hk_eq]
        omega
    | succ d ih =>
      intro k hkd hik hpref
      rcases eq_or_lt_of_le (hα_ps k).1 with heq | hgt
      · have hβ_low := (hβ_ps k).1
        omega
      · have hstrict_all : ∀ t : Fin (m - 1), i.val ≤ t.val → t.val ≤ k.val →
            l t < partialSum α ⟨t.val, by omega⟩ := by
          intro t hit htk
          rcases eq_or_lt_of_le htk with h_eq | h_lt
          · have ht_eq : t = k := Fin.ext h_eq
            rw [ht_eq]; exact hgt
          · exact hpref t hit h_lt
        let k' : Fin (m - 1) := ⟨k.val + 1, by omega⟩
        have hnext := ih k' (by dsimp [k']; omega) (by dsimp [k']; omega)
          (fun t hit htk' ↦ hstrict_all t hit (by dsimp [k'] at htk'; omega))
        have hcur_ge := hge_of_strict_prefix k hik hstrict_all
        have hstep_α := partialSum_step α (k := k.val) (by omega)
        have hstep_β := partialSum_step β (k := k.val) (by omega)
        change partialSum α ⟨k.val, by omega⟩ + α ⟨k.val + 1, by omega⟩ =
          partialSum α ⟨k'.val, by omega⟩ at hstep_α
        change partialSum β ⟨k.val, by omega⟩ + β ⟨k.val + 1, by omega⟩ =
          partialSum β ⟨k'.val, by omega⟩ at hstep_β
        omega
  have hSi_le : partialSum α i ≤ partialSum β i := by
    let ik : Fin (m - 1) := ⟨i.val, by omega⟩
    exact hdown ((m - 2) - i.val) ik (by dsimp [ik]; omega) le_rfl (fun t hit hti ↦ by
      dsimp [ik] at hti; omega)
  have hSim1_lt : partialSum α ⟨i.val - 1, by omega⟩ < partialSum β ⟨i.val - 1, by omega⟩ := by
    have hi_eq : (⟨(i.val - 1) + 1, by omega⟩ : Fin m) = i := Fin.ext (by dsimp only; omega)
    have hstep_α := partialSum_step α (k := i.val - 1) (by omega)
    have hstep_β := partialSum_step β (k := i.val - 1) (by omega)
    rw [hi_eq] at hstep_α hstep_β
    omega
  have hex : ∃ j : Fin m, j < i ∧ α j < β j := by
    by_contra hno_j
    push Not at hno_j
    have hle : ∀ (r : ℕ) (hr : r < i.val),
        partialSum β ⟨r, by omega⟩ ≤ partialSum α ⟨r, by omega⟩ := by
      intro r
      induction r with
      | zero =>
        intro _
        rw [partialSum_def, partialSum_def]
        have hIic : Finset.Iic (⟨0, by omega⟩ : Fin m) = {⟨0, by omega⟩} := by
          ext s; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff, Fin.le_def]
          omega
        rw [hIic, Finset.sum_singleton, Finset.sum_singleton]
        exact hno_j ⟨0, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega))
      | succ r ih =>
        intro hri
        rw [← partialSum_step α (by omega : r + 1 < m), ← partialSum_step β (by omega : r + 1 < m)]
        have hprev := ih (by omega)
        have hcur := hno_j ⟨r + 1, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega))
        change partialSum β ⟨r, by omega⟩ + β ⟨r + 1, by omega⟩ ≤
          partialSum α ⟨r, by omega⟩ + α ⟨r + 1, by omega⟩
        omega
    have h := hle (i.val - 1) (by omega)
    omega
  let S : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ k < i ∧ α k < β k
  have hS : S.Nonempty := by
    obtain ⟨j, hji, hjlt⟩ := hex
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji, hjlt⟩⟩
  let j := S.max' hS
  have hjS := Finset.mem_filter.mp (Finset.max'_mem S hS)
  have hj_max : ∀ k : Fin m, j < k → k < i → β k ≤ α k := by
    intro k hjk hki
    by_contra hlt
    push Not at hlt
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki, hlt⟩
    exact not_lt_of_ge (Finset.le_max' S k hkS) hjk
  have hps_lt_down : ∀ (d : ℕ) (k : Fin (m - 1)),
      k.val + d = i.val - 1 → j.val ≤ k.val →
      partialSum α ⟨k.val, by omega⟩ < partialSum β ⟨k.val, by omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro k hkd _
      have hk_eq : (⟨k.val, by omega⟩ : Fin m) = ⟨i.val - 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hk_eq]
      exact hSim1_lt
    | succ d ih =>
      intro k hkd hjk
      let k' : Fin (m - 1) := ⟨k.val + 1, by omega⟩
      have hnext := ih k' (by dsimp [k']; omega) (by dsimp [k']; omega)
      have hjk_fin : j < (⟨k.val + 1, by omega⟩ : Fin m) :=
        Fin.lt_def.mpr (by dsimp only; omega)
      have hki_fin : (⟨k.val + 1, by omega⟩ : Fin m) < i :=
        Fin.lt_def.mpr (by dsimp only; omega)
      have hge := hj_max ⟨k.val + 1, by omega⟩ hjk_fin hki_fin
      have hstep_α := partialSum_step α (k := k.val) (by omega)
      have hstep_β := partialSum_step β (k := k.val) (by omega)
      change partialSum α ⟨k.val, by omega⟩ + α ⟨k.val + 1, by omega⟩ =
        partialSum α ⟨k'.val, by omega⟩ at hstep_α
      change partialSum β ⟨k.val, by omega⟩ + β ⟨k.val + 1, by omega⟩ =
        partialSum β ⟨k'.val, by omega⟩ at hstep_β
      omega
  refine ⟨j, hjS.2.1, Or.inl ⟨hjS.2.1, hjS.2.2, fun k hjk hki ↦ ?_⟩, hj_max⟩
  have hup := (hβ_ps k).2
  have hlt := hps_lt_down ((i.val - 1) - k.val) k (by omega) hjk
  omega

/-- **Lemma 3.1**: for any partial sum rectangle
$W = W_{m,n}(l, u) \subseteq \Omega_{m,n}$ with $\alpha, \beta \in W$ and $i \in \{1, \dots, m\}$
such that $\alpha_i > \beta_i$, there exists a feasible index $j$. -/
theorem exists_feasibleIndex {m n : ℕ} {l u : Fin (m - 1) → ℕ}
    {α β : Fin m → ℕ} (hα : α ∈ partialSumFinset n l u) (hβ : β ∈ partialSumFinset n l u)
    {i : Fin m} (hbi : β i < α i) :
    ∃ j : Fin m, IsFeasibleIndex n l u α β i j := by
  rcases Nat.eq_zero_or_pos i.val with hi0 | hi_pos
  · obtain ⟨j, _, hfeas⟩ := exists_feasibleIndex_zero hα hβ hi0 hbi
    exact ⟨j, hfeas⟩
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt i.isLt) with him | him
    · obtain ⟨j, _, hfeas⟩ := exists_feasibleIndex_last hα hβ him hbi
      exact ⟨j, hfeas⟩
    · by_cases hex_lt : ∃ j : Fin m, j < i ∧ IsFeasibleIndex n l u α β i j
      · obtain ⟨j, _, hfeas⟩ := hex_lt
        exact ⟨j, hfeas⟩
      · push Not at hex_lt
        obtain ⟨j, _, hfeas, _⟩ := feasible_min_gt_of_no_feasible_lt hα hβ hi_pos him hbi hex_lt
        exact ⟨j, hfeas⟩

/-! ### 4. Lemma 3.2 and Theorem 3.2: Exchange Closure and M-Convexity of $W_{m,n}(l, u)$ -/

/-- **Lemma 3.2, Case $j > i$**: for a feasible index $j > i$ with
$j = \min\{k > i : \alpha_k < \beta_k\}$, the exchanged vector $\alpha' = \alpha - e_i + e_j$
belongs to $W_{m,n}(l, u)$ (via consequences `(C7)`–`(C12)`). -/
theorem mem_partialSumFinset_exchange_of_feasible_gt {m n : ℕ} {l u : Fin (m - 1) → ℕ}
    {α β : Fin m → ℕ} (hα : α ∈ partialSumFinset n l u)
    {i j : Fin m} (hbi : β i < α i) (hij : i < j)
    (hfeas : IsFeasibleIndex n l u α β i j) :
    α - Pi.single i 1 + Pi.single j 1 ∈ partialSumFinset n l u := by
  obtain ⟨hα_sum, hα_ps⟩ := mem_partialSumFinset.mp hα
  have hαi : 1 ≤ α i := by omega
  have hgt_cond : ∀ k : Fin (m - 1), i.val ≤ k.val → k.val < j.val →
      l k < partialSum α ⟨k.val, by omega⟩ := by
    rcases isFeasibleIndex_iff.mp hfeas with ⟨hji, _, _⟩ | ⟨_, _, hcond⟩
    · exact absurd hji (not_lt_of_gt hij)
    · exact hcond
  rw [mem_partialSumFinset]
  refine ⟨by rw [sum_exchange_eq (ne_of_lt hij) hαi, hα_sum], fun k ↦ ?_⟩
  let r : Fin m := ⟨k.val, by omega⟩
  have hbounds := hα_ps k
  have hexch := partialSum_exchange_gt hij hαi r
  rcases lt_or_ge r i with hri | hir
  · rw [hexch.1 hri]
    exact hbounds
  · rcases lt_or_ge r j with hrj | hjr
    · have h1 := hexch.2.1 hir hrj
      have hlow := hgt_cond k (Fin.le_def.mp hir) (Fin.lt_def.mp hrj)
      change l k ≤ partialSum (α - Pi.single i 1 + Pi.single j 1) r ∧
        partialSum (α - Pi.single i 1 + Pi.single j 1) r ≤ u k
      change l k < partialSum α r at hlow
      change l k ≤ partialSum α r ∧ partialSum α r ≤ u k at hbounds
      omega
    · rw [hexch.2.2 hjr]
      exact hbounds

/-- **Lemma 3.2, Case $j < i$**: for a feasible index $j < i$ with
$j = \max\{k < i : \alpha_k < \beta_k\}$, the exchanged vector $\alpha' = \alpha - e_i + e_j$
belongs to $W_{m,n}(l, u)$. -/
theorem mem_partialSumFinset_exchange_of_feasible_lt {m n : ℕ} {l u : Fin (m - 1) → ℕ}
    {α β : Fin m → ℕ} (hα : α ∈ partialSumFinset n l u)
    {i j : Fin m} (hbi : β i < α i) (hji : j < i)
    (hfeas : IsFeasibleIndex n l u α β i j) :
    α - Pi.single i 1 + Pi.single j 1 ∈ partialSumFinset n l u := by
  obtain ⟨hα_sum, hα_ps⟩ := mem_partialSumFinset.mp hα
  have hαi : 1 ≤ α i := by omega
  have hlt_cond : ∀ k : Fin (m - 1), j.val ≤ k.val → k.val < i.val →
      partialSum α ⟨k.val, by omega⟩ < u k := by
    rcases isFeasibleIndex_iff.mp hfeas with ⟨_, _, hcond⟩ | ⟨hij, _, _⟩
    · exact hcond
    · exact absurd hij (not_lt_of_gt hji)
  rw [mem_partialSumFinset]
  refine ⟨by rw [sum_exchange_eq (Ne.symm (ne_of_lt hji)) hαi, hα_sum], fun k ↦ ?_⟩
  let r : Fin m := ⟨k.val, by omega⟩
  have hbounds := hα_ps k
  have hexch := partialSum_exchange_lt hji hαi r
  rcases lt_or_ge r j with hrj | hjr
  · rw [hexch.1 hrj]
    exact hbounds
  · rcases lt_or_ge r i with hri | hir
    · have h1 := hexch.2.1 hjr hri
      have hup := hlt_cond k (Fin.le_def.mp hjr) (Fin.lt_def.mp hri)
      change l k ≤ partialSum (α - Pi.single i 1 + Pi.single j 1) r ∧
        partialSum (α - Pi.single i 1 + Pi.single j 1) r ≤ u k
      change partialSum α r < u k at hup
      change l k ≤ partialSum α r ∧ partialSum α r ≤ u k at hbounds
      omega
    · rw [hexch.2.2 hir]
      exact hbounds

/-- **Lemma 3.2**: for any feasible index $j$ relative to
$\alpha, \beta \in W_{m,n}(l, u)$ and $i$ with $\alpha_i > \beta_i$, we have $\alpha_j < \beta_j$
and $\alpha' = \alpha - e_i + e_j \in W_{m,n}(l, u)$. -/
theorem mem_partialSumFinset_exchange {m n : ℕ} {l u : Fin (m - 1) → ℕ}
    {α β : Fin m → ℕ} (hα : α ∈ partialSumFinset n l u)
    {i j : Fin m} (hbi : β i < α i) (hfeas : IsFeasibleIndex n l u α β i j) :
    α j < β j ∧ α - Pi.single i 1 + Pi.single j 1 ∈ partialSumFinset n l u := by
  rcases isFeasibleIndex_iff.mp hfeas with ⟨hji, hjlt, _⟩ | ⟨hij, hjlt, _⟩
  · exact ⟨hjlt, mem_partialSumFinset_exchange_of_feasible_lt hα hbi hji hfeas⟩
  · exact ⟨hjlt, mem_partialSumFinset_exchange_of_feasible_gt hα hbi hij hfeas⟩

/-- **Theorem 3.2**: every partial sum rectangle
$W = W_{m,n}(l, u) \subseteq \Omega_{m,n}$ is M-convex. -/
theorem isMConvex_partialSumFinset (m n : ℕ) (l u : Fin (m - 1) → ℕ) :
    IsMConvex (toFinsuppFinset (partialSumFinset n l u) : Set (Fin m →₀ ℕ)) := by
  rw [isMConvex_toFinsuppFinset_iff]
  intro α hα β hβ i hbi
  obtain ⟨j, hfeas⟩ := exists_feasibleIndex hα hβ hbi
  exact ⟨j, mem_partialSumFinset_exchange hα hbi hfeas⟩

/-! ### 5. Remarks 3.1 and 3.2: Boundary Equalities $S_i(\alpha) = l_i$ and $S_j(\alpha) = u_j$ -/

/-- **Remark 3.1 (first part)**: if $i < m - 1$ and $S_i(\alpha) = l_i$, then no index $j > i$ is
feasible under Definition 3.1(ii), so any feasible index $j$ must satisfy $j < i$. -/
theorem not_feasible_gt_of_partialSum_eq_lower {m n : ℕ} {l u : Fin (m - 1) → ℕ}
    {α β : Fin m → ℕ} {i : Fin m} (him : i.val + 1 < m)
    (heq : partialSum α i = l ⟨i.val, by omega⟩) (j : Fin m) (hij : i < j) :
    ¬ IsFeasibleIndex n l u α β i j := by
  intro hfeas
  rcases isFeasibleIndex_iff.mp hfeas with ⟨hji, _, _⟩ | ⟨_, _, hcond⟩
  · exact absurd hji (not_lt_of_gt hij)
  · have h := hcond ⟨i.val, by omega⟩ le_rfl (Fin.lt_def.mpr hij)
    change l ⟨i.val, by omega⟩ < partialSum α i at h
    omega

/-- **Remark 3.1 (second part)**: if $j < i$ and $S_j(\alpha) = u_j$, then $j$ is not feasible
under Definition 3.1(i). -/
theorem not_feasible_lt_of_partialSum_eq_upper {m n : ℕ} {l u : Fin (m - 1) → ℕ}
    {α β : Fin m → ℕ} {i j : Fin m} (hji : j < i)
    (heq : partialSum α j = u ⟨j.val, by omega⟩) :
    ¬ IsFeasibleIndex n l u α β i j := by
  intro hfeas
  rcases isFeasibleIndex_iff.mp hfeas with ⟨_, _, hcond⟩ | ⟨hij, _, _⟩
  · have h := hcond ⟨j.val, by omega⟩ le_rfl (Fin.lt_def.mpr hji)
    change partialSum α j < u ⟨j.val, by omega⟩ at h
    omega
  · exact absurd hij (not_lt_of_gt hji)

/-- **Remarks 3.1 and 3.2 (boundary realizations)**: concrete instances in $W_{3,4}((1, 2), (2, 3))$
demonstrating that:
(a) $S_i(\alpha) = l_i$ can hold at the exchange index $i$ when a feasible $j < i$ exists (and
    similarly $S_i(\alpha) = u_i$ can hold when $j < i$ is feasible, adjusting down via
    $\alpha'_i = \alpha_i - 1$);
(b) $S_j(\alpha) = l_j$ (and $S_j(\alpha) = u_j$) can hold at the target index $j > i$ when $j$ is
    feasible, because $S_j(\alpha') = S_j(\alpha)$ leaves $S_j$ unchanged. -/
theorem partialSum_eq_lower_or_upper_feasible_examples :
    let l : Fin 2 → ℕ := ![1, 2]
    let u : Fin 2 → ℕ := ![2, 3]
    let α₁ : Fin 3 → ℕ := ![1, 1, 2]
    let β₁ : Fin 3 → ℕ := ![2, 0, 2]
    let α₂ : Fin 3 → ℕ := ![2, 0, 2]
    let β₂ : Fin 3 → ℕ := ![1, 1, 2]
    @IsPartialSumBounds 3 4 l u ∧
      (α₁ ∈ partialSumFinset 4 l u ∧ β₁ ∈ partialSumFinset 4 l u ∧
        partialSum α₁ 1 = l 1 ∧ IsFeasibleIndex 4 l u α₁ β₁ 1 0 ∧
        α₁ - Pi.single 1 1 + Pi.single 0 1 ∈ partialSumFinset 4 l u) ∧
      (α₂ ∈ partialSumFinset 4 l u ∧ β₂ ∈ partialSumFinset 4 l u ∧
        partialSum α₂ 1 = l 1 ∧ IsFeasibleIndex 4 l u α₂ β₂ 0 1 ∧
        α₂ - Pi.single 0 1 + Pi.single 1 1 ∈ partialSumFinset 4 l u) := by
  have hps : ∀ (y : Fin 3 → ℕ), partialSum y 0 = y 0 ∧ partialSum y 1 = y 0 + y 1 := fun y ↦ by
    refine ⟨partialSum_zero y, ?_⟩
    have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
    rw [h1, ← partialSum_castSucc_add_succ y 0]
    simp [partialSum_zero]
  have hmem : ∀ (y : Fin 3 → ℕ), y 0 + y 1 + y 2 = 4 →
      1 ≤ y 0 → y 0 ≤ 2 → 2 ≤ y 0 + y 1 → y 0 + y 1 ≤ 3 →
      y ∈ partialSumFinset 4 ![1, 2] ![2, 3] := by
    intro y hs h0l h0u h1l h1u
    rw [mem_partialSumFinset]
    refine ⟨by simpa [Fin.sum_univ_three] using hs, fun k ↦ ?_⟩
    fin_cases k
    · change 1 ≤ partialSum y 0 ∧ partialSum y 0 ≤ 2; rw [(hps y).1]; omega
    · change 2 ≤ partialSum y 1 ∧ partialSum y 1 ≤ 3; rw [(hps y).2]; omega
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
  · intro k; fin_cases k <;> simp
  · intro k; fin_cases k <;> simp
  · exact hmem _ (by simp) (by simp) (by simp) (by simp) (by simp)
  · exact hmem _ (by simp) (by simp) (by simp) (by simp) (by simp)
  · rw [(hps _).2]; simp
  · refine Or.inl ⟨by decide, by simp, fun k h0k hk1 ↦ ?_⟩
    fin_cases k
    · change partialSum ![1, 1, 2] 0 < 2; rw [(hps _).1]; simp
    · simp at hk1
  · exact mem_partialSumFinset_exchange_of_feasible_lt (β := ![2, 0, 2])
      (hmem _ (by simp) (by simp) (by simp) (by simp) (by simp))
      (by simp) (by decide) (Or.inl ⟨by decide, by simp, fun k h0k hk1 ↦ by
        fin_cases k
        · change partialSum ![1, 1, 2] 0 < 2; rw [(hps _).1]; simp
        · simp at hk1⟩)
  · exact hmem _ (by simp) (by simp) (by simp) (by simp) (by simp)
  · exact hmem _ (by simp) (by simp) (by simp) (by simp) (by simp)
  · rw [(hps _).2]; simp
  · refine Or.inr ⟨by decide, by simp, fun k h0k hk1 ↦ ?_⟩
    fin_cases k
    · change 1 < partialSum ![2, 0, 2] 0; rw [(hps _).1]; simp
    · simp at hk1
  · exact mem_partialSumFinset_exchange_of_feasible_gt (β := ![1, 1, 2])
      (hmem _ (by simp) (by simp) (by simp) (by simp) (by simp))
      (by simp) (by decide) (Or.inr ⟨by decide, by simp, fun k h0k hk1 ↦ by
        fin_cases k
        · change 1 < partialSum ![2, 0, 2] 0; rw [(hps _).1]; simp
        · simp at hk1⟩)

/-- **Erratum witness for Lemma 3.1, Case (c), step `(C1)`**: under all standing assumptions
($m = 4, n = 5$, valid bounds $l = (0, 0, 0), u = (2, 2, 5)$, $\alpha = (0, 2, 3, 0) \in
W_{4,5}(l, u)$, $\beta = (1, 1, 2, 1) \in W_{4,5}(l, u)$, and Case (c) index $i = 3$ in $1$-based
indexing (`2 : Fin 4`, $1 < 3 < 4$) with $\alpha_3 = 3 > 2 = \beta_3$), there is no feasible index
$j < 3$ ($j = 1$ is blocked by $S_2(\alpha) = 2 = u_2$, and $j = 2$ has $\alpha_2 = 2 \not< 1 =
\beta_2$), yet $S_1(\alpha) = 0 < 1 = S_1(\beta)$ (where $0$-indexed coordinate `0` corresponds to
$1$-indexed $k = 1$), refuting the paper's intermediate assertion that $S_k(\alpha) \ge S_k(\beta)$
for all $1 \le k < i$. The sharper range above `partialSum_ge_of_no_feasible_lt` (all $k < i$ at or
above the largest $t < i$ with $S_t(\alpha) = u_t$) still yields $S_{i-1}(\alpha) \ge
S_{i-1}(\beta)$ ($S_2(\alpha) = 2 \ge 2 = S_2(\beta)$) and leaves Lemma 3.1 and Theorem 3.2
intact. -/
theorem errata_case_c_step_C1_counterexample :
    let l : Fin 3 → ℕ := ![0, 0, 0]
    let u : Fin 3 → ℕ := ![2, 2, 5]
    let α : Fin 4 → ℕ := ![0, 2, 3, 0]
    let β : Fin 4 → ℕ := ![1, 1, 2, 1]
    @IsPartialSumBounds 4 5 l u ∧
      α ∈ partialSumFinset 5 l u ∧ β ∈ partialSumFinset 5 l u ∧
      β 2 < α 2 ∧
      (∀ j : Fin 4, j < 2 → ¬ IsFeasibleIndex 5 l u α β 2 j) ∧
      partialSum α 0 < partialSum β 0 := by
  have hps : ∀ (y : Fin 4 → ℕ),
      partialSum y 0 = y 0 ∧ partialSum y 1 = y 0 + y 1 ∧
      partialSum y 2 = y 0 + y 1 + y 2 := fun y ↦ by
    refine ⟨partialSum_zero y, ?_, ?_⟩
    · have h1 : (1 : Fin 4) = (0 : Fin 3).succ := rfl
      rw [h1, ← partialSum_castSucc_add_succ y 0]
      simp [partialSum_zero]
    · have h2 : (2 : Fin 4) = (1 : Fin 3).succ := rfl
      have h1' : (Fin.castSucc (1 : Fin 3)) = (0 : Fin 3).succ := rfl
      rw [h2, ← partialSum_castSucc_add_succ y 1, h1', ← partialSum_castSucc_add_succ y 0]
      simp [partialSum_zero]
  have hmem : ∀ (y : Fin 4 → ℕ), y 0 + y 1 + y 2 + y 3 = 5 →
      y 0 ≤ 2 → y 0 + y 1 ≤ 2 → y 0 + y 1 + y 2 ≤ 5 →
      y ∈ partialSumFinset 5 ![0, 0, 0] ![2, 2, 5] := by
    intro y hs h0u h1u h2u
    rw [mem_partialSumFinset]
    refine ⟨by simpa [Fin.sum_univ_four, add_assoc] using hs, fun k ↦ ?_⟩
    fin_cases k
    · change 0 ≤ partialSum y 0 ∧ partialSum y 0 ≤ 2; rw [(hps y).1]; omega
    · change 0 ≤ partialSum y 1 ∧ partialSum y 1 ≤ 2; rw [(hps y).2.1]; omega
    · change 0 ≤ partialSum y 2 ∧ partialSum y 2 ≤ 5; rw [(hps y).2.2]; omega
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, by decide, ?_, ?_⟩
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
  · intro k; fin_cases k <;> simp
  · intro k; fin_cases k <;> simp
  · exact hmem _ (by simp) (by simp) (by simp) (by simp)
  · exact hmem _ (by simp) (by simp) (by simp) (by simp)
  · intro j hj2 hfeas
    rcases isFeasibleIndex_iff.mp hfeas with ⟨_, hαj, hcond⟩ | ⟨h2j, _, _⟩
    · fin_cases j
      · have h := hcond 1 (by decide) (by decide)
        change partialSum ![0, 2, 3, 0] 1 < 2 at h
        rw [(hps _).2.1] at h; simp at h
      · revert hαj; decide
      · exact absurd hj2 (by decide)
      · exact absurd hj2 (by decide)
    · exact absurd h2j (not_lt_of_gt hj2)
  · rw [(hps _).1, (hps _).1]; decide

end Papers.arxiv_2311_02763
