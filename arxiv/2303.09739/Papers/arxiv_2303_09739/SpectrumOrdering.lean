module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Roberto C. Díaz and Ana I. Julio,
"New results about the Inverse Eigenvalue Problem of a Graph", arXiv:2303.09739,
https://arxiv.org/abs/2303.09739 (DOI: 10.1142/s0219498827502483).
Original work dedicated to the public domain under CC0 1.0 Universal
(https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
(see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2303_09739.CompleteMatrix

/-!
# Complete-Graph Prescribed Spectrum Realizations and Position Refinements

This module proves Theorem 3.1 of `arXiv:2303.09739` together with the
prescribed-index ordering refinements used in Section 2 and Section 3 to place a chosen eigenvalue
at index `0`, `(0, 1)`, `1`, or any positive index `1 ≤ p < n`.

## Main declarations

* `Papers.arxiv_2303_09739.diazJulioMatrix_apply_of_lt`: exact formula for off-diagonal entries
  $(j + 1) A_{i,j} = \mu_{n-j-1} - d_{n-j}$ ($i < j$) in terms of iterated weighted averages.
* `Papers.arxiv_2303_09739.exists_completeGraph_matrix_first_eq`: complete-graph realization
  placing any element $t$ at index `0` whenever the remaining multiset contains an element $\ne t$.
* `Papers.arxiv_2303_09739.exists_completeGraph_matrix_first_two_eq`: complete-graph realization
  placing $x > y$ at indices `(0, 1)` when the remaining multiset avoids $(y, x)$.
* `Papers.arxiv_2303_09739.exists_completeGraph_matrix_second_eq`: complete-graph realization
  placing a simple element $a$ at index `1` (`n ≥ 2`).
* `Papers.arxiv_2303_09739.exists_completeGraph_matrix_pos_eq`: complete-graph realization
  placing a simple element $a \in \Gamma$ at any index `1 ≤ p < n` when `3 ≤ Γ.toFinset.card`.
* `Papers.arxiv_2303_09739.exists_completeGraph_matrix_of_two_distinct`: full statement of
  Theorem 3.1 for any real multiset $\Lambda$ of size $n$ with at least $2$
  distinct elements.

## Source correspondence

* Theorem 3.1 (`\label{Rob1}`, `main.tex:451-549`): `exists_completeGraph_matrix_of_two_distinct`,
  `exists_completeGraph_matrix_first_eq`, `exists_completeGraph_matrix_first_two_eq`,
  `exists_completeGraph_matrix_second_eq`, `exists_completeGraph_matrix_pos_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_09739

open Matrix Polynomial SimpleGraph

/-! ### Running weighted-average formula and universal suffix completion -/

/-- Single weighted-average step $\frac{m - 1}{m} \mu + \frac{1}{m} x$. -/
noncomputable def stepAvg (m : ℕ) (μ x : ℝ) : ℝ :=
  (((m - 1 : ℕ) : ℝ) / (m : ℝ)) * μ + (1 / (m : ℝ)) * x

theorem stepAvg_def (m : ℕ) (μ x : ℝ) :
    stepAvg m μ x = (((m - 1 : ℕ) : ℝ) / (m : ℝ)) * μ + (1 / (m : ℝ)) * x :=
  rfl

/-- Iterated weighted average along a list starting from denominator `m` and seed `μ`. -/
noncomputable def foldAvg : ℕ → ℝ → List ℝ → ℝ
  | _, μ, [] => μ
  | m, μ, x :: xs => foldAvg (m - 1) (stepAvg m μ x) xs

theorem foldAvg_nil (m : ℕ) (μ : ℝ) : foldAvg m μ [] = μ := rfl

theorem foldAvg_cons (m : ℕ) (μ x : ℝ) (xs : List ℝ) :
    foldAvg m μ (x :: xs) = foldAvg (m - 1) (stepAvg m μ x) xs :=
  rfl

/-- Validity predicate ensuring every list entry differs from the running weighted average before
it, corresponding to nonvanishing off-diagonal entries of `diazJulioMatrix`. -/
def validFrom : ℕ → ℝ → List ℝ → Prop
  | _, _, [] => True
  | m, μ, x :: xs => x ≠ μ ∧ validFrom (m - 1) (stepAvg m μ x) xs

theorem validFrom_nil (m : ℕ) (μ : ℝ) : validFrom m μ [] ↔ True := Iff.rfl

theorem validFrom_cons (m : ℕ) (μ x : ℝ) (xs : List ℝ) :
    validFrom m μ (x :: xs) ↔ x ≠ μ ∧ validFrom (m - 1) (stepAvg m μ x) xs :=
  Iff.rfl

private lemma validFrom_append {m : ℕ} {μ : ℝ} (L₁ L₂ : List ℝ) :
    validFrom m μ (L₁ ++ L₂) ↔
      validFrom m μ L₁ ∧ validFrom (m - L₁.length) (foldAvg m μ L₁) L₂ := by
  induction L₁ generalizing m μ with
  | nil => simp [validFrom, foldAvg]
  | cons x xs ih =>
    simp only [List.cons_append, validFrom, List.length_cons, foldAvg]
    have hsub : m - (xs.length + 1) = m - 1 - xs.length := by omega
    rw [ih, hsub, and_assoc]

private lemma stepAvg_gt_left {m : ℕ} {μ x : ℝ} (hm : 2 ≤ m) (h : μ < x) :
    μ < stepAvg m μ x := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ m by omega)]
    norm_num
  dsimp [stepAvg]
  rw [hm1]
  have hdiff : ((m : ℝ) - 1) / (m : ℝ) * μ + 1 / (m : ℝ) * x - μ = (x - μ) / (m : ℝ) := by
    field_simp [hm_pos.ne']
    ring
  linarith [div_pos (sub_pos.mpr h) hm_pos]

private lemma stepAvg_lt_right {m : ℕ} {μ x : ℝ} (hm : 2 ≤ m) (h : μ < x) :
    stepAvg m μ x < x := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ m by omega)]
    norm_num
  dsimp [stepAvg]
  rw [hm1]
  have hdiff : x - (((m : ℝ) - 1) / (m : ℝ) * μ + 1 / (m : ℝ) * x) =
      ((m : ℝ) - 1) * (x - μ) / (m : ℝ) := by
    field_simp [hm_pos.ne']
    ring
  have hnum : 0 < ((m : ℝ) - 1) * (x - μ) := by
    rw [← hm1]
    exact mul_pos hm1_pos (sub_pos.mpr h)
  linarith [div_pos hnum hm_pos]

private lemma stepAvg_lt_left {m : ℕ} {μ x : ℝ} (hm : 2 ≤ m) (h : x < μ) :
    stepAvg m μ x < μ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ m by omega)]
    norm_num
  dsimp [stepAvg]
  rw [hm1]
  have hdiff : μ - (((m : ℝ) - 1) / (m : ℝ) * μ + 1 / (m : ℝ) * x) = (μ - x) / (m : ℝ) := by
    field_simp [hm_pos.ne']
    ring
  linarith [div_pos (sub_pos.mpr h) hm_pos]

private lemma stepAvg_gt_right {m : ℕ} {μ x : ℝ} (hm : 2 ≤ m) (h : x < μ) :
    x < stepAvg m μ x := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ m by omega)]
    norm_num
  dsimp [stepAvg]
  rw [hm1]
  have hdiff : ((m : ℝ) - 1) / (m : ℝ) * μ + 1 / (m : ℝ) * x - x =
      ((m : ℝ) - 1) * (μ - x) / (m : ℝ) := by
    field_simp [hm_pos.ne']
    ring
  have hnum : 0 < ((m : ℝ) - 1) * (μ - x) := by
    rw [← hm1]
    exact mul_pos hm1_pos (sub_pos.mpr h)
  linarith [div_pos hnum hm_pos]

private lemma validFrom_of_pairwise_ge {L : List ℝ} :
    ∀ {m : ℕ} {μ : ℝ},
      L.Pairwise (· ≥ ·) → L.length + 1 ≤ m → (∀ x ∈ L, x < μ) →
      validFrom m μ L ∧ (L ≠ [] → foldAvg m μ L < μ) := by
  induction L with
  | nil =>
    intro m μ _ _ _
    exact ⟨trivial, fun h ↦ (h rfl).elim⟩
  | cons x xs ih =>
    intro m μ hpw hlen hall
    rw [List.pairwise_cons] at hpw
    have hm2 : 2 ≤ m := by
      simp only [List.length_cons] at hlen
      omega
    have hx_lt : x < μ := hall x List.mem_cons_self
    have hstep_lt : stepAvg m μ x < μ := stepAvg_lt_left hm2 hx_lt
    have hx_lt_step : x < stepAvg m μ x := stepAvg_gt_right hm2 hx_lt
    have hall_xs : ∀ y ∈ xs, y < stepAvg m μ x := fun y hy ↦
      lt_of_le_of_lt (hpw.1 y hy) hx_lt_step
    have hlen_xs : xs.length + 1 ≤ m - 1 := by
      simp only [List.length_cons] at hlen
      omega
    rcases ih hpw.2 hlen_xs hall_xs with ⟨hval_xs, hfold_xs⟩
    refine ⟨⟨hx_lt.ne, hval_xs⟩, fun _ ↦ ?_⟩
    simp only [foldAvg]
    by_cases hxs : xs = []
    · subst hxs
      simpa [foldAvg] using hstep_lt
    · exact (hfold_xs hxs).trans hstep_lt

private lemma validFrom_of_pairwise_le {L : List ℝ} :
    ∀ {m : ℕ} {μ : ℝ},
      L.Pairwise (· ≤ ·) → L.length + 1 ≤ m → (∀ x ∈ L, μ < x) →
      validFrom m μ L ∧ (L ≠ [] → μ < foldAvg m μ L) := by
  induction L with
  | nil =>
    intro m μ _ _ _
    exact ⟨trivial, fun h ↦ (h rfl).elim⟩
  | cons x xs ih =>
    intro m μ hpw hlen hall
    rw [List.pairwise_cons] at hpw
    have hm2 : 2 ≤ m := by
      simp only [List.length_cons] at hlen
      omega
    have hx_gt : μ < x := hall x List.mem_cons_self
    have hstep_gt : μ < stepAvg m μ x := stepAvg_gt_left hm2 hx_gt
    have hstep_lt_x : stepAvg m μ x < x := stepAvg_lt_right hm2 hx_gt
    have hall_xs : ∀ y ∈ xs, stepAvg m μ x < y := fun y hy ↦
      lt_of_lt_of_le hstep_lt_x (hpw.1 y hy)
    have hlen_xs : xs.length + 1 ≤ m - 1 := by
      simp only [List.length_cons] at hlen
      omega
    rcases ih hpw.2 hlen_xs hall_xs with ⟨hval_xs, hfold_xs⟩
    refine ⟨⟨hx_gt.ne', hval_xs⟩, fun _ ↦ ?_⟩
    simp only [foldAvg]
    by_cases hxs : xs = []
    · subst hxs
      simpa [foldAvg] using hstep_gt
    · exact hstep_gt.trans (hfold_xs hxs)

/-- Universal suffix completion: any finite multiset `U` can be ordered into a valid suffix
starting from `(m, μ)` (`U.card + 1 ≤ m`) whenever `U = 0` or `U` contains at least one element
distinct from `μ`. -/
private lemma exists_validFrom_of_exists_ne {m : ℕ} {μ : ℝ} (U : Multiset ℝ)
    (hm : U.card + 1 ≤ m) (hne : U = 0 ∨ ∃ u ∈ U, u ≠ μ) :
    ∃ L : List ℝ, (L : Multiset ℝ) = U ∧ validFrom m μ L := by
  rcases hne with rfl | ⟨u₀, hu₀_mem, hu₀_ne⟩
  · exact ⟨[], rfl, trivial⟩
  rcases lt_or_gt_of_ne hu₀_ne with hlt | hgt
  · let U₁ := U.filter (fun x ↦ x < μ)
    let U₂ := U.filter (fun x ↦ ¬ x < μ)
    let L₁ := U₁.sort (· ≥ ·)
    let L₂ := U₂.sort (· ≤ ·)
    have hU_sum : U₁ + U₂ = U := Multiset.filter_add_not (fun x ↦ x < μ) U
    have hL_coe : ((L₁ ++ L₂ : List ℝ) : Multiset ℝ) = U := by
      rw [← Multiset.coe_add, Multiset.sort_eq, Multiset.sort_eq, hU_sum]
    have hlen_tot : L₁.length + L₂.length = U.card := by
      have hc := congrArg Multiset.card hL_coe
      simpa [List.length_append] using hc
    have hL₁_nonempty : L₁ ≠ [] := by
      intro hemp
      have hmem : u₀ ∈ (L₁ : Multiset ℝ) := by
        rw [Multiset.sort_eq]
        exact Multiset.mem_filter.mpr ⟨hu₀_mem, hlt⟩
      rw [hemp] at hmem
      exact Multiset.notMem_zero u₀ hmem
    have hpw₁ : L₁.Pairwise (· ≥ ·) := Multiset.pairwise_sort U₁ (· ≥ ·)
    have hpw₂ : L₂.Pairwise (· ≤ ·) := Multiset.pairwise_sort U₂ (· ≤ ·)
    have hall₁ : ∀ x ∈ L₁, x < μ := by
      intro x hx
      have hxm : x ∈ U₁ := by
        rw [← Multiset.sort_eq U₁ (· ≥ ·)]
        exact hx
      exact (Multiset.mem_filter.mp hxm).2
    rcases validFrom_of_pairwise_ge (m := m) (μ := μ) hpw₁ (by omega) hall₁ with
      ⟨hval₁, hfold₁⟩
    have hμ' : foldAvg m μ L₁ < μ := hfold₁ hL₁_nonempty
    have hall₂ : ∀ y ∈ L₂, foldAvg m μ L₁ < y := by
      intro y hy
      have hym : y ∈ U₂ := by
        rw [← Multiset.sort_eq U₂ (· ≤ ·)]
        exact hy
      have hge : μ ≤ y := not_lt.mp (Multiset.mem_filter.mp hym).2
      exact lt_of_lt_of_le hμ' hge
    rcases validFrom_of_pairwise_le (m := m - L₁.length) (μ := foldAvg m μ L₁)
      hpw₂ (by omega) hall₂ with ⟨hval₂, _⟩
    exact ⟨L₁ ++ L₂, hL_coe, (validFrom_append L₁ L₂).mpr ⟨hval₁, hval₂⟩⟩
  · let U₁ := U.filter (fun x ↦ μ < x)
    let U₂ := U.filter (fun x ↦ ¬ μ < x)
    let L₁ := U₁.sort (· ≤ ·)
    let L₂ := U₂.sort (· ≥ ·)
    have hU_sum : U₁ + U₂ = U := Multiset.filter_add_not (fun x ↦ μ < x) U
    have hL_coe : ((L₁ ++ L₂ : List ℝ) : Multiset ℝ) = U := by
      rw [← Multiset.coe_add, Multiset.sort_eq, Multiset.sort_eq, hU_sum]
    have hlen_tot : L₁.length + L₂.length = U.card := by
      have hc := congrArg Multiset.card hL_coe
      simpa [List.length_append] using hc
    have hL₁_nonempty : L₁ ≠ [] := by
      intro hemp
      have hmem : u₀ ∈ (L₁ : Multiset ℝ) := by
        rw [Multiset.sort_eq]
        exact Multiset.mem_filter.mpr ⟨hu₀_mem, hgt⟩
      rw [hemp] at hmem
      exact Multiset.notMem_zero u₀ hmem
    have hpw₁ : L₁.Pairwise (· ≤ ·) := Multiset.pairwise_sort U₁ (· ≤ ·)
    have hpw₂ : L₂.Pairwise (· ≥ ·) := Multiset.pairwise_sort U₂ (· ≥ ·)
    have hall₁ : ∀ x ∈ L₁, μ < x := by
      intro x hx
      have hxm : x ∈ U₁ := by
        rw [← Multiset.sort_eq U₁ (· ≤ ·)]
        exact hx
      exact (Multiset.mem_filter.mp hxm).2
    rcases validFrom_of_pairwise_le (m := m) (μ := μ) hpw₁ (by omega) hall₁ with
      ⟨hval₁, hfold₁⟩
    have hμ' : μ < foldAvg m μ L₁ := hfold₁ hL₁_nonempty
    have hall₂ : ∀ y ∈ L₂, y < foldAvg m μ L₁ := by
      intro y hy
      have hym : y ∈ U₂ := by
        rw [← Multiset.sort_eq U₂ (· ≥ ·)]
        exact hy
      have hle : y ≤ μ := not_lt.mp (Multiset.mem_filter.mp hym).2
      exact lt_of_le_of_lt hle hμ'
    rcases validFrom_of_pairwise_ge (m := m - L₁.length) (μ := foldAvg m μ L₁)
      hpw₂ (by omega) hall₂ with ⟨hval₂, _⟩
    exact ⟨L₁ ++ L₂, hL_coe, (validFrom_append L₁ L₂).mpr ⟨hval₁, hval₂⟩⟩

/-! ### Off-diagonal entry formula and complete-graph pattern criterion -/

private lemma foldAvg_take_div_eq_sum {n : ℕ} (d : Fin n → ℝ) (hn : 1 ≤ n) :
    ∀ s : ℕ, (hs : s < n) →
      foldAvg n (d ⟨0, hn⟩) ((List.ofFn (fun t : Fin s ↦ d ⟨t.1 + 1, by omega⟩))) /
          ((n - s : ℕ) : ℝ) =
        d ⟨0, hn⟩ / (n : ℝ) +
          ∑ t : Fin s,
            d ⟨t.1 + 1, by omega⟩ /
              (((n - (t.1 + 1) : ℕ) : ℝ) * ((n - (t.1 + 1) + 1 : ℕ) : ℝ)) := by
  intro s
  induction s with
  | zero =>
    intro _
    simp [foldAvg]
  | succ s ih =>
    intro hs
    have hs0 : s < n := by omega
    have hlist : List.ofFn (fun t : Fin (s + 1) ↦ d ⟨t.1 + 1, by omega⟩) =
        List.ofFn (fun t : Fin s ↦ d ⟨t.1 + 1, by omega⟩) ++ [d ⟨s + 1, hs⟩] := by
      rw [List.ofFn_succ', List.concat_eq_append]
      rfl
    have hfold_append : ∀ (m : ℕ) (μ : ℝ) (L : List ℝ) (x : ℝ),
        foldAvg m μ (L ++ [x]) = stepAvg (m - L.length) (foldAvg m μ L) x := by
      intro m μ L x
      induction L generalizing m μ with
      | nil => simp [foldAvg]
      | cons y ys ihl =>
        simp only [List.cons_append, foldAvg, List.length_cons]
        have hsub : m - (ys.length + 1) = m - 1 - ys.length := by omega
        rw [ihl, hsub]
    rw [hlist, hfold_append]
    simp only [List.length_ofFn]
    set μs := foldAvg n (d ⟨0, hn⟩) (List.ofFn (fun t : Fin s ↦ d ⟨t.1 + 1, by omega⟩))
    have hns_pos : (0 : ℝ) < ((n - s : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - s by omega)
    have hns1_pos : (0 : ℝ) < ((n - (s + 1) : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < n - (s + 1) by omega)
    have hsub1 : n - s - 1 = n - (s + 1) := by omega
    have hadd1 : n - (s + 1) + 1 = n - s := by omega
    have hstep_div : stepAvg (n - s) μs (d ⟨s + 1, hs⟩) / ((n - (s + 1) : ℕ) : ℝ) =
        μs / ((n - s : ℕ) : ℝ) +
          d ⟨s + 1, hs⟩ / (((n - (s + 1) : ℕ) : ℝ) * ((n - s : ℕ) : ℝ)) := by
      dsimp [stepAvg]
      rw [hsub1]
      field_simp [hns_pos.ne', hns1_pos.ne']
    rw [hstep_div, ih hs0, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, hadd1]
    ring

/-- Explicit off-diagonal entry formula for `diazJulioMatrix d` (`i < j`). -/
theorem diazJulioMatrix_apply_of_lt {n : ℕ} (d : Fin n → ℝ) {i j : Fin n} (hij : i < j) :
    diazJulioMatrix d i j =
      (foldAvg n (d ⟨0, by omega⟩)
          (List.ofFn (fun t : Fin (n - j.1 - 1) ↦ d ⟨t.1 + 1, by omega⟩)) -
        d ⟨n - j.1, by omega⟩) / ((j.1 + 1 : ℕ) : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hj_pos : 1 ≤ j.1 := by
    have : i.1 < j.1 := hij
    omega
  set s : ℕ := n - j.1 - 1
  have hs_lt : s < n := by omega
  have hns_eq : n - s = j.1 + 1 := by omega
  have hs1_eq : s + 1 = n - j.1 := by omega
  rw [diazJulioMatrix_eq_conj_transpose, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  have huniv : (Finset.univ : Finset (Fin n)) =
      ({⟨0, hn1⟩} ∪ Finset.univ.filter (fun k : Fin n ↦ 1 ≤ k.1 ∧ k.1 < s + 1)) ∪
        ({⟨s + 1, by omega⟩} ∪ Finset.univ.filter (fun k : Fin n ↦ s + 1 < k.1)) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      true_and, Fin.ext_iff]
    refine iff_of_true trivial ?_
    omega
  rw [huniv, Finset.sum_union, Finset.sum_union, Finset.sum_union]
  · have h0 : (∑ k ∈ ({⟨0, hn1⟩} : Finset (Fin n)),
        diazJulioR n i k * (d k * (diazJulioNormSq n k)⁻¹) * diazJulioR n j k) =
        d ⟨0, hn1⟩ / (n : ℝ) := by
      rw [Finset.sum_singleton]
      simp [diazJulioR_def, diazJulioEigvec_def, diazJulioNormSq_def, i.2, j.2, div_eq_mul_inv]
    have hmid : (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ 1 ≤ k.1 ∧ k.1 < s + 1),
        diazJulioR n i k * (d k * (diazJulioNormSq n k)⁻¹) * diazJulioR n j k) =
        ∑ t : Fin s,
          d ⟨t.1 + 1, by omega⟩ /
            (((n - (t.1 + 1) : ℕ) : ℝ) * ((n - (t.1 + 1) + 1 : ℕ) : ℝ)) := by
      let emb : Fin s ↪ Fin n := ⟨fun t ↦ ⟨t.1 + 1, by omega⟩, fun a b h ↦ by
        have hv := congrArg Fin.val h
        dsimp at hv
        exact Fin.ext (by omega)⟩
      have hfilter_eq : Finset.univ.filter (fun k : Fin n ↦ 1 ≤ k.1 ∧ k.1 < s + 1) =
          Finset.univ.map emb := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb, Fin.ext_iff]
        constructor
        · intro hk
          refine ⟨⟨k.1 - 1, by omega⟩, ?_⟩
          change (k.1 - 1) + 1 = k.1
          omega
        · rintro ⟨t, htk⟩
          change t.1 + 1 = k.1 at htk
          exact ⟨by omega, by omega⟩
      rw [hfilter_eq, Finset.sum_map]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hi_lt : i.1 < n - (t.1 + 1) := by
        have : i.1 < j.1 := hij
        omega
      have hj_lt : j.1 < n - (t.1 + 1) := by omega
      have hemb : emb t = ⟨t.1 + 1, by omega⟩ := rfl
      rw [hemb]
      simp [diazJulioR_def, diazJulioEigvec_def, diazJulioNormSq_def, hi_lt, hj_lt,
        div_eq_mul_inv]
    have hlast : (∑ k ∈ ({⟨s + 1, by omega⟩} : Finset (Fin n)),
        diazJulioR n i k * (d k * (diazJulioNormSq n k)⁻¹) * diazJulioR n j k) =
        -d ⟨n - j.1, by omega⟩ / ((j.1 + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_singleton]
      have hi_lt : i.1 < n - (s + 1) := by
        have : i.1 < j.1 := hij
        omega
      have hj_eq : j.1 = n - (s + 1) := by omega
      have hri : diazJulioR n i ⟨s + 1, by omega⟩ = 1 := by
        simp [diazJulioR_def, diazJulioEigvec_def, hi_lt]
      have hrj : diazJulioR n j ⟨s + 1, by omega⟩ = -(j.1 : ℝ) := by
        simp [diazJulioR_def, diazJulioEigvec_def, hj_eq, Nat.cast_sub (show s + 1 ≤ n by omega)]
      have hsq : diazJulioNormSq n ⟨s + 1, by omega⟩ =
          (j.1 : ℝ) * ((j.1 + 1 : ℕ) : ℝ) := by
        have hn_sub : n - (s + 1) = j.1 := by omega
        simp [diazJulioNormSq_def, hn_sub]
      have hj_ne : (j.1 : ℝ) ≠ 0 := by exact_mod_cast (show j.1 ≠ 0 by omega)
      have hj1_ne : ((j.1 + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show j.1 + 1 ≠ 0 by omega)
      have hd_eq : d ⟨s + 1, by omega⟩ = d ⟨n - j.1, by omega⟩ := by
        congr 1
        exact Fin.ext hs1_eq
      rw [hri, hrj, hsq, hd_eq]
      field_simp [hj_ne, hj1_ne]
    have htail : (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ s + 1 < k.1),
        diazJulioR n i k * (d k * (diazJulioNormSq n k)⁻¹) * diazJulioR n j k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_filter] at hk
      have hnot1 : ¬ j.1 < n - k.1 := by omega
      have hnot2 : j.1 ≠ n - k.1 := by omega
      have hrj : diazJulioR n j k = 0 := by
        simp [diazJulioR_def, diazJulioEigvec_def, hnot1, hnot2]
      simp [hrj]
    rw [h0, hmid, hlast, htail, add_zero]
    have hfold := foldAvg_take_div_eq_sum d hn1 s hs_lt
    rw [hns_eq] at hfold
    rw [← hfold]
    ring
  · rw [Finset.disjoint_singleton_left, Finset.mem_filter]
    rintro ⟨_, hk⟩
    exact lt_irrefl (s + 1) hk
  · rw [Finset.disjoint_singleton_left, Finset.mem_filter]
    rintro ⟨_, hk, _⟩
    exact Nat.not_succ_le_zero 0 hk
  · rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.ext_iff] at hk1 hk2
    change k.1 = 0 ∨ 1 ≤ k.1 ∧ k.1 < s + 1 at hk1
    change k.1 = s + 1 ∨ s + 1 < k.1 at hk2
    omega

/-- If `d` satisfies `validFrom` starting from `d 0`, then `diazJulioMatrix d` belongs to the
complete-graph symmetric pattern `⊤.symmPattern ℝ`. -/
theorem diazJulioMatrix_mem_symmPattern_of_validFrom {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℝ)
    (hval : validFrom n (d ⟨0, hn⟩) (List.ofFn (fun t : Fin (n - 1) ↦ d ⟨t.1 + 1, by omega⟩))) :
    diazJulioMatrix d ∈ (⊤ : SimpleGraph (Fin n)).symmPattern ℝ := by
  rw [SimpleGraph.mem_symmPattern_top_iff]
  refine ⟨isSymm_diazJulioMatrix d, fun i j hij ↦ ?_⟩
  wlog hlt : i < j generalizing i j
  · rw [(isSymm_diazJulioMatrix d).apply j i]
    exact this j i hij.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)
  rw [diazJulioMatrix_apply_of_lt d hlt]
  have hj1_pos : (0 : ℝ) < ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos j.1)
  refine div_ne_zero (sub_ne_zero.mpr ?_) hj1_pos.ne'
  set s : ℕ := n - j.1 - 1
  have hj_pos : 1 ≤ j.1 := by
    have : i.1 < j.1 := hlt
    omega
  have hs_lt_n1 : s < n - 1 := by omega
  let fullList : List ℝ := List.ofFn (fun t : Fin (n - 1) ↦ d ⟨t.1 + 1, by omega⟩)
  let L₁ : List ℝ := List.ofFn (fun t : Fin s ↦ d ⟨t.1 + 1, by omega⟩)
  let L₂ : List ℝ := d ⟨n - j.1, by omega⟩ ::
    List.ofFn (fun t : Fin (n - 1 - (s + 1)) ↦ d ⟨s + 2 + t.1, by omega⟩)
  have hsplit : fullList = L₁ ++ L₂ := by
    apply List.ext_getElem
    · simp [fullList, L₁, L₂]
      omega
    · intro k hk1 hk2
      simp only [fullList, List.getElem_ofFn]
      by_cases hks : k < s
      · rw [List.getElem_append_left (by simp [L₁, hks])]
        simp [L₁]
      · rw [List.getElem_append_right (by simp [L₁]; omega)]
        simp only [L₁, List.length_ofFn]
        by_cases hkeq : k = s
        · subst hkeq
          simp only [Nat.sub_self, L₂, List.getElem_cons_zero]
          congr 1
          exact Fin.ext (by dsimp; omega)
        · have hkpos : 0 < k - s := by omega
          rcases Nat.exists_eq_succ_of_ne_zero hkpos.ne' with ⟨r, hr⟩
          simp only [hr, L₂, List.getElem_cons_succ, List.getElem_ofFn]
          congr 1
          exact Fin.ext (by dsimp; omega)
  change validFrom n (d ⟨0, hn⟩) fullList at hval
  rw [hsplit, validFrom_append] at hval
  exact hval.2.1.symm

private lemma list_to_fin_diazJulio {n : ℕ} (hn : 1 ≤ n) (x₀ : ℝ) (L : List ℝ)
    (hlen : L.length = n - 1) (hval : validFrom n x₀ L) :
    ∃ d : Fin n → ℝ,
      d ⟨0, hn⟩ = x₀ ∧
      (List.ofFn d : Multiset ℝ) = x₀ ::ₘ (L : Multiset ℝ) ∧
      (∀ idx : Fin L.length, d ⟨idx.1 + 1, by omega⟩ = L[idx.1]) ∧
      diazJulioMatrix d ∈ (⊤ : SimpleGraph (Fin n)).symmPattern ℝ := by
  let full : List ℝ := x₀ :: L
  have hfull_len : full.length = n := by simp [full, hlen]; omega
  let d : Fin n → ℝ := fun i ↦ full[i.1]'(by rw [hfull_len]; exact i.2)
  have hd0 : d ⟨0, hn⟩ = x₀ := rfl
  have htail : List.ofFn (fun t : Fin (n - 1) ↦ d ⟨t.1 + 1, by omega⟩) = L := by
    apply List.ext_getElem
    · simp [hlen]
    · intro k hk1 hk2
      simp [d, full]
  have hofFn_full : List.ofFn d = full := by
    apply List.ext_getElem
    · simp [hfull_len]
    · intro k hk1 hk2
      simp [d]
  refine ⟨d, hd0, ?_, ?_, ?_⟩
  · rw [hofFn_full]
    rfl
  · intro idx
    simp [d, full]
  · apply diazJulioMatrix_mem_symmPattern_of_validFrom hn d
    rw [hd0, htail]
    exact hval

/-! ### Prescribed-position and general complete-graph existence theorems -/

/-- **First-Entry Prescribed Complete-Graph Construction**: for $n \ge 2$, any $t \in \mathbb{R}$,
and any multiset $U$ of cardinality $n - 1$ containing at least one element distinct from $t$,
there exists $d : \mathrm{Fin}\;n \to \mathbb{R}$ with $d_0 = t$, multiset $t ::_m U$, and
`diazJulioMatrix d ∈ (⊤ : SimpleGraph (Fin n)).symmPattern ℝ`. -/
theorem exists_completeGraph_matrix_first_eq {n : ℕ} (hn : 2 ≤ n) (t : ℝ) (U : Multiset ℝ)
    (hcard : U.card = n - 1) (hne : ∃ u ∈ U, u ≠ t) :
    ∃ d : Fin n → ℝ,
      d ⟨0, by omega⟩ = t ∧
      (List.ofFn d : Multiset ℝ) = t ::ₘ U ∧
      diazJulioMatrix d ∈ (⊤ : SimpleGraph (Fin n)).symmPattern ℝ := by
  rcases exists_validFrom_of_exists_ne (m := n) (μ := t) U (by omega) (Or.inr hne) with
    ⟨L, hL_coe, hval⟩
  have hlen : L.length = n - 1 := by
    have hc := congrArg Multiset.card hL_coe
    simpa [hcard] using hc
  rcases list_to_fin_diazJulio (by omega) t L hlen hval with ⟨d, hd0, hmult, _, hmem⟩
  rw [hL_coe] at hmult
  exact ⟨d, hd0, hmult, hmem⟩

/-- **First-Two-Entries Prescribed Complete-Graph Construction**: for $n \ge 2$, $y < x$, and any
multiset $U$ of cardinality $n - 2$ disjoint from the open interval $(y, x)$, there exists
$d : \mathrm{Fin}\;n \to \mathbb{R}$ with $d_0 = x$, $d_1 = y$, multiset $x ::_m y ::_m U$, and
`diazJulioMatrix d ∈ (⊤ : SimpleGraph (Fin n)).symmPattern ℝ`. -/
theorem exists_completeGraph_matrix_first_two_eq {n : ℕ} (hn : 2 ≤ n) {x y : ℝ} (hyx : y < x)
    (U : Multiset ℝ) (hcard : U.card = n - 2) (hgap : ∀ u ∈ U, u ∉ Set.Ioo y x) :
    ∃ d : Fin n → ℝ,
      d ⟨0, by omega⟩ = x ∧
      d ⟨1, by omega⟩ = y ∧
      (List.ofFn d : Multiset ℝ) = x ::ₘ y ::ₘ U ∧
      diazJulioMatrix d ∈ (⊤ : SimpleGraph (Fin n)).symmPattern ℝ := by
  let μ₁ := stepAvg n x y
  have hμ₁_gt : y < μ₁ := stepAvg_gt_right hn hyx
  have hμ₁_lt : μ₁ < x := stepAvg_lt_left hn hyx
  have hne_U : U = 0 ∨ ∃ u ∈ U, u ≠ μ₁ := by
    by_cases hU0 : U = 0
    · exact Or.inl hU0
    · rcases Multiset.exists_mem_of_ne_zero hU0 with ⟨u, hu⟩
      refine Or.inr ⟨u, hu, ?_⟩
      intro heq
      rw [heq] at hu
      exact hgap μ₁ hu ⟨hμ₁_gt, hμ₁_lt⟩
  rcases exists_validFrom_of_exists_ne (m := n - 1) (μ := μ₁) U (by omega) hne_U with
    ⟨L, hL_coe, hval_L⟩
  have hval_cons : validFrom n x (y :: L) := ⟨hyx.ne, hval_L⟩
  have hlen : (y :: L).length = n - 1 := by
    have hc := congrArg Multiset.card hL_coe
    simp only [Multiset.coe_card] at hc
    simp [hc, hcard]
    omega
  rcases list_to_fin_diazJulio (by omega) x (y :: L) hlen hval_cons with
    ⟨d, hd0, hmult, hidx, hmem⟩
  have hd1 : d ⟨1, by omega⟩ = y := by
    simpa using hidx ⟨0, by simp⟩
  rw [← Multiset.cons_coe, hL_coe] at hmult
  exact ⟨d, hd0, hd1, hmult, hmem⟩

/-- **Second-Entry Prescribed Complete-Graph Construction**: for $n \ge 2$, any $a \in \mathbb{R}$,
and any multiset $U$ of cardinality $n - 1$ with $a \notin U$, there exists
$d : \mathrm{Fin}\;n \to \mathbb{R}$ with $d_1 = a$, multiset $a ::_m U$, and
`diazJulioMatrix d ∈ (⊤ : SimpleGraph (Fin n)).symmPattern ℝ`. -/
theorem exists_completeGraph_matrix_second_eq {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (U : Multiset ℝ)
    (hcard : U.card = n - 1) (ha_not : a ∉ U) :
    ∃ d : Fin n → ℝ,
      d ⟨1, by omega⟩ = a ∧
      (List.ofFn d : Multiset ℝ) = a ::ₘ U ∧
      diazJulioMatrix d ∈ (⊤ : SimpleGraph (Fin n)).symmPattern ℝ := by
  have hU_ne : U ≠ 0 := by
    intro h0
    rw [h0, Multiset.card_zero] at hcard
    omega
  by_cases hn2 : n = 2
  · subst hn2
    rcases Multiset.card_eq_one.mp hcard with ⟨x, rfl⟩
    have hxa : a ≠ x := fun h ↦ ha_not (h ▸ Multiset.mem_singleton_self x)
    have hval : validFrom 2 x [a] := ⟨hxa, trivial⟩
    rcases list_to_fin_diazJulio (by omega) x [a] rfl hval with ⟨d, _, hmult, hidx, hmem⟩
    have hd1 : d ⟨1, by omega⟩ = a := by simpa using hidx ⟨0, by simp⟩
    have hswap : x ::ₘ ({a} : Multiset ℝ) = a ::ₘ ({x} : Multiset ℝ) := Multiset.cons_swap x a 0
    exact ⟨d, hd1, hmult.trans hswap, hmem⟩
  · have hn3 : 3 ≤ n := by omega
    have hfin_nonempty : U.toFinset.Nonempty := by
      rcases Multiset.exists_mem_of_ne_zero hU_ne with ⟨u, hu⟩
      exact ⟨u, Multiset.mem_toFinset.mpr hu⟩
    let xmin : ℝ := U.toFinset.min' hfin_nonempty
    let ymax : ℝ := U.toFinset.max' hfin_nonempty
    have hxmin_mem : xmin ∈ U := Multiset.mem_toFinset.mp (Finset.min'_mem _ _)
    have hymax_mem : ymax ∈ U := Multiset.mem_toFinset.mp (Finset.max'_mem _ _)
    by_cases hsame : xmin = ymax
    · have hall_eq : ∀ u ∈ U, u = xmin := by
        intro u hu
        have h1 : xmin ≤ u := Finset.min'_le _ u (Multiset.mem_toFinset.mpr hu)
        have h2 : u ≤ ymax := Finset.le_max' _ u (Multiset.mem_toFinset.mpr hu)
        linarith
      have hrem_nonempty : U.erase xmin ≠ 0 := by
        intro h0
        have hc := Multiset.card_erase_of_mem hxmin_mem
        rw [h0, Multiset.card_zero, hcard, Nat.pred_eq_sub_one] at hc
        omega
      rcases Multiset.exists_mem_of_ne_zero hrem_nonempty with ⟨u₁, hu₁⟩
      have hu₁_eq : u₁ = xmin := hall_eq u₁ (Multiset.mem_of_mem_erase hu₁)
      have hxa : a ≠ xmin := fun h ↦ ha_not (h ▸ hxmin_mem)
      let μ₁ := stepAvg n xmin a
      have hμ₁_ne_x : xmin ≠ μ₁ := by
        rcases lt_or_gt_of_ne hxa with hlt | hgt
        · exact (stepAvg_lt_left (by omega) hlt).ne'
        · exact (stepAvg_gt_left (by omega) hgt).ne
      rcases exists_validFrom_of_exists_ne (m := n - 1) (μ := μ₁) (U.erase xmin)
        (by rw [Multiset.card_erase_of_mem hxmin_mem, hcard, Nat.pred_eq_sub_one]; omega)
        (Or.inr ⟨u₁, hu₁, hu₁_eq ▸ hμ₁_ne_x⟩) with ⟨L, hL_coe, hval_L⟩
      have hval_cons : validFrom n xmin (a :: L) := ⟨hxa, hval_L⟩
      have hlen : (a :: L).length = n - 1 := by
        have hc := congrArg Multiset.card hL_coe
        rw [Multiset.coe_card, Multiset.card_erase_of_mem hxmin_mem, hcard,
          Nat.pred_eq_sub_one] at hc
        simp [hc]
        omega
      rcases list_to_fin_diazJulio (by omega) xmin (a :: L) hlen hval_cons with
        ⟨d, _, hmult, hidx, hmem⟩
      have hd1 : d ⟨1, by omega⟩ = a := by simpa using hidx ⟨0, by simp⟩
      have hmult_eq : xmin ::ₘ ((a :: L : List ℝ) : Multiset ℝ) = a ::ₘ U := by
        rw [← Multiset.cons_coe, hL_coe, Multiset.cons_swap, Multiset.cons_erase hxmin_mem]
      exact ⟨d, hd1, hmult.trans hmult_eq, hmem⟩
    · have hxy_lt : xmin < ymax :=
        lt_of_le_of_ne (Finset.min'_le _ ymax (Finset.max'_mem _ _)) hsame
      by_cases hay : a < ymax
      · have hxa : a ≠ xmin := fun h ↦ ha_not (h ▸ hxmin_mem)
        let μ₁ := stepAvg n xmin a
        have hμ₁_lt_y : μ₁ < ymax := by
          rcases lt_or_gt_of_ne hxa with hlt | hgt
          · exact (stepAvg_lt_left (by omega) hlt).trans hxy_lt
          · exact (stepAvg_lt_right (by omega) hgt).trans hay
        have hy_erase : ymax ∈ U.erase xmin :=
          (Multiset.mem_erase_of_ne hxy_lt.ne').mpr hymax_mem
        rcases exists_validFrom_of_exists_ne (m := n - 1) (μ := μ₁) (U.erase xmin)
          (by rw [Multiset.card_erase_of_mem hxmin_mem, hcard, Nat.pred_eq_sub_one]; omega)
          (Or.inr ⟨ymax, hy_erase, hμ₁_lt_y.ne'⟩) with ⟨L, hL_coe, hval_L⟩
        have hval_cons : validFrom n xmin (a :: L) := ⟨hxa, hval_L⟩
        have hlen : (a :: L).length = n - 1 := by
          have hc := congrArg Multiset.card hL_coe
          rw [Multiset.coe_card, Multiset.card_erase_of_mem hxmin_mem, hcard,
            Nat.pred_eq_sub_one] at hc
          simp [hc]
          omega
        rcases list_to_fin_diazJulio (by omega) xmin (a :: L) hlen hval_cons with
          ⟨d, _, hmult, hidx, hmem⟩
        have hd1 : d ⟨1, by omega⟩ = a := by simpa using hidx ⟨0, by simp⟩
        have hmult_eq : xmin ::ₘ ((a :: L : List ℝ) : Multiset ℝ) = a ::ₘ U := by
          rw [← Multiset.cons_coe, hL_coe, Multiset.cons_swap, Multiset.cons_erase hxmin_mem]
        exact ⟨d, hd1, hmult.trans hmult_eq, hmem⟩
      · have hya : ymax < a :=
          lt_of_le_of_ne (not_lt.mp hay) (fun h ↦ ha_not (h ▸ hymax_mem))
        let μ₁ := stepAvg n ymax a
        have hx_lt_μ₁ : xmin < μ₁ := hxy_lt.trans (stepAvg_gt_left (by omega) hya)
        have hx_erase : xmin ∈ U.erase ymax :=
          (Multiset.mem_erase_of_ne hxy_lt.ne).mpr hxmin_mem
        rcases exists_validFrom_of_exists_ne (m := n - 1) (μ := μ₁) (U.erase ymax)
          (by rw [Multiset.card_erase_of_mem hymax_mem, hcard, Nat.pred_eq_sub_one]; omega)
          (Or.inr ⟨xmin, hx_erase, hx_lt_μ₁.ne⟩) with ⟨L, hL_coe, hval_L⟩
        have hval_cons : validFrom n ymax (a :: L) := ⟨hya.ne', hval_L⟩
        have hlen : (a :: L).length = n - 1 := by
          have hc := congrArg Multiset.card hL_coe
          rw [Multiset.coe_card, Multiset.card_erase_of_mem hymax_mem, hcard,
            Nat.pred_eq_sub_one] at hc
          simp [hc]
          omega
        rcases list_to_fin_diazJulio (by omega) ymax (a :: L) hlen hval_cons with
          ⟨d, _, hmult, hidx, hmem⟩
        have hd1 : d ⟨1, by omega⟩ = a := by simpa using hidx ⟨0, by simp⟩
        have hmult_eq : ymax ::ₘ ((a :: L : List ℝ) : Multiset ℝ) = a ::ₘ U := by
          rw [← Multiset.cons_coe, hL_coe, Multiset.cons_swap, Multiset.cons_erase hymax_mem]
        exact ⟨d, hd1, hmult.trans hmult_eq, hmem⟩

private lemma foldAvg_strictMono_mu {T : List ℝ} :
    ∀ {m : ℕ} {μ₁ μ₂ : ℝ}, T.length + 1 ≤ m → μ₁ < μ₂ → foldAvg m μ₁ T < foldAvg m μ₂ T := by
  induction T with
  | nil =>
    intro _ _ _ _ h
    exact h
  | cons z zs ih =>
    intro m μ₁ μ₂ hlen hlt
    simp only [foldAvg]
    have hm2 : 2 ≤ m := by
      simp only [List.length_cons] at hlen
      omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
    have hstep : stepAvg m μ₁ z < stepAvg m μ₂ z := by
      dsimp [stepAvg]
      have hcoef : 0 < ((m - 1 : ℕ) : ℝ) / (m : ℝ) := div_pos hm1_pos hm_pos
      linarith [mul_lt_mul_of_pos_left hlt hcoef]
    exact ih (by simp only [List.length_cons] at hlen; omega) hstep

private lemma foldAvg_mem_Ioo_of_bounds {T : List ℝ} :
    ∀ {m : ℕ} {μ lo hi : ℝ},
      T.length + 1 ≤ m → lo < μ → μ < hi → (∀ z ∈ T, lo ≤ z ∧ z ≤ hi) →
      lo < foldAvg m μ T ∧ foldAvg m μ T < hi := by
  induction T with
  | nil =>
    intro _ _ _ _ _ h1 h2 _
    exact ⟨h1, h2⟩
  | cons z zs ih =>
    intro m μ lo hi hlen hlo hhi hall
    simp only [foldAvg]
    have hm2 : 2 ≤ m := by
      simp only [List.length_cons] at hlen
      omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
    have hm1_eq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ m by omega)]
      norm_num
    rcases hall z List.mem_cons_self with ⟨hz_lo, hz_hi⟩
    have hstep_lo : lo < stepAvg m μ z := by
      dsimp [stepAvg]
      have hdiff : ((m - 1 : ℕ) : ℝ) / (m : ℝ) * μ + 1 / (m : ℝ) * z - lo =
          (((m - 1 : ℕ) : ℝ) * (μ - lo) + (z - lo)) / (m : ℝ) := by
        rw [hm1_eq]
        field_simp [hm_pos.ne']
        ring
      have hnum : 0 < ((m - 1 : ℕ) : ℝ) * (μ - lo) + (z - lo) :=
        add_pos_of_pos_of_nonneg (mul_pos hm1_pos (sub_pos.mpr hlo)) (sub_nonneg.mpr hz_lo)
      linarith [div_pos hnum hm_pos]
    have hstep_hi : stepAvg m μ z < hi := by
      dsimp [stepAvg]
      have hdiff : hi - (((m - 1 : ℕ) : ℝ) / (m : ℝ) * μ + 1 / (m : ℝ) * z) =
          (((m - 1 : ℕ) : ℝ) * (hi - μ) + (hi - z)) / (m : ℝ) := by
        rw [hm1_eq]
        field_simp [hm_pos.ne']
        ring
      have hnum : 0 < ((m - 1 : ℕ) : ℝ) * (hi - μ) + (hi - z) :=
        add_pos_of_pos_of_nonneg (mul_pos hm1_pos (sub_pos.mpr hhi)) (sub_nonneg.mpr hz_hi)
      linarith [div_pos hnum hm_pos]
    exact ih (by simp only [List.length_cons] at hlen; omega) hstep_lo hstep_hi
      (fun y hy ↦ hall y (List.mem_cons_of_mem z hy))

private lemma exists_two_valid_prefixes {n : ℕ} (P₀ : Multiset ℝ) (hp2 : 2 ≤ P₀.card)
    (hp_lt : P₀.card < n) (hdist : 2 ≤ P₀.toFinset.card) :
    let hne : P₀.toFinset.Nonempty := Finset.card_pos.mp (by omega)
    let pmin := P₀.toFinset.min' hne
    let pmax := P₀.toFinset.max' hne
    ∃ (x₁ : ℝ) (L₁ : List ℝ) (x₂ : ℝ) (L₂ : List ℝ),
      x₁ ::ₘ (L₁ : Multiset ℝ) = P₀ ∧ L₁.length = P₀.card - 1 ∧ validFrom n x₁ L₁ ∧
      x₂ ::ₘ (L₂ : Multiset ℝ) = P₀ ∧ L₂.length = P₀.card - 1 ∧ validFrom n x₂ L₂ ∧
      foldAvg n x₁ L₁ ≠ foldAvg n x₂ L₂ ∧
      pmin < foldAvg n x₁ L₁ ∧ foldAvg n x₁ L₁ < pmax ∧
      pmin < foldAvg n x₂ L₂ ∧ foldAvg n x₂ L₂ < pmax := by
  intro hne pmin pmax
  have hpmin_mem : pmin ∈ P₀ := Multiset.mem_toFinset.mp (Finset.min'_mem _ _)
  have herase_nonempty : (P₀.toFinset.erase pmin).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hc := Finset.card_erase_of_mem (Finset.min'_mem P₀.toFinset hne)
    rw [hemp, Finset.card_empty] at hc
    omega
  let psec : ℝ := (P₀.toFinset.erase pmin).min' herase_nonempty
  have hpsec_erase : psec ∈ P₀.toFinset.erase pmin := Finset.min'_mem _ _
  have hpsec_mem : psec ∈ P₀ := Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hpsec_erase)
  have hpmin_lt_psec : pmin < psec :=
    lt_of_le_of_ne (Finset.min'_le _ psec (Finset.mem_of_mem_erase hpsec_erase))
      (Finset.ne_of_mem_erase hpsec_erase).symm
  have hpsec_le_pmax : psec ≤ pmax :=
    Finset.le_max' _ psec (Finset.mem_of_mem_erase hpsec_erase)
  have hpsec_in_erase : psec ∈ P₀.erase pmin :=
    (Multiset.mem_erase_of_ne hpmin_lt_psec.ne').mpr hpsec_mem
  let R := (P₀.erase pmin).erase psec
  have hP₀_decomp : pmin ::ₘ psec ::ₘ R = P₀ := by
    dsimp [R]
    rw [Multiset.cons_erase hpsec_in_erase, Multiset.cons_erase hpmin_mem]
  have hR_dichot : ∀ r ∈ R, r = pmin ∨ psec ≤ r := by
    intro r hr
    have hr_P₀ : r ∈ P₀ :=
      Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hr)
    by_cases heq : r = pmin
    · exact Or.inl heq
    · right
      exact Finset.min'_le _ r (Finset.mem_erase.mpr ⟨heq, Multiset.mem_toFinset.mpr hr_P₀⟩)
  let R_lo := R.filter (fun r ↦ r = pmin)
  let R_hi := R.filter (fun r ↦ ¬ r = pmin)
  let T_lo := R_lo.sort (· ≥ ·)
  let T_hi := R_hi.sort (· ≤ ·)
  let T := T_lo ++ T_hi
  have hT_coe : (T : Multiset ℝ) = R := by
    dsimp [T, T_lo, T_hi]
    rw [← Multiset.coe_add, Multiset.sort_eq, Multiset.sort_eq, Multiset.filter_add_not]
  have hT_len : T.length = P₀.card - 2 := by
    have hc := congrArg Multiset.card hT_coe
    have hpc := congrArg Multiset.card hP₀_decomp
    simp only [Multiset.card_cons, Multiset.coe_card] at hc hpc
    omega
  have hn3 : 3 ≤ n := by omega
  let μ10 := stepAvg n pmin psec
  let μ20 := stepAvg n psec pmin
  have hμ10_bounds : pmin < μ10 ∧ μ10 < psec :=
    ⟨stepAvg_gt_left (by omega) hpmin_lt_psec, stepAvg_lt_right (by omega) hpmin_lt_psec⟩
  have hμ20_bounds : pmin < μ20 ∧ μ20 < psec :=
    ⟨stepAvg_gt_right (by omega) hpmin_lt_psec, stepAvg_lt_left (by omega) hpmin_lt_psec⟩
  have hμ10_lt_μ20 : μ10 < μ20 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn2_pos : (0 : ℝ) < ((n : ℝ) - 2) := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith
    have hn1_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ n by omega)]
      norm_num
    dsimp [μ10, μ20, stepAvg]
    rw [hn1_eq]
    have hdiff : (((n : ℝ) - 1) / (n : ℝ) * psec + 1 / (n : ℝ) * pmin) -
        (((n : ℝ) - 1) / (n : ℝ) * pmin + 1 / (n : ℝ) * psec) =
        ((n : ℝ) - 2) * (psec - pmin) / (n : ℝ) := by
      field_simp [hn_pos.ne']
      ring
    linarith [div_pos (mul_pos hn2_pos (sub_pos.mpr hpmin_lt_psec)) hn_pos]
  have hvalid_T : ∀ μ₀ : ℝ, pmin < μ₀ → μ₀ < psec → validFrom (n - 1) μ₀ T := by
    intro μ₀ hgt hlt
    have hlen_lo : T_lo.length ≤ T.length := by simp [T]
    have hlen_tot : T_lo.length + T_hi.length = P₀.card - 2 := by
      simpa [T, List.length_append] using hT_len
    have hall_lo : ∀ r ∈ T_lo, r < μ₀ := by
      intro r hr
      have hrm : r ∈ R_lo := by
        rw [← Multiset.sort_eq R_lo (· ≥ ·)]
        exact hr
      have heq : r = pmin := (Multiset.mem_filter.mp hrm).2
      exact heq ▸ hgt
    rcases validFrom_of_pairwise_ge (m := n - 1) (μ := μ₀)
      (Multiset.pairwise_sort R_lo (· ≥ ·))
      (by change T_lo.length + 1 ≤ n - 1; omega) hall_lo with ⟨hval_lo, hfold_lo⟩
    have hmid_lt_psec : foldAvg (n - 1) μ₀ T_lo < psec := by
      by_cases hemp : T_lo = []
      · simpa [hemp, foldAvg] using hlt
      · exact (hfold_lo hemp).trans hlt
    have hall_hi : ∀ r ∈ T_hi, foldAvg (n - 1) μ₀ T_lo < r := by
      intro r hr
      have hrm : r ∈ R_hi := by
        rw [← Multiset.sort_eq R_hi (· ≤ ·)]
        exact hr
      rcases Multiset.mem_filter.mp hrm with ⟨hrR, hne_min⟩
      have hge_sec : psec ≤ r := (hR_dichot r hrR).resolve_left hne_min
      exact lt_of_lt_of_le hmid_lt_psec hge_sec
    rcases validFrom_of_pairwise_le (m := n - 1 - T_lo.length) (μ := foldAvg (n - 1) μ₀ T_lo)
      (Multiset.pairwise_sort R_hi (· ≤ ·))
      (by change T_hi.length + 1 ≤ n - 1 - T_lo.length; omega) hall_hi with ⟨hval_hi, _⟩
    exact (validFrom_append T_lo T_hi).mpr ⟨hval_lo, hval_hi⟩
  have hall_T_bounds : ∀ z ∈ T, pmin ≤ z ∧ z ≤ pmax := by
    intro z hz
    have hzR : z ∈ R := by
      rw [← hT_coe]
      exact hz
    have hzP : z ∈ P₀ := Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hzR)
    exact ⟨Finset.min'_le _ z (Multiset.mem_toFinset.mpr hzP),
      Finset.le_max' _ z (Multiset.mem_toFinset.mpr hzP)⟩
  let L₁ := psec :: T
  let L₂ := pmin :: T
  have hval₁ : validFrom n pmin L₁ :=
    ⟨hpmin_lt_psec.ne', hvalid_T μ10 hμ10_bounds.1 hμ10_bounds.2⟩
  have hval₂ : validFrom n psec L₂ :=
    ⟨hpmin_lt_psec.ne, hvalid_T μ20 hμ20_bounds.1 hμ20_bounds.2⟩
  have hfold_lt : foldAvg n pmin L₁ < foldAvg n psec L₂ := by
    simp only [L₁, L₂, foldAvg]
    exact foldAvg_strictMono_mu (by omega) hμ10_lt_μ20
  have hb₁ := foldAvg_mem_Ioo_of_bounds (T := T) (m := n - 1) (μ := μ10) (lo := pmin) (hi := pmax)
    (by omega) hμ10_bounds.1 (lt_of_lt_of_le hμ10_bounds.2 hpsec_le_pmax) hall_T_bounds
  have hb₂ := foldAvg_mem_Ioo_of_bounds (T := T) (m := n - 1) (μ := μ20) (lo := pmin) (hi := pmax)
    (by omega) hμ20_bounds.1 (lt_of_lt_of_le hμ20_bounds.2 hpsec_le_pmax) hall_T_bounds
  refine ⟨pmin, L₁, psec, L₂, ?_, ?_, hval₁, ?_, ?_, hval₂,
    hfold_lt.ne, hb₁.1, hb₁.2, hb₂.1, hb₂.2⟩
  · change pmin ::ₘ ↑(psec :: T) = P₀
    rw [← Multiset.cons_coe (a := psec), hT_coe, hP₀_decomp]
  · simp [L₁, hT_len]
    omega
  · change psec ::ₘ ↑(pmin :: T) = P₀
    rw [← Multiset.cons_coe (a := pmin), hT_coe, Multiset.cons_swap]
    exact hP₀_decomp
  · simp [L₂, hT_len]
    omega

private lemma finish_from_P0 {n : ℕ} (hn : 3 ≤ n) {Γ : Multiset ℝ} {a : ℝ} (p : Fin n)
    (hp2 : 2 ≤ p.1) (P₀ U : Multiset ℝ) (hdecomp : a ::ₘ (P₀ + U) = Γ)
    (hP₀_card : P₀.card = p.1) (hU_card : U.card = n - 1 - p.1) (hdist : 2 ≤ P₀.toFinset.card)
    (hcond :
      let hne : P₀.toFinset.Nonempty := Finset.card_pos.mp (by omega)
      (a ∉ Set.Ioo (P₀.toFinset.min' hne) (P₀.toFinset.max' hne)) ∨
        (∀ μ : ℝ, P₀.toFinset.min' hne < μ → μ < P₀.toFinset.max' hne → μ ≠ a →
          U = 0 ∨ ∃ u ∈ U, u ≠ stepAvg (n - p.1 + 1) μ a)) :
    ∃ d : Fin n → ℝ,
      d p = a ∧
      (List.ofFn d : Multiset ℝ) = Γ ∧
      diazJulioMatrix d ∈ (⊤ : SimpleGraph (Fin n)).symmPattern ℝ := by
  have hp_lt : P₀.card < n := by rw [hP₀_card]; exact p.2
  rcases exists_two_valid_prefixes (n := n) P₀ (by omega) hp_lt hdist with
    ⟨x₁, L₁, x₂, L₂, hP₁, hlen₁, hval₁, hP₂, hlen₂, hval₂, hfold_ne,
      hlo₁, hhi₁, hlo₂, hhi₂⟩
  let μ₁ := foldAvg n x₁ L₁
  let μ₂ := foldAvg n x₂ L₂
  have hbuild : ∀ (x₀ : ℝ) (L_pre : List ℝ),
      x₀ ::ₘ (L_pre : Multiset ℝ) = P₀ → L_pre.length = p.1 - 1 → validFrom n x₀ L_pre →
      foldAvg n x₀ L_pre ≠ a →
      (U = 0 ∨ ∃ u ∈ U, u ≠ stepAvg (n - p.1 + 1) (foldAvg n x₀ L_pre) a) →
      ∃ d : Fin n → ℝ,
        d p = a ∧ (List.ofFn d : Multiset ℝ) = Γ ∧
        diazJulioMatrix d ∈ (⊤ : SimpleGraph (Fin n)).symmPattern ℝ := by
    intro x₀ L_pre hP_eq hL_len hval_pre hne_a hU_ok
    let m_rem := n - p.1 + 1
    let μ_after := stepAvg m_rem (foldAvg n x₀ L_pre) a
    rcases exists_validFrom_of_exists_ne (m := m_rem - 1) (μ := μ_after) U
      (by omega) hU_ok with ⟨L_suf, hLsuf_coe, hval_suf⟩
    let L_tot := L_pre ++ (a :: L_suf)
    have hsub_m : n - L_pre.length = m_rem := by omega
    have hval_tot : validFrom n x₀ L_tot := by
      rw [validFrom_append, hsub_m]
      exact ⟨hval_pre, ⟨hne_a.symm, hval_suf⟩⟩
    have hLsuf_len : L_suf.length = n - 1 - p.1 := by
      have hc := congrArg Multiset.card hLsuf_coe
      simpa [hU_card] using hc
    have htot_len : L_tot.length = n - 1 := by
      simp [L_tot, hL_len, hLsuf_len]
      omega
    rcases list_to_fin_diazJulio (by omega) x₀ L_tot htot_len hval_tot with
      ⟨d, _, hmult, hidx, hmem⟩
    have hdp : d p = a := by
      have hp_eq : p = ⟨(p.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hp_eq, hidx ⟨p.1 - 1, by omega⟩]
      simp only [L_tot]
      rw [List.getElem_append_right (by omega)]
      simp [hL_len]
    have hmult_eq : x₀ ::ₘ (L_tot : Multiset ℝ) = Γ := by
      change x₀ ::ₘ ((L_pre ++ a :: L_suf : List ℝ) : Multiset ℝ) = Γ
      rw [← Multiset.coe_add, ← Multiset.cons_coe (a := a), hLsuf_coe]
      calc
        x₀ ::ₘ ((L_pre : Multiset ℝ) + a ::ₘ U)
            = a ::ₘ ((x₀ ::ₘ (L_pre : Multiset ℝ)) + U) := by
              rw [add_comm (L_pre : Multiset ℝ), Multiset.cons_add, Multiset.cons_swap,
                add_comm U, ← Multiset.cons_add]
        _ = a ::ₘ (P₀ + U) := by rw [hP_eq]
        _ = Γ := hdecomp
    exact ⟨d, hdp, hmult.trans hmult_eq, hmem⟩
  rcases hcond with h_out | h_in
  · have hμ₁_ne_a : μ₁ ≠ a := fun h ↦ h_out ⟨h ▸ hlo₁, h ▸ hhi₁⟩
    have hμ₂_ne_a : μ₂ ≠ a := fun h ↦ h_out ⟨h ▸ hlo₂, h ▸ hhi₂⟩
    have hstep_ne : stepAvg (n - p.1 + 1) μ₁ a ≠ stepAvg (n - p.1 + 1) μ₂ a := by
      intro heq
      have hm_pos : (0 : ℝ) < ((n - p.1 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < n - p.1 + 1 by omega)
      have hm1_ne : (((n - p.1 : ℕ) : ℝ) / ((n - p.1 + 1 : ℕ) : ℝ)) ≠ 0 :=
        div_ne_zero (by exact_mod_cast (show n - p.1 ≠ 0 by omega)) hm_pos.ne'
      dsimp [stepAvg] at heq
      have hmul : (((n - p.1 : ℕ) : ℝ) / ((n - p.1 + 1 : ℕ) : ℝ)) * (μ₁ - μ₂) = 0 := by
        calc
          (((n - p.1 : ℕ) : ℝ) / ((n - p.1 + 1 : ℕ) : ℝ)) * (μ₁ - μ₂) =
              (((n - p.1 : ℕ) : ℝ) / ((n - p.1 + 1 : ℕ) : ℝ) * μ₁ +
                1 / ((n - p.1 + 1 : ℕ) : ℝ) * a) -
              (((n - p.1 : ℕ) : ℝ) / ((n - p.1 + 1 : ℕ) : ℝ) * μ₂ +
                1 / ((n - p.1 + 1 : ℕ) : ℝ) * a) := by ring
          _ = 0 := sub_eq_zero.mpr heq
      exact hfold_ne (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hm1_ne))
    by_cases hU0 : U = 0
    · exact hbuild x₁ L₁ hP₁ (by omega) hval₁ hμ₁_ne_a (Or.inl hU0)
    · rcases Multiset.exists_mem_of_ne_zero hU0 with ⟨u₀, hu₀⟩
      by_cases hu1 : u₀ ≠ stepAvg (n - p.1 + 1) μ₁ a
      · exact hbuild x₁ L₁ hP₁ (by omega) hval₁ hμ₁_ne_a (Or.inr ⟨u₀, hu₀, hu1⟩)
      · push Not at hu1
        have hu2 : u₀ ≠ stepAvg (n - p.1 + 1) μ₂ a := hu1 ▸ hstep_ne
        exact hbuild x₂ L₂ hP₂ (by omega) hval₂ hμ₂_ne_a (Or.inr ⟨u₀, hu₀, hu2⟩)
  · by_cases h1 : μ₁ ≠ a
    · exact hbuild x₁ L₁ hP₁ (by omega) hval₁ h1 (h_in μ₁ hlo₁ hhi₁ h1)
    · push Not at h1
      have h2 : μ₂ ≠ a := h1 ▸ hfold_ne.symm
      exact hbuild x₂ L₂ hP₂ (by omega) hval₂ h2 (h_in μ₂ hlo₂ hhi₂ h2)

/-- **Prescribed-Position Complete-Graph Construction**: for any multiset $\Gamma$ of cardinality
$n \ge 3$ with at least $3$ distinct elements, any simple element $a \in \Gamma$
(`Γ.count a = 1`), and any position `p : Fin n` with `1 ≤ p.1`, there exists
$d : \mathrm{Fin}\;n \to \mathbb{R}$ with $d_p = a$, multiset $\Gamma$, and
`diazJulioMatrix d ∈ (⊤ : SimpleGraph (Fin n)).symmPattern ℝ`. -/
theorem exists_completeGraph_matrix_pos_eq {n : ℕ} (hn : 3 ≤ n) (Γ : Multiset ℝ)
    (hcard : Γ.card = n) (hdist : 3 ≤ Γ.toFinset.card) {a : ℝ} (ha_count : Γ.count a = 1)
    (p : Fin n) (hp : 1 ≤ p.1) :
    ∃ d : Fin n → ℝ,
      d p = a ∧
      (List.ofFn d : Multiset ℝ) = Γ ∧
      diazJulioMatrix d ∈ (⊤ : SimpleGraph (Fin n)).symmPattern ℝ := by
  have ha_mem : a ∈ Γ := Multiset.count_pos.mp (by omega)
  let Γ' := Γ.erase a
  have hΓ'_card : Γ'.card = n - 1 := by
    rw [Multiset.card_erase_of_mem ha_mem, hcard, Nat.pred_eq_sub_one]
  have ha_not_Γ' : a ∉ Γ' := by
    rw [← Multiset.count_eq_zero, Multiset.count_erase_self, ha_count]
  by_cases hp1 : p.1 = 1
  · rcases exists_completeGraph_matrix_second_eq (by omega) a Γ' hΓ'_card ha_not_Γ' with
      ⟨d, hd1, hmult, hmem⟩
    have hp_eq : p = ⟨1, by omega⟩ := Fin.ext hp1
    rw [hp_eq]
    rw [Multiset.cons_erase ha_mem] at hmult
    exact ⟨d, hd1, hmult, hmem⟩
  have hp2 : 2 ≤ p.1 := by omega
  have hΓ'_toFinset : Γ'.toFinset = Γ.toFinset.erase a := by
    ext x
    simp only [Multiset.mem_toFinset, Finset.mem_erase]
    constructor
    · intro hx
      exact ⟨fun h ↦ ha_not_Γ' (h ▸ hx), Multiset.mem_of_mem_erase hx⟩
    · rintro ⟨hne, hx⟩
      exact (Multiset.mem_erase_of_ne hne).mpr hx
  have hΓ'_dist : 2 ≤ Γ'.toFinset.card := by
    rw [hΓ'_toFinset, Finset.card_erase_of_mem (Multiset.mem_toFinset.mpr ha_mem)]
    omega
  have hΓ'_ne : Γ'.toFinset.Nonempty := Finset.card_pos.mp (by omega)
  let xmin := Γ'.toFinset.min' hΓ'_ne
  let ymax := Γ'.toFinset.max' hΓ'_ne
  have hxmin_mem : xmin ∈ Γ' := Multiset.mem_toFinset.mp (Finset.min'_mem _ _)
  have hymax_mem : ymax ∈ Γ' := Multiset.mem_toFinset.mp (Finset.max'_mem _ _)
  have hxy_lt : xmin < ymax := by
    refine lt_of_le_of_ne (Finset.min'_le _ ymax (Finset.max'_mem _ _)) ?_
    intro heq
    have hsub : Γ'.toFinset ⊆ {xmin} := by
      intro z hz
      rw [Finset.mem_singleton]
      exact le_antisymm (heq ▸ Finset.le_max' _ z hz) (Finset.min'_le _ z hz)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hc
    omega
  by_cases ha_out : a ≤ xmin ∨ ymax ≤ a
  · have hymax_er : ymax ∈ Γ'.erase xmin :=
      (Multiset.mem_erase_of_ne hxy_lt.ne').mpr hymax_mem
    let rest := ((Γ'.erase xmin).erase ymax).sort (· ≤ ·)
    have hrest_len : rest.length = n - 3 := by
      simp [rest, Multiset.card_erase_of_mem hymax_er, Multiset.card_erase_of_mem hxmin_mem,
        hΓ'_card, Nat.pred_eq_sub_one]
      omega
    let P₀ : Multiset ℝ := xmin ::ₘ ymax ::ₘ ((rest.take (p.1 - 2) : List ℝ) : Multiset ℝ)
    let U : Multiset ℝ := ((rest.drop (p.1 - 2) : List ℝ) : Multiset ℝ)
    have hPU : P₀ + U = Γ' := by
      change xmin ::ₘ ymax ::ₘ ((rest.take (p.1 - 2) : List ℝ) : Multiset ℝ) +
          ((rest.drop (p.1 - 2) : List ℝ) : Multiset ℝ) = Γ'
      rw [Multiset.cons_add, Multiset.cons_add, Multiset.coe_add, List.take_append_drop,
        Multiset.sort_eq, Multiset.cons_erase hymax_er, Multiset.cons_erase hxmin_mem]
    have hP₀_card : P₀.card = p.1 := by
      simp [P₀, List.length_take, hrest_len]
      omega
    have hU_card : U.card = n - 1 - p.1 := by
      simp [U, List.length_drop, hrest_len]
      omega
    have hP₀_dist : 2 ≤ P₀.toFinset.card := by
      have hsub : ({xmin, ymax} : Finset ℝ) ⊆ P₀.toFinset := by
        intro z hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [Multiset.mem_toFinset]
        rcases hz with rfl | rfl
        · exact Multiset.mem_cons_self xmin _
        · exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self ymax _)
      have hc := Finset.card_le_card hsub
      simpa [Finset.card_pair hxy_lt.ne] using hc
    refine finish_from_P0 hn p hp2 P₀ U (by rw [hPU, Multiset.cons_erase ha_mem])
      hP₀_card hU_card hP₀_dist (Or.inl ?_)
    intro ha_in
    let hneP : P₀.toFinset.Nonempty := Finset.card_pos.mp (by omega)
    have hpmin_ge : xmin ≤ P₀.toFinset.min' hneP := by
      refine Finset.le_min' _ _ _ fun z hz ↦ ?_
      have hzΓ' : z ∈ Γ' := by
        rw [← hPU]
        exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_toFinset.mp hz))
      exact Finset.min'_le _ z (Multiset.mem_toFinset.mpr hzΓ')
    have hpmax_le : P₀.toFinset.max' hneP ≤ ymax := by
      refine Finset.max'_le _ _ _ fun z hz ↦ ?_
      have hzΓ' : z ∈ Γ' := by
        rw [← hPU]
        exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_toFinset.mp hz))
      exact Finset.le_max' _ z (Multiset.mem_toFinset.mpr hzΓ')
    rcases ha_out with hle | hge
    · linarith [ha_in.1, hpmin_ge]
    · linarith [ha_in.2, hpmax_le]
  · push Not at ha_out
    rcases ha_out with ⟨hxmin_lt_a, ha_lt_ymax⟩
    let S := Γ'.sort (· ≤ ·)
    have hS_len : S.length = n - 1 := by simp [S, hΓ'_card]
    let P_lo : Multiset ℝ := (S.take p.1 : List ℝ)
    let U_lo : Multiset ℝ := (S.drop p.1 : List ℝ)
    have hPU_lo : P_lo + U_lo = Γ' := by
      change ((S.take p.1 : List ℝ) : Multiset ℝ) + ((S.drop p.1 : List ℝ) : Multiset ℝ) = Γ'
      rw [Multiset.coe_add, List.take_append_drop, Multiset.sort_eq]
    by_cases hPlo_dist : 2 ≤ P_lo.toFinset.card
    · refine finish_from_P0 hn p hp2 P_lo U_lo (by rw [hPU_lo, Multiset.cons_erase ha_mem])
        (by simp [P_lo, List.length_take, hS_len]; omega)
        (by simp [U_lo, List.length_drop, hS_len])
        hPlo_dist (Or.inr fun μ _ hμ_hi _ ↦ ?_)
      by_cases hU0 : U_lo = 0
      · exact Or.inl hU0
      have hp_lt_n1 : p.1 < n - 1 := by
        by_contra hge
        have hdrop : S.drop p.1 = [] := List.drop_eq_nil_of_le (by omega)
        exact hU0 (by simp [U_lo, hdrop])
      have hlast_eq : S[n - 2]'(by omega) = ymax := by
        have hpw : S.Pairwise (· ≤ ·) := Multiset.pairwise_sort Γ' (· ≤ ·)
        have hlast_mem : S[n - 2]'(by omega) ∈ Γ' := by
          rw [← Multiset.sort_eq Γ' (· ≤ ·)]
          exact List.getElem_mem _
        have hle : S[n - 2]'(by omega) ≤ ymax :=
          Finset.le_max' _ _ (Multiset.mem_toFinset.mpr hlast_mem)
        have hymax_S : ymax ∈ S := by
          rw [← Multiset.mem_coe, Multiset.sort_eq]
          exact hymax_mem
        rcases List.mem_iff_getElem.mp hymax_S with ⟨idx, hidx_lt, hidx_eq⟩
        by_cases hidx_end : idx = n - 2
        · subst hidx_end
          exact hidx_eq
        · have hlt_idx : idx < n - 2 := by omega
          have hget_le : S[idx] ≤ S[n - 2]'(by omega) :=
            List.pairwise_iff_getElem.mp hpw idx (n - 2) hidx_lt (by omega) hlt_idx
          rw [hidx_eq] at hget_le
          exact le_antisymm hle hget_le
      have hymax_in_Ulo : ymax ∈ U_lo := by
        rw [← hlast_eq]
        dsimp [U_lo]
        rw [Multiset.mem_coe, List.mem_iff_getElem]
        refine ⟨n - 2 - p.1, by simp [List.length_drop, hS_len]; omega, ?_⟩
        rw [List.getElem_drop]
        congr 1
        omega
      let hnePlo : P_lo.toFinset.Nonempty := Finset.card_pos.mp (by omega)
      have hpmax_le_ymax : P_lo.toFinset.max' hnePlo ≤ ymax := by
        refine Finset.max'_le _ _ _ fun z hz ↦ ?_
        have hzΓ' : z ∈ Γ' := by
          rw [← hPU_lo]
          exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_toFinset.mp hz))
        exact Finset.le_max' _ z (Multiset.mem_toFinset.mpr hzΓ')
      have hμ_lt_ymax : μ < ymax := lt_of_lt_of_le hμ_hi hpmax_le_ymax
      have hstep_lt_ymax : stepAvg (n - p.1 + 1) μ a < ymax := by
        have hm2 : 2 ≤ n - p.1 + 1 := by omega
        rcases lt_trichotomy μ a with h1 | rfl | h2
        · exact (stepAvg_lt_right hm2 h1).trans ha_lt_ymax
        · have hm_pos : (0 : ℝ) < ((n - p.1 + 1 : ℕ) : ℝ) := by
            exact_mod_cast (show 0 < n - p.1 + 1 by omega)
          have heq : stepAvg (n - p.1 + 1) μ μ = μ := by
            dsimp [stepAvg]
            push_cast
            field_simp [hm_pos.ne']
          rw [heq]
          exact hμ_lt_ymax
        · exact (stepAvg_lt_left hm2 h2).trans hμ_lt_ymax
      exact Or.inr ⟨ymax, hymax_in_Ulo, hstep_lt_ymax.ne'⟩
    · have hhead_eq : S[0]'(by omega) = xmin := by
        have hpw : S.Pairwise (· ≤ ·) := Multiset.pairwise_sort Γ' (· ≤ ·)
        have hhead_mem : S[0]'(by omega) ∈ Γ' := by
          rw [← Multiset.sort_eq Γ' (· ≤ ·)]
          exact List.getElem_mem _
        have hge : xmin ≤ S[0]'(by omega) :=
          Finset.min'_le _ _ (Multiset.mem_toFinset.mpr hhead_mem)
        have hxmin_S : xmin ∈ S := by
          rw [← Multiset.mem_coe, Multiset.sort_eq]
          exact hxmin_mem
        rcases List.mem_iff_getElem.mp hxmin_S with ⟨idx, hidx_lt, hidx_eq⟩
        by_cases hidx0 : idx = 0
        · subst hidx0
          exact hidx_eq
        · have hpos : 0 < idx := Nat.pos_of_ne_zero hidx0
          have hget_le : S[0]'(by omega) ≤ S[idx] :=
            List.pairwise_iff_getElem.mp hpw 0 idx (by omega) hidx_lt hpos
          rw [hidx_eq] at hget_le
          exact le_antisymm hget_le hge
      have hxmin_Plo : xmin ∈ P_lo := by
        rw [← hhead_eq]
        dsimp [P_lo]
        rw [Multiset.mem_coe, List.mem_iff_getElem]
        exact ⟨0, by simp [List.length_take, hS_len]; omega, by simp⟩
      have hall_Plo : ∀ z ∈ P_lo, z = xmin := by
        intro z hz
        by_contra hne
        have hsub : ({xmin, z} : Finset ℝ) ⊆ P_lo.toFinset := by
          intro w hw
          rw [Finset.mem_insert, Finset.mem_singleton] at hw
          rw [Multiset.mem_toFinset]
          rcases hw with rfl | rfl
          · exact hxmin_Plo
          · exact hz
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair (Ne.symm hne)] at hc
        omega
      have hPlo_eq : P_lo = Multiset.replicate p.1 xmin := by
        apply Multiset.eq_replicate.mpr
        refine ⟨?_, hall_Plo⟩
        simp [P_lo, List.length_take, hS_len]
        omega
      have hymax_Ulo : ymax ∈ U_lo := by
        have hmem_tot : ymax ∈ P_lo + U_lo := hPU_lo.symm ▸ hymax_mem
        rcases Multiset.mem_add.mp hmem_tot with h1 | h2
        · exact (hxy_lt.ne' (hall_Plo ymax h1)).elim
        · exact h2
      let P₀ : Multiset ℝ := ymax ::ₘ Multiset.replicate (p.1 - 1) xmin
      let U : Multiset ℝ := xmin ::ₘ U_lo.erase ymax
      have hPU : P₀ + U = Γ' := by
        calc
          P₀ + U =
              (xmin ::ₘ Multiset.replicate (p.1 - 1) xmin) + (ymax ::ₘ U_lo.erase ymax) := by
            change (ymax ::ₘ Multiset.replicate (p.1 - 1) xmin) + (xmin ::ₘ U_lo.erase ymax) = _
            have h1 : (ymax ::ₘ Multiset.replicate (p.1 - 1) xmin) + (xmin ::ₘ U_lo.erase ymax) =
                xmin ::ₘ ymax ::ₘ (U_lo.erase ymax + Multiset.replicate (p.1 - 1) xmin) := by
              rw [Multiset.cons_add, add_comm (Multiset.replicate (p.1 - 1) xmin),
                Multiset.cons_add, Multiset.cons_swap]
            have h2 : (xmin ::ₘ Multiset.replicate (p.1 - 1) xmin) + (ymax ::ₘ U_lo.erase ymax) =
                xmin ::ₘ ymax ::ₘ (U_lo.erase ymax + Multiset.replicate (p.1 - 1) xmin) := by
              rw [Multiset.cons_add, add_comm (Multiset.replicate (p.1 - 1) xmin),
                Multiset.cons_add]
            exact h1.trans h2.symm
          _ = Multiset.replicate p.1 xmin + U_lo := by
            have hrep : xmin ::ₘ Multiset.replicate (p.1 - 1) xmin =
                Multiset.replicate p.1 xmin := by
              rw [← Multiset.replicate_succ]
              congr 1
              omega
            rw [hrep, Multiset.cons_erase hymax_Ulo]
          _ = P_lo + U_lo := by rw [hPlo_eq]
          _ = Γ' := hPU_lo
      have hP₀_dist : 2 ≤ P₀.toFinset.card := by
        have hsub : ({xmin, ymax} : Finset ℝ) ⊆ P₀.toFinset := by
          intro w hw
          rw [Finset.mem_insert, Finset.mem_singleton] at hw
          rw [Multiset.mem_toFinset]
          rcases hw with rfl | rfl
          · exact Multiset.mem_cons_of_mem
              (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)
          · exact Multiset.mem_cons_self ymax _
        have hc := Finset.card_le_card hsub
        simpa [Finset.card_pair hxy_lt.ne] using hc
      refine finish_from_P0 hn p hp2 P₀ U (by rw [hPU, Multiset.cons_erase ha_mem])
        (by simp [P₀]; omega)
        (by
          have hpos_Ulo : 1 ≤ U_lo.card := Multiset.card_pos_iff_exists_mem.mpr ⟨ymax, hymax_Ulo⟩
          rw [Multiset.card_cons, Multiset.card_erase_of_mem hymax_Ulo, Nat.pred_eq_sub_one]
          have hUlo_c : U_lo.card = n - 1 - p.1 := by
            simp [U_lo, List.length_drop, hS_len]
          omega)
        hP₀_dist (Or.inr fun μ hμ_lo _ _ ↦ ?_)
      let hneP : P₀.toFinset.Nonempty := Finset.card_pos.mp (by omega)
      have hxmin_le_pmin : xmin ≤ P₀.toFinset.min' hneP := by
        refine Finset.le_min' _ _ _ fun z hz ↦ ?_
        have hzΓ' : z ∈ Γ' := by
          rw [← hPU]
          exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_toFinset.mp hz))
        exact Finset.min'_le _ z (Multiset.mem_toFinset.mpr hzΓ')
      have hxmin_lt_μ : xmin < μ := lt_of_le_of_lt hxmin_le_pmin hμ_lo
      have hxmin_lt_step : xmin < stepAvg (n - p.1 + 1) μ a := by
        have hm2 : 2 ≤ n - p.1 + 1 := by omega
        rcases lt_trichotomy μ a with h1 | rfl | h2
        · exact hxmin_lt_μ.trans (stepAvg_gt_left hm2 h1)
        · have hm_pos : (0 : ℝ) < ((n - p.1 + 1 : ℕ) : ℝ) := by
            exact_mod_cast (show 0 < n - p.1 + 1 by omega)
          have heq : stepAvg (n - p.1 + 1) μ μ = μ := by
            dsimp [stepAvg]
            push_cast
            field_simp [hm_pos.ne']
          rw [heq]
          exact hxmin_lt_μ
        · exact hxmin_lt_a.trans (stepAvg_gt_right hm2 h2)
      exact Or.inr ⟨xmin, Multiset.mem_cons_self xmin _, hxmin_lt_step.ne⟩

/-- **Complete-Graph Prescribed-Spectrum Matrix Construction**: for any multiset $\Lambda$ of $n$
real numbers containing at least $2$ distinct elements, there exist an enumeration
$\lambda : \mathrm{Fin}\;n \to \mathbb{R}$ of $\Lambda$ and a symmetric matrix
$A \in \mathcal{S}(K_n)$ (`diazJulioMatrix λ`) satisfying:
1. $\sigma(A) = \Lambda$;
2. $A \in \mathcal{S}(K_n)$;
3. $A \in \mathcal{CS}_{\lambda_0}$ and $A \mathbf{x}_k = \lambda_k \mathbf{x}_k$ for all
   $1 \le k < n$;
4. $A_{n-1, n-1} = \frac{1}{n}(\lambda_0 - \lambda_1) + \lambda_1$. -/
theorem exists_completeGraph_matrix_of_two_distinct {n : ℕ} (Λ : Multiset ℝ)
    (hcard : Λ.card = n) (hdist : 2 ≤ Λ.toFinset.card) :
    ∃ (hn : 2 ≤ n) (lam : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
      (List.ofFn lam : Multiset ℝ) = Λ ∧
      symmSpectrum A = Λ ∧
      A ∈ (⊤ : SimpleGraph (Fin n)).symmPattern ℝ ∧
      HasConstRowSum A (lam ⟨0, by omega⟩) ∧
      (∀ k : Fin n, 1 ≤ k.1 → A *ᵥ diazJulioEigvec n k = lam k • diazJulioEigvec n k) ∧
      A ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ =
        (1 / (n : ℝ)) * (lam ⟨0, by omega⟩ - lam ⟨1, by omega⟩) + lam ⟨1, by omega⟩ := by
  have hn2 : 2 ≤ n := by
    have hle := Multiset.toFinset_card_le Λ
    omega
  have hne : Λ.toFinset.Nonempty := Finset.card_pos.mp (by omega)
  let t := Λ.toFinset.min' hne
  let u := Λ.toFinset.max' hne
  have ht_mem : t ∈ Λ := Multiset.mem_toFinset.mp (Finset.min'_mem _ _)
  have hu_mem : u ∈ Λ := Multiset.mem_toFinset.mp (Finset.max'_mem _ _)
  have htu_ne : u ≠ t := by
    intro heq
    have hsub : Λ.toFinset ⊆ {t} := by
      intro z hz
      rw [Finset.mem_singleton]
      exact le_antisymm (heq ▸ Finset.le_max' _ z hz) (Finset.min'_le _ z hz)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hc
    omega
  have hu_erase : u ∈ Λ.erase t := (Multiset.mem_erase_of_ne htu_ne).mpr hu_mem
  rcases exists_completeGraph_matrix_first_eq hn2 t (Λ.erase t)
    (by rw [Multiset.card_erase_of_mem ht_mem, hcard, Nat.pred_eq_sub_one])
    ⟨u, hu_erase, htu_ne⟩ with ⟨lam, _, hmult, hmem⟩
  rw [Multiset.cons_erase ht_mem] at hmult
  refine ⟨hn2, lam, diazJulioMatrix lam, hmult, ?_, hmem,
    hasConstRowSum_diazJulioMatrix (by omega) lam,
    fun k _ ↦ diazJulioMatrix_mulVec_eigvec lam k,
    diazJulioMatrix_last_diag hn2 lam⟩
  rw [symmSpectrum_diazJulioMatrix, hmult]

end Papers.arxiv_2303_09739

end
