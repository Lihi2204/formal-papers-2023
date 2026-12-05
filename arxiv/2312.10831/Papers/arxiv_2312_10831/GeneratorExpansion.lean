module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Braverman and Han L. Gan,
   "Steady-state Dirichlet approximation of the Wright-Fisher model using the prelimit generator
   comparison approach of Stein's method", arXiv:2312.10831 (v1), https://arxiv.org/abs/2312.10831.
   Original paper copyright (c) 2023 Anton Braverman and Han L. Gan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2312_10831.DirichletStein
public import Papers.arxiv_2312_10831.GeneratorProdBounds
public import Papers.arxiv_2312_10831.GeneratorRemainder
public import Papers.arxiv_2312_10831.GeneratorTaylor
public import Papers.arxiv_2312_10831.SteinFactors

/-!
# Generator Comparison Expansion on the Trimmed Simplex

Assembles the generator-expansion ingredients (`\label{lem:agxingredients}`) and proves the main
interpolated generator comparison estimate (`\label{lem:agx}`) comparing
$A(\mathcal{G}_{\bm{U}}(A f_h))(\bm{x})$ with $\delta\,\mathcal{G}_{\bm{Z}}(A f_h)(\bm{x})$ on the
trimmed closed simplex $\bar{\nabla}^K_N$ (`arXiv:2312.10831v1`,
`Prelimit_WF.tex`).

## Main declarations

- `dirichletMutProb_pos`: positivity of the Dirichlet-scaled mutation probabilities
  $p_m = \beta_m / (2 N)$ for $\bm{\beta} > 0$ and $N > 0$.
- `closedTrimmedSimplex_eq_empty_of_lt`: emptiness of $\bar{\nabla}^K_N$ when $N < 100 K^2$.
- `lemma_agxingredients`: combined four-part error bound (`\label{lem:agxingredients}`,
  `\label{eq:v1}`--`\label{eq:v4}`) for the four terms of `\label{eq:AGX}` on $\bar{\nabla}^K_N$.
- `exists_abs_interpOp_wfGenerator_sub_dirichletGenerator_le`: the generator comparison bound
  (`\label{lem:agx}`), holding for all $K \ge 1$ and all $N > 0$ with
  $\sum_{m=1}^K \beta_m / (2 N) \le 1$.

## Source correspondence

- `Prelimit_WF.tex` (`arXiv:2312.10831v1`):
  Section 2.2 (`\label{lem:agx}`, L618--628); Appendix B (`\label{lem:agxingredients}`,
  L1156--1174; proof of `\label{lem:agx}`, L1186--1221).

## Formalization notes

- In Lemma B.2 (L1161), the printed left-hand side of the second display writes
  $A(a_{ij}\partial_i A f_h)(\bm{x})$, omitting $\partial_j$; `lemma_agxingredients` uses the
  intended $A(a_{ij}\partial_i\partial_j A f_h)(\bm{x})$ from `\label{eq:AGX}` (L1140) and its
  proof (L1282), while `agxingredients_literal_eq2_errata_counterexample` in
  `GeneratorProdBounds.lean` refutes the literal printed statement.
-/

public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2312_10831

/-- Under Dirichlet mutation scaling $p_m = \beta_m / (2 N)$ with $\bm{\beta} > 0$ and $N > 0$,
every mutation probability is strictly positive. -/
theorem dirichletMutProb_pos {K N : ℕ} {β : Fin K → ℝ} (hβ : ∀ m, 0 < β m) (hN : 0 < N)
    (m : Fin K) : 0 < dirichletMutProb β N m := by
  rw [dirichletMutProb_apply]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have := hβ m
  positivity

/-- When $0 < N < 100 K^2$, we have $10 K / \sqrt{N} > 1$, so the trimmed grid $\nabla^K_N$ and its
convex hull $\bar{\nabla}^K_N$ are empty. -/
theorem closedTrimmedSimplex_eq_empty_of_lt {K N : ℕ} (hN : 0 < N) (hlt : N < 100 * K ^ 2) :
    closedTrimmedSimplex K N = ∅ := by
  have hgrid : wfTrimmedGrid K N = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro u hu
    obtain ⟨hu_simp, hu_sum⟩ := mem_wfTrimmedGrid_iff.mp hu
    have hsum_nn : 0 ≤ ∑ i : Fin (K - 1), u i :=
      Finset.sum_nonneg fun i _ ↦
        (mem_closedSimplex_iff.mp (mem_wfSimplexGrid_iff.mp hu_simp).1).1 i
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    have hlt_real : (N : ℝ) < (10 * (K : ℝ)) ^ 2 := by
      have h1 : (N : ℝ) < (100 * K ^ 2 : ℕ) := by exact_mod_cast hlt
      push_cast at h1; linarith
    have hsqrt_lt : Real.sqrt (N : ℝ) < 10 * (K : ℝ) := by
      have hsq : Real.sqrt (N : ℝ) ^ 2 < (10 * (K : ℝ)) ^ 2 := by
        rwa [Real.sq_sqrt hNpos.le]
      nlinarith [Real.sqrt_nonneg (N : ℝ), Nat.cast_nonneg (α := ℝ) K]
    have hgt1 : 1 < 10 * (K : ℝ) / Real.sqrt (N : ℝ) := (one_lt_div hsqrt_pos).mpr hsqrt_lt
    linarith
  rw [closedTrimmedSimplex_def, hgrid, convexHull_empty]

/-- **Lemma~\ref{lem:agxingredients}** (`\label{eq:v1}`--`\label{eq:v4}`, L1156--1174):
simultaneous bounds on the four error terms appearing in the spline-interpolated third-order
generator expansion `\label{eq:AGX}` on $\bar{\nabla}^K_N$ for $K \ge 2$ (using the intended
second-order mixed derivative $\partial_i \partial_j A f_h$ on the left-hand side of the second
display; see `agxingredients_literal_eq2_errata_counterexample` for the printed typo at L1161). -/
theorem lemma_agxingredients {K : ℕ} (hK : 2 ≤ K) :
    ∃ C > 0, ∀ {N : ℕ} (hN : 0 < N) {p : Fin K → ℝ} (hp_pos : ∀ m, 0 < p m)
      (hp_sum : mutTotal p ≤ 1) (h : (Fin (K - 1) → ℝ) → ℝ) {x : Fin (K - 1) → ℝ},
      x ∈ closedTrimmedSimplex K N →
      let δ : ℝ := 1 / (N : ℝ)
      let f := steinSol (by omega) hN hp_pos hp_sum h
      (∀ i : Fin (K - 1),
        |interpOp δ (fun u ↦ wfDriftPoly p i u * partDeriv i (interpOp δ f) u) x -
            wfDriftPoly p i x * partDeriv i (interpOp δ f) x| ≤
          C * mutTotal p * (wfDiffSeminorm K N 2 f + δ⁻¹ * wfDiffSeminorm K N 4 f)) ∧
      (∀ i j : Fin (K - 1),
        |interpOp δ (fun u ↦ wfDiffPoly N p i j u * partDeriv i (partDeriv j (interpOp δ f)) u) x -
            wfDiffPoly N p i j x * partDeriv i (partDeriv j (interpOp δ f)) x| ≤
          C * (mutTotal p ^ 2 + δ) *
            (δ⁻¹ * wfDiffSeminorm K N 3 f + δ⁻¹ ^ 2 * wfDiffSeminorm K N 4 f)) ∧
      (∀ i j k : Fin (K - 1),
        |interpOp δ
          (fun u ↦ wfStepThird (by omega) N (fun m ↦ (hp_pos m).le) hp_sum i j k u *
            partDeriv i (partDeriv j (partDeriv k (interpOp δ f))) u) x| ≤
          C * (δ + mutTotal p) ^ 2 * δ⁻¹ ^ 3 * wfDiffSeminorm K N 3 f) ∧
      |interpOp δ (wfTaylorRem (by omega) N (fun m ↦ (hp_pos m).le) hp_sum (interpOp δ f)) x| ≤
        C * (2 * Real.sqrt δ + mutTotal p) ^ 4 * δ⁻¹ ^ 4 * wfDiffSeminorm K N 4 f +
        C * wfDiffSeminorm K N 1 f *
          ((N : ℝ) ^ (4 * K + 1) / (mutTotal p - p ⟨K - 1, by omega⟩) ^ (4 * K)) *
          (1 - 10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) / (N : ℝ) * (1 - mutTotal p)) ^ N := by
  obtain ⟨C1, hC1, h1⟩ := exists_abs_interpOp_wfDriftPoly_partDeriv_sub_le K
  obtain ⟨C2, hC2, h2⟩ := exists_abs_interpOp_wfDiffPoly_partDeriv_sub_le K
  obtain ⟨C3, hC3, h3⟩ := exists_abs_interpOp_wfStepThird_partDeriv_le K
  obtain ⟨C4, hC4, h4⟩ := exists_abs_interpOp_wfTaylorRem_le hK
  let C : ℝ := max (max C1 C2) (max C3 C4)
  have hC1_le : C1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC2_le : C2 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC3_le : C3 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC4_le : C4 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, lt_of_lt_of_le hC1 hC1_le, fun {N} hN {p} hp_pos hp_sum h {x} hx ↦ ?_⟩
  intro δ f
  have hK1 : 1 ≤ K := by omega
  have hp_nn : ∀ m, 0 ≤ p m := fun m ↦ (hp_pos m).le
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hδ : 0 < δ := one_div_pos.mpr hNpos
  have hS_nn : 0 ≤ mutTotal p := mutTotal_nonneg hp_nn
  have hB1 := wfDiffSeminorm_nonneg K N 1 f
  have hB2 := wfDiffSeminorm_nonneg K N 2 f
  have hB3 := wfDiffSeminorm_nonneg K N 3 f
  have hB4 := wfDiffSeminorm_nonneg K N 4 f
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun i j k ↦ ?_, ?_⟩
  · refine (h1 hN hK1 hp_nn hp_sum f i hx).trans ?_
    have hfac : 0 ≤ mutTotal p * (wfDiffSeminorm K N 2 f + δ⁻¹ * wfDiffSeminorm K N 4 f) := by
      positivity
    nlinarith [mul_le_mul_of_nonneg_right hC1_le hfac]
  · refine (h2 hN hK1 hp_nn hp_sum f i j hx).trans ?_
    have hfac : 0 ≤ (mutTotal p ^ 2 + δ) *
        (δ⁻¹ * wfDiffSeminorm K N 3 f + δ⁻¹ ^ 2 * wfDiffSeminorm K N 4 f) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hC2_le hfac]
  · refine (h3 hN hK1 hp_nn hp_sum f i j k hx).trans ?_
    have hfac : 0 ≤ (δ + mutTotal p) ^ 2 * δ⁻¹ ^ 3 * wfDiffSeminorm K N 3 f := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hC3_le hfac]
  · refine (h4 hN hp_pos hp_sum h hx).trans ?_
    have hfac1 : 0 ≤ (2 * Real.sqrt δ + mutTotal p) ^ 4 * δ⁻¹ ^ 4 * wfDiffSeminorm K N 4 f := by
      positivity
    have hdiff_pos : 0 < mutTotal p - p ⟨K - 1, by omega⟩ := by
      have h0_ne : (⟨0, by omega⟩ : Fin K) ≠ ⟨K - 1, by omega⟩ := by
        intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      have hle : p ⟨0, by omega⟩ + p ⟨K - 1, by omega⟩ ≤ mutTotal p := by
        rw [mutTotal_def, ← Finset.sum_pair h0_ne]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun m _ _ ↦ hp_nn m
      linarith [hp_pos ⟨0, by omega⟩]
    have hNge : 100 * K ^ 2 ≤ N := by
      by_contra hlt; push Not at hlt
      rw [closedTrimmedSimplex_eq_empty_of_lt hN hlt] at hx
      exact Set.notMem_empty x hx
    have h10K_le_sqrt : 10 * (K : ℝ) ≤ Real.sqrt (N : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      have h1 : (100 * K ^ 2 : ℕ) ≤ (N : ℝ) := by exact_mod_cast hNge
      push_cast at h1; linarith
    have hsqrt_ge1 : 1 ≤ Real.sqrt (N : ℝ) := by
      have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    have hfrac_le1 : 10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hNpos]
      have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
      nlinarith [Real.sqrt_nonneg (N : ℝ), Nat.cast_nonneg (α := ℝ) K]
    have hbase_nn : 0 ≤ 1 - 10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) / (N : ℝ) *
        (1 - mutTotal p) := by
      have h1m_le1 : 1 - mutTotal p ≤ 1 := by linarith
      have hfrac_nn : 0 ≤ 10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) / (N : ℝ) := by
        have hsub : 0 ≤ Real.sqrt (N : ℝ) - 1 := by linarith
        positivity
      nlinarith
    have hfac2 : 0 ≤ wfDiffSeminorm K N 1 f *
        ((N : ℝ) ^ (4 * K + 1) / (mutTotal p - p ⟨K - 1, by omega⟩) ^ (4 * K)) *
        (1 - 10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) / (N : ℝ) * (1 - mutTotal p)) ^ N := by
      positivity
    nlinarith [mul_le_mul_of_nonneg_right hC4_le hfac1, mul_le_mul_of_nonneg_right hC4_le hfac2]

private lemma exists_tail_term_le_inv_pow_five_of_ge {K : ℕ} (hK : 2 ≤ K) {β : Fin K → ℝ}
    (hβ : ∀ m, 0 < β m) :
    ∃ C > 0, ∀ {N : ℕ}, 100 * K ^ 2 ≤ N → mutTotal (dirichletMutProb β N) ≤ 1 →
      ((N : ℝ) ^ (4 * K + 1) /
          (mutTotal (dirichletMutProb β N) - dirichletMutProb β N ⟨K - 1, by omega⟩) ^ (4 * K)) *
        (1 - 10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) / (N : ℝ) *
          (1 - mutTotal (dirichletMutProb β N))) ^ N ≤
        C * (1 / (N : ℝ)) ^ 5 := by
  obtain ⟨Cgt, hCgt, hgt⟩ := exists_tail_term_le_inv_pow_five hK hβ
  let N₀ : ℕ := 100 * K ^ 2
  have hN₀_pos : 0 < N₀ := by dsimp [N₀]; positivity
  let s : ℝ := ∑ m : Fin K, β m
  let lastIdx : Fin K := ⟨K - 1, by omega⟩
  let d : ℝ := s - β lastIdx
  have hd_pos : 0 < d := by
    have h0_ne : (⟨0, by omega⟩ : Fin K) ≠ lastIdx := by
      intro heq; have := congrArg Fin.val heq; dsimp [lastIdx] at this; omega
    have hle : β ⟨0, by omega⟩ + β lastIdx ≤ s := by
      dsimp [s]; rw [← Finset.sum_pair h0_ne]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun m _ _ ↦ (hβ m).le
    linarith [hβ ⟨0, by omega⟩]
  let Ceq : ℝ := (2 / d) ^ (4 * K) * (N₀ : ℝ) ^ (8 * K + 6)
  have hCeq_pos : 0 < Ceq := by dsimp [Ceq]; positivity
  refine ⟨max Cgt Ceq, lt_of_lt_of_le hCgt (le_max_left _ _), fun {N} hNge hp_sum ↦ ?_⟩
  rcases eq_or_lt_of_le hNge with rfl | hlt
  · have hNpos : (0 : ℝ) < N₀ := Nat.cast_pos.mpr hN₀_pos
    have hsqrt : Real.sqrt (N₀ : ℝ) = 10 * (K : ℝ) := by
      refine Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity) |>.mpr ?_
      dsimp [N₀]; push_cast; ring
    have hKge2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hfrac_nn : 0 ≤ 10 * (K : ℝ) * (Real.sqrt (N₀ : ℝ) - 1) / (N₀ : ℝ) := by
      rw [hsqrt]; have : 0 ≤ 10 * (K : ℝ) - 1 := by linarith
      positivity
    have hfrac_le1 : 10 * (K : ℝ) * (Real.sqrt (N₀ : ℝ) - 1) / (N₀ : ℝ) ≤ 1 := by
      rw [hsqrt, div_le_one hNpos]; dsimp [N₀]; push_cast; nlinarith
    have h1m_nn : 0 ≤ 1 - mutTotal (dirichletMutProb β N₀) := sub_nonneg.mpr hp_sum
    have h1m_le1 : 1 - mutTotal (dirichletMutProb β N₀) ≤ 1 := by
      have : 0 ≤ mutTotal (dirichletMutProb β N₀) :=
        mutTotal_nonneg fun m ↦ (dirichletMutProb_pos hβ hN₀_pos m).le
      linarith
    have hbase_nn : 0 ≤ 1 - 10 * (K : ℝ) * (Real.sqrt (N₀ : ℝ) - 1) / (N₀ : ℝ) *
        (1 - mutTotal (dirichletMutProb β N₀)) := by nlinarith
    have hbase_le1 : 1 - 10 * (K : ℝ) * (Real.sqrt (N₀ : ℝ) - 1) / (N₀ : ℝ) *
        (1 - mutTotal (dirichletMutProb β N₀)) ≤ 1 := by nlinarith
    have hpow_le1 : (1 - 10 * (K : ℝ) * (Real.sqrt (N₀ : ℝ) - 1) / (N₀ : ℝ) *
        (1 - mutTotal (dirichletMutProb β N₀))) ^ N₀ ≤ 1 := pow_le_one₀ hbase_nn hbase_le1
    have hdiff_eq : mutTotal (dirichletMutProb β N₀) - dirichletMutProb β N₀ lastIdx =
        d / (2 * (N₀ : ℝ)) := by
      rw [mutTotal_dirichletMutProb, dirichletMutProb_apply, ← sub_div]
    have hpref : (N₀ : ℝ) ^ (4 * K + 1) /
        (mutTotal (dirichletMutProb β N₀) - dirichletMutProb β N₀ lastIdx) ^ (4 * K) =
        Ceq * (1 / (N₀ : ℝ)) ^ 5 := by
      rw [hdiff_eq, div_pow, div_div_eq_mul_div, mul_pow, div_pow, one_pow]
      dsimp [Ceq]
      rw [div_pow]
      have hpow : (N₀ : ℝ) ^ (8 * K + 6) = (N₀ : ℝ) ^ (4 * K + 1) * (N₀ : ℝ) ^ (4 * K) *
          (N₀ : ℝ) ^ 5 := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hpow]
      field_simp [hNpos.ne', hd_pos.ne']
    have hpref_nn : 0 ≤ (N₀ : ℝ) ^ (4 * K + 1) /
        (mutTotal (dirichletMutProb β N₀) - dirichletMutProb β N₀ lastIdx) ^ (4 * K) := by
      rw [hdiff_eq]; positivity
    calc ((N₀ : ℝ) ^ (4 * K + 1) /
          (mutTotal (dirichletMutProb β N₀) - dirichletMutProb β N₀ lastIdx) ^ (4 * K)) *
          (1 - 10 * (K : ℝ) * (Real.sqrt (N₀ : ℝ) - 1) / (N₀ : ℝ) *
            (1 - mutTotal (dirichletMutProb β N₀))) ^ N₀
        ≤ ((N₀ : ℝ) ^ (4 * K + 1) /
          (mutTotal (dirichletMutProb β N₀) - dirichletMutProb β N₀ lastIdx) ^ (4 * K)) * 1 :=
          mul_le_mul_of_nonneg_left hpow_le1 hpref_nn
      _ = Ceq * (1 / (N₀ : ℝ)) ^ 5 := by rw [mul_one, hpref]
      _ ≤ max Cgt Ceq * (1 / (N₀ : ℝ)) ^ 5 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · exact (hgt hlt hp_sum).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-- **Lemma~\ref{lem:agx}** (`Prelimit_WF.tex`, L618--628): on the trimmed closed simplex
$\bar{\nabla}^K_N$, under the Dirichlet mutation scaling $p_m = \beta_m / (2 N)$ with
$\bm{\beta} > 0$, the spline-interpolated discrete generator
$A(\mathcal{G}_{\bm{U}}(A f_h))(\bm{x})$ approximates
$\delta\,\mathcal{G}_{\bm{Z}}(A f_h)(\bm{x})$ with error bounded by
$C(\bm{\beta}, K)\,(\delta^5 B_1(f_h) + B_2(f_h) + \delta^{-1} B_3(f_h) + \delta^{-2} B_4(f_h))$
uniformly over all $N > 0$ (with $\sum_m p_m \le 1$), all test functions $h$, and all
$\bm{x} \in \bar{\nabla}^K_N$. -/
theorem exists_abs_interpOp_wfGenerator_sub_dirichletGenerator_le {K : ℕ} (hK : 1 ≤ K)
    {β : Fin K → ℝ} (hβ : ∀ m, 0 < β m) :
    ∃ C > 0, ∀ {N : ℕ} (hN : 0 < N) (hp_sum : mutTotal (dirichletMutProb β N) ≤ 1)
      (h : (Fin (K - 1) → ℝ) → ℝ) {x : Fin (K - 1) → ℝ},
      x ∈ closedTrimmedSimplex K N →
      let δ : ℝ := 1 / (N : ℝ)
      let f := steinSol hK hN (dirichletMutProb_pos hβ hN) hp_sum h
      |interpOp δ (wfGenerator hK N (fun m ↦ (dirichletMutProb_pos hβ hN m).le) hp_sum
          (interpOp δ f)) x -
        δ * dirichletGenerator β (interpOp δ f) x| ≤
        C * (δ ^ 5 * wfDiffSeminorm K N 1 f + wfDiffSeminorm K N 2 f +
          δ⁻¹ * wfDiffSeminorm K N 3 f + δ⁻¹ ^ 2 * wfDiffSeminorm K N 4 f) := by
  by_cases hK1 : K = 1
  · subst hK1
    refine ⟨1, zero_lt_one, fun {N} hN hp_sum h {x} _ ↦ ?_⟩
    intro δ f
    have hwf0 : wfGenerator (le_refl 1) N (fun m ↦ (dirichletMutProb_pos hβ hN m).le) hp_sum
        (interpOp δ f) = fun _ ↦ 0 := by
      ext u
      rw [wfGenerator_apply]
      let _ := isProbabilityMeasure_wfStepLaw (le_refl 1) N
        (fun m ↦ (dirichletMutProb_pos hβ hN m).le) hp_sum u
      have hcon : (fun y : Fin 0 → ℝ ↦ interpOp δ f y) = fun _ ↦ interpOp δ f u := by
        ext y; congr 1; exact Subsingleton.elim y u
      rw [hcon, integral_const, probReal_univ, one_smul, sub_self]
    have hdir0 : dirichletGenerator β (interpOp δ f) x = 0 := by
      rw [dirichletGenerator_def]; simp
    have hδ : 0 < δ := one_div_pos.mpr (Nat.cast_pos.mpr hN)
    rw [hwf0, interpOp_const, hdir0, mul_zero, sub_zero, abs_zero, one_mul]
    have hB1 := wfDiffSeminorm_nonneg 1 N 1 f
    have hB2 := wfDiffSeminorm_nonneg 1 N 2 f
    have hB3 := wfDiffSeminorm_nonneg 1 N 3 f
    have hB4 := wfDiffSeminorm_nonneg 1 N 4 f
    positivity
  · have hK2 : 2 ≤ K := by omega
    let s : ℝ := ∑ m : Fin K, β m
    have hs_pos : 0 < s := Finset.sum_pos (fun m _ ↦ hβ m) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨Cing, hCing, hing⟩ := lemma_agxingredients hK2
    obtain ⟨Ceg, hCeg, heg⟩ := exists_abs_drift_diff_sub_dirichletGenerator_le hK hβ
    obtain ⟨Ctail, hCtail, htail⟩ := exists_tail_term_le_inv_pow_five_of_ge hK2 hβ
    let K1 : ℝ := ((K - 1 : ℕ) : ℝ)
    let C1_tot : ℝ := Cing * Ctail
    let C2_tot : ℝ := Ceg + K1 * Cing * (s / 2)
    let C3_tot : ℝ := (1 / 2 : ℝ) * K1 ^ 2 * Cing * (s ^ 2 / 4 + 1) +
      (1 / 6 : ℝ) * K1 ^ 3 * Cing * (1 + s / 2) ^ 2
    let C4_tot : ℝ := K1 * Cing * (s / 2) + (1 / 2 : ℝ) * K1 ^ 2 * Cing * (s ^ 2 / 4 + 1) +
      Cing * (2 + s / 2) ^ 4
    let C : ℝ := max (max C1_tot C2_tot) (max C3_tot C4_tot)
    have hC1_le : C1_tot ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    have hC2_le : C2_tot ≤ C := (le_max_right _ _).trans (le_max_left _ _)
    have hC3_le : C3_tot ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hC4_le : C4_tot ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    have hC_pos : 0 < C := lt_of_lt_of_le (by dsimp [C1_tot]; positivity) hC1_le
    refine ⟨C, hC_pos, fun {N} hN hp_sum h {x} hx ↦ ?_⟩
    intro δ f
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hδ : 0 < δ := one_div_pos.mpr hNpos
    have hδ_le1 : δ ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hN)
    have h1_le_δinv : 1 ≤ δ⁻¹ := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      simpa [δ] using this
    have hδ_le_δinv_sq : δ ≤ δ⁻¹ ^ 2 := by nlinarith
    have h1_le_δinv_sq : 1 ≤ δ⁻¹ ^ 2 := by nlinarith
    have hsqrtδ_le1 : Real.sqrt δ ≤ 1 := by
      rw [Real.sqrt_le_one]; exact hδ_le1
    have hNge : 100 * K ^ 2 ≤ N := by
      by_contra hlt; push Not at hlt
      rw [closedTrimmedSimplex_eq_empty_of_lt hN hlt] at hx
      exact Set.notMem_empty x hx
    let p := dirichletMutProb β N
    have hp_pos : ∀ m, 0 < p m := dirichletMutProb_pos hβ hN
    have hp_nn : ∀ m, 0 ≤ p m := fun m ↦ (hp_pos m).le
    have hS_eq : mutTotal p = (s / 2) * δ := by
      simp only [p, mutTotal_dirichletMutProb, s, δ]; ring
    have hB1 := wfDiffSeminorm_nonneg K N 1 f
    have hB2 := wfDiffSeminorm_nonneg K N 2 f
    have hB3 := wfDiffSeminorm_nonneg K N 3 f
    have hB4 := wfDiffSeminorm_nonneg K N 4 f
    have hexp := interpOp_wfGenerator_eq_taylor3 hK hN hp_nn hp_sum (interpOp δ f) hx
    obtain ⟨hv1, hv2, hv3, hv4⟩ := hing hN hp_pos hp_sum h hx
    have heg_bd := heg hN hp_sum f hx
    have htail_bd := htail hNge hp_sum
    have hsplit :
        interpOp δ (wfGenerator hK N hp_nn hp_sum (interpOp δ f)) x -
          δ * dirichletGenerator β (interpOp δ f) x =
        ((∑ i : Fin (K - 1), wfDriftPoly p i x * partDeriv i (interpOp δ f) x) +
          (1 / 2 : ℝ) * (∑ i : Fin (K - 1), ∑ j : Fin (K - 1),
            wfDiffPoly N p i j x * partDeriv i (partDeriv j (interpOp δ f)) x) -
          δ * dirichletGenerator β (interpOp δ f) x) +
        (∑ i : Fin (K - 1),
          (interpOp δ (fun u ↦ wfDriftPoly p i u * partDeriv i (interpOp δ f) u) x -
            wfDriftPoly p i x * partDeriv i (interpOp δ f) x)) +
        (1 / 2 : ℝ) * (∑ i : Fin (K - 1), ∑ j : Fin (K - 1),
          (interpOp δ (fun u ↦ wfDiffPoly N p i j u *
              partDeriv i (partDeriv j (interpOp δ f)) u) x -
            wfDiffPoly N p i j x * partDeriv i (partDeriv j (interpOp δ f)) x)) +
        (1 / 6 : ℝ) * (∑ i : Fin (K - 1), ∑ j : Fin (K - 1), ∑ k : Fin (K - 1),
          interpOp δ (fun u ↦ wfStepThird hK N hp_nn hp_sum i j k u *
            partDeriv i (partDeriv j (partDeriv k (interpOp δ f))) u) x) +
        interpOp δ (wfTaylorRem hK N hp_nn hp_sum (interpOp δ f)) x := by
      rw [hexp]
      simp only [Finset.sum_sub_distrib]
      ring
    have hterm1 :
        |∑ i : Fin (K - 1),
          (interpOp δ (fun u ↦ wfDriftPoly p i u * partDeriv i (interpOp δ f) u) x -
            wfDriftPoly p i x * partDeriv i (interpOp δ f) x)| ≤
        K1 * Cing * (s / 2) * (wfDiffSeminorm K N 2 f + δ⁻¹ ^ 2 * wfDiffSeminorm K N 4 f) := by
      have h1 : |∑ i : Fin (K - 1),
          (interpOp δ (fun u ↦ wfDriftPoly p i u * partDeriv i (interpOp δ f) u) x -
            wfDriftPoly p i x * partDeriv i (interpOp δ f) x)| ≤
          ∑ _i : Fin (K - 1), (Cing * (s / 2) * (wfDiffSeminorm K N 2 f +
            δ⁻¹ ^ 2 * wfDiffSeminorm K N 4 f)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        refine (hv1 i).trans ?_
        rw [hS_eq]
        have hδ_cancel : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ.ne'
        have hmul : Cing * ((s / 2) * δ) * (wfDiffSeminorm K N 2 f +
            δ⁻¹ * wfDiffSeminorm K N 4 f) =
            Cing * (s / 2) * (δ * wfDiffSeminorm K N 2 f + wfDiffSeminorm K N 4 f) := by
          linear_combination Cing * (s / 2) * wfDiffSeminorm K N 4 f * hδ_cancel
        rw [hmul]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (by nlinarith) (by nlinarith)) (by positivity)
      simpa [K1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_assoc] using h1
    have hterm2 :
        |(1 / 2 : ℝ) * (∑ i : Fin (K - 1), ∑ j : Fin (K - 1),
          (interpOp δ (fun u ↦ wfDiffPoly N p i j u *
              partDeriv i (partDeriv j (interpOp δ f)) u) x -
            wfDiffPoly N p i j x * partDeriv i (partDeriv j (interpOp δ f)) x))| ≤
        (1 / 2 : ℝ) * K1 ^ 2 * Cing * (s ^ 2 / 4 + 1) *
          (δ⁻¹ * wfDiffSeminorm K N 3 f + δ⁻¹ ^ 2 * wfDiffSeminorm K N 4 f) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h2 : |∑ i : Fin (K - 1), ∑ j : Fin (K - 1),
          (interpOp δ (fun u ↦ wfDiffPoly N p i j u *
              partDeriv i (partDeriv j (interpOp δ f)) u) x -
            wfDiffPoly N p i j x * partDeriv i (partDeriv j (interpOp δ f)) x)| ≤
          ∑ _i : Fin (K - 1), ∑ _j : Fin (K - 1),
            (Cing * (s ^ 2 / 4 + 1) * (δ⁻¹ * wfDiffSeminorm K N 3 f +
              δ⁻¹ ^ 2 * wfDiffSeminorm K N 4 f)) := by
        refine ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)).trans
          (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
        refine (hv2 i j).trans ?_
        rw [hS_eq]
        have hcoef : ((s / 2) * δ) ^ 2 + δ ≤ (s ^ 2 / 4 + 1) * δ := by
          have hδsq : δ ^ 2 ≤ δ := by nlinarith only [hδ, hδ_le1]
          have hsq : 0 ≤ s ^ 2 / 4 := by positivity
          nlinarith only [hδsq, hsq]
        have hstep := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcoef hCing.le)
          (by positivity : 0 ≤ δ⁻¹ * wfDiffSeminorm K N 3 f +
            δ⁻¹ ^ 2 * wfDiffSeminorm K N 4 f)
        refine hstep.trans ?_
        have hδ_cancel : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ.ne'
        have hmul : Cing * ((s ^ 2 / 4 + 1) * δ) *
            (δ⁻¹ * wfDiffSeminorm K N 3 f + δ⁻¹ ^ 2 * wfDiffSeminorm K N 4 f) =
            Cing * (s ^ 2 / 4 + 1) * (wfDiffSeminorm K N 3 f +
              δ⁻¹ * wfDiffSeminorm K N 4 f) := by
          linear_combination
            Cing * (s ^ 2 / 4 + 1) * (wfDiffSeminorm K N 3 f +
              δ⁻¹ * wfDiffSeminorm K N 4 f) * hδ_cancel
        rw [hmul]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (by nlinarith only [h1_le_δinv, hB3])
            (mul_le_mul_of_nonneg_right (by nlinarith only [h1_le_δinv]) hB4)) (by positivity)
      have h2' : ∑ _i : Fin (K - 1), ∑ _j : Fin (K - 1),
          (Cing * (s ^ 2 / 4 + 1) * (δ⁻¹ * wfDiffSeminorm K N 3 f +
            δ⁻¹ ^ 2 * wfDiffSeminorm K N 4 f)) =
          K1 ^ 2 * Cing * (s ^ 2 / 4 + 1) * (δ⁻¹ * wfDiffSeminorm K N 3 f +
            δ⁻¹ ^ 2 * wfDiffSeminorm K N 4 f) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, K1]; ring
      rw [h2'] at h2
      exact (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans_eq (by ring)
    have hterm3 :
        |(1 / 6 : ℝ) * (∑ i : Fin (K - 1), ∑ j : Fin (K - 1), ∑ k : Fin (K - 1),
          interpOp δ (fun u ↦ wfStepThird hK N hp_nn hp_sum i j k u *
            partDeriv i (partDeriv j (partDeriv k (interpOp δ f))) u) x)| ≤
        (1 / 6 : ℝ) * K1 ^ 3 * Cing * (1 + s / 2) ^ 2 * (δ⁻¹ * wfDiffSeminorm K N 3 f) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
      have h3 : |∑ i : Fin (K - 1), ∑ j : Fin (K - 1), ∑ k : Fin (K - 1),
          interpOp δ (fun u ↦ wfStepThird hK N hp_nn hp_sum i j k u *
            partDeriv i (partDeriv j (partDeriv k (interpOp δ f))) u) x| ≤
          ∑ _i : Fin (K - 1), ∑ _j : Fin (K - 1), ∑ _k : Fin (K - 1),
            (Cing * (1 + s / 2) ^ 2 * (δ⁻¹ * wfDiffSeminorm K N 3 f)) := by
        refine ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _))).trans
          (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_)
        refine (hv3 i j k).trans_eq ?_
        rw [hS_eq]
        have hδ_cancel : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ.ne'
        have hδ2 : δ ^ 2 * δ⁻¹ ^ 3 = δ⁻¹ := by
          calc δ ^ 2 * δ⁻¹ ^ 3 = (δ * δ⁻¹) ^ 2 * δ⁻¹ := by ring
            _ = δ⁻¹ := by rw [hδ_cancel, one_pow, one_mul]
        calc Cing * (δ + s / 2 * δ) ^ 2 * δ⁻¹ ^ 3 * wfDiffSeminorm K N 3 f
            = Cing * (1 + s / 2) ^ 2 * (δ ^ 2 * δ⁻¹ ^ 3) * wfDiffSeminorm K N 3 f := by ring
          _ = Cing * (1 + s / 2) ^ 2 * (δ⁻¹ * wfDiffSeminorm K N 3 f) := by rw [hδ2]; ring
      have h3' : ∑ _i : Fin (K - 1), ∑ _j : Fin (K - 1), ∑ _k : Fin (K - 1),
          (Cing * (1 + s / 2) ^ 2 * (δ⁻¹ * wfDiffSeminorm K N 3 f)) =
          K1 ^ 3 * Cing * (1 + s / 2) ^ 2 * (δ⁻¹ * wfDiffSeminorm K N 3 f) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, K1]; ring
      rw [h3'] at h3
      exact (mul_le_mul_of_nonneg_left h3 (by norm_num)).trans_eq (by ring)
    have hterm4 :
        |interpOp δ (wfTaylorRem hK N hp_nn hp_sum (interpOp δ f)) x| ≤
        Cing * (2 + s / 2) ^ 4 * (δ⁻¹ ^ 2 * wfDiffSeminorm K N 4 f) +
          Cing * Ctail * (δ ^ 5 * wfDiffSeminorm K N 1 f) := by
      refine hv4.trans (add_le_add ?_ ?_)
      · rw [hS_eq]
        have hbase : 2 * Real.sqrt δ + (s / 2) * δ ≤ (2 + s / 2) * Real.sqrt δ := by
          have hδ_eq : δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ.le).symm
          have hle : δ ≤ Real.sqrt δ := by
            calc δ = Real.sqrt δ * Real.sqrt δ := hδ_eq
              _ ≤ Real.sqrt δ * 1 := mul_le_mul_of_nonneg_left hsqrtδ_le1 (Real.sqrt_nonneg _)
              _ = Real.sqrt δ := mul_one _
          nlinarith only [hle, hs_pos]
        have hpow4 : (2 * Real.sqrt δ + (s / 2) * δ) ^ 4 ≤ (2 + s / 2) ^ 4 * δ ^ 2 := by
          have h1 : (2 * Real.sqrt δ + (s / 2) * δ) ^ 4 ≤ ((2 + s / 2) * Real.sqrt δ) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hbase 4
          have hsq : Real.sqrt δ ^ 4 = δ ^ 2 := by
            calc Real.sqrt δ ^ 4 = (Real.sqrt δ ^ 2) ^ 2 := by ring
              _ = δ ^ 2 := by rw [Real.sq_sqrt hδ.le]
          rwa [mul_pow, hsq] at h1
        have hδ2 : δ ^ 2 * δ⁻¹ ^ 4 = δ⁻¹ ^ 2 := by
          calc δ ^ 2 * δ⁻¹ ^ 4 = (δ * δ⁻¹) ^ 2 * δ⁻¹ ^ 2 := by ring
            _ = δ⁻¹ ^ 2 := by rw [mul_inv_cancel₀ hδ.ne', one_pow, one_mul]
        calc Cing * (2 * Real.sqrt δ + s / 2 * δ) ^ 4 * δ⁻¹ ^ 4 * wfDiffSeminorm K N 4 f
            = (Cing * (2 * Real.sqrt δ + s / 2 * δ) ^ 4) *
                (δ⁻¹ ^ 4 * wfDiffSeminorm K N 4 f) := by ring
          _ ≤ (Cing * ((2 + s / 2) ^ 4 * δ ^ 2)) * (δ⁻¹ ^ 4 * wfDiffSeminorm K N 4 f) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow4 hCing.le) (by positivity)
          _ = Cing * (2 + s / 2) ^ 4 * (δ ^ 2 * δ⁻¹ ^ 4) * wfDiffSeminorm K N 4 f := by ring
          _ = Cing * (2 + s / 2) ^ 4 * (δ⁻¹ ^ 2 * wfDiffSeminorm K N 4 f) := by rw [hδ2]; ring
      · have hmul := mul_le_mul_of_nonneg_left htail_bd (mul_nonneg hCing.le hB1)
        calc Cing * wfDiffSeminorm K N 1 f *
              ((N : ℝ) ^ (4 * K + 1) / (mutTotal p - p ⟨K - 1, by omega⟩) ^ (4 * K)) *
              (1 - 10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) / (N : ℝ) * (1 - mutTotal p)) ^ N
            = (Cing * wfDiffSeminorm K N 1 f) *
              (((N : ℝ) ^ (4 * K + 1) / (mutTotal p - p ⟨K - 1, by omega⟩) ^ (4 * K)) *
                (1 - 10 * (K : ℝ) * (Real.sqrt (N : ℝ) - 1) / (N : ℝ) *
                  (1 - mutTotal p)) ^ N) := by ring
          _ ≤ (Cing * wfDiffSeminorm K N 1 f) * (Ctail * δ ^ 5) := hmul
          _ = Cing * Ctail * (δ ^ 5 * wfDiffSeminorm K N 1 f) := by ring
    rw [hsplit]
    have htri :
        |((∑ i : Fin (K - 1), wfDriftPoly p i x * partDeriv i (interpOp δ f) x) +
            (1 / 2 : ℝ) * (∑ i : Fin (K - 1), ∑ j : Fin (K - 1),
              wfDiffPoly N p i j x * partDeriv i (partDeriv j (interpOp δ f)) x) -
            δ * dirichletGenerator β (interpOp δ f) x) +
          (∑ i : Fin (K - 1),
            (interpOp δ (fun u ↦ wfDriftPoly p i u * partDeriv i (interpOp δ f) u) x -
              wfDriftPoly p i x * partDeriv i (interpOp δ f) x)) +
          (1 / 2 : ℝ) * (∑ i : Fin (K - 1), ∑ j : Fin (K - 1),
            (interpOp δ (fun u ↦ wfDiffPoly N p i j u *
                partDeriv i (partDeriv j (interpOp δ f)) u) x -
              wfDiffPoly N p i j x * partDeriv i (partDeriv j (interpOp δ f)) x)) +
          (1 / 6 : ℝ) * (∑ i : Fin (K - 1), ∑ j : Fin (K - 1), ∑ k : Fin (K - 1),
            interpOp δ (fun u ↦ wfStepThird hK N hp_nn hp_sum i j k u *
              partDeriv i (partDeriv j (partDeriv k (interpOp δ f))) u) x) +
          interpOp δ (wfTaylorRem hK N hp_nn hp_sum (interpOp δ f)) x| ≤
        C1_tot * (δ ^ 5 * wfDiffSeminorm K N 1 f) +
        C2_tot * wfDiffSeminorm K N 2 f +
        C3_tot * (δ⁻¹ * wfDiffSeminorm K N 3 f) +
        C4_tot * (δ⁻¹ ^ 2 * wfDiffSeminorm K N 4 f) := by
      refine (((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add heg_bd hterm1)) hterm2)) hterm3)) hterm4))).trans_eq ?_
      dsimp only [C1_tot, C2_tot, C3_tot, C4_tot]; ring
    have hfin1 : C1_tot * (δ ^ 5 * wfDiffSeminorm K N 1 f) ≤
        C * (δ ^ 5 * wfDiffSeminorm K N 1 f) :=
      mul_le_mul_of_nonneg_right hC1_le (by positivity)
    have hfin2 : C2_tot * wfDiffSeminorm K N 2 f ≤ C * wfDiffSeminorm K N 2 f :=
      mul_le_mul_of_nonneg_right hC2_le hB2
    have hfin3 : C3_tot * (δ⁻¹ * wfDiffSeminorm K N 3 f) ≤
        C * (δ⁻¹ * wfDiffSeminorm K N 3 f) :=
      mul_le_mul_of_nonneg_right hC3_le (by positivity)
    have hfin4 : C4_tot * (δ⁻¹ ^ 2 * wfDiffSeminorm K N 4 f) ≤
        C * (δ⁻¹ ^ 2 * wfDiffSeminorm K N 4 f) :=
      mul_le_mul_of_nonneg_right hC4_le (by positivity)
    linarith only [htri, hfin1, hfin2, hfin3, hfin4]

end Papers.arxiv_2312_10831
