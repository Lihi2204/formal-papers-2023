module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yotaro Takazawa, "Precomputable Trade-off
   Between Error and Breakpoints in Piecewise Linearization for First-Order Loss Functions",
   arXiv:2309.10666, https://arxiv.org/abs/2309.10666. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10666.ErrorBounds

/-!
# Greedy Partition Algorithm and Minimum-Breakpoint Optimality

Formalization of Section 4 (`main.tex:592-728`) of Takazawa (2023), `arXiv:2309.10666`:
* Execution specification `IsAlgorithmOutput` of Algorithm 1
  for a general bound function `B`.
* Uniform approximation error guarantees for $B_{\mathrm{exact}}$, $B_{1/4}$, and $B_{1/8}$
  (Theorem 4.1, `main.tex:644`).
* Feasibility predicate `IsFeasiblePartition` for problem `\eqref{opt_breakpoint}` and global
  optimality of Algorithm $B_{\mathrm{exact}}$ (Theorem 4.2,
  `main.tex:705`).
* Helper inequalities on inner cell probability and length sums (`sum_inner_prob_le`,
  `sum_inner_length_eq`, `sum_subset_inner_length_le`, `breakpoints_le_of_step_product`) shared
  by the continuous and discrete breakpoint upper bounds.

## Main declarations

* `IsFeasiblePartition`, `isFeasiblePartition_iff`: feasibility for `\eqref{opt_breakpoint}`.
* `IsAlgorithmOutput`, `isAlgorithmOutput_iff`: specification of Algorithm 1.
* `boundExact_le_boundQuarter`: pointwise bound $B_{\mathrm{exact}}(x, y) \le B_{1/4}(x, y)$.
* `approxError_le_of_algorithmOutput_boundExact`,
  `approxError_le_of_algorithmOutput_boundQuarter`,
  `approxError_le_two_mul_of_algorithmOutput_boundEighth`: Theorem 4.1 (`main.tex:644`).
* `algorithmOutput_boundExact_optimal`: Theorem 4.2 (`\label{theorem:opt}`, `main.tex:705`).
* `sum_inner_prob_le`, `sum_inner_length_eq`, `sum_subset_inner_length_le`,
  `breakpoints_le_of_step_product`: shared AM-GM breakpoint counting helpers for Section 4.3.

## Source correspondence

Compiled source `main.tex` (`arXiv:2309.10666`):
* Section 4, Algorithm 1 (`\label{partition-algorithm}`, `main.tex:596`) & Eq. `\label{def_B}`:
  `IsAlgorithmOutput`, `boundExact_le_boundQuarter`.
* Section 4, Theorem (`main.tex:644`): `approxError_le_of_algorithmOutput_boundExact`,
  `approxError_le_of_algorithmOutput_boundQuarter`,
  `approxError_le_two_mul_of_algorithmOutput_boundEighth`.
* Section 4.2, Eq. `\label{opt_breakpoint}` & Theorem `\label{theorem:opt}` (`main.tex:705`):
  `IsFeasiblePartition`, `algorithmOutput_boundExact_optimal`.

## Formalization Notes

None for the statements in this module.
-/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2309_10666

/-! ### Algorithm 1 specification and Theorem 4.1 (approximation error guarantees) -/

section AlgorithmSpec

/-- Feasibility for optimization problem `\eqref{opt_breakpoint}` (`main.tex:698`): every inner
interval $I_k = (a_k, b_k]$ satisfies $\Delta_X(I_k) \le \varepsilon$. -/
def IsFeasiblePartition (μ : Measure ℝ) (ε : ℝ) {a b : ℝ} {n : ℕ}
    (P : IntervalPartition a b n) : Prop :=
  ∀ k : Fin n, intervalError μ (P.leftEnd k) (P.rightEnd k) ≤ ε

/-- Unfolding equivalence for `IsFeasiblePartition`. -/
theorem isFeasiblePartition_iff (μ : Measure ℝ) (ε : ℝ) {a b : ℝ} {n : ℕ}
    (P : IntervalPartition a b n) :
    IsFeasiblePartition μ ε P ↔
      ∀ k : Fin n, intervalError μ (P.leftEnd k) (P.rightEnd k) ≤ ε := by
  unfold IsFeasiblePartition; rfl

/-- Faithful specification of an output partition `P` of Algorithm 1 (`\label{partition-algorithm}`,
`main.tex:596`) with bound function `B`, support set `S`, target interval `(a, b]`, and tolerance
`ε > 0`:
1. Every cell has $B(a_k, b_k) \le \varepsilon$ (both intermediate greedy steps and the terminal
   step when the `while` condition $B(a_n, b) > \varepsilon$ becomes false).
2. For every non-terminal step ($k + 1 < n$), $B(a_k, b) > \varepsilon$, $b_k \in (a_k, b) \cap S$,
   and $b_k$ is the maximum element of $(a_k, b) \cap S$ satisfying $B(a_k, y) \le \varepsilon$. -/
def IsAlgorithmOutput (B : ℝ → ℝ → ℝ) (S : Set ℝ) (ε : ℝ) {a b : ℝ} {n : ℕ}
    (P : IntervalPartition a b n) : Prop :=
  (∀ k : Fin n, B (P.leftEnd k) (P.rightEnd k) ≤ ε) ∧
  (∀ k : Fin n, k.1 + 1 < n →
    ε < B (P.leftEnd k) b ∧
    P.rightEnd k ∈ Set.Ioo (P.leftEnd k) b ∩ S ∧
    ∀ y ∈ Set.Ioc (P.leftEnd k) b ∩ S, B (P.leftEnd k) y ≤ ε → y ≤ P.rightEnd k)

/-- Unfolding equivalence for `IsAlgorithmOutput`. -/
theorem isAlgorithmOutput_iff (B : ℝ → ℝ → ℝ) (S : Set ℝ) (ε : ℝ) {a b : ℝ} {n : ℕ}
    (P : IntervalPartition a b n) :
    IsAlgorithmOutput B S ε P ↔
      (∀ k : Fin n, B (P.leftEnd k) (P.rightEnd k) ≤ ε) ∧
      (∀ k : Fin n, k.1 + 1 < n →
        ε < B (P.leftEnd k) b ∧
        P.rightEnd k ∈ Set.Ioo (P.leftEnd k) b ∩ S ∧
        ∀ y ∈ Set.Ioc (P.leftEnd k) b ∩ S, B (P.leftEnd k) y ≤ ε → y ≤ P.rightEnd k) := by
  unfold IsAlgorithmOutput; rfl

/-- Pointwise dominance $\Delta_X((x, y]) = B_{\mathrm{exact}}(x, y) \le B_{1/4}(x, y) =
2 B_{1/8}(x, y)$ (`main.tex:641`) for any `x < y` with positive cell probability. -/
theorem boundExact_le_boundQuarter {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : Integrable id μ)
    {x y : ℝ} (hxy : x < y) (hpos : 0 < μ.real (Set.Ioc x y)) :
    boundExact μ x y ≤ boundQuarter μ x y := by
  rw [boundExact_def, boundQuarter_def]
  exact (intervalError_eq_and_le_quarter hμ hxy hpos).2

/-- Theorem 4.1 (`main.tex:644`), case $B = B_{\mathrm{exact}}$: Algorithm $B_{\mathrm{exact}}$
guarantees $e_{X, \tilde{X}} \le \varepsilon$. -/
theorem approxError_le_of_algorithmOutput_boundExact {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {S : Set ℝ} {ε a b : ℝ} {n : ℕ} (P : IntervalPartition a b n)
    (halg : IsAlgorithmOutput (boundExact μ) S ε P) :
    approxError μ P ≤ ε := by
  obtain ⟨hle, _⟩ := (isAlgorithmOutput_iff _ _ _ _).mp halg
  rw [approxError_eq_max_intervalError hμ P, Finset.sup'_le_iff]
  intro k _
  simpa [boundExact_def] using hle k

/-- Theorem 4.1 (`main.tex:644`), case $B = B_{1/4}$: Algorithm $B_{1/4}$ guarantees
$e_{X, \tilde{X}} \le \varepsilon$. -/
theorem approxError_le_of_algorithmOutput_boundQuarter {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {S : Set ℝ} {ε a b : ℝ} {n : ℕ} (P : IntervalPartition a b n)
    (hpos : HasPosCellProb μ P) (halg : IsAlgorithmOutput (boundQuarter μ) S ε P) :
    approxError μ P ≤ ε := by
  obtain ⟨hle, _⟩ := (isAlgorithmOutput_iff _ _ _ _).mp halg
  refine (approxError_le_max_quarter hμ P hpos).trans ?_
  rw [Finset.sup'_le_iff]
  intro k _
  exact hle k

/-- Theorem 4.1 (`main.tex:644`), case $B = B_{1/8}$: Algorithm $B_{1/8}$ guarantees
$e_{X, \tilde{X}} \le 2\varepsilon$. -/
theorem approxError_le_two_mul_of_algorithmOutput_boundEighth {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) {S : Set ℝ} {ε a b : ℝ} {n : ℕ}
    (P : IntervalPartition a b n) (hpos : HasPosCellProb μ P)
    (halg : IsAlgorithmOutput (boundEighth μ) S ε P) :
    approxError μ P ≤ 2 * ε := by
  obtain ⟨hle, _⟩ := (isAlgorithmOutput_iff _ _ _ _).mp halg
  refine (approxError_le_max_quarter hμ P hpos).trans ?_
  rw [Finset.sup'_le_iff]
  intro k _
  rw [boundQuarter_eq_two_mul_boundEighth]
  linarith [hle k]

end AlgorithmSpec

/-! ### Section 4.2: Minimum-breakpoint optimality of Algorithm $B_{\mathrm{exact}}$ -/

section Optimality

/-- Theorem 4.2 (`\label{theorem:opt}`, `main.tex:705`): the output `P` of Algorithm
$B_{\mathrm{exact}}$ is an optimal solution to the minimum-breakpoint optimization problem
`\eqref{opt_breakpoint}`, i.e. it is feasible (`IsFeasiblePartition μ ε P`) and every feasible
partition `P*` with endpoints in `S` has `n ≤ m`. -/
theorem algorithmOutput_boundExact_optimal {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable id μ) {S : Set ℝ} {ε a b : ℝ} {n m : ℕ}
    (P : IntervalPartition a b n)
    (halg : IsAlgorithmOutput (boundExact μ) S ε P)
    (Pstar : IntervalPartition a b m)
    (hfeas : IsFeasiblePartition μ ε Pstar)
    (hS : ∀ j : Fin m, Pstar.rightEnd j ∈ S) :
    IsFeasiblePartition μ ε P ∧ n ≤ m := by
  obtain ⟨hle_alg, hmax_alg⟩ := (isAlgorithmOutput_iff _ _ _ _).mp halg
  have hfeas_P : IsFeasiblePartition μ ε P := by
    rw [isFeasiblePartition_iff]
    intro k
    simpa [boundExact_def] using hle_alg k
  refine ⟨hfeas_P, ?_⟩
  by_contra hlt
  push Not at hlt
  have hfeas' := (isFeasiblePartition_iff μ ε Pstar).mp hfeas
  have hind : ∀ j : ℕ, (hj : j < m) →
      Pstar.rightEnd ⟨j, hj⟩ ≤ P.rightEnd ⟨j, Nat.lt_trans hj hlt⟩ := by
    intro j
    induction j with
    | zero =>
      intro hj
      let kP : Fin n := ⟨0, Nat.lt_trans hj hlt⟩
      let kS : Fin m := ⟨0, hj⟩
      have hkP_lt : kP.1 + 1 < n := by dsimp [kP]; omega
      obtain ⟨_, _, hmax⟩ := hmax_alg kP hkP_lt
      have haP : P.leftEnd kP = a := by
        rw [P.leftEnd_def]
        exact P.left_eq
      have haS : Pstar.leftEnd kS = a := by
        rw [Pstar.leftEnd_def]
        exact Pstar.left_eq
      have hy_mem : Pstar.rightEnd kS ∈ Set.Ioc (P.leftEnd kP) b ∩ S := by
        refine ⟨⟨?_, Pstar.rightEnd_le_right kS⟩, hS kS⟩
        have hlt_S : a < Pstar.rightEnd kS := by
          have := Pstar.leftEnd_lt_rightEnd kS
          linarith
        linarith
      have hy_err : boundExact μ (P.leftEnd kP) (Pstar.rightEnd kS) ≤ ε := by
        rw [boundExact_def]
        have heq_err : intervalError μ (P.leftEnd kP) (Pstar.rightEnd kS) =
            intervalError μ (Pstar.leftEnd kS) (Pstar.rightEnd kS) := by
          rw [haP, haS]
        rw [heq_err]
        exact hfeas' kS
      exact hmax (Pstar.rightEnd kS) hy_mem hy_err
    | succ r ih =>
      intro hj
      let kP : Fin n := ⟨r + 1, Nat.lt_trans hj hlt⟩
      let kS : Fin m := ⟨r + 1, hj⟩
      have hr_lt : r < m := Nat.lt_of_succ_lt hj
      have hprev : Pstar.rightEnd ⟨r, hr_lt⟩ ≤ P.rightEnd ⟨r, Nat.lt_trans hr_lt hlt⟩ := ih hr_lt
      have hleft_le : Pstar.leftEnd kS ≤ P.leftEnd kP := by
        have h1 : Pstar.leftEnd kS = Pstar.rightEnd ⟨r, hr_lt⟩ := by
          rw [Pstar.leftEnd_def, Pstar.rightEnd_def]; rfl
        have h2 : P.leftEnd kP = P.rightEnd ⟨r, Nat.lt_trans hr_lt hlt⟩ := by
          rw [P.leftEnd_def, P.rightEnd_def]; rfl
        linarith
      by_cases hcase : Pstar.rightEnd kS ≤ P.leftEnd kP
      · exact hcase.trans (P.leftEnd_lt_rightEnd kP).le
      · push Not at hcase
        have hkP_lt : kP.1 + 1 < n := by dsimp [kP]; omega
        obtain ⟨_, _, hmax⟩ := hmax_alg kP hkP_lt
        have hy_mem : Pstar.rightEnd kS ∈ Set.Ioc (P.leftEnd kP) b ∩ S :=
          ⟨⟨hcase, Pstar.rightEnd_le_right kS⟩, hS kS⟩
        have hy_err : boundExact μ (P.leftEnd kP) (Pstar.rightEnd kS) ≤ ε := by
          rw [boundExact_def]
          exact (intervalError_mono hμ hleft_le hcase le_rfl).trans (hfeas' kS)
        exact hmax (Pstar.rightEnd kS) hy_mem hy_err
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one Pstar.one_le
  have hj_last : m - 1 < m := Nat.sub_lt hm_pos Nat.zero_lt_one
  have hlast_le := hind (m - 1) hj_last
  have hb_star : Pstar.rightEnd ⟨m - 1, hj_last⟩ = b := Pstar.rightEnd_last
  let k_m : Fin n := ⟨m - 1, Nat.lt_trans hj_last hlt⟩
  have hk_m_lt : k_m.1 + 1 < n := by dsimp [k_m]; omega
  have hb_lt : P.rightEnd k_m < b := (hmax_alg k_m hk_m_lt).2.1.1.2
  linarith

end Optimality

/-! ### Shared inner-cell summation and AM-GM breakpoint bounds -/

section CellSumHelpers

/-- Sum of probabilities of any subset of inner cells is bounded by $P(X \in (a, b])$. -/
theorem sum_inner_prob_le {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ} {n : ℕ}
    (P : IntervalPartition a b n) (s : Finset (Fin n)) :
    ∑ k ∈ s, μ.real (Set.Ioc (P.leftEnd k) (P.rightEnd k)) ≤ μ.real (Set.Ioc a b) := by
  have hdisj : (s : Set (Fin n)).PairwiseDisjoint (fun k ↦ P.innerInterval k) := by
    intro i _ j _ hij
    have hfull := pairwiseDisjoint_fullInterval P (i := i.succ.castSucc) (j := j.succ.castSucc)
      (by
        intro heq; apply hij; ext
        have hval := congrArg Fin.val heq
        simp only [Fin.val_castSucc, Fin.val_succ] at hval
        omega)
    rw [Function.onFun, P.fullInterval_succ_castSucc, P.fullInterval_succ_castSucc] at hfull
    exact hfull
  have hmeas : ∀ k ∈ s, MeasurableSet (P.innerInterval k) := by
    intro k _
    rw [P.innerInterval_def]; exact measurableSet_Ioc
  have hunion_sub : (⋃ k ∈ s, P.innerInterval k) ⊆ Set.Ioc a b := by
    intro x hx
    rw [mem_iUnion₂] at hx
    obtain ⟨k, _, hk⟩ := hx
    exact P.innerInterval_subset_Ioc k hk
  have h1 : ∑ k ∈ s, μ.real (P.innerInterval k) = μ.real (⋃ k ∈ s, P.innerInterval k) := by
    rw [measureReal_biUnion_finset hdisj hmeas]
  have h2 : ∀ k : Fin n, Set.Ioc (P.leftEnd k) (P.rightEnd k) = P.innerInterval k :=
    fun k ↦ (P.innerInterval_def k).symm
  simp_rw [h2, h1]
  exact measureReal_mono hunion_sub (measure_ne_top μ _)

/-- Telescoping sum of inner interval lengths equals `b - a`. -/
theorem sum_inner_length_eq {a b : ℝ} {n : ℕ} (P : IntervalPartition a b n) :
    ∑ k : Fin n, (P.rightEnd k - P.leftEnd k) = b - a := by
  have hsum : ∀ m : ℕ, (f : Fin (m + 1) → ℝ) →
      ∑ k : Fin m, (f k.succ - f k.castSucc) = f (Fin.last m) - f 0 := by
    intro m
    induction m with
    | zero => intro f; simp
    | succ r ih =>
      intro f
      rw [Fin.sum_univ_castSucc]
      have hih : ∑ i : Fin r, (f i.castSucc.succ - f i.castSucc.castSucc) =
          f (Fin.last r).castSucc - f 0 := by
        simpa only [Fin.castSucc_succ, Fin.castSucc_zero] using ih (fun i ↦ f i.castSucc)
      rw [hih, Fin.succ_last]
      ring
  have h1 := hsum n P.breakpoints
  rw [P.right_eq, P.left_eq] at h1
  simpa only [P.rightEnd_def, P.leftEnd_def] using h1

/-- Sum of inner interval lengths over any subset of `Fin n` is at most `b - a`. -/
theorem sum_subset_inner_length_le {a b : ℝ} {n : ℕ} (P : IntervalPartition a b n)
    (s : Finset (Fin n)) :
    ∑ k ∈ s, (P.rightEnd k - P.leftEnd k) ≤ b - a := by
  rw [← sum_inner_length_eq P]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun k _ _ ↦ sub_nonneg.mpr (P.leftEnd_lt_rightEnd k).le)

/-- Core AM-GM counting inequality for $n - 1$ non-terminal steps where
$p_k r_k \ge \frac{4 M \varepsilon}{b - a}$ and
$\sum_{k < n-1} (p_k + r_k) \le C_{\mathrm{sum}}$. -/
theorem breakpoints_le_of_step_product {a b ε M C_sum : ℝ} {n : ℕ}
    (P : IntervalPartition a b n) (hε : 0 < ε) (hM : 0 < M)
    (p r : Fin n → ℝ)
    (hp_nn : ∀ k : Fin n, k.1 + 1 < n → 0 ≤ p k)
    (hr_nn : ∀ k : Fin n, k.1 + 1 < n → 0 ≤ r k)
    (hsum_pr : ∑ k : Fin n with k.1 + 1 < n, (p k + r k) ≤ C_sum)
    (hprod : ∀ k : Fin n, k.1 + 1 < n → 4 * M * ε / (b - a) ≤ p k * r k) :
    (n : ℝ) ≤ C_sum / (4 * Real.sqrt M) * Real.sqrt ((b - a) / ε) + 1 := by
  have hab : 0 < b - a := sub_pos.mpr P.left_lt_right
  set S_nonterm : Finset (Fin n) := {k : Fin n | k.1 + 1 < n}
  have hcard : S_nonterm.card = n - 1 := by
    have hbij : S_nonterm.card = (Finset.range (n - 1)).card := by
      refine Finset.card_bij (fun k _ ↦ k.1)
        (fun k hk ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hk).2; omega))
        (fun i _ j _ hij ↦ Fin.ext hij)
        (fun m hm ↦ ?_)
      have hm_lt : m < n - 1 := Finset.mem_range.mp hm
      exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hcard_real : (S_nonterm.card : ℝ) = (n : ℝ) - 1 := by
    rw [hcard, Nat.cast_sub P.one_le, Nat.cast_one]
  have hterm_lb : ∀ k ∈ S_nonterm, 4 * Real.sqrt (M * ε / (b - a)) ≤ p k + r k := by
    intro k hk
    have hk_lt : k.1 + 1 < n := (Finset.mem_filter.mp hk).2
    have hpk := hp_nn k hk_lt
    have hrk := hr_nn k hk_lt
    have hpr := hprod k hk_lt
    have hamgm : 2 * Real.sqrt (p k * r k) ≤ p k + r k := by
      have hsq : (2 * Real.sqrt (p k * r k)) ^ 2 ≤ (p k + r k) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hpk hrk)]
        nlinarith [sq_nonneg (p k - r k)]
      exact le_of_pow_le_pow_left₀ (by norm_num) (add_nonneg hpk hrk) hsq
    have hsqrt_le : 2 * Real.sqrt (4 * M * ε / (b - a)) ≤ 2 * Real.sqrt (p k * r k) := by
      gcongr
    have h4 : 2 * Real.sqrt (4 * M * ε / (b - a)) = 4 * Real.sqrt (M * ε / (b - a)) := by
      have hsplit : 4 * M * ε / (b - a) = (2 : ℝ) ^ 2 * (M * ε / (b - a)) := by ring
      rw [hsplit, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      ring
    linarith
  have hsum_lb : ((n : ℝ) - 1) * (4 * Real.sqrt (M * ε / (b - a))) ≤ C_sum := by
    calc
      ((n : ℝ) - 1) * (4 * Real.sqrt (M * ε / (b - a)))
          = ∑ _ ∈ S_nonterm, 4 * Real.sqrt (M * ε / (b - a)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_real]
      _ ≤ ∑ k ∈ S_nonterm, (p k + r k) := Finset.sum_le_sum hterm_lb
      _ ≤ C_sum := hsum_pr
  have hpos_den : 0 < 4 * Real.sqrt (M * ε / (b - a)) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos (mul_pos hM hε) hab))
  have hn_sub : (n : ℝ) - 1 ≤ C_sum / (4 * Real.sqrt (M * ε / (b - a))) :=
    (le_div_iff₀ hpos_den).mpr hsum_lb
  have hrewrite : C_sum / (4 * Real.sqrt (M * ε / (b - a))) =
      C_sum / (4 * Real.sqrt M) * Real.sqrt ((b - a) / ε) := by
    have h1 : Real.sqrt (M * ε / (b - a)) =
        Real.sqrt M * Real.sqrt (ε / (b - a)) := by
      rw [mul_div_assoc, Real.sqrt_mul hM.le]
    have h2 : Real.sqrt (ε / (b - a)) * Real.sqrt ((b - a) / ε) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg hε.le hab.le)]
      have hdiv1 : ε / (b - a) * ((b - a) / ε) = 1 := by
        field_simp [ne_of_gt hε, ne_of_gt hab]
      rw [hdiv1, Real.sqrt_one]
    have h3 : Real.sqrt (ε / (b - a)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (div_pos hε hab))
    have h4 : Real.sqrt M ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hM)
    rw [h1, eq_comm, div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero (by norm_num) h4)
      (mul_ne_zero (by norm_num) (mul_ne_zero h4 h3))]
    calc
      C_sum * Real.sqrt ((b - a) / ε) * (4 * (Real.sqrt M * Real.sqrt (ε / (b - a))))
          = C_sum * (4 * Real.sqrt M) *
              (Real.sqrt (ε / (b - a)) * Real.sqrt ((b - a) / ε)) := by ring
      _ = C_sum * (4 * Real.sqrt M) := by rw [h2, mul_one]
  linarith

end CellSumHelpers

end Papers.arxiv_2309_10666
