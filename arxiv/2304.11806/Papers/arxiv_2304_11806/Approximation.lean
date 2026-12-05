module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lernik Asserian, Susan E. Luczak, I. G.
   Rosen, "Prohorov Metric-Based Nonparametric Estimation of the Distribution of Random
   Parameters in Abstract Parabolic Systems with Application to the Transdermal Transport of
   Alcohol", arXiv:2304.11806 (v1), https://arxiv.org/abs/2304.11806. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11806.ProhorovModel
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Finite-Dimensional Approximation and Convergence

Formalizes Section 4 (lines 499–584) and the Tikhonov-regularized 2D grid
estimation formulation (`main.tex:724`) of Asserian, Luczak, and Rosen (`arXiv:2304.11806v1`)
under standard Lean axioms:
- Approximation continuity, convergence, and uniform boundedness hypotheses **B1–B3**
  (`main.tex:520–525`).
- Theorem 4.1 (`main.tex:527–569`): existence of finite-dimensional
  simplex minimizers `\hat{P}_{n,m,M}^N \in \mathcal{P}_M(Q)` and convergence of a subsequence
  as `M, N → ∞` to a global minimizer `\hat{P}_{n,m}^* \in \mathcal{P}(Q)` of `J_{n,m}`.
- Proposition 4.3 (`main.tex:574–581`): reduction of the finite-node least-squares problem to
  the Frobenius norm objective `‖Y - H D_p‖_F^2` over the Euclidean probability simplex.
- Existence of a real simplex minimizer for the Tikhonov-regularized 2D tensor grid objective
  (`main.tex:724`).
- Concrete non-degenerate counterexample demonstrating that restricting `\mathcal{P}_M(Q)` to
  rational weights `p_j ∈ [0, 1] ∩ ℚ` (`main.tex:244, 530`) fails to admit a minimizer when the
  unique real simplex minimizer has an irrational weight.

## Main declarations

* `Papers.«arxiv-2304.11806».ApproxContinuityB1`: Continuity hypothesis **B1** (`main.tex:520`).
* `Papers.«arxiv-2304.11806».ApproxConvergenceB2`: Convergence hypothesis **B2** (`main.tex:522`).
* `Papers.«arxiv-2304.11806».ApproxBoundedB3`: Uniform boundedness hypothesis **B3**
  (`main.tex:524`).
* `Papers.«arxiv-2304.11806».exists_simplex_minimizer`: Theorem 4.1 Part 1.
* `Papers.«arxiv-2304.11806».approx_minimizer_subseq_converges`: Theorem 4.1 Part 2.
* `Papers.«arxiv-2304.11806».observationMatrix` / `designMatrixH` / `weightBlockMatrixD` /
  `approxLoss_eq_frobenius_norm_sq`: Frobenius matrix reduction (`main.tex:574–581`).
* `Papers.«arxiv-2304.11806».regularizedGridObjective` / `exists_regularized_simplex_minimizer`:
  Existence of minimizers for the Tikhonov-regularized 2D grid objective (`main.tex:724`).
* `Papers.«arxiv-2304.11806».not_exists_rational_simplex_minimizer`: Counterexample for the
  rational-weight restriction in `main.tex:244, 530`.

## Source correspondence

* Section 4 (lines 499–584) and Section 6.1 equation (`main.tex:724`) of
  `main.tex` (`arXiv:2304.11806v1`).
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal BigOperators Function

namespace Papers.arxiv_2304_11806

section ApproximationAssumptions

section TopologicalAssumptions

variable {Q : Type*} [MeasurableSpace Q] [MetricSpace Q] [BorelSpace Q]

/-- **Assumption B1** (`main.tex:520`): For every discretization level `N`, the approximating
least-squares objective `P ↦ J_{n,m}^N(y; P)` is continuous on `(𝒫(Q), ρ)`. -/
@[expose] def ApproxContinuityB1 {m n : ℕ}
    (yData : Fin m → Fin n → ℝ)
    (yBarN : ℕ → Fin m → Fin n → LevyProkhorov (ProbabilityMeasure Q) → ℝ) : Prop :=
  ∀ N : ℕ, Continuous (uniformGridLoss yData (yBarN N))

@[simp]
theorem approxContinuityB1_iff {m n : ℕ}
    (yData : Fin m → Fin n → ℝ)
    (yBarN : ℕ → Fin m → Fin n → LevyProkhorov (ProbabilityMeasure Q) → ℝ) :
    ApproxContinuityB1 yData yBarN ↔
      ∀ N : ℕ, Continuous (uniformGridLoss yData (yBarN N)) :=
  Iff.rfl

/-- **Assumption B2** (`main.tex:522`): Whenever `P_r → P` in `(𝒫(Q), ρ)`, the approximating
mean outputs `\bar{y}^N_{k,i}(P_r)` converge to `\bar{y}_{k,i}(P)` as `(N, r) → (∞, ∞)`. -/
@[expose] def ApproxConvergenceB2 {m n : ℕ}
    (yBarN : ℕ → Fin m → Fin n → LevyProkhorov (ProbabilityMeasure Q) → ℝ)
    (yBar : Fin m → Fin n → LevyProkhorov (ProbabilityMeasure Q) → ℝ) : Prop :=
  ∀ (P_seq : ℕ → LevyProkhorov (ProbabilityMeasure Q))
    (P : LevyProkhorov (ProbabilityMeasure Q)),
    Tendsto P_seq atTop (𝓝 P) →
    ∀ (i : Fin m) (k : Fin n),
      Tendsto (fun p : ℕ × ℕ ↦ yBarN p.1 i k (P_seq p.2))
        (atTop ×ˢ atTop) (𝓝 (yBar i k P))

@[simp]
theorem approxConvergenceB2_iff {m n : ℕ}
    (yBarN : ℕ → Fin m → Fin n → LevyProkhorov (ProbabilityMeasure Q) → ℝ)
    (yBar : Fin m → Fin n → LevyProkhorov (ProbabilityMeasure Q) → ℝ) :
    ApproxConvergenceB2 yBarN yBar ↔
      ∀ (P_seq : ℕ → LevyProkhorov (ProbabilityMeasure Q))
        (P : LevyProkhorov (ProbabilityMeasure Q)),
        Tendsto P_seq atTop (𝓝 P) →
        ∀ (i : Fin m) (k : Fin n),
          Tendsto (fun p : ℕ × ℕ ↦ yBarN p.1 i k (P_seq p.2))
            (atTop ×ˢ atTop) (𝓝 (yBar i k P)) :=
  Iff.rfl

end TopologicalAssumptions

/-- **Assumption B3** (`main.tex:524`): Both `\bar{y}_{k,i}(P)` and `\bar{y}^N_{k,i}(P)` are
uniformly bounded across all `N`, `i`, `k`, and `P ∈ 𝒫(Q)`. -/
@[expose] def ApproxBoundedB3 {Q : Type*} [MeasurableSpace Q] {m n : ℕ}
    (yBarN : ℕ → Fin m → Fin n → LevyProkhorov (ProbabilityMeasure Q) → ℝ)
    (yBar : Fin m → Fin n → LevyProkhorov (ProbabilityMeasure Q) → ℝ) : Prop :=
  ∃ C : ℝ, ∀ (N : ℕ) (i : Fin m) (k : Fin n) (P : LevyProkhorov (ProbabilityMeasure Q)),
    |yBar i k P| ≤ C ∧ |yBarN N i k P| ≤ C

@[simp]
theorem approxBoundedB3_iff {Q : Type*} [MeasurableSpace Q] {m n : ℕ}
    (yBarN : ℕ → Fin m → Fin n → LevyProkhorov (ProbabilityMeasure Q) → ℝ)
    (yBar : Fin m → Fin n → LevyProkhorov (ProbabilityMeasure Q) → ℝ) :
    ApproxBoundedB3 yBarN yBar ↔
      ∃ C : ℝ, ∀ (N : ℕ) (i : Fin m) (k : Fin n) (P : LevyProkhorov (ProbabilityMeasure Q)),
        |yBar i k P| ≤ C ∧ |yBarN N i k P| ≤ C :=
  Iff.rfl

end ApproximationAssumptions

section ComputationalConvergence

variable {Q : Type*} [MeasurableSpace Q] [MetricSpace Q] [BorelSpace Q]

omit [MetricSpace Q] [BorelSpace Q] in
private lemma simplexMeasures_nonempty (qSeq : ℕ → Q) (M : ℕ) [NeZero M] :
    (simplexMeasures qSeq M).Nonempty := by
  let w : Fin M → ℝ≥0 := fun j ↦ if j = 0 then 1 else 0
  have hw : ∑ j : Fin M, w j = 1 := by simp [w]
  refine ⟨finiteDiracProb (fun j : Fin M ↦ qSeq j.val) w hw, ?_⟩
  rw [mem_simplexMeasures_iff]
  exact ⟨w, hw, rfl⟩

/-- **Theorem 4.1, Part 1 (`main.tex:532–535`)**:
For `M ≥ 1` (`NeZero M`), metric Borel space `(Q, d)`, and continuous `P ↦ J_{n,m}^N(y; P)`
(**B1**), there exists a minimizer `\hat{P}_{n,m,M}^N ∈ \mathcal{P}_M(Q)` of
`uniformGridLoss yData (yBarN N)` on `simplexMeasures qSeq M`.
(This generalizes the paper statement by not requiring `Q` to be compact or separable.) -/
theorem exists_simplex_minimizer (qSeq : ℕ → Q) {m n : ℕ} (M : ℕ) [NeZero M] (N : ℕ)
    (yData : Fin m → Fin n → ℝ)
    (yBarN : ℕ → Fin m → Fin n → LevyProkhorov (ProbabilityMeasure Q) → ℝ)
    (hB1 : ApproxContinuityB1 yData yBarN) :
    ∃ P_hat ∈ simplexMeasures qSeq M,
      IsMinOn (uniformGridLoss yData (yBarN N)) (simplexMeasures qSeq M) P_hat :=
  (isCompact_simplexMeasures qSeq M).exists_isMinOn
    (simplexMeasures_nonempty qSeq M)
    (hB1 N).continuousOn

private def monotonePrefix (R : ℕ → ℕ) : ℕ → ℕ
  | 0 => R 0
  | k + 1 => max (monotonePrefix R k + 1) (R (k + 1))

private lemma monotonePrefix_strictMono (R : ℕ → ℕ) : StrictMono (monotonePrefix R) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  dsimp [monotonePrefix]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

private lemma le_monotonePrefix (R : ℕ → ℕ) (k : ℕ) : R k ≤ monotonePrefix R k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact le_max_right _ _

/-- Construct an approximating sequence `P_M r ∈ simplexMeasures qSeq (M r)` converging to `P`
when `qSeq` has dense range and `M r → ∞` (`main.tex:545`). -/
private theorem exists_simplex_approx_seq
    {qSeq : ℕ → Q} (hq : DenseRange qSeq) {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    (hM_ne : ∀ r, (simplexMeasures qSeq (M r)).Nonempty)
    (P : LevyProkhorov (ProbabilityMeasure Q)) :
    ∃ P_M : ℕ → LevyProkhorov (ProbabilityMeasure Q),
      (∀ r, P_M r ∈ simplexMeasures qSeq (M r)) ∧ Tendsto P_M atTop (𝓝 P) := by
  have happrox : ∀ k : ℕ, ∃ (K : ℕ) (Pk : LevyProkhorov (ProbabilityMeasure Q)),
      Pk ∈ simplexMeasures qSeq K ∧ dist Pk P < 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨Pk, hPk_mem, hPk_ball⟩ := Metric.dense_iff.mp (dense_iUnion_simplexMeasures hq) P
      (1 / ((k : ℝ) + 1)) (by positivity)
    rw [mem_iUnion] at hPk_ball
    rcases hPk_ball with ⟨K, hK⟩
    exact ⟨K, Pk, hK, Metric.mem_ball.mp hPk_mem⟩
  choose K Q_seq hQ_mem hQ_dist using happrox
  have hR_ex : ∀ k : ℕ, ∃ R : ℕ, ∀ r ≥ R, K k ≤ M r := by
    intro k
    exact eventually_atTop.mp (hM.eventually_ge_atTop (K k))
  choose R hR using hR_ex
  let R' := monotonePrefix R
  have hR'_mono : StrictMono R' := monotonePrefix_strictMono R
  let idx : ℕ → ℕ := fun r ↦
    ((Finset.range (r + 1)).filter (fun j ↦ R' j ≤ r)).sup id
  have hidx_spec : ∀ r, R' 0 ≤ r → R' (idx r) ≤ r ∧ ∀ j, R' j ≤ r → j ≤ idx r := by
    intro r hr0
    let S := (Finset.range (r + 1)).filter (fun j ↦ R' j ≤ r)
    have h0_mem : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos r), hr0⟩
    constructor
    · suffices ∀ j ∈ S, R' j ≤ r by
        have hne : S.Nonempty := ⟨0, h0_mem⟩
        obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.exists_mem_eq_sup S hne id
        dsimp [idx]
        rw [hj₀_eq]
        exact this j₀ hj₀_mem
      intro j hj
      exact (Finset.mem_filter.mp hj).2
    · intro j hj
      have hj_le_r : j ≤ r := (hR'_mono.id_le j).trans hj
      have hj_mem : j ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le_r), hj⟩
      exact Finset.le_sup (f := id) hj_mem
  classical
  let P_M : ℕ → LevyProkhorov (ProbabilityMeasure Q) := fun r ↦
    if hr : R' 0 ≤ r then Q_seq (idx r) else (hM_ne r).some
  refine ⟨P_M, fun r ↦ ?_, ?_⟩
  · dsimp [P_M]
    split_ifs with hr
    · have h1 : R (idx r) ≤ r := (le_monotonePrefix R (idx r)).trans (hidx_spec r hr).1
      exact simplexMeasures_mono qSeq (hR (idx r) r h1) (hQ_mem (idx r))
    · exact (hM_ne r).some_mem
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / ε)
    refine ⟨R' k₀, fun r hr ↦ ?_⟩
    have hr0 : R' 0 ≤ r := (hR'_mono.monotone (Nat.zero_le k₀)).trans hr
    have hk₀_le : k₀ ≤ idx r := (hidx_spec r hr0).2 k₀ hr
    dsimp [P_M]
    split_ifs
    refine (hQ_dist (idx r)).trans ?_
    have hk_pos : (0 : ℝ) < (idx r : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hk_pos]
    have h1' : 1 < (k₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hk₀
    have h1 : 1 < ε * ((k₀ : ℝ) + 1) := by linarith
    have hk_cast : (k₀ : ℝ) + 1 ≤ (idx r : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk₀_le
    nlinarith

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℝ} {l : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun r ↦ ∑ i ∈ s, f i r) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Convergence of the approximating least-squares objective along sequences `P_r → P` and
`N r → ∞` under **B2** and **B3** (`main.tex:546–553`). -/
private theorem tendsto_uniformGridLoss_approx {m n : ℕ}
    (yData : Fin m → Fin n → ℝ)
    (yBarN : ℕ → Fin m → Fin n → LevyProkhorov (ProbabilityMeasure Q) → ℝ)
    (yBar : Fin m → Fin n → LevyProkhorov (ProbabilityMeasure Q) → ℝ)
    (hB2 : ApproxConvergenceB2 yBarN yBar) (hB3 : ApproxBoundedB3 yBarN yBar)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {P_seq : ℕ → LevyProkhorov (ProbabilityMeasure Q)}
    {P : LevyProkhorov (ProbabilityMeasure Q)}
    (hP : Tendsto P_seq atTop (𝓝 P)) :
    Tendsto (fun r ↦ uniformGridLoss yData (yBarN (N r)) (P_seq r))
      atTop (𝓝 (uniformGridLoss yData yBar P)) := by
  obtain ⟨C, hC⟩ := hB3
  have hterm : ∀ (i : Fin m) (k : Fin n),
      Tendsto (fun r ↦ (yData i k - yBarN (N r) i k (P_seq r)) ^ 2)
        atTop (𝓝 ((yData i k - yBar i k P) ^ 2)) := by
    intro i k
    have hy_lim : Tendsto (fun r ↦ yBarN (N r) i k (P_seq r)) atTop (𝓝 (yBar i k P)) :=
      (hB2 P_seq P hP i k).comp (hN.prodMk tendsto_id)
    have hdiff_lim :
        Tendsto (fun r ↦ |yBar i k P - yBarN (N r) i k (P_seq r)|) atTop (𝓝 0) := by
      have hsub : Tendsto (fun r ↦ yBar i k P - yBarN (N r) i k (P_seq r)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := yBar i k P)).sub hy_lim
      simpa using hsub.norm
    let B : ℝ := 2 * |yData i k| + 2 * |C|
    have hB_lim :
        Tendsto (fun r ↦ B * |yBar i k P - yBarN (N r) i k (P_seq r)|) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := B)).mul hdiff_lim
    have hbound : ∀ r : ℕ,
        |(yData i k - yBarN (N r) i k (P_seq r)) ^ 2 - (yData i k - yBar i k P) ^ 2| ≤
          B * |yBar i k P - yBarN (N r) i k (P_seq r)| := by
      intro r
      have halg : (yData i k - yBarN (N r) i k (P_seq r)) ^ 2 - (yData i k - yBar i k P) ^ 2 =
          (2 * yData i k - yBarN (N r) i k (P_seq r) - yBar i k P) *
            (yBar i k P - yBarN (N r) i k (P_seq r)) := by ring
      rw [halg, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hb1 := (hC (N r) i k (P_seq r)).2.trans (le_abs_self C)
      have hb2 := (hC 0 i k P).1.trans (le_abs_self C)
      calc |2 * yData i k - yBarN (N r) i k (P_seq r) - yBar i k P|
          ≤ |2 * yData i k - yBarN (N r) i k (P_seq r)| + |yBar i k P| := abs_sub _ _
        _ ≤ |2 * yData i k| + |yBarN (N r) i k (P_seq r)| + |yBar i k P| := by
            gcongr; exact abs_sub _ _
        _ = 2 * |yData i k| + |yBarN (N r) i k (P_seq r)| + |yBar i k P| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * |yData i k| + |C| + |C| := by linarith
        _ = B := by dsimp [B]; ring
    have habs_zero :
        Tendsto (fun r ↦
          |(yData i k - yBarN (N r) i k (P_seq r)) ^ 2 - (yData i k - yBar i k P) ^ 2|)
          atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ abs_nonneg _) hbound hB_lim
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.norm_eq_abs] using habs_zero
  simp only [uniformGridLoss_apply]
  exact tendsto_finset_sum_real Finset.univ fun i _ ↦
    tendsto_finset_sum_real Finset.univ fun k _ ↦ hterm i k

/-- **Theorem 4.1, Part 2 (`main.tex:536–540, 545–568`)**:
Under **B2–B3** (assuming sequences of simplex minimizers `P_est r` exist, e.g. from **B1**
via `exists_simplex_minimizer`), for any sequences `(M r, N r)` with `M r → ∞` and `N r → ∞`,
any sequence of approximating minimizers `P_est r ∈ \mathcal{P}_{M(r)}(Q)` admits a
convergent subsequence `P_est ∘ φ → P_star` in `(𝒫(Q), ρ)` whose limit `P_star` minimizes
the exact objective `J_{n,m}(y; ·)` over all `P ∈ 𝒫(Q)`. -/
theorem approx_minimizer_subseq_converges [CompactSpace Q] [SeparableSpace Q]
    {qSeq : ℕ → Q} (hq : DenseRange qSeq) {m n : ℕ}
    (yData : Fin m → Fin n → ℝ)
    (yBarN : ℕ → Fin m → Fin n → LevyProkhorov (ProbabilityMeasure Q) → ℝ)
    (yBar : Fin m → Fin n → LevyProkhorov (ProbabilityMeasure Q) → ℝ)
    (hB2 : ApproxConvergenceB2 yBarN yBar)
    (hB3 : ApproxBoundedB3 yBarN yBar)
    {M N : ℕ → ℕ} (hM : Tendsto M atTop atTop) (hN : Tendsto N atTop atTop)
    (P_est : ℕ → LevyProkhorov (ProbabilityMeasure Q))
    (hP_est : ∀ r, P_est r ∈ simplexMeasures qSeq (M r))
    (hmin : ∀ r, IsMinOn (uniformGridLoss yData (yBarN (N r)))
      (simplexMeasures qSeq (M r)) (P_est r)) :
    ∃ (φ : ℕ → ℕ) (P_star : LevyProkhorov (ProbabilityMeasure Q)),
      StrictMono φ ∧
      Tendsto (P_est ∘ φ) atTop (𝓝 P_star) ∧
      IsMinOn (uniformGridLoss yData yBar) Set.univ P_star := by
  have hcomp_lp : CompactSpace (LevyProkhorov (ProbabilityMeasure Q)) :=
    (compactSpace_iff_compactSpace_levyProkhorov (Q := Q)).mp inferInstance
  obtain ⟨P_star, _, φ, hφ_mono, hφ_lim⟩ :=
    @isCompact_univ _ _ hcomp_lp |>.tendsto_subseq (fun r ↦ mem_univ (P_est r))
  refine ⟨φ, P_star, hφ_mono, hφ_lim, fun P _ ↦ ?_⟩
  obtain ⟨P_M, hPM_mem, hPM_lim⟩ :=
    exists_simplex_approx_seq hq hM (fun r ↦ ⟨P_est r, hP_est r⟩) P
  have hN_sub : Tendsto (N ∘ φ) atTop atTop := hN.comp hφ_mono.tendsto_atTop
  have hLHS :
      Tendsto (fun r ↦ uniformGridLoss yData (yBarN (N (φ r))) (P_est (φ r)))
        atTop (𝓝 (uniformGridLoss yData yBar P_star)) :=
    tendsto_uniformGridLoss_approx yData yBarN yBar hB2 hB3 hN_sub hφ_lim
  have hRHS :
      Tendsto (fun r ↦ uniformGridLoss yData (yBarN (N (φ r))) (P_M (φ r)))
        atTop (𝓝 (uniformGridLoss yData yBar P)) :=
    tendsto_uniformGridLoss_approx yData yBarN yBar hB2 hB3 hN_sub
      (hPM_lim.comp hφ_mono.tendsto_atTop)
  have hle : ∀ r : ℕ,
      uniformGridLoss yData (yBarN (N (φ r))) (P_est (φ r)) ≤
        uniformGridLoss yData (yBarN (N (φ r))) (P_M (φ r)) :=
    fun r ↦ hmin (φ r) (hPM_mem (φ r))
  exact le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall hle)

/-- **Theorem 4.1, Full Combined Statement (`main.tex:527–540`)**:
Under **B1–B3**, for any compact separable metric space `(Q, d)`, dense sequence
`qSeq : ℕ → Q`, and sequences `M r → ∞` (`M r ≥ 1`), `N r → ∞`, there exists a sequence of
approximating simplex minimizers `P_est r ∈ \mathcal{P}_{M(r)}(Q)` together with a convergent
subsequence `P_est ∘ φ → P_star` minimizing `J_{n,m}(y; ·)` over `𝒫(Q)`. -/
theorem exists_simplex_minimizer_seq_and_subseq_converges [CompactSpace Q] [SeparableSpace Q]
    {qSeq : ℕ → Q} (hq : DenseRange qSeq) {m n : ℕ}
    (yData : Fin m → Fin n → ℝ)
    (yBarN : ℕ → Fin m → Fin n → LevyProkhorov (ProbabilityMeasure Q) → ℝ)
    (yBar : Fin m → Fin n → LevyProkhorov (ProbabilityMeasure Q) → ℝ)
    (hB1 : ApproxContinuityB1 yData yBarN)
    (hB2 : ApproxConvergenceB2 yBarN yBar)
    (hB3 : ApproxBoundedB3 yBarN yBar)
    {M N : ℕ → ℕ} (hM_pos : ∀ r, NeZero (M r))
    (hM : Tendsto M atTop atTop) (hN : Tendsto N atTop atTop) :
    ∃ (P_est : ℕ → LevyProkhorov (ProbabilityMeasure Q))
      (φ : ℕ → ℕ) (P_star : LevyProkhorov (ProbabilityMeasure Q)),
      (∀ r, P_est r ∈ simplexMeasures qSeq (M r)) ∧
      (∀ r, IsMinOn (uniformGridLoss yData (yBarN (N r)))
        (simplexMeasures qSeq (M r)) (P_est r)) ∧
      StrictMono φ ∧
      Tendsto (P_est ∘ φ) atTop (𝓝 P_star) ∧
      IsMinOn (uniformGridLoss yData yBar) Set.univ P_star := by
  have hex : ∀ r, ∃ P_hat ∈ simplexMeasures qSeq (M r),
      IsMinOn (uniformGridLoss yData (yBarN (N r)))
        (simplexMeasures qSeq (M r)) P_hat := fun r ↦
    @exists_simplex_minimizer Q _ _ _ qSeq m n (M r) (hM_pos r) (N r) yData yBarN hB1
  choose P_est hP_est hmin using hex
  obtain ⟨φ, P_star, hφ_mono, hφ_lim, hP_min⟩ :=
    approx_minimizer_subseq_converges hq yData yBarN yBar hB2 hB3 hM hN P_est hP_est hmin
  exact ⟨P_est, φ, P_star, hP_est, hmin, hφ_mono, hφ_lim, hP_min⟩

end ComputationalConvergence

section EuclideanMatrixReduction

/-- Euclidean probability simplex
`\widetilde{\mathbb{R}^M} = \{p \in \mathbb{R}_{\ge 0}^M \mid \sum_{j=1}^M p_j = 1\}`
(`main.tex:581`). -/
@[expose] def probSimplex (M : ℕ) : Set (Fin M → ℝ≥0) :=
  {w | ∑ j, w j = 1}

@[simp]
theorem mem_probSimplex_iff {M : ℕ} (w : Fin M → ℝ≥0) :
    w ∈ probSimplex M ↔ ∑ j, w j = 1 :=
  Iff.rfl

/-- Observation matrix `\mathscr{y} \in \mathbb{R}^{n \times m}` with `(k, i)`-entry
`\mathscr{y}_{k,i}` (`main.tex:581`). -/
@[expose] def observationMatrix {m n : ℕ} (yData : Fin m → Fin n → ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  fun k i ↦ yData i k

@[simp]
theorem observationMatrix_apply {m n : ℕ} (yData : Fin m → Fin n → ℝ)
    (k : Fin n) (i : Fin m) :
    observationMatrix yData k i = yData i k := rfl

/-- Observation design matrix `H \in \mathbb{R}^{n \times (M \cdot m)}` formed by horizontally
concatenating the `n × m` model output blocks for nodes `nodes 0, ..., nodes (M - 1)`
(`main.tex:581`). -/
@[expose] def designMatrixH {Q : Type*} {m n M : ℕ} (hOut : Fin m → Fin n → Q → ℝ)
    (nodes : Fin M → Q) : Matrix (Fin n) (Fin M × Fin m) ℝ :=
  fun k ji ↦ hOut ji.2 k (nodes ji.1)

@[simp]
theorem designMatrixH_apply {Q : Type*} {m n M : ℕ} (hOut : Fin m → Fin n → Q → ℝ)
    (nodes : Fin M → Q) (k : Fin n) (ji : Fin M × Fin m) :
    designMatrixH hOut nodes k ji = hOut ji.2 k (nodes ji.1) := rfl

/-- Block-diagonal weight matrix `D_p \in \mathbb{R}^{(M \cdot m) \times m}` stacking
`diag(p_1), ..., diag(p_M)` vertically (`main.tex:581`). -/
@[expose] def weightBlockMatrixD {m M : ℕ} (w : Fin M → ℝ≥0) :
    Matrix (Fin M × Fin m) (Fin m) ℝ :=
  fun ji i' ↦ if ji.2 = i' then (w ji.1 : ℝ) else 0

@[simp]
theorem weightBlockMatrixD_apply {m M : ℕ} (w : Fin M → ℝ≥0)
    (ji : Fin M × Fin m) (i' : Fin m) :
    weightBlockMatrixD w ji i' = if ji.2 = i' then (w ji.1 : ℝ) else 0 := rfl

/-- Square of the Frobenius norm of a real matrix equals the sum of its squared entries. -/
theorem frobenius_norm_sq {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℝ) :
    (@norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm A) ^ 2 =
      ∑ i : Fin r, ∑ j : Fin c, (A i j) ^ 2 := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := Fin r) (n := Fin c) (α := ℝ)
  rw [Matrix.frobenius_norm_def A]
  have hnn : 0 ≤ ∑ i : Fin r, ∑ j : Fin c, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  simp [Real.norm_eq_abs, sq_abs]

/-- **Proposition 4.3 (`main.tex:574–580`)**: Evaluating the discrete least-squares objective
`J_{n,m}^N(y; P)` at `P = \sum_{j=1}^M p_j \delta_{q_j}` equals the squared Frobenius norm
`‖Y - H D_p‖_F^2`. -/
theorem approxLoss_eq_frobenius_norm_sq {Q : Type*} [MeasurableSpace Q]
    [MeasurableSingletonClass Q] {m n M : ℕ}
    (yData : Fin m → Fin n → ℝ)
    (hOut : Fin m → Fin n → Q → ℝ)
    (hOut_meas : ∀ i k, Measurable (hOut i k))
    (nodes : Fin M → Q) (w : Fin M → ℝ≥0) (hw : ∑ j, w j = 1) :
    uniformGridLoss yData (fun i k P ↦ expectedOutput (hOut i k) P)
      (finiteDiracProb nodes w hw) =
      (@norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm
        (observationMatrix yData - designMatrixH hOut nodes * weightBlockMatrixD w)) ^ 2 := by
  rw [frobenius_norm_sq, Finset.sum_comm, uniformGridLoss_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  simp only [Matrix.sub_apply, observationMatrix_apply, Matrix.mul_apply, designMatrixH_apply,
    weightBlockMatrixD_apply, expectedOutput_apply]
  rw [integral_finiteDiracProb nodes w hw (hOut_meas i k), Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro i' _ hi'
    simp [hi']
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Equivalence between simplex minimization over `\mathcal{P}_M(Q)` and Frobenius minimization
over `\widetilde{\mathbb{R}^M}` (`main.tex:574–580`). -/
theorem isMinOn_simplexMeasures_iff_isMinOn_probSimplex {Q : Type*} [MeasurableSpace Q]
    [MeasurableSingletonClass Q] {m n M : ℕ}
    (qSeq : ℕ → Q) (yData : Fin m → Fin n → ℝ)
    (hOut : Fin m → Fin n → Q → ℝ)
    (hOut_meas : ∀ i k, Measurable (hOut i k))
    (w : Fin M → ℝ≥0) (hw : ∑ j, w j = 1) :
    IsMinOn (uniformGridLoss yData (fun i k P ↦ expectedOutput (hOut i k) P))
      (simplexMeasures qSeq M)
      (finiteDiracProb (fun j : Fin M ↦ qSeq j.val) w hw) ↔
      IsMinOn (fun v : Fin M → ℝ≥0 ↦
        (@norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm
          (observationMatrix yData -
            designMatrixH hOut (fun j : Fin M ↦ qSeq j.val) * weightBlockMatrixD v)) ^ 2)
        (probSimplex M) w := by
  constructor
  · intro hmin v hv
    have hv_sum : ∑ j, v j = 1 := (mem_probSimplex_iff v).mp hv
    have hmem :
        finiteDiracProb (fun j : Fin M ↦ qSeq j.val) v hv_sum ∈ simplexMeasures qSeq M := by
      rw [mem_simplexMeasures_iff]
      exact ⟨v, hv_sum, rfl⟩
    have hle :
        uniformGridLoss yData (fun i k P ↦ expectedOutput (hOut i k) P)
            (finiteDiracProb (fun j : Fin M ↦ qSeq j.val) w hw) ≤
          uniformGridLoss yData (fun i k P ↦ expectedOutput (hOut i k) P)
            (finiteDiracProb (fun j : Fin M ↦ qSeq j.val) v hv_sum) := hmin hmem
    rwa [approxLoss_eq_frobenius_norm_sq yData hOut hOut_meas _ w hw,
      approxLoss_eq_frobenius_norm_sq yData hOut hOut_meas _ v hv_sum] at hle
  · intro hmin P hP
    rw [mem_simplexMeasures_iff] at hP
    rcases hP with ⟨v, hv, rfl⟩
    have hle :
        (@norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm
            (observationMatrix yData -
              designMatrixH hOut (fun j : Fin M ↦ qSeq j.val) * weightBlockMatrixD w)) ^ 2 ≤
          (@norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm
            (observationMatrix yData -
              designMatrixH hOut (fun j : Fin M ↦ qSeq j.val) * weightBlockMatrixD v)) ^ 2 :=
      hmin ((mem_probSimplex_iff v).mpr hv)
    rwa [← approxLoss_eq_frobenius_norm_sq yData hOut hOut_meas _ w hw,
      ← approxLoss_eq_frobenius_norm_sq yData hOut hOut_meas _ v hv] at hle

end EuclideanMatrixReduction

section RegularizedGridOptimization

/-- 2D tensor-grid probability simplex
`\{p \in \mathbb{R}_{\ge 0}^{M_1 \times M_2} \mid \sum_{j_1,j_2} p_{j_1,j_2} = 1\}`
(`main.tex:724`). -/
@[expose] def probSimplex2D (M₁ M₂ : ℕ) : Set (Fin M₁ × Fin M₂ → ℝ≥0) :=
  {p | ∑ j, p j = 1}

@[simp]
theorem mem_probSimplex2D_iff {M₁ M₂ : ℕ} (p : Fin M₁ × Fin M₂ → ℝ≥0) :
    p ∈ probSimplex2D M₁ M₂ ↔ ∑ j, p j = 1 :=
  Iff.rfl

/-- Tikhonov-regularized 2D grid least-squares objective (`main.tex:724`):
`‖Y - H D_p‖_F^2 + w₁ ∑ |p_{j₁+1,j₂} - p_{j₁,j₂}|^2 + w₂ ∑ |p_{j₁,j₂+1} - p_{j₁,j₂}|^2`. -/
@[expose] def regularizedGridObjective {m n M₁ M₂ : ℕ}
    (yMat : Matrix (Fin n) (Fin m) ℝ)
    (H : Matrix (Fin n) (Fin (M₁ * M₂) × Fin m) ℝ)
    (w₁ w₂ : ℝ) (p : Fin M₁ × Fin M₂ → ℝ≥0) : ℝ :=
  (@norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm
    (yMat - H * weightBlockMatrixD (p ∘ finProdFinEquiv.symm))) ^ 2 +
  w₁ * ∑ j₁ : Fin (M₁ - 1), ∑ j₂ : Fin M₂,
    |(p (⟨j₁.val + 1, by omega⟩, j₂) : ℝ) - (p (⟨j₁.val, by omega⟩, j₂) : ℝ)| ^ 2 +
  w₂ * ∑ j₁ : Fin M₁, ∑ j₂ : Fin (M₂ - 1),
    |(p (j₁, ⟨j₂.val + 1, by omega⟩) : ℝ) - (p (j₁, ⟨j₂.val, by omega⟩) : ℝ)| ^ 2

/-- Nonnegativity of the regularized 2D grid objective when `w₁, w₂ ≥ 0`. -/
theorem regularizedGridObjective_nonneg {m n M₁ M₂ : ℕ}
    (yMat : Matrix (Fin n) (Fin m) ℝ)
    (H : Matrix (Fin n) (Fin (M₁ * M₂) × Fin m) ℝ)
    {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (p : Fin M₁ × Fin M₂ → ℝ≥0) :
    0 ≤ regularizedGridObjective yMat H w₁ w₂ p := by
  unfold regularizedGridObjective
  have h0 : 0 ≤ (@norm _ Matrix.frobeniusSeminormedAddCommGroup.toNorm
      (yMat - H * weightBlockMatrixD (p ∘ finProdFinEquiv.symm))) ^ 2 := sq_nonneg _
  have h1 : 0 ≤ w₁ * ∑ j₁ : Fin (M₁ - 1), ∑ j₂ : Fin M₂,
      |(p (⟨j₁.val + 1, by omega⟩, j₂) : ℝ) - (p (⟨j₁.val, by omega⟩, j₂) : ℝ)| ^ 2 :=
    mul_nonneg hw₁ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2 : 0 ≤ w₂ * ∑ j₁ : Fin M₁, ∑ j₂ : Fin (M₂ - 1),
      |(p (j₁, ⟨j₂.val + 1, by omega⟩) : ℝ) - (p (j₁, ⟨j₂.val, by omega⟩) : ℝ)| ^ 2 :=
    mul_nonneg hw₂ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- **Existence of regularized 2D grid simplex minimizer (`main.tex:724`)**:
On a 2D tensor grid `Fin M₁ × Fin M₂` (`M₁ ≥ 1, M₂ ≥ 1`) with regularization weights
`w₁, w₂ ≥ 0`, there exists a real simplex minimizer `p_hat ∈ probSimplex2D M₁ M₂` of the
Tikhonov-regularized objective achieving nonnegative minimum value. -/
theorem exists_regularized_simplex_minimizer {m n M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (yMat : Matrix (Fin n) (Fin m) ℝ)
    (H : Matrix (Fin n) (Fin (M₁ * M₂) × Fin m) ℝ)
    {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) :
    ∃ p_hat ∈ probSimplex2D M₁ M₂,
      IsMinOn (regularizedGridObjective yMat H w₁ w₂) (probSimplex2D M₁ M₂) p_hat ∧
      0 ≤ regularizedGridObjective yMat H w₁ w₂ p_hat := by
  have hne : (probSimplex2D M₁ M₂).Nonempty := by
    let p₀ : Fin M₁ × Fin M₂ → ℝ≥0 := fun j ↦ if j = (0, 0) then 1 else 0
    refine ⟨p₀, ?_⟩
    simp [probSimplex2D, p₀]
  have hcomp : IsCompact (probSimplex2D M₁ M₂) := by
    let box : Set (Fin M₁ × Fin M₂ → ℝ≥0) := univ.pi fun _ ↦ Icc (0 : ℝ≥0) 1
    have hbox_comp : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hsub : probSimplex2D M₁ M₂ ⊆ box := by
      intro p hp j _
      refine ⟨zero_le, ?_⟩
      have hsum : ∑ i, p i = 1 := hp
      exact (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ j)).trans hsum.le
    have hclosed : IsClosed (probSimplex2D M₁ M₂) :=
      isClosed_eq (by fun_prop) continuous_const
    exact hbox_comp.of_isClosed_subset hclosed hsub
  have hcont : Continuous (regularizedGridObjective yMat H w₁ w₂) := by
    have heq : regularizedGridObjective yMat H w₁ w₂ = fun p ↦
        (∑ r : Fin n, ∑ c : Fin m,
          (yMat r c - ∑ j : Fin (M₁ * M₂),
            H r (j, c) * (p (finProdFinEquiv.symm j) : ℝ)) ^ 2) +
        w₁ * ∑ j₁ : Fin (M₁ - 1), ∑ j₂ : Fin M₂,
          |(p (⟨j₁.val + 1, by omega⟩, j₂) : ℝ) - (p (⟨j₁.val, by omega⟩, j₂) : ℝ)| ^ 2 +
        w₂ * ∑ j₁ : Fin M₁, ∑ j₂ : Fin (M₂ - 1),
          |(p (j₁, ⟨j₂.val + 1, by omega⟩) : ℝ) - (p (j₁, ⟨j₂.val, by omega⟩) : ℝ)| ^ 2 := by
      ext p
      unfold regularizedGridObjective
      rw [frobenius_norm_sq]
      congr 2
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      have hmul :
          (yMat - H * weightBlockMatrixD (p ∘ finProdFinEquiv.symm) :
            Matrix (Fin n) (Fin m) ℝ) r c =
            yMat r c - ∑ j : Fin (M₁ * M₂),
              H r (j, c) * (p (finProdFinEquiv.symm j) : ℝ) := by
        simp only [Matrix.sub_apply, Matrix.mul_apply, weightBlockMatrixD_apply,
          Function.comp_apply, Fintype.sum_prod_type]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single c]
        · simp
        · intro i' _ hi'
          simp [hi']
        · intro hc
          exact absurd (Finset.mem_univ c) hc
      rw [hmul]
    rw [heq]
    fun_prop
  obtain ⟨p_hat, hp_mem, hp_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  exact ⟨p_hat, hp_mem, hp_min, regularizedGridObjective_nonneg yMat H hw₁ hw₂ p_hat⟩

end RegularizedGridOptimization

section RationalWeightCounterexample

/-- Rational-weight finite Dirac simplex `\mathcal{P}_M(Q) \cap \tilde{\mathcal{P}}_d(Q)`
as literally written in `main.tex:244, 530` (`p_j ∈ [0, 1] ∩ ℚ`). -/
@[expose] def rationalSimplexMeasures {Q : Type*} [MeasurableSpace Q] (qSeq : ℕ → Q) (M : ℕ) :
    Set (LevyProkhorov (ProbabilityMeasure Q)) :=
  {P | ∃ (w : Fin M → ℚ) (hw0 : ∀ j, 0 ≤ w j), (∑ j, w j = 1) ∧
    ∃ hw_nn : ∑ j, (⟨(w j : ℝ), Rat.cast_nonneg.2 (hw0 j)⟩ : ℝ≥0) = 1,
      P = finiteDiracProb (fun j : Fin M ↦ qSeq j.val)
        (fun j ↦ (⟨(w j : ℝ), Rat.cast_nonneg.2 (hw0 j)⟩ : ℝ≥0))
        hw_nn}

@[simp]
theorem mem_rationalSimplexMeasures_iff {Q : Type*} [MeasurableSpace Q]
    (qSeq : ℕ → Q) (M : ℕ) (P : LevyProkhorov (ProbabilityMeasure Q)) :
    P ∈ rationalSimplexMeasures qSeq M ↔
      ∃ (w : Fin M → ℚ) (hw0 : ∀ j, 0 ≤ w j), (∑ j, w j = 1) ∧
        ∃ hw_nn : ∑ j, (⟨(w j : ℝ), Rat.cast_nonneg.2 (hw0 j)⟩ : ℝ≥0) = 1,
          P = finiteDiracProb (fun j : Fin M ↦ qSeq j.val)
            (fun j ↦ (⟨(w j : ℝ), Rat.cast_nonneg.2 (hw0 j)⟩ : ℝ≥0))
            hw_nn :=
  Iff.rfl

/-- Enumerating `Bool` as `false, true, true, ...` (dense in `Bool`). -/
@[expose] def counterexampleQSeq : ℕ → Bool
  | 0 => false
  | _ + 1 => true

/-- Forward output `h(false) = (1, 0)`, `h(true) = (0, 1)` on `Q = Bool`, `m = 1`, `n = 2`. -/
@[expose] def counterexampleHOut : Fin 1 → Fin 2 → Bool → ℝ
  | _, ⟨0, _⟩, false => 1
  | _, ⟨0, _⟩, true => 0
  | _, ⟨1, _⟩, false => 0
  | _, ⟨1, _⟩, true => 1

/-- Expected output `\bar{y}_{k,0}(P) = \int h_k \, dP` for the counterexample model. -/
@[expose] def counterexampleYBar : Fin 1 → Fin 2 → LevyProkhorov (ProbabilityMeasure Bool) → ℝ :=
  fun i k P ↦ expectedOutput (counterexampleHOut i k) P

/-- Target observations `y = (1 / √2, 1 - 1 / √2)` whose unique minimizer has irrational
weight `p₀ = 1 / √2 ∉ ℚ`. -/
@[expose] def counterexampleYData : Fin 1 → Fin 2 → ℝ
  | _, ⟨0, _⟩ => 1 / Real.sqrt 2
  | _, ⟨1, _⟩ => 1 - 1 / Real.sqrt 2

private lemma counterexample_loss_formula (w : Fin 2 → ℝ≥0) (hw : ∑ j, w j = 1) :
    uniformGridLoss counterexampleYData counterexampleYBar
      (finiteDiracProb (fun j : Fin 2 ↦ counterexampleQSeq j.val) w hw) =
      2 * ((w 0 : ℝ) - 1 / Real.sqrt 2) ^ 2 := by
  have hw_sum : (w 0 : ℝ) + (w 1 : ℝ) = 1 := by
    have : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using hw
    exact_mod_cast this
  have hy0 :
      counterexampleYBar 0 0
        (finiteDiracProb (fun j : Fin 2 ↦ counterexampleQSeq j.val) w hw) = (w 0 : ℝ) := by
    change expectedOutput (counterexampleHOut 0 0)
        (finiteDiracProb (fun j : Fin 2 ↦ counterexampleQSeq j.val) w hw) = (w 0 : ℝ)
    rw [expectedOutput_apply, integral_finiteDiracProb _ w hw (Measurable.of_discrete)]
    simp [Fin.sum_univ_two, counterexampleQSeq, counterexampleHOut]
  have hy1 :
      counterexampleYBar 0 1
        (finiteDiracProb (fun j : Fin 2 ↦ counterexampleQSeq j.val) w hw) = (w 1 : ℝ) := by
    change expectedOutput (counterexampleHOut 0 1)
        (finiteDiracProb (fun j : Fin 2 ↦ counterexampleQSeq j.val) w hw) = (w 1 : ℝ)
    rw [expectedOutput_apply, integral_finiteDiracProb _ w hw (Measurable.of_discrete)]
    simp [Fin.sum_univ_two, counterexampleQSeq, counterexampleHOut]
  rw [uniformGridLoss_apply, Fin.sum_univ_one, Fin.sum_univ_two, hy0, hy1]
  have hd0 : counterexampleYData 0 0 = 1 / Real.sqrt 2 := rfl
  have hd1 : counterexampleYData 0 1 = 1 - 1 / Real.sqrt 2 := rfl
  rw [hd0, hd1]
  have hw1 : (w 1 : ℝ) = 1 - (w 0 : ℝ) := by linarith
  rw [hw1]
  ring

private lemma irrational_inv_sqrt_two : Irrational (1 / Real.sqrt 2) := by
  rintro ⟨q, hq⟩
  apply irrational_sqrt_two
  refine ⟨q⁻¹, ?_⟩
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hq_ne : (q : ℝ) ≠ 0 := by
    intro h0
    rw [h0] at hq
    exact one_div_ne_zero hsqrt_ne hq.symm
  push_cast
  have hq_eq : (q : ℝ) = (Real.sqrt 2)⁻¹ := by simpa [one_div] using hq
  rw [hq_eq, inv_inv]

/-- **Counterexample (`main.tex:244, 530` erratum)**: On the compact separable parameter space
`Q = Bool` with `M = 2` nodes (`false`, `true`), the real-weight simplex `\mathcal{P}_2(Q)`
admits a unique minimizer attaining `J = 0` at weight `p₀ = 1 / √2`. -/
theorem exists_real_simplex_minimizer_counterexample :
    ∃ P ∈ simplexMeasures counterexampleQSeq 2,
      IsMinOn (uniformGridLoss counterexampleYData counterexampleYBar)
        (simplexMeasures counterexampleQSeq 2) P := by
  have hsqrt_gt_one : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hα_pos : 0 < 1 / Real.sqrt 2 := by positivity
  have hα_lt_one : 1 / Real.sqrt 2 < 1 := (div_lt_one (by positivity)).2 hsqrt_gt_one
  let w : Fin 2 → ℝ≥0 :=
    ![⟨1 / Real.sqrt 2, hα_pos.le⟩, ⟨1 - 1 / Real.sqrt 2, sub_nonneg.2 hα_lt_one.le⟩]
  have hw : ∑ j, w j = 1 := by
    rw [← NNReal.coe_inj, Fin.sum_univ_two, NNReal.coe_add, NNReal.coe_one]
    have h0 : (w 0 : ℝ) = 1 / Real.sqrt 2 := rfl
    have h1 : (w 1 : ℝ) = 1 - 1 / Real.sqrt 2 := rfl
    rw [h0, h1]
    ring
  refine ⟨finiteDiracProb (fun j : Fin 2 ↦ counterexampleQSeq j.val) w hw, ?_, ?_⟩
  · rw [mem_simplexMeasures_iff]
    exact ⟨w, hw, rfl⟩
  · intro P' hP'
    rw [mem_simplexMeasures_iff] at hP'
    rcases hP' with ⟨v, hv, rfl⟩
    change uniformGridLoss counterexampleYData counterexampleYBar
        (finiteDiracProb (fun j : Fin 2 ↦ counterexampleQSeq j.val) w hw) ≤
      uniformGridLoss counterexampleYData counterexampleYBar
        (finiteDiracProb (fun j : Fin 2 ↦ counterexampleQSeq j.val) v hv)
    rw [counterexample_loss_formula w hw, counterexample_loss_formula v hv]
    have hw0 : (w 0 : ℝ) = 1 / Real.sqrt 2 := rfl
    rw [hw0, sub_self]
    norm_num
    positivity

/-- **Counterexample (`main.tex:244, 530` erratum)**: If `\mathcal{P}_M(Q)` is restricted to
rational weights `p_j ∈ [0, 1] ∩ ℚ` as written in `main.tex:244, 530`, no minimizer exists on
`rationalSimplexMeasures counterexampleQSeq 2` because the unique real minimizer has irrational
weight `p₀ = 1 / √2 ∉ ℚ`. -/
theorem not_exists_rational_simplex_minimizer :
    ¬ ∃ P ∈ rationalSimplexMeasures counterexampleQSeq 2,
      IsMinOn (uniformGridLoss counterexampleYData counterexampleYBar)
        (rationalSimplexMeasures counterexampleQSeq 2) P := by
  rintro ⟨P, hP, hmin⟩
  rw [mem_rationalSimplexMeasures_iff] at hP
  rcases hP with ⟨w, hw0, _, hw_nn, rfl⟩
  set α : ℝ := 1 / Real.sqrt 2
  have hsqrt_gt_one : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_lt_one : α < 1 := (div_lt_one (by positivity)).2 hsqrt_gt_one
  have hne : (w 0 : ℝ) ≠ α := fun h ↦ irrational_inv_sqrt_two ⟨w 0, h⟩
  set δ : ℝ := |(w 0 : ℝ) - α|
  have hδ_pos : 0 < δ := abs_pos.2 (sub_ne_zero.2 hne)
  have hlo_lt_hi : max (0 : ℝ) (α - δ / 2) < min (1 : ℝ) (α + δ / 2) :=
    lt_min (max_lt zero_lt_one (by linarith)) (max_lt (by linarith) (by linarith))
  obtain ⟨r, hr_lo, hr_hi⟩ := exists_rat_btwn hlo_lt_hi
  have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := (le_max_left _ _).trans hr_lo.le
  have hr_le_one : (r : ℝ) ≤ 1 := hr_hi.le.trans (min_le_left _ _)
  let w' : Fin 2 → ℚ := ![r, 1 - r]
  have hw'0 : ∀ j : Fin 2, 0 ≤ w' j := by
    intro j
    fin_cases j
    · exact Rat.cast_nonneg.1 hr_nonneg
    · exact sub_nonneg.2 (Rat.cast_le.1 (by simpa using hr_le_one))
  have hw'1 : ∑ j : Fin 2, w' j = 1 := by
    rw [Fin.sum_univ_two]
    dsimp [w']
    ring
  let w'nn : Fin 2 → ℝ≥0 := fun j ↦ ⟨(w' j : ℝ), Rat.cast_nonneg.2 (hw'0 j)⟩
  have hw'nn : ∑ j : Fin 2, w'nn j = 1 := by
    rw [← NNReal.coe_inj, NNReal.coe_sum]
    change ∑ j : Fin 2, ((w' j : ℚ) : ℝ) = (1 : ℝ)
    exact_mod_cast hw'1
  let P' := finiteDiracProb (fun j : Fin 2 ↦ counterexampleQSeq j.val) w'nn hw'nn
  have hP'_mem : P' ∈ rationalSimplexMeasures counterexampleQSeq 2 := by
    rw [mem_rationalSimplexMeasures_iff]
    exact ⟨w', hw'0, hw'1, hw'nn, rfl⟩
  have hle :
      uniformGridLoss counterexampleYData counterexampleYBar
          (finiteDiracProb (fun j : Fin 2 ↦ counterexampleQSeq j.val)
            (fun j ↦ (⟨(w j : ℝ), Rat.cast_nonneg.2 (hw0 j)⟩ : ℝ≥0)) hw_nn) ≤
        uniformGridLoss counterexampleYData counterexampleYBar
          (finiteDiracProb (fun j : Fin 2 ↦ counterexampleQSeq j.val) w'nn hw'nn) :=
    hmin hP'_mem
  rw [counterexample_loss_formula
    (fun j ↦ (⟨(w j : ℝ), Rat.cast_nonneg.2 (hw0 j)⟩ : ℝ≥0)) hw_nn,
    counterexample_loss_formula w'nn hw'nn] at hle
  have hr_close : |(r : ℝ) - α| < δ := by
    rw [abs_lt]
    have h1 : α - δ / 2 < (r : ℝ) := (le_max_right _ _).trans_lt hr_lo
    have h2 : (r : ℝ) < α + δ / 2 := hr_hi.trans_le (min_le_right _ _)
    constructor <;> linarith
  have hw'0_eq : (w'nn 0 : ℝ) = (r : ℝ) := rfl
  have hw0_eq :
      ((⟨(w 0 : ℝ), Rat.cast_nonneg.2 (hw0 0)⟩ : ℝ≥0) : ℝ) = (w 0 : ℝ) := rfl
  change 2 * (((⟨(w 0 : ℝ), Rat.cast_nonneg.2 (hw0 0)⟩ : ℝ≥0) : ℝ) - α) ^ 2 ≤
      2 * ((w'nn 0 : ℝ) - α) ^ 2 at hle
  rw [hw'0_eq, hw0_eq] at hle
  have hsq_lt : ((r : ℝ) - α) ^ 2 < ((w 0 : ℝ) - α) ^ 2 := by
    rw [← sq_abs ((r : ℝ) - α), ← sq_abs ((w 0 : ℝ) - α)]
    exact sq_lt_sq.2 (by rw [abs_abs, abs_abs]; exact hr_close)
  linarith

end RationalWeightCounterexample

end Papers.arxiv_2304_11806
