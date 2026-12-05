module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anindya Bijoy Das, Aditya Ramamoorthy,
   David J. Love, Christopher G. Brinton, "Distributed Matrix Computations with Low-weight
   Encodings", arXiv:2301.12685 (v1), https://arxiv.org/abs/2301.12685v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Measure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2301_12685.CyclicWindow
public import Papers.arxiv_2301_12685.HeterogeneousMatrixVector
public import Papers.arxiv_2301_12685.MatrixMatrix
public import Papers.arxiv_2301_12685.WorkerClasses

import Papers.arxiv_2301_12685.RandomCoefficients

/-!
# Heterogeneous Low-Weight Distributed Matrix-Matrix Multiplication

This module formalizes Section IV-B and Corollary 3 of Anindya Bijoy Das, Aditya Ramamoorthy,
David J. Love, and Christopher G. Brinton, *"Distributed Matrix Computations with Low-weight
Encodings"* (`arXiv:2301.12685v1`), proved under standard Lean axioms.

## Main declarations

* `heteroMatMatProcessingTime_eq`, `heteroMatMatTotalTasks_eq`: proportional speed/storage time
  invariance `(c * α_A) / (c * β) = α_A / β` and `(c * α_B) / (c * β) = α_B / β`, and total
  virtual task decomposition reducing heterogeneous workers to `n = k_A * k_B + s` weakest-type
  tasks.
* `cor_matmat_hetero_resilience`: universal single-pair `(R_A, R_B)` straggler resilience over any
  infinite field `K` for Corollary 3, covering arbitrary `k_A * k_B`
  surviving tasks, physical stragglers `F` with `∑ i ∈ F, c i ≤ s`, sequential partial-computation
  prefixes `r` with `k_A * k_B ≤ ∑ i, min (r i) (c i)`, and exact worst-case and sequential
  thresholds `k_A * k_B`.
* `cor_matmat_hetero_ae_resilience`, `cor_matmat_hetero_ae_resilience_unitInterval`,
  `cor_matmat_hetero_unitInterval_witness`: almost-sure resilience over `ℝ` under independent
  atomless product measures and an explicit `[0, 1]` uniform product witness showing joint
  non-vacuity of the hypotheses.
* `cor_matmat_hetero_q_div_delta`, `cor_matmat_hetero_ae_q_div_delta`: optimal arbitrary-order and
  sequential-order partial-computation ratios `Q / Δ = 1` and `Q_seq / Δ = 1` (`Δ = k_A * k_B`),
  proved unconditionally over infinite fields and almost surely over `ℝ`.

## Source correspondence

* `\label{sec:hetero_mm}` (Section IV-B) -> `heteroMatMatProcessingTime_eq`,
  `heteroMatMatTotalTasks_eq`, using `heteroTotalTasks`, `heteroActiveTasks`,
  `heteroStragglerTasks`, `heteroWorkerTaskSet`, and `heteroTaskIndex` from
  `Papers.arxiv_2301_12685.HeterogeneousMatrixVector`.
* `\label{cor:matmat}` (Corollary 3) -> `cor_matmat_hetero_resilience`,
  `cor_matmat_hetero_ae_resilience`, `cor_matmat_hetero_ae_resilience_unitInterval`,
  `cor_matmat_hetero_unitInterval_witness`, `cor_matmat_hetero_q_div_delta`,
  `cor_matmat_hetero_ae_q_div_delta`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_12685

open MeasureTheory
open scoped BigOperators

/-! ### Section IV-B: Time Normalization and Corollary 3 -/

/-- Proportional processing time normalization for matrix-matrix workers: a worker with capacity
factor `c` receiving `c * α_A` columns of `A` and `c * α_B` columns of `B` at speed `c * β` has
nonzero effective speed `(c : K) * β ≠ 0` and identical processing times `α_A / β` and `α_B / β`
as a weakest-type node. -/
theorem heteroMatMatProcessingTime_eq {K : Type*} [Field K] {c : ℕ} (hcK : (c : K) ≠ 0)
    {α_A α_B β : K} (hβ : β ≠ 0) :
    (c : K) * β ≠ 0 ∧
      ((c : K) * α_A) / ((c : K) * β) = α_A / β ∧
      ((c : K) * α_B) / ((c : K) * β) = α_B / β :=
  ⟨mul_ne_zero hcK hβ, mul_div_mul_left α_A β hcK, mul_div_mul_left α_B β hcK⟩

private lemma prod_embedding_map_eq (k_A k_B m : ℕ) (e₀ : Fin (k_A * k_B) ↪ Fin m) :
    Finset.univ.map (finProdFinEquiv.toEmbedding.trans e₀) = Finset.univ.map e₀ := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨p, rfl⟩; exact ⟨finProdFinEquiv p, rfl⟩
  · rintro ⟨j, rfl⟩; exact ⟨finProdFinEquiv.symm j, by rw [finProdFinEquiv.apply_symm_apply]⟩

/-- Total virtual task decomposition `heteroTotalTasks c = k_A * k_B + heteroStragglerTasks c
k_bar` when `heteroActiveTasks c k_bar = k_A * k_B`. -/
theorem heteroMatMatTotalTasks_eq {n_bar : ℕ} (c : Fin n_bar → ℕ) (k_bar : ℕ) {k_A k_B : ℕ}
    (h_active : heteroActiveTasks c k_bar = k_A * k_B) :
    heteroTotalTasks c = k_A * k_B + heteroStragglerTasks c k_bar :=
  (heteroTotalTasks_eq_add c k_bar).symm.trans (by rw [h_active])

/-- Universal `(R_A, R_B)` straggler resilience over an infinite field `K` for heterogeneous
matrix-matrix multiplication: reducing `n_bar` heterogeneous workers of
capacities `c : Fin n_bar → ℕ` with `heteroActiveTasks c k_bar = k_A * k_B` and
`s = heteroStragglerTasks c k_bar` to `n = k_A * k_B + s` weakest-type tasks yields low-weight
matrices `(R_A, R_B)` with exact supports achieving full `(assembleBlockCols A)^T *
assembleBlockCols B` recovery from any `k_A * k_B` surviving tasks, from physical stragglers `F` of
total weight `≤ s`, and from any sequential prefix `r` completing `≥ k_A * k_B` tasks, with least
worst-case and sequential recovery thresholds `k_A * k_B`. -/
theorem cor_matmat_hetero_resilience (K : Type*) [Field K] [Infinite K] {n_bar : ℕ}
    (c : Fin n_bar → ℕ) (k_bar : ℕ) {k_A k_B ω_A ω_B : ℕ} [NeZero k_A] [NeZero k_B]
    (h_active : heteroActiveTasks c k_bar = k_A * k_B)
    (hk_AB : k_B ≤ k_A) (hs : heteroStragglerTasks c k_bar ≤ k_A)
    (hω_A_gt : 1 < ω_A) (hω_A_lt : ω_A < k_A) (hω_B_gt : 1 < ω_B) (hω_B_lt : ω_B < k_B)
    (hω_AB : ω_B ≤ ω_A) (hs_ω : heteroStragglerTasks c k_bar < ω_A * ω_B) :
    let s := heteroStragglerTasks c k_bar
    let idx := (heteroTaskIndex c).trans (finCongr (heteroMatMatTotalTasks_eq c k_bar h_active))
    heteroTotalTasks c = k_A * k_B + s ∧
      ∃ (R_A : Matrix (Fin (k_A * k_B + s)) (Fin k_A) K)
        (R_B : Matrix (Fin (k_A * k_B + s)) (Fin k_B) K),
        let M := matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B
        (∀ w u, R_A w u ≠ 0 ↔ u ∈ matMatSupportA k_A k_B s ω_A w) ∧
        (∀ w v, R_B w v ≠ 0 ↔ v ∈ matMatSupportB k_A k_B s ω_B w) ∧
        (∀ w p, M w p ≠ 0 ↔ p ∈ matMatUnknownSupport k_A k_B s ω_A ω_B w) ∧
        (∀ e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s),
          IsUnit (M.submatrix e id).det ∧
          (∀ {t r_A w_B : ℕ} (A : Fin k_A → Matrix (Fin t) (Fin r_A) K)
            (B : Fin k_B → Matrix (Fin t) (Fin w_B) K) (p : Fin k_A × Fin k_B),
            decodeMatMatBlock M e
              (fun q ↦ workerMatMatOutput k_A k_B s ω_A ω_B A B R_A R_B (e q)) p =
              (A p.1).transpose * B p.2) ∧
          (∀ {t r_A w_B : ℕ} (A : Fin k_A → Matrix (Fin t) (Fin r_A) K)
            (B : Fin k_B → Matrix (Fin t) (Fin w_B) K),
            decodeMatMatMatrix M e
              (fun q ↦ workerMatMatOutput k_A k_B s ω_A ω_B A B R_A R_B (e q)) =
              (assembleBlockCols A).transpose * assembleBlockCols B)) ∧
        (∀ F : Finset (Fin n_bar), ∑ i ∈ F, c i ≤ s →
          ∃ e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s),
            (∀ p, e p ∉ (F.biUnion (heteroWorkerTaskSet c)).map
              (finCongr (heteroMatMatTotalTasks_eq c k_bar h_active)).toEmbedding) ∧
            ∀ {t r_A w_B : ℕ} (A : Fin k_A → Matrix (Fin t) (Fin r_A) K)
              (B : Fin k_B → Matrix (Fin t) (Fin w_B) K),
              decodeMatMatMatrix M e
                (fun q ↦ workerMatMatOutput k_A k_B s ω_A ω_B A B R_A R_B (e q)) =
                (assembleBlockCols A).transpose * assembleBlockCols B) ∧
        (∀ r : Fin n_bar → ℕ, k_A * k_B ≤ ∑ i : Fin n_bar, min (r i) (c i) →
          ∃ e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s),
            Finset.univ.map e ⊆ (sequentialTaskSet c r).map idx.toEmbedding ∧
            ∀ {t r_A w_B : ℕ} (A : Fin k_A → Matrix (Fin t) (Fin r_A) K)
              (B : Fin k_B → Matrix (Fin t) (Fin w_B) K),
              decodeMatMatMatrix M e
                (fun q ↦ workerMatMatOutput k_A k_B s ω_A ω_B A B R_A R_B (e q)) =
                (assembleBlockCols A).transpose * assembleBlockCols B) ∧
        IsLeast {q : ℕ | GuaranteesTaskRecovery M q} (k_A * k_B) ∧
        IsLeast {q : ℕ | GuaranteesSequentialTaskRecovery c (M.submatrix idx id) q}
          (k_A * k_B) := by
  dsimp only
  set s := heteroStragglerTasks c k_bar
  let htot := heteroMatMatTotalTasks_eq c k_bar h_active
  let idx := (heteroTaskIndex c).trans (finCongr htot)
  obtain ⟨R_A, R_B, hA, hB, hM, hall, hleast⟩ := thm_matmat_exists_universal_encoding K
    hk_AB hs hω_A_gt hω_A_lt hω_B_gt hω_B_lt hω_AB hs_ω
  have hseq : IsLeast {q : ℕ | GuaranteesSequentialTaskRecovery c
      ((matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B).submatrix idx id) q} (k_A * k_B) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using
      isLeast_guaranteesSequentialTaskRecovery idx
        (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact Nat.le_add_right _ _)
        (fun e ↦ (hall e).1)
  refine ⟨htot, R_A, R_B, hA, hB, hM, hall, ?_, ?_, hleast, hseq⟩
  · intro F hF
    obtain ⟨e₀, he₀⟩ :=
      exists_surviving_embedding_of_physical_stragglers c k_bar (k_A * k_B) s h_active rfl F hF
    let e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s) := finProdFinEquiv.toEmbedding.trans e₀
    refine ⟨e, fun p hp ↦ ?_, fun A B ↦ (hall e).2.2 A B⟩
    exact he₀ (finProdFinEquiv p) (by simpa [e] using hp)
  · intro r hr
    obtain ⟨S, e₀, -, hS_sub, -, he_map⟩ :=
      exists_surviving_embedding_of_sequential c k_bar (k_A * k_B) s h_active rfl r hr
    let e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s) := finProdFinEquiv.toEmbedding.trans e₀
    have hsub : Finset.univ.map e ⊆ (sequentialTaskSet c r).map idx.toEmbedding := by
      intro x hx
      dsimp only [e] at hx
      rw [prod_embedding_map_eq, he_map, Finset.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩
      rw [Finset.mem_map] at hy
      rcases hy with ⟨p, hp, rfl⟩
      exact Finset.mem_map.mpr ⟨p, hS_sub hp, Fin.ext rfl⟩
    exact ⟨e, hsub, fun A B ↦ (hall e).2.2 A B⟩

/-- Almost-sure simultaneous task-straggler resilience over `ℝ` for the heterogeneous
matrix-matrix task reduction under independent atomless distributions on `(R_A, R_B)`. -/
theorem cor_matmat_hetero_ae_resilience {n_bar : ℕ} (c : Fin n_bar → ℕ) (k_bar : ℕ)
    {k_A k_B ω_A ω_B : ℕ} [NeZero k_A] [NeZero k_B]
    (h_active : heteroActiveTasks c k_bar = k_A * k_B)
    (hk_AB : k_B ≤ k_A) (hs : heteroStragglerTasks c k_bar ≤ k_A)
    (hω_A_gt : 1 < ω_A) (hω_A_lt : ω_A < k_A) (hω_B_gt : 1 < ω_B) (hω_B_lt : ω_B < k_B)
    (hω_AB : ω_B ≤ ω_A) (hs_ω : heteroStragglerTasks c k_bar < ω_A * ω_B)
    (μA : Fin (k_A * k_B + heteroStragglerTasks c k_bar) × Fin k_A → MeasureTheory.Measure ℝ)
    (μB : Fin (k_A * k_B + heteroStragglerTasks c k_bar) × Fin k_B → MeasureTheory.Measure ℝ)
    [∀ i, MeasureTheory.IsProbabilityMeasure (μA i)]
    [∀ i, MeasureTheory.NullSingletonClass (μA i)]
    [∀ j, MeasureTheory.IsProbabilityMeasure (μB j)]
    [∀ j, MeasureTheory.NullSingletonClass (μB j)] :
    let s := heteroStragglerTasks c k_bar
    let idx := (heteroTaskIndex c).trans (finCongr (heteroMatMatTotalTasks_eq c k_bar h_active))
    heteroTotalTasks c = k_A * k_B + s ∧
      ∀ᵐ r ∂((MeasureTheory.Measure.pi μA).prod (MeasureTheory.Measure.pi μB)),
        let R_A := Matrix.of fun w u ↦ r.1 (w, u)
        let R_B := Matrix.of fun w v ↦ r.2 (w, v)
        let M := matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B
        (∀ e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s),
          IsUnit (M.submatrix e id).det ∧
          (∀ {t r_A w_B : ℕ} (A : Fin k_A → Matrix (Fin t) (Fin r_A) ℝ)
            (B : Fin k_B → Matrix (Fin t) (Fin w_B) ℝ) (p : Fin k_A × Fin k_B),
            decodeMatMatBlock M e
              (fun q ↦ workerMatMatOutput k_A k_B s ω_A ω_B A B R_A R_B (e q)) p =
              (A p.1).transpose * B p.2) ∧
          (∀ {t r_A w_B : ℕ} (A : Fin k_A → Matrix (Fin t) (Fin r_A) ℝ)
            (B : Fin k_B → Matrix (Fin t) (Fin w_B) ℝ),
            decodeMatMatMatrix M e
              (fun q ↦ workerMatMatOutput k_A k_B s ω_A ω_B A B R_A R_B (e q)) =
              (assembleBlockCols A).transpose * assembleBlockCols B)) ∧
        IsLeast {q : ℕ | GuaranteesTaskRecovery M q} (k_A * k_B) ∧
        IsLeast {q : ℕ | GuaranteesSequentialTaskRecovery c (M.submatrix idx id) q} (k_A * k_B) ∧
        (∀ w p, M w p ≠ 0 ↔ p ∈ matMatUnknownSupport k_A k_B s ω_A ω_B w) := by
  dsimp only
  have htot := heteroMatMatTotalTasks_eq c k_bar h_active
  refine ⟨htot, ?_⟩
  filter_upwards [thm_matmat_ae_straggler_resilience
    hk_AB hs hω_A_gt hω_A_lt hω_B_gt hω_B_lt hω_AB hs_ω μA μB] with r hr
  dsimp only at hr ⊢
  have hseq : IsLeast {q : ℕ | GuaranteesSequentialTaskRecovery c
      ((matMatSystemMatrix k_A k_B (heteroStragglerTasks c k_bar) ω_A ω_B
        (Matrix.of fun w u ↦ r.1 (w, u)) (Matrix.of fun w v ↦ r.2 (w, v))).submatrix
          ((heteroTaskIndex c).trans (finCongr htot)) id) q} (k_A * k_B) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using isLeast_guaranteesSequentialTaskRecovery
      ((heteroTaskIndex c).trans (finCongr htot))
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact Nat.le_add_right _ _)
      (fun e ↦ (hr.1 e).1)
  exact ⟨hr.1, hr.2.1, hseq, hr.2.2⟩

/-- Almost-sure heterogeneous matrix-matrix resilience under i.i.d. uniform `[0, 1]` draws on
`(R_A, R_B)`, jointly with all entries lying in `[0, 1]`, task-count decomposition, and
sequential recovery threshold `k_A * k_B`. -/
theorem cor_matmat_hetero_ae_resilience_unitInterval {n_bar : ℕ} (c : Fin n_bar → ℕ) (k_bar : ℕ)
    {k_A k_B ω_A ω_B : ℕ} [NeZero k_A] [NeZero k_B]
    (h_active : heteroActiveTasks c k_bar = k_A * k_B)
    (hk_AB : k_B ≤ k_A) (hs : heteroStragglerTasks c k_bar ≤ k_A)
    (hω_A_gt : 1 < ω_A) (hω_A_lt : ω_A < k_A) (hω_B_gt : 1 < ω_B) (hω_B_lt : ω_B < k_B)
    (hω_AB : ω_B ≤ ω_A) (hs_ω : heteroStragglerTasks c k_bar < ω_A * ω_B) :
    let s := heteroStragglerTasks c k_bar
    let idx := (heteroTaskIndex c).trans (finCongr (heteroMatMatTotalTasks_eq c k_bar h_active))
    heteroTotalTasks c = k_A * k_B + s ∧
      ∀ᵐ r ∂((Measure.pi fun _ : Fin (k_A * k_B + s) × Fin k_A ↦
          ProbabilityTheory.unitUniformMeasure).prod
          (Measure.pi fun _ : Fin (k_A * k_B + s) × Fin k_B ↦
            ProbabilityTheory.unitUniformMeasure)),
        let M := matMatSystemMatrix k_A k_B s ω_A ω_B
          (Matrix.of fun w u ↦ r.1 (w, u)) (Matrix.of fun w v ↦ r.2 (w, v))
        (∀ p, r.1 p ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ q, r.2 q ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s), IsUnit (M.submatrix e id).det) ∧
        IsLeast {q : ℕ | GuaranteesTaskRecovery M q} (k_A * k_B) ∧
        IsLeast {q : ℕ | GuaranteesSequentialTaskRecovery c (M.submatrix idx id) q} (k_A * k_B) ∧
        (∀ w p, M w p ≠ 0 ↔ p ∈ matMatUnknownSupport k_A k_B s ω_A ω_B w) := by
  dsimp only
  have htot := heteroMatMatTotalTasks_eq c k_bar h_active
  refine ⟨htot, ?_⟩
  filter_upwards [thm_matmat_ae_straggler_resilience_unitInterval
    hk_AB hs hω_A_gt hω_A_lt hω_B_gt hω_B_lt hω_AB hs_ω] with r hr
  have hseq : IsLeast {q : ℕ | GuaranteesSequentialTaskRecovery c
      ((matMatSystemMatrix k_A k_B (heteroStragglerTasks c k_bar) ω_A ω_B
        (Matrix.of fun w u ↦ r.1 (w, u)) (Matrix.of fun w v ↦ r.2 (w, v))).submatrix
          ((heteroTaskIndex c).trans (finCongr htot)) id) q} (k_A * k_B) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using isLeast_guaranteesSequentialTaskRecovery
      ((heteroTaskIndex c).trans (finCongr htot))
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact Nat.le_add_right _ _)
      (fun e ↦ (hr.2.2.1 e).1)
  exact ⟨hr.1, hr.2.1, fun e ↦ (hr.2.2.1 e).1, hr.2.2.2.1, hseq, hr.2.2.2.2⟩

/-- Explicit `[0, 1]` product witness extracted from
`cor_matmat_hetero_ae_resilience_unitInterval`, showing joint non-vacuity of the heterogeneous
matrix-matrix probabilistic resilience hypotheses. -/
theorem cor_matmat_hetero_unitInterval_witness {n_bar : ℕ} (c : Fin n_bar → ℕ) (k_bar : ℕ)
    {k_A k_B ω_A ω_B : ℕ} [NeZero k_A] [NeZero k_B]
    (h_active : heteroActiveTasks c k_bar = k_A * k_B) (hk_AB : k_B ≤ k_A)
    (hs : heteroStragglerTasks c k_bar ≤ k_A) (hω_A_gt : 1 < ω_A) (hω_A_lt : ω_A < k_A)
    (hω_B_gt : 1 < ω_B) (hω_B_lt : ω_B < k_B) (hω_AB : ω_B ≤ ω_A)
    (hs_ω : heteroStragglerTasks c k_bar < ω_A * ω_B) :
    let s := heteroStragglerTasks c k_bar
    let idx := (heteroTaskIndex c).trans (finCongr (heteroMatMatTotalTasks_eq c k_bar h_active))
    heteroTotalTasks c = k_A * k_B + s ∧
      ∃ r : (Fin (k_A * k_B + s) × Fin k_A → ℝ) × (Fin (k_A * k_B + s) × Fin k_B → ℝ),
        let M := matMatSystemMatrix k_A k_B s ω_A ω_B
          (Matrix.of fun w u ↦ r.1 (w, u)) (Matrix.of fun w v ↦ r.2 (w, v))
        (∀ p, r.1 p ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ q, r.2 q ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ e : (Fin k_A × Fin k_B) ↪ Fin (k_A * k_B + s), IsUnit (M.submatrix e id).det) ∧
        IsLeast {q : ℕ | GuaranteesTaskRecovery M q} (k_A * k_B) ∧
        IsLeast {q : ℕ | GuaranteesSequentialTaskRecovery c (M.submatrix idx id) q} (k_A * k_B) ∧
        (∀ w p, M w p ≠ 0 ↔ p ∈ matMatUnknownSupport k_A k_B s ω_A ω_B w) := by
  have hae := cor_matmat_hetero_ae_resilience_unitInterval c k_bar h_active hk_AB hs
    hω_A_gt hω_A_lt hω_B_gt hω_B_lt hω_AB hs_ω
  exact ⟨hae.1, hae.2.exists⟩

/-- Optimal arbitrary-order and sequential-order partial-computation ratios `Q / Δ = 1` and
`Q_seq / Δ = 1` over any infinite field `K` for the heterogeneous matrix-matrix task system
(`Δ = k_A * k_B`). -/
theorem cor_matmat_hetero_q_div_delta (K : Type*) [Field K] [Infinite K] {n_bar : ℕ}
    (c : Fin n_bar → ℕ) (k_bar : ℕ) {k_A k_B ω_A ω_B : ℕ} [NeZero k_A] [NeZero k_B]
    (h_active : heteroActiveTasks c k_bar = k_A * k_B) (hk_AB : k_B ≤ k_A)
    (hs : heteroStragglerTasks c k_bar ≤ k_A) (hω_A_gt : 1 < ω_A) (hω_A_lt : ω_A < k_A)
    (hω_B_gt : 1 < ω_B) (hω_B_lt : ω_B < k_B) (hω_AB : ω_B ≤ ω_A)
    (hs_ω : heteroStragglerTasks c k_bar < ω_A * ω_B) :
    let s := heteroStragglerTasks c k_bar
    let idx := (heteroTaskIndex c).trans (finCongr (heteroMatMatTotalTasks_eq c k_bar h_active))
    ∃ (R_A : Matrix (Fin (k_A * k_B + s)) (Fin k_A) K)
      (R_B : Matrix (Fin (k_A * k_B + s)) (Fin k_B) K),
      let M := matMatSystemMatrix k_A k_B s ω_A ω_B R_A R_B
      (∀ w u, R_A w u ≠ 0 ↔ u ∈ matMatSupportA k_A k_B s ω_A w) ∧
      (∀ w v, R_B w v ≠ 0 ↔ v ∈ matMatSupportB k_A k_B s ω_B w) ∧
      IsLeast {q : ℕ | GuaranteesTaskRecovery M q} (k_A * k_B) ∧
      (∀ Q : ℕ, IsLeast {q : ℕ | GuaranteesTaskRecovery M q} Q →
        partialComputationRatio Q (k_A * k_B) = 1) ∧
      IsLeast {q : ℕ | GuaranteesSequentialTaskRecovery c (M.submatrix idx id) q} (k_A * k_B) ∧
      ∀ Q_seq : ℕ, IsLeast {q : ℕ | GuaranteesSequentialTaskRecovery c (M.submatrix idx id) q}
          Q_seq →
        partialComputationRatio Q_seq (k_A * k_B) = 1 := by
  dsimp only
  have hres := cor_matmat_hetero_resilience K c k_bar h_active hk_AB hs
    hω_A_gt hω_A_lt hω_B_gt hω_B_lt hω_AB hs_ω
  dsimp only at hres
  obtain ⟨-, R_A, R_B, hA, hB, -, hall, -, -, hLeast, hSeq⟩ := hres
  have hΔ : 0 < k_A * k_B := Nat.mul_pos (NeZero.pos k_A) (NeZero.pos k_B)
  refine ⟨R_A, R_B, hA, hB, hLeast, fun Q hQ ↦ ?_, hSeq, fun Q_seq hQ_seq ↦ ?_⟩
  · exact partialComputationRatio_eq_one hΔ (le_antisymm (hQ.2 hLeast.1) (hLeast.2 hQ.1))
  · simpa only [Fintype.card_prod, Fintype.card_fin] using
      partialComputationRatio_eq_one_of_isLeast_sequential
        ((heteroTaskIndex c).trans (finCongr _)) hQ_seq (fun e ↦ (hall e).1)
        (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact Nat.le_add_right _ _)

/-- Almost-sure optimal arbitrary-order and sequential-order partial-computation ratios
`Q / Δ = 1` and `Q_seq / Δ = 1` over `ℝ` for the heterogeneous matrix-matrix task system. -/
theorem cor_matmat_hetero_ae_q_div_delta {n_bar : ℕ} (c : Fin n_bar → ℕ) (k_bar : ℕ)
    {k_A k_B ω_A ω_B : ℕ} [NeZero k_A] [NeZero k_B]
    (h_active : heteroActiveTasks c k_bar = k_A * k_B) (hk_AB : k_B ≤ k_A)
    (hs : heteroStragglerTasks c k_bar ≤ k_A) (hω_A_gt : 1 < ω_A) (hω_A_lt : ω_A < k_A)
    (hω_B_gt : 1 < ω_B) (hω_B_lt : ω_B < k_B) (hω_AB : ω_B ≤ ω_A)
    (hs_ω : heteroStragglerTasks c k_bar < ω_A * ω_B)
    (μA : Fin (k_A * k_B + heteroStragglerTasks c k_bar) × Fin k_A → MeasureTheory.Measure ℝ)
    (μB : Fin (k_A * k_B + heteroStragglerTasks c k_bar) × Fin k_B → MeasureTheory.Measure ℝ)
    [∀ i, MeasureTheory.IsProbabilityMeasure (μA i)]
    [∀ i, MeasureTheory.NullSingletonClass (μA i)]
    [∀ j, MeasureTheory.IsProbabilityMeasure (μB j)]
    [∀ j, MeasureTheory.NullSingletonClass (μB j)] :
    let s := heteroStragglerTasks c k_bar
    let idx := (heteroTaskIndex c).trans (finCongr (heteroMatMatTotalTasks_eq c k_bar h_active))
    ∀ᵐ r ∂((MeasureTheory.Measure.pi μA).prod (MeasureTheory.Measure.pi μB)),
      let M := matMatSystemMatrix k_A k_B s ω_A ω_B
        (Matrix.of fun w u ↦ r.1 (w, u)) (Matrix.of fun w v ↦ r.2 (w, v))
      IsLeast {q : ℕ | GuaranteesTaskRecovery M q} (k_A * k_B) ∧
      (∀ Q : ℕ, IsLeast {q : ℕ | GuaranteesTaskRecovery M q} Q →
        partialComputationRatio Q (k_A * k_B) = 1) ∧
      IsLeast {q : ℕ | GuaranteesSequentialTaskRecovery c (M.submatrix idx id) q} (k_A * k_B) ∧
      ∀ Q_seq : ℕ, IsLeast {q : ℕ | GuaranteesSequentialTaskRecovery c (M.submatrix idx id) q}
          Q_seq →
        partialComputationRatio Q_seq (k_A * k_B) = 1 := by
  dsimp only
  have hae := (cor_matmat_hetero_ae_resilience c k_bar h_active hk_AB hs
    hω_A_gt hω_A_lt hω_B_gt hω_B_lt hω_AB hs_ω μA μB).2
  filter_upwards [hae] with r hr
  dsimp only at hr ⊢
  have hΔ : 0 < k_A * k_B := Nat.mul_pos (NeZero.pos k_A) (NeZero.pos k_B)
  refine ⟨hr.2.1, fun Q hQ ↦ ?_, hr.2.2.1, fun Q_seq hQ_seq ↦ ?_⟩
  · exact partialComputationRatio_eq_one hΔ
      (le_antisymm (hQ.2 hr.2.1.1) (hr.2.1.2 hQ.1))
  · simpa only [Fintype.card_prod, Fintype.card_fin] using
      partialComputationRatio_eq_one_of_isLeast_sequential
        ((heteroTaskIndex c).trans (finCongr _)) hQ_seq (fun e ↦ (hr.1 e).1)
        (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact Nat.le_add_right _ _)

end Papers.arxiv_2301_12685
