module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Stępień, "Adaptive step-size control
   for global approximation of SDEs driven by countably dimensional Wiener process",
   arXiv:2303.13171 (v1), https://arxiv.org/abs/2303.13171. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13171.DriftDiscretization
public import Papers.arxiv_2303_13171.BrownianBridgeProjection

import Mathlib.MeasureTheory.Function.L2Space

/-!
# Truncated Euler Scheme, Linear Interpolant, and Strong Upper Error Bounds

This module formalizes Section 2 (`\label{continuous_scheme}`, Proposition 2 `\label{prop:findim}`,
Theorem 1 `\label{upper_bound}`) and Appendix Lemma 3, together with
the piecewise-linear Euler interpolant and its Brownian bridge residual identity used in Sections
4.1 and 4.2 of Łukasz Stępień, *Adaptive step-size control for global approximation of SDEs driven
by countably dimensional Wiener process* (`arXiv:2303.13171`, submitted 2023-03-23) under standard
Lean axioms:

1. **Time-continuous truncated Euler process (`eulerNode`, `eulerProcess`) and piecewise-linear
   interpolant (`eulerInterp`, `eulerInterpMap`)**: defines eq. `(5)`
   using the frozen finite-dimensional diffusion increments, proves its global integral-sum formula
   in terms of `gridEulerDiff`, proves that `eulerProcess - eulerInterp =
   gridEulerDiff - gridCondEulerDiff` everywhere on `[0, T]`, and constructs the measurable
   finite-dimensional reconstruction map `eulerInterpMap` of `gridWienerVec`.
2. **Lemma 3**: proves uniform second-moment boundedness
   `sup_{0 ≤ t ≤ T} E[|eulerProcess ... t|^2] ≤ K` independent of truncation dimension `M` and
   partition `π` (`lemma_scheme_bound`).
3. **Proposition 2 and Theorem 1**: proves the
   $O(\pi.\mathrm{meshSize})$ strong $L^2(\Omega)$ discretization error against `truncSol`
   (`prop_findim`) via discrete-node Grönwall induction and combines it with `prop_infdim` to
   obtain `upper_bound` and global product-$L^2(\Omega \times [0, T])$ upper bounds.

## Main declarations

* `Papers.arxiv_2303_13171.eulerNode`, `Papers.arxiv_2303_13171.eulerProcess`,
  `Papers.arxiv_2303_13171.eulerInterp`,
  `Papers.arxiv_2303_13171.eulerProcess_eq_add_gridEulerDiff`,
  `Papers.arxiv_2303_13171.eulerProcess_sub_eulerInterp_eq`,
  `Papers.arxiv_2303_13171.l2ProcessNormSq_eulerProcess_sub_eulerInterp`: truncated Euler scheme,
  piecewise-linear interpolant, and exact Brownian bridge projection identity.
* `Papers.arxiv_2303_13171.lemma_scheme_bound`, `Papers.arxiv_2303_13171.prop_findim`,
  `Papers.arxiv_2303_13171.upper_bound`,
  `Papers.arxiv_2303_13171.l2ProcessNorm_sol_sub_eulerProcess_le`: Lemma 3, Proposition 2,
  Theorem 1, and global $L^2(\Omega \times [0, T])$ upper bound.

## Source correspondence

* `main.tex` (`arXiv:2303.13171`, submitted 2023-03-23):
  * `\label{continuous_scheme}`: `eulerNode`, `eulerProcess`, `eulerProcess_zero`,
    `eulerProcess_grid`, `eulerProcess_eq_on_subinterval`.
  * `\label{lemma_scheme_bound}`: `lemma_scheme_bound`.
  * `\label{prop:findim}`, `\label{Euler_error_upper_bound}`: `prop_findim`.
  * `\label{upper_bound}`: `upper_bound`, `l2ProcessNorm_sol_sub_eulerProcess_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_13171

/-! ### Section 1: Time-continuous truncated Euler process and linear interpolant -/

section ContinuousEuler

private lemma continuous_finset_sum_eu {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact continuous_const
  | insert a s ha ih =>
    have h1 := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rwa [heq]

private lemma memLp_finset_sum_eu {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).ae_eq (Eventually.of_forall fun x ↦ by
        change f a x + ∑ i ∈ s, f i x = ∑ i ∈ insert a s, f i x
        exact (Finset.sum_insert (f := fun i ↦ f i x) ha).symm)

private lemma integrable_finset_sum_eu {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr (Eventually.of_forall fun x ↦ by
        change f a x + ∑ i ∈ s, f i x = ∑ i ∈ insert a s, f i x
        exact (Finset.sum_insert (f := fun i ↦ f i x) ha).symm)

private lemma integral_finset_sum_eu {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have his := integrable_finset_sum_eu s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd := integral_add (hf a (Finset.mem_insert_self a s)) his
    have hcongr : ∫ x, (∑ i ∈ insert a s, f i x) ∂μ = ∫ x, (f a x + ∑ i ∈ s, f i x) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x ↦ Finset.sum_insert ha)
    rw [hcongr, hadd, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- Grid-node values $\widetilde{X}_{M,n}^E(t_{j,n})$ (`j = 0, ..., k_n`) of the truncated
dimension Euler scheme. -/
noncomputable def eulerNode {Ω : Type*} (W : ℕ → ℝ≥0 → Ω → ℝ)
    (a : ℝ → ℝ → ℝ) (σ : ℝ → SeqL2) (x₀ : ℝ) (M : ℕ) {T : ℝ}
    (π : TimePartition T) : ℕ → Ω → ℝ
  | 0, _ => x₀
  | j + 1, ω =>
      let prev := eulerNode W a σ x₀ M π j ω
      prev + a (π.grid j) prev * (π.grid (j + 1) - π.grid j) +
        ∑ m ∈ Finset.range M, σ (π.grid j) m *
          (W m (π.grid (j + 1)).toNNReal ω - W m (π.grid j).toNNReal ω)

/-- Initial grid value `eulerNode W a σ x₀ M π 0 ω = x₀`. -/
@[simp, grind =]
theorem eulerNode_zero {Ω : Type*} (W : ℕ → ℝ≥0 → Ω → ℝ)
    (a : ℝ → ℝ → ℝ) (σ : ℝ → SeqL2) (x₀ : ℝ) (M : ℕ) {T : ℝ}
    (π : TimePartition T) (ω : Ω) :
    eulerNode W a σ x₀ M π 0 ω = x₀ := by
  rw [eulerNode]

/-- One-step recursion for `eulerNode W a σ x₀ M π (j + 1) ω`. -/
theorem eulerNode_succ {Ω : Type*} (W : ℕ → ℝ≥0 → Ω → ℝ)
    (a : ℝ → ℝ → ℝ) (σ : ℝ → SeqL2) (x₀ : ℝ) (M : ℕ) {T : ℝ}
    (π : TimePartition T) (j : ℕ) (ω : Ω) :
    eulerNode W a σ x₀ M π (j + 1) ω =
      eulerNode W a σ x₀ M π j ω +
        a (π.grid j) (eulerNode W a σ x₀ M π j ω) * (π.grid (j + 1) - π.grid j) +
        ∑ m ∈ Finset.range M, σ (π.grid j) m *
          (W m (π.grid (j + 1)).toNNReal ω - W m (π.grid j).toNNReal ω) := by
  rw [eulerNode]

/-- Time-continuous truncated dimension Euler process $\widetilde{X}_{M,n}^E(t)$ on `[0, T]`. -/
noncomputable def eulerProcess {Ω : Type*} (W : ℕ → ℝ≥0 → Ω → ℝ)
    (a : ℝ → ℝ → ℝ) (σ : ℝ → SeqL2) (x₀ : ℝ) (M : ℕ) {T : ℝ}
    (π : TimePartition T) (t : ℝ) (ω : Ω) : ℝ :=
  let j := π.subintervalIdx t
  eulerNode W a σ x₀ M π j ω +
    a (π.grid j) (eulerNode W a σ x₀ M π j ω) * (t - π.grid j) +
    ∑ m ∈ Finset.range M, σ (π.grid j) m *
      (W m t.toNNReal ω - W m (π.grid j).toNNReal ω)

/-- Definitional expansion of `eulerProcess`. -/
theorem eulerProcess_def {Ω : Type*} (W : ℕ → ℝ≥0 → Ω → ℝ)
    (a : ℝ → ℝ → ℝ) (σ : ℝ → SeqL2) (x₀ : ℝ) (M : ℕ) {T : ℝ}
    (π : TimePartition T) (t : ℝ) (ω : Ω) :
    eulerProcess W a σ x₀ M π t ω =
      let j := π.subintervalIdx t
      eulerNode W a σ x₀ M π j ω +
        a (π.grid j) (eulerNode W a σ x₀ M π j ω) * (t - π.grid j) +
        ∑ m ∈ Finset.range M, σ (π.grid j) m *
          (W m t.toNNReal ω - W m (π.grid j).toNNReal ω) := by
  rw [eulerProcess]

/-- Subinterval representation of `eulerProcess` on every closed
mesh subinterval `[π.grid j, π.grid (j + 1)]` (`j < π.steps`). -/
theorem eulerProcess_eq_on_subinterval {Ω : Type*} (W : ℕ → ℝ≥0 → Ω → ℝ)
    (a : ℝ → ℝ → ℝ) (σ : ℝ → SeqL2) (x₀ : ℝ) (M : ℕ) {T : ℝ}
    (π : TimePartition T) {j : ℕ} (hj : j < π.steps) {t : ℝ}
    (ht : t ∈ Icc (π.grid j) (π.grid (j + 1))) (ω : Ω) :
    eulerProcess W a σ x₀ M π t ω =
      eulerNode W a σ x₀ M π j ω +
        a (π.grid j) (eulerNode W a σ x₀ M π j ω) * (t - π.grid j) +
        ∑ m ∈ Finset.range M, σ (π.grid j) m *
          (W m t.toNNReal ω - W m (π.grid j).toNNReal ω) := by
  have ht_icc : t ∈ Icc 0 T :=
    ⟨(π.grid_mem_Icc (Nat.le_of_lt hj)).1.trans ht.1,
      ht.2.trans (π.grid_mem_Icc (Nat.succ_le_of_lt hj)).2⟩
  let j₀ := π.subintervalIdx t
  have hj₀_lt : j₀ < π.steps := π.subintervalIdx_lt t
  have hj₀_mem := π.mem_subintervalIdx ht_icc
  change eulerNode W a σ x₀ M π j₀ ω +
      a (π.grid j₀) (eulerNode W a σ x₀ M π j₀ ω) * (t - π.grid j₀) +
      ∑ m ∈ Finset.range M, σ (π.grid j₀) m *
        (W m t.toNNReal ω - W m (π.grid j₀).toNNReal ω) = _
  rcases lt_trichotomy j₀ j with hlt | rfl | hgt
  · have hle : π.grid (j₀ + 1) ≤ π.grid j :=
      π.monotoneOn (Nat.succ_le_of_lt hj₀_lt) (Nat.le_of_lt hj) (Nat.succ_le_of_lt hlt)
    have ht_eq1 : t = π.grid (j₀ + 1) := le_antisymm hj₀_mem.2 (hle.trans ht.1)
    have hj_eq : j = j₀ + 1 := by
      by_contra hne
      have hstrict := π.strictMono (Nat.succ_le_of_lt hj₀_lt) (Nat.le_of_lt hj) (by omega)
      linarith [ht.1, ht_eq1]
    subst hj_eq
    rw [ht_eq1, eulerNode_succ]
    simp
  · rfl
  · have hle : π.grid (j + 1) ≤ π.grid j₀ :=
      π.monotoneOn (Nat.succ_le_of_lt hj) (Nat.le_of_lt hj₀_lt) (Nat.succ_le_of_lt hgt)
    have ht_eq1 : t = π.grid (j + 1) := le_antisymm ht.2 (hle.trans hj₀_mem.1)
    have hj₀_eq : j₀ = j + 1 := by
      by_contra hne
      have hstrict := π.strictMono (Nat.succ_le_of_lt hj) (Nat.le_of_lt hj₀_lt) (by omega)
      linarith [hj₀_mem.1, ht_eq1]
    have ht_eq2 : t = π.grid j₀ := by rw [hj₀_eq]; exact ht_eq1
    rw [ht_eq2, hj₀_eq, eulerNode_succ]
    simp

/-- Agreement of `eulerProcess` with `eulerNode` at every grid point `π.grid j` (`j ≤ π.steps`). -/
theorem eulerProcess_grid {Ω : Type*} (W : ℕ → ℝ≥0 → Ω → ℝ)
    (a : ℝ → ℝ → ℝ) (σ : ℝ → SeqL2) (x₀ : ℝ) (M : ℕ) {T : ℝ}
    (π : TimePartition T) {j : ℕ} (hj : j ≤ π.steps) (ω : Ω) :
    eulerProcess W a σ x₀ M π (π.grid j) ω = eulerNode W a σ x₀ M π j ω := by
  rcases Nat.lt_or_eq_of_le hj with hlt | rfl
  · have hmem : π.grid j ∈ Icc (π.grid j) (π.grid (j + 1)) :=
      ⟨le_rfl, (π.step_pos hlt).le |> sub_nonneg.mp⟩
    rw [eulerProcess_eq_on_subinterval W a σ x₀ M π hlt hmem ω]
    simp
  · have hpos := π.pos_steps
    let j' := π.steps - 1
    have hj'_lt : j' < π.steps := by omega
    have hj'_succ : j' + 1 = π.steps := by omega
    have hmem : π.grid π.steps ∈ Icc (π.grid j') (π.grid (j' + 1)) := by
      rw [hj'_succ]
      exact ⟨π.monotoneOn hj'_lt.le (mem_Iic.mpr le_rfl) (by omega), le_rfl⟩
    rw [eulerProcess_eq_on_subinterval W a σ x₀ M π hj'_lt hmem ω, ← hj'_succ, eulerNode_succ]

/-- Initial condition `eulerProcess W a σ x₀ M π 0 ω = x₀`. -/
@[simp, grind =]
theorem eulerProcess_zero {Ω : Type*} (W : ℕ → ℝ≥0 → Ω → ℝ)
    (a : ℝ → ℝ → ℝ) (σ : ℝ → SeqL2) (x₀ : ℝ) (M : ℕ) {T : ℝ}
    (π : TimePartition T) (ω : Ω) :
    eulerProcess W a σ x₀ M π 0 ω = x₀ := by
  rw [← π.grid_zero, eulerProcess_grid W a σ x₀ M π (Nat.zero_le _) ω, eulerNode_zero]

/-- Grid-node integral-sum formula expressing `eulerNode ... j ω` via `gridEulerDiff`. -/
theorem eulerNode_eq_add_gridEulerDiff {Ω : Type*} (W : ℕ → ℝ≥0 → Ω → ℝ)
    (a : ℝ → ℝ → ℝ) (σ : ℝ → SeqL2) (x₀ : ℝ) (M : ℕ) {T : ℝ}
    (π : TimePartition T) {j : ℕ} (hj : j ≤ π.steps) (ω : Ω) :
    eulerNode W a σ x₀ M π j ω =
      x₀ + (∑ i ∈ Finset.range j,
        a (π.grid i) (eulerNode W a σ x₀ M π i ω) * (π.grid (i + 1) - π.grid i)) +
      gridEulerDiff W M π.steps π.grid σ (π.grid j) ω := by
  rw [gridEulerDiff_grid_eq_sum W M π.steps π.pos_steps π.strictMono σ hj ω]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [eulerNode_succ]
    nth_rw 1 [ih (Nat.le_of_succ_le hj)]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    ring

/-- Global integral-sum representation of `eulerProcess` on `[0, T]` via `gridEulerDiff`. -/
theorem eulerProcess_eq_add_gridEulerDiff {Ω : Type*} (W : ℕ → ℝ≥0 → Ω → ℝ)
    (a : ℝ → ℝ → ℝ) (σ : ℝ → SeqL2) (x₀ : ℝ) (M : ℕ) {T : ℝ}
    (π : TimePartition T) {t : ℝ} (ht : t ∈ Icc 0 T) (ω : Ω) :
    eulerProcess W a σ x₀ M π t ω =
      x₀ + (∑ i ∈ Finset.range π.steps,
        a (π.grid i) (eulerNode W a σ x₀ M π i ω) * (min (π.grid (i + 1)) t - min (π.grid i) t)) +
      gridEulerDiff W M π.steps π.grid σ t ω := by
  let j := π.subintervalIdx t
  have hj_lt : j < π.steps := π.subintervalIdx_lt t
  have hj_mem : t ∈ Icc (π.grid j) (π.grid (j + 1)) := π.mem_subintervalIdx ht
  rw [eulerProcess_eq_on_subinterval W a σ x₀ M π hj_lt hj_mem ω]
  nth_rw 1 [eulerNode_eq_add_gridEulerDiff W a σ x₀ M π hj_lt.le ω]
  have hdiff := gridEulerDiff_sub_grid_eq_of_mem_Icc W M π.steps π.strictMono σ hj_lt hj_mem ω
  have hsum_split : ∑ i ∈ Finset.range π.steps,
      a (π.grid i) (eulerNode W a σ x₀ M π i ω) * (min (π.grid (i + 1)) t - min (π.grid i) t) =
      (∑ i ∈ Finset.range j,
        a (π.grid i) (eulerNode W a σ x₀ M π i ω) * (π.grid (i + 1) - π.grid i)) +
      a (π.grid j) (eulerNode W a σ x₀ M π j ω) * (t - π.grid j) := by
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hj_lt), Finset.sum_range_succ]
    have hpre : ∑ i ∈ Finset.range j,
        a (π.grid i) (eulerNode W a σ x₀ M π i ω) *
          (min (π.grid (i + 1)) t - min (π.grid i) t) =
        ∑ i ∈ Finset.range j,
          a (π.grid i) (eulerNode W a σ x₀ M π i ω) * (π.grid (i + 1) - π.grid i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i < j := Finset.mem_range.mp hi
      have h1 : π.grid (i + 1) ≤ t :=
        (π.monotoneOn (Nat.succ_le_of_lt (hij.trans hj_lt)) hj_lt.le
          (Nat.succ_le_of_lt hij)).trans hj_mem.1
      have h0 : π.grid i ≤ t :=
        (π.monotoneOn (hij.trans hj_lt).le (Nat.succ_le_of_lt (hij.trans hj_lt))
          (Nat.le_succ i)).trans h1
      rw [min_eq_left h1, min_eq_left h0]
    have hcur : min (π.grid (j + 1)) t - min (π.grid j) t = t - π.grid j := by
      rw [min_eq_right hj_mem.2, min_eq_left hj_mem.1]
    have htail : ∑ i ∈ Finset.Ico (j + 1) π.steps,
        a (π.grid i) (eulerNode W a σ x₀ M π i ω) *
          (min (π.grid (i + 1)) t - min (π.grid i) t) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      have h0 : t ≤ π.grid i :=
        hj_mem.2.trans (π.monotoneOn (Nat.succ_le_of_lt hj_lt) hi.2.le hi.1)
      have h1 : t ≤ π.grid (i + 1) :=
        h0.trans (π.monotoneOn hi.2.le (Nat.succ_le_of_lt hi.2) (Nat.le_succ i))
      rw [min_eq_right h1, min_eq_right h0, sub_self, mul_zero]
    rw [hpre, hcur, htail, add_zero]
  rw [hsum_split, ← hdiff]
  ring

/-- Sample-path continuity of `eulerProcess` on `[0, T]`. -/
theorem continuousOn_eulerProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    (a : ℝ → ℝ → ℝ) (σ : ℝ → SeqL2) (x₀ : ℝ) (M : ℕ) {T : ℝ}
    (π : TimePartition T) (ω : Ω) :
    ContinuousOn (fun t ↦ eulerProcess W a σ x₀ M π t ω) (Icc 0 T) := by
  have hcont : Continuous (fun t : ℝ ↦
      x₀ + (∑ i ∈ Finset.range π.steps,
        a (π.grid i) (eulerNode W a σ x₀ M π i ω) *
          (min (π.grid (i + 1)) t - min (π.grid i) t)) +
      gridEulerDiff W M π.steps π.grid σ t ω) :=
    (continuous_const.add (continuous_finset_sum_eu _ fun _ _ ↦
      continuous_const.mul ((continuous_const.min continuous_id).sub
        (continuous_const.min continuous_id)))).add (continuous_gridEulerDiff hW π σ M ω)
  exact hcont.continuousOn.congr fun t ht ↦ eulerProcess_eq_add_gridEulerDiff W a σ x₀ M π ht ω

/-- `ℱ_{(π.grid j).toNNReal}`-strong measurability and `L^2(P)` membership of `eulerNode`. -/
theorem stronglyMeasurable_and_memLp_eulerNode {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ : ℝ}
    {a : ℝ → ℝ → ℝ} (ha : DriftHypotheses T C₁ a) (σ : ℝ → SeqL2)
    (x₀ : ℝ) (M : ℕ) (π : TimePartition T) {j : ℕ} (hj : j ≤ π.steps) :
    StronglyMeasurable[ℱ (π.grid j).toNNReal] (eulerNode W a σ x₀ M π j) ∧
      MemLp (eulerNode W a σ x₀ M π j) 2 P := by
  have := hW.isProbabilityMeasure
  induction j with
  | zero => exact ⟨stronglyMeasurable_const, memLp_const x₀⟩
  | succ j ih =>
    have hj_lt : j < π.steps := Nat.lt_of_succ_le hj
    have hgj_mem := π.grid_mem_Icc hj_lt.le
    have hle_nn : (π.grid j).toNNReal ≤ (π.grid (j + 1)).toNNReal :=
      Real.toNNReal_le_toNNReal (π.monotoneOn hj_lt.le hj (Nat.le_succ j))
    obtain ⟨hsm_j, hmem_j⟩ := ih hj_lt.le
    have ha_cont : Continuous (a (π.grid j)) := (ha.contDiff_x (π.grid j) hgj_mem).continuous
    have ha_sm : StronglyMeasurable[ℱ (π.grid (j + 1)).toNNReal]
        (fun ω ↦ a (π.grid j) (eulerNode W a σ x₀ M π j ω)) :=
      ha_cont.comp_stronglyMeasurable (hsm_j.mono (ℱ.mono hle_nn))
    have ha_mem : MemLp (fun ω ↦ a (π.grid j) (eulerNode W a σ x₀ M π j ω)) 2 P := by
      refine ((memLp_const C₁).add (hmem_j.norm.const_mul C₁)).mono'
        (ha_sm.mono (ℱ.le _)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      linarith [ha.abs_le hgj_mem (eulerNode W a σ x₀ M π j ω)]
    have hw_sm : StronglyMeasurable[ℱ (π.grid (j + 1)).toNNReal]
        (fun ω ↦ ∑ m ∈ Finset.range M, σ (π.grid j) m *
          (W m (π.grid (j + 1)).toNNReal ω - W m (π.grid j).toNNReal ω)) :=
      Finset.stronglyMeasurable_fun_sum _ fun m _ ↦
        stronglyMeasurable_const.mul
          ((hW.isCylindricalPreBrownian.stronglyAdapted m _).sub
            ((hW.isCylindricalPreBrownian.stronglyAdapted m _).mono (ℱ.mono hle_nn)))
    have hw_mem : MemLp (fun ω ↦ ∑ m ∈ Finset.range M, σ (π.grid j) m *
        (W m (π.grid (j + 1)).toNNReal ω - W m (π.grid j).toNNReal ω)) 2 P := by
      refine memLp_finset_sum_eu _ fun m _ ↦ MemLp.const_mul ?_ _
      exact (((hW.isBrownianReal m).toIsPreBrownianReal.hasLaw_eval _).memLp
        (memLp_id_gaussianReal 2)).sub
        (((hW.isBrownianReal m).toIsPreBrownianReal.hasLaw_eval _).memLp
          (memLp_id_gaussianReal 2))
    have heq : eulerNode W a σ x₀ M π (j + 1) =
        fun ω ↦ eulerNode W a σ x₀ M π j ω +
          a (π.grid j) (eulerNode W a σ x₀ M π j ω) * (π.grid (j + 1) - π.grid j) +
          ∑ m ∈ Finset.range M, σ (π.grid j) m *
            (W m (π.grid (j + 1)).toNNReal ω - W m (π.grid j).toNNReal ω) :=
      funext (eulerNode_succ W a σ x₀ M π j)
    rw [heq]
    exact ⟨((hsm_j.mono (ℱ.mono hle_nn)).add (ha_sm.mul_const _)).add hw_sm,
      (hmem_j.add (ha_mem.mul_const _)).add hw_mem⟩

/-- `ℱ_{t.toNNReal}`-strong measurability and `L^2(P)` membership of `eulerProcess` on `[0, T]`. -/
theorem stronglyMeasurable_and_memLp_eulerProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ : ℝ}
    {a : ℝ → ℝ → ℝ} (ha : DriftHypotheses T C₁ a) (σ : ℝ → SeqL2)
    (x₀ : ℝ) (M : ℕ) (π : TimePartition T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    StronglyMeasurable[ℱ t.toNNReal] (eulerProcess W a σ x₀ M π t) ∧
      MemLp (eulerProcess W a σ x₀ M π t) 2 P := by
  have := hW.isProbabilityMeasure
  let j := π.subintervalIdx t
  have hj_lt : j < π.steps := π.subintervalIdx_lt t
  have hj_mem := π.mem_subintervalIdx ht
  have hgj_mem := π.grid_mem_Icc hj_lt.le
  have hle_nn : (π.grid j).toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal hj_mem.1
  obtain ⟨hsm_j, hmem_j⟩ := stronglyMeasurable_and_memLp_eulerNode hW ha σ x₀ M π hj_lt.le
  have ha_cont : Continuous (a (π.grid j)) := (ha.contDiff_x (π.grid j) hgj_mem).continuous
  have ha_sm : StronglyMeasurable[ℱ t.toNNReal]
      (fun ω ↦ a (π.grid j) (eulerNode W a σ x₀ M π j ω)) :=
    ha_cont.comp_stronglyMeasurable (hsm_j.mono (ℱ.mono hle_nn))
  have ha_mem : MemLp (fun ω ↦ a (π.grid j) (eulerNode W a σ x₀ M π j ω)) 2 P := by
    refine ((memLp_const C₁).add (hmem_j.norm.const_mul C₁)).mono'
      (ha_sm.mono (ℱ.le _)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [ha.abs_le hgj_mem (eulerNode W a σ x₀ M π j ω)]
  have hw_sm : StronglyMeasurable[ℱ t.toNNReal]
      (fun ω ↦ ∑ m ∈ Finset.range M, σ (π.grid j) m *
        (W m t.toNNReal ω - W m (π.grid j).toNNReal ω)) :=
    Finset.stronglyMeasurable_fun_sum _ fun m _ ↦
      stronglyMeasurable_const.mul
        ((hW.isCylindricalPreBrownian.stronglyAdapted m _).sub
          ((hW.isCylindricalPreBrownian.stronglyAdapted m _).mono (ℱ.mono hle_nn)))
  have hw_mem : MemLp (fun ω ↦ ∑ m ∈ Finset.range M, σ (π.grid j) m *
      (W m t.toNNReal ω - W m (π.grid j).toNNReal ω)) 2 P := by
    refine memLp_finset_sum_eu _ fun m _ ↦ MemLp.const_mul ?_ _
    exact (((hW.isBrownianReal m).toIsPreBrownianReal.hasLaw_eval _).memLp
      (memLp_id_gaussianReal 2)).sub
      (((hW.isBrownianReal m).toIsPreBrownianReal.hasLaw_eval _).memLp
        (memLp_id_gaussianReal 2))
  have heq : eulerProcess W a σ x₀ M π t =
      fun ω ↦ eulerNode W a σ x₀ M π j ω +
        a (π.grid j) (eulerNode W a σ x₀ M π j ω) * (t - π.grid j) +
        ∑ m ∈ Finset.range M, σ (π.grid j) m *
          (W m t.toNNReal ω - W m (π.grid j).toNNReal ω) :=
    funext (eulerProcess_eq_on_subinterval W a σ x₀ M π hj_lt hj_mem)
  rw [heq]
  exact ⟨((hsm_j.mono (ℱ.mono hle_nn)).add (ha_sm.mul_const _)).add hw_sm,
    (hmem_j.add (ha_mem.mul_const _)).add hw_mem⟩

/-- Piecewise-linear interpolation of `eulerNode` on `[0, T]` (`X^{Eq*}` in Section 4.1 and `X^*`
in Section 4.2). -/
noncomputable def eulerInterp {Ω : Type*} (W : ℕ → ℝ≥0 → Ω → ℝ)
    (a : ℝ → ℝ → ℝ) (σ : ℝ → SeqL2) (x₀ : ℝ) (M : ℕ) {T : ℝ}
    (π : TimePartition T) (t : ℝ) (ω : Ω) : ℝ :=
  let j := π.subintervalIdx t
  ((π.grid (j + 1) - t) / (π.grid (j + 1) - π.grid j)) * eulerNode W a σ x₀ M π j ω +
    ((t - π.grid j) / (π.grid (j + 1) - π.grid j)) * eulerNode W a σ x₀ M π (j + 1) ω

/-- Subinterval linear-interpolation formula on `[π.grid j, π.grid (j + 1)]` (`j < π.steps`). -/
theorem eulerInterp_eq_on_subinterval {Ω : Type*} (W : ℕ → ℝ≥0 → Ω → ℝ)
    (a : ℝ → ℝ → ℝ) (σ : ℝ → SeqL2) (x₀ : ℝ) (M : ℕ) {T : ℝ}
    (π : TimePartition T) {j : ℕ} (hj : j < π.steps) {t : ℝ}
    (ht : t ∈ Icc (π.grid j) (π.grid (j + 1))) (ω : Ω) :
    eulerInterp W a σ x₀ M π t ω =
      eulerNode W a σ x₀ M π j ω +
        a (π.grid j) (eulerNode W a σ x₀ M π j ω) * (t - π.grid j) +
        ((t - π.grid j) / (π.grid (j + 1) - π.grid j)) *
          ∑ m ∈ Finset.range M, σ (π.grid j) m *
            (W m (π.grid (j + 1)).toNNReal ω - W m (π.grid j).toNNReal ω) := by
  have ht_icc : t ∈ Icc 0 T :=
    ⟨(π.grid_mem_Icc hj.le).1.trans ht.1, ht.2.trans (π.grid_mem_Icc (Nat.succ_le_of_lt hj)).2⟩
  let j₀ := π.subintervalIdx t
  have hj₀_lt : j₀ < π.steps := π.subintervalIdx_lt t
  have hj₀_mem := π.mem_subintervalIdx ht_icc
  have hform (i : ℕ) (hi : i < π.steps) :
      ((π.grid (i + 1) - t) / (π.grid (i + 1) - π.grid i)) * eulerNode W a σ x₀ M π i ω +
        ((t - π.grid i) / (π.grid (i + 1) - π.grid i)) * eulerNode W a σ x₀ M π (i + 1) ω =
      eulerNode W a σ x₀ M π i ω +
        a (π.grid i) (eulerNode W a σ x₀ M π i ω) * (t - π.grid i) +
        ((t - π.grid i) / (π.grid (i + 1) - π.grid i)) *
          ∑ m ∈ Finset.range M, σ (π.grid i) m *
            (W m (π.grid (i + 1)).toNNReal ω - W m (π.grid i).toNNReal ω) := by
    have hne : π.grid (i + 1) - π.grid i ≠ 0 := (π.step_pos hi).ne'
    rw [eulerNode_succ]
    field_simp [hne]
    ring
  change ((π.grid (j₀ + 1) - t) / (π.grid (j₀ + 1) - π.grid j₀)) * eulerNode W a σ x₀ M π j₀ ω +
    ((t - π.grid j₀) / (π.grid (j₀ + 1) - π.grid j₀)) * eulerNode W a σ x₀ M π (j₀ + 1) ω = _
  rw [hform j₀ hj₀_lt]
  rcases lt_trichotomy j₀ j with hlt | rfl | hgt
  · have hle : π.grid (j₀ + 1) ≤ π.grid j :=
      π.monotoneOn (Nat.succ_le_of_lt hj₀_lt) hj.le (Nat.succ_le_of_lt hlt)
    have ht_eq1 : t = π.grid (j₀ + 1) := le_antisymm hj₀_mem.2 (hle.trans ht.1)
    have hj_eq : j = j₀ + 1 := by
      by_contra hne
      have hstrict := π.strictMono (Nat.succ_le_of_lt hj₀_lt) hj.le (by omega)
      linarith [ht.1, ht_eq1]
    subst hj_eq
    have hne : π.grid (j₀ + 1) - π.grid j₀ ≠ 0 := (π.step_pos hj₀_lt).ne'
    rw [ht_eq1, div_self hne, one_mul, eulerNode_succ]
    simp
  · rfl
  · have hle : π.grid (j + 1) ≤ π.grid j₀ :=
      π.monotoneOn (Nat.succ_le_of_lt hj) hj₀_lt.le (Nat.succ_le_of_lt hgt)
    have ht_eq1 : t = π.grid (j + 1) := le_antisymm ht.2 (hle.trans hj₀_mem.1)
    have hj₀_eq : j₀ = j + 1 := by
      by_contra hne
      have hstrict := π.strictMono (Nat.succ_le_of_lt hj) hj₀_lt.le (by omega)
      linarith [hj₀_mem.1, ht_eq1]
    have ht_eq2 : t = π.grid j₀ := by rw [hj₀_eq]; exact ht_eq1
    have hne : π.grid (j + 1) - π.grid j ≠ 0 := (π.step_pos hj).ne'
    rw [ht_eq2, hj₀_eq, sub_self, zero_div, zero_mul, eulerNode_succ]
    field_simp [hne]
    ring

/-- Pointwise identity on `[0, T]`: `eulerProcess - eulerInterp = gridEulerDiff - gridCondEulerDiff`
because the piecewise-linear drift interpolant cancels identically on every subinterval. -/
theorem eulerProcess_sub_eulerInterp_eq {Ω : Type*} (W : ℕ → ℝ≥0 → Ω → ℝ)
    (a : ℝ → ℝ → ℝ) (σ : ℝ → SeqL2) (x₀ : ℝ) (M : ℕ) {T : ℝ}
    (π : TimePartition T) {t : ℝ} (ht : t ∈ Icc 0 T) (ω : Ω) :
    eulerProcess W a σ x₀ M π t ω - eulerInterp W a σ x₀ M π t ω =
      gridEulerDiff W M π.steps π.grid σ t ω -
        gridCondEulerDiff W M π.steps π.grid σ t ω := by
  let j := π.subintervalIdx t
  have hj_lt : j < π.steps := π.subintervalIdx_lt t
  have hj_mem := π.mem_subintervalIdx ht
  rw [eulerProcess_eq_on_subinterval W a σ x₀ M π hj_lt hj_mem ω,
    eulerInterp_eq_on_subinterval W a σ x₀ M π hj_lt hj_mem ω,
    gridEulerDiff_eq_sum_of_mem_Icc W M π.steps π.strictMono σ hj_lt hj_mem ω,
    gridCondEulerDiff_eq_sum_of_mem_Icc W M π.steps π.strictMono σ hj_lt hj_mem ω,
    Finset.mul_sum]
  have hmul : ∑ m ∈ Finset.range M,
      ((t - π.grid j) / (π.grid (j + 1) - π.grid j)) *
        (σ (π.grid j) m * (W m (π.grid (j + 1)).toNNReal ω - W m (π.grid j).toNNReal ω)) =
      ∑ m ∈ Finset.range M, σ (π.grid j) m *
        (((t - π.grid j) / (π.grid (j + 1) - π.grid j)) *
          (W m (π.grid (j + 1)).toNNReal ω - W m (π.grid j).toNNReal ω)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hmul]
  ring

/-- Exact squared $L^2(\Omega \times [0, T])$ projection error between `eulerProcess` and
`eulerInterp`: `(1 / 6) * ∑ j < π.steps, ‖projL2 M (σ (π.grid j))‖ ^ 2 * (t_{j+1} - t_j) ^ 2`. -/
theorem l2ProcessNormSq_eulerProcess_sub_eulerInterp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    (a : ℝ → ℝ → ℝ) (σ : ℝ → SeqL2) (x₀ : ℝ) (M : ℕ) {T : ℝ}
    (π : TimePartition T) :
    l2ProcessNormSq P T
      (fun t ω ↦ eulerProcess W a σ x₀ M π t ω - eulerInterp W a σ x₀ M π t ω) =
      (1 / 6 : ℝ) * ∑ j ∈ Finset.range π.steps,
        ‖projL2 M (σ (π.grid j))‖ ^ 2 * (π.grid (j + 1) - π.grid j) ^ 2 := by
  rw [← l2ProcessNormSq_gridEulerDiff_sub_cond hW M π.steps π.grid_zero π.grid_last
    π.strictMono σ, l2ProcessNormSq_def, l2ProcessNormSq_def]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le π.pos_T.le] at ht
  rw [eulerProcess_sub_eulerInterp_eq W a σ x₀ M π ht ω]

end ContinuousEuler

/-! ### Section 2: Lemma 3 -/

section Lemma3

private lemma sq_add_le_two_sq_add_two_sq'' (a b : ℝ) :
    (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma sq_add_three_le (x y z : ℝ) :
    (x + y + z) ^ 2 ≤ 3 * x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]

private lemma one_add_le_exp' {x : ℝ} : 1 + x ≤ Real.exp x := by
  linarith [Real.add_one_le_exp x]

private lemma abs_eulerNode_sub_gridEulerDiff_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) (M : ℕ)
    (π : TimePartition T) {j : ℕ} (hj : j ≤ π.steps) (ω : Ω) :
    |eulerNode W a σ x₀ M π j ω -
        gridEulerDiff W M π.steps π.grid σ (π.grid j) ω| ≤
      (|x₀| + 1 + sSup ((fun q : ℝ≥0 ↦
        |gridEulerDiff W M π.steps π.grid σ (q : ℝ) ω|) '' Iic ⟨T, hσ.pos_T.le⟩)) *
        Real.exp (C₁ * T) := by
  let S_B : ℝ := sSup ((fun q : ℝ≥0 ↦
    |gridEulerDiff W M π.steps π.grid σ (q : ℝ) ω|) '' Iic ⟨T, hσ.pos_T.le⟩)
  have hcont_B : ContinuousOn (fun s : ℝ ↦ gridEulerDiff W M π.steps π.grid σ s ω) (Icc 0 T) :=
    (continuous_gridEulerDiff hW π σ M ω).continuousOn
  have hSB_nn : 0 ≤ S_B := zero_le_sSup_abs_Iic hσ.pos_T.le hcont_B
  have hSB_pt (s : ℝ) (hs : s ∈ Icc 0 T) :
      |gridEulerDiff W M π.steps π.grid σ s ω| ≤ S_B := by
    have hc' : ContinuousOn (fun r : ℝ ↦
        gridEulerDiff W M π.steps π.grid σ (r.toNNReal : ℝ) ω) (Icc 0 T) :=
      hcont_B.congr fun r hr ↦ by rw [Real.coe_toNNReal r hr.1]
    have h1 := sSup_abs_Iic_le (f := fun q : ℝ≥0 ↦
      gridEulerDiff W M π.steps π.grid σ (q : ℝ) ω) hσ.pos_T.le hc' hs
    rwa [Real.coe_toNNReal s hs.1] at h1
  let Y : ℕ → ℝ := fun i ↦
    eulerNode W a σ x₀ M π i ω - gridEulerDiff W M π.steps π.grid σ (π.grid i) ω
  have hZ : ∀ i ≤ π.steps, |Y i| + (1 + S_B) ≤ (|x₀| + 1 + S_B) * Real.exp (C₁ * π.grid i) := by
    intro i hi
    induction i with
    | zero =>
      have hY0 : Y 0 = x₀ := by
        simp [Y, gridEulerDiff_grid_eq_sum W M π.steps π.pos_steps π.strictMono σ
          (Nat.zero_le _)]
      rw [hY0, π.grid_zero, mul_zero, Real.exp_zero, mul_one]
      linarith
    | succ i ih =>
      have hi_lt : i < π.steps := Nat.lt_of_succ_le hi
      have hgi_mem := π.grid_mem_Icc hi_lt.le
      have hdt : 0 ≤ π.grid (i + 1) - π.grid i := (π.step_pos hi_lt).le
      have hY_succ : Y (i + 1) = Y i +
          a (π.grid i) (eulerNode W a σ x₀ M π i ω) * (π.grid (i + 1) - π.grid i) := by
        dsimp only [Y]
        rw [eulerNode_succ,
          gridEulerDiff_grid_eq_sum W M π.steps π.pos_steps π.strictMono σ hi ω,
          gridEulerDiff_grid_eq_sum W M π.steps π.pos_steps π.strictMono σ hi_lt.le ω,
          Finset.sum_range_succ]
        ring
      have hnode_bd : |eulerNode W a σ x₀ M π i ω| ≤ |Y i| + S_B := by
        have heq : eulerNode W a σ x₀ M π i ω =
            Y i + gridEulerDiff W M π.steps π.grid σ (π.grid i) ω := by dsimp only [Y]; ring
        rw [heq]
        exact (abs_add_le _ _).trans (add_le_add le_rfl (hSB_pt _ hgi_mem))
      have ha_lip := ha.abs_le hgi_mem (eulerNode W a σ x₀ M π i ω)
      have ha_bd : |a (π.grid i) (eulerNode W a σ x₀ M π i ω)| ≤
          C₁ * (|Y i| + (1 + S_B)) := by nlinarith [ha.pos_C₁]
      have hstep_bd : |Y (i + 1)| + (1 + S_B) ≤
          (1 + C₁ * (π.grid (i + 1) - π.grid i)) * (|Y i| + (1 + S_B)) := by
        have htri : |Y (i + 1)| ≤ |Y i| +
            |a (π.grid i) (eulerNode W a σ x₀ M π i ω)| * (π.grid (i + 1) - π.grid i) := by
          rw [hY_succ]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_nonneg hdt]
        nlinarith [ha.pos_C₁, hdt]
      calc |Y (i + 1)| + (1 + S_B)
          ≤ (1 + C₁ * (π.grid (i + 1) - π.grid i)) * (|Y i| + (1 + S_B)) := hstep_bd
        _ ≤ Real.exp (C₁ * (π.grid (i + 1) - π.grid i)) *
              ((|x₀| + 1 + S_B) * Real.exp (C₁ * π.grid i)) :=
            mul_le_mul one_add_le_exp' (ih hi_lt.le) (by positivity) (Real.exp_nonneg _)
        _ = (|x₀| + 1 + S_B) *
              (Real.exp (C₁ * (π.grid (i + 1) - π.grid i)) * Real.exp (C₁ * π.grid i)) := by ring
        _ = (|x₀| + 1 + S_B) * Real.exp (C₁ * π.grid (i + 1)) := by
            rw [← Real.exp_add]; congr 2; ring
  have hexp_T : Real.exp (C₁ * π.grid j) ≤ Real.exp (C₁ * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (π.grid_mem_Icc hj).2 ha.pos_C₁.le)
  calc |Y j| ≤ |Y j| + (1 + S_B) := by linarith
    _ ≤ (|x₀| + 1 + S_B) * Real.exp (C₁ * π.grid j) := hZ j hj
    _ ≤ (|x₀| + 1 + S_B) * Real.exp (C₁ * T) :=
        mul_le_mul_of_nonneg_left hexp_T (by positivity)

/-- Lemma 3: uniform $L^2(\Omega)$ second-moment bound on `[0, T]`
for `eulerProcess`, independent of the truncation level `M` and partition `π`. -/
theorem lemma_scheme_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (M : ℕ) (π : TimePartition T), ∀ t ∈ Icc 0 T,
      ∫ ω, |eulerProcess W a σ x₀ M π t ω| ^ 2 ∂P ≤ K := by
  have := hW.isProbabilityMeasure
  let A₀ : ℝ := (1 + C₁ * T) * ((|x₀| + 1) * Real.exp (C₁ * T) + 1)
  let B₀ : ℝ := (1 + C₁ * T) * (Real.exp (C₁ * T) + 1) + 1
  let K : ℝ := max 1 (2 * A₀ ^ 2 + 2 * B₀ ^ 2 * (4 * (C₂ * (1 + T)) ^ 2 * T))
  refine ⟨K, by positivity, fun M π t ht ↦ ?_⟩
  let S_B (ω : Ω) : ℝ := sSup ((fun q : ℝ≥0 ↦
    |gridEulerDiff W M π.steps π.grid σ (q : ℝ) ω|) '' Iic ⟨T, hσ.pos_T.le⟩)
  obtain ⟨hSB_mem, hSB_int⟩ := integral_sq_sSup_gridEulerDiff_le hW hσ π M
  let j := π.subintervalIdx t
  have hj_lt : j < π.steps := π.subintervalIdx_lt t
  have hj_mem := π.mem_subintervalIdx ht
  have hgj_mem := π.grid_mem_Icc hj_lt.le
  have hpt (ω : Ω) :
      |eulerProcess W a σ x₀ M π t ω| ^ 2 ≤ 2 * A₀ ^ 2 + 2 * B₀ ^ 2 * S_B ω ^ 2 := by
    have hcont_B : ContinuousOn (fun s : ℝ ↦ gridEulerDiff W M π.steps π.grid σ s ω) (Icc 0 T) :=
      (continuous_gridEulerDiff hW π σ M ω).continuousOn
    have hSB_nn : 0 ≤ S_B ω := zero_le_sSup_abs_Iic hσ.pos_T.le hcont_B
    have hSB_pt (s : ℝ) (hs : s ∈ Icc 0 T) :
        |gridEulerDiff W M π.steps π.grid σ s ω| ≤ S_B ω := by
      have hc' : ContinuousOn (fun r : ℝ ↦
          gridEulerDiff W M π.steps π.grid σ (r.toNNReal : ℝ) ω) (Icc 0 T) :=
        hcont_B.congr fun r hr ↦ by rw [Real.coe_toNNReal r hr.1]
      have h1 := sSup_abs_Iic_le (f := fun q : ℝ≥0 ↦
        gridEulerDiff W M π.steps π.grid σ (q : ℝ) ω) hσ.pos_T.le hc' hs
      rwa [Real.coe_toNNReal s hs.1] at h1
    let Yj : ℝ := eulerNode W a σ x₀ M π j ω -
      gridEulerDiff W M π.steps π.grid σ (π.grid j) ω
    have hYj_bd : |Yj| ≤ (|x₀| + 1 + S_B ω) * Real.exp (C₁ * T) :=
      abs_eulerNode_sub_gridEulerDiff_le hW ha hσ x₀ M π hj_lt.le ω
    have hnode_bd : |eulerNode W a σ x₀ M π j ω| ≤ |Yj| + S_B ω := by
      have heq : eulerNode W a σ x₀ M π j ω =
          Yj + gridEulerDiff W M π.steps π.grid σ (π.grid j) ω := by dsimp only [Yj]; ring
      rw [heq]
      exact (abs_add_le _ _).trans (add_le_add le_rfl (hSB_pt _ hgj_mem))
    have ha_lip := ha.abs_le hgj_mem (eulerNode W a σ x₀ M π j ω)
    have ha_bd : |a (π.grid j) (eulerNode W a σ x₀ M π j ω)| ≤
        C₁ * (1 + |Yj| + S_B ω) := by nlinarith [ha.pos_C₁]
    have hsub_eq : eulerProcess W a σ x₀ M π t ω -
        gridEulerDiff W M π.steps π.grid σ t ω =
        Yj + a (π.grid j) (eulerNode W a σ x₀ M π j ω) * (t - π.grid j) := by
      rw [eulerProcess_eq_on_subinterval W a σ x₀ M π hj_lt hj_mem ω]
      have hdiff := gridEulerDiff_sub_grid_eq_of_mem_Icc W M π.steps π.strictMono σ hj_lt hj_mem ω
      dsimp only [Yj]; linarith
    have hdt0 : 0 ≤ t - π.grid j := sub_nonneg.mpr hj_mem.1
    have hdtT : t - π.grid j ≤ T := by linarith [hgj_mem.1, ht.2]
    have htri1 : |eulerProcess W a σ x₀ M π t ω -
        gridEulerDiff W M π.steps π.grid σ t ω| ≤
        |Yj| + |a (π.grid j) (eulerNode W a σ x₀ M π j ω)| * (t - π.grid j) := by
      rw [hsub_eq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hdt0]
    have hprod_bd : |a (π.grid j) (eulerNode W a σ x₀ M π j ω)| * (t - π.grid j) ≤
        (C₁ * (1 + |Yj| + S_B ω)) * T :=
      mul_le_mul ha_bd hdtT hdt0 (mul_nonneg ha.pos_C₁.le (by linarith [abs_nonneg Yj]))
    have hYt_bd : |eulerProcess W a σ x₀ M π t ω -
        gridEulerDiff W M π.steps π.grid σ t ω| ≤ A₀ + (B₀ - 1) * S_B ω := by
      have h2 : (1 + C₁ * T) * |Yj| ≤
          (1 + C₁ * T) * ((|x₀| + 1 + S_B ω) * Real.exp (C₁ * T)) :=
        mul_le_mul_of_nonneg_left hYj_bd (by nlinarith [ha.pos_C₁, ha.pos_T])
      have h4 : (1 + C₁ * T) * ((|x₀| + 1 + S_B ω) * Real.exp (C₁ * T)) +
          (1 + C₁ * T) * (1 + S_B ω) = A₀ + (B₀ - 1) * S_B ω := by
        dsimp only [A₀, B₀]; ring
      nlinarith [hSB_nn]
    have habs : |eulerProcess W a σ x₀ M π t ω| ≤ A₀ + B₀ * S_B ω := by
      have htri2 := abs_add_le
        (eulerProcess W a σ x₀ M π t ω - gridEulerDiff W M π.steps π.grid σ t ω)
        (gridEulerDiff W M π.steps π.grid σ t ω)
      have hsum : (eulerProcess W a σ x₀ M π t ω - gridEulerDiff W M π.steps π.grid σ t ω) +
          gridEulerDiff W M π.steps π.grid σ t ω = eulerProcess W a σ x₀ M π t ω :=
        sub_add_cancel _ _
      rw [hsum] at htri2
      linarith [hSB_pt t ht]
    calc |eulerProcess W a σ x₀ M π t ω| ^ 2
        ≤ (A₀ + B₀ * S_B ω) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ ≤ 2 * A₀ ^ 2 + 2 * (B₀ * S_B ω) ^ 2 := sq_add_le_two_sq_add_two_sq'' _ _
      _ = 2 * A₀ ^ 2 + 2 * B₀ ^ 2 * S_B ω ^ 2 := by ring
  have hlhs_int : Integrable (fun ω ↦ |eulerProcess W a σ x₀ M π t ω| ^ 2) P := by
    simpa [sq_abs] using
      (stronglyMeasurable_and_memLp_eulerProcess hW ha σ x₀ M π ht).2.integrable_sq
  have hrhs1 : Integrable (fun _ : Ω ↦ 2 * A₀ ^ 2) P := integrable_const _
  have hrhs2 : Integrable (fun ω ↦ 2 * B₀ ^ 2 * S_B ω ^ 2) P := hSB_mem.integrable_sq.const_mul _
  calc ∫ ω, |eulerProcess W a σ x₀ M π t ω| ^ 2 ∂P
      ≤ ∫ ω, (2 * A₀ ^ 2 + 2 * B₀ ^ 2 * S_B ω ^ 2) ∂P :=
        integral_mono hlhs_int (hrhs1.add hrhs2) hpt
    _ = 2 * A₀ ^ 2 + 2 * B₀ ^ 2 * ∫ ω, S_B ω ^ 2 ∂P := by
        rw [integral_add hrhs1 hrhs2, integral_const, integral_const_mul]; simp
    _ ≤ 2 * A₀ ^ 2 + 2 * B₀ ^ 2 * (4 * (C₂ * (1 + T)) ^ 2 * T) := by gcongr
    _ ≤ K := le_max_right _ _

end Lemma3

/-! ### Section 3: Proposition 2, Theorem 1, and
product-$L^2$ bounds -/

section Prop2AndTheorem1

private lemma intervalIntegral_eq_sum_min_grid {T : ℝ} (π : TimePartition T) {t : ℝ}
    (ht : t ∈ Icc 0 T) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) :
    ∫ s in (0 : ℝ)..t, f s =
      ∑ j ∈ Finset.range π.steps, ∫ s in (min (π.grid j) t)..(min (π.grid (j + 1)) t), f s := by
  let b : ℕ → ℝ := fun j ↦ min (π.grid j) t
  have hb_mono {j : ℕ} (hj : j < π.steps) : b j ≤ b (j + 1) :=
    min_le_min_right t (π.monotoneOn hj.le (Nat.succ_le_of_lt hj) (Nat.le_succ j))
  have hb_mem {j : ℕ} (hj : j ≤ π.steps) : b j ∈ Icc 0 T :=
    ⟨le_min (π.grid_mem_Icc hj).1 ht.1, (min_le_right _ _).trans ht.2⟩
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := b)
    (f := f) (n := π.steps) fun j hj ↦
      (hf.mono (Icc_subset_Icc (hb_mem hj.le).1 (hb_mem (Nat.succ_le_of_lt hj)).2)
        ).intervalIntegrable_of_Icc (hb_mono hj)
  have hb0 : b 0 = 0 := by dsimp [b]; rw [π.grid_zero, min_eq_left ht.1]
  have hbk : b π.steps = t := by dsimp [b]; rw [π.grid_last, min_eq_right ht.2]
  rw [hb0, hbk] at hsum
  exact hsum.symm

private lemma sum_min_grid_steps_eq {T : ℝ} (π : TimePartition T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∑ j ∈ Finset.range π.steps, (min (π.grid (j + 1)) t - min (π.grid j) t) = t := by
  have htel (k : ℕ) :
      ∑ j ∈ Finset.range k, (min (π.grid (j + 1)) t - min (π.grid j) t) =
        min (π.grid k) t - min (π.grid 0) t := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  rw [htel π.steps, π.grid_last, π.grid_zero, min_eq_right ht.2, min_eq_left ht.1, sub_zero]

/-- Proposition 2: strong $L^2(\Omega)$
discretization error bound `sup_{0 ≤ t ≤ T} ‖X^M(t) - eulerProcess(t)‖_{L^2(Ω)} ≤ K₂ * π.meshSize`,
with `K₂ > 0` independent of truncation level `M` and partition `π`. -/
theorem prop_findim {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) :
    ∃ K₂ : ℝ, 0 < K₂ ∧ ∀ (M : ℕ) (π : TimePartition T), ∀ t ∈ Icc 0 T,
      Real.sqrt (∫ ω, |truncSol ℱ W P T a σ x₀ M t ω -
        eulerProcess W a σ x₀ M π t ω| ^ 2 ∂P) ≤ K₂ * π.meshSize := by
  have := hW.isProbabilityMeasure
  obtain ⟨K_drift, hKd_pos, hKd⟩ := integral_sq_drift_step_error_le hW ha hσ x₀
  let A : ℝ := 3 * (K_drift + 2 * C₂ ^ 2 * T)
  let B : ℝ := 3 * C₁ ^ 2 * T
  let K₂ : ℝ := Real.sqrt (A * (1 + B * T * Real.exp (B * T))) + 1
  have hA_pos : 0 < A := by dsimp only [A]; positivity [hKd_pos, hσ.pos_C₂, hσ.pos_T]
  have hB_pos : 0 < B := by dsimp only [B]; positivity [ha.pos_C₁, ha.pos_T]
  have hK₂_pos : 0 < K₂ := by dsimp only [K₂]; positivity
  refine ⟨K₂, hK₂_pos, fun M π t ht ↦ ?_⟩
  let X (s : ℝ) (ω : Ω) : ℝ := truncSol ℱ W P T a σ x₀ M s ω
  let E (s : ℝ) (ω : Ω) : ℝ := eulerProcess W a σ x₀ M π s ω
  let D_node (j : ℕ) : ℝ := ∫ ω, |X (π.grid j) ω - eulerNode W a σ x₀ M π j ω| ^ 2 ∂P
  have hD_int (j : ℕ) (hj : j ≤ π.steps) :
      Integrable (fun ω ↦ |X (π.grid j) ω - eulerNode W a σ x₀ M π j ω| ^ 2) P := by
    have hg := π.grid_mem_Icc hj
    simpa [X, sq_abs] using ((memLp_truncSol hW ha hσ x₀ M hg).sub
      (stronglyMeasurable_and_memLp_eulerNode hW ha σ x₀ M π hj).2).integrable_sq
  have hD_nn (j : ℕ) : 0 ≤ D_node j := integral_nonneg fun _ ↦ sq_nonneg _
  -- Step 1: Uniform slice inequality at any u ∈ [0, T]:
  have hslice (u : ℝ) (hu : u ∈ Icc 0 T) :
      ∫ ω, |X u ω - E u ω| ^ 2 ∂P ≤
        A * π.meshSize ^ 2 +
          B * ∑ j ∈ Finset.range π.steps,
            D_node j * (min (π.grid (j + 1)) u - min (π.grid j) u) := by
    let Δu (j : ℕ) : ℝ := min (π.grid (j + 1)) u - min (π.grid j) u
    have hΔu_nn (j : ℕ) (hj : j < π.steps) : 0 ≤ Δu j :=
      sub_nonneg.mpr (min_le_min_right u
        (π.monotoneOn hj.le (Nat.succ_le_of_lt hj) (Nat.le_succ j)))
    let ErrDr (ω : Ω) : ℝ := ∑ j ∈ Finset.range π.steps,
      ∫ s in (min (π.grid j) u)..(min (π.grid (j + 1)) u),
        (a s (X s ω) - a (π.grid j) (X (π.grid j) ω))
    let ErrDiff (ω : Ω) : ℝ :=
      wienerInt ℱ W P T σ M u.toNNReal ω - gridEulerDiff W M π.steps π.grid σ u ω
    have hpt (ω : Ω) : |X u ω - E u ω| ^ 2 ≤
        3 * (ErrDr ω) ^ 2 +
          3 * C₁ ^ 2 * T * (∑ j ∈ Finset.range π.steps,
            |X (π.grid j) ω - eulerNode W a σ x₀ M π j ω| ^ 2 * Δu j) +
          3 * (ErrDiff ω) ^ 2 := by
      have hsol := solvesTimeDepAdditiveEqOn_truncSol hW ha hσ x₀ M ω
      have hc_a : ContinuousOn (fun s ↦ a s (X s ω)) (Icc 0 T) :=
        ha.cont_uncurry.comp (continuousOn_id.prodMk hsol.1) fun _ hr ↦ ⟨hr, mem_univ _⟩
      have hu_sol := hsol.2 u hu
      dsimp only at hu_sol
      rw [Real.toNNReal_zero, wienerInt_zero, sub_zero] at hu_sol
      have hint_split := intervalIntegral_eq_sum_min_grid π hu hc_a
      have hdecomp : X u ω - E u ω =
          ErrDr ω +
            (∑ j ∈ Finset.range π.steps,
              (a (π.grid j) (X (π.grid j) ω) - a (π.grid j) (eulerNode W a σ x₀ M π j ω)) *
                Δu j) +
            ErrDiff ω := by
        have hE_eq := eulerProcess_eq_add_gridEulerDiff W a σ x₀ M π hu ω
        have hsum_dr : (∑ j ∈ Finset.range π.steps,
            ∫ s in (min (π.grid j) u)..(min (π.grid (j + 1)) u), a s (X s ω)) -
            (∑ j ∈ Finset.range π.steps,
              a (π.grid j) (X (π.grid j) ω) * Δu j) = ErrDr ω := by
          dsimp only [ErrDr, Δu]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_lt : j < π.steps := Finset.mem_range.mp hj
          have hle_j : min (π.grid j) u ≤ min (π.grid (j + 1)) u :=
            min_le_min_right u (π.monotoneOn hj_lt.le (Nat.succ_le_of_lt hj_lt) (Nat.le_succ j))
          have hsub_j : Icc (min (π.grid j) u) (min (π.grid (j + 1)) u) ⊆ Icc 0 T :=
            Icc_subset_Icc (le_min (π.grid_mem_Icc hj_lt.le).1 hu.1)
              ((min_le_right _ _).trans hu.2)
          have hi_a : IntervalIntegrable (fun s ↦ a s (X s ω)) volume
              (min (π.grid j) u) (min (π.grid (j + 1)) u) :=
            (hc_a.mono hsub_j).intervalIntegrable_of_Icc hle_j
          rw [intervalIntegral.integral_sub hi_a intervalIntegrable_const,
            intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        have hsum_diff : (∑ j ∈ Finset.range π.steps,
            a (π.grid j) (X (π.grid j) ω) * Δu j) -
            (∑ j ∈ Finset.range π.steps,
              a (π.grid j) (eulerNode W a σ x₀ M π j ω) * Δu j) =
            ∑ j ∈ Finset.range π.steps,
              (a (π.grid j) (X (π.grid j) ω) - a (π.grid j) (eulerNode W a σ x₀ M π j ω)) *
                Δu j := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        dsimp only [X, E, ErrDiff, Δu] at hu_sol hint_split hE_eq ⊢
        linarith
      rw [sq_abs, hdecomp]
      have h3 := sq_add_three_le (ErrDr ω)
        (∑ j ∈ Finset.range π.steps,
          (a (π.grid j) (X (π.grid j) ω) - a (π.grid j) (eulerNode W a σ x₀ M π j ω)) * Δu j)
        (ErrDiff ω)
      have hcs : (∑ j ∈ Finset.range π.steps,
          (a (π.grid j) (X (π.grid j) ω) - a (π.grid j) (eulerNode W a σ x₀ M π j ω)) *
            Δu j) ^ 2 ≤
          C₁ ^ 2 * T * ∑ j ∈ Finset.range π.steps,
            |X (π.grid j) ω - eulerNode W a σ x₀ M π j ω| ^ 2 * Δu j := by
        let f_j (j : ℕ) : ℝ :=
          (a (π.grid j) (X (π.grid j) ω) - a (π.grid j) (eulerNode W a σ x₀ M π j ω)) *
            Real.sqrt (Δu j)
        let g_j (j : ℕ) : ℝ := Real.sqrt (Δu j)
        have hfg : ∑ j ∈ Finset.range π.steps,
            (a (π.grid j) (X (π.grid j) ω) - a (π.grid j) (eulerNode W a σ x₀ M π j ω)) *
              Δu j = ∑ j ∈ Finset.range π.steps, f_j j * g_j j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          dsimp only [f_j, g_j]
          rw [mul_assoc, ← sq, Real.sq_sqrt (hΔu_nn j (Finset.mem_range.mp hj))]
        rw [hfg]
        have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range π.steps) f_j g_j
        have hsum_g : ∑ j ∈ Finset.range π.steps, (g_j j) ^ 2 = u := by
          rw [← sum_min_grid_steps_eq π hu]
          exact Finset.sum_congr rfl fun j hj ↦ Real.sq_sqrt (hΔu_nn j (Finset.mem_range.mp hj))
        have hsum_f : ∑ j ∈ Finset.range π.steps, (f_j j) ^ 2 ≤
            C₁ ^ 2 * ∑ j ∈ Finset.range π.steps,
              |X (π.grid j) ω - eulerNode W a σ x₀ M π j ω| ^ 2 * Δu j := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_lt : j < π.steps := Finset.mem_range.mp hj
          have hlip := ha.a3 (π.grid j) (π.grid_mem_Icc hj_lt.le) (X (π.grid j) ω)
            (eulerNode W a σ x₀ M π j ω)
          have hlip_sq := pow_le_pow_left₀ (abs_nonneg _) hlip 2
          rw [sq_abs] at hlip_sq
          dsimp only [f_j]
          rw [mul_pow, Real.sq_sqrt (hΔu_nn j hj_lt)]
          calc (a (π.grid j) (X (π.grid j) ω) -
                a (π.grid j) (eulerNode W a σ x₀ M π j ω)) ^ 2 * Δu j
              ≤ (C₁ * |X (π.grid j) ω - eulerNode W a σ x₀ M π j ω|) ^ 2 * Δu j :=
                mul_le_mul_of_nonneg_right hlip_sq (hΔu_nn j hj_lt)
            _ = C₁ ^ 2 * (|X (π.grid j) ω - eulerNode W a σ x₀ M π j ω| ^ 2 * Δu j) := by ring
        rw [hsum_g] at hcauchy
        calc (∑ j ∈ Finset.range π.steps, f_j j * g_j j) ^ 2
            ≤ (∑ j ∈ Finset.range π.steps, (f_j j) ^ 2) * u := hcauchy
          _ ≤ (C₁ ^ 2 * ∑ j ∈ Finset.range π.steps,
                |X (π.grid j) ω - eulerNode W a σ x₀ M π j ω| ^ 2 * Δu j) * T :=
              mul_le_mul hsum_f hu.2 hu.1 (mul_nonneg (sq_nonneg _)
                (Finset.sum_nonneg fun j hj ↦ mul_nonneg (sq_nonneg _)
                  (hΔu_nn j (Finset.mem_range.mp hj))))
          _ = C₁ ^ 2 * T * ∑ j ∈ Finset.range π.steps,
                |X (π.grid j) ω - eulerNode W a σ x₀ M π j ω| ^ 2 * Δu j := by ring
      linarith
    have hlhs_i : Integrable (fun ω ↦ |X u ω - E u ω| ^ 2) P := by
      simpa [X, E, sq_abs] using ((memLp_truncSol hW ha hσ x₀ M hu).sub
        (stronglyMeasurable_and_memLp_eulerProcess hW ha σ x₀ M π hu).2).integrable_sq
    obtain ⟨hdr_i, hdr_bd⟩ := hKd M π u hu
    have hmid_i : Integrable (fun ω ↦ ∑ j ∈ Finset.range π.steps,
        |X (π.grid j) ω - eulerNode W a σ x₀ M π j ω| ^ 2 * Δu j) P :=
      integrable_finset_sum_eu _ fun j hj ↦ (hD_int j (Finset.mem_range.mp hj).le).mul_const _
    have hdiff_i : Integrable (fun ω ↦ (ErrDiff ω) ^ 2) P := by
      simpa [ErrDiff] using (((isCylindricalHSWienerIntegral_wienerInt hW hσ M
        ).hasContinuousSupMoment.memLp_eval (Real.toNNReal_le_iff_le_coe.mpr hu.2)).sub
        (stronglyMeasurable_and_memLp_gridEulerDiff hW π σ M u).2).integrable_sq
    have hrhs_i : Integrable (fun ω ↦
        3 * (ErrDr ω) ^ 2 +
          3 * C₁ ^ 2 * T * (∑ j ∈ Finset.range π.steps,
            |X (π.grid j) ω - eulerNode W a σ x₀ M π j ω| ^ 2 * Δu j) +
          3 * (ErrDiff ω) ^ 2) P :=
      ((((hdr_i.const_mul 3).add (hmid_i.const_mul (3 * C₁ ^ 2 * T))).add
        (hdiff_i.const_mul 3)).congr (Eventually.of_forall fun _ ↦ rfl))
    have hint_mono := integral_mono hlhs_i hrhs_i hpt
    have hadd1 := integral_add
      (((hdr_i.const_mul 3).add (hmid_i.const_mul (3 * C₁ ^ 2 * T))).congr
        (Eventually.of_forall fun _ ↦ rfl))
      (hdiff_i.const_mul 3)
    have hadd2 := integral_add (hdr_i.const_mul 3) (hmid_i.const_mul (3 * C₁ ^ 2 * T))
    dsimp only [Pi.add_apply] at hadd1 hadd2
    rw [hadd1, hadd2, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_finset_sum_eu
        (f := fun j ω ↦ |X (π.grid j) ω - eulerNode W a σ x₀ M π j ω| ^ 2 * Δu j)
        _ fun j hj ↦ (hD_int j (Finset.mem_range.mp hj).le).mul_const _] at hint_mono
    have hmid_eq : ∑ j ∈ Finset.range π.steps,
        (∫ ω, |X (π.grid j) ω - eulerNode W a σ x₀ M π j ω| ^ 2 * Δu j ∂P) =
        ∑ j ∈ Finset.range π.steps, D_node j * Δu j :=
      Finset.sum_congr rfl fun j _ ↦ integral_mul_const _ _
    rw [hmid_eq] at hint_mono
    have hdiff_bd : ∫ ω, (ErrDiff ω) ^ 2 ∂P ≤ 2 * C₂ ^ 2 * T * π.meshSize ^ 2 := by
      simpa [ErrDiff, sq_abs] using integral_sq_wienerInt_sub_gridEulerDiff_le hW hσ π M hu
    dsimp only [A, B, Δu] at hint_mono ⊢
    linarith
  -- Step 2: Discrete Grönwall induction on grid nodes m ≤ π.steps:
  let S_gr (m : ℕ) : ℝ :=
    A * π.meshSize ^ 2 + B * ∑ j ∈ Finset.range m, D_node j * (π.grid (j + 1) - π.grid j)
  have hDm_le_Sm (m : ℕ) (hm : m ≤ π.steps) : D_node m ≤ S_gr m := by
    have hgm := hslice (π.grid m) (π.grid_mem_Icc hm)
    have hlhs_eq : ∫ ω, |X (π.grid m) ω - E (π.grid m) ω| ^ 2 ∂P = D_node m := by
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [E]
      rw [eulerProcess_grid W a σ x₀ M π hm ω]
    rw [hlhs_eq] at hgm
    refine hgm.trans_eq ?_
    dsimp only [S_gr]
    congr 2
    rw [← Finset.sum_range_add_sum_Ico _ hm]
    have h1 : ∑ j ∈ Finset.range m,
        D_node j * (min (π.grid (j + 1)) (π.grid m) - min (π.grid j) (π.grid m)) =
        ∑ j ∈ Finset.range m, D_node j * (π.grid (j + 1) - π.grid j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j < m := Finset.mem_range.mp hj
      have hle1 : π.grid (j + 1) ≤ π.grid m :=
        π.monotoneOn ((Nat.succ_le_of_lt hjm).trans hm) hm (Nat.succ_le_of_lt hjm)
      have hle0 : π.grid j ≤ π.grid m :=
        (π.monotoneOn (hjm.le.trans hm) ((Nat.succ_le_of_lt hjm).trans hm)
          (Nat.le_succ j)).trans hle1
      rw [min_eq_left hle1, min_eq_left hle0]
    have h2 : ∑ j ∈ Finset.Ico m π.steps,
        D_node j * (min (π.grid (j + 1)) (π.grid m) - min (π.grid j) (π.grid m)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      have hle0 : π.grid m ≤ π.grid j := π.monotoneOn hm hj.2.le hj.1
      have hle1 : π.grid m ≤ π.grid (j + 1) :=
        hle0.trans (π.monotoneOn hj.2.le (Nat.succ_le_of_lt hj.2) (Nat.le_succ j))
      rw [min_eq_right hle1, min_eq_right hle0, sub_self, mul_zero]
    rw [h1, h2, add_zero]
  have hSm_gron : ∀ m ≤ π.steps, S_gr m ≤ A * π.meshSize ^ 2 * Real.exp (B * π.grid m) := by
    intro m hm
    induction m with
    | zero => simp [S_gr, π.grid_zero]
    | succ m ih =>
      have hm_lt : m < π.steps := Nat.lt_of_succ_le hm
      have hdt : 0 ≤ π.grid (m + 1) - π.grid m := (π.step_pos hm_lt).le
      have hSm_nn : 0 ≤ S_gr m := (hD_nn m).trans (hDm_le_Sm m hm_lt.le)
      have hstep : S_gr (m + 1) ≤ S_gr m * (1 + B * (π.grid (m + 1) - π.grid m)) := by
        have hrec : S_gr (m + 1) = S_gr m + B * D_node m * (π.grid (m + 1) - π.grid m) := by
          dsimp only [S_gr]; rw [Finset.sum_range_succ]; ring
        have hDm := hDm_le_Sm m hm_lt.le
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hDm hB_pos.le) hdt
        linarith
      calc S_gr (m + 1)
          ≤ S_gr m * (1 + B * (π.grid (m + 1) - π.grid m)) := hstep
        _ ≤ (A * π.meshSize ^ 2 * Real.exp (B * π.grid m)) *
              Real.exp (B * (π.grid (m + 1) - π.grid m)) :=
            mul_le_mul (ih hm_lt.le) one_add_le_exp' (by positivity) (by positivity)
        _ = A * π.meshSize ^ 2 *
              (Real.exp (B * π.grid m) * Real.exp (B * (π.grid (m + 1) - π.grid m))) := by ring
        _ = A * π.meshSize ^ 2 * Real.exp (B * π.grid (m + 1)) := by
            rw [← Real.exp_add]; congr 2; ring
  -- Step 3: Substitute D_node j ≤ A * meshSize^2 * exp(B * T) into slice u = t:
  have ht_bd : ∫ ω, |X t ω - E t ω| ^ 2 ∂P ≤ (K₂ * π.meshSize) ^ 2 := by
    have h1 := hslice t ht
    have hDj_bd (j : ℕ) (hj : j ∈ Finset.range π.steps) :
        D_node j * (min (π.grid (j + 1)) t - min (π.grid j) t) ≤
          (A * π.meshSize ^ 2 * Real.exp (B * T)) *
            (min (π.grid (j + 1)) t - min (π.grid j) t) := by
      have hj_lt : j < π.steps := Finset.mem_range.mp hj
      have hΔ_nn : 0 ≤ min (π.grid (j + 1)) t - min (π.grid j) t :=
        sub_nonneg.mpr (min_le_min_right t
          (π.monotoneOn hj_lt.le (Nat.succ_le_of_lt hj_lt) (Nat.le_succ j)))
      have hexp : Real.exp (B * π.grid j) ≤ Real.exp (B * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (π.grid_mem_Icc hj_lt.le).2 hB_pos.le)
      have hDj : D_node j ≤ A * π.meshSize ^ 2 * Real.exp (B * T) :=
        (hDm_le_Sm j hj_lt.le).trans ((hSm_gron j hj_lt.le).trans
          (mul_le_mul_of_nonneg_left hexp (by positivity)))
      exact mul_le_mul_of_nonneg_right hDj hΔ_nn
    have hsum_le := (Finset.sum_le_sum hDj_bd).trans_eq
      (by rw [← Finset.mul_sum, sum_min_grid_steps_eq π ht])
    have ht_le_T : (A * π.meshSize ^ 2 * Real.exp (B * T)) * t ≤
        (A * π.meshSize ^ 2 * Real.exp (B * T)) * T :=
      mul_le_mul_of_nonneg_left ht.2 (by positivity)
    have hraw : ∫ ω, |X t ω - E t ω| ^ 2 ∂P ≤
        A * (1 + B * T * Real.exp (B * T)) * π.meshSize ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left (hsum_le.trans ht_le_T) hB_pos.le
      linarith
    have hK₂_sq : A * (1 + B * T * Real.exp (B * T)) ≤ K₂ ^ 2 := by
      have hnn : 0 ≤ A * (1 + B * T * Real.exp (B * T)) :=
        mul_nonneg hA_pos.le (add_nonneg zero_le_one
          (mul_nonneg (mul_nonneg hB_pos.le hσ.pos_T.le) (Real.exp_pos _).le))
      have hle_sqrt : Real.sqrt (A * (1 + B * T * Real.exp (B * T))) ≤ K₂ := by
        dsimp only [K₂]; linarith
      calc A * (1 + B * T * Real.exp (B * T))
          = (Real.sqrt (A * (1 + B * T * Real.exp (B * T)))) ^ 2 := (Real.sq_sqrt hnn).symm
        _ ≤ K₂ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle_sqrt 2
    exact hraw.trans ((mul_le_mul_of_nonneg_right hK₂_sq (sq_nonneg _)).trans_eq (by ring))
  calc Real.sqrt (∫ ω, |X t ω - E t ω| ^ 2 ∂P)
      ≤ Real.sqrt ((K₂ * π.meshSize) ^ 2) := Real.sqrt_le_sqrt ht_bd
    _ = K₂ * π.meshSize := Real.sqrt_sq (mul_nonneg hK₂_pos.le π.meshSize_pos.le)

/-- Theorem 1: global strong $L^2(\Omega)$ upper error bound
`sup_{0 ≤ t ≤ T} ‖X(t) - eulerProcess(t)‖_{L^2(Ω)} ≤ K * (π.meshSize + δ M)`, independent of `M`
and `π`. -/
theorem upper_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (M : ℕ) (π : TimePartition T), ∀ t ∈ Icc 0 T,
      Real.sqrt (∫ ω, |sol ℱ W P T a σ x₀ t ω -
        eulerProcess W a σ x₀ M π t ω| ^ 2 ∂P) ≤ K * (π.meshSize + δ M) := by
  have := hW.isProbabilityMeasure
  obtain ⟨K₁, hK₁_pos, hK₁⟩ := prop_infdim hW ha hσ x₀
  obtain ⟨K₂, hK₂_pos, hK₂⟩ := prop_findim hW ha hσ x₀
  let K : ℝ := max K₁ K₂ * 2
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK_pos, fun M π t ht ↦ ?_⟩
  have h1_sq : ∫ ω, |sol ℱ W P T a σ x₀ t ω - truncSol ℱ W P T a σ x₀ M t ω| ^ 2 ∂P ≤
      (K₁ * δ M) ^ 2 := by
    have h1 := hK₁ M t ht
    have hnn : 0 ≤ ∫ ω, |sol ℱ W P T a σ x₀ t ω - truncSol ℱ W P T a σ x₀ M t ω| ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hp := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt hnn] at hp
  have h2_sq : ∫ ω, |truncSol ℱ W P T a σ x₀ M t ω - eulerProcess W a σ x₀ M π t ω| ^ 2 ∂P ≤
      (K₂ * π.meshSize) ^ 2 := by
    have h2 := hK₂ M π t ht
    have hnn : 0 ≤ ∫ ω,
        |truncSol ℱ W P T a σ x₀ M t ω - eulerProcess W a σ x₀ M π t ω| ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hp := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rwa [Real.sq_sqrt hnn] at hp
  have hi1 : Integrable
      (fun ω ↦ |sol ℱ W P T a σ x₀ t ω - truncSol ℱ W P T a σ x₀ M t ω| ^ 2) P := by
    simpa [sq_abs] using
      ((memLp_sol hW ha hσ x₀ ht).sub (memLp_truncSol hW ha hσ x₀ M ht)).integrable_sq
  have hi2 : Integrable
      (fun ω ↦ |truncSol ℱ W P T a σ x₀ M t ω - eulerProcess W a σ x₀ M π t ω| ^ 2) P := by
    simpa [sq_abs] using ((memLp_truncSol hW ha hσ x₀ M ht).sub
      (stronglyMeasurable_and_memLp_eulerProcess hW ha σ x₀ M π ht).2).integrable_sq
  have hi0 : Integrable
      (fun ω ↦ |sol ℱ W P T a σ x₀ t ω - eulerProcess W a σ x₀ M π t ω| ^ 2) P := by
    simpa [sq_abs] using ((memLp_sol hW ha hσ x₀ ht).sub
      (stronglyMeasurable_and_memLp_eulerProcess hW ha σ x₀ M π ht).2).integrable_sq
  have htot_sq : ∫ ω, |sol ℱ W P T a σ x₀ t ω - eulerProcess W a σ x₀ M π t ω| ^ 2 ∂P ≤
      (K * (π.meshSize + δ M)) ^ 2 := by
    have hmono := integral_mono hi0 ((hi1.const_mul 2).add (hi2.const_mul 2)) fun ω ↦ by
      dsimp only [Pi.add_apply]
      rw [sq_abs, sq_abs, sq_abs]
      have hsplit : sol ℱ W P T a σ x₀ t ω - eulerProcess W a σ x₀ M π t ω =
          (sol ℱ W P T a σ x₀ t ω - truncSol ℱ W P T a σ x₀ M t ω) +
          (truncSol ℱ W P T a σ x₀ M t ω - eulerProcess W a σ x₀ M π t ω) := by ring
      rw [hsplit]
      exact sq_add_le_two_sq_add_two_sq'' _ _
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2), integral_const_mul,
      integral_const_mul] at hmono
    have hK₁_le : K₁ ≤ max K₁ K₂ := le_max_left _ _
    have hK₂_le : K₂ ≤ max K₁ K₂ := le_max_right _ _
    have hp1 : (K₁ * δ M) ^ 2 ≤ (max K₁ K₂) ^ 2 * (δ M) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity [hK₁_pos.le, (hσ.decay.pos M).le])
        (mul_le_mul_of_nonneg_right hK₁_le (hσ.decay.pos M).le) 2
      linarith [show (max K₁ K₂ * δ M) ^ 2 = (max K₁ K₂) ^ 2 * (δ M) ^ 2 by ring]
    have hp2 : (K₂ * π.meshSize) ^ 2 ≤ (max K₁ K₂) ^ 2 * π.meshSize ^ 2 := by
      have := pow_le_pow_left₀ (by positivity [hK₂_pos.le, π.meshSize_pos.le])
        (mul_le_mul_of_nonneg_right hK₂_le π.meshSize_pos.le) 2
      linarith [show (max K₁ K₂ * π.meshSize) ^ 2 = (max K₁ K₂) ^ 2 * π.meshSize ^ 2 by ring]
    have hsum_sq : 2 * (δ M) ^ 2 + 2 * π.meshSize ^ 2 ≤ 4 * (π.meshSize + δ M) ^ 2 := by
      nlinarith [π.meshSize_pos, hσ.decay.pos M, sq_nonneg (π.meshSize - δ M)]
    have hcomb : 2 * ((max K₁ K₂) ^ 2 * (δ M) ^ 2) + 2 * ((max K₁ K₂) ^ 2 * π.meshSize ^ 2) ≤
        (K * (π.meshSize + δ M)) ^ 2 := by
      calc 2 * ((max K₁ K₂) ^ 2 * (δ M) ^ 2) + 2 * ((max K₁ K₂) ^ 2 * π.meshSize ^ 2)
          = (max K₁ K₂) ^ 2 * (2 * (δ M) ^ 2 + 2 * π.meshSize ^ 2) := by ring
        _ ≤ (max K₁ K₂) ^ 2 * (4 * (π.meshSize + δ M) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)
        _ = (K * (π.meshSize + δ M)) ^ 2 := by dsimp only [K]; ring
    linarith
  have hK_nn : 0 ≤ K * (π.meshSize + δ M) :=
    mul_nonneg hK_pos.le (add_nonneg π.meshSize_pos.le (hσ.decay.pos M).le)
  calc Real.sqrt (∫ ω, |sol ℱ W P T a σ x₀ t ω - eulerProcess W a σ x₀ M π t ω| ^ 2 ∂P)
      ≤ Real.sqrt ((K * (π.meshSize + δ M)) ^ 2) := Real.sqrt_le_sqrt htot_sq
    _ = K * (π.meshSize + δ M) := Real.sqrt_sq hK_nn

private lemma memLp_two_prod_Ioc_of_cont_sm_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T K : ℝ} (hT : 0 ≤ T) {Y : ℝ → Ω → ℝ}
    (hcont : ∀ ω, ContinuousOn (fun t ↦ Y t ω) (Icc 0 T))
    (hsm : ∀ t ∈ Icc 0 T, StronglyMeasurable (Y t))
    (hmem : ∀ t ∈ Icc 0 T, MemLp (Y t) 2 P)
    (hbd : ∀ t ∈ Icc 0 T, ∫ ω, (Y t ω) ^ 2 ∂P ≤ K) :
    MemLp (fun p : Ω × ℝ ↦ Y p.2 p.1) 2 (P.prod (volume.restrict (Ioc 0 T))) := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 T)
  have : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  let Y_clamp : ℝ → Ω → ℝ := fun t ω ↦ Y (max 0 (min t T)) ω
  have hclamp_mem (t : ℝ) : max 0 (min t T) ∈ Icc 0 T :=
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hY_joint : StronglyMeasurable (fun p : Ω × ℝ ↦ Y_clamp p.2 p.1) := by
    have hcara : StronglyMeasurable (Function.uncurry Y_clamp) :=
      stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
        (fun ω ↦ (hcont ω).comp_continuous
          (continuous_const.max (continuous_id.min continuous_const)) hclamp_mem)
        (fun t ↦ hsm _ (hclamp_mem t))
    exact hcara.comp_measurable measurable_swap
  have haesm : AEStronglyMeasurable (fun p : Ω × ℝ ↦ Y p.2 p.1) (P.prod ν) := by
    refine hY_joint.aestronglyMeasurable.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
      with p hp
    dsimp only [Y_clamp]
    rw [min_eq_left hp.2, max_eq_right hp.1.le]
  rw [memLp_two_iff_integrable_sq haesm,
    integrable_prod_iff' ((haesm.pow 2).congr (g := fun x : Ω × ℝ ↦ (Y x.2 x.1) ^ 2)
      (Eventually.of_forall fun _ ↦ rfl))]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hmem t (Ioc_subset_Icc_self ht)).integrable_sq
  · refine (integrable_const K).mono' ?_ ?_
    · refine ((hY_joint.pow 2).norm.integral_prod_left' (μ := P)).aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      change ‖(Y_clamp t ω) ^ 2‖ = ‖(Y t ω) ^ 2‖
      dsimp only [Y_clamp]
      rw [min_eq_left ht.2, max_eq_right ht.1.le]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact hbd t (Ioc_subset_Icc_self ht)

/-- Product $L^2(\Omega \times (0, T])$ membership of `sol`. -/
theorem memLp_prod_sol {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) :
    MemLp (fun p : Ω × ℝ ↦ sol ℱ W P T a σ x₀ p.2 p.1) 2
      (P.prod (volume.restrict (Ioc 0 T))) := by
  have := hW.isProbabilityMeasure
  obtain ⟨K, hK_pos, hK⟩ := lemma_sol_regularity_inf hW ha hσ x₀
  refine memLp_two_prod_Ioc_of_cont_sm_bound (K := 2 * (K * T) + 2 * x₀ ^ 2) hσ.pos_T.le
    (continuousOn_sol hW ha hσ x₀)
    (fun t ht ↦ (stronglyMeasurable_sol hW ha hσ x₀ ht.1 ht.2).mono (ℱ.le _))
    (fun t ht ↦ memLp_sol hW ha hσ x₀ ht) (fun t ht ↦ ?_)
  have hi_t : Integrable (fun ω ↦ (sol ℱ W P T a σ x₀ t ω) ^ 2) P :=
    (memLp_sol hW ha hσ x₀ ht).integrable_sq
  have hi_sub : Integrable (fun ω ↦ |sol ℱ W P T a σ x₀ t ω - sol ℱ W P T a σ x₀ 0 ω| ^ 2) P := by
    simpa [sq_abs] using ((memLp_sol hW ha hσ x₀ ht).sub
      (memLp_sol hW ha hσ x₀ ⟨le_rfl, ha.pos_T.le⟩)).integrable_sq
  have hmono := integral_mono hi_t ((hi_sub.const_mul 2).add (integrable_const (2 * x₀ ^ 2)))
    fun ω ↦ by
      dsimp only [Pi.add_apply]
      rw [sol_zero, sq_abs]
      have hsplit : sol ℱ W P T a σ x₀ t ω = (sol ℱ W P T a σ x₀ t ω - x₀) + x₀ := by ring
      conv_lhs => rw [hsplit]
      exact sq_add_le_two_sq_add_two_sq'' _ _
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add (hi_sub.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const] at hmono
  simp only [probReal_univ, one_smul] at hmono
  have hreg := hK 0 ⟨le_rfl, ha.pos_T.le⟩ t ht
  rw [sub_zero, abs_of_nonneg ht.1] at hreg
  have htT : K * t ≤ K * T := mul_le_mul_of_nonneg_left ht.2 hK_pos.le
  linarith

/-- Product $L^2(\Omega \times (0, T])$ membership of `truncSol`. -/
theorem memLp_prod_truncSol {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) (M : ℕ) :
    MemLp (fun p : Ω × ℝ ↦ truncSol ℱ W P T a σ x₀ M p.2 p.1) 2
      (P.prod (volume.restrict (Ioc 0 T))) := by
  have := hW.isProbabilityMeasure
  obtain ⟨K, hK_pos, hK⟩ := lemma_sol_regularity_trunc hW ha hσ x₀
  refine memLp_two_prod_Ioc_of_cont_sm_bound (K := 2 * (K * T) + 2 * x₀ ^ 2) hσ.pos_T.le
    (continuousOn_truncSol hW ha hσ x₀ M)
    (fun t ht ↦ (stronglyMeasurable_truncSol hW ha hσ x₀ M ht.1 ht.2).mono (ℱ.le _))
    (fun t ht ↦ memLp_truncSol hW ha hσ x₀ M ht) (fun t ht ↦ ?_)
  have hi_t : Integrable (fun ω ↦ (truncSol ℱ W P T a σ x₀ M t ω) ^ 2) P :=
    (memLp_truncSol hW ha hσ x₀ M ht).integrable_sq
  have hi_sub : Integrable
      (fun ω ↦ |truncSol ℱ W P T a σ x₀ M t ω - truncSol ℱ W P T a σ x₀ M 0 ω| ^ 2) P := by
    simpa [sq_abs] using ((memLp_truncSol hW ha hσ x₀ M ht).sub
      (memLp_truncSol hW ha hσ x₀ M ⟨le_rfl, ha.pos_T.le⟩)).integrable_sq
  have hmono := integral_mono hi_t ((hi_sub.const_mul 2).add (integrable_const (2 * x₀ ^ 2)))
    fun ω ↦ by
      dsimp only [Pi.add_apply]
      rw [truncSol_zero, sq_abs]
      have hsplit : truncSol ℱ W P T a σ x₀ M t ω =
          (truncSol ℱ W P T a σ x₀ M t ω - x₀) + x₀ := by ring
      conv_lhs => rw [hsplit]
      exact sq_add_le_two_sq_add_two_sq'' _ _
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add (hi_sub.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const] at hmono
  simp only [probReal_univ, one_smul] at hmono
  have hreg := hK M 0 ⟨le_rfl, ha.pos_T.le⟩ t ht
  rw [sub_zero, abs_of_nonneg ht.1] at hreg
  have htT : K * t ≤ K * T := mul_le_mul_of_nonneg_left ht.2 hK_pos.le
  linarith

/-- Product $L^2(\Omega \times (0, T])$ membership of `eulerProcess`. -/
theorem memLp_prod_eulerProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) (M : ℕ) (π : TimePartition T) :
    MemLp (fun p : Ω × ℝ ↦ eulerProcess W a σ x₀ M π p.2 p.1) 2
      (P.prod (volume.restrict (Ioc 0 T))) := by
  have := hW.isProbabilityMeasure
  obtain ⟨K, _, hK⟩ := lemma_scheme_bound hW ha hσ x₀
  refine memLp_two_prod_Ioc_of_cont_sm_bound (K := K) hσ.pos_T.le
    (continuousOn_eulerProcess hW a σ x₀ M π)
    (fun t ht ↦ (stronglyMeasurable_and_memLp_eulerProcess hW ha σ x₀ M π ht).1.mono (ℱ.le _))
    (fun t ht ↦ (stronglyMeasurable_and_memLp_eulerProcess hW ha σ x₀ M π ht).2)
    (fun t ht ↦ by simpa [sq_abs] using hK M π t ht)

/-- Product $L^2(\Omega \times (0, T])$ membership of `eulerInterp`. -/
theorem memLp_prod_eulerInterp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) (M : ℕ) (π : TimePartition T) :
    MemLp (fun p : Ω × ℝ ↦ eulerInterp W a σ x₀ M π p.2 p.1) 2
      (P.prod (volume.restrict (Ioc 0 T))) := by
  have hE := memLp_prod_eulerProcess hW ha hσ x₀ M π
  have hD := (memLp_gridCondEulerDiff_and_bridge hW M π.steps π.grid_zero π.grid_last
    π.strictMono σ).2
  have hae_eq : (fun p : Ω × ℝ ↦ eulerInterp W a σ x₀ M π p.2 p.1) =ᵐ[
      P.prod (volume.restrict (Ioc 0 T))]
      fun p : Ω × ℝ ↦ eulerProcess W a σ x₀ M π p.2 p.1 -
        (gridEulerDiff W M π.steps π.grid σ p.2 p.1 -
          gridCondEulerDiff W M π.steps π.grid σ p.2 p.1) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
      with p hp
    have heq := eulerProcess_sub_eulerInterp_eq W a σ x₀ M π (Ioc_subset_Icc_self hp) p.1
    linarith
  exact (hE.sub hD).ae_eq hae_eq.symm

/-- Global product-$L^2(\Omega \times [0, T])$ upper bound for `sol - eulerProcess`:
`‖X - eulerProcess‖₂ ≤ √T * K * (π.meshSize + δ M)`. -/
theorem l2ProcessNorm_sol_sub_eulerProcess_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (M : ℕ) (π : TimePartition T),
      l2ProcessNorm P T (fun t ω ↦ sol ℱ W P T a σ x₀ t ω - eulerProcess W a σ x₀ M π t ω) ≤
        Real.sqrt T * K * (π.meshSize + δ M) := by
  have := hW.isProbabilityMeasure
  obtain ⟨K, hK_pos, hK⟩ := upper_bound hW ha hσ x₀
  refine ⟨K, hK_pos, fun M π ↦ ?_⟩
  have hB : 0 ≤ K * (π.meshSize + δ M) :=
    mul_nonneg hK_pos.le (add_nonneg π.meshSize_pos.le (hσ.decay.pos M).le)
  have hprod : MemLp (fun p : Ω × ℝ ↦
      sol ℱ W P T a σ x₀ p.2 p.1 - eulerProcess W a σ x₀ M π p.2 p.1) 2
      (P.prod (volume.restrict (Ioc 0 T))) :=
    (memLp_prod_sol hW ha hσ x₀).sub (memLp_prod_eulerProcess hW ha hσ x₀ M π)
  have hle := l2ProcessNorm_le_of_forall_Ioc
    (X := fun t ω ↦ sol ℱ W P T a σ x₀ t ω - eulerProcess W a σ x₀ M π t ω)
    hσ.pos_T.le hB hprod fun t ht ↦ by
      have h1 := hK M π t (Ioc_subset_Icc_self ht)
      have hnn : 0 ≤ ∫ ω, |sol ℱ W P T a σ x₀ t ω - eulerProcess W a σ x₀ M π t ω| ^ 2 ∂P :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rw [Real.sq_sqrt hnn] at h2
      simpa only [sq_abs] using h2
  linarith

/-- Global product-$L^2(\Omega \times [0, T])$ discretization upper bound for
`truncSol - eulerProcess`: `‖X^M - eulerProcess‖₂ ≤ √T * K₂ * π.meshSize`. -/
theorem l2ProcessNorm_truncSol_sub_eulerProcess_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsNormalCylindricalBrownian ℱ W P) {T C₁ C₂ : ℝ} {δ : ℕ → ℝ}
    {a : ℝ → ℝ → ℝ} {σ : ℝ → SeqL2} (ha : DriftHypotheses T C₁ a)
    (hσ : DiffusionHypotheses T C₂ δ σ) (x₀ : ℝ) :
    ∃ K₂ : ℝ, 0 < K₂ ∧ ∀ (M : ℕ) (π : TimePartition T),
      l2ProcessNorm P T
        (fun t ω ↦ truncSol ℱ W P T a σ x₀ M t ω - eulerProcess W a σ x₀ M π t ω) ≤
        Real.sqrt T * K₂ * π.meshSize := by
  have := hW.isProbabilityMeasure
  obtain ⟨K₂, hK₂_pos, hK₂⟩ := prop_findim hW ha hσ x₀
  refine ⟨K₂, hK₂_pos, fun M π ↦ ?_⟩
  have hB : 0 ≤ K₂ * π.meshSize := mul_nonneg hK₂_pos.le π.meshSize_pos.le
  have hprod : MemLp (fun p : Ω × ℝ ↦
      truncSol ℱ W P T a σ x₀ M p.2 p.1 - eulerProcess W a σ x₀ M π p.2 p.1) 2
      (P.prod (volume.restrict (Ioc 0 T))) :=
    (memLp_prod_truncSol hW ha hσ x₀ M).sub (memLp_prod_eulerProcess hW ha hσ x₀ M π)
  have hle := l2ProcessNorm_le_of_forall_Ioc
    (X := fun t ω ↦ truncSol ℱ W P T a σ x₀ M t ω - eulerProcess W a σ x₀ M π t ω)
    hσ.pos_T.le hB hprod fun t ht ↦ by
      have h1 := hK₂ M π t (Ioc_subset_Icc_self ht)
      have hnn : 0 ≤ ∫ ω,
          |truncSol ℱ W P T a σ x₀ M t ω - eulerProcess W a σ x₀ M π t ω| ^ 2 ∂P :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rw [Real.sq_sqrt hnn] at h2
      simpa only [sq_abs] using h2
  linarith

end Prop2AndTheorem1

end Papers.arxiv_2303_13171
