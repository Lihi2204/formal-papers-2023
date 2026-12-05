module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kalloniatis, Timothy
   McLennan-Smith, "Calibrating Coupling for Collaboration with Kuramoto", arXiv:2311.15228
   (v1), https://arxiv.org/abs/2311.15228v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15228.Models
public import PaperLib.Dynamics.PhaseReduction.PhaseLocking
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Finite-Size Cluster Analysis and Critical Team Size

Formalization of Section IV (Approaches 1 and 2) of Kalloniatis and McLennan-Smith
(`arXiv:2311.15228v1`), deriving the finite-size two-cluster and three-cluster phase-difference
reductions from the all-to-all team Kuramoto dynamics `teamRHS`, characterizing phase-locking
thresholds via the Adler equation, establishing the antiphase critical-size roots and their
large-coupling $\mathcal{O}(\sigma^{-1})$ asymptotics, and exhibiting explicit counterexamples to
the three printed algebraic discrepancies in Section IV:

1. **Two-cluster partition and exact Adler phase-difference reduction**:
   `TwoClusterPartition`, concrete partitions `balancedTwoClusterPartition` and
   `singleBreakoffPartition`, cluster mean frequencies `clusterMeanFreq₁` and `clusterMeanFreq₂`,
   two-cluster phase ansatz `twoClusterPhases`, exact cluster-averaged velocities
   `twoCluster_meanVel₁_eq` and `twoCluster_meanVel₂_eq`, exact phase-difference rate
   `twoCluster_phaseDiff_rate_exact`, Adler locking equivalence `twoCluster_locking_iff`,
   and single-oscillator break-off boundary `twoCluster_singleBreakoff_critical_iff`.
2. **Printed two-cluster equations and counterexamples**:
   `twoClusterPaperDiffRHS`, `twoClusterPaperCriticalCond`, `twoClusterPaperCriticalSize`,
   `erratum_twoCluster_eq7_counterexample` (showing that the true cluster-averaged phase-difference
   rate carries $-\sigma N / (N - 1)^2$ rather than $-\sigma (N_2 - N_1) / (N - 1)^2$), and
   `erratum_twoCluster_eq9_counterexample` (showing that substituting $N_1 = N - 1, N_2 = 1$
   into the printed critical condition yields $\omega_{\max}(N - 1)^2 = \sigma(N - 2)$ rather than
   $N_c = \sigma / \omega_{\max} + 1$).
3. **Three-cluster partition and coupled phase-difference equations**:
   `ThreeClusterPartition`, `standardThreeClusterPartition`, `threeClusterMainMeanFreq`,
   `threeClusterPhases`, exact phase-difference rates `threeCluster_alpha01_rate_exact` and
   `threeCluster_alpha12_rate_exact`, printed RHS `threeClusterPaperAlpha12RHS`, and
   `erratum_threeCluster_eq11_counterexample` (exhibiting the missing square on $(N - 1)$ in the
   second term of the printed $\dot{\alpha}_{B_1 B_2}$ equation).
4. **Antiphase critical size roots and large-coupling asymptotics**:
   `threeCluster_antiphase_eq12`, quadratic roots `threeClusterCriticalSizePlus` and
   `threeClusterCriticalSizeMinus`, root lower bounds `threeClusterCriticalSizePlus_ge_three` and
   `two_lt_threeClusterCriticalSizeMinus`, exact equivalence `eq12_iff_eq_threeClusterCriticalSize`,
   explicit error bound `threeClusterCriticalSizePlus_asymptotic_bound`, and asymptotic expansion
   `threeClusterCriticalSizePlus_isBigO`.

## Main declarations

- `Papers.arxiv_2311_15228.TwoClusterPartition`,
  `Papers.arxiv_2311_15228.balancedTwoClusterPartition`,
  `Papers.arxiv_2311_15228.singleBreakoffPartition`,
  `Papers.arxiv_2311_15228.clusterMeanFreq₁`,
  `Papers.arxiv_2311_15228.clusterMeanFreq₂`,
  `Papers.arxiv_2311_15228.twoClusterPhases`.
- `Papers.arxiv_2311_15228.twoCluster_meanVel₁_eq`,
  `Papers.arxiv_2311_15228.twoCluster_meanVel₂_eq`,
  `Papers.arxiv_2311_15228.twoCluster_phaseDiff_rate_exact`,
  `Papers.arxiv_2311_15228.twoCluster_locking_iff`,
  `Papers.arxiv_2311_15228.twoCluster_singleBreakoff_critical_iff`.
- `Papers.arxiv_2311_15228.twoClusterPaperDiffRHS`,
  `Papers.arxiv_2311_15228.twoClusterPaperCriticalCond`,
  `Papers.arxiv_2311_15228.twoClusterPaperCriticalSize`,
  `Papers.arxiv_2311_15228.erratum_twoCluster_eq7_counterexample`,
  `Papers.arxiv_2311_15228.erratum_twoCluster_eq9_counterexample`.
- `Papers.arxiv_2311_15228.ThreeClusterPartition`,
  `Papers.arxiv_2311_15228.standardThreeClusterPartition`,
  `Papers.arxiv_2311_15228.threeClusterMainMeanFreq`,
  `Papers.arxiv_2311_15228.threeClusterPhases`,
  `Papers.arxiv_2311_15228.threeClusterAlpha01RHS`,
  `Papers.arxiv_2311_15228.threeClusterAlpha12RHS`,
  `Papers.arxiv_2311_15228.threeCluster_alpha01_rate_exact`,
  `Papers.arxiv_2311_15228.threeCluster_alpha12_rate_exact`,
  `Papers.arxiv_2311_15228.threeClusterPaperAlpha12RHS`,
  `Papers.arxiv_2311_15228.erratum_threeCluster_eq11_counterexample`.
- `Papers.arxiv_2311_15228.threeCluster_antiphase_eq12`,
  `Papers.arxiv_2311_15228.threeClusterCriticalSizePlus`,
  `Papers.arxiv_2311_15228.threeClusterCriticalSizeMinus`,
  `Papers.arxiv_2311_15228.threeClusterCriticalSizePlus_ge_three`,
  `Papers.arxiv_2311_15228.two_lt_threeClusterCriticalSizeMinus`,
  `Papers.arxiv_2311_15228.eq12_iff_eq_threeClusterCriticalSize`,
  `Papers.arxiv_2311_15228.threeClusterCriticalSizePlus_asymptotic_bound`,
  `Papers.arxiv_2311_15228.threeClusterCriticalSizePlus_isBigO`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2311.15228v1`), Section IV:
- Approach 1, Eqs. (7)–(8) (exact two-cluster reduction and Adler locking):
  `TwoClusterPartition`, `clusterMeanFreq₁`, `clusterMeanFreq₂`, `twoClusterPhases`,
  `twoCluster_meanVel₁_eq`, `twoCluster_meanVel₂_eq`, `twoCluster_phaseDiff_rate_exact`,
  `twoCluster_locking_iff`, `twoClusterPaperDiffRHS`, `twoClusterPaperCriticalCond`,
  `erratum_twoCluster_eq7_counterexample`.
- Approach 1, Eq. (9) (single-oscillator break-off critical team size):
  `singleBreakoffPartition`, `twoCluster_singleBreakoff_critical_iff`,
  `twoClusterPaperCriticalSize`, `erratum_twoCluster_eq9_counterexample`.
- Approach 2, Eqs. (10)–(11) (three-cluster phase-difference dynamics):
  `ThreeClusterPartition`, `standardThreeClusterPartition`, `threeClusterMainMeanFreq`,
  `threeClusterPhases`, `threeClusterAlpha01RHS`, `threeClusterAlpha12RHS`,
  `threeCluster_alpha01_rate_exact`, `threeCluster_alpha12_rate_exact`,
  `threeClusterPaperAlpha12RHS`, `erratum_threeCluster_eq11_counterexample`.
- Approach 2, Eqs. (12)–(13) (antiphase locking condition, roots, and large-$\sigma$ asymptotics):
  `threeCluster_antiphase_eq12`, `threeClusterCriticalSizePlus`,
  `threeClusterCriticalSizeMinus`, `threeClusterCriticalSizePlus_ge_three`,
  `two_lt_threeClusterCriticalSizeMinus`, `eq12_iff_eq_threeClusterCriticalSize`,
  `threeClusterCriticalSizePlus_asymptotic_bound`, `threeClusterCriticalSizePlus_isBigO`.

## Formalization Notes

In `arXiv:2311.15228v1`, Section IV contains three algebraic discrepancies:
1. **Eqs. (7)–(8)**: Subtracting the two cluster-averaged Kuramoto velocities yields coupling
   coefficient $-\sigma (N_1 + N_2) / (N - 1)^2 = -\sigma N / (N - 1)^2$ rather than
   $-\sigma (N_2 - N_1) / (N - 1)^2$, so the locking threshold is
   $|\bar{\omega}_1 - \bar{\omega}_2| (N - 1)^2 = \sigma N$ rather than
   $|\bar{\omega}_1 - \bar{\omega}_2| (N - 1)^2 = \sigma |N_2 - N_1|$.
2. **Eq. (9)**: Substituting $N_1 = N - 1$, $N_2 = 1$, $\bar{\omega}_1 = 0$, and
   $\bar{\omega}_2 = \omega_{\max}$ into the printed Eq. (8) gives
   $\omega_{\max}(N - 1)^2 = \sigma(N - 2)$ (matching Eq. (12)) rather than
   $N_c = \sigma / \omega_{\max} + 1$ (while the corrected Eq. (8) gives
   $\omega_{\max}(N - 1)^2 = \sigma N$).
3. **Eq. (11)**: The second equation prints $\dot{\alpha}_{B_0 B_1}$ on the left-hand side instead
   of $\dot{\alpha}_{B_1 B_2}$ and prints an unsquared denominator $(N - 1)$ instead of $(N - 1)^2$
   in the $\sin\alpha_{B_0 B_1}$ coupling coefficient $\sigma (N - 2) / (N - 1)^2$.
-/

@[expose] public section

namespace Papers.arxiv_2311_15228

/-! ### Two-cluster partition and exact Adler reduction -/

section TwoClusterReduction

/-- Bipartition of an $N$-oscillator team into two disjoint nonempty clusters `cluster₁` and
`cluster₂` covering `Finset.univ`. -/
@[ext]
structure TwoClusterPartition (N : ℕ) where
  /-- First oscillator cluster. -/
  cluster₁ : Finset (Fin N)
  /-- Second oscillator cluster. -/
  cluster₂ : Finset (Fin N)
  /-- Disjointness of the two clusters. -/
  disjoint : Disjoint cluster₁ cluster₂
  /-- Exhaustiveness of the two clusters over all $N$ oscillators. -/
  union_eq : cluster₁ ∪ cluster₂ = Finset.univ
  /-- Nonemptiness of the first cluster. -/
  nonempty₁ : cluster₁.Nonempty
  /-- Nonemptiness of the second cluster. -/
  nonempty₂ : cluster₂.Nonempty

/-- Membership in `P.cluster₂` is equivalent to non-membership in `P.cluster₁`. -/
theorem TwoClusterPartition.mem_cluster₂_iff {N : ℕ} (P : TwoClusterPartition N) (i : Fin N) :
    i ∈ P.cluster₂ ↔ i ∉ P.cluster₁ := by
  constructor
  · exact fun hi2 hi1 ↦ Finset.disjoint_left.mp P.disjoint hi1 hi2
  · intro hi1
    have huniv : i ∈ P.cluster₁ ∪ P.cluster₂ := by
      rw [P.union_eq]
      exact Finset.mem_univ i
    exact (Finset.mem_union.mp huniv).resolve_left hi1

/-- Non-membership in `P.cluster₁` is equivalent to membership in `P.cluster₂`. -/
theorem TwoClusterPartition.notMem_cluster₁_iff {N : ℕ} (P : TwoClusterPartition N)
    (i : Fin N) :
    i ∉ P.cluster₁ ↔ i ∈ P.cluster₂ :=
  (P.mem_cluster₂_iff i).symm

/-- The cardinalities of the two clusters sum to the total team size $N$. -/
theorem TwoClusterPartition.card_add_card_eq {N : ℕ} (P : TwoClusterPartition N) :
    P.cluster₁.card + P.cluster₂.card = N := by
  rw [← Finset.card_union_of_disjoint P.disjoint, P.union_eq, Finset.card_univ, Fintype.card_fin]

/-- Positivity of the cardinality of the first cluster. -/
theorem TwoClusterPartition.card₁_pos {N : ℕ} (P : TwoClusterPartition N) :
    0 < P.cluster₁.card :=
  P.nonempty₁.card_pos

/-- Positivity of the cardinality of the second cluster. -/
theorem TwoClusterPartition.card₂_pos {N : ℕ} (P : TwoClusterPartition N) :
    0 < P.cluster₂.card :=
  P.nonempty₂.card_pos

/-- Any two-cluster partition forces total team size $N \ge 2$. -/
theorem TwoClusterPartition.two_le_card {N : ℕ} (P : TwoClusterPartition N) :
    2 ≤ N := by
  have h1 := P.card₁_pos
  have h2 := P.card₂_pos
  have hsum := P.card_add_card_eq
  omega

/-- Splitting a finite sum over `Fin N` into sums over `P.cluster₁` and `P.cluster₂`. -/
theorem TwoClusterPartition.sum_eq_add {N : ℕ} (P : TwoClusterPartition N) (f : Fin N → ℝ) :
    ∑ i : Fin N, f i = (∑ i ∈ P.cluster₁, f i) + (∑ i ∈ P.cluster₂, f i) := by
  rw [← P.union_eq, Finset.sum_union P.disjoint]

/-- Balanced $2 + 2$ two-cluster partition of a $4$-member team into $\{0, 1\}$ and $\{2, 3\}$. -/
def balancedTwoClusterPartition : TwoClusterPartition 4 where
  cluster₁ := {0, 1}
  cluster₂ := {2, 3}
  disjoint := by decide
  union_eq := by decide
  nonempty₁ := ⟨0, by decide⟩
  nonempty₂ := ⟨2, by decide⟩

/-- The first cluster of `balancedTwoClusterPartition` has size $2$. -/
@[simp]
theorem balancedTwoClusterPartition_card₁ :
    balancedTwoClusterPartition.cluster₁.card = 2 := by
  decide

/-- The second cluster of `balancedTwoClusterPartition` has size $2$. -/
@[simp]
theorem balancedTwoClusterPartition_card₂ :
    balancedTwoClusterPartition.cluster₂.card = 2 := by
  decide

/-- Single-oscillator break-off partition of `Fin N` ($N \ge 2$), isolating the highest-index
oscillator $N - 1$ as `cluster₂ = {⟨N - 1, _⟩}` against the bulk `cluster₁`. -/
def singleBreakoffPartition (N : ℕ) (hN : 2 ≤ N) : TwoClusterPartition N where
  cluster₁ := Finset.univ.erase ⟨N - 1, by omega⟩
  cluster₂ := {⟨N - 1, by omega⟩}
  disjoint := Finset.disjoint_singleton_right.mpr (Finset.notMem_erase _ Finset.univ)
  union_eq := by
    rw [Finset.union_comm, Finset.singleton_union, Finset.insert_erase (Finset.mem_univ _)]
  nonempty₁ :=
    ⟨⟨0, by omega⟩,
      Finset.mem_erase.mpr ⟨Fin.ext_iff.not.mpr (by simp; omega), Finset.mem_univ _⟩⟩
  nonempty₂ := ⟨⟨N - 1, by omega⟩, Finset.mem_singleton_self _⟩

/-- The bulk cluster of `singleBreakoffPartition N hN` has size $N - 1$. -/
@[simp]
theorem singleBreakoffPartition_card₁ (N : ℕ) (hN : 2 ≤ N) :
    (singleBreakoffPartition N hN).cluster₁.card = N - 1 := by
  simp [singleBreakoffPartition, Finset.card_erase_of_mem (Finset.mem_univ _)]

/-- The break-off cluster of `singleBreakoffPartition N hN` has size $1$. -/
@[simp]
theorem singleBreakoffPartition_card₂ (N : ℕ) (hN : 2 ≤ N) :
    (singleBreakoffPartition N hN).cluster₂.card = 1 := by
  simp [singleBreakoffPartition]

/-- Arithmetic mean natural frequency $\bar{\omega}_1 = N_1^{-1} \sum_{i \in C_1} \omega_i$ of
the first cluster in a two-cluster partition. -/
noncomputable def clusterMeanFreq₁ {N : ℕ} (P : TwoClusterPartition N) (ω : Fin N → ℝ) : ℝ :=
  (P.cluster₁.card : ℝ)⁻¹ * ∑ i ∈ P.cluster₁, ω i

/-- Definitional unfolding of `clusterMeanFreq₁`. -/
theorem clusterMeanFreq₁_def {N : ℕ} (P : TwoClusterPartition N) (ω : Fin N → ℝ) :
    clusterMeanFreq₁ P ω = (P.cluster₁.card : ℝ)⁻¹ * ∑ i ∈ P.cluster₁, ω i :=
  rfl

/-- Arithmetic mean natural frequency $\bar{\omega}_2 = N_2^{-1} \sum_{i \in C_2} \omega_i$ of
the second cluster in a two-cluster partition. -/
noncomputable def clusterMeanFreq₂ {N : ℕ} (P : TwoClusterPartition N) (ω : Fin N → ℝ) : ℝ :=
  (P.cluster₂.card : ℝ)⁻¹ * ∑ i ∈ P.cluster₂, ω i

/-- Definitional unfolding of `clusterMeanFreq₂`. -/
theorem clusterMeanFreq₂_def {N : ℕ} (P : TwoClusterPartition N) (ω : Fin N → ℝ) :
    clusterMeanFreq₂ P ω = (P.cluster₂.card : ℝ)⁻¹ * ∑ i ∈ P.cluster₂, ω i :=
  rfl

/-- Two-cluster phase configuration assigning phase $B_1$ to every oscillator in `P.cluster₁` and
phase $B_2$ to every oscillator in `P.cluster₂`. -/
def twoClusterPhases {N : ℕ} (P : TwoClusterPartition N) (B₁ B₂ : ℝ) (i : Fin N) : ℝ :=
  if i ∈ P.cluster₁ then B₁ else B₂

/-- Definitional unfolding of `twoClusterPhases`. -/
theorem twoClusterPhases_def {N : ℕ} (P : TwoClusterPartition N) (B₁ B₂ : ℝ) (i : Fin N) :
    twoClusterPhases P B₁ B₂ i = if i ∈ P.cluster₁ then B₁ else B₂ :=
  rfl

/-- Evaluation of `twoClusterPhases` on members of `P.cluster₁`. -/
@[simp]
theorem twoClusterPhases_of_mem_cluster₁ {N : ℕ} (P : TwoClusterPartition N)
    (B₁ B₂ : ℝ) {i : Fin N} (hi : i ∈ P.cluster₁) :
    twoClusterPhases P B₁ B₂ i = B₁ := by
  simp [twoClusterPhases_def, hi]

/-- Evaluation of `twoClusterPhases` on members of `P.cluster₂`. -/
@[simp]
theorem twoClusterPhases_of_mem_cluster₂ {N : ℕ} (P : TwoClusterPartition N)
    (B₁ B₂ : ℝ) {i : Fin N} (hi : i ∈ P.cluster₂) :
    twoClusterPhases P B₁ B₂ i = B₂ := by
  simp [twoClusterPhases_def, (P.mem_cluster₂_iff i).mp hi]

/-- Pointwise evaluation of `teamRHS` on any oscillator in `P.cluster₁` under the two-cluster
phase configuration `twoClusterPhases P B₁ B₂`. -/
theorem teamRHS_twoClusterPhases_of_mem_cluster₁ {N : ℕ} (P : TwoClusterPartition N)
    (ω : Fin N → ℝ) (σ B₁ B₂ : ℝ) {i : Fin N} (hi : i ∈ P.cluster₁) :
    teamRHS N ω σ (twoClusterPhases P B₁ B₂) i =
      ω i - (σ * (P.cluster₂.card : ℝ) / (N - 1 : ℝ) ^ 2) * Real.sin (B₁ - B₂) := by
  rw [teamRHS_eq_sum, P.sum_eq_add]
  have h1 :
      ∑ j ∈ P.cluster₁,
        Real.sin (twoClusterPhases P B₁ B₂ i - twoClusterPhases P B₁ B₂ j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [twoClusterPhases_of_mem_cluster₁ P B₁ B₂ hi, twoClusterPhases_of_mem_cluster₁ P B₁ B₂ hj,
      sub_self, Real.sin_zero]
  have h2 :
      ∑ j ∈ P.cluster₂,
        Real.sin (twoClusterPhases P B₁ B₂ i - twoClusterPhases P B₁ B₂ j) =
        (P.cluster₂.card : ℝ) * Real.sin (B₁ - B₂) := by
    have hcongr :
        ∑ j ∈ P.cluster₂,
          Real.sin (twoClusterPhases P B₁ B₂ i - twoClusterPhases P B₁ B₂ j) =
          ∑ _j ∈ P.cluster₂, Real.sin (B₁ - B₂) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [twoClusterPhases_of_mem_cluster₁ P B₁ B₂ hi, twoClusterPhases_of_mem_cluster₂ P B₁ B₂ hj]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [h1, h2, zero_add]
  ring

/-- Pointwise evaluation of `teamRHS` on any oscillator in `P.cluster₂` under the two-cluster
phase configuration `twoClusterPhases P B₁ B₂`. -/
theorem teamRHS_twoClusterPhases_of_mem_cluster₂ {N : ℕ} (P : TwoClusterPartition N)
    (ω : Fin N → ℝ) (σ B₁ B₂ : ℝ) {i : Fin N} (hi : i ∈ P.cluster₂) :
    teamRHS N ω σ (twoClusterPhases P B₁ B₂) i =
      ω i + (σ * (P.cluster₁.card : ℝ) / (N - 1 : ℝ) ^ 2) * Real.sin (B₁ - B₂) := by
  rw [teamRHS_eq_sum, P.sum_eq_add]
  have h1 :
      ∑ j ∈ P.cluster₁,
        Real.sin (twoClusterPhases P B₁ B₂ i - twoClusterPhases P B₁ B₂ j) =
        (P.cluster₁.card : ℝ) * (-Real.sin (B₁ - B₂)) := by
    have hcongr :
        ∑ j ∈ P.cluster₁,
          Real.sin (twoClusterPhases P B₁ B₂ i - twoClusterPhases P B₁ B₂ j) =
          ∑ _j ∈ P.cluster₁, -Real.sin (B₁ - B₂) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [twoClusterPhases_of_mem_cluster₂ P B₁ B₂ hi, twoClusterPhases_of_mem_cluster₁ P B₁ B₂ hj,
        ← Real.sin_neg, neg_sub]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have h2 :
      ∑ j ∈ P.cluster₂,
        Real.sin (twoClusterPhases P B₁ B₂ i - twoClusterPhases P B₁ B₂ j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [twoClusterPhases_of_mem_cluster₂ P B₁ B₂ hi, twoClusterPhases_of_mem_cluster₂ P B₁ B₂ hj,
      sub_self, Real.sin_zero]
  rw [h1, h2, add_zero]
  ring

/-- Exact cluster-averaged phase velocity of `P.cluster₁` under the two-cluster phase ansatz. -/
theorem twoCluster_meanVel₁_eq {N : ℕ} (hN : 2 ≤ N)
    (P : TwoClusterPartition N) (ω : Fin N → ℝ) (σ B₁ B₂ : ℝ) :
    (P.cluster₁.card : ℝ)⁻¹ *
        ∑ i ∈ P.cluster₁, teamRHS N ω σ (twoClusterPhases P B₁ B₂) i =
      clusterMeanFreq₁ P ω -
        (σ * (P.cluster₂.card : ℝ) / (N - 1 : ℝ) ^ 2) * Real.sin (B₁ - B₂) := by
  have hN1 : (N - 1 : ℝ) ≠ 0 := by
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hc1 : (P.cluster₁.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr P.nonempty₁.card_pos.ne'
  have hsum :
      ∑ i ∈ P.cluster₁, teamRHS N ω σ (twoClusterPhases P B₁ B₂) i =
        (∑ i ∈ P.cluster₁, ω i) -
          (P.cluster₁.card : ℝ) *
            ((σ * (P.cluster₂.card : ℝ) / (N - 1 : ℝ) ^ 2) * Real.sin (B₁ - B₂)) := by
    rw [Finset.sum_congr rfl fun i hi ↦ teamRHS_twoClusterPhases_of_mem_cluster₁ P ω σ B₁ B₂ hi,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, clusterMeanFreq₁_def]
  field_simp [hc1, hN1]

/-- Exact cluster-averaged phase velocity of `P.cluster₂` under the two-cluster phase ansatz. -/
theorem twoCluster_meanVel₂_eq {N : ℕ} (hN : 2 ≤ N)
    (P : TwoClusterPartition N) (ω : Fin N → ℝ) (σ B₁ B₂ : ℝ) :
    (P.cluster₂.card : ℝ)⁻¹ *
        ∑ i ∈ P.cluster₂, teamRHS N ω σ (twoClusterPhases P B₁ B₂) i =
      clusterMeanFreq₂ P ω +
        (σ * (P.cluster₁.card : ℝ) / (N - 1 : ℝ) ^ 2) * Real.sin (B₁ - B₂) := by
  have hN1 : (N - 1 : ℝ) ≠ 0 := by
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hc2 : (P.cluster₂.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr P.nonempty₂.card_pos.ne'
  have hsum :
      ∑ i ∈ P.cluster₂, teamRHS N ω σ (twoClusterPhases P B₁ B₂) i =
        (∑ i ∈ P.cluster₂, ω i) +
          (P.cluster₂.card : ℝ) *
            ((σ * (P.cluster₁.card : ℝ) / (N - 1 : ℝ) ^ 2) * Real.sin (B₁ - B₂)) := by
    rw [Finset.sum_congr rfl fun i hi ↦ teamRHS_twoClusterPhases_of_mem_cluster₂ P ω σ B₁ B₂ hi,
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, clusterMeanFreq₂_def]
  field_simp [hc2, hN1]

/-- Exact two-cluster phase-difference velocity obtained by subtracting the cluster-averaged
velocities of `P.cluster₁` and `P.cluster₂`: the coupling coefficient carries $N_1 + N_2 = N$. -/
theorem twoCluster_phaseDiff_rate_exact {N : ℕ}
    (P : TwoClusterPartition N) (ω : Fin N → ℝ) (σ B₁ B₂ : ℝ) :
    (P.cluster₁.card : ℝ)⁻¹ *
        ∑ i ∈ P.cluster₁, teamRHS N ω σ (twoClusterPhases P B₁ B₂) i -
      (P.cluster₂.card : ℝ)⁻¹ *
        ∑ i ∈ P.cluster₂, teamRHS N ω σ (twoClusterPhases P B₁ B₂) i =
      (clusterMeanFreq₁ P ω - clusterMeanFreq₂ P ω) -
        (σ * (N : ℝ) / (N - 1 : ℝ) ^ 2) * Real.sin (B₁ - B₂) := by
  rw [twoCluster_meanVel₁_eq P.two_le_card P ω σ B₁ B₂,
    twoCluster_meanVel₂_eq P.two_le_card P ω σ B₁ B₂]
  have hcard : (P.cluster₁.card : ℝ) + (P.cluster₂.card : ℝ) = (N : ℝ) := by
    exact_mod_cast P.card_add_card_eq
  rw [← hcard]
  ring

/-- Identification of the exact two-cluster phase-difference vector field with the averaged
Adler equation `Dynamics.averagedPhaseDiffRHS` and `Dynamics.adlerCoupling`. -/
theorem twoCluster_phaseDiff_rate_eq_adler {N : ℕ}
    (P : TwoClusterPartition N) (ω : Fin N → ℝ) (σ B₁ B₂ : ℝ) :
    (P.cluster₁.card : ℝ)⁻¹ *
        ∑ i ∈ P.cluster₁, teamRHS N ω σ (twoClusterPhases P B₁ B₂) i -
      (P.cluster₂.card : ℝ)⁻¹ *
        ∑ i ∈ P.cluster₂, teamRHS N ω σ (twoClusterPhases P B₁ B₂) i =
      Dynamics.averagedPhaseDiffRHS (clusterMeanFreq₁ P ω - clusterMeanFreq₂ P ω)
        (Dynamics.adlerCoupling (σ * (N : ℝ) / (N - 1 : ℝ) ^ 2)) (B₁ - B₂) := by
  rw [twoCluster_phaseDiff_rate_exact, Dynamics.averagedPhaseDiffRHS_def,
    Dynamics.adlerCoupling_def]
  ring

/-- Exact phase-locking characterization for the reduced two-cluster Adler dynamics when $N \ge 2$
and $\sigma > 0$. -/
theorem twoCluster_locking_iff {N : ℕ} (hN : 2 ≤ N)
    (P : TwoClusterPartition N) (ω : Fin N → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (∃ α, Dynamics.IsPhaseLocked (clusterMeanFreq₁ P ω - clusterMeanFreq₂ P ω)
      (Dynamics.adlerCoupling (σ * (N : ℝ) / (N - 1 : ℝ) ^ 2)) α) ↔
      |clusterMeanFreq₁ P ω - clusterMeanFreq₂ P ω| * (N - 1 : ℝ) ^ 2 ≤ σ * (N : ℝ) := by
  have hN1 : (0 : ℝ) < N - 1 := by
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hNpos : (0 : ℝ) < N := by positivity
  have hden : (0 : ℝ) < (N - 1 : ℝ) ^ 2 := sq_pos_of_pos hN1
  have hK : 0 < σ * (N : ℝ) / (N - 1 : ℝ) ^ 2 := by positivity
  rw [Dynamics.exists_isPhaseLocked_adlerCoupling_iff hK, le_div_iff₀ hden]

/-- Exact two-cluster critical locking boundary condition
$|\bar{\omega}_1 - \bar{\omega}_2| (N - 1)^2 = \sigma (N_1 + N_2)$. -/
def twoClusterExactCriticalCond (ωBar₁ ωBar₂ σ : ℝ) (N N₁ N₂ : ℕ) : Prop :=
  |ωBar₁ - ωBar₂| * (N - 1 : ℝ) ^ 2 = σ * ((N₁ : ℝ) + (N₂ : ℝ))

/-- Definitional unfolding of `twoClusterExactCriticalCond`. -/
theorem twoClusterExactCriticalCond_def (ωBar₁ ωBar₂ σ : ℝ) (N N₁ N₂ : ℕ) :
    twoClusterExactCriticalCond ωBar₁ ωBar₂ σ N N₁ N₂ =
      (|ωBar₁ - ωBar₂| * (N - 1 : ℝ) ^ 2 = σ * ((N₁ : ℝ) + (N₂ : ℝ))) :=
  rfl

/-- For the single-oscillator break-off configuration $N_1 = N - 1, N_2 = 1$ with
$\bar{\omega}_1 = 0$ and $\bar{\omega}_2 = w_{\max} \ge 0$, the exact two-cluster critical
locking boundary reduces to $w_{\max} (N - 1)^2 = \sigma N$. -/
theorem twoCluster_singleBreakoff_critical_iff {N : ℕ} (hN : 2 ≤ N)
    {wMax : ℝ} (hw : 0 ≤ wMax) (σ : ℝ) :
    twoClusterExactCriticalCond 0 wMax σ N (N - 1) 1 ↔
      wMax * (N - 1 : ℝ) ^ 2 = σ * (N : ℝ) := by
  rw [twoClusterExactCriticalCond_def, zero_sub, abs_neg, abs_of_nonneg hw]
  have h1N : 1 ≤ N := by omega
  have hcast : (((N - 1 : ℕ) : ℝ)) + (1 : ℕ) = (N : ℝ) := by
    rw [Nat.cast_sub h1N, Nat.cast_one]
    ring
  rw [hcast]

end TwoClusterReduction

/-! ### Printed two-cluster formulas and counterexamples -/

section TwoClusterPaperAndErrata

/-- Printed two-cluster phase-difference vector field
$\bar{\omega}_1 - \bar{\omega}_2 - \frac{\sigma (N_2 - N_1)}{(N - 1)^2} \sin\alpha$. -/
noncomputable def twoClusterPaperDiffRHS
    (ωBar₁ ωBar₂ σ : ℝ) (N N₁ N₂ : ℕ) (α : ℝ) : ℝ :=
  (ωBar₁ - ωBar₂) - (σ * ((N₂ : ℝ) - (N₁ : ℝ)) / (N - 1 : ℝ) ^ 2) * Real.sin α

/-- Definitional unfolding of `twoClusterPaperDiffRHS`. -/
theorem twoClusterPaperDiffRHS_def
    (ωBar₁ ωBar₂ σ : ℝ) (N N₁ N₂ : ℕ) (α : ℝ) :
    twoClusterPaperDiffRHS ωBar₁ ωBar₂ σ N N₁ N₂ α =
      (ωBar₁ - ωBar₂) - (σ * ((N₂ : ℝ) - (N₁ : ℝ)) / (N - 1 : ℝ) ^ 2) * Real.sin α :=
  rfl

/-- Printed two-cluster critical locking condition
$|\bar{\omega}_1 - \bar{\omega}_2| (N - 1)^2 = \sigma |N_2 - N_1|$. -/
def twoClusterPaperCriticalCond (ωBar₁ ωBar₂ σ : ℝ) (N N₁ N₂ : ℕ) : Prop :=
  |ωBar₁ - ωBar₂| * (N - 1 : ℝ) ^ 2 = σ * |(N₂ : ℝ) - (N₁ : ℝ)|

/-- Definitional unfolding of `twoClusterPaperCriticalCond`. -/
theorem twoClusterPaperCriticalCond_def (ωBar₁ ωBar₂ σ : ℝ) (N N₁ N₂ : ℕ) :
    twoClusterPaperCriticalCond ωBar₁ ωBar₂ σ N N₁ N₂ =
      (|ωBar₁ - ωBar₂| * (N - 1 : ℝ) ^ 2 = σ * |(N₂ : ℝ) - (N₁ : ℝ)|) :=
  rfl

/-- Printed critical team-size formula $N_c = \sigma / w_{\max} + 1$. -/
noncomputable def twoClusterPaperCriticalSize (σ wMax : ℝ) : ℝ :=
  σ / wMax + 1

/-- Definitional unfolding of `twoClusterPaperCriticalSize`. -/
theorem twoClusterPaperCriticalSize_def (σ wMax : ℝ) :
    twoClusterPaperCriticalSize σ wMax = σ / wMax + 1 :=
  rfl

/-- Explicit counterexample on $K_4$ ($N = 4$) with `balancedTwoClusterPartition` ($N_1 = N_2 = 2$),
$\sigma = 9$, $\omega = (-1, -1, 1, 1)$, and $(B_1, B_2) = (\pi / 2, 0)$: the exact
cluster-averaged phase-difference rate from `teamRHS` equals $-6$ and the system admits a locked
equilibrium, whereas `twoClusterPaperDiffRHS (-1) 1 9 4 2 2 (Real.pi / 2) = -2` and
`twoClusterPaperCriticalCond (-1) 1 9 4 2 2` reduces to $18 = 0$ (false). -/
theorem erratum_twoCluster_eq7_counterexample :
    let ω : Fin 4 → ℝ := ![(-1 : ℝ), -1, 1, 1]
    clusterMeanFreq₁ balancedTwoClusterPartition ω = -1 ∧
      clusterMeanFreq₂ balancedTwoClusterPartition ω = 1 ∧
      ((balancedTwoClusterPartition.cluster₁.card : ℝ)⁻¹ *
          ∑ i ∈ balancedTwoClusterPartition.cluster₁,
            teamRHS 4 ω 9 (twoClusterPhases balancedTwoClusterPartition (Real.pi / 2) 0) i -
        (balancedTwoClusterPartition.cluster₂.card : ℝ)⁻¹ *
          ∑ i ∈ balancedTwoClusterPartition.cluster₂,
            teamRHS 4 ω 9 (twoClusterPhases balancedTwoClusterPartition (Real.pi / 2) 0) i =
        -6) ∧
      twoClusterPaperDiffRHS (-1) 1 9 4 2 2 (Real.pi / 2) = -2 ∧
      (∃ α, Dynamics.IsPhaseLocked
        (clusterMeanFreq₁ balancedTwoClusterPartition ω -
          clusterMeanFreq₂ balancedTwoClusterPartition ω)
        (Dynamics.adlerCoupling (9 * (4 : ℝ) / (4 - 1 : ℝ) ^ 2)) α) ∧
      ¬ twoClusterPaperCriticalCond (-1) 1 9 4 2 2 := by
  intro ω
  have hω1 : clusterMeanFreq₁ balancedTwoClusterPartition ω = -1 := by
    rw [clusterMeanFreq₁_def]
    have hsum : ∑ i ∈ balancedTwoClusterPartition.cluster₁, ω i = (-1 : ℝ) + -1 := by
      change ∑ i ∈ ({0, 1} : Finset (Fin 4)), ω i = _
      rw [Finset.sum_pair (by decide)]
      rfl
    rw [hsum, balancedTwoClusterPartition_card₁]
    norm_num
  have hω2 : clusterMeanFreq₂ balancedTwoClusterPartition ω = 1 := by
    rw [clusterMeanFreq₂_def]
    have hsum : ∑ i ∈ balancedTwoClusterPartition.cluster₂, ω i = (1 : ℝ) + 1 := by
      change ∑ i ∈ ({2, 3} : Finset (Fin 4)), ω i = _
      rw [Finset.sum_pair (by decide)]
      rfl
    rw [hsum, balancedTwoClusterPartition_card₂]
    norm_num
  refine ⟨hω1, hω2, ?_, ?_, ?_, ?_⟩
  · rw [twoCluster_phaseDiff_rate_exact balancedTwoClusterPartition ω 9 (Real.pi / 2) 0,
      hω1, hω2, sub_zero, Real.sin_pi_div_two]
    norm_num
  · rw [twoClusterPaperDiffRHS_def, Real.sin_pi_div_two]
    norm_num
  · simpa using (twoCluster_locking_iff (by norm_num) balancedTwoClusterPartition ω (σ := 9)
      (by norm_num)).mpr (by rw [hω1, hω2]; norm_num)
  · rw [twoClusterPaperCriticalCond_def]
    norm_num

/-- Explicit counterexample showing that substituting $N_1 = N - 1, N_2 = 1$,
$\bar{\omega}_1 = 0$, and $\bar{\omega}_2 = w_{\max} \ge 0$ into `twoClusterPaperCriticalCond`
is equivalent to $w_{\max}(N - 1)^2 = \sigma(N - 2)$ rather than $N = \sigma / w_{\max} + 1$:
for $w_{\max} = 1$ and $\sigma = 4$, `twoClusterPaperCriticalSize 4 1 = 5` gives $N_1 = 4, N_2 = 1$,
for which `twoClusterPaperCriticalCond 0 1 4 5 4 1` reduces to $16 = 12$ (false). -/
theorem erratum_twoCluster_eq9_counterexample :
    twoClusterPaperCriticalSize 4 1 = 5 ∧
      ¬ twoClusterPaperCriticalCond 0 1 4 5 4 1 ∧
      (∀ {N : ℕ}, 2 ≤ N → ∀ {wMax : ℝ}, 0 ≤ wMax → ∀ σ : ℝ,
        twoClusterPaperCriticalCond 0 wMax σ N (N - 1) 1 ↔
          wMax * (N - 1 : ℝ) ^ 2 = σ * (N - 2 : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [twoClusterPaperCriticalSize_def]
    norm_num
  · rw [twoClusterPaperCriticalCond_def]
    norm_num
  · intro N hN wMax hw σ
    rw [twoClusterPaperCriticalCond_def, zero_sub, abs_neg, abs_of_nonneg hw]
    have h1N : 1 ≤ N := by omega
    have h2N : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hcast : (((N - 1 : ℕ) : ℝ)) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub h1N, Nat.cast_one]
    have hsub : (1 : ℝ) - (((N - 1 : ℕ) : ℝ)) = -((N : ℝ) - 2) := by
      rw [hcast]
      ring
    rw [Nat.cast_one, hsub, abs_neg, abs_of_nonneg (by linarith)]

end TwoClusterPaperAndErrata

/-! ### Three-cluster partition and coupled phase-difference equations -/

section ThreeClusterReduction

/-- Tripartition of an $N$-oscillator team into a bulk `mainCluster` and two distinct extreme
singletons `lowNode` and `highNode`. -/
@[ext]
structure ThreeClusterPartition (N : ℕ) where
  /-- Bulk central oscillator cluster. -/
  mainCluster : Finset (Fin N)
  /-- Lowest-frequency extreme oscillator. -/
  lowNode : Fin N
  /-- Highest-frequency extreme oscillator. -/
  highNode : Fin N
  /-- The low extreme node does not belong to `mainCluster`. -/
  low_notMem : lowNode ∉ mainCluster
  /-- The high extreme node does not belong to `mainCluster`. -/
  high_notMem : highNode ∉ mainCluster
  /-- The two extreme nodes are distinct. -/
  low_ne_high : lowNode ≠ highNode
  /-- Exhaustiveness of `mainCluster` together with `lowNode` and `highNode`. -/
  union_eq : insert lowNode (insert highNode mainCluster) = Finset.univ

/-- The cardinality of `P.mainCluster` plus $2$ equals the total team size $N$. -/
theorem ThreeClusterPartition.card_mainCluster_add_two {N : ℕ}
    (P : ThreeClusterPartition N) :
    P.mainCluster.card + 2 = N := by
  have h1 : P.highNode ∉ P.mainCluster := P.high_notMem
  have h2 : P.lowNode ∉ insert P.highNode P.mainCluster := by
    simp [P.low_notMem, P.low_ne_high]
  calc
    P.mainCluster.card + 2
      = (insert P.highNode P.mainCluster).card + 1 := by
          rw [Finset.card_insert_of_notMem h1]
    _ = (insert P.lowNode (insert P.highNode P.mainCluster)).card := by
          rw [Finset.card_insert_of_notMem h2]
    _ = (Finset.univ : Finset (Fin N)).card := by rw [P.union_eq]
    _ = N := Fintype.card_fin N

/-- Real cardinality `(P.mainCluster.card : ℝ) = (N - 2 : ℝ)` for any three-cluster partition
with $N \ge 2$. -/
theorem ThreeClusterPartition.card_mainCluster {N : ℕ} (hN : 2 ≤ N)
    (P : ThreeClusterPartition N) :
    (P.mainCluster.card : ℝ) = (N - 2 : ℝ) := by
  have hcard : P.mainCluster.card = N - 2 := by
    have hsum := P.card_mainCluster_add_two
    omega
  rw [hcard, Nat.cast_sub hN, Nat.cast_ofNat]

/-- Nonemptiness of `P.mainCluster` whenever $N \ge 3$. -/
theorem ThreeClusterPartition.mainCluster_nonempty {N : ℕ} (hN : 3 ≤ N)
    (P : ThreeClusterPartition N) :
    P.mainCluster.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hempty
  have hsum := P.card_mainCluster_add_two
  rw [hempty, Finset.card_empty] at hsum
  omega

/-- Splitting a finite sum over `Fin N` into `lowNode`, `highNode`, and `mainCluster`. -/
theorem ThreeClusterPartition.sum_eq {N : ℕ} (P : ThreeClusterPartition N) (f : Fin N → ℝ) :
    ∑ i : Fin N, f i = f P.lowNode + f P.highNode + ∑ i ∈ P.mainCluster, f i := by
  have h1 : P.highNode ∉ P.mainCluster := P.high_notMem
  have h2 : P.lowNode ∉ insert P.highNode P.mainCluster := by
    simp [P.low_notMem, P.low_ne_high]
  rw [← P.union_eq, Finset.sum_insert h2, Finset.sum_insert h1]
  ring

/-- Standard three-cluster partition of `Fin N` ($N \ge 3$) with `lowNode = 0`,
`highNode = N - 1`, and `mainCluster = {1, ..., N - 2}`. -/
def standardThreeClusterPartition (N : ℕ) (hN : 3 ≤ N) : ThreeClusterPartition N where
  mainCluster := (Finset.univ.erase ⟨0, by omega⟩).erase ⟨N - 1, by omega⟩
  lowNode := ⟨0, by omega⟩
  highNode := ⟨N - 1, by omega⟩
  low_notMem := fun h ↦ Finset.notMem_erase _ Finset.univ (Finset.mem_of_mem_erase h)
  high_notMem := Finset.notMem_erase _ _
  low_ne_high := Fin.ext_iff.not.mpr (by simp; omega)
  union_eq := by
    have hne : (⟨N - 1, by omega⟩ : Fin N) ≠ ⟨0, by omega⟩ :=
      Fin.ext_iff.not.mpr (by simp; omega)
    have hmem : (⟨N - 1, by omega⟩ : Fin N) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    rw [Finset.insert_erase hmem, Finset.insert_erase (Finset.mem_univ _)]

/-- The low node of `standardThreeClusterPartition N hN` is index $0$. -/
@[simp]
theorem standardThreeClusterPartition_lowNode (N : ℕ) (hN : 3 ≤ N) :
    (standardThreeClusterPartition N hN).lowNode = ⟨0, by omega⟩ :=
  rfl

/-- The high node of `standardThreeClusterPartition N hN` is index $N - 1$. -/
@[simp]
theorem standardThreeClusterPartition_highNode (N : ℕ) (hN : 3 ≤ N) :
    (standardThreeClusterPartition N hN).highNode = ⟨N - 1, by omega⟩ :=
  rfl

/-- Arithmetic mean natural frequency $\bar{\omega}_0 = |C_0|^{-1} \sum_{i \in C_0} \omega_i$ of
the central cluster `P.mainCluster`. -/
noncomputable def threeClusterMainMeanFreq {N : ℕ}
    (P : ThreeClusterPartition N) (ω : Fin N → ℝ) : ℝ :=
  (P.mainCluster.card : ℝ)⁻¹ * ∑ i ∈ P.mainCluster, ω i

/-- Definitional unfolding of `threeClusterMainMeanFreq`. -/
theorem threeClusterMainMeanFreq_def {N : ℕ}
    (P : ThreeClusterPartition N) (ω : Fin N → ℝ) :
    threeClusterMainMeanFreq P ω = (P.mainCluster.card : ℝ)⁻¹ * ∑ i ∈ P.mainCluster, ω i :=
  rfl

/-- Three-cluster phase configuration assigning phase $B_1$ to `P.lowNode`, phase $B_2$ to
`P.highNode`, and phase $B_0$ to all oscillators in `P.mainCluster`. -/
def threeClusterPhases {N : ℕ} (P : ThreeClusterPartition N) (B₀ B₁ B₂ : ℝ) (i : Fin N) : ℝ :=
  if i = P.lowNode then B₁ else if i = P.highNode then B₂ else B₀

/-- Definitional unfolding of `threeClusterPhases`. -/
theorem threeClusterPhases_def {N : ℕ} (P : ThreeClusterPartition N)
    (B₀ B₁ B₂ : ℝ) (i : Fin N) :
    threeClusterPhases P B₀ B₁ B₂ i =
      if i = P.lowNode then B₁ else if i = P.highNode then B₂ else B₀ :=
  rfl

/-- Evaluation of `threeClusterPhases` at `P.lowNode`. -/
@[simp]
theorem threeClusterPhases_low {N : ℕ} (P : ThreeClusterPartition N) (B₀ B₁ B₂ : ℝ) :
    threeClusterPhases P B₀ B₁ B₂ P.lowNode = B₁ := by
  simp [threeClusterPhases_def]

/-- Evaluation of `threeClusterPhases` at `P.highNode`. -/
@[simp]
theorem threeClusterPhases_high {N : ℕ} (P : ThreeClusterPartition N) (B₀ B₁ B₂ : ℝ) :
    threeClusterPhases P B₀ B₁ B₂ P.highNode = B₂ := by
  simp [threeClusterPhases_def, P.low_ne_high.symm]

/-- Evaluation of `threeClusterPhases` on members of `P.mainCluster`. -/
@[simp]
theorem threeClusterPhases_of_mem_main {N : ℕ} (P : ThreeClusterPartition N)
    (B₀ B₁ B₂ : ℝ) {i : Fin N} (hi : i ∈ P.mainCluster) :
    threeClusterPhases P B₀ B₁ B₂ i = B₀ := by
  have hlow : i ≠ P.lowNode := fun h ↦ P.low_notMem (h ▸ hi)
  have hhigh : i ≠ P.highNode := fun h ↦ P.high_notMem (h ▸ hi)
  simp [threeClusterPhases_def, hlow, hhigh]

/-- Exact three-cluster vector field for the phase difference $\alpha_{01} = B_0 - B_1$ between
the central cluster and the low extreme oscillator. -/
noncomputable def threeClusterAlpha01RHS
    (ωBar₀ ωBar₁ σ : ℝ) (N : ℕ) (α₀₁ α₁₂ : ℝ) : ℝ :=
  (ωBar₀ - ωBar₁) -
    (σ / (N - 1 : ℝ)) * Real.sin α₀₁ +
    (σ / (N - 1 : ℝ) ^ 2) * Real.sin α₁₂ -
    (σ / (N - 1 : ℝ) ^ 2) * Real.sin (α₀₁ + α₁₂)

/-- Definitional unfolding of `threeClusterAlpha01RHS`. -/
theorem threeClusterAlpha01RHS_def
    (ωBar₀ ωBar₁ σ : ℝ) (N : ℕ) (α₀₁ α₁₂ : ℝ) :
    threeClusterAlpha01RHS ωBar₀ ωBar₁ σ N α₀₁ α₁₂ =
      (ωBar₀ - ωBar₁) -
        (σ / (N - 1 : ℝ)) * Real.sin α₀₁ +
        (σ / (N - 1 : ℝ) ^ 2) * Real.sin α₁₂ -
        (σ / (N - 1 : ℝ) ^ 2) * Real.sin (α₀₁ + α₁₂) :=
  rfl

/-- Exact three-cluster vector field for the phase difference $\alpha_{12} = B_1 - B_2$ between
the two extreme oscillators. -/
noncomputable def threeClusterAlpha12RHS
    (ωBar₁ ωBar₂ σ : ℝ) (N : ℕ) (α₀₁ α₁₂ : ℝ) : ℝ :=
  (ωBar₁ - ωBar₂) +
    (σ * (N - 2 : ℝ) / (N - 1 : ℝ) ^ 2) * Real.sin α₀₁ -
    (2 * σ / (N - 1 : ℝ) ^ 2) * Real.sin α₁₂ -
    (σ * (N - 2 : ℝ) / (N - 1 : ℝ) ^ 2) * Real.sin (α₀₁ + α₁₂)

/-- Definitional unfolding of `threeClusterAlpha12RHS`. -/
theorem threeClusterAlpha12RHS_def
    (ωBar₁ ωBar₂ σ : ℝ) (N : ℕ) (α₀₁ α₁₂ : ℝ) :
    threeClusterAlpha12RHS ωBar₁ ωBar₂ σ N α₀₁ α₁₂ =
      (ωBar₁ - ωBar₂) +
        (σ * (N - 2 : ℝ) / (N - 1 : ℝ) ^ 2) * Real.sin α₀₁ -
        (2 * σ / (N - 1 : ℝ) ^ 2) * Real.sin α₁₂ -
        (σ * (N - 2 : ℝ) / (N - 1 : ℝ) ^ 2) * Real.sin (α₀₁ + α₁₂) :=
  rfl

private lemma sum_mainCluster_sin_eq {N : ℕ} (hN : 2 ≤ N)
    (P : ThreeClusterPartition N) (B₀ B₁ B₂ x : ℝ) :
    ∑ j ∈ P.mainCluster, Real.sin (x - threeClusterPhases P B₀ B₁ B₂ j) =
      (N - 2 : ℝ) * Real.sin (x - B₀) := by
  have hcongr :
      ∑ j ∈ P.mainCluster, Real.sin (x - threeClusterPhases P B₀ B₁ B₂ j) =
        ∑ _j ∈ P.mainCluster, Real.sin (x - B₀) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [threeClusterPhases_of_mem_main P B₀ B₁ B₂ hj]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, P.card_mainCluster hN]

/-- Pointwise evaluation of `teamRHS` at `P.lowNode` under `threeClusterPhases`. -/
theorem teamRHS_threeClusterPhases_low {N : ℕ} (hN : 2 ≤ N)
    (P : ThreeClusterPartition N) (ω : Fin N → ℝ) (σ B₀ B₁ B₂ : ℝ) :
    teamRHS N ω σ (threeClusterPhases P B₀ B₁ B₂) P.lowNode =
      ω P.lowNode +
        (σ * (N - 2 : ℝ) / (N - 1 : ℝ) ^ 2) * Real.sin (B₀ - B₁) -
        (σ / (N - 1 : ℝ) ^ 2) * Real.sin (B₁ - B₂) := by
  rw [teamRHS_eq_sum, P.sum_eq, threeClusterPhases_low, threeClusterPhases_high,
    sum_mainCluster_sin_eq hN P B₀ B₁ B₂ B₁, sub_self, Real.sin_zero,
    show B₁ - B₀ = -(B₀ - B₁) by ring, Real.sin_neg]
  ring

/-- Pointwise evaluation of `teamRHS` at `P.highNode` under `threeClusterPhases`. -/
theorem teamRHS_threeClusterPhases_high {N : ℕ} (hN : 2 ≤ N)
    (P : ThreeClusterPartition N) (ω : Fin N → ℝ) (σ B₀ B₁ B₂ : ℝ) :
    teamRHS N ω σ (threeClusterPhases P B₀ B₁ B₂) P.highNode =
      ω P.highNode +
        (σ / (N - 1 : ℝ) ^ 2) * Real.sin (B₁ - B₂) +
        (σ * (N - 2 : ℝ) / (N - 1 : ℝ) ^ 2) * Real.sin ((B₀ - B₁) + (B₁ - B₂)) := by
  rw [teamRHS_eq_sum, P.sum_eq, threeClusterPhases_low, threeClusterPhases_high,
    sum_mainCluster_sin_eq hN P B₀ B₁ B₂ B₂, sub_self, Real.sin_zero,
    show B₂ - B₁ = -(B₁ - B₂) by ring, Real.sin_neg,
    show B₂ - B₀ = -((B₀ - B₁) + (B₁ - B₂)) by ring, Real.sin_neg]
  ring

/-- Pointwise evaluation of `teamRHS` on members of `P.mainCluster` under `threeClusterPhases`. -/
theorem teamRHS_threeClusterPhases_of_mem_main {N : ℕ}
    (P : ThreeClusterPartition N) (ω : Fin N → ℝ) (σ B₀ B₁ B₂ : ℝ)
    {i : Fin N} (hi : i ∈ P.mainCluster) :
    teamRHS N ω σ (threeClusterPhases P B₀ B₁ B₂) i =
      ω i -
        (σ / (N - 1 : ℝ) ^ 2) * Real.sin (B₀ - B₁) -
        (σ / (N - 1 : ℝ) ^ 2) * Real.sin ((B₀ - B₁) + (B₁ - B₂)) := by
  rw [teamRHS_eq_sum, P.sum_eq, threeClusterPhases_of_mem_main P B₀ B₁ B₂ hi,
    threeClusterPhases_low, threeClusterPhases_high]
  have hmain :
      ∑ j ∈ P.mainCluster, Real.sin (B₀ - threeClusterPhases P B₀ B₁ B₂ j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [threeClusterPhases_of_mem_main P B₀ B₁ B₂ hj, sub_self, Real.sin_zero]
  rw [hmain, show B₀ - B₂ = (B₀ - B₁) + (B₁ - B₂) by ring]
  ring

/-- Exact three-cluster phase-difference velocity $\dot{\alpha}_{01}$ between the central cluster
mean phase $B_0$ and the low extreme oscillator phase $B_1$. -/
theorem threeCluster_alpha01_rate_exact {N : ℕ} (hN : 3 ≤ N)
    (P : ThreeClusterPartition N) (ω : Fin N → ℝ) (σ B₀ B₁ B₂ : ℝ) :
    (P.mainCluster.card : ℝ)⁻¹ *
        ∑ i ∈ P.mainCluster, teamRHS N ω σ (threeClusterPhases P B₀ B₁ B₂) i -
      teamRHS N ω σ (threeClusterPhases P B₀ B₁ B₂) P.lowNode =
      (threeClusterMainMeanFreq P ω - ω P.lowNode) -
        (σ / (N - 1 : ℝ)) * Real.sin (B₀ - B₁) +
        (σ / (N - 1 : ℝ) ^ 2) * Real.sin (B₁ - B₂) -
        (σ / (N - 1 : ℝ) ^ 2) * Real.sin ((B₀ - B₁) + (B₁ - B₂)) := by
  have h2N : 2 ≤ N := by omega
  have hN1 : (N - 1 : ℝ) ≠ 0 := by
    have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hc0 : (P.mainCluster.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (P.mainCluster_nonempty hN).card_pos.ne'
  have hsum :
      ∑ i ∈ P.mainCluster, teamRHS N ω σ (threeClusterPhases P B₀ B₁ B₂) i =
        (∑ i ∈ P.mainCluster, ω i) -
          (P.mainCluster.card : ℝ) *
            ((σ / (N - 1 : ℝ) ^ 2) * Real.sin (B₀ - B₁) +
              (σ / (N - 1 : ℝ) ^ 2) * Real.sin ((B₀ - B₁) + (B₁ - B₂))) := by
    have hcongr :
        ∑ i ∈ P.mainCluster, teamRHS N ω σ (threeClusterPhases P B₀ B₁ B₂) i =
          ∑ i ∈ P.mainCluster,
            (ω i -
              ((σ / (N - 1 : ℝ) ^ 2) * Real.sin (B₀ - B₁) +
                (σ / (N - 1 : ℝ) ^ 2) * Real.sin ((B₀ - B₁) + (B₁ - B₂)))) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [teamRHS_threeClusterPhases_of_mem_main P ω σ B₀ B₁ B₂ hi]
      ring
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, teamRHS_threeClusterPhases_low h2N P ω σ B₀ B₁ B₂, threeClusterMainMeanFreq_def]
  field_simp [hc0, hN1]
  ring

/-- Rewriting the exact $\dot{\alpha}_{01}$ rate in terms of `threeClusterAlpha01RHS`. -/
theorem threeCluster_alpha01_rate_eq_RHS {N : ℕ} (hN : 3 ≤ N)
    (P : ThreeClusterPartition N) (ω : Fin N → ℝ) (σ B₀ B₁ B₂ : ℝ) :
    (P.mainCluster.card : ℝ)⁻¹ *
        ∑ i ∈ P.mainCluster, teamRHS N ω σ (threeClusterPhases P B₀ B₁ B₂) i -
      teamRHS N ω σ (threeClusterPhases P B₀ B₁ B₂) P.lowNode =
      threeClusterAlpha01RHS (threeClusterMainMeanFreq P ω) (ω P.lowNode) σ N
        (B₀ - B₁) (B₁ - B₂) := by
  rw [threeCluster_alpha01_rate_exact hN P ω σ B₀ B₁ B₂, threeClusterAlpha01RHS_def]

/-- Exact three-cluster phase-difference velocity $\dot{\alpha}_{12}$ between the low extreme
oscillator phase $B_1$ and the high extreme oscillator phase $B_2$. -/
theorem threeCluster_alpha12_rate_exact {N : ℕ} (hN : 3 ≤ N)
    (P : ThreeClusterPartition N) (ω : Fin N → ℝ) (σ B₀ B₁ B₂ : ℝ) :
    teamRHS N ω σ (threeClusterPhases P B₀ B₁ B₂) P.lowNode -
      teamRHS N ω σ (threeClusterPhases P B₀ B₁ B₂) P.highNode =
      (ω P.lowNode - ω P.highNode) +
        (σ * (N - 2 : ℝ) / (N - 1 : ℝ) ^ 2) * Real.sin (B₀ - B₁) -
        (2 * σ / (N - 1 : ℝ) ^ 2) * Real.sin (B₁ - B₂) -
        (σ * (N - 2 : ℝ) / (N - 1 : ℝ) ^ 2) * Real.sin ((B₀ - B₁) + (B₁ - B₂)) := by
  have h2N : 2 ≤ N := by omega
  rw [teamRHS_threeClusterPhases_low h2N P ω σ B₀ B₁ B₂,
    teamRHS_threeClusterPhases_high h2N P ω σ B₀ B₁ B₂]
  ring

/-- Rewriting the exact $\dot{\alpha}_{12}$ rate in terms of `threeClusterAlpha12RHS`. -/
theorem threeCluster_alpha12_rate_eq_RHS {N : ℕ} (hN : 3 ≤ N)
    (P : ThreeClusterPartition N) (ω : Fin N → ℝ) (σ B₀ B₁ B₂ : ℝ) :
    teamRHS N ω σ (threeClusterPhases P B₀ B₁ B₂) P.lowNode -
      teamRHS N ω σ (threeClusterPhases P B₀ B₁ B₂) P.highNode =
      threeClusterAlpha12RHS (ω P.lowNode) (ω P.highNode) σ N (B₀ - B₁) (B₁ - B₂) := by
  rw [threeCluster_alpha12_rate_exact hN P ω σ B₀ B₁ B₂, threeClusterAlpha12RHS_def]

/-- Printed three-cluster $\dot{\alpha}_{12}$ vector field with an unsquared $(N - 1)$
denominator in the $\sin\alpha_{01}$ coupling term. -/
noncomputable def threeClusterPaperAlpha12RHS
    (ωBar₁ ωBar₂ σ : ℝ) (N : ℕ) (α₀₁ α₁₂ : ℝ) : ℝ :=
  (ωBar₁ - ωBar₂) +
    (σ * (N - 2 : ℝ) / (N - 1 : ℝ)) * Real.sin α₀₁ -
    (2 * σ / (N - 1 : ℝ) ^ 2) * Real.sin α₁₂ -
    (σ * (N - 2 : ℝ) / (N - 1 : ℝ) ^ 2) * Real.sin (α₀₁ + α₁₂)

/-- Definitional unfolding of `threeClusterPaperAlpha12RHS`. -/
theorem threeClusterPaperAlpha12RHS_def
    (ωBar₁ ωBar₂ σ : ℝ) (N : ℕ) (α₀₁ α₁₂ : ℝ) :
    threeClusterPaperAlpha12RHS ωBar₁ ωBar₂ σ N α₀₁ α₁₂ =
      (ωBar₁ - ωBar₂) +
        (σ * (N - 2 : ℝ) / (N - 1 : ℝ)) * Real.sin α₀₁ -
        (2 * σ / (N - 1 : ℝ) ^ 2) * Real.sin α₁₂ -
        (σ * (N - 2 : ℝ) / (N - 1 : ℝ) ^ 2) * Real.sin (α₀₁ + α₁₂) :=
  rfl

private lemma sin_pi_div_two_add_pi : Real.sin (Real.pi / 2 + Real.pi) = -1 := by
  rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi, Real.cos_pi_div_two, Real.sin_pi]
  ring

/-- Explicit counterexample on $K_4$ ($N = 4$, $\sigma = 9 / 2$, $w_{\max} = 1$) at
$(B_0, B_1, B_2) = (\pi / 2, 0, -\pi)$ ($\alpha_{01} = \pi / 2, \alpha_{12} = \pi$): the exact
$\dot{\alpha}_{12}$ rate from `teamRHS` vanishes, whereas
`threeClusterPaperAlpha12RHS (-1) 1 (9 / 2) 4 (Real.pi / 2) Real.pi = 2`. -/
theorem erratum_threeCluster_eq11_counterexample :
    let P := standardThreeClusterPartition 4 (by omega)
    let ω : Fin 4 → ℝ := ![(-1 : ℝ), 0, 0, 1]
    (teamRHS 4 ω (9 / 2) (threeClusterPhases P (Real.pi / 2) 0 (-Real.pi)) P.lowNode -
      teamRHS 4 ω (9 / 2) (threeClusterPhases P (Real.pi / 2) 0 (-Real.pi)) P.highNode = 0) ∧
      threeClusterPaperAlpha12RHS (-1) 1 (9 / 2) 4 (Real.pi / 2) Real.pi = 2 := by
  intro P ω
  have hlow : ω P.lowNode = -1 := rfl
  have hhigh : ω P.highNode = 1 := rfl
  constructor
  · rw [threeCluster_alpha12_rate_exact (by omega) P ω (9 / 2) (Real.pi / 2) 0 (-Real.pi),
      hlow, hhigh, show Real.pi / 2 - 0 = Real.pi / 2 by ring,
      show (0 : ℝ) - -Real.pi = Real.pi by ring,
      Real.sin_pi_div_two, Real.sin_pi, sin_pi_div_two_add_pi]
    norm_num
  · rw [threeClusterPaperAlpha12RHS_def, Real.sin_pi_div_two, Real.sin_pi, sin_pi_div_two_add_pi]
    norm_num

end ThreeClusterReduction

/-! ### Antiphase critical size roots and large-coupling asymptotics -/

section AntiphaseCriticalSize

/-- Antiphase equilibrium condition: at $\alpha_{01} = \pi / 2$ and $\alpha_{12} = \pi$ with
$\bar{\omega}_0 = 0, \bar{\omega}_1 = -w_{\max}, \bar{\omega}_2 = w_{\max}$ ($N \ge 2$), both
`threeClusterAlpha01RHS` and `threeClusterAlpha12RHS` vanish if and only if
$w_{\max} - \sigma (N - 2) / (N - 1)^2 = 0$. -/
theorem threeCluster_antiphase_eq12 {N : ℕ} (hN : 2 ≤ N) (wMax σ : ℝ) :
    (threeClusterAlpha01RHS 0 (-wMax) σ N (Real.pi / 2) Real.pi = 0 ∧
      threeClusterAlpha12RHS (-wMax) wMax σ N (Real.pi / 2) Real.pi = 0) ↔
      wMax - σ * (N - 2 : ℝ) / (N - 1 : ℝ) ^ 2 = 0 := by
  have hN1 : (N - 1 : ℝ) ≠ 0 := by
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h01 :
      threeClusterAlpha01RHS 0 (-wMax) σ N (Real.pi / 2) Real.pi =
        wMax - σ * (N - 2 : ℝ) / (N - 1 : ℝ) ^ 2 := by
    rw [threeClusterAlpha01RHS_def, Real.sin_pi_div_two, Real.sin_pi, sin_pi_div_two_add_pi]
    field_simp [hN1]
    ring
  have h12 :
      threeClusterAlpha12RHS (-wMax) wMax σ N (Real.pi / 2) Real.pi =
        -2 * (wMax - σ * (N - 2 : ℝ) / (N - 1 : ℝ) ^ 2) := by
    rw [threeClusterAlpha12RHS_def, Real.sin_pi_div_two, Real.sin_pi, sin_pi_div_two_add_pi]
    ring
  rw [h01, h12]
  constructor
  · rintro ⟨h, _⟩
    exact h
  · intro h
    exact ⟨h, by rw [h, mul_zero]⟩

/-- Upper critical team-size root
$N_+(\sigma, w_{\max}) = 1 + \frac{\sigma}{2 w_{\max}} +
\frac{\sigma}{2 w_{\max}} \sqrt{1 - \frac{4 w_{\max}}{\sigma}}$. -/
noncomputable def threeClusterCriticalSizePlus (σ wMax : ℝ) : ℝ :=
  1 + σ / (2 * wMax) + (σ / (2 * wMax)) * Real.sqrt (1 - 4 * wMax / σ)

/-- Definitional unfolding of `threeClusterCriticalSizePlus`. -/
theorem threeClusterCriticalSizePlus_def (σ wMax : ℝ) :
    threeClusterCriticalSizePlus σ wMax =
      1 + σ / (2 * wMax) + (σ / (2 * wMax)) * Real.sqrt (1 - 4 * wMax / σ) :=
  rfl

/-- Lower critical team-size root
$N_-(\sigma, w_{\max}) = 1 + \frac{\sigma}{2 w_{\max}} -
\frac{\sigma}{2 w_{\max}} \sqrt{1 - \frac{4 w_{\max}}{\sigma}}$. -/
noncomputable def threeClusterCriticalSizeMinus (σ wMax : ℝ) : ℝ :=
  1 + σ / (2 * wMax) - (σ / (2 * wMax)) * Real.sqrt (1 - 4 * wMax / σ)

/-- Definitional unfolding of `threeClusterCriticalSizeMinus`. -/
theorem threeClusterCriticalSizeMinus_def (σ wMax : ℝ) :
    threeClusterCriticalSizeMinus σ wMax =
      1 + σ / (2 * wMax) - (σ / (2 * wMax)) * Real.sqrt (1 - 4 * wMax / σ) :=
  rfl

private lemma sqrt_discriminant_sq {σ wMax : ℝ} (hw : 0 < wMax) (hσ : 4 * wMax ≤ σ) :
    Real.sqrt (1 - 4 * wMax / σ) ^ 2 = 1 - 4 * wMax / σ := by
  have hσ_pos : 0 < σ := by linarith
  exact Real.sq_sqrt (sub_nonneg.mpr ((div_le_one hσ_pos).mpr hσ))

/-- For $w_{\max} > 0$ and $\sigma \ge 4 w_{\max}$, the upper critical-size root satisfies
$N_+(\sigma, w_{\max}) \ge 3$. -/
theorem threeClusterCriticalSizePlus_ge_three {σ wMax : ℝ}
    (hw : 0 < wMax) (hσ : 4 * wMax ≤ σ) :
    3 ≤ threeClusterCriticalSizePlus σ wMax := by
  rw [threeClusterCriticalSizePlus_def]
  have hu : 2 ≤ σ / (2 * wMax) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hprod : 0 ≤ (σ / (2 * wMax)) * Real.sqrt (1 - 4 * wMax / σ) := by
    positivity
  linarith

/-- For $w_{\max} > 0$ and $\sigma \ge 4 w_{\max}$, the lower critical-size root satisfies
$N_-(\sigma, w_{\max}) > 2$. -/
theorem two_lt_threeClusterCriticalSizeMinus {σ wMax : ℝ}
    (hw : 0 < wMax) (hσ : 4 * wMax ≤ σ) :
    2 < threeClusterCriticalSizeMinus σ wMax := by
  rw [threeClusterCriticalSizeMinus_def]
  set u : ℝ := σ / (2 * wMax)
  set s : ℝ := Real.sqrt (1 - 4 * wMax / σ)
  have hσ_pos : 0 < σ := by linarith
  have hu : 2 ≤ u := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - 4 * wMax / σ := sqrt_discriminant_sq hw hσ
  have hsq_lt : (u * s) ^ 2 < (u - 1) ^ 2 := by
    have hus : (u * s) ^ 2 = u ^ 2 - 2 * u := by
      rw [mul_pow, hs_sq]
      dsimp [u]
      field_simp [hw.ne', hσ_pos.ne']
      ring
    linarith
  have hsum_pos : 0 < (u - 1) + u * s := by
    have hus_nonneg : 0 ≤ u * s := by positivity
    linarith
  have hfac : ((u - 1) - u * s) * ((u - 1) + u * s) = (u - 1) ^ 2 - (u * s) ^ 2 := by
    ring
  have hdiff_pos : 0 < (u - 1) - u * s :=
    pos_of_mul_pos_left (by linarith) hsum_pos.le
  linarith

/-- Exact solution characterization of the antiphase critical equation
$w_{\max} - \sigma (N - 2) / (N - 1)^2 = 0$ for $N \neq 1$, $w_{\max} > 0$, and
$\sigma \ge 4 w_{\max}$. -/
theorem eq12_iff_eq_threeClusterCriticalSize {σ wMax : ℝ}
    (hw : 0 < wMax) (hσ : 4 * wMax ≤ σ) (N : ℝ) :
    (N ≠ 1 ∧ wMax - σ * (N - 2) / (N - 1) ^ 2 = 0) ↔
      (N = threeClusterCriticalSizePlus σ wMax ∨
        N = threeClusterCriticalSizeMinus σ wMax) := by
  set u : ℝ := σ / (2 * wMax)
  set s : ℝ := Real.sqrt (1 - 4 * wMax / σ)
  have hσ_pos : 0 < σ := by linarith
  have hs_sq : s ^ 2 = 1 - 4 * wMax / σ := sqrt_discriminant_sq hw hσ
  have hcomplete : (u * s) ^ 2 = u ^ 2 - 2 * u := by
    rw [mul_pow, hs_sq]
    dsimp [u]
    field_simp [hw.ne', hσ_pos.ne']
    ring
  have hquad : ∀ hN1 : N ≠ 1,
      wMax - σ * (N - 2) / (N - 1) ^ 2 = 0 ↔
        (N - (1 + u)) ^ 2 = (u * s) ^ 2 := by
    intro hN1
    have hN1_sub : N - 1 ≠ 0 := sub_ne_zero.mpr hN1
    have hrat :
        wMax - σ * (N - 2) / (N - 1) ^ 2 =
          (wMax * (N - 1) ^ 2 - σ * (N - 2)) / (N - 1) ^ 2 := by
      field_simp [hN1_sub]
    have hid :
        wMax * ((N - (1 + u)) ^ 2 - (u ^ 2 - 2 * u)) =
          wMax * (N - 1) ^ 2 - σ * (N - 2) := by
      dsimp [u]
      field_simp [hw.ne']
      ring
    rw [hrat, div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hN1_sub), ← hid,
      mul_eq_zero, or_iff_right hw.ne', sub_eq_zero, hcomplete]
  constructor
  · rintro ⟨hN1, heq⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hquad hN1).mp heq) with hpos | hneg
    · left
      rw [threeClusterCriticalSizePlus_def]
      change N - (1 + u) = u * s at hpos
      linarith
    · right
      rw [threeClusterCriticalSizeMinus_def]
      change N - (1 + u) = -(u * s) at hneg
      linarith
  · rintro (rfl | rfl)
    · have hge := threeClusterCriticalSizePlus_ge_three hw hσ
      have hN1 : threeClusterCriticalSizePlus σ wMax ≠ 1 := by linarith
      refine ⟨hN1, (hquad hN1).mpr ?_⟩
      rw [threeClusterCriticalSizePlus_def]
      change (1 + u + u * s - (1 + u)) ^ 2 = (u * s) ^ 2
      ring
    · have hgt := two_lt_threeClusterCriticalSizeMinus hw hσ
      have hN1 : threeClusterCriticalSizeMinus σ wMax ≠ 1 := by linarith
      refine ⟨hN1, (hquad hN1).mpr ?_⟩
      rw [threeClusterCriticalSizeMinus_def]
      change (1 + u - u * s - (1 + u)) ^ 2 = (u * s) ^ 2
      ring

/-- Explicit quantitative error bound
$|N_+(\sigma, w_{\max}) - \sigma / w_{\max}| \le 4 w_{\max} / \sigma$ for all $w_{\max} > 0$
and $\sigma \ge 4 w_{\max}$. -/
theorem threeClusterCriticalSizePlus_asymptotic_bound {σ wMax : ℝ}
    (hw : 0 < wMax) (hσ : 4 * wMax ≤ σ) :
    |threeClusterCriticalSizePlus σ wMax - σ / wMax| ≤ 4 * wMax / σ := by
  rw [threeClusterCriticalSizePlus_def]
  set s : ℝ := Real.sqrt (1 - 4 * wMax / σ)
  have hσ_pos : 0 < σ := by linarith
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - 4 * wMax / σ := sqrt_discriminant_sq hw hσ
  have h1s_pos : 0 < 1 + s := by linarith
  have hden_ge : 1 ≤ (1 + s) ^ 2 := by nlinarith
  have hid :
      1 + σ / (2 * wMax) + (σ / (2 * wMax)) * s - σ / wMax =
        -(4 * wMax / σ) / (1 + s) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 h1s_pos.ne')]
    have hmul :
        (1 + σ / (2 * wMax) + (σ / (2 * wMax)) * s - σ / wMax) * (1 + s) ^ 2 =
          (1 + s) ^ 2 - (σ / (2 * wMax)) * (1 - s ^ 2) * (1 + s) := by
      ring
    rw [hmul, hs_sq]
    have hsimp :
        (1 + s) ^ 2 - (σ / (2 * wMax)) * (1 - (1 - 4 * wMax / σ)) * (1 + s) =
          s ^ 2 - 1 := by
      field_simp [hw.ne', hσ_pos.ne']
      ring
    rw [hsimp, hs_sq]
    ring
  rw [hid, abs_div, abs_neg, abs_of_nonneg (by positivity), abs_of_pos (sq_pos_of_pos h1s_pos)]
  exact div_le_self (by positivity) hden_ge

/-- Large-coupling asymptotic expansion
$N_+(\sigma, w_{\max}) - \sigma / w_{\max} = \mathcal{O}(\sigma^{-1})$ as $\sigma \to \infty$
for any $w_{\max} > 0$. -/
theorem threeClusterCriticalSizePlus_isBigO {wMax : ℝ} (hw : 0 < wMax) :
    (fun σ ↦ threeClusterCriticalSizePlus σ wMax - σ / wMax) =O[Filter.atTop]
      (fun σ ↦ σ⁻¹) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 * wMax, Filter.eventually_atTop.2 ⟨4 * wMax, fun σ hσ ↦ ?_⟩⟩
  have hσ_pos : 0 < σ := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hσ_pos]
  have hbound := threeClusterCriticalSizePlus_asymptotic_bound hw hσ
  rwa [div_eq_mul_inv] at hbound

end AntiphaseCriticalSize

end Papers.arxiv_2311_15228
