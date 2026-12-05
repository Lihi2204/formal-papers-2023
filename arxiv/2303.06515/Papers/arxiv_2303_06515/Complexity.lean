module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Kimberly Villalobos
   Carballo, "Multistage Stochastic Optimization via Kernels", arXiv:2303.06515,
   https://arxiv.org/abs/2303.06515. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Papers.arxiv_2303_06515.AssumptionsAndLemmas

/-!
# Space and Time Complexity and Covering-Number Dictionary Analysis

Formalizes the sound components of Section 6 (`\label{sec:complexity}`, lines 430–440) of Dimitris
Bertsimas and Kimberly Villalobos Carballo, *"Multistage Stochastic Optimization via Kernels"*
(`arXiv:2303.06515v1`): the multistage kernel feature map into
$\mathcal{H}_1 \times \dots \times \mathcal{H}_T$, compactness and finiteness/monotonicity of its
covering and packing numbers at radius $\frac{P_2 \eta}{C}$, the dimension-free feature-distance
bound and one-step KOMP dictionary non-expansion on covered samples, pairwise-separated packing and
covering bounds, per-iteration $\mathcal{O}(M_n^2)$ space and $\mathcal{O}(M_n^3)$ time bounds for
SMOK, and the $\Omega(N^2)$ / $\Omega(N^3)$ growth of unpruned MOK ($\varepsilon_n < 0$).

The paper's multi-step uniform dictionary-size bound $M_n \le M$ by the covering number at radius
$\frac{P_2 \eta}{C}$ (`kernels.tex:438`) is refuted under all standing and local hypotheses in
`ComplexityRefutation.lean` (`refuted_section6_covering_bound`), and the strictly dependent
cumulative $\mathcal{O}(N M^2)$ space and $\mathcal{O}(N M^3)$ time bounds (`kernels.tex:440`) are
accordingly omitted.

## Main declarations

* `Papers.arxiv_2303_06515.kernelFeatureMap`, `Papers.arxiv_2303_06515.kernelFeatureRange`,
  `Papers.arxiv_2303_06515.dist_kernelFeatureMap_sq`,
  `Papers.arxiv_2303_06515.continuous_kernelFeatureMap`,
  `Papers.arxiv_2303_06515.isCompact_kernelFeatureRange`,
  `Papers.arxiv_2303_06515.totallyBounded_kernelFeatureRange`: multistage kernel feature map
  $\mathbf{z} \mapsto (K_1(\mathbf{z}_0, \cdot), \dots, K_T(\mathbf{z}_{0:T-1}, \cdot))$ and
  compactness of its range under Assumption 1.
* `Papers.arxiv_2303_06515.pruningCoverRadius`,
  `Papers.arxiv_2303_06515.packingNumber_kernelFeatureRange_ne_top`,
  `Papers.arxiv_2303_06515.coveringNumber_kernelFeatureRange_ne_top`,
  `Papers.arxiv_2303_06515.coveringNumber_pruningCoverRadius_anti_eta`,
  `Papers.arxiv_2303_06515.coveringNumber_pruningCoverRadius_anti_P2`: finiteness and
  monotonicity of the covering and packing numbers at radius $\frac{P_2 \eta}{C}$ (independent of
  sample count $N$).
* `Papers.arxiv_2303_06515.norm_fullGradAtom_sub_le_dist_kernelFeatureMap`,
  `Papers.arxiv_2303_06515.norm_fsgdStep_sub_dictProj_le_of_mem_dict`,
  `Papers.arxiv_2303_06515.smokStep_dict_length_le_of_dist_le`,
  `Papers.arxiv_2303_06515.dict_length_le_packingNumber_of_pairwise_dist_gt`,
  `Papers.arxiv_2303_06515.dict_length_le_coveringNumber_half_of_pairwise_dist_gt`: exact
  dimension-free feature-Lipschitz bound on gradient atoms, KOMP non-expansion on
  $\frac{P_2 \eta}{C}$-covered samples, and packing/covering bounds on separated dictionaries.
* `Papers.arxiv_2303_06515.smokIterSpace`,
  `Papers.arxiv_2303_06515.card_smokStateEntries_eq_smokIterSpace`,
  `Papers.arxiv_2303_06515.smokIterTimeScratch`,
  `Papers.arxiv_2303_06515.smokIterTimeWorstCase`,
  `Papers.arxiv_2303_06515.smokIterTime_of_removals_le_worstCase`,
  `Papers.arxiv_2303_06515.smokIterSpace_le_mul_sq`,
  `Papers.arxiv_2303_06515.smokIterTimeWorstCase_le_mul_cube`,
  `Papers.arxiv_2303_06515.smokDictSize_smokZeroInit_eq_of_neg`,
  `Papers.arxiv_2303_06515.smokIterSpace_last_ge_of_neg`: per-iteration SMOK complexity bounds
  $\mathcal{O}(M_n^2)$ and $\mathcal{O}(M_n^3)$ versus $\Omega(N^2)$ / $\Omega(N^3)$ unpruned MOK
  complexity.

## Source correspondence

* Section 6 (`\label{sec:complexity}`, lines 430–440):
  - Per-iteration space and time complexity (lines 433–435): `smokIterSpace`,
    `card_smokStateEntries_eq_smokIterSpace`, `smokIterTimeScratch`, `smokIterTimeWorstCase`,
    `smokIterTime_of_removals_le_worstCase`, `smokIterSpace_le_mul_sq`,
    `smokIterTimeWorstCase_le_mul_cube`.
  - Feature covering number, finiteness, monotonicity in $\eta$ and $P_2$, and one-step KOMP
    pruning (line 438): `kernelFeatureMap`, `kernelFeatureRange`, `isCompact_kernelFeatureRange`,
    `pruningCoverRadius`, `coveringNumber_kernelFeatureRange_ne_top`,
    `coveringNumber_pruningCoverRadius_anti_eta`, `coveringNumber_pruningCoverRadius_anti_P2`,
    `smokStep_dict_length_le_of_dist_le`, `dict_length_le_packingNumber_of_pairwise_dist_gt`,
    `dict_length_le_coveringNumber_half_of_pairwise_dist_gt`.
  - Unpruned MOK $\Omega(N^2)$ complexity (line 440): `kompDict_eq_self_of_neg`,
    `smokDictSize_smokZeroInit_eq_of_neg`, `smokIterSpace_last_ge_of_neg`,
    `sq_le_two_mul_sum_smokDictSize_of_neg`.

## Formalization Notes

* **Section 6, dictionary-size covering bound (`arXiv:2303.06515v1`, lines 438–440)**: see
  `ComplexityRefutation.lean` (`refuted_section6_covering_bound` and
  `erratum_pairwise_separated_exceeds_coveringNumber`) and `README.md` (`## Refuted Key Results`).
-/

public section

noncomputable section

open InnerProductSpace Filter Set
open scoped BigOperators Topology NNReal ENNReal

namespace Papers.arxiv_2303_06515

section KernelFeatureMap

variable {X : Type*} {T : ℕ} {W : Fin T → Type*}
variable (H : Fin T → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
  [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData X W t) ℝ]

/-- Multistage kernel feature transformation
$\Phi(\mathbf{z}) = (K_1(\mathbf{z}_0, \cdot), \dots, K_T(\mathbf{z}_{0:T-1}, \cdot))$ in
`PiLp 2 H` (`Section 6`, line 438). -/
def kernelFeatureMap (z : FullData X W) : PiLp 2 H :=
  WithLp.toLp 2 fun t : Fin T ↦ RKHS.scalarKer (H t) (prefixDataProj t z)

theorem kernelFeatureMap_def (z : FullData X W) :
    kernelFeatureMap H z =
      WithLp.toLp 2 fun t : Fin T ↦ RKHS.scalarKer (H t) (prefixDataProj t z) := by
  rw [kernelFeatureMap]

@[simp, grind =]
theorem kernelFeatureMap_apply (z : FullData X W) (t : Fin T) :
    kernelFeatureMap H z t = RKHS.scalarKer (H t) (prefixDataProj t z) := by
  rw [kernelFeatureMap_def]

/-- Range $\Phi(\mathcal{Z}) \subseteq \mathcal{H}_1 \times \dots \times \mathcal{H}_T$ of
multistage kernel transformations (`Section 6`, line 438). -/
def kernelFeatureRange : Set (PiLp 2 H) := Set.range (kernelFeatureMap (X := X) (W := W) H)

theorem kernelFeatureRange_def :
    kernelFeatureRange (X := X) (W := W) H = Set.range (kernelFeatureMap (X := X) (W := W) H) := by
  rw [kernelFeatureRange]

/-- Squared metric distance between multistage kernel feature vectors equals the stagewise sum of
squared Hilbert distances $\|K_t(\mathbf{z}_{1,0:t-1}, \cdot) -
K_t(\mathbf{z}_{2,0:t-1}, \cdot)\|_{\mathcal{H}_t}^2$. -/
theorem dist_kernelFeatureMap_sq (z₁ z₂ : FullData X W) :
    dist (kernelFeatureMap H z₁) (kernelFeatureMap H z₂) ^ 2 =
      ∑ t : Fin T,
        ‖RKHS.scalarKer (H t) (prefixDataProj t z₁) -
          RKHS.scalarKer (H t) (prefixDataProj t z₂)‖ ^ 2 := by
  rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [WithLp.ofLp_sub, Pi.sub_apply, kernelFeatureMap_apply, kernelFeatureMap_apply]

/-- Stagewise squared reproducing-kernel distance in terms of scalar kernel evaluations. -/
theorem norm_scalarKer_sub_sq (t : Fin T) (x₁ x₂ : PrefixData X W t) :
    ‖RKHS.scalarKer (H t) x₁ - RKHS.scalarKer (H t) x₂‖ ^ 2 =
      stageKernel H t x₁ x₁ - 2 * stageKernel H t x₁ x₂ + stageKernel H t x₂ x₂ := by
  rw [norm_sub_sq_real, norm_scalarKer_sq, norm_scalarKer_sq, inner_scalarKer_scalarKer_eq]

/-- Continuity of `kernelFeatureMap H` whenever every scalar `stageKernel H t` is jointly
continuous. -/
theorem continuous_kernelFeatureMap_of_continuous_stageKernel [TopologicalSpace X]
    [∀ t, TopologicalSpace (W t)]
    (hk : ∀ t : Fin T, Continuous (fun p : PrefixData X W t × PrefixData X W t ↦
      stageKernel H t p.1 p.2)) :
    Continuous (kernelFeatureMap (X := X) (W := W) H) := by
  rw [show kernelFeatureMap (X := X) (W := W) H =
      fun z ↦ WithLp.toLp 2 fun t ↦ RKHS.scalarKer (H t) (prefixDataProj t z) from
    funext (kernelFeatureMap_def H)]
  exact (PiLp.continuous_toLp 2 H).comp (continuous_pi fun t ↦
    (continuous_scalarKer_of_continuous_stageKernel H t (hk t)).comp
      (continuous_prefixDataProj t))

/-- Continuity of `kernelFeatureMap H` under `Assumption1 H κ`. -/
theorem continuous_kernelFeatureMap [TopologicalSpace X] [∀ t, TopologicalSpace (W t)]
    {κ : ℝ} (hA1 : Assumption1 (X := X) (W := W) H κ) :
    Continuous (kernelFeatureMap (X := X) (W := W) H) :=
  continuous_kernelFeatureMap_of_continuous_stageKernel H ((assumption1_iff H κ).mp hA1).2.1

/-- **Compactness of the kernel feature range (`Section 6`, line 438)**: under compact covariate
and disturbance domains and `Assumption1 H κ`, `kernelFeatureRange H` is compact in `PiLp 2 H`. -/
theorem isCompact_kernelFeatureRange [TopologicalSpace X] [CompactSpace X]
    [∀ t, TopologicalSpace (W t)] [∀ t, CompactSpace (W t)] {κ : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ) :
    IsCompact (kernelFeatureRange (X := X) (W := W) H) := by
  rw [kernelFeatureRange_def]
  exact isCompact_range (continuous_kernelFeatureMap H hA1)

/-- Total boundedness of `kernelFeatureRange H` on compact data spaces under `Assumption1 H κ`. -/
theorem totallyBounded_kernelFeatureRange [TopologicalSpace X] [CompactSpace X]
    [∀ t, TopologicalSpace (W t)] [∀ t, CompactSpace (W t)] {κ : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ) :
    TotallyBounded (kernelFeatureRange (X := X) (W := W) H) :=
  (isCompact_kernelFeatureRange H hA1).totallyBounded

end KernelFeatureMap

section CoveringAndPackingBounds

variable {X : Type*} {T : ℕ} {W : Fin T → Type*}
variable (H : Fin T → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
  [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData X W t) ℝ]

/-- Section 6 dictionary pruning radius $\frac{P_2 \eta}{C}$ (`Section 6`, line 438) as `ℝ≥0`. -/
def pruningCoverRadius (P₂ η C : ℝ) : ℝ≥0 := Real.toNNReal (P₂ * η / C)

theorem pruningCoverRadius_def (P₂ η C : ℝ) :
    pruningCoverRadius P₂ η C = Real.toNNReal (P₂ * η / C) := by rw [pruningCoverRadius]

@[simp, grind =]
theorem coe_pruningCoverRadius_of_nonneg {P₂ η C : ℝ} (hP₂ : 0 ≤ P₂) (hη : 0 ≤ η) (hC : 0 ≤ C) :
    (pruningCoverRadius P₂ η C : ℝ) = P₂ * η / C := by
  rw [pruningCoverRadius_def, Real.coe_toNNReal _ (div_nonneg (mul_nonneg hP₂ hη) hC)]

theorem pruningCoverRadius_pos {P₂ η C : ℝ} (hP₂ : 0 < P₂) (hη : 0 < η) (hC : 0 < C) :
    0 < pruningCoverRadius P₂ η C := by
  rw [pruningCoverRadius_def]; exact Real.toNNReal_pos.mpr (div_pos (mul_pos hP₂ hη) hC)

/-- **Finiteness of the packing number (`Section 6`, line 438)**: on compact data spaces under
`Assumption1 H κ`, `Metric.packingNumber r (kernelFeatureRange H) < ⊤` for every `0 < r`. -/
theorem packingNumber_kernelFeatureRange_lt_top [TopologicalSpace X] [CompactSpace X]
    [∀ t, TopologicalSpace (W t)] [∀ t, CompactSpace (W t)] {κ : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ) {r : ℝ≥0} (hr : 0 < r) :
    Metric.packingNumber r (kernelFeatureRange (X := X) (W := W) H) < ⊤ := by
  obtain ⟨C, _, hCfin, hCcov⟩ := Metric.exists_finite_isCover_of_totallyBounded
    (div_pos hr zero_lt_two).ne' (totallyBounded_kernelFeatureRange H hA1)
  have h2 : 2 * (r / 2) = r := mul_div_cancel₀ r two_ne_zero
  calc Metric.packingNumber r (kernelFeatureRange (X := X) (W := W) H)
      = Metric.packingNumber (2 * (r / 2)) (kernelFeatureRange (X := X) (W := W) H) := by rw [h2]
    _ ≤ Metric.externalCoveringNumber (r / 2) (kernelFeatureRange (X := X) (W := W) H) :=
        Metric.packingNumber_two_mul_le_externalCoveringNumber (r / 2) _
    _ ≤ C.encard := hCcov.externalCoveringNumber_le_encard
    _ < ⊤ := hCfin.encard_lt_top

/-- Non-top form of `packingNumber_kernelFeatureRange_lt_top`. -/
theorem packingNumber_kernelFeatureRange_ne_top [TopologicalSpace X] [CompactSpace X]
    [∀ t, TopologicalSpace (W t)] [∀ t, CompactSpace (W t)] {κ : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ) {r : ℝ≥0} (hr : 0 < r) :
    Metric.packingNumber r (kernelFeatureRange (X := X) (W := W) H) ≠ ⊤ :=
  (packingNumber_kernelFeatureRange_lt_top H hA1 hr).ne

/-- **Finiteness of the covering number (`Section 6`, line 438)**: on compact data spaces under
`Assumption1 H κ`, `Metric.coveringNumber r (kernelFeatureRange H) < ⊤` for every `0 < r`. -/
theorem coveringNumber_kernelFeatureRange_lt_top [TopologicalSpace X] [CompactSpace X]
    [∀ t, TopologicalSpace (W t)] [∀ t, CompactSpace (W t)] {κ : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ) {r : ℝ≥0} (hr : 0 < r) :
    Metric.coveringNumber r (kernelFeatureRange (X := X) (W := W) H) < ⊤ :=
  (Metric.coveringNumber_le_packingNumber r _).trans_lt
    (packingNumber_kernelFeatureRange_lt_top H hA1 hr)

/-- Non-top form of `coveringNumber_kernelFeatureRange_lt_top`. -/
theorem coveringNumber_kernelFeatureRange_ne_top [TopologicalSpace X] [CompactSpace X]
    [∀ t, TopologicalSpace (W t)] [∀ t, CompactSpace (W t)] {κ : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ) {r : ℝ≥0} (hr : 0 < r) :
    Metric.coveringNumber r (kernelFeatureRange (X := X) (W := W) H) ≠ ⊤ :=
  (coveringNumber_kernelFeatureRange_lt_top H hA1 hr).ne

/-- Finiteness of the covering number at the Section 6 pruning radius $\frac{P_2 \eta}{C}$ when
$P_2, \eta, C > 0$, independent of the sample size $N$. -/
theorem coveringNumber_pruningCoverRadius_ne_top [TopologicalSpace X] [CompactSpace X]
    [∀ t, TopologicalSpace (W t)] [∀ t, CompactSpace (W t)] {κ : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ) {P₂ η C : ℝ}
    (hP₂ : 0 < P₂) (hη : 0 < η) (hC : 0 < C) :
    Metric.coveringNumber (pruningCoverRadius P₂ η C)
      (kernelFeatureRange (X := X) (W := W) H) ≠ ⊤ :=
  coveringNumber_kernelFeatureRange_ne_top H hA1 (pruningCoverRadius_pos hP₂ hη hC)

/-- Finiteness of the packing number at the Section 6 pruning radius $\frac{P_2 \eta}{C}$ when
$P_2, \eta, C > 0$, independent of the sample size $N$. -/
theorem packingNumber_pruningCoverRadius_ne_top [TopologicalSpace X] [CompactSpace X]
    [∀ t, TopologicalSpace (W t)] [∀ t, CompactSpace (W t)] {κ : ℝ}
    (hA1 : Assumption1 (X := X) (W := W) H κ) {P₂ η C : ℝ}
    (hP₂ : 0 < P₂) (hη : 0 < η) (hC : 0 < C) :
    Metric.packingNumber (pruningCoverRadius P₂ η C)
      (kernelFeatureRange (X := X) (W := W) H) ≠ ⊤ :=
  packingNumber_kernelFeatureRange_ne_top H hA1 (pruningCoverRadius_pos hP₂ hη hC)

/-- **Antitonicity of the covering number in step size $\eta$ (`Section 6`, line 438)**: increasing
$\eta_1 \le \eta_2$ (for $P_2 \ge 0$ and $C > 0$) decreases the covering number at radius
$\frac{P_2 \eta}{C}$. -/
theorem coveringNumber_pruningCoverRadius_anti_eta {P₂ C : ℝ} (hP₂ : 0 ≤ P₂) (hC : 0 < C)
    {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) :
    Metric.coveringNumber (pruningCoverRadius P₂ η₂ C)
        (kernelFeatureRange (X := X) (W := W) H) ≤
      Metric.coveringNumber (pruningCoverRadius P₂ η₁ C)
        (kernelFeatureRange (X := X) (W := W) H) := by
  refine Metric.coveringNumber_anti ?_
  rw [pruningCoverRadius_def, pruningCoverRadius_def]
  exact Real.toNNReal_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hη hP₂) hC.le)

/-- **Antitonicity of the covering number in error-scale $P_2$ (`Section 6`, line 438)**:
increasing $P_{2,1} \le P_{2,2}$ (for $\eta \ge 0$ and $C > 0$) decreases the covering number at
radius $\frac{P_2 \eta}{C}$. -/
theorem coveringNumber_pruningCoverRadius_anti_P2 {η C : ℝ} (hη : 0 ≤ η) (hC : 0 < C)
    {P₂₁ P₂₂ : ℝ} (hP₂ : P₂₁ ≤ P₂₂) :
    Metric.coveringNumber (pruningCoverRadius P₂₂ η C)
        (kernelFeatureRange (X := X) (W := W) H) ≤
      Metric.coveringNumber (pruningCoverRadius P₂₁ η C)
        (kernelFeatureRange (X := X) (W := W) H) := by
  refine Metric.coveringNumber_anti ?_
  rw [pruningCoverRadius_def, pruningCoverRadius_def]
  exact Real.toNNReal_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hP₂ hη) hC.le)

end CoveringAndPackingBounds

section KOMPDictionaryPruning

variable {X : Type*} {T : ℕ} {W : Fin T → Type*}
variable (H : Fin T → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
  [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData X W t) ℝ] {r : Fin T → ℕ}

private lemma fullGradAtom_coord (v : DecisionVec T r) (z : FullData X W) (t : Fin T)
    (i : Fin (r t)) :
    (fullGradAtom H v z) t i = v t i • RKHS.scalarKer (H t) (prefixDataProj t z) := by
  rw [fullGradAtom_def, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  change (∑ s : Fin T, (stageGradAtom H s (v s) (prefixDataProj s z)) t i) = _
  rw [Finset.sum_eq_single t]
  · rw [stageGradAtom_def, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    change (∑ j : Fin (r t), (v t j • productAtom H r t j (prefixDataProj t z)) t i) = _
    rw [Finset.sum_eq_single i]
    · rw [WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, productAtom_def,
        coordEmbed_apply_same]
    · intro j _ hji
      rw [WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, productAtom_def,
        coordEmbed_apply_of_ne_coord H r t hji.symm, smul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · intro s _ hst
    rw [stageGradAtom_def, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, productAtom_def,
        coordEmbed_apply_of_ne_stage H r hst.symm, smul_zero]
  · intro ht; exact (ht (Finset.mem_univ t)).elim

/-- **Dimension-free feature-Lipschitz bound on `fullGradAtom` (`Section 6`, line 438)**: for any
decision vector $\mathbf{v}$ and realizations $\mathbf{z}_1, \mathbf{z}_2 \in \mathcal{Z}$,
$\|\mathrm{fullGradAtom}(H, \mathbf{v}, \mathbf{z}_1) -
\mathrm{fullGradAtom}(H, \mathbf{v}, \mathbf{z}_2)\|_{\mathcal{H}} \le
\|\mathbf{v}\|_2 \cdot \mathrm{dist}(\Phi(\mathbf{z}_1), \Phi(\mathbf{z}_2))$. -/
theorem norm_fullGradAtom_sub_le_dist_kernelFeatureMap (v : DecisionVec T r)
    (z₁ z₂ : FullData X W) :
    ‖fullGradAtom H v z₁ - fullGradAtom H v z₂‖ ≤
      ‖v‖ * dist (kernelFeatureMap H z₁) (kernelFeatureMap H z₂) := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg v) dist_nonneg)
  have hcoord_sq : ‖fullGradAtom H v z₁ - fullGradAtom H v z₂‖ ^ 2 =
      ∑ t : Fin T, ‖v t‖ ^ 2 *
        ‖RKHS.scalarKer (H t) (prefixDataProj t z₁) -
          RKHS.scalarKer (H t) (prefixDataProj t z₂)‖ ^ 2 := by
    rw [productRKHS_norm_sq]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hsum : (∑ i : Fin (r t), ‖(fullGradAtom H v z₁ - fullGradAtom H v z₂) t i‖ ^ 2) =
        ∑ i : Fin (r t), (v t i) ^ 2 *
          ‖RKHS.scalarKer (H t) (prefixDataProj t z₁) -
            RKHS.scalarKer (H t) (prefixDataProj t z₂)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_sub, Pi.sub_apply,
        fullGradAtom_coord, fullGradAtom_coord, ← smul_sub, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
    rw [hsum, ← Finset.sum_mul, EuclideanSpace.real_norm_sq_eq]
  calc ‖fullGradAtom H v z₁ - fullGradAtom H v z₂‖ ^ 2
      = ∑ t : Fin T, ‖v t‖ ^ 2 *
          ‖RKHS.scalarKer (H t) (prefixDataProj t z₁) -
            RKHS.scalarKer (H t) (prefixDataProj t z₂)‖ ^ 2 := hcoord_sq
    _ ≤ ∑ t : Fin T, ‖v‖ ^ 2 *
          ‖RKHS.scalarKer (H t) (prefixDataProj t z₁) -
            RKHS.scalarKer (H t) (prefixDataProj t z₂)‖ ^ 2 := by
        refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hv_sq : ‖v‖ ^ 2 = ∑ s : Fin T, ‖v s‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ v
        rw [hv_sq]
        exact Finset.single_le_sum (fun s _ ↦ sq_nonneg ‖v s‖) (Finset.mem_univ t)
    _ = (‖v‖ * dist (kernelFeatureMap H z₁) (kernelFeatureMap H z₂)) ^ 2 := by
        rw [← Finset.mul_sum, ← dist_kernelFeatureMap_sq, ← mul_pow]

private lemma fullGradAtom_mem_dictListSpan {D : List (FullData X W)} (v : DecisionVec T r)
    {d : FullData X W} (hd : d ∈ D) :
    fullGradAtom H v d ∈ dictListSpan (r := r) H D := by
  obtain ⟨m, rfl⟩ := List.mem_iff_get.mp hd
  rw [fullGradAtom_def]
  refine Submodule.sum_mem _ fun t _ ↦ ?_
  rw [stageGradAtom_def]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  rw [dictListSpan_def, multistageSampleSubspace_def]
  exact Submodule.subset_span ⟨⟨t, i, m⟩, rfl⟩

/-- **FSGD subspace residual bound from dictionary proximity**: if `it.MemSpan H`,
`Assumption2 L C`, `0 ≤ η`, and `d ∈ it.dict`, then projecting `fsgdStep H L lam η it.u z` onto
`it.dict` incurs error at most $\eta C \,\mathrm{dist}(\Phi(\mathbf{z}), \Phi(\mathbf{d}))$. -/
theorem norm_fsgdStep_sub_dictProj_le_of_mem_dict
    {L : DecisionVec T r → FullData X W → ℝ} {C : ℝ} (hL : Assumption2 L C)
    (lam : ℝ) {η : ℝ} (hη : 0 ≤ η) {it : SMOKIterate X W H r} (hit : it.MemSpan H)
    (z : FullData X W) {d : FullData X W} (hd : d ∈ it.dict) :
    ‖fsgdStep H L lam η it.u z - dictProj H it.dict (fsgdStep H L lam η it.u z)‖ ≤
      η * C * dist (kernelFeatureMap H z) (kernelFeatureMap H d) := by
  set g := gradient (fun w ↦ L w z) (evalDecision H it.u z)
  let vCand : ProductRKHS H r := (1 - η * lam) • it.u - η • fullGradAtom H g d
  have hvCand : vCand ∈ dictListSpan (r := r) H it.dict :=
    Submodule.sub_mem _ (Submodule.smul_mem _ _ ((SMOKIterate.memSpan_iff H it).mp hit))
      (Submodule.smul_mem _ _ (fullGradAtom_mem_dictListSpan H g hd))
  have hproj : ‖fsgdStep H L lam η it.u z - dictProj H it.dict (fsgdStep H L lam η it.u z)‖ ≤
      ‖fsgdStep H L lam η it.u z - vCand‖ :=
    le_of_sq_le_sq (norm_sub_dictProj_sq_le H it.dict _ hvCand) (norm_nonneg _)
  have hdiff : fsgdStep H L lam η it.u z - vCand =
      -(η • (fullGradAtom H g z - fullGradAtom H g d)) := by
    simp only [fsgdStep_def, lossFuncGrad_def, vCand, g, smul_sub]; abel
  calc ‖fsgdStep H L lam η it.u z - dictProj H it.dict (fsgdStep H L lam η it.u z)‖
      ≤ ‖fsgdStep H L lam η it.u z - vCand‖ := hproj
    _ = η * ‖fullGradAtom H g z - fullGradAtom H g d‖ := by
        rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη]
    _ ≤ η * (‖g‖ * dist (kernelFeatureMap H z) (kernelFeatureMap H d)) :=
        mul_le_mul_of_nonneg_left (norm_fullGradAtom_sub_le_dist_kernelFeatureMap H g z d) hη
    _ ≤ η * (C * dist (kernelFeatureMap H z) (kernelFeatureMap H d)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (norm_gradient_le_of_assumption2 hL z _) dist_nonneg) hη
    _ = η * C * dist (kernelFeatureMap H z) (kernelFeatureMap H d) := (mul_assoc _ _ _).symm

private lemma eraseIdx_append_singleton {α : Type*} :
    ∀ (l : List α) (z : α), (l ++ [z]).eraseIdx l.length = l
  | [], _ => rfl
  | _ :: xs, z => congr_arg (_ :: ·) (eraseIdx_append_singleton xs z)

/-- **One-step KOMP dictionary non-expansion on covered samples (`Section 6`, line 438, Koppel et
al. 2016 Theorem 3)**: under `it.MemSpan H`, `Assumption2 L C`, `0 < C`, `0 ≤ η`, and
`ε = P₂ * η ^ 2`, whenever `z` lies within feature distance `P₂ * η / C` of some `d ∈ it.dict`,
KOMP prunes at least one atom so `(smokStep H L lam η ε it z).dict.length ≤ it.dict.length`. -/
theorem smokStep_dict_length_le_of_dist_le
    {L : DecisionVec T r → FullData X W → ℝ} {C : ℝ} (hL : Assumption2 L C) (hC : 0 < C)
    (lam : ℝ) {P₂ η ε : ℝ} (hη : 0 ≤ η) (hε : ε = P₂ * η ^ 2)
    {it : SMOKIterate X W H r} (hit : it.MemSpan H) (z : FullData X W)
    (hcov : ∃ d ∈ it.dict, dist (kernelFeatureMap H z) (kernelFeatureMap H d) ≤ P₂ * η / C) :
    (smokStep H L lam η ε it z).dict.length ≤ it.dict.length := by
  obtain ⟨d, hd, hdist⟩ := hcov
  set u_tilde := fsgdStep H L lam η it.u z
  have hres : ‖u_tilde - dictProj H it.dict u_tilde‖ ≤ ε := by
    calc ‖u_tilde - dictProj H it.dict u_tilde‖
        ≤ η * C * dist (kernelFeatureMap H z) (kernelFeatureMap H d) :=
          norm_fsgdStep_sub_dictProj_le_of_mem_dict H hL lam hη hit z hd
      _ ≤ η * C * (P₂ * η / C) := mul_le_mul_of_nonneg_left hdist (mul_nonneg hη hC.le)
      _ = P₂ * η ^ 2 := by have hCne : C ≠ 0 := hC.ne'; field_simp [hCne]
      _ = ε := hε.symm
  obtain ⟨a, as, hcons⟩ := List.exists_cons_of_ne_nil
    (List.append_ne_nil_of_right_ne_nil it.dict (List.cons_ne_nil z []))
  have hlen : as.length = it.dict.length := by
    have h := congr_arg List.length hcons
    simp only [List.length_append, List.length_cons, List.length_nil] at h; omega
  rw [smokStep_dict_eq_kompDict, hcons, kompDict_cons]
  dsimp only
  let γ : Fin (as.length + 1) → ℝ := fun j ↦
    ‖u_tilde - dictProj H ((a :: as).eraseIdx j.1) u_tilde‖
  let jLast : Fin (as.length + 1) := ⟨it.dict.length, by omega⟩
  have hjLast_eq : (a :: as).eraseIdx jLast.1 = it.dict := by
    rw [← hcons]; exact eraseIdx_append_singleton it.dict z
  have hmin : γ (argminFin γ) ≤ ε :=
    (argminFin_le γ jLast).trans (by simpa only [γ, hjLast_eq] using hres)
  split_ifs with hcond
  · have hsub := length_kompDict_le H u_tilde ε ((a :: as).eraseIdx (argminFin γ).1)
    have herase : ((a :: as).eraseIdx (argminFin γ).1).length = it.dict.length := by
      rw [List.length_eraseIdx_of_lt (by simpa only [List.length_cons] using (argminFin γ).2),
        List.length_cons]; omega
    exact hsub.trans_eq herase
  · exact absurd hmin hcond

/-- Formulation of `smokStep_dict_length_le_of_dist_le` directly in terms of `pruningCoverRadius`
for $P_2 \ge 0$. -/
theorem smokStep_dict_length_le_of_pruningCoverRadius
    {L : DecisionVec T r → FullData X W → ℝ} {C : ℝ} (hL : Assumption2 L C) (hC : 0 < C)
    (lam : ℝ) {P₂ η ε : ℝ} (hP₂ : 0 ≤ P₂) (hη : 0 ≤ η) (hε : ε = P₂ * η ^ 2)
    {it : SMOKIterate X W H r} (hit : it.MemSpan H) (z : FullData X W)
    (hcov : ∃ d ∈ it.dict,
      dist (kernelFeatureMap H z) (kernelFeatureMap H d) ≤ pruningCoverRadius P₂ η C) :
    (smokStep H L lam η ε it z).dict.length ≤ it.dict.length := by
  rw [coe_pruningCoverRadius_of_nonneg hP₂ hη hC.le] at hcov
  exact smokStep_dict_length_le_of_dist_le H hL hC lam hη hε hit z hcov

/-- **Pairwise-separated dictionary bound via packing number (`Section 6`, line 438)**: any
dictionary `D : List (FullData X W)` whose kernel feature images are pairwise separated by more
than `r₀` has cardinality at most `Metric.packingNumber r₀ (kernelFeatureRange H)`. -/
theorem dict_length_le_packingNumber_of_pairwise_dist_gt (D : List (FullData X W)) (r₀ : ℝ≥0)
    (hsep : D.Pairwise (fun z₁ z₂ ↦
      (r₀ : ℝ) < dist (kernelFeatureMap H z₁) (kernelFeatureMap H z₂))) :
    (D.length : ℕ∞) ≤ Metric.packingNumber r₀ (kernelFeatureRange (X := X) (W := W) H) := by
  let f : Fin D.length → PiLp 2 H := fun j ↦ kernelFeatureMap H (D.get j)
  have hpair : ∀ {i j : Fin D.length}, i ≠ j → (r₀ : ℝ) < dist (f i) (f j) := fun {i j} hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact List.pairwise_iff_get.mp hsep i j hlt
    · rw [dist_comm]; exact List.pairwise_iff_get.mp hsep j i hgt
  have hinj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    have hpos : 0 < dist (f i) (f j) := (NNReal.coe_nonneg r₀).trans_lt (hpair hne)
    rw [hij, dist_self] at hpos; exact lt_irrefl 0 hpos
  have hsub : Set.range f ⊆ kernelFeatureRange (X := X) (W := W) H := by
    rw [kernelFeatureRange_def]; rintro _ ⟨i, rfl⟩; exact ⟨D.get i, rfl⟩
  have hisSep : Metric.IsSeparated r₀ (Set.range f) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    rw [edist_dist, ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top]
    simpa only [ENNReal.coe_toReal] using hpair fun h ↦ hne (congr_arg f h)
  have hencard : (Set.range f).encard = (D.length : ℕ∞) := by
    rw [hinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  rw [← hencard]
  exact hisSep.encard_le_packingNumber hsub

/-- **Pairwise-separated dictionary bound via covering number (`Section 6`, line 438)**: any
dictionary `D : List (FullData X W)` whose kernel feature images are pairwise separated by more
than `r₀` has cardinality at most `Metric.coveringNumber (r₀ / 2) (kernelFeatureRange H)`. -/
theorem dict_length_le_coveringNumber_half_of_pairwise_dist_gt (D : List (FullData X W))
    (r₀ : ℝ≥0)
    (hsep : D.Pairwise (fun z₁ z₂ ↦
      (r₀ : ℝ) < dist (kernelFeatureMap H z₁) (kernelFeatureMap H z₂))) :
    (D.length : ℕ∞) ≤
      Metric.coveringNumber (r₀ / 2) (kernelFeatureRange (X := X) (W := W) H) := by
  have h2 : 2 * (r₀ / 2) = r₀ := mul_div_cancel₀ r₀ two_ne_zero
  calc (D.length : ℕ∞)
      ≤ Metric.packingNumber r₀ (kernelFeatureRange (X := X) (W := W) H) :=
        dict_length_le_packingNumber_of_pairwise_dist_gt H D r₀ hsep
    _ = Metric.packingNumber (2 * (r₀ / 2)) (kernelFeatureRange (X := X) (W := W) H) := by rw [h2]
    _ ≤ Metric.externalCoveringNumber (r₀ / 2) (kernelFeatureRange (X := X) (W := W) H) :=
        Metric.packingNumber_two_mul_le_externalCoveringNumber (r₀ / 2) _
    _ ≤ Metric.coveringNumber (r₀ / 2) (kernelFeatureRange (X := X) (W := W) H) :=
        Metric.externalCoveringNumber_le_coveringNumber (r₀ / 2) _

end KOMPDictionaryPruning

section IterationComplexityAndUnprunedMOK

/-- Per-iteration scalar memory count of SMOK (`Section 6`, line 433): storing both
$\mathbf{K}_t[\mathbf{D}^n_t, \mathbf{D}^n_t] \in \mathbb{R}^{M_n \times M_n}$ and its inverse
across $T$ stages ($2 T M_n^2$) plus $\mathbf{A}^n_t \in \mathbb{R}^{r_t \times M_n}$
($M_n \sum_{t=1}^T r_t$). -/
def smokIterSpace (T : ℕ) (r : Fin T → ℕ) (M_n : ℕ) : ℕ :=
  2 * T * M_n ^ 2 + M_n * ∑ t : Fin T, r t

theorem smokIterSpace_def (T : ℕ) (r : Fin T → ℕ) (M_n : ℕ) :
    smokIterSpace T r M_n = 2 * T * M_n ^ 2 + M_n * ∑ t : Fin T, r t := by rw [smokIterSpace]

/-- `smokIterSpace T r M_n` equals the exact scalar entry count of the $T$ stage Gram matrices
$\mathbf{K}_t \in \mathbb{R}^{M_n \times M_n}$, their inverses $\mathbf{K}_t^{-1}$, and the stage
coefficient matrices $\mathbf{A}_t \in \mathbb{R}^{r_t \times M_n}$ (`Section 6`, line 433). -/
theorem card_smokStateEntries_eq_smokIterSpace (T : ℕ) (r : Fin T → ℕ) (M_n : ℕ) :
    Fintype.card ((Fin T × Bool × Fin M_n × Fin M_n) ⊕ (Σ t : Fin T, Fin (r t) × Fin M_n)) =
      smokIterSpace T r M_n := by
  rw [Fintype.card_sum, Fintype.card_sigma, smokIterSpace_def]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ← Finset.sum_mul]
  ring

/-- Per-iteration from-scratch operation count (`Section 6`, line 435): FSGD gradient evaluation
$M_n \sum_{t=1}^T r_t$, Gram matrix construction $M_n^2 (q_0 + \sum_{t=1}^T q_t)$, and Gram
inversions $T M_n^3$. -/
def smokIterTimeScratch (T : ℕ) (r : Fin T → ℕ) (q₀ : ℕ) (q : Fin T → ℕ) (M_n : ℕ) : ℕ :=
  M_n * (∑ t : Fin T, r t) + M_n ^ 2 * (q₀ + ∑ t : Fin T, q t) + T * M_n ^ 3

theorem smokIterTimeScratch_def (T : ℕ) (r : Fin T → ℕ) (q₀ : ℕ) (q : Fin T → ℕ) (M_n : ℕ) :
    smokIterTimeScratch T r q₀ q M_n =
      M_n * (∑ t : Fin T, r t) + M_n ^ 2 * (q₀ + ∑ t : Fin T, q t) + T * M_n ^ 3 := by
  rw [smokIterTimeScratch]

/-- Per-iteration worst-case operation count of SMOK under recursive Gram/inverse updates with up
to $M_n$ dictionary removals (`Section 6`, line 435):
$M_n \sum_{t=1}^T r_t + T M_n^3 + M_n^2 (q_0 + \sum_{t=1}^T q_t)$. -/
def smokIterTimeWorstCase (T : ℕ) (r : Fin T → ℕ) (q₀ : ℕ) (q : Fin T → ℕ) (M_n : ℕ) : ℕ :=
  M_n * (∑ t : Fin T, r t) + T * M_n ^ 3 + M_n ^ 2 * (q₀ + ∑ t : Fin T, q t)

theorem smokIterTimeWorstCase_def (T : ℕ) (r : Fin T → ℕ) (q₀ : ℕ) (q : Fin T → ℕ) (M_n : ℕ) :
    smokIterTimeWorstCase T r q₀ q M_n =
      M_n * (∑ t : Fin T, r t) + T * M_n ^ 3 + M_n ^ 2 * (q₀ + ∑ t : Fin T, q t) := by
  rw [smokIterTimeWorstCase]

/-- Commutativity equivalence between `smokIterTimeWorstCase` and `smokIterTimeScratch`. -/
theorem smokIterTimeWorstCase_eq_smokIterTimeScratch (T : ℕ) (r : Fin T → ℕ) (q₀ : ℕ)
    (q : Fin T → ℕ) (M_n : ℕ) :
    smokIterTimeWorstCase T r q₀ q M_n = smokIterTimeScratch T r q₀ q M_n := by
  rw [smokIterTimeWorstCase_def, smokIterTimeScratch_def]; ring

/-- **Worst-case recursive removal bound (`Section 6`, line 435)**: FSGD evaluation
$M_n \sum_{t=1}^T r_t$ plus $k \le M_n$ recursive rank-one Gram/inverse updates of cost
$M_n (q_0 + \sum_{t=1}^T q_t) + T M_n^2$ each is at most `smokIterTimeWorstCase T r q₀ q M_n`. -/
theorem smokIterTime_of_removals_le_worstCase (T : ℕ) (r : Fin T → ℕ) (q₀ : ℕ)
    (q : Fin T → ℕ) {k M_n : ℕ} (hk : k ≤ M_n) :
    M_n * (∑ t : Fin T, r t) + k * (M_n * (q₀ + ∑ t : Fin T, q t) + T * M_n ^ 2) ≤
      smokIterTimeWorstCase T r q₀ q M_n := by
  calc M_n * (∑ t : Fin T, r t) + k * (M_n * (q₀ + ∑ t : Fin T, q t) + T * M_n ^ 2)
      ≤ M_n * (∑ t : Fin T, r t) + M_n * (M_n * (q₀ + ∑ t : Fin T, q t) + T * M_n ^ 2) :=
        add_le_add le_rfl (Nat.mul_le_mul_right _ hk)
    _ = smokIterTimeWorstCase T r q₀ q M_n := by rw [smokIterTimeWorstCase_def]; ring

/-- Monotonicity of `smokIterSpace` in the dictionary size $M_n$. -/
theorem smokIterSpace_mono (T : ℕ) (r : Fin T → ℕ) {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    smokIterSpace T r M₁ ≤ smokIterSpace T r M₂ := by
  rw [smokIterSpace_def, smokIterSpace_def]
  exact add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM 2)) (Nat.mul_le_mul_right _ hM)

/-- Monotonicity of `smokIterTimeWorstCase` in the dictionary size $M_n$. -/
theorem smokIterTimeWorstCase_mono (T : ℕ) (r : Fin T → ℕ) (q₀ : ℕ) (q : Fin T → ℕ)
    {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    smokIterTimeWorstCase T r q₀ q M₁ ≤ smokIterTimeWorstCase T r q₀ q M₂ := by
  rw [smokIterTimeWorstCase_def, smokIterTimeWorstCase_def]
  exact add_le_add
    (add_le_add (Nat.mul_le_mul_right _ hM) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM 3)))
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hM 2))

/-- Monotonicity of `smokIterTimeScratch` in the dictionary size $M_n$. -/
theorem smokIterTimeScratch_mono (T : ℕ) (r : Fin T → ℕ) (q₀ : ℕ) (q : Fin T → ℕ)
    {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    smokIterTimeScratch T r q₀ q M₁ ≤ smokIterTimeScratch T r q₀ q M₂ := by
  rw [← smokIterTimeWorstCase_eq_smokIterTimeScratch,
    ← smokIterTimeWorstCase_eq_smokIterTimeScratch]
  exact smokIterTimeWorstCase_mono T r q₀ q hM

/-- Explicit $\mathcal{O}(M^2)$ per-iteration memory bound for $M \ge 1$. -/
theorem smokIterSpace_le_mul_sq (T : ℕ) (r : Fin T → ℕ) {M : ℕ} (hM : 1 ≤ M) :
    smokIterSpace T r M ≤ (2 * T + ∑ t : Fin T, r t) * M ^ 2 := by
  have h1 : M * ∑ t : Fin T, r t ≤ (∑ t : Fin T, r t) * M ^ 2 := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ ((pow_one M).symm.trans_le (Nat.pow_le_pow_right hM (by decide)))
  rw [smokIterSpace_def, add_mul]; omega

/-- Explicit $\mathcal{O}(M^3)$ per-iteration worst-case time bound for $M \ge 1$. -/
theorem smokIterTimeWorstCase_le_mul_cube (T : ℕ) (r : Fin T → ℕ) (q₀ : ℕ) (q : Fin T → ℕ)
    {M : ℕ} (hM : 1 ≤ M) :
    smokIterTimeWorstCase T r q₀ q M ≤
      (T + (q₀ + ∑ t : Fin T, q t) + ∑ t : Fin T, r t) * M ^ 3 := by
  have h1 : M * ∑ t : Fin T, r t ≤ (∑ t : Fin T, r t) * M ^ 3 := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ ((pow_one M).symm.trans_le (Nat.pow_le_pow_right hM (by decide)))
  have h2 : M ^ 2 * (q₀ + ∑ t : Fin T, q t) ≤ (q₀ + ∑ t : Fin T, q t) * M ^ 3 := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM (by decide))
  rw [smokIterTimeWorstCase_def, add_mul, add_mul]; omega

variable {X : Type*} {T : ℕ} {W : Fin T → Type*}
variable (H : Fin T → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
  [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData X W t) ℝ] {r : Fin T → ℕ}

/-- **Unpruned KOMP regime ($\varepsilon < 0$, `Section 6`, line 440)**: when $\varepsilon < 0$,
`kompDict` retains the full input dictionary unchanged (realizing unpruned MOK). -/
theorem kompDict_eq_self_of_neg (u_tilde : ProductRKHS H r) {ε : ℝ} (hε : ε < 0) :
    ∀ D : List (FullData X W), kompDict (r := r) H u_tilde ε D = D
  | [] => kompDict_nil H u_tilde ε
  | d :: ds => by
      rw [kompDict_cons]; dsimp only
      split_ifs with hle
      · exact absurd hle (not_le_of_gt (hε.trans_le (norm_nonneg _)))
      · rfl

/-- Under $\varepsilon < 0$, `smokStep` appends the new sample without pruning. -/
theorem smokStep_dict_eq_append_of_neg (L : DecisionVec T r → FullData X W → ℝ) (lam η : ℝ)
    {ε : ℝ} (hε : ε < 0) (it : SMOKIterate X W H r) (z : FullData X W) :
    (smokStep H L lam η ε it z).dict = it.dict ++ [z] := by
  rw [smokStep_dict_eq_kompDict, kompDict_eq_self_of_neg H _ hε]

/-- Exact linear dictionary growth $M_k = |\mathbf{D}^0| + k$ across all steps $k$ in the unpruned
MOK regime ($\varepsilon_n < 0$). -/
theorem smokDictSize_eq_of_neg {N : ℕ} (L : DecisionVec T r → FullData X W → ℝ) (lam : ℝ)
    (η : Fin N → ℝ) {ε : Fin N → ℝ} (hε : ∀ n : Fin N, ε n < 0)
    (it₀ : SMOKIterate X W H r) (S : Fin N → FullData X W) (k : Fin (N + 1)) :
    smokDictSize H L lam η ε it₀ S k = it₀.dict.length + k.1 := by
  rcases k with ⟨m, hm⟩
  induction m with
  | zero =>
      change smokDictSize H L lam η ε it₀ S 0 = it₀.dict.length + 0
      rw [smokDictSize_def, smokIterateSeq_zero, Nat.add_zero]
  | succ m ih =>
      have hm' : m < N := Nat.lt_of_succ_lt_succ hm
      let n : Fin N := ⟨m, hm'⟩
      change smokDictSize H L lam η ε it₀ S n.succ = it₀.dict.length + (m + 1)
      have hprev : smokDictSize H L lam η ε it₀ S n.castSucc = it₀.dict.length + m :=
        ih (Nat.lt_succ_of_lt hm')
      rw [smokDictSize_def, smokIterateSeq_succ, smokStep_dict_eq_append_of_neg H L lam (η n)
        (hε n), List.length_append, List.length_singleton, ← smokDictSize_def, hprev,
        Nat.add_assoc]

/-- Starting from `smokZeroInit H`, unpruned MOK ($\varepsilon_n < 0$) has exact dictionary size
$M_k = k$ at every step $k \in \mathrm{Fin}\;(N + 1)$. -/
theorem smokDictSize_smokZeroInit_eq_of_neg {N : ℕ} (L : DecisionVec T r → FullData X W → ℝ)
    (lam : ℝ) (η : Fin N → ℝ) {ε : Fin N → ℝ} (hε : ∀ n : Fin N, ε n < 0)
    (S : Fin N → FullData X W) (k : Fin (N + 1)) :
    smokDictSize H L lam η ε (smokZeroInit H) S k = k.1 := by
  rw [smokDictSize_eq_of_neg H L lam η hε, smokZeroInit_dict, List.length_nil, Nat.zero_add]

/-- **Unpruned MOK $\Omega(N^2)$ final-step Gram-matrix size (`Section 6`, line 440)**: at step
$N$, storing a single stage kernel matrix requires $M_N^2 = N^2$ entries, so
`smokIterSpace` is at least $2 T N^2$. -/
theorem smokIterSpace_last_ge_of_neg {N : ℕ} (L : DecisionVec T r → FullData X W → ℝ) (lam : ℝ)
    (η : Fin N → ℝ) {ε : Fin N → ℝ} (hε : ∀ n : Fin N, ε n < 0)
    (S : Fin N → FullData X W) :
    (smokDictSize H L lam η ε (smokZeroInit H) S (Fin.last N)) ^ 2 = N ^ 2 ∧
      2 * T * N ^ 2 ≤
        smokIterSpace T r (smokDictSize H L lam η ε (smokZeroInit H) S (Fin.last N)) := by
  have hlast : smokDictSize H L lam η ε (smokZeroInit H) S (Fin.last N) = N := by
    rw [smokDictSize_smokZeroInit_eq_of_neg H L lam η hε, Fin.val_last]
  refine ⟨by rw [hlast], ?_⟩
  rw [hlast, smokIterSpace_def]; exact Nat.le_add_right _ _

private lemma two_mul_sum_succ_eq : ∀ N : ℕ, (2 * ∑ n : Fin N, (n.1 + 1)) = N * (N + 1)
  | 0 => rfl
  | N + 1 => by
      rw [Fin.sum_univ_castSucc, Nat.mul_add]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [two_mul_sum_succ_eq N]; ring

private lemma six_mul_sum_succ_sq_eq :
    ∀ N : ℕ, (6 * ∑ n : Fin N, (n.1 + 1) ^ 2) = N * (N + 1) * (2 * N + 1)
  | 0 => rfl
  | N + 1 => by
      rw [Fin.sum_univ_castSucc, Nat.mul_add]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [six_mul_sum_succ_sq_eq N]; ring

/-- **Unpruned MOK $\Omega(N^2)$ cumulative linear-work lower bound (`Section 6`, line 440)**:
across $N$ unpruned iterations, $2 \sum_{n=1}^N M_n = N(N + 1) \ge N^2$. -/
theorem sq_le_two_mul_sum_smokDictSize_of_neg {N : ℕ} (L : DecisionVec T r → FullData X W → ℝ)
    (lam : ℝ) (η : Fin N → ℝ) {ε : Fin N → ℝ} (hε : ∀ n : Fin N, ε n < 0)
    (S : Fin N → FullData X W) :
    2 * (∑ n : Fin N, smokDictSize H L lam η ε (smokZeroInit H) S n.succ) = N * (N + 1) ∧
      N ^ 2 ≤ 2 * ∑ n : Fin N, smokDictSize H L lam η ε (smokZeroInit H) S n.succ := by
  have hsum : (∑ n : Fin N, smokDictSize H L lam η ε (smokZeroInit H) S n.succ) =
      ∑ n : Fin N, (n.1 + 1) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [smokDictSize_smokZeroInit_eq_of_neg H L lam η hε, Fin.val_succ]
  have heq : 2 * (∑ n : Fin N, smokDictSize H L lam η ε (smokZeroInit H) S n.succ) =
      N * (N + 1) := by rw [hsum, two_mul_sum_succ_eq]
  refine ⟨heq, ?_⟩
  rw [heq]; nlinarith

/-- **Unpruned MOK cumulative quadratic-work identity and $\Omega(N^3)$ lower bound (`Section 6`,
line 440)**: across $N$ unpruned iterations, $6 \sum_{n=1}^N M_n^2 = N(N + 1)(2N + 1) \ge 2 N^3$.
-/
theorem two_mul_cube_le_six_mul_sum_smokDictSize_sq_of_neg {N : ℕ}
    (L : DecisionVec T r → FullData X W → ℝ) (lam : ℝ) (η : Fin N → ℝ)
    {ε : Fin N → ℝ} (hε : ∀ n : Fin N, ε n < 0) (S : Fin N → FullData X W) :
    6 * (∑ n : Fin N, (smokDictSize H L lam η ε (smokZeroInit H) S n.succ) ^ 2) =
        N * (N + 1) * (2 * N + 1) ∧
      2 * N ^ 3 ≤
        6 * ∑ n : Fin N, (smokDictSize H L lam η ε (smokZeroInit H) S n.succ) ^ 2 := by
  have hsum : (∑ n : Fin N, (smokDictSize H L lam η ε (smokZeroInit H) S n.succ) ^ 2) =
      ∑ n : Fin N, (n.1 + 1) ^ 2 := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [smokDictSize_smokZeroInit_eq_of_neg H L lam η hε, Fin.val_succ]
  have heq : 6 * (∑ n : Fin N, (smokDictSize H L lam η ε (smokZeroInit H) S n.succ) ^ 2) =
      N * (N + 1) * (2 * N + 1) := by rw [hsum, six_mul_sum_succ_sq_eq]
  refine ⟨heq, ?_⟩
  rw [heq]; nlinarith

end IterationComplexityAndUnprunedMOK

end Papers.arxiv_2303_06515
