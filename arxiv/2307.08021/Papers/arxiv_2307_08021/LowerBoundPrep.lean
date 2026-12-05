module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangzhou Cai, "Local weighted topological
   pressure", arXiv:2307.08021, https://arxiv.org/abs/2307.08021, DOI:
   https://doi.org/10.1063/5.0195440. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.CoverFactorInvariance
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ErgodicDisintegration
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.WeightedEquipartition
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2307_08021.BasicProperties

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Probability.Ergodic.ErgodicDecomposition
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Partition Approximation, Weighted Equipartition, and Ergodic Reduction for Lower Bounds

Preparatory constructions and propositions for Section 3 (Lower Bound) of Fangzhou Cai,
*Local weighted topological pressure*, `arXiv:2307.08021` (J. Math. Phys. 2024), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2307_08021.indexedMeasurePartition`,
  `Papers.arxiv_2307_08021.towerPullbackPartition`,
  `Papers.arxiv_2307_08021.tailPartitionJoin`: finite measurable partition constructors along a
  factor tower.
- `Papers.arxiv_2307_08021.ae_tendsto_infoFun_weightedDynJoin`,
  `Papers.arxiv_2307_08021.ergodic_ae_tendsto_infoFun_weightedDynJoin`: weighted
  Shannon–McMillan–Breiman theorem (Proposition 3.1).
- `Papers.arxiv_2307_08021.exists_openCover_approx_partition`: open-cover approximation of a
  finite measurable partition on a compact metric space (Lemma 3.2).
- `Papers.arxiv_2307_08021.inducedCoverPartition`, `Papers.arxiv_2307_08021.padPartition`,
  `Papers.arxiv_2307_08021.tailCell`, `Papers.arxiv_2307_08021.sum_symmDiff_tailCell_le`,
  `Papers.arxiv_2307_08021.exists_ergodicComponent_good`: partition-cover symmetric-difference
  estimates and ergodic-component selection supporting Theorem 3.3 and Remark 3.4.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.08021`):
- Lines 321–327 (Proposition 3.1, citing Feng–Huang Proposition A.2):
  `ae_tendsto_infoFun_weightedDynJoin`, `ergodic_ae_tendsto_infoFun_weightedDynJoin`.
- Lines 328–340 (Lemma 3.2):
  `exists_openCover_approx_partition`.
- Lines 353–381 (Step 1 of Theorem 3.3):
  `inducedCoverPartition`, `padPartition`, `tailCell`, `sum_symmDiff_tailCell_le`,
  `exists_ergodicComponent_good`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_08021

open Dynamics Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal symmDiff Topology

/-! ### Partition Definitions and Proposition 3.1 (Weighted Shannon–McMillan–Breiman) -/

/-- Finite partition of `Set.univ` built from an indexed pairwise-disjoint covering family. -/
noncomputable def indexedMeasurePartition {X : Type*} {d : ℕ} (α : Fin d → Set X)
    (hα_disj : Pairwise (Disjoint on α)) (hα_cov : (⋃ r, α r) = Set.univ) :
    Finpartition (Set.univ : Set X) :=
  indexedFinpartition α hα_disj hα_cov

lemma indexedMeasurePartition_def {X : Type*} {d : ℕ} (α : Fin d → Set X)
    (hα_disj : Pairwise (Disjoint on α)) (hα_cov : (⋃ r, α r) = Set.univ) :
    indexedMeasurePartition α hα_disj hα_cov = indexedFinpartition α hα_disj hα_cov := by rfl

/-- Pullback of the `i`-th indexed partition `α i` along `τ i : X 0 → X i`. -/
noncomputable def towerPullbackPartition {m : ℕ} {X : Fin (m + 1) → Type*}
    (τ : ∀ i, X 0 → X i) {d : Fin (m + 1) → ℕ}
    (α : ∀ i, Fin (d i) → Set (X i))
    (hα_disj : ∀ i, Pairwise (Disjoint on α i))
    (hα_cov : ∀ i, (⋃ r, α i r) = Set.univ)
    (i : Fin (m + 1)) : Finpartition (Set.univ : Set (X 0)) :=
  (indexedMeasurePartition (α i) (hα_disj i) (hα_cov i)).preimage (τ i)

lemma towerPullbackPartition_def {m : ℕ} {X : Fin (m + 1) → Type*}
    (τ : ∀ i, X 0 → X i) {d : Fin (m + 1) → ℕ}
    (α : ∀ i, Fin (d i) → Set (X i))
    (hα_disj : ∀ i, Pairwise (Disjoint on α i))
    (hα_cov : ∀ i, (⋃ r, α i r) = Set.univ)
    (i : Fin (m + 1)) :
    towerPullbackPartition τ α hα_disj hα_cov i =
      (indexedMeasurePartition (α i) (hα_disj i) (hα_cov i)).preimage (τ i) := by rfl

/-- Tail partition join $\bigvee_{j \ge i} \tau_j^{-1} \alpha_j$ on `X 0`. -/
noncomputable def tailPartitionJoin {m : ℕ} {X : Fin (m + 1) → Type*}
    (τ : ∀ i, X 0 → X i) {d : Fin (m + 1) → ℕ}
    (α : ∀ i, Fin (d i) → Set (X i))
    (hα_disj : ∀ i, Pairwise (Disjoint on α i))
    (hα_cov : ∀ i, (⋃ r, α i r) = Set.univ)
    (i : Fin (m + 1)) : Finpartition (Set.univ : Set (X 0)) :=
  Finpartition.tailJoin (towerPullbackPartition τ α hα_disj hα_cov) i

lemma tailPartitionJoin_def {m : ℕ} {X : Fin (m + 1) → Type*}
    (τ : ∀ i, X 0 → X i) {d : Fin (m + 1) → ℕ}
    (α : ∀ i, Fin (d i) → Set (X i))
    (hα_disj : ∀ i, Pairwise (Disjoint on α i))
    (hα_cov : ∀ i, (⋃ r, α i r) = Set.univ)
    (i : Fin (m + 1)) :
    tailPartitionJoin τ α hα_disj hα_cov i =
      Finpartition.tailJoin (towerPullbackPartition τ α hα_disj hα_cov) i := by rfl

/-- **Proposition 3.1 (Feng–Huang weighted Shannon–McMillan–Breiman theorem, general case)**:
for a probability-preserving system `(X, T, μ)`, valid weights `a : Fin (m + 1) → ℝ`, and finite
measurable partitions `P_0, …, P_m`, $\frac{1}{N} I_\mu(\bigvee_{i=0}^m (P_i)_0^{\lceil (a_0 +
\dots + a_i) N \rceil_+ - 1})(x)$ converges $\mu$-almost everywhere to
$\sum_{i=0}^m a_i \mathbb{E}_\mu(F_i \mid \mathcal{I}_\mu)(x)$. -/
theorem ae_tendsto_infoFun_weightedDynJoin {X : Type*} [MeasurableSpace X]
    {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    {m : ℕ} {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a)
    {P : Fin (m + 1) → Finpartition (Set.univ : Set X)}
    (hP : ∀ i, ∀ A ∈ (P i).parts, MeasurableSet A) :
    ∀ᵐ x ∂μ, Tendsto (fun N : ℕ ↦
      (1 / (N : ℝ)) * infoFun μ (Finpartition.weightedDynJoin T a P N) x) atTop
      (𝓝 (∑ i : Fin (m + 1), a i *
        μ[weightedTailCondInfo T μ P i | MeasurableSpace.invariants T] x)) :=
  hT.ae_tendsto_infoFun_weightedDynJoin_div (isValidWeights_iff.mp ha).2 hP

/-- **Proposition 3.1 (Feng–Huang weighted Shannon–McMillan–Breiman theorem, ergodic case)**:
when `(X, T, μ)` is ergodic, $\frac{1}{N} I_\mu(\bigvee_{i=0}^m (P_i)_0^{\lceil (a_0 + \dots +
a_i) N \rceil_+ - 1})(x)$ converges $\mu$-almost everywhere to
$\sum_{i=0}^m a_i h_\mu(T, \bigvee_{j=i}^m P_j)$. -/
theorem ergodic_ae_tendsto_infoFun_weightedDynJoin {X : Type*} [MeasurableSpace X]
    {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ] (hErg : Ergodic T μ)
    {m : ℕ} {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a)
    {P : Fin (m + 1) → Finpartition (Set.univ : Set X)}
    (hP : ∀ i, ∀ A ∈ (P i).parts, MeasurableSet A) :
    ∀ᵐ x ∂μ, Tendsto (fun N : ℕ ↦
      (1 / (N : ℝ)) * infoFun μ (Finpartition.weightedDynJoin T a P N) x) atTop
      (𝓝 (∑ i : Fin (m + 1), a i *
        dynamicalPartitionEntropy T μ (Finpartition.tailJoin P i))) :=
  hErg.ae_tendsto_infoFun_weightedDynJoin_div (isValidWeights_iff.mp ha).2 hP

/-! ### Lemma 3.2: Open-Cover Approximation of Finite Measurable Partitions -/

private lemma exists_pairwise_disjoint_open_superset_of_isCompact {X : Type*}
    [TopologicalSpace X] [NormalSpace X] [T2Space X] :
    ∀ {d : ℕ} {K : Fin d → Set X},
      (∀ i, IsCompact (K i)) → Pairwise (Disjoint on K) →
      ∃ U : Fin d → Set X, (∀ i, IsOpen (U i)) ∧ (∀ i, K i ⊆ U i) ∧ Pairwise (Disjoint on U)
  | 0, _, _, _ =>
    ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | d + 1, K, hK_comp, hK_disj => by
    let K_rest : Set X := ⋃ i : Fin d, K i.succ
    have hK_rest_comp : IsCompact K_rest := isCompact_iUnion fun i ↦ hK_comp i.succ
    have hdisj0 : Disjoint (K 0) K_rest :=
      Set.disjoint_iUnion_right.mpr fun i ↦ hK_disj (Fin.succ_ne_zero i).symm
    obtain ⟨V₀, W, hV₀_open, hW_open, hK₀_sub, hKrest_sub, hVW_disj⟩ :=
      normal_separation (hK_comp 0).isClosed hK_rest_comp.isClosed hdisj0
    obtain ⟨V', hV'_open, hV'_sub, hV'_disj⟩ :=
      exists_pairwise_disjoint_open_superset_of_isCompact
        (fun i : Fin d ↦ hK_comp i.succ)
        (fun i j hij ↦ hK_disj (Fin.succ_injective _ |>.ne hij))
    refine ⟨Fin.cases V₀ (fun i ↦ V' i ∩ W), ?_, ?_, ?_⟩
    · intro r
      refine Fin.cases hV₀_open (fun i ↦ (hV'_open i).inter hW_open) r
    · intro r
      refine Fin.cases hK₀_sub (fun i ↦ Set.subset_inter (hV'_sub i)
        ((Set.subset_iUnion (fun j : Fin d ↦ K j.succ) i).trans hKrest_sub)) r
    · intro r₁
      refine Fin.cases ?_ (fun i₁ ↦ ?_) r₁
      · intro r₂
        refine Fin.cases (fun h ↦ absurd rfl h) (fun i₂ _ ↦ ?_) r₂
        exact hVW_disj.mono_right Set.inter_subset_right
      · intro r₂
        refine Fin.cases (fun _ ↦ ?_) (fun i₂ hne' ↦ ?_) r₂
        · exact hVW_disj.symm.mono_left Set.inter_subset_right
        · have hij : i₁ ≠ i₂ := fun h ↦ hne' (congrArg Fin.succ h)
          exact (hV'_disj hij).mono Set.inter_subset_left Set.inter_subset_left

/-- **Lemma 3.2**: given a compact metric space `X`, a Borel probability measure `μ`, a finite
measurable partition `A : Fin d → Set X` of `Set.univ`, and `δ > 0`, there exists an indexed open
cover `U : Fin (d + 1) → Set X` such that `μ (U 0) < ENNReal.ofReal δ`,
`μ (A i ∆ U i.succ) < ENNReal.ofReal δ` for all `i : Fin d`, and the sets `U i.succ` are pairwise
disjoint. -/
theorem exists_openCover_approx_partition {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {d : ℕ} {A : Fin d → Set X} (hA_meas : ∀ i, MeasurableSet (A i))
    (hA_disj : Pairwise (Disjoint on A)) (hA_cov : (⋃ i, A i) = Set.univ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Fin (d + 1) → Set X,
      (∀ r, IsOpen (U r)) ∧
      (⋃ r, U r) = Set.univ ∧
      μ (U 0) < ENNReal.ofReal δ ∧
      (∀ i : Fin d, μ (A i ∆ U i.succ) < ENNReal.ofReal δ) ∧
      Pairwise (Disjoint on fun i : Fin d ↦ U i.succ) := by
  let η : ℝ≥0∞ := ENNReal.ofReal (δ / ((d : ℝ) + 1))
  have hη_pos : 0 < η := ENNReal.ofReal_pos.mpr (div_pos hδ (by positivity))
  have hK_ex : ∀ i : Fin d, ∃ K ⊆ A i, IsCompact K ∧ μ (A i \ K) < η := fun i ↦ by
    obtain ⟨K, hK_sub, hK_comp, hK_lt⟩ :=
      (hA_meas i).exists_isCompact_lt_add (measure_ne_top μ (A i)) hη_pos.ne'
    refine ⟨K, hK_sub, hK_comp, ?_⟩
    rw [measure_sdiff hK_sub hK_comp.nullMeasurableSet (measure_ne_top μ K)]
    exact ENNReal.sub_lt_of_lt_add (measure_mono hK_sub) (by simpa [add_comm] using hK_lt)
  choose K hK_sub hK_comp hK_diff using hK_ex
  have hK_disj : Pairwise (Disjoint on K) :=
    fun i j hij ↦ (hA_disj hij).mono (hK_sub i) (hK_sub j)
  obtain ⟨V, hV_open, hK_sub_V, hV_disj⟩ :=
    exists_pairwise_disjoint_open_superset_of_isCompact hK_comp hK_disj
  let U₀ : Set X := (⋃ i : Fin d, K i)ᶜ
  have hU₀_open : IsOpen U₀ :=
    (isClosed_iUnion_of_finite fun i ↦ (hK_comp i).isClosed).isOpen_compl
  let U : Fin (d + 1) → Set X := Fin.cases U₀ V
  have hU_open : ∀ r, IsOpen (U r) := fun r ↦ Fin.cases hU₀_open hV_open r
  have hU_cov : (⋃ r, U r) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    by_cases hx : x ∈ ⋃ i : Fin d, K i
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨i.succ, hK_sub_V i hi⟩
    · exact Set.mem_iUnion.mpr ⟨0, hx⟩
  have hbad_lt : μ (⋃ j : Fin d, A j \ K j) < ENNReal.ofReal δ := by
    refine (measure_iUnion_fintype_le μ _).trans_lt ?_
    cases d with
    | zero => simp [ENNReal.ofReal_pos.mpr hδ]
    | succ d' =>
      have hfin : ∀ j : Fin (d' + 1), μ (A j \ K j) ≠ ⊤ :=
        fun j ↦ ((hK_diff j).trans ENNReal.ofReal_lt_top).ne
      have hnn : (∑ j : Fin (d' + 1), (μ (A j \ K j)).toNNReal) <
          ∑ _ : Fin (d' + 1), η.toNNReal :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦
          (ENNReal.toNNReal_lt_toNNReal (hfin j) ENNReal.ofReal_ne_top).mpr (hK_diff j)
      have hcast := ENNReal.coe_strictMono hnn
      push_cast [ENNReal.coe_toNNReal (hfin _), ENNReal.coe_toNNReal ENNReal.ofReal_ne_top] at hcast
      refine hcast.trans_le ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, η]
      rw [← ENNReal.ofReal_natCast, ENNReal.coe_toNNReal ENNReal.ofReal_ne_top,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [show (((d' + 1 : ℕ) : ℝ)) ≤ ((d' + 1 : ℕ) : ℝ) + 1 by linarith]
  have hU₀_sub : U 0 ⊆ ⋃ j : Fin d, A j \ K j := fun x hx ↦ by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hA_cov.symm ▸ Set.mem_univ x)
    exact Set.mem_iUnion.mpr ⟨j, hj, fun hxK ↦ hx (Set.mem_iUnion.mpr ⟨j, hxK⟩)⟩
  have hsymm_sub : ∀ i : Fin d, A i ∆ U i.succ ⊆ ⋃ j : Fin d, A j \ K j := fun i x hx ↦ by
    rcases hx with ⟨hxA, hxnotU⟩ | ⟨hxU, hxnotA⟩
    · exact Set.mem_iUnion.mpr ⟨i, hxA, fun hxK ↦ hxnotU (hK_sub_V i hxK)⟩
    · obtain ⟨j, hjA⟩ := Set.mem_iUnion.mp (hA_cov.symm ▸ Set.mem_univ x)
      have hji : j ≠ i := fun h ↦ hxnotA (h ▸ hjA)
      exact Set.mem_iUnion.mpr ⟨j, hjA, fun hxKj ↦
        Set.disjoint_left.mp (hV_disj hji) (hK_sub_V j hxKj) hxU⟩
  exact ⟨U, hU_open, hU_cov, (measure_mono hU₀_sub).trans_lt hbad_lt,
    fun i ↦ (measure_mono (hsymm_sub i)).trans_lt hbad_lt, hV_disj⟩

/-! ### Partition Approximation Helpers for Theorem 3.3 and Remark 3.4 -/

/-- Disjoint indexed partition induced by an `(d + 1)`-element open cover whose tail `U 1, …, U d`
is pairwise disjoint. -/
def inducedCoverPartition {X : Type*} {d : ℕ} (U : Fin (d + 1) → Set X) :
    Fin (d + 1) → Set X :=
  Fin.cases (⋃ r : Fin d, U r.succ)ᶜ (fun r ↦ U r.succ)

lemma inducedCoverPartition_def {X : Type*} {d : ℕ} (U : Fin (d + 1) → Set X) :
    inducedCoverPartition U = Fin.cases (⋃ r : Fin d, U r.succ)ᶜ (fun r ↦ U r.succ) := by rfl

@[simp]
lemma inducedCoverPartition_zero {X : Type*} {d : ℕ} (U : Fin (d + 1) → Set X) :
    inducedCoverPartition U 0 = (⋃ r : Fin d, U r.succ)ᶜ := by rfl

@[simp]
lemma inducedCoverPartition_succ {X : Type*} {d : ℕ} (U : Fin (d + 1) → Set X) (r : Fin d) :
    inducedCoverPartition U r.succ = U r.succ := by rfl

lemma inducedCoverPartition_measurableSet {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {d : ℕ} {U : Fin (d + 1) → Set X}
    (hU_open : ∀ r, IsOpen (U r)) (r : Fin (d + 1)) :
    MeasurableSet (inducedCoverPartition U r) :=
  Fin.cases (MeasurableSet.iUnion fun i : Fin d ↦ (hU_open i.succ).measurableSet).compl
    (fun i ↦ (hU_open i.succ).measurableSet) r

lemma inducedCoverPartition_pairwiseDisjoint {X : Type*} {d : ℕ}
    {U : Fin (d + 1) → Set X} (hU_disj : Pairwise (Disjoint on fun r : Fin d ↦ U r.succ)) :
    Pairwise (Disjoint on inducedCoverPartition U) := by
  intro r₁
  refine Fin.cases ?_ (fun i₁ ↦ ?_) r₁
  · exact Fin.cases (fun h ↦ absurd rfl h) fun i₂ _ ↦
      Set.disjoint_left.mpr fun _ hx₀ hx₂ ↦ hx₀ (Set.mem_iUnion.mpr ⟨i₂, hx₂⟩)
  · exact Fin.cases (fun _ ↦ Set.disjoint_left.mpr fun _ hx₁ hx₀ ↦
      hx₀ (Set.mem_iUnion.mpr ⟨i₁, hx₁⟩)) fun i₂ hne ↦
      hU_disj fun h ↦ hne (congrArg Fin.succ h)

lemma inducedCoverPartition_iUnion {X : Type*} {d : ℕ} (U : Fin (d + 1) → Set X) :
    (⋃ r, inducedCoverPartition U r) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
  by_cases hx : x ∈ ⋃ i : Fin d, U i.succ
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨i.succ, hi⟩
  · exact Set.mem_iUnion.mpr ⟨0, hx⟩

lemma inducedCoverPartition_subset {X : Type*} {d : ℕ} {U : Fin (d + 1) → Set X}
    (hU_cov : (⋃ r, U r) = Set.univ) (r : Fin (d + 1)) :
    inducedCoverPartition U r ⊆ U r := by
  refine Fin.cases (fun x hx ↦ ?_) (fun _ ↦ Subset.rfl) r
  obtain ⟨s, hs⟩ := Set.mem_iUnion.mp (hU_cov.symm ▸ Set.mem_univ x)
  exact Fin.cases (fun hs₀ ↦ hs₀) (fun i hsi ↦ False.elim (hx (Set.mem_iUnion.mpr ⟨i, hsi⟩))) s hs

/-- Pad a `d`-element indexed partition `A` with `∅` at index `0` to match `Fin (d + 1)`. -/
def padPartition {X : Type*} {d : ℕ} (A : Fin d → Set X) : Fin (d + 1) → Set X :=
  Fin.cases ∅ A

lemma padPartition_def {X : Type*} {d : ℕ} (A : Fin d → Set X) :
    padPartition A = Fin.cases ∅ A := by rfl

@[simp]
lemma padPartition_zero {X : Type*} {d : ℕ} (A : Fin d → Set X) :
    padPartition A 0 = ∅ := by rfl

@[simp]
lemma padPartition_succ {X : Type*} {d : ℕ} (A : Fin d → Set X) (i : Fin d) :
    padPartition A i.succ = A i := by rfl

lemma padPartition_measurableSet {X : Type*} [MeasurableSpace X] {d : ℕ}
    {A : Fin d → Set X} (hA_meas : ∀ i, MeasurableSet (A i)) (r : Fin (d + 1)) :
    MeasurableSet (padPartition A r) :=
  Fin.cases MeasurableSet.empty hA_meas r

lemma padPartition_pairwiseDisjoint {X : Type*} {d : ℕ} {A : Fin d → Set X}
    (hA_disj : Pairwise (Disjoint on A)) :
    Pairwise (Disjoint on padPartition A) := by
  intro r₁
  refine Fin.cases ?_ (fun i₁ ↦ ?_) r₁
  · exact Fin.cases (fun h ↦ absurd rfl h) fun _ _ ↦ disjoint_bot_left
  · exact Fin.cases (fun _ ↦ disjoint_bot_right) fun i₂ hne ↦
      hA_disj fun h ↦ hne (congrArg Fin.succ h)

lemma padPartition_iUnion {X : Type*} {d : ℕ} {A : Fin d → Set X}
    (hA_cov : (⋃ i, A i) = Set.univ) :
    (⋃ r, padPartition A r) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hA_cov.symm ▸ Set.mem_univ x)
  exact Set.mem_iUnion.mpr ⟨i.succ, hi⟩

lemma indexedFinpartition_padPartition {X : Type*} {d : ℕ} {A : Fin d → Set X}
    (hA_disj : Pairwise (Disjoint on A)) (hA_cov : (⋃ i, A i) = Set.univ) :
    indexedFinpartition (padPartition A) (padPartition_pairwiseDisjoint hA_disj)
      (padPartition_iUnion hA_cov) =
    indexedFinpartition A hA_disj hA_cov := by
  ext E
  simp only [mem_parts_indexedFinpartition_iff]
  refine ⟨fun ⟨hE, r, hr⟩ ↦ ⟨hE, ?_⟩, fun ⟨hE, i, hi⟩ ↦ ⟨hE, i.succ, hi⟩⟩
  refine Fin.cases (fun hr₀ ↦ False.elim (hE hr₀.symm)) (fun i hri ↦ ⟨i, hri⟩) r hr

lemma sum_symmDiff_padPartition_inducedCoverPartition_lt {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] {d : ℕ} {A : Fin d → Set X}
    {U : Fin (d + 1) → Set X} (hU_cov : (⋃ r, U r) = Set.univ)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hU₀ : ν (U 0) < ENNReal.ofReal (δ ^ 2))
    (hAU : ∀ i : Fin d, ν (A i ∆ U i.succ) < ENNReal.ofReal (δ ^ 2)) :
    ∑ r : Fin (d + 1), ν.real (padPartition A r ∆ inducedCoverPartition U r) <
      ((d + 1 : ℕ) : ℝ) * δ := by
  have hδ2_le : δ ^ 2 ≤ δ := by nlinarith
  have hlt_real : ∀ {S : Set X}, ν S < ENNReal.ofReal (δ ^ 2) → ν.real S < δ := fun hS ↦
    (ENNReal.toReal_lt_of_lt_ofReal hS).trans_le hδ2_le
  have h0 : ν.real (padPartition A 0 ∆ inducedCoverPartition U 0) < δ := by
    have heq : padPartition A 0 ∆ inducedCoverPartition U 0 = inducedCoverPartition U 0 := by
      simp [padPartition]
    rw [heq]
    exact (measureReal_mono (inducedCoverPartition_subset hU_cov 0)).trans_lt (hlt_real hU₀)
  rw [Fin.sum_univ_succ]
  have hsum_succ : ∑ i : Fin d, ν.real (padPartition A i.succ ∆ inducedCoverPartition U i.succ) ≤
      (d : ℝ) * δ := by
    calc ∑ i : Fin d, ν.real (padPartition A i.succ ∆ inducedCoverPartition U i.succ)
        = ∑ i : Fin d, ν.real (A i ∆ U i.succ) := rfl
      _ ≤ ∑ _ : Fin d, δ := Finset.sum_le_sum fun i _ ↦ (hlt_real (hAU i)).le
      _ = (d : ℝ) * δ := by simp
  push_cast
  linarith

/-- Cylinder atom $\bigcap_{j \ge i} \tau_j^{-1}(P_j(w_j))$ of the `i`-th tail partition join. -/
def tailCell {m : ℕ} {X : Fin (m + 1) → Type*} (τ : ∀ i, X 0 → X i)
    {k : Fin (m + 1) → ℕ} (P : ∀ i, Fin (k i) → Set (X i)) (i : Fin (m + 1))
    (w : (j : {j : Fin (m + 1) // i ≤ j}) → Fin (k j.1)) : Set (X 0) :=
  ⋂ j : {j : Fin (m + 1) // i ≤ j}, τ j.1 ⁻¹' P j.1 (w j)

lemma tailCell_def {m : ℕ} {X : Fin (m + 1) → Type*} (τ : ∀ i, X 0 → X i)
    {k : Fin (m + 1) → ℕ} (P : ∀ i, Fin (k i) → Set (X i)) (i : Fin (m + 1))
    (w : (j : {j : Fin (m + 1) // i ≤ j}) → Fin (k j.1)) :
    tailCell τ P i w = ⋂ j : {j : Fin (m + 1) // i ≤ j}, τ j.1 ⁻¹' P j.1 (w j) := by rfl

lemma tailCell_measurableSet {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, MeasurableSpace (X i)] {τ : ∀ i, X 0 → X i} (hτ : ∀ i, Measurable (τ i))
    {k : Fin (m + 1) → ℕ} {P : ∀ i, Fin (k i) → Set (X i)}
    (hP_meas : ∀ i r, MeasurableSet (P i r)) (i : Fin (m + 1))
    (w : (j : {j : Fin (m + 1) // i ≤ j}) → Fin (k j.1)) :
    MeasurableSet (tailCell τ P i w) :=
  MeasurableSet.iInter fun j ↦ (hτ j.1) (hP_meas j.1 (w j))

lemma tailCell_pairwiseDisjoint {m : ℕ} {X : Fin (m + 1) → Type*}
    (τ : ∀ i, X 0 → X i) {k : Fin (m + 1) → ℕ} {P : ∀ i, Fin (k i) → Set (X i)}
    (hP_disj : ∀ i, Pairwise (Disjoint on P i)) (i : Fin (m + 1)) :
    Pairwise (Disjoint on tailCell τ P i) := by
  intro w₁ w₂ hne
  have hex : ∃ j : {j : Fin (m + 1) // i ≤ j}, w₁ j ≠ w₂ j := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨j, hj⟩ := hex
  exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
    Set.disjoint_left.mp (hP_disj j.1 hj)
      (Set.mem_iInter.mp hx₁ j) (Set.mem_iInter.mp hx₂ j)

lemma tailCell_iUnion {m : ℕ} {X : Fin (m + 1) → Type*}
    (τ : ∀ i, X 0 → X i) {k : Fin (m + 1) → ℕ} {P : ∀ i, Fin (k i) → Set (X i)}
    (hP_cov : ∀ i, (⋃ r, P i r) = Set.univ) (i : Fin (m + 1)) :
    (⋃ w, tailCell τ P i w) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
  choose w hw using fun j : {j : Fin (m + 1) // i ≤ j} ↦
    Set.mem_iUnion.mp ((hP_cov j.1).symm ▸ Set.mem_univ (τ j.1 x))
  exact Set.mem_iUnion.mpr ⟨w, Set.mem_iInter.mpr hw⟩

lemma indexedFinpartition_tailCell_eq_tailJoin {m : ℕ} {X : Fin (m + 1) → Type*}
    (τ : ∀ i, X 0 → X i) {k : Fin (m + 1) → ℕ} {P : ∀ i, Fin (k i) → Set (X i)}
    (hP_disj : ∀ i, Pairwise (Disjoint on P i))
    (hP_cov : ∀ i, (⋃ r, P i r) = Set.univ) (i : Fin (m + 1)) :
    indexedFinpartition (tailCell τ P i) (tailCell_pairwiseDisjoint τ hP_disj i)
      (tailCell_iUnion τ hP_cov i) =
    tailPartitionJoin τ P hP_disj hP_cov i := by
  refine le_antisymm ?_ ?_
  · rw [tailPartitionJoin_def, Finpartition.tailJoin_def]
    refine Finset.le_inf fun j hj ↦ ?_
    have hij : i ≤ j := (Finset.mem_filter.mp hj).2
    intro E hE
    obtain ⟨hE_ne, w, rfl⟩ := mem_parts_indexedFinpartition_iff.mp hE
    obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hE_ne
    have hx₀j : x₀ ∈ τ j ⁻¹' P j (w ⟨j, hij⟩) := Set.mem_iInter.mp hx₀ ⟨j, hij⟩
    change ∃ D ∈ (towerPullbackPartition τ P hP_disj hP_cov j).parts, tailCell τ P i w ⊆ D
    refine ⟨τ j ⁻¹' P j (w ⟨j, hij⟩), ?_,
      Set.iInter_subset (fun r : {r : Fin (m + 1) // i ≤ r} ↦ τ r.1 ⁻¹' P r.1 (w r)) ⟨j, hij⟩⟩
    rw [towerPullbackPartition_def, indexedMeasurePartition_def,
      Finpartition.mem_parts_preimage_iff]
    exact ⟨Set.nonempty_iff_ne_empty.mp ⟨x₀, hx₀j⟩, P j (w ⟨j, hij⟩),
      mem_parts_indexedFinpartition_iff.mpr
        ⟨Set.nonempty_iff_ne_empty.mp ⟨τ j x₀, hx₀j⟩, w ⟨j, hij⟩, rfl⟩, rfl⟩
  · intro E hE
    obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr
      ((tailPartitionJoin τ P hP_disj hP_cov i).ne_bot hE)
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp
      ((tailCell_iUnion τ hP_cov i).symm ▸ Set.mem_univ x₀)
    refine ⟨tailCell τ P i w, mem_parts_indexedFinpartition_iff.mpr
      ⟨Set.nonempty_iff_ne_empty.mp ⟨x₀, hw⟩, w, rfl⟩, ?_⟩
    rw [tailPartitionJoin_def, Finpartition.tailJoin_def] at hE
    refine Set.subset_iInter fun j ↦ ?_
    have hj_mem : j.1 ∈ Finset.univ.filter (i ≤ ·) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j.1, j.2⟩
    obtain ⟨C, hC_part, hEC⟩ := Finset.inf_le (f := towerPullbackPartition τ P hP_disj hP_cov)
      hj_mem hE
    rw [towerPullbackPartition_def, indexedMeasurePartition_def,
      Finpartition.mem_parts_preimage_iff] at hC_part
    obtain ⟨_, A_j, hAj_part, rfl⟩ := hC_part
    obtain ⟨_, r, rfl⟩ := mem_parts_indexedFinpartition_iff.mp hAj_part
    have hxj_C : τ j.1 x₀ ∈ P j.1 r := hEC hx₀
    have hxj_w : τ j.1 x₀ ∈ P j.1 (w j) := Set.mem_iInter.mp hw j
    have hr_eq : r = w j := by
      by_contra hne
      exact Set.disjoint_left.mp (hP_disj j.1 hne) hxj_C hxj_w
    exact hr_eq ▸ hEC

lemma sum_symmDiff_tailCell_le {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : Measure (X 0)} [IsProbabilityMeasure μ]
    {τ : ∀ i, X 0 → X i} (hτ : ∀ i, Measurable (τ i))
    {k : Fin (m + 1) → ℕ} {P₁ P₂ : ∀ i, Fin (k i) → Set (X i)}
    (hP₁_meas : ∀ i r, MeasurableSet (P₁ i r)) (hP₂_meas : ∀ i r, MeasurableSet (P₂ i r))
    (hP₁_disj : ∀ i, Pairwise (Disjoint on P₁ i)) (hP₂_disj : ∀ i, Pairwise (Disjoint on P₂ i))
    (hP₁_cov : ∀ i, (⋃ r, P₁ i r) = Set.univ) (hP₂_cov : ∀ i, (⋃ r, P₂ i r) = Set.univ)
    (i : Fin (m + 1)) :
    ∑ w, μ.real (tailCell τ P₁ i w ∆ tailCell τ P₂ i w) ≤
      2 * ∑ j : {j : Fin (m + 1) // i ≤ j},
        ∑ r : Fin (k j.1), (μ.map (τ j.1)).real (P₁ j.1 r ∆ P₂ j.1 r) := by
  classical
  let E : Set (X 0) :=
    ⋃ j : {j : Fin (m + 1) // i ≤ j}, ⋃ r : Fin (k j.1), τ j.1 ⁻¹' (P₁ j.1 r ∆ P₂ j.1 r)
  have hE_meas : MeasurableSet E :=
    MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun r ↦
      (hτ j.1) ((hP₁_meas j.1 r).symmDiff (hP₂_meas j.1 r))
  have hpt : ∀ x : X 0,
      (∑ w, (tailCell τ P₁ i w ∆ tailCell τ P₂ i w).indicator (fun _ ↦ (1 : ℝ)) x) ≤
        2 * E.indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
    obtain ⟨w₁, hw₁⟩ := Set.mem_iUnion.mp ((tailCell_iUnion τ hP₁_cov i).symm ▸ Set.mem_univ x)
    obtain ⟨w₂, hw₂⟩ := Set.mem_iUnion.mp ((tailCell_iUnion τ hP₂_cov i).symm ▸ Set.mem_univ x)
    by_cases hw12 : w₁ = w₂
    · have hw₂' : x ∈ tailCell τ P₂ i w₁ := hw12 ▸ hw₂
      have hzero : ∀ w, x ∉ tailCell τ P₁ i w ∆ tailCell τ P₂ i w := fun w hx ↦ by
        rcases hx with ⟨hx1, hx2⟩ | ⟨hx2, hx1⟩
        · have hw : w = w₁ := by
            by_contra hne
            exact Set.disjoint_left.mp (tailCell_pairwiseDisjoint τ hP₁_disj i hne) hx1 hw₁
          exact hx2 (hw ▸ hw₂')
        · have hw : w = w₁ := by
            by_contra hne
            exact Set.disjoint_left.mp (tailCell_pairwiseDisjoint τ hP₂_disj i hne) hx2 hw₂'
          exact hx1 (hw ▸ hw₁)
      have hsum0 : (∑ w, (tailCell τ P₁ i w ∆ tailCell τ P₂ i w).indicator (fun _ ↦ (1 : ℝ)) x) =
          0 := Finset.sum_eq_zero fun w _ ↦ Set.indicator_of_notMem (hzero w) _
      rw [hsum0]
      exact mul_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    · have hxE : x ∈ E := by
        have hex : ∃ j : {j : Fin (m + 1) // i ≤ j}, w₁ j ≠ w₂ j := by
          by_contra hall; push Not at hall; exact hw12 (funext hall)
        obtain ⟨j, hj⟩ := hex
        refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨w₁ j, Or.inl ⟨?_, ?_⟩⟩⟩
        · exact Set.mem_iInter.mp hw₁ j
        · intro hmem
          exact Set.disjoint_left.mp (hP₂_disj j.1 hj) hmem (Set.mem_iInter.mp hw₂ j)
      have hsub_pair :
          (Finset.univ.filter fun w ↦ x ∈ tailCell τ P₁ i w ∆ tailCell τ P₂ i w) ⊆ {w₁, w₂} := by
        intro w hw
        have hmem := (Finset.mem_filter.mp hw).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hmem with ⟨hx1, _⟩ | ⟨hx2, _⟩
        · left
          by_contra hne
          exact Set.disjoint_left.mp (tailCell_pairwiseDisjoint τ hP₁_disj i hne) hx1 hw₁
        · right
          by_contra hne
          exact Set.disjoint_left.mp (tailCell_pairwiseDisjoint τ hP₂_disj i hne) hx2 hw₂
      have hsum_le :
          (∑ w, (tailCell τ P₁ i w ∆ tailCell τ P₂ i w).indicator (fun _ ↦ (1 : ℝ)) x) ≤ 2 := by
        simp_rw [Set.indicator_apply]
        rw [← Finset.sum_filter (fun w ↦ x ∈ tailCell τ P₁ i w ∆ tailCell τ P₂ i w)]
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard : (Finset.univ.filter (fun w ↦ x ∈ tailCell τ P₁ i w ∆ tailCell τ P₂ i w)).card ≤
            2 := (Finset.card_le_card hsub_pair).trans (Finset.card_insert_le _ _)
        exact_mod_cast hcard
      rw [Set.indicator_of_mem hxE, mul_one]
      exact hsum_le
  have hint_le : ∫ x, (∑ w, (tailCell τ P₁ i w ∆ tailCell τ P₂ i w).indicator (fun _ ↦ (1 : ℝ)) x)
      ∂μ ≤ ∫ x, (2 * E.indicator (fun _ ↦ (1 : ℝ)) x) ∂μ :=
    integral_mono
      (integrable_finsetSum _ fun w _ ↦ (integrable_const (1 : ℝ)).indicator
        ((tailCell_measurableSet hτ hP₁_meas i w).symmDiff
          (tailCell_measurableSet hτ hP₂_meas i w)))
      ((integrable_const (1 : ℝ)).indicator hE_meas |>.const_mul 2) hpt
  rw [integral_finsetSum _ fun w _ ↦ (integrable_const (1 : ℝ)).indicator
      ((tailCell_measurableSet hτ hP₁_meas i w).symmDiff
        (tailCell_measurableSet hτ hP₂_meas i w)),
    integral_const_mul] at hint_le
  simp_rw [integral_indicator_const _
    ((tailCell_measurableSet hτ hP₁_meas _ _).symmDiff (tailCell_measurableSet hτ hP₂_meas _ _)),
    smul_eq_mul, mul_one] at hint_le
  rw [integral_indicator_const _ hE_meas, smul_eq_mul, mul_one] at hint_le
  have hE_le : μ.real E ≤ ∑ j : {j : Fin (m + 1) // i ≤ j},
      ∑ r : Fin (k j.1), (μ.map (τ j.1)).real (P₁ j.1 r ∆ P₂ j.1 r) := by
    refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    rw [Measure.real_def, Measure.real_def,
      Measure.map_apply (hτ j.1) ((hP₁_meas j.1 r).symmDiff (hP₂_meas j.1 r))]
  linarith

lemma sum_symmDiff_tailCell_cover_le {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : Measure (X 0)} [IsProbabilityMeasure μ]
    {τ : ∀ i, X 0 → X i} (hτ : ∀ i, Measurable (τ i))
    {k : Fin (m + 1) → ℕ} {P : ∀ i, Fin (k i + 1) → Set (X i)}
    {U : ∀ i, Fin (k i + 1) → Set (X i)}
    (hP_meas : ∀ i r, MeasurableSet (P i r)) (hU_meas : ∀ i r, MeasurableSet (U i r))
    (hP_disj : ∀ i, Pairwise (Disjoint on P i))
    (hU_tail_disj : ∀ i, Pairwise (Disjoint on fun r : Fin (k i) ↦ U i r.succ))
    (hP_cov : ∀ i, (⋃ r, P i r) = Set.univ) (i : Fin (m + 1)) :
    ∑ w, μ.real (tailCell τ P i w ∆ tailCell τ U i w) ≤
      2 * (∑ j : {j : Fin (m + 1) // i ≤ j},
        ∑ r : Fin (k j.1 + 1), (μ.map (τ j.1)).real (P j.1 r ∆ U j.1 r)) +
      (Fintype.card ((j : {j : Fin (m + 1) // i ≤ j}) → Fin (k j.1 + 1)) : ℝ) *
        ∑ j : {j : Fin (m + 1) // i ≤ j}, (μ.map (τ j.1)).real (U j.1 0) := by
  classical
  let W := (j : {j : Fin (m + 1) // i ≤ j}) → Fin (k j.1 + 1)
  let E : Set (X 0) :=
    ⋃ j : {j : Fin (m + 1) // i ≤ j}, ⋃ r : Fin (k j.1 + 1), τ j.1 ⁻¹' (P j.1 r ∆ U j.1 r)
  let E₀ : Set (X 0) := ⋃ j : {j : Fin (m + 1) // i ≤ j}, τ j.1 ⁻¹' U j.1 0
  have hE_meas : MeasurableSet E :=
    MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun r ↦
      (hτ j.1) ((hP_meas j.1 r).symmDiff (hU_meas j.1 r))
  have hE₀_meas : MeasurableSet E₀ :=
    MeasurableSet.iUnion fun j ↦ (hτ j.1) (hU_meas j.1 0)
  have hpt : ∀ x : X 0,
      (∑ w : W, (tailCell τ P i w ∆ tailCell τ U i w).indicator (fun _ ↦ (1 : ℝ)) x) ≤
        2 * E.indicator (fun _ ↦ (1 : ℝ)) x +
          (Fintype.card W : ℝ) * E₀.indicator (fun _ ↦ (1 : ℝ)) x := by
    intro x
    by_cases hxE₀ : x ∈ E₀
    · have hsum_le :
          (∑ w : W, (tailCell τ P i w ∆ tailCell τ U i w).indicator (fun _ ↦ (1 : ℝ)) x) ≤
            (Fintype.card W : ℝ) := by
        calc (∑ w : W, (tailCell τ P i w ∆ tailCell τ U i w).indicator (fun _ ↦ (1 : ℝ)) x)
            ≤ ∑ _ : W, (1 : ℝ) := Finset.sum_le_sum fun w _ ↦
                Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x
          _ = (Fintype.card W : ℝ) := by simp
      rw [Set.indicator_of_mem hxE₀, mul_one]
      have hE_nn : 0 ≤ 2 * E.indicator (fun _ ↦ (1 : ℝ)) x :=
        mul_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
      linarith
    · rw [Set.indicator_of_notMem hxE₀, mul_zero, add_zero]
      have hnotU₀ : ∀ j : {j : Fin (m + 1) // i ≤ j}, τ j.1 x ∉ U j.1 0 := fun j hj ↦
        hxE₀ (Set.mem_iUnion.mpr ⟨j, hj⟩)
      have hU_coord_uniq : ∀ (j : {j : Fin (m + 1) // i ≤ j}) (r₁ r₂ : Fin (k j.1 + 1)),
          τ j.1 x ∈ U j.1 r₁ → τ j.1 x ∈ U j.1 r₂ → r₁ = r₂ := by
        intro j r₁ r₂ h1 h2
        rcases Fin.eq_zero_or_eq_succ r₁ with h0₁ | ⟨u₁, hu₁⟩
        · exact False.elim (hnotU₀ j (h0₁ ▸ h1))
        · rcases Fin.eq_zero_or_eq_succ r₂ with h0₂ | ⟨u₂, hu₂⟩
          · exact False.elim (hnotU₀ j (h0₂ ▸ h2))
          · rw [hu₁] at h1; rw [hu₂] at h2; rw [hu₁, hu₂]; congr 1
            by_contra hne
            exact Set.disjoint_left.mp (hU_tail_disj j.1 hne) h1 h2
      obtain ⟨w₁, hw₁⟩ := Set.mem_iUnion.mp ((tailCell_iUnion τ hP_cov i).symm ▸ Set.mem_univ x)
      by_cases hexU : ∃ w₂ : W, x ∈ tailCell τ U i w₂
      · obtain ⟨w₂, hw₂⟩ := hexU
        by_cases hw12 : w₁ = w₂
        · have hw₂' : x ∈ tailCell τ U i w₁ := hw12 ▸ hw₂
          have hzero : ∀ w : W, x ∉ tailCell τ P i w ∆ tailCell τ U i w := fun w hx ↦ by
            rcases hx with ⟨hx1, hx2⟩ | ⟨hx2, hx1⟩
            · have hw : w = w₁ := by
                by_contra hne
                exact Set.disjoint_left.mp (tailCell_pairwiseDisjoint τ hP_disj i hne) hx1 hw₁
              exact hx2 (hw ▸ hw₂')
            · have hw : w = w₁ := funext fun j ↦
                hU_coord_uniq j (w j) (w₁ j) (Set.mem_iInter.mp hx2 j) (Set.mem_iInter.mp hw₂' j)
              exact hx1 (hw ▸ hw₁)
          rw [Finset.sum_eq_zero fun w _ ↦ Set.indicator_of_notMem (hzero w) _]
          exact mul_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
        · have hxE : x ∈ E := by
            have hex : ∃ j : {j : Fin (m + 1) // i ≤ j}, w₁ j ≠ w₂ j := by
              by_contra hall; push Not at hall; exact hw12 (funext hall)
            obtain ⟨j, hj⟩ := hex
            refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨w₁ j, Or.inl ⟨?_, ?_⟩⟩⟩
            · exact Set.mem_iInter.mp hw₁ j
            · intro hmem
              exact hj (hU_coord_uniq j (w₁ j) (w₂ j) hmem (Set.mem_iInter.mp hw₂ j))
          have hsub_pair :
              (Finset.univ.filter fun w : W ↦ x ∈ tailCell τ P i w ∆ tailCell τ U i w) ⊆
                {w₁, w₂} := by
            intro w hw
            have hmem := (Finset.mem_filter.mp hw).2
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases hmem with ⟨hx1, _⟩ | ⟨hx2, _⟩
            · left
              by_contra hne
              exact Set.disjoint_left.mp (tailCell_pairwiseDisjoint τ hP_disj i hne) hx1 hw₁
            · right
              exact funext fun j ↦
                hU_coord_uniq j (w j) (w₂ j) (Set.mem_iInter.mp hx2 j) (Set.mem_iInter.mp hw₂ j)
          have hsum_le :
              (∑ w : W, (tailCell τ P i w ∆ tailCell τ U i w).indicator (fun _ ↦ (1 : ℝ)) x) ≤
                2 := by
            simp_rw [Set.indicator_apply]
            rw [← Finset.sum_filter (fun w : W ↦ x ∈ tailCell τ P i w ∆ tailCell τ U i w),
              Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast (Finset.card_le_card hsub_pair).trans (Finset.card_insert_le _ _)
          rw [Set.indicator_of_mem hxE, mul_one]
          exact hsum_le
      · have hxE : x ∈ E := by
          have hnot_w₁ : x ∉ tailCell τ U i w₁ := fun h ↦ hexU ⟨w₁, h⟩
          simp only [tailCell_def, Set.mem_iInter, Set.mem_preimage, not_forall] at hnot_w₁
          obtain ⟨j, hj⟩ := hnot_w₁
          exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr
            ⟨w₁ j, Or.inl ⟨Set.mem_iInter.mp hw₁ j, hj⟩⟩⟩
        have hsub_sing :
            (Finset.univ.filter fun w : W ↦ x ∈ tailCell τ P i w ∆ tailCell τ U i w) ⊆ {w₁} := by
          intro w hw
          have hmem := (Finset.mem_filter.mp hw).2
          simp only [Finset.mem_singleton]
          rcases hmem with ⟨hx1, _⟩ | ⟨hx2, _⟩
          · by_contra hne
            exact Set.disjoint_left.mp (tailCell_pairwiseDisjoint τ hP_disj i hne) hx1 hw₁
          · exact False.elim (hexU ⟨w, hx2⟩)
        have hsum_le :
            (∑ w : W, (tailCell τ P i w ∆ tailCell τ U i w).indicator (fun _ ↦ (1 : ℝ)) x) ≤ 2 := by
          simp_rw [Set.indicator_apply]
          rw [← Finset.sum_filter (fun w : W ↦ x ∈ tailCell τ P i w ∆ tailCell τ U i w),
            Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcard : (Finset.univ.filter fun w : W ↦
              x ∈ tailCell τ P i w ∆ tailCell τ U i w).card ≤ 1 :=
            (Finset.card_le_card hsub_sing).trans (by simp)
          have hcast : ((Finset.univ.filter fun w : W ↦
              x ∈ tailCell τ P i w ∆ tailCell τ U i w).card : ℝ) ≤ 1 := by exact_mod_cast hcard
          linarith
        rw [Set.indicator_of_mem hxE, mul_one]
        exact hsum_le
  have hint_le : ∫ x, (∑ w : W, (tailCell τ P i w ∆ tailCell τ U i w).indicator (fun _ ↦ (1 : ℝ)) x)
      ∂μ ≤ ∫ x, (2 * E.indicator (fun _ ↦ (1 : ℝ)) x +
        (Fintype.card W : ℝ) * E₀.indicator (fun _ ↦ (1 : ℝ)) x) ∂μ :=
    integral_mono
      (integrable_finsetSum _ fun w _ ↦ (integrable_const (1 : ℝ)).indicator
        ((tailCell_measurableSet hτ hP_meas i w).symmDiff
          (tailCell_measurableSet hτ hU_meas i w)))
      (((integrable_const (1 : ℝ)).indicator hE_meas |>.const_mul 2).add
        ((integrable_const (1 : ℝ)).indicator hE₀_meas |>.const_mul (Fintype.card W : ℝ))) hpt
  rw [integral_finsetSum _ fun w _ ↦ (integrable_const (1 : ℝ)).indicator
      ((tailCell_measurableSet hτ hP_meas i w).symmDiff
        (tailCell_measurableSet hτ hU_meas i w)),
    integral_add
      ((integrable_const (1 : ℝ)).indicator hE_meas |>.const_mul 2)
      ((integrable_const (1 : ℝ)).indicator hE₀_meas |>.const_mul (Fintype.card W : ℝ)),
    integral_const_mul, integral_const_mul] at hint_le
  simp_rw [integral_indicator_const _
    ((tailCell_measurableSet hτ hP_meas _ _).symmDiff (tailCell_measurableSet hτ hU_meas _ _)),
    smul_eq_mul, mul_one] at hint_le
  rw [integral_indicator_const _ hE_meas, integral_indicator_const _ hE₀_meas] at hint_le
  simp only [smul_eq_mul, mul_one] at hint_le
  have hE_le : μ.real E ≤ ∑ j : {j : Fin (m + 1) // i ≤ j},
      ∑ r : Fin (k j.1 + 1), (μ.map (τ j.1)).real (P j.1 r ∆ U j.1 r) := by
    refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    rw [Measure.real_def, Measure.real_def,
      Measure.map_apply (hτ j.1) ((hP_meas j.1 r).symmDiff (hU_meas j.1 r))]
  have hE₀_le : μ.real E₀ ≤
      ∑ j : {j : Fin (m + 1) // i ≤ j}, (μ.map (τ j.1)).real (U j.1 0) := by
    refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [Measure.real_def, Measure.real_def, Measure.map_apply (hτ j.1) (hU_meas j.1 0)]
  have hcard_nn : (0 : ℝ) ≤ (Fintype.card W : ℝ) := Nat.cast_nonneg _
  have hmul_E₀ := mul_le_mul_of_nonneg_left hE₀_le hcard_nn
  dsimp only [W] at hint_le hmul_E₀ ⊢
  linarith

lemma measurableSet_of_mem_towerPullbackPartition {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, MeasurableSpace (X i)] {τ : ∀ i, X 0 → X i} (hτ : ∀ i, Measurable (τ i))
    {d : Fin (m + 1) → ℕ} {α : ∀ i, Fin (d i) → Set (X i)}
    (hα_meas : ∀ i r, MeasurableSet (α i r))
    (hα_disj : ∀ i, Pairwise (Disjoint on α i))
    (hα_cov : ∀ i, (⋃ r, α i r) = Set.univ) (i : Fin (m + 1))
    {A : Set (X 0)} (hA : A ∈ (towerPullbackPartition τ α hα_disj hα_cov i).parts) :
    MeasurableSet A := by
  rw [towerPullbackPartition_def, indexedMeasurePartition_def] at hA
  exact Finpartition.measurableSet_of_mem_preimage
    (fun _ hC ↦ measurableSet_of_mem_indexedFinpartition (hα_meas i) hC) (hτ i) hA

lemma measurableSet_of_mem_tailPartitionJoin {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, MeasurableSpace (X i)] {τ : ∀ i, X 0 → X i} (hτ : ∀ i, Measurable (τ i))
    {d : Fin (m + 1) → ℕ} {α : ∀ i, Fin (d i) → Set (X i)}
    (hα_meas : ∀ i r, MeasurableSet (α i r))
    (hα_disj : ∀ i, Pairwise (Disjoint on α i))
    (hα_cov : ∀ i, (⋃ r, α i r) = Set.univ) (i : Fin (m + 1))
    {A : Set (X 0)} (hA : A ∈ (tailPartitionJoin τ α hα_disj hα_cov i).parts) :
    MeasurableSet A := by
  rw [tailPartitionJoin_def] at hA
  exact Finpartition.measurableSet_of_mem_tailJoin
    (fun j _ hB ↦ measurableSet_of_mem_towerPullbackPartition hτ hα_meas hα_disj hα_cov j hB) i hA

lemma exists_ergodicComponent_good {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i} (hTower : IsFactorTower T τ)
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a) (f : C(X 0, ℝ))
    (μ : Measure (X 0)) [IsProbabilityMeasure μ] (hμ : MeasurePreserving (T 0) μ μ)
    {d : Fin (m + 1) → ℕ} (B : ∀ i, Fin (d i + 1) → Set (X i))
    (hB_meas : ∀ i r, MeasurableSet (B i r))
    (hB_disj : ∀ i, Pairwise (Disjoint on B i))
    (hB_cov : ∀ i, (⋃ r, B i r) = Set.univ)
    (U : ∀ i, Fin (d i + 1) → Set (X i)) (hU_open : ∀ i r, IsOpen (U i r))
    {ε' δ : ℝ} (hε' : 0 < ε') (hδ : 0 < δ)
    (hU₀_lt : ∀ i, (μ.map (τ i)) (U i 0) < ENNReal.ofReal (δ ^ 2))
    (hδ_small : ((m + 1 : ℕ) : ℝ) * δ <
      ε' / (((∑ i : Fin (m + 1),
        a i * Real.log (((∏ j : Fin (m + 1), (d j + 1) : ℕ) : ℝ) + 1)) + ‖f‖ + 1) -
        (∑ i : Fin (m + 1),
          a i * dynamicalPartitionEntropy (T 0) μ (tailPartitionJoin τ B hB_disj hB_cov i) +
          ∫ x, f x ∂μ) + ε')) :
    ∃ θ : Measure (X 0),
      IsProbabilityMeasure θ ∧
      Ergodic (T 0) θ ∧
      θ.support ⊆ μ.support ∧
      (∀ i : Fin (m + 1), θ (τ i ⁻¹' U i 0) < ENNReal.ofReal δ) ∧
      ∑ i : Fin (m + 1),
        a i * dynamicalPartitionEntropy (T 0) μ (tailPartitionJoin τ B hB_disj hB_cov i) +
        ∫ x, f x ∂μ - ε' <
      ∑ i : Fin (m + 1),
        a i * dynamicalPartitionEntropy (T 0) θ (tailPartitionJoin τ B hB_disj hB_cov i) +
        ∫ x, f x ∂θ := by
  let Q : Fin (m + 1) → Finpartition (Set.univ : Set (X 0)) :=
    tailPartitionJoin τ B hB_disj hB_cov
  have hQ_meas : ∀ i, ∀ C ∈ (Q i).parts, MeasurableSet C := fun i _ hC ↦
    Finpartition.measurableSet_of_mem_tailJoin (fun j _ hA ↦
      Finpartition.measurableSet_of_mem_preimage
        (fun _ hB ↦ measurableSet_of_mem_indexedFinpartition (hB_meas j) hB)
        (hTower.continuous_tau j).measurable hA) i hC
  let N_max : ℕ := ∏ j : Fin (m + 1), (d j + 1)
  let C_max : ℝ := Real.log ((N_max : ℝ) + 1)
  have hC_bound : ∀ (ν : Measure (X 0)), IsProbabilityMeasure ν → MeasurePreserving (T 0) ν ν →
      ∀ i, dynamicalPartitionEntropy (T 0) ν (Q i) ≤ C_max := fun ν _ hν i ↦ by
    have h1 := hν.dynamicalPartitionEntropy_le_partitionEntropy (hQ_meas i)
    have h2 := partitionEntropy_le_log_card (μ := ν) (hQ_meas i)
    have hcard_nat : (Q i).parts.card ≤ N_max := by
      dsimp only [Q]
      rw [← indexedFinpartition_tailCell_eq_tailJoin τ hB_disj hB_cov i, parts_indexedFinpartition]
      refine (Finset.card_le_card (Finset.erase_subset _ _)).trans (Finset.card_image_le.trans ?_)
      simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_fin]
      dsimp only [N_max]
      calc ∏ j : {j : Fin (m + 1) // i ≤ j}, (d j.1 + 1)
          = ∏ j ∈ Finset.univ.filter (i ≤ ·), (d j + 1) :=
            (Finset.prod_subtype (Finset.univ.filter (i ≤ ·))
              (fun _ ↦ Finset.mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩)
              (fun j ↦ d j + 1)).symm
        _ ≤ ∏ j ∈ Finset.univ, (d j + 1) :=
            Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
              fun j _ _ ↦ Nat.le_add_left 1 (d j)
    have hcard_le : ((Q i).parts.card : ℝ) ≤ (N_max : ℝ) + 1 := by
      exact_mod_cast Nat.le_succ_of_le hcard_nat
    by_cases h0 : (Q i).parts.card = 0
    · simp only [h0, Nat.cast_zero, Real.log_zero] at h2
      have hpos_log : 0 ≤ C_max := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N_max])
      linarith
    · exact (h1.trans h2).trans (Real.log_le_log
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)) hcard_le)
  let κ := ergodicComponentKernel μ (T 0)
  let I_ω : X 0 → ℝ := fun ω ↦
    ∑ i : Fin (m + 1), a i * dynamicalPartitionEntropy (T 0) (κ ω) (Q i) + ∫ x, f x ∂(κ ω)
  let I_μ : ℝ :=
    ∑ i : Fin (m + 1), a i * dynamicalPartitionEntropy (T 0) μ (Q i) + ∫ x, f x ∂μ
  let TopBnd : ℝ := (∑ i : Fin (m + 1), a i * C_max) + ‖f‖ + 1
  have hf_int : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hce_eq : μ[f | MeasurableSpace.invariants (T 0)] =ᵐ[μ] fun ω ↦ ∫ x, f x ∂(κ ω) :=
    condExp_invariants_ae_eq_integral_ergodicComponentKernel (T 0) hf_int
  have hf_comp_int : Integrable (fun ω ↦ ∫ x, f x ∂(κ ω)) μ :=
    (integrable_condExp (μ := μ) (m := MeasurableSpace.invariants (T 0)) (f := f)).congr hce_eq
  have hI_int : Integrable I_ω μ :=
    (integrable_finsetSum _ fun i _ ↦
      (integrable_dynamicalPartitionEntropy_ergodicComponent hμ (hQ_meas i)).const_mul (a i)).add
      hf_comp_int
  have hI_integral : ∫ ω, I_ω ω ∂μ = I_μ := by
    dsimp only [I_ω, I_μ]
    rw [integral_add
      (integrable_finsetSum _ fun i _ ↦
        (integrable_dynamicalPartitionEntropy_ergodicComponent hμ (hQ_meas i)).const_mul (a i))
      hf_comp_int,
      integral_finsetSum _ fun i _ ↦
        (integrable_dynamicalPartitionEntropy_ergodicComponent hμ (hQ_meas i)).const_mul (a i)]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul, hμ.dynamicalPartitionEntropy_eq_integral_ergodicComponent (hQ_meas i)]
    · rw [← integral_congr_ae hce_eq, integral_condExp (MeasurableSpace.invariants_le (T 0))]
  have ha_nn : ∀ i, 0 ≤ a i := (isValidWeights_iff.mp ha).2
  have hI_ae_le : ∀ᵐ ω ∂μ, I_ω ω ≤ TopBnd := by
    filter_upwards [ae_measurePreserving_ergodicComponentKernel hμ] with ω hmp
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hC_bound (κ ω) inferInstance hmp i) (ha_nn i)
    have hf_le : ∫ x, f x ∂(κ ω) ≤ ‖f‖ := by
      have hnorm := norm_integral_le_of_norm_le_const (μ := κ ω) (f := f) (C := ‖f‖)
        (Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)
      rw [probReal_univ, mul_one] at hnorm
      exact (Real.le_norm_self _).trans hnorm
    dsimp only [I_ω, TopBnd]; linarith
  have hIμ_le_top : I_μ ≤ TopBnd := by
    rw [← hI_integral]
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
      integral_mono_ae hI_int (integrable_const TopBnd) hI_ae_le
  have hdenom_pos : 0 < TopBnd - I_μ + ε' := by linarith
  have hI_meas : Measurable I_ω := Measurable.add
    (Finset.measurable_sum _ fun i _ ↦ measurable_const.mul
      ((measurable_invariants_dynamicalPartitionEntropy_ergodicComponent
        hμ.measurable (hQ_meas i)).mono (MeasurableSpace.invariants_le (T 0)) le_rfl))
    ((f.continuous.measurable.comp
      measurable_snd).stronglyMeasurable.integral_kernel_prod_right').measurable
  let S_hi : Set (X 0) := {ω | I_μ - ε' < I_ω ω}
  have hS_hi_meas : MeasurableSet S_hi := measurableSet_lt measurable_const hI_meas
  have hsplit : I_μ = ∫ ω in S_hi, I_ω ω ∂μ + ∫ ω in S_hiᶜ, I_ω ω ∂μ := by
    rw [← hI_integral, integral_add_compl hS_hi_meas hI_int]
  have hint_hi : ∫ ω in S_hi, I_ω ω ∂μ ≤ μ.real S_hi * TopBnd := by
    simpa only [integral_const, Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul] using
      integral_mono_ae hI_int.integrableOn (integrable_const TopBnd) (ae_restrict_of_ae hI_ae_le)
  have hint_lo : ∫ ω in S_hiᶜ, I_ω ω ∂μ ≤ μ.real S_hiᶜ * (I_μ - ε') := by
    have hres : ∀ᵐ ω ∂(μ.restrict S_hiᶜ), I_ω ω ≤ I_μ - ε' :=
      (ae_restrict_iff' hS_hi_meas.compl).mpr (Eventually.of_forall fun ω hω ↦ not_lt.mp hω)
    simpa only [integral_const, Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul] using
      integral_mono_ae hI_int.integrableOn (integrable_const (I_μ - ε')) hres
  have hS_hi_ge : ε' / (TopBnd - I_μ + ε') ≤ μ.real S_hi := by
    rw [div_le_iff₀ hdenom_pos]
    rw [probReal_compl_eq_one_sub hS_hi_meas] at hint_lo
    nlinarith
  let Bad : Fin (m + 1) → Set (X 0) := fun i ↦ {ω | ENNReal.ofReal δ ≤ κ ω (τ i ⁻¹' U i 0)}
  have hBad_lt : ∀ i, μ.real (Bad i) < δ := fun i ↦ by
    have hE_meas : MeasurableSet (τ i ⁻¹' U i 0) :=
      (hTower.continuous_tau i).measurable (hU_open i 0).measurableSet
    have hm := (measurable_invariants_ergodicComponentKernel_apply μ (T 0) hE_meas).mono
      (MeasurableSpace.invariants_le (T 0)) le_rfl
    have hmarkov := mul_meas_ge_le_lintegral (μ := μ) hm (ENNReal.ofReal δ)
    rw [lintegral_ergodicComponentKernel_apply μ (T 0) hE_meas,
      ← Measure.map_apply (hTower.continuous_tau i).measurable (hU_open i 0).measurableSet]
      at hmarkov
    have hlt_sq : ENNReal.ofReal δ * μ (Bad i) < ENNReal.ofReal δ * ENNReal.ofReal δ :=
      hmarkov.trans_lt ((hU₀_lt i).trans_eq (by rw [sq, ENNReal.ofReal_mul hδ.le]))
    have hμ_lt : μ (Bad i) < ENNReal.ofReal δ :=
      (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.mpr hδ).ne' ENNReal.ofReal_ne_top).mp hlt_sq
    exact ENNReal.toReal_lt_of_lt_ofReal hμ_lt
  have hBad_union_le : μ.real (⋃ i : Fin (m + 1), Bad i) ≤ ((m + 1 : ℕ) : ℝ) * δ := by
    refine (measureReal_iUnion_fintype_le Bad).trans ?_
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hBad_lt i).le
  have hsupp_ae : ∀ᵐ ω ∂μ, (κ ω).support ⊆ μ.support := by
    have hsupp_meas : MeasurableSet μ.supportᶜ :=
      (Measure.isClosed_support (μ := μ)).isOpen_compl.measurableSet
    have hlint0 : ∫⁻ ω, κ ω μ.supportᶜ ∂μ = 0 := by
      rw [lintegral_ergodicComponentKernel_apply μ (T 0) hsupp_meas,
        Measure.measure_compl_support]
    have hae0 : ∀ᵐ ω ∂μ, κ ω μ.supportᶜ = 0 := (lintegral_eq_zero_iff
      ((measurable_invariants_ergodicComponentKernel_apply μ (T 0) hsupp_meas).mono
        (MeasurableSpace.invariants_le (T 0)) le_rfl)).mp hlint0
    filter_upwards [hae0] with ω hω
    exact Measure.support_subset_of_isClosed (Measure.isClosed_support (μ := μ))
      (mem_ae_iff.mpr hω)
  have hdiff_pos : 0 < μ.real (S_hi \ ⋃ i : Fin (m + 1), Bad i) := by
    have hsub_le : μ.real S_hi ≤
        μ.real (S_hi \ ⋃ i : Fin (m + 1), Bad i) + μ.real (⋃ i : Fin (m + 1), Bad i) :=
      (measureReal_mono fun x hx ↦ by
        by_cases hb : x ∈ ⋃ i : Fin (m + 1), Bad i <;> simp [hx, hb]).trans
        (measureReal_union_le _ _)
    have hlt_small := hδ_small
    dsimp only [TopBnd, I_μ, Q, C_max, N_max] at hS_hi_ge hlt_small
    linarith
  have hex_witness : ∃ ω, ω ∈ S_hi \ ⋃ i : Fin (m + 1), Bad i ∧
      Ergodic (T 0) (κ ω) ∧ (κ ω).support ⊆ μ.support := by
    by_contra hall; push Not at hall
    have hae_both := (ae_ergodic_ergodicComponentKernel hμ).and hsupp_ae
    have hsub : S_hi \ ⋃ i : Fin (m + 1), Bad i ⊆
        {ω | ¬ (Ergodic (T 0) (κ ω) ∧ (κ ω).support ⊆ μ.support)} :=
      fun ω hω hboth ↦ hall ω hω hboth.1 hboth.2
    have h0 : μ (S_hi \ ⋃ i : Fin (m + 1), Bad i) = 0 :=
      measure_mono_null hsub (ae_iff.mp hae_both)
    rw [Measure.real_def, h0] at hdiff_pos; simp at hdiff_pos
  obtain ⟨ω, ⟨hω_hi, hω_notBad⟩, hω_erg, hω_supp⟩ := hex_witness
  exact ⟨κ ω, inferInstance, hω_erg, hω_supp, fun i ↦ lt_of_not_ge fun hi ↦
    hω_notBad (Set.mem_iUnion.mpr ⟨i, hi⟩), hω_hi⟩

lemma mem_dynamicalRefinement_iff_of_forall_mem_parts {Ω : Type*}
    {P : Finpartition (Set.univ : Set Ω)} {T : Ω → Ω} {n : ℕ} {z₁ z₂ : Ω}
    (h : ∀ j < n, ∀ A ∈ P.parts, T^[j] z₁ ∈ A ↔ T^[j] z₂ ∈ A)
    {D : Set Ω} (hD : D ∈ (P.dynamicalRefinement T n).parts) :
    z₁ ∈ D ↔ z₂ ∈ D := by
  induction n generalizing D z₁ z₂ with
  | zero =>
    rw [Finpartition.dynamicalRefinement_zero] at hD
    obtain rfl := Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hD)
    simp
  | succ n ih =>
    classical
    rw [Finpartition.dynamicalRefinement_succ, Finpartition.parts_inf, Finset.mem_erase,
      Finset.mem_image] at hD
    obtain ⟨_, ⟨A, F⟩, hAF, rfl⟩ := hD
    rw [Finset.mem_product] at hAF
    rw [Finpartition.mem_parts_preimage_iff] at hAF
    obtain ⟨hA, _, E, hE, rfl⟩ := hAF
    have hA_iff := h 0 (Nat.zero_lt_succ n) A hA
    simp only [Function.iterate_zero, id_eq] at hA_iff
    have hE_iff := ih (fun j hj B hB ↦ by
      simpa only [Function.iterate_succ_apply] using h (j + 1) (Nat.succ_lt_succ hj) B hB) hE
    simp only [Set.mem_inter_iff, Set.mem_preimage, hA_iff, hE_iff]

lemma mem_finsetInf_iff_of_forall_mem_parts {Ω ι : Type*} [DecidableEq (Set Ω)]
    {S : Finset ι} {f : ι → Finpartition (Set.univ : Set Ω)} {z₁ z₂ : Ω}
    (h : ∀ i ∈ S, ∀ D ∈ (f i).parts, z₁ ∈ D ↔ z₂ ∈ D)
    {C : Set Ω} (hC : C ∈ (S.inf f).parts) :
    z₁ ∈ C ↔ z₂ ∈ C := by
  classical
  induction S using Finset.induction generalizing C with
  | empty =>
    rw [Finset.inf_empty] at hC
    obtain rfl := Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hC)
    simp
  | @insert i S hi ih =>
    rw [Finset.inf_insert, Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image] at hC
    obtain ⟨_, ⟨D, E⟩, hDE, rfl⟩ := hC
    rw [Finset.mem_product] at hDE
    simp only [Set.mem_inter_iff, h i (Finset.mem_insert_self i S) D hDE.1,
      ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)) hDE.2]

lemma tailCell_comp_pairwiseDisjoint {m : ℕ}
    {X : Fin (m + 1) → Type*} (τ : ∀ i, X 0 → X i) {k : Fin (m + 1) → ℕ}
    {P : ∀ i, Fin (k i) → Set (X i)} (hP_disj : ∀ i, Pairwise (Disjoint on P i)) (i : Fin (m + 1))
    {ι : Type*} (e : ι ≃ ((j : {j : Fin (m + 1) // i ≤ j}) → Fin (k j.1))) :
    Pairwise (Disjoint on fun u ↦ tailCell τ P i (e u)) :=
  fun _ _ hne ↦ tailCell_pairwiseDisjoint τ hP_disj i (e.injective.ne hne)

lemma indexedFinpartition_reindexed_tailCell_eq_tailJoin {m : ℕ}
    {X : Fin (m + 1) → Type*} (τ : ∀ i, X 0 → X i) {k : Fin (m + 1) → ℕ}
    {P : ∀ i, Fin (k i) → Set (X i)} (hP_disj : ∀ i, Pairwise (Disjoint on P i))
    (hP_cov : ∀ i, (⋃ r, P i r) = Set.univ) (i : Fin (m + 1))
    {ι : Type*} [Fintype ι]
    (e : ι ≃ ((j : {j : Fin (m + 1) // i ≤ j}) → Fin (k j.1))) :
    indexedFinpartition (fun u ↦ tailCell τ P i (e u))
      (tailCell_comp_pairwiseDisjoint τ hP_disj i e)
      ((e.surjective.iUnion_comp (tailCell τ P i)).trans (tailCell_iUnion τ hP_cov i)) =
    tailPartitionJoin τ P hP_disj hP_cov i := by
  classical
  have h1 : indexedFinpartition (fun u ↦ tailCell τ P i (e u))
      (tailCell_comp_pairwiseDisjoint τ hP_disj i e)
      ((e.surjective.iUnion_comp (tailCell τ P i)).trans (tailCell_iUnion τ hP_cov i)) =
      indexedFinpartition (tailCell τ P i) (tailCell_pairwiseDisjoint τ hP_disj i)
        (tailCell_iUnion τ hP_cov i) := by
    apply Finpartition.ext
    rw [parts_indexedFinpartition, parts_indexedFinpartition]
    congr 1; ext E
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨e u, hu⟩, fun ⟨w, hw⟩ ↦ ⟨e.symm w, by simp [hw]⟩⟩
  exact h1.trans (indexedFinpartition_tailCell_eq_tailJoin τ hP_disj hP_cov i)

lemma measurePreserving_factor_map {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i} (hTower : IsFactorTower T τ)
    {μ : Measure (X 0)} (hμ : MeasurePreserving (T 0) μ μ) (i : Fin (m + 1)) :
    MeasurePreserving (T i) (μ.map (τ i)) (μ.map (τ i)) := by
  refine ⟨(hTower.continuous_map i).measurable, ?_⟩
  rw [Measure.map_map (hTower.continuous_map i).measurable (hTower.continuous_tau i).measurable,
    ← (hTower.semiconj_tau i).comp_eq,
    ← Measure.map_map (hTower.continuous_tau i).measurable hμ.measurable, hμ.map_eq]

lemma openCoverMeasureEntropy_range_indexedPartition {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) {P : ι → Set Ω} (hP_meas : ∀ r, MeasurableSet (P r))
    (hP_disj : Pairwise (Disjoint on P)) (hP_cov : (⋃ r, P r) = Set.univ) :
    openCoverMeasureEntropy T μ (Set.range P) =
      dynamicalPartitionEntropy T μ (indexedFinpartition P hP_disj hP_cov) := by
  let ξ := indexedFinpartition P hP_disj hP_cov
  have hξ_meas : ∀ C ∈ ξ.parts, MeasurableSet C :=
    fun _ ↦ measurableSet_of_mem_indexedFinpartition hP_meas
  have hξ_ref : IsCoverRefinement (ξ.parts : Set (Set Ω)) (Set.range P) := by
    intro C hC
    obtain ⟨_, r, rfl⟩ := mem_parts_indexedFinpartition_iff.mp hC
    exact ⟨P r, ⟨r, rfl⟩, Subset.rfl⟩
  refine le_antisymm (openCoverMeasureEntropy_le_dynamicalPartitionEntropy T μ hξ_meas hξ_ref) ?_
  rw [openCoverMeasureEntropy_def]
  refine le_csInf ⟨_, ξ, hξ_meas, hξ_ref, rfl⟩ ?_
  rintro _ ⟨η, hη_meas, href, rfl⟩
  have hη_le : η ≤ ξ := by
    intro C hC
    obtain ⟨_, ⟨r, rfl⟩, hCr⟩ := href C hC
    refine ⟨P r, mem_parts_indexedFinpartition_iff.mpr ⟨?_, r, rfl⟩, hCr⟩
    exact fun hP0 ↦ η.ne_bot hC (Set.eq_empty_of_subset hCr hP0)
  rw [dynamicalPartitionEntropy_def, dynamicalPartitionEntropy_def]
  refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨n, hn, rfl⟩
  have hbdd : BddBelow ((fun k : ℕ ↦
      partitionEntropy μ (ξ.dynamicalRefinement T k) / (k : ℝ)) '' Set.Ici 1) :=
    ⟨0, by rintro _ ⟨k, _, rfl⟩; exact div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg k)⟩
  refine (csInf_le hbdd ⟨n, hn, rfl⟩).trans
    (div_le_div_of_nonneg_right (partitionEntropy_anti
      (fun _ ↦ η.measurableSet_of_mem_dynamicalRefinement hη_meas hT.measurable n) ?_)
      (Nat.cast_nonneg n))
  clear hn
  induction n with
  | zero => simp [Finpartition.dynamicalRefinement_zero]
  | succ n ih =>
    rw [Finpartition.dynamicalRefinement_succ, Finpartition.dynamicalRefinement_succ]
    exact inf_le_inf hη_le (Finpartition.preimage_mono ih T)

lemma tailCoverJoin_range_eq_range_tailCell {m : ℕ} {X : Fin (m + 1) → Type*}
    (τ : ∀ i, X 0 → X i) {d : Fin (m + 1) → ℕ}
    (U : ∀ i, Fin (d i + 1) → Set (X i)) (i : Fin (m + 1)) :
    tailCoverJoin τ (fun j ↦ Set.range (U j)) i = Set.range (tailCell τ U i) := by
  ext E
  simp only [mem_tailCoverJoin_iff, mem_coverPreimage_iff, Set.mem_range, tailCell_def]
  constructor
  · rintro ⟨V, hV, rfl⟩
    choose A hA hw using hV
    choose w hw' using hA
    exact ⟨w, by congr 1; ext j; rw [hw', hw]⟩
  · rintro ⟨w, rfl⟩
    exact ⟨fun j ↦ τ j.1 ⁻¹' U j.1 (w j), fun j ↦ ⟨U j.1 (w j), ⟨w j, rfl⟩, rfl⟩, rfl⟩

lemma dynamicalPartitionEntropy_top {Ω : Type*} [MeasurableSpace Ω] (S : Ω → Ω)
    (ν : Measure Ω) [IsProbabilityMeasure ν] :
    dynamicalPartitionEntropy S ν (⊤ : Finpartition (Set.univ : Set Ω)) = 0 := by
  refine le_antisymm ?_ (dynamicalPartitionEntropy_nonneg S _)
  rw [dynamicalPartitionEntropy_def]
  have hbdd : BddBelow ((fun n : ℕ ↦
      partitionEntropy ν ((⊤ : Finpartition (Set.univ : Set Ω)).dynamicalRefinement S n) /
        (n : ℝ)) '' Set.Ici 1) :=
    ⟨0, by rintro _ ⟨k, _, rfl⟩; exact div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg k)⟩
  exact (csInf_le hbdd ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩).trans_eq (by
    dsimp only; rw [Finpartition.dynamicalRefinement_one, partitionEntropy_top, zero_div])

lemma localWeightedPressure_le_weightedPressure {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)] [MeasurableSpace (X 0)]
    {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i} (hTower : IsFactorTower T τ)
    (a : Fin (m + 1) → ℝ) {𝒰 : ∀ i, Set (Set (X i))}
    (h𝒰_open : ∀ i, ∀ U ∈ 𝒰 i, IsOpen U) (h𝒰_cov : ∀ i, IsSetCover Set.univ (𝒰 i))
    (Z : Set (X 0)) (f : X 0 → ℝ) :
    localWeightedPressure (T 0) τ a 𝒰 Z f ≤ weightedPressure T τ a Z f := by
  classical
  choose δ_i hδ_i_pos hleb_i using fun i : Fin (m + 1) ↦
    lebesgue_number_lemma_of_metric (c := fun U : ↥(𝒰 i) ↦ (U : Set (X i)))
      isCompact_univ (fun U ↦ h𝒰_open i U.1 U.2)
      (fun x _ ↦ by rw [← Set.sUnion_eq_iUnion]; exact h𝒰_cov i (Set.mem_univ x))
  let ε₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ_i
  have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδ_i_pos i
  have hball_mem : ∀ (n : ℕ) (x : X 0),
      ∃ E ∈ weightedCoverJoin (T 0) τ a 𝒰 n, weightedBowenBall T τ a n x ε₀ ⊆ E := by
    intro n x
    have hV_ex : ∀ i : Fin (m + 1),
        ∃ V ∈ dynSetCover (T 0) (coverPreimage (τ i) (𝒰 i)) (weightedHorizon a i n),
          weightedBowenBall T τ a n x ε₀ ⊆ V := by
      intro i
      cases hH : weightedHorizon a i n with
      | zero => exact ⟨Set.univ, by simp [dynSetCover_zero], Set.subset_univ _⟩
      | succ h =>
        choose U_k hU_k_ball using fun k : Fin (h + 1) ↦
          hleb_i i ((T i)^[k.1] (τ i x)) (Set.mem_univ _)
        refine ⟨⋂ k : Fin (h + 1), (T 0)^[k.1] ⁻¹' (τ i ⁻¹' (U_k k).1),
          mem_dynSetCover_succ_iff.mpr
            ⟨fun k ↦ τ i ⁻¹' (U_k k).1, fun k ↦ ⟨(U_k k).1, (U_k k).2, rfl⟩, rfl⟩,
          fun z hz ↦ Set.mem_iInter.mpr fun k ↦ ?_⟩
        rw [mem_weightedBowenBall_iff] at hz
        simp only [Set.mem_preimage]
        rw [(hTower.semiconj_tau i).iterate_right k.1 z]
        refine hU_k_ball k ?_
        rw [Metric.mem_ball, dist_comm]
        have hk_lt : k.1 < weightedHorizon a i n := by omega
        exact (hz i k.1 hk_lt).trans_le (Finset.inf'_le _ (Finset.mem_univ i))
    choose V hV_mem hV_sub using hV_ex
    exact ⟨⋂ i : Fin (m + 1), V i, mem_weightedCoverJoin_iff.mpr ⟨V, hV_mem, rfl⟩,
      Set.subset_iInter hV_sub⟩
  have hpre_le : ∀ s N,
      localWeightedPressurePremeasure (T 0) τ a 𝒰 Z s N f ≤
        weightedPressurePremeasure T τ a Z s N ε₀ f := fun s N ↦ by
    rw [localWeightedPressurePremeasure_def, weightedPressurePremeasure_def]
    refine iInf_mono fun c ↦ iInf_mono' fun hc ↦ ?_
    rw [isBowenSubcover_iff] at hc
    refine ⟨isLocalCoverSubcover_iff.mpr ⟨fun j n A hcj ↦ ?_, hc.2⟩, le_rfl⟩
    obtain ⟨hn, hne, hm, x, hx_sub⟩ := hc.1 j n A hcj
    obtain ⟨E, hE_mem, hball_sub⟩ := hball_mem n x
    exact ⟨hn, hne, hm, E, hE_mem, hx_sub.trans hball_sub⟩
  have hscale_le : localWeightedPressure (T 0) τ a 𝒰 Z f ≤ weightedScalePressure T τ a Z ε₀ f := by
    rw [localWeightedPressure_def, weightedScalePressure_def]
    refine le_sInf ?_
    rintro _ ⟨s, rfl, hs⟩
    refine sInf_le ⟨s, rfl, nonpos_iff_eq_zero.mp (hs ▸ ?_)⟩
    rw [localWeightedPressureMeasure_def, weightedPressureMeasure_def]
    exact iSup_mono fun N ↦ hpre_le s (N + 1)
  rw [weightedPressure_def]
  exact hscale_le.trans (le_iSup₂ (f := fun (ε : ℝ) (_ : 0 < ε) ↦
    weightedScalePressure T τ a Z ε f) ε₀ hε₀_pos)

lemma coe_ennreal_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ≥0∞) :
    ((∑ i ∈ s, g i : ℝ≥0∞) : EReal) = ∑ i ∈ s, (g i : EReal) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hnot ih =>
    rw [Finset.sum_insert hnot, Finset.sum_insert hnot, EReal.coe_ennreal_add, ih]

lemma finset_sum_iSup₂_le_of_forall {ι : Type*} {α : ι → Type*} (s : Finset ι)
    {P : ∀ i, α i → Prop} (hne : ∀ i, ∃ x : α i, P i x)
    (f : ∀ i, (x : α i) → P i x → ℝ≥0∞) {C : ℝ≥0∞}
    (h : ∀ g : ∀ i, α i, ∀ hg : ∀ i, P i (g i), ∑ i ∈ s, f i (g i) (hg i) ≤ C) :
    ∑ i ∈ s, (⨆ (x : α i) (hx : P i x), f i x hx) ≤ C := by
  classical
  induction s using Finset.induction generalizing C with
  | empty => simp
  | @insert i s hnot ih =>
    simp_rw [Finset.sum_insert hnot]
    have h1 : ∀ (g : ∀ j, α j) (hg : ∀ j, P j (g j)),
        (⨆ (x : α i) (hx : P i x), f i x hx) + ∑ j ∈ s, f j (g j) (hg j) ≤ C := by
      intro g hg
      have : Nonempty (α i) := ⟨(hne i).choose⟩
      rw [ENNReal.iSup_add]
      refine iSup_le fun x ↦ ?_
      by_cases hx : P i x
      · have : Nonempty (P i x) := ⟨hx⟩
        rw [ENNReal.iSup_add]
        refine iSup_le fun hx' ↦ ?_
        let g' := Function.update g i x
        have hg' : ∀ j, P j (g' j) := fun j ↦ by
          rcases eq_or_ne j i with rfl | hji
          · simpa [g'] using hx'
          · simpa [g', Function.update_of_ne hji] using hg j
        have hupd := h g' hg'
        rw [Finset.sum_insert hnot] at hupd
        have hupd_s : ∑ j ∈ s, f j (g' j) (hg' j) = ∑ j ∈ s, f j (g j) (hg j) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hji : j ≠ i := fun h_eq ↦ hnot (h_eq ▸ hj)
            simp only [g', Function.update_of_ne hji]
        simpa [g', Function.update_self, hupd_s] using hupd
      · have hsup0 : (⨆ (hx' : P i x), f i x hx') = 0 :=
          le_antisymm (iSup_le fun hx' ↦ absurd hx' hx) zero_le
        rw [hsup0, zero_add]
        let g' := Function.update g i (hne i).choose
        have hg' : ∀ j, P j (g' j) := fun j ↦ by
          rcases eq_or_ne i j with rfl | hij
          · simp only [g', Function.update_self]; exact (hne i).choose_spec
          · simp only [g', Function.update_of_ne hij.symm]; exact hg j
        have hupd := h g' hg'
        rw [Finset.sum_insert hnot] at hupd
        have hupd_s : ∑ j ∈ s, f j (g' j) (hg' j) = ∑ j ∈ s, f j (g j) (hg j) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hji : j ≠ i := fun h_eq ↦ hnot (h_eq ▸ hj)
            simp only [g', Function.update_of_ne hji]
        exact le_add_self.trans (hupd_s ▸ hupd)
    by_cases hAi_top : (⨆ (x : α i) (hx : P i x), f i x hx) = ⊤
    · obtain ⟨g₀, hg₀⟩ := Classical.axiomOfChoice hne
      have hC := h1 g₀ hg₀
      rw [hAi_top, top_add, top_le_iff] at hC
      rw [hC]; exact le_top
    · have hle_i : (⨆ (x : α i) (hx : P i x), f i x hx) ≤ C := by
        obtain ⟨g₀, hg₀⟩ := Classical.axiomOfChoice hne
        exact le_self_add.trans (h1 g₀ hg₀)
      have h2 : ∑ j ∈ s, (⨆ (x : α j) (hx : P j x), f j x hx) ≤
          C - (⨆ (x : α i) (hx : P i x), f i x hx) :=
        ih fun g hg ↦ ENNReal.le_sub_of_add_le_left hAi_top (h1 g hg)
      refine (add_le_add_right h2 _).trans_eq ?_
      exact add_tsub_cancel_of_le hle_i

end Papers.arxiv_2307_08021
