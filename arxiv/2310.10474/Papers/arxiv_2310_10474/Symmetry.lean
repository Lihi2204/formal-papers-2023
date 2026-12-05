module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Owusu Adu, Daniel Keliher, "Optimal
   transport for some symmetric, multidimensional integer partitions", arXiv:2310.10474,
   https://arxiv.org/abs/2310.10474. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10474.Partitions
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Geometric Young Diagrams, Empirical Measures, and Symmetry Covariance

This module formalizes the geometric Young diagram properties, empirical Dirac measures,
coordinate-permutation covariance, and concrete Figure 1 and Figure 3 partition witnesses of
Sections 1–2 of Daniel Owusu Adu and Daniel Keliher, *"Optimal transport for some symmetric,
multidimensional integer partitions"* (`arXiv:2310.10474`).

## Main declarations

1. **Geometric Young diagrams and empirical measures**:
   - `youngDiagram_nonempty`, `isCompact_youngDiagram`, `mem_youngDiagram_iff_array`,
     `youngDiagram_injective`.
   - `norm_cellPoint_le_of_mem_cube`, `isProbabilityMeasure_partitionMeasure`,
     `partitionMeasure_univ`, `partitionMeasure_eq_sum_dirac`, `support_partitionMeasure`,
     `partitionMeasure_injective`, `partitionMeasureUpper_eq_map_add_ones`.
2. **Coordinate-permutation covariance and concrete figure witnesses**:
   - `symmLinearIso_diagVec`, `youngDiagram_symmPartition_eq`, `partitionMeasure_symmPartition_eq`,
     `isSelfSymmetric_iff_youngDiagram`, `isSelfSymmetric_iff_partitionMeasure`.
   - `fig1Partition`, `cells_fig1Partition`, `fig1SymmPartition`, `cells_fig1SymmPartition`,
     `symmPartition_fig1`, `fig1Partition_eq_oneDim`, `fig3Partition`, `cells_fig3Partition`,
     `fig3SymmPartition`, `cells_fig3SymmPartition`, `symmPartition_fig3`, `card_inter_fig3_cells`.

## Source correspondence

- Section 1 & Figure 1 (`\label{fig:young1D}`): `fig1Partition`, `fig1SymmPartition`,
  `symmPartition_fig1`, `fig1Partition_eq_oneDim`.
- Section 2, Definition 2.3 (`\label{def:YD}`, `\eqref{eq:YDdef}`): `youngDiagram_nonempty`,
  `isCompact_youngDiagram`, `mem_youngDiagram_iff_array`, `youngDiagram_injective`.
- Section 2, Equation `\eqref{eq:YDmeaure}`: `norm_cellPoint_le_of_mem_cube`,
  `isProbabilityMeasure_partitionMeasure`, `partitionMeasure_univ`, `partitionMeasure_eq_sum_dirac`,
  `support_partitionMeasure`, `partitionMeasure_injective`, `partitionMeasureUpper_eq_map_add_ones`.
- Section 2, Definition 2.4 (`\label{def:selfsym}`) & Figure 3 (`\label{fig:sigmaselfsym}`):
  `youngDiagram_symmPartition_eq`, `partitionMeasure_symmPartition_eq`,
  `isSelfSymmetric_iff_youngDiagram`, `isSelfSymmetric_iff_partitionMeasure`, `fig3Partition`,
  `fig3SymmPartition`, `symmPartition_fig3`, `card_inter_fig3_cells`.
-/

@[expose] public section

namespace Papers.arxiv_2310_10474

open MeasureTheory
open scoped ENNReal NNReal

/-! ### 1. Geometric Young diagrams and empirical measures -/

/-- For `0 < n`, the Young diagram `youngDiagram π` is nonempty. -/
theorem youngDiagram_nonempty {m n : ℕ} (hn : 0 < n) (π : MultiDimPartition m n) :
    (youngDiagram π).Nonempty := by
  have hpos : 0 < π.diagram.cells.card := by
    rw [← MultidimYoungDiagram.volume_def, π.volume_eq]
    exact hn
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
  refine ⟨WithLp.toLp 2 (fun i ↦ (c i : ℝ)), (mem_youngDiagram_iff π _).mpr ⟨c, hc, fun i ↦ ?_⟩⟩
  simp

/-- The Young diagram `youngDiagram π` is compact as a finite union of closed unit hypercubes. -/
theorem isCompact_youngDiagram {m n : ℕ} (π : MultiDimPartition m n) :
    IsCompact (youngDiagram π) := by
  have hunion : youngDiagram π =
      ⋃ c ∈ π.diagram.cells, {x : EuclideanSpace ℝ (Fin (m + 1)) |
        ∀ i : Fin (m + 1), (c i : ℝ) ≤ x i ∧ x i ≤ (c i : ℝ) + 1} := by
    ext x
    simp
  rw [hunion]
  refine π.diagram.cells.isCompact_biUnion fun c _ ↦ ?_
  have hbox : {x : EuclideanSpace ℝ (Fin (m + 1)) |
      ∀ i : Fin (m + 1), (c i : ℝ) ≤ x i ∧ x i ≤ (c i : ℝ) + 1} =
      (fun y : Fin (m + 1) → ℝ ↦ WithLp.toLp 2 y) ''
        Set.univ.pi (fun i : Fin (m + 1) ↦ Set.Icc (c i : ℝ) ((c i : ℝ) + 1)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
      true_imp_iff]
    exact ⟨fun hx ↦ ⟨WithLp.ofLp x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy⟩
  rw [hbox]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) ↦ ℝ))

/-- Array-based membership characterization for `youngDiagram π`. -/
theorem mem_youngDiagram_iff_array {m n : ℕ} (π : MultiDimPartition m n)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    x ∈ youngDiagram π ↔
      ∃ (u : Fin m → ℕ) (α : ℕ),
        α < (multiDimPartitionEquivArray m n π).vals u ∧
          (∀ j : Fin m, (u j : ℝ) ≤ x j.castSucc ∧ x j.castSucc ≤ (u j : ℝ) + 1) ∧
          (α : ℝ) ≤ x (Fin.last m) ∧ x (Fin.last m) ≤ (α : ℝ) + 1 := by
  rw [mem_youngDiagram_iff]
  constructor
  · rintro ⟨c, hc, hbox⟩
    refine ⟨Fin.init c, c (Fin.last m), ?_, fun j ↦ hbox j.castSucc, hbox (Fin.last m)⟩
    rw [← mem_iff_lt_multiDimPartitionEquivArray, Fin.snoc_init_self]
    exact hc
  · rintro ⟨u, α, hα, hu, hlast⟩
    refine ⟨Fin.snoc u α, (mem_iff_lt_multiDimPartitionEquivArray π u α).mpr hα,
      Fin.lastCases (by simp [hlast]) (fun j ↦ by simp [hu j])⟩

/-- Two partitions of $n$ with the same Euclidean Young diagram are equal. -/
theorem youngDiagram_injective (m n : ℕ) :
    Function.Injective (youngDiagram (m := m) (n := n)) := by
  intro π₁ π₂ hEq
  ext c
  change c ∈ π₁ ↔ c ∈ π₂
  let mid : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (fun i ↦ (c i : ℝ) + 1 / 2)
  have hmid : ∀ π : MultiDimPartition m n, c ∈ π ↔ mid ∈ youngDiagram π := fun π ↦ by
    rw [mem_youngDiagram_iff]
    refine ⟨fun hc ↦ ⟨c, hc, fun i ↦ ?_⟩, ?_⟩
    · simp only [mid]
      constructor <;> linarith
    · rintro ⟨c', hc', hbox⟩
      have hcc' : c' = c := funext fun i ↦ by
        have hi := hbox i
        simp only [mid] at hi
        have h1 : 2 * c' i ≤ 2 * c i + 1 := by exact_mod_cast (by linarith [hi.1] :
          (2 : ℝ) * (c' i : ℝ) ≤ 2 * (c i : ℝ) + 1)
        have h2 : 2 * c i + 1 ≤ 2 * c' i + 2 := by exact_mod_cast (by linarith [hi.2] :
          (2 : ℝ) * (c i : ℝ) + 1 ≤ 2 * (c' i : ℝ) + 2)
        omega
      exact hcc' ▸ hc'
  rw [hmid π₁, hmid π₂, hEq]

/-- Among all points `x` in the closed unit cube of `c`, `cellPoint c` minimizes the Euclidean
norm (distance to the origin). -/
theorem norm_cellPoint_le_of_mem_cube {m : ℕ} {c : Fin (m + 1) → ℕ}
    {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : ∀ i : Fin (m + 1), (c i : ℝ) ≤ x i ∧ x i ≤ (c i : ℝ) + 1) :
    ‖cellPoint c‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs, cellPoint_apply]
  exact sq_le_sq' (by linarith [(hx i).1]) (hx i).1

/-- For `[NeZero n]`, `partitionMeasure π` is a probability measure. -/
theorem isProbabilityMeasure_partitionMeasure {m n : ℕ} [NeZero n]
    (π : MultiDimPartition m n) :
    MeasureTheory.IsProbabilityMeasure (partitionMeasure π) := by
  have hpos : 0 < Fintype.card π.diagram.cells := by
    rw [Fintype.card_coe, ← MultidimYoungDiagram.volume_def, π.volume_eq]
    exact Nat.pos_of_ne_zero (NeZero.ne n)
  have hne : Nonempty π.diagram.cells := (Fintype.card_pos_iff (α := π.diagram.cells)).mp hpos
  exact MeasureTheory.isProbabilityMeasure_uniformProbMeasure _

/-- For `[NeZero n]`, `partitionMeasure π` assigns total mass $1$ to $\mathbb{R}^{m+1}$. -/
theorem partitionMeasure_univ {m n : ℕ} [NeZero n] (π : MultiDimPartition m n) :
    partitionMeasure π Set.univ = 1 :=
  @measure_univ _ _ (partitionMeasure π) (isProbabilityMeasure_partitionMeasure π)

/-- Explicit normalized sum of Dirac masses formula for `partitionMeasure π`. -/
theorem partitionMeasure_eq_sum_dirac {m n : ℕ} (π : MultiDimPartition m n) :
    partitionMeasure π =
      ∑ c ∈ π.diagram.cells, ENNReal.ofReal ((n : ℝ)⁻¹) • Measure.dirac (cellPoint c) := by
  rw [partitionMeasure_def, MeasureTheory.uniformProbMeasure_def,
    MeasureTheory.finiteProbMeasure_def]
  have hcard : Fintype.card π.diagram.cells = n := by
    rw [Fintype.card_coe, ← MultidimYoungDiagram.volume_def, π.volume_eq]
  rw [hcard]
  exact Finset.sum_coe_sort π.diagram.cells
    (fun c ↦ ENNReal.ofReal ((n : ℝ)⁻¹) • Measure.dirac (cellPoint c))

/-- For `[NeZero n]`, the topological support of `partitionMeasure π` equals the finite set
`cellPoint '' π.diagram.cells`. -/
theorem support_partitionMeasure {m n : ℕ} [NeZero n] (π : MultiDimPartition m n) :
    (partitionMeasure π).support = cellPoint '' (π.diagram.cells : Set (Fin (m + 1) → ℕ)) := by
  let S : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    cellPoint '' (π.diagram.cells : Set (Fin (m + 1) → ℕ))
  ext x
  rw [Measure.mem_support_iff_forall]
  constructor
  · intro hsupp
    by_contra hxS
    have hclosed : IsClosed S := (π.diagram.cells.finite_toSet.image cellPoint).isClosed
    have hmeas : partitionMeasure π Sᶜ = 0 := by
      rw [partitionMeasure_eq_sum_dirac]
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ hclosed.isOpen_compl.measurableSet]
      exact Finset.sum_eq_zero fun c hc ↦ by
        have hmem : cellPoint c ∈ S := ⟨c, hc, rfl⟩
        simp [hmem]
    exact absurd (hsupp Sᶜ (hclosed.isOpen_compl.mem_nhds hxS)) (by simp [hmeas])
  · rintro ⟨c, hc, rfl⟩ U hU
    obtain ⟨V, hVU, hVopen, hcV⟩ := mem_nhds_iff.mp hU
    have hn_pos : (0 : ℝ) < (n : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))
    have hVpos : 0 < partitionMeasure π V := by
      rw [partitionMeasure_eq_sum_dirac]
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ hVopen.measurableSet]
      have hterm : ENNReal.ofReal ((n : ℝ)⁻¹) ≤
          ∑ c' ∈ π.diagram.cells, ENNReal.ofReal ((n : ℝ)⁻¹) * V.indicator 1 (cellPoint c') := by
        calc
          ENNReal.ofReal ((n : ℝ)⁻¹)
              = ENNReal.ofReal ((n : ℝ)⁻¹) * V.indicator 1 (cellPoint c) := by simp [hcV]
          _ ≤ ∑ c' ∈ π.diagram.cells,
                ENNReal.ofReal ((n : ℝ)⁻¹) * V.indicator 1 (cellPoint c') :=
              Finset.single_le_sum
                (f := fun c' ↦ ENNReal.ofReal ((n : ℝ)⁻¹) * V.indicator 1 (cellPoint c'))
                (fun _ _ ↦ zero_le) hc
      exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hn_pos) hterm
    exact lt_of_lt_of_le hVpos (measure_mono hVU)

/-- For `[NeZero n]`, the map `π ↦ partitionMeasure π` is injective on `MultiDimPartition m n`. -/
theorem partitionMeasure_injective (m n : ℕ) [NeZero n] :
    Function.Injective (partitionMeasure (m := m) (n := n)) := by
  intro π₁ π₂ hEq
  have hsupp := congrArg Measure.support hEq
  rw [support_partitionMeasure π₁, support_partitionMeasure π₂] at hsupp
  have hcells : (π₁.diagram.cells : Set (Fin (m + 1) → ℕ)) = π₂.diagram.cells :=
    Set.image_injective.mpr cellPoint_injective hsupp
  exact SetLike.coe_injective hcells

/-- `partitionMeasureUpper π` is the pushforward of `partitionMeasure π` under translation by the
all-ones diagonal vector `MultidimYoungDiagram.diagVec (m + 1)`. -/
theorem partitionMeasureUpper_eq_map_add_ones {m n : ℕ} (π : MultiDimPartition m n) :
    partitionMeasureUpper π =
      (partitionMeasure π).map (fun x ↦ x + MultidimYoungDiagram.diagVec (m + 1)) := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
      x + MultidimYoungDiagram.diagVec (m + 1)) :=
    (continuous_id.add continuous_const).measurable
  rw [partitionMeasureUpper_def, partitionMeasure_def, MeasureTheory.map_uniformProbMeasure _ hmeas]
  congr 1
  funext c
  ext i
  simp

/-! ### 2. Symmetry covariance and concrete figure witnesses -/

private lemma eq_fin2_vec_iff (c : Fin 2 → ℕ) (x y : ℕ) :
    c = ![x, y] ↔ c 0 = x ∧ c 1 = y := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> simp [h0, h1]

private lemma eq_fin3_vec_iff (c : Fin 3 → ℕ) (x y z : ℕ) :
    c = ![x, y, z] ↔ c 0 = x ∧ c 1 = y ∧ c 2 = z := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩; ext i; fin_cases i <;> simp [h0, h1, h2]

/-- `symmLinearIso m σ` fixes the all-ones diagonal vector
`MultidimYoungDiagram.diagVec (m + 1)`. -/
@[simp]
theorem symmLinearIso_diagVec (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) :
    symmLinearIso m σ (MultidimYoungDiagram.diagVec (m + 1)) =
      MultidimYoungDiagram.diagVec (m + 1) := by
  ext i
  simp

/-- The Euclidean Young diagram of `symmPartition σ π` equals the image of `youngDiagram π` under
`symmLinearIso m σ`. -/
theorem youngDiagram_symmPartition_eq {m n : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (π : MultiDimPartition m n) :
    youngDiagram (symmPartition σ π) = symmLinearIso m σ '' youngDiagram π := by
  ext x
  have himg : x ∈ symmLinearIso m σ '' youngDiagram π ↔
      (symmLinearIso m σ).symm x ∈ youngDiagram π :=
    ⟨fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, (symmLinearIso m σ).symm_apply_apply]; exact hy,
      fun hx ↦ ⟨(symmLinearIso m σ).symm x, hx, (symmLinearIso m σ).apply_symm_apply x⟩⟩
  rw [himg, mem_youngDiagram_iff, mem_youngDiagram_iff]
  constructor
  · rintro ⟨c, hc, hbox⟩
    refine ⟨fun i ↦ c (σ i), (mem_symmPartition_iff σ π c).mp hc, fun i ↦ ?_⟩
    simpa [symmLinearIso_symm, Equiv.Perm.inv_def] using hbox (σ i)
  · rintro ⟨c', hc', hbox⟩
    refine ⟨fun j ↦ c' (σ⁻¹ j), (mem_symmPartition_iff σ π _).mpr (by simpa using hc'),
      fun j ↦ ?_⟩
    simpa [symmLinearIso_symm, Equiv.Perm.inv_def] using hbox (σ⁻¹ j)

/-- The empirical measure of `symmPartition σ π` is the pushforward of `partitionMeasure π` under
`symmLinearIso m σ`. -/
theorem partitionMeasure_symmPartition_eq {m n : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (π : MultiDimPartition m n) :
    partitionMeasure (symmPartition σ π) = (partitionMeasure π).map (symmLinearIso m σ) := by
  have hmeas : Measurable (symmLinearIso m σ) := (symmLinearIso m σ).continuous.measurable
  rw [partitionMeasure_eq_sum_dirac, partitionMeasure_def,
    MeasureTheory.map_uniformProbMeasure _ hmeas, cells_symmPartition, Finset.sum_map,
    MeasureTheory.uniformProbMeasure_def, MeasureTheory.finiteProbMeasure_def]
  have hcard : Fintype.card π.diagram.cells = n := by
    rw [Fintype.card_coe, ← MultidimYoungDiagram.volume_def, π.volume_eq]
  rw [hcard, ← Finset.sum_coe_sort π.diagram.cells
    (fun c ↦ ENNReal.ofReal ((n : ℝ)⁻¹) •
      Measure.dirac (cellPoint ((permCellEquiv σ).toEmbedding c)))]
  refine Fintype.sum_congr _ _ fun c ↦ ?_
  have hcell : cellPoint ((permCellEquiv σ).toEmbedding c.1) =
      symmLinearIso m σ (cellPoint c.1) := by
    ext j
    simp
  rw [hcell, Function.comp_apply]

/-- A partition $\pi$ is $\sigma$-self-symmetric if and only if its Young diagram is invariant under
$T_\sigma$. -/
theorem isSelfSymmetric_iff_youngDiagram {m n : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (π : MultiDimPartition m n) :
    IsSelfSymmetric σ π ↔ youngDiagram π = symmLinearIso m σ '' youngDiagram π := by
  rw [isSelfSymmetric_def, ← youngDiagram_symmPartition_eq, (youngDiagram_injective m n).eq_iff]

/-- For `[NeZero n]`, a partition $\pi$ is $\sigma$-self-symmetric if and only if its empirical
measure $\delta_\pi$ is invariant under pushforward by $T_\sigma$. -/
theorem isSelfSymmetric_iff_partitionMeasure {m n : ℕ} [NeZero n]
    (σ : Equiv.Perm (Fin (m + 1))) (π : MultiDimPartition m n) :
    IsSelfSymmetric σ π ↔
      partitionMeasure π = (partitionMeasure π).map (symmLinearIso m σ) := by
  rw [isSelfSymmetric_def, ← partitionMeasure_symmPartition_eq,
    (partitionMeasure_injective m n).eq_iff]

/-- The $1$-dimensional partition $\pi = (4, 2) \in \mathcal{P}_1(6)$ represented in
$\mathbb{N}^2$. -/
def fig1Partition : MultiDimPartition 1 6 :=
  ofProdFinset2 {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1)} (by decide) (by decide)

/-- The cell set of `fig1Partition`. -/
@[simp]
theorem cells_fig1Partition :
    fig1Partition.diagram.cells =
      {![0, 0], ![0, 1], ![0, 2], ![0, 3], ![1, 0], ![1, 1]} := by
  ext c
  rw [MultiDimPartition.mem_cells, fig1Partition, mem_ofProdFinset2]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, ← eq_fin2_vec_iff]

/-- The reflected $1$-dimensional partition $(2, 2, 1, 1) \in \mathcal{P}_1(6)$ represented in
$\mathbb{N}^2$. -/
def fig1SymmPartition : MultiDimPartition 1 6 :=
  ofProdFinset2 {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (3, 0)} (by decide) (by decide)

/-- The cell set of `fig1SymmPartition`. -/
@[simp]
theorem cells_fig1SymmPartition :
    fig1SymmPartition.diagram.cells =
      {![0, 0], ![0, 1], ![1, 0], ![1, 1], ![2, 0], ![3, 0]} := by
  ext c
  rw [MultiDimPartition.mem_cells, fig1SymmPartition, mem_ofProdFinset2]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, ← eq_fin2_vec_iff]

/-- Swapping the two coordinates maps `fig1Partition` to `fig1SymmPartition`. -/
theorem symmPartition_fig1 :
    symmPartition (Equiv.swap 0 1) fig1Partition = fig1SymmPartition := by
  ext c
  rw [MultiDimPartition.mem_cells, MultiDimPartition.mem_cells]
  dsimp only [fig1Partition, fig1SymmPartition]
  rw [mem_symmPartition_iff, mem_ofProdFinset2, mem_ofProdFinset2]
  have h0 : Equiv.swap (0 : Fin 2) 1 0 = 1 := rfl
  have h1 : Equiv.swap (0 : Fin 2) 1 1 = 0 := rfl
  rw [h0, h1]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  tauto

/-- `fig1Partition` coincides with `oneDimPartitionEquivMultiDimPartition 6` applied to `(4, 2)`. -/
theorem fig1Partition_eq_oneDim :
    fig1Partition = oneDimPartitionEquivMultiDimPartition 6 ⟨{4, 2}, by decide, by decide⟩ := by
  apply MultiDimPartition.ext
  apply MultidimYoungDiagram.orderIsoYoungDiagram.injective
  rw [oneDimPartitionEquivMultiDimPartition_apply_diagram,
    MultidimYoungDiagram.orderIsoYoungDiagram.apply_symm_apply]
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, MultidimYoungDiagram.mem_orderIsoYoungDiagram,
    MultiDimPartition.mem_diagram]
  dsimp only [fig1Partition]
  rw [mem_ofProdFinset2, YoungDiagram.mem_cells, YoungDiagram.ofPartition,
    YoungDiagram.mem_ofRowLens]
  have hsort : ({4, 2} : Multiset ℕ).sort (· ≥ ·) = [4, 2] := by
    have hs := Multiset.pairwise_sort ({4, 2} : Multiset ℕ) (· ≥ ·)
    have hlen : (({4, 2} : Multiset ℕ).sort (· ≥ ·)).length = 2 := by simp
    have hmem4 : (4 : ℕ) ∈ ({4, 2} : Multiset ℕ).sort (· ≥ ·) := by simp
    have hmem2 : (2 : ℕ) ∈ ({4, 2} : Multiset ℕ).sort (· ≥ ·) := by simp
    generalize ({4, 2} : Multiset ℕ).sort (· ≥ ·) = w at hs hlen hmem4 hmem2 ⊢
    (rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> simp_all); omega
  simp only [hsort, List.length_cons, List.length_nil, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      exact ⟨by simp, by simp⟩
  · rintro ⟨hi, hj⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [List.getElem_cons_zero] at hj
      omega
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hj
      omega

/-- The $2$-dimensional partition $\pi \in \mathcal{P}_2(6)$ with cells
`{(0,0,0), (0,1,0), (1,0,0), (0,0,1), (0,0,2), (0,1,1)}`. -/
def fig3Partition : MultiDimPartition 2 6 :=
  ofProdFinset3 {(0, 0, 0), (0, 1, 0), (1, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 1)}
    (by decide) (by decide)

/-- The cell set of `fig3Partition`. -/
@[simp]
theorem cells_fig3Partition :
    fig3Partition.diagram.cells =
      {![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![0, 0, 1], ![0, 0, 2], ![0, 1, 1]} := by
  ext c
  rw [MultiDimPartition.mem_cells, fig3Partition, mem_ofProdFinset3]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, ← eq_fin3_vec_iff]

/-- The $\sigma$-symmetric partition of `fig3Partition` with cells
`{(0,0,0), (0,1,0), (1,0,0), (0,0,1), (0,0,2), (1,0,1)}`. -/
def fig3SymmPartition : MultiDimPartition 2 6 :=
  ofProdFinset3 {(0, 0, 0), (0, 1, 0), (1, 0, 0), (0, 0, 1), (0, 0, 2), (1, 0, 1)}
    (by decide) (by decide)

/-- The cell set of `fig3SymmPartition`. -/
@[simp]
theorem cells_fig3SymmPartition :
    fig3SymmPartition.diagram.cells =
      {![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![0, 0, 1], ![0, 0, 2], ![1, 0, 1]} := by
  ext c
  rw [MultiDimPartition.mem_cells, fig3SymmPartition, mem_ofProdFinset3]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, ← eq_fin3_vec_iff]

/-- Swapping coordinates $0$ and $1$ maps `fig3Partition` to `fig3SymmPartition`. -/
theorem symmPartition_fig3 :
    symmPartition (Equiv.swap 0 1) fig3Partition = fig3SymmPartition := by
  ext c
  rw [MultiDimPartition.mem_cells, MultiDimPartition.mem_cells]
  dsimp only [fig3Partition, fig3SymmPartition]
  rw [mem_symmPartition_iff, mem_ofProdFinset3, mem_ofProdFinset3]
  have h0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := rfl
  have h1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := rfl
  have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := rfl
  rw [h0, h1, h2]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  tauto

/-- The common support of `fig3Partition` and `fig3SymmPartition` consists of $5$ unit cells. -/
theorem card_inter_fig3_cells :
    (fig3Partition.diagram.cells ∩ fig3SymmPartition.diagram.cells).card = 5 := by
  rw [cells_fig3Partition, cells_fig3SymmPartition]
  decide

end Papers.arxiv_2310_10474
