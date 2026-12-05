module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel M. Müller, Henry W. J. Reeve,
   Timothy I. Cannings, Richard J. Samworth, "Isotonic subgroup selection", arXiv:2305.04852
   (v1), https://arxiv.org/abs/2305.04852. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04852.Auxiliary
public import Papers.arxiv_2305_04852.Defs

import PaperLib.InformationTheory.KullbackLeibler.GaussianShiftTesting
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Hypercube Lattice Partitions and Monotone Antichain Laws

This module formalizes the hypercube lattice partition and piecewise-constant Gaussian antichain
constructions from Appendix A.3 of Müller, Reeve, Cannings, and Samworth (`arXiv:2305.04852`),
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2305.04852».unitCube`, `Papers.«arxiv-2305.04852».gridCell`,
  `Papers.«arxiv-2305.04852».upperGridRegion`, `Papers.«arxiv-2305.04852».lowerGridRegion`,
  `Papers.«arxiv-2305.04852».isPartition_gridRegions`:
  unit hypercube `[0, 1]^d`, lattice cells `\mathcal{H}_{\bm{j}}^q`, upper and lower lattice
  regions `\mathcal{H}_\infty^q` and `\mathcal{H}_{-\infty}^q`, and their measurable partition of
  `\mathbb{R}^d` for any discrete grid antichain.
* `Papers.«arxiv-2305.04852».antichainRegFun`, `Papers.«arxiv-2305.04852».unitCubeUnif`,
  `Papers.«arxiv-2305.04852».gaussianKernel`, `Papers.«arxiv-2305.04852».antichainLaw`,
  `Papers.«arxiv-2305.04852».antichainLaw_mem_classMon_inter_classReg`:
  piecewise constant monotone antichain regression functions `\eta_S`, uniform hypercube marginal
  `\mathrm{Unif}([0, 1]^d)`, conditional Gaussian Markov kernel, and membership in
  `\mathcal{P}_{\mathrm{Mon}, d}(\sigma) \cap`
  `\mathcal{P}_{\mathrm{Reg}, d}(\tau, \gamma, \lambda, \theta)`.

## Source correspondence

* Appendix A.3 (`ISS.tex` lines 1455–1675):
  - Equation (`\label{def:regFuncDef}`, `antichainRegFun`).
  - Lemma 13 (`\label{lemma:partition}`, `isPartition_gridRegions`).
  - Lemma 14 (`\label{lemma:antichain_distributions_properties}`,
    `antichainLaw_mem_classMon_inter_classReg`).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_04852

noncomputable section

/-! ### Section 1: Hypercube Lattice Cells and Measurable Partition of `ℝ^d` -/

/-- Closed unit hypercube `[0, 1]^d` in `Fin d → ℝ`. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1

lemma unitCube_def (d : ℕ) :
    unitCube d = Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by rfl

@[simp]
lemma mem_unitCube_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ unitCube d ↔ ∀ l : Fin d, 0 ≤ x l ∧ x l ≤ 1 := by
  simp only [unitCube, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left]

lemma isClosed_unitCube (d : ℕ) : IsClosed (unitCube d) :=
  isClosed_set_pi fun _ _ ↦ isClosed_Icc

lemma measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  (isClosed_unitCube d).measurableSet

lemma volume_unitCube (d : ℕ) : (volume : Measure (Fin d → ℝ)) (unitCube d) = 1 := by
  rw [unitCube_def, volume_pi, Measure.pi_pi]
  simp [Real.volume_Icc]

lemma volume_real_unitCube (d : ℕ) : (volume : Measure (Fin d → ℝ)).real (unitCube d) = 1 := by
  simp [Measure.real, volume_unitCube]

/-- Half-open lattice hypercube
`\mathcal{H}_{\bm{j}}^q = \prod_{\ell=1}^d [j_\ell / q, (j_\ell + 1) / q)` indexed by `0`-based
coordinates `j : Fin d → Fin q`. -/
def gridCell (d q : ℕ) (j : Fin d → Fin q) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun l : Fin d ↦ Set.Ico ((j l : ℝ) / (q : ℝ)) (((j l : ℝ) + 1) / (q : ℝ))

lemma gridCell_def (d q : ℕ) (j : Fin d → Fin q) :
    gridCell d q j = Set.pi Set.univ
      (fun l : Fin d ↦ Set.Ico ((j l : ℝ) / (q : ℝ)) (((j l : ℝ) + 1) / (q : ℝ))) := by rfl

@[simp]
lemma mem_gridCell_iff {d q : ℕ} {j : Fin d → Fin q} {x : Fin d → ℝ} :
    x ∈ gridCell d q j ↔
      ∀ l : Fin d, (j l : ℝ) / (q : ℝ) ≤ x l ∧ x l < ((j l : ℝ) + 1) / (q : ℝ) := by
  simp only [gridCell, Set.mem_pi, Set.mem_univ, Set.mem_Ico, forall_true_left]

lemma measurableSet_gridCell (d q : ℕ) (j : Fin d → Fin q) :
    MeasurableSet (gridCell d q j) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

lemma gridCell_nonempty {d q : ℕ} (hq : 1 ≤ q) (j : Fin d → Fin q) :
    (gridCell d q j).Nonempty := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  refine ⟨fun l ↦ (j l : ℝ) / (q : ℝ), mem_gridCell_iff.mpr fun l ↦ ⟨le_rfl, ?_⟩⟩
  exact div_lt_div_of_pos_right (by linarith) hq_pos

lemma gridCell_subset_pi_Ico (d q : ℕ) (j : Fin d → Fin q) :
    gridCell d q j ⊆ Set.pi Set.univ (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1) := by
  intro x hx
  rw [mem_gridCell_iff] at hx
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Ico, forall_true_left]
  intro l
  have hlt_q : (j l).val < q := (j l).isLt
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hlt_q
  have hj1_le : ((j l : ℝ) + 1) ≤ (q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt_q
  refine ⟨le_trans (by positivity) (hx l).1, (hx l).2.trans_le ?_⟩
  rwa [div_le_one hq_pos]

lemma gridCell_subset_unitCube (d q : ℕ) (j : Fin d → Fin q) :
    gridCell d q j ⊆ unitCube d := by
  intro x hx
  have hx' := gridCell_subset_pi_Ico d q j hx
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Ico, forall_true_left] at hx'
  exact mem_unitCube_iff.mpr fun l ↦ ⟨(hx' l).1, (hx' l).2.le⟩

lemma volume_gridCell {d q : ℕ} (hq : 1 ≤ q) (j : Fin d → Fin q) :
    (volume : Measure (Fin d → ℝ)) (gridCell d q j) = ENNReal.ofReal (1 / (q : ℝ) ^ d) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [gridCell_def, volume_pi, Measure.pi_pi]
  have hterm : ∀ l : Fin d,
      (volume : Measure ℝ) (Set.Ico ((j l : ℝ) / (q : ℝ)) (((j l : ℝ) + 1) / (q : ℝ))) =
        ENNReal.ofReal (1 / (q : ℝ)) := fun l ↦ by
    rw [Real.volume_Ico]
    congr 1
    ring
  simp_rw [hterm]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (by positivity), one_div_pow]

lemma volume_real_gridCell {d q : ℕ} (hq : 1 ≤ q) (j : Fin d → Fin q) :
    (volume : Measure (Fin d → ℝ)).real (gridCell d q j) = 1 / (q : ℝ) ^ d := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [Measure.real, volume_gridCell hq j, ENNReal.toReal_ofReal (by positivity)]

lemma pairwiseDisjoint_gridCell (d q : ℕ) :
    Pairwise fun j₁ j₂ ↦ Disjoint (gridCell d q j₁) (gridCell d q j₂) := by
  intro j₁ j₂ hne
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
  rw [mem_gridCell_iff] at hx₁ hx₂
  ext l
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (j₁ l).isLt
  have h1 : (j₁ l : ℝ) < (j₂ l : ℝ) + 1 := by
    have hlt := (hx₁ l).1.trans_lt (hx₂ l).2
    rwa [div_lt_div_iff_of_pos_right hq_pos] at hlt
  have h2 : (j₂ l : ℝ) < (j₁ l : ℝ) + 1 := by
    have hlt := (hx₂ l).1.trans_lt (hx₁ l).2
    rwa [div_lt_div_iff_of_pos_right hq_pos] at hlt
  have hn1 : (j₁ l).val < (j₂ l).val + 1 := by exact_mod_cast h1
  have hn2 : (j₂ l).val < (j₁ l).val + 1 := by exact_mod_cast h2
  omega

lemma iUnion_gridCell_eq_pi_Ico {d q : ℕ} (hq : 1 ≤ q) :
    (⋃ j : Fin d → Fin q, gridCell d q j) =
      Set.pi Set.univ (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  refine Set.Subset.antisymm (Set.iUnion_subset (gridCell_subset_pi_Ico d q)) fun x hx ↦ ?_
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Ico, forall_true_left] at hx
  have hlt_q : ∀ l : Fin d, ⌊x l * (q : ℝ)⌋₊ < q := fun l ↦
    (Nat.floor_lt (mul_nonneg (hx l).1 hq_pos.le)).mpr (by nlinarith [(hx l).2])
  refine Set.mem_iUnion.mpr ⟨fun l ↦ ⟨⌊x l * (q : ℝ)⌋₊, hlt_q l⟩, mem_gridCell_iff.mpr fun l ↦ ?_⟩
  constructor
  · rw [div_le_iff₀ hq_pos]
    exact Nat.floor_le (mul_nonneg (hx l).1 hq_pos.le)
  · rw [lt_div_iff₀ hq_pos]
    exact Nat.lt_floor_add_one (x l * (q : ℝ))

/-- Upper lattice region `\mathcal{H}_\infty^q = \bigcup_{j \in W} \{x \notin \mathcal{H}_j^q :
\exists x' \in \mathcal{H}_j^q, x' \le x\}` strictly dominating at least one antichain cell. -/
def upperGridRegion (d q : ℕ) (W : Finset (Fin d → Fin q)) : Set (Fin d → ℝ) :=
  ⋃ j ∈ W, {x : Fin d → ℝ | x ∉ gridCell d q j ∧ ∃ x' ∈ gridCell d q j, x' ≤ x}

lemma upperGridRegion_def (d q : ℕ) (W : Finset (Fin d → Fin q)) :
    upperGridRegion d q W =
      ⋃ j ∈ W, {x : Fin d → ℝ | x ∉ gridCell d q j ∧ ∃ x' ∈ gridCell d q j, x' ≤ x} := by rfl

lemma mem_upperGridRegion_iff {d q : ℕ} {W : Finset (Fin d → Fin q)} {x : Fin d → ℝ} :
    x ∈ upperGridRegion d q W ↔
      ∃ j ∈ W, x ∉ gridCell d q j ∧ ∃ x' ∈ gridCell d q j, x' ≤ x := by
  simp only [upperGridRegion, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]

lemma exists_mem_gridCell_le_iff {d q : ℕ} (hq : 1 ≤ q) (j : Fin d → Fin q) (x : Fin d → ℝ) :
    (∃ x' ∈ gridCell d q j, x' ≤ x) ↔ ∀ l : Fin d, (j l : ℝ) / (q : ℝ) ≤ x l := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  constructor
  · rintro ⟨x', hx', hle⟩ l
    exact (mem_gridCell_iff.mp hx' l).1.trans (hle l)
  · intro hle
    exact ⟨fun l ↦ (j l : ℝ) / (q : ℝ),
      mem_gridCell_iff.mpr fun l ↦ ⟨le_rfl, div_lt_div_of_pos_right (by linarith) hq_pos⟩, hle⟩

lemma measurableSet_upperGridRegion (d q : ℕ) (W : Finset (Fin d → Fin q)) :
    MeasurableSet (upperGridRegion d q W) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · let _ : Unique (Fin 0 → ℝ) := inferInstance
      by_cases h0 : (default : Fin 0 → ℝ) ∈ upperGridRegion 0 0 W
      · have heq : upperGridRegion 0 0 W = Set.univ :=
          Set.eq_univ_of_forall fun x ↦ Subsingleton.elim default x ▸ h0
        rw [heq]; exact MeasurableSet.univ
      · have heq : upperGridRegion 0 0 W = ∅ :=
          Set.eq_empty_of_forall_notMem fun x hx ↦ h0 (Subsingleton.elim x default ▸ hx)
        rw [heq]; exact MeasurableSet.empty
    · have hemp : W = ∅ := Finset.eq_empty_of_forall_notMem fun j _ ↦ Fin.elim0 (j ⟨0, hd⟩)
      simp [upperGridRegion, hemp]
  · rw [upperGridRegion_def]
    refine W.measurableSet_biUnion fun j _ ↦ ?_
    have heq : {x : Fin d → ℝ | x ∉ gridCell d q j ∧ ∃ x' ∈ gridCell d q j, x' ≤ x} =
        (Set.pi Set.univ fun l : Fin d ↦ Set.Ici ((j l : ℝ) / (q : ℝ))) \ gridCell d q j := by
      ext x
      rw [Set.mem_ofPred_eq, exists_mem_gridCell_le_iff hq j x, Set.mem_sdiff]
      simp only [Set.mem_pi, Set.mem_univ, Set.mem_Ici, forall_true_left, and_comm]
    rw [heq]
    exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici).diff (measurableSet_gridCell d q j)

lemma isUpperSet_upperGridRegion {d q : ℕ} (W : Finset (Fin d → Fin q)) :
    IsUpperSet (upperGridRegion d q W) := by
  intro x y hxy hx
  obtain ⟨j, hjW, hx_not, x', hx', hx'x⟩ := mem_upperGridRegion_iff.mp hx
  refine mem_upperGridRegion_iff.mpr ⟨j, hjW, fun hy ↦ hx_not ?_, x', hx', hx'x.trans hxy⟩
  exact mem_gridCell_iff.mpr fun l ↦
    ⟨(mem_gridCell_iff.mp hx' l).1.trans (hx'x l), (hxy l).trans_lt (mem_gridCell_iff.mp hy l).2⟩

/-- Lower lattice complement region
`\mathcal{H}_{-\infty}^q = \mathbb{R}^d \setminus`
`(\bigcup_{j \in W} \mathcal{H}_j^q \cup \mathcal{H}_\infty^q)`. -/
def lowerGridRegion (d q : ℕ) (W : Finset (Fin d → Fin q)) : Set (Fin d → ℝ) :=
  Set.univ \ ((⋃ j ∈ W, gridCell d q j) ∪ upperGridRegion d q W)

lemma lowerGridRegion_def (d q : ℕ) (W : Finset (Fin d → Fin q)) :
    lowerGridRegion d q W =
      Set.univ \ ((⋃ j ∈ W, gridCell d q j) ∪ upperGridRegion d q W) := by rfl

lemma mem_lowerGridRegion_iff {d q : ℕ} {W : Finset (Fin d → Fin q)} {x : Fin d → ℝ} :
    x ∈ lowerGridRegion d q W ↔
      (∀ j ∈ W, x ∉ gridCell d q j) ∧ x ∉ upperGridRegion d q W := by
  simp [lowerGridRegion]

lemma measurableSet_lowerGridRegion (d q : ℕ) (W : Finset (Fin d → Fin q)) :
    MeasurableSet (lowerGridRegion d q W) :=
  MeasurableSet.univ.diff
    ((W.measurableSet_biUnion fun j _ ↦ measurableSet_gridCell d q j).union
      (measurableSet_upperGridRegion d q W))

/-- For any antichain `W` in `Fin d → Fin q`, every cell `gridCell d q j` (`j ∈ W`) is disjoint
from `upperGridRegion d q W`. -/
theorem disjoint_gridCell_upperGridRegion {d q : ℕ} {W : Finset (Fin d → Fin q)}
    (hW : IsAntichain (· ≤ ·) (W : Set (Fin d → Fin q))) {j : Fin d → Fin q} (hj : j ∈ W) :
    Disjoint (gridCell d q j) (upperGridRegion d q W) := by
  refine Set.disjoint_left.mpr fun x hxj hxu ↦ ?_
  obtain ⟨j', hj'W, hx_not_j', x', hx'j', hx'x⟩ := mem_upperGridRegion_iff.mp hxu
  have hne : j' ≠ j := fun h ↦ hx_not_j' (h ▸ hxj)
  refine hW hj'W hj hne fun l ↦ Fin.le_iff_val_le_val.mpr ?_
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (j l).isLt
  have hlt : (j' l : ℝ) / (q : ℝ) < ((j l : ℝ) + 1) / (q : ℝ) :=
    ((mem_gridCell_iff.mp hx'j' l).1.trans (hx'x l)).trans_lt (mem_gridCell_iff.mp hxj l).2
  rw [div_lt_div_iff_of_pos_right hq_pos] at hlt
  have hnat : (j' l).val < (j l).val + 1 := by exact_mod_cast hlt
  omega

/-- Partition property of the hypercube cells `{gridCell d q j : j ∈ W}`, `upperGridRegion d q W`,
and `lowerGridRegion d q W` across `Fin d → ℝ` for any discrete antichain `W`. -/
theorem isPartition_gridRegions {d q : ℕ} {W : Finset (Fin d → Fin q)}
    (hW : IsAntichain (· ≤ ·) (W : Set (Fin d → Fin q))) :
    (W : Set (Fin d → Fin q)).PairwiseDisjoint (gridCell d q) ∧
      (∀ j ∈ W, Disjoint (gridCell d q j) (upperGridRegion d q W)) ∧
      (∀ j ∈ W, Disjoint (gridCell d q j) (lowerGridRegion d q W)) ∧
      Disjoint (upperGridRegion d q W) (lowerGridRegion d q W) ∧
      (⋃ j ∈ W, gridCell d q j) ∪ upperGridRegion d q W ∪ lowerGridRegion d q W = Set.univ := by
  refine ⟨fun j₁ _ j₂ _ hne ↦ pairwiseDisjoint_gridCell d q hne,
    fun j hj ↦ disjoint_gridCell_upperGridRegion hW hj,
    fun j hj ↦ Set.disjoint_left.mpr fun x hxj hxl ↦ (mem_lowerGridRegion_iff.mp hxl).1 j hj hxj,
    Set.disjoint_left.mpr fun x hxu hxl ↦ (mem_lowerGridRegion_iff.mp hxl).2 hxu, ?_⟩
  rw [lowerGridRegion_def, union_sdiff_self, Set.union_univ]

/-! ### Section 2: Antichain Regression Functions, Uniform Cube Law, and Membership -/

/-- Piecewise constant regression function `\eta_S` associated with an antichain `W` and subset
`S ⊆ W`, taking values `τ + lam / q ^ γ` on `⋃ j ∈ S, gridCell d q j`, `τ + lam` on
`upperGridRegion d q W`, and `τ - lam / q ^ γ` elsewhere. -/
def antichainRegFun {d q : ℕ} (τ γ lam : ℝ)
    (W S : Finset (Fin d → Fin q)) (x : Fin d → ℝ) : ℝ := by
  classical
  exact if x ∈ ⋃ j ∈ S, gridCell d q j then τ + lam / (q : ℝ) ^ γ
    else if x ∈ upperGridRegion d q W then τ + lam
    else τ - lam / (q : ℝ) ^ γ

lemma antichainRegFun_def {d q : ℕ} (τ γ lam : ℝ)
    (W S : Finset (Fin d → Fin q)) (x : Fin d → ℝ) :
    antichainRegFun τ γ lam W S x =
      @ite ℝ (x ∈ ⋃ j ∈ S, gridCell d q j) (Classical.propDecidable _) (τ + lam / (q : ℝ) ^ γ)
        (@ite ℝ (x ∈ upperGridRegion d q W) (Classical.propDecidable _) (τ + lam)
          (τ - lam / (q : ℝ) ^ γ)) := by
  classical simp [antichainRegFun]

lemma antichainRegFun_of_mem_gridCell_of_mem {d q : ℕ} {τ γ lam : ℝ}
    {W S : Finset (Fin d → Fin q)} {j : Fin d → Fin q} {x : Fin d → ℝ}
    (hjS : j ∈ S) (hx : x ∈ gridCell d q j) :
    antichainRegFun τ γ lam W S x = τ + lam / (q : ℝ) ^ γ := by
  classical
  have hmem : x ∈ ⋃ k ∈ S, gridCell d q k := Set.mem_biUnion hjS hx
  simp [antichainRegFun, hmem]

lemma antichainRegFun_of_mem_upperGridRegion {d q : ℕ} {τ γ lam : ℝ}
    {W S : Finset (Fin d → Fin q)} {x : Fin d → ℝ}
    (hW : IsAntichain (· ≤ ·) (W : Set (Fin d → Fin q))) (hSW : S ⊆ W)
    (hx : x ∈ upperGridRegion d q W) :
    antichainRegFun τ γ lam W S x = τ + lam := by
  classical
  have hnot : x ∉ ⋃ k ∈ S, gridCell d q k := by
    intro hmem
    obtain ⟨k, hkS, hxk⟩ := Set.mem_iUnion₂.mp hmem
    exact Set.disjoint_left.mp (disjoint_gridCell_upperGridRegion hW (hSW hkS)) hxk hx
  simp [antichainRegFun, hnot, hx]

lemma antichainRegFun_of_mem_gridCell_of_notMem {d q : ℕ} {τ γ lam : ℝ}
    {W S : Finset (Fin d → Fin q)} {j : Fin d → Fin q} {x : Fin d → ℝ}
    (hW : IsAntichain (· ≤ ·) (W : Set (Fin d → Fin q)))
    (hjW : j ∈ W) (hjS : j ∉ S) (hx : x ∈ gridCell d q j) :
    antichainRegFun τ γ lam W S x = τ - lam / (q : ℝ) ^ γ := by
  classical
  have hnotS : x ∉ ⋃ k ∈ S, gridCell d q k := by
    intro hmem
    obtain ⟨k, hkS, hxk⟩ := Set.mem_iUnion₂.mp hmem
    have hkj : k ≠ j := fun h ↦ hjS (h ▸ hkS)
    exact Set.disjoint_left.mp (pairwiseDisjoint_gridCell d q hkj) hxk hx
  have hnotU : x ∉ upperGridRegion d q W :=
    Set.disjoint_left.mp (disjoint_gridCell_upperGridRegion hW hjW) hx
  simp [antichainRegFun, hnotS, hnotU]

lemma antichainRegFun_of_mem_lowerGridRegion {d q : ℕ} {τ γ lam : ℝ}
    {W S : Finset (Fin d → Fin q)} {x : Fin d → ℝ}
    (hSW : S ⊆ W) (hx : x ∈ lowerGridRegion d q W) :
    antichainRegFun τ γ lam W S x = τ - lam / (q : ℝ) ^ γ := by
  classical
  obtain ⟨hnotW, hnotU⟩ := mem_lowerGridRegion_iff.mp hx
  have hnotS : x ∉ ⋃ k ∈ S, gridCell d q k := by
    intro hmem
    obtain ⟨k, hkS, hxk⟩ := Set.mem_iUnion₂.mp hmem
    exact hnotW k (hSW hkS) hxk
  simp [antichainRegFun, hnotS, hnotU]

lemma measurable_antichainRegFun {d q : ℕ} (τ γ lam : ℝ) (W S : Finset (Fin d → Fin q)) :
    Measurable (antichainRegFun τ γ lam W S) := by
  classical
  unfold antichainRegFun
  exact Measurable.ite (S.measurableSet_biUnion fun j _ ↦ measurableSet_gridCell d q j)
    measurable_const
    (Measurable.ite (measurableSet_upperGridRegion d q W) measurable_const measurable_const)

lemma monotone_antichainRegFun {d q : ℕ} {τ γ lam : ℝ} {W S : Finset (Fin d → Fin q)}
    (hq : 1 ≤ q) (hγ : 0 ≤ γ) (hlam : 0 ≤ lam)
    (hW : IsAntichain (· ≤ ·) (W : Set (Fin d → Fin q))) (hSW : S ⊆ W) :
    Monotone (antichainRegFun τ γ lam W S) := by
  intro x₀ x₁ hx₀₁
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hrpow_ge : 1 ≤ (q : ℝ) ^ γ := Real.one_le_rpow hq1 hγ
  have hdiv_nn : 0 ≤ lam / (q : ℝ) ^ γ := div_nonneg hlam (zero_le_one.trans hrpow_ge)
  have hdiv_le : lam / (q : ℝ) ^ γ ≤ lam := div_le_self hlam hrpow_ge
  have hmin_le : ∀ z : Fin d → ℝ, τ - lam / (q : ℝ) ^ γ ≤ antichainRegFun τ γ lam W S z := by
    intro z
    classical
    unfold antichainRegFun
    split_ifs <;> linarith
  by_cases hx₀S : x₀ ∈ ⋃ j ∈ S, gridCell d q j
  · obtain ⟨j₀, hj₀S, hx₀j₀⟩ := Set.mem_iUnion₂.mp hx₀S
    rw [antichainRegFun_of_mem_gridCell_of_mem hj₀S hx₀j₀]
    by_cases hx₁j₀ : x₁ ∈ gridCell d q j₀
    · rw [antichainRegFun_of_mem_gridCell_of_mem hj₀S hx₁j₀]
    · have hx₁U : x₁ ∈ upperGridRegion d q W :=
        mem_upperGridRegion_iff.mpr ⟨j₀, hSW hj₀S, hx₁j₀, x₀, hx₀j₀, hx₀₁⟩
      rw [antichainRegFun_of_mem_upperGridRegion hW hSW hx₁U]
      linarith
  · by_cases hx₀U : x₀ ∈ upperGridRegion d q W
    · have hx₁U : x₁ ∈ upperGridRegion d q W := isUpperSet_upperGridRegion W hx₀₁ hx₀U
      rw [antichainRegFun_of_mem_upperGridRegion hW hSW hx₀U,
        antichainRegFun_of_mem_upperGridRegion hW hSW hx₁U]
    · have hx₀_eq : antichainRegFun τ γ lam W S x₀ = τ - lam / (q : ℝ) ^ γ := by
        classical simp [antichainRegFun, hx₀S, hx₀U]
      rw [hx₀_eq]
      exact hmin_le x₁

lemma superLevelSet_antichainRegFun {d q : ℕ} {τ γ lam : ℝ} {W S : Finset (Fin d → Fin q)}
    (hq : 1 ≤ q) (hlam : 0 < lam)
    (hW : IsAntichain (· ≤ ·) (W : Set (Fin d → Fin q))) (hSW : S ⊆ W) :
    superLevelSet τ (antichainRegFun τ γ lam W S) =
      (⋃ j ∈ S, gridCell d q j) ∪ upperGridRegion d q W := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hdiv_pos : 0 < lam / (q : ℝ) ^ γ := div_pos hlam (Real.rpow_pos_of_pos hq_pos γ)
  ext x
  rw [mem_superLevelSet_iff]
  by_cases hxS : x ∈ ⋃ j ∈ S, gridCell d q j
  · obtain ⟨j, hjS, hxj⟩ := Set.mem_iUnion₂.mp hxS
    rw [antichainRegFun_of_mem_gridCell_of_mem hjS hxj]
    simp only [Set.mem_union, hxS, true_or, iff_true]
    linarith
  · by_cases hxU : x ∈ upperGridRegion d q W
    · rw [antichainRegFun_of_mem_upperGridRegion hW hSW hxU]
      simp only [Set.mem_union, hxS, hxU, or_true, iff_true]
      linarith
    · have hx_eq : antichainRegFun τ γ lam W S x = τ - lam / (q : ℝ) ^ γ := by
        classical simp [antichainRegFun, hxS, hxU]
      rw [hx_eq]
      simp only [Set.mem_union, hxS, hxU, or_self, iff_false]
      linarith

/-- Uniform distribution `\mathrm{Unif}([0, 1]^d)` obtained by restricting Lebesgue measure on
`Fin d → ℝ` to `unitCube d`. -/
def unitCubeUnif (d : ℕ) : Measure (Fin d → ℝ) :=
  (volume : Measure (Fin d → ℝ)).restrict (unitCube d)

lemma unitCubeUnif_def (d : ℕ) :
    unitCubeUnif d = (volume : Measure (Fin d → ℝ)).restrict (unitCube d) := by rfl

instance instIsProbabilityMeasureUnitCubeUnif (d : ℕ) :
    IsProbabilityMeasure (unitCubeUnif d) where
  measure_univ := by
    rw [unitCubeUnif_def, Measure.restrict_apply_univ, volume_unitCube]

lemma unitCubeUnif_real_gridCell {d q : ℕ} (hq : 1 ≤ q) (j : Fin d → Fin q) :
    (unitCubeUnif d).real (gridCell d q j) = 1 / (q : ℝ) ^ d := by
  rw [unitCubeUnif_def, Measure.real, Measure.restrict_apply (measurableSet_gridCell d q j),
    Set.inter_eq_left.mpr (gridCell_subset_unitCube d q j), ← Measure.real,
    volume_real_gridCell hq j]

lemma unitCubeUnif_real_closedBall_bounds {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ unitCube d)
    {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    r ^ d ≤ (unitCubeUnif d).real (Metric.closedBall x r) ∧
      (unitCubeUnif d).real (Metric.closedBall x r) ≤ (2 * r) ^ d := by
  rw [mem_unitCube_iff] at hx
  have hbox : Metric.closedBall x r ∩ unitCube d =
      Set.pi Set.univ (fun l : Fin d ↦ Set.Icc (max (x l - r) 0) (min (x l + r) 1)) := by
    ext y
    rw [Set.mem_inter_iff, ← supClosedBall_def, mem_supClosedBall_iff hr.1.le, mem_unitCube_iff]
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left, max_le_iff, le_min_iff,
      abs_sub_le_iff]
    exact ⟨fun ⟨h1, h2⟩ l ↦
        ⟨⟨by linarith [(h1 l).2], (h2 l).1⟩, ⟨by linarith [(h1 l).1], (h2 l).2⟩⟩,
      fun h ↦ ⟨fun l ↦ ⟨by linarith [(h l).2.1], by linarith [(h l).1.1]⟩,
        fun l ↦ ⟨(h l).1.2, (h l).2.2⟩⟩⟩
  have hlen : ∀ l : Fin d,
      r ≤ min (x l + r) 1 - max (x l - r) 0 ∧ min (x l + r) 1 - max (x l - r) 0 ≤ 2 * r := by
    intro l
    obtain ⟨hx0, hx1⟩ := hx l
    obtain ⟨hr0, hr1⟩ := hr
    rcases le_total (x l + r) 1 with hmin | hmin <;>
      rcases le_total (x l - r) 0 with hmax | hmax <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hmin, hmax] <;>
      exact ⟨by linarith, by linarith⟩
  have hvol : (unitCubeUnif d).real (Metric.closedBall x r) =
      ∏ l : Fin d, (min (x l + r) 1 - max (x l - r) 0) := by
    rw [unitCubeUnif_def, Measure.real,
      Measure.restrict_apply Metric.isClosed_closedBall.measurableSet,
      hbox, volume_pi, Measure.pi_pi]
    simp_rw [Real.volume_Icc]
    rw [← ENNReal.ofReal_prod_of_nonneg fun l _ ↦ hr.1.le.trans (hlen l).1,
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun l _ ↦ hr.1.le.trans (hlen l).1)]
  rw [hvol]
  constructor
  · calc r ^ d = ∏ _l : Fin d, r := by simp
      _ ≤ ∏ l : Fin d, (min (x l + r) 1 - max (x l - r) 0) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hr.1.le) (fun l _ ↦ (hlen l).1)
  · calc ∏ l : Fin d, (min (x l + r) 1 - max (x l - r) 0)
        ≤ ∏ _l : Fin d, (2 * r) :=
          Finset.prod_le_prod₀ (fun l _ ↦ hr.1.le.trans (hlen l).1) (fun l _ ↦ (hlen l).2)
      _ = (2 * r) ^ d := by simp

@[simp]
lemma support_unitCubeUnif (d : ℕ) : (unitCubeUnif d).support = unitCube d := by
  refine Set.Subset.antisymm ?_ ?_
  · refine Measure.support_subset_of_isClosed (isClosed_unitCube d) ?_
    rw [mem_ae_iff, unitCubeUnif_def, Measure.restrict_apply (measurableSet_unitCube d).compl,
      Set.compl_inter_self, measure_empty]
  · intro x hx
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    let r : ℝ := min (ε / 2) 1
    have hr_pos : 0 < r := lt_min (by positivity) zero_lt_one
    have hr_mem : r ∈ Set.Ioc (0 : ℝ) 1 := ⟨hr_pos, min_le_right _ _⟩
    have hsub : Metric.closedBall x r ⊆ U :=
      (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (by linarith))).trans hball
    have hpos_real : 0 < (unitCubeUnif d).real (Metric.closedBall x r) :=
      (pow_pos hr_pos d).trans_le (unitCubeUnif_real_closedBall_bounds hx hr_mem).1
    have hpos_meas : 0 < unitCubeUnif d (Metric.closedBall x r) := by
      by_contra h0
      have hz : unitCubeUnif d (Metric.closedBall x r) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
      simp [Measure.real, hz] at hpos_real
    exact hpos_meas.trans_le (measure_mono hsub)

/-- Conditional Gaussian Markov kernel `x ↦ N(η x, σ^2)` when `η` is Borel measurable, defaulting
to `N(0, σ^2)` otherwise so that `IsMarkovKernel` holds unconditionally. -/
def gaussianKernel {d : ℕ} (η : (Fin d → ℝ) → ℝ) (σ : ℝ) :
    Kernel (Fin d → ℝ) ℝ := by
  classical
  exact if hη : Measurable η then
    { toFun := fun x ↦ gaussianReal (η x) (.mk (σ ^ 2) (sq_nonneg σ))
      measurable' := ProbabilityTheory.measurable_gaussianReal.comp (hη.prodMk measurable_const) }
  else Kernel.const (Fin d → ℝ) (gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ)))

lemma gaussianKernel_def {d : ℕ} (η : (Fin d → ℝ) → ℝ) (σ : ℝ) :
    gaussianKernel η σ =
      @dite (Kernel (Fin d → ℝ) ℝ) (Measurable η) (Classical.propDecidable _)
        (fun hη ↦
          { toFun := fun x ↦ gaussianReal (η x) (.mk (σ ^ 2) (sq_nonneg σ))
            measurable' :=
              ProbabilityTheory.measurable_gaussianReal.comp (hη.prodMk measurable_const) })
        (fun _ ↦ Kernel.const (Fin d → ℝ) (gaussianReal 0 (.mk (σ ^ 2) (sq_nonneg σ)))) := by
  classical rfl

lemma gaussianKernel_apply {d : ℕ} {η : (Fin d → ℝ) → ℝ} (hη : Measurable η) (σ : ℝ)
    (x : Fin d → ℝ) :
    gaussianKernel η σ x = gaussianReal (η x) (.mk (σ ^ 2) (sq_nonneg σ)) := by
  classical
  unfold gaussianKernel
  split_ifs
  rfl

instance instIsMarkovKernelGaussianKernel {d : ℕ} (η : (Fin d → ℝ) → ℝ) (σ : ℝ) :
    IsMarkovKernel (gaussianKernel η σ) := by
  classical
  refine ⟨fun x ↦ ?_⟩
  by_cases hη : Measurable η
  · rw [gaussianKernel_apply hη σ x]; infer_instance
  · unfold gaussianKernel
    split_ifs
    rw [Kernel.const_apply]
    infer_instance

private lemma hasSubgaussianMGF_sub_mean_gaussianReal (μ σ : ℝ) :
    HasSubgaussianMGF (fun y : ℝ ↦ y - μ) (.mk (σ ^ 2) (sq_nonneg σ))
      (gaussianReal μ (.mk (σ ^ 2) (sq_nonneg σ))) := by
  set v : ℝ≥0 := .mk (σ ^ 2) (sq_nonneg σ)
  have hlaw : HasLaw (fun y : ℝ ↦ y - μ) (gaussianReal 0 v) (gaussianReal μ v) := by
    simpa [sub_self] using
      (gaussianReal_sub_const (X := id) (μ := μ) (v := v) ⟨measurable_id.aemeasurable, by simp⟩ μ)
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [← mgf_pos_iff, mgf_gaussianReal hlaw t]
    exact Real.exp_pos _
  · rw [mgf_gaussianReal hlaw t]
    simp

/-- Covariate-response distribution `P_S` with uniform covariate marginal `unitCubeUnif d` and
conditional Gaussian response `Y | X = x ~ N(antichainRegFun τ γ lam W S x, σ^2)`. -/
def antichainLaw (d q : ℕ) (σ τ γ lam : ℝ)
    (W S : Finset (Fin d → Fin q)) : CovariateResponseLaw d where
  marginal := unitCubeUnif d
  cond := gaussianKernel (antichainRegFun τ γ lam W S) σ

lemma antichainLaw_def (d q : ℕ) (σ τ γ lam : ℝ) (W S : Finset (Fin d → Fin q)) :
    antichainLaw d q σ τ γ lam W S =
      ⟨unitCubeUnif d, gaussianKernel (antichainRegFun τ γ lam W S) σ⟩ := by rfl

@[simp]
lemma antichainLaw_marginal (d q : ℕ) (σ τ γ lam : ℝ) (W S : Finset (Fin d → Fin q)) :
    (antichainLaw d q σ τ γ lam W S).marginal = unitCubeUnif d := by rfl

@[simp]
lemma antichainLaw_cond_apply (d q : ℕ) (σ τ γ lam : ℝ) (W S : Finset (Fin d → Fin q))
    (x : Fin d → ℝ) :
    (antichainLaw d q σ τ γ lam W S).cond x =
      gaussianReal (antichainRegFun τ γ lam W S x) (.mk (σ ^ 2) (sq_nonneg σ)) :=
  gaussianKernel_apply (measurable_antichainRegFun τ γ lam W S) σ x

@[simp]
lemma antichainLaw_regFun (d q : ℕ) (σ τ γ lam : ℝ) (W S : Finset (Fin d → Fin q)) :
    (antichainLaw d q σ τ γ lam W S).regFun = antichainRegFun τ γ lam W S := by
  ext x
  rw [CovariateResponseLaw.regFun_def, antichainLaw_cond_apply, integral_id_gaussianReal]

lemma isJointProbLaw_antichainLaw (d q : ℕ) (σ τ γ lam : ℝ) (W S : Finset (Fin d → Fin q)) :
    IsJointProbLaw (antichainLaw d q σ τ γ lam W S) :=
  (isJointProbLaw_def _).mpr
    ⟨by rw [antichainLaw_marginal]; infer_instance,
      by rw [antichainLaw_def]; infer_instance⟩

private lemma nonempty_closedBall_inter_superLevelSet_antichainRegFun
    {d q : ℕ} {τ γ lam : ℝ} {W S : Finset (Fin d → Fin q)}
    (hd : 1 ≤ d) (hq : 1 ≤ q) (hγ : 0 < γ) (hlam : 0 < lam)
    (hW : IsAntichain (· ≤ ·) (W : Set (Fin d → Fin q))) (hSW : S ⊆ W)
    {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ superLevelSet τ (antichainRegFun τ γ lam W S))
    {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    (Metric.closedBall x₀ r ∩
      superLevelSet (τ + lam * r ^ γ) (antichainRegFun τ γ lam W S)).Nonempty := by
  rw [superLevelSet_antichainRegFun hq hlam hW hSW] at hx₀
  have hr_pow_le1 : r ^ γ ≤ 1 := (Real.rpow_le_rpow hr.1.le hr.2 hγ.le).trans_eq (Real.one_rpow γ)
  rcases hx₀ with hx₀S | hx₀U
  · obtain ⟨j₀, hj₀S, hx₀j₀⟩ := Set.mem_iUnion₂.mp hx₀S
    rcases le_or_gt r (1 / (q : ℝ)) with hrq | hrq
    · refine ⟨x₀, Metric.mem_closedBall_self hr.1.le, mem_superLevelSet_iff.mpr ?_⟩
      rw [antichainRegFun_of_mem_gridCell_of_mem hj₀S hx₀j₀]
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have hr_pow_le : r ^ γ ≤ 1 / (q : ℝ) ^ γ := by
        refine (Real.rpow_le_rpow hr.1.le hrq hγ.le).trans_eq ?_
        rw [one_div, Real.inv_rpow hq_pos.le, one_div]
      have hmul := mul_le_mul_of_nonneg_left hr_pow_le hlam.le
      rw [mul_one_div] at hmul
      linarith
    · let x₁ : Fin d → ℝ := fun l ↦ x₀ l + r
      have hx₁_ball : x₁ ∈ Metric.closedBall x₀ r := by
        rw [← supClosedBall_def, mem_supClosedBall_iff hr.1.le]
        intro l
        simp [x₁, abs_of_pos hr.1]
      have hx₁_not : x₁ ∉ gridCell d q j₀ := by
        intro hx₁j₀
        let l₀ : Fin d := ⟨0, by omega⟩
        have hlo := (mem_gridCell_iff.mp hx₀j₀ l₀).1
        have hhi := (mem_gridCell_iff.mp hx₁j₀ l₀).2
        have hadd : ((j₀ l₀ : ℝ) + 1) / (q : ℝ) = (j₀ l₀ : ℝ) / (q : ℝ) + 1 / (q : ℝ) := by ring
        dsimp [x₁] at hhi
        linarith
      have hx₁U : x₁ ∈ upperGridRegion d q W :=
        mem_upperGridRegion_iff.mpr
          ⟨j₀, hSW hj₀S, hx₁_not, x₀, hx₀j₀, fun l ↦ by dsimp [x₁]; linarith [hr.1]⟩
      refine ⟨x₁, hx₁_ball, mem_superLevelSet_iff.mpr ?_⟩
      rw [antichainRegFun_of_mem_upperGridRegion hW hSW hx₁U]
      nlinarith
  · refine ⟨x₀, Metric.mem_closedBall_self hr.1.le, mem_superLevelSet_iff.mpr ?_⟩
    rw [antichainRegFun_of_mem_upperGridRegion hW hSW hx₀U]
    nlinarith

/-- For any `d, q ≥ 1`, `γ, lam > 0`, `θ > 1`, antichain `W` in `Fin d → Fin q`, and `S ⊆ W`,
the uniform-marginal Gaussian antichain law `antichainLaw d q σ τ γ lam W S` belongs to
`classMon d σ ∩ classReg d τ γ lam θ`. -/
theorem antichainLaw_mem_classMon_inter_classReg
    {d q : ℕ} (σ τ : ℝ) {γ lam θ : ℝ} {W S : Finset (Fin d → Fin q)}
    (hd : 1 ≤ d) (hq : 1 ≤ q) (hγ : 0 < γ) (hlam : 0 < lam) (hθ : 1 < θ)
    (hW : IsAntichain (· ≤ ·) (W : Set (Fin d → Fin q))) (hSW : S ⊆ W) :
    antichainLaw d q σ τ γ lam W S ∈ classMon d σ ∩ classReg d τ γ lam θ := by
  refine ⟨mem_classMon_iff.mpr ⟨isJointProbLaw_antichainLaw d q σ τ γ lam W S, ?_, ?_⟩,
    mem_classReg_iff.mpr ⟨isJointProbLaw_antichainLaw d q σ τ γ lam W S, ?_, ?_⟩⟩
  · rw [antichainLaw_regFun]
    exact monotone_antichainRegFun hq hγ.le hlam.le hW hSW
  · intro x
    rw [antichainLaw_regFun, antichainLaw_cond_apply]
    exact hasSubgaussianMGF_sub_mean_gaussianReal _ σ
  · intro x hx r hr
    have hr0 : 0 < r := hr.1
    have hcube : x ∈ unitCube d := by
      have hs := hx.2
      rwa [antichainLaw_marginal, support_unitCubeUnif] at hs
    obtain ⟨hlo, hhi⟩ := unitCubeUnif_real_closedBall_bounds hcube hr
    rw [antichainLaw_marginal]
    have hθ_inv : θ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hθ.le
    refine ⟨(mul_le_of_le_one_left (pow_nonneg hr0.le d) hθ_inv).trans hlo,
      hhi.trans (le_mul_of_one_le_left (pow_nonneg (by positivity) d) hθ.le)⟩
  · intro x hx r hr
    have hx_sup : x ∈ superLevelSet τ (antichainRegFun τ γ lam W S) := by
      simpa [antichainLaw_regFun] using hx.1
    simpa [antichainLaw_regFun] using
      nonempty_closedBall_inter_superLevelSet_antichainRegFun hd hq hγ hlam hW hSW hx_sup hr

end

end Papers.arxiv_2305_04852
