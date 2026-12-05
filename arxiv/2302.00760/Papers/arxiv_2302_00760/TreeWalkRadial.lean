module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Angel, Jacob Richey, Yinon Spinka,
   Amir Yehudayoff, "Random walks on regular trees can not be slowed down", arXiv:2302.00760,
   https://arxiv.org/abs/2302.00760, DOI: https://doi.org/10.1214/24-ejp1109. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_00760/README.md.
-/

public import Papers.arxiv_2302_00760.NNWalkBasics

import PaperLib.Probability.TreeHeatKernel.Boundary
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Radial Depth Processes, Speed Concentration, and Tree Lifts on Regular Trees

Establishes the reflected 1D radial depth coupling for lazy, $\gamma$-lazy, and simple random
walks on locally finite $d$-regular trees, exponential Chernoff tail bounds for the speed
$\frac{(1 - \gamma)(d - 2)}{d}$ when $d \ge 3$ and $\gamma < 1$, and a general measure-preserving
lift from coupled nearest-neighbor walks on $\mathbb{Z}$ to coupled random walks on any
locally finite $d$-regular tree.

## Main declarations

* `Papers.arxiv_2302_00760.gammaLazyStep_zero_eq_simpleStep`,
  `Papers.arxiv_2302_00760.gammaLazyStep_inv_succ_eq_lazyStep`.
* `Papers.arxiv_2302_00760.radialStepPMF`, `Papers.arxiv_2302_00760.depthKernel`,
  `Papers.arxiv_2302_00760.reflectDepth`.
* `Papers.arxiv_2302_00760.map_gammaLazyStep_dist`,
  `Papers.arxiv_2302_00760.map_gammaLazyWalkMeasure_dist`,
  `Papers.arxiv_2302_00760.infinitePi_radialStep_map_reflectDepth`.
* `Papers.arxiv_2302_00760.gammaLazyWalkMeasure_dist_lt_exp_tail`,
  `Papers.arxiv_2302_00760.gammaLazyWalkMeasure_ae_liminf_ge`.
* `Papers.arxiv_2302_00760.lift_nnWalk_coupling_to_tree`.

## Source correspondence

* `permuted-RW-20.tex`:
  * Section 3 (lines 556–565) and Remark (lines 568–580).
  * Section 4 (lines 687–688).
  * Section 5.2 (lines 762, 814–818).

## Formalization Notes

None.
-/

public section

open scoped ENNReal BigOperators ProbabilityTheory Topology
open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph

namespace Papers.arxiv_2302_00760

section KernelIdentities

private lemma gammaLazyStep_zero_eq_simpleStep {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [T.LocallyFinite] (hdeg : ∀ v, 0 < T.degree v) (v : V) :
    gammaLazyStep T hdeg 0 le_rfl zero_le_one v = simpleStep T hdeg v := by
  ext u
  rw [gammaLazyStep_apply, simpleStep_apply]
  by_cases huv : u = v
  · subst u; simp [mem_openNhd_iff]
  · simp [huv]

theorem gammaLazyWalkMeasure_zero_eq_simpleWalkMeasure {V : Type*} [DecidableEq V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V)
    [T.LocallyFinite] (hdeg : ∀ v, 0 < T.degree v) (v₀ : V) :
    gammaLazyWalkMeasure T hdeg 0 le_rfl zero_le_one v₀ =
      simpleWalkMeasure T hdeg v₀ := by
  rw [gammaLazyWalkMeasure_def, simpleWalkMeasure_def]
  congr 1; funext _ v; exact gammaLazyStep_zero_eq_simpleStep T hdeg v

theorem permutedGammaLazyWalkMeasure_zero_eq_permutedSimpleWalkMeasure {V : Type*} [DecidableEq V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V)
    [T.LocallyFinite] (hdeg : ∀ v, 0 < T.degree v) (π : ℕ → Equiv.Perm V) (v₀ : V) :
    permutedGammaLazyWalkMeasure T hdeg 0 le_rfl zero_le_one π v₀ =
      permutedSimpleWalkMeasure T hdeg π v₀ := by
  rw [permutedGammaLazyWalkMeasure_def, permutedSimpleWalkMeasure_def]
  congr 1; funext t v
  exact congrArg (permutePMF (π (t + 1))) (gammaLazyStep_zero_eq_simpleStep T hdeg v)

private lemma gammaLazyStep_inv_succ_eq_lazyStep {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [T.LocallyFinite] {d : ℕ} (hd : 1 ≤ d) (hReg : T.IsRegularOfDegree d) (v : V) :
    gammaLazyStep T (deg_pos_of_regular T hd hReg) (1 / ((d : ℝ) + 1)) (by positivity)
      (div_le_one_of_le₀ (by linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]) (by positivity)) v =
      lazyStep T v := by
  have hd1_pos : (0 : ℝ) < d + 1 := by positivity
  ext u
  rw [gammaLazyStep_apply, lazyStep_apply, card_closedNhd_of_regular T hReg v, hReg v]
  by_cases huv : u = v
  · subst u
    simp only [↓reduceIte, self_mem_closedNhd, one_div]
    rw [ENNReal.ofReal_inv_of_pos hd1_pos, ENNReal.ofReal_add (Nat.cast_nonneg d) zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one, ← Nat.cast_one (R := ℝ≥0∞), ← Nat.cast_add]
  · by_cases hadj : T.Adj v u
    · have hu_open : u ∈ openNhd T v := (mem_openNhd_iff T).mpr hadj
      have hu_closed : u ∈ closedNhd T v := (mem_closedNhd_iff T).mpr (Or.inr hadj)
      simp only [huv, ↓reduceIte, hu_open, hu_closed]
      have hsub : 1 - 1 / ((d : ℝ) + 1) = (d : ℝ) / ((d : ℝ) + 1) := by
        field_simp [hd1_pos.ne']; ring
      rw [hsub, ENNReal.ofReal_div_of_pos hd1_pos, ENNReal.ofReal_natCast, div_eq_mul_inv,
        mul_right_comm, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega))
          (ENNReal.natCast_ne_top d), one_mul,
        ENNReal.ofReal_add (Nat.cast_nonneg d) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one, ← Nat.cast_one (R := ℝ≥0∞), ← Nat.cast_add]
    · have hu_nopen : u ∉ openNhd T v := by rwa [mem_openNhd_iff]
      have hu_nclosed : u ∉ closedNhd T v := by
        rw [mem_closedNhd_iff]; push Not; exact ⟨huv, hadj⟩
      simp [huv, hu_nopen, hu_nclosed]

theorem gammaLazyWalkMeasure_inv_succ_eq_lazyWalkMeasure {V : Type*} [DecidableEq V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V)
    [T.LocallyFinite] {d : ℕ} (hd : 1 ≤ d) (hReg : T.IsRegularOfDegree d) (v₀ : V) :
    gammaLazyWalkMeasure T (deg_pos_of_regular T hd hReg) (1 / ((d : ℝ) + 1)) (by positivity)
      (div_le_one_of_le₀ (by linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]) (by positivity))
      v₀ = lazyWalkMeasure T v₀ := by
  rw [gammaLazyWalkMeasure_def, lazyWalkMeasure_def]
  congr 1; funext _ v
  exact gammaLazyStep_inv_succ_eq_lazyStep T hd hReg v

theorem permutedGammaLazyWalkMeasure_inv_succ_eq_permutedLazyWalkMeasure {V : Type*} [DecidableEq V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V)
    [T.LocallyFinite] {d : ℕ} (hd : 1 ≤ d) (hReg : T.IsRegularOfDegree d)
    (π : ℕ → Equiv.Perm V) (v₀ : V) :
    permutedGammaLazyWalkMeasure T (deg_pos_of_regular T hd hReg) (1 / ((d : ℝ) + 1))
      (by positivity)
      (div_le_one_of_le₀ (by linarith [show (1 : ℝ) ≤ d by exact_mod_cast hd]) (by positivity))
      π v₀ = permutedLazyWalkMeasure T π v₀ := by
  rw [permutedGammaLazyWalkMeasure_def, permutedLazyWalkMeasure_def]
  congr 1; funext t v
  exact congrArg (permutePMF (π (t + 1))) (gammaLazyStep_inv_succ_eq_lazyStep T hd hReg v)

end KernelIdentities

section RadialStepAndReflectedDepth

theorem radialStep_probs_nonneg_and_sum {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) :
    0 ≤ (1 - γ) / (d : ℝ) ∧ 0 ≤ γ ∧ 0 ≤ (1 - γ) * ((d : ℝ) - 1) / (d : ℝ) ∧
      (1 - γ) / (d : ℝ) + γ + (1 - γ) * ((d : ℝ) - 1) / (d : ℝ) = 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ d))
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  refine ⟨div_nonneg h1γ hd_pos.le, hγ0, div_nonneg (mul_nonneg h1γ hd1) hd_pos.le, ?_⟩
  field_simp [hd_pos.ne']; ring

/-- Single-step biased increment PMF on `ℤ` corresponding to the outward drift on a `d`-regular
tree for a `γ`-lazy random walk: `-1` with prob `(1 - γ)/d`, `0` with prob `γ`, `+1` with prob
`(1 - γ)(d - 1)/d`. -/
noncomputable def radialStepPMF (d : ℕ) (hd : 2 ≤ d) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    PMF ℤ :=
  nnStepPMF ((1 - γ) / d) γ ((1 - γ) * (d - 1) / d)
    (radialStep_probs_nonneg_and_sum hd hγ0 hγ1).1 hγ0
    (radialStep_probs_nonneg_and_sum hd hγ0 hγ1).2.2.1
    (radialStep_probs_nonneg_and_sum hd hγ0 hγ1).2.2.2

/-- Reflected radial depth Markov transition kernel on `ℕ` for a `γ`-lazy walk on a `d`-regular
tree. -/
noncomputable def depthKernel (d : ℕ) (hd : 2 ≤ d) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (k : ℕ) : PMF ℕ :=
  (radialStepPMF d hd γ hγ0 hγ1).map (fun z : ℤ ↦ ((k : ℤ) + z).natAbs)

private lemma depthKernel_apply_cases (d : ℕ) (hd : 2 ≤ d) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (k n : ℕ) :
    depthKernel d hd γ hγ0 hγ1 k n =
      if k = 0 then
        if n = 0 then ENNReal.ofReal γ
        else if n = 1 then ENNReal.ofReal (1 - γ) else 0
      else
        if n = k - 1 then ENNReal.ofReal ((1 - γ) / d)
        else if n = k then ENNReal.ofReal γ
        else if n = k + 1 then ENNReal.ofReal ((1 - γ) * (d - 1) / d) else 0 := by
  classical
  rw [depthKernel, PMF.map_apply]
  have hsum3 : ∀ f : ℤ → ℝ≥0∞, (∀ z ∉ ({-1, 0, 1} : Finset ℤ), f z = 0) →
      ∑' z : ℤ, f z = f (-1) + f 0 + f 1 := fun f hf ↦ by
    rw [tsum_eq_sum (s := ({-1, 0, 1} : Finset ℤ)) hf,
      Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
      Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton]
    ring
  rw [hsum3 _ fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    simp [radialStepPMF, hz]]
  simp only [radialStepPMF, nnStepPMF_apply]
  have hn1 : ((-1 : ℤ) ≠ 0) ∧ ((-1 : ℤ) ≠ 1) ∧ ((0 : ℤ) ≠ -1) ∧ ((0 : ℤ) ≠ 1) ∧
      ((1 : ℤ) ≠ -1) ∧ ((1 : ℤ) ≠ 0) := by decide
  simp only [hn1, ↓reduceIte]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  by_cases hk0 : k = 0
  · subst k; simp only [↓reduceIte, Nat.cast_zero, zero_add]
    have ha : (-1 : ℤ).natAbs = 1 := rfl
    have hb : (0 : ℤ).natAbs = 0 := rfl
    have hc : (1 : ℤ).natAbs = 1 := rfl
    rw [ha, hb, hc]
    rcases n with _ | _ | n
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero]
      rw [← ENNReal.ofReal_add (radialStep_probs_nonneg_and_sum hd hγ0 hγ1).1
        (radialStep_probs_nonneg_and_sum hd hγ0 hγ1).2.2.1]
      congr 1; field_simp [hd_pos.ne']; ring
    · simp
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have ha : ((k : ℤ) + (-1 : ℤ)).natAbs = k - 1 := by omega
    have hb : ((k : ℤ) + (0 : ℤ)).natAbs = k := by omega
    have hc : ((k : ℤ) + (1 : ℤ)).natAbs = k + 1 := by omega
    have h12 : k - 1 ≠ k := by omega
    have h13 : k - 1 ≠ k + 1 := by omega
    have h23 : k ≠ k + 1 := by omega
    simp only [hk0, ↓reduceIte, ha, hb, hc]
    by_cases h1 : n = k - 1
    · simp [h1, h12, h13]
    · by_cases h2 : n = k
      · simp [h2, h12.symm]
      · by_cases h3 : n = k + 1
        · simp [h3, h13.symm]
        · simp [h1, h2, h3]

private lemma card_childrenFinset_root_regular {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    {d : ℕ} (hTree : T.IsTree) (hReg : T.IsRegularOfDegree d) (v₀ : V) :
    (hTree.childrenFinset v₀ v₀).card = d := by
  have hch : hTree.childrenFinset v₀ v₀ = T.neighborFinset v₀ := by
    ext w; simp [hTree.mem_childrenFinset_iff, hTree.isChild_def]
  rw [hch, T.card_neighborFinset_eq_degree, hReg v₀]

private lemma card_childrenFinset_ne_regular {V : Type*} {T : SimpleGraph V} [T.LocallyFinite]
    {d : ℕ} (hTree : T.IsTree) (hReg : T.IsRegularOfDegree d) {v₀ v : V} (hv : v ≠ v₀) :
    (hTree.childrenFinset v₀ v).card = d - 1 := by
  classical
  have hdeg := (T.card_neighborFinset_eq_degree v).trans (hReg v)
  have hpar : hTree.treeParent v₀ v ∉ hTree.childrenFinset v₀ v := fun hc ↦ by
    have h1 := (hTree.isChild_treeParent hv).vertexLength_eq
    have h2 := (hTree.mem_childrenFinset_iff.mp hc).vertexLength_eq
    omega
  have hu : T.neighborFinset v = insert (hTree.treeParent v₀ v) (hTree.childrenFinset v₀ v) := by
    ext w; simp only [mem_neighborFinset, Finset.mem_insert, hTree.mem_childrenFinset_iff]
    exact ⟨fun ha ↦ ((hTree.adj_iff_isChild_or_isChild (o := v₀)).mp ha).elim Or.inr
      fun hp ↦ Or.inl (hTree.isAncestor_treeParent_of_isChild hp).symm,
      fun h ↦ h.elim (fun h' ↦ h' ▸ (hTree.adj_treeParent hv).symm) IsTree.IsChild.adj⟩
  rw [hu, Finset.card_insert_of_notMem hpar] at hdeg; omega

theorem map_gammaLazyStep_dist {V : Type*} [DecidableEq V] (T : SimpleGraph V) [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (v₀ v : V) :
    (gammaLazyStep T (deg_pos_of_regular T (by omega) hReg) γ hγ0 hγ1 v).map
        (fun u ↦ T.dist v₀ u) =
      depthKernel d hd γ hγ0 hγ1 (T.dist v₀ v) := by
  let hdeg := deg_pos_of_regular T (by omega) hReg
  ext n
  rw [PMF.map_apply, depthKernel_apply_cases, tsum_eq_sum (s := closedNhd T v) (fun u hu ↦ by
    rw [gammaLazyStep_apply]
    have h1 : u ≠ v := fun h ↦ hu (h ▸ self_mem_closedNhd T v)
    have h2 : u ∉ openNhd T v := fun h ↦ hu (by
      rw [mem_closedNhd_iff]; rw [mem_openNhd_iff] at h; exact Or.inr h)
    simp [h1, h2])]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_enn : (T.degree v : ℝ≥0∞) = (d : ℝ≥0∞) := by rw [hReg v]
  by_cases hv : v = v₀
  · subst v
    rw [T.dist_self]
    simp only [↓reduceIte, closedNhd_def, Finset.sum_insert (T.notMem_neighborFinset_self v₀)]
    have hnb_const : (∑ _u ∈ T.neighborFinset v₀,
        if n = 1 then ENNReal.ofReal (1 - γ) * (d : ℝ≥0∞)⁻¹ else 0) =
        (d : ℝ≥0∞) * (if n = 1 then ENNReal.ofReal (1 - γ) * (d : ℝ≥0∞)⁻¹ else 0) := by
      rw [Finset.sum_const, T.card_neighborFinset_eq_degree, hReg v₀, nsmul_eq_mul]
    refine (congrArg (_ + ·) ((Finset.sum_congr rfl fun u hu ↦ ?_).trans hnb_const)).trans ?_
    · have hne : u ≠ v₀ := fun h ↦ T.notMem_neighborFinset_self v₀ (h ▸ hu)
      have hadj : T.Adj v₀ u := (T.mem_neighborFinset v₀ u).mp hu
      have hu_open : u ∈ openNhd T v₀ := (mem_openNhd_iff T).mpr hadj
      rw [T.dist_eq_one_iff_adj.mpr hadj, gammaLazyStep_apply, hd_enn]
      by_cases hn : n = 1 <;> simp [hn, hne, hu_open]
    · rcases n with _ | _ | n
      · simp [gammaLazyStep_apply]
      · simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, T.dist_self,
          mul_comm (d : ℝ≥0∞), mul_assoc,
          ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top d),
          mul_one]
      · simp
  · have hk0 : T.dist v₀ v ≠ 0 := (hTree.connected.pos_dist_of_ne (Ne.symm hv)).ne'
    have hdist_pos : 1 ≤ T.dist v₀ v := Nat.one_le_iff_ne_zero.mpr hk0
    simp only [hk0, ↓reduceIte]
    let p := hTree.treeParent v₀ v
    have hp_child : hTree.IsChild v₀ p v := hTree.isChild_treeParent hv
    have hp_dist : T.dist v₀ p = T.dist v₀ v - 1 := by
      have h1 := hTree.vertexLength_treeParent_add_one hv
      dsimp only [p]
      rw [vertexLength_def, vertexLength_def] at h1; omega
    have hnb_eq : T.neighborFinset v = insert p (hTree.childrenFinset v₀ v) := by
      ext w; simp only [mem_neighborFinset, Finset.mem_insert, hTree.mem_childrenFinset_iff]
      exact ⟨fun ha ↦ ((hTree.adj_iff_isChild_or_isChild (o := v₀)).mp ha).elim Or.inr
        fun hp ↦ Or.inl (hTree.isAncestor_treeParent_of_isChild hp).symm,
        fun h ↦ h.elim (fun h' ↦ h' ▸ hp_child.adj.symm) IsTree.IsChild.adj⟩
    have hp_not_ch : p ∉ hTree.childrenFinset v₀ v := fun hc ↦ by
      have h1 := hp_child.vertexLength_eq
      have h2 := (hTree.mem_childrenFinset_iff.mp hc).vertexLength_eq; omega
    have hv_not_nb : v ∉ T.neighborFinset v := T.notMem_neighborFinset_self v
    rw [closedNhd_def, Finset.sum_insert hv_not_nb, hnb_eq, Finset.sum_insert hp_not_ch]
    have hv_term : gammaLazyStep T hdeg γ hγ0 hγ1 v v = ENNReal.ofReal γ := by
      simp [gammaLazyStep_apply]
    have hp_term : gammaLazyStep T hdeg γ hγ0 hγ1 v p = ENNReal.ofReal (1 - γ) * (d : ℝ≥0∞)⁻¹ := by
      rw [gammaLazyStep_apply, hd_enn]
      have hpo : p ∈ openNhd T v := (mem_openNhd_iff T).mpr hp_child.adj.symm
      simp [hp_child.ne, hpo]
    have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    have hsub_enn : ENNReal.ofReal ((1 - γ) / d) = ENNReal.ofReal (1 - γ) * (d : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_div_of_pos hd_pos, ENNReal.ofReal_natCast, div_eq_mul_inv]
    have hsub_ch : ENNReal.ofReal ((1 - γ) * (d - 1) / d) =
        ((d - 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (1 - γ) * (d : ℝ≥0∞)⁻¹) := by
      rw [← hd_cast, ENNReal.ofReal_div_of_pos hd_pos, ENNReal.ofReal_mul (sub_nonneg.mpr hγ1),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm (ENNReal.ofReal _),
        mul_assoc]
    have hch_const : (∑ _u ∈ hTree.childrenFinset v₀ v,
        if n = T.dist v₀ v + 1 then ENNReal.ofReal (1 - γ) * (d : ℝ≥0∞)⁻¹ else 0) =
        ((d - 1 : ℕ) : ℝ≥0∞) *
          (if n = T.dist v₀ v + 1 then ENNReal.ofReal (1 - γ) * (d : ℝ≥0∞)⁻¹ else 0) := by
      rw [Finset.sum_const, card_childrenFinset_ne_regular hTree hReg hv, nsmul_eq_mul]
    refine (congrArg (_ + ·) (congrArg (_ + ·)
      ((Finset.sum_congr rfl fun u hu ↦ ?_).trans hch_const))).trans ?_
    · have hc := hTree.mem_childrenFinset_iff.mp hu
      have hdist_u : T.dist v₀ u = T.dist v₀ v + 1 := (hTree.isChild_iff_adj_and_dist_eq.mp hc).2
      have hu_ne : u ≠ v := hc.ne.symm
      have hu_open : u ∈ openNhd T v := (mem_openNhd_iff T).mpr hc.adj
      rw [hdist_u, gammaLazyStep_apply, hd_enn]
      by_cases hn : n = T.dist v₀ v + 1 <;> simp [hn, hu_ne, hu_open]
    · rw [hp_dist]
      have h12 : T.dist v₀ v - 1 ≠ T.dist v₀ v := by omega
      have h13 : T.dist v₀ v - 1 ≠ T.dist v₀ v + 1 := by omega
      have h23 : T.dist v₀ v ≠ T.dist v₀ v + 1 := by omega
      by_cases h1 : n = T.dist v₀ v - 1
      · simp [h1, h12, h13, hp_term, hsub_enn]
      · by_cases h2 : n = T.dist v₀ v
        · simp [h2, h12.symm, hv_term]
        · by_cases h3 : n = T.dist v₀ v + 1
          · simp [h3, h13.symm, hsub_ch]
          · simp [h1, h2, h3]

theorem map_inhomogWalkMeasure_proj {V W : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [Countable V] [MeasurableSpace W] [DiscreteMeasurableSpace W] [Countable W]
    {K₁ : ℕ → V → PMF V} {K₂ : ℕ → W → PMF W} {v₀ : V} (φ : V → W)
    (hstep : ∀ (t : ℕ) (v : V), (K₁ t v).map φ = K₂ t (φ v)) :
    (inhomogWalkMeasure K₁ v₀).map (fun x t ↦ φ (x t)) = inhomogWalkMeasure K₂ (φ v₀) := by
  let Φ : (ℕ → V) → (ℕ → W) := fun x t ↦ φ (x t)
  have hΦ : Measurable Φ := Measurable.of_eval fun t ↦
    (measurable_of_countable φ).comp (measurable_pi_apply t)
  refine eq_inhomogWalkMeasure_of_map_frestrictLe fun n ↦ ?_
  induction n with
  | zero =>
    let e0 := MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ W)
    have hdef : ((default : Finset.Iic 0) : ℕ) = 0 := congrArg Subtype.val
      (Subsingleton.elim (default : Finset.Iic 0) ⟨0, Finset.mem_Iic.mpr le_rfl⟩)
    have hL : (((inhomogWalkMeasure K₁ v₀).map Φ).map (Preorder.frestrictLe 0)).map e0 =
        Measure.dirac (φ v₀) := by
      rw [Measure.map_map e0.measurable (Preorder.measurable_frestrictLe 0),
        Measure.map_map (by fun_prop) hΦ,
        show (⇑e0 ∘ Preorder.frestrictLe 0) ∘ Φ = φ ∘ fun x : ℕ → V ↦ x 0 from by
          ext x; simp [e0, Preorder.frestrictLe, Φ, hdef],
        ← Measure.map_map (measurable_of_countable φ) (measurable_pi_apply 0),
        map_eval_inhomogWalkMeasure, inhomogDist_zero, PMF.toMeasure_pure,
        Measure.map_dirac' (measurable_of_countable φ)]
    have hR : ((inhomogWalkMeasure K₂ (φ v₀)).map (Preorder.frestrictLe 0)).map e0 =
        Measure.dirac (φ v₀) := by
      rw [Measure.map_map e0.measurable (Preorder.measurable_frestrictLe 0),
        show ⇑e0 ∘ Preorder.frestrictLe 0 = fun x : ℕ → W ↦ x 0 from by
          ext x; simp [e0, Preorder.frestrictLe, hdef],
        map_eval_inhomogWalkMeasure, inhomogDist_zero, PMF.toMeasure_pure]
    simpa [Measure.map_map, e0.measurable, e0.symm.measurable] using
      congrArg (Measure.map e0.symm) (hL.trans hR.symm)
  | succ n ih =>
    let splitV : (Finset.Iic (n + 1) → V) → (Finset.Iic n → V) × V := fun y ↦
      (fun i ↦ y ⟨i.1, Finset.mem_Iic.mpr ((Finset.mem_Iic.mp i.2).trans (Nat.le_succ n))⟩,
        y ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩)
    let splitW : (Finset.Iic (n + 1) → W) → (Finset.Iic n → W) × W := fun y ↦
      (fun i ↦ y ⟨i.1, Finset.mem_Iic.mpr ((Finset.mem_Iic.mp i.2).trans (Nat.le_succ n))⟩,
        y ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩)
    let joinW : (Finset.Iic n → W) × W → (Finset.Iic (n + 1) → W) := fun p i ↦
      if h : i.1 ≤ n then p.1 ⟨i.1, Finset.mem_Iic.mpr h⟩ else p.2
    let eW : (Finset.Iic (n + 1) → W) ≃ᵐ ((Finset.Iic n → W) × W) :=
      { toFun := splitW
        invFun := joinW
        left_inv := fun y ↦ by
          ext i; dsimp [joinW, splitW]; split_ifs with h
          · rfl
          · have := Finset.mem_Iic.mp i.2
            rw [show i = ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩ from Subtype.ext (by dsimp; omega)]
        right_inv := fun p ↦ by
          ext i <;> [simp [joinW, splitW, Finset.mem_Iic.mp i.2];
            (dsimp [joinW, splitW]; rw [dite_eq_right]; intro h; omega)]
        measurable_toFun := measurable_of_countable _
        measurable_invFun := measurable_of_countable _ }
    let Φ_n : (Finset.Iic n → V) → (Finset.Iic n → W) := fun y i ↦ φ (y i)
    have hΦn : Measurable Φ_n := measurable_of_countable _
    have hsplit_lhs : ((⇑eW ∘ Preorder.frestrictLe (n + 1)) ∘ Φ) =
        Prod.map Φ_n φ ∘ (fun x ↦ (Preorder.frestrictLe n x, x (n + 1))) := by ext x <;> rfl
    have hsplit_rhs : ⇑eW ∘ Preorder.frestrictLe (n + 1) =
        fun x : ℕ → W ↦ (Preorder.frestrictLe n x, x (n + 1)) := by ext x <;> rfl
    have h_e_eq : (((inhomogWalkMeasure K₁ v₀).map Φ).map (Preorder.frestrictLe (n + 1))).map eW =
        ((inhomogWalkMeasure K₂ (φ v₀)).map (Preorder.frestrictLe (n + 1))).map eW := by
      have hL : (((inhomogWalkMeasure K₁ v₀).map Φ).map (Preorder.frestrictLe (n + 1))).map eW =
          ((inhomogWalkMeasure K₁ v₀).map
            (fun x ↦ (Preorder.frestrictLe n x, x (n + 1)))).map (Prod.map Φ_n φ) := by
        rw [Measure.map_map eW.measurable (Preorder.measurable_frestrictLe (n + 1)),
          Measure.map_map (by fun_prop) hΦ, hsplit_lhs,
          ← Measure.map_map (measurable_of_countable _) (by fun_prop)]
      have hR : ((inhomogWalkMeasure K₂ (φ v₀)).map (Preorder.frestrictLe (n + 1))).map eW =
          (inhomogWalkMeasure K₂ (φ v₀)).map
            (fun x ↦ (Preorder.frestrictLe n x, x (n + 1))) := by
        rw [Measure.map_map eW.measurable (Preorder.measurable_frestrictLe (n + 1)), hsplit_rhs]
      rw [hL, hR, map_frestrictLe_inhomogWalkMeasure_succ,
        map_frestrictLe_inhomogWalkMeasure_succ]
      ext s hs
      rw [Measure.map_apply (measurable_of_countable _) hs,
        Measure.compProd_apply (hs.preimage (measurable_of_countable _)),
        Measure.compProd_apply hs]
      have hih : ((inhomogWalkMeasure K₁ v₀).map (Preorder.frestrictLe n)).map Φ_n =
          (inhomogWalkMeasure K₂ (φ v₀)).map (Preorder.frestrictLe n) := by
        rw [Measure.map_map hΦn (Preorder.measurable_frestrictLe n),
          show Φ_n ∘ Preorder.frestrictLe n = Preorder.frestrictLe n ∘ Φ from by ext x i; rfl,
          ← Measure.map_map (Preorder.measurable_frestrictLe n) hΦ, ih]
      rw [← hih, lintegral_map (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hs) hΦn]
      refine lintegral_congr fun y ↦ ?_
      rw [ProbabilityTheory.Kernel.comap_apply, ProbabilityTheory.Kernel.comap_apply,
        ProbabilityTheory.Kernel.ofPMF_apply, ProbabilityTheory.Kernel.ofPMF_apply]
      have hk : ((K₁ n) (y ⟨n, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure.map φ =
          ((K₂ n) (Φ_n y ⟨n, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure := by
        rw [PMF.toMeasure_map _ _ (measurable_of_countable _), hstep]
      rw [← hk, Measure.map_apply (measurable_of_countable _) (measurable_prodMk_left hs)]
      rfl
    simpa [Measure.map_map, eW.measurable, eW.symm.measurable] using
      congrArg (Measure.map eW.symm) h_e_eq

theorem map_gammaLazyWalkMeasure_dist {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V) [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (v₀ : V) :
    (gammaLazyWalkMeasure T (deg_pos_of_regular T (by omega) hReg) γ hγ0 hγ1 v₀).map
        (fun x t ↦ T.dist v₀ (x t)) =
      inhomogWalkMeasure (fun _ ↦ depthKernel d hd γ hγ0 hγ1) 0 := by
  rw [gammaLazyWalkMeasure_def]
  have h := map_inhomogWalkMeasure_proj (φ := fun v ↦ T.dist v₀ v) (v₀ := v₀)
    (fun _ v ↦ map_gammaLazyStep_dist T hTree hd hReg γ hγ0 hγ1 v₀ v)
  simpa [T.dist_self] using h

/-- Reflected 1D radial depth trajectory generated by integer increments `ξ : ℕ → ℤ`:
`D₀ = 0`, `D_{t+1} = |D_t + ξ_t|`. -/
def reflectDepth (ξ : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => ((reflectDepth ξ t : ℤ) + ξ t).natAbs

@[simp] theorem reflectDepth_zero (ξ : ℕ → ℤ) : reflectDepth ξ 0 = 0 := by rw [reflectDepth]

@[simp] theorem reflectDepth_succ (ξ : ℕ → ℤ) (t : ℕ) :
    reflectDepth ξ (t + 1) = ((reflectDepth ξ t : ℤ) + ξ t).natAbs := by rw [reflectDepth]

theorem measurable_reflectDepth : Measurable reflectDepth := Measurable.of_eval fun t ↦ by
  induction t with
  | zero => simp [measurable_const]
  | succ t ih =>
    simp_rw [reflectDepth_succ]
    exact (measurable_of_countable Int.natAbs).comp
      (((measurable_of_countable (Nat.cast : ℕ → ℤ)).comp ih).add (measurable_pi_apply t))

theorem sum_le_reflectDepth (ξ : ℕ → ℤ) (t : ℕ) :
    ∑ j ∈ Finset.range t, ξ j ≤ (reflectDepth ξ t : ℤ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, reflectDepth_succ]
    have h1 : (reflectDepth ξ t : ℤ) + ξ t ≤ (((reflectDepth ξ t : ℤ) + ξ t).natAbs : ℤ) :=
      Int.le_natAbs
    linarith

theorem reflectDepth_sub_sum_eq_const_of_pos {ξ : ℕ → ℤ}
    (hstep : ∀ t, ξ t ∈ ({-1, 0, 1} : Set ℤ)) {T₀ : ℕ}
    (hpos : ∀ t, T₀ ≤ t → 0 < reflectDepth ξ t) :
    ∀ t, T₀ ≤ t → (reflectDepth ξ t : ℤ) - ∑ j ∈ Finset.range t, ξ j =
      (reflectDepth ξ T₀ : ℤ) - ∑ j ∈ Finset.range T₀, ξ j := by
  intro t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ reflectDepth ξ (T₀ + k) := hpos (T₀ + k) (by omega)
    have h2 : -1 ≤ ξ (T₀ + k) := by
      rcases hstep (T₀ + k) with h | h | h <;> rw [h] <;> norm_num
    have hnn : 0 ≤ (reflectDepth ξ (T₀ + k) : ℤ) + ξ (T₀ + k) := by omega
    rw [← add_assoc, reflectDepth_succ, Finset.sum_range_succ, Int.natAbs_of_nonneg hnn]
    linarith [ih (by omega)]

private def natFrestrictSuccEquiv (n : ℕ) : (Finset.Iic (n + 1) → ℕ) ≃ᵐ ((Finset.Iic n → ℕ) × ℕ)
    where
  toFun y := (fun i ↦ y ⟨i.1, Finset.mem_Iic.mpr ((Finset.mem_Iic.mp i.2).trans (Nat.le_succ n))⟩,
    y ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩)
  invFun p i := if h : i.1 ≤ n then p.1 ⟨i.1, Finset.mem_Iic.mpr h⟩ else p.2
  left_inv y := by
    ext i; dsimp; split_ifs with h
    · rfl
    · have := Finset.mem_Iic.mp i.2
      rw [show i = ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩ from Subtype.ext (by dsimp; omega)]
  right_inv p := by ext i <;> [simp [Finset.mem_Iic.mp i.2]; (dsimp; rw [dite_eq_right]; omega)]
  measurable_toFun := measurable_of_countable _
  measurable_invFun := measurable_of_countable _

theorem infinitePi_radialStep_map_reflectDepth (d : ℕ) (hd : 2 ≤ d) (γ : ℝ) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) :
    (Measure.infinitePi fun _ : ℕ ↦ (radialStepPMF d hd γ hγ0 hγ1).toMeasure).map reflectDepth =
      inhomogWalkMeasure (fun _ ↦ depthKernel d hd γ hγ0 hγ1) 0 := by
  let P : Measure (ℕ → ℤ) := Measure.infinitePi fun _ : ℕ ↦ (radialStepPMF d hd γ hγ0 hγ1).toMeasure
  let μ₀ := inhomogWalkMeasure (fun _ ↦ depthKernel d hd γ hγ0 hγ1) 0
  refine eq_inhomogWalkMeasure_of_map_frestrictLe fun n ↦ ?_
  rw [Measure.map_map (Preorder.measurable_frestrictLe n) measurable_reflectDepth]
  induction n with
  | zero =>
    let e0 := MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ ℕ)
    have hdef : ((default : Finset.Iic 0) : ℕ) = 0 := congrArg Subtype.val
      (Subsingleton.elim (default : Finset.Iic 0) ⟨0, Finset.mem_Iic.mpr le_rfl⟩)
    have hL : (P.map (Preorder.frestrictLe 0 ∘ reflectDepth)).map e0 = Measure.dirac 0 := by
      rw [Measure.map_map e0.measurable ((Preorder.measurable_frestrictLe 0).comp
          measurable_reflectDepth),
        show ⇑e0 ∘ (Preorder.frestrictLe 0 ∘ reflectDepth) = fun _ ↦ 0 from
          funext fun ξ ↦ by simp [e0, Preorder.frestrictLe, hdef],
        Measure.map_const, measure_univ, one_smul]
    have hR : (μ₀.map (Preorder.frestrictLe 0)).map e0 = Measure.dirac 0 := by
      rw [Measure.map_map e0.measurable (Preorder.measurable_frestrictLe 0),
        show ⇑e0 ∘ Preorder.frestrictLe 0 = fun x : ℕ → ℕ ↦ x 0 from
          funext fun _ ↦ by simp [e0, Preorder.frestrictLe, hdef],
        map_eval_inhomogWalkMeasure, inhomogDist_zero, PMF.toMeasure_pure]
    simpa [Measure.map_map, e0.measurable, e0.symm.measurable] using
      congrArg (Measure.map e0.symm) (hL.trans hR.symm)
  | succ n ih =>
    let e := natFrestrictSuccEquiv n
    let Φ : (Finset.Iic n → ℕ) × ℤ → (Finset.Iic n → ℕ) × ℕ :=
      fun p ↦ (p.1, ((p.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩ : ℤ) + p.2).natAbs)
    let κ := (ProbabilityTheory.Kernel.ofPMF (depthKernel d hd γ hγ0 hγ1)).comap
      (fun y : Finset.Iic n → ℕ ↦ y ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)
    let gL : (↥(Finset.range n) → ℤ) → (Finset.Iic n → ℕ) := fun f i ↦
      reflectDepth (fun j ↦ if hj : j ∈ Finset.range n then f ⟨j, hj⟩ else 0) i.1
    have h_prefix_eq : ∀ ξ : ℕ → ℤ, ∀ m ≤ n,
        reflectDepth (fun j ↦ if hj : j ∈ Finset.range n then ξ j else 0) m =
          reflectDepth ξ m := fun ξ m hm ↦ by
      induction m with
      | zero => rfl
      | succ m ih_m =>
        rw [reflectDepth_succ, reflectDepth_succ, ih_m (by omega),
          dite_eq_left (Finset.mem_range.mpr (by omega))]
    have hind : IndepFun (Preorder.frestrictLe n ∘ reflectDepth) (fun ξ : ℕ → ℤ ↦ ξ n) P := by
      have hi := ((iIndepFun_infinitePi (P := fun _ ↦ (radialStepPMF d hd γ hγ0 hγ1).toMeasure)
        fun _ : ℕ ↦ (measurable_id (α := ℤ))).indepFun_finset
        (Finset.range n) {n} (by simp) fun _ ↦ measurable_pi_apply _).comp
        (measurable_of_countable gL) (measurable_pi_apply ⟨n, Finset.mem_singleton_self n⟩)
      exact hi.congr (ae_of_all _ fun ξ ↦ by
        ext i; exact h_prefix_eq ξ i.1 (Finset.mem_Iic.mp i.2)) (ae_of_all _ fun _ ↦ rfl)
    have hprod_map : P.map (fun ξ ↦ (Preorder.frestrictLe n (reflectDepth ξ), ξ n)) =
        (μ₀.map (Preorder.frestrictLe n)).prod (radialStepPMF d hd γ hγ0 hγ1).toMeasure := by
      change P.map (fun ξ ↦ ((Preorder.frestrictLe n ∘ reflectDepth) ξ, ξ n)) = _
      rw [(indepFun_iff_map_prod_eq_prod_map_map ((Preorder.measurable_frestrictLe n).comp
          measurable_reflectDepth).aemeasurable (measurable_pi_apply n).aemeasurable).mp hind,
        ih, (measurePreserving_eval_infinitePi _ n).map_eq]
    have hL : (P.map (Preorder.frestrictLe (n + 1) ∘ reflectDepth)).map e =
        ((μ₀.map (Preorder.frestrictLe n)).prod
          (radialStepPMF d hd γ hγ0 hγ1).toMeasure).map Φ := by
      rw [Measure.map_map e.measurable ((Preorder.measurable_frestrictLe (n + 1)).comp
          measurable_reflectDepth),
        show ⇑e ∘ (Preorder.frestrictLe (n + 1) ∘ reflectDepth) =
            Φ ∘ (fun ξ ↦ (Preorder.frestrictLe n (reflectDepth ξ), ξ n)) from by
          funext ξ; ext i; · rfl
          · simp [e, natFrestrictSuccEquiv, Φ, Preorder.frestrictLe],
        ← hprod_map]
      exact (Measure.map_map (measurable_of_countable Φ)
        (((Preorder.measurable_frestrictLe n).comp measurable_reflectDepth).prodMk
          (measurable_pi_apply n))).symm
    have hR : (μ₀.map (Preorder.frestrictLe (n + 1))).map e =
        (μ₀.map (Preorder.frestrictLe n)) ⊗ₘ κ := by
      rw [Measure.map_map e.measurable (Preorder.measurable_frestrictLe (n + 1)),
        show ⇑e ∘ Preorder.frestrictLe (n + 1) =
            fun x : ℕ → ℕ ↦ (Preorder.frestrictLe n x, x (n + 1)) from by ext x <;> rfl,
        map_frestrictLe_inhomogWalkMeasure_succ]
    have hLR : ((μ₀.map (Preorder.frestrictLe n)).prod
          (radialStepPMF d hd γ hγ0 hγ1).toMeasure).map Φ =
        (μ₀.map (Preorder.frestrictLe n)) ⊗ₘ κ := by
      ext s hs
      rw [Measure.map_apply (measurable_of_countable Φ) hs,
        Measure.prod_apply (hs.preimage (measurable_of_countable Φ)), Measure.compProd_apply hs]
      refine lintegral_congr fun y ↦ ?_
      rw [ProbabilityTheory.Kernel.comap_apply, ProbabilityTheory.Kernel.ofPMF_apply]
      change (radialStepPMF d hd γ hγ0 hγ1).toMeasure
          ((fun z : ℤ ↦ ((y ⟨n, Finset.mem_Iic.mpr le_rfl⟩ : ℤ) + z).natAbs) ⁻¹'
            (Prod.mk y ⁻¹' s)) =
        (depthKernel d hd γ hγ0 hγ1 (y ⟨n, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure (Prod.mk y ⁻¹' s)
      rw [← Measure.map_apply (measurable_of_countable _) (measurable_prodMk_left hs),
        PMF.toMeasure_map _ (radialStepPMF d hd γ hγ0 hγ1) (measurable_of_countable _)]
      rfl
    simpa [Measure.map_map, e.measurable, e.symm.measurable] using
      congrArg (Measure.map e.symm) ((hL.trans hLR).trans hR.symm)

end RadialStepAndReflectedDepth

section ChernoffTail

theorem gammaLazyWalkMeasure_dist_lt_exp_tail {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V) [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hd : 3 ≤ d) (hReg : T.IsRegularOfDegree d)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (v₀ : V) {ε : ℝ} (hε : 0 < ε) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < 1 ∧ ∀ t : ℕ,
      (gammaLazyWalkMeasure T (deg_pos_of_regular T (by omega) hReg) γ hγ0 hγ1.le v₀).real
        {x : ℕ → V | (T.dist v₀ (x t) : ℝ) <
          ((1 - γ) * ((d : ℝ) - 2) / d - ε) * (t : ℝ)} ≤ c₀ ^ t := by
  let hdeg := deg_pos_of_regular T (by omega) hReg
  let p_neg : ℝ := (1 - γ) / d
  let p_zero : ℝ := γ
  let p_pos : ℝ := (1 - γ) * ((d : ℝ) - 1) / d
  have hpr := radialStep_probs_nonneg_and_sum (by omega : 2 ≤ d) hγ0 hγ1.le
  let a : ℝ := (1 - γ) * ((d : ℝ) - 2) / d - ε
  have ha_mean : p_pos - p_neg - a = ε := by
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    dsimp [p_neg, p_pos, a]; field_simp [hd_ne]; ring
  let mgf : ℝ → ℝ := fun θ ↦
    p_neg * Real.exp (-θ * (-1 - a)) + p_zero * Real.exp (-θ * (0 - a)) +
      p_pos * Real.exp (-θ * (1 - a))
  have hmgf_0 : mgf 0 = 1 := by
    dsimp [mgf]; simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]; exact hpr.2.2.2
  have hderiv : HasDerivAt mgf (-ε) 0 := by
    have ht1 : HasDerivAt (fun θ : ℝ ↦ p_neg * Real.exp (-θ * (-1 - a)))
        (p_neg * (Real.exp (-0 * (-1 - a)) * (-1 * (-1 - a)))) 0 :=
      (((hasDerivAt_id (0 : ℝ)).neg.mul_const (-1 - a)).exp).const_mul p_neg
    have ht2 : HasDerivAt (fun θ : ℝ ↦ p_zero * Real.exp (-θ * (0 - a)))
        (p_zero * (Real.exp (-0 * (0 - a)) * (-1 * (0 - a)))) 0 :=
      (((hasDerivAt_id (0 : ℝ)).neg.mul_const (0 - a)).exp).const_mul p_zero
    have ht3 : HasDerivAt (fun θ : ℝ ↦ p_pos * Real.exp (-θ * (1 - a)))
        (p_pos * (Real.exp (-0 * (1 - a)) * (-1 * (1 - a)))) 0 :=
      (((hasDerivAt_id (0 : ℝ)).neg.mul_const (1 - a)).exp).const_mul p_pos
    refine ((ht1.add ht2).add ht3).congr_deriv ?_
    simp only [neg_zero, zero_mul, Real.exp_zero]
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    dsimp [p_neg, p_zero, p_pos, a]; field_simp [hd_ne]; ring
  have hslope := hderiv.tendsto_slope_zero_right
  obtain ⟨θ, hθ_slope, hθ_mem⟩ :=
    ((hslope.eventually (Iio_mem_nhds (neg_lt_zero.mpr hε))).and self_mem_nhdsWithin).exists
  have hθ_pos : 0 < θ := hθ_mem
  have hc0_pos : 0 < mgf θ := by
    dsimp [mgf]
    have hexp_pos : 0 < Real.exp (-θ * (1 - a)) := Real.exp_pos _
    have hpp : 0 < p_pos := div_pos (mul_pos (sub_pos.mpr hγ1)
      (sub_pos.mpr (by exact_mod_cast (by omega : 1 < d)))) (Nat.cast_pos.mpr (by omega))
    nlinarith [mul_nonneg hpr.1 (Real.exp_pos (-θ * (-1 - a))).le,
      mul_nonneg hγ0 (Real.exp_pos (-θ * (0 - a))).le, mul_pos hpp hexp_pos]
  have hc0_lt : mgf θ < 1 := by
    have hsm := hθ_slope
    rw [smul_eq_mul, zero_add, hmgf_0, mul_neg_iff] at hsm
    rcases hsm with ⟨_, hlt⟩ | ⟨hlt, _⟩
    · linarith
    · linarith [inv_pos.mpr hθ_pos]
  refine ⟨mgf θ, hc0_pos, hc0_lt, fun t ↦ ?_⟩
  let P_ξ : Measure (ℕ → ℤ) :=
    Measure.infinitePi fun _ : ℕ ↦ (radialStepPMF d (by omega) γ hγ0 hγ1.le).toMeasure
  have hmap_tree : (gammaLazyWalkMeasure T hdeg γ hγ0 hγ1.le v₀).map (fun x t ↦ T.dist v₀ (x t)) =
      P_ξ.map reflectDepth :=
    (map_gammaLazyWalkMeasure_dist T hTree (by omega) hReg γ hγ0 hγ1.le v₀).trans
      (infinitePi_radialStep_map_reflectDepth d (by omega) γ hγ0 hγ1.le).symm
  let S : Set (ℕ → ℕ) := {w : ℕ → ℕ | (w t : ℝ) < a * (t : ℝ)}
  have hS : MeasurableSet S :=
    measurableSet_lt (Measurable.of_discrete.comp (measurable_pi_apply t)) measurable_const
  have hpre_tree : {x : ℕ → V | (T.dist v₀ (x t) : ℝ) < a * (t : ℝ)} =
      (fun x k ↦ T.dist v₀ (x k)) ⁻¹' S := rfl
  have hm_tree : Measurable (fun (x : ℕ → V) (k : ℕ) ↦ T.dist v₀ (x k)) :=
    Measurable.of_eval fun k ↦
      (Measurable.of_discrete : Measurable fun v : V ↦ T.dist v₀ v).comp (measurable_pi_apply k)
  rw [hpre_tree, ← map_measureReal_apply hm_tree hS, hmap_tree,
    map_measureReal_apply measurable_reflectDepth hS]
  have hsub : reflectDepth ⁻¹' S ⊆ {ξ : ℕ → ℤ | ∑ j ∈ Finset.range t, (ξ j : ℝ) ≤ a * t} := by
    intro ξ hξ
    have h1 := sum_le_reflectDepth ξ t
    have h1' : (∑ j ∈ Finset.range t, (ξ j : ℝ)) ≤ (reflectDepth ξ t : ℝ) := by exact_mod_cast h1
    exact h1'.trans (le_of_lt hξ)
  have hmono : P_ξ.real (reflectDepth ⁻¹' S) ≤
      P_ξ.real {ξ : ℕ → ℤ | ∑ j ∈ Finset.range t, (ξ j : ℝ) ≤ a * t} :=
    measureReal_mono hsub
  refine hmono.trans ?_
  let f : ℕ → (ℕ → ℤ) → ℝ := fun j ξ ↦ Real.exp (-θ * ((ξ j : ℝ) - a))
  have hf_m : ∀ j, Measurable (f j) := fun j ↦
    ((Measurable.of_discrete.comp (measurable_pi_apply j)).sub measurable_const |>.const_mul
      (-θ)).exp
  have hf_exp : ∀ j, ∫ ξ, f j ξ ∂P_ξ = mgf θ := fun j ↦ by
    have him := integral_map (μ := P_ξ) (φ := fun ξ : ℕ → ℤ ↦ ξ j)
      (measurable_pi_apply j).aemeasurable
      (measurable_of_countable fun z : ℤ ↦ Real.exp (-θ * ((z : ℝ) - a))).aestronglyMeasurable
    change ∫ ξ, (fun z : ℤ ↦ Real.exp (-θ * ((z : ℝ) - a))) (ξ j) ∂P_ξ = mgf θ
    rw [← him, (measurePreserving_eval_infinitePi _ j).map_eq]
    dsimp only [radialStepPMF]
    rw [integral_nnStepPMF]
    simp only [Int.cast_neg, Int.cast_one, Int.cast_zero]
    rfl
  let G : (ℕ → ℤ) → ℝ := fun ξ ↦ ∏ j ∈ Finset.range t, f j ξ
  have hG_ind : iIndepFun (fun j : Finset.range t ↦ f j.1) P_ξ :=
    ((iIndepFun_infinitePi fun _ : ℕ ↦ (measurable_id (α := ℤ))).precomp
      Subtype.val_injective).comp (fun _ z ↦ Real.exp (-θ * ((z : ℝ) - a)))
      (fun _ ↦ measurable_of_countable _)
  have hG_int : Integrable G P_ξ := by
    refine Integrable.of_bound (Finset.measurable_prod _ fun j _ ↦ hf_m j).aestronglyMeasurable
      ((Real.exp (|θ| * (1 + |a|))) ^ t) ?_
    filter_upwards [(ae_all_iff.mpr fun j : Finset.range t ↦
      (measurePreserving_eval_infinitePi _ j.1).quasiMeasurePreserving.ae
        (nnStep_ae_mem hpr.1 hγ0 hpr.2.2.1 hpr.2.2.2))] with ξ hξ
    rw [Real.norm_eq_abs, abs_of_pos (Finset.prod_pos fun _ _ ↦ Real.exp_pos _)]
    have hbd : ∀ j ∈ Finset.range t, f j ξ ≤ Real.exp (|θ| * (1 + |a|)) := fun j hj ↦ by
      apply Real.exp_le_exp.mpr
      have h1 : |(ξ j : ℝ)| ≤ 1 := by
        rcases hξ ⟨j, hj⟩ with h | h | h
        · rw [show ξ j = -1 from h]; norm_num
        · rw [show ξ j = 0 from h]; norm_num
        · rw [show ξ j = 1 from h]; norm_num
      have h2 : |(-θ * ((ξ j : ℝ) - a))| ≤ |θ| * (1 + |a|) := by
        rw [abs_mul, abs_neg]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) (abs_nonneg θ)
      exact le_trans (le_abs_self _) h2
    have hprod_le : ∀ n : ℕ, (∀ j < n, f j ξ ≤ Real.exp (|θ| * (1 + |a|))) →
        ∏ j ∈ Finset.range n, f j ξ ≤ (Real.exp (|θ| * (1 + |a|))) ^ n := fun n hn ↦ by
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.prod_range_succ, pow_succ]
        exact mul_le_mul (ihn fun j hj ↦ hn j (by omega)) (hn n (by omega))
          (Real.exp_pos _).le (pow_nonneg (Real.exp_pos _).le _)
    exact hprod_le t fun j hj ↦ hbd j (Finset.mem_range.mpr hj)
  have hG_mean : ∫ ξ, G ξ ∂P_ξ = (mgf θ) ^ t := by
    have hG_eq : G = fun ξ ↦ ∏ j : Finset.range t, f j.1 ξ := by
      ext ξ; exact (Finset.prod_coe_sort (Finset.range t) (fun j ↦ f j ξ)).symm
    rw [hG_eq, hG_ind.integral_fun_prod_eq_prod_integral fun j ↦ (hf_m j.1).aestronglyMeasurable]
    simp_rw [hf_exp]
    simp [Finset.prod_const, Finset.card_range]
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ξ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) hG_int 1
  have hsub2 : {ξ : ℕ → ℤ | ∑ j ∈ Finset.range t, (ξ j : ℝ) ≤ a * t} ⊆
      {ξ : ℕ → ℤ | (1 : ℝ) ≤ G ξ} := fun ξ hξ ↦ by
    change ∑ j ∈ Finset.range t, (ξ j : ℝ) ≤ a * t at hξ
    change (1 : ℝ) ≤ ∏ j ∈ Finset.range t, Real.exp (-θ * ((ξ j : ℝ) - a))
    rw [← Real.exp_sum, Real.one_le_exp_iff]
    have hsum_eq : ∑ j ∈ Finset.range t, (-θ * ((ξ j : ℝ) - a)) =
        (-θ) * (∑ j ∈ Finset.range t, (ξ j : ℝ) - a * t) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum]; ring
    rw [hsum_eq]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hθ_pos.le) (sub_nonpos.mpr hξ)
  rw [one_mul, hG_mean] at hmarkov
  exact (measureReal_mono hsub2).trans hmarkov

private lemma gammaLazyWalkMeasure_ae_dist_le {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V) [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (v₀ : V) :
    ∀ᵐ x ∂gammaLazyWalkMeasure T (deg_pos_of_regular T (by omega) hReg) γ hγ0 hγ1 v₀,
      ∀ t : ℕ, T.dist v₀ (x t) ≤ t := by
  let hdeg := deg_pos_of_regular T (by omega) hReg
  have hpr := radialStep_probs_nonneg_and_sum hd hγ0 hγ1
  let P_ξ : Measure (ℕ → ℤ) :=
    Measure.infinitePi fun _ : ℕ ↦ (radialStepPMF d hd γ hγ0 hγ1).toMeasure
  have hm_tree : Measurable (fun (x : ℕ → V) (k : ℕ) ↦ T.dist v₀ (x k)) :=
    Measurable.of_eval fun k ↦
      (Measurable.of_discrete : Measurable fun v : V ↦ T.dist v₀ v).comp (measurable_pi_apply k)
  have hmap_tree : (gammaLazyWalkMeasure T hdeg γ hγ0 hγ1 v₀).map (fun x k ↦ T.dist v₀ (x k)) =
      P_ξ.map reflectDepth :=
    (map_gammaLazyWalkMeasure_dist T hTree hd hReg γ hγ0 hγ1 v₀).trans
      (infinitePi_radialStep_map_reflectDepth d hd γ hγ0 hγ1).symm
  let p : (ℕ → ℕ) → Prop := fun w ↦ ∀ t : ℕ, w t ≤ t
  have hp_m : MeasurableSet {w : ℕ → ℕ | p w} := by
    rw [show {w : ℕ → ℕ | p w} = ⋂ t : ℕ, {w : ℕ → ℕ | w t ≤ t} by ext; simp [p]]
    exact MeasurableSet.iInter fun t ↦ measurableSet_le (measurable_pi_apply t) measurable_const
  have hae_ξ : ∀ᵐ ξ ∂P_ξ, p (reflectDepth ξ) := by
    have hstep : ∀ t : ℕ, ∀ᵐ ξ ∂P_ξ, ξ t = -1 ∨ ξ t = 0 ∨ ξ t = 1 := fun t ↦
      (measurePreserving_eval_infinitePi
        (fun _ : ℕ ↦ (radialStepPMF d hd γ hγ0 hγ1).toMeasure) t).quasiMeasurePreserving.ae
        (nnStep_ae_mem hpr.1 hγ0 hpr.2.2.1 hpr.2.2.2)
    filter_upwards [ae_all_iff.mpr hstep] with ξ hξ t
    induction t with
    | zero => simp [reflectDepth]
    | succ t ih =>
      rw [reflectDepth_succ]
      rcases hξ t with h | h | h <;> rw [h] <;> omega
  have hzero : P_ξ ((reflectDepth ⁻¹' {w : ℕ → ℕ | p w})ᶜ) = 0 := ae_iff.mp hae_ξ
  change (gammaLazyWalkMeasure T hdeg γ hγ0 hγ1 v₀)
      ((fun x k ↦ T.dist v₀ (x k)) ⁻¹' {w : ℕ → ℕ | p w})ᶜ = 0
  rw [← Set.preimage_compl, ← Measure.map_apply hm_tree hp_m.compl, hmap_tree,
    Measure.map_apply measurable_reflectDepth hp_m.compl, Set.preimage_compl, hzero]

theorem gammaLazyWalkMeasure_ae_liminf_ge {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V) [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hd : 3 ≤ d) (hReg : T.IsRegularOfDegree d)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (v₀ : V) :
    ∀ᵐ x ∂gammaLazyWalkMeasure T (deg_pos_of_regular T (by omega) hReg) γ hγ0 hγ1.le v₀,
      (1 - γ) * ((d : ℝ) - 2) / d ≤ liminf (fun t : ℕ ↦ (T.dist v₀ (x t) : ℝ) / t) atTop := by
  let hdeg := deg_pos_of_regular T (by omega) hReg
  have : IsProbabilityMeasure (gammaLazyWalkMeasure T hdeg γ hγ0 hγ1.le v₀) := by
    rw [gammaLazyWalkMeasure_def]; infer_instance
  let speed : ℝ := (1 - γ) * ((d : ℝ) - 2) / d
  suffices h : ∀ k : ℕ, ∀ᵐ x ∂gammaLazyWalkMeasure T hdeg γ hγ0 hγ1.le v₀,
      ∀ᶠ t : ℕ in atTop, speed - 1 / ((k : ℝ) + 1) ≤ (T.dist v₀ (x t) : ℝ) / t by
    have hbd := gammaLazyWalkMeasure_ae_dist_le T hTree (by omega) hReg hγ0 hγ1.le v₀
    filter_upwards [ae_all_iff.mpr h, hbd] with x hx hx_bd
    have hle : ∀ k : ℕ, speed - 1 / ((k : ℝ) + 1) ≤
        liminf (fun t : ℕ ↦ (T.dist v₀ (x t) : ℝ) / t) atTop := fun k ↦
      le_liminf_of_le (Filter.IsBoundedUnder.isCoboundedUnder_ge (l := (atTop : Filter ℕ))
        ⟨1, eventually_atTop.mpr ⟨1, fun t _ ↦ div_le_one_of_le₀
          (by exact_mod_cast hx_bd t) (Nat.cast_nonneg t)⟩⟩) (hx k)
    by_contra hlt
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr (not_le.mp hlt))
    linarith [hle k]
  intro k
  obtain ⟨c₀, hc0_pos, hc0_lt, htail⟩ :=
    gammaLazyWalkMeasure_dist_lt_exp_tail T hTree hd hReg hγ0 hγ1 v₀
      (by positivity : 0 < 1 / ((k : ℝ) + 1))
  let E : ℕ → Set (ℕ → V) := fun t ↦ {x : ℕ → V | (T.dist v₀ (x t) : ℝ) <
    (speed - 1 / ((k : ℝ) + 1)) * (t : ℝ)}
  have hsum : ∑' t : ℕ, gammaLazyWalkMeasure T hdeg γ hγ0 hγ1.le v₀ (E t) ≠ ∞ := by
    have hle : ∀ t : ℕ, gammaLazyWalkMeasure T hdeg γ hγ0 hγ1.le v₀ (E t) ≤
        ENNReal.ofReal (c₀ ^ t) := fun t ↦ by
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (htail t)
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' t : ℕ, c₀ ^ t))
      ((tsum_le_tsum hle).trans ?_)
    rw [tsum_eq_iSup_sum]
    exact iSup_le fun s ↦ by
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ pow_nonneg hc0_pos.le _]
      exact ENNReal.ofReal_le_ofReal ((summable_geometric_of_lt_one hc0_pos.le hc0_lt).sum_le_tsum
        s fun _ _ ↦ pow_nonneg hc0_pos.le _)
  filter_upwards [ae_eventually_notMem hsum] with x hx
  refine (hx.and (eventually_ge_atTop 1)).mono fun t ⟨hnt, ht1⟩ ↦ ?_
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
  simp only [E, Set.mem_ofPred_eq, not_lt] at hnt
  exact (le_div_iff₀ ht_pos).mpr hnt

theorem gammaLazyWalkMeasure_ae_eventually_dist_pos {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V) [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hd : 3 ≤ d) (hReg : T.IsRegularOfDegree d)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (v₀ : V) :
    ∀ᵐ x ∂gammaLazyWalkMeasure T (deg_pos_of_regular T (by omega) hReg) γ hγ0 hγ1.le v₀,
      ∀ᶠ t : ℕ in atTop, 0 < T.dist v₀ (x t) := by
  let hdeg := deg_pos_of_regular T (by omega) hReg
  have : IsProbabilityMeasure (gammaLazyWalkMeasure T hdeg γ hγ0 hγ1.le v₀) := by
    rw [gammaLazyWalkMeasure_def]; infer_instance
  let speed : ℝ := (1 - γ) * ((d : ℝ) - 2) / d
  have hspeed : 0 < speed := div_pos (mul_pos (sub_pos.mpr hγ1)
    (sub_pos.mpr (by exact_mod_cast (by omega : 2 < d)))) (Nat.cast_pos.mpr (by omega))
  obtain ⟨c₀, hc0_pos, hc0_lt, htail⟩ :=
    gammaLazyWalkMeasure_dist_lt_exp_tail T hTree hd hReg hγ0 hγ1 v₀ (half_pos hspeed)
  let E : ℕ → Set (ℕ → V) := fun t ↦ {x : ℕ → V | (T.dist v₀ (x t) : ℝ) < (speed / 2) * (t : ℝ)}
  have hsum : ∑' t : ℕ, gammaLazyWalkMeasure T hdeg γ hγ0 hγ1.le v₀ (E t) ≠ ∞ := by
    have hle : ∀ t : ℕ, gammaLazyWalkMeasure T hdeg γ hγ0 hγ1.le v₀ (E t) ≤
        ENNReal.ofReal (c₀ ^ t) := fun t ↦ by
      rw [← ofReal_measureReal]
      have hle_real : (gammaLazyWalkMeasure T hdeg γ hγ0 hγ1.le v₀).real (E t) ≤ c₀ ^ t := by
        simpa [E, speed, show speed - speed / 2 = speed / 2 by ring] using htail t
      exact ENNReal.ofReal_le_ofReal hle_real
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' t : ℕ, c₀ ^ t))
      ((tsum_le_tsum hle).trans ?_)
    rw [tsum_eq_iSup_sum]
    exact iSup_le fun s ↦ by
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ pow_nonneg hc0_pos.le _]
      exact ENNReal.ofReal_le_ofReal ((summable_geometric_of_lt_one hc0_pos.le hc0_lt).sum_le_tsum
        s fun _ _ ↦ pow_nonneg hc0_pos.le _)
  filter_upwards [ae_eventually_notMem hsum] with x hx
  refine (hx.and (eventually_ge_atTop 1)).mono fun t ⟨hnt, ht1⟩ ↦ ?_
  simp only [E, Set.mem_ofPred_eq, not_lt] at hnt
  have hpos_r : (0 : ℝ) < (T.dist v₀ (x t) : ℝ) :=
    (mul_pos (half_pos hspeed) (Nat.cast_pos.mpr ht1)).trans_le hnt
  exact_mod_cast hpos_r

end ChernoffTail

section TreeLiftCoupling

private abbrev treeSeed (d : ℕ) : Type := Fin d × Fin (d - 1)

private noncomputable def uniformTreeSeedPMF (d : ℕ) (hd : 2 ≤ d) : PMF (treeSeed d) :=
  let : NeZero d := ⟨by omega⟩
  let : NeZero (d - 1) := ⟨by omega⟩
  PMF.ofFintype (fun _ ↦ ((Fintype.card (treeSeed d) : ℕ) : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : 0 < Fintype.card (treeSeed d) := Fintype.card_pos
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hcard.ne') (ENNReal.natCast_ne_top _))

private noncomputable def rootChildEquiv {V : Type*} (T : SimpleGraph V) [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (v₀ : V) :
    Fin d ≃ hTree.childrenFinset v₀ v₀ :=
  (Finset.equivFinOfCardEq (card_childrenFinset_root_regular hTree hReg v₀)).symm

private noncomputable def nodeChildEquiv {V : Type*} (T : SimpleGraph V) [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) {v₀ v : V} (hv : v ≠ v₀) :
    Fin (d - 1) ≃ hTree.childrenFinset v₀ v :=
  (Finset.equivFinOfCardEq (card_childrenFinset_ne_regular hTree hReg hv)).symm

private noncomputable def treeStepFun {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (v₀ : V)
    (x : V) (p : ℤ × treeSeed d) : V :=
  if p.1 = 0 then x
  else if p.1 = -1 then
    if x = v₀ then (rootChildEquiv T hTree hReg v₀ p.2.1).1 else hTree.treeParent v₀ x
  else if p.1 = 1 then
    if h : x = v₀ then (rootChildEquiv T hTree hReg v₀ p.2.1).1
    else (nodeChildEquiv T hTree hReg h p.2.2).1
  else x

private noncomputable def liftRadialTreeWalk {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (v₀ : V)
    (ξ : ℕ → ℤ) (s : ℕ → treeSeed d) : ℕ → V
  | 0 => v₀
  | t + 1 => treeStepFun T hTree hReg v₀ (liftRadialTreeWalk T hTree hReg v₀ ξ s t) (ξ t, s t)

private lemma dist_liftRadialTreeWalk_eq_reflectDepth {V : Type*} [DecidableEq V]
    (T : SimpleGraph V) [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (_hd : 2 ≤ d)
    (hReg : T.IsRegularOfDegree d) (v₀ : V) {ξ : ℕ → ℤ} (hξ : ∀ t, ξ t ∈ ({-1, 0, 1} : Set ℤ))
    (s : ℕ → treeSeed d) (t : ℕ) :
    T.dist v₀ (liftRadialTreeWalk T hTree hReg v₀ ξ s t) = reflectDepth ξ t := by
  induction t with
  | zero => simp [liftRadialTreeWalk]
  | succ t ih =>
    let x := liftRadialTreeWalk T hTree hReg v₀ ξ s t
    change T.dist v₀ x = reflectDepth ξ t at ih
    change T.dist v₀ (treeStepFun T hTree hReg v₀ x (ξ t, s t)) =
      ((reflectDepth ξ t : ℤ) + ξ t).natAbs
    rcases hξ t with h | h | h <;> rw [h]
    · simp only [treeStepFun, show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte]
      by_cases hx : x = v₀
      · simp only [hx, ↓reduceIte]
        have hch : hTree.IsChild v₀ v₀ (rootChildEquiv T hTree hReg v₀ (s t).1).1 :=
          hTree.mem_childrenFinset_iff.mp (rootChildEquiv T hTree hReg v₀ (s t).1).2
        rw [hx, T.dist_self] at ih
        rw [(hTree.isChild_iff_adj_and_dist_eq.mp hch).2, T.dist_self]
        omega
      · simp only [hx, ↓reduceIte]
        have hpar := hTree.vertexLength_treeParent_add_one hx
        rw [vertexLength_def, vertexLength_def] at hpar
        have hx_pos : 0 < T.dist v₀ x := hTree.connected.pos_dist_of_ne (Ne.symm hx)
        omega
    · simp only [treeStepFun, ↓reduceIte, add_zero, Int.natAbs_natCast]; exact ih
    · simp only [treeStepFun, show (1 : ℤ) ≠ 0 by decide, show (1 : ℤ) ≠ -1 by decide, ↓reduceIte]
      by_cases hx : x = v₀
      · simp only [hx, ↓reduceDIte]
        have hch : hTree.IsChild v₀ v₀ (rootChildEquiv T hTree hReg v₀ (s t).1).1 :=
          hTree.mem_childrenFinset_iff.mp (rootChildEquiv T hTree hReg v₀ (s t).1).2
        rw [hx, T.dist_self] at ih
        rw [(hTree.isChild_iff_adj_and_dist_eq.mp hch).2, T.dist_self]
        omega
      · simp only [hx, ↓reduceDIte]
        have hch : hTree.IsChild v₀ x (nodeChildEquiv T hTree hReg hx (s t).2).1 :=
          hTree.mem_childrenFinset_iff.mp (nodeChildEquiv T hTree hReg hx (s t).2).2
        rw [(hTree.isChild_iff_adj_and_dist_eq.mp hch).2]; omega

private lemma bind_radialStep_uniformSeed_eq_gammaLazyStep {V : Type*} [DecidableEq V]
    (T : SimpleGraph V) [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d)
    (hReg : T.IsRegularOfDegree d) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (v₀ x : V) :
    ((radialStepPMF d hd γ hγ0 hγ1).bind fun z ↦
      (uniformTreeSeedPMF d hd).map fun s ↦ treeStepFun T hTree hReg v₀ x (z, s)) =
      gammaLazyStep T (deg_pos_of_regular T (by omega) hReg) γ hγ0 hγ1 x := by
  classical
  let hdeg := deg_pos_of_regular T (by omega) hReg
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hcard_seed : Fintype.card (treeSeed d) = d * (d - 1) := by
    simp [Fintype.card_prod]
  have hp_neg_enn : ENNReal.ofReal ((1 - γ) / d) = ENNReal.ofReal (1 - γ) * (d : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos hd_pos, ENNReal.ofReal_natCast, div_eq_mul_inv]
  have hp_pos_enn : ENNReal.ofReal ((1 - γ) * ((d : ℝ) - 1) / d) =
      ((d - 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (1 - γ) * (d : ℝ≥0∞)⁻¹) := by
    have hdc : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    rw [← hdc, ENNReal.ofReal_div_of_pos hd_pos, ENNReal.ofReal_mul (sub_nonneg.mpr hγ1),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm (ENNReal.ofReal _),
      mul_assoc]
  have hsum3 : ∀ f : ℤ → ℝ≥0∞, (∀ z ∉ ({-1, 0, 1} : Finset ℤ), f z = 0) →
      ∑' z : ℤ, f z = f (-1) + f 0 + f 1 := fun f hf ↦ by
    rw [tsum_eq_sum (s := ({-1, 0, 1} : Finset ℤ)) hf,
      Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
      Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton]
    ring
  ext u
  rw [PMF.bind_apply, hsum3 _ fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    simp [radialStepPMF, hz]]
  simp_rw [PMF.map_apply, tsum_fintype, uniformTreeSeedPMF, PMF.ofFintype_apply, hcard_seed]
  simp only [radialStepPMF, nnStepPMF_apply, show (0 : ℤ) ≠ -1 by decide,
    show (1 : ℤ) ≠ -1 by decide, show (1 : ℤ) ≠ 0 by decide, ↓reduceIte, gammaLazyStep_apply]
  have hreg_x : (T.degree x : ℝ≥0∞) = (d : ℝ≥0∞) := by rw [hReg x]
  rw [hreg_x]
  have hseed_inv : ((d * (d - 1) : ℕ) : ℝ≥0∞)⁻¹ = (d : ℝ≥0∞)⁻¹ * ((d - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
      (Or.inl (ENNReal.natCast_ne_top d)), mul_comm]
  by_cases hx : x = v₀
  · subst x
    have hsum_root : ∀ w : V, ∑ s : treeSeed d,
        (if w = (rootChildEquiv T hTree hReg v₀ s.1).1 then ((d * (d - 1) : ℕ) : ℝ≥0∞)⁻¹ else 0) =
        if w ∈ openNhd T v₀ then (d : ℝ≥0∞)⁻¹ else 0 := fun w ↦ by
      rw [Fintype.sum_prod_type]
      by_cases hw : w ∈ openNhd T v₀
      · have hch_w : w ∈ hTree.childrenFinset v₀ v₀ := by
          rw [hTree.mem_childrenFinset_iff, hTree.isChild_def]
          exact ⟨(mem_openNhd_iff T).mp hw, hTree.isAncestor_root v₀ w⟩
        let a₀ := (rootChildEquiv T hTree hReg v₀).symm ⟨w, hch_w⟩
        have huniq : ∀ a : Fin d, w = (rootChildEquiv T hTree hReg v₀ a).1 ↔ a = a₀ := fun a ↦ by
          refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [a₀]⟩
          exact (rootChildEquiv T hTree hReg v₀).eq_symm_apply.mpr (Subtype.ext h.symm)
        simp_rw [huniq]
        rw [Finset.sum_comm]
        simp only [hw, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hseed_inv]
        rw [mul_left_comm ((d - 1 : ℕ) : ℝ≥0∞), ENNReal.mul_inv_cancel
          (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top (d - 1)), mul_one]
      · have hnch : ∀ a : Fin d, w ≠ (rootChildEquiv T hTree hReg v₀ a).1 := fun a heq ↦ by
          have hc := hTree.mem_childrenFinset_iff.mp (rootChildEquiv T hTree hReg v₀ a).2
          exact hw (heq ▸ (mem_openNhd_iff T).mpr hc.adj)
        simp [hw, hnch]
    have h0 : ∑ s : treeSeed d, (if u = v₀ then ((d * (d - 1) : ℕ) : ℝ≥0∞)⁻¹ else 0) =
        if u = v₀ then 1 else 0 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul]
      by_cases huv : u = v₀
      · simp only [huv, ↓reduceIte]
        exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
          (ENNReal.natCast_ne_top _)
      · simp [huv]
    simp only [treeStepFun, ↓reduceIte, ↓reduceDIte, show (-1 : ℤ) ≠ 0 by decide,
      show (1 : ℤ) ≠ 0 by decide, show (1 : ℤ) ≠ -1 by decide]
    simp_rw [hsum_root, h0]
    by_cases huv : u = v₀
    · subst u; simp [mem_openNhd_iff]
    · by_cases huo : u ∈ openNhd T v₀
      · simp only [huv, ↓reduceIte, huo, mul_zero, add_zero]
        rw [← add_mul, ← ENNReal.ofReal_add (radialStep_probs_nonneg_and_sum hd hγ0 hγ1).1
          (radialStep_probs_nonneg_and_sum hd hγ0 hγ1).2.2.1,
          show (1 - γ) / d + (1 - γ) * (d - 1) / d = 1 - γ by field_simp [hd_pos.ne']; ring]
      · simp [huv, huo]
  · have hsum_ch : ∀ w : V, ∑ s : treeSeed d,
        (if w = (nodeChildEquiv T hTree hReg hx s.2).1 then
          ((d * (d - 1) : ℕ) : ℝ≥0∞)⁻¹ else 0) =
        if w ∈ hTree.childrenFinset v₀ x then ((d - 1 : ℕ) : ℝ≥0∞)⁻¹ else 0 := fun w ↦ by
      rw [Fintype.sum_prod_type]
      by_cases hw : w ∈ hTree.childrenFinset v₀ x
      · let b₀ := (nodeChildEquiv T hTree hReg hx).symm ⟨w, hw⟩
        have huniq : ∀ b : Fin (d - 1), w = (nodeChildEquiv T hTree hReg hx b).1 ↔ b = b₀ :=
          fun b ↦ ⟨fun h ↦ ((nodeChildEquiv T hTree hReg hx).symm_apply_eq.mpr
            (Subtype.ext h)).symm, fun h ↦ by subst h; simp [b₀]⟩
        simp only [hw, ↓reduceIte, huniq, Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hseed_inv, ← mul_assoc,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top d),
          one_mul]
      · have hnch : ∀ b : Fin (d - 1), w ≠ (nodeChildEquiv T hTree hReg hx b).1 := fun b heq ↦
          hw (heq ▸ (nodeChildEquiv T hTree hReg hx b).2)
        simp [hw, hnch]
    have hconst_sum : ∀ p : Prop, ∀ [Decidable p], ∑ _s : treeSeed d,
        (if p then ((d * (d - 1) : ℕ) : ℝ≥0∞)⁻¹ else 0) = if p then 1 else 0 := fun p _ ↦ by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul]
      split_ifs
      · exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
          (ENNReal.natCast_ne_top _)
      · simp
    simp only [treeStepFun, hx, ↓reduceIte, ↓reduceDIte, show (-1 : ℤ) ≠ 0 by decide,
      show (1 : ℤ) ≠ 0 by decide, show (1 : ℤ) ≠ -1 by decide]
    simp_rw [hsum_ch, hconst_sum]
    have hp_ch := hTree.isChild_treeParent hx
    by_cases hux : u = x
    · subst u
      have hne_par : x ≠ hTree.treeParent v₀ x := hp_ch.ne.symm
      have hnch : x ∉ hTree.childrenFinset v₀ x := fun hc ↦
        (hTree.mem_childrenFinset_iff.mp hc).ne rfl
      simp [hne_par, hnch]
    · by_cases hup : u = hTree.treeParent v₀ x
      · subst u
        have hpo : hTree.treeParent v₀ x ∈ openNhd T x :=
          (mem_openNhd_iff T).mpr hp_ch.adj.symm
        have hnch : hTree.treeParent v₀ x ∉ hTree.childrenFinset v₀ x := fun hc ↦ by
          have h1 := hp_ch.vertexLength_eq
          have h2 := (hTree.mem_childrenFinset_iff.mp hc).vertexLength_eq; omega
        simp [hux, hpo, hnch, hp_neg_enn]
      · by_cases huc : u ∈ hTree.childrenFinset v₀ x
        · have huo : u ∈ openNhd T x :=
            (mem_openNhd_iff T).mpr (hTree.mem_childrenFinset_iff.mp huc).adj
          simp only [hux, hup, huc, huo, ↓reduceIte, mul_zero, add_zero, zero_add]
          rw [hp_pos_enn, mul_assoc, mul_left_comm ((d - 1 : ℕ) : ℝ≥0∞),
            ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega))
              (ENNReal.natCast_ne_top (d - 1)), mul_one]
        · have huo : u ∉ openNhd T x := fun ho ↦ by
            rcases (hTree.adj_iff_isChild_or_isChild (o := v₀)).mp ((mem_openNhd_iff T).mp ho) with
              hc | hp
            · exact huc (hTree.mem_childrenFinset_iff.mpr hc)
            · exact hup (hTree.isAncestor_treeParent_of_isChild hp).symm
          simp [hux, hup, huc, huo]

private lemma liftRadialTreeWalk_law {V : Type*} [DecidableEq V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V) [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (v₀ : V)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {ξ : Ω₀ → ℕ → ℤ} (hξ_m : Measurable ξ)
    (hξ_law : P₀.map ξ = Measure.infinitePi fun _ : ℕ ↦
      (radialStepPMF d hd γ hγ0 hγ1).toMeasure) :
    let μ_s : Measure (ℕ → treeSeed d) :=
      Measure.infinitePi fun _ : ℕ ↦ (uniformTreeSeedPMF d hd).toMeasure
    Measurable (fun p : Ω₀ × (ℕ → treeSeed d) ↦ liftRadialTreeWalk T hTree hReg v₀ (ξ p.1) p.2) ∧
      (P₀.prod μ_s).map (fun p : Ω₀ × (ℕ → treeSeed d) ↦
        liftRadialTreeWalk T hTree hReg v₀ (ξ p.1) p.2) =
      gammaLazyWalkMeasure T (deg_pos_of_regular T (by omega) hReg) γ hγ0 hγ1 v₀ := by
  intro μ_s
  let hdeg := deg_pos_of_regular T (by omega) hReg
  let μ_step : Measure (ℕ → ℤ) :=
    Measure.infinitePi fun _ : ℕ ↦ (radialStepPMF d hd γ hγ0 hγ1).toMeasure
  let lift : (ℕ → ℤ) × (ℕ → treeSeed d) → (ℕ → V) :=
    fun q ↦ liftRadialTreeWalk T hTree hReg v₀ q.1 q.2
  have hlift_m : Measurable lift := Measurable.of_eval fun t ↦ by
    induction t with
    | zero => simp [lift, liftRadialTreeWalk, measurable_const]
    | succ t ih =>
      exact (measurable_of_countable (fun p : V × (ℤ × treeSeed d) ↦
        treeStepFun T hTree hReg v₀ p.1 p.2)).comp (ih.prodMk
        (((measurable_pi_apply t).comp measurable_fst).prodMk
          ((measurable_pi_apply t).comp measurable_snd)))
  have hcomp : (fun p : Ω₀ × (ℕ → treeSeed d) ↦ liftRadialTreeWalk T hTree hReg v₀ (ξ p.1) p.2) =
      lift ∘ Prod.map ξ id := rfl
  refine ⟨hlift_m.comp (hξ_m.prodMap measurable_id), ?_⟩
  rw [hcomp, ← Measure.map_map hlift_m (hξ_m.prodMap measurable_id),
    ← Measure.map_prod_map P₀ μ_s hξ_m measurable_id, Measure.map_id, hξ_law]
  change (μ_step.prod μ_s).map lift = gammaLazyWalkMeasure T hdeg γ hγ0 hγ1 v₀
  rw [gammaLazyWalkMeasure_def]
  refine eq_inhomogWalkMeasure_of_map_frestrictLe fun n ↦ ?_
  rw [Measure.map_map (Preorder.measurable_frestrictLe n) hlift_m]
  let ν : Measure ((ℕ → ℤ) × (ℕ → treeSeed d)) := μ_step.prod μ_s
  let μ₀ := inhomogWalkMeasure (fun _ ↦ gammaLazyStep T hdeg γ hγ0 hγ1) v₀
  induction n with
  | zero =>
    let e0 := MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ V)
    have hdef : ((default : Finset.Iic 0) : ℕ) = 0 := congrArg Subtype.val
      (Subsingleton.elim (default : Finset.Iic 0) ⟨0, Finset.mem_Iic.mpr le_rfl⟩)
    have hL : (ν.map (Preorder.frestrictLe 0 ∘ lift)).map e0 = Measure.dirac v₀ := by
      rw [Measure.map_map e0.measurable ((Preorder.measurable_frestrictLe 0).comp hlift_m),
        show ⇑e0 ∘ (Preorder.frestrictLe 0 ∘ lift) = fun _ ↦ v₀ from
          funext fun _ ↦ by simp [e0, Preorder.frestrictLe, lift, hdef, liftRadialTreeWalk],
        Measure.map_const, measure_univ, one_smul]
    have hR : (μ₀.map (Preorder.frestrictLe 0)).map e0 = Measure.dirac v₀ := by
      rw [Measure.map_map e0.measurable (Preorder.measurable_frestrictLe 0),
        show ⇑e0 ∘ Preorder.frestrictLe 0 = fun x : ℕ → V ↦ x 0 from
          funext fun _ ↦ by simp [e0, Preorder.frestrictLe, hdef],
        map_eval_inhomogWalkMeasure, inhomogDist_zero, PMF.toMeasure_pure]
    simpa [Measure.map_map, e0.measurable, e0.symm.measurable] using
      congrArg (Measure.map e0.symm) (hL.trans hR.symm)
  | succ n ih =>
    let e : (Finset.Iic (n + 1) → V) ≃ᵐ ((Finset.Iic n → V) × V) :=
      { toFun := fun y ↦ (fun i ↦ y ⟨i.1, Finset.mem_Iic.mpr
            ((Finset.mem_Iic.mp i.2).trans (Nat.le_succ n))⟩,
          y ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩)
        invFun := fun p i ↦ if h : i.1 ≤ n then p.1 ⟨i.1, Finset.mem_Iic.mpr h⟩ else p.2
        left_inv := fun y ↦ by
          ext i; dsimp; split_ifs with h
          · rfl
          · have := Finset.mem_Iic.mp i.2
            rw [show i = ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩ from Subtype.ext (by dsimp; omega)]
        right_inv := fun p ↦ by
          ext i <;> [simp [Finset.mem_Iic.mp i.2]; (dsimp; rw [dite_eq_right]; omega)]
        measurable_toFun := measurable_of_countable _
        measurable_invFun := measurable_of_countable _ }
    let Φ : (Finset.Iic n → V) × (ℤ × treeSeed d) → (Finset.Iic n → V) × V :=
      fun p ↦ (p.1, treeStepFun T hTree hReg v₀ (p.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩) p.2)
    let κ := (ProbabilityTheory.Kernel.ofPMF (gammaLazyStep T hdeg γ hγ0 hγ1)).comap
      (fun y : Finset.Iic n → V ↦ y ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)
    let pairPMF : PMF (ℤ × treeSeed d) :=
      (radialStepPMF d hd γ hγ0 hγ1).bind fun z ↦ (uniformTreeSeedPMF d hd).map (z, ·)
    have hpair_law : ν.map (fun q : (ℕ → ℤ) × (ℕ → treeSeed d) ↦ (q.1 n, q.2 n)) =
        pairPMF.toMeasure := by
      have hmp : ν.map (fun q : (ℕ → ℤ) × (ℕ → treeSeed d) ↦ (q.1 n, q.2 n)) =
          (μ_step.map (fun ξ ↦ ξ n)).prod (μ_s.map (fun s ↦ s n)) := by
        rw [show (fun q : (ℕ → ℤ) × (ℕ → treeSeed d) ↦ (q.1 n, q.2 n)) =
          Prod.map (fun ξ : ℕ → ℤ ↦ ξ n) (fun s : ℕ → treeSeed d ↦ s n) from rfl]
        exact (Measure.map_prod_map μ_step μ_s (measurable_pi_apply n)
          (measurable_pi_apply n)).symm
      rw [hmp, (measurePreserving_eval_infinitePi _ n).map_eq,
        (measurePreserving_eval_infinitePi _ n).map_eq]
      ext A hA
      rw [Measure.prod_apply hA, PMF.toMeasure_bind,
        Measure.bind_apply hA (measurable_of_countable _).aemeasurable]
      refine lintegral_congr fun z ↦ ?_
      rw [ProbabilityTheory.Kernel.ofPMF_apply,
        ← PMF.toMeasure_map (Prod.mk z) (uniformTreeSeedPMF d hd) (measurable_of_countable _),
        Measure.map_apply (measurable_of_countable _) hA]
    have hind : IndepFun (Preorder.frestrictLe n ∘ lift)
        (fun q : (ℕ → ℤ) × (ℕ → treeSeed d) ↦ (q.1 n, q.2 n)) ν := by
      let seed₀ : treeSeed d := (⟨0, by omega⟩, ⟨0, by omega⟩)
      let g : (Finset.range n → ℤ) × (Finset.range n → treeSeed d) → (Finset.Iic n → V) :=
        fun p i ↦ liftRadialTreeWalk T hTree hReg v₀
          (fun j ↦ if hj : j ∈ Finset.range n then p.1 ⟨j, hj⟩ else 0)
          (fun j ↦ if hj : j ∈ Finset.range n then p.2 ⟨j, hj⟩ else seed₀) i.1
      have hlift_eq : ∀ (ξ : ℕ → ℤ) (s : ℕ → treeSeed d) (m : ℕ), m ≤ n →
          liftRadialTreeWalk T hTree hReg v₀ ξ s m =
            liftRadialTreeWalk T hTree hReg v₀
              (fun j ↦ if j ∈ Finset.range n then ξ j else 0)
              (fun j ↦ if j ∈ Finset.range n then s j else seed₀) m := by
        intro ξ s m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [liftRadialTreeWalk, ihm (by omega), Finset.mem_range,
            show m < n by omega, ↓reduceIte]
      have hfactor : Preorder.frestrictLe n ∘ lift =
          fun q ↦ g ((Finset.range n).restrict q.1, (Finset.range n).restrict q.2) := by
        ext q i; exact hlift_eq q.1 q.2 i.1 (Finset.mem_Iic.mp i.2)
      let X₁ : (ℕ → ℤ) → (Finset.range n → ℤ) := (Finset.range n).restrict
      let Y₁ : (ℕ → ℤ) → ℤ := fun ξ ↦ ξ n
      let X₂ : (ℕ → treeSeed d) → (Finset.range n → treeSeed d) := (Finset.range n).restrict
      let Y₂ : (ℕ → treeSeed d) → treeSeed d := fun s ↦ s n
      have hind₁ : IndepFun X₁ Y₁ μ_step := by
        have hi := (iIndepFun_infinitePi (P := fun _ ↦ (radialStepPMF d hd γ hγ0 hγ1).toMeasure)
          fun _ : ℕ ↦ (measurable_id (α := ℤ))).indepFun_finset
          (Finset.range n) {n} (by simp) fun _ ↦ measurable_pi_apply _
        exact hi.comp measurable_id (measurable_pi_apply ⟨n, Finset.mem_singleton_self n⟩)
      have hind₂ : IndepFun X₂ Y₂ μ_s := by
        have hi := (iIndepFun_infinitePi (P := fun _ ↦ (uniformTreeSeedPMF d hd).toMeasure)
          fun _ : ℕ ↦ (measurable_id (α := treeSeed d))).indepFun_finset
          (Finset.range n) {n} (by simp) fun _ ↦ measurable_pi_apply _
        exact hi.comp measurable_id (measurable_pi_apply ⟨n, Finset.mem_singleton_self n⟩)
      have hX₁ : Measurable X₁ := measurable_restrict _
      have hY₁ : Measurable Y₁ := measurable_pi_apply n
      have hX₂ : Measurable X₂ := measurable_restrict _
      have hY₂ : Measurable Y₂ := measurable_pi_apply n
      rw [indepFun_iff_measure_inter_preimage_eq_mul]
      intro A B hA hB
      have hm_A : MeasurableSet ((Preorder.frestrictLe n ∘ lift) ⁻¹' A) :=
        hA.preimage ((Preorder.measurable_frestrictLe n).comp hlift_m)
      have hm_B : MeasurableSet ((fun q : (ℕ → ℤ) × (ℕ → treeSeed d) ↦ (q.1 n, q.2 n)) ⁻¹' B) :=
        hB.preimage (((measurable_pi_apply n).comp measurable_fst).prodMk
          ((measurable_pi_apply n).comp measurable_snd))
      have hg_m : Measurable g := measurable_of_countable _
      let u : (Finset.range n → ℤ) → ℝ≥0∞ := fun a ↦ μ_s {s | g (a, X₂ s) ∈ A}
      let v : ℤ → ℝ≥0∞ := fun b ↦ μ_s {s | (b, Y₂ s) ∈ B}
      have hu : Measurable u := measurable_of_countable u
      have hv : Measurable v := measurable_of_countable v
      have hslice_inter : ∀ ξ : ℕ → ℤ,
          μ_s (Prod.mk ξ ⁻¹' ((Preorder.frestrictLe n ∘ lift) ⁻¹' A ∩
            (fun q : (ℕ → ℤ) × (ℕ → treeSeed d) ↦ (q.1 n, q.2 n)) ⁻¹' B)) =
            u (X₁ ξ) * v (Y₁ ξ) := fun ξ ↦ by
        have h1 : Prod.mk ξ ⁻¹' (Preorder.frestrictLe n ∘ lift) ⁻¹' A =
            X₂ ⁻¹' {w | g (X₁ ξ, w) ∈ A} := by rw [hfactor]; rfl
        have h2 : Prod.mk ξ ⁻¹' (fun q : (ℕ → ℤ) × (ℕ → treeSeed d) ↦ (q.1 n, q.2 n)) ⁻¹' B =
            Y₂ ⁻¹' {w | (Y₁ ξ, w) ∈ B} := rfl
        rw [Set.preimage_inter, h1, h2]
        exact (indepFun_iff_measure_inter_preimage_eq_mul.mp hind₂) _ _
          ((hg_m.comp (measurable_const.prodMk measurable_id)) hA)
          ((measurable_const.prodMk measurable_id) hB)
      have hslice_A : ∀ ξ : ℕ → ℤ,
          μ_s (Prod.mk ξ ⁻¹' ((Preorder.frestrictLe n ∘ lift) ⁻¹' A)) = u (X₁ ξ) := fun ξ ↦ by
        rw [hfactor]; rfl
      have hslice_B : ∀ ξ : ℕ → ℤ,
          μ_s (Prod.mk ξ ⁻¹' ((fun q : (ℕ → ℤ) × (ℕ → treeSeed d) ↦ (q.1 n, q.2 n)) ⁻¹' B)) =
            v (Y₁ ξ) := fun _ ↦ rfl
      rw [Measure.prod_apply (hm_A.inter hm_B), Measure.prod_apply hm_A, Measure.prod_apply hm_B,
        lintegral_congr hslice_inter, lintegral_congr hslice_A, lintegral_congr hslice_B]
      have hmul_eq : ∫⁻ ξ, u (X₁ ξ) * v (Y₁ ξ) ∂μ_step =
          ∫⁻ p : (Finset.range n → ℤ) × ℤ, u p.1 * v p.2
            ∂(μ_step.map (fun ξ ↦ (X₁ ξ, Y₁ ξ))) :=
        (lintegral_map ((hu.comp measurable_fst).mul (hv.comp measurable_snd))
          (hX₁.prodMk hY₁)).symm
      rw [hmul_eq, (indepFun_iff_map_prod_eq_prod_map_map hX₁.aemeasurable hY₁.aemeasurable).mp
        hind₁, lintegral_prod_mul hu.aemeasurable hv.aemeasurable,
        lintegral_map hu hX₁, lintegral_map hv hY₁]
    have hprod_map : ν.map (fun q ↦ (Preorder.frestrictLe n (lift q), (q.1 n, q.2 n))) =
        (μ₀.map (Preorder.frestrictLe n)).prod pairPMF.toMeasure := by
      have hm := (indepFun_iff_map_prod_eq_prod_map_map ((Preorder.measurable_frestrictLe n).comp
          hlift_m).aemeasurable (((measurable_pi_apply n).comp measurable_fst).prodMk
            ((measurable_pi_apply n).comp measurable_snd)).aemeasurable).mp hind
      change ν.map (fun q ↦ (Preorder.frestrictLe n (lift q), (q.1 n, q.2 n))) =
        (ν.map (Preorder.frestrictLe n ∘ lift)).prod
          (ν.map (fun q : (ℕ → ℤ) × (ℕ → treeSeed d) ↦ (q.1 n, q.2 n))) at hm
      rw [ih, hpair_law] at hm
      exact hm
    have hL : (ν.map (Preorder.frestrictLe (n + 1) ∘ lift)).map e =
        ((μ₀.map (Preorder.frestrictLe n)).prod pairPMF.toMeasure).map Φ := by
      rw [Measure.map_map e.measurable ((Preorder.measurable_frestrictLe (n + 1)).comp hlift_m),
        show ⇑e ∘ (Preorder.frestrictLe (n + 1) ∘ lift) =
            Φ ∘ (fun q ↦ (Preorder.frestrictLe n (lift q), (q.1 n, q.2 n))) from by
          funext q; ext i; · rfl
          · simp [e, Φ, Preorder.frestrictLe, lift, liftRadialTreeWalk],
        ← hprod_map]
      exact (Measure.map_map (measurable_of_countable Φ)
        (((Preorder.measurable_frestrictLe n).comp hlift_m).prodMk
          (((measurable_pi_apply n).comp measurable_fst).prodMk
            ((measurable_pi_apply n).comp measurable_snd)))).symm
    have hR : (μ₀.map (Preorder.frestrictLe (n + 1))).map e =
        (μ₀.map (Preorder.frestrictLe n)) ⊗ₘ κ := by
      rw [Measure.map_map e.measurable (Preorder.measurable_frestrictLe (n + 1)),
        show ⇑e ∘ Preorder.frestrictLe (n + 1) =
            fun x : ℕ → V ↦ (Preorder.frestrictLe n x, x (n + 1)) from by ext x <;> rfl,
        map_frestrictLe_inhomogWalkMeasure_succ]
    have hLR : ((μ₀.map (Preorder.frestrictLe n)).prod pairPMF.toMeasure).map Φ =
        (μ₀.map (Preorder.frestrictLe n)) ⊗ₘ κ := by
      ext s hs
      rw [Measure.map_apply (measurable_of_countable Φ) hs,
        Measure.prod_apply (hs.preimage (measurable_of_countable Φ)), Measure.compProd_apply hs]
      refine lintegral_congr fun y ↦ ?_
      rw [ProbabilityTheory.Kernel.comap_apply, ProbabilityTheory.Kernel.ofPMF_apply]
      have hbind_y : pairPMF.map (fun p : ℤ × treeSeed d ↦
            treeStepFun T hTree hReg v₀ (y ⟨n, Finset.mem_Iic.mpr le_rfl⟩) p) =
          gammaLazyStep T hdeg γ hγ0 hγ1 (y ⟨n, Finset.mem_Iic.mpr le_rfl⟩) := by
        dsimp only [pairPMF]
        rw [PMF.map_bind]
        simp_rw [PMF.map_comp]
        exact bind_radialStep_uniformSeed_eq_gammaLazyStep T hTree hd hReg γ hγ0 hγ1 v₀ _
      change pairPMF.toMeasure ((fun p : ℤ × treeSeed d ↦
            treeStepFun T hTree hReg v₀ (y ⟨n, Finset.mem_Iic.mpr le_rfl⟩) p) ⁻¹'
            (Prod.mk y ⁻¹' s)) =
        (gammaLazyStep T hdeg γ hγ0 hγ1 (y ⟨n, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure
          (Prod.mk y ⁻¹' s)
      have hm_eq := PMF.toMeasure_map
        (fun p : ℤ × treeSeed d ↦
          treeStepFun T hTree hReg v₀ (y ⟨n, Finset.mem_Iic.mpr le_rfl⟩) p)
        pairPMF (measurable_of_countable _)
      rw [← Measure.map_apply (measurable_of_countable _) (measurable_prodMk_left hs),
        hm_eq, hbind_y]
    simpa [Measure.map_map, e.measurable, e.symm.measurable] using
      congrArg (Measure.map e.symm) ((hL.trans hLR).trans hR.symm)

/-- Measure-preserving lift of a process coupling `(W, W')` of biased lazy nearest-neighbor walks on
`ℤ` started at `0` to a process coupling `(X, X')` of `γ`-lazy walks on any locally finite
`d`-regular tree (`d ≥ 2`), preserving the exact reflected radial depth representation. -/
theorem lift_nnWalk_coupling_to_tree.{u, v} {V : Type u} [DecidableEq V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] (T : SimpleGraph V) [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hd : 2 ≤ d) (hReg : T.IsRegularOfDegree d)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (v₀ : V)
    {Ω₀ : Type v} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} {W W' : Ω₀ → ℕ → ℤ}
    (hcp : IsProcessCoupling P₀
      (nnWalkMeasure ((1 - γ) / d) γ ((1 - γ) * (d - 1) / d)
        (radialStep_probs_nonneg_and_sum hd hγ0 hγ1).1 hγ0
        (radialStep_probs_nonneg_and_sum hd hγ0 hγ1).2.2.1
        (radialStep_probs_nonneg_and_sum hd hγ0 hγ1).2.2.2 0)
      (nnWalkMeasure ((1 - γ) / d) γ ((1 - γ) * (d - 1) / d)
        (radialStep_probs_nonneg_and_sum hd hγ0 hγ1).1 hγ0
        (radialStep_probs_nonneg_and_sum hd hγ0 hγ1).2.2.1
        (radialStep_probs_nonneg_and_sum hd hγ0 hγ1).2.2.2 0)
      W W') :
    ∃ (Ω : Type v) (_ : MeasurableSpace Ω) (P : Measure Ω) (proj : Ω → Ω₀) (X X' : Ω → ℕ → V),
      MeasurePreserving proj P P₀ ∧
      IsProcessCoupling P
        (gammaLazyWalkMeasure T (deg_pos_of_regular T (by omega) hReg) γ hγ0 hγ1 v₀)
        (gammaLazyWalkMeasure T (deg_pos_of_regular T (by omega) hReg) γ hγ0 hγ1 v₀) X X' ∧
      ∀ᵐ ω ∂P, ∀ t : ℕ,
        T.dist v₀ (X ω t) = reflectDepth (fun k ↦ W (proj ω) (k + 1) - W (proj ω) k) t ∧
        T.dist v₀ (X' ω t) = reflectDepth (fun k ↦ W' (proj ω) (k + 1) - W' (proj ω) k) t ∧
        W (proj ω) t = ∑ k ∈ Finset.range t, (W (proj ω) (k + 1) - W (proj ω) k) ∧
        W' (proj ω) t = ∑ k ∈ Finset.range t, (W' (proj ω) (k + 1) - W' (proj ω) k) ∧
        (W (proj ω) (t + 1) - W (proj ω) t) ∈ ({-1, 0, 1} : Set ℤ) ∧
        (W' (proj ω) (t + 1) - W' (proj ω) t) ∈ ({-1, 0, 1} : Set ℤ) := by
  let hdeg := deg_pos_of_regular T (by omega) hReg
  obtain ⟨hP₀, hW_m, hW'_m, hW_law, hW'_law⟩ := (isProcessCoupling_iff P₀ _ _ W W').mp hcp
  let μ_s : Measure (ℕ → treeSeed d) :=
    Measure.infinitePi fun _ : ℕ ↦ (uniformTreeSeedPMF d hd).toMeasure
  let μ_step : Measure (ℕ → ℤ) :=
    Measure.infinitePi fun _ : ℕ ↦ (radialStepPMF d hd γ hγ0 hγ1).toMeasure
  let diffSeq : (ℕ → ℤ) → (ℕ → ℤ) := fun w k ↦ w (k + 1) - w k
  let sumSeq : (ℕ → ℤ) → (ℕ → ℤ) := fun ξ t ↦ 0 + ∑ k ∈ Finset.range t, ξ k
  have hdiff_m : Measurable diffSeq := Measurable.of_eval fun k ↦
    (measurable_pi_apply (k + 1)).sub (measurable_pi_apply k)
  have hsum_m : Measurable sumSeq := Measurable.of_eval fun t ↦
    measurable_const.add (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k)
  have hds_id : diffSeq ∘ sumSeq = id := by
    ext ξ k; dsimp [diffSeq, sumSeq]; rw [Finset.sum_range_succ]; ring
  have hnn_eq : nnWalkMeasure ((1 - γ) / d) γ ((1 - γ) * (d - 1) / d)
      (radialStep_probs_nonneg_and_sum hd hγ0 hγ1).1 hγ0
      (radialStep_probs_nonneg_and_sum hd hγ0 hγ1).2.2.1
      (radialStep_probs_nonneg_and_sum hd hγ0 hγ1).2.2.2 0 = μ_step.map sumSeq :=
    (infinitePi_nnStep_map_walk _ _ _ _ _ _ _ 0).symm
  have hξ_law : P₀.map (diffSeq ∘ W) = μ_step := by
    rw [← Measure.map_map hdiff_m hW_m, hW_law, hnn_eq, Measure.map_map hdiff_m hsum_m,
      hds_id, Measure.map_id]
  have hξ'_law : P₀.map (diffSeq ∘ W') = μ_step := by
    rw [← Measure.map_map hdiff_m hW'_m, hW'_law, hnn_eq, Measure.map_map hdiff_m hsum_m,
      hds_id, Measure.map_id]
  obtain ⟨hX₁_m, hX₁_law⟩ := liftRadialTreeWalk_law T hTree hd hReg γ hγ0 hγ1 v₀
    (hdiff_m.comp hW_m) hξ_law
  obtain ⟨hX₂_m, hX₂_law⟩ := liftRadialTreeWalk_law T hTree hd hReg γ hγ0 hγ1 v₀
    (hdiff_m.comp hW'_m) hξ'_law
  let Ω := Ω₀ × (ℕ → treeSeed d) × (ℕ → treeSeed d)
  let P : Measure Ω := P₀.prod (μ_s.prod μ_s)
  let p₁ : Ω → Ω₀ × (ℕ → treeSeed d) := Prod.map id Prod.fst
  let p₂ : Ω → Ω₀ × (ℕ → treeSeed d) := Prod.map id Prod.snd
  have hp₁ : MeasurePreserving p₁ P (P₀.prod μ_s) :=
    (MeasurePreserving.id P₀).prod (measurePreserving_fst (μ := μ_s) (ν := μ_s))
  have hp₂ : MeasurePreserving p₂ P (P₀.prod μ_s) :=
    (MeasurePreserving.id P₀).prod (measurePreserving_snd (μ := μ_s) (ν := μ_s))
  let X : Ω → ℕ → V := fun q ↦ liftRadialTreeWalk T hTree hReg v₀ (diffSeq (W q.1)) q.2.1
  let X' : Ω → ℕ → V := fun q ↦ liftRadialTreeWalk T hTree hReg v₀ (diffSeq (W' q.1)) q.2.2
  have hX_m : Measurable X := hX₁_m.comp hp₁.measurable
  have hX'_m : Measurable X' := hX₂_m.comp hp₂.measurable
  have hX_law : P.map X = gammaLazyWalkMeasure T hdeg γ hγ0 hγ1 v₀ := by
    change P.map ((fun p : Ω₀ × (ℕ → treeSeed d) ↦
      liftRadialTreeWalk T hTree hReg v₀ ((diffSeq ∘ W) p.1) p.2) ∘ p₁) = _
    rw [← Measure.map_map hX₁_m hp₁.measurable, hp₁.map_eq, hX₁_law]
  have hX'_law : P.map X' = gammaLazyWalkMeasure T hdeg γ hγ0 hγ1 v₀ := by
    change P.map ((fun p : Ω₀ × (ℕ → treeSeed d) ↦
      liftRadialTreeWalk T hTree hReg v₀ ((diffSeq ∘ W') p.1) p.2) ∘ p₂) = _
    rw [← Measure.map_map hX₂_m hp₂.measurable, hp₂.map_eq, hX₂_law]
  have hae_w0 : ∀ᵐ ω₀ ∂P₀, W ω₀ 0 = 0 ∧ W' ω₀ 0 = 0 := by
    have h1 : ∀ᵐ ω₀ ∂P₀, W ω₀ 0 = 0 := by
      have hm0 : MeasurableSet ({w : ℕ → ℤ | w 0 = 0} : Set (ℕ → ℤ)) :=
        (measurable_pi_apply 0) (measurableSet_singleton 0)
      rw [← ae_map_iff hW_m.aemeasurable hm0, hW_law, hnn_eq,
        ae_map_iff hsum_m.aemeasurable hm0]
      exact ae_of_all _ fun _ ↦ by simp [sumSeq]
    have h2 : ∀ᵐ ω₀ ∂P₀, W' ω₀ 0 = 0 := by
      have hm0 : MeasurableSet ({w : ℕ → ℤ | w 0 = 0} : Set (ℕ → ℤ)) :=
        (measurable_pi_apply 0) (measurableSet_singleton 0)
      rw [← ae_map_iff hW'_m.aemeasurable hm0, hW'_law, hnn_eq,
        ae_map_iff hsum_m.aemeasurable hm0]
      exact ae_of_all _ fun _ ↦ by simp [sumSeq]
    exact h1.and h2
  have hae_step : ∀ᵐ ω₀ ∂P₀,
      (∀ t, diffSeq (W ω₀) t ∈ ({-1, 0, 1} : Set ℤ)) ∧
      (∀ t, diffSeq (W' ω₀) t ∈ ({-1, 0, 1} : Set ℤ)) := by
    have hae_mem := fun (Z : Ω₀ → ℕ → ℤ) (hZm : Measurable Z)
        (hZl : P₀.map (diffSeq ∘ Z) = μ_step) ↦
      ae_all_iff.mpr fun t ↦ by
        have hcomp : P₀.map (fun ω₀ ↦ diffSeq (Z ω₀) t) =
            (radialStepPMF d hd γ hγ0 hγ1).toMeasure := by
          change P₀.map ((fun ξ : ℕ → ℤ ↦ ξ t) ∘ (diffSeq ∘ Z)) = _
          rw [← Measure.map_map (measurable_pi_apply t) (hdiff_m.comp hZm), hZl,
            (measurePreserving_eval_infinitePi _ t).map_eq]
        have hmp : MeasurePreserving (fun ω₀ ↦ diffSeq (Z ω₀) t) P₀
            (radialStepPMF d hd γ hγ0 hγ1).toMeasure :=
          ⟨(measurable_pi_apply t).comp (hdiff_m.comp hZm), hcomp⟩
        exact hmp.quasiMeasurePreserving.ae (nnStep_ae_mem _ _ _ _)
    exact (hae_mem W hW_m hξ_law).and (hae_mem W' hW'_m hξ'_law)
  have hproj : MeasurePreserving (Prod.fst : Ω → Ω₀) P P₀ :=
    measurePreserving_fst (μ := P₀) (ν := μ_s.prod μ_s)
  refine ⟨Ω, inferInstance, P, Prod.fst, X, X', hproj,
    (isProcessCoupling_iff P _ _ X X').mpr ⟨inferInstance, hX_m, hX'_m, hX_law, hX'_law⟩, ?_⟩
  filter_upwards [hproj.quasiMeasurePreserving.ae (hae_w0.and hae_step)] with q
    ⟨⟨hw0, hw'0⟩, hst, hst'⟩
  intro t
  have hsum_w : ∀ (w : ℕ → ℤ), w 0 = 0 → ∀ n : ℕ,
      w n = ∑ k ∈ Finset.range n, (w (k + 1) - w k) := fun w h0 n ↦ by
    induction n with
    | zero => simpa using h0
    | succ n ihn => rw [Finset.sum_range_succ, ← ihn]; ring
  exact ⟨dist_liftRadialTreeWalk_eq_reflectDepth T hTree hd hReg v₀ hst q.2.1 t,
    dist_liftRadialTreeWalk_eq_reflectDepth T hTree hd hReg v₀ hst' q.2.2 t,
    hsum_w (W q.1) hw0 t, hsum_w (W' q.1) hw'0 t, hst t, hst' t⟩

end TreeLiftCoupling

end Papers.arxiv_2302_00760
