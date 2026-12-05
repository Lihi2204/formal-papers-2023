module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Marion, Raphaël Berthier,
   "Leveraging the two timescale regime to demonstrate convergence of neural networks",
   arXiv:2304.09576 (v1), https://arxiv.org/abs/2304.09576. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2304_09576.Defs
public import Papers.arxiv_2304_09576.TargetAndActivation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Measure.Prod

/-!
# High-Probability $D$-Good Uniform Initialization (`arXiv:2304.09576`)

High-probability guarantee that i.i.d. uniform neuron positions on $[0, 1]$ satisfy the $D$-good
initialization conditions (`IsGoodInit`) for Pierre Marion and Raphaël
Berthier, *"Leveraging the two-timescale regime to demonstrate convergence of neural networks"*
(`arXiv:2304.09576v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Uniform coordinate helpers and measurability** (`measure_preimage_of_isUniform_Icc`,
   `ae_mem_Icc_of_isUniform`, `measurableSet_isGoodInit`, `nullMeasurableSet_isGoodInit`):
   pushforward identities on $[0, 1]$ and Borel / null-measurability of $D$-goodness.
2. **Lemma 10 (`\label{lemma:good}`, `main.tex:957-1025`)** (`prob_not_isGoodInit_le`,
   `prob_isGoodInit_ge`, `prob_real_isGoodInit_ge`): when
   $m \ge \frac{6}{\Delta v}(4 + \log n + \log(1/\delta))$ and $D = \frac{\delta}{6(m+1)^2}$,
   i.i.d. uniform positions $u \in [0, 1]^m$ are $D$-good with probability at least $1 - \delta$,
   proved via the three-event decomposition into piece counts, minimum neuron gap $\Delta(u)$,
   and flanking-neuron symmetry around interior discontinuities.
3. **Canonical probability space witness** (`uniformPosMeasure`,
   `isProbabilityMeasure_uniformPosMeasure`, `iIndepFun_uniformPosMeasure`,
   `isUniform_uniformPosMeasure`, `exists_isGoodInit`): product uniform distribution on
   `PosVec m` witnessing non-vacuity of the initialization hypotheses.

## Main declarations

* `Papers.arxiv_2304_09576.ae_mem_Icc_of_isUniform`
* `Papers.arxiv_2304_09576.nullMeasurableSet_isGoodInit`
* `Papers.arxiv_2304_09576.prob_not_isGoodInit_le`
* `Papers.arxiv_2304_09576.prob_isGoodInit_ge`,
  `Papers.arxiv_2304_09576.prob_real_isGoodInit_ge`
* `Papers.arxiv_2304_09576.uniformPosMeasure`,
  `Papers.arxiv_2304_09576.exists_isGoodInit`

## Source correspondence

- `main.tex` (`arXiv:2304.09576v1`): Definition 1
  (`\label{def:piecewise-constant}`, `main.tex:174-187`), Definition 2 (`\label{def:good}`,
  `main.tex:393-401`), and Appendix A (`\label{lemma:good}`, `main.tex:957-1025`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_09576

open Filter Function MeasureTheory Metric Set
open scoped BigOperators ENNReal Topology

/-! ## 1. Uniform Coordinates on `[0, 1]` and Measurability of `IsGoodInit` -/

/-- For a random variable uniformly distributed on `[0, 1]`, the preimage of any measurable set
`s` has probability equal to the Lebesgue measure of `[0, 1] ∩ s`. -/
theorem measure_preimage_of_isUniform_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : pdf.IsUniform X (Icc (0 : ℝ) 1) P volume) {s : Set ℝ}
    (hs : MeasurableSet s) :
    P (X ⁻¹' s) = volume (Icc (0 : ℝ) 1 ∩ s) := by
  rw [hX.measure_preimage hs, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, div_one]

/-- The pushforward of `P` under a uniform random variable on `[0, 1]` equals `volume`
restricted to `[0, 1]`. -/
theorem map_eq_restrict_Icc_of_isUniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : pdf.IsUniform X (Icc (0 : ℝ) 1) P volume) :
    P.map X = volume.restrict (Icc (0 : ℝ) 1) := by
  rw [hX.map_eq, ProbabilityTheory.cond, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
    inv_one, one_smul]

/-- A random variable uniformly distributed on `[0, 1]` takes values in `[0, 1]` almost surely. -/
theorem ae_mem_Icc_of_isUniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : pdf.IsUniform X (Icc (0 : ℝ) 1) P volume) :
    ∀ᵐ ω ∂P, X ω ∈ Icc (0 : ℝ) 1 := by
  rw [ae_iff]
  change P (X ⁻¹' (Icc (0 : ℝ) 1)ᶜ) = 0
  rw [measure_preimage_of_isUniform_Icc hX measurableSet_Icc.compl, inter_compl_self,
    measure_empty]

/-- If every coordinate of `u : Ω → PosVec m` is uniform on `[0, 1]`, then `u ω ∈ [0, 1]^m`
almost surely. -/
theorem ae_mem_unitCubePos_of_isUniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {u : Ω → PosVec m}
    (hunif : ∀ j : Fin m, pdf.IsUniform (fun ω ↦ u ω j) (Icc (0 : ℝ) 1) P volume) :
    ∀ᵐ ω ∂P, u ω ∈ unitCubePos m := by
  have hcoord : ∀ j : Fin m, ∀ᵐ ω ∂P, u ω j ∈ Icc (0 : ℝ) 1 :=
    fun j ↦ ae_mem_Icc_of_isUniform (hunif j)
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  exact mem_unitCubePos_iff.mpr hω

/-- For any fixed threshold `x : ℝ`, the left flanking neuron position `u ↦ leftFlankPos u x`
is Borel measurable on `PosVec m`. -/
theorem measurable_leftFlankPos (m : ℕ) (x : ℝ) :
    Measurable (fun u : PosVec m ↦ leftFlankPos u x) := by
  refine measurable_of_Iic fun c ↦ ?_
  have hcoord : ∀ j : Fin m, Measurable (fun u : PosVec m ↦ u j) :=
    fun j ↦ (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).measurable
  let base : Set (PosVec m) :=
    ⋂ j : Fin m, ((fun u : PosVec m ↦ u j) ⁻¹' Ioi x ∪ (fun u : PosVec m ↦ u j) ⁻¹' Iic c)
  have hbase : MeasurableSet base :=
    MeasurableSet.iInter fun j ↦
      (measurableSet_Ioi.preimage (hcoord j)).union (measurableSet_Iic.preimage (hcoord j))
  by_cases hc : 0 ≤ c
  · have heq : (fun u : PosVec m ↦ leftFlankPos u x) ⁻¹' Iic c = base := by
      ext u
      simp only [base, mem_preimage, mem_Iic, leftFlankPos_apply, mem_iInter, mem_union, mem_Ioi]
      split_ifs with hne
      · constructor
        · intro hmax j
          by_cases hj : u j ≤ x
          · right
            exact (Finset.le_max' _ _ (Finset.mem_image.mpr
              ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)).trans hmax
          · left; exact lt_of_not_ge hj
        · intro hall
          refine Finset.max'_le _ _ _ fun y hy ↦ ?_
          rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
          have hjx : u j ≤ x := (Finset.mem_filter.mp hj).2
          rcases hall j with hgt | hle
          · exact absurd hjx (not_le_of_gt hgt)
          · exact hle
      · constructor
        · intro _ j
          by_cases hj : u j ≤ x
          · exact False.elim (hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩)
          · left; exact lt_of_not_ge hj
        · intro _; exact hc
    rwa [heq]
  · have heq : (fun u : PosVec m ↦ leftFlankPos u x) ⁻¹' Iic c =
        (⋃ j : Fin m, (fun u : PosVec m ↦ u j) ⁻¹' Iic x) ∩ base := by
      ext u
      simp only [base, mem_preimage, mem_Iic, leftFlankPos_apply, mem_inter_iff, mem_iUnion,
        mem_iInter, mem_union, mem_Ioi]
      split_ifs with hne
      · constructor
        · intro hmax
          refine ⟨?_, fun j ↦ ?_⟩
          · rcases hne with ⟨j, hj⟩
            exact ⟨j, (Finset.mem_filter.mp hj).2⟩
          · by_cases hj : u j ≤ x
            · right
              exact (Finset.le_max' _ _ (Finset.mem_image.mpr
                ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)).trans hmax
            · left; exact lt_of_not_ge hj
        · rintro ⟨_, hall⟩
          refine Finset.max'_le _ _ _ fun y hy ↦ ?_
          rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
          have hjx : u j ≤ x := (Finset.mem_filter.mp hj).2
          rcases hall j with hgt | hle
          · exact absurd hjx (not_le_of_gt hgt)
          · exact hle
      · constructor
        · intro h0; exact False.elim (hc h0)
        · rintro ⟨⟨j, hj⟩, _⟩
          exact False.elim (hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩)
    rw [heq]
    exact (MeasurableSet.iUnion fun j ↦ measurableSet_Iic.preimage (hcoord j)).inter hbase

/-- For any fixed threshold `x : ℝ`, the right flanking neuron position `u ↦ rightFlankPos u x`
is Borel measurable on `PosVec m`. -/
theorem measurable_rightFlankPos (m : ℕ) (x : ℝ) :
    Measurable (fun u : PosVec m ↦ rightFlankPos u x) := by
  refine measurable_of_Ici fun c ↦ ?_
  have hcoord : ∀ j : Fin m, Measurable (fun u : PosVec m ↦ u j) :=
    fun j ↦ (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).measurable
  let base : Set (PosVec m) :=
    ⋂ j : Fin m, ((fun u : PosVec m ↦ u j) ⁻¹' Iio x ∪ (fun u : PosVec m ↦ u j) ⁻¹' Ici c)
  have hbase : MeasurableSet base :=
    MeasurableSet.iInter fun j ↦
      (measurableSet_Iio.preimage (hcoord j)).union (measurableSet_Ici.preimage (hcoord j))
  by_cases hc : c ≤ 1
  · have heq : (fun u : PosVec m ↦ rightFlankPos u x) ⁻¹' Ici c = base := by
      ext u
      simp only [base, mem_preimage, mem_Ici, rightFlankPos_apply, mem_iInter, mem_union, mem_Iio]
      split_ifs with hne
      · constructor
        · intro hmin j
          by_cases hj : x ≤ u j
          · right
            exact hmin.trans (Finset.min'_le _ _ (Finset.mem_image.mpr
              ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩))
          · left; exact lt_of_not_ge hj
        · intro hall
          refine Finset.le_min' _ _ _ fun y hy ↦ ?_
          rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
          have hjx : x ≤ u j := (Finset.mem_filter.mp hj).2
          rcases hall j with hlt | hge
          · exact absurd hjx (not_le_of_gt hlt)
          · exact hge
      · constructor
        · intro _ j
          by_cases hj : x ≤ u j
          · exact False.elim (hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩)
          · left; exact lt_of_not_ge hj
        · intro _; exact hc
    rwa [heq]
  · have heq : (fun u : PosVec m ↦ rightFlankPos u x) ⁻¹' Ici c =
        (⋃ j : Fin m, (fun u : PosVec m ↦ u j) ⁻¹' Ici x) ∩ base := by
      ext u
      simp only [base, mem_preimage, mem_Ici, rightFlankPos_apply, mem_inter_iff, mem_iUnion,
        mem_iInter, mem_union, mem_Iio]
      split_ifs with hne
      · constructor
        · intro hmin
          refine ⟨?_, fun j ↦ ?_⟩
          · rcases hne with ⟨j, hj⟩
            exact ⟨j, (Finset.mem_filter.mp hj).2⟩
          · by_cases hj : x ≤ u j
            · right
              exact hmin.trans (Finset.min'_le _ _ (Finset.mem_image.mpr
                ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩))
            · left; exact lt_of_not_ge hj
        · rintro ⟨_, hall⟩
          refine Finset.le_min' _ _ _ fun y hy ↦ ?_
          rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
          have hjx : x ≤ u j := (Finset.mem_filter.mp hj).2
          rcases hall j with hlt | hge
          · exact absurd hjx (not_le_of_gt hlt)
          · exact hge
      · constructor
        · intro h1; exact False.elim (hc h1)
        · rintro ⟨⟨j, hj⟩, _⟩
          exact False.elim (hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩)
    rw [heq]
    exact (MeasurableSet.iUnion fun j ↦ measurableSet_Ici.preimage (hcoord j)).inter hbase

/-- The set of $D$-good position vectors in `PosVec m` is Borel measurable. -/
theorem measurableSet_isGoodInit {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (η D : ℝ) :
    MeasurableSet {u : PosVec m | IsGoodInit hf η D u} := by
  have hcoord : ∀ j : Fin m, Measurable (fun u : PosVec m ↦ u j) :=
    fun j ↦ (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).measurable
  have h1 : MeasurableSet {u : PosVec m | u ∈ unitCubePos m} := by
    have heq : {u : PosVec m | u ∈ unitCubePos m} =
        ⋂ j : Fin m, (fun u : PosVec m ↦ u j) ⁻¹' Icc (0 : ℝ) 1 := by
      ext u; simp [mem_unitCubePos_iff]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦ measurableSet_Icc.preimage (hcoord j)
  have h2 : MeasurableSet {u : PosVec m | ∀ i : Fin n, 6 ≤ pieceNeuronCount hf u i} := by
    have hcount : ∀ i : Fin n, Measurable (fun u : PosVec m ↦ pieceNeuronCount hf u i) := by
      intro i
      have hfun : (fun u : PosVec m ↦ pieceNeuronCount hf u i) =
          fun u ↦ ∑ j : Fin m, (Icc (targetBreakpoints hf i.castSucc)
            (targetBreakpoints hf i.succ)).indicator (fun _ ↦ (1 : ℕ)) (u j) := by
        ext u
        rw [pieceNeuronCount_apply, Finset.card_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : targetBreakpoints hf i.castSucc ≤ u j ∧
            u j ≤ targetBreakpoints hf i.succ <;> simp [hj]
      rw [hfun]
      exact Finset.measurable_sum Finset.univ fun j _ ↦
        (measurable_const.indicator measurableSet_Icc).comp (hcoord j)
    have heq : {u : PosVec m | ∀ i : Fin n, 6 ≤ pieceNeuronCount hf u i} =
        ⋂ i : Fin n, (fun u : PosVec m ↦ pieceNeuronCount hf u i) ⁻¹' Ici 6 := by
      ext u; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_Ici.preimage (hcount i)
  have h3 : MeasurableSet {u : PosVec m | D ≤ neuronGap η u} :=
    measurableSet_Ici.preimage (continuous_neuronGap η).measurable
  have h4 : MeasurableSet {u : PosVec m | ∀ i : Fin (n + 1), 0 < i.1 → i.1 < n →
      D ≤ |rightFlankPos u (targetBreakpoints hf i) +
        leftFlankPos u (targetBreakpoints hf i) - 2 * targetBreakpoints hf i|} := by
    have heq : {u : PosVec m | ∀ i : Fin (n + 1), 0 < i.1 → i.1 < n →
        D ≤ |rightFlankPos u (targetBreakpoints hf i) +
          leftFlankPos u (targetBreakpoints hf i) - 2 * targetBreakpoints hf i|} =
        ⋂ (i : Fin (n + 1)) (_ : 0 < i.1) (_ : i.1 < n),
          (fun u : PosVec m ↦ |rightFlankPos u (targetBreakpoints hf i) +
            leftFlankPos u (targetBreakpoints hf i) - 2 * targetBreakpoints hf i|) ⁻¹' Ici D := by
      ext u; simp
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_Ici.preimage ?_
    exact continuous_abs.measurable.comp
      (((measurable_rightFlankPos m (targetBreakpoints hf i)).add
        (measurable_leftFlankPos m (targetBreakpoints hf i))).sub measurable_const)
  have hall : {u : PosVec m | IsGoodInit hf η D u} =
      {u : PosVec m | u ∈ unitCubePos m} ∩
        {u : PosVec m | ∀ i : Fin n, 6 ≤ pieceNeuronCount hf u i} ∩
        {u : PosVec m | D ≤ neuronGap η u} ∩
        {u : PosVec m | ∀ i : Fin (n + 1), 0 < i.1 → i.1 < n →
          D ≤ |rightFlankPos u (targetBreakpoints hf i) +
            leftFlankPos u (targetBreakpoints hf i) - 2 * targetBreakpoints hf i|} := by
    ext u
    simp only [Set.mem_ofPred_eq, isGoodInit_iff, mem_inter_iff]
    tauto
  rw [hall]
  exact ((h1.inter h2).inter h3).inter h4

/-- If every coordinate `ω ↦ u ω j` is `AEMeasurable` with respect to `P`, then the event
`{ω | IsGoodInit hf η D (u ω)}` is `NullMeasurableSet` with respect to `P`. -/
theorem nullMeasurableSet_isGoodInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (η D : ℝ) {u : Ω → PosVec m}
    (hu : ∀ j : Fin m, AEMeasurable (fun ω ↦ u ω j) P) :
    NullMeasurableSet {ω | IsGoodInit hf η D (u ω)} P := by
  have hu_ae : AEMeasurable u P := by
    have heq : u = WithLp.toLp 2 ∘ fun ω (j : Fin m) ↦ u ω j := by
      ext ω j; rfl
    rw [heq]
    exact (WithLp.measurable_toLp 2 (Fin m → ℝ)).comp_aemeasurable (aemeasurable_pi_iff.mpr hu)
  exact hu_ae.nullMeasurable (measurableSet_isGoodInit hf η D)

/-! ## 2. Event $A^c$: At Least Six Neurons per Target Piece -/

private def blockIdx {m m' : ℕ} (hm' : 6 * m' ≤ m) (k : Fin 6) (r : Fin m') : Fin m :=
  ⟨k.1 * m' + r.1, by
    calc k.1 * m' + r.1 < k.1 * m' + m' := Nat.add_lt_add_left r.isLt _
      _ = (k.1 + 1) * m' := by ring
      _ ≤ 6 * m' := Nat.mul_le_mul_right m' (by omega)
      _ ≤ m := hm'⟩

private def blockSet {m m' : ℕ} (hm' : 6 * m' ≤ m) (k : Fin 6) : Finset (Fin m) :=
  Finset.univ.image (blockIdx hm' k)

private lemma blockIdx_injective {m m' : ℕ} (hm' : 6 * m' ≤ m) (k : Fin 6) :
    Function.Injective (blockIdx hm' k) := by
  intro r₁ r₂ h
  have hval : k.1 * m' + r₁.1 = k.1 * m' + r₂.1 := congrArg Fin.val h
  exact Fin.ext (by omega)

private lemma card_blockSet {m m' : ℕ} (hm' : 6 * m' ≤ m) (k : Fin 6) :
    (blockSet hm' k).card = m' := by
  rw [blockSet, Finset.card_image_of_injective _ (blockIdx_injective hm' k),
    Finset.card_univ, Fintype.card_fin]

private lemma disjoint_blockSet {m m' : ℕ} (hm' : 6 * m' ≤ m) {k₁ k₂ : Fin 6}
    (hk : k₁ ≠ k₂) : Disjoint (blockSet hm' k₁) (blockSet hm' k₂) := by
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  rcases Finset.mem_image.mp hj₁ with ⟨r₁, _, rfl⟩
  rcases Finset.mem_image.mp hj₂ with ⟨r₂, _, h_eq⟩
  have hval : k₁.1 * m' + r₁.1 = k₂.1 * m' + r₂.1 := (congrArg Fin.val h_eq).symm
  have hr₁ : r₁.1 < m' := r₁.isLt
  have hr₂ : r₂.1 < m' := r₂.isLt
  have hkval : k₁.1 ≠ k₂.1 := fun h ↦ hk (Fin.ext h)
  rcases lt_or_gt_of_ne hkval with hlt | hgt
  · have hle : (k₁.1 + 1) * m' ≤ k₂.1 * m' := Nat.mul_le_mul_right m' hlt
    nlinarith
  · have hle : (k₂.1 + 1) * m' ≤ k₁.1 * m' := Nat.mul_le_mul_right m' hgt
    nlinarith

private lemma exists_disjoint_blockSet_of_pieceNeuronCount_lt_six {n m m' : ℕ}
    {Δv Δf M : ℝ} {fStar : ℝ → ℝ} (hf : fStar ∈ piecewiseConstantClass n Δv Δf M)
    (hm' : 6 * m' ≤ m) {u : PosVec m} {i : Fin n} (hcnt : pieceNeuronCount hf u i < 6) :
    ∃ k : Fin 6, ∀ j ∈ blockSet hm' k,
      ¬ (targetBreakpoints hf i.castSucc ≤ u j ∧ u j ≤ targetBreakpoints hf i.succ) := by
  by_contra hall
  push Not at hall
  let hit : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦
    targetBreakpoints hf i.castSucc ≤ u j ∧ u j ≤ targetBreakpoints hf i.succ
  have hhit_card : hit.card < 6 := by simpa [hit, pieceNeuronCount_apply] using hcnt
  have hsub_card : (Finset.univ.biUnion fun k : Fin 6 ↦ blockSet hm' k ∩ hit).card ≤ hit.card :=
    Finset.card_le_card (Finset.biUnion_subset.mpr fun k _ ↦ Finset.inter_subset_right)
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 6))
      (fun k ↦ blockSet hm' k ∩ hit) := by
    intro k₁ _ k₂ _ hk
    exact (disjoint_blockSet hm' hk).mono Finset.inter_subset_left Finset.inter_subset_left
  rw [Finset.card_biUnion hdisj] at hsub_card
  have hone : ∀ k ∈ (Finset.univ : Finset (Fin 6)), 1 ≤ (blockSet hm' k ∩ hit).card := by
    intro k _
    rcases hall k with ⟨j, hjb, hju⟩
    exact Finset.one_le_card.mpr ⟨j, Finset.mem_inter.mpr
      ⟨hjb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hju⟩⟩⟩
  have hsix : 6 ≤ ∑ k : Fin 6, (blockSet hm' k ∩ hit).card := by
    simpa using Finset.sum_le_sum hone
  omega

private lemma prob_blockSet_avoid_piece_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n m m' : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (hm' : 6 * m' ≤ m)
    {u : Ω → PosVec m} (hindep : ProbabilityTheory.iIndepFun (fun j ω ↦ u ω j) P)
    (hunif : ∀ j : Fin m, pdf.IsUniform (fun ω ↦ u ω j) (Icc (0 : ℝ) 1) P volume)
    (i : Fin n) (k : Fin 6) :
    P {ω | ∀ j ∈ blockSet hm' k,
      ¬ (targetBreakpoints hf i.castSucc ≤ u ω j ∧ u ω j ≤ targetBreakpoints hf i.succ)} ≤
      ENNReal.ofReal ((1 - Δv) ^ m') := by
  let I_i : Set ℝ := Icc (targetBreakpoints hf i.castSucc) (targetBreakpoints hf i.succ)
  have heq : {ω | ∀ j ∈ blockSet hm' k,
      ¬ (targetBreakpoints hf i.castSucc ≤ u ω j ∧ u ω j ≤ targetBreakpoints hf i.succ)} =
      ⋂ j ∈ blockSet hm' k, (fun ω ↦ u ω j) ⁻¹' I_iᶜ := by
    ext ω; simp [I_i, mem_Icc]
  rw [heq, hindep.measure_inter_preimage_eq_mul (blockSet hm' k) (sets := fun _ ↦ I_iᶜ)
    (fun _ _ ↦ measurableSet_Icc.compl)]
  have hv_le1 : targetBreakpoints hf i.succ - targetBreakpoints hf i.castSucc ≤ 1 := by
    linarith [(targetBreakpoints_mem_Icc hf i.castSucc).1,
      (targetBreakpoints_mem_Icc hf i.succ).2]
  have hΔv_le1 : Δv ≤ 1 := by linarith [targetBreakpoints_sub_ge hf i, hv_le1]
  have hsingle : ∀ j ∈ blockSet hm' k,
      P ((fun ω ↦ u ω j) ⁻¹' I_iᶜ) ≤ ENNReal.ofReal (1 - Δv) := by
    intro j _
    rw [measure_preimage_of_isUniform_Icc (hunif j) measurableSet_Icc.compl]
    have hsub : I_i ⊆ Icc (0 : ℝ) 1 := by
      intro x hx
      exact ⟨(targetBreakpoints_mem_Icc hf i.castSucc).1.trans hx.1,
        hx.2.trans (targetBreakpoints_mem_Icc hf i.succ).2⟩
    have hunion : (Icc (0 : ℝ) 1 ∩ I_iᶜ) ∪ I_i = Icc (0 : ℝ) 1 := by
      ext x
      simp only [mem_union, mem_inter_iff, mem_compl_iff]
      exact ⟨fun h ↦ h.elim And.left (fun hx ↦ hsub hx),
        fun hx ↦ by by_cases hxI : x ∈ I_i <;> tauto⟩
    have hdisj : Disjoint (Icc (0 : ℝ) 1 ∩ I_iᶜ) I_i :=
      disjoint_compl_left.mono_left inter_subset_right
    have hadd : volume (Icc (0 : ℝ) 1 ∩ I_iᶜ) + volume I_i = volume (Icc (0 : ℝ) 1) := by
      rw [← measure_union hdisj measurableSet_Icc, hunion]
    have hv0 : targetBreakpoints hf i.castSucc ≤ targetBreakpoints hf i.succ :=
      (strictMono_targetBreakpoints hf).monotone (Fin.castSucc_le_succ i)
    have hv_gap : Δv ≤ targetBreakpoints hf i.succ - targetBreakpoints hf i.castSucc :=
      targetBreakpoints_sub_ge hf i
    rw [Real.volume_Icc, Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at hadd
    have hcompl_eq : volume (Icc (0 : ℝ) 1 ∩ I_iᶜ) =
        ENNReal.ofReal (1 - (targetBreakpoints hf i.succ - targetBreakpoints hf i.castSucc)) := by
      rw [ENNReal.ofReal_sub 1 (sub_nonneg.mpr hv0), ENNReal.ofReal_one]
      exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hadd
    rw [hcompl_eq]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc ∏ j ∈ blockSet hm' k, P ((fun ω ↦ u ω j) ⁻¹' I_iᶜ)
      ≤ ∏ _j ∈ blockSet hm' k, ENNReal.ofReal (1 - Δv) :=
        Finset.prod_le_prod hsingle
    _ = (ENNReal.ofReal (1 - Δv)) ^ m' := by
      rw [Finset.prod_const, card_blockSet hm' k]
    _ = ENNReal.ofReal ((1 - Δv) ^ m') := by
      rw [ENNReal.ofReal_pow (sub_nonneg.mpr hΔv_le1)]

private lemma deltaV_le_half_of_two_le {n : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} (hn : 2 ≤ n)
    (hΔv : 0 < Δv) (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) : Δv ≤ 1 / 2 := by
  have hmul : (n : ℝ) * Δv ≤ 1 := mul_deltaV_le_one hf
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 2 * Δv ≤ 1 := (mul_le_mul_of_nonneg_right hn2 hΔv.le).trans hmul
  linarith

/-- Part (a) of Lemma 10 (`\label{lemma:good}`, `main.tex:982-990`): if
$m \ge \frac{6}{\Delta v} (4 + \log n + \log(1/\delta))$ with $\delta > 0$, then the event
that some target piece $[v_i, v_{i+1}]$ contains fewer than $6$ neurons has probability at most
$\delta / 3$. -/
theorem prob_exists_piece_lt_six_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ} (hn : 2 ≤ n) (hΔv : 0 < Δv)
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {δ : ℝ} (hδ : 0 < δ)
    (hm : (6 / Δv) * (4 + Real.log n + Real.log (1 / δ)) ≤ m)
    {u : Ω → PosVec m} (hindep : ProbabilityTheory.iIndepFun (fun j ω ↦ u ω j) P)
    (hunif : ∀ j : Fin m, pdf.IsUniform (fun ω ↦ u ω j) (Icc (0 : ℝ) 1) P volume) :
    P {ω | ∃ i : Fin n, pieceNeuronCount hf (u ω) i < 6} ≤ ENNReal.ofReal (δ / 3) := by
  let m' : ℕ := m / 6
  have hm' : 6 * m' ≤ m := Nat.mul_div_le m 6
  have hm'_lt : m < 6 * (m' + 1) := Nat.lt_mul_div_succ m (by norm_num : 0 < 6)
  have hm'_real : (m : ℝ) / 6 - 1 < (m' : ℝ) := by
    have hm_real : (m : ℝ) < 6 * ((m' : ℝ) + 1) := by exact_mod_cast hm'_lt
    linarith
  have hΔv_le_half : Δv ≤ 1 / 2 := deltaV_le_half_of_two_le hn hΔv hf
  have h1_sub_pos : 0 < 1 - Δv := by linarith
  have hexp1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp3 : (18 : ℝ) ≤ Real.exp 3 := by
    have hpow : (2.7 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hexp1.le 3
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    linarith
  have hlog18 : Real.log 18 ≤ 3 := (Real.log_le_iff_le_exp (by norm_num)).mpr hexp3
  have hn_pos : (0 : ℝ) < n := by positivity
  have hdiv_ge : (4 + Real.log n + Real.log (1 / δ)) / Δv ≤ (m : ℝ) / 6 := by
    have hmul : 4 + Real.log n + Real.log (1 / δ) ≤ (m : ℝ) * Δv / 6 := by
      have hm1 := mul_le_mul_of_nonneg_right hm hΔv.le
      have h6 : (6 / Δv) * (4 + Real.log n + Real.log (1 / δ)) * Δv =
          6 * (4 + Real.log n + Real.log (1 / δ)) := by
        field_simp [hΔv.ne']
      linarith
    calc (4 + Real.log n + Real.log (1 / δ)) / Δv
        ≤ ((m : ℝ) * Δv / 6) / Δv := div_le_div_of_nonneg_right hmul hΔv.le
      _ = (m : ℝ) / 6 := by field_simp [hΔv.ne']
  have h1_le_inv : 1 ≤ 1 / Δv := one_le_one_div hΔv (by linarith)
  have hm'_ge_log : (Real.log n + Real.log (18 / δ)) / Δv ≤ (m' : ℝ) := by
    have h18_eq : Real.log (18 / δ) = Real.log 18 + Real.log (1 / δ) := by
      rw [div_eq_mul_one_div, Real.log_mul (by norm_num) (one_div_pos.mpr hδ).ne']
    have hnum : Real.log n + Real.log (18 / δ) ≤ 3 + Real.log n + Real.log (1 / δ) := by
      linarith
    have hnum_div : (Real.log n + Real.log (18 / δ)) / Δv ≤
        (3 + Real.log n + Real.log (1 / δ)) / Δv :=
      div_le_div_of_nonneg_right hnum hΔv.le
    have hsub1 : (3 + Real.log n + Real.log (1 / δ)) / Δv ≤
        (4 + Real.log n + Real.log (1 / δ)) / Δv - 1 := by
      have hdiff : (4 + Real.log n + Real.log (1 / δ)) / Δv -
          (3 + Real.log n + Real.log (1 / δ)) / Δv = 1 / Δv := by ring
      linarith
    linarith
  have hlog_sub_neg : Real.log (1 - Δv) ≤ -Δv := by
    linarith [Real.log_le_sub_one_of_pos h1_sub_pos]
  have hpow_le : (1 - Δv) ^ m' ≤ δ / (18 * (n : ℝ)) := by
    have hmul_Δv : Real.log n + Real.log (18 / δ) ≤ (m' : ℝ) * Δv := by
      calc Real.log n + Real.log (18 / δ)
          = ((Real.log n + Real.log (18 / δ)) / Δv) * Δv := by field_simp [hΔv.ne']
        _ ≤ (m' : ℝ) * Δv := mul_le_mul_of_nonneg_right hm'_ge_log hΔv.le
    have hmul_log : (m' : ℝ) * Δv ≤ -(m' : ℝ) * Real.log (1 - Δv) := by
      have hm'_nn : (0 : ℝ) ≤ m' := Nat.cast_nonneg m'
      nlinarith
    have hlog_lhs : Real.log ((1 - Δv) ^ m') = (m' : ℝ) * Real.log (1 - Δv) := by
      rw [Real.log_pow]
    have hlog_rhs : Real.log (δ / (18 * (n : ℝ))) = -(Real.log n + Real.log (18 / δ)) := by
      have h18n_pos : (0 : ℝ) < 18 * n := by positivity
      rw [Real.log_div hδ.ne' h18n_pos.ne', Real.log_mul (by norm_num) hn_pos.ne',
        Real.log_div (by norm_num) hδ.ne']
      ring
    have hpow_pos : 0 < (1 - Δv) ^ m' := pow_pos h1_sub_pos m'
    have hrhs_pos : 0 < δ / (18 * (n : ℝ)) := by positivity
    rw [← Real.log_le_log_iff hpow_pos hrhs_pos, hlog_lhs, hlog_rhs]
    linarith
  have hsub : {ω | ∃ i : Fin n, pieceNeuronCount hf (u ω) i < 6} ⊆
      ⋃ i : Fin n, ⋃ k : Fin 6, {ω | ∀ j ∈ blockSet hm' k,
        ¬ (targetBreakpoints hf i.castSucc ≤ u ω j ∧ u ω j ≤ targetBreakpoints hf i.succ)} := by
    rintro ω ⟨i, hi⟩
    obtain ⟨k, hk⟩ := exists_disjoint_blockSet_of_pieceNeuronCount_lt_six hf hm' hi
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨k, hk⟩⟩
  calc P {ω | ∃ i : Fin n, pieceNeuronCount hf (u ω) i < 6}
      ≤ P (⋃ i : Fin n, ⋃ k : Fin 6, {ω | ∀ j ∈ blockSet hm' k,
          ¬ (targetBreakpoints hf i.castSucc ≤ u ω j ∧
            u ω j ≤ targetBreakpoints hf i.succ)}) := measure_mono hsub
    _ ≤ ∑ i : Fin n, P (⋃ k : Fin 6, {ω | ∀ j ∈ blockSet hm' k,
          ¬ (targetBreakpoints hf i.castSucc ≤ u ω j ∧
            u ω j ≤ targetBreakpoints hf i.succ)}) := measure_iUnion_fintype_le P _
    _ ≤ ∑ i : Fin n, ∑ k : Fin 6, P {ω | ∀ j ∈ blockSet hm' k,
          ¬ (targetBreakpoints hf i.castSucc ≤ u ω j ∧
            u ω j ≤ targetBreakpoints hf i.succ)} :=
        Finset.sum_le_sum fun i _ ↦ measure_iUnion_fintype_le P _
    _ ≤ ∑ _i : Fin n, ∑ _k : Fin 6, ENNReal.ofReal ((1 - Δv) ^ m') :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
          prob_blockSet_avoid_piece_le hf hm' hindep hunif i k
    _ = ((6 * n : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((1 - Δv) ^ m') := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ = ENNReal.ofReal (6 * (n : ℝ) * (1 - Δv) ^ m') := by
        have h6n : ((6 * n : ℕ) : ℝ≥0∞) = ENNReal.ofReal (6 * (n : ℝ)) := by
          rw [← ENNReal.ofReal_natCast, Nat.cast_mul, Nat.cast_ofNat]
        rw [h6n, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (6 * (n : ℝ) * (δ / (18 * (n : ℝ)))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow_le (by positivity))
    _ = ENNReal.ofReal (δ / 3) := by
        congr 1; field_simp [hn_pos.ne']; ring

/-! ## 3. Event $B^c$: Minimum Neuron Separation $\Delta(u)$ -/

private lemma neuronGap_lt_iff {m : ℕ} {η c : ℝ} {u : PosVec m} :
    neuronGap η u < c ↔ ∃ j k : Fin (m + 2), j ≠ k ∧ |extPos η u j - extPos η u k| < c := by
  rw [← not_le, le_neuronGap_iff]
  push Not
  rfl

private lemma prob_abs_sub_const_lt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : pdf.IsUniform X (Icc (0 : ℝ) 1) P volume) (c D : ℝ) :
    P {ω | |X ω - c| < D} ≤ ENNReal.ofReal (2 * D) := by
  have heq : {ω | |X ω - c| < D} = X ⁻¹' Ioo (c - D) (c + D) := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_preimage, mem_Ioo, abs_sub_lt_iff]
    constructor <;> intro h <;> constructor <;> linarith
  rw [heq, measure_preimage_of_isUniform_Icc hX measurableSet_Ioo]
  calc volume (Icc (0 : ℝ) 1 ∩ Ioo (c - D) (c + D))
      ≤ volume (Ioo (c - D) (c + D)) := measure_mono inter_subset_right
    _ = ENNReal.ofReal (2 * D) := by rw [Real.volume_Ioo]; ring_nf

private lemma prob_abs_sub_indep_lt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : ProbabilityTheory.IndepFun X Y P)
    (hX : pdf.IsUniform X (Icc (0 : ℝ) 1) P volume)
    (hY : pdf.IsUniform Y (Icc (0 : ℝ) 1) P volume) (D : ℝ) :
    P {ω | |X ω - Y ω| < D} ≤ ENNReal.ofReal (2 * D) := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1 - p.2| < D}
  have hS : MeasurableSet S :=
    measurableSet_Iio.preimage ((continuous_fst.sub continuous_snd).abs.measurable)
  have heq : {ω | |X ω - Y ω| < D} = (fun ω ↦ (X ω, Y ω)) ⁻¹' S := rfl
  have hmap : P.map (fun ω ↦ (X ω, Y ω)) =
      (volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1)) := by
    rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable
      hY.aemeasurable).mp hXY, map_eq_restrict_Icc_of_isUniform hX,
      map_eq_restrict_Icc_of_isUniform hY]
  have hpre : P {ω | |X ω - Y ω| < D} = (P.map (fun ω ↦ (X ω, Y ω))) S := by
    rw [heq, Measure.map_apply_of_aemeasurable (hX.aemeasurable.prodMk hY.aemeasurable) hS]
  rw [hpre, hmap, Measure.prod_apply hS]
  have hslice : ∀ x : ℝ, (volume.restrict (Icc (0 : ℝ) 1)) (Prod.mk x ⁻¹' S) ≤
      ENNReal.ofReal (2 * D) := by
    intro x
    have hset : Prod.mk x ⁻¹' S = Ioo (x - D) (x + D) := by
      ext y
      simp only [S, mem_preimage, Set.mem_ofPred_eq, mem_Ioo, abs_sub_lt_iff]
      constructor <;> intro h <;> constructor <;> linarith
    rw [hset, Measure.restrict_apply measurableSet_Ioo]
    calc volume (Ioo (x - D) (x + D) ∩ Icc (0 : ℝ) 1)
        ≤ volume (Ioo (x - D) (x + D)) := measure_mono inter_subset_left
      _ = ENNReal.ofReal (2 * D) := by rw [Real.volume_Ioo]; ring_nf
  calc ∫⁻ x, (volume.restrict (Icc (0 : ℝ) 1)) (Prod.mk x ⁻¹' S)
        ∂(volume.restrict (Icc (0 : ℝ) 1))
      ≤ ∫⁻ _x, ENNReal.ofReal (2 * D) ∂(volume.restrict (Icc (0 : ℝ) 1)) :=
        lintegral_mono hslice
    _ = ENNReal.ofReal (2 * D) := by
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
          Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]

/-- Part (b) of Lemma 10 (`\label{lemma:good}`, `main.tex:992-997`): for $m \ge 1$, $\eta \ge 0$,
and $D \ge 0$, the probability that $\Delta(u) < D$ for i.i.d. uniform positions on $[0, 1]$ is at
most $2 m (m + 1) D$. -/
theorem prob_neuronGap_lt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {η D : ℝ} (hm : 1 ≤ m) (hη : 0 ≤ η) (hD : 0 ≤ D)
    {u : Ω → PosVec m} (hindep : ProbabilityTheory.iIndepFun (fun j ω ↦ u ω j) P)
    (hunif : ∀ j : Fin m, pdf.IsUniform (fun ω ↦ u ω j) (Icc (0 : ℝ) 1) P volume) :
    P {ω | u ω ∈ unitCubePos m ∧ neuronGap η (u ω) < D} ≤
      ENNReal.ofReal (2 * (m : ℝ) * ((m : ℝ) + 1) * D) := by
  by_cases hD1 : 1 < D
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hmm : 1 ≤ (m : ℝ) * ((m : ℝ) + 1) := by nlinarith
    have hge1 : 1 ≤ 2 * (m : ℝ) * ((m : ℝ) + 1) * D := by nlinarith
    calc P {ω | u ω ∈ unitCubePos m ∧ neuronGap η (u ω) < D}
        ≤ P univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal 1 := by rw [measure_univ, ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal (2 * (m : ℝ) * ((m : ℝ) + 1) * D) := ENNReal.ofReal_le_ofReal hge1
  · push Not at hD1
    have hpair : ∀ (r : Fin m) (k : Fin (m + 2)), k ≠ r.castSucc.succ →
        P {ω | |u ω r - extPos η (u ω) k| < D} ≤ ENNReal.ofReal (2 * D) := by
      intro r k hkr
      by_cases hk0 : k = 0
      · subst hk0
        simpa [extPos_zero] using prob_abs_sub_const_lt_le (hunif r) (-η / 2) D
      · by_cases hkl : k = Fin.last (m + 1)
        · subst hkl
          simpa [extPos_last] using prob_abs_sub_const_lt_le (hunif r) (1 + η / 2) D
        · have hk_lt : k.1 - 1 < m := by
            have h1 : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
            have h2 : k.1 ≠ m + 1 := fun h ↦ hkl (Fin.ext h)
            omega
          let s : Fin m := ⟨k.1 - 1, hk_lt⟩
          have hs_eq : s.castSucc.succ = k := by
            ext
            have h1 : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
            simp [s]; omega
          have hrs : r ≠ s := by
            intro h
            exact hkr (by rw [← hs_eq, h])
          have h_ext : ∀ ω, extPos η (u ω) k = u ω s := fun ω ↦ by
            rw [← hs_eq, extPos_castSucc_succ]
          simp only [h_ext]
          exact prob_abs_sub_indep_lt_le (hindep.indepFun hrs) (hunif r) (hunif s) D
    have hsub : {ω | u ω ∈ unitCubePos m ∧ neuronGap η (u ω) < D} ⊆
        ⋃ r : Fin m, ⋃ k ∈ (Finset.univ.erase r.castSucc.succ),
          {ω | |u ω r - extPos η (u ω) k| < D} := by
      rintro ω ⟨_, hgap⟩
      obtain ⟨j, k, hjk, hlt⟩ := neuronGap_lt_iff.mp hgap
      have hj_bnd : ∀ (a b : Fin (m + 2)), a = 0 → b = Fin.last (m + 1) →
          |extPos η (u ω) a - extPos η (u ω) b| < D → False := by
        rintro a b rfl rfl hab
        simp only [extPos_zero, extPos_last] at hab
        have h1η : |(-η / 2) - (1 + η / 2)| = 1 + η := by
          rw [show (-η / 2) - (1 + η / 2) = -(1 + η) by ring, abs_neg,
            abs_of_nonneg (by linarith)]
        linarith
      by_cases hj0 : j = 0
      · have hkl : k ≠ Fin.last (m + 1) := fun h ↦ hj_bnd j k hj0 h hlt
        have hk0 : k ≠ 0 := fun h ↦ hjk (hj0.trans h.symm)
        have hk_lt : k.1 - 1 < m := by
          have h1 : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
          have h2 : k.1 ≠ m + 1 := fun h ↦ hkl (Fin.ext h)
          omega
        let r : Fin m := ⟨k.1 - 1, hk_lt⟩
        have hr_eq : r.castSucc.succ = k := by
          ext; have h1 : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h); simp [r]; omega
        refine mem_iUnion.mpr ⟨r, mem_iUnion₂.mpr ⟨0, Finset.mem_erase.mpr
          ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩, ?_⟩⟩
        change |(u ω) r - extPos η (u ω) 0| < D
        rw [abs_sub_comm, ← extPos_castSucc_succ η (u ω) r, hr_eq, ← hj0]
        exact hlt
      · by_cases hjl : j = Fin.last (m + 1)
        · have hk0 : k ≠ 0 := fun h ↦
            hj_bnd k j h hjl (by rwa [abs_sub_comm])
          have hkl : k ≠ Fin.last (m + 1) := fun h ↦ hjk (hjl.trans h.symm)
          have hk_lt : k.1 - 1 < m := by
            have h1 : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
            have h2 : k.1 ≠ m + 1 := fun h ↦ hkl (Fin.ext h)
            omega
          let r : Fin m := ⟨k.1 - 1, hk_lt⟩
          have hr_eq : r.castSucc.succ = k := by
            ext; have h1 : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h); simp [r]; omega
          refine mem_iUnion.mpr ⟨r, mem_iUnion₂.mpr ⟨Fin.last (m + 1), Finset.mem_erase.mpr
            ⟨by simp [Fin.ext_iff, Fin.last]; omega, Finset.mem_univ _⟩, ?_⟩⟩
          change |(u ω) r - extPos η (u ω) (Fin.last (m + 1))| < D
          rw [abs_sub_comm, ← extPos_castSucc_succ η (u ω) r, hr_eq, ← hjl]
          exact hlt
        · have hj_lt : j.1 - 1 < m := by
            have h1 : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
            have h2 : j.1 ≠ m + 1 := fun h ↦ hjl (Fin.ext h)
            omega
          let r : Fin m := ⟨j.1 - 1, hj_lt⟩
          have hr_eq : r.castSucc.succ = j := by
            ext; have h1 : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h); simp [r]; omega
          refine mem_iUnion.mpr ⟨r, mem_iUnion₂.mpr ⟨k, Finset.mem_erase.mpr
            ⟨fun h ↦ hjk (hr_eq.symm.trans h.symm), Finset.mem_univ _⟩, ?_⟩⟩
          change |(u ω) r - extPos η (u ω) k| < D
          rw [← extPos_castSucc_succ η (u ω) r, hr_eq]
          exact hlt
    calc P {ω | u ω ∈ unitCubePos m ∧ neuronGap η (u ω) < D}
        ≤ P (⋃ r : Fin m, ⋃ k ∈ (Finset.univ.erase r.castSucc.succ),
            {ω | |u ω r - extPos η (u ω) k| < D}) := measure_mono hsub
      _ ≤ ∑ r : Fin m, P (⋃ k ∈ (Finset.univ.erase r.castSucc.succ),
            {ω | |u ω r - extPos η (u ω) k| < D}) := measure_iUnion_fintype_le P _
      _ ≤ ∑ r : Fin m, ∑ k ∈ (Finset.univ.erase r.castSucc.succ),
            P {ω | |u ω r - extPos η (u ω) k| < D} :=
          Finset.sum_le_sum fun r _ ↦ measure_biUnion_finset_le _ _
      _ ≤ ∑ _r : Fin m, ∑ _k ∈ (Finset.univ.erase (0 : Fin (m + 2))), ENNReal.ofReal (2 * D) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          calc ∑ k ∈ (Finset.univ.erase r.castSucc.succ),
                P {ω | |u ω r - extPos η (u ω) k| < D}
              ≤ ∑ _k ∈ (Finset.univ.erase r.castSucc.succ), ENNReal.ofReal (2 * D) :=
                Finset.sum_le_sum fun k hk ↦ hpair r k (Finset.mem_erase.mp hk).1
            _ = ((Finset.univ.erase r.castSucc.succ).card : ℝ≥0∞) * ENNReal.ofReal (2 * D) := by
                simp [Finset.sum_const, nsmul_eq_mul]
            _ = ∑ _k ∈ (Finset.univ.erase (0 : Fin (m + 2))), ENNReal.ofReal (2 * D) := by
                simp [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem]
      _ = ((m * (m + 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * D) := by
          simp [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem, mul_assoc]
      _ = ENNReal.ofReal (2 * (m : ℝ) * ((m : ℝ) + 1) * D) := by
          have hmm : ((m * (m + 1) : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((m : ℝ) * ((m : ℝ) + 1)) := by
            rw [← ENNReal.ofReal_natCast, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          rw [hmm, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring

/-! ## 4. Event $C_i^c \cap E_i$: Flanking-Neuron Symmetry Around Interior Jumps -/

/-- Event $C_i^c \cap A$ (`main.tex:974`) at an interior breakpoint $v_i$: all target pieces
contain at least $6$ neurons, $u \in [0, 1]^m$, and $|u_i^{\mathrm{R}} + u_i^{\mathrm{L}} -
2 v_i| < D$. -/
def interiorFlankBad {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) (D : ℝ) (i : Fin (n + 1))
    (u : PosVec m) : Prop :=
  (∀ r : Fin n, 6 ≤ pieceNeuronCount hf u r) ∧
    u ∈ unitCubePos m ∧
    |rightFlankPos u (targetBreakpoints hf i) +
      leftFlankPos u (targetBreakpoints hf i) - 2 * targetBreakpoints hf i| < D

@[simp]
theorem interiorFlankBad_iff {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    {hf : fStar ∈ piecewiseConstantClass n Δv Δf M} {D : ℝ} {i : Fin (n + 1)}
    {u : PosVec m} :
    interiorFlankBad hf D i u ↔
      (∀ r : Fin n, 6 ≤ pieceNeuronCount hf u r) ∧
        u ∈ unitCubePos m ∧
        |rightFlankPos u (targetBreakpoints hf i) +
          leftFlankPos u (targetBreakpoints hf i) - 2 * targetBreakpoints hf i| < D := by rfl

private noncomputable def uniformIntervalMeasure : Measure ℝ :=
  volume.restrict (Icc (0 : ℝ) 1)

private lemma isProbabilityMeasure_uniformIntervalMeasure :
    IsProbabilityMeasure uniformIntervalMeasure :=
  ⟨by rw [uniformIntervalMeasure, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩

private lemma map_ofLp_eq_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {u : Ω → PosVec m}
    (hindep : ProbabilityTheory.iIndepFun (fun j ω ↦ u ω j) P)
    (hunif : ∀ j : Fin m, pdf.IsUniform (fun ω ↦ u ω j) (Icc (0 : ℝ) 1) P volume) :
    P.map (fun ω (j : Fin m) ↦ u ω j) = Measure.pi (fun _ : Fin m ↦ uniformIntervalMeasure) := by
  have : IsProbabilityMeasure uniformIntervalMeasure :=
    isProbabilityMeasure_uniformIntervalMeasure
  have hae : AEMeasurable (fun ω (j : Fin m) ↦ u ω j) P :=
    aemeasurable_pi_iff.mpr fun j ↦ (hunif j).aemeasurable
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hpi : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [Measure.map_apply_of_aemeasurable hae hpi]
  have hpre : (fun ω (j : Fin m) ↦ u ω j) ⁻¹' (Set.univ.pi s) =
      ⋂ j ∈ (Finset.univ : Finset (Fin m)), (fun ω ↦ u ω j) ⁻¹' s j := by
    ext ω; simp
  rw [hpre, hindep.measure_inter_preimage_eq_mul Finset.univ (fun j _ ↦ hs j)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [measure_preimage_of_isUniform_Icc (hunif j) (hs j), uniformIntervalMeasure,
    Measure.restrict_apply (hs j), inter_comm]

private noncomputable def splitTwoCoords {m : ℕ} {j₀ k₀ : Fin m} (hjk : j₀ ≠ k₀) :
    (({l : Fin m // l ≠ j₀ ∧ l ≠ k₀} → ℝ) × ℝ) × ℝ ≃ᵐ (Fin m → ℝ) where
  toFun p x :=
    if hx1 : x = j₀ then p.2 else if hx2 : x = k₀ then p.1.2 else p.1.1 ⟨x, hx1, hx2⟩
  invFun f := ((fun l ↦ f l.1, f k₀), f j₀)
  left_inv p := by
    rcases p with ⟨⟨w, z⟩, y⟩
    refine Prod.ext (Prod.ext (funext fun l ↦ ?_) ?_) ?_
    · simp [l.2.1, l.2.2]
    · simp [hjk.symm]
    · simp
  right_inv f := by
    ext x
    by_cases hx1 : x = j₀
    · simp [hx1]
    · by_cases hx2 : x = k₀
      · simp [hx2, hjk.symm]
      · simp [hx1, hx2]
  measurable_toFun := by
    rw [measurable_pi_iff]
    intro x
    by_cases hx1 : x = j₀
    · simp only [ne_eq, hx1, Equiv.coe_fn_mk, ↓reduceDIte]
      exact measurable_snd
    · by_cases hx2 : x = k₀
      · simp only [ne_eq, hx2, Equiv.coe_fn_mk, hjk.symm, ↓reduceDIte]
        exact measurable_snd.comp measurable_fst
      · simp only [ne_eq, Equiv.coe_fn_mk, hx1, ↓reduceDIte, hx2]
        exact (measurable_pi_apply (⟨x, hx1, hx2⟩ : {l : Fin m // l ≠ j₀ ∧ l ≠ k₀})).comp
          (measurable_fst.comp measurable_fst)
  measurable_invFun :=
    ((measurable_pi_iff.mpr fun l ↦ measurable_pi_apply l.1).prodMk
      (measurable_pi_apply k₀)).prodMk (measurable_pi_apply j₀)

private lemma measurePreserving_splitTwoCoords {m : ℕ} {j₀ k₀ : Fin m} (hjk : j₀ ≠ k₀) :
    MeasurePreserving (splitTwoCoords hjk)
      (((Measure.pi fun _ : {l : Fin m // l ≠ j₀ ∧ l ≠ k₀} ↦ uniformIntervalMeasure).prod
        uniformIntervalMeasure).prod uniformIntervalMeasure)
      (Measure.pi fun _ : Fin m ↦ uniformIntervalMeasure) := by
  have : IsProbabilityMeasure uniformIntervalMeasure :=
    isProbabilityMeasure_uniformIntervalMeasure
  refine ⟨(splitTwoCoords hjk).measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [(splitTwoCoords hjk).measurableEmbedding.map_apply]
  have hpre : (splitTwoCoords hjk) ⁻¹' (Set.univ.pi s) =
      ((Set.univ.pi fun l : {l : Fin m // l ≠ j₀ ∧ l ≠ k₀} ↦ s l.1) ×ˢ s k₀) ×ˢ s j₀ := by
    ext ⟨⟨w, z⟩, y⟩
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, mem_prod, splitTwoCoords,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    constructor
    · intro h
      refine ⟨⟨fun l ↦ ?_, ?_⟩, ?_⟩
      · simpa [l.2.1, l.2.2] using h l.1
      · simpa [hjk.symm] using h k₀
      · simpa using h j₀
    · rintro ⟨⟨hw, hz⟩, hy⟩ x
      by_cases hx1 : x = j₀
      · simpa [hx1] using hy
      · by_cases hx2 : x = k₀
        · simpa [hx2, hjk.symm] using hz
        · simpa [hx1, hx2] using hw ⟨x, hx1, hx2⟩
  rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi]
  have heq : (Finset.univ : Finset (Fin m)) =
      insert j₀ (insert k₀ (Finset.univ.filter fun l : Fin m ↦ l ≠ j₀ ∧ l ≠ k₀)) := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
    tauto
  have hsub : (∏ l : {l : Fin m // l ≠ j₀ ∧ l ≠ k₀}, uniformIntervalMeasure (s l.1)) =
      ∏ l ∈ Finset.univ.filter (fun l : Fin m ↦ l ≠ j₀ ∧ l ≠ k₀),
        uniformIntervalMeasure (s l) := by
    rw [← Finset.prod_subtype (Finset.univ.filter fun l : Fin m ↦ l ≠ j₀ ∧ l ≠ k₀)
      (by simp) (fun l ↦ uniformIntervalMeasure (s l))]
  rw [heq, Finset.prod_insert (by simp [hjk]), Finset.prod_insert (by simp [hjk.symm]), hsub]
  ring

private lemma lintegral_ofReal_one_sub_pow (k : ℕ) :
    ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal ((1 - t) ^ k) ∂volume =
      ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
  have hint_on : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ k) (Icc (0 : ℝ) 1) volume :=
    ((continuous_const.sub continuous_id).pow k).continuousOn.integrableOn_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t : ℝ ↦ (1 - t) ^ k :=
    ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ pow_nonneg (sub_nonneg.mpr ht.2) k
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnn,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ k) 1, sub_zero, sub_self,
    integral_pow, one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]

private lemma card_subtype_ne_two {m : ℕ} {j₀ k₀ : Fin m} (hjk : j₀ ≠ k₀) :
    Fintype.card {l : Fin m // l ≠ j₀ ∧ l ≠ k₀} = m - 2 := by
  rw [Fintype.card_of_subtype (Finset.univ.filter fun l : Fin m ↦ l ≠ j₀ ∧ l ≠ k₀) (by simp)]
  have hfilt : (Finset.univ.filter fun l : Fin m ↦ l ≠ j₀ ∧ l ≠ k₀) =
      (Finset.univ.erase j₀).erase k₀ := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
    tauto
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

private lemma prob_flank_pair_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (hm : 2 ≤ m) {v D : ℝ}
    {u : Ω → PosVec m} (hindep : ProbabilityTheory.iIndepFun (fun j ω ↦ u ω j) P)
    (hunif : ∀ j : Fin m, pdf.IsUniform (fun ω ↦ u ω j) (Icc (0 : ℝ) 1) P volume)
    {j₀ k₀ : Fin m} (hjk : j₀ ≠ k₀) :
    P {ω | 0 ≤ u ω j₀ ∧ u ω j₀ < v ∧ v < u ω k₀ ∧ u ω k₀ ≤ 1 ∧
        |u ω j₀ + u ω k₀ - 2 * v| < D ∧
        ∀ l : Fin m, l ≠ j₀ → l ≠ k₀ → u ω l ∈ Icc (0 : ℝ) 1 \ Ioo (u ω j₀) (u ω k₀)} ≤
      ENNReal.ofReal (D / ((m : ℝ) - 1)) := by
  have : IsProbabilityMeasure uniformIntervalMeasure :=
    isProbabilityMeasure_uniformIntervalMeasure
  let R := {l : Fin m // l ≠ j₀ ∧ l ≠ k₀}
  let μR : Measure (R → ℝ) := Measure.pi (fun _ : R ↦ uniformIntervalMeasure)
  let B : Set (Fin m → ℝ) :=
    {x : Fin m → ℝ | 0 ≤ x j₀ ∧ x j₀ < v ∧ v < x k₀ ∧ x k₀ ≤ 1 ∧
      |x j₀ + x k₀ - 2 * v| < D ∧
      ∀ l : Fin m, l ≠ j₀ → l ≠ k₀ → x l ∈ Icc (0 : ℝ) 1 \ Ioo (x j₀) (x k₀)}
  have hB : MeasurableSet B := by
    let coord : Fin m → (Fin m → ℝ) → ℝ := fun l x ↦ x l
    have hcoord : ∀ l : Fin m, Measurable (coord l) := fun l ↦ measurable_pi_apply l
    have h1 : MeasurableSet {x : Fin m → ℝ | 0 ≤ x j₀} := measurableSet_Ici.preimage (hcoord j₀)
    have h2 : MeasurableSet {x : Fin m → ℝ | x j₀ < v} := measurableSet_Iio.preimage (hcoord j₀)
    have h3 : MeasurableSet {x : Fin m → ℝ | v < x k₀} := measurableSet_Ioi.preimage (hcoord k₀)
    have h4 : MeasurableSet {x : Fin m → ℝ | x k₀ ≤ 1} := measurableSet_Iic.preimage (hcoord k₀)
    have h5 : MeasurableSet {x : Fin m → ℝ | |x j₀ + x k₀ - 2 * v| < D} :=
      measurableSet_Iio.preimage
        (continuous_abs.measurable.comp (((hcoord j₀).add (hcoord k₀)).sub measurable_const))
    have h6 : MeasurableSet {x : Fin m → ℝ | ∀ l : Fin m, l ≠ j₀ → l ≠ k₀ →
        x l ∈ Icc (0 : ℝ) 1 \ Ioo (x j₀) (x k₀)} := by
      have heq : {x : Fin m → ℝ | ∀ l : Fin m, l ≠ j₀ → l ≠ k₀ →
          x l ∈ Icc (0 : ℝ) 1 \ Ioo (x j₀) (x k₀)} =
          ⋂ l : Fin m, ⋂ (_ : l ≠ j₀), ⋂ (_ : l ≠ k₀),
            (coord l ⁻¹' Icc (0 : ℝ) 1) ∩
              ({x : Fin m → ℝ | x l - x j₀ ≤ 0} ∪ {x : Fin m → ℝ | 0 ≤ x l - x k₀}) := by
        ext x
        simp only [coord, Set.mem_ofPred_eq, mem_iInter, mem_inter_iff, mem_preimage, mem_Icc,
          mem_union, Set.mem_sdiff, mem_Ioo, not_and, not_lt, sub_nonpos, sub_nonneg]
        constructor
        · intro h l hl1 hl2
          refine ⟨(h l hl1 hl2).1, ?_⟩
          by_cases hlt : x j₀ < x l
          · exact Or.inr ((h l hl1 hl2).2 hlt)
          · exact Or.inl (not_lt.mp hlt)
        · intro h l hl1 hl2
          refine ⟨(h l hl1 hl2).1, fun hlt ↦ ?_⟩
          rcases (h l hl1 hl2).2 with hle | hge
          · linarith
          · exact hge
      rw [heq]
      refine MeasurableSet.iInter fun l ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun _ ↦ (measurableSet_Icc.preimage (hcoord l)).inter ?_
      exact (measurableSet_Iic.preimage ((hcoord l).sub (hcoord j₀))).union
        (measurableSet_Ici.preimage ((hcoord l).sub (hcoord k₀)))
    have hBall : B = {x : Fin m → ℝ | 0 ≤ x j₀} ∩ {x : Fin m → ℝ | x j₀ < v} ∩
        {x : Fin m → ℝ | v < x k₀} ∩ {x : Fin m → ℝ | x k₀ ≤ 1} ∩
        {x : Fin m → ℝ | |x j₀ + x k₀ - 2 * v| < D} ∩
        {x : Fin m → ℝ | ∀ l : Fin m, l ≠ j₀ → l ≠ k₀ →
          x l ∈ Icc (0 : ℝ) 1 \ Ioo (x j₀) (x k₀)} := by
      ext x
      simp only [B, Set.mem_ofPred_eq, mem_inter_iff]
      tauto
    rw [hBall]
    exact ((((h1.inter h2).inter h3).inter h4).inter h5).inter h6
  have hae : AEMeasurable (fun ω (j : Fin m) ↦ u ω j) P :=
    aemeasurable_pi_iff.mpr fun j ↦ (hunif j).aemeasurable
  have hpre_eq : {ω | 0 ≤ u ω j₀ ∧ u ω j₀ < v ∧ v < u ω k₀ ∧ u ω k₀ ≤ 1 ∧
      |u ω j₀ + u ω k₀ - 2 * v| < D ∧
      ∀ l : Fin m, l ≠ j₀ → l ≠ k₀ → u ω l ∈ Icc (0 : ℝ) 1 \ Ioo (u ω j₀) (u ω k₀)} =
      (fun ω (j : Fin m) ↦ u ω j) ⁻¹' B := rfl
  have hmp := measurePreserving_splitTwoCoords hjk
  let S : Set (((R → ℝ) × ℝ) × ℝ) := (splitTwoCoords hjk) ⁻¹' B
  have hS : MeasurableSet S := hB.preimage (splitTwoCoords hjk).measurable
  have hP_eq : P ((fun ω (j : Fin m) ↦ u ω j) ⁻¹' B) =
      ((μR.prod uniformIntervalMeasure).prod uniformIntervalMeasure) S := by
    rw [← Measure.map_apply_of_aemeasurable hae hB, map_ofLp_eq_pi hindep hunif,
      ← hmp.measure_preimage hB.nullMeasurableSet]
  rw [hpre_eq, hP_eq, Measure.prod_apply_symm hS]
  let F : ℝ → ℝ → ℝ≥0∞ := fun y z ↦
    if 0 ≤ y ∧ y < v ∧ v < z ∧ z ≤ 1 ∧ |y + z - 2 * v| < D then
      ENNReal.ofReal ((1 - (z - y)) ^ (m - 2))
    else 0
  have h_inner : ∀ y : ℝ, (μR.prod uniformIntervalMeasure) ((fun p ↦ (p, y)) ⁻¹' S) =
      ∫⁻ z, F y z ∂uniformIntervalMeasure := by
    intro y
    have hSy : MeasurableSet ((fun p : (R → ℝ) × ℝ ↦ (p, y)) ⁻¹' S) :=
      hS.preimage (measurable_id.prodMk measurable_const)
    rw [Measure.prod_apply_symm hSy]
    refine lintegral_congr fun z ↦ ?_
    have hset : ((fun w : R → ℝ ↦ (w, z)) ⁻¹' ((fun p : (R → ℝ) × ℝ ↦ (p, y)) ⁻¹' S)) =
        {w : R → ℝ | 0 ≤ y ∧ y < v ∧ v < z ∧ z ≤ 1 ∧ |y + z - 2 * v| < D ∧
          ∀ l : R, w l ∈ Icc (0 : ℝ) 1 \ Ioo y z} := by
      ext w
      simp only [S, mem_preimage, Set.mem_ofPred_eq, B, splitTwoCoords, MeasurableEquiv.coe_mk,
        Equiv.coe_fn_mk]
      constructor
      · rintro ⟨hy0, hyv, hvz, hz1, habs, hl⟩
        refine ⟨by simpa using hy0, by simpa using hyv, by simpa [hjk.symm] using hvz,
          by simpa [hjk.symm] using hz1, by simpa [hjk.symm] using habs, fun l ↦ ?_⟩
        have hlt := hl l.1 l.2.1 l.2.2
        simpa [l.2.1, l.2.2, hjk.symm] using hlt
      · rintro ⟨hy0, hyv, hvz, hz1, habs, hw⟩
        refine ⟨by simpa using hy0, by simpa using hyv, by simpa [hjk.symm] using hvz,
          by simpa [hjk.symm] using hz1, by simpa [hjk.symm] using habs, fun l hl1 hl2 ↦ ?_⟩
        simpa [hl1, hl2, hjk.symm] using hw ⟨l, hl1, hl2⟩
    rw [hset]
    by_cases hcond : 0 ≤ y ∧ y < v ∧ v < z ∧ z ≤ 1 ∧ |y + z - 2 * v| < D
    · have hpi_set : {w : R → ℝ | 0 ≤ y ∧ y < v ∧ v < z ∧ z ≤ 1 ∧ |y + z - 2 * v| < D ∧
          ∀ l : R, w l ∈ Icc (0 : ℝ) 1 \ Ioo y z} =
          Set.univ.pi (fun _ : R ↦ Icc (0 : ℝ) 1 \ Ioo y z) := by
        ext w; simp [hcond]
      have hsub_oo : Ioo y z ⊆ Icc (0 : ℝ) 1 := by
        intro t ht; exact ⟨hcond.1.trans ht.1.le, ht.2.le.trans hcond.2.2.2.1⟩
      have hμ_diff : uniformIntervalMeasure (Icc (0 : ℝ) 1 \ Ioo y z) =
          ENNReal.ofReal (1 - (z - y)) := by
        rw [uniformIntervalMeasure,
          Measure.restrict_apply (measurableSet_Icc.diff measurableSet_Ioo),
          inter_eq_left.mpr sdiff_subset,
          measure_sdiff hsub_oo measurableSet_Ioo.nullMeasurableSet measure_Ioo_lt_top.ne,
          Real.volume_Icc, Real.volume_Ioo, sub_zero,
          ← ENNReal.ofReal_sub 1 (by linarith [hcond.2.1, hcond.2.2.1])]
      have hF_eq : F y z = ENNReal.ofReal ((1 - (z - y)) ^ (m - 2)) := by
        dsimp only [F]
        exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hcond)
      rw [hpi_set, Measure.pi_pi, Finset.prod_const, Finset.card_univ, card_subtype_ne_two hjk,
        hμ_diff, ← ENNReal.ofReal_pow (by linarith [hcond.1, hcond.2.2.2.1]), hF_eq]
    · have hemp : {w : R → ℝ | 0 ≤ y ∧ y < v ∧ v < z ∧ z ≤ 1 ∧ |y + z - 2 * v| < D ∧
          ∀ l : R, w l ∈ Icc (0 : ℝ) 1 \ Ioo y z} = ∅ := by
        ext w
        simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        exact fun a b c d e _ ↦ hcond ⟨a, b, c, d, e⟩
      have hF_eq : F y z = 0 := by
        dsimp only [F]
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hcond h)
      rw [hemp, measure_empty, hF_eq]
  let G : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    if p.2 ∈ Icc (0 : ℝ) 1 ∧ |2 * p.1 + p.2 - 2 * v| < D then
      ENNReal.ofReal ((1 - p.2) ^ (m - 2))
    else 0
  have hG_meas : Measurable G := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Icc (0 : ℝ) 1 ∧ |2 * p.1 + p.2 - 2 * v| < D} :=
      (measurableSet_Icc.preimage measurable_snd).inter
        (measurableSet_Iio.preimage (continuous_abs.measurable.comp
          (((continuous_const.mul continuous_fst).add continuous_snd).sub
            continuous_const).measurable))
    have hfun : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal ((1 - p.2) ^ (m - 2)) :=
      ENNReal.measurable_ofReal.comp
        (((continuous_const.sub continuous_snd).pow (m - 2)).measurable)
    exact Measurable.ite hset hfun measurable_const
  have hFG : ∀ y t : ℝ, F y (y + t) ≤ G (y, t) := by
    intro y t
    by_cases hcond : 0 ≤ y ∧ y < v ∧ v < y + t ∧ y + t ≤ 1 ∧ |y + (y + t) - 2 * v| < D
    · have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have habs : |2 * y + t - 2 * v| < D := by
        convert hcond.2.2.2.2 using 2; ring
      simp only [F, G, hcond, ↓reduceIte, ht_icc, habs, and_self]
      have hsub_eq : 1 - (y + t - y) = 1 - t := by ring
      rw [hsub_eq]
    · simp only [F, hcond, ↓reduceIte, zero_le]
  calc ∫⁻ y, (μR.prod uniformIntervalMeasure) ((fun p ↦ (p, y)) ⁻¹' S)
        ∂uniformIntervalMeasure
      = ∫⁻ y in Icc (0 : ℝ) 1, ∫⁻ z in Icc (0 : ℝ) 1, F y z ∂volume ∂volume := by
        simp_rw [h_inner]; rfl
    _ ≤ ∫⁻ y, ∫⁻ z, F y z ∂volume ∂volume := by
        calc ∫⁻ y in Icc (0 : ℝ) 1, ∫⁻ z in Icc (0 : ℝ) 1, F y z ∂volume ∂volume
            ≤ ∫⁻ y in Icc (0 : ℝ) 1, ∫⁻ z, F y z ∂volume ∂volume :=
              setLIntegral_mono_ae' measurableSet_Icc
                (Filter.Eventually.of_forall fun y _ ↦ setLIntegral_le_lintegral _ _)
          _ ≤ ∫⁻ y, ∫⁻ z, F y z ∂volume ∂volume := setLIntegral_le_lintegral _ _
    _ = ∫⁻ y, ∫⁻ t, F y (y + t) ∂volume ∂volume := by
        refine lintegral_congr fun y ↦ (lintegral_add_left_eq_self (F y) y).symm
    _ ≤ ∫⁻ y, ∫⁻ t, G (y, t) ∂volume ∂volume :=
        lintegral_mono fun y ↦ lintegral_mono fun t ↦ hFG y t
    _ = ∫⁻ p : ℝ × ℝ, G p ∂(volume.prod volume) :=
        (lintegral_prod G hG_meas.aemeasurable).symm
    _ = ∫⁻ t, ∫⁻ y, G (y, t) ∂volume ∂volume :=
        lintegral_prod_symm' G hG_meas
    _ = ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal ((1 - t) ^ (m - 2)) * ENNReal.ofReal D ∂volume := by
        rw [← lintegral_indicator measurableSet_Icc]
        refine lintegral_congr fun t ↦ ?_
        by_cases ht : t ∈ Icc (0 : ℝ) 1
        · simp only [Set.indicator_of_mem ht]
          have heq_y : (fun y ↦ G (y, t)) =
              ({y : ℝ | |2 * y + t - 2 * v| < D}).indicator
                (fun _ ↦ ENNReal.ofReal ((1 - t) ^ (m - 2))) := by
            ext y
            dsimp only [G, Set.indicator]
            by_cases hy : |2 * y + t - 2 * v| < D
            · simp [ht, hy]
            · simp [hy]
          have hset_y : {y : ℝ | |2 * y + t - 2 * v| < D} =
              Ioo ((2 * v - t - D) / 2) ((2 * v - t + D) / 2) := by
            ext y
            simp only [Set.mem_ofPred_eq, mem_Ioo, abs_lt]
            constructor <;> intro h <;> constructor <;> linarith
          rw [heq_y, hset_y, lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo]
          congr 2; ring
        · simp only [Set.indicator_of_notMem ht]
          have hg0 : (fun y ↦ G (y, t)) = fun _ ↦ 0 := by
            ext y
            dsimp only [G]
            exact ite_eq_right_iff.mpr fun h ↦ False.elim (ht h.1)
          rw [hg0, lintegral_zero]
    _ = (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal ((1 - t) ^ (m - 2)) ∂volume) *
          ENNReal.ofReal D :=
        lintegral_mul_const _ (ENNReal.measurable_ofReal.comp
          ((continuous_const.sub continuous_id).pow (m - 2)).measurable)
    _ = ENNReal.ofReal (1 / ((m : ℝ) - 1)) * ENNReal.ofReal D := by
        rw [lintegral_ofReal_one_sub_pow (m - 2)]
        have hm2 : ((m - 2 : ℕ) : ℝ) + 1 = (m : ℝ) - 1 := by
          have h2m : (2 : ℝ) ≤ m := by exact_mod_cast hm
          rw [Nat.cast_sub hm]; ring
        rw [hm2]
    _ = ENNReal.ofReal (D / ((m : ℝ) - 1)) := by
        have h2m : (2 : ℝ) ≤ m := by exact_mod_cast hm
        have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
        have hm1 : 0 ≤ (1 : ℝ) / ((m : ℝ) - 1) := by positivity
        rw [← ENNReal.ofReal_mul hm1]
        congr 1; ring

/-- Part (c) of Lemma 10 (`\label{lemma:good}`, `main.tex:1000-1018`): at any interior
breakpoint $v_i$ ($1 \le i \le n - 1$), for $m \ge 2$ and $D \in \mathbb{R}$, the event
`interiorFlankBad hf D i (u ω)` has probability at most $m D$. -/
theorem prob_interior_flank_bad_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hf : fStar ∈ piecewiseConstantClass n Δv Δf M) {D : ℝ} (hm : 2 ≤ m)
    {i : Fin (n + 1)} (hi0 : 0 < i.1) (hin : i.1 < n) {u : Ω → PosVec m}
    (hindep : ProbabilityTheory.iIndepFun (fun j ω ↦ u ω j) P)
    (hunif : ∀ j : Fin m, pdf.IsUniform (fun ω ↦ u ω j) (Icc (0 : ℝ) 1) P volume) :
    P {ω | interiorFlankBad hf D i (u ω)} ≤ ENNReal.ofReal ((m : ℝ) * D) := by
  let v := targetBreakpoints hf i
  let nullSet : Set Ω := ⋃ j : Fin m, {ω | u ω j = v}
  have hnull : P nullSet = 0 := by
    refine measure_iUnion_null fun j ↦ ?_
    have heq : {ω | u ω j = v} = (fun ω ↦ u ω j) ⁻¹' {v} := rfl
    rw [heq, measure_preimage_of_isUniform_Icc (hunif j) (measurableSet_singleton v)]
    exact measure_mono_null inter_subset_right (measure_singleton v)
  have hsub : {ω | interiorFlankBad hf D i (u ω)} \ nullSet ⊆
      ⋃ j₀ : Fin m, ⋃ k₀ ∈ (Finset.univ.erase j₀),
        {ω | 0 ≤ u ω j₀ ∧ u ω j₀ < v ∧ v < u ω k₀ ∧ u ω k₀ ≤ 1 ∧
          |u ω j₀ + u ω k₀ - 2 * v| < D ∧
          ∀ l : Fin m, l ≠ j₀ → l ≠ k₀ → u ω l ∈ Icc (0 : ℝ) 1 \ Ioo (u ω j₀) (u ω k₀)} := by
    rintro ω ⟨⟨hcnt, hcube, hflank⟩, hnot_null⟩
    have hne_v : ∀ l : Fin m, u ω l ≠ v := fun l hl ↦
      hnot_null (mem_iUnion.mpr ⟨l, hl⟩)
    let rL : Fin n := ⟨i.1 - 1, by omega⟩
    let rR : Fin n := ⟨i.1, hin⟩
    have hrL_succ : targetBreakpoints hf rL.succ = v := by
      congr 1; ext; simp [rL]; omega
    have hrR_cast : targetBreakpoints hf rR.castSucc = v := rfl
    have hExL : ∃ j : Fin m, u ω j ≤ v := by
      have hcL : 0 < pieceNeuronCount hf (u ω) rL := lt_of_lt_of_le (by norm_num) (hcnt rL)
      rw [pieceNeuronCount_apply, Finset.card_pos] at hcL
      rcases hcL with ⟨j, hj⟩
      exact ⟨j, hrL_succ ▸ (Finset.mem_filter.mp hj).2.2⟩
    have hExR : ∃ k : Fin m, v ≤ u ω k := by
      have hcR : 0 < pieceNeuronCount hf (u ω) rR := lt_of_lt_of_le (by norm_num) (hcnt rR)
      rw [pieceNeuronCount_apply, Finset.card_pos] at hcR
      rcases hcR with ⟨k, hk⟩
      exact ⟨k, hrR_cast ▸ (Finset.mem_filter.mp hk).2.1⟩
    obtain ⟨j₀, hj₀_eq, hj₀_le, hj₀_max⟩ := exists_eq_leftFlankPos hExL
    obtain ⟨k₀, hk₀_eq, hk₀_ge, hk₀_min⟩ := exists_eq_rightFlankPos hExR
    have hj₀_lt : u ω j₀ < v := lt_of_le_of_ne hj₀_le (hne_v j₀)
    have hk₀_gt : v < u ω k₀ := lt_of_le_of_ne hk₀_ge (hne_v k₀).symm
    have hjk : j₀ ≠ k₀ := fun h ↦ by linarith [h ▸ hj₀_lt]
    have hj₀_0 : 0 ≤ u ω j₀ := (mem_unitCubePos_iff.mp hcube j₀).1
    have hk₀_1 : u ω k₀ ≤ 1 := (mem_unitCubePos_iff.mp hcube k₀).2
    have habs : |u ω j₀ + u ω k₀ - 2 * v| < D := by
      simpa [v, hj₀_eq, hk₀_eq, add_comm] using hflank
    have hrest : ∀ l : Fin m, l ≠ j₀ → l ≠ k₀ →
        u ω l ∈ Icc (0 : ℝ) 1 \ Ioo (u ω j₀) (u ω k₀) := by
      intro l _ _
      refine ⟨mem_unitCubePos_iff.mp hcube l, fun hmem ↦ ?_⟩
      rcases lt_or_gt_of_ne (hne_v l) with hlt | hgt
      · linarith [hj₀_max l hlt.le, hmem.1]
      · linarith [hk₀_min l hgt.le, hmem.2]
    refine mem_iUnion.mpr ⟨j₀, mem_iUnion₂.mpr ⟨k₀,
      Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ _⟩,
      hj₀_0, hj₀_lt, hk₀_gt, hk₀_1, habs, hrest⟩⟩
  have hmeas_le : P {ω | interiorFlankBad hf D i (u ω)} ≤
      P ({ω | interiorFlankBad hf D i (u ω)} \ nullSet) := by
    calc P {ω | interiorFlankBad hf D i (u ω)}
        ≤ P ({ω | interiorFlankBad hf D i (u ω)} \ nullSet ∪ nullSet) :=
          measure_mono (subset_sdiff_union _ _)
      _ ≤ P ({ω | interiorFlankBad hf D i (u ω)} \ nullSet) + P nullSet :=
          measure_union_le _ _
      _ = P ({ω | interiorFlankBad hf D i (u ω)} \ nullSet) := by rw [hnull, add_zero]
  calc P {ω | interiorFlankBad hf D i (u ω)}
      ≤ P ({ω | interiorFlankBad hf D i (u ω)} \ nullSet) := hmeas_le
    _ ≤ P (⋃ j₀ : Fin m, ⋃ k₀ ∈ (Finset.univ.erase j₀),
          {ω | 0 ≤ u ω j₀ ∧ u ω j₀ < v ∧ v < u ω k₀ ∧ u ω k₀ ≤ 1 ∧
            |u ω j₀ + u ω k₀ - 2 * v| < D ∧
            ∀ l : Fin m, l ≠ j₀ → l ≠ k₀ → u ω l ∈ Icc (0 : ℝ) 1 \ Ioo (u ω j₀) (u ω k₀)}) :=
        measure_mono hsub
    _ ≤ ∑ j₀ : Fin m, P (⋃ k₀ ∈ (Finset.univ.erase j₀),
          {ω | 0 ≤ u ω j₀ ∧ u ω j₀ < v ∧ v < u ω k₀ ∧ u ω k₀ ≤ 1 ∧
            |u ω j₀ + u ω k₀ - 2 * v| < D ∧
            ∀ l : Fin m, l ≠ j₀ → l ≠ k₀ → u ω l ∈ Icc (0 : ℝ) 1 \ Ioo (u ω j₀) (u ω k₀)}) :=
        measure_iUnion_fintype_le P _
    _ ≤ ∑ j₀ : Fin m, ∑ k₀ ∈ (Finset.univ.erase j₀),
          P {ω | 0 ≤ u ω j₀ ∧ u ω j₀ < v ∧ v < u ω k₀ ∧ u ω k₀ ≤ 1 ∧
            |u ω j₀ + u ω k₀ - 2 * v| < D ∧
            ∀ l : Fin m, l ≠ j₀ → l ≠ k₀ → u ω l ∈ Icc (0 : ℝ) 1 \ Ioo (u ω j₀) (u ω k₀)} :=
        Finset.sum_le_sum fun j₀ _ ↦ measure_biUnion_finset_le _ _
    _ ≤ ∑ j₀ : Fin m, ∑ _k₀ ∈ (Finset.univ.erase j₀), ENNReal.ofReal (D / ((m : ℝ) - 1)) :=
        Finset.sum_le_sum fun j₀ _ ↦ Finset.sum_le_sum fun k₀ hk₀ ↦
          prob_flank_pair_le hm hindep hunif (Finset.mem_erase.mp hk₀).1.symm
    _ = ((m * (m - 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (D / ((m : ℝ) - 1)) := by
        simp [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem, mul_assoc]
    _ = ENNReal.ofReal ((m : ℝ) * D) := by
        have h2m : (2 : ℝ) ≤ m := by exact_mod_cast hm
        have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
        have hmm1 : ((m * (m - 1) : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((m : ℝ) * ((m : ℝ) - 1)) := by
          rw [← ENNReal.ofReal_natCast, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m),
            Nat.cast_one]
        rw [hmm1, ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg m) hm1_pos.le)]
        congr 1
        field_simp [hm1_pos.ne']

/-! ## 5. Lemma 10 (`\label{lemma:good}`, `main.tex:957-1025`) -/

/-- Upper bound on the failure probability in Lemma 10: for any
$f^* \in \mathcal{F}_{n, \Delta v, \Delta f, M}$ ($n \ge 2$, $\Delta v > 0$), $\eta \ge 0$, and
$\delta > 0$, if $m \ge \frac{6}{\Delta v} (4 + \log n + \log(1/\delta))$ and
$D = \frac{\delta}{6 (m + 1)^2}$, then $\mathbb{P}(\neg \mathrm{IsGoodInit}(u)) \le \delta$. -/
theorem prob_not_isGoodInit_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hn : 2 ≤ n) (hΔv : 0 < Δv) (hf : fStar ∈ piecewiseConstantClass n Δv Δf M)
    {η δ : ℝ} (hη : 0 ≤ η) (hδ : 0 < δ)
    (hm : (6 / Δv) * (4 + Real.log n + Real.log (1 / δ)) ≤ m)
    {u : Ω → PosVec m} (hindep : ProbabilityTheory.iIndepFun (fun j ω ↦ u ω j) P)
    (hunif : ∀ j : Fin m, pdf.IsUniform (fun ω ↦ u ω j) (Icc (0 : ℝ) 1) P volume) :
    P {ω | ¬ IsGoodInit hf η (δ / (6 * (m + 1 : ℝ) ^ 2)) (u ω)} ≤ ENNReal.ofReal δ := by
  by_cases hδ1 : δ ≤ 1
  · let D : ℝ := δ / (6 * (m + 1 : ℝ) ^ 2)
    have hD : 0 ≤ D := by positivity
    have hlog_n : 0 ≤ Real.log n :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hlog_δ : 0 ≤ Real.log (1 / δ) :=
      Real.log_nonneg (one_le_one_div hδ hδ1)
    have hm_ge_24n : 24 * (n : ℝ) ≤ m := by
      have hmul : (n : ℝ) ≤ 1 / Δv := by
        have h1 := mul_deltaV_le_one hf
        exact le_div_iff₀ hΔv |>.mpr h1
      have h4 : (4 : ℝ) ≤ 4 + Real.log n + Real.log (1 / δ) := by linarith
      calc 24 * (n : ℝ) ≤ 24 * (1 / Δv) := by linarith
        _ = (6 / Δv) * 4 := by ring
        _ ≤ (6 / Δv) * (4 + Real.log n + Real.log (1 / δ)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
        _ ≤ m := hm
    have hm_ge_48 : 48 ≤ m := by
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hm48 : (48 : ℝ) ≤ m := by linarith
      exact_mod_cast hm48
    have hm1 : 1 ≤ m := by omega
    have hm2 : 2 ≤ m := by omega
    let Ecube : Set Ω := {ω | u ω ∉ unitCubePos m}
    let Ea : Set Ω := {ω | ∃ i : Fin n, pieceNeuronCount hf (u ω) i < 6}
    let Eb : Set Ω := {ω | u ω ∈ unitCubePos m ∧ neuronGap η (u ω) < D}
    let idxSet : Finset (Fin (n + 1)) :=
      Finset.univ.filter fun i : Fin (n + 1) ↦ 0 < i.1 ∧ i.1 < n
    let Ec : Set Ω := ⋃ i ∈ idxSet, {ω | interiorFlankBad hf D i (u ω)}
    have hsub : {ω | ¬ IsGoodInit hf η D (u ω)} ⊆ Ecube ∪ Ea ∪ Eb ∪ Ec := by
      intro ω hω
      by_cases hcube : u ω ∈ unitCubePos m
      · by_cases hcnt : ∀ i : Fin n, 6 ≤ pieceNeuronCount hf (u ω) i
        · by_cases hgap : D ≤ neuronGap η (u ω)
          · rw [Set.mem_ofPred_eq, isGoodInit_iff] at hω
            push Not at hω
            rcases hω hcube hcnt hgap with ⟨i, hi0, hin, hflank⟩
            exact Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0, hin⟩,
              ⟨hcnt, hcube, hflank⟩⟩)
          · exact Or.inl (Or.inr ⟨hcube, not_le.mp hgap⟩)
        · push Not at hcnt
          exact Or.inl (Or.inl (Or.inr hcnt))
      · exact Or.inl (Or.inl (Or.inl hcube))
    have hPcube : P Ecube = 0 := by
      rw [show Ecube = {ω | ¬ (u ω ∈ unitCubePos m)} from rfl, ← ae_iff]
      exact ae_mem_unitCubePos_of_isUniform hunif
    have hPa : P Ea ≤ ENNReal.ofReal (δ / 3) :=
      prob_exists_piece_lt_six_le hn hΔv hf hδ hm hindep hunif
    have hPb : P Eb ≤ ENNReal.ofReal (δ / 3) := by
      have hb1 := prob_neuronGap_lt_le hm1 hη hD hindep hunif
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hb2 : 2 * (m : ℝ) * ((m : ℝ) + 1) * D ≤ δ / 3 := by
        have heq : 2 * (m : ℝ) * ((m : ℝ) + 1) * D = (δ / 3) * ((m : ℝ) / ((m : ℝ) + 1)) := by
          dsimp [D]
          field_simp [hm_pos.ne']
          ring
        rw [heq]
        have hfrac : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 :=
          (div_le_one hm_pos).mpr (by linarith)
        nlinarith
      exact hb1.trans (ENNReal.ofReal_le_ofReal hb2)
    have hPc : P Ec ≤ ENNReal.ofReal (δ / 3) := by
      have hidx_card : idxSet.card ≤ n - 1 := by
        have himg : idxSet ⊆ (Finset.univ : Finset (Fin (n - 1))).image
            (fun j : Fin (n - 1) ↦ ⟨j.1 + 1, by omega⟩) := by
          intro i hi
          rcases Finset.mem_filter.mp hi with ⟨_, hi0, hin⟩
          exact Finset.mem_image.mpr ⟨⟨i.1 - 1, by omega⟩, Finset.mem_univ _,
            Fin.ext (by simp; omega)⟩
        exact (Finset.card_le_card himg).trans
          ((Finset.card_image_le).trans (by simp))
      calc P Ec
          ≤ ∑ i ∈ idxSet, P {ω | interiorFlankBad hf D i (u ω)} := measure_biUnion_finset_le _ _
        _ ≤ ∑ _i ∈ idxSet, ENNReal.ofReal ((m : ℝ) * D) :=
            Finset.sum_le_sum fun i hi ↦ by
              rcases Finset.mem_filter.mp hi with ⟨_, hi0, hin⟩
              exact prob_interior_flank_bad_le hf hm2 hi0 hin hindep hunif
        _ = (idxSet.card : ℝ≥0∞) * ENNReal.ofReal ((m : ℝ) * D) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((n - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((m : ℝ) * D) := by
            gcongr
        _ = ENNReal.ofReal (((n - 1 : ℕ) : ℝ) * ((m : ℝ) * D)) := by
            rw [← ENNReal.ofReal_natCast (n - 1), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal (δ / 3) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hn_le : ((n - 1 : ℕ) : ℝ) ≤ m / 24 := by
              have h1 : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
              linarith
            have hm_real_pos : (0 : ℝ) < m := by positivity
            have hm1_ge : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
            have hD_le : D ≤ δ / (6 * (m : ℝ) ^ 2) := by
              dsimp [D]
              exact div_le_div_of_nonneg_left hδ.le (by positivity)
                (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ hm_real_pos.le hm1_ge 2) (by norm_num))
            calc ((n - 1 : ℕ) : ℝ) * ((m : ℝ) * D)
                ≤ (m / 24) * ((m : ℝ) * (δ / (6 * (m : ℝ) ^ 2))) := by
                  refine mul_le_mul hn_le (mul_le_mul_of_nonneg_left hD_le hm_real_pos.le)
                    (by positivity) (by positivity)
              _ = δ / 144 := by field_simp [hm_real_pos.ne']; ring
              _ ≤ δ / 3 := by linarith
    calc P {ω | ¬ IsGoodInit hf η D (u ω)}
        ≤ P (Ecube ∪ Ea ∪ Eb ∪ Ec) := measure_mono hsub
      _ ≤ P (Ecube ∪ Ea ∪ Eb) + P Ec := measure_union_le _ _
      _ ≤ (P (Ecube ∪ Ea) + P Eb) + P Ec := by grw [measure_union_le]
      _ ≤ (P Ecube + P Ea + P Eb) + P Ec := by grw [measure_union_le]
      _ ≤ 0 + ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) := by
          rw [hPcube]
          gcongr
      _ = ENNReal.ofReal δ := by
          rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  · push Not at hδ1
    calc P {ω | ¬ IsGoodInit hf η (δ / (6 * (m + 1 : ℝ) ^ 2)) (u ω)}
        ≤ P univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal 1 := by rw [measure_univ, ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hδ1.le

/-- Lower bound on the `ENNReal` probability of `IsGoodInit` in Lemma 10:
under the hypotheses of `prob_not_isGoodInit_le`,
$\mathbb{P}(\mathrm{IsGoodInit}(u)) \ge \mathrm{ofReal}(1 - \delta)$. -/
theorem prob_isGoodInit_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hn : 2 ≤ n) (hΔv : 0 < Δv) (hf : fStar ∈ piecewiseConstantClass n Δv Δf M)
    {η δ : ℝ} (hη : 0 ≤ η) (hδ : 0 < δ)
    (hm : (6 / Δv) * (4 + Real.log n + Real.log (1 / δ)) ≤ m)
    {u : Ω → PosVec m} (hindep : ProbabilityTheory.iIndepFun (fun j ω ↦ u ω j) P)
    (hunif : ∀ j : Fin m, pdf.IsUniform (fun ω ↦ u ω j) (Icc (0 : ℝ) 1) P volume) :
    ENNReal.ofReal (1 - δ) ≤ P {ω | IsGoodInit hf η (δ / (6 * (m + 1 : ℝ) ^ 2)) (u ω)} := by
  by_cases hδ1 : δ ≤ 1
  · let D : ℝ := δ / (6 * (m + 1 : ℝ) ^ 2)
    have hnull : NullMeasurableSet {ω | IsGoodInit hf η D (u ω)} P :=
      nullMeasurableSet_isGoodInit hf η D fun j ↦ (hunif j).aemeasurable
    have hcompl : {ω | IsGoodInit hf η D (u ω)}ᶜ = {ω | ¬ IsGoodInit hf η D (u ω)} := rfl
    have hnot := prob_not_isGoodInit_le hn hΔv hf hη hδ hm hindep hunif
    rw [ENNReal.ofReal_sub 1 hδ.le, ENNReal.ofReal_one]
    have hsub_compl : P {ω | IsGoodInit hf η D (u ω)} =
        1 - P {ω | ¬ IsGoodInit hf η D (u ω)} := by
      rw [← hcompl, ← prob_compl_eq_one_sub₀ hnull.compl, compl_compl]
    rw [hsub_compl]
    exact tsub_le_tsub_left hnot 1
  · push Not at hδ1
    rw [ENNReal.ofReal_eq_zero.mpr (by linarith)]
    exact bot_le

/-- Lower bound on the real-valued probability `P.real` of `IsGoodInit` in Lemma 10. -/
theorem prob_real_isGoodInit_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hn : 2 ≤ n) (hΔv : 0 < Δv) (hf : fStar ∈ piecewiseConstantClass n Δv Δf M)
    {η δ : ℝ} (hη : 0 ≤ η) (hδ : 0 < δ)
    (hm : (6 / Δv) * (4 + Real.log n + Real.log (1 / δ)) ≤ m)
    {u : Ω → PosVec m} (hindep : ProbabilityTheory.iIndepFun (fun j ω ↦ u ω j) P)
    (hunif : ∀ j : Fin m, pdf.IsUniform (fun ω ↦ u ω j) (Icc (0 : ℝ) 1) P volume) :
    1 - δ ≤ P.real {ω | IsGoodInit hf η (δ / (6 * (m + 1 : ℝ) ^ 2)) (u ω)} := by
  by_cases hδ1 : δ ≤ 1
  · have hge := prob_isGoodInit_ge hn hΔv hf hη hδ hm hindep hunif
    rw [Measure.real_def]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P _)).mp hge
  · push Not at hδ1
    have hnn : 0 ≤ P.real {ω | IsGoodInit hf η (δ / (6 * (m + 1 : ℝ) ^ 2)) (u ω)} := by
      rw [Measure.real_def]
      exact ENNReal.toReal_nonneg
    linarith

/-! ## 6. Canonical Product-Uniform Probability Space Witness -/

/-- Canonical i.i.d. uniform product measure on `PosVec m` with marginals uniform on `[0, 1]`. -/
noncomputable def uniformPosMeasure (m : ℕ) : Measure (PosVec m) :=
  (Measure.pi (fun _ : Fin m ↦ volume.restrict (Icc (0 : ℝ) 1))).map
    (WithLp.toLp 2 : (Fin m → ℝ) → PosVec m)

/-- Defining equality for `uniformPosMeasure`. -/
theorem uniformPosMeasure_def (m : ℕ) :
    uniformPosMeasure m =
      (Measure.pi (fun _ : Fin m ↦ volume.restrict (Icc (0 : ℝ) 1))).map
        (WithLp.toLp 2 : (Fin m → ℝ) → PosVec m) := by rfl

/-- `uniformPosMeasure m` is a probability measure on `PosVec m`. -/
theorem isProbabilityMeasure_uniformPosMeasure (m : ℕ) :
    IsProbabilityMeasure (uniformPosMeasure m) := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_uniformIntervalMeasure
  refine ⟨?_⟩
  rw [uniformPosMeasure,
    Measure.map_apply (WithLp.measurable_toLp 2 (Fin m → ℝ)) MeasurableSet.univ,
    preimage_univ, measure_univ]

/-- The coordinate projections `u ↦ u j` are mutually independent under `uniformPosMeasure m`. -/
theorem iIndepFun_uniformPosMeasure (m : ℕ) :
    ProbabilityTheory.iIndepFun (fun (j : Fin m) (u : PosVec m) ↦ u j) (uniformPosMeasure m) := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_uniformIntervalMeasure
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hS
  have hpi := (ProbabilityTheory.iIndepFun_pi
    (μ := fun _ : Fin m ↦ volume.restrict (Icc (0 : ℝ) 1))
    (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)).measure_inter_preimage_eq_mul S hS
  have hm_inter : MeasurableSet (⋂ j ∈ S, (fun u : PosVec m ↦ u j) ⁻¹' sets j) :=
    MeasurableSet.biInter S.countable_toSet fun j hj ↦
      (hS j hj).preimage (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).measurable
  have hpre_inter : (WithLp.toLp 2 : (Fin m → ℝ) → PosVec m) ⁻¹'
      (⋂ j ∈ S, (fun u : PosVec m ↦ u j) ⁻¹' sets j) =
      ⋂ j ∈ S, (fun x : Fin m → ℝ ↦ x j) ⁻¹' sets j := by
    ext x; simp
  rw [uniformPosMeasure, Measure.map_apply (WithLp.measurable_toLp 2 (Fin m → ℝ)) hm_inter,
    hpre_inter, hpi]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hm_j : MeasurableSet ((fun u : PosVec m ↦ u j) ⁻¹' sets j) :=
    (hS j hj).preimage (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).measurable
  have hpre_j : (WithLp.toLp 2 : (Fin m → ℝ) → PosVec m) ⁻¹'
      ((fun u : PosVec m ↦ u j) ⁻¹' sets j) =
      (fun x : Fin m → ℝ ↦ x j) ⁻¹' sets j := by
    ext x; simp
  rw [Measure.map_apply (WithLp.measurable_toLp 2 (Fin m → ℝ)) hm_j, hpre_j]

/-- Each coordinate `u ↦ u j` is uniformly distributed on `[0, 1]` under `uniformPosMeasure m`. -/
theorem isUniform_uniformPosMeasure (m : ℕ) (j : Fin m) :
    pdf.IsUniform (fun u : PosVec m ↦ u j) (Icc (0 : ℝ) 1) (uniformPosMeasure m) volume := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_uniformIntervalMeasure
  refine ⟨(PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).measurable.aemeasurable, ?_⟩
  rw [uniformPosMeasure,
    Measure.map_map (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).measurable
      (WithLp.measurable_toLp 2 (Fin m → ℝ))]
  have hcomp : (fun u : PosVec m ↦ u j) ∘ (WithLp.toLp 2 : (Fin m → ℝ) → PosVec m) =
      Function.eval j := rfl
  rw [hcomp, Measure.pi_map_eval]
  simp [ProbabilityTheory.cond, Real.volume_Icc]

/-- Non-vacuity witness: for any admissible parameters and $\delta \in (0, 1)$, there exists a
$D$-good initialization vector $u \in \mathrm{PosVec}\ m$ with
$D = \frac{\delta}{6 (m + 1)^2}$. -/
theorem exists_isGoodInit {n m : ℕ} {Δv Δf M : ℝ} {fStar : ℝ → ℝ}
    (hn : 2 ≤ n) (hΔv : 0 < Δv) (hf : fStar ∈ piecewiseConstantClass n Δv Δf M)
    {η δ : ℝ} (hη : 0 ≤ η) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hm : (6 / Δv) * (4 + Real.log n + Real.log (1 / δ)) ≤ m) :
    ∃ u : PosVec m, IsGoodInit hf η (δ / (6 * (m + 1 : ℝ) ^ 2)) u := by
  have : IsProbabilityMeasure (uniformPosMeasure m) :=
    isProbabilityMeasure_uniformPosMeasure m
  have hge := prob_isGoodInit_ge hn hΔv hf hη hδ hm (u := id)
    (iIndepFun_uniformPosMeasure m) (isUniform_uniformPosMeasure m)
  have hpos : 0 < ENNReal.ofReal (1 - δ) := ENNReal.ofReal_pos.mpr (by linarith)
  have hne : (uniformPosMeasure m)
      {u : PosVec m | IsGoodInit hf η (δ / (6 * (m + 1 : ℝ) ^ 2)) u} ≠ 0 :=
    (lt_of_lt_of_le hpos hge).ne'
  exact nonempty_of_measure_ne_zero hne

end Papers.arxiv_2304_09576
