module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ross Ure Anderson, "Intervals and Outer
   Measure on $\mathbb{R}$", arXiv:2312.12440 (v1), https://arxiv.org/abs/2312.12440. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Instances.CantorSet
public import Papers.arxiv_2312_12440.OuterMeasure

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Bases
import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.MeasureTheory.Measure.Lebesgue.CantorSet

/-!
# The Borel Algebra and Non-Closure of $\mathcal{I}$ Under Complementation

Formalization of Section 3.12 (`The Borel Algebra`) and Appendix B (`Proving \mathcal{I} Not Closed
Under Set Complementation`) of Ross Ure Anderson, *Intervals and Outer Measure on $\mathbb{R}$*
(`arXiv:2312.12440v1`).

## Main declarations

* `Papers.«arxiv-2312.12440».borel_eq_generateFrom_systemOfIntervals`,
  `Papers.«arxiv-2312.12440».borel_eq_generateFrom_ordConnected`,
  `Papers.«arxiv-2312.12440».borel_eq_generateFrom_open_intervals`,
  `Papers.«arxiv-2312.12440».borel_eq_generateFrom_closed_intervals`,
  `Papers.«arxiv-2312.12440».borel_eq_generateFrom_isClosed`: characterizations of the Borel
  $\sigma$-algebra $\mathcal{B}$ on $\mathbb{R}$.
* `Papers.«arxiv-2312.12440».measurableSet_caratheodory_realOuterMeasure`: every Borel set is
  Carathéodory measurable for `realOuterMeasure`.
* `Papers.«arxiv-2312.12440».realOuterMeasure_toMeasure_eq_volume`: restricting `realOuterMeasure`
  to the Borel $\sigma$-algebra yields Lebesgue measure `volume`.
* `Papers.«arxiv-2312.12440».realOuterMeasure_iUnion_eq_of_measurableSet`: countable additivity of
  `realOuterMeasure` on pairwise disjoint sequences of Borel measurable sets.
* `Papers.«arxiv-2312.12440».realOuterMeasure_iInter_of_antitone`: continuity from above of
  `realOuterMeasure` along decreasing sequences of Borel measurable sets with finite initial
  outer measure.
* `Papers.«arxiv-2312.12440».sdiff_ordConnected_mem_systemOfIntervals`: closure of the system of
  intervals $\mathcal{I}$ under subtracting a single interval.
* `Papers.«arxiv-2312.12440».realOuterMeasure_cantorSet`,
  `Papers.«arxiv-2312.12440».Icc_zero_one_sdiff_cantorSet_mem_systemOfIntervals`,
  `Papers.«arxiv-2312.12440».realOuterMeasure_Icc_zero_one_sdiff_cantorSet`,
  `Papers.«arxiv-2312.12440».cantorSet_notMem_systemOfIntervals`,
  `Papers.«arxiv-2312.12440».systemOfIntervals_not_compl_closed`: proof via the ternary Cantor set
  that $\mathcal{I}$ is not closed under set complementation.

## Source correspondence

* Section 3.12 (`\label{sec:borel-algebra}`):
  - Generating families for $\mathcal{B}$: `borel_eq_generateFrom_systemOfIntervals`,
    `borel_eq_generateFrom_ordConnected`, `borel_eq_generateFrom_open_intervals`,
    `borel_eq_generateFrom_closed_intervals`, `borel_eq_generateFrom_isOpen`,
    `borel_eq_generateFrom_isClosed`.
  - Outer measure as a Borel measure and continuity from above:
    `measurableSet_caratheodory_realOuterMeasure`, `realOuterMeasure_toMeasure_eq_volume`,
    `realOuterMeasure_iUnion_eq_of_measurableSet`, `realOuterMeasure_iInter_of_antitone`.
* Appendix B (`\label{sec:sys-intervals-not-closed}`):
  - Subtraction of an interval from an element of $\mathcal{I}$:
    `sdiff_ordConnected_mem_systemOfIntervals`.
  - Cantor set counterexample: `realOuterMeasure_cantorSet`,
    `Icc_zero_one_sdiff_cantorSet_mem_systemOfIntervals`,
    `realOuterMeasure_Icc_zero_one_sdiff_cantorSet`, `cantorSet_notMem_systemOfIntervals`,
    `systemOfIntervals_not_compl_closed`.
-/

public section

open Set MeasureTheory Function
open scoped ENNReal Topology

namespace Papers.arxiv_2312_12440

/-! ### Section 3.12: Generating Families for the Borel Algebra $\mathcal{B}$ -/

/-- Every single interval in `ℝ` belongs to the system of intervals $\mathcal{I}$. -/
theorem ordConnected_mem_systemOfIntervals {I : Set ℝ} (hI : I.OrdConnected) :
    I ∈ systemOfIntervals := by
  rw [mem_systemOfIntervals_iff]
  refine ⟨fun n ↦ if n = 0 then I else ∅, fun n ↦ ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact hI
    · exact ordConnected_empty
  · ext x
    simp only [mem_iUnion]
    refine ⟨fun hx ↦ ⟨0, by simp [hx]⟩, ?_⟩
    rintro ⟨n, hn⟩
    split_ifs at hn with h0
    · exact hn
    · simp at hn

/-- The system of intervals $\mathcal{I}$ is closed under countable unions. -/
theorem iUnion_mem_systemOfIntervals {A : ℕ → Set ℝ} (hA : ∀ n, A n ∈ systemOfIntervals) :
    (⋃ n, A n) ∈ systemOfIntervals := by
  simp only [mem_systemOfIntervals_iff] at hA ⊢
  choose I hI_ord hI_eq using hA
  let e : ℕ × ℕ ≃ ℕ := Nat.pairEquiv
  refine ⟨fun k ↦ I (e.symm k).1 (e.symm k).2, fun k ↦ hI_ord _ _, ?_⟩
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨n, hxn⟩
    rw [hI_eq n, mem_iUnion] at hxn
    obtain ⟨m, hxm⟩ := hxn
    refine ⟨e (n, m), ?_⟩
    rw [e.symm_apply_apply]
    exact hxm
  · rintro ⟨k, hxk⟩
    refine ⟨(e.symm k).1, ?_⟩
    rw [hI_eq]
    exact mem_iUnion.mpr ⟨(e.symm k).2, hxk⟩

private lemma isOpen_mem_systemOfIntervals {U : Set ℝ} (hU : IsOpen U) :
    U ∈ systemOfIntervals := by
  let P : Set (ℚ × ℚ) := {p | p.1 < p.2 ∧ Ioo (p.1 : ℝ) p.2 ⊆ U}
  have hU_eq : U = ⋃ p : P, Ioo (p.1.1 : ℝ) p.1.2 := by
    ext x
    simp only [mem_iUnion, Subtype.exists]
    refine ⟨fun hxU ↦ ?_, fun ⟨p, hp, hxp⟩ ↦ hp.2 hxp⟩
    obtain ⟨B, hB_mem, hxB, hBU⟩ := Real.isTopologicalBasis_Ioo_rat.exists_subset_of_mem_open hxU hU
    simp only [mem_iUnion, mem_singleton_iff] at hB_mem
    obtain ⟨a, b, hab, rfl⟩ := hB_mem
    exact ⟨(a, b), ⟨hab, hBU⟩, hxB⟩
  rcases isEmpty_or_nonempty P with hEmpty | hNonempty
  · rw [hU_eq, iUnion_of_empty]
    exact ordConnected_mem_systemOfIntervals ordConnected_empty
  · obtain ⟨f, hf⟩ := exists_surjective_nat P
    rw [mem_systemOfIntervals_iff]
    refine ⟨fun n ↦ Ioo ((f n).1.1 : ℝ) (f n).1.2, fun _ ↦ ordConnected_Ioo, ?_⟩
    rw [hU_eq]
    ext x
    simp only [mem_iUnion]
    refine ⟨fun ⟨p, hxp⟩ ↦ ?_, fun ⟨n, hxn⟩ ↦ ⟨f n, hxn⟩⟩
    obtain ⟨n, rfl⟩ := hf p
    exact ⟨n, hxp⟩

/-- **Section 3.12 (`sec:borel-algebra`)**: $\mathcal{B} = \sigma(\mathcal{I})$, i.e., the Borel
$\sigma$-algebra on $\mathbb{R}$ is generated by the system of intervals $\mathcal{I}$. -/
theorem borel_eq_generateFrom_systemOfIntervals :
    borel ℝ = MeasurableSpace.generateFrom systemOfIntervals := by
  refine le_antisymm ?_ ?_
  · exact MeasurableSpace.generateFrom_mono fun _ hU ↦ isOpen_mem_systemOfIntervals hU
  · refine MeasurableSpace.generateFrom_le ?_
    intro A hA
    obtain ⟨I, hI, rfl⟩ := mem_systemOfIntervals_iff.mp hA
    exact MeasurableSet.iUnion fun n ↦ ordConnected_measurableSet (hI n)

/-- **Section 3.12 (`sec:borel-algebra`)**: $\mathcal{B} = \sigma(\text{all open intervals})$. -/
theorem borel_eq_generateFrom_open_intervals :
    borel ℝ = MeasurableSpace.generateFrom {I : Set ℝ | IsOpen I ∧ I.OrdConnected} := by
  refine le_antisymm ?_ ?_
  · rw [Real.isTopologicalBasis_Ioo_rat.borel_eq_generateFrom]
    refine MeasurableSpace.generateFrom_mono ?_
    intro S hS
    simp only [mem_iUnion, mem_singleton_iff] at hS
    obtain ⟨a, b, _, rfl⟩ := hS
    exact ⟨isOpen_Ioo, ordConnected_Ioo⟩
  · refine MeasurableSpace.generateFrom_le ?_
    rintro I ⟨_, hI⟩
    exact ordConnected_measurableSet hI

/-- **Section 3.12 (`sec:borel-algebra`)**: $\mathcal{B} = \sigma(\text{all intervals})$. -/
theorem borel_eq_generateFrom_ordConnected :
    borel ℝ = MeasurableSpace.generateFrom {I : Set ℝ | I.OrdConnected} := by
  refine le_antisymm ?_ ?_
  · rw [borel_eq_generateFrom_open_intervals]
    exact MeasurableSpace.generateFrom_mono fun _ hI ↦ hI.2
  · exact MeasurableSpace.generateFrom_le fun _ hI ↦ ordConnected_measurableSet hI

/-- **Section 3.12 (`sec:borel-algebra`)**: $\mathcal{B} = \sigma(\text{all closed intervals})$. -/
theorem borel_eq_generateFrom_closed_intervals :
    borel ℝ = MeasurableSpace.generateFrom {I : Set ℝ | IsClosed I ∧ I.OrdConnected} := by
  refine le_antisymm ?_ ?_
  · rw [borel_eq_generateFrom_Icc ℝ]
    refine MeasurableSpace.generateFrom_mono ?_
    rintro S ⟨l, u, _, rfl⟩
    exact ⟨isClosed_Icc, ordConnected_Icc⟩
  · refine MeasurableSpace.generateFrom_le ?_
    rintro I ⟨_, hI⟩
    exact ordConnected_measurableSet hI

/-- **Section 3.12 (`sec:borel-algebra`)**: $\mathcal{B} = \sigma(\text{all open sets})$. -/
theorem borel_eq_generateFrom_isOpen :
    borel ℝ = MeasurableSpace.generateFrom {s : Set ℝ | IsOpen s} :=
  rfl

/-- **Section 3.12 (`sec:borel-algebra`)**: $\mathcal{B} = \sigma(\text{all closed sets})$. -/
theorem borel_eq_generateFrom_isClosed :
    borel ℝ = MeasurableSpace.generateFrom {s : Set ℝ | IsClosed s} :=
  _root_.borel_eq_generateFrom_isClosed

/-! ### Section 3.12: Outer Measure as a Measure on $\mathcal{B}$ -/

private lemma realOuterMeasure_eq_volume (E : Set ℝ) :
    realOuterMeasure E = volume E := by
  refine le_antisymm ?_ ?_
  · by_cases hEtop : volume E = ⊤
    · rw [hEtop]
      exact le_top
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      obtain ⟨U, hEU, hUopen, hUlt⟩ :=
        Set.exists_isOpen_lt_add E hEtop (ENNReal.coe_ne_zero.mpr hε.ne')
      obtain ⟨K, hK_ord, hK_disj, hU_eq⟩ :=
        mem_systemOfIntervals_iff_disjoint.mp (isOpen_mem_systemOfIntervals hUopen)
      have hU_ne_top : volume U ≠ ⊤ := ne_top_of_lt hUlt
      have hK_bdd : ∀ n, BddBelow (K n) ∧ BddAbove (K n) := by
        intro n
        rw [← intervalLength_lt_top_iff_bdd (hK_ord n), intervalLength_eq_volume (hK_ord n)]
        have hKn_sub : K n ⊆ U := hU_eq ▸ subset_iUnion K n
        exact lt_of_le_of_lt (measure_mono hKn_sub) (lt_top_iff_ne_top.mpr hU_ne_top)
      calc
        realOuterMeasure E ≤ realOuterMeasure U := realOuterMeasure_mono hEU
        _ = realOuterMeasure (⋃ n, K n) := by rw [hU_eq]
        _ ≤ ∑' n, realOuterMeasure (K n) := realOuterMeasure_iUnion_le K
        _ = ∑' n, intervalLength (K n) :=
          tsum_congr fun n ↦ realOuterMeasure_eq_intervalLength_of_bdd (hK_ord n)
            (hK_bdd n).1 (hK_bdd n).2
        _ = ∑' n, volume (K n) :=
          tsum_congr fun n ↦ intervalLength_eq_volume (hK_ord n)
        _ = volume (⋃ n, K n) :=
          (measure_iUnion hK_disj fun n ↦ ordConnected_measurableSet (hK_ord n)).symm
        _ = volume U := by rw [← hU_eq]
        _ ≤ volume E + (ε : ℝ≥0∞) := hUlt.le
  · rw [realOuterMeasure_apply]
    refine le_iInf fun I ↦ le_iInf fun hI ↦ le_iInf fun hcov ↦ ?_
    calc
      volume E ≤ volume (⋃ k, I k) := measure_mono hcov
      _ ≤ ∑' k, volume (I k) := measure_iUnion_le I
      _ = ∑' k, intervalLength (I k) :=
        tsum_congr fun k ↦ (intervalLength_eq_volume (hI k).2).symm

/-- **Section 3.12 (`sec:borel-algebra`)**: Every Borel measurable set `E ⊆ ℝ` is
Carathéodory measurable with respect to `realOuterMeasure`. -/
theorem measurableSet_caratheodory_realOuterMeasure {E : Set ℝ} (hE : MeasurableSet E) :
    MeasurableSet[realOuterMeasure.caratheodory] E := by
  have heq : realOuterMeasure = volume.toOuterMeasure := by
    ext s; rw [realOuterMeasure_eq_volume, Measure.toOuterMeasure_apply]
  rw [heq]
  exact le_toOuterMeasure_caratheodory volume E hE

/-- **Section 3.12 (`sec:borel-algebra`)**: Restricting `realOuterMeasure` to the Borel
$\sigma$-algebra $\mathcal{B}$ yields Lebesgue measure `volume` on `ℝ`. -/
theorem realOuterMeasure_toMeasure_eq_volume :
    realOuterMeasure.toMeasure
      (fun _ hE ↦ measurableSet_caratheodory_realOuterMeasure hE) = volume := by
  ext E hE
  rw [MeasureTheory.toMeasure_apply _ _ hE, realOuterMeasure_eq_volume]

/-- **Section 3.12 (`sec:borel-algebra`, Property (B)(2))**: `realOuterMeasure` is countably
additive on pairwise disjoint sequences of Borel measurable sets in `ℝ`. -/
theorem realOuterMeasure_iUnion_eq_of_measurableSet {E : ℕ → Set ℝ}
    (hE : ∀ n, MeasurableSet (E n)) (hdisj : Pairwise (Disjoint on E)) :
    realOuterMeasure (⋃ n, E n) = ∑' n, realOuterMeasure (E n) := by
  simp_rw [realOuterMeasure_eq_volume]
  exact measure_iUnion hdisj hE

/-- **Section 3.12 & Appendix A (`thm:BCT-intervals-problem`, Axler §2.60)**: Measure of a
decreasing intersection — if `(F n)` is a decreasing sequence of Borel measurable sets in `ℝ`
with `realOuterMeasure (F 0) < ⊤`, then `realOuterMeasure (F n) → realOuterMeasure (⋂ n, F n)`. -/
theorem realOuterMeasure_iInter_of_antitone {F : ℕ → Set ℝ}
    (hF : ∀ n, MeasurableSet (F n)) (hanti : Antitone F) (hfin : realOuterMeasure (F 0) < ⊤) :
    Filter.Tendsto (fun n ↦ realOuterMeasure (F n)) Filter.atTop
      (nhds (realOuterMeasure (⋂ n, F n))) := by
  simp_rw [realOuterMeasure_eq_volume]
  have hfin0 : volume (F 0) ≠ ⊤ := by
    rw [← realOuterMeasure_eq_volume]
    exact hfin.ne_top
  exact MeasureTheory.tendsto_measure_iInter_atTop
    (fun n ↦ (hF n).nullMeasurableSet) hanti ⟨0, hfin0⟩

/-! ### Appendix B: Proving $\mathcal{I}$ Not Closed Under Set Complementation -/

/-- **Appendix B (`sec:sys-intervals-not-closed`)**: The system of intervals $\mathcal{I}$ is
closed under subtracting a single interval, since $(\bigcup_n I_n) \setminus I =
\bigcup_n (I_n \setminus I)$. -/
theorem sdiff_ordConnected_mem_systemOfIntervals {A I : Set ℝ}
    (hA : A ∈ systemOfIntervals) (hI : I.OrdConnected) :
    A \ I ∈ systemOfIntervals := by
  obtain ⟨K, hK_ord, rfl⟩ := mem_systemOfIntervals_iff.mp hA
  rw [iUnion_sdiff]
  refine iUnion_mem_systemOfIntervals fun n ↦ ?_
  rcases ordConnected_sdiff_two_intervals (hK_ord n) hI with hsingle | htwo
  · exact ordConnected_mem_systemOfIntervals hsingle
  · obtain ⟨L₁, L₂, hL₁, hL₂, _, _, _, hLeq⟩ := htwo
    rw [hLeq, mem_systemOfIntervals_iff]
    refine ⟨fun m ↦ if m = 0 then L₁ else if m = 1 then L₂ else ∅, fun m ↦ ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact hL₁
      · exact hL₂
      · exact ordConnected_empty
    · ext x
      simp only [mem_union, mem_iUnion]
      constructor
      · rintro (hx1 | hx2)
        · exact ⟨0, by simp [hx1]⟩
        · exact ⟨1, by simp [hx2]⟩
      · rintro ⟨m, hm⟩
        split_ifs at hm with h0 h1
        · exact Or.inl hm
        · exact Or.inr hm
        · simp at hm

/-- **Appendix B (`sec:sys-intervals-not-closed`)**: The ternary Cantor set `cantorSet` has
outer measure `0`. -/
theorem realOuterMeasure_cantorSet : realOuterMeasure cantorSet = 0 := by
  rw [realOuterMeasure_eq_volume, TauCeti.volume_cantorSet]

private lemma one_mem_cantorSet : (1 : ℝ) ∈ cantorSet := by
  refine mem_iInter.mpr fun n ↦ ?_
  induction n with
  | zero => simp [preCantorSet_zero]
  | succ n ih =>
    rw [preCantorSet_succ]
    exact Or.inr ⟨1, ih, by norm_num⟩

/-- **Appendix B (`sec:sys-intervals-not-closed`)**: The complement `Icc 0 1 \ cantorSet` of the
Cantor set inside `[0, 1]` is a countable union of open intervals and hence belongs to
$\mathcal{I}$. -/
theorem Icc_zero_one_sdiff_cantorSet_mem_systemOfIntervals :
    Icc (0 : ℝ) 1 \ cantorSet ∈ systemOfIntervals := by
  have heq : Icc (0 : ℝ) 1 \ cantorSet = Ioo (0 : ℝ) 1 \ cantorSet := by
    ext x
    simp only [mem_sdiff, mem_Icc, mem_Ioo]
    refine ⟨fun ⟨⟨hx0, hx1⟩, hxC⟩ ↦ ⟨⟨lt_of_le_of_ne hx0 (fun h ↦ hxC (h ▸ zero_mem_cantorSet)),
      lt_of_le_of_ne hx1 (fun h ↦ hxC (h ▸ one_mem_cantorSet))⟩, hxC⟩, ?_⟩
    rintro ⟨⟨hx0, hx1⟩, hxC⟩
    exact ⟨⟨hx0.le, hx1.le⟩, hxC⟩
  rw [heq]
  exact isOpen_mem_systemOfIntervals (isOpen_Ioo.sdiff isClosed_cantorSet)

/-- **Appendix B (`sec:sys-intervals-not-closed`)**: `Icc 0 1 \ cantorSet` has outer measure `1`. -/
theorem realOuterMeasure_Icc_zero_one_sdiff_cantorSet :
    realOuterMeasure (Icc (0 : ℝ) 1 \ cantorSet) = 1 := by
  rw [realOuterMeasure_eq_volume]
  have hC_ne_top : volume cantorSet ≠ ⊤ := by simp [TauCeti.volume_cantorSet]
  rw [measure_sdiff cantorSet_subset_unitInterval isClosed_cantorSet.nullMeasurableSet hC_ne_top,
    TauCeti.volume_cantorSet, Real.volume_Icc]
  norm_num

/-- **Appendix B (`sec:sys-intervals-not-closed`)**: The ternary Cantor set `cantorSet` cannot
be expressed as a countable union of intervals in `ℝ`, i.e., `cantorSet ∉ systemOfIntervals`. -/
theorem cantorSet_notMem_systemOfIntervals : cantorSet ∉ systemOfIntervals := by
  intro hC
  obtain ⟨I, hI_ord, hC_eq⟩ := mem_systemOfIntervals_iff.mp hC
  have hBool_uncountable : Uncountable (ℕ → Bool) :=
    uncountable_iff_forall_not_surjective.mpr fun f hf ↦ by
      obtain ⟨n, hn⟩ := hf fun n ↦ !(f n n)
      have hnn := congr_fun hn n
      simp at hnn
  have hC_uncountable : Uncountable cantorSet :=
    cantorSetEquivNatToBool.uncountable_iff.mpr hBool_uncountable
  have hex_not_countable : ∃ k : ℕ, ¬ (I k).Countable := by
    by_contra hall
    push Not at hall
    have hunion_countable : (⋃ n, I n).Countable := Set.countable_iUnion hall
    rw [← hC_eq] at hunion_countable
    have : Countable cantorSet := hunion_countable.to_subtype
    exact not_uncountable hC_uncountable
  obtain ⟨k, hk_uncountable⟩ := hex_not_countable
  have hk_not_subsingleton : ¬ (I k).Subsingleton :=
    fun hsub ↦ hk_uncountable hsub.countable
  rw [Set.not_subsingleton_iff] at hk_not_subsingleton
  obtain ⟨a, ha, b, hb, hab⟩ := hk_not_subsingleton
  have hex_lt : ∃ x y : ℝ, x < y ∧ x ∈ I k ∧ y ∈ I k := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨a, b, hlt, ha, hb⟩
    · exact ⟨b, a, hgt, hb, ha⟩
  obtain ⟨x, y, hxy, hx, hy⟩ := hex_lt
  have hIoo_sub : Ioo x y ⊆ I k :=
    Ioo_subset_Icc_self.trans ((hI_ord k).out hx hy)
  have hIk_sub : I k ⊆ cantorSet := by
    rw [hC_eq]
    exact subset_iUnion I k
  have hle : ENNReal.ofReal (y - x) ≤ 0 := by
    calc
      ENNReal.ofReal (y - x) = realOuterMeasure (Ioo x y) := (realOuterMeasure_Ioo x y).symm
      _ ≤ realOuterMeasure (I k) := realOuterMeasure_mono hIoo_sub
      _ ≤ realOuterMeasure cantorSet := realOuterMeasure_mono hIk_sub
      _ = 0 := realOuterMeasure_cantorSet
  exact not_lt_of_ge hle (ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy))

/-- **Appendix B (`sec:sys-intervals-not-closed`)**: The system of intervals $\mathcal{I}$ is
not closed under set complementation: `U = Icc 0 1 \ cantorSet ∈ systemOfIntervals`, while
`Uᶜ ∉ systemOfIntervals`. -/
theorem systemOfIntervals_not_compl_closed :
    ∃ U ∈ systemOfIntervals, Uᶜ ∉ systemOfIntervals := by
  refine ⟨Icc (0 : ℝ) 1 \ cantorSet, Icc_zero_one_sdiff_cantorSet_mem_systemOfIntervals, ?_⟩
  intro hUc
  have hC_eq : cantorSet = ((Icc (0 : ℝ) 1 \ cantorSet)ᶜ \ Iio (0 : ℝ)) \ Ioi 1 := by
    ext x
    simp only [mem_compl_iff, mem_sdiff, mem_Icc, mem_Iio, mem_Ioi]
    constructor
    · intro hxC
      have hx01 := cantorSet_subset_unitInterval hxC
      exact ⟨⟨fun h ↦ h.2 hxC, not_lt.mpr hx01.1⟩, not_lt.mpr hx01.2⟩
    · rintro ⟨⟨h1, h0⟩, h2⟩
      by_contra hxC
      exact h1 ⟨⟨le_of_not_gt h0, le_of_not_gt h2⟩, hxC⟩
  have h1 : (Icc (0 : ℝ) 1 \ cantorSet)ᶜ \ Iio (0 : ℝ) ∈ systemOfIntervals :=
    sdiff_ordConnected_mem_systemOfIntervals hUc ordConnected_Iio
  have h2 : ((Icc (0 : ℝ) 1 \ cantorSet)ᶜ \ Iio (0 : ℝ)) \ Ioi 1 ∈ systemOfIntervals :=
    sdiff_ordConnected_mem_systemOfIntervals h1 ordConnected_Ioi
  rw [← hC_eq] at h2
  exact cantorSet_notMem_systemOfIntervals h2

end Papers.arxiv_2312_12440
