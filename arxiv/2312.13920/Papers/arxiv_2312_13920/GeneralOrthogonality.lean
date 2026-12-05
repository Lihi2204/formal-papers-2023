module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sophie Grivaux, Étienne Matheron, Quentin Menet,
"Orthogonality of invariant measures for weighted shifts", arXiv:2312.13920 (v1),
https://arxiv.org/abs/2312.13920. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.MetricSpace.Polish
public import Papers.arxiv_2312_13920.Defs

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Nth
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# General Criterion for Orthogonality of Invariant Probability Measures

This module formalizes Section 3 (up to the forward implication of Corollary `ab`) of Grivaux,
Matheron, and Menet, *Orthogonality of invariant measures for weighted shifts*
(`arXiv:2312.13920v1`): the topological-dynamical criterion for mutual singularity of invariant
Borel probability measures on Polish spaces, the five vanishing-measure conditions (i)–(v) on
sequences of Borel sets with all three separating counterexamples, the subsequence convergence
characterization, and the scalar-multiple orthogonality corollary for continuous linear operators.

## Main declarations

- `SeqLimsupEmptySubseq`, `SeqInfMeasureZero`, `SeqInfDiscreteMeasureZero`,
  `SeqInfFinitelySupportedMeasureZero`, `SeqFrequentlyDisjointFinset`: conditions (i)–(v) and their
  equivalences (`forall_tendsto_measure_zero_iff_limsup_eq_empty`,
  `SeqLimsupEmptySubseq.seqInfMeasureZero`, `SeqInfMeasureZero.seqInfDiscreteMeasureZero`,
  `seqInfDiscreteMeasureZero_iff_finitelySupported`,
  `seqInfFinitelySupportedMeasureZero_iff_frequentlyDisjoint`).
- `dirichletSineSet`, `DeRancourtSpace`, `deRancourtSet`, `TwinSineSpace`, `twinSineSet`:
  counterexamples for $(v) \not\Rightarrow (ii)$ and $(ii) \not\Rightarrow (i)$.
- `exists_measurableSet_measure_lt_and_one_sub_lt`,
  `mutuallySingular_of_limsup_preimage_inter_empty`,
  `areOrthogonalWRT_of_limsup_preimage_inter_empty`,
  `mutuallySingular_of_iInf_preimage_inter_eq_zero`: Fact `factCharge` and Theorem `Th1`.
- `limsup_preimage_inter_eq_empty_of_not_exists_subseq_tendsto`,
  `forall_isCompact_limsup_preimage_inter_eq_empty_iff`, `mutuallySingular_smul_of_norm_ne`,
  `areOrthogonalOps_smul_of_norm_ne`: Remark `unpeuutile` and Corollary `ab` (forward implication).

## Source correspondence

- Fact `factCharge`: `exists_measurableSet_measure_lt_and_one_sub_lt`.
- Theorem `Th1`: `mutuallySingular_of_limsup_preimage_inter_empty`,
  `areOrthogonalWRT_of_limsup_preimage_inter_empty`,
  `mutuallySingular_of_iInf_preimage_inter_eq_zero`.
- Remark `unpeuutile`: `limsup_preimage_inter_eq_empty_of_not_exists_subseq_tendsto`,
  `forall_isCompact_limsup_preimage_inter_eq_empty_iff`.
- Corollary `ab` (forward implication): `mutuallySingular_smul_of_norm_ne`,
  `areOrthogonalOps_smul_of_norm_ne`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2312_13920

/-! ### Sequence conditions (i)–(v) and limit characterization -/

/-- Condition (i): there exists an infinite index set $I \subseteq \mathbb{N}$ along which no point
belongs to infinitely many sets $A_n$. -/
def SeqLimsupEmptySubseq {X : Type*} (A : ℕ → Set X) : Prop :=
  ∃ I : Set ℕ, I.Infinite ∧ ∀ x, ¬ (∃ᶠ n in atTop, n ∈ I ∧ x ∈ A n)

theorem seqLimsupEmptySubseq_iff {X : Type*} {A : ℕ → Set X} :
    SeqLimsupEmptySubseq A ↔
      ∃ I : Set ℕ, I.Infinite ∧ ∀ x, ¬ (∃ᶠ n in atTop, n ∈ I ∧ x ∈ A n) := Iff.rfl

/-- Condition (ii): for every Borel probability measure $m$ on $X$, $\inf_n m(A_n) = 0$. -/
def SeqInfMeasureZero {X : Type*} [MeasurableSpace X] (A : ℕ → Set X) : Prop :=
  ∀ m : Measure X, IsProbabilityMeasure m → ⨅ n, m (A n) = 0

theorem seqInfMeasureZero_iff {X : Type*} [MeasurableSpace X] {A : ℕ → Set X} :
    SeqInfMeasureZero A ↔ ∀ m : Measure X, IsProbabilityMeasure m → ⨅ n, m (A n) = 0 := Iff.rfl

/-- Condition (iii): for every discrete probability measure $m$ on $X$, $\inf_n m(A_n) = 0$. -/
def SeqInfDiscreteMeasureZero {X : Type*} [MeasurableSpace X] (A : ℕ → Set X) : Prop :=
  ∀ m : Measure X, IsProbabilityMeasure m →
    (∃ S : Set X, S.Countable ∧ m Sᶜ = 0) → ⨅ n, m (A n) = 0

theorem seqInfDiscreteMeasureZero_iff {X : Type*} [MeasurableSpace X] {A : ℕ → Set X} :
    SeqInfDiscreteMeasureZero A ↔ ∀ m : Measure X, IsProbabilityMeasure m →
      (∃ S : Set X, S.Countable ∧ m Sᶜ = 0) → ⨅ n, m (A n) = 0 := Iff.rfl

/-- Condition (iv): for every finitely supported probability measure $m$ on $X$,
$\inf_n m(A_n) = 0$. -/
def SeqInfFinitelySupportedMeasureZero {X : Type*} [MeasurableSpace X] (A : ℕ → Set X) : Prop :=
  ∀ m : Measure X, IsProbabilityMeasure m →
    (∃ F : Finset X, m (F : Set X)ᶜ = 0) → ⨅ n, m (A n) = 0

theorem seqInfFinitelySupportedMeasureZero_iff {X : Type*} [MeasurableSpace X] {A : ℕ → Set X} :
    SeqInfFinitelySupportedMeasureZero A ↔ ∀ m : Measure X, IsProbabilityMeasure m →
      (∃ F : Finset X, m (F : Set X)ᶜ = 0) → ⨅ n, m (A n) = 0 := Iff.rfl

/-- Condition (v): for every finite subset $F \subseteq X$, infinitely many $A_n$ are disjoint
from $F$. -/
def SeqFrequentlyDisjointFinset {X : Type*} (A : ℕ → Set X) : Prop :=
  ∀ F : Finset X, {n : ℕ | Disjoint (A n) (F : Set X)}.Infinite

theorem seqFrequentlyDisjointFinset_iff {X : Type*} {A : ℕ → Set X} :
    SeqFrequentlyDisjointFinset A ↔
      ∀ F : Finset X, {n : ℕ | Disjoint (A n) (F : Set X)}.Infinite := Iff.rfl

private lemma mem_limsup_atTop_iff_frequently {X : Type*} {A : ℕ → Set X} {x : X} :
    x ∈ limsup A atTop ↔ ∃ᶠ n in atTop, x ∈ A n := by
  rw [limsup_eq_iInf_iSup_of_nat]; simp [frequently_atTop]

private lemma measure_compl_lt_of_one_sub_lt {X : Type*} [MeasurableSpace X]
    (m : Measure X) [IsProbabilityMeasure m] {s : Set X} (hs : MeasurableSet s)
    {δ : ℝ≥0∞} (hδ_le : δ ≤ 1) (hgt : 1 - δ < m s) : m sᶜ < δ := by
  have huniv : m s + m sᶜ = 1 := by
    rw [← measure_union disjoint_compl_right hs.compl, union_compl_self, measure_univ]
  have h2 := (ENNReal.add_lt_add_right (measure_ne_top m _) hgt).trans_eq
    (huniv.trans (tsub_add_cancel_of_le hδ_le).symm)
  exact (ENNReal.add_lt_add_iff_left (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)).mp h2

/-- For measurable sets $A_n$, every probability measure $m$ satisfies $\lim_{n \to \infty} m(A_n)
= 0$ if and only if $\limsup_{n \to \infty} A_n = \emptyset$. -/
theorem forall_tendsto_measure_zero_iff_limsup_eq_empty {X : Type*} [MeasurableSpace X]
    {A : ℕ → Set X} (hA : ∀ n, MeasurableSet (A n)) :
    (∀ m : Measure X, IsProbabilityMeasure m → Tendsto (fun n ↦ m (A n)) atTop (𝓝 0)) ↔
      limsup A atTop = ∅ := by
  refine ⟨fun hm ↦ eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_, fun hlim m hm ↦ ?_⟩
  · have hlt := (hm (Measure.dirac x) inferInstance).eventually (Iio_mem_nhds zero_lt_one)
    rcases ((mem_limsup_atTop_iff_frequently.mp hx).and_eventually hlt).exists with ⟨n, hxn, hlt_n⟩
    rw [Measure.dirac_apply' x (hA n), indicator_of_mem hxn, Pi.one_apply] at hlt_n
    exact lt_irrefl _ hlt_n
  · have := hm
    let B : ℕ → Set X := fun N ↦ ⋃ n ≥ N, A n
    have hB_meas : ∀ N, MeasurableSet (B N) := fun _ ↦
      MeasurableSet.biUnion (to_countable _) fun n _ ↦ hA n
    have hB_anti : Antitone B := fun _ _ hMN ↦
      iUnion₂_mono' fun n hn ↦ ⟨n, le_trans hMN hn, Subset.rfl⟩
    have hB_inter : (⋂ N, B N) = limsup A atTop := limsup_eq_iInf_iSup_of_nat.symm
    have hB_tendsto := tendsto_measure_iInter_atTop (fun N ↦ (hB_meas N).nullMeasurableSet)
      hB_anti ⟨0, measure_ne_top m _⟩
    rw [hB_inter, hlim, measure_empty] at hB_tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_tendsto
      (fun _ ↦ bot_le) fun n ↦ measure_mono (subset_iUnion₂ (s := fun k _ ↦ A k) n le_rfl)

/-- Condition (i) implies condition (ii) for measurable sets $A_n$, by reverse Fatou along $I$. -/
theorem SeqLimsupEmptySubseq.seqInfMeasureZero {X : Type*} [MeasurableSpace X]
    {A : ℕ → Set X} (hA : ∀ n, MeasurableSet (A n)) (h : SeqLimsupEmptySubseq A) :
    SeqInfMeasureZero A := by
  rcases h with ⟨I, hI, hfreq⟩; classical
  let φ : ℕ → ℕ := Nat.nth (· ∈ I)
  have hφ_mono : StrictMono φ := Nat.nth_strictMono hI
  have hlim : limsup (fun k ↦ A (φ k)) atTop = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    rw [mem_limsup_atTop_iff_frequently, frequently_atTop] at hx
    refine hfreq x (frequently_atTop.mpr fun N ↦ ?_)
    rcases hx N with ⟨k, hk, hxk⟩
    exact ⟨φ k, le_trans hk (hφ_mono.id_le k), Nat.nth_mem_of_infinite hI k, hxk⟩
  intro m hm
  have htend := (forall_tendsto_measure_zero_iff_limsup_eq_empty (fun k ↦ hA (φ k))).mpr hlim m hm
  exact le_antisymm (ge_of_tendsto' htend fun k ↦ iInf_le (fun n ↦ m (A n)) (φ k)) bot_le

/-- Condition (ii) implies condition (iii). -/
theorem SeqInfMeasureZero.seqInfDiscreteMeasureZero {X : Type*} [MeasurableSpace X]
    {A : ℕ → Set X} (h : SeqInfMeasureZero A) : SeqInfDiscreteMeasureZero A :=
  fun m hm _ ↦ h m hm

/-- Conditions (iii) and (iv) are equivalent when singletons are measurable. -/
theorem seqInfDiscreteMeasureZero_iff_finitelySupported {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {A : ℕ → Set X} :
    SeqInfDiscreteMeasureZero A ↔ SeqInfFinitelySupportedMeasureZero A := by
  refine ⟨fun h m hm ⟨F, hF⟩ ↦ h m hm ⟨(F : Set X), F.countable_toSet, hF⟩, ?_⟩
  intro h m hm ⟨S, hS_cnt, hmS⟩; have := hm
  have hmS_one : m S = 1 := by
    have huniv := measure_union (μ := m) disjoint_compl_right hS_cnt.measurableSet.compl
    rw [union_compl_self, measure_univ, hmS, add_zero] at huniv; exact huniv.symm
  have hS_ne : S.Nonempty := by
    by_contra hne; rw [not_nonempty_iff_eq_empty] at hne; subst hne; simp at hmS_one
  rcases hS_cnt.exists_eq_range hS_ne with ⟨f, rfl⟩
  classical
  let F : ℕ → Finset X := fun k ↦ (Finset.range (k + 1)).image f
  have hF_mono : Monotone fun k ↦ (F k : Set X) := fun _ _ hij ↦ by
    simp only [F, Finset.coe_image]
    exact image_mono (mod_cast Finset.range_mono (Nat.add_le_add_right hij 1))
  have hF_union : (⋃ k, (F k : Set X)) = range f := by
    ext x; simp only [F, mem_iUnion, Finset.mem_coe, Finset.mem_image, Finset.mem_range, mem_range]
    exact ⟨fun ⟨_, _, _, hfx⟩ ↦ ⟨_, hfx⟩, fun ⟨n, hfx⟩ ↦ ⟨n, n, Nat.lt_succ_self n, hfx⟩⟩
  have hF_tendsto : Tendsto (fun k ↦ m (F k : Set X)) atTop (𝓝 1) := by
    rw [← hmS_one, ← hF_union]; exact tendsto_measure_iUnion_atTop hF_mono
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) bot_le
  rw [zero_add]
  let δ : ℝ≥0∞ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (ENNReal.half_pos hε.ne') (by norm_num)
  have hδ_lt_one : 1 - δ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hδ_pos.ne'
  rcases (hF_tendsto.eventually (Ioi_mem_nhds hδ_lt_one)).exists with ⟨k, hk⟩
  have hFk_meas : MeasurableSet (F k : Set X) := (F k).measurableSet
  have hFk_pos : 0 < m (F k : Set X) := lt_of_le_of_lt bot_le hk
  have hFk_ne_top : m (F k : Set X) ≠ ⊤ := measure_ne_top m _
  have hFk_compl : m (F k : Set X)ᶜ < δ :=
    measure_compl_lt_of_one_sub_lt m hFk_meas (le_trans (min_le_right _ _) (by norm_num)) hk
  let m' : Measure X := (m (F k : Set X))⁻¹ • m.restrict (F k : Set X)
  have hm'_prob : IsProbabilityMeasure m' := ⟨by
    simp only [m', smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hFk_pos.ne' hFk_ne_top⟩
  have hm'_supp : ∃ G : Finset X, m' (G : Set X)ᶜ = 0 :=
    ⟨F k, by simp [m', Measure.restrict_apply hFk_meas.compl]⟩
  rcases iInf_lt_iff.mp ((h m' hm'_prob hm'_supp).symm ▸ hδ_pos) with ⟨n, hn⟩
  have hm_le : m (A n) ≤ m' (A n) + m (F k : Set X)ᶜ := by
    calc m (A n) ≤ m (A n ∩ (F k : Set X) ∪ (F k : Set X)ᶜ) := measure_mono fun x hx ↦ by
            by_cases hxF : x ∈ (F k : Set X); exacts [.inl ⟨hx, hxF⟩, .inr hxF]
      _ ≤ m (A n ∩ (F k : Set X)) + m (F k : Set X)ᶜ := measure_union_le _ _
      _ = m (F k : Set X) * m' (A n) + m (F k : Set X)ᶜ := by
          congr 1; simp only [m', smul_apply, Measure.restrict_apply' hFk_meas, smul_eq_mul,
            ← mul_assoc, ENNReal.mul_inv_cancel hFk_pos.ne' hFk_ne_top, one_mul]
      _ ≤ 1 * m' (A n) + m (F k : Set X)ᶜ := by gcongr; exact prob_le_one
      _ = m' (A n) + m (F k : Set X)ᶜ := by rw [one_mul]
  exact (iInf_le _ n).trans (hm_le.trans ((add_le_add hn.le hFk_compl.le).trans
    ((add_le_add (min_le_left _ _) (min_le_left _ _)).trans_eq (ENNReal.add_halves ε))))

/-- Conditions (iv) and (v) are equivalent for nonempty sets $A_n$ when singletons are
measurable. -/
theorem seqInfFinitelySupportedMeasureZero_iff_frequentlyDisjoint {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {A : ℕ → Set X} (hA_ne : ∀ n, (A n).Nonempty) :
    SeqInfFinitelySupportedMeasureZero A ↔ SeqFrequentlyDisjointFinset A := by
  refine ⟨fun h F ↦ ?_, fun h m _ ⟨F, hF⟩ ↦ ?_⟩
  · by_contra hfin; rw [Set.not_infinite] at hfin
    obtain ⟨N, hN⟩ : ∃ N, ∀ n ≥ N, ¬ Disjoint (A n) (F : Set X) := by
      classical
      exact ⟨hfin.toFinset.sup id + 1, fun n hn hdisj ↦
        absurd (Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hdisj)) (not_le_of_gt hn)⟩
    classical
    let M : ℕ := N + 1
    let a : Fin M → X := fun i ↦ (hA_ne i.1).some
    let G : Finset X := F ∪ Finset.univ.image a
    have hG_ne : G.Nonempty := ⟨a ⟨0, Nat.succ_pos N⟩,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
    have hG_pos : (G.card : ℝ≥0∞) ≠ 0 := mod_cast hG_ne.card_pos.ne'
    have hG_top : (G.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top G.card
    let m : Measure X := (G.card : ℝ≥0∞)⁻¹ • ∑ x ∈ G, Measure.dirac x
    have hm_prob : IsProbabilityMeasure m := ⟨by
      simp only [m, smul_apply, sum_apply, Measure.dirac_apply' _ MeasurableSet.univ,
        indicator_univ, Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hG_pos hG_top⟩
    have hm_supp : ∃ H : Finset X, m (H : Set X)ᶜ = 0 := ⟨G, by
      simp only [m, smul_apply, sum_apply, Measure.dirac_apply' _ G.measurableSet.compl,
        smul_eq_mul, mul_eq_zero]
      exact Or.inr (Finset.sum_eq_zero fun x hx ↦ indicator_of_notMem (by simp [hx]) _)⟩
    have hinf := h m hm_prob hm_supp
    have hle : ∀ n, (G.card : ℝ≥0∞)⁻¹ ≤ m (A n) := fun n ↦ by
      obtain ⟨y, hyA, hyG⟩ : ∃ y, y ∈ A n ∧ y ∈ G := by
        if hn : n < M then
          exact ⟨a ⟨n, hn⟩, (hA_ne n).some_mem,
            Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
        else
          rcases not_disjoint_iff.mp (hN n (le_trans (Nat.le_succ N) (not_lt.mp hn))) with
            ⟨y, hyA, hyF⟩
          exact ⟨y, hyA, Finset.mem_union_left _ hyF⟩
      simp only [m, smul_apply, sum_apply, smul_eq_mul]
      calc (G.card : ℝ≥0∞)⁻¹ = (G.card : ℝ≥0∞)⁻¹ * Measure.dirac y (A n) := by
            rw [Measure.dirac_apply_of_mem hyA, mul_one]
        _ ≤ (G.card : ℝ≥0∞)⁻¹ * ∑ x ∈ G, Measure.dirac x (A n) :=
            mul_le_mul_of_nonneg_left (Finset.single_le_sum
              (f := fun x ↦ Measure.dirac x (A n)) (fun _ _ ↦ bot_le) hyG) bot_le
    exact absurd (le_iInf hle) (by rw [hinf]; exact not_le_of_gt (ENNReal.inv_pos.mpr hG_top))
  · rcases (h F).nonempty with ⟨n, hn⟩
    exact le_antisymm ((iInf_le _ n).trans ((measure_mono hn.subset_compl_right).trans_eq hF))
      bot_le

/-! ### Fact `factCharge` and Theorem `Th1` -/

section OrthogonalityCriterion

private lemma seqLimsupEmptySubseq_preimage_inter {Y : Type*} {T₁ T₂ : Y → Y} {K : Set Y}
    {I : Set ℕ} (hI : I.Infinite)
    (hfreq : ∀ x, ¬ (∃ᶠ n in atTop, n ∈ I ∧ T₁^[n] x ∈ K ∧ T₂^[n] x ∈ K)) :
    SeqLimsupEmptySubseq (fun n ↦ T₁^[n + 1] ⁻¹' K ∩ T₂^[n + 1] ⁻¹' K) := by
  refine ⟨{n : ℕ | n + 1 ∈ I}, ?_, fun x hx ↦ ?_⟩
  · by_contra hfin
    rw [Set.not_infinite] at hfin
    have hsub : I ⊆ insert 0 ((fun n ↦ n + 1) '' {n : ℕ | n + 1 ∈ I}) := fun m hm ↦ by
      rcases m with _ | n; exacts [mem_insert 0 _, mem_insert_of_mem _ ⟨n, hm, rfl⟩]
    exact hI ((hfin.image (fun n ↦ n + 1)).insert 0 |>.subset hsub)
  · rw [frequently_atTop] at hx
    refine hfreq x (frequently_atTop.mpr fun N ↦ ?_)
    rcases hx N with ⟨n, hn, hnI, hxA⟩
    exact ⟨n + 1, Nat.le_succ_of_le hn, hnI, hxA.1, hxA.2⟩

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Measure-infimum version of Fact `factCharge`: if for every compact $K \subseteq X \setminus
\Lambda$ we have $\inf_{n \ge 1} m_1(T_1^{-n}(K) \cap T_2^{-n}(K)) = 0$, then for every
$\varepsilon > 0$ there exists a measurable set $E$ with $m_1(E) < \varepsilon$ and
$1 - \varepsilon < m_2(E)$. -/
theorem exists_measurableSet_lt_and_sub_lt_of_iInf_eq_zero {Λ : Set X} (hΛ : MeasurableSet Λ)
    {T₁ T₂ : X → X} (hT₁ : Continuous T₁) (hT₂ : Continuous T₂)
    {m₁ m₂ : Measure X} [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂]
    (hm₁ : MeasurePreserving T₁ m₁ m₁) (hm₂ : MeasurePreserving T₂ m₂ m₂)
    (hΛ₁ : m₁ Λ = 0) (hΛ₂ : m₂ Λ = 0)
    (hinf : ∀ K : Set X, IsCompact K → K ⊆ Λᶜ →
      ⨅ n : ℕ, m₁ (T₁^[n + 1] ⁻¹' K ∩ T₂^[n + 1] ⁻¹' K) = 0)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ E : Set X, MeasurableSet E ∧ m₁ E < ε ∧ 1 - ε < m₂ E := by
  let δ : ℝ≥0∞ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (ENNReal.half_pos hε.ne') (by norm_num)
  have hδ_lt_one : 1 - δ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hδ_pos.ne'
  have hm₁_compl : m₁ Λᶜ = 1 := by
    have h := measure_union (μ := m₁) disjoint_compl_right hΛ.compl
    rw [union_compl_self, measure_univ, hΛ₁, zero_add] at h; exact h.symm
  have hm₂_compl : m₂ Λᶜ = 1 := by
    have h := measure_union (μ := m₂) disjoint_compl_right hΛ.compl
    rw [union_compl_self, measure_univ, hΛ₂, zero_add] at h; exact h.symm
  obtain ⟨K₁, hK₁_sub, ⟨hK₁_comp, hK₁_closed⟩, hK₁_gt⟩ :=
    innerRegular_isCompact_isClosed_measurableSet_of_finite m₁ hΛ.compl (1 - δ)
      (hm₁_compl.symm ▸ hδ_lt_one)
  obtain ⟨K₂, hK₂_sub, ⟨hK₂_comp, hK₂_closed⟩, hK₂_gt⟩ :=
    innerRegular_isCompact_isClosed_measurableSet_of_finite m₂ hΛ.compl (1 - δ)
      (hm₂_compl.symm ▸ hδ_lt_one)
  let K : Set X := K₁ ∪ K₂
  have hK_meas : MeasurableSet K := (hK₁_closed.union hK₂_closed).measurableSet
  have hm₁K : 1 - δ < m₁ K := lt_of_lt_of_le hK₁_gt (measure_mono subset_union_left)
  have hm₂K : 1 - δ < m₂ K := lt_of_lt_of_le hK₂_gt (measure_mono subset_union_right)
  rcases iInf_lt_iff.mp ((hinf K (hK₁_comp.union hK₂_comp)
    (union_subset hK₁_sub hK₂_sub)).symm ▸ hδ_pos) with ⟨n, hn⟩
  let A : Set X := T₁^[n + 1] ⁻¹' K
  let E : Set X := T₂^[n + 1] ⁻¹' K
  have hA_meas : MeasurableSet A := hK_meas.preimage (hT₁.iterate (n + 1)).measurable
  have hE_meas : MeasurableSet E := hK_meas.preimage (hT₂.iterate (n + 1)).measurable
  have hm₁A : m₁ A = m₁ K := (hm₁.iterate (n + 1)).measure_preimage hK_meas.nullMeasurableSet
  have hm₂E : m₂ E = m₂ K := (hm₂.iterate (n + 1)).measure_preimage hK_meas.nullMeasurableSet
  have hm₁Ac : m₁ Aᶜ < δ :=
    measure_compl_lt_of_one_sub_lt m₁ hA_meas (le_trans (min_le_right _ _) (by norm_num))
      (hm₁A.symm ▸ hm₁K)
  refine ⟨E, hE_meas, ?_, ?_⟩
  · calc m₁ E ≤ m₁ (A ∩ E ∪ Aᶜ) := measure_mono fun x hx ↦ by
            by_cases hxA : x ∈ A; exacts [.inl ⟨hxA, hx⟩, .inr hxA]
      _ ≤ m₁ (A ∩ E) + m₁ Aᶜ := measure_union_le _ _
      _ < δ + δ := ENNReal.add_lt_add hn hm₁Ac
      _ ≤ ε / 2 + ε / 2 := add_le_add (min_le_left _ _) (min_le_left _ _)
      _ = ε := ENNReal.add_halves ε
  · exact (tsub_le_tsub_left (le_trans (min_le_left _ _) ENNReal.half_le_self) 1).trans_lt
      (hm₂K.trans_eq hm₂E.symm)

/-- Fact `factCharge`: under the hypothesis of Theorem `Th1`, for every $\varepsilon > 0$ there
exists a Borel set $E \subseteq X$ with $m_1(E) < \varepsilon$ and $1 - \varepsilon < m_2(E)$. -/
theorem exists_measurableSet_measure_lt_and_one_sub_lt {Λ : Set X} (hΛ : MeasurableSet Λ)
    {T₁ T₂ : X → X} (hT₁ : Continuous T₁) (hT₂ : Continuous T₂)
    {m₁ m₂ : Measure X} [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂]
    (hm₁ : MeasurePreserving T₁ m₁ m₁) (hm₂ : MeasurePreserving T₂ m₂ m₂)
    (hΛ₁ : m₁ Λ = 0) (hΛ₂ : m₂ Λ = 0)
    (hlim : ∀ K : Set X, IsCompact K → K ⊆ Λᶜ →
      ∃ I : Set ℕ, I.Infinite ∧ ∀ x, ¬ (∃ᶠ n in atTop, n ∈ I ∧ T₁^[n] x ∈ K ∧ T₂^[n] x ∈ K))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ E : Set X, MeasurableSet E ∧ m₁ E < ε ∧ 1 - ε < m₂ E := by
  refine exists_measurableSet_lt_and_sub_lt_of_iInf_eq_zero hΛ hT₁ hT₂ hm₁ hm₂ hΛ₁ hΛ₂
    (fun K hK hKΛ ↦ ?_) hε
  rcases hlim K hK hKΛ with ⟨I, hI, hfreq⟩
  have hA_meas : ∀ n, MeasurableSet (T₁^[n + 1] ⁻¹' K ∩ T₂^[n + 1] ⁻¹' K) := fun n ↦
    (hK.isClosed.measurableSet.preimage (hT₁.iterate (n + 1)).measurable).inter
      (hK.isClosed.measurableSet.preimage (hT₂.iterate (n + 1)).measurable)
  exact (seqLimsupEmptySubseq_preimage_inter hI hfreq).seqInfMeasureZero hA_meas m₁ inferInstance

/-- Measure-infimum version of Theorem `Th1`: if for every compact $K \subseteq X \setminus
\Lambda$ and every probability measure $m$ on $X$ we have
$\inf_{n \ge 1} m(T_1^{-n}(K) \cap T_2^{-n}(K)) = 0$, then any $T_1$-invariant probability
measure $m_1$ and $T_2$-invariant probability measure $m_2$ not charging $\Lambda$ are mutually
singular. -/
theorem mutuallySingular_of_iInf_preimage_inter_eq_zero {Λ : Set X} (hΛ : MeasurableSet Λ)
    {T₁ T₂ : X → X} (hT₁ : Continuous T₁) (hT₂ : Continuous T₂)
    {m₁ m₂ : Measure X} [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂]
    (hm₁ : MeasurePreserving T₁ m₁ m₁) (hm₂ : MeasurePreserving T₂ m₂ m₂)
    (hΛ₁ : m₁ Λ = 0) (hΛ₂ : m₂ Λ = 0)
    (hinf : ∀ K : Set X, IsCompact K → K ⊆ Λᶜ → ∀ m : Measure X, IsProbabilityMeasure m →
      ⨅ n : ℕ, m (T₁^[n + 1] ⁻¹' K ∩ T₂^[n + 1] ⁻¹' K) = 0) : m₁ ⟂ₘ m₂ := by
  have hchoose : ∀ k : ℕ, ∃ E : Set X, MeasurableSet E ∧
      m₁ E < (2⁻¹ : ℝ≥0∞) ^ k ∧ 1 - (2⁻¹ : ℝ≥0∞) ^ k < m₂ E := fun k ↦
    exists_measurableSet_lt_and_sub_lt_of_iInf_eq_zero hΛ hT₁ hT₂ hm₁ hm₂ hΛ₁ hΛ₂
      (fun K hK hKΛ ↦ hinf K hK hKΛ m₁ inferInstance) (ENNReal.pow_pos (by norm_num) k)
  choose E hE_meas hm₁E hm₂E using hchoose
  let S : Set X := ⋃ N : ℕ, ⋂ k : ℕ, E (N + k)
  refine ⟨S, MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun k ↦ hE_meas (N + k), ?_, ?_⟩
  · refine le_antisymm ((measure_iUnion_le _).trans ?_) bot_le
    suffices ∀ N, m₁ (⋂ k : ℕ, E (N + k)) = 0 by simp [this]
    intro N
    have hlim : Tendsto (fun k : ℕ ↦ ((2⁻¹ : ℝ≥0∞) ^ (N + k))) atTop (𝓝 0) := by
      simpa [pow_add] using
        ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
          (Or.inr (ENNReal.pow_ne_top (by norm_num)))
    exact le_antisymm (ge_of_tendsto' hlim fun k ↦
      (measure_mono (iInter_subset _ k)).trans (hm₁E (N + k)).le) bot_le
  · have hm₂_compl_le : ∀ n, m₂ (E n)ᶜ ≤ (2⁻¹ : ℝ≥0∞) ^ n := fun n ↦
      (measure_compl_lt_of_one_sub_lt m₂ (hE_meas n) (pow_le_one₀ bot_le (by norm_num))
        (hm₂E n)).le
    rw [show Sᶜ = ⋂ N : ℕ, ⋃ k : ℕ, (E (N + k))ᶜ by simp [S, compl_iUnion, compl_iInter]]
    have hlim : Tendsto (fun N : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ N * 2) atTop (𝓝 0) := by
      simpa using
        ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
          (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
    refine le_antisymm (ge_of_tendsto' hlim fun N ↦ ?_) bot_le
    calc m₂ (⋂ M : ℕ, ⋃ k : ℕ, (E (M + k))ᶜ)
        ≤ m₂ (⋃ k : ℕ, (E (N + k))ᶜ) := measure_mono (iInter_subset _ N)
      _ ≤ ∑' k : ℕ, m₂ (E (N + k))ᶜ := measure_iUnion_le _
      _ ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (N + k) := tsum_le_tsum (fun k ↦ hm₂_compl_le (N + k))
      _ = (2⁻¹ : ℝ≥0∞) ^ N * ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := by
          simp_rw [pow_add, ENNReal.tsum_mul_left]
      _ = (2⁻¹ : ℝ≥0∞) ^ N * 2 := by rw [ENNReal.tsum_geometric_two]

/-- Theorem `Th1`: if for every compact $K \subseteq X \setminus \Lambda$ there exists an infinite
subset $I \subseteq \mathbb{N}$ along which $\limsup_{n \in I} (T_1^{-n}(K) \cap T_2^{-n}(K)) =
\emptyset$, then any $T_1$-invariant probability measure $m_1$ and $T_2$-invariant probability
measure $m_2$ with $m_1(\Lambda) = m_2(\Lambda) = 0$ satisfy $m_1 \perp m_2$. -/
theorem mutuallySingular_of_limsup_preimage_inter_empty {Λ : Set X} (hΛ : MeasurableSet Λ)
    {T₁ T₂ : X → X} (hT₁ : Continuous T₁) (hT₂ : Continuous T₂)
    {m₁ m₂ : Measure X} [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂]
    (hm₁ : MeasurePreserving T₁ m₁ m₁) (hm₂ : MeasurePreserving T₂ m₂ m₂)
    (hΛ₁ : m₁ Λ = 0) (hΛ₂ : m₂ Λ = 0)
    (hlim : ∀ K : Set X, IsCompact K → K ⊆ Λᶜ →
      ∃ I : Set ℕ, I.Infinite ∧ ∀ x, ¬ (∃ᶠ n in atTop, n ∈ I ∧ T₁^[n] x ∈ K ∧ T₂^[n] x ∈ K)) :
    m₁ ⟂ₘ m₂ := by
  refine mutuallySingular_of_iInf_preimage_inter_eq_zero hΛ hT₁ hT₂ hm₁ hm₂ hΛ₁ hΛ₂
    fun K hK hKΛ m hm ↦ ?_
  rcases hlim K hK hKΛ with ⟨I, hI, hfreq⟩
  have hA_meas : ∀ n, MeasurableSet (T₁^[n + 1] ⁻¹' K ∩ T₂^[n + 1] ⁻¹' K) := fun n ↦
    (hK.isClosed.measurableSet.preimage (hT₁.iterate (n + 1)).measurable).inter
      (hK.isClosed.measurableSet.preimage (hT₂.iterate (n + 1)).measurable)
  exact (seqLimsupEmptySubseq_preimage_inter hI hfreq).seqInfMeasureZero hA_meas m hm

/-- Bundled `AreOrthogonalWRT` form of Theorem `Th1` for measures not charging $\Lambda$. -/
theorem areOrthogonalWRT_of_limsup_preimage_inter_empty {Λ : Set X} (hΛ : MeasurableSet Λ)
    {T₁ T₂ : X → X} (hT₁ : Continuous T₁) (hT₂ : Continuous T₂)
    (hlim : ∀ K : Set X, IsCompact K → K ⊆ Λᶜ →
      ∃ I : Set ℕ, I.Infinite ∧ ∀ x, ¬ (∃ᶠ n in atTop, n ∈ I ∧ T₁^[n] x ∈ K ∧ T₂^[n] x ∈ K)) :
    AreOrthogonalWRT (fun m ↦ m Λ = 0) T₁ T₂ :=
  fun _ _ ⟨hprob₁, hm₁⟩ ⟨hprob₂, hm₂⟩ hΛ₁ hΛ₂ ↦
    let _ := hprob₁; let _ := hprob₂
    mutuallySingular_of_limsup_preimage_inter_empty hΛ hT₁ hT₂ hm₁ hm₂ hΛ₁ hΛ₂ hlim

end OrthogonalityCriterion

/-! ### Remark `unpeuutile` and Corollary `ab` (forward direction) -/

/-- Remark `unpeuutile`, $(2) \implies (1)$: if no point $x \in X$ admits a strictly increasing
sequence $(n_k)$ along which both $(T_1^{n_k} x)$ and $(T_2^{n_k} x)$ converge to limits outside
$\Lambda$, then $\limsup_{n \to \infty} (T_1^{-n}(K) \cap T_2^{-n}(K)) = \emptyset$ for every
compact set $K \subseteq X \setminus \Lambda$. -/
theorem limsup_preimage_inter_eq_empty_of_not_exists_subseq_tendsto {X : Type*}
    [TopologicalSpace X] [PolishSpace X] {Λ : Set X} {T₁ T₂ : X → X}
    (h : ¬ ∃ (x u v : X) (φ : ℕ → ℕ), StrictMono φ ∧ u ∉ Λ ∧ v ∉ Λ ∧
      Tendsto (fun k ↦ T₁^[φ k] x) atTop (𝓝 u) ∧ Tendsto (fun k ↦ T₂^[φ k] x) atTop (𝓝 v))
    {K : Set X} (hK : IsCompact K) (hKΛ : K ⊆ Λᶜ) :
    limsup (fun n : ℕ ↦ T₁^[n] ⁻¹' K ∩ T₂^[n] ⁻¹' K) atTop = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro x hx
  obtain ⟨φ₀, hφ₀_mono, hφ₀_mem⟩ :=
    extraction_of_frequently_atTop (mem_limsup_atTop_iff_frequently.mp hx)
  obtain ⟨u, huK, ψ₁, hψ₁_mono, hu_lim⟩ := hK.isSeqCompact fun k ↦ (hφ₀_mem k).1
  obtain ⟨v, hvK, ψ₂, hψ₂_mono, hv_lim⟩ := hK.isSeqCompact fun k ↦ (hφ₀_mem (ψ₁ k)).2
  exact h ⟨x, u, v, φ₀ ∘ ψ₁ ∘ ψ₂, hφ₀_mono.comp (hψ₁_mono.comp hψ₂_mono),
    hKΛ huK, hKΛ hvK, hu_lim.comp hψ₂_mono.tendsto_atTop, hv_lim⟩

/-- Remark `unpeuutile`: when $\Lambda$ is closed, $\limsup_{n \to \infty} (T_1^{-n}(K) \cap
T_2^{-n}(K)) = \emptyset$ holds for every compact $K \subseteq X \setminus \Lambda$ if and only if
no $x \in X$ and strictly increasing sequence $(n_k)$ exist such that $(T_1^{n_k} x)$ and
$(T_2^{n_k} x)$ both converge to limits outside $\Lambda$. -/
theorem forall_isCompact_limsup_preimage_inter_eq_empty_iff {X : Type*}
    [TopologicalSpace X] [PolishSpace X] {Λ : Set X} (hΛ : IsClosed Λ) (T₁ T₂ : X → X) :
    (∀ K : Set X, IsCompact K → K ⊆ Λᶜ →
      limsup (fun n : ℕ ↦ T₁^[n] ⁻¹' K ∩ T₂^[n] ⁻¹' K) atTop = ∅) ↔
      ¬ ∃ (x u v : X) (φ : ℕ → ℕ), StrictMono φ ∧ u ∉ Λ ∧ v ∉ Λ ∧
        Tendsto (fun k ↦ T₁^[φ k] x) atTop (𝓝 u) ∧ Tendsto (fun k ↦ T₂^[φ k] x) atTop (𝓝 v) := by
  refine ⟨?_, fun h K hK hKΛ ↦ limsup_preimage_inter_eq_empty_of_not_exists_subseq_tendsto h hK hKΛ⟩
  rintro h₁ ⟨x, u, v, φ, hφ_mono, huΛ, hvΛ, hu_lim, hv_lim⟩
  rcases eventually_atTop.mp ((hu_lim.eventually (hΛ.isOpen_compl.mem_nhds huΛ)).and
    (hv_lim.eventually (hΛ.isOpen_compl.mem_nhds hvΛ))) with ⟨k₀, hk₀⟩
  let a : ℕ → X := fun k ↦ T₁^[φ (k + k₀)] x
  let b : ℕ → X := fun k ↦ T₂^[φ (k + k₀)] x
  let K : Set X := insert u (range a) ∪ insert v (range b)
  have hK_comp : IsCompact K :=
    (hu_lim.comp (tendsto_add_atTop_nat k₀)).isCompact_insert_range.union
      (hv_lim.comp (tendsto_add_atTop_nat k₀)).isCompact_insert_range
  have hKΛ : K ⊆ Λᶜ := union_subset
    (insert_subset huΛ <| by rintro _ ⟨k, rfl⟩; exact (hk₀ (k + k₀) (Nat.le_add_left k₀ k)).1)
    (insert_subset hvΛ <| by rintro _ ⟨k, rfl⟩; exact (hk₀ (k + k₀) (Nat.le_add_left k₀ k)).2)
  have hx_mem : x ∈ limsup (fun n : ℕ ↦ T₁^[n] ⁻¹' K ∩ T₂^[n] ⁻¹' K) atTop := by
    rw [mem_limsup_atTop_iff_frequently, frequently_atTop]
    exact fun N ↦ ⟨φ (N + k₀), le_trans (Nat.le_add_right N k₀) (hφ_mono.id_le (N + k₀)),
      Or.inl (mem_insert_of_mem _ ⟨N, rfl⟩), Or.inr (mem_insert_of_mem _ ⟨N, rfl⟩)⟩
  rw [h₁ K hK_comp hKΛ] at hx_mem; exact hx_mem

private lemma smul_clm_iterate_apply {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [ContinuousSMul 𝕜 X]
    (T : X →L[𝕜] X) (c : 𝕜) (n : ℕ) (x : X) :
    ((c • T : X →L[𝕜] X)^[n]) x = c ^ n • (T^[n] x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, smul_apply, map_smul,
      Function.iterate_succ_apply', smul_smul, pow_succ']

private lemma subseq_limit_zero_of_norm_lt {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [T2Space X] [ContinuousSMul 𝕜 X]
    (T : X →L[𝕜] X) {a b : 𝕜} (hab : ‖b‖ < ‖a‖) {x u v : X} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hu : Tendsto (fun k ↦ ((a • T : X →L[𝕜] X)^[φ k]) x) atTop (𝓝 u))
    (hv : Tendsto (fun k ↦ ((b • T : X →L[𝕜] X)^[φ k]) x) atTop (𝓝 v)) : v = 0 := by
  have ha_pos : 0 < ‖a‖ := lt_of_le_of_lt (norm_nonneg b) hab
  have ha_ne : a ≠ 0 := norm_pos_iff.mp ha_pos
  have hdiv_lt : ‖b / a‖ < 1 := by rw [norm_div]; exact (div_lt_one ha_pos).mpr hab
  have hpow_zero : Tendsto (fun k ↦ (b / a) ^ φ k) atTop (𝓝 (0 : 𝕜)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_pow, Function.comp_def] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hdiv_lt).comp hφ.tendsto_atTop
  have hsmul := hpow_zero.smul hu; rw [zero_smul] at hsmul
  have heq : (fun k ↦ (b / a) ^ φ k • (((a • T : X →L[𝕜] X)^[φ k]) x)) =
      fun k ↦ ((b • T : X →L[𝕜] X)^[φ k]) x := by
    ext k; rw [smul_clm_iterate_apply, smul_clm_iterate_apply, smul_smul, div_pow,
      div_mul_cancel₀ _ (pow_ne_zero _ ha_ne)]
  exact tendsto_nhds_unique hv (heq ▸ hsmul)

/-- Corollary `ab` (forward direction): on a Polish topological vector space $X$ over $\mathbb{K}$,
if $T \in \mathcal{L}(X)$ and $a, b \in \mathbb{K}$ satisfy $\lVert a \rVert \neq \lVert b \rVert$,
then any $(a T)$-invariant probability measure $m_1$ and $(b T)$-invariant probability measure
$m_2$ with $m_1(\{0\}) = m_2(\{0\}) = 0$ are mutually singular. -/
theorem mutuallySingular_smul_of_norm_ne {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [PolishSpace X] [ContinuousSMul 𝕜 X]
    [MeasurableSpace X] [BorelSpace X]
    (T : X →L[𝕜] X) {a b : 𝕜} (hab : ‖a‖ ≠ ‖b‖)
    {m₁ m₂ : Measure X} [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂]
    (hm₁ : MeasurePreserving (a • T : X →L[𝕜] X) m₁ m₁)
    (hm₂ : MeasurePreserving (b • T : X →L[𝕜] X) m₂ m₂)
    (h0₁ : m₁ {0} = 0) (h0₂ : m₂ {0} = 0) : m₁ ⟂ₘ m₂ := by
  let S₁ : X → X := (a • T : X →L[𝕜] X)
  let S₂ : X → X := (b • T : X →L[𝕜] X)
  refine mutuallySingular_of_limsup_preimage_inter_empty isClosed_singleton.measurableSet
    (a • T : X →L[𝕜] X).continuous (b • T : X →L[𝕜] X).continuous hm₁ hm₂ h0₁ h0₂ fun K hK hK0 ↦ ?_
  refine ⟨univ, infinite_univ, fun x hx ↦ ?_⟩
  have hlim_empty : limsup (fun n : ℕ ↦ S₁^[n] ⁻¹' K ∩ S₂^[n] ⁻¹' K) atTop = ∅ := by
    refine limsup_preimage_inter_eq_empty_of_not_exists_subseq_tendsto ?_ hK hK0
    rintro ⟨_, u, v, φ, hφ, hu0, hv0, hu, hv⟩
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hu0 (mem_singleton_iff.mpr (subseq_limit_zero_of_norm_lt T hlt hφ hv hu))
    · exact hv0 (mem_singleton_iff.mpr (subseq_limit_zero_of_norm_lt T hgt hφ hu hv))
  have hx_mem : x ∈ limsup (fun n : ℕ ↦ S₁^[n] ⁻¹' K ∩ S₂^[n] ⁻¹' K) atTop :=
    mem_limsup_atTop_iff_frequently.mpr (hx.mono fun _ ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩)
  rw [hlim_empty] at hx_mem; exact hx_mem

/-- Bundled `AreOrthogonalOps` form of Corollary `ab` (forward direction). -/
theorem areOrthogonalOps_smul_of_norm_ne {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [PolishSpace X] [ContinuousSMul 𝕜 X]
    [MeasurableSpace X] [BorelSpace X] (T : X →L[𝕜] X) {a b : 𝕜} (hab : ‖a‖ ≠ ‖b‖) :
    AreOrthogonalOps (⇑(a • T)) (⇑(b • T)) :=
  fun _ _ ⟨hprob₁, hm₁⟩ ⟨hprob₂, hm₂⟩ h0₁ h0₂ ↦
    let _ := hprob₁; let _ := hprob₂
    mutuallySingular_smul_of_norm_ne T hab hm₁ hm₂ h0₁ h0₂

/-! ### Counterexample showing `(v) ↛ (ii)` on `[0, 1]` -/

/-- Sequence of Borel subsets $A_n = \{t \in [0, 1] : \lvert \sin(2 \pi (n + 1) t) \rvert \ge
1 / \pi\}$ separating condition (v) from condition (ii). -/
def dirichletSineSet (n : ℕ) : Set (Icc (0 : ℝ) 1) :=
  {t | 1 / Real.pi ≤ |Real.sin (2 * Real.pi * (n + 1 : ℝ) * t.1)|}

@[simp]
theorem mem_dirichletSineSet_iff {n : ℕ} {t : Icc (0 : ℝ) 1} :
    t ∈ dirichletSineSet n ↔ 1 / Real.pi ≤ |Real.sin (2 * Real.pi * (n + 1 : ℝ) * t.1)| := Iff.rfl

/-- Each set `dirichletSineSet n` is Borel measurable in $[0, 1]$. -/
theorem measurableSet_dirichletSineSet (n : ℕ) : MeasurableSet (dirichletSineSet n) :=
  (isClosed_le continuous_const (Continuous.abs
    (Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)))).measurableSet

/-- Each set `dirichletSineSet n` is nonempty. -/
theorem dirichletSineSet_nonempty (n : ℕ) : (dirichletSineSet n).Nonempty := by
  have hden_pos : (0 : ℝ) < 4 * (n + 1 : ℝ) := by positivity
  refine ⟨⟨1 / (4 * (n + 1 : ℝ)), ⟨by positivity, ?_⟩⟩, ?_⟩
  · rw [div_le_one hden_pos]; linarith [Nat.cast_nonneg (α := ℝ) n]
  · rw [mem_dirichletSineSet_iff]
    have harg : 2 * Real.pi * (n + 1 : ℝ) * (1 / (4 * (n + 1 : ℝ))) = Real.pi / 2 := by
      field_simp; ring
    rw [harg, Real.sin_pi_div_two, abs_one]
    exact div_le_one_of_le₀ (by linarith [Real.two_le_pi]) Real.pi_pos.le

private lemma exists_nat_ge_abs_sin_lt (F : Finset (Icc (0 : ℝ) 1)) (N : ℕ) :
    ∃ n ≥ N, ∀ t ∈ F, |Real.sin (2 * Real.pi * (n + 1 : ℝ) * t.1)| < 1 / Real.pi := by
  let S : ℝ := (N + 1 : ℝ)
  let φ : Fin (33 ^ F.card + 1) → (F → Fin 33) := fun k t ↦
    ⟨⌊33 * Int.fract ((k.1 : ℝ) * S * t.1.1)⌋₊,
      (Nat.floor_lt (mul_nonneg (by norm_num) (Int.fract_nonneg _))).mpr
        (mul_lt_of_lt_one_right (by norm_num) (Int.fract_lt_one _))⟩
  obtain ⟨i, j, hij_ne, hφ_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ (by simp)
  wlog hij : i < j generalizing i j
  · exact this j i hij_ne.symm hφ_eq.symm (lt_of_le_of_ne (not_lt.mp hij) hij_ne.symm)
  have hd_pos : 1 ≤ j.1 - i.1 := Nat.one_le_iff_ne_zero.mpr (Nat.sub_ne_zero_of_lt hij)
  let q : ℕ := (j.1 - i.1) * (N + 1)
  have hq_ge : N + 1 ≤ q := (one_mul (N + 1)).symm ▸ Nat.mul_le_mul_right (N + 1) hd_pos
  refine ⟨q - 1, Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self N) hq_ge), ?_⟩
  have hq_cast : ((q - 1 : ℕ) + 1 : ℝ) = ((j.1 : ℝ) - (i.1 : ℝ)) * S := by
    have hq1 := congr_arg (Nat.cast (R := ℝ))
      (Nat.sub_add_cancel (le_trans (Nat.le_add_left 1 N) hq_ge))
    have hcast : (q : ℝ) = ((j.1 : ℝ) - (i.1 : ℝ)) * S := by
      simp only [q, S, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hij.le]
    push_cast at hq1; linarith
  intro t htF
  set u : ℝ := Int.fract ((i.1 : ℝ) * S * t.1)
  set v : ℝ := Int.fract ((j.1 : ℝ) * S * t.1)
  have hbin : ⌊33 * v⌋₊ = ⌊33 * u⌋₊ :=
    congr_arg Fin.val (congr_fun hφ_eq.symm ⟨t, htF⟩)
  have hu_nn : 0 ≤ 33 * u := mul_nonneg (by norm_num) (Int.fract_nonneg _)
  have hv_nn : 0 ≤ 33 * v := mul_nonneg (by norm_num) (Int.fract_nonneg _)
  have hu_lo : (⌊33 * u⌋₊ : ℝ) ≤ 33 * u := Nat.floor_le hu_nn
  have hu_hi : 33 * u < (⌊33 * u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (33 * u)
  have hv_lo : (⌊33 * u⌋₊ : ℝ) ≤ 33 * v := by rw [← hbin]; exact Nat.floor_le hv_nn
  have hv_hi : 33 * v < (⌊33 * u⌋₊ : ℝ) + 1 := by rw [← hbin]; exact Nat.lt_floor_add_one (33 * v)
  have habs_uv : |v - u| < 1 / 33 := abs_lt.mpr ⟨by linarith, by linarith⟩
  let p : ℤ := ⌊(j.1 : ℝ) * S * t.1⌋ - ⌊(i.1 : ℝ) * S * t.1⌋
  have hdiff : ((j.1 : ℝ) - (i.1 : ℝ)) * S * t.1 - (p : ℝ) = v - u := by
    simp only [u, v, p, Int.fract, Int.cast_sub]; ring
  rw [hq_cast, show 2 * Real.pi * (((j.1 : ℝ) - (i.1 : ℝ)) * S) * t.1 =
    2 * Real.pi * (v - u) + (2 * p : ℤ) * Real.pi by
      rw [← hdiff, Int.cast_mul, Int.cast_two]; ring,
    Real.sin_add_int_mul_pi, zpow_mul, zpow_two, neg_one_mul, neg_neg, one_zpow, one_mul]
  have hpi2 : 2 * Real.pi ^ 2 < 33 := by nlinarith [Real.pi_pos, Real.pi_le_four]
  calc |Real.sin (2 * Real.pi * (v - u))| ≤ |2 * Real.pi * (v - u)| := Real.abs_sin_le_abs
    _ = 2 * Real.pi * |v - u| := by rw [abs_mul, abs_of_pos (by positivity)]
    _ < 2 * Real.pi * (1 / 33) := by gcongr
    _ < 1 / Real.pi := by rw [mul_one_div, div_lt_div_iff₀ (by norm_num) Real.pi_pos]; linarith

/-- `dirichletSineSet` satisfies condition (v) via Dirichlet's simultaneous approximation
theorem. -/
theorem seqFrequentlyDisjointFinset_dirichletSineSet :
    SeqFrequentlyDisjointFinset dirichletSineSet := by
  intro F; rw [Set.infinite_iff_exists_gt]; intro N
  obtain ⟨n, hn_ge, hn_lt⟩ := exists_nat_ge_abs_sin_lt F (N + 1)
  refine ⟨n, ?_, Nat.lt_of_succ_le hn_ge⟩
  rw [Set.mem_ofPred_eq, disjoint_left]; exact fun t htA htF ↦ not_le_of_gt (hn_lt t htF) htA

private lemma integral_abs_sin_pi_mul_nat :
    ∀ K : ℕ, ∫ u in (0 : ℝ)..(K : ℝ), |Real.sin (Real.pi * u)| = (K : ℝ) * (2 / Real.pi)
  | 0 => by simp
  | K + 1 => by
    have hcont : Continuous fun u : ℝ ↦ |Real.sin (Real.pi * u)| :=
      Continuous.abs (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := (K : ℝ))
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
      integral_abs_sin_pi_mul_nat K]
    have hshift : (∫ u in (K : ℝ)..((K + 1 : ℕ) : ℝ), |Real.sin (Real.pi * u)|) =
        ∫ v in (0 : ℝ)..1, |Real.sin (Real.pi * (v + (K : ℝ)))| := by
      simpa [Nat.cast_add, Nat.cast_one, add_comm] using
        (intervalIntegral.integral_comp_add_right (fun u ↦ |Real.sin (Real.pi * u)|)
          (K : ℝ) (a := (0 : ℝ)) (b := 1)).symm
    have hcongr : (∫ v in (0 : ℝ)..1, |Real.sin (Real.pi * (v + (K : ℝ)))|) =
        ∫ v in (0 : ℝ)..1, Real.sin (Real.pi * v) :=
      intervalIntegral.integral_congr fun v hv ↦ by
        rw [uIcc_of_le zero_le_one] at hv
        rw [show Real.pi * (v + (K : ℝ)) = Real.pi * v + (K : ℤ) * Real.pi by push_cast; ring,
          Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
        exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
          (mul_nonneg Real.pi_pos.le hv.1) (mul_le_of_le_one_right Real.pi_pos.le hv.2))
    rw [hshift, hcongr, intervalIntegral.integral_comp_mul_left Real.sin Real.pi_ne_zero,
      mul_zero, mul_one, integral_sin, Real.cos_zero, Real.cos_pi, Nat.cast_add, Nat.cast_one]
    ring

/-- `dirichletSineSet` does not satisfy condition (ii): Lebesgue measure $m$ on $[0, 1]$ satisfies
$m(A_n) \ge 1 / \pi$ for every $n$. -/
theorem not_seqInfMeasureZero_dirichletSineSet : ¬ SeqInfMeasureZero dirichletSineSet := by
  intro h
  have hinf := h (volume : Measure (Icc (0 : ℝ) 1)) inferInstance
  have hle : ∀ n : ℕ, ENNReal.ofReal (1 / Real.pi) ≤
      (volume : Measure (Icc (0 : ℝ) 1)) (dirichletSineSet n) := fun n ↦ by
    let M : ℕ := 2 * (n + 1)
    have hM_ne : (M : ℝ) ≠ 0 := by positivity
    let f : ℝ → ℝ := fun t ↦ |Real.sin (2 * Real.pi * (n + 1 : ℝ) * t)|
    have hf_cont : Continuous f :=
      Continuous.abs (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    have hint_val : ∫ t in (0 : ℝ)..1, f t = 2 / Real.pi := by
      have hfeq : (∫ t in (0 : ℝ)..1, f t) =
          ∫ t in (0 : ℝ)..1, |Real.sin (Real.pi * ((M : ℝ) * t))| :=
        intervalIntegral.integral_congr fun t _ ↦ by dsimp [f, M]; congr 2; push_cast; ring
      rw [hfeq, intervalIntegral.integral_comp_mul_left (fun u ↦ |Real.sin (Real.pi * u)|) hM_ne,
        mul_zero, mul_one, integral_abs_sin_pi_mul_nat M, smul_eq_mul, inv_mul_cancel_left₀ hM_ne]
    let B : Set ℝ := Subtype.val '' dirichletSineSet n
    have hB_meas : MeasurableSet B :=
      measurableSet_Icc.subtype_image (measurableSet_dirichletSineSet n)
    have hB_sub : B ⊆ Icc (0 : ℝ) 1 := by rintro _ ⟨t, _, rfl⟩; exact t.2
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1, ENNReal.ofReal (f t) ≤
        ENNReal.ofReal (1 / Real.pi) + B.indicator (fun _ ↦ (1 : ℝ≥0∞)) t := fun t ht ↦ by
      by_cases htB : t ∈ B
      · rw [indicator_of_mem htB]
        exact le_add_of_le_right (ENNReal.ofReal_le_one.mpr (Real.abs_sin_le_one _))
      · rw [indicator_of_notMem htB]
        exact (ENNReal.ofReal_le_ofReal
          (lt_of_not_ge fun hge ↦ htB ⟨⟨t, ht⟩, hge, rfl⟩).le).trans le_self_add
    have hrhs : ENNReal.ofReal (2 / Real.pi) ≤ ENNReal.ofReal (1 / Real.pi) + volume B := by
      rw [← hint_val, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
        ofReal_integral_eq_lintegral_ofReal hf_cont.integrableOn_Icc
          (ae_of_all _ fun _ ↦ abs_nonneg _)]
      refine (setLIntegral_mono' measurableSet_Icc hpt).trans_eq ?_
      rw [lintegral_add_left measurable_const _, setLIntegral_const, Real.volume_Icc, sub_zero,
        ENNReal.ofReal_one, mul_one, lintegral_indicator hB_meas, setLIntegral_const, one_mul,
        Measure.restrict_apply hB_meas, inter_eq_self_of_subset_left hB_sub]
    have h2pi : ENNReal.ofReal (2 / Real.pi) =
        ENNReal.ofReal (1 / Real.pi) + ENNReal.ofReal (1 / Real.pi) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    rw [unitInterval.volume_apply]
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp (h2pi ▸ hrhs)
  exact absurd (le_iInf hle)
    (by rw [hinf]; exact not_le_of_gt (ENNReal.ofReal_pos.mpr (by positivity)))

/-! ### Shared summability and Tonelli helpers for the `(ii) ↛ (i)` counterexamples -/

private lemma summable_and_tsum_le_one_iff_forall_finset {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n) :
    (Summable g ∧ ∑' n, g n ≤ 1) ↔ ∀ F : Finset ℕ, ∑ n ∈ F, g n ≤ 1 := by
  refine ⟨fun ⟨hs, hle⟩ F ↦ (hs.sum_le_tsum F fun n _ ↦ hg n).trans hle, fun hF ↦ ?_⟩
  have hs : Summable g := summable_of_sum_le hg hF
  exact ⟨hs, hs.tsum_le_of_sum_le hF⟩

private lemma ennreal_tsum_ofReal_le_one_of_summable_le_one {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n)
    (hs : Summable g) (hle : ∑' n, g n ≤ 1) : (∑' n, ENNReal.ofReal (g n)) ≤ 1 := by
  rw [tsum_eq_iSup_sum, iSup_le_iff]
  intro F
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hg n, ENNReal.ofReal_le_one]
  exact (hs.sum_le_tsum F fun n _ ↦ hg n).trans hle

private lemma isClosed_summable_tsum_le_one {Y : Type*} [TopologicalSpace Y]
    {f : ℕ → Y → ℝ} (hf_cont : ∀ n, Continuous (f n)) (hf_nn : ∀ n y, 0 ≤ f n y) :
    IsClosed {y : Y | Summable (fun n ↦ f n y) ∧ (∑' n, f n y) ≤ 1} := by
  have heq : {y : Y | Summable (fun n ↦ f n y) ∧ (∑' n, f n y) ≤ 1} =
      ⋂ F : Finset ℕ, {y : Y | ∑ n ∈ F, f n y ≤ 1} := by
    ext y; simp only [Set.mem_ofPred_eq, mem_iInter]
    exact summable_and_tsum_le_one_iff_forall_finset fun n ↦ hf_nn n y
  rw [heq]; refine isClosed_iInter fun F ↦ isClosed_le ?_ continuous_const; fun_prop

private lemma tsum_ofReal_inv_succ_eq_top :
    (∑' n : ℕ, ENNReal.ofReal (1 / (n + 1 : ℝ))) = ⊤ := by
  by_contra hne_top
  set S : ℝ≥0∞ := ∑' n : ℕ, ENNReal.ofReal (1 / (n + 1 : ℝ))
  have hsum : Summable fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ) := by
    refine summable_of_sum_le (c := S.toReal) (fun n ↦ by positivity) fun F ↦ ?_
    refine (ENNReal.ofReal_le_iff_le_toReal hne_top).mp ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by positivity]
    exact sum_le_tsum F
  refine Real.not_summable_natCast_inv ?_
  rw [← summable_nat_add_iff 1]; simpa [one_div] using hsum

private lemma seqInfMeasureZero_of_harmonic_bound {X : Type*} [MeasurableSpace X]
    {A : ℕ → Set X} (hA : ∀ n, MeasurableSet (A n))
    {f : ℕ → X → ℝ} (hf_meas : ∀ n, Measurable (f n)) (hf_nn : ∀ n x, 0 ≤ f n x)
    (hf_sum : ∀ x, Summable (fun n ↦ f n x) ∧ (∑' n, f n x) ≤ 1)
    {c : ℝ} (hc : 0 < c) (hbound : ∀ n x, x ∈ A n → c / (n + 1 : ℝ) ≤ f n x) :
    SeqInfMeasureZero A := by
  intro m hm; have := hm; by_contra hne
  set δ : ℝ≥0∞ := ⨅ n, m (A n)
  have htsum_le : (∑' n : ℕ, ENNReal.ofReal (c / (n + 1 : ℝ)) * m (A n)) ≤ 1 := by
    calc (∑' n : ℕ, ENNReal.ofReal (c / (n + 1 : ℝ)) * m (A n))
        = ∑' n : ℕ, ∫⁻ x, (A n).indicator (fun _ ↦ ENNReal.ofReal (c / (n + 1 : ℝ))) x ∂m := by
          congr 1; ext n; rw [lintegral_indicator (hA n), setLIntegral_const]
      _ ≤ ∑' n : ℕ, ∫⁻ x, ENNReal.ofReal (f n x) ∂m := by
          refine tsum_le_tsum fun n ↦ lintegral_mono fun x ↦ ?_
          by_cases hx : x ∈ A n
          · rw [indicator_of_mem hx]; exact ENNReal.ofReal_le_ofReal (hbound n x hx)
          · rw [indicator_of_notMem hx]; exact bot_le
      _ = ∫⁻ x, (∑' n : ℕ, ENNReal.ofReal (f n x)) ∂m :=
          (lintegral_tsum fun n ↦ (hf_meas n).ennreal_ofReal.aemeasurable).symm
      _ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂m := lintegral_mono fun x ↦
          ennreal_tsum_ofReal_le_one_of_summable_le_one (fun n ↦ hf_nn n x)
            (hf_sum x).1 (hf_sum x).2
      _ = 1 := by rw [lintegral_const, measure_univ, mul_one]
  have htop : (ENNReal.ofReal c * δ) * (∑' n : ℕ, ENNReal.ofReal (1 / (n + 1 : ℝ))) ≤ 1 := by
    rw [← ENNReal.tsum_mul_left]
    refine le_trans (tsum_le_tsum fun n ↦ ?_) htsum_le
    rw [show ENNReal.ofReal (c / (n + 1 : ℝ)) =
      ENNReal.ofReal c * ENNReal.ofReal (1 / (n + 1 : ℝ)) by
        rw [← ENNReal.ofReal_mul hc.le, mul_one_div]]
    calc ENNReal.ofReal c * δ * ENNReal.ofReal (1 / (n + 1 : ℝ))
        = ENNReal.ofReal c * ENNReal.ofReal (1 / (n + 1 : ℝ)) * δ := by ring
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal (1 / (n + 1 : ℝ)) * m (A n) := by
          gcongr; exact iInf_le _ n
  have hcδ_ne : ENNReal.ofReal c * δ ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr hc).ne' hne
  rw [tsum_ofReal_inv_succ_eq_top, ENNReal.mul_top hcδ_ne] at htop
  exact absurd htop (not_le_of_gt ENNReal.one_lt_top)

private noncomputable def chooseGtInSet (I : Set ℕ) (hI : I.Infinite) : ℕ → ℕ
  | 0 => (hI.exists_gt 20).choose
  | k + 1 => (hI.exists_gt (max (chooseGtInSet I hI k + 4) (20 * 2 ^ (k + 1)))).choose

private lemma chooseGtInSet_mem {I : Set ℕ} (hI : I.Infinite) : ∀ k, chooseGtInSet I hI k ∈ I
  | 0 => (hI.exists_gt 20).choose_spec.1
  | k + 1 => (hI.exists_gt (max (chooseGtInSet I hI k + 4) (20 * 2 ^ (k + 1)))).choose_spec.1

private lemma chooseGtInSet_step {I : Set ℕ} (hI : I.Infinite) (k : ℕ) :
    chooseGtInSet I hI k + 4 ≤ chooseGtInSet I hI (k + 1) :=
  le_of_lt (lt_of_le_of_lt (le_max_left _ _)
    (hI.exists_gt (max (chooseGtInSet I hI k + 4) (20 * 2 ^ (k + 1)))).choose_spec.2)

private lemma chooseGtInSet_lb {I : Set ℕ} (hI : I.Infinite) :
    ∀ k, 20 * 2 ^ k ≤ chooseGtInSet I hI k
  | 0 => le_of_lt (hI.exists_gt 20).choose_spec.2
  | k + 1 => le_of_lt (lt_of_le_of_lt (le_max_right _ _)
      (hI.exists_gt (max (chooseGtInSet I hI k + 4) (20 * 2 ^ (k + 1)))).choose_spec.2)

private lemma chooseGtInSet_strictMono {I : Set ℕ} (hI : I.Infinite) :
    StrictMono (chooseGtInSet I hI) :=
  strictMono_nat_of_lt_succ fun k ↦ by linarith [chooseGtInSet_step hI k]

private lemma summable_half_pow_succ : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) := by
  simpa [pow_succ'] using summable_geometric_two.mul_left (1 / 2 : ℝ)

private lemma tsum_half_pow_succ : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
  simp_rw [pow_succ', tsum_mul_left, tsum_geometric_two]; norm_num

/-! ### Counterexample 1 showing `(ii) ↛ (i)`: de Rancourt's Cantor-space example -/

/-- Closed subset of the Cantor space $\mathbb{N} \to \mathrm{Bool}$ consisting of subsets
$J \subseteq \mathbb{N}$ with $\sum_{n \in J} \frac{1}{n + 1} \le 1$. -/
def deRancourtSubspace : Set (ℕ → Bool) :=
  {J : ℕ → Bool |
    Summable (fun n : ℕ ↦ if J n then (1 : ℝ) / (n + 1 : ℝ) else 0) ∧
      (∑' n : ℕ, if J n then (1 : ℝ) / (n + 1 : ℝ) else 0) ≤ 1}

/-- `deRancourtSubspace` is closed in the product topology on $\mathbb{N} \to \mathrm{Bool}$. -/
theorem isClosed_deRancourtSubspace : IsClosed deRancourtSubspace :=
  isClosed_summable_tsum_le_one
    (fun n ↦ (continuous_of_discreteTopology (f := fun b : Bool ↦
      if b then (1 : ℝ) / (n + 1 : ℝ) else 0)).comp (continuous_apply n))
    (fun _ _ ↦ by positivity)

/-- de Rancourt's compact Polish subspace of $\mathbb{N} \to \mathrm{Bool}$. -/
abbrev DeRancourtSpace : Type := deRancourtSubspace

/-- `DeRancourtSpace` is a Polish space as a closed subspace of $\mathbb{N} \to \mathrm{Bool}$. -/
instance instPolishSpaceDeRancourtSpace : PolishSpace DeRancourtSpace := by
  let emb : Bool → ℝ := fun b ↦ if b then 1 else 0
  have : PolishSpace Bool :=
    ((continuous_of_discreteTopology (f := emb)).isClosedEmbedding
      fun a b h ↦ by cases a <;> cases b <;> first | rfl | norm_num [emb] at h).polishSpace
  exact isClosed_deRancourtSubspace.polishSpace

/-- `DeRancourtSpace` is compact as a closed subspace of $\mathbb{N} \to \mathrm{Bool}$. -/
instance instCompactSpaceDeRancourtSpace : CompactSpace DeRancourtSpace :=
  isCompact_iff_compactSpace.mp isClosed_deRancourtSubspace.isCompact

/-- Coordinate clopen sets $A_n = \{J \in X : n \in J\}$ in `DeRancourtSpace`. -/
def deRancourtSet (n : ℕ) : Set DeRancourtSpace := {J | J.1 n = true}

@[simp]
theorem mem_deRancourtSet_iff {n : ℕ} {J : DeRancourtSpace} :
    J ∈ deRancourtSet n ↔ J.1 n = true := Iff.rfl

/-- Each `deRancourtSet n` is Borel measurable. -/
theorem measurableSet_deRancourtSet (n : ℕ) : MeasurableSet (deRancourtSet n) :=
  (isClosed_singleton.preimage ((continuous_apply n).comp continuous_subtype_val)).measurableSet

/-- Each `deRancourtSet n` is nonempty. -/
theorem deRancourtSet_nonempty (n : ℕ) : (deRancourtSet n).Nonempty := by
  let J : ℕ → Bool := fun k ↦ decide (k = n)
  have hJ : J ∈ deRancourtSubspace := by
    rw [deRancourtSubspace, Set.mem_ofPred_eq,
      summable_and_tsum_le_one_iff_forall_finset fun _ ↦ by positivity]
    intro F
    have hsub : {k ∈ F | J k = true} ⊆ ({n} : Finset ℕ) := fun k hk ↦ by simp [J] at hk; simp [hk]
    calc ∑ k ∈ F, (if J k then (1 : ℝ) / (k + 1 : ℝ) else 0)
        = ∑ k ∈ F with J k = true, (1 : ℝ) / (k + 1 : ℝ) := by rw [← Finset.sum_filter]
      _ ≤ ∑ k ∈ ({n} : Finset ℕ), (1 : ℝ) / (k + 1 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = (1 : ℝ) / (n + 1 : ℝ) := by simp
      _ ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  exact ⟨⟨J, hJ⟩, by simp [J]⟩

/-- `deRancourtSet` satisfies condition (ii) via Tonelli's theorem and harmonic divergence. -/
theorem seqInfMeasureZero_deRancourtSet : SeqInfMeasureZero deRancourtSet :=
  seqInfMeasureZero_of_harmonic_bound measurableSet_deRancourtSet
    (f := fun n J ↦ if J.1 n then (1 : ℝ) / (n + 1 : ℝ) else 0)
    (fun n ↦ ((continuous_of_discreteTopology (f := fun b : Bool ↦
      if b then (1 : ℝ) / (n + 1 : ℝ) else 0)).comp
        ((continuous_apply n).comp continuous_subtype_val)).measurable)
    (fun _ _ ↦ by positivity) (fun J ↦ J.2) zero_lt_one
    (fun _ _ hJ ↦ by simp [mem_deRancourtSet_iff.mp hJ])

/-- `deRancourtSet` does not satisfy condition (i): every infinite $I \subseteq \mathbb{N}$
contains an infinite subset $J \subseteq I$ with $\sum_{n \in J} \frac{1}{n + 1} \le 1$. -/
theorem not_seqLimsupEmptySubseq_deRancourtSet : ¬ SeqLimsupEmptySubseq deRancourtSet := by
  rintro ⟨I, hI, hfreq⟩; classical
  let m : ℕ → ℕ := chooseGtInSet I hI
  have hm_mono : StrictMono m := chooseGtInSet_strictMono hI
  let J : ℕ → Bool := fun n ↦ decide (n ∈ range m)
  have hJ : J ∈ deRancourtSubspace := by
    rw [deRancourtSubspace, Set.mem_ofPred_eq,
      summable_and_tsum_le_one_iff_forall_finset fun _ ↦ by positivity]
    intro F
    let K : Finset ℕ := F.preimage m hm_mono.injective.injOn
    have hsub : {n ∈ F | J n = true} ⊆ K.image m := fun n hn ↦ by
      simp only [Finset.mem_filter, J, decide_eq_true_eq, mem_range] at hn
      rcases hn.2 with ⟨k, rfl⟩; exact Finset.mem_image_of_mem m (Finset.mem_preimage.mpr hn.1)
    calc ∑ n ∈ F, (if J n then (1 : ℝ) / (n + 1 : ℝ) else 0)
        = ∑ n ∈ F with J n = true, (1 : ℝ) / (n + 1 : ℝ) := by rw [← Finset.sum_filter]
      _ ≤ ∑ n ∈ K.image m, (1 : ℝ) / (n + 1 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = ∑ k ∈ K, (1 : ℝ) / (m k + 1 : ℝ) := Finset.sum_image hm_mono.injective.injOn
      _ ≤ ∑ k ∈ K, (1 / 2 : ℝ) ^ (k + 1) := Finset.sum_le_sum fun k _ ↦ by
          rw [one_div_pow]
          have hlb : 20 * 2 ^ k ≤ m k := chooseGtInSet_lb hI k
          exact one_div_le_one_div_of_le (by positivity)
            (mod_cast (by rw [pow_succ]; omega : 2 ^ (k + 1) ≤ m k + 1))
      _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) :=
          summable_half_pow_succ.sum_le_tsum K fun _ _ ↦ by positivity
      _ = 1 := tsum_half_pow_succ
  exact hfreq ⟨J, hJ⟩ (frequently_atTop.mpr fun N ↦
    ⟨m N, hm_mono.id_le N, chooseGtInSet_mem hI N, by simp [J]⟩)

/-! ### Counterexample 2 showing `(ii) ↛ (i)`: the twin sine example on `[0, π]` -/

/-- Closed subset of $[0, \pi]$ consisting of points $x$ with
$\sum_{n = 0}^\infty \frac{\lvert \sin(2^{n + 1} x) \rvert}{n + 1} \le 1$. -/
def twinSineSubspace : Set (Icc (0 : ℝ) Real.pi) :=
  {x : Icc (0 : ℝ) Real.pi |
    Summable (fun n : ℕ ↦ |Real.sin (2 ^ (n + 1) * x.1)| / (n + 1 : ℝ)) ∧
      (∑' n : ℕ, |Real.sin (2 ^ (n + 1) * x.1)| / (n + 1 : ℝ)) ≤ 1}

/-- `twinSineSubspace` is closed in $[0, \pi]$. -/
theorem isClosed_twinSineSubspace : IsClosed twinSineSubspace :=
  isClosed_summable_tsum_le_one
    (fun _ ↦ (Continuous.abs (Real.continuous_sin.comp
      (continuous_const.mul continuous_subtype_val))).div_const _)
    (fun _ _ ↦ by positivity)

/-- Compact Polish subspace of $[0, \pi]$ for the twin sine counterexample. -/
abbrev TwinSineSpace : Type := twinSineSubspace

/-- `TwinSineSpace` is a Polish space as a closed subspace of $[0, \pi]$. -/
instance instPolishSpaceTwinSineSpace : PolishSpace TwinSineSpace :=
  isClosed_twinSineSubspace.polishSpace

/-- `TwinSineSpace` is compact as a closed subspace of $[0, \pi]$. -/
instance instCompactSpaceTwinSineSpace : CompactSpace TwinSineSpace :=
  isCompact_iff_compactSpace.mp isClosed_twinSineSubspace.isCompact

/-- Borel sets $A_n = \{x \in X : \lvert \sin(2^{n + 1} x) \rvert \ge 1 / 2\}$ in
`TwinSineSpace`. -/
def twinSineSet (n : ℕ) : Set TwinSineSpace :=
  {x | (1 / 2 : ℝ) ≤ |Real.sin (2 ^ (n + 1) * x.1.1)|}

@[simp]
theorem mem_twinSineSet_iff {n : ℕ} {x : TwinSineSpace} :
    x ∈ twinSineSet n ↔ (1 / 2 : ℝ) ≤ |Real.sin (2 ^ (n + 1) * x.1.1)| := Iff.rfl

/-- Each `twinSineSet n` is Borel measurable. -/
theorem measurableSet_twinSineSet (n : ℕ) : MeasurableSet (twinSineSet n) :=
  (isClosed_le continuous_const (Continuous.abs (Real.continuous_sin.comp
    (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val))))).measurableSet

/-- `twinSineSet` satisfies condition (ii) via Tonelli's theorem and harmonic divergence. -/
theorem seqInfMeasureZero_twinSineSet : SeqInfMeasureZero twinSineSet :=
  seqInfMeasureZero_of_harmonic_bound measurableSet_twinSineSet
    (f := fun n x ↦ |Real.sin (2 ^ (n + 1) * x.1.1)| / (n + 1 : ℝ))
    (fun _ ↦ ((Continuous.abs (Real.continuous_sin.comp
      (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)))).div_const
        _).measurable)
    (fun _ _ ↦ by positivity) (fun x ↦ x.2) (by norm_num : (0 : ℝ) < 1 / 2)
    (fun _ _ hx ↦ div_le_div_of_nonneg_right hx (by positivity))

private lemma sum_range_two_pow_le : ∀ d : ℕ, ∑ n ∈ Finset.range d, (2 : ℝ) ^ n ≤ (2 : ℝ) ^ d
  | 0 => by simp
  | d + 1 => by
    rw [Finset.sum_range_succ, pow_succ]
    linarith [sum_range_two_pow_le d, (pow_pos (by norm_num : (0 : ℝ) < 2) d).le]

private lemma twinSine_col_sum_le {M i : ℕ} (hM : 20 * 2 ^ i ≤ M) :
    ∑ n ∈ Finset.range (M + 1),
      (if n = M then (1 : ℝ) else (2 : ℝ) ^ (n + 1) * (Real.pi / (2 : ℝ) ^ (M + 2))) /
        (n + 1 : ℝ) ≤ (1 / 2 : ℝ) ^ (i + 1) := by
  let L : ℕ := 10 * 2 ^ i
  have h2L : 2 * L ≤ M := by omega
  rw [Finset.sum_range_succ]
  have htop : (if M = M then (1 : ℝ) else (2 : ℝ) ^ (M + 1) * (Real.pi / (2 : ℝ) ^ (M + 2))) /
      (M + 1 : ℝ) ≤ 1 / (2 * (L : ℝ)) := by
    simp only [↓reduceIte]
    exact one_div_le_one_div_of_le (by positivity) (mod_cast (by omega : 2 * L ≤ M + 1))
  have hpt : ∀ n ∈ Finset.range M,
      (if n = M then (1 : ℝ) else (2 : ℝ) ^ (n + 1) * (Real.pi / (2 : ℝ) ^ (M + 2))) /
        (n + 1 : ℝ) ≤ (Real.pi / (2 : ℝ) ^ (M + 1)) *
          ((if n < M - L then (2 : ℝ) ^ n else 0) + (2 : ℝ) ^ n / (L : ℝ)) := fun n hn ↦ by
    simp only [(Finset.mem_range.mp hn).ne, ↓reduceIte]
    rw [show (2 : ℝ) ^ (n + 1) * (Real.pi / (2 : ℝ) ^ (M + 2)) / (n + 1 : ℝ) =
      (Real.pi / (2 : ℝ) ^ (M + 1)) * ((2 : ℝ) ^ n / (n + 1 : ℝ)) by rw [pow_succ, pow_succ]; ring]
    gcongr
    if hlt : n < M - L then
      simp only [hlt, ↓reduceIte]
      exact (div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans
        (le_add_of_nonneg_right (by positivity))
    else
      simp only [hlt, ↓reduceIte, zero_add]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mod_cast (by omega : L ≤ n + 1))
  have hs1 : ∑ n ∈ Finset.range M, (if n < M - L then (2 : ℝ) ^ n else 0) ≤
      (2 : ℝ) ^ (M - L) := by
    have hsub : {n ∈ Finset.range M | n < M - L} ⊆ Finset.range (M - L) := fun n hn ↦
      Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
    rw [← Finset.sum_filter]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (sum_range_two_pow_le (M - L))
  have hs2 : ∑ n ∈ Finset.range M, (2 : ℝ) ^ n / (L : ℝ) ≤ (2 : ℝ) ^ M / (L : ℝ) := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]; gcongr; exact sum_range_two_pow_le M
  have hb1 : Real.pi / (2 : ℝ) ^ (L + 1) ≤ 2 / (L : ℝ) := by
    rw [pow_succ', show (2 : ℝ) / (L : ℝ) = 4 / (2 * (L : ℝ)) by ring]
    exact div_le_div₀ (by norm_num) Real.pi_le_four (by positivity)
      (mul_le_mul_of_nonneg_left (mod_cast L.lt_two_pow_self.le) (by norm_num))
  have hb2 : Real.pi / (2 * (L : ℝ)) ≤ 2 / (L : ℝ) := by
    rw [show (2 : ℝ) / (L : ℝ) = 4 / (2 * (L : ℝ)) by ring]
    exact div_le_div_of_nonneg_right Real.pi_le_four (by positivity)
  have hlt_le : ∑ n ∈ Finset.range M,
      (if n = M then (1 : ℝ) else (2 : ℝ) ^ (n + 1) * (Real.pi / (2 : ℝ) ^ (M + 2))) /
        (n + 1 : ℝ) ≤ 4 / (L : ℝ) := by
    calc ∑ n ∈ Finset.range M,
          (if n = M then (1 : ℝ) else (2 : ℝ) ^ (n + 1) * (Real.pi / (2 : ℝ) ^ (M + 2))) /
            (n + 1 : ℝ)
        ≤ (Real.pi / (2 : ℝ) ^ (M + 1)) * ((2 : ℝ) ^ (M - L) + (2 : ℝ) ^ M / (L : ℝ)) := by
          refine (Finset.sum_le_sum hpt).trans ?_
          rw [← Finset.mul_sum, Finset.sum_add_distrib]; gcongr
      _ = Real.pi / (2 : ℝ) ^ (L + 1) + Real.pi / (2 * (L : ℝ)) := by
          rw [mul_add, show (2 : ℝ) ^ (M + 1) = (2 : ℝ) ^ (M - L) * (2 : ℝ) ^ (L + 1) by
            rw [← pow_add]; congr 1; omega]
          have hpowM : (2 : ℝ) ^ (M - L) * (2 : ℝ) ^ (L + 1) = (2 : ℝ) ^ M * 2 := by
            rw [← pow_add, ← pow_succ]; congr 1; omega
          congr 1
          · rw [div_mul_eq_div_div_swap, div_mul_cancel₀ _ (by positivity)]
          · rw [hpowM]; field_simp
      _ ≤ 4 / (L : ℝ) := (add_le_add hb1 hb2).trans_eq (by ring)
  have h5L : 4 / (L : ℝ) + 1 / (2 * (L : ℝ)) ≤ (1 / 2 : ℝ) ^ (i + 1) := by
    rw [show (L : ℝ) = 10 * (2 : ℝ) ^ i by simp [L], one_div_pow, pow_succ]; field_simp; norm_num
  linarith

private lemma twinSine_abs_sin_tail {m : ℕ → ℕ}
    (hterm_sum : Summable fun i : ℕ ↦ Real.pi / (2 : ℝ) ^ (m i + 2)) {n K : ℕ}
    (hK : ∀ i < K, m i < n) :
    |Real.sin (2 ^ (n + 1) * ∑' i : ℕ, Real.pi / (2 : ℝ) ^ (m i + 2))| =
      |Real.sin (∑' j : ℕ, (2 : ℝ) ^ (n + 1) * (Real.pi / (2 : ℝ) ^ (m (j + K) + 2)))| := by
  let term : ℕ → ℝ := fun i ↦ Real.pi / (2 : ℝ) ^ (m i + 2)
  have hf_sum : Summable fun i : ℕ ↦ (2 : ℝ) ^ (n + 1) * term i := hterm_sum.mul_left _
  have hsplit : (2 : ℝ) ^ (n + 1) * (∑' i : ℕ, term i) =
      (∑ i ∈ Finset.range K, (2 : ℝ) ^ (n + 1) * term i) +
        ∑' j : ℕ, (2 : ℝ) ^ (n + 1) * term (j + K) := by
    rw [← tsum_mul_left, ← hf_sum.sum_add_tsum_nat_add K]
  let Z : ℤ := ∑ i ∈ Finset.range K, (2 : ℤ) ^ (n - (m i + 1))
  have hint : (∑ i ∈ Finset.range K, (2 : ℝ) ^ (n + 1) * term i) = (Z : ℝ) * Real.pi := by
    simp only [Z, Int.cast_sum, Int.cast_pow, Int.cast_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hmi : m i + 1 ≤ n := hK i (Finset.mem_range.mp hi)
    simp only [term]
    rw [show (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (n - (m i + 1)) * (2 : ℝ) ^ (m i + 2) by
      rw [← pow_add]; congr 1; omega]
    field_simp
  rw [hsplit, hint, add_comm, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one,
    one_zpow, one_mul]

/-- `twinSineSet` does not satisfy condition (i): for every infinite $I \subseteq \mathbb{N}$, a
rapidly lacunary series $x = \frac{\pi}{2} \sum_{i = 0}^\infty 2^{-(m_i + 1)}$ belongs to
`TwinSineSpace` and visits $A_{m_k}$ for every $k$. -/
theorem not_seqLimsupEmptySubseq_twinSineSet : ¬ SeqLimsupEmptySubseq twinSineSet := by
  rintro ⟨I, hI, hfreq⟩
  let m : ℕ → ℕ := chooseGtInSet I hI
  have hm_mono : StrictMono m := chooseGtInSet_strictMono hI
  let term : ℕ → ℝ := fun i ↦ Real.pi / (2 : ℝ) ^ (m i + 2)
  have hterm_nn : ∀ i, 0 ≤ term i := fun _ ↦ by positivity
  have hterm_le : ∀ i, term i ≤ (Real.pi / 4) * (1 / 2 : ℝ) ^ i := fun i ↦ by
    have hpow : (2 : ℝ) ^ i * 4 ≤ (2 : ℝ) ^ (m i + 2) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (hm_mono.id_le i) 2)
    rw [show (Real.pi / 4) * (1 / 2 : ℝ) ^ i = Real.pi / ((2 : ℝ) ^ i * 4) by
      rw [one_div_pow]; ring]
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hpow
  have hterm_sum : Summable term :=
    Summable.of_nonneg_of_le hterm_nn hterm_le (summable_geometric_two.mul_left _)
  let x : ℝ := ∑' i : ℕ, term i
  have hx_nonneg : 0 ≤ x := tsum_nonneg hterm_nn
  have hx_le_pi : x ≤ Real.pi := by
    have h1 := hterm_sum.tsum_le_tsum hterm_le (summable_geometric_two.mul_left _)
    rw [tsum_mul_left, tsum_geometric_two] at h1; linarith [Real.pi_pos]
  let c : ℕ → ℕ → ℝ := fun n i ↦
    if n = m i then 1 else if n < m i then (2 : ℝ) ^ (n + 1) * term i else 0
  have hc_nn : ∀ n i, 0 ≤ c n i := fun n i ↦ by dsimp [c]; split_ifs <;> positivity
  have hc_sum : ∀ n, Summable (c n) := fun n ↦ by
    refine (hterm_sum.mul_left ((2 : ℝ) ^ (n + 1))).of_norm_bounded_eventually_nat ?_
    filter_upwards [Filter.eventually_gt_atTop n] with i hi
    have hlt : n < m i := lt_of_lt_of_le hi (hm_mono.id_le i)
    simp only [c, hlt.ne, hlt, ↓reduceIte]; exact (Real.norm_of_nonneg (by positivity)).le
  have hsin_le_c : ∀ n, |Real.sin (2 ^ (n + 1) * x)| ≤ ∑' i : ℕ, c n i := fun n ↦ by
    classical
    have hex : ∃ i, n ≤ m i := ⟨n, hm_mono.id_le n⟩
    let K : ℕ := Nat.find hex
    have hK_min : ∀ i < K, m i < n := fun i hi ↦ not_le.mp (Nat.find_min hex hi)
    if hEq : n = m K then
      exact (Real.abs_sin_le_one _).trans
        ((by simp [c, hEq] : (1 : ℝ) = c n K).trans_le ((hc_sum n).le_tsum K fun _ _ ↦ hc_nn n _))
    else
      have hlt : n < m K := lt_of_le_of_ne (Nat.find_spec hex) hEq
      rw [twinSine_abs_sin_tail hterm_sum hK_min]
      have hzero : ∑ i ∈ Finset.range K, c n i = 0 := Finset.sum_eq_zero fun i hi ↦ by
        have hmi := hK_min i (Finset.mem_range.mp hi); simp [c, hmi.ne', not_lt.mpr hmi.le]
      calc |Real.sin (∑' j : ℕ, (2 : ℝ) ^ (n + 1) * term (j + K))|
          ≤ ∑' j : ℕ, (2 : ℝ) ^ (n + 1) * term (j + K) :=
            Real.abs_sin_le_abs.trans_eq (abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity))
        _ = ∑' j : ℕ, c n (j + K) := tsum_congr fun j ↦ by
            have hlt_j := lt_of_lt_of_le hlt (hm_mono.monotone (Nat.le_add_left K j))
            simp [c, hlt_j.ne, hlt_j]
        _ = ∑' i : ℕ, c n i := by
            rw [← zero_add (∑' j, _), ← hzero, (hc_sum n).sum_add_tsum_nat_add]
  have hx_mem : (⟨x, hx_nonneg, hx_le_pi⟩ : Icc (0 : ℝ) Real.pi) ∈ twinSineSubspace := by
    rw [twinSineSubspace, Set.mem_ofPred_eq,
      summable_and_tsum_le_one_iff_forall_finset fun _ ↦ by positivity]
    intro F
    have hcol_sum : Summable fun i : ℕ ↦ ∑ n ∈ F, c n i / (n + 1 : ℝ) :=
      summable_sum fun n _ ↦ (hc_sum n).div_const _
    calc ∑ n ∈ F, |Real.sin (2 ^ (n + 1) * x)| / (n + 1 : ℝ)
        ≤ ∑ n ∈ F, (∑' i : ℕ, c n i / (n + 1 : ℝ)) := Finset.sum_le_sum fun n _ ↦ by
          rw [tsum_div_const]; exact div_le_div_of_nonneg_right (hsin_le_c n) (by positivity)
      _ = ∑' i : ℕ, ∑ n ∈ F, c n i / (n + 1 : ℝ) :=
          (Summable.tsum_finsetSum fun n _ ↦ (hc_sum n).div_const _).symm
      _ ≤ ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) := hcol_sum.tsum_le_tsum (fun i ↦ by
          have hsub : {n ∈ F | c n i / (n + 1 : ℝ) ≠ 0} ⊆ Finset.range (m i + 1) := fun n hn ↦ by
            simp only [Finset.mem_filter] at hn; rw [Finset.mem_range]
            by_contra hge; have hgt : m i < n := not_lt.mp hge
            exact hn.2 (by simp [c, hgt.ne', not_lt.mpr hgt.le])
          rw [← Finset.sum_filter_ne_zero]
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦
            div_nonneg (hc_nn n i) (by positivity)).trans
            ((Finset.sum_le_sum fun n hn ↦ ?_).trans (twinSine_col_sum_le (chooseGtInSet_lb hI i)))
          have hle_mi : n ≤ m i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
          if hEq : n = m i then simp [c, hEq]
          else simp [c, hEq, lt_of_le_of_ne hle_mi hEq, term]) summable_half_pow_succ
      _ = 1 := tsum_half_pow_succ
  refine hfreq ⟨⟨x, hx_nonneg, hx_le_pi⟩, hx_mem⟩ (frequently_atTop.mpr fun N ↦ ?_)
  refine ⟨m N, hm_mono.id_le N, chooseGtInSet_mem hI N, ?_⟩
  rw [mem_twinSineSet_iff, twinSine_abs_sin_tail hterm_sum (fun _ hi ↦ hm_mono hi)]
  have htail_sum : Summable fun j : ℕ ↦ (2 : ℝ) ^ (m N + 1) * term (j + N) :=
    (hterm_sum.mul_left _).comp_injective (add_left_injective N)
  rw [htail_sum.tsum_eq_zero_add, zero_add,
    show (2 : ℝ) ^ (m N + 1) * term N = Real.pi / 2 by simp only [term, pow_succ]; field_simp]
  set R : ℝ := ∑' j : ℕ, (2 : ℝ) ^ (m N + 1) * term (j + 1 + N)
  have hm_step : ∀ k, m k + 4 ≤ m (k + 1) := chooseGtInSet_step hI
  have hgap : ∀ j, m N + 4 + j ≤ m (j + 1 + N) := fun j ↦ by
    induction j with
    | zero => rw [Nat.zero_add, Nat.add_zero, Nat.add_comm 1 N]; exact hm_step N
    | succ j ih =>
      have hstep := hm_step (j + 1 + N); rw [show j + 1 + 1 + N = j + 1 + N + 1 by omega]; omega
  have hR_le : R ≤ Real.pi / 3 := by
    have hterm_R : ∀ j, (2 : ℝ) ^ (m N + 1) * term (j + 1 + N) ≤
        (Real.pi / 32) * (1 / 2 : ℝ) ^ j := fun j ↦ by
      have hpow_le : (2 : ℝ) ^ (m N + 1) * (32 * (2 : ℝ) ^ j) ≤
          (2 : ℝ) ^ (m (j + 1 + N) + 2) := by
        rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, ← pow_add, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by have := hgap j; omega)
      simp only [term, one_div_pow]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      calc (2 : ℝ) ^ (m N + 1) * Real.pi
          = (Real.pi / (32 * (2 : ℝ) ^ j)) * ((2 : ℝ) ^ (m N + 1) * (32 * (2 : ℝ) ^ j)) := by
            field_simp
        _ ≤ (Real.pi / (32 * (2 : ℝ) ^ j)) * (2 : ℝ) ^ (m (j + 1 + N) + 2) := by gcongr
        _ = Real.pi / 32 * (1 / (2 : ℝ) ^ j) * (2 : ℝ) ^ (m (j + 1 + N) + 2) := by ring
    have h1 := (htail_sum.comp_injective Nat.succ_injective).tsum_le_tsum hterm_R
      (summable_geometric_two.mul_left _)
    have hrhs_R : (∑' j : ℕ, (Real.pi / 32) * (1 / 2 : ℝ) ^ j) = Real.pi / 16 := by
      rw [tsum_mul_left, tsum_geometric_two]; ring
    linarith [Real.pi_pos, h1.trans_eq hrhs_R]
  rw [add_comm (Real.pi / 2) R, Real.sin_add_pi_div_two]
  exact ((Real.cos_pi_div_three ▸ Real.cos_le_cos_of_nonneg_of_le_pi
    (tsum_nonneg fun _ ↦ by positivity) (by linarith [Real.pi_pos]) hR_le) :
      (1 / 2 : ℝ) ≤ Real.cos R).trans (le_abs_self _)

end Papers.arxiv_2312_13920
