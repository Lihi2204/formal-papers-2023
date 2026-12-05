module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihao Sheng, Yongsheng Song, "Continuous
   Ergodic Capacities", arXiv:2303.02541v1, https://arxiv.org/abs/2303.02541v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Module
public import Papers.arxiv_2303_02541.Capacity

import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Structure of Continuous Ergodic Capacities (`arXiv:2303.02541`, Section 3)

This module formalizes the core structural characterization of continuous ergodic upper
probabilities from Section 3 of Yihao Sheng and Yongsheng Song, *Continuous Ergodic Capacities*
(`arXiv:2303.02541`):

* `Papers.«arxiv-2303.02541».invariant_prob_eq_of_trim_eq` and
  `Papers.«arxiv-2303.02541».invariant_prob_eq_iff_trim_eq`: two `T`-invariant probability
  measures agree globally iff they agree on the `T`-invariant `σ`-algebra
  `MeasurableSpace.invariants T` (`main.tex`, line 154).
* `Papers.«arxiv-2303.02541».exists_invariant_eq_one_of_upperProb_pos` (Lemma 3.1 `\label{0-1}`):
  for a `T`-ergodic continuous upper probability, any invariant set `A` with `V(A) > 0` admits
  an invariant probability measure `P' ∈ Θ₀` with `P'(A) = 1`.
* `Papers.«arxiv-2303.02541».ergodic_absCont_mem_invariantSubset` (Lemma 3.2 `\label{ABC}`):
  for a `T`-ergodic continuous upper probability, any `T`-ergodic probability `P*` dominated by
  some `P ∈ Θ₀` (`P* ≪ P`) lies in `Θ₀` (hence in `Θ_*`).
* `Papers.«arxiv-2303.02541».finite_ergodicSubset` and
  `Papers.«arxiv-2303.02541».invariantSubset_eq_convexHull_ergodicSubset` (Theorem 3.3
  `\label{main result}`): `Θ_*` is finite and `Θ₀ = convexHull ℝ≥0 Θ_*`.
* `Papers.«arxiv-2303.02541».exists_invariant_partition_of_ergodicSubset`: finite `T`-invariant
  partition supporting the ergodic components of `Θ_*`.

## Main declarations

* `Papers.«arxiv-2303.02541».invariant_prob_eq_of_trim_eq`
* `Papers.«arxiv-2303.02541».invariant_prob_eq_iff_trim_eq`
* `Papers.«arxiv-2303.02541».exists_invariant_eq_one_of_upperProb_pos`
* `Papers.«arxiv-2303.02541».ergodic_absCont_mem_invariantSubset`
* `Papers.«arxiv-2303.02541».finite_ergodicSubset`
* `Papers.«arxiv-2303.02541».invariantSubset_eq_convexHull_ergodicSubset`
* `Papers.«arxiv-2303.02541».exists_invariant_partition_of_ergodicSubset`

## Source correspondence

* `main.tex` (Section 3):
  - Proof claim in `\label{ABC}` (`main.tex`, line 154): `invariant_prob_eq_of_trim_eq`,
    `invariant_prob_eq_iff_trim_eq`.
  - `\label{0-1}` (Lemma 3.1): `exists_invariant_eq_one_of_upperProb_pos`.
  - `\label{ABC}` (Lemma 3.2): `ergodic_absCont_mem_invariantSubset`.
  - `\label{main result}` (Theorem 3.3): `finite_ergodicSubset`,
    `invariantSubset_eq_convexHull_ergodicSubset`, `exists_invariant_partition_of_ergodicSubset`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2303_02541

section StructureTheory

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private lemma invariants_empty {T : Ω → Ω} :
    MeasurableSet[MeasurableSpace.invariants T] (∅ : Set Ω) :=
  (MeasurableSpace.measurableSet_invariants (f := T)).mpr ⟨MeasurableSet.empty, by simp⟩

private lemma invariants_univ {T : Ω → Ω} :
    MeasurableSet[MeasurableSpace.invariants T] (univ : Set Ω) :=
  (MeasurableSpace.measurableSet_invariants (f := T)).mpr ⟨MeasurableSet.univ, by simp⟩

private lemma invariants_compl {T : Ω → Ω} {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.invariants T] A) :
    MeasurableSet[MeasurableSpace.invariants T] Aᶜ := by
  obtain ⟨hm, hi⟩ := (MeasurableSpace.measurableSet_invariants (f := T)).mp hA
  exact (MeasurableSpace.measurableSet_invariants (f := T)).mpr
    ⟨hm.compl, by rw [preimage_compl, hi]⟩

private lemma invariants_inter {T : Ω → Ω} {A B : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.invariants T] A)
    (hB : MeasurableSet[MeasurableSpace.invariants T] B) :
    MeasurableSet[MeasurableSpace.invariants T] (A ∩ B) := by
  obtain ⟨hmA, hiA⟩ := (MeasurableSpace.measurableSet_invariants (f := T)).mp hA
  obtain ⟨hmB, hiB⟩ := (MeasurableSpace.measurableSet_invariants (f := T)).mp hB
  exact (MeasurableSpace.measurableSet_invariants (f := T)).mpr
    ⟨hmA.inter hmB, by rw [preimage_inter, hiA, hiB]⟩

private lemma invariants_union {T : Ω → Ω} {A B : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.invariants T] A)
    (hB : MeasurableSet[MeasurableSpace.invariants T] B) :
    MeasurableSet[MeasurableSpace.invariants T] (A ∪ B) := by
  obtain ⟨hmA, hiA⟩ := (MeasurableSpace.measurableSet_invariants (f := T)).mp hA
  obtain ⟨hmB, hiB⟩ := (MeasurableSpace.measurableSet_invariants (f := T)).mp hB
  exact (MeasurableSpace.measurableSet_invariants (f := T)).mpr
    ⟨hmA.union hmB, by rw [preimage_union, hiA, hiB]⟩

private lemma invariants_diff {T : Ω → Ω} {A B : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.invariants T] A)
    (hB : MeasurableSet[MeasurableSpace.invariants T] B) :
    MeasurableSet[MeasurableSpace.invariants T] (A \ B) := by
  obtain ⟨hmA, hiA⟩ := (MeasurableSpace.measurableSet_invariants (f := T)).mp hA
  obtain ⟨hmB, hiB⟩ := (MeasurableSpace.measurableSet_invariants (f := T)).mp hB
  exact (MeasurableSpace.measurableSet_invariants (f := T)).mpr
    ⟨hmA.diff hmB, by rw [preimage_sdiff, hiA, hiB]⟩

private lemma invariants_iInter {T : Ω → Ω} {ι : Type*} [Countable ι] {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet[MeasurableSpace.invariants T] (A i)) :
    MeasurableSet[MeasurableSpace.invariants T] (⋂ i, A i) :=
  (MeasurableSpace.measurableSet_invariants (f := T)).mpr
    ⟨MeasurableSet.iInter fun i ↦
        ((MeasurableSpace.measurableSet_invariants (f := T)).mp (hA i)).1, by
      simp_rw [preimage_iInter,
        fun i ↦ ((MeasurableSpace.measurableSet_invariants (f := T)).mp (hA i)).2]⟩

private lemma invariants_iUnion {T : Ω → Ω} {ι : Type*} [Countable ι] {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet[MeasurableSpace.invariants T] (A i)) :
    MeasurableSet[MeasurableSpace.invariants T] (⋃ i, A i) :=
  (MeasurableSpace.measurableSet_invariants (f := T)).mpr
    ⟨MeasurableSet.iUnion fun i ↦
        ((MeasurableSpace.measurableSet_invariants (f := T)).mp (hA i)).1, by
      simp_rw [preimage_iUnion,
        fun i ↦ ((MeasurableSpace.measurableSet_invariants (f := T)).mp (hA i)).2]⟩

private lemma measurePreserving_cond_invariant {T : Ω → Ω} {P : Measure Ω}
    (hPT : MeasurePreserving T P P) {B : Set Ω}
    (hB : MeasurableSet[MeasurableSpace.invariants T] B) :
    MeasurePreserving T ((P B)⁻¹ • P.restrict B) ((P B)⁻¹ • P.restrict B) := by
  have hBmeas : MeasurableSet B := MeasurableSpace.invariants_le T B hB
  have hBinv : T ⁻¹' B = B := ((MeasurableSpace.measurableSet_invariants (f := T)).mp hB).2
  refine ⟨hPT.measurable, Measure.ext fun A hA ↦ ?_⟩
  rw [Measure.map_apply hPT.measurable hA, smul_apply, smul_apply,
    Measure.restrict_apply (hA.preimage hPT.measurable), Measure.restrict_apply hA]
  have hinter : (T ⁻¹' A) ∩ B = T ⁻¹' (A ∩ B) := by
    ext ω
    simp [hBinv]
  rw [hinter, hPT.measure_preimage (hA.inter hBmeas).nullMeasurableSet]

omit mΩ in
private lemma tendsto_birkhoffAverage_sub_of_bounded {T : Ω → Ω} {f : Ω → ℝ} {C : ℝ}
    (hf_le : ∀ ω, |f ω| ≤ C) (ω : Ω) :
    Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T f n (T ω) - birkhoffAverage ℝ T f n ω)
      atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := (abs_nonneg (f ω)).trans (hf_le ω)
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (2 * C)) atTop (𝓝 0) := by
    simpa [zero_mul] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul
        (tendsto_const_nhds (x := 2 * C))
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hN' : N ≤ n := (le_max_left N 1).trans hn
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hdiff : birkhoffAverage ℝ T f n (T ω) - birkhoffAverage ℝ T f n ω =
      (n : ℝ)⁻¹ * (f (T^[n] ω) - f ω) := by
    rw [birkhoffAverage_apply_sub_birkhoffAverage, smul_eq_mul]
  have habs_diff : |birkhoffAverage ℝ T f n (T ω) - birkhoffAverage ℝ T f n ω| ≤
      (n : ℝ)⁻¹ * (2 * C) := by
    rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    gcongr
    calc |f (T^[n] ω) - f ω| ≤ |f (T^[n] ω)| + |f ω| := abs_sub _ _
      _ ≤ C + C := add_le_add (hf_le _) (hf_le _)
      _ = 2 * C := by ring
  have hNn := hN n hN'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hn_pos.le) (by linarith))]
    at hNn
  rw [Real.dist_eq, sub_zero]
  exact habs_diff.trans_lt hNn

/-- Two `T`-invariant probability measures coincide globally if they coincide on the
`T`-invariant `σ`-algebra `MeasurableSpace.invariants T`. -/
theorem invariant_prob_eq_of_trim_eq {T : Ω → Ω} {P₁ P₂ : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hP₁ : MeasurePreserving T P₁ P₁) (hP₂ : MeasurePreserving T P₂ P₂)
    (heq : ∀ A : Set Ω, MeasurableSet[MeasurableSpace.invariants T] A → P₁ A = P₂ A) :
    P₁ = P₂ := by
  refine Measure.ext fun E hE ↦ ?_
  let f : Ω → ℝ := E.indicator 1
  have hf_meas : Measurable f := measurable_const.indicator hE
  have hf_le1 : ∀ ω, |f ω| ≤ 1 := fun ω ↦ by
    by_cases hω : ω ∈ E <;> simp [f, hω]
  have hf_bdd : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1 := fun ω ↦ by
    by_cases hω : ω ∈ E <;> simp [f, hω]
  let ξ : Ω → ℝ := fun ω ↦
    (limsup (fun n : ℕ ↦ ((birkhoffAverage ℝ T f n ω : ℝ) : EReal)) atTop).toReal
  have hba_meas : ∀ n : ℕ, Measurable (birkhoffAverage ℝ T f n) := fun n ↦ by
    have hsum : ∀ k : ℕ, Measurable (birkhoffSum T f k) := fun k ↦ by
      induction k with
      | zero => rw [birkhoffSum_zero]; exact measurable_zero
      | succ k ih => rw [birkhoffSum_succ]; exact ih.add (hf_meas.comp (hP₁.measurable.iterate k))
    change Measurable (fun ω ↦ (n : ℝ)⁻¹ • birkhoffSum T f n ω)
    exact (hsum n).const_smul ((n : ℝ)⁻¹)
  have hξ_meas : Measurable ξ :=
    measurable_ereal_toReal.comp
      (Measurable.limsup fun n ↦ measurable_coe_real_ereal.comp (hba_meas n))
  have hba_shift : ∀ ω : Ω,
      Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T f n (T ω) - birkhoffAverage ℝ T f n ω)
        atTop (𝓝 0) :=
    fun ω ↦ tendsto_birkhoffAverage_sub_of_bounded hf_le1 ω
  have hba_bounds : ∀ n ω, (0 : EReal) ≤ ((birkhoffAverage ℝ T f n ω : ℝ) : EReal) ∧
      ((birkhoffAverage ℝ T f n ω : ℝ) : EReal) ≤ (1 : EReal) := fun n ω ↦ by
    by_cases hn : n = 0
    · subst hn
      rw [birkhoffAverage_zero_apply]
      exact ⟨le_rfl, EReal.coe_le_coe_iff.mpr zero_le_one⟩
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have h0 : 0 ≤ birkhoffAverage ℝ T f n ω := by
        dsimp only [birkhoffAverage, birkhoffSum]
        rw [smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun k _ ↦ (hf_bdd _).1)
      have h1 : birkhoffAverage ℝ T f n ω ≤ 1 := by
        dsimp only [birkhoffAverage, birkhoffSum]
        rw [smul_eq_mul]
        calc (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (T^[k] ω)
            ≤ (n : ℝ)⁻¹ * ∑ _k ∈ Finset.range n, (1 : ℝ) := by
              gcongr with k _; exact (hf_bdd _).2
          _ = 1 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
                inv_mul_cancel₀ hn_pos.ne']
      exact ⟨EReal.coe_nonneg.mpr h0, EReal.coe_le_coe_iff.mpr h1⟩
  have hξ_inv : ξ ∘ T = ξ := by
    ext ω
    change (limsup (fun n : ℕ ↦ ((birkhoffAverage ℝ T f n (T ω) : ℝ) : EReal)) atTop).toReal =
      (limsup (fun n : ℕ ↦ ((birkhoffAverage ℝ T f n ω : ℝ) : EReal)) atTop).toReal
    congr 1
    let L1 := limsup (fun n : ℕ ↦ ((birkhoffAverage ℝ T f n (T ω) : ℝ) : EReal)) atTop
    let L2 := limsup (fun n : ℕ ↦ ((birkhoffAverage ℝ T f n ω : ℝ) : EReal)) atTop
    have h1_le : L1 ≤ 1 := limsup_le_of_le (by isBoundedDefault)
      (Eventually.of_forall fun n ↦ (hba_bounds n (T ω)).2)
    have h1_ge : 0 ≤ L1 := le_limsup_of_frequently_le
      (Frequently.of_forall fun n ↦ (hba_bounds n (T ω)).1) (by isBoundedDefault)
    have h2_le : L2 ≤ 1 := limsup_le_of_le (by isBoundedDefault)
      (Eventually.of_forall fun n ↦ (hba_bounds n ω).2)
    have h2_ge : 0 ≤ L2 := le_limsup_of_frequently_le
      (Frequently.of_forall fun n ↦ (hba_bounds n ω).1) (by isBoundedDefault)
    have hL1_ne : L1 ≠ ⊤ ∧ L1 ≠ ⊥ :=
      ⟨ne_top_of_le_ne_top (EReal.coe_ne_top 1) h1_le,
        ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) h1_ge⟩
    have hL2_ne : L2 ≠ ⊤ ∧ L2 ≠ ⊥ :=
      ⟨ne_top_of_le_ne_top (EReal.coe_ne_top 1) h2_le,
        ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) h2_ge⟩
    have hdiff_le : ∀ ε : ℝ, 0 < ε → L1.toReal ≤ L2.toReal + ε ∧ L2.toReal ≤ L1.toReal + ε := by
      intro ε hε
      have h12 : L1 ≤ ((L2.toReal + ε : ℝ) : EReal) := by
        have hlt2 : L2 < ((L2.toReal + ε / 2 : ℝ) : EReal) := by
          conv_lhs => rw [← EReal.coe_toReal hL2_ne.1 hL2_ne.2]
          exact EReal.coe_lt_coe_iff.mpr (by linarith)
        have hev2 := eventually_lt_of_limsup_lt hlt2 (by isBoundedDefault)
        refine limsup_le_of_le (by isBoundedDefault) ?_
        filter_upwards [(hba_shift ω).eventually (Metric.ball_mem_nhds 0 (half_pos hε)), hev2]
          with n hdn hn2
        have hdn' : |birkhoffAverage ℝ T f n (T ω) - birkhoffAverage ℝ T f n ω| < ε / 2 := by
          simpa [Real.dist_eq] using hdn
        have hn2' : birkhoffAverage ℝ T f n ω < L2.toReal + ε / 2 := EReal.coe_lt_coe_iff.mp hn2
        exact EReal.coe_le_coe_iff.mpr (by linarith [(abs_lt.mp hdn').2])
      have h21 : L2 ≤ ((L1.toReal + ε : ℝ) : EReal) := by
        have hlt1 : L1 < ((L1.toReal + ε / 2 : ℝ) : EReal) := by
          conv_lhs => rw [← EReal.coe_toReal hL1_ne.1 hL1_ne.2]
          exact EReal.coe_lt_coe_iff.mpr (by linarith)
        have hev1 := eventually_lt_of_limsup_lt hlt1 (by isBoundedDefault)
        refine limsup_le_of_le (by isBoundedDefault) ?_
        filter_upwards [(hba_shift ω).eventually (Metric.ball_mem_nhds 0 (half_pos hε)), hev1]
          with n hdn hn1
        have hdn' : |birkhoffAverage ℝ T f n (T ω) - birkhoffAverage ℝ T f n ω| < ε / 2 := by
          simpa [Real.dist_eq] using hdn
        have hn1' : birkhoffAverage ℝ T f n (T ω) < L1.toReal + ε / 2 := EReal.coe_lt_coe_iff.mp hn1
        exact EReal.coe_le_coe_iff.mpr (by linarith [(abs_lt.mp hdn').1])
      rw [← EReal.coe_toReal hL1_ne.1 hL1_ne.2, EReal.coe_le_coe_iff] at h12
      rw [← EReal.coe_toReal hL2_ne.1 hL2_ne.2, EReal.coe_le_coe_iff] at h21
      exact ⟨h12, h21⟩
    have htoReal : L1.toReal = L2.toReal := le_antisymm
      (le_of_forall_pos_le_add fun ε hε ↦ (hdiff_le ε hε).1)
      (le_of_forall_pos_le_add fun ε hε ↦ (hdiff_le ε hε).2)
    change L1 = L2
    rw [← EReal.coe_toReal hL1_ne.1 hL1_ne.2, ← EReal.coe_toReal hL2_ne.1 hL2_ne.2, htoReal]
  have hξ_inv_meas : Measurable[MeasurableSpace.invariants T] ξ :=
    MeasurableSpace.measurable_invariants_dom.mpr
      ⟨hξ_meas, fun s _ ↦ congrArg (fun g : Ω → ℝ ↦ g ⁻¹' s) hξ_inv⟩
  have hf_int₁ : Integrable f P₁ := (integrable_const (1 : ℝ)).indicator hE
  have hf_int₂ : Integrable f P₂ := (integrable_const (1 : ℝ)).indicator hE
  have hba_int_eq : ∀ {P : Measure Ω} [IsProbabilityMeasure P] (hPT : MeasurePreserving T P P),
      Integrable f P → ∫ ω, ξ ω ∂P = ∫ ω, f ω ∂P := fun {P} _ hPT hf_int ↦ by
    have hae_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ birkhoffAverage ℝ T f n ω) atTop
        (𝓝 (P[f | MeasurableSpace.invariants T] ω)) :=
      hPT.ae_tendsto_birkhoffAverage_condExp hf_int
    have hae_eq : ξ =ᵐ[P] P[f | MeasurableSpace.invariants T] := by
      filter_upwards [hae_lim] with ω hω
      have hE_lim : Tendsto (fun n ↦ ((birkhoffAverage ℝ T f n ω : ℝ) : EReal)) atTop
          (𝓝 ((P[f | MeasurableSpace.invariants T] ω : ℝ) : EReal)) :=
        EReal.tendsto_coe.mpr hω
      simp only [ξ, hE_lim.limsup_eq, EReal.toReal_coe]
    calc ∫ ω, ξ ω ∂P = ∫ ω, P[f | MeasurableSpace.invariants T] ω ∂P := integral_congr_ae hae_eq
      _ = ∫ ω, f ω ∂P := integral_condExp (MeasurableSpace.invariants_le T)
  have htrim_eq : P₁.trim (MeasurableSpace.invariants_le T) =
      P₂.trim (MeasurableSpace.invariants_le T) := by
    refine @Measure.ext _ (MeasurableSpace.invariants T) _ _ fun A hA ↦ ?_
    rw [trim_measurableSet_eq (MeasurableSpace.invariants_le T) hA,
      trim_measurableSet_eq (MeasurableSpace.invariants_le T) hA, heq A hA]
  have hreal_eq : P₁.real E = P₂.real E := by
    have h₁ := hba_int_eq hP₁ hf_int₁
    have h₂ := hba_int_eq hP₂ hf_int₂
    have hf₁ : ∫ ω, f ω ∂P₁ = P₁.real E := by simp [f, integral_indicator hE]
    have hf₂ : ∫ ω, f ω ∂P₂ = P₂.real E := by simp [f, integral_indicator hE]
    have htrim₁ := @integral_trim ℝ _ _ Ω (MeasurableSpace.invariants T) _ P₁
      (MeasurableSpace.invariants_le T) ξ hξ_inv_meas.stronglyMeasurable
    have htrim₂ := @integral_trim ℝ _ _ Ω (MeasurableSpace.invariants T) _ P₂
      (MeasurableSpace.invariants_le T) ξ hξ_inv_meas.stronglyMeasurable
    rw [← hf₁, ← h₁, htrim₁, htrim_eq, ← htrim₂, h₂, hf₂]
  rw [measureReal_def, measureReal_def] at hreal_eq
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P₁ _) (measure_ne_top P₂ _)).mp hreal_eq

/-- Two `T`-invariant probability measures coincide globally if and only if they coincide on the
`T`-invariant `σ`-algebra `MeasurableSpace.invariants T`. -/
theorem invariant_prob_eq_iff_trim_eq {T : Ω → Ω} {P₁ P₂ : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hP₁ : MeasurePreserving T P₁ P₁) (hP₂ : MeasurePreserving T P₂ P₂) :
    P₁ = P₂ ↔ ∀ A : Set Ω, MeasurableSet[MeasurableSpace.invariants T] A → P₁ A = P₂ A :=
  ⟨fun h _ _ ↦ h ▸ rfl, invariant_prob_eq_of_trim_eq hP₁ hP₂⟩

/-- For a continuous $T$-invariant and $T$-ergodic upper probability `upperProb Pset`, every
`T`-invariant measurable event `A` with `0 < upperProb Pset A` admits a `T`-invariant probability
measure `P' ∈ invariantSubset T (credalCore Pset)` satisfying `P' A = 1`. -/
theorem exists_invariant_eq_one_of_upperProb_pos {T : Ω → Ω} {Pset : Set (Measure Ω)}
    (hne : Pset.Nonempty) (hprob : ∀ Q ∈ Pset, IsProbabilityMeasure Q)
    (hcont : IsContinuousCapacity Pset) (hinv : IsTInvariantCapacity T Pset)
    (herg : IsTErgodicCapacity T Pset) {A : Set Ω}
    (hA_inv : MeasurableSet[MeasurableSpace.invariants T] A) (hA_pos : 0 < upperProb Pset A) :
    ∃ P' ∈ invariantSubset T (credalCore Pset), P' A = 1 := by
  have hV_one : upperProb Pset A = 1 := (herg A hA_inv).resolve_left hA_pos.ne'
  have hA_meas : MeasurableSet A := MeasurableSpace.invariants_le T A hA_inv
  have hseq : ∀ n : ℕ, ∃ Q ∈ Pset, 1 - 1 / ((n : ℝ) + 1) < Q.real A := fun n ↦ by
    have hlt : 1 - 1 / ((n : ℝ) + 1) < upperProb Pset A := by
      rw [hV_one]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [upperProb_apply] at hlt
    obtain ⟨_, ⟨Q, hQ, rfl⟩, hQ_gt⟩ := exists_lt_of_lt_csSup (hne.image _) hlt
    exact ⟨Q, hQ, hQ_gt⟩
  choose Q hQ_mem hQ_gt using hseq
  obtain ⟨Λ, hΛ⟩ := exists_banachLimit
  have hQ_prob : ∀ n, IsProbabilityMeasure (Q n) := fun n ↦ hprob (Q n) (hQ_mem n)
  have hQ_dom : ∀ (n : ℕ) (B : Set Ω), MeasurableSet B → (Q n).real B ≤ upperProb Pset B :=
    fun n B _ ↦ le_upperProb_of_mem hprob (hQ_mem n) B
  let P := measureOfBanachLimit hcont hΛ Q hQ_prob hQ_dom
  have hP_mem : P ∈ credalCore Pset :=
    measureOfBanachLimit_mem_credalCore hcont hΛ Q hQ_prob hQ_dom
  have := hP_mem.1
  have hlim_Q : Tendsto (fun n : ℕ ↦ (Q n).real A) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
      (fun n ↦ (hQ_gt n).le) (fun n ↦ by
        have := hQ_prob n
        exact (measureReal_mono (subset_univ A)).trans_eq probReal_univ)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hPA_real : P.real A = 1 := by
    rw [measureOfBanachLimit_apply hcont hΛ Q hQ_prob hQ_dom hA_meas]
    exact banachLimit_eq_of_tendsto hΛ (x := ⟨fun n ↦ (Q n).real A, memℓp_infty ⟨1, by
      rintro _ ⟨n, rfl⟩
      have := hQ_prob n
      change ‖(Q n).real A‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (subset_univ A)).trans_eq probReal_univ⟩⟩) hlim_Q
  have hPA : P A = 1 := by
    have hof := ofReal_measureReal (measure_ne_top P A)
    rw [hPA_real, ENNReal.ofReal_one] at hof
    exact hof.symm
  obtain ⟨P', hP', hP'_eq⟩ := exists_invariant_eq_on_invariants hcont hinv hP_mem
  exact ⟨P', hP', (hP'_eq A hA_inv).trans hPA⟩

private lemma exists_hahn_invariants {T : Ω → Ω} {P₁ P₂ : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] :
    ∃ D : Set Ω, MeasurableSet[MeasurableSpace.invariants T] D ∧
      (∀ B : Set Ω, MeasurableSet[MeasurableSpace.invariants T] B → B ⊆ D → P₂ B ≤ P₁ B) ∧
      (∀ B : Set Ω, MeasurableSet[MeasurableSpace.invariants T] B → B ⊆ Dᶜ → P₁ B ≤ P₂ B) ∧
      P₁.real D - P₂.real D = sSup ((fun A : Set Ω ↦ P₁.real A - P₂.real A) ''
        {A : Set Ω | MeasurableSet[MeasurableSpace.invariants T] A}) := by
  let μ₁ := P₁.trim (MeasurableSpace.invariants_le T)
  let μ₂ := P₂.trim (MeasurableSpace.invariants_le T)
  have hμ₁_fin : @IsFiniteMeasure Ω (MeasurableSpace.invariants T) μ₁ :=
    @isFiniteMeasure_trim Ω (MeasurableSpace.invariants T) mΩ P₁
      (MeasurableSpace.invariants_le T) _
  have hμ₂_fin : @IsFiniteMeasure Ω (MeasurableSpace.invariants T) μ₂ :=
    @isFiniteMeasure_trim Ω (MeasurableSpace.invariants T) mΩ P₂
      (MeasurableSpace.invariants_le T) _
  obtain ⟨D, hD_meas, hD_le, hDc_ge⟩ :=
    @hahn_decomposition Ω (MeasurableSpace.invariants T) μ₁ μ₂ hμ₁_fin hμ₂_fin
  have hD_le' : ∀ B : Set Ω, MeasurableSet[MeasurableSpace.invariants T] B → B ⊆ D → P₂ B ≤ P₁ B :=
    fun B hB hBD ↦ by
      have h := hD_le B hB hBD
      rwa [trim_measurableSet_eq (MeasurableSpace.invariants_le T) hB,
        trim_measurableSet_eq (MeasurableSpace.invariants_le T) hB] at h
  have hDc_ge' : ∀ B : Set Ω, MeasurableSet[MeasurableSpace.invariants T] B → B ⊆ Dᶜ →
      P₁ B ≤ P₂ B := fun B hB hBDc ↦ by
    have h := hDc_ge B hB hBDc
    rwa [trim_measurableSet_eq (MeasurableSpace.invariants_le T) hB,
      trim_measurableSet_eq (MeasurableSpace.invariants_le T) hB] at h
  let S : Set ℝ := (fun A : Set Ω ↦ P₁.real A - P₂.real A) ''
    {A : Set Ω | MeasurableSet[MeasurableSpace.invariants T] A}
  have hS_ne : S.Nonempty := ⟨0, ∅, invariants_empty, by simp⟩
  have hS_bdd : BddAbove S := ⟨1, by
    rintro _ ⟨A, _, rfl⟩
    have h1 : P₁.real A ≤ 1 := (measureReal_mono (subset_univ A)).trans_eq probReal_univ
    linarith [measureReal_nonneg (μ := P₂) (s := A)]⟩
  have hD_sup : P₁.real D - P₂.real D = sSup S := by
    refine le_antisymm (le_csSup hS_bdd ⟨D, hD_meas, rfl⟩) (csSup_le hS_ne ?_)
    rintro _ ⟨A, hA_meas, rfl⟩
    have hD0 : MeasurableSet D := MeasurableSpace.invariants_le T D hD_meas
    have hA0 : MeasurableSet A := MeasurableSpace.invariants_le T A hA_meas
    have hAD : P₁.real (A ∩ D) + P₁.real (A \ D) = P₁.real A := by
      rw [← measureReal_union disjoint_inf_sdiff (hA0.diff hD0), inter_union_sdiff]
    have hAD₂ : P₂.real (A ∩ D) + P₂.real (A \ D) = P₂.real A := by
      rw [← measureReal_union disjoint_inf_sdiff (hA0.diff hD0), inter_union_sdiff]
    have hD_split : P₁.real (D ∩ A) + P₁.real (D \ A) = P₁.real D := by
      rw [← measureReal_union (μ := P₁) (s₁ := D ∩ A) (s₂ := D \ A) disjoint_inf_sdiff
        (hD0.diff hA0), inter_union_sdiff]
    have hD_split₂ : P₂.real (D ∩ A) + P₂.real (D \ A) = P₂.real D := by
      rw [← measureReal_union (μ := P₂) (s₁ := D ∩ A) (s₂ := D \ A) disjoint_inf_sdiff
        (hD0.diff hA0), inter_union_sdiff]
    rw [inter_comm D A] at hD_split hD_split₂
    have hdiff_le : P₁.real (A \ D) ≤ P₂.real (A \ D) := by
      have hsub : A \ D ⊆ Dᶜ := sdiff_subset_iff.mpr (by simp)
      have hle := hDc_ge' (A \ D) (invariants_diff hA_meas hD_meas) hsub
      exact ENNReal.toReal_mono (measure_ne_top P₂ _) hle
    have hdiff_ge : P₂.real (D \ A) ≤ P₁.real (D \ A) := by
      have hle := hD_le' (D \ A) (invariants_diff hD_meas hA_meas) sdiff_subset
      exact ENNReal.toReal_mono (measure_ne_top P₁ _) hle
    linarith
  exact ⟨D, hD_meas, hD_le', hDc_ge', hD_sup⟩

private noncomputable def posDiffSup {T : Ω → Ω} (Pstar P : Measure Ω) : ℝ :=
  sSup ((fun A : Set Ω ↦ Pstar.real A - P.real A) ''
    {A : Set Ω | MeasurableSet[MeasurableSpace.invariants T] A})

private lemma posDiffSup_pos_of_ne {T : Ω → Ω} {Pstar P : Measure Ω}
    [IsProbabilityMeasure Pstar] [IsProbabilityMeasure P]
    (hPstar : MeasurePreserving T Pstar Pstar) (hP : MeasurePreserving T P P)
    (hne : Pstar ≠ P) : 0 < posDiffSup (T := T) Pstar P := by
  have hnot : ¬ (∀ A : Set Ω, MeasurableSet[MeasurableSpace.invariants T] A → Pstar A = P A) :=
    fun heq ↦ hne (invariant_prob_eq_of_trim_eq hPstar hP heq)
  push Not at hnot
  obtain ⟨A, hA_inv, hAne⟩ := hnot
  have hreal_ne : Pstar.real A ≠ P.real A := by
    intro h
    rw [measureReal_def, measureReal_def] at h
    exact hAne ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top Pstar _) (measure_ne_top P _)).mp h)
  have hbdd : BddAbove ((fun B : Set Ω ↦ Pstar.real B - P.real B) ''
      {B : Set Ω | MeasurableSet[MeasurableSpace.invariants T] B}) := ⟨1, by
    rintro _ ⟨B, _, rfl⟩
    have h1 : Pstar.real B ≤ 1 := (measureReal_mono (subset_univ B)).trans_eq probReal_univ
    linarith [measureReal_nonneg (μ := P) (s := B)]⟩
  rcases lt_or_gt_of_ne hreal_ne with hlt | hgt
  · have hA_meas : MeasurableSet A := MeasurableSpace.invariants_le T A hA_inv
    have hc_pos : 0 < Pstar.real Aᶜ - P.real Aᶜ := by
      rw [probReal_compl_eq_one_sub hA_meas, probReal_compl_eq_one_sub hA_meas]
      linarith
    exact hc_pos.trans_le (le_csSup hbdd ⟨Aᶜ, invariants_compl hA_inv, rfl⟩)
  · have h_pos : 0 < Pstar.real A - P.real A := sub_pos.mpr hgt
    exact h_pos.trans_le (le_csSup hbdd ⟨A, hA_inv, rfl⟩)

private lemma ergodic_absCont_step {T : Ω → Ω} {Pset : Set (Measure Ω)}
    (hne : Pset.Nonempty) (hprob : ∀ Q ∈ Pset, IsProbabilityMeasure Q)
    (hcont : IsContinuousCapacity Pset) (hinv : IsTInvariantCapacity T Pset)
    (herg : IsTErgodicCapacity T Pset) {Pstar : Measure Ω} [IsProbabilityMeasure Pstar]
    (hPstar_erg : Ergodic T Pstar) (hnot : Pstar ∉ invariantSubset T (credalCore Pset))
    {P0 : Measure Ω} (hP0_mem : P0 ∈ invariantSubset T (credalCore Pset)) (hAC : Pstar ≪ P0)
    (D : Set Ω) (hD_inv : MeasurableSet[MeasurableSpace.invariants T] D) (hDP : Pstar D = 1) :
    ∃ (Q : Measure Ω) (D' : Set Ω),
      Q ∈ invariantSubset T (credalCore Pset) ∧
      Q D = 1 ∧
      MeasurableSet[MeasurableSpace.invariants T] D' ∧
      D' ⊆ D ∧
      Pstar D' = 1 ∧
      0 < Q.real (D \ D') := by
  have hP0_prob : IsProbabilityMeasure P0 := hP0_mem.1.1
  let ΘD : Set (Measure Ω) := {R ∈ invariantSubset T (credalCore Pset) | R D = 1}
  have hΘD_ne : ΘD.Nonempty := by
    have hP0_Dk_pos : 0 < P0 D := by
      by_contra hle
      have h0star : Pstar D = 0 := hAC (nonpos_iff_eq_zero.mp (not_lt.mp hle))
      rw [hDP] at h0star
      exact one_ne_zero h0star
    have hV_Dk_pos : 0 < upperProb Pset D := by
      have hP0_real_pos : 0 < P0.real D := ENNReal.toReal_pos hP0_Dk_pos.ne' (measure_ne_top P0 _)
      exact hP0_real_pos.trans_le (hP0_mem.1.2 D (MeasurableSpace.invariants_le T D hD_inv))
    exact exists_invariant_eq_one_of_upperProb_pos hne hprob hcont hinv herg hD_inv hV_Dk_pos
  have hbdd : BddAbove ((fun Q : Measure Ω ↦ posDiffSup (T := T) Pstar Q) '' ΘD) := ⟨1, by
    rintro _ ⟨Q, hQ, rfl⟩
    have := hQ.1.1.1
    refine csSup_le ⟨0, ∅, invariants_empty, by simp⟩ ?_
    rintro _ ⟨A, _, rfl⟩
    have h1 : Pstar.real A ≤ 1 := (measureReal_mono (subset_univ A)).trans_eq probReal_univ
    linarith [measureReal_nonneg (μ := Q) (s := A)]⟩
  let β := sSup ((fun Q : Measure Ω ↦ posDiffSup (T := T) Pstar Q) '' ΘD)
  have hβ_pos : 0 < β := by
    obtain ⟨Q, hQ⟩ := hΘD_ne
    have := hQ.1.1.1
    have hQne : Pstar ≠ Q := fun heq ↦ hnot (heq ▸ hQ.1)
    exact (posDiffSup_pos_of_ne hPstar_erg.toMeasurePreserving hQ.1.2 hQne).trans_le
      (le_csSup hbdd ⟨Q, hQ, rfl⟩)
  obtain ⟨_, ⟨Q, hQ, rfl⟩, hQ_gt⟩ :=
    exists_lt_of_lt_csSup (hΘD_ne.image _) (half_lt_self hβ_pos)
  have hQ_prob : IsProbabilityMeasure Q := hQ.1.1.1
  obtain ⟨D₀, hD₀_inv, _, _, hD₀_sup⟩ :=
    exists_hahn_invariants (T := T) (P₁ := Pstar) (P₂ := Q)
  have hD₀_meas : MeasurableSet D₀ := MeasurableSpace.invariants_le T D₀ hD₀_inv
  have hD₀_T : T ⁻¹' D₀ = D₀ := ((MeasurableSpace.measurableSet_invariants (f := T)).mp hD₀_inv).2
  have hD₀_one : Pstar D₀ = 1 := by
    rcases hPstar_erg.toPreErgodic.prob_eq_zero_or_one hD₀_meas.nullMeasurableSet
        (by rw [hD₀_T]) with h0 | h1
    · have hpos : 0 < Pstar.real D₀ - Q.real D₀ :=
        (half_pos hβ_pos).trans (hQ_gt.trans_eq hD₀_sup.symm)
      have hzero : Pstar.real D₀ = 0 := by simp [measureReal_def, h0]
      linarith [measureReal_nonneg (μ := Q) (s := D₀)]
    · exact h1
  have hD₀_real_one : Pstar.real D₀ = 1 := by simp [measureReal_def, hD₀_one]
  have hQD₀_le : Q.real D₀ ≤ 1 - β / 2 := by
    have hdiff : β / 2 ≤ Pstar.real D₀ - Q.real D₀ := hQ_gt.le.trans_eq hD₀_sup.symm
    linarith
  have hQDc : β / 2 ≤ Q.real D₀ᶜ := by
    rw [probReal_compl_eq_one_sub hD₀_meas]
    linarith
  let D' := D ∩ D₀
  have hD'_inv : MeasurableSet[MeasurableSpace.invariants T] D' := invariants_inter hD_inv hD₀_inv
  have hD'_one : Pstar D' = 1 := by
    have hPc : Pstar Dᶜ = 0 :=
      (prob_compl_eq_zero_iff (MeasurableSpace.invariants_le T D hD_inv)).mpr hDP
    have hP0c : Pstar D₀ᶜ = 0 := (prob_compl_eq_zero_iff hD₀_meas).mpr hD₀_one
    have hDc : Pstar D'ᶜ = 0 := by
      rw [show D'ᶜ = Dᶜ ∪ D₀ᶜ from compl_inter D D₀]
      exact measure_mono_null (subset_refl _) (measure_union_null hPc hP0c)
    exact (prob_compl_eq_zero_iff (MeasurableSpace.invariants_le T D' hD'_inv)).mp hDc
  have hQDc_zero : Q Dᶜ = 0 :=
    (prob_compl_eq_zero_iff (MeasurableSpace.invariants_le T D hD_inv)).mpr hQ.2
  have h_sdiff : Q.real (D \ D') = Q.real D₀ᶜ := by
    have h_eq : D₀ᶜ = (D \ D') ∪ (D₀ᶜ ∩ Dᶜ) := by
      ext x; simp only [D', mem_compl_iff, mem_inter_iff, Set.mem_sdiff, mem_union]; tauto
    have hd : Disjoint (D \ D') (D₀ᶜ ∩ Dᶜ) := disjoint_iff.mpr (by ext x; simp; tauto)
    have hm2 : MeasurableSet (D₀ᶜ ∩ Dᶜ) :=
      hD₀_meas.compl.inter (MeasurableSpace.invariants_le T D hD_inv).compl
    have hnull2 : Q.real (D₀ᶜ ∩ Dᶜ) = 0 := by
      have h0 : Q (D₀ᶜ ∩ Dᶜ) = 0 := measure_mono_null inter_subset_right hQDc_zero
      simp [measureReal_def, h0]
    rw [h_eq, measureReal_union hd hm2, hnull2, add_zero]
  exact ⟨Q, D', hQ.1, hQ.2, hD'_inv, inter_subset_left, hD'_one,
    h_sdiff ▸ (half_pos hβ_pos).trans_le hQDc⟩

/-- For a continuous $T$-invariant and $T$-ergodic upper probability `upperProb Pset`, if a
`T`-ergodic probability measure `P*` is absolutely continuous with respect to some `T`-invariant
probability measure `P ∈ invariantSubset T (credalCore Pset)`, then
`P* ∈ invariantSubset T (credalCore Pset)`. -/
theorem ergodic_absCont_mem_invariantSubset {T : Ω → Ω} {Pset : Set (Measure Ω)}
    (hne : Pset.Nonempty) (hprob : ∀ Q ∈ Pset, IsProbabilityMeasure Q)
    (hcont : IsContinuousCapacity Pset) (hinv : IsTInvariantCapacity T Pset)
    (herg : IsTErgodicCapacity T Pset) {Pstar : Measure Ω} [IsProbabilityMeasure Pstar]
    (hPstar_erg : Ergodic T Pstar) {P0 : Measure Ω}
    (hP0_mem : P0 ∈ invariantSubset T (credalCore Pset)) (hAC : Pstar ≪ P0) :
    Pstar ∈ invariantSubset T (credalCore Pset) := by
  by_contra hnot
  choose Qseq Dseq hQseq_mem _ hDseq_inv hDseq_sub hDseq_one hQseq_pos using
    fun (x : {D : Set Ω // MeasurableSet[MeasurableSpace.invariants T] D ∧ Pstar D = 1}) ↦
      ergodic_absCont_step hne hprob hcont hinv herg hPstar_erg hnot hP0_mem hAC x.1 x.2.1 x.2.2
  let stepFn : {D : Set Ω // MeasurableSet[MeasurableSpace.invariants T] D ∧ Pstar D = 1} →
      {D : Set Ω // MeasurableSet[MeasurableSpace.invariants T] D ∧ Pstar D = 1} :=
    fun x ↦ ⟨Dseq x, hDseq_inv x, hDseq_one x⟩
  let seq : ℕ → {D : Set Ω // MeasurableSet[MeasurableSpace.invariants T] D ∧ Pstar D = 1} :=
    fun n ↦ Nat.rec ⟨univ, invariants_univ, measure_univ⟩ (fun _ x ↦ stepFn x) n
  let E : ℕ → Set Ω := fun n ↦ (seq n).1 \ (seq (n + 1)).1
  have hE_inv : ∀ n : ℕ, MeasurableSet[MeasurableSpace.invariants T] (E n) := fun n ↦
    invariants_diff (seq n).2.1 (seq (n + 1)).2.1
  have hE_meas : ∀ n : ℕ, MeasurableSet (E n) := fun n ↦
    MeasurableSpace.invariants_le T (E n) (hE_inv n)
  have hseq_anti : Antitone (fun n ↦ (seq n).1) := by
    intro m n hmn
    induction n with
    | zero => obtain rfl : m = 0 := Nat.le_zero.mp hmn; exact Subset.rfl
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
      · exact Subset.rfl
      · exact (hDseq_sub (seq n)).trans (ih (Nat.lt_succ_iff.mp hlt))
  have hE_disj_lt : ∀ {i j : ℕ}, i < j → Disjoint (E i) (E j) := fun {i j} hlt ↦
    disjoint_left.mpr fun _ hxi hxj ↦
      hxi.2 (hseq_anti hlt hxj.1)
  have hE_disj : Pairwise (Function.onFun Disjoint E) := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact hE_disj_lt hlt
    · exact (hE_disj_lt hlt).symm
  have hV_one : ∀ n : ℕ, upperProb Pset (E n) = 1 := fun n ↦ by
    have hQn := hQseq_mem (seq n)
    have hpos : 0 < (Qseq (seq n)).real (E n) := hQseq_pos (seq n)
    exact (herg (E n) (hE_inv n)).resolve_left (hpos.trans_le (hQn.1.2 (E n) (hE_meas n))).ne'
  exact hcont.not_forall_ge_of_pairwise_disjoint hne hprob hE_meas hE_disj one_pos
    fun n ↦ (hV_one n).ge

private lemma disjoint_of_ergodic_ne {T : Ω → Ω} {P₁ P₂ : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h1 : Ergodic T P₁) (h2 : Ergodic T P₂) (hne : P₁ ≠ P₂) :
    ∃ A : Set Ω, MeasurableSet[MeasurableSpace.invariants T] A ∧ P₁ A = 1 ∧ P₂ A = 0 := by
  have hnot : ¬ (∀ A : Set Ω, MeasurableSet[MeasurableSpace.invariants T] A → P₁ A = P₂ A) :=
    fun heq ↦ hne (invariant_prob_eq_of_trim_eq h1.toMeasurePreserving h2.toMeasurePreserving heq)
  push Not at hnot
  obtain ⟨A, hA_inv, hAne⟩ := hnot
  have hA_meas : MeasurableSet A := MeasurableSpace.invariants_le T A hA_inv
  have hAT : T ⁻¹' A = A := ((MeasurableSpace.measurableSet_invariants (f := T)).mp hA_inv).2
  have h1_01 : P₁ A = 0 ∨ P₁ A = 1 :=
    h1.toPreErgodic.prob_eq_zero_or_one hA_meas.nullMeasurableSet (by rw [hAT])
  have h2_01 : P₂ A = 0 ∨ P₂ A = 1 :=
    h2.toPreErgodic.prob_eq_zero_or_one hA_meas.nullMeasurableSet (by rw [hAT])
  rcases h1_01 with h10 | h11 <;> rcases h2_01 with h20 | h21
  · exact absurd (h10.trans h20.symm) hAne
  · refine ⟨Aᶜ, invariants_compl hA_inv, ?_, (prob_compl_eq_zero_iff hA_meas).mpr h21⟩
    rw [measure_compl hA_meas (measure_ne_top P₁ A), measure_univ, h10, tsub_zero]
  · exact ⟨A, hA_inv, h11, h20⟩
  · exact absurd (h11.trans h21.symm) hAne

private lemma pairwise_invariants_disjoint_of_ergodic {T : Ω → Ω} {ι : Type*}
    [Countable ι] [LinearOrder ι] {P : ι → Measure Ω}
    (hP_prob : ∀ i, IsProbabilityMeasure (P i))
    (hP_erg : ∀ i, Ergodic T (P i)) (hP_inj : Function.Injective P) :
    ∃ C : ι → Set Ω,
      (∀ i, MeasurableSet[MeasurableSpace.invariants T] (C i)) ∧
      Pairwise (Function.onFun Disjoint C) ∧
      ∀ i, P i (C i) = 1 := by
  have hpair_sep : ∀ i j : ι, i ≠ j → ∃ A : Set Ω,
      MeasurableSet[MeasurableSpace.invariants T] A ∧ P i A = 1 ∧ P j A = 0 := fun i j hij ↦ by
    have := hP_prob i
    have := hP_prob j
    exact disjoint_of_ergodic_ne (hP_erg i) (hP_erg j) fun heq ↦ hij (hP_inj heq)
  let sep : ι → ι → Set Ω := fun i j ↦
    if h : i ≠ j then (hpair_sep i j h).choose else ∅
  have hsep_inv : ∀ i j : ι, MeasurableSet[MeasurableSpace.invariants T] (sep i j) := fun i j ↦ by
    dsimp only [sep]
    split_ifs with h
    · exact (hpair_sep i j h).choose_spec.1
    · exact invariants_empty
  have hsep_one : ∀ i j : ι, i ≠ j → P i (sep i j) = 1 := fun i j h ↦ by
    dsimp only [sep]
    rw [dite_eq_left h]
    exact (hpair_sep i j h).choose_spec.2.1
  have hsep_zero : ∀ i j : ι, i ≠ j → P j (sep i j) = 0 := fun i j h ↦ by
    dsimp only [sep]
    rw [dite_eq_left h]
    exact (hpair_sep i j h).choose_spec.2.2
  let sep' : ι → ι → Set Ω := fun i j ↦
    if i < j then sep i j else if j < i then (sep j i)ᶜ else univ
  have hsep'_inv : ∀ i j : ι, MeasurableSet[MeasurableSpace.invariants T] (sep' i j) := fun i j ↦ by
    dsimp only [sep']
    split_ifs
    · exact hsep_inv i j
    · exact invariants_compl (hsep_inv j i)
    · exact invariants_univ
  have hsep'_one : ∀ i j : ι, P i (sep' i j) = 1 := fun i j ↦ by
    dsimp only [sep']
    split_ifs with hlt hgt
    · exact hsep_one i j hlt.ne
    · have hmeas : MeasurableSet (sep j i) := MeasurableSpace.invariants_le T _ (hsep_inv j i)
      have := hP_prob i
      rw [measure_compl hmeas (measure_ne_top (P i) _), measure_univ, hsep_zero j i hgt.ne,
        tsub_zero]
    · have := hP_prob i
      exact measure_univ
  let C : ι → Set Ω := fun i ↦ ⋂ j : ι, sep' i j
  have hC_inv : ∀ i : ι, MeasurableSet[MeasurableSpace.invariants T] (C i) := fun i ↦
    invariants_iInter fun j ↦ hsep'_inv i j
  have hC_disj : Pairwise (Function.onFun Disjoint C) := fun i j hij ↦ by
    change Disjoint (C i) (C j)
    rw [disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h1 : x ∈ sep' i j := Set.mem_iInter.mp hxi j
      have h2 : x ∈ sep' j i := Set.mem_iInter.mp hxj i
      have hnl : ¬ j < i := not_lt.mpr hlt.le
      have h1' : x ∈ sep i j := by simpa only [sep', ite_eq_left hlt] using h1
      have h2' : x ∈ (sep i j)ᶜ := by simpa only [sep', ite_eq_right hnl, ite_eq_left hlt] using h2
      exact h2' h1'
    · have h1 : x ∈ sep' i j := Set.mem_iInter.mp hxi j
      have h2 : x ∈ sep' j i := Set.mem_iInter.mp hxj i
      have hnl : ¬ i < j := not_lt.mpr hgt.le
      have h1' : x ∈ (sep j i)ᶜ := by simpa only [sep', ite_eq_right hnl, ite_eq_left hgt] using h1
      have h2' : x ∈ sep j i := by simpa only [sep', ite_eq_left hgt] using h2
      exact h1' h2'
  have hC_one : ∀ i : ι, P i (C i) = 1 := fun i ↦ by
    have := hP_prob i
    have hcompl_zero : ∀ j : ι, P i (sep' i j)ᶜ = 0 := fun j ↦
      (prob_compl_eq_zero_iff (MeasurableSpace.invariants_le T _ (hsep'_inv i j))).mpr
        (hsep'_one i j)
    have h_eq : (C i)ᶜ = ⋃ j : ι, (sep' i j)ᶜ := compl_iInter _
    exact (prob_compl_eq_zero_iff (MeasurableSpace.invariants_le T _ (hC_inv i))).mp
      (h_eq ▸ measure_iUnion_null hcompl_zero)
  exact ⟨C, hC_inv, hC_disj, hC_one⟩

/-- For a continuous upper probability `upperProb Pset`, the set
`ergodicSubset T (credalCore Pset)` of `T`-ergodic probability measures in the credal core is
finite. -/
theorem finite_ergodicSubset (T : Ω → Ω) {Pset : Set (Measure Ω)}
    (hne : Pset.Nonempty) (hprob : ∀ Q ∈ Pset, IsProbabilityMeasure Q)
    (hcont : IsContinuousCapacity Pset) :
    (ergodicSubset T (credalCore Pset)).Finite := by
  by_contra hinf
  have hinf' : (ergodicSubset T (credalCore Pset)).Infinite := hinf
  let g := hinf'.natEmbedding
  let f : ℕ → Measure Ω := fun n ↦ (g n).1
  have hf_mem : ∀ n, f n ∈ ergodicSubset T (credalCore Pset) := fun n ↦ (g n).2
  have hf_inj : Function.Injective f := fun m n hmn ↦ g.injective (Subtype.ext hmn)
  obtain ⟨A, hA_inv, hA_disj, hA_one⟩ := pairwise_invariants_disjoint_of_ergodic
    (fun n ↦ (hf_mem n).1.1) (fun n ↦ (hf_mem n).2) hf_inj
  have hA_meas : ∀ m : ℕ, MeasurableSet (A m) := fun m ↦
    MeasurableSpace.invariants_le T (A m) (hA_inv m)
  have hV_ge : ∀ m : ℕ, (1 : ℝ) ≤ upperProb Pset (A m) := fun m ↦ by
    have hfm_mem := (hf_mem m).1
    have hfm_prob := hfm_mem.1
    have hreal : (f m).real (A m) = 1 := by simp [measureReal_def, hA_one m]
    exact hreal ▸ hfm_mem.2 (A m) (hA_meas m)
  exact hcont.not_forall_ge_of_pairwise_disjoint hne hprob hA_meas hA_disj one_pos hV_ge

private lemma sum_mem_convexHull_nnreal {E : Type*} [AddCommMonoid E] [Module ℝ≥0 E]
    {S : Set E} {ι : Type*} (s : Finset ι) (w : ι → ℝ≥0) (z : ι → E)
    (hw : ∑ i ∈ s, w i = 1) (hz : ∀ i ∈ s, z i ∈ S) :
    (∑ i ∈ s, w i • z i) ∈ convexHull ℝ≥0 S := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty =>
    simp at hw
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi] at hw ⊢
    by_cases hsum : ∑ j ∈ t, w j = 0
    · have hwj : ∀ j ∈ t, w j = 0 := Finset.sum_eq_zero_iff.mp hsum
      have hwi : w i = 1 := by simpa [hsum] using hw
      have htsum : ∑ j ∈ t, w j • z j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [hwj j hj]
      rw [htsum, add_zero, hwi, one_smul]
      exact subset_convexHull ℝ≥0 S (hz i (Finset.mem_insert_self i t))
    · set D : ℝ≥0 := ∑ j ∈ t, w j
      let w' : ι → ℝ≥0 := fun j ↦ w j / D
      have hw' : ∑ j ∈ t, w' j = 1 := by
        simp only [w', div_eq_mul_inv, ← Finset.sum_mul]
        exact mul_inv_cancel₀ hsum
      have ht_mem : (∑ j ∈ t, w' j • z j) ∈ convexHull ℝ≥0 S :=
        ih w' hw' fun j hj ↦ hz j (Finset.mem_insert_of_mem hj)
      have hsmul : D • (∑ j ∈ t, w' j • z j) = ∑ j ∈ t, w j • z j := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul, show D * w' j = w j from mul_div_cancel₀ _ hsum]
      rw [← hsmul]
      exact convex_convexHull ℝ≥0 S
        (subset_convexHull ℝ≥0 S (hz i (Finset.mem_insert_self i t))) ht_mem
        (zero_le (a := w i)) (zero_le (a := D)) hw

private lemma cond_invariant_ergodic_of_no_split {T : Ω → Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hPT : MeasurePreserving T P P) {B : Set Ω}
    (hB_inv : MeasurableSet[MeasurableSpace.invariants T] B) (hB_pos : 0 < P B)
    (hno : ∀ C : Set Ω, MeasurableSet[MeasurableSpace.invariants T] C → C ⊆ B →
      P C = 0 ∨ P C = P B) :
    Ergodic T ((P B)⁻¹ • P.restrict B) := by
  let Q : Measure Ω := (P B)⁻¹ • P.restrict B
  have hQ_mp : MeasurePreserving T Q Q := measurePreserving_cond_invariant hPT hB_inv
  have hQ_prob : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    change ((P B)⁻¹ • P.restrict B) univ = 1
    rw [smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul,
      ENNReal.inv_mul_cancel hB_pos.ne' (measure_ne_top P B)]
  refine Ergodic.of_preimage_eq hQ_mp fun A hA_meas hA_T ↦ ?_
  have hA_inv : MeasurableSet[MeasurableSpace.invariants T] A :=
    (MeasurableSpace.measurableSet_invariants (f := T)).mpr ⟨hA_meas, hA_T⟩
  have hAB_inv : MeasurableSet[MeasurableSpace.invariants T] (A ∩ B) :=
    invariants_inter hA_inv hB_inv
  have hQ_eq : Q A = (P B)⁻¹ * P (A ∩ B) := by
    change ((P B)⁻¹ • P.restrict B) A = _
    rw [smul_apply, Measure.restrict_apply hA_meas, smul_eq_mul]
  rw [Filter.eventuallyEmptyOrUniv_iff']
  rcases hno (A ∩ B) hAB_inv inter_subset_right with h0 | hfull
  · left
    rw [ae_eq_empty]
    change Q A = 0
    rw [hQ_eq, h0, mul_zero]
  · right
    rw [ae_eq_univ]
    have hQ_univ : Q A = 1 := by
      rw [hQ_eq, hfull, ENNReal.inv_mul_cancel hB_pos.ne' (measure_ne_top P B)]
    exact (prob_compl_eq_zero_iff hA_meas).mpr hQ_univ

private lemma cond_invariant_absCont {P : Measure Ω} (B : Set Ω) :
    ((P B)⁻¹ • P.restrict B) ≪ P := by
  intro A hA
  have hle : P.restrict B A ≤ P A := Measure.restrict_le_self A
  rw [hA] at hle
  rw [smul_apply, nonpos_iff_eq_zero.mp hle, smul_zero]

private lemma exists_atom_invariants_of_pos {T : Ω → Ω} {Pset : Set (Measure Ω)}
    (hne : Pset.Nonempty) (hprob : ∀ Q ∈ Pset, IsProbabilityMeasure Q)
    (hcont : IsContinuousCapacity Pset) (herg : IsTErgodicCapacity T Pset) {P : Measure Ω}
    (hP : P ∈ invariantSubset T (credalCore Pset))
    {R : Set Ω} (hR_inv : MeasurableSet[MeasurableSpace.invariants T] R) (hR_pos : 0 < P R) :
    ∃ B : Set Ω, MeasurableSet[MeasurableSpace.invariants T] B ∧ B ⊆ R ∧ 0 < P B ∧
      ∀ C : Set Ω, MeasurableSet[MeasurableSpace.invariants T] C → C ⊆ B →
        P C = 0 ∨ P C = P B := by
  have := hP.1.1
  by_contra hnone
  push Not at hnone
  have hsplit : ∀ (B : Set Ω), MeasurableSet[MeasurableSpace.invariants T] B → B ⊆ R →
      0 < P B →
      ∃ C₁ C₂ : Set Ω,
        MeasurableSet[MeasurableSpace.invariants T] C₁ ∧
        MeasurableSet[MeasurableSpace.invariants T] C₂ ∧
        C₁ ⊆ B ∧ C₂ ⊆ B ∧ Disjoint C₁ C₂ ∧ 0 < P C₁ ∧ 0 < P C₂ := by
    intro B hB_inv hBR hB_pos
    obtain ⟨C, hC_inv, hCB, hC_ne0, hC_neB⟩ := hnone B hB_inv hBR hB_pos
    have hC_pos : 0 < P C := pos_iff_ne_zero.mpr hC_ne0
    have hC_meas : MeasurableSet C := MeasurableSpace.invariants_le T C hC_inv
    have hBC_pos : 0 < P (B \ C) := by
      have h_eq : P (B \ C) + P (B ∩ C) = P B := measure_sdiff_add_inter B hC_meas
      rw [inter_eq_self_of_subset_right hCB] at h_eq
      by_contra h0
      have h0' : P (B \ C) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
      rw [h0', zero_add] at h_eq
      exact hC_neB h_eq
    refine ⟨C, B \ C, hC_inv, invariants_diff hB_inv hC_inv, hCB, sdiff_subset,
      disjoint_sdiff_self_right, hC_pos, hBC_pos⟩
  let SplitPair : Type _ :=
    {x : Set Ω × Set Ω //
      MeasurableSet[MeasurableSpace.invariants T] x.1 ∧
      MeasurableSet[MeasurableSpace.invariants T] x.2 ∧
      x.1 ⊆ R ∧ 0 < P x.1 ∧ 0 < P x.2 ∧ Disjoint x.1 x.2}
  obtain ⟨C01, C02, hC01_inv, hC02_inv, hC01R, _, hd0, hP01, hP02⟩ :=
    hsplit R hR_inv Subset.rfl hR_pos
  let init : SplitPair := ⟨(C01, C02), hC01_inv, hC02_inv, hC01R, hP01, hP02, hd0⟩
  have hstep : ∀ x : SplitPair, ∃ y : SplitPair, y.1.1 ⊆ x.1.1 ∧ y.1.2 ⊆ x.1.1 := by
    intro ⟨⟨B, D⟩, hB_inv, _, hBR, hB_pos, _, _⟩
    obtain ⟨C₁, C₂, hC₁, hC₂, hC₁B, hC₂B, hd, hP₁, hP₂⟩ := hsplit B hB_inv hBR hB_pos
    exact ⟨⟨(C₁, C₂), hC₁, hC₂, hC₁B.trans hBR, hP₁, hP₂, hd⟩, hC₁B, hC₂B⟩
  choose stepFn hstep1 hstep2 using hstep
  let seq : ℕ → SplitPair := fun n ↦ Nat.rec init (fun _ x ↦ stepFn x) n
  let E : ℕ → Set Ω := fun n ↦ (seq n).1.2
  have hE_inv : ∀ n, MeasurableSet[MeasurableSpace.invariants T] (E n) := fun n ↦ (seq n).2.2.1
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦
    MeasurableSpace.invariants_le T (E n) (hE_inv n)
  have hsub_left : Antitone (fun n ↦ (seq n).1.1) := by
    intro m n hmn
    induction n with
    | zero => obtain rfl : m = 0 := Nat.le_zero.mp hmn; exact Subset.rfl
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
      · exact Subset.rfl
      · exact (hstep1 (seq n)).trans (ih (Nat.lt_succ_iff.mp hlt))
  have hE_sub : ∀ {m n : ℕ}, m < n → E n ⊆ (seq m).1.1 := by
    intro m n hmn
    cases n with
    | zero => exact absurd hmn (Nat.not_lt_zero m)
    | succ k =>
      have hk : m ≤ k := Nat.lt_succ_iff.mp hmn
      exact (hstep2 (seq k)).trans (hsub_left hk)
  have hE_disj_lt : ∀ {m n : ℕ}, m < n → Disjoint (E m) (E n) := fun {m n} hlt ↦
    Disjoint.mono_right (hE_sub hlt) (seq m).2.2.2.2.2.2.symm
  have hE_disj : Pairwise (Function.onFun Disjoint E) := fun m n hmn ↦ by
    rcases lt_or_gt_of_ne hmn with hlt | hlt
    · exact hE_disj_lt hlt
    · exact (hE_disj_lt hlt).symm
  have hV_one : ∀ n : ℕ, upperProb Pset (E n) = 1 := fun n ↦ by
    have hpos : 0 < P.real (E n) := ENNReal.toReal_pos (seq n).2.2.2.2.2.1.ne' (measure_ne_top P _)
    exact (herg (E n) (hE_inv n)).resolve_left
      (hpos.trans_le (hP.1.2 (E n) (hE_meas n))).ne'
  exact hcont.not_forall_ge_of_pairwise_disjoint hne hprob hE_meas hE_disj one_pos
    fun n ↦ (hV_one n).ge

private lemma exists_finset_invariant_atoms_of_mem {T : Ω → Ω} {Pset : Set (Measure Ω)}
    (hne : Pset.Nonempty) (hprob : ∀ Q ∈ Pset, IsProbabilityMeasure Q)
    (hcont : IsContinuousCapacity Pset) (herg : IsTErgodicCapacity T Pset)
    {P : Measure Ω} (hP : P ∈ invariantSubset T (credalCore Pset)) :
    ∃ (m : ℕ) (B : ℕ → Set Ω),
      (∀ i ∈ Finset.range m,
        MeasurableSet[MeasurableSpace.invariants T] (B i) ∧ 0 < P (B i) ∧
        ∀ C : Set Ω, MeasurableSet[MeasurableSpace.invariants T] C → C ⊆ B i →
          P C = 0 ∨ P C = P (B i)) ∧
      ∀ C : Set Ω, MeasurableSet C → P C = ∑ i ∈ Finset.range m, P (C ∩ B i) := by
  classical
  have hP_prob := hP.1.1
  let InvSet := {S : Set Ω // MeasurableSet[MeasurableSpace.invariants T] S}
  let stepPair : InvSet → InvSet × InvSet := fun S ↦
    if h : 0 < P S.1 then
      let spec := exists_atom_invariants_of_pos hne hprob hcont herg hP S.2 h
      (⟨S.1 \ spec.choose, invariants_diff S.2 spec.choose_spec.1⟩,
        ⟨spec.choose, spec.choose_spec.1⟩)
    else (⟨∅, invariants_empty⟩, ⟨∅, invariants_empty⟩)
  let seq : ℕ → InvSet := Nat.rec ⟨univ, invariants_univ⟩ (fun _ S ↦ (stepPair S).1)
  let R : ℕ → Set Ω := fun n ↦ (seq n).1
  let B : ℕ → Set Ω := fun n ↦ (stepPair (seq n)).2.1
  have hR_inv : ∀ n : ℕ, MeasurableSet[MeasurableSpace.invariants T] (R n) := fun n ↦ (seq n).2
  have hB_inv : ∀ n : ℕ, MeasurableSet[MeasurableSpace.invariants T] (B n) := fun n ↦
    (stepPair (seq n)).2.2
  have hB_meas : ∀ n : ℕ, MeasurableSet (B n) := fun n ↦
    MeasurableSpace.invariants_le T (B n) (hB_inv n)
  have hR_succ : ∀ n : ℕ, R (n + 1) = if 0 < P (R n) then R n \ B n else ∅ := fun n ↦ by
    dsimp only [R, B, seq, stepPair]
    split_ifs <;> rfl
  have hB_sub_R : ∀ n : ℕ, B n ⊆ R n := fun n ↦ by
    dsimp only [R, B, seq, stepPair]
    split_ifs with h
    · exact (exists_atom_invariants_of_pos hne hprob hcont herg hP (seq n).2 h).choose_spec.2.1
    · exact empty_subset _
  have hR_anti : Antitone R := by
    intro m n hmn
    induction n with
    | zero => obtain rfl : m = 0 := Nat.le_zero.mp hmn; exact Subset.rfl
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
      · exact Subset.rfl
      · refine Subset.trans ?_ (ih (Nat.lt_succ_iff.mp hlt))
        rw [hR_succ]
        split_ifs
        · exact sdiff_subset
        · exact empty_subset _
  have hB_disj_lt : ∀ {m n : ℕ}, m < n → Disjoint (B m) (B n) := fun {m n} hlt ↦ by
    rw [disjoint_left]
    intro x hxm hxn
    have hxRm1 : x ∈ R (m + 1) := hR_anti hlt (hB_sub_R n hxn)
    rw [hR_succ] at hxRm1
    split_ifs at hxRm1 with hm
    · exact hxRm1.2 hxm
    · exact hxRm1
  have hB_disj : Pairwise (Function.onFun Disjoint B) := fun m n hmn ↦ by
    rcases lt_or_gt_of_ne hmn with hlt | hlt
    · exact hB_disj_lt hlt
    · exact (hB_disj_lt hlt).symm
  have h_exists_zero : ∃ m : ℕ, ¬ 0 < P (R m) := by
    by_contra hall
    push Not at hall
    have hV_one : ∀ n : ℕ, upperProb Pset (B n) = 1 := fun n ↦ by
      have hpos : 0 < P (B n) := by
        dsimp only [B, stepPair]
        rw [dite_eq_left (hall n)]
        exact (exists_atom_invariants_of_pos hne hprob hcont herg hP (seq n).2
          (hall n)).choose_spec.2.2.1
      have hpos_real : 0 < P.real (B n) := ENNReal.toReal_pos hpos.ne' (measure_ne_top P _)
      exact (herg (B n) (hB_inv n)).resolve_left
        (hpos_real.trans_le (hP.1.2 (B n) (hB_meas n))).ne'
    exact hcont.not_forall_ge_of_pairwise_disjoint hne hprob hB_meas hB_disj one_pos
      fun n ↦ (hV_one n).ge
  let m := Nat.find h_exists_zero
  have hm_zero : P (R m) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp (Nat.find_spec h_exists_zero))
  have hm_pos : ∀ i < m, 0 < P (R i) := fun i hi ↦ not_not.mp fun h0 ↦
    Nat.find_min h_exists_zero hi (by rw [not_lt]; exact le_of_not_gt h0)
  have h_part_eq : ∀ n : ℕ, (∀ i < n, 0 < P (R i)) →
      ∀ C : Set Ω, MeasurableSet C →
        P C = (∑ i ∈ Finset.range n, P (C ∩ B i)) + P (C ∩ R n) := by
    intro n hn C hC
    induction n with
    | zero => simp [R, seq]
    | succ k ih =>
      have hk_pos : 0 < P (R k) := hn k (Nat.lt_succ_self k)
      have hRk1 : R (k + 1) = R k \ B k := by
        rw [hR_succ]
        exact ite_eq_left hk_pos
      have h_eq_rk : B k ∪ R (k + 1) = R k := by
        rw [hRk1, Set.union_sdiff_cancel (hB_sub_R k)]
      rw [Finset.sum_range_succ, ih (fun i hi ↦ hn i (Nat.lt_succ_of_lt hi)), add_assoc]
      congr 1
      have h_disj : Disjoint (C ∩ B k) (C ∩ R (k + 1)) := by
        rw [hRk1, disjoint_left]
        intro _ hx1 hx2
        exact hx2.2.2 hx1.2
      have h_union : (C ∩ B k) ∪ (C ∩ R (k + 1)) = C ∩ R k := by
        rw [← inter_union_distrib_left, h_eq_rk]
      have hRk1_meas : MeasurableSet (R (k + 1)) :=
        MeasurableSpace.invariants_le T _ (hR_inv (k + 1))
      rw [← measure_union h_disj (hC.inter hRk1_meas), h_union]
  refine ⟨m, B, fun i hi ↦ ?_, fun C hC ↦ ?_⟩
  · have hRi := hm_pos i (Finset.mem_range.mp hi)
    dsimp only [B, stepPair]
    rw [dite_eq_left hRi]
    have hs := (exists_atom_invariants_of_pos hne hprob hcont herg hP (seq i).2 hRi).choose_spec
    exact ⟨hs.1, hs.2.2.1, hs.2.2.2⟩
  · have hC_eq := h_part_eq m hm_pos C hC
    have hCRm0 : P (C ∩ R m) = 0 := measure_mono_null inter_subset_right hm_zero
    rwa [hCRm0, add_zero] at hC_eq

/-- For a continuous $T$-invariant and $T$-ergodic upper probability `upperProb Pset`, the
invariant credal set `invariantSubset T (credalCore Pset)` equals
`convexHull ℝ≥0 (ergodicSubset T (credalCore Pset))`. -/
theorem invariantSubset_eq_convexHull_ergodicSubset {T : Ω → Ω} {Pset : Set (Measure Ω)}
    (hne : Pset.Nonempty) (hprob : ∀ Q ∈ Pset, IsProbabilityMeasure Q)
    (hcont : IsContinuousCapacity Pset) (hinv : IsTInvariantCapacity T Pset)
    (herg : IsTErgodicCapacity T Pset) :
    invariantSubset T (credalCore Pset) =
      convexHull ℝ≥0 (ergodicSubset T (credalCore Pset)) := by
  apply le_antisymm
  · intro P hP
    have hP_prob := hP.1.1
    obtain ⟨m, B, hB_atom, hP_decomp⟩ :=
      exists_finset_invariant_atoms_of_mem hne hprob hcont herg hP
    let Q : ℕ → Measure Ω := fun i ↦ (P (B i))⁻¹ • P.restrict (B i)
    let w : ℕ → ℝ≥0 := fun i ↦ (P (B i)).toNNReal
    have hwi_coe : ∀ i : ℕ, (w i : ℝ≥0∞) = P (B i) := fun i ↦
      ENNReal.coe_toNNReal (measure_ne_top P _)
    have hw_sum : ∑ i ∈ Finset.range m, w i = 1 := by
      have huniv := hP_decomp univ MeasurableSet.univ
      simp_rw [univ_inter] at huniv
      rw [measure_univ] at huniv
      have hcoe : ((∑ i ∈ Finset.range m, w i : ℝ≥0) : ℝ≥0∞) = 1 := by
        rw [ENNReal.ofNNReal_finsetSum]
        simp_rw [hwi_coe]
        exact huniv.symm
      exact ENNReal.coe_inj.mp hcoe
    have hP_eq_sum : P = ∑ i ∈ Finset.range m, w i • Q i := by
      refine Measure.ext fun C hC ↦ ?_
      have hsum_apply : (∑ i ∈ Finset.range m, w i • Q i) C =
          ∑ i ∈ Finset.range m, (w i : ℝ≥0∞) * Q i C := by
        simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply]
        rfl
      rw [hsum_apply, hP_decomp C hC]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hBi := (hB_atom i hi).2.1
      have hQi_eq : Q i C = (P (B i))⁻¹ * P (C ∩ B i) := by
        change ((P (B i))⁻¹ • P.restrict (B i)) C = _
        rw [smul_apply, Measure.restrict_apply hC, smul_eq_mul]
      rw [hwi_coe i, hQi_eq, ← mul_assoc, ENNReal.mul_inv_cancel hBi.ne' (measure_ne_top P _),
        one_mul]
    rw [hP_eq_sum]
    refine sum_mem_convexHull_nnreal (Finset.range m) w Q hw_sum fun i hi ↦ ?_
    obtain ⟨hB_inv, hB_pos, hB_no⟩ := hB_atom i hi
    have hQ_erg : Ergodic T (Q i) := cond_invariant_ergodic_of_no_split hP.2 hB_inv hB_pos hB_no
    have hQ_prob : IsProbabilityMeasure (Q i) := by
      refine ⟨?_⟩
      change ((P (B i))⁻¹ • P.restrict (B i)) univ = 1
      rw [smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul,
        ENNReal.inv_mul_cancel hB_pos.ne' (measure_ne_top P (B i))]
    have hQ_inv := ergodic_absCont_mem_invariantSubset hne hprob hcont hinv herg
      hQ_erg hP (cond_invariant_absCont (B i))
    exact ⟨hQ_inv.1, hQ_erg⟩
  · exact convexHull_min (ergodicSubset_subset_invariantSubset T (credalCore Pset))
      (convex_invariantSubset convex_credalCore)

/-- For a continuous $T$-invariant and $T$-ergodic upper probability `upperProb Pset`, there
exist finitely many ergodic measures `(Pᵢ)_{i < m}` listing `ergodicSubset T (credalCore Pset)`
and a pairwise disjoint `T`-invariant partition `(Dᵢ)_{i < m}` of `Ω` such that `Pᵢ(Dᵢ) = 1`
for every `i < m`. -/
theorem exists_invariant_partition_of_ergodicSubset {T : Ω → Ω} {Pset : Set (Measure Ω)}
    (hne : Pset.Nonempty) (hprob : ∀ Q ∈ Pset, IsProbabilityMeasure Q)
    (hcont : IsContinuousCapacity Pset) (hinv : IsTInvariantCapacity T Pset)
    (herg : IsTErgodicCapacity T Pset) :
    ∃ (m : ℕ) (P : Fin m → Measure Ω) (D : Fin m → Set Ω),
      ergodicSubset T (credalCore Pset) = Set.range P ∧
      Function.Injective P ∧
      (∀ i, MeasurableSet[MeasurableSpace.invariants T] (D i)) ∧
      Pairwise (Function.onFun Disjoint D) ∧
      (⋃ i, D i) = univ ∧
      ∀ i, P i (D i) = 1 := by
  have hfin := finite_ergodicSubset T hne hprob hcont
  let e := hfin.toFinset.equivFin.symm
  let m := hfin.toFinset.card
  have hm_pos : 0 < m := by
    have hV_univ : 0 < upperProb Pset univ := by
      rw [upperProb_univ hne hprob]; exact zero_lt_one
    obtain ⟨P0, hP0, _⟩ := exists_invariant_eq_one_of_upperProb_pos hne hprob hcont hinv herg
      invariants_univ hV_univ
    have hP0_ch :=
      (invariantSubset_eq_convexHull_ergodicSubset hne hprob hcont hinv herg).subset hP0
    have hne_erg : (ergodicSubset T (credalCore Pset)).Nonempty := by
      by_contra h_empty
      rw [Set.not_nonempty_iff_eq_empty.mp h_empty, convexHull_empty] at hP0_ch
      exact hP0_ch
    exact Finset.card_pos.mpr (by
      obtain ⟨Q, hQ⟩ := hne_erg
      exact ⟨Q, hfin.mem_toFinset.mpr hQ⟩)
  let P : Fin m → Measure Ω := fun i ↦ (e i).1
  have hP_mem : ∀ i, P i ∈ ergodicSubset T (credalCore Pset) := fun i ↦
    hfin.mem_toFinset.mp (e i).2
  have hP_inj : Function.Injective P := fun i j hij ↦ e.injective (Subtype.ext hij)
  have hP_range : ergodicSubset T (credalCore Pset) = Set.range P := by
    ext Q
    simp only [Set.mem_range]
    constructor
    · intro hQ
      refine ⟨e.symm ⟨Q, hfin.mem_toFinset.mpr hQ⟩, ?_⟩
      simp [P]
    · rintro ⟨i, rfl⟩
      exact hP_mem i
  obtain ⟨C, hC_inv, hC_disj, hC_one⟩ := pairwise_invariants_disjoint_of_ergodic
    (fun i ↦ (hP_mem i).1.1) (fun i ↦ (hP_mem i).2) hP_inj
  let zeroFin : Fin m := ⟨0, hm_pos⟩
  let R : Set Ω := (⋃ i : Fin m, C i)ᶜ
  have hR_inv : MeasurableSet[MeasurableSpace.invariants T] R :=
    invariants_compl (invariants_iUnion hC_inv)
  let D : Fin m → Set Ω := fun i ↦ if i = zeroFin then C zeroFin ∪ R else C i
  have hD_inv : ∀ i, MeasurableSet[MeasurableSpace.invariants T] (D i) := fun i ↦ by
    dsimp only [D]
    split_ifs
    · exact invariants_union (hC_inv zeroFin) hR_inv
    · exact hC_inv i
  have hD_disj : Pairwise (Function.onFun Disjoint D) := fun i j hij ↦ by
    change Disjoint (D i) (D j)
    rw [disjoint_left]
    intro x hxi hxj
    by_cases hi0 : i = zeroFin <;> by_cases hj0 : j = zeroFin
    · exact hij (hi0.trans hj0.symm)
    · subst hi0
      simp only [D, ite_eq_left (rfl : zeroFin = zeroFin)] at hxi
      simp only [D, ite_eq_right hj0] at hxj
      rcases hxi with hxi | hxR
      · exact (hC_disj hij).le_bot ⟨hxi, hxj⟩
      · exact hxR (Set.mem_iUnion.mpr ⟨j, hxj⟩)
    · subst hj0
      simp only [D, ite_eq_right hi0] at hxi
      simp only [D, ite_eq_left (rfl : zeroFin = zeroFin)] at hxj
      rcases hxj with hxj | hxR
      · exact (hC_disj hij).le_bot ⟨hxi, hxj⟩
      · exact hxR (Set.mem_iUnion.mpr ⟨i, hxi⟩)
    · simp only [D, ite_eq_right hi0] at hxi
      simp only [D, ite_eq_right hj0] at hxj
      exact (hC_disj hij).le_bot ⟨hxi, hxj⟩
  have hD_univ : (⋃ i : Fin m, D i) = univ := by
    ext x
    simp only [mem_univ, iff_true, mem_iUnion]
    by_cases hx : ∃ i : Fin m, x ∈ C i
    · obtain ⟨i, hxi⟩ := hx
      refine ⟨i, ?_⟩
      by_cases hi0 : i = zeroFin
      · subst hi0
        simp only [D, ite_eq_left (rfl : zeroFin = zeroFin)]
        exact Or.inl hxi
      · simp only [D, ite_eq_right hi0]
        exact hxi
    · refine ⟨zeroFin, ?_⟩
      simp only [D, ite_eq_left (rfl : zeroFin = zeroFin), mem_union]
      right
      simpa only [R, mem_compl_iff, mem_iUnion] using hx
  have hD_one : ∀ i, P i (D i) = 1 := fun i ↦ by
    by_cases hi0 : i = zeroFin
    · subst hi0
      simp only [D, ite_eq_left (rfl : zeroFin = zeroFin)]
      have := (hP_mem zeroFin).1.1
      exact le_antisymm ((measure_mono (subset_univ _)).trans_eq measure_univ)
        ((hC_one zeroFin).symm.le.trans (measure_mono subset_union_left))
    · simp only [D, ite_eq_right hi0]
      exact hC_one i
  exact ⟨m, P, D, hP_range, hP_inj, hD_inv, hD_disj, hD_univ, hD_one⟩

end StructureTheory

end Papers.arxiv_2303_02541
