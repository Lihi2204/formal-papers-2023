module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Martínez-Cervantes, Alejandro
   Poveda, "On the property (C) of Corson and other sequential properties of Banach spaces",
   arXiv:2303.02122v1, https://arxiv.org/abs/2303.02122v1, DOI:
   https://doi.org/10.1016/j.jmaa.2023.127441. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.Metrizable.Basic
public import Papers.arxiv_2303_02122.Defs
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Property `ℰ'`, Corson's Property `(C)`, and Weak-Star Metrizability

This module formalizes the first part of Section 2 of Gonzalo
Martínez-Cervantes and Alejandro Poveda, *"On the property (C) of Corson and other sequential
properties of Banach spaces"* (`arXiv:2303.02122v1`), proving that property `ℰ'` implies Corson's
property `(C)`, establishing the norm-closure vs. weak-star closure comparison for convex subsets
of the dual unit ball, and proving weak-star metrizability of operator-norm separable weak-star
closed subsets of `dualUnitBall X`.

## Main results

All declarations reside in `namespace Papers.arxiv_2303_02122`:

- `hasCorsonProperty_of_hasPropertyEPrime`: every Banach space satisfying `HasPropertyEPrime`
  satisfies `NormedSpace.HasCorsonProperty`.
- `weakStarClosure_eq_normClosure_of_seqClosure_eq`: for a convex subset `C` of the closed unit
  ball of `StrongDual ℝ X` over a normed space `X` with property `ℰ'`, if the weak-star
  sequential closure of `C` coincides with its operator-norm closure, then its weak-star closure
  also coincides with its operator-norm closure.
- `metrizableSpace_of_isSeparable_isClosed_dualUnitBall`: every weak-star closed, operator-norm
  separable subset of `dualUnitBall X` is metrizable in the weak-star subspace topology, proved
  by constructing a countable point-separating family in the primal unit ball and embedding into
  `ℕ × ℕ → ℝ`.
- `exists_subseq_tendsto_of_seqClosure_eq_normClosure`: when `X` has property `ℰ'` and the
  convex hull `C` of a sequence `x` in the closed dual unit ball satisfies
  `seqClosure (StrongDual.toWeakDual '' C) = StrongDual.toWeakDual '' closure C`, `x` admits a
  weak-star convergent subsequence (and hence a weak-star convergent convex block subsequence).

## Source correspondence

- `arXiv:2303.02122v1`, Section 2 (, `main.tex:419–480`):
  - Lemma 2 (, `main.tex:422–434`): `hasCorsonProperty_of_hasPropertyEPrime`.
  - Lemma 4 (, `main.tex:450–457`):
    `weakStarClosure_eq_normClosure_of_seqClosure_eq`.
  - Lemma 5 (, `main.tex:461–472`):
    `metrizableSpace_of_isSeparable_isClosed_dualUnitBall`.
  - First case of Theorem 3 (`main.tex:479`):
    `exists_subseq_tendsto_of_seqClosure_eq_normClosure`.

## Formalization Notes

None.

All proofs in this module rely solely on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2303_02122

open Filter Set
open scoped Topology

/-! ### Property `ℰ'` implies Corson's property `(C)` -/

/-- Every Banach space satisfying property `ℰ'` satisfies Corson's property `(C)`. -/
theorem hasCorsonProperty_of_hasPropertyEPrime
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hE' : HasPropertyEPrime X) :
    NormedSpace.HasCorsonProperty X := by
  rw [hasCorsonProperty_iff_dualUnitBall_countable_closure]
  intro S hSB hSconv x hxcl
  let S₀ : Set (WeakDual ℝ X) :=
    {y ∈ dualUnitBall X | ∃ D ⊆ S, D.Countable ∧ y ∈ closure D}
  have hS₀_sub : S₀ ⊆ dualUnitBall X := fun _ hy ↦ hy.1
  have hS_sub_S₀ : S ⊆ S₀ := fun y hy ↦
    ⟨hSB hy, {y}, singleton_subset_iff.mpr hy, countable_singleton y,
      subset_closure (mem_singleton y)⟩
  have hS₀_seq : IsSeqClosed S₀ := by
    intro u z hu hlim
    have hzB : z ∈ dualUnitBall X :=
      (isClosed_dualUnitBall X).mem_of_tendsto hlim
        (Filter.Eventually.of_forall fun n ↦ (hu n).1)
    choose D hDS hDc huD using fun n ↦ (hu n).2
    refine ⟨hzB, ⋃ n, D n, iUnion_subset hDS, countable_iUnion hDc, ?_⟩
    refine isClosed_closure.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ ?_)
    exact closure_mono (subset_iUnion D n) (huD n)
  have hS₀_conv : Convex ℝ S₀ := by
    rintro x₁ ⟨hx₁B, D₁, hD₁S, hD₁c, hx₁D⟩ x₂ ⟨hx₂B, D₂, hD₂S, hD₂c, hx₂D⟩ a b ha hb hab
    refine ⟨convex_dualUnitBall X hx₁B hx₂B ha hb hab,
      Set.image2 (fun z₁ z₂ ↦ a • z₁ + b • z₂) D₁ D₂, ?_, hD₁c.image2 hD₂c _, ?_⟩
    · rintro _ ⟨z₁, hz₁, z₂, hz₂, rfl⟩
      exact hSconv (hD₁S hz₁) (hD₂S hz₂) ha hb hab
    · rw [mem_closure_iff_nhds]
      intro U hU
      let φ : WeakDual ℝ X × WeakDual ℝ X → WeakDual ℝ X := fun p ↦ a • p.1 + b • p.2
      have hφ : Continuous φ := (continuous_fst.const_smul a).add (continuous_snd.const_smul b)
      obtain ⟨U₁, hU₁, U₂, hU₂, hprod⟩ :=
        mem_nhds_prod_iff.mp ((hφ.continuousAt (x := (x₁, x₂))).preimage_mem_nhds hU)
      obtain ⟨z₁, hz₁U, hz₁D⟩ := mem_closure_iff_nhds.mp hx₁D U₁ hU₁
      obtain ⟨z₂, hz₂U, hz₂D⟩ := mem_closure_iff_nhds.mp hx₂D U₂ hU₂
      have hmemU : (z₁, z₂) ∈ φ ⁻¹' U := hprod (mk_mem_prod hz₁U hz₂U)
      exact ⟨a • z₁ + b • z₂, hmemU, mem_image2_of_mem hz₁D hz₂D⟩
  have hS₀_closed : IsClosed S₀ :=
    hasPropertyEPrime_iff.mp hE' S₀ hS₀_sub hS₀_conv hS₀_seq
  exact (closure_minimal hS_sub_S₀ hS₀_closed hxcl).2

/-! ### Weak-star sequential closure vs. norm closure -/

/-- Norm convergence to `0` in `StrongDual ℝ X` implies weak-star convergence to `0` in
`WeakDual ℝ X`. -/
private theorem tendsto_toWeakDual_zero_of_tendsto_zero
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {u : ℕ → StrongDual ℝ X} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n ↦ StrongDual.toWeakDual (u n)) atTop (𝓝 0) := by
  have h0 := NormedSpace.Dual.toWeakDual_continuous.tendsto (0 : StrongDual ℝ X)
  rw [map_zero] at h0
  exact h0.comp hu

/-- If `X` is a real normed space with property `ℰ'` and `C` is a convex subset of the closed unit
ball of `StrongDual ℝ X` whose weak-star sequential closure equals its operator-norm closure,
then the weak-star closure of `C` also equals its operator-norm closure. -/
theorem weakStarClosure_eq_normClosure_of_seqClosure_eq
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hE' : HasPropertyEPrime X) {C : Set (StrongDual ℝ X)}
    (hC_ball : ∀ f ∈ C, ‖f‖ ≤ 1) (hC_conv : Convex ℝ C)
    (hseq : seqClosure (StrongDual.toWeakDual '' C) = StrongDual.toWeakDual '' closure C) :
    closure (StrongDual.toWeakDual '' C) = StrongDual.toWeakDual '' closure C := by
  let Cw : Set (WeakDual ℝ X) := StrongDual.toWeakDual '' C
  let S : Set (WeakDual ℝ X) := seqClosure Cw
  have hCw_ball : Cw ⊆ dualUnitBall X := by
    rintro _ ⟨f, hf, rfl⟩
    exact strongDual_toWeakDual_mem_dualUnitBall_iff.mpr (hC_ball f hf)
  have hS_sub : S ⊆ dualUnitBall X := seqClosure_subset_dualUnitBall hCw_ball
  have hS_conv : Convex ℝ S :=
    convex_seqClosure (hC_conv.linear_image StrongDual.toWeakDual.toLinearMap)
  change closure Cw = StrongDual.toWeakDual '' closure C
  rw [← hseq]
  by_contra hne
  have hnot_closed : ¬ IsClosed S := by
    intro hcl
    exact hne (Subset.antisymm (closure_minimal subset_seqClosure hcl) seqClosure_subset_closure)
  have hnot_seqClosed : ¬ IsSeqClosed S := fun hsc ↦
    hnot_closed (hasPropertyEPrime_iff.mp hE' S hS_sub hS_conv hsc)
  have hex : ∃ (x : ℕ → WeakDual ℝ X) (xStar : WeakDual ℝ X),
      (∀ n, x n ∈ S) ∧ Tendsto x atTop (𝓝 xStar) ∧ xStar ∉ S := by
    by_contra! hall
    exact hnot_seqClosed fun x xStar hx hlim ↦ hall x xStar hx hlim
  obtain ⟨x, xStar, hxS, hxlim, hxStar_not⟩ := hex
  have hf_cl : ∀ n, WeakDual.toStrongDual (x n) ∈ closure C := by
    intro n
    have hmem : x n ∈ StrongDual.toWeakDual '' closure C := hseq ▸ hxS n
    rcases hmem with ⟨f, hf, hfx⟩
    rw [← hfx]
    simpa using hf
  have hex_y : ∀ n : ℕ, ∃ y ∈ C, ‖y - WeakDual.toStrongDual (x n)‖ < (1 / 2 : ℝ) ^ n := by
    intro n
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    obtain ⟨y, hyC, hdist⟩ := Metric.mem_closure_iff.mp (hf_cl n) ((1 / 2 : ℝ) ^ n) hpos
    refine ⟨y, hyC, ?_⟩
    simpa [dist_eq_norm'] using hdist
  choose y hyC hy_norm using hex_y
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by positivity) (by norm_num)
  have hdiff_norm : Tendsto (fun n ↦ ‖y n - WeakDual.toStrongDual (x n)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hy_norm n).le) hpow
  have hdiff_weak :
      Tendsto (fun n ↦ StrongDual.toWeakDual (y n - WeakDual.toStrongDual (x n))) atTop (𝓝 0) :=
    tendsto_toWeakDual_zero_of_tendsto_zero (tendsto_zero_iff_norm_tendsto_zero.mpr hdiff_norm)
  have hy_lim : Tendsto (fun n ↦ StrongDual.toWeakDual (y n)) atTop (𝓝 xStar) := by
    have hsum := hxlim.add hdiff_weak
    rw [add_zero] at hsum
    refine hsum.congr fun n ↦ ?_
    simp [map_sub]
  exact hxStar_not ⟨fun n ↦ StrongDual.toWeakDual (y n),
    fun n ↦ mem_image_of_mem _ (hyC n), hy_lim⟩

/-! ### Weak-star metrizability of norm-separable closed subsets of `B_{X*}` -/

/-- For every continuous linear functional `g : StrongDual ℝ X`, there exists a vector `v` in
the closed unit ball of `X` satisfying `‖g‖ / 2 ≤ g v`. -/
private theorem exists_norm_le_one_half_norm_le_apply
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (g : StrongDual ℝ X) :
    ∃ v : X, ‖v‖ ≤ 1 ∧ ‖g‖ / 2 ≤ g v := by
  by_cases hg : g = 0
  · subst hg
    exact ⟨0, by simp, by simp⟩
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    obtain ⟨w, hw_norm, hw_gt⟩ :=
      ContinuousLinearMap.exists_lt_apply_of_lt_opNorm g (half_lt_self hg_pos)
    rw [Real.norm_eq_abs] at hw_gt
    rcases le_or_gt 0 (g w) with hnonneg | hneg
    · refine ⟨w, hw_norm.le, ?_⟩
      rw [abs_of_nonneg hnonneg] at hw_gt
      exact hw_gt.le
    · refine ⟨-w, by simpa using hw_norm.le, ?_⟩
      rw [abs_of_neg hneg] at hw_gt
      simpa using hw_gt.le

/-- Every operator-norm separable, weak-star closed subset `A` of `dualUnitBall X` is metrizable
in the weak-star subspace topology. -/
theorem metrizableSpace_of_isSeparable_isClosed_dualUnitBall
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Set (WeakDual ℝ X)} (hA_sub : A ⊆ dualUnitBall X)
    (hA_sep : TopologicalSpace.IsSeparable (WeakDual.toStrongDual '' A))
    (hA_closed : IsClosed A) :
    TopologicalSpace.MetrizableSpace ↥A := by
  rcases A.eq_empty_or_nonempty with rfl | hA_ne
  · have : DiscreteTopology ↥(∅ : Set (WeakDual ℝ X)) := inferInstance
    infer_instance
  · obtain ⟨D, _, hD_count, hA_cl⟩ := hA_sep.exists_countable_dense_subset
    have hD_ne : D.Nonempty := by
      rcases hA_ne with ⟨a₀, ha₀⟩
      have hmem : WeakDual.toStrongDual a₀ ∈ closure D := hA_cl (mem_image_of_mem _ ha₀)
      by_contra hD_empty
      rw [not_nonempty_iff_eq_empty.mp hD_empty, closure_empty] at hmem
      exact hmem
    obtain ⟨d, rfl⟩ := hD_count.exists_eq_range hD_ne
    choose v hv_norm hv_sep using fun (i j : ℕ) ↦
      exists_norm_le_one_half_norm_le_apply (d i - d j)
    let Φ : ↥A → (ℕ × ℕ → ℝ) := fun a p ↦ (a.1 : WeakDual ℝ X) (v p.1 p.2)
    have hΦ_cont : Continuous Φ :=
      continuous_pi fun p ↦ (WeakDual.eval_continuous (v p.1 p.2)).comp continuous_subtype_val
    have hΦ_inj : Function.Injective Φ := by
      intro a b hab
      by_contra hne
      have hab_val : (a : WeakDual ℝ X) ≠ (b : WeakDual ℝ X) := Subtype.coe_injective.ne hne
      let fx : StrongDual ℝ X := WeakDual.toStrongDual a.1
      let fy : StrongDual ℝ X := WeakDual.toStrongDual b.1
      have hf_ne : fx ≠ fy := WeakDual.toStrongDual.injective.ne hab_val
      let δ : ℝ := ‖fx - fy‖
      have hδ_pos : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr hf_ne)
      obtain ⟨_, ⟨i, rfl⟩, hdi⟩ :=
        Metric.mem_closure_iff.mp (hA_cl (mem_image_of_mem _ a.2)) (δ / 8) (by positivity)
      obtain ⟨_, ⟨j, rfl⟩, hdj⟩ :=
        Metric.mem_closure_iff.mp (hA_cl (mem_image_of_mem _ b.2)) (δ / 8) (by positivity)
      rw [dist_eq_norm] at hdi hdj
      have hdij_gt : 3 * δ / 4 < ‖d i - d j‖ := by
        have heq_tri : fx - fy = (fx - d i) + (d i - d j) + (d j - fy) := by abel
        have htri : δ ≤ ‖fx - d i‖ + ‖d i - d j‖ + ‖d j - fy‖ := by
          dsimp only [δ]
          rw [heq_tri]
          refine (norm_add_le _ _).trans ?_
          linarith [norm_add_le (fx - d i) (d i - d j)]
        rw [norm_sub_rev (d j) fy] at htri
        linarith
      have heval_le : ∀ (g : StrongDual ℝ X), |g (v i j)| ≤ ‖g‖ := fun g ↦ by
        calc
          |g (v i j)| = ‖g (v i j)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖g‖ * ‖v i j‖ := ContinuousLinearMap.le_opNorm g (v i j)
          _ ≤ ‖g‖ * 1 := mul_le_mul_of_nonneg_left (hv_norm i j) (norm_nonneg _)
          _ = ‖g‖ := mul_one _
      have hx_lo : d i (v i j) - δ / 8 < fx (v i j) := by
        have h1 := (abs_le.mp (heval_le (fx - d i))).1
        simp only [sub_apply] at h1
        linarith
      have hy_hi : fy (v i j) < d j (v i j) + δ / 8 := by
        have h2 := (abs_le.mp (heval_le (fy - d j))).2
        simp only [sub_apply] at h2
        linarith
      have hsep := hv_sep i j
      simp only [sub_apply] at hsep
      have heval_eq : fx (v i j) = fy (v i j) := congr_fun hab (i, j)
      linarith
    have hA_cpt : IsCompact A := (isCompact_dualUnitBall X).of_isClosed_subset hA_closed hA_sub
    have : CompactSpace ↥A := isCompact_iff_compactSpace.mp hA_cpt
    exact (hΦ_cont.isClosedEmbedding hΦ_inj).isEmbedding.metrizableSpace

/-- Continuity of a finite sum of continuous maps into a topological additive monoid. -/
private theorem continuous_sum {α ι E : Type*} [TopologicalSpace α] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i t hit ih =>
    have h1 : Continuous (fun a ↦ f i a) := hf i (Finset.mem_insert_self i t)
    have h2 : Continuous (fun a ↦ ∑ j ∈ t, f j a) :=
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hadd : Continuous (fun a ↦ f i a + ∑ j ∈ t, f j a) := h1.add h2
    simpa only [Finset.sum_insert hit] using hadd

/-- The convex hull of the range of any sequence in a real seminormed space is separable. -/
private theorem isSeparable_convexHull_range
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (x : ℕ → E) :
    TopologicalSpace.IsSeparable (convexHull ℝ (Set.range x)) := by
  let g : (F : Finset ℕ) → (↥F → ℝ) → E := fun F w ↦ ∑ i : ↥F, w i • x i.1
  have hg_cont : ∀ F : Finset ℕ, Continuous (g F) := fun F ↦
    continuous_sum Finset.univ fun i _ ↦ (continuous_apply i).smul continuous_const
  have hunion_sep : TopologicalSpace.IsSeparable (⋃ F : Finset ℕ, Set.range (g F)) :=
    TopologicalSpace.IsSeparable.iUnion fun F ↦ TopologicalSpace.isSeparable_range (hg_cont F)
  refine hunion_sep.mono ?_
  rw [convexHull_range_eq_exists_affineCombination]
  rintro y ⟨F, w, _, hw1, rfl⟩
  rw [Finset.affineCombination_eq_linear_combination F x w hw1]
  refine mem_iUnion.mpr ⟨F, fun i : ↥F ↦ w i.1, ?_⟩
  simpa [g] using (Finset.sum_coe_sort F fun k ↦ w k • x k)

/-- If `X` has property `ℰ'`, `x : ℕ → StrongDual ℝ X` lies in the closed unit ball, and the
weak-star sequential closure of `convexHull ℝ (Set.range x)` equals its operator-norm closure,
then `x` admits a weak-star convergent subsequence (and therefore a weak-star convergent convex
block subsequence). -/
theorem exists_subseq_tendsto_of_seqClosure_eq_normClosure
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hE' : HasPropertyEPrime X) {x : ℕ → StrongDual ℝ X} (hx : ∀ n, ‖x n‖ ≤ 1)
    (hcase : seqClosure (StrongDual.toWeakDual '' convexHull ℝ (Set.range x)) =
      StrongDual.toWeakDual '' closure (convexHull ℝ (Set.range x))) :
    ∃ (y : ℕ → StrongDual ℝ X) (z : WeakDual ℝ X),
      IsConvexBlockSubsequence x y ∧
        Tendsto (fun k ↦ StrongDual.toWeakDual (y k)) atTop (𝓝 z) := by
  let C : Set (StrongDual ℝ X) := convexHull ℝ (Set.range x)
  let Cw : Set (WeakDual ℝ X) := StrongDual.toWeakDual '' C
  have hC_conv : Convex ℝ C := convex_convexHull ℝ (Set.range x)
  have hC_ball : ∀ f ∈ C, ‖f‖ ≤ 1 := by
    have hsub : C ⊆ Metric.closedBall (0 : StrongDual ℝ X) 1 := by
      refine convexHull_min ?_ (convex_closedBall (0 : StrongDual ℝ X) 1)
      rintro _ ⟨n, rfl⟩
      simpa using hx n
    intro f hf
    simpa using hsub hf
  have hCw_ball : Cw ⊆ dualUnitBall X := by
    rintro _ ⟨f, hf, rfl⟩
    exact strongDual_toWeakDual_mem_dualUnitBall_iff.mpr (hC_ball f hf)
  have hcl_eq : closure Cw = StrongDual.toWeakDual '' closure C :=
    weakStarClosure_eq_normClosure_of_seqClosure_eq hE' hC_ball hC_conv hcase
  have himg_eq : WeakDual.toStrongDual '' closure Cw = closure C := by
    rw [hcl_eq, ← Set.image_comp]
    have hid : WeakDual.toStrongDual ∘ StrongDual.toWeakDual = (id : StrongDual ℝ X → _) := by
      ext f v
      rfl
    rw [hid, Set.image_id]
  have hsep : TopologicalSpace.IsSeparable (WeakDual.toStrongDual '' closure Cw) := by
    rw [himg_eq]
    exact (isSeparable_convexHull_range x).closure
  have hcl_sub : closure Cw ⊆ dualUnitBall X :=
    closure_minimal hCw_ball (isClosed_dualUnitBall X)
  have _ : TopologicalSpace.MetrizableSpace ↥(closure Cw) :=
    metrizableSpace_of_isSeparable_isClosed_dualUnitBall hcl_sub hsep isClosed_closure
  have _ : CompactSpace ↥(closure Cw) :=
    isCompact_iff_compactSpace.mp
      ((isCompact_dualUnitBall X).of_isClosed_subset isClosed_closure hcl_sub)
  let u : ℕ → ↥(closure Cw) := fun n ↦
    ⟨StrongDual.toWeakDual (x n),
      subset_closure (mem_image_of_mem _ (subset_convexHull ℝ (Set.range x) ⟨n, rfl⟩))⟩
  obtain ⟨z, φ, hφ, hlim⟩ := SeqCompactSpace.tendsto_subseq u
  exact ⟨x ∘ φ, (z : WeakDual ℝ X), isConvexBlockSubsequence_of_strictMono x hφ,
    (continuous_subtype_val.tendsto z).comp hlim⟩

end Papers.arxiv_2303_02122
