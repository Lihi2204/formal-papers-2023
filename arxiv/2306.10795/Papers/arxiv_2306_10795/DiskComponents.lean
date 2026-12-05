module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhajit Ghosh, "On the number of
   components of random polynomial lemniscates", arXiv:2306.10795,
   https://arxiv.org/abs/2306.10795, DOI: https://doi.org/10.1214/24-ejp1147. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10795.DiskLower
public import Papers.arxiv_2306_10795.DiskPairing

import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2306_10795.Concentration
import Papers.arxiv_2306_10795.DerivativeBounds
import Papers.arxiv_2306_10795.Moments
import Papers.arxiv_2306_10795.Potentials

/-!
# Disk Expectation Upper Bound and Expected Lemniscate Components on the Unit Disk

Formalization of the disk expectation upper bound `𝔼[C(\Lambda_n)] ≤ C₂ * √n` (`main.tex`,
lines 548–731) and Theorem 1.1 (`\label{component uniform on disk}`, `main.tex`, lines 248–253) for
random polynomials `randomRootPoly X n` whose roots are i.i.d. uniform on the open unit disk
(`TauCeti.Probability.circularLaw`).

## Main declarations

- **Theorem 1.1 (Upper bound)**:
  - `Papers.arxiv_2306_10795.disk_expectation_upper_bound`
- **Theorem 1.1**:
  - `Papers.arxiv_2306_10795.disk_expected_components_bounds`
  - `Papers.arxiv_2306_10795.disk_expected_components_bounds_of_one_le`
- **Non-vacuity witness**:
  - `Papers.arxiv_2306_10795.exists_disk_expected_components_witness`

## Source correspondence

- Disk expectation upper bound (`main.tex`, lines 548–731) —
  `Papers.arxiv_2306_10795.disk_expectation_upper_bound`.
- Theorem 1.1 (`\label{component uniform on disk}`, `main.tex`, lines 248–253) —
  `Papers.arxiv_2306_10795.disk_expected_components_bounds`,
  `Papers.arxiv_2306_10795.disk_expected_components_bounds_of_one_le`,
  `Papers.arxiv_2306_10795.exists_disk_expected_components_witness`.
-/

public section

open Complex Filter MeasureTheory Metric Polynomial ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2306_10795

noncomputable section

/-! ### 1. Borel measurability of the good-root coordinate event on `Fin n → ℂ` -/

private lemma continuous_sum_finset {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommMonoid Y] [ContinuousAdd Y] {ι : Type*} (s : Finset ι)
    {f : ι → X → Y} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_finset {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CommMonoid Y] [ContinuousMul Y] {ι : Type*} (s : Finset ι)
    {f : ι → X → Y} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isClosed_exists_mem_compact_eq_zero {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {K : Set Y} (hK : IsCompact K) {F : X × Y → ℝ} (hF : Continuous F) :
    IsClosed {x : X | ∃ y ∈ K, F (x, y) = 0} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and] at hx
  have hopen : IsOpen {p : X × Y | F p ≠ 0} := isOpen_ne_fun hF continuous_const
  have hsub : ({x} : Set X) ×ˢ K ⊆ {p : X × Y | F p ≠ 0} := by
    rintro ⟨x', y⟩ ⟨hx', hy⟩
    rw [Set.mem_singleton_iff] at hx'
    subst hx'
    exact hx y hy
  obtain ⟨U, V, hU_open, _, hxU, hKV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hK hopen hsub
  refine ⟨U, fun x' hx'U ⟨y, hyK, hzero⟩ ↦ ?_, hU_open, hxU (Set.mem_singleton x)⟩
  exact hUV ⟨hx'U, hKV hyK⟩ hzero

private lemma continuous_norm_hasseDeriv_coord (n k : ℕ) :
    Continuous fun p : (Fin n → ℂ) × ℂ ↦
      ‖(Polynomial.hasseDeriv k
        (monicFromRoots n (fun j ↦ if hj : j < n then p.1 ⟨j, hj⟩ else 0))).eval p.2‖ := by
  have heq : (fun p : (Fin n → ℂ) × ℂ ↦
      ‖(Polynomial.hasseDeriv k
        (monicFromRoots n (fun j ↦ if hj : j < n then p.1 ⟨j, hj⟩ else 0))).eval p.2‖) =
      fun p : (Fin n → ℂ) × ℂ ↦
        ‖∑ t ∈ (Finset.range n).powersetCard k,
          ∏ j ∈ Finset.range n \ t, (p.2 - (if hj : j < n then p.1 ⟨j, hj⟩ else 0))‖ := by
    ext p
    rw [monicFromRoots_def, hasseDeriv_prod_sub_C_eval]
  rw [heq]
  refine Continuous.norm (continuous_sum_finset _ fun t _ ↦ continuous_prod_finset _ fun j _ ↦ ?_)
  refine continuous_snd.sub ?_
  by_cases hj : j < n <;> simp only [hj, ↓reduceDIte]
  · exact (continuous_apply (⟨j, hj⟩ : Fin n)).comp continuous_fst
  · exact continuous_const

private lemma measurableSet_existsUnique_criticalPoint_ball (n : ℕ) (r : ℝ) :
    MeasurableSet {z : Fin n → ℂ |
      ∃! ξ ∈ Metric.ball (if hn : 0 < n then z ⟨0, hn⟩ else 0) r,
        (monicFromRoots n (fun k ↦ if hk : k < n then z ⟨k, hk⟩ else 0)).derivative.IsRoot ξ} := by
  let poly : (Fin n → ℂ) → ℂ[X] :=
    fun z ↦ monicFromRoots n (fun k ↦ if hk : k < n then z ⟨k, hk⟩ else 0)
  let z₀ : (Fin n → ℂ) → ℂ := fun z ↦ if hn : 0 < n then z ⟨0, hn⟩ else 0
  have hz₀_cont : Continuous z₀ := by
    by_cases hn : 0 < n <;> simp only [z₀, hn, ↓reduceDIte]
    · exact continuous_apply _
    · exact continuous_const
  have hderiv_pair_cont : Continuous fun p : (Fin n → ℂ) × ℂ ↦
      ‖(poly p.1).derivative.eval p.2‖ := by
    simpa only [Polynomial.hasseDeriv_one'] using continuous_norm_hasseDeriv_coord n 1
  let E₁ : Set (Fin n → ℂ) := {z | ∃ ξ ∈ Metric.ball (z₀ z) r, (poly z).derivative.IsRoot ξ}
  let E₂ : Set (Fin n → ℂ) := {z | ∃ ξ₁ ∈ Metric.ball (z₀ z) r, ∃ ξ₂ ∈ Metric.ball (z₀ z) r,
    ξ₁ ≠ ξ₂ ∧ (poly z).derivative.IsRoot ξ₁ ∧ (poly z).derivative.IsRoot ξ₂}
  have hE₁_eq : E₁ = ⋃ m : ℕ, ⋃ (_ : 1 / ((m : ℝ) + 1) < r),
      {z : Fin n → ℂ | ∃ u ∈ Metric.closedBall (0 : ℂ) (r - 1 / ((m : ℝ) + 1)),
        ‖(poly z).derivative.eval (z₀ z + u)‖ = 0} := by
    ext z
    simp only [E₁, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨ξ, hξ_ball, hξ_root⟩
      rw [Metric.mem_ball, dist_eq_norm] at hξ_ball
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hξ_ball)
      refine ⟨m, by linarith [norm_nonneg (ξ - z₀ z)], ξ - z₀ z, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        linarith
      · rw [add_sub_cancel, Polynomial.IsRoot.def.mp hξ_root, norm_zero]
    · rintro ⟨m, _, u, hu_cb, hu_zero⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hu_cb
      have hm_pos : 0 < 1 / ((m : ℝ) + 1) := by positivity
      refine ⟨z₀ z + u, ?_, norm_eq_zero.mp hu_zero⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      linarith
  have hE₁_meas : MeasurableSet E₁ := by
    rw [hE₁_eq]
    refine MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦ ?_
    refine (isClosed_exists_mem_compact_eq_zero
      (isCompact_closedBall (0 : ℂ) (r - 1 / ((m : ℝ) + 1)))
      (F := fun q : (Fin n → ℂ) × ℂ ↦ ‖(poly q.1).derivative.eval (z₀ q.1 + q.2)‖)
      ?_).measurableSet
    exact hderiv_pair_cont.comp (continuous_fst.prodMk ((hz₀_cont.comp continuous_fst).add
      continuous_snd))
  let K₂ : ℕ → Set (ℂ × ℂ) := fun m ↦
    (Metric.closedBall (0 : ℂ) (r - 1 / ((m : ℝ) + 1)) ×ˢ
      Metric.closedBall (0 : ℂ) (r - 1 / ((m : ℝ) + 1))) ∩
      {p : ℂ × ℂ | 1 / ((m : ℝ) + 1) ≤ ‖p.1 - p.2‖}
  have hK₂_compact : ∀ m : ℕ, IsCompact (K₂ m) := fun m ↦
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
      (isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm)
  have hE₂_eq : E₂ = ⋃ m : ℕ, ⋃ (_ : 1 / ((m : ℝ) + 1) < r),
      {z : Fin n → ℂ | ∃ p ∈ K₂ m,
        ‖(poly z).derivative.eval (z₀ z + p.1)‖ +
          ‖(poly z).derivative.eval (z₀ z + p.2)‖ = 0} := by
    ext z
    simp only [E₂, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨ξ₁, hξ₁_b, ξ₂, hξ₂_b, hne, hξ₁_r, hξ₂_r⟩
      rw [Metric.mem_ball, dist_eq_norm] at hξ₁_b hξ₂_b
      let u₁ : ℂ := ξ₁ - z₀ z
      let u₂ : ℂ := ξ₂ - z₀ z
      have hu_diff : 0 < ‖u₁ - u₂‖ := by
        have hsub_eq : u₁ - u₂ = ξ₁ - ξ₂ := by dsimp only [u₁, u₂]; ring
        rw [hsub_eq]
        exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hε_pos : 0 < min (min (r - ‖u₁‖) (r - ‖u₂‖)) ‖u₁ - u₂‖ :=
        lt_min (lt_min (sub_pos.mpr hξ₁_b) (sub_pos.mpr hξ₂_b)) hu_diff
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε_pos
      have hm1 : 1 / ((m : ℝ) + 1) < r - ‖u₁‖ :=
        hm.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hm2 : 1 / ((m : ℝ) + 1) < r - ‖u₂‖ :=
        hm.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hm3 : 1 / ((m : ℝ) + 1) < ‖u₁ - u₂‖ := hm.trans_le (min_le_right _ _)
      refine ⟨m, by linarith [norm_nonneg u₁], (u₁, u₂), ?_, ?_⟩
      · refine ⟨⟨?_, ?_⟩, hm3.le⟩ <;> rw [Metric.mem_closedBall, dist_zero_right] <;> linarith
      · dsimp only [u₁, u₂]
        rw [add_sub_cancel, add_sub_cancel, Polynomial.IsRoot.def.mp hξ₁_r,
          Polynomial.IsRoot.def.mp hξ₂_r, norm_zero, add_zero]
    · rintro ⟨m, _, ⟨u₁, u₂⟩, ⟨⟨hu₁_cb, hu₂_cb⟩, hsep⟩, hsum_zero⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hu₁_cb hu₂_cb
      have hm_pos : 0 < 1 / ((m : ℝ) + 1) := by positivity
      have hn1_zero : ‖(poly z).derivative.eval (z₀ z + u₁)‖ = 0 :=
        le_antisymm (by linarith [norm_nonneg ((poly z).derivative.eval (z₀ z + u₂))])
          (norm_nonneg _)
      have hn2_zero : ‖(poly z).derivative.eval (z₀ z + u₂)‖ = 0 :=
        le_antisymm (by linarith [norm_nonneg ((poly z).derivative.eval (z₀ z + u₁))])
          (norm_nonneg _)
      refine ⟨z₀ z + u₁, ?_, z₀ z + u₂, ?_, ?_, norm_eq_zero.mp hn1_zero, norm_eq_zero.mp hn2_zero⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
      · intro heq
        have hu_eq : u₁ = u₂ := add_left_cancel heq
        change 1 / ((m : ℝ) + 1) ≤ ‖u₁ - u₂‖ at hsep
        rw [hu_eq, sub_self, norm_zero] at hsep
        linarith
  have hE₂_meas : MeasurableSet E₂ := by
    rw [hE₂_eq]
    refine MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦ ?_
    refine (isClosed_exists_mem_compact_eq_zero (hK₂_compact m)
      (F := fun q : (Fin n → ℂ) × (ℂ × ℂ) ↦
        ‖(poly q.1).derivative.eval (z₀ q.1 + q.2.1)‖ +
          ‖(poly q.1).derivative.eval (z₀ q.1 + q.2.2)‖) ?_).measurableSet
    have hc1 : Continuous fun q : (Fin n → ℂ) × (ℂ × ℂ) ↦
        ‖(poly q.1).derivative.eval (z₀ q.1 + q.2.1)‖ :=
      hderiv_pair_cont.comp (continuous_fst.prodMk
        ((hz₀_cont.comp continuous_fst).add (continuous_fst.comp continuous_snd)))
    have hc2 : Continuous fun q : (Fin n → ℂ) × (ℂ × ℂ) ↦
        ‖(poly q.1).derivative.eval (z₀ q.1 + q.2.2)‖ :=
      hderiv_pair_cont.comp (continuous_fst.prodMk
        ((hz₀_cont.comp continuous_fst).add (continuous_snd.comp continuous_snd)))
    exact hc1.add hc2
  have heq_uniq : {z : Fin n → ℂ | ∃! ξ ∈ Metric.ball (z₀ z) r, (poly z).derivative.IsRoot ξ} =
      E₁ ∩ E₂ᶜ := by
    ext z
    simp only [E₁, E₂, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ξ, ⟨hξb, hξr⟩, huniq⟩
      refine ⟨⟨ξ, hξb, hξr⟩, ?_⟩
      rintro ⟨ξ₁, hξ₁b, ξ₂, hξ₂b, hne, hξ₁r, hξ₂r⟩
      exact hne ((huniq ξ₁ ⟨hξ₁b, hξ₁r⟩).trans (huniq ξ₂ ⟨hξ₂b, hξ₂r⟩).symm)
    · rintro ⟨⟨ξ, hξb, hξr⟩, hno2⟩
      refine ⟨ξ, ⟨hξb, hξr⟩, fun η ⟨hηb, hηr⟩ ↦ ?_⟩
      by_contra hne
      exact hno2 ⟨η, hηb, ξ, hξb, hne, hηr, hξr⟩
  rw [heq_uniq]
  exact hE₁_meas.inter hE₂_meas.compl

/-! ### 2. Deterministic good-root criterion on `Fin n → ℂ` -/

private def goodDiskUpperAtZero (n : ℕ) (r C_inv : ℝ) (z : Fin n → ℂ) : Prop :=
  ‖(monicFromRoots n (fun k ↦ if hk : k < n then z ⟨k, hk⟩ else 0)).derivative.eval
      (if hn : 0 < n then z ⟨0, hn⟩ else 0)‖ ≤ Real.exp (-√(n : ℝ) / 2) ∧
    (∀ k ∈ Finset.Icc 2 n,
      ‖(Polynomial.hasseDeriv k
        (monicFromRoots n (fun k ↦ if hk : k < n then z ⟨k, hk⟩ else 0))).eval
          (if hn : 0 < n then z ⟨0, hn⟩ else 0)‖ ≤
        (n : ℝ) ^ 2 * (Nat.choose (n - 1) (k - 1) : ℝ) * C_inv ^ (k - 1) *
          ‖(monicFromRoots n (fun k ↦ if hk : k < n then z ⟨k, hk⟩ else 0)).derivative.eval
            (if hn : 0 < n then z ⟨0, hn⟩ else 0)‖) ∧
    (∀ j : Fin n, j.1 ≠ 0 → 3 * r < ‖(if hn : 0 < n then z ⟨0, hn⟩ else 0) - z j‖) ∧
    ∃! ξ ∈ Metric.ball (if hn : 0 < n then z ⟨0, hn⟩ else 0) r,
      (monicFromRoots n (fun k ↦ if hk : k < n then z ⟨k, hk⟩ else 0)).derivative.IsRoot ξ

private lemma measurableSet_goodDiskUpperAtZero (n : ℕ) (r C_inv : ℝ) :
    MeasurableSet {z : Fin n → ℂ | goodDiskUpperAtZero n r C_inv z} := by
  let poly : (Fin n → ℂ) → ℂ[X] :=
    fun z ↦ monicFromRoots n (fun k ↦ if hk : k < n then z ⟨k, hk⟩ else 0)
  let z₀ : (Fin n → ℂ) → ℂ := fun z ↦ if hn : 0 < n then z ⟨0, hn⟩ else 0
  have hz₀_cont : Continuous z₀ := by
    by_cases hn : 0 < n <;> simp only [z₀, hn, ↓reduceDIte]
    · exact continuous_apply _
    · exact continuous_const
  have hpoly_cont : ∀ k : ℕ,
      Continuous fun z : Fin n → ℂ ↦ ‖(Polynomial.hasseDeriv k (poly z)).eval (z₀ z)‖ := fun k ↦
    (continuous_norm_hasseDeriv_coord n k).comp (continuous_id.prodMk hz₀_cont)
  have hderiv_cont : Continuous fun z : Fin n → ℂ ↦ ‖(poly z).derivative.eval (z₀ z)‖ := by
    simpa only [Polynomial.hasseDeriv_one'] using hpoly_cont 1
  have h1 : MeasurableSet {z : Fin n → ℂ |
      ‖(poly z).derivative.eval (z₀ z)‖ ≤ Real.exp (-√(n : ℝ) / 2)} :=
    (isClosed_Iic.preimage hderiv_cont).measurableSet
  have h2 : MeasurableSet {z : Fin n → ℂ | ∀ k ∈ Finset.Icc 2 n,
      ‖(Polynomial.hasseDeriv k (poly z)).eval (z₀ z)‖ ≤
        (n : ℝ) ^ 2 * (Nat.choose (n - 1) (k - 1) : ℝ) * C_inv ^ (k - 1) *
          ‖(poly z).derivative.eval (z₀ z)‖} := by
    rw [show {z : Fin n → ℂ | ∀ k ∈ Finset.Icc 2 n,
        ‖(Polynomial.hasseDeriv k (poly z)).eval (z₀ z)‖ ≤
          (n : ℝ) ^ 2 * (Nat.choose (n - 1) (k - 1) : ℝ) * C_inv ^ (k - 1) *
            ‖(poly z).derivative.eval (z₀ z)‖} =
        ⋂ k : ℕ, ⋂ (_ : k ∈ Finset.Icc 2 n), {z : Fin n → ℂ |
          ‖(Polynomial.hasseDeriv k (poly z)).eval (z₀ z)‖ -
            (n : ℝ) ^ 2 * (Nat.choose (n - 1) (k - 1) : ℝ) * C_inv ^ (k - 1) *
              ‖(poly z).derivative.eval (z₀ z)‖ ≤ 0} by
      ext z; simp]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact (isClosed_Iic.preimage
      ((hpoly_cont k).sub (continuous_const.mul hderiv_cont))).measurableSet
  have h3 : MeasurableSet {z : Fin n → ℂ | ∀ j : Fin n, j.1 ≠ 0 → 3 * r < ‖z₀ z - z j‖} := by
    rw [show {z : Fin n → ℂ | ∀ j : Fin n, j.1 ≠ 0 → 3 * r < ‖z₀ z - z j‖} =
        ⋂ j : Fin n, ⋂ (_ : j.1 ≠ 0), {z : Fin n → ℂ | 3 * r < ‖z₀ z - z j‖} by
      ext z; simp]
    refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact (isOpen_Ioi.preimage (hz₀_cont.sub (continuous_apply j)).norm).measurableSet
  have h4 : MeasurableSet {z : Fin n → ℂ |
      ∃! ξ ∈ Metric.ball (z₀ z) r, (poly z).derivative.IsRoot ξ} :=
    measurableSet_existsUnique_criticalPoint_ball n r
  have heq : {z : Fin n → ℂ | goodDiskUpperAtZero n r C_inv z} =
      {z | ‖(poly z).derivative.eval (z₀ z)‖ ≤ Real.exp (-√(n : ℝ) / 2)} ∩
        {z | ∀ k ∈ Finset.Icc 2 n,
          ‖(Polynomial.hasseDeriv k (poly z)).eval (z₀ z)‖ ≤
            (n : ℝ) ^ 2 * (Nat.choose (n - 1) (k - 1) : ℝ) * C_inv ^ (k - 1) *
              ‖(poly z).derivative.eval (z₀ z)‖} ∩
        {z | ∀ j : Fin n, j.1 ≠ 0 → 3 * r < ‖z₀ z - z j‖} ∩
        {z | ∃! ξ ∈ Metric.ball (z₀ z) r, (poly z).derivative.IsRoot ξ} := by
    ext z; simp [goodDiskUpperAtZero, poly, z₀, and_assoc]
  rw [heq]
  exact ((h1.inter h2).inter h3).inter h4

private lemma taylor_upper_sum_lt_one {C_inv : ℝ} (hC_nn : 0 ≤ C_inv) {n : ℕ} (hn1 : 1 ≤ n)
    (hn_large : (2 * (8 + C_inv) + 1) ^ 4 ≤ (n : ℝ)) {d : ℝ} (hd_pos : 0 < d)
    (hd_le : d ≤ Real.exp (-√(n : ℝ) / 2)) {a : ℕ → ℝ}
    (ha_nn : ∀ k ∈ Finset.Icc 2 n, 0 ≤ a k)
    (ha : ∀ k ∈ Finset.Icc 2 n,
      a k ≤ (n : ℝ) ^ 2 * (Nat.choose (n - 1) (k - 1) : ℝ) * C_inv ^ (k - 1) * d) :
    let r : ℝ := (n : ℝ) ^ (-(3 / 4 : ℝ))
    d * r * (1 + ∑ k ∈ Finset.Icc 2 n, a k * r ^ (k - 1) / d) < 1 := by
  intro r
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hn_pos _
  have hr_le1 : r ≤ 1 := by
    dsimp only [r]
    rw [Real.rpow_neg hn_pos.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hn_ge1 (by norm_num))
  let t : ℝ := (n : ℝ) ^ (1 / 4 : ℝ)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hn_pos _
  have ht_ge : 2 * (8 + C_inv) + 1 ≤ t := by
    have hb_nn : 0 ≤ 2 * (8 + C_inv) + 1 := by positivity
    have hpow4 : ((2 * (8 + C_inv) + 1) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 2 * (8 + C_inv) + 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb_nn]
      norm_num
    exact hpow4.symm.trans_le (Real.rpow_le_rpow (by positivity) hn_large (by norm_num))
  have ht_pow4 : t ^ (4 : ℕ) = (n : ℝ) := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hsqrt_eq : √(n : ℝ) = t ^ 2 := by
    rw [← ht_pow4, show t ^ (4 : ℕ) = (t ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hn_sq_le_exp : (n : ℝ) ^ 2 ≤ Real.exp (8 * t) := by
    have hn_sq : (n : ℝ) ^ 2 = t ^ (8 : ℕ) := by rw [← ht_pow4]; ring
    have ht_exp : t ^ (8 : ℕ) = Real.exp (8 * Real.log t) := by
      conv_lhs => rw [← Real.exp_log ht_pos]
      rw [← Real.exp_nat_mul, Nat.cast_ofNat]
    have hlog_le : Real.log t ≤ t := (Real.log_le_sub_one_of_pos ht_pos).trans (by linarith)
    rw [hn_sq, ht_exp]
    exact Real.exp_le_exp.mpr (by linarith)
  let x : ℝ := C_inv * r
  have hx_nn : 0 ≤ x := by positivity
  have hterm_le : ∀ k ∈ Finset.Icc 2 n,
      a k * r ^ (k - 1) / d ≤ (n : ℝ) ^ 2 * ((Nat.choose (n - 1) (k - 1) : ℝ) * x ^ (k - 1)) := by
    intro k hk
    have hdiv : a k * r ^ (k - 1) / d ≤
        ((n : ℝ) ^ 2 * (Nat.choose (n - 1) (k - 1) : ℝ) * C_inv ^ (k - 1) * d) * r ^ (k - 1) /
          d := by
      gcongr
      exact ha k hk
    refine hdiv.trans_eq ?_
    dsimp only [x]
    rw [mul_pow]
    field_simp [hd_pos.ne']
  have hbinom : 1 + ∑ k ∈ Finset.Icc 2 n, (Nat.choose (n - 1) (k - 1) : ℝ) * x ^ (k - 1) =
      (x + 1) ^ (n - 1) := by
    have himg : Finset.Icc 2 n = (Finset.Ico 1 n).image (fun m ↦ m + 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_Ico]
      refine ⟨fun ⟨hk2, hkn⟩ ↦ ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩, ?_⟩
      rintro ⟨m, ⟨hm1, hmn⟩, rfl⟩
      exact ⟨by omega, by omega⟩
    have hsum_ico : ∑ k ∈ Finset.Icc 2 n, (Nat.choose (n - 1) (k - 1) : ℝ) * x ^ (k - 1) =
        ∑ m ∈ Finset.Ico 1 n, (Nat.choose (n - 1) m : ℝ) * x ^ m := by
      rw [himg, Finset.sum_image (fun u _ v _ huv ↦ by omega)]
      simp
    have h0_mem : (0 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have hico_eq : Finset.Ico 1 n = (Finset.range n).erase 0 := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_erase, Finset.mem_range]; omega
    rw [hsum_ico, hico_eq]
    have h1_eq : (1 : ℝ) = (Nat.choose (n - 1) 0 : ℝ) * x ^ 0 := by simp
    conv_lhs => lhs; rw [h1_eq]
    rw [Finset.add_sum_erase (f := fun m ↦ (Nat.choose (n - 1) m : ℝ) * x ^ m) _ h0_mem,
      add_pow x 1 (n - 1), show n - 1 + 1 = n by omega]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [mul_comm]
  have hnx : (n : ℝ) * x = C_inv * t := by
    dsimp only [x, r, t]
    have hnr : (n : ℝ) * (n : ℝ) ^ (-(3 / 4 : ℝ)) = (n : ℝ) ^ (1 / 4 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]
      congr 1; norm_num
    calc (n : ℝ) * (C_inv * (n : ℝ) ^ (-(3 / 4 : ℝ)))
        = C_inv * ((n : ℝ) * (n : ℝ) ^ (-(3 / 4 : ℝ))) := by ring
      _ = C_inv * (n : ℝ) ^ (1 / 4 : ℝ) := by rw [hnr]
  have hsum_bound : 1 + ∑ k ∈ Finset.Icc 2 n, a k * r ^ (k - 1) / d ≤
      Real.exp ((8 + C_inv) * t) := by
    have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn_ge1
    calc 1 + ∑ k ∈ Finset.Icc 2 n, a k * r ^ (k - 1) / d
        ≤ 1 + ∑ k ∈ Finset.Icc 2 n,
            (n : ℝ) ^ 2 * ((Nat.choose (n - 1) (k - 1) : ℝ) * x ^ (k - 1)) := by
          gcongr with k hk; exact hterm_le k hk
      _ = 1 + (n : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 2 n,
            (Nat.choose (n - 1) (k - 1) : ℝ) * x ^ (k - 1) := by
          rw [Finset.mul_sum]
      _ ≤ (n : ℝ) ^ 2 * (1 + ∑ k ∈ Finset.Icc 2 n,
            (Nat.choose (n - 1) (k - 1) : ℝ) * x ^ (k - 1)) := by
          nlinarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.Icc 2 n) ↦
            (by positivity : 0 ≤ (Nat.choose (n - 1) (k - 1) : ℝ) * x ^ (k - 1))]
      _ = (n : ℝ) ^ 2 * (x + 1) ^ (n - 1) := by rw [hbinom]
      _ ≤ (n : ℝ) ^ 2 * (Real.exp x) ^ (n - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) _)
            (by positivity)
      _ = (n : ℝ) ^ 2 * Real.exp (((n - 1 : ℕ) : ℝ) * x) := by rw [← Real.exp_nat_mul]
      _ ≤ (n : ℝ) ^ 2 * Real.exp ((n : ℝ) * x) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (by rw [Nat.cast_sub hn1, Nat.cast_one]; linarith) hx_nn))
            (by positivity)
      _ = (n : ℝ) ^ 2 * Real.exp (C_inv * t) := by rw [hnx]
      _ ≤ Real.exp (8 * t) * Real.exp (C_inv * t) :=
          mul_le_mul_of_nonneg_right hn_sq_le_exp (Real.exp_nonneg _)
      _ = Real.exp ((8 + C_inv) * t) := by rw [← Real.exp_add]; ring_nf
  have hsum_nn : 0 ≤ 1 + ∑ k ∈ Finset.Icc 2 n, a k * r ^ (k - 1) / d :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun k hk ↦
      div_nonneg (mul_nonneg (ha_nn k hk) (pow_nonneg hr_pos.le _)) hd_pos.le)
  have hexp_neg : -t ^ 2 / 2 + (8 + C_inv) * t < 0 := by
    have hdiff : 0 < (t / 2 - (8 + C_inv)) * t := mul_pos (by linarith) ht_pos
    nlinarith
  calc d * r * (1 + ∑ k ∈ Finset.Icc 2 n, a k * r ^ (k - 1) / d)
      ≤ Real.exp (-t ^ 2 / 2) * 1 * Real.exp ((8 + C_inv) * t) := by
        have hdr : d * r ≤ Real.exp (-t ^ 2 / 2) * 1 := by
          rw [← hsqrt_eq]
          exact mul_le_mul hd_le hr_le1 hr_pos.le (Real.exp_nonneg _)
        exact mul_le_mul hdr hsum_bound hsum_nn (by positivity)
    _ = Real.exp (-t ^ 2 / 2 + (8 + C_inv) * t) := by rw [mul_one, ← Real.exp_add]
    _ < 1 := Real.exp_lt_one_iff.mpr hexp_neg

private lemma isGoodRootAt_of_goodDiskUpperAtZero {C_inv : ℝ} (hC_nn : 0 ≤ C_inv)
    {n : ℕ} (hn1 : 1 ≤ n) (hn_large : (2 * (8 + C_inv) + 1) ^ 4 ≤ (n : ℝ))
    {z_full : ℕ → ℂ} {i : ℕ} (hi : i < n)
    (hgood : goodDiskUpperAtZero n ((n : ℝ) ^ (-(3 / 4 : ℝ))) C_inv
      (fun k : Fin n ↦ z_full (Equiv.swap ⟨0, by omega⟩ ⟨i, hi⟩ k).1)) :
    (∀ j ∈ Finset.range n, j ≠ i → 3 * (n : ℝ) ^ (-(3 / 4 : ℝ)) < ‖z_full i - z_full j‖) ∧
      IsGoodRootAt (monicFromRoots n z_full) (z_full i) ((n : ℝ) ^ (-(3 / 4 : ℝ))) := by
  have hn0 : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  let r : ℝ := (n : ℝ) ^ (-(3 / 4 : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hn_pos _
  let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, hn0⟩ ⟨i, hi⟩
  let z' : ℕ → ℂ := fun k ↦ if hk : k < n then z_full (σ ⟨k, hk⟩).1 else 0
  have hz'0 : z' 0 = z_full i := by
    simp [z', hn0, σ, Equiv.swap_apply_left]
  have hpoly_eq : monicFromRoots n z' = monicFromRoots n z_full := by
    rw [monicFromRoots_def, monicFromRoots_def, ← Fin.prod_univ_eq_prod_range,
      ← Fin.prod_univ_eq_prod_range]
    have hl : (∏ k : Fin n, (Polynomial.X - Polynomial.C (z' k.1))) =
        ∏ k : Fin n, (Polynomial.X - Polynomial.C (z_full (σ k).1)) :=
      Finset.prod_congr rfl fun k _ ↦ by simp [z', k.2]
    exact hl.trans (Equiv.prod_comp σ fun k : Fin n ↦ Polynomial.X - Polynomial.C (z_full k.1))
  obtain ⟨hd_le, hhk, hsep_coord, huniq_crit⟩ := hgood
  have hzero_coord : (if hn : 0 < n then z_full (σ ⟨0, hn⟩).1 else 0) = z_full i := by
    simp [hn0, σ, Equiv.swap_apply_left]
  change ‖(monicFromRoots n z').derivative.eval
      (if hn : 0 < n then z_full (σ ⟨0, hn⟩).1 else 0)‖ ≤ Real.exp (-√(n : ℝ) / 2) at hd_le
  rw [hpoly_eq, hzero_coord] at hd_le
  have hhk_clean : ∀ k ∈ Finset.Icc 2 n,
      ‖(Polynomial.hasseDeriv k (monicFromRoots n z_full)).eval (z_full i)‖ ≤
        (n : ℝ) ^ 2 * (Nat.choose (n - 1) (k - 1) : ℝ) * C_inv ^ (k - 1) *
          ‖(monicFromRoots n z_full).derivative.eval (z_full i)‖ := by
    intro k hk
    have h := hhk k hk
    change ‖(Polynomial.hasseDeriv k (monicFromRoots n z')).eval
        (if hn : 0 < n then z_full (σ ⟨0, hn⟩).1 else 0)‖ ≤
      (n : ℝ) ^ 2 * (Nat.choose (n - 1) (k - 1) : ℝ) * C_inv ^ (k - 1) *
        ‖(monicFromRoots n z').derivative.eval
          (if hn : 0 < n then z_full (σ ⟨0, hn⟩).1 else 0)‖ at h
    rwa [hpoly_eq, hzero_coord] at h
  have hsep_all : ∀ j ∈ Finset.range n, j ≠ i → 3 * r < ‖z_full i - z_full j‖ := by
    intro j hj_mem hji
    have hj : j < n := Finset.mem_range.mp hj_mem
    let k : Fin n := σ ⟨j, hj⟩
    have hσk : σ k = ⟨j, hj⟩ := Equiv.swap_apply_self _ _ _
    have hk_ne0 : k.1 ≠ 0 := by
      intro hk0
      have hkeq : k = ⟨0, hn0⟩ := Fin.ext hk0
      have hjeq : (⟨j, hj⟩ : Fin n) = ⟨i, hi⟩ := by
        rw [← hσk, hkeq]
        exact Equiv.swap_apply_left _ _
      exact hji (congrArg Fin.val hjeq)
    have hs := hsep_coord k hk_ne0
    change 3 * r < ‖(if hn : 0 < n then z_full (σ ⟨0, hn⟩).1 else 0) - z_full (σ k).1‖ at hs
    rw [hzero_coord, hσk] at hs
    exact hs
  have hd_pos : 0 < ‖(monicFromRoots n z_full).derivative.eval (z_full i)‖ := by
    rw [← hpoly_eq, ← hz'0, derivative_monicFromRoots_eval_zero hn1 z', norm_prod]
    refine Finset.prod_pos fun m hm ↦ ?_
    obtain ⟨hm1, hm_lt⟩ := Finset.mem_Ico.mp hm
    have hzm : z' m = z_full (σ ⟨m, hm_lt⟩).1 := by simp [z', hm_lt]
    have hs := hsep_coord ⟨m, hm_lt⟩ (by simp; omega)
    change 3 * r <
      ‖(if hn : 0 < n then z_full (σ ⟨0, hn⟩).1 else 0) - z_full (σ ⟨m, hm_lt⟩).1‖ at hs
    rw [hzero_coord] at hs
    rw [hz'0, hzm]
    linarith
  have hroot : (monicFromRoots n z_full).IsRoot (z_full i) :=
    (isRoot_monicFromRoots_iff n z_full (z_full i)).mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  refine ⟨hsep_all, hroot, hr_pos, ?_, ?_, ?_⟩
  · refine ball_subset_lemniscate_one_of_taylor_lt_one hroot hr_pos hd_pos ?_
    rw [natDegree_monicFromRoots]
    exact taylor_upper_sum_lt_one hC_nn hn1 hn_large hd_pos hd_le (fun _ _ ↦ norm_nonneg _)
      hhk_clean
  · intro α hα_root hα_ball
    obtain ⟨j, hj_mem, rfl⟩ := (isRoot_monicFromRoots_iff n z_full α).mp hα_root
    by_contra hne
    have hji : j ≠ i := fun h ↦ hne (congrArg z_full h)
    have hgt := hsep_all j hj_mem hji
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hα_ball
    linarith
  · change ∃! ξ ∈ Metric.ball (if hn : 0 < n then z_full (σ ⟨0, hn⟩).1 else 0) r,
      (monicFromRoots n z').derivative.IsRoot ξ at huniq_crit
    rwa [hpoly_eq, hzero_coord] at huniq_crit

/-! ### 3. Disk expectation upper bound -/

private lemma cond_real_apply_of_nullMeasurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s t : Set Ω} (hs : NullMeasurableSet s P) :
    (P[|s]).real t = P.real (s ∩ t) / P.real s := by
  rw [ProbabilityTheory.cond, measureReal_ennreal_smul_apply, Measure.real,
    Measure.restrict_apply₀' hs, Set.inter_comm t s, ENNReal.toReal_inv, ← Measure.real,
    ← Measure.real, inv_mul_eq_div]

private lemma measureReal_compl_of_nullMeasurable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Set Ω} (hs : NullMeasurableSet s μ) :
    μ.real sᶜ = 1 - μ.real s := by
  have hsum := congrArg ENNReal.toReal (measure_add_measure_compl₀ hs)
  rw [measure_univ, ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
    ENNReal.toReal_one, ← Measure.real, ← Measure.real] at hsum
  linarith

/-- Disk expectation upper bound: for i.i.d. uniform roots in the open unit disk
(`TauCeti.Probability.circularLaw`), there exist absolute constants `C₂ > 0` and `N₂ : ℕ` such that
for all `n ≥ N₂`, the expected number of connected components of
`(randomRootPoly X n ω).lemniscate 1` is at most `C₂ * √n`. -/
theorem disk_expectation_upper_bound :
    ∃ C₂ > 0, ∃ N₂ : ℕ,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℕ → Ω → ℂ}, iIndepFun X P →
        (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) →
        P.map (X 0) = TauCeti.Probability.circularLaw →
        ∀ n ≥ N₂,
          ∫ ω, (Nat.card (ConnectedComponents ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ∂P ≤
            C₂ * √(n : ℝ) := by
  obtain ⟨C_deriv, hC_deriv_pos, N_deriv, hderiv_main⟩ :=
    cond_real_norm_derivative_le_exp_neg_half_sqrt
  obtain ⟨C_pair, hC_pair_pos, N_pair, hpair_main⟩ :=
    cond_real_existsUnique_criticalPoint_ball
  obtain ⟨C_inv, hC_inv_pos, hC_inv⟩ :=
    exists_integral_norm_sub_neg_rpow_circularLaw_le (p := 1) zero_le_one (by norm_num)
  let C_cond : ℝ := C_deriv + C_pair + 10
  have hC_cond_pos : 0 < C_cond := by positivity
  obtain ⟨N_tay, hN_tay⟩ := exists_nat_ge ((2 * (8 + C_inv) + 1) ^ 4)
  obtain ⟨N_prob, hN_prob⟩ := exists_nat_ge (C_cond ^ 2)
  let N₂ : ℕ := max (max 625 N_deriv) (max N_pair (max N_tay N_prob))
  refine ⟨11 + C_cond, by positivity, N₂, ?_⟩
  intro Ω _ P _ X hind hident hmap0 n hn
  have hn625 : 625 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn256 : 256 ≤ n := by omega
  have hn_deriv : N_deriv ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn_pair : N_pair ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn_tay : N_tay ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hn_prob : N_prob ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hn_large : (2 * (8 + C_inv) + 1) ^ 4 ≤ (n : ℝ) := hN_tay.trans (by exact_mod_cast hn_tay)
  have hX_aem : ∀ j : ℕ, AEMeasurable (X j) P := fun j ↦ (hident j).aemeasurable_fst
  have hmap_j : ∀ j : ℕ, P.map (X j) = TauCeti.Probability.circularLaw :=
    fun j ↦ (hident j).map_eq.trans hmap0
  let D_n : Set ℂ := diskUpperAnnulus n
  have hD_meas : MeasurableSet D_n := measurableSet_diskUpperAnnulus n
  have hD_null : NullMeasurableSet {ω | X 0 ω ∈ D_n} P := (hX_aem 0).nullMeasurable hD_meas
  have hD_bounds : 1 - 11 / √(n : ℝ) ≤ P.real {ω | X 0 ω ∈ D_n} ∧
      (5 / 16 : ℝ) ≤ P.real {ω | X 0 ω ∈ D_n} := by
    have hpre : {ω | X 0 ω ∈ D_n} = X 0 ⁻¹' D_n := rfl
    rw [hpre, Measure.real, ← Measure.map_apply_of_aemeasurable (hX_aem 0) hD_meas, hmap0,
      ← Measure.real]
    exact sub_div_sqrt_le_circularLaw_real_diskUpperAnnulus hn256
  have hD_pos : 0 < P.real {ω | X 0 ω ∈ D_n} := lt_of_lt_of_le (by norm_num) hD_bounds.2
  have hD_ne0 : P {ω | X 0 ω ∈ D_n} ≠ 0 := by
    intro h0
    rw [Measure.real, h0, ENNReal.toReal_zero] at hD_pos
    exact lt_irrefl 0 hD_pos
  let Q : Measure Ω := P[|{ω | X 0 ω ∈ D_n}]
  have : IsProbabilityMeasure Q := ProbabilityTheory.cond_isProbabilityMeasure hD_ne0
  let r : ℝ := (n : ℝ) ^ (-(3 / 4 : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hn_pos _
  let H₁ : Set Ω :=
    {ω | ‖(randomRootPoly X n ω).derivative.eval (X 0 ω)‖ ≤ Real.exp (-√(n : ℝ) / 2)}
  let H_k : ℕ → Set Ω := fun k ↦
    {ω | ‖(Polynomial.hasseDeriv k (randomRootPoly X n ω)).eval (X 0 ω)‖ ≤
      (n : ℝ) ^ 2 * (Nat.choose (n - 1) (k - 1) : ℝ) * C_inv ^ (k - 1) *
        ‖(randomRootPoly X n ω).derivative.eval (X 0 ω)‖}
  let H_sep : Set Ω := {ω | ∀ j ∈ Finset.Ico 1 n, 3 * r < ‖X 0 ω - X j ω‖}
  let H_pair : Set Ω :=
    {ω | ∃! ξ ∈ Metric.ball (X 0 ω) r, (randomRootPoly X n ω).derivative.IsRoot ξ}
  let Φ_n : Ω → (Fin n → ℂ) := fun ω k ↦ X k.1 ω
  have hΦ_aem : AEMeasurable Φ_n P := aemeasurable_pi_iff.mpr fun k ↦ hX_aem k.1
  have hpoly_Φ : ∀ ω, monicFromRoots n (fun k ↦ if hk : k < n then Φ_n ω ⟨k, hk⟩ else 0) =
      randomRootPoly X n ω := fun ω ↦ by
    rw [randomRootPoly_def]
    exact monicFromRoots_eq_monicFromRoots_of_lt fun k hk ↦ by simp [Φ_n, hk]
  have hz₀_Φ : ∀ ω, (if hn : 0 < n then Φ_n ω ⟨0, hn⟩ else 0) = X 0 ω := fun ω ↦ by
    simp [Φ_n, hn0]
  have hH₁_null : NullMeasurableSet H₁ Q := by
    let S₁ : Set (Fin n → ℂ) := {z |
      ‖(monicFromRoots n (fun k ↦ if hk : k < n then z ⟨k, hk⟩ else 0)).derivative.eval
        (if hn : 0 < n then z ⟨0, hn⟩ else 0)‖ ≤ Real.exp (-√(n : ℝ) / 2)}
    have hS₁_meas : MeasurableSet S₁ := by
      have hc : Continuous fun z : Fin n → ℂ ↦
          ‖(monicFromRoots n (fun k ↦ if hk : k < n then z ⟨k, hk⟩ else 0)).derivative.eval
            (if hn : 0 < n then z ⟨0, hn⟩ else 0)‖ := by
        have hz₀_c : Continuous fun z : Fin n → ℂ ↦ if hn : 0 < n then z ⟨0, hn⟩ else 0 := by
          simp only [hn0, ↓reduceDIte]
          exact continuous_apply (⟨0, hn0⟩ : Fin n)
        have hc1 := (continuous_norm_hasseDeriv_coord n 1).comp (continuous_id.prodMk hz₀_c)
        simpa only [Function.comp_def, id_eq, Polynomial.hasseDeriv_one'] using hc1
      exact (isClosed_Iic.preimage hc).measurableSet
    have hpre : H₁ = Φ_n ⁻¹' S₁ := by ext ω; simp [H₁, S₁, hpoly_Φ ω, hz₀_Φ ω]
    rw [hpre]
    exact (hΦ_aem.nullMeasurable hS₁_meas).mono_ac ProbabilityTheory.cond_absolutelyContinuous
  have hHsep_null : NullMeasurableSet H_sep Q := by
    have hP : NullMeasurableSet H_sep P := by
      rw [show H_sep = ⋂ j : ℕ, ⋂ (_ : j ∈ Finset.Ico 1 n), {ω | 3 * r < ‖X 0 ω - X j ω‖} by
        ext ω; simp [H_sep]]
      refine NullMeasurableSet.iInter fun j ↦ NullMeasurableSet.iInter fun _ ↦ ?_
      exact ((hX_aem 0).sub (hX_aem j)).nullMeasurable
        (isOpen_Ioi.preimage continuous_norm).measurableSet
    exact hP.mono_ac ProbabilityTheory.cond_absolutelyContinuous
  have hHpair_null : NullMeasurableSet H_pair Q := by
    have hpre : H_pair = Φ_n ⁻¹' {z : Fin n → ℂ |
        ∃! ξ ∈ Metric.ball (if hn : 0 < n then z ⟨0, hn⟩ else 0) r,
          (monicFromRoots n
            (fun k ↦ if hk : k < n then z ⟨k, hk⟩ else 0)).derivative.IsRoot ξ} := by
      ext ω; simp [H_pair, hpoly_Φ ω, hz₀_Φ ω]
    rw [hpre]
    exact (hΦ_aem.nullMeasurable (measurableSet_existsUnique_criticalPoint_ball n r)).mono_ac
      ProbabilityTheory.cond_absolutelyContinuous
  have hH₁_compl : Q.real H₁ᶜ ≤ C_deriv / √(n : ℝ) := by
    have hlb : 1 - C_deriv / √(n : ℝ) ≤ Q.real H₁ := hderiv_main hind hident hmap0 n hn_deriv
    rw [measureReal_compl_of_nullMeasurable hH₁_null]
    linarith
  have hHpair_compl : Q.real H_pairᶜ ≤ C_pair / √(n : ℝ) := by
    have hlb : 1 - C_pair / √(n : ℝ) ≤ Q.real H_pair := by
      have hp := hpair_main hind hident hmap0 n hn_pair
      dsimp only at hp
      rwa [← diskUpperAnnulus_def n] at hp
    rw [measureReal_compl_of_nullMeasurable hHpair_null]
    linarith
  have hHsep_compl : Q.real H_sepᶜ ≤ 9 / √(n : ℝ) := by
    have hball : ∀ z ∈ D_n, 1 - 9 * r ^ 2 ≤ P.real {ω | 3 * r < ‖z - X 0 ω‖} := fun z _ ↦ by
      have hset : {ω | 3 * r < ‖z - X 0 ω‖} = {ω | X 0 ω ∈ Metric.closedBall z (3 * r)}ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Metric.mem_closedBall, dist_comm,
          dist_eq_norm, not_le]
      have hcb_meas : MeasurableSet (Metric.closedBall z (3 * r)) :=
        Metric.isClosed_closedBall.measurableSet
      have hle_cb : P.real {ω | X 0 ω ∈ Metric.closedBall z (3 * r)} ≤ 9 * r ^ 2 := by
        have hpre : {ω | X 0 ω ∈ Metric.closedBall z (3 * r)} =
            X 0 ⁻¹' Metric.closedBall z (3 * r) := rfl
        rw [hpre, Measure.real, ← Measure.map_apply_of_aemeasurable (hX_aem 0) hcb_meas, hmap0,
          ← Measure.real]
        exact (circularLaw_real_closedBall_le z (by positivity)).trans_eq (by ring)
      rw [hset, measureReal_compl_of_nullMeasurable
        (s := {ω | X 0 ω ∈ Metric.closedBall z (3 * r)}) ((hX_aem 0).nullMeasurable hcb_meas)]
      linarith
    have h9r_le1 : 9 * r ^ 2 ≤ 1 := by
      have hnr2 : (n : ℝ) * r ^ 2 = 1 / √(n : ℝ) := by
        dsimp only [r]
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]
        conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos, Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hn_pos.le]
        congr 1; norm_num
      have hsqrt16 : (16 : ℝ) ≤ √(n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hn_pos.le]; exact_mod_cast hn256
      have h1 : 9 * r ^ 2 ≤ 9 * ((n : ℝ) * r ^ 2) := by
        have hn1_cast : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        nlinarith [sq_nonneg r]
      rw [hnr2] at h1
      have h2 : 9 * (1 / √(n : ℝ)) ≤ 9 / 16 := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt16
      linarith
    have hsep_lb : (1 - 9 * r ^ 2) ^ n ≤ Q.real H_sep :=
      cond_real_forall_lt_norm_sub_ge_pow (f := fun _ ↦ 9 * r ^ 2) (t := 3 * r)
        hind hident hD_meas hD_pos (by positivity) h9r_le1 hball n
    have hbern : 1 - (n : ℝ) * (9 * r ^ 2) ≤ (1 - 9 * r ^ 2) ^ n := by
      simpa only [← sub_eq_add_neg, mul_neg] using
        one_add_mul_le_pow (show -2 ≤ -(9 * r ^ 2) by linarith) n
    have hnr2 : (n : ℝ) * (9 * r ^ 2) = 9 / √(n : ℝ) := by
      have hpow : (n : ℝ) * r ^ 2 = (√(n : ℝ))⁻¹ := by
        dsimp only [r]
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]
        conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos, Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le]
        congr 1; norm_num
      calc (n : ℝ) * (9 * r ^ 2) = 9 * ((n : ℝ) * r ^ 2) := by ring
        _ = 9 * (√(n : ℝ))⁻¹ := by rw [hpow]
        _ = 9 / √(n : ℝ) := by rw [div_eq_mul_inv]
    rw [measureReal_compl_of_nullMeasurable hHsep_null]
    linarith
  have hinv_hyp : ∀ z ∈ D_n, Integrable (fun ω ↦ ‖z - X 0 ω‖⁻¹) P ∧
      ∫ ω, ‖z - X 0 ω‖⁻¹ ∂P ≤ C_inv := fun z _ ↦ by
    have hm_inv : Measurable (fun x : ℂ ↦ ‖z - x‖⁻¹) :=
      (continuous_norm.comp (continuous_const.sub continuous_id)).measurable.inv
    have hrew : (fun x : ℂ ↦ ‖z - x‖⁻¹) = fun x : ℂ ↦ ‖z - x‖ ^ (-(1 : ℝ)) := by
      ext x; rw [Real.rpow_neg_one]
    have hint_c : Integrable (fun x : ℂ ↦ ‖z - x‖⁻¹) TauCeti.Probability.circularLaw := by
      rw [hrew]; exact (hC_inv z).1
    have hint_P : Integrable (fun ω ↦ ‖z - X 0 ω‖⁻¹) P := by
      refine (integrable_map_measure hm_inv.aestronglyMeasurable (hX_aem 0)).mp ?_
      rwa [hmap0]
    have hint_eq : ∫ ω, ‖z - X 0 ω‖⁻¹ ∂P =
        ∫ x : ℂ, ‖z - x‖⁻¹ ∂TauCeti.Probability.circularLaw := by
      change ∫ ω, (fun x : ℂ ↦ ‖z - x‖⁻¹) (X 0 ω) ∂P = _
      rw [← integral_map (hX_aem 0) hm_inv.aestronglyMeasurable, hmap0]
    rw [hint_eq, hrew]
    exact ⟨hint_P, (hC_inv z).2⟩
  have hHk_ub : ∀ k ∈ Finset.Icc 2 n, Q.real (H_sep ∩ (H_k k)ᶜ) ≤ 1 / (n : ℝ) ^ 2 := by
    intro k hk
    obtain ⟨hk2, hkn⟩ := Finset.mem_Icc.mp hk
    have hk1 : 1 ≤ k := by omega
    have hmom_k := cond_real_norm_hasseDeriv_div_deriv_le hind hident hD_meas hC_inv_pos.le
      hinv_hyp hn1 hk1
    let Yk : Ω → ℝ := fun ω ↦
      ‖(Polynomial.hasseDeriv k (randomRootPoly X n ω)).eval (X 0 ω) /
        (randomRootPoly X n ω).derivative.eval (X 0 ω)‖
    let Mk : ℝ := (n : ℝ) ^ 2 * ((Nat.choose (n - 1) (k - 1) : ℝ) * C_inv ^ (k - 1))
    have hchoose_pos : (0 : ℝ) < (Nat.choose (n - 1) (k - 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hMk_pos : 0 < Mk := by positivity
    have hsub_k : H_sep ∩ (H_k k)ᶜ ⊆ {ω | Mk ≤ Yk ω} := by
      rintro ω ⟨hωsep, hωk⟩
      simp only [H_sep, Set.mem_ofPred_eq] at hωsep
      simp only [H_k, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hωk
      have hd_pos : 0 < ‖(randomRootPoly X n ω).derivative.eval (X 0 ω)‖ := by
        rw [randomRootPoly_def, derivative_monicFromRoots_eval_zero hn1 (fun j ↦ X j ω),
          norm_prod]
        exact Finset.prod_pos fun j hj ↦ lt_trans (by positivity) (hωsep j hj)
      simp only [Yk, Mk, Set.mem_ofPred_eq, norm_div, le_div_iff₀ hd_pos]
      linarith
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hmom_k.1 Mk
    have hprod_le : Mk * Q.real (H_sep ∩ (H_k k)ᶜ) ≤
        (Nat.choose (n - 1) (k - 1) : ℝ) * C_inv ^ (k - 1) := by
      calc Mk * Q.real (H_sep ∩ (H_k k)ᶜ)
          ≤ Mk * Q.real {ω | Mk ≤ Yk ω} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hsub_k) hMk_pos.le
        _ ≤ ∫ ω, Yk ω ∂Q := hmarkov
        _ ≤ (Nat.choose (n - 1) (k - 1) : ℝ) * C_inv ^ (k - 1) := hmom_k.2
    have hfac_pos : 0 < (Nat.choose (n - 1) (k - 1) : ℝ) * C_inv ^ (k - 1) := by positivity
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
    nlinarith
  have hsum_Hk_ub : ∑ k ∈ Finset.Icc 2 n, Q.real (H_sep ∩ (H_k k)ᶜ) ≤ 1 / √(n : ℝ) := by
    calc ∑ k ∈ Finset.Icc 2 n, Q.real (H_sep ∩ (H_k k)ᶜ)
        ≤ ∑ _k ∈ Finset.Icc 2 n, (1 / (n : ℝ) ^ 2) := Finset.sum_le_sum hHk_ub
      _ = ((Finset.Icc 2 n).card : ℝ) * (1 / (n : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (1 / (n : ℝ) ^ 2) := by
          gcongr; rw [Nat.card_Icc]; exact_mod_cast (by omega : n + 1 - 2 ≤ n)
      _ = 1 / (n : ℝ) := by field_simp [hn_pos.ne']
      _ ≤ 1 / √(n : ℝ) := by
          refine one_div_le_one_div_of_le hsqrt_pos ?_
          rw [Real.sqrt_le_left hn_pos.le]
          nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1]
  let S_coord : Set (Fin n → ℂ) := {z | goodDiskUpperAtZero n r C_inv z}
  have hS_meas : MeasurableSet S_coord := measurableSet_goodDiskUpperAtZero n r C_inv
  let H_all : Set Ω := Φ_n ⁻¹' S_coord
  have hHall_null : NullMeasurableSet H_all Q :=
    (hΦ_aem.nullMeasurable hS_meas).mono_ac ProbabilityTheory.cond_absolutelyContinuous
  have hHall_compl_sub : H_allᶜ ⊆
      ((H₁ᶜ ∪ H_sepᶜ) ∪ H_pairᶜ) ∪ ⋃ k ∈ Finset.Icc 2 n, (H_sep ∩ (H_k k)ᶜ) := by
    intro ω hω
    by_cases h1 : ω ∈ H₁
    · by_cases hs : ω ∈ H_sep
      · by_cases hp : ω ∈ H_pair
        · refine Or.inr ?_
          have hnot_all : ¬ ∀ k ∈ Finset.Icc 2 n, ω ∈ H_k k := by
            intro hallk
            apply hω
            simp only [H_all, Set.mem_preimage, S_coord, Set.mem_ofPred_eq, goodDiskUpperAtZero]
            rw [hpoly_Φ ω, hz₀_Φ ω]
            refine ⟨h1, fun k hk ↦ hallk k hk, fun j hj ↦ ?_, hp⟩
            exact hs j.1 (Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hj, j.2⟩)
          push Not at hnot_all
          obtain ⟨k, hk, hωk⟩ := hnot_all
          exact Set.mem_biUnion hk ⟨hs, hωk⟩
        · exact Or.inl (Or.inr hp)
      · exact Or.inl (Or.inl (Or.inr hs))
    · exact Or.inl (Or.inl (Or.inl h1))
  have hHall_lb : 1 - C_cond / √(n : ℝ) ≤ Q.real H_all := by
    have hcompl_ub : Q.real H_allᶜ ≤ C_cond / √(n : ℝ) := by
      calc Q.real H_allᶜ
          ≤ Q.real (((H₁ᶜ ∪ H_sepᶜ) ∪ H_pairᶜ) ∪
              ⋃ k ∈ Finset.Icc 2 n, (H_sep ∩ (H_k k)ᶜ)) := measureReal_mono hHall_compl_sub
        _ ≤ Q.real ((H₁ᶜ ∪ H_sepᶜ) ∪ H_pairᶜ) +
              Q.real (⋃ k ∈ Finset.Icc 2 n, (H_sep ∩ (H_k k)ᶜ)) := measureReal_union_le _ _
        _ ≤ (Q.real (H₁ᶜ ∪ H_sepᶜ) + Q.real H_pairᶜ) +
              ∑ k ∈ Finset.Icc 2 n, Q.real (H_sep ∩ (H_k k)ᶜ) :=
            add_le_add (measureReal_union_le _ _) (measureReal_biUnion_finset_le _ _)
        _ ≤ ((Q.real H₁ᶜ + Q.real H_sepᶜ) + Q.real H_pairᶜ) +
              ∑ k ∈ Finset.Icc 2 n, Q.real (H_sep ∩ (H_k k)ᶜ) := by
            gcongr; exact measureReal_union_le _ _
        _ ≤ ((C_deriv / √(n : ℝ) + 9 / √(n : ℝ)) + C_pair / √(n : ℝ)) + 1 / √(n : ℝ) := by
            gcongr
        _ = C_cond / √(n : ℝ) := by dsimp only [C_cond]; ring
    have hcomp := measureReal_compl_of_nullMeasurable hHall_null
    linarith
  let E : ℕ → Set Ω := fun i ↦
    if hi : i < n then
      {ω | (fun k : Fin n ↦ X (Equiv.swap ⟨0, hn0⟩ ⟨i, hi⟩ k).1 ω) ∈ S_coord}
    else ∅
  have hE_meas : ∀ i < n, NullMeasurableSet (E i) P := fun i hi ↦ by
    simp only [E, hi, ↓reduceDIte]
    have haem : AEMeasurable
        (fun ω (k : Fin n) ↦ X (Equiv.swap ⟨0, hn0⟩ ⟨i, hi⟩ k).1 ω) P :=
      aemeasurable_pi_iff.mpr fun k ↦ hX_aem _
    exact haem.nullMeasurable hS_meas
  have hE_eq : ∀ i < n, P.real (E i) = P.real (E 0) := fun i hi ↦ by
    simp only [E, hi, hn0, ↓reduceDIte]
    rw [measureReal_pi_comp_perm_eq hind (fun j _ ↦ hident j) (Equiv.swap ⟨0, hn0⟩ ⟨i, hi⟩)
      hS_meas]
    simp [Equiv.swap_self]
  have hE0_lb : 1 - (11 + C_cond) / √(n : ℝ) ≤ P.real (E 0) := by
    have hsub_E0 : {ω | X 0 ω ∈ D_n} ∩ H_all ⊆ E 0 := by
      rintro ω ⟨_, hωall⟩
      simp only [E, hn0, ↓reduceDIte, Equiv.swap_self, Equiv.refl_apply]
      exact hωall
    have hcond_eq : Q.real H_all = P.real ({ω | X 0 ω ∈ D_n} ∩ H_all) / P.real {ω | X 0 ω ∈ D_n} :=
      cond_real_apply_of_nullMeasurable hD_null
    have h1_cond_nn : 0 ≤ 1 - C_cond / √(n : ℝ) := by
      have hc_sq : C_cond ^ 2 ≤ (n : ℝ) := hN_prob.trans (by exact_mod_cast hn_prob)
      have hc_le_sqrt : C_cond ≤ √(n : ℝ) := (Real.le_sqrt hC_cond_pos.le hn_pos.le).mpr hc_sq
      have hdiv_le1 : C_cond / √(n : ℝ) ≤ 1 := (div_le_one hsqrt_pos).mpr hc_le_sqrt
      linarith
    have h1_11_nn : 0 ≤ 1 - 11 / √(n : ℝ) := by
      have hsqrt16 : (16 : ℝ) ≤ √(n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hn_pos.le]; exact_mod_cast hn256
      have h11_le : 11 / √(n : ℝ) ≤ 11 / 16 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt16
      linarith
    have hprod_lb : (1 - 11 / √(n : ℝ)) * (1 - C_cond / √(n : ℝ)) ≤
        P.real ({ω | X 0 ω ∈ D_n} ∩ H_all) := by
      calc (1 - 11 / √(n : ℝ)) * (1 - C_cond / √(n : ℝ))
          ≤ P.real {ω | X 0 ω ∈ D_n} * Q.real H_all :=
            mul_le_mul hD_bounds.1 hHall_lb h1_cond_nn measureReal_nonneg
        _ = P.real ({ω | X 0 ω ∈ D_n} ∩ H_all) := by
            rw [hcond_eq, mul_div_cancel₀ _ hD_pos.ne']
    have hexpand : 1 - (11 + C_cond) / √(n : ℝ) ≤
        (1 - 11 / √(n : ℝ)) * (1 - C_cond / √(n : ℝ)) := by
      have hprod_nn : 0 ≤ (11 / √(n : ℝ)) * (C_cond / √(n : ℝ)) := by positivity
      linarith [show (1 - 11 / √(n : ℝ)) * (1 - C_cond / √(n : ℝ)) =
        1 - (11 + C_cond) / √(n : ℝ) + (11 / √(n : ℝ)) * (C_cond / √(n : ℝ)) by ring]
    exact (hexpand.trans hprod_lb).trans (measureReal_mono hsub_E0)
  have hpt_ub : ∀ ω,
      (Nat.card (ConnectedComponents ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ≤
        (n : ℝ) - (@Finset.filter _ (fun i ↦ ω ∈ E i) (Classical.decPred _)
          (Finset.range n)).card + (0 : ℝ) := by
    classical
    intro ω
    rw [add_zero]
    let S : Finset ℕ := (Finset.range n).filter (fun i ↦ ω ∈ E i)
    have hS_sub : S ⊆ Finset.range n := Finset.filter_subset _ _
    have hS_props : ∀ i ∈ S,
        (∀ j ∈ Finset.range n, j ≠ i → 3 * r < ‖X i ω - X j ω‖) ∧
          IsGoodRootAt (monicFromRoots n (fun j ↦ X j ω)) (X i ω) r := by
      intro i hiS
      obtain ⟨hi_range, hωi⟩ := Finset.mem_filter.mp hiS
      have hi : i < n := Finset.mem_range.mp hi_range
      simp only [E, hi, ↓reduceDIte, Set.mem_ofPred_eq, S_coord] at hωi
      exact isGoodRootAt_of_goodDiskUpperAtZero (z_full := fun j ↦ X j ω)
        hC_inv_pos.le hn1 hn_large hi hωi
    have hnat_le : Nat.card (ConnectedComponents ↥((randomRootPoly X n ω).lemniscate 1)) ≤
        n - S.card := by
      rw [randomRootPoly_def]
      exact natCard_lemniscate_one_monicFromRoots_le_sub_card_of_sep hn1 hS_sub
        (fun i hi ↦ (hS_props i hi).2) (fun i hi ↦ (hS_props i hi).1)
    have hcard_le : S.card ≤ n := (Finset.card_le_card hS_sub).trans_eq (Finset.card_range n)
    have hcast : ((n - S.card : ℕ) : ℝ) = (n : ℝ) - (S.card : ℝ) := Nat.cast_sub hcard_le
    exact (by exact_mod_cast hnat_le :
      (Nat.card (ConnectedComponents ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ≤
        ((n - S.card : ℕ) : ℝ)).trans_eq hcast
  have hexp_le := integral_natCard_connectedComponents_le_sub_mul_add (fun j _ ↦ hX_aem j)
    hE_meas hE_eq (integrable_const (0 : ℝ)) hpt_ub
  rw [integral_zero, add_zero] at hexp_le
  have h1m : 1 - P.real (E 0) ≤ (11 + C_cond) / √(n : ℝ) := by linarith
  calc ∫ ω, (Nat.card (ConnectedComponents ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ∂P
      ≤ (n : ℝ) * (1 - P.real (E 0)) := hexp_le
    _ ≤ (n : ℝ) * ((11 + C_cond) / √(n : ℝ)) := mul_le_mul_of_nonneg_left h1m hn_pos.le
    _ = (11 + C_cond) * ((n : ℝ) / √(n : ℝ)) := by ring
    _ = (11 + C_cond) * √(n : ℝ) := by
        congr 1
        rw [div_eq_iff hsqrt_pos.ne']
        exact (Real.mul_self_sqrt hn_pos.le).symm

/-! ### 4. Two-sided expected component bounds on the unit disk and non-vacuity witness -/

/-- Asymptotic two-sided bounds on the expected number of connected components of the unit
lemniscate `(randomRootPoly X n ω).lemniscate 1` for i.i.d. uniform roots in the open unit disk
(`TauCeti.Probability.circularLaw`). -/
theorem disk_expected_components_bounds :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ N₀ : ℕ,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℕ → Ω → ℂ}, iIndepFun X P →
        (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) →
        P.map (X 0) = TauCeti.Probability.circularLaw →
        ∀ n ≥ N₀,
          C₁ * √(n : ℝ) ≤
            ∫ ω, (Nat.card (ConnectedComponents
              ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ∂P ∧
          ∫ ω, (Nat.card (ConnectedComponents
            ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ∂P ≤
            C₂ * √(n : ℝ) := by
  obtain ⟨C₁, hC₁_pos, N₁, hlb⟩ := disk_expectation_lower_bound
  obtain ⟨C₂, hC₂_pos, N₂, hub⟩ := disk_expectation_upper_bound
  refine ⟨C₁, hC₁_pos, C₂, hC₂_pos, max N₁ N₂, ?_⟩
  intro Ω _ P _ X hind hident hmap0 n hn
  exact ⟨hlb hind hident hmap0 n (le_of_max_le_left hn),
    hub hind hident hmap0 n (le_of_max_le_right hn)⟩

/-- All-`n ≥ 1` two-sided bounds on the expected number of connected components of the unit
lemniscate `(randomRootPoly X n ω).lemniscate 1` for i.i.d. uniform roots in the open unit disk
(`TauCeti.Probability.circularLaw`): universal constants `C₁, C₂ > 0` hold for every degree
`n ≥ 1`. -/
theorem disk_expected_components_bounds_of_one_le :
    ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℕ → Ω → ℂ}, iIndepFun X P →
        (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) →
        P.map (X 0) = TauCeti.Probability.circularLaw →
        ∀ n : ℕ, 1 ≤ n →
          C₁ * √(n : ℝ) ≤
            ∫ ω, (Nat.card (ConnectedComponents
              ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ∂P ∧
          ∫ ω, (Nat.card (ConnectedComponents
            ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ∂P ≤
            C₂ * √(n : ℝ) := by
  obtain ⟨C₁₀, hC₁₀_pos, C₂₀, hC₂₀_pos, N₀, hmain⟩ := disk_expected_components_bounds
  let M : ℕ := max N₀ 1
  have hM_pos : (0 : ℝ) < (M : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hsqrtM_pos : 0 < √(M : ℝ) := Real.sqrt_pos.mpr hM_pos
  let C₁ : ℝ := min C₁₀ (1 / √(M : ℝ))
  let C₂ : ℝ := max C₂₀ √(M : ℝ)
  refine ⟨C₁, lt_min hC₁₀_pos (by positivity), C₂, lt_of_lt_of_le hC₂₀_pos (le_max_left _ _), ?_⟩
  intro Ω _ P _ X hind hident hmap0 n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  by_cases hn_ge : M ≤ n
  · obtain ⟨hlb, hub⟩ := hmain hind hident hmap0 n (le_trans (le_max_left _ _) hn_ge)
    refine ⟨?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hsqrt_pos.le).trans hlb
    · exact hub.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hsqrt_pos.le)
  · have hn_le_M : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast (not_le.mp hn_ge).le
    have hsqrt_le : √(n : ℝ) ≤ √(M : ℝ) := Real.sqrt_le_sqrt hn_le_M
    have hX_aem : ∀ j < n, AEMeasurable (X j) P := fun j _ ↦ (hident j).aemeasurable_fst
    have hint := integrable_natCard_connectedComponents_randomRootPoly hX_aem
    have hpt_lb : ∀ ω, (1 : ℝ) ≤
        (Nat.card (ConnectedComponents ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) := fun ω ↦ by
      have hdeg : 1 ≤ (randomRootPoly X n ω).natDegree := by
        rw [natDegree_randomRootPoly]; exact hn1
      have h1 := one_add_card_criticalPoints_le_lemniscate_one_natCard hdeg
      exact_mod_cast (by omega : 1 ≤
        Nat.card (ConnectedComponents ↥((randomRootPoly X n ω).lemniscate 1)))
    have hpt_ub : ∀ ω,
        (Nat.card (ConnectedComponents ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ≤ (n : ℝ) :=
      fun ω ↦ by
        rw [randomRootPoly_def]
        exact_mod_cast
          natCard_connectedComponents_lemniscate_one_monicFromRoots_le n (fun j ↦ X j ω)
    have hint_lb : (1 : ℝ) ≤
        ∫ ω, (Nat.card (ConnectedComponents ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ∂P := by
      have h := integral_mono (integrable_const (1 : ℝ)) hint hpt_lb
      rwa [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
    have hint_ub :
        ∫ ω, (Nat.card (ConnectedComponents ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ∂P ≤
          (n : ℝ) := by
      have h := integral_mono hint (integrable_const (n : ℝ)) hpt_ub
      rwa [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
    refine ⟨?_, ?_⟩
    · calc C₁ * √(n : ℝ)
          ≤ (1 / √(M : ℝ)) * √(n : ℝ) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hsqrt_pos.le
        _ ≤ (1 / √(M : ℝ)) * √(M : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ = 1 := one_div_mul_cancel hsqrtM_pos.ne'
        _ ≤ ∫ ω, (Nat.card (ConnectedComponents
              ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ∂P := hint_lb
    · calc ∫ ω, (Nat.card (ConnectedComponents
              ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ∂P
          ≤ (n : ℝ) := hint_ub
        _ = √(n : ℝ) * √(n : ℝ) := (Real.mul_self_sqrt hn_pos.le).symm
        _ ≤ √(M : ℝ) * √(n : ℝ) := mul_le_mul_of_nonneg_right hsqrt_le hsqrt_pos.le
        _ ≤ C₂ * √(n : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) hsqrt_pos.le

/-- Active `[Nontrivial]` non-vacuity witness on the canonical infinite-product `circularLaw`
probability space `(ℕ → ℂ, Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.circularLaw))`,
jointly instantiating all i.i.d. hypotheses and both √n expectation bounds for all `n ≥ 1`. -/
theorem exists_disk_expected_components_witness :
    Nontrivial ℂ ∧
      ∃ (P : Measure (ℕ → ℂ)) (X : ℕ → (ℕ → ℂ) → ℂ) (C₁ C₂ : ℝ),
        IsProbabilityMeasure P ∧ iIndepFun X P ∧
        (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) ∧
        P.map (X 0) = TauCeti.Probability.circularLaw ∧
        0 < C₁ ∧ 0 < C₂ ∧
        ∀ n : ℕ, 1 ≤ n →
          C₁ * √(n : ℝ) ≤
            ∫ ω, (Nat.card (ConnectedComponents
              ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ∂P ∧
          ∫ ω, (Nat.card (ConnectedComponents
            ↥((randomRootPoly X n ω).lemniscate 1)) : ℝ) ∂P ≤
            C₂ * √(n : ℝ) := by
  let P : Measure (ℕ → ℂ) := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.circularLaw)
  let X : ℕ → (ℕ → ℂ) → ℂ := fun j ω ↦ ω j
  have hprob : IsProbabilityMeasure P := inferInstance
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (X := fun _ (x : ℂ) ↦ x) (fun _ ↦ measurable_id)
  have hmap : ∀ j : ℕ, P.map (X j) = TauCeti.Probability.circularLaw :=
    Measure.infinitePi_map_eval _
  have hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P := fun j ↦
    ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
      rw [hmap j, hmap 0]⟩
  obtain ⟨C₁, hC₁_pos, C₂, hC₂_pos, hbounds⟩ := disk_expected_components_bounds_of_one_le
  exact ⟨inferInstance, P, X, C₁, C₂, hprob, hind, hident, hmap 0, hC₁_pos, hC₂_pos,
    fun n hn ↦ hbounds hind hident (hmap 0) n hn⟩

/-- **Source erratum counterexample (`main.tex`, line 575)**: for `n = 2` on the canonical
`circularLaw` infinite-product space `(ℕ → ℂ, infinitePi circularLaw)`, the critical-point
formula from Lemma 2.8 gives `𝔼[C(Λ_2)] ≤ 2 - 𝔼[k] < 2 - 𝔼[k] + 1`, refuting the literal `+ 1`
in `main.tex`, line 575. -/
theorem exists_disk_upper_plus_one_erratum_counterexample :
    Nontrivial ℂ ∧
      ∃ (P : Measure (ℕ → ℂ)) (X : ℕ → (ℕ → ℂ) → ℂ),
        IsProbabilityMeasure P ∧ iIndepFun X P ∧
        (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) ∧
        P.map (X 0) = TauCeti.Probability.circularLaw ∧
        Integrable (fun ω ↦ (((randomRootPoly X 2 ω).criticalPointsFinset.filter
          (fun β ↦ ‖(randomRootPoly X 2 ω).eval β‖ < 1)).card : ℝ)) P ∧
        ∫ ω, (Nat.card (ConnectedComponents ↥((randomRootPoly X 2 ω).lemniscate 1)) : ℝ) ∂P <
          (2 : ℝ) - ∫ ω, (((randomRootPoly X 2 ω).criticalPointsFinset.filter
            (fun β ↦ ‖(randomRootPoly X 2 ω).eval β‖ < 1)).card : ℝ) ∂P + 1 := by
  let P : Measure (ℕ → ℂ) := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.circularLaw)
  let X : ℕ → (ℕ → ℂ) → ℂ := fun j ω ↦ ω j
  have hprob : IsProbabilityMeasure P := inferInstance
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (X := fun _ (x : ℂ) ↦ x) (fun _ ↦ measurable_id)
  have hmap : ∀ j : ℕ, P.map (X j) = TauCeti.Probability.circularLaw :=
    Measure.infinitePi_map_eval _
  have hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P := fun j ↦
    ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
      rw [hmap j, hmap 0]⟩
  have hderiv_eq : ∀ ω, (randomRootPoly X 2 ω).derivative =
      Polynomial.C (2 : ℂ) * (Polynomial.X - Polynomial.C ((ω 0 + ω 1) / 2)) := fun ω ↦ by
    simp only [randomRootPoly_def, monicFromRoots_def, Finset.prod_range_succ,
      Finset.prod_range_zero, one_mul, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one, X]
    rw [mul_sub, ← Polynomial.C_mul, show (2 : ℂ) * ((ω 0 + ω 1) / 2) = ω 0 + ω 1 by ring,
      map_add, show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
    ring
  have hcrit_eq : ∀ ω, (randomRootPoly X 2 ω).criticalPointsFinset = {(ω 0 + ω 1) / 2} := fun ω ↦ by
    rw [Polynomial.criticalPointsFinset_def, hderiv_eq ω]
    have hroots :
        (Polynomial.C (2 : ℂ) * (Polynomial.X - Polynomial.C ((ω 0 + ω 1) / 2))).roots =
          {(ω 0 + ω 1) / 2} := by
      rw [Polynomial.roots_C_mul _ (by norm_num : (2 : ℂ) ≠ 0), Polynomial.roots_X_sub_C]
    rw [hroots]; simp
  let k : (ℕ → ℂ) → ℝ := fun ω ↦
    (((randomRootPoly X 2 ω).criticalPointsFinset.filter
      (fun β ↦ ‖(randomRootPoly X 2 ω).eval β‖ < 1)).card : ℝ)
  have hk_eq : k = fun ω ↦
      if ‖((ω 0 + ω 1) / 2 - ω 0) * ((ω 0 + ω 1) / 2 - ω 1)‖ < 1 then (1 : ℝ) else 0 := by
    ext ω
    dsimp only [k]
    have hlt_eq : ‖(randomRootPoly X 2 ω).eval ((ω 0 + ω 1) / 2)‖ =
        ‖((ω 0 + ω 1) / 2 - ω 0) * ((ω 0 + ω 1) / 2 - ω 1)‖ := by
      simp [randomRootPoly_def, monicFromRoots_def, Finset.prod_range_succ, X]
    rw [hcrit_eq ω]
    by_cases hlt : ‖((ω 0 + ω 1) / 2 - ω 0) * ((ω 0 + ω 1) / 2 - ω 1)‖ < 1
    · rw [ite_eq_left hlt, Finset.filter_true_of_mem fun β hβ ↦ by
        rw [Finset.mem_singleton] at hβ; rwa [hβ, hlt_eq]]
      simp
    · rw [ite_eq_right hlt, Finset.filter_false_of_mem fun β hβ ↦ by
        rw [Finset.mem_singleton] at hβ; rwa [hβ, hlt_eq]]
      simp
  have hk_meas : Measurable k := by
    rw [hk_eq]
    refine Measurable.ite (measurableSet_lt ?_ measurable_const) measurable_const measurable_const
    have h0 : Measurable fun ω : ℕ → ℂ ↦ ω 0 := measurable_pi_apply 0
    have h1 : Measurable fun ω : ℕ → ℂ ↦ ω 1 := measurable_pi_apply 1
    exact (((((h0.add h1).div_const (2 : ℂ)).sub h0).mul
      (((h0.add h1).div_const (2 : ℂ)).sub h1))).norm
  have hk_int : Integrable k P :=
    Integrable.of_bound hk_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
      rw [hk_eq]; dsimp only; split_ifs <;> norm_num)
  have hC_int : Integrable
      (fun ω ↦ (Nat.card (ConnectedComponents ↥((randomRootPoly X 2 ω).lemniscate 1)) : ℝ)) P :=
    integrable_natCard_connectedComponents_randomRootPoly fun j _ ↦ (hident j).aemeasurable_fst
  have hpt : ∀ ω,
      (Nat.card (ConnectedComponents ↥((randomRootPoly X 2 ω).lemniscate 1)) : ℝ) ≤ 2 - k ω := by
    intro ω
    have hdeg : (randomRootPoly X 2 ω).natDegree = 2 := natDegree_randomRootPoly X 2 ω
    have hle := lemniscate_one_natCard_le_natDegree_sub_card_filter (Q := randomRootPoly X 2 ω)
      (by omega)
    rw [hdeg] at hle
    have hk_le1 : ((randomRootPoly X 2 ω).criticalPointsFinset.filter
        (fun β ↦ ‖(randomRootPoly X 2 ω).eval β‖ < 1)).card ≤ 2 := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [hcrit_eq ω, Finset.card_singleton]; decide
    have hcast : ((2 - ((randomRootPoly X 2 ω).criticalPointsFinset.filter
        (fun β ↦ ‖(randomRootPoly X 2 ω).eval β‖ < 1)).card : ℕ) : ℝ) = 2 - k ω := by
      simpa [k] using Nat.cast_sub hk_le1
    exact (by exact_mod_cast hle : (Nat.card (ConnectedComponents
      ↥((randomRootPoly X 2 ω).lemniscate 1)) : ℝ) ≤ _).trans_eq hcast
  have hrhs_int : Integrable (fun ω ↦ (2 : ℝ) - k ω) P := (integrable_const (2 : ℝ)).sub hk_int
  have hint_le := integral_mono hC_int hrhs_int hpt
  rw [integral_sub (integrable_const (2 : ℝ)) hk_int, integral_const, probReal_univ,
    smul_eq_mul, one_mul] at hint_le
  exact ⟨inferInstance, P, X, hprob, hind, hident, hmap 0, hk_int, by linarith⟩

end

end Papers.arxiv_2306_10795
