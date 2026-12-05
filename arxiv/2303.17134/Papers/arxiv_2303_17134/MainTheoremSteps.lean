module

public import Papers.arxiv_2303_17134.Foundations

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Packing, Intersection, and Correlation Steps for the Rectangular Measure Theorem

This module formalizes the geometric packing, coordinate intersection, and Chung–Erdős pair
correlation estimates that constitute Steps 1–4 in Section 3 of Dmitry Kleinbock and Baowei Wang,
*Measure theoretic laws for limsup sets defined by rectangles* (`arXiv:2303.17134`).

## Main declarations

- `Papers.arxiv_2303_17134.le_pow_mul_of_isTupleLambdaRegular`: uniform geometric decay of a
  `λ`-regular `d`-tuple along `u`.
- `Papers.arxiv_2303_17134.finset_of_pairwiseDisjoint_measure_ge`: finite cardinality bound for
  pairwise disjoint measurable sets of uniform positive lower measure inside a finite-measure set.
- `Papers.arxiv_2303_17134.exists_bigRect_finset`: Step 1 construction and sharp cardinality
  bounds for the level-`n` family of disjoint big rectangles inside a ball `B(x₀, r_B)`.
- `Papers.arxiv_2303_17134.exists_shrunkRect_coord_finset`: Step 2 coordinatewise construction
  and sharp cardinality bounds for the disjoint shrunk balls inside a big rectangle.
- `Papers.arxiv_2303_17134.card_bigRect_inter_le`: Step 3 upper bound on the number of level-`n`
  big rectangles intersecting a fixed level-`m` shrunk rectangle.
- `Papers.arxiv_2303_17134.step3_e3_eq_e4`: algebraic equivalence between the two correlation
  factorizations (`\eqref{e3}` and `\eqref{e4}`) in Step 3.
- `Papers.arxiv_2303_17134.step3_coord_inter_le`: Step 3 coordinatewise measure bound for the
  intersection of a level-`m` shrunk ball with level-`n` shrunk balls inside a hitting big ball.
- `Papers.arxiv_2303_17134.chung_erdos_of_pairwise_corr_bound`: Step 4 reduction from pairwise
  exponentially damped correlation bounds to a positive Chung–Erdős lower bound on `limsup E`.

## Source correspondence

- `main.tex` (`arXiv:2303.17134`):
  - Section 3, Step 1 (lines 631–650): `exists_bigRect_finset`.
  - Section 3, Step 2 (lines 654–680): `exists_shrunkRect_coord_finset`.
  - Section 3, Step 3 (lines 714–765, `\eqref{e3}`–`\eqref{e4}`): `card_bigRect_inter_le`,
    `step3_e3_eq_e4`, `step3_coord_inter_le`.
  - Section 3, Step 4 (lines 782–800): `chung_erdos_of_pairwise_corr_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_17134

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

section MainTheoremSteps

/-- Uniform geometric decay along `u` for a `λ`-regular `d`-tuple: there exists `n₀` such that
`φ i (u n) ≤ lam ^ (n - m) * φ i (u m)` for all `i : Fin d` and all `n₀ ≤ m ≤ n`. -/
theorem le_pow_mul_of_isTupleLambdaRegular {d : ℕ} {lam : ℝ} {φ : Fin d → ℝ → ℝ}
    {u : ℕ → ℝ} (h : IsTupleLambdaRegular lam φ u) :
    0 < lam ∧ lam < 1 ∧ ∃ n₀ : ℕ, ∀ i : Fin d, ∀ m n : ℕ, n₀ ≤ m → m ≤ n →
      φ i (u n) ≤ lam ^ (n - m) * φ i (u m) := by
  obtain ⟨hlam0, hlam1, -⟩ := isTupleLambdaRegular_iff.mp h
  obtain ⟨n₀, hstep⟩ := h.exists_uniform_n₀
  refine ⟨hlam0, hlam1, n₀, fun i m n hm hmn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => simp
  | succ k ih =>
    have hge : n₀ ≤ m + k := hm.trans (Nat.le_add_right m k)
    calc φ i (u (m + (k + 1)))
        = φ i (u ((m + k) + 1)) := by rw [Nat.add_assoc]
      _ ≤ lam * φ i (u (m + k)) := hstep i (m + k) hge
      _ ≤ lam * (lam ^ k * φ i (u m)) := mul_le_mul_of_nonneg_left ih hlam0.le
      _ = lam ^ (k + 1) * φ i (u m) := by rw [← mul_assoc, pow_succ']

/-- A pairwise disjoint family of measurable subsets of `E` (`ν E < ⊤`), each of measure at least
`m₀ > 0`, is finite and satisfies `s.card * m₀ ≤ ν.real E`. -/
theorem finset_of_pairwiseDisjoint_measure_ge {ι Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {t : Set ι} {f : ι → Set Ω} {E : Set Ω} {m₀ : ℝ}
    (hm₀ : 0 < m₀) (hE_ne : ν E ≠ ⊤) (ht_disj : t.PairwiseDisjoint f)
    (hf_meas : ∀ a ∈ t, MeasurableSet (f a)) (hf_sub : ∀ a ∈ t, f a ⊆ E)
    (hf_low : ∀ a ∈ t, ENNReal.ofReal m₀ ≤ ν (f a)) :
    ∃ s : Finset ι, (s : Set ι) = t ∧ (s.card : ℝ) * m₀ ≤ ν.real E := by
  have hbound : ∀ s : Finset ι, (s : Set ι) ⊆ t → (s.card : ℝ) * m₀ ≤ ν.real E := by
    intro s hs
    have hdisj_s : (s : Set ι).PairwiseDisjoint f := ht_disj.subset hs
    have hle : (s.card : ℝ≥0∞) * ENNReal.ofReal m₀ ≤ ν E := by
      calc (s.card : ℝ≥0∞) * ENNReal.ofReal m₀
          = ∑ _a ∈ s, ENNReal.ofReal m₀ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ s, ν (f a) := Finset.sum_le_sum fun a ha ↦ hf_low a (hs ha)
        _ = ν (⋃ a ∈ s, f a) := (measure_biUnion_finset hdisj_s fun a ha ↦ hf_meas a (hs ha)).symm
        _ ≤ ν E := measure_mono (iUnion₂_subset fun a ha ↦ hf_sub a (hs ha))
    have htoReal := ENNReal.toReal_mono hE_ne hle
    simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hm₀.le] using htoReal
  have ht_fin : t.Finite := by
    by_contra ht_inf
    obtain ⟨N, hN⟩ := exists_nat_gt (ν.real E / m₀)
    obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq ht_inf N
    have hb := hbound s hs_sub
    rw [hs_card] at hb
    have := (div_lt_iff₀ hm₀).mp hN
    linarith
  refine ⟨ht_fin.toFinset, ht_fin.coe_toFinset, hbound ht_fin.toFinset (by simp)⟩

/-- Step 1 of the proof of the rectangular measure theorem: given local Ahlfors regularity on open
subdomains `U i` and ubiquity on `B(x₀, r_B / 2)` at stage `n`, there exists a finite disjoint
family `A` of big rectangles `rectBall p.2 (fun i ↦ ρ i (u n))` centered in resonant sets `R p.1`
(`p.1 ∈ J_n`), whose `5`-fold dilations lie in `B(x₀, r_B)`, with two-sided cardinality bounds
comparable to `∏_i (r_B / ρ_i(u_n))^{δ_i}`. -/
theorem exists_bigRect_finset {d : ℕ} {X : Fin d → Type*} [∀ i, PseudoMetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    {μ : ∀ i : Fin d, Measure (X i)} [∀ i, IsFiniteMeasure (μ i)]
    {J : Type*} {R : J → ∀ i : Fin d, Set (X i)} {β : J → ℝ} {ℓ u : ℕ → ℝ}
    {ρ : Fin d → ℝ → ℝ} {δ : Fin d → ℝ} {U : ∀ i : Fin d, Set (X i)}
    {C_ahl r_ahl c_ub : ℝ} (hC_ahl : 0 < C_ahl) (hc_ub : 0 < c_ub)
    (hAhl : ∀ i, ∀ x ∈ U i, ∀ r : ℝ, 0 < r → Metric.ball x r ⊆ U i → r < r_ahl →
      ENNReal.ofReal (C_ahl⁻¹ * r ^ δ i) ≤ μ i (Metric.ball x r) ∧
        μ i (Metric.ball x r) ≤ ENNReal.ofReal (C_ahl * r ^ δ i))
    {x₀ : ∀ i : Fin d, X i} {r_B : ℝ} (hr_B : 0 < r_B) (hr_B_lt : r_B < r_ahl)
    (hU_sub : ∀ i, Metric.ball (x₀ i) (2 * r_B) ⊆ U i)
    {n : ℕ} (hρ_pos : ∀ i, 0 < ρ i (u n))
    (hρ_small : ∀ i, ρ i (u n) < min (r_B / 16) (r_ahl / 16))
    (hUb_n : ENNReal.ofReal c_ub * Measure.pi μ (Metric.ball x₀ (r_B / 2)) ≤
      Measure.pi μ (Metric.ball x₀ (r_B / 2) ∩
        ⋃ α ∈ rectStageIndex β ℓ u n, rectNeighborhood (R α) (fun i ↦ ρ i (u n)))) :
    ∃ A : Finset (J × (∀ i : Fin d, X i)),
      (∀ p ∈ A, p.1 ∈ rectStageIndex β ℓ u n) ∧
      (∀ p ∈ A, ∀ i, p.2 i ∈ R p.1 i) ∧
      (A : Set (J × (∀ i : Fin d, X i))).PairwiseDisjoint
        (fun p ↦ rectBall p.2 (fun i ↦ ρ i (u n))) ∧
      (∀ p ∈ A, rectBall p.2 (fun i ↦ 5 * ρ i (u n)) ⊆ Metric.ball x₀ r_B) ∧
      (A.card : ℝ) ≤ C_ahl ^ (2 * d) * ∏ i : Fin d, (r_B / ρ i (u n)) ^ δ i ∧
      c_ub * C_ahl⁻¹ ^ (2 * d) * (∏ i : Fin d, (10 : ℝ) ^ (-δ i)) *
          (∏ i : Fin d, (r_B / ρ i (u n)) ^ δ i) ≤ (A.card : ℝ) := by
  classical
  let B := Metric.ball x₀ r_B
  let B₂ := Metric.ball x₀ (r_B / 2)
  let r_vec : Fin d → ℝ := fun i ↦ ρ i (u n)
  let T₁ : Set (J × (∀ i : Fin d, X i)) :=
    {p | p.1 ∈ rectStageIndex β ℓ u n ∧ (∀ i, p.2 i ∈ R p.1 i) ∧
      (rectBall p.2 r_vec ∩ B₂).Nonempty}
  have hr_bdd : ∃ M : ℝ, ∀ p ∈ T₁, ∀ i : Fin d, r_vec i ≤ M := by
    by_cases hd : Nonempty (Fin d)
    · exact ⟨Finset.univ.sup' Finset.univ_nonempty r_vec, fun _ _ i ↦
        Finset.le_sup' r_vec (Finset.mem_univ i)⟩
    · exact ⟨1, fun _ _ i ↦ (hd ⟨i⟩).elim⟩
  have huni : AreUniformInSize (fun (_ : J × (∀ i : Fin d, X i)) ↦ r_vec) T₁ :=
    fun _ _ _ _ _ _ ↦ le_rfl
  obtain ⟨u₁, hu₁_sub, hu₁_disj, hu₁_cov⟩ :=
    exists_disjoint_subfamily_covering_five_rectBall (fun p : J × (∀ i, X i) ↦ p.2)
      (fun _ ↦ r_vec) T₁ (fun _ _ i ↦ hρ_pos i) hr_bdd huni
  have h5_sub_B : ∀ p ∈ T₁, rectBall p.2 (fun i ↦ 5 * r_vec i) ⊆ B := by
    intro p hp y hy
    dsimp only [B]
    rw [ball_eq_rectBall hr_B, mem_rectBall_iff]
    intro i
    obtain ⟨w, hw_ball, hw_B₂⟩ := hp.2.2
    have h1 : dist (y i) (p.2 i) < 5 * r_vec i :=
      Metric.mem_ball.mp (mem_rectBall_iff.mp hy i)
    have h2 : dist (w i) (p.2 i) < r_vec i :=
      Metric.mem_ball.mp (mem_rectBall_iff.mp hw_ball i)
    have hw_B₂' : w ∈ rectBall x₀ (fun _ ↦ r_B / 2) := by
      rwa [← ball_eq_rectBall (half_pos hr_B)]
    have h3 : dist (w i) (x₀ i) < r_B / 2 := Metric.mem_ball.mp (mem_rectBall_iff.mp hw_B₂' i)
    have hsmall : r_vec i < r_B / 16 := (hρ_small i).trans_le (min_le_left _ _)
    have htri : dist (y i) (x₀ i) ≤
        dist (y i) (p.2 i) + dist (w i) (p.2 i) + dist (w i) (x₀ i) :=
      (dist_triangle _ (w i) _).trans (add_le_add_left (dist_triangle_right _ _ _) _)
    rw [Metric.mem_ball]
    linarith
  have h_sub_U : ∀ p ∈ T₁, ∀ i : Fin d, Metric.ball (p.2 i) (5 * r_vec i) ⊆ U i := by
    intro p hp i y hy
    have hyB : (Function.update p.2 i y) ∈ B := h5_sub_B p hp <| mem_rectBall_iff.mpr fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa using hy
      · rw [Function.update_of_ne hj]
        exact Metric.mem_ball_self (mul_pos (by norm_num) (hρ_pos j))
    have hyB_i : y ∈ Metric.ball (x₀ i) r_B := by
      rw [show B = rectBall x₀ (fun _ ↦ r_B) from ball_eq_rectBall hr_B] at hyB
      simpa using mem_rectBall_iff.mp hyB i
    exact hU_sub i (Metric.ball_subset_ball (by linarith) hyB_i)
  have h_ball_sub_U : ∀ p ∈ T₁, ∀ i : Fin d, Metric.ball (p.2 i) (r_vec i) ⊆ U i :=
    fun p hp i ↦ (Metric.ball_subset_ball (by linarith [hρ_pos i])).trans (h_sub_U p hp i)
  have h_center_U : ∀ p ∈ T₁, ∀ i : Fin d, p.2 i ∈ U i := fun p hp i ↦
    h_ball_sub_U p hp i (Metric.mem_ball_self (hρ_pos i))
  have hr_ahl : ∀ i : Fin d, r_vec i < r_ahl := fun i ↦
    ((hρ_small i).trans_le (min_le_right _ _)).trans (by linarith)
  have h5r_ahl : ∀ i : Fin d, 5 * r_vec i < r_ahl := fun i ↦ by
    have := (hρ_small i).trans_le (min_le_right _ _)
    linarith
  let m₀ : ℝ := ∏ i : Fin d, C_ahl⁻¹ * r_vec i ^ δ i
  have hm₀_pos : 0 < m₀ := Finset.prod_pos fun i _ ↦
    mul_pos (inv_pos.mpr hC_ahl) (Real.rpow_pos_of_pos (hρ_pos i) _)
  have hm₀_low : ∀ p ∈ u₁, ENNReal.ofReal m₀ ≤ Measure.pi μ (rectBall p.2 r_vec) := by
    intro p hp
    have hpT := hu₁_sub hp
    rw [measure_pi_rectBall, ENNReal.ofReal_prod_of_nonneg fun i _ ↦
      mul_nonneg (inv_nonneg.mpr hC_ahl.le) (Real.rpow_nonneg (hρ_pos i).le _)]
    exact Finset.prod_le_prod fun i _ ↦ (hAhl i (p.2 i) (h_center_U p hpT i) (r_vec i)
      (hρ_pos i) (h_ball_sub_U p hpT i) (hr_ahl i)).1
  have h1_sub_B : ∀ p ∈ u₁, rectBall p.2 r_vec ⊆ B := fun p hp y hy ↦
    h5_sub_B p (hu₁_sub hp) (mem_rectBall_iff.mpr fun i ↦
      Metric.ball_subset_ball (by linarith [hρ_pos i]) (mem_rectBall_iff.mp hy i))
  obtain ⟨A, hA_coe, hA_card_mul⟩ := finset_of_pairwiseDisjoint_measure_ge hm₀_pos
    (measure_ne_top (Measure.pi μ) B) hu₁_disj (fun _ _ ↦ measurableSet_rectBall _ _)
    h1_sub_B hm₀_low
  have hx₀_U : ∀ i : Fin d, x₀ i ∈ U i := fun i ↦
    hU_sub i (Metric.mem_ball_self (by positivity))
  have hBx₀_U : ∀ i : Fin d, Metric.ball (x₀ i) r_B ⊆ U i := fun i ↦
    (Metric.ball_subset_ball (by linarith)).trans (hU_sub i)
  have hB₂x₀_U : ∀ i : Fin d, Metric.ball (x₀ i) (r_B / 2) ⊆ U i := fun i ↦
    (Metric.ball_subset_ball (by linarith)).trans (hU_sub i)
  have hB_meas_le : (Measure.pi μ).real B ≤ ∏ i : Fin d, C_ahl * r_B ^ δ i := by
    have hle : Measure.pi μ B ≤ ENNReal.ofReal (∏ i : Fin d, C_ahl * r_B ^ δ i) := by
      dsimp only [B]
      rw [ball_eq_rectBall hr_B, measure_pi_rectBall, ENNReal.ofReal_prod_of_nonneg fun i _ ↦
        mul_nonneg hC_ahl.le (Real.rpow_nonneg hr_B.le _)]
      exact Finset.prod_le_prod fun i _ ↦
        (hAhl i (x₀ i) (hx₀_U i) r_B hr_B (hBx₀_U i) hr_B_lt).2
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [← Measure.real_def, ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦
      mul_nonneg hC_ahl.le (Real.rpow_nonneg hr_B.le _))] at htoReal
  have hA_le : (A.card : ℝ) ≤ C_ahl ^ (2 * d) * ∏ i : Fin d, (r_B / ρ i (u n)) ^ δ i := by
    have h1 : (A.card : ℝ) * m₀ ≤ ∏ i : Fin d, C_ahl * r_B ^ δ i := hA_card_mul.trans hB_meas_le
    have h2 : (A.card : ℝ) ≤ (∏ i : Fin d, C_ahl * r_B ^ δ i) / m₀ := (le_div_iff₀ hm₀_pos).mpr h1
    refine h2.trans_eq ?_
    simp only [m₀, ← Finset.prod_div_distrib]
    have hC_prod : C_ahl ^ (2 * d) = ∏ _i : Fin d, C_ahl ^ 2 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
    rw [hC_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Real.div_rpow hr_B.le (hρ_pos i).le]
    have hCne : C_ahl ≠ 0 := hC_ahl.ne'
    have hρne : r_vec i ^ δ i ≠ 0 := (Real.rpow_pos_of_pos (hρ_pos i) _).ne'
    dsimp only [r_vec] at hρne ⊢
    field_simp [hCne, hρne]
  have hcov_B₂ : B₂ ∩ ⋃ α ∈ rectStageIndex β ℓ u n, rectNeighborhood (R α) r_vec ⊆
      ⋃ p ∈ A, rectBall p.2 (fun i ↦ 5 * r_vec i) := by
    intro y ⟨hyB₂, hyU⟩
    rw [mem_iUnion] at hyU
    obtain ⟨α, hyU⟩ := hyU
    rw [mem_iUnion] at hyU
    obtain ⟨hα_stage, hy_nbd⟩ := hyU
    have hex : ∀ i : Fin d, ∃ w_i ∈ R α i, y i ∈ Metric.ball w_i (r_vec i) := fun i ↦
      mem_thickening_iff_exists_mem_ball.mp (mem_rectNeighborhood_iff.mp hy_nbd i)
    choose w hwR hyw using hex
    have hpT : (α, w) ∈ T₁ :=
      ⟨hα_stage, hwR, ⟨y, mem_rectBall_iff.mpr hyw, hyB₂⟩⟩
    have hy_in_5 : y ∈ ⋃ p ∈ u₁, rectBall p.2 (fun i ↦ 5 * r_vec i) :=
      hu₁_cov (mem_biUnion hpT (mem_rectBall_iff.mpr hyw))
    rwa [← hA_coe] at hy_in_5
  have hB₂_low : ENNReal.ofReal (∏ i : Fin d, C_ahl⁻¹ * (r_B / 2) ^ δ i) ≤
      Measure.pi μ B₂ := by
    dsimp only [B₂]
    rw [ball_eq_rectBall (half_pos hr_B), measure_pi_rectBall, ENNReal.ofReal_prod_of_nonneg
      fun i _ ↦ mul_nonneg (inv_nonneg.mpr hC_ahl.le) (Real.rpow_nonneg (half_pos hr_B).le _)]
    exact Finset.prod_le_prod fun i _ ↦
      (hAhl i (x₀ i) (hx₀_U i) (r_B / 2) (half_pos hr_B) (hB₂x₀_U i) (by linarith)).1
  have h5_up : Measure.pi μ (⋃ p ∈ A, rectBall p.2 (fun i ↦ 5 * r_vec i)) ≤
      (A.card : ℝ≥0∞) * ENNReal.ofReal (∏ i : Fin d, C_ahl * (5 * r_vec i) ^ δ i) := by
    calc Measure.pi μ (⋃ p ∈ A, rectBall p.2 (fun i ↦ 5 * r_vec i))
        ≤ ∑ p ∈ A, Measure.pi μ (rectBall p.2 (fun i ↦ 5 * r_vec i)) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _p ∈ A, ENNReal.ofReal (∏ i : Fin d, C_ahl * (5 * r_vec i) ^ δ i) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hpT : p ∈ T₁ := hu₁_sub (by rwa [← hA_coe])
          rw [measure_pi_rectBall, ENNReal.ofReal_prod_of_nonneg fun i _ ↦
            mul_nonneg hC_ahl.le (Real.rpow_nonneg (mul_pos (by norm_num) (hρ_pos i)).le _)]
          exact Finset.prod_le_prod fun i _ ↦ (hAhl i (p.2 i) (h_center_U p hpT i)
            (5 * r_vec i) (mul_pos (by norm_num) (hρ_pos i)) (h_sub_U p hpT i) (h5r_ahl i)).2
      _ = (A.card : ℝ≥0∞) * ENNReal.ofReal (∏ i : Fin d, C_ahl * (5 * r_vec i) ^ δ i) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hlow_enn : ENNReal.ofReal (c_ub * ∏ i : Fin d, C_ahl⁻¹ * (r_B / 2) ^ δ i) ≤
      (A.card : ℝ≥0∞) * ENNReal.ofReal (∏ i : Fin d, C_ahl * (5 * r_vec i) ^ δ i) := by
    rw [ENNReal.ofReal_mul hc_ub.le]
    exact (mul_le_mul_of_nonneg_left hB₂_low zero_le).trans
      (hUb_n.trans ((measure_mono hcov_B₂).trans h5_up))
  have hdenom_pos : 0 < ∏ i : Fin d, C_ahl * (5 * r_vec i) ^ δ i := Finset.prod_pos fun i _ ↦
    mul_pos hC_ahl (Real.rpow_pos_of_pos (mul_pos (by norm_num) (hρ_pos i)) _)
  have hlow_real : c_ub * ∏ i : Fin d, C_ahl⁻¹ * (r_B / 2) ^ δ i ≤
      (A.card : ℝ) * ∏ i : Fin d, C_ahl * (5 * r_vec i) ^ δ i := by
    have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      ENNReal.ofReal_ne_top) hlow_enn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hdenom_pos.le,
      ENNReal.toReal_ofReal (mul_nonneg hc_ub.le (Finset.prod_nonneg fun i _ ↦
        mul_nonneg (inv_nonneg.mpr hC_ahl.le) (Real.rpow_nonneg (half_pos hr_B).le _)))] at htoReal
  have hA_ge : c_ub * C_ahl⁻¹ ^ (2 * d) * (∏ i : Fin d, (10 : ℝ) ^ (-δ i)) *
      (∏ i : Fin d, (r_B / r_vec i) ^ δ i) ≤ (A.card : ℝ) := by
    refine ((div_le_iff₀ hdenom_pos).mpr hlow_real).trans_eq' ?_
    have hC_prod : C_ahl⁻¹ ^ (2 * d) = ∏ _i : Fin d, C_ahl⁻¹ ^ 2 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
    rw [mul_assoc, mul_assoc, hC_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      mul_div_assoc, ← Finset.prod_div_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hCne : C_ahl ≠ 0 := hC_ahl.ne'
    have h5ρ : (5 * r_vec i) ^ δ i = (5 : ℝ) ^ δ i * r_vec i ^ δ i :=
      Real.mul_rpow (by norm_num) (hρ_pos i).le
    have hr2 : (r_B / 2) ^ δ i = r_B ^ δ i / (2 : ℝ) ^ δ i :=
      Real.div_rpow hr_B.le zero_le_two _
    have hrρ : (r_B / r_vec i) ^ δ i = r_B ^ δ i / r_vec i ^ δ i :=
      Real.div_rpow hr_B.le (hρ_pos i).le _
    have h10 : (10 : ℝ) ^ (-δ i) = ((2 : ℝ) ^ δ i * (5 : ℝ) ^ δ i)⁻¹ := by
      rw [Real.rpow_neg (by norm_num), show (10 : ℝ) = 2 * 5 by norm_num,
        Real.mul_rpow zero_le_two (by norm_num)]
    rw [h5ρ, hr2, hrρ, h10]
    have h2ne : (2 : ℝ) ^ δ i ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
    have h5ne : (5 : ℝ) ^ δ i ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hρne : r_vec i ^ δ i ≠ 0 := (Real.rpow_pos_of_pos (hρ_pos i) _).ne'
    field_simp [hCne, h2ne, h5ne, hρne]
  exact ⟨A, fun p hp ↦ (hu₁_sub (by rwa [← hA_coe])).1,
    fun p hp ↦ (hu₁_sub (by rwa [← hA_coe])).2.1,
    hu₁_disj.subset (by rw [hA_coe]), fun p hp ↦ h5_sub_B p (hu₁_sub (by rwa [← hA_coe])),
    hA_le, hA_ge⟩

/-- Step 2 of the proof of the rectangular measure theorem (coordinatewise): inside a big ball
`B(x, ρ_val)` centered at `x ∈ R_α ∩ B(x₀, r_B)`, given local Ahlfors regularity and local
`κ`-scaling on `U`, there is a finite disjoint family `C` of shrunk balls `B(z, ψ'_val)` centered
in `R_α` whose `5`-fold dilations lie in `B(x, ρ_val)`, with cardinality comparable to
`(ρ_val / ψ'_val)^{δ κ}`. -/
theorem exists_shrunkRect_coord_finset {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {ν : Measure Y}
    {R_α U : Set Y} {x x₀ : Y} {r_B ρ_val ψ'_val δ κ C_ahl r_ahl c_sc r_sc : ℝ}
    (hx_R : x ∈ R_α) (hx_B : x ∈ Metric.ball x₀ r_B) (hU_sub : Metric.ball x₀ (2 * r_B) ⊆ U)
    (hρ_pos : 0 < ρ_val) (hψ'_pos : 0 < ψ'_val) (h16 : 16 * ψ'_val ≤ ρ_val)
    (hρ_lt : ρ_val < min (r_B / 16) (min r_ahl r_sc / 16))
    (hC_ahl : 0 < C_ahl) (hc_sc : 0 < c_sc)
    (hAhl : ∀ y ∈ U, ∀ r : ℝ, 0 < r → Metric.ball y r ⊆ U → r < r_ahl →
      ENNReal.ofReal (C_ahl⁻¹ * r ^ δ) ≤ ν (Metric.ball y r) ∧
        ν (Metric.ball y r) ≤ ENNReal.ofReal (C_ahl * r ^ δ))
    (hSc : ∀ y ∈ R_α ∩ U, ∀ r ε : ℝ, 0 < ε → ε < r → Metric.ball y r ⊆ U → r < r_sc →
      ENNReal.ofReal (c_sc⁻¹ * r ^ (δ * κ) * ε ^ (δ * (1 - κ))) ≤
        ν (Metric.ball y r ∩ Metric.thickening ε R_α) ∧
      ν (Metric.ball y r ∩ Metric.thickening ε R_α) ≤
        ENNReal.ofReal (c_sc * r ^ (δ * κ) * ε ^ (δ * (1 - κ)))) :
    ∃ C : Finset Y,
      (∀ z ∈ C, z ∈ R_α) ∧
      (C : Set Y).PairwiseDisjoint (fun z ↦ Metric.ball z ψ'_val) ∧
      (∀ z ∈ C, Metric.ball z (5 * ψ'_val) ⊆ Metric.ball x ρ_val) ∧
      (C_ahl * c_sc)⁻¹ * (2 : ℝ) ^ (-(δ * κ)) * (5 : ℝ) ^ (-δ) *
          (ρ_val / ψ'_val) ^ (δ * κ) ≤ (C.card : ℝ) ∧
      (C.card : ℝ) ≤ C_ahl * c_sc * (ρ_val / ψ'_val) ^ (δ * κ) := by
  classical
  let T : Set Y := {z ∈ R_α | (Metric.ball z ψ'_val ∩ Metric.ball x (ρ_val / 2)).Nonempty}
  obtain ⟨u, hu_sub, hu_disj, hu_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball T id (fun _ ↦ ψ'_val) ψ'_val
      (fun _ _ ↦ le_rfl) 5 (by norm_num)
  have h5_sub_x : ∀ z ∈ T, Metric.ball z (5 * ψ'_val) ⊆ Metric.ball x ρ_val := by
    intro z hz y hy
    obtain ⟨w, hwz, hwx⟩ := hz.2
    rw [Metric.mem_ball] at hy hwz hwx ⊢
    have htri : dist y x ≤ dist y z + dist w z + dist w x :=
      (dist_triangle _ w _).trans (add_le_add_left (dist_triangle_right _ _ _) _)
    linarith
  have hxρ_sub_U : Metric.ball x ρ_val ⊆ U := by
    intro y hy
    rw [Metric.mem_ball] at hx_B hy
    have hρ_B : ρ_val < r_B / 16 := hρ_lt.trans_le (min_le_left _ _)
    exact hU_sub (Metric.mem_ball.mpr ((dist_triangle y x x₀).trans_lt (by linarith)))
  have hx_U : x ∈ U := hxρ_sub_U (Metric.mem_ball_self hρ_pos)
  have h_sub_U : ∀ z ∈ T, Metric.ball z ψ'_val ⊆ U := fun z hz ↦
    (Metric.ball_subset_ball (by linarith [hψ'_pos])).trans ((h5_sub_x z hz).trans hxρ_sub_U)
  have h_5sub_U : ∀ z ∈ T, Metric.ball z (5 * ψ'_val) ⊆ U := fun z hz ↦
    (h5_sub_x z hz).trans hxρ_sub_U
  have h_z_U : ∀ z ∈ T, z ∈ U := fun z hz ↦ h_sub_U z hz (Metric.mem_ball_self hψ'_pos)
  have hρ_ahl : ρ_val < r_ahl := by
    have h1 := (hρ_lt.trans_le (min_le_right _ _)).trans_le
      (div_le_div_of_nonneg_right (min_le_left r_ahl r_sc) (by norm_num))
    linarith [hρ_pos]
  have hρ_sc : ρ_val < r_sc := by
    have h1 := (hρ_lt.trans_le (min_le_right _ _)).trans_le
      (div_le_div_of_nonneg_right (min_le_right r_ahl r_sc) (by norm_num))
    linarith [hρ_pos]
  have hψ'_ahl : ψ'_val < r_ahl := by linarith
  have h5ψ'_ahl : 5 * ψ'_val < r_ahl := by linarith
  have hψ'_lt_ρ : ψ'_val < ρ_val := by linarith
  have hψ'_lt_half : ψ'_val < ρ_val / 2 := by linarith
  let m₀ : ℝ := C_ahl⁻¹ * ψ'_val ^ δ
  have hm₀_pos : 0 < m₀ := mul_pos (inv_pos.mpr hC_ahl) (Real.rpow_pos_of_pos hψ'_pos δ)
  let E := Metric.ball x ρ_val ∩ Metric.thickening ψ'_val R_α
  have hE_up : ν E ≤ ENNReal.ofReal (c_sc * ρ_val ^ (δ * κ) * ψ'_val ^ (δ * (1 - κ))) :=
    (hSc x ⟨hx_R, hx_U⟩ ρ_val ψ'_val hψ'_pos hψ'_lt_ρ hxρ_sub_U hρ_sc).2
  have hE_ne : ν E ≠ ⊤ := (hE_up.trans_lt ENNReal.ofReal_lt_top).ne
  have hm₀_low : ∀ z ∈ u, ENNReal.ofReal m₀ ≤ ν (Metric.ball z ψ'_val) := fun z hz ↦
    (hAhl z (h_z_U z (hu_sub hz)) ψ'_val hψ'_pos (h_sub_U z (hu_sub hz)) hψ'_ahl).1
  have hu_sub_E : ∀ z ∈ u, Metric.ball z ψ'_val ⊆ E := fun z hz ↦ by
    intro y hy
    have hzT := hu_sub hz
    refine ⟨h5_sub_x z hzT (Metric.ball_subset_ball (by linarith) hy), ?_⟩
    exact Metric.mem_thickening_iff.mpr ⟨z, hzT.1, Metric.mem_ball.mp hy⟩
  obtain ⟨C, hC_coe, hC_card_mul⟩ := finset_of_pairwiseDisjoint_measure_ge hm₀_pos hE_ne
    hu_disj (fun _ _ ↦ Metric.isOpen_ball.measurableSet) hu_sub_E hm₀_low
  have hE_real_le : ν.real E ≤ c_sc * ρ_val ^ (δ * κ) * ψ'_val ^ (δ * (1 - κ)) := by
    have hnn : 0 ≤ c_sc * ρ_val ^ (δ * κ) * ψ'_val ^ (δ * (1 - κ)) :=
      mul_nonneg (mul_nonneg hc_sc.le (Real.rpow_nonneg hρ_pos.le _))
        (Real.rpow_nonneg hψ'_pos.le _)
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE_up
    rwa [← Measure.real_def, ENNReal.toReal_ofReal hnn] at htoReal
  have hC_le : (C.card : ℝ) ≤ C_ahl * c_sc * (ρ_val / ψ'_val) ^ (δ * κ) := by
    have h1 : (C.card : ℝ) ≤ (c_sc * ρ_val ^ (δ * κ) * ψ'_val ^ (δ * (1 - κ))) / m₀ :=
      (le_div_iff₀ hm₀_pos).mpr (hC_card_mul.trans hE_real_le)
    refine h1.trans_eq ?_
    simp only [m₀]
    rw [Real.div_rpow hρ_pos.le hψ'_pos.le,
      show δ * (1 - κ) = δ - δ * κ by ring, Real.rpow_sub hψ'_pos]
    have hCne : C_ahl ≠ 0 := hC_ahl.ne'
    have hψd : ψ'_val ^ δ ≠ 0 := (Real.rpow_pos_of_pos hψ'_pos δ).ne'
    have hψdk : ψ'_val ^ (δ * κ) ≠ 0 := (Real.rpow_pos_of_pos hψ'_pos (δ * κ)).ne'
    field_simp [hCne, hψd, hψdk]
  have hcov_half : Metric.ball x (ρ_val / 2) ∩ Metric.thickening ψ'_val R_α ⊆
      ⋃ z ∈ C, Metric.ball z (5 * ψ'_val) := by
    intro y ⟨hy_half, hy_nbd⟩
    obtain ⟨z, hzR, hyz⟩ := mem_thickening_iff_exists_mem_ball.mp hy_nbd
    have hzT : z ∈ T := ⟨hzR, ⟨y, hyz, hy_half⟩⟩
    obtain ⟨b, hbu, hsub⟩ := hu_cov z hzT
    rw [← hC_coe] at hbu
    exact Set.mem_biUnion hbu (hsub hyz)
  have hhalf_sub_U : Metric.ball x (ρ_val / 2) ⊆ U :=
    (Metric.ball_subset_ball (by linarith)).trans hxρ_sub_U
  have hhalf_low : ENNReal.ofReal (c_sc⁻¹ * (ρ_val / 2) ^ (δ * κ) * ψ'_val ^ (δ * (1 - κ))) ≤
      ν (Metric.ball x (ρ_val / 2) ∩ Metric.thickening ψ'_val R_α) :=
    (hSc x ⟨hx_R, hx_U⟩ (ρ_val / 2) ψ'_val hψ'_pos hψ'_lt_half hhalf_sub_U
      (by linarith)).1
  have h5_up : ν (⋃ z ∈ C, Metric.ball z (5 * ψ'_val)) ≤
      (C.card : ℝ≥0∞) * ENNReal.ofReal (C_ahl * (5 * ψ'_val) ^ δ) := by
    calc ν (⋃ z ∈ C, Metric.ball z (5 * ψ'_val))
        ≤ ∑ z ∈ C, ν (Metric.ball z (5 * ψ'_val)) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _z ∈ C, ENNReal.ofReal (C_ahl * (5 * ψ'_val) ^ δ) := by
          refine Finset.sum_le_sum fun z hz ↦ ?_
          have hzT := hu_sub (by rwa [← hC_coe])
          exact (hAhl z (h_z_U z hzT) (5 * ψ'_val) (mul_pos (by norm_num) hψ'_pos)
            (h_5sub_U z hzT) h5ψ'_ahl).2
      _ = (C.card : ℝ≥0∞) * ENNReal.ofReal (C_ahl * (5 * ψ'_val) ^ δ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hdenom_pos : 0 < C_ahl * (5 * ψ'_val) ^ δ :=
    mul_pos hC_ahl (Real.rpow_pos_of_pos (mul_pos (by norm_num) hψ'_pos) δ)
  have hlow_real : c_sc⁻¹ * (ρ_val / 2) ^ (δ * κ) * ψ'_val ^ (δ * (1 - κ)) ≤
      (C.card : ℝ) * (C_ahl * (5 * ψ'_val) ^ δ) := by
    have henn := hhalf_low.trans ((measure_mono hcov_half).trans h5_up)
    have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      ENNReal.ofReal_ne_top) henn
    have hnn : 0 ≤ c_sc⁻¹ * (ρ_val / 2) ^ (δ * κ) * ψ'_val ^ (δ * (1 - κ)) :=
      mul_nonneg (mul_nonneg (inv_nonneg.mpr hc_sc.le) (Real.rpow_nonneg (half_pos hρ_pos).le _))
        (Real.rpow_nonneg hψ'_pos.le _)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hdenom_pos.le,
      ENNReal.toReal_ofReal hnn] at htoReal
  have hC_ge : (C_ahl * c_sc)⁻¹ * (2 : ℝ) ^ (-(δ * κ)) * (5 : ℝ) ^ (-δ) *
      (ρ_val / ψ'_val) ^ (δ * κ) ≤ (C.card : ℝ) := by
    refine ((div_le_iff₀ hdenom_pos).mpr hlow_real).trans_eq' ?_
    rw [Real.div_rpow hρ_pos.le zero_le_two, Real.div_rpow hρ_pos.le hψ'_pos.le,
      Real.mul_rpow (by norm_num) hψ'_pos.le, Real.rpow_neg zero_le_two,
      Real.rpow_neg (by norm_num), show δ * (1 - κ) = δ - δ * κ by ring, Real.rpow_sub hψ'_pos]
    have hCne : C_ahl ≠ 0 := hC_ahl.ne'
    have hscne : c_sc ≠ 0 := hc_sc.ne'
    have h2ne : (2 : ℝ) ^ (δ * κ) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
    have h5ne : (5 : ℝ) ^ δ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hψd : ψ'_val ^ δ ≠ 0 := (Real.rpow_pos_of_pos hψ'_pos δ).ne'
    have hψdk : ψ'_val ^ (δ * κ) ≠ 0 := (Real.rpow_pos_of_pos hψ'_pos (δ * κ)).ne'
    field_simp [hCne, hscne, h2ne, h5ne, hψd, hψdk]
  exact ⟨C, fun z hz ↦ (hu_sub (by rwa [← hC_coe])).1, hu_disj.subset (by rw [hC_coe]),
    fun z hz ↦ h5_sub_x z (hu_sub (by rwa [← hC_coe])), hC_ge, hC_le⟩

/-- Step 3 big-rectangle hitting bound: given a disjoint family `A_hit` of level-`n` big rectangles
of side lengths `ρ_n` intersecting a fixed level-`m` shrunk rectangle `rectBall z ψ'_m`, the
cardinality of `A_hit` is bounded by `C_ahl^(2d) * (∏_i 3^{δ_i}) * ∏_{i : ρ_n i ≤ ψ'_m i}
(ψ'_m i / ρ_n i)^{δ_i}`. -/
theorem card_bigRect_inter_le {d : ℕ} {X : Fin d → Type*} [∀ i, PseudoMetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    {μ : ∀ i : Fin d, Measure (X i)} [∀ i, IsFiniteMeasure (μ i)]
    {ι : Type*} {A_hit : Finset ι} {c : ι → ∀ i : Fin d, X i}
    {z x₀ : ∀ i : Fin d, X i} {ρ_n ψ'_m δ : Fin d → ℝ} {U : ∀ i : Fin d, Set (X i)}
    {r_B C_ahl r_ahl : ℝ} (hC_ahl : 0 < C_ahl)
    (hU_sub : ∀ i, Metric.ball (x₀ i) (2 * r_B) ⊆ U i)
    (hz_B : ∀ i, z i ∈ Metric.ball (x₀ i) r_B)
    (hρ_pos : ∀ i, 0 < ρ_n i)
    (hρ_small : ∀ i, ρ_n i < min (r_B / 16) (r_ahl / 16))
    (hψ'_small : ∀ i, ψ'_m i < min (r_B / 16) (r_ahl / 16))
    (hdisj : (A_hit : Set ι).PairwiseDisjoint (fun p ↦ rectBall (c p) ρ_n))
    (hhit : ∀ p ∈ A_hit, (rectBall z ψ'_m ∩ rectBall (c p) ρ_n).Nonempty)
    (hAhl : ∀ i, ∀ y ∈ U i, ∀ r : ℝ, 0 < r → Metric.ball y r ⊆ U i → r < r_ahl →
      ENNReal.ofReal (C_ahl⁻¹ * r ^ δ i) ≤ μ i (Metric.ball y r) ∧
        μ i (Metric.ball y r) ≤ ENNReal.ofReal (C_ahl * r ^ δ i)) :
    (A_hit.card : ℝ) ≤ C_ahl ^ (2 * d) * (∏ i : Fin d, (3 : ℝ) ^ δ i) *
      ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ ρ_n i ≤ ψ'_m i), (ψ'_m i / ρ_n i) ^ δ i := by
  classical
  let ε : Fin d → ℝ := fun i ↦ max (ψ'_m i) (ρ_n i)
  have hε_pos : ∀ i, 0 < ε i := fun i ↦ lt_of_lt_of_le (hρ_pos i) (le_max_right _ _)
  have hε_small : ∀ i, ε i < min (r_B / 16) (r_ahl / 16) := fun i ↦
    max_lt (hψ'_small i) (hρ_small i)
  let H : Set (∀ i : Fin d, X i) := rectBall z (fun i ↦ 3 * ε i)
  have hH_sub_U : ∀ i, Metric.ball (z i) (3 * ε i) ⊆ U i := fun i y hy ↦ by
    have h1 := Metric.mem_ball.mp hy
    have h2 := Metric.mem_ball.mp (hz_B i)
    have h3 : ε i < r_B / 16 := (hε_small i).trans_le (min_le_left _ _)
    exact hU_sub i (Metric.mem_ball.mpr
      ((dist_triangle y (z i) (x₀ i)).trans_lt (by linarith [hε_pos i])))
  have h_sub_H : ∀ p ∈ A_hit, rectBall (c p) ρ_n ⊆ H := fun p hp y hy ↦ by
    obtain ⟨w, hwz, hwp⟩ := hhit p hp
    refine mem_rectBall_iff.mpr fun i ↦ Metric.mem_ball.mpr ?_
    have h1 : dist (y i) (c p i) < ρ_n i := Metric.mem_ball.mp (mem_rectBall_iff.mp hy i)
    have h2 : dist (w i) (c p i) < ρ_n i := Metric.mem_ball.mp (mem_rectBall_iff.mp hwp i)
    have h3 : dist (w i) (z i) < ψ'_m i := Metric.mem_ball.mp (mem_rectBall_iff.mp hwz i)
    have htri : dist (y i) (z i) ≤
        dist (y i) (c p i) + dist (w i) (c p i) + dist (w i) (z i) :=
      (dist_triangle _ (w i) _).trans (add_le_add_left (dist_triangle_right _ _ _) _)
    have hle1 : ρ_n i ≤ ε i := le_max_right _ _
    have hle2 : ψ'_m i ≤ ε i := le_max_left _ _
    linarith
  have h_c_sub_U : ∀ p ∈ A_hit, ∀ i, Metric.ball (c p i) (ρ_n i) ⊆ U i := fun p hp i y hy ↦ by
    have hyH : Function.update (c p) i y ∈ H := h_sub_H p hp <| mem_rectBall_iff.mpr fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa using hy
      · simp [hj, Metric.mem_ball_self (hρ_pos j)]
    have hyi : y ∈ Metric.ball (z i) (3 * ε i) := by simpa using mem_rectBall_iff.mp hyH i
    exact hH_sub_U i hyi
  let m₀ : ℝ := ∏ i : Fin d, C_ahl⁻¹ * ρ_n i ^ δ i
  have hm₀_pos : 0 < m₀ := Finset.prod_pos fun i _ ↦
    mul_pos (inv_pos.mpr hC_ahl) (Real.rpow_pos_of_pos (hρ_pos i) _)
  have hlow : ∀ p ∈ A_hit, ENNReal.ofReal m₀ ≤ Measure.pi μ (rectBall (c p) ρ_n) := fun p hp ↦ by
    rw [measure_pi_rectBall, ENNReal.ofReal_prod_of_nonneg fun i _ ↦
      mul_nonneg (inv_nonneg.mpr hC_ahl.le) (Real.rpow_nonneg (hρ_pos i).le _)]
    refine Finset.prod_le_prod fun i _ ↦ (hAhl i (c p i)
      (h_c_sub_U p hp i (Metric.mem_ball_self (hρ_pos i))) (ρ_n i) (hρ_pos i)
      (h_c_sub_U p hp i) (by
        have := (hρ_small i).trans_le (min_le_right _ _)
        linarith [hρ_pos i])).1
  have hH_up : Measure.pi μ H ≤ ENNReal.ofReal (∏ i : Fin d, C_ahl * (3 * ε i) ^ δ i) := by
    dsimp only [H]
    rw [measure_pi_rectBall, ENNReal.ofReal_prod_of_nonneg fun i _ ↦
      mul_nonneg hC_ahl.le (Real.rpow_nonneg (mul_pos (by norm_num) (hε_pos i)).le _)]
    refine Finset.prod_le_prod fun i _ ↦ (hAhl i (z i)
      (hH_sub_U i (Metric.mem_ball_self (mul_pos (by norm_num) (hε_pos i))))
      (3 * ε i) (mul_pos (by norm_num) (hε_pos i)) (hH_sub_U i) ?_).2
    have := (hε_small i).trans_le (min_le_right _ _)
    linarith [hε_pos i]
  have hle_enn : (A_hit.card : ℝ≥0∞) * ENNReal.ofReal m₀ ≤
      ENNReal.ofReal (∏ i : Fin d, C_ahl * (3 * ε i) ^ δ i) := calc
    (A_hit.card : ℝ≥0∞) * ENNReal.ofReal m₀
        = ∑ _p ∈ A_hit, ENNReal.ofReal m₀ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ A_hit, Measure.pi μ (rectBall (c p) ρ_n) := Finset.sum_le_sum hlow
    _ = Measure.pi μ (⋃ p ∈ A_hit, rectBall (c p) ρ_n) :=
        (measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_rectBall _ _).symm
    _ ≤ Measure.pi μ H := measure_mono (iUnion₂_subset h_sub_H)
    _ ≤ ENNReal.ofReal (∏ i : Fin d, C_ahl * (3 * ε i) ^ δ i) := hH_up
  have hle_real : (A_hit.card : ℝ) * m₀ ≤ ∏ i : Fin d, C_ahl * (3 * ε i) ^ δ i := by
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hm₀_pos.le,
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦
        mul_nonneg hC_ahl.le (Real.rpow_nonneg (mul_pos (by norm_num) (hε_pos i)).le _))] at htoReal
  refine ((le_div_iff₀ hm₀_pos).mpr hle_real).trans_eq ?_
  have hC_prod : C_ahl ^ (2 * d) = ∏ _i : Fin d, C_ahl ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
  have hratio_eq : ∀ i ∈ Finset.univ.filter (fun i : Fin d ↦ ρ_n i ≤ ψ'_m i),
      (ε i / ρ_n i) ^ δ i = (ψ'_m i / ρ_n i) ^ δ i := fun i hi ↦ by
    have hle : ρ_n i ≤ ψ'_m i := (Finset.mem_filter.mp hi).2
    rw [show ε i = ψ'_m i from max_eq_left hle]
  have hratio' : (∏ i : Fin d, (ε i / ρ_n i) ^ δ i) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ ρ_n i ≤ ψ'_m i), (ψ'_m i / ρ_n i) ^ δ i := by
    rw [← Finset.prod_congr rfl hratio_eq]
    symm
    refine Finset.prod_subset (Finset.filter_subset _ _) (fun i _ hi ↦ ?_)
    have hlt : ψ'_m i < ρ_n i := by simpa using hi
    rw [show ε i = ρ_n i from max_eq_right hlt.le, div_self (hρ_pos i).ne', Real.one_rpow]
  rw [← hratio', hC_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  dsimp only [m₀]
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Real.mul_rpow (by norm_num) (hε_pos i).le, Real.div_rpow (hε_pos i).le (hρ_pos i).le]
  have hCne : C_ahl ≠ 0 := hC_ahl.ne'
  have hρne : ρ_n i ^ δ i ≠ 0 := (Real.rpow_pos_of_pos (hρ_pos i) _).ne'
  field_simp [hCne, hρne]

/-- Algebraic identity equating the two correlation factorizations (`\eqref{e3}` and `\eqref{e4}`)
in Step 3 of the proof of the rectangular measure theorem. -/
theorem step3_e3_eq_e4 {d : ℕ} (I₁ I₂ : Finset (Fin d))
    (hpart : ∀ i : Fin d, i ∈ I₁ ↔ i ∉ I₂)
    {a_m a_n b_m b_n e : Fin d → ℝ}
    (ha_m : ∀ i, 0 < a_m i) (ha_n : ∀ i, 0 < a_n i)
    (hb_m : ∀ i, 0 < b_m i) (hb_n : ∀ i, 0 < b_n i) :
    (∏ i ∈ I₁, (a_m i / b_m i) ^ e i) * (∏ i ∈ I₂, (b_n i / b_m i) ^ e i) *
        (∏ i : Fin d, (a_n i / b_n i) ^ e i) =
      (∏ i : Fin d, (a_m i / b_m i) ^ e i) * (∏ i ∈ I₂, (a_n i / a_m i) ^ e i) *
        (∏ i ∈ I₁, (a_n i / b_n i) ^ e i) := by
  have hdisj : Disjoint I₁ I₂ := Finset.disjoint_left.mpr fun i hi ↦ (hpart i).mp hi
  have huniv : I₁ ∪ I₂ = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hi : i ∈ I₂
    · exact Or.inr hi
    · exact Or.inl ((hpart i).mpr hi)
  have hsplit : ∀ f : Fin d → ℝ,
      ∏ i : Fin d, f i = (∏ i ∈ I₁, f i) * (∏ i ∈ I₂, f i) := fun f ↦ by
    rw [← huniv, Finset.prod_union hdisj]
  rw [hsplit (fun i ↦ (a_n i / b_n i) ^ e i), hsplit (fun i ↦ (a_m i / b_m i) ^ e i)]
  have hI₂ : (∏ i ∈ I₂, (b_n i / b_m i) ^ e i) * (∏ i ∈ I₂, (a_n i / b_n i) ^ e i) =
      (∏ i ∈ I₂, (a_m i / b_m i) ^ e i) * (∏ i ∈ I₂, (a_n i / a_m i) ^ e i) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Real.div_rpow (hb_n i).le (hb_m i).le, Real.div_rpow (ha_n i).le (hb_n i).le,
      Real.div_rpow (ha_m i).le (hb_m i).le, Real.div_rpow (ha_n i).le (ha_m i).le]
    have h1 : (b_n i ^ e i) ≠ 0 := (Real.rpow_pos_of_pos (hb_n i) _).ne'
    have h2 : (a_m i ^ e i) ≠ 0 := (Real.rpow_pos_of_pos (ha_m i) _).ne'
    have h3 : (b_m i ^ e i) ≠ 0 := (Real.rpow_pos_of_pos (hb_m i) _).ne'
    field_simp [h1, h2, h3]
  calc (∏ i ∈ I₁, (a_m i / b_m i) ^ e i) * (∏ i ∈ I₂, (b_n i / b_m i) ^ e i) *
        ((∏ i ∈ I₁, (a_n i / b_n i) ^ e i) * (∏ i ∈ I₂, (a_n i / b_n i) ^ e i))
      = (∏ i ∈ I₁, (a_m i / b_m i) ^ e i) *
          ((∏ i ∈ I₂, (b_n i / b_m i) ^ e i) * (∏ i ∈ I₂, (a_n i / b_n i) ^ e i)) *
          (∏ i ∈ I₁, (a_n i / b_n i) ^ e i) := by ring
    _ = (∏ i ∈ I₁, (a_m i / b_m i) ^ e i) *
          ((∏ i ∈ I₂, (a_m i / b_m i) ^ e i) * (∏ i ∈ I₂, (a_n i / a_m i) ^ e i)) *
          (∏ i ∈ I₁, (a_n i / b_n i) ^ e i) := by rw [hI₂]
    _ = (∏ i ∈ I₁, (a_m i / b_m i) ^ e i) * (∏ i ∈ I₂, (a_m i / b_m i) ^ e i) *
          (∏ i ∈ I₂, (a_n i / a_m i) ^ e i) * (∏ i ∈ I₁, (a_n i / b_n i) ^ e i) := by ring

/-- Step 3 coordinatewise intersection measure bound: the sum of `ν.real (B(z, ψ'_m) ∩ B(z', ψ'_n))`
over a disjoint family `C'_i` of level-`n` shrunk balls inside `B(x', ρ_n)` is bounded by
`c_sc * ρ_n^{δ κ} * ψ'_n^{δ(1 - κ)}` when `ρ_n ≤ ψ'_m`, and by
`max (c_sc * 5^{δ κ}) C_ahl * ψ'_m^{δ κ} * ψ'_n^{δ(1 - κ)}` when `ψ'_m < ρ_n`. -/
theorem step3_coord_inter_le {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {R_α' U : Set Y} {C'_i : Finset Y} {x' z x₀ : Y}
    {r_B ρ_n ψ'_m ψ'_n δ κ C_ahl r_ahl c_sc r_sc : ℝ}
    (hU_sub : Metric.ball x₀ (2 * r_B) ⊆ U)
    (hρ_n_pos : 0 < ρ_n) (hψ'_m_pos : 0 < ψ'_m) (hψ'_n_pos : 0 < ψ'_n)
    (h16_n : 16 * ψ'_n ≤ ρ_n) (hρ_n_lt : ρ_n < min (r_B / 16) (min r_ahl r_sc / 16))
    (hψ'_m_lt_ahl : ψ'_m < r_ahl)
    (hx'_R : x' ∈ R_α') (hx'_B : x' ∈ Metric.ball x₀ r_B)
    (hz_U : Metric.ball z ψ'_m ⊆ U)
    (hC'_R : ∀ z' ∈ C'_i, z' ∈ R_α')
    (hC'_disj : (C'_i : Set Y).PairwiseDisjoint (fun z' ↦ Metric.ball z' ψ'_n))
    (hC'_sub : ∀ z' ∈ C'_i, Metric.ball z' (5 * ψ'_n) ⊆ Metric.ball x' ρ_n)
    (hδ : 0 ≤ δ) (hκ1 : κ < 1) (hC_ahl : 0 < C_ahl) (hc_sc : 0 < c_sc)
    (hAhl : ∀ y ∈ U, ∀ r : ℝ, 0 < r → Metric.ball y r ⊆ U → r < r_ahl →
      ENNReal.ofReal (C_ahl⁻¹ * r ^ δ) ≤ ν (Metric.ball y r) ∧
        ν (Metric.ball y r) ≤ ENNReal.ofReal (C_ahl * r ^ δ))
    (hSc : ∀ y ∈ R_α' ∩ U, ∀ r ε : ℝ, 0 < ε → ε < r → Metric.ball y r ⊆ U → r < r_sc →
      ENNReal.ofReal (c_sc⁻¹ * r ^ (δ * κ) * ε ^ (δ * (1 - κ))) ≤
        ν (Metric.ball y r ∩ Metric.thickening ε R_α') ∧
      ν (Metric.ball y r ∩ Metric.thickening ε R_α') ≤
        ENNReal.ofReal (c_sc * r ^ (δ * κ) * ε ^ (δ * (1 - κ)))) :
    ∑ z' ∈ C'_i, ν.real (Metric.ball z ψ'_m ∩ Metric.ball z' ψ'_n) ≤
      if ρ_n ≤ ψ'_m then c_sc * ρ_n ^ (δ * κ) * ψ'_n ^ (δ * (1 - κ))
      else max (c_sc * (5 : ℝ) ^ (δ * κ)) C_ahl * ψ'_m ^ (δ * κ) * ψ'_n ^ (δ * (1 - κ)) := by
  classical
  have hsum_eq : ∑ z' ∈ C'_i, ν.real (Metric.ball z ψ'_m ∩ Metric.ball z' ψ'_n) =
      ν.real (Metric.ball z ψ'_m ∩ ⋃ z' ∈ C'_i, Metric.ball z' ψ'_n) := by
    have hdisj : (C'_i : Set Y).PairwiseDisjoint
        (fun z' ↦ Metric.ball z ψ'_m ∩ Metric.ball z' ψ'_n) :=
      fun a ha b hb hab ↦ (hC'_disj ha hb hab).mono Set.inter_subset_right Set.inter_subset_right
    have heq := (measure_biUnion_finset (μ := ν) hdisj fun _ _ ↦
      (Metric.isOpen_ball.inter Metric.isOpen_ball).measurableSet).symm
    rw [← Set.inter_iUnion₂] at heq
    rw [Measure.real_def, ← heq, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    simp_rw [Measure.real_def]
  rw [hsum_eq]
  have hx'ρ_sub_U : Metric.ball x' ρ_n ⊆ U := fun y hy ↦ by
    rw [Metric.mem_ball] at hx'_B hy
    have hρ_B : ρ_n < r_B / 16 := hρ_n_lt.trans_le (min_le_left _ _)
    exact hU_sub (Metric.mem_ball.mpr ((dist_triangle y x' x₀).trans_lt (by linarith)))
  have hx'_U : x' ∈ U := hx'ρ_sub_U (Metric.mem_ball_self hρ_n_pos)
  have hρ_n_sc16 : ρ_n < r_sc / 16 :=
    (hρ_n_lt.trans_le (min_le_right _ _)).trans_le
      (div_le_div_of_nonneg_right (min_le_right r_ahl r_sc) (by norm_num))
  have hρ_n_sc : ρ_n < r_sc := by linarith
  split_ifs with hI₁
  · have hsub : Metric.ball z ψ'_m ∩ ⋃ z' ∈ C'_i, Metric.ball z' ψ'_n ⊆
        Metric.ball x' ρ_n ∩ Metric.thickening ψ'_n R_α' := by
      rintro y ⟨-, hyU⟩
      rw [Set.mem_iUnion₂] at hyU
      obtain ⟨z', hz', hyz'⟩ := hyU
      exact ⟨hC'_sub z' hz' (Metric.ball_subset_ball (by linarith) hyz'),
        Metric.mem_thickening_iff.mpr ⟨z', hC'_R z' hz', Metric.mem_ball.mp hyz'⟩⟩
    have hup := (measure_mono hsub).trans (hSc x' ⟨hx'_R, hx'_U⟩ ρ_n ψ'_n
      hψ'_n_pos (by linarith) hx'ρ_sub_U hρ_n_sc).2
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hup
    have hnn : 0 ≤ c_sc * ρ_n ^ (δ * κ) * ψ'_n ^ (δ * (1 - κ)) :=
      mul_nonneg (mul_nonneg hc_sc.le (Real.rpow_nonneg hρ_n_pos.le _))
        (Real.rpow_nonneg hψ'_n_pos.le _)
    rwa [← Measure.real_def, ENNReal.toReal_ofReal hnn] at htoReal
  · have hψ'_m_lt_ρ : ψ'_m < ρ_n := lt_of_not_ge hI₁
    rcases le_or_gt ψ'_n ψ'_m with h_nm | h_mn
    · let C'_hit := C'_i.filter (fun z' ↦ (Metric.ball z ψ'_m ∩ Metric.ball z' ψ'_n).Nonempty)
      rcases C'_hit.eq_empty_or_nonempty with h_empty | ⟨z'₀, hz'₀⟩
      · have hempty : Metric.ball z ψ'_m ∩ ⋃ z' ∈ C'_i, Metric.ball z' ψ'_n = ∅ := by
          ext y; simp only [Set.mem_inter_iff, Set.mem_iUnion₂, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hy1, z', hz', hy2⟩
          have hmem : z' ∈ C'_hit := Finset.mem_filter.mpr ⟨hz', y, hy1, hy2⟩
          rw [h_empty] at hmem; exact Finset.notMem_empty _ hmem
        rw [hempty, Measure.real_def, measure_empty, ENNReal.toReal_zero]
        exact mul_nonneg (mul_nonneg (le_trans (by positivity) (le_max_right _ _))
          (Real.rpow_nonneg hψ'_m_pos.le _)) (Real.rpow_nonneg hψ'_n_pos.le _)
      · have hz'₀_mem : z'₀ ∈ C'_i := (Finset.mem_filter.mp hz'₀).1
        have hz'₀_hit : (Metric.ball z ψ'_m ∩ Metric.ball z'₀ ψ'_n).Nonempty :=
          (Finset.mem_filter.mp hz'₀).2
        have hz'₀_x' : z'₀ ∈ Metric.ball x' ρ_n :=
          hC'_sub z'₀ hz'₀_mem (Metric.mem_ball_self (mul_pos (by norm_num) hψ'_n_pos))
        have hz'₀_U : z'₀ ∈ U := hx'ρ_sub_U hz'₀_x'
        have h5_sub_U : Metric.ball z'₀ (5 * ψ'_m) ⊆ U := fun y hy ↦ by
          rw [Metric.mem_ball] at hy hz'₀_x' hx'_B
          have hρ_B : ρ_n < r_B / 16 := hρ_n_lt.trans_le (min_le_left _ _)
          have htri1 : dist y x₀ ≤ dist y z'₀ + dist z'₀ x₀ := dist_triangle y z'₀ x₀
          have htri2 : dist z'₀ x₀ ≤ dist z'₀ x' + dist x' x₀ := dist_triangle z'₀ x' x₀
          exact hU_sub (Metric.mem_ball.mpr (by linarith))
        have hsub : Metric.ball z ψ'_m ∩ ⋃ z' ∈ C'_i, Metric.ball z' ψ'_n ⊆
            Metric.ball z'₀ (5 * ψ'_m) ∩ Metric.thickening ψ'_n R_α' := by
          rintro y ⟨hyz, hyU⟩
          rw [Set.mem_iUnion₂] at hyU
          obtain ⟨z', hz', hyz'⟩ := hyU
          obtain ⟨w₀, hw₀z, hw₀z'⟩ := hz'₀_hit
          rw [Metric.mem_ball] at hyz hw₀z hw₀z'
          refine ⟨Metric.mem_ball.mpr ?_,
            Metric.mem_thickening_iff.mpr ⟨z', hC'_R z' hz', Metric.mem_ball.mp hyz'⟩⟩
          have htri : dist y z'₀ ≤ dist y z + dist w₀ z + dist w₀ z'₀ :=
            (dist_triangle _ w₀ _).trans (add_le_add_left (dist_triangle_right _ _ _) _)
          linarith
        have h5_sc : 5 * ψ'_m < r_sc := by linarith
        have hψ'_n_lt : ψ'_n < 5 * ψ'_m := by linarith
        have hup := (measure_mono hsub).trans (hSc z'₀ ⟨hC'_R z'₀ hz'₀_mem, hz'₀_U⟩ (5 * ψ'_m)
          ψ'_n hψ'_n_pos hψ'_n_lt h5_sub_U h5_sc).2
        have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hup
        have hnn : 0 ≤ c_sc * (5 * ψ'_m) ^ (δ * κ) * ψ'_n ^ (δ * (1 - κ)) :=
          mul_nonneg (mul_nonneg hc_sc.le (Real.rpow_nonneg (by positivity) _))
            (Real.rpow_nonneg hψ'_n_pos.le _)
        rw [← Measure.real_def, ENNReal.toReal_ofReal hnn] at htoReal
        refine htoReal.trans ?_
        rw [Real.mul_rpow (by norm_num) hψ'_m_pos.le, ← mul_assoc]
        gcongr
        exact le_max_left _ _
    · have hz_U_pt : z ∈ U := hz_U (Metric.mem_ball_self hψ'_m_pos)
      have hup : ν (Metric.ball z ψ'_m ∩ ⋃ z' ∈ C'_i, Metric.ball z' ψ'_n) ≤
          ENNReal.ofReal (C_ahl * ψ'_m ^ δ) := (measure_mono Set.inter_subset_left).trans
        (hAhl z hz_U_pt ψ'_m hψ'_m_pos hz_U hψ'_m_lt_ahl).2
      have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hup
      have hnn : 0 ≤ C_ahl * ψ'_m ^ δ := mul_nonneg hC_ahl.le (Real.rpow_nonneg hψ'_m_pos.le _)
      rw [← Measure.real_def, ENNReal.toReal_ofReal hnn] at htoReal
      refine htoReal.trans ?_
      have he_nn : 0 ≤ δ * (1 - κ) := mul_nonneg hδ (sub_nonneg.mpr hκ1.le)
      have hpow_split : ψ'_m ^ δ = ψ'_m ^ (δ * κ) * ψ'_m ^ (δ * (1 - κ)) := by
        rw [← Real.rpow_add hψ'_m_pos]; congr 1; ring
      have hpow_mono : ψ'_m ^ (δ * (1 - κ)) ≤ ψ'_n ^ (δ * (1 - κ)) :=
        Real.rpow_le_rpow hψ'_m_pos.le h_mn.le he_nn
      rw [hpow_split, ← mul_assoc]
      refine mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg hψ'_m_pos.le _)) hpow_mono (Real.rpow_nonneg hψ'_m_pos.le _)
        (mul_nonneg (le_trans (by positivity) (le_max_right _ _))
          (Real.rpow_nonneg hψ'_m_pos.le _))

/-- Step 4 correlation summation via Chung–Erdős: if `∑ ν.real (E n) = ∞` and for all `m < n`,
`ν.real (E m ∩ E n) ≤ C₁ * B_meas⁻¹ * ν.real (E m) * ν.real (E n) + C₂ * η ^ (n - m) * ν.real (E n)`
(or with `ν.real (E m)` in the second term), then
`(3 * C₁)⁻¹ * B_meas ≤ ν.real (limsup E atTop)`. -/
theorem chung_erdos_of_pairwise_corr_bound {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] {E : ℕ → Set Ω}
    (hE : ∀ n, MeasurableSet (E n)) (hdiv : ¬ Summable (fun n ↦ ν.real (E n)))
    {B_meas C₁ C₂ η : ℝ} (hB : 0 < B_meas) (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂)
    (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hcorr : (∀ m n, m < n →
        ν.real (E m ∩ E n) ≤ C₁ * B_meas⁻¹ * ν.real (E m) * ν.real (E n) +
          C₂ * η ^ (n - m) * ν.real (E n)) ∨
      (∀ m n, m < n →
        ν.real (E m ∩ E n) ≤ C₁ * B_meas⁻¹ * ν.real (E m) * ν.real (E n) +
          C₂ * η ^ (n - m) * ν.real (E m))) :
    (3 * C₁)⁻¹ * B_meas ≤ ν.real (Filter.limsup E atTop) := by
  let a : ℕ → ℝ := fun n ↦ ν.real (E n)
  let S : ℕ → ℝ := fun N ↦ ∑ n ∈ Finset.range N, a n
  have ha_nn : ∀ n, 0 ≤ a n := fun _ ↦ ENNReal.toReal_nonneg
  have hS_top : Tendsto S atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg ha_nn).mp hdiv
  have hgeom : ∀ k : ℕ, ∑ j ∈ Finset.range k, η ^ (j + 1) ≤ (1 - η)⁻¹ := fun k ↦ by
    have h1 : ∑ j ∈ Finset.range k, η ^ (j + 1) = η * ∑ j ∈ Finset.range k, η ^ j := by
      simp_rw [pow_succ', Finset.mul_sum]
    have h2 : ∑ j ∈ Finset.range k, η ^ j ≤ (1 - η)⁻¹ := by
      rw [geom_sum_eq hη1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      have hpos : 0 < 1 - η := sub_pos.mpr hη1
      have hle1 : 1 - η ^ k ≤ 1 := sub_le_self 1 (pow_nonneg hη0 k)
      exact (div_le_div_of_nonneg_right hle1 hpos.le).trans_eq (one_div _)
    calc ∑ j ∈ Finset.range k, η ^ (j + 1)
        = η * ∑ j ∈ Finset.range k, η ^ j := h1
      _ ≤ 1 * (1 - η)⁻¹ := mul_le_mul hη1.le h2 (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hη0 _)
          zero_le_one
      _ = (1 - η)⁻¹ := one_mul _
  have hoff_le : ∀ N : ℕ,
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, (if m ≠ n then ν.real (E m ∩ E n) else 0) ≤
        2 * C₁ * B_meas⁻¹ * (S N) ^ 2 + 2 * C₂ * (1 - η)⁻¹ * S N := by
    intro N
    have hsplit : ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          (if m ≠ n then ν.real (E m ∩ E n) else 0) =
        2 * ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          (if m < n then ν.real (E m ∩ E n) else 0) := by
      have hpt : ∀ m n : ℕ, (if m ≠ n then ν.real (E m ∩ E n) else 0) =
          (if m < n then ν.real (E m ∩ E n) else 0) +
          (if n < m then ν.real (E n ∩ E m) else 0) := fun m n ↦ by
        rcases lt_trichotomy m n with hlt | rfl | hgt
        · simp [hlt.ne, hlt, hlt.not_gt]
        · simp
        · simp [hgt.ne', hgt, hgt.not_gt, Set.inter_comm]
      simp_rw [hpt, Finset.sum_add_distrib]
      have hswap : ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
            (if n < m then ν.real (E n ∩ E m) else 0) =
          ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
            (if m < n then ν.real (E m ∩ E n) else 0) := Finset.sum_comm
      rw [hswap, two_mul]
    rw [hsplit]
    have hquad : ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          (if m < n then C₁ * B_meas⁻¹ * a m * a n else 0) ≤ C₁ * B_meas⁻¹ * (S N) ^ 2 := by
      have hle : ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
            (if m < n then C₁ * B_meas⁻¹ * a m * a n else 0) ≤
          ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, C₁ * B_meas⁻¹ * a m * a n := by
        refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦ ?_
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (mul_nonneg (mul_nonneg hC₁.le (inv_nonneg.mpr hB.le)) (ha_nn m))
            (ha_nn n)
      refine hle.trans_eq ?_
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, S, sq]
    rcases hcorr with hρ | hψ
    · have hlin : ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
            (if m < n then C₂ * η ^ (n - m) * a n else 0) ≤ C₂ * (1 - η)⁻¹ * S N := by
        rw [Finset.sum_comm]
        have hswap : ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
              (if m < n then C₂ * η ^ (n - m) * a n else 0) =
            ∑ n ∈ Finset.range N, (C₂ * a n) *
              ∑ m ∈ Finset.range n, η ^ (n - m) := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hn_lt : n < N := Finset.mem_range.mp hn
          rw [Finset.mul_sum, ← Finset.sum_filter]
          have hfil : (Finset.range N).filter (fun m ↦ m < n) = Finset.range n := by
            ext m; simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.trans hn_lt, h⟩⟩
          rw [hfil]
          exact Finset.sum_congr rfl fun m _ ↦ by ring
        rw [hswap]
        calc ∑ n ∈ Finset.range N, (C₂ * a n) * ∑ m ∈ Finset.range n, η ^ (n - m)
            ≤ ∑ n ∈ Finset.range N, (C₂ * a n) * (1 - η)⁻¹ := by
              refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left ?_
                (mul_nonneg hC₂ (ha_nn n))
              have href : ∑ m ∈ Finset.range n, η ^ (n - m) =
                  ∑ j ∈ Finset.range n, η ^ (j + 1) := by
                rw [← Finset.sum_range_reflect (fun j ↦ η ^ (j + 1)) n]
                refine Finset.sum_congr rfl fun m hm ↦ ?_
                have hm_lt : m < n := Finset.mem_range.mp hm
                congr 1; omega
              rw [href]; exact hgeom n
          _ = C₂ * (1 - η)⁻¹ * S N := by
              simp_rw [← Finset.sum_mul, ← Finset.mul_sum, S]; ring
      have hterm : ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
            (if m < n then ν.real (E m ∩ E n) else 0) ≤
          (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
            (if m < n then C₁ * B_meas⁻¹ * a m * a n else 0)) +
          ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
            (if m < n then C₂ * η ^ (n - m) * a n else 0) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦ ?_
        split_ifs with hmn
        · exact hρ m n hmn
        · simp
      linarith
    · have hlin : ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
            (if m < n then C₂ * η ^ (n - m) * a m else 0) ≤ C₂ * (1 - η)⁻¹ * S N := by
        have hswap : ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
              (if m < n then C₂ * η ^ (n - m) * a m else 0) =
            ∑ m ∈ Finset.range N, (C₂ * a m) *
              ∑ n ∈ Finset.range N, (if m < n then η ^ (n - m) else 0) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          split_ifs <;> ring
        rw [hswap]
        calc ∑ m ∈ Finset.range N, (C₂ * a m) *
              ∑ n ∈ Finset.range N, (if m < n then η ^ (n - m) else 0)
            ≤ ∑ m ∈ Finset.range N, (C₂ * a m) * (1 - η)⁻¹ := by
              refine Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left ?_
                (mul_nonneg hC₂ (ha_nn m))
              have hm_lt : m < N := Finset.mem_range.mp hm
              have href : ∑ n ∈ Finset.range N, (if m < n then η ^ (n - m) else 0) =
                  ∑ j ∈ Finset.range (N - (m + 1)), η ^ (j + 1) := by
                rw [← Finset.sum_filter]
                refine Finset.sum_bij (fun n _ ↦ n - (m + 1)) ?_ ?_ ?_ ?_
                · intro n hn
                  rw [Finset.mem_filter, Finset.mem_range] at hn
                  rw [Finset.mem_range]; omega
                · intro n₁ hn₁ n₂ hn₂ heq
                  rw [Finset.mem_filter] at hn₁ hn₂; omega
                · intro j hj
                  rw [Finset.mem_range] at hj
                  exact ⟨j + (m + 1), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
                    by omega⟩, by omega⟩
                · intro n hn
                  rw [Finset.mem_filter] at hn
                  congr 1; omega
              rw [href]; exact hgeom (N - (m + 1))
          _ = C₂ * (1 - η)⁻¹ * S N := by
              simp_rw [← Finset.sum_mul, ← Finset.mul_sum, S]; ring
      have hterm : ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
            (if m < n then ν.real (E m ∩ E n) else 0) ≤
          (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
            (if m < n then C₁ * B_meas⁻¹ * a m * a n else 0)) +
          ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
            (if m < n then C₂ * η ^ (n - m) * a m else 0) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦ ?_
        split_ifs with hmn
        · exact hψ m n hmn
        · simp
      linarith
  have hfreq : ∃ᶠ N : ℕ in atTop,
      ((3 * C₁)⁻¹ * B_meas) * (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        if m ≠ n then ν.real (E m ∩ E n) else 0) ≤ (S N) ^ 2 := by
    have hcoeff_pos : 0 < C₁ * B_meas⁻¹ := mul_pos hC₁ (inv_pos.mpr hB)
    have hev : ∀ᶠ N in atTop,
        0 < S N ∧ 2 * C₂ * (1 - η)⁻¹ ≤ C₁ * B_meas⁻¹ * S N :=
      (hS_top.eventually_gt_atTop 0).and
        ((hS_top.const_mul_atTop hcoeff_pos).eventually_ge_atTop (2 * C₂ * (1 - η)⁻¹))
    refine hev.frequently.mono fun N ⟨hSN_pos, hlin⟩ ↦ ?_
    have hlin2 : 2 * C₂ * (1 - η)⁻¹ * S N ≤ C₁ * B_meas⁻¹ * (S N) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hlin hSN_pos.le
      simpa [sq, mul_assoc] using hmul
    have hoff2 : ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          (if m ≠ n then ν.real (E m ∩ E n) else 0) ≤ 3 * C₁ * B_meas⁻¹ * (S N) ^ 2 := by
      linarith [hoff_le N]
    have hfac_pos : 0 ≤ (3 * C₁)⁻¹ * B_meas := mul_nonneg (inv_nonneg.mpr (by linarith)) hB.le
    calc ((3 * C₁)⁻¹ * B_meas) * (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          if m ≠ n then ν.real (E m ∩ E n) else 0)
        ≤ ((3 * C₁)⁻¹ * B_meas) * (3 * C₁ * B_meas⁻¹ * (S N) ^ 2) :=
          mul_le_mul_of_nonneg_left hoff2 hfac_pos
      _ = (S N) ^ 2 := by
          have hC₁ne : (3 * C₁) ≠ 0 := by linarith
          have hBne : B_meas ≠ 0 := hB.ne'
          field_simp [hC₁ne, hBne]
  exact chung_erdos_le_measureReal_limsup_of_frequently hE hdiv hfreq

end MainTheoremSteps

end Papers.arxiv_2303_17134
