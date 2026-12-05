module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pourya Behmandpoor, Mark Eisen, Panagiotis
   Patrinos, Marc Moonen, "A Deep Learning Based Resource Allocator for Communication Networks
   with Dynamic User Utility Demands", arXiv:2311.04600 (v1), https://arxiv.org/abs/2311.04600,
   DOI: https://doi.org/10.1109/TWC.2025.3592774. Original paper copyright (c) 2025 IEEE / the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04600.Defs

import Papers.arxiv_2311_04600.OneStepBounds

/-!
# Subsequential Convergence of ALCOR (arXiv:2311.04600)

This module proves the main convergence theorem (`thm:conv`) of the ALCOR stochastic
extragradient-like algorithm from Behmandpoor, Eisen, Patrinos, and Moonen (`arXiv:2311.04600v1`)
under standard Lean axioms:

* `alcorA_gt_three`: Strict lower bound `3 < alcorA αMax γ L_F` on the Lyapunov constant.
* `infDist_zero_inclusionOp_sq_eq`: Closed-form coordinate expression for
  `Metric.infDist 0 (inclusionOp F x) ^ 2` on the nonnegative orthant, establishing measurability
  and integrability of the squared inclusion residual automatically.
* `expectedLyapunov` and `expectedLyapunov_step_descent`: The stochastic Lyapunov function and its
  one-step expected descent inequality (`eq:lyapunov`, `eq:descent:final`).
* `alcor_weighted_residual_bound`: Telescoped weighted average bound on the forward-backward
  residual `E[‖h^k - H(λ^k)‖²]` (`eq:descent:proof`).
* `alcor_subsequential_convergence` and `alcor_subsequential_convergence_detInit`: Main
  subsequential convergence estimate (`thm:conv`, `eq:conv`) for general `L²` random and
  deterministic initial iterates.
-/

namespace Papers.arxiv_2311_04600

open MeasureTheory (StronglyMeasurable Measure)
open scoped InnerProductSpace BigOperators MeasureTheory

public section

/-! ### Parameter Algebra for the Lyapunov Recursion -/

/-- The Lyapunov constant `alcorA` strictly exceeds `3` whenever `0 < αMax < 1`, `0 ≤ L_F`,
`0 < γ`, and `γ * L_F < 1`. -/
theorem alcorA_gt_three {αMax γ L_F : ℝ}
    (hαMax_pos : 0 < αMax) (hαMax_lt : αMax < 1)
    (hLF : 0 ≤ L_F) (hγ : 0 < γ) (hγLF : γ * L_F < 1) :
    3 < alcorA αMax γ L_F := by
  rw [alcorA_def]
  set r := Real.sqrt αMax
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hαMax_pos
  have hr_lt : r < 1 := by
    simpa [r] using (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).mpr (by simpa using hαMax_lt)
  have h1_pos : 0 < 1 - γ * L_F := sub_pos.mpr hγLF
  have h1_le : 1 - γ * L_F ≤ 1 := by nlinarith [mul_nonneg (le_of_lt hγ) hLF]
  have hsq_pos : 0 < (1 - γ * L_F) ^ 2 := sq_pos_of_pos h1_pos
  have hsq_le : (1 - γ * L_F) ^ 2 ≤ 1 := by nlinarith
  have hterm1 : 1 / r ≤ 1 / (r * (1 - γ * L_F) ^ 2) := by
    rw [div_le_div_iff₀ hr_pos (mul_pos hr_pos hsq_pos)]; nlinarith
  have hterm2 : 1 / r + (1 - r) / r = 2 * (1 / r) - 1 := by
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    field_simp [hr_ne]; ring
  have hinv_gt : 1 < 1 / r := (one_lt_div hr_pos).mpr hr_lt
  linarith

private lemma lyapunov_coeff_A_nonpos {a s : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hs : 0 ≤ s) :
    (1 + a / 2) * (1 - a) ^ 2 * ((2 / 3) * s + a * s) - (2 / 3) * s ≤ 0 := by
  have hid : (1 + a / 2) * (1 - a) ^ 2 * ((2 / 3) * s + a * s) - (2 / 3) * s =
      -(a ^ 2 / 6) * (9 - 2 * a - 3 * a ^ 2) * s := by ring
  rw [hid]
  have hpoly : 0 ≤ 9 - 2 * a - 3 * a ^ 2 := by nlinarith
  have hpref : 0 ≤ (a ^ 2 / 6) * (9 - 2 * a - 3 * a ^ 2) * s := by positivity
  linarith

private lemma lyapunov_coeff_B_nonpos {a s γ L_F : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hs : 0 ≤ s) :
    (1 + 1 / (a / 2)) * (1 - a) ^ 2 * L_F ^ 2 * γ ^ 2 * ((2 / 3) * s + a * s) -
      (2 / a) * γ ^ 2 * L_F ^ 2 * ((2 / 3) * s) ≤ 0 := by
  have hane : a ≠ 0 := ne_of_gt ha0
  have hfactor :
      (1 + 1 / (a / 2)) * (1 - a) ^ 2 * L_F ^ 2 * γ ^ 2 * ((2 / 3) * s + a * s) -
        (2 / a) * γ ^ 2 * L_F ^ 2 * ((2 / 3) * s) =
      ((2 / a) * γ ^ 2 * L_F ^ 2) *
        ((1 + a / 2) * (1 - a) ^ 2 * ((2 / 3) * s + a * s) - (2 / 3) * s) := by
    field_simp [hane]; ring
  rw [hfactor]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (lyapunov_coeff_A_nonpos ha0 ha1 hs)

private lemma lyapunov_B'_le_bound {K : ℕ} {α : ℕ → ℝ} {αMax αBar γ L_F : ℝ}
    (hαBar_nn : 0 ≤ αBar) (hα_ratio : ∀ k ∈ Finset.range K, α k / α (k + 1) ≤ αBar)
    (hA_nn : 0 ≤ alcorA αMax γ L_F) (k : ℕ) :
    α k * (if k + 1 ≤ K then
        (2 / α (k + 1)) * γ ^ 2 * L_F ^ 2 * ((2 / 9) * alcorA αMax γ L_F) else 0) ≤
      2 * αBar * γ ^ 2 * L_F ^ 2 * alcorA αMax γ L_F := by
  split_ifs with hlt
  · have hrat : α k / α (k + 1) ≤ αBar := hα_ratio k (Finset.mem_range.mpr (by omega))
    have hmul_eq :
        α k * ((2 / α (k + 1)) * γ ^ 2 * L_F ^ 2 * ((2 / 9) * alcorA αMax γ L_F)) =
          2 * (α k / α (k + 1)) * γ ^ 2 * L_F ^ 2 * ((2 / 9) * alcorA αMax γ L_F) := by ring
    rw [hmul_eq]
    have hfac1 : 0 ≤ 2 * (γ ^ 2 * L_F ^ 2 * ((2 / 9) * alcorA αMax γ L_F)) := by positivity
    have h1 : 2 * (α k / α (k + 1)) * γ ^ 2 * L_F ^ 2 * ((2 / 9) * alcorA αMax γ L_F) ≤
        2 * αBar * γ ^ 2 * L_F ^ 2 * ((2 / 9) * alcorA αMax γ L_F) := by nlinarith
    have h2 : (2 / 9) * alcorA αMax γ L_F ≤ alcorA αMax γ L_F := by linarith
    have hfac2 : 0 ≤ 2 * αBar * γ ^ 2 * L_F ^ 2 := by positivity
    nlinarith
  · rw [mul_zero]; positivity

private lemma lyapunov_mu_ge_muBar {K : ℕ} {α : ℕ → ℝ} {ρ γ αMax αBar L_F : ℝ}
    (hα_le : ∀ k ∈ Finset.range (K + 1), α k ≤ αMax)
    (hαBar_nn : 0 ≤ αBar) (hα_ratio : ∀ k ∈ Finset.range K, α k / α (k + 1) ≤ αBar)
    (hA_nn : 0 ≤ alcorA αMax γ L_F) {k : ℕ} (hk : k ∈ Finset.range (K + 1)) :
    alcorMuBar ρ γ αMax αBar L_F ≤
      2 * (ρ / γ) + (1 - Real.sqrt αMax) / (1 + Real.sqrt αMax) -
        α k * (1 + if k + 1 ≤ K then
          (2 / α (k + 1)) * γ ^ 2 * L_F ^ 2 * ((2 / 9) * alcorA αMax γ L_F) else 0) := by
  rw [alcorMuBar_def]
  have hB := lyapunov_B'_le_bound hαBar_nn hα_ratio hA_nn k
  have hαk := hα_le k hk
  linarith

private lemma lyapunov_noise_le {K : ℕ} {α : ℕ → ℝ} {αMax αBar γ L_F σkSq : ℝ}
    (hα_pos : ∀ k ∈ Finset.range (K + 1), 0 < α k)
    (hα_le : ∀ k ∈ Finset.range (K + 1), α k ≤ αMax)
    (hαBar_nn : 0 ≤ αBar) (hα_ratio : ∀ k ∈ Finset.range K, α k / α (k + 1) ≤ αBar)
    (hA_gt : 3 < alcorA αMax γ L_F) (hσ : 0 ≤ σkSq) {k : ℕ} (hk : k ∈ Finset.range (K + 1)) :
    γ ^ 2 * α k ^ 2 * σkSq *
        ((2 / 9) * alcorA αMax γ L_F + α k * (alcorA αMax γ L_F / 3)) +
      α k ^ 2 * γ ^ 2 * σkSq *
        (1 + if k + 1 ≤ K then
          (2 / α (k + 1)) * γ ^ 2 * L_F ^ 2 * ((2 / 9) * alcorA αMax γ L_F) else 0) ≤
      α k ^ 2 * alcorQ αMax γ L_F * σkSq +
        2 * αBar * α k * γ ^ 4 * L_F ^ 2 * alcorA αMax γ L_F * σkSq := by
  rw [alcorQ_def]
  have hA_nn : 0 ≤ alcorA αMax γ L_F := by linarith
  have hαk_pos : 0 < α k := hα_pos k hk
  have hαk_le : α k ≤ αMax := hα_le k hk
  have hαMax_nn : 0 ≤ αMax := le_trans (le_of_lt hαk_pos) hαk_le
  have hQ_part :
      γ ^ 2 * ((2 / 9) * alcorA αMax γ L_F + 1) + γ ^ 2 * α k * (alcorA αMax γ L_F / 3) ≤
        γ ^ 2 * alcorA αMax γ L_F + γ ^ 2 * αMax * (alcorA αMax γ L_F / 3 + γ ^ 2) := by
    have h1 : γ ^ 2 * ((2 / 9) * alcorA αMax γ L_F + 1) ≤ γ ^ 2 * alcorA αMax γ L_F :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg γ)
    have h2 : γ ^ 2 * α k * (alcorA αMax γ L_F / 3) ≤
        γ ^ 2 * αMax * (alcorA αMax γ L_F / 3) := by
      have hfac : 0 ≤ γ ^ 2 * (alcorA αMax γ L_F / 3) := by positivity
      nlinarith
    have h3 : 0 ≤ γ ^ 2 * αMax * γ ^ 2 := by positivity
    linarith
  have hB_part := lyapunov_B'_le_bound hαBar_nn hα_ratio hA_nn k
  have hterm1 := mul_le_mul_of_nonneg_left hQ_part (mul_nonneg (sq_nonneg (α k)) hσ)
  have hterm2 := mul_le_mul_of_nonneg_left hB_part
    (by positivity : 0 ≤ α k * γ ^ 2 * σkSq)
  linarith

/-! ### Closed-Form Distance to the Inclusion Operator and Integrability -/

/-- Closed-form coordinate formula for the squared distance `dist(0, T(x))²` on the nonnegative
orthant `ℝ₊^N`: active coordinates (`x_i > 0`) contribute `(F_i(x))²` and boundary coordinates
(`x_i = 0`) contribute `max(0, F_i(x))²`. -/
theorem infDist_zero_inclusionOp_sq_eq {N : ℕ}
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ nonnegOrthant N) :
    Metric.infDist (0 : EuclideanSpace ℝ (Fin N)) (inclusionOp F x) ^ 2 =
      ∑ i : Fin N, if 0 < x i then (F x i) ^ 2 else (max 0 (F x i)) ^ 2 := by
  have hx' : ∀ i, 0 ≤ x i := mem_nonnegOrthant_iff.mp hx
  set S := ∑ i : Fin N, if 0 < x i then (F x i) ^ 2 else (max 0 (F x i)) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => by split_ifs <;> exact sq_nonneg _
  let a : EuclideanSpace ℝ (Fin N) :=
    WithLp.toLp 2 (fun i => if 0 < x i then 0 else min 0 (F x i))
  have ha_nc : a ∈ Optimization.normalCone (nonnegOrthant N) x := by
    rw [mem_orthantNormalCone_iff]
    refine ⟨hx', fun i => ?_, fun i => ?_⟩
    · dsimp [a]; split_ifs
      · exact le_rfl
      · exact min_le_left 0 (F x i)
    · dsimp [a]; split_ifs with hpos
      · simp
      · have hxi0 : x i = 0 := le_antisymm (not_lt.mp hpos) (hx' i)
        simp [hxi0]
  let w : EuclideanSpace ℝ (Fin N) := -F x + a
  have hw : w ∈ inclusionOp F x := mem_inclusionOp_iff.mpr ⟨a, ha_nc, rfl⟩
  have hw_sq : ‖w‖ ^ 2 = S := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    have hwi : w i = -(F x i) + if 0 < x i then 0 else min 0 (F x i) := by
      simp only [w, a, PiLp.add_apply, PiLp.neg_apply]
    rw [hwi]
    split_ifs with hpos
    · ring
    · rcases le_total (F x i) 0 with hle | hge
      · rw [min_eq_right hle, max_eq_left hle]; ring
      · rw [min_eq_left hge, max_eq_right hge]; ring
  have hupper : Metric.infDist (0 : EuclideanSpace ℝ (Fin N)) (inclusionOp F x) ≤ Real.sqrt S := by
    have hle : Metric.infDist (0 : EuclideanSpace ℝ (Fin N)) (inclusionOp F x) ≤ ‖w‖ := by
      simpa [dist_zero_left] using
        Metric.infDist_le_dist_of_mem (x := (0 : EuclideanSpace ℝ (Fin N))) hw
    rwa [← Real.sqrt_sq (norm_nonneg w), hw_sq] at hle
  have hlower : Real.sqrt S ≤ Metric.infDist (0 : EuclideanSpace ℝ (Fin N)) (inclusionOp F x) := by
    rw [Metric.le_infDist ⟨w, hw⟩]
    intro v hv
    rw [dist_zero_left, Real.sqrt_le_iff]
    refine ⟨norm_nonneg v, ?_⟩
    rcases mem_inclusionOp_iff.mp hv with ⟨b, hb, rfl⟩
    rcases mem_orthantNormalCone_iff.mp hb with ⟨_, hb_le, hb_comp⟩
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    simp only [PiLp.add_apply, PiLp.neg_apply]
    split_ifs with hpos
    · have hbi : b i = 0 := (mul_eq_zero.mp (hb_comp i)).resolve_left (ne_of_gt hpos)
      rw [hbi]; ring_nf; exact le_rfl
    · rcases le_total (F x i) 0 with hle | hge
      · rw [max_eq_left hle, zero_pow two_ne_zero]; exact sq_nonneg _
      · rw [max_eq_right hge]; nlinarith [hb_le i]
  rw [le_antisymm hupper hlower, Real.sq_sqrt hS_nn]

private lemma integrable_infDist_zero_inclusionOp_sq {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {L_F γ : ℝ}
    (hLF : 0 ≤ L_F) (hγ : 0 < γ) (hLip : ∀ x y, ‖F x - F y‖ ≤ L_F * ‖x - y‖)
    {h : Ω → EuclideanSpace ℝ (Fin N)}
    (hh_m : StronglyMeasurable h) (hh : MeasureTheory.MemLp h 2 P) :
    MeasureTheory.Integrable
      (fun ω => Metric.infDist (0 : EuclideanSpace ℝ (Fin N))
        (inclusionOp F (posPart (h ω))) ^ 2) P := by
  have hF_lip : LipschitzWith (Real.toNNReal L_F) F :=
    LipschitzWith.of_dist_le_mul fun x y => by
      simpa [dist_eq_norm, Real.coe_toNNReal L_F hLF] using hLip x y
  set lam : Ω → EuclideanSpace ℝ (Fin N) := fun ω => posPart (h ω)
  have hlam_m : Measurable lam := (continuous_posPart.comp_stronglyMeasurable hh_m).measurable
  have hFlam_m : Measurable (fun ω => F (lam ω)) := hF_lip.continuous.measurable.comp hlam_m
  have hclosed : (fun ω => Metric.infDist (0 : EuclideanSpace ℝ (Fin N))
      (inclusionOp F (lam ω)) ^ 2) =
      fun ω => ∑ i : Fin N, if 0 < lam ω i then (F (lam ω) i) ^ 2
        else (max 0 (F (lam ω) i)) ^ 2 :=
    funext fun ω => infDist_zero_inclusionOp_sq_eq F (posPart_mem_nonnegOrthant (h ω))
  have hmeas : Measurable (fun ω => Metric.infDist (0 : EuclideanSpace ℝ (Fin N))
      (inclusionOp F (lam ω)) ^ 2) := by
    rw [hclosed]
    refine Finset.measurable_sum Finset.univ fun i _ => ?_
    have hxi : Measurable (fun ω => lam ω i) :=
      (EuclideanSpace.proj i).continuous.measurable.comp hlam_m
    have hFi : Measurable (fun ω => F (lam ω) i) :=
      (EuclideanSpace.proj i).continuous.measurable.comp hFlam_m
    exact Measurable.ite (measurableSet_lt measurable_const hxi)
      (hFi.pow_const 2) ((measurable_const.max hFi).pow_const 2)
  have hlam : MeasureTheory.MemLp lam 2 P := memLp_posPart_comp hh
  have hFlam : MeasureTheory.MemLp (fun ω => F (lam ω)) 2 P :=
    memLp_comp_lipschitz hLF hLip hlam
  have hres : MeasureTheory.MemLp (fun ω => h ω - operatorH F γ (lam ω)) 2 P := by
    have heq : (fun ω => h ω - operatorH F γ (lam ω)) =
        fun ω => h ω - (lam ω + γ • F (lam ω)) := funext fun ω => by rw [operatorH_def]
    rw [heq]; exact hh.sub (hlam.add (hFlam.const_smul γ))
  have hdom : MeasureTheory.Integrable
      (fun ω => (1 / γ ^ 2) * ‖h ω - operatorH F γ (lam ω)‖ ^ 2) P :=
    (integrable_norm_sq_of_memLp hres).const_mul (1 / γ ^ 2)
  refine hdom.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact infDist_zero_inclusionOp_sq_le F hγ (h ω)

/-! ### Expected Lyapunov Function and One-Step Descent -/

/-- Expected Lyapunov potential `E[U_k]` at iteration `k` of ALCOR, using internal weights
`A' = (2 / 9) * alcorA αMax γ L_F` and `B'_k = (2 / α_k) * γ^2 * L_F^2 * A'` for `k ≤ K`
(and `0` for `k > K`). -/
noncomputable def expectedLyapunov {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (α : ℕ → ℝ) (γ αMax L_F : ℝ) (K : ℕ)
    (barG G : ℕ → Ω → EuclideanSpace ℝ (Fin N))
    (barLamInit hInit : Ω → EuclideanSpace ℝ (Fin N))
    (lamStar : EuclideanSpace ℝ (Fin N)) (k : ℕ) : ℝ :=
  ∫ ω, ‖alcorBarLam α γ barG G barLamInit hInit k ω - lamStar‖ ^ 2 ∂P +
    ((2 / 9) * alcorA αMax γ L_F) *
      ∫ ω, ‖alcorHPrev α γ barG G barLamInit hInit k ω -
        operatorH F γ (alcorBarLamPrev α γ barG G barLamInit hInit k ω)‖ ^ 2 ∂P +
    (if k ≤ K then (2 / α k) * γ ^ 2 * L_F ^ 2 * ((2 / 9) * alcorA αMax γ L_F) else 0) *
      ∫ ω, ‖alcorBarLam α γ barG G barLamInit hInit k ω -
        alcorBarLamPrev α γ barG G barLamInit hInit k ω‖ ^ 2 ∂P

/-- Definitional unfolding lemma for `expectedLyapunov`. -/
theorem expectedLyapunov_def {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (α : ℕ → ℝ) (γ αMax L_F : ℝ) (K : ℕ)
    (barG G : ℕ → Ω → EuclideanSpace ℝ (Fin N))
    (barLamInit hInit : Ω → EuclideanSpace ℝ (Fin N))
    (lamStar : EuclideanSpace ℝ (Fin N)) (k : ℕ) :
    expectedLyapunov P F α γ αMax L_F K barG G barLamInit hInit lamStar k =
      ∫ ω, ‖alcorBarLam α γ barG G barLamInit hInit k ω - lamStar‖ ^ 2 ∂P +
        ((2 / 9) * alcorA αMax γ L_F) *
          ∫ ω, ‖alcorHPrev α γ barG G barLamInit hInit k ω -
            operatorH F γ (alcorBarLamPrev α γ barG G barLamInit hInit k ω)‖ ^ 2 ∂P +
        (if k ≤ K then (2 / α k) * γ ^ 2 * L_F ^ 2 * ((2 / 9) * alcorA αMax γ L_F) else 0) *
          ∫ ω, ‖alcorBarLam α γ barG G barLamInit hInit k ω -
            alcorBarLamPrev α γ barG G barLamInit hInit k ω‖ ^ 2 ∂P := by rfl

private lemma expectedLyapunov_zero_le {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (α : ℕ → ℝ) {γ αMax L_F : ℝ} (K : ℕ)
    (barG G : ℕ → Ω → EuclideanSpace ℝ (Fin N))
    (barLamInit hInit : Ω → EuclideanSpace ℝ (Fin N))
    (lamStar : EuclideanSpace ℝ (Fin N)) (hA_nn : 0 ≤ alcorA αMax γ L_F) :
    expectedLyapunov P F α γ αMax L_F K barG G barLamInit hInit lamStar 0 ≤
      ∫ ω, ‖barLamInit ω - lamStar‖ ^ 2 ∂P +
        alcorA αMax γ L_F *
          ∫ ω, ‖hInit ω - barLamInit ω - γ • F (barLamInit ω)‖ ^ 2 ∂P := by
  rw [expectedLyapunov_def]
  simp only [alcorBarLam_zero, alcorBarLamPrev_zero, alcorHPrev_zero, sub_self, norm_zero,
    zero_pow two_ne_zero, MeasureTheory.integral_zero, mul_zero, add_zero]
  have heq : (fun ω => ‖hInit ω - operatorH F γ (barLamInit ω)‖ ^ 2) =
      fun ω => ‖hInit ω - barLamInit ω - γ • F (barLamInit ω)‖ ^ 2 :=
    funext fun ω => by rw [operatorH_def, sub_add_eq_sub_sub]
  rw [heq]
  have hint_nn : 0 ≤ ∫ ω, ‖hInit ω - barLamInit ω - γ • F (barLamInit ω)‖ ^ 2 ∂P :=
    MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  nlinarith

private lemma expectedLyapunov_succ_K_nonneg {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (α : ℕ → ℝ) {γ αMax L_F : ℝ} (K : ℕ)
    (barG G : ℕ → Ω → EuclideanSpace ℝ (Fin N))
    (barLamInit hInit : Ω → EuclideanSpace ℝ (Fin N))
    (lamStar : EuclideanSpace ℝ (Fin N)) (hA_nn : 0 ≤ alcorA αMax γ L_F) :
    0 ≤ expectedLyapunov P F α γ αMax L_F K barG G barLamInit hInit lamStar (K + 1) := by
  rw [expectedLyapunov_def,
    ite_eq_right_iff.mpr fun h => absurd h (by omega), zero_mul, add_zero]
  have h1 : 0 ≤ ∫ ω, ‖alcorBarLam α γ barG G barLamInit hInit (K + 1) ω - lamStar‖ ^ 2 ∂P :=
    MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have h2 : 0 ≤ ∫ ω, ‖alcorHPrev α γ barG G barLamInit hInit (K + 1) ω -
      operatorH F γ (alcorBarLamPrev α γ barG G barLamInit hInit (K + 1) ω)‖ ^ 2 ∂P :=
    MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have hcoef : 0 ≤ (2 / 9) * alcorA αMax γ L_F := by positivity
  nlinarith

/-- One-step expected Lyapunov descent inequality for ALCOR. -/
theorem expectedLyapunov_step_descent {N : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [MeasureTheory.IsProbabilityMeasure P] (ℱ : MeasureTheory.Filtration ℕ m)
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {Sstar : Set (EuclideanSpace ℝ (Fin N))} {lamStar : EuclideanSpace ℝ (Fin N)}
    {α : ℕ → ℝ} {B : ℕ → ℕ} {K : ℕ} {αMax αBar γ L_F ρ σ : ℝ}
    {barG G : ℕ → Ω → EuclideanSpace ℝ (Fin N)}
    {barLamInit hInit : Ω → EuclideanSpace ℝ (Fin N)}
    (hLF : 0 ≤ L_F) (hγ : 0 < γ) (hγLF : γ * L_F < 1)
    (hLip : ∀ x y, ‖F x - F y‖ ≤ L_F * ‖x - y‖)
    (hWMVI : SatisfiesWMVI (inclusionOp F) Sstar ρ) (hStar : lamStar ∈ Sstar)
    (hα_pos : ∀ k ∈ Finset.range (K + 1), 0 < α k)
    (hα_lt : ∀ k ∈ Finset.range (K + 1), α k < 1)
    (hα_le : ∀ k ∈ Finset.range (K + 1), α k ≤ αMax) (hαMax_lt : αMax < 1)
    (hαBar_nn : 0 ≤ αBar) (hα_ratio : ∀ k ∈ Finset.range K, α k / α (k + 1) ≤ αBar)
    (hBarLamInit_m : StronglyMeasurable[ℱ 0] barLamInit)
    (hBarLamInit : MeasureTheory.MemLp barLamInit 2 P)
    (hHInit_m : StronglyMeasurable[ℱ 0] hInit) (hHInit : MeasureTheory.MemLp hInit 2 P)
    (hbarG_m : ∀ k, StronglyMeasurable[ℱ (2 * k + 1)] (barG k))
    (hbarG : ∀ k, MeasureTheory.MemLp (barG k) 2 P)
    (hG_m : ∀ k, StronglyMeasurable[ℱ (2 * k + 2)] (G k))
    (hG : ∀ k, MeasureTheory.MemLp (G k) 2 P)
    {k : ℕ} (hk : k ∈ Finset.range (K + 1)) (hB_pos : 0 < B k)
    (hCondBarG : MeasureTheory.condExp (ℱ (2 * k)) P (barG k) =ᵐ[P]
      fun ω => F (alcorBarLam α γ barG G barLamInit hInit k ω))
    (hVarBarG : ∫ ω, ‖barG k ω - F (alcorBarLam α γ barG G barLamInit hInit k ω)‖ ^ 2 ∂P ≤
      σ ^ 2 / (B k : ℝ))
    (hCondG : MeasureTheory.condExp (ℱ (2 * k + 1)) P (G k) =ᵐ[P]
      fun ω => F (alcorLam α γ barG G barLamInit hInit k ω))
    (hVarG : ∫ ω, ‖G k ω - F (alcorLam α γ barG G barLamInit hInit k ω)‖ ^ 2 ∂P ≤
      σ ^ 2 / (B k : ℝ)) :
    expectedLyapunov P F α γ αMax L_F K barG G barLamInit hInit lamStar (k + 1) -
        expectedLyapunov P F α γ αMax L_F K barG G barLamInit hInit lamStar k ≤
      -(α k * alcorMuBar ρ γ αMax αBar L_F) *
          ∫ ω, ‖alcorH α γ barG G barLamInit hInit k ω -
            operatorH F γ (alcorLam α γ barG G barLamInit hInit k ω)‖ ^ 2 ∂P +
        α k ^ 2 * alcorQ αMax γ L_F * (σ ^ 2 / (B k : ℝ)) +
        2 * αBar * α k * γ ^ 4 * L_F ^ 2 * alcorA αMax γ L_F * (σ ^ 2 / (B k : ℝ)) := by
  have hk_le : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hαk_pos : 0 < α k := hα_pos k hk
  have hαk_lt : α k < 1 := hα_lt k hk
  have hαMax_pos : 0 < αMax := lt_of_lt_of_le hαk_pos (hα_le k hk)
  have hA_gt : 3 < alcorA αMax γ L_F := alcorA_gt_three hαMax_pos hαMax_lt hLF hγ hγLF
  have hA_nn : 0 ≤ alcorA αMax γ L_F := by linarith
  set ε₁ := 1 / (Real.sqrt αMax * (1 - γ * L_F) ^ 2)
  set ε₂ := Real.sqrt αMax
  set Δ := 1 - Real.sqrt αMax
  set s := alcorA αMax γ L_F / 3
  set A' := (2 / 9) * alcorA αMax γ L_F
  set B'next := if k + 1 ≤ K then (2 / α (k + 1)) * γ ^ 2 * L_F ^ 2 * A' else 0
  set σkSq := σ ^ 2 / (B k : ℝ)
  have hε₂_pos : 0 < ε₂ := Real.sqrt_pos.mpr hαMax_pos
  have hε₂_lt : ε₂ < 1 := by
    simpa [ε₂] using (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).mpr (by simpa using hαMax_lt)
  have h1_pos : 0 < 1 - γ * L_F := sub_pos.mpr hγLF
  have hε₁_pos : 0 < ε₁ := by positivity
  have hΔ_eq : 1 - 1 / (ε₁ * (1 - γ * L_F) ^ 2) = Δ := by
    have hrne : ε₂ ≠ 0 := ne_of_gt hε₂_pos
    have h1ne : 1 - γ * L_F ≠ 0 := ne_of_gt h1_pos
    dsimp [ε₁, Δ]; field_simp [hrne, h1ne]
  have hΔ_nn : 0 ≤ 1 - 1 / (ε₁ * (1 - γ * L_F) ^ 2) := by rw [hΔ_eq]; dsimp [Δ]; linarith
  have hs_eq : ε₁ + (1 - 1 / (ε₁ * (1 - γ * L_F) ^ 2)) / ε₂ = s := by
    rw [hΔ_eq]; dsimp [s, ε₁, ε₂, Δ]; rw [alcorA_def]; ring
  have hA'_eq : A' = (2 / 3) * s := by dsimp [A', s]; ring
  have hs_nn : 0 ≤ s := by dsimp [s]; linarith
  have hB'next_nn : 0 ≤ B'next := by
    dsimp [B'next]; split_ifs with hlt
    · have hα1 : 0 < α (k + 1) := hα_pos (k + 1) (Finset.mem_range.mpr (by omega))
      positivity
    · exact le_rfl
  have hBk_pos : (0 : ℝ) < B k := Nat.cast_pos.mpr hB_pos
  have hσ_nn : 0 ≤ σkSq := div_nonneg (sq_nonneg σ) hBk_pos.le
  rcases alcor_stronglyMeasurable_and_memLp ℱ α γ barG G barLamInit hInit
      hBarLamInit_m hBarLamInit hHInit_m hHInit hbarG_m hbarG hG_m hG k with
    ⟨hblp_m, hblp, hbl_m, hbl, hhp_m, hhp, hh_m, hh, hlam_m, hlam⟩
  set bP := alcorBarLamPrev α γ barG G barLamInit hInit k
  set bL := alcorBarLam α γ barG G barLamInit hInit k
  set bLNext := alcorBarLam α γ barG G barLamInit hInit (k + 1)
  set hP := alcorHPrev α γ barG G barLamInit hInit k
  set hK := alcorH α γ barG G barLamInit hInit k
  set lamK := alcorLam α γ barG G barLamInit hInit k
  have hNext_eq : ∀ ω, bLNext ω = bL ω - α k • (hK ω - lamK ω - γ • G k ω) :=
    fun ω => alcorBarLam_succ α γ barG G barLamInit hInit k ω
  have hexp := integral_onestep_expand (lamStar := lamStar) hNext_eq hbl hh hlam (hG k)
  have hdiff_norm : ∫ ω, ‖bLNext ω - bL ω‖ ^ 2 ∂P =
      α k ^ 2 * ∫ ω, ‖hK ω - (lamK ω + γ • G k ω)‖ ^ 2 ∂P := by
    have hpt : (fun ω => ‖bLNext ω - bL ω‖ ^ 2) =
        fun ω => α k ^ 2 * ‖hK ω - (lamK ω + γ • G k ω)‖ ^ 2 := by
      ext ω
      have hvec : bLNext ω - bL ω = -(α k • (hK ω - (lamK ω + γ • G k ω))) := by
        rw [hNext_eq ω]; abel_nf
      rw [hvec, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hpt, MeasureTheory.integral_const_mul]
  have hbarH_bound := integral_h_sub_barH_lam_bound (γ := γ) (ℱ.le (2 * k + 1))
    hh_m hh hlam_m hlam (hG k) hCondG hVarG
  have hCondG' : MeasureTheory.condExp (ℱ (2 * k + 1)) P (G k) =ᵐ[P]
      fun ω => F (posPart (hK ω)) := by simpa only [lamK, alcorLam_eq] using hCondG
  have hinner_bound := integral_onestep_inner_bound (ℱ.le (2 * k + 1))
    hLF hγ hγLF hLip hWMVI hStar hε₁_pos hε₂_pos hΔ_nn (le_of_lt hαk_pos)
    (hbl_m.mono (ℱ.mono (by omega))) hbl hh (hG k) hCondG'
  have hlamK_eq : ∀ ω, posPart (hK ω) = lamK ω :=
    fun ω => (alcorLam_eq α γ barG G barLamInit hInit k ω).symm
  simp only [hlamK_eq] at hinner_bound
  rw [hs_eq, hΔ_eq] at hinner_bound
  have hh_eq : ∀ ω, hK ω = bL ω + γ • barG k ω +
      (1 - α k) • (hP ω - bP ω - γ • barG k ω) :=
    fun ω => alcorH_eq α γ barG G barLamInit hInit k ω
  have hh_bound := integral_h_sub_H_barLam_bound (ℱ.le (2 * k)) (half_pos hαk_pos) hLF hLip
    hh_eq hbl_m hbl hblp_m hblp hhp_m hhp (hbarG k) hCondBarG hVarBarG
  have hU_next :
      expectedLyapunov P F α γ αMax L_F K barG G barLamInit hInit lamStar (k + 1) =
        ∫ ω, ‖bLNext ω - lamStar‖ ^ 2 ∂P + A' * ∫ ω, ‖hK ω - operatorH F γ (bL ω)‖ ^ 2 ∂P +
          B'next * (α k ^ 2 * ∫ ω, ‖hK ω - (lamK ω + γ • G k ω)‖ ^ 2 ∂P) := by
    rw [expectedLyapunov_def]; simp only [alcorHPrev_succ, alcorBarLamPrev_succ]; rw [hdiff_norm]
  have hU_curr :
      expectedLyapunov P F α γ αMax L_F K barG G barLamInit hInit lamStar k =
        ∫ ω, ‖bL ω - lamStar‖ ^ 2 ∂P + A' * ∫ ω, ‖hP ω - operatorH F γ (bP ω)‖ ^ 2 ∂P +
          ((2 / α k) * γ ^ 2 * L_F ^ 2 * A') * ∫ ω, ‖bL ω - bP ω‖ ^ 2 ∂P := by
    rw [expectedLyapunov_def, ite_eq_left_iff.mpr fun h => absurd hk_le h]
  set I_res := ∫ ω, ‖hK ω - operatorH F γ (lamK ω)‖ ^ 2 ∂P
  set I_bar := ∫ ω, ‖hK ω - operatorH F γ (bL ω)‖ ^ 2 ∂P
  set I_prev := ∫ ω, ‖hP ω - operatorH F γ (bP ω)‖ ^ 2 ∂P
  set I_diff := ∫ ω, ‖bL ω - bP ω‖ ^ 2 ∂P
  set I_stoch := ∫ ω, ‖hK ω - (lamK ω + γ • G k ω)‖ ^ 2 ∂P
  have hstep1 :
      expectedLyapunov P F α γ αMax L_F K barG G barLamInit hInit lamStar (k + 1) ≤
        ∫ ω, ‖bL ω - lamStar‖ ^ 2 ∂P + (A' + α k * s) * I_bar -
          α k * (2 * (ρ / γ) + Δ / (1 + ε₂) - α k * (1 + B'next)) * I_res +
          α k ^ 2 * γ ^ 2 * σkSq * (1 + B'next) := by
    have hmul_barH := mul_le_mul_of_nonneg_left hbarH_bound
      (mul_nonneg (sq_nonneg (α k)) (by linarith : 0 ≤ 1 + B'next))
    have h1 : α k ^ 2 * I_stoch + B'next * (α k ^ 2 * I_stoch) =
        α k ^ 2 * (1 + B'next) * I_stoch := by ring
    have h2 : α k ^ 2 * (1 + B'next) * (I_res + γ ^ 2 * σkSq) =
        α k ^ 2 * (1 + B'next) * I_res + α k ^ 2 * γ ^ 2 * σkSq * (1 + B'next) := by ring
    have h3 : (α k / (1 + ε₂) * Δ + 2 * α k * (ρ / γ)) * I_res -
        α k ^ 2 * (1 + B'next) * I_res =
        α k * (2 * (ρ / γ) + Δ / (1 + ε₂) - α k * (1 + B'next)) * I_res := by ring
    have h4 : A' * I_bar + α k * s * I_bar = (A' + α k * s) * I_bar := by ring
    rw [hU_next, hexp]
    linarith [hinner_bound, hmul_barH, h1, h2, h3, h4]
  have hmul_h := mul_le_mul_of_nonneg_left hh_bound (by positivity : 0 ≤ A' + α k * s)
  have hcA : (1 + α k / 2) * (1 - α k) ^ 2 * (A' + α k * s) - A' ≤ 0 := by
    rw [hA'_eq]; exact lyapunov_coeff_A_nonpos hαk_pos hαk_lt hs_nn
  have hcB : (1 + 1 / (α k / 2)) * (1 - α k) ^ 2 * L_F ^ 2 * γ ^ 2 * (A' + α k * s) -
      (2 / α k) * γ ^ 2 * L_F ^ 2 * A' ≤ 0 := by
    rw [hA'_eq]; exact lyapunov_coeff_B_nonpos hαk_pos hαk_lt hs_nn
  have hdrop1 : ((1 + α k / 2) * (1 - α k) ^ 2 * (A' + α k * s) - A') * I_prev ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcA (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
  have hdrop2 : ((1 + 1 / (α k / 2)) * (1 - α k) ^ 2 * L_F ^ 2 * γ ^ 2 * (A' + α k * s) -
      (2 / α k) * γ ^ 2 * L_F ^ 2 * A') * I_diff ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcB (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
  have hmu := lyapunov_mu_ge_muBar (ρ := ρ) hα_le hαBar_nn hα_ratio hA_nn hk
  have hmu_term :
      α k * alcorMuBar ρ γ αMax αBar L_F * I_res ≤
        α k * (2 * (ρ / γ) + Δ / (1 + ε₂) - α k * (1 + B'next)) * I_res :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmu (le_of_lt hαk_pos))
      (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
  have hnoise :
      γ ^ 2 * α k ^ 2 * σkSq * (A' + α k * s) + α k ^ 2 * γ ^ 2 * σkSq * (1 + B'next) ≤
        α k ^ 2 * alcorQ αMax γ L_F * σkSq +
          2 * αBar * α k * γ ^ 4 * L_F ^ 2 * alcorA αMax γ L_F * σkSq :=
    lyapunov_noise_le hα_pos hα_le hαBar_nn hα_ratio hA_gt hσ_nn hk
  have hexp_h :
      (A' + α k * s) *
          ((1 + α k / 2) * (1 - α k) ^ 2 * I_prev +
            (1 + 1 / (α k / 2)) * (1 - α k) ^ 2 * L_F ^ 2 * γ ^ 2 * I_diff +
            γ ^ 2 * α k ^ 2 * σkSq) -
        A' * I_prev - ((2 / α k) * γ ^ 2 * L_F ^ 2 * A') * I_diff =
      ((1 + α k / 2) * (1 - α k) ^ 2 * (A' + α k * s) - A') * I_prev +
        ((1 + 1 / (α k / 2)) * (1 - α k) ^ 2 * L_F ^ 2 * γ ^ 2 * (A' + α k * s) -
          (2 / α k) * γ ^ 2 * L_F ^ 2 * A') * I_diff +
        γ ^ 2 * α k ^ 2 * σkSq * (A' + α k * s) := by ring
  rw [hU_curr]
  linarith [hstep1, hmul_h, hdrop1, hdrop2, hmu_term, hnoise, hexp_h]

/-! ### Telescoping and Main Subsequential Convergence Theorem -/

/-- Weighted average bound on the expected squared forward-backward residual
`E[‖h^k - H(λ^k)‖²]` obtained by telescoping the Lyapunov descent inequality. -/
theorem alcor_weighted_residual_bound {N : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [MeasureTheory.IsProbabilityMeasure P] (ℱ : MeasureTheory.Filtration ℕ m)
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {Sstar : Set (EuclideanSpace ℝ (Fin N))} {lamStar : EuclideanSpace ℝ (Fin N)}
    {α : ℕ → ℝ} {B : ℕ → ℕ} {K : ℕ} {αMax αBar γ L_F ρ σ : ℝ}
    {barG G : ℕ → Ω → EuclideanSpace ℝ (Fin N)}
    {barLamInit hInit : Ω → EuclideanSpace ℝ (Fin N)}
    (hLF : 0 ≤ L_F) (hγ : 0 < γ) (hγLF : γ * L_F < 1)
    (hLip : ∀ x y, ‖F x - F y‖ ≤ L_F * ‖x - y‖)
    (hWMVI : SatisfiesWMVI (inclusionOp F) Sstar ρ) (hStar : lamStar ∈ Sstar)
    (hα_pos : ∀ k ∈ Finset.range (K + 1), 0 < α k)
    (hα_lt : ∀ k ∈ Finset.range (K + 1), α k < 1)
    (hα_le : ∀ k ∈ Finset.range (K + 1), α k ≤ αMax) (hαMax_lt : αMax < 1)
    (hαBar_nn : 0 ≤ αBar) (hα_ratio : ∀ k ∈ Finset.range K, α k / α (k + 1) ≤ αBar)
    (hMuBar : 0 < alcorMuBar ρ γ αMax αBar L_F)
    (hB_pos : ∀ k ∈ Finset.range (K + 1), 0 < B k)
    (hBarLamInit_m : StronglyMeasurable[ℱ 0] barLamInit)
    (hBarLamInit : MeasureTheory.MemLp barLamInit 2 P)
    (hHInit_m : StronglyMeasurable[ℱ 0] hInit) (hHInit : MeasureTheory.MemLp hInit 2 P)
    (hbarG_m : ∀ k, StronglyMeasurable[ℱ (2 * k + 1)] (barG k))
    (hbarG : ∀ k, MeasureTheory.MemLp (barG k) 2 P)
    (hG_m : ∀ k, StronglyMeasurable[ℱ (2 * k + 2)] (G k))
    (hG : ∀ k, MeasureTheory.MemLp (G k) 2 P)
    (hCondBarG : ∀ k ∈ Finset.range (K + 1),
      MeasureTheory.condExp (ℱ (2 * k)) P (barG k) =ᵐ[P]
        fun ω => F (alcorBarLam α γ barG G barLamInit hInit k ω))
    (hVarBarG : ∀ k ∈ Finset.range (K + 1),
      ∫ ω, ‖barG k ω - F (alcorBarLam α γ barG G barLamInit hInit k ω)‖ ^ 2 ∂P ≤
        σ ^ 2 / (B k : ℝ))
    (hCondG : ∀ k ∈ Finset.range (K + 1),
      MeasureTheory.condExp (ℱ (2 * k + 1)) P (G k) =ᵐ[P]
        fun ω => F (alcorLam α γ barG G barLamInit hInit k ω))
    (hVarG : ∀ k ∈ Finset.range (K + 1),
      ∫ ω, ‖G k ω - F (alcorLam α γ barG G barLamInit hInit k ω)‖ ^ 2 ∂P ≤
        σ ^ 2 / (B k : ℝ)) :
    ∑ k ∈ Finset.range (K + 1),
        (α k / ∑ l ∈ Finset.range (K + 1), α l) *
          ∫ ω, ‖alcorH α γ barG G barLamInit hInit k ω -
            operatorH F γ (alcorLam α γ barG G barLamInit hInit k ω)‖ ^ 2 ∂P ≤
      (∫ ω, ‖barLamInit ω - lamStar‖ ^ 2 ∂P +
          alcorA αMax γ L_F *
            ∫ ω, ‖hInit ω - barLamInit ω - γ • F (barLamInit ω)‖ ^ 2 ∂P +
          ∑ k ∈ Finset.range (K + 1),
            (α k ^ 2 * alcorQ αMax γ L_F * (σ ^ 2 / (B k : ℝ)) +
              2 * αBar * α k * γ ^ 4 * L_F ^ 2 * alcorA αMax γ L_F *
                (σ ^ 2 / (B k : ℝ)))) /
        (alcorMuBar ρ γ αMax αBar L_F * ∑ l ∈ Finset.range (K + 1), α l) := by
  have h0_mem : 0 ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.succ_pos K)
  have hαMax_pos : 0 < αMax := lt_of_lt_of_le (hα_pos 0 h0_mem) (hα_le 0 h0_mem)
  have hA_nn : 0 ≤ alcorA αMax γ L_F := by
    linarith [alcorA_gt_three hαMax_pos hαMax_lt hLF hγ hγLF]
  set U := expectedLyapunov P F α γ αMax L_F K barG G barLamInit hInit lamStar
  set res : ℕ → ℝ := fun k =>
    ∫ ω, ‖alcorH α γ barG G barLamInit hInit k ω -
      operatorH F γ (alcorLam α γ barG G barLamInit hInit k ω)‖ ^ 2 ∂P
  set noise : ℕ → ℝ := fun k =>
    α k ^ 2 * alcorQ αMax γ L_F * (σ ^ 2 / (B k : ℝ)) +
      2 * αBar * α k * γ ^ 4 * L_F ^ 2 * alcorA αMax γ L_F * (σ ^ 2 / (B k : ℝ))
  have hsum_le : ∑ k ∈ Finset.range (K + 1), (U (k + 1) - U k) ≤
      ∑ k ∈ Finset.range (K + 1),
        (-(α k * alcorMuBar ρ γ αMax αBar L_F) * res k + noise k) :=
    Finset.sum_le_sum fun k hk => by
      have hd := expectedLyapunov_step_descent ℱ hLF hγ hγLF hLip hWMVI hStar
        hα_pos hα_lt hα_le hαMax_lt hαBar_nn hα_ratio hBarLamInit_m hBarLamInit hHInit_m hHInit
        hbarG_m hbarG hG_m hG hk (hB_pos k hk) (hCondBarG k hk) (hVarBarG k hk)
        (hCondG k hk) (hVarG k hk)
      dsimp [U, res, noise]; linarith
  have htelescope : ∑ k ∈ Finset.range (K + 1), (U (k + 1) - U k) = U (K + 1) - U 0 :=
    Finset.sum_range_sub U (K + 1)
  have hsplit :
      ∑ k ∈ Finset.range (K + 1),
          (-(α k * alcorMuBar ρ γ αMax αBar L_F) * res k + noise k) =
        -(alcorMuBar ρ γ αMax αBar L_F * ∑ k ∈ Finset.range (K + 1), α k * res k) +
          ∑ k ∈ Finset.range (K + 1), noise k := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]; congr 1
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
  have hU0 := expectedLyapunov_zero_le P F α K barG G barLamInit hInit lamStar hA_nn
  have hUK := expectedLyapunov_succ_K_nonneg P F α K barG G barLamInit hInit lamStar hA_nn
  have htotal :
      alcorMuBar ρ γ αMax αBar L_F * ∑ k ∈ Finset.range (K + 1), α k * res k ≤
        ∫ ω, ‖barLamInit ω - lamStar‖ ^ 2 ∂P +
          alcorA αMax γ L_F *
            ∫ ω, ‖hInit ω - barLamInit ω - γ • F (barLamInit ω)‖ ^ 2 ∂P +
          ∑ k ∈ Finset.range (K + 1), noise k := by
    dsimp [U] at htelescope hsum_le; linarith
  set Sα := ∑ l ∈ Finset.range (K + 1), α l
  have hSα_pos : 0 < Sα :=
    Finset.sum_pos hα_pos (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero K))
  have hlhs_eq : ∑ k ∈ Finset.range (K + 1), (α k / Sα) * res k =
      (alcorMuBar ρ γ αMax αBar L_F * ∑ k ∈ Finset.range (K + 1), α k * res k) /
        (alcorMuBar ρ γ αMax αBar L_F * Sα) := by
    have hmu_ne : alcorMuBar ρ γ αMax αBar L_F ≠ 0 := ne_of_gt hMuBar
    have hSα_ne : Sα ≠ 0 := ne_of_gt hSα_pos
    rw [mul_div_mul_left _ _ hmu_ne, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by field_simp [hSα_ne]
  rw [hlhs_eq]
  exact div_le_div_of_nonneg_right htotal (le_of_lt (mul_pos hMuBar hSα_pos))

/-- Main subsequential convergence theorem for ALCOR, bounding the minimum over iterations
`0, ..., K` of `E[dist(0, T(λ^k))²]` for general `L²` random initializations `barLamInit`
and `hInit`. -/
theorem alcor_subsequential_convergence {N : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [MeasureTheory.IsProbabilityMeasure P] (ℱ : MeasureTheory.Filtration ℕ m)
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {Sstar : Set (EuclideanSpace ℝ (Fin N))} {lamStar : EuclideanSpace ℝ (Fin N)}
    {α : ℕ → ℝ} {B : ℕ → ℕ} {K : ℕ} {αMax αBar γ L_F ρ σ : ℝ}
    {barG G : ℕ → Ω → EuclideanSpace ℝ (Fin N)}
    {barLamInit hInit : Ω → EuclideanSpace ℝ (Fin N)}
    (hLF : 0 ≤ L_F) (hγ : 0 < γ) (hγLF : γ * L_F < 1)
    (hLip : ∀ x y, ‖F x - F y‖ ≤ L_F * ‖x - y‖)
    (hWMVI : SatisfiesWMVI (inclusionOp F) Sstar ρ) (hStar : lamStar ∈ Sstar)
    (hα_pos : ∀ k ∈ Finset.range (K + 1), 0 < α k)
    (hα_lt : ∀ k ∈ Finset.range (K + 1), α k < 1)
    (hα_le : ∀ k ∈ Finset.range (K + 1), α k ≤ αMax) (hαMax_lt : αMax < 1)
    (hαBar_nn : 0 ≤ αBar) (hα_ratio : ∀ k ∈ Finset.range K, α k / α (k + 1) ≤ αBar)
    (hMuBar : 0 < alcorMuBar ρ γ αMax αBar L_F)
    (hB_pos : ∀ k ∈ Finset.range (K + 1), 0 < B k)
    (hBarLamInit_m : StronglyMeasurable[ℱ 0] barLamInit)
    (hBarLamInit : MeasureTheory.MemLp barLamInit 2 P)
    (hHInit_m : StronglyMeasurable[ℱ 0] hInit) (hHInit : MeasureTheory.MemLp hInit 2 P)
    (hbarG_m : ∀ k, StronglyMeasurable[ℱ (2 * k + 1)] (barG k))
    (hbarG : ∀ k, MeasureTheory.MemLp (barG k) 2 P)
    (hG_m : ∀ k, StronglyMeasurable[ℱ (2 * k + 2)] (G k))
    (hG : ∀ k, MeasureTheory.MemLp (G k) 2 P)
    (hCondBarG : ∀ k ∈ Finset.range (K + 1),
      MeasureTheory.condExp (ℱ (2 * k)) P (barG k) =ᵐ[P]
        fun ω => F (alcorBarLam α γ barG G barLamInit hInit k ω))
    (hVarBarG : ∀ k ∈ Finset.range (K + 1),
      ∫ ω, ‖barG k ω - F (alcorBarLam α γ barG G barLamInit hInit k ω)‖ ^ 2 ∂P ≤
        σ ^ 2 / (B k : ℝ))
    (hCondG : ∀ k ∈ Finset.range (K + 1),
      MeasureTheory.condExp (ℱ (2 * k + 1)) P (G k) =ᵐ[P]
        fun ω => F (alcorLam α γ barG G barLamInit hInit k ω))
    (hVarG : ∀ k ∈ Finset.range (K + 1),
      ∫ ω, ‖G k ω - F (alcorLam α γ barG G barLamInit hInit k ω)‖ ^ 2 ∂P ≤
        σ ^ 2 / (B k : ℝ)) :
    Finset.inf' (Finset.range (K + 1)) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero K))
        (fun k => ∫ ω, Metric.infDist (0 : EuclideanSpace ℝ (Fin N))
          (inclusionOp F (alcorLam α γ barG G barLamInit hInit k ω)) ^ 2 ∂P) ≤
      (∫ ω, ‖barLamInit ω - lamStar‖ ^ 2 ∂P +
          alcorA αMax γ L_F *
            ∫ ω, ‖hInit ω - barLamInit ω - γ • F (barLamInit ω)‖ ^ 2 ∂P +
          ∑ k ∈ Finset.range (K + 1),
            (α k ^ 2 * alcorQ αMax γ L_F * (σ ^ 2 / (B k : ℝ)) +
              2 * αBar * α k * γ ^ 4 * L_F ^ 2 * alcorA αMax γ L_F *
                (σ ^ 2 / (B k : ℝ)))) /
        (γ ^ 2 * alcorMuBar ρ γ αMax αBar L_F * ∑ l ∈ Finset.range (K + 1), α l) := by
  have hweighted := alcor_weighted_residual_bound ℱ hLF hγ hγLF hLip hWMVI hStar
    hα_pos hα_lt hα_le hαMax_lt hαBar_nn hα_ratio hMuBar hB_pos
    hBarLamInit_m hBarLamInit hHInit_m hHInit
    hbarG_m hbarG hG_m hG hCondBarG hVarBarG hCondG hVarG
  have hne : (Finset.range (K + 1)).Nonempty :=
    Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero K)
  set Sα := ∑ l ∈ Finset.range (K + 1), α l
  have hSα_pos : 0 < Sα := Finset.sum_pos hα_pos hne
  set mMin := Finset.inf' (Finset.range (K + 1)) hne
    (fun k => ∫ ω, Metric.infDist (0 : EuclideanSpace ℝ (Fin N))
      (inclusionOp F (alcorLam α γ barG G barLamInit hInit k ω)) ^ 2 ∂P)
  have hdist_le : ∀ k ∈ Finset.range (K + 1),
      ∫ ω, Metric.infDist (0 : EuclideanSpace ℝ (Fin N))
          (inclusionOp F (alcorLam α γ barG G barLamInit hInit k ω)) ^ 2 ∂P ≤
        (1 / γ ^ 2) *
          ∫ ω, ‖alcorH α γ barG G barLamInit hInit k ω -
            operatorH F γ (alcorLam α γ barG G barLamInit hInit k ω)‖ ^ 2 ∂P := by
    intro k _
    rcases alcor_stronglyMeasurable_and_memLp ℱ α γ barG G barLamInit hInit
        hBarLamInit_m hBarLamInit hHInit_m hHInit hbarG_m hbarG hG_m hG k with
      ⟨_, _, _, _, _, _, hh_m, hh, _, hlam⟩
    have hint_lhs : MeasureTheory.Integrable
        (fun ω => Metric.infDist (0 : EuclideanSpace ℝ (Fin N))
          (inclusionOp F (alcorLam α γ barG G barLamInit hInit k ω)) ^ 2) P := by
      simpa only [alcorLam_eq] using
        integrable_infDist_zero_inclusionOp_sq hLF hγ hLip (hh_m.mono (ℱ.le (2 * k + 1))) hh
    have hres : MeasureTheory.MemLp
        (fun ω => alcorH α γ barG G barLamInit hInit k ω -
          operatorH F γ (alcorLam α γ barG G barLamInit hInit k ω)) 2 P := by
      have heq : (fun ω => alcorH α γ barG G barLamInit hInit k ω -
            operatorH F γ (alcorLam α γ barG G barLamInit hInit k ω)) =
          fun ω => alcorH α γ barG G barLamInit hInit k ω -
            (alcorLam α γ barG G barLamInit hInit k ω +
              γ • F (alcorLam α γ barG G barLamInit hInit k ω)) :=
        funext fun ω => by rw [operatorH_def]
      rw [heq]
      exact hh.sub (hlam.add ((memLp_comp_lipschitz hLF hLip hlam).const_smul γ))
    have hmono := MeasureTheory.integral_mono hint_lhs
      ((integrable_norm_sq_of_memLp hres).const_mul (1 / γ ^ 2)) fun ω => by
        simpa only [alcorLam_eq] using
          infDist_zero_inclusionOp_sq_le F hγ (alcorH α γ barG G barLamInit hInit k ω)
    rwa [MeasureTheory.integral_const_mul] at hmono
  have hmin_le :
      mMin ≤ (1 / γ ^ 2) * ∑ k ∈ Finset.range (K + 1),
        (α k / Sα) *
          ∫ ω, ‖alcorH α γ barG G barLamInit hInit k ω -
            operatorH F γ (alcorLam α γ barG G barLamInit hInit k ω)‖ ^ 2 ∂P := by
    have hsum_weights : ∑ k ∈ Finset.range (K + 1), (α k / Sα) = 1 := by
      rw [← Finset.sum_div, div_self (ne_of_gt hSα_pos)]
    calc
      mMin = ∑ k ∈ Finset.range (K + 1), (α k / Sα) * mMin := by
        rw [← Finset.sum_mul, hsum_weights, one_mul]
      _ ≤ ∑ k ∈ Finset.range (K + 1),
          (α k / Sα) * ((1 / γ ^ 2) *
            ∫ ω, ‖alcorH α γ barG G barLamInit hInit k ω -
              operatorH F γ (alcorLam α γ barG G barLamInit hInit k ω)‖ ^ 2 ∂P) :=
        Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left ((Finset.inf'_le _ hk).trans (hdist_le k hk))
            (div_nonneg (le_of_lt (hα_pos k hk)) (le_of_lt hSα_pos))
      _ = (1 / γ ^ 2) * ∑ k ∈ Finset.range (K + 1),
          (α k / Sα) *
            ∫ ω, ‖alcorH α γ barG G barLamInit hInit k ω -
              operatorH F γ (alcorLam α γ barG G barLamInit hInit k ω)‖ ^ 2 ∂P := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  have hmul := mul_le_mul_of_nonneg_left hweighted (by positivity : 0 ≤ 1 / γ ^ 2)
  have hdiv_eq :
      (1 / γ ^ 2) *
        ((∫ ω, ‖barLamInit ω - lamStar‖ ^ 2 ∂P +
            alcorA αMax γ L_F *
              ∫ ω, ‖hInit ω - barLamInit ω - γ • F (barLamInit ω)‖ ^ 2 ∂P +
            ∑ k ∈ Finset.range (K + 1),
              (α k ^ 2 * alcorQ αMax γ L_F * (σ ^ 2 / (B k : ℝ)) +
                2 * αBar * α k * γ ^ 4 * L_F ^ 2 * alcorA αMax γ L_F *
                  (σ ^ 2 / (B k : ℝ)))) /
          (alcorMuBar ρ γ αMax αBar L_F * Sα)) =
      (∫ ω, ‖barLamInit ω - lamStar‖ ^ 2 ∂P +
          alcorA αMax γ L_F *
            ∫ ω, ‖hInit ω - barLamInit ω - γ • F (barLamInit ω)‖ ^ 2 ∂P +
          ∑ k ∈ Finset.range (K + 1),
            (α k ^ 2 * alcorQ αMax γ L_F * (σ ^ 2 / (B k : ℝ)) +
              2 * αBar * α k * γ ^ 4 * L_F ^ 2 * alcorA αMax γ L_F *
                (σ ^ 2 / (B k : ℝ)))) /
        (γ ^ 2 * alcorMuBar ρ γ αMax αBar L_F * Sα) := by ring
  linarith [hmin_le, hmul, hdiv_eq]

/-- Specialization of `alcor_subsequential_convergence` to deterministic initial iterates
`barLam₀` and `h₀`, recovering the deterministic initial residual terms of the main theorem. -/
theorem alcor_subsequential_convergence_detInit {N : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [MeasureTheory.IsProbabilityMeasure P] (ℱ : MeasureTheory.Filtration ℕ m)
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {Sstar : Set (EuclideanSpace ℝ (Fin N))} {lamStar : EuclideanSpace ℝ (Fin N)}
    {α : ℕ → ℝ} {B : ℕ → ℕ} {K : ℕ} {αMax αBar γ L_F ρ σ : ℝ}
    {barG G : ℕ → Ω → EuclideanSpace ℝ (Fin N)}
    (barLam₀ h₀ : EuclideanSpace ℝ (Fin N))
    (hLF : 0 ≤ L_F) (hγ : 0 < γ) (hγLF : γ * L_F < 1)
    (hLip : ∀ x y, ‖F x - F y‖ ≤ L_F * ‖x - y‖)
    (hWMVI : SatisfiesWMVI (inclusionOp F) Sstar ρ) (hStar : lamStar ∈ Sstar)
    (hα_pos : ∀ k ∈ Finset.range (K + 1), 0 < α k)
    (hα_lt : ∀ k ∈ Finset.range (K + 1), α k < 1)
    (hα_le : ∀ k ∈ Finset.range (K + 1), α k ≤ αMax) (hαMax_lt : αMax < 1)
    (hαBar_nn : 0 ≤ αBar) (hα_ratio : ∀ k ∈ Finset.range K, α k / α (k + 1) ≤ αBar)
    (hMuBar : 0 < alcorMuBar ρ γ αMax αBar L_F)
    (hB_pos : ∀ k ∈ Finset.range (K + 1), 0 < B k)
    (hbarG_m : ∀ k, StronglyMeasurable[ℱ (2 * k + 1)] (barG k))
    (hbarG : ∀ k, MeasureTheory.MemLp (barG k) 2 P)
    (hG_m : ∀ k, StronglyMeasurable[ℱ (2 * k + 2)] (G k))
    (hG : ∀ k, MeasureTheory.MemLp (G k) 2 P)
    (hCondBarG : ∀ k ∈ Finset.range (K + 1),
      MeasureTheory.condExp (ℱ (2 * k)) P (barG k) =ᵐ[P]
        fun ω => F (alcorBarLam α γ barG G (fun _ => barLam₀) (fun _ => h₀) k ω))
    (hVarBarG : ∀ k ∈ Finset.range (K + 1),
      ∫ ω, ‖barG k ω -
          F (alcorBarLam α γ barG G (fun _ => barLam₀) (fun _ => h₀) k ω)‖ ^ 2 ∂P ≤
        σ ^ 2 / (B k : ℝ))
    (hCondG : ∀ k ∈ Finset.range (K + 1),
      MeasureTheory.condExp (ℱ (2 * k + 1)) P (G k) =ᵐ[P]
        fun ω => F (alcorLam α γ barG G (fun _ => barLam₀) (fun _ => h₀) k ω))
    (hVarG : ∀ k ∈ Finset.range (K + 1),
      ∫ ω, ‖G k ω -
          F (alcorLam α γ barG G (fun _ => barLam₀) (fun _ => h₀) k ω)‖ ^ 2 ∂P ≤
        σ ^ 2 / (B k : ℝ)) :
    Finset.inf' (Finset.range (K + 1)) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero K))
        (fun k => ∫ ω, Metric.infDist (0 : EuclideanSpace ℝ (Fin N))
          (inclusionOp F
            (alcorLam α γ barG G (fun _ => barLam₀) (fun _ => h₀) k ω)) ^ 2 ∂P) ≤
      (‖barLam₀ - lamStar‖ ^ 2 +
          alcorA αMax γ L_F * ‖h₀ - barLam₀ - γ • F barLam₀‖ ^ 2 +
          ∑ k ∈ Finset.range (K + 1),
            (α k ^ 2 * alcorQ αMax γ L_F * (σ ^ 2 / (B k : ℝ)) +
              2 * αBar * α k * γ ^ 4 * L_F ^ 2 * alcorA αMax γ L_F *
                (σ ^ 2 / (B k : ℝ)))) /
        (γ ^ 2 * alcorMuBar ρ γ αMax αBar L_F * ∑ l ∈ Finset.range (K + 1), α l) := by
  have hmain := alcor_subsequential_convergence ℱ hLF hγ hγLF hLip hWMVI hStar
    hα_pos hα_lt hα_le hαMax_lt hαBar_nn hα_ratio hMuBar hB_pos
    MeasureTheory.stronglyMeasurable_const (MeasureTheory.memLp_const barLam₀)
    MeasureTheory.stronglyMeasurable_const (MeasureTheory.memLp_const h₀)
    hbarG_m hbarG hG_m hG hCondBarG hVarBarG hCondG hVarG
  simpa only [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul] using hmain

/-- Main subsequential convergence theorem (`thm:conv`, `eq:conv`) driven directly by minibatch
sample averages `sampleAvgF` (`eq:meanF`) via `minibatch_variance_bound` (`eq:minibatchvar`). -/
theorem alcor_subsequential_convergence_minibatch {N : ℕ} {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [MeasureTheory.IsProbabilityMeasure P] (ℱ : MeasureTheory.Filtration ℕ m)
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {Sstar : Set (EuclideanSpace ℝ (Fin N))} {lamStar : EuclideanSpace ℝ (Fin N)}
    {α : ℕ → ℝ} {B : ℕ → ℕ} {K : ℕ} {αMax αBar γ L_F ρ σ : ℝ}
    (barSamples samples : ∀ k, Fin (B k) → Ω → EuclideanSpace ℝ (Fin N))
    {barLamInit hInit : Ω → EuclideanSpace ℝ (Fin N)}
    (hLF : 0 ≤ L_F) (hγ : 0 < γ) (hγLF : γ * L_F < 1)
    (hLip : ∀ x y, ‖F x - F y‖ ≤ L_F * ‖x - y‖)
    (hWMVI : SatisfiesWMVI (inclusionOp F) Sstar ρ) (hStar : lamStar ∈ Sstar)
    (hα_pos : ∀ k ∈ Finset.range (K + 1), 0 < α k)
    (hα_lt : ∀ k ∈ Finset.range (K + 1), α k < 1)
    (hα_le : ∀ k ∈ Finset.range (K + 1), α k ≤ αMax) (hαMax_lt : αMax < 1)
    (hαBar_nn : 0 ≤ αBar) (hα_ratio : ∀ k ∈ Finset.range K, α k / α (k + 1) ≤ αBar)
    (hMuBar : 0 < alcorMuBar ρ γ αMax αBar L_F)
    (hB_pos : ∀ k ∈ Finset.range (K + 1), 0 < B k)
    (hBarLamInit_m : StronglyMeasurable[ℱ 0] barLamInit)
    (hBarLamInit : MeasureTheory.MemLp barLamInit 2 P)
    (hHInit_m : StronglyMeasurable[ℱ 0] hInit) (hHInit : MeasureTheory.MemLp hInit 2 P)
    (hbarSamples_m : ∀ k j, StronglyMeasurable[ℱ (2 * k + 1)] (barSamples k j))
    (hbarSamples : ∀ k j, MeasureTheory.MemLp (barSamples k j) 2 P)
    (hsamples_m : ∀ k j, StronglyMeasurable[ℱ (2 * k + 2)] (samples k j))
    (hsamples : ∀ k j, MeasureTheory.MemLp (samples k j) 2 P)
    (hCondBar : ∀ k ∈ Finset.range (K + 1), ∀ j : Fin (B k),
      MeasureTheory.condExp (ℱ (2 * k)) P (barSamples k j) =ᵐ[P]
        fun ω => F (alcorBarLam α γ
          (fun k ω => sampleAvgF fun j => barSamples k j ω)
          (fun k ω => sampleAvgF fun j => samples k j ω) barLamInit hInit k ω))
    (hOrthBar : ∀ k ∈ Finset.range (K + 1), ∀ i j : Fin (B k), i ≠ j →
      ∫ ω, ⟪barSamples k i ω - F (alcorBarLam α γ
          (fun k ω => sampleAvgF fun j => barSamples k j ω)
          (fun k ω => sampleAvgF fun j => samples k j ω) barLamInit hInit k ω),
        barSamples k j ω - F (alcorBarLam α γ
          (fun k ω => sampleAvgF fun j => barSamples k j ω)
          (fun k ω => sampleAvgF fun j => samples k j ω) barLamInit hInit k ω)⟫_ℝ ∂P = 0)
    (hVarBar : ∀ k ∈ Finset.range (K + 1), ∀ j : Fin (B k),
      ∫ ω, ‖barSamples k j ω - F (alcorBarLam α γ
          (fun k ω => sampleAvgF fun j => barSamples k j ω)
          (fun k ω => sampleAvgF fun j => samples k j ω) barLamInit hInit k ω)‖ ^ 2 ∂P ≤
        σ ^ 2)
    (hCond : ∀ k ∈ Finset.range (K + 1), ∀ j : Fin (B k),
      MeasureTheory.condExp (ℱ (2 * k + 1)) P (samples k j) =ᵐ[P]
        fun ω => F (alcorLam α γ
          (fun k ω => sampleAvgF fun j => barSamples k j ω)
          (fun k ω => sampleAvgF fun j => samples k j ω) barLamInit hInit k ω))
    (hOrth : ∀ k ∈ Finset.range (K + 1), ∀ i j : Fin (B k), i ≠ j →
      ∫ ω, ⟪samples k i ω - F (alcorLam α γ
          (fun k ω => sampleAvgF fun j => barSamples k j ω)
          (fun k ω => sampleAvgF fun j => samples k j ω) barLamInit hInit k ω),
        samples k j ω - F (alcorLam α γ
          (fun k ω => sampleAvgF fun j => barSamples k j ω)
          (fun k ω => sampleAvgF fun j => samples k j ω) barLamInit hInit k ω)⟫_ℝ ∂P = 0)
    (hVar : ∀ k ∈ Finset.range (K + 1), ∀ j : Fin (B k),
      ∫ ω, ‖samples k j ω - F (alcorLam α γ
          (fun k ω => sampleAvgF fun j => barSamples k j ω)
          (fun k ω => sampleAvgF fun j => samples k j ω) barLamInit hInit k ω)‖ ^ 2 ∂P ≤
        σ ^ 2) :
    Finset.inf' (Finset.range (K + 1)) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero K))
        (fun k => ∫ ω, Metric.infDist (0 : EuclideanSpace ℝ (Fin N))
          (inclusionOp F (alcorLam α γ
            (fun k ω => sampleAvgF fun j => barSamples k j ω)
            (fun k ω => sampleAvgF fun j => samples k j ω) barLamInit hInit k ω)) ^ 2 ∂P) ≤
      (∫ ω, ‖barLamInit ω - lamStar‖ ^ 2 ∂P +
          alcorA αMax γ L_F *
            ∫ ω, ‖hInit ω - barLamInit ω - γ • F (barLamInit ω)‖ ^ 2 ∂P +
          ∑ k ∈ Finset.range (K + 1),
            (α k ^ 2 * alcorQ αMax γ L_F * (σ ^ 2 / (B k : ℝ)) +
              2 * αBar * α k * γ ^ 4 * L_F ^ 2 * alcorA αMax γ L_F *
                (σ ^ 2 / (B k : ℝ)))) /
        (γ ^ 2 * alcorMuBar ρ γ αMax αBar L_F * ∑ l ∈ Finset.range (K + 1), α l) := by
  set barG : ℕ → Ω → EuclideanSpace ℝ (Fin N) := fun k ω => sampleAvgF fun j => barSamples k j ω
  set G : ℕ → Ω → EuclideanSpace ℝ (Fin N) := fun k ω => sampleAvgF fun j => samples k j ω
  have hbarG_m : ∀ k, StronglyMeasurable[ℱ (2 * k + 1)] (barG k) :=
    fun k => stronglyMeasurable_sampleAvgF (hbarSamples_m k)
  have hbarG : ∀ k, MeasureTheory.MemLp (barG k) 2 P :=
    fun k => memLp_sampleAvgF (hbarSamples k)
  have hG_m : ∀ k, StronglyMeasurable[ℱ (2 * k + 2)] (G k) :=
    fun k => stronglyMeasurable_sampleAvgF (hsamples_m k)
  have hG : ∀ k, MeasureTheory.MemLp (G k) 2 P :=
    fun k => memLp_sampleAvgF (hsamples k)
  refine alcor_subsequential_convergence ℱ hLF hγ hγLF hLip hWMVI hStar
    hα_pos hα_lt hα_le hαMax_lt hαBar_nn hα_ratio hMuBar hB_pos
    hBarLamInit_m hBarLamInit hHInit_m hHInit hbarG_m hbarG hG_m hG
    (fun k hk => condExp_sampleAvgF (hB_pos k hk)
      (fun j => (hbarSamples k j).integrable one_le_two) (hCondBar k hk))
    (fun k hk => by
      have hbl := (alcor_stronglyMeasurable_and_memLp ℱ α γ barG G barLamInit hInit
        hBarLamInit_m hBarLamInit hHInit_m hHInit hbarG_m hbarG hG_m hG k).2.2.2.1
      have hFbl := memLp_comp_lipschitz hLF hLip hbl
      exact minibatch_variance_bound (hB_pos k hk) (fun j => (hbarSamples k j).sub hFbl)
        (hOrthBar k hk) (hVarBar k hk))
    (fun k hk => condExp_sampleAvgF (hB_pos k hk)
      (fun j => (hsamples k j).integrable one_le_two) (hCond k hk))
    (fun k hk => by
      have hlam := (alcor_stronglyMeasurable_and_memLp ℱ α γ barG G barLamInit hInit
        hBarLamInit_m hBarLamInit hHInit_m hHInit hbarG_m hbarG hG_m hG k).2.2.2.2.2.2.2.2.2
      have hFlam := memLp_comp_lipschitz hLF hLip hlam
      exact minibatch_variance_bound (hB_pos k hk) (fun j => (hsamples k j).sub hFlam)
        (hOrth k hk) (hVar k hk))

end

end Papers.arxiv_2311_04600
