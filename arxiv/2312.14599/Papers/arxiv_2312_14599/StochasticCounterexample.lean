module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Cyranka, Piotr B. Mucha, "A
   Polarization Opinion Model Inspired by Bounded Confidence Communications", arXiv:2312.14599
   (v1), https://arxiv.org/abs/2312.14599. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14599.StochasticConvergence
public import Mathlib.Probability.ProductMeasure

import Papers.arxiv_2312_14599.ConvexHullAndGradient
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.Independence.InfinitePi

/-!
# Stochastic Model Counterexample and Non-Vacuity Witness

Concrete counterexample to single-step fixed-`S` convergence in Theorem 2 (Section 4) and a joint
non-vacuity witness for `Papers.arxiv_2312_14599.tendsto_prob_friendPooled_eq` in Jacek Cyranka and
Piotr B. Mucha (*A Polarization Opinion Model Inspired by Bounded Confidence Communications*,
`arXiv:2312.14599v1`).

## Main declarations

* `Papers.arxiv_2312_14599.erratum_thm2_single_step_fixed_S`: counterexample (`N = 3`, `S = 1`,
  `D = 1`, `g(w) = ‖w‖^2`, `z₀ = (-1, 1, 1/5)`, `k = 2`) showing `l(2)[0] = 1` is strictly
  perturbation-stable, yet for every `t ∈ (0, 1/20)` the single-step match probability along
  `detTrajectory` equals `1 / 3 ≠ 1` for all `Δt ∈ (0, 1)`, refuting `\Delta t → 0^+` convergence
  to `1` without time-step pooling.
* `Papers.arxiv_2312_14599.tendsto_prob_friendPooled_eq_nonvacuous`: concrete product-measure
  non-vacuity witness on `Ω := ℕ × Fin 1 → Fin 3` jointly satisfying every hypothesis of
  `tendsto_prob_friendPooled_eq` (`M = 2`, `R = 2`, `B = 4`, `δ = 1/10`, `Δt₀ = 1/200`, `n₀ = 0`).

## Source correspondence

* Section 4 (Theorem 2 and Eq. (28)) of `arXiv:2312.14599v1`; see
  `Papers/arxiv_2312_14599/README.md` (Formalization Notes, item 2).
-/

public section

namespace Papers.arxiv_2312_14599

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

private def cexPoint (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ x

private lemma cexPoint_zero (x : ℝ) : (cexPoint x) 0 = x := rfl

private def cexConfig : Config 3 1 :=
  ![cexPoint (-1), cexPoint 1, cexPoint (1 / 5)]

private def cexPotential (w : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ‖w‖ ^ 2

private lemma gradient_cexPotential (w : EuclideanSpace ℝ (Fin 1)) :
    gradient cexPotential w = (2 : ℝ) • w := by
  have hfderiv : HasFDerivAt cexPotential (2 • innerSL ℝ w) w :=
    (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have hgrad : HasGradientAt cexPotential ((2 : ℝ) • w) w := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hfderiv using 1
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
  exact hgrad.gradient

private lemma vchIndices_perturbation_eq {z' : Config 3 1}
    (hz' : ∀ j : Fin 3, ‖z' j - cexConfig j‖ < 1 / 10) :
    vchIndices z' = ({0, 1} : Finset (Fin 3)) := by
  have h0_lt : z' 0 0 < -9 / 10 := by
    have hlt := lt_of_le_of_lt (PiLp.norm_apply_le (z' 0 - cexConfig 0) 0) (hz' 0)
    rw [PiLp.sub_apply, Real.norm_eq_abs, abs_lt] at hlt
    have hcex : cexConfig 0 0 = -1 := rfl
    linarith
  have h1_gt : 9 / 10 < z' 1 0 := by
    have hlt := lt_of_le_of_lt (PiLp.norm_apply_le (z' 1 - cexConfig 1) 0) (hz' 1)
    rw [PiLp.sub_apply, Real.norm_eq_abs, abs_lt] at hlt
    have hcex : cexConfig 1 0 = 1 := rfl
    linarith
  have h2_gt : 1 / 10 < z' 2 0 := by
    have hlt := lt_of_le_of_lt (PiLp.norm_apply_le (z' 2 - cexConfig 2) 0) (hz' 2)
    rw [PiLp.sub_apply, Real.norm_eq_abs, abs_lt] at hlt
    have hcex : cexConfig 2 0 = 1 / 5 := rfl
    linarith
  have h2_lt : z' 2 0 < 3 / 10 := by
    have hlt := lt_of_le_of_lt (PiLp.norm_apply_le (z' 2 - cexConfig 2) 0) (hz' 2)
    rw [PiLp.sub_apply, Real.norm_eq_abs, abs_lt] at hlt
    have hcex : cexConfig 2 0 = 1 / 5 := rfl
    linarith
  have hbox : convexHull ℝ (Set.range z') ⊆
      {x : EuclideanSpace ℝ (Fin 1) | z' 0 0 ≤ x 0 ∧ x 0 ≤ z' 1 0} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp only [Set.mem_ofPred_eq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        constructor <;> linarith
    · intro x hx y hy u v hu hv huv
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      constructor <;> nlinarith
  have hmem0 : (0 : Fin 3) ∈ vchIndices z' := by
    rw [mem_vchIndices_iff, configConvexHull_def, mem_extremePoints_iff_left]
    refine ⟨subset_convexHull ℝ _ ⟨0, rfl⟩, fun x hx y hy hxy ↦ ?_⟩
    obtain ⟨t₁, t₂, ht₁, ht₂, ht₁₂, hcomb⟩ := hxy
    have hx_ge : z' 0 0 ≤ x 0 := (hbox hx).1
    have hy_ge : z' 0 0 ≤ y 0 := (hbox hy).1
    have hcoord : t₁ * x 0 + t₂ * y 0 = z' 0 0 := by
      have := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hcomb
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
    have hx0 : x 0 = z' 0 0 := by nlinarith
    ext i
    fin_cases i
    exact hx0
  have hmem1 : (1 : Fin 3) ∈ vchIndices z' := by
    rw [mem_vchIndices_iff, configConvexHull_def, mem_extremePoints_iff_left]
    refine ⟨subset_convexHull ℝ _ ⟨1, rfl⟩, fun x hx y hy hxy ↦ ?_⟩
    obtain ⟨t₁, t₂, ht₁, ht₂, ht₁₂, hcomb⟩ := hxy
    have hx_le : x 0 ≤ z' 1 0 := (hbox hx).2
    have hy_le : y 0 ≤ z' 1 0 := (hbox hy).2
    have hcoord : t₁ * x 0 + t₂ * y 0 = z' 1 0 := by
      have := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hcomb
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
    have hx1 : x 0 = z' 1 0 := by nlinarith
    ext i
    fin_cases i
    exact hx1
  have hnotmem2 : (2 : Fin 3) ∉ vchIndices z' := by
    rw [mem_vchIndices_iff, configConvexHull_def, mem_extremePoints_iff_left]
    rintro ⟨_, hext⟩
    have hspan : 0 < z' 1 0 - z' 0 0 := by linarith
    let t₁ : ℝ := (z' 1 0 - z' 2 0) / (z' 1 0 - z' 0 0)
    let t₂ : ℝ := (z' 2 0 - z' 0 0) / (z' 1 0 - z' 0 0)
    have ht₁ : 0 < t₁ := div_pos (by linarith) hspan
    have ht₂ : 0 < t₂ := div_pos (by linarith) hspan
    have ht₁₂ : t₁ + t₂ = 1 := by
      dsimp [t₁, t₂]
      field_simp [hspan.ne']
      ring
    have hseg : z' 2 ∈ openSegment ℝ (z' 0) (z' 1) := by
      refine ⟨t₁, t₂, ht₁, ht₂, ht₁₂, ?_⟩
      ext i
      fin_cases i
      simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t₁, t₂]
      field_simp [hspan.ne']
      ring
    have h0_in : z' 0 ∈ convexHull ℝ (Set.range z') := subset_convexHull ℝ (Set.range z') ⟨0, rfl⟩
    have h1_in : z' 1 ∈ convexHull ℝ (Set.range z') := subset_convexHull ℝ (Set.range z') ⟨1, rfl⟩
    have heq := hext (z' 0) h0_in (z' 1) h1_in hseg
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    linarith
  ext j
  fin_cases j <;> simp [hmem0, hmem1, hnotmem2]

private lemma singleStep_match_prob_on_ball {z' : Config 3 1}
    (hz' : ∀ j : Fin 3, ‖z' j - cexConfig j‖ < 1 / 10) :
    let P_unif : Measure (Fin 3) := ((1 : ENNReal) / 3) • Measure.count
    friendVCH cexPotential z' 2 = 1 ∧
      friendSubsample cexPotential z' (fun _ : Fin 1 ↦ (1 : Fin 3)) 2 = 0 ∧
      P_unif {s : Fin 3 | friendSubsample cexPotential z' (fun _ : Fin 1 ↦ s) 2 =
        friendVCH cexPotential z' 2} = ENNReal.ofReal (1 / 3) := by
  intro P_unif
  have hvch : vchIndices z' = ({0, 1} : Finset (Fin 3)) := vchIndices_perturbation_eq hz'
  have hz'0_hi : z' 0 0 < -9 / 10 := by
    have hlt := lt_of_le_of_lt (PiLp.norm_apply_le (z' 0 - cexConfig 0) 0) (hz' 0)
    rw [PiLp.sub_apply, Real.norm_eq_abs, abs_lt] at hlt
    have h0 : cexConfig 0 0 = -1 := rfl
    linarith
  have hz'1_lo : 9 / 10 < z' 1 0 := by
    have hlt := lt_of_le_of_lt (PiLp.norm_apply_le (z' 1 - cexConfig 1) 0) (hz' 1)
    rw [PiLp.sub_apply, Real.norm_eq_abs, abs_lt] at hlt
    have h1 : cexConfig 1 0 = 1 := rfl
    linarith
  have hz'1_hi : z' 1 0 < 11 / 10 := by
    have hlt := lt_of_le_of_lt (PiLp.norm_apply_le (z' 1 - cexConfig 1) 0) (hz' 1)
    rw [PiLp.sub_apply, Real.norm_eq_abs, abs_lt] at hlt
    have h1 : cexConfig 1 0 = 1 := rfl
    linarith
  have hz'2_lo : 1 / 10 < z' 2 0 := by
    have hlt := lt_of_le_of_lt (PiLp.norm_apply_le (z' 2 - cexConfig 2) 0) (hz' 2)
    rw [PiLp.sub_apply, Real.norm_eq_abs, abs_lt] at hlt
    have h2 : cexConfig 2 0 = 1 / 5 := rfl
    linarith
  have hz'2_hi : z' 2 0 < 3 / 10 := by
    have hlt := lt_of_le_of_lt (PiLp.norm_apply_le (z' 2 - cexConfig 2) 0) (hz' 2)
    rw [PiLp.sub_apply, Real.norm_eq_abs, abs_lt] at hlt
    have h2 : cexConfig 2 0 = 1 / 5 := rfl
    linarith
  have htheta_pos : 0 < (thetaVec cexPotential z' 2) 0 := by
    have hsum : (thetaVec cexPotential z' 2) 0 =
        (2 / 3 : ℝ) * (2 * z' 2 0 - z' 0 0 - z' 1 0) := by
      rw [show cexPotential = fun w : EuclideanSpace ℝ (Fin 1) ↦ ‖w‖ ^ 2 from rfl,
        thetaVec_normSq, centerOfMass_apply, Fin.sum_univ_three]
      simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
      ring
    rw [hsum]
    linarith
  have hfriend_det : friendVCH cexPotential z' 2 = 1 := by
    rw [friendVCH_def]
    refine argStarMax_eq_of_strict _ _ _ (by simp [hvch]) fun i hi hne ↦ ?_
    rw [hvch, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · simp only [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_one, PiLp.sub_apply,
        star_trivial, dotProduct]
      nlinarith
    · exact False.elim (hne rfl)
  have hsub0 : friendSubsample cexPotential z' (fun _ : Fin 1 ↦ (0 : Fin 3)) 2 = 1 := by
    rw [friendSubsample_def]
    refine argStarMax_eq_of_strict _ _ _ (by simp [hvch]) fun i hi hne ↦ ?_
    rw [hvch, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · simp only [thetaSubsample_def, gradient_cexPotential, Fin.sum_univ_one,
        EuclideanSpace.inner_eq_star_dotProduct, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        star_trivial, dotProduct]
      nlinarith
    · exact False.elim (hne rfl)
  have hsub1 : friendSubsample cexPotential z' (fun _ : Fin 1 ↦ (1 : Fin 3)) 2 = 0 := by
    rw [friendSubsample_def]
    refine argStarMax_eq_of_strict _ _ _ (by simp [hvch]) fun i hi hne ↦ ?_
    rw [hvch, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact False.elim (hne rfl)
    · simp only [thetaSubsample_def, gradient_cexPotential, Fin.sum_univ_one,
        EuclideanSpace.inner_eq_star_dotProduct, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        star_trivial, dotProduct]
      nlinarith
  have hsub2 : friendSubsample cexPotential z' (fun _ : Fin 1 ↦ (2 : Fin 3)) 2 = 0 := by
    rw [friendSubsample_def]
    refine le_antisymm (argStarMax_le_of_max _ _ _ (by simp [hvch]) fun i hi ↦ ?_)
      (Fin.zero_le _)
    rw [hvch, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;>
      simp [thetaSubsample_def, gradient_cexPotential]
  refine ⟨hfriend_det, hsub1, ?_⟩
  have hevent :
      {s : Fin 3 | friendSubsample cexPotential z' (fun _ : Fin 1 ↦ s) 2 =
        friendVCH cexPotential z' 2} = ({0} : Set (Fin 3)) := by
    ext s
    rw [hfriend_det]
    fin_cases s <;> simp [hsub0, hsub1, hsub2]
  rw [hevent]
  simp [P_unif]

private lemma detTrajectory_cexConfig_bounds {Δt : ℝ} (hΔt0 : 0 ≤ Δt) (hΔt1 : Δt ≤ 1) :
    ∀ (n : ℕ) (i j : Fin 3),
      ‖detTrajectory cexPotential Δt cexConfig n i -
        detTrajectory cexPotential Δt cexConfig n j‖ ≤ 2 := by
  have hbox0 : configConvexHull cexConfig ⊆
      {w : EuclideanSpace ℝ (Fin 1) | -1 ≤ w 0 ∧ w 0 ≤ 1} := by
    rw [configConvexHull_def]
    refine convexHull_min ?_ ?_
    · rintro _ ⟨i, rfl⟩
      fin_cases i <;>
        simp [cexConfig, cexPoint_zero]; norm_num
    · intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      constructor <;> nlinarith
  intro n i j
  have hsub := configConvexHull_detTrajectory_antitone cexPotential hΔt0 hΔt1 cexConfig
    (Nat.zero_le n)
  rw [detTrajectory_zero] at hsub
  have hi_mem : detTrajectory cexPotential Δt cexConfig n i ∈ configConvexHull cexConfig :=
    hsub (by rw [configConvexHull_def]; exact subset_convexHull ℝ _ ⟨i, rfl⟩)
  have hj_mem : detTrajectory cexPotential Δt cexConfig n j ∈ configConvexHull cexConfig :=
    hsub (by rw [configConvexHull_def]; exact subset_convexHull ℝ _ ⟨j, rfl⟩)
  obtain ⟨hi_lo, hi_hi⟩ := hbox0 hi_mem
  obtain ⟨hj_lo, hj_hi⟩ := hbox0 hj_mem
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs,
    PiLp.sub_apply, abs_le]
  constructor <;> linarith

/-- Errata counterexample to Theorem 2 (`arXiv:2312.14599v1`, Section 4): for `N = 3`, `S = 1 ≤ N`,
`D = 1`, `g(w) = ‖w‖^2`, `z₀ = (-1, 1, 1/5)`, and `k = 2`, the deterministic leader `l(2)[0] = 1`
is strictly perturbation-stable (`IsPerturbationStable g z₀ 2 (1 / 10)`), yet for the subsample
`sample = (1)` of size `S = 1` the stochastic leader is `l_S(2)[0] = 0 ≠ 1`, the single-step
uniform match probability on `detTrajectory g Δt z₀ l` equals `1 / 3` for all `0 < Δt < 1` and
`(l : ℝ) * Δt < 1 / 20`, and for every `t ∈ (0, 1 / 20)` the match probability at step
`⌊t / Δt⌋` fails to converge to `1` as `Δt → 0^+`. -/
theorem erratum_thm2_single_step_fixed_S :
    let pt : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ x
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ ‖w‖ ^ 2
    let z₀ : Config 3 1 := ![pt (-1), pt 1, pt (1 / 5)]
    let P_unif : Measure (Fin 3) := ((1 : ENNReal) / 3) • Measure.count
    IsPerturbationStable g z₀ 2 (1 / 10) ∧
      friendVCH g z₀ 2 = 1 ∧
      friendSubsample g z₀ (fun _ : Fin 1 ↦ (1 : Fin 3)) 2 = 0 ∧
      (∀ Δt ∈ Set.Ioo (0 : ℝ) 1, ∀ l : ℕ, (l : ℝ) * Δt < 1 / 20 →
        P_unif {s : Fin 3 |
          friendSubsample g (detTrajectory g Δt z₀ l) (fun _ : Fin 1 ↦ s) 2 =
            friendVCH g (detTrajectory g Δt z₀ l) 2} = ENNReal.ofReal (1 / 3)) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) (1 / 20),
        ¬ Tendsto (fun Δt : ℝ ↦ P_unif {s : Fin 3 |
          friendSubsample g (detTrajectory g Δt z₀ (Nat.floor (t / Δt))) (fun _ : Fin 1 ↦ s) 2 =
            friendVCH g (detTrajectory g Δt z₀ (Nat.floor (t / Δt))) 2})
          (𝓝[>] 0) (𝓝 1)) := by
  intro pt g z₀ P_unif
  have hg_eq : g = cexPotential := rfl
  have hz₀_eq : z₀ = cexConfig := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hball0 : ∀ j : Fin 3, ‖z₀ j - cexConfig j‖ < 1 / 10 := fun j ↦ by
    simp [hz₀_eq]
  have hbase := singleStep_match_prob_on_ball hball0
  have htheta : (thetaVec g z₀ 2) 0 = 4 / 15 := by
    have hc0 : (cexConfig 0) 0 = -1 := rfl
    have hc1 : (cexConfig 1) 0 = 1 := rfl
    have hc2 : (cexConfig 2) 0 = 1 / 5 := rfl
    rw [thetaVec_normSq, centerOfMass_apply, Fin.sum_univ_three]
    simp only [hz₀_eq, PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul, hc0, hc1, hc2]
    norm_num
  have hstab : IsPerturbationStable g z₀ 2 (1 / 10) := by
    rw [isPerturbationStable_iff]
    refine ⟨by norm_num, fun Z z' hZ hz' ↦ ?_⟩
    have hvch : vchIndices z' = ({0, 1} : Finset (Fin 3)) :=
      vchIndices_perturbation_eq (by simpa [hz₀_eq] using hz')
    have hZ0 : |(Z) 0| < 1 / 10 := by
      have hlt := lt_of_le_of_lt (PiLp.norm_apply_le Z 0) hZ
      rwa [Real.norm_eq_abs] at hlt
    have hz'0 : z' 0 0 < -9 / 10 := by
      have hlt := lt_of_le_of_lt (PiLp.norm_apply_le (z' 0 - z₀ 0) 0) (hz' 0)
      rw [PiLp.sub_apply, Real.norm_eq_abs, abs_lt] at hlt
      have h0 : z₀ 0 0 = -1 := rfl
      linarith
    have hz'1 : 9 / 10 < z' 1 0 := by
      have hlt := lt_of_le_of_lt (PiLp.norm_apply_le (z' 1 - z₀ 1) 0) (hz' 1)
      rw [PiLp.sub_apply, Real.norm_eq_abs, abs_lt] at hlt
      have h1 : z₀ 1 0 = 1 := rfl
      linarith
    have htheta_pos : 0 < (thetaVec g z₀ 2 + Z) 0 := by
      rw [PiLp.add_apply, htheta]
      linarith [(abs_lt.mp hZ0).1]
    have hstrict :
        ∀ i ∈ vchIndices z', i ≠ 1 →
          inner ℝ (thetaVec g z₀ 2 + Z) (z' i - z' 2) <
            inner ℝ (thetaVec g z₀ 2 + Z) (z' 1 - z' 2) := by
      intro i hi hne
      rw [hvch, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · simp only [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_one, PiLp.sub_apply,
          star_trivial, dotProduct]
        nlinarith
      · exact False.elim (hne rfl)
    have harg1 :
        argStarMax (vchIndices z') (vchIndices_nonempty z')
          (fun j ↦ inner ℝ (thetaVec g z₀ 2 + Z) (z' j - z' 2)) = 1 :=
      argStarMax_eq_of_strict _ _ _ (by simp [hvch]) hstrict
    exact harg1.trans hbase.1.symm
  have hsteps : ∀ Δt ∈ Set.Ioo (0 : ℝ) 1, ∀ l : ℕ, (l : ℝ) * Δt < 1 / 20 →
      P_unif {s : Fin 3 |
        friendSubsample g (detTrajectory g Δt z₀ l) (fun _ : Fin 1 ↦ s) 2 =
          friendVCH g (detTrajectory g Δt z₀ l) 2} = ENNReal.ofReal (1 / 3) := by
    rintro Δt ⟨hΔt0, hΔt1⟩ l hl
    have hball : ∀ j : Fin 3, ‖detTrajectory g Δt z₀ l j - cexConfig j‖ < 1 / 10 := by
      intro j
      have hsub := norm_detTrajectory_sub_le cexPotential hΔt0.le cexConfig
        (detTrajectory_cexConfig_bounds hΔt0.le hΔt1.le) j 0 l
      rw [zero_add, detTrajectory_zero] at hsub
      have hlt : (l : ℝ) * Δt * 2 < 1 / 10 := by linarith
      simpa [hg_eq, hz₀_eq] using lt_of_le_of_lt hsub hlt
    exact (singleStep_match_prob_on_ball hball).2.2
  refine ⟨hstab, hbase.1, hbase.2.1, hsteps, ?_⟩
  rintro t ⟨ht0, ht1⟩ htend
  have hev_const :
      (fun Δt : ℝ ↦ P_unif {s : Fin 3 |
        friendSubsample g (detTrajectory g Δt z₀ (Nat.floor (t / Δt))) (fun _ : Fin 1 ↦ s) 2 =
          friendVCH g (detTrajectory g Δt z₀ (Nat.floor (t / Δt))) 2}) =ᶠ[𝓝[>] 0]
        fun _ ↦ ENNReal.ofReal (1 / 3) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with Δt hΔt
    have hl : (Nat.floor (t / Δt) : ℝ) * Δt < 1 / 20 := by
      have hfloor_le : (Nat.floor (t / Δt) : ℝ) ≤ t / Δt :=
        Nat.floor_le (div_nonneg ht0.le hΔt.1.le)
      calc
        (Nat.floor (t / Δt) : ℝ) * Δt ≤ (t / Δt) * Δt :=
          mul_le_mul_of_nonneg_right hfloor_le hΔt.1.le
        _ = t := div_mul_cancel₀ t hΔt.1.ne'
        _ < 1 / 20 := ht1
    exact hsteps Δt hΔt (Nat.floor (t / Δt)) hl
  have hconst_tend : Tendsto (fun _ : ℝ ↦ ENNReal.ofReal (1 / 3)) (𝓝[>] 0) (𝓝 1) :=
    htend.congr' hev_const
  have h13_eq_1 : ENNReal.ofReal (1 / 3) = 1 :=
    tendsto_nhds_unique tendsto_const_nhds hconst_tend
  have hreal_eq := congr_arg ENNReal.toReal h13_eq_1
  rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_one] at hreal_eq
  norm_num at hreal_eq

/-- Joint non-vacuity witness for `tendsto_prob_friendPooled_eq`: on the infinite product space
`Ω := ℕ × Fin 1 → Fin 3` equipped with `P := Measure.infinitePi (fun _ ↦ (1/3) • Measure.count)`,
with `N = 3, D = 1, S = 1`, `g(w) = ‖w‖^2`, `M = 2`, `R = 2`, `B = 4`, `δ = 1/10`, `Δt₀ = 1/200`,
`n₀ = 0`, `z₀ = (-1, 1, 1/5)`, `k = 2`, and `ξ Δt r s ω = ω (r.1, s)`, every hypothesis of
`tendsto_prob_friendPooled_eq` holds jointly and the pooled match probability converges to `1` as
`Δt → 0^+`. -/
theorem tendsto_prob_friendPooled_eq_nonvacuous :
    let Ω := ℕ × Fin 1 → Fin 3
    let μ₀ : Measure (Fin 3) := ((1 : ENNReal) / 3) • Measure.count
    let P : Measure Ω := Measure.infinitePi (fun _ : ℕ × Fin 1 ↦ μ₀)
    let pt : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ x
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ ‖w‖ ^ 2
    let z₀ : Config 3 1 := ![pt (-1), pt 1, pt (1 / 5)]
    let Δt₀ : ℝ := 1 / 200
    let ξ : ∀ Δt : ℝ, Fin (Nat.floor (Δt₀ / Δt)) → Fin 1 → Ω → Fin 3 :=
      fun _ r s ω ↦ ω (r.1, s)
    IsProbabilityMeasure P ∧
      LipschitzWith (2 : ℝ≥0) (gradient g) ∧
      (∀ Δt, 0 < Δt → Δt < 1 → ∀ n i j,
        ‖detTrajectory g Δt z₀ n i - detTrajectory g Δt z₀ n j‖ ≤ (2 : ℝ)) ∧
      (∀ Δt, 0 < Δt → Δt < 1 → ∀ m : Fin 3,
        ‖gradient g (detTrajectory g Δt z₀ 0 2 - detTrajectory g Δt z₀ 0 m)‖ ≤ (4 : ℝ)) ∧
      (∀ Δt, 0 < Δt → Δt < 1 → IsPerturbationStable g (detTrajectory g Δt z₀ 0) 2 (1 / 10)) ∧
      ((2 * ((2 : ℝ≥0) : ℝ) * (2 : ℝ) + (2 : ℝ) + 1) * Δt₀ < (1 / 10 : ℝ)) ∧
      (∀ Δt, 0 < Δt → Δt < 1 → ∀ r s, Measurable (ξ Δt r s)) ∧
      (∀ Δt, 0 < Δt → Δt < 1 →
        iIndepFun (fun q : Fin (Nat.floor (Δt₀ / Δt)) × Fin 1 ↦ ξ Δt q.1 q.2) P) ∧
      (∀ Δt, 0 < Δt → Δt < 1 → ∀ r s (i : Fin 3),
        P {ω | ξ Δt r s ω = i} = ENNReal.ofReal (1 / ((3 : ℕ) : ℝ))) ∧
      Tendsto
        (fun Δt ↦ P {ω | ∀ l : ℕ, (l : ℝ) * Δt ≤ Δt₀ →
          friendPooled g (detTrajectory g Δt z₀ 0) (ξ Δt) 2 ω =
            friendVCH g (detTrajectory g Δt z₀ (0 + l)) 2})
        (𝓝[>] 0) (𝓝 1) := by
  intro Ω μ₀ P pt g z₀ Δt₀ ξ
  have hg_eq : g = cexPotential := rfl
  have hz₀_eq : z₀ = cexConfig := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hμ₀_prob : IsProbabilityMeasure μ₀ := by
    refine ⟨?_⟩
    simp only [μ₀, smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    push_cast
    rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have : ∀ _ : ℕ × Fin 1, IsProbabilityMeasure μ₀ := fun _ ↦ hμ₀_prob
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hlip : LipschitzWith (2 : ℝ≥0) (gradient g) := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    have hgrad : ∀ w : EuclideanSpace ℝ (Fin 1), gradient g w = (2 : ℝ) • w := gradient_cexPotential
    rw [dist_eq_norm, dist_eq_norm, hgrad u, hgrad v, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hR : ∀ Δt, 0 < Δt → Δt < 1 → ∀ n i j,
      ‖detTrajectory g Δt z₀ n i - detTrajectory g Δt z₀ n j‖ ≤ (2 : ℝ) := by
    intro Δt h0 h1 n i j
    simpa [hg_eq, hz₀_eq] using detTrajectory_cexConfig_bounds h0.le h1.le n i j
  have hB : ∀ Δt, 0 < Δt → Δt < 1 → ∀ m : Fin 3,
      ‖gradient g (detTrajectory g Δt z₀ 0 2 - detTrajectory g Δt z₀ 0 m)‖ ≤ (4 : ℝ) := by
    intro Δt h0 h1 m
    rw [detTrajectory_zero]
    have hgrad_m : gradient g (z₀ 2 - z₀ m) = (2 : ℝ) • (z₀ 2 - z₀ m) :=
      gradient_cexPotential (z₀ 2 - z₀ m)
    rw [hgrad_m, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hm := hR Δt h0 h1 0 2 m
    rw [detTrajectory_zero] at hm
    linarith
  have hstab : ∀ Δt, 0 < Δt → Δt < 1 →
      IsPerturbationStable g (detTrajectory g Δt z₀ 0) 2 (1 / 10) := by
    intro Δt _ _
    rw [detTrajectory_zero]
    exact erratum_thm2_single_step_fixed_S.1
  have hsmall : (2 * ((2 : ℝ≥0) : ℝ) * (2 : ℝ) + (2 : ℝ) + 1) * Δt₀ < (1 / 10 : ℝ) := by
    dsimp [Δt₀]
    norm_num
  have hmeas : ∀ Δt, 0 < Δt → Δt < 1 → ∀ r s, Measurable (ξ Δt r s) := by
    intro Δt _ _ r s
    exact measurable_pi_apply (r.1, s)
  have hindep : ∀ Δt, 0 < Δt → Δt < 1 →
      iIndepFun (fun q : Fin (Nat.floor (Δt₀ / Δt)) × Fin 1 ↦ ξ Δt q.1 q.2) P := by
    intro Δt _ _
    have hbase := ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℕ × Fin 1 ↦ μ₀) (X := fun _ (x : Fin 3) ↦ x) (fun _ ↦ measurable_id)
    have hinj : Function.Injective (fun q : Fin (Nat.floor (Δt₀ / Δt)) × Fin 1 ↦ (q.1.1, q.2)) := by
      rintro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext (Fin.ext h1) h2
    exact hbase.precomp hinj
  have hunif : ∀ Δt, 0 < Δt → Δt < 1 → ∀ r s (i : Fin 3),
      P {ω | ξ Δt r s ω = i} = ENNReal.ofReal (1 / ((3 : ℕ) : ℝ)) := by
    intro Δt _ _ r s i
    have hmap : P.map (fun ω : Ω ↦ ω (r.1, s)) = μ₀ :=
      Measure.infinitePi_map_eval (fun _ : ℕ × Fin 1 ↦ μ₀) (r.1, s)
    have hpre : {ω : Ω | ξ Δt r s ω = i} = (fun ω : Ω ↦ ω (r.1, s)) ⁻¹' {i} := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply (r.1, s)) (measurableSet_singleton i), hmap]
    simp [μ₀]
  exact ⟨hP_prob, hlip, hR, hB, hstab, hsmall, hmeas, hindep, hunif,
    tendsto_prob_friendPooled_eq Nat.zero_lt_one P hlip z₀ 2 0 (by dsimp [Δt₀]; norm_num)
      hR hB hstab hsmall ξ hmeas hindep hunif⟩

end

end Papers.arxiv_2312_14599
