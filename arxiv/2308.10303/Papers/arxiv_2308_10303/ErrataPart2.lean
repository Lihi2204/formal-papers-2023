module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaushik Mohanta, Jagmohan Tyagi, "Improved
   Hardy inequalities on Riemannian Manifolds", arXiv:2308.10303,
   https://arxiv.org/abs/2308.10303v1, DOI: https://doi.org/10.1080/17476933.2023.2247998.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10303.CriticalBall
public import Papers.arxiv_2308_10303.ErrataHelpers
import PaperLib.Geometry.Riemannian.BallAnnulusBounds
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.MeasureTheory.Integral.Lebesgue.BiUnion
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Formal Counterexamples to Errata 3, 4a, 4b, and 5

Formal disproofs (under standard Lean axioms only) of repairable discrepancies 3–5 in
`arXiv:2308.10303v1`:

* `erratum3_corollary4_printed_dim_disproof` (`main.tex:242, 246`, Corollary 5 `\label{cor2}`):
  printed dimension condition `(N + (d - 1)(p - 1)) / (d(p - 1 + β)) ≤ 0` omits the `-1` shift.
* `erratum4a_corollary5_printed_pde_disproof` (`main.tex:278`, Corollary 6 `\label{cor3}`):
  printed PDE has `-` instead of `+` and drops the `φ^{N-1}` homogeneity factor.
* `erratum4b_corollary5_alpha_ge_disproof` (`main.tex:272-285`, Corollary 6 `\label{cor3}`):
  on the full ball `B_1(0)`, the printed statement omits `α < N - 1`, making the Hardy integral
  infinite while the gradient integral is finite for `u ∈ C_c^1(B_1(0))` with `u ≡ 1` near `0`.
* `erratum5_corollary6_printed_exponent_disproof` (`main.tex:304`, Corollary 7 `\label{cor4}`):
  printed remainder exponent is `x_N^{α + 1}` instead of `x_N^{α - 1}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_10303

open Bundle FiberBundle Filter MeasureTheory Riemannian.Tensor Set TauCeti TauCeti.Manifold
open scoped ContDiff Distributions ENNReal Manifold Topology

private lemma gradient_eq_zero_of_notMem_tsupport {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ tsupport u) :
    gradient u x = 0 := by
  have hev : u =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
    ((isClosed_tsupport u).isOpen_compl.mem_nhds hx) fun y hy ↦
    image_eq_zero_of_notMem_tsupport hy
  rw [gradient, hev.fderiv_eq, fderiv_const_apply]; simp

/-- **Erratum 3** (`main.tex:242, 246`, Corollary 5 `\label{cor2}`): in `ℝ^2 \ {0}` with `p = 2`,
`d = -1`, `α = β = 0`, `V = 0`, `φ = 1`, the printed dimension condition
`(N + (d - 1)(p - 1)) / (d(p - 1 + β)) = 0 ≤ 0` holds, yet the claimed Hardy inequality with
constant `1/4` fails on `C_c^1(ℝ^2 \ {0})` (witnessed by a logarithmic annulus bump). -/
theorem erratum3_corollary4_printed_dim_disproof :
    let N : ℕ := 2
    let p : ℝ := 2
    let d : ℝ := -1
    let α : ℝ := 0
    let β : ℝ := 0
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {0}ᶜ
    (1 < p) ∧ (d ≠ 0) ∧ (p - 1 + β ≠ 0) ∧
    ((α + β) / (p - 1 + β) ≤ 0) ∧
    (((N : ℝ) + (d - 1) * (p - 1)) / (d * (p - 1 + β)) ≤ 0) ∧
    ¬ (∀ u : EuclideanSpace ℝ (Fin 2) → ℝ, IsCc1On (𝓡 2) Ω u →
        (|d * (p - 1 + β)| / p) ^ p *
          ∫ x in Ω, |u x| ^ p / ‖x‖ ^ (p - α * d) ∂volume ≤
        ∫ x in Ω, ‖gradient u x‖ ^ p * ‖x‖ ^ (α * d) ∂volume) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro hclaim
  set Ω : Set (EuclideanSpace ℝ (Fin 2)) := {0}ᶜ
  have hΩ : IsOpen Ω := isClosed_singleton.isOpen_compl
  let ψ : ℝ → ℝ := hermiteBump (-100) (-50) 50 100
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ if x = 0 then 0 else ψ (Real.log ‖x‖)
  have hψ_cd : ContDiff ℝ 1 ψ := contDiff_hermiteBump (-100) (-50) 50 100
  have hu_cc1 : IsCc1On (𝓡 2) Ω u := by
    rw [isCc1On_euclidean_iff]
    have hzero_in : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.exp (-100)),
        u x = 0 := by
      intro x hx
      by_cases hx0 : x = 0
      · simp [u, hx0]
      · simp only [u, hx0, ↓reduceIte]
        have hlt : ‖x‖ < Real.exp (-100) := by
          simpa only [Metric.mem_ball, dist_zero_right] using hx
        have hlog : Real.log ‖x‖ < -100 := by
          rw [← Real.log_exp (-100)]
          exact Real.log_lt_log (norm_pos_iff.mpr hx0) hlt
        exact hermiteBump_eq_zero_of_le (by norm_num) hlog.le
    have hzero_out : ∀ x : EuclideanSpace ℝ (Fin 2), Real.exp 100 ≤ ‖x‖ → u x = 0 := by
      intro x hge
      have hxpos : 0 < ‖x‖ := lt_of_lt_of_le (Real.exp_pos _) hge
      have hx0 : x ≠ 0 := norm_pos_iff.mp hxpos
      simp only [u, hx0, ↓reduceIte]
      have hlog : 100 ≤ Real.log ‖x‖ := by
        rw [← Real.log_exp 100]; exact Real.log_le_log (Real.exp_pos _) hge
      exact hermiteBump_eq_zero_of_ge (by norm_num) hlog
    have hu_cd : ContDiff ℝ 1 u := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx0 : x = 0
      · subst hx0
        have hev : u =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 2))] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem
            (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (Real.exp_pos _))) hzero_in
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · have hev : u =ᶠ[𝓝 x] fun y ↦ ψ (-(-Real.log ‖y‖)) :=
          Filter.eventually_of_mem (hΩ.mem_nhds hx0) fun y hy ↦ by
            simp [u, Set.mem_compl_singleton_iff.mp hy]
        have h1 : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ψ (-(-Real.log ‖y‖))) x :=
          hψ_cd.contDiffAt.comp x (contDiffAt_neg_log_norm hx0).neg
        exact h1.congr_of_eventuallyEq hev
    have hts_sub : tsupport u ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.exp 100) \
        Metric.ball 0 (Real.exp (-100)) := by
      refine closure_minimal (fun x hx ↦ ⟨?_, ?_⟩)
        (Metric.isClosed_closedBall.sdiff Metric.isOpen_ball)
      · rw [Metric.mem_closedBall, dist_zero_right]
        by_contra hgt; push Not at hgt
        exact hx (hzero_out x hgt.le)
      · intro hball; exact hx (hzero_in x hball)
    refine ⟨hu_cd,
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.exp 100)).of_isClosed_subset
        (isClosed_tsupport u) (hts_sub.trans sdiff_subset), fun x hx ↦ ?_⟩
    have hx' := hts_sub hx
    intro hx0; subst hx0
    exact hx'.2 (Metric.mem_ball_self (Real.exp_pos _))
  have hineq := hclaim u hu_cc1
  let A : ℤ → Set (EuclideanSpace ℝ (Fin 2)) := fun k ↦
    Metric.closedBall 0 (Real.exp ((k : ℝ) + 1)) \ Metric.ball 0 (Real.exp (k : ℝ))
  let B : ℤ → Set (EuclideanSpace ℝ (Fin 2)) := fun k ↦
    Metric.ball 0 (Real.exp ((k : ℝ) + 1)) \ Metric.closedBall 0 (Real.exp (k : ℝ))
  have hvol_A : ∀ k : ℤ, (volume : Measure (EuclideanSpace ℝ (Fin 2))) (A k) =
      ENNReal.ofReal ((Real.exp 2 - 1) * Real.exp (2 * (k : ℝ))) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := fun k ↦ by
    rw [volume_closedAnnulus_fin2 (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith))]
    congr 2
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_add, mul_one, Real.exp_add]
    ring
  have hvol_B : ∀ k : ℤ, (volume : Measure (EuclideanSpace ℝ (Fin 2))) (B k) =
      ENNReal.ofReal ((Real.exp 2 - 1) * Real.exp (2 * (k : ℝ))) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := fun k ↦ by
    rw [volume_openAnnulus_fin2 (Real.exp_pos _).le (Real.exp_lt_exp.mpr (by linarith))]
    congr 2
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_add, mul_one, Real.exp_add]
    ring
  have hvol_B1_pos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hgrad_le : ∀ x ∈ Ω, ‖gradient u x‖ ≤ (3 / 100 : ℝ) / ‖x‖ := fun x hx ↦ by
    have hx0 : x ≠ 0 := hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hev : u =ᶠ[𝓝 x] fun y ↦ ψ (Real.log ‖y‖) :=
      Filter.eventually_of_mem (hΩ.mem_nhds hx0) fun y hy ↦ by
        simp [u, Set.mem_compl_singleton_iff.mp hy]
    have hlog_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖y‖)
        (‖x‖ ^ (-2 : ℝ) • innerSL ℝ x) x := by
      have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖y‖)
          (‖x‖⁻¹ • ((1 : ℝ) * ‖x‖ ^ ((1 : ℝ) - 2)) • innerSL ℝ x) x :=
        (Real.hasDerivAt_log hxpos.ne').comp_hasFDerivAt x
          (by simpa only [Real.rpow_one] using TauCeti.hasFDerivAt_norm_rpow_of_ne (1 : ℝ) hx0)
      convert h1 using 1
      rw [smul_smul]; congr 1
      rw [one_mul, ← Real.rpow_neg_one ‖x‖, ← Real.rpow_add hxpos]; norm_num
    have hcomp := (hψ_cd.differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt x hlog_fd
    have hgeq : gradient u x = (deriv ψ (Real.log ‖x‖) * ‖x‖ ^ (-2 : ℝ)) • x := by
      rw [gradient, hev.fderiv_eq,
        show (fun y ↦ ψ (Real.log ‖y‖)) = ψ ∘ (fun y ↦ Real.log ‖y‖) from rfl, hcomp.fderiv]
      apply ext_inner_right ℝ; intro v
      rw [InnerProductSpace.toDual_symm_apply]
      simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
      ring
    have hdψ : |deriv ψ (Real.log ‖x‖)| ≤ 3 / 100 := by
      have h := abs_deriv_hermiteBump_le (a := -100) (b := -50) (c := 50) (d := 100) (w := 50)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Real.log ‖x‖)
      linarith
    rw [hgeq, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hxpos _),
      mul_assoc, ← Real.rpow_add_one hxpos.ne', show (-2 : ℝ) + 1 = -1 by norm_num,
      Real.rpow_neg_one, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hdψ (inv_nonneg.mpr hxpos.le)
  have hRHS_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ‖gradient u x‖ ^ (2 : ℝ) * ‖x‖ ^ ((0 : ℝ) * -1)) Ω volume := by
    have hu_cd := ((isCc1On_euclidean_iff Ω u).1 hu_cc1).1
    have h := integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 2)
      (F := fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖gradient u x‖ ^ (2 : ℝ) * ‖x‖ ^ ((0 : ℝ) * -1))
      hu_cc1
      (fun x _ ↦ ((hu_cd.continuous_gradient one_ne_zero).continuousAt.norm.rpow_const
        (Or.inr (by norm_num))).mul
        (by simpa only [zero_mul, Real.rpow_zero] using
          (continuousAt_const : ContinuousAt (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) x)))
      (fun x hx ↦ by simp [gradient_eq_zero_of_notMem_tsupport hx])
    rwa [riemannianVolume_euclideanSpace] at h
  have hLHS_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
      |u x| ^ (2 : ℝ) / ‖x‖ ^ ((2 : ℝ) - 0 * -1)) Ω volume := by
    have h := integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 2)
      (F := fun x : EuclideanSpace ℝ (Fin 2) ↦ |u x| ^ (2 : ℝ) / ‖x‖ ^ ((2 : ℝ) - 0 * -1)) hu_cc1
      (fun x hx ↦ (hu_cc1.continuous.abs.continuousAt.rpow_const (Or.inr (by norm_num))).div
        (continuous_norm.continuousAt.rpow_const (Or.inr (by norm_num)))
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _).ne')
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
    rwa [riemannianVolume_euclideanSpace] at h
  have hRHS_ub : ∫ x in Ω, ‖gradient u x‖ ^ (2 : ℝ) * ‖x‖ ^ ((0 : ℝ) * -1) ∂volume ≤
      (9 / 50 : ℝ) * (Real.exp 2 - 1) *
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal := by
    have hsupp_sub : ∀ x ∈ Ω, x ∉ ⋃ k ∈ Finset.Ico (-100 : ℤ) 100, A k → gradient u x = 0 := by
      intro x hx hnot
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      by_cases hlt : ‖x‖ < Real.exp (-100)
      · have hev : u =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
          ((isOpen_lt continuous_norm continuous_const).mem_nhds hlt) fun y hy ↦ by
            by_cases hy0 : y = 0
            · simp [u, hy0]
            · simp only [u, hy0, ↓reduceIte]
              have hylt : ‖y‖ < Real.exp (-100) := hy
              have hlog : Real.log ‖y‖ < -100 := by
                rw [← Real.log_exp (-100)]; exact Real.log_lt_log (norm_pos_iff.mpr hy0) hylt
              exact hermiteBump_eq_zero_of_le (by norm_num) hlog.le
        rw [gradient, hev.fderiv_eq, fderiv_const_apply]; simp
      · push Not at hlt
        by_cases hgt : Real.exp 100 < ‖x‖
        · have hev : u =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
            ((isOpen_lt continuous_const continuous_norm).mem_nhds hgt) fun y hy ↦ by
              have hygt : Real.exp 100 < ‖y‖ := hy
              have hy0 : y ≠ 0 := norm_pos_iff.mp (lt_trans (Real.exp_pos _) hygt)
              simp only [u, hy0, ↓reduceIte]
              have hlog : 100 ≤ Real.log ‖y‖ := by
                rw [← Real.log_exp 100]; exact Real.log_le_log (Real.exp_pos _) hygt.le
              exact hermiteBump_eq_zero_of_ge (by norm_num) hlog
          rw [gradient, hev.fderiv_eq, fderiv_const_apply]; simp
        · push Not at hgt
          exfalso
          have hlog_lo : (-100 : ℝ) ≤ Real.log ‖x‖ := by
            rw [← Real.log_exp (-100)]; exact Real.log_le_log (Real.exp_pos _) hlt
          have hlog_hi : Real.log ‖x‖ ≤ 100 := by
            rw [← Real.log_exp 100]; exact Real.log_le_log hxpos hgt
          let m : ℤ := min (Int.floor (Real.log ‖x‖)) 99
          have hm : m ∈ Finset.Ico (-100 : ℤ) 100 := by
            rw [Finset.mem_Ico]
            have hfl : (-100 : ℤ) ≤ Int.floor (Real.log ‖x‖) :=
              Int.le_floor.mpr (by exact_mod_cast hlog_lo)
            exact ⟨le_min hfl (by omega), lt_of_le_of_lt (min_le_right _ _) (by omega)⟩
          refine hnot (mem_biUnion hm ⟨?_, ?_⟩)
          · rw [Metric.mem_closedBall, dist_zero_right, ← Real.exp_log hxpos]
            refine Real.exp_le_exp.mpr ?_
            by_cases hcap : Int.floor (Real.log ‖x‖) ≤ 99
            · rw [show m = Int.floor (Real.log ‖x‖) from min_eq_left hcap]
              exact (Int.lt_floor_add_one (Real.log ‖x‖)).le
            · rw [show m = 99 from min_eq_right (le_of_not_ge hcap)]; norm_num; linarith
          · rw [Metric.mem_ball, dist_zero_right, not_lt, ← Real.exp_log hxpos]
            refine Real.exp_le_exp.mpr ?_
            have : (m : ℝ) ≤ (Int.floor (Real.log ‖x‖) : ℝ) := by exact_mod_cast min_le_left _ _
            exact this.trans (Int.floor_le _)
    have hnn_R : 0 ≤ᵐ[volume.restrict Ω]
        fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖gradient u x‖ ^ (2 : ℝ) * ‖x‖ ^ ((0 : ℝ) * -1) :=
      (ae_restrict_iff' hΩ.measurableSet).2 (Eventually.of_forall fun x _ ↦ by positivity)
    have he2m1 : 0 < Real.exp 2 - 1 := by
      have := Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num); linarith
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hRHS_int hnn_R]
    set U : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ k ∈ Finset.Ico (-100 : ℤ) 100, A k
    have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion _ fun k _ ↦
      Metric.isClosed_closedBall.measurableSet.diff Metric.isOpen_ball.measurableSet
    have hle_U : ∫⁻ x in Ω, ENNReal.ofReal (‖gradient u x‖ ^ (2 : ℝ) *
          ‖x‖ ^ ((0 : ℝ) * -1)) ∂volume ≤
        ∫⁻ x in U, ENNReal.ofReal (‖gradient u x‖ ^ (2 : ℝ) * ‖x‖ ^ ((0 : ℝ) * -1)) ∂volume := by
      rw [← lintegral_indicator hΩ.measurableSet, ← lintegral_indicator hU_meas]
      refine lintegral_mono fun x ↦ ?_
      by_cases hx : x ∈ Ω
      · by_cases hxU : x ∈ U
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxU]
        · rw [Set.indicator_of_mem hx, Set.indicator_of_notMem hxU, hsupp_sub x hx hxU,
            norm_zero, Real.zero_rpow (by norm_num), zero_mul, ENNReal.ofReal_zero]
      · rw [Set.indicator_of_notMem hx]; exact zero_le
    refine hle_U.trans ?_
    calc ∫⁻ x in U, ENNReal.ofReal (‖gradient u x‖ ^ (2 : ℝ) * ‖x‖ ^ ((0 : ℝ) * -1)) ∂volume
        ≤ ∑ k ∈ Finset.Ico (-100 : ℤ) 100,
            ∫⁻ x in A k, ENNReal.ofReal (‖gradient u x‖ ^ (2 : ℝ) *
              ‖x‖ ^ ((0 : ℝ) * -1)) ∂volume := TauCeti.lintegral_biUnion_finset_le _ _ _
      _ ≤ ∑ _k ∈ Finset.Ico (-100 : ℤ) 100,
            ENNReal.ofReal ((9 / 10000 : ℝ) * (Real.exp 2 - 1)) *
              volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hA_meas : MeasurableSet (A k) :=
            Metric.isClosed_closedBall.measurableSet.diff Metric.isOpen_ball.measurableSet
          calc ∫⁻ x in A k, ENNReal.ofReal (‖gradient u x‖ ^ (2 : ℝ) *
                ‖x‖ ^ ((0 : ℝ) * -1)) ∂volume
              ≤ ∫⁻ _ in A k, ENNReal.ofReal ((9 / 10000 : ℝ) *
                  Real.exp (-2 * (k : ℝ))) ∂volume := by
                refine setLIntegral_mono' hA_meas fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
                have hge : Real.exp (k : ℝ) ≤ ‖x‖ := by
                  simpa only [A, Metric.mem_ball, dist_zero_right, not_lt] using hx.2
                have hxpos : 0 < ‖x‖ := lt_of_lt_of_le (Real.exp_pos _) hge
                have hx0 : x ≠ 0 := norm_pos_iff.mp hxpos
                rw [zero_mul, Real.rpow_zero, mul_one, Real.rpow_two]
                have hgl := hgrad_le x hx0
                calc ‖gradient u x‖ ^ 2 ≤ ((3 / 100 : ℝ) / ‖x‖) ^ 2 :=
                      sq_le_sq' (by linarith [norm_nonneg (gradient u x)]) hgl
                  _ ≤ ((3 / 100 : ℝ) / Real.exp (k : ℝ)) ^ 2 := by
                      have hdiv : (3 / 100 : ℝ) / ‖x‖ ≤ (3 / 100 : ℝ) / Real.exp (k : ℝ) :=
                        div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) hge
                      have hdiv_nn : 0 ≤ (3 / 100 : ℝ) / ‖x‖ := by positivity
                      exact sq_le_sq' (by linarith) hdiv
                  _ = (9 / 10000 : ℝ) * Real.exp (-2 * (k : ℝ)) := by
                      rw [div_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, div_eq_mul_inv,
                        ← Real.exp_neg, show -(2 * (k : ℝ)) = -2 * (k : ℝ) by ring]; ring
            _ = ENNReal.ofReal ((9 / 10000 : ℝ) * Real.exp (-2 * (k : ℝ))) * volume (A k) :=
                setLIntegral_const _ _
            _ = ENNReal.ofReal ((9 / 10000 : ℝ) * (Real.exp 2 - 1)) *
                  volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
                rw [hvol_A k, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
                congr 2
                have hexp : Real.exp (-2 * (k : ℝ)) * Real.exp (2 * (k : ℝ)) = 1 := by
                  rw [← Real.exp_add]; simp
                calc (9 / 10000 : ℝ) * Real.exp (-2 * (k : ℝ)) *
                        ((Real.exp 2 - 1) * Real.exp (2 * (k : ℝ)))
                    = (9 / 10000 : ℝ) * (Real.exp 2 - 1) *
                        (Real.exp (-2 * (k : ℝ)) * Real.exp (2 * (k : ℝ))) := by ring
                  _ = (9 / 10000 : ℝ) * (Real.exp 2 - 1) := by rw [hexp, mul_one]
      _ = ENNReal.ofReal ((9 / 50 : ℝ) * (Real.exp 2 - 1) *
            (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal) := by
          have hv : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) =
              ENNReal.ofReal (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal :=
            (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
          rw [Finset.sum_const, Int.card_Ico, show (100 - -100 : ℤ).toNat = 200 by decide,
            nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast 200,
            ← ENNReal.ofReal_mul (by positivity), hv, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]; push_cast; ring
  have hLHS_lb : (50 : ℝ) * (1 - Real.exp (-2)) *
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal ≤
      ∫ x in Ω, |u x| ^ (2 : ℝ) / ‖x‖ ^ ((2 : ℝ) - 0 * -1) ∂volume := by
    have hnn_L : 0 ≤ᵐ[volume.restrict Ω]
        fun x : EuclideanSpace ℝ (Fin 2) ↦ |u x| ^ (2 : ℝ) / ‖x‖ ^ ((2 : ℝ) - 0 * -1) :=
      (ae_restrict_iff' hΩ.measurableSet).2 (Eventually.of_forall fun x _ ↦ by positivity)
    rw [← ENNReal.ofReal_le_ofReal_iff
        (setIntegral_nonneg hΩ.measurableSet fun x _ ↦ by positivity),
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hLHS_int hnn_L]
    have hdisj : PairwiseDisjoint (Finset.Ico (0 : ℤ) 50 : Set ℤ) B := by
      intro i _ j _ hij
      rw [Function.onFun, Set.disjoint_left]
      intro x hxi hxj
      have h1i : ‖x‖ < Real.exp ((i : ℝ) + 1) := by
        simpa only [B, Metric.mem_ball, dist_zero_right] using hxi.1
      have h2i : Real.exp (i : ℝ) < ‖x‖ := by
        simpa only [B, Metric.mem_closedBall, dist_zero_right, not_le] using hxi.2
      have h1j : ‖x‖ < Real.exp ((j : ℝ) + 1) := by
        simpa only [B, Metric.mem_ball, dist_zero_right] using hxj.1
      have h2j : Real.exp (j : ℝ) < ‖x‖ := by
        simpa only [B, Metric.mem_closedBall, dist_zero_right, not_le] using hxj.2
      have hlt_ij : (i : ℝ) < (j : ℝ) + 1 := Real.exp_lt_exp.mp (h2i.trans h1j)
      have hlt_ji : (j : ℝ) < (i : ℝ) + 1 := Real.exp_lt_exp.mp (h2j.trans h1i)
      have hi1 : i < j + 1 := by exact_mod_cast hlt_ij
      have hj1 : j < i + 1 := by exact_mod_cast hlt_ji
      exact hij (by omega)
    have hB_meas : ∀ k ∈ Finset.Ico (0 : ℤ) 50, MeasurableSet (B k) := fun k _ ↦
      Metric.isOpen_ball.measurableSet.diff Metric.isClosed_closedBall.measurableSet
    have hB_sub : (⋃ k ∈ Finset.Ico (0 : ℤ) 50, B k) ⊆ Ω := by
      intro x hx
      rcases mem_iUnion₂.mp hx with ⟨k, _, hxk⟩
      have hgt : Real.exp (k : ℝ) < ‖x‖ := by
        simpa only [B, Metric.mem_closedBall, dist_zero_right, not_le] using hxk.2
      exact norm_pos_iff.mp ((Real.exp_pos _).trans hgt)
    have hmono := lintegral_mono_set (f := fun x : EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal (|u x| ^ (2 : ℝ) / ‖x‖ ^ ((2 : ℝ) - 0 * -1))) (μ := volume) hB_sub
    rw [lintegral_biUnion_finset hdisj hB_meas] at hmono
    refine le_trans ?_ hmono
    calc ENNReal.ofReal ((50 : ℝ) * (1 - Real.exp (-2)) *
            (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal)
        = ∑ _k ∈ Finset.Ico (0 : ℤ) 50,
            ENNReal.ofReal (1 - Real.exp (-2)) *
              volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
          have h1m : 0 < 1 - Real.exp (-2) := by
            have : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); linarith
          rw [Finset.sum_const, Int.card_Ico, show (50 - 0 : ℤ).toNat = 50 by decide,
            nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast 50,
            ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_toReal measure_ball_lt_top.ne]
          push_cast; rfl
      _ ≤ ∑ k ∈ Finset.Ico (0 : ℤ) 50,
            ∫⁻ x in B k, ENNReal.ofReal (|u x| ^ (2 : ℝ) /
              ‖x‖ ^ ((2 : ℝ) - 0 * -1)) ∂volume := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk' : 0 ≤ k ∧ k < 50 := Finset.mem_Ico.mp hk
          calc ENNReal.ofReal (1 - Real.exp (-2)) *
                  volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
              = ENNReal.ofReal (Real.exp (-2 * ((k : ℝ) + 1))) * volume (B k) := by
                rw [hvol_B k, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
                congr 2
                have h1 : Real.exp (-2 * ((k : ℝ) + 1)) * Real.exp (2 * (k : ℝ)) =
                    Real.exp (-2) := by
                  rw [← Real.exp_add]; congr 1; ring
                have h2 : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; simp
                calc 1 - Real.exp (-2)
                    = Real.exp (-2) * (Real.exp 2 - 1) := by linarith
                  _ = Real.exp (-2 * ((k : ℝ) + 1)) *
                        ((Real.exp 2 - 1) * Real.exp (2 * (k : ℝ))) := by
                      rw [← h1]; ring
            _ = ∫⁻ _ in B k, ENNReal.ofReal (Real.exp (-2 * ((k : ℝ) + 1))) ∂volume :=
                (setLIntegral_const _ _).symm
            _ ≤ ∫⁻ x in B k, ENNReal.ofReal (|u x| ^ (2 : ℝ) /
                  ‖x‖ ^ ((2 : ℝ) - 0 * -1)) ∂volume := by
                refine setLIntegral_mono' (hB_meas k hk) fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
                have hlt : ‖x‖ < Real.exp ((k : ℝ) + 1) := by
                  simpa only [B, Metric.mem_ball, dist_zero_right] using hx.1
                have hgt : Real.exp (k : ℝ) < ‖x‖ := by
                  simpa only [B, Metric.mem_closedBall, dist_zero_right, not_le] using hx.2
                have hxpos : 0 < ‖x‖ := (Real.exp_pos _).trans hgt
                have hx0 : x ≠ 0 := norm_pos_iff.mp hxpos
                have hlog_lo : (-50 : ℝ) ≤ Real.log ‖x‖ := by
                  have h1 : (k : ℝ) ≤ Real.log ‖x‖ := by
                    rw [← Real.log_exp (k : ℝ)]; exact Real.log_le_log (Real.exp_pos _) hgt.le
                  have h2 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'.1
                  linarith
                have hlog_hi : Real.log ‖x‖ ≤ 50 := by
                  have h1 : Real.log ‖x‖ ≤ (k : ℝ) + 1 := by
                    rw [← Real.log_exp ((k : ℝ) + 1)]; exact Real.log_le_log hxpos hlt.le
                  have h2 : (k : ℝ) + 1 ≤ 50 := by exact_mod_cast (by omega : k + 1 ≤ 50)
                  linarith
                have hu1 : u x = 1 := by
                  simp only [u, hx0, ↓reduceIte]
                  exact hermiteBump_eq_one (by norm_num) (by norm_num) hlog_lo hlog_hi
                rw [hu1, abs_one, Real.one_rpow, zero_mul, sub_zero, Real.rpow_two]
                have hsq : ‖x‖ ^ 2 ≤ Real.exp (2 * ((k : ℝ) + 1)) := by
                  calc ‖x‖ ^ 2 ≤ (Real.exp ((k : ℝ) + 1)) ^ 2 :=
                        sq_le_sq' (by linarith [norm_nonneg x]) hlt.le
                    _ = Real.exp (2 * ((k : ℝ) + 1)) := by
                        rw [← Real.exp_nat_mul]; push_cast; rfl
                rw [show (-2 * ((k : ℝ) + 1)) = -(2 * ((k : ℝ) + 1)) by ring, Real.exp_neg,
                  ← one_div]
                exact one_div_le_one_div_of_le (sq_pos_of_pos hxpos) hsq
  have he2_lt : Real.exp 2 < 8 := by
    have h1 := Real.exp_one_lt_d9
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 : ℝ)]
  have hem2_lt : Real.exp (-2) < 1 / 4 := by
    have h2 : (4 : ℝ) < Real.exp 2 := by
      have h1 : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (1 : ℝ)]
    rw [Real.exp_neg, ← one_div]
    exact (one_div_lt_one_div (Real.exp_pos 2) (by norm_num)).mpr h2
  have hcoeff : (|(-1 : ℝ) * ((2 : ℝ) - 1 + 0)| / 2) ^ (2 : ℝ) = 1 / 4 := by norm_num
  rw [hcoeff] at hineq
  nlinarith

/-- **Erratum 4a** (`main.tex:278`, Corollary 6 `\label{cor3}` printed PDE): in `B_1(0) ⊂ ℝ^2`
with `N = p = 2`, `α = β = 0`, for EVERY positive constant `C > 0` (in particular
`C = hardyConstantC 2`), there exist a smooth (`C^∞`) positive `φ : B_1(0) → ℝ` and positive
constant `V` satisfying the printed PDE
`Δ_2 φ - ((2 - 1 + α + β) / (‖x‖^2 log ‖x‖)) ⟨∇φ, x⟩ + V / C ≤ 0` everywhere on `B_1(0) \ {0}`,
yet violating the claimed Corollary 6 inequality on `C_c^1(B_1(0) \ {0})`. -/
theorem erratum4a_corollary5_printed_pde_disproof (C : ℝ) (hC : 0 < C) :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let Ω₀ : Set (EuclideanSpace ℝ (Fin 2)) := Ω \ {0}
    ∃ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (V : ℝ),
      ContDiff ℝ ∞ φ ∧
      (∀ x ∈ Ω, 0 < φ x) ∧
      0 < V ∧
      (∀ x ∈ Ω₀, pLaplaceBeltrami (𝓡 2) 2 φ x -
          ((2 - 1 + (0 : ℝ) + 0) / (‖x‖ ^ 2 * Real.log ‖x‖)) * inner ℝ (gradient φ x) x +
          V / C ≤ 0) ∧
      ¬ (∀ u : EuclideanSpace ℝ (Fin 2) → ℝ, IsCc1On (𝓡 2) Ω₀ u →
          ENNReal.ofReal ((|(2 : ℝ) - 1 + 0| / 2) ^ (2 : ℝ)) *
              ∫⁻ x in Ω, ENNReal.ofReal (|u x| ^ (2 : ℝ) /
                (‖x‖ ^ (2 : ℝ) * |Real.log ‖x‖| ^ ((2 : ℝ) - 0))) ∂volume +
            ∫⁻ x in Ω, ENNReal.ofReal (V * |u x| ^ (2 : ℝ) * |Real.log ‖x‖| ^ (0 : ℝ)) ∂volume ≤
          ∫⁻ x in Ω, ENNReal.ofReal (‖gradient u x‖ ^ (2 : ℝ) *
            |Real.log ‖x‖| ^ (0 : ℝ)) ∂volume) := by
  dsimp only
  set Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  set Ω₀ : Set (EuclideanSpace ℝ (Fin 2)) := Ω \ {0}
  have hΩ : IsOpen Ω := Metric.isOpen_ball
  have hΩ₀ : IsOpen Ω₀ := hΩ.sdiff isClosed_singleton
  let b : ℝ → ℝ := hermiteBump (1 / 4) (3 / 8) (5 / 8) (3 / 4)
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ b ‖x‖
  have hu_cc1 : IsCc1On (𝓡 2) Ω₀ u := by
    rw [isCc1On_euclidean_iff]
    have hu_cd : ContDiff ℝ 1 u := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx0 : x = 0
      · subst hx0
        have hev : u =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 2))] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num :
            (0 : ℝ) < 1 / 4))) fun y hy ↦ by
              have hlt : ‖y‖ < 1 / 4 := by simpa only [Metric.mem_ball, dist_zero_right] using hy
              exact hermiteBump_eq_zero_of_le (by norm_num) hlt.le
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · exact (contDiff_hermiteBump _ _ _ _).contDiffAt.comp x
          (by simpa only [Real.rpow_one] using contDiffAt_norm_rpow_ne_zero (1 : ℝ) hx0)
    have hts : tsupport u ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4) \
        Metric.ball 0 (1 / 4) := by
      refine closure_minimal (fun x hx ↦ ⟨?_, ?_⟩)
        (Metric.isClosed_closedBall.sdiff Metric.isOpen_ball)
      · rw [Metric.mem_closedBall, dist_zero_right]
        by_contra hgt; push Not at hgt
        exact hx (hermiteBump_eq_zero_of_ge (by norm_num) hgt.le)
      · intro hball
        have hlt : ‖x‖ < 1 / 4 := by simpa only [Metric.mem_ball, dist_zero_right] using hball
        exact hx (hermiteBump_eq_zero_of_le (by norm_num) hlt.le)
    refine ⟨hu_cd,
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4)).of_isClosed_subset
        (isClosed_tsupport u) (hts.trans sdiff_subset), fun x hx ↦ ?_⟩
    have hx' := hts hx
    have hlt1 : ‖x‖ < 1 := lt_of_le_of_lt
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx'.1) (by norm_num)
    have hne0 : x ≠ 0 := fun h0 ↦ by
      subst h0; exact hx'.2 (Metric.mem_ball_self (by norm_num))
    exact ⟨by simpa only [Ω, Metric.mem_ball, dist_zero_right] using hlt1, hne0⟩
  have hu_cd := ((isCc1On_euclidean_iff Ω₀ u).1 hu_cc1).1
  have hu_cc1_Ω : IsCc1On (𝓡 2) Ω u :=
    (isCc1On_iff _ _ _).mpr ⟨hu_cc1.contMDiff, hu_cc1.hasCompactSupport,
      hu_cc1.tsupport_subset.trans sdiff_subset⟩
  have hu_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ |u x| ^ (2 : ℝ)) Ω volume := by
    have hcc := integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 2)
      (F := fun x : EuclideanSpace ℝ (Fin 2) ↦ |u x| ^ (2 : ℝ)) hu_cc1_Ω
      (fun x _ ↦ hu_cc1.continuous.abs.continuousAt.rpow_const (Or.inr (by norm_num)))
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
    rwa [riemannianVolume_euclideanSpace] at hcc
  have hg_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖gradient u x‖ ^ (2 : ℝ))
      Ω volume := by
    have hcc := integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 2)
      (F := fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖gradient u x‖ ^ (2 : ℝ)) hu_cc1_Ω
      (fun x _ ↦ (hu_cd.continuous_gradient one_ne_zero).continuousAt.norm.rpow_const
        (Or.inr (by norm_num)))
      (fun x hx ↦ by simp [gradient_eq_zero_of_notMem_tsupport hx])
    rwa [riemannianVolume_euclideanSpace] at hcc
  set Iu : ℝ := ∫ x in Ω, |u x| ^ (2 : ℝ) ∂volume
  set Gu : ℝ := ∫ x in Ω, ‖gradient u x‖ ^ (2 : ℝ) ∂volume
  have hGu_nn : 0 ≤ Gu := setIntegral_nonneg hΩ.measurableSet fun x _ ↦ by positivity
  have hIu_pos : 0 < Iu := by
    let S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 (5 / 8) \ Metric.closedBall 0 (3 / 8)
    have hS_meas : MeasurableSet S :=
      Metric.isOpen_ball.measurableSet.diff Metric.isClosed_closedBall.measurableSet
    have hS_sub : S ⊆ Ω := fun x hx ↦ by
      have hlt : ‖x‖ < 5 / 8 := by simpa only [Metric.mem_ball, dist_zero_right] using hx.1
      simpa only [Ω, Metric.mem_ball, dist_zero_right] using hlt.trans (by norm_num)
    have hvolS : 0 < (volume S).toReal := by
      rw [volume_openAnnulus_fin2 (by norm_num) (by norm_num)]
      have hpos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal :=
        ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
          measure_ball_lt_top.ne
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
      positivity
    have hle : (volume S).toReal ≤ Iu := by
      have h1 : (volume S).toReal = ∫ _ in S, (1 : ℝ) ∂volume := by
        rw [setIntegral_const, smul_eq_mul, mul_one]; rfl
      rw [h1]
      refine le_trans (le_of_eq ?_) (setIntegral_mono_set hu_int
        ((ae_restrict_iff' hΩ.measurableSet).2 (Eventually.of_forall fun _ _ ↦ by positivity))
        (Eventually.of_forall hS_sub))
      refine setIntegral_congr_fun hS_meas fun x hx ↦ ?_
      have hlo : 3 / 8 ≤ ‖x‖ := le_of_not_ge (by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hx.2)
      have hhi : ‖x‖ ≤ 5 / 8 := le_of_lt (by
        simpa only [Metric.mem_ball, dist_zero_right] using hx.1)
      have hb1 : b ‖x‖ = 1 :=
        hermiteBump_eq_one (a := 1 / 4) (b := 3 / 8) (c := 5 / 8) (d := 3 / 4)
          (by norm_num) (by norm_num) hlo hhi
      simp only [u, hb1, abs_one, Real.one_rpow]
    exact lt_of_lt_of_le hvolS hle
  set c : ℝ := (Gu + 1) / (4 * C * Iu)
  have hc_pos : 0 < c := by positivity
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ c * (2 - ‖x‖ ^ 2)
  set V : ℝ := 4 * C * c
  have hV_pos : 0 < V := by positivity
  have hnsq_fd : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    intro x
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro r hr
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr) fun h hh ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hh
    have heq : ‖x + h‖ ^ 2 - ‖x‖ ^ 2 - ((2 : ℝ) • innerSL ℝ x) h = ‖h‖ ^ 2 := by
      rw [norm_add_sq_real, smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
    rw [heq, Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  have hφ_cd : ContDiff ℝ ∞ φ :=
    contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hφ_pos : ∀ x ∈ Ω, 0 < φ x := fun x hx ↦ by
    have hlt : ‖x‖ < 1 := by simpa only [Ω, Metric.mem_ball, dist_zero_right] using hx
    have h2 : 0 < 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    exact mul_pos hc_pos h2
  have hgrad_φ : ∀ x : EuclideanSpace ℝ (Fin 2), gradient φ x = (-2 * c) • x := fun x ↦ by
    have hfd : HasFDerivAt φ ((-2 * c) • innerSL ℝ x) x := by
      have h1 := ((hasFDerivAt_const (2 : ℝ) x).sub (hnsq_fd x)).const_mul c
      convert h1 using 1
      ext v
      simp only [smul_apply, sub_apply, zero_apply, innerSL_apply_apply, smul_eq_mul]
      ring
    rw [gradient, hfd.fderiv]
    apply ext_inner_right ℝ; intro v
    rw [InnerProductSpace.toDual_symm_apply]
    simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  have hΔ_φ : ∀ x : EuclideanSpace ℝ (Fin 2), pLaplaceBeltrami (𝓡 2) 2 φ x = -4 * c := fun x ↦ by
    have hfield : pGradientField (𝓡 2) 2 φ =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ ((-2 * c) • y : TangentSpace (𝓡 2) y) := by
      ext y; rw [pGradientField_euclidean_eq, hgrad_φ, sub_self, Real.rpow_zero, one_smul]
    have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (-2 * c) • y)
        ((-2 * c) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x :=
      (hasFDerivAt_id x).const_smul (-2 * c)
    rw [pLaplaceBeltrami_apply, hfield,
      divergence_eq_trace_fderiv_model_space (F := EuclideanSpace ℝ (Fin 2)) hfd.differentiableAt,
      hfd.fderiv, ContinuousLinearMap.toLinearMap_smul, LinearMap.map_smul,
      ContinuousLinearMap.coe_id, LinearMap.trace_id, finrank_euclideanSpace_fin]
    norm_num; ring
  refine ⟨φ, V, hφ_cd, hφ_pos, hV_pos, fun x hx ↦ ?_, fun hclaim ↦ ?_⟩
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
    have hlogneg : Real.log ‖x‖ < 0 := Real.log_neg hxpos
      (by simpa only [Ω, Metric.mem_ball, dist_zero_right] using hx.1)
    rw [hΔ_φ, hgrad_φ, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hmid : (2 - 1 + (0 : ℝ) + 0) / (‖x‖ ^ 2 * Real.log ‖x‖) * (-2 * c * ‖x‖ ^ 2) =
        -(2 * c / Real.log ‖x‖) := by
      have hxne : ‖x‖ ≠ 0 := hxpos.ne'
      have hsq : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hxne
      have hln : Real.log ‖x‖ ≠ 0 := hlogneg.ne
      field_simp [hxne, hsq, hln]; ring
    have hVC : V / C = 4 * c := by simp only [V]; field_simp [hC.ne']
    have hneg : 2 * c / Real.log ‖x‖ < 0 := div_neg_of_pos_of_neg (by positivity) hlogneg
    rw [hmid, hVC]; linarith
  · have hineq := hclaim u hu_cc1
    have hle_rem : ∫⁻ x in Ω, ENNReal.ofReal (V * |u x| ^ (2 : ℝ)) ∂volume ≤
        ∫⁻ x in Ω, ENNReal.ofReal (‖gradient u x‖ ^ (2 : ℝ)) ∂volume := by
      have h1 := le_trans le_add_self hineq
      simpa only [Real.rpow_zero, mul_one] using h1
    have hL_eq : ∫⁻ x in Ω, ENNReal.ofReal (V * |u x| ^ (2 : ℝ)) ∂volume =
        ENNReal.ofReal (V * Iu) := by
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hu_int.const_mul V)
        ((ae_restrict_iff' hΩ.measurableSet).2 (Eventually.of_forall fun _ _ ↦ by positivity)),
        integral_const_mul]
    have hR_eq : ∫⁻ x in Ω, ENNReal.ofReal (‖gradient u x‖ ^ (2 : ℝ)) ∂volume =
        ENNReal.ofReal Gu := by
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int
        ((ae_restrict_iff' hΩ.measurableSet).2 (Eventually.of_forall fun _ _ ↦ by positivity))]
    rw [hL_eq, hR_eq, ENNReal.ofReal_le_ofReal_iff hGu_nn] at hle_rem
    have hVI : V * Iu = Gu + 1 := by
      simp only [V, c]; field_simp [hC.ne', hIu_pos.ne']
    linarith

/-- **Erratum 4b** (`main.tex:272-285`, Corollary 6 `\label{cor3}` missing `α < N - 1` on
`B_1(0)`): on `B_1(0) ⊂ ℝ^2` with `N = p = 2`, `α = 2`, `β = -3/2`, `V = 0`, `φ = 1`, all printed
hypotheses of Corollary 6 hold (`N - 1 + β = -1/2 ≠ 0`, `(α + β) / (N - 1 + β) = -1 ≤ 0`,
and `φ = 1` solves both printed and repaired PDE with `V = 0`), yet the Hardy inequality fails
for a `C_c^1(B_1(0))` radial cutoff equal to `1` on `B_{1/2}(0)` (finite gradient integral,
infinite Hardy integral). -/
theorem erratum4b_corollary5_alpha_ge_disproof :
    let N : ℕ := 2
    let α : ℝ := 2
    let β : ℝ := -3 / 2
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    ((N : ℝ) - 1 + β ≠ 0) ∧
    ((α + β) / ((N : ℝ) - 1 + β) ≤ 0) ∧
    ¬ (∀ u : EuclideanSpace ℝ (Fin 2) → ℝ, IsCc1On (𝓡 2) Ω u →
        ENNReal.ofReal ((|(N : ℝ) - 1 + β| / (N : ℝ)) ^ (N : ℝ)) *
            ∫⁻ x in Ω, ENNReal.ofReal (|u x| ^ (N : ℝ) /
              (‖x‖ ^ (N : ℝ) * |Real.log ‖x‖| ^ ((N : ℝ) - α))) ∂volume ≤
        ∫⁻ x in Ω, ENNReal.ofReal (‖gradient u x‖ ^ (N : ℝ) *
          |Real.log ‖x‖| ^ α) ∂volume) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro hclaim
  set Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ hermiteStep ((3 / 4 - ‖x‖) / (1 / 4))
  have hu_one : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2), u x = 1 := fun x hx ↦ by
    have hlt : ‖x‖ < 1 / 2 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    exact hermiteStep_of_one_le (by linarith)
  have hu_zero : ∀ x : EuclideanSpace ℝ (Fin 2), 3 / 4 ≤ ‖x‖ → u x = 0 := fun x hge ↦
    hermiteStep_of_nonpos (by linarith)
  have hu_cc1 : IsCc1On (𝓡 2) Ω u := by
    rw [isCc1On_euclidean_iff]
    have hu_cd : ContDiff ℝ 1 u := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx0 : x = 0
      · subst hx0
        have hev : u =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 2))] fun _ ↦ (1 : ℝ) :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num :
            (0 : ℝ) < 1 / 2))) hu_one
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · have hnorm := by simpa only [Real.rpow_one] using contDiffAt_norm_rpow_ne_zero (1 : ℝ) hx0
        exact contDiff_hermiteStep.contDiffAt.comp x
          ((contDiffAt_const.sub hnorm).div_const (1 / 4))
    have hts : tsupport u ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4) := by
      refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt
      exact hx (hu_zero x hgt.le)
    refine ⟨hu_cd, (isCompact_closedBall 0 (3 / 4)).of_isClosed_subset (isClosed_tsupport u) hts,
      fun x hx ↦ ?_⟩
    have hle : ‖x‖ ≤ 3 / 4 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hts hx
    simpa only [Ω, Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt hle (by norm_num)
  have hineq := hclaim u hu_cc1
  have hRHS_lt_top : ∫⁻ x in Ω, ENNReal.ofReal (‖gradient u x‖ ^ (2 : ℝ) *
      |Real.log ‖x‖| ^ (2 : ℝ)) ∂volume < ⊤ := by
    let F : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ ‖gradient u x‖ ^ (2 : ℝ) * |Real.log ‖x‖| ^ (2 : ℝ)
    have hF_zero_in : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2), F x = 0 := by
      intro x hx
      have hev : u =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) hu_one
      have h0g : gradient u x = 0 := by rw [gradient, hev.fderiv_eq, fderiv_const_apply]; simp
      simp [F, h0g]
    have hF_zero_out : ∀ x ∉ tsupport u, F x = 0 := fun x hx ↦ by
      have hev : u =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
        ((isClosed_tsupport u).isOpen_compl.mem_nhds hx) fun y hy ↦
        image_eq_zero_of_notMem_tsupport hy
      have h0g : gradient u x = 0 := by rw [gradient, hev.fderiv_eq, fderiv_const_apply]; simp
      simp [F, h0g]
    have hu_cd := ((isCc1On_euclidean_iff Ω u).1 hu_cc1).1
    have hF_cont : Continuous F := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)
      · have hev : F =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) hF_zero_in
        exact continuousAt_const.congr hev.symm
      · have hx0 : x ≠ 0 := fun h0 ↦ by
          subst h0; exact hx (Metric.mem_ball_self (by norm_num))
        exact ((hu_cd.continuous_gradient one_ne_zero).continuousAt.norm.rpow_const
          (Or.inr (by norm_num))).mul
          ((continuous_norm.continuousAt.log (norm_pos_iff.mpr hx0).ne').abs.rpow_const
            (Or.inr (by norm_num)))
    have hF_int : IntegrableOn F Ω volume := by
      have h := integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 2) (F := F) hu_cc1
        (fun x _ ↦ hF_cont.continuousAt) hF_zero_out
      rwa [riemannianVolume_euclideanSpace] at h
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hF_int
      ((ae_restrict_iff' Metric.isOpen_ball.measurableSet).2
        (Eventually.of_forall fun _ _ ↦ by positivity))]
    exact ENNReal.ofReal_lt_top
  set c0 : ℝ := (1 / 16 : ℝ) * (1 - Real.exp (-2)) *
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal
  have hc0_pos : 0 < c0 := by
    have h1m : 0 < 1 - Real.exp (-2) := by
      have : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); linarith
    have hv : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
    positivity
  have hbound : ∀ M : ℕ, ENNReal.ofReal ((M : ℝ) * c0) ≤
      ENNReal.ofReal ((|(2 : ℝ) - 1 + -3 / 2| / (2 : ℝ)) ^ (2 : ℝ)) *
        ∫⁻ x in Ω, ENNReal.ofReal (|u x| ^ (2 : ℝ) /
          (‖x‖ ^ (2 : ℝ) * |Real.log ‖x‖| ^ ((2 : ℝ) - 2))) ∂volume := by
    intro M
    let B : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun k ↦
      Metric.ball 0 (Real.exp (-(k : ℝ) - 1)) \ Metric.closedBall 0 (Real.exp (-(k : ℝ) - 2))
    have hdisj : PairwiseDisjoint (Finset.range M : Set ℕ) B := by
      intro i _ j _ hij
      rw [Function.onFun, Set.disjoint_left]
      intro x hxi hxj
      have h1i : ‖x‖ < Real.exp (-(i : ℝ) - 1) := by
        simpa only [B, Metric.mem_ball, dist_zero_right] using hxi.1
      have h2i : Real.exp (-(i : ℝ) - 2) < ‖x‖ := by
        simpa only [B, Metric.mem_closedBall, dist_zero_right, not_le] using hxi.2
      have h1j : ‖x‖ < Real.exp (-(j : ℝ) - 1) := by
        simpa only [B, Metric.mem_ball, dist_zero_right] using hxj.1
      have h2j : Real.exp (-(j : ℝ) - 2) < ‖x‖ := by
        simpa only [B, Metric.mem_closedBall, dist_zero_right, not_le] using hxj.2
      have h1 : -(i : ℝ) - 2 < -(j : ℝ) - 1 := Real.exp_lt_exp.mp (h2i.trans h1j)
      have h2 : -(j : ℝ) - 2 < -(i : ℝ) - 1 := Real.exp_lt_exp.mp (h2j.trans h1i)
      have hi1 : (j : ℤ) < (i : ℤ) + 1 := by exact_mod_cast (show (j : ℝ) < (i : ℝ) + 1 by linarith)
      have hj1 : (i : ℤ) < (j : ℤ) + 1 := by exact_mod_cast (show (i : ℝ) < (j : ℝ) + 1 by linarith)
      exact hij (by omega)
    have hB_meas : ∀ k ∈ Finset.range M, MeasurableSet (B k) := fun k _ ↦
      Metric.isOpen_ball.measurableSet.diff Metric.isClosed_closedBall.measurableSet
    have hem1_lt : Real.exp (-1) < 1 / 2 := by
      have h2 : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
      rw [Real.exp_neg, ← one_div]
      exact (one_div_lt_one_div (Real.exp_pos 1) two_pos).mpr h2
    have hB_sub_half : ∀ k : ℕ, B k ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
      intro k x hx
      have hlt : ‖x‖ < Real.exp (-(k : ℝ) - 1) := by
        simpa only [B, Metric.mem_ball, dist_zero_right] using hx.1
      have hle : Real.exp (-(k : ℝ) - 1) ≤ Real.exp (-1) :=
        Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
      simpa only [Metric.mem_ball, dist_zero_right] using lt_of_lt_of_le hlt hle |>.trans hem1_lt
    have hB_sub : (⋃ k ∈ Finset.range M, B k) ⊆ Ω := by
      intro x hx
      rcases mem_iUnion₂.mp hx with ⟨k, _, hxk⟩
      have hlt : ‖x‖ < 1 / 2 := by
        simpa only [Metric.mem_ball, dist_zero_right] using hB_sub_half k hxk
      simpa only [Ω, Metric.mem_ball, dist_zero_right] using hlt.trans (by norm_num)
    have hcoeff : (|(2 : ℝ) - 1 + -3 / 2| / (2 : ℝ)) ^ (2 : ℝ) = 1 / 16 := by norm_num
    rw [hcoeff]
    have hmono := lintegral_mono_set (f := fun x : EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal (|u x| ^ (2 : ℝ) /
          (‖x‖ ^ (2 : ℝ) * |Real.log ‖x‖| ^ ((2 : ℝ) - 2)))) (μ := volume) hB_sub
    rw [lintegral_biUnion_finset hdisj hB_meas] at hmono
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hmono zero_le)
    rw [Finset.mul_sum]
    calc ENNReal.ofReal ((M : ℝ) * c0)
        = ∑ _k ∈ Finset.range M, ENNReal.ofReal c0 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast M,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
      _ ≤ ∑ k ∈ Finset.range M, ENNReal.ofReal (1 / 16 : ℝ) *
            ∫⁻ x in B k, ENNReal.ofReal (|u x| ^ (2 : ℝ) /
              (‖x‖ ^ (2 : ℝ) * |Real.log ‖x‖| ^ ((2 : ℝ) - 2))) ∂volume := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hvol_Bk : volume (B k) =
              ENNReal.ofReal ((1 - Real.exp (-2)) * Real.exp (-2 * (k : ℝ) - 2)) *
                volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
            rw [volume_openAnnulus_fin2 (Real.exp_pos _).le (Real.exp_lt_exp.mpr (by linarith))]
            congr 2
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Nat.cast_ofNat]
            have h1 : Real.exp (2 * (-(k : ℝ) - 2)) =
                Real.exp (-2) * Real.exp (-2 * (k : ℝ) - 2) := by
              rw [← Real.exp_add]; congr 1; ring
            have h2 : Real.exp (2 * (-(k : ℝ) - 1)) = Real.exp (-2 * (k : ℝ) - 2) := by
              congr 1; ring
            rw [h1, h2]; ring
          have hc0_eq : ENNReal.ofReal c0 = ENNReal.ofReal (1 / 16 : ℝ) *
              (ENNReal.ofReal (Real.exp (2 * (k : ℝ) + 2)) * volume (B k)) := by
            rw [hvol_Bk, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
              ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            have h1m : 0 < 1 - Real.exp (-2) := by
              have : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); linarith
            rw [show c0 = (1 / 16 : ℝ) * (1 - Real.exp (-2)) *
                  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal from rfl,
              ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_ball_lt_top.ne]
            congr 2
            have hexp : Real.exp (2 * (k : ℝ) + 2) * Real.exp (-2 * (k : ℝ) - 2) = 1 := by
              rw [← Real.exp_add, show 2 * (k : ℝ) + 2 + (-2 * (k : ℝ) - 2) = 0 by ring,
                Real.exp_zero]
            calc (1 / 16 : ℝ) * (1 - Real.exp (-2))
                = (1 / 16 : ℝ) * (1 - Real.exp (-2)) * 1 := (mul_one _).symm
              _ = (1 / 16 : ℝ) * Real.exp (2 * (k : ℝ) + 2) *
                    ((1 - Real.exp (-2)) * Real.exp (-2 * (k : ℝ) - 2)) := by rw [← hexp]; ring
          rw [hc0_eq, ← setLIntegral_const (B k) (ENNReal.ofReal (Real.exp (2 * (k : ℝ) + 2)))]
          refine mul_le_mul_of_nonneg_left (setLIntegral_mono' (hB_meas k hk) fun x hx ↦
            ENNReal.ofReal_le_ofReal ?_) zero_le
          have hlt : ‖x‖ < Real.exp (-(k : ℝ) - 1) := by
            simpa only [B, Metric.mem_ball, dist_zero_right] using hx.1
          have hgt : Real.exp (-(k : ℝ) - 2) < ‖x‖ := by
            simpa only [B, Metric.mem_closedBall, dist_zero_right, not_le] using hx.2
          have hxpos : 0 < ‖x‖ := (Real.exp_pos _).trans hgt
          rw [hu_one x (hB_sub_half k hx), abs_one, Real.one_rpow, sub_self, Real.rpow_zero,
            mul_one, Real.rpow_two]
          have hsq : ‖x‖ ^ 2 ≤ Real.exp (-2 * (k : ℝ) - 2) := by
            calc ‖x‖ ^ 2 ≤ (Real.exp (-(k : ℝ) - 1)) ^ 2 :=
                  sq_le_sq' (by linarith [norm_nonneg x]) hlt.le
              _ = Real.exp (-2 * (k : ℝ) - 2) := by
                  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          rw [show (2 * (k : ℝ) + 2) = -(-2 * (k : ℝ) - 2) by ring, Real.exp_neg, ← one_div]
          exact one_div_le_one_div_of_le (sq_pos_of_pos hxpos) hsq
  set R : ℝ := (∫⁻ x in Ω, ENNReal.ofReal (‖gradient u x‖ ^ (2 : ℝ) *
    |Real.log ‖x‖| ^ (2 : ℝ)) ∂volume).toReal
  obtain ⟨M, hM⟩ := exists_nat_gt (R / c0)
  have hM_pos : 0 < (M : ℝ) * c0 :=
    lt_of_le_of_lt ENNReal.toReal_nonneg ((div_lt_iff₀ hc0_pos).mp hM)
  have hlt : ENNReal.ofReal R < ENNReal.ofReal ((M : ℝ) * c0) :=
    (ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr ((div_lt_iff₀ hc0_pos).mp hM)
  have hle : ENNReal.ofReal ((M : ℝ) * c0) ≤ ENNReal.ofReal R := by
    rw [ENNReal.ofReal_toReal hRHS_lt_top.ne]
    exact (hbound M).trans (by simpa only [Nat.cast_ofNat] using hineq)
  exact not_lt_of_ge hle hlt

/-- **Erratum 5** (`main.tex:304`, Corollary 7 `\label{cor4}` printed remainder exponent
`x_N^{α + 1}`): on `ℍ^1` with `p = 2`, `α = -2`, `β = 0`, `φ(x) = x_0`, all standing hypotheses
of Corollary 7 hold, yet for EVERY positive constant `C > 0` (in particular `C = hardyConstantC 2`),
the printed inequality with `x_0^{α + 1}` in the remainder term fails on `C_c^1(ℍ^1)`. -/
theorem erratum5_corollary6_printed_exponent_disproof (C : ℝ) (hC : 0 < C) :
    let Ω := halfSpace 1 (le_refl 1)
    let p : ℝ := 2
    let α : ℝ := -2
    let β : ℝ := 0
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ := lastCoord 1 (le_refl 1)
    (1 < p) ∧
    ((α + β) * (p - 1 + β) ≤ 0) ∧
    (∀ x ∈ Ω, 0 < φ x) ∧
    IsWeaklyPHarmonic Ω p φ ∧
    (∀ x ∈ Ω, (p - 1 + α + β) * inner ℝ (gradient φ x) (lastBasisVec 1 (le_refl 1)) ≤ 0) ∧
    ¬ (∀ u : EuclideanSpace ℝ (Fin 1) → ℝ, IsCc1On (𝓡 1) Ω u →
        (|p - 1 + β| / p) ^ p * ∫ x in Ω, |u x| ^ p / (x 0) ^ (p - α) ∂volume +
          (-C * (p - 1 + α + β)) *
            ∫ x in Ω, (inner ℝ (gradient φ x) (lastBasisVec 1 (le_refl 1)) *
              ‖gradient φ x‖ ^ (p - 2) / φ x ^ (p - 1)) * (x 0) ^ (α + 1) * |u x| ^ p ∂volume ≤
        ∫ x in Ω, ‖gradient u x‖ ^ p * (x 0) ^ α ∂volume) := by
  dsimp only
  set Ω := halfSpace 1 (le_refl 1)
  set φ := lastCoord 1 (le_refl 1)
  have hΩ : IsOpen Ω := isOpen_halfSpace 1 (le_refl 1)
  have hφ_eq : ∀ x : EuclideanSpace ℝ (Fin 1), φ x = x 0 := fun x ↦ by
    simpa only [φ, lastCoord_apply] using
      congrArg x.ofLp (Fin.ext rfl : (⟨1 - 1, by omega⟩ : Fin 1) = 0)
  have hmem : ∀ x, x ∈ Ω ↔ 0 < x 0 := fun x ↦ by
    rw [mem_halfSpace_iff 1 (le_refl 1) x, show lastCoord 1 (le_refl 1) x = x 0 from hφ_eq x]
  have hn1 : ‖lastBasisVec 1 (le_refl 1)‖ = 1 := by
    rw [lastBasisVec_def]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  have hharm : IsWeaklyPHarmonic Ω 2 φ := by
    refine isWeaklyPHarmonic_of_pLaplaceBeltrami_eq_zero hΩ ?_ (fun x _ ↦
      pLaplaceBeltrami_lastCoord_eq_zero 1 (le_refl 1) 2 x)
    have hconst : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        ‖gradient φ x‖ ^ ((2 : ℝ) - 2) • gradient φ x) = fun _ ↦ lastBasisVec 1 (le_refl 1) := by
      ext x; rw [gradient_lastCoord_eq, sub_self, Real.rpow_zero, one_smul]
    rw [hconst]; exact contDiffOn_const
  refine ⟨by norm_num, by norm_num, fun x hx ↦ (mem_halfSpace_iff 1 (le_refl 1) x).mp hx,
    hharm, fun x _ ↦ ?_, fun hclaim ↦ ?_⟩
  · rw [gradient_lastCoord_eq, real_inner_self_eq_norm_sq, hn1]; norm_num
  · set R : ℝ := max 1 (100 / C)
    have hR1 : 1 ≤ R := le_max_left _ _
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    have hCR : 100 ≤ C * R := by
      have h : 100 / C ≤ R := le_max_right _ _
      exact (div_le_iff₀ hC).mp h |>.trans_eq (mul_comm R C)
    let b : ℝ → ℝ := hermiteBump R (2 * R) (3 * R) (4 * R)
    let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ b (x 0)
    have hu_cc1 : IsCc1On (𝓡 1) Ω u :=
      isCc1On_coord0_hermiteBump (by linarith) (by linarith) fun x hx ↦
        (hmem x).mpr (by linarith [hx.1])
    have hineq := hclaim u hu_cc1
    have hΩ_pre : Ω = equivFin1 ⁻¹' Ioi 0 := by ext x; simp [hmem]
    have h1_nn : 0 ≤ (|(2 : ℝ) - 1 + 0| / 2) ^ (2 : ℝ) *
        ∫ x in Ω, |u x| ^ (2 : ℝ) / (x 0) ^ ((2 : ℝ) - -2) ∂volume :=
      mul_nonneg (by positivity) (setIntegral_nonneg hΩ.measurableSet fun x hx ↦ by
        have hxpos : 0 < x 0 := (hmem x).mp hx; positivity)
    have hrem_eq : (-C * ((2 : ℝ) - 1 + -2 + 0)) *
          ∫ x in Ω, (inner ℝ (gradient φ x) (lastBasisVec 1 (le_refl 1)) *
            ‖gradient φ x‖ ^ ((2 : ℝ) - 2) / φ x ^ ((2 : ℝ) - 1)) *
            (x 0) ^ ((-2 : ℝ) + 1) * |u x| ^ (2 : ℝ) ∂volume =
        C * ∫ t in Ioi (0 : ℝ), (b t) ^ 2 / t ^ 2 ∂volume := by
      have hcoeff : -C * ((2 : ℝ) - 1 + -2 + 0) = C := by ring
      rw [hcoeff]; congr 1
      have h1 : ∫ x in Ω, (inner ℝ (gradient φ x) (lastBasisVec 1 (le_refl 1)) *
            ‖gradient φ x‖ ^ ((2 : ℝ) - 2) / φ x ^ ((2 : ℝ) - 1)) *
            (x 0) ^ ((-2 : ℝ) + 1) * |u x| ^ (2 : ℝ) ∂volume =
          ∫ x in equivFin1 ⁻¹' Ioi (0 : ℝ), (b (x 0)) ^ 2 / (x 0) ^ 2 ∂volume := by
        rw [← hΩ_pre]
        refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
        have hxpos : 0 < x 0 := (hmem x).mp hx
        rw [gradient_lastCoord_eq, real_inner_self_eq_norm_sq, hn1, one_pow, sub_self,
          Real.rpow_zero, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
          show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_two, sq_abs, hφ_eq x]
        simp only [u]
        field_simp [hxpos.ne']
      rw [h1, setIntegral_euclidean1 (Ioi (0 : ℝ)) (fun t ↦ (b t) ^ 2 / t ^ 2)]
    have hRHS_eq : ∫ x in Ω, ‖gradient u x‖ ^ (2 : ℝ) * (x 0) ^ (-2 : ℝ) ∂volume =
        ∫ t in Ioi (0 : ℝ), (deriv b t) ^ 2 / t ^ 2 ∂volume := by
      have h1 : ∫ x in Ω, ‖gradient u x‖ ^ (2 : ℝ) * (x 0) ^ (-2 : ℝ) ∂volume =
          ∫ x in equivFin1 ⁻¹' Ioi (0 : ℝ), (deriv b (x 0)) ^ 2 / (x 0) ^ 2 ∂volume := by
        rw [← hΩ_pre]
        refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
        have hxpos : 0 < x 0 := (hmem x).mp hx
        rw [norm_gradient_comp_coord0
            ((contDiff_hermiteBump R (2 * R) (3 * R) (4 * R)).differentiable one_ne_zero (x 0)),
          Real.rpow_two, Real.rpow_neg hxpos.le, Real.rpow_two, sq_abs, div_eq_mul_inv]
      rw [h1, setIntegral_euclidean1 (Ioi (0 : ℝ)) (fun t ↦ (deriv b t) ^ 2 / t ^ 2)]
    have hb_int : IntegrableOn (fun t : ℝ ↦ (b t) ^ 2 / t ^ 2) (Ioi 0) volume := by
      have hcc := integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 1)
        (F := fun x : EuclideanSpace ℝ (Fin 1) ↦ (u x) ^ 2 / (x 0) ^ 2) hu_cc1
        (fun x hx ↦ (hu_cc1.continuous.continuousAt.pow 2).div
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.continuousAt.pow 2)
          (sq_pos_of_pos ((hmem x).mp hx)).ne')
        (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
      rw [riemannianVolume_euclideanSpace, hΩ_pre] at hcc
      have hcomp : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (u x) ^ 2 / (x 0) ^ 2) =
          (fun t : ℝ ↦ (b t) ^ 2 / t ^ 2) ∘ equivFin1 := by ext x; simp [u]
      rw [hcomp] at hcc
      exact (measurePreserving_equivFin1.integrableOn_comp_preimage
        (f := fun t : ℝ ↦ (b t) ^ 2 / t ^ 2) equivFin1.measurableEmbedding).mp hcc
    have hdb_int : IntegrableOn (fun t : ℝ ↦ (deriv b t) ^ 2 / t ^ 2) (Ioi 0) volume := by
      have hu_cd := ((isCc1On_euclidean_iff Ω u).1 hu_cc1).1
      have hcc := integrableOn_of_isCc1On_of_continuousAt (I := 𝓡 1)
        (F := fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖gradient u x‖ ^ 2 / (x 0) ^ 2) hu_cc1
        (fun x hx ↦ ((hu_cd.continuous_gradient one_ne_zero).continuousAt.norm.pow 2).div
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.continuousAt.pow 2)
          (sq_pos_of_pos ((hmem x).mp hx)).ne')
        (fun x hx ↦ by simp [gradient_eq_zero_of_notMem_tsupport hx])
      rw [riemannianVolume_euclideanSpace] at hcc
      have hcongr : IntegrableOn ((fun t : ℝ ↦ (deriv b t) ^ 2 / t ^ 2) ∘ equivFin1)
          (equivFin1 ⁻¹' Ioi 0) volume := by
        rw [← hΩ_pre]
        refine hcc.congr_fun (fun x _ ↦ ?_) hΩ.measurableSet
        simp only [Function.comp_apply, equivFin1_apply]
        rw [norm_gradient_comp_coord0
          ((contDiff_hermiteBump R (2 * R) (3 * R) (4 * R)).differentiable one_ne_zero (x 0)),
          sq_abs]
      exact (measurePreserving_equivFin1.integrableOn_comp_preimage
        (f := fun t : ℝ ↦ (deriv b t) ^ 2 / t ^ 2) equivFin1.measurableEmbedding).mp hcongr
    have hrem_lb : 1 / (9 * R) ≤ ∫ t in Ioi (0 : ℝ), (b t) ^ 2 / t ^ 2 ∂volume := by
      have hconst : ∫ _ in Icc (2 * R) (3 * R), (1 / (9 * R ^ 2) : ℝ) ∂volume = 1 / (9 * R) := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
        field_simp [hR_pos.ne']; ring
      rw [← hconst]
      refine le_trans (setIntegral_mono_on (integrableOn_const (by simp))
        (hb_int.mono_set fun t ht ↦ lt_of_lt_of_le (by linarith) ht.1)
        measurableSet_Icc fun t ht ↦ ?_)
        (setIntegral_mono_set hb_int
          ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun _ _ ↦ by positivity))
          (Eventually.of_forall fun t (ht : t ∈ Icc (2 * R) (3 * R)) ↦
            lt_of_lt_of_le (by linarith) ht.1))
      have hb1 : b t = 1 :=
        hermiteBump_eq_one (a := R) (b := 2 * R) (c := 3 * R) (d := 4 * R)
          (by linarith) (by linarith) ht.1 ht.2
      rw [hb1, one_pow]
      have hsq : t ^ 2 ≤ 9 * R ^ 2 := by nlinarith [ht.1, ht.2]
      exact one_div_le_one_div_of_le (sq_pos_of_pos (by linarith [ht.1])) hsq
    have hRHS_ub : ∫ t in Ioi (0 : ℝ), (deriv b t) ^ 2 / t ^ 2 ∂volume ≤ 27 / (4 * R ^ 3) := by
      have heq_Icc : ∫ t in Ioi (0 : ℝ), (deriv b t) ^ 2 / t ^ 2 ∂volume =
          ∫ t in Icc R (4 * R), (deriv b t) ^ 2 / t ^ 2 ∂volume := by
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Icc R (4 * R))
          (t := Ioi (0 : ℝ)) measurableSet_Ioi
          (fun t ht ↦ lt_of_lt_of_le hR_pos ht.1) fun t ht ↦ ?_
        have hnot : t < R ∨ 4 * R < t := by
          have h := ht.2
          rw [mem_Icc, not_and_or, not_le, not_le] at h; exact h
        rcases hnot with hlt | hgt
        · have hev : b =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
            Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦
              hermiteBump_eq_zero_of_le (by linarith) hs.le
          rw [hev.deriv_eq, deriv_const]; norm_num
        · have hev : b =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
            Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦
              hermiteBump_eq_zero_of_ge (by linarith) hs.le
          rw [hev.deriv_eq, deriv_const]; norm_num
      rw [heq_Icc]
      have hconst : ∫ _ in Icc R (4 * R), ((9 / (4 * R ^ 4)) : ℝ) ∂volume = 27 / (4 * R ^ 3) := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
        field_simp [hR_pos.ne']; ring
      rw [← hconst]
      refine setIntegral_mono_on
        (hdb_int.mono_set fun t ht ↦ lt_of_lt_of_le hR_pos ht.1)
        (integrableOn_const (by simp)) measurableSet_Icc fun t ht ↦ ?_
      have hdb : |deriv b t| ≤ (3 / 2) / R :=
        abs_deriv_hermiteBump_le hR_pos (by ring) (by ring) (by linarith) t
      have hdb2 : (deriv b t) ^ 2 ≤ 9 / (4 * R ^ 2) := by
        calc (deriv b t) ^ 2 = |deriv b t| ^ 2 := (sq_abs _).symm
          _ ≤ ((3 / 2) / R) ^ 2 := sq_le_sq' (by linarith [abs_nonneg (deriv b t)]) hdb
          _ = 9 / (4 * R ^ 2) := by ring
      have ht2 : R ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith [ht.1]) ht.1
      calc (deriv b t) ^ 2 / t ^ 2 ≤ (9 / (4 * R ^ 2)) / R ^ 2 :=
            div_le_div₀ (by positivity) hdb2 (sq_pos_of_pos hR_pos) ht2
        _ = 9 / (4 * R ^ 4) := by field_simp [hR_pos.ne']
    rw [hrem_eq, hRHS_eq] at hineq
    have hchain : C / (9 * R) ≤ 27 / (4 * R ^ 3) := by
      have h1 : C * (1 / (9 * R)) ≤ C * ∫ t in Ioi (0 : ℝ), (b t) ^ 2 / t ^ 2 ∂volume :=
        mul_le_mul_of_nonneg_left hrem_lb hC.le
      linarith [show C * (1 / (9 * R)) = C / (9 * R) by ring]
    have hmul : C * R ^ 2 ≤ 243 / 4 := by
      have h3 : 0 < 36 * R ^ 3 := by positivity
      have hle := mul_le_mul_of_nonneg_right hchain h3.le
      have hL : C / (9 * R) * (36 * R ^ 3) = 4 * (C * R ^ 2) := by
        field_simp [hR_pos.ne']; ring
      have hR' : 27 / (4 * R ^ 3) * (36 * R ^ 3) = 243 := by
        field_simp [hR_pos.ne']; ring
      linarith
    have hCR2 : 100 ≤ C * R ^ 2 := by nlinarith
    linarith

end Papers.arxiv_2308_10303
