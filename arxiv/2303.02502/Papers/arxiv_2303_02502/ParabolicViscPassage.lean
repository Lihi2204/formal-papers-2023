module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Félix del Teso, María Medina, Pablo Ochoa,
   "Higher-order asymptotic expansions and finite difference schemes for the fractional
   p-Laplacian", arXiv:2303.02502v1, https://arxiv.org/abs/2303.02502, DOI:
   https://doi.org/10.1007/s00208-023-02748-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2303_02502.ParabolicInterpolation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Discrete Viscosity Step Monotonicity, Moving-Point Consistency, and Strictifier Test Functions

Discrete Euler viscosity comparison step (Eq. (5.16)), `a = s` CFL specialization,
moving-point nonlocal discrete-to-continuous consistency for `p > 2`, and smooth cutoff
strictifier test functions (`spatialStrictifier`, `cutoffBump`, `viscTestStrictifier`) for
parabolic viscosity limit passage on `ℝ^d × [0, T]`.

## Main declarations
* `cflBound_eq_of_holder_eq_frac`, `exists_euler_interval_of_pos`.
* `eventually_small_radius_visc_threshold`, `discrete_euler_ineq_at_touch`.
* `tendsto_discreteNonlocalOp_negFracPLaplacianPV`.
* `spatialStrictifier`, `cutoffBump`, `viscTestStrictifier`,
  `isBoundedContDiffOn_viscTestStrictifier`, `continuousOn_viscTestStrictifier`,
  `bddAbove_viscTestStrictifier`, `viscTestStrictifier_eval_center`,
  `deriv_viscTestStrictifier_center`, `tendsto_posFracPLaplacianPV_viscTestStrictifier`.

## Source correspondence
* `2023-03-04-OrdersMVP.tex` (`arXiv:2303.02502v1`):
  CFL Remark 2.7 at `a = s` (lines 548–550) and viscosity comparison step Eq. (5.16)
  together with limit passage in the proof of Theorem 2.8 (lines 1625–1678).

## Formalization notes
* **Missing `r \to 0^+` hypothesis in Theorem 2.8**: Lines 563–568 state convergence to a
  viscosity solution for all sequences `h, \tau \to 0^+` under `(A_{CFL})`, without requiring
  `r \to 0^+`. Moving-point consistency (`tendsto_discreteNonlocalOp_negFracPLaplacianPV`) holds
  whenever `r_k \to 0^+` with `h_k \le (\sqrt{d} / 2) r_k`; see
  `Papers.arxiv_2303_02502.ParabolicFixedRadiusCounterexample` for the fixed-radius
  counterexample at `r = 1 / 4`.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Gradient NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2303_02502

open PDE TauCeti TauCeti.PDE

/-! ### Section 1: CFL Remark at `a = s` and Euler Time-Interval Lookup -/

section CFLRemarkAndInterval

/-- At `a = s` with `0 < s` and `2 < p`, `s < s * p / (p - 1)` holds automatically and
`cflBound s p d s T u₀ f r` simplifies to `cflConst s p d s T u₀ f * r ^ (2 * s)`. -/
theorem cflBound_eq_of_holder_eq_frac {s p : ℝ} (hs₀ : 0 < s) (hp : 2 < p) (d : ℕ) (T : ℝ)
    (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) :
    cflBound s p d s T u₀ f r = cflConst s p d s T u₀ f * r ^ (2 * s) := by
  rw [cflBound_def]
  have hlt : s < s * p / (p - 1) := by rw [lt_div_iff₀ (by linarith [hp])]; linarith
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, sub_self, zero_mul, add_zero]

/-- Every `t ∈ (0, timeGridPoint τ N]` with `0 < τ` belongs to a half-open Euler step interval
`(timeGridPoint τ j.1, timeGridPoint τ (j.1 + 1)]` for some `j : Fin N`. -/
theorem exists_euler_interval_of_pos {τ : ℝ} (hτ : 0 < τ) {N : ℕ} {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) (timeGridPoint τ N)) :
    ∃ j : Fin N, t ∈ Set.Ioc (timeGridPoint τ j.1) (timeGridPoint τ (j.1 + 1)) := by
  have hq_pos : 0 < t / τ := div_pos ht.1 hτ
  have hq_le : t / τ ≤ (N : ℝ) := (div_le_iff₀' hτ).mpr (by simpa [timeGridPoint_def] using ht.2)
  have hceil_pos : 1 ≤ ⌈t / τ⌉₊ := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hq_pos)
  have hceil_le : ⌈t / τ⌉₊ ≤ N := Nat.ceil_le.mpr hq_le
  refine ⟨⟨⌈t / τ⌉₊ - 1, by omega⟩, ?_, ?_⟩
  · have hlt : ((⌈t / τ⌉₊ - 1 : ℕ) : ℝ) < t / τ := Nat.lt_ceil.mp (by omega)
    rw [timeGridPoint_def, mul_comm]; exact (lt_div_iff₀ hτ).mp hlt
  · rw [Nat.sub_add_cancel hceil_pos, timeGridPoint_def, mul_comm]
    exact (div_le_iff₀ hτ).mp (Nat.le_ceil (t / τ))

end CFLRemarkAndInterval

/-! ### Section 2: Discrete Viscosity Step Monotonicity (Eq. (5.16)) -/

section DiscreteViscStep

variable {d : ℕ}

/-- Explicit small-radius threshold: for any `C_t ≥ 0` there exists `r_min > 0` such that every
CFL-admissible `(h, r, τ)` with `r ≤ min (exp (-1)) r_min` satisfies
`(3 * timeStepDerivConst s p d a u₀ + 1) * r ^ a ≤ 2` and `τ * (3 * supNorm f + C_t) ≤ r ^ a`. -/
theorem eventually_small_radius_visc_threshold (s : ℝ) {p : ℝ} (hp : 2 < p) (d : ℕ) {a T : ℝ}
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hT : 0 ≤ T) (u₀ f : EuclideanSpace ℝ (Fin d) → ℝ)
    {C_t : ℝ} (hCt : 0 ≤ C_t) :
    ∃ r_min > (0 : ℝ), ∀ {h r τ : ℝ}, r ≤ min (Real.exp (-1)) r_min →
      IsCFLAdmissible s p d a T u₀ f h r τ →
      (3 * timeStepDerivConst s p d a u₀ + 1) * r ^ a ≤ 2 ∧
        τ * (3 * supNorm f + C_t) ≤ r ^ a := by
  set K₁ : ℝ := 3 * timeStepDerivConst s p d a u₀ + 1
  have hK₁_pos : 0 < K₁ := by linarith [timeStepDerivConst_nonneg s p d a u₀]
  set M_f : ℝ := 3 * supNorm f + C_t + 1; have hMf_pos : 0 < M_f := by linarith [supNorm_nonneg f]
  set r₁ : ℝ := (2 / K₁) ^ (1 / a)
  have hr₁_pos : 0 < r₁ := Real.rpow_pos_of_pos (div_pos zero_lt_two hK₁_pos) _
  set r₂ : ℝ := if a < s * p / (p - 1) then
      (1 / M_f) ^ (1 / (s * p - a * (p - 1))) else Real.exp (-M_f)
  have hr₂_pos : 0 < r₂ := by
    dsimp [r₂]; split_ifs
    · exact Real.rpow_pos_of_pos (div_pos zero_lt_one hMf_pos) _
    · exact Real.exp_pos _
  refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, fun {h r τ} hr_le hcfl ↦ ?_⟩
  have hr0 : 0 < r := hcfl.r_mem.1; have hr_min : r ≤ min r₁ r₂ := hr_le.trans (min_le_right _ _)
  constructor
  · have hrpow : r ^ a ≤ 2 / K₁ :=
      (Real.rpow_le_rpow hr0.le (hr_min.trans (min_le_left _ _)) ha.1.le).trans_eq (by
        dsimp [r₁]; rw [← Real.rpow_mul (div_nonneg zero_le_two hK₁_pos.le),
          one_div_mul_cancel ha.1.ne', Real.rpow_one])
    exact (mul_le_mul_of_nonneg_left hrpow hK₁_pos.le).trans_eq (mul_div_cancel₀ 2 hK₁_pos.ne')
  · have hr_r₂ : r ≤ r₂ := hr_min.trans (min_le_right _ _)
    have hcfl_q : cflConst s p d a T u₀ f ≤ 1 :=
      (cflConst_le_quarter (s := s) hp d a hT u₀ f).trans (by norm_num)
    have hMf_ge : 0 ≤ 3 * supNorm f + C_t := by linarith [supNorm_nonneg f]
    refine ((mul_le_mul_of_nonneg_right hcfl.tau_le hMf_ge).trans
      (mul_le_mul_of_nonneg_left (by linarith : 3 * supNorm f + C_t ≤ M_f)
        (cflBound_pos hp d a hT u₀ f hcfl.r_mem).le)).trans ?_
    rw [cflBound_def]; split_ifs with hlt
    · have hγ : 0 < s * p - a * (p - 1) := by linarith [(lt_div_iff₀ (by linarith)).mp hlt]
      have hr₂_eq : r₂ = (1 / M_f) ^ (1 / (s * p - a * (p - 1))) :=
        ite_eq_left_iff.mpr fun h ↦ absurd hlt h
      have hrγ : r ^ (s * p - a * (p - 1)) ≤ 1 / M_f :=
        (Real.rpow_le_rpow hr0.le hr_r₂ hγ.le).trans_eq (by
          rw [hr₂_eq, ← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.ne', Real.rpow_one])
      rw [show 2 * s + (s - a) * (p - 2) = a + (s * p - a * (p - 1)) by ring, Real.rpow_add hr0]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul hcfl_q (mul_le_mul_of_nonneg_left hrγ (Real.rpow_nonneg hr0.le a))
          (by positivity) zero_le_one) hMf_pos.le).trans_eq (by field_simp [hMf_pos.ne'])
    · have hr₂_eq : r₂ = Real.exp (-M_f) := ite_eq_right_iff.mpr fun h ↦ absurd h hlt
      have hlog_le : Real.log r ≤ -M_f := by simpa [hr₂_eq] using Real.log_le_log hr0 hr_r₂
      have habs_ge : M_f ≤ |Real.log r| := (by linarith : M_f ≤ -Real.log r).trans (neg_le_abs _)
      have habs_pos : 0 < |Real.log r| := hMf_pos.trans_le habs_ge
      have hdiv_nn : 0 ≤ r ^ a / |Real.log r| :=
        div_nonneg (Real.rpow_nonneg hr0.le a) (abs_nonneg _)
      exact (mul_le_mul (mul_le_of_le_one_left hdiv_nn hcfl_q) habs_ge hMf_pos.le
        hdiv_nn).trans_eq (div_mul_cancel₀ _ habs_pos.ne')

private lemma pLaplaceVec_mono_real {p : ℝ} (hp : 2 ≤ p) {x y : ℝ} (hxy : x ≤ y) :
    pLaplaceVec p x ≤ pLaplaceVec p y := by
  obtain ⟨η, -, hsub⟩ := pLaplaceVec_sub_eq_mul_of_mem_uIcc hp y x
  have hnn : 0 ≤ (p - 1) * |η| ^ (p - 2) * (y - x) :=
    mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg η) _)) (sub_nonneg.mpr hxy)
  linarith

private lemma abs_mem_uIcc_shift_le {v ξ₁ ξ₂ : ℝ} (hξ : ξ₁ ≤ ξ₂) {η : ℝ}
    (hη : η ∈ Set.uIcc (v - ξ₁) (v - ξ₂)) : |η| ≤ |v - ξ₂| + (ξ₂ - ξ₁) := by
  rw [Set.uIcc_of_ge (by linarith : v - ξ₂ ≤ v - ξ₁), Set.mem_Icc] at hη
  exact abs_le.mpr ⟨by linarith [neg_abs_le (v - ξ₂)], by linarith [le_abs_self (v - ξ₂)]⟩

private lemma visc_deriv_sum_le_one (hd : 1 ≤ d) {s p h r τ a T : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 < p) (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hT : 0 ≤ T)
    {ω : (Fin d → ℤ) → ℝ} (hω : IsSchemeWeightFamily s p h r ω)
    {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ} (hcfl : IsCFLAdmissible s p d a T u₀ f h r τ)
    {g : {α : Fin d → ℤ // α ≠ 0} → ℝ} (hg_nn : ∀ α, 0 ≤ g α)
    (hg_bd : ∀ α, g α ≤ (dataConst a u₀ + T * dataConst a f) * ‖gridPoint h α.1‖ ^ a +
      (3 * timeStepDerivConst s p d a u₀ + 1) * r ^ a)
    (hg_out : ∀ α, 1 ≤ ‖gridPoint h α.1‖ →
      g α ≤ 2 * (dataConst a u₀ + T * dataConst a f + 1)) :
    Summable (fun α : {α : Fin d → ℤ // α ≠ 0} ↦ g α ^ (p - 2) * ω α.1) ∧
      τ * (p - 1) * (∑' α : {α : Fin d → ℤ // α ≠ 0}, g α ^ (p - 2) * ω α.1) ≤ 1 := by
  have hp0 : 0 < p := by linarith
  have hω_nn : ∀ α : {α : Fin d → ℤ // α ≠ 0}, 0 ≤ ω α.1 :=
    fun α ↦ hω.nonneg hs₁ hp0 hcfl.h_mem.1.le hcfl.r_mem.1 α.2
  have hω_sum := hω.summable hd hs₀ hs₁ hp0 hcfl.h_mem.1 hcfl.r_mem.1
  have hspec := weightSumConst_spec hd hs₀ hs₁ hp ha hcfl.h_mem hcfl.r_mem hcfl.h_le hω
  set L := dataConst a u₀ + T * dataConst a f; set K_r := 3 * timeStepDerivConst s p d a u₀ + 1
  set B := L + K_r; have hr0 : 0 < r := hcfl.r_mem.1
  have hL0 : 0 ≤ L := add_nonneg (dataConst_nonneg a u₀) (mul_nonneg hT (dataConst_nonneg a f))
  have hKr0 : 0 ≤ K_r := by dsimp [K_r]; linarith [timeStepDerivConst_nonneg s p d a u₀]
  have hB_pos : 0 < B := by dsimp [B, K_r]; linarith [timeStepDerivConst_nonneg s p d a u₀]
  have hg_unif : ∀ α, g α ^ (p - 2) ≤ (2 * B) ^ (p - 2) := fun α ↦ by
    refine Real.rpow_le_rpow (hg_nn α) ?_ (by linarith)
    rcases lt_or_ge ‖gridPoint h α.1‖ 1 with hlt | hge
    · have h1 : ‖gridPoint h α.1‖ ^ a ≤ 1 := Real.rpow_le_one (norm_nonneg _) hlt.le ha.1.le
      have h2 : r ^ a ≤ 1 := Real.rpow_le_one hr0.le
        (hcfl.r_mem.2.trans (Real.exp_le_one_iff.mpr (by norm_num))) ha.1.le
      nlinarith [hg_bd α, mul_le_of_le_one_right hL0 h1, mul_le_of_le_one_right hKr0 h2]
    · exact (hg_out α hge).trans
        (by dsimp [B, K_r]; linarith [timeStepDerivConst_nonneg s p d a u₀])
  have hsumm : Summable fun α : {α : Fin d → ℤ // α ≠ 0} ↦ g α ^ (p - 2) * ω α.1 :=
    Summable.of_nonneg_of_le (fun α ↦ mul_nonneg (Real.rpow_nonneg (hg_nn α) _) (hω_nn α))
      (fun α ↦ mul_le_mul_of_nonneg_right (hg_unif α) (hω_nn α))
      (hω_sum.mul_left ((2 * B) ^ (p - 2)))
  refine ⟨hsumm, ?_⟩; classical
  let S_in : Set {α : Fin d → ℤ // α ≠ 0} := {α | ‖gridPoint h α.1‖ < 1}
  let S_r : Set S_in := {z | ‖gridPoint h z.1.1‖ < r}
  have hsplit1 := hsumm.tsum_subtype_add_tsum_subtype_compl (s := S_in)
  have hsumm_in : Summable fun z : S_in ↦ g z.1 ^ (p - 2) * ω z.1.1 :=
    hsumm.subtype (fun α ↦ α ∈ S_in)
  have hsplit2 := hsumm_in.tsum_subtype_add_tsum_subtype_compl (s := S_r)
  have hR1 : (∑' w : S_r, g w.1.1 ^ (p - 2) * ω w.1.1.1) ≤
      B ^ (p - 2) * weightSumConst s p d a * r ^ (a * (p - 2) - s * p) := by
    have hpt : ∀ w : S_r, g w.1.1 ^ (p - 2) * ω w.1.1.1 ≤
        (B ^ (p - 2) * r ^ (a * (p - 2))) * ω w.1.1.1 := fun w ↦ by
      have hg_w : g w.1.1 ≤ B * r ^ a := (hg_bd w.1.1).trans
        ((add_le_add (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (w.2 : ‖gridPoint h w.1.1.1‖ < r).le ha.1.le) hL0)
          le_rfl).trans_eq (by dsimp [B]; ring))
      have hrp := Real.rpow_le_rpow (hg_nn w.1.1) hg_w (by linarith : 0 ≤ p - 2)
      rw [Real.mul_rpow hB_pos.le (Real.rpow_nonneg hr0.le a), ← Real.rpow_mul hr0.le] at hrp
      exact mul_le_mul_of_nonneg_right hrp (hω_nn w.1.1)
    have h_inj : Function.Injective (fun w : S_r ↦ w.1.1) :=
      fun _ _ heq ↦ Subtype.ext (Subtype.ext heq)
    have h_le_tot : (∑' w : S_r, ω w.1.1.1) ≤ ∑' α : {α : Fin d → ℤ // α ≠ 0}, ω α.1 :=
      (hω_sum.comp_injective h_inj).tsum_le_tsum_of_inj (fun w ↦ w.1.1) h_inj
        (fun α _ ↦ hω_nn α) (fun _ ↦ le_rfl) hω_sum
    calc (∑' w : S_r, g w.1.1 ^ (p - 2) * ω w.1.1.1)
        ≤ (B ^ (p - 2) * r ^ (a * (p - 2))) * ∑' w : S_r, ω w.1.1.1 := by
          rw [← tsum_mul_left]
          exact (hsumm_in.subtype _).tsum_le_tsum hpt ((hω_sum.comp_injective h_inj).mul_left _)
      _ ≤ (B ^ (p - 2) * r ^ (a * (p - 2))) * (weightSumConst s p d a / r ^ (s * p)) :=
          mul_le_mul_of_nonneg_left (h_le_tot.trans hspec.1) (by positivity)
      _ = B ^ (p - 2) * weightSumConst s p d a * r ^ (a * (p - 2) - s * p) := by
          rw [Real.rpow_sub hr0]; ring
  have hR2 : (∑' w : (S_rᶜ : Set S_in), g w.1.1 ^ (p - 2) * ω w.1.1.1) ≤
      B ^ (p - 2) * (weightSumConst s p d a * weightMomentScale s p (a * (p - 2)) r) := by
    let eIn : S_in ≃ {α : Fin d → ℤ // α ≠ 0 ∧ ‖gridPoint h α‖ < 1} :=
      { toFun := fun z ↦ ⟨z.1.1, z.1.2, z.2⟩, invFun := fun α ↦ ⟨⟨α.1, α.2.1⟩, α.2.2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hfin_set : ({α : Fin d → ℤ | α ≠ 0 ∧ ‖gridPoint h α‖ < 1}).Finite :=
      (finite_gridPoint_mem_ball hcfl.h_mem.1 1).subset fun _ hα ↦ mem_ball_zero_iff.mpr hα.2
    have hfin_in : Finite {α : Fin d → ℤ // α ≠ 0 ∧ ‖gridPoint h α‖ < 1} := hfin_set.to_subtype
    have hpt : ∀ w : (S_rᶜ : Set S_in), g w.1.1 ^ (p - 2) * ω w.1.1.1 ≤
        B ^ (p - 2) * (‖gridPoint h w.1.1.1‖ ^ (a * (p - 2)) * ω w.1.1.1) := fun w ↦ by
      have hg_w : g w.1.1 ≤ B * ‖gridPoint h w.1.1.1‖ ^ a := (hg_bd w.1.1).trans
        ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hr0.le (not_lt.mp w.2) ha.1.le) hKr0)).trans_eq
          (by dsimp [B]; ring))
      have hrp := Real.rpow_le_rpow (hg_nn w.1.1) hg_w (by linarith : 0 ≤ p - 2)
      rw [Real.mul_rpow hB_pos.le (Real.rpow_nonneg (norm_nonneg _) a),
        ← Real.rpow_mul (norm_nonneg _)] at hrp
      exact (mul_le_mul_of_nonneg_right hrp (hω_nn w.1.1)).trans_eq (mul_assoc _ _ _)
    have h_inj : Function.Injective (fun w : (S_rᶜ : Set S_in) ↦ eIn w.1) :=
      fun _ _ heq ↦ Subtype.ext (eIn.injective heq)
    have : Finite (S_rᶜ : Set S_in) := Finite.of_injective _ h_inj
    have h_le_mom : (∑' w : (S_rᶜ : Set S_in),
          ‖gridPoint h w.1.1.1‖ ^ (a * (p - 2)) * ω w.1.1.1) ≤
        ∑' α : {α : Fin d → ℤ // α ≠ 0 ∧ ‖gridPoint h α‖ < 1},
          ‖gridPoint h α.1‖ ^ (a * (p - 2)) * ω α.1 :=
      Summable.of_finite.tsum_le_tsum_of_inj (fun w ↦ eIn w.1) h_inj
        (fun α _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hω_nn ⟨α.1, α.2.1⟩))
        (fun _ ↦ le_rfl) Summable.of_finite
    calc (∑' w : (S_rᶜ : Set S_in), g w.1.1 ^ (p - 2) * ω w.1.1.1)
        ≤ B ^ (p - 2) * ∑' w : (S_rᶜ : Set S_in),
            ‖gridPoint h w.1.1.1‖ ^ (a * (p - 2)) * ω w.1.1.1 := by
          rw [← tsum_mul_left]
          exact Summable.of_finite.tsum_le_tsum hpt Summable.of_finite
      _ ≤ B ^ (p - 2) * (weightSumConst s p d a * weightMomentScale s p (a * (p - 2)) r) :=
          mul_le_mul_of_nonneg_left (h_le_mom.trans hspec.2.2.1) (by positivity)
  have hR3 : (∑' z : (S_inᶜ : Set {α : Fin d → ℤ // α ≠ 0}), g z.1 ^ (p - 2) * ω z.1.1) ≤
      (2 * B) ^ (p - 2) * weightSumConst s p d a := by
    let eOut : (S_inᶜ : Set {α : Fin d → ℤ // α ≠ 0}) ≃
        {α : Fin d → ℤ // α ≠ 0 ∧ 1 ≤ ‖gridPoint h α‖} :=
      { toFun := fun z ↦ ⟨z.1.1, z.1.2, not_lt.mp z.2⟩,
        invFun := fun α ↦ ⟨⟨α.1, α.2.1⟩, not_lt.mpr α.2.2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have h1 : (∑' z : (S_inᶜ : Set {α : Fin d → ℤ // α ≠ 0}), g z.1 ^ (p - 2) * ω z.1.1) ≤
        (2 * B) ^ (p - 2) * ∑' z : (S_inᶜ : Set {α : Fin d → ℤ // α ≠ 0}), ω z.1.1 := by
      rw [← tsum_mul_left]
      exact (hsumm.subtype _).tsum_le_tsum
        (fun z ↦ mul_le_mul_of_nonneg_right (hg_unif z.1) (hω_nn z.1))
        ((hω_sum.subtype _).mul_left _)
    have h2 : (∑' z : (S_inᶜ : Set {α : Fin d → ℤ // α ≠ 0}), ω z.1.1) =
        ∑' α : {α : Fin d → ℤ // α ≠ 0 ∧ 1 ≤ ‖gridPoint h α‖}, ω α.1 :=
      Equiv.tsum_eq eOut (fun α ↦ ω α.1)
    exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left hspec.2.1 (by positivity))
  have htot : (∑' α : {α : Fin d → ℤ // α ≠ 0}, g α ^ (p - 2) * ω α.1) ≤
      B ^ (p - 2) * weightSumConst s p d a * r ^ (a * (p - 2) - s * p) +
        B ^ (p - 2) * (weightSumConst s p d a * weightMomentScale s p (a * (p - 2)) r) +
        (2 * B) ^ (p - 2) * weightSumConst s p d a := by
    rw [← hsplit1, ← hsplit2]; exact add_le_add (add_le_add hR1 hR2) hR3
  have hcfl1 := cfl_mul_rpow_le hp ha hT hcfl
  have hcfl2 := relation_cfl_tau hp ha hT hcfl
  have hcfl3 : τ ≤ cflConst s p d a T u₀ f :=
    (le_mul_of_one_le_right hcfl.tau_pos.le
      (one_le_weightMomentScale hcfl.r_mem s p (a * (p - 2)))).trans hcfl2
  set K_cfl := cflConst s p d a T u₀ f
  have hprod_le : τ * (p - 1) * (∑' α : {α : Fin d → ℤ // α ≠ 0}, g α ^ (p - 2) * ω α.1) ≤
      (p - 1) * weightSumConst s p d a * B ^ (p - 2) * K_cfl * (2 + (2 : ℝ) ^ (p - 2)) := by
    have hmul := mul_le_mul_of_nonneg_left htot
      (mul_nonneg hcfl.tau_pos.le (by linarith : 0 ≤ p - 1))
    rw [Real.mul_rpow zero_le_two hB_pos.le] at hmul
    have h_fac : 0 ≤ (p - 1) * weightSumConst s p d a * B ^ (p - 2) :=
      mul_nonneg (mul_nonneg (by linarith) (weightSumConst_pos s p d a).le) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hcfl1 h_fac, mul_le_mul_of_nonneg_left hcfl2 h_fac,
      mul_le_mul_of_nonneg_left hcfl3
        (mul_nonneg h_fac (Real.rpow_nonneg zero_le_two (p - 2)))]
  have h_id : (p - 1) * weightSumConst s p d a * B ^ (p - 2) * K_cfl = 1 / (2 : ℝ) ^ p := by
    dsimp [K_cfl, B, L, K_r]; rw [cflConst_def]
    have hws_ne : weightSumConst s p d a ≠ 0 := (weightSumConst_pos s p d a).ne'
    have hB_pos' : 0 < dataConst a u₀ + T * dataConst a f +
        3 * timeStepDerivConst s p d a u₀ + 1 := by dsimp [B, L, K_r] at hB_pos; linarith
    have hBp_ne := (Real.rpow_pos_of_pos hB_pos' (p - 2)).ne'
    field_simp [(by linarith : p - 1 ≠ 0), hws_ne, hBp_ne,
      (Real.rpow_pos_of_pos zero_lt_two p).ne']
    congr 1; ring
  have h2_ratio : (1 / (2 : ℝ) ^ p) * (2 + (2 : ℝ) ^ (p - 2)) ≤ 1 := by
    have h2p_split : (2 : ℝ) ^ p = 4 * (2 : ℝ) ^ (p - 2) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add zero_lt_two]
      congr 1; ring
    rw [one_div_mul_eq_div, div_le_one (Real.rpow_pos_of_pos zero_lt_two p)]
    linarith [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by linarith : 0 ≤ p - 2)]
  exact hprod_le.trans ((congrArg (· * _) h_id).le.trans h2_ratio)

/-- Discrete Euler viscosity inequality: at a space-time touching point `(x_h, t_h)` with
`t_h ∈ (t_j, t_{j+1}]`, under the small-radius thresholds
`(3 * timeStepDerivConst s p d a u₀ + 1) * r ^ a ≤ 2` and `τ * (3 * supNorm f + C_t) ≤ r ^ a`,
the test function `Ψ` satisfies the discrete backward-step super-inequality at `(x_h, t_j)`. -/
theorem discrete_euler_ineq_at_touch (hd : 1 ≤ d) {s p h r τ a T : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 < p) (ha : a ∈ Set.Ioc (0 : ℝ) 1) (hT : 0 ≤ T)
    {N : ℕ} (hTN : timeGridPoint τ N = T) {ω : (Fin d → ℤ) → ℝ}
    (hω : IsSchemeWeightFamily s p h r ω) {u₀ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀ : IsBoundedHolderData a u₀) (hf : IsBoundedHolderData a f)
    (hcfl : IsCFLAdmissible s p d a T u₀ f h r τ)
    {x_h : EuclideanSpace ℝ (Fin d)} {t_h : ℝ} (j : Fin N)
    (ht_h : t_h ∈ Set.Ioc (timeGridPoint τ j.1) (timeGridPoint τ (j.1 + 1)))
    {Ψ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hΨ_bdd : BddAbove ((fun x ↦ |Ψ (x, timeGridPoint τ j.1)|) '' Set.univ))
    (hΨ_touch : ∀ x : EuclideanSpace ℝ (Fin d),
      Ψ (x, timeGridPoint τ j.1) - Ψ (x_h, t_h) ≤
        interpSchemeSol ω p h τ N u₀ f x (timeGridPoint τ j.1) -
          interpSchemeSol ω p h τ N u₀ f x_h t_h)
    {C_t : ℝ} (hΨ_time : |Ψ (x_h, t_h) - Ψ (x_h, timeGridPoint τ j.1)| ≤ C_t * τ)
    (hr_k2 : (3 * timeStepDerivConst s p d a u₀ + 1) * r ^ a ≤ 2)
    (hr_tau : τ * (3 * supNorm f + C_t) ≤ r ^ a) :
    Ψ (x_h, timeGridPoint τ j.1) +
        (t_h - timeGridPoint τ j.1) *
          (discreteNonlocalOp ω p h (fun x ↦ Ψ (x, timeGridPoint τ j.1)) x_h + f x_h) ≤
      Ψ (x_h, t_h) := by
  have hN : 1 ≤ N := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Fin.pos j).ne')
  set U := interpSchemeSol ω p h τ N u₀ f; set t_j := timeGridPoint τ j.1; set Δt := t_h - t_j
  have hΔt_pos : 0 < Δt := sub_pos.mpr ht_h.1
  have hΔt_le : Δt ≤ τ := by linarith [timeGridPoint_succ τ j.1, ht_h.2]
  set M_h := Ψ (x_h, t_h) - U x_h t_h
  let U_tilde : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ U x t_j + M_h
  have hΨ_le_tilde : ∀ x, Ψ (x, t_j) ≤ U_tilde x := fun x ↦ by
    dsimp [U_tilde, M_h]; linarith [hΨ_touch x]
  have hgrid : ∀ y, U y t_j = spaceSchemeSol ω p h τ N u₀ f j.castSucc y :=
    fun y ↦ interpSchemeSol_timeGridPoint ω p h hcfl.tau_pos hN u₀ f y j.castSucc
  have heuler : U x_h t_h = U x_h t_j + Δt * (discreteNonlocalOp ω p h (fun y ↦ U y t_j) x_h +
      f x_h) := interpSchemeSol_eq_euler ω p h hcfl.tau_pos u₀ f x_h j ⟨ht_h.1.le, ht_h.2⟩
  have hL_bd := spaceSchemeSol_dataConst_bounds hT hTN.le hcfl.tau_pos.le
    (spaceSchemeSol_bounded_and_holder hd hs₀ hs₁ hp ha hT hTN.le hω hu₀ hf hcfl j.castSucc)
  have hjump_U : |U x_h t_h - U x_h t_j| ≤
      timeStepDerivConst s p d a u₀ * τ * weightMomentScale s p (a * (p - 1)) r +
        supNorm f * τ := by
    have hlin := interpSchemeSol_eq_linear ω p h hcfl.tau_pos u₀ f x_h j ⟨ht_h.1.le, ht_h.2⟩
    have hdiff_eq : U x_h t_h - U x_h t_j = (Δt / τ) *
        (spaceSchemeSol ω p h τ N u₀ f j.succ x_h -
          spaceSchemeSol ω p h τ N u₀ f j.castSucc x_h) := by
      change interpSchemeSol ω p h τ N u₀ f x_h t_h - U x_h t_j = _
      rw [hlin, hgrid x_h, timeGridPoint_succ]; field_simp [hcfl.tau_pos.ne']; ring
    have hq_le1 : |Δt / τ| ≤ 1 := by
      rw [abs_of_pos (div_pos hΔt_pos hcfl.tau_pos), div_le_one hcfl.tau_pos]; exact hΔt_le
    have hsc := spaceSchemeSol_time_scale_le hd hs₀ hs₁ hp ha hT hTN.le hω hu₀ hf hcfl
      (Nat.lt_succ_of_lt j.isLt) 1 (Nat.succ_lt_succ j.isLt) x_h
    rw [show timeGridPoint τ 1 = τ by rw [timeGridPoint_def, Nat.cast_one, mul_one]] at hsc
    rw [hdiff_eq, abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hq_le1).trans hsc
  set ξ₁ := Ψ (x_h, t_j); set ξ₂ := U_tilde x_h; have hξ_le : ξ₁ ≤ ξ₂ := hΨ_le_tilde x_h
  have hξ_diff : ξ₂ - ξ₁ ≤ (3 * timeStepDerivConst s p d a u₀ + 1) * r ^ a := by
    have hsplit_ξ : ξ₂ - ξ₁ = (U x_h t_j - U x_h t_h) + (Ψ (x_h, t_h) - Ψ (x_h, t_j)) := by
      dsimp [ξ₁, ξ₂, U_tilde, M_h]; ring
    have hcfl_d := (cfl_mul_weightMomentScale_deriv_le hp hT hcfl).trans
      (mul_le_mul_of_nonneg_right (cflConst_le_quarter (s := s) hp d a hT u₀ f)
        (Real.rpow_nonneg hcfl.r_mem.1.le a))
    have htd_le : timeStepDerivConst s p d a u₀ * τ * weightMomentScale s p (a * (p - 1)) r ≤
        3 * timeStepDerivConst s p d a u₀ * r ^ a := by
      have h1 := mul_le_mul_of_nonneg_left hcfl_d (timeStepDerivConst_nonneg s p d a u₀)
      linarith [mul_nonneg (timeStepDerivConst_nonneg s p d a u₀)
        (Real.rpow_nonneg hcfl.r_mem.1.le a)]
    have hrem_le : supNorm f * τ + |Ψ (x_h, t_h) - Ψ (x_h, t_j)| ≤ r ^ a :=
      (add_le_add le_rfl hΨ_time).trans
        ((by nlinarith [supNorm_nonneg f, hcfl.tau_pos] : _ ≤ τ * (3 * supNorm f + C_t)).trans
          hr_tau)
    refine (le_abs_self _).trans ?_
    rw [hsplit_ξ]; refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm (U x_h t_j) (U x_h t_h)]; linarith
  have hξ_le2 : ξ₂ - ξ₁ ≤ 2 := hξ_diff.trans hr_k2
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hω_nn : ∀ α : {α : Fin d → ℤ // α ≠ 0}, 0 ≤ ω α.1 :=
    fun α ↦ hω.nonneg hs₁ hp0 hcfl.h_mem.1.le hcfl.r_mem.1 α.2
  have hω_sum := hω.summable hd hs₀ hs₁ hp0 hcfl.h_mem.1 hcfl.r_mem.1
  obtain ⟨M_Ψ, hM_Ψ⟩ := hΨ_bdd
  have hsumm_Ψ : Summable fun α : {α : Fin d → ℤ // α ≠ 0} ↦
      pLaplaceVec p (Ψ (x_h + gridPoint h α.1, t_j) - ξ₁) * ω α.1 :=
    summable_discreteNonlocalOp (h := h) (φ := fun x ↦ Ψ (x, t_j)) hp1 hω_nn hω_sum
      (fun x ↦ hM_Ψ ⟨x, mem_univ x, rfl⟩) x_h
  set L_data := dataConst a u₀ + T * dataConst a f
  have hU_diff (α : Fin d → ℤ) : U_tilde (x_h + gridPoint h α) - ξ₂ =
      spaceSchemeSol ω p h τ N u₀ f j.castSucc (x_h + gridPoint h α) -
        spaceSchemeSol ω p h τ N u₀ f j.castSucc x_h := by
    dsimp [ξ₂, U_tilde]; rw [hgrid, hgrid]; ring
  have hU_bd (α : Fin d → ℤ) : |U_tilde (x_h + gridPoint h α) - ξ₂| ≤ 2 * L_data := by
    rw [hU_diff]
    exact (abs_sub _ _).trans (by linarith [hL_bd.1 (x_h + gridPoint h α), hL_bd.1 x_h])
  have hsumm_ξ₂ : Summable fun α : {α : Fin d → ℤ // α ≠ 0} ↦
      pLaplaceVec p (U_tilde (x_h + gridPoint h α.1) - ξ₂) * ω α.1 := by
    simp_rw [hU_diff]
    exact summable_discreteNonlocalOp (h := h)
      (φ := spaceSchemeSol ω p h τ N u₀ f j.castSucc) hp1 hω_nn hω_sum hL_bd.1 x_h
  have hsumm_ξ₁ : Summable fun α : {α : Fin d → ℤ // α ≠ 0} ↦
      pLaplaceVec p (U_tilde (x_h + gridPoint h α.1) - ξ₁) * ω α.1 := by
    refine Summable.of_norm_bounded (hω_sum.mul_left ((2 * L_data + 2) ^ (p - 1))) fun α ↦ ?_
    rw [norm_mul, norm_pLaplaceVec hp1, Real.norm_of_nonneg (hω_nn α), Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith)) (hω_nn α)
    rw [show U_tilde (x_h + gridPoint h α.1) - ξ₁ =
      (U_tilde (x_h + gridPoint h α.1) - ξ₂) + (ξ₂ - ξ₁) by ring]
    exact (abs_add_le _ _).trans
      (by rw [abs_of_nonneg (sub_nonneg.mpr hξ_le)]; linarith [hU_bd α.1])
  have hmono_op : discreteNonlocalOp ω p h (fun x ↦ Ψ (x, t_j)) x_h ≤
      ∑' α : {α : Fin d → ℤ // α ≠ 0},
        pLaplaceVec p (U_tilde (x_h + gridPoint h α.1) - ξ₁) * ω α.1 := by
    rw [discreteNonlocalOp_def]
    exact hsumm_Ψ.tsum_le_tsum (fun α ↦ mul_le_mul_of_nonneg_right
      (pLaplaceVec_mono_real hp.le (by linarith [hΨ_le_tilde (x_h + gridPoint h α.1)]))
      (hω_nn α)) hsumm_ξ₁
  have hη_all (α : {α : Fin d → ℤ // α ≠ 0}) :
      ∃ η ∈ Set.uIcc (U_tilde (x_h + gridPoint h α.1) - ξ₁)
          (U_tilde (x_h + gridPoint h α.1) - ξ₂),
        pLaplaceVec p (U_tilde (x_h + gridPoint h α.1) - ξ₁) -
          pLaplaceVec p (U_tilde (x_h + gridPoint h α.1) - ξ₂) =
          (p - 1) * |η| ^ (p - 2) * (ξ₂ - ξ₁) := by
    obtain ⟨η, hη_mem, heq⟩ := pLaplaceVec_sub_eq_mul_of_mem_uIcc hp.le
      (U_tilde (x_h + gridPoint h α.1) - ξ₁) (U_tilde (x_h + gridPoint h α.1) - ξ₂)
    exact ⟨η, hη_mem, by rw [heq]; ring⟩
  choose η hη_mem hη_eq using hη_all
  have hderiv_bd := visc_deriv_sum_le_one hd hs₀ hs₁ hp ha hT hω hcfl
    (g := fun α ↦ |η α|) (fun α ↦ abs_nonneg _)
    (fun α ↦ (abs_mem_uIcc_shift_le hξ_le (hη_mem α)).trans
      (add_le_add (by
        have h := hL_bd.2 (x_h + gridPoint h α.1) x_h
        rw [← hU_diff α.1, add_sub_cancel_left] at h; exact h) hξ_diff))
    (fun α _ ↦ by linarith [abs_mem_uIcc_shift_le hξ_le (hη_mem α), hU_bd α.1, hξ_le2])
  have hg_mono : Δt * ((∑' α : {α : Fin d → ℤ // α ≠ 0},
        pLaplaceVec p (U_tilde (x_h + gridPoint h α.1) - ξ₁) * ω α.1) -
      (∑' α : {α : Fin d → ℤ // α ≠ 0},
        pLaplaceVec p (U_tilde (x_h + gridPoint h α.1) - ξ₂) * ω α.1)) ≤ ξ₂ - ξ₁ := by
    rw [← hsumm_ξ₁.tsum_sub hsumm_ξ₂]
    have hterm : (fun α : {α : Fin d → ℤ // α ≠ 0} ↦
          pLaplaceVec p (U_tilde (x_h + gridPoint h α.1) - ξ₁) * ω α.1 -
            pLaplaceVec p (U_tilde (x_h + gridPoint h α.1) - ξ₂) * ω α.1) =
        fun α ↦ ((p - 1) * (ξ₂ - ξ₁)) * (|η α| ^ (p - 2) * ω α.1) := by
      ext α; rw [← sub_mul, hη_eq α]; ring
    rw [hterm, tsum_mul_left]
    set S_η := ∑' α : {α : Fin d → ℤ // α ≠ 0}, |η α| ^ (p - 2) * ω α.1
    have hS_nn : 0 ≤ S_η := tsum_nonneg fun α ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hω_nn α)
    have hΔt_sum : Δt * (p - 1) * S_η ≤ 1 :=
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hΔt_le (by linarith)) hS_nn).trans hderiv_bd.2
    nlinarith [mul_le_mul_of_nonneg_right hΔt_sum (sub_nonneg.mpr hξ_le)]
  have hop_eq : (∑' α : {α : Fin d → ℤ // α ≠ 0},
        pLaplaceVec p (U_tilde (x_h + gridPoint h α.1) - ξ₂) * ω α.1) =
      discreteNonlocalOp ω p h (fun y ↦ U y t_j) x_h := by
    rw [discreteNonlocalOp_def]; exact tsum_congr fun α ↦ by dsimp [ξ₂, U_tilde]; ring_nf
  have htilde_euler : ξ₂ + Δt * (discreteNonlocalOp ω p h (fun y ↦ U y t_j) x_h + f x_h) =
      Ψ (x_h, t_h) := by dsimp [ξ₂, U_tilde, M_h]; linarith [heuler]
  have h1 := mul_le_mul_of_nonneg_left hmono_op hΔt_pos.le
  rw [hop_eq] at hg_mono
  linarith

end DiscreteViscStep

/-! ### Section 3: Moving-Point Nonlocal Consistency for `p > 2` -/

section MovingPointConsistency

variable {d : ℕ}

private def symmPairPLap (p : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x)

private lemma abs_symmPairPLap_le_of_bdd {p M : ℝ} (hp : 1 < p)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ∀ z, |φ z| ≤ M)
    (x y : EuclideanSpace ℝ (Fin d)) :
    |symmPairPLap p φ x y| ≤ 2 * (2 * M) ^ (p - 1) := by
  have hb (z : EuclideanSpace ℝ (Fin d)) : |pLaplaceVec p (φ z - φ x)| ≤ (2 * M) ^ (p - 1) := by
    rw [← Real.norm_eq_abs, norm_pLaplaceVec hp, Real.norm_eq_abs]
    exact Real.rpow_le_rpow (abs_nonneg _)
      ((abs_sub _ _).trans (by linarith [hφ z, hφ x])) (by linarith)
  exact (abs_add_le _ _).trans ((add_le_add (hb (x + y)) (hb (x - y))).trans_eq (by ring))

private lemma abs_symmPairPLap_le_of_isBoundedContDiffOn {p R₀ : ℝ} (hp : 2 ≤ p) (hR₀ : 0 < R₀)
    {x y : EuclideanSpace ℝ (Fin d)} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsBoundedContDiffOn 2 (Metric.ball x R₀) ψ) (hy : ‖y‖ < R₀ / 2) :
    |symmPairPLap p ψ x y| ≤
      (p - 1) * iteratedFDerivSupNorm 1 (Metric.ball x R₀) ψ ^ (p - 2) *
        iteratedFDerivSupNorm 2 (Metric.ball x R₀) ψ * ‖y‖ ^ p := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [symmPairPLap, Real.zero_rpow (by linarith : p ≠ 0)]
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  set M1 := iteratedFDerivSupNorm 1 (Metric.ball x R₀) ψ
  set M2 := iteratedFDerivSupNorm 2 (Metric.ball x R₀) ψ
  have hM1 : 0 ≤ M1 := iteratedFDerivSupNorm_nonneg 1 _ _
  have hx_mem : x ∈ Metric.ball x (R₀ / 2) := mem_ball_self (half_pos hR₀)
  have hlip (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ < R₀ / 2) : |ψ (x + v) - ψ x| ≤ M1 * ‖v‖ := by
    have hseg := Convex.norm_image_sub_le_of_norm_fderiv_le (f := ψ) (s := Metric.ball x R₀)
      (fun z hz ↦ (hψ.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt
        (by norm_num))
      (fun z hz ↦ by
        rw [← norm_iteratedFDeriv_one]
        exact norm_iteratedFDeriv_le_iteratedFDerivSupNorm hψ (by norm_num) hz)
      (convex_ball x R₀) (mem_ball_self hR₀)
      (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith)
    simpa [Real.norm_eq_abs, add_sub_cancel_left] using hseg
  have ht1 := abs_sub_firstOrderTaylor_le hψ hx_mem hy
  have ht2 := abs_sub_firstOrderTaylor_le hψ hx_mem (y := -y) (by simpa using hy)
  simp only [← sub_eq_add_neg, inner_neg_right, norm_neg] at ht2
  have h2d : |(ψ (x + y) - ψ x) - (ψ x - ψ (x - y))| ≤ M2 * ‖y‖ ^ 2 := by
    rw [show (ψ (x + y) - ψ x) - (ψ x - ψ (x - y)) =
      (ψ (x + y) - ψ x - ⟪∇ ψ x, y⟫) + (ψ (x - y) - ψ x - -⟪∇ ψ x, y⟫) by ring]
    exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
  have hfd2 : |ψ x - ψ (x - y)| ≤ M1 * ‖y‖ := by
    rw [abs_sub_comm]; simpa [sub_eq_add_neg, norm_neg] using hlip (-y) (by simpa using hy)
  have hmax := max_le (hlip y hy) hfd2; dsimp [symmPairPLap]
  rw [show pLaplaceVec p (ψ (x - y) - ψ x) = -pLaplaceVec p (ψ x - ψ (x - y)) by
    rw [← pLaplaceVec_neg, neg_sub], ← sub_eq_add_neg]
  refine (abs_pLaplaceVec_sub_le_of_two_le hp _ _).trans ?_
  have hrp := Real.rpow_le_rpow (le_max_of_le_left (abs_nonneg _)) hmax (sub_nonneg.mpr hp)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hrp (by linarith)) h2d (abs_nonneg _)
    (mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _))).trans_eq ?_
  rw [Real.mul_rpow hM1 (norm_nonneg y)]
  have hpow : ‖y‖ ^ (p - 2) * ‖y‖ ^ 2 = ‖y‖ ^ p := by
    rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_add hy_pos]; congr 1; push_cast; ring
  linear_combination (p - 1) * M1 ^ (p - 2) * M2 * hpow

private lemma spatial_slice_supNorm_le {k j : ℕ} (hj : j ≤ k)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {t₀ t R : ℝ} (hR : 0 < R)
    {Ψ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hΨ : IsBoundedContDiffOn k (Metric.ball x₀ R ×ˢ Set.Ioo (t₀ - R) (t₀ + R)) Ψ)
    (hx : x ∈ Metric.ball x₀ (R / 4)) (ht : t ∈ Set.Ioo (t₀ - R / 4) (t₀ + R / 4)) :
    IsBoundedContDiffOn k (Metric.ball x (R / 2)) (fun z ↦ Ψ (z, t)) ∧
      iteratedFDerivSupNorm j (Metric.ball x (R / 2)) (fun z ↦ Ψ (z, t)) ≤
        iteratedFDerivSupNorm j (Metric.ball x₀ R ×ˢ Set.Ioo (t₀ - R) (t₀ + R)) Ψ := by
  let Ω := Metric.ball x₀ R ×ˢ Set.Ioo (t₀ - R) (t₀ + R)
  have hsub : Metric.ball x (R / 2) ×ˢ Set.Ioo (t - R / 2) (t + R / 2) ⊆ Ω :=
    fun ⟨z, s_t⟩ ⟨hz, hs⟩ ↦
      ⟨mem_ball.mpr ((dist_triangle z x x₀).trans_lt
        ((add_lt_add (mem_ball.mp hz) (mem_ball.mp hx)).trans (by linarith))),
        by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  refine ⟨isBoundedContDiffOn_spatial_slice (half_pos hR) (hΨ.mono hsub), ?_⟩
  rw [iteratedFDerivSupNorm_def]
  refine csSup_le ((Metric.nonempty_ball.mpr (half_pos hR)).image _) ?_
  rintro _ ⟨z, hz, rfl⟩; dsimp only
  have hΩ_open : IsOpen Ω := isOpen_ball.prod isOpen_Ioo
  have hzt : (z, t) ∈ Ω := hsub ⟨hz, by linarith, by linarith⟩
  let ι : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ :=
    ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ
  have hι_norm : ‖ι‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul]; change ‖(v, (0 : ℝ))‖ ≤ ‖v‖
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)]
  have hslice_eq : (fun w ↦ Ψ (w, t)) = (fun q ↦ Ψ (q + (0, t))) ∘ ι := by ext w; simp [ι]
  have hcd_loc : ContDiffOn ℝ j (fun q ↦ Ψ (q + (0, t))) ((fun q ↦ q + (0, t)) ⁻¹' Ω) :=
    (hΨ.contDiffOn.of_le (by exact_mod_cast hj)).comp (contDiffOn_id.add contDiffOn_const)
      fun _ hq ↦ hq
  have hpre_open : IsOpen ((fun q ↦ q + (0, t)) ⁻¹' Ω) :=
    hΩ_open.preimage (continuous_id.add continuous_const)
  have hpre_mem : ι z ∈ (fun q ↦ q + (0, t)) ⁻¹' Ω := by
    change ι z + (0, t) ∈ Ω; simpa [ι] using hzt
  have hpre2_open : IsOpen (ι ⁻¹' ((fun q ↦ q + (0, t)) ⁻¹' Ω)) := hpre_open.preimage ι.continuous
  have h1 := ι.iteratedFDerivWithin_comp_right hcd_loc hpre_open.uniqueDiffOn
    hpre2_open.uniqueDiffOn hpre_mem (i := j) le_rfl
  rw [iteratedFDerivWithin_of_isOpen j hpre2_open hpre_mem,
    iteratedFDerivWithin_of_isOpen j hpre_open hpre_mem] at h1
  have hiter_shift : iteratedFDeriv ℝ j (fun q ↦ Ψ (q + (0, t))) (ι z) =
      iteratedFDeriv ℝ j Ψ (z, t) := by
    simpa [ι] using iteratedFDeriv_comp_add_right j (0, t) (f := Ψ) (ι z)
  rw [hslice_eq, h1, hiter_shift]
  have hprod_le : (∏ _i : Fin j, ‖ι‖) ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg ι) hι_norm
  exact ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    ((mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)).trans_eq (mul_one _))).trans
    (norm_iteratedFDeriv_le_iteratedFDerivSupNorm hΨ hj hzt)

private def symmMajorant (d : ℕ) (s p r₀ C_in C_out : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if ‖y‖ < r₀ then C_in * ‖y‖ ^ (p - ((d : ℝ) + s * p)) else C_out * (‖y‖ ^ ((d : ℝ) + s * p))⁻¹

private lemma integrable_symmMajorant (hd : 1 ≤ d) {s p r₀ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hp : 0 < p) (hr₀ : 0 < r₀) (C_in C_out : ℝ) :
    Integrable (symmMajorant d s p r₀ C_in C_out) volume := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀
  have hin : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦
      C_in * ‖y‖ ^ (p - ((d : ℝ) + s * p))) B volume :=
    ((TauCeti.integrableOn_norm_rpow_ball_iff (mu := volume) hr₀).mpr (by
      rw [finrank_euclideanSpace_fin]; linarith [mul_pos (sub_pos.mpr hs₁) hp])).const_mul C_in
  have hout : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦
      C_out * (‖y‖ ^ ((d : ℝ) + s * p))⁻¹) Bᶜ volume := by
    have hrpow : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦
        ‖y‖ ^ (-((d : ℝ) + s * p))) Bᶜ volume :=
      ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := volume) (half_pos hr₀)).mpr
        (by rw [finrank_euclideanSpace_fin]; linarith [mul_pos hs₀ hp])).mono_set fun y hy ↦ by
        simp only [B, mem_compl_iff, mem_ball_zero_iff, mem_closedBall_zero_iff,
          not_lt, not_le] at hy ⊢
        linarith
    exact (hrpow.congr_fun (fun y _ ↦ Real.rpow_neg (norm_nonneg y) _)
      isOpen_ball.measurableSet.compl).const_mul C_out
  refine (((integrable_indicator_iff isOpen_ball.measurableSet).mpr hin).add
    ((integrable_indicator_iff isOpen_ball.measurableSet.compl).mpr hout)).congr
    (ae_of_all _ fun y ↦ ?_)
  by_cases hy : ‖y‖ < r₀ <;> simp [symmMajorant, hy]

private lemma negFracPLaplacianPV_eq_half_integral_symmPairPLap (hd : 1 ≤ d) {s p R : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 ≤ p) (hR : 0 < R)
    {x₀ : EuclideanSpace ℝ (Fin d)} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_cd : IsBoundedContDiffOn 2 (Metric.ball x₀ R) ψ)
    (hψ_cont : Continuous ψ) (hψ_bdd : BddAbove ((fun x ↦ |ψ x|) '' Set.univ)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        symmPairPLap p ψ x₀ y * (‖y‖ ^ ((d : ℝ) + s * p))⁻¹) volume ∧
      negFracPLaplacianPV s p ψ x₀ =
        (1 / 2) * ∫ y : EuclideanSpace ℝ (Fin d),
          symmPairPLap p ψ x₀ y * (‖y‖ ^ ((d : ℝ) + s * p))⁻¹ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  obtain ⟨M₀, hM₀⟩ := hψ_bdd; let M : ℝ := max 0 M₀
  have hM_bd : ∀ z, |ψ z| ≤ M := fun z ↦ (hM₀ ⟨z, mem_univ z, rfl⟩).trans (le_max_right _ _)
  set r₀ : ℝ := R / 4; have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  have hr_lt : r₀ < R / 2 := by dsimp [r₀]; linarith
  set C_in := (p - 1) * iteratedFDerivSupNorm 1 (Metric.ball x₀ R) ψ ^ (p - 2) *
    iteratedFDerivSupNorm 2 (Metric.ball x₀ R) ψ
  have hJ1 : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ pLaplaceVec p (ψ (x₀ + y) - ψ x₀) :=
    (continuous_pLaplaceVec hp1).comp
      ((hψ_cont.comp (continuous_const.add continuous_id)).sub continuous_const)
  have hJ2 : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ pLaplaceVec p (ψ (x₀ - y) - ψ x₀) :=
    (continuous_pLaplaceVec hp1).comp
      ((hψ_cont.comp (continuous_const.sub continuous_id)).sub continuous_const)
  have hint_tot : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      symmPairPLap p ψ x₀ y * (‖y‖ ^ ((d : ℝ) + s * p))⁻¹) volume := by
    refine (integrable_symmMajorant hd hs₀ hs₁ hp0 hr₀ C_in (2 * (2 * M) ^ (p - 1))).mono'
      (((hJ1.add hJ2).measurable.mul (measurable_norm.pow_const _).inv).aestronglyMeasurable) ?_
    filter_upwards [compl_mem_ae_iff.mpr
      (measure_singleton (0 : EuclideanSpace ℝ (Fin d)))] with y hy0
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hyn.le _))]
    dsimp [symmMajorant]; split_ifs with hlt
    · exact (mul_le_mul_of_nonneg_right
        (abs_symmPairPLap_le_of_isBoundedContDiffOn hp hR hψ_cd (hlt.trans hr_lt))
        (inv_nonneg.mpr (Real.rpow_nonneg hyn.le _))).trans_eq
        (by rw [mul_assoc, ← div_eq_mul_inv, ← Real.rpow_sub hyn])
    · exact mul_le_mul_of_nonneg_right (abs_symmPairPLap_le_of_bdd hp1 hM_bd x₀ y)
        (inv_nonneg.mpr (Real.rpow_nonneg hyn.le _))
  refine ⟨hint_tot, ?_⟩
  let B₀ := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀
  have hint_compl : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦
      pLaplaceVec p (ψ (x₀ + y) - ψ x₀) /
        ‖y‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) + s * p)) B₀ᶜ volume := by
    have hrpow : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦
        ‖y‖ ^ (-((d : ℝ) + s * p))) B₀ᶜ volume :=
      ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := volume) (half_pos hr₀)).mpr
        (by rw [finrank_euclideanSpace_fin]; linarith [mul_pos hs₀ hp0])).mono_set fun y hy ↦ by
        simp only [B₀, mem_compl_iff, mem_ball_zero_iff, mem_closedBall_zero_iff,
          not_lt, not_le] at hy ⊢
        linarith
    refine (hrpow.const_mul ((2 * M) ^ (p - 1))).mono'
      (hJ1.measurable.div (measurable_norm.pow_const _)).aestronglyMeasurable.restrict
      (ae_of_all _ fun y ↦ ?_)
    rw [finrank_euclideanSpace_fin, div_eq_mul_inv, norm_mul, norm_pLaplaceVec hp1,
      Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _)),
      ← Real.rpow_neg (norm_nonneg y)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _)
      ((abs_sub _ _).trans (by linarith [hM_bd (x₀ + y), hM_bd x₀])) (by linarith))
      (Real.rpow_nonneg (norm_nonneg y) _)
  have hae_ball : (fun y : EuclideanSpace ℝ (Fin d) ↦
        symmPairPLap p ψ x₀ y * (‖y‖ ^ ((d : ℝ) + s * p))⁻¹) =ᵐ[volume.restrict B₀]
      fun y ↦ symmSecondDiffPLap p ψ x₀ y /
        ‖y‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) - (1 - s) * p) := by
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr
      (measure_singleton (0 : EuclideanSpace ℝ (Fin d))))] with y hy0
    rw [finrank_euclideanSpace_fin, symmSecondDiffPLap_def, symmPairPLap, div_div,
      ← Real.rpow_add (norm_pos_iff.mpr hy0),
      show p + ((d : ℝ) - (1 - s) * p) = (d : ℝ) + s * p by ring, div_eq_mul_inv]
  have hint_J : IntegrableOn
      (fun y : EuclideanSpace ℝ (Fin d) ↦ pLaplaceVec p (ψ (x₀ + y) - ψ x₀)) B₀ volume :=
    (hJ1.continuousOn.integrableOn_compact (isCompact_closedBall 0 r₀)).mono_set
      Metric.ball_subset_closedBall
  rw [negFracPLaplacianPV_eq_half_symm_add_compl hr₀ x₀ hint_compl
    (hint_tot.integrableOn.congr hae_ball) hint_J, ← integral_congr_ae hae_ball]
  let g₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ pLaplaceVec p (ψ (x₀ + y) - ψ x₀) /
    ‖y‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) + s * p)
  have hpre : (fun y : EuclideanSpace ℝ (Fin d) ↦ -y) ⁻¹' B₀ᶜ = B₀ᶜ := by ext y; simp [B₀]
  have hmp := Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have hemb := (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin d))).measurableEmbedding
  have hint_compl_neg : IntegrableOn (fun y ↦ g₁ (-y)) B₀ᶜ volume := by
    have h := (hmp.integrableOn_comp_preimage hemb).mpr hint_compl; rwa [hpre] at h
  have hneg_eq : ∫ y in B₀ᶜ, g₁ (-y) = ∫ y in B₀ᶜ, g₁ y := by
    have h := hmp.setIntegral_preimage_emb hemb g₁ B₀ᶜ; rwa [hpre] at h
  have hcompl_half : ∫ y in B₀ᶜ, g₁ y =
      (1 / 2) * ∫ y in B₀ᶜ, symmPairPLap p ψ x₀ y * (‖y‖ ^ ((d : ℝ) + s * p))⁻¹ := by
    rw [show ∫ y in B₀ᶜ, g₁ y = (1 / 2) * ((∫ y in B₀ᶜ, g₁ y) + ∫ y in B₀ᶜ, g₁ (-y)) by
      rw [hneg_eq]; ring, ← integral_add hint_compl hint_compl_neg]; congr 1
    refine setIntegral_congr_fun isOpen_ball.measurableSet.compl fun y _ ↦ ?_
    dsimp [g₁, symmPairPLap]
    rw [finrank_euclideanSpace_fin, norm_neg, ← sub_eq_add_neg, div_eq_mul_inv, div_eq_mul_inv,
      add_mul]
  change ((1 / 2) * ∫ y in B₀, symmPairPLap p ψ x₀ y * (‖y‖ ^ ((d : ℝ) + s * p))⁻¹) +
    ∫ y in B₀ᶜ, g₁ y = _
  rw [hcompl_half, ← mul_add, integral_add_compl isOpen_ball.measurableSet hint_tot]

private lemma discreteNonlocalOp_eq_half_tsum_symmPairPLap (hd : 1 ≤ d) {s p h r M : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 1 < p) (hh : 0 < h) (hr : 0 < r)
    {ω : (Fin d → ℤ) → ℝ} (hω : IsSchemeWeightFamily s p h r ω)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ∀ z, |φ z| ≤ M) (x : EuclideanSpace ℝ (Fin d)) :
    Summable (fun α : {α : Fin d → ℤ // α ≠ 0} ↦ symmPairPLap p φ x (gridPoint h α.1) * ω α.1) ∧
      discreteNonlocalOp ω p h φ x = (1 / 2) * ∑' α : {α : Fin d → ℤ // α ≠ 0},
        symmPairPLap p φ x (gridPoint h α.1) * ω α.1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hω_nn : ∀ α : {α : Fin d → ℤ // α ≠ 0}, 0 ≤ ω α.1 :=
    fun α ↦ hω.nonneg hs₁ hp0 hh.le hr α.2
  let f₁ : {α : Fin d → ℤ // α ≠ 0} → ℝ :=
    fun α ↦ pLaplaceVec p (φ (x + gridPoint h α.1) - φ x) * ω α.1
  have hf₁ : Summable f₁ := summable_discreteNonlocalOp (h := h) hp hω_nn
    (hω.summable hd hs₀ hs₁ hp0 hh hr) hφ x
  let eNeg : {α : Fin d → ℤ // α ≠ 0} ≃ {α : Fin d → ℤ // α ≠ 0} :=
    { toFun := fun α ↦ ⟨-α.1, neg_ne_zero.mpr α.2⟩, invFun := fun α ↦ ⟨-α.1, neg_ne_zero.mpr α.2⟩,
      left_inv := fun α ↦ Subtype.ext (neg_neg _), right_inv := fun α ↦ Subtype.ext (neg_neg _) }
  have hf₂ : Summable (fun α ↦ f₁ (eNeg α)) := hf₁.comp_injective eNeg.injective
  have hpair_eq : (fun α : {α : Fin d → ℤ // α ≠ 0} ↦
      symmPairPLap p φ x (gridPoint h α.1) * ω α.1) = fun α ↦ f₁ α + f₁ (eNeg α) := by
    ext α; dsimp [f₁, eNeg, symmPairPLap]
    rw [gridPoint_neg, ← sub_eq_add_neg, (hω.symm_and_nonneg hs₁ hp0 hh.le hr α.2).1, add_mul]
  refine ⟨by rw [hpair_eq]; exact hf₁.add hf₂, ?_⟩
  rw [discreteNonlocalOp_def, hpair_eq, hf₁.tsum_add hf₂, Equiv.tsum_eq eNeg f₁]; ring

private def cubeIndex (h : ℝ) (y : EuclideanSpace ℝ (Fin d)) : Fin d → ℤ :=
  fun i ↦ ⌊y i / h + 1 / 2⌋

private lemma mem_gridCube_cubeIndex {h : ℝ} (hh : 0 < h) (y : EuclideanSpace ℝ (Fin d)) :
    y ∈ gridCube h (cubeIndex h y) := mem_gridCube_iff.mpr fun i ↦ by
  dsimp only [cubeIndex]
  have hm1 := mul_le_mul_of_nonneg_left (Int.floor_le (y i / h + 1 / 2)) hh.le
  have hm2 := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (y i / h + 1 / 2)) hh
  have heq : h * (y i / h + 1 / 2) = y i + h / 2 := by field_simp [hh.ne']
  constructor <;> linarith

private lemma cubeIndex_eq_of_mem_gridCube {h : ℝ} (hh : 0 < h) {α : Fin d → ℤ}
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ gridCube h α) : cubeIndex h y = α :=
  (pairwise_disjoint_gridCube hh).eq
    (Set.not_disjoint_iff.mpr ⟨y, mem_gridCube_cubeIndex hh y, hy⟩)

private def extKernel (s p h : ℝ) (ω : (Fin d → ℤ) → ℝ) (α : Fin d → ℤ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if ω α = tailWeightInt s p h α then (‖y‖ ^ ((d : ℝ) + s * p))⁻¹
  else (‖gridPoint h α‖ ^ ((d : ℝ) + s * p))⁻¹

private lemma measurable_extKernel (s p h : ℝ) (ω : (Fin d → ℤ) → ℝ) (α : Fin d → ℤ) :
    Measurable (extKernel s p h ω α) := by
  change Measurable fun y ↦ if ω α = tailWeightInt s p h α then (‖y‖ ^ ((d : ℝ) + s * p))⁻¹
    else (‖gridPoint h α‖ ^ ((d : ℝ) + s * p))⁻¹
  by_cases hc : ω α = tailWeightInt s p h α
  · simp only [hc, ↓reduceIte]; exact (measurable_norm.pow_const _).inv
  · simp only [hc, ↓reduceIte]; exact measurable_const

private lemma extKernel_bounds {s p h : ℝ} (hs₀ : 0 < s) (hp : 0 < p) (hh : 0 < h)
    (ω : (Fin d → ℤ) → ℝ) {α : Fin d → ℤ} (hα : α ≠ 0) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ gridCube h α) :
    0 ≤ extKernel s p h ω α y ∧
      extKernel s p h ω α y ≤
        (1 + Real.sqrt d / 2) ^ ((d : ℝ) + s * p) * (‖y‖ ^ ((d : ℝ) + s * p))⁻¹ := by
  have hsp : 0 ≤ (d : ℝ) + s * p := by positivity
  have hκ1 : 1 ≤ (1 + Real.sqrt d / 2) ^ ((d : ℝ) + s * p) :=
    Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) hsp
  dsimp [extKernel]; split_ifs
  · exact ⟨inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _),
      le_mul_of_one_le_left (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _)) hκ1⟩
  · refine ⟨inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg _) _), ?_⟩
    have hy_pos : 0 < ‖y‖ := (half_pos hh).trans_le (half_le_norm_of_mem_gridCube hh hα hy)
    have hn_pos : 0 < ‖gridPoint h α‖ := hh.trans_le (le_norm_gridPoint_of_ne_zero hh.le hα)
    have hle := Real.rpow_le_rpow hy_pos.le
      (norm_le_mul_norm_gridPoint_of_mem_gridCube hh.le hα hy) hsp
    rw [Real.mul_rpow (by positivity) hn_pos.le] at hle
    rw [← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hy_pos _),
      inv_mul_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
    linarith [hle, zero_lt_one.trans_le hκ1]

private lemma abs_extKernel_sub_le (s p h : ℝ) (ω : (Fin d → ℤ) → ℝ) (α : Fin d → ℤ)
    (y : EuclideanSpace ℝ (Fin d)) :
    |extKernel s p h ω α y - (‖y‖ ^ ((d : ℝ) + s * p))⁻¹| ≤
      |(‖gridPoint h α‖ ^ ((d : ℝ) + s * p))⁻¹ - (‖y‖ ^ ((d : ℝ) + s * p))⁻¹| := by
  dsimp [extKernel]; split_ifs
  · rw [sub_self, abs_zero]; exact abs_nonneg _
  · exact le_rfl

private lemma setIntegral_extKernel_eq {s p h r : ℝ} (hh : 0 < h) (hr : 0 < r)
    {ω : (Fin d → ℤ) → ℝ} (hω : IsSchemeWeightFamily s p h r ω) {α : Fin d → ℤ}
    (hge : ¬ ‖gridPoint h α‖ < r) : ∫ y in gridCube h α, extKernel s p h ω α y = ω α := by
  have hα : α ≠ 0 := fun h0 ↦ hge (by simp [h0, hr])
  have hge_abs : ¬ ‖gridPoint h α‖ < |r| := (abs_of_pos hr).symm ▸ hge
  dsimp [extKernel]; split_ifs with heq
  · rw [heq, tailWeightInt_def]
  · rcases isSchemeWeightFamily_iff.mp hω with hint | hmid
    · exfalso; apply heq; rw [hint α hα, schemeWeightInt_def]; simp [hα, hge_abs]
    · rw [setIntegral_const, smul_eq_mul, volume_real_gridCube hh.le α, hmid α hα,
        schemeWeightMid_def]
      simp [hα, hge_abs, tailWeightMid_def, div_eq_mul_inv]

private def piecewiseExtFun (s p h r : ℝ) (ω G : (Fin d → ℤ) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let α := cubeIndex h y
  if ‖gridPoint h α‖ < r then 0 else G α * extKernel s p h ω α y

private lemma measurable_piecewiseExtFun {s p h r : ℝ} (hh : 0 < h) (ω G : (Fin d → ℤ) → ℝ) :
    Measurable (piecewiseExtFun s p h r ω G) := by
  intro U hU
  let br (α : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) → ℝ :=
    if ‖gridPoint h α‖ < r then fun _ ↦ 0 else fun y ↦ G α * extKernel s p h ω α y
  have hbr_meas (α : Fin d → ℤ) : Measurable (br α) := by
    dsimp [br]; split_ifs
    · exact measurable_const
    · exact measurable_const.mul (measurable_extKernel s p h ω α)
  have hpre : piecewiseExtFun s p h r ω G ⁻¹' U = ⋃ α : Fin d → ℤ, gridCube h α ∩ br α ⁻¹' U := by
    ext y; simp only [mem_preimage, mem_iUnion, mem_inter_iff]
    refine ⟨fun hy ↦ ⟨cubeIndex h y, mem_gridCube_cubeIndex hh y, ?_⟩, ?_⟩
    · dsimp [piecewiseExtFun, br] at hy ⊢; split_ifs at hy ⊢ <;> exact hy
    · rintro ⟨α, hyα, hyU⟩; dsimp [piecewiseExtFun]; rw [cubeIndex_eq_of_mem_gridCube hh hyα]
      dsimp [br] at hyU; split_ifs at hyU ⊢ <;> exact hyU
  rw [hpre]; exact MeasurableSet.iUnion fun α ↦ (measurableSet_gridCube h α).inter (hbr_meas α hU)

private lemma integrable_and_integral_piecewiseExtFun (hd : 1 ≤ d) {s p h r B : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 0 < p) (hh : 0 < h) (hr : 0 < r) (hB : 0 ≤ B)
    {ω G : (Fin d → ℤ) → ℝ} (hω : IsSchemeWeightFamily s p h r ω) (hG : ∀ α, |G α| ≤ B) :
    Integrable (piecewiseExtFun s p h r ω G) volume ∧
      ∫ y : EuclideanSpace ℝ (Fin d), piecewiseExtFun s p h r ω G y =
        ∑' z : ({α : {α : Fin d → ℤ // α ≠ 0} | ‖gridPoint h α.1‖ < r}ᶜ :
            Set {α : Fin d → ℤ // α ≠ 0}), G z.1.1 * ω z.1.1 := by
  let κ := (1 + Real.sqrt d / 2) ^ ((d : ℝ) + s * p)
  have hκ : 0 ≤ κ := Real.rpow_nonneg (by positivity) _
  have hint : Integrable (piecewiseExtFun s p h r ω G) volume := by
    refine (integrable_symmMajorant hd hs₀ hs₁ hp (half_pos hr) 0 (B * κ)).mono'
      (measurable_piecewiseExtFun hh ω G).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    let α := cubeIndex h y
    have hyα : y ∈ gridCube h α := mem_gridCube_cubeIndex hh y
    change |if ‖gridPoint h α‖ < r then 0 else G α * extKernel s p h ω α y| ≤
      symmMajorant d s p (r / 2) 0 (B * κ) y
    split_ifs with hlt
    · rw [abs_zero]; dsimp [symmMajorant]; split_ifs
      · simp
      · exact mul_nonneg (mul_nonneg hB hκ) (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _))
    · have hα0 : α ≠ 0 := fun h0 ↦ hlt (by simp [h0, hr])
      have hnot_lt : ¬ ‖y‖ < r / 2 := not_lt.mpr
        ((div_le_div_of_nonneg_right (not_lt.mp hlt) zero_le_two).trans
          (norm_gridPoint_div_two_le_norm_of_mem_gridCube hh.le hyα))
      obtain ⟨hek0, hek_le⟩ := extKernel_bounds hs₀ hp hh ω hα0 hyα
      dsimp [symmMajorant]; rw [ite_eq_right_iff.mpr fun h_lt ↦ absurd h_lt hnot_lt,
        abs_mul, abs_of_nonneg hek0]
      exact (mul_le_mul (hG α) hek_le hek0 hB).trans_eq (mul_assoc _ _ _).symm
  refine ⟨hint, ?_⟩
  have hcube_int (α : Fin d → ℤ) : ∫ y in gridCube h α, piecewiseExtFun s p h r ω G y =
      if ‖gridPoint h α‖ < r then 0 else G α * ω α := by
    have hcongr : Set.EqOn (piecewiseExtFun s p h r ω G)
        (if ‖gridPoint h α‖ < r then fun _ ↦ 0 else fun y ↦ G α * extKernel s p h ω α y)
        (gridCube h α) := fun y hy ↦ by
      dsimp [piecewiseExtFun]; rw [cubeIndex_eq_of_mem_gridCube hh hy]; split_ifs <;> rfl
    rw [setIntegral_congr_fun (measurableSet_gridCube h α) hcongr]
    split_ifs with hlt
    · simp
    · rw [integral_const_mul, setIntegral_extKernel_eq hh hr hω hlt]
  have hu := MeasureTheory.integral_iUnion (measurableSet_gridCube h)
    (pairwise_disjoint_gridCube hh) (by rw [iUnion_gridCube hh]; exact hint.integrableOn)
  rw [iUnion_gridCube hh, setIntegral_univ] at hu; rw [hu]; simp_rw [hcube_int]
  let A : Set {α : Fin d → ℤ // α ≠ 0} := {α | ‖gridPoint h α.1‖ < r}
  have hinj : Function.Injective (fun z : (Aᶜ : Set {α : Fin d → ℤ // α ≠ 0}) ↦ z.1.1) :=
    fun _ _ heq ↦ Subtype.ext (Subtype.ext heq)
  rw [← hinj.tsum_eq (f := fun α ↦ if ‖gridPoint h α‖ < r then 0 else G α * ω α)]
  · exact tsum_congr fun z ↦ ite_eq_right_iff.mpr fun hlt ↦ absurd hlt z.2
  · intro α hsupp; rw [Function.mem_support] at hsupp
    have hnot : ¬ ‖gridPoint h α‖ < r :=
      fun hlt ↦ hsupp (ite_eq_left_iff.mpr fun h ↦ absurd hlt h)
    exact ⟨⟨⟨α, fun h0 ↦ hnot (by simp [h0, hr])⟩, hnot⟩, rfl⟩

private lemma abs_tsum_inner_symmPairPLap_le {s p h r C_loc : ℝ}
    (hs₁ : s < 1) (hp : 0 < p) (hh : 0 < h) (hr : 0 < r) (hhr : h ≤ (Real.sqrt d / 2) * r)
    (hC_loc : 0 ≤ C_loc) {ω : (Fin d → ℤ) → ℝ} (hω : IsSchemeWeightFamily s p h r ω)
    {S : EuclideanSpace ℝ (Fin d) → ℝ} (hS : ∀ y, ‖y‖ < r → |S y| ≤ C_loc * ‖y‖ ^ p) :
    |(∑' z : ({α : {α : Fin d → ℤ // α ≠ 0} | ‖gridPoint h α.1‖ < r} :
        Set {α : Fin d → ℤ // α ≠ 0}), S (gridPoint h z.1.1) * ω z.1.1)| ≤
      C_loc * (((p + (d : ℝ)) / (p * (1 - s))) * ((1 + (d : ℝ) / 4) ^ d *
        (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1))) *
        r ^ (p * (1 - s)) := by
  let A : Set {α : Fin d → ℤ // α ≠ 0} := {α | ‖gridPoint h α.1‖ < r}
  have hfin_set : ({α : Fin d → ℤ | α ≠ 0 ∧ ‖gridPoint h α‖ < r}).Finite :=
    (finite_gridPoint_mem_ball hh r).subset fun _ hα ↦ mem_ball_zero_iff.mpr hα.2
  have hfin_sub : Finite {α : Fin d → ℤ // α ≠ 0 ∧ ‖gridPoint h α‖ < r} := hfin_set.to_subtype
  have : Finite A := Finite.of_injective
    (fun z : A ↦ (⟨z.1.1, z.1.2, z.2⟩ : {α // α ≠ 0 ∧ ‖gridPoint h α‖ < r}))
    fun _ _ heq ↦ Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val heq))
  let c₀ := ((p + (d : ℝ)) / (p * (1 - s)))
  have hc₀ : 0 ≤ c₀ := div_nonneg (by positivity) (mul_nonneg hp.le (sub_pos.mpr hs₁).le)
  have hω_eq (z : A) : ω z.1.1 = c₀ * (h ^ d / r ^ ((d : ℝ) + s * p)) := by
    have hlt_abs : ‖gridPoint h z.1.1‖ < |r| := (abs_of_pos hr).symm ▸ z.2
    rcases isSchemeWeightFamily_iff.mp hω with hint | hmid
    · rw [hint z.1.1 z.1.2, schemeWeightInt_def]; simp [z.1.2, hlt_abs, c₀]
    · rw [hmid z.1.1 z.1.2, schemeWeightMid_def]; simp [z.1.2, hlt_abs, c₀]
  have hω_nn (z : A) : 0 ≤ ω z.1.1 := hω.nonneg hs₁ hp hh.le hr z.1.2
  have hcard : (∑' _ : A, (1 : ℝ)) ≤ (gridBallFinset (d := d) h r).card := by
    refine Real.tsum_le_of_sum_le (f := fun _ : A ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) fun u ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
    exact Finset.card_le_card_of_injOn (fun z : A ↦ z.1.1)
      (fun z _ ↦ (mem_gridBallFinset_iff hh).mpr (mem_ball_zero_iff.mpr z.2))
      fun _ _ _ _ heq ↦ Subtype.ext (Subtype.ext heq)
  have hR_le : r + (Real.sqrt d / 2) * h ≤ (1 + (d : ℝ) / 4) * r := by
    have hmul := mul_le_mul_of_nonneg_left hhr (by positivity : 0 ≤ Real.sqrt d / 2)
    have hsq : (Real.sqrt d / 2) * ((Real.sqrt d / 2) * r) = ((d : ℝ) / 4) * r := by
      rw [← mul_assoc, div_mul_div_comm, ← sq, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
    linarith
  have hvol_le : ((gridBallFinset (d := d) h r).card : ℝ) * h ^ d ≤
      (1 + (d : ℝ) / 4) ^ d *
        (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) * r ^ d := by
    refine ((card_gridBallFinset_mul_le_volume_ball hh r).trans
      (measureReal_mono (Metric.ball_subset_ball hR_le) measure_ball_lt_top.ne)).trans_eq ?_
    have hb := (volume : Measure (EuclideanSpace ℝ (Fin d))).addHaar_real_ball_of_pos 0
      (by positivity : 0 < (1 + (d : ℝ) / 4) * r)
    rw [finrank_euclideanSpace_fin, mul_pow] at hb; linear_combination hb
  have hterm (z : A) : ‖S (gridPoint h z.1.1) * ω z.1.1‖ ≤
      (C_loc * r ^ p * (c₀ * (h ^ d / r ^ ((d : ℝ) + s * p)))) * 1 := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hω_nn z), hω_eq z, mul_one]
    exact mul_le_mul_of_nonneg_right
      ((hS _ z.2).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) z.2.le hp.le) hC_loc))
      (mul_nonneg hc₀ (div_nonneg (pow_nonneg hh.le d) (Real.rpow_nonneg hr.le _)))
  have hpow : r ^ d * (r ^ p / r ^ ((d : ℝ) + s * p)) = r ^ (p * (1 - s)) := by
    rw [← Real.rpow_natCast r d, mul_div_assoc', ← Real.rpow_add hr, ← Real.rpow_sub hr]
    congr 1; ring
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm Summable.of_finite).trans ?_
  refine ((Summable.of_finite.tsum_le_tsum hterm Summable.of_finite).trans_eq
    (tsum_mul_left (f := fun _ : A ↦ (1 : ℝ)))).trans ?_
  refine ((mul_le_mul_of_nonneg_left hcard (by positivity)).trans_eq
    (show C_loc * r ^ p * (c₀ * (h ^ d / r ^ ((d : ℝ) + s * p))) * _ =
      C_loc * c₀ * (((gridBallFinset (d := d) h r).card : ℝ) * h ^ d) *
        (r ^ p / r ^ ((d : ℝ) + s * p)) by ring)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvol_le (mul_nonneg hC_loc hc₀))
    (div_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg hr.le _))).trans_eq ?_
  linear_combination C_loc * c₀ * ((1 + (d : ℝ) / 4) ^ d *
    (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1)) * hpow

/-- Moving-point nonlocal discrete-to-continuous consistency for `p > 2`: as `r_k → 0⁺` with
`h_k ≤ (√d / 2) * r_k` and `(x_seq k, t_seq k) → (x₀, t₀)`, the discrete nonlocal operator
`discreteNonlocalOp (ω k) p (h k)` applied to `Ψ (·, t_seq k)` at `x_seq k` converges to
`negFracPLaplacianPV s p (fun x ↦ Ψ (x, t₀)) x₀`. -/
theorem tendsto_discreteNonlocalOp_negFracPLaplacianPV (hd : 1 ≤ d) {s p T R : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 < p) (hR : 0 < R)
    {x₀ : EuclideanSpace ℝ (Fin d)} {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) T)
    {Ψ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hΨ_cd : IsBoundedContDiffOn 4 (Metric.ball x₀ R ×ˢ Set.Ioo (t₀ - R) (t₀ + R)) Ψ)
    (hΨ_cont : ContinuousOn Ψ (Set.univ ×ˢ Set.Icc (0 : ℝ) T))
    (hΨ_bdd : BddAbove ((fun q ↦ |Ψ q|) '' (Set.univ ×ˢ Set.Icc (0 : ℝ) T)))
    {h r : ℕ → ℝ} {ω : ℕ → (Fin d → ℤ) → ℝ}
    {x_seq : ℕ → EuclideanSpace ℝ (Fin d)} {t_seq : ℕ → ℝ}
    (hadm : ∀ k, h k ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < r k ∧ h k ≤ (Real.sqrt d / 2) * r k ∧
      IsSchemeWeightFamily s p (h k) (r k) (ω k) ∧ t_seq k ∈ Set.Icc (0 : ℝ) T)
    (hr_zero : Tendsto r atTop (𝓝 0)) (hx_lim : Tendsto x_seq atTop (𝓝 x₀))
    (ht_lim : Tendsto t_seq atTop (𝓝 t₀)) :
    Tendsto (fun k ↦ discreteNonlocalOp (ω k) p (h k) (fun x ↦ Ψ (x, t_seq k)) (x_seq k))
      atTop (𝓝 (negFracPLaplacianPV s p (fun x ↦ Ψ (x, t₀)) x₀)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  obtain ⟨M₀, hM₀⟩ := hΨ_bdd; let M_Ψ : ℝ := max 0 M₀
  have hΨ_le (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
      |Ψ (x, t)| ≤ M_Ψ := (hM₀ ⟨(x, t), ⟨mem_univ x, ht⟩, rfl⟩).trans (le_max_right _ _)
  have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) T := ⟨ht₀.1.le, ht₀.2.le⟩
  have hh_zero : Tendsto h atTop (𝓝 0) := squeeze_zero (fun k ↦ (hadm k).1.1.le)
    (fun k ↦ (hadm k).2.2.1) (by simpa using hr_zero.const_mul (Real.sqrt d / 2))
  obtain ⟨-, hpv_eq⟩ := negFracPLaplacianPV_eq_half_integral_symmPairPLap hd hs₀ hs₁ hp.le hR
    ((isBoundedContDiffOn_spatial_slice hR hΨ_cd).of_le (by norm_num : 2 ≤ 4))
    (hΨ_cont.comp_continuous (continuous_id.prodMk continuous_const)
      fun x ↦ ⟨mem_univ x, ht₀_Icc⟩) ⟨M_Ψ, by rintro _ ⟨x, _, rfl⟩; exact hΨ_le x ht₀_Icc⟩
  rw [hpv_eq]
  let S_seq (k : ℕ) (y : EuclideanSpace ℝ (Fin d)) :=
    symmPairPLap p (fun x ↦ Ψ (x, t_seq k)) (x_seq k) y
  let innerSum (k : ℕ) : ℝ :=
    ∑' z : ({α : {α : Fin d → ℤ // α ≠ 0} | ‖gridPoint (h k) α.1‖ < r k} :
        Set {α : Fin d → ℤ // α ≠ 0}), S_seq k (gridPoint (h k) z.1.1) * ω k z.1.1
  let F_ext (k : ℕ) := piecewiseExtFun s p (h k) (r k) (ω k) (fun α ↦ S_seq k (gridPoint (h k) α))
  have hdisc_eq (k : ℕ) : discreteNonlocalOp (ω k) p (h k) (fun x ↦ Ψ (x, t_seq k)) (x_seq k) =
      (1 / 2) * (innerSum k + ∫ y : EuclideanSpace ℝ (Fin d), F_ext k y) := by
    obtain ⟨hh_mem, hr_pos, -, hω_k, ht_k⟩ := hadm k
    obtain ⟨hsumm_symm, hop_half⟩ := discreteNonlocalOp_eq_half_tsum_symmPairPLap
      hd hs₀ hs₁ hp1 hh_mem.1 hr_pos hω_k (fun x ↦ hΨ_le x ht_k) (x_seq k)
    obtain ⟨-, hint_eq⟩ := integrable_and_integral_piecewiseExtFun hd hs₀ hs₁ hp0 hh_mem.1
      hr_pos (by positivity : 0 ≤ 2 * (2 * M_Ψ) ^ (p - 1)) hω_k
      (fun α ↦ abs_symmPairPLap_le_of_bdd hp1 (fun x ↦ hΨ_le x ht_k) (x_seq k) _)
    rw [hop_half, ← hsumm_symm.tsum_subtype_add_tsum_subtype_compl
      (s := {α : {α : Fin d → ℤ // α ≠ 0} | ‖gridPoint (h k) α.1‖ < r k}), ← hint_eq]
  simp_rw [hdisc_eq]
  let Ω := Metric.ball x₀ R ×ˢ Set.Ioo (t₀ - R) (t₀ + R)
  have hΨ_cd2 : IsBoundedContDiffOn 2 Ω Ψ := hΨ_cd.of_le (by norm_num : 2 ≤ 4)
  let C_loc := (p - 1) * iteratedFDerivSupNorm 1 Ω Ψ ^ (p - 2) * iteratedFDerivSupNorm 2 Ω Ψ
  have hC_loc_nn : 0 ≤ C_loc := mul_nonneg (mul_nonneg (by linarith)
    (Real.rpow_nonneg (iteratedFDerivSupNorm_nonneg 1 Ω Ψ) _))
    (iteratedFDerivSupNorm_nonneg 2 Ω Ψ)
  have hev_cyl : ∀ᶠ k in atTop, x_seq k ∈ Metric.ball x₀ (R / 4) ∧
      t_seq k ∈ Set.Ioo (t₀ - R / 4) (t₀ + R / 4) :=
    (hx_lim.eventually (Metric.ball_mem_nhds x₀ (by positivity))).and
      (ht_lim.eventually (Ioo_mem_nhds (by linarith) (by linarith)))
  have hS_loc_bd {k : ℕ} (hxk : x_seq k ∈ Metric.ball x₀ (R / 4))
      (htk : t_seq k ∈ Set.Ioo (t₀ - R / 4) (t₀ + R / 4))
      (y : EuclideanSpace ℝ (Fin d)) (hy : ‖y‖ < R / 4) : |S_seq k y| ≤ C_loc * ‖y‖ ^ p := by
    obtain ⟨hslice_cd, hsup1⟩ := spatial_slice_supNorm_le (by norm_num : 1 ≤ 2) hR hΨ_cd2 hxk htk
    obtain ⟨-, hsup2⟩ := spatial_slice_supNorm_le le_rfl hR hΨ_cd2 hxk htk
    refine (abs_symmPairPLap_le_of_isBoundedContDiffOn hp.le (half_pos hR) hslice_cd
      (by linarith : ‖y‖ < (R / 2) / 2)).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg y) p))
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (iteratedFDerivSupNorm_nonneg 1 _ _) hsup1 (by linarith)) (by linarith))
      hsup2 (iteratedFDerivSupNorm_nonneg 2 _ _)
      (mul_nonneg (by linarith) (Real.rpow_nonneg (iteratedFDerivSupNorm_nonneg 1 Ω Ψ) _))
  have hinner_zero : Tendsto innerSum atTop (𝓝 0) := by
    let C_in_pref := C_loc * (((p + (d : ℝ)) / (p * (1 - s))) * ((1 + (d : ℝ) / 4) ^ d *
      (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1)))
    have hp1s : 0 < p * (1 - s) := mul_pos hp0 (sub_pos.mpr hs₁)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa [Real.zero_rpow hp1s.ne'] using
        (((Real.continuous_rpow_const hp1s.le).tendsto 0).comp hr_zero).const_mul C_in_pref)
    filter_upwards [hev_cyl, hr_zero.eventually (gt_mem_nhds (by positivity : 0 < R / 4))]
      with k ⟨hxk, htk⟩ hrk_lt
    obtain ⟨hh_mem, hr_pos, hhr, hω_k, -⟩ := hadm k; rw [Real.norm_eq_abs]
    exact abs_tsum_inner_symmPairPLap_le hs₁ hp0 hh_mem.1 hr_pos hhr hC_loc_nn hω_k
      fun y hy ↦ hS_loc_bd hxk htk y (hy.trans hrk_lt)
  let κ := (1 + Real.sqrt d / 2) ^ ((d : ℝ) + s * p)
  have hκ : 0 ≤ κ := Real.rpow_nonneg (by positivity) _
  let bound := symmMajorant d s p (R / 8) (κ * (2 : ℝ) ^ p * C_loc)
    (κ * (2 * (2 * M_Ψ) ^ (p - 1)))
  have hext_lim : Tendsto (fun k ↦ ∫ y : EuclideanSpace ℝ (Fin d), F_ext k y) atTop
      (𝓝 (∫ y : EuclideanSpace ℝ (Fin d),
        symmPairPLap p (fun x ↦ Ψ (x, t₀)) x₀ y * (‖y‖ ^ ((d : ℝ) + s * p))⁻¹)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall fun k ↦
        (measurable_piecewiseExtFun (hadm k).1.1 (ω k) _).aestronglyMeasurable)
      ?_ (integrable_symmMajorant hd hs₀ hs₁ hp0 (by positivity) _ _) ?_
    · filter_upwards [hev_cyl] with k ⟨hxk, htk⟩
      obtain ⟨hh_mem, hr_pos, -, -, ht_k⟩ := hadm k
      filter_upwards [compl_mem_ae_iff.mpr
        (measure_singleton (0 : EuclideanSpace ℝ (Fin d)))] with y hy0
      have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0; let α := cubeIndex (h k) y
      have hyα : y ∈ gridCube (h k) α := mem_gridCube_cubeIndex hh_mem.1 y
      change ‖if ‖gridPoint (h k) α‖ < r k then 0
        else S_seq k (gridPoint (h k) α) * extKernel s p (h k) (ω k) α y‖ ≤ bound y
      split_ifs with hlt
      · rw [norm_zero]; dsimp [bound, symmMajorant]; split_ifs
        · exact mul_nonneg (mul_nonneg (mul_nonneg hκ (by positivity)) hC_loc_nn)
            (Real.rpow_nonneg hyn.le _)
        · exact mul_nonneg (mul_nonneg hκ (by positivity))
            (inv_nonneg.mpr (Real.rpow_nonneg hyn.le _))
      · obtain ⟨hek0, hek_le⟩ := extKernel_bounds hs₀ hp0 hh_mem.1 (ω k)
          (fun h0 ↦ hlt (by simp [h0, hr_pos])) hyα
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hek0]
        dsimp [bound, symmMajorant]; split_ifs with hy_lt
        · have hyα_le : ‖gridPoint (h k) α‖ ≤ 2 * ‖y‖ := by
            linarith [norm_gridPoint_div_two_le_norm_of_mem_gridCube hh_mem.1.le hyα]
          have hS_le : |S_seq k (gridPoint (h k) α)| ≤ C_loc * (2 : ℝ) ^ p * ‖y‖ ^ p := by
            refine (hS_loc_bd hxk htk _ (by linarith)).trans ?_
            change C_loc * ‖gridPoint (h k) α‖ ^ p ≤ C_loc * (2 : ℝ) ^ p * ‖y‖ ^ p
            rw [mul_assoc C_loc, ← Real.mul_rpow zero_le_two hyn.le]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (norm_nonneg _) hyα_le hp0.le) hC_loc_nn
          refine (mul_le_mul hS_le hek_le hek0 (by positivity)).trans_eq ?_
          rw [show C_loc * (2 : ℝ) ^ p * ‖y‖ ^ p * (κ * (‖y‖ ^ ((d : ℝ) + s * p))⁻¹) =
            κ * (2 : ℝ) ^ p * C_loc * (‖y‖ ^ p * (‖y‖ ^ ((d : ℝ) + s * p))⁻¹) by ring,
            ← div_eq_mul_inv, ← Real.rpow_sub hyn]
        · exact (mul_le_mul
            (abs_symmPairPLap_le_of_bdd hp1 (fun x ↦ hΨ_le x ht_k) (x_seq k) (gridPoint (h k) α))
            hek_le hek0 (by positivity)).trans_eq (by ring)
    · filter_upwards [compl_mem_ae_iff.mpr
        (measure_singleton (0 : EuclideanSpace ℝ (Fin d)))] with y hy0
      have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let y_k (k : ℕ) := gridPoint (h k) (cubeIndex (h k) y)
      have hy_k_lim : Tendsto y_k atTop (𝓝 y) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (g := fun k ↦ (Real.sqrt d / 2) * h k) (fun _ ↦ norm_nonneg _)
          (fun k ↦ by
            rw [norm_sub_rev]
            exact norm_sub_gridPoint_le_of_mem_gridCube (mem_gridCube_cubeIndex (hadm k).1.1 y))
          (by simpa using hh_zero.const_mul (Real.sqrt d / 2))
      have hev_ge : ∀ᶠ k in atTop, ¬ ‖y_k k‖ < r k := by
        filter_upwards [(hy_k_lim.norm).eventually (lt_mem_nhds (half_lt_self hyn)),
          hr_zero.eventually (gt_mem_nhds (half_pos hyn))] with k hyk_gt hrk_lt
        exact not_lt.mpr (hrk_lt.trans hyk_gt).le
      have hΨ_at {v_k : ℕ → EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d)}
          (hv : Tendsto v_k atTop (𝓝 v)) :
          Tendsto (fun k ↦ Ψ (v_k k, t_seq k)) atTop (𝓝 (Ψ (v, t₀))) :=
        (hΨ_cont.continuousWithinAt ⟨mem_univ _, ht₀_Icc⟩).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hv.prodMk_nhds ht_lim,
            Eventually.of_forall fun k ↦ ⟨mem_univ _, (hadm k).2.2.2.2⟩⟩)
      have hS_lim : Tendsto (fun k ↦ S_seq k (y_k k)) atTop
          (𝓝 (symmPairPLap p (fun x ↦ Ψ (x, t₀)) x₀ y)) :=
        (((continuous_pLaplaceVec hp1).tendsto _).comp
          ((hΨ_at (hx_lim.add hy_k_lim)).sub (hΨ_at hx_lim))).add
          (((continuous_pLaplaceVec hp1).tendsto _).comp
            ((hΨ_at (hx_lim.sub hy_k_lim)).sub (hΨ_at hx_lim)))
      have hK_lim : Tendsto (fun k ↦ extKernel s p (h k) (ω k) (cubeIndex (h k) y) y) atTop
          (𝓝 ((‖y‖ ^ ((d : ℝ) + s * p))⁻¹)) := by
        have hmid_lim : Tendsto (fun k ↦ (‖y_k k‖ ^ ((d : ℝ) + s * p))⁻¹) atTop
            (𝓝 ((‖y‖ ^ ((d : ℝ) + s * p))⁻¹)) :=
          (((Real.continuousAt_rpow_const _ _ (Or.inl hyn.ne')).comp
            continuous_norm.continuousAt).inv₀
            (Real.rpow_pos_of_pos hyn _).ne').tendsto.comp hy_k_lim
        rw [tendsto_iff_norm_sub_tendsto_zero] at hmid_lim ⊢
        exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
          simpa [Real.norm_eq_abs, y_k] using
            abs_extKernel_sub_le s p (h k) (ω k) (cubeIndex (h k) y) y) hmid_lim
      refine (hS_lim.mul hK_lim).congr' ?_
      filter_upwards [hev_ge] with k hk_ge
      dsimp [F_ext, piecewiseExtFun, y_k]
      exact (ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hk_ge).symm
  have htot := (hinner_zero.add hext_lim).const_mul (1 / 2 : ℝ)
  rwa [zero_add] at htot

end MovingPointConsistency

/-! ### Section 4: Smooth Spatial Strictifier and Cutoff Test Function Family -/

section StrictifierAndCutoff

variable {d : ℕ}

/-- Radially symmetric smooth spatial strictifier `‖z‖^4 * unitBump d z + (1 - unitBump d z)`
vanishing only at `0`, strictly positive away from `0`, and bounded in `[0, 1]`. -/
def spatialStrictifier (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖z‖ ^ 4 * unitBump d z + (1 - unitBump d z)

/-- Definitional unfolding of `spatialStrictifier`. -/
theorem spatialStrictifier_def :
    spatialStrictifier (d := d) = fun z ↦ ‖z‖ ^ 4 * unitBump d z + (1 - unitBump d z) := by rfl
/-- Evaluation of `spatialStrictifier`. -/
@[simp, grind =] theorem spatialStrictifier_apply (z : EuclideanSpace ℝ (Fin d)) :
    spatialStrictifier z = ‖z‖ ^ 4 * unitBump d z + (1 - unitBump d z) := by rfl

/-- `spatialStrictifier` vanishes at the origin. -/
theorem spatialStrictifier_zero :
    spatialStrictifier (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [spatialStrictifier_apply,
    (unitBump d).one_of_mem_closedBall (mem_closedBall_self (unitBump d).rIn_pos.le)]

/-- Nonnegativity of `spatialStrictifier`. -/
theorem spatialStrictifier_nonneg (z : EuclideanSpace ℝ (Fin d)) : 0 ≤ spatialStrictifier z :=
  add_nonneg (mul_nonneg (by positivity) (unitBump d).nonneg) (sub_nonneg.mpr (unitBump d).le_one)
/-- Upper bound `spatialStrictifier z ≤ 1`. -/
theorem spatialStrictifier_le_one (z : EuclideanSpace ℝ (Fin d)) : spatialStrictifier z ≤ 1 := by
  rw [spatialStrictifier_apply]; rcases lt_or_ge ‖z‖ 1 with hlt | hge
  · nlinarith [pow_le_one₀ (norm_nonneg z) hlt.le (n := 4), (unitBump d).nonneg (x := z)]
  · simp [(unitBump d).zero_of_le_dist (by rw [unitBump_def, dist_zero_right]; exact hge)]

/-- Strict positivity of `spatialStrictifier` away from `0`. -/
theorem spatialStrictifier_pos_of_ne_zero {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    0 < spatialStrictifier z := by
  rw [spatialStrictifier_apply]; have hz4 : 0 < ‖z‖ ^ 4 := pow_pos (norm_pos_iff.mpr hz) 4
  rcases eq_or_lt_of_le ((unitBump d).nonneg (x := z)) with heq | hpos
  · rw [← heq]; linarith
  · linarith [mul_pos hz4 hpos, (unitBump d).le_one (x := z)]

/-- Smoothness of `spatialStrictifier` of order `n : ℕ∞`. -/
theorem contDiff_spatialStrictifier {n : ℕ∞} : ContDiff ℝ n (spatialStrictifier (d := d)) := by
  have hsq : ContDiff ℝ (n : ℕ∞) (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) :=
    contDiff_id.norm_sq ℝ
  have hnorm4 : ContDiff ℝ (n : ℕ∞) (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 4) := by
    convert hsq.mul hsq using 1; ext z; ring
  exact (hnorm4.mul (unitBump d).contDiff).add (contDiff_const.sub (unitBump d).contDiff)

/-- Smooth spatial cutoff `unitBump d ((2 * R_cut)⁻¹ • z)` equal to `1` on `closedBall 0 R_cut`
and `0` outside `ball 0 (2 * R_cut)`. -/
def cutoffBump (R_cut : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ := unitBump d ((2 * R_cut)⁻¹ • z)
/-- Definitional unfolding of `cutoffBump`. -/
theorem cutoffBump_def (R_cut : ℝ) :
    cutoffBump (d := d) R_cut = fun z ↦ unitBump d ((2 * R_cut)⁻¹ • z) := by rfl
/-- Evaluation of `cutoffBump`. -/
@[simp, grind =] theorem cutoffBump_apply (R_cut : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    cutoffBump R_cut z = unitBump d ((2 * R_cut)⁻¹ • z) := by rfl
/-- Nonnegativity of `cutoffBump`. -/
theorem cutoffBump_nonneg (R_cut : ℝ) (z : EuclideanSpace ℝ (Fin d)) : 0 ≤ cutoffBump R_cut z :=
  (unitBump d).nonneg
/-- Upper bound `cutoffBump R_cut z ≤ 1`. -/
theorem cutoffBump_le_one (R_cut : ℝ) (z : EuclideanSpace ℝ (Fin d)) : cutoffBump R_cut z ≤ 1 :=
  (unitBump d).le_one

/-- `cutoffBump R_cut` equals `1` on `closedBall 0 R_cut` for `0 < R_cut`. -/
theorem cutoffBump_eq_one_of_mem_closedBall {R_cut : ℝ} (hR : 0 < R_cut)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ Metric.closedBall 0 R_cut) :
    cutoffBump R_cut z = 1 := by
  apply (unitBump d).one_of_mem_closedBall
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (by positivity))]
  have hm := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz)
    (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * R_cut))
  have heq : (2 * R_cut)⁻¹ * R_cut = 1 / 2 := by field_simp [hR.ne']
  rw [unitBump_def]; linarith

/-- `cutoffBump R_cut` vanishes when `2 * R_cut ≤ ‖z‖` for `0 < R_cut`. -/
theorem cutoffBump_eq_zero_of_le_norm {R_cut : ℝ} (hR : 0 < R_cut)
    {z : EuclideanSpace ℝ (Fin d)} (hz : 2 * R_cut ≤ ‖z‖) : cutoffBump R_cut z = 0 := by
  apply (unitBump d).zero_of_le_dist
  rw [unitBump_def, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (by positivity))]
  have hm := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * R_cut))
  linarith [inv_mul_cancel₀ (by positivity : (2 * R_cut : ℝ) ≠ 0)]

/-- Smoothness of `cutoffBump R_cut` of order `n : ℕ∞`. -/
theorem contDiff_cutoffBump {n : ℕ∞} (R_cut : ℝ) : ContDiff ℝ n (cutoffBump (d := d) R_cut) :=
  (unitBump d).contDiff.comp (contDiff_id.const_smul (2 * R_cut)⁻¹)

/-- Perturbed cutoff-strictifier viscosity test function localizing global-in-space maxima on
`ℝ^d × [0, T]` under local uniform convergence. -/
def viscTestStrictifier (x₀ : EuclideanSpace ℝ (Fin d)) (t₀ δ M_tot R_cut : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) (q : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  φ q - δ * spatialStrictifier (q.1 - x₀) - δ * (q.2 - t₀) ^ 2 -
    M_tot * (1 - cutoffBump R_cut (q.1 - x₀))
/-- Definitional unfolding of `viscTestStrictifier`. -/
theorem viscTestStrictifier_def (x₀ : EuclideanSpace ℝ (Fin d)) (t₀ δ M_tot R_cut : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) :
    viscTestStrictifier x₀ t₀ δ M_tot R_cut φ = fun q ↦
      φ q - δ * spatialStrictifier (q.1 - x₀) - δ * (q.2 - t₀) ^ 2 -
        M_tot * (1 - cutoffBump R_cut (q.1 - x₀)) := by rfl
/-- Evaluation of `viscTestStrictifier`. -/
@[simp, grind =] theorem viscTestStrictifier_apply (x₀ : EuclideanSpace ℝ (Fin d))
    (t₀ δ M_tot R_cut : ℝ) (φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin d) × ℝ) :
    viscTestStrictifier x₀ t₀ δ M_tot R_cut φ q =
      φ q - δ * spatialStrictifier (q.1 - x₀) - δ * (q.2 - t₀) ^ 2 -
        M_tot * (1 - cutoffBump R_cut (q.1 - x₀)) := by rfl

private def strictifierPert (x₀ : EuclideanSpace ℝ (Fin d)) (t₀ δ M_tot R_cut : ℝ)
    (q : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  δ * spatialStrictifier (q.1 - x₀) + δ * (q.2 - t₀) ^ 2 +
    M_tot * (1 - cutoffBump R_cut (q.1 - x₀))
private lemma viscTestStrictifier_eq_sub (x₀ : EuclideanSpace ℝ (Fin d))
    (t₀ δ M_tot R_cut : ℝ) (φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) :
    viscTestStrictifier x₀ t₀ δ M_tot R_cut φ = φ - strictifierPert x₀ t₀ δ M_tot R_cut := by
  ext q; dsimp [viscTestStrictifier, strictifierPert]; ring
private lemma contDiff_strictifierPert (x₀ : EuclideanSpace ℝ (Fin d)) (t₀ δ M_tot R_cut : ℝ)
    {n : ℕ∞} : ContDiff ℝ n (strictifierPert x₀ t₀ δ M_tot R_cut) :=
  (((contDiff_const.mul (contDiff_spatialStrictifier.comp
      (contDiff_fst.sub contDiff_const))).add
    (contDiff_const.mul ((contDiff_snd.sub contDiff_const).pow 2))).add
    (contDiff_const.mul (contDiff_const.sub
      ((contDiff_cutoffBump R_cut).comp (contDiff_fst.sub contDiff_const)))))
private lemma isBoundedContDiffOn_of_contDiff_subset_compact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} {Ω K : Set E} (hK : IsCompact K) (hsub : Ω ⊆ K)
    {ψ : E → ℝ} (hψ : ContDiff ℝ (k : ℕ∞) ψ) : IsBoundedContDiffOn k Ω ψ :=
  isBoundedContDiffOn_iff.mpr ⟨hψ.contDiffOn, fun j hj ↦
    ((hK.image ((hψ.continuous_iteratedFDeriv (by exact_mod_cast hj)).norm)).bddAbove).mono
      (Set.image_mono hsub)⟩

/-- Local `C_b^4` regularity of `viscTestStrictifier` on `ball x₀ R ×ˢ Ioo (t₀ - R) (t₀ + R)`. -/
theorem isBoundedContDiffOn_viscTestStrictifier (x₀ : EuclideanSpace ℝ (Fin d))
    (t₀ R δ M_tot R_cut : ℝ) {φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R ×ˢ Set.Ioo (t₀ - R) (t₀ + R)) φ) :
    IsBoundedContDiffOn 4 (Metric.ball x₀ R ×ˢ Set.Ioo (t₀ - R) (t₀ + R))
      (viscTestStrictifier x₀ t₀ δ M_tot R_cut φ) := by
  rw [viscTestStrictifier_eq_sub]
  exact hφ.sub (isOpen_ball.prod isOpen_Ioo) (isBoundedContDiffOn_of_contDiff_subset_compact
    ((isCompact_closedBall x₀ R).prod isCompact_Icc)
    (Set.prod_mono Metric.ball_subset_closedBall Ioo_subset_Icc_self)
    (contDiff_strictifierPert x₀ t₀ δ M_tot R_cut (n := 4)))

/-- Global slab continuity of `viscTestStrictifier` on `univ ×ˢ Icc 0 T`. -/
theorem continuousOn_viscTestStrictifier (x₀ : EuclideanSpace ℝ (Fin d))
    (t₀ T δ M_tot R_cut : ℝ) {φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.univ ×ˢ Set.Icc (0 : ℝ) T)) :
    ContinuousOn (viscTestStrictifier x₀ t₀ δ M_tot R_cut φ) (Set.univ ×ˢ Set.Icc (0 : ℝ) T) := by
  rw [viscTestStrictifier_eq_sub]
  exact hφ.sub (contDiff_strictifierPert x₀ t₀ δ M_tot R_cut (n := 0)).continuous.continuousOn

/-- Uniform boundedness of `|viscTestStrictifier|` on `univ ×ˢ Icc 0 T`. -/
theorem bddAbove_viscTestStrictifier (x₀ : EuclideanSpace ℝ (Fin d))
    (t₀ T δ M_tot R_cut : ℝ) {φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hφ : BddAbove ((fun q ↦ |φ q|) '' (Set.univ ×ˢ Set.Icc (0 : ℝ) T))) :
    BddAbove ((fun q ↦ |viscTestStrictifier x₀ t₀ δ M_tot R_cut φ q|) ''
      (Set.univ ×ˢ Set.Icc (0 : ℝ) T)) := by
  obtain ⟨M, hM⟩ := hφ; refine ⟨M + |δ| + |δ| * (|T| + |t₀|) ^ 2 + |M_tot|, ?_⟩
  rintro _ ⟨q, hq, rfl⟩; dsimp only
  have h1 : |δ * spatialStrictifier (q.1 - x₀)| ≤ |δ| := by
    rw [abs_mul, abs_of_nonneg (spatialStrictifier_nonneg _)]
    exact mul_le_of_le_one_right (abs_nonneg δ) (spatialStrictifier_le_one _)
  have ht_le : |q.2 - t₀| ≤ |T| + |t₀| := (abs_sub _ _).trans
    (add_le_add (by rw [abs_of_nonneg hq.2.1]; exact hq.2.2.trans (le_abs_self T)) le_rfl)
  have h2 : |δ * (q.2 - t₀) ^ 2| ≤ |δ| * (|T| + |t₀|) ^ 2 := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht_le 2) (abs_nonneg δ)
  have h3 : |M_tot * (1 - cutoffBump R_cut (q.1 - x₀))| ≤ |M_tot| := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (cutoffBump_le_one _ _))]
    exact mul_le_of_le_one_right (abs_nonneg M_tot)
      (by linarith [cutoffBump_nonneg R_cut (q.1 - x₀)])
  have hp_bd : |strictifierPert x₀ t₀ δ M_tot R_cut q| ≤
      |δ| + |δ| * (|T| + |t₀|) ^ 2 + |M_tot| :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
  rw [viscTestStrictifier_eq_sub, Pi.sub_apply]
  exact (abs_sub _ _).trans ((add_le_add (hM ⟨q, hq, rfl⟩) hp_bd).trans_eq (by ring))

/-- Center evaluation: `viscTestStrictifier` equals `φ` at `(x₀, t₀)` when `0 < R_cut`. -/
theorem viscTestStrictifier_eval_center (x₀ : EuclideanSpace ℝ (Fin d))
    (t₀ δ M_tot : ℝ) {R_cut : ℝ} (hR_cut : 0 < R_cut) (φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) :
    viscTestStrictifier x₀ t₀ δ M_tot R_cut φ (x₀, t₀) = φ (x₀, t₀) := by
  have hc0 := cutoffBump_eq_one_of_mem_closedBall (d := d) hR_cut (mem_closedBall_self hR_cut.le)
  rw [viscTestStrictifier_apply]; dsimp only
  rw [sub_self, sub_self, spatialStrictifier_zero, hc0]; ring

/-- Time derivative at the center `(x₀, t₀)` is unchanged by `viscTestStrictifier`. -/
theorem deriv_viscTestStrictifier_center (x₀ : EuclideanSpace ℝ (Fin d))
    {t₀ R : ℝ} (hR : 0 < R) (δ M_tot : ℝ) {R_cut : ℝ} (hR_cut : 0 < R_cut)
    {φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R ×ˢ Set.Ioo (t₀ - R) (t₀ + R)) φ) :
    deriv (fun t ↦ viscTestStrictifier x₀ t₀ δ M_tot R_cut φ (x₀, t)) t₀ =
      deriv (fun t ↦ φ (x₀, t)) t₀ := by
  have hc0 := cutoffBump_eq_one_of_mem_closedBall (d := d) hR_cut (mem_closedBall_self hR_cut.le)
  have hfun : (fun t ↦ viscTestStrictifier x₀ t₀ δ M_tot R_cut φ (x₀, t)) =
      fun t ↦ φ (x₀, t) - δ * (t - t₀) ^ 2 := by
    ext t; rw [viscTestStrictifier_apply]; dsimp only
    rw [sub_self, spatialStrictifier_zero, hc0]; ring
  have hxt₀ : (x₀, t₀) ∈ Metric.ball x₀ R ×ˢ Set.Ioo (t₀ - R) (t₀ + R) :=
    ⟨mem_ball_self hR, by linarith, by linarith⟩
  have hdiff_t : DifferentiableAt ℝ (fun t ↦ φ (x₀, t)) t₀ :=
    ((hφ.contDiffOn.contDiffAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds hxt₀)).differentiableAt
      (by norm_num)).comp t₀ ((differentiableAt_const x₀).prodMk differentiableAt_id)
  have hsq : HasDerivAt (fun t : ℝ ↦ δ * (t - t₀) ^ 2) 0 t₀ := by
    simpa using (((hasDerivAt_id t₀).sub_const t₀).pow 2).const_mul δ
  have hhas : HasDerivAt (fun t ↦ φ (x₀, t) - δ * (t - t₀) ^ 2)
      (deriv (fun t ↦ φ (x₀, t)) t₀ - 0) t₀ := hdiff_t.hasDerivAt.sub hsq
  rw [hfun, hhas.deriv, sub_zero]

/-- Nonlocal limit as `δ_m → 0` and `R_cut_m → ∞`: `posFracPLaplacianPV` of the `t₀`-slice of
`viscTestStrictifier` at `x₀` converges to `posFracPLaplacianPV s p (fun x ↦ φ (x, t₀)) x₀`. -/
theorem tendsto_posFracPLaplacianPV_viscTestStrictifier (hd : 1 ≤ d) {s p T R : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 ≤ p) (hR : 0 < R)
    {x₀ : EuclideanSpace ℝ (Fin d)} {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) T)
    (M_tot : ℝ) {φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hφ_cd : IsBoundedContDiffOn 4 (Metric.ball x₀ R ×ˢ Set.Ioo (t₀ - R) (t₀ + R)) φ)
    (hφ_cont : ContinuousOn φ (Set.univ ×ˢ Set.Icc (0 : ℝ) T))
    (hφ_bdd : BddAbove ((fun q ↦ |φ q|) '' (Set.univ ×ˢ Set.Icc (0 : ℝ) T)))
    {δ R_cut : ℕ → ℝ} (hδ : ∀ m, δ m ∈ Set.Icc (0 : ℝ) 1) (hR_cut : ∀ m, R ≤ R_cut m)
    (hδ_zero : Tendsto δ atTop (𝓝 0)) (hR_cut_top : Tendsto R_cut atTop atTop) :
    Tendsto (fun m ↦ posFracPLaplacianPV s p
        (fun x ↦ viscTestStrictifier x₀ t₀ (δ m) M_tot (R_cut m) φ (x, t₀)) x₀)
      atTop (𝓝 (posFracPLaplacianPV s p (fun x ↦ φ (x, t₀)) x₀)) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) T := ⟨ht₀.1.le, ht₀.2.le⟩
  let B := Metric.ball x₀ R; let φ₀ := fun x ↦ φ (x, t₀)
  let str₀ := fun x ↦ spatialStrictifier (x - x₀)
  let ψ (m : ℕ) := fun x ↦ viscTestStrictifier x₀ t₀ (δ m) M_tot (R_cut m) φ (x, t₀)
  obtain ⟨M₀, hM₀⟩ := hφ_bdd; let M_all : ℝ := max 0 M₀ + 1 + |M_tot|
  have hφ₀_le (x : EuclideanSpace ℝ (Fin d)) : |φ₀ x| ≤ max 0 M₀ :=
    (hM₀ ⟨(x, t₀), ⟨mem_univ x, ht₀_Icc⟩, rfl⟩).trans (le_max_right _ _)
  have hψ_le (m : ℕ) (x : EuclideanSpace ℝ (Fin d)) : |ψ m x| ≤ M_all := by
    have h1 : |δ m * str₀ x| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (hδ m).1, abs_of_nonneg (spatialStrictifier_nonneg _)]
      exact (mul_le_of_le_one_right (hδ m).1 (spatialStrictifier_le_one _)).trans (hδ m).2
    have h2 : |M_tot * (1 - cutoffBump (R_cut m) (x - x₀))| ≤ |M_tot| := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (cutoffBump_le_one _ _))]
      exact mul_le_of_le_one_right (abs_nonneg M_tot)
        (by linarith [cutoffBump_nonneg (R_cut m) (x - x₀)])
    have heq : ψ m x = φ₀ x - δ m * str₀ x - M_tot * (1 - cutoffBump (R_cut m) (x - x₀)) := by
      dsimp [ψ, φ₀, str₀]; rw [viscTestStrictifier_apply]; dsimp only; ring
    rw [heq]
    linarith [abs_sub (φ₀ x - δ m * str₀ x) (M_tot * (1 - cutoffBump (R_cut m) (x - x₀))),
      abs_sub (φ₀ x) (δ m * str₀ x), hφ₀_le x]
  have hφ₀_cd : IsBoundedContDiffOn 2 B φ₀ :=
    (isBoundedContDiffOn_spatial_slice hR hφ_cd).of_le (by norm_num : 2 ≤ 4)
  have hφ₀_cont : Continuous φ₀ :=
    hφ_cont.comp_continuous (continuous_id.prodMk continuous_const) fun x ↦ ⟨mem_univ x, ht₀_Icc⟩
  have hstr₀_cd : IsBoundedContDiffOn 2 B str₀ :=
    isBoundedContDiffOn_of_contDiff_subset_compact (isCompact_closedBall x₀ R)
      Metric.ball_subset_closedBall
      (contDiff_spatialStrictifier (n := 2).comp (contDiff_id.sub contDiff_const))
  have hψ_cd (m : ℕ) : IsBoundedContDiffOn 2 B (ψ m) :=
    (isBoundedContDiffOn_spatial_slice hR
      (isBoundedContDiffOn_viscTestStrictifier x₀ t₀ R (δ m) M_tot (R_cut m) hφ_cd)).of_le
      (by norm_num : 2 ≤ 4)
  have hψ_cont (m : ℕ) : Continuous (ψ m) :=
    (continuousOn_viscTestStrictifier x₀ t₀ T (δ m) M_tot (R_cut m) hφ_cont).comp_continuous
      (continuous_id.prodMk continuous_const) fun x ↦ ⟨mem_univ x, ht₀_Icc⟩
  have hsup_le (m : ℕ) {j : ℕ} (hj : j ≤ 2) :
      iteratedFDerivSupNorm j B (ψ m) ≤
        iteratedFDerivSupNorm j B φ₀ + iteratedFDerivSupNorm j B str₀ := by
    rw [iteratedFDerivSupNorm_def]
    refine csSup_le ((Metric.nonempty_ball.mpr hR).image _) ?_
    rintro _ ⟨z, hz, rfl⟩; dsimp only
    have heq_B : Set.EqOn (ψ m) (φ₀ - δ m • str₀) B := fun w hw ↦ by
      have hc1 := cutoffBump_eq_one_of_mem_closedBall (hR.trans_le (hR_cut m))
        (mem_closedBall_zero_iff.mpr ((dist_eq_norm w x₀ ▸ mem_ball.mp hw).le.trans (hR_cut m)))
      change viscTestStrictifier x₀ t₀ (δ m) M_tot (R_cut m) φ (w, t₀) = φ₀ w - δ m * str₀ w
      rw [viscTestStrictifier_apply]; dsimp only [φ₀, str₀]; rw [hc1]; ring
    have hcd1 : ContDiffAt ℝ j φ₀ z :=
      (hφ₀_cd.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by exact_mod_cast hj)
    have hcd2 : ContDiffAt ℝ j str₀ z :=
      (hstr₀_cd.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by exact_mod_cast hj)
    have hcd2' : ContDiffAt ℝ j (δ m • str₀) z := hcd2.const_smul (δ m)
    have heq_f := ((Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) heq_B).iteratedFDeriv
      ℝ j).self_of_nhds
    rw [heq_f, iteratedFDeriv_sub_apply hcd1 hcd2', iteratedFDeriv_const_smul_apply hcd2]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hδ m).1]
    exact add_le_add (norm_iteratedFDeriv_le_iteratedFDerivSupNorm hφ₀_cd hj hz)
      ((mul_le_of_le_one_left (norm_nonneg _) (hδ m).2).trans
        (norm_iteratedFDeriv_le_iteratedFDerivSupNorm hstr₀_cd hj hz))
  obtain ⟨-, hpv_φ₀⟩ := negFracPLaplacianPV_eq_half_integral_symmPairPLap hd hs₀ hs₁ hp hR
    hφ₀_cd hφ₀_cont ⟨max 0 M₀, by rintro _ ⟨x, _, rfl⟩; exact hφ₀_le x⟩
  have hpv_ψ (m : ℕ) := (negFracPLaplacianPV_eq_half_integral_symmPairPLap hd hs₀ hs₁ hp hR
    (hψ_cd m) (hψ_cont m) ⟨M_all, by rintro _ ⟨x, _, rfl⟩; exact hψ_le m x⟩).2
  change Tendsto (fun m ↦ posFracPLaplacianPV s p (ψ m) x₀) atTop
    (𝓝 (posFracPLaplacianPV s p φ₀ x₀))
  simp_rw [posFracPLaplacianPV_def, hpv_ψ, hpv_φ₀]
  refine (Tendsto.const_mul (1 / 2) ?_).neg
  let M1 := iteratedFDerivSupNorm 1 B φ₀ + iteratedFDerivSupNorm 1 B str₀
  let M2 := iteratedFDerivSupNorm 2 B φ₀ + iteratedFDerivSupNorm 2 B str₀
  let C_in := (p - 1) * M1 ^ (p - 2) * M2; let C_out := 2 * (2 * M_all) ^ (p - 1)
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (symmMajorant d s p (R / 4) C_in C_out)
    (fun m ↦ ((((continuous_pLaplaceVec hp1).comp
      (((hψ_cont m).comp (continuous_const.add continuous_id)).sub continuous_const)).add
      ((continuous_pLaplaceVec hp1).comp
        (((hψ_cont m).comp (continuous_const.sub continuous_id)).sub
          continuous_const))).measurable.mul
      (measurable_norm.pow_const _).inv).aestronglyMeasurable)
    (integrable_symmMajorant hd hs₀ hs₁ hp0 (by positivity) C_in C_out) (fun m ↦ ?_) ?_
  · have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
      Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
    filter_upwards [compl_mem_ae_iff.mpr
      (measure_singleton (0 : EuclideanSpace ℝ (Fin d)))] with y hy0
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hyn.le _))]
    dsimp [symmMajorant]; split_ifs with hlt
    · have hbd := abs_symmPairPLap_le_of_isBoundedContDiffOn hp hR (hψ_cd m)
        (by linarith : ‖y‖ < R / 2)
      have hc_le : (p - 1) * iteratedFDerivSupNorm 1 B (ψ m) ^ (p - 2) *
          iteratedFDerivSupNorm 2 B (ψ m) ≤ C_in :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (iteratedFDerivSupNorm_nonneg 1 B _)
            (hsup_le m (by norm_num)) (sub_nonneg.mpr hp)) (by linarith))
          (hsup_le m le_rfl) (iteratedFDerivSupNorm_nonneg 2 B _)
          (mul_nonneg (by linarith) (Real.rpow_nonneg
            (add_nonneg (iteratedFDerivSupNorm_nonneg 1 B _)
              (iteratedFDerivSupNorm_nonneg 1 B _)) _))
      refine (mul_le_mul_of_nonneg_right
        (hbd.trans (mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg hyn.le p)))
        (inv_nonneg.mpr (Real.rpow_nonneg hyn.le _))).trans_eq ?_
      rw [mul_assoc, ← div_eq_mul_inv, ← Real.rpow_sub hyn]
    · exact mul_le_mul_of_nonneg_right (abs_symmPairPLap_le_of_bdd hp1 (hψ_le m) x₀ y)
        (inv_nonneg.mpr (Real.rpow_nonneg hyn.le _))
  · refine ae_of_all _ fun y ↦ ?_
    have hψ_pt (v : EuclideanSpace ℝ (Fin d)) :
        Tendsto (fun m ↦ ψ m (x₀ + v)) atTop (𝓝 (φ₀ (x₀ + v))) := by
      have hlim0 : Tendsto (fun m ↦ φ₀ (x₀ + v) - δ m * spatialStrictifier v) atTop
          (𝓝 (φ₀ (x₀ + v))) := by
        simpa using tendsto_const_nhds.sub (hδ_zero.mul_const (spatialStrictifier v))
      refine hlim0.congr' ?_
      filter_upwards [hR_cut_top.eventually (Filter.eventually_ge_atTop ‖v‖)] with m hvm
      have hc1 := cutoffBump_eq_one_of_mem_closedBall (hR.trans_le (hR_cut m))
        (mem_closedBall_zero_iff.mpr hvm)
      dsimp [ψ, φ₀]; rw [viscTestStrictifier_apply]; dsimp only
      rw [add_sub_cancel_left, sub_self, hc1]; ring
    have h0 : Tendsto (fun m ↦ ψ m x₀) atTop (𝓝 (φ₀ x₀)) := by simpa using hψ_pt 0
    have hneg : Tendsto (fun m ↦ ψ m (x₀ - y)) atTop (𝓝 (φ₀ (x₀ - y))) := by
      simpa [sub_eq_add_neg] using hψ_pt (-y)
    have h1 := ((continuous_pLaplaceVec hp1).tendsto _).comp ((hψ_pt y).sub h0)
    have h2 := ((continuous_pLaplaceVec hp1).tendsto _).comp (hneg.sub h0)
    exact (h1.add h2).mul_const _

end StrictifierAndCutoff

end Papers.arxiv_2303_02502
end
end
