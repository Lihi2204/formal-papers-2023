module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian J. Eckhardt, Patrick Kappl, Anna
   Kauch, Karsten Held, "A functional-analysis derivation of the parquet equation",
   arXiv:2305.16050 (v2), https://arxiv.org/abs/2305.16050, DOI:
   https://doi.org/10.21468/SciPostPhys.15.5.203. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2305_16050.Defs
public import Papers.arxiv_2305_16050.SecondLegendre
public import Papers.arxiv_2305_16050.Parquet
public import Papers.arxiv_2305_16050.Phi4Integral
public import Papers.arxiv_2305_16050.GaussianModel
public import Papers.arxiv_2305_16050.CoupledSmoothness
public import Papers.arxiv_2305_16050.PerturbativeDressedG4
public import Papers.arxiv_2305_16050.CoupledLegendre
public import Papers.arxiv_2305_16050.PerturbativeParquet

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Papers.arxiv_2305_16050.PerturbativeGreens
import Papers.arxiv_2305_16050.PerturbativeW
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef

/-!
# Perturbative Verification of the Bethe–Salpeter and Parquet Equations

Concrete second-order coupling (`ε`) verification of the Bethe–Salpeter equation (`Fig. 16`,
`Fig. 12`) and parquet equation (`Fig. 17`) for the `C^k`-regularized interacting $\Phi^4$ model
along the fixed-`G₂` implicit curve `ε ↦ coupledInvHatGrad k N V₄ (0, G₂) (ε, (0, G₂))`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2305_16050.coupled_betheSalpeter_near_zero`,
  `Papers.arxiv_2305_16050.coupled_parquetEquation_near_zero`: Bethe–Salpeter and parquet
  equations evaluated at fixed `(0, G₂)` along the implicit curve for small `ε`.
* `Papers.arxiv_2305_16050.paramG4_fixed_G2_zero`,
  `Papers.arxiv_2305_16050.contDiffAt_paramG4_fixed_G2_zero`,
  `Papers.arxiv_2305_16050.deriv_coupling_paramG4_fixed_G2_zero`,
  `Papers.arxiv_2305_16050.fig16_g4_contract_partial2_partial2_zero`,
  `Papers.arxiv_2305_16050.half_deriv2_coupling_paramG4_fixed_G2_zero`,
  `Papers.arxiv_2305_16050.deriv2_coupling_paramG4_fixed_G2_zero`,
  `Papers.arxiv_2305_16050.deriv2_coupling_paramG4_fixed_G2_eq_dressed_zero`: fixed-`G₂`
  expansion of `G₄` through `O(V₄²)` matching `s + t + u` (`Fig. 12`, `Fig. 16`).
* `Papers.arxiv_2305_16050.parquet_first_order_consistency_zero`,
  `Papers.arxiv_2305_16050.half_deriv2_coupling_partial1_four_Lambda2IntCoupled_zero`,
  `Papers.arxiv_2305_16050.deriv2_coupling_partial1_four_Lambda2IntCoupled_zero`: first-order
  consistency (`Fig. 17`) and vanishing of `O(V₄²)` 2PI contributions in `∂₁⁴ Λ₂^{int}`.

## Source correspondence

Formalizes the second-order Bethe–Salpeter and parquet checks (`Fig. 12`, `Fig. 16`, `Fig. 17`,
`Paper.tex:955-1018`) in Appendix C (`sec:appendix_concreteExample`) of
`Paper.tex` (arXiv:2305.16050v2).
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2305_16050

/-! ### 1. Matrix Helpers and Coupled Equations Near Zero Coupling -/

section CoupledEquationsNearZero

variable {p : ℕ}

private lemma matrix_posDef_inv_inv {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) :
    A⁻¹⁻¹ = A :=
  Matrix.inv_eq_left_inv (Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'))

private lemma sum4_swap_front2 {α : Type*} [AddCommMonoid α]
    (F : Fin p → Fin p → Fin p → Fin p → α) :
    (∑ i : Fin p, ∑ j : Fin p, ∑ e : Fin p, ∑ f : Fin p, F i j e f) =
      ∑ e : Fin p, ∑ f : Fin p, ∑ i : Fin p, ∑ j : Fin p, F i j e f := by
  calc (∑ i, ∑ j, ∑ e, ∑ f, F i j e f)
      = ∑ i, ∑ e, ∑ j, ∑ f, F i j e f := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ e, ∑ i, ∑ j, ∑ f, F i j e f := Finset.sum_comm
    _ = ∑ e, ∑ i, ∑ f, ∑ j, F i j e f :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ e, ∑ f, ∑ i, ∑ j, F i j e f := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum5_pull_last {α : Type*} [AddCommMonoid α]
    (F : Fin p → Fin p → Fin p → Fin p → Fin p → α) :
    (∑ a₁ : Fin p, ∑ a₂ : Fin p, ∑ a₃ : Fin p, ∑ a₄ : Fin p, ∑ b : Fin p, F a₁ a₂ a₃ a₄ b) =
      ∑ b : Fin p, ∑ a₁ : Fin p, ∑ a₂ : Fin p, ∑ a₃ : Fin p, ∑ a₄ : Fin p, F a₁ a₂ a₃ a₄ b := by
  calc (∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, ∑ b, F a₁ a₂ a₃ a₄ b)
      = ∑ a₁, ∑ a₂, ∑ a₃, ∑ b, ∑ a₄, F a₁ a₂ a₃ a₄ b :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a₁, ∑ a₂, ∑ b, ∑ a₃, ∑ a₄, F a₁ a₂ a₃ a₄ b :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a₁, ∑ b, ∑ a₂, ∑ a₃, ∑ a₄, F a₁ a₂ a₃ a₄ b :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ b, ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, F a₁ a₂ a₃ a₄ b := Finset.sum_comm

private lemma sum5_push_first {α : Type*} [AddCommMonoid α]
    (F : Fin p → Fin p → Fin p → Fin p → Fin p → α) :
    (∑ b : Fin p, ∑ a₁ : Fin p, ∑ a₂ : Fin p, ∑ a₃ : Fin p, ∑ a₄ : Fin p, F b a₁ a₂ a₃ a₄) =
      ∑ a₁ : Fin p, ∑ a₂ : Fin p, ∑ a₃ : Fin p, ∑ a₄ : Fin p, ∑ b : Fin p, F b a₁ a₂ a₃ a₄ :=
  (sum5_pull_last fun a₁ a₂ a₃ a₄ b ↦ F b a₁ a₂ a₃ a₄).symm

private lemma sum8_swap_4_4 {α : Type*} [AddCommMonoid α]
    (F : Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → Fin p → α) :
    (∑ a₁ : Fin p, ∑ a₂ : Fin p, ∑ a₃ : Fin p, ∑ a₄ : Fin p,
        ∑ b₁ : Fin p, ∑ b₂ : Fin p, ∑ b₃ : Fin p, ∑ b₄ : Fin p, F a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄) =
      ∑ b₁ : Fin p, ∑ b₂ : Fin p, ∑ b₃ : Fin p, ∑ b₄ : Fin p,
        ∑ a₁ : Fin p, ∑ a₂ : Fin p, ∑ a₃ : Fin p, ∑ a₄ : Fin p, F a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ := by
  calc (∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, F a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄)
      = ∑ b₁, ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, ∑ b₂, ∑ b₃, ∑ b₄, F a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ :=
        sum5_pull_last fun a₁ a₂ a₃ a₄ b₁ ↦ ∑ b₂, ∑ b₃, ∑ b₄, F a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄
    _ = ∑ b₁, ∑ b₂, ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, ∑ b₃, ∑ b₄, F a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ :=
        Finset.sum_congr rfl fun b₁ _ ↦
          sum5_pull_last fun a₁ a₂ a₃ a₄ b₂ ↦ ∑ b₃, ∑ b₄, F a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄
    _ = ∑ b₁, ∑ b₂, ∑ b₃, ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, ∑ b₄, F a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ :=
        Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦
          sum5_pull_last fun a₁ a₂ a₃ a₄ b₃ ↦ ∑ b₄, F a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄
    _ = ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, F a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ :=
        Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦
          Finset.sum_congr rfl fun b₃ _ ↦ sum5_pull_last fun a₁ a₂ a₃ a₄ b₄ ↦
            F a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄

private lemma matrix_bilin_eq_zero_of_posDef {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef)
    (H : Fin p → Fin p → ℝ)
    (hpair : ∀ i j : Fin p, (∑ e : Fin p, ∑ f : Fin p, A i e * A j f * H e f) = 0)
    (a b : Fin p) : H a b = 0 := by
  have hdelta (x y : Fin p) : (∑ k : Fin p, A⁻¹ x k * A k y) = if x = y then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun
      (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne')) x) y
  have h0 : (∑ e : Fin p, ∑ f : Fin p,
      (∑ i : Fin p, A⁻¹ a i * A i e) * (∑ j : Fin p, A⁻¹ b j * A j f) * H e f) = 0 := by
    have hp : (∑ i : Fin p, ∑ j : Fin p,
        A⁻¹ a i * A⁻¹ b j * ∑ e : Fin p, ∑ f : Fin p, A i e * A j f * H e f) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by rw [hpair i j, mul_zero]
    have h1 : (∑ i : Fin p, ∑ j : Fin p, A⁻¹ a i * A⁻¹ b j *
          ∑ e : Fin p, ∑ f : Fin p, A i e * A j f * H e f) =
        ∑ i : Fin p, ∑ j : Fin p, ∑ e : Fin p, ∑ f : Fin p,
          A⁻¹ a i * A i e * (A⁻¹ b j * A j f) * H e f :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← hp, h1, sum4_swap_front2]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [hdelta] at h0
  rw [Finset.sum_eq_single a (fun _ _ he ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [he.symm])
      (by simp), Finset.sum_eq_single b (fun _ _ hf ↦ by simp [hf.symm]) (by simp)] at h0
  simpa using h0

private lemma coupled_near_zero_setup {k : ℕ} (hk : 4 ≤ k) {N : ℝ} (hN : 0 < N)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {G₂ : SymMat p}
    (hG₂ : (G₂ : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    ∃ r > 0, ∃ η > 0, ∀ ε ∈ Ioo (-η) η,
      let z₀ : ParamSpace p := invHatGrad (phi4FreeEnergy N 0) (posDefNegDomain p) (0, G₂)
      let Wε : ParamSpace p → ℝ := fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)
      let zε : ParamSpace p := coupledInvHatGrad k N V₄ (0, G₂) (ε, (0, G₂))
      (∀ w ∈ Metric.ball z₀ r, (-w.1, w.2) ∈ Metric.ball z₀ r) ∧
      (∀ w ∈ Metric.ball z₀ r, Wε (-w.1, w.2) = Wε w) ∧
      ContDiffOn ℝ 4 Wε (Metric.ball z₀ r) ∧
      (∀ z ∈ Metric.ball z₀ r, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ Wε y h) z h) ∧
      HasSchwinger2Rel Wε (Metric.ball z₀ r) ∧
      zε.1 = 0 ∧
      zε ∈ Metric.ball z₀ r ∧
      paramHatGrad Wε (0, zε.2) = (0, G₂) ∧
      paramG2Matrix Wε (0, zε.2) = (G₂ : Matrix (Fin p) (Fin p) ℝ) ∧
      (∀ a b : Fin p, paramG2 Wε (0, zε.2) a b = (G₂ : Matrix (Fin p) (Fin p) ℝ) a b) ∧
      (Lambda2Int Wε (Metric.ball z₀ r) =ᶠ[𝓝 ((0 : FieldSpace p), G₂)]
        fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)) := by
  have hk2 : 2 ≤ k := by omega
  let y₀ : ParamSpace p := (0, G₂)
  let z₀ : ParamSpace p := invHatGrad (phi4FreeEnergy N 0) (posDefNegDomain p) y₀
  obtain ⟨V', hV'_open, hV'_mem, _, hV'_sol, _, _, _, _, _⟩ :=
    exists_open_nhd_Lambda2IntCoupled hk2 hN V₄ (show (y₀.2 : Matrix (Fin p) (Fin p) ℝ).PosDef
      from hG₂)
  obtain ⟨δ, hδ, r, hr, W', hW'_open, hW'_mem, hsub, hconv, hball_symm, _, _, hW'_bounds,
      _, hW'_int, hW'_v1⟩ := exists_ball_and_nhd_Lambda2IntCoupled_eq hk2 hN V₄ hG₂
  have hcont : Continuous fun ε : ℝ ↦ (ε, y₀) := continuous_id.prodMk continuous_const
  have hnhd : (fun ε : ℝ ↦ (ε, y₀)) ⁻¹' (V' ∩ W') ∈ 𝓝 (0 : ℝ) :=
    (hcont.continuousAt.eventually ((hV'_open.inter hW'_open).mem_nhds ⟨hV'_mem, hW'_mem⟩))
  obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhds_iff.mp hnhd
  refine ⟨r, hr, η, hη_pos, fun ε hε ↦ ?_⟩
  have hq : (ε, y₀) ∈ V' ∩ W' :=
    hη_sub (by simpa [Real.dist_eq, abs_lt] using hε)
  let Wε : ParamSpace p → ℝ := fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)
  let zε : ParamSpace p := coupledInvHatGrad k N V₄ y₀ (ε, y₀)
  have hε_dom : ε ∈ Ioo (-δ) δ := (hW'_bounds (ε, y₀) hq.2).1
  have hzε_ball : zε ∈ Metric.ball z₀ r := (hW'_bounds (ε, y₀) hq.2).2.1
  have hzε_fst : zε.1 = 0 := hW'_v1 (ε, y₀) hq.2 rfl
  have hzε_pair : ((0 : FieldSpace p), zε.2) = zε := Prod.ext hzε_fst.symm rfl
  have hzε2_ball : ((0 : FieldSpace p), zε.2) ∈ Metric.ball z₀ r := by
    rw [hzε_pair]; exact hzε_ball
  have hWε_cd : ContDiffOn ℝ 4 Wε (Metric.ball z₀ r) :=
    ((contDiffOn_phi4CoupledFreeEnergy k N V₄).of_le (by exact_mod_cast hk)).comp
      ((contDiff_const (c := ε)).prodMk contDiff_id).contDiffOn fun _ hw ↦ hsub ⟨hε_dom, hw⟩
  have hSch : HasSchwinger2Rel Wε (Metric.ball z₀ r) := (HasSchwinger2Rel_iff _ _).mpr fun w hw ↦
    (HasSchwinger2Rel_iff _ _).mp (hasSchwinger2Rel_phi4CoupledFreeEnergy hk2 N V₄ ε) w
      (hsub ⟨hε_dom, hw⟩)
  have hWε_at2 : ContDiffAt ℝ 2 Wε (0, zε.2) :=
    (hWε_cd.of_le (by norm_num)).contDiffAt (Metric.isOpen_ball.mem_nhds hzε2_ball)
  have hhat_eq : paramHatGrad Wε (0, zε.2) = y₀ := by
    rw [hzε_pair]
    have hWε_at2' : ContDiffAt ℝ 2 Wε zε := hzε_pair ▸ hWε_at2
    rw [← betaOfAlpha_paramGrad hSch hzε_ball hWε_at2']
    rw [← coupledGradMap_def k N V₄ (ε, zε), hV'_sol (ε, y₀) hq.1, betaOfAlpha_alphaOfBeta]
  have hG2_mat : paramG2Matrix Wε (0, zε.2) = (G₂ : Matrix (Fin p) (Fin p) ℝ) := by
    rw [← paramHatGrad_snd_coe hWε_at2, hhat_eq]
  have hev_int : Lambda2Int Wε (Metric.ball z₀ r) =ᶠ[𝓝 y₀]
      fun y ↦ Lambda2IntCoupled k N V₄ y₀ (ε, y) := by
    have hop : IsOpen ((fun y : ParamSpace p ↦ (ε, y)) ⁻¹' W') :=
      hW'_open.preimage (continuous_const.prodMk continuous_id)
    filter_upwards [hop.mem_nhds hq.2] with y hy
    exact (hW'_int (ε, y) hy).symm
  refine ⟨hball_symm, fun w _ ↦ phi4CoupledFreeEnergy_v1_neg k N V₄ ε w, hWε_cd,
    hconv ε hε_dom, hSch, hzε_fst, hzε_ball, hhat_eq, hG2_mat, fun a b ↦ ?_, hev_int⟩
  rw [← paramG2Matrix_apply, hG2_mat]

/-- Bethe–Salpeter equation evaluated along the fixed-`G₂` implicit curve near `ε = 0` (`4 ≤ k`). -/
theorem coupled_betheSalpeter_near_zero {k : ℕ} (hk : 4 ≤ k) {N : ℝ} (hN : 0 < N)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {G₂ : SymMat p}
    (hG₂ : (G₂ : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    let G₂M : Matrix (Fin p) (Fin p) ℝ := (G₂ : Matrix (Fin p) (Fin p) ℝ)
    ∃ η > 0, ∀ ε ∈ Ioo (-η) η, ∀ a b c d : Fin p,
      let Wε := fun w : ParamSpace p ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)
      let zε := coupledInvHatGrad k N V₄ (0, G₂) (ε, (0, G₂))
      paramG4 Wε zε a b c d =
        4 * ∑ e : Fin p, ∑ f : Fin p, ∑ m : Fin p, ∑ n : Fin p,
          G₂M a e * G₂M b f *
            partial2 (partial2 (fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)) m n)
              e f (0, G₂) * G₂M m c * G₂M n d +
        2 * ∑ e : Fin p, ∑ f : Fin p, ∑ m : Fin p, ∑ n : Fin p,
          paramG4 Wε zε a b e f *
            partial2 (partial2 (fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)) n m)
              e f (0, G₂) * G₂M m c * G₂M n d := by
  intro G₂M
  obtain ⟨r, _, η, hη, hsetup⟩ := coupled_near_zero_setup hk hN V₄ hG₂
  refine ⟨η, hη, fun ε hε a b c d ↦ ?_⟩
  obtain ⟨hball_symm, hW_even, hW_cd, hconv, hSch, hzε_fst, hzε_ball, hhat, hG2M, hG2_entry,
    hev_int⟩ := hsetup ε hε
  let z₀ : ParamSpace p := invHatGrad (phi4FreeEnergy N 0) (posDefNegDomain p) (0, G₂)
  let Wε : ParamSpace p → ℝ := fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)
  let zε : ParamSpace p := coupledInvHatGrad k N V₄ (0, G₂) (ε, (0, G₂))
  have hzε_pair : ((0 : FieldSpace p), zε.2) = zε := Prod.ext hzε_fst.symm rfl
  have hzε2_mem : ((0 : FieldSpace p), zε.2) ∈ Metric.ball z₀ r := by
    rw [hzε_pair]; exact hzε_ball
  have hbse (m n : Fin p) :=
    betheSalpeter_of_even Metric.isOpen_ball (convex_ball z₀ r) hball_symm hW_even hW_cd hconv
      hSch hzε2_mem a b m n
  have hinv_eq : (paramG2Matrix Wε (0, zε.2))⁻¹ = G₂M⁻¹ := congrArg Inv.inv hG2M
  have hcongr (m n e f : Fin p) :
      partial2 (partial2 (Lambda2Int Wε (Metric.ball z₀ r)) m n) e f
        (paramHatGrad Wε (0, zε.2)) =
      partial2 (partial2 (fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)) m n)
        e f (0, G₂) := by
    rw [hhat]
    exact partial2_partial2_congr_of_eventuallyEq hev_int e f m n
  have hmul : ∑ m : Fin p, ∑ n : Fin p,
      (∑ e : Fin p, ∑ f : Fin p,
        paramG4 Wε (0, zε.2) a b e f * (paramG2Matrix Wε (0, zε.2))⁻¹ e m *
          (paramG2Matrix Wε (0, zε.2))⁻¹ f n) * G₂M m c * G₂M n d =
      paramG4 Wε (0, zε.2) a b c d := by
    have hdelta (x y : Fin p) : (∑ k' : Fin p, G₂M⁻¹ x k' * G₂M k' y) = if x = y then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun
        (Matrix.nonsing_inv_mul G₂M (isUnit_iff_ne_zero.mpr hG₂.det_pos.ne')) x) y
    have hstep (m n : Fin p) :
        (∑ e : Fin p, ∑ f : Fin p,
          paramG4 Wε (0, zε.2) a b e f * (paramG2Matrix Wε (0, zε.2))⁻¹ e m *
            (paramG2Matrix Wε (0, zε.2))⁻¹ f n) * G₂M m c * G₂M n d =
        ∑ e : Fin p, ∑ f : Fin p,
          paramG4 Wε (0, zε.2) a b e f * G₂M⁻¹ e m * G₂M⁻¹ f n * G₂M m c * G₂M n d := by
      rw [hinv_eq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_mul]
    simp_rw [hstep]
    have h1 : (∑ m : Fin p, ∑ n : Fin p, ∑ e : Fin p, ∑ f : Fin p,
        paramG4 Wε (0, zε.2) a b e f * G₂M⁻¹ e m * G₂M⁻¹ f n * G₂M m c * G₂M n d) =
        ∑ e : Fin p, ∑ f : Fin p, paramG4 Wε (0, zε.2) a b e f *
          (∑ m : Fin p, G₂M⁻¹ e m * G₂M m c) * (∑ n : Fin p, G₂M⁻¹ f n * G₂M n d) := by
      rw [sum4_swap_front2]
      refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
      have h_rhs : (paramG4 Wε (0, zε.2) a b e f * ∑ m : Fin p, G₂M⁻¹ e m * G₂M m c) *
          (∑ n : Fin p, G₂M⁻¹ f n * G₂M n d) =
          ∑ m : Fin p, ∑ n : Fin p,
            paramG4 Wε (0, zε.2) a b e f * G₂M⁻¹ e m * G₂M⁻¹ f n * G₂M m c * G₂M n d := by
        have hm1 : paramG4 Wε (0, zε.2) a b e f * ∑ m : Fin p, G₂M⁻¹ e m * G₂M m c =
            ∑ m : Fin p, paramG4 Wε (0, zε.2) a b e f * (G₂M⁻¹ e m * G₂M m c) := by
          rw [Finset.mul_sum]
        rw [hm1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ by ring
      exact h_rhs.symm
    rw [h1]
    simp_rw [hdelta]
    rw [Finset.sum_eq_single c (fun e _ he ↦ Finset.sum_eq_zero fun f _ ↦ by simp [he])
        (by simp), Finset.sum_eq_single d (fun f _ hf ↦ by simp [hf]) (by simp)]
    simp
  have hrhs : ∑ m : Fin p, ∑ n : Fin p,
      (4 * ∑ e : Fin p, ∑ f : Fin p, paramG2 Wε (0, zε.2) a e * paramG2 Wε (0, zε.2) b f *
          partial2 (partial2 (Lambda2Int Wε (Metric.ball z₀ r)) m n) e f
            (paramHatGrad Wε (0, zε.2)) +
        2 * ∑ e : Fin p, ∑ f : Fin p, paramG4 Wε (0, zε.2) a b e f *
          partial2 (partial2 (Lambda2Int Wε (Metric.ball z₀ r)) n m) e f
            (paramHatGrad Wε (0, zε.2))) * G₂M m c * G₂M n d =
      4 * ∑ e : Fin p, ∑ f : Fin p, ∑ m : Fin p, ∑ n : Fin p,
        G₂M a e * G₂M b f *
          partial2 (partial2 (fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)) m n)
            e f (0, G₂) * G₂M m c * G₂M n d +
      2 * ∑ e : Fin p, ∑ f : Fin p, ∑ m : Fin p, ∑ n : Fin p,
        paramG4 Wε zε a b e f *
          partial2 (partial2 (fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)) n m)
            e f (0, G₂) * G₂M m c * G₂M n d := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    · have hterm1 (m n : Fin p) :
          (4 * ∑ e : Fin p, ∑ f : Fin p, paramG2 Wε (0, zε.2) a e * paramG2 Wε (0, zε.2) b f *
            partial2 (partial2 (Lambda2Int Wε (Metric.ball z₀ r)) m n) e f
              (paramHatGrad Wε (0, zε.2))) * G₂M m c * G₂M n d =
          4 * ∑ e : Fin p, ∑ f : Fin p,
            G₂M a e * G₂M b f *
              partial2 (partial2 (fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)) m n)
                e f (0, G₂) * G₂M m c * G₂M n d := by
        rw [mul_assoc (4 : ℝ), mul_assoc (4 : ℝ)]
        congr 1
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [hG2_entry a e, hG2_entry b f, hcongr m n e f]
      simp_rw [hterm1, ← Finset.mul_sum]
      rw [sum4_swap_front2]
    · have hterm2 (m n : Fin p) :
          (2 * ∑ e : Fin p, ∑ f : Fin p, paramG4 Wε (0, zε.2) a b e f *
            partial2 (partial2 (Lambda2Int Wε (Metric.ball z₀ r)) n m) e f
              (paramHatGrad Wε (0, zε.2))) * G₂M m c * G₂M n d =
          2 * ∑ e : Fin p, ∑ f : Fin p,
            paramG4 Wε zε a b e f *
              partial2 (partial2 (fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)) n m)
                e f (0, G₂) * G₂M m c * G₂M n d := by
        rw [mul_assoc (2 : ℝ), mul_assoc (2 : ℝ)]
        congr 1
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [hcongr n m e f, hzε_pair]
      simp_rw [hterm2, ← Finset.mul_sum]
      rw [sum4_swap_front2]
  calc paramG4 Wε zε a b c d
      = paramG4 Wε (0, zε.2) a b c d := by rw [hzε_pair]
    _ = ∑ m : Fin p, ∑ n : Fin p,
        (∑ e : Fin p, ∑ f : Fin p,
          paramG4 Wε (0, zε.2) a b e f * (paramG2Matrix Wε (0, zε.2))⁻¹ e m *
            (paramG2Matrix Wε (0, zε.2))⁻¹ f n) * G₂M m c * G₂M n d := hmul.symm
    _ = _ := by
      have hbse' : ∑ m : Fin p, ∑ n : Fin p,
          (∑ e : Fin p, ∑ f : Fin p,
            paramG4 Wε (0, zε.2) a b e f * (paramG2Matrix Wε (0, zε.2))⁻¹ e m *
              (paramG2Matrix Wε (0, zε.2))⁻¹ f n) * G₂M m c * G₂M n d =
          ∑ m : Fin p, ∑ n : Fin p,
            (4 * ∑ e : Fin p, ∑ f : Fin p,
                paramG2 Wε (0, zε.2) a e * paramG2 Wε (0, zε.2) b f *
                  partial2 (partial2 (Lambda2Int Wε (Metric.ball z₀ r)) m n) e f
                    (paramHatGrad Wε (0, zε.2)) +
              2 * ∑ e : Fin p, ∑ f : Fin p,
                paramG4 Wε (0, zε.2) a b e f *
                  partial2 (partial2 (Lambda2Int Wε (Metric.ball z₀ r)) n m) e f
                    (paramHatGrad Wε (0, zε.2))) * G₂M m c * G₂M n d := by
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
        rw [hbse m n]
      exact hbse'.trans hrhs

/-- Parquet equation evaluated along the fixed-`G₂` implicit curve near `ε = 0` (`4 ≤ k`). -/
theorem coupled_parquetEquation_near_zero {k : ℕ} (hk : 4 ≤ k) {N : ℝ} (hN : 0 < N)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {G₂ : SymMat p}
    (hG₂ : (G₂ : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    let G₂M : Matrix (Fin p) (Fin p) ℝ := (G₂ : Matrix (Fin p) (Fin p) ℝ)
    ∃ η > 0, ∀ ε ∈ Ioo (-η) η, ∀ a b c d : Fin p,
      let Wε := fun w : ParamSpace p ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)
      let zε := coupledInvHatGrad k N V₄ (0, G₂) (ε, (0, G₂))
      let L2 := fun y : ParamSpace p ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)
      paramG4 Wε zε a b c d =
        ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
          G₂M a e * G₂M b f *
            partial1 (partial1 (partial1 (partial1 L2 e) f) g) h (0, G₂) *
            G₂M g c * G₂M h d +
        2 * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
          paramG4 Wε zε b d e f * partial2 (partial2 L2 g h) e f (0, G₂) *
            G₂M g a * G₂M h c +
        2 * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
          paramG4 Wε zε a b e f * partial2 (partial2 L2 g h) e f (0, G₂) *
            G₂M g c * G₂M h d +
        2 * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
          paramG4 Wε zε a d e f * partial2 (partial2 L2 g h) e f (0, G₂) *
            G₂M g c * G₂M h b := by
  intro G₂M
  obtain ⟨r, _, η, hη, hsetup⟩ := coupled_near_zero_setup hk hN V₄ hG₂
  refine ⟨η, hη, fun ε hε a b c d ↦ ?_⟩
  obtain ⟨hball_symm, hW_even, hW_cd, hconv, hSch, hzε_fst, hzε_ball, hhat, _, hG2_entry,
    hev_int⟩ := hsetup ε hε
  let z₀ : ParamSpace p := invHatGrad (phi4FreeEnergy N 0) (posDefNegDomain p) (0, G₂)
  let Wε : ParamSpace p → ℝ := fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)
  let zε : ParamSpace p := coupledInvHatGrad k N V₄ (0, G₂) (ε, (0, G₂))
  let L2 : ParamSpace p → ℝ := fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)
  have hzε_pair : ((0 : FieldSpace p), zε.2) = zε := Prod.ext hzε_fst.symm rfl
  have hzε2_mem : ((0 : FieldSpace p), zε.2) ∈ Metric.ball z₀ r := by
    rw [hzε_pair]; exact hzε_ball
  have hpar := parquetEquation Metric.isOpen_ball (convex_ball z₀ r) hball_symm
    ((IsEvenInV1_iff _ _).mpr hW_even) hW_cd hconv hSch hzε2_mem a b c d
  have hG2' (x y : Fin p) : paramG2 Wε (0, zε.2) x y = G₂M x y := hG2_entry x y
  have hcongr1 (e f g h : Fin p) :
      partial1 (partial1 (partial1 (partial1 (Lambda2Int Wε (Metric.ball z₀ r)) e) f) g) h
        (paramHatGrad Wε (0, zε.2)) =
      partial1 (partial1 (partial1 (partial1 L2 e) f) g) h (0, G₂) := by
    rw [hhat]
    exact partial1_four_congr_of_eventuallyEq hev_int e f g h
  have hcongr2 (g h e f : Fin p) :
      partial2 (partial2 (Lambda2Int Wε (Metric.ball z₀ r)) g h) e f
        (paramHatGrad Wε (0, zε.2)) =
      partial2 (partial2 L2 g h) e f (0, G₂) := by
    rw [hhat]
    exact partial2_partial2_congr_of_eventuallyEq hev_int e f g h
  have hpar0 : paramG4 Wε (0, zε.2) a b c d =
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG2 Wε (0, zε.2) a e * paramG2 Wε (0, zε.2) b f *
          partial1 (partial1 (partial1 (partial1 (Lambda2Int Wε (Metric.ball z₀ r)) e) f) g) h
            (paramHatGrad Wε (0, zε.2)) *
          paramG2 Wε (0, zε.2) g c * paramG2 Wε (0, zε.2) h d +
      2 * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG4 Wε (0, zε.2) b d e f *
          partial2 (partial2 (Lambda2Int Wε (Metric.ball z₀ r)) g h) e f
            (paramHatGrad Wε (0, zε.2)) *
          paramG2 Wε (0, zε.2) g a * paramG2 Wε (0, zε.2) h c +
      2 * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG4 Wε (0, zε.2) a b e f *
          partial2 (partial2 (Lambda2Int Wε (Metric.ball z₀ r)) g h) e f
            (paramHatGrad Wε (0, zε.2)) *
          paramG2 Wε (0, zε.2) g c * paramG2 Wε (0, zε.2) h d +
      2 * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG4 Wε (0, zε.2) a d e f *
          partial2 (partial2 (Lambda2Int Wε (Metric.ball z₀ r)) g h) e f
            (paramHatGrad Wε (0, zε.2)) *
          paramG2 Wε (0, zε.2) g c * paramG2 Wε (0, zε.2) h b := hpar
  have hpar' : paramG4 Wε (0, zε.2) a b c d =
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        G₂M a e * G₂M b f *
          partial1 (partial1 (partial1 (partial1 L2 e) f) g) h (0, G₂) *
          G₂M g c * G₂M h d +
      2 * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG4 Wε (0, zε.2) b d e f * partial2 (partial2 L2 g h) e f (0, G₂) *
          G₂M g a * G₂M h c +
      2 * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG4 Wε (0, zε.2) a b e f * partial2 (partial2 L2 g h) e f (0, G₂) *
          G₂M g c * G₂M h d +
      2 * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG4 Wε (0, zε.2) a d e f * partial2 (partial2 L2 g h) e f (0, G₂) *
          G₂M g c * G₂M h b := by
    rw [hpar0]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
    · refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦
        Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
      rw [hG2' a e, hG2' b f, hG2' g c, hG2' h d, hcongr1 e f g h]
    all_goals
      refine congrArg ((2 : ℝ) * ·) ?_
      refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦
        Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
      rw [hcongr2 g h e f, hG2', hG2']
  rwa [hzε_pair] at hpar'

end CoupledEquationsNearZero

/-! ### 2. Fixed-`G₂` Connected `G₄` Expansion and BSE Verification (`2 ≤ k` .. `6 ≤ k`) -/

section FixedG2Expansion

variable {p : ℕ}

private lemma coe_symMat_symm (G₂ : SymMat p) (a b : Fin p) :
    (G₂ : Matrix (Fin p) (Fin p) ℝ) a b = (G₂ : Matrix (Fin p) (Fin p) ℝ) b a :=
  selfAdjoint.coe_apply_comm G₂ a b

private lemma IsSymm4Tensor.swap02 {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (h : IsSymm4Tensor V₄) (a b c d : Fin p) : V₄ c b a d = V₄ a b c d := by
  rw [h.swap01 b c a d, ← h.swap12 b c a d, h.swap01 a b c d]

private lemma IsSymm4Tensor.swap13 {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (h : IsSymm4Tensor V₄) (a b c d : Fin p) : V₄ a d c b = V₄ a b c d := by
  rw [h.swap12 a c d b, h.swap23 a c b d, h.swap12 a b c d]

private lemma deriv_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    deriv (fun t ↦ ∑ i ∈ s, f i t) x = ∑ i ∈ s, deriv (f i) x :=
  (HasDerivAt.fun_sum fun i hi ↦ (hf i hi).hasDerivAt).deriv

private lemma deriv_sum4 {f : Fin p → Fin p → Fin p → Fin p → ℝ → ℝ} {x : ℝ}
    (hf : ∀ e f' g h, DifferentiableAt ℝ (f e f' g h) x) :
    deriv (fun t ↦ ∑ e : Fin p, ∑ f' : Fin p, ∑ g : Fin p, ∑ h : Fin p, f e f' g h t) x =
      ∑ e : Fin p, ∑ f' : Fin p, ∑ g : Fin p, ∑ h : Fin p, deriv (f e f' g h) x := by
  rw [deriv_sum Finset.univ fun e _ ↦ DifferentiableAt.fun_sum fun f' _ ↦
    DifferentiableAt.fun_sum fun g _ ↦ DifferentiableAt.fun_sum fun h _ ↦ hf e f' g h]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [deriv_sum Finset.univ fun f' _ ↦ DifferentiableAt.fun_sum fun g _ ↦
    DifferentiableAt.fun_sum fun h _ ↦ hf e f' g h]
  refine Finset.sum_congr rfl fun f' _ ↦ ?_
  rw [deriv_sum Finset.univ fun g _ ↦ DifferentiableAt.fun_sum fun h _ ↦ hf e f' g h]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  exact deriv_sum Finset.univ fun h _ ↦ hf e f' g h

private lemma contDiffAt_deriv {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 1 (deriv f) x := by
  have hfd := (hf.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  exact hfd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma deriv2_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) :
    deriv (fun t ↦ deriv (fun ε ↦ ∑ i ∈ s, f i ε) t) x =
      ∑ i ∈ s, deriv (fun t ↦ deriv (f i) t) x := by
  have hev_diff : ∀ᶠ t in 𝓝 x, ∀ i ∈ s, DifferentiableAt ℝ (f i) t := by
    rw [Filter.eventually_all_finset s]
    intro i hi
    exact (((hf i hi).of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono fun _ h ↦
      h.differentiableAt one_ne_zero
  have hev : (fun t ↦ deriv (fun ε ↦ ∑ i ∈ s, f i ε) t) =ᶠ[𝓝 x]
      fun t ↦ ∑ i ∈ s, deriv (f i) t :=
    hev_diff.mono fun t ht ↦ deriv_sum s ht
  rw [hev.deriv_eq]
  exact deriv_sum s fun i hi ↦ (contDiffAt_deriv (hf i hi)).differentiableAt one_ne_zero

private lemma deriv2_sum4 {f : Fin p → Fin p → Fin p → Fin p → ℝ → ℝ} {x : ℝ}
    (hf : ∀ e f' g h, ContDiffAt ℝ 2 (f e f' g h) x) :
    deriv (fun t ↦ deriv (fun ε ↦
        ∑ e : Fin p, ∑ f' : Fin p, ∑ g : Fin p, ∑ h : Fin p, f e f' g h ε) t) x =
      ∑ e : Fin p, ∑ f' : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        deriv (fun t ↦ deriv (f e f' g h) t) x := by
  have hf3 (e f' g : Fin p) : ContDiffAt ℝ 2 (fun ε ↦ ∑ h : Fin p, f e f' g h ε) x :=
    ContDiffAt.sum fun h _ ↦ hf e f' g h
  have hf2 (e f' : Fin p) : ContDiffAt ℝ 2 (fun ε ↦ ∑ g : Fin p, ∑ h : Fin p, f e f' g h ε) x :=
    ContDiffAt.sum fun g _ ↦ hf3 e f' g
  have hf1 (e : Fin p) :
      ContDiffAt ℝ 2 (fun ε ↦ ∑ f' : Fin p, ∑ g : Fin p, ∑ h : Fin p, f e f' g h ε) x :=
    ContDiffAt.sum fun f' _ ↦ hf2 e f'
  rw [deriv2_sum Finset.univ fun e _ ↦ hf1 e]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [deriv2_sum Finset.univ fun f' _ ↦ hf2 e f']
  refine Finset.sum_congr rfl fun f' _ ↦ ?_
  rw [deriv2_sum Finset.univ fun g _ ↦ hf3 e f' g]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  exact deriv2_sum Finset.univ fun h _ ↦ hf e f' g h

private lemma half_deriv2_mul_of_zero_zero {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hg : ContDiffAt ℝ 2 g 0) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    (1 / 2 : ℝ) * deriv (fun s : ℝ ↦ deriv (fun ε : ℝ ↦ f ε * g ε) s) 0 =
      deriv f 0 * deriv g 0 := by
  have hf_ev : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ f s :=
    ((hf.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono fun _ h ↦
      h.differentiableAt one_ne_zero
  have hg_ev : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ g s :=
    ((hg.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono fun _ h ↦
      h.differentiableAt one_ne_zero
  have hev : (fun s : ℝ ↦ deriv (fun ε : ℝ ↦ f ε * g ε) s) =ᶠ[𝓝 0]
      fun s ↦ deriv f s * g s + f s * deriv g s := by
    filter_upwards [hf_ev, hg_ev] with s hfs hgs
    exact (hfs.hasDerivAt.mul hgs.hasDerivAt).deriv
  have hfd : DifferentiableAt ℝ f 0 := hf.differentiableAt (by norm_num)
  have hgd : DifferentiableAt ℝ g 0 := hg.differentiableAt (by norm_num)
  have hdf : DifferentiableAt ℝ (deriv f) 0 := (contDiffAt_deriv hf).differentiableAt one_ne_zero
  have hdg : DifferentiableAt ℝ (deriv g) 0 := (contDiffAt_deriv hg).differentiableAt one_ne_zero
  have hsum : HasDerivAt (fun s ↦ deriv f s * g s + f s * deriv g s)
      ((deriv (deriv f) 0 * g 0 + deriv f 0 * deriv g 0) +
        (deriv f 0 * deriv g 0 + f 0 * deriv (deriv g) 0)) 0 :=
    (hdf.hasDerivAt.mul hgd.hasDerivAt).add (hfd.hasDerivAt.mul hdg.hasDerivAt)
  rw [hev.deriv_eq, hsum.deriv, hf0, hg0]
  ring

private lemma contDiffAt_partial2_partial2_fixed_G2_zero {k : ℕ} (hk : 2 ≤ k) {N : ℝ}
    (hN : 0 < N) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {G₂ : SymMat p}
    (hG₂ : (G₂ : Matrix (Fin p) (Fin p) ℝ).PosDef) (m n e f : Fin p) :
    ContDiffAt ℝ ((k - 2 : ℕ) : ℕ∞ω)
      (fun ε : ℝ ↦
        partial2 (partial2 (fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)) m n) e f (0, G₂))
      0 := by
  obtain ⟨V', hV'_open, hV'_mem, _, _, _, _, hint_cd, _, _⟩ :=
    exists_open_nhd_Lambda2IntCoupled hk hN V₄ (show (((0 : FieldSpace p), G₂).2 : Matrix
      (Fin p) (Fin p) ℝ).PosDef from hG₂)
  have hL : ContDiffOn ℝ (((k - 2) + 2 : ℕ) : ℕ∞ω) (Lambda2IntCoupled k N V₄ (0, G₂)) V' := by
    rw [Nat.sub_add_cancel hk]
    exact hint_cd
  have hcd := contDiffOn_slice_partial2_partial2 hV'_open hL e f m n
  exact (hcd.contDiffAt (hV'_open.mem_nhds hV'_mem)).comp 0
    (contDiff_id.prodMk contDiff_const).contDiffAt

/-- Vanishing of connected `G₄` at zero coupling along the fixed-`G₂` implicit curve (`2 ≤ k`). -/
theorem paramG4_fixed_G2_zero {k : ℕ} (hk : 2 ≤ k) {N : ℝ} (hN : 0 < N)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {G₂ : SymMat p}
    (hG₂ : (G₂ : Matrix (Fin p) (Fin p) ℝ).PosDef) (a b c d : Fin p) :
    paramG4 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (0, w))
      (coupledInvHatGrad k N V₄ (0, G₂) (0, (0, G₂))) a b c d = 0 := by
  rw [coupledInvHatGrad_apply_self hk hN V₄ (show (((0 : FieldSpace p), G₂).2 : Matrix
    (Fin p) (Fin p) ℝ).PosDef from hG₂)]
  have hz₀ : invHatGrad (phi4FreeEnergy N 0) (posDefNegDomain p) (0, G₂) ∈
      posDefNegDomain p := by
    rw [(paramHatGrad_gaussian_surj hN 0 G₂ hG₂).2, mem_posDefNegDomain_iff]
    simpa [TauCeti.coe_symmetricInv] using hG₂.inv
  rw [show (fun w : ParamSpace p ↦ phi4CoupledFreeEnergy k N V₄ (0, w)) = phi4FreeEnergy N 0
    from funext (phi4CoupledFreeEnergy_zero_coupling k N V₄)]
  exact paramG4_phi4FreeEnergy_gaussian hN hz₀ a b c d

/-- Joint `C^(k - 4)` smoothness at `ε = 0` of `G₄` along the fixed-`G₂` implicit curve
(`4 ≤ k`). -/
theorem contDiffAt_paramG4_fixed_G2_zero {k : ℕ} (hk : 4 ≤ k) {N : ℝ} (hN : 0 < N)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {G₂ : SymMat p}
    (hG₂ : (G₂ : Matrix (Fin p) (Fin p) ℝ).PosDef) (a b c d : Fin p) :
    ContDiffAt ℝ ((k - 4 : ℕ) : ℕ∞ω) (fun ε : ℝ ↦
      paramG4 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w))
        (coupledInvHatGrad k N V₄ (0, G₂) (ε, (0, G₂))) a b c d) 0 := by
  have hk2 : 2 ≤ k := by omega
  obtain ⟨V', hV'_open, hV'_mem, hV'_dom, _, _, hinv_cd, _, _, _⟩ :=
    exists_open_nhd_Lambda2IntCoupled hk2 hN V₄ (show (((0 : FieldSpace p), G₂).2 : Matrix
      (Fin p) (Fin p) ℝ).PosDef from hG₂)
  have hF : ContDiffOn ℝ (((k - 4) + 4 : ℕ) : ℕ∞ω) (phi4CoupledFreeEnergy k N V₄)
      (coupledPosDomain k N V₄) := by
    rw [Nat.sub_add_cancel hk]
    exact contDiffOn_phi4CoupledFreeEnergy k N V₄
  have hG4 := contDiffOn_slice_paramG4 (isOpen_coupledPosDomain k N V₄) hF a b c d
  have hz_at : ContDiffAt ℝ ((k - 4 : ℕ) : ℕ∞ω)
      (fun ε : ℝ ↦ (ε, coupledInvHatGrad k N V₄ (0, G₂) (ε, (0, G₂)))) 0 := by
    have hinv_at : ContDiffAt ℝ ((k - 4 : ℕ) : ℕ∞ω)
        (fun ε : ℝ ↦ coupledInvHatGrad k N V₄ (0, G₂) (ε, (0, G₂))) 0 :=
      ((hinv_cd.of_le (by exact_mod_cast (by omega : k - 4 ≤ k - 1))).contDiffAt
        (hV'_open.mem_nhds hV'_mem)).comp 0 (contDiff_id.prodMk contDiff_const).contDiffAt
    exact contDiffAt_id.prodMk hinv_at
  have hz0_mem : ((0 : ℝ), coupledInvHatGrad k N V₄ (0, G₂) (0, (0, G₂))) ∈
      coupledPosDomain k N V₄ := hV'_dom (0, (0, G₂)) hV'_mem
  exact (hG4.contDiffAt ((isOpen_coupledPosDomain k N V₄).mem_nhds hz0_mem)).comp 0 hz_at

/-- First-order `ε`-derivative of `G₄` at `ε = 0` along the fixed-`G₂` implicit curve (`5 ≤ k`):
`d/dε |_{ε=0} G₄ = ∑ V₄ G₂^4`. -/
theorem deriv_coupling_paramG4_fixed_G2_zero {k : ℕ} (hk : 5 ≤ k) {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {G₂ : SymMat p} (hG₂ : (G₂ : Matrix (Fin p) (Fin p) ℝ).PosDef) (a b c d : Fin p) :
    let G₂M : Matrix (Fin p) (Fin p) ℝ := (G₂ : Matrix (Fin p) (Fin p) ℝ)
    deriv (fun ε : ℝ ↦
        paramG4 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w))
          (coupledInvHatGrad k N V₄ (0, G₂) (ε, (0, G₂))) a b c d) 0 =
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        V₄ e f g h * G₂M a e * G₂M b f * G₂M c g * G₂M d h := by
  intro G₂M
  have hk2 : 2 ≤ k := by omega
  obtain ⟨V', hV'_open, hV'_mem, hV'_dom, _, _, hinv_cd, _, _, _⟩ :=
    exists_open_nhd_Lambda2IntCoupled hk2 hN V₄ (show (((0 : FieldSpace p), G₂).2 : Matrix
      (Fin p) (Fin p) ℝ).PosDef from hG₂)
  let z : ℝ → ParamSpace p := fun ε ↦ coupledInvHatGrad k N V₄ (0, G₂) (ε, (0, G₂))
  let F : ℝ × ParamSpace p → ℝ :=
    fun u ↦ paramG4 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (u.1, w)) u.2 a b c d
  have hF_cd : ContDiffOn ℝ (((k - 4 : ℕ) : ℕ∞ω)) F (coupledPosDomain k N V₄) := by
    have hW : ContDiffOn ℝ (((k - 4) + 4 : ℕ) : ℕ∞ω) (phi4CoupledFreeEnergy k N V₄)
        (coupledPosDomain k N V₄) := by
      rw [Nat.sub_add_cancel (by omega : 4 ≤ k)]
      exact contDiffOn_phi4CoupledFreeEnergy k N V₄
    exact contDiffOn_slice_paramG4 (isOpen_coupledPosDomain k N V₄) hW a b c d
  have hF_diff : DifferentiableAt ℝ F (0, z 0) :=
    (hF_cd.contDiffAt ((isOpen_coupledPosDomain k N V₄).mem_nhds
      (hV'_dom (0, (0, G₂)) hV'_mem))).differentiableAt (by exact_mod_cast (by omega : k - 4 ≠ 0))
  have hz_cd : ContDiffAt ℝ ((k - 1 : ℕ) : ℕ∞ω) z 0 :=
    (hinv_cd.contDiffAt (hV'_open.mem_nhds hV'_mem)).comp 0
      (contDiff_id.prodMk contDiff_const).contDiffAt
  have hz_diff : DifferentiableAt ℝ z 0 :=
    hz_cd.differentiableAt (by exact_mod_cast (by omega : k - 1 ≠ 0))
  have hcomp : deriv (fun ε ↦ F (ε, z ε)) 0 = fderiv ℝ F (0, z 0) ((1 : ℝ), deriv z 0) := by
    have hpair : HasFDerivAt (fun ε : ℝ ↦ (ε, z ε))
        ((ContinuousLinearMap.id ℝ ℝ).prod ((ContinuousLinearMap.id ℝ ℝ).smulRight (deriv z 0)))
        0 :=
      (hasFDerivAt_id (0 : ℝ)).prodMk hz_diff.hasDerivAt.hasFDerivAt
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, one_smul] using
      (hF_diff.hasFDerivAt.comp 0 hpair).hasDerivAt.deriv
  have hsplit : fderiv ℝ F (0, z 0) ((1 : ℝ), deriv z 0) =
      fderiv ℝ F (0, z 0) ((1 : ℝ), (0 : ParamSpace p)) +
        fderiv ℝ F (0, z 0) ((0 : ℝ), deriv z 0) := by
    rw [show ((1 : ℝ), deriv z 0) = ((1 : ℝ), (0 : ParamSpace p)) + ((0 : ℝ), deriv z 0) by
      ext <;> simp, map_add]
  have hz0_eq : z 0 = (WithLp.toLp 2 (G₂M⁻¹ *ᵥ (0 : FieldSpace p).ofLp),
      -TauCeti.symmetricInv G₂) := by
    dsimp only [z]
    rw [coupledInvHatGrad_apply_self hk2 hN V₄ (show (((0 : FieldSpace p), G₂).2 : Matrix
      (Fin p) (Fin p) ℝ).PosDef from hG₂)]
    exact (paramHatGrad_gaussian_surj hN 0 G₂ hG₂).2
  have hz0_dom : z 0 ∈ posDefNegDomain p := by
    rw [hz0_eq, mem_posDefNegDomain_iff]
    simpa [TauCeti.coe_symmetricInv] using hG₂.inv
  have hG₀ : (-(z 0).2 : Matrix (Fin p) (Fin p) ℝ)⁻¹ = G₂M := by
    simp [hz0_eq, TauCeti.coe_symmetricInv, matrix_posDef_inv_inv hG₂, G₂M]
  have hdir1 : fderiv ℝ F (0, z 0) ((1 : ℝ), (0 : ParamSpace p)) =
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        V₄ e f g h * G₂M a e * G₂M b f * G₂M c g * G₂M d h := by
    have hpair : HasFDerivAt (fun ε : ℝ ↦ (ε, z 0))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ParamSpace p)) 0 :=
      (hasFDerivAt_id (0 : ℝ)).prodMk (hasFDerivAt_const (z 0) (0 : ℝ))
    have hd : deriv (fun ε ↦ F (ε, z 0)) 0 =
        fderiv ℝ F (0, z 0) ((1 : ℝ), (0 : ParamSpace p)) := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply] using
        (hF_diff.hasFDerivAt.comp 0 hpair).hasDerivAt.deriv
    rw [← hd]
    simpa [F, hG₀] using deriv_coupling_paramG4_zero hk hN hV₄ hz0_dom a b c d
  have hdir2 : fderiv ℝ F (0, z 0) ((0 : ℝ), deriv z 0) = 0 := by
    let ι : ParamSpace p → ℝ × ParamSpace p := fun w ↦ (0, w)
    have hι : HasFDerivAt ι (ContinuousLinearMap.inr ℝ ℝ (ParamSpace p)) (z 0) :=
      (hasFDerivAt_const (0 : ℝ) (z 0)).prodMk (hasFDerivAt_id (z 0))
    have hι_fderiv : fderiv ℝ (F ∘ ι) (z 0) =
        (fderiv ℝ F (0, z 0)).comp (ContinuousLinearMap.inr ℝ ℝ (ParamSpace p)) :=
      (hF_diff.hasFDerivAt.comp (z 0) hι).fderiv
    have hev_zero : (F ∘ ι) =ᶠ[𝓝 (z 0)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_posDefNegDomain p).mem_nhds hz0_dom] with w hw
      simp only [Function.comp_apply, F, ι,
        show (fun u : ParamSpace p ↦ phi4CoupledFreeEnergy k N V₄ (0, u)) = phi4FreeEnergy N 0
          from funext (phi4CoupledFreeEnergy_zero_coupling k N V₄)]
      exact paramG4_phi4FreeEnergy_gaussian hN hw a b c d
    have hzero : fderiv ℝ (F ∘ ι) (z 0) = 0 := by rw [hev_zero.fderiv_eq]; simp
    have heval := DFunLike.congr_fun hι_fderiv (deriv z 0)
    rw [hzero, zero_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at heval
    exact heval.symm
  change deriv (fun ε ↦ F (ε, z ε)) 0 = _
  rw [hcomp, hsplit, hdir1, hdir2, add_zero]

private lemma fig16_index_rearrange {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (G₂M : Matrix (Fin p) (Fin p) ℝ) (hsym : ∀ i j : Fin p, G₂M i j = G₂M j i)
    (a b c d : Fin p) :
    (∑ e : Fin p, ∑ f : Fin p, ∑ m : Fin p, ∑ n : Fin p,
        (∑ x : Fin p, ∑ y : Fin p, ∑ z : Fin p, ∑ w : Fin p,
          V₄ x y z w * G₂M a x * G₂M b y * G₂M e z * G₂M f w) *
        ((1 / 4 : ℝ) * V₄ e f m n) * G₂M m c * G₂M n d) =
      (1 / 4 : ℝ) * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
          V₄ e f g h * V₄ j k' l m * G₂M a e * G₂M b f * G₂M g j * G₂M h k' *
            G₂M c l * G₂M d m := by
  have h1 : (∑ e : Fin p, ∑ f : Fin p, ∑ m : Fin p, ∑ n : Fin p,
      (∑ x : Fin p, ∑ y : Fin p, ∑ z : Fin p, ∑ w : Fin p,
        V₄ x y z w * G₂M a x * G₂M b y * G₂M e z * G₂M f w) *
      ((1 / 4 : ℝ) * V₄ e f m n) * G₂M m c * G₂M n d) =
      (1 / 4 : ℝ) * ∑ e : Fin p, ∑ f : Fin p, ∑ m : Fin p, ∑ n : Fin p,
        ∑ x : Fin p, ∑ y : Fin p, ∑ z : Fin p, ∑ w : Fin p,
          V₄ x y z w * V₄ e f m n * G₂M a x * G₂M b y * G₂M z e * G₂M w f *
            G₂M c m * G₂M d n := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦
      Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦
      Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
      Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hsym e z, hsym f w, hsym m c, hsym n d]
    ring
  rw [h1]
  refine congrArg ((1 / 4 : ℝ) * ·) ?_
  exact sum8_swap_4_4 (fun e f m n x y z w ↦
    V₄ x y z w * V₄ e f m n * G₂M a x * G₂M b y * G₂M z e * G₂M w f * G₂M c m * G₂M d n)

/-- Second-order coupling derivative of the `Fig. 16` (`fig:g2-lambda-2-int`) contraction
`G₄(ε) * ∂₂² Λ₂^{int}(ε) * G₂ * G₂` at `ε = 0` (`6 ≤ k`). -/
theorem fig16_g4_contract_partial2_partial2_zero {k : ℕ} (hk : 6 ≤ k) {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {G₂ : SymMat p} (hG₂ : (G₂ : Matrix (Fin p) (Fin p) ℝ).PosDef) (a b c d : Fin p) :
    let G₂M : Matrix (Fin p) (Fin p) ℝ := (G₂ : Matrix (Fin p) (Fin p) ℝ)
    (1 / 2 : ℝ) * deriv (fun s : ℝ ↦ deriv (fun ε : ℝ ↦
        ∑ e : Fin p, ∑ f : Fin p, ∑ m : Fin p, ∑ n : Fin p,
          paramG4 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w))
            (coupledInvHatGrad k N V₄ (0, G₂) (ε, (0, G₂))) a b e f *
          partial2 (partial2 (fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)) m n)
            e f (0, G₂) * G₂M m c * G₂M n d) s) 0 =
      (1 / 4 : ℝ) * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
          V₄ e f g h * V₄ j k' l m * G₂M a e * G₂M b f * G₂M g j * G₂M h k' *
            G₂M c l * G₂M d m := by
  intro G₂M
  let g4 (e f : Fin p) (ε : ℝ) : ℝ :=
    paramG4 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w))
      (coupledInvHatGrad k N V₄ (0, G₂) (ε, (0, G₂))) a b e f
  let L2 (m n e f : Fin p) (ε : ℝ) : ℝ :=
    partial2 (partial2 (fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)) m n) e f (0, G₂)
  have hg4_cd (e f : Fin p) : ContDiffAt ℝ 2 (g4 e f) 0 :=
    (contDiffAt_paramG4_fixed_G2_zero (by omega : 4 ≤ k) hN V₄ hG₂ a b e f).of_le
      (by exact_mod_cast (by omega : 2 ≤ k - 4))
  have hL2_cd (m n e f : Fin p) : ContDiffAt ℝ 2 (L2 m n e f) 0 :=
    (contDiffAt_partial2_partial2_fixed_G2_zero (by omega : 2 ≤ k) hN V₄ hG₂ m n e f).of_le
      (by exact_mod_cast (by omega : 2 ≤ k - 2))
  have hterm_cd (e f m n : Fin p) :
      ContDiffAt ℝ 2 (fun ε ↦ g4 e f ε * L2 m n e f ε * G₂M m c * G₂M n d) 0 :=
    (((hg4_cd e f).mul (hL2_cd m n e f)).mul contDiffAt_const).mul contDiffAt_const
  have hterm (e f m n : Fin p) :
      (1 / 2 : ℝ) * deriv (fun s ↦ deriv (fun ε ↦ g4 e f ε * L2 m n e f ε * G₂M m c * G₂M n d) s)
          0 =
        (∑ x : Fin p, ∑ y : Fin p, ∑ z : Fin p, ∑ w : Fin p,
            V₄ x y z w * G₂M a x * G₂M b y * G₂M e z * G₂M f w) *
          ((1 / 4 : ℝ) * V₄ e f m n) * G₂M m c * G₂M n d := by
    have hmul_const : (fun ε ↦ g4 e f ε * L2 m n e f ε * G₂M m c * G₂M n d) =
        fun ε ↦ (g4 e f ε * L2 m n e f ε) * (G₂M m c * G₂M n d) := by
      ext ε; ring
    have hprod_cd : ContDiffAt ℝ 2 (fun ε ↦ g4 e f ε * L2 m n e f ε) 0 :=
      (hg4_cd e f).mul (hL2_cd m n e f)
    have hev_diff : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun ε ↦ g4 e f ε * L2 m n e f ε) s :=
      ((hprod_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono fun _ h ↦
        h.differentiableAt one_ne_zero
    have hev : (fun s ↦ deriv (fun ε ↦ (g4 e f ε * L2 m n e f ε) * (G₂M m c * G₂M n d)) s) =ᶠ[𝓝 0]
        fun s ↦ deriv (fun ε ↦ g4 e f ε * L2 m n e f ε) s * (G₂M m c * G₂M n d) :=
      hev_diff.mono fun s hs ↦ (hs.hasDerivAt.mul_const (G₂M m c * G₂M n d)).deriv
    have h1 : deriv (fun s ↦ deriv (fun ε ↦ (g4 e f ε * L2 m n e f ε) * (G₂M m c * G₂M n d)) s) 0 =
        deriv (fun s ↦ deriv (fun ε ↦ g4 e f ε * L2 m n e f ε) s) 0 * (G₂M m c * G₂M n d) := by
      have hd_prod : DifferentiableAt ℝ (deriv fun ε ↦ g4 e f ε * L2 m n e f ε) 0 :=
        (contDiffAt_deriv hprod_cd).differentiableAt one_ne_zero
      rw [hev.deriv_eq, (hd_prod.hasDerivAt.mul_const (G₂M m c * G₂M n d)).deriv]
    have hg0 : g4 e f 0 = 0 := paramG4_fixed_G2_zero (by omega : 2 ≤ k) hN V₄ hG₂ a b e f
    have hL0 : L2 m n e f 0 = 0 :=
      partial2_partial2_Lambda2IntCoupled_zero (by omega : 2 ≤ k) hN V₄
        (show (((0 : FieldSpace p), G₂).2 : Matrix (Fin p) (Fin p) ℝ).PosDef from hG₂) e f m n
    have hg' := deriv_coupling_paramG4_fixed_G2_zero (by omega : 5 ≤ k) hN hV₄ hG₂ a b e f
    have hL' := deriv_coupling_partial2_partial2_Lambda2IntCoupled_zero (by omega : 3 ≤ k) hN hV₄
      (show (((0 : FieldSpace p), G₂).2 : Matrix (Fin p) (Fin p) ℝ).PosDef from hG₂) e f m n
    rw [hmul_const, h1, ← mul_assoc,
      half_deriv2_mul_of_zero_zero (hg4_cd e f) (hL2_cd m n e f) hg0 hL0]
    dsimp only at hg' hL'
    rw [hg', hL']
    ring
  have hpush : (1 / 2 : ℝ) * ∑ e : Fin p, ∑ f : Fin p, ∑ m : Fin p, ∑ n : Fin p,
      deriv (fun s ↦ deriv (fun ε ↦ g4 e f ε * L2 m n e f ε * G₂M m c * G₂M n d) s) 0 =
      ∑ e : Fin p, ∑ f : Fin p, ∑ m : Fin p, ∑ n : Fin p,
        (∑ x : Fin p, ∑ y : Fin p, ∑ z : Fin p, ∑ w : Fin p,
            V₄ x y z w * G₂M a x * G₂M b y * G₂M e z * G₂M f w) *
          ((1 / 4 : ℝ) * V₄ e f m n) * G₂M m c * G₂M n d := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦
      Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ hterm e f m n
  rw [deriv2_sum4 hterm_cd, hpush]
  exact fig16_index_rearrange G₂M (coe_symMat_symm G₂) a b c d

private lemma bse_t_channel_rearrange {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsSymm4Tensor V₄) (G₂M : Matrix (Fin p) (Fin p) ℝ)
    (hsym : ∀ i j : Fin p, G₂M i j = G₂M j i) (a b c d : Fin p) :
    (4 * ∑ e : Fin p, ∑ f : Fin p, ∑ m : Fin p, ∑ n : Fin p,
        G₂M a e * G₂M b f *
          ((1 / 8 : ℝ) * ∑ g : Fin p, ∑ h : Fin p, ∑ j : Fin p, ∑ k' : Fin p,
            V₄ e m g h * V₄ f n j k' * G₂M g j * G₂M h k') * G₂M m c * G₂M n d) =
      (1 / 2 : ℝ) * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
          V₄ e f g h * V₄ j k' l m * G₂M a e * G₂M c f * G₂M g j * G₂M h k' *
            G₂M b l * G₂M d m := by
  have h1 : (4 * ∑ e : Fin p, ∑ f : Fin p, ∑ m : Fin p, ∑ n : Fin p,
      G₂M a e * G₂M b f *
        ((1 / 8 : ℝ) * ∑ g : Fin p, ∑ h : Fin p, ∑ j : Fin p, ∑ k' : Fin p,
          V₄ e m g h * V₄ f n j k' * G₂M g j * G₂M h k') * G₂M m c * G₂M n d) =
      (1 / 2 : ℝ) * ∑ e : Fin p, ∑ f : Fin p, ∑ m : Fin p, ∑ n : Fin p,
        ∑ g : Fin p, ∑ h : Fin p, ∑ j : Fin p, ∑ k' : Fin p,
          V₄ e m g h * V₄ j k' f n * G₂M a e * G₂M c m * G₂M g j * G₂M h k' *
            G₂M b f * G₂M d n := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦
      Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦
      Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [← hV₄.swap02 f n j k', ← hV₄.swap13 j n f k', hsym m c, hsym n d]
    ring
  rw [h1]
  refine congrArg ((1 / 2 : ℝ) * ·) ?_
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  calc (∑ f, ∑ n, ∑ g, ∑ h, ∑ j, ∑ k',
        V₄ e m g h * V₄ j k' f n * G₂M a e * G₂M c m * G₂M g j * G₂M h k' * G₂M b f * G₂M d n)
      = ∑ f, ∑ g, ∑ h, ∑ j, ∑ k', ∑ n,
          V₄ e m g h * V₄ j k' f n * G₂M a e * G₂M c m * G₂M g j * G₂M h k' *
            G₂M b f * G₂M d n :=
        Finset.sum_congr rfl fun f _ ↦ sum5_push_first (fun n g h j k' ↦
          V₄ e m g h * V₄ j k' f n * G₂M a e * G₂M c m * G₂M g j * G₂M h k' * G₂M b f * G₂M d n)
    _ = ∑ g, ∑ h, ∑ j, ∑ k', ∑ f, ∑ n,
          V₄ e m g h * V₄ j k' f n * G₂M a e * G₂M c m * G₂M g j * G₂M h k' *
            G₂M b f * G₂M d n :=
        sum5_push_first (fun f g h j k' ↦ ∑ n,
          V₄ e m g h * V₄ j k' f n * G₂M a e * G₂M c m * G₂M g j * G₂M h k' * G₂M b f * G₂M d n)

private lemma bse_u_channel_rearrange {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsSymm4Tensor V₄) (G₂M : Matrix (Fin p) (Fin p) ℝ)
    (hsym : ∀ i j : Fin p, G₂M i j = G₂M j i) (a b c d : Fin p) :
    (4 * ∑ e : Fin p, ∑ f : Fin p, ∑ m : Fin p, ∑ n : Fin p,
        G₂M a e * G₂M b f *
          ((1 / 8 : ℝ) * ∑ g : Fin p, ∑ h : Fin p, ∑ j : Fin p, ∑ k' : Fin p,
            V₄ e n g h * V₄ f m j k' * G₂M g j * G₂M h k') * G₂M m c * G₂M n d) =
      (1 / 2 : ℝ) * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
          V₄ e f g h * V₄ j k' l m * G₂M a e * G₂M d f * G₂M g j * G₂M h k' *
            G₂M b l * G₂M c m := by
  have ht := bse_t_channel_rearrange hV₄ G₂M hsym a b d c
  have hl : (4 * ∑ e : Fin p, ∑ f : Fin p, ∑ m : Fin p, ∑ n : Fin p,
      G₂M a e * G₂M b f *
        ((1 / 8 : ℝ) * ∑ g : Fin p, ∑ h : Fin p, ∑ j : Fin p, ∑ k' : Fin p,
          V₄ e n g h * V₄ f m j k' * G₂M g j * G₂M h k') * G₂M m c * G₂M n d) =
      4 * ∑ e : Fin p, ∑ f : Fin p, ∑ m : Fin p, ∑ n : Fin p,
        G₂M a e * G₂M b f *
          ((1 / 8 : ℝ) * ∑ g : Fin p, ∑ h : Fin p, ∑ j : Fin p, ∑ k' : Fin p,
            V₄ e m g h * V₄ f n j k' * G₂M g j * G₂M h k') * G₂M m d * G₂M n c := by
    refine congrArg ((4 : ℝ) * ·) ?_
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  exact hl.trans ht

/-- Fixed-`G₂` half second-order coupling derivative of `G₄` at `ε = 0` (`6 ≤ k`, `Fig. 12`):
`s + t + u` channels obtained directly from the Bethe–Salpeter equation (`Fig. 16`). -/
theorem half_deriv2_coupling_paramG4_fixed_G2_zero {k : ℕ} (hk : 6 ≤ k) {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {G₂ : SymMat p} (hG₂ : (G₂ : Matrix (Fin p) (Fin p) ℝ).PosDef) (a b c d : Fin p) :
    let G₂M : Matrix (Fin p) (Fin p) ℝ := (G₂ : Matrix (Fin p) (Fin p) ℝ)
    (1 / 2 : ℝ) * deriv (fun s : ℝ ↦ deriv (fun ε : ℝ ↦
        paramG4 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w))
          (coupledInvHatGrad k N V₄ (0, G₂) (ε, (0, G₂))) a b c d) s) 0 =
      (1 / 2 : ℝ) *
        (∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
              V₄ e f g h * V₄ j k' l m * G₂M a e * G₂M b f * G₂M g j * G₂M h k' *
                G₂M c l * G₂M d m +
          ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
              V₄ e f g h * V₄ j k' l m * G₂M a e * G₂M c f * G₂M g j * G₂M h k' *
                G₂M b l * G₂M d m +
          ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
            ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
              V₄ e f g h * V₄ j k' l m * G₂M a e * G₂M d f * G₂M g j * G₂M h k' *
                G₂M b l * G₂M c m) := by
  intro G₂M
  obtain ⟨η, hη, hbse⟩ := coupled_betheSalpeter_near_zero (by omega : 4 ≤ k) hN V₄ hG₂
  let LHS : ℝ → ℝ := fun ε ↦ paramG4 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w))
    (coupledInvHatGrad k N V₄ (0, G₂) (ε, (0, G₂))) a b c d
  let T₁ : ℝ → ℝ := fun ε ↦ ∑ e : Fin p, ∑ f : Fin p, ∑ m : Fin p, ∑ n : Fin p,
    G₂M a e * G₂M b f *
      partial2 (partial2 (fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)) m n) e f (0, G₂) *
      G₂M m c * G₂M n d
  let T₂ : ℝ → ℝ := fun ε ↦ ∑ e : Fin p, ∑ f : Fin p, ∑ m : Fin p, ∑ n : Fin p,
    paramG4 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w))
        (coupledInvHatGrad k N V₄ (0, G₂) (ε, (0, G₂))) a b e f *
      partial2 (partial2 (fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)) m n) e f (0, G₂) *
      G₂M m c * G₂M n d
  have hT₁_cd : ContDiffAt ℝ 2 T₁ 0 :=
    ContDiffAt.sum fun e _ ↦ ContDiffAt.sum fun f _ ↦
      ContDiffAt.sum fun m _ ↦ ContDiffAt.sum fun n _ ↦
        (((contDiffAt_const.mul ((contDiffAt_partial2_partial2_fixed_G2_zero (by omega : 2 ≤ k) hN
          V₄ hG₂ m n e f).of_le (by exact_mod_cast (by omega : 2 ≤ k - 2)))).mul
          contDiffAt_const).mul contDiffAt_const)
  have hT₂_cd : ContDiffAt ℝ 2 T₂ 0 :=
    ContDiffAt.sum fun e _ ↦ ContDiffAt.sum fun f _ ↦
      ContDiffAt.sum fun m _ ↦ ContDiffAt.sum fun n _ ↦
        ((((contDiffAt_paramG4_fixed_G2_zero (by omega : 4 ≤ k) hN V₄ hG₂ a b e f).of_le
          (by exact_mod_cast (by omega : 2 ≤ k - 4))).mul
          ((contDiffAt_partial2_partial2_fixed_G2_zero (by omega : 2 ≤ k) hN V₄ hG₂ m n e f).of_le
            (by exact_mod_cast (by omega : 2 ≤ k - 2)))).mul contDiffAt_const).mul
          contDiffAt_const
  have hev_eq : LHS =ᶠ[𝓝 0] fun ε ↦ 4 * T₁ ε + 2 * T₂ ε := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hη) hη] with ε hε
    have heq := hbse ε hε a b c d
    have hsym (n m : Fin p) :
        partial2 (partial2 (fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)) n m) =
          partial2 (partial2 (fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)) m n) := by
      congr 1; ext y; exact partial2_symm _ n m y
    dsimp only [LHS, T₁, T₂, G₂M]
    simpa only [hsym] using heq
  have hev_deriv : (fun s ↦ deriv LHS s) =ᶠ[𝓝 0] fun s ↦ 4 * deriv T₁ s + 2 * deriv T₂ s := by
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ T₁ s ∧ DifferentiableAt ℝ T₂ s :=
      (((hT₁_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono fun _ h ↦
        h.differentiableAt one_ne_zero).and
        (((hT₂_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono fun _ h ↦
          h.differentiableAt one_ne_zero)
    filter_upwards [hev_eq.eventuallyEq_nhds, h1] with s hs hds
    rw [hs.deriv_eq, ((hds.1.hasDerivAt.const_mul 4).fun_add (hds.2.hasDerivAt.const_mul 2)).deriv]
  have hdT₁ : DifferentiableAt ℝ (deriv T₁) 0 :=
    (contDiffAt_deriv hT₁_cd).differentiableAt one_ne_zero
  have hdT₂ : DifferentiableAt ℝ (deriv T₂) 0 :=
    (contDiffAt_deriv hT₂_cd).differentiableAt one_ne_zero
  have hL : (1 / 2 : ℝ) * deriv (fun s ↦ deriv LHS s) 0 =
      4 * ((1 / 2 : ℝ) * deriv (fun s ↦ deriv T₁ s) 0) +
        2 * ((1 / 2 : ℝ) * deriv (fun s ↦ deriv T₂ s) 0) := by
    rw [hev_deriv.deriv_eq,
      ((hdT₁.hasDerivAt.const_mul 4).fun_add (hdT₂.hasDerivAt.const_mul 2)).deriv]
    ring
  have hT₁_eval : 4 * ((1 / 2 : ℝ) * deriv (fun s ↦ deriv T₁ s) 0) =
      (1 / 2 : ℝ) * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
          ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
            V₄ e f g h * V₄ j k' l m * G₂M a e * G₂M c f * G₂M g j * G₂M h k' *
              G₂M b l * G₂M d m +
        (1 / 2 : ℝ) * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
          ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
            V₄ e f g h * V₄ j k' l m * G₂M a e * G₂M d f * G₂M g j * G₂M h k' *
              G₂M b l * G₂M c m := by
    have hterm_cd (e f m n : Fin p) :
        ContDiffAt ℝ 2 (fun ε ↦ G₂M a e * G₂M b f *
          partial2 (partial2 (fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)) m n) e f (0, G₂) *
          G₂M m c * G₂M n d) 0 :=
      (((contDiffAt_const.mul ((contDiffAt_partial2_partial2_fixed_G2_zero (by omega : 2 ≤ k) hN
        V₄ hG₂ m n e f).of_le (by exact_mod_cast (by omega : 2 ≤ k - 2)))).mul
        contDiffAt_const).mul contDiffAt_const)
    have hT1_d := deriv2_sum4 hterm_cd
    have hterm (e f m n : Fin p) :
        (1 / 2 : ℝ) * deriv (fun s ↦ deriv (fun ε ↦ G₂M a e * G₂M b f *
            partial2 (partial2 (fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)) m n)
              e f (0, G₂) * G₂M m c * G₂M n d) s) 0 =
          G₂M a e * G₂M b f * ((1 / 8 : ℝ) *
            (∑ g : Fin p, ∑ h : Fin p, ∑ j : Fin p, ∑ k' : Fin p,
                V₄ e m g h * V₄ f n j k' * G₂M g j * G₂M h k' +
              ∑ g : Fin p, ∑ h : Fin p, ∑ j : Fin p, ∑ k' : Fin p,
                V₄ e n g h * V₄ f m j k' * G₂M g j * G₂M h k')) * G₂M m c * G₂M n d := by
      have hconst : (fun ε ↦ G₂M a e * G₂M b f *
            partial2 (partial2 (fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)) m n)
              e f (0, G₂) * G₂M m c * G₂M n d) =
          fun ε ↦ (G₂M a e * G₂M b f * G₂M m c * G₂M n d) *
            partial2 (partial2 (fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)) m n)
              e f (0, G₂) := by ext ε; ring
      have hc1 (φ : ℝ → ℝ) (c₀ : ℝ) :
          deriv (fun s ↦ deriv (fun ε ↦ c₀ * φ ε) s) 0 = c₀ * deriv (fun s ↦ deriv φ s) 0 := by
        simp_rw [deriv_const_mul_field]
      rw [hconst, hc1, mul_left_comm (1 / 2 : ℝ),
        half_deriv2_coupling_partial2_partial2_Lambda2IntCoupled_zero (by omega : 4 ≤ k) hN hV₄
          hG₂ e f m n]
      ring
    have hpush1 : (1 / 2 : ℝ) * deriv (fun s ↦ deriv T₁ s) 0 =
        ∑ e : Fin p, ∑ f : Fin p, ∑ m : Fin p, ∑ n : Fin p,
          (1 / 2 : ℝ) * deriv (fun s ↦ deriv (fun ε ↦ G₂M a e * G₂M b f *
            partial2 (partial2 (fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)) m n)
              e f (0, G₂) * G₂M m c * G₂M n d) s) 0 := by
      change (1 / 2 : ℝ) * deriv (fun s ↦ deriv (fun ε ↦ ∑ e, ∑ f, ∑ m, ∑ n, _) s) 0 = _
      rw [hT1_d]
      simp only [Finset.mul_sum]
    have hsplit : (4 * ∑ e : Fin p, ∑ f : Fin p, ∑ m : Fin p, ∑ n : Fin p,
        G₂M a e * G₂M b f * ((1 / 8 : ℝ) *
          (∑ g : Fin p, ∑ h : Fin p, ∑ j : Fin p, ∑ k' : Fin p,
              V₄ e m g h * V₄ f n j k' * G₂M g j * G₂M h k' +
            ∑ g : Fin p, ∑ h : Fin p, ∑ j : Fin p, ∑ k' : Fin p,
              V₄ e n g h * V₄ f m j k' * G₂M g j * G₂M h k')) * G₂M m c * G₂M n d) =
        (4 * ∑ e : Fin p, ∑ f : Fin p, ∑ m : Fin p, ∑ n : Fin p,
          G₂M a e * G₂M b f * ((1 / 8 : ℝ) *
            ∑ g : Fin p, ∑ h : Fin p, ∑ j : Fin p, ∑ k' : Fin p,
              V₄ e m g h * V₄ f n j k' * G₂M g j * G₂M h k') * G₂M m c * G₂M n d) +
        (4 * ∑ e : Fin p, ∑ f : Fin p, ∑ m : Fin p, ∑ n : Fin p,
          G₂M a e * G₂M b f * ((1 / 8 : ℝ) *
            ∑ g : Fin p, ∑ h : Fin p, ∑ j : Fin p, ∑ k' : Fin p,
              V₄ e n g h * V₄ f m j k' * G₂M g j * G₂M h k') * G₂M m c * G₂M n d) := by
      simp only [mul_add, add_mul, Finset.sum_add_distrib]
    have hcongr4 : (4 * ∑ e : Fin p, ∑ f : Fin p, ∑ m : Fin p, ∑ n : Fin p,
        (1 / 2 : ℝ) * deriv (fun s ↦ deriv (fun ε ↦ G₂M a e * G₂M b f *
          partial2 (partial2 (fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)) m n)
            e f (0, G₂) * G₂M m c * G₂M n d) s) 0) =
        4 * ∑ e : Fin p, ∑ f : Fin p, ∑ m : Fin p, ∑ n : Fin p,
          G₂M a e * G₂M b f * ((1 / 8 : ℝ) *
            (∑ g : Fin p, ∑ h : Fin p, ∑ j : Fin p, ∑ k' : Fin p,
                V₄ e m g h * V₄ f n j k' * G₂M g j * G₂M h k' +
              ∑ g : Fin p, ∑ h : Fin p, ∑ j : Fin p, ∑ k' : Fin p,
                V₄ e n g h * V₄ f m j k' * G₂M g j * G₂M h k')) * G₂M m c * G₂M n d := by
      congr 1
      refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦
        Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ hterm e f m n
    rw [hpush1, hcongr4, hsplit, bse_t_channel_rearrange hV₄ G₂M (coe_symMat_symm G₂) a b c d,
      bse_u_channel_rearrange hV₄ G₂M (coe_symMat_symm G₂) a b c d]
  have hT₂_eval : 2 * ((1 / 2 : ℝ) * deriv (fun s ↦ deriv T₂ s) 0) =
      (1 / 2 : ℝ) * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
          V₄ e f g h * V₄ j k' l m * G₂M a e * G₂M b f * G₂M g j * G₂M h k' *
            G₂M c l * G₂M d m := by
    have hfig := fig16_g4_contract_partial2_partial2_zero hk hN hV₄ hG₂ a b c d
    dsimp only [T₂, G₂M] at hfig ⊢
    rw [hfig]
    ring
  change (1 / 2 : ℝ) * deriv (fun s ↦ deriv LHS s) 0 = _
  rw [hL, hT₁_eval, hT₂_eval]
  ring

/-- Fixed-`G₂` second-order coupling derivative of `G₄` at `ε = 0` (`6 ≤ k`, without the `1 / 2`
Taylor factor). -/
theorem deriv2_coupling_paramG4_fixed_G2_zero {k : ℕ} (hk : 6 ≤ k) {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {G₂ : SymMat p} (hG₂ : (G₂ : Matrix (Fin p) (Fin p) ℝ).PosDef) (a b c d : Fin p) :
    let G₂M : Matrix (Fin p) (Fin p) ℝ := (G₂ : Matrix (Fin p) (Fin p) ℝ)
    deriv (fun s : ℝ ↦ deriv (fun ε : ℝ ↦
        paramG4 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w))
          (coupledInvHatGrad k N V₄ (0, G₂) (ε, (0, G₂))) a b c d) s) 0 =
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
          ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
            V₄ e f g h * V₄ j k' l m * G₂M a e * G₂M b f * G₂M g j * G₂M h k' *
              G₂M c l * G₂M d m +
        ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
          ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
            V₄ e f g h * V₄ j k' l m * G₂M a e * G₂M c f * G₂M g j * G₂M h k' *
              G₂M b l * G₂M d m +
        ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
          ∑ j : Fin p, ∑ k' : Fin p, ∑ l : Fin p, ∑ m : Fin p,
            V₄ e f g h * V₄ j k' l m * G₂M a e * G₂M d f * G₂M g j * G₂M h k' *
              G₂M b l * G₂M c m := by
  have h := half_deriv2_coupling_paramG4_fixed_G2_zero hk hN hV₄ hG₂ a b c d
  linarith

/-- Equivalence between fixed-`G₂` second-order `G₄` (`Fig. 16` + BSE) and the fixed-`V₂`
dressed-leg subtraction `deriv2_coupling_paramG4_dressed_eq` (`Fig. 12`) at
`V₂ = -TauCeti.symmetricInv G₂` (`6 ≤ k`). -/
theorem deriv2_coupling_paramG4_fixed_G2_eq_dressed_zero {k : ℕ} (hk : 6 ≤ k) {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {G₂ : SymMat p} (hG₂ : (G₂ : Matrix (Fin p) (Fin p) ℝ).PosDef) (a b c d : Fin p) :
    deriv (fun s : ℝ ↦ deriv (fun ε : ℝ ↦
        paramG4 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w))
          (coupledInvHatGrad k N V₄ (0, G₂) (ε, (0, G₂))) a b c d) s) 0 =
      deriv (fun s : ℝ ↦ deriv (fun ε : ℝ ↦
        paramG4 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w))
          (0, -TauCeti.symmetricInv G₂) a b c d -
          dressedFirstOrderG4 k N V₄ (-TauCeti.symmetricInv G₂) ε a b c d) s) 0 := by
  have hV₂ : ((0 : FieldSpace p), -TauCeti.symmetricInv G₂) ∈ posDefNegDomain p := by
    rw [mem_posDefNegDomain_iff]
    simpa [TauCeti.coe_symmetricInv] using hG₂.inv
  have hG₀ : (-((-TauCeti.symmetricInv G₂ : SymMat p) : Matrix (Fin p) (Fin p) ℝ))⁻¹ =
      (G₂ : Matrix (Fin p) (Fin p) ℝ) := by
    simp [TauCeti.coe_symmetricInv, matrix_posDef_inv_inv hG₂]
  have hd := deriv2_coupling_paramG4_dressed_eq hk hN hV₄ hV₂ a b c d
  dsimp only at hd
  rw [hG₀] at hd
  rw [deriv2_coupling_paramG4_fixed_G2_zero hk hN hV₄ hG₂ a b c d, hd]

end FixedG2Expansion

/-! ### 3. Parquet Consistency to First and Second Order (`5 ≤ k`, `6 ≤ k`) -/

section ParquetConsistency

variable {p : ℕ}

private lemma IsSymm4Tensor.swap_pairs {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (h : IsSymm4Tensor V₄) (a b c d : Fin p) : V₄ c d a b = V₄ a b c d := by
  rw [h.swap02 a d c b, h.swap13 a b c d]

private lemma contDiffAt_partial1_four_fixed_G2_zero {k : ℕ} (hk : 4 ≤ k) {N : ℝ} (hN : 0 < N)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {G₂ : SymMat p}
    (hG₂ : (G₂ : Matrix (Fin p) (Fin p) ℝ).PosDef) (e f g h : Fin p) :
    ContDiffAt ℝ ((k - 4 : ℕ) : ℕ∞ω) (fun ε : ℝ ↦
      partial1 (partial1 (partial1 (partial1
        (fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)) e) f) g) h (0, G₂)) 0 := by
  obtain ⟨V', hV'_open, hV'_mem, _, _, _, _, hint_cd, _, _⟩ :=
    exists_open_nhd_Lambda2IntCoupled (by omega : 2 ≤ k) hN V₄
      (show (((0 : FieldSpace p), G₂).2 : Matrix (Fin p) (Fin p) ℝ).PosDef from hG₂)
  have hL : ContDiffOn ℝ (((k - 4) + 4 : ℕ) : ℕ∞ω) (Lambda2IntCoupled k N V₄ (0, G₂)) V' := by
    rw [Nat.sub_add_cancel hk]; exact hint_cd
  exact ((contDiffOn_slice_partial1_four hV'_open hL e f g h).contDiffAt
    (hV'_open.mem_nhds hV'_mem)).comp 0 (contDiff_id.prodMk contDiff_const).contDiffAt

private lemma contDiffAt_g4_partial2_contract {k : ℕ} (hk : 4 ≤ k) {N : ℝ} (hN : 0 < N)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {G₂ : SymMat p}
    (hG₂ : (G₂ : Matrix (Fin p) (Fin p) ℝ).PosDef) (p' q' r s : Fin p) :
    let G₂M : Matrix (Fin p) (Fin p) ℝ := (G₂ : Matrix (Fin p) (Fin p) ℝ)
    ContDiffAt ℝ ((k - 4 : ℕ) : ℕ∞ω) (fun ε : ℝ ↦
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG4 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w))
            (coupledInvHatGrad k N V₄ (0, G₂) (ε, (0, G₂))) p' q' e f *
          partial2 (partial2 (fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)) g h)
            e f (0, G₂) * G₂M g r * G₂M h s) 0 := by
  intro G₂M
  have hle : ((k - 4 : ℕ) : ℕ∞ω) ≤ ((k - 2 : ℕ) : ℕ∞ω) := by
    exact_mod_cast (by omega : k - 4 ≤ k - 2)
  refine ContDiffAt.sum fun e _ ↦ ContDiffAt.sum fun f _ ↦
    ContDiffAt.sum fun g _ ↦ ContDiffAt.sum fun h _ ↦ ?_
  have hg4 := contDiffAt_paramG4_fixed_G2_zero hk hN V₄ hG₂ p' q' e f
  have hL2 := (contDiffAt_partial2_partial2_fixed_G2_zero (by omega : 2 ≤ k) hN V₄
    hG₂ g h e f).of_le hle
  exact ((hg4.mul hL2).mul contDiffAt_const).mul contDiffAt_const

private lemma deriv_g4_partial2_contract_zero {k : ℕ} (hk : 5 ≤ k) {N : ℝ} (hN : 0 < N)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {G₂ : SymMat p}
    (hG₂ : (G₂ : Matrix (Fin p) (Fin p) ℝ).PosDef) (p' q' r s : Fin p) :
    let G₂M : Matrix (Fin p) (Fin p) ℝ := (G₂ : Matrix (Fin p) (Fin p) ℝ)
    deriv (fun ε : ℝ ↦
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG4 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w))
            (coupledInvHatGrad k N V₄ (0, G₂) (ε, (0, G₂))) p' q' e f *
          partial2 (partial2 (fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)) g h)
            e f (0, G₂) * G₂M g r * G₂M h s) 0 = 0 := by
  intro G₂M
  have hg4_d (e f : Fin p) : DifferentiableAt ℝ (fun ε : ℝ ↦
      paramG4 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w))
        (coupledInvHatGrad k N V₄ (0, G₂) (ε, (0, G₂))) p' q' e f) 0 :=
    (contDiffAt_paramG4_fixed_G2_zero (by omega : 4 ≤ k) hN V₄ hG₂ p' q' e f).differentiableAt
      (by exact_mod_cast (by omega : k - 4 ≠ 0))
  have hL2_d (g h e f : Fin p) : DifferentiableAt ℝ (fun ε : ℝ ↦
      partial2 (partial2 (fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)) g h) e f (0, G₂)) 0 :=
    (contDiffAt_partial2_partial2_fixed_G2_zero (by omega : 2 ≤ k) hN V₄ hG₂ g h e
      f).differentiableAt (by exact_mod_cast (by omega : k - 2 ≠ 0))
  rw [deriv_sum4 fun e f g h ↦ (((hg4_d e f).fun_mul (hL2_d g h e f)).mul_const _).mul_const _]
  refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun f _ ↦
    Finset.sum_eq_zero fun g _ ↦ Finset.sum_eq_zero fun h _ ↦ ?_
  have hg0 := paramG4_fixed_G2_zero (by omega : 2 ≤ k) hN V₄ hG₂ p' q' e f
  have hL0 := partial2_partial2_Lambda2IntCoupled_zero (by omega : 2 ≤ k) hN V₄
    (show (((0 : FieldSpace p), G₂).2 : Matrix (Fin p) (Fin p) ℝ).PosDef from hG₂) e f g h
  have hd := (((hg4_d e f).hasDerivAt.fun_mul (hL2_d g h e f).hasDerivAt).mul_const
    (G₂M g r)).mul_const (G₂M h s)
  rw [hd.deriv, hg0, hL0]; ring

private lemma fig16_t_channel_eq {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsSymm4Tensor V₄) (G₂M : Matrix (Fin p) (Fin p) ℝ)
    (hsym : ∀ i j : Fin p, G₂M i j = G₂M j i) (a b c d : Fin p) :
    (∑ e, ∑ f, ∑ g, ∑ h, ∑ j, ∑ k', ∑ l, ∑ m,
        V₄ e f g h * V₄ j k' l m * G₂M b e * G₂M d f * G₂M g j * G₂M h k' *
          G₂M a l * G₂M c m) =
      ∑ e, ∑ f, ∑ g, ∑ h, ∑ j, ∑ k', ∑ l, ∑ m,
        V₄ e f g h * V₄ j k' l m * G₂M a e * G₂M c f * G₂M g j * G₂M h k' *
          G₂M b l * G₂M d m := by
  have h1 : (∑ e, ∑ f, ∑ g, ∑ h, ∑ j, ∑ k', ∑ l, ∑ m,
        V₄ e f g h * V₄ j k' l m * G₂M b e * G₂M d f * G₂M g j * G₂M h k' *
          G₂M a l * G₂M c m) =
      ∑ e, ∑ f, ∑ g, ∑ h, ∑ j, ∑ k', ∑ l, ∑ m,
        V₄ l m j k' * V₄ g h e f * G₂M a l * G₂M c m * G₂M j g * G₂M k' h *
          G₂M b e * G₂M d f := by
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦
      Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k' _ ↦
      Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← hV₄.swap_pairs e f g h, ← hV₄.swap_pairs j k' l m, hsym g j, hsym h k']; ring
  have h2 := sum8_swap_4_4 (fun e f g h j k' l m ↦
    V₄ l m j k' * V₄ g h e f * G₂M a l * G₂M c m * G₂M j g * G₂M k' h * G₂M b e * G₂M d f)
  have h3 := sum4_swap_front2 (fun j k' l m ↦ ∑ e, ∑ f, ∑ g, ∑ h,
    V₄ l m j k' * V₄ g h e f * G₂M a l * G₂M c m * G₂M j g * G₂M k' h * G₂M b e * G₂M d f)
  have h4 := Finset.sum_congr rfl fun l (_ : l ∈ Finset.univ) ↦
    Finset.sum_congr rfl fun m (_ : m ∈ Finset.univ) ↦
    Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦
    Finset.sum_congr rfl fun k' (_ : k' ∈ Finset.univ) ↦ sum4_swap_front2 (fun e f g h ↦
      V₄ l m j k' * V₄ g h e f * G₂M a l * G₂M c m * G₂M j g * G₂M k' h * G₂M b e * G₂M d f)
  exact h1.trans (h2.trans (h3.trans h4))

private lemma fig16_u_channel_eq {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ}
    (hV₄ : IsSymm4Tensor V₄) (G₂M : Matrix (Fin p) (Fin p) ℝ) (a b c d : Fin p) :
    (∑ e, ∑ f, ∑ g, ∑ h, ∑ j, ∑ k', ∑ l, ∑ m,
        V₄ e f g h * V₄ j k' l m * G₂M a e * G₂M d f * G₂M g j * G₂M h k' *
          G₂M c l * G₂M b m) =
      ∑ e, ∑ f, ∑ g, ∑ h, ∑ j, ∑ k', ∑ l, ∑ m,
        V₄ e f g h * V₄ j k' l m * G₂M a e * G₂M d f * G₂M g j * G₂M h k' *
          G₂M b l * G₂M c m := by
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦
    Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hV₄.swap23 j k' l m]; ring

/-- First-order parquet consistency at `ε = 0` (`5 ≤ k`, `Fig. 17`): the first `ε`-derivative
of the right-hand side of `coupled_parquetEquation_near_zero` equals `∑ V₄ G₂^4`, matching
`deriv_coupling_paramG4_fixed_G2_zero`. -/
theorem parquet_first_order_consistency_zero {k : ℕ} (hk : 5 ≤ k) {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {G₂ : SymMat p} (hG₂ : (G₂ : Matrix (Fin p) (Fin p) ℝ).PosDef) (a b c d : Fin p) :
    let G₂M : Matrix (Fin p) (Fin p) ℝ := (G₂ : Matrix (Fin p) (Fin p) ℝ)
    deriv (fun ε : ℝ ↦
      let Wε := fun w : ParamSpace p ↦ phi4CoupledFreeEnergy k N V₄ (ε, w)
      let zε := coupledInvHatGrad k N V₄ (0, G₂) (ε, (0, G₂))
      let L2 := fun y : ParamSpace p ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        G₂M a e * G₂M b f *
          partial1 (partial1 (partial1 (partial1 L2 e) f) g) h (0, G₂) *
          G₂M g c * G₂M h d +
      2 * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG4 Wε zε b d e f * partial2 (partial2 L2 g h) e f (0, G₂) *
          G₂M g a * G₂M h c +
      2 * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG4 Wε zε a b e f * partial2 (partial2 L2 g h) e f (0, G₂) *
          G₂M g c * G₂M h d +
      2 * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG4 Wε zε a d e f * partial2 (partial2 L2 g h) e f (0, G₂) *
          G₂M g c * G₂M h b) 0 =
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        V₄ e f g h * G₂M a e * G₂M b f * G₂M c g * G₂M d h := by
  intro G₂M
  let T₀ : ℝ → ℝ := fun ε ↦ ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
    G₂M a e * G₂M b f * partial1 (partial1 (partial1 (partial1
      (fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)) e) f) g) h (0, G₂) *
      G₂M g c * G₂M h d
  let B (p' q' r s : Fin p) (ε : ℝ) : ℝ :=
    ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
      paramG4 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w))
          (coupledInvHatGrad k N V₄ (0, G₂) (ε, (0, G₂))) p' q' e f *
        partial2 (partial2 (fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)) g h)
          e f (0, G₂) * G₂M g r * G₂M h s
  have hL14_d (e f g h : Fin p) : DifferentiableAt ℝ (fun ε : ℝ ↦
      partial1 (partial1 (partial1 (partial1
        (fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)) e) f) g) h (0, G₂)) 0 :=
    (contDiffAt_partial1_four_fixed_G2_zero (by omega : 4 ≤ k) hN V₄ hG₂ e f g
      h).differentiableAt (by exact_mod_cast (by omega : k - 4 ≠ 0))
  have hT₀_d : DifferentiableAt ℝ T₀ 0 :=
    DifferentiableAt.fun_sum fun e _ ↦ DifferentiableAt.fun_sum fun f _ ↦
      DifferentiableAt.fun_sum fun g _ ↦ DifferentiableAt.fun_sum fun h _ ↦
        ((((hL14_d e f g h).const_mul _).mul_const _).mul_const _)
  have hB_d (p' q' r s : Fin p) : DifferentiableAt ℝ (B p' q' r s) 0 :=
    (contDiffAt_g4_partial2_contract (by omega : 4 ≤ k) hN V₄ hG₂ p' q' r s).differentiableAt
      (by exact_mod_cast (by omega : k - 4 ≠ 0))
  have hsum_d : deriv (fun ε ↦ T₀ ε + 2 * B b d a c ε + 2 * B a b c d ε + 2 * B a d c b ε) 0 =
      deriv T₀ 0 + 2 * deriv (B b d a c) 0 + 2 * deriv (B a b c d) 0 + 2 * deriv (B a d c b) 0 :=
    ((((hT₀_d.hasDerivAt.fun_add ((hB_d b d a c).hasDerivAt.const_mul 2)).fun_add
      ((hB_d a b c d).hasDerivAt.const_mul 2)).fun_add
      ((hB_d a d c b).hasDerivAt.const_mul 2)).deriv).trans (by ring)
  have hsym (i j : Fin p) : G₂M i j = G₂M j i := coe_symMat_symm G₂ i j
  have hT₀_eval : deriv T₀ 0 =
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        V₄ e f g h * G₂M a e * G₂M b f * G₂M c g * G₂M d h := by
    change deriv (fun ε ↦ ∑ e, ∑ f, ∑ g, ∑ h, _) 0 = _
    rw [deriv_sum4 fun e f g h ↦ (((hL14_d e f g h).const_mul _).mul_const _).mul_const _]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦
      Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
    have hconst : (fun ε : ℝ ↦ G₂M a e * G₂M b f * partial1 (partial1 (partial1 (partial1
        (fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)) e) f) g) h (0, G₂) *
        G₂M g c * G₂M h d) = fun ε ↦ (G₂M a e * G₂M b f * G₂M g c * G₂M h d) *
          partial1 (partial1 (partial1 (partial1 (fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y))
            e) f) g) h (0, G₂) := by ext ε; ring
    rw [hconst, deriv_const_mul _ (hL14_d e f g h),
      deriv_coupling_partial1_four_Lambda2IntCoupled_zero hk hN hV₄
        (show (((0 : FieldSpace p), G₂).2 : Matrix (Fin p) (Fin p) ℝ).PosDef from hG₂) e f g h,
      hsym g c, hsym h d]
    ring
  change deriv (fun ε ↦ T₀ ε + 2 * B b d a c ε + 2 * B a b c d ε + 2 * B a d c b ε) 0 = _
  rw [hsum_d, hT₀_eval, deriv_g4_partial2_contract_zero hk hN V₄ hG₂ b d a c,
    deriv_g4_partial2_contract_zero hk hN V₄ hG₂ a b c d,
    deriv_g4_partial2_contract_zero hk hN V₄ hG₂ a d c b]
  ring

/-- Vanishing of the `O(V₄²)` second-order coupling derivative of `∂₁^e ∂₁^f ∂₁^g ∂₁^h Λ₂^{int}`
at `ε = 0` and `G₁ = 0` (`6 ≤ k`, with the `1 / 2` Taylor factor). -/
theorem half_deriv2_coupling_partial1_four_Lambda2IntCoupled_zero {k : ℕ} (hk : 6 ≤ k)
    {N : ℝ} (hN : 0 < N) {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {G₂ : SymMat p} (hG₂ : (G₂ : Matrix (Fin p) (Fin p) ℝ).PosDef) (e f g h : Fin p) :
    (1 / 2 : ℝ) * deriv (fun s : ℝ ↦ deriv (fun ε : ℝ ↦
      partial1 (partial1 (partial1 (partial1
        (fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)) e) f) g) h (0, G₂)) s) 0 = 0 := by
  let G₂M : Matrix (Fin p) (Fin p) ℝ := (G₂ : Matrix (Fin p) (Fin p) ℝ)
  have hsym (i j : Fin p) : G₂M i j = G₂M j i := coe_symMat_symm G₂ i j
  let L14 (e' f' g' h' : Fin p) (ε : ℝ) : ℝ :=
    partial1 (partial1 (partial1 (partial1
      (fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)) e') f') g') h' (0, G₂)
  let H (e' f' g' h' : Fin p) : ℝ :=
    (1 / 2 : ℝ) * deriv (fun s : ℝ ↦ deriv (fun ε : ℝ ↦ L14 e' f' g' h' ε) s) 0
  obtain ⟨η, hη, hpar⟩ := coupled_parquetEquation_near_zero (by omega : 4 ≤ k) hN V₄ hG₂
  have hle : (2 : ℕ∞ω) ≤ ((k - 4 : ℕ) : ℕ∞ω) := by exact_mod_cast (by omega : 2 ≤ k - 4)
  have hT0_zero (a b c d : Fin p) :
      (∑ e' : Fin p, ∑ f' : Fin p, ∑ g' : Fin p, ∑ h' : Fin p,
        G₂M a e' * G₂M b f' * H e' f' g' h' * G₂M c g' * G₂M d h') = 0 := by
    let LHS : ℝ → ℝ := fun ε ↦ paramG4 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w))
      (coupledInvHatGrad k N V₄ (0, G₂) (ε, (0, G₂))) a b c d
    let T₀ : ℝ → ℝ := fun ε ↦ ∑ e' : Fin p, ∑ f' : Fin p, ∑ g' : Fin p, ∑ h' : Fin p,
      G₂M a e' * G₂M b f' * L14 e' f' g' h' ε * G₂M g' c * G₂M h' d
    let B (p' q' r s : Fin p) (ε : ℝ) : ℝ :=
      ∑ e' : Fin p, ∑ f' : Fin p, ∑ g' : Fin p, ∑ h' : Fin p,
        paramG4 (fun w ↦ phi4CoupledFreeEnergy k N V₄ (ε, w))
            (coupledInvHatGrad k N V₄ (0, G₂) (ε, (0, G₂))) p' q' e' f' *
          partial2 (partial2 (fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)) g' h')
            e' f' (0, G₂) * G₂M g' r * G₂M h' s
    have hL14_cd (e' f' g' h' : Fin p) : ContDiffAt ℝ 2 (L14 e' f' g' h') 0 :=
      (contDiffAt_partial1_four_fixed_G2_zero (by omega : 4 ≤ k) hN V₄ hG₂ e' f' g' h').of_le hle
    have hT0_cd : ContDiffAt ℝ 2 T₀ 0 := ContDiffAt.sum fun e' _ ↦ ContDiffAt.sum fun f' _ ↦
      ContDiffAt.sum fun g' _ ↦ ContDiffAt.sum fun h' _ ↦
        (((contDiffAt_const.mul (hL14_cd e' f' g' h')).mul contDiffAt_const).mul contDiffAt_const)
    have hB_cd (p' q' r s : Fin p) : ContDiffAt ℝ 2 (B p' q' r s) 0 :=
      (contDiffAt_g4_partial2_contract (by omega : 4 ≤ k) hN V₄ hG₂ p' q' r s).of_le hle
    have hev_eq : LHS =ᶠ[𝓝 0]
        fun ε ↦ T₀ ε + 2 * B b d a c ε + 2 * B a b c d ε + 2 * B a d c b ε := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hη) hη] with ε hε
      exact hpar ε hε a b c d
    have hev_d1 : (fun s ↦ deriv LHS s) =ᶠ[𝓝 0] fun s ↦
        deriv T₀ s + 2 * deriv (B b d a c) s + 2 * deriv (B a b c d) s +
          2 * deriv (B a d c b) s := by
      have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ T₀ s :=
        ((hT0_cd.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono fun _ h ↦
          h.differentiableAt one_ne_zero
      have h2 (p' q' r s : Fin p) : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (B p' q' r s) t :=
        (((hB_cd p' q' r s).of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)).mono
          fun _ h ↦ h.differentiableAt one_ne_zero
      filter_upwards [hev_eq.eventuallyEq_nhds, h1, h2 b d a c, h2 a b c d, h2 a d c b] with
        t ht hdt hb1 hb2 hb3
      rw [ht.deriv_eq, ((((hdt.hasDerivAt.fun_add (hb1.hasDerivAt.const_mul 2)).fun_add
        (hb2.hasDerivAt.const_mul 2)).fun_add (hb3.hasDerivAt.const_mul 2)).deriv)]
    have hdT0 : DifferentiableAt ℝ (deriv T₀) 0 :=
      (contDiffAt_deriv hT0_cd).differentiableAt one_ne_zero
    have hdB (p' q' r s : Fin p) : DifferentiableAt ℝ (deriv (B p' q' r s)) 0 :=
      (contDiffAt_deriv (hB_cd p' q' r s)).differentiableAt one_ne_zero
    have hd2_eq : (1 / 2 : ℝ) * deriv (fun s ↦ deriv LHS s) 0 =
        (1 / 2 : ℝ) * deriv (fun s ↦ deriv T₀ s) 0 +
          2 * ((1 / 2 : ℝ) * deriv (fun s ↦ deriv (B b d a c) s) 0) +
          2 * ((1 / 2 : ℝ) * deriv (fun s ↦ deriv (B a b c d) s) 0) +
          2 * ((1 / 2 : ℝ) * deriv (fun s ↦ deriv (B a d c b) s) 0) := by
      rw [hev_d1.deriv_eq,
        ((((hdT0.hasDerivAt.fun_add ((hdB b d a c).hasDerivAt.const_mul 2)).fun_add
          ((hdB a b c d).hasDerivAt.const_mul 2)).fun_add
          ((hdB a d c b).hasDerivAt.const_mul 2)).deriv)]
      ring
    have hLHS := half_deriv2_coupling_paramG4_fixed_G2_zero hk hN hV₄ hG₂ a b c d
    have hBs := fig16_g4_contract_partial2_partial2_zero hk hN hV₄ hG₂ a b c d
    have hBt := fig16_g4_contract_partial2_partial2_zero hk hN hV₄ hG₂ b d a c
    have hBu := fig16_g4_contract_partial2_partial2_zero hk hN hV₄ hG₂ a d c b
    dsimp only [LHS, G₂M] at hLHS; dsimp only [B, G₂M] at hBs hBt hBu
    rw [fig16_t_channel_eq hV₄ G₂M hsym a b c d] at hBt
    rw [fig16_u_channel_eq hV₄ G₂M a b c d] at hBu
    have hT0_half : (1 / 2 : ℝ) * deriv (fun s ↦ deriv T₀ s) 0 = 0 := by
      linarith [hd2_eq, hLHS, hBs, hBt, hBu]
    have hT0_cd4 (e' f' g' h' : Fin p) : ContDiffAt ℝ 2 (fun ε ↦
        G₂M a e' * G₂M b f' * L14 e' f' g' h' ε * G₂M g' c * G₂M h' d) 0 :=
      (((contDiffAt_const.mul (hL14_cd e' f' g' h')).mul contDiffAt_const).mul contDiffAt_const)
    have hT0_d2 := deriv2_sum4 hT0_cd4
    have hT0_term (e' f' g' h' : Fin p) : (1 / 2 : ℝ) * deriv (fun s ↦ deriv (fun ε ↦
        G₂M a e' * G₂M b f' * L14 e' f' g' h' ε * G₂M g' c * G₂M h' d) s) 0 =
        G₂M a e' * G₂M b f' * H e' f' g' h' * G₂M c g' * G₂M d h' := by
      have hconst : (fun ε ↦ G₂M a e' * G₂M b f' * L14 e' f' g' h' ε * G₂M g' c * G₂M h' d) =
          fun ε ↦ (G₂M a e' * G₂M b f' * G₂M g' c * G₂M h' d) * L14 e' f' g' h' ε := by
        ext ε; ring
      have hc1 : deriv (fun s ↦ deriv (fun ε ↦ (G₂M a e' * G₂M b f' * G₂M g' c * G₂M h' d) *
          L14 e' f' g' h' ε) s) 0 = (G₂M a e' * G₂M b f' * G₂M g' c * G₂M h' d) *
          deriv (fun s ↦ deriv (fun ε ↦ L14 e' f' g' h' ε) s) 0 := by
        simp_rw [deriv_const_mul_field]
      rw [hconst, hc1, hsym g' c, hsym h' d]
      dsimp only [H]; ring
    have hpush : (1 / 2 : ℝ) * deriv (fun s ↦ deriv T₀ s) 0 =
        ∑ e' : Fin p, ∑ f' : Fin p, ∑ g' : Fin p, ∑ h' : Fin p,
          G₂M a e' * G₂M b f' * H e' f' g' h' * G₂M c g' * G₂M d h' := by
      change (1 / 2 : ℝ) * deriv (fun s ↦ deriv (fun ε ↦ ∑ e', ∑ f', ∑ g', ∑ h', _) s) 0 = _
      rw [hT0_d2]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e' _ ↦ Finset.sum_congr rfl fun f' _ ↦
        Finset.sum_congr rfl fun g' _ ↦ Finset.sum_congr rfl fun h' _ ↦ hT0_term e' f' g' h'
    rw [← hpush, hT0_half]
  let H2 (c d e' f' : Fin p) : ℝ :=
    ∑ g' : Fin p, ∑ h' : Fin p, G₂M c g' * G₂M d h' * H e' f' g' h'
  have hH2 (c d e' f' : Fin p) : H2 c d e' f' = 0 := by
    refine matrix_bilin_eq_zero_of_posDef hG₂ (H2 c d) (fun a b ↦ ?_) e' f'
    have heq : (∑ e'' : Fin p, ∑ f'' : Fin p, G₂M a e'' * G₂M b f'' * H2 c d e'' f'') =
        ∑ e'' : Fin p, ∑ f'' : Fin p, ∑ g' : Fin p, ∑ h' : Fin p,
          G₂M a e'' * G₂M b f'' * H e'' f'' g' h' * G₂M c g' * G₂M d h' := by
      refine Finset.sum_congr rfl fun e'' _ ↦ Finset.sum_congr rfl fun f'' _ ↦ ?_
      dsimp only [H2]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun g' _ ↦ Finset.sum_congr rfl fun h' _ ↦ by ring
    rw [heq]
    exact hT0_zero a b c d
  exact matrix_bilin_eq_zero_of_posDef hG₂ (H e f) (fun c d ↦ hH2 c d e f) g h

/-- Vanishing of the `O(V₄²)` second-order coupling derivative of `∂₁^e ∂₁^f ∂₁^g ∂₁^h Λ₂^{int}`
at `ε = 0` and `G₁ = 0` (`6 ≤ k`, without the `1 / 2` Taylor factor). -/
theorem deriv2_coupling_partial1_four_Lambda2IntCoupled_zero {k : ℕ} (hk : 6 ≤ k)
    {N : ℝ} (hN : 0 < N) {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsSymm4Tensor V₄)
    {G₂ : SymMat p} (hG₂ : (G₂ : Matrix (Fin p) (Fin p) ℝ).PosDef) (e f g h : Fin p) :
    deriv (fun s : ℝ ↦ deriv (fun ε : ℝ ↦
      partial1 (partial1 (partial1 (partial1
        (fun y ↦ Lambda2IntCoupled k N V₄ (0, G₂) (ε, y)) e) f) g) h (0, G₂)) s) 0 = 0 := by
  have h0 := half_deriv2_coupling_partial1_four_Lambda2IntCoupled_zero hk hN hV₄ hG₂ e f g h
  linarith

end ParquetConsistency

end Papers.arxiv_2305_16050
