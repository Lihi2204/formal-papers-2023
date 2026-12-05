module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Fernanda Torres, "A
   nonautonomous $C^r-$topological equivalence involving contractions and unbounded
   nonlinearities", arXiv:2310.09936v1, https://arxiv.org/abs/2310.09936. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09936.Defs
public import Papers.arxiv_2310_09936.FlowExtension
public import Papers.arxiv_2310_09936.YFlowBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Half-Line Uniqueness and Boundary Differentiation Helpers

This module establishes `ℝ⁺`-uniqueness for linear and nonlinear solutions and the local Lipschitz
comparison helper `hasDerivAt_zero_of_norm_le` at `t = 0`, for Álvaro Castañeda and Fernanda
Torres, *A nonautonomous $C^r-$topological equivalence involving contractions and unbounded
nonlinearities* (`arXiv:2310.09936v1`), using only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_09936.phiExt_eq_of_hasDerivAt_Ici`,
  `Papers.arxiv_2310_09936.yFlow_eq_of_hasDerivAt_Ici`: `ℝ⁺`-uniqueness for linear and
  nonlinear flows.
* `Papers.arxiv_2310_09936.hasDerivAt_zero_of_norm_le`: two-sided differentiation helper at `0`.
-/

public section

open Filter MeasureTheory Set Topology

noncomputable section

namespace Papers.arxiv_2310_09936

/-- Uniqueness on `ℝ⁺` for linear solutions `x' = A(t) x`. -/
theorem phiExt_eq_of_hasDerivAt_Ici {n : ℕ} {A : ℝ → LinOp n} {α ε : ℝ}
    (hA : ContinuousOn A (Ici (0 : ℝ))) (hε : 0 < ε) {x : ℝ → Vec n}
    (hx : ∀ t : ℝ, 0 ≤ t → HasDerivAt x (A t (x t) + 0) t) {s : ℝ} (hs : 0 ≤ s) :
    x s = phiExt A α ε s 0 (x 0) := by
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) s,
      HasDerivAt (fun σ ↦ phiExt A α ε s σ (x σ)) 0 u := fun u hu ↦ by
    rw [uIcc_of_le hs] at hu
    have hx' := hx u hu.1; rw [add_zero] at hx'
    refine (hasDerivAt_phiExt_apply_fun hA hε hx').congr_deriv ?_
    rw [extA_of_nonneg A α ε hu.1, sub_self, map_zero]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (continuous_const.intervalIntegrable 0 s)
  rw [intervalIntegral.integral_zero, phiExt_self hA hε s, ContinuousLinearMap.id_apply] at hftc
  exact sub_eq_zero.mp hftc.symm

/-- Uniqueness on `ℝ⁺` for nonlinear solutions `y' = A(t) y + f₀(t, y)`. -/
theorem yFlow_eq_of_hasDerivAt_Ici {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε γ₀ : ℝ} (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hε : 0 < ε) {y : ℝ → Vec n}
    (hy : ∀ t : ℝ, 0 ≤ t → HasDerivAt y (A t (y t) + f₀ t (y t)) t) {s : ℝ} (hs : 0 ≤ s) :
    y s = yFlow A f₀ α ε s 0 (y 0) := by
  obtain ⟨_, hγ₀, hf_lip⟩ := (satisfiesP2_iff f₀ γ₀).mp hP2
  set d : ℝ → Vec n := fun u ↦ y u - yFlow A f₀ α ε u 0 (y 0)
  set d' : ℝ → Vec n := fun u ↦ (A u (y u) + f₀ u (y u)) -
    (A u (yFlow A f₀ α ε u 0 (y 0)) + f₀ u (yFlow A f₀ α ε u 0 (y 0)))
  have hy_cont : ContinuousOn y (Ici (0 : ℝ)) := fun t ht ↦
    (hy t ht).continuousAt.continuousWithinAt
  have hd_cont : ContinuousOn d (Icc 0 s) := (hy_cont.mono Icc_subset_Ici_self).sub
    ((continuous_yFlow (α := α) hA.continuous_A.continuousOn hP2 hε).comp
      (continuous_id.prodMk (continuous_const.prodMk continuous_const))).continuousOn
  have hd_deriv : ∀ u ∈ Ico (0 : ℝ) s, HasDerivWithinAt d (d' u) (Ici u) u := fun u hu ↦ by
    have hd_flow := hasDerivAt_yFlow (α := α) hA.continuous_A.continuousOn hP2 hε u 0 (y 0)
    rw [extA_of_nonneg A α ε hu.1, extF_of_nonneg f₀ ε hu.1] at hd_flow
    exact ((hy u hu.1).sub hd_flow).hasDerivWithinAt
  have hd_bound : ∀ u ∈ Ico (0 : ℝ) s, ‖d' u‖ ≤ (M + γ₀) * ‖d u‖ := fun u hu ↦ by
    have hrew : d' u = A u (d u) + (f₀ u (y u) - f₀ u (yFlow A f₀ α ε u 0 (y 0))) := by
      simp only [d', d, map_sub]; abel
    rw [hrew]
    calc ‖A u (d u) + (f₀ u (y u) - f₀ u (yFlow A f₀ α ε u 0 (y 0)))‖
        ≤ ‖A u (d u)‖ + ‖f₀ u (y u) - f₀ u (yFlow A f₀ α ε u 0 (y 0))‖ := norm_add_le _ _
      _ ≤ ‖A u‖ * ‖d u‖ + γ₀ * ‖d u‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm _ _) (hf_lip u hu.1 _ _)
      _ ≤ M * ‖d u‖ + γ₀ * ‖d u‖ := by gcongr; exact hA.norm_le hu.1
      _ = (M + γ₀) * ‖d u‖ := by ring
  exact sub_eq_zero.mp (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    hd_cont hd_deriv (by simp [d]) hd_bound s ⟨hs, le_rfl⟩)

/-- Helper for two-sided differentiation at `t = 0` from a local Lipschitz comparison to a
function with zero derivative at `0`. -/
theorem hasDerivAt_zero_of_norm_le {n : ℕ} {e z : ℝ → Vec n} {x₀ : Vec n} {C : ℝ}
    (_hC : 0 ≤ C) (hz0 : z 0 = x₀) (hz : HasDerivAt z 0 0) (he0 : e 0 = 0)
    (hle : ∀ᶠ s in 𝓝 (0 : ℝ), ‖e s‖ ≤ C * ‖z s - x₀‖) : HasDerivAt e 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope] at hz ⊢
  have hnorm : Tendsto (fun s : ℝ ↦ C * ‖slope z 0 s‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa using hz.norm.const_mul C
  refine squeeze_zero_norm' ?_ hnorm
  filter_upwards [nhdsWithin_le_nhds hle, self_mem_nhdsWithin] with s hs _
  simp only [slope_def_module, he0, hz0, sub_zero, norm_smul, Real.norm_eq_abs, abs_inv]
  exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ |s|⁻¹)).trans_eq (by ring)

end Papers.arxiv_2310_09936

end
