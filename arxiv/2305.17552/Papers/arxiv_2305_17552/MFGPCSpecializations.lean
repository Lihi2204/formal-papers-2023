module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Udaya Ghai, Arushi Gupta, Wenhan Xia, Karan
   Singh, Elad Hazan, "Online Nonstochastic Model-Free Reinforcement Learning", arXiv:2305.17552
   (v1), https://arxiv.org/abs/2305.17552. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Optimization.Control.Disturbance.Basic
public import Papers.arxiv_2305_17552.BanditGPC
public import Papers.arxiv_2305_17552.BanditGPCProb
public import Papers.arxiv_2305_17552.BanditGPCTunedConsts
public import Papers.arxiv_2305_17552.ErrataCounterexamples
public import Papers.arxiv_2305_17552.MFGPCReduction
public import Papers.arxiv_2305_17552.MFGPCRegret
public import Papers.arxiv_2305_17552.PseudoDisturbance
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Papers.arxiv_2305_17552.BanditGPCRegret
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MF-GPC Specializations to PD Class II/III and Joint Witness (`lem:pd2`, `lem:pd3`)

Specializations of the MF-GPC regret bounds from `Papers.arxiv_2305_17552.MFGPCRegret` to
Pseudo-Disturbance Class II (vector value functions, `lem:pd2`) and Pseudo-Disturbance Class III
(exact simulator, `lem:pd3`), together with a concrete non-degenerate `Fin 2` joint witness.

## Main declarations

- `Papers.arxiv_2305_17552.pd2Matrix`, `Papers.arxiv_2305_17552.pd2Matrix_def`: closed-loop
  PD Class II similarity matrix `γ • (Lmat * (1 - γ • (A - B Kpi))⁻¹)`.
- `Papers.arxiv_2305_17552.mfgpc_pd2_regret_convex`,
  `Papers.arxiv_2305_17552.mfgpc_pd2_regret_smooth`: specializations to PD Class II (`lem:pd2`)
  using `pd2Signal_eq_mulVec` and `isUnit_pd2Matrix_of_isUnit`.
- `Papers.arxiv_2305_17552.mfgpc_pd3_regret_convex`,
  `Papers.arxiv_2305_17552.mfgpc_pd3_regret_smooth`: specializations to PD Class III (`lem:pd3`)
  for an exact simulator (`fSim = f`).
- `Papers.arxiv_2305_17552.exists_mfgpc_fin2_witness`: concrete non-degenerate `Fin 2` witness
  with non-diagonal `Tmat` jointly satisfying all MF-GPC and PD Class II hypotheses.

## Source correspondence

- `signals.tex`: `\label{lem:pd2}` (lines 76--83), `\label{lem:pd3}`
  (lines 96--98).
- `algorithm.tex`: `\label{algo:generic}` and `\label{thm}`
  (lines 13--49).

## Formalization notes

See `Papers/arxiv_2305_17552/README.md` (`## Formalization Notes`, Item 1 on comparator-set and
step-size scaling and
Item 6 on the discount factor `γ` in `\label{lem:pd2}`).
-/

public section

namespace Papers.arxiv_2305_17552

open Filter Finset MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator RealInnerProductSpace Topology

/-! ### 1. Specializations to PD Class II (`lem:pd2`) and PD Class III (`lem:pd3`) -/

section PD2AndPD3Specializations

/-- Closed-loop PD Class II linear transformation matrix `γ • (Lmat * (1 - γ • (A - B Kpi))⁻¹)`
(`lem:pd2`). -/
@[expose] noncomputable def pd2Matrix {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (Kpi : Matrix (Fin du) (Fin dx) ℝ) (Lmat : Matrix (Fin dx) (Fin dx) ℝ) (γ : ℝ) :
    Matrix (Fin dx) (Fin dx) ℝ :=
  γ • (Lmat * (1 - γ • (plant.A - plant.B * Kpi))⁻¹)

/-- Definitional unfolding of `pd2Matrix`. -/
theorem pd2Matrix_def {dx du : ℕ} (plant : Optimization.LinearPlant dx du)
    (Kpi : Matrix (Fin du) (Fin dx) ℝ) (Lmat : Matrix (Fin dx) (Fin dx) ℝ) (γ : ℝ) :
    pd2Matrix plant Kpi Lmat γ =
      γ • (Lmat * (1 - γ • (plant.A - plant.B * Kpi))⁻¹) := rfl

private lemma l2_opNorm_one_eq_one {dx : ℕ} [NeZero dx] :
    ‖(1 : Matrix (Fin dx) (Fin dx) ℝ)‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro _; simp
  · let e₀ : EuclideanSpace ℝ (Fin dx) := EuclideanSpace.single ⟨0, NeZero.pos dx⟩ (1 : ℝ)
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    calc (1 : ℝ) = ‖Optimization.matMulVecEuc (1 : Matrix (Fin dx) (Fin dx) ℝ) e₀‖ := by
          rw [Optimization.one_matMulVecEuc, he₀]
      _ ≤ ‖(1 : Matrix (Fin dx) (Fin dx) ℝ)‖ * ‖e₀‖ := Optimization.norm_matMulVecEuc_le 1 e₀
      _ = ‖(1 : Matrix (Fin dx) (Fin dx) ℝ)‖ := by rw [he₀, mul_one]

private lemma condMat_one_eq_one {dx : ℕ} [NeZero dx] :
    condMat (1 : Matrix (Fin dx) (Fin dx) ℝ) = 1 := by
  rw [condMat_def, inv_one, l2_opNorm_one_eq_one, mul_one]

/-- **PD Class II Convex MF-GPC Expected Regret Bound (`lem:pd2`, `thm`)**: for a linear system
with Schur-stable closed-loop matrix `Aπ = A - B Kpi`, invertible linear readout `Lmat`, and
nonzero discount factor `0 < γ ≤ 1`, running MF-GPC on the deterministic PD-2 signal
`c(x_k) + γ V(x_{k+1}) - Q(x_k, u_k)` achieves `O(√(du dmin) T^(3/4))` expected regret with
prefactor polynomial in `condMat (pd2Matrix plant Kpi Lmat γ)`. -/
theorem mfgpc_pd2_regret_convex {T dx du h : ℕ} [NeZero dx] [NeZero du]
    (hT : 1 ≤ T) (hh : 1 ≤ h) (hhT : h - 1 ≤ T)
    (plant : Optimization.LinearPlant dx du) (Kpi : Matrix (Fin du) (Fin dx) ℝ)
    (Lmat : Matrix (Fin dx) (Fin dx) ℝ) (hLmat : IsUnit Lmat)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hγ_ne : γ ≠ 0)
    (hAπ : (plant.A - plant.B * Kpi).IsSchurStable)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (hc_conv : ∀ s, ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (hc_cd : ∀ s, ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (w : ℤ → EuclideanSpace ℝ (Fin dx))
    (x_next x : ℤ → EuclideanSpace ℝ (Fin dx)) (u : ℤ → EuclideanSpace ℝ (Fin du))
    (hdyn : ∀ k : ℤ, x_next k = Optimization.ldsNextState plant (x k) (u k) (w k))
    {κ α W C G D_xu : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hXD : stateEnvelope (√(condMat (pd2Matrix plant Kpi Lmat γ)) * κ) α W
      (√((du : ℝ) * ((min dx du : ℕ) : ℝ)) * (T : ℝ) ^ (-(1 / 4 : ℝ))) 1 ≤ D_xu)
    (hc_val : ∀ D : ℝ, 0 ≤ D → ∀ s x v, ‖x‖ ≤ D → ‖v‖ ≤ D → |c s x v| ≤ C * max (D ^ 2) 1)
    (hc_grad : ∀ D : ℝ, 0 ≤ D → ∀ s x v, ‖x‖ ≤ D → ‖v‖ ≤ D →
      ‖gradient (fun y ↦ c s y v) x‖ ≤ G * max D 1 ∧
        ‖gradient (fun u ↦ c s x u) v‖ ≤ G * max D 1)
    (hexp : 2 * (√(condMat (pd2Matrix plant Kpi Lmat γ)) * κ) ^ 3 * (T : ℝ) ≤
      Real.exp ((h - 1 : ℕ) * α))
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx))
    (hM₀ : M₀ ∈ frobEquiv h du dx ''
      dacComparatorSetScaled h dx du κ α ‖(pd2Matrix plant Kpi Lmat γ)⁻¹‖) :
    let Aπ := plant.A - plant.B * Kpi
    let Tmat := pd2Matrix plant Kpi Lmat γ
    let wHat : ℤ → EuclideanSpace ℝ (Fin dx) := fun k ↦
      pd2Signal γ (Optimization.matMulVecEuc Lmat) (vectorValueFun Aπ Lmat γ)
        (vectorQFun plant Aπ Lmat γ) (x_next k) (x k) (u k)
    let η : ℝ := (‖Tmat‖ ^ 2)⁻¹ *
      (√((min dx du : ℕ) : ℝ) / √(du : ℝ) * (T : ℝ) ^ (-(3 / 4 : ℝ)))
    let δ : ℝ := √((du : ℝ) * ((min dx du : ℕ) : ℝ)) * (T : ℝ) ^ (-(1 / 4 : ℝ))
    let hK := frobEquiv_dacComparatorSet_props h du dx hκ_one hα_le (norm_nonneg Tmat⁻¹)
    let K := frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α ‖Tmat⁻¹‖
    mfgpcExpectedCost T dx du h plant c w wHat K hK.1 hK.2.1 hK.2.2 M₀ η δ -
      dacComparatorInfCost T dx du h plant c w (Optimization.dacComparatorSet h dx du κ α) ≤
      banditGpcConvexPrefactor h (√(condMat Tmat) * κ) α W 1
          (C * (condMat Tmat) ^ 2) (G * (condMat Tmat) ^ 2) D_xu *
        √((du : ℝ) * ((min dx du : ℕ) : ℝ)) * (T : ℝ) ^ (3 / 4 : ℝ) := by
  intro Aπ Tmat wHat η δ hK K
  have hTmat : IsUnit Tmat := isUnit_pd2Matrix_of_isUnit Lmat hγ0 hγ1 hγ_ne hAπ hLmat
  have hwHat : ∀ k : ℤ, wHat k = Optimization.matMulVecEuc Tmat (w k) := fun k ↦ by
    dsimp only [wHat, Tmat]; rw [pd2Matrix_def, hdyn k]
    exact pd2Signal_eq_mulVec plant Lmat hγ0 hγ1 hAπ (x k) (u k) (w k)
  rw [mfgpcExpectedCost_def, dacComparatorInfCost_def]
  exact mfgpc_regret_convex hT hh hhT plant c hc_conv hc_cd w wHat hTmat hwHat
    hA hα_pos hα_le hκ_one hB hw hC hG hXD hc_val hc_grad hexp M₀ hM₀

/-- **PD Class II `L`-Smooth MF-GPC Expected Regret Bound (`lem:pd2`, `thm`)**: for a linear
system with Schur-stable closed-loop matrix `Aπ = A - B Kpi`, invertible linear readout `Lmat`, and
nonzero discount factor `0 < γ ≤ 1`, running MF-GPC on the deterministic PD-2 signal achieves
`O((du dmin T)^(2/3))` expected regret with prefactor polynomial in `condMat (pd2Matrix ...)`. -/
theorem mfgpc_pd2_regret_smooth {T dx du h : ℕ} [NeZero dx] [NeZero du]
    (hT : 1 ≤ T) (hh : 1 ≤ h) (hhT : h - 1 ≤ T)
    (plant : Optimization.LinearPlant dx du) (Kpi : Matrix (Fin du) (Fin dx) ℝ)
    (Lmat : Matrix (Fin dx) (Fin dx) ℝ) (hLmat : IsUnit Lmat)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hγ_ne : γ ≠ 0)
    (hAπ : (plant.A - plant.B * Kpi).IsSchurStable)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (hc_conv : ∀ s, ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (w : ℤ → EuclideanSpace ℝ (Fin dx))
    (x_next x : ℤ → EuclideanSpace ℝ (Fin dx)) (u : ℤ → EuclideanSpace ℝ (Fin du))
    (hdyn : ∀ k : ℤ, x_next k = Optimization.ldsNextState plant (x k) (u k) (w k))
    {κ α W C G L D_xu : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hXD : stateEnvelope (√(condMat (pd2Matrix plant Kpi Lmat γ)) * κ) α W
      (((du : ℝ) * ((min dx du : ℕ) : ℝ)) ^ (1 / 3 : ℝ) * (T : ℝ) ^ (-(1 / 6 : ℝ))) 1 ≤ D_xu)
    (hc_val : ∀ D : ℝ, 0 ≤ D → ∀ s x v, ‖x‖ ≤ D → ‖v‖ ≤ D → |c s x v| ≤ C * max (D ^ 2) 1)
    (hc_grad : ∀ D : ℝ, 0 ≤ D → ∀ s x v, ‖x‖ ≤ D → ‖v‖ ≤ D →
      ‖gradient (fun y ↦ c s y v) x‖ ≤ G * max D 1 ∧
        ‖gradient (fun u ↦ c s x u) v‖ ≤ G * max D 1)
    (hc_diff : ∀ s, Differentiable ℝ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (hc_lip : ∀ s, ∀ p q d : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du),
      |(fderiv ℝ (fun z ↦ c s z.1 z.2) p - fderiv ℝ (fun z ↦ c s z.1 z.2) q) d| ≤
        L * √(‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) * √(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2))
    (hexp : 2 * (√(condMat (pd2Matrix plant Kpi Lmat γ)) * κ) ^ 3 * (T : ℝ) ≤
      Real.exp ((h - 1 : ℕ) * α))
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx))
    (hM₀ : M₀ ∈ frobEquiv h du dx ''
      dacComparatorSetScaled h dx du κ α ‖(pd2Matrix plant Kpi Lmat γ)⁻¹‖) :
    let Aπ := plant.A - plant.B * Kpi
    let Tmat := pd2Matrix plant Kpi Lmat γ
    let wHat : ℤ → EuclideanSpace ℝ (Fin dx) := fun k ↦
      pd2Signal γ (Optimization.matMulVecEuc Lmat) (vectorValueFun Aπ Lmat γ)
        (vectorQFun plant Aπ Lmat γ) (x_next k) (x k) (u k)
    let η : ℝ := (‖Tmat‖ ^ 2)⁻¹ *
      (((min dx du : ℕ) : ℝ) ^ (1 / 3 : ℝ) / ((du : ℝ) ^ (2 / 3 : ℝ) * (T : ℝ) ^ (2 / 3 : ℝ)))
    let δ : ℝ := ((du : ℝ) * ((min dx du : ℕ) : ℝ)) ^ (1 / 3 : ℝ) * (T : ℝ) ^ (-(1 / 6 : ℝ))
    let hK := frobEquiv_dacComparatorSet_props h du dx hκ_one hα_le (norm_nonneg Tmat⁻¹)
    let K := frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α ‖Tmat⁻¹‖
    mfgpcExpectedCost T dx du h plant c w wHat K hK.1 hK.2.1 hK.2.2 M₀ η δ -
      dacComparatorInfCost T dx du h plant c w (Optimization.dacComparatorSet h dx du κ α) ≤
      banditGpcSmoothPrefactor h (√(condMat Tmat) * κ) α W 1
          (C * (condMat Tmat) ^ 2) (G * (condMat Tmat) ^ 2) (L * (condMat Tmat) ^ 2) D_xu *
        ((du : ℝ) * ((min dx du : ℕ) : ℝ) * (T : ℝ)) ^ (2 / 3 : ℝ) := by
  intro Aπ Tmat wHat η δ hK K
  have hTmat : IsUnit Tmat := isUnit_pd2Matrix_of_isUnit Lmat hγ0 hγ1 hγ_ne hAπ hLmat
  have hwHat : ∀ k : ℤ, wHat k = Optimization.matMulVecEuc Tmat (w k) := fun k ↦ by
    dsimp only [wHat, Tmat]; rw [pd2Matrix_def, hdyn k]
    exact pd2Signal_eq_mulVec plant Lmat hγ0 hγ1 hAπ (x k) (u k) (w k)
  rw [mfgpcExpectedCost_def, dacComparatorInfCost_def]
  exact mfgpc_regret_smooth hT hh hhT plant c hc_conv w wHat hTmat hwHat
    hA hα_pos hα_le hκ_one hB hw hC hG hXD hc_val hc_grad hc_diff hc_lip hexp M₀ hM₀

private lemma mfgpc_integral_eq_of_set_and_params {T dx du h : ℕ}
    (plant : Optimization.LinearPlant dx du)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (w wHat : ℤ → EuclideanSpace ℝ (Fin dx))
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin h × Fin du × Fin dx))} (hEq : K₁ = K₂)
    (h1 : K₁.Nonempty) (h2 : IsClosed K₁) (h3 : Convex ℝ K₁)
    (g1 : K₂.Nonempty) (g2 : IsClosed K₂) (g3 : Convex ℝ K₂)
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx)) {η₁ η₂ δ : ℝ} (hη : η₁ = η₂) :
    mfgpcExpectedCost T dx du h plant c w wHat K₁ h1 h2 h3 M₀ η₁ δ =
      mfgpcExpectedCost T dx du h plant c w wHat K₂ g1 g2 g3 M₀ η₂ δ := by
  subst hEq hη; rfl

/-- **PD Class III Convex MF-GPC Expected Regret Bound (`lem:pd3`, `thm`)**: for an exact
simulator `fSim = f_plant` (`pd3Signal fSim x_{k+1} x_k u_k = w_k`), running MF-GPC on the
canonical unscaled DAC comparator set `Optimization.dacComparatorSet` achieves
`banditGpcConvexPrefactor * √(du dmin) * T^(3/4)` expected regret. -/
theorem mfgpc_pd3_regret_convex {T dx du h : ℕ} [NeZero dx] [NeZero du]
    (hT : 1 ≤ T) (hh : 1 ≤ h) (hhT : h - 1 ≤ T)
    (plant : Optimization.LinearPlant dx du)
    (fSim : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dx))
    (hfSim : fSim = fun y v ↦
      Optimization.matMulVecEuc plant.A y + Optimization.matMulVecEuc plant.B v)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (hc_conv : ∀ s, ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (hc_cd : ∀ s, ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (w : ℤ → EuclideanSpace ℝ (Fin dx))
    (x_next x : ℤ → EuclideanSpace ℝ (Fin dx)) (u : ℤ → EuclideanSpace ℝ (Fin du))
    (hdyn : ∀ k : ℤ, x_next k = Optimization.ldsNextState plant (x k) (u k) (w k))
    {κ α W C G D_xu : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hXD : stateEnvelope κ α W (√((du : ℝ) * ((min dx du : ℕ) : ℝ)) * (T : ℝ) ^ (-(1 / 4 : ℝ))) 1 ≤
      D_xu)
    (hc_val : ∀ D : ℝ, 0 ≤ D → ∀ s x v, ‖x‖ ≤ D → ‖v‖ ≤ D → |c s x v| ≤ C * max (D ^ 2) 1)
    (hc_grad : ∀ D : ℝ, 0 ≤ D → ∀ s x v, ‖x‖ ≤ D → ‖v‖ ≤ D →
      ‖gradient (fun y ↦ c s y v) x‖ ≤ G * max D 1 ∧
        ‖gradient (fun u ↦ c s x u) v‖ ≤ G * max D 1)
    (hexp : 2 * κ ^ 3 * (T : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α))
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx))
    (hM₀ : M₀ ∈ frobEquiv h du dx '' Optimization.dacComparatorSet h dx du κ α) :
    let wHat : ℤ → EuclideanSpace ℝ (Fin dx) := fun k ↦ pd3Signal fSim (x_next k) (x k) (u k)
    let η : ℝ := √((min dx du : ℕ) : ℝ) / √(du : ℝ) * (T : ℝ) ^ (-(3 / 4 : ℝ))
    let δ : ℝ := √((du : ℝ) * ((min dx du : ℕ) : ℝ)) * (T : ℝ) ^ (-(1 / 4 : ℝ))
    let hK := frobEquiv_dacComparatorSet_unscaled_props h du dx hκ_one hα_le
    let K := frobEquiv h du dx '' Optimization.dacComparatorSet h dx du κ α
    mfgpcExpectedCost T dx du h plant c w wHat K hK.1 hK.2.1 hK.2.2 M₀ η δ -
      dacComparatorInfCost T dx du h plant c w (Optimization.dacComparatorSet h dx du κ α) ≤
      banditGpcConvexPrefactor h κ α W 1 C G D_xu *
        √((du : ℝ) * ((min dx du : ℕ) : ℝ)) * (T : ℝ) ^ (3 / 4 : ℝ) := by
  intro wHat η δ hK K
  let I : Matrix (Fin dx) (Fin dx) ℝ := 1
  have hI : IsUnit I := isUnit_one
  have hwHat : ∀ k : ℤ, wHat k = Optimization.matMulVecEuc I (w k) := fun k ↦ by
    dsimp only [wHat, I]
    rw [Optimization.one_matMulVecEuc, hdyn k, ldsNextState_eq_nextState]
    exact pd3Signal_eq_of_eq hfSim (x k) (u k) (w k)
  have hcond_eq : condMat I = 1 := condMat_one_eq_one
  have hnorm_eq : ‖I‖ = 1 := l2_opNorm_one_eq_one
  have hnorm_inv_eq : ‖I⁻¹‖ = 1 := by simp [I]
  have hXD' : stateEnvelope (√(condMat I) * κ) α W δ 1 ≤ D_xu := by
    rw [hcond_eq, Real.sqrt_one, one_mul]; exact hXD
  have hexp' : 2 * (√(condMat I) * κ) ^ 3 * (T : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α) := by
    simpa [hcond_eq] using hexp
  have hEq_set : dacComparatorSetScaled h dx du κ α ‖I⁻¹‖ =
      Optimization.dacComparatorSet h dx du κ α := by
    rw [hnorm_inv_eq, dacComparatorSetScaled_one_eq]
  have hM₀' : M₀ ∈ frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α ‖I⁻¹‖ := by
    rwa [hEq_set]
  have hs := mfgpc_regret_convex hT hh hhT plant c hc_conv hc_cd w wHat hI hwHat
    hA hα_pos hα_le hκ_one hB hw hC hG hXD' hc_val hc_grad hexp' M₀ hM₀'
  have hK' := frobEquiv_dacComparatorSet_props h du dx hκ_one hα_le (norm_nonneg I⁻¹)
  have heq_int := mfgpc_integral_eq_of_set_and_params (T := T) plant c w wHat
    (congrArg (frobEquiv h du dx '' ·) hEq_set) hK'.1 hK'.2.1 hK'.2.2 hK.1 hK.2.1 hK.2.2 M₀
    (η₁ := (‖I‖ ^ 2)⁻¹ * η) (η₂ := η) (δ := δ) (by rw [hnorm_eq, one_pow, inv_one, one_mul])
  dsimp only at hs
  rw [mfgpcExpectedCost_def, dacComparatorInfCost_def]
  rw [mfgpcExpectedCost_def, mfgpcExpectedCost_def] at heq_int
  rw [← heq_int]
  simpa only [hcond_eq, Real.sqrt_one, one_mul, one_pow, mul_one] using hs

/-- **PD Class III `L`-Smooth MF-GPC Expected Regret Bound (`lem:pd3`, `thm`)**: for an exact
simulator `fSim = f_plant` (`pd3Signal fSim x_{k+1} x_k u_k = w_k`), running MF-GPC on the
canonical unscaled DAC comparator set `Optimization.dacComparatorSet` achieves
`banditGpcSmoothPrefactor * (du dmin T)^(2/3)` expected regret. -/
theorem mfgpc_pd3_regret_smooth {T dx du h : ℕ} [NeZero dx] [NeZero du]
    (hT : 1 ≤ T) (hh : 1 ≤ h) (hhT : h - 1 ≤ T)
    (plant : Optimization.LinearPlant dx du)
    (fSim : EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → EuclideanSpace ℝ (Fin dx))
    (hfSim : fSim = fun y v ↦
      Optimization.matMulVecEuc plant.A y + Optimization.matMulVecEuc plant.B v)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (hc_conv : ∀ s, ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (w : ℤ → EuclideanSpace ℝ (Fin dx))
    (x_next x : ℤ → EuclideanSpace ℝ (Fin dx)) (u : ℤ → EuclideanSpace ℝ (Fin du))
    (hdyn : ∀ k : ℤ, x_next k = Optimization.ldsNextState plant (x k) (u k) (w k))
    {κ α W C G L D_xu : ℝ}
    (hA : Optimization.IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    (hw : ∀ s : ℤ, ‖w s‖ ≤ W) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hXD : stateEnvelope κ α W (((du : ℝ) * ((min dx du : ℕ) : ℝ)) ^ (1 / 3 : ℝ) *
      (T : ℝ) ^ (-(1 / 6 : ℝ))) 1 ≤ D_xu)
    (hc_val : ∀ D : ℝ, 0 ≤ D → ∀ s x v, ‖x‖ ≤ D → ‖v‖ ≤ D → |c s x v| ≤ C * max (D ^ 2) 1)
    (hc_grad : ∀ D : ℝ, 0 ≤ D → ∀ s x v, ‖x‖ ≤ D → ‖v‖ ≤ D →
      ‖gradient (fun y ↦ c s y v) x‖ ≤ G * max D 1 ∧
        ‖gradient (fun u ↦ c s x u) v‖ ≤ G * max D 1)
    (hc_diff : ∀ s, Differentiable ℝ
      (fun p : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du) ↦ c s p.1 p.2))
    (hc_lip : ∀ s, ∀ p q d : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin du),
      |(fderiv ℝ (fun z ↦ c s z.1 z.2) p - fderiv ℝ (fun z ↦ c s z.1 z.2) q) d| ≤
        L * √(‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) * √(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2))
    (hexp : 2 * κ ^ 3 * (T : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α))
    (M₀ : EuclideanSpace ℝ (Fin h × Fin du × Fin dx))
    (hM₀ : M₀ ∈ frobEquiv h du dx '' Optimization.dacComparatorSet h dx du κ α) :
    let wHat : ℤ → EuclideanSpace ℝ (Fin dx) := fun k ↦ pd3Signal fSim (x_next k) (x k) (u k)
    let η : ℝ := ((min dx du : ℕ) : ℝ) ^ (1 / 3 : ℝ) /
      ((du : ℝ) ^ (2 / 3 : ℝ) * (T : ℝ) ^ (2 / 3 : ℝ))
    let δ : ℝ := ((du : ℝ) * ((min dx du : ℕ) : ℝ)) ^ (1 / 3 : ℝ) * (T : ℝ) ^ (-(1 / 6 : ℝ))
    let hK := frobEquiv_dacComparatorSet_unscaled_props h du dx hκ_one hα_le
    let K := frobEquiv h du dx '' Optimization.dacComparatorSet h dx du κ α
    mfgpcExpectedCost T dx du h plant c w wHat K hK.1 hK.2.1 hK.2.2 M₀ η δ -
      dacComparatorInfCost T dx du h plant c w (Optimization.dacComparatorSet h dx du κ α) ≤
      banditGpcSmoothPrefactor h κ α W 1 C G L D_xu *
        ((du : ℝ) * ((min dx du : ℕ) : ℝ) * (T : ℝ)) ^ (2 / 3 : ℝ) := by
  intro wHat η δ hK K
  let I : Matrix (Fin dx) (Fin dx) ℝ := 1
  have hI : IsUnit I := isUnit_one
  have hwHat : ∀ k : ℤ, wHat k = Optimization.matMulVecEuc I (w k) := fun k ↦ by
    dsimp only [wHat, I]
    rw [Optimization.one_matMulVecEuc, hdyn k, ldsNextState_eq_nextState]
    exact pd3Signal_eq_of_eq hfSim (x k) (u k) (w k)
  have hcond_eq : condMat I = 1 := condMat_one_eq_one
  have hnorm_eq : ‖I‖ = 1 := l2_opNorm_one_eq_one
  have hnorm_inv_eq : ‖I⁻¹‖ = 1 := by simp [I]
  have hXD' : stateEnvelope (√(condMat I) * κ) α W δ 1 ≤ D_xu := by
    rw [hcond_eq, Real.sqrt_one, one_mul]; exact hXD
  have hexp' : 2 * (√(condMat I) * κ) ^ 3 * (T : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α) := by
    simpa [hcond_eq] using hexp
  have hEq_set : dacComparatorSetScaled h dx du κ α ‖I⁻¹‖ =
      Optimization.dacComparatorSet h dx du κ α := by
    rw [hnorm_inv_eq, dacComparatorSetScaled_one_eq]
  have hM₀' : M₀ ∈ frobEquiv h du dx '' dacComparatorSetScaled h dx du κ α ‖I⁻¹‖ := by
    rwa [hEq_set]
  have hs := mfgpc_regret_smooth hT hh hhT plant c hc_conv w wHat hI hwHat
    hA hα_pos hα_le hκ_one hB hw hC hG hXD' hc_val hc_grad hc_diff hc_lip hexp' M₀ hM₀'
  have hK' := frobEquiv_dacComparatorSet_props h du dx hκ_one hα_le (norm_nonneg I⁻¹)
  have heq_int := mfgpc_integral_eq_of_set_and_params (T := T) plant c w wHat
    (congrArg (frobEquiv h du dx '' ·) hEq_set) hK'.1 hK'.2.1 hK'.2.2 hK.1 hK.2.1 hK.2.2 M₀
    (η₁ := (‖I‖ ^ 2)⁻¹ * η) (η₂ := η) (δ := δ) (by rw [hnorm_eq, one_pow, inv_one, one_mul])
  dsimp only at hs
  rw [mfgpcExpectedCost_def, dacComparatorInfCost_def]
  rw [mfgpcExpectedCost_def, mfgpcExpectedCost_def] at heq_int
  rw [← heq_int]
  simpa only [hcond_eq, Real.sqrt_one, one_mul, one_pow, mul_one] using hs

end PD2AndPD3Specializations

/-! ### 2. Joint Non-Degenerate `Fin 2` MF-GPC Witness -/

section Fin2Witness

private lemma l2_opNorm_smul_one_le_fin2 (a : ℝ) :
    ‖a • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ |a| :=
  le_of_eq <| by rw [norm_smul, Real.norm_eq_abs, l2_opNorm_one_eq_one, mul_one]

private lemma norm_quad_cost_fin2_le (D : ℝ)
    {x v : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≤ D) (hv : ‖v‖ ≤ D) :
    |‖x‖ ^ 2 + ‖v‖ ^ 2| ≤ 2 * max (D ^ 2) 1 := by
  rw [abs_of_nonneg (by positivity)]
  calc ‖x‖ ^ 2 + ‖v‖ ^ 2
      ≤ D ^ 2 + D ^ 2 := add_le_add (pow_le_pow_left₀ (norm_nonneg _) hx 2)
          (pow_le_pow_left₀ (norm_nonneg _) hv 2)
    _ = 2 * D ^ 2 := by ring
    _ ≤ 2 * max (D ^ 2) 1 := mul_le_mul_of_nonneg_left (le_max_left _ 1) (by norm_num)

private lemma convexOn_quad_cost_fin2 :
    ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  have sq_conv : ∀ u v : EuclideanSpace ℝ (Fin 2),
      ‖a • u + b • v‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := fun u v ↦ by
    have hnorm : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ :=
      (norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hdiff : 0 ≤ a * b * (‖u‖ - ‖v‖) ^ 2 := by positivity
    nlinarith
  exact (add_le_add (sq_conv p.1 q.1) (sq_conv p.2 q.2)).trans_eq
    (by simp only [smul_eq_mul]; ring)

private lemma contDiff_quad_cost_fin2 :
    ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) :=
  ((contDiff_norm_sq ℝ).comp contDiff_fst).add ((contDiff_norm_sq ℝ).comp contDiff_snd)

private lemma norm_grad_quad_cost_fin2_le (D : ℝ)
    {x v : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≤ D) (hv : ‖v‖ ≤ D) :
    ‖gradient (fun y ↦ ‖y‖ ^ 2 + ‖v‖ ^ 2) x‖ ≤ 2 * max D 1 ∧
      ‖gradient (fun u ↦ ‖x‖ ^ 2 + ‖u‖ ^ 2) v‖ ≤ 2 * max D 1 := by
  have hgx : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 + ‖v‖ ^ 2)
      ((2 : ℝ) • x) x := by
    have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 + ‖v‖ ^ 2)
        (2 • (innerSL ℝ x)) x :=
      ((hasFDerivAt_id x).norm_sq).add_const (‖v‖ ^ 2)
    have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
        (2 • (innerSL ℝ x)) = (2 : ℝ) • x :=
      ext_inner_right ℝ fun w ↦ by
        rw [InnerProductSpace.toDual_symm_apply, smul_apply, innerSL_apply_apply, nsmul_eq_mul,
          Nat.cast_ofNat, inner_smul_left, starRingEnd_apply, star_trivial]
    simpa only [hdual] using hf.hasGradientAt
  have hgu : HasGradientAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 + ‖u‖ ^ 2)
      ((2 : ℝ) • v) v := by
    have hf : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 + ‖u‖ ^ 2)
        (2 • (innerSL ℝ v)) v :=
      ((hasFDerivAt_id v).norm_sq).const_add (‖x‖ ^ 2)
    have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
        (2 • (innerSL ℝ v)) = (2 : ℝ) • v :=
      ext_inner_right ℝ fun w ↦ by
        rw [InnerProductSpace.toDual_symm_apply, smul_apply, innerSL_apply_apply, nsmul_eq_mul,
          Nat.cast_ofNat, inner_smul_left, starRingEnd_apply, star_trivial]
    simpa only [hdual] using hf.hasGradientAt
  rw [hgx.gradient, hgu.gradient, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
  exact ⟨mul_le_mul_of_nonneg_left (hx.trans (le_max_left D 1)) (by norm_num),
    mul_le_mul_of_nonneg_left (hv.trans (le_max_left D 1)) (by norm_num)⟩

private lemma l2_grad_lip_quad_cost_fin2
    (p q d : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    |(fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) p -
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) q) d| ≤
      2 * √(‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) * √(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2) := by
  let f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun z ↦ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2
  have hf_at : ∀ z, HasFDerivAt f
      (2 • (innerSL ℝ z.1).comp (ContinuousLinearMap.fst ℝ _ _) +
        2 • (innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ _ _)) z :=
    fun z ↦ (hasFDerivAt_fst.norm_sq).add (hasFDerivAt_snd.norm_sq)
  rw [(hf_at p).fderiv, (hf_at q).fderiv]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply, nsmul_eq_mul,
    Nat.cast_ofNat]
  have hdiff_eq :
      (2 * ⟪p.1, d.1⟫_ℝ + 2 * ⟪p.2, d.2⟫_ℝ) - (2 * ⟪q.1, d.1⟫_ℝ + 2 * ⟪q.2, d.2⟫_ℝ) =
        2 * (⟪p.1 - q.1, d.1⟫_ℝ + ⟪p.2 - q.2, d.2⟫_ℝ) := by
    rw [inner_sub_left, inner_sub_left]; ring
  rw [hdiff_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have htri : |⟪p.1 - q.1, d.1⟫_ℝ + ⟪p.2 - q.2, d.2⟫_ℝ| ≤
      ‖p.1 - q.1‖ * ‖d.1‖ + ‖p.2 - q.2‖ * ‖d.2‖ :=
    (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))
  have hcs : (‖p.1 - q.1‖ * ‖d.1‖ + ‖p.2 - q.2‖ * ‖d.2‖) ^ 2 ≤
      (√(‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) * √(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (‖p.1 - q.1‖ * ‖d.2‖ - ‖p.2 - q.2‖ * ‖d.1‖)]
  have hcs' := Real.le_sqrt_of_sq_le hcs
  rw [Real.sqrt_sq (by positivity)] at hcs'
  linarith

/-- **Concrete `Fin 2` MF-GPC and PD Class II joint non-vacuity witness**: constructs a
2-dimensional `(1, 1/2)`-strongly stable linear plant `(1/2 I, I)`, non-diagonal invertible shear
transformation `Tmat` with `Tmat 0 1 = 1` and `1 < condMat Tmat ≤ 4` (realized by PD Class II at
`Kpi = 1/2 I`, `Lmat = Tmat`, `γ = 1`), convex `2`-smooth quadratic stage cost `‖x‖^2 + ‖u‖^2`,
and horizon `(T, h) = (64, 21)`, verifying all hypotheses of `mfgpc_regret_convex`,
`mfgpc_regret_smooth`, `mfgpc_regret_convex_unrescaled`, `mfgpc_regret_smooth_unrescaled`, and
`mfgpc_pd2_regret_{convex,smooth}` simultaneously. -/
theorem exists_mfgpc_fin2_witness :
    ∃ (plant : Optimization.LinearPlant 2 2)
      (c : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (w : ℤ → EuclideanSpace ℝ (Fin 2))
      (Tmat : Matrix (Fin 2) (Fin 2) ℝ)
      (Kpi : Matrix (Fin 2) (Fin 2) ℝ)
      (M₀ : EuclideanSpace ℝ (Fin 21 × Fin 2 × Fin 2)),
      IsUnit Tmat ∧
      Tmat 0 1 ≠ 0 ∧
      1 < condMat Tmat ∧
      (plant.A - plant.B * Kpi).IsSchurStable ∧
      pd2Matrix plant Kpi Tmat 1 = Tmat ∧
      Optimization.IsStronglyStable plant.A 1 (1 / 2) ∧
      ‖plant.B‖ ≤ 1 ∧
      (∀ s : ℤ, ‖w s‖ ≤ 1) ∧
      21 - 1 ≤ 64 ∧
      stateEnvelope (√(condMat Tmat) * 1) (1 / 2) 1
        (√((2 : ℝ) * ((min 2 2 : ℕ) : ℝ)) * (64 : ℝ) ^ (-(1 / 4 : ℝ))) 1 ≤
        stateEnvelope (√(condMat Tmat) * 1) (1 / 2) 1 1 1 ∧
      stateEnvelope (√(condMat Tmat) * 1) (1 / 2) 1
        (((2 : ℝ) * ((min 2 2 : ℕ) : ℝ)) ^ (1 / 3 : ℝ) * (64 : ℝ) ^ (-(1 / 6 : ℝ))) 1 ≤
        stateEnvelope (√(condMat Tmat) * 1) (1 / 2) 1 1 1 ∧
      2 * (√(condMat Tmat) * 1) ^ 3 * (64 : ℝ) ≤ Real.exp ((21 - 1 : ℕ) * (1 / 2 : ℝ)) ∧
      (∀ s, ConvexOn ℝ Set.univ
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ c s p.1 p.2)) ∧
      (∀ s, ContDiff ℝ 1
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ c s p.1 p.2)) ∧
      (∀ D : ℝ, 0 ≤ D → ∀ s x v, ‖x‖ ≤ D → ‖v‖ ≤ D → |c s x v| ≤ 2 * max (D ^ 2) 1) ∧
      (∀ D : ℝ, 0 ≤ D → ∀ s x v, ‖x‖ ≤ D → ‖v‖ ≤ D →
        ‖gradient (fun y ↦ c s y v) x‖ ≤ 2 * max D 1 ∧
          ‖gradient (fun u ↦ c s x u) v‖ ≤ 2 * max D 1) ∧
      (∀ s, Differentiable ℝ
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ c s p.1 p.2)) ∧
      (∀ s, ∀ p q d : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        |(fderiv ℝ (fun z ↦ c s z.1 z.2) p - fderiv ℝ (fun z ↦ c s z.1 z.2) q) d| ≤
          2 * √(‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) * √(‖d.1‖ ^ 2 + ‖d.2‖ ^ 2)) ∧
      M₀ ∈ frobEquiv 21 2 2 '' dacComparatorSetScaled 21 2 2 1 (1 / 2) ‖Tmat⁻¹‖ := by
  let plant : Optimization.LinearPlant 2 2 := ⟨(1 / 2 : ℝ) • 1, 1⟩
  let c : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun _ x u ↦ ‖x‖ ^ 2 + ‖u‖ ^ 2
  let w : ℤ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)
  let Tmat : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.1 = j.1 then 1 else if i.1 = 0 ∧ j.1 = 1 then 1 else 0
  let Tinv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.1 = j.1 then 1 else if i.1 = 0 ∧ j.1 = 1 then -1 else 0
  let Kpi : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  have hmul1 : Tmat * Tinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Tmat, Tinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hmul2 : Tinv * Tmat = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Tmat, Tinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hTunit : IsUnit Tmat := isUnit_iff_exists.mpr ⟨Tinv, hmul1, hmul2⟩
  have hTinv_eq : Tmat⁻¹ = Tinv := Matrix.inv_eq_right_inv hmul1
  have hT01 : Tmat 0 1 ≠ 0 := by simp [Tmat]
  have hT_norm_le : ‖Tmat‖ ≤ 2 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    change ‖Optimization.matMulVecEuc Tmat v‖ ≤ 2 * ‖v‖
    have hsq : ‖Optimization.matMulVecEuc Tmat v‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [Optimization.matMulVecEuc_apply, Fin.sum_univ_two, Tmat, Matrix.of_apply]
      norm_num
      nlinarith [sq_nonneg (v 0 - v 1)]
    have hle := Real.le_sqrt_of_sq_le hsq
    rw [Real.sqrt_sq (mul_nonneg (by norm_num) (norm_nonneg v))] at hle
    exact hle
  have hTinv_norm_le : ‖Tmat⁻¹‖ ≤ 2 := by
    rw [hTinv_eq, Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    change ‖Optimization.matMulVecEuc Tinv v‖ ≤ 2 * ‖v‖
    have hsq : ‖Optimization.matMulVecEuc Tinv v‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [Optimization.matMulVecEuc_apply, Fin.sum_univ_two, Tinv, Matrix.of_apply]
      norm_num
      nlinarith [sq_nonneg (v 0 + v 1)]
    have hle := Real.le_sqrt_of_sq_le hsq
    rw [Real.sqrt_sq (mul_nonneg (by norm_num) (norm_nonneg v))] at hle
    exact hle
  have hT_ge : 2 ≤ ‖Tmat‖ ^ 2 := by
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    have he₁ : ‖e₁‖ = 1 := by simp [e₁]
    have hsq : ‖Optimization.matMulVecEuc Tmat e₁‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [e₁, Tmat, Optimization.matMulVecEuc_apply]; norm_num
    have hle := (Optimization.norm_matMulVecEuc_le Tmat e₁).trans_eq (by rw [he₁, mul_one])
    calc (2 : ℝ) = ‖Optimization.matMulVecEuc Tmat e₁‖ ^ 2 := hsq.symm
      _ ≤ ‖Tmat‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hTinv_ge : 2 ≤ ‖Tmat⁻¹‖ ^ 2 := by
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    have he₁ : ‖e₁‖ = 1 := by simp [e₁]
    have hsq : ‖Optimization.matMulVecEuc Tmat⁻¹ e₁‖ ^ 2 = 2 := by
      rw [hTinv_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [e₁, Tinv, Optimization.matMulVecEuc_apply]; norm_num
    have hle := (Optimization.norm_matMulVecEuc_le Tmat⁻¹ e₁).trans_eq (by rw [he₁, mul_one])
    calc (2 : ℝ) = ‖Optimization.matMulVecEuc Tmat⁻¹ e₁‖ ^ 2 := hsq.symm
      _ ≤ ‖Tmat⁻¹‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hcond_gt : 1 < condMat Tmat := by
    have hcond_sq : 4 ≤ (condMat Tmat) ^ 2 := by
      rw [condMat_def, mul_pow]; nlinarith
    nlinarith [one_le_condMat hTunit]
  have hcond_le : condMat Tmat ≤ 4 := by
    rw [condMat_def]
    exact (mul_le_mul hT_norm_le hTinv_norm_le (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hsqrt_cond_le : √(condMat Tmat) ≤ 2 := by
    calc √(condMat Tmat) ≤ √4 := Real.sqrt_le_sqrt hcond_le
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcl_zero : plant.A - plant.B * Kpi = 0 := by
    ext i j; simp [plant, Kpi]
  have hschur : (plant.A - plant.B * Kpi).IsSchurStable := by
    rw [hcl_zero, show (0 : Matrix (Fin 2) (Fin 2) ℝ) = (0 : ℝ) • 1 by simp]
    exact Matrix.isSchurStable_smul_one (by norm_num)
  have hpd2_eq : pd2Matrix plant Kpi Tmat 1 = Tmat := by
    rw [pd2Matrix_def, hcl_zero, smul_zero, sub_zero, inv_one, Matrix.mul_one, one_smul]
  have hA : Optimization.IsStronglyStable plant.A 1 (1 / 2) := by
    refine ⟨1, plant.A, isUnit_one, by simp, ?_, ?_, ?_⟩
    · rw [l2_opNorm_one_eq_one]
    · simp only [inv_one]; rw [l2_opNorm_one_eq_one]
    · exact (l2_opNorm_smul_one_le_fin2 (1 / 2)).trans (by norm_num)
  have hB : ‖plant.B‖ ≤ 1 := by simp [plant]
  have hw : ∀ s : ℤ, ‖w s‖ ≤ 1 := fun s ↦ by simp [w]
  have hδ1 : √((2 : ℝ) * ((min 2 2 : ℕ) : ℝ)) * (64 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := by
    have h64 : (16 : ℝ) ≤ (64 : ℝ) := by norm_num
    have hrpow := Real.rpow_le_rpow_of_nonpos (by norm_num) h64 (by norm_num : (-(1 / 4 : ℝ)) ≤ 0)
    have h16 : (16 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h16] at hrpow
    have hmin : ((min 2 2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hmin, show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hδ2 : ((2 : ℝ) * ((min 2 2 : ℕ) : ℝ)) ^ (1 / 3 : ℝ) * (64 : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 1 := by
    have h64 : (64 : ℝ) = (4 : ℝ) ^ (3 : ℝ) := by norm_num
    have hmin : ((min 2 2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hmin, show (2 : ℝ) * 2 = (4 : ℝ) by norm_num, h64, ← Real.rpow_mul (by norm_num),
      show (3 : ℝ) * -(1 / 6 : ℝ) = -(1 / 2 : ℝ) by norm_num]
    have h4 : (4 : ℝ) ^ (1 / 3 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    calc (4 : ℝ) ^ (1 / 3 : ℝ) * (4 : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ (4 : ℝ) ^ (1 / 2 : ℝ) * (4 : ℝ) ^ (-(1 / 2 : ℝ)) := by gcongr
      _ = 1 := by rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  have hXD1 := stateEnvelope_mono_delta (κ := √(condMat Tmat) * 1) (α := 1 / 2) (W := 1) (R := 1)
    (by positivity) (by norm_num) hδ1
  have hXD2 := stateEnvelope_mono_delta (κ := √(condMat Tmat) * 1) (α := 1 / 2) (W := 1) (R := 1)
    (by positivity) (by norm_num) hδ2
  have hexp : 2 * (√(condMat Tmat) * 1) ^ 3 * (64 : ℝ) ≤ Real.exp ((21 - 1 : ℕ) * (1 / 2 : ℝ)) := by
    have he := Real.exp_one_gt_d9
    have hpow10 : (1024 : ℝ) < Real.exp 10 := by
      have h10 : (2 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
        pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h10
      linarith [show (1024 : ℝ) = (2 : ℝ) ^ 10 by norm_num]
    have hcub : (√(condMat Tmat) * 1) ^ 3 ≤ 8 := by
      have h1 : √(condMat Tmat) * 1 ≤ 2 := by linarith
      exact (pow_le_pow_left₀ (by positivity) h1 3).trans_eq (by norm_num)
    have hnorm10 : ((21 - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) = 10 := by norm_num
    rw [hnorm10]
    nlinarith
  have h0_mem : (0 : Fin 21 → Matrix (Fin 2) (Fin 2) ℝ) ∈
      dacComparatorSetScaled 21 2 2 1 (1 / 2) ‖Tmat⁻¹‖ := by
    intro i; simp only [Pi.zero_apply, norm_zero]; positivity
  have hM₀ : (0 : EuclideanSpace ℝ (Fin 21 × Fin 2 × Fin 2)) ∈
      frobEquiv 21 2 2 '' dacComparatorSetScaled 21 2 2 1 (1 / 2) ‖Tmat⁻¹‖ :=
    ⟨0, h0_mem, map_zero _⟩
  exact ⟨plant, c, w, Tmat, Kpi, 0, hTunit, hT01, hcond_gt, hschur, hpd2_eq,
    hA, hB, hw, by norm_num, hXD1, hXD2, hexp,
    fun _ ↦ convexOn_quad_cost_fin2, fun _ ↦ contDiff_quad_cost_fin2,
    fun D _ _ _ _ hx hv ↦ norm_quad_cost_fin2_le D hx hv,
    fun D _ _ _ _ hx hv ↦ norm_grad_quad_cost_fin2_le D hx hv,
    fun _ ↦ contDiff_quad_cost_fin2.differentiable one_ne_zero,
    fun _ p q d ↦ l2_grad_lip_quad_cost_fin2 p q d, hM₀⟩

end Fin2Witness

end Papers.arxiv_2305_17552
