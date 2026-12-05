module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Eddie Nijholt, Bob
   Rink, "Higher order interactions lead to "reluctant" synchrony breaking", arXiv:2311.17186,
   https://arxiv.org/abs/2311.17186, DOI: https://doi.org/10.1098/rspa.2023.0945. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Local Asymptotic Equilibrium Stability and Decoupled Fiber Cascades

Formalizes genuine local asymptotic stability of equilibria (`ODE.IsAsympStableEquilibrium`,
incorporating local forward existence on `[0, ∞)` so finite-time blow-up cannot be vacuously
attracting), linear-equivalence invariance, positive-weighted and lower-triangular Jacobian
stability criteria on `Fin n → ℝ`, one-dimensional derivative stability and instability criteria
with concrete sharpness benchmarks on `ℝ`, and the nonlinear decoupled fiber cascade stability
equivalence (`ODE.isAsympStableEquilibrium_decoupledCascade_iff`) together with its response
sign-flip dichotomy for Sections 2, 4, and 5 of Sören von der Gracht, Eddie Nijholt, and Bob Rink,
*Higher order interactions lead to "reluctant" synchrony breaking* (`arXiv:2311.17186v2`).

## Main declarations

* `ODE.IsAsympStableEquilibrium`, `ODE.isAsympStableEquilibrium_def`,
  `ODE.isAsympStableEquilibrium_iff`, `ODE.isAsympStableEquilibrium_conj_iff`:
  genuine local asymptotic stability of an autonomous ODE equilibrium and invariance under
  conjugation by a continuous linear equivalence.
* `ODE.isAsympStableEquilibrium_of_fderiv_weighted_negDef`,
  `ODE.isAsympStableEquilibrium_of_lowerTriangular_neg`: local asymptotic stability on `Fin n → ℝ`
  from a positively weighted dissipative linearization and from a lower-triangular Jacobian with
  strictly negative diagonal entries.
* `ODE.isAsympStableEquilibrium_scalar_of_deriv_neg`,
  `ODE.not_isAsympStableEquilibrium_scalar_of_deriv_pos`,
  `ODE.isAsympStableEquilibrium_scalar_iff_deriv_neg`: one-dimensional `C¹` derivative criteria.
* `ODE.isAsympStableEquilibrium_neg_id`, `ODE.not_isAsympStableEquilibrium_id`,
  `ODE.not_isAsympStableEquilibrium_zero`, `ODE.not_isAsympStableEquilibrium_cube`: scalar
  contraction, linear repulsion, neutral drift, and finite-time blow-up benchmarks on `ℝ`.
* `ODE.decoupledCascade`, `ODE.isAsympStableEquilibrium_decoupledCascade_iff`,
  `ODE.isAsympStableEquilibrium_decoupledCascade_or_neg`: decoupled fiber cascade vector field on
  `E × (Fin m → ℝ)`, exact equivalence between cascade asymptotic stability and core stability
  paired with negative vertical fiber derivatives, and sign-flip stability dichotomy.

## Source correspondence

* `main.tex`:
  - Section 2 (`\label{ex:leadingreluctant}`, `lines 214–239, 314–317`):
    lower-triangular core/augmented Jacobian stability
    (`ODE.isAsympStableEquilibrium_of_lowerTriangular_neg`).
  - Section 4 (`\label{sec:reluctant}`,
    `lines 512–521, 746–751`): augmented hypernetwork cascade asymptotic stability equivalence
    (`ODE.isAsympStableEquilibrium_decoupledCascade_iff`) and `(F, G)` vs. `(-F, G)` sign-flip
    realizability (`ODE.isAsympStableEquilibrium_decoupledCascade_or_neg`).
  - Section 5:
    core, feed-forward, and iterated cascade equilibrium stability criteria.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Metric Set ODE
open scoped ContDiff Topology

namespace Papers.arxiv_2311_17186.ODE

/-! ### 1. Genuine Local Asymptotic Stability and Linear-Equivalence Invariance -/

section AsympStableDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A point `xStar : E` is a **locally asymptotically stable equilibrium** of the autonomous ODE
$\dot{x} = v(x)$ on `E` if `v xStar = 0`, `xStar` is Lyapunov stable along all half-open forward
trajectories on `[0, T)` (`T > 0`), and every initial state sufficiently close to `xStar` admits at
least one global forward solution on `[0, ∞)` with all such global forward solutions converging to
`xStar` as `t → ∞`. -/
def IsAsympStableEquilibrium (v : E → E) (xStar : E) : Prop :=
  v xStar = 0 ∧
  (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ : E, dist x₀ xStar < δ →
    ∀ T > (0 : ℝ), ∀ x : ℝ → E, IsForwardODESolIco v Set.univ x₀ T x →
      ∀ t ∈ Set.Ico 0 T, dist (x t) xStar < ε) ∧
  (∃ δ₀ > (0 : ℝ), ∀ x₀ : E, dist x₀ xStar < δ₀ →
    (∃ x : ℝ → E, IsGlobalForwardODESol v Set.univ x₀ x) ∧
    ∀ x : ℝ → E, IsGlobalForwardODESol v Set.univ x₀ x →
      Filter.Tendsto x Filter.atTop (nhds xStar))

/-- Definitional equality for `ODE.IsAsympStableEquilibrium`. -/
theorem isAsympStableEquilibrium_def (v : E → E) (xStar : E) :
    IsAsympStableEquilibrium v xStar =
      (v xStar = 0 ∧
      (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ : E, dist x₀ xStar < δ →
        ∀ T > (0 : ℝ), ∀ x : ℝ → E, IsForwardODESolIco v Set.univ x₀ T x →
          ∀ t ∈ Set.Ico 0 T, dist (x t) xStar < ε) ∧
      (∃ δ₀ > (0 : ℝ), ∀ x₀ : E, dist x₀ xStar < δ₀ →
        (∃ x : ℝ → E, IsGlobalForwardODESol v Set.univ x₀ x) ∧
        ∀ x : ℝ → E, IsGlobalForwardODESol v Set.univ x₀ x →
          Filter.Tendsto x Filter.atTop (nhds xStar))) := rfl

/-- Logical characterization of `ODE.IsAsympStableEquilibrium`. -/
@[simp, grind =]
theorem isAsympStableEquilibrium_iff {v : E → E} {xStar : E} :
    IsAsympStableEquilibrium v xStar ↔
      v xStar = 0 ∧
      (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ : E, dist x₀ xStar < δ →
        ∀ T > (0 : ℝ), ∀ x : ℝ → E, IsForwardODESolIco v Set.univ x₀ T x →
          ∀ t ∈ Set.Ico 0 T, dist (x t) xStar < ε) ∧
      (∃ δ₀ > (0 : ℝ), ∀ x₀ : E, dist x₀ xStar < δ₀ →
        (∃ x : ℝ → E, IsGlobalForwardODESol v Set.univ x₀ x) ∧
        ∀ x : ℝ → E, IsGlobalForwardODESol v Set.univ x₀ x →
          Filter.Tendsto x Filter.atTop (nhds xStar)) := Iff.rfl

end AsympStableDefs

section AsympStableEquiv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma dist_cle_lt (e : E ≃L[ℝ] F) {u w : E} {r : ℝ}
    (h : dist u w < r / (‖(e : E →L[ℝ] F)‖ + 1)) : dist (e u) (e w) < r := by
  have hden : 0 < ‖(e : E →L[ℝ] F)‖ + 1 := by positivity
  rw [dist_eq_norm] at h ⊢
  calc ‖e u - e w‖ = ‖(e : E →L[ℝ] F) (u - w)‖ := by rw [← map_sub]; rfl
    _ ≤ (‖(e : E →L[ℝ] F)‖ + 1) * ‖u - w‖ :=
        ((e : E →L[ℝ] F).le_opNorm _).trans (by nlinarith [norm_nonneg (u - w)])
    _ < (‖(e : E →L[ℝ] F)‖ + 1) * (r / (‖(e : E →L[ℝ] F)‖ + 1)) := by gcongr
    _ = r := mul_div_cancel₀ r hden.ne'

private lemma isAsympStableEquilibrium_conj_of (e : E ≃L[ℝ] F) {v : E → E} {xStar : E}
    (hv : IsAsympStableEquilibrium v xStar) :
    IsAsympStableEquilibrium (fun y ↦ e (v (e.symm y))) (e xStar) := by
  rw [isAsympStableEquilibrium_iff] at hv ⊢
  refine ⟨by rw [e.symm_apply_apply, hv.1, map_zero], fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨δ, hδ, hstab⟩ := hv.2.1 (ε / (‖(e : E →L[ℝ] F)‖ + 1)) (div_pos hε (by positivity))
    refine ⟨δ / (‖(e.symm : F →L[ℝ] E)‖ + 1), div_pos hδ (by positivity),
      fun y₀ hy₀ T hT y hy t ht ↦ ?_⟩
    have hx₀ : dist (e.symm y₀) xStar < δ := by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using dist_cle_lt e.symm hy₀
    have hx : IsForwardODESolIco v univ (e.symm y₀) T (fun s ↦ e.symm (y s)) :=
      isForwardODESolIco_iff.mpr ⟨hT, congrArg e.symm hy.apply_zero, fun _ _ ↦ mem_univ _,
        fun s hs ↦ by
          simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
            ContinuousLinearEquiv.symm_apply_apply] using
            (e.symm : F →L[ℝ] E).hasFDerivAt.comp_hasDerivWithinAt s (hy.hasDerivWithinAt hs)⟩
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      dist_cle_lt e (hstab (e.symm y₀) hx₀ T hT _ hx t ht)
  · obtain ⟨δ₀, hδ₀, hattr⟩ := hv.2.2
    refine ⟨δ₀ / (‖(e.symm : F →L[ℝ] E)‖ + 1), div_pos hδ₀ (by positivity), fun y₀ hy₀ ↦ ?_⟩
    have hx₀ : dist (e.symm y₀) xStar < δ₀ := by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using dist_cle_lt e.symm hy₀
    obtain ⟨⟨x, hx⟩, hconv⟩ := hattr (e.symm y₀) hx₀
    refine ⟨⟨fun s ↦ e (x s), isGlobalForwardODESol_iff.mpr ⟨by simp [hx.apply_zero],
      fun _ _ ↦ mem_univ _, fun s hs ↦ by
        simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.symm_apply_apply] using
          (e : E →L[ℝ] F).hasFDerivAt.comp_hasDerivWithinAt s (hx.hasDerivWithinAt hs)⟩⟩,
      fun y hy ↦ ?_⟩
    have hy_pull : IsGlobalForwardODESol v univ (e.symm y₀) (fun s ↦ e.symm (y s)) :=
      isGlobalForwardODESol_iff.mpr ⟨congrArg e.symm hy.apply_zero, fun _ _ ↦ mem_univ _,
        fun s hs ↦ by
          simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
            ContinuousLinearEquiv.symm_apply_apply] using
            (e.symm : F →L[ℝ] E).hasFDerivAt.comp_hasDerivWithinAt s (hy.hasDerivWithinAt hs)⟩
    simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using
      (e.continuous.tendsto xStar).comp (hconv _ hy_pull)

/-- Local asymptotic stability of an equilibrium is invariant under conjugation by any continuous
linear equivalence `e : E ≃L[ℝ] F`. -/
theorem isAsympStableEquilibrium_conj_iff (e : E ≃L[ℝ] F) {v : E → E} {xStar : E} :
    IsAsympStableEquilibrium (fun y ↦ e (v (e.symm y))) (e xStar) ↔
      IsAsympStableEquilibrium v xStar :=
  ⟨fun h ↦ by
    simpa only [ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.apply_symm_apply] using isAsympStableEquilibrium_conj_of e.symm h,
   isAsympStableEquilibrium_conj_of e⟩

end AsympStableEquiv

/-! ### 2. Weighted-Dissipative and Lower-Triangular Criteria on `Fin n → ℝ` -/

section WeightedAndTriangular

private lemma norm_sq_le_sum_sq_fin {n : ℕ} (u : Fin n → ℝ) :
    ‖u‖ ^ 2 ≤ ∑ i : Fin n, (u i) ^ 2 := by
  have hsum_nn : 0 ≤ ∑ i : Fin n, (u i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hle_sqrt : ‖u‖ ≤ Real.sqrt (∑ i : Fin n, (u i) ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  calc ‖u‖ ^ 2 ≤ (Real.sqrt (∑ i : Fin n, (u i) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg u) hle_sqrt 2
    _ = ∑ i : Fin n, (u i) ^ 2 := Real.sq_sqrt hsum_nn

private lemma le_below_barrier_Icc {V V' : ℝ → ℝ} {T B : ℝ}
    (hV : ContinuousOn V (Icc 0 T))
    (hVd : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s)
    (hV0 : V 0 < B) (hdec : ∀ s ∈ Ico 0 T, V s ≤ B → V' s ≤ 0) :
    ∀ t ∈ Icc 0 T, V t < B := by
  intro t ht
  by_contra hnot
  have hBt : B ≤ V t := not_lt.mp hnot
  let S : Set ℝ := {s ∈ Icc 0 t | B ≤ V s}
  have hS_closed : IsClosed S :=
    (hV.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let tstar : ℝ := sInf S
  have hmem : tstar ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht.1, le_rfl⟩, hBt⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have hlt0 : 0 < tstar := lt_of_le_of_ne hmem.1.1 (fun h ↦ by linarith [h ▸ hmem.2])
  have hbefore : ∀ s ∈ Ico 0 tstar, V s < B := fun s hs ↦ by
    by_contra hge
    exact (not_le_of_gt hs.2)
      (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hge⟩)
  have hle := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    (hV.mono (Icc_subset_Icc_right (hmem.1.2.trans ht.2)))
    (fun s hs ↦ hVd s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩)
    (fun s hs ↦ by
      simpa using hdec s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩ (hbefore s hs).le)
    ⟨hlt0.le, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle
  linarith [hmem.2]

private lemma weighted_lyapunov_dissipative {n : ℕ} (hn : 0 < n)
    {v : (Fin n → ℝ) → (Fin n → ℝ)} {xStar w : Fin n → ℝ} {c w_max : ℝ}
    (hv : ContDiff ℝ 1 v) (hxStar : v xStar = 0) (hw : ∀ i, 0 < w i)
    (hw_le_max : ∀ i, w i ≤ w_max) (hw_max_pos : 0 < w_max) (hc : 0 < c)
    (hquad : ∀ u : Fin n → ℝ, ∑ i, w i * u i * (fderiv ℝ v xStar u i) ≤ -c * ∑ i, (u i) ^ 2) :
    ∃ r₁ > (0 : ℝ), ∀ z : Fin n → ℝ, ‖z - xStar‖ ≤ r₁ →
      2 * ∑ i : Fin n, w i * (z i - xStar i) * v z i ≤
        -(c / w_max) * ∑ i : Fin n, w i * (z i - xStar i) ^ 2 := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := fderiv ℝ v xStar
  have hvA : HasFDerivAt v A xStar := (hv.differentiable one_ne_zero).differentiableAt.hasFDerivAt
  let η : ℝ := c / (2 * ((n : ℝ) * w_max))
  have hη_pos : 0 < η := div_pos hc (by positivity)
  obtain ⟨r₀, hr₀_pos, hball₀⟩ :=
    Metric.eventually_nhds_iff.mp (Asymptotics.isLittleO_iff.mp hvA.isLittleO hη_pos)
  refine ⟨r₀ / 2, half_pos hr₀_pos, fun z hz ↦ ?_⟩
  let u : Fin n → ℝ := z - xStar
  have hrem : ‖v z - A u‖ ≤ η * ‖u‖ := by
    have hlt : dist z xStar < r₀ := by
      rw [dist_eq_norm]; exact hz.trans_lt (half_lt_self hr₀_pos)
    simpa only [hxStar, sub_zero, u] using hball₀ hlt
  have hrem_sum : ∑ i : Fin n, w i * u i * (v z i - A u i) ≤ (c / 2) * ∑ i, (u i) ^ 2 := by
    have h1 : ∑ i : Fin n, w i * u i * (v z i - A u i) ≤
        ∑ _i : Fin n, w_max * ‖u‖ * ‖v z - A u‖ := Finset.sum_le_sum fun i _ ↦ by
      have hui : |u i| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u i
      have hri : |v z i - A u i| ≤ ‖v z - A u‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (v z - A u) i
      have habs : w i * u i * (v z i - A u i) ≤ w i * |u i| * |v z i - A u i| := by
        have := le_abs_self (u i * (v z i - A u i))
        rw [abs_mul] at this; nlinarith [hw i]
      exact habs.trans (by
        calc w i * |u i| * |v z i - A u i| ≤ w_max * ‖u‖ * |v z i - A u i| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (hw_le_max i) hui (abs_nonneg _) hw_max_pos.le) (abs_nonneg _)
          _ ≤ w_max * ‖u‖ * ‖v z - A u‖ :=
              mul_le_mul_of_nonneg_left hri (mul_nonneg hw_max_pos.le (norm_nonneg _)))
    have h2 : ∑ _i : Fin n, w_max * ‖u‖ * ‖v z - A u‖ ≤ (c / 2) * ‖u‖ ^ 2 := by
      calc ∑ _i : Fin n, w_max * ‖u‖ * ‖v z - A u‖
          = (n : ℝ) * w_max * ‖u‖ * ‖v z - A u‖ := by simp [mul_assoc]
        _ ≤ (n : ℝ) * w_max * ‖u‖ * (η * ‖u‖) :=
            mul_le_mul_of_nonneg_left hrem (by positivity)
        _ = (c / 2) * ‖u‖ ^ 2 := by dsimp [η]; field_simp [hn_pos.ne', hw_max_pos.ne']
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq_fin u) (by positivity)))
  have hsplit : ∑ i : Fin n, w i * u i * v z i =
      (∑ i, w i * u i * A u i) + ∑ i, w i * u i * (v z i - A u i) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hVz_up : ∑ i : Fin n, w i * (u i) ^ 2 ≤ w_max * ∑ i : Fin n, (u i) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hw_le_max i) (sq_nonneg _)
  have hVz_div : (∑ i : Fin n, w i * (u i) ^ 2) / w_max ≤ ∑ i, (u i) ^ 2 :=
    (div_le_iff₀ hw_max_pos).mpr (by rw [mul_comm]; exact hVz_up)
  have hmain : 2 * ∑ i, w i * u i * v z i ≤ -c * ∑ i, (u i) ^ 2 := by linarith [hquad u]
  calc 2 * ∑ i, w i * (z i - xStar i) * v z i ≤ -c * ∑ i, (u i) ^ 2 := hmain
    _ ≤ -c * ((∑ i : Fin n, w i * (u i) ^ 2) / w_max) :=
        mul_le_mul_of_nonpos_left hVz_div (neg_nonpos.mpr hc.le)
    _ = -(c / w_max) * ∑ i : Fin n, w i * (z i - xStar i) ^ 2 := by dsimp [u]; ring

/-- **Weighted-dissipative linearization stability on `Fin n → ℝ`**: if `v` is `C¹`, `v xStar = 0`,
`w : Fin n → ℝ` has strictly positive coordinates, and the weighted quadratic form of
`fderiv ℝ v xStar` is strictly negative definite (`≤ -c * ∑ i, (u i) ^ 2` with `c > 0`), then
`xStar` is locally asymptotically stable for `v`. -/
theorem isAsympStableEquilibrium_of_fderiv_weighted_negDef {n : ℕ}
    {v : (Fin n → ℝ) → (Fin n → ℝ)} {xStar w : Fin n → ℝ}
    (hv : ContDiff ℝ 1 v) (hxStar : v xStar = 0) (hw : ∀ i, 0 < w i)
    (hdiss : ∃ c > (0 : ℝ), ∀ u : Fin n → ℝ,
      ∑ i, w i * u i * (fderiv ℝ v xStar u i) ≤ -c * ∑ i, (u i) ^ 2) :
    IsAsympStableEquilibrium v xStar := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [isAsympStableEquilibrium_iff]
    refine ⟨hxStar, fun ε hε ↦ ⟨1, zero_lt_one, fun _ _ _ _ x _ t _ ↦ ?_⟩,
      ⟨1, zero_lt_one, fun x₀ _ ↦ ⟨⟨fun _ ↦ xStar, isGlobalForwardODESol_iff.mpr
        ⟨Subsingleton.elim _ _, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩⟩, fun x _ ↦ ?_⟩⟩⟩
    · simp [Subsingleton.elim (x t) xStar, hε]
    · rw [hxStar]; exact (hasDerivAt_const t xStar).hasDerivWithinAt
    · exact tendsto_const_nhds.congr fun _ ↦ Subsingleton.elim _ _
  · obtain ⟨c, hc, hquad⟩ := hdiss
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
    let w_min : ℝ := Finset.univ.inf' hne w
    let w_max : ℝ := Finset.univ.sup' hne w
    have hw_min_pos : 0 < w_min := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hw i
    have hw_min_le : ∀ i, w_min ≤ w i := fun i ↦ Finset.inf'_le w (Finset.mem_univ i)
    have hw_le_max : ∀ i, w i ≤ w_max := fun i ↦ Finset.le_sup' w (Finset.mem_univ i)
    have hw_max_pos : 0 < w_max := hw_min_pos.trans_le ((hw_min_le ⟨0, hn⟩).trans (hw_le_max _))
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    let V : (Fin n → ℝ) → ℝ := fun x ↦ ∑ i : Fin n, w i * (x i - xStar i) ^ 2
    have hV_low : ∀ x, w_min * ‖x - xStar‖ ^ 2 ≤ V x := fun x ↦ by
      have hV_nn : 0 ≤ V x := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i).le (sq_nonneg _)
      have hle_sqrt : ‖x - xStar‖ ≤ Real.sqrt (V x / w_min) := by
        refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        refine Real.sqrt_le_sqrt ((le_div_iff₀ hw_min_pos).mpr ?_)
        calc (x i - xStar i) ^ 2 * w_min ≤ w i * (x i - xStar i) ^ 2 := by
              nlinarith [hw_min_le i, sq_nonneg (x i - xStar i)]
          _ ≤ V x := Finset.single_le_sum (f := fun j ↦ w j * (x j - xStar j) ^ 2)
              (fun j _ ↦ mul_nonneg (hw j).le (sq_nonneg _)) (Finset.mem_univ i)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hle_sqrt 2
      rw [Real.sq_sqrt (div_nonneg hV_nn hw_min_pos.le), le_div_iff₀ hw_min_pos] at hsq
      linarith
    have hV_up_norm : ∀ x, V x ≤ (n : ℝ) * w_max * ‖x - xStar‖ ^ 2 := fun x ↦ by
      calc V x ≤ ∑ _i : Fin n, w_max * ‖x - xStar‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hi : |x i - xStar i| ≤ ‖x - xStar‖ := by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - xStar) i
            have hsqi : (x i - xStar i) ^ 2 ≤ ‖x - xStar‖ ^ 2 := by
              rw [← sq_abs (x i - xStar i)]; exact pow_le_pow_left₀ (abs_nonneg _) hi 2
            exact mul_le_mul (hw_le_max i) hsqi (sq_nonneg _) hw_max_pos.le
        _ = (n : ℝ) * w_max * ‖x - xStar‖ ^ 2 := by simp [mul_assoc]
    obtain ⟨r₁, hr₁_pos, hV_diss⟩ :=
      weighted_lyapunov_dissipative hn hv hxStar hw hw_le_max hw_max_pos hc hquad
    have hV_deriv_curve : ∀ {x : ℝ → Fin n → ℝ} {t : ℝ},
        HasDerivWithinAt x (v (x t)) (Ici t) t →
        HasDerivWithinAt (V ∘ x)
          (2 * ∑ i : Fin n, w i * (x t i - xStar i) * v (x t) i) (Ici t) t := by
      intro x t hxd
      change HasDerivWithinAt (fun s ↦ ∑ i : Fin n, w i * (x s i - xStar i) ^ 2) _ (Ici t) t
      rw [Finset.mul_sum]
      refine HasDerivWithinAt.fun_sum fun i _ ↦ ?_
      have hxi : HasDerivWithinAt (fun s ↦ x s i) (v (x t) i) (Ici t) t :=
        hasDerivWithinAt_pi.mp hxd i
      exact (((hxi.sub_const (xStar i)).pow 2).const_mul (w i)).congr_deriv (by ring)
    have hV_cont : Continuous V := by dsimp [V]; fun_prop
    have hv_lip : LocallyLipschitzOn univ v := hv.locallyLipschitz.locallyLipschitzOn
    let δ_of : ℝ → ℝ := fun r ↦ r * Real.sqrt (w_min / (2 * (n : ℝ) * w_max))
    have hδ_pos : ∀ {r : ℝ}, 0 < r → 0 < δ_of r := fun hr ↦
      mul_pos hr (Real.sqrt_pos.mpr (div_pos hw_min_pos (by positivity)))
    have hV_init_lt : ∀ {r : ℝ} {x₀ : Fin n → ℝ}, 0 < r → dist x₀ xStar < δ_of r →
        V x₀ < w_min * r ^ 2 := fun {r x₀} hr hx₀ ↦ by
      rw [dist_eq_norm] at hx₀
      have hsq : ‖x₀ - xStar‖ ^ 2 < (δ_of r) ^ 2 :=
        pow_lt_pow_left₀ hx₀ (norm_nonneg _) two_ne_zero
      have hδ_sq : (δ_of r) ^ 2 = r ^ 2 * (w_min / (2 * (n : ℝ) * w_max)) := by
        dsimp [δ_of]
        rw [mul_pow, Real.sq_sqrt (div_nonneg hw_min_pos.le (by positivity))]
      calc V x₀ ≤ (n : ℝ) * w_max * ‖x₀ - xStar‖ ^ 2 := hV_up_norm x₀
        _ ≤ (n : ℝ) * w_max * (δ_of r) ^ 2 := mul_le_mul_of_nonneg_left hsq.le (by positivity)
        _ = (w_min * r ^ 2) / 2 := by rw [hδ_sq]; field_simp [hn_pos.ne', hw_max_pos.ne']
        _ < w_min * r ^ 2 := half_lt_self (mul_pos hw_min_pos (sq_pos_of_pos hr))
    have hnorm_of_V : ∀ {r : ℝ} {z : Fin n → ℝ}, 0 < r → V z ≤ w_min * r ^ 2 →
        ‖z - xStar‖ ≤ r := fun {r z} hr hVz ↦ by
      have h1 : ‖z - xStar‖ ^ 2 ≤ r ^ 2 :=
        le_of_mul_le_mul_left ((hV_low z).trans hVz) hw_min_pos
      nlinarith [norm_nonneg (z - xStar)]
    rw [isAsympStableEquilibrium_iff]
    refine ⟨hxStar, fun ε hε ↦ ?_, ?_⟩
    · let r : ℝ := min r₁ (ε / 2)
      have hr : 0 < r := lt_min hr₁_pos (half_pos hε)
      refine ⟨δ_of r, hδ_pos hr, fun x₀ hx₀ T _ x hx t ht ↦ ?_⟩
      have hV0 : (V ∘ x) 0 < w_min * r ^ 2 := by
        simpa only [Function.comp_apply, hx.apply_zero] using hV_init_lt hr hx₀
      have hVt : V (x t) < w_min * r ^ 2 := by
        refine le_below_barrier_Icc
          (hV_cont.comp_continuousOn (hx.restrict_Icc ht.1 ht.2).continuousOn)
          (fun s hs ↦ hV_deriv_curve (hx.hasDerivWithinAt_Ici ⟨hs.1, hs.2.trans ht.2⟩))
          hV0 (fun s _ hVs ↦ ?_) t ⟨ht.1, le_rfl⟩
        exact (hV_diss (x s) ((hnorm_of_V hr hVs).trans (min_le_left _ _))).trans
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_pos hc hw_max_pos).le)
            (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i).le (sq_nonneg _)))
      rw [dist_eq_norm]
      exact (hnorm_of_V hr hVt.le).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hε))
    · refine ⟨δ_of r₁, hδ_pos hr₁_pos, fun x₀ hx₀ ↦ ⟨?_, fun x hx ↦ ?_⟩⟩
      · have hx₀_ball : x₀ ∈ closedBall xStar r₁ := by
          rw [mem_closedBall, dist_eq_norm]
          exact hnorm_of_V hr₁_pos (hV_init_lt hr₁_pos hx₀).le
        have htrap : ∀ T ≥ 0, ∀ x : ℝ → Fin n → ℝ, IsLocalForwardODESol v univ x₀ T x →
            ∀ t ∈ Icc 0 T, x t ∈ closedBall xStar r₁ := fun T _ x hx t ht ↦ by
          have hV0 : (V ∘ x) 0 < w_min * r₁ ^ 2 := by
            simpa only [Function.comp_apply, hx.apply_zero] using hV_init_lt hr₁_pos hx₀
          have hVt := le_below_barrier_Icc (hV_cont.comp_continuousOn hx.continuousOn)
            (fun s hs ↦ hV_deriv_curve (hx.hasDerivWithinAt_Ici hs)) hV0
            (fun s _ hVs ↦ (hV_diss (x s) (hnorm_of_V hr₁_pos hVs)).trans
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_pos hc hw_max_pos).le)
                (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i).le (sq_nonneg _)))) t ht
          rw [mem_closedBall, dist_eq_norm]
          exact hnorm_of_V hr₁_pos hVt.le
        obtain ⟨x, hx, _⟩ := exists_globalForwardODESol_of_compact_trap isOpen_univ hv_lip
          (isCompact_closedBall xStar r₁) (subset_univ _) hx₀_ball htrap
        exact ⟨x, hx⟩
      · let B : ℝ := w_min * r₁ ^ 2
        have hB : 0 < B := mul_pos hw_min_pos (sq_pos_of_pos hr₁_pos)
        have hμ : 0 < c / w_max := div_pos hc hw_max_pos
        have hV0 : (V ∘ x) 0 ≤ B := by
          simpa only [Function.comp_apply, hx.apply_zero] using (hV_init_lt hr₁_pos hx₀).le
        have hdecay : ∀ t ≥ 0, V (x t) ≤ V x₀ * Real.exp (-(c / w_max) * t) := fun t ht ↦ by
          have hbd := (le_of_hasDerivWithinAt_le_neg_below_barrier hμ hB
            (hV_cont.comp_continuousOn hx.continuousOn)
            (fun s hs ↦ hV_deriv_curve (hx.hasDerivWithinAt_Ici hs)) hV0
            (fun s _ hVs ↦ hV_diss (x s) (hnorm_of_V hr₁_pos hVs)) ht).2
          simpa only [Function.comp_apply, hx.apply_zero, sub_zero] using hbd
        rw [tendsto_iff_dist_tendsto_zero]
        have hexp_zero : Tendsto (fun t : ℝ ↦ Real.sqrt ((V x₀ / w_min) *
            Real.exp (-(c / w_max) * t))) atTop (𝓝 0) := by
          have hlin : Tendsto (fun t : ℝ ↦ -(c / w_max) * t) atTop atBot :=
            Filter.tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hμ)
          have hm := (Real.tendsto_exp_atBot.comp hlin).const_mul (V x₀ / w_min)
          rw [mul_zero] at hm
          simpa only [Function.comp_def, Real.sqrt_zero] using
            (Real.continuous_sqrt.tendsto 0).comp hm
        refine squeeze_zero_norm' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_) hexp_zero
        rw [Real.norm_of_nonneg dist_nonneg, dist_eq_norm]
        have hsq : ‖x t - xStar‖ ^ 2 ≤ (V x₀ / w_min) * Real.exp (-(c / w_max) * t) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hw_min_pos, mul_comm]
          exact (hV_low (x t)).trans (hdecay t ht)
        exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)

private lemma exists_pos_weights_of_lowerTriangular_neg :
    ∀ (n : ℕ) (M : Fin n → Fin n → ℝ),
      (∀ i j : Fin n, i < j → M i j = 0) →
      (∀ i : Fin n, M i i < 0) →
      ∃ (w : Fin n → ℝ) (c : ℝ), (∀ i, 0 < w i) ∧ 0 < c ∧
        ∀ u : Fin n → ℝ, ∑ i : Fin n, w i * u i * (∑ j : Fin n, u j * M i j) ≤
          -c * ∑ i : Fin n, (u i) ^ 2
  | 0, _, _, _ => ⟨Fin.elim0, 1, fun i ↦ i.elim0, zero_lt_one, fun _ ↦ by simp⟩
  | k + 1, M, hlow, hdiag => by
      let M' : Fin k → Fin k → ℝ := fun i j ↦ M i.castSucc j.castSucc
      obtain ⟨w', c', hw', hc', hquad'⟩ := exists_pos_weights_of_lowerTriangular_neg k M'
        (fun i j hij ↦ hlow i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij))
        (fun i ↦ hdiag i.castSucc)
      let d : ℝ := -M (Fin.last k) (Fin.last k)
      have hd : 0 < d := neg_pos.mpr (hdiag (Fin.last k))
      have hk1 : 0 < (k + 1 : ℝ) := by positivity
      let K : ℝ := ((k + 1 : ℝ) / (2 * d)) * ∑ j : Fin k, (M (Fin.last k) j.castSucc) ^ 2 + 1
      have hK : 0 < K := by
        have : 0 ≤ ∑ j : Fin k, (M (Fin.last k) j.castSucc) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        dsimp [K]; positivity
      let α : ℝ := c' / (2 * K)
      have hα : 0 < α := div_pos hc' (by positivity)
      let w : Fin (k + 1) → ℝ := Fin.snoc w' α
      have hw : ∀ i : Fin (k + 1), 0 < w i :=
        Fin.lastCases (by simp [w, hα]) (fun i ↦ by simp [w, hw' i])
      let c : ℝ := min (c' / 2) (α * d / 2)
      have hc : 0 < c := lt_min (half_pos hc') (by positivity)
      refine ⟨w, c, hw, hc, fun u ↦ ?_⟩
      let u' : Fin k → ℝ := fun i ↦ u i.castSucc
      let y : ℝ := u (Fin.last k)
      rw [Fin.sum_univ_castSucc]
      have htop : ∑ i : Fin k, w i.castSucc * u i.castSucc *
          (∑ j : Fin (k + 1), u j * M i.castSucc j) =
          ∑ i : Fin k, w' i * u' i * (∑ j : Fin k, u' j * M' i j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.sum_univ_castSucc, hlow i.castSucc (Fin.last k) (Fin.castSucc_lt_last i),
          mul_zero, add_zero]
        simp [w, u', M']
      have hlast_row : w (Fin.last k) * u (Fin.last k) *
          (∑ j : Fin (k + 1), u j * M (Fin.last k) j) =
          -α * d * y ^ 2 + α * ∑ j : Fin k, M (Fin.last k) j.castSucc * y * u' j := by
        simp only [w, Fin.snoc_last, y, u', Fin.sum_univ_castSucc]
        have hdiag_last : M (Fin.last k) (Fin.last k) = -d := by dsimp [d]; ring
        rw [hdiag_last, mul_add, Finset.mul_sum]
        have hsum_eq : ∑ x : Fin k, α * u (Fin.last k) *
            (u x.castSucc * M (Fin.last k) x.castSucc) =
            α * ∑ x : Fin k, M (Fin.last k) x.castSucc * u (Fin.last k) * u x.castSucc := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_; ring
        rw [hsum_eq]; ring
      have hyoung : ∑ j : Fin k, M (Fin.last k) j.castSucc * y * u' j ≤
          (d / 2) * y ^ 2 + K * ∑ j : Fin k, (u' j) ^ 2 := by
        have hterm : ∀ j : Fin k, M (Fin.last k) j.castSucc * y * u' j ≤
            (d / (2 * (k + 1 : ℝ))) * y ^ 2 +
              (((k + 1 : ℝ) / (2 * d)) * (M (Fin.last k) j.castSucc) ^ 2) * (u' j) ^ 2 := by
          intro j
          have hsq : 0 ≤ (d * y - (k + 1 : ℝ) * M (Fin.last k) j.castSucc * u' j) ^ 2 :=
            sq_nonneg _
          have hden : 0 < 2 * d * (k + 1 : ℝ) := by positivity
          rw [← mul_le_mul_iff_right₀ hden]
          have hrhs : (2 * d * (k + 1 : ℝ)) * ((d / (2 * (k + 1 : ℝ))) * y ^ 2 +
              (((k + 1 : ℝ) / (2 * d)) * (M (Fin.last k) j.castSucc) ^ 2) * (u' j) ^ 2) =
              d ^ 2 * y ^ 2 + (k + 1 : ℝ) ^ 2 * (M (Fin.last k) j.castSucc) ^ 2 * (u' j) ^ 2 := by
            field_simp [hd.ne', hk1.ne']
          rw [hrhs]; nlinarith
        have hsum1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum1
        have hk_le : (k : ℝ) * (d / (2 * (k + 1 : ℝ))) * y ^ 2 ≤ (d / 2) * y ^ 2 := by
          have hfrac : (k : ℝ) * (d / (2 * (k + 1 : ℝ))) ≤ d / 2 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
            nlinarith
          exact mul_le_mul_of_nonneg_right hfrac (sq_nonneg y)
        have hcs : ∑ j : Fin k,
            (((k + 1 : ℝ) / (2 * d)) * (M (Fin.last k) j.castSucc) ^ 2) * (u' j) ^ 2 ≤
            K * ∑ j : Fin k, (u' j) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hle_sum : (M (Fin.last k) j.castSucc) ^ 2 ≤
              ∑ r : Fin k, (M (Fin.last k) r.castSucc) ^ 2 :=
            Finset.single_le_sum (f := fun r : Fin k ↦ (M (Fin.last k) r.castSucc) ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
          have hmul := mul_le_mul_of_nonneg_left hle_sum
            (show 0 ≤ (k + 1 : ℝ) / (2 * d) by positivity)
          dsimp [K]; linarith
        linarith
      rw [htop, hlast_row, Fin.sum_univ_castSucc, mul_add]
      have h1 := hquad' u'
      have h2 := mul_le_mul_of_nonneg_left hyoung hα.le
      have hαK : α * K = c' / 2 := by dsimp [α]; field_simp [hK.ne']
      have hc1 : -c' + α * K ≤ -c := by rw [hαK]; linarith [min_le_left (c' / 2) (α * d / 2)]
      have hc2 : -(α * d / 2) ≤ -c := by linarith [min_le_right (c' / 2) (α * d / 2)]
      have hsum_nn : 0 ≤ ∑ j : Fin k, (u' j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hy_nn : 0 ≤ y ^ 2 := sq_nonneg y
      change _ ≤ -c * ∑ x : Fin k, (u' x) ^ 2 + -c * y ^ 2
      nlinarith

/-- **Lower-triangular linearization stability on `Fin n → ℝ`**: if `v` is `C¹`, `v xStar = 0`,
and the Jacobian of `v` at `xStar` is lower-triangular (`i < j → ∂_j v_i(xStar) = 0`) with strictly
negative diagonal entries (`∂_i v_i(xStar) < 0`), then `xStar` is locally asymptotically stable. -/
theorem isAsympStableEquilibrium_of_lowerTriangular_neg {n : ℕ}
    {v : (Fin n → ℝ) → (Fin n → ℝ)} {xStar : Fin n → ℝ}
    (hv : ContDiff ℝ 1 v) (hxStar : v xStar = 0)
    (hlow : ∀ i j : Fin n, i < j → fderiv ℝ (fun x ↦ v x i) xStar (Pi.single j 1) = 0)
    (hdiag : ∀ i : Fin n, fderiv ℝ (fun x ↦ v x i) xStar (Pi.single i 1) < 0) :
    IsAsympStableEquilibrium v xStar := by
  let M : Fin n → Fin n → ℝ := fun i j ↦ fderiv ℝ (fun x ↦ v x i) xStar (Pi.single j 1)
  obtain ⟨w, c, hw, hc, hquad⟩ := exists_pos_weights_of_lowerTriangular_neg n M hlow hdiag
  refine isAsympStableEquilibrium_of_fderiv_weighted_negDef hv hxStar hw ⟨c, hc, fun u ↦ ?_⟩
  have hvA : HasFDerivAt v (fderiv ℝ v xStar) xStar :=
    (hv.differentiable one_ne_zero).differentiableAt.hasFDerivAt
  have hentry : ∀ i : Fin n, fderiv ℝ v xStar u i = ∑ j : Fin n, u j * M i j := fun i ↦ by
    let pi_i : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hproj : HasFDerivAt (fun x : Fin n → ℝ ↦ v x i)
        (pi_i.comp (fderiv ℝ v xStar)) xStar := pi_i.hasFDerivAt.comp xStar hvA
    have hf_eq : fderiv ℝ (fun x ↦ v x i) xStar = pi_i.comp (fderiv ℝ v xStar) := hproj.fderiv
    have hu_sum : u = ∑ j : Fin n, u j • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    calc fderiv ℝ v xStar u i
        = fderiv ℝ (fun x ↦ v x i) xStar u := by rw [hf_eq]; rfl
      _ = fderiv ℝ (fun x ↦ v x i) xStar (∑ j : Fin n, u j • Pi.single j (1 : ℝ)) := by
            nth_rw 1 [hu_sum]
      _ = ∑ j : Fin n, u j * M i j := by
            rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_smul, smul_eq_mul]
  simp_rw [hentry]
  exact hquad u

end WeightedAndTriangular

/-! ### 3. One-Dimensional Derivative Criteria and Scalar Benchmarks -/

section ScalarCriteriaAndBenchmarks

private lemma not_isAsympStableEquilibrium_of_pos_Ioo {f : ℝ → ℝ} {xStar r : ℝ}
    (hr : 0 < r) (hpos : ∀ z ∈ Ioo xStar (xStar + r), 0 < f z) :
    ¬ IsAsympStableEquilibrium f xStar := by
  intro h
  rw [isAsympStableEquilibrium_iff] at h
  obtain ⟨δ₁, hδ₁, hstab⟩ := h.2.1 r hr
  obtain ⟨δ₀, hδ₀, hattr⟩ := h.2.2
  have hmin : 0 < min δ₁ (min δ₀ r) := lt_min hδ₁ (lt_min hδ₀ hr)
  let d : ℝ := min δ₁ (min δ₀ r) / 2
  have hd_pos : 0 < d := half_pos hmin
  let x₀ : ℝ := xStar + d
  have hx₀_dist : dist x₀ xStar = d := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hd_pos]
  have hd_lt_δ₁ : d < δ₁ := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hd_lt_δ₀ : d < δ₀ :=
    (half_lt_self hmin).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨⟨x, hx⟩, hconv⟩ := hattr x₀ (hx₀_dist.trans_lt hd_lt_δ₀)
  have hx_lt_upper : ∀ t ≥ (0 : ℝ), x t < xStar + r := fun t ht ↦ by
    have hlt := hstab x₀ (hx₀_dist.trans_lt hd_lt_δ₁) (t + 1) (by linarith) x
      (hx.restrict_Ico (by linarith)) t ⟨ht, by linarith⟩
    rw [Real.dist_eq] at hlt
    linarith [(abs_lt.mp hlt).2]
  let m : ℝ := xStar + d / 2
  have hm_lt_x : ∀ t ≥ (0 : ℝ), m < x t := fun t ht ↦ by
    have hneg := le_below_barrier_Icc (V := fun s ↦ -x s) (V' := fun s ↦ -f (x s)) (B := -m)
      (hx.continuousOn.mono Icc_subset_Ici_self).neg
      (fun s hs ↦ (hx.hasDerivWithinAt_Ici hs.1).neg)
      (by rw [hx.apply_zero]; dsimp [x₀, m]; linarith)
      (fun s hs hle ↦ by
        have hms : m ≤ x s := by linarith
        exact neg_nonpos.mpr (hpos (x s) ⟨by dsimp [m] at hms; linarith, hx_lt_upper s hs.1⟩).le)
      t ⟨ht, le_rfl⟩
    linarith
  obtain ⟨t, ht_ge, ht_lt⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and
      ((hconv x hx).eventually (Iio_mem_nhds (show xStar < m by dsimp [m]; linarith)))).exists
  exact not_lt_of_ge (le_of_lt (hm_lt_x t ht_ge)) ht_lt

/-- **Scalar derivative stability criterion**: if `f : ℝ → ℝ` is `C¹`, `f xStar = 0`, and
`deriv f xStar < 0`, then `xStar` is a locally asymptotically stable equilibrium of `f`. -/
theorem isAsympStableEquilibrium_scalar_of_deriv_neg {f : ℝ → ℝ} {xStar : ℝ}
    (hf : ContDiff ℝ 1 f) (hxStar : f xStar = 0) (hderiv : deriv f xStar < 0) :
    IsAsympStableEquilibrium f xStar := by
  let e : (Fin 1 → ℝ) ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  let v : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun z ↦ e.symm (f (e z))
  let zStar : Fin 1 → ℝ := e.symm xStar
  have hv_conj : (fun y ↦ e (v (e.symm y))) = f := by
    ext y; simp [v]
  have hzStar : e zStar = xStar := e.apply_symm_apply xStar
  rw [← hv_conj, ← hzStar, isAsympStableEquilibrium_conj_iff e]
  have hv_cd : ContDiff ℝ 1 v := e.symm.contDiff.comp (hf.comp e.contDiff)
  have hv0 : v zStar = 0 := by simp [v, zStar, hxStar]
  refine isAsympStableEquilibrium_of_fderiv_weighted_negDef hv_cd hv0 (w := fun _ ↦ 1)
    (fun _ ↦ zero_lt_one) ⟨-deriv f xStar, neg_pos.mpr hderiv, fun u ↦ ?_⟩
  have hfd_f : HasFDerivAt f
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f xStar)) (e zStar) := by
    rw [hzStar]
    exact (hf.differentiable one_ne_zero).differentiableAt.hasDerivAt.hasFDerivAt
  have hfd_v : HasFDerivAt v
      ((e.symm : ℝ →L[ℝ] (Fin 1 → ℝ)).comp
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f xStar)).comp
          (e : (Fin 1 → ℝ) →L[ℝ] ℝ))) zStar :=
    (e.symm : ℝ →L[ℝ] (Fin 1 → ℝ)).hasFDerivAt.comp zStar
      (hfd_f.comp zStar (e : (Fin 1 → ℝ) →L[ℝ] ℝ).hasFDerivAt)
  rw [hfd_v.fderiv, Fin.sum_univ_one, Fin.sum_univ_one]
  have he_u : e u = u 0 := rfl
  have he_symm : ∀ r : ℝ, (e.symm r) 0 = r := fun r ↦ rfl
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul, he_u, he_symm]
  ring_nf; exact le_rfl

/-- **Scalar derivative instability criterion**: if `f : ℝ → ℝ` is `C¹`, `f xStar = 0`, and
`0 < deriv f xStar`, then `xStar` is not locally asymptotically stable for `f`. -/
theorem not_isAsympStableEquilibrium_scalar_of_deriv_pos {f : ℝ → ℝ} {xStar : ℝ}
    (hf : ContDiff ℝ 1 f) (hxStar : f xStar = 0) (hderiv : 0 < deriv f xStar) :
    ¬ IsAsympStableEquilibrium f xStar := by
  have hd : HasDerivAt f (deriv f xStar) xStar :=
    (hf.differentiable one_ne_zero).differentiableAt.hasDerivAt
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hd).eventually (Ioi_mem_nhds hderiv)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hslope)
  refine not_isAsympStableEquilibrium_of_pos_Ioo hr fun z hz ↦ ?_
  have hdist : dist z xStar < r := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)]; linarith [hz.2]
  have hsl : 0 < slope f xStar z := hball hdist (ne_of_gt hz.1)
  rw [slope_def_field, hxStar, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hz.1)] at hsl
  exact hsl

/-- **One-dimensional `C¹` stability equivalence**: at a `C¹` hyperbolic equilibrium `xStar`
(`f xStar = 0` and `deriv f xStar ≠ 0`), local asymptotic stability holds if and only if
`deriv f xStar < 0`. -/
theorem isAsympStableEquilibrium_scalar_iff_deriv_neg {f : ℝ → ℝ} {xStar : ℝ}
    (hf : ContDiff ℝ 1 f) (hxStar : f xStar = 0) (hderiv : deriv f xStar ≠ 0) :
    IsAsympStableEquilibrium f xStar ↔ deriv f xStar < 0 := by
  refine ⟨fun hstab ↦ ?_, isAsympStableEquilibrium_scalar_of_deriv_neg hf hxStar⟩
  rcases lt_or_gt_of_ne hderiv with hlt | hgt
  · exact hlt
  · exact False.elim (not_isAsympStableEquilibrium_scalar_of_deriv_pos hf hxStar hgt hstab)

/-- **Scalar linear contraction benchmark**: `0` is locally asymptotically stable for
`x ↦ -x` on `ℝ`. -/
theorem isAsympStableEquilibrium_neg_id : IsAsympStableEquilibrium (fun x : ℝ ↦ -x) 0 :=
  isAsympStableEquilibrium_scalar_of_deriv_neg contDiff_neg (by simp) (by simp)

/-- **Scalar linear expansion benchmark**: `0` is not locally asymptotically stable for
`x ↦ x` on `ℝ`. -/
theorem not_isAsympStableEquilibrium_id : ¬ IsAsympStableEquilibrium (fun x : ℝ ↦ x) 0 :=
  not_isAsympStableEquilibrium_of_pos_Ioo zero_lt_one fun _ hz ↦ by linarith [hz.1]

/-- **Neutral zero-field benchmark**: `0` is not locally asymptotically stable for the identically
zero vector field on `ℝ` (nearby constant solutions do not converge to `0`). -/
theorem not_isAsympStableEquilibrium_zero : ¬ IsAsympStableEquilibrium (fun _ : ℝ ↦ 0) 0 := by
  intro h
  rw [isAsympStableEquilibrium_iff] at h
  obtain ⟨δ₀, hδ₀, hattr⟩ := h.2.2
  let x₀ : ℝ := δ₀ / 2
  have hx₀_pos : 0 < x₀ := half_pos hδ₀
  have hdist : dist x₀ 0 < δ₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx₀_pos]; exact half_lt_self hδ₀
  have hsol : IsGlobalForwardODESol (fun _ : ℝ ↦ 0) univ x₀ (fun _ ↦ x₀) :=
    isGlobalForwardODESol_iff.mpr ⟨rfl, fun _ _ ↦ mem_univ _,
      fun t _ ↦ (hasDerivAt_const t x₀).hasDerivWithinAt⟩
  have hlim := (hattr x₀ hdist).2 (fun _ ↦ x₀) hsol
  linarith [tendsto_nhds_unique hlim tendsto_const_nhds]

/-- **Cubic finite-time blow-up benchmark**: `0` is not locally asymptotically stable for
`x ↦ x ^ 3` on `ℝ` (verifying that finite-time blow-up trajectories are not vacuously stable). -/
theorem not_isAsympStableEquilibrium_cube : ¬ IsAsympStableEquilibrium (fun x : ℝ ↦ x ^ 3) 0 :=
  not_isAsympStableEquilibrium_of_pos_Ioo zero_lt_one fun z hz ↦ pow_pos (by linarith [hz.1]) 3

end ScalarCriteriaAndBenchmarks

/-! ### 4. Decoupled Fiber Cascade Stability Equivalence and Sign-Flip Dichotomy -/

section DecoupledCascadeDefs

variable {E : Type*} {m : ℕ}

/-- **Decoupled fiber cascade vector field** on `E × (Fin m → ℝ)`: the core state `z.1 : E`
evolves autonomously by `g`, while each scalar fiber coordinate `z.2 s` (`s : Fin m`) evolves by
`h s (z.1, z.2 s)` without inter-fiber coupling. -/
def decoupledCascade (g : E → E) (h : Fin m → E × ℝ → ℝ) (z : E × (Fin m → ℝ)) :
    E × (Fin m → ℝ) :=
  (g z.1, fun s ↦ h s (z.1, z.2 s))

/-- Definitional equality for `ODE.decoupledCascade`. -/
theorem decoupledCascade_def (g : E → E) (h : Fin m → E × ℝ → ℝ) (z : E × (Fin m → ℝ)) :
    decoupledCascade g h z = (g z.1, fun s ↦ h s (z.1, z.2 s)) := rfl

/-- Core (`E`-component) projection of `ODE.decoupledCascade`. -/
@[simp, grind =]
theorem decoupledCascade_fst (g : E → E) (h : Fin m → E × ℝ → ℝ) (z : E × (Fin m → ℝ)) :
    (decoupledCascade g h z).1 = g z.1 := rfl

/-- Fiber (`Fin m → ℝ`-component) projection of `ODE.decoupledCascade`. -/
@[simp, grind =]
theorem decoupledCascade_snd (g : E → E) (h : Fin m → E × ℝ → ℝ) (z : E × (Fin m → ℝ)) :
    (decoupledCascade g h z).2 = fun s ↦ h s (z.1, z.2 s) := rfl

end DecoupledCascadeDefs

section DecoupledCascadeEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma contDiff_decoupledCascade {m : ℕ} {g : E → E} {h : Fin m → E × ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hh : ∀ s, ContDiff ℝ 1 (h s)) :
    ContDiff ℝ 1 (decoupledCascade g h) := by
  refine (hg.comp contDiff_fst).prodMk (contDiff_pi.mpr fun s ↦ ?_)
  have hsnd : ContDiff ℝ 1 (fun z : E × (Fin m → ℝ) ↦ z.2 s) :=
    ((ContinuousLinearMap.proj s (R := ℝ)).comp (ContinuousLinearMap.snd ℝ E (Fin m → ℝ))).contDiff
  exact (hh s).comp (contDiff_fst.prodMk hsnd)

private lemma isGlobalForwardODESol_fst_of_cascade {m : ℕ} {g : E → E} {h : Fin m → E × ℝ → ℝ}
    {z₀ : E × (Fin m → ℝ)} {z : ℝ → E × (Fin m → ℝ)}
    (hz : IsGlobalForwardODESol (decoupledCascade g h) univ z₀ z) :
    IsGlobalForwardODESol g univ z₀.1 (fun t ↦ (z t).1) :=
  isGlobalForwardODESol_iff.mpr ⟨congrArg Prod.fst hz.apply_zero, fun _ _ ↦ mem_univ _,
    fun t ht ↦ by
      have hd := (ContinuousLinearMap.fst ℝ E (Fin m → ℝ)).hasFDerivAt.comp_hasDerivWithinAt t
        (hz.hasDerivWithinAt ht)
      exact hd⟩

private lemma isLocalForwardODESol_fst_of_cascade {m : ℕ} {g : E → E} {h : Fin m → E × ℝ → ℝ}
    {z₀ : E × (Fin m → ℝ)} {T : ℝ} {z : ℝ → E × (Fin m → ℝ)}
    (hz : IsLocalForwardODESol (decoupledCascade g h) univ z₀ T z) :
    IsLocalForwardODESol g univ z₀.1 T (fun t ↦ (z t).1) :=
  isLocalForwardODESol_iff.mpr ⟨hz.nonneg, congrArg Prod.fst hz.apply_zero, fun _ _ ↦ mem_univ _,
    fun t ht ↦ by
      have hd := (ContinuousLinearMap.fst ℝ E (Fin m → ℝ)).hasFDerivAt.comp_hasDerivWithinAt t
        (hz.hasDerivWithinAt ht)
      exact hd⟩

private lemma hasDerivWithinAt_fiberLift {m : ℕ} {g : E → E} {h : Fin m → E × ℝ → ℝ}
    {xStar : E} {yStar : Fin m → ℝ} (hg0 : g xStar = 0)
    (hh0 : ∀ r : Fin m, h r (xStar, yStar r) = 0) (s : Fin m) {u : ℝ → ℝ} {S : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u (h s (xStar, u t)) S t) :
    HasDerivWithinAt (fun τ ↦ (xStar, Function.update yStar s (u τ)))
      (decoupledCascade g h (xStar, Function.update yStar s (u t))) S t := by
  refine ((hasDerivAt_const t xStar).hasDerivWithinAt.congr_deriv hg0.symm).prodMk ?_
  refine hasDerivWithinAt_pi.mpr fun r ↦ ?_
  by_cases hrs : r = s
  · subst hrs; simpa only [Function.update_self, decoupledCascade_snd] using hu
  · simpa only [Function.update_of_ne hrs, decoupledCascade_snd, hh0 r] using
      (hasDerivAt_const t (yStar r)).hasDerivWithinAt

private lemma core_stable_and_fiber_neg_of_cascade {m : ℕ} {g : E → E} {h : Fin m → E × ℝ → ℝ}
    {xStar : E} {yStar : Fin m → ℝ} (hg : ContDiff ℝ 1 g) (hh : ∀ s, ContDiff ℝ 1 (h s))
    (hg0 : g xStar = 0) (hh0 : ∀ s, h s (xStar, yStar s) = 0)
    (hderiv : ∀ s : Fin m, deriv (fun y ↦ h s (xStar, y)) (yStar s) ≠ 0)
    (hcasc : IsAsympStableEquilibrium (decoupledCascade g h) (xStar, yStar)) :
    IsAsympStableEquilibrium g xStar ∧
      ∀ s : Fin m, deriv (fun y ↦ h s (xStar, y)) (yStar s) < 0 := by
  have hg_lip : LocallyLipschitzOn univ g := hg.locallyLipschitz.locallyLipschitzOn
  rw [isAsympStableEquilibrium_iff] at hcasc
  obtain ⟨_, hstab_c, δ₀, hδ₀, hattr_c⟩ := hcasc
  have hg_stab : IsAsympStableEquilibrium g xStar := by
    rw [isAsympStableEquilibrium_iff]
    refine ⟨hg0, fun ε hε ↦ ?_, ⟨δ₀, hδ₀, fun x₀ hx₀ ↦ ?_⟩⟩
    · obtain ⟨δ₁, hδ₁, hε_c⟩ := hstab_c ε hε
      refine ⟨min δ₁ δ₀, lt_min hδ₁ hδ₀, fun x₀ hx₀ T hT x hx t ht ↦ ?_⟩
      have hz₀_δ₀ : dist (x₀, yStar) (xStar, yStar) < δ₀ := by
        simpa [Prod.dist_eq] using hx₀.trans_le (min_le_right _ _)
      have hz₀_δ₁ : dist (x₀, yStar) (xStar, yStar) < δ₁ := by
        simpa [Prod.dist_eq] using hx₀.trans_le (min_le_left _ _)
      obtain ⟨⟨z, hz⟩, _⟩ := hattr_c (x₀, yStar) hz₀_δ₀
      have hx_eq : EqOn x (fun s ↦ (z s).1) (Ico 0 T) :=
        eqOn_Ico_of_locallyLipschitzOn hg_lip hx
          ((isGlobalForwardODESol_fst_of_cascade hz).restrict_Ico hT)
      rw [hx_eq ht]
      exact (le_max_left _ _).trans_lt (hε_c (x₀, yStar) hz₀_δ₁ T hT z (hz.restrict_Ico hT) t ht)
    · have hz₀ : dist (x₀, yStar) (xStar, yStar) < δ₀ := by simpa [Prod.dist_eq] using hx₀
      obtain ⟨⟨z, hz⟩, hconv_z⟩ := hattr_c (x₀, yStar) hz₀
      have hx_glob := isGlobalForwardODESol_fst_of_cascade hz
      refine ⟨⟨fun t ↦ (z t).1, hx_glob⟩, fun x hx ↦ ?_⟩
      have heq : EqOn (fun t ↦ (z t).1) x (Ici 0) :=
        eqOn_Ici_of_locallyLipschitzOn hg_lip hx_glob hx
      have hlim_fst : Tendsto (fun t ↦ (z t).1) atTop (𝓝 xStar) :=
        (continuous_fst.tendsto (xStar, yStar)).comp (hconv_z z hz)
      exact hlim_fst.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ heq ht)
  refine ⟨hg_stab, fun s ↦ ?_⟩
  have hfs_cd : ContDiff ℝ 1 (fun y : ℝ ↦ h s (xStar, y)) :=
    (hh s).comp (contDiff_const.prodMk contDiff_id)
  refine (isAsympStableEquilibrium_scalar_iff_deriv_neg hfs_cd (hh0 s) (hderiv s)).mp ?_
  rw [isAsympStableEquilibrium_iff]
  have hdist_upd : ∀ y₀ : ℝ,
      dist (xStar, Function.update yStar s y₀) (xStar, yStar) ≤ dist y₀ (yStar s) := fun y₀ ↦ by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_pi_le_iff dist_nonneg]
    intro r
    by_cases hrs : r = s
    · subst hrs; simp
    · simp [hrs]
  refine ⟨hh0 s, fun ε hε ↦ ?_, ⟨δ₀, hδ₀, fun y₀ hy₀ ↦ ?_⟩⟩
  · obtain ⟨δ₁, hδ₁, hε_c⟩ := hstab_c ε hε
    refine ⟨δ₁, hδ₁, fun y₀ hy₀ T hT u hu t ht ↦ ?_⟩
    have hlift : IsForwardODESolIco (decoupledCascade g h) univ
        (xStar, Function.update yStar s y₀) T (fun τ ↦ (xStar, Function.update yStar s (u τ))) :=
      isForwardODESolIco_iff.mpr ⟨hT, by simp [hu.apply_zero], fun _ _ ↦ mem_univ _,
        fun τ hτ ↦ hasDerivWithinAt_fiberLift hg0 hh0 s (hu.hasDerivWithinAt hτ)⟩
    have hbd := hε_c _ ((hdist_upd y₀).trans_lt hy₀) T hT _ hlift t ht
    have hpi := (dist_le_pi_dist (Function.update yStar s (u t)) yStar s).trans
      ((le_max_right _ _).trans hbd.le)
    exact lt_of_le_of_lt (by simpa using dist_le_pi_dist (Function.update yStar s (u t)) yStar s)
      ((le_max_right _ _).trans_lt hbd)
  · obtain ⟨⟨z, hz⟩, hconv_z⟩ := hattr_c _ ((hdist_upd y₀).trans_lt hy₀)
    have hconst_x : IsGlobalForwardODESol g univ xStar (fun _ ↦ xStar) :=
      isGlobalForwardODESol_iff.mpr ⟨rfl, fun _ _ ↦ mem_univ _,
        fun t _ ↦ (hasDerivAt_const t xStar).hasDerivWithinAt.congr_deriv hg0.symm⟩
    have hzx_eq : EqOn (fun t ↦ (z t).1) (fun _ ↦ xStar) (Ici 0) :=
      eqOn_Ici_of_locallyLipschitzOn hg_lip (isGlobalForwardODESol_fst_of_cascade hz) hconst_x
    have hu_glob : IsGlobalForwardODESol (fun y ↦ h s (xStar, y)) univ y₀
        (fun t ↦ (z t).2 s) := by
      refine isGlobalForwardODESol_iff.mpr ⟨?_, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
      · have h0 := congrArg (fun p : E × (Fin m → ℝ) ↦ p.2 s) hz.apply_zero
        simpa using h0
      · have h2 : HasDerivWithinAt (fun τ ↦ (z τ).2) ((decoupledCascade g h (z t)).2) (Ici 0) t :=
          (ContinuousLinearMap.snd ℝ E (Fin m → ℝ)).hasFDerivAt.comp_hasDerivWithinAt t
            (hz.hasDerivWithinAt ht)
        have hs_d := hasDerivWithinAt_pi.mp h2 s
        simpa only [decoupledCascade_snd, hzx_eq ht] using hs_d
    refine ⟨⟨fun t ↦ (z t).2 s, hu_glob⟩, fun u hu ↦ ?_⟩
    have hlift_g : IsGlobalForwardODESol (decoupledCascade g h) univ
        (xStar, Function.update yStar s y₀) (fun τ ↦ (xStar, Function.update yStar s (u τ))) :=
      isGlobalForwardODESol_iff.mpr ⟨by simp [hu.apply_zero], fun _ _ ↦ mem_univ _,
        fun τ hτ ↦ hasDerivWithinAt_fiberLift hg0 hh0 s (hu.hasDerivWithinAt hτ)⟩
    have hlim_snd : Tendsto (fun τ ↦ Function.update yStar s (u τ)) atTop (𝓝 yStar) :=
      (continuous_snd.tendsto (xStar, yStar)).comp (hconv_z _ hlift_g)
    have hlim_s := tendsto_pi_nhds.mp hlim_snd s
    simpa using hlim_s

private lemma exists_fiber_dissipation_bounds {φ : E × ℝ → ℝ} {xStar : E} {y₀Star : ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφ0 : φ (xStar, y₀Star) = 0)
    (hneg : deriv (fun y ↦ φ (xStar, y)) y₀Star < 0) :
    ∃ R₀ > (0 : ℝ), ∃ μ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ x : E, ∀ y : ℝ, dist x xStar ≤ R₀ → |y - y₀Star| ≤ R₀ →
        2 * (y - y₀Star) * φ (x, y) ≤ -μ * (y - y₀Star) ^ 2 + C * (dist x xStar) ^ 2 := by
  let a : ℝ := -deriv (fun y ↦ φ (xStar, y)) y₀Star
  have ha : 0 < a := neg_pos.mpr hneg
  have hpart_deriv : ∀ x : E, ∀ y : ℝ,
      HasDerivAt (fun u ↦ φ (x, u)) (fderiv ℝ φ (x, y) (0, 1)) y := fun x y ↦ by
    have h1 := ((hφ.differentiable one_ne_zero).differentiableAt (x := (x, y))).hasFDerivAt
    exact h1.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  have hpart_at_star : fderiv ℝ φ (xStar, y₀Star) (0, 1) = -a := by
    rw [(hpart_deriv xStar y₀Star).deriv.symm]; dsimp [a]; ring
  have hcont_fy : Continuous (fun p : E × ℝ ↦ fderiv ℝ φ p (0, 1)) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hev_fy : ∀ᶠ p : E × ℝ in 𝓝 (xStar, y₀Star), fderiv ℝ φ p (0, 1) < -(a / 2) :=
    (hcont_fy.tendsto (xStar, y₀Star)).eventually
      (Iio_mem_nhds (by rw [hpart_at_star]; linarith))
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.eventually_nhds_iff.mp hev_fy
  have hφx_lip : LocallyLipschitz (fun x : E ↦ φ (x, y₀Star)) :=
    (hφ.comp (contDiff_id.prodMk contDiff_const)).locallyLipschitz
  obtain ⟨K_lip, s_lip, hs_lip, hlip_on⟩ := hφx_lip xStar
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp hs_lip
  let R₀ : ℝ := min (r₁ / 2) (r₂ / 2)
  have hR₀ : 0 < R₀ := lt_min (half_pos hr₁) (half_pos hr₂)
  let L : ℝ := (K_lip : ℝ) + 1
  have hL : 0 < L := by positivity
  refine ⟨R₀, hR₀, a / 2, half_pos ha, 2 * L ^ 2 / a, div_pos (by positivity) ha,
    fun x y hx hy ↦ ?_⟩
  have hfy_le : ∀ u ∈ Icc (min y y₀Star) (max y y₀Star),
      fderiv ℝ φ (x, u) (0, 1) ≤ -(a / 2) := fun u hu ↦ by
    have hu_abs : |u - y₀Star| ≤ R₀ := by
      rw [abs_sub_le_iff] at hy ⊢
      rcases le_total y y₀Star with hle | hge
      · rw [min_eq_left hle, max_eq_right hle] at hu
        exact ⟨by linarith [hu.2], by linarith [hu.1, hy.2]⟩
      · rw [min_eq_right hge, max_eq_left hge] at hu
        exact ⟨by linarith [hu.2, hy.1], by linarith [hu.1]⟩
    have hdist_p : dist (x, u) (xStar, y₀Star) < r₁ := by
      rw [Prod.dist_eq, Real.dist_eq]
      exact (max_le hx hu_abs).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₁))
    exact (hball₁ hdist_p).le
  have hmvt : (y - y₀Star) * (φ (x, y) - φ (x, y₀Star)) ≤ -(a / 2) * (y - y₀Star) ^ 2 := by
    let ψ : ℝ → ℝ := fun u ↦ φ (x, u) + (a / 2) * u
    have hψ_d : ∀ u : ℝ, HasDerivAt ψ (fderiv ℝ φ (x, u) (0, 1) + a / 2) u := fun u ↦
      (hpart_deriv x u).add ((hasDerivAt_id u).const_mul (a / 2) |>.congr_deriv (by ring))
    have hψ_anti : AntitoneOn ψ (Icc (min y y₀Star) (max y y₀Star)) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (fun u _ ↦ (hψ_d u).continuousAt.continuousWithinAt)
        (fun u _ ↦ (hψ_d u).hasDerivWithinAt)
        (fun u hu ↦ by linarith [hfy_le u (interior_subset hu)])
    have hle_ψ := hψ_anti ⟨le_rfl, min_le_max⟩ ⟨min_le_max, le_rfl⟩ min_le_max
    rcases le_total y₀Star y with hle | hge
    · rw [min_eq_right hle, max_eq_left hle] at hle_ψ
      dsimp [ψ] at hle_ψ
      have hdiff : φ (x, y) - φ (x, y₀Star) ≤ -(a / 2) * (y - y₀Star) := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hdiff (sub_nonneg.mpr hle)]
    · rw [min_eq_left hge, max_eq_right hge] at hle_ψ
      dsimp [ψ] at hle_ψ
      have hdiff : -(a / 2) * (y - y₀Star) ≤ φ (x, y) - φ (x, y₀Star) := by linarith
      have hmul := mul_le_mul_of_nonpos_left hdiff (sub_nonpos.mpr hge)
      linarith
  have hx_mem : x ∈ s_lip :=
    hball₂ (hx.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₂)))
  have hstar_mem : xStar ∈ s_lip := hball₂ (by simp [hr₂])
  have hφx_bd : |φ (x, y₀Star)| ≤ L * dist x xStar := by
    have hd := hlip_on.dist_le_mul x hx_mem xStar hstar_mem
    rw [Real.dist_eq, hφ0, sub_zero] at hd
    exact hd.trans (by dsimp [L]; nlinarith [dist_nonneg (x := x) (y := xStar)])
  have hcross : (y - y₀Star) * φ (x, y₀Star) ≤
      (a / 4) * (y - y₀Star) ^ 2 + (L ^ 2 / a) * (dist x xStar) ^ 2 := by
    have h1 : (y - y₀Star) * φ (x, y₀Star) ≤ |y - y₀Star| * (L * dist x xStar) := by
      calc (y - y₀Star) * φ (x, y₀Star) ≤ |(y - y₀Star) * φ (x, y₀Star)| := le_abs_self _
        _ = |y - y₀Star| * |φ (x, y₀Star)| := abs_mul _ _
        _ ≤ |y - y₀Star| * (L * dist x xStar) :=
            mul_le_mul_of_nonneg_left hφx_bd (abs_nonneg _)
    have h2 : |y - y₀Star| * (L * dist x xStar) ≤
        (a / 4) * (y - y₀Star) ^ 2 + (L ^ 2 / a) * (dist x xStar) ^ 2 := by
      have hsq : 0 ≤ ((a / 2) * |y - y₀Star| - L * dist x xStar) ^ 2 := sq_nonneg _
      rw [← mul_le_mul_iff_right₀ ha]
      have hrhs : a * ((a / 4) * (y - y₀Star) ^ 2 + (L ^ 2 / a) * (dist x xStar) ^ 2) =
          (a ^ 2 / 4) * |y - y₀Star| ^ 2 + L ^ 2 * (dist x xStar) ^ 2 := by
        rw [sq_abs]; field_simp [ha.ne']
      rw [hrhs]; nlinarith
    exact h1.trans h2
  have hsplit : (y - y₀Star) * φ (x, y) =
      (y - y₀Star) * (φ (x, y) - φ (x, y₀Star)) + (y - y₀Star) * φ (x, y₀Star) := by ring
  have hfin : 2 * ((a / 4) * (y - y₀Star) ^ 2 + (L ^ 2 / a) * (dist x xStar) ^ 2) =
      (a / 2) * (y - y₀Star) ^ 2 + (2 * L ^ 2 / a) * (dist x xStar) ^ 2 := by ring
  linarith

end DecoupledCascadeEquiv

section FiberComparisonHelpers

private lemma fiber_sq_lt_Icc {E : Type*} [PseudoMetricSpace E]
    {φ : E × ℝ → ℝ} {xStar : E} {y₀Star R₀ μ C ρ η_x T : ℝ}
    {x : ℝ → E} {y : ℝ → ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ) (hρ_le : ρ ≤ R₀)
    (hη_le : η_x ≤ R₀) (hCη : C * η_x ^ 2 ≤ (μ / 2) * (ρ / 2) ^ 2)
    (hdiss : ∀ z : E, ∀ w : ℝ, dist z xStar ≤ R₀ → |w - y₀Star| ≤ R₀ →
      2 * (w - y₀Star) * φ (z, w) ≤ -μ * (w - y₀Star) ^ 2 + C * (dist z xStar) ^ 2)
    (hx_bd : ∀ t ∈ Icc 0 T, dist (x t) xStar < η_x)
    (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_d : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (φ (x t, y t)) (Ici t) t)
    (hy0 : |y 0 - y₀Star| < ρ / 4) :
    ∀ t ∈ Icc 0 T, |y t - y₀Star| < ρ / 2 := by
  let V : ℝ → ℝ := fun t ↦ (y t - y₀Star) ^ 2
  let V' : ℝ → ℝ := fun t ↦ 2 * (y t - y₀Star) * φ (x t, y t)
  let B : ℝ := (ρ / 2) ^ 2
  have hB_pos : 0 < B := sq_pos_of_pos (half_pos hρ)
  have hV_cont : ContinuousOn V (Icc 0 T) := (hy_cont.sub continuousOn_const).pow 2
  have hVd : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦
    (((hy_d s hs).sub_const y₀Star).pow 2).congr_deriv (by dsimp [V']; ring)
  have hV0_lt : V 0 < B / 2 := by
    have hsq : (y 0 - y₀Star) ^ 2 < (ρ / 4) ^ 2 := by
      rw [← sq_abs]; exact pow_lt_pow_left₀ hy0 (abs_nonneg _) two_ne_zero
    dsimp [V, B]; linarith [sq_pos_of_pos hρ]
  intro t ht
  suffices hVt : V t < B by
    have habs : |y t - y₀Star| ^ 2 < (ρ / 2) ^ 2 := by rw [sq_abs]; exact hVt
    nlinarith [abs_nonneg (y t - y₀Star)]
  by_contra hnot
  have hBt : B ≤ V t := not_lt.mp hnot
  let S : Set ℝ := {s ∈ Icc 0 t | B ≤ V s}
  have hS_closed : IsClosed S :=
    (hV_cont.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Ici
  let tstar : ℝ := sInf S
  have hmem : tstar ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht.1, le_rfl⟩, hBt⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have hlt0 : 0 < tstar := lt_of_le_of_ne hmem.1.1 (fun h ↦ by linarith [h ▸ hmem.2])
  have hbefore : ∀ s ∈ Ico 0 tstar, V s < B := fun s hs ↦ by
    by_contra hge
    exact (not_le_of_gt hs.2)
      (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hge⟩)
  have haff : ∀ s ∈ Ico 0 tstar, V' s ≤ -μ * V s + (μ / 2) * B := fun s hs ↦ by
    have hs_T : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩
    have hx_le : dist (x s) xStar ≤ R₀ := (hx_bd s (Ico_subset_Icc_self hs_T)).le.trans hη_le
    have hy_le : |y s - y₀Star| ≤ R₀ := by
      have habs_sq : |y s - y₀Star| ^ 2 < (ρ / 2) ^ 2 := by rw [sq_abs]; exact hbefore s hs
      have habs_lt : |y s - y₀Star| < ρ / 2 := by nlinarith [abs_nonneg (y s - y₀Star)]
      linarith
    have hd := hdiss (x s) (y s) hx_le hy_le
    have hx_sq : (dist (x s) xStar) ^ 2 ≤ η_x ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (hx_bd s (Ico_subset_Icc_self hs_T)).le 2
    have hCx : C * (dist (x s) xStar) ^ 2 ≤ (μ / 2) * B :=
      (mul_le_mul_of_nonneg_left hx_sq hC).trans hCη
    dsimp [V', V]; linarith
  have hW_cont : ContinuousOn (fun s ↦ V s - B / 2) (Icc 0 tstar) :=
    (hV_cont.mono (Icc_subset_Icc_right (hmem.1.2.trans ht.2))).sub continuousOn_const
  have hW_d : ∀ s ∈ Ico 0 tstar, HasDerivWithinAt (fun s ↦ V s - B / 2) (V' s) (Ici s) s :=
    fun s hs ↦ (hVd s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩).sub_const (B / 2)
  have hW_le : ∀ s ∈ Ico 0 tstar, V' s ≤ -μ * (V s - B / 2) := fun s hs ↦ by
    linarith [haff s hs]
  have hbound := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hW_cont hW_d hW_le ⟨hlt0.le, le_rfl⟩
  have hexp_pos : 0 < Real.exp (-(μ * (tstar - 0))) := Real.exp_pos _
  have hneg_init : V 0 - B / 2 < 0 := by linarith
  have hprod_neg : (V 0 - B / 2) * Real.exp (-(μ * (tstar - 0))) < 0 :=
    mul_neg_of_neg_of_pos hneg_init hexp_pos
  linarith [hmem.2]

private lemma exists_pos_le_fin {m : ℕ} {r : ℝ} (hr : 0 < r) (f : Fin m → ℝ)
    (hf : ∀ s, 0 < f s) : ∃ δ > (0 : ℝ), δ ≤ r ∧ ∀ s, δ ≤ f s := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨r, hr, le_rfl, fun s ↦ s.elim0⟩
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
    refine ⟨min r (Finset.univ.inf' hne f),
      lt_min hr ((Finset.lt_inf'_iff hne).mpr fun s _ ↦ hf s), min_le_left _ _,
      fun s ↦ (min_le_right _ _).trans (Finset.inf'_le f (Finset.mem_univ s))⟩

private lemma tendsto_zero_of_affine_forcing {V V' q : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hV_nn : ∀ t ≥ 0, 0 ≤ V t) (hq_nn : ∀ t ≥ 0, 0 ≤ q t)
    (hV_cont : ContinuousOn V (Ici 0))
    (hV_d : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' t) (Ici t) t)
    (hode : ∀ t ∈ Ici (0 : ℝ), V' t ≤ -μ * V t + q t)
    (hq_tend : Tendsto q atTop (𝓝 0)) :
    Tendsto V atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hq_tend ((μ / 2) * η) (mul_pos (half_pos hμ) hη)
  let T₀ : ℝ := max 0 T₁
  have hT₀_nn : 0 ≤ T₀ := le_max_left _ _
  have hle_T₀ : ∀ t ∈ Ici T₀, V' t ≤ -μ * V t + (μ / 2) * η := fun t ht ↦ by
    have h1 := hode t (hT₀_nn.trans ht)
    have h2 := hT₁ t ((le_max_right 0 T₁).trans ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hq_nn t (hT₀_nn.trans ht))] at h2
    linarith
  have hexp0 : Tendsto (fun t : ℝ ↦ V T₀ * Real.exp (-μ * (t - T₀))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ -μ * (t - T₀)) atTop atBot :=
      (tendsto_atTop_add_const_right atTop (-T₀) tendsto_id).const_mul_atTop_of_neg
        (neg_neg_of_pos hμ)
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (V T₀)
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hexp0 (η / 2) (half_pos hη)
  refine ⟨max T₀ T₂, fun t ht ↦ ?_⟩
  have ht0 : T₀ ≤ t := (le_max_left T₀ T₂).trans ht
  have haff := le_affine_exp_of_hasDerivWithinAt_le hμ (hV_cont.mono (Ici_subset_Ici.mpr hT₀_nn))
    (fun r hr ↦ hV_d r (hT₀_nn.trans hr)) hle_T₀ ht0
  have hdec := hT₂ t ((le_max_right T₀ T₂).trans ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (hV_nn T₀ hT₀_nn)
    (Real.exp_pos _).le)] at hdec
  have hratio : ((μ / 2) * η) / μ = η / 2 := by field_simp [hμ.ne']
  have h1m : 1 - Real.exp (-μ * (t - T₀)) ≤ 1 := by
    linarith [Real.exp_pos (-μ * (t - T₀))]
  have hterm2 : (((μ / 2) * η) / μ) * (1 - Real.exp (-μ * (t - T₀))) ≤ η / 2 := by
    rw [hratio]; exact mul_le_of_le_one_right (half_pos hη).le h1m
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hV_nn t (hT₀_nn.trans ht0))]
  linarith

end FiberComparisonHelpers

section DecoupledCascadeMain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Decoupled fiber cascade asymptotic stability equivalence**: on a finite-dimensional real
normed space `E`, let `g : E → E` and `h s : E × ℝ → ℝ` (`s : Fin m`) be `C¹` with equilibrium
`(xStar, yStar)` (`g xStar = 0` and `h s (xStar, yStar s) = 0`) and nonzero vertical fiber
derivatives `deriv (fun y ↦ h s (xStar, y)) (yStar s) ≠ 0`. Then `(xStar, yStar)` is locally
asymptotically stable for `decoupledCascade g h` if and only if `xStar` is locally asymptotically
stable for `g` and every vertical fiber derivative is strictly negative. -/
theorem isAsympStableEquilibrium_decoupledCascade_iff
    {g : E → E} {m : ℕ} {h : Fin m → E × ℝ → ℝ} {xStar : E} {yStar : Fin m → ℝ}
    (hg : ContDiff ℝ 1 g) (hh : ∀ s, ContDiff ℝ 1 (h s))
    (hg0 : g xStar = 0) (hh0 : ∀ s, h s (xStar, yStar s) = 0)
    (hderiv : ∀ s : Fin m, deriv (fun y ↦ h s (xStar, y)) (yStar s) ≠ 0) :
    IsAsympStableEquilibrium (decoupledCascade g h) (xStar, yStar) ↔
      IsAsympStableEquilibrium g xStar ∧
        ∀ s : Fin m, deriv (fun y ↦ h s (xStar, y)) (yStar s) < 0 := by
  refine ⟨core_stable_and_fiber_neg_of_cascade hg hh hg0 hh0 hderiv, fun ⟨hg_stab, hh_neg⟩ ↦ ?_⟩
  choose R₀ hR₀ μ hμ C hC hdiss using
    fun s : Fin m ↦ exists_fiber_dissipation_bounds (hh s) (hh0 s) (hh_neg s)
  have hcasc_lip : LocallyLipschitzOn univ (decoupledCascade g h) :=
    (contDiff_decoupledCascade hg hh).locallyLipschitz.locallyLipschitzOn
  have hg_lip : LocallyLipschitzOn univ g := hg.locallyLipschitz.locallyLipschitzOn
  rw [isAsympStableEquilibrium_iff] at hg_stab ⊢
  obtain ⟨_, hstab_g, δ₀_g, hδ₀_g, hattr_g⟩ := hg_stab
  have hcasc_eq0 : decoupledCascade g h (xStar, yStar) = 0 := by
    ext1; · exact hg0
    · ext s; exact hh0 s
  have hstep_radius : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ ρ_f : Fin m → ℝ,
      δ ≤ δ₀_g ∧ (∀ s, 0 < ρ_f s ∧ ρ_f s ≤ min ε (R₀ s)) ∧
      ∀ z₀ : E × (Fin m → ℝ), dist z₀ (xStar, yStar) < δ →
        ∀ T ≥ (0 : ℝ), ∀ z : ℝ → E × (Fin m → ℝ),
          IsLocalForwardODESol (decoupledCascade g h) univ z₀ T z →
          ∀ t ∈ Icc 0 T, dist ((z t).1) xStar < ε ∧
            ∀ s : Fin m, |(z t).2 s - yStar s| < ρ_f s / 2 := by
    intro ε hε
    let ρ_f : Fin m → ℝ := fun s ↦ min ε (R₀ s)
    have hρ_pos : ∀ s, 0 < ρ_f s := fun s ↦ lt_min hε (hR₀ s)
    let η_f : Fin m → ℝ := fun s ↦
      min (R₀ s) (Real.sqrt (((μ s / 2) * (ρ_f s / 2) ^ 2) / C s))
    have hη_pos : ∀ s, 0 < η_f s := fun s ↦
      lt_min (hR₀ s) (Real.sqrt_pos.mpr (div_pos (mul_pos (half_pos (hμ s))
        (sq_pos_of_pos (half_pos (hρ_pos s)))) (hC s)))
    obtain ⟨η_x, hη_x_pos, hη_x_ε, hη_x_le⟩ := exists_pos_le_fin hε η_f hη_pos
    obtain ⟨δ_gx, hδ_gx_pos, hδ_gx⟩ := hstab_g η_x hη_x_pos
    obtain ⟨δ, hδ_pos, hδ_le_base, hδ_le_ρ⟩ :=
      exists_pos_le_fin (lt_min hδ_gx_pos hδ₀_g) (fun s ↦ ρ_f s / 4)
        (fun s ↦ div_pos (hρ_pos s) four_pos)
    refine ⟨δ, hδ_pos, ρ_f, hδ_le_base.trans (min_le_right _ _),
      fun s ↦ ⟨hρ_pos s, le_rfl⟩, fun z₀ hz₀ T hT z hz t ht ↦ ?_⟩
    have hx₀_δ₀ : dist z₀.1 xStar < δ₀_g :=
      (le_max_left _ _).trans_lt (hz₀.trans_le (hδ_le_base.trans (min_le_right _ _)))
    have hx₀_δgx : dist z₀.1 xStar < δ_gx :=
      (le_max_left _ _).trans_lt (hz₀.trans_le (hδ_le_base.trans (min_le_left _ _)))
    obtain ⟨⟨x_glob, hx_glob⟩, _⟩ := hattr_g z₀.1 hx₀_δ₀
    have hx_eq : EqOn (fun r ↦ (z r).1) x_glob (Icc 0 T) :=
      eqOn_Icc_of_locallyLipschitzOn hg_lip (isLocalForwardODESol_fst_of_cascade hz)
        (hx_glob.restrict_Icc hT)
    have hx_lt_η : ∀ r ∈ Icc 0 T, dist ((z r).1) xStar < η_x := fun r hr ↦ by
      have hzr : (z r).1 = x_glob r := hx_eq hr
      rw [hzr]
      exact hδ_gx z₀.1 hx₀_δgx (T + 1) (by linarith) x_glob
        (hx_glob.restrict_Ico (by linarith)) r ⟨hr.1, by linarith [hr.2]⟩
    refine ⟨(hx_lt_η t ht).trans_le hη_x_ε, fun s ↦ ?_⟩
    have hy_cont : ContinuousOn (fun r ↦ (z r).2 s) (Icc 0 T) :=
      ((continuous_apply s).comp continuous_snd).comp_continuousOn hz.continuousOn
    have hy_d : ∀ r ∈ Ico 0 T,
        HasDerivWithinAt (fun τ ↦ (z τ).2 s) (h s ((z r).1, (z r).2 s)) (Ici r) r := fun r hr ↦ by
      have h2 := (ContinuousLinearMap.snd ℝ E (Fin m → ℝ)).hasFDerivAt.comp_hasDerivWithinAt r
        (hz.hasDerivWithinAt_Ici hr)
      exact hasDerivWithinAt_pi.mp h2 s
    have hy0 : |(z 0).2 s - yStar s| < ρ_f s / 4 := by
      rw [hz.apply_zero, ← Real.dist_eq]
      exact (dist_le_pi_dist z₀.2 yStar s).trans_lt
        ((le_max_right _ _).trans_lt (hz₀.trans_le (hδ_le_ρ s)))
    have hCη_s : C s * η_x ^ 2 ≤ (μ s / 2) * (ρ_f s / 2) ^ 2 := by
      have hle_sqrt : η_x ≤ Real.sqrt (((μ s / 2) * (ρ_f s / 2) ^ 2) / C s) :=
        (hη_x_le s).trans (min_le_right _ _)
      have hsq := pow_le_pow_left₀ hη_x_pos.le hle_sqrt 2
      rw [Real.sq_sqrt (div_nonneg (mul_nonneg (half_pos (hμ s)).le (sq_nonneg _)) (hC s).le),
        le_div_iff₀ (hC s), mul_comm] at hsq
      exact hsq
    exact fiber_sq_lt_Icc (hC s).le (hρ_pos s) (min_le_right _ _)
      ((hη_x_le s).trans (min_le_left _ _)) hCη_s (hdiss s) hx_lt_η hy_cont hy_d hy0 t ht
  refine ⟨hcasc_eq0, fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨δ, hδ, ρ_f, _, hρ_le, hstep⟩ := hstep_radius ε hε
    refine ⟨δ, hδ, fun z₀ hz₀ T _ z hz t ht ↦ ?_⟩
    obtain ⟨hx_bd, hy_bd⟩ := hstep z₀ hz₀ t ht.1 z (hz.restrict_Icc ht.1 ht.2) t ⟨ht.1, le_rfl⟩
    rw [Prod.dist_eq]
    refine max_lt hx_bd ((dist_pi_lt_iff hε).mpr fun s ↦ ?_)
    rw [Real.dist_eq]
    exact (hy_bd s).trans_le ((half_le_self (hρ_le s).1.le).trans ((hρ_le s).2.trans
      (min_le_left _ _)))
  · obtain ⟨ε₀, hε₀, _, hε₀_R₀⟩ := exists_pos_le_fin zero_lt_one R₀ hR₀
    obtain ⟨δ₀, hδ₀, ρ_f, hδ₀_g_le, hρ_le, hstep⟩ := hstep_radius ε₀ hε₀
    refine ⟨δ₀, hδ₀, fun z₀ hz₀ ↦ ⟨?_, fun z hz ↦ ?_⟩⟩
    · have hz₀_ball : z₀ ∈ closedBall (xStar, yStar) ε₀ := by
        obtain ⟨hx0, hy0⟩ := hstep z₀ hz₀ 0 le_rfl (fun _ ↦ z₀)
          (IsLocalForwardODESol.of_zero rfl (mem_univ _)) 0 ⟨le_rfl, le_rfl⟩
        rw [mem_closedBall, Prod.dist_eq]
        refine max_le hx0.le ((dist_pi_le_iff hε₀.le).mpr fun s ↦ ?_)
        rw [Real.dist_eq]
        exact (hy0 s).le.trans ((half_le_self (hρ_le s).1.le).trans ((hρ_le s).2.trans
          (min_le_left _ _)))
      have htrap : ∀ T ≥ 0, ∀ z : ℝ → E × (Fin m → ℝ),
          IsLocalForwardODESol (decoupledCascade g h) univ z₀ T z →
          ∀ t ∈ Icc 0 T, z t ∈ closedBall (xStar, yStar) ε₀ := fun T hT z hz t ht ↦ by
        obtain ⟨hx_t, hy_t⟩ := hstep z₀ hz₀ T hT z hz t ht
        rw [mem_closedBall, Prod.dist_eq]
        refine max_le hx_t.le ((dist_pi_le_iff hε₀.le).mpr fun s ↦ ?_)
        rw [Real.dist_eq]
        exact (hy_t s).le.trans ((half_le_self (hρ_le s).1.le).trans ((hρ_le s).2.trans
          (min_le_left _ _)))
      obtain ⟨z, hz, _⟩ := exists_globalForwardODESol_of_compact_trap isOpen_univ hcasc_lip
        (isCompact_closedBall (xStar, yStar) ε₀) (subset_univ _) hz₀_ball htrap
      exact ⟨z, hz⟩
    · have hx₀_g : dist z₀.1 xStar < δ₀_g := (le_max_left _ _).trans_lt (hz₀.trans_le hδ₀_g_le)
      have hx_tend : Tendsto (fun t ↦ (z t).1) atTop (𝓝 xStar) :=
        (hattr_g z₀.1 hx₀_g).2 _ (isGlobalForwardODESol_fst_of_cascade hz)
      refine hx_tend.prodMk_nhds (tendsto_pi_nhds.mpr fun s ↦ ?_)
      let Vs : ℝ → ℝ := fun t ↦ ((z t).2 s - yStar s) ^ 2
      let Vs' : ℝ → ℝ := fun t ↦ 2 * ((z t).2 s - yStar s) * h s ((z t).1, (z t).2 s)
      have hVs_cont : ContinuousOn Vs (Ici 0) :=
        ((((continuous_apply s).comp continuous_snd).comp_continuousOn hz.continuousOn).sub
          continuousOn_const).pow 2
      have hVs_d : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt Vs (Vs' t) (Ici t) t := fun t ht ↦ by
        have h2 := (ContinuousLinearMap.snd ℝ E (Fin m → ℝ)).hasFDerivAt.comp_hasDerivWithinAt t
          (hz.hasDerivWithinAt_Ici ht)
        exact (((hasDerivWithinAt_pi.mp h2 s).sub_const (yStar s)).pow 2).congr_deriv
          (by dsimp [Vs']; ring)
      have hVs_ode : ∀ t ∈ Ici (0 : ℝ),
          Vs' t ≤ -μ s * Vs t + C s * (dist ((z t).1) xStar) ^ 2 := fun t ht ↦ by
        obtain ⟨hx_t, hy_t⟩ := hstep z₀ hz₀ t ht z (hz.restrict_Icc ht) t ⟨ht, le_rfl⟩
        have hy_R₀ : |(z t).2 s - yStar s| ≤ R₀ s :=
          (hy_t s).le.trans ((half_le_self (hρ_le s).1.le).trans ((hρ_le s).2.trans
            (min_le_right _ _)))
        exact hdiss s ((z t).1) ((z t).2 s) (hx_t.le.trans (hε₀_R₀ s)) hy_R₀
      have hdx_zero : Tendsto (fun t ↦ C s * (dist ((z t).1) xStar) ^ 2) atTop (𝓝 0) := by
        simpa using ((tendsto_iff_dist_tendsto_zero.mp hx_tend).pow 2).const_mul (C s)
      have hVs_tend : Tendsto Vs atTop (𝓝 0) :=
        tendsto_zero_of_affine_forcing (hμ s) (fun _ _ ↦ sq_nonneg _)
          (fun _ _ ↦ mul_nonneg (hC s).le (sq_nonneg _)) hVs_cont hVs_d hVs_ode hdx_zero
      rw [tendsto_iff_dist_tendsto_zero]
      have hsqrt_tend : Tendsto (fun t ↦ Real.sqrt (Vs t)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).comp hVs_tend
      refine hsqrt_tend.congr fun t ↦ ?_
      dsimp [Vs]
      rw [Real.sqrt_sq_eq_abs, Real.dist_eq]

/-- **Cascade sign-flip stability dichotomy**: if the core equilibrium `xStar` is locally
asymptotically stable for `g` and all fiber equations share a common nonzero vertical derivative
`a ≠ 0` at `(xStar, yStar s)`, then `(xStar, yStar)` is locally asymptotically stable for either
`decoupledCascade g h` or the sign-flipped fiber system `decoupledCascade g (fun s z ↦ -h s z)`. -/
theorem isAsympStableEquilibrium_decoupledCascade_or_neg
    {g : E → E} {m : ℕ} {h : Fin m → E × ℝ → ℝ} {xStar : E} {yStar : Fin m → ℝ} {a : ℝ}
    (hg : ContDiff ℝ 1 g) (hh : ∀ s, ContDiff ℝ 1 (h s))
    (hg0 : g xStar = 0) (hh0 : ∀ s, h s (xStar, yStar s) = 0)
    (ha_eq : ∀ s : Fin m, deriv (fun y ↦ h s (xStar, y)) (yStar s) = a) (ha_ne : a ≠ 0)
    (hg_stab : IsAsympStableEquilibrium g xStar) :
    IsAsympStableEquilibrium (decoupledCascade g h) (xStar, yStar) ∨
      IsAsympStableEquilibrium (decoupledCascade g (fun s z ↦ -h s z)) (xStar, yStar) := by
  rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
  · left
    exact (isAsympStableEquilibrium_decoupledCascade_iff hg hh hg0 hh0
      (fun s ↦ (ha_eq s).trans_ne ha_ne)).mpr ⟨hg_stab, fun s ↦ (ha_eq s).trans_lt ha_neg⟩
  · right
    have hh_neg_cd : ∀ s, ContDiff ℝ 1 (fun z ↦ -h s z) := fun s ↦ (hh s).neg
    have hh_neg_0 : ∀ s, -h s (xStar, yStar s) = 0 := fun s ↦ by simp [hh0 s]
    have hderiv_neg : ∀ s : Fin m, deriv (fun y ↦ -h s (xStar, y)) (yStar s) = -a := fun s ↦ by
      change deriv (-(fun y ↦ h s (xStar, y))) (yStar s) = -a
      rw [deriv.neg, ha_eq s]
    exact (isAsympStableEquilibrium_decoupledCascade_iff hg hh_neg_cd hg0 hh_neg_0
      (fun s ↦ (hderiv_neg s).trans_ne (neg_ne_zero.mpr ha_ne))).mpr
      ⟨hg_stab, fun s ↦ (hderiv_neg s).trans_lt (neg_neg_of_pos ha_pos)⟩

end DecoupledCascadeMain

end Papers.arxiv_2311_17186.ODE
