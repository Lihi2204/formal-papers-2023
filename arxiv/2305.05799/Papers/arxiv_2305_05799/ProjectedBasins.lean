module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Flynn, Vassilios A. Tsachouridis,
   Andreas Amann, "Seeing double with a multifunctional reservoir computer", arXiv:2305.05799,
   https://arxiv.org/abs/2305.05799. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05799.RidgeAndRC
public import Papers.arxiv_2305_05799.SeeingDouble

import PaperLib.Analysis.ODE.PeriodicPoincare
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Topology.MetricSpace.Contracting
import Papers.arxiv_2305_05799.FloquetAndSymmetry
import Papers.arxiv_2305_05799.OrbitGeometry
import Papers.arxiv_2305_05799.Witnesses

/-!
# Projected Basins of Attraction in $\mathbb{P}$ and Appendix B Counterexamples

This module formalizes Section IV.D and the basin-symmetry analysis of
Appendix B (lines 942–949), together with genuine-carrier counterexamples
documenting the compiled source discrepancies in Appendices A–B and the spectral-radius vs.
operator-norm contraction distinction of Flynn, Tsachouridis, and Amann,
*Seeing double with a multifunctional reservoir computer* (`arXiv:2305.05799`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Reservoir Point Representations and Projected Basins**:
   * `pointRepresentation`: driving the open-loop RC Eq. (1) with a constant point
     $\boldsymbol{p} \in \mathbb{R}^D$ up to $t = t_{\mathrm{listen}}$ to obtain
     $\boldsymbol{r}_D = \boldsymbol{r}(t_{\mathrm{listen}}) \in \mathbb{R}^N$, with asymptotic
     convergence to a unique equilibrium $\boldsymbol{r}_* \in (-1, 1)^N$ as
     $t_{\mathrm{listen}} \to \infty$ when $\gamma > 0$ and $\|\mathbf{M}\|_{\mathrm{op},2} < 1$
     (`existsUnique_equilibrium_pointRepresentation`) or symmetric `M.realSpectralRadius < 1`
     (`existsUnique_equilibrium_pointRepresentation_of_isSymm_spectralRadius_lt_one`).
   * `projectedBasinOfAttraction`: preimage of the closed-loop basin of attraction in $\mathbb{S}$
     under `pointRepresentation`, including the origin stationary-point exception (`(0, 0)` stays
     at the origin and lies outside the projected basin of every closed set not containing `0`)
     and disjointness of projected basins for disjoint compact/closed attractors.
2. **Symmetry of Projected Basins (Appendix B, lines 944–948)**:
   * When `readoutSquare Wout = 0`, `pointRepresentation` is odd (`pointRepresentation_neg`), so
     initializing at $-\boldsymbol{p}$ approaches the mirror attractor $-S$
     (`projectedBasinOfAttraction_neg_image_of_readoutSquare_eq_zero`), and approaches the *same*
     attractor $S$ whenever $-S = S$
     (`projectedBasinOfAttraction_neg_eq_self_of_readoutSquare_eq_zero`).
3. **Genuine-Carrier Counterexamples for Appendix A–B Discrepancies & Spectral Radius `< 1`**:
   * `counterexample_eq_rpmCA_input_everywhere`,
     `counterexample_eq_rpmCA_openLoop_and_periodic`, and
     `exists_openLoop_counterexample_eq_rpmCA`: equal-time negation fails for Eq. (15)
     driving inputs and open-loop responses (Eq. (B3) holds after a half-period shift
     $t \mapsto t + \pi$, as proved in `FloquetAndSymmetry.lean`).
   * `counterexample_eq_W1W2pmxcen_pointwise_deduction`: pointwise readout equality along
     trajectories under the standing sparse single-nonzero-per-row $\mathbf{W}_{\mathrm{in}}$
     design (Appendix A) admits readout pairs violating Eq. (B9), whereas
     the ridge regression solution Eq. (14) (`rcRidgeSolution`, $\beta > 0$) enforces both parity
     laws unconditionally on the same trajectories.
   * `counterexample_spectralRadius_lt_one_nonunique_equilibrium` and
     `counterexample_spectralRadius_lt_one_periodic_openLoop`: for non-normal `M`, spectral radius
     `M.realSpectralRadius < 1` (even `0`) does not guarantee unique open-loop equilibria or
     periodic anti-synchronization.

## Source correspondence (`MAIN_rev2_2.tex`)

* Sec. IV.D (lines 534–559):
  `pointRepresentation`, `existsUnique_equilibrium_pointRepresentation`,
  `opNorm_toEuclideanCLM_eq_realSpectralRadius_of_isSymm`,
  `existsUnique_equilibrium_pointRepresentation_of_isSymm_spectralRadius_lt_one`,
  `projectedBasinOfAttraction`, `zero_notMem_projectedBasinOfAttraction_of_isClosed`.
* Appendix B (lines 942–949):
  `projectedBasinOfAttraction_neg_image_of_readoutSquare_eq_zero`,
  `projectedBasinOfAttraction_neg_eq_self_of_readoutSquare_eq_zero`.
* Appendix A (line 924, Erdős–Rényi degree discrepancy counterexample):
  `counterexample_appA_erdosRenyi_degree`.
* Appendix B.1 Eq. (B3) (lines 970–979) & Appendix B.3 Eq. (B9) (lines 1030–1060):
  `periodic_openLoop_neg_shift_eq_of_isSymm_spectralRadius_lt_one`,
  `counterexample_eq_rpmCA_input_everywhere`, `counterexample_eq_rpmCA_openLoop_and_periodic`,
  `exists_openLoop_counterexample_eq_rpmCA`, `counterexample_eq_W1W2pmxcen_pointwise_deduction`,
  `counterexample_spectralRadius_lt_one_nonunique_equilibrium`,
  `counterexample_spectralRadius_lt_one_periodic_openLoop`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for the Appendix A–B and contraction formalization notes
verified by the compiling counterexamples in Sections 3–5 below and repaired in `OrbitGeometry.lean`
and `FloquetAndSymmetry.lean`.
-/

public section

namespace Papers.arxiv_2305_05799

open Filter Finset Function Set Topology
open scoped Matrix NNReal RealInnerProductSpace

/-! ### 1. Open-Loop Point Representations and Projected Basins in $\mathbb{P}$ -/

section ProjectedBasins

/-- Reservoir representation $\boldsymbol{r}_D = \boldsymbol{r}(t_{\mathrm{listen}}) \in
\mathbb{R}^N$ of a point $\boldsymbol{p} \in \mathbb{R}^D$, obtained by driving the open-loop
reservoir computer from $\boldsymbol{r}(0) = \boldsymbol{0}$ with constant input
$\boldsymbol{u}(t) \equiv \boldsymbol{p}$ up to $t = t_{\mathrm{listen}}$. -/
noncomputable def pointRepresentation {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) (tListen : ℝ) (p : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin N) :=
  openLoopTrajectory γ σ M Win (fun _ ↦ p) tListen

/-- Definitional equality for `pointRepresentation`. -/
lemma pointRepresentation_def {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) (tListen : ℝ) (p : EuclideanSpace ℝ (Fin D)) :
    pointRepresentation γ σ M Win tListen p =
      openLoopTrajectory γ σ M Win (fun _ ↦ p) tListen := by rfl

/-- At $t_{\mathrm{listen}} = 0$, `pointRepresentation` equals the initial state `0`. -/
@[simp] theorem pointRepresentation_zero_time {N D : ℕ} (γ σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    (p : EuclideanSpace ℝ (Fin D)) :
    pointRepresentation γ σ M Win 0 p = 0 := by
  simp [pointRepresentation]

/-- Driving the open-loop reservoir computer with the origin $\boldsymbol{0} \in \mathbb{R}^D$
leaves the reservoir state at $\boldsymbol{0} \in \mathbb{R}^N$ for all
$t_{\mathrm{listen}} \in \mathbb{R}$. -/
@[simp] theorem pointRepresentation_zero {N D : ℕ} (γ σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ) (tListen : ℝ) :
    pointRepresentation γ σ M Win tListen 0 = 0 := by
  simp [pointRepresentation]

/-- Odd symmetry of `pointRepresentation`: driving the open-loop reservoir computer with
$-\boldsymbol{p}$ negates the reservoir representation $\boldsymbol{r}_D$ for every
$t_{\mathrm{listen}} \in \mathbb{R}$. -/
@[simp] theorem pointRepresentation_neg {N D : ℕ} (γ σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    (tListen : ℝ) (p : EuclideanSpace ℝ (Fin D)) :
    pointRepresentation γ σ M Win tListen (-p) =
      -pointRepresentation γ σ M Win tListen p := by
  have hneg : (fun _ : ℝ ↦ -p) = -(fun _ : ℝ ↦ p) := rfl
  rw [pointRepresentation_def, pointRepresentation_def, hneg]
  exact openLoopTrajectory_neg γ σ M Win continuous_const tListen

/-- For $\gamma > 0$ and $t_{\mathrm{listen}} \ge 0$, `pointRepresentation` lies strictly inside
the open unit cube $(-1, 1)^N$. -/
theorem pointRepresentation_mem_openUnitCube {N D : ℕ} {γ : ℝ} (hγ : 0 < γ) (σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    {tListen : ℝ} (ht : 0 ≤ tListen) (p : EuclideanSpace ℝ (Fin D)) :
    pointRepresentation γ σ M Win tListen p ∈ openUnitCube N :=
  openLoopTrajectory_mem_openUnitCube hγ σ M Win continuous_const ht

/-- For $\gamma > 0$ and $t_{\mathrm{listen}} \ge 0$, `pointRepresentation` belongs to
`unitCube N`. -/
theorem pointRepresentation_mem_unitCube {N D : ℕ} {γ : ℝ} (hγ : 0 < γ) (σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    {tListen : ℝ} (ht : 0 ≤ tListen) (p : EuclideanSpace ℝ (Fin D)) :
    pointRepresentation γ σ M Win tListen p ∈ unitCube N :=
  openLoopTrajectory_mem_unitCube hγ σ M Win continuous_const ht

private lemma abs_tanh_sub_tanh_le_pb (a b : ℝ) : |Real.tanh a - Real.tanh b| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm a b, abs_sub_comm (Real.tanh a)]; exact this b a (le_of_not_ge hab)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.tanh (fun z ↦ 1 / Real.cosh z ^ 2) hlt
      (fun z _ ↦ Real.continuous_tanh.continuousWithinAt) (fun z _ ↦ Real.hasDerivAt_tanh z)
    have hle : |1 / Real.cosh c ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), one_div, inv_le_one₀ (by positivity)]
      exact one_le_pow₀ (Real.one_le_cosh c)
    have hs : Real.tanh b - Real.tanh a = (1 / Real.cosh c ^ 2) * (b - a) := by
      rw [hc, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    rw [abs_sub_comm a b, abs_sub_comm (Real.tanh a), hs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hle

/-- In the contraction regime $\gamma > 0$, $\|\mathbf{M}\|_{\mathrm{op},2} < 1$, for every point
$\boldsymbol{p} \in \mathbb{R}^D$ there exists a unique open-loop equilibrium
$\boldsymbol{r}_* \in (-1, 1)^N$, and `pointRepresentation γ σ M Win tListen p` converges to
$\boldsymbol{r}_*$ as $t_{\mathrm{listen}} \to \infty$. -/
theorem existsUnique_equilibrium_pointRepresentation {N D : ℕ} {γ : ℝ} (hγ : 0 < γ) (σ : ℝ)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ < 1)
    (Win : Matrix (Fin N) (Fin D) ℝ) (p : EuclideanSpace ℝ (Fin D)) :
    ∃! rStar : EuclideanSpace ℝ (Fin N),
      openLoopField γ σ M Win (fun _ ↦ p) 0 rStar = 0 ∧
      rStar ∈ openUnitCube N ∧
      Tendsto (fun tListen : ℝ ↦ pointRepresentation γ σ M Win tListen p) atTop (𝓝 rStar) := by
  let K : ℝ≥0 := ⟨‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖, norm_nonneg _⟩
  let G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun r ↦
    (EuclideanSpace.equiv (Fin N) ℝ).symm fun i ↦
      Real.tanh ((M.toEuclideanLin r) i + σ * (Win.toEuclideanLin p) i)
  have hG_lip : LipschitzWith K G := by
    refine LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖G r₁ - G r₂‖ ^ 2 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M (r₁ - r₂)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      have hsub : (G r₁ - G r₂) i =
          Real.tanh ((M.toEuclideanLin r₁) i + σ * (Win.toEuclideanLin p) i) -
            Real.tanh ((M.toEuclideanLin r₂) i + σ * (Win.toEuclideanLin p) i) := rfl
      have harg : ((M.toEuclideanLin r₁) i + σ * (Win.toEuclideanLin p) i) -
          ((M.toEuclideanLin r₂) i + σ * (Win.toEuclideanLin p) i) =
          (Matrix.toEuclideanCLM (𝕜 := ℝ) M (r₁ - r₂)) i := by
        simp [Matrix.toEuclideanCLM_apply, map_sub]
      have hle := (abs_tanh_sub_tanh_le_pb _ _).trans_eq (by rw [harg])
      rw [hsub, ← sq_abs, ← sq_abs ((Matrix.toEuclideanCLM (𝕜 := ℝ) M (r₁ - r₂)) i)]
      exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm (r₁ - r₂))
  have hcontr : ContractingWith K G := ⟨hM, hG_lip⟩
  let rStar := ContractingWith.fixedPoint G hcontr
  have hfix : G rStar = rStar := ContractingWith.fixedPoint_isFixedPt hcontr
  have hfield0 : openLoopField γ σ M Win (fun _ ↦ p) 0 rStar = 0 := by
    ext i
    rw [openLoopField_apply, PiLp.zero_apply]
    have hi : G rStar i = rStar i := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v i) hfix
    change γ * (-rStar i + G rStar i) = 0
    rw [hi]; ring
  have hcube : rStar ∈ openUnitCube N := mem_openUnitCube.mpr fun i ↦ by
    have hi : rStar i = Real.tanh ((M.toEuclideanLin rStar) i + σ * (Win.toEuclideanLin p) i) :=
      (congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v i) hfix).symm
    rw [hi]
    exact abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
  have hconst_deriv : ∀ t : ℝ,
      HasDerivAt (fun _ : ℝ ↦ rStar) (openLoopField γ σ M Win (fun _ ↦ p) t rStar) t := fun t ↦ by
    have h0t : openLoopField γ σ M Win (fun _ ↦ p) t rStar = 0 := by
      rw [openLoopField_def] at hfield0 ⊢; exact hfield0
    rw [h0t]
    exact hasDerivAt_const t rStar
  have htend : Tendsto (fun tListen : ℝ ↦ pointRepresentation γ σ M Win tListen p)
      atTop (𝓝 rStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_norm_sub_zero_of_hasDerivAt_openLoopField hγ σ hM Win (fun _ ↦ p)
      (hasDerivAt_openLoopTrajectory γ σ M Win continuous_const) hconst_deriv
  refine ⟨rStar, ⟨hfield0, hcube, htend⟩, fun y hy ↦ ?_⟩
  have hy_fix : IsFixedPt G y := by
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v i) hy.1
    simp only [openLoopField_apply, PiLp.zero_apply] at hi
    have hsum : -y i + G y i = 0 := (mul_eq_zero.mp hi).resolve_left hγ.ne'
    linarith
  exact (hcontr.eq_or_edist_eq_top_of_fixedPoints hy_fix hfix).resolve_right (edist_ne_top y rStar)

section SymmOpNorm

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_map_ofReal_eq {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    ‖(M.map Complex.ofRealHom : Matrix (Fin N) (Fin N) ℂ)‖ = ‖M‖ := by
  let MC : Matrix (Fin N) (Fin N) ℂ := M.map Complex.ofRealHom
  rw [Matrix.cstar_norm_def MC, Matrix.cstar_norm_def M]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
    let x : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun i ↦ (z i).re
    let y : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun i ↦ (z i).im
    have hmulVec : ∀ i : Fin N, (MC *ᵥ z) i =
        Complex.ofReal ((M *ᵥ x) i) + Complex.I * Complex.ofReal ((M *ᵥ y) i) := fun i ↦ by
      simp only [MC, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe,
        Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, x, y]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (M i j : ℂ) * z.ofLp j =
        (M i j : ℂ) * ((z j).re : ℂ) + Complex.I * ((M i j : ℂ) * ((z j).im : ℂ))
      have hzj : z.ofLp j = ((z j).re : ℂ) + ((z j).im : ℂ) * Complex.I :=
        (Complex.re_add_im (z j)).symm
      nth_rw 1 [hzj]
      ring
    have hz_sq : ‖x‖ ^ 2 + ‖y‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hre : ‖x i‖ ^ 2 = (z i).re ^ 2 := by simp [x, Real.norm_eq_abs, sq_abs]
      have him : ‖y i‖ ^ 2 = (z i).im ^ 2 := by simp [y, Real.norm_eq_abs, sq_abs]
      have hzi : ‖z i‖ ^ 2 = (z i).re ^ 2 + (z i).im ^ 2 := by
        simpa [Complex.normSq_apply, ← sq] using Complex.sq_norm (z i)
      linarith
    have hnorm_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) MC z‖ ^ 2 ≤
        (‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖z‖) ^ 2 := by
      have hLHS : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) MC z‖ ^ 2 =
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M x‖ ^ 2 +
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hMCi : (Matrix.toEuclideanCLM (𝕜 := ℂ) MC z) i =
            Complex.ofReal ((M *ᵥ x) i) + Complex.I * Complex.ofReal ((M *ᵥ y) i) := by
          simpa [Matrix.toEuclideanCLM_apply] using hmulVec i
        have hsqC : ‖Complex.ofReal ((M *ᵥ x) i) +
            Complex.I * Complex.ofReal ((M *ᵥ y) i)‖ ^ 2 =
            (M *ᵥ x) i ^ 2 + (M *ᵥ y) i ^ 2 := by
          rw [Complex.sq_norm]
          simp [Complex.normSq_apply, ← sq]
        rw [hMCi, hsqC]
        simp [Matrix.toEuclideanCLM_apply, Real.norm_eq_abs, sq_abs]
      have hx_le : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M x‖ ≤
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖x‖ :=
        (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm x
      have hy_le : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M y‖ ≤
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖y‖ :=
        (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm y
      have hx_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M x‖ ^ 2 ≤
          (‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hx_le 2
      have hy_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M y‖ ^ 2 ≤
          (‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hy_le 2
      rw [hLHS]
      calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M x‖ ^ 2 +
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M y‖ ^ 2
          ≤ (‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖x‖) ^ 2 +
            (‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖y‖) ^ 2 := add_le_add hx_sq hy_sq
        _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by ring
        _ = (‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖z‖) ^ 2 := by rw [hz_sq]; ring
    exact le_of_sq_le_sq hnorm_sq (by positivity)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    let z : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 fun i ↦ Complex.ofReal (x i)
    have hz_norm : ‖z‖ = ‖x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [z, Complex.norm_real, Real.norm_eq_abs]
    have hMC_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) MC z‖ =
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmul : (MC *ᵥ z) i = Complex.ofReal ((M *ᵥ x) i) := by
        simp [MC, Matrix.mulVec, dotProduct, z]
      change ‖(MC *ᵥ z) i‖ ^ 2 = ‖(M *ᵥ x) i‖ ^ 2
      rw [hmul, Complex.norm_real]
    rw [← hMC_norm, ← hz_norm]
    exact (Matrix.toEuclideanCLM (𝕜 := ℂ) MC).le_opNorm z

/-- For a real symmetric matrix $\mathbf{M}^\top = \mathbf{M}$, its Euclidean operator norm
equals its real spectral radius $\rho(\mathbf{M})$. -/
theorem opNorm_toEuclideanCLM_eq_realSpectralRadius_of_isSymm {N : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.IsSymm) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ = M.realSpectralRadius := by
  let MC : Matrix (Fin N) (Fin N) ℂ := M.map Complex.ofRealHom
  have hMC_sa : IsSelfAdjoint MC := by
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]
    ext i j
    simp [MC, hM.apply i j]
  have hspec := hMC_sa.toReal_spectralRadius_complex_eq_norm
  rw [← Matrix.realSpectralRadius_def M, l2_opNorm_map_ofReal_eq M,
    ← Matrix.l2_opNorm_toEuclideanCLM M] at hspec
  exact hspec.symm

end SymmOpNorm

/-- Under the symmetry condition $\mathbf{M}^\top = \mathbf{M}$, $\gamma > 0$, and spectral
radius $\rho(\mathbf{M}) < 1$, for every point $\boldsymbol{p} \in \mathbb{R}^D$ there exists a
unique open-loop equilibrium $\boldsymbol{r}_* \in (-1, 1)^N$ to which
`pointRepresentation γ σ M Win tListen p` converges as $t_{\mathrm{listen}} \to \infty$. -/
theorem existsUnique_equilibrium_pointRepresentation_of_isSymm_spectralRadius_lt_one
    {N D : ℕ} {γ : ℝ} (hγ : 0 < γ) (σ : ℝ) {M : Matrix (Fin N) (Fin N) ℝ}
    (hSymm : M.IsSymm) (hρ : M.realSpectralRadius < 1)
    (Win : Matrix (Fin N) (Fin D) ℝ) (p : EuclideanSpace ℝ (Fin D)) :
    ∃! rStar : EuclideanSpace ℝ (Fin N),
      openLoopField γ σ M Win (fun _ ↦ p) 0 rStar = 0 ∧
      rStar ∈ openUnitCube N ∧
      Tendsto (fun tListen : ℝ ↦ pointRepresentation γ σ M Win tListen p) atTop (𝓝 rStar) :=
  existsUnique_equilibrium_pointRepresentation hγ σ
    ((opNorm_toEuclideanCLM_eq_realSpectralRadius_of_isSymm hSymm).trans_lt hρ) Win p

/-- Under the symmetry condition $\mathbf{M}^\top = \mathbf{M}$, $\gamma > 0$, and spectral
radius $\rho(\mathbf{M}) < 1$, any $T$-periodic steady-state open-loop responses driven by
$c$-shifted negated inputs satisfy $\boldsymbol{r}^-(t + c) = -\boldsymbol{r}^+(t)$. -/
theorem periodic_openLoop_neg_shift_eq_of_isSymm_spectralRadius_lt_one {N D : ℕ} {γ : ℝ}
    (hγ : 0 < γ) (σ : ℝ) {M : Matrix (Fin N) (Fin N) ℝ}
    (hSymm : M.IsSymm) (hρ : M.realSpectralRadius < 1)
    (Win : Matrix (Fin N) (Fin D) ℝ) {u_pos u_neg : ℝ → EuclideanSpace ℝ (Fin D)}
    (c : ℝ) (hu_shift : ∀ t : ℝ, u_neg (t + c) = -u_pos t) {T : ℝ} (hT : 0 < T)
    {r_pos r_neg : ℝ → EuclideanSpace ℝ (Fin N)}
    (hp_pos : Function.Periodic r_pos T) (hp_neg : Function.Periodic r_neg T)
    (hr_pos : ∀ t : ℝ, HasDerivAt r_pos (openLoopField γ σ M Win u_pos t (r_pos t)) t)
    (hr_neg : ∀ t : ℝ, HasDerivAt r_neg (openLoopField γ σ M Win u_neg t (r_neg t)) t) (t : ℝ) :
    r_neg (t + c) = -r_pos t :=
  periodic_openLoop_neg_shift_eq_of_opNorm_lt_one hγ σ
    ((opNorm_toEuclideanCLM_eq_realSpectralRadius_of_isSymm hSymm).trans_lt hρ) Win c hu_shift hT
    hp_pos hp_neg hr_pos hr_neg t

/-- Projected basin of attraction in $\mathbb{P}$: the set of points
$\boldsymbol{p} \in \mathbb{R}^D$ whose reservoir representation
$\boldsymbol{r}_D = \boldsymbol{r}(t_{\mathrm{listen}})$ belongs to the closed-loop basin of
attraction of $S \subseteq \mathbb{R}^N$. -/
noncomputable def projectedBasinOfAttraction {N D : ℕ} (γ σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) (tListen : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin N))) : Set (EuclideanSpace ℝ (Fin D)) :=
  pointRepresentation γ σ M Win tListen ⁻¹'
    Dynamics.Semigroup.basinOfAttraction (fun t r ↦ closedLoopFlow γ σ M Win Wout t r) S

/-- Definitional equality for `projectedBasinOfAttraction`. -/
lemma projectedBasinOfAttraction_def {N D : ℕ} (γ σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) (tListen : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin N))) :
    projectedBasinOfAttraction γ σ M Win Wout tListen S =
      pointRepresentation γ σ M Win tListen ⁻¹'
        Dynamics.Semigroup.basinOfAttraction (fun t r ↦ closedLoopFlow γ σ M Win Wout t r) S := by
  rfl

/-- Membership characterization for `projectedBasinOfAttraction`. -/
@[simp] theorem mem_projectedBasinOfAttraction {N D : ℕ} (γ σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) (tListen : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin N))) (p : EuclideanSpace ℝ (Fin D)) :
    p ∈ projectedBasinOfAttraction γ σ M Win Wout tListen S ↔
      pointRepresentation γ σ M Win tListen p ∈
        Dynamics.Semigroup.basinOfAttraction (fun t r ↦ closedLoopFlow γ σ M Win Wout t r) S := by
  rfl

/-- Driving the open-loop reservoir computer with $\boldsymbol{0} \in \mathbb{R}^D$ and initializing
the closed-loop flow at $\boldsymbol{r}_D(\boldsymbol{0})$ keeps the state at the origin for all
$t \in \mathbb{R}$. -/
theorem closedLoopFlow_pointRepresentation_zero {N D : ℕ} (γ σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) (tListen t : ℝ) :
    closedLoopFlow γ σ M Win Wout t (pointRepresentation γ σ M Win tListen 0) = 0 := by
  rw [pointRepresentation_zero]
  exact isStationaryPt_closedLoopFlow_zero γ σ M Win Wout t

/-- Driving the open-loop reservoir computer with $\boldsymbol{0} \in \mathbb{R}^D$ yields zero
closed-loop output in $\mathbb{P}$ for all $t \ge 0$. -/
theorem closedLoopPrediction_pointRepresentation_zero {N D : ℕ} (γ σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) (tListen : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    closedLoopPrediction γ σ M Win Wout (pointRepresentation γ σ M Win tListen 0) t = 0 := by
  rw [pointRepresentation_zero, closedLoopPrediction_zero_state γ σ M Win Wout ht]

/-- For any closed set $S \subseteq \mathbb{R}^N$ not containing the origin,
$\boldsymbol{0} \in \mathbb{R}^D$ does not belong to
`projectedBasinOfAttraction γ σ M Win Wout tListen S`. -/
theorem zero_notMem_projectedBasinOfAttraction_of_isClosed {N D : ℕ} (γ σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) (tListen : ℝ)
    {S : Set (EuclideanSpace ℝ (Fin N))} (hS : IsClosed S)
    (h0 : (0 : EuclideanSpace ℝ (Fin N)) ∉ S) :
    (0 : EuclideanSpace ℝ (Fin D)) ∉ projectedBasinOfAttraction γ σ M Win Wout tListen S := by
  rw [mem_projectedBasinOfAttraction, pointRepresentation_zero,
    Dynamics.Semigroup.mem_basinOfAttraction_iff]
  intro htend
  have hconst : (fun t : ℝ ↦ Metric.infEDist (closedLoopFlow γ σ M Win Wout t 0) S) =
      fun _ : ℝ ↦ Metric.infEDist (0 : EuclideanSpace ℝ (Fin N)) S := by
    ext t; rw [isStationaryPt_closedLoopFlow_zero γ σ M Win Wout t]
  rw [hconst] at htend
  have hzero : Metric.infEDist (0 : EuclideanSpace ℝ (Fin N)) S = 0 :=
    tendsto_nhds_unique tendsto_const_nhds htend
  have hmem : (0 : EuclideanSpace ℝ (Fin N)) ∈ closure S :=
    Metric.mem_closure_iff_infEDist_zero.mpr hzero
  rw [hS.closure_eq] at hmem
  exact h0 hmem

/-- Disjoint compact and closed sets in $\mathbb{S}$ have disjoint projected basins of attraction
in $\mathbb{P}$. -/
theorem disjoint_projectedBasinOfAttraction_of_isCompact_isClosed {N D : ℕ} (γ σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) (tListen : ℝ)
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin N))} (h₁ : IsCompact S₁) (h₂ : IsClosed S₂)
    (hd : Disjoint S₁ S₂) :
    Disjoint (projectedBasinOfAttraction γ σ M Win Wout tListen S₁)
      (projectedBasinOfAttraction γ σ M Win Wout tListen S₂) :=
  (disjoint_basinOfAttraction_of_isCompact_isClosed
    (closedLoopFlow γ σ M Win Wout) h₁ h₂ hd).preimage _

/-! ### 2. Mirror and Self-Symmetric Projected Basins -/

/-- When `readoutSquare Wout = 0`, the projected basin of the mirror set $-S$ equals the negated
projected basin of $S$. -/
theorem projectedBasinOfAttraction_neg_image_of_readoutSquare_eq_zero {N D : ℕ} (γ σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    {Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ} (h2 : readoutSquare Wout = 0)
    (tListen : ℝ) (S : Set (EuclideanSpace ℝ (Fin N))) :
    projectedBasinOfAttraction γ σ M Win Wout tListen (Neg.neg '' S) =
      Neg.neg '' projectedBasinOfAttraction γ σ M Win Wout tListen S := by
  ext p
  simp only [mem_projectedBasinOfAttraction,
    basinOfAttraction_neg_image_closedLoopFlow γ σ M Win h2, Set.mem_image]
  constructor
  · rintro ⟨r, hr, hrp⟩
    refine ⟨-p, ?_, neg_neg p⟩
    rw [pointRepresentation_neg, ← hrp, neg_neg]
    exact hr
  · rintro ⟨q, hq, rfl⟩
    exact ⟨pointRepresentation γ σ M Win tListen q, hq,
      (pointRepresentation_neg γ σ M Win tListen q).symm⟩

/-- Pointwise mirror-basin equivalence when `readoutSquare Wout = 0`. -/
theorem neg_mem_projectedBasinOfAttraction_neg_image_iff {N D : ℕ} (γ σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    {Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ} (h2 : readoutSquare Wout = 0)
    (tListen : ℝ) (S : Set (EuclideanSpace ℝ (Fin N))) (p : EuclideanSpace ℝ (Fin D)) :
    -p ∈ projectedBasinOfAttraction γ σ M Win Wout tListen (Neg.neg '' S) ↔
      p ∈ projectedBasinOfAttraction γ σ M Win Wout tListen S := by
  rw [projectedBasinOfAttraction_neg_image_of_readoutSquare_eq_zero γ σ M Win h2]
  exact ⟨fun ⟨q, hq, hqp⟩ ↦ by rwa [← neg_inj.mp hqp], fun hp ↦ ⟨p, hp, rfl⟩⟩

/-- When `readoutSquare Wout = 0` and $S$ is centrally symmetric (`Neg.neg '' S = S`), the
projected basin of $S$ is centrally symmetric. -/
theorem projectedBasinOfAttraction_neg_eq_self_of_readoutSquare_eq_zero {N D : ℕ} (γ σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    {Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ} (h2 : readoutSquare Wout = 0)
    (tListen : ℝ) {S : Set (EuclideanSpace ℝ (Fin N))} (hS : Neg.neg '' S = S) :
    Neg.neg '' projectedBasinOfAttraction γ σ M Win Wout tListen S =
      projectedBasinOfAttraction γ σ M Win Wout tListen S := by
  rw [← projectedBasinOfAttraction_neg_image_of_readoutSquare_eq_zero γ σ M Win h2, hS]

/-- Pointwise inversion symmetry `-p ∈ B_P(S) ↔ p ∈ B_P(S)` when `readoutSquare Wout = 0` and
`Neg.neg '' S = S`. -/
theorem neg_mem_projectedBasinOfAttraction_iff_of_readoutSquare_eq_zero {N D : ℕ} (γ σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    {Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ} (h2 : readoutSquare Wout = 0)
    (tListen : ℝ) {S : Set (EuclideanSpace ℝ (Fin N))} (hS : Neg.neg '' S = S)
    (p : EuclideanSpace ℝ (Fin D)) :
    -p ∈ projectedBasinOfAttraction γ σ M Win Wout tListen S ↔
      p ∈ projectedBasinOfAttraction γ σ M Win Wout tListen S := by
  simpa only [hS] using
    neg_mem_projectedBasinOfAttraction_neg_image_iff γ σ M Win h2 tListen S p

end ProjectedBasins

/-! ### 3. Genuine-Carrier Counterexamples for Appendix B Source Discrepancies -/

section AppendixBCounterexamples

/-- For every horizontal center $x_{\mathrm{cen}} \in \mathbb{R}$ and every time $t \in \mathbb{R}$,
the same-direction shifted driving input `seeingDoubleInputA (-xcen) t` (equivalently
`seeingDoubleInputBSameDir xcen t`) never equals `-seeingDoubleInputA xcen t`, whereas the
half-period shifted identity `seeingDoubleInputA (-xcen) (t + π) = -seeingDoubleInputA xcen t` holds
everywhere. -/
theorem counterexample_eq_rpmCA_input_everywhere (xcen t : ℝ) :
    seeingDoubleInputA (-xcen) t ≠ -seeingDoubleInputA xcen t ∧
    seeingDoubleInputBSameDir xcen t ≠ -seeingDoubleInputA xcen t ∧
    seeingDoubleInputA (-xcen) (t + Real.pi) = -seeingDoubleInputA xcen t := by
  have hneq : seeingDoubleInputA (-xcen) t ≠ -seeingDoubleInputA xcen t := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp only [seeingDoubleInputA_zero, seeingDoubleInputA_one, PiLp.neg_apply] at h0 h1
    have hc : Real.cos t = 0 := by linarith
    have hs : Real.sin t = 0 := by linarith
    have hsq := Real.cos_sq_add_sin_sq t
    rw [hc, hs] at hsq
    norm_num at hsq
  refine ⟨hneq, ?_, ?_⟩
  · rw [seeingDoubleInputBSameDir_def, ← seeingDoubleInputA_def]
    exact hneq
  · ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]; ring

/-- On $N = 2, D = 2$ with $\gamma = \mathrm{rcDecayRate} = 5$, $\sigma = 1/5$,
$\mathbf{M} = \frac{1}{2}\mathbf{I}_2$, and single-nonzero-per-row input matrix
$\mathbf{W}_{\mathrm{in}} = \frac{1}{2}\mathbf{I}_2$ with entries strictly in $(-1, 1)$, for every
$x_{\mathrm{cen}} \in \mathbb{R}$, no pair of global solutions $\boldsymbol{r}^+, \boldsymbol{r}^-$
of the open-loop reservoir ODEs driven by `seeingDoubleInputA` at $\pm x_{\mathrm{cen}}$ can satisfy
equal-time negation $\boldsymbol{r}^-(t) = -\boldsymbol{r}^+(t)$ for all $t \in \mathbb{R}$. -/
theorem counterexample_eq_rpmCA_openLoop_and_periodic (xcen : ℝ)
    {r_pos r_neg : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hr_pos : ∀ t : ℝ, HasDerivAt r_pos
      (openLoopField rcDecayRate (1 / 5) ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1)
        (seeingDoubleInputA xcen) t (r_pos t)) t)
    (hr_neg : ∀ t : ℝ, HasDerivAt r_neg
      (openLoopField rcDecayRate (1 / 5) ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1)
        (seeingDoubleInputA (-xcen)) t (r_neg t)) t) :
    (∀ i : Fin 2, ∃! j : Fin 2,
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j ≠ 0 ∧
      |((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j| < 1) ∧
    ¬ ∀ t : ℝ, r_neg t = -r_pos t := by
  refine ⟨fun i ↦ ⟨i, ?_, fun j hj ↦ ?_⟩, ?_⟩
  · fin_cases i <;> simp <;> norm_num
  · fin_cases i <;> fin_cases j <;> simp at hj ⊢
  · intro hall
    have hfun : (fun t : ℝ ↦ r_neg t 0) = fun t : ℝ ↦ -(r_pos t 0) := by
      ext t; simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hall t)
    have hd_pos := (EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 (hr_pos 0)
    have hd_neg := (EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 (hr_neg 0)
    simp only [EuclideanSpace.coe_proj, Function.comp_def] at hd_pos hd_neg
    rw [hfun] at hd_neg
    have hd_neg' := hd_pos.neg
    have heq := hd_neg.unique hd_neg'
    have hx0 : r_neg 0 0 = -(r_pos 0 0) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hall 0)
    simp only [openLoopField_apply, rcDecayRate_def, Matrix.toLpLin_apply, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, seeingDoubleInputA_zero, Real.cos_zero,
      hx0] at heq
    have htanh : Real.tanh (1 / 2 * -(r_pos 0 0) + 1 / 5 * (1 / 2 * (5 * 1 + -xcen))) =
        -Real.tanh (1 / 2 * r_pos 0 0 + 1 / 5 * (1 / 2 * (5 * 1 + xcen))) := by linarith
    rw [← Real.tanh_neg] at htanh
    have hinj := Real.tanh_injective htanh
    linarith

/-- Non-vacuity existence theorem for `counterexample_eq_rpmCA_openLoop_and_periodic`: for every
$x_{\mathrm{cen}} \in \mathbb{R}$, the global open-loop trajectories driven by
`seeingDoubleInputA (±xcen)` satisfy both ODE derivative hypotheses and fail equal-time negation. -/
theorem exists_openLoop_counterexample_eq_rpmCA (xcen : ℝ) :
    ∃ r_pos r_neg : ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ t : ℝ, HasDerivAt r_pos
        (openLoopField rcDecayRate (1 / 5) ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1)
          (seeingDoubleInputA xcen) t (r_pos t)) t) ∧
      (∀ t : ℝ, HasDerivAt r_neg
        (openLoopField rcDecayRate (1 / 5) ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1)
          (seeingDoubleInputA (-xcen)) t (r_neg t)) t) ∧
      ¬ ∀ t : ℝ, r_neg t = -r_pos t := by
  let r_pos : ℝ → EuclideanSpace ℝ (Fin 2) :=
    openLoopTrajectory rcDecayRate (1 / 5) ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1)
      (seeingDoubleInputA xcen)
  let r_neg : ℝ → EuclideanSpace ℝ (Fin 2) :=
    openLoopTrajectory rcDecayRate (1 / 5) ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1)
      (seeingDoubleInputA (-xcen))
  have hr_pos : ∀ t : ℝ, HasDerivAt r_pos
      (openLoopField rcDecayRate (1 / 5) ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1)
        (seeingDoubleInputA xcen) t (r_pos t)) t :=
    hasDerivAt_openLoopTrajectory rcDecayRate (1 / 5) ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1)
      (continuous_seeingDoubleInputA xcen)
  have hr_neg : ∀ t : ℝ, HasDerivAt r_neg
      (openLoopField rcDecayRate (1 / 5) ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1)
        (seeingDoubleInputA (-xcen)) t (r_neg t)) t :=
    hasDerivAt_openLoopTrajectory rcDecayRate (1 / 5) ((1 / 2 : ℝ) • 1) ((1 / 2 : ℝ) • 1)
      (continuous_seeingDoubleInputA (-xcen))
  exact ⟨r_pos, r_neg, hr_pos, hr_neg,
    (counterexample_eq_rpmCA_openLoop_and_periodic xcen hr_pos hr_neg).2⟩

private noncomputable def sparseColWin : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 / 2, 0], ![1 / 2, 0]]

private noncomputable def nullPerturbW : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  blockReadoutMatrix (Matrix.of ![![1, -1], ![0, 0]]) (Matrix.of ![![1, -1], ![0, 0]])

private lemma exists_equal_coord_periodic_openLoop {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu_cont : Continuous u) (hu_per : Function.Periodic u (2 * Real.pi)) :
    ∃ r : ℝ → EuclideanSpace ℝ (Fin 2),
      Function.Periodic r (2 * Real.pi) ∧
      (∀ t : ℝ, r t ∈ openUnitCube 2) ∧
      (∀ t : ℝ, HasDerivAt r (openLoopField rcDecayRate (1 / 5) ((1 / 2 : ℝ) • 1)
        sparseColWin u t (r t)) t) ∧
      (∀ t : ℝ, r t 0 = r t 1) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  have hM_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ = 1 / 2 := opNorm_toEuclideanCLM_half_one
  have hM_lt : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ < 1 := by rw [hM_norm]; norm_num
  let f := openLoopField rcDecayRate (1 / 5) M sparseColWin u
  have hf_per : ∀ t y, f (t + 2 * Real.pi) y = f t y := fun t y ↦ by
    ext i; simp only [f, openLoopField_apply, hu_per t]
  have hf_cont : ContinuousOn (uncurry f) (Set.univ ×ˢ Metric.closedBall 0 2) :=
    (continuous_uncurry_openLoopField rcDecayRate (1 / 5) M sparseColWin hu_cont).continuousOn
  have hf_lip : ∀ t : ℝ, LipschitzOnWith (8 : ℝ≥0) (f t) (Metric.closedBall 0 2) := by
    intro t; refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hlip := lipschitz_openLoopField rcDecayRate (1 / 5) M sparseColWin u t x y
    have hcoeff : |rcDecayRate| * (1 + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖) ≤ 8 := by
      rw [rcDecayRate_def, hM_norm, abs_of_pos (by norm_num : (0 : ℝ) < 5)]; norm_num
    exact hlip.trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))
  have hf_inward :
      ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), ‖x - 0‖ = 2 → ⟪x - 0, f t x⟫ ≤ 0 := by
    intro t x hx
    rw [sub_zero] at hx ⊢
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial, f, openLoopField_apply, rcDecayRate_def]
    have hnorm_sq : x 0 ^ 2 + x 1 ^ 2 = 4 := by
      have h := EuclideanSpace.real_norm_sq_eq x
      rw [Fin.sum_univ_two, hx] at h; linarith
    have ht0 : |Real.tanh ((M.toEuclideanLin x) 0 +
        (1 / 5) * (sparseColWin.toEuclideanLin (u t)) 0)| ≤ 1 :=
      (abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩).le
    have ht1 : |Real.tanh ((M.toEuclideanLin x) 1 +
        (1 / 5) * (sparseColWin.toEuclideanLin (u t)) 1)| ≤ 1 :=
      (abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩).le
    have hsum_sq : (|x 0| + |x 1|) ^ 2 ≤ 8 := by
      have h2 := sq_nonneg (|x 0| - |x 1|)
      nlinarith [sq_abs (x 0), sq_abs (x 1)]
    have hsum_le : |x 0| + |x 1| ≤ 3 := le_of_sq_le_sq (by linarith) (by norm_num)
    have hprod0 : x 0 * Real.tanh ((M.toEuclideanLin x) 0 +
        (1 / 5) * (sparseColWin.toEuclideanLin (u t)) 0) ≤ |x 0| := by
      have hle := le_abs_self (x 0 * Real.tanh ((M.toEuclideanLin x) 0 +
        (1 / 5) * (sparseColWin.toEuclideanLin (u t)) 0))
      rw [abs_mul] at hle
      exact hle.trans (mul_le_of_le_one_right (abs_nonneg _) ht0)
    have hprod1 : x 1 * Real.tanh ((M.toEuclideanLin x) 1 +
        (1 / 5) * (sparseColWin.toEuclideanLin (u t)) 1) ≤ |x 1| := by
      have hle := le_abs_self (x 1 * Real.tanh ((M.toEuclideanLin x) 1 +
        (1 / 5) * (sparseColWin.toEuclideanLin (u t)) 1))
      rw [abs_mul] at hle
      exact hle.trans (mul_le_of_le_one_right (abs_nonneg _) ht1)
    nlinarith
  obtain ⟨r, hr_sol, -⟩ := ODE.exists_isNonautPeriodicODESol_closedBall_of_inner_nonpos
    (by norm_num : (0 : ℝ) < 2) Real.two_pi_pos hf_per hf_cont hf_lip hf_inward
  have hcube : ∀ t : ℝ, r t ∈ openUnitCube 2 := fun t ↦ mem_openUnitCube.mpr fun i ↦ by
    let g : ℝ → ℝ := fun s ↦ r s i
    have hg_cont : Continuous g := (EuclideanSpace.proj i).continuous.comp
      (continuous_iff_continuousAt.mpr fun s ↦ (hr_sol.2 s).continuousAt)
    have hg_per : Function.Periodic g (2 * Real.pi) := fun s ↦ by dsimp [g]; rw [hr_sol.1 s]
    have hg_deriv : ∀ s : ℝ, HasDerivAt g (5 * (-g s +
        Real.tanh ((M.toEuclideanLin (r s)) i +
          (1 / 5) * (sparseColWin.toEuclideanLin (u s)) i))) s := fun s ↦ by
      have hd := (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt s (hr_sol.2 s)
      simpa only [f, openLoopField_apply, rcDecayRate_def, g, EuclideanSpace.coe_proj,
        Function.comp_def] using hd
    have hIcc_ne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty := ⟨0, le_rfl, Real.two_pi_pos.le⟩
    obtain ⟨tMax, -, htMax⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hg_cont.continuousOn
    obtain ⟨tMin, -, htMin⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hg_cont.continuousOn
    have htMax_univ : IsMaxOn g Set.univ tMax := fun s _ ↦ by
      obtain ⟨s', hs', heq⟩ := hg_per.exists_mem_Ico₀ Real.two_pi_pos s
      change g s ≤ g tMax; rw [heq]; exact htMax ⟨hs'.1, hs'.2.le⟩
    have htMin_univ : IsMinOn g Set.univ tMin := fun s _ ↦ by
      obtain ⟨s', hs', heq⟩ := hg_per.exists_mem_Ico₀ Real.two_pi_pos s
      change g tMin ≤ g s; rw [heq]; exact htMin ⟨hs'.1, hs'.2.le⟩
    have hdMax : deriv g tMax = 0 := (htMax_univ.isLocalMax Filter.univ_mem).deriv_eq_zero
    have hdMin : deriv g tMin = 0 := (htMin_univ.isLocalMin Filter.univ_mem).deriv_eq_zero
    rw [(hg_deriv tMax).deriv] at hdMax
    rw [(hg_deriv tMin).deriv] at hdMin
    have hlt := Real.tanh_lt_one ((M.toEuclideanLin (r tMax)) i +
      (1 / 5) * (sparseColWin.toEuclideanLin (u tMax)) i)
    have hgt := Real.neg_one_lt_tanh ((M.toEuclideanLin (r tMin)) i +
      (1 / 5) * (sparseColWin.toEuclideanLin (u tMin)) i)
    have hle_max : g t ≤ g tMax := htMax_univ (Set.mem_univ t)
    have hge_min : g tMin ≤ g t := htMin_univ (Set.mem_univ t)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  let rSwap : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ vec2 (r s 1) (r s 0)
  have hswap_per : Function.Periodic rSwap (2 * Real.pi) := fun s ↦ by
    dsimp [rSwap]; rw [hr_sol.1 s]
  have hswap_deriv : ∀ s : ℝ, HasDerivAt rSwap (f s (rSwap s)) s := fun s ↦ by
    have hd1 := (EuclideanSpace.proj (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt s (hr_sol.2 s)
    have hd0 := (EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt s (hr_sol.2 s)
    refine (hasDerivAt_vec2 hd1 hd0).congr_deriv ?_
    ext i
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl <;>
      simp [f, rSwap, M, sparseColWin, openLoopField_apply, Matrix.toLpLin_apply,
        dotProduct, Fin.sum_univ_two]
  have heq_swap := periodic_eq_of_hasDerivAt_openLoopField_of_opNorm_lt_one rcDecayRate_pos
    (1 / 5) hM_lt sparseColWin u Real.two_pi_pos hr_sol.1 hswap_per hr_sol.2 hswap_deriv
  refine ⟨r, hr_sol.1, hcube, hr_sol.2, fun t ↦ ?_⟩
  simpa [rSwap] using (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (heq_swap t))

/-- On $N = 2, D = 2$ with $\gamma = \mathrm{rcDecayRate} = 5$, $\sigma = 1/5$,
$\mathbf{M} = \frac{1}{2}\mathbf{I}_2$ ($\rho(\mathbf{M}) = 1/2$), and single-nonzero-per-row
input matrix $\mathbf{W}_{\mathrm{in}} = \begin{pmatrix} 1/2 & 0 \\ 1/2 & 0 \end{pmatrix}$ with
entries strictly in $(-1, 1)$, at $x_{\mathrm{cen}} = 3$:
1. Every row of $\mathbf{W}_{\mathrm{in}}$ has a unique nonzero entry, lying strictly in $(-1, 1)$.
2. There exist $2\pi$-periodic steady-state open-loop responses `rA_pos, rB_pos, rA_neg, rB_neg` in
   `openUnitCube 2` satisfying `rA_neg (t + π) = -rA_pos t` and `rB_neg (t + π) = -rB_pos t`.
3. While the ridge readouts `W_pos, W_neg` (`rcRidgeSolution`, $\beta = \mathrm{rcRegParam} > 0$)
   satisfy both parity laws `readoutLinear W_neg = readoutLinear W_pos` and
   `readoutSquare W_neg = -readoutSquare W_pos`, there exists an alternative readout matrix `W_pos'`
   that satisfies the identical $\pi$-shifted trajectory equations
   `psiHat W_pos' (rA_pos t) = -psiHat W_neg (rA_neg (t + π))` and
   `psiHat W_pos' (rB_pos t) = -psiHat W_neg (rB_neg (t + π))` (and the rearranged quadratic-linear
   identity) for all $t \in \mathbb{R}$, yet satisfies
   `readoutLinear W_pos' ≠ readoutLinear W_neg` and
   `readoutSquare W_pos' ≠ -readoutSquare W_neg`. -/
theorem counterexample_eq_W1W2pmxcen_pointwise_deduction :
    let γ : ℝ := rcDecayRate
    let σ : ℝ := 1 / 5
    let M : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let Win : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 0], ![1 / 2, 0]]
    let β : ℝ := rcRegParam
    M.realSpectralRadius = 1 / 2 ∧
    (∀ i : Fin 2, ∃! j : Fin 2, Win i j ≠ 0 ∧ |Win i j| < 1) ∧
    ∃ rA_pos rB_pos rA_neg rB_neg : ℝ → EuclideanSpace ℝ (Fin 2),
      Function.Periodic rA_pos (2 * Real.pi) ∧
      Function.Periodic rB_pos (2 * Real.pi) ∧
      Function.Periodic rA_neg (2 * Real.pi) ∧
      Function.Periodic rB_neg (2 * Real.pi) ∧
      (∀ t : ℝ, rA_pos t ∈ openUnitCube 2) ∧
      (∀ t : ℝ, rB_pos t ∈ openUnitCube 2) ∧
      (∀ t : ℝ, rA_neg t ∈ openUnitCube 2) ∧
      (∀ t : ℝ, rB_neg t ∈ openUnitCube 2) ∧
      (∀ t : ℝ, HasDerivAt rA_pos
        (openLoopField γ σ M Win (seeingDoubleInputA 3) t (rA_pos t)) t) ∧
      (∀ t : ℝ, HasDerivAt rB_pos
        (openLoopField γ σ M Win (seeingDoubleInputB 3) t (rB_pos t)) t) ∧
      (∀ t : ℝ, HasDerivAt rA_neg
        (openLoopField γ σ M Win (seeingDoubleInputA (-3)) t (rA_neg t)) t) ∧
      (∀ t : ℝ, HasDerivAt rB_neg
        (openLoopField γ σ M Win (seeingDoubleInputB (-3)) t (rB_neg t)) t) ∧
      (∀ t : ℝ, rA_neg (t + Real.pi) = -rA_pos t) ∧
      (∀ t : ℝ, rB_neg (t + Real.pi) = -rB_pos t) ∧
      let sample : ∀ {E : Type}, (ℝ → E) → Fin 4 → E :=
        fun f k ↦ f ((k : ℝ) * (Real.pi / 2))
      let W_pos := rcRidgeSolution
        (Fin.append (qFeature ∘ sample rA_pos) (qFeature ∘ sample rB_pos))
        (Fin.append (sample (seeingDoubleInputA 3)) (sample (seeingDoubleInputB 3))) β
      let W_neg := rcRidgeSolution
        (Fin.append (qFeature ∘ sample rA_neg) (qFeature ∘ sample rB_neg))
        (Fin.append (sample (seeingDoubleInputA (-3))) (sample (seeingDoubleInputB (-3)))) β
      readoutLinear W_neg = readoutLinear W_pos ∧
      readoutSquare W_neg = -readoutSquare W_pos ∧
      ∃ W_pos' : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℝ,
        (∀ t : ℝ, psiHat W_pos' (rA_pos t) = -psiHat W_neg (rA_neg (t + Real.pi))) ∧
        (∀ t : ℝ, psiHat W_pos' (rB_pos t) = -psiHat W_neg (rB_neg (t + Real.pi))) ∧
        (∀ t : ℝ, (readoutSquare W_pos' + readoutSquare W_neg).toEuclideanLin (sqVec (rA_neg t)) =
          (readoutLinear W_pos' - readoutLinear W_neg).toEuclideanLin (rA_neg t)) ∧
        readoutLinear W_pos' ≠ readoutLinear W_neg ∧
        readoutSquare W_pos' ≠ -readoutSquare W_neg := by
  dsimp only
  have hM_spec : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).realSpectralRadius = 1 / 2 := by
    rw [realSpectralRadius_smul, realSpectralRadius_one_finTwo, abs_of_pos (by norm_num), mul_one]
  have hM_lt : ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))‖ < 1 := by
    rw [opNorm_toEuclideanCLM_half_one]; norm_num
  have hWin_sparse : ∀ i : Fin 2, ∃! j : Fin 2, sparseColWin i j ≠ 0 ∧ |sparseColWin i j| < 1 := by
    intro i
    refine ⟨0, ?_, fun j hj ↦ ?_⟩
    · fin_cases i <;> simp [sparseColWin] <;> norm_num
    · fin_cases i <;> fin_cases j <;> simp [sparseColWin] at hj ⊢
  obtain ⟨rA_pos, hpA_pos, hcA_pos, hdA_pos, heqA_pos⟩ := exists_equal_coord_periodic_openLoop
    (continuous_seeingDoubleInputA 3) (periodic_seeingDoubleInputA 3)
  obtain ⟨rB_pos, hpB_pos, hcB_pos, hdB_pos, heqB_pos⟩ := exists_equal_coord_periodic_openLoop
    (continuous_seeingDoubleInputB 3) (periodic_seeingDoubleInputB 3)
  obtain ⟨rA_neg, hpA_neg, hcA_neg, hdA_neg, heqA_neg⟩ := exists_equal_coord_periodic_openLoop
    (continuous_seeingDoubleInputA (-3)) (periodic_seeingDoubleInputA (-3))
  obtain ⟨rB_neg, hpB_neg, hcB_neg, hdB_neg, _⟩ := exists_equal_coord_periodic_openLoop
    (continuous_seeingDoubleInputB (-3)) (periodic_seeingDoubleInputB (-3))
  have huA_shift : ∀ t : ℝ, seeingDoubleInputA (-3) (t + Real.pi) = -seeingDoubleInputA 3 t := by
    intro t; ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]; ring
  have huB_shift : ∀ t : ℝ, seeingDoubleInputB (-3) (t + Real.pi) = -seeingDoubleInputB 3 t := by
    intro t; ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]; ring
  have hshiftA : ∀ t : ℝ, rA_neg (t + Real.pi) = -rA_pos t :=
    periodic_openLoop_neg_shift_eq_of_opNorm_lt_one rcDecayRate_pos (1 / 5) hM_lt sparseColWin
      Real.pi huA_shift Real.two_pi_pos hpA_pos hpA_neg hdA_pos hdA_neg
  have hshiftB : ∀ t : ℝ, rB_neg (t + Real.pi) = -rB_pos t :=
    periodic_openLoop_neg_shift_eq_of_opNorm_lt_one rcDecayRate_pos (1 / 5) hM_lt sparseColWin
      Real.pi huB_shift Real.two_pi_pos hpB_pos hpB_neg hdB_pos hdB_neg
  let sample : ∀ {E : Type}, (ℝ → E) → Fin 4 → E :=
    fun f k ↦ f ((k : ℝ) * (Real.pi / 2))
  let W_pos := rcRidgeSolution
    (Fin.append (qFeature ∘ sample rA_pos) (qFeature ∘ sample rB_pos))
    (Fin.append (sample (seeingDoubleInputA 3)) (sample (seeingDoubleInputB 3))) rcRegParam
  let W_neg := rcRidgeSolution
    (Fin.append (qFeature ∘ sample rA_neg) (qFeature ∘ sample rB_neg))
    (Fin.append (sample (seeingDoubleInputA (-3))) (sample (seeingDoubleInputB (-3)))) rcRegParam
  have hlin_eq : readoutLinear W_neg = readoutLinear W_pos := by
    simpa [W_neg, W_pos, sample] using
      readoutLinear_seeingDouble_uniform_sample_eq (m := 2) (by norm_num) 0
        hpA_neg (periodic_seeingDoubleInputA (-3)) hpB_neg (periodic_seeingDoubleInputB (-3))
        hshiftA huA_shift hshiftB huB_shift rcRegParam_pos
  have hsq_eq : readoutSquare W_neg = -readoutSquare W_pos := by
    simpa [W_neg, W_pos, sample] using
      readoutSquare_seeingDouble_uniform_sample_eq (m := 2) (by norm_num) 0
        hpA_neg (periodic_seeingDoubleInputA (-3)) hpB_neg (periodic_seeingDoubleInputB (-3))
        hshiftA huA_shift hshiftB huB_shift rcRegParam_pos
  have hpsi_flip : ∀ r : EuclideanSpace ℝ (Fin 2),
      psiHat W_pos r = -psiHat W_neg (-r) := fun r ↦ by
    ext d
    simp [psiHat_eq_add, hlin_eq, hsq_eq, Matrix.toLpLin_apply, Matrix.mulVec_neg]
    ring
  have hnull : ∀ r : EuclideanSpace ℝ (Fin 2), r 0 = r 1 → psiHat nullPerturbW r = 0 := by
    intro r hr
    rw [psiHat_eq_add]
    ext d
    have hd : d = 0 ∨ d = 1 := by fin_cases d <;> simp
    rcases hd with rfl | rfl <;>
      simp [nullPerturbW, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, sqVec_apply, hr]
  let W_pos' : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℝ := W_pos + nullPerturbW
  have hpsi_add : ∀ r : EuclideanSpace ℝ (Fin 2), r 0 = r 1 →
      psiHat W_pos' r = psiHat W_pos r := fun r hr ↦ by
    have h0 := hnull r hr
    ext d
    simp only [psiHat_def, W_pos', Matrix.toLpLin_apply, Matrix.add_mulVec, Pi.add_apply] at h0 ⊢
    change (W_pos *ᵥ qFeature r) d + (nullPerturbW *ᵥ qFeature r) d = (W_pos *ᵥ qFeature r) d
    have hd0 : (nullPerturbW *ᵥ qFeature r) d = 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v d) h0
    rw [hd0, add_zero]
  dsimp only [W_neg, sample] at hpsi_flip hlin_eq hsq_eq
  refine ⟨hM_spec, hWin_sparse, rA_pos, rB_pos, rA_neg, rB_neg,
    hpA_pos, hpB_pos, hpA_neg, hpB_neg, hcA_pos, hcB_pos, hcA_neg, hcB_neg,
    hdA_pos, hdB_pos, hdA_neg, hdB_neg, hshiftA, hshiftB, hlin_eq, hsq_eq,
    W_pos', fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, ?_, ?_⟩
  · rw [hpsi_add (rA_pos t) (heqA_pos t), hshiftA t, hpsi_flip (rA_pos t)]
  · rw [hpsi_add (rB_pos t) (heqB_pos t), hshiftB t, hpsi_flip (rB_pos t)]
  · rw [hsq_eq, hlin_eq]
    have hlin' : readoutLinear W_pos' - readoutLinear W_pos =
        Matrix.of ![![1, -1], ![0, 0]] := by
      ext d j
      simp [W_pos', nullPerturbW, readoutLinear_apply]
    have hsq' : readoutSquare W_pos' + -readoutSquare W_pos =
        Matrix.of ![![1, -1], ![0, 0]] := by
      ext d j
      simp [W_pos', nullPerturbW, readoutSquare_apply]
    rw [hlin', hsq']
    ext d
    have hr := heqA_neg t
    have hd : d = 0 ∨ d = 1 := by fin_cases d <;> simp
    rcases hd with rfl | rfl <;>
      simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, sqVec_apply, hr]
  · intro heq
    have h00 := congrFun (congrFun (heq.trans hlin_eq) 0) 0
    simp [W_pos', nullPerturbW, readoutLinear_apply] at h00
  · intro heq
    have h00 := congrFun (congrFun heq 0) 0
    have hsq00 := congrFun (congrFun hsq_eq 0) 0
    simp [W_pos', nullPerturbW, readoutSquare_apply] at h00 hsq00
    linarith

end AppendixBCounterexamples

section AppendixANote

/-- Counterexample and repair for Appendix A (`MAIN_rev2_2.tex`, line 924), which states that an
$N \times N$ Erdős–Rényi reservoir matrix with independent entrywise nonzero probability $P$ has
`degree = N / P`. For every $N \ge 1$ and $0 < P < 1$, the expected row/column degree is
$\sum_{j=1}^N P = N \cdot P < N$, whereas $N / P > N$ exceeds the total number of neurons
(at Table II parameters $N = 1000, P = 0.04$, $N \cdot P = 40$ vs. $N / P = 25000$). -/
theorem counterexample_appA_erdosRenyi_degree :
    (∀ (N : ℕ) (P : ℝ), 0 < N → 0 < P → P < 1 →
      (∑ _ : Fin N, P) = (N : ℝ) * P ∧
      0 < (N : ℝ) * P ∧ (N : ℝ) * P < (N : ℝ) ∧
      (N : ℝ) < (N : ℝ) / P ∧ (N : ℝ) / P ≠ (N : ℝ) * P) ∧
    (rcNeurons : ℝ) * rcSparsity = 40 ∧
    (rcNeurons : ℝ) / rcSparsity = 25000 ∧
    (rcNeurons : ℝ) < (rcNeurons : ℝ) / rcSparsity := by
  refine ⟨fun N P hN hP hP1 ↦ ?_, ?_, ?_, ?_⟩
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsum : (∑ _ : Fin N, P) = (N : ℝ) * P := by simp
    have hmul_lt : (N : ℝ) * P < (N : ℝ) := by nlinarith
    have hdiv_gt : (N : ℝ) < (N : ℝ) / P := (lt_div_iff₀ hP).mpr (by nlinarith)
    exact ⟨hsum, mul_pos hNpos hP, hmul_lt, hdiv_gt, ne_of_gt (hmul_lt.trans hdiv_gt)⟩
  · rw [rcNeurons_def, rcSparsity_def]; norm_num
  · rw [rcNeurons_def, rcSparsity_def]; norm_num
  · rw [rcNeurons_def, rcSparsity_def]; norm_num

end AppendixANote

/-! ### 5. Spectral Radius `< 1` Counterexamples for Non-Normal Reservoir Matrices -/

section SpectralRadiusCounterexamples

private noncomputable def nilpotentM : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2, 4], ![-1, -2]]

private lemma nilpotentM_sq : nilpotentM ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nilpotentM, sq, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma nilpotentM_realSpectralRadius : nilpotentM.realSpectralRadius = 0 := by
  have hpow := Matrix.tendsto_linftyOpNorm_pow_one_div_realSpectralRadius nilpotentM
  have hev : (fun k : ℕ ↦ ((nilpotentM ^ k).linftyOpNorm) ^ (1 / (k : ℝ))) =ᶠ[atTop]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hk2 : ∃ m : ℕ, k = 2 + m := ⟨k - 2, by omega⟩
    obtain ⟨m, rfl⟩ := hk2
    have hm0 : nilpotentM ^ (2 + m) = 0 := by
      rw [pow_add, nilpotentM_sq, zero_mul]
    have hnorm0 : (nilpotentM ^ (2 + m)).linftyOpNorm = 0 := by
      rw [hm0, Matrix.linftyOpNorm_def]
      simp
    have hkpos : (1 : ℝ) / ((2 + m : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hnorm0, Real.zero_rpow hkpos]
  exact tendsto_nhds_unique (hpow.congr' hev) tendsto_const_nhds

private lemma tanh_eq_one_sub_two_div_pb (x : ℝ) :
    Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
    div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have hexp : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [two_mul, Real.exp_add]
  have hinv : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hpos1 : Real.exp x + Real.exp (-x) ≠ 0 := (add_pos (Real.exp_pos x) (Real.exp_pos (-x))).ne'
  have hpos2 : Real.exp x * Real.exp x + 1 ≠ 0 :=
    (add_pos (mul_pos (Real.exp_pos x) (Real.exp_pos x)) zero_lt_one).ne'
  rw [hexp, one_sub_div hpos2, div_eq_div_iff hpos1 hpos2]
  calc (Real.exp x - Real.exp (-x)) * (Real.exp x * Real.exp x + 1)
      = (Real.exp x * Real.exp x + 1 - 2) * (Real.exp x + Real.exp (-x)) +
          2 * Real.exp x * (1 - Real.exp x * Real.exp (-x)) := by ring
    _ = (Real.exp x * Real.exp x + 1 - 2) * (Real.exp x + Real.exp (-x)) := by
        rw [hinv]; ring

private lemma exists_two_zeros_nilpotent_eq :
    ∃ t₁ t₂ : ℝ, t₂ < -21 / 2 ∧ -19 / 2 < t₁ ∧ t₁ < -9 ∧ -11 < t₂ ∧
      12 + 2 * Real.tanh t₁ + t₁ + Real.tanh (-20 - 2 * t₁) = 0 ∧
      12 + 2 * Real.tanh t₂ + t₂ + Real.tanh (-20 - 2 * t₂) = 0 := by
  let g : ℝ → ℝ := fun t ↦ 12 + 2 * Real.tanh t + t + Real.tanh (-20 - 2 * t)
  have hg_cont : Continuous g :=
    ((continuous_const.add (continuous_const.mul Real.continuous_tanh)).add continuous_id).add
      (Real.continuous_tanh.comp (continuous_const.sub (continuous_const.mul continuous_id)))
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp_nat : ∀ n : ℕ, Real.exp (n : ℝ) = (Real.exp 1) ^ n := fun n ↦ by
    simpa only [mul_one] using Real.exp_nat_mul 1 n
  have htanh1 : 3 / 5 < Real.tanh 1 := by
    rw [tanh_eq_one_sub_two_div_pb]
    have h2 : (4 : ℝ) < Real.exp (2 * 1) := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ < (Real.exp 1) ^ 2 := pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
        _ = Real.exp ((2 : ℕ) : ℝ) := (hexp_nat 2).symm
        _ = Real.exp (2 * 1) := by norm_num
    have hpos : (0 : ℝ) < Real.exp (2 * 1) + 1 := by positivity
    rw [lt_sub_comm, div_lt_iff₀ hpos]
    calc (2 : ℝ) = (1 - 3 / 5) * (4 + 1) := by norm_num
      _ < (1 - 3 / 5) * (Real.exp (2 * 1) + 1) :=
          mul_lt_mul_of_pos_left (by linarith [h2]) (by norm_num)
  have htanh19_2 : 99 / 100 < Real.tanh (19 / 2) := by
    rw [tanh_eq_one_sub_two_div_pb]
    have h19 : (200 : ℝ) < Real.exp (2 * (19 / 2)) := by
      have hpow : (2 : ℝ) ^ 19 < (Real.exp 1) ^ 19 :=
        pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
      have hcast : (2 * (19 / 2) : ℝ) = ((19 : ℕ) : ℝ) := by norm_num
      rw [hcast, hexp_nat 19]
      linarith
    have hpos : (0 : ℝ) < Real.exp (2 * (19 / 2)) + 1 := by positivity
    rw [lt_sub_comm, div_lt_iff₀ hpos]
    linarith
  have hg_m9 : 0 < g (-9) := by
    dsimp only [g]
    rw [show (-9 : ℝ) = -(9 : ℝ) by norm_num, Real.tanh_neg,
      show (-20 - 2 * -(9 : ℝ) : ℝ) = -(2 : ℝ) by norm_num, Real.tanh_neg]
    linarith [Real.tanh_lt_one 9, Real.tanh_lt_one 2]
  have hg_m19_2 : g (-19 / 2) < 0 := by
    dsimp only [g]
    rw [show (-19 / 2 : ℝ) = -(19 / 2 : ℝ) by norm_num, Real.tanh_neg,
      show (-20 - 2 * -(19 / 2 : ℝ) : ℝ) = -(1 : ℝ) by norm_num, Real.tanh_neg]
    linarith
  have hg_m21_2 : 0 < g (-21 / 2) := by
    dsimp only [g]
    rw [show (-21 / 2 : ℝ) = -(21 / 2 : ℝ) by norm_num, Real.tanh_neg,
      show (-20 - 2 * -(21 / 2 : ℝ) : ℝ) = 1 by norm_num]
    linarith [Real.tanh_lt_one (21 / 2)]
  have hg_m11 : g (-11) < 0 := by
    dsimp only [g]
    rw [show (-11 : ℝ) = -(11 : ℝ) by norm_num, Real.tanh_neg,
      show (-20 - 2 * -(11 : ℝ) : ℝ) = 2 by norm_num,
      tanh_eq_one_sub_two_div_pb 11, tanh_eq_one_sub_two_div_pb 2]
    have hpos22 : (0 : ℝ) < Real.exp (2 * 11) + 1 := by positivity
    have hpos4 : (0 : ℝ) < Real.exp (2 * 2) + 1 := by positivity
    have h18 : (3 : ℝ) < Real.exp 18 := by
      calc (3 : ℝ) < (2 : ℝ) ^ 18 := by norm_num
        _ < (Real.exp 1) ^ 18 := pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
        _ = Real.exp ((18 : ℕ) : ℝ) := (hexp_nat 18).symm
        _ = Real.exp 18 := by norm_num
    have h4gt1 : (1 : ℝ) < Real.exp 4 := Real.one_lt_exp_iff.mpr (by norm_num)
    have h22_prod : Real.exp 22 = Real.exp 4 * Real.exp 18 := by
      rw [← Real.exp_add]; norm_num
    have hcmp : 2 * (Real.exp (2 * 2) + 1) < Real.exp (2 * 11) + 1 := by
      rw [show (2 * 11 : ℝ) = 22 by norm_num, show (2 * 2 : ℝ) = 4 by norm_num, h22_prod]
      nlinarith
    have hfrac : 2 * (2 / (Real.exp (2 * 11) + 1)) < 2 / (Real.exp (2 * 2) + 1) := by
      rw [mul_div_assoc', div_lt_div_iff₀ hpos22 hpos4]
      linarith [hcmp]
    linarith [hfrac]
  obtain ⟨t₁, ⟨ht₁_lo, ht₁_hi⟩, ht₁_eq⟩ := intermediate_value_Icc
    (by norm_num : (-19 / 2 : ℝ) ≤ -9) hg_cont.continuousOn ⟨hg_m19_2.le, hg_m9.le⟩
  obtain ⟨t₂, ⟨ht₂_lo, ht₂_hi⟩, ht₂_eq⟩ := intermediate_value_Icc
    (by norm_num : (-11 : ℝ) ≤ -21 / 2) hg_cont.continuousOn ⟨hg_m11.le, hg_m21_2.le⟩
  have ht₁_lt : t₁ < -9 := lt_of_le_of_ne ht₁_hi fun h ↦ by
    have hp := hg_m9; rw [← h, ht₁_eq] at hp; exact lt_irrefl 0 hp
  have ht₁_gt : -19 / 2 < t₁ := lt_of_le_of_ne ht₁_lo fun h ↦ by
    have hn := hg_m19_2; rw [h, ht₁_eq] at hn; exact lt_irrefl 0 hn
  have ht₂_lt : t₂ < -21 / 2 := lt_of_le_of_ne ht₂_hi fun h ↦ by
    have hp := hg_m21_2; rw [← h, ht₂_eq] at hp; exact lt_irrefl 0 hp
  have ht₂_gt : -11 < t₂ := lt_of_le_of_ne ht₂_lo fun h ↦ by
    have hn := hg_m11; rw [h, ht₂_eq] at hn; exact lt_irrefl 0 hn
  exact ⟨t₁, t₂, ht₂_lt, ht₁_gt, ht₁_lt, ht₂_gt, ht₁_eq, ht₂_eq⟩

private lemma openLoopField_nilpotent_zero_iff (t : ℝ) :
    let Win : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let p : EuclideanSpace ℝ (Fin 2) := vec2 4 (-12)
    let r : EuclideanSpace ℝ (Fin 2) := vec2 (-12 - 2 * Real.tanh t - t) (Real.tanh t)
    12 + 2 * Real.tanh t + t + Real.tanh (-20 - 2 * t) = 0 →
    openLoopField rcDecayRate 2 nilpotentM Win (fun _ ↦ p) 0 r = 0 ∧ r ∈ openUnitCube 2 := by
  intro Win p r hg
  have harg0 : (nilpotentM.toEuclideanLin r) 0 + 2 * (Win.toEuclideanLin p) 0 = -20 - 2 * t := by
    change (∑ j : Fin 2, nilpotentM 0 j * r j) + 2 * (∑ j : Fin 2, Win 0 j * p j) = -20 - 2 * t
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    have h00 : nilpotentM 0 0 = 2 := rfl
    have h01 : nilpotentM 0 1 = 4 := rfl
    have hw00 : Win 0 0 = 1 / 2 := by simp [Win]
    have hw01 : Win 0 1 = 0 := by simp [Win]
    rw [h00, h01, hw00, hw01]
    simp only [r, p, vec2_zero, vec2_one]
    ring
  have harg1 : (nilpotentM.toEuclideanLin r) 1 + 2 * (Win.toEuclideanLin p) 1 = t := by
    change (∑ j : Fin 2, nilpotentM 1 j * r j) + 2 * (∑ j : Fin 2, Win 1 j * p j) = t
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    have h10 : nilpotentM 1 0 = -1 := rfl
    have h11 : nilpotentM 1 1 = -2 := rfl
    have hw10 : Win 1 0 = 0 := by simp [Win]
    have hw11 : Win 1 1 = 1 / 2 := by simp [Win]
    rw [h10, h11, hw10, hw11]
    simp only [r, p, vec2_zero, vec2_one]
    ring
  have hfield : openLoopField rcDecayRate 2 nilpotentM Win (fun _ ↦ p) 0 r = 0 := by
    ext i
    rw [openLoopField_apply, rcDecayRate_def, PiLp.zero_apply]
    fin_cases i
    · change 5 * (-r 0 + Real.tanh ((nilpotentM.toEuclideanLin r) 0 +
          2 * (Win.toEuclideanLin p) 0)) = 0
      rw [harg0]
      simp only [r, vec2_zero]
      linarith
    · change 5 * (-r 1 + Real.tanh ((nilpotentM.toEuclideanLin r) 1 +
          2 * (Win.toEuclideanLin p) 1)) = 0
      rw [harg1]
      simp only [r, vec2_one]
      ring
  refine ⟨hfield, mem_openUnitCube.mpr fun i ↦ ?_⟩
  fin_cases i
  · dsimp [r]; rw [vec2_zero]
    have hr0 : -12 - 2 * Real.tanh t - t = Real.tanh (-20 - 2 * t) := by linarith
    rw [hr0]
    exact abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
  · dsimp [r]; rw [vec2_one]
    exact abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩

/-- For non-normal reservoir matrices $\mathbf{M}$, spectral radius $\rho(\mathbf{M}) < 1$ (even
nilpotent $\rho(\mathbf{M}) = 0$) does NOT guarantee uniqueness of open-loop equilibria in
$(-1, 1)^N$: under Appendix A's single-nonzero-per-row $\mathbf{W}_{\mathrm{in}}$ design
($\mathbf{W}_{\mathrm{in}} = \frac{1}{2}\mathbf{I}_2$), $\gamma = 5 > 0$, $\sigma = 2$, and
$\mathbf{M} = \begin{pmatrix} 2 & 4 \\ -1 & -2 \end{pmatrix}$ ($\mathbf{M}^2 = \mathbf{0}$,
$\rho(\mathbf{M}) = 0 < 1$), the constant input $\boldsymbol{p} = (4, -12)^T$ admits two distinct
equilibria $\boldsymbol{r}_1 \neq \boldsymbol{r}_2$ in $(-1, 1)^2$. -/
theorem counterexample_spectralRadius_lt_one_nonunique_equilibrium :
    let γ : ℝ := rcDecayRate
    let σ : ℝ := 2
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 4], ![-1, -2]]
    let Win : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let p : EuclideanSpace ℝ (Fin 2) := centerVec 4 (-12)
    0 < γ ∧ M.realSpectralRadius = 0 ∧ M.realSpectralRadius < 1 ∧
    (∀ i : Fin 2, ∃! j : Fin 2, Win i j ≠ 0 ∧ |Win i j| < 1) ∧
    ∃ r₁ r₂ : EuclideanSpace ℝ (Fin 2),
      r₁ ≠ r₂ ∧
      r₁ ∈ openUnitCube 2 ∧ r₂ ∈ openUnitCube 2 ∧
      openLoopField γ σ M Win (fun _ ↦ p) 0 r₁ = 0 ∧
      openLoopField γ σ M Win (fun _ ↦ p) 0 r₂ = 0 := by
  dsimp only
  obtain ⟨t₁, t₂, ht₂_lt, ht₁_gt, _, _, ht₁_eq, ht₂_eq⟩ := exists_two_zeros_nilpotent_eq
  obtain ⟨hf₁, hc₁⟩ := openLoopField_nilpotent_zero_iff t₁ ht₁_eq
  obtain ⟨hf₂, hc₂⟩ := openLoopField_nilpotent_zero_iff t₂ ht₂_eq
  refine ⟨rcDecayRate_pos, nilpotentM_realSpectralRadius,
    by change nilpotentM.realSpectralRadius < 1
       rw [nilpotentM_realSpectralRadius]; exact zero_lt_one, ?_,
    vec2 (-12 - 2 * Real.tanh t₁ - t₁) (Real.tanh t₁),
    vec2 (-12 - 2 * Real.tanh t₂ - t₂) (Real.tanh t₂), ?_, hc₁, hc₂, hf₁, hf₂⟩
  · intro i
    refine ⟨i, ?_, fun j hj ↦ ?_⟩
    · fin_cases i <;> simp <;> norm_num
    · fin_cases i <;> fin_cases j <;> simp at hj ⊢
  · intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    have hlt : t₂ < t₁ := lt_trans ht₂_lt (lt_trans (by norm_num) ht₁_gt)
    have htanh_lt : Real.tanh t₂ < Real.tanh t₁ := Real.tanh_strictMono hlt
    exact htanh_lt.ne' (by simpa using h1)

/-- For non-normal reservoir matrices $\mathbf{M}$, spectral radius $\rho(\mathbf{M}) < 1$ (even
$\rho(\mathbf{M}) = 0$) does NOT force $T$-periodic steady-state open-loop responses driven by
$c$-shifted negated inputs to satisfy $\boldsymbol{r}^-(t + c) = -\boldsymbol{r}^+(t)$: on the
nilpotent system from `counterexample_spectralRadius_lt_one_nonunique_equilibrium`, constant inputs
$\boldsymbol{u}_+(t) \equiv \boldsymbol{p}$ and $\boldsymbol{u}_-(t) \equiv -\boldsymbol{p}$
admit $2\pi$-periodic steady-state open-loop responses $\boldsymbol{r}_+(t) \equiv \boldsymbol{r}_1$
and $\boldsymbol{r}_-(t) \equiv -\boldsymbol{r}_2$ in $(-1, 1)^2$ failing
$\boldsymbol{r}_-(t + \pi) = -\boldsymbol{r}_+(t)$. -/
theorem counterexample_spectralRadius_lt_one_periodic_openLoop :
    let γ : ℝ := rcDecayRate
    let σ : ℝ := 2
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 4], ![-1, -2]]
    let Win : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let u_pos : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ centerVec 4 (-12)
    let u_neg : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ -(centerVec 4 (-12))
    0 < γ ∧ M.realSpectralRadius = 0 ∧ M.realSpectralRadius < 1 ∧
    (∀ t : ℝ, u_neg (t + Real.pi) = -u_pos t) ∧
    ∃ r_pos r_neg : ℝ → EuclideanSpace ℝ (Fin 2),
      Function.Periodic r_pos (2 * Real.pi) ∧
      Function.Periodic r_neg (2 * Real.pi) ∧
      (∀ t : ℝ, r_pos t ∈ openUnitCube 2) ∧
      (∀ t : ℝ, r_neg t ∈ openUnitCube 2) ∧
      (∀ t : ℝ, HasDerivAt r_pos (openLoopField γ σ M Win u_pos t (r_pos t)) t) ∧
      (∀ t : ℝ, HasDerivAt r_neg (openLoopField γ σ M Win u_neg t (r_neg t)) t) ∧
      ∀ t : ℝ, r_neg (t + Real.pi) ≠ -r_pos t := by
  dsimp only
  obtain ⟨_, _, _, _, r₁, r₂, hne, hc₁, hc₂, hf₁, hf₂⟩ :=
    counterexample_spectralRadius_lt_one_nonunique_equilibrium
  refine ⟨rcDecayRate_pos, nilpotentM_realSpectralRadius,
    by change nilpotentM.realSpectralRadius < 1
       rw [nilpotentM_realSpectralRadius]; exact zero_lt_one, fun _ ↦ rfl,
    fun _ ↦ r₁, fun _ ↦ -r₂, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ hc₁, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [mem_openUnitCube]
    intro i
    simpa [abs_neg] using mem_openUnitCube.mp hc₂ i
  · intro t
    have h0 : openLoopField rcDecayRate 2 (Matrix.of ![![2, 4], ![-1, -2]]) ((1 / 2 : ℝ) • 1)
        (fun _ ↦ centerVec 4 (-12)) t r₁ = 0 := by
      rw [openLoopField_def] at hf₁ ⊢; exact hf₁
    rw [h0]
    exact hasDerivAt_const t r₁
  · intro t
    have h0 : openLoopField rcDecayRate 2 (Matrix.of ![![2, 4], ![-1, -2]]) ((1 / 2 : ℝ) • 1)
        (fun _ ↦ -(centerVec 4 (-12))) t (-r₂) = 0 := by
      have hneg := openLoopField_neg rcDecayRate 2 (Matrix.of ![![2, 4], ![-1, -2]])
        ((1 / 2 : ℝ) • 1) (fun _ ↦ centerVec 4 (-12)) t r₂
      have hf₂t : openLoopField rcDecayRate 2 (Matrix.of ![![2, 4], ![-1, -2]])
          ((1 / 2 : ℝ) • 1) (fun _ ↦ centerVec 4 (-12)) t r₂ = 0 := by
        rw [openLoopField_def] at hf₂ ⊢; exact hf₂
      change openLoopField rcDecayRate 2 (Matrix.of ![![2, 4], ![-1, -2]]) ((1 / 2 : ℝ) • 1)
        (-(fun _ ↦ centerVec 4 (-12))) t (-r₂) = 0
      rw [hneg, hf₂t, neg_zero]
    rw [h0]
    exact hasDerivAt_const t (-r₂)
  · intro t heq
    exact hne (neg_inj.mp heq).symm

end SpectralRadiusCounterexamples

end Papers.arxiv_2305_05799
