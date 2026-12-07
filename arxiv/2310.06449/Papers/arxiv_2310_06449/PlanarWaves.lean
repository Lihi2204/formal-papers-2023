module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ghattassi, Nader Masmoudi, Eliot
   Pacherie, "Stability Analysis of a Non-Separable Mean-Field Games for Pedestrian Flow in
   Large Corridors", arXiv:2310.06449, https://arxiv.org/abs/2310.06449. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06449.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Stationary Solutions, Perturbation Expansions, and Planar Wave Solutions

Constant-flow stationary solutions of the Generalized Hughes Mean-Field Games systems ($\beta = 2$
and $\beta = 0$), algebraic Taylor expansion of the perturbation ansatz around
$(\bar{\rho}, x / f(\bar{\rho}))$, and existence/non-existence of planar wave solutions of the
linearized inviscid systems in Ghattassi, Masmoudi, and Pacherie (`arXiv:2310.06449v2`).

## Main declarations

* `Papers.arxiv_2310_06449.stationaryDensity`, `Papers.arxiv_2310_06449.stationaryPotential`,
  `Papers.arxiv_2310_06449.stationarySol_isGHSystemSol`,
  `Papers.arxiv_2310_06449.stationaryBetaZeroPotential`,
  `Papers.arxiv_2310_06449.stationaryBetaZero_isGHBetaZeroSol`: constant-flow stationary
  solutions $(\bar{\rho}, x / f(\bar{\rho}))$ ($\beta = 2$) and $(\bar{\rho}, x f(\bar{\rho}))$
  ($\beta = 0$).
* `Papers.arxiv_2310_06449.density_perturbation_expansion`,
  `Papers.arxiv_2310_06449.hjb_perturbation_expansion`,
  `Papers.arxiv_2310_06449.hjb_perturbation_discrepancy_witness`: perturbation expansions around
  $(\bar{\rho}, x / f(\bar{\rho}))$ and physical witness where
  $1 / (2 f(\bar{\rho})^2) \neq 1 / (2 f(\bar{\rho}))$.
* `Papers.arxiv_2310_06449.planarWavePsi`, `Papers.arxiv_2310_06449.planarWavePhi`:
  cosine-sine planar wave profiles and their `partialX`, `partialY`, `Δ`, and time `deriv`.
* `Papers.arxiv_2310_06449.exists_planarWave_supercritical`,
  `Papers.arxiv_2310_06449.not_exists_planarWave_subcritical`: supercritical existence and
  subcritical non-existence of planar waves with $A B \neq 0$ for $\beta = 2$.
* `Papers.arxiv_2310_06449.exists_planarWave_betaZero`,
  `Papers.arxiv_2310_06449.not_exists_planarWave_betaZero_zero_freq`,
  `Papers.arxiv_2310_06449.planarWave_betaZero_zero_freq_counterexample`: planar waves for
  $\beta = 0$ when $(a, b) \neq (0, 0)$ and zero-frequency non-existence at $(a, b) = (0, 0)$.

## Source correspondence

Corresponds to `PaperStabGMP.tex` (`arXiv:2310.06449v2`):
* Section 1.1 (Eq. (1.15), `PaperStabGMP.tex:181-183`; Eqs. (1.20)–(1.21),
  `PaperStabGMP.tex:198-216`).
* Section 1.4 & Section 4.3 (Lemma 1.4, `PaperStabGMP.tex:410-427, 1391-1426`;
  Lemma 1.5, `PaperStabGMP.tex:438-460, 1427-1429`).

## Formalization Notes

* In Eq. (1.21) (`PaperStabGMP.tex:214`), expanding the Hamilton-Jacobi-Bellman nonlinearity
  gives $\frac{1}{2 f(\bar{\rho})^2} \psi^2$ rather than $\frac{1}{2 f(\bar{\rho})} \psi^2$
  (`hjb_perturbation_expansion`, `hjb_perturbation_discrepancy_witness`).
* In Lemma 1.5 (`PaperStabGMP.tex:452-460`), $(a, b) = (0, 0)$ forces $A = 0$ and hence
  $A B = 0$; `exists_planarWave_betaZero` requires $a \neq 0 \lor b \neq 0$, and
  `not_exists_planarWave_betaZero_zero_freq` disproves $(a, b) = (0, 0)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_06449

open Laplacian MeasureTheory Real Set
open scoped ContDiff InnerProductSpace Topology

/-! ### Spatial calculus helpers on $\mathbb{R}^2$ -/

private lemma e1Plane_eq_single : e1Plane = EuclideanSpace.single 0 1 := by
  ext j; fin_cases j <;> simp

private lemma e2Plane_eq_single : e2Plane = EuclideanSpace.single 1 1 := by
  ext j; fin_cases j <;> simp

private def coordCLM (j : Fin 2) : Plane →L[ℝ] ℝ := EuclideanSpace.proj j

@[simp] private lemma coordCLM_apply (j : Fin 2) (x : Plane) : coordCLM j x = x j := by
  simp [coordCLM]

private lemma contDiff_coord (j : Fin 2) {n : WithTop ℕ∞} : ContDiff ℝ n (fun x : Plane ↦ x j) := by
  simpa [coordCLM] using (coordCLM j).contDiff

private lemma hasFDerivAt_coord (j : Fin 2) (x : Plane) :
    HasFDerivAt (fun y : Plane ↦ y j) (coordCLM j) x := by
  simpa [coordCLM] using (coordCLM j).hasFDerivAt

private lemma partialX_coord_zero_mul (c : ℝ) (x : Plane) :
    partialX (fun y : Plane ↦ y 0 * c) x = c := by
  rw [partialX_apply, ((hasFDerivAt_coord 0 x).mul_const c).fderiv]; simp

private lemma partialY_coord_zero_mul (c : ℝ) (x : Plane) :
    partialY (fun y : Plane ↦ y 0 * c) x = 0 := by
  rw [partialY_apply, ((hasFDerivAt_coord 0 x).mul_const c).fderiv]; simp

private lemma gradient_coord_zero_mul (c : ℝ) (x : Plane) :
    gradient (fun y : Plane ↦ y 0 * c) x = c • e1Plane := by
  ext j; fin_cases j <;> dsimp
  · rw [gradient_coord_zero, partialX_coord_zero_mul]; simp
  · rw [gradient_coord_one, partialY_coord_zero_mul]; simp

private lemma gradient_stationary_add (c : ℝ) {φ : Plane → ℝ} {y : Plane}
    (hφ : DifferentiableAt ℝ φ y) :
    gradient (fun z : Plane ↦ z 0 / c + φ z) y = c⁻¹ • e1Plane + gradient φ y := by
  have hlin := ((hasFDerivAt_coord 0 y).mul_const c⁻¹).differentiableAt
  have hfun : (fun z : Plane ↦ z 0 / c + φ z) = (fun z ↦ z 0 * c⁻¹) + φ := by
    ext z; simp [div_eq_mul_inv]
  ext j; fin_cases j <;> dsimp
  · rw [gradient_coord_zero, hfun, partialX_apply, (hlin.hasFDerivAt.add hφ.hasFDerivAt).fderiv,
      add_apply, ← partialX_apply, ← partialX_apply, partialX_coord_zero_mul]
    simp [gradient_coord_zero]
  · rw [gradient_coord_one, hfun, partialY_apply, (hlin.hasFDerivAt.add hφ.hasFDerivAt).fderiv,
      add_apply, ← partialY_apply, ← partialY_apply, partialY_coord_zero_mul]
    simp [gradient_coord_one]

private lemma laplacian_eq_partialX_add_partialY {u : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (x : Plane) : (Δ u) x = partialX (partialX u) x + partialY (partialY u) x := by
  have hdiff := (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hdiff,
    Fin.sum_univ_two, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply,
    ← e1Plane_eq_single, ← e2Plane_eq_single, ← partialX_def, ← partialY_def,
    partialX_apply, partialY_apply]

private lemma laplacian_coord_zero_mul (c : ℝ) (x : Plane) :
    (Δ fun y : Plane ↦ y 0 * c) x = 0 := by
  have hu : ContDiff ℝ 2 (fun y : Plane ↦ y 0 * c) :=
    (contDiff_coord 0).mul (contDiff_const (𝕜 := ℝ))
  rw [laplacian_eq_partialX_add_partialY hu x, funext (partialX_coord_zero_mul c),
    funext (partialY_coord_zero_mul c), partialX_apply, partialY_apply]; simp

private lemma fderivDivergence_gradient_eq_laplacian_plane {u : Plane → ℝ}
    (hu : ContDiff ℝ 2 u) (x : Plane) : fderivDivergence (gradient u) x = (Δ u) x := by
  rw [fderivDivergence_apply, Fin.sum_univ_two, laplacian_eq_partialX_add_partialY hu x,
    ← e1Plane_eq_single, ← e2Plane_eq_single, funext (gradient_coord_zero u),
    funext (gradient_coord_one u), partialX_apply, partialY_apply]

private lemma fderivDivergence_add_plane {F G : Plane → Plane} {x : Plane}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    fderivDivergence (fun y ↦ F y + G y) x = fderivDivergence F x + fderivDivergence G x := by
  rw [fderivDivergence_apply, fderivDivergence_apply, fderivDivergence_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hFj : DifferentiableAt ℝ (fun y ↦ F y j) x :=
    ((hasFDerivAt_coord j (F x)).comp x hF.hasFDerivAt).differentiableAt
  have hGj : DifferentiableAt ℝ (fun y ↦ G y j) x :=
    ((hasFDerivAt_coord j (G x)).comp x hG.hasFDerivAt).differentiableAt
  change fderiv ℝ ((fun y ↦ F y j) + (fun y ↦ G y j)) x (EuclideanSpace.single j 1) = _
  rw [(hFj.hasFDerivAt.add hGj.hasFDerivAt).fderiv, add_apply]

private lemma fderivDivergence_const_smul_plane (c : ℝ) {F : Plane → Plane} {x : Plane}
    (hF : DifferentiableAt ℝ F x) :
    fderivDivergence (fun y ↦ c • F y) x = c * fderivDivergence F x := by
  rw [fderivDivergence_apply, fderivDivergence_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hFj : DifferentiableAt ℝ (fun y ↦ F y j) x :=
    ((hasFDerivAt_coord j (F x)).comp x hF.hasFDerivAt).differentiableAt
  change fderiv ℝ (fun y ↦ c * F y j) x (EuclideanSpace.single j 1) = _
  rw [(hFj.hasFDerivAt.const_mul c).fderiv, smul_apply, smul_eq_mul]

private lemma fderivDivergence_smul_e1Plane (g : Plane → ℝ) (x : Plane) :
    fderivDivergence (fun y ↦ g y • e1Plane) x = partialX g x := by
  rw [fderivDivergence_apply, Fin.sum_univ_two, ← e1Plane_eq_single, ← e2Plane_eq_single]
  have h0 : (fun y : Plane ↦ (g y • e1Plane) 0) = g := by ext y; simp
  have h1 : (fun y : Plane ↦ (g y • e1Plane) 1) = fun _ ↦ 0 := by ext y; simp
  rw [h0, h1, partialX_apply]; simp

private lemma fderivDivergence_const (v : Plane) (x : Plane) :
    fderivDivergence (fun _ ↦ v) x = 0 := by
  rw [fderivDivergence_apply]; simp

/-! ### Stationary constant-flow solutions -/

/-- Constant stationary pedestrian density $\rho(x, t) = \bar{\rho}$ on
$\mathbb{R}^2 \times \mathbb{R}$. -/
def stationaryDensity (ρbar : ℝ) : Plane → ℝ → ℝ := fun _ _ ↦ ρbar

/-- Unapplied equation for `stationaryDensity`. -/
theorem stationaryDensity_def (ρbar : ℝ) : stationaryDensity ρbar = fun _ _ ↦ ρbar := by rfl

@[simp] theorem stationaryDensity_apply (ρbar : ℝ) (x : Plane) (t : ℝ) :
    stationaryDensity ρbar x t = ρbar := by rfl

/-- Linear stationary velocity potential $\phi(x, t) = x_0 / f(\bar{\rho})$ for $\beta = 2$. -/
def stationaryPotential (ρm ρbar : ℝ) : Plane → ℝ → ℝ := fun x _ ↦ x 0 / saturation ρm ρbar

/-- Unapplied equation for `stationaryPotential`. -/
theorem stationaryPotential_def (ρm ρbar : ℝ) :
    stationaryPotential ρm ρbar = fun x _ ↦ x 0 / saturation ρm ρbar := by rfl

@[simp] theorem stationaryPotential_apply (ρm ρbar : ℝ) (x : Plane) (t : ℝ) :
    stationaryPotential ρm ρbar x t = x 0 / saturation ρm ρbar := by rfl

/-- For any $\bar{\rho} < \rho_m$ and $\sigma, T \in \mathbb{R}$ (in particular whenever
$0 < \bar{\rho} < \rho_m$ and $0 < T$), $(\bar{\rho}, x_0 / f(\bar{\rho}))$ solves
`IsGHSystemSol`. -/
theorem stationarySol_isGHSystemSol {ρm ρbar : ℝ} (hρbar_lt : ρbar < ρm) (σ T : ℝ) :
    IsGHSystemSol ρm σ T (fun _ ↦ ρbar) (fun x ↦ x 0 / saturation ρm ρbar)
      (stationaryDensity ρbar) (stationaryPotential ρm ρbar) where
  contDiff_ρ _ _ := contDiff_const
  contDiff_φ _ _ := (contDiff_coord 0).div_const (saturation ρm ρbar)
  diff_φ _ _ := ((contDiff_coord 0 (n := 2)).div_const (saturation ρm ρbar)).differentiable
    (by norm_num)
  cont_t_ρ _ := continuousOn_const
  cont_t_φ _ := continuousOn_const
  diff_t_ρ _ _ _ := differentiableAt_const ρbar
  diff_t_φ x _ _ := differentiableAt_const (x 0 / saturation ρm ρbar)
  eq_ρ x t _ := by
    rw [stationaryDensity_def, stationaryPotential_def]
    have hgrad : (fun y : Plane ↦
        (ρbar * saturation ρm ρbar ^ 2) • gradient (fun z : Plane ↦ z 0 / saturation ρm ρbar) y) =
        fun _ ↦ (ρbar * saturation ρm ρbar ^ 2) • ((saturation ρm ρbar)⁻¹ • e1Plane) := by
      ext y j; simp [div_eq_mul_inv, gradient_coord_zero_mul]
    rw [hgrad, fderivDivergence_const, InnerProductSpace.laplacian_const]; simp
  eq_φ x t _ := by
    rw [stationaryDensity_def, stationaryPotential_def]
    have hf : saturation ρm ρbar ≠ 0 := by rw [saturation_apply]; linarith
    have hgrad : gradient (fun y : Plane ↦ y 0 / saturation ρm ρbar) x =
        (saturation ρm ρbar)⁻¹ • e1Plane := by
      simpa [div_eq_mul_inv] using gradient_coord_zero_mul (saturation ρm ρbar)⁻¹ x
    have hlap : (Δ fun y : Plane ↦ y 0 / saturation ρm ρbar) x = 0 := by
      simpa [div_eq_mul_inv] using laplacian_coord_zero_mul (saturation ρm ρbar)⁻¹ x
    rw [hgrad, hlap, norm_smul, norm_e1Plane, mul_one, Real.norm_eq_abs, sq_abs, inv_pow,
      deriv_const]
    field_simp [hf]; ring
  init_ρ _ := by rfl
  term_φ _ := by rfl

/-- Linear stationary velocity potential $\phi(x, t) = x_0 f(\bar{\rho})$ for $\beta = 0$. -/
def stationaryBetaZeroPotential (ρm ρbar : ℝ) : Plane → ℝ → ℝ :=
  fun x _ ↦ x 0 * saturation ρm ρbar

/-- Unapplied equation for `stationaryBetaZeroPotential`. -/
theorem stationaryBetaZeroPotential_def (ρm ρbar : ℝ) :
    stationaryBetaZeroPotential ρm ρbar = fun x _ ↦ x 0 * saturation ρm ρbar := by rfl

@[simp] theorem stationaryBetaZeroPotential_apply (ρm ρbar : ℝ) (x : Plane) (t : ℝ) :
    stationaryBetaZeroPotential ρm ρbar x t = x 0 * saturation ρm ρbar := by rfl

/-- For any $\rho_m, \bar{\rho}, \sigma, T \in \mathbb{R}$ (in particular whenever
$0 < \bar{\rho} < \rho_m$ and $0 < T$), $(\bar{\rho}, x_0 f(\bar{\rho}))$ solves
`IsGHBetaZeroSol`. -/
theorem stationaryBetaZero_isGHBetaZeroSol (ρm ρbar σ T : ℝ) :
    IsGHBetaZeroSol ρm σ T (fun _ ↦ ρbar) (fun x ↦ x 0 * saturation ρm ρbar)
      (stationaryDensity ρbar) (stationaryBetaZeroPotential ρm ρbar) where
  contDiff_ρ _ _ := contDiff_const
  contDiff_φ _ _ := (contDiff_coord 0).mul (contDiff_const (𝕜 := ℝ))
  diff_φ _ _ := ((contDiff_coord 0 (n := 2)).mul (contDiff_const (𝕜 := ℝ))).differentiable
    (by norm_num)
  cont_t_ρ _ := continuousOn_const
  cont_t_φ _ := continuousOn_const
  diff_t_ρ _ _ _ := differentiableAt_const ρbar
  diff_t_φ x _ _ := differentiableAt_const (x 0 * saturation ρm ρbar)
  eq_ρ x t _ := by
    rw [stationaryDensity_def, stationaryBetaZeroPotential_def]
    have hgrad : (fun y : Plane ↦
        ρbar • gradient (fun z : Plane ↦ z 0 * saturation ρm ρbar) y) =
        fun _ ↦ ρbar • (saturation ρm ρbar • e1Plane) := by
      ext y j; rw [gradient_coord_zero_mul (saturation ρm ρbar) y]
    rw [hgrad, fderivDivergence_const, InnerProductSpace.laplacian_const]; simp
  eq_φ x t _ := by
    rw [stationaryDensity_def, stationaryBetaZeroPotential_def,
      gradient_coord_zero_mul (saturation ρm ρbar) x, laplacian_coord_zero_mul,
      norm_smul, norm_e1Plane, mul_one, Real.norm_eq_abs, sq_abs, deriv_const]
    ring
  init_ρ _ := by rfl
  term_φ _ := by rfl

/-! ### Perturbation ansatz expansion and Hamilton-Jacobi-Bellman discrepancy -/

/-- Exact spatial divergence expansion of $\nabla \cdot (\rho f(\rho)^2 \nabla \phi)$ under
$\rho = \bar{\rho} + \psi$ and $\phi = x_0 / f(\bar{\rho}) + \varphi$ for $C^2$ fields
$\psi, \varphi$ when $f(\bar{\rho}) \neq 0$. -/
theorem density_perturbation_expansion {ρm ρbar : ℝ} (hf : saturation ρm ρbar ≠ 0)
    {ψ φ : Plane → ℝ} (hψ : ContDiff ℝ 2 ψ) (hφ : ContDiff ℝ 2 φ) (x : Plane) :
    fderivDivergence
      (fun y ↦ ((ρbar + ψ y) * saturation ρm (ρbar + ψ y) ^ 2) •
        gradient (fun z ↦ z 0 / saturation ρm ρbar + φ z) y) x =
      (saturation ρm ρbar - 2 * ρbar) * partialX ψ x +
        ρbar * saturation ρm ρbar ^ 2 * (Δ φ) x + nl1 ρm ρbar ψ φ x := by
  set f0 := saturation ρm ρbar with hf0_eq
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hψ_diff : DifferentiableAt ℝ ψ x := hψ.differentiable (by norm_num) x
  let N : Plane → ℝ := fun y ↦
    ψ y * f0 ^ 2 - 2 * f0 * (ρbar + ψ y) * ψ y + (ρbar + ψ y) * ψ y ^ 2
  let g : Plane → ℝ := fun y ↦ ((ρbar + ψ y) * (f0 - ψ y) ^ 2) * f0⁻¹
  have hsat : ∀ y : Plane, saturation ρm (ρbar + ψ y) = f0 - ψ y := fun y ↦ by
    rw [hf0_eq, saturation_apply, saturation_apply]; ring
  have hvec : (fun y : Plane ↦ ((ρbar + ψ y) * saturation ρm (ρbar + ψ y) ^ 2) •
      gradient (fun z ↦ z 0 / f0 + φ z) y) =
      fun y ↦ (g y • e1Plane + (ρbar * f0 ^ 2) • gradient φ y) + N y • gradient φ y := by
    ext y j; rw [gradient_stationary_add f0 (hφ_diff y), hsat y]
    simp only [g, N, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hgrad_diff : DifferentiableAt ℝ (gradient φ) x :=
    ((InnerProductSpace.toDual ℝ Plane).symm.toContinuousLinearEquiv.contDiff.comp
      (hφ.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero x
  have hN_diff : DifferentiableAt ℝ N x := by dsimp [N]; fun_prop
  have hg_diff : DifferentiableAt ℝ g x := by dsimp [g]; fun_prop
  have hd1 := hg_diff.smul_const e1Plane
  have hd2 := hgrad_diff.const_smul (ρbar * f0 ^ 2)
  have hd3 := hN_diff.smul hgrad_diff
  rw [hvec,
    fderivDivergence_add_plane (F := fun y ↦ g y • e1Plane + (ρbar * f0 ^ 2) • gradient φ y)
      (G := fun y ↦ N y • gradient φ y) (hd1.add hd2) hd3,
    fderivDivergence_add_plane (F := fun y ↦ g y • e1Plane)
      (G := fun y ↦ (ρbar * f0 ^ 2) • gradient φ y) hd1 hd2,
    fderivDivergence_smul_e1Plane, fderivDivergence_const_smul_plane _ hgrad_diff,
    fderivDivergence_gradient_eq_laplacian_plane hφ x]
  have hg_poly : g = fun y ↦ ρbar * f0 + (f0 - 2 * ρbar) * ψ y +
      ((ρbar / f0 - 2) * ψ y ^ 2 + (1 / f0) * ψ y ^ 3) := by
    ext y; dsimp [g]; field_simp [hf]; ring
  have hgx : partialX g x = (f0 - 2 * ρbar) * partialX ψ x +
      (ρbar / f0 - 2) * partialX (fun y ↦ ψ y ^ 2) x +
      (1 / f0) * partialX (fun y ↦ ψ y ^ 3) x := by
    rw [hg_poly, partialX_apply]
    have hd_sum := (((hasFDerivAt_const (ρbar * f0) x).add
      (hψ_diff.hasFDerivAt.const_mul (f0 - 2 * ρbar))).add
      (((hψ_diff.pow 2).hasFDerivAt.const_mul (ρbar / f0 - 2)).add
        ((hψ_diff.pow 3).hasFDerivAt.const_mul (1 / f0)))).fderiv
    change fderiv ℝ (((fun _ ↦ ρbar * f0) + fun y ↦ (f0 - 2 * ρbar) * ψ y) +
      ((fun y ↦ (ρbar / f0 - 2) * (ψ ^ 2) y) + fun y ↦ (1 / f0) * (ψ ^ 3) y)) x e1Plane = _
    rw [hd_sum]
    simp only [add_apply, zero_apply, smul_apply, smul_eq_mul, partialX_apply, Pi.pow_def]; ring
  rw [hgx, nl1_def]; dsimp [N]; rw [← hf0_eq]; ring

/-- Exact algebraic expansion of the $\beta = 2$ Hamilton-Jacobi-Bellman nonlinearity
$\frac{1}{2} f(\bar{\rho} + \psi)^2 \|\nabla(x_0 / f(\bar{\rho}) + \varphi)\|^2 - \frac{1}{2}$,
exhibiting the residual $\left(\frac{1}{2 f(\bar{\rho})^2} - \frac{1}{2 f(\bar{\rho})}\right)\psi^2$
difference relative to `nl2`. -/
theorem hjb_perturbation_expansion {ρm ρbar : ℝ} (hf : saturation ρm ρbar ≠ 0)
    (ψ : Plane → ℝ) {φ : Plane → ℝ} (hφ : ContDiff ℝ 2 φ) (x : Plane) :
    (1 / 2) * saturation ρm (ρbar + ψ x) ^ 2 *
        ‖gradient (fun y ↦ y 0 / saturation ρm ρbar + φ y) x‖ ^ 2 - 1 / 2 =
      saturation ρm ρbar * partialX φ x - (1 / saturation ρm ρbar) * ψ x +
        nl2 ρm ρbar ψ φ x +
        (1 / (2 * saturation ρm ρbar ^ 2) - 1 / (2 * saturation ρm ρbar)) * ψ x ^ 2 := by
  set f0 := saturation ρm ρbar with hf0_eq
  have hgrad := gradient_stationary_add f0 (hφ.differentiable (by norm_num) x)
  have hnorm_sum : ‖gradient (fun z : Plane ↦ z 0 / f0 + φ z) x‖ ^ 2 =
      (f0⁻¹ + partialX φ x) ^ 2 + partialY φ x ^ 2 := by
    rw [hgrad, plane_norm_sq]; simp [gradient_coord_zero, gradient_coord_one]
  have hnorm_φ : ‖gradient φ x‖ ^ 2 = partialX φ x ^ 2 + partialY φ x ^ 2 := by
    rw [plane_norm_sq, gradient_coord_zero, gradient_coord_one]
  have hsat : saturation ρm (ρbar + ψ x) = f0 - ψ x := by
    rw [hf0_eq, saturation_apply, saturation_apply]; ring
  rw [hnorm_sum, hsat, nl2_def]; dsimp only
  rw [← hf0_eq, hnorm_φ]; field_simp [hf]; ring

/-- Concrete physical subcritical witness ($\rho_m = 3$, $\bar{\rho} = 1/2$,
$f(\bar{\rho}) = 5/2 \neq 1$) and smooth fields $(\psi, \varphi)$ where the Hamilton-Jacobi-Bellman
expansion differs strictly from the linear-plus-`nl2` expression. -/
theorem hjb_perturbation_discrepancy_witness :
    ∃ (ρm ρbar : ℝ) (ψ φ : Plane → ℝ) (x : Plane),
      0 < ρbar ∧ ρbar < ρm / 2 ∧ saturation ρm ρbar ≠ 1 ∧
        ContDiff ℝ 2 ψ ∧ ContDiff ℝ 2 φ ∧
        (1 / 2) * saturation ρm (ρbar + ψ x) ^ 2 *
            ‖gradient (fun y ↦ y 0 / saturation ρm ρbar + φ y) x‖ ^ 2 - 1 / 2 ≠
          saturation ρm ρbar * partialX φ x - (1 / saturation ρm ρbar) * ψ x +
            nl2 ρm ρbar ψ φ x := by
  refine ⟨3, 1 / 2, fun _ ↦ 1 / 4, fun _ ↦ 0, 0, by norm_num, by norm_num, ?_,
    contDiff_const, contDiff_const, ?_⟩
  · rw [saturation_apply]; norm_num
  · have hf : saturation 3 (1 / 2) ≠ 0 := by rw [saturation_apply]; norm_num
    rw [hjb_perturbation_expansion hf (fun _ ↦ 1 / 4) contDiff_const 0]
    intro heq
    have hdiff : (1 / (2 * saturation 3 (1 / 2) ^ 2) - 1 / (2 * saturation 3 (1 / 2))) *
        (1 / 4 : ℝ) ^ 2 = 0 := by linarith
    rw [saturation_apply] at hdiff; norm_num at hdiff

/-! ### Planar wave profiles and differential identities -/

/-- Cosine planar wave density perturbation profile
$\psi(x, t) = A \cos(a x_0 + b x_1 + c t)$. -/
def planarWavePsi (A a b c : ℝ) (x : Plane) (t : ℝ) : ℝ :=
  A * Real.cos (a * x 0 + b * x 1 + c * t)

/-- Unapplied equation for `planarWavePsi`. -/
theorem planarWavePsi_def (A a b c : ℝ) :
    planarWavePsi A a b c = fun x t ↦ A * Real.cos (a * x 0 + b * x 1 + c * t) := by rfl

@[simp] theorem planarWavePsi_apply (A a b c : ℝ) (x : Plane) (t : ℝ) :
    planarWavePsi A a b c x t = A * Real.cos (a * x 0 + b * x 1 + c * t) := by rfl

/-- Sine planar wave potential perturbation profile
$\varphi(x, t) = B \sin(a x_0 + b x_1 + c t)$. -/
def planarWavePhi (B a b c : ℝ) (x : Plane) (t : ℝ) : ℝ :=
  B * Real.sin (a * x 0 + b * x 1 + c * t)

/-- Unapplied equation for `planarWavePhi`. -/
theorem planarWavePhi_def (B a b c : ℝ) :
    planarWavePhi B a b c = fun x t ↦ B * Real.sin (a * x 0 + b * x 1 + c * t) := by rfl

@[simp] theorem planarWavePhi_apply (B a b c : ℝ) (x : Plane) (t : ℝ) :
    planarWavePhi B a b c x t = B * Real.sin (a * x 0 + b * x 1 + c * t) := by rfl

private lemma fderiv_phase_comp {g : ℝ → ℝ} {g' : ℝ} (A a b c t : ℝ) (x v : Plane)
    (hg : HasDerivAt g g' (a * x 0 + b * x 1 + c * t)) :
    fderiv ℝ (fun y : Plane ↦ A * g (a * y 0 + b * y 1 + c * t)) x v =
      A * g' * (a * v 0 + b * v 1) := by
  have hphase : HasFDerivAt (fun y : Plane ↦ a * y 0 + b * y 1 + c * t)
      (a • coordCLM 0 + b • coordCLM 1) x := by
    simpa using (((hasFDerivAt_coord 0 x).const_mul a).add
      ((hasFDerivAt_coord 1 x).const_mul b)).add_const (c * t)
  have hd := ((HasDerivAt.comp_hasFDerivAt x hg hphase).const_mul A).fderiv
  change fderiv ℝ (fun y : Plane ↦ A * (g ∘ fun z : Plane ↦ a * z 0 + b * z 1 + c * t) y) x v = _
  rw [hd]; simp only [smul_apply, add_apply, coordCLM_apply, smul_eq_mul]; ring

/-- Spatial $C^2$ regularity of `planarWavePsi` at every time $t \in \mathbb{R}$. -/
theorem contDiff_planarWavePsi (A a b c t : ℝ) :
    ContDiff ℝ 2 (fun x ↦ planarWavePsi A a b c x t) :=
  (Real.contDiff_cos.comp ((((contDiff_coord 0).const_smul a).add
    ((contDiff_coord 1).const_smul b)).add (contDiff_const (𝕜 := ℝ)))).const_smul A

/-- Spatial $C^2$ regularity of `planarWavePhi` at every time $t \in \mathbb{R}$. -/
theorem contDiff_planarWavePhi (B a b c t : ℝ) :
    ContDiff ℝ 2 (fun x ↦ planarWavePhi B a b c x t) :=
  (Real.contDiff_sin.comp ((((contDiff_coord 0).const_smul a).add
    ((contDiff_coord 1).const_smul b)).add (contDiff_const (𝕜 := ℝ)))).const_smul B

/-- First spatial partial derivative $\partial_x \psi$ of `planarWavePsi`. -/
theorem partialX_planarWavePsi (A a b c : ℝ) (x : Plane) (t : ℝ) :
    partialX (fun y ↦ planarWavePsi A a b c y t) x =
      -A * a * Real.sin (a * x 0 + b * x 1 + c * t) := by
  rw [partialX_apply]
  have h := fderiv_phase_comp A a b c t x e1Plane (Real.hasDerivAt_cos (a * x 0 + b * x 1 + c * t))
  simp only [e1Plane_zero, e1Plane_one] at h; exact h.trans (by ring)

/-- Second spatial partial derivative $\partial_y \psi$ of `planarWavePsi`. -/
theorem partialY_planarWavePsi (A a b c : ℝ) (x : Plane) (t : ℝ) :
    partialY (fun y ↦ planarWavePsi A a b c y t) x =
      -A * b * Real.sin (a * x 0 + b * x 1 + c * t) := by
  rw [partialY_apply]
  have h := fderiv_phase_comp A a b c t x e2Plane (Real.hasDerivAt_cos (a * x 0 + b * x 1 + c * t))
  simp only [e2Plane_zero, e2Plane_one] at h; exact h.trans (by ring)

/-- First spatial partial derivative $\partial_x \varphi$ of `planarWavePhi`. -/
theorem partialX_planarWavePhi (B a b c : ℝ) (x : Plane) (t : ℝ) :
    partialX (fun y ↦ planarWavePhi B a b c y t) x =
      B * a * Real.cos (a * x 0 + b * x 1 + c * t) := by
  rw [partialX_apply]
  have h := fderiv_phase_comp B a b c t x e1Plane (Real.hasDerivAt_sin (a * x 0 + b * x 1 + c * t))
  simp only [e1Plane_zero, e1Plane_one] at h; exact h.trans (by ring)

/-- Second spatial partial derivative $\partial_y \varphi$ of `planarWavePhi`. -/
theorem partialY_planarWavePhi (B a b c : ℝ) (x : Plane) (t : ℝ) :
    partialY (fun y ↦ planarWavePhi B a b c y t) x =
      B * b * Real.cos (a * x 0 + b * x 1 + c * t) := by
  rw [partialY_apply]
  have h := fderiv_phase_comp B a b c t x e2Plane (Real.hasDerivAt_sin (a * x 0 + b * x 1 + c * t))
  simp only [e2Plane_zero, e2Plane_one] at h; exact h.trans (by ring)

/-- Spatial Laplacian $\Delta \psi$ of `planarWavePsi`. -/
theorem laplacian_planarWavePsi (A a b c : ℝ) (x : Plane) (t : ℝ) :
    (Δ fun y ↦ planarWavePsi A a b c y t) x =
      -A * (a ^ 2 + b ^ 2) * Real.cos (a * x 0 + b * x 1 + c * t) := by
  have hx : partialX (fun y ↦ planarWavePsi A a b c y t) =
      fun y ↦ planarWavePhi (-A * a) a b c y t := funext fun y ↦ partialX_planarWavePsi A a b c y t
  have hy : partialY (fun y ↦ planarWavePsi A a b c y t) =
      fun y ↦ planarWavePhi (-A * b) a b c y t := funext fun y ↦ partialY_planarWavePsi A a b c y t
  rw [laplacian_eq_partialX_add_partialY (contDiff_planarWavePsi A a b c t) x, hx, hy,
    partialX_planarWavePhi, partialY_planarWavePhi]; ring

/-- Spatial Laplacian $\Delta \varphi$ of `planarWavePhi`. -/
theorem laplacian_planarWavePhi (B a b c : ℝ) (x : Plane) (t : ℝ) :
    (Δ fun y ↦ planarWavePhi B a b c y t) x =
      -B * (a ^ 2 + b ^ 2) * Real.sin (a * x 0 + b * x 1 + c * t) := by
  have hx : partialX (fun y ↦ planarWavePhi B a b c y t) =
      fun y ↦ planarWavePsi (B * a) a b c y t := funext fun y ↦ partialX_planarWavePhi B a b c y t
  have hy : partialY (fun y ↦ planarWavePhi B a b c y t) =
      fun y ↦ planarWavePsi (B * b) a b c y t := funext fun y ↦ partialY_planarWavePhi B a b c y t
  rw [laplacian_eq_partialX_add_partialY (contDiff_planarWavePhi B a b c t) x, hx, hy,
    partialX_planarWavePsi, partialY_planarWavePsi]; ring

private lemma hasDerivAt_planarWavePsi (A a b c : ℝ) (x : Plane) (t : ℝ) :
    HasDerivAt (planarWavePsi A a b c x) (-A * c * Real.sin (a * x 0 + b * x 1 + c * t)) t := by
  rw [planarWavePsi_def]
  have ht : HasDerivAt (fun s : ℝ ↦ a * x 0 + b * x 1 + c * s) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_add (a * x 0 + b * x 1)
  exact (ht.cos.const_mul A).congr_deriv (by ring)

private lemma hasDerivAt_planarWavePhi (B a b c : ℝ) (x : Plane) (t : ℝ) :
    HasDerivAt (planarWavePhi B a b c x) (B * c * Real.cos (a * x 0 + b * x 1 + c * t)) t := by
  rw [planarWavePhi_def]
  have ht : HasDerivAt (fun s : ℝ ↦ a * x 0 + b * x 1 + c * s) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_add (a * x 0 + b * x 1)
  exact (ht.sin.const_mul B).congr_deriv (by ring)

/-- Time derivative $\partial_t \psi$ of `planarWavePsi`. -/
theorem deriv_planarWavePsi (A a b c : ℝ) (x : Plane) (t : ℝ) :
    deriv (planarWavePsi A a b c x) t = -A * c * Real.sin (a * x 0 + b * x 1 + c * t) :=
  (hasDerivAt_planarWavePsi A a b c x t).deriv

/-- Time derivative $\partial_t \varphi$ of `planarWavePhi`. -/
theorem deriv_planarWavePhi (B a b c : ℝ) (x : Plane) (t : ℝ) :
    deriv (planarWavePhi B a b c x) t = B * c * Real.cos (a * x 0 + b * x 1 + c * t) :=
  (hasDerivAt_planarWavePhi B a b c x t).deriv

/-! ### Supercritical planar waves and subcritical non-existence for $\beta = 2$ -/

private lemma planarWave_isLinearInviscidSol_of_algebraic {ρm ρbar T A B a b c : ℝ}
    (h1 : A * (c - a * (saturation ρm ρbar - 2 * ρbar)) -
      B * (a ^ 2 + b ^ 2) * ρbar * saturation ρm ρbar ^ 2 = 0)
    (h2 : -A * (1 / saturation ρm ρbar) + B * (-c + saturation ρm ρbar * a) = 0) :
    IsLinearInviscidSol ρm ρbar T (fun x ↦ planarWavePsi A a b c x 0)
      (fun x ↦ planarWavePhi B a b c x T) (planarWavePsi A a b c)
      (planarWavePhi B a b c) where
  contDiff_ψ t _ := contDiff_planarWavePsi A a b c t
  contDiff_φ t _ := contDiff_planarWavePhi B a b c t
  diff_φ t _ := (contDiff_planarWavePhi B a b c t).differentiable (by norm_num)
  cont_t_ψ x := (Differentiable.continuous fun s ↦
    (hasDerivAt_planarWavePsi A a b c x s).differentiableAt).continuousOn
  cont_t_φ x := (Differentiable.continuous fun s ↦
    (hasDerivAt_planarWavePhi B a b c x s).differentiableAt).continuousOn
  diff_t_ψ x s _ := (hasDerivAt_planarWavePsi A a b c x s).differentiableAt
  diff_t_φ x s _ := (hasDerivAt_planarWavePhi B a b c x s).differentiableAt
  eq_ψ x s _ := by
    rw [deriv_planarWavePsi, partialX_planarWavePsi, laplacian_planarWavePhi]
    linear_combination -Real.sin (a * x 0 + b * x 1 + c * s) * h1
  eq_φ x s _ := by
    rw [deriv_planarWavePhi, partialX_planarWavePhi, planarWavePsi_apply]
    linear_combination -Real.cos (a * x 0 + b * x 1 + c * s) * h2
  init_ψ _ := by rfl
  term_φ _ := by rfl

private lemma eq_zero_of_mul_sin_eq_zero_on_Ioo {α c T : ℝ} (hT : 0 < T) (hc : c ≠ 0)
    (h : ∀ t ∈ Ioo 0 T, α * Real.sin (c * t) = 0) : α = 0 := by
  have ht0 : T / 2 ∈ Ioo 0 T := ⟨by positivity, by linarith⟩
  have hsin : α * Real.sin (c * (T / 2)) = 0 := h (T / 2) ht0
  have hev : (fun t ↦ α * Real.sin (c * t)) =ᶠ[𝓝 (T / 2)] fun _ ↦ (0 : ℝ) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht0) h
  have ht : HasDerivAt (fun t : ℝ ↦ c * t) c (T / 2) := by
    simpa using (hasDerivAt_id (T / 2)).const_mul c
  have hd : HasDerivAt (fun t ↦ α * Real.sin (c * t)) (α * c * Real.cos (c * (T / 2))) (T / 2) :=
    (ht.sin.const_mul α).congr_deriv (by ring)
  have hcos : α * c * Real.cos (c * (T / 2)) = 0 := by
    have h0 := hev.deriv_eq; rw [hd.deriv, deriv_const] at h0; exact h0
  have hsq : (α * c) ^ 2 = 0 := by
    calc (α * c) ^ 2 =
          (α * c) ^ 2 * (Real.sin (c * (T / 2)) ^ 2 + Real.cos (c * (T / 2)) ^ 2) := by
          rw [Real.sin_sq_add_cos_sq, mul_one]
      _ = c ^ 2 * (α * Real.sin (c * (T / 2))) ^ 2 + (α * c * Real.cos (c * (T / 2))) ^ 2 := by
          ring
      _ = 0 := by rw [hsin, hcos]; ring
  exact (mul_eq_zero.mp (sq_eq_zero_iff.mp hsq)).resolve_right hc

private lemma point_with_phase {a b : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0) (c t θ : ℝ) :
    ∃ x : Plane, a * x 0 + b * x 1 + c * t = θ := by
  refine ⟨((θ - c * t) / (a ^ 2 + b ^ 2)) • (a • e1Plane + b • e2Plane), ?_⟩
  simp only [PiLp.smul_apply, PiLp.add_apply, e1Plane_zero, e1Plane_one, e2Plane_zero,
    e2Plane_one, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  field_simp [hab]; ring

/-- In the supercritical regime $\rho_m / 2 < \bar{\rho} < \rho_m$ (which entails $0 < \bar{\rho}$)
for any horizon $T \in \mathbb{R}$, the linearized inviscid $\beta = 2$ system admits planar wave
solutions $(\psi, \varphi)$ with $(a, b) \neq (0, 0)$ and $A B \neq 0$. -/
theorem exists_planarWave_supercritical {ρm ρbar : ℝ} (hρbar_lt : ρbar < ρm)
    (hsuper : ρm / 2 < ρbar) (T : ℝ) :
    ∃ a b c A B : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ A * B ≠ 0 ∧
      IsLinearInviscidSol ρm ρbar T (fun x ↦ planarWavePsi A a b c x 0)
        (fun x ↦ planarWavePhi B a b c x T) (planarWavePsi A a b c) (planarWavePhi B a b c) := by
  have hρbar_pos : 0 < ρbar := by linarith
  set f0 := saturation ρm ρbar with hf0_eq
  have hf0_pos : 0 < f0 := by rw [hf0_eq, saturation_apply]; linarith
  have hdisc_pos : 0 < ρbar * (2 * ρbar - ρm) := mul_pos hρbar_pos (by linarith)
  set d := √(ρbar * (2 * ρbar - ρm))
  have hd_sq : d ^ 2 = ρbar * (2 * ρbar - ρm) := Real.sq_sqrt hdisc_pos.le
  have hd_lt : d < ρbar := by
    have hdiff : ρbar ^ 2 - d ^ 2 = ρbar * f0 := by rw [hd_sq, hf0_eq, saturation_apply]; ring
    nlinarith [mul_pos hρbar_pos hf0_pos, Real.sqrt_nonneg (ρbar * (2 * ρbar - ρm))]
  set c := f0 - ρbar + d
  set A := f0 * (ρbar - d)
  have hA_pos : 0 < A := mul_pos hf0_pos (sub_pos.mpr hd_lt)
  refine ⟨1, 0, c, A, 1, Or.inl one_ne_zero, by linarith,
    planarWave_isLinearInviscidSol_of_algebraic ?_ ?_⟩
  · rw [← hf0_eq]
    have hpoly : A * (c - 1 * (f0 - 2 * ρbar)) - 1 * (1 ^ 2 + 0 ^ 2) * ρbar * f0 ^ 2 =
        f0 * (ρbar ^ 2 - d ^ 2 - ρbar * f0) := by simp only [A, c]; ring
    rw [hpoly, hd_sq, hf0_eq, saturation_apply]; ring
  · rw [← hf0_eq]; have hf0_ne : f0 ≠ 0 := hf0_pos.ne'; simp only [A, c]; field_simp [hf0_ne]; ring

/-- In the subcritical regime $0 < \bar{\rho} < \rho_m / 2$ with $0 < T$, no planar wave pair
$(A \cos(a x_0 + b x_1 + c t), B \sin(a x_0 + b x_1 + c t))$ with $A B \neq 0$ solves the
linearized inviscid $\beta = 2$ system, for any $a, b, c \in \mathbb{R}$. -/
theorem not_exists_planarWave_subcritical {ρm ρbar T : ℝ} (hρbar_pos : 0 < ρbar)
    (hsub : ρbar < ρm / 2) (hT : 0 < T) :
    ¬ ∃ a b c A B : ℝ, A * B ≠ 0 ∧
      IsLinearInviscidSol ρm ρbar T (fun x ↦ planarWavePsi A a b c x 0)
        (fun x ↦ planarWavePhi B a b c x T) (planarWavePsi A a b c) (planarWavePhi B a b c) := by
  rintro ⟨a, b, c, A, B, hAB, hsol⟩
  have hA_ne : A ≠ 0 := left_ne_zero_of_mul hAB
  have hB_ne : B ≠ 0 := right_ne_zero_of_mul hAB
  set f0 := saturation ρm ρbar with hf0_eq
  have hf0_sub : 0 < f0 - ρbar := by rw [hf0_eq, saturation_apply]; linarith
  have hf0_pos : 0 < f0 := by linarith
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩
    by_cases hc : c = 0
    · subst hc
      have hφ := hsol.eq_φ 0 (T / 2) ⟨by positivity, by linarith⟩
      rw [deriv_planarWavePhi, partialX_planarWavePhi, planarWavePsi_apply, ← hf0_eq] at hφ
      simp only [zero_mul, mul_zero, add_zero, Real.cos_zero, mul_one] at hφ
      have hA0 : A / f0 = 0 := by
        simpa [div_eq_mul_inv, mul_comm] using (by linarith : 1 / f0 * A = 0)
      exact hA_ne ((div_eq_zero_iff.mp hA0).resolve_right hf0_pos.ne')
    · have hsin : ∀ t ∈ Ioo 0 T, (-A * c) * Real.sin (c * t) = 0 := fun t ht ↦ by
        have hψ := hsol.eq_ψ 0 t ht
        rw [deriv_planarWavePsi, partialX_planarWavePsi, laplacian_planarWavePhi] at hψ
        simpa using hψ
      rcases mul_eq_zero.mp (eq_zero_of_mul_sin_eq_zero_on_Ioo hT hc hsin) with hnegA | hc0
      · exact hA_ne (neg_eq_zero.mp hnegA)
      · exact hc hc0
  · have hab_pos : 0 < a ^ 2 + b ^ 2 := by rcases not_and_or.mp hab with ha | hb <;> positivity
    have ht0 : T / 2 ∈ Ioo 0 T := ⟨by positivity, by linarith⟩
    obtain ⟨x1, hx1⟩ := point_with_phase hab_pos.ne' c (T / 2) (Real.pi / 2)
    obtain ⟨x2, hx2⟩ := point_with_phase hab_pos.ne' c (T / 2) 0
    have heq1 : A * (c - a * (f0 - 2 * ρbar)) - B * (a ^ 2 + b ^ 2) * ρbar * f0 ^ 2 = 0 := by
      have hψ := hsol.eq_ψ x1 (T / 2) ht0
      rw [deriv_planarWavePsi, partialX_planarWavePsi, laplacian_planarWavePhi, hx1,
        Real.sin_pi_div_two, ← hf0_eq] at hψ; linarith
    have heq2 : A = B * f0 * (-c + f0 * a) := by
      have hφ := hsol.eq_φ x2 (T / 2) ht0
      rw [deriv_planarWavePhi, partialX_planarWavePhi, planarWavePsi_apply, hx2,
        Real.cos_zero, ← hf0_eq] at hφ
      have hlin : B * c = f0 * (B * a) - 1 / f0 * A := by linarith
      have hf0_ne : f0 ≠ 0 := hf0_pos.ne'; field_simp [hf0_ne] at hlin; linarith
    have hquad : B * f0 *
        ((c - a * (f0 - ρbar)) ^ 2 + a ^ 2 * ρbar * (f0 - ρbar) + b ^ 2 * ρbar * f0) = 0 := by
      linear_combination -heq1 + (c - a * (f0 - 2 * ρbar)) * heq2
    have hpos_sum :
        0 < (c - a * (f0 - ρbar)) ^ 2 + a ^ 2 * ρbar * (f0 - ρbar) + b ^ 2 * ρbar * f0 := by
      rcases not_and_or.mp hab with ha | hb
      · linarith [sq_nonneg (c - a * (f0 - ρbar)),
          (by positivity : 0 < a ^ 2 * ρbar * (f0 - ρbar)),
          (by positivity : 0 ≤ b ^ 2 * ρbar * f0)]
      · linarith [sq_nonneg (c - a * (f0 - ρbar)),
          (by positivity : 0 ≤ a ^ 2 * ρbar * (f0 - ρbar)),
          (by positivity : 0 < b ^ 2 * ρbar * f0)]
    exact hpos_sum.ne' ((mul_eq_zero.mp hquad).resolve_left (mul_ne_zero hB_ne hf0_pos.ne'))

/-! ### Planar waves and zero-frequency counterexample for $\beta = 0$ -/

private lemma planarWave_isLinearBetaZeroSol_of_algebraic {ρm ρbar T A B a b c : ℝ}
    (h1 : A * (c - saturation ρm ρbar * a) - B * (a ^ 2 + b ^ 2) * ρbar = 0)
    (h2 : B * (c - saturation ρm ρbar * a) - saturation ρm ρbar * A = 0) :
    IsLinearBetaZeroSol ρm ρbar T (fun x ↦ planarWavePsi A a b c x 0)
      (fun x ↦ planarWavePhi B a b c x T) (planarWavePsi A a b c)
      (planarWavePhi B a b c) where
  contDiff_ψ t _ := contDiff_planarWavePsi A a b c t
  contDiff_φ t _ := contDiff_planarWavePhi B a b c t
  diff_φ t _ := (contDiff_planarWavePhi B a b c t).differentiable (by norm_num)
  cont_t_ψ x := (Differentiable.continuous fun s ↦
    (hasDerivAt_planarWavePsi A a b c x s).differentiableAt).continuousOn
  cont_t_φ x := (Differentiable.continuous fun s ↦
    (hasDerivAt_planarWavePhi B a b c x s).differentiableAt).continuousOn
  diff_t_ψ x s _ := (hasDerivAt_planarWavePsi A a b c x s).differentiableAt
  diff_t_φ x s _ := (hasDerivAt_planarWavePhi B a b c x s).differentiableAt
  eq_ψ x s _ := by
    rw [deriv_planarWavePsi, partialX_planarWavePsi, laplacian_planarWavePhi]
    linear_combination -Real.sin (a * x 0 + b * x 1 + c * s) * h1
  eq_φ x s _ := by
    rw [deriv_planarWavePhi, partialX_planarWavePhi, planarWavePsi_apply]
    linear_combination Real.cos (a * x 0 + b * x 1 + c * s) * h2
  init_ψ _ := by rfl
  term_φ _ := by rfl

/-- For any $0 < \bar{\rho} < \rho_m$, horizon $T \in \mathbb{R}$, and non-zero spatial wavevector
$(a, b) \neq (0, 0)$, there exist $A, B, c \in \mathbb{R}$ with $A B \neq 0$ such that
$(A \cos(a x_0 + b x_1 + c t), B \sin(a x_0 + b x_1 + c t))$ solves `IsLinearBetaZeroSol`. -/
theorem exists_planarWave_betaZero {ρm ρbar a b : ℝ} (hρbar_pos : 0 < ρbar)
    (hρbar_lt : ρbar < ρm) (T : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ A B c : ℝ, A * B ≠ 0 ∧
      IsLinearBetaZeroSol ρm ρbar T (fun x ↦ planarWavePsi A a b c x 0)
        (fun x ↦ planarWavePhi B a b c x T) (planarWavePsi A a b c) (planarWavePhi B a b c) := by
  set f0 := saturation ρm ρbar with hf0_eq
  have hf0_pos : 0 < f0 := by rw [hf0_eq, saturation_apply]; linarith
  have hab_pos : 0 < a ^ 2 + b ^ 2 := by rcases hab with ha | hb <;> positivity
  have hrad_pos : 0 < (a ^ 2 + b ^ 2) * ρbar * f0 := by positivity
  set s := √((a ^ 2 + b ^ 2) * ρbar * f0)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hrad_pos
  have hs_sq : s ^ 2 = (a ^ 2 + b ^ 2) * ρbar * f0 := Real.sq_sqrt hrad_pos.le
  refine ⟨s, f0, f0 * a + s, (mul_pos hs_pos hf0_pos).ne',
    planarWave_isLinearBetaZeroSol_of_algebraic ?_ ?_⟩
  · rw [← hf0_eq]
    calc s * (f0 * a + s - f0 * a) - f0 * (a ^ 2 + b ^ 2) * ρbar
        = s ^ 2 - f0 * (a ^ 2 + b ^ 2) * ρbar := by ring
      _ = 0 := by rw [hs_sq]; ring
  · rw [← hf0_eq]; ring

/-- At zero spatial wavevector $(a, b) = (0, 0)$, for every $\bar{\rho} < \rho_m$ and $0 < T$
(in particular whenever $0 < \bar{\rho} < \rho_m$ and $0 < T$), there do not exist
$A, B, c \in \mathbb{R}$ with $A B \neq 0$ solving `IsLinearBetaZeroSol`. -/
theorem not_exists_planarWave_betaZero_zero_freq {ρm ρbar T : ℝ}
    (hρbar_lt : ρbar < ρm) (hT : 0 < T) :
    ¬ ∃ A B c : ℝ, A * B ≠ 0 ∧
      IsLinearBetaZeroSol ρm ρbar T (fun x ↦ planarWavePsi A 0 0 c x 0)
        (fun x ↦ planarWavePhi B 0 0 c x T) (planarWavePsi A 0 0 c) (planarWavePhi B 0 0 c) := by
  rintro ⟨A, B, c, hAB, hsol⟩
  have hA_ne : A ≠ 0 := left_ne_zero_of_mul hAB
  have hf0_pos : 0 < saturation ρm ρbar := by rw [saturation_apply]; linarith
  by_cases hc : c = 0
  · subst hc
    have hφ := hsol.eq_φ 0 (T / 2) ⟨by positivity, by linarith⟩
    rw [deriv_planarWavePhi, partialX_planarWavePhi, planarWavePsi_apply] at hφ
    simp only [zero_mul, mul_zero, add_zero, Real.cos_zero, mul_one, sub_zero] at hφ
    exact hA_ne ((mul_eq_zero.mp (by linarith : saturation ρm ρbar * A = 0)).resolve_left
      hf0_pos.ne')
  · have hsin : ∀ t ∈ Ioo 0 T, (-A * c) * Real.sin (c * t) = 0 := fun t ht ↦ by
      have hψ := hsol.eq_ψ 0 t ht
      rw [deriv_planarWavePsi, partialX_planarWavePsi, laplacian_planarWavePhi] at hψ
      simpa using hψ
    rcases mul_eq_zero.mp (eq_zero_of_mul_sin_eq_zero_on_Ioo hT hc hsin) with hnegA | hc0
    · exact hA_ne (neg_eq_zero.mp hnegA)
    · exact hc hc0

/-- Concrete counterexample witness satisfying all standing assumptions
($\rho_m = 2$, $\bar{\rho} = 1$, $T = 1$, so $0 < \bar{\rho} < \rho_m$ and $0 < T$) at
$(a, b) = (0, 0)$ where no planar wave solution with $A B \neq 0$ solves `IsLinearBetaZeroSol`. -/
theorem planarWave_betaZero_zero_freq_counterexample :
    ∃ ρm ρbar T : ℝ, 0 < ρbar ∧ ρbar < ρm ∧ 0 < T ∧
      ¬ ∃ A B c : ℝ, A * B ≠ 0 ∧
        IsLinearBetaZeroSol ρm ρbar T (fun x ↦ planarWavePsi A 0 0 c x 0)
          (fun x ↦ planarWavePhi B 0 0 c x T) (planarWavePsi A 0 0 c) (planarWavePhi B 0 0 c) :=
  ⟨2, 1, 1, by norm_num, by norm_num, by norm_num,
    not_exists_planarWave_betaZero_zero_freq (by norm_num) (by norm_num)⟩

end Papers.arxiv_2310_06449
