module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongqian Han, "Symplectic Representation
   and Turbulent Global Solutions of Incompressible Navier-Stokes Equations in $\R^3$",
   arXiv:2311.18308 (arXiv:2311.18308v1), https://arxiv.org/abs/2311.18308. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.BesselZero
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.PDE.ClassicalSolution
public import TauCeti.Analysis.PDE.Regularity.Classical
public import TauCeti.Analysis.PDE.Regularity.HigherOrder
public import TauCeti.Analysis.PDE.Regularity.Smooth
public import TauCeti.Analysis.PDE.Spectrum.Sequence
public import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import PaperLib.Analysis.SpecialFunctions.BesselZero
import Papers.arxiv_2311_18308.DiscBesselSobolev
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# 2D Disc Dirichlet Spectrum, $H^\infty(D_0)$ Regularity, and Bessel $J_0$ Ground-State Radiality

This module formalizes the two-dimensional disc Dirichlet eigenvalue problem
$-(\partial_1^2 + \partial_2^2) W = \xi^2 W$ in $D_0 = \{r < R_0\} \subset \mathbb{R}^2$,
$W|_{r = R_0} = 0$, together with global $H^2(D_0) \cap H^\infty(D_0)$ Sobolev regularity,
$O(2)$ orthogonal equivariance, simplicity-to-radiality transfer, canonical `Real.besselJ 0` and
`Real.besselJZero 1` ground-state eigenmodes, and the Picone identity proof that the ground-state
eigenvalue is $(j_{0,1} / R_0)^2$ and its eigenspace is simple and radial, in Section 3 of
Yongqian Han (`arXiv:2311.18308v1`).

## Main declarations

* `Papers.arxiv_2311_18308.discOpens`:
  open 2D disc $D_0 = \{x \in \mathbb{R}^2 \mid \|x\| < R_0\}$.
* `Papers.arxiv_2311_18308.exists_discDirichletSpectrum`: countable Dirichlet spectrum
  $0 < \xi_0 \le \xi_1 \le \cdots \to \infty$, Hilbert basis of $L^2(D_0)$, weak eigenstates in
  $H^1_0(D_0)$, smooth classical representatives in $C^\infty(D_0)$, and global
  $H^2(D_0) \cap H^\infty(D_0)$ ($W^{k,2}(D_0)$ for all $k \in \mathbb{N}$) Sobolev regularity.
* `Papers.arxiv_2311_18308.isDirichletEigenfunction_comp_linearIsometryEquiv`: invariance of
  Dirichlet eigenfunctions under orthogonal transformations $\rho \in O(2)$.
* `Papers.arxiv_2311_18308.isRadial_of_simple_eigenspace`: any eigenfunction belonging to an
  eigenspace of dimension $\le 1$ is radial on $D_0$.
* `Papers.arxiv_2311_18308.picone_pointwise`, `Papers.arxiv_2311_18308.picone_poincare_le`,
  `Papers.arxiv_2311_18308.groundState_eq_smul_besselMode2D`, and
  `Papers.arxiv_2311_18308.exists_discDirichletSpectrum_groundState_radial`: Picone's identity,
  simplicity of the ground-state eigenspace at $\xi_0 = j_{0,1} / R_0$ (`Real.besselJZero 1 / R₀`),
  global $H^2(D_0) \cap H^\infty(D_0)$ regularity, and radiality and nonvanishing of $W_0$ on
  $D_0$.

## Source correspondence

* Section 3 of `main.tex` (`arXiv:2311.18308v1`, lines 395–420):
  2D disc Dirichlet problem, countable spectrum, $O(2)$ equivariance,
  $H^2(D_0) \cap H^\infty(D_0)$ regularity and smoothness of eigenfunctions, and
  simplicity/radiality of the first eigenfunction.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2311_18308

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open TauCeti TauCeti.PDE
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### 1. The 2D Disc and Countable Dirichlet Spectrum -/
/-- The open two-dimensional disc `D₀ = {x ∈ ℝ² | ‖x‖ < R₀}` of radius `R₀`. -/
def discOpens (R₀ : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 R₀, Metric.isOpen_ball⟩
/-- Definitional unfolding of `discOpens`. -/
theorem discOpens_def (R₀ : ℝ) : discOpens R₀ = ⟨Metric.ball 0 R₀, Metric.isOpen_ball⟩ := rfl
/-- Coercion of `discOpens R₀` to a subset of `ℝ²` is `Metric.ball 0 R₀`. -/
@[simp, grind =] theorem discOpens_coe (R₀ : ℝ) :
    (discOpens R₀ : Set (EuclideanSpace ℝ (Fin 2))) = Metric.ball 0 R₀ := rfl
/-- Membership in `discOpens R₀` characterizes points of norm strictly less than `R₀`. -/
@[simp, grind =] theorem mem_discOpens_iff (R₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ discOpens R₀ ↔ ‖x‖ < R₀ := by simp [discOpens]
private theorem one_mul_norm_sq_le_dotProduct (ξ : EuclideanSpace ℝ (Fin 2)) :
    1 * ‖ξ‖ ^ 2 ≤ dotProduct ξ (Matrix.mulVec (1 : Matrix (Fin 2) (Fin 2) ℝ) ξ) := by
  rw [one_mul, Matrix.one_mulVec, EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Fin.sum_univ_two, sq]
private theorem exists_wkp_ae_eq_of_weakEigenfunction
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))} {κ : ℝ} {u : W1p volume Omega 2}
    (hu : ∀ v : W1p0 volume Omega 2, energyFormH1 (fun _ => 1) 0 0 u
      (v : W1p volume Omega 2) = κ * ⟪W1p.value u, W1p.value (v : W1p volume Omega 2)⟫_ℝ) :
    ∀ k : ℕ,
      (∀ V : Opens (EuclideanSpace ℝ (Fin 2)),
        IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin 2)))) →
        closure (V : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Omega → ∃ U : Wkp volume V 2 k,
          (Wkp.value k U : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict V] W1p.value u) ∧
      (∀ V : Opens (EuclideanSpace ℝ (Fin 2)),
        IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin 2)))) →
        closure (V : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Omega → ∃ U : Wkp volume V 2 (k + 1),
          (Wkp.value (k + 1) U : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict V]
            W1p.value u) := by
  have hu_int : ∀ v : W1p0 volume Omega 2, energyFormH1 (fun _ => 1) 0 0 u
      (v : W1p volume Omega 2) =
      ∫ x in Omega, (κ * W1p.value u x) * W1p.value (v : W1p volume Omega 2) x := fun v => by
    rw [hu v, W1p.inner_value_eq_setIntegral, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ => by ring)
  intro k; induction k with
  | zero =>
    refine ⟨fun V _ hVΩ => ?_, fun V _ hVΩ => ?_⟩
    · have hle : V ≤ Omega := SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)
      exact ⟨_, by rw [Wkp.value_zero]; exact W1p.value_restrictL_ae hle u⟩
    · have hle : V ≤ Omega := SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)
      let U : Wkp volume V 2 1 := W1p.restrictL hle u
      exact ⟨U, by rw [Wkp.value_one U]; exact W1p.value_restrictL_ae hle u⟩
  | succ k ih =>
    refine ⟨ih.2, fun V hVc hVΩ => ?_⟩
    obtain ⟨W₀, hW₀, hVW₀, hWΩ₀, hWc⟩ :=
      exists_open_between_and_isCompact_closure hVc Omega.isOpen hVΩ
    let W : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨W₀, hW₀⟩
    have hWΩ : W ≤ Omega := SetLike.coe_subset_coe.mp (subset_closure.trans hWΩ₀)
    have hVW : V ≤ W := SetLike.coe_subset_coe.mp (subset_closure.trans hVW₀)
    obtain ⟨Uk, hUk⟩ := ih.1 W hWc hWΩ₀
    obtain ⟨Z, hZ⟩ := UniformlyEllipticOn.exists_value_eq_value_restrictL zero_lt_one
      one_mul_norm_sq_le_dotProduct (b := 0) (c := 0) contDiffOn_const contDiffOn_const k
      (fun v => by
        rw [energyFormH1_restrictL_eq_setIntegral hWΩ hu_int v]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul κ (Wkp.value k Uk), hUk] with x hx1 hx2
        rw [Wkp.value_smul, hx1, Pi.smul_apply, smul_eq_mul, hx2]) hVc hVW₀
    exact ⟨Z, hZ ▸ (W1p.value_restrictL_ae hVW _).trans (ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.mpr hVW) (W1p.value_restrictL_ae hWΩ u))⟩
private theorem exists_contDiffOn_laplacian_eig
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))} {κ : ℝ} {u : W1p volume Omega 2}
    (hu : ∀ v : W1p0 volume Omega 2, energyFormH1 (fun _ => 1) 0 0 u
      (v : W1p volume Omega 2) = κ * ⟪W1p.value u, W1p.value (v : W1p volume Omega 2)⟫_ℝ) :
    ∃ W : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiffOn ℝ ∞ W Omega ∧
      W1p.value u =ᵐ[volume.restrict Omega] W ∧ ∀ x ∈ Omega, -Δ W x = κ * W x := by
  have hwkp := exists_wkp_ae_eq_of_weakEigenfunction hu
  have hf : ∀ x ∈ Omega, ∃ V : Opens (EuclideanSpace ℝ (Fin 2)), x ∈ V ∧
      ∀ k, ∃ F : Wkp volume V 2 k,
        (Wkp.value k F : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict V]
          (fun y => κ * W1p.value u y) := fun x hx => by
    obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Omega.isOpen.mem_nhds hx)
    let V : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball x r, Metric.isOpen_ball⟩
    have hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin 2)))) :=
      (isCompact_closedBall x r).of_isClosed_subset isClosed_closure
        Metric.closure_ball_subset_closedBall
    refine ⟨V, Metric.mem_ball_self hr, fun k => ?_⟩
    obtain ⟨Uk, hUk⟩ := (hwkp k).1 V hVc (Metric.closure_ball_subset_closedBall.trans hrΩ)
    refine ⟨κ • Uk, ?_⟩; filter_upwards [Lp.coeFn_smul κ (Wkp.value k Uk), hUk] with y hy1 hy2
    rw [Wkp.value_smul, hy1, Pi.smul_apply, smul_eq_mul, hy2]
  obtain ⟨W, hW, huW⟩ := UniformlyEllipticOn.exists_contDiffOn_ae_eq zero_lt_one
    one_mul_norm_sq_le_dotProduct (b := 0) (c := 0) contDiffOn_const contDiffOn_const hf
    (fun v => by
      rw [hu v, W1p.inner_value_eq_setIntegral, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ => by ring))
  have hW2 : ContDiffOn ℝ 2 W Omega := hW.of_le (WithTop.coe_le_coe.mpr le_top)
  have hpoint := divMatrixGradient_eq_neg_of_forall_energyFormH1_eq (A := 1)
    hW2 ((continuousOn_const (c := κ)).mul hW.continuousOn) huW fun φ => by
      rw [hu ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩, W1p.inner_value_eq_setIntegral,
        ← integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [huW, W1p.value_ofTestFunctionₗ_ae (p := 2) φ] with x hx1 hx2
      rw [hx1, hx2]; change κ * (W x * φ x) = (κ * W x) * φ x; ring
  refine ⟨W, hW, huW, fun x hx => ?_⟩
  have hdiff2 := ((hW2.fderiv_of_isOpen Omega.isOpen (by norm_num)).differentiableOn
    one_ne_zero).differentiableAt (Omega.isOpen.mem_nhds hx)
  have hΔ : Δ W x = divMatrixGradient (fun _ => 1) W x := by
    rw [divMatrixGradient_eq_sum_fderiv_fderiv_apply hW2 hx,
      laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hdiff2]
    simp [Matrix.one_apply]
  rw [hΔ, hpoint x hx]; change -(-(κ * W x)) = κ * W x; ring
private theorem exists_wkp_discOpens {R₀ ξ : ℝ} (hR₀ : 0 < R₀) (hξ : 0 < ξ)
    (u : W1p0 volume (discOpens R₀) 2) {W : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hW : ContDiffOn ℝ ∞ W (discOpens R₀))
    (huW : W1p.value (u : W1p volume (discOpens R₀) 2) =ᵐ[volume.restrict (discOpens R₀)] W)
    (heig : ∀ v : W1p0 volume (discOpens R₀) 2,
      energyFormH1 (fun _ => 1) 0 0 (u : W1p volume (discOpens R₀) 2)
        (v : W1p volume (discOpens R₀) 2) =
        ξ ^ 2 * ⟪W1p.value (u : W1p volume (discOpens R₀) 2),
          W1p.value (v : W1p volume (discOpens R₀) 2)⟫_ℝ)
    (hΔ : ∀ x ∈ discOpens R₀, -Δ W x = ξ ^ 2 * W x) (k : ℕ) :
    ∃ U : Wkp volume (discOpens R₀) 2 k,
      (Wkp.value k U : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (discOpens R₀)] W :=
  exists_wkp_value_ae_eq_of_discDirichletEigenfunction hR₀ hξ u hW huW heig hΔ k
private theorem exists_discDirichletSpectrum_base {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ (b : HilbertBasis ℕ ℝ
        (Lp ℝ 2 (volume.restrict (discOpens R₀ : Set (EuclideanSpace ℝ (Fin 2))))))
      (xi : ℕ → ℝ) (u : ℕ → W1p0 volume (discOpens R₀) 2) (W : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ),
      0 < xi 0 ∧ Monotone xi ∧ Tendsto xi atTop atTop ∧
      IsGreatest {C : ℝ | ∀ v : W1p0 volume (discOpens R₀) 2,
          C * ‖W1p.value (v : W1p volume (discOpens R₀) 2)‖ ^ 2 ≤
            energyFormH1 (fun _ => 1) 0 0
              (v : W1p volume (discOpens R₀) 2) (v : W1p volume (discOpens R₀) 2)} ((xi 0) ^ 2) ∧
      (∀ j, W1p.value (u j : W1p volume (discOpens R₀) 2) = b j) ∧
      (∀ (j : ℕ) (v : W1p0 volume (discOpens R₀) 2),
        energyFormH1 (fun _ => 1) 0 0 (u j : W1p volume (discOpens R₀) 2)
          (v : W1p volume (discOpens R₀) 2) =
          (xi j) ^ 2 * ⟪W1p.value (u j : W1p volume (discOpens R₀) 2),
            W1p.value (v : W1p volume (discOpens R₀) 2)⟫_ℝ) ∧
      (∀ j, ContDiffOn ℝ ∞ (W j) (discOpens R₀)) ∧
      (∀ j, W1p.value (u j : W1p volume (discOpens R₀) 2) =ᵐ[volume.restrict (discOpens R₀)] W j) ∧
      (∀ j, ∀ x ∈ discOpens R₀, -Δ (W j) x = (xi j) ^ 2 * W j x) ∧
      ∀ kappa' : ℝ, IsDirichletEigenvalue volume (discOpens R₀) (fun _ => 1) 0 0 kappa' ↔
        ∃ j, (xi j) ^ 2 = kappa' := by
  refine (@exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_monotone 1 (discOpens R₀)
    Metric.isBounded_ball ⟨0, by simp [hR₀]⟩).elim fun b h =>
    h.elim fun kappa h => h.elim fun u h => ?_
  let xi : ℕ → ℝ := fun j => √(kappa j)
  have hxi_sq : ∀ j, (xi j) ^ 2 = kappa j := fun j =>
    Real.sq_sqrt (lt_of_lt_of_le h.1 (h.2.1 (Nat.zero_le j))).le
  have htend_xi : Tendsto xi atTop atTop := Filter.tendsto_atTop_atTop.2 fun M =>
    let ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.1 h.2.2.1 (M ^ 2)
    ⟨N, fun n hn => Real.le_sqrt_of_sq_le (hN n hn)⟩
  choose W hW_smooth hW_ae hW_pde using fun j =>
    hxi_sq j ▸ exists_contDiffOn_laplacian_eig (h.2.2.2.2.2.1 j)
  exact ⟨b, xi, u, W, Real.sqrt_pos.2 h.1, fun _ _ hij => Real.sqrt_le_sqrt (h.2.1 hij),
    htend_xi, by simpa only [hxi_sq 0] using h.2.2.2.1, h.2.2.2.2.1,
    fun j v => hxi_sq j ▸ h.2.2.2.2.2.1 j v, hW_smooth, hW_ae, hW_pde, fun kappa' =>
      (h.2.2.2.2.2.2 kappa').trans (exists_congr fun j => by rw [hxi_sq j])⟩
/-- **Countable Dirichlet spectrum on the 2D disc `D₀ = {r < R₀}`.** For every `R₀ > 0`, the
Dirichlet Laplacian `-Δ` on `discOpens R₀` admits an orthonormal eigenbasis `b` of `L²(D₀)`
associated with an increasing sequence `0 < xi 0 ≤ xi 1 ≤ ⋯ → ∞`, weak eigenstates
`u j ∈ H¹₀(D₀)`, and smooth classical representatives `W j ∈ C^∞(D₀) ∩ H^∞(D₀)` satisfying
`-Δ (W j) = (xi j)² W j` pointwise in `D₀`, where `(xi 0)²` is the optimal Poincaré constant on
`H¹₀(D₀)` and `{(xi j)²}` exhausts the Dirichlet spectrum. -/
theorem exists_discDirichletSpectrum {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ (b : HilbertBasis ℕ ℝ
        (Lp ℝ 2 (volume.restrict (discOpens R₀ : Set (EuclideanSpace ℝ (Fin 2))))))
      (xi : ℕ → ℝ) (u : ℕ → W1p0 volume (discOpens R₀) 2) (W : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ),
      0 < xi 0 ∧ Monotone xi ∧ Tendsto xi atTop atTop ∧
      IsGreatest {C : ℝ | ∀ v : W1p0 volume (discOpens R₀) 2,
          C * ‖W1p.value (v : W1p volume (discOpens R₀) 2)‖ ^ 2 ≤
            energyFormH1 (fun _ => 1) 0 0
              (v : W1p volume (discOpens R₀) 2) (v : W1p volume (discOpens R₀) 2)} ((xi 0) ^ 2) ∧
      (∀ j, W1p.value (u j : W1p volume (discOpens R₀) 2) = b j) ∧
      (∀ (j : ℕ) (v : W1p0 volume (discOpens R₀) 2),
        energyFormH1 (fun _ => 1) 0 0 (u j : W1p volume (discOpens R₀) 2)
          (v : W1p volume (discOpens R₀) 2) =
          (xi j) ^ 2 * ⟪W1p.value (u j : W1p volume (discOpens R₀) 2),
            W1p.value (v : W1p volume (discOpens R₀) 2)⟫_ℝ) ∧
      (∀ j, ContDiffOn ℝ ∞ (W j) (discOpens R₀)) ∧
      (∀ j, W1p.value (u j : W1p volume (discOpens R₀) 2) =ᵐ[volume.restrict (discOpens R₀)] W j) ∧
      (∀ j, ∀ x ∈ discOpens R₀, -Δ (W j) x = (xi j) ^ 2 * W j x) ∧
      (∀ (j k : ℕ), ∃ U : Wkp volume (discOpens R₀) 2 k,
        (Wkp.value k U : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (discOpens R₀)] W j) ∧
      ∀ kappa' : ℝ, IsDirichletEigenvalue volume (discOpens R₀) (fun _ => 1) 0 0 kappa' ↔
        ∃ j, (xi j) ^ 2 = kappa' := by
  refine (exists_discDirichletSpectrum_base hR₀).elim fun b h =>
    h.elim fun xi h => h.elim fun u h => h.elim fun W h => ?_
  exact ⟨b, xi, u, W, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    fun j k => exists_wkp_discOpens hR₀ (lt_of_lt_of_le h.1 (h.2.1 (Nat.zero_le j))) (u j)
      (h.2.2.2.2.2.2.1 j) (h.2.2.2.2.2.2.2.1 j) (h.2.2.2.2.2.1 j) (h.2.2.2.2.2.2.2.2.1 j) k,
    h.2.2.2.2.2.2.2.2.2⟩

/-! ### 2. O(2) Orthogonal Equivariance and Simplicity Implies Radiality -/
private theorem preimage_linearIsometryEquiv_discOpens (R₀ : ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    (discOpens R₀ : Set (EuclideanSpace ℝ (Fin 2))) =
      ρ.toAffineIsometryEquiv ⁻¹' (discOpens R₀ : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext x; simp [discOpens]
private def compW1p0 (R₀ : ℝ) (ρ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (u : W1p0 volume (discOpens R₀) 2) : W1p0 volume (discOpens R₀) 2 :=
  ⟨W1p.compAffineIsometryEquivL ρ.toAffineIsometryEquiv
    (preimage_linearIsometryEquiv_discOpens R₀ ρ) (u : W1p volume (discOpens R₀) 2),
    W1p.compAffineIsometryEquivL_mem_w1p0Submodule ρ.toAffineIsometryEquiv
      (preimage_linearIsometryEquiv_discOpens R₀ ρ) u.2⟩
private theorem compW1p0_symm_comp (R₀ : ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (u : W1p0 volume (discOpens R₀) 2) : compW1p0 R₀ ρ.symm (compW1p0 R₀ ρ u) = u :=
  Subtype.ext (W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL ρ.toAffineIsometryEquiv
    (preimage_linearIsometryEquiv_discOpens R₀ ρ)
    (preimage_linearIsometryEquiv_discOpens R₀ ρ.symm) (u : W1p volume (discOpens R₀) 2))
private theorem compW1p0_comp_symm (R₀ : ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (u : W1p0 volume (discOpens R₀) 2) : compW1p0 R₀ ρ (compW1p0 R₀ ρ.symm u) = u := by
  simpa only [LinearIsometryEquiv.symm_symm] using compW1p0_symm_comp R₀ ρ.symm u
private theorem setIntegral_comp_linearIsometryEquiv {R₀ : ℝ}
    (ρ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ x in discOpens R₀, f (ρ x) = ∫ y in discOpens R₀, f y := by
  have hpre : (discOpens R₀ : Set (EuclideanSpace ℝ (Fin 2))) =
      ρ ⁻¹' (discOpens R₀ : Set (EuclideanSpace ℝ (Fin 2))) := by ext x; simp [discOpens]
  simpa only [← hpre] using ρ.measurePreserving.setIntegral_preimage_emb
    ρ.toHomeomorph.measurableEmbedding f (discOpens R₀ : Set (EuclideanSpace ℝ (Fin 2)))
private theorem dotProduct_ofLp_eq_inner (a b : EuclideanSpace ℝ (Fin 2)) :
    a.ofLp ⬝ᵥ b.ofLp = ⟪b, a⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
private theorem energyFormH1_compAffineIsometryEquivL (R₀ : ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (u₁ u₂ : W1p volume (discOpens R₀) 2) :
    energyFormH1 (fun _ => 1) 0 0
      (W1p.compAffineIsometryEquivL ρ.toAffineIsometryEquiv
        (preimage_linearIsometryEquiv_discOpens R₀ ρ) u₁)
      (W1p.compAffineIsometryEquivL ρ.toAffineIsometryEquiv
        (preimage_linearIsometryEquiv_discOpens R₀ ρ) u₂) =
      energyFormH1 (fun _ => 1) 0 0 u₁ u₂ := by
  rw [energyFormH1_zero_zero_eq_setIntegral, energyFormH1_zero_zero_eq_setIntegral]
  refine (integral_congr_ae ?_).trans (setIntegral_comp_linearIsometryEquiv ρ
    (fun y => matrixBilinearForm 1 (W1p.gradient u₂ y) (W1p.gradient u₁ y)))
  filter_upwards [W1p.gradient_compAffineIsometryEquivL_ae ρ.toAffineIsometryEquiv
      (preimage_linearIsometryEquiv_discOpens R₀ ρ) u₁,
    W1p.gradient_compAffineIsometryEquivL_ae ρ.toAffineIsometryEquiv
      (preimage_linearIsometryEquiv_discOpens R₀ ρ) u₂] with x hx1 hx2
  rw [hx1, hx2]; simp only [matrixBilinearForm_apply, Matrix.one_mulVec]
  rw [dotProduct_ofLp_eq_inner, dotProduct_ofLp_eq_inner]
  exact ρ.toAffineIsometryEquiv.linearIsometryEquiv.symm.inner_map_map _ _
private theorem inner_compAffineIsometryEquivL (R₀ : ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (u v : W1p volume (discOpens R₀) 2) :
    ⟪W1p.value u, W1p.value (W1p.compAffineIsometryEquivL (U := discOpens R₀)
        ρ.symm.toAffineIsometryEquiv (preimage_linearIsometryEquiv_discOpens R₀ ρ.symm) v)⟫_ℝ =
      ⟪W1p.value (W1p.compAffineIsometryEquivL (U := discOpens R₀) ρ.toAffineIsometryEquiv
        (preimage_linearIsometryEquiv_discOpens R₀ ρ) u), W1p.value v⟫_ℝ := by
  simp_rw [L2.inner_def, RCLike.inner_apply, conj_trivial]
  let cu := W1p.compAffineIsometryEquivL (U := discOpens R₀) ρ.toAffineIsometryEquiv
    (preimage_linearIsometryEquiv_discOpens R₀ ρ) u
  let cv := W1p.compAffineIsometryEquivL (U := discOpens R₀) ρ.symm.toAffineIsometryEquiv
    (preimage_linearIsometryEquiv_discOpens R₀ ρ.symm) v
  have hae1 : (W1p.value cu : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (discOpens R₀)]
      fun x => W1p.value u (ρ x) := W1p.value_compAffineIsometryEquivL_ae _ _ u
  have hae2 : (W1p.value cv : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (discOpens R₀)]
      fun x => W1p.value v (ρ.symm x) := W1p.value_compAffineIsometryEquivL_ae _ _ v
  calc ∫ x in discOpens R₀, W1p.value cv x * W1p.value u x
      = ∫ y in discOpens R₀, W1p.value v (ρ.symm y) * W1p.value u y :=
        integral_congr_ae (hae2.mono fun x hx => by dsimp only; rw [hx])
    _ = ∫ x in discOpens R₀, W1p.value v (ρ (ρ.symm x)) * W1p.value u (ρ x) := by
        simpa [ρ.apply_symm_apply] using (setIntegral_comp_linearIsometryEquiv ρ
          (fun y => W1p.value v (ρ.symm y) * W1p.value u y)).symm
    _ = ∫ x in discOpens R₀, W1p.value v x * W1p.value cu x :=
        integral_congr_ae (hae1.mono fun x hx => by dsimp only; rw [hx, ρ.apply_symm_apply])
/-- **Orthogonal equivariance of Dirichlet eigenfunctions on `D₀`.** If `ρ ∈ O(2)` is a linear
isometry of `ℝ²` and `(u, W)` is a weak/classical Dirichlet eigenfunction of `-Δ` on `discOpens R₀`
with eigenvalue `κ`, then `W ∘ ρ` (paired with `u ∘ ρ ∈ H¹₀(D₀)`) is also a Dirichlet
eigenfunction on `discOpens R₀` with eigenvalue `κ`. -/
theorem isDirichletEigenfunction_comp_linearIsometryEquiv {R₀ : ℝ}
    (ρ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    {κ : ℝ} {u : W1p0 volume (discOpens R₀) 2} {W : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hW : ContDiffOn ℝ ∞ W (discOpens R₀))
    (huW : W1p.value (u : W1p volume (discOpens R₀) 2) =ᵐ[volume.restrict (discOpens R₀)] W)
    (heig : ∀ v : W1p0 volume (discOpens R₀) 2,
      energyFormH1 (fun _ => 1) 0 0 (u : W1p volume (discOpens R₀) 2)
        (v : W1p volume (discOpens R₀) 2) =
        κ * ⟪W1p.value (u : W1p volume (discOpens R₀) 2),
          W1p.value (v : W1p volume (discOpens R₀) 2)⟫_ℝ) :
    ∃ uρ : W1p0 volume (discOpens R₀) 2,
      (u ≠ 0 → uρ ≠ 0) ∧ ContDiffOn ℝ ∞ (W ∘ ρ) (discOpens R₀) ∧
      W1p.value (uρ : W1p volume (discOpens R₀) 2) =ᵐ[volume.restrict (discOpens R₀)] W ∘ ρ ∧
      (∀ v : W1p0 volume (discOpens R₀) 2,
        energyFormH1 (fun _ => 1) 0 0 (uρ : W1p volume (discOpens R₀) 2)
          (v : W1p volume (discOpens R₀) 2) =
          κ * ⟪W1p.value (uρ : W1p volume (discOpens R₀) 2),
            W1p.value (v : W1p volume (discOpens R₀) 2)⟫_ℝ) ∧
      ((∀ y ∈ discOpens R₀, -Δ W y = κ * W y) →
        ∀ x ∈ discOpens R₀, -Δ (W ∘ ρ) x = κ * (W ∘ ρ) x) := by
  let uρ := compW1p0 R₀ ρ u
  have hmp : MeasurePreserving ρ (volume.restrict (discOpens R₀ : Set (EuclideanSpace ℝ (Fin 2))))
      (volume.restrict (discOpens R₀ : Set (EuclideanSpace ℝ (Fin 2)))) := by
    have hpre : (discOpens R₀ : Set (EuclideanSpace ℝ (Fin 2))) =
        ρ ⁻¹' (discOpens R₀ : Set (EuclideanSpace ℝ (Fin 2))) := by ext x; simp [discOpens]
    conv_lhs => rw [hpre]
    exact ρ.measurePreserving.restrict_preimage (discOpens R₀).isOpen.measurableSet
  refine ⟨uρ, fun hu hzero => hu ((compW1p0_symm_comp R₀ ρ u).symm.trans
      ((congrArg (compW1p0 R₀ ρ.symm) hzero).trans (Subtype.ext (map_zero _)))),
    hW.comp ρ.contDiff.contDiffOn fun x hx => by simpa using hx,
    (W1p.value_compAffineIsometryEquivL_ae ρ.toAffineIsometryEquiv
      (preimage_linearIsometryEquiv_discOpens R₀ ρ) _).trans (hmp.quasiMeasurePreserving.ae huW),
    fun v => ?_, fun hΔ x hx => ?_⟩
  · have hv' : (v : W1p volume (discOpens R₀) 2) = W1p.compAffineIsometryEquivL
        ρ.toAffineIsometryEquiv (preimage_linearIsometryEquiv_discOpens R₀ ρ)
        (compW1p0 R₀ ρ.symm v : W1p volume (discOpens R₀) 2) :=
      congrArg Subtype.val (compW1p0_comp_symm R₀ ρ v).symm
    have hE := energyFormH1_compAffineIsometryEquivL R₀ ρ
      (u : W1p volume (discOpens R₀) 2) (compW1p0 R₀ ρ.symm v : W1p volume (discOpens R₀) 2)
    rw [← hv'] at hE
    change energyFormH1 (fun _ => 1) 0 0
      (W1p.compAffineIsometryEquivL ρ.toAffineIsometryEquiv
        (preimage_linearIsometryEquiv_discOpens R₀ ρ) (u : W1p volume (discOpens R₀) 2))
      (v : W1p volume (discOpens R₀) 2) = _
    rw [hE, heig (compW1p0 R₀ ρ.symm v)]
    exact congrArg (κ * ·) (inner_compAffineIsometryEquivL R₀ ρ _ _)
  · rw [laplacian_comp_linearIsometryEquiv_right ρ W, Function.comp_apply]
    exact hΔ (ρ x) (by simpa using hx)
private def reflectionIso (v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  have hvv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hinv : ∀ x : EuclideanSpace ℝ (Fin 2),
      (x - (2 * ⟪x, v⟫_ℝ) • v) - (2 * ⟪x - (2 * ⟪x, v⟫_ℝ) • v, v⟫_ℝ) • v = x := fun x => by
    rw [inner_sub_left, inner_smul_left, conj_trivial, hvv,
      show ⟪x, v⟫_ℝ - 2 * ⟪x, v⟫_ℝ * 1 = -⟪x, v⟫_ℝ by ring,
      mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]
  { toFun := fun x => x - (2 * ⟪x, v⟫_ℝ) • v, invFun := fun x => x - (2 * ⟪x, v⟫_ℝ) • v
    left_inv := hinv, right_inv := hinv
    map_add' := fun x y => by rw [inner_add_left, mul_add, add_smul]; abel
    map_smul' := fun c x => by
      rw [inner_smul_left, conj_trivial, RingHom.id_apply, smul_sub, smul_smul]
      exact congrArg (fun a => c • x - a • v) (by ring)
    norm_map' := fun x => by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
      change ⟪x - (2 * ⟪x, v⟫_ℝ) • v, x - (2 * ⟪x, v⟫_ℝ) • v⟫_ℝ = ⟪x, x⟫_ℝ
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, conj_trivial, hvv, real_inner_comm v x]; ring }
private theorem reflectionIso_map_eq_of_norm_eq {x y : EuclideanSpace ℝ (Fin 2)}
    (hxy : ‖x‖ = ‖y‖) (hne : x ≠ y) :
    ∃ (v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ = 1), reflectionIso v hv x = y := by
  have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  let v : EuclideanSpace ℝ (Fin 2) := ‖x - y‖⁻¹ • (x - y)
  refine ⟨v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_pos.ne'], ?_⟩
  have hinner : 2 * ⟪x, x - y⟫_ℝ = ‖x - y‖ ^ 2 := by
    have h1 := norm_sub_sq_real x y; rw [inner_sub_right, real_inner_self_eq_norm_sq]
    linarith [congrArg (· ^ 2) hxy]
  change x - (2 * ⟪x, v⟫_ℝ) • v = y; simp only [v, inner_smul_right, smul_smul]
  rw [show 2 * (‖x - y‖⁻¹ * ⟪x, x - y⟫_ℝ) * ‖x - y‖⁻¹ =
    (2 * ⟪x, x - y⟫_ℝ) * (‖x - y‖ ^ 2)⁻¹ by ring,
    hinner, mul_inv_cancel₀ (pow_ne_zero 2 hnorm_pos.ne'), one_smul, sub_sub_cancel]
private theorem exists_orth_unit_vec (v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ = 1) :
    ∃ w : EuclideanSpace ℝ (Fin 2), ‖w‖ = 1 ∧ ⟪w, v⟫_ℝ = 0 := by
  let w : EuclideanSpace ℝ (Fin 2) := !₂[-v 1, v 0]
  refine ⟨w, ?_, ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg w) zero_le_one, one_pow]
    have hv2 : ‖v‖ ^ 2 = 1 := by rw [hv, one_pow]
    simp only [w, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hv2 ⊢; linarith
  · simp only [w, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
private theorem value_zero_ae_eq (R₀ : ℝ) :
    (W1p.value ((0 : W1p0 volume (discOpens R₀) 2) : W1p volume (discOpens R₀) 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (discOpens R₀)]
      (0 : EuclideanSpace ℝ (Fin 2) → ℝ) := by
  rw [← W1p0.valueL_apply, map_zero]
  exact Lp.coeFn_zero ℝ 2 (volume.restrict (discOpens R₀ : Set (EuclideanSpace ℝ (Fin 2))))
private theorem eq_zero_of_value_ae_eq_zero {R₀ : ℝ} {u : W1p0 volume (discOpens R₀) 2}
    {W : EuclideanSpace ℝ (Fin 2) → ℝ}
    (huW : W1p.value (u : W1p volume (discOpens R₀) 2) =ᵐ[volume.restrict (discOpens R₀)] W)
    (hW0 : ∀ x ∈ discOpens R₀, W x = 0) : u = 0 := by
  ext1; refine W1p.ext_value (Lp.ext ?_)
  have hW_ae : W =ᵐ[volume.restrict (discOpens R₀)] (0 : EuclideanSpace ℝ (Fin 2) → ℝ) :=
    (ae_restrict_iff' (discOpens R₀).isOpen.measurableSet).2 (ae_of_all _ hW0)
  exact huW.trans (hW_ae.trans (value_zero_ae_eq R₀).symm)
/-- **Simplicity implies radiality on `D₀`.** If the Dirichlet eigenspace of `-Δ` on `discOpens R₀`
at eigenvalue `κ` has dimension at most `1`, then any smooth Dirichlet eigenfunction `W` for `κ`
is radially symmetric on `discOpens R₀`. -/
theorem isRadial_of_simple_eigenspace {R₀ : ℝ} {κ : ℝ}
    {u : W1p0 volume (discOpens R₀) 2} {W : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hW : ContDiffOn ℝ ∞ W (discOpens R₀))
    (huW : W1p.value (u : W1p volume (discOpens R₀) 2) =ᵐ[volume.restrict (discOpens R₀)] W)
    (heig : ∀ v : W1p0 volume (discOpens R₀) 2,
      energyFormH1 (fun _ => 1) 0 0 (u : W1p volume (discOpens R₀) 2)
        (v : W1p volume (discOpens R₀) 2) =
        κ * ⟪W1p.value (u : W1p volume (discOpens R₀) 2),
          W1p.value (v : W1p volume (discOpens R₀) 2)⟫_ℝ)
    (hsimple : ∀ u₁ u₂ : W1p0 volume (discOpens R₀) 2, u₁ ≠ 0 →
      (∀ v : W1p0 volume (discOpens R₀) 2,
        energyFormH1 (fun _ => 1) 0 0 (u₁ : W1p volume (discOpens R₀) 2)
          (v : W1p volume (discOpens R₀) 2) =
          κ * ⟪W1p.value (u₁ : W1p volume (discOpens R₀) 2),
            W1p.value (v : W1p volume (discOpens R₀) 2)⟫_ℝ) →
      (∀ v : W1p0 volume (discOpens R₀) 2,
        energyFormH1 (fun _ => 1) 0 0 (u₂ : W1p volume (discOpens R₀) 2)
          (v : W1p volume (discOpens R₀) 2) =
          κ * ⟪W1p.value (u₂ : W1p volume (discOpens R₀) 2),
            W1p.value (v : W1p volume (discOpens R₀) 2)⟫_ℝ) →
      ∃ c : ℝ, u₂ = c • u₁)
    (ρ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ discOpens R₀) : W (ρ x) = W x := by
  by_cases hu : u = 0
  · have hWzero : ∀ y ∈ discOpens R₀, W y = 0 := fun y hy =>
      Measure.eqOn_open_of_ae_eq (huW.symm.trans (by rw [hu]; exact value_zero_ae_eq R₀))
        (discOpens R₀).isOpen hW.continuousOn continuousOn_const hy
    rw [hWzero (ρ x) (by simpa using hx), hWzero x hx]
  · have hscale : ∀ τ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
        ∃ c : ℝ, ∀ y ∈ discOpens R₀, W (τ y) = c * W y := fun τ => by
      obtain ⟨uτ, -, hWτ, huWτ, heigτ, -⟩ :=
        isDirichletEigenfunction_comp_linearIsometryEquiv τ hW huW heig
      obtain ⟨c, hc⟩ := hsimple u uτ hu heig heigτ; refine ⟨c, fun y hy => ?_⟩
      have hae : (fun z => W (τ z)) =ᵐ[volume.restrict (discOpens R₀)] fun z => c * W z := by
        have hval : W1p.value (uτ : W1p volume (discOpens R₀) 2) =
            c • W1p.value (u : W1p volume (discOpens R₀) 2) := by
          rw [hc, ← W1p0.valueL_apply, map_smul, W1p0.valueL_apply]
        filter_upwards [huWτ, huW, Lp.coeFn_smul c
          (W1p.value (u : W1p volume (discOpens R₀) 2))] with z hz1 hz2 hz3
        have hz1' : W1p.value (uτ : W1p volume (discOpens R₀) 2) z = W (τ z) := hz1
        rw [← hz1', hval, hz3, Pi.smul_apply, smul_eq_mul, hz2]
      exact Measure.eqOn_open_of_ae_eq hae (discOpens R₀).isOpen
        hWτ.continuousOn ((continuousOn_const (c := c)).mul hW.continuousOn) hy
    have hrefl : ∀ (v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ = 1)
        {y : EuclideanSpace ℝ (Fin 2)}, y ∈ discOpens R₀ → W (reflectionIso v hv y) = W y := by
      intro v hv y hy; obtain ⟨c, hc⟩ := hscale (reflectionIso v hv)
      obtain ⟨x₀, hx₀, hWx₀⟩ : ∃ x₀ ∈ discOpens R₀, W x₀ ≠ 0 := by
        by_contra! hall; exact hu (eq_zero_of_value_ae_eq_zero huW hall)
      have hc2 : c ^ 2 = 1 := by
        have h1 := hc (reflectionIso v hv x₀) (by simpa using hx₀); have h2 := hc x₀ hx₀
        have hinv : reflectionIso v hv (reflectionIso v hv x₀) = x₀ :=
          (reflectionIso v hv).left_inv x₀
        rw [hinv, h2] at h1; exact sub_eq_zero.1 ((mul_eq_zero.1 (by linarith)).resolve_right hWx₀)
      rcases sq_eq_one_iff.1 hc2 with rfl | rfl
      · simpa using hc y hy
      · exfalso; obtain ⟨w, hw, hwv⟩ := exists_orth_unit_vec v hv; apply hWx₀
        let z : EuclideanSpace ℝ (Fin 2) := ‖x₀‖ • w
        have hz_norm : ‖z‖ = ‖x₀‖ := by rw [norm_smul, hw, mul_one, Real.norm_eq_abs, abs_norm]
        have hz_mem : z ∈ discOpens R₀ := by simpa [mem_discOpens_iff, hz_norm] using hx₀
        have hWz : W z = 0 := by
          have h1 := hc z hz_mem
          have hfix : reflectionIso v hv z = z := by simp [reflectionIso, z, hwv]
          rw [hfix] at h1; linarith
        by_cases hzx₀ : z = x₀
        · rw [← hzx₀, hWz]
        · obtain ⟨v', hv', hv'eq⟩ := reflectionIso_map_eq_of_norm_eq hz_norm hzx₀
          obtain ⟨c', hc'⟩ := hscale (reflectionIso v' hv')
          have h1 := hc' z hz_mem; rw [hv'eq, hWz, mul_zero] at h1; exact h1
    by_cases hρx : ρ x = x
    · rw [hρx]
    · obtain ⟨v, hv, hveq⟩ := reflectionIso_map_eq_of_norm_eq (ρ.norm_map x).symm (Ne.symm hρx)
      rw [← hveq]; exact hrefl v hv hx

/-! ### 4. Picone Identity, First Eigenvalue, and Ground-State Radiality -/

private theorem unitDiskBesselCosMode_zero_eq_besselJ_norm (s : ℝ) :
    Real.unitDiskBesselCosMode 0 s = fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.besselJ 0 (s * ‖x‖) :=
  funext fun x ↦ by
    have hsq : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
    have hb := Real.besselJ_natCast_eq_pow_mul_besselJReduced 0 (s * ‖x‖)
    simp only [Nat.cast_zero, pow_zero, one_mul, mul_pow] at hb
    rw [Real.unitDiskBesselCosMode_def, pow_zero, pow_zero, Complex.one_re, one_mul, one_mul,
      hsq, hb]

private theorem contDiff_besselJ_zero_mul_norm (s : ℝ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.besselJ 0 (s * ‖x‖)) := by
  rw [← unitDiskBesselCosMode_zero_eq_besselJ_norm]
  exact Real.contDiff_unitDiskBesselCosMode 0 s

private theorem laplacian_besselJ_zero_mul_norm (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.besselJ 0 (s * ‖y‖)) x =
      -(s ^ 2) * Real.besselJ 0 (s * ‖x‖) := by
  rw [← unitDiskBesselCosMode_zero_eq_besselJ_norm s,
    ← congrFun (unitDiskBesselCosMode_zero_eq_besselJ_norm s) x]
  exact Real.laplacian_unitDiskBesselCosMode 0 s x

private theorem besselJ_zero_pos_of_nonneg_of_lt_besselJZero_one {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < Real.besselJZero 1) : 0 < Real.besselJ 0 r := by
  by_contra! hle
  have hcont : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_natCast 0
  obtain ⟨t, ht, hJt⟩ := intermediate_value_Icc' hr0
    hcont.continuousOn ⟨hle, by rw [Real.besselJ_zero_zero]; norm_num⟩
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1 fun h0 ↦ by
    rw [← h0, Real.besselJ_zero_zero] at hJt; norm_num at hJt
  obtain ⟨k, hk, rfl⟩ := (Real.besselJ_zero_eq_zero_iff_exists_besselJZero ht_pos).mp hJt
  exact not_le_of_gt (ht.2.trans_lt hr) (Real.strictMono_besselJZero.monotone hk)

/-- Strict positivity of the ground-state Bessel mode `x ↦ J₀((j₀,₁ / R₀) ‖x‖)` on the open
disc `discOpens R₀`. -/
theorem besselMode2D_firstBesselZero_pos {R₀ : ℝ} (hR₀ : 0 < R₀)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ discOpens R₀) :
    0 < Real.besselJ 0 ((Real.besselJZero 1 / R₀) * ‖x‖) := by
  have hj_pos : 0 < Real.besselJZero 1 := Real.besselJZero_pos le_rfl
  have hr_lt : (Real.besselJZero 1 / R₀) * ‖x‖ < Real.besselJZero 1 :=
    (mul_lt_mul_of_pos_left ((mem_discOpens_iff R₀ x).1 hx)
      (div_pos hj_pos hR₀)).trans_eq (div_mul_cancel₀ (Real.besselJZero 1) hR₀.ne')
  exact besselJ_zero_pos_of_nonneg_of_lt_besselJZero_one
    (mul_nonneg (div_nonneg hj_pos.le hR₀.le) (norm_nonneg x)) hr_lt

/-- Boundary vanishing of the ground-state Bessel mode `x ↦ J₀((j₀,₁ / R₀) ‖x‖)` on the
sphere `‖x‖ = R₀`. -/
theorem besselMode2D_firstBesselZero_eq_zero_of_mem_sphere {R₀ : ℝ} (hR₀ : 0 < R₀)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R₀) :
    Real.besselJ 0 ((Real.besselJZero 1 / R₀) * ‖x‖) = 0 := by
  have hx' : ‖x‖ = R₀ := by simpa using hx
  rw [hx', div_mul_cancel₀ (Real.besselJZero 1) hR₀.ne', Real.besselJ_besselJZero le_rfl]

private theorem hasFDerivAt_inv_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : E → ℝ} {x : E} (hw : DifferentiableAt ℝ w x) (hwx : w x ≠ 0) :
    HasFDerivAt (fun y => (w y)⁻¹) (-(w x ^ 2)⁻¹ • fderiv ℝ w x) x :=
  ((hasFDerivAt_inv hwx).comp x hw.hasFDerivAt).congr_fderiv (by
    ext v; rw [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, smul_eq_mul, mul_comm])
/-- **Pointwise Picone identity:** for differentiable functions `φ, w : E → ℝ` at `x` with
`w x ≠ 0`,
`‖∇φ(x)‖² - ⟪∇(φ² / w)(x), ∇w(x)⟫ = ‖∇φ(x) - (φ(x) / w(x)) ∇w(x)‖²`. -/
theorem picone_pointwise {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {φ w : E → ℝ} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hw : DifferentiableAt ℝ w x) (hwx : w x ≠ 0) :
    ‖∇ φ x‖ ^ 2 - ⟪∇ (fun y => φ y ^ 2 / w y) x, ∇ w x⟫_ℝ =
      ‖∇ φ x - (φ x / w x) • ∇ w x‖ ^ 2 := by
  have hφ2 : HasFDerivAt (fun y => φ y ^ 2) ((2 * φ x) • fderiv ℝ φ x) x := by
    simpa [pow_two, two_mul, add_smul] using hφ.hasFDerivAt.fun_mul hφ.hasFDerivAt
  have hq : HasFDerivAt (fun y => φ y ^ 2 / w y)
      (φ x ^ 2 • (-(w x ^ 2)⁻¹ • fderiv ℝ w x) + (w x)⁻¹ • ((2 * φ x) • fderiv ℝ φ x)) x := by
    simpa only [div_eq_mul_inv] using hφ2.fun_mul (hasFDerivAt_inv_comp hw hwx)
  have hgrad_q : ∇ (fun y => φ y ^ 2 / w y) x =
      (2 * φ x / w x) • ∇ φ x - (φ x ^ 2 / w x ^ 2) • ∇ w x := by
    have hg1 : (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ x) = ∇ φ x := rfl
    have hg2 : (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ w x) = ∇ w x := rfl
    rw [gradient, hq.fderiv, map_add, map_smul, map_smul, map_smul, map_smul, hg1, hg2,
      smul_smul, smul_smul, add_comm, sub_eq_add_neg, ← neg_smul]
    congr 1 <;> congr 1 <;> ring
  rw [hgrad_q, inner_sub_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
    real_inner_self_eq_norm_sq, norm_sub_sq_real, inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]; field_simp; ring
private noncomputable def piconeTestFunction {R₀ : ℝ} (hR₀ : 0 < R₀)
    (φ : 𝓓(discOpens R₀, ℝ)) : 𝓓(discOpens R₀, ℝ) :=
  let W₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => Real.besselJ 0 ((Real.besselJZero 1 / R₀) * ‖x‖)
  let ψFun : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x => (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x ^ 2 / W₁ x
  have hW₁_pos : ∀ x ∈ discOpens R₀, 0 < W₁ x := fun _ => besselMode2D_firstBesselZero_pos hR₀
  have hψ_smooth : ContDiff ℝ ∞ ψFun := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ discOpens R₀
    · exact ((φ.contDiff.contDiffOn.pow 2).div (contDiff_besselJ_zero_mul_norm _).contDiffOn
        (fun y hy => (hW₁_pos y hy).ne')).contDiffAt ((discOpens R₀).isOpen.mem_nhds hx)
    · exact contDiffAt_const.congr_of_eventuallyEq ((notMem_tsupport_iff_eventuallyEq.1
        fun h => hx (φ.tsupport_subset h)).mono fun y hy => by
          have hy0 : (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y = 0 := hy
          change (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y ^ 2 / W₁ y = 0; rw [hy0]; norm_num)
  have hsupp_sub : tsupport ψFun ⊆ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) := closure_minimal
    (fun x hx => by by_contra h; exact hx (by simp [ψFun, image_eq_zero_of_notMem_tsupport h]))
    (isClosed_tsupport _)
  ⟨ψFun, hψ_smooth, φ.hasCompactSupport.isCompact.of_isClosed_subset isClosed_closure hsupp_sub,
    hsupp_sub.trans φ.tsupport_subset⟩
private theorem integrableOn_of_continuous_of_support_subset {R₀ : ℝ}
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : Continuous g)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) (hsupp : ∀ x, x ∉ K → g x = 0) :
    IntegrableOn g (discOpens R₀) volume :=
  (hg.integrable_of_hasCompactSupport (hK.of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx => by by_contra h; exact hx (hsupp x h)) hK.isClosed))).integrableOn
private theorem integrableOn_norm_gradient_sq_testFunction {R₀ : ℝ} (φ : 𝓓(discOpens R₀, ℝ)) :
    IntegrableOn (fun x => ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2) (discOpens R₀) volume :=
  integrableOn_of_continuous_of_support_subset
    ((φ.contDiff.gradient_right (m := 1) (by simp)).continuous.norm.pow 2)
    φ.hasCompactSupport.isCompact fun x h => by simp [gradient_of_notMem_tsupport h]
private theorem integrableOn_inner_gradient_picone {R₀ : ℝ} {W₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hW₁ : ContDiff ℝ ∞ W₁) (ψ : 𝓓(discOpens R₀, ℝ)) :
    IntegrableOn (fun x => ⟪∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x, ∇ W₁ x⟫_ℝ)
      (discOpens R₀) volume := integrableOn_of_continuous_of_support_subset
    ((ψ.contDiff.gradient_right (m := 1) (by simp)).continuous.inner
      (hW₁.gradient_right (m := 1) (by simp)).continuous)
    ψ.hasCompactSupport.isCompact fun x h => by rw [gradient_of_notMem_tsupport h, inner_zero_left]
private theorem continuous_w1p_value (R₀ : ℝ) :
    Continuous (W1p.value : W1p volume (discOpens R₀) 2 → _) :=
  W1p.valueL.continuous.congr fun w => W1p.valueL_apply w
private theorem continuous_w1p_gradient (R₀ : ℝ) :
    Continuous (W1p.gradient : W1p volume (discOpens R₀) 2 → _) :=
  W1p.gradientL.continuous.congr fun w => W1p.gradientL_apply w
private theorem energyFormH1_one_zero_zero_eq_norm_sq (R₀ : ℝ)
    (w : W1p volume (discOpens R₀) 2) :
    energyFormH1 (fun _ => 1) 0 0 w w = ‖W1p.gradient w‖ ^ 2 := by
  rw [energyFormH1_zero_zero_eq_setIntegral, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only; rw [matrixBilinearForm_apply, Matrix.one_mulVec, dotProduct_ofLp_eq_inner]
private theorem continuous_dirichletRayleighGap (R₀ ξ : ℝ) :
    Continuous fun w : W1p volume (discOpens R₀) 2 =>
      energyFormH1 (fun _ => 1) 0 0 w w - ξ ^ 2 * ‖W1p.value w‖ ^ 2 :=
  (((continuous_w1p_gradient R₀).norm.pow 2).congr fun w =>
    (energyFormH1_one_zero_zero_eq_norm_sq R₀ w).symm).sub
    (continuous_const.mul ((continuous_w1p_value R₀).norm.pow 2))
/-- **Integrated Picone identity for smooth compactly supported functions on `D₀`:** for every
`φ ∈ C_c^∞(D₀)`, setting `ξ₁ = j₀,₁ / R₀` and `W₁(x) = J₀(ξ₁ ‖x‖)`,
`∫_{D₀} ‖∇φ‖² - ξ₁² ∫_{D₀} φ² = ∫_{D₀} ‖∇φ - (φ / W₁) ∇W₁‖²`. -/
theorem picone_testFunction_identity {R₀ : ℝ} (hR₀ : 0 < R₀) (φ : 𝓓(discOpens R₀, ℝ)) :
    (∫ x in discOpens R₀, ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2) -
      (Real.besselJZero 1 / R₀) ^ 2 *
        (∫ x in discOpens R₀, (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x ^ 2) =
      ∫ x in discOpens R₀,
        ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x -
          ((φ : EuclideanSpace ℝ (Fin 2) → ℝ) x /
            Real.besselJ 0 ((Real.besselJZero 1 / R₀) * ‖x‖)) •
            ∇ (fun y : EuclideanSpace ℝ (Fin 2) =>
              Real.besselJ 0 ((Real.besselJZero 1 / R₀) * ‖y‖)) x‖ ^ 2 := by
  let ξ₁ := Real.besselJZero 1 / R₀
  let W₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y => Real.besselJ 0 (ξ₁ * ‖y‖)
  let ψ := piconeTestFunction hR₀ φ
  have hW₁_smooth : ContDiff ℝ ∞ W₁ := contDiff_besselJ_zero_mul_norm ξ₁
  have hW₁_pos : ∀ x ∈ discOpens R₀, 0 < W₁ x := fun x hx =>
    besselMode2D_firstBesselZero_pos hR₀ hx
  have hgreen1 := (hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := discOpens R₀)
    (hW₁_smooth.of_le (by simp)).contDiffOn).integral_laplacian_smul_eq_neg_integral_inner ψ
  have hgreen2 := ((hW₁_smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
    (s := (discOpens R₀ : Set (EuclideanSpace ℝ (Fin 2))))
    ).integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) ψ
  have hpair : ∫ x in discOpens R₀, ⟪∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x, ∇ W₁ x⟫_ℝ =
      ξ₁ ^ 2 * ∫ x in discOpens R₀, (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x ^ 2 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [gradient_of_notMem_tsupport fun h => hx (ψ.tsupport_subset h)],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport fun h => hx (φ.tsupport_subset h)],
      ← integral_const_mul]
    have hneg : ∫ x, ⟪∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x, ∇ W₁ x⟫_ℝ =
        ∫ x, (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x * (-Δ W₁ x) := by
      have heq : -∫ x, ⟪∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x, ∇ W₁ x⟫_ℝ =
          ∫ x, (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x * Δ W₁ x := by
        simpa [smul_eq_mul] using hgreen1.symm.trans hgreen2
      have h2 := congrArg Neg.neg heq; rw [neg_neg] at h2
      rw [h2, ← integral_neg]; exact integral_congr_ae (ae_of_all _ fun x => by simp [mul_neg])
    rw [hneg]; refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ discOpens R₀
    · have hψx : (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x =
          (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x ^ 2 / W₁ x := rfl
      change (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x * (-Δ W₁ x) =
        ξ₁ ^ 2 * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x ^ 2
      rw [hψx, laplacian_besselJ_zero_mul_norm ξ₁ x, neg_mul, neg_neg]
      change ((φ : EuclideanSpace ℝ (Fin 2) → ℝ) x ^ 2 / W₁ x) * (ξ₁ ^ 2 * W₁ x) = _
      have hne : W₁ x ≠ 0 := (hW₁_pos x hx).ne'; field_simp
    · have hφ0 : (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hx (φ.tsupport_subset h)
      have hψ0 : (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 := by
        change (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x ^ 2 / W₁ x = 0; simp [hφ0]
      simp [hφ0, hψ0]
  rw [← hpair, ← integral_sub (integrableOn_norm_gradient_sq_testFunction φ)
    (integrableOn_inner_gradient_picone hW₁_smooth ψ)]
  exact setIntegral_congr_fun (discOpens R₀).isOpen.measurableSet fun x hx =>
    picone_pointwise (φ.contDiff.differentiable (by simp) x)
      (hW₁_smooth.differentiable (by simp) x) (hW₁_pos x hx).ne'
private theorem testFunction_value_sq (R₀ : ℝ) (φ : 𝓓(discOpens R₀, ℝ)) :
    ‖W1p.value (W1p.ofTestFunctionₗ volume (discOpens R₀) 2 φ)‖ ^ 2 =
      ∫ x in discOpens R₀, (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x ^ 2 := by
  rw [← W1p.integral_value_sq_eq_norm_value_sq]; refine integral_congr_ae ?_
  filter_upwards [W1p.value_ofTestFunctionₗ_ae (p := 2) φ] with x hx; rw [hx]
private theorem testFunction_energyFormH1 (R₀ : ℝ) (φ : 𝓓(discOpens R₀, ℝ)) :
    energyFormH1 (fun _ => 1) 0 0 (W1p.ofTestFunctionₗ volume (discOpens R₀) 2 φ)
      (W1p.ofTestFunctionₗ volume (discOpens R₀) 2 φ) =
      ∫ x in discOpens R₀, ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2 := by
  rw [energyFormH1_zero_zero_eq_setIntegral]; refine integral_congr_ae ?_
  filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
  rw [W1p.gradient_ofTestFunctionₗ, hx, matrixBilinearForm_apply, Matrix.one_mulVec,
    ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
private theorem testFunction_norm_gradient_sq (R₀ : ℝ) (φ : 𝓓(discOpens R₀, ℝ)) :
    ‖W1p.gradient (W1p.ofTestFunctionₗ volume (discOpens R₀) 2 φ)‖ ^ 2 =
      ∫ x in discOpens R₀, ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2 := by
  rw [← energyFormH1_one_zero_zero_eq_norm_sq, testFunction_energyFormH1]
/-- **Picone–Poincaré lower bound on `H¹₀(D₀)`:** for every `v ∈ H¹₀(D₀)`,
`(j₀,₁ / R₀)² ‖v‖²_{L²(D₀)} ≤ ∫_{D₀} ‖∇v‖²`. -/
theorem picone_poincare_le {R₀ : ℝ} (hR₀ : 0 < R₀) (v : W1p0 volume (discOpens R₀) 2) :
    (Real.besselJZero 1 / R₀) ^ 2 * ‖W1p.value (v : W1p volume (discOpens R₀) 2)‖ ^ 2 ≤
      energyFormH1 (fun _ => 1) 0 0
        (v : W1p volume (discOpens R₀) 2) (v : W1p volume (discOpens R₀) 2) := by
  refine sub_nonneg.1 (w1p0Submodule_subset_of_isClosed
    (isClosed_le continuous_const (continuous_dirichletRayleighGap R₀ (Real.besselJZero 1 / R₀)))
    (fun φ => ?_) v.2)
  change 0 ≤ energyFormH1 (fun _ => 1) 0 0 (W1p.ofTestFunctionₗ volume (discOpens R₀) 2 φ)
      (W1p.ofTestFunctionₗ volume (discOpens R₀) 2 φ) -
    (Real.besselJZero 1 / R₀) ^ 2 * ‖W1p.value (W1p.ofTestFunctionₗ volume (discOpens R₀) 2 φ)‖ ^ 2
  rw [testFunction_value_sq, testFunction_energyFormH1, picone_testFunction_identity hR₀ φ]
  exact setIntegral_nonneg (discOpens R₀).isOpen.measurableSet fun _ _ => sq_nonneg _
/-- The ground-state Bessel mode `W₁(x) = J₀((j₀,₁ / R₀) ‖x‖)` belongs to `H¹₀(D₀)` and is a
nonzero weak Dirichlet eigenfunction with eigenvalue `(j₀,₁ / R₀)²`. -/
theorem exists_groundState_weakEigenfunction {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ u₁ : W1p0 volume (discOpens R₀) 2, u₁ ≠ 0 ∧
      W1p.value (u₁ : W1p volume (discOpens R₀) 2) =ᵐ[volume.restrict (discOpens R₀)]
        (fun x : EuclideanSpace ℝ (Fin 2) =>
          Real.besselJ 0 ((Real.besselJZero 1 / R₀) * ‖x‖)) ∧
      ∀ v : W1p0 volume (discOpens R₀) 2,
        energyFormH1 (fun _ => 1) 0 0
          (u₁ : W1p volume (discOpens R₀) 2) (v : W1p volume (discOpens R₀) 2) =
          (Real.besselJZero 1 / R₀) ^ 2 *
            ⟪W1p.value (u₁ : W1p volume (discOpens R₀) 2),
              W1p.value (v : W1p volume (discOpens R₀) 2)⟫_ℝ := by
  let ξ₁ := Real.besselJZero 1 / R₀
  let W₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => Real.besselJ 0 (ξ₁ * ‖x‖)
  have hW₁_smooth := contDiff_besselJ_zero_mul_norm ξ₁
  obtain ⟨u₁, hu₁_ae, hu₁_eig⟩ := exists_value_ae_eq_and_energyFormH1_eq_of_laplacian_eq
    (mu := volume) (Omega := discOpens R₀) Metric.isBounded_ball
    (hW₁_smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn hW₁_smooth.continuous.continuousOn
    (fun x hx => by
      rw [discOpens_coe, frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) hR₀.ne'] at hx
      exact besselMode2D_firstBesselZero_eq_zero_of_mem_sphere hR₀ hx)
    (fun x (_ : x ∈ (discOpens R₀ : Set (EuclideanSpace ℝ (Fin 2)))) =>
      laplacian_besselJ_zero_mul_norm ξ₁ x)
  refine ⟨u₁, fun hzero => ?_, hu₁_ae, hu₁_eig⟩
  have h0 : W₁ 0 = 0 := Measure.eqOn_open_of_ae_eq
    (hu₁_ae.symm.trans (by rw [hzero]; exact value_zero_ae_eq R₀)) (discOpens R₀).isOpen
    hW₁_smooth.continuous.continuousOn continuousOn_const (by simp [hR₀])
  simp [W₁] at h0
/-- `(j₀,₁ / R₀)²` is a Dirichlet eigenvalue of `-Δ` on `discOpens R₀`. -/
theorem isDirichletEigenvalue_firstBesselZero_div {R₀ : ℝ} (hR₀ : 0 < R₀) :
    IsDirichletEigenvalue volume (discOpens R₀) (fun _ => 1) 0 0
      ((Real.besselJZero 1 / R₀) ^ 2) := by
  obtain ⟨u₁, h1, -, h2⟩ := exists_groundState_weakEigenfunction hR₀
  rw [isDirichletEigenvalue_iff]; exact ⟨u₁, h1, h2⟩
private theorem norm_add3_sq_le (a b c : EuclideanSpace ℝ (Fin 2)) :
    ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h2 : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]
private theorem integrableOn_lp_sub_norm_sq {E : Type*} [NormedAddCommGroup E] (R₀ : ℝ)
    (f g : Lp E 2 (volume.restrict (discOpens R₀ : Set (EuclideanSpace ℝ (Fin 2))))) :
    IntegrableOn (fun y => ‖f y - g y‖ ^ 2)
      (discOpens R₀ : Set (EuclideanSpace ℝ (Fin 2))) volume := by
  refine ((Lp.memLp (f - g)).norm.integrable_sq : IntegrableOn _ _ volume).congr ?_
  filter_upwards [Lp.coeFn_sub f g] with y hy; rw [hy, Pi.sub_apply]
private theorem setIntegral_ball_lp_sub_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    {R₀ r : ℝ} (hB_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r ⊆
      (discOpens R₀ : Set (EuclideanSpace ℝ (Fin 2))))
    (f g : Lp E 2 (volume.restrict (discOpens R₀ : Set (EuclideanSpace ℝ (Fin 2))))) :
    ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, ‖f y - g y‖ ^ 2 ≤ ‖f - g‖ ^ 2 := by
  refine (setIntegral_mono_set (integrableOn_lp_sub_norm_sq R₀ f g)
    (ae_of_all _ fun _ => sq_nonneg _) hB_sub.eventuallySubset).trans_eq ?_
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f g] with y hy; rw [hy, Pi.sub_apply, real_inner_self_eq_norm_sq]
private theorem integrableOn_picone_res_testFunction {R₀ : ℝ}
    {W₁ : EuclideanSpace ℝ (Fin 2) → ℝ} (hW₁_smooth : ContDiff ℝ ∞ W₁)
    (hW₁_pos : ∀ x ∈ discOpens R₀, 0 < W₁ x) (φ : 𝓓(discOpens R₀, ℝ)) :
    IntegrableOn (fun y => ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y -
      ((φ : EuclideanSpace ℝ (Fin 2) → ℝ) y / W₁ y) • ∇ W₁ y‖ ^ 2)
      (discOpens R₀ : Set (EuclideanSpace ℝ (Fin 2))) volume := by
  let K := tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y => ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y -
    ((φ : EuclideanSpace ℝ (Fin 2) → ℝ) y / W₁ y) • ∇ W₁ y‖ ^ 2
  have hcont : ContinuousOn f (discOpens R₀ : Set (EuclideanSpace ℝ (Fin 2))) :=
    ((φ.contDiff.gradient_right (m := 1) (by simp)).continuous.continuousOn.sub
      ((φ.contDiff.continuous.continuousOn.div hW₁_smooth.continuous.continuousOn
        fun y hy => (hW₁_pos y hy).ne').smul
        (hW₁_smooth.gradient_right (m := 1) (by simp)).continuous.continuousOn)).norm.pow 2
  have hK := (hcont.mono φ.tsupport_subset).integrableOn_compact (μ := volume)
    φ.hasCompactSupport.isCompact
  have hdiff : IntegrableOn f ((discOpens R₀ : Set (EuclideanSpace ℝ (Fin 2))) \ K) volume :=
    (integrableOn_zero : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) => (0 : ℝ)) _
        volume).congr_fun
      (fun y hy => by simp [f, image_eq_zero_of_notMem_tsupport hy.2, gradient_of_notMem_tsupport
          hy.2])
      ((discOpens R₀).isOpen.measurableSet.diff (isClosed_tsupport _).measurableSet)
  classical
  exact (hK.union hdiff).mono_set fun y hy => if h : y ∈ K then Or.inl h else Or.inr ⟨hy, h⟩
private theorem picone_res_integral_ball_le {R₀ r m M : ℝ}
    (hr0 : 0 < r) (hrR₀ : r < R₀) (hm_pos : 0 < m)
    {W₁ : EuclideanSpace ℝ (Fin 2) → ℝ} (hW₁_smooth : ContDiff ℝ ∞ W₁)
    (hW₁_pos : ∀ x ∈ discOpens R₀, 0 < W₁ x)
    (u : W1p0 volume (discOpens R₀) 2) (W : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hres_int : IntegrableOn (fun y => ‖∇ W y - (W y / W₁ y) • ∇ W₁ y‖ ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) volume)
    (huW : W1p.value (u : W1p volume (discOpens R₀) 2) =ᵐ[volume.restrict (discOpens R₀)] W)
    (hgrad_ae :
      W1p.gradient (u : W1p volume (discOpens R₀) 2) =ᵐ[volume.restrict (discOpens R₀)] ∇ W)
    (hW₁_ge : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, m ≤ W₁ y)
    (hgradW₁_le : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, ‖∇ W₁ y‖ ≤ M)
    (φ : 𝓓(discOpens R₀, ℝ)) :
    ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, ‖∇ W y - (W y / W₁ y) • ∇ W₁ y‖ ^ 2 ≤
      3 * ‖W1p.gradient (W1p.ofTestFunctionₗ volume (discOpens R₀) 2 φ) -
          W1p.gradient (u : W1p volume (discOpens R₀) 2)‖ ^ 2 +
      3 * (∫ y in discOpens R₀, ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y -
          ((φ : EuclideanSpace ℝ (Fin 2) → ℝ) y / W₁ y) • ∇ W₁ y‖ ^ 2) +
      3 * (M / m) ^ 2 * ‖W1p.value (W1p.ofTestFunctionₗ volume (discOpens R₀) 2 φ) -
          W1p.value (u : W1p volume (discOpens R₀) 2)‖ ^ 2 := by
  let uφ := W1p.ofTestFunctionₗ volume (discOpens R₀) 2 φ
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r
  have hB_sub : B ⊆ (discOpens R₀ : Set (EuclideanSpace ℝ (Fin 2))) :=
    Metric.ball_subset_ball hrR₀.le
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hgradW₁_le 0 (Metric.mem_ball_self hr0))
  let f1 := fun y => ‖W1p.gradient uφ y - W1p.gradient (u : W1p volume (discOpens R₀) 2) y‖ ^ 2
  let f2 := fun y => ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y -
    ((φ : EuclideanSpace ℝ (Fin 2) → ℝ) y / W₁ y) • ∇ W₁ y‖ ^ 2
  let f3 := fun y => ‖W1p.value uφ y - W1p.value (u : W1p volume (discOpens R₀) 2) y‖ ^ 2
  have hf1_int := (integrableOn_lp_sub_norm_sq R₀ (W1p.gradient uφ)
    (W1p.gradient (u : W1p volume (discOpens R₀) 2))).mono_set hB_sub
  have hf2_int := integrableOn_picone_res_testFunction hW₁_smooth hW₁_pos φ
  have hf3_int := (integrableOn_lp_sub_norm_sq R₀ (W1p.value uφ)
    (W1p.value (u : W1p volume (discOpens R₀) 2))).mono_set hB_sub
  have hae_bound : ∀ᵐ y ∂volume.restrict B,
      ‖∇ W y - (W y / W₁ y) • ∇ W₁ y‖ ^ 2 ≤ 3 * f1 y + 3 * f2 y + 3 * (M / m) ^ 2 * f3 y := by
    have hmono := ae_mono (Measure.restrict_mono (μ := volume) hB_sub le_rfl)
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, huW.filter_mono hmono,
      hgrad_ae.filter_mono hmono, (W1p.value_ofTestFunctionₗ_ae (p := 2) φ).filter_mono hmono,
      (gradientTestFunctionLp_apply_ae (mu := volume) 2 φ).filter_mono hmono]
      with y hyB hyW hygW hyφ hygφ
    have hsplit : ∇ W y - (W y / W₁ y) • ∇ W₁ y =
        (∇ W y - ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y) +
        (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y -
          ((φ : EuclideanSpace ℝ (Fin 2) → ℝ) y / W₁ y) • ∇ W₁ y) +
        ((((φ : EuclideanSpace ℝ (Fin 2) → ℝ) y - W y) / W₁ y) • ∇ W₁ y) := by
      rw [sub_div, sub_smul]; abel
    have hterm1 : ‖∇ W y - ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y‖ ^ 2 = f1 y := by
      dsimp only [f1]; rw [W1p.gradient_ofTestFunctionₗ, hygφ, hygW, norm_sub_rev]
    have hterm3 : ‖(((φ : EuclideanSpace ℝ (Fin 2) → ℝ) y - W y) / W₁ y) • ∇ W₁ y‖ ^ 2 ≤
        (M / m) ^ 2 * f3 y := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (hW₁_pos y (hB_sub hyB))]
      have hle : |(φ : EuclideanSpace ℝ (Fin 2) → ℝ) y - W y| / W₁ y * ‖∇ W₁ y‖ ≤
          (M / m) * ‖W1p.value uφ y - W1p.value (u : W1p volume (discOpens R₀) 2) y‖ := by
        rw [hyφ, hyW, Real.norm_eq_abs]
        have hWy_pos : 0 < W₁ y := hW₁_pos y (hB_sub hyB)
        have hinv : (W₁ y)⁻¹ ≤ m⁻¹ := inv_anti₀ hm_pos (hW₁_ge y hyB)
        have hg_le := hgradW₁_le y hyB
        calc |(φ : EuclideanSpace ℝ (Fin 2) → ℝ) y - W y| / W₁ y * ‖∇ W₁ y‖
            = (‖∇ W₁ y‖ * (W₁ y)⁻¹) * |(φ : EuclideanSpace ℝ (Fin 2) → ℝ) y - W y| := by ring
          _ ≤ (M * m⁻¹) * |(φ : EuclideanSpace ℝ (Fin 2) → ℝ) y - W y| := by gcongr
          _ = (M / m) * |(φ : EuclideanSpace ℝ (Fin 2) → ℝ) y - W y| := by ring
      have hnn : 0 ≤ |(φ : EuclideanSpace ℝ (Fin 2) → ℝ) y - W y| / W₁ y * ‖∇ W₁ y‖ := by
        have := hW₁_pos y (hB_sub hyB); positivity
      calc _ ≤ ((M / m) * ‖W1p.value uφ y - W1p.value (u : W1p volume (discOpens R₀) 2) y‖) ^ 2 :=
            pow_le_pow_left₀ hnn hle 2
        _ = (M / m) ^ 2 * f3 y := by dsimp only [f3]; rw [mul_pow]
    calc _ ≤ 3 * ‖∇ W y - ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) y‖ ^ 2 + 3 * f2 y +
            3 * ‖(((φ : EuclideanSpace ℝ (Fin 2) → ℝ) y - W y) / W₁ y) • ∇ W₁ y‖ ^ 2 :=
          hsplit ▸ norm_add3_sq_le _ _ _
      _ ≤ 3 * f1 y + 3 * f2 y + 3 * (M / m) ^ 2 * f3 y := by rw [hterm1]; nlinarith
  have hint_mono := integral_mono_ae hres_int
    (((hf1_int.const_mul 3).add ((hf2_int.mono_set hB_sub).const_mul 3)).add
      (hf3_int.const_mul (3 * (M / m) ^ 2))) hae_bound
  have hint_split : ∫ y in B, 3 * f1 y + 3 * f2 y + 3 * (M / m) ^ 2 * f3 y =
      3 * (∫ y in B, f1 y) + 3 * (∫ y in B, f2 y) + 3 * (M / m) ^ 2 * (∫ y in B, f3 y) := by
    have h12 := integral_add (hf1_int.const_mul 3) ((hf2_int.mono_set hB_sub).const_mul 3)
    have h123 := integral_add ((hf1_int.const_mul 3).add ((hf2_int.mono_set hB_sub).const_mul 3))
      (hf3_int.const_mul (3 * (M / m) ^ 2))
    simp only [Pi.add_apply, integral_const_mul] at h12 h123; rw [h123, h12]
  have hB_D1 := setIntegral_ball_lp_sub_sq_le hB_sub
    (W1p.gradient uφ) (W1p.gradient (u : W1p volume (discOpens R₀) 2))
  have hB_D2 : ∫ y in B, f2 y ≤ ∫ y in discOpens R₀, f2 y :=
    setIntegral_mono_set hf2_int (ae_of_all _ fun _ => sq_nonneg _) hB_sub.eventuallySubset
  have hB_D3 := setIntegral_ball_lp_sub_sq_le hB_sub
    (W1p.value uφ) (W1p.value (u : W1p volume (discOpens R₀) 2))
  exact (hint_mono.trans_eq hint_split).trans (by gcongr)
private theorem eq_mul_of_picone_res_ball_eq_zero {R₀ r : ℝ} (hrR₀ : r < R₀)
    {W₁ : EuclideanSpace ℝ (Fin 2) → ℝ} (hW₁_smooth : ContDiff ℝ ∞ W₁)
    (hW₁_pos : ∀ x ∈ discOpens R₀, 0 < W₁ x) (hW₁0 : W₁ 0 = 1)
    {W : EuclideanSpace ℝ (Fin 2) → ℝ} (hW : ContDiffOn ℝ ∞ W (discOpens R₀))
    (hres_cont : ContinuousOn (fun y => ‖∇ W y - (W y / W₁ y) • ∇ W₁ y‖ ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r))
    (hres_int : IntegrableOn (fun y => ‖∇ W y - (W y / W₁ y) • ∇ W₁ y‖ ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) volume)
    (hI_zero : ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
      ‖∇ W y - (W y / W₁ y) • ∇ W₁ y‖ ^ 2 = 0) :
    ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, W y = W 0 * W₁ y := by
  have hB_sub := Metric.ball_subset_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) hrR₀.le
  have hpt_zero : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
      ‖∇ W y - (W y / W₁ y) • ∇ W₁ y‖ ^ 2 = 0 := fun y hy => Measure.eqOn_open_of_ae_eq
    ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hres_int).1 hI_zero)
    Metric.isOpen_ball hres_cont continuousOn_const hy
  have hq0 : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
      HasFDerivAt (fun z => W z / W₁ z) (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) y := fun y hy => by
    have hgrad_eq : ∇ W y = (W y / W₁ y) • ∇ W₁ y := by
      have h0 := hpt_zero y hy; simp only [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0;
          exact h0
    have hWy := (hW.differentiableOn (by simp)).differentiableAt ((discOpens R₀).isOpen.mem_nhds
        (hB_sub hy))
    have hq : HasFDerivAt (fun z => W z / W₁ z)
        (W y • (-(W₁ y ^ 2)⁻¹ • fderiv ℝ W₁ y) + (W₁ y)⁻¹ • fderiv ℝ W y) y := by
      simpa only [div_eq_mul_inv] using hWy.hasFDerivAt.fun_mul
        (hasFDerivAt_inv_comp (hW₁_smooth.differentiable (by simp) y) (hW₁_pos y (hB_sub hy)).ne')
    have hzero : W y • (-(W₁ y ^ 2)⁻¹ • fderiv ℝ W₁ y) + (W₁ y)⁻¹ • fderiv ℝ W y =
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
      ext v; simp only [zero_apply, add_apply, smul_apply, smul_eq_mul]
      rw [← inner_gradient_left (f := W), ← inner_gradient_left (f := W₁), hgrad_eq,
          inner_smul_left, conj_trivial]
      have hW₁y_ne : W₁ y ≠ 0 := (hW₁_pos y (hB_sub hy)).ne'; field_simp; ring
    rwa [hzero] at hq
  intro y hy; let g : ℝ → ℝ := fun t => W (t • y) / W₁ (t • y)
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r :=
      fun t ht => by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg y) ht.2).trans_lt (by simpa using hy)
  have hg_fderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasFDerivAt g (0 : ℝ →L[ℝ] ℝ) t := fun t ht => by
    have hd := (hq0 (t • y) (hseg t ht)).comp t ((hasFDerivAt_id t).smul_const y)
    rwa [ContinuousLinearMap.zero_comp] at hd
  have hg_eq : g 1 = g 0 := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (fun t ht => (hg_fderiv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hg_fderiv t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffWithinAt_convex
        (convex_Icc 0 1)
      (by rw [interior_Icc]; exact ⟨1 / 2, by norm_num⟩) (subset_closure ht)))
    (by simp : (1 : ℝ) ∈ Set.Icc 0 1) (by simp : (0 : ℝ) ∈ Set.Icc 0 1)
  have hg0 : g 0 = W 0 := by dsimp only [g]; rw [zero_smul]; simp [hW₁0]
  rw [show g 1 = W y / W₁ y by simp [g], hg0] at hg_eq
  exact (div_eq_iff (hW₁_pos y (hB_sub hy)).ne').1 hg_eq
private theorem groundState_eq_on_ball {R₀ : ℝ}
    {W₁ : EuclideanSpace ℝ (Fin 2) → ℝ} (hW₁_smooth : ContDiff ℝ ∞ W₁)
    (hW₁_pos : ∀ x ∈ discOpens R₀, 0 < W₁ x) (hW₁0 : W₁ 0 = 1)
    (u : W1p0 volume (discOpens R₀) 2) (W : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hW : ContDiffOn ℝ ∞ W (discOpens R₀))
    (huW : W1p.value (u : W1p volume (discOpens R₀) 2) =ᵐ[volume.restrict (discOpens R₀)] W)
    (φ : ℕ → 𝓓(discOpens R₀, ℝ))
    (hφ_tend : Tendsto (fun n => W1p.ofTestFunctionₗ volume (discOpens R₀) 2 (φ n)) atTop
      (𝓝 (u : W1p volume (discOpens R₀) 2)))
    (htend_res : Tendsto (fun n => ∫ x in discOpens R₀,
      ‖∇ (φ n : EuclideanSpace ℝ (Fin 2) → ℝ) x -
        ((φ n : EuclideanSpace ℝ (Fin 2) → ℝ) x / W₁ x) • ∇ W₁ x‖ ^ 2) atTop (𝓝 0))
    {r : ℝ} (hr0 : 0 < r) (hrR₀ : r < R₀) :
    ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, W y = W 0 * W₁ y := by
  have hgrad_ae :
      W1p.gradient (u : W1p volume (discOpens R₀) 2) =ᵐ[volume.restrict (discOpens R₀)] ∇ W :=
    (((W1p.hasWeakFDerivOn _).congr_ae huW).ae_eq
      (hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (hW.of_le (by decide)))).mono
      fun _ hx => innerSL_inj.mp hx
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 r
  have hB_sub : B ⊆ (discOpens R₀ : Set (EuclideanSpace ℝ (Fin 2))) :=
    Metric.ball_subset_ball hrR₀.le
  have hCB_sub := Metric.closedBall_subset_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) hrR₀
  have hCB_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hr0.le⟩
  obtain ⟨x_min, hx_min, hmin⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) r).exists_isMinOn
    hCB_ne hW₁_smooth.continuous.continuousOn
  have hm_pos : 0 < W₁ x_min := hW₁_pos x_min (hCB_sub hx_min)
  obtain ⟨x_max, _, hmax⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) r).exists_isMaxOn
    hCB_ne (hW₁_smooth.gradient_right (m := 1) (by simp)).continuous.norm.continuousOn
  let res : EuclideanSpace ℝ (Fin 2) → ℝ := fun y => ‖∇ W y - (W y / W₁ y) • ∇ W₁ y‖ ^ 2
  have hres_cont_on : ∀ S ⊆ (discOpens R₀ : Set (EuclideanSpace ℝ (Fin 2))), ContinuousOn res S :=
    fun S hS => ((((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin
        2))).symm.continuous.comp_continuousOn
      (hW.fderiv_of_isOpen (discOpens R₀).isOpen (m := 1) (by simp)).continuousOn).mono hS).sub
      (((hW.continuousOn.mono hS).div (hW₁_smooth.continuous.continuousOn.mono hS)
        fun y hy => (hW₁_pos y (hS hy)).ne').smul
        ((hW₁_smooth.gradient_right (m := 1) (by simp)).continuous.continuousOn.mono
            hS))).norm.pow 2
  have hres_int : IntegrableOn res B volume := ((hres_cont_on _ hCB_sub).integrableOn_compact
    (μ := volume) (isCompact_closedBall 0 r)).mono_set Metric.ball_subset_closedBall
  have htend_val : Tendsto (fun n =>
      ‖W1p.value (W1p.ofTestFunctionₗ volume (discOpens R₀) 2 (φ n)) -
      W1p.value (u : W1p volume (discOpens R₀) 2)‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 (((continuous_w1p_value R₀).tendsto _).comp hφ_tend)
  have htend_grad : Tendsto (fun n =>
      ‖W1p.gradient (W1p.ofTestFunctionₗ volume (discOpens R₀) 2 (φ n)) -
      W1p.gradient (u : W1p volume (discOpens R₀) 2)‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 (((continuous_w1p_gradient R₀).tendsto _).comp hφ_tend)
  have hRHS_tend : Tendsto (fun n =>
      3 * ‖W1p.gradient (W1p.ofTestFunctionₗ volume (discOpens R₀) 2 (φ n)) -
        W1p.gradient (u : W1p volume (discOpens R₀) 2)‖ ^ 2 +
      3 * (∫ y in discOpens R₀, ‖∇ (φ n : EuclideanSpace ℝ (Fin 2) → ℝ) y -
        ((φ n : EuclideanSpace ℝ (Fin 2) → ℝ) y / W₁ y) • ∇ W₁ y‖ ^ 2) +
      3 * (‖∇ W₁ x_max‖ / W₁ x_min) ^ 2 *
        ‖W1p.value (W1p.ofTestFunctionₗ volume (discOpens R₀) 2 (φ n)) -
          W1p.value (u : W1p volume (discOpens R₀) 2)‖ ^ 2) atTop (𝓝 0) := by
    have h123 := (((tendsto_const_nhds (x := (3 : ℝ))).mul (htend_grad.pow 2)).add
      ((tendsto_const_nhds (x := (3 : ℝ))).mul htend_res)).add
      ((tendsto_const_nhds (x := 3 * (‖∇ W₁ x_max‖ / W₁ x_min) ^ 2)).mul (htend_val.pow 2))
    convert h123 using 2; ring
  have hI_zero : ∫ y in B, res y = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hRHS_tend fun n =>
      picone_res_integral_ball_le hr0 hrR₀ hm_pos hW₁_smooth hW₁_pos u W hres_int huW hgrad_ae
        (fun y hy => hmin (Metric.ball_subset_closedBall hy))
        (fun y hy => hmax (Metric.ball_subset_closedBall hy)) (φ n))
      (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ => sq_nonneg _)
  exact eq_mul_of_picone_res_ball_eq_zero hrR₀ hW₁_smooth hW₁_pos hW₁0 hW
    (hres_cont_on B hB_sub) hres_int hI_zero
private theorem exists_testFunction_tendsto_w1p0 {R₀ : ℝ} (u : W1p0 volume (discOpens R₀) 2) :
    ∃ φ : ℕ → 𝓓(discOpens R₀, ℝ),
      Tendsto (fun n => W1p.ofTestFunctionₗ volume (discOpens R₀) 2 (φ n)) atTop
        (𝓝 (u : W1p volume (discOpens R₀) 2)) := by
  have hex : ∀ n : ℕ, ∃ w ∈ Set.range (W1p.ofTestFunctionₗ volume (discOpens R₀) 2),
      dist w (u : W1p volume (discOpens R₀) 2) < 1 / ((n : ℝ) + 1) := fun n => by
    have hmem_clos : (u : W1p volume (discOpens R₀) 2) ∈
        closure (Set.range (W1p.ofTestFunctionₗ volume (discOpens R₀) 2)) := by
      rw [← coe_w1p0Submodule]; exact u.2
    obtain ⟨w, hw, hdist⟩ := Metric.mem_closure_iff.1 hmem_clos
      (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
    exact ⟨w, hw, by rwa [dist_comm]⟩
  choose w hw_mem hw_dist using hex; choose φ hφ using hw_mem
  refine ⟨φ, Metric.tendsto_atTop.2 fun ε hε => ?_⟩; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  exact ⟨N, fun n hn => (hφ n) ▸ (hw_dist n).trans_le (le_trans (Nat.one_div_le_one_div hn) hN.le)⟩
private theorem tendsto_picone_res_zero {R₀ : ℝ} (hR₀ : 0 < R₀)
    (u : W1p0 volume (discOpens R₀) 2) (heig : ∀ v : W1p0 volume (discOpens R₀) 2,
      energyFormH1 (fun _ => 1) 0 0 (u : W1p volume (discOpens R₀) 2)
        (v : W1p volume (discOpens R₀) 2) =
        (Real.besselJZero 1 / R₀) ^ 2 *
          ⟪W1p.value (u : W1p volume (discOpens R₀) 2),
            W1p.value (v : W1p volume (discOpens R₀) 2)⟫_ℝ)
    (φ : ℕ → 𝓓(discOpens R₀, ℝ))
    (hφ_tend : Tendsto (fun n => W1p.ofTestFunctionₗ volume (discOpens R₀) 2 (φ n)) atTop
      (𝓝 (u : W1p volume (discOpens R₀) 2))) :
    Tendsto (fun n => ∫ x in discOpens R₀,
      ‖∇ (φ n : EuclideanSpace ℝ (Fin 2) → ℝ) x -
        ((φ n : EuclideanSpace ℝ (Fin 2) → ℝ) x /
          Real.besselJ 0 ((Real.besselJZero 1 / R₀) * ‖x‖)) •
          ∇ (fun y : EuclideanSpace ℝ (Fin 2) =>
            Real.besselJ 0 ((Real.besselJZero 1 / R₀) * ‖y‖)) x‖ ^ 2) atTop (𝓝 0) := by
  have hnorm_eq : ‖W1p.gradient (u : W1p volume (discOpens R₀) 2)‖ ^ 2 -
      (Real.besselJZero 1 / R₀) ^ 2 * ‖W1p.value (u : W1p volume (discOpens R₀) 2)‖ ^ 2 = 0 := by
    rw [← energyFormH1_one_zero_zero_eq_norm_sq, heig u, real_inner_self_eq_norm_sq, sub_self]
  have hlim : Tendsto (fun w : W1p volume (discOpens R₀) 2 =>
      ‖W1p.gradient w‖ ^ 2 - (Real.besselJZero 1 / R₀) ^ 2 * ‖W1p.value w‖ ^ 2)
      (𝓝 (u : W1p volume (discOpens R₀) 2))
      (𝓝 (‖W1p.gradient (u : W1p volume (discOpens R₀) 2)‖ ^ 2 -
        (Real.besselJZero 1 / R₀) ^ 2 * ‖W1p.value (u : W1p volume (discOpens R₀) 2)‖ ^ 2)) :=
    (((continuous_w1p_gradient R₀).norm.pow 2).sub
      (continuous_const.mul ((continuous_w1p_value R₀).norm.pow 2))).tendsto _
  rw [hnorm_eq] at hlim
  exact (hlim.comp hφ_tend).congr fun n => by
    rw [Function.comp_apply, testFunction_norm_gradient_sq, testFunction_value_sq,
      picone_testFunction_identity hR₀ (φ n)]
/-- **Simplicity of the ground-state eigenspace via Picone's identity:** every smooth Dirichlet
eigenfunction `W` on `discOpens R₀` with eigenvalue `(j₀,₁ / R₀)²` is a scalar multiple of the
radial Bessel ground state `x ↦ J₀((j₀,₁ / R₀) ‖x‖)`:
`W(x) = W(0) J₀((j₀,₁ / R₀) ‖x‖)` for all `x ∈ discOpens R₀`. -/
theorem groundState_eq_smul_besselMode2D {R₀ : ℝ} (hR₀ : 0 < R₀)
    {u : W1p0 volume (discOpens R₀) 2} {W : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hW : ContDiffOn ℝ ∞ W (discOpens R₀))
    (huW : W1p.value (u : W1p volume (discOpens R₀) 2) =ᵐ[volume.restrict (discOpens R₀)] W)
    (heig : ∀ v : W1p0 volume (discOpens R₀) 2,
      energyFormH1 (fun _ => 1) 0 0 (u : W1p volume (discOpens R₀) 2)
        (v : W1p volume (discOpens R₀) 2) =
        (Real.besselJZero 1 / R₀) ^ 2 *
          ⟪W1p.value (u : W1p volume (discOpens R₀) 2),
            W1p.value (v : W1p volume (discOpens R₀) 2)⟫_ℝ) :
    ∀ x ∈ discOpens R₀, W x = W 0 * Real.besselJ 0 ((Real.besselJZero 1 / R₀) * ‖x‖) := by
  obtain ⟨φ, hφ_tend⟩ := exists_testFunction_tendsto_w1p0 u
  have htend_res := tendsto_picone_res_zero hR₀ u heig φ hφ_tend; intro x hx
  have hx_norm : ‖x‖ < R₀ := by simpa using hx
  exact groundState_eq_on_ball (contDiff_besselJ_zero_mul_norm (Real.besselJZero 1 / R₀))
    (fun _ hy => besselMode2D_firstBesselZero_pos hR₀ hy)
    (by simp) u W hW huW φ hφ_tend htend_res
    (by linarith [norm_nonneg x] : 0 < (‖x‖ + R₀) / 2) (by linarith : (‖x‖ + R₀) / 2 < R₀) x
    (by rw [Metric.mem_ball, dist_zero_right]; linarith)
/-- **Simplicity of the first Dirichlet eigenspace on `D₀`:** any two weak eigenfunctions in
`H¹₀(D₀)` at the ground-state eigenvalue `(j₀,₁ / R₀)²` are linearly dependent. -/
theorem groundState_eigenspace_simple {R₀ : ℝ} (hR₀ : 0 < R₀)
    (u₁ u₂ : W1p0 volume (discOpens R₀) 2) (hu₁ : u₁ ≠ 0)
    (heig₁ : ∀ v : W1p0 volume (discOpens R₀) 2,
      energyFormH1 (fun _ => 1) 0 0 (u₁ : W1p volume (discOpens R₀) 2)
        (v : W1p volume (discOpens R₀) 2) =
        (Real.besselJZero 1 / R₀) ^ 2 *
          ⟪W1p.value (u₁ : W1p volume (discOpens R₀) 2),
            W1p.value (v : W1p volume (discOpens R₀) 2)⟫_ℝ)
    (heig₂ : ∀ v : W1p0 volume (discOpens R₀) 2,
      energyFormH1 (fun _ => 1) 0 0 (u₂ : W1p volume (discOpens R₀) 2)
        (v : W1p volume (discOpens R₀) 2) =
        (Real.besselJZero 1 / R₀) ^ 2 *
          ⟪W1p.value (u₂ : W1p volume (discOpens R₀) 2),
            W1p.value (v : W1p volume (discOpens R₀) 2)⟫_ℝ) :
    ∃ c : ℝ, u₂ = c • u₁ := by
  obtain ⟨W₁, hW₁, hu₁W, -⟩ := exists_contDiffOn_laplacian_eig heig₁
  obtain ⟨W₂, hW₂, hu₂W, -⟩ := exists_contDiffOn_laplacian_eig heig₂
  have h1 := groundState_eq_smul_besselMode2D hR₀ hW₁ hu₁W heig₁
  have h2 := groundState_eq_smul_besselMode2D hR₀ hW₂ hu₂W heig₂
  have hW₁0 : W₁ 0 ≠ 0 := fun h0 =>
    hu₁ (eq_zero_of_value_ae_eq_zero hu₁W fun x hx => by rw [h1 x hx, h0, zero_mul])
  refine ⟨W₂ 0 / W₁ 0, ?_⟩; ext1; refine W1p.ext_value (Lp.ext ?_)
  have hcoe : (((W₂ 0 / W₁ 0) • u₁ : W1p0 volume (discOpens R₀) 2) :
      W1p volume (discOpens R₀) 2) = (W₂ 0 / W₁ 0) • (u₁ : W1p volume (discOpens R₀) 2) := rfl
  have hval : W1p.value ((W₂ 0 / W₁ 0) • (u₁ : W1p volume (discOpens R₀) 2)) =
      (W₂ 0 / W₁ 0) • W1p.value (u₁ : W1p volume (discOpens R₀) 2) := by
    simp only [← W1p.valueL_apply, map_smul]
  rw [hcoe, hval]
  filter_upwards [hu₂W, hu₁W, Lp.coeFn_smul (W₂ 0 / W₁ 0)
    (W1p.value (u₁ : W1p volume (discOpens R₀) 2)),
    ae_restrict_mem (discOpens R₀).isOpen.measurableSet] with x hx2 hx1 hsmul hx
  have hmul : W₂ x = (W₂ 0 / W₁ 0) * W₁ x := by
    rw [h2 x hx, h1 x hx, ← mul_assoc, div_mul_cancel₀ _ hW₁0]
  exact Eq.trans hx2 (hmul.trans ((congrArg ((W₂ 0 / W₁ 0) * ·) hx1).symm.trans hsmul.symm))
/-- **Radiality and strict sign of any ground-state eigenfunction on `D₀`:** every smooth
Dirichlet eigenfunction `W` for `(j₀,₁ / R₀)²` on `discOpens R₀` is radial on `discOpens R₀`
(proved via `isRadial_of_simple_eigenspace` and `groundState_eigenspace_simple`), and is
nowhere vanishing on `discOpens R₀` whenever `u ≠ 0`. -/
theorem isRadial_groundState {R₀ : ℝ} (hR₀ : 0 < R₀)
    {u : W1p0 volume (discOpens R₀) 2} {W : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hW : ContDiffOn ℝ ∞ W (discOpens R₀))
    (huW : W1p.value (u : W1p volume (discOpens R₀) 2) =ᵐ[volume.restrict (discOpens R₀)] W)
    (heig : ∀ v : W1p0 volume (discOpens R₀) 2,
      energyFormH1 (fun _ => 1) 0 0 (u : W1p volume (discOpens R₀) 2)
        (v : W1p volume (discOpens R₀) 2) =
        (Real.besselJZero 1 / R₀) ^ 2 *
          ⟪W1p.value (u : W1p volume (discOpens R₀) 2),
            W1p.value (v : W1p volume (discOpens R₀) 2)⟫_ℝ) :
    (∀ (ρ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
      {x : EuclideanSpace ℝ (Fin 2)}, x ∈ discOpens R₀ → W (ρ x) = W x) ∧
    (u ≠ 0 → ∀ x ∈ discOpens R₀, W x ≠ 0) := by
  refine ⟨fun ρ x hx => isRadial_of_simple_eigenspace hW huW heig
    (groundState_eigenspace_simple hR₀) ρ hx, fun hu x hx => ?_⟩
  have hmul := groundState_eq_smul_besselMode2D hR₀ hW huW heig
  have hW0 : W 0 ≠ 0 := fun h0 =>
    hu (eq_zero_of_value_ae_eq_zero huW fun y hy => by rw [hmul y hy, h0, zero_mul])
  rw [hmul x hx]; exact mul_ne_zero hW0 (besselMode2D_firstBesselZero_pos hR₀ hx).ne'
/-- **Complete 2D disc Dirichlet spectrum with Bessel $J_0$ ground-state identification and global
$H^2(D_0) \cap H^\infty(D_0)$ regularity:** combines `exists_discDirichletSpectrum` with
`xi 0 = j₀,₁ / R₀` (`0 < j₀,₁`), global $W^{k,2}(D_0)$ membership for every `j, k : ℕ`, radial
symmetry of the ground-state eigenfunction `W 0` under all `ρ ∈ O(2)`, and strict
nonvanishing `W 0 x ≠ 0` throughout `discOpens R₀`. -/
theorem exists_discDirichletSpectrum_groundState_radial {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ (b : HilbertBasis ℕ ℝ
        (Lp ℝ 2 (volume.restrict (discOpens R₀ : Set (EuclideanSpace ℝ (Fin 2))))))
      (xi : ℕ → ℝ) (u : ℕ → W1p0 volume (discOpens R₀) 2) (W : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ),
      xi 0 = Real.besselJZero 1 / R₀ ∧ 0 < Real.besselJZero 1 ∧
      0 < xi 0 ∧ Monotone xi ∧ Tendsto xi atTop atTop ∧
      (∀ j, W1p.value (u j : W1p volume (discOpens R₀) 2) = b j) ∧
      (∀ (j : ℕ) (v : W1p0 volume (discOpens R₀) 2),
        energyFormH1 (fun _ => 1) 0 0 (u j : W1p volume (discOpens R₀) 2)
          (v : W1p volume (discOpens R₀) 2) =
          (xi j) ^ 2 * ⟪W1p.value (u j : W1p volume (discOpens R₀) 2),
            W1p.value (v : W1p volume (discOpens R₀) 2)⟫_ℝ) ∧
      (∀ j, ContDiffOn ℝ ∞ (W j) (discOpens R₀)) ∧
      (∀ j, W1p.value (u j : W1p volume (discOpens R₀) 2) =ᵐ[volume.restrict (discOpens R₀)] W j) ∧
      (∀ j, ∀ x ∈ discOpens R₀, -Δ (W j) x = (xi j) ^ 2 * W j x) ∧
      (∀ (j k : ℕ), ∃ U : Wkp volume (discOpens R₀) 2 k,
        (Wkp.value k U : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (discOpens R₀)] W j) ∧
      (∀ (ρ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
        {x : EuclideanSpace ℝ (Fin 2)}, x ∈ discOpens R₀ → W 0 (ρ x) = W 0 x) ∧
      (∀ x ∈ discOpens R₀, W 0 x ≠ 0) ∧
      ∀ kappa' : ℝ, IsDirichletEigenvalue volume (discOpens R₀) (fun _ => 1) 0 0 kappa' ↔
        ∃ j, (xi j) ^ 2 = kappa' := by
  refine (exists_discDirichletSpectrum hR₀).elim fun b h => h.elim fun xi h =>
    h.elim fun u h => h.elim fun W h => ?_
  have hj_pos : 0 < Real.besselJZero 1 := Real.besselJZero_pos le_rfl
  have hle1 : (Real.besselJZero 1 / R₀) ^ 2 ≤ (xi 0) ^ 2 := h.2.2.2.1.2 (picone_poincare_le hR₀)
  obtain ⟨j, hj⟩ := (h.2.2.2.2.2.2.2.2.2.2 ((Real.besselJZero 1 / R₀) ^ 2)).1
    (isDirichletEigenvalue_firstBesselZero_div hR₀)
  have hxi0_eq : xi 0 = Real.besselJZero 1 / R₀ := by
    have h1 := congrArg Real.sqrt (le_antisymm
      (hj ▸ pow_le_pow_left₀ h.1.le (h.2.1 (Nat.zero_le j)) 2) hle1)
    rwa [Real.sqrt_sq h.1.le, Real.sqrt_sq (div_pos hj_pos hR₀).le] at h1
  have hu0_ne : u 0 ≠ 0 := fun h0 => by
    have hnorm := b.orthonormal.norm_eq_one 0
    rw [← h.2.2.2.2.1 0, h0, ← W1p0.valueL_apply, map_zero, norm_zero] at hnorm; norm_num at hnorm
  have hground := isRadial_groundState hR₀ (h.2.2.2.2.2.2.1 0) (h.2.2.2.2.2.2.2.1 0)
    (fun v => by simpa only [hxi0_eq] using h.2.2.2.2.2.1 0 v)
  exact ⟨b, xi, u, W, hxi0_eq, hj_pos, h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    hground.1, hground.2 hu0_ne, h.2.2.2.2.2.2.2.2.2.2⟩
end Papers.arxiv_2311_18308
