module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. Burby, "Variable-moment fluid
   closures with Hamiltonian structure", arXiv:2308.02733 (v1),
   https://arxiv.org/abs/2308.02733. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02733.StabilityAndDataDriven
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour
import Mathlib.Tactic

/-!
# 1D Linearized Bohm-Gross Dispersion and Stability for the $m_0 = 2$ Closure

This module formalizes the stationary homogeneous equilibria and one-dimensional ($N = 1$)
linearized Fourier dispersion and stability analysis of the $m_0 = 2$ Hamiltonian fluid closure
`\eqref{2o_one}`–`\eqref{2o_four}` from J. W. Burby, *"Variable-moment fluid closures with
Hamiltonian structure"* (`arXiv:2308.02733v1`). All theorems are proved under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2308.02733».m2_homogeneous_equilibrium_is_stationary`:
  verification that constant $(\psi, n, \bm{P}, \mathbb{S}) = (0, n_0, 0, \mathbb{S}_0)$ with
  zero potential $V = 0$ solves `\eqref{2o_one}`–`\eqref{2o_four}` and `HoldsPoissonEq`.
* `Papers.«arxiv-2308.02733».m2LinearizedFourierMatrix`,
  `Papers.«arxiv-2308.02733».linearized_pde_iff_fourier_eigenmode`,
  `Papers.«arxiv-2308.02733».m2Linearized_eigenvalue_iff_dispersion`:
  the $4 \times 4$ linearized Fourier operator obtained by differentiating complex plane-wave
  perturbations $e^{\lambda t + i k q}$ in the linearized 1D `\eqref{2o_one}`–`\eqref{2o_four}`
  and Poisson equations, and its quartic dispersion relation
  $\lambda^4 + \omega_p^2 \lambda^2 - 3 \omega_p^2 v_{\mathrm{th}}^2 k^2 = 0$.
* `Papers.«arxiv-2308.02733».bohmGrossFreqSq`, `Papers.«arxiv-2308.02733».growthRateSq`,
  `Papers.«arxiv-2308.02733».m2_positive_S0_spectrum`,
  `Papers.«arxiv-2308.02733».m2_nonneg_S0_linearly_stable_iff`,
  `Papers.«arxiv-2308.02733».growthRate_div_sqrt_abs_tendsto`,
  `Papers.«arxiv-2308.02733».m2_neg_S0_mode_stable_iff`:
  repaired Bohm-Gross frequency and growth rate, full four-eigenvalue spectrum for $S_0 > 0$,
  linear stability characterization for $S_0 \ge 0$ and mode-dependent stability for $S_0 < 0$,
  and $\Theta(\sqrt{|k|})$ high-wavenumber growth rate.
* `Papers.«arxiv-2308.02733».erratum_bohmGross_paper_coeff_four_false`,
  `Papers.«arxiv-2308.02733».erratum_neg_S0_high_k_unstable`:
  explicit counterexamples to the printed `4` radicand coefficient and unconditional $S_0 < 0$
  stability claim.

## Source correspondence

* Section 5, lines 596–605: Stationary homogeneous equilibria of Eqs. (13)–(16),
  1D linearized Fourier dispersion relation, Bohm-Gross frequency $\omega^2$, growth rate
  $\gamma^2$, $\gamma = O(\sqrt{|k|})$ ill-posedness, and linear stability regimes.
-/

@[expose] public section

namespace Papers.arxiv_2308_02733

open Complex Filter Finset Function Matrix MeasureTheory
open scoped Topology

/-! ### Stationary Homogeneous Equilibria of `\eqref{2o_one}`–`\eqref{2o_four}` -/

private theorem spatialDiv_eq {N : ℕ} (u : VecField N) (q : ConfigSpace N) :
    spatialDiv u q = ∑ i : Fin N, spatialPartial i (u i) q := rfl

private theorem tensorDiv2_eq {N : ℕ} (S : MatField N) (q : ConfigSpace N) (i : Fin N) :
    tensorDiv2 S q i = ∑ j : Fin N, spatialPartial j (fun x ↦ S j i x) q := rfl

private theorem tensorDiv3_eq {N : ℕ} (T : Rank3Field N) (q : ConfigSpace N) (i j : Fin N) :
    tensorDiv3 T q i j = ∑ k : Fin N, spatialPartial k (fun x ↦ T k i j x) q := rfl

/-- Any spatially constant state $(\psi, n, \bm{P}, \mathbb{S}) = (0, n_0, 0, \mathbb{S}_0)$ with
zero electrostatic potential $\hat{V}(n_0) = 0$ is a stationary solution of the $m_0 = 2$
closure `\eqref{2o_one}`–`\eqref{2o_four}` and solves the Poisson equation `HoldsPoissonEq`
with neutralizing background density $n_0$ for any constant velocity-space distribution with total
density $n_0$. -/
theorem m2_homogeneous_equilibrium_is_stationary {N : ℕ} (m e n₀ : ℝ)
    (S₀ : Fin N → Fin N → ℝ)
    (f_eq : PhaseSpace N → ℝ) (hf_density : ∀ q, (∫ p : ConfigSpace N, f_eq (q, p)) = n₀) :
    let ψ : ℝ → ScalarField N := fun _ _ ↦ 0
    let n : ℝ → ScalarField N := fun _ _ ↦ n₀
    let P : ℝ → VecField N := fun _ _ _ ↦ 0
    let S : ℝ → MatField N := fun _ i j _ ↦ S₀ i j
    let V : ℝ → ScalarField N := fun _ _ ↦ 0
    let v : ℝ → VecField N := fun t i q ↦ -m⁻¹ * spatialPartial i (ψ t) q
    let T : ℝ → Rank3Field N := fun t ↦ thirdMomentClosureRaw m (n t) (P t) (v t) (S t)
    (∀ t q,
      timePartial ψ t q =
        (1 / 2) * m * (∑ i : Fin N, (v t i q) ^ 2) + e * V t q) ∧
      HoldsDensityHierarchyEq m n P ∧
      HoldsMomentumHierarchyEq m e n V P S ∧
      HoldsMomentumFluxHierarchyEq m e V P S T ∧
      HoldsPoissonEq e n₀ (fun _ ↦ f_eq) V := by
  intro ψ n P S V v T
  have hv0 : ∀ t i q, v t i q = 0 := fun t i q ↦ by
    simp [v, ψ, spatialPartial_const]
  have hV_deriv : ∀ t i q, spatialPartial i (V t) q = 0 := fun t i q ↦ by
    simp [V, spatialPartial_const]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t q
    simp only [ψ, timePartial_const, hv0, sq, mul_zero, sum_const_zero, V]
    ring
  · intro t q
    rw [spatialDiv_eq]
    simp [n, P, spatialPartial_const]
  · intro t i q
    rw [tensorDiv2_eq]
    simp [P, S, spatialPartial_const, hV_deriv]
  · intro t i j q
    have hT_const : ∀ k x, T t k i j x = 0 := fun k x ↦ by
      simp [T, thirdMomentClosureRaw, vecMatSymmProd, vecVecVecSymmProd, vecCubeProd, hv0]
    have hT_div : tensorDiv3 (T t) q i j = 0 := by
      rw [tensorDiv3_eq]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hfn : (fun x ↦ T t k i j x) = fun _ ↦ 0 := funext (hT_const k)
      rw [hfn, spatialPartial_const]
    simp [S, P, hT_div, hV_deriv]
  · intro t q
    have hlap : spatialLaplacian (V t) q = 0 := by
      simp only [spatialLaplacian_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hfn : spatialPartial i (V t) = fun _ ↦ 0 := funext (hV_deriv t i)
      rw [hfn, spatialPartial_const]
    rw [hlap, hf_density q]
    ring

/-! ### 1D Linearized Plane-Wave PDE and Dispersion Relation -/

/-- Complex 1D ($N = 1$) linearized Fourier matrix $A(k) \in M_4(\mathbb{C})$ governing plane-wave
perturbations $\delta(\psi, n, P, S) = \hat{\delta}\, e^{\lambda t + i k q}$ around the homogeneous
equilibrium $(0, n_0, 0, S_0)$ for $k \ne 0$:
* $\lambda \hat{\psi} = \frac{4\pi e^2}{k^2} \hat{n}$,
* $\lambda \hat{n} = -\frac{i k}{m} \hat{P}$,
* $\lambda \hat{P} = -\frac{4\pi i e^2 n_0}{k} \hat{n} - \frac{i k}{m} \hat{S}$,
* $\lambda \hat{S} = -\frac{3 k^2 S_0}{m} \hat{\psi}$. -/
noncomputable def m2LinearizedFourierMatrix (m e n₀ S₀ k : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, (4 * Real.pi * e ^ 2 / k ^ 2 : ℂ), 0, 0;
     0, 0, -(Complex.I * k / m), 0;
     0, -(Complex.I * (4 * Real.pi * e ^ 2 * n₀ / k)), 0, -(Complex.I * k / m);
     -((3 * k ^ 2 * S₀ / m : ℂ)), 0, 0, 0]

/-- Square of the 1D plasma frequency $\omega_p^2 = \frac{4\pi e^2 n_0}{m}$. -/
noncomputable def plasmaFreqSq (m e n₀ : ℝ) : ℝ :=
  4 * Real.pi * e ^ 2 * n₀ / m

/-- Square of the 1D thermal velocity $v_{\mathrm{th}}^2 = \frac{S_0}{m^2 n_0}$. -/
noncomputable def thermalVelSq (m n₀ S₀ : ℝ) : ℝ :=
  S₀ / (m ^ 2 * n₀)

private theorem hasDerivAt_planeWave (c lam k : ℂ) (t q : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * Complex.exp (lam * s + Complex.I * k * q))
      (lam * (c * Complex.exp (lam * t + Complex.I * k * q))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ lam * (s : ℂ) + Complex.I * k * (q : ℂ)) lam t := by
    have hid : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    convert (hid.const_mul lam).add_const (Complex.I * k * (q : ℂ)) using 1
    ring
  convert hlin.cexp.const_mul c using 1
  ring

private theorem hasDerivAt_planeWave_q (c lam k : ℂ) (t q : ℝ) :
    HasDerivAt (fun x : ℝ ↦ c * Complex.exp (lam * t + Complex.I * k * x))
      ((Complex.I * k) * (c * Complex.exp (lam * t + Complex.I * k * q))) q := by
  have hlin : HasDerivAt (fun x : ℝ ↦ lam * (t : ℂ) + Complex.I * k * (x : ℂ))
      (Complex.I * k) q := by
    have hid : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 q := by
      simpa using (hasDerivAt_id q).ofReal_comp
    convert ((hid.const_mul (Complex.I * k)).const_add (lam * (t : ℂ))) using 1
    ring
  convert hlin.cexp.const_mul c using 1
  ring

private theorem hasDerivAt_planeWave_qq (c lam k : ℂ) (t q : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦
        deriv (fun y : ℝ ↦ c * Complex.exp (lam * t + Complex.I * k * y)) x)
      (-(k ^ 2) * (c * Complex.exp (lam * t + Complex.I * k * q))) q := by
  have hfn : (fun x : ℝ ↦ deriv (fun y : ℝ ↦ c * Complex.exp (lam * t + Complex.I * k * y)) x) =
      fun x : ℝ ↦ ((Complex.I * k) * c) * Complex.exp (lam * t + Complex.I * k * x) := by
    funext x
    rw [(hasDerivAt_planeWave_q c lam k t x).deriv]
    ring
  rw [hfn]
  have hd := hasDerivAt_planeWave_q ((Complex.I * k) * c) lam k t q
  convert hd using 1
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc
    -(k ^ 2) * (c * Complex.exp (lam * t + Complex.I * k * q))
        = (Complex.I * Complex.I) * k ^ 2 * (c * Complex.exp (lam * t + Complex.I * k * q)) := by
          rw [hI]; ring
    _ = (Complex.I * k) * (Complex.I * k * c * Complex.exp (lam * t + Complex.I * k * q)) := by
          ring

/-- **Genuine 1D PDE-to-matrix equivalence**: for $m \ne 0$ and $k \ne 0$, complex plane-wave
perturbations $(\delta\psi, \delta n, \delta P, \delta S)(t, q) =
(\hat{\psi}, \hat{n}, \hat{P}, \hat{S})\, e^{\lambda t + i k q}$ together with the Poisson
perturbation $\delta V(t, q) = \hat{V}\, e^{\lambda t + i k q}$ satisfy the linearized 1D system
`\eqref{2o_one}`–`\eqref{2o_four}` and linearized Poisson equation $-\partial_q^2 \delta V =
4\pi e\,\delta n$ (with $\delta v = -m^{-1} \partial_q \delta\psi$ and
$\delta\mathcal{T} = 3 m S_0 \delta v$) if and only if
$\hat{V} = \frac{4\pi e}{k^2} \hat{n}$ and the amplitude vector
$v = (\hat{\psi}, \hat{n}, \hat{P}, \hat{S})^T \in \mathbb{C}^4$ is an eigenvector of
`m2LinearizedFourierMatrix m e n₀ S₀ k` with eigenvalue $\lambda$. -/
theorem linearized_pde_iff_fourier_eigenmode (m e n₀ S₀ k : ℝ) (hm : m ≠ 0) (hk : k ≠ 0)
    (lam : ℂ) (ψ_hat n_hat P_hat S_hat V_hat : ℂ) :
    let E : ℝ → ℝ → ℂ := fun t q ↦ Complex.exp (lam * t + Complex.I * k * q)
    let δψ : ℝ → ℝ → ℂ := fun t q ↦ ψ_hat * E t q
    let δn : ℝ → ℝ → ℂ := fun t q ↦ n_hat * E t q
    let δP : ℝ → ℝ → ℂ := fun t q ↦ P_hat * E t q
    let δS : ℝ → ℝ → ℂ := fun t q ↦ S_hat * E t q
    let δV : ℝ → ℝ → ℂ := fun t q ↦ V_hat * E t q
    let δv : ℝ → ℝ → ℂ := fun t q ↦ -(m : ℂ)⁻¹ * deriv (fun x ↦ δψ t x) q
    let δT : ℝ → ℝ → ℂ := fun t q ↦ 3 * (m : ℂ) * (S₀ : ℂ) * δv t q
    ((∀ t q,
      deriv (fun s ↦ δψ s q) t = (e : ℂ) * δV t q ∧
      deriv (fun s ↦ δn s q) t + (m : ℂ)⁻¹ * deriv (fun x ↦ δP t x) q = 0 ∧
      deriv (fun s ↦ δP s q) t + (m : ℂ)⁻¹ * deriv (fun x ↦ δS t x) q =
        -(e : ℂ) * (n₀ : ℂ) * deriv (fun x ↦ δV t x) q ∧
      deriv (fun s ↦ δS s q) t + (m : ℂ)⁻¹ * deriv (fun x ↦ δT t x) q = 0 ∧
      -deriv (fun x ↦ deriv (fun y ↦ δV t y) x) q = 4 * (Real.pi : ℂ) * (e : ℂ) * δn t q)) ↔
      (V_hat = (4 * (Real.pi : ℂ) * (e : ℂ) / (k : ℂ) ^ 2) * n_hat ∧
        m2LinearizedFourierMatrix m e n₀ S₀ k *ᵥ ![ψ_hat, n_hat, P_hat, S_hat] =
          lam • ![ψ_hat, n_hat, P_hat, S_hat]) := by
  intro E δψ δn δP δS δV δv δT
  have hdt (c : ℂ) (t q : ℝ) :
      deriv (fun s ↦ c * E s q) t = (lam * c) * E t q := by
    rw [(hasDerivAt_planeWave c lam k t q).deriv]
    ring
  have hdq (c : ℂ) (t q : ℝ) :
      deriv (fun x ↦ c * E t x) q = ((Complex.I * k) * c) * E t q := by
    rw [(hasDerivAt_planeWave_q c lam k t q).deriv]
    ring
  have hdv (t q : ℝ) :
      δv t q = (-(m : ℂ)⁻¹ * (Complex.I * k) * ψ_hat) * E t q := by
    simp only [δv, δψ, hdq]
    ring
  have hdT_q (t q : ℝ) :
      deriv (fun x ↦ δT t x) q =
        ((Complex.I * k) * (3 * (m : ℂ) * (S₀ : ℂ) * (-(m : ℂ)⁻¹ * (Complex.I * k) * ψ_hat))) *
          E t q := by
    have hfun : (fun x ↦ δT t x) =
        fun x ↦ (3 * (m : ℂ) * (S₀ : ℂ) * (-(m : ℂ)⁻¹ * (Complex.I * k) * ψ_hat)) * E t x := by
      funext x
      simp only [δT, hdv]
      ring
    rw [hfun, hdq]
  have hdVV (t q : ℝ) :
      -deriv (fun x ↦ deriv (fun y ↦ δV t y) x) q = ((k : ℂ) ^ 2 * V_hat) * E t q := by
    rw [(hasDerivAt_planeWave_qq V_hat lam k t q).deriv]
    ring
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hk2C : (k : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hkC
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  constructor
  · intro hpde
    have h0 := hpde 0 0
    have hE0 : E 0 0 = 1 := by simp [E]
    rcases h0 with ⟨h1, h2, h3, h4, h5⟩
    dsimp only [δV, δn] at h1 h3 h5
    rw [hdt, hE0] at h1
    rw [hdt, hdq, hE0] at h2
    rw [hdt, hdq, hdq, hE0] at h3
    rw [hdt, hdT_q, hE0] at h4
    rw [hdVV, hE0] at h5
    simp only [mul_one] at h1 h2 h3 h4 h5
    have hV : V_hat = (4 * (Real.pi : ℂ) * (e : ℂ) / (k : ℂ) ^ 2) * n_hat := by
      calc
        V_hat = ((k : ℂ) ^ 2 * V_hat) / (k : ℂ) ^ 2 := by field_simp [hk2C]
        _ = (4 * (Real.pi : ℂ) * (e : ℂ) * n_hat) / (k : ℂ) ^ 2 := by rw [h5]
        _ = (4 * (Real.pi : ℂ) * (e : ℂ) / (k : ℂ) ^ 2) * n_hat := by ring
    refine ⟨hV, ?_⟩
    have hr0 :
        (m2LinearizedFourierMatrix m e n₀ S₀ k *ᵥ ![ψ_hat, n_hat, P_hat, S_hat]) 0 =
          (lam • ![ψ_hat, n_hat, P_hat, S_hat]) 0 := by
      simp only [mulVec, dotProduct, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul,
        m2LinearizedFourierMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
      rw [hV] at h1
      linear_combination (norm := ring) -h1
    have hr1 :
        (m2LinearizedFourierMatrix m e n₀ S₀ k *ᵥ ![ψ_hat, n_hat, P_hat, S_hat]) 1 =
          (lam • ![ψ_hat, n_hat, P_hat, S_hat]) 1 := by
      simp only [mulVec, dotProduct, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul,
        m2LinearizedFourierMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
      linear_combination (norm := ring) -h2
    have hr2 :
        (m2LinearizedFourierMatrix m e n₀ S₀ k *ᵥ ![ψ_hat, n_hat, P_hat, S_hat]) 2 =
          (lam • ![ψ_hat, n_hat, P_hat, S_hat]) 2 := by
      simp only [mulVec, dotProduct, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul,
        m2LinearizedFourierMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
      rw [hV] at h3
      have h_rhs : -(e : ℂ) * (n₀ : ℂ) *
          (Complex.I * (k : ℂ) * (4 * (Real.pi : ℂ) * (e : ℂ) / (k : ℂ) ^ 2 * n_hat)) =
          -(Complex.I * (4 * (Real.pi : ℂ) * (e : ℂ) ^ 2 * (n₀ : ℂ) / (k : ℂ))) * n_hat := by
        field_simp [hkC]
      linear_combination (norm := ring) -(h3.trans h_rhs)
    have hr3 :
        (m2LinearizedFourierMatrix m e n₀ S₀ k *ᵥ ![ψ_hat, n_hat, P_hat, S_hat]) 3 =
          (lam • ![ψ_hat, n_hat, P_hat, S_hat]) 3 := by
      simp only [mulVec, dotProduct, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul,
        m2LinearizedFourierMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
      have h4' :
          lam * S_hat + (m : ℂ)⁻¹ *
            ((Complex.I * k) *
              (3 * (m : ℂ) * (S₀ : ℂ) * (-(m : ℂ)⁻¹ * (Complex.I * k) * ψ_hat))) =
          lam * S_hat + (3 * (k : ℂ) ^ 2 * (S₀ : ℂ) / (m : ℂ)) * ψ_hat := by
        calc
          lam * S_hat + (m : ℂ)⁻¹ *
              ((Complex.I * k) *
                (3 * (m : ℂ) * (S₀ : ℂ) * (-(m : ℂ)⁻¹ * (Complex.I * k) * ψ_hat)))
              = lam * S_hat - (Complex.I * Complex.I) * (3 * (k : ℂ) ^ 2 * (S₀ : ℂ) *
                  ((m : ℂ) * (m : ℂ)⁻¹) * (m : ℂ)⁻¹ * ψ_hat) := by ring
          _ = lam * S_hat + 3 * (k : ℂ) ^ 2 * (S₀ : ℂ) * ((m : ℂ) * (m : ℂ)⁻¹) *
                (m : ℂ)⁻¹ * ψ_hat := by rw [hI2]; ring
          _ = lam * S_hat + (3 * (k : ℂ) ^ 2 * (S₀ : ℂ) / (m : ℂ)) * ψ_hat := by
                rw [mul_inv_cancel₀ hmC, mul_one]; ring
      rw [h4'] at h4
      linear_combination (norm := ring) -h4
    funext i
    fin_cases i <;> assumption
  · rintro ⟨hV, heig⟩ t q
    have hr0 := congrFun heig 0
    have hr1 := congrFun heig 1
    have hr2 := congrFun heig 2
    have hr3 := congrFun heig 3
    simp only [m2LinearizedFourierMatrix, mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, smul_eq_mul,
      zero_mul, add_zero, zero_add] at hr0 hr1 hr2 hr3
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hdt]
      simp only [δV]
      rw [hV, ← hr0]
      ring
    · rw [hdt, hdq]
      have h2' : lam * n_hat + (m : ℂ)⁻¹ * (Complex.I * (k : ℂ) * P_hat) = 0 := by
        linear_combination (norm := ring) -hr1
      calc
        lam * n_hat * E t q + (m : ℂ)⁻¹ * (Complex.I * (k : ℂ) * P_hat * E t q)
            = (lam * n_hat + (m : ℂ)⁻¹ * (Complex.I * (k : ℂ) * P_hat)) * E t q := by ring
        _ = 0 := by rw [h2', zero_mul]
    · rw [hdt, hdq, hdq, hV]
      have h3' : lam * P_hat + (m : ℂ)⁻¹ * (Complex.I * (k : ℂ) * S_hat) =
          -(e : ℂ) * (n₀ : ℂ) * (Complex.I * (k : ℂ) *
            (4 * (Real.pi : ℂ) * (e : ℂ) / (k : ℂ) ^ 2 * n_hat)) := by
        calc
          lam * P_hat + (m : ℂ)⁻¹ * (Complex.I * (k : ℂ) * S_hat)
              = -(Complex.I * (4 * (Real.pi : ℂ) * (e : ℂ) ^ 2 * (n₀ : ℂ) / (k : ℂ)) *
                  n_hat) := by
                linear_combination (norm := ring) -hr2
          _ = -(e : ℂ) * (n₀ : ℂ) * (Complex.I * (k : ℂ) *
                (4 * (Real.pi : ℂ) * (e : ℂ) / (k : ℂ) ^ 2 * n_hat)) := by
                field_simp [hkC]
      calc
        lam * P_hat * E t q + (m : ℂ)⁻¹ * (Complex.I * (k : ℂ) * S_hat * E t q)
            = (lam * P_hat + (m : ℂ)⁻¹ * (Complex.I * (k : ℂ) * S_hat)) * E t q := by ring
        _ = (-(e : ℂ) * (n₀ : ℂ) * (Complex.I * (k : ℂ) *
              (4 * (Real.pi : ℂ) * (e : ℂ) / (k : ℂ) ^ 2 * n_hat))) * E t q := by rw [h3']
        _ = -(e : ℂ) * (n₀ : ℂ) * (Complex.I * (k : ℂ) *
              (4 * (Real.pi : ℂ) * (e : ℂ) / (k : ℂ) ^ 2 * n_hat) * E t q) := by ring
    · rw [hdt, hdT_q]
      have h4' : lam * S_hat + (m : ℂ)⁻¹ *
          (Complex.I * (k : ℂ) *
            (3 * (m : ℂ) * (S₀ : ℂ) * (-(m : ℂ)⁻¹ * (Complex.I * k) * ψ_hat))) =
          0 := by
        calc
          lam * S_hat + (m : ℂ)⁻¹ *
              (Complex.I * (k : ℂ) *
                (3 * (m : ℂ) * (S₀ : ℂ) * (-(m : ℂ)⁻¹ * (Complex.I * k) * ψ_hat)))
              = lam * S_hat - (Complex.I * Complex.I) * (3 * (k : ℂ) ^ 2 * (S₀ : ℂ) *
                  ((m : ℂ) * (m : ℂ)⁻¹) * (m : ℂ)⁻¹ * ψ_hat) := by ring
          _ = lam * S_hat + (3 * (k : ℂ) ^ 2 * (S₀ : ℂ) / (m : ℂ)) * ψ_hat := by
                rw [hI2, mul_inv_cancel₀ hmC, mul_one]; ring
          _ = 0 := by linear_combination (norm := ring) -hr3
      calc
        lam * S_hat * E t q + (m : ℂ)⁻¹ *
            ((Complex.I * (k : ℂ)) *
              (3 * (m : ℂ) * (S₀ : ℂ) * (-(m : ℂ)⁻¹ * (Complex.I * k) * ψ_hat)) * E t q)
            = (lam * S_hat + (m : ℂ)⁻¹ *
                (Complex.I * (k : ℂ) *
                  (3 * (m : ℂ) * (S₀ : ℂ) * (-(m : ℂ)⁻¹ * (Complex.I * k) * ψ_hat)))) *
                E t q := by ring
        _ = 0 := by rw [h4', zero_mul]
    · rw [hdVV, hV]
      calc
        (k : ℂ) ^ 2 * (4 * (Real.pi : ℂ) * (e : ℂ) / (k : ℂ) ^ 2 * n_hat) * E t q
            = 4 * (Real.pi : ℂ) * (e : ℂ) * (n_hat * E t q) := by
              field_simp [hk2C]
        _ = 4 * (Real.pi : ℂ) * (e : ℂ) * δn t q := rfl

private theorem det_lambda_sub_m2Linearized (m e n₀ S₀ k : ℝ) (hm : m ≠ 0) (hk : k ≠ 0)
    (lam : ℂ) :
    (lam • (1 : Matrix (Fin 4) (Fin 4) ℂ) - m2LinearizedFourierMatrix m e n₀ S₀ k).det =
      lam ^ 4 + (plasmaFreqSq m e n₀ : ℂ) * lam ^ 2 -
        3 * (4 * (Real.pi : ℂ) * (e : ℂ) ^ 2 * (S₀ : ℂ) / (m : ℂ) ^ 3) * (k : ℂ) ^ 2 := by
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [Matrix.det_fin_four]
  simp only [m2LinearizedFourierMatrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.reduceEq, ite_true, ite_false,
    mul_one, mul_zero, sub_zero, zero_sub]
  push_cast [plasmaFreqSq]
  have h_eq :
      lam * (lam * (lam * lam) - - -(Complex.I * ↑k / ↑m) *
          (- -(Complex.I * (4 * ↑Real.pi * ↑e ^ 2 * ↑n₀ / ↑k)) * lam) + 0) -
        -(4 * ↑Real.pi * ↑e ^ 2 / ↑k ^ 2) *
          (0 * (lam * lam) - - -(Complex.I * ↑k / ↑m) *
            (0 * lam - - -(Complex.I * ↑k / ↑m) * - -(3 * ↑k ^ 2 * ↑S₀ / ↑m)) +
            0 * -(lam * - -(3 * ↑k ^ 2 * ↑S₀ / ↑m))) +
        0 * (0 * (- -(Complex.I * (4 * ↑Real.pi * ↑e ^ 2 * ↑n₀ / ↑k)) * lam) -
            lam * (0 * lam - - -(Complex.I * ↑k / ↑m) * - -(3 * ↑k ^ 2 * ↑S₀ / ↑m)) +
            0 * -(- -(Complex.I * (4 * ↑Real.pi * ↑e ^ 2 * ↑n₀ / ↑k)) *
              - -(3 * ↑k ^ 2 * ↑S₀ / ↑m))) -
        0 * (-(lam * -(lam * - -(3 * ↑k ^ 2 * ↑S₀ / ↑m))) +
            - -(Complex.I * ↑k / ↑m) * -(- -(Complex.I * (4 * ↑Real.pi * ↑e ^ 2 * ↑n₀ / ↑k)) *
              - -(3 * ↑k ^ 2 * ↑S₀ / ↑m)))
        = lam ^ 4 - Complex.I ^ 2 * (4 * ↑Real.pi * ↑e ^ 2 * ↑n₀ / ↑m) * lam ^ 2 +
            Complex.I ^ 2 * (3 * (4 * ↑Real.pi * ↑e ^ 2 * ↑S₀ / ↑m ^ 3) * ↑k ^ 2) := by
    field_simp [hmC, hkC]; ring
  rw [h_eq, hI2]
  ring

/-- **Dispersion relation equivalence**: for $m \ne 0$, $n_0 \ne 0$, and $k \ne 0$,
$\lambda \in \mathbb{C}$ is an eigenvalue of `m2LinearizedFourierMatrix m e n₀ S₀ k` if and only
if $\lambda^4 + \omega_p^2 \lambda^2 - 3 \omega_p^2 v_{\mathrm{th}}^2 k^2 = 0$. -/
theorem m2Linearized_eigenvalue_iff_dispersion (m e n₀ S₀ k : ℝ)
    (hm : m ≠ 0) (hn₀ : n₀ ≠ 0) (hk : k ≠ 0) (lam : ℂ) :
    (∃ v : Fin 4 → ℂ, v ≠ 0 ∧ m2LinearizedFourierMatrix m e n₀ S₀ k *ᵥ v = lam • v) ↔
      lam ^ 4 + (plasmaFreqSq m e n₀ : ℂ) * lam ^ 2 -
        3 * (plasmaFreqSq m e n₀ : ℂ) * (thermalVelSq m n₀ S₀ : ℂ) * (k : ℂ) ^ 2 = 0 := by
  have h1 : (∃ v : Fin 4 → ℂ, v ≠ 0 ∧ m2LinearizedFourierMatrix m e n₀ S₀ k *ᵥ v = lam • v) ↔
      ∃ v ≠ 0,
        (lam • (1 : Matrix (Fin 4) (Fin 4) ℂ) - m2LinearizedFourierMatrix m e n₀ S₀ k) *ᵥ v =
          0 := by
    refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm]
  rw [h1, Matrix.exists_mulVec_eq_zero_iff, det_lambda_sub_m2Linearized m e n₀ S₀ k hm hk lam]
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have hnC : (n₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn₀
  have hterm :
      3 * (4 * (Real.pi : ℂ) * (e : ℂ) ^ 2 * (S₀ : ℂ) / (m : ℂ) ^ 3) * (k : ℂ) ^ 2 =
        3 * (plasmaFreqSq m e n₀ : ℂ) * (thermalVelSq m n₀ S₀ : ℂ) * (k : ℂ) ^ 2 := by
    push_cast [plasmaFreqSq, thermalVelSq]
    field_simp [hmC, hnC]
  rw [hterm]

/-! ### Bohm-Gross Frequency, Growth Rate, Stability, and Source Discrepancies -/

/-- Repaired squared Bohm-Gross oscillation frequency (Section 5, line 598 with exact factor `12`):
$\omega^2 = \omega_p^2 \left(\frac{1}{2} + \frac{1}{2} \sqrt{1 + 12 v_{\mathrm{th}}^2 k^2 /
\omega_p^2}\right)$. -/
noncomputable def bohmGrossFreqSq (m e n₀ S₀ k : ℝ) : ℝ :=
  let wp2 := plasmaFreqSq m e n₀
  let vth2 := thermalVelSq m n₀ S₀
  wp2 * (1 / 2 + (1 / 2) * √(1 + 12 * vth2 * k ^ 2 / wp2))

/-- Repaired squared exponential growth rate (Section 5, line 602 with exact factor `12`):
$\gamma^2 = -\omega_p^2 \left(\frac{1}{2} - \frac{1}{2} \sqrt{1 + 12 v_{\mathrm{th}}^2 k^2 /
\omega_p^2}\right)$. -/
noncomputable def growthRateSq (m e n₀ S₀ k : ℝ) : ℝ :=
  let wp2 := plasmaFreqSq m e n₀
  let vth2 := thermalVelSq m n₀ S₀
  (-wp2) * (1 / 2 - (1 / 2) * √(1 + 12 * vth2 * k ^ 2 / wp2))

/-- Exponential growth rate $\gamma(k) = \sqrt{\gamma^2(k)}$. -/
noncomputable def growthRate (m e n₀ S₀ k : ℝ) : ℝ :=
  √(growthRateSq m e n₀ S₀ k)

theorem bohmGrossFreqSq_pos {m e n₀ S₀ k : ℝ} (hm : 0 < m) (he : e ≠ 0) (hn₀ : 0 < n₀)
    (hS₀ : 0 ≤ S₀) :
    0 < bohmGrossFreqSq m e n₀ S₀ k := by
  have hwp : 0 < plasmaFreqSq m e n₀ := by
    unfold plasmaFreqSq
    positivity
  have hvth : 0 ≤ thermalVelSq m n₀ S₀ := by
    unfold thermalVelSq
    positivity
  have hdisc : 1 ≤ 1 + 12 * thermalVelSq m n₀ S₀ * k ^ 2 / plasmaFreqSq m e n₀ := by
    have hnn : 0 ≤ 12 * thermalVelSq m n₀ S₀ * k ^ 2 / plasmaFreqSq m e n₀ := by positivity
    linarith
  have hsqrt : 1 ≤ √(1 + 12 * thermalVelSq m n₀ S₀ * k ^ 2 / plasmaFreqSq m e n₀) := by
    simpa using Real.sqrt_le_sqrt hdisc
  unfold bohmGrossFreqSq
  dsimp only
  nlinarith

theorem growthRateSq_pos {m e n₀ S₀ k : ℝ} (hm : 0 < m) (he : e ≠ 0) (hn₀ : 0 < n₀)
    (hS₀ : 0 < S₀) (hk : k ≠ 0) :
    0 < growthRateSq m e n₀ S₀ k := by
  have hwp : 0 < plasmaFreqSq m e n₀ := by
    unfold plasmaFreqSq
    positivity
  have hvth : 0 < thermalVelSq m n₀ S₀ := by
    unfold thermalVelSq
    positivity
  have hdisc : 1 < 1 + 12 * thermalVelSq m n₀ S₀ * k ^ 2 / plasmaFreqSq m e n₀ := by
    have hpos : 0 < 12 * thermalVelSq m n₀ S₀ * k ^ 2 / plasmaFreqSq m e n₀ := by positivity
    linarith
  have hsqrt : 1 < √(1 + 12 * thermalVelSq m n₀ S₀ * k ^ 2 / plasmaFreqSq m e n₀) := by
    simpa using Real.sqrt_lt_sqrt zero_le_one hdisc
  unfold growthRateSq
  dsimp only
  have hfac :
      0 < (1 / 2) * √(1 + 12 * thermalVelSq m n₀ S₀ * k ^ 2 / plasmaFreqSq m e n₀) - 1 / 2 := by
    linarith
  have hneg : (-plasmaFreqSq m e n₀) *
      (1 / 2 - (1 / 2) * √(1 + 12 * thermalVelSq m n₀ S₀ * k ^ 2 / plasmaFreqSq m e n₀)) =
      plasmaFreqSq m e n₀ *
      ((1 / 2) * √(1 + 12 * thermalVelSq m n₀ S₀ * k ^ 2 / plasmaFreqSq m e n₀) - 1 / 2) := by
    ring
  rw [hneg]
  exact mul_pos hwp hfac

/-- **Full 4-eigenvalue spectrum for $S_0 > 0$**: when $m > 0$, $e \ne 0$, $n_0 > 0$, $S_0 > 0$,
and $k \ne 0$, a complex number $\lambda$ is an eigenvalue of
`m2LinearizedFourierMatrix m e n₀ S₀ k` if and only if
$\lambda \in \{i\omega, -i\omega, \gamma, -\gamma\}$, where
$\omega = \sqrt{\mathrm{bohmGrossFreqSq}}$ and $\gamma = \sqrt{\mathrm{growthRateSq}}$. -/
theorem m2_positive_S0_spectrum (m e n₀ S₀ k : ℝ) (hm : 0 < m) (he : e ≠ 0) (hn₀ : 0 < n₀)
    (hS₀ : 0 < S₀) (hk : k ≠ 0) (lam : ℂ) :
    (∃ v : Fin 4 → ℂ, v ≠ 0 ∧ m2LinearizedFourierMatrix m e n₀ S₀ k *ᵥ v = lam • v) ↔
      lam = Complex.I * (√(bohmGrossFreqSq m e n₀ S₀ k) : ℂ) ∨
        lam = -(Complex.I * (√(bohmGrossFreqSq m e n₀ S₀ k) : ℂ)) ∨
        lam = (√(growthRateSq m e n₀ S₀ k) : ℂ) ∨
        lam = -(√(growthRateSq m e n₀ S₀ k) : ℂ) := by
  rw [m2Linearized_eigenvalue_iff_dispersion m e n₀ S₀ k hm.ne' hn₀.ne' hk lam]
  let wp2 := plasmaFreqSq m e n₀
  let vth2 := thermalVelSq m n₀ S₀
  let bg2 := bohmGrossFreqSq m e n₀ S₀ k
  let gr2 := growthRateSq m e n₀ S₀ k
  have hwp_pos : 0 < wp2 := by unfold wp2 plasmaFreqSq; positivity
  have hvth_pos : 0 < vth2 := by unfold vth2 thermalVelSq; positivity
  have hdisc_nn : 0 ≤ 1 + 12 * vth2 * k ^ 2 / wp2 := by positivity
  have hsq : √(1 + 12 * vth2 * k ^ 2 / wp2) ^ 2 = 1 + 12 * vth2 * k ^ 2 / wp2 :=
    Real.sq_sqrt hdisc_nn
  have hsum : bg2 - gr2 = wp2 := by
    dsimp only [bg2, gr2, bohmGrossFreqSq, growthRateSq]
    ring
  have hprod : bg2 * gr2 = 3 * wp2 * vth2 * k ^ 2 := by
    dsimp only [bg2, gr2, bohmGrossFreqSq, growthRateSq]
    calc
      wp2 * (1 / 2 + (1 / 2) * √(1 + 12 * vth2 * k ^ 2 / wp2)) *
          ((-wp2) * (1 / 2 - (1 / 2) * √(1 + 12 * vth2 * k ^ 2 / wp2)))
          = wp2 ^ 2 * ((√(1 + 12 * vth2 * k ^ 2 / wp2) ^ 2 - 1) / 4) := by ring
      _ = wp2 ^ 2 * (((1 + 12 * vth2 * k ^ 2 / wp2) - 1) / 4) := by rw [hsq]
      _ = 3 * wp2 * vth2 * k ^ 2 := by field_simp [hwp_pos.ne']; ring
  have hbg_pos : 0 < bg2 := bohmGrossFreqSq_pos hm he hn₀ hS₀.le
  have hgr_pos : 0 < gr2 := growthRateSq_pos hm he hn₀ hS₀ hk
  have hpoly :
      lam ^ 4 + (wp2 : ℂ) * lam ^ 2 - 3 * (wp2 : ℂ) * (vth2 : ℂ) * (k : ℂ) ^ 2 =
        (lam ^ 2 + (bg2 : ℂ)) * (lam ^ 2 - (gr2 : ℂ)) := by
    have hsumC : (bg2 : ℂ) - (gr2 : ℂ) = (wp2 : ℂ) := by exact_mod_cast hsum
    have hprodC : (bg2 : ℂ) * (gr2 : ℂ) = 3 * (wp2 : ℂ) * (vth2 : ℂ) * (k : ℂ) ^ 2 := by
      exact_mod_cast hprod
    calc
      lam ^ 4 + (wp2 : ℂ) * lam ^ 2 - 3 * (wp2 : ℂ) * (vth2 : ℂ) * (k : ℂ) ^ 2
          = lam ^ 4 + ((bg2 : ℂ) - (gr2 : ℂ)) * lam ^ 2 - (bg2 : ℂ) * (gr2 : ℂ) := by
            rw [hsumC, hprodC]
      _ = (lam ^ 2 + (bg2 : ℂ)) * (lam ^ 2 - (gr2 : ℂ)) := by ring
  have hbg_sq : (Complex.I * (√bg2 : ℂ)) ^ 2 = -(bg2 : ℂ) := by
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    have hr : (√bg2 : ℂ) ^ 2 = (bg2 : ℂ) := by
      exact_mod_cast Real.sq_sqrt hbg_pos.le
    calc
      (Complex.I * (√bg2 : ℂ)) ^ 2 = Complex.I ^ 2 * (√bg2 : ℂ) ^ 2 := by ring
      _ = -(bg2 : ℂ) := by rw [hI, hr]; ring
  have hgr_sq : (√gr2 : ℂ) ^ 2 = (gr2 : ℂ) := by
    exact_mod_cast Real.sq_sqrt hgr_pos.le
  have hfac1 : lam ^ 2 + (bg2 : ℂ) =
      (lam - Complex.I * (√bg2 : ℂ)) * (lam + Complex.I * (√bg2 : ℂ)) := by
    calc
      lam ^ 2 + (bg2 : ℂ) = lam ^ 2 - (Complex.I * (√bg2 : ℂ)) ^ 2 := by rw [hbg_sq]; ring
      _ = (lam - Complex.I * (√bg2 : ℂ)) * (lam + Complex.I * (√bg2 : ℂ)) := by ring
  have hfac2 : lam ^ 2 - (gr2 : ℂ) = (lam - (√gr2 : ℂ)) * (lam + (√gr2 : ℂ)) := by
    calc
      lam ^ 2 - (gr2 : ℂ) = lam ^ 2 - (√gr2 : ℂ) ^ 2 := by rw [hgr_sq]
      _ = (lam - (√gr2 : ℂ)) * (lam + (√gr2 : ℂ)) := by ring
  change lam ^ 4 + (wp2 : ℂ) * lam ^ 2 - 3 * (wp2 : ℂ) * (vth2 : ℂ) * (k : ℂ) ^ 2 = 0 ↔
    lam = Complex.I * (√bg2 : ℂ) ∨ lam = -(Complex.I * (√bg2 : ℂ)) ∨
      lam = (√gr2 : ℂ) ∨ lam = -(√gr2 : ℂ)
  rw [hpoly, hfac1, hfac2, mul_eq_zero, mul_eq_zero, mul_eq_zero]
  simp only [sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]

/-- **Linear stability characterization for $S_0 \ge 0$ (Section 5, line 596)**:
for $m > 0$, $e \ne 0$, $n_0 > 0$, and $S_0 \ge 0$, every Fourier mode $k \ne 0$ has all
eigenvalues satisfying $\mathrm{Re}\,\lambda \le 0$ if and only if $S_0 = 0$. -/
theorem m2_nonneg_S0_linearly_stable_iff (m e n₀ S₀ : ℝ)
    (hm : 0 < m) (he : e ≠ 0) (hn₀ : 0 < n₀) (hS₀ : 0 ≤ S₀) :
    (∀ k : ℝ, k ≠ 0 → ∀ lam : ℂ,
      (∃ v : Fin 4 → ℂ, v ≠ 0 ∧ m2LinearizedFourierMatrix m e n₀ S₀ k *ᵥ v = lam • v) →
        lam.re ≤ 0) ↔ S₀ = 0 := by
  constructor
  · intro hstab
    by_contra hne
    have hpos : 0 < S₀ := lt_of_le_of_ne hS₀ (Ne.symm hne)
    let γ : ℝ := √(growthRateSq m e n₀ S₀ 1)
    have hγ_pos : 0 < γ := Real.sqrt_pos.mpr (growthRateSq_pos hm he hn₀ hpos one_ne_zero)
    have heig : ∃ v : Fin 4 → ℂ, v ≠ 0 ∧
        m2LinearizedFourierMatrix m e n₀ S₀ 1 *ᵥ v = (γ : ℂ) • v :=
      (m2_positive_S0_spectrum m e n₀ S₀ 1 hm he hn₀ hpos one_ne_zero (γ : ℂ)).mpr
        (Or.inr (Or.inr (Or.inl rfl)))
    have hle := hstab 1 one_ne_zero (γ : ℂ) heig
    simp only [Complex.ofReal_re] at hle
    linarith
  · rintro rfl k hk lam heig
    rw [m2Linearized_eigenvalue_iff_dispersion m e n₀ 0 k hm.ne' hn₀.ne' hk lam] at heig
    have hvth0 : thermalVelSq m n₀ 0 = 0 := by simp [thermalVelSq]
    rw [hvth0, Complex.ofReal_zero] at heig
    have hfac : lam ^ 2 * (lam ^ 2 + (plasmaFreqSq m e n₀ : ℂ)) = 0 := by
      linear_combination heig
    rcases mul_eq_zero.mp hfac with h0 | hosc
    · have hlam : lam = 0 := sq_eq_zero_iff.mp h0
      rw [hlam, Complex.zero_re]
    · have hwp : 0 < plasmaFreqSq m e n₀ := by unfold plasmaFreqSq; positivity
      have hlam2 : lam ^ 2 = -(plasmaFreqSq m e n₀ : ℂ) := eq_neg_of_add_eq_zero_left hosc
      have hre : lam.re ^ 2 - lam.im ^ 2 = -plasmaFreqSq m e n₀ := by
        have := congrArg Complex.re hlam2
        simpa [sq, Complex.mul_re] using this
      have him : 2 * lam.re * lam.im = 0 := by
        have := congrArg Complex.im hlam2
        simp only [sq, Complex.mul_im, Complex.neg_im, Complex.ofReal_im, neg_zero] at this
        linarith
      rcases mul_eq_zero.mp (by linarith : lam.re * lam.im = 0) with hre0 | him0
      · rw [hre0]
      · rw [him0] at hre
        nlinarith [sq_nonneg lam.re]

/-- **High-wavenumber ill-posedness asymptotics (Section 5, line 604)**:
for $m > 0$, $e \ne 0$, $n_0 > 0$, and $S_0 > 0$, the growth rate satisfies
$\gamma(k) / \sqrt{|k|} \to \sqrt{\sqrt{3}\, \omega_p\, v_{\mathrm{th}}}$ as $|k| \to \infty$,
demonstrating $\gamma(k) = \Theta(\sqrt{|k|})$ unbounded growth at high wavenumbers. -/
theorem growthRate_div_sqrt_abs_tendsto (m e n₀ S₀ : ℝ)
    (hm : 0 < m) (he : e ≠ 0) (hn₀ : 0 < n₀) (hS₀ : 0 < S₀) :
    Tendsto
      (fun k : ℝ ↦ growthRate m e n₀ S₀ k / √(|k|))
      (Filter.comap abs atTop)
      (𝓝 (√(√3 * √(plasmaFreqSq m e n₀) * √(thermalVelSq m n₀ S₀)))) := by
  let wp2 := plasmaFreqSq m e n₀
  let vth2 := thermalVelSq m n₀ S₀
  have hwp : 0 < wp2 := by unfold wp2 plasmaFreqSq; positivity
  have hvth : 0 < vth2 := by unfold vth2 thermalVelSq; positivity
  let L : Filter ℝ := Filter.comap abs atTop
  have h_abs_atTop : Tendsto (fun k : ℝ ↦ |k|) L atTop := tendsto_comap
  have h_inv_zero : Tendsto (fun k : ℝ ↦ |k|⁻¹) L (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h_abs_atTop
  have h_inner :
      Tendsto
        (fun k : ℝ ↦
          -(wp2 / (2 * |k|)) +
            (1 / 2) * √((wp2 / |k|) ^ 2 + 12 * wp2 * vth2))
        L
        (𝓝 (-(0 : ℝ) + (1 / 2) * √(0 ^ 2 + 12 * wp2 * vth2))) := by
    have h1 : Tendsto (fun k : ℝ ↦ wp2 / (2 * |k|)) L (𝓝 0) := by
      have hfn : (fun k : ℝ ↦ wp2 / (2 * |k|)) = fun k ↦ (wp2 / 2) * |k|⁻¹ := by
        funext k; ring
      rw [hfn]
      simpa using h_inv_zero.const_mul (wp2 / 2)
    have h2 : Tendsto (fun k : ℝ ↦ wp2 / |k|) L (𝓝 0) := by
      have hfn : (fun k : ℝ ↦ wp2 / |k|) = fun k ↦ wp2 * |k|⁻¹ := by
        funext k; ring
      rw [hfn]
      simpa using h_inv_zero.const_mul wp2
    exact h1.neg.add (((h2.pow 2).add_const (12 * wp2 * vth2)).sqrt.const_mul (1 / 2))
  have h_lim_eq :
      -(0 : ℝ) + (1 / 2) * √(0 ^ 2 + 12 * wp2 * vth2) =
        √3 * √wp2 * √vth2 := by
    have h12 : 0 ^ 2 + 12 * wp2 * vth2 = 4 * (3 * (wp2 * vth2)) := by ring
    rw [neg_zero, zero_add, h12, Real.sqrt_mul (by norm_num),
      show (√(4 : ℝ)) = 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_mul hwp.le]
    ring
  have h_ev :
      (fun k : ℝ ↦ -(wp2 / (2 * |k|)) + (1 / 2) * √((wp2 / |k|) ^ 2 + 12 * wp2 * vth2)) =ᶠ[L]
        fun k : ℝ ↦ growthRateSq m e n₀ S₀ k / |k| := by
    filter_upwards [h_abs_atTop.eventually_gt_atTop 0] with k hk_pos
    have hkab : |k| ≠ 0 := hk_pos.ne'
    have hsq : k ^ 2 = |k| ^ 2 := (sq_abs k).symm
    unfold growthRateSq
    dsimp only
    change -(wp2 / (2 * |k|)) + (1 / 2) * √((wp2 / |k|) ^ 2 + 12 * wp2 * vth2) =
      (-wp2) * (1 / 2 - (1 / 2) * √(1 + 12 * vth2 * k ^ 2 / wp2)) / |k|
    have hdisc :
        √((wp2 / |k|) ^ 2 + 12 * wp2 * vth2) =
          (wp2 / |k|) * √(1 + 12 * vth2 * k ^ 2 / wp2) := by
      conv_rhs =>
        rw [← Real.sqrt_sq (by positivity : 0 ≤ wp2 / |k|),
          ← Real.sqrt_mul (by positivity)]
      congr 1
      rw [hsq]
      field_simp [hwp.ne', hkab]
    rw [hdisc]
    ring
  have h_rad :
      Tendsto (fun k : ℝ ↦ growthRateSq m e n₀ S₀ k / |k|) L
        (𝓝 (√3 * √wp2 * √vth2)) := by
    rw [← h_lim_eq]
    exact h_inner.congr' h_ev
  have h_sqrt_rad := h_rad.sqrt
  have h_ev_div :
      (fun k : ℝ ↦ √(growthRateSq m e n₀ S₀ k / |k|)) =ᶠ[L]
        fun k : ℝ ↦ growthRate m e n₀ S₀ k / √(|k|) := by
    filter_upwards [h_abs_atTop.eventually_gt_atTop 0] with k hk_pos
    unfold growthRate
    exact Real.sqrt_div (growthRateSq_pos hm he hn₀ hS₀ (abs_pos.mp hk_pos)).le |k|
  exact h_sqrt_rad.congr' h_ev_div

private theorem exists_pos_re_sqrt_of_im_ne_zero {w : ℂ} (hw : w.im ≠ 0) :
    ∃ z : ℂ, z ^ 2 = w ∧ 0 < z.re := by
  let r : ℝ := √(w.re ^ 2 + w.im ^ 2)
  have hnorm_sq : w.re ^ 2 + w.im ^ 2 = r ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have hr_gt : |w.re| < r := by
    have hlt : w.re ^ 2 < r ^ 2 := by
      rw [← hnorm_sq]
      linarith [sq_pos_iff.mpr hw]
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hr_nn] using Real.sqrt_lt_sqrt (sq_nonneg w.re) hlt
  have h_plus : 0 < (r + w.re) / 2 := by
    have := neg_lt_of_abs_lt hr_gt
    linarith
  have h_minus : 0 < (r - w.re) / 2 := by
    have := lt_of_abs_lt hr_gt
    linarith
  let a : ℝ := √((r + w.re) / 2)
  let b : ℝ := if 0 < w.im then √((r - w.re) / 2) else -√((r - w.re) / 2)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr h_plus
  have ha2 : a ^ 2 = (r + w.re) / 2 := Real.sq_sqrt h_plus.le
  have hb2 : b ^ 2 = (r - w.re) / 2 := by
    dsimp only [b]
    split_ifs
    · exact Real.sq_sqrt h_minus.le
    · rw [neg_sq, Real.sq_sqrt h_minus.le]
  have hab : 2 * a * b = w.im := by
    have h_ab_sq : (2 * a * b) ^ 2 = w.im ^ 2 := by
      calc
        (2 * a * b) ^ 2 = 4 * a ^ 2 * b ^ 2 := by ring
        _ = 4 * ((r + w.re) / 2) * ((r - w.re) / 2) := by rw [ha2, hb2]
        _ = r ^ 2 - w.re ^ 2 := by ring
        _ = w.im ^ 2 := by linarith [hnorm_sq]
    by_cases him : 0 < w.im
    · have hb_nn : 0 ≤ b := by
        dsimp only [b]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd him h)]
        exact Real.sqrt_nonneg _
      have h2ab_nn : 0 ≤ 2 * a * b := by positivity
      rw [← Real.sqrt_sq h2ab_nn, h_ab_sq, Real.sqrt_sq him.le]
    · have him_lt : w.im < 0 := lt_of_le_of_ne (not_lt.mp him) hw
      have hb_np : b ≤ 0 := by
        dsimp only [b]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h him)]
        exact neg_nonpos.mpr (Real.sqrt_nonneg _)
      have h2ab_np : 2 * a * b ≤ 0 := by nlinarith [ha_pos]
      have hneg_nn : 0 ≤ -(2 * a * b) := neg_nonneg.mpr h2ab_np
      have him_neg : 0 ≤ -w.im := neg_nonneg.mpr him_lt.le
      have hsq' : (-(2 * a * b)) ^ 2 = (-w.im) ^ 2 := by linarith [h_ab_sq]
      have heq : -(2 * a * b) = -w.im := by
        rw [← Real.sqrt_sq hneg_nn, hsq', Real.sqrt_sq him_neg]
      linarith
  refine ⟨(a : ℂ) + Complex.I * (b : ℂ), ?_, by simpa using ha_pos⟩
  apply Complex.ext
  · simp only [sq, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re,
      Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_mul, add_zero, sub_zero, zero_add,
      Complex.mul_im, one_mul]
    linarith [ha2, hb2]
  · simp only [sq, Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.I_re,
      Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_mul, add_zero, Complex.mul_re,
      one_mul, sub_zero, zero_add]
    linarith [hab]

/-- **Mode-dependent stability characterization for $S_0 < 0$ (erratum repair for line 604)**:
for $m > 0$, $e \ne 0$, $n_0 > 0$, $S_0 < 0$, and $k \ne 0$, all four eigenvalues of
`m2LinearizedFourierMatrix m e n₀ S₀ k` satisfy $\mathrm{Re}\,\lambda \le 0$ if and only if
$12 |S_0| k^2 \le m^2 n_0 \omega_p^2$ (equivalently $1 + 12 v_{\mathrm{th}}^2 k^2 / \omega_p^2
\ge 0$). When $12 |S_0| k^2 > m^2 n_0 \omega_p^2$, $\lambda^2$ acquires a nonzero imaginary part
and an eigenvalue has $\mathrm{Re}\,\lambda > 0$. -/
theorem m2_neg_S0_mode_stable_iff (m e n₀ S₀ k : ℝ)
    (hm : 0 < m) (he : e ≠ 0) (hn₀ : 0 < n₀) (hS₀ : S₀ < 0) (hk : k ≠ 0) :
    (∀ lam : ℂ,
      (∃ v : Fin 4 → ℂ, v ≠ 0 ∧ m2LinearizedFourierMatrix m e n₀ S₀ k *ᵥ v = lam • v) →
        lam.re ≤ 0) ↔
      12 * |S₀| * k ^ 2 ≤ m ^ 2 * n₀ * plasmaFreqSq m e n₀ := by
  let wp2 := plasmaFreqSq m e n₀
  let vth2 := thermalVelSq m n₀ S₀
  have hwp : 0 < wp2 := by unfold wp2 plasmaFreqSq; positivity
  have h_cond :
      12 * |S₀| * k ^ 2 ≤ m ^ 2 * n₀ * wp2 ↔ 0 ≤ wp2 ^ 2 + 12 * wp2 * vth2 * k ^ 2 := by
    have habs : |S₀| = -S₀ := abs_of_neg hS₀
    rw [habs]
    unfold vth2 thermalVelSq
    have hmn : 0 < m ^ 2 * n₀ := by positivity
    calc
      12 * (-S₀) * k ^ 2 ≤ m ^ 2 * n₀ * wp2
          ↔ 0 ≤ wp2 * (m ^ 2 * n₀) + 12 * S₀ * k ^ 2 := by constructor <;> intro h <;> linarith
      _ ↔ 0 ≤ (wp2 / (m ^ 2 * n₀)) * (wp2 * (m ^ 2 * n₀) + 12 * S₀ * k ^ 2) := by
          constructor
          · intro h; exact mul_nonneg (div_nonneg hwp.le hmn.le) h
          · intro h
            have hpos : 0 < wp2 / (m ^ 2 * n₀) := div_pos hwp hmn
            exact (mul_nonneg_iff_of_pos_left hpos).mp h
      _ ↔ 0 ≤ wp2 ^ 2 + 12 * wp2 * (S₀ / (m ^ 2 * n₀)) * k ^ 2 := by
          have h_eq : (wp2 / (m ^ 2 * n₀)) * (wp2 * (m ^ 2 * n₀) + 12 * S₀ * k ^ 2) =
              wp2 ^ 2 + 12 * wp2 * (S₀ / (m ^ 2 * n₀)) * k ^ 2 := by
            field_simp [hmn.ne']
          rw [h_eq]
  rw [h_cond]
  constructor
  · intro hstab
    by_contra hneg
    push Not at hneg
    let D : ℝ := -(wp2 ^ 2 + 12 * wp2 * vth2 * k ^ 2)
    have hD_pos : 0 < D := by linarith
    let w : ℂ := ((-wp2 / 2 : ℝ) : ℂ) + Complex.I * ((√D / 2 : ℝ) : ℂ)
    have hw_im : w.im ≠ 0 := by
      simp only [w, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_add]
      have hsqrt : 0 < √D := Real.sqrt_pos.mpr hD_pos
      linarith
    have hw_root : w ^ 2 + (wp2 : ℂ) * w - 3 * (wp2 : ℂ) * (vth2 : ℂ) * (k : ℂ) ^ 2 = 0 := by
      have hD_sq : (√D : ℂ) ^ 2 = (D : ℂ) := by
        exact_mod_cast Real.sq_sqrt hD_pos.le
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      calc
        w ^ 2 + (wp2 : ℂ) * w - 3 * (wp2 : ℂ) * (vth2 : ℂ) * (k : ℂ) ^ 2
            = (-(wp2 : ℂ) / 2 + Complex.I * ((√D : ℂ) / 2)) ^ 2 +
                (wp2 : ℂ) * (-(wp2 : ℂ) / 2 + Complex.I * ((√D : ℂ) / 2)) -
                3 * (wp2 : ℂ) * (vth2 : ℂ) * (k : ℂ) ^ 2 := by
              simp only [w, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat]
        _ = ((wp2 : ℂ) ^ 2 / 4 + Complex.I ^ 2 * (√D : ℂ) ^ 2 / 4 - (wp2 : ℂ) ^ 2 / 2 -
              3 * (wp2 : ℂ) * (vth2 : ℂ) * (k : ℂ) ^ 2) := by
              ring
        _ = ((wp2 : ℂ) ^ 2 / 4 - (D : ℂ) / 4 - (wp2 : ℂ) ^ 2 / 2 -
              3 * (wp2 : ℂ) * (vth2 : ℂ) * (k : ℂ) ^ 2) := by
              rw [hI, hD_sq]; ring
        _ = 0 := by
              push_cast [D]
              ring
    obtain ⟨lam, hlam_sq, hlam_re⟩ := exists_pos_re_sqrt_of_im_ne_zero hw_im
    have hdisp : lam ^ 4 + (wp2 : ℂ) * lam ^ 2 - 3 * (wp2 : ℂ) * (vth2 : ℂ) * (k : ℂ) ^ 2 = 0 := by
      calc
        lam ^ 4 + (wp2 : ℂ) * lam ^ 2 - 3 * (wp2 : ℂ) * (vth2 : ℂ) * (k : ℂ) ^ 2
            = (lam ^ 2) ^ 2 + (wp2 : ℂ) * (lam ^ 2) - 3 * (wp2 : ℂ) * (vth2 : ℂ) * (k : ℂ) ^ 2 := by
              ring
        _ = w ^ 2 + (wp2 : ℂ) * w - 3 * (wp2 : ℂ) * (vth2 : ℂ) * (k : ℂ) ^ 2 := by rw [hlam_sq]
        _ = 0 := hw_root
    have heig :=
      (m2Linearized_eigenvalue_iff_dispersion m e n₀ S₀ k hm.ne' hn₀.ne' hk lam).mpr hdisp
    have hle := hstab lam heig
    linarith
  · intro hD_nn lam heig
    rw [m2Linearized_eigenvalue_iff_dispersion m e n₀ S₀ k hm.ne' hn₀.ne' hk lam] at heig
    let D : ℝ := wp2 ^ 2 + 12 * wp2 * vth2 * k ^ 2
    have hD_sqrt : √D ≤ wp2 := by
      have hneg : 12 * wp2 * vth2 * k ^ 2 < 0 := by
        have hvth_neg : vth2 < 0 := by
          unfold vth2 thermalVelSq
          exact div_neg_of_neg_of_pos hS₀ (by positivity)
        have hpos : 0 < 12 * wp2 * k ^ 2 := by positivity
        nlinarith
      exact Real.sqrt_le_iff.mpr ⟨hwp.le, by dsimp [D]; linarith⟩
    have hquadC :
        (lam ^ 2 - (((-wp2 + √D) / 2 : ℝ) : ℂ)) *
          (lam ^ 2 - (((-wp2 - √D) / 2 : ℝ) : ℂ)) = 0 := by
      have hD_sq : (√D : ℂ) ^ 2 = (D : ℂ) := by
        exact_mod_cast Real.sq_sqrt hD_nn
      calc
        (lam ^ 2 - (((-wp2 + √D) / 2 : ℝ) : ℂ)) * (lam ^ 2 - (((-wp2 - √D) / 2 : ℝ) : ℂ))
            = lam ^ 4 + (wp2 : ℂ) * lam ^ 2 + ((wp2 : ℂ) ^ 2 - (√D : ℂ) ^ 2) / 4 := by
              push_cast; ring
        _ = lam ^ 4 + (wp2 : ℂ) * lam ^ 2 - 3 * (wp2 : ℂ) * (vth2 : ℂ) * (k : ℂ) ^ 2 := by
              rw [hD_sq]; push_cast [D]; ring
        _ = 0 := heig
    rcases mul_eq_zero.mp hquadC with hplus | hminus
    · have hlam2 : lam ^ 2 = (((-wp2 + √D) / 2 : ℝ) : ℂ) := sub_eq_zero.mp hplus
      have hre : lam.re ^ 2 - lam.im ^ 2 = (-wp2 + √D) / 2 := by
        have := congrArg Complex.re hlam2
        simpa [sq, Complex.mul_re] using this
      have him : 2 * lam.re * lam.im = 0 := by
        have := congrArg Complex.im hlam2
        simp only [sq, Complex.mul_im, Complex.ofReal_im] at this
        linarith
      rcases mul_eq_zero.mp (by linarith : lam.re * lam.im = 0) with hre0 | him0
      · rw [hre0]
      · rw [him0] at hre
        have hnonpos : (-wp2 + √D) / 2 ≤ 0 := by linarith
        nlinarith [sq_nonneg lam.re]
    · have hlam2 : lam ^ 2 = (((-wp2 - √D) / 2 : ℝ) : ℂ) := sub_eq_zero.mp hminus
      have hre : lam.re ^ 2 - lam.im ^ 2 = (-wp2 - √D) / 2 := by
        have := congrArg Complex.re hlam2
        simpa [sq, Complex.mul_re] using this
      have him : 2 * lam.re * lam.im = 0 := by
        have := congrArg Complex.im hlam2
        simp only [sq, Complex.mul_im, Complex.ofReal_im] at this
        linarith
      rcases mul_eq_zero.mp (by linarith : lam.re * lam.im = 0) with hre0 | him0
      · rw [hre0]
      · rw [him0] at hre
        have hsqrt_nn : 0 ≤ √D := Real.sqrt_nonneg D
        have hnonpos : (-wp2 - √D) / 2 ≤ 0 := by linarith
        nlinarith [sq_nonneg lam.re]

/-- **Source erratum counterexample (Section 5, lines 598 and 602)**:
At $m = e = n_0 = S_0 = k = 1$ (so $\omega_p^2 = 4\pi$ and $v_{\mathrm{th}}^2 = 1$), the printed
formulas with factor `4` inside the radical give $\omega_{\mathrm{paper}}^2 =
4\pi(\frac{1}{2} + \frac{1}{2}\sqrt{1 + 4/(4\pi)})$ and $\gamma_{\mathrm{paper}}^2 =
-4\pi(\frac{1}{2} - \frac{1}{2}\sqrt{1 + 4/(4\pi)})$, neither of which yields an eigenvalue of
`m2LinearizedFourierMatrix 1 1 1 1 1` (the exact quartic dispersion requires coefficient `12`). -/
theorem erratum_bohmGross_paper_coeff_four_false :
    let m : ℝ := 1
    let e : ℝ := 1
    let n₀ : ℝ := 1
    let S₀ : ℝ := 1
    let k : ℝ := 1
    let wp2 := plasmaFreqSq m e n₀
    let vth2 := thermalVelSq m n₀ S₀
    let ω_paper_sq := wp2 * (1 / 2 + (1 / 2) * √(1 + 4 * vth2 * k ^ 2 / wp2))
    let γ_paper_sq := (-wp2) * (1 / 2 - (1 / 2) * √(1 + 4 * vth2 * k ^ 2 / wp2))
    ¬ (∃ v : Fin 4 → ℂ, v ≠ 0 ∧
        m2LinearizedFourierMatrix m e n₀ S₀ k *ᵥ v =
          (Complex.I * (√ω_paper_sq : ℂ)) • v) ∧
      ¬ (∃ v : Fin 4 → ℂ, v ≠ 0 ∧
        m2LinearizedFourierMatrix m e n₀ S₀ k *ᵥ v = (√γ_paper_sq : ℂ) • v) := by
  intro m e n₀ S₀ k wp2 vth2 ω_paper_sq γ_paper_sq
  have hwp : wp2 = 4 * Real.pi := by simp [wp2, plasmaFreqSq, m, e, n₀]
  have hvth : vth2 = 1 := by simp [vth2, thermalVelSq, m, n₀, S₀]
  have hdisc_nn : 0 ≤ 1 + 4 * vth2 * k ^ 2 / wp2 := by
    rw [hwp, hvth]
    positivity
  have hsq : √(1 + 4 * vth2 * k ^ 2 / wp2) ^ 2 = 1 + 4 * vth2 * k ^ 2 / wp2 :=
    Real.sq_sqrt hdisc_nn
  have h1 : 1 ≤ √(1 + 4 * vth2 * k ^ 2 / wp2) := by
    have hle : (1 : ℝ) ≤ 1 + 4 * vth2 * k ^ 2 / wp2 := by
      rw [hwp, hvth]
      have hpi : 0 ≤ 4 * (1 : ℝ) * k ^ 2 / (4 * Real.pi) := by positivity
      linarith
    simpa using Real.sqrt_le_sqrt hle
  have hwp_pos : 0 < wp2 := by rw [hwp]; positivity
  have hω_nn : 0 ≤ ω_paper_sq := by
    dsimp only [ω_paper_sq]
    nlinarith
  have hγ_nn : 0 ≤ γ_paper_sq := by
    dsimp only [γ_paper_sq]
    nlinarith
  have hω_poly : ω_paper_sq ^ 2 - wp2 * ω_paper_sq - wp2 * vth2 * k ^ 2 = 0 := by
    dsimp only [ω_paper_sq]
    calc
      (wp2 * (1 / 2 + (1 / 2) * √(1 + 4 * vth2 * k ^ 2 / wp2))) ^ 2 -
          wp2 * (wp2 * (1 / 2 + (1 / 2) * √(1 + 4 * vth2 * k ^ 2 / wp2))) -
          wp2 * vth2 * k ^ 2
          = (wp2 ^ 2 / 4) * (√(1 + 4 * vth2 * k ^ 2 / wp2) ^ 2 - 1) - wp2 * vth2 * k ^ 2 := by
            ring
      _ = (wp2 ^ 2 / 4) * (4 * vth2 * k ^ 2 / wp2) - wp2 * vth2 * k ^ 2 := by
            rw [hsq]; ring
      _ = 0 := by
            rw [hwp, hvth]
            field_simp [Real.pi_ne_zero]
            ring
  have hγ_poly : γ_paper_sq ^ 2 + wp2 * γ_paper_sq - wp2 * vth2 * k ^ 2 = 0 := by
    dsimp only [γ_paper_sq]
    calc
      ((-wp2) * (1 / 2 - (1 / 2) * √(1 + 4 * vth2 * k ^ 2 / wp2))) ^ 2 +
          wp2 * ((-wp2) * (1 / 2 - (1 / 2) * √(1 + 4 * vth2 * k ^ 2 / wp2))) -
          wp2 * vth2 * k ^ 2
          = (wp2 ^ 2 / 4) * (√(1 + 4 * vth2 * k ^ 2 / wp2) ^ 2 - 1) - wp2 * vth2 * k ^ 2 := by
            ring
      _ = (wp2 ^ 2 / 4) * (4 * vth2 * k ^ 2 / wp2) - wp2 * vth2 * k ^ 2 := by
            rw [hsq]; ring
      _ = 0 := by
            rw [hwp, hvth]
            field_simp [Real.pi_ne_zero]
            ring
  refine ⟨?_, ?_⟩
  · intro heig
    rw [m2Linearized_eigenvalue_iff_dispersion m e n₀ S₀ k (by norm_num) (by norm_num)
      (by norm_num)] at heig
    have hlam2 : (Complex.I * (√ω_paper_sq : ℂ)) ^ 2 = -(ω_paper_sq : ℂ) := by
      rw [mul_pow, Complex.I_sq]
      have : (√ω_paper_sq : ℂ) ^ 2 = (ω_paper_sq : ℂ) := by
        exact_mod_cast Real.sq_sqrt hω_nn
      rw [this]; ring
    have heigR : ω_paper_sq ^ 2 - wp2 * ω_paper_sq - 3 * wp2 * vth2 * k ^ 2 = 0 := by
      have hC : ((ω_paper_sq ^ 2 - wp2 * ω_paper_sq - 3 * wp2 * vth2 * k ^ 2 : ℝ) : ℂ) = 0 := by
        push_cast
        calc
          (ω_paper_sq : ℂ) ^ 2 - (wp2 : ℂ) * (ω_paper_sq : ℂ) -
              3 * (wp2 : ℂ) * (vth2 : ℂ) * (k : ℂ) ^ 2
              = (Complex.I * (√ω_paper_sq : ℂ)) ^ 4 +
                  (wp2 : ℂ) * (Complex.I * (√ω_paper_sq : ℂ)) ^ 2 -
                  3 * (wp2 : ℂ) * (vth2 : ℂ) * (k : ℂ) ^ 2 := by
                have h4 : (Complex.I * (√ω_paper_sq : ℂ)) ^ 4 =
                    ((Complex.I * (√ω_paper_sq : ℂ)) ^ 2) ^ 2 := by ring
                rw [h4, hlam2]; ring
          _ = 0 := heig
      exact_mod_cast hC
    have hdiff : 2 * wp2 * vth2 * k ^ 2 = 0 := by linarith
    rw [hwp, hvth] at hdiff
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  · intro heig
    rw [m2Linearized_eigenvalue_iff_dispersion m e n₀ S₀ k (by norm_num) (by norm_num)
      (by norm_num)] at heig
    have hlam2 : (√γ_paper_sq : ℂ) ^ 2 = (γ_paper_sq : ℂ) := by
      exact_mod_cast Real.sq_sqrt hγ_nn
    have heigR : γ_paper_sq ^ 2 + wp2 * γ_paper_sq - 3 * wp2 * vth2 * k ^ 2 = 0 := by
      have hC : ((γ_paper_sq ^ 2 + wp2 * γ_paper_sq - 3 * wp2 * vth2 * k ^ 2 : ℝ) : ℂ) = 0 := by
        push_cast
        calc
          (γ_paper_sq : ℂ) ^ 2 + (wp2 : ℂ) * (γ_paper_sq : ℂ) -
              3 * (wp2 : ℂ) * (vth2 : ℂ) * (k : ℂ) ^ 2
              = (√γ_paper_sq : ℂ) ^ 4 + (wp2 : ℂ) * (√γ_paper_sq : ℂ) ^ 2 -
                  3 * (wp2 : ℂ) * (vth2 : ℂ) * (k : ℂ) ^ 2 := by
                have h4 : (√γ_paper_sq : ℂ) ^ 4 = ((√γ_paper_sq : ℂ) ^ 2) ^ 2 := by ring
                rw [h4, hlam2]
          _ = 0 := heig
      exact_mod_cast hC
    have hdiff : 2 * wp2 * vth2 * k ^ 2 = 0 := by linarith
    rw [hwp, hvth] at hdiff
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith

/-- **Source erratum counterexample (Section 5, line 604)**:
At $m = e = n_0 = 1$, $S_0 = -1 < 0$, and $k = 2$, we have
$12 |S_0| k^2 = 48 > 4\pi = m^2 n_0 \omega_p^2$, so `m2LinearizedFourierMatrix 1 1 1 (-1) 2`
admits an unstable eigenvalue $\lambda \in \mathbb{C}$ with $0 < \mathrm{Re}\,\lambda$, refuting
the parenthetical claim that all $S_0 < 0$ homogeneous equilibria are linearly stable. -/
theorem erratum_neg_S0_high_k_unstable :
    ∃ lam : ℂ,
      (∃ v : Fin 4 → ℂ, v ≠ 0 ∧ m2LinearizedFourierMatrix 1 1 1 (-1) 2 *ᵥ v = lam • v) ∧
      0 < lam.re := by
  by_contra hnone
  push Not at hnone
  have hstab :=
    (m2_neg_S0_mode_stable_iff 1 1 1 (-1) 2
      zero_lt_one one_ne_zero zero_lt_one (by norm_num) (by norm_num)).mp hnone
  have hwp : plasmaFreqSq 1 1 1 = 4 * Real.pi := by simp [plasmaFreqSq]
  rw [hwp] at hstab
  norm_num at hstab
  linarith [Real.pi_lt_four]

end Papers.arxiv_2308_02733
