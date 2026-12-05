module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhiting Ma, Juntao Huang, Wen-An Yong,
"Uniform accuracy of implicit-explicit backward differentiation formulas (IMEX-BDF) for linear
hyperbolic relaxation systems", arXiv:2310.05342v1, https://arxiv.org/abs/2310.05342v1,
DOI: https://doi.org/10.1090/mcom/4111 (Mathematics of Computation). Original paper copyright
(c) 2025 Zhiting Ma, Juntao Huang, Wen-An Yong, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2310_05342.StructuralStability
public import Papers.arxiv_2310_05342.PeriodicSpectral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Physical Linearized Hyperbolic Relaxation Systems and Benchmark Initial Data

This module formalizes the three physical linearized hyperbolic relaxation models studied in the
numerical benchmark section—the linearized Aw–Rascle–Zhang (ARZ) traffic flow model, the
linearized Broadwell discrete-velocity kinetic model, and the linearized 1D Grad moment system of
arbitrary moment order $M \ge 3$ (together with its $M = 5$ six-moment specialization)—and proves
Yong's structural stability condition, canonical block-diagonal relaxation structure, and Fourier
trigonometric polynomial membership of the periodic initial data under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_05342.arzPressure`, `Papers.arxiv_2310_05342.arzEquilVel`,
  `Papers.arxiv_2310_05342.arzLinearA`, `Papers.arxiv_2310_05342.arzLinearQ`,
  `Papers.arxiv_2310_05342.arzA`, `Papers.arxiv_2310_05342.arzQ`,
  `Papers.arxiv_2310_05342.arzP`, `Papers.arxiv_2310_05342.arzA₀`,
  `Papers.arxiv_2310_05342.arzSHat`, `Papers.arxiv_2310_05342.arz_isStructurallyStableWith`,
  `Papers.arxiv_2310_05342.arz_isStructurallyStable`,
  `Papers.arxiv_2310_05342.arz_transformed_isCanonicalRelaxation`: linearized Aw–Rascle–Zhang
  traffic system and structural stability proofs.
* `Papers.arxiv_2310_05342.broadwellLinearQ`, `Papers.arxiv_2310_05342.broadwellA`,
  `Papers.arxiv_2310_05342.broadwellQ`, `Papers.arxiv_2310_05342.broadwellP`,
  `Papers.arxiv_2310_05342.broadwellA₀`, `Papers.arxiv_2310_05342.broadwellSHat`,
  `Papers.arxiv_2310_05342.broadwell_isStructurallyStableWith`,
  `Papers.arxiv_2310_05342.broadwell_isStructurallyStable`,
  `Papers.arxiv_2310_05342.broadwell_transformed_isCanonicalRelaxation`,
  `Papers.arxiv_2310_05342.broadwellInit2`, `Papers.arxiv_2310_05342.broadwellInit3`,
  `Papers.arxiv_2310_05342.broadwellInit4`,
  `Papers.arxiv_2310_05342.isTrigPoly_broadwellInit2`,
  `Papers.arxiv_2310_05342.isTrigPoly_broadwellInit3`,
  `Papers.arxiv_2310_05342.isTrigPoly_broadwellInit4`: linearized Broadwell kinetic model,
  structural stability, and degree-$4$ trigonometric polynomial initial data.
* `Papers.arxiv_2310_05342.gradA`, `Papers.arxiv_2310_05342.gradQ`,
  `Papers.arxiv_2310_05342.isSymm_gradA`,
  `Papers.arxiv_2310_05342.grad_isCanonicalRelaxation`,
  `Papers.arxiv_2310_05342.grad_isStructurallyStableWith`,
  `Papers.arxiv_2310_05342.grad_isStructurallyStable`,
  `Papers.arxiv_2310_05342.gradM5A`, `Papers.arxiv_2310_05342.gradM5Q`,
  `Papers.arxiv_2310_05342.gradM5Init`, `Papers.arxiv_2310_05342.isTrigPoly_gradM5Init`,
  `Papers.arxiv_2310_05342.gradM5Init_ne_zero`: linearized 1D Grad moment system for all
  $M \ge 3$ and its $M = 5$ benchmark specialization.

## Source correspondence

* `arXiv:2310.05342v1`, Section `\label{sec:numerical-tests}`, Subsection 4.1 (`main.tex` lines
  1594–1688): linearized Aw–Rascle–Zhang traffic model, concrete matrices $A, Q, P, A_0$, and
  asymptotically consistent initial data.
* `arXiv:2310.05342v1`, Section `\label{sec:numerical-tests}`, Subsection 4.2 (`main.tex` lines
  1777–1855): linearized Broadwell kinetic system at $(\rho_\star, m_\star, z_\star) = (2, 0, 1)$,
  structural stability, and $2\pi$-periodic initial profiles for orders $q = 2, 3, 4$.
* `arXiv:2310.05342v1`, Section `\label{sec:numerical-tests}`, Subsection 4.3 (`main.tex` lines
  1948–1986): linearized 1D Grad moment system `\label{equ:linear-moment-equ}` for general
  $M \ge 3$ and the $M = 5$ periodic initial condition.

## Formalization Notes

None.
-/

public section

open Matrix WithLp

namespace Papers.arxiv_2310_05342

/-! ### Private Block and Scalar Trigonometric Polynomial Helpers -/

private lemma isSymm_fin_one (M : Matrix (Fin 1) (Fin 1) ℝ) : M.IsSymm :=
  Matrix.IsSymm.ext_iff.mpr fun i j ↦ by rw [Subsingleton.elim i j]

private lemma lowerRightBlock_apply {n r : ℕ} (hr : r ≤ n) (S : Matrix (Fin r) (Fin r) ℝ)
    (i j : Fin n) :
    lowerRightBlock hr S i j =
      if hi : n - r ≤ i.1 then
        if hj : n - r ≤ j.1 then
          S ⟨i.1 - (n - r), by omega⟩ ⟨j.1 - (n - r), by omega⟩
        else 0
      else 0 := by
  rw [lowerRightBlock_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  by_cases hi : n - r ≤ i.1 <;> by_cases hj : n - r ≤ j.1
  · simp [hi, hj]
  · simp [hi, hj, not_le.mp hj]
  · simp [hi, hj, not_le.mp hi]
  · simp [hi, not_le.mp hi, not_le.mp hj]

private lemma posDef_one (d : ℕ) : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
  change 0 < x ⬝ᵥ (1 *ᵥ x)
  rw [Matrix.one_mulVec]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private def scalarField1 (f : ℝ → ℝ) : ℝ → EuclideanSpace ℝ (Fin 1) :=
  fun x ↦ toLp 2 fun _ ↦ f x

private def IsScalarTrigPoly (N : ℕ) (f : ℝ → ℝ) : Prop :=
  IsTrigPoly N (scalarField1 f)

private lemma isScalarTrigPoly_of_fourier {N : ℕ} {f : ℝ → ℝ}
    (hcd : ContDiff ℝ (⊤ : ℕ∞) f) (hper : Function.Periodic f (2 * Real.pi))
    (hfc : ∀ m : ℤ, N < m.natAbs → fourierCoeffOn Real.two_pi_pos (fun x ↦ (f x : ℂ)) m = 0) :
    IsScalarTrigPoly N f := by
  rw [IsScalarTrigPoly, isTrigPoly_iff, isPeriodicSmooth_iff]
  refine ⟨⟨(contDiff_piLp 2).mpr fun _ ↦ hcd, fun x ↦ ?_⟩, fun m _ hm ↦ ?_⟩
  · ext; exact hper x
  · rw [modeCoeff_def]; exact hfc m hm

private lemma isScalarTrigPoly_mono {M N : ℕ} (hMN : M ≤ N) {f : ℝ → ℝ}
    (hf : IsScalarTrigPoly M f) : IsScalarTrigPoly N f := by
  rw [IsScalarTrigPoly, isTrigPoly_iff] at hf ⊢
  exact ⟨hf.1, fun m i hm ↦ hf.2 m i (lt_of_le_of_lt hMN hm)⟩

private lemma isScalarTrigPoly_const (N : ℕ) (c : ℝ) : IsScalarTrigPoly N (fun _ ↦ c) :=
  IsTrigPoly.const N (toLp 2 fun _ : Fin 1 ↦ c)

private lemma isScalarTrigPoly_add {N : ℕ} {f g : ℝ → ℝ}
    (hf : IsScalarTrigPoly N f) (hg : IsScalarTrigPoly N g) :
    IsScalarTrigPoly N (fun x ↦ f x + g x) := by
  have h : scalarField1 (fun x ↦ f x + g x) = scalarField1 f + scalarField1 g := by ext x i; rfl
  rw [IsScalarTrigPoly, h]; exact hf.add hg

private lemma isScalarTrigPoly_sub {N : ℕ} {f g : ℝ → ℝ}
    (hf : IsScalarTrigPoly N f) (hg : IsScalarTrigPoly N g) :
    IsScalarTrigPoly N (fun x ↦ f x - g x) := by
  have h : scalarField1 (fun x ↦ f x - g x) = scalarField1 f - scalarField1 g := by ext x i; rfl
  rw [IsScalarTrigPoly, h]; exact hf.sub hg

private lemma isScalarTrigPoly_const_mul {N : ℕ} (c : ℝ) {f : ℝ → ℝ}
    (hf : IsScalarTrigPoly N f) : IsScalarTrigPoly N (fun x ↦ c * f x) := by
  have h : scalarField1 (fun x ↦ c * f x) = c • scalarField1 f := by ext x i; rfl
  rw [IsScalarTrigPoly, h]; exact hf.smul c

private lemma deriv_scalarField1 {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    deriv (scalarField1 f) = scalarField1 (deriv f) := by
  ext x i
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y ↦ toLp 2 fun _ ↦ y
        map_add' := fun a b ↦ by ext j; simp
        map_smul' := fun c a ↦ by ext j; simp }
  have hd : HasDerivAt (scalarField1 f) (L (deriv f x)) x :=
    L.hasFDerivAt.comp_hasDerivAt x (hf x).hasDerivAt
  rw [hd.deriv]; rfl

private lemma isScalarTrigPoly_deriv {N : ℕ} {f : ℝ → ℝ}
    (hf : IsScalarTrigPoly N f) : IsScalarTrigPoly N (deriv f) := by
  have hdf : Differentiable ℝ f :=
    ((contDiff_piLp 2).mp hf.isPeriodicSmooth.contDiff 0).differentiable (by simp)
  rw [IsScalarTrigPoly, ← deriv_scalarField1 hdf]
  exact hf.deriv

private lemma isScalarTrigPoly_iteratedDeriv {N : ℕ} {f : ℝ → ℝ}
    (hf : IsScalarTrigPoly N f) (m : ℕ) : IsScalarTrigPoly N (iteratedDeriv m f) := by
  induction m with
  | zero => simpa using hf
  | succ m ih => rw [iteratedDeriv_succ]; exact isScalarTrigPoly_deriv ih

private lemma fourier_two_pi_eq_exp (n : ℤ) (x : ℝ) :
    fourier n (x : AddCircle (2 * Real.pi - 0)) =
      Complex.exp (((n : ℝ) * x : ℂ) * Complex.I) := by
  rw [fourier_coe_apply]; congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]; ring

private lemma isScalarTrigPoly_cos (k : ℕ) :
    IsScalarTrigPoly k (fun x ↦ Real.cos ((k : ℝ) * x)) := by
  refine isScalarTrigPoly_of_fourier
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    (fun x ↦ by rw [mul_add]; exact (Real.cos_periodic.nat_mul k) ((k : ℝ) * x)) fun m hm ↦ ?_
  set φpos : ℝ → ℂ := fun x ↦ fourier (k : ℤ) (x : AddCircle (2 * Real.pi - 0))
  set φneg : ℝ → ℂ := fun x ↦ fourier (-(k : ℤ)) (x : AddCircle (2 * Real.pi - 0))
  have hEq : (fun x : ℝ ↦ (Real.cos ((k : ℝ) * x) : ℂ)) =
      fun x : ℝ ↦ (1 / 2 : ℂ) * φpos x + (1 / 2 : ℂ) * φneg x := by
    ext x; dsimp only [φpos, φneg]
    rw [fourier_two_pi_eq_exp, fourier_two_pi_eq_exp, Complex.ofReal_cos]; push_cast
    set z : ℂ := (k : ℂ) * (x : ℂ)
    have hz : -(k : ℂ) * (x : ℂ) * Complex.I = (-z) * Complex.I := by dsimp [z]; ring
    change Complex.cos z =
      1 / 2 * Complex.exp (z * Complex.I) + 1 / 2 * Complex.exp (-(k : ℂ) * (x : ℂ) * Complex.I)
    rw [hz, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  have hc_pos : Continuous (fun x ↦ (1 / 2 : ℂ) * φpos x) :=
    continuous_const.mul ((fourier (k : ℤ)).continuous.comp (AddCircle.continuous_mk' _))
  have hc_neg : Continuous (fun x ↦ (1 / 2 : ℂ) * φneg x) :=
    continuous_const.mul ((fourier (-(k : ℤ))).continuous.comp (AddCircle.continuous_mk' _))
  rw [hEq, TauCeti.fourierCoeffOn_add Real.two_pi_pos
    (hc_pos.intervalIntegrable _ _) (hc_neg.intervalIntegrable _ _) m]
  simp only [fourierCoeffOn.const_mul, φpos, φneg, TauCeti.fourierCoeffOn_fourier]
  simp [Pi.single_eq_of_ne (by omega : m ≠ (k : ℤ)), Pi.single_eq_of_ne (by omega : m ≠ -(k : ℤ))]

private lemma isScalarTrigPoly_sin (k : ℕ) :
    IsScalarTrigPoly k (fun x ↦ Real.sin ((k : ℝ) * x)) := by
  refine isScalarTrigPoly_of_fourier
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
    (fun x ↦ by rw [mul_add]; exact (Real.sin_periodic.nat_mul k) ((k : ℝ) * x)) fun m hm ↦ ?_
  set φpos : ℝ → ℂ := fun x ↦ fourier (k : ℤ) (x : AddCircle (2 * Real.pi - 0))
  set φneg : ℝ → ℂ := fun x ↦ fourier (-(k : ℤ)) (x : AddCircle (2 * Real.pi - 0))
  have hEq : (fun x : ℝ ↦ (Real.sin ((k : ℝ) * x) : ℂ)) =
      fun x : ℝ ↦ (-Complex.I / 2) * φpos x + (Complex.I / 2) * φneg x := by
    ext x; dsimp only [φpos, φneg]
    rw [fourier_two_pi_eq_exp, fourier_two_pi_eq_exp, Complex.ofReal_sin]; push_cast
    set z : ℂ := (k : ℂ) * (x : ℂ)
    have hz : -(k : ℂ) * (x : ℂ) * Complex.I = (-z) * Complex.I := by dsimp [z]; ring
    change Complex.sin z = -Complex.I / 2 * Complex.exp (z * Complex.I) +
      Complex.I / 2 * Complex.exp (-(k : ℂ) * (x : ℂ) * Complex.I)
    rw [hz, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring_nf; simp [Complex.I_sq]
  have hc_pos : Continuous (fun x ↦ (-Complex.I / 2) * φpos x) :=
    continuous_const.mul ((fourier (k : ℤ)).continuous.comp (AddCircle.continuous_mk' _))
  have hc_neg : Continuous (fun x ↦ (Complex.I / 2) * φneg x) :=
    continuous_const.mul ((fourier (-(k : ℤ))).continuous.comp (AddCircle.continuous_mk' _))
  rw [hEq, TauCeti.fourierCoeffOn_add Real.two_pi_pos
    (hc_pos.intervalIntegrable _ _) (hc_neg.intervalIntegrable _ _) m]
  simp only [fourierCoeffOn.const_mul, φpos, φneg, TauCeti.fourierCoeffOn_fourier]
  simp [Pi.single_eq_of_ne (by omega : m ≠ (k : ℤ)), Pi.single_eq_of_ne (by omega : m ≠ -(k : ℤ))]

private lemma isTrigPoly_of_coords {d N : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : ∀ i : Fin d, IsScalarTrigPoly N (fun x ↦ u x i)) : IsTrigPoly N u := by
  rw [isTrigPoly_iff, isPeriodicSmooth_iff]
  refine ⟨⟨(contDiff_piLp 2).mpr fun i ↦ (contDiff_piLp 2).mp (h i).isPeriodicSmooth.contDiff 0,
    fun x ↦ ?_⟩, fun m i hm ↦ ?_⟩
  · ext i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) ((h i).isPeriodicSmooth.periodic x)
  · simpa only [modeCoeff_def, scalarField1] using ((isTrigPoly_iff N _).mp (h i)).2 m 0 hm

/-! ### Linearized Aw–Rascle–Zhang (ARZ) Traffic Model -/

section AwRascleZhang

/-- Traffic pressure law $p(\rho) = c_0 \rho^\gamma$ in the Aw–Rascle–Zhang traffic model. -/
noncomputable def arzPressure (c₀ γ ρ : ℝ) : ℝ := c₀ * ρ ^ γ

/-- Greenshields equilibrium velocity-density relation $V(\rho) = v_f (1 - \rho / \rho_m)$ in the
Aw–Rascle–Zhang traffic model. -/
noncomputable def arzEquilVel (v_f ρ_m ρ : ℝ) : ℝ := v_f * (1 - ρ / ρ_m)

/-- Convection matrix of the Aw–Rascle–Zhang system linearized around a uniform steady state
$(\rho^\star, v^\star)$. -/
noncomputable def arzLinearA (c₀ γ ρ_star v_star : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![v_star, ρ_star], ![0, v_star - ρ_star * deriv (arzPressure c₀ γ) ρ_star]]

/-- Relaxation matrix of the Aw–Rascle–Zhang system linearized around a uniform steady state
$(\rho^\star, v^\star)$. -/
noncomputable def arzLinearQ (v_f ρ_m ρ_star : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 0], ![deriv (arzEquilVel v_f ρ_m) ρ_star, -1]]

/-- Benchmark ARZ convection matrix $A$ at $c_0 = 3/2$, $\gamma = 1$, $\rho_m = 8$, $v_f = 4$,
and $(\rho^\star, v^\star) = (1, 1)$. -/
noncomputable def arzA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, -1 / 2]]

/-- Benchmark ARZ relaxation matrix $Q$ at $c_0 = 3/2$, $\gamma = 1$, $\rho_m = 8$, $v_f = 4$,
and $(\rho^\star, v^\star) = (1, 1)$. -/
noncomputable def arzQ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![-1 / 2, -1]]

/-- Similarity transformation matrix $P$ diagonalizing the stiff block of the benchmark ARZ
system. -/
noncomputable def arzP : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1 / 2, 1]]

/-- Symmetric positive-definite symmetrizer $A_0$ for the benchmark ARZ system. -/
def arzA₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 2], ![2, 4]]

/-- Invertible $1 \times 1$ stiff block $\hat{S} = (-1)$ of the benchmark ARZ system. -/
def arzSHat : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![-1]]

theorem arzPressure_def (c₀ γ : ℝ) : arzPressure c₀ γ = fun ρ ↦ c₀ * ρ ^ γ := by rfl
@[simp, grind =]
theorem arzPressure_apply (c₀ γ ρ : ℝ) : arzPressure c₀ γ ρ = c₀ * ρ ^ γ := by rfl

theorem arzEquilVel_def (v_f ρ_m : ℝ) :
    arzEquilVel v_f ρ_m = fun ρ ↦ v_f * (1 - ρ / ρ_m) := by rfl
@[simp, grind =]
theorem arzEquilVel_apply (v_f ρ_m ρ : ℝ) : arzEquilVel v_f ρ_m ρ = v_f * (1 - ρ / ρ_m) := by rfl

theorem arzLinearA_def (c₀ γ ρ_star v_star : ℝ) :
    arzLinearA c₀ γ ρ_star v_star =
      Matrix.of ![![v_star, ρ_star],
        ![0, v_star - ρ_star * deriv (arzPressure c₀ γ) ρ_star]] := by rfl

theorem arzLinearQ_def (v_f ρ_m ρ_star : ℝ) :
    arzLinearQ v_f ρ_m ρ_star =
      Matrix.of ![![0, 0], ![deriv (arzEquilVel v_f ρ_m) ρ_star, -1]] := by rfl

theorem arzA_def : arzA = Matrix.of ![![1, 1], ![0, -1 / 2]] := by rfl
theorem arzQ_def : arzQ = Matrix.of ![![0, 0], ![-1 / 2, -1]] := by rfl
theorem arzP_def : arzP = Matrix.of ![![1, 0], ![1 / 2, 1]] := by rfl
theorem arzA₀_def : arzA₀ = Matrix.of ![![3, 2], ![2, 4]] := by rfl
theorem arzSHat_def : arzSHat = Matrix.of ![![-1]] := by rfl

/-- Closed-form evaluation of `arzLinearA` at any positive equilibrium density
$\rho^\star > 0$. -/
theorem arzLinearA_eq_of_pos (c₀ γ : ℝ) {ρ_star : ℝ} (hρ : 0 < ρ_star) (v_star : ℝ) :
    arzLinearA c₀ γ ρ_star v_star =
      Matrix.of ![![v_star, ρ_star], ![0, v_star - c₀ * γ * ρ_star ^ γ]] := by
  have hd : HasDerivAt (arzPressure c₀ γ) (c₀ * (γ * ρ_star ^ (γ - 1))) ρ_star := by
    rw [arzPressure_def]
    exact (Real.hasDerivAt_rpow_const (Or.inl hρ.ne')).const_mul c₀
  have hpow : ρ_star * (c₀ * (γ * ρ_star ^ (γ - 1))) = c₀ * γ * ρ_star ^ γ := by
    have h1 : ρ_star * ρ_star ^ (γ - 1) = ρ_star ^ γ := by
      calc
        ρ_star * ρ_star ^ (γ - 1) = ρ_star ^ (1 : ℝ) * ρ_star ^ (γ - 1) := by
          rw [Real.rpow_one]
        _ = ρ_star ^ (1 + (γ - 1)) := (Real.rpow_add hρ 1 (γ - 1)).symm
        _ = ρ_star ^ γ := by ring_nf
    calc
      ρ_star * (c₀ * (γ * ρ_star ^ (γ - 1))) = c₀ * γ * (ρ_star * ρ_star ^ (γ - 1)) := by ring
      _ = c₀ * γ * ρ_star ^ γ := by rw [h1]
  rw [arzLinearA_def, hd.deriv, hpow]

/-- Closed-form evaluation of `arzLinearQ` at any equilibrium density $\rho^\star$. -/
theorem arzLinearQ_eq (v_f ρ_m ρ_star : ℝ) :
    arzLinearQ v_f ρ_m ρ_star = Matrix.of ![![0, 0], ![-v_f / ρ_m, -1]] := by
  have hd : HasDerivAt (arzEquilVel v_f ρ_m) (-v_f / ρ_m) ρ_star := by
    rw [arzEquilVel_def]
    have hinner : HasDerivAt (fun ρ : ℝ ↦ 1 - ρ / ρ_m) (0 - 1 / ρ_m) ρ_star :=
      (hasDerivAt_const ρ_star 1).sub ((hasDerivAt_id ρ_star).div_const ρ_m)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using hinner.const_mul v_f
  rw [arzLinearQ_def, hd.deriv]

/-- For the benchmark parameters $c_0 = 3/2$, $\gamma = 1$, and $(\rho^\star, v^\star) = (1, 1)$,
the general linearized ARZ convection matrix evaluates to `arzA`. -/
theorem arzLinearA_benchmark : arzLinearA (3 / 2) 1 1 1 = arzA := by
  rw [arzLinearA_eq_of_pos (3 / 2) 1 zero_lt_one 1, arzA_def]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num

/-- For the benchmark parameters $v_f = 4$, $\rho_m = 8$, and $\rho^\star = 1$, the general
linearized ARZ relaxation matrix evaluates to `arzQ`. -/
theorem arzLinearQ_benchmark : arzLinearQ 4 8 1 = arzQ := by
  rw [arzLinearQ_eq, arzQ_def]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num

/-- The linearized ARZ benchmark system satisfies Yong's structural stability condition with
explicit witnesses `arzP`, `arzA₀`, and `arzSHat`. -/
theorem arz_isStructurallyStableWith :
    IsStructurallyStableWith (by decide : 0 < 1) (by decide : 1 ≤ 2)
      arzA arzQ arzP arzA₀ arzSHat := by
  rw [isStructurallyStableWith_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [arzP_def, Matrix.det_fin_two]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  · rw [arzSHat_def, Matrix.det_fin_one]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [arzP_def, arzQ_def, arzSHat_def, lowerRightBlock_apply, Matrix.mul_apply,
        Fin.sum_univ_two]; norm_num
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      refine Matrix.IsSymm.ext_iff.mpr fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [arzA₀_def]
    · have hquad : star x ⬝ᵥ (arzA₀ *ᵥ x) = 2 * (x 0) ^ 2 + (x 0 + 2 * x 1) ^ 2 := by
        change x ⬝ᵥ (arzA₀ *ᵥ x) = _
        simp [arzA₀_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      rw [hquad]; by_contra hle
      have hx0 : x 0 = 0 :=
        sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 + 2 * x 1)])
      have hx1_lin : x 0 + 2 * x 1 = 0 :=
        sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 + 2 * x 1)])
      have hx1 : x 1 = 0 := by linarith
      apply hx; ext i; fin_cases i <;> simp [hx0, hx1]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [arzA₀_def, arzA_def, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · set M := -arzPᵀ * lowerRightBlock (by decide : 1 ≤ 2) 1 * arzP -
      (arzA₀ * arzQ + arzQᵀ * arzA₀)
    have hM : M = Matrix.of ![![7 / 4, 7 / 2], ![7 / 2, 7]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, arzP_def, arzA₀_def, arzQ_def, lowerRightBlock_apply, Matrix.mul_apply,
          Fin.sum_univ_two] <;> norm_num
    rw [hM]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      refine Matrix.IsSymm.ext_iff.mpr fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp
    · change 0 ≤ x ⬝ᵥ _
      have hquad : x ⬝ᵥ (Matrix.of ![![(7 / 4 : ℝ), 7 / 2], ![7 / 2, 7]] *ᵥ x) =
          (7 / 4) * (x 0 + 2 * x 1) ^ 2 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      rw [hquad]; positivity

/-- The linearized ARZ benchmark system satisfies Yong's structural stability condition of stiff
rank $1$. -/
theorem arz_isStructurallyStable : IsStructurallyStable 1 arzA arzQ :=
  arz_isStructurallyStableWith.isStructurallyStable

/-- Under $\tilde{U} = P U$, the benchmark ARZ system transforms into a canonical relaxation
system (`IsCanonicalRelaxation`). -/
theorem arz_transformed_isCanonicalRelaxation :
    IsCanonicalRelaxation (by decide : 0 < 1) (by decide : 1 ≤ 2)
      (arzP * arzA * arzP⁻¹) arzSHat
      (upperLeftBlock (by decide : 1 ≤ 2) ((arzP⁻¹)ᵀ * arzA₀ * arzP⁻¹))
      (lowerRightSubblock (by decide : 1 ≤ 2) ((arzP⁻¹)ᵀ * arzA₀ * arzP⁻¹)) :=
  arz_isStructurallyStableWith.isCanonicalRelaxation (isSymm_fin_one _)

/-- Periodic initial density profile $\rho(x, 0) = \sin(2\pi x) + 11/10$ on $[0, 1]$ for the ARZ
numerical test. -/
noncomputable def arzRho0 (x : ℝ) : ℝ := Real.sin (2 * Real.pi * x) + 11 / 10

/-- Second-order ($O(1)$-consistent) initial data for the linearized ARZ benchmark on $[0, 1]$. -/
noncomputable def arzInit2 (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![arzRho0 x, -(1 / 2) * arzRho0 x]

/-- Third-order ($O(\varepsilon)$-consistent) initial data for the linearized ARZ benchmark on
$[0, 1]$. -/
noncomputable def arzInit3 (ε x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![arzRho0 x, -(1 / 2) * arzRho0 x - (ε / 2) * deriv arzRho0 x]

/-- Fourth-order ($O(\varepsilon^2)$-consistent) initial data for the linearized ARZ benchmark on
$[0, 1]$. -/
noncomputable def arzInit4 (ε x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![arzRho0 x,
    -(1 / 2) * arzRho0 x - (ε / 2) * deriv arzRho0 x - (ε ^ 2 / 4) * iteratedDeriv 2 arzRho0 x]

theorem arzRho0_def : arzRho0 = fun x ↦ Real.sin (2 * Real.pi * x) + 11 / 10 := by rfl
@[simp, grind =]
theorem arzRho0_apply (x : ℝ) : arzRho0 x = Real.sin (2 * Real.pi * x) + 11 / 10 := by rfl

theorem arzInit2_def :
    arzInit2 = fun x ↦ toLp 2 ![arzRho0 x, -(1 / 2) * arzRho0 x] := by rfl

theorem arzInit3_def (ε : ℝ) :
    arzInit3 ε =
      fun x ↦ toLp 2 ![arzRho0 x, -(1 / 2) * arzRho0 x - (ε / 2) * deriv arzRho0 x] := by rfl

theorem arzInit4_def (ε : ℝ) :
    arzInit4 ε = fun x ↦ toLp 2 ![arzRho0 x,
      -(1 / 2) * arzRho0 x - (ε / 2) * deriv arzRho0 x -
        (ε ^ 2 / 4) * iteratedDeriv 2 arzRho0 x] := by rfl

/-- The second-order ARZ initial profile lies on the local equilibrium manifold $Q U_0 = 0$. -/
theorem arzQ_arzInit2_eq_zero (x : ℝ) :
    Matrix.toEuclideanLin arzQ (arzInit2 x) = 0 := by
  ext i; fin_cases i <;> simp [arzQ_def, arzInit2_def, Matrix.toLpLin_apply]; ring

/-- All three ARZ initial profiles (`arzInit2`, `arzInit3 ε`, `arzInit4 ε`) are $1$-periodic on
$\mathbb{R}$. -/
theorem periodic_arzInit (ε : ℝ) :
    Function.Periodic arzInit2 1 ∧
      Function.Periodic (arzInit3 ε) 1 ∧
      Function.Periodic (arzInit4 ε) 1 := by
  have hper : Function.Periodic arzRho0 1 := fun x ↦ by
    simp only [arzRho0_apply]
    rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring, Real.sin_add_two_pi]
  have hd1 : Function.Periodic (deriv arzRho0) 1 := hper.deriv
  have hd2 : Function.Periodic (iteratedDeriv 2 arzRho0) 1 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]; exact hd1.deriv
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [arzInit2_def]; dsimp only; rw [hper x]
  · rw [arzInit3_def]; dsimp only; rw [hper x, hd1 x]
  · rw [arzInit4_def]; dsimp only; rw [hper x, hd1 x, hd2 x]

end AwRascleZhang

/-! ### Linearized Broadwell Kinetic Model -/

section Broadwell

/-- Relaxation Jacobian matrix of the 1D Broadwell moment equations around a state
$(\rho_\star, m_\star, z_\star)$. -/
def broadwellLinearQ (ρ_star m_star z_star : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 0], ![0, 0, 0], ![ρ_star - z_star, m_star, -ρ_star]]

/-- Convection matrix $A$ of the linearized Broadwell model. -/
def broadwellA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 1, 0]]

/-- Relaxation matrix $Q$ of the Broadwell model linearized at the local Maxwellian
$(\rho_\star, m_\star, z_\star) = (2, 0, 1)$. -/
def broadwellQ : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 0], ![0, 0, 0], ![1, 0, -2]]

/-- Similarity transformation matrix $P$ isolating the stiff moment of the linearized Broadwell
model. -/
noncomputable def broadwellP : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, 1, 0], ![-1 / 2, 0, 1]]

/-- Symmetric positive-definite symmetrizer $A_0$ for the linearized Broadwell model. -/
def broadwellA₀ : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![2, 0, -2], ![0, 2, 0], ![-2, 0, 4]]

/-- Invertible $1 \times 1$ stiff block $\hat{S} = (-2)$ of the linearized Broadwell model. -/
def broadwellSHat : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of ![![-2]]

theorem broadwellLinearQ_def (ρ_star m_star z_star : ℝ) :
    broadwellLinearQ ρ_star m_star z_star =
      Matrix.of ![![0, 0, 0], ![0, 0, 0], ![ρ_star - z_star, m_star, -ρ_star]] := by rfl

theorem broadwellA_def : broadwellA = Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 1, 0]] := by rfl
theorem broadwellQ_def : broadwellQ = Matrix.of ![![0, 0, 0], ![0, 0, 0], ![1, 0, -2]] := by rfl
theorem broadwellP_def :
    broadwellP = Matrix.of ![![1, 0, 0], ![0, 1, 0], ![-1 / 2, 0, 1]] := by rfl
theorem broadwellA₀_def :
    broadwellA₀ = Matrix.of ![![2, 0, -2], ![0, 2, 0], ![-2, 0, 4]] := by rfl
theorem broadwellSHat_def : broadwellSHat = Matrix.of ![![-2]] := by rfl

/-- At the local Maxwellian $(\rho_\star, m_\star, z_\star) = (2, 0, 1)$, `broadwellLinearQ`
evaluates to `broadwellQ`. -/
theorem broadwellLinearQ_benchmark : broadwellLinearQ 2 0 1 = broadwellQ := by
  rw [broadwellLinearQ_def, broadwellQ_def]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num

/-- The linearized Broadwell system at $(\rho_\star, m_\star, z_\star) = (2, 0, 1)$ satisfies
Yong's structural stability condition with witnesses `broadwellP`, `broadwellA₀`, and
`broadwellSHat`. -/
theorem broadwell_isStructurallyStableWith :
    IsStructurallyStableWith (by decide : 0 < 1) (by decide : 1 ≤ 3)
      broadwellA broadwellQ broadwellP broadwellA₀ broadwellSHat := by
  rw [isStructurallyStableWith_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [broadwellP_def, Matrix.det_fin_three]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  · rw [broadwellSHat_def, Matrix.det_fin_one]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [broadwellP_def, broadwellQ_def, broadwellSHat_def, lowerRightBlock_apply,
        Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      refine Matrix.IsSymm.ext_iff.mpr fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [broadwellA₀_def]
    · have hquad : star x ⬝ᵥ (broadwellA₀ *ᵥ x) =
          2 * (x 0 - x 2) ^ 2 + 2 * (x 1) ^ 2 + 2 * (x 2) ^ 2 := by
        change x ⬝ᵥ (broadwellA₀ *ᵥ x) = _
        simp [broadwellA₀_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
      rw [hquad]; by_contra hle
      have hx2 : x 2 = 0 :=
        sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0 - x 2), sq_nonneg (x 1), sq_nonneg (x 2)])
      have hx1 : x 1 = 0 :=
        sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0 - x 2), sq_nonneg (x 1), sq_nonneg (x 2)])
      have hx02 : x 0 - x 2 = 0 :=
        sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0 - x 2), sq_nonneg (x 1), sq_nonneg (x 2)])
      have hx0 : x 0 = 0 := by linarith
      apply hx; ext i; fin_cases i <;> simp [hx0, hx1, hx2]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [broadwellA₀_def, broadwellA_def, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · set M := -broadwellPᵀ * lowerRightBlock (by decide : 1 ≤ 3) 1 * broadwellP -
      (broadwellA₀ * broadwellQ + broadwellQᵀ * broadwellA₀)
    have hM : M = Matrix.of ![![15 / 4, 0, -15 / 2], ![0, 0, 0], ![-15 / 2, 0, 15]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, broadwellP_def, broadwellA₀_def, broadwellQ_def, lowerRightBlock_apply,
          Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    rw [hM]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      refine Matrix.IsSymm.ext_iff.mpr fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp
    · change 0 ≤ x ⬝ᵥ _
      have hquad :
          x ⬝ᵥ (Matrix.of ![![(15 / 4 : ℝ), 0, -15 / 2], ![0, 0, 0], ![-15 / 2, 0, 15]] *ᵥ x) =
            (15 / 4) * (x 0 - 2 * x 2) ^ 2 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
      rw [hquad]; positivity

/-- The linearized Broadwell system satisfies Yong's structural stability condition of stiff rank
$1$. -/
theorem broadwell_isStructurallyStable : IsStructurallyStable 1 broadwellA broadwellQ :=
  broadwell_isStructurallyStableWith.isStructurallyStable

/-- Under $\tilde{U} = P U$, the linearized Broadwell system transforms into a canonical
relaxation system (`IsCanonicalRelaxation`). -/
theorem broadwell_transformed_isCanonicalRelaxation :
    IsCanonicalRelaxation (by decide : 0 < 1) (by decide : 1 ≤ 3)
      (broadwellP * broadwellA * broadwellP⁻¹) broadwellSHat
      (upperLeftBlock (by decide : 1 ≤ 3) ((broadwellP⁻¹)ᵀ * broadwellA₀ * broadwellP⁻¹))
      (lowerRightSubblock (by decide : 1 ≤ 3) ((broadwellP⁻¹)ᵀ * broadwellA₀ * broadwellP⁻¹)) :=
  broadwell_isStructurallyStableWith.isCanonicalRelaxation (isSymm_fin_one _)

/-- Initial density $\rho(x, 0) = 1 + \frac{3}{10} \sin(2x)$ on $[-\pi, \pi]$ for the Broadwell
benchmark. -/
noncomputable def broadwellRho0 (x : ℝ) : ℝ := 1 + (3 / 10) * Real.sin (2 * x)

/-- Initial momentum $m(x, 0) = \rho(x, 0)\left(\frac{1}{2} + \frac{1}{10} \cos(2x)\right)$ on
$[-\pi, \pi]$ for the Broadwell benchmark. -/
noncomputable def broadwellM0 (x : ℝ) : ℝ :=
  broadwellRho0 x * (1 / 2 + (1 / 10) * Real.cos (2 * x))

/-- Second-order ($O(1)$-consistent) $2\pi$-periodic initial profile for the linearized Broadwell
model. -/
noncomputable def broadwellInit2 (x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![broadwellRho0 x, broadwellM0 x, (1 / 2) * broadwellRho0 x]

/-- Third-order ($O(\varepsilon)$-consistent) $2\pi$-periodic initial profile for the linearized
Broadwell model. -/
noncomputable def broadwellInit3 (ε x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![broadwellRho0 x, broadwellM0 x,
    (1 / 2) * broadwellRho0 x - (ε / 4) * deriv broadwellM0 x]

/-- Fourth-order ($O(\varepsilon^2)$-consistent) $2\pi$-periodic initial profile for the
linearized Broadwell model. -/
noncomputable def broadwellInit4 (ε x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![broadwellRho0 x, broadwellM0 x,
    (1 / 2) * broadwellRho0 x - (ε / 4) * deriv broadwellM0 x -
      (ε ^ 2 / 16) * iteratedDeriv 2 broadwellRho0 x]

theorem broadwellRho0_def : broadwellRho0 = fun x ↦ 1 + (3 / 10) * Real.sin (2 * x) := by rfl
@[simp, grind =]
theorem broadwellRho0_apply (x : ℝ) : broadwellRho0 x = 1 + (3 / 10) * Real.sin (2 * x) := by rfl

theorem broadwellM0_def :
    broadwellM0 = fun x ↦ broadwellRho0 x * (1 / 2 + (1 / 10) * Real.cos (2 * x)) := by rfl
theorem broadwellM0_apply (x : ℝ) :
    broadwellM0 x = broadwellRho0 x * (1 / 2 + (1 / 10) * Real.cos (2 * x)) := by rfl

theorem broadwellInit2_def :
    broadwellInit2 = fun x ↦ toLp 2 ![broadwellRho0 x, broadwellM0 x,
      (1 / 2) * broadwellRho0 x] := by rfl

theorem broadwellInit3_def (ε : ℝ) :
    broadwellInit3 ε = fun x ↦ toLp 2 ![broadwellRho0 x, broadwellM0 x,
      (1 / 2) * broadwellRho0 x - (ε / 4) * deriv broadwellM0 x] := by rfl

theorem broadwellInit4_def (ε : ℝ) :
    broadwellInit4 ε = fun x ↦ toLp 2 ![broadwellRho0 x, broadwellM0 x,
      (1 / 2) * broadwellRho0 x - (ε / 4) * deriv broadwellM0 x -
        (ε ^ 2 / 16) * iteratedDeriv 2 broadwellRho0 x] := by rfl

private lemma isScalarTrigPoly_broadwellRho0 : IsScalarTrigPoly 4 broadwellRho0 := by
  have hsin2 : IsScalarTrigPoly 4 (fun x ↦ Real.sin (2 * x)) := by
    simpa using isScalarTrigPoly_mono (by decide : 2 ≤ 4) (isScalarTrigPoly_sin 2)
  exact isScalarTrigPoly_add (isScalarTrigPoly_const 4 1)
    (isScalarTrigPoly_const_mul (3 / 10) hsin2)

private lemma isScalarTrigPoly_broadwellM0 : IsScalarTrigPoly 4 broadwellM0 := by
  have hexp : broadwellM0 = fun x ↦
      (1 / 2 : ℝ) + (1 / 10) * Real.cos (2 * x) +
        ((3 / 20) * Real.sin (2 * x) + (3 / 200) * Real.sin (4 * x)) := by
    ext x; rw [broadwellM0_apply, broadwellRho0_apply]
    have h4 : Real.sin (4 * x) = 2 * Real.sin (2 * x) * Real.cos (2 * x) := by
      rw [show (4 : ℝ) * x = 2 * (2 * x) by ring]; exact Real.sin_two_mul (2 * x)
    rw [h4]; ring
  rw [hexp]
  have hcos2 : IsScalarTrigPoly 4 (fun x ↦ Real.cos (2 * x)) := by
    simpa using isScalarTrigPoly_mono (by decide : 2 ≤ 4) (isScalarTrigPoly_cos 2)
  have hsin2 : IsScalarTrigPoly 4 (fun x ↦ Real.sin (2 * x)) := by
    simpa using isScalarTrigPoly_mono (by decide : 2 ≤ 4) (isScalarTrigPoly_sin 2)
  have hsin4 : IsScalarTrigPoly 4 (fun x ↦ Real.sin (4 * x)) := by
    simpa using isScalarTrigPoly_sin 4
  exact isScalarTrigPoly_add
    (isScalarTrigPoly_add (isScalarTrigPoly_const 4 (1 / 2))
      (isScalarTrigPoly_const_mul (1 / 10) hcos2))
    (isScalarTrigPoly_add (isScalarTrigPoly_const_mul (3 / 20) hsin2)
      (isScalarTrigPoly_const_mul (3 / 200) hsin4))

/-- The second-order Broadwell initial profile belongs to the trigonometric polynomial space
$P_4$. -/
theorem isTrigPoly_broadwellInit2 : IsTrigPoly 4 broadwellInit2 := by
  refine isTrigPoly_of_coords fun i ↦ ?_
  fin_cases i
  · exact isScalarTrigPoly_broadwellRho0
  · exact isScalarTrigPoly_broadwellM0
  · exact isScalarTrigPoly_const_mul (1 / 2) isScalarTrigPoly_broadwellRho0

/-- The third-order Broadwell initial profile belongs to the trigonometric polynomial space $P_4$
for every $\varepsilon \in \mathbb{R}$. -/
theorem isTrigPoly_broadwellInit3 (ε : ℝ) : IsTrigPoly 4 (broadwellInit3 ε) := by
  refine isTrigPoly_of_coords fun i ↦ ?_
  fin_cases i
  · exact isScalarTrigPoly_broadwellRho0
  · exact isScalarTrigPoly_broadwellM0
  · exact isScalarTrigPoly_sub
      (isScalarTrigPoly_const_mul (1 / 2) isScalarTrigPoly_broadwellRho0)
      (isScalarTrigPoly_const_mul (ε / 4) (isScalarTrigPoly_deriv isScalarTrigPoly_broadwellM0))

/-- The fourth-order Broadwell initial profile belongs to the trigonometric polynomial space $P_4$
for every $\varepsilon \in \mathbb{R}$. -/
theorem isTrigPoly_broadwellInit4 (ε : ℝ) : IsTrigPoly 4 (broadwellInit4 ε) := by
  refine isTrigPoly_of_coords fun i ↦ ?_
  fin_cases i
  · exact isScalarTrigPoly_broadwellRho0
  · exact isScalarTrigPoly_broadwellM0
  · exact isScalarTrigPoly_sub
      (isScalarTrigPoly_sub
        (isScalarTrigPoly_const_mul (1 / 2) isScalarTrigPoly_broadwellRho0)
        (isScalarTrigPoly_const_mul (ε / 4)
          (isScalarTrigPoly_deriv isScalarTrigPoly_broadwellM0)))
      (isScalarTrigPoly_const_mul (ε ^ 2 / 16)
        (isScalarTrigPoly_iteratedDeriv isScalarTrigPoly_broadwellRho0 2))

/-- The second-order Broadwell initial profile is nontrivial (`broadwellInit2 ≠ 0`). -/
theorem broadwellInit2_ne_zero : broadwellInit2 ≠ 0 := by
  intro h0
  have hval : broadwellInit2 0 0 = 0 := by rw [h0]; rfl
  have hcalc : broadwellInit2 0 0 = 1 := by simp [broadwellInit2_def]
  linarith

/-- Pointwise equilibrium consistency $Q U_0(x) = 0$ for `broadwellInit2`. -/
theorem broadwellQ_broadwellInit2_eq_zero (x : ℝ) :
    Matrix.toEuclideanLin broadwellQ (broadwellInit2 x) = 0 := by
  ext i; fin_cases i <;> simp [broadwellQ_def, broadwellInit2_def, Matrix.toLpLin_apply]; ring

end Broadwell

/-! ### Linearized Grad's 1D Moment System -/

section GradMoment

/-- Tridiagonal symmetric convection matrix $A$ of the linearized 1D Grad moment system of moment
order $M \in \mathbb{N}$ on `Fin (M + 1)`. -/
noncomputable def gradA (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 + 1 = j.1 then Real.sqrt (j.1 : ℝ)
    else if j.1 + 1 = i.1 then Real.sqrt (i.1 : ℝ)
    else 0

/-- Relaxation matrix $Q = -\mathrm{diag}(0, 0, 0, 1, \dots, 1)$ of the linearized 1D Grad moment
system for $M \ge 3$, embedded via `lowerRightBlock` with conservative dimension $3$ and stiff
rank $M - 2$. -/
def gradQ (M : ℕ) (hM : 3 ≤ M) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  lowerRightBlock (n := M + 1) (r := M - 2) (by omega) (-1)

theorem gradA_def (M : ℕ) :
    gradA M = Matrix.of fun i j ↦
      if i.1 + 1 = j.1 then Real.sqrt (j.1 : ℝ)
      else if j.1 + 1 = i.1 then Real.sqrt (i.1 : ℝ)
      else 0 := by rfl

@[simp, grind =]
theorem gradA_apply (M : ℕ) (i j : Fin (M + 1)) :
    gradA M i j =
      if i.1 + 1 = j.1 then Real.sqrt (j.1 : ℝ)
      else if j.1 + 1 = i.1 then Real.sqrt (i.1 : ℝ)
      else 0 := by rfl

theorem gradQ_def (M : ℕ) (hM : 3 ≤ M) :
    gradQ M hM = lowerRightBlock (n := M + 1) (r := M - 2) (by omega) (-1) := by rfl

/-- Entrywise characterization of `gradQ M hM` as $-\mathrm{diag}(0, 0, 0, 1, \dots, 1)$. -/
@[simp, grind =]
theorem gradQ_apply (M : ℕ) (hM : 3 ≤ M) (i j : Fin (M + 1)) :
    gradQ M hM i j = if i = j ∧ 3 ≤ i.1 then -1 else 0 := by
  rw [gradQ_def, lowerRightBlock_apply]
  have hsub : M + 1 - (M - 2) = 3 := by omega
  by_cases hi : 3 ≤ i.1 <;> by_cases hj : 3 ≤ j.1
  · have hi' : M + 1 - (M - 2) ≤ i.1 := by omega
    have hj' : M + 1 - (M - 2) ≤ j.1 := by omega
    by_cases hij : i = j
    · subst hij; simp [hi, hi']
    · have hne : (⟨i.1 - (M + 1 - (M - 2)), by omega⟩ : Fin (M - 2)) ≠
          ⟨j.1 - (M + 1 - (M - 2)), by omega⟩ := fun h ↦
        hij (Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
      simp [hi, hi', hj', hij, hne]
  · simp [hsub, hi, hj, show i ≠ j by intro h; subst h; exact hj hi]
  · simp [hsub, hi]
  · simp [hsub, hi]

/-- Diagonal-matrix form `gradQ M hM = -Matrix.diagonal (0, 0, 0, 1, …, 1)`. -/
theorem gradQ_eq_neg_diagonal (M : ℕ) (hM : 3 ≤ M) :
    gradQ M hM = -Matrix.diagonal (fun i : Fin (M + 1) ↦ if 3 ≤ i.1 then (1 : ℝ) else 0) := by
  ext i j; rw [gradQ_apply, Matrix.neg_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; by_cases hi : 3 ≤ i.1 <;> simp [hi]
  · simp [hij]

/-- The Grad moment convection matrix `gradA M` is symmetric for every $M \in \mathbb{N}$. -/
theorem isSymm_gradA (M : ℕ) : (gradA M).IsSymm := by
  refine Matrix.IsSymm.ext_iff.mpr fun i j ↦ ?_
  rw [gradA_apply, gradA_apply]; split_ifs <;> first | rfl | omega

/-- For every moment order $M \ge 3$, the linearized 1D Grad moment system is directly in
canonical block-diagonal relaxation form (`IsCanonicalRelaxation`) with identity symmetrizer
blocks $A_{01} = I_3$, $A_{02} = I_{M-2}$ and stiff relaxation block $\hat{S} = -I_{M-2}$. -/
theorem grad_isCanonicalRelaxation (M : ℕ) (hM : 3 ≤ M) :
    IsCanonicalRelaxation (n := M + 1) (r := M - 2) (by omega) (by omega)
      (gradA M) (-1) 1 1 := by
  rw [isCanonicalRelaxation_iff]
  refine ⟨?_, posDef_one _, posDef_one _, ?_, ?_, ?_⟩
  · have hU : IsUnit (-1 : Matrix (Fin (M - 2)) (Fin (M - 2)) ℝ) :=
      ⟨⟨-1, -1, by simp, by simp⟩, rfl⟩
    exact (Matrix.isUnit_iff_isUnit_det _).mp hU
  · rw [blockDiagMatrix_one_one, Matrix.one_mul, Matrix.mul_one, (isSymm_gradA M).eq]
  · have hId : (-1 - ((1 : Matrix (Fin (M - 2)) (Fin (M - 2)) ℝ) * (-1) + (-1)ᵀ * 1)) = 1 := by
      ext i j; simp
    rw [hId]; exact (posDef_one _).posSemidef
  · simp

/-- For every moment order $M \ge 3$, the linearized 1D Grad moment system satisfies Yong's
structural stability condition with $P = I_{M+1}$, $A_0 = I_{M+1}$, and $\hat{S} = -I_{M-2}$. -/
theorem grad_isStructurallyStableWith (M : ℕ) (hM : 3 ≤ M) :
    IsStructurallyStableWith (n := M + 1) (r := M - 2) (by omega) (by omega)
      (gradA M) (gradQ M hM) 1 1 (-1) := by
  have h := (grad_isCanonicalRelaxation M hM).isStructurallyStableWith
  rwa [blockDiagMatrix_one_one, ← gradQ_def M hM] at h

/-- For every moment order $M \ge 3$, the linearized 1D Grad moment system satisfies Yong's
structural stability condition of stiff rank $M - 2$. -/
theorem grad_isStructurallyStable (M : ℕ) (hM : 3 ≤ M) :
    IsStructurallyStable (M - 2) (gradA M) (gradQ M hM) :=
  (grad_isStructurallyStableWith M hM).isStructurallyStable

/-- Convection matrix of the benchmark $M = 5$ six-moment Grad system. -/
noncomputable def gradM5A : Matrix (Fin 6) (Fin 6) ℝ := gradA 5

/-- Relaxation matrix of the benchmark $M = 5$ six-moment Grad system. -/
def gradM5Q : Matrix (Fin 6) (Fin 6) ℝ := gradQ 5 (by decide)

/-- State vector assembly $U = (\rho, w, \theta/\sqrt{2}, \sqrt{3!} f_3, \sqrt{4!} f_4,
\sqrt{5!} f_5)^T$ for the $M = 5$ Grad moment system. -/
noncomputable def gradM5State (ρ w θ f₃ f₄ f₅ : ℝ) : EuclideanSpace ℝ (Fin 6) :=
  toLp 2 ![ρ, w, θ / Real.sqrt 2, Real.sqrt 6 * f₃, Real.sqrt 24 * f₄, Real.sqrt 120 * f₅]

/-- Benchmark $2\pi$-periodic initial profile for the $M = 5$ Grad moment system with
$(\rho, w, \theta)(x, 0) = (\sin(2x) + 11/10, 0, \sqrt{2})$ and $(f_3, f_4, f_5) = (0, 0, 0)$. -/
noncomputable def gradM5Init (x : ℝ) : EuclideanSpace ℝ (Fin 6) :=
  toLp 2 ![Real.sin (2 * x) + 11 / 10, 0, 1, 0, 0, 0]

theorem gradM5A_def : gradM5A = gradA 5 := by rfl
theorem gradM5Q_def : gradM5Q = gradQ 5 (by decide) := by rfl

theorem gradM5State_def (ρ w θ f₃ f₄ f₅ : ℝ) :
    gradM5State ρ w θ f₃ f₄ f₅ =
      toLp 2 ![ρ, w, θ / Real.sqrt 2, Real.sqrt 6 * f₃, Real.sqrt 24 * f₄,
        Real.sqrt 120 * f₅] := by rfl

theorem gradM5Init_def :
    gradM5Init = fun x ↦ toLp 2 ![Real.sin (2 * x) + 11 / 10, 0, 1, 0, 0, 0] := by rfl

/-- Canonical relaxation structure for the $M = 5$ Grad moment benchmark ($n = 6$, $r = 3$). -/
theorem gradM5_isCanonicalRelaxation :
    IsCanonicalRelaxation (by decide : 0 < 3) (by decide : 3 ≤ 6) gradM5A (-1) 1 1 :=
  grad_isCanonicalRelaxation 5 (by decide)

/-- Explicit structural stability witness for the $M = 5$ Grad moment benchmark. -/
theorem gradM5_isStructurallyStableWith :
    IsStructurallyStableWith (by decide : 0 < 3) (by decide : 3 ≤ 6) gradM5A gradM5Q 1 1 (-1) :=
  grad_isStructurallyStableWith 5 (by decide)

/-- Structural stability of stiff rank $3$ for the $M = 5$ Grad moment benchmark. -/
theorem gradM5_isStructurallyStable : IsStructurallyStable 3 gradM5A gradM5Q :=
  grad_isStructurallyStable 5 (by decide)

/-- `gradM5Init` corresponds to plugging $(\rho, w, \theta) = (\sin(2x) + 11/10, 0, \sqrt{2})$
and $(f_3, f_4, f_5) = (0, 0, 0)$ into `gradM5State`. -/
theorem gradM5Init_eq_state (x : ℝ) :
    gradM5Init x = gradM5State (Real.sin (2 * x) + 11 / 10) 0 (Real.sqrt 2) 0 0 0 := by
  have hsqrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  ext i; fin_cases i <;> simp [gradM5Init_def, gradM5State_def, hsqrt2]

/-- The $M = 5$ Grad initial profile belongs to the trigonometric polynomial space $P_2$. -/
theorem isTrigPoly_gradM5Init : IsTrigPoly 2 gradM5Init := by
  refine isTrigPoly_of_coords fun i ↦ ?_
  fin_cases i
  · have hsin2 : IsScalarTrigPoly 2 (fun x ↦ Real.sin (2 * x)) := by
      simpa using isScalarTrigPoly_sin 2
    exact isScalarTrigPoly_add hsin2 (isScalarTrigPoly_const 2 (11 / 10))
  · exact isScalarTrigPoly_const 2 0
  · exact isScalarTrigPoly_const 2 1
  · exact isScalarTrigPoly_const 2 0
  · exact isScalarTrigPoly_const 2 0
  · exact isScalarTrigPoly_const 2 0

/-- The $M = 5$ Grad initial profile is nontrivial (`gradM5Init ≠ 0`). -/
theorem gradM5Init_ne_zero : gradM5Init ≠ 0 := by
  intro h0
  have hval : gradM5Init 0 2 = 0 := by rw [h0]; rfl
  have hcalc : gradM5Init 0 2 = 1 := by simp [gradM5Init_def]
  linarith

/-- The stiff component $W(x, 0) = (f_3, f_4, f_5)$ of `gradM5Init` vanishes identically. -/
@[simp]
theorem stiffPart_gradM5Init (x : ℝ) :
    stiffPart (by decide : 3 ≤ 6) (gradM5Init x) = 0 := by
  ext j; rw [stiffPart_apply, finSplitEquiv_apply_inr, gradM5Init_def]; fin_cases j <;> rfl

/-- Pointwise equilibrium consistency $Q U_0(x) = 0$ for `gradM5Init`. -/
theorem gradM5Q_gradM5Init_eq_zero (x : ℝ) :
    Matrix.toEuclideanLin gradM5Q (gradM5Init x) = 0 := by
  have hQ : gradM5Q = lowerRightBlock (by decide : 3 ≤ 6) (-1) := rfl
  rw [← combineParts_equilPart_stiffPart (by decide : 3 ≤ 6)
    (Matrix.toEuclideanLin gradM5Q (gradM5Init x)), hQ,
    equilPart_toEuclideanLin_lowerRightBlock, stiffPart_toEuclideanLin_lowerRightBlock,
    stiffPart_gradM5Init]
  simp

end GradMoment

end Papers.arxiv_2310_05342
