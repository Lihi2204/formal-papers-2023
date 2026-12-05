module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialin Hong, Baohui Hou, Liying Sun,
   Xiaojing Zhang, "Novel structure-preserving schemes for stochastic
   Klein--Gordon--Schr\"odinger equations with additive noise", arXiv:2305.05117,
   https://arxiv.org/abs/2305.05117. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05117.DiscreteEnergyCharge
public import PaperLib.NumericalAnalysis.FiniteElement.UnitIntervalP1

/-!
# Sine Pseudo-Spectral (`CEFD-SPS`) and Finite Element (`CEFD-FEM`) Charge & Energy Laws

Formalization of Remarks 3.6 and 3.7 (Eqs. (3.3) and (3.16)--(3.21)) of Hong, Hou, Sun, and
Zhang, *Novel structure-preserving schemes for stochastic Klein--Gordon--Schr"odinger equations
with additive noise* (`arXiv:2305.05117v1`, lines 639--766):

1. **Sine Pseudo-Spectral Method (`CEFD-SPS`, Remark 3.6, Eqs. (3.16)--(3.19))**:
   * Trigonometric sine interpolation coefficients `sineSpectralCoeff`, interpolation basis
     `sineInterpBasis`, and interpolation operator `sineInterpOp` (`sineInterpOp_eq_sum_coeff`);
   * Second-order sine pseudo-spectral differentiation matrix `sineSpectralDiffMatrix M a b` and
     proof of symmetry `isSymm_sineSpectralDiffMatrix`;
   * Semi-discrete (`semiDiscreteSPS_avg_charge_evolution`, `semiDiscreteSPS_avg_energy_evolution`)
     and fully-discrete `CEFD-SPS` (`cefdSPS_avg_charge_evolution`, `cefdSPS_avg_energy_evolution`)
     averaged charge and energy evolution laws.
2. **Piecewise-Linear Finite Element Method (`CEFD-FEM`, Remark 3.7, Eqs. (3.3), (3.20)--(3.21))**:
   * On the canonical $P_1$ Dirichlet finite element space
     $\mathcal{V}_h = \mathrm{MeasureTheory.unitP1Submodule}\,m \subset L^2((0, 1))$ with
     $L^2$-projection $\mathcal{P}_h = \mathrm{MeasureTheory.unitP1Proj}\,m$, the symmetric
     discrete Laplacian operator `femLaplacianOp m = -(MeasureTheory.unitP1Laplacian m)` realizing
     $B_h(u, \zeta) = -\sum_{i=0}^{M-1}\int_{x_i}^{x_{i+1}} u_x \zeta_x\,dx$, together with the
     projected $L^2$-product bilinear map
     `femProd m : \mathcal{V}_h \to \mathcal{V}_h \to \mathcal{V}_h`;
   * Fully-discrete `CEFD-FEM` averaged charge and energy evolution laws
     (`cefdFEM_avg_charge_evolution`, `cefdFEM_avg_energy_evolution`), plus a non-vacuity witness
     on `MeasureTheory.unitP1NormalizedTent` (`femLaplacianOp_one_normalizedTent_inner`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_05117

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability
open scoped RealInnerProductSpace NNReal ENNReal

/-! ### 1. Sine Pseudo-Spectral Discretization (`CEFD-SPS`, Remark 3.6) -/

section SinePseudoSpectral

/-- Fundamental sine wavenumber $\mu = \frac{\pi}{b - a}$ on $[a, b]$. -/
@[expose] def sineSpectralWaveNum (a b : ℝ) : ℝ := Real.pi / (b - a)

/-- Uniform interior/boundary collocation node $x_i = a + i \frac{b - a}{M}$. -/
@[expose] def sineSpectralNode (M : ℕ) (a b : ℝ) (i : ℕ) : ℝ :=
  a + (i : ℝ) * ((b - a) / (M : ℝ))

/-- Discrete sine transform coefficient
$\tilde{u}_\ell = \frac{2}{M} \sum_{i=1}^{M-1} u_i \sin(\ell \mu (x_i - a))$. -/
@[expose] def sineSpectralCoeff (M : ℕ) (a b : ℝ) (u : Fin (M - 1) → ℝ)
    (l : Fin (M - 1)) : ℝ :=
  ((2 : ℝ) / (M : ℝ)) * ∑ i : Fin (M - 1),
    u i * Real.sin (((l.val : ℝ) + 1) * sineSpectralWaveNum a b *
      (sineSpectralNode M a b (i.val + 1) - a))

/-- Sine pseudo-spectral interpolation basis function
$X_i(x) = \frac{2}{M} \sum_{\ell=1}^{M-1} \sin(\ell \mu (x_i - a)) \sin(\ell \mu (x - a))$
(Eq. (3.16)). -/
@[expose] def sineInterpBasis (M : ℕ) (a b : ℝ) (i : Fin (M - 1)) (x : ℝ) : ℝ :=
  ((2 : ℝ) / (M : ℝ)) * ∑ l : Fin (M - 1),
    Real.sin (((l.val : ℝ) + 1) * sineSpectralWaveNum a b *
      (sineSpectralNode M a b (i.val + 1) - a)) *
      Real.sin (((l.val : ℝ) + 1) * sineSpectralWaveNum a b * (x - a))

/-- Trigonometric polynomial interpolation operator
$(I_M u)(x) = \sum_{i=1}^{M-1} u_i X_i(x)$ onto $\mathcal{S}_M$. -/
@[expose] def sineInterpOp (M : ℕ) (a b : ℝ) (u : Fin (M - 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin (M - 1), u i * sineInterpBasis M a b i x

/-- Equivalence of the nodal basis expansion $(I_M u)(x) = \sum_{i=1}^{M-1} u_i X_i(x)$ and the
sine spectral series $\sum_{\ell=1}^{M-1} \tilde{u}_\ell \sin(\ell \mu (x - a))$. -/
theorem sineInterpOp_eq_sum_coeff (M : ℕ) (a b : ℝ) (u : Fin (M - 1) → ℝ) (x : ℝ) :
    sineInterpOp M a b u x = ∑ l : Fin (M - 1),
      sineSpectralCoeff M a b u l *
        Real.sin (((l.val : ℝ) + 1) * sineSpectralWaveNum a b * (x - a)) := by
  simp only [sineInterpOp, sineInterpBasis, sineSpectralCoeff, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Second-order sine pseudo-spectral differentiation matrix $\widetilde{\mathbf{A}}$ of size
$(M - 1) \times (M - 1)$ on $[a, b]$ (Eq. (3.17)), using $\csc^2(\theta) = (\sin\theta)^{-2}$. -/
@[expose] def sineSpectralDiffMatrix (M : ℕ) (a b : ℝ) :
    Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ :=
  Matrix.of fun i j ↦
    let μ := sineSpectralWaveNum a b
    let h := (b - a) / (M : ℝ)
    let i' : ℕ := i.val + 1
    let j' : ℕ := j.val + 1
    if i = j then
      -(μ ^ 2 / 6) - ((M : ℝ) ^ 2 * μ ^ 2 / 3) +
        (μ ^ 2 / 2) * (Real.sin ((i' : ℝ) * μ * h))⁻¹ ^ 2
    else
      ((-1 : ℝ) ^ (i' + j' + 1)) * (μ ^ 2 / 2) *
        ((Real.sin ((μ / 2) * ((i' : ℝ) - (j' : ℝ)) * h))⁻¹ ^ 2 -
         (Real.sin ((μ / 2) * ((i' : ℝ) + (j' : ℝ)) * h))⁻¹ ^ 2)

/-- Symmetry $\widetilde{\mathbf{A}}^\top = \widetilde{\mathbf{A}}$ of the sine pseudo-spectral
differentiation matrix. -/
theorem isSymm_sineSpectralDiffMatrix (M : ℕ) (a b : ℝ) :
    (sineSpectralDiffMatrix M a b).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [Matrix.transpose_apply, sineSpectralDiffMatrix, Matrix.of_apply, hij, hji,
      ↓reduceIte]
    have hsin :
        Real.sin ((sineSpectralWaveNum a b / 2) *
          (((j.val + 1 : ℕ) : ℝ) - ((i.val + 1 : ℕ) : ℝ)) * ((b - a) / (M : ℝ))) =
        -Real.sin ((sineSpectralWaveNum a b / 2) *
          (((i.val + 1 : ℕ) : ℝ) - ((j.val + 1 : ℕ) : ℝ)) * ((b - a) / (M : ℝ))) := by
      rw [← Real.sin_neg]; congr 1; ring
    have hexp : (-1 : ℝ) ^ (j.val + 1 + (i.val + 1) + 1) =
        (-1 : ℝ) ^ (i.val + 1 + (j.val + 1) + 1) := by congr 1; omega
    have hplus : ((j.val + 1 : ℕ) : ℝ) + ((i.val + 1 : ℕ) : ℝ) =
        ((i.val + 1 : ℕ) : ℝ) + ((j.val + 1 : ℕ) : ℝ) := add_comm _ _
    rw [hsin, inv_neg, neg_sq, hexp, hplus]

/-- Semi-discrete sine pseudo-spectral averaged charge evolution law (Eq. (3.18)). -/
theorem semiDiscreteSPS_avg_charge_evolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 3 → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : Fin 3, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {M : ℕ} {a b h C₁ C₂ : ℝ} {η₁ η₂ : Fin (M - 1) → ℝ}
    {P₀ Q₀ U₀ V₀ : Ω → Fin (M - 1) → ℝ} {P_M Q_M U_M V_M : ℝ≥0 → Ω → Fin (M - 1) → ℝ}
    (hsys : IsSemiDiscreteKGSSystem ℱ W P hW (sineSpectralDiffMatrix M a b)
      C₁ C₂ η₁ η₂ P₀ Q₀ U₀ V₀ P_M Q_M U_M V_M)
    (t : ℝ≥0) :
    (∫ ω, l2hDiscCharge h (P_M t ω) (Q_M t ω) ∂P) =
      (∫ ω, l2hDiscCharge h (P₀ ω) (Q₀ ω) ∂P) + 2 * C₁ ^ 2 * l2hInner h η₁ η₁ * (t : ℝ) :=
  semiDiscrete_avg_charge_evolution_of_isSymm hW_cont hW_orth
    (isSymm_sineSpectralDiffMatrix M a b) hsys t

/-- Semi-discrete sine pseudo-spectral averaged energy evolution law (Eq. (3.18)). -/
theorem semiDiscreteSPS_avg_energy_evolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 3 → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : Fin 3, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {M : ℕ} {a b h C₁ C₂ : ℝ} {η₁ η₂ : Fin (M - 1) → ℝ}
    {P₀ Q₀ U₀ V₀ : Ω → Fin (M - 1) → ℝ} {P_M Q_M U_M V_M : ℝ≥0 → Ω → Fin (M - 1) → ℝ}
    (hsys : IsSemiDiscreteKGSSystem ℱ W P hW (sineSpectralDiffMatrix M a b)
      C₁ C₂ η₁ η₂ P₀ Q₀ U₀ V₀ P_M Q_M U_M V_M)
    (hsq : IsSemiDiscreteKGSSqIto ℱ W P hW (sineSpectralDiffMatrix M a b)
      C₁ η₁ P₀ Q₀ P_M Q_M U_M)
    (t : ℝ≥0) :
    (∫ ω, l2hDiscEnergy (sineSpectralDiffMatrix M a b) h
        (P_M t ω) (Q_M t ω) (U_M t ω) (V_M t ω) ∂P) =
      (∫ ω, l2hDiscEnergy (sineSpectralDiffMatrix M a b) h
          (P₀ ω) (Q₀ ω) (U₀ ω) (V₀ ω) ∂P) -
        C₂ ^ 2 * l2hInner h η₂ η₂ * (t : ℝ) +
        4 * C₁ ^ 2 * l2hInner h η₁ ((sineSpectralDiffMatrix M a b) *ᵥ η₁) * (t : ℝ) +
        4 * C₁ ^ 2 * ∫ s in Set.Ioc (0 : ℝ≥0) t,
          (∫ ω, l2hInner h (U_M s ω) (hadamardMul η₁ η₁) ∂P) ∂nnvolume :=
  semiDiscrete_avg_energy_evolution_of_isSymm hW_cont hW_orth
    (isSymm_sineSpectralDiffMatrix M a b) hsys hsq t

private lemma sps_euclInner_eq {m : ℕ} (x y : Fin m → ℝ) :
    ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫ = ∑ i : Fin m, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

private lemma sps_l2hInner_eq_mul_euclInner {m : ℕ} (h : ℝ) (x y : Fin m → ℝ) :
    l2hInner h x y = h * ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫ := by
  rw [l2hInner_def, sps_euclInner_eq]

private lemma sps_euclInner_mulVec_symm {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm)
    (x y : EuclideanSpace ℝ (Fin m)) : ⟪x, euclMatrixLM A y⟫ = ⟪euclMatrixLM A x, y⟫ := by
  simp only [euclMatrixLM_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hA.apply i j]; ring

private lemma sps_euclInner_hadamard_comm {m : ℕ} (x y z : EuclideanSpace ℝ (Fin m)) :
    ⟪x, euclHadamardLM m y z⟫ = ⟪euclHadamardLM m x y, z⟫ := by
  simp only [euclHadamardLM_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    hadamardMul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma sps_eucl_step_state_indep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {m : ℕ}
    {P_k Q_k U_k V_k : Ω → Fin m → ℝ} {ΔB₀ ΔB₁ ΔB₂ : Ω → ℝ}
    (hP : MemLp P_k 2 P) (hQ : MemLp Q_k 2 P) (hU : MemLp U_k 2 P) (hV : MemLp V_k 2 P)
    (hind : IndepFun (fun ω ↦ (P_k ω, Q_k ω, U_k ω, V_k ω))
      (fun ω ↦ (ΔB₀ ω, ΔB₁ ω, ΔB₂ ω)) P) :
    IsStepStateIndep P
      (fun ω ↦ WithLp.toLp 2 (P_k ω)) (fun ω ↦ WithLp.toLp 2 (Q_k ω))
      (fun ω ↦ WithLp.toLp 2 (U_k ω)) (fun ω ↦ WithLp.toLp 2 (V_k ω)) ΔB₀ ΔB₁ ΔB₂ := by
  let e : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let φ : (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) →
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ×
        EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) :=
    fun z ↦ (e z.1, e z.2.1, e z.2.2.1, e z.2.2.2)
  exact ⟨e.lipschitzWith.comp_memLp (map_zero e) hP, e.lipschitzWith.comp_memLp (map_zero e) hQ,
    e.lipschitzWith.comp_memLp (map_zero e) hU, e.lipschitzWith.comp_memLp (map_zero e) hV,
    hind.comp (φ := φ) (by fun_prop) measurable_id⟩

/-- **Remark 3.6 (`CEFD-SPS`, Eq. (3.19), averaged charge evolution)**:
the fully-discrete sine pseudo-spectral scheme preserves the discrete averaged charge evolution
law $\mathbb{E}[\mathcal{N}(\mathbf{P}_M^n, \mathbf{Q}_M^n)] =
\mathbb{E}[\mathcal{N}(\mathbf{P}_M^0, \mathbf{Q}_M^0)] +
2 C_1^2 \|\boldsymbol{\eta}_1\|_h^2 t_n$. -/
theorem cefdSPS_avg_charge_evolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ} {a b h C₁ C₂ Δt : ℝ} {η₁ η₂ : Fin (M - 1) → ℝ}
    {P_d Q_d U_d V_d : ℕ → Ω → Fin (M - 1) → ℝ} {ΔB₀ ΔB₁ ΔB₂ : ℕ → Ω → ℝ} {n : ℕ}
    (hNoise : ∀ k < n, IsStepNoiseIncrements P Δt (ΔB₀ k) (ΔB₁ k) (ΔB₂ k))
    (hIndep : ∀ k < n, MemLp (P_d k) 2 P ∧ MemLp (Q_d k) 2 P ∧
      MemLp (U_d k) 2 P ∧ MemLp (V_d k) 2 P ∧
      IndepFun (fun ω ↦ (P_d k ω, Q_d k ω, U_d k ω, V_d k ω))
        (fun ω ↦ (ΔB₀ k ω, ΔB₁ k ω, ΔB₂ k ω)) P)
    (hstep : ∀ k < n, ∀ ω : Ω,
      IsCEFDFullStep (euclMatrixLM (sineSpectralDiffMatrix M a b)) (euclHadamardLM (M - 1))
        C₁ C₂ Δt (ΔB₀ k ω) (ΔB₁ k ω) (ΔB₂ k ω)
        (WithLp.toLp 2 η₁) (WithLp.toLp 2 η₂)
        (WithLp.toLp 2 (P_d k ω)) (WithLp.toLp 2 (Q_d k ω))
        (WithLp.toLp 2 (U_d k ω)) (WithLp.toLp 2 (V_d k ω))
        (WithLp.toLp 2 (P_d (k + 1) ω)) (WithLp.toLp 2 (Q_d (k + 1) ω))
        (WithLp.toLp 2 (U_d (k + 1) ω)) (WithLp.toLp 2 (V_d (k + 1) ω))) :
    (∫ ω, l2hDiscCharge h (P_d n ω) (Q_d n ω) ∂P) =
      (∫ ω, l2hDiscCharge h (P_d 0 ω) (Q_d 0 ω) ∂P) +
        2 * C₁ ^ 2 * l2hInner h η₁ η₁ * ((n : ℝ) * Δt) := by
  let A_op := euclMatrixLM (sineSpectralDiffMatrix M a b)
  let star_op := euclHadamardLM (M - 1)
  have hstar_comm : ∀ x y, star_op x y = star_op y x :=
    fun x y ↦ by ext i; exact mul_comm (WithLp.ofLp x i) (WithLp.ofLp y i)
  have heucl := cefd_avg_charge_general (C₁ := C₁) (Δt := Δt) (η₁ := WithLp.toLp 2 η₁)
    (P_d := fun k ω ↦ WithLp.toLp 2 (P_d k ω)) (Q_d := fun k ω ↦ WithLp.toLp 2 (Q_d k ω))
    (U_d := fun k ω ↦ WithLp.toLp 2 (U_d k ω)) (V_d := fun k ω ↦ WithLp.toLp 2 (V_d k ω))
    hNoise
    (fun k hk ↦
      let ⟨hP, hQ, hU, hV, hind⟩ := hIndep k hk; sps_eucl_step_state_indep hP hQ hU hV hind)
    (fun k hk ω ↦ by
      obtain ⟨_, _, _, _, ⟨rfl, rfl, rfl, rfl⟩, hdet⟩ :=
        (cefdFullStep_iff_split A_op star_op hstar_comm ..).mp (hstep k hk ω)
      exact cefdDetStep_charge_eq A_op star_op
        (sps_euclInner_mulVec_symm (isSymm_sineSpectralDiffMatrix M a b)) hstar_comm
        sps_euclInner_hadamard_comm hdet)
  have hmul_int (f : Ω → ℝ) : (∫ ω, h * f ω ∂P) = h * ∫ ω, f ω ∂P := by
    simpa [smul_eq_mul] using MeasureTheory.integral_const_mul h f
  simp only [l2hDiscCharge_def, discCharge_def, sps_l2hInner_eq_mul_euclInner] at heucl ⊢
  simp_rw [← mul_add, hmul_int]
  rw [heucl]; ring

/-- **Remark 3.6 (`CEFD-SPS`, Eq. (3.19), averaged energy evolution)**:
with the pathwise quadratic Brownian correction
$\frac{1}{2}\Delta t((\Delta B_0^n)^2 + (\Delta B_1^n)^2)C_1^2
\boldsymbol{\eta}_1\cdot\boldsymbol{\eta}_1$
in the velocity update, the fully-discrete sine pseudo-spectral scheme preserves the discrete
averaged energy evolution law. -/
theorem cefdSPS_avg_energy_evolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ} {a b h C₁ C₂ Δt : ℝ} {η₁ η₂ : Fin (M - 1) → ℝ}
    {P_d Q_d U_d V_d : ℕ → Ω → Fin (M - 1) → ℝ} {ΔB₀ ΔB₁ ΔB₂ : ℕ → Ω → ℝ} {n : ℕ}
    (hH0_int : Integrable (fun ω ↦
      l2hDiscEnergy (sineSpectralDiffMatrix M a b) h (P_d 0 ω) (Q_d 0 ω) (U_d 0 ω) (V_d 0 ω)) P)
    (hNoise : ∀ k < n, IsStepNoiseIncrements P Δt (ΔB₀ k) (ΔB₁ k) (ΔB₂ k))
    (hIndep : ∀ k < n, MemLp (P_d k) 2 P ∧ MemLp (Q_d k) 2 P ∧
      MemLp (U_d k) 2 P ∧ MemLp (V_d k) 2 P ∧
      IndepFun (fun ω ↦ (P_d k ω, Q_d k ω, U_d k ω, V_d k ω))
        (fun ω ↦ (ΔB₀ k ω, ΔB₁ k ω, ΔB₂ k ω)) P)
    (hstep : ∀ k < n, ∀ ω : Ω,
      IsCEFDFullStep (euclMatrixLM (sineSpectralDiffMatrix M a b)) (euclHadamardLM (M - 1))
        C₁ C₂ Δt (ΔB₀ k ω) (ΔB₁ k ω) (ΔB₂ k ω)
        (WithLp.toLp 2 η₁) (WithLp.toLp 2 η₂)
        (WithLp.toLp 2 (P_d k ω)) (WithLp.toLp 2 (Q_d k ω))
        (WithLp.toLp 2 (U_d k ω)) (WithLp.toLp 2 (V_d k ω))
        (WithLp.toLp 2 (P_d (k + 1) ω)) (WithLp.toLp 2 (Q_d (k + 1) ω))
        (WithLp.toLp 2 (U_d (k + 1) ω)) (WithLp.toLp 2 (V_d (k + 1) ω))) :
    (∫ ω, l2hDiscEnergy (sineSpectralDiffMatrix M a b) h
        (P_d n ω) (Q_d n ω) (U_d n ω) (V_d n ω) ∂P) =
      (∫ ω, l2hDiscEnergy (sineSpectralDiffMatrix M a b) h
          (P_d 0 ω) (Q_d 0 ω) (U_d 0 ω) (V_d 0 ω) ∂P) -
        C₂ ^ 2 * l2hInner h η₂ η₂ * ((n : ℝ) * Δt) +
        4 * C₁ ^ 2 * l2hInner h η₁ ((sineSpectralDiffMatrix M a b) *ᵥ η₁) * ((n : ℝ) * Δt) +
        4 * C₁ ^ 2 * ∑ k ∈ Finset.range n,
          (∫ ω, l2hInner h (U_d k ω) (hadamardMul η₁ η₁) ∂P) * Δt := by
  by_cases hh0 : h = 0
  · subst hh0; simp [l2hDiscEnergy_def, l2hInner_def]
  · let A_op := euclMatrixLM (sineSpectralDiffMatrix M a b)
    let star_op := euclHadamardLM (M - 1)
    let A_clm : EuclideanSpace ℝ (Fin (M - 1)) →L[ℝ] EuclideanSpace ℝ (Fin (M - 1)) :=
      A_op.toContinuousLinearMap
    let star_blin : EuclideanSpace ℝ (Fin (M - 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (M - 1)) →L[ℝ] EuclideanSpace ℝ (Fin (M - 1)) :=
      ({ toFun := fun x ↦ (star_op x).toContinuousLinearMap
         map_add' := fun x₁ x₂ ↦ by ext y; simp [star_op]
         map_smul' := fun r x ↦ by ext y; simp [star_op] } :
        EuclideanSpace ℝ (Fin (M - 1)) →ₗ[ℝ]
          (EuclideanSpace ℝ (Fin (M - 1)) →L[ℝ]
            EuclideanSpace ℝ (Fin (M - 1)))).toContinuousLinearMap
    have hstar_comm : ∀ x y, star_op x y = star_op y x :=
      fun x y ↦ by ext i; exact mul_comm (WithLp.ofLp x i) (WithLp.ofLp y i)
    have hAclm : A_clm.toLinearMap = A_op := by
      ext x i
      exact congr_arg (fun v : EuclideanSpace ℝ (Fin (M - 1)) ↦ WithLp.ofLp v i)
        (congr_fun (LinearMap.coe_toContinuousLinearMap' A_op) x)
    have hstar_eq : toBilinLinearMap star_blin = star_op := by
      ext x y
      simp only [toBilinLinearMap_apply, star_blin, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk]
    have hdisc (P' Q' U' V' : Fin (M - 1) → ℝ) :
        l2hDiscEnergy (sineSpectralDiffMatrix M a b) h P' Q' U' V' =
          h * discEnergy A_op star_op (WithLp.toLp 2 P') (WithLp.toLp 2 Q')
            (WithLp.toLp 2 U') (WithLp.toLp 2 V') := by
      simp only [l2hDiscEnergy_def, discEnergy_def, sps_l2hInner_eq_mul_euclInner]
      dsimp only [A_op, star_op, euclMatrixLM_apply, euclHadamardLM_apply]
      rw [← WithLp.toLp_add]; ring
    have hH0_eucl : Integrable (fun ω ↦
        discEnergy A_clm.toLinearMap (toBilinLinearMap star_blin)
          (WithLp.toLp 2 (P_d 0 ω)) (WithLp.toLp 2 (Q_d 0 ω))
          (WithLp.toLp 2 (U_d 0 ω)) (WithLp.toLp 2 (V_d 0 ω))) P := by
      simp only [hAclm, hstar_eq]
      have hH0' : Integrable (fun ω ↦ h * discEnergy A_op star_op (WithLp.toLp 2 (P_d 0 ω))
          (WithLp.toLp 2 (Q_d 0 ω)) (WithLp.toLp 2 (U_d 0 ω)) (WithLp.toLp 2 (V_d 0 ω))) P := by
        simpa only [hdisc] using hH0_int
      simpa [hh0] using hH0'.const_mul h⁻¹
    have heucl := cefd_avg_energy_general A_clm star_blin
      (sps_euclInner_mulVec_symm (isSymm_sineSpectralDiffMatrix M a b)) hstar_comm
      (C₁ := C₁) (C₂ := C₂) (Δt := Δt)
      (η₁ := WithLp.toLp 2 η₁) (η₂ := WithLp.toLp 2 η₂)
      (P_d := fun k ω ↦ WithLp.toLp 2 (P_d k ω)) (Q_d := fun k ω ↦ WithLp.toLp 2 (Q_d k ω))
      (U_d := fun k ω ↦ WithLp.toLp 2 (U_d k ω)) (V_d := fun k ω ↦ WithLp.toLp 2 (V_d k ω))
      hH0_eucl hNoise
      (fun k hk ↦
        let ⟨hP, hQ, hU, hV, hind⟩ := hIndep k hk; sps_eucl_step_state_indep hP hQ hU hV hind)
      (fun k hk ω ↦ by
        obtain ⟨_, _, _, _, ⟨rfl, rfl, rfl, rfl⟩, hdet⟩ :=
          (cefdFullStep_iff_split A_op star_op hstar_comm ..).mp (hstep k hk ω)
        exact cefdDetStep_energy_eq A_op star_op
          (sps_euclInner_mulVec_symm (isSymm_sineSpectralDiffMatrix M a b)) hstar_comm
          sps_euclInner_hadamard_comm hdet)
    have hAclm_apply (x) : A_clm x = A_op x :=
      congr_fun (LinearMap.coe_toContinuousLinearMap' A_op) x
    have hstar_apply (x y) : star_blin x y = star_op x y := by
      simp only [star_blin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    simp only [hAclm, hstar_eq, hAclm_apply, hstar_apply] at heucl
    simp_rw [hdisc, integral_const_mul, sps_l2hInner_eq_mul_euclInner]
    have heucl' :
        ∫ (ω : Ω), discEnergy A_op star_op (WithLp.toLp 2 (P_d n ω)) (WithLp.toLp 2 (Q_d n ω))
          (WithLp.toLp 2 (U_d n ω)) (WithLp.toLp 2 (V_d n ω)) ∂P =
        ∫ (ω : Ω), discEnergy A_op star_op (WithLp.toLp 2 (P_d 0 ω)) (WithLp.toLp 2 (Q_d 0 ω))
          (WithLp.toLp 2 (U_d 0 ω)) (WithLp.toLp 2 (V_d 0 ω)) ∂P -
          C₂ ^ 2 * ⟪WithLp.toLp 2 η₂, WithLp.toLp 2 η₂⟫ * (↑n * Δt) +
          4 * C₁ ^ 2 * ⟪WithLp.toLp 2 η₁, A_op (WithLp.toLp 2 η₁)⟫ * (↑n * Δt) +
          4 * C₁ ^ 2 * ∑ x ∈ Finset.range n,
            Δt * ∫ (ω : Ω), ⟪WithLp.toLp 2 (U_d x ω),
              (star_op (WithLp.toLp 2 η₁)) (WithLp.toLp 2 η₁)⟫ ∂P := by
      simpa only [mul_comm (∫ ω, _ ∂P) Δt] using heucl
    dsimp only [A_op, star_op, euclMatrixLM_apply, euclHadamardLM_apply] at heucl'
    rw [heucl']; simp only [mul_add, mul_sub, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by rw [MeasureTheory.integral_const_mul]; ring

end SinePseudoSpectral

/-! ### 2. Piecewise-Linear Finite Element Discretization (`CEFD-FEM`, Remark 3.7) -/

section FiniteElementP1

/-- Discrete finite element Laplacian operator $A_h : \mathcal{V}_h \to \mathcal{V}_h$ on the
$P_1$ Dirichlet finite element space $\mathcal{V}_h = \mathrm{unitP1Submodule}\,m$ defined by
$(A_h U_h, \zeta) = B_h(U_h, \zeta) = -\sum_{i=0}^{m} \int_{x_i}^{x_{i+1}} U_{h,x}\zeta_x\,dx$,
namely $A_h = -\mathrm{unitP1Laplacian}\,m$. -/
@[expose] def femLaplacianOp (m : ℕ) :
    MeasureTheory.unitP1Submodule m →L[ℝ] MeasureTheory.unitP1Submodule m :=
  -(MeasureTheory.unitP1Laplacian m)

/-- Realization of $(A_h u, v) = B_h(u, v) = -c_u^\top K_h c_v$ via the $P_1$ stiffness matrix. -/
theorem inner_femLaplacianOp_eq_neg_stiffness (m : ℕ)
    (u v : MeasureTheory.unitP1Submodule m) :
    ⟪femLaplacianOp m u, v⟫ =
      -dotProduct ((MeasureTheory.unitP1CoordEquiv m).symm u)
        (Matrix.poissonP1Stiffness m *ᵥ (MeasureTheory.unitP1CoordEquiv m).symm v) := by
  simp only [femLaplacianOp, neg_apply, inner_neg_left,
    MeasureTheory.inner_unitP1Laplacian]

/-- Realization of $(A_h u, u) = B_h(u, u) = -\sum_{k=0}^{m} h (u'_k)^2$ in terms of piecewise
element slopes. -/
theorem inner_femLaplacianOp_self_eq_neg_sum_slope_sq (m : ℕ)
    (u : MeasureTheory.unitP1Submodule m) :
    ⟪femLaplacianOp m u, u⟫ = -∑ k : Fin (m + 1),
      (1 / ((m : ℝ) + 1)) *
        (MeasureTheory.unitP1Slope m ((MeasureTheory.unitP1CoordEquiv m).symm u) k.1) ^ 2 := by
  simp only [femLaplacianOp, neg_apply, inner_neg_left,
    MeasureTheory.inner_unitP1Laplacian_eq_sum_slope_sq]

/-- Symmetry $(A_h u, v) = (u, A_h v)$ of the finite element operator $A_h$ on $\mathcal{V}_h$. -/
theorem isSymmetric_femLaplacianOp (m : ℕ) (u v : MeasureTheory.unitP1Submodule m) :
    ⟪femLaplacianOp m u, v⟫ = ⟪u, femLaplacianOp m v⟫ := by
  simp only [femLaplacianOp, neg_apply, inner_neg_left, inner_neg_right, neg_inj]
  exact MeasureTheory.isSymmetric_unitP1Laplacian m u v

/-- Continuous piecewise-linear representative on $[0, 1]$ of an element
$u \in \mathcal{V}_h = \mathrm{unitP1Submodule}\,m$. -/
@[expose] def femFun (m : ℕ) (u : MeasureTheory.unitP1Submodule m) (x : ℝ) : ℝ :=
  ∑ j : Fin m, ((MeasureTheory.unitP1CoordEquiv m).symm u) j *
    Real.hatBasisFun 0 1 (m + 1) (j.1 + 1) x

private lemma continuous_femFun (m : ℕ) (u : MeasureTheory.unitP1Submodule m) :
    Continuous (femFun m u) := by
  unfold femFun
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (continuous_const.mul
      (Real.continuous_hatBasisFun 0 1 (m + 1) (j.1 + 1))).add ih

private lemma femFun_add (m : ℕ) (u v : MeasureTheory.unitP1Submodule m) (x : ℝ) :
    femFun m (u + v) x = femFun m u x + femFun m v x := by
  simp only [femFun, map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma femFun_smul (m : ℕ) (r : ℝ) (u : MeasureTheory.unitP1Submodule m) (x : ℝ) :
    femFun m (r • u) x = r * femFun m u x := by
  simp only [femFun, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private def femProdRaw (m : ℕ) (u v : MeasureTheory.unitP1Submodule m) :
    MeasureTheory.unitP1Submodule m :=
  MeasureTheory.unitP1Proj m
    ((MeasureTheory.memLp_unitInterval_of_continuousOn
      ((continuous_femFun m u).mul (continuous_femFun m v)).continuousOn).toLp
      (femFun m u * femFun m v))

private lemma femProdRaw_add_right (m : ℕ) (u v w : MeasureTheory.unitP1Submodule m) :
    femProdRaw m u (v + w) = femProdRaw m u v + femProdRaw m u w := by
  unfold femProdRaw
  have h1 := (MeasureTheory.memLp_unitInterval_of_continuousOn
    ((continuous_femFun m u).mul (continuous_femFun m (v + w))).continuousOn).coeFn_toLp
  have h2 := (MeasureTheory.memLp_unitInterval_of_continuousOn
    ((continuous_femFun m u).mul (continuous_femFun m v)).continuousOn).coeFn_toLp
  have h3 := (MeasureTheory.memLp_unitInterval_of_continuousOn
    ((continuous_femFun m u).mul (continuous_femFun m w)).continuousOn).coeFn_toLp
  rw [← map_add]
  congr 1; apply Lp.ext_iff.mpr
  filter_upwards [h1, h2, h3, Lp.coeFn_add
    ((MeasureTheory.memLp_unitInterval_of_continuousOn
      ((continuous_femFun m u).mul (continuous_femFun m v)).continuousOn).toLp _)
    ((MeasureTheory.memLp_unitInterval_of_continuousOn
      ((continuous_femFun m u).mul (continuous_femFun m w)).continuousOn).toLp _)]
    with x hx1 hx2 hx3 hxadd
  rw [hx1, hxadd, Pi.add_apply, hx2, hx3, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply,
    femFun_add]; ring

private lemma femProdRaw_smul_right (m : ℕ) (r : ℝ) (u v : MeasureTheory.unitP1Submodule m) :
    femProdRaw m u (r • v) = r • femProdRaw m u v := by
  unfold femProdRaw
  have h1 := (MeasureTheory.memLp_unitInterval_of_continuousOn
    ((continuous_femFun m u).mul (continuous_femFun m (r • v))).continuousOn).coeFn_toLp
  have h2 := (MeasureTheory.memLp_unitInterval_of_continuousOn
    ((continuous_femFun m u).mul (continuous_femFun m v)).continuousOn).coeFn_toLp
  rw [← map_smul]; congr 1; apply Lp.ext_iff.mpr
  filter_upwards [h1, h2, Lp.coeFn_smul r
    ((MeasureTheory.memLp_unitInterval_of_continuousOn
      ((continuous_femFun m u).mul (continuous_femFun m v)).continuousOn).toLp _)]
    with x hx1 hx2 hxsmul
  rw [hx1, hxsmul, Pi.smul_apply, smul_eq_mul, hx2, Pi.mul_apply, Pi.mul_apply,
    femFun_smul]; ring

private lemma femProdRaw_comm (m : ℕ) (u v : MeasureTheory.unitP1Submodule m) :
    femProdRaw m u v = femProdRaw m v u := by
  unfold femProdRaw; congr 1; apply Lp.ext_iff.mpr
  have h1 := (MeasureTheory.memLp_unitInterval_of_continuousOn
    ((continuous_femFun m u).mul (continuous_femFun m v)).continuousOn).coeFn_toLp
  have h2 := (MeasureTheory.memLp_unitInterval_of_continuousOn
    ((continuous_femFun m v).mul (continuous_femFun m u)).continuousOn).coeFn_toLp
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, hx2, Pi.mul_apply, Pi.mul_apply, mul_comm]

/-- $L^2$-projected finite element multiplication $(u, v) \mapsto \mathcal{P}_h(u v)$ on
$\mathcal{V}_h = \mathrm{unitP1Submodule}\,m$ (Eqs. (3.20)--(3.21)). -/
def femProd (m : ℕ) :
    MeasureTheory.unitP1Submodule m →L[ℝ]
      MeasureTheory.unitP1Submodule m →L[ℝ] MeasureTheory.unitP1Submodule m :=
  ({ toFun := fun u ↦
      ({ toFun := fun v ↦ femProdRaw m u v
         map_add' := femProdRaw_add_right m u
         map_smul' := fun r v ↦ femProdRaw_smul_right m r u v } :
        MeasureTheory.unitP1Submodule m →ₗ[ℝ]
          MeasureTheory.unitP1Submodule m).toContinuousLinearMap
     map_add' := fun u₁ u₂ ↦ by
       ext v
       simp only [add_apply, LinearMap.coe_toContinuousLinearMap',
         LinearMap.coe_mk, AddHom.coe_mk]
       rw [femProdRaw_comm, femProdRaw_add_right, femProdRaw_comm m v u₁, femProdRaw_comm m v u₂]
     map_smul' := fun r u ↦ by
       ext v
       simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
         RingHom.id_apply, smul_apply]
       rw [femProdRaw_comm, femProdRaw_smul_right, femProdRaw_comm] } :
    MeasureTheory.unitP1Submodule m →ₗ[ℝ]
      (MeasureTheory.unitP1Submodule m →L[ℝ]
        MeasureTheory.unitP1Submodule m)).toContinuousLinearMap

private lemma femProd_eq_raw (m : ℕ) (u v : MeasureTheory.unitP1Submodule m) :
    femProd m u v = femProdRaw m u v := rfl

/-- Commutativity $\mathcal{P}_h(u v) = \mathcal{P}_h(v u)$ on $\mathcal{V}_h$. -/
theorem femProd_comm (m : ℕ) (u v : MeasureTheory.unitP1Submodule m) :
    femProd m u v = femProd m v u :=
  femProdRaw_comm m u v

/-- Self-adjointness $(u, \mathcal{P}_h(v w)) = (v, \mathcal{P}_h(u w))$ of the $L^2$-projected
finite element product on $\mathcal{V}_h$. -/
theorem inner_femProd_comm (m : ℕ) (u v w : MeasureTheory.unitP1Submodule m) :
    ⟪u, femProd m v w⟫ = ⟪v, femProd m u w⟫ := by
  have hinner_eq (a b c : MeasureTheory.unitP1Submodule m) :
      ⟪a, femProd m b c⟫ = ∫ x in (0 : ℝ)..1, femFun m a x * (femFun m b x * femFun m c x) := by
    rw [real_inner_comm, femProd_eq_raw, femProdRaw, MeasureTheory.inner_unitP1Proj_eq,
      real_inner_comm]
    have ha : (a : MeasureTheory.UnitIntervalL2) =
        ∑ j : Fin m, ((MeasureTheory.unitP1CoordEquiv m).symm a) j •
          MeasureTheory.unitP1HatL2 m j := by
      rw [← MeasureTheory.coe_unitP1CoordEquiv_apply,
        (MeasureTheory.unitP1CoordEquiv m).apply_symm_apply]
    rw [ha, sum_inner]
    simp_rw [inner_smul_left, MeasureTheory.unitP1HatL2_def,
      MeasureTheory.inner_toLp_unitInterval, RCLike.conj_to_real]
    have hsum_int :
        (∑ x : Fin m, ((unitP1CoordEquiv m).symm a) x *
          ∫ x_1 in (0 : ℝ)..1, Real.hatBasisFun 0 1 (m + 1) (x.1 + 1) x_1 *
            (femFun m b * femFun m c) x_1) =
        ∫ x in (0 : ℝ)..1,
          ∑ j : Fin m, ((unitP1CoordEquiv m).symm a) j *
            (Real.hatBasisFun 0 1 (m + 1) (j.1 + 1) x * (femFun m b * femFun m c) x) := by
      induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj, ih, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add]
        · congr 1; ext x; rw [Finset.sum_insert hj]
        · exact (continuous_const.mul
            ((Real.continuous_hatBasisFun 0 1 (m + 1) (j.1 + 1)).mul
              ((continuous_femFun m b).mul (continuous_femFun m c)))).intervalIntegrable 0 1
        · clear j hj ih
          have hcont_s : Continuous (fun x ↦ ∑ j ∈ s, ((unitP1CoordEquiv m).symm a) j *
              (Real.hatBasisFun 0 1 (m + 1) (j.1 + 1) x * (femFun m b * femFun m c) x)) := by
            induction s using Finset.induction_on with
            | empty => simp [continuous_const]
            | @insert k t hk iht =>
              simp_rw [Finset.sum_insert hk]
              exact (continuous_const.mul
                ((Real.continuous_hatBasisFun 0 1 (m + 1) (k.1 + 1)).mul
                  ((continuous_femFun m b).mul (continuous_femFun m c)))).add iht
          exact hcont_s.intervalIntegrable 0 1
    rw [hsum_int]; congr 1; ext x
    simp only [femFun, Pi.mul_apply, Finset.sum_mul, mul_assoc]
  rw [hinner_eq u v w, hinner_eq v u w]
  congr 1; ext x; ring

private lemma inner_toBilin_femProd (m : ℕ) (x y z : MeasureTheory.unitP1Submodule m) :
    ⟪x, toBilinLinearMap (femProd m) y z⟫ = ⟪toBilinLinearMap (femProd m) x y, z⟫ := by
  change ⟪x, femProd m y z⟫ = ⟪femProd m x y, z⟫
  rw [real_inner_comm (y := femProd m x y) (x := z), femProd_comm m y z]
  exact inner_femProd_comm m x z y

/-- Stepwise $L^2$-integrability and independence of discrete finite-element iterates from the
next-step Brownian increments under the canonical Borel $\sigma$-algebra on $\mathcal{V}_h$. -/
def IsFEMStepStateIndep {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) {m : ℕ}
    (P_k Q_k U_k V_k : Ω → MeasureTheory.unitP1Submodule m) (ΔB₀ ΔB₁ ΔB₂ : Ω → ℝ) : Prop :=
  let _ : MeasurableSpace (MeasureTheory.unitP1Submodule m) := borel _
  have _ : BorelSpace (MeasureTheory.unitP1Submodule m) := ⟨rfl⟩
  IsStepStateIndep P P_k Q_k U_k V_k ΔB₀ ΔB₁ ΔB₂

/-- **Remark 3.7 (`CEFD-FEM`, Eq. (3.21), averaged charge evolution)**:
on $\mathcal{V}_h = \mathrm{unitP1Submodule}\,m$ with $L^2$-projection
$\mathcal{P}_h = \mathrm{unitP1Proj}\,m$, the fully-discrete finite element scheme satisfies
$\mathbb{E}[\check{\mathcal{N}}(P_h^n, Q_h^n)] =
\mathbb{E}[\check{\mathcal{N}}(P_h^0, Q_h^0)] +
2 C_1^2 (\mathcal{P}_h \eta_1, \mathcal{P}_h \eta_1) t_n$. -/
theorem cefdFEM_avg_charge_evolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    {C₁ C₂ Δt : ℝ} {η₁ η₂ : MeasureTheory.UnitIntervalL2}
    {P_d Q_d U_d V_d : ℕ → Ω → MeasureTheory.unitP1Submodule m}
    {ΔB₀ ΔB₁ ΔB₂ : ℕ → Ω → ℝ} {n : ℕ}
    (hNoise : ∀ k < n, IsStepNoiseIncrements P Δt (ΔB₀ k) (ΔB₁ k) (ΔB₂ k))
    (hIndep : ∀ k < n, IsFEMStepStateIndep P (P_d k) (Q_d k) (U_d k) (V_d k)
      (ΔB₀ k) (ΔB₁ k) (ΔB₂ k))
    (hstep : ∀ k < n, ∀ ω : Ω,
      IsCEFDFullStep (femLaplacianOp m).toLinearMap (toBilinLinearMap (femProd m))
        C₁ C₂ Δt (ΔB₀ k ω) (ΔB₁ k ω) (ΔB₂ k ω)
        (MeasureTheory.unitP1Proj m η₁) (MeasureTheory.unitP1Proj m η₂)
        (P_d k ω) (Q_d k ω) (U_d k ω) (V_d k ω)
        (P_d (k + 1) ω) (Q_d (k + 1) ω) (U_d (k + 1) ω) (V_d (k + 1) ω)) :
    (∫ ω, discCharge (P_d n ω) (Q_d n ω) ∂P) =
      (∫ ω, discCharge (P_d 0 ω) (Q_d 0 ω) ∂P) +
        2 * C₁ ^ 2 * ⟪MeasureTheory.unitP1Proj m η₁, MeasureTheory.unitP1Proj m η₁⟫ *
          ((n : ℝ) * Δt) := by
  let _ : MeasurableSpace (MeasureTheory.unitP1Submodule m) := borel _
  have _ : BorelSpace (MeasureTheory.unitP1Submodule m) := ⟨rfl⟩
  refine cefd_avg_charge_general hNoise hIndep fun k hk ω ↦ ?_
  obtain ⟨_, _, _, _, ⟨rfl, rfl, rfl, rfl⟩, hdet⟩ :=
    (cefdFullStep_iff_split (femLaplacianOp m).toLinearMap (toBilinLinearMap (femProd m))
      (femProd_comm m) ..).mp (hstep k hk ω)
  exact cefdDetStep_charge_eq (femLaplacianOp m).toLinearMap (toBilinLinearMap (femProd m))
    (fun u v ↦ (isSymmetric_femLaplacianOp m u v).symm) (femProd_comm m)
    (inner_toBilin_femProd m) hdet

/-- **Remark 3.7 (`CEFD-FEM`, Eq. (3.21), averaged energy evolution)**:
with the pathwise quadratic Brownian correction in the velocity update, the fully-discrete
piecewise-linear finite element scheme on $\mathcal{V}_h = \mathrm{unitP1Submodule}\,m$ preserves
the discrete averaged energy evolution law
$\mathbb{E}[\check{\mathcal{H}}(P_h^n, Q_h^n, U_h^n, V_h^n)] =
\mathbb{E}[\check{\mathcal{H}}(P_h^0, Q_h^0, U_h^0, V_h^0)] - C_2^2 \check{\mathcal{Q}}_2 t_n +
4 C_1^2 \check{\mathcal{Q}}_3 t_n +
4 C_1^2 \sum_{i=0}^{n-1} \mathbb{E}[(U_h^i, \mathcal{P}_h((\mathcal{P}_h \eta_1)^2))]\Delta t$. -/
theorem cefdFEM_avg_energy_evolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    {C₁ C₂ Δt : ℝ} {η₁ η₂ : MeasureTheory.UnitIntervalL2}
    {P_d Q_d U_d V_d : ℕ → Ω → MeasureTheory.unitP1Submodule m}
    {ΔB₀ ΔB₁ ΔB₂ : ℕ → Ω → ℝ} {n : ℕ}
    (hH0_int : Integrable (fun ω ↦
      discEnergy (femLaplacianOp m).toLinearMap (toBilinLinearMap (femProd m))
        (P_d 0 ω) (Q_d 0 ω) (U_d 0 ω) (V_d 0 ω)) P)
    (hNoise : ∀ k < n, IsStepNoiseIncrements P Δt (ΔB₀ k) (ΔB₁ k) (ΔB₂ k))
    (hIndep : ∀ k < n, IsFEMStepStateIndep P (P_d k) (Q_d k) (U_d k) (V_d k)
      (ΔB₀ k) (ΔB₁ k) (ΔB₂ k))
    (hstep : ∀ k < n, ∀ ω : Ω,
      IsCEFDFullStep (femLaplacianOp m).toLinearMap (toBilinLinearMap (femProd m))
        C₁ C₂ Δt (ΔB₀ k ω) (ΔB₁ k ω) (ΔB₂ k ω)
        (MeasureTheory.unitP1Proj m η₁) (MeasureTheory.unitP1Proj m η₂)
        (P_d k ω) (Q_d k ω) (U_d k ω) (V_d k ω)
        (P_d (k + 1) ω) (Q_d (k + 1) ω) (U_d (k + 1) ω) (V_d (k + 1) ω)) :
    (∫ ω, discEnergy (femLaplacianOp m).toLinearMap (toBilinLinearMap (femProd m))
        (P_d n ω) (Q_d n ω) (U_d n ω) (V_d n ω) ∂P) =
      (∫ ω, discEnergy (femLaplacianOp m).toLinearMap (toBilinLinearMap (femProd m))
          (P_d 0 ω) (Q_d 0 ω) (U_d 0 ω) (V_d 0 ω) ∂P) -
        C₂ ^ 2 * ⟪MeasureTheory.unitP1Proj m η₂, MeasureTheory.unitP1Proj m η₂⟫ *
          ((n : ℝ) * Δt) +
        4 * C₁ ^ 2 *
          ⟪MeasureTheory.unitP1Proj m η₁, femLaplacianOp m (MeasureTheory.unitP1Proj m η₁)⟫ *
          ((n : ℝ) * Δt) +
        4 * C₁ ^ 2 * ∑ k ∈ Finset.range n,
          (∫ ω, ⟪U_d k ω, femProd m (MeasureTheory.unitP1Proj m η₁)
            (MeasureTheory.unitP1Proj m η₁)⟫ ∂P) * Δt := by
  let _ : MeasurableSpace (MeasureTheory.unitP1Submodule m) := borel _
  have _ : BorelSpace (MeasureTheory.unitP1Submodule m) := ⟨rfl⟩
  refine cefd_avg_energy_general (femLaplacianOp m) (femProd m)
    (fun u v ↦ (isSymmetric_femLaplacianOp m u v).symm)
    (femProd_comm m) hH0_int hNoise hIndep fun k hk ω ↦ ?_
  obtain ⟨_, _, _, _, ⟨rfl, rfl, rfl, rfl⟩, hdet⟩ :=
    (cefdFullStep_iff_split (femLaplacianOp m).toLinearMap (toBilinLinearMap (femProd m))
      (femProd_comm m) ..).mp (hstep k hk ω)
  exact cefdDetStep_energy_eq (femLaplacianOp m).toLinearMap (toBilinLinearMap (femProd m))
    (fun u v ↦ (isSymmetric_femLaplacianOp m u v).symm) (femProd_comm m)
    (inner_toBilin_femProd m) hdet

/-- Non-vacuity witness on $\mathcal{V}_h = \mathrm{unitP1Submodule}\,1$: for the $L^2$-normalized
tent basis function $u = \mathrm{unitP1NormalizedTent}$, $(A_h u, u) = -12 < 0$. -/
theorem femLaplacianOp_one_normalizedTent_inner :
    ⟪femLaplacianOp 1 MeasureTheory.unitP1NormalizedTent,
      MeasureTheory.unitP1NormalizedTent⟫ = -12 := by
  simp only [femLaplacianOp, neg_apply, inner_neg_left,
    MeasureTheory.unitP1Laplacian_one_eq, smul_apply,
    ContinuousLinearMap.id_apply, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, MeasureTheory.norm_unitP1NormalizedTent]
  norm_num

end FiniteElementP1

end Papers.arxiv_2305_05117
