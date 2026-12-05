module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawan Goyal, Süleyman Yıldız, Peter Benner,
   "Deep Learning for Structure-Preserving Universal Stable Koopman-Inspired Embeddings for
   Nonlinear Canonical Hamiltonian Dynamics", arXiv:2308.13835 (v1),
   https://arxiv.org/abs/2308.13835. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13835.SemidefiniteStability

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Benchmark Hamiltonian Systems, Cotangent Lifting, and Decoders

Formalizes Section 4, Section 5, and
Appendix C of `arXiv:2308.13835v1`:

1. **Low-dimensional benchmark Hamiltonians (Section 4, `numerics_section.tex:14–133`)**:
   Nonlinear pendulum Hamiltonian $\mathcal{H}(q, p) = (1 - \cos q) + \frac{1}{2} p^2$,
   nonnegativity (`pendulum_hamiltonian_nonneg`), and canonical ODE Eq. `(4.1)`
   (`paperHamiltonianVectorField_pendulum`); nonlinear oscillator Hamiltonian
   $\mathcal{H}(q, p) = \frac{p^2}{2} + \frac{q^2}{2} + \frac{q^2}{4}$ and its coercivity and
   Lagrange trajectory boundedness (`nonlinearOscillator_stable`); Lotka–Volterra Hamiltonian
   $\mathcal{H}(q, p) = p - e^p + 2q - e^q$ and global upper bound (`lotkaVolterra_bddAbove`).
2. **Cotangent lifting and discretized Hamiltonian PDEs (Section 5,
   `numerics_section.tex:169–321`)**: Block-diagonal cotangent-lift matrix
   $\mathcal{V} = \mathrm{diag}(\mathbf{V}, \mathbf{V})$, symplecticity for orthonormal columns
   $\mathbf{V}^\top \mathbf{V} = \mathbf{I}_r$ (`cotangentLiftMatrix_symplectic`,
   `cotangentLiftMatrix_isSymplecticLifting`, and strict $r = 1 < N = 2$ lifting witness
   `strict_cotangentLift_witness`), spatially discretized Nonlinear Schrödinger Hamiltonian
   (`discreteNLSHamiltonian`, `discreteNLSHamiltonian_nonneg_of_beta_zero`), and spatially
   discretized linear wave Hamiltonian (`discreteWaveHamiltonian`) with canonical operator
   identity $\mathbf{K}\mathbf{z} = \mathbf{J}_{2N}\nabla_{\mathbf{z}}\mathcal{H}_{\mathrm{wave}}$
   for Eq. `(5.3)` (`waveDiscretizedMatrix_eq_hamiltonianVectorField`).
3. **Quadratic-manifold and CNN quad-extension decoders (Appendix C,
   `Canconical_Hamiltonian_Lifting_Stable.tex:488–507`)**: Quadratic-manifold decoder
   $\hat{\mathbf{x}}(\mathbf{y}) = \mathbf{V}\mathbf{y} + \mathbf{H}(\mathbf{y} \otimes \mathbf{y})$
   (`quadraticManifoldDecoder`), reduction to the linear POD decoder at $\mathbf{H} = 0$
   (`quadraticManifoldDecoder_zero_quad`), and the Figure C.1 Hadamard quad-extension block
   $[\mathbf{y}; \mathbf{y} \circ \mathbf{y}] \in \mathbb{R}^{4m}$ (`cnnQuadExtension`,
   `norm_sq_cnnQuadExtension`).

## Main declarations

* `Papers.arxiv_2308_13835.pendulumHamiltonian`,
  `Papers.arxiv_2308_13835.paperHamiltonianVectorField_pendulum`,
  `Papers.arxiv_2308_13835.nonlinearOscillator_stable`,
  `Papers.arxiv_2308_13835.lotkaVolterra_bddAbove`
* `Papers.arxiv_2308_13835.cotangentLiftMatrix`,
  `Papers.arxiv_2308_13835.cotangentLiftMatrix_symplectic`,
  `Papers.arxiv_2308_13835.cotangentLiftMatrix_isSymplecticLifting`,
  `Papers.arxiv_2308_13835.strict_cotangentLift_witness`
* `Papers.arxiv_2308_13835.discreteNLSHamiltonian`,
  `Papers.arxiv_2308_13835.discreteWaveHamiltonian`,
  `Papers.arxiv_2308_13835.waveDiscretizedMatrix`,
  `Papers.arxiv_2308_13835.waveDiscretizedMatrix_eq_hamiltonianVectorField`
* `Papers.arxiv_2308_13835.quadraticManifoldDecoder`,
  `Papers.arxiv_2308_13835.quadraticManifoldDecoder_zero_quad`,
  `Papers.arxiv_2308_13835.cnnQuadExtension`,
  `Papers.arxiv_2308_13835.norm_sq_cnnQuadExtension`

## Source correspondence

* `numerics_section.tex`, Sections 4–5 (`lines 15–321`).
* `Canconical_Hamiltonian_Lifting_Stable.tex`, Appendix C
  (`lines 488–507`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix PaperLib Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2308_13835

noncomputable section

private def coordCLM (i : Fin 1 ⊕ Fin 1) :
    EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ z.ofLp i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma coordCLM_apply (i : Fin 1 ⊕ Fin 1) (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    coordCLM i z = z.ofLp i := rfl

private lemma fderiv_coord_inl_one {x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)} :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ z.ofLp (Sum.inl 0))
      (coordCLM (Sum.inl 0)) x :=
  (coordCLM (Sum.inl 0)).hasFDerivAt

private lemma fderiv_coord_inr_one {x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)} :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ z.ofLp (Sum.inr 0))
      (coordCLM (Sum.inr 0)) x :=
  (coordCLM (Sum.inr 0)).hasFDerivAt

private lemma paperHamiltonianVectorField_one_dim
    {H : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ}
    {x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)} {dq dp : ℝ}
    (hH : HasFDerivAt H
      (dq • coordCLM (Sum.inl 0) + dp • coordCLM (Sum.inr 0)) x) :
    (paperHamiltonianVectorField H x).ofLp (Sum.inl 0) = dp ∧
      (paperHamiltonianVectorField H x).ofLp (Sum.inr 0) = -dq := by
  let gradX : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    WithLp.toLp 2 (Sum.elim (fun _ ↦ dq) (fun _ ↦ dp))
  have hdual : dq • coordCLM (Sum.inl 0) + dp • coordCLM (Sum.inr 0) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))) gradX := by
    ext v
    have hv_dual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))) gradX v =
        ⟪gradX, v⟫_ℝ := by
      simp
    rw [hv_dual, PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [add_apply, smul_apply, coordCLM_apply, smul_eq_mul, gradX,
      Sum.elim_inl, Sum.elim_inr, RCLike.inner_apply, conj_trivial]
    ring
  have hg : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))).symm (fderiv ℝ H x) =
      gradX := by
    rw [hH.fderiv, hdual, LinearIsometryEquiv.symm_apply_apply]
  rw [paperHamiltonianVectorField_def, hg]
  change (paperSymplecticMatrix 1 *ᵥ gradX.ofLp) (Sum.inl 0) = dp ∧
    (paperSymplecticMatrix 1 *ᵥ gradX.ofLp) (Sum.inr 0) = -dq
  simp [paperSymplecticMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, gradX]

/-! ### 1. Low-Dimensional Benchmark Hamiltonians (Section 4) -/

section LowDimensionalModels

/-- Ideal nonlinear pendulum Hamiltonian $\mathcal{H}(q, p) = (1 - \cos q) + \frac{1}{2} p^2$
from Section 4.1 (`numerics_section.tex:25`). -/
def pendulumHamiltonian (q p : ℝ) : ℝ :=
  (1 - Real.cos q) + p ^ 2 / 2

/-- Definitional expansion of `pendulumHamiltonian`. -/
theorem pendulumHamiltonian_def (q p : ℝ) :
    pendulumHamiltonian q p = (1 - Real.cos q) + p ^ 2 / 2 :=
  rfl

/-- Nonnegativity $\mathcal{H}(q, p) \ge 0$ of the nonlinear pendulum Hamiltonian. -/
theorem pendulum_hamiltonian_nonneg (q p : ℝ) : 0 ≤ pendulumHamiltonian q p := by
  rw [pendulumHamiltonian_def]
  have hcos : Real.cos q ≤ 1 := Real.cos_le_one q
  linarith [sq_nonneg p]

/-- Canonical Hamiltonian vector field of `pendulumHamiltonian` on
`EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)` reproduces Eq. `(4.1)`
($\dot{q} = p$, $\dot{p} = -\sin q$, `numerics_section.tex:16–22`). -/
theorem paperHamiltonianVectorField_pendulum
    (x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    let H := fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
      pendulumHamiltonian (z.ofLp (Sum.inl 0)) (z.ofLp (Sum.inr 0))
    (paperHamiltonianVectorField H x).ofLp (Sum.inl 0) = x.ofLp (Sum.inr 0) ∧
      (paperHamiltonianVectorField H x).ofLp (Sum.inr 0) =
        -Real.sin (x.ofLp (Sum.inl 0)) := by
  intro H
  set q : ℝ := x.ofLp (Sum.inl 0)
  set p : ℝ := x.ofLp (Sum.inr 0)
  have hq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ z.ofLp (Sum.inl 0))
      (coordCLM (Sum.inl 0)) x :=
    fderiv_coord_inl_one
  have hp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ z.ofLp (Sum.inr 0))
      (coordCLM (Sum.inr 0)) x :=
    fderiv_coord_inr_one
  have hcos : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
      1 - Real.cos (z.ofLp (Sum.inl 0)))
      ((Real.sin q) • coordCLM (Sum.inl 0)) x := by
    have h1 := ((hasDerivAt_const q (1 : ℝ)).fun_sub (Real.hasDerivAt_cos q)).comp_hasFDerivAt x hq
    have hcoeff : (0 : ℝ) - -Real.sin q = Real.sin q := by ring
    rw [hcoeff] at h1
    exact h1
  have hp2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
      (z.ofLp (Sum.inr 0)) ^ 2 / 2)
      (p • coordCLM (Sum.inr 0)) x := by
    have h1 := ((hasDerivAt_pow 2 p).div_const 2).comp_hasFDerivAt x hp
    have hcoeff : ((2 : ℕ) : ℝ) * p ^ (2 - 1) / 2 = p := by norm_num
    rw [hcoeff] at h1
    exact h1
  have hsum : HasFDerivAt H
      ((Real.sin q) • coordCLM (Sum.inl 0) + p • coordCLM (Sum.inr 0)) x :=
    hcos.add hp2
  exact paperHamiltonianVectorField_one_dim hsum

/-- Nonlinear oscillator Hamiltonian $\mathcal{H}(q, p) = \frac{p^2}{2} + \frac{q^2}{2} +
\frac{q^2}{4}$ from Section 4.2 (`numerics_section.tex:83`). -/
def nonlinearOscillatorHamiltonian (q p : ℝ) : ℝ :=
  p ^ 2 / 2 + q ^ 2 / 2 + q ^ 2 / 4

/-- Definitional expansion of `nonlinearOscillatorHamiltonian`. -/
theorem nonlinearOscillatorHamiltonian_def (q p : ℝ) :
    nonlinearOscillatorHamiltonian q p = p ^ 2 / 2 + q ^ 2 / 2 + q ^ 2 / 4 :=
  rfl

/-- Coercivity and Lagrange trajectory boundedness of `nonlinearOscillatorHamiltonian` on
`EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)`. -/
theorem nonlinearOscillator_stable :
    IsCoerciveHamiltonian
      (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
        nonlinearOscillatorHamiltonian (x.ofLp (Sum.inl 0)) (x.ofLp (Sum.inr 0))) ∧
    IsLagrangeStableHamiltonian
      (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
        nonlinearOscillatorHamiltonian (x.ofLp (Sum.inl 0)) (x.ofLp (Sum.inr 0))) := by
  have hcoerc : IsCoerciveHamiltonian
      (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
        nonlinearOscillatorHamiltonian (x.ofLp (Sum.inl 0)) (x.ofLp (Sum.inr 0))) := by
    refine ⟨⟨0, ?_⟩, ?_⟩
    · rintro _ ⟨x, rfl⟩
      dsimp only [nonlinearOscillatorHamiltonian]
      positivity
    · rw [ODE.isRadiallyUnbounded_iff]
      intro R
      set M : ℝ := max R 0
      refine ⟨Real.sqrt (2 * M) + 1, by positivity, fun x hx ↦ ?_⟩
      dsimp only [nonlinearOscillatorHamiltonian]
      set q : ℝ := x.ofLp (Sum.inl 0)
      set p : ℝ := x.ofLp (Sum.inr 0)
      have hnorm_sq : ‖x‖ ^ 2 = q ^ 2 + p ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
        simp [q, p, Real.norm_eq_abs, sq_abs]
      have hM_nonneg : 0 ≤ M := le_max_right R 0
      have hR_le_M : R ≤ M := le_max_left R 0
      have hsq_ge : 2 * M ≤ q ^ 2 + p ^ 2 := by
        calc 2 * M = Real.sqrt (2 * M) ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
          _ = q ^ 2 + p ^ 2 := hnorm_sq
      linarith [sq_nonneg q]
  exact ⟨hcoerc, hcoerc.isLagrangeStableHamiltonian⟩

/-- Lotka–Volterra canonical Hamiltonian $\mathcal{H}(q, p) = p - e^p + 2q - e^q$ from
Section 4.3 (`numerics_section.tex:132`). -/
def lotkaVolterraHamiltonian (q p : ℝ) : ℝ :=
  p - Real.exp p + 2 * q - Real.exp q

/-- Definitional expansion of `lotkaVolterraHamiltonian`. -/
theorem lotkaVolterraHamiltonian_def (q p : ℝ) :
    lotkaVolterraHamiltonian q p = p - Real.exp p + 2 * q - Real.exp q :=
  rfl

/-- Upper boundedness $\mathcal{H}(q, p) \le 2\ln 2 - 3$ of the Lotka–Volterra Hamiltonian. -/
theorem lotkaVolterra_bddAbove :
    BddAbove (Set.range (Function.uncurry lotkaVolterraHamiltonian)) := by
  refine ⟨2 * Real.log 2 - 3, ?_⟩
  rintro _ ⟨⟨q, p⟩, rfl⟩
  rw [Function.uncurry, lotkaVolterraHamiltonian_def]
  have hp : p + 1 ≤ Real.exp p := Real.add_one_le_exp p
  have hq_shift : (q - Real.log 2) + 1 ≤ Real.exp (q - Real.log 2) :=
    Real.add_one_le_exp (q - Real.log 2)
  have hexp_shift : Real.exp (q - Real.log 2) = Real.exp q / 2 := by
    rw [Real.exp_sub, Real.exp_log (by norm_num)]
  linarith

end LowDimensionalModels

/-! ### 2. Cotangent Lifting and Discretized PDE Hamiltonians (Section 5) -/

section HighDimensionalAndCotangentLift

/-- Block-diagonal cotangent-lift projection matrix
$\mathcal{V} = \begin{bmatrix} \mathbf{V} & 0 \\ 0 & \mathbf{V} \end{bmatrix} \in
\mathbb{R}^{2N \times 2r}$ from Section 5 (`numerics_section.tex:170`). -/
def cotangentLiftMatrix {N r : ℕ} (V : Matrix (Fin N) (Fin r) ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin r ⊕ Fin r) ℝ :=
  Matrix.fromBlocks V 0 0 V

/-- Definitional expansion of `cotangentLiftMatrix`. -/
theorem cotangentLiftMatrix_def {N r : ℕ} (V : Matrix (Fin N) (Fin r) ℝ) :
    cotangentLiftMatrix V = Matrix.fromBlocks V 0 0 V :=
  rfl

/-- **Symplecticity of cotangent lifting (Section 5, `numerics_section.tex:170`)**: Whenever
$\mathbf{V} \in \mathbb{R}^{N \times r}$ has orthonormal columns ($\mathbf{V}^\top \mathbf{V} =
\mathbf{I}_r$), the cotangent-lift matrix $\mathcal{V} = \mathrm{diag}(\mathbf{V}, \mathbf{V})$
satisfies $\mathcal{V}^\top \mathbf{J}_{2N} \mathcal{V} = \mathbf{J}_{2r}$. -/
theorem cotangentLiftMatrix_symplectic {N r : ℕ}
    {V : Matrix (Fin N) (Fin r) ℝ} (hV : Vᵀ * V = 1) :
    (cotangentLiftMatrix V)ᵀ * paperSymplecticMatrix N * cotangentLiftMatrix V =
      paperSymplecticMatrix r := by
  rw [cotangentLiftMatrix_def, paperSymplecticMatrix_def, paperSymplecticMatrix_def,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [hV]

/-- Linear cotangent lifting $x \mapsto \mathcal{V} x$ induced by an orthonormal matrix
$\mathbf{V} \in \mathbb{R}^{N \times r}$ ($\mathbf{V}^\top \mathbf{V} = \mathbf{I}_r$) is a
symplectic transformation and symplectic lifting ($r \le N$) in the sense of Definition 1. -/
theorem cotangentLiftMatrix_isSymplecticLifting {N r : ℕ}
    {V : Matrix (Fin N) (Fin r) ℝ} (hV : Vᵀ * V = 1) :
    IsSymplecticLifting (fun x : EuclideanSpace ℝ (Fin r ⊕ Fin r) ↦
      (cotangentLiftMatrix V).toEuclideanLin x) := by
  let L : EuclideanSpace ℝ (Fin r ⊕ Fin r) →L[ℝ] EuclideanSpace ℝ (Fin N ⊕ Fin N) :=
    LinearMap.toContinuousLinearMap (cotangentLiftMatrix V).toEuclideanLin
  have hL_eq : (fun x : EuclideanSpace ℝ (Fin r ⊕ Fin r) ↦
      (cotangentLiftMatrix V).toEuclideanLin x) = ⇑L := rfl
  have htrans : IsSymplecticTransformation (fun x : EuclideanSpace ℝ (Fin r ⊕ Fin r) ↦
      (cotangentLiftMatrix V).toEuclideanLin x) := by
    rw [hL_eq]
    refine ⟨L.differentiable, fun x ↦ ?_⟩
    have hjac : jacobianMatrix (⇑L) x = cotangentLiftMatrix V := by
      rw [jacobianMatrix_def, ContinuousLinearMap.fderiv]
      ext i j
      rw [LinearMap.toMatrix_apply]
      change ((cotangentLiftMatrix V).toEuclideanLin
          ((EuclideanSpace.basisFun (Fin r ⊕ Fin r) ℝ).toBasis j)).ofLp i =
        cotangentLiftMatrix V i j
      change (cotangentLiftMatrix V *ᵥ
          ((EuclideanSpace.basisFun (Fin r ⊕ Fin r) ℝ).toBasis j).ofLp) i =
        cotangentLiftMatrix V i j
      simp [EuclideanSpace.basisFun_apply, Matrix.mulVec, dotProduct]
    rw [hjac]
    exact cotangentLiftMatrix_symplectic hV
  exact htrans.isSymplecticLifting

/-- Concrete strict symplectic lifting witness ($r = 1 < N = 2$) via cotangent lifting with
$\mathbf{V} = [1, 0]^\top$. -/
theorem strict_cotangentLift_witness :
    ∃ (V : Matrix (Fin 2) (Fin 1) ℝ),
      IsSymplecticLifting (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
        (cotangentLiftMatrix V).toEuclideanLin x) := by
  refine ⟨Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then 1 else 0, ?_⟩
  apply cotangentLiftMatrix_isSymplecticLifting
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply]

/-- Spatially discretized Nonlinear Schrödinger (NLS) canonical Hamiltonian
$$\mathcal{H}_{\mathrm{NLS}}(\mathbf{q}, \mathbf{p}) =
  \frac{\Delta \zeta}{2} \sum_{j=0}^{N-1} \left(
    \alpha ((\mathbf{D}_\zeta \mathbf{q})_j^2 + (\mathbf{D}_\zeta \mathbf{p})_j^2) -
    \frac{\beta}{2} (q_j^2 + p_j^2)^2 \right)$$
from Section 5.1 (`numerics_section.tex:184–191`). -/
def discreteNLSHamiltonian {N : ℕ} (dZeta alpha beta : ℝ)
    (Dzeta : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N ⊕ Fin N)) : ℝ :=
  let q : Fin N → ℝ := fun j ↦ x.ofLp (Sum.inl j)
  let p : Fin N → ℝ := fun j ↦ x.ofLp (Sum.inr j)
  (dZeta / 2) * ∑ j : Fin N,
    (alpha * (((Dzeta *ᵥ q) j) ^ 2 + ((Dzeta *ᵥ p) j) ^ 2) -
      (beta / 2) * (q j ^ 2 + p j ^ 2) ^ 2)

/-- Definitional expansion of `discreteNLSHamiltonian`. -/
theorem discreteNLSHamiltonian_def {N : ℕ} (dZeta alpha beta : ℝ)
    (Dzeta : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    discreteNLSHamiltonian dZeta alpha beta Dzeta x =
      (dZeta / 2) * ∑ j : Fin N,
        (alpha * (((Dzeta *ᵥ (fun k ↦ x.ofLp (Sum.inl k))) j) ^ 2 +
          ((Dzeta *ᵥ (fun k ↦ x.ofLp (Sum.inr k))) j) ^ 2) -
          (beta / 2) * (x.ofLp (Sum.inl j) ^ 2 + x.ofLp (Sum.inr j) ^ 2) ^ 2) :=
  rfl

/-- In the linear regime $\beta = 0$ with $\Delta \zeta \ge 0$ and $\alpha \ge 0$,
`discreteNLSHamiltonian` is nonnegative everywhere. -/
theorem discreteNLSHamiltonian_nonneg_of_beta_zero {N : ℕ} {dZeta alpha : ℝ}
    (hd : 0 ≤ dZeta) (ha : 0 ≤ alpha) (Dzeta : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    0 ≤ discreteNLSHamiltonian dZeta alpha 0 Dzeta x := by
  rw [discreteNLSHamiltonian_def]
  have hsum : 0 ≤ ∑ j : Fin N,
      (alpha * (((Dzeta *ᵥ (fun k ↦ x.ofLp (Sum.inl k))) j) ^ 2 +
        ((Dzeta *ᵥ (fun k ↦ x.ofLp (Sum.inr k))) j) ^ 2) -
        (0 / 2) * (x.ofLp (Sum.inl j) ^ 2 + x.ofLp (Sum.inr j) ^ 2) ^ 2) := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    simp only [zero_div, zero_mul, sub_zero]
    positivity
  positivity

/-- Spatially discretized linear wave canonical Hamiltonian
$$\mathcal{H}_{\mathrm{wave}}(\mathbf{q}, \mathbf{p}) =
  \frac{\Delta \zeta}{2} \sum_{j=0}^{N-1} \left(
    ((\mathbf{D}_\zeta \mathbf{q})_j)^2 + p_j^2 \right)$$
from Section 5.2 (`numerics_section.tex:310–321`). -/
def discreteWaveHamiltonian {N : ℕ} (dZeta : ℝ)
    (Dzeta : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N ⊕ Fin N)) : ℝ :=
  let q : Fin N → ℝ := fun j ↦ x.ofLp (Sum.inl j)
  let p : Fin N → ℝ := fun j ↦ x.ofLp (Sum.inr j)
  (dZeta / 2) * ∑ j : Fin N, (((Dzeta *ᵥ q) j) ^ 2 + p j ^ 2)

/-- Definitional expansion of `discreteWaveHamiltonian`. -/
theorem discreteWaveHamiltonian_def {N : ℕ} (dZeta : ℝ)
    (Dzeta : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    discreteWaveHamiltonian dZeta Dzeta x =
      (dZeta / 2) * ∑ j : Fin N,
        (((Dzeta *ᵥ (fun k ↦ x.ofLp (Sum.inl k))) j) ^ 2 + x.ofLp (Sum.inr j) ^ 2) :=
  rfl

/-- Discretized wave system matrix
$\mathbf{K} = \begin{bmatrix} \mathbf{0} & \mathbf{I}_N \\ \mathbf{D}_{\zeta\zeta} & \mathbf{0}
\end{bmatrix}$ from Eq. `(5.3)` (`\label{eqn:Wave-Ham-ODE}`, `numerics_section.tex:314–320`). -/
def waveDiscretizedMatrix {N : ℕ} (Dzz : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks 0 1 Dzz 0

/-- Definitional expansion of `waveDiscretizedMatrix`. -/
theorem waveDiscretizedMatrix_def {N : ℕ} (Dzz : Matrix (Fin N) (Fin N) ℝ) :
    waveDiscretizedMatrix Dzz = Matrix.fromBlocks 0 1 Dzz 0 :=
  rfl

/-- **Hamiltonian structure of the discretized wave equation (Section 5.2)**: Whenever
$\mathbf{D}_{\zeta\zeta} =
-\mathbf{D}_\zeta^\top \mathbf{D}_\zeta$, the linear vector field $\mathbf{K}\mathbf{z}$ of Eq.
`(5.3)` equals the canonical Hamiltonian vector field $\mathbf{J}_{2N}\nabla_{\mathbf{z}}
\mathcal{H}_{\mathrm{wave}}(\mathbf{z})$ (normalized with $\Delta \zeta = 1$). -/
theorem waveDiscretizedMatrix_eq_hamiltonianVectorField {N : ℕ}
    (Dzeta : Matrix (Fin N) (Fin N) ℝ) (z : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    (waveDiscretizedMatrix (-(Dzetaᵀ * Dzeta))).toEuclideanLin z =
      paperHamiltonianVectorField (discreteWaveHamiltonian 1 Dzeta) z := by
  let H := discreteWaveHamiltonian 1 Dzeta
  have hH_eq : ∀ w : EuclideanSpace ℝ (Fin N ⊕ Fin N),
      H w = (1 / 2) * ∑ j : Fin N,
        (((Dzeta *ᵥ (fun k ↦ w.ofLp (Sum.inl k))) j) ^ 2 + w.ofLp (Sum.inr j) ^ 2) := by
    intro w
    dsimp [H]
    rw [discreteWaveHamiltonian_def]
  let gradW : EuclideanSpace ℝ (Fin N ⊕ Fin N) :=
    WithLp.toLp 2 (Sum.elim
      (fun i ↦ ((Dzetaᵀ * Dzeta) *ᵥ (fun k ↦ z.ofLp (Sum.inl k))) i)
      (fun i ↦ z.ofLp (Sum.inr i)))
  have hH_fderiv : HasFDerivAt H
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N ⊕ Fin N))) gradW) z := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hdiff : ∀ h : EuclideanSpace ℝ (Fin N ⊕ Fin N),
        H (z + h) - H z -
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N ⊕ Fin N))) gradW h =
        (1 / 2) * ∑ j : Fin N,
          (((Dzeta *ᵥ (fun k ↦ h.ofLp (Sum.inl k))) j) ^ 2 + h.ofLp (Sum.inr j) ^ 2) := by
      intro h
      have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N ⊕ Fin N))) gradW h =
          ⟪gradW, h⟫_ℝ := by
        simp
      rw [hH_eq (z + h), hH_eq z, hdual, PiLp.inner_apply, Fintype.sum_sum_type]
      have hlin : ∀ j : Fin N,
          (Dzeta *ᵥ (fun k ↦ (z + h).ofLp (Sum.inl k))) j =
            (Dzeta *ᵥ (fun k ↦ z.ofLp (Sum.inl k))) j +
              (Dzeta *ᵥ (fun k ↦ h.ofLp (Sum.inl k))) j := by
        intro j
        simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
      have hcross :
          ∑ j : Fin N, ((Dzeta *ᵥ (fun k ↦ z.ofLp (Sum.inl k))) j *
            (Dzeta *ᵥ (fun k ↦ h.ofLp (Sum.inl k))) j) =
          ∑ i : Fin N,
            inner ℝ (gradW.ofLp (Sum.inl i)) (h.ofLp (Sum.inl i)) := by
        simp only [gradW, Sum.elim_inl, RCLike.inner_apply, conj_trivial,
          Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
        calc ∑ j : Fin N, ((∑ k : Fin N, Dzeta j k * z.ofLp (Sum.inl k)) *
              (∑ i : Fin N, Dzeta j i * h.ofLp (Sum.inl i)))
          _ = ∑ j : Fin N, ∑ i : Fin N,
                ((∑ k : Fin N, Dzeta j k * Dzeta j i * z.ofLp (Sum.inl k)) *
                  h.ofLp (Sum.inl i)) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_mul, Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ ↦ by ring
          _ = ∑ i : Fin N, ∑ j : Fin N,
                ((∑ k : Fin N, Dzeta j k * Dzeta j i * z.ofLp (Sum.inl k)) *
                  h.ofLp (Sum.inl i)) := Finset.sum_comm
          _ = ∑ i : Fin N,
                h.ofLp (Sum.inl i) *
                  (∑ x : Fin N, (∑ j : Fin N, Dzeta j i * Dzeta j x) * z.ofLp (Sum.inl x)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Finset.sum_mul]
              have hswap :
                  ∑ j : Fin N, ∑ k : Fin N, Dzeta j k * Dzeta j i * z.ofLp (Sum.inl k) =
                  ∑ x : Fin N, (∑ j : Fin N, Dzeta j i * Dzeta j x) * z.ofLp (Sum.inl x) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun j _ ↦ by ring
              rw [hswap]
              ring
      have hp_cross :
          ∑ j : Fin N, (z.ofLp (Sum.inr j) * h.ofLp (Sum.inr j)) =
          ∑ i : Fin N, inner ℝ (gradW.ofLp (Sum.inr i)) (h.ofLp (Sum.inr i)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [gradW, Sum.elim_inr, RCLike.inner_apply, conj_trivial]
        ring
      simp_rw [hlin]
      rw [← hcross, ← hp_cross, ← Finset.sum_add_distrib]
      have hsum_alg :
          (1 / 2 : ℝ) * ∑ j : Fin N,
              (((Dzeta *ᵥ (fun k ↦ z.ofLp (Sum.inl k))) j +
                (Dzeta *ᵥ (fun k ↦ h.ofLp (Sum.inl k))) j) ^ 2 +
                (z.ofLp (Sum.inr j) + h.ofLp (Sum.inr j)) ^ 2) -
            (1 / 2 : ℝ) * ∑ j : Fin N,
              (((Dzeta *ᵥ (fun k ↦ z.ofLp (Sum.inl k))) j) ^ 2 + z.ofLp (Sum.inr j) ^ 2) -
            ∑ j : Fin N,
              ((Dzeta *ᵥ (fun k ↦ z.ofLp (Sum.inl k))) j *
                (Dzeta *ᵥ (fun k ↦ h.ofLp (Sum.inl k))) j +
                z.ofLp (Sum.inr j) * h.ofLp (Sum.inr j)) =
          (1 / 2 : ℝ) * ∑ j : Fin N,
            (((Dzeta *ᵥ (fun k ↦ h.ofLp (Sum.inl k))) j) ^ 2 + h.ofLp (Sum.inr j) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      exact hsum_alg
    simp_rw [hdiff]
    have hbound : ∃ C : ℝ, ∀ h : EuclideanSpace ℝ (Fin N ⊕ Fin N),
        ‖(1 / 2 : ℝ) * ∑ j : Fin N, (((Dzeta *ᵥ (fun k ↦ h.ofLp (Sum.inl k))) j) ^ 2 +
          h.ofLp (Sum.inr j) ^ 2)‖ ≤ C * ‖h‖ ^ 2 := by
      let M : ℝ := ∑ j : Fin N, ∑ k : Fin N, (Dzeta j k) ^ 2
      refine ⟨M + 1, fun h ↦ ?_⟩
      have hnonneg : 0 ≤ (1 / 2 : ℝ) * ∑ j : Fin N,
          (((Dzeta *ᵥ (fun k ↦ h.ofLp (Sum.inl k))) j) ^ 2 + h.ofLp (Sum.inr j) ^ 2) := by
        refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ by positivity)
      rw [Real.norm_of_nonneg hnonneg, Finset.sum_add_distrib]
      have hq_norm : ∑ j : Fin N, (h.ofLp (Sum.inl j)) ^ 2 ≤ ‖h‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
        simp only [Real.norm_eq_abs, sq_abs]
        linarith [Finset.sum_nonneg (s := Finset.univ)
          (f := fun j : Fin N ↦ (h.ofLp (Sum.inr j)) ^ 2) (fun _ _ ↦ sq_nonneg _)]
      have hp_norm : ∑ j : Fin N, (h.ofLp (Sum.inr j)) ^ 2 ≤ ‖h‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
        simp only [Real.norm_eq_abs, sq_abs]
        linarith [Finset.sum_nonneg (s := Finset.univ)
          (f := fun j : Fin N ↦ (h.ofLp (Sum.inl j)) ^ 2) (fun _ _ ↦ sq_nonneg _)]
      have hdz : ∑ j : Fin N, ((Dzeta *ᵥ (fun k ↦ h.ofLp (Sum.inl k))) j) ^ 2 ≤
          M * ‖h‖ ^ 2 := by
        calc ∑ j : Fin N, ((Dzeta *ᵥ (fun k ↦ h.ofLp (Sum.inl k))) j) ^ 2
          _ ≤ ∑ j : Fin N, (∑ k : Fin N, (Dzeta j k) ^ 2) *
                (∑ k : Fin N, (h.ofLp (Sum.inl k)) ^ 2) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              simpa [Matrix.mulVec, dotProduct] using
                Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
                  (fun k ↦ Dzeta j k) (fun k ↦ h.ofLp (Sum.inl k))
          _ = M * (∑ k : Fin N, (h.ofLp (Sum.inl k)) ^ 2) := by
              rw [← Finset.sum_mul]
          _ ≤ M * ‖h‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hq_norm
                (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
      have hsum_le : (∑ j : Fin N, ((Dzeta *ᵥ (fun k ↦ h.ofLp (Sum.inl k))) j) ^ 2) +
          (∑ j : Fin N, h.ofLp (Sum.inr j) ^ 2) ≤ (M + 1) * ‖h‖ ^ 2 := by
        linarith
      have hnn : 0 ≤ (M + 1) * ‖h‖ ^ 2 :=
        mul_nonneg
          (add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (by norm_num))
          (sq_nonneg _)
      linarith
    obtain ⟨C, hC⟩ := hbound
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hCpos : 0 < max C 1 := by positivity
    rw [Metric.eventually_nhds_iff]
    refine ⟨c / max C 1, div_pos hc hCpos, fun h hh ↦ ?_⟩
    rw [dist_zero_right] at hh
    calc ‖(1 / 2 : ℝ) * ∑ j : Fin N, (((Dzeta *ᵥ (fun k ↦ h.ofLp (Sum.inl k))) j) ^ 2 +
            h.ofLp (Sum.inr j) ^ 2)‖
      _ ≤ C * ‖h‖ ^ 2 := hC h
      _ ≤ max C 1 * (‖h‖ * ‖h‖) := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (le_max_left C 1)
            (mul_nonneg (norm_nonneg h) (norm_nonneg h))
      _ = (max C 1 * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
          have hlt : ‖h‖ < c / max C 1 := hh
          have hmul := (lt_div_iff₀' hCpos).mp hlt
          linarith
  have hfd_symm : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N ⊕ Fin N))).symm
      (fderiv ℝ H z) = gradW := by
    rw [hH_fderiv.fderiv, LinearIsometryEquiv.symm_apply_apply]
  change (waveDiscretizedMatrix (-(Dzetaᵀ * Dzeta))).toEuclideanLin z =
    paperHamiltonianVectorField H z
  rw [paperHamiltonianVectorField_def, hfd_symm]
  refine PiLp.ext fun i ↦ ?_
  cases i with
  | inl j =>
    change (waveDiscretizedMatrix (-(Dzetaᵀ * Dzeta)) *ᵥ z.ofLp) (Sum.inl j) =
      (paperSymplecticMatrix N *ᵥ gradW.ofLp) (Sum.inl j)
    simp [waveDiscretizedMatrix_def, paperSymplecticMatrix_def, gradW, Matrix.mulVec,
      dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  | inr j =>
    change (waveDiscretizedMatrix (-(Dzetaᵀ * Dzeta)) *ᵥ z.ofLp) (Sum.inr j) =
      (paperSymplecticMatrix N *ᵥ gradW.ofLp) (Sum.inr j)
    simp [waveDiscretizedMatrix_def, paperSymplecticMatrix_def, gradW, Matrix.mulVec,
      dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

end HighDimensionalAndCotangentLift

/-! ### 3. Appendix C: Quadratic-Manifold and CNN Quad-Extension Decoders -/

section Decoders

/-- Quadratic-manifold decoder $\hat{\mathbf{x}}(\mathbf{y}) = \mathbf{V}\mathbf{y} +
\mathbf{H}(\mathbf{y} \otimes \mathbf{y})$ from Appendix C
(`Canconical_Hamiltonian_Lifting_Stable.tex:492`), using the canonical row-major Kronecker
indexing `finProdFinEquiv` on $\mathbf{y} \otimes \mathbf{y}$. -/
def quadraticManifoldDecoder {N m : ℕ}
    (V : Matrix (Fin N) (Fin (2 * m)) ℝ)
    (H : Matrix (Fin N) (Fin (4 * m ^ 2)) ℝ)
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) : Fin N → ℝ :=
  let yLin : Fin (2 * m) → ℝ := fun i ↦ y.ofLp (finTwoMulEquivSum m i)
  let h4 : 4 * m ^ 2 = (2 * m) * (2 * m) := by ring
  let yQuad : Fin (4 * m ^ 2) → ℝ := fun i ↦
    let ij := finProdFinEquiv.symm (finCongr h4 i)
    y.ofLp (finTwoMulEquivSum m ij.1) * y.ofLp (finTwoMulEquivSum m ij.2)
  V *ᵥ yLin + H *ᵥ yQuad

/-- Definitional expansion of `quadraticManifoldDecoder`. -/
theorem quadraticManifoldDecoder_def {N m : ℕ}
    (V : Matrix (Fin N) (Fin (2 * m)) ℝ)
    (H : Matrix (Fin N) (Fin (4 * m ^ 2)) ℝ)
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) :
    quadraticManifoldDecoder V H y =
      V *ᵥ (fun i ↦ y.ofLp (finTwoMulEquivSum m i)) +
        H *ᵥ (fun i ↦
          let ij := finProdFinEquiv.symm (finCongr (by ring : 4 * m ^ 2 = (2 * m) * (2 * m)) i)
          y.ofLp (finTwoMulEquivSum m ij.1) * y.ofLp (finTwoMulEquivSum m ij.2)) :=
  rfl

/-- When the quadratic coefficient matrix $\mathbf{H} = 0$, `quadraticManifoldDecoder` reduces
to the linear POD reconstruction $\mathbf{V}\mathbf{y}$. -/
theorem quadraticManifoldDecoder_zero_quad {N m : ℕ}
    (V : Matrix (Fin N) (Fin (2 * m)) ℝ)
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) :
    quadraticManifoldDecoder V 0 y = V *ᵥ (fun i ↦ y.ofLp (finTwoMulEquivSum m i)) := by
  rw [quadraticManifoldDecoder_def]
  simp

/-- The quad-extension block $[\mathbf{y}; \mathbf{y} \circ \mathbf{y}] \in \mathbb{R}^{4m}$
concatenating the input POD vector and its Hadamard self-product in Figure C.1
(`Canconical_Hamiltonian_Lifting_Stable.tex:504`). -/
def cnnQuadExtension {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) : EuclideanSpace ℝ (Fin (4 * m)) :=
  WithLp.toLp 2 (fun i ↦
    Sum.elim (fun u ↦ y.ofLp u) (fun u ↦ (hadamardSelf y).ofLp u) (hadamardFeatureEquiv m i))

/-- Definitional expansion of `cnnQuadExtension`. -/
theorem cnnQuadExtension_def {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) :
    cnnQuadExtension y =
      WithLp.toLp 2 (fun i ↦
        Sum.elim (fun u ↦ y.ofLp u) (fun u ↦ (hadamardSelf y).ofLp u)
          (hadamardFeatureEquiv m i)) :=
  rfl

/-- Coordinate evaluation of `cnnQuadExtension`. -/
@[simp]
theorem cnnQuadExtension_apply {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) (i : Fin (4 * m)) :
    (cnnQuadExtension y).ofLp i =
      Sum.elim (fun u ↦ y.ofLp u) (fun u ↦ (hadamardSelf y).ofLp u)
        (hadamardFeatureEquiv m i) := by
  rw [cnnQuadExtension_def, WithLp.ofLp_toLp]

/-- Pythagorean norm identity
$\|[\mathbf{y}; \mathbf{y} \circ \mathbf{y}]\|_2^2 =
  \|\mathbf{y}\|_2^2 + \|\mathbf{y} \circ \mathbf{y}\|_2^2$
for the Figure C.1 quad-extension block. -/
theorem norm_sq_cnnQuadExtension {m : ℕ}
    (y : EuclideanSpace ℝ (Fin m ⊕ Fin m)) :
    ‖cnnQuadExtension y‖ ^ 2 = ‖y‖ ^ 2 + ‖hadamardSelf y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [cnnQuadExtension_apply, Real.norm_eq_abs, sq_abs]
  rw [Equiv.sum_comp (hadamardFeatureEquiv m)
    (fun z ↦ (Sum.elim (fun u ↦ y.ofLp u) (fun u ↦ (hadamardSelf y).ofLp u) z) ^ 2),
    Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

end Decoders

end

end Papers.arxiv_2308_13835
