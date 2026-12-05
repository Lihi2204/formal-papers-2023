module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Sattin, L. Salasnich, "Revisiting the
   Toda-Brumer-Duff criterion for order-chaos transition in dynamical systems", arXiv:2310.01915
   (v1), https://arxiv.org/abs/2310.01915, DOI: https://doi.org/10.1016/j.physd.2024.134067.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import TauCeti.Geometry.Symplectic.StandardCompatible
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Separable Mechanical Hamiltonians, Variational Matrix, and 1D Obstruction

Formalizes Section 1 (`eq:1`--`Eq:4`, `Eq:mu`) and the one-dimensional ($N = 1$) isoenergetic
obstruction of Section 2 from F. Sattin and L. Salasnich, *Revisiting the Toda-Brumer-Duff
criterion for order-chaos transition in dynamical systems* (`arXiv:2310.01915v1`).

## Main declarations

- `Papers.arxiv_2310_01915.mechanicalHamiltonian`: mechanical Hamiltonian
  $H(\mathbf{q}, \mathbf{p}) = \frac{1}{2} \|\mathbf{p}\|^2 + V(\mathbf{q})$ (`eq:1`).
- `Papers.arxiv_2310_01915.mechanicalHamiltonianField`: Hamiltonian vector field
  $X_H(\mathbf{q}, \mathbf{p}) = (\mathbf{p}, -\nabla V(\mathbf{q}))$ (`Eq:2a`--`Eq:2b`).
- `Papers.arxiv_2310_01915.stdSymplecticForm_hamiltonianVectorField_eq`: identification of
  $X_H$ with `TauCeti.stdSymplecticForm.hamiltonianVectorField`.
- `Papers.arxiv_2310_01915.mechanicalHamiltonian_const_along_trajectory`: energy conservation
  along solutions of Hamilton's equations (`Eq:5.1`).
- `Papers.arxiv_2310_01915.hasDerivWithinAt_displacement_eq`: exact nonlinear displacement
  equations (`Eq:3a`--`Eq:3b`) for two nearby trajectories.
- `Papers.arxiv_2310_01915.tbdVariationalMatrix`: $2N \times 2N$ Toda-Brumer-Duff stability
  matrix $\hat{\mathbf{M}} = \begin{pmatrix} 0 & I_N \\ -\hat{\mathbf{H}} & 0 \end{pmatrix}$
  (`Eq:4`), with linearization theorem `hasFDerivAt_mechanicalHamiltonianField`.
- `Papers.arxiv_2310_01915.hasDerivAt_modal_displacement`: frozen-coordinate exponential modal
  solution $\mathbf{D}(t) = \sum_i \chi_i e^{\mu_i t} \mathbf{d}_i$ (`Eq:mu`).
- `Papers.arxiv_2310_01915.isoenergetic_collinear_flow_oneD`: proof that for $N = 1$, every
  isoenergetic displacement is collinear with the flow ($\mathbf{D}_\perp = \mathbf{0}$).

## Source correspondence

- `eq:1`: `mechanicalHamiltonian`
- `Eq:2a`, `Eq:2b`: `mechanicalHamiltonianField`, `stdSymplecticForm_hamiltonianVectorField_eq`
- `Eq:3a`, `Eq:3b`: `hasDerivWithinAt_displacement_eq`
- `Eq:4`: `tbdVariationalMatrix`, `hasFDerivAt_mechanicalHamiltonianField`,
  `trace_tbdVariationalMatrix`, `tbdVariationalMatrix_infinitesimal_symplectic`
- `Eq:mu`: `hasDerivAt_modal_displacement`, `norm_modal_displacement_single_eq`
- Section 2 ($N = 1$ obstruction and pendulum): `isoenergetic_collinear_flow_oneD`,
  `tbd_false_positive_oneD_saddle`, `pendulum_tbd_false_positive`
-/

namespace Papers.arxiv_2310_01915

open scoped InnerProductSpace Matrix

public section

/-- Separable mechanical Hamiltonian $H(\mathbf{q}, \mathbf{p}) = \frac{1}{2}\|\mathbf{p}\|^2
+ V(\mathbf{q})$ with unit mass (`eq:1`). -/
noncomputable def mechanicalHamiltonian {V : Type*} [NormedAddCommGroup V]
    (pot : V → ℝ) (z : V × V) : ℝ :=
  (1 / 2 : ℝ) * ‖z.2‖ ^ 2 + pot z.1

theorem mechanicalHamiltonian_def {V : Type*} [NormedAddCommGroup V]
    (pot : V → ℝ) (z : V × V) :
    mechanicalHamiltonian pot z = (1 / 2 : ℝ) * ‖z.2‖ ^ 2 + pot z.1 := by
  rfl

@[simp]
theorem mechanicalHamiltonian_apply {V : Type*} [NormedAddCommGroup V]
    (pot : V → ℝ) (q p : V) :
    mechanicalHamiltonian pot (q, p) = (1 / 2 : ℝ) * ‖p‖ ^ 2 + pot q := by
  rfl

/-- Hamiltonian vector field $X_H(\mathbf{q}, \mathbf{p}) = (\mathbf{p}, -\nabla V(\mathbf{q}))$
corresponding to Hamilton's equations (`Eq:2a`--`Eq:2b`). -/
def mechanicalHamiltonianField {V : Type*} [Neg V] (gradPot : V → V) (z : V × V) : V × V :=
  (z.2, -gradPot z.1)

theorem mechanicalHamiltonianField_def {V : Type*} [Neg V] (gradPot : V → V) (z : V × V) :
    mechanicalHamiltonianField gradPot z = (z.2, -gradPot z.1) := by
  rfl

@[simp]
theorem mechanicalHamiltonianField_apply {V : Type*} [Neg V] (gradPot : V → V) (q p : V) :
    mechanicalHamiltonianField gradPot (q, p) = (p, -gradPot q) := by
  rfl

@[simp]
theorem mechanicalHamiltonianField_fst {V : Type*} [Neg V] (gradPot : V → V) (z : V × V) :
    (mechanicalHamiltonianField gradPot z).1 = z.2 := by
  rfl

@[simp]
theorem mechanicalHamiltonianField_snd {V : Type*} [Neg V] (gradPot : V → V) (z : V × V) :
    (mechanicalHamiltonianField gradPot z).2 = -gradPot z.1 := by
  rfl

/-- Fréchet derivative of the mechanical Hamiltonian `mechanicalHamiltonian pot` at `(q, p)`
given a gradient vector `g` for `pot` at `q`. -/
theorem hasFDerivAt_mechanicalHamiltonian {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {pot : V → ℝ} {q p g : V}
    (hpot : HasFDerivAt pot (innerSL ℝ g) q) :
    HasFDerivAt (mechanicalHamiltonian pot)
      ((innerSL ℝ g).comp (ContinuousLinearMap.fst ℝ V V) +
        (innerSL ℝ p).comp (ContinuousLinearMap.snd ℝ V V))
      (q, p) := by
  have hq : HasFDerivAt (fun z : V × V ↦ pot z.1)
      ((innerSL ℝ g).comp (ContinuousLinearMap.fst ℝ V V)) (q, p) :=
    hpot.comp (q, p) hasFDerivAt_fst
  have hp_norm : HasFDerivAt (fun w : V ↦ ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ p) p := by
    have h := (hasStrictFDerivAt_norm_sq p).hasFDerivAt
    rwa [← Nat.cast_smul_eq_nsmul ℝ 2] at h
  have hp : HasFDerivAt (fun z : V × V ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2)
      ((innerSL ℝ p).comp (ContinuousLinearMap.snd ℝ V V)) (q, p) := by
    have hcomp := (hp_norm.comp (q, p) (hasFDerivAt_snd (𝕜 := ℝ) (E := V) (F := V))).const_mul
      (1 / 2 : ℝ)
    have hderiv : ((1 / 2 : ℝ) • (((2 : ℝ) • innerSL ℝ p).comp
        (ContinuousLinearMap.snd ℝ V V))) =
        (innerSL ℝ p).comp (ContinuousLinearMap.snd ℝ V V) := by
      ext v <;> simp [smul_smul]
    rwa [hderiv] at hcomp
  have hsum := hq.add hp
  have hfun : ((fun z : V × V ↦ pot z.1) + fun z : V × V ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2) =
      mechanicalHamiltonian pot := by
    ext z
    simp [mechanicalHamiltonian_def, add_comm]
  rwa [hfun] at hsum

/-- With respect to the canonical symplectic form `TauCeti.stdSymplecticForm` on `V × V`, the
Hamiltonian vector field of `mechanicalHamiltonian pot` equals `mechanicalHamiltonianField`. -/
theorem stdSymplecticForm_hamiltonianVectorField_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {pot : V → ℝ} {gradPot : V → V}
    {z : V × V} (hpot : HasFDerivAt pot (innerSL ℝ (gradPot z.1)) z.1) :
    (TauCeti.stdSymplecticForm (V := V)).hamiltonianVectorField (mechanicalHamiltonian pot) z =
      mechanicalHamiltonianField gradPot z := by
  symm
  rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]
  have hH := hasFDerivAt_mechanicalHamiltonian (p := z.2) hpot
  rw [hH.fderiv]
  intro v
  simp [TauCeti.stdSymplecticForm_apply, mechanicalHamiltonianField, real_inner_comm]
  ring

/-- The differential of `mechanicalHamiltonian pot` vanishes identically along
`mechanicalHamiltonianField gradPot` (instantaneous energy conservation). -/
theorem mechanicalHamiltonian_energy_annihilated {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {pot : V → ℝ} {gradPot : V → V}
    {z : V × V} (hpot : HasFDerivAt pot (innerSL ℝ (gradPot z.1)) z.1) :
    fderiv ℝ (mechanicalHamiltonian pot) z (mechanicalHamiltonianField gradPot z) = 0 := by
  rw [← stdSymplecticForm_hamiltonianVectorField_eq hpot]
  exact TauCeti.SymplecticForm.fderiv_apply_hamiltonianVectorField _ _ _

/-- Energy conservation along any solution curve `γ` of Hamilton's equations (`Eq:5.1`). -/
theorem mechanicalHamiltonian_const_along_trajectory {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {pot : V → ℝ} {gradPot : V → V}
    {γ : ℝ → V × V} {s : Set ℝ} (hs : IsPreconnected s)
    (hpot : ∀ x, HasFDerivAt pot (innerSL ℝ (gradPot x)) x)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ (mechanicalHamiltonianField gradPot (γ t)) s t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    mechanicalHamiltonian pot (γ t) = mechanicalHamiltonian pot (γ t₀) := by
  apply TauCeti.SymplecticForm.apply_eq_of_hasDerivWithinAt_hamiltonianVectorField
    TauCeti.stdSymplecticForm hs
  · intro τ hτ
    rw [stdSymplecticForm_hamiltonianVectorField_eq (hpot (γ τ).1)]
    exact hγ τ hτ
  · intro τ _
    exact (hasFDerivAt_mechanicalHamiltonian (p := (γ τ).2) (hpot (γ τ).1)).differentiableAt
  · exact ht₀
  · exact ht

/-- Exact nonlinear equations for the displacement `(δq, δp) = (q₁ - q₂, p₁ - p₂)` between two
nearby solutions `γ₁ = (q₁, p₁)` and `γ₂ = (q₂, p₂)` of Hamilton's equations (`Eq:3a`--`Eq:3b`). -/
theorem hasDerivWithinAt_displacement_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {gradPot : V → V} {γ₁ γ₂ : ℝ → V × V} {s : Set ℝ}
    (hγ₁ : ∀ t ∈ s, HasDerivWithinAt γ₁ (mechanicalHamiltonianField gradPot (γ₁ t)) s t)
    (hγ₂ : ∀ t ∈ s, HasDerivWithinAt γ₂ (mechanicalHamiltonianField gradPot (γ₂ t)) s t)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun τ ↦ γ₁ τ - γ₂ τ)
      ((γ₁ t).2 - (γ₂ t).2,
        -(gradPot (((γ₁ t).1 - (γ₂ t).1) + (γ₂ t).1) - gradPot (γ₂ t).1)) s t := by
  have hsub := (hγ₁ t ht).sub (hγ₂ t ht)
  convert hsub using 1
  ext
  · simp
  · simp [sub_add_cancel]
    abel

/-- The $2N \times 2N$ Toda-Brumer-Duff variational matrix
$\hat{\mathbf{M}} = \begin{pmatrix} 0 & \hat{\mathbf{I}}_N \\ -\hat{\mathbf{H}} & 0
\end{pmatrix}$ (`Eq:4`), where $\hat{\mathbf{H}}$ is the $N \times N$ Hessian of $V$. -/
def tbdVariationalMatrix {N : ℕ} (hessV : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks 0 1 (-hessV) 0

theorem tbdVariationalMatrix_def {N : ℕ} (hessV : Matrix (Fin N) (Fin N) ℝ) :
    tbdVariationalMatrix hessV = Matrix.fromBlocks 0 1 (-hessV) 0 := by
  rfl

@[simp]
theorem tbdVariationalMatrix_inl_inl {N : ℕ} (hessV : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    tbdVariationalMatrix hessV (Sum.inl i) (Sum.inl j) = 0 := by
  rfl

@[simp]
theorem tbdVariationalMatrix_inl_inr {N : ℕ} (hessV : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    tbdVariationalMatrix hessV (Sum.inl i) (Sum.inr j) = (1 : Matrix (Fin N) (Fin N) ℝ) i j := by
  rfl

@[simp]
theorem tbdVariationalMatrix_inr_inl {N : ℕ} (hessV : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    tbdVariationalMatrix hessV (Sum.inr i) (Sum.inl j) = -hessV i j := by
  rfl

@[simp]
theorem tbdVariationalMatrix_inr_inr {N : ℕ} (hessV : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    tbdVariationalMatrix hessV (Sum.inr i) (Sum.inr j) = 0 := by
  rfl

/-- Canonical identification between `Fin N ⊕ Fin N → ℝ` and
`EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)`. -/
def phaseSpaceSumEquivProd (N : ℕ) :
    (Fin N ⊕ Fin N → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) where
  toFun v := (WithLp.toLp 2 (v ∘ Sum.inl), WithLp.toLp 2 (v ∘ Sum.inr))
  invFun z := Sum.elim z.1.ofLp z.2.ofLp
  left_inv v := by ext (i | i) <;> rfl
  right_inv z := by ext i <;> rfl
  map_add' u v := by ext i <;> rfl
  map_smul' c v := by ext i <;> rfl

@[simp]
theorem phaseSpaceSumEquivProd_apply {N : ℕ} (v : Fin N ⊕ Fin N → ℝ) :
    phaseSpaceSumEquivProd N v =
      (WithLp.toLp 2 (v ∘ Sum.inl), WithLp.toLp 2 (v ∘ Sum.inr)) := by
  rfl

/-- Linearization of `mechanicalHamiltonianField gradPot` around `(q, p)` (`Eq:4`): if `gradPot`
has Fréchet derivative given by the Hessian matrix `H` at `q`, then `mechanicalHamiltonianField`
has Fréchet derivative at `(q, p)` conjugate via `phaseSpaceSumEquivProd N` to the $2N \times 2N$
variational matrix `tbdVariationalMatrix H`. -/
theorem hasFDerivAt_mechanicalHamiltonianField {N : ℕ}
    {gradPot : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {q p : EuclideanSpace ℝ (Fin N)} {H : Matrix (Fin N) (Fin N) ℝ}
    (hgrad : HasFDerivAt gradPot
      (Matrix.toEuclideanLin H).toContinuousLinearMap q) :
    HasFDerivAt (mechanicalHamiltonianField gradPot)
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N))).prod
        (-(Matrix.toEuclideanLin H).toContinuousLinearMap.comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)))))
      (q, p) ∧
    ∀ v : Fin N ⊕ Fin N → ℝ,
      phaseSpaceSumEquivProd N (tbdVariationalMatrix H *ᵥ v) =
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N))).prod
          (-(Matrix.toEuclideanLin H).toContinuousLinearMap.comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)))))
          (phaseSpaceSumEquivProd N v) := by
  refine ⟨?_, ?_⟩
  · have hfst : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦ z.2)
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)))
        (q, p) :=
      hasFDerivAt_snd
    have hsnd : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦ -gradPot z.1)
        (-(Matrix.toEuclideanLin H).toContinuousLinearMap.comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N))))
        (q, p) :=
      (hgrad.comp (q, p) hasFDerivAt_fst).neg
    exact hfst.prodMk hsnd
  · intro v
    ext i
    · simp [phaseSpaceSumEquivProd_apply, Matrix.mulVec, dotProduct, tbdVariationalMatrix,
        Matrix.one_apply]
    · simp [phaseSpaceSumEquivProd_apply, Matrix.mulVec, dotProduct, tbdVariationalMatrix,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, Finset.sum_neg_distrib]

/-- The variational matrix $\hat{\mathbf{M}}$ is traceless (`Eq:4`). -/
theorem trace_tbdVariationalMatrix {N : ℕ} (hessV : Matrix (Fin N) (Fin N) ℝ) :
    (tbdVariationalMatrix hessV).trace = 0 := by
  simp [Matrix.trace, tbdVariationalMatrix]

/-- Whenever the Hessian $\hat{\mathbf{H}}$ is symmetric, $\hat{\mathbf{M}}$ lies in the
symplectic Lie algebra $\mathfrak{sp}_{2N}(\mathbb{R})$ (`J \hat{\mathbf{M}} +
\hat{\mathbf{M}}ᵀ J = 0`). -/
theorem tbdVariationalMatrix_infinitesimal_symplectic {N : ℕ}
    {hessV : Matrix (Fin N) (Fin N) ℝ} (hsymm : hessV.IsSymm) :
    Matrix.J (Fin N) ℝ * tbdVariationalMatrix hessV +
      (tbdVariationalMatrix hessV)ᵀ * Matrix.J (Fin N) ℝ = 0 := by
  rw [tbdVariationalMatrix_def, Matrix.J, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
  simp [hsymm.eq]

/-- Frozen-coordinate exponential modal expansion
$\mathbf{D}(t) = \sum_i \chi_i \mathbf{d}_i \exp(\mu_i t)$ (`Eq:mu`) solves the linearized
variational equation $\dot{\mathbf{D}}(t) = \hat{\mathbf{M}} \mathbf{D}(t)$ (`Eq:4`) when
each $\mathbf{d}_i$ is an eigenvector of $\hat{\mathbf{M}}$ with eigenvalue $\mu_i$. -/
theorem hasDerivAt_modal_displacement {N m : ℕ}
    (M : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (χ μ : Fin m → ℝ) (d : Fin m → (Fin N ⊕ Fin N → ℝ))
    (heig : ∀ i, M *ᵥ d i = μ i • d i) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∑ i : Fin m, χ i • (Real.exp (μ i * s) • d i))
      (M *ᵥ (∑ i : Fin m, χ i • (Real.exp (μ i * t) • d i))) t := by
  have hterm : ∀ i : Fin m,
      HasDerivAt (fun s : ℝ ↦ χ i • (Real.exp (μ i * s) • d i))
        (M *ᵥ (χ i • (Real.exp (μ i * t) • d i))) t := by
    intro i
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (μ i * s))
        (Real.exp (μ i * t) * (μ i * 1)) t :=
      (Real.hasDerivAt_exp (μ i * t)).comp t ((hasDerivAt_id t).const_mul (μ i))
    have hvec : HasDerivAt (fun s : ℝ ↦ χ i • (Real.exp (μ i * s) • d i))
        (χ i • ((Real.exp (μ i * t) * (μ i * 1)) • d i)) t :=
      (hexp.smul_const (d i)).const_smul (χ i)
    convert hvec using 1
    simp only [Matrix.mulVec_smul, heig i, smul_smul]
    congr 1
    ring
  have hsum : HasDerivAt (fun s : ℝ ↦ ∑ i ∈ Finset.univ, χ i • (Real.exp (μ i * s) • d i))
      (∑ i ∈ Finset.univ, M *ᵥ (χ i • (Real.exp (μ i * t) • d i))) t :=
    HasDerivAt.fun_sum fun i _ ↦ hterm i
  simpa only [Matrix.mulVec_sum] using hsum

/-- Exponential divergence along a single positive real eigenvalue $\mu > 0$: the norm of
$\chi \exp(\mu t) \mathbf{d}$ grows strictly exponentially (`toda5.tex:130--131`). -/
theorem norm_modal_displacement_single_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ μ : ℝ) (d : E) (t : ℝ) :
    ‖χ • (Real.exp (μ * t) • d)‖ = |χ| * Real.exp (μ * t) * ‖d‖ := by
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]

/-- Normalization factor $Q_1 = \sqrt{(V'(q))^2 + p^2}$ for a one-dimensional system ($N = 1$). -/
noncomputable def phaseNorm1D (dV p : ℝ) : ℝ :=
  Real.sqrt (dV ^ 2 + p ^ 2)

theorem phaseNorm1D_def (dV p : ℝ) :
    phaseNorm1D dV p = Real.sqrt (dV ^ 2 + p ^ 2) := by
  rfl

/-- Unit vector $\mathbf{e}_0 = Q_1^{-1}(V'(q), p)$ normal to the constant-energy curve in
$N = 1$ phase space (`toda5.tex:163--167`). -/
noncomputable def frame1DNormal (dV p : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ((phaseNorm1D dV p)⁻¹ * dV) • EuclideanSpace.single 0 1 +
    ((phaseNorm1D dV p)⁻¹ * p) • EuclideanSpace.single 1 1

theorem frame1DNormal_def (dV p : ℝ) :
    frame1DNormal dV p = ((phaseNorm1D dV p)⁻¹ * dV) • EuclideanSpace.single 0 1 +
      ((phaseNorm1D dV p)⁻¹ * p) • EuclideanSpace.single 1 1 := by
  rfl

/-- Unit vector $\mathbf{e}_1 = Q_1^{-1}(p, -V'(q))$ tangent to the Hamiltonian flow in
$N = 1$ phase space (`toda5.tex:163--167`). -/
noncomputable def frame1DFlow (dV p : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ((phaseNorm1D dV p)⁻¹ * p) • EuclideanSpace.single 0 1 +
    ((phaseNorm1D dV p)⁻¹ * (-dV)) • EuclideanSpace.single 1 1

theorem frame1DFlow_def (dV p : ℝ) :
    frame1DFlow dV p = ((phaseNorm1D dV p)⁻¹ * p) • EuclideanSpace.single 0 1 +
      ((phaseNorm1D dV p)⁻¹ * (-dV)) • EuclideanSpace.single 1 1 := by
  rfl

@[simp]
theorem frame1DNormal_apply_zero (dV p : ℝ) :
    frame1DNormal dV p 0 = (phaseNorm1D dV p)⁻¹ * dV := by
  simp [frame1DNormal]

@[simp]
theorem frame1DNormal_apply_one (dV p : ℝ) :
    frame1DNormal dV p 1 = (phaseNorm1D dV p)⁻¹ * p := by
  simp [frame1DNormal]

@[simp]
theorem frame1DFlow_apply_zero (dV p : ℝ) :
    frame1DFlow dV p 0 = (phaseNorm1D dV p)⁻¹ * p := by
  simp [frame1DFlow]

@[simp]
theorem frame1DFlow_apply_one (dV p : ℝ) :
    frame1DFlow dV p 1 = (phaseNorm1D dV p)⁻¹ * (-dV) := by
  simp [frame1DFlow]

theorem phaseNorm1D_sq {dV p : ℝ} :
    phaseNorm1D dV p ^ 2 = dV ^ 2 + p ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem phaseNorm1D_pos_iff {dV p : ℝ} :
    0 < phaseNorm1D dV p ↔ dV ≠ 0 ∨ p ≠ 0 := by
  rw [phaseNorm1D, Real.sqrt_pos]
  constructor
  · intro h
    by_contra h0
    push Not at h0
    simp [h0.1, h0.2] at h
  · rintro (hdV | hp)
    · positivity
    · positivity

/-- For any non-equilibrium point $(q, p)$ in $N = 1$ phase space, `{e₀, e₁}` is an
orthonormal family in $\mathbb{R}^2$. -/
theorem frame1D_orthonormal {dV p : ℝ} (hQ : dV ≠ 0 ∨ p ≠ 0) :
    Orthonormal ℝ ![frame1DNormal dV p, frame1DFlow dV p] := by
  have hpos : 0 < phaseNorm1D dV p := phaseNorm1D_pos_iff.mpr hQ
  have hne : phaseNorm1D dV p ≠ 0 := hpos.ne'
  have hsq : phaseNorm1D dV p ^ 2 = dV ^ 2 + p ^ 2 := phaseNorm1D_sq
  have hsum_ne : dV ^ 2 + p ^ 2 ≠ 0 := by rw [← hsq]; exact pow_ne_zero 2 hne
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> rw [PiLp.inner_apply, Fin.sum_univ_two]
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, frame1DNormal_apply_zero,
      inner_self_eq_norm_sq_to_K, norm_mul, norm_inv, Real.norm_eq_abs,
      RCLike.ofReal_real_eq_id, id_eq, frame1DNormal_apply_one, ↓reduceIte]
    calc
      (|phaseNorm1D dV p|⁻¹ * |dV|) ^ 2 + (|phaseNorm1D dV p|⁻¹ * |p|) ^ 2 =
        (dV ^ 2 + p ^ 2) / phaseNorm1D dV p ^ 2 := by
        simp only [mul_pow, inv_pow, sq_abs]
        ring
      _ = 1 := by rw [hsq, div_self hsum_ne]
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial, frame1DNormal_apply_zero,
      frame1DNormal_apply_one, frame1DFlow_apply_zero, frame1DFlow_apply_one]
    split_ifs with h
    · exact absurd (Fin.ext_iff.mp h) (by decide)
    · ring
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial, frame1DNormal_apply_zero,
      frame1DNormal_apply_one, frame1DFlow_apply_zero, frame1DFlow_apply_one]
    split_ifs with h
    · exact absurd (Fin.ext_iff.mp h) (by decide)
    · ring
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      frame1DFlow_apply_zero, inner_self_eq_norm_sq_to_K, norm_mul, norm_inv,
      Real.norm_eq_abs, RCLike.ofReal_real_eq_id, id_eq, frame1DFlow_apply_one,
      mul_neg, norm_neg, ↓reduceIte]
    calc
      (|phaseNorm1D dV p|⁻¹ * |p|) ^ 2 + (|phaseNorm1D dV p|⁻¹ * |dV|) ^ 2 =
        (dV ^ 2 + p ^ 2) / phaseNorm1D dV p ^ 2 := by
        simp only [mul_pow, inv_pow, sq_abs]
        ring
      _ = 1 := by rw [hsq, div_self hsum_ne]

/-- Dimensional obstruction for one-dimensional systems ($N = 1$, Section 2,
`toda5.tex:163--167`): at any regular energy point $(q, p)$ with $(V'(q))^2 + p^2 > 0$,
every isoenergetic tangent displacement $\mathbf{D}$ ($\langle (V'(q), p), \mathbf{D} \rangle
= 0$) is collinear with the unit flow vector $\mathbf{e}_1$, so its flow-orthogonal
component $\mathbf{D}_\perp = \mathbf{D} - \langle \mathbf{D}, \mathbf{e}_1 \rangle
\mathbf{e}_1$ vanishes identically. -/
theorem isoenergetic_collinear_flow_oneD {dV p : ℝ} (hQ : dV ≠ 0 ∨ p ≠ 0)
    (D : EuclideanSpace ℝ (Fin 2))
    (hiso : ⟪dV • EuclideanSpace.single 0 1 + p • EuclideanSpace.single 1 1, D⟫_ℝ = 0) :
    D = ⟪D, frame1DFlow dV p⟫_ℝ • frame1DFlow dV p ∧
      D - ⟪D, frame1DFlow dV p⟫_ℝ • frame1DFlow dV p = 0 := by
  have hpos : 0 < phaseNorm1D dV p := phaseNorm1D_pos_iff.mpr hQ
  have hne : phaseNorm1D dV p ≠ 0 := hpos.ne'
  have hsq : phaseNorm1D dV p ^ 2 = dV ^ 2 + p ^ 2 := phaseNorm1D_sq
  have hsum_ne : dV ^ 2 + p ^ 2 ≠ 0 := by rw [← hsq]; exact pow_ne_zero 2 hne
  have hdot : dV * D 0 + p * D 1 = 0 := by
    have h0 : D 0 * dV + D 1 * p = 0 := by
      simpa [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] using hiso
    linarith
  have heq : D = ⟪D, frame1DFlow dV p⟫_ℝ • frame1DFlow dV p := by
    ext k
    fin_cases k
    · simp only [Fin.zero_eta, PiLp.inner_apply, Fin.sum_univ_two, PiLp.smul_apply,
        RCLike.inner_apply, conj_trivial, frame1DFlow_apply_zero, frame1DFlow_apply_one,
        smul_eq_mul]
      have hnum : ((phaseNorm1D dV p)⁻¹ * p * D 0 + (phaseNorm1D dV p)⁻¹ * -dV * D 1) *
          ((phaseNorm1D dV p)⁻¹ * p) =
          (D 0 * (dV ^ 2 + p ^ 2) - dV * (dV * D 0 + p * D 1)) / phaseNorm1D dV p ^ 2 := by
        ring
      rw [hnum, hdot, hsq]
      field_simp [hsum_ne]
      ring
    · simp only [Fin.mk_one, PiLp.inner_apply, Fin.sum_univ_two, PiLp.smul_apply,
        RCLike.inner_apply, conj_trivial, frame1DFlow_apply_zero, frame1DFlow_apply_one,
        smul_eq_mul]
      have hnum : ((phaseNorm1D dV p)⁻¹ * p * D 0 + (phaseNorm1D dV p)⁻¹ * -dV * D 1) *
          ((phaseNorm1D dV p)⁻¹ * -dV) =
          (D 1 * (dV ^ 2 + p ^ 2) - p * (dV * D 0 + p * D 1)) / phaseNorm1D dV p ^ 2 := by
        ring
      rw [hnum, hdot, hsq]
      field_simp [hsum_ne]
      ring
  exact ⟨heq, sub_eq_zero.mpr heq⟩

/-- False-positive mechanism of the unamended TBD criterion in $N = 1$ (`toda5.tex:137, 163--167`):
whenever $V''(q) < 0$, the $2 \times 2$ TBD matrix $\hat{\mathbf{M}}$ possesses a strictly
positive real eigenvalue $\mu = \sqrt{-V''(q)} > 0$ with nonzero eigenvector, even though
`isoenergetic_collinear_flow_oneD` forces $\mathbf{D}_\perp = \mathbf{0}$ everywhere. -/
theorem tbd_false_positive_oneD_saddle {d2V : ℝ} (hd2V : d2V < 0) :
    ∃ (μ : ℝ) (v : Fin 1 ⊕ Fin 1 → ℝ), 0 < μ ∧ v ≠ 0 ∧
      tbdVariationalMatrix (fun _ _ ↦ d2V) *ᵥ v = μ • v := by
  refine ⟨Real.sqrt (-d2V), Sum.elim (fun _ ↦ 1) (fun _ ↦ Real.sqrt (-d2V)),
    Real.sqrt_pos.mpr (neg_pos.mpr hd2V), ?_, ?_⟩
  · intro hv
    have h0 := congr_fun hv (Sum.inl 0)
    simp at h0
  · ext i
    rcases i with i | i <;> fin_cases i
    · simp [Matrix.mulVec, dotProduct, tbdVariationalMatrix]
    · simp [Matrix.mulVec, dotProduct, tbdVariationalMatrix, ← sq,
        Real.sq_sqrt (neg_nonneg.mpr hd2V.le)]
      rfl

/-- Concrete one-dimensional pendulum false positive (`toda5.tex:137`): for $V(q) = 1 - \cos q$,
the second derivative is $V''(q) = \cos q$; on the entire region $\cos q < 0$ (e.g., around the
unstable equilibrium $q = \pi$ or any point $q \in (\pi/2, 3\pi/2)$), the TBD matrix has a
positive eigenvalue $\mu > 0$, even though the pendulum is one-dimensional and integrable with
$\mathbf{D}_\perp = \mathbf{0}$. -/
theorem pendulum_tbd_false_positive {q : ℝ} (hq : Real.cos q < 0) :
    HasDerivAt (fun x ↦ Real.sin x) (Real.cos q) q ∧
    ∃ (μ : ℝ) (v : Fin 1 ⊕ Fin 1 → ℝ), 0 < μ ∧ v ≠ 0 ∧
      tbdVariationalMatrix (fun _ _ ↦ deriv (deriv (fun x ↦ 1 - Real.cos x)) q) *ᵥ v =
        μ • v := by
  have hd1 : deriv (fun x ↦ 1 - Real.cos x) = Real.sin := by
    ext x
    have h : HasDerivAt (fun y ↦ 1 - Real.cos y) (Real.sin x) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x) using 1
      simp
    exact h.deriv
  have hd2 : deriv (deriv (fun x ↦ 1 - Real.cos x)) q = Real.cos q := by
    rw [hd1]
    exact (Real.hasDerivAt_sin q).deriv
  refine ⟨Real.hasDerivAt_sin q, ?_⟩
  rw [hd2]
  exact tbd_false_positive_oneD_saddle hq

end

end Papers.arxiv_2310_01915
