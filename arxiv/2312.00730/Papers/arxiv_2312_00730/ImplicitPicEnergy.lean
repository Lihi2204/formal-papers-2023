module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lee Ricketson, Luis Chacón,
   "Asymptotic-preserving gyrokinetic implicit particle-orbit integrator for arbitrary
   electromagnetic fields", arXiv:2312.00730 (v1), https://arxiv.org/abs/2312.00730v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00730.Defs

/-!
# Energy-Conserving Implicit PIC Systems with Explicit Gyro-Averaging

Multi-particle electrostatic Vlasov–Ampère implicit PIC steps with both standard CBFV and
explicit $n_g$-point FLR gyro-averaged electric field and current deposition, exact discrete
total energy conservation under standard Lean axioms, the single-particle Simo–González
potential energy conservation identity, and a concrete 2-particle, 4-cell, 4-gyrosample
non-vacuity witness from Ricketson and Chacón (`arXiv:2312.00730v1`).

## Main declarations

- `Papers.arxiv_2312_00730.picFlrElectricField`,
  `Papers.arxiv_2312_00730.picFlrCurrentDensity`,
  `Papers.arxiv_2312_00730.picCbfvElectricField`,
  `Papers.arxiv_2312_00730.picCbfvCurrentDensity`,
  `Papers.arxiv_2312_00730.picFlrElectricField_ng_one`,
  `Papers.arxiv_2312_00730.picFlrCurrentDensity_ng_one`:
  gyro-averaged and midpoint grid electric field scatter and particle current deposition.
- `Papers.arxiv_2312_00730.IsPicFlrStep`,
  `Papers.arxiv_2312_00730.IsPicCbfvStep`,
  `Papers.arxiv_2312_00730.isPicCbfvStep_iff_isPicFlrStep_ng_one`,
  `Papers.arxiv_2312_00730.picTotalEnergy`,
  `Papers.arxiv_2312_00730.picFlrStep_total_energy_eq`,
  `Papers.arxiv_2312_00730.picCbfvStep_total_energy_eq`:
  coupled implicit Vlasov–Ampère steps and exact discrete total energy conservation.
- `Papers.arxiv_2312_00730.simoGonzalezField`,
  `Papers.arxiv_2312_00730.cbfvStep_simoGonzalez_energy_eq`:
  Simo–González electric-field scaling and exact single-particle total energy conservation.
- `Papers.arxiv_2312_00730.exists_picFlrStep_conservation_witness`:
  concrete 2-particle, 4-cell periodic finite-difference, 4-gyrosample witness for
  `IsPicFlrStep` and exact discrete total energy conservation.

## Source correspondence

- `paperdraftFLR.tex` (`arXiv:2312.00730v1`):
  - Section 2.2: `\label{eq:implicitPIC}`, `\label{eq:EconsProof}`.
  - Section 3.1 & 3.2: `\label{eq:e-fld-scatter}`, `\label{eq:gk-current}`.
  - Section 4: Simo–González potential-energy-conserving electric-field scaling.

## Formalization Notes

1. In the printed implicit-PIC system and gyro-averaged current
   deposition, the particle charge $q_p$ is omitted from
   $\mathbf{j}_i^{n+1/2}$, and $\Delta t$ is omitted from the particle increments in
   `\label{eq:implicitPIC}`. Moreover, `\label{eq:implicitPIC}` writes
   $S(\mathbf{x}_p^{n+1/2} - \mathbf{x}_i)$ for electric-field scatter whereas
   `\label{eq:e-fld-scatter}` writes $S(\mathbf{x}_i - \mathbf{x}_p^{n+1/2})$. Defining both
   scatter and deposition with explicit $q_p$ and $\Delta t$ and grid-minus-particle scatter
   matches `\label{eq:e-fld-scatter}` and `\label{eq:EconsProof}`, and agrees with
   `\label{eq:implicitPIC}` whenever the shape function is symmetric,
   $S(\mathbf{x} - \mathbf{y}) = S(\mathbf{y} - \mathbf{x})$.
-/

public section

namespace Papers.arxiv_2312_00730

open InnerProductGeometry NumericalAnalysis
open scoped RealInnerProductSpace

/-! ### Multi-Particle Vlasov–Ampère Implicit PIC Systems and Total Energy Conservation -/

/-- Explicit $n_g$-point gyro-averaged grid electric field
$\langle \mathbf{E} \rangle^{n+1/2} = \frac{1}{n_g} \sum_{k=0}^{n_g-1} \sum_i
S(\mathbf{x}_i - (\mathbf{x}_c^{n+1/2} + \rho^{n+1/2} \mathbf{n}_{k+1})) \mathbf{E}_i^{n+1/2}$
with half-step grid electric field
$\mathbf{E}_i^{n+1/2} = \frac{1}{2}(\mathbf{E}_i^n + \mathbf{E}_i^{n+1})$. -/
noncomputable def picFlrElectricField {ι : Type*} [Fintype ι]
    (S : E3 → ℝ) (xGrid : ι → E3) (E₀ E₁ : ι → E3)
    (xcHalf : E3) (ρHalf : ℝ) (b n₁ : E3) (ng : ℕ) : E3 :=
  gyroAvgE (fun x ↦ ∑ i, S (xGrid i - x) • halfStepVec (E₀ i) (E₁ i))
    xcHalf ρHalf b n₁ ng

/-- Definitional unfolding of `picFlrElectricField`. -/
lemma picFlrElectricField_def {ι : Type*} [Fintype ι] (S : E3 → ℝ) (xGrid : ι → E3)
    (E₀ E₁ : ι → E3) (xcHalf : E3) (ρHalf : ℝ) (b n₁ : E3) (ng : ℕ) :
    picFlrElectricField S xGrid E₀ E₁ xcHalf ρHalf b n₁ ng = (1 / (ng : ℝ)) •
      ∑ k ∈ Finset.range ng,
        ∑ i, S (xGrid i - (xcHalf + ρHalf • gyroSampleDir b n₁ ng k)) •
          halfStepVec (E₀ i) (E₁ i) := by
  rw [picFlrElectricField, gyroAvgE_def]

/-- Gyro-averaged particle current deposition at grid site `i`,
$\mathbf{j}_i^{n+1/2} = \frac{1}{|\mathbf{h}|} \sum_p q_p \mathbf{v}_p^{n+1/2} \frac{1}{n_g}
\sum_{k=0}^{n_g - 1} S(\mathbf{x}_{c,p}^{n+1/2} + \rho_p^{n+1/2} \mathbf{n}_{p,k+1} -
\mathbf{x}_i)$, repaired with particle charge $q_p$. -/
noncomputable def picFlrCurrentDensity {P ι : Type*} [Fintype P] (S : E3 → ℝ) (cellVol : ℝ)
    (q : P → ℝ) (vHalf xcHalf : P → E3) (ρHalf : P → ℝ) (b n₁ : P → E3) (ng : ℕ)
    (xGrid : ι → E3) (i : ι) : E3 :=
  (1 / cellVol) • ∑ p, (q p / (ng : ℝ)) • ∑ k ∈ Finset.range ng,
    S (xcHalf p + ρHalf p • gyroSampleDir (b p) (n₁ p) ng k - xGrid i) • vHalf p

/-- Definitional unfolding of `picFlrCurrentDensity`. -/
lemma picFlrCurrentDensity_def {P ι : Type*} [Fintype P] (S : E3 → ℝ) (cellVol : ℝ)
    (q : P → ℝ) (vHalf xcHalf : P → E3) (ρHalf : P → ℝ) (b n₁ : P → E3) (ng : ℕ)
    (xGrid : ι → E3) (i : ι) :
    picFlrCurrentDensity S cellVol q vHalf xcHalf ρHalf b n₁ ng xGrid i =
      (1 / cellVol) • ∑ p, (q p / (ng : ℝ)) • ∑ k ∈ Finset.range ng,
        S (xcHalf p + ρHalf p • gyroSampleDir (b p) (n₁ p) ng k - xGrid i) • vHalf p := by
  rfl

/-- Pointwise midpoint-interpolated grid electric field
$\mathbf{E}_p^{n+1/2} = \sum_i S(\mathbf{x}_i - \mathbf{x}_p^{n+1/2}) \mathbf{E}_i^{n+1/2}$,
corresponding to the $n_g = 1$, zero-gyroradius specialization of `picFlrElectricField`. -/
noncomputable def picCbfvElectricField {ι : Type*} [Fintype ι]
    (S : E3 → ℝ) (xGrid : ι → E3) (E₀ E₁ : ι → E3) (xHalf : E3) : E3 :=
  ∑ i, S (xGrid i - xHalf) • halfStepVec (E₀ i) (E₁ i)

/-- Definitional unfolding of `picCbfvElectricField`. -/
lemma picCbfvElectricField_def {ι : Type*} [Fintype ι]
    (S : E3 → ℝ) (xGrid : ι → E3) (E₀ E₁ : ι → E3) (xHalf : E3) :
    picCbfvElectricField S xGrid E₀ E₁ xHalf =
      ∑ i, S (xGrid i - xHalf) • halfStepVec (E₀ i) (E₁ i) := by
  rfl

/-- Pointwise midpoint-deposited particle current density at grid site `i`,
$\mathbf{j}_i^{n+1/2} = \frac{1}{|\mathbf{h}|} \sum_p q_p \mathbf{v}_p^{n+1/2}
S(\mathbf{x}_i - \mathbf{x}_p^{n+1/2})$, repaired with particle charge $q_p$. -/
noncomputable def picCbfvCurrentDensity {P ι : Type*} [Fintype P] (S : E3 → ℝ) (cellVol : ℝ)
    (q : P → ℝ) (vHalf xHalf : P → E3) (xGrid : ι → E3) (i : ι) : E3 :=
  (1 / cellVol) • ∑ p, (q p * S (xGrid i - xHalf p)) • vHalf p

/-- Definitional unfolding of `picCbfvCurrentDensity`. -/
lemma picCbfvCurrentDensity_def {P ι : Type*} [Fintype P] (S : E3 → ℝ) (cellVol : ℝ)
    (q : P → ℝ) (vHalf xHalf : P → E3) (xGrid : ι → E3) (i : ι) :
    picCbfvCurrentDensity S cellVol q vHalf xHalf xGrid i =
      (1 / cellVol) • ∑ p, (q p * S (xGrid i - xHalf p)) • vHalf p := by
  rfl

/-- Specialization of `picFlrElectricField` to `ng = 1` and zero gyroradius `ρHalf = 0`
recovers `picCbfvElectricField`. -/
@[simp, grind =]
lemma picFlrElectricField_ng_one {ι : Type*} [Fintype ι]
    (S : E3 → ℝ) (xGrid : ι → E3) (E₀ E₁ : ι → E3) (xHalf b n₁ : E3) :
    picFlrElectricField S xGrid E₀ E₁ xHalf 0 b n₁ 1 =
      picCbfvElectricField S xGrid E₀ E₁ xHalf := by
  rw [picFlrElectricField_def, picCbfvElectricField_def]
  simp

/-- Specialization of `picFlrCurrentDensity` to `ng = 1` and zero gyroradius `ρHalf = 0`
recovers `picCbfvCurrentDensity` for any symmetric shape function `S`. -/
lemma picFlrCurrentDensity_ng_one {P ι : Type*} [Fintype P]
    {S : E3 → ℝ} (hS : ∀ x y, S (x - y) = S (y - x))
    (cellVol : ℝ) (q : P → ℝ) (vHalf xHalf b n₁ : P → E3) (xGrid : ι → E3) (i : ι) :
    picFlrCurrentDensity S cellVol q vHalf xHalf (fun _ ↦ 0) b n₁ 1 xGrid i =
      picCbfvCurrentDensity S cellVol q vHalf xHalf xGrid i := by
  rw [picFlrCurrentDensity_def, picCbfvCurrentDensity_def]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Nat.cast_one, div_one, Finset.range_one, Finset.sum_singleton, zero_smul, add_zero]
  rw [hS (xHalf p) (xGrid i), smul_smul]

/-- Coupled multi-particle and grid electrostatic Vlasov–Ampère step with explicit $n_g$-point
gyro-averaged electric field and current deposition (`IsPicFlrStep`):
1. Each particle advances via `IsCbfvStep` driven by `picFlrElectricField`;
2. Grid electric fields satisfy $\mathbf{E}_i^t = -\nabla_h \phi_i^t$ at both time levels;
3. Grid potentials satisfy the discrete Ampère update
   $\nabla_h^2 \phi_i^1 = \nabla_h^2 \phi_i^0 + \frac{\Delta t}{\epsilon_0} (\nabla_h \cdot
   \mathbf{j}^{1/2})_i$. -/
def IsPicFlrStep {P ι : Type*} [Fintype P] [Fintype ι]
    (ops : DiscreteDiffOps ι) (S : E3 → ℝ) (xGrid : ι → E3)
    (cellVol ε₀ dt : ℝ) (q m : P → ℝ) (BHalf G : P → E3)
    (xcHalf : P → E3) (ρHalf : P → ℝ) (n₁ : P → E3) (ng : ℕ)
    (s₀ s₁ : P → ParticleState) (φ₀ φ₁ : ι → ℝ) (E₀ E₁ : ι → E3) : Prop :=
  (∀ p, IsCbfvStep (q p) (m p) dt
    (picFlrElectricField S xGrid E₀ E₁ (xcHalf p) (ρHalf p)
      (unitDir (BHalf p)) (n₁ p) ng)
    (BHalf p) (G p) (s₀ p) (s₁ p)) ∧
  ((∀ i, E₀ i = -ops.grad φ₀ i) ∧ (∀ i, E₁ i = -ops.grad φ₁ i)) ∧
  (∀ i, ops.laplacian φ₁ i = ops.laplacian φ₀ i +
    (dt / ε₀) * ops.div (picFlrCurrentDensity S cellVol q
      (fun p ↦ halfStepVec (s₀ p).v (s₁ p).v)
      xcHalf ρHalf (fun p ↦ unitDir (BHalf p)) n₁ ng xGrid) i)

/-- Definitional unfolding of `IsPicFlrStep`. -/
lemma isPicFlrStep_def {P ι : Type*} [Fintype P] [Fintype ι]
    (ops : DiscreteDiffOps ι) (S : E3 → ℝ) (xGrid : ι → E3)
    (cellVol ε₀ dt : ℝ) (q m : P → ℝ) (BHalf G : P → E3)
    (xcHalf : P → E3) (ρHalf : P → ℝ) (n₁ : P → E3) (ng : ℕ)
    (s₀ s₁ : P → ParticleState) (φ₀ φ₁ : ι → ℝ) (E₀ E₁ : ι → E3) :
    IsPicFlrStep ops S xGrid cellVol ε₀ dt q m BHalf G xcHalf ρHalf n₁ ng
        s₀ s₁ φ₀ φ₁ E₀ E₁ ↔
      (∀ p, IsCbfvStep (q p) (m p) dt
        (picFlrElectricField S xGrid E₀ E₁ (xcHalf p) (ρHalf p)
          (unitDir (BHalf p)) (n₁ p) ng) (BHalf p) (G p) (s₀ p) (s₁ p)) ∧
      ((∀ i, E₀ i = -ops.grad φ₀ i) ∧ (∀ i, E₁ i = -ops.grad φ₁ i)) ∧
      (∀ i, ops.laplacian φ₁ i = ops.laplacian φ₀ i + (dt / ε₀) * ops.div
        (picFlrCurrentDensity S cellVol q (fun p ↦ halfStepVec (s₀ p).v (s₁ p).v)
          xcHalf ρHalf (fun p ↦ unitDir (BHalf p)) n₁ ng xGrid) i) :=
  Iff.rfl

/-- Coupled multi-particle and grid electrostatic Vlasov–Ampère step with pointwise midpoint
electric field and current deposition (`IsPicCbfvStep`), repaired with particle charge `q p`
and time step `dt`. -/
def IsPicCbfvStep {P ι : Type*} [Fintype P] [Fintype ι]
    (ops : DiscreteDiffOps ι) (S : E3 → ℝ) (xGrid : ι → E3)
    (cellVol ε₀ dt : ℝ) (q m : P → ℝ) (BHalf G : P → E3)
    (s₀ s₁ : P → ParticleState) (φ₀ φ₁ : ι → ℝ) (E₀ E₁ : ι → E3) : Prop :=
  (∀ p, IsCbfvStep (q p) (m p) dt
    (picCbfvElectricField S xGrid E₀ E₁ (halfStepVec (s₀ p).x (s₁ p).x))
    (BHalf p) (G p) (s₀ p) (s₁ p)) ∧
  ((∀ i, E₀ i = -ops.grad φ₀ i) ∧ (∀ i, E₁ i = -ops.grad φ₁ i)) ∧
  (∀ i, ops.laplacian φ₁ i = ops.laplacian φ₀ i +
    (dt / ε₀) * ops.div (picCbfvCurrentDensity S cellVol q
      (fun p ↦ halfStepVec (s₀ p).v (s₁ p).v)
      (fun p ↦ halfStepVec (s₀ p).x (s₁ p).x) xGrid) i)

/-- Definitional unfolding of `IsPicCbfvStep`. -/
lemma isPicCbfvStep_def {P ι : Type*} [Fintype P] [Fintype ι]
    (ops : DiscreteDiffOps ι) (S : E3 → ℝ) (xGrid : ι → E3)
    (cellVol ε₀ dt : ℝ) (q m : P → ℝ) (BHalf G : P → E3)
    (s₀ s₁ : P → ParticleState) (φ₀ φ₁ : ι → ℝ) (E₀ E₁ : ι → E3) :
    IsPicCbfvStep ops S xGrid cellVol ε₀ dt q m BHalf G s₀ s₁ φ₀ φ₁ E₀ E₁ ↔
      (∀ p, IsCbfvStep (q p) (m p) dt (picCbfvElectricField S xGrid E₀ E₁
        (halfStepVec (s₀ p).x (s₁ p).x)) (BHalf p) (G p) (s₀ p) (s₁ p)) ∧
      ((∀ i, E₀ i = -ops.grad φ₀ i) ∧ (∀ i, E₁ i = -ops.grad φ₁ i)) ∧
      (∀ i, ops.laplacian φ₁ i = ops.laplacian φ₀ i + (dt / ε₀) * ops.div
        (picCbfvCurrentDensity S cellVol q (fun p ↦ halfStepVec (s₀ p).v (s₁ p).v)
          (fun p ↦ halfStepVec (s₀ p).x (s₁ p).x) xGrid) i) :=
  Iff.rfl

/-- Equivalence between `IsPicCbfvStep` and the `ng = 1`, zero-gyroradius specialization of
`IsPicFlrStep` for symmetric shape functions `S`. -/
lemma isPicCbfvStep_iff_isPicFlrStep_ng_one {P ι : Type*} [Fintype P] [Fintype ι]
    (ops : DiscreteDiffOps ι) {S : E3 → ℝ} (hS : ∀ x y, S (x - y) = S (y - x))
    (xGrid : ι → E3) (cellVol ε₀ dt : ℝ) (q m : P → ℝ) (BHalf G : P → E3)
    (s₀ s₁ : P → ParticleState) (φ₀ φ₁ : ι → ℝ) (E₀ E₁ : ι → E3) :
    IsPicCbfvStep ops S xGrid cellVol ε₀ dt q m BHalf G s₀ s₁ φ₀ φ₁ E₀ E₁ ↔
      IsPicFlrStep ops S xGrid cellVol ε₀ dt q m BHalf G
        (fun p ↦ halfStepVec (s₀ p).x (s₁ p).x) (fun _ ↦ 0) (fun _ ↦ 0) 1
        s₀ s₁ φ₀ φ₁ E₀ E₁ := by
  rw [isPicCbfvStep_def, isPicFlrStep_def]
  have hcur : picFlrCurrentDensity S cellVol q (fun p ↦ halfStepVec (s₀ p).v (s₁ p).v)
      (fun p ↦ halfStepVec (s₀ p).x (s₁ p).x) (fun _ ↦ 0)
      (fun p ↦ unitDir (BHalf p)) (fun _ ↦ 0) 1 xGrid =
      picCbfvCurrentDensity S cellVol q (fun p ↦ halfStepVec (s₀ p).v (s₁ p).v)
        (fun p ↦ halfStepVec (s₀ p).x (s₁ p).x) xGrid :=
    funext fun i ↦ picFlrCurrentDensity_ng_one hS cellVol q _ _ _ _ xGrid i
  simp only [picFlrElectricField_ng_one, hcur]

/-- Discrete total electromagnetic plus particle kinetic energy
$\sum_p \frac{1}{2} m_p \|\mathbf{v}_p\|^2 + \frac{\epsilon_0}{2} |\mathbf{h}| \sum_i
\|\mathbf{E}_i\|^2$. -/
noncomputable def picTotalEnergy {P ι : Type*} [Fintype P] [Fintype ι]
    (m : P → ℝ) (s : P → ParticleState) (ε₀ cellVol : ℝ) (E : ι → E3) : ℝ :=
  (∑ p, (1 / 2 : ℝ) * m p * ‖(s p).v‖ ^ 2) + (ε₀ / 2) * cellVol * ∑ i, ‖E i‖ ^ 2

/-- Definitional unfolding of `picTotalEnergy`. -/
lemma picTotalEnergy_def {P ι : Type*} [Fintype P] [Fintype ι]
    (m : P → ℝ) (s : P → ParticleState) (ε₀ cellVol : ℝ) (E : ι → E3) :
    picTotalEnergy m s ε₀ cellVol E =
      (∑ p, (1 / 2 : ℝ) * m p * ‖(s p).v‖ ^ 2) + (ε₀ / 2) * cellVol * ∑ i, ‖E i‖ ^ 2 := by
  rfl

private lemma sum_inner_picFlrElectricField_eq {P ι : Type*} [Fintype P] [Fintype ι]
    {S : E3 → ℝ} (hS : ∀ x y, S (x - y) = S (y - x))
    (xGrid : ι → E3) (E₀ E₁ : ι → E3) {cellVol : ℝ} (hVol : cellVol ≠ 0)
    (q : P → ℝ) (vHalf xcHalf : P → E3) (ρHalf : P → ℝ) (b n₁ : P → E3) (ng : ℕ) :
    ∑ p, q p * ⟪vHalf p,
        picFlrElectricField S xGrid E₀ E₁ (xcHalf p) (ρHalf p) (b p) (n₁ p) ng⟫ =
      cellVol * ∑ i, ⟪halfStepVec (E₀ i) (E₁ i),
        picFlrCurrentDensity S cellVol q vHalf xcHalf ρHalf b n₁ ng xGrid i⟫ := by
  let EHalf : ι → E3 := fun i ↦ halfStepVec (E₀ i) (E₁ i)
  let y : P → ℕ → E3 := fun p k ↦ xcHalf p + ρHalf p • gyroSampleDir (b p) (n₁ p) ng k
  have hL : ∀ p : P,
      q p * ⟪vHalf p,
          picFlrElectricField S xGrid E₀ E₁ (xcHalf p) (ρHalf p) (b p) (n₁ p) ng⟫ =
        ∑ i, ∑ k ∈ Finset.range ng,
          (q p / (ng : ℝ)) * S (y p k - xGrid i) * ⟪EHalf i, vHalf p⟫ := by
    intro p
    rw [picFlrElectricField_def, real_inner_smul_right, inner_sum]
    simp_rw [inner_sum, real_inner_smul_right, hS (xGrid _), real_inner_comm (vHalf p)]
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [EHalf, y]
    ring
  have hR : ∀ i : ι,
      cellVol * ⟪EHalf i,
          picFlrCurrentDensity S cellVol q vHalf xcHalf ρHalf b n₁ ng xGrid i⟫ =
        ∑ p, ∑ k ∈ Finset.range ng,
          (q p / (ng : ℝ)) * S (y p k - xGrid i) * ⟪EHalf i, vHalf p⟫ := by
    intro i
    rw [picFlrCurrentDensity_def, real_inner_smul_right, ← mul_assoc, mul_one_div_cancel hVol,
      one_mul, inner_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [real_inner_smul_right, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_right]
    dsimp only [EHalf, y]
    ring
  rw [Finset.sum_congr rfl fun p _ ↦ hL p, Finset.mul_sum]
  change ∑ p, ∑ i, ∑ k ∈ Finset.range ng,
      (q p / (ng : ℝ)) * S (y p k - xGrid i) * ⟪EHalf i, vHalf p⟫ =
    ∑ i, cellVol * ⟪EHalf i,
      picFlrCurrentDensity S cellVol q vHalf xcHalf ρHalf b n₁ ng xGrid i⟫
  rw [Finset.sum_congr rfl fun i _ ↦ hR i]
  exact Finset.sum_comm

private lemma field_energy_change_of_ampere {ι : Type*} [Fintype ι]
    (ops : DiscreteDiffOps ι) (φ₀ φ₁ : ι → ℝ) (E₀ E₁ j : ι → E3)
    {ε₀ : ℝ} (hε : ε₀ ≠ 0) (cellVol dt : ℝ)
    (hE₀ : ∀ i, E₀ i = -ops.grad φ₀ i) (hE₁ : ∀ i, E₁ i = -ops.grad φ₁ i)
    (hamp : ∀ i, ops.laplacian φ₁ i = ops.laplacian φ₀ i + (dt / ε₀) * ops.div j i) :
    (ε₀ / 2) * cellVol * ∑ i, (‖E₁ i‖ ^ 2 - ‖E₀ i‖ ^ 2) =
      - (dt * cellVol * ∑ i, ⟪halfStepVec (E₀ i) (E₁ i), j i⟫) := by
  let φHalf : ι → ℝ := fun k ↦ (1 / 2 : ℝ) * (φ₀ k + φ₁ k)
  have hgradHalf : ∀ i, halfStepVec (E₀ i) (E₁ i) = -ops.grad φHalf i := fun i ↦ by
    rw [halfStepVec_def, hE₀ i, hE₁ i]
    have hlin : ops.grad φHalf i = (1 / 2 : ℝ) • (ops.grad φ₀ i + ops.grad φ₁ i) := by
      dsimp only [φHalf]
      rw [grad_smul, grad_add]
    rw [hlin]
    module
  have hgradDiff : ∀ i, E₁ i - E₀ i = -(ops.grad φ₁ i - ops.grad φ₀ i) := fun i ↦ by
    rw [hE₀ i, hE₁ i]
    module
  have hnorm : ∀ i, (1 / 2 : ℝ) * (‖E₁ i‖ ^ 2 - ‖E₀ i‖ ^ 2) =
      ⟪ops.grad φ₁ i - ops.grad φ₀ i, ops.grad φHalf i⟫ := fun i ↦ by
    have hid := (inner_sub_thetaWeight (H := E3) 0 (E₀ i) (E₁ i)).symm
    rw [← halfStepVec_eq_thetaWeight, zero_div, zero_mul, add_zero] at hid
    rw [hid, hgradDiff i, hgradHalf i, inner_neg_left, inner_neg_right, neg_neg]
  have hsum_norm : ∑ i, (1 / 2 : ℝ) * (‖E₁ i‖ ^ 2 - ‖E₀ i‖ ^ 2) =
      - ∑ i, (ops.laplacian φ₁ i - ops.laplacian φ₀ i) * φHalf i := by
    simp_rw [hnorm]
    rw [sum_laplacian_sub_mul_eq, neg_neg]
  have hamp_mul :
      ∀ i, ε₀ * (ops.laplacian φ₁ i - ops.laplacian φ₀ i) = dt * ops.div j i := fun i ↦ by
    rw [hamp i, add_sub_cancel_left]
    field_simp [hε]
  have hdiv_sum : ∑ i, ops.div j i * φHalf i = ∑ i, ⟪halfStepVec (E₀ i) (E₁ i), j i⟫ := by
    have h2 : ∑ i, ops.div j i * φHalf i = - ∑ i, ⟪j i, ops.grad φHalf i⟫ := by
      linarith [ops.sum_inner_grad_eq j φHalf]
    rw [h2, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hgradHalf i, inner_neg_left, real_inner_comm]
  have hL0 : (ε₀ / 2) * cellVol * ∑ i, (‖E₁ i‖ ^ 2 - ‖E₀ i‖ ^ 2) =
      ε₀ * cellVol * ∑ i, (1 / 2 : ℝ) * (‖E₁ i‖ ^ 2 - ‖E₀ i‖ ^ 2) := by
    rw [← Finset.mul_sum]
    ring
  have hL : (ε₀ / 2) * cellVol * ∑ i, (‖E₁ i‖ ^ 2 - ‖E₀ i‖ ^ 2) =
      - (cellVol * ∑ i, (ε₀ * (ops.laplacian φ₁ i - ops.laplacian φ₀ i)) * φHalf i) := by
    rw [hL0, hsum_norm, mul_neg]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum_amp : ∑ i, (ε₀ * (ops.laplacian φ₁ i - ops.laplacian φ₀ i)) * φHalf i =
      ∑ i, (dt * ops.div j i) * φHalf i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hamp_mul i]
  rw [hL, hsum_amp, ← hdiv_sum]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact discrete total energy conservation for `IsPicFlrStep` on arbitrary finite particle
type `P` and finite
grid `ι` with symmetric shape function `S`. -/
theorem picFlrStep_total_energy_eq {P ι : Type*} [Fintype P] [Fintype ι]
    {ops : DiscreteDiffOps ι} {S : E3 → ℝ} (hS : ∀ x y, S (x - y) = S (y - x))
    {xGrid : ι → E3} {cellVol ε₀ : ℝ} (hVol : cellVol ≠ 0) (hε : ε₀ ≠ 0) (dt : ℝ)
    {q m : P → ℝ} (hm : ∀ p, m p ≠ 0) {BHalf G xcHalf : P → E3} {ρHalf : P → ℝ}
    {n₁ : P → E3} {ng : ℕ} {s₀ s₁ : P → ParticleState} {φ₀ φ₁ : ι → ℝ} {E₀ E₁ : ι → E3}
    (hstep : IsPicFlrStep ops S xGrid cellVol ε₀ dt q m BHalf G xcHalf ρHalf n₁ ng
      s₀ s₁ φ₀ φ₁ E₀ E₁) :
    picTotalEnergy m s₁ ε₀ cellVol E₁ = picTotalEnergy m s₀ ε₀ cellVol E₀ := by
  rcases (isPicFlrStep_def ops S xGrid cellVol ε₀ dt q m BHalf G xcHalf ρHalf n₁ ng
    s₀ s₁ φ₀ φ₁ E₀ E₁).mp hstep with ⟨hpart, ⟨hE₀, hE₁⟩, hamp⟩
  have hkin : ∑ p, (1 / 2 : ℝ) * m p * (‖(s₁ p).v‖ ^ 2 - ‖(s₀ p).v‖ ^ 2) =
      dt * ∑ p, q p * ⟪halfStepVec (s₀ p).v (s₁ p).v,
        picFlrElectricField S xGrid E₀ E₁ (xcHalf p) (ρHalf p)
          (unitDir (BHalf p)) (n₁ p) ng⟫ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [cbfvStep_kinetic_energy_change (hm p) (hpart p)]
      ring
  have hcouple := sum_inner_picFlrElectricField_eq hS xGrid E₀ E₁ hVol q
    (fun p ↦ halfStepVec (s₀ p).v (s₁ p).v) xcHalf ρHalf (fun p ↦ unitDir (BHalf p)) n₁ ng
  have hfld := field_energy_change_of_ampere ops φ₀ φ₁ E₀ E₁
    (picFlrCurrentDensity S cellVol q (fun p ↦ halfStepVec (s₀ p).v (s₁ p).v)
      xcHalf ρHalf (fun p ↦ unitDir (BHalf p)) n₁ ng xGrid)
    hε cellVol dt hE₀ hE₁ hamp
  have hdiff_zero :
      (∑ p, (1 / 2 : ℝ) * m p * (‖(s₁ p).v‖ ^ 2 - ‖(s₀ p).v‖ ^ 2)) +
        (ε₀ / 2) * cellVol * ∑ i, (‖E₁ i‖ ^ 2 - ‖E₀ i‖ ^ 2) = 0 := by
    rw [hkin, hcouple, ← mul_assoc, hfld, add_neg_cancel]
  simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub] at hdiff_zero
  rw [picTotalEnergy_def, picTotalEnergy_def]
  linarith

/-- Exact discrete total energy conservation for `IsPicCbfvStep` on arbitrary finite particle type
`P` and finite grid `ι` with symmetric shape function `S`. -/
theorem picCbfvStep_total_energy_eq {P ι : Type*} [Fintype P] [Fintype ι]
    {ops : DiscreteDiffOps ι} {S : E3 → ℝ} (hS : ∀ x y, S (x - y) = S (y - x))
    {xGrid : ι → E3} {cellVol ε₀ : ℝ} (hVol : cellVol ≠ 0) (hε : ε₀ ≠ 0) (dt : ℝ)
    {q m : P → ℝ} (hm : ∀ p, m p ≠ 0) {BHalf G : P → E3}
    {s₀ s₁ : P → ParticleState} {φ₀ φ₁ : ι → ℝ} {E₀ E₁ : ι → E3}
    (hstep : IsPicCbfvStep ops S xGrid cellVol ε₀ dt q m BHalf G s₀ s₁ φ₀ φ₁ E₀ E₁) :
    picTotalEnergy m s₁ ε₀ cellVol E₁ = picTotalEnergy m s₀ ε₀ cellVol E₀ :=
  picFlrStep_total_energy_eq hS hVol hε dt hm
    ((isPicCbfvStep_iff_isPicFlrStep_ng_one ops hS xGrid cellVol ε₀ dt q m BHalf G
      s₀ s₁ φ₀ φ₁ E₀ E₁).mp hstep)

/-! ### Simo–González Single-Particle Potential Energy Conservation -/

/-- Simo–González scaled half-step electric field
$\frac{\phi^n - \phi^{n+1}}{\langle \mathbf{x}^{n+1} - \mathbf{x}^n, \mathbf{E}^{n+1/2}
\rangle} \mathbf{E}^{n+1/2}$ from Section 4 of `arXiv:2312.00730v1`, restoring exact
single-particle total energy conservation for prescribed electrostatic potentials. -/
noncomputable def simoGonzalezField (φ₀ φ₁ : ℝ) (x₀ x₁ EHalf : E3) : E3 :=
  ((φ₀ - φ₁) / ⟪x₁ - x₀, EHalf⟫) • EHalf

/-- Definitional unfolding of `simoGonzalezField`. -/
lemma simoGonzalezField_def (φ₀ φ₁ : ℝ) (x₀ x₁ EHalf : E3) :
    simoGonzalezField φ₀ φ₁ x₀ x₁ EHalf = ((φ₀ - φ₁) / ⟪x₁ - x₀, EHalf⟫) • EHalf := by
  rfl

/-- Exact single-particle total energy conservation for a CBFV step driven by the
Simo–González scaled electric field `simoGonzalezField`:
$\frac{1}{2} m \|\mathbf{v}^{n+1}\|^2 + q \phi^{n+1} =
\frac{1}{2} m \|\mathbf{v}^n\|^2 + q \phi^n$. -/
theorem cbfvStep_simoGonzalez_energy_eq {q m dt φ₀ φ₁ : ℝ} (hm : m ≠ 0) (hdt : dt ≠ 0)
    {EHalf BHalf G : E3} {s₀ s₁ : ParticleState}
    (hstep : IsCbfvStep q m dt (simoGonzalezField φ₀ φ₁ s₀.x s₁.x EHalf) BHalf G s₀ s₁)
    (hwork : ⟪s₁.x - s₀.x, EHalf⟫ ≠ 0) :
    (1 / 2 : ℝ) * m * ‖s₁.v‖ ^ 2 + q * φ₁ = (1 / 2 : ℝ) * m * ‖s₀.v‖ ^ 2 + q * φ₀ := by
  rcases (isCbfvStep_def q m dt (simoGonzalezField φ₀ φ₁ s₀.x s₁.x EHalf) BHalf G s₀ s₁).mp
    hstep with ⟨hx, _⟩
  set vMid := halfStepVec s₀.v s₁.v
  have hdx : s₁.x - s₀.x = dt • vMid := by
    rw [hx, add_sub_cancel_left]
  have hdot : ⟪s₁.x - s₀.x, EHalf⟫ = dt * ⟪vMid, EHalf⟫ := by
    rw [hdx, real_inner_smul_left]
  have hvdot : ⟪vMid, EHalf⟫ ≠ 0 := by
    intro hv
    apply hwork
    rw [hdot, hv, mul_zero]
  have hwork_mid :
      ⟪vMid, simoGonzalezField φ₀ φ₁ s₀.x s₁.x EHalf⟫ = (φ₀ - φ₁) / dt := by
    rw [simoGonzalezField_def, real_inner_smul_right, hdot]
    field_simp [hdt, hvdot]
  have hke := cbfvStep_kinetic_energy_change hm hstep
  change (1 / 2 : ℝ) * m * (‖s₁.v‖ ^ 2 - ‖s₀.v‖ ^ 2) =
    dt * q * ⟪vMid, simoGonzalezField φ₀ φ₁ s₀.x s₁.x EHalf⟫ at hke
  rw [hwork_mid] at hke
  have hcancel : dt * q * ((φ₀ - φ₁) / dt) = q * (φ₀ - φ₁) := by
    field_simp [hdt]
  rw [hcancel] at hke
  linarith

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

/-- Joint intended-domain non-vacuity witness for `IsPicFlrStep` and exact discrete total energy
conservation: a 2-particle (`q = ![1, -2]`, `m = ![1, 3]`), 4-cell periodic staggered-grid
(`periodicFinDiffOps 4 1`), `ng = 4` gyrosample system with nonzero magnetic fields, positive
gyroradii, and nontrivial electric-field evolution (`E₀ ≠ E₁`). -/
theorem exists_picFlrStep_conservation_witness :
    ∃ (S : E3 → ℝ) (xGrid : Fin 4 → E3) (cellVol ε₀ dt : ℝ)
      (BHalf G xcHalf : Fin 2 → E3) (ρHalf : Fin 2 → ℝ) (n₁ : Fin 2 → E3)
      (s₀ s₁ : Fin 2 → ParticleState) (φ₀ φ₁ : Fin 4 → ℝ) (E₀ E₁ : Fin 4 → E3),
      (∀ x y, S (x - y) = S (y - x)) ∧
      0 < cellVol ∧ 0 < ε₀ ∧ 0 < dt ∧
      (∀ p, BHalf p ≠ 0) ∧ (∀ p, 0 < ρHalf p) ∧ E₀ ≠ E₁ ∧
      IsPicFlrStep (periodicFinDiffOps 4 1) S xGrid cellVol ε₀ dt ![1, -2] ![1, 3]
        BHalf G xcHalf ρHalf n₁ 4 s₀ s₁ φ₀ φ₁ E₀ E₁ ∧
      picTotalEnergy ![1, 3] s₁ ε₀ cellVol E₁ =
        picTotalEnergy ![1, 3] s₀ ε₀ cellVol E₀ := by
  let e₀ : E3 := EuclideanSpace.basisFun (Fin 3) ℝ 0
  let e₂ : E3 := EuclideanSpace.basisFun (Fin 3) ℝ 2
  let ops : DiscreteDiffOps (Fin 4) := periodicFinDiffOps 4 1
  let S : E3 → ℝ := fun x ↦ max 0 (1 - ‖x‖ ^ 2)
  let xGrid : Fin 4 → E3 := fun i ↦ (4 * (i : ℝ)) • e₂
  let q : Fin 2 → ℝ := ![1, -2]
  let m : Fin 2 → ℝ := ![1, 3]
  let BHalf : Fin 2 → E3 := fun _ ↦ (10 : ℝ) • e₂
  let G : Fin 2 → E3 := fun _ ↦ e₀ + e₂
  let xcHalf : Fin 2 → E3 := fun p ↦ (4 * (p : ℝ)) • e₂
  let ρHalf : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let n₁ : Fin 2 → E3 := fun _ ↦ e₀
  let φ₀ : Fin 4 → ℝ := ![0, 0, 0, 0]
  let φ₁ : Fin 4 → ℝ := ![0, 1, 0, 0]
  let E₀ : Fin 4 → E3 := fun i ↦ -ops.grad φ₀ i
  let E₁ : Fin 4 → E3 := fun i ↦ -ops.grad φ₁ i
  let vHalf : Fin 2 → E3 := ![(4 / 3 : ℝ) • e₀, (2 / 3 : ℝ) • e₀]
  let EFlr : Fin 2 → E3 := fun p ↦
    picFlrElectricField S xGrid E₀ E₁ (xcHalf p) (ρHalf p) (unitDir (BHalf p)) (n₁ p) 4
  let δ : Fin 2 → E3 := fun p ↦ ((1 / 2 : ℝ) * (q p / m p)) •
    (EFlr p + cross3 (vHalf p) (BHalf p) +
      cbfvEffectiveForce (vHalf p) (G p) (unitDir (BHalf p)))
  let s₀ : Fin 2 → ParticleState := fun p ↦ ⟨0, vHalf p - δ p⟩
  let s₁ : Fin 2 → ParticleState := fun p ↦ ⟨vHalf p, vHalf p + δ p⟩
  have hS : ∀ x y : E3, S (x - y) = S (y - x) := fun x y ↦ by simp only [S, norm_sub_rev]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₂_norm : ‖e₂‖ = 1 := by simp [e₂]
  have he₀₂_inner : ⟪e₀, e₂⟫ = 0 := by simp [e₀, e₂, PiLp.inner_apply]
  have hunitB : ∀ p : Fin 2, unitDir (BHalf p) = e₂ := fun p ↦ by
    rw [unitDir_def]
    have hnormB : ‖BHalf p‖ = 10 := by simp [BHalf, norm_smul, he₂_norm]
    rw [hnormB]; simp only [BHalf]; module
  have hShape : ∀ (p : Fin 2) (i : Fin 4) (k : ℕ),
      S (xcHalf p + ρHalf p • gyroSampleDir (unitDir (BHalf p)) (n₁ p) 4 k - xGrid i) =
        if (i : ℕ) = (p : ℕ) then (3 / 4 : ℝ) else 0 := by
    intro p i k
    rw [hunitB p]
    have hn₁_norm : ‖n₁ p‖ = 1 := he₀_norm
    have hn₁_orth : ⟪n₁ p, e₂⟫ = 0 := he₀₂_inner
    let nk : E3 := gyroSampleDir e₂ (n₁ p) 4 k
    have hnk_norm : ‖nk‖ = 1 := norm_gyroSampleDir he₂_norm hn₁_norm 4 k
    have hnk_orth : ⟪nk, e₂⟫ = 0 := inner_gyroSampleDir_axis he₂_norm hn₁_orth 4 k
    have he₂nk : ⟪e₂, nk⟫ = 0 := by rw [real_inner_comm]; exact hnk_orth
    have hvec : xcHalf p + ρHalf p • nk - xGrid i =
        (4 * ((p : ℝ) - (i : ℝ))) • e₂ + (1 / 2 : ℝ) • nk := by
      simp only [xcHalf, ρHalf, xGrid]; module
    have hnormSq : ‖xcHalf p + ρHalf p • nk - xGrid i‖ ^ 2 =
        16 * ((p : ℝ) - (i : ℝ)) ^ 2 + 1 / 4 := by
      rw [hvec, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
      simp_rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        he₂_norm, hnk_norm, hnk_orth, he₂nk]
      ring
    change max 0 (1 - ‖xcHalf p + ρHalf p • nk - xGrid i‖ ^ 2) = _
    rw [hnormSq]
    fin_cases p <;> fin_cases i <;> norm_num
  have hvMid : ∀ p : Fin 2, halfStepVec (s₀ p).v (s₁ p).v = vHalf p := fun p ↦ by
    rw [halfStepVec_def]; module
  let j : Fin 4 → E3 := picFlrCurrentDensity S 1 q
    (fun p ↦ halfStepVec (s₀ p).v (s₁ p).v) xcHalf ρHalf (fun p ↦ unitDir (BHalf p))
    n₁ 4 xGrid
  have hj_eq : ∀ i : Fin 4, j i =
      ∑ p : Fin 2, (q p * (if (i : ℕ) = (p : ℕ) then (3 / 4 : ℝ) else 0)) • vHalf p := by
    intro i
    simp only [j, picFlrCurrentDensity_def, one_div, inv_one, one_smul, hvMid]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp_rw [hShape p i]
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ 4]; module
  have hj_val : ∀ i : Fin 4, j i = ![e₀, -e₀, 0, 0] i := fun i ↦ by
    fin_cases i <;> simp [hj_eq, Fin.sum_univ_two, q, vHalf] <;> module
  have hbasis0 : ⟪e₀, EuclideanSpace.single 0 (1 : ℝ)⟫ = 1 := by simp [e₀]
  have hamp : ∀ i : Fin 4, ops.laplacian φ₁ i = ops.laplacian φ₀ i + (1 / 1) * ops.div j i := by
    intro i; dsimp only [ops]
    fin_cases i <;>
      rw [periodicFinDiffOps_laplacian, periodicFinDiffOps_laplacian,
        periodicFinDiffOps_div, hj_val, hj_val] <;>
      simp [φ₀, φ₁, hbasis0]
    norm_num
  have hpart : ∀ p : Fin 2,
      IsCbfvStep (q p) (m p) 1 (EFlr p) (BHalf p) (G p) (s₀ p) (s₁ p) := fun p ↦ by
    rw [isCbfvStep_def, hvMid p]; refine ⟨?_, ?_⟩ <;> simp only [s₀, s₁, δ] <;> module
  have hpic : IsPicFlrStep ops S xGrid 1 1 1 q m BHalf G xcHalf ρHalf n₁ 4 s₀ s₁ φ₀ φ₁ E₀ E₁ :=
    (isPicFlrStep_def ops S xGrid 1 1 1 q m BHalf G xcHalf ρHalf n₁ 4
      s₀ s₁ φ₀ φ₁ E₀ E₁).mpr ⟨hpart, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, hamp⟩
  have hBne : ∀ p : Fin 2, BHalf p ≠ 0 := fun p h ↦ by
    simpa [BHalf, e₂] using congrArg (fun v : E3 ↦ v.ofLp 2) h
  have hEne : E₀ ≠ E₁ := fun h ↦ by
    simpa [E₀, E₁, ops, φ₀, φ₁] using congrArg (fun E : Fin 4 → E3 ↦ (E 0).ofLp 0) h
  have hm_ne : ∀ p : Fin 2, m p ≠ 0 := fun p ↦ by fin_cases p <;> simp [m]
  exact ⟨S, xGrid, 1, 1, 1, BHalf, G, xcHalf, ρHalf, n₁, s₀, s₁, φ₀, φ₁, E₀, E₁,
    hS, zero_lt_one, zero_lt_one, zero_lt_one, hBne, fun _ ↦ by norm_num, hEne, hpic,
    picFlrStep_total_energy_eq hS one_ne_zero one_ne_zero 1 hm_ne hpic⟩

end Papers.arxiv_2312_00730
