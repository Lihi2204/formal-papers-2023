module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripides Georgiades, Michael J. S. Lowe,
   Richard V. Craster, "Computing leaky Lamb waves for waveguides between elastic half-spaces
   using spectral collocation", arXiv:2306.10064 (v2), https://arxiv.org/abs/2306.10064v2, DOI:
   https://doi.org/10.1121/10.0024467. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.WaveDispersion
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2306_10064.ElasticMedia

import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# Finite Element Time-Stepping, Central-Difference Solvability, and Mesh Refinement

Semi-discrete finite-element elastodynamic equation, second-order central-difference time
discretization with finite-sum linear superposition, explicit next-step operator and unconditional
solvability for positive-definite mass and positive-semidefinite damping matrices, bridge to
dispersion-adjusted symmetric wave stepping for undamped eigenmodes, mesh-refinement and
absorbing-layer bounds across all six bulk wave speeds, and benchmark epoxy–aluminium domain
parameters from `arXiv:2306.10064v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_10064.IsSemiDiscreteFEWave`,
  `Papers.arxiv_2306_10064.feCentralDiffResidual`,
  `Papers.arxiv_2306_10064.feCentralDiffResidual_sum`,
  `Papers.arxiv_2306_10064.IsCentralDiffFEStep`,
  `Papers.arxiv_2306_10064.IsCentralDiffFEStep.sum`: semi-discrete elastodynamic equation,
  central-difference discrete time-stepping residual and step predicate, and finite-sum linear
  superposition.
- `Papers.arxiv_2306_10064.isCentralDiffFEStep_zero_damping_iff_isSymmetricWaveStep`,
  `Papers.arxiv_2306_10064.isCentralDiffFEStep_zero_damping_cos_smul`: equivalence with
  `NumericalAnalysis.IsSymmetricWaveStep` when `C = 0` and exact discrete standing-wave
  propagation of undamped finite-element eigenmodes at the dispersion-adjusted frequency.
- `Papers.arxiv_2306_10064.feNextStepMatrix`, `Papers.arxiv_2306_10064.feExplicitRhs`,
  `Papers.arxiv_2306_10064.posDef_feNextStepMatrix`,
  `Papers.arxiv_2306_10064.isUnit_feNextStepMatrix`,
  `Papers.arxiv_2306_10064.gradedStiffnessDamping`,
  `Papers.arxiv_2306_10064.posSemidef_assembledElementStiffness`,
  `Papers.arxiv_2306_10064.posSemidef_stiffnessDamping`,
  `Papers.arxiv_2306_10064.posDef_feNextStepMatrix_stiffnessDamping`,
  `Papers.arxiv_2306_10064.isUnit_feNextStepMatrix_stiffnessDamping`,
  `Papers.arxiv_2306_10064.posDef_feNextStepMatrix_absorbingLayerProfile`,
  `Papers.arxiv_2306_10064.eq_inv_feNextStepMatrix_mulVec_of_isCentralDiffFEStep`,
  `Papers.arxiv_2306_10064.isCentralDiffFEStep_iff_eq_inv_feNextStepMatrix_mulVec`: explicit
  next-step matrix `(1 / dt ^ 2) • M + (1 / (2 * dt)) • C`, real and complex positive
  definiteness and invertibility (including spatially graded element-wise stiffness-proportional
  absorbing-layer damping `∑ e, α e • Ke e`), and unique retrieval of `U (m + 1)`.
- `Papers.arxiv_2306_10064.bulkWavelength`, `Papers.arxiv_2306_10064.minBulkSpeed`,
  `Papers.arxiv_2306_10064.maxBulkSpeed`, `Papers.arxiv_2306_10064.feMeshStep`,
  `Papers.arxiv_2306_10064.absorbingLayerThickness`: bulk-speed extrema, spatial step
  `dx = λ_min / 30`, absorbing-layer thickness `4 * λ_max`, uniform bounds across all six bulk
  speeds, epoxy–aluminium parameters, and a `Fin 2` mass-positivity sharpness witness.

## Source correspondence

Corresponds to `ManuscriptArxiv.tex` (`arXiv:2306.10064v2`):
- Section 3.2 (line 304) summarizes the Bathe (1996) central-difference finite-element time
  discretization in prose (removing the numbered equation labels  and
   from `v1`), and Section 4 (line 331) states the linear
  superposition property for the 16-toneburst excitation:
  `IsSemiDiscreteFEWave`, `feCentralDiffResidual`, `feCentralDiffResidual_sum`,
  `IsCentralDiffFEStep`, `IsCentralDiffFEStep.sum`, `feNextStepMatrix`, `feExplicitRhs`,
  `posDef_feNextStepMatrix`, `isUnit_feNextStepMatrix`,
  `eq_inv_feNextStepMatrix_mulVec_of_isCentralDiffFEStep`,
  `isCentralDiffFEStep_zero_damping_iff_isSymmetricWaveStep`,
  `isCentralDiffFEStep_zero_damping_cos_smul`.
- Section 3.2 (line 313) specifies spatially graded stiffness-proportional damping in the
  absorbing layers: `gradedStiffnessDamping`, `posSemidef_assembledElementStiffness`,
  `posSemidef_stiffnessDamping`, `posDef_feNextStepMatrix_stiffnessDamping`,
  `isUnit_feNextStepMatrix_stiffnessDamping`, `posDef_feNextStepMatrix_absorbingLayerProfile`.
- Section 3.2 (line 313) and Section 4 (lines 325, 331, 353, 362) specify the mesh step
  `dx = λ / 30`, absorbing-layer thickness `4 λ_max`, and epoxy–aluminium domain parameters:
  `bulkWavelength`, `minBulkSpeed`, `maxBulkSpeed`, `minBulkWavelength`, `maxBulkWavelength`,
  `feMeshStep`, `absorbingLayerThickness`, `feMeshStep_epoxyAluminiumWaveguide_four`,
  `absorbingLayerThickness_epoxyAluminiumWaveguide_four`,
  `epoxyAluminiumWaveguide_multimodal_domain`, `feMeshStep_epoxyAluminiumWaveguide_shearLeaky_pos`,
  `feMeshStep_epoxyAluminiumWaveguide_nonRadiating_pos`, `exists_feCentralDiff_witness_fin_two`.

## Formalization notes

None; Section 3.2 (line 304) of `arXiv:2306.10064v2` summarizes the Bathe (1996) central-difference
time discretization in prose (removing  and
from `v1`), and Section 4 (line 331) states linear superposition for the 16-toneburst excitation.
-/

public section

namespace Papers.arxiv_2306_10064

open scoped ComplexOrder Matrix

/-! ### Semi-Discrete FE Equation and Central-Difference Discretization -/

section SemiDiscreteAndCentralDiff

variable {I : Type*} [Fintype I]

/-- Semi-discrete finite-element elastodynamic equation of motion at time `t`:
`M *ᵥ U''(t) + C *ᵥ U'(t) + K *ᵥ U(t) = F(t)`. -/
def IsSemiDiscreteFEWave (M C K : Matrix I I ℝ) (F U : ℝ → I → ℝ) (t : ℝ) : Prop :=
  M *ᵥ (fun i ↦ iteratedDeriv 2 (fun s ↦ U s i) t) +
    C *ᵥ (fun i ↦ deriv (fun s ↦ U s i) t) + K *ᵥ U t = F t

/-- Definitional unfolding of `IsSemiDiscreteFEWave`. -/
lemma isSemiDiscreteFEWave_def (M C K : Matrix I I ℝ) (F U : ℝ → I → ℝ) (t : ℝ) :
    IsSemiDiscreteFEWave M C K F U t ↔ M *ᵥ (fun i ↦ iteratedDeriv 2 (fun s ↦ U s i) t) +
      C *ᵥ (fun i ↦ deriv (fun s ↦ U s i) t) + K *ᵥ U t = F t := by rfl

/-- Characterization of `IsSemiDiscreteFEWave`. -/
@[simp, grind =] lemma isSemiDiscreteFEWave_iff (M C K : Matrix I I ℝ) (F U : ℝ → I → ℝ)
    (t : ℝ) : IsSemiDiscreteFEWave M C K F U t ↔
      M *ᵥ (fun i ↦ iteratedDeriv 2 (fun s ↦ U s i) t) +
        C *ᵥ (fun i ↦ deriv (fun s ↦ U s i) t) + K *ᵥ U t = F t := by rfl

/-- The identically zero displacement and forcing satisfy `IsSemiDiscreteFEWave` at every `t`. -/
theorem IsSemiDiscreteFEWave.zero (M C K : Matrix I I ℝ) (t : ℝ) :
    IsSemiDiscreteFEWave M C K 0 0 t := by
  rw [isSemiDiscreteFEWave_def]
  have h0 : (fun _ : ℝ ↦ (0 : ℝ)) = 0 := rfl
  have hi : (fun _ : I ↦ (0 : ℝ)) = 0 := rfl
  simp [h0, hi]

/-- Residual of the central-difference time discretization of `M U'' + C U' + K U = F` at time
step `m` with duration `dt`. -/
noncomputable def feCentralDiffResidual (M C K : Matrix I I ℝ) (dt : ℝ) (F U : ℤ → I → ℝ)
    (m : ℤ) : I → ℝ :=
  M *ᵥ NumericalAnalysis.centralSecondDiff dt U m +
    C *ᵥ NumericalAnalysis.centralFirstDiff dt U m + K *ᵥ U m - F m

/-- Vector-level definitional formula for `feCentralDiffResidual`. -/
lemma feCentralDiffResidual_def (M C K : Matrix I I ℝ) (dt : ℝ) (F U : ℤ → I → ℝ) (m : ℤ) :
    feCentralDiffResidual M C K dt F U m = M *ᵥ NumericalAnalysis.centralSecondDiff dt U m +
      C *ᵥ NumericalAnalysis.centralFirstDiff dt U m + K *ᵥ U m - F m := by rfl

/-- Componentwise evaluation of `feCentralDiffResidual` at degree of freedom `i`. -/
@[simp, grind =] lemma feCentralDiffResidual_apply (M C K : Matrix I I ℝ) (dt : ℝ)
    (F U : ℤ → I → ℝ) (m : ℤ) (i : I) : feCentralDiffResidual M C K dt F U m i =
      (M *ᵥ NumericalAnalysis.centralSecondDiff dt U m) i +
        (C *ᵥ NumericalAnalysis.centralFirstDiff dt U m) i + (K *ᵥ U m) i - F m i := by rfl

/-- Zero displacement and zero forcing yield zero `feCentralDiffResidual`. -/
theorem feCentralDiffResidual_zero (M C K : Matrix I I ℝ) (dt : ℝ) (m : ℤ) :
    feCentralDiffResidual M C K dt 0 0 m = 0 := by simp [feCentralDiffResidual_def]

/-- Additivity of `feCentralDiffResidual` in `(F, U)`. -/
theorem feCentralDiffResidual_add (M C K : Matrix I I ℝ) (dt : ℝ) (F₁ F₂ U₁ U₂ : ℤ → I → ℝ)
    (m : ℤ) : feCentralDiffResidual M C K dt (F₁ + F₂) (U₁ + U₂) m =
      feCentralDiffResidual M C K dt F₁ U₁ m + feCentralDiffResidual M C K dt F₂ U₂ m := by
  simp only [feCentralDiffResidual_def, NumericalAnalysis.centralSecondDiff_add,
    NumericalAnalysis.centralFirstDiff_add, Matrix.mulVec_add, Pi.add_apply]; abel

/-- Scalar homogeneity of `feCentralDiffResidual` in `(F, U)`. -/
theorem feCentralDiffResidual_smul (M C K : Matrix I I ℝ) (dt c : ℝ) (F U : ℤ → I → ℝ)
    (m : ℤ) : feCentralDiffResidual M C K dt (c • F) (c • U) m =
      c • feCentralDiffResidual M C K dt F U m := by
  simp only [feCentralDiffResidual_def, NumericalAnalysis.centralSecondDiff_smul,
    NumericalAnalysis.centralFirstDiff_smul, Matrix.mulVec_smul, Pi.smul_apply,
    smul_sub, smul_add]

/-- Finite-sum linearity of `feCentralDiffResidual` in `(F, U)`. -/
theorem feCentralDiffResidual_sum {ι : Type*} (s : Finset ι) (M C K : Matrix I I ℝ) (dt : ℝ)
    (F U : ι → ℤ → I → ℝ) (m : ℤ) :
    feCentralDiffResidual M C K dt (fun k ↦ ∑ a ∈ s, F a k) (fun k ↦ ∑ a ∈ s, U a k) m =
      ∑ a ∈ s, feCentralDiffResidual M C K dt (F a) (U a) m := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact feCentralDiffResidual_zero M C K dt m
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [← ih]
    exact feCentralDiffResidual_add M C K dt (F a) (fun k ↦ ∑ x ∈ s, F x k)
      (U a) (fun k ↦ ∑ x ∈ s, U x k) m

/-- Predicate expressing that `U` satisfies the central-difference discretized finite-element
equation at step `m` with time step `dt` and forcing `F`. -/
def IsCentralDiffFEStep (M C K : Matrix I I ℝ) (dt : ℝ) (F U : ℤ → I → ℝ) (m : ℤ) : Prop :=
  feCentralDiffResidual M C K dt F U m = 0

/-- Definitional unfolding of `IsCentralDiffFEStep`. -/
lemma isCentralDiffFEStep_def (M C K : Matrix I I ℝ) (dt : ℝ) (F U : ℤ → I → ℝ) (m : ℤ) :
    IsCentralDiffFEStep M C K dt F U m ↔ feCentralDiffResidual M C K dt F U m = 0 := by rfl

/-- Characterization of `IsCentralDiffFEStep`. -/
@[simp, grind =] lemma isCentralDiffFEStep_iff (M C K : Matrix I I ℝ) (dt : ℝ)
    (F U : ℤ → I → ℝ) (m : ℤ) :
    IsCentralDiffFEStep M C K dt F U m ↔ feCentralDiffResidual M C K dt F U m = 0 := by rfl

/-- The identically zero trajectory satisfies `IsCentralDiffFEStep` with zero forcing. -/
theorem IsCentralDiffFEStep.zero (M C K : Matrix I I ℝ) (dt : ℝ) (m : ℤ) :
    IsCentralDiffFEStep M C K dt 0 0 m := by
  rw [isCentralDiffFEStep_def, feCentralDiffResidual_zero]

/-- Additive superposition for `IsCentralDiffFEStep`. -/
theorem IsCentralDiffFEStep.add {M C K : Matrix I I ℝ} {dt : ℝ} {F₁ F₂ U₁ U₂ : ℤ → I → ℝ}
    {m : ℤ} (h₁ : IsCentralDiffFEStep M C K dt F₁ U₁ m)
    (h₂ : IsCentralDiffFEStep M C K dt F₂ U₂ m) :
    IsCentralDiffFEStep M C K dt (F₁ + F₂) (U₁ + U₂) m := by
  rw [isCentralDiffFEStep_def, feCentralDiffResidual_add]
  rw [isCentralDiffFEStep_def] at h₁ h₂; rw [h₁, h₂, add_zero]

/-- Scalar homogeneity for `IsCentralDiffFEStep`. -/
theorem IsCentralDiffFEStep.smul {M C K : Matrix I I ℝ} {dt : ℝ} {F U : ℤ → I → ℝ} {m : ℤ}
    (c : ℝ) (h : IsCentralDiffFEStep M C K dt F U m) :
    IsCentralDiffFEStep M C K dt (c • F) (c • U) m := by
  rw [isCentralDiffFEStep_def, feCentralDiffResidual_smul]
  rw [isCentralDiffFEStep_def] at h; rw [h, smul_zero]

/-- Finite-sum superposition for `IsCentralDiffFEStep`. -/
theorem IsCentralDiffFEStep.sum {ι : Type*} {s : Finset ι} {M C K : Matrix I I ℝ} {dt : ℝ}
    {F U : ι → ℤ → I → ℝ} {m : ℤ}
    (h : ∀ a ∈ s, IsCentralDiffFEStep M C K dt (F a) (U a) m) :
    IsCentralDiffFEStep M C K dt (fun k ↦ ∑ a ∈ s, F a k) (fun k ↦ ∑ a ∈ s, U a k) m := by
  rw [isCentralDiffFEStep_def, feCentralDiffResidual_sum]
  exact Finset.sum_eq_zero fun a ha ↦ (isCentralDiffFEStep_def M C K dt (F a) (U a) m).mp (h a ha)

private lemma mulVec_eq_iff_eq_inv_mulVec_of_posDef [DecidableEq I] {A : Matrix I I ℝ}
    (hA : A.PosDef) {y z : I → ℝ} : A *ᵥ y = z ↔ y = A⁻¹ *ᵥ z := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
  · rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]

/-- When damping vanishes (`C = 0`) and `M` is positive definite, `IsCentralDiffFEStep` is
equivalent to the explicit symmetric wave scheme `NumericalAnalysis.IsSymmetricWaveStep` with
spatial operator `Matrix.toLin' (-(M⁻¹ * K))` and negated mass-inverted forcing. -/
theorem isCentralDiffFEStep_zero_damping_iff_isSymmetricWaveStep [DecidableEq I]
    {M K : Matrix I I ℝ} (hM : M.PosDef) (dt : ℝ) (F U : ℤ → I → ℝ) (m : ℤ) :
    IsCentralDiffFEStep M 0 K dt F U m ↔
      NumericalAnalysis.IsSymmetricWaveStep (Matrix.toLin' (-(M⁻¹ * K))) 0 1 dt
        (fun k ↦ -(M⁻¹ *ᵥ F k)) U m := by
  rw [isCentralDiffFEStep_def, feCentralDiffResidual_def,
    NumericalAnalysis.isSymmetricWaveStep_def]
  simp only [Matrix.zero_mulVec, add_zero, sub_eq_zero, zero_smul, one_smul, zero_add,
    Matrix.toLin'_apply, Matrix.neg_mulVec, sub_neg_eq_add]
  have hmul : M *ᵥ NumericalAnalysis.centralSecondDiff dt U m + K *ᵥ U m = F m ↔
      M *ᵥ NumericalAnalysis.centralSecondDiff dt U m = F m - K *ᵥ U m :=
    ⟨eq_sub_of_add_eq, add_eq_of_eq_sub⟩
  rw [hmul, mulVec_eq_iff_eq_inv_mulVec_of_posDef hM, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  constructor <;> intro h <;> rw [h] <;> abel

/-- Exact standing-wave propagation for undamped finite-element eigenmodes: if `M.PosDef`,
`dt ≠ 0`, `|ω * dt| ≤ 2` (CFL admissibility), and `K *ᵥ u = ω ^ 2 • (M *ᵥ u)`, then the
dispersion-adjusted cosine trajectory satisfies `IsCentralDiffFEStep M 0 K dt 0` for every `m`. -/
theorem isCentralDiffFEStep_zero_damping_cos_smul {M K : Matrix I I ℝ} (hM : M.PosDef)
    {ω dt : ℝ} (hdt : dt ≠ 0) (hcfl : |ω * dt| ≤ 2) {u : I → ℝ}
    (hmode : K *ᵥ u = ω ^ 2 • (M *ᵥ u)) (m : ℤ) :
    let ωAdj := NumericalAnalysis.adjustedWaveFreq 0 1 ω dt
    IsCentralDiffFEStep M 0 K dt 0
      (fun k ↦ Real.cos (ωAdj * ((k : ℝ) * dt)) • u) m := by
  classical
  dsimp only
  have hcos : |NumericalAnalysis.waveDispersionCos 0 (1 - 2 * 0) ω dt| ≤ 1 := by
    simpa only [mul_zero, sub_zero] using
      (NumericalAnalysis.abs_waveDispersionCos_explicit_le_one_iff ω dt).mpr hcfl
  have hhelm : Matrix.toLin' (-(M⁻¹ * K)) u + ω ^ 2 • u = 0 := by
    rw [Matrix.toLin'_apply, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hmode, Matrix.mulVec_smul]
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit),
      Matrix.one_mulVec, neg_add_cancel]
  have hsym := NumericalAnalysis.isSymmetricWaveStep_cos_smul_of_helmholtz
    (L := Matrix.toLin' (-(M⁻¹ * K))) (αI := 0) (ω := ω) (dt := dt) (by norm_num) hdt hcos hhelm m
  have hsym0 : NumericalAnalysis.IsSymmetricWaveStep (Matrix.toLin' (-(M⁻¹ * K))) 0 1 dt
      (fun k ↦ -(M⁻¹ *ᵥ (0 : ℤ → I → ℝ) k))
      (fun k ↦ Real.cos (NumericalAnalysis.adjustedWaveFreq 0 1 ω dt * ((k : ℝ) * dt)) • u)
      m := by
    simpa only [mul_zero, sub_zero, smul_zero, Pi.zero_apply, Matrix.mulVec_zero, neg_zero] using
      hsym
  exact (isCentralDiffFEStep_zero_damping_iff_isSymmetricWaveStep hM dt 0 _ m).mpr hsym0

end SemiDiscreteAndCentralDiff

/-! ### Explicit Next-Step Operator and Unconditional Solvability -/

/-- Coefficient matrix multiplying `U (m + 1)` in the central-difference finite-element step:
`(1 / dt ^ 2) • M + (1 / (2 * dt)) • C`. -/
noncomputable def feNextStepMatrix {I : Type*} (M C : Matrix I I ℝ) (dt : ℝ) : Matrix I I ℝ :=
  (1 / dt ^ 2) • M + (1 / (2 * dt)) • C

/-- Matrix-level definitional formula for `feNextStepMatrix`. -/
lemma feNextStepMatrix_def {I : Type*} (M C : Matrix I I ℝ) (dt : ℝ) :
    feNextStepMatrix M C dt = (1 / dt ^ 2) • M + (1 / (2 * dt)) • C := by rfl

/-- Entrywise evaluation of `feNextStepMatrix`. -/
@[simp, grind =] lemma feNextStepMatrix_apply {I : Type*} (M C : Matrix I I ℝ) (dt : ℝ)
    (i j : I) :
    feNextStepMatrix M C dt i j = (1 / dt ^ 2) * M i j + (1 / (2 * dt)) * C i j := by rfl

/-- Right-hand side vector for retrieving `U (m + 1)` from `U m`, `U (m - 1)`, and `F m`. -/
noncomputable def feExplicitRhs {I : Type*} [Fintype I] (M C K : Matrix I I ℝ) (dt : ℝ)
    (F U : ℤ → I → ℝ) (m : ℤ) : I → ℝ :=
  F m + ((2 / dt ^ 2) • M - K) *ᵥ U m - ((1 / dt ^ 2) • M - (1 / (2 * dt)) • C) *ᵥ U (m - 1)

/-- Vector-level definitional formula for `feExplicitRhs`. -/
lemma feExplicitRhs_def {I : Type*} [Fintype I] (M C K : Matrix I I ℝ) (dt : ℝ)
    (F U : ℤ → I → ℝ) (m : ℤ) : feExplicitRhs M C K dt F U m = F m +
      ((2 / dt ^ 2) • M - K) *ᵥ U m - ((1 / dt ^ 2) • M - (1 / (2 * dt)) • C) *ᵥ U (m - 1) := by
  rfl

/-- Componentwise evaluation of `feExplicitRhs` at degree of freedom `i`. -/
@[simp, grind =] lemma feExplicitRhs_apply {I : Type*} [Fintype I] (M C K : Matrix I I ℝ)
    (dt : ℝ) (F U : ℤ → I → ℝ) (m : ℤ) (i : I) : feExplicitRhs M C K dt F U m i = F m i +
      (((2 / dt ^ 2) • M - K) *ᵥ U m) i -
      (((1 / dt ^ 2) • M - (1 / (2 * dt)) • C) *ᵥ U (m - 1)) i := by rfl

/-- Exact algebraic rewrite of `feCentralDiffResidual` in terms of `feNextStepMatrix` and
`feExplicitRhs` for nonzero time step `dt ≠ 0`. -/
theorem feCentralDiffResidual_eq_feNextStepMatrix_mulVec_sub {I : Type*} [Fintype I]
    (M C K : Matrix I I ℝ) {dt : ℝ} (hdt : dt ≠ 0) (F U : ℤ → I → ℝ) (m : ℤ) :
    feCentralDiffResidual M C K dt F U m =
      feNextStepMatrix M C dt *ᵥ U (m + 1) - feExplicitRhs M C K dt F U m := by
  have hdt2 : dt ^ 2 ≠ 0 := pow_ne_zero 2 hdt
  have h2dt : 2 * dt ≠ 0 := mul_ne_zero two_ne_zero hdt
  rw [feCentralDiffResidual_def, feNextStepMatrix_def, feExplicitRhs_def,
    NumericalAnalysis.centralSecondDiff_def, NumericalAnalysis.centralFirstDiff_def]
  simp only [Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_sub]
  ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hdt2, h2dt]; ring

/-- Equivalence between `IsCentralDiffFEStep` and the linear next-step equation
`feNextStepMatrix M C dt *ᵥ U (m + 1) = feExplicitRhs M C K dt F U m` for `dt ≠ 0`. -/
theorem isCentralDiffFEStep_iff_feNextStepMatrix {I : Type*} [Fintype I]
    (M C K : Matrix I I ℝ) {dt : ℝ} (hdt : dt ≠ 0) (F U : ℤ → I → ℝ) (m : ℤ) :
    IsCentralDiffFEStep M C K dt F U m ↔
      feNextStepMatrix M C dt *ᵥ U (m + 1) = feExplicitRhs M C K dt F U m := by
  rw [isCentralDiffFEStep_def, feCentralDiffResidual_eq_feNextStepMatrix_mulVec_sub M C K hdt,
    sub_eq_zero]

/-- Positive definiteness of `feNextStepMatrix M C dt` when `M.PosDef`, `C.PosSemidef`, `0 < dt`.
-/
theorem posDef_feNextStepMatrix {I : Type*} {M C : Matrix I I ℝ} (hM : M.PosDef)
    (hC : C.PosSemidef) {dt : ℝ} (hdt : 0 < dt) : (feNextStepMatrix M C dt).PosDef := by
  rw [feNextStepMatrix_def]
  exact (hM.smul (by positivity)).add_posSemidef (hC.smul (by positivity))

/-- Invertibility of `feNextStepMatrix M C dt` for `M.PosDef`, `C.PosSemidef`, and `0 < dt`. -/
theorem isUnit_feNextStepMatrix {I : Type*} [Fintype I] [DecidableEq I] {M C : Matrix I I ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) {dt : ℝ} (hdt : 0 < dt) :
    IsUnit (feNextStepMatrix M C dt) := (posDef_feNextStepMatrix hM hC hdt).isUnit

/-- Nonvanishing determinant of `feNextStepMatrix M C dt` for `M.PosDef`, `C.PosSemidef`,
`0 < dt`. -/
theorem det_feNextStepMatrix_ne_zero {I : Type*} [Fintype I] [DecidableEq I]
    {M C : Matrix I I ℝ} (hM : M.PosDef) (hC : C.PosSemidef) {dt : ℝ} (hdt : 0 < dt) :
    (feNextStepMatrix M C dt).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_feNextStepMatrix hM hC hdt)).ne_zero

/-- Complexified positive definiteness of `(feNextStepMatrix M C dt).map Complex.ofReal`. -/
theorem posDef_feNextStepMatrix_map_ofReal {I : Type*} [Finite I] {M C : Matrix I I ℝ}
    (hM : M.PosDef) (hC : C.PosSemidef) {dt : ℝ} (hdt : 0 < dt) :
    ((feNextStepMatrix M C dt).map Complex.ofReal).PosDef := by
  have := Fintype.ofFinite I
  set A := feNextStepMatrix M C dt
  have hA : A.PosDef := posDef_feNextStepMatrix hM hC hdt
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hA.isHermitian.map_ofReal fun x hx ↦ ?_
  let xr : I → ℝ := fun i ↦ (x i).re
  let xi : I → ℝ := fun i ↦ (x i).im
  have hre : (star x ⬝ᵥ ((A.map Complex.ofReal) *ᵥ x)).re =
      star xr ⬝ᵥ (A *ᵥ xr) + star xi ⬝ᵥ (A *ᵥ xi) := by
    have hL : (star x ⬝ᵥ ((A.map Complex.ofReal) *ᵥ x)).re =
        ∑ i : I, ∑ j : I,
          ((x i).re * (A i j * (x j).re) + (x i).im * (A i j * (x j).im)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.re_sum, Finset.mul_sum,
        Pi.star_apply, RCLike.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hR : star xr ⬝ᵥ (A *ᵥ xr) + star xi ⬝ᵥ (A *ᵥ xi) =
        (∑ i : I, ∑ j : I, (x i).re * (A i j * (x j).re)) +
          ∑ i : I, ∑ j : I, (x i).im * (A i j * (x j).im) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum, xr, xi]
    rw [hL, hR, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
  have him : (star x ⬝ᵥ ((A.map Complex.ofReal) *ᵥ x)).im = 0 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.im_sum, Finset.mul_sum,
      Pi.star_apply, RCLike.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero]
    have hswap : (∑ i : I, ∑ j : I, (x i).re * (A i j * (x j).im)) =
        ∑ i : I, ∑ j : I, (x i).im * (A i j * (x j).re) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : A j i = A i j := by
        simpa [Matrix.conjTranspose_apply, star_trivial] using
          congrFun (congrFun hA.isHermitian.eq i) j
      rw [hij]; ring
    calc
      ∑ i : I, ∑ j : I, ((x i).re * (A i j * (x j).im) + -(x i).im * (A i j * (x j).re))
        = (∑ i : I, ∑ j : I, (x i).re * (A i j * (x j).im)) -
            ∑ i : I, ∑ j : I, (x i).im * (A i j * (x j).re) := by
          simp only [Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
      _ = 0 := sub_eq_zero.mpr hswap
  have hval : star x ⬝ᵥ ((A.map Complex.ofReal) *ᵥ x) =
      ((star xr ⬝ᵥ (A *ᵥ xr) + star xi ⬝ᵥ (A *ᵥ xi) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hre, him]
  rw [hval, Complex.zero_lt_real]
  have hxri : xr ≠ 0 ∨ xi ≠ 0 := by
    by_contra! h0
    apply hx; funext i
    refine Complex.ext ?_ ?_
    · simpa [xr] using congrFun h0.1 i
    · simpa [xi] using congrFun h0.2 i
  rcases hxri with hxr | hxi
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hxr)
      (hA.posSemidef.dotProduct_mulVec_nonneg xi)
  · exact add_pos_of_nonneg_of_pos (hA.posSemidef.dotProduct_mulVec_nonneg xr)
      (hA.dotProduct_mulVec_pos hxi)

/-- Complexified invertibility of `(feNextStepMatrix M C dt).map Complex.ofReal`. -/
theorem isUnit_feNextStepMatrix_map_ofReal {I : Type*} [Fintype I] [DecidableEq I]
    {M C : Matrix I I ℝ} (hM : M.PosDef) (hC : C.PosSemidef) {dt : ℝ} (hdt : 0 < dt) :
    IsUnit ((feNextStepMatrix M C dt).map Complex.ofReal) :=
  (posDef_feNextStepMatrix_map_ofReal hM hC hdt).isUnit

/-- Spatially graded element-wise stiffness-proportional damping matrix `∑ e, α e • Ke e`,
where `α e ≥ 0` is the damping weight on element `e` (zero in the interior domain and gradually
introduced across the absorbing layers) and `Ke e` is the element stiffness matrix. -/
noncomputable def gradedStiffnessDamping {E I : Type*} [Fintype E]
    (α : E → ℝ) (Ke : E → Matrix I I ℝ) : Matrix I I ℝ :=
  ∑ e : E, α e • Ke e

/-- Matrix-level definitional formula for `gradedStiffnessDamping`. -/
lemma gradedStiffnessDamping_def {E I : Type*} [Fintype E]
    (α : E → ℝ) (Ke : E → Matrix I I ℝ) :
    gradedStiffnessDamping α Ke = ∑ e : E, α e • Ke e := by rfl

/-- Entrywise evaluation of `gradedStiffnessDamping`. -/
@[simp, grind =] lemma gradedStiffnessDamping_apply {E I : Type*} [Fintype E]
    (α : E → ℝ) (Ke : E → Matrix I I ℝ) (i j : I) :
    gradedStiffnessDamping α Ke i j = ∑ e : E, α e * Ke e i j := by
  simp [gradedStiffnessDamping_def, Matrix.sum_apply]

/-- Specializing `gradedStiffnessDamping` to a uniform scalar `fun _ ↦ α` recovers
`α • ∑ e, Ke e`. -/
theorem gradedStiffnessDamping_const {E I : Type*} [Fintype E]
    (α : ℝ) (Ke : E → Matrix I I ℝ) :
    gradedStiffnessDamping (fun _ ↦ α) Ke = α • ∑ e : E, Ke e := by
  rw [gradedStiffnessDamping_def, Finset.smul_sum]

/-- Elements outside the absorbing layer (`α e = 0`) contribute zero to
`gradedStiffnessDamping`. -/
theorem gradedStiffnessDamping_eq_sum_filter {E I : Type*} [Fintype E]
    (α : E → ℝ) (Ke : E → Matrix I I ℝ) {absorbing : Finset E}
    (hzero : ∀ e, e ∉ absorbing → α e = 0) :
    gradedStiffnessDamping α Ke = ∑ e ∈ absorbing, α e • Ke e := by
  rw [gradedStiffnessDamping_def]
  exact (Finset.sum_subset (Finset.subset_univ absorbing) fun e _ he ↦ by
    rw [hzero e he, zero_smul]).symm

/-- Assembling a positive semidefinite local element stiffness matrix `Kloc` via a gather map
`P : Matrix L I ℝ` yields a positive semidefinite global-DOF contribution `Pᵀ * Kloc * P`. -/
theorem posSemidef_assembledElementStiffness {L I : Type*} [Fintype L]
    {Kloc : Matrix L L ℝ} (hKloc : Kloc.PosSemidef) (P : Matrix L I ℝ) :
    (Pᵀ * Kloc * P).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hKloc.conjTranspose_mul_mul_same P

/-- Positive semidefiniteness of spatially graded element-wise stiffness-proportional damping
`gradedStiffnessDamping α Ke = ∑ e, α e • Ke e` when each element stiffness matrix `Ke e` is
positive semidefinite and every element damping weight satisfies `0 ≤ α e`. -/
theorem posSemidef_stiffnessDamping {E I : Type*} [Fintype E]
    {α : E → ℝ} {Ke : E → Matrix I I ℝ}
    (hK : ∀ e : E, (Ke e).PosSemidef) (hα : ∀ e : E, 0 ≤ α e) :
    (gradedStiffnessDamping α Ke).PosSemidef := by
  rw [gradedStiffnessDamping_def]
  exact Matrix.posSemidef_sum Finset.univ fun e _ ↦ (hK e).smul (hα e)

/-- Positive definiteness of `feNextStepMatrix M (gradedStiffnessDamping α Ke) dt` under
spatially graded element-wise stiffness-proportional absorbing-layer damping with `M.PosDef`,
`∀ e, (Ke e).PosSemidef`, `∀ e, 0 ≤ α e`, and `0 < dt`. -/
theorem posDef_feNextStepMatrix_stiffnessDamping {E I : Type*} [Fintype E]
    {M : Matrix I I ℝ} {α : E → ℝ} {Ke : E → Matrix I I ℝ}
    (hM : M.PosDef) (hK : ∀ e : E, (Ke e).PosSemidef) (hα : ∀ e : E, 0 ≤ α e)
    {dt : ℝ} (hdt : 0 < dt) :
    (feNextStepMatrix M (gradedStiffnessDamping α Ke) dt).PosDef :=
  posDef_feNextStepMatrix hM (posSemidef_stiffnessDamping hK hα) hdt

/-- Invertibility of `feNextStepMatrix M (gradedStiffnessDamping α Ke) dt` under spatially
graded element-wise stiffness-proportional absorbing-layer damping with `M.PosDef`,
`∀ e, (Ke e).PosSemidef`, `∀ e, 0 ≤ α e`, and `0 < dt`. -/
theorem isUnit_feNextStepMatrix_stiffnessDamping {E I : Type*} [Fintype E]
    [Fintype I] [DecidableEq I] {M : Matrix I I ℝ} {α : E → ℝ} {Ke : E → Matrix I I ℝ}
    (hM : M.PosDef) (hK : ∀ e : E, (Ke e).PosSemidef) (hα : ∀ e : E, 0 ≤ α e)
    {dt : ℝ} (hdt : 0 < dt) :
    IsUnit (feNextStepMatrix M (gradedStiffnessDamping α Ke) dt) :=
  (posDef_feNextStepMatrix_stiffnessDamping hM hK hα hdt).isUnit

/-- Absorbing-layer spatial grading from a depth profile `profile : ℝ → ℝ` (`profile r = 0` for
`r ≤ 0`, `0 ≤ profile r` for `0 ≤ r`, monotone on `[0, ∞)`): interior elements (`depth e ≤ 0`)
receive zero damping, deeper absorbing-layer elements receive monotonically nondecreasing damping,
and both `gradedStiffnessDamping (fun e ↦ profile (depth e)) Ke` is positive semidefinite and
`feNextStepMatrix` is positive definite. -/
theorem posDef_feNextStepMatrix_absorbingLayerProfile {E I : Type*} [Fintype E]
    {M : Matrix I I ℝ} {Ke : E → Matrix I I ℝ} {profile : ℝ → ℝ} (depth : E → ℝ)
    (hM : M.PosDef) (hK : ∀ e : E, (Ke e).PosSemidef)
    (hzero : ∀ r ≤ 0, profile r = 0) (hnonneg : ∀ r, 0 ≤ r → 0 ≤ profile r)
    (hmono : MonotoneOn profile (Set.Ici 0)) {dt : ℝ} (hdt : 0 < dt) :
    (∀ e : E, depth e ≤ 0 → profile (depth e) = 0) ∧
      (∀ e₁ e₂ : E, 0 ≤ depth e₁ → depth e₁ ≤ depth e₂ →
        profile (depth e₁) ≤ profile (depth e₂)) ∧
      (gradedStiffnessDamping (fun e ↦ profile (depth e)) Ke).PosSemidef ∧
      (feNextStepMatrix M (gradedStiffnessDamping (fun e ↦ profile (depth e)) Ke) dt).PosDef := by
  have hα : ∀ e : E, 0 ≤ profile (depth e) := fun e ↦ by
    by_cases he : 0 ≤ depth e
    · exact hnonneg _ he
    · rw [hzero _ (le_of_not_ge he)]
  refine ⟨fun e he ↦ hzero _ he, fun e₁ e₂ h₁ h₁₂ ↦ hmono h₁ (h₁.trans h₁₂) h₁₂,
    posSemidef_stiffnessDamping hK hα,
    posDef_feNextStepMatrix_stiffnessDamping hM hK hα hdt⟩

/-- Unique next-step retrieval: when `M.PosDef`, `C.PosSemidef`, and `0 < dt`, any solution
satisfying `IsCentralDiffFEStep M C K dt F U m` uniquely determines `U (m + 1)`. -/
theorem eq_inv_feNextStepMatrix_mulVec_of_isCentralDiffFEStep {I : Type*} [Fintype I]
    [DecidableEq I] {M C K : Matrix I I ℝ} (hM : M.PosDef) (hC : C.PosSemidef) {dt : ℝ}
    (hdt : 0 < dt) {F U : ℤ → I → ℝ} {m : ℤ} (hstep : IsCentralDiffFEStep M C K dt F U m) :
    U (m + 1) = (feNextStepMatrix M C dt)⁻¹ *ᵥ feExplicitRhs M C K dt F U m := by
  rw [isCentralDiffFEStep_iff_feNextStepMatrix M C K hdt.ne'] at hstep
  exact (mulVec_eq_iff_eq_inv_mulVec_of_posDef (posDef_feNextStepMatrix hM hC hdt)).mp hstep

/-- Exact characterization of `IsCentralDiffFEStep` as explicit next-step update for `U (m + 1)`.
-/
theorem isCentralDiffFEStep_iff_eq_inv_feNextStepMatrix_mulVec {I : Type*} [Fintype I]
    [DecidableEq I] {M C K : Matrix I I ℝ} (hM : M.PosDef) (hC : C.PosSemidef) {dt : ℝ}
    (hdt : 0 < dt) (F U : ℤ → I → ℝ) (m : ℤ) : IsCentralDiffFEStep M C K dt F U m ↔
      U (m + 1) = (feNextStepMatrix M C dt)⁻¹ *ᵥ feExplicitRhs M C K dt F U m := by
  rw [isCentralDiffFEStep_iff_feNextStepMatrix M C K hdt.ne',
    mulVec_eq_iff_eq_inv_mulVec_of_posDef (posDef_feNextStepMatrix hM hC hdt)]

/-! ### FE Mesh Refinement and Absorbing-Layer Thickness Bounds -/

/-- Bulk wavelength `λ = c / f` associated with wave speed `c` and frequency `f`. -/
noncomputable def bulkWavelength (c f : ℝ) : ℝ := c / f

/-- Function-level definitional formula for `bulkWavelength`. -/
lemma bulkWavelength_def (c : ℝ) : bulkWavelength c = fun f ↦ c / f := by rfl

/-- Pointwise evaluation of `bulkWavelength`. -/
@[simp, grind =] lemma bulkWavelength_apply (c f : ℝ) : bulkWavelength c f = c / f := by rfl

/-- Positivity of `bulkWavelength c f` when `0 < c` and `0 < f`. -/
theorem bulkWavelength_pos {c f : ℝ} (hc : 0 < c) (hf : 0 < f) : 0 < bulkWavelength c f :=
  div_pos hc hf

/-- Monotonicity of `bulkWavelength c f` in wave speed `c` when `0 < f`. -/
theorem bulkWavelength_le_bulkWavelength {c₁ c₂ f : ℝ} (hc : c₁ ≤ c₂) (hf : 0 < f) :
    bulkWavelength c₁ f ≤ bulkWavelength c₂ f := div_le_div_of_nonneg_right hc hf.le

/-- Minimum bulk wave speed across the waveguide core and both exterior half-spaces. -/
noncomputable def minBulkSpeed (w : SandwichedWaveguide) : ℝ :=
  min w.core.pWaveSpeed (min w.core.sWaveSpeed (min w.halfSpace₁.pWaveSpeed
    (min w.halfSpace₁.sWaveSpeed (min w.halfSpace₂.pWaveSpeed w.halfSpace₂.sWaveSpeed))))

/-- Function-level definitional formula for `minBulkSpeed`. -/
lemma minBulkSpeed_def : minBulkSpeed = fun w : SandwichedWaveguide ↦
    min w.core.pWaveSpeed (min w.core.sWaveSpeed (min w.halfSpace₁.pWaveSpeed
      (min w.halfSpace₁.sWaveSpeed (min w.halfSpace₂.pWaveSpeed w.halfSpace₂.sWaveSpeed)))) := by
  rfl

/-- Pointwise evaluation of `minBulkSpeed`. -/
@[simp, grind =] lemma minBulkSpeed_apply (w : SandwichedWaveguide) : minBulkSpeed w =
    min w.core.pWaveSpeed (min w.core.sWaveSpeed (min w.halfSpace₁.pWaveSpeed
      (min w.halfSpace₁.sWaveSpeed (min w.halfSpace₂.pWaveSpeed w.halfSpace₂.sWaveSpeed)))) := by
  rfl

/-- Maximum bulk wave speed across the waveguide core and both exterior half-spaces. -/
noncomputable def maxBulkSpeed (w : SandwichedWaveguide) : ℝ :=
  max w.core.pWaveSpeed (max w.core.sWaveSpeed (max w.halfSpace₁.pWaveSpeed
    (max w.halfSpace₁.sWaveSpeed (max w.halfSpace₂.pWaveSpeed w.halfSpace₂.sWaveSpeed))))

/-- Function-level definitional formula for `maxBulkSpeed`. -/
lemma maxBulkSpeed_def : maxBulkSpeed = fun w : SandwichedWaveguide ↦
    max w.core.pWaveSpeed (max w.core.sWaveSpeed (max w.halfSpace₁.pWaveSpeed
      (max w.halfSpace₁.sWaveSpeed (max w.halfSpace₂.pWaveSpeed w.halfSpace₂.sWaveSpeed)))) := by
  rfl

/-- Pointwise evaluation of `maxBulkSpeed`. -/
@[simp, grind =] lemma maxBulkSpeed_apply (w : SandwichedWaveguide) : maxBulkSpeed w =
    max w.core.pWaveSpeed (max w.core.sWaveSpeed (max w.halfSpace₁.pWaveSpeed
      (max w.halfSpace₁.sWaveSpeed (max w.halfSpace₂.pWaveSpeed w.halfSpace₂.sWaveSpeed)))) := by
  rfl

/-- Strict positivity of `minBulkSpeed w`. -/
theorem minBulkSpeed_pos (w : SandwichedWaveguide) : 0 < minBulkSpeed w := by
  rw [minBulkSpeed_apply]
  exact lt_min w.core.pWaveSpeed_pos (lt_min w.core.sWaveSpeed_pos
    (lt_min w.halfSpace₁.pWaveSpeed_pos (lt_min w.halfSpace₁.sWaveSpeed_pos
      (lt_min w.halfSpace₂.pWaveSpeed_pos w.halfSpace₂.sWaveSpeed_pos))))

/-- Strict positivity of `maxBulkSpeed w`. -/
theorem maxBulkSpeed_pos (w : SandwichedWaveguide) : 0 < maxBulkSpeed w := by
  rw [maxBulkSpeed_apply]; exact lt_max_of_lt_left w.core.pWaveSpeed_pos

/-- Lower bounds showing `minBulkSpeed w` is at most each of the six bulk wave speeds. -/
theorem minBulkSpeed_le_all (w : SandwichedWaveguide) :
    minBulkSpeed w ≤ w.core.pWaveSpeed ∧ minBulkSpeed w ≤ w.core.sWaveSpeed ∧
      minBulkSpeed w ≤ w.halfSpace₁.pWaveSpeed ∧ minBulkSpeed w ≤ w.halfSpace₁.sWaveSpeed ∧
      minBulkSpeed w ≤ w.halfSpace₂.pWaveSpeed ∧ minBulkSpeed w ≤ w.halfSpace₂.sWaveSpeed := by
  rw [minBulkSpeed_apply]
  exact ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))),
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))),
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))⟩

/-- Upper bounds showing `maxBulkSpeed w` dominates all six bulk wave speeds. -/
theorem all_le_maxBulkSpeed (w : SandwichedWaveguide) :
    w.core.pWaveSpeed ≤ maxBulkSpeed w ∧ w.core.sWaveSpeed ≤ maxBulkSpeed w ∧
      w.halfSpace₁.pWaveSpeed ≤ maxBulkSpeed w ∧ w.halfSpace₁.sWaveSpeed ≤ maxBulkSpeed w ∧
      w.halfSpace₂.pWaveSpeed ≤ maxBulkSpeed w ∧ w.halfSpace₂.sWaveSpeed ≤ maxBulkSpeed w := by
  rw [maxBulkSpeed_apply]
  exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))),
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))),
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))⟩

/-- Ordering `minBulkSpeed w ≤ maxBulkSpeed w`. -/
theorem minBulkSpeed_le_maxBulkSpeed (w : SandwichedWaveguide) :
    minBulkSpeed w ≤ maxBulkSpeed w := (minBulkSpeed_le_all w).1.trans (all_le_maxBulkSpeed w).1

/-- Shortest bulk wavelength `λ_min = minBulkSpeed w / f` across the three media. -/
noncomputable def minBulkWavelength (w : SandwichedWaveguide) (f : ℝ) : ℝ :=
  bulkWavelength (minBulkSpeed w) f

/-- Function-level definitional formula for `minBulkWavelength`. -/
lemma minBulkWavelength_def (w : SandwichedWaveguide) :
    minBulkWavelength w = fun f ↦ bulkWavelength (minBulkSpeed w) f := by rfl

/-- Pointwise evaluation of `minBulkWavelength`. -/
@[simp, grind =] lemma minBulkWavelength_apply (w : SandwichedWaveguide) (f : ℝ) :
    minBulkWavelength w f = bulkWavelength (minBulkSpeed w) f := by rfl

/-- Longest bulk wavelength `λ_max = maxBulkSpeed w / f` across the three media. -/
noncomputable def maxBulkWavelength (w : SandwichedWaveguide) (f : ℝ) : ℝ :=
  bulkWavelength (maxBulkSpeed w) f

/-- Function-level definitional formula for `maxBulkWavelength`. -/
lemma maxBulkWavelength_def (w : SandwichedWaveguide) :
    maxBulkWavelength w = fun f ↦ bulkWavelength (maxBulkSpeed w) f := by rfl

/-- Pointwise evaluation of `maxBulkWavelength`. -/
@[simp, grind =] lemma maxBulkWavelength_apply (w : SandwichedWaveguide) (f : ℝ) :
    maxBulkWavelength w f = bulkWavelength (maxBulkSpeed w) f := by rfl

/-- Finite-element spatial mesh step `dx = λ_min / 30` from the shortest bulk wavelength. -/
noncomputable def feMeshStep (w : SandwichedWaveguide) (f : ℝ) : ℝ := minBulkWavelength w f / 30

/-- Function-level definitional formula for `feMeshStep`. -/
lemma feMeshStep_def (w : SandwichedWaveguide) :
    feMeshStep w = fun f ↦ minBulkWavelength w f / 30 := by rfl

/-- Pointwise evaluation of `feMeshStep`. -/
@[simp, grind =] lemma feMeshStep_apply (w : SandwichedWaveguide) (f : ℝ) :
    feMeshStep w f = minBulkWavelength w f / 30 := by rfl

/-- Stiffness-reducing absorbing-layer thickness `4 * λ_max` equal to four longest bulk
wavelengths. -/
noncomputable def absorbingLayerThickness (w : SandwichedWaveguide) (f : ℝ) : ℝ :=
  4 * maxBulkWavelength w f

/-- Function-level definitional formula for `absorbingLayerThickness`. -/
lemma absorbingLayerThickness_def (w : SandwichedWaveguide) :
    absorbingLayerThickness w = fun f ↦ 4 * maxBulkWavelength w f := by rfl

/-- Pointwise evaluation of `absorbingLayerThickness`. -/
@[simp, grind =] lemma absorbingLayerThickness_apply (w : SandwichedWaveguide) (f : ℝ) :
    absorbingLayerThickness w f = 4 * maxBulkWavelength w f := by rfl

/-- Positivity of `minBulkWavelength w f` for `0 < f`. -/
theorem minBulkWavelength_pos (w : SandwichedWaveguide) {f : ℝ} (hf : 0 < f) :
    0 < minBulkWavelength w f := bulkWavelength_pos (minBulkSpeed_pos w) hf

/-- Positivity of `maxBulkWavelength w f` for `0 < f`. -/
theorem maxBulkWavelength_pos (w : SandwichedWaveguide) {f : ℝ} (hf : 0 < f) :
    0 < maxBulkWavelength w f := bulkWavelength_pos (maxBulkSpeed_pos w) hf

/-- Positivity of `feMeshStep w f` for `0 < f`. -/
theorem feMeshStep_pos (w : SandwichedWaveguide) {f : ℝ} (hf : 0 < f) : 0 < feMeshStep w f := by
  rw [feMeshStep_apply]; exact div_pos (minBulkWavelength_pos w hf) (by norm_num)

/-- Positivity of `absorbingLayerThickness w f` for `0 < f`. -/
theorem absorbingLayerThickness_pos (w : SandwichedWaveguide) {f : ℝ} (hf : 0 < f) :
    0 < absorbingLayerThickness w f := by
  rw [absorbingLayerThickness_apply]; exact mul_pos (by norm_num) (maxBulkWavelength_pos w hf)

/-- Uniform mesh-resolution bound `feMeshStep w f ≤ bulkWavelength c f / 30` for
`minBulkSpeed w ≤ c` and `0 < f`. -/
theorem feMeshStep_le_div_thirty {w : SandwichedWaveguide} {c f : ℝ}
    (hc : minBulkSpeed w ≤ c) (hf : 0 < f) : feMeshStep w f ≤ bulkWavelength c f / 30 := by
  rw [feMeshStep_apply, minBulkWavelength_apply]
  exact div_le_div_of_nonneg_right (bulkWavelength_le_bulkWavelength hc hf) (by norm_num)

/-- Uniform absorbing-layer bound `4 * bulkWavelength c f ≤ absorbingLayerThickness w f` for
`c ≤ maxBulkSpeed w` and `0 < f`. -/
theorem four_mul_bulkWavelength_le_absorbingLayerThickness {w : SandwichedWaveguide} {c f : ℝ}
    (hc : c ≤ maxBulkSpeed w) (hf : 0 < f) :
    4 * bulkWavelength c f ≤ absorbingLayerThickness w f := by
  rw [absorbingLayerThickness_apply, maxBulkWavelength_apply]
  exact mul_le_mul_of_nonneg_left (bulkWavelength_le_bulkWavelength hc hf) (by norm_num)

/-- Uniform mesh-resolution bounds `feMeshStep w f ≤ bulkWavelength c f / 30` across all six
bulk speeds (`c_l, c_t` in the core and both exterior half-spaces) when `0 < f`. -/
theorem feMeshStep_le_all_bulkWavelength_div_thirty (w : SandwichedWaveguide) {f : ℝ}
    (hf : 0 < f) : feMeshStep w f ≤ bulkWavelength w.core.pWaveSpeed f / 30 ∧
      feMeshStep w f ≤ bulkWavelength w.core.sWaveSpeed f / 30 ∧
      feMeshStep w f ≤ bulkWavelength w.halfSpace₁.pWaveSpeed f / 30 ∧
      feMeshStep w f ≤ bulkWavelength w.halfSpace₁.sWaveSpeed f / 30 ∧
      feMeshStep w f ≤ bulkWavelength w.halfSpace₂.pWaveSpeed f / 30 ∧
      feMeshStep w f ≤ bulkWavelength w.halfSpace₂.sWaveSpeed f / 30 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := minBulkSpeed_le_all w
  exact ⟨feMeshStep_le_div_thirty h1 hf, feMeshStep_le_div_thirty h2 hf,
    feMeshStep_le_div_thirty h3 hf, feMeshStep_le_div_thirty h4 hf,
    feMeshStep_le_div_thirty h5 hf, feMeshStep_le_div_thirty h6 hf⟩

/-- Uniform absorbing-layer bounds `4 * bulkWavelength c f ≤ absorbingLayerThickness w f` across
all six bulk speeds (`c_l, c_t` in the core and both exterior half-spaces) when `0 < f`. -/
theorem four_mul_all_bulkWavelength_le_absorbingLayerThickness (w : SandwichedWaveguide)
    {f : ℝ} (hf : 0 < f) :
    4 * bulkWavelength w.core.pWaveSpeed f ≤ absorbingLayerThickness w f ∧
      4 * bulkWavelength w.core.sWaveSpeed f ≤ absorbingLayerThickness w f ∧
      4 * bulkWavelength w.halfSpace₁.pWaveSpeed f ≤ absorbingLayerThickness w f ∧
      4 * bulkWavelength w.halfSpace₁.sWaveSpeed f ≤ absorbingLayerThickness w f ∧
      4 * bulkWavelength w.halfSpace₂.pWaveSpeed f ≤ absorbingLayerThickness w f ∧
      4 * bulkWavelength w.halfSpace₂.sWaveSpeed f ≤ absorbingLayerThickness w f := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := all_le_maxBulkSpeed w
  exact ⟨four_mul_bulkWavelength_le_absorbingLayerThickness h1 hf,
    four_mul_bulkWavelength_le_absorbingLayerThickness h2 hf,
    four_mul_bulkWavelength_le_absorbingLayerThickness h3 hf,
    four_mul_bulkWavelength_le_absorbingLayerThickness h4 hf,
    four_mul_bulkWavelength_le_absorbingLayerThickness h5 hf,
    four_mul_bulkWavelength_le_absorbingLayerThickness h6 hf⟩

/-! ### Epoxy–Aluminium Benchmark Parameters and Fin 2 Sharpness Witness -/

/-- Minimum bulk wave speed `1.1` m/ms (`11 / 10`) in `epoxyAluminiumWaveguide` (epoxy shear). -/
theorem minBulkSpeed_epoxyAluminiumWaveguide :
    minBulkSpeed epoxyAluminiumWaveguide = 11 / 10 := by
  simp only [minBulkSpeed_apply, epoxyAluminiumWaveguide_core, epoxyAluminiumWaveguide_halfSpace₁,
    epoxyAluminiumWaveguide_halfSpace₂, epoxyMedium_pWaveSpeed, epoxyMedium_sWaveSpeed,
    aluminiumMedium_pWaveSpeed, aluminiumMedium_sWaveSpeed]; norm_num

/-- Maximum bulk wave speed `6.33` m/ms (`633 / 100`) in `epoxyAluminiumWaveguide`. -/
theorem maxBulkSpeed_epoxyAluminiumWaveguide :
    maxBulkSpeed epoxyAluminiumWaveguide = 633 / 100 := by
  simp only [maxBulkSpeed_apply, epoxyAluminiumWaveguide_core, epoxyAluminiumWaveguide_halfSpace₁,
    epoxyAluminiumWaveguide_halfSpace₂, epoxyMedium_pWaveSpeed, epoxyMedium_sWaveSpeed,
    aluminiumMedium_pWaveSpeed, aluminiumMedium_sWaveSpeed]; norm_num

/-- Multi-modal finite-element mesh step `dx = 11 / 1200` mm at `f = 4` MHz for
`epoxyAluminiumWaveguide`. -/
theorem feMeshStep_epoxyAluminiumWaveguide_four :
    feMeshStep epoxyAluminiumWaveguide 4 = 11 / 1200 := by
  rw [feMeshStep_apply, minBulkWavelength_apply, bulkWavelength_apply,
    minBulkSpeed_epoxyAluminiumWaveguide]; norm_num

/-- Multi-modal absorbing-layer thickness `4 * λ_max = 633 / 100` mm at `f = 4` MHz for
`epoxyAluminiumWaveguide`. -/
theorem absorbingLayerThickness_epoxyAluminiumWaveguide_four :
    absorbingLayerThickness epoxyAluminiumWaveguide 4 = 633 / 100 := by
  rw [absorbingLayerThickness_apply, maxBulkWavelength_apply, bulkWavelength_apply,
    maxBulkSpeed_epoxyAluminiumWaveguide]; norm_num

/-- Multi-modal finite-element domain cross-section (excluding absorbing layers): `1` mm epoxy
core plus two `5` mm aluminium layers gives `11` mm total thickness by `100` mm length. -/
theorem epoxyAluminiumWaveguide_multimodal_domain :
    epoxyAluminiumWaveguide.thickness + 2 * (5 : ℝ) = 11 ∧ (0 : ℝ) < 100 ∧
      (epoxyAluminiumWaveguide.thickness + 2 * (5 : ℝ)) * 100 = 1100 := by
  rw [epoxyAluminiumWaveguide_thickness]; norm_num

/-- Positivity of `feMeshStep` and `absorbingLayerThickness` at `f = 1.03` MHz (`103 / 100`). -/
theorem feMeshStep_epoxyAluminiumWaveguide_shearLeaky_pos :
    0 < feMeshStep epoxyAluminiumWaveguide (103 / 100) ∧
      0 < absorbingLayerThickness epoxyAluminiumWaveguide (103 / 100) :=
  ⟨feMeshStep_pos epoxyAluminiumWaveguide (by norm_num),
    absorbingLayerThickness_pos epoxyAluminiumWaveguide (by norm_num)⟩

/-- Positivity of `feMeshStep` and `absorbingLayerThickness` at `f = 3.53` MHz (`353 / 100`). -/
theorem feMeshStep_epoxyAluminiumWaveguide_nonRadiating_pos :
    0 < feMeshStep epoxyAluminiumWaveguide (353 / 100) ∧
      0 < absorbingLayerThickness epoxyAluminiumWaveguide (353 / 100) :=
  ⟨feMeshStep_pos epoxyAluminiumWaveguide (by norm_num),
    absorbingLayerThickness_pos epoxyAluminiumWaveguide (by norm_num)⟩

/-- Concrete `Fin 2` central-difference finite-element witness and mass-positivity sharpness:
for `M = diag(1, 2)`, `C = [[1, -1], [-1, 1]]` (with nonzero null vector `![1, 1]`), `K = 1`,
and `dt = 1`, `M.PosDef`, `C.PosSemidef`, `(feNextStepMatrix M C 1).PosDef`,
`IsCentralDiffFEStep M C K 1 F U 0` recovers `U 1` uniquely, whereas `M = 0` violates
`(feNextStepMatrix 0 C 1).PosDef`. -/
theorem exists_feCentralDiff_witness_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let C : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else -1
    let K : Matrix (Fin 2) (Fin 2) ℝ := 1
    let F : ℤ → Fin 2 → ℝ := fun _ ↦ ![3 / 2, -1 / 2]
    let U : ℤ → Fin 2 → ℝ := fun k ↦
      if k = -1 then ![1, 0] else if k = 0 then ![0, 1] else ![1, 1]
    M.PosDef ∧ C.PosSemidef ∧ (![1, 1] : Fin 2 → ℝ) ≠ 0 ∧ C *ᵥ ![1, 1] = 0 ∧
      (feNextStepMatrix M C 1).PosDef ∧ IsUnit (feNextStepMatrix M C 1) ∧
      (feNextStepMatrix M C 1).det ≠ 0 ∧ IsCentralDiffFEStep M C K 1 F U 0 ∧
      U (0 + 1) = (feNextStepMatrix M C 1)⁻¹ *ᵥ feExplicitRhs M C K 1 F U 0 ∧
      ¬ (feNextStepMatrix 0 C 1).PosDef := by
  dsimp only
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  set C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else -1
  set K : Matrix (Fin 2) (Fin 2) ℝ := 1
  set F : ℤ → Fin 2 → ℝ := fun _ ↦ ![3 / 2, -1 / 2]
  set U : ℤ → Fin 2 → ℝ := fun k ↦
    if k = -1 then ![1, 0] else if k = 0 then ![0, 1] else ![1, 1]
  have hM : M.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hCsym : C.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, Matrix.conjTranspose_apply]
  have hC : C.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hCsym fun x ↦ ?_
    have hq : star x ⬝ᵥ (C *ᵥ x) = (x 0 - x 1) ^ 2 := by
      simp [C, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hq]; exact sq_nonneg _
  have hv_ne : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by simpa using congrFun h0 0
  have hCv : C *ᵥ ![1, 1] = 0 := by
    ext i; fin_cases i <;> simp [C, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hstep : IsCentralDiffFEStep M C K 1 F U 0 := by
    rw [isCentralDiffFEStep_def, feCentralDiffResidual_def,
      NumericalAnalysis.centralSecondDiff_def, NumericalAnalysis.centralFirstDiff_def]
    ext i; fin_cases i <;>
      (simp only [M, C, K, F, U, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.diagonal_apply, Matrix.of_apply, Matrix.one_apply, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]; norm_num)
  have hrec : U (0 + 1) = (feNextStepMatrix M C 1)⁻¹ *ᵥ feExplicitRhs M C K 1 F U 0 :=
    eq_inv_feNextStepMatrix_mulVec_of_isCentralDiffFEStep hM hC (by norm_num) hstep
  have hsharp : ¬ (feNextStepMatrix 0 C 1).PosDef := by
    intro hpd; rw [feNextStepMatrix_def, smul_zero, zero_add] at hpd
    have hmul : ((1 / (2 * (1 : ℝ))) • C) *ᵥ ![1, 1] = 0 := by
      rw [Matrix.smul_mulVec, hCv, smul_zero]
    exact hv_ne (hpd.mulVec_injective (by rw [hmul, Matrix.mulVec_zero]))
  exact ⟨hM, hC, hv_ne, hCv, posDef_feNextStepMatrix hM hC (by norm_num),
    isUnit_feNextStepMatrix hM hC (by norm_num), det_feNextStepMatrix_ne_zero hM hC (by norm_num),
    hstep, hrec, hsharp⟩

end Papers.arxiv_2306_10064
