module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Faizuddin Ahmed, Biswa
   Ranjan Datta, "Geometrical Properties of a Point-like Global Monopole Spacetime",
   arXiv:2301.04897 (v2), https://arxiv.org/abs/2301.04897v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04897.Spacetime
public import Papers.arxiv_2301_04897.EinsteinAndTensors
public import PaperLib.Geometry.PseudoRiemannian.Conformal.WeylCurvature
public import PaperLib.Geometry.PseudoRiemannian.Pseudosymmetry
public import PaperLib.Geometry.PseudoRiemannian.RecurrentCurvature
public import PaperLib.Geometry.Riemannian.Pseudosymmetry

/-!
# Point-Like Global Monopole Spacetime: Energy-Momentum Tensor and Theorem 4.1

Stress energy-momentum tensor `T = τ⁻¹ (Ric - (κ / 2) g)` on general pseudo-Riemannian manifolds
and on the PGM spacetime `(pgmOpen, pgmMetric α hα)` (`arXiv:2301.04897v2`, Sect. 4, ll. 695–743):
exact algebraic representation `T = -((1 - α²) / (τ r²)) • pgmBilin0`, coordinate components and
erratum refutation (`main.tex:701` dropping `π` and using `-I_R`), covariant derivative `∇T`
(`main.tex:705-706`), coordinate components of `C · T`, `W · T`, `K · T`, and `Q(g, T)`
(`main.tex:711-725`), and **Theorem 4.1** (, `main.tex:729-743`) including sign
refutations for `(i)–(iii)` and compatibility / literal Def. 2.7 projective refutation for `(iv)`.

## Main declarations
- General theory: `stressEnergyTensor`, `stressEnergyTensor_isSymm`,
  `stressEnergyTensor_eq_smul_of_ricci`, `stressEnergyTensorCLM`.
- PGM tensor & `∇T`: `pgmPhysicalTau`, `pgmStressEnergyTensor`, `pgmStressEnergyTensor_eq`,
  `pgmStressEnergyTensor_pgmCoordVec`, `pgmStressEnergyTensor_00_ne_paper_display`,
  `derivBilinearTensor_pgmStressEnergyTensor_apply`,
  `derivBilinearTensor_pgmStressEnergyTensor_pgmCoordVec`.
- Theorem 4.1 & components: `isPseudosymmetric02_{weyl,concircular,conharmonic}Endo_*`,
  `not_isPseudosymmetric02_*_paper_sign`, `tachibana02_pgmStressEnergyTensor_pgmCoordVec`,
  `isCompatibleBilin04_stressEnergy_{riemann,weyl,concircular,conharmonic}_pgmMetric`,
  `isFirstPairCompatibleBilin04_stressEnergy_*_pgmMetric`,
  `not_isCompatibleBilin04_stressEnergy_projective_pgmMetric`, `pgmEnergyMomentumProperties`,
  `pgmEnergyMomentum_benchmark_half`.
-/

public section

namespace Papers.arxiv_2301_04897

open Bundle CovariantDerivative LinearMap LinearMap.BilinForm Manifold Set TauCeti.Manifold
open LinearMap (BilinForm)
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

/-! ### 1. General Pseudo-Riemannian Stress Energy-Momentum Tensor -/

section GeneralStressEnergy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The **stress energy-momentum tensor** `T = τ⁻¹ (Ric - (Scal / 2) g)` of a pseudo-Riemannian
metric `g` with smooth connection `cov` and Einstein coupling constant `τ` (`main.tex:697-698`). -/
def stressEnergyTensor (τ : ℝ) (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) :
    BilinForm ℝ (TangentSpace I x) :=
  τ⁻¹ • (cov.ricciTensor x - (g.scalarCurvature cov x / 2) • (g x).toBilinForm)

theorem stressEnergyTensor_def (τ : ℝ) (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) :
    stressEnergyTensor τ g cov x =
      τ⁻¹ • (cov.ricciTensor x - (g.scalarCurvature cov x / 2) • (g x).toBilinForm) := by rfl

@[simp, grind =] theorem stressEnergyTensor_apply (τ : ℝ)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) (u v : TangentSpace I x) :
    stressEnergyTensor τ g cov x u v =
      τ⁻¹ * (cov.ricciTensor x u v - (g.scalarCurvature cov x / 2) * g x u v) := by rfl

/-- Symmetry of `stressEnergyTensor` for any torsion-free metric-compatible connection. -/
theorem stressEnergyTensor_isSymm (τ : ℝ) (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0) (x : M) :
    (stressEnergyTensor τ g cov x).IsSymm :=
  ⟨fun u v ↦ by simp [hcov.ricciTensor_comm ht x u v, g.apply_comm x u v]⟩

/-- Specialization of `stressEnergyTensor` at an Einstein point `Ric = c • g`:
`T = ((2 - n) c / (2 τ)) • g` for `τ ≠ 0`. -/
theorem stressEnergyTensor_eq_smul_of_ricci {τ : ℝ} (hτ : τ ≠ 0)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] {x : M} {c : ℝ}
    (hRic : cov.ricciTensor x = c • (g x).toBilinForm) :
    stressEnergyTensor τ g cov x =
      ((2 - (Module.finrank ℝ E : ℝ)) * c / (2 * τ)) • (g x).toBilinForm := by
  have hS : g.scalarCurvature cov x = (Module.finrank ℝ E : ℝ) * c := by
    rw [g.scalarCurvature_def, hRic, LinearMap.BilinForm.metricTrace_smul,
      LinearMap.BilinForm.metricTrace_self,
      show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E from rfl, mul_comm]
  ext u v
  simp only [stressEnergyTensor_apply, hRic, hS, LinearMap.smul_apply,
    ContinuousLinearMap.toBilinForm_apply, smul_eq_mul]
  field_simp [hτ]

/-- Continuous bilinear form version of `stressEnergyTensor` for covariant differentiation. -/
def stressEnergyTensorCLM (τ : ℝ) (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (stressEnergyTensor τ g cov x).toContinuousBilinearMap

theorem stressEnergyTensorCLM_def (τ : ℝ) (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) :
    stressEnergyTensorCLM τ g cov x =
      (stressEnergyTensor τ g cov x).toContinuousBilinearMap := by rfl

@[simp, grind =] theorem stressEnergyTensorCLM_apply (τ : ℝ)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) (u v : TangentSpace I x) :
    stressEnergyTensorCLM τ g cov x u v = stressEnergyTensor τ g cov x u v := by rfl

end GeneralStressEnergy

/-! ### 2. PGM Stress Energy-Momentum Tensor, Components, and Erratum -/

/-- Physical Einstein coupling constant `τ = 8 π G / c⁴ = 8 π` in units `c = G = 1`
(`main.tex:699`). -/
def pgmPhysicalTau : ℝ := 8 * Real.pi

theorem pgmPhysicalTau_def : pgmPhysicalTau = 8 * Real.pi := by rfl
theorem pgmPhysicalTau_pos : 0 < pgmPhysicalTau := by rw [pgmPhysicalTau_def]; positivity
theorem pgmPhysicalTau_ne_zero : pgmPhysicalTau ≠ 0 := pgmPhysicalTau_pos.ne'

/-- Stress energy-momentum tensor `T` of the PGM spacetime `(pgmOpen, pgmMetric α hα)`
(`main.tex:697-698`). -/
def pgmStressEnergyTensor (α : ℝ) (hα : α ≠ 0) (τ : ℝ) (x : pgmOpen) :
    BilinForm ℝ (TangentSpace 𝓘(ℝ, PgmModel) x) :=
  stressEnergyTensor τ (pgmMetric α hα) (pgmMetric α hα).leviCivitaConnection x

theorem pgmStressEnergyTensor_def (α : ℝ) (hα : α ≠ 0) (τ : ℝ) (x : pgmOpen) :
    pgmStressEnergyTensor α hα τ x =
      stressEnergyTensor τ (pgmMetric α hα) (pgmMetric α hα).leviCivitaConnection x := by rfl

@[simp, grind =] theorem pgmStressEnergyTensor_apply (α : ℝ) (hα : α ≠ 0) (τ : ℝ) (x : pgmOpen)
    (u v : TangentSpace 𝓘(ℝ, PgmModel) x) :
    pgmStressEnergyTensor α hα τ x u v =
      stressEnergyTensor τ (pgmMetric α hα) (pgmMetric α hα).leviCivitaConnection x u v := by rfl

/-- The PGM stress energy-momentum tensor is symmetric at every point. -/
theorem pgmStressEnergyTensor_isSymm (α : ℝ) (hα : α ≠ 0) (τ : ℝ) (x : pgmOpen) :
    (pgmStressEnergyTensor α hα τ x).IsSymm :=
  stressEnergyTensor_isSymm τ (pgmMetric α hα)
    (pgmMetric α hα).isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
    (pgmMetric α hα).isLeviCivitaConnection_leviCivitaConnection.torsion x

/-- Continuous bilinear form version of `pgmStressEnergyTensor`. -/
def pgmStressEnergyTensorCLM (α : ℝ) (hα : α ≠ 0) (τ : ℝ) (x : pgmOpen) :
    TangentSpace 𝓘(ℝ, PgmModel) x →L[ℝ] TangentSpace 𝓘(ℝ, PgmModel) x →L[ℝ] ℝ :=
  (pgmStressEnergyTensor α hα τ x).toContinuousBilinearMap

theorem pgmStressEnergyTensorCLM_def (α : ℝ) (hα : α ≠ 0) (τ : ℝ) (x : pgmOpen) :
    pgmStressEnergyTensorCLM α hα τ x =
      (pgmStressEnergyTensor α hα τ x).toContinuousBilinearMap := by rfl

@[simp, grind =] theorem pgmStressEnergyTensorCLM_apply (α : ℝ) (hα : α ≠ 0) (τ : ℝ) (x : pgmOpen)
    (u v : TangentSpace 𝓘(ℝ, PgmModel) x) :
    pgmStressEnergyTensorCLM α hα τ x u v = pgmStressEnergyTensor α hα τ x u v := by rfl

/-- Exact algebraic representation of the PGM stress energy-momentum tensor (`τ ≠ 0`):
`T = -((1 - α²) / (τ r²)) • pgmBilin0`. -/
theorem pgmStressEnergyTensor_eq (α : ℝ) (hα : α ≠ 0) {τ : ℝ} (hτ : τ ≠ 0) (x : pgmOpen) :
    pgmStressEnergyTensor α hα τ x =
      -((1 - α ^ 2) / (τ * pgmR x ^ 2)) • pgmBilin0 α hα x := by
  have hg (u v : TangentSpace 𝓘(ℝ, PgmModel) x) :
      pgmMetric α hα x u v = pgmBilin0 α hα x u v + pgmBilin1 α hα x u v := by
    simpa [ContinuousLinearMap.toBilinForm_apply, LinearMap.add_apply] using
      LinearMap.congr_fun₂ (pgmBilin0_add_pgmBilin1 α hα x).symm u v
  ext u v
  simp only [pgmStressEnergyTensor_apply, stressEnergyTensor_apply, ricciTensor_pgmMetric_eq,
    scalarCurvature_pgmMetric, hg, LinearMap.smul_apply, smul_eq_mul]
  field_simp [hτ]; ring

private lemma pgmStressEnergyTensor_eq_inv (α : ℝ) (hα : α ≠ 0) (τ : ℝ) (x : pgmOpen) :
    pgmStressEnergyTensor α hα τ x =
      -((1 - α ^ 2) * τ⁻¹ / pgmR x ^ 2) • pgmBilin0 α hα x := by
  by_cases hτ : τ = 0
  · subst hτ; ext u v; simp [pgmStressEnergyTensor_apply]
  · rw [pgmStressEnergyTensor_eq α hα hτ]; congr 1; field_simp [hτ]

/-- Nonvanishing coordinate components `T_{00} = (1 - α²) / (τ r²)` and
`T_{11} = -(1 - α²) / (τ r² α²)` of `pgmStressEnergyTensor` (with all others zero). -/
theorem pgmStressEnergyTensor_pgmCoordVec (α : ℝ) (hα : α ≠ 0) {τ : ℝ} (hτ : τ ≠ 0)
    (x : pgmOpen) :
    let T := pgmStressEnergyTensor α hα τ x
    let e := fun i ↦ pgmCoordVec i x
    T (e 0) (e 0) = (1 - α ^ 2) / (τ * pgmR x ^ 2) ∧
      T (e 1) (e 1) = -(1 - α ^ 2) / (τ * pgmR x ^ 2 * α ^ 2) ∧
      (∀ i j : Fin 4, ¬ (i = 0 ∧ j = 0) → ¬ (i = 1 ∧ j = 1) → T (e i) (e j) = 0) := by
  have hr := pgmR_ne_zero x
  refine ⟨?_, ?_, ?_⟩
  · simp only [pgmStressEnergyTensor_eq α hα hτ, LinearMap.smul_apply, pgmBilin0_eq_coord,
      pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte, smul_eq_mul]
    field_simp [hτ, hr]; ring
  · simp only [pgmStressEnergyTensor_eq α hα hτ, LinearMap.smul_apply, pgmBilin0_eq_coord,
      pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte, smul_eq_mul]
    field_simp [hα, hτ, hr]; ring
  · intro i j hij0 hij1
    simp only [pgmStressEnergyTensor_eq α hα hτ, LinearMap.smul_apply, pgmBilin0_eq_coord,
      pgmCoordForm_pgmCoordVec, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp_all

/-- Refutation of `main.tex:701` (`T_{11} = (-1 + α²) / (8 r²)`): for `τ = pgmPhysicalTau = 8π`,
`α ≠ 0`, and `α² ≠ 1`, `T_{00}` differs from `(-1 + α²) / (8 r²)` (both missing `π` and opposite
sign from `-I_R`). -/
theorem pgmStressEnergyTensor_00_ne_paper_display {α : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1)
    (x : pgmOpen) :
    pgmStressEnergyTensor α hα pgmPhysicalTau x (pgmCoordVec 0 x) (pgmCoordVec 0 x) ≠
      (-1 + α ^ 2) / (8 * pgmR x ^ 2) := by
  have ht := (pgmStressEnergyTensor_pgmCoordVec α hα pgmPhysicalTau_ne_zero x).1
  rw [ht, pgmPhysicalTau_def]
  intro h
  have hpi : 0 < Real.pi := Real.pi_pos
  have hr := pgmR_ne_zero x
  have hm := congrArg (· * (8 * Real.pi * pgmR x ^ 2)) h
  field_simp [Real.pi_ne_zero, hr] at hm
  have hfac : (1 + Real.pi) * (1 - α ^ 2) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with hp | ha
  · linarith
  · exact hα1 (by linarith)

/-- Refutation of `main.tex:701` (`T_{22} = (1 - α²) / (8 r² α²)`): for `τ = pgmPhysicalTau = 8π`,
`α ≠ 0`, and `α² ≠ 1`, `T_{11}` differs from `(1 - α²) / (8 r² α²)`. -/
theorem pgmStressEnergyTensor_11_ne_paper_display {α : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1)
    (x : pgmOpen) :
    pgmStressEnergyTensor α hα pgmPhysicalTau x (pgmCoordVec 1 x) (pgmCoordVec 1 x) ≠
      (1 - α ^ 2) / (8 * pgmR x ^ 2 * α ^ 2) := by
  have ht := (pgmStressEnergyTensor_pgmCoordVec α hα pgmPhysicalTau_ne_zero x).2.1
  rw [ht, pgmPhysicalTau_def]
  intro h
  have hpi : 0 < Real.pi := Real.pi_pos
  have hr := pgmR_ne_zero x
  have hm := congrArg (· * (8 * Real.pi * pgmR x ^ 2 * α ^ 2)) h
  field_simp [hα, Real.pi_ne_zero, hr] at hm
  have hfac : (1 + Real.pi) * (1 - α ^ 2) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with hp | ha
  · linarith
  · exact hα1 (by linarith)

/-! ### 3. Covariant Derivative `∇T` and Coordinate Components (`main.tex:703-706`) -/

/-- `pgmStressEnergyTensorCLM` pairs any two tangent vector fields differentiable at `x` to a
real-valued function differentiable at `x`. -/
theorem mdifferentiableAt_pgmStressEnergyTensor_apply (α : ℝ) (hα : α ≠ 0) (τ : ℝ)
    {σ τv : Π y : pgmOpen, TangentSpace 𝓘(ℝ, PgmModel) y} {x : pgmOpen}
    (hσ : MDiffAt (T% σ) x) (hτv : MDiffAt (T% τv) x) :
    MDiffAt (fun y ↦ pgmStressEnergyTensorCLM α hα τ y (σ y) (τv y)) x := by
  let g := pgmMetric α hα
  let cov := g.leviCivitaConnection
  have hfn : (fun y ↦ pgmStressEnergyTensorCLM α hα τ y (σ y) (τv y)) =
      fun y ↦ τ⁻¹ * (cov.ricciTensor y (σ y) (τv y) -
        (g.scalarCurvature cov y / 2) * g y (σ y) (τv y)) :=
    funext fun y ↦ by simp [g, cov]
  have hS := ((g.contMDiff_scalarCurvature cov) x).mdifferentiableAt (by simp)
  rw [hfn]
  exact mdifferentiableAt_const.mul ((cov.mdifferentiableAt_ricciTensor_apply hσ hτv).sub
    ((hS.mul mdifferentiableAt_const).mul (g.mdifferentiableAt_apply hσ hτv)))

private lemma finrank_pgmModel_eq_four : Module.finrank ℝ PgmModel = 4 := by
  rw [finrank_euclideanSpace_fin]

private lemma mvfderiv_scalarCurvature_pgmMetric (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (d : TangentSpace 𝓘(ℝ, PgmModel) x) :
    mvfderiv 𝓘(ℝ, PgmModel)
        ((pgmMetric α hα).scalarCurvature (pgmMetric α hα).leviCivitaConnection) x d =
      (-4 * (1 - α ^ 2) / pgmR x ^ 3) * pgmCoordForm 1 x d := by
  let g := pgmMetric α hα
  let cov := g.leviCivitaConnection
  have h1 := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
    |>.derivSchoutenTensor_eq x (pgmCoordVec 0 x) (pgmCoordVec 0 x) d
  have h2 := derivSchoutenTensor_pgmMetric_apply α hα x (pgmCoordVec 0 x) (pgmCoordVec 0 x) d
  have hric : cov.derivRicciTensor x (pgmCoordVec 0 x) (pgmCoordVec 0 x) d = 0 := by
    rw [derivRicciTensor_pgmMetric_apply, ricciTensor_pgmMetric_eq]
    simp only [LinearMap.smul_apply, smul_eq_mul, pgmBilin1_eq_coord, pgmCoordForm_pgmCoordVec,
      Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_div, sub_self]
  have hsch : g.schoutenTensor cov x (pgmCoordVec 0 x) (pgmCoordVec 0 x) =
      (1 - α ^ 2) / (6 * pgmR x ^ 2) := by
    rw [schoutenTensor_pgmMetric]
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, nsmul_eq_mul, Nat.cast_ofNat,
      pgmBilin0_eq_coord, pgmBilin1_eq_coord, pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte,
      smul_eq_mul]
    ring
  rw [finrank_pgmModel_eq_four, hric, pgmMetric_pgmCoordVec] at h1
  simp only [↓reduceIte, Matrix.cons_val_zero, zero_sub] at h1
  rw [hsch] at h2
  simp only [pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte, zero_mul, pgmBilin1_eq_coord,
    mul_zero, add_zero, sub_zero] at h2
  have hlin : mvfderiv 𝓘(ℝ, PgmModel) (g.scalarCurvature cov) x d / 12 =
      (-2 / pgmR x) * pgmCoordForm 1 x d * ((1 - α ^ 2) / (6 * pgmR x ^ 2)) := by
    linear_combination 1 * h2 - 1 * h1
  linear_combination 12 * hlin

private lemma derivBilinearTensor_pgmStressEnergyTensor_coord (α : ℝ) (hα : α ≠ 0) {τ : ℝ}
    (hτ : τ ≠ 0) (x : pgmOpen) (i j : Fin 4) (d : TangentSpace 𝓘(ℝ, PgmModel) x) :
    (pgmMetric α hα).leviCivitaConnection.derivBilinearTensor
        (pgmStressEnergyTensorCLM α hα τ) x (pgmCoordVec i x) (pgmCoordVec j x) d =
      (2 * (1 - α ^ 2) / (τ * pgmR x ^ 3)) * pgmCoordForm 1 x d *
          pgmBilin0 α hα x (pgmCoordVec i x) (pgmCoordVec j x) -
        ((1 - α ^ 2) / (τ * pgmR x ^ 3)) *
          (pgmCoordForm 1 x (pgmCoordVec i x) * pgmBilin1 α hα x d (pgmCoordVec j x) +
            pgmCoordForm 1 x (pgmCoordVec j x) * pgmBilin1 α hα x (pgmCoordVec i x) d) := by
  let g := pgmMetric α hα
  let cov := g.leviCivitaConnection
  let σ : Π y : pgmOpen, TangentSpace 𝓘(ℝ, PgmModel) y := pgmCoordVec i
  let τv : Π y : pgmOpen, TangentSpace 𝓘(ℝ, PgmModel) y := pgmCoordVec j
  have hσ : MDiffAt (T% σ) x := (contMDiff_pgmCoordVec i x).mdifferentiableAt (by simp)
  have hτv : MDiffAt (T% τv) x := (contMDiff_pgmCoordVec j x).mdifferentiableAt (by simp)
  have hS := ((g.contMDiff_scalarCurvature cov) x).mdifferentiableAt (by simp)
  let μ : pgmOpen → ℝ := fun y ↦ -(2 * τ)⁻¹ * g.scalarCurvature cov y
  have hμ_eq (y : pgmOpen) : μ y = -((1 - α ^ 2) / (τ * pgmR y ^ 2)) := by
    simp only [μ, g, cov, scalarCurvature_pgmMetric]; field_simp [hτ]
  have hμd : MDiffAt μ x := mdifferentiableAt_const.mul hS
  have hB0d : MDiffAt (fun y ↦ pgmBilin0 α hα y (σ y) (τv y)) x := by
    have hfn : (fun y ↦ pgmBilin0 α hα y (σ y) (τv y)) =
        fun y ↦ g y (σ y) (τv y) - pgmBilin1 α hα y (σ y) (τv y) :=
      funext fun y ↦ by
        have h := congrArg (fun B : BilinForm ℝ (TangentSpace 𝓘(ℝ, PgmModel) y) ↦
          B (σ y) (τv y)) (pgmBilin0_add_pgmBilin1 α hα y)
        simp only [LinearMap.add_apply, ContinuousLinearMap.toBilinForm_apply] at h
        linarith
    rw [hfn]
    exact (g.mdifferentiableAt_apply hσ hτv).sub (mdifferentiableAt_pgmBilin1_apply α hα hσ hτv)
  have hfn : (fun y ↦ pgmStressEnergyTensorCLM α hα τ y (σ y) (τv y)) =
      μ * fun y ↦ pgmBilin0 α hα y (σ y) (τv y) :=
    funext fun y ↦ by
      simp only [pgmStressEnergyTensorCLM_apply, pgmStressEnergyTensor_eq α hα hτ y,
        LinearMap.smul_apply, smul_eq_mul, Pi.mul_apply, hμ_eq]
  have hT := cov.derivBilinearTensor_apply
    (fun _ _ h₁ h₂ ↦ mdifferentiableAt_pgmStressEnergyTensor_apply α hα τ h₁ h₂) hσ hτv d
  have hB1 := cov.derivBilinearTensor_apply (b := pgmBilin1CLM α hα)
    (fun _ _ h₁ h₂ ↦ by simpa [pgmBilin1CLM_apply] using
      mdifferentiableAt_pgmBilin1_apply α hα h₁ h₂) hσ hτv d
  rw [derivBilinearTensor_pgmBilin1CLM_apply] at hB1
  have hg := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq hσ hτv d
  have hB0_sub : (fun y ↦ pgmBilin0 α hα y (σ y) (τv y)) =
      (fun y ↦ g y (σ y) (τv y)) - fun y ↦ pgmBilin1 α hα y (σ y) (τv y) :=
    funext fun y ↦ by
      have h := congrArg (fun B : BilinForm ℝ (TangentSpace 𝓘(ℝ, PgmModel) y) ↦
        B (σ y) (τv y)) (pgmBilin0_add_pgmBilin1 α hα y)
      simp only [LinearMap.add_apply, ContinuousLinearMap.toBilinForm_apply] at h
      change _ = g y (σ y) (τv y) - pgmBilin1 α hα y (σ y) (τv y)
      linarith
  have hmvf0 : mvfderiv 𝓘(ℝ, PgmModel) (fun y ↦ pgmBilin0 α hα y (σ y) (τv y)) x d =
      pgmBilin0 α hα x (cov σ x d) (τv x) + pgmBilin0 α hα x (σ x) (cov τv x d) +
        (pgmCoordForm 1 x (σ x) * pgmBilin1 α hα x d (τv x) +
          pgmCoordForm 1 x (τv x) * pgmBilin1 α hα x (σ x) d) / pgmR x := by
    rw [hB0_sub, mvfderiv_sub (g.mdifferentiableAt_apply hσ hτv)
      (mdifferentiableAt_pgmBilin1_apply α hα hσ hτv)]
    simp only [_root_.sub_apply, hg, pgmBilin1CLM_apply] at hB1 ⊢
    have hsum0 (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
        g x a b - pgmBilin1 α hα x a b = pgmBilin0 α hα x a b := by
      have h := congrArg (fun B : BilinForm ℝ (TangentSpace 𝓘(ℝ, PgmModel) x) ↦ B a b)
        (pgmBilin0_add_pgmBilin1 α hα x)
      simp only [LinearMap.add_apply, ContinuousLinearMap.toBilinForm_apply] at h; linarith
    have h1 := hsum0 (cov σ x d) (τv x)
    have h2 := hsum0 (σ x) (cov τv x d)
    linear_combination hB1 + h1 + h2
  have hmvfμ : mvfderiv 𝓘(ℝ, PgmModel) μ x d =
      (2 * (1 - α ^ 2) / (τ * pgmR x ^ 3)) * pgmCoordForm 1 x d := by
    rw [show μ = (fun _ ↦ -(2 * τ)⁻¹) * g.scalarCurvature cov from rfl,
      mvfderiv_mul mdifferentiableAt_const hS]
    simp only [mvfderiv_const, _root_.add_apply, _root_.smul_apply, _root_.zero_apply,
      smul_eq_mul, mul_zero, add_zero]
    dsimp only [g, cov]
    rw [mvfderiv_scalarCurvature_pgmMetric]
    field_simp [hτ]; ring
  rw [hT, hfn, mvfderiv_mul hμd hB0d]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hmvfμ, hmvf0, hμ_eq,
    pgmStressEnergyTensorCLM_apply, pgmStressEnergyTensor_eq α hα hτ x, LinearMap.smul_apply]
  have hr := pgmR_ne_zero x
  field_simp [hτ, hr]; ring

/-- Global covariant derivative formula `(∇_d T)(u, v)` of `pgmStressEnergyTensor` for `τ ≠ 0`,
derived from `∇g = 0`, `pgmBilin0 = g - pgmBilin1`, and `derivBilinearTensor_pgmBilin1CLM_apply`.
-/
theorem derivBilinearTensor_pgmStressEnergyTensor_apply (α : ℝ) (hα : α ≠ 0) {τ : ℝ}
    (hτ : τ ≠ 0) (x : pgmOpen) (u v d : TangentSpace 𝓘(ℝ, PgmModel) x) :
    (pgmMetric α hα).leviCivitaConnection.derivBilinearTensor
        (pgmStressEnergyTensorCLM α hα τ) x u v d =
      (2 * (1 - α ^ 2) / (τ * pgmR x ^ 3)) * pgmCoordForm 1 x d * pgmBilin0 α hα x u v -
        ((1 - α ^ 2) / (τ * pgmR x ^ 3)) *
          (pgmCoordForm 1 x u * pgmBilin1 α hα x d v +
            pgmCoordForm 1 x v * pgmBilin1 α hα x u d) := by
  let D := (pgmMetric α hα).leviCivitaConnection.derivBilinearTensor
    (pgmStressEnergyTensorCLM α hα τ) x
  have hcoord := derivBilinearTensor_pgmStressEnergyTensor_coord α hα hτ x
  conv_lhs => rw [eq_sum_pgmCoordForm_smul x u, eq_sum_pgmCoordForm_smul x v]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, hcoord]
  conv_rhs => rw [eq_sum_pgmCoordForm_smul x u, eq_sum_pgmCoordForm_smul x v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  simp only [Fin.sum_univ_four]; ring

/-- Nonvanishing coordinate components of `∇T` matching `main.tex:705-706` for general `τ ≠ 0`
(where `main.tex:705-706` drops `π` writing `τ = 8` and uses `-I_R`), plus vanishing of all
other coordinate components modulo symmetry. -/
theorem derivBilinearTensor_pgmStressEnergyTensor_pgmCoordVec (α : ℝ) (hα : α ≠ 0) {τ : ℝ}
    (hτ : τ ≠ 0) (x : pgmOpen) :
    let cov := (pgmMetric α hα).leviCivitaConnection
    let DT := cov.derivBilinearTensor (pgmStressEnergyTensorCLM α hα τ) x
    let e := fun i ↦ pgmCoordVec i x
    DT (e 0) (e 0) (e 1) = -2 * (1 - α ^ 2) / (τ * pgmR x ^ 3) ∧
      DT (e 1) (e 1) (e 1) = 2 * (1 - α ^ 2) / (τ * pgmR x ^ 3 * α ^ 2) ∧
      DT (e 1) (e 2) (e 2) = -(1 - α ^ 2) / (τ * pgmR x) ∧
      DT (e 1) (e 3) (e 3) = -(1 - α ^ 2) * Real.sin (pgmTheta x) ^ 2 / (τ * pgmR x) ∧
      (∀ i j k : Fin 4,
        ¬ (i = 0 ∧ j = 0 ∧ k = 1) → ¬ (i = 1 ∧ j = 1 ∧ k = 1) →
        ¬ ((i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1) ∧ k = 2) →
        ¬ ((i = 1 ∧ j = 3 ∨ i = 3 ∧ j = 1) ∧ k = 3) →
        DT (e i) (e j) (e k) = 0) := by
  have hr := pgmR_ne_zero x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [derivBilinearTensor_pgmStressEnergyTensor_apply α hα hτ, pgmCoordForm_pgmCoordVec,
      pgmBilin0_eq_coord, pgmBilin1_eq_coord, Fin.reduceEq, ↓reduceIte]
    field_simp [hτ, hr]; ring
  · simp only [derivBilinearTensor_pgmStressEnergyTensor_apply α hα hτ, pgmCoordForm_pgmCoordVec,
      pgmBilin0_eq_coord, pgmBilin1_eq_coord, Fin.reduceEq, ↓reduceIte]
    field_simp [hα, hτ, hr]; ring
  · simp only [derivBilinearTensor_pgmStressEnergyTensor_apply α hα hτ, pgmCoordForm_pgmCoordVec,
      pgmBilin0_eq_coord, pgmBilin1_eq_coord, Fin.reduceEq, ↓reduceIte]
    field_simp [hτ, hr]; ring
  · simp only [derivBilinearTensor_pgmStressEnergyTensor_apply α hα hτ, pgmCoordForm_pgmCoordVec,
      pgmBilin0_eq_coord, pgmBilin1_eq_coord, Fin.reduceEq, ↓reduceIte]
    field_simp [hτ, hr]; ring
  · intro i j k h1 h2 h3 h4
    simp only [derivBilinearTensor_pgmStressEnergyTensor_apply α hα hτ, pgmCoordForm_pgmCoordVec,
      pgmBilin0_eq_coord, pgmBilin1_eq_coord]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-! ### 4. Pseudosymmetric Tensors `C · T`, `W · T`, `K · T`, `Q(g, T)` and Theorem 4.1 -/

private def pgmA00 (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
    TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, PgmModel) x :=
  (pgmMetric α hα x).toBilinForm.wedgeEndo (pgmProj0 x a) (pgmProj0 x b)

private def pgmA11 (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
    TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, PgmModel) x :=
  (pgmMetric α hα x).toBilinForm.wedgeEndo (pgmProj1 x a) (pgmProj1 x b)

private def pgmA01 (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
    TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, PgmModel) x :=
  (pgmMetric α hα x).toBilinForm.wedgeEndo (pgmProj0 x a) (pgmProj1 x b) +
    (pgmMetric α hα x).toBilinForm.wedgeEndo (pgmProj1 x a) (pgmProj0 x b)

private lemma endoDeriv02_pgmA00_pgmBilin0 (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
    LinearMap.endoDeriv02 (pgmA00 α hα x a b) (pgmBilin0 α hα x) = 0 := by
  ext u v
  simp only [LinearMap.endoDeriv02_apply, pgmA00, wedgeEndo_apply, pgmBilin0_eq_coord,
    pgmMetric_apply, ContinuousLinearMap.toBilinForm_apply, pgmProj0_apply, map_sub, map_smul,
    map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte, smul_eq_mul, LinearMap.zero_apply]
  ring

private lemma endoDeriv02_pgmA11_pgmBilin0 (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
    LinearMap.endoDeriv02 (pgmA11 α hα x a b) (pgmBilin0 α hα x) = 0 := by
  ext u v
  simp only [LinearMap.endoDeriv02_apply, pgmA11, wedgeEndo_apply, map_sub, map_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, pgmBilin0_apply, pgmProj0_pgmProj1, map_zero,
    _root_.zero_apply, LinearMap.zero_apply, smul_zero, sub_self, neg_zero]

private lemma tachibana02_pgmBilin0_eq_endoDeriv02_pgmA01 (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
    (pgmMetric α hα x).toBilinForm.tachibana02 (pgmBilin0 α hα x) a b =
      LinearMap.endoDeriv02 (pgmA01 α hα x a b) (pgmBilin0 α hα x) := by
  have hw : (pgmMetric α hα x).toBilinForm.wedgeEndo a b =
      pgmA00 α hα x a b + pgmA11 α hα x a b + pgmA01 α hα x a b := by
    conv_lhs => rw [← pgmProj0_add_pgmProj1_apply x a, ← pgmProj0_add_pgmProj1_apply x b]
    simp only [wedgeEndo_add_left, wedgeEndo_add_right, pgmA00, pgmA11, pgmA01]; abel
  rw [tachibana02_def, hw, LinearMap.endoDeriv02_add_left, LinearMap.endoDeriv02_add_left,
    endoDeriv02_pgmA00_pgmBilin0, endoDeriv02_pgmA11_pgmBilin0, zero_add, zero_add]

private lemma pgmMetric_pgmA00_apply (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (a b u v : TangentSpace 𝓘(ℝ, PgmModel) x) :
    2 * pgmMetric α hα x (pgmA00 α hα x a b u) v =
      kulkarniNomizu (pgmBilin0 α hα x) (pgmBilin0 α hα x) a b u v := by
  simp only [pgmA00, wedgeEndo_apply, kulkarniNomizu_apply, ContinuousLinearMap.toBilinForm_apply,
    pgmMetric_apply, pgmBilin0_eq_coord, pgmProj0_apply, map_sub, map_smul, map_add,
    LinearMap.smul_apply, LinearMap.add_apply, _root_.sub_apply, _root_.smul_apply,
    _root_.add_apply, pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte, smul_eq_mul]
  ring

private lemma pgmMetric_pgmA11_apply (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (a b u v : TangentSpace 𝓘(ℝ, PgmModel) x) :
    2 * pgmMetric α hα x (pgmA11 α hα x a b u) v =
      kulkarniNomizu (pgmBilin1 α hα x) (pgmBilin1 α hα x) a b u v := by
  simp only [pgmA11, wedgeEndo_apply, kulkarniNomizu_apply, ContinuousLinearMap.toBilinForm_apply,
    pgmMetric_apply, pgmBilin1_eq_coord, pgmProj1_apply, map_sub, map_smul, map_add,
    LinearMap.smul_apply, LinearMap.add_apply, _root_.sub_apply, _root_.smul_apply,
    _root_.add_apply, pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte, smul_eq_mul]
  ring

private lemma pgmMetric_pgmA01_apply (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (a b u v : TangentSpace 𝓘(ℝ, PgmModel) x) :
    pgmMetric α hα x (pgmA01 α hα x a b u) v =
      kulkarniNomizu (pgmBilin0 α hα x) (pgmBilin1 α hα x) a b u v := by
  simp only [pgmA01, LinearMap.add_apply, wedgeEndo_apply, kulkarniNomizu_apply,
    ContinuousLinearMap.toBilinForm_apply, pgmMetric_apply, pgmBilin0_eq_coord,
    pgmBilin1_eq_coord, pgmProj0_apply, pgmProj1_apply, map_add, map_sub, map_smul,
    LinearMap.smul_apply, _root_.sub_apply, _root_.smul_apply, _root_.add_apply,
    pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte, smul_eq_mul]
  ring

private lemma weylEndo_pgmMetric_eq (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
    (pgmMetric α hα).weylEndo (pgmMetric α hα).leviCivitaConnection x a b =
      ((1 - α ^ 2) / (6 * pgmR x ^ 2)) •
        ((2 : ℝ) • pgmA11 α hα x a b + (2 : ℝ) • pgmA00 α hα x a b - pgmA01 α hα x a b) := by
  ext u; rw [← sub_eq_zero]; refine ((pgmMetric α hα).nondegenerate x).1 _ fun v ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply, map_sub, _root_.sub_apply,
    ContMDiffNondegenerateMetric.apply_weylEndo_eq_weylTensor, weylTensor_pgmMetric]
  simp only [map_smul, map_add, map_sub, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, _root_.smul_apply, _root_.add_apply, _root_.sub_apply, smul_eq_mul]
  linear_combination -((1 - α ^ 2) / (6 * pgmR x ^ 2)) *
    (pgmMetric_pgmA11_apply α hα x a b u v + pgmMetric_pgmA00_apply α hα x a b u v -
      pgmMetric_pgmA01_apply α hα x a b u v)

private lemma concircularEndo_pgmMetric_eq (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
    (pgmMetric α hα).concircularEndo (pgmMetric α hα).leviCivitaConnection x a b =
      ((1 - α ^ 2) / (6 * pgmR x ^ 2)) •
        ((5 : ℝ) • pgmA11 α hα x a b - pgmA00 α hα x a b - pgmA01 α hα x a b) := by
  ext u; rw [← sub_eq_zero]; refine ((pgmMetric α hα).nondegenerate x).1 _ fun v ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply, map_sub, _root_.sub_apply,
    ContMDiffNondegenerateMetric.apply_concircularEndo_eq_concircularTensor,
    concircularTensor_pgmMetric]
  simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
    _root_.smul_apply, _root_.sub_apply, smul_eq_mul]
  linear_combination -((1 - α ^ 2) / (12 * pgmR x ^ 2)) *
    (5 * pgmMetric_pgmA11_apply α hα x a b u v - pgmMetric_pgmA00_apply α hα x a b u v -
      2 * pgmMetric_pgmA01_apply α hα x a b u v)

private lemma conharmonicEndo_pgmMetric_eq (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
    (pgmMetric α hα).conharmonicEndo (pgmMetric α hα).leviCivitaConnection x a b =
      -((1 - α ^ 2) / (2 * pgmR x ^ 2)) • pgmA01 α hα x a b := by
  ext u; rw [← sub_eq_zero]; refine ((pgmMetric α hα).nondegenerate x).1 _ fun v ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply, map_sub, _root_.sub_apply,
    ContMDiffNondegenerateMetric.apply_conharmonicEndo_eq_conharmonicTensor,
    conharmonicTensor_pgmMetric]
  simp only [map_smul, LinearMap.smul_apply, _root_.smul_apply, smul_eq_mul]
  linear_combination ((1 - α ^ 2) / (2 * pgmR x ^ 2)) * pgmMetric_pgmA01_apply α hα x a b u v

/-- **Theorem 4.1(i)** (`main.tex:733`), operator form:
`(C(a, b) · T) = ((-1 + α²) / (6 r²)) • Q(g, T)(·; a, b)`. -/
theorem endoDeriv02_weylEndo_pgmStressEnergyTensor (α : ℝ) (hα : α ≠ 0) {τ : ℝ} (hτ : τ ≠ 0)
    (x : pgmOpen) (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
    LinearMap.endoDeriv02
        ((pgmMetric α hα).weylEndo (pgmMetric α hα).leviCivitaConnection x a b)
        (pgmStressEnergyTensor α hα τ x) =
      ((-1 + α ^ 2) / (6 * pgmR x ^ 2)) •
        (pgmMetric α hα x).toBilinForm.tachibana02 (pgmStressEnergyTensor α hα τ x) a b := by
  rw [pgmStressEnergyTensor_eq α hα hτ x, weylEndo_pgmMetric_eq,
    LinearMap.endoDeriv02_smul_right, LinearMap.endoDeriv02_smul_left,
    LinearMap.endoDeriv02_sub_left, LinearMap.endoDeriv02_add_left,
    LinearMap.endoDeriv02_smul_left, LinearMap.endoDeriv02_smul_left,
    endoDeriv02_pgmA11_pgmBilin0, endoDeriv02_pgmA00_pgmBilin0,
    tachibana02_smul_right, tachibana02_pgmBilin0_eq_endoDeriv02_pgmA01]
  simp only [smul_zero, add_zero, zero_sub, smul_neg, ← neg_smul]
  rw [smul_smul, smul_smul]; congr 1; ring

/-- **Theorem 4.1(i)** (`main.tex:733`): `T` is conformally pseudosymmetric with factor
`(-1 + α²) / (6 r²)`. -/
theorem isPseudosymmetric02_weylEndo_pgmStressEnergyTensor (α : ℝ) (hα : α ≠ 0) {τ : ℝ}
    (hτ : τ ≠ 0) (x : pgmOpen) :
    (pgmMetric α hα x).toBilinForm.IsPseudosymmetric02
      ((pgmMetric α hα).weylEndo (pgmMetric α hα).leviCivitaConnection x)
      (pgmStressEnergyTensor α hα τ x) ((-1 + α ^ 2) / (6 * pgmR x ^ 2)) :=
  (LinearMap.BilinForm.isPseudosymmetric02_iff _ _ _ _).mpr
    (endoDeriv02_weylEndo_pgmStressEnergyTensor α hα hτ x)

/-- **Theorem 4.1(ii)** (`main.tex:735`), operator form:
`(W(a, b) · T) = ((-1 + α²) / (6 r²)) • Q(g, T)(·; a, b)`. -/
theorem endoDeriv02_concircularEndo_pgmStressEnergyTensor (α : ℝ) (hα : α ≠ 0) {τ : ℝ}
    (hτ : τ ≠ 0) (x : pgmOpen) (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
    LinearMap.endoDeriv02
        ((pgmMetric α hα).concircularEndo (pgmMetric α hα).leviCivitaConnection x a b)
        (pgmStressEnergyTensor α hα τ x) =
      ((-1 + α ^ 2) / (6 * pgmR x ^ 2)) •
        (pgmMetric α hα x).toBilinForm.tachibana02 (pgmStressEnergyTensor α hα τ x) a b := by
  rw [pgmStressEnergyTensor_eq α hα hτ x, concircularEndo_pgmMetric_eq,
    LinearMap.endoDeriv02_smul_right, LinearMap.endoDeriv02_smul_left,
    LinearMap.endoDeriv02_sub_left, LinearMap.endoDeriv02_sub_left,
    LinearMap.endoDeriv02_smul_left, endoDeriv02_pgmA11_pgmBilin0, endoDeriv02_pgmA00_pgmBilin0,
    tachibana02_smul_right, tachibana02_pgmBilin0_eq_endoDeriv02_pgmA01]
  simp only [smul_zero, sub_zero, zero_sub, smul_neg, ← neg_smul]
  rw [smul_smul, smul_smul]; congr 1; ring

/-- **Theorem 4.1(ii)** (`main.tex:735`): `T` is concircularly pseudosymmetric with factor
`(-1 + α²) / (6 r²)`. -/
theorem isPseudosymmetric02_concircularEndo_pgmStressEnergyTensor (α : ℝ) (hα : α ≠ 0) {τ : ℝ}
    (hτ : τ ≠ 0) (x : pgmOpen) :
    (pgmMetric α hα x).toBilinForm.IsPseudosymmetric02
      ((pgmMetric α hα).concircularEndo (pgmMetric α hα).leviCivitaConnection x)
      (pgmStressEnergyTensor α hα τ x) ((-1 + α ^ 2) / (6 * pgmR x ^ 2)) :=
  (LinearMap.BilinForm.isPseudosymmetric02_iff _ _ _ _).mpr
    (endoDeriv02_concircularEndo_pgmStressEnergyTensor α hα hτ x)

/-- **Theorem 4.1(iii)** (`main.tex:737`), operator form:
`(K(a, b) · T) = ((-1 + α²) / (2 r²)) • Q(g, T)(·; a, b)`. -/
theorem endoDeriv02_conharmonicEndo_pgmStressEnergyTensor (α : ℝ) (hα : α ≠ 0) {τ : ℝ}
    (hτ : τ ≠ 0) (x : pgmOpen) (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
    LinearMap.endoDeriv02
        ((pgmMetric α hα).conharmonicEndo (pgmMetric α hα).leviCivitaConnection x a b)
        (pgmStressEnergyTensor α hα τ x) =
      ((-1 + α ^ 2) / (2 * pgmR x ^ 2)) •
        (pgmMetric α hα x).toBilinForm.tachibana02 (pgmStressEnergyTensor α hα τ x) a b := by
  rw [pgmStressEnergyTensor_eq α hα hτ x, conharmonicEndo_pgmMetric_eq,
    LinearMap.endoDeriv02_smul_right, LinearMap.endoDeriv02_smul_left,
    tachibana02_smul_right, tachibana02_pgmBilin0_eq_endoDeriv02_pgmA01,
    smul_smul, smul_smul]
  congr 1; ring

/-- **Theorem 4.1(iii)** (`main.tex:737`): `T` is conharmonically pseudosymmetric with factor
`(-1 + α²) / (2 r²)`. -/
theorem isPseudosymmetric02_conharmonicEndo_pgmStressEnergyTensor (α : ℝ) (hα : α ≠ 0) {τ : ℝ}
    (hτ : τ ≠ 0) (x : pgmOpen) :
    (pgmMetric α hα x).toBilinForm.IsPseudosymmetric02
      ((pgmMetric α hα).conharmonicEndo (pgmMetric α hα).leviCivitaConnection x)
      (pgmStressEnergyTensor α hα τ x) ((-1 + α ^ 2) / (2 * pgmR x ^ 2)) :=
  (LinearMap.BilinForm.isPseudosymmetric02_iff _ _ _ _).mpr
    (endoDeriv02_conharmonicEndo_pgmStressEnergyTensor α hα hτ x)

private lemma tachibana02_pgmMetric_pgmBilin0 (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (a b u v : TangentSpace 𝓘(ℝ, PgmModel) x) :
    (pgmMetric α hα x).toBilinForm.tachibana02 (pgmBilin0 α hα x) a b u v =
      (pgmBilin1 α hα x a u * pgmBilin0 α hα x b v -
        pgmBilin1 α hα x b u * pgmBilin0 α hα x a v) +
      (pgmBilin1 α hα x a v * pgmBilin0 α hα x u b -
        pgmBilin1 α hα x b v * pgmBilin0 α hα x u a) := by
  simp only [tachibana02_apply, ContinuousLinearMap.toBilinForm_apply, pgmMetric_apply,
    pgmBilin0_eq_coord, pgmBilin1_eq_coord]
  ring

private lemma pgmBilin1_pgmCoordVec_eq_zero_of {α : ℝ} (hα : α ≠ 0) (x : pgmOpen)
    {p q : Fin 4} (hpq : ¬ (p = q ∧ (p = 2 ∨ p = 3))) :
    pgmBilin1 α hα x (pgmCoordVec p x) (pgmCoordVec q x) = 0 := by
  rw [pgmBilin1_eq_coord]
  fin_cases p <;> fin_cases q <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hpq ⊢ <;>
    simp only [pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero]
  all_goals exact absurd (by decide) hpq

private lemma pgmBilin0_pgmCoordVec_eq_zero_of {α : ℝ} (hα : α ≠ 0) (x : pgmOpen)
    {p q : Fin 4} (hpq : ¬ (p = q ∧ (p = 0 ∨ p = 1))) :
    pgmBilin0 α hα x (pgmCoordVec p x) (pgmCoordVec q x) = 0 := by
  rw [pgmBilin0_eq_coord]
  fin_cases p <;> fin_cases q <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hpq ⊢ <;>
    simp only [pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero,
      neg_zero]
  all_goals exact absurd (by decide) hpq

private lemma pgmBilin1_mul_pgmBilin0_coord_eq_zero {α : ℝ} (hα : α ≠ 0) (x : pgmOpen)
    {p q r s : Fin 4}
    (h : ¬ ((p = q ∧ (p = 2 ∨ p = 3)) ∧ (r = s ∧ (r = 0 ∨ r = 1)))) :
    pgmBilin1 α hα x (pgmCoordVec p x) (pgmCoordVec q x) *
      pgmBilin0 α hα x (pgmCoordVec r x) (pgmCoordVec s x) = 0 := by
  by_cases hpq : p = q ∧ (p = 2 ∨ p = 3)
  · have hrs : ¬ (r = s ∧ (r = 0 ∨ r = 1)) := fun hrs ↦ h ⟨hpq, hrs⟩
    rw [pgmBilin0_pgmCoordVec_eq_zero_of hα x hrs, mul_zero]
  · rw [pgmBilin1_pgmCoordVec_eq_zero_of hα x hpq, zero_mul]

/-- Coordinate components of `Q¹ = Q(g, T)` matching `main.tex:723-724` up to `-I_R` sign and
`τ` (`8` vs `8π`), together with vanishing of all non-matching coordinate entries. -/
theorem tachibana02_pgmStressEnergyTensor_pgmCoordVec (α : ℝ) (hα : α ≠ 0) {τ : ℝ} (hτ : τ ≠ 0)
    (x : pgmOpen) :
    let Q := (pgmMetric α hα x).toBilinForm.tachibana02 (pgmStressEnergyTensor α hα τ x)
    let e := fun i ↦ pgmCoordVec i x
    Q (e 0) (e 2) (e 0) (e 2) = (-1 + α ^ 2) / τ ∧
      Q (e 0) (e 3) (e 0) (e 3) = (-1 + α ^ 2) * Real.sin (pgmTheta x) ^ 2 / τ ∧
      Q (e 1) (e 2) (e 1) (e 2) = -(-1 + α ^ 2) / (τ * α ^ 2) ∧
      Q (e 1) (e 3) (e 1) (e 3) = -(-1 + α ^ 2) * Real.sin (pgmTheta x) ^ 2 / (τ * α ^ 2) ∧
      (∀ i j a b : Fin 4,
        ¬ (((i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3) ∨ (j = 0 ∨ j = 1) ∧ (i = 2 ∨ i = 3)) ∧
          (a = i ∧ b = j ∨ a = j ∧ b = i)) →
        Q (e a) (e b) (e i) (e j) = 0) := by
  have hr := pgmR_ne_zero x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [tachibana02_apply, ContinuousLinearMap.toBilinForm_apply, pgmMetric_apply,
      pgmStressEnergyTensor_eq α hα hτ, LinearMap.smul_apply, pgmBilin0_eq_coord,
      pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte, smul_eq_mul]
    field_simp [hτ, hr]; ring
  · simp only [tachibana02_apply, ContinuousLinearMap.toBilinForm_apply, pgmMetric_apply,
      pgmStressEnergyTensor_eq α hα hτ, LinearMap.smul_apply, pgmBilin0_eq_coord,
      pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte, smul_eq_mul]
    field_simp [hτ, hr]; ring
  · simp only [tachibana02_apply, ContinuousLinearMap.toBilinForm_apply, pgmMetric_apply,
      pgmStressEnergyTensor_eq α hα hτ, LinearMap.smul_apply, pgmBilin0_eq_coord,
      pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte, smul_eq_mul]
    field_simp [hα, hτ, hr]; ring
  · simp only [tachibana02_apply, ContinuousLinearMap.toBilinForm_apply, pgmMetric_apply,
      pgmStressEnergyTensor_eq α hα hτ, LinearMap.smul_apply, pgmBilin0_eq_coord,
      pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte, smul_eq_mul]
    field_simp [hα, hτ, hr]; ring
  · intro i j a b h
    rw [pgmStressEnergyTensor_eq α hα hτ, tachibana02_smul_right]
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [tachibana02_pgmMetric_pgmBilin0]
    have h1 : pgmBilin1 α hα x (pgmCoordVec a x) (pgmCoordVec i x) *
        pgmBilin0 α hα x (pgmCoordVec b x) (pgmCoordVec j x) = 0 :=
      pgmBilin1_mul_pgmBilin0_coord_eq_zero hα x fun ⟨⟨rfl, ha⟩, ⟨rfl, hb⟩⟩ ↦
        h ⟨Or.inr ⟨hb, ha⟩, Or.inl ⟨rfl, rfl⟩⟩
    have h2 : pgmBilin1 α hα x (pgmCoordVec b x) (pgmCoordVec i x) *
        pgmBilin0 α hα x (pgmCoordVec a x) (pgmCoordVec j x) = 0 :=
      pgmBilin1_mul_pgmBilin0_coord_eq_zero hα x fun ⟨⟨rfl, hb⟩, ⟨rfl, ha⟩⟩ ↦
        h ⟨Or.inr ⟨ha, hb⟩, Or.inr ⟨rfl, rfl⟩⟩
    have h3 : pgmBilin1 α hα x (pgmCoordVec a x) (pgmCoordVec j x) *
        pgmBilin0 α hα x (pgmCoordVec i x) (pgmCoordVec b x) = 0 :=
      pgmBilin1_mul_pgmBilin0_coord_eq_zero hα x fun ⟨⟨rfl, ha⟩, ⟨rfl, hi⟩⟩ ↦
        h ⟨Or.inl ⟨hi, ha⟩, Or.inr ⟨rfl, rfl⟩⟩
    have h4 : pgmBilin1 α hα x (pgmCoordVec b x) (pgmCoordVec j x) *
        pgmBilin0 α hα x (pgmCoordVec i x) (pgmCoordVec a x) = 0 :=
      pgmBilin1_mul_pgmBilin0_coord_eq_zero hα x fun ⟨⟨rfl, hb⟩, ⟨rfl, hi⟩⟩ ↦
        h ⟨Or.inl ⟨hi, hb⟩, Or.inl ⟨rfl, rfl⟩⟩
    rw [h1, h2, h3, h4, sub_zero, add_zero, mul_zero]

/-- Coordinate components of `C¹ = C · T` matching `main.tex:711` for general `τ ≠ 0` (`8` vs
`8π`), plus vanishing of all non-matching coordinate entries. -/
theorem endoDeriv02_weylEndo_pgmStressEnergyTensor_pgmCoordVec (α : ℝ) (hα : α ≠ 0) {τ : ℝ}
    (hτ : τ ≠ 0) (x : pgmOpen) :
    let cov := (pgmMetric α hα).leviCivitaConnection
    let C1 := fun a b u v ↦ LinearMap.endoDeriv02 ((pgmMetric α hα).weylEndo cov x a b)
      (pgmStressEnergyTensor α hα τ x) u v
    let e := fun i ↦ pgmCoordVec i x
    C1 (e 0) (e 2) (e 0) (e 2) = (-1 + α ^ 2) ^ 2 / (6 * τ * pgmR x ^ 2) ∧
      C1 (e 0) (e 3) (e 0) (e 3) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (6 * τ * pgmR x ^ 2) ∧
      C1 (e 1) (e 2) (e 1) (e 2) = -(-1 + α ^ 2) ^ 2 / (6 * τ * pgmR x ^ 2 * α ^ 2) ∧
      C1 (e 1) (e 3) (e 1) (e 3) =
        -(-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (6 * τ * pgmR x ^ 2 * α ^ 2) ∧
      (∀ i j a b : Fin 4,
        ¬ (((i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3) ∨ (j = 0 ∨ j = 1) ∧ (i = 2 ∨ i = 3)) ∧
          (a = i ∧ b = j ∨ a = j ∧ b = i)) →
        C1 (e a) (e b) (e i) (e j) = 0) := by
  have hQ := tachibana02_pgmStressEnergyTensor_pgmCoordVec α hα hτ x
  have hr := pgmR_ne_zero x
  simp only [endoDeriv02_weylEndo_pgmStressEnergyTensor α hα hτ, LinearMap.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, fun i j a b h ↦ by simp [hQ.2.2.2.2 i j a b h]⟩
  · rw [hQ.1]; field_simp [hτ, hr]
  · rw [hQ.2.1]; field_simp [hτ, hr]
  · rw [hQ.2.2.1]; field_simp [hα, hτ, hr]
  · rw [hQ.2.2.2.1]; field_simp [hα, hτ, hr]

/-- Coordinate components of `W¹ = W · T` matching `main.tex:715` for general `τ ≠ 0` (`8` vs
`8π`), plus vanishing of all non-matching coordinate entries. -/
theorem endoDeriv02_concircularEndo_pgmStressEnergyTensor_pgmCoordVec (α : ℝ) (hα : α ≠ 0)
    {τ : ℝ} (hτ : τ ≠ 0) (x : pgmOpen) :
    let cov := (pgmMetric α hα).leviCivitaConnection
    let W1 := fun a b u v ↦ LinearMap.endoDeriv02 ((pgmMetric α hα).concircularEndo cov x a b)
      (pgmStressEnergyTensor α hα τ x) u v
    let e := fun i ↦ pgmCoordVec i x
    W1 (e 0) (e 2) (e 0) (e 2) = (-1 + α ^ 2) ^ 2 / (6 * τ * pgmR x ^ 2) ∧
      W1 (e 0) (e 3) (e 0) (e 3) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (6 * τ * pgmR x ^ 2) ∧
      W1 (e 1) (e 2) (e 1) (e 2) = -(-1 + α ^ 2) ^ 2 / (6 * τ * pgmR x ^ 2 * α ^ 2) ∧
      W1 (e 1) (e 3) (e 1) (e 3) =
        -(-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (6 * τ * pgmR x ^ 2 * α ^ 2) ∧
      (∀ i j a b : Fin 4,
        ¬ (((i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3) ∨ (j = 0 ∨ j = 1) ∧ (i = 2 ∨ i = 3)) ∧
          (a = i ∧ b = j ∨ a = j ∧ b = i)) →
        W1 (e a) (e b) (e i) (e j) = 0) := by
  have hQ := tachibana02_pgmStressEnergyTensor_pgmCoordVec α hα hτ x
  have hr := pgmR_ne_zero x
  simp only [endoDeriv02_concircularEndo_pgmStressEnergyTensor α hα hτ, LinearMap.smul_apply,
    smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, fun i j a b h ↦ by simp [hQ.2.2.2.2 i j a b h]⟩
  · rw [hQ.1]; field_simp [hτ, hr]
  · rw [hQ.2.1]; field_simp [hτ, hr]
  · rw [hQ.2.2.1]; field_simp [hα, hτ, hr]
  · rw [hQ.2.2.2.1]; field_simp [hα, hτ, hr]

/-- Coordinate components of `K¹ = K · T` matching `main.tex:719` for general `τ ≠ 0` (`8` vs
`8π`), plus vanishing of all non-matching coordinate entries. -/
theorem endoDeriv02_conharmonicEndo_pgmStressEnergyTensor_pgmCoordVec (α : ℝ) (hα : α ≠ 0)
    {τ : ℝ} (hτ : τ ≠ 0) (x : pgmOpen) :
    let cov := (pgmMetric α hα).leviCivitaConnection
    let K1 := fun a b u v ↦ LinearMap.endoDeriv02 ((pgmMetric α hα).conharmonicEndo cov x a b)
      (pgmStressEnergyTensor α hα τ x) u v
    let e := fun i ↦ pgmCoordVec i x
    K1 (e 0) (e 2) (e 0) (e 2) = (-1 + α ^ 2) ^ 2 / (2 * τ * pgmR x ^ 2) ∧
      K1 (e 0) (e 3) (e 0) (e 3) =
        (-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (2 * τ * pgmR x ^ 2) ∧
      K1 (e 1) (e 2) (e 1) (e 2) = -(-1 + α ^ 2) ^ 2 / (2 * τ * pgmR x ^ 2 * α ^ 2) ∧
      K1 (e 1) (e 3) (e 1) (e 3) =
        -(-1 + α ^ 2) ^ 2 * Real.sin (pgmTheta x) ^ 2 / (2 * τ * pgmR x ^ 2 * α ^ 2) ∧
      (∀ i j a b : Fin 4,
        ¬ (((i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3) ∨ (j = 0 ∨ j = 1) ∧ (i = 2 ∨ i = 3)) ∧
          (a = i ∧ b = j ∨ a = j ∧ b = i)) →
        K1 (e a) (e b) (e i) (e j) = 0) := by
  have hQ := tachibana02_pgmStressEnergyTensor_pgmCoordVec α hα hτ x
  have hr := pgmR_ne_zero x
  simp only [endoDeriv02_conharmonicEndo_pgmStressEnergyTensor α hα hτ, LinearMap.smul_apply,
    smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, fun i j a b h ↦ by simp [hQ.2.2.2.2 i j a b h]⟩
  · rw [hQ.1]; field_simp [hτ, hr]
  · rw [hQ.2.1]; field_simp [hτ, hr]
  · rw [hQ.2.2.1]; field_simp [hα, hτ, hr]
  · rw [hQ.2.2.2.1]; field_simp [hα, hτ, hr]

private lemma not_isPseudosymmetric02_sign_refute {α τ r L : ℝ} (hα1 : α ^ 2 ≠ 1) (hτ : τ ≠ 0)
    (hr : r ≠ 0) (hL : 0 < L)
    (heq : (-1 + α ^ 2) ^ 2 / (L * τ * r ^ 2) =
      -((-1 + α ^ 2) / (L * r ^ 2)) * ((-1 + α ^ 2) / τ)) : False := by
  have hm := congrArg (· * (L * τ * r ^ 2)) heq
  field_simp [hL.ne', hτ, hr] at hm
  exact hα1 (by nlinarith)

private lemma not_isPseudosymmetric02_paper_sign_of {α τ L : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1)
    (hτ : τ ≠ 0) (x : pgmOpen) (hL : 0 < L)
    {I : TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, PgmModel) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, PgmModel) x}
    (hc : LinearMap.endoDeriv02 (I (pgmCoordVec 0 x) (pgmCoordVec 2 x))
        (pgmStressEnergyTensor α hα τ x) (pgmCoordVec 0 x) (pgmCoordVec 2 x) =
      (-1 + α ^ 2) ^ 2 / (L * τ * pgmR x ^ 2))
    (h : (pgmMetric α hα x).toBilinForm.IsPseudosymmetric02 I
      (pgmStressEnergyTensor α hα τ x) (-((-1 + α ^ 2) / (L * pgmR x ^ 2)))) : False := by
  rw [LinearMap.BilinForm.isPseudosymmetric02_iff] at h
  have hq := (tachibana02_pgmStressEnergyTensor_pgmCoordVec α hα hτ x).1
  dsimp only at hq
  have hev := congr($(h (pgmCoordVec 0 x) (pgmCoordVec 2 x)) (pgmCoordVec 0 x) (pgmCoordVec 2 x))
  simp only [LinearMap.smul_apply, smul_eq_mul] at hev
  rw [hc, hq] at hev
  exact not_isPseudosymmetric02_sign_refute hα1 hτ (pgmR_ne_zero x) hL hev

/-- Refutation of `main.tex:733`: under Section 2 `I_R`, `C · T = -((-1 + α²) / (6 r²)) Q(g, T)`
is false whenever `α² ≠ 1` and `τ ≠ 0`. -/
theorem not_isPseudosymmetric02_weylEndo_pgmStressEnergyTensor_paper_sign {α : ℝ} (hα : α ≠ 0)
    (hα1 : α ^ 2 ≠ 1) {τ : ℝ} (hτ : τ ≠ 0) (x : pgmOpen) :
    ¬ (pgmMetric α hα x).toBilinForm.IsPseudosymmetric02
        ((pgmMetric α hα).weylEndo (pgmMetric α hα).leviCivitaConnection x)
        (pgmStressEnergyTensor α hα τ x) (-((-1 + α ^ 2) / (6 * pgmR x ^ 2))) := by
  intro h
  have hc := (endoDeriv02_weylEndo_pgmStressEnergyTensor_pgmCoordVec α hα hτ x).1
  dsimp only at hc
  exact not_isPseudosymmetric02_paper_sign_of hα hα1 hτ x (by norm_num) hc h

/-- Refutation of `main.tex:735`: under Section 2 `I_R`, `W · T = -((-1 + α²) / (6 r²)) Q(g, T)`
is false whenever `α² ≠ 1` and `τ ≠ 0`. -/
theorem not_isPseudosymmetric02_concircularEndo_pgmStressEnergyTensor_paper_sign {α : ℝ}
    (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1) {τ : ℝ} (hτ : τ ≠ 0) (x : pgmOpen) :
    ¬ (pgmMetric α hα x).toBilinForm.IsPseudosymmetric02
        ((pgmMetric α hα).concircularEndo (pgmMetric α hα).leviCivitaConnection x)
        (pgmStressEnergyTensor α hα τ x) (-((-1 + α ^ 2) / (6 * pgmR x ^ 2))) := by
  intro h
  have hc := (endoDeriv02_concircularEndo_pgmStressEnergyTensor_pgmCoordVec α hα hτ x).1
  dsimp only at hc
  exact not_isPseudosymmetric02_paper_sign_of hα hα1 hτ x (by norm_num) hc h

/-- Refutation of `main.tex:737`: under Section 2 `I_R`, `K · T = -((-1 + α²) / (2 r²)) Q(g, T)`
is false whenever `α² ≠ 1` and `τ ≠ 0`. -/
theorem not_isPseudosymmetric02_conharmonicEndo_pgmStressEnergyTensor_paper_sign {α : ℝ}
    (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1) {τ : ℝ} (hτ : τ ≠ 0) (x : pgmOpen) :
    ¬ (pgmMetric α hα x).toBilinForm.IsPseudosymmetric02
        ((pgmMetric α hα).conharmonicEndo (pgmMetric α hα).leviCivitaConnection x)
        (pgmStressEnergyTensor α hα τ x) (-((-1 + α ^ 2) / (2 * pgmR x ^ 2))) := by
  intro h
  have hc := (endoDeriv02_conharmonicEndo_pgmStressEnergyTensor_pgmCoordVec α hα hτ x).1
  dsimp only at hc
  exact not_isPseudosymmetric02_paper_sign_of hα hα1 hτ x (by norm_num) hc h

/-! ### 5. Theorem 4.1(iv): Mantica–Molinari Compatibility and Projective Refutation -/

private lemma metricOp_pgmBilin0 (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    (pgmMetric α hα x).toBilinForm.metricOp ((pgmMetric α hα).nondegenerate x)
      (pgmBilin0 α hα x) = pgmProj0 x := by
  symm
  rw [LinearMap.BilinForm.eq_metricOp_iff]
  intro u v
  rw [ContinuousLinearMap.toBilinForm_apply, pgmBilin0_apply,
    ← pgmMetric_pgmProj0_comm α hα x (pgmProj0 x u) v, pgmProj0_idem]

private lemma metricOp_pgmStressEnergyTensor (α : ℝ) (hα : α ≠ 0) (τ : ℝ) (x : pgmOpen) :
    (pgmMetric α hα x).toBilinForm.metricOp ((pgmMetric α hα).nondegenerate x)
        (pgmStressEnergyTensor α hα τ x) =
      -((1 - α ^ 2) * τ⁻¹ / pgmR x ^ 2) • pgmProj0 x := by
  rw [pgmStressEnergyTensor_eq_inv α hα τ x, LinearMap.BilinForm.metricOp_smul, metricOp_pgmBilin0]

private lemma isCompatibleEndo04_pgmProj0_kulkarni_zero_zero (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    IsCompatibleEndo04 (pgmProj0 x) (kulkarniNomizu (pgmBilin0 α hα x) (pgmBilin0 α hα x)) := by
  rw [isCompatibleEndo04_iff]
  intro u₁ w u₂ u₃
  simp only [pgmProj0_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    kulkarniNomizu_apply, pgmBilin0_eq_coord, pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte,
    smul_eq_mul]
  ring

private lemma isCompatibleEndo04_pgmProj0_kulkarni_one_one (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    IsCompatibleEndo04 (pgmProj0 x) (kulkarniNomizu (pgmBilin1 α hα x) (pgmBilin1 α hα x)) := by
  rw [isCompatibleEndo04_iff]
  intro u₁ w u₂ u₃
  simp only [kulkarniNomizu_apply, pgmBilin1_apply, pgmProj1_pgmProj0, map_zero,
    _root_.zero_apply, zero_mul, mul_zero, add_zero, sub_self]

private lemma isCompatibleEndo04_pgmProj0_kulkarni_zero_one (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    IsCompatibleEndo04 (pgmProj0 x) (kulkarniNomizu (pgmBilin0 α hα x) (pgmBilin1 α hα x)) := by
  rw [isCompatibleEndo04_iff]
  intro u₁ w u₂ u₃
  simp only [pgmProj0_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    kulkarniNomizu_apply, pgmBilin0_eq_coord, pgmBilin1_eq_coord, pgmCoordForm_pgmCoordVec,
    Fin.reduceEq, ↓reduceIte, smul_eq_mul]
  ring

/-- **Theorem 4.1(iv)** (`main.tex:741`): `pgmStressEnergyTensor` is Riemann compatible (`R`). -/
theorem isCompatibleBilin04_stressEnergy_riemann_pgmMetric (α : ℝ) (hα : α ≠ 0) (τ : ℝ) :
    (pgmMetric α hα).IsCompatibleBilin04 (pgmStressEnergyTensor α hα τ)
      ((pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection) := by
  rw [ContMDiffNondegenerateMetric.isCompatibleBilin04_iff]
  intro x
  rw [isCompatibleEndo04_iff]
  intro u₁ w u₂ u₃
  rw [metricOp_pgmStressEnergyTensor, riemannTensor_pgmMetric_eq_kulkarniNomizu]
  simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
  have h1 := (isCompatibleEndo04_iff _ _).mp
    (isCompatibleEndo04_pgmProj0_kulkarni_one_one α hα x) u₁ w u₂ u₃
  linear_combination (-((1 - α ^ 2) * τ⁻¹ / pgmR x ^ 2) * (((1 - α ^ 2) / pgmR x ^ 2) / 2)) * h1

/-- **Theorem 4.1(iv)** (`main.tex:741`): `pgmStressEnergyTensor` is first-pair Riemann
compatible (`R`). -/
theorem isFirstPairCompatibleBilin04_stressEnergy_riemann_pgmMetric (α : ℝ) (hα : α ≠ 0) (τ : ℝ) :
    (pgmMetric α hα).IsFirstPairCompatibleBilin04 (pgmStressEnergyTensor α hα τ)
      ((pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection) :=
  ((pgmMetric α hα).isCompatibleBilin04_iff_isFirstPairCompatibleBilin04
    ((pgmMetric α hα).isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
      |>.riemannTensor_swap_pairs
      (pgmMetric α hα).isLeviCivitaConnection_leviCivitaConnection.torsion) _).mp
    (isCompatibleBilin04_stressEnergy_riemann_pgmMetric α hα τ)

/-- **Theorem 4.1(iv)** (`main.tex:741`): `pgmStressEnergyTensor` is conformally compatible (`C`).
-/
theorem isCompatibleBilin04_stressEnergy_weyl_pgmMetric (α : ℝ) (hα : α ≠ 0) (τ : ℝ) :
    (pgmMetric α hα).IsCompatibleBilin04 (pgmStressEnergyTensor α hα τ)
      ((pgmMetric α hα).weylTensor (pgmMetric α hα).leviCivitaConnection) := by
  rw [ContMDiffNondegenerateMetric.isCompatibleBilin04_iff]
  intro x
  rw [isCompatibleEndo04_iff]
  intro u₁ w u₂ u₃
  rw [metricOp_pgmStressEnergyTensor, weylTensor_pgmMetric]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, map_smul,
    smul_eq_mul]
  have h00 := (isCompatibleEndo04_iff _ _).mp
    (isCompatibleEndo04_pgmProj0_kulkarni_zero_zero α hα x) u₁ w u₂ u₃
  have h11 := (isCompatibleEndo04_iff _ _).mp
    (isCompatibleEndo04_pgmProj0_kulkarni_one_one α hα x) u₁ w u₂ u₃
  have h01 := (isCompatibleEndo04_iff _ _).mp
    (isCompatibleEndo04_pgmProj0_kulkarni_zero_one α hα x) u₁ w u₂ u₃
  linear_combination (-((1 - α ^ 2) * τ⁻¹ / pgmR x ^ 2) * ((1 - α ^ 2) / (6 * pgmR x ^ 2))) *
    (h11 + h00 - h01)

/-- **Theorem 4.1(iv)** (`main.tex:741`): `pgmStressEnergyTensor` is first-pair conformally
compatible (`C`). -/
theorem isFirstPairCompatibleBilin04_stressEnergy_weyl_pgmMetric (α : ℝ) (hα : α ≠ 0) (τ : ℝ) :
    (pgmMetric α hα).IsFirstPairCompatibleBilin04 (pgmStressEnergyTensor α hα τ)
      ((pgmMetric α hα).weylTensor (pgmMetric α hα).leviCivitaConnection) :=
  ((pgmMetric α hα).isCompatibleBilin04_iff_isFirstPairCompatibleBilin04
    ((pgmMetric α hα).isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
      |>.weylTensor_swap_pairs
      (pgmMetric α hα).isLeviCivitaConnection_leviCivitaConnection.torsion) _).mp
    (isCompatibleBilin04_stressEnergy_weyl_pgmMetric α hα τ)

/-- **Theorem 4.1(iv)** (`main.tex:741`): `pgmStressEnergyTensor` is concircularly compatible
(`W`). -/
theorem isCompatibleBilin04_stressEnergy_concircular_pgmMetric (α : ℝ) (hα : α ≠ 0) (τ : ℝ) :
    (pgmMetric α hα).IsCompatibleBilin04 (pgmStressEnergyTensor α hα τ)
      ((pgmMetric α hα).concircularTensor (pgmMetric α hα).leviCivitaConnection) := by
  rw [ContMDiffNondegenerateMetric.isCompatibleBilin04_iff]
  intro x
  rw [isCompatibleEndo04_iff]
  intro u₁ w u₂ u₃
  rw [metricOp_pgmStressEnergyTensor, concircularTensor_pgmMetric]
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, map_smul, smul_eq_mul]
  have h00 := (isCompatibleEndo04_iff _ _).mp
    (isCompatibleEndo04_pgmProj0_kulkarni_zero_zero α hα x) u₁ w u₂ u₃
  have h11 := (isCompatibleEndo04_iff _ _).mp
    (isCompatibleEndo04_pgmProj0_kulkarni_one_one α hα x) u₁ w u₂ u₃
  have h01 := (isCompatibleEndo04_iff _ _).mp
    (isCompatibleEndo04_pgmProj0_kulkarni_zero_one α hα x) u₁ w u₂ u₃
  linear_combination (-((1 - α ^ 2) * τ⁻¹ / pgmR x ^ 2) * ((1 - α ^ 2) / (12 * pgmR x ^ 2))) *
    (5 * h11 - h00 - 2 * h01)

/-- **Theorem 4.1(iv)** (`main.tex:741`): `pgmStressEnergyTensor` is first-pair concircularly
compatible (`W`). -/
theorem isFirstPairCompatibleBilin04_stressEnergy_concircular_pgmMetric (α : ℝ) (hα : α ≠ 0)
    (τ : ℝ) :
    (pgmMetric α hα).IsFirstPairCompatibleBilin04 (pgmStressEnergyTensor α hα τ)
      ((pgmMetric α hα).concircularTensor (pgmMetric α hα).leviCivitaConnection) :=
  ((pgmMetric α hα).isCompatibleBilin04_iff_isFirstPairCompatibleBilin04
    ((pgmMetric α hα).isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
      |>.concircularTensor_swap_pairs
      (pgmMetric α hα).isLeviCivitaConnection_leviCivitaConnection.torsion) _).mp
    (isCompatibleBilin04_stressEnergy_concircular_pgmMetric α hα τ)

/-- **Theorem 4.1(iv)** (`main.tex:741`): `pgmStressEnergyTensor` is conharmonically compatible
(`K`). -/
theorem isCompatibleBilin04_stressEnergy_conharmonic_pgmMetric (α : ℝ) (hα : α ≠ 0) (τ : ℝ) :
    (pgmMetric α hα).IsCompatibleBilin04 (pgmStressEnergyTensor α hα τ)
      ((pgmMetric α hα).conharmonicTensor (pgmMetric α hα).leviCivitaConnection) := by
  rw [ContMDiffNondegenerateMetric.isCompatibleBilin04_iff]
  intro x
  rw [isCompatibleEndo04_iff]
  intro u₁ w u₂ u₃
  rw [metricOp_pgmStressEnergyTensor, conharmonicTensor_pgmMetric]
  simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
  have h01 := (isCompatibleEndo04_iff _ _).mp
    (isCompatibleEndo04_pgmProj0_kulkarni_zero_one α hα x) u₁ w u₂ u₃
  linear_combination (-((1 - α ^ 2) * τ⁻¹ / pgmR x ^ 2) * (-((1 - α ^ 2) / (2 * pgmR x ^ 2)))) *
    h01

/-- **Theorem 4.1(iv)** (`main.tex:741`): `pgmStressEnergyTensor` is first-pair conharmonically
compatible (`K`). -/
theorem isFirstPairCompatibleBilin04_stressEnergy_conharmonic_pgmMetric (α : ℝ) (hα : α ≠ 0)
    (τ : ℝ) :
    (pgmMetric α hα).IsFirstPairCompatibleBilin04 (pgmStressEnergyTensor α hα τ)
      ((pgmMetric α hα).conharmonicTensor (pgmMetric α hα).leviCivitaConnection) :=
  ((pgmMetric α hα).isCompatibleBilin04_iff_isFirstPairCompatibleBilin04
    ((pgmMetric α hα).isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
      |>.conharmonicTensor_swap_pairs
      (pgmMetric α hα).isLeviCivitaConnection_leviCivitaConnection.torsion) _).mp
    (isCompatibleBilin04_stressEnergy_conharmonic_pgmMetric α hα τ)

/-- **Theorem 4.1(iv)** (`main.tex:741`): `pgmStressEnergyTensor` is first-pair projectively
compatible (`P`), repairing the literal Def. 2.7 (`main.tex:236`) slot placement. -/
theorem isFirstPairCompatibleBilin04_stressEnergy_projective_pgmMetric (α : ℝ) (hα : α ≠ 0)
    (τ : ℝ) :
    (pgmMetric α hα).IsFirstPairCompatibleBilin04 (pgmStressEnergyTensor α hα τ)
      ((pgmMetric α hα).projectiveTensor (pgmMetric α hα).leviCivitaConnection) := by
  rw [ContMDiffNondegenerateMetric.isFirstPairCompatibleBilin04_iff]
  intro x
  rw [isFirstPairCompatibleEndo04_iff]
  intro u₁ w u₂ u₃
  rw [metricOp_pgmStressEnergyTensor]
  simp only [LinearMap.smul_apply, projectiveTensor_pgmMetric_apply, pgmBilin1_apply,
    map_smul, pgmProj1_pgmProj0, map_zero, mul_zero, zero_mul, sub_self, smul_zero, add_zero]

/-- Exact nonzero cyclic sum `∑_{cyc} P(I_T η₁, ι, η₂, η₃)` of literal Def. 2.7 (`main.tex:236`)
at `(e₀, e₂, e₂, e₀)` on `pgmEquatorialPt`: equals `-(1 - α²)² / (3 τ)`. -/
theorem projectiveTensor_metricOp_stressEnergy_equatorial_cyclic (α : ℝ) (hα : α ≠ 0) {τ : ℝ}
    (hτ : τ ≠ 0) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    let P := g.projectiveTensor cov pgmEquatorialPt
    let L := (g pgmEquatorialPt).toBilinForm.metricOp (g.nondegenerate pgmEquatorialPt)
      (pgmStressEnergyTensor α hα τ pgmEquatorialPt)
    let e0 := pgmCoordVec 0 pgmEquatorialPt
    let e2 := pgmCoordVec 2 pgmEquatorialPt
    P (L e0) e2 e2 e0 + P (L e2) e2 e0 e0 + P (L e0) e2 e0 e2 = -(1 - α ^ 2) ^ 2 / (3 * τ) := by
  simp only [metricOp_pgmStressEnergyTensor, LinearMap.smul_apply, smul_eq_mul, pgmR_equatorialPt,
    one_pow, div_one, pgmProj0_apply, pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte,
    one_smul, zero_smul, add_zero, map_smul, map_zero, LinearMap.zero_apply,
    projectiveTensor_pgmMetric_apply, pgmBilin0_eq_coord, pgmBilin1_eq_coord]
  field_simp [hτ]; ring

/-- Refutation of literal Def. 2.7 (`main.tex:236`) projective compatibility in Theorem 4.1(iv)
(`main.tex:741`): `pgmStressEnergyTensor` fails `IsCompatibleBilin04` for `P` at `(e₀, e₂, e₂, e₀)`
on `pgmEquatorialPt` whenever `α² ≠ 1` and `τ ≠ 0`. -/
theorem not_isCompatibleBilin04_stressEnergy_projective_pgmMetric {α : ℝ} (hα : α ≠ 0)
    (hα1 : α ^ 2 ≠ 1) {τ : ℝ} (hτ : τ ≠ 0) :
    ¬ (pgmMetric α hα).IsCompatibleBilin04 (pgmStressEnergyTensor α hα τ)
        ((pgmMetric α hα).projectiveTensor (pgmMetric α hα).leviCivitaConnection) := by
  intro h
  rw [ContMDiffNondegenerateMetric.isCompatibleBilin04_iff] at h
  have hpt := h pgmEquatorialPt
  rw [isCompatibleEndo04_iff] at hpt
  have hcyc := hpt (pgmCoordVec 0 pgmEquatorialPt) (pgmCoordVec 2 pgmEquatorialPt)
    (pgmCoordVec 2 pgmEquatorialPt) (pgmCoordVec 0 pgmEquatorialPt)
  rw [projectiveTensor_metricOp_stressEnergy_equatorial_cyclic α hα hτ] at hcyc
  have hm := congrArg (· * (3 * τ)) hcyc
  field_simp [hτ] at hm
  exact hα1 (by nlinarith)

/-! ### 6. Bundled Summary of Theorem 4.1 and Non-Vacuity Benchmark -/

/-- Bundled statement of **Theorem 4.1** (, `main.tex:729-743`) on
`(pgmOpen, pgmMetric α hα)` for any `α ≠ 0` and `τ ≠ 0`:
exact formula for `T`, conformal/concircular/conharmonic pseudosymmetry `(i)–(iii)`, and
Mantica–Molinari compatibility `(iv)` for `R, C, W, K` (both slot orders) and `P` (first-pair). -/
theorem pgmEnergyMomentumProperties (α : ℝ) (hα : α ≠ 0) {τ : ℝ} (hτ : τ ≠ 0) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    let T := pgmStressEnergyTensor α hα τ
    (∀ x : pgmOpen, T x = -((1 - α ^ 2) / (τ * pgmR x ^ 2)) • pgmBilin0 α hα x) ∧
      (∀ x : pgmOpen, (g x).toBilinForm.IsPseudosymmetric02 (g.weylEndo cov x) (T x)
        ((-1 + α ^ 2) / (6 * pgmR x ^ 2))) ∧
      (∀ x : pgmOpen, (g x).toBilinForm.IsPseudosymmetric02 (g.concircularEndo cov x) (T x)
        ((-1 + α ^ 2) / (6 * pgmR x ^ 2))) ∧
      (∀ x : pgmOpen, (g x).toBilinForm.IsPseudosymmetric02 (g.conharmonicEndo cov x) (T x)
        ((-1 + α ^ 2) / (2 * pgmR x ^ 2))) ∧
      g.IsCompatibleBilin04 T (g.riemannTensor cov) ∧
      g.IsCompatibleBilin04 T (g.weylTensor cov) ∧
      g.IsCompatibleBilin04 T (g.concircularTensor cov) ∧
      g.IsCompatibleBilin04 T (g.conharmonicTensor cov) ∧
      g.IsFirstPairCompatibleBilin04 T (g.riemannTensor cov) ∧
      g.IsFirstPairCompatibleBilin04 T (g.weylTensor cov) ∧
      g.IsFirstPairCompatibleBilin04 T (g.concircularTensor cov) ∧
      g.IsFirstPairCompatibleBilin04 T (g.conharmonicTensor cov) ∧
      g.IsFirstPairCompatibleBilin04 T (g.projectiveTensor cov) :=
  ⟨pgmStressEnergyTensor_eq α hα hτ,
    isPseudosymmetric02_weylEndo_pgmStressEnergyTensor α hα hτ,
    isPseudosymmetric02_concircularEndo_pgmStressEnergyTensor α hα hτ,
    isPseudosymmetric02_conharmonicEndo_pgmStressEnergyTensor α hα hτ,
    isCompatibleBilin04_stressEnergy_riemann_pgmMetric α hα τ,
    isCompatibleBilin04_stressEnergy_weyl_pgmMetric α hα τ,
    isCompatibleBilin04_stressEnergy_concircular_pgmMetric α hα τ,
    isCompatibleBilin04_stressEnergy_conharmonic_pgmMetric α hα τ,
    isFirstPairCompatibleBilin04_stressEnergy_riemann_pgmMetric α hα τ,
    isFirstPairCompatibleBilin04_stressEnergy_weyl_pgmMetric α hα τ,
    isFirstPairCompatibleBilin04_stressEnergy_concircular_pgmMetric α hα τ,
    isFirstPairCompatibleBilin04_stressEnergy_conharmonic_pgmMetric α hα τ,
    isFirstPairCompatibleBilin04_stressEnergy_projective_pgmMetric α hα τ⟩

/-- Concrete non-vacuity witness at `α = 1 / 2`, `τ = 8π`, and `pgmEquatorialPt`:
all Theorem 4.1 properties hold jointly with `T_{00} = 3 / (32π) ≠ 0`, nonzero `(C · T)_{0202}`,
and explicit refutation of literal Def. 2.7 projective compatibility. -/
theorem pgmEnergyMomentum_benchmark_half :
    let α : ℝ := 1 / 2
    let hα : α ≠ 0 := by norm_num
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    let T := pgmStressEnergyTensor α hα pgmPhysicalTau
    let e0 := pgmCoordVec 0 pgmEquatorialPt
    let e2 := pgmCoordVec 2 pgmEquatorialPt
    T pgmEquatorialPt e0 e0 = 3 / (32 * Real.pi) ∧
      T pgmEquatorialPt e0 e0 ≠ 0 ∧
      LinearMap.endoDeriv02 (g.weylEndo cov pgmEquatorialPt e0 e2) (T pgmEquatorialPt) e0 e2 =
        3 / (256 * Real.pi) ∧
      ¬ g.IsCompatibleBilin04 T (g.projectiveTensor cov) := by
  have hα : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hα1 : (1 / 2 : ℝ) ^ 2 ≠ 1 := by norm_num
  refine ⟨?_, ?_, ?_,
    not_isCompatibleBilin04_stressEnergy_projective_pgmMetric hα hα1 pgmPhysicalTau_ne_zero⟩
  · have ht := (pgmStressEnergyTensor_pgmCoordVec (1 / 2) hα pgmPhysicalTau_ne_zero
      pgmEquatorialPt).1
    rw [ht, pgmR_equatorialPt, pgmPhysicalTau_def]; ring
  · have ht := (pgmStressEnergyTensor_pgmCoordVec (1 / 2) hα pgmPhysicalTau_ne_zero
      pgmEquatorialPt).1
    rw [ht, pgmR_equatorialPt, pgmPhysicalTau_def]; positivity
  · have hc := (endoDeriv02_weylEndo_pgmStressEnergyTensor_pgmCoordVec (1 / 2) hα
      pgmPhysicalTau_ne_zero pgmEquatorialPt).1
    dsimp only at hc
    rw [hc, pgmR_equatorialPt, pgmPhysicalTau_def]; ring

end
end Papers.arxiv_2301_04897
