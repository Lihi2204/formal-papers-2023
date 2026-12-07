module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yen-Chi Lee, Yun-Feng Lo, Jen-Ming Wu,
   Min-Hsiu Hsieh, "Characterizing First Arrival Position Channels: Noise Distribution and
   Capacity Analysis", arXiv:2306.08353 (v3), https://arxiv.org/abs/2306.08353. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoSDE
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Probability.BrownianMotion.Filtered

/-!
# Physical Advection-Diffusion PDE and Itô SDE Models (`arXiv:2306.08353v3`, Section II-A)

This module formalizes Section II-A (`section2-1.tex`) of Lee, Lo, Wu, and Hsieh
(`arXiv:2306.08353v3`) under standard Lean axioms:

- Macroscopic advection-diffusion equation (`SolvesAdvectionDiffusion`),
- Microscopic time-homogeneous Itô diffusion (`IsTimeHomogeneousItoDiffusion`) via
  `ProbabilityTheory.IsVectorMultiItoProcess`, instantiated on `driftedIsotropicBrownian`
  (`isTimeHomogeneousItoDiffusion_driftedIsotropicBrownian`,
  `isTimeHomogeneousItoDiffusion_multiWiener`, `exists_nontrivial_isTimeHomogeneousItoDiffusion`),
- Kolmogorov forward / Fokker–Planck equation (`SolvesFokkerPlanck`), exact operator and solution
  equivalence under time-invariant drift and constant scalar isotropic volatility `σ = σ₀ I_D`
  (`D = σ₀² / 2`), and scalar concentration linearity (`SolvesAdvectionDiffusion.const_mul`).

## Main declarations

- `Papers.«arxiv-2306.08353».coordPartial`, `Papers.«arxiv-2306.08353».euclideanDivergence`,
  `Papers.«arxiv-2306.08353».euclideanHessianMatrix`
- `Papers.«arxiv-2306.08353».advectionDiffusionLHS`,
  `Papers.«arxiv-2306.08353».advectionDiffusionRHS`,
  `Papers.«arxiv-2306.08353».SolvesAdvectionDiffusion`,
  `Papers.«arxiv-2306.08353».SolvesAdvectionDiffusion.const_mul`
- `Papers.«arxiv-2306.08353».IsTimeHomogeneousItoDiffusion`,
  `Papers.«arxiv-2306.08353».driftedIsotropicBrownian`,
  `Papers.«arxiv-2306.08353».isTimeHomogeneousItoDiffusion_driftedIsotropicBrownian`,
  `Papers.«arxiv-2306.08353».isTimeHomogeneousItoDiffusion_multiWiener`,
  `Papers.«arxiv-2306.08353».exists_nontrivial_isTimeHomogeneousItoDiffusion`
- `Papers.«arxiv-2306.08353».diffusionMatrix`,
  `Papers.«arxiv-2306.08353».fokkerPlanckRHS`,
  `Papers.«arxiv-2306.08353».SolvesFokkerPlanck`,
  `Papers.«arxiv-2306.08353».fokkerPlanckRHS_isotropic_eq`,
  `Papers.«arxiv-2306.08353».solvesAdvectionDiffusion_iff_solvesFokkerPlanck`

## Source correspondence

- `section2-1.tex`, lines 10–35 and Footnote 1 (`\label{ad-eq}`): `advectionDiffusionLHS`,
  `advectionDiffusionRHS`, `SolvesAdvectionDiffusion`, `SolvesAdvectionDiffusion.const_mul`.
- `section2-1.tex`, lines 36–76 (`\label{eq:IP}`, `\label{eq:Fokker-Planck}`):
  `IsTimeHomogeneousItoDiffusion`, `driftedIsotropicBrownian`,
  `isTimeHomogeneousItoDiffusion_driftedIsotropicBrownian`, `diffusionMatrix`, `fokkerPlanckRHS`,
  `SolvesFokkerPlanck`, `fokkerPlanckRHS_isotropic_eq`,
  `solvesAdvectionDiffusion_iff_solvesFokkerPlanck`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_08353

open InnerProductSpace Laplacian Matrix MeasureTheory ProbabilityTheory Real Set TauCeti
  TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

section PhysicalModel

variable {D : ℕ}

/-- Directional partial derivative along the `i`-th standard orthonormal basis vector of
`EuclideanSpace ℝ (Fin D)`. -/
def coordPartial (i : Fin D) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Definitional unfolding of `coordPartial`. -/
theorem coordPartial_def (i : Fin D) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    coordPartial i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := rfl

/-- Euclidean divergence `∇ · F = ∑ᵢ ∂_{xᵢ} Fᵢ` on `EuclideanSpace ℝ (Fin D)`. -/
def euclideanDivergence
    (F : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ i : Fin D, coordPartial i (fun y ↦ F y i) x

/-- Definitional unfolding of `euclideanDivergence`. -/
theorem euclideanDivergence_def
    (F : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) :
    euclideanDivergence F x = ∑ i : Fin D, coordPartial i (fun y ↦ F y i) x := rfl

/-- Euclidean Hessian matrix `(∂² f / ∂xᵢ ∂xⱼ)_{i, j}` on `EuclideanSpace ℝ (Fin D)`. -/
def euclideanHessianMatrix (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun i j ↦ iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]

/-- Definitional unfolding of `euclideanHessianMatrix`. -/
theorem euclideanHessianMatrix_def (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    euclideanHessianMatrix f x = Matrix.of fun i j ↦
      iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := rfl

@[simp, grind =]
theorem euclideanHessianMatrix_apply (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (i j : Fin D) :
    euclideanHessianMatrix f x i j =
      iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := rfl

/-- Left-hand side `∂_t c(x, t) + ∇ · (c(x, t) v(x, t))` of the macroscopic advection-diffusion
equation. -/
def advectionDiffusionLHS
    (v : ℝ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (c : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  deriv (fun s ↦ c s x) t + euclideanDivergence (fun y ↦ c t y • v t y) x

/-- Right-hand side `D Δ c(x, t)` of the macroscopic advection-diffusion equation. -/
def advectionDiffusionRHS (diffCoeff : ℝ)
    (c : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  diffCoeff * Δ (c t) x

/-- Classical solution predicate for the macroscopic advection-diffusion PDE
`∂_t c + ∇ · (v c) = D Δ c` for `t > 0` and `x ∈ ℝ^D`. -/
def SolvesAdvectionDiffusion (diffCoeff : ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (c : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) : Prop :=
  ∀ t > 0, ∀ x : EuclideanSpace ℝ (Fin D),
    advectionDiffusionLHS v c t x = advectionDiffusionRHS diffCoeff c t x

/-- Definitional unfolding of `SolvesAdvectionDiffusion`. -/
@[simp, grind =]
theorem solvesAdvectionDiffusion_iff (diffCoeff : ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (c : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) :
    SolvesAdvectionDiffusion diffCoeff v c ↔
      ∀ t > 0, ∀ x : EuclideanSpace ℝ (Fin D),
        advectionDiffusionLHS v c t x = advectionDiffusionRHS diffCoeff c t x := Iff.rfl

/-- Time-homogeneous `D`-dimensional Itô diffusion `dX_t = b(X_t) dt + σ(X_t) dB_t` with
deterministic emission point `x₀`, realized via `ProbabilityTheory.IsVectorMultiItoProcess`. -/
def IsTimeHomogeneousItoDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (B : Fin D → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hB : ∀ k : Fin D, IsFilteredPreBrownianReal ℱ (B k) P)
    (b : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (σ : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin D)) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin D)) : Prop :=
  IsVectorMultiItoProcess ℱ B P hB X (fun _ ↦ x₀) (fun t ω ↦ b (X t ω))
    (fun k t ω ↦ WithLp.toLp 2 (fun j : Fin D ↦ σ (X t ω) j k))

/-- Definitional unfolding of `IsTimeHomogeneousItoDiffusion`. -/
@[simp, grind =]
theorem isTimeHomogeneousItoDiffusion_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (B : Fin D → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hB : ∀ k : Fin D, IsFilteredPreBrownianReal ℱ (B k) P)
    (b : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (σ : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin D)) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin D)) :
    IsTimeHomogeneousItoDiffusion ℱ B P hB b σ x₀ X ↔
      IsVectorMultiItoProcess ℱ B P hB X (fun _ ↦ x₀) (fun t ω ↦ b (X t ω))
        (fun k t ω ↦ WithLp.toLp 2 (fun j : Fin D ↦ σ (X t ω) j k)) := Iff.rfl

/-- Constant-drift isotropic Euclidean Brownian motion trajectory
`X_t(ω) = x + t • v + σ₀ • B_t(ω)` starting at `x`. -/
def driftedIsotropicBrownian {Ω : Type*} (x v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ)
    (B : Fin D → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin D) :=
  x + (t : ℝ) • v + σ₀ • euclideanDisplacedProcess 0 B t ω

theorem driftedIsotropicBrownian_def {Ω : Type*} (x v : EuclideanSpace ℝ (Fin D))
    (σ₀ : ℝ) (B : Fin D → ℝ≥0 → Ω → ℝ) : driftedIsotropicBrownian x v σ₀ B =
      fun (t : ℝ≥0) ω ↦ x + (t : ℝ) • v + σ₀ • euclideanDisplacedProcess 0 B t ω := rfl

@[simp, grind =]
theorem driftedIsotropicBrownian_apply {Ω : Type*} (x v : EuclideanSpace ℝ (Fin D))
    (σ₀ : ℝ) (B : Fin D → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) (i : Fin D) :
    driftedIsotropicBrownian x v σ₀ B t ω i = x i + (t : ℝ) * v i + σ₀ * B i t ω := by
  simp [driftedIsotropicBrownian]

/-- `driftedIsotropicBrownian x v σ₀ B` satisfies the time-homogeneous `D`-dimensional Itô SDE
`IsTimeHomogeneousItoDiffusion` with constant drift `fun _ ↦ v` and isotropic volatility
`fun _ ↦ σ₀ • 1` whenever each `B k` is a sample-continuous filtered Brownian motion. -/
theorem isTimeHomogeneousItoDiffusion_driftedIsotropicBrownian {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin D → ℝ≥0 → Ω → ℝ}
    (hB : ∀ k : Fin D, IsFilteredPreBrownianReal ℱ (B k) P)
    (hcont : ∀ k : Fin D, ∀ ω, Continuous (fun t ↦ B k t ω))
    (x v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ) :
    IsTimeHomogeneousItoDiffusion ℱ B P hB (fun _ ↦ v)
      (fun _ ↦ σ₀ • (1 : Matrix (Fin D) (Fin D) ℝ)) x
      (driftedIsotropicBrownian x v σ₀ B) := by
  rw [isTimeHomogeneousItoDiffusion_iff, isVectorMultiItoProcess_iff]
  intro i
  rw [isMultiItoProcess_iff]
  have hcont_ae (k : Fin D) : ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω) := ae_of_all _ (hcont k)
  have hbi_const (r : ℝ) : BrownianIntegrable ℱ P (fun _ _ ↦ r) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const r⟩
  have hXi_eq (t : ℝ≥0) (ω : Ω) :
      (driftedIsotropicBrownian x v σ₀ B t ω).ofLp i = x i + (t : ℝ) * v i + σ₀ * B i t ω :=
    driftedIsotropicBrownian_apply x v σ₀ B t ω i
  have hadp_i : StronglyAdapted ℱ (fun t ω ↦ (driftedIsotropicBrownian x v σ₀ B t ω).ofLp i) := by
    intro t; simp_rw [hXi_eq]
    exact stronglyMeasurable_const.add (((hB i).adapted t).stronglyMeasurable.const_mul σ₀)
  have hcont_i : ∀ ω, Continuous (fun t ↦ (driftedIsotropicBrownian x v σ₀ B t ω).ofLp i) := by
    intro ω; simp_rw [hXi_eq]
    exact (continuous_const.add (NNReal.continuous_coe.mul continuous_const)).add
      (continuous_const.mul (hcont i ω))
  refine ⟨stronglyMeasurable_const, memLp_const _,
    hadp_i.isStronglyPredictable_of_continuous hcont_i, ae_of_all _ hcont_i, fun t ↦ ?_,
    hbi_const (v i), fun k ↦ hbi_const ((σ₀ • (1 : Matrix (Fin D) (Fin D) ℝ)) i k), fun t ↦ ?_⟩
  · simp_rw [hXi_eq]
    exact (memLp_const _).add
      ((((hB i).hasLaw_eval t).memLp (memLp_id_gaussianReal' 2 (by norm_num))).const_mul σ₀)
  · have hI_i : (hB i).itoIntegral (fun _ _ ↦ σ₀) ≡ᵐ[P] fun s ω ↦ σ₀ * (B i s ω - B i 0 ω) :=
      (hB i).itoIntegral_const_indist (hcont_ae i) stronglyMeasurable_const (memLp_const σ₀)
    have hI_zero (k : Fin D) (hki : k ≠ i) :
        (hB k).itoIntegral (fun _ _ ↦ ((σ₀ • (1 : Matrix (Fin D) (Fin D) ℝ)) i k)) t =ᵐ[P] 0 := by
      have hentry : (σ₀ • (1 : Matrix (Fin D) (Fin D) ℝ)) i k = 0 := by
        simp [Matrix.one_apply_ne hki.symm]
      simp_rw [hentry]
      filter_upwards [(hB k).itoIntegral_zero_indist (hcont_ae k)] with ω hω using hω t
    have hae_sum : ∀ᵐ ω ∂P, (∑ k : Fin D,
        (hB k).itoIntegral (fun _ _ ↦ ((σ₀ • (1 : Matrix (Fin D) (Fin D) ℝ)) i k)) t ω) =
        σ₀ * B i t ω := by
      have hall_ne : ∀ᵐ ω ∂P, ∀ k : Fin D, k ≠ i →
          (hB k).itoIntegral (fun _ _ ↦ ((σ₀ • (1 : Matrix (Fin D) (Fin D) ℝ)) i k)) t ω = 0 := by
        rw [ae_all_iff]
        intro k
        by_cases hk : k = i
        · exact ae_of_all _ fun _ hne ↦ absurd hk hne
        · filter_upwards [hI_zero k hk] with ω hω _ using hω
      filter_upwards [hI_i, (hB i).eval_zero_ae_eq_zero, hall_ne] with ω hωi h0 hne
      rw [Finset.sum_eq_single i (fun k _ hk ↦ hne k hk) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      have hii : (σ₀ • (1 : Matrix (Fin D) (Fin D) ℝ)) i i = σ₀ := by simp
      simp_rw [hii]; rw [hωi t, h0, sub_zero]
    filter_upwards [hae_sum] with ω hsum
    rw [hXi_eq]; dsimp only
    rw [setIntegral_const, Measure.real, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, smul_eq_mul,
      hsum]

/-- Canonical concrete instantiation of `IsTimeHomogeneousItoDiffusion` on
`MultiWienerSpace (Fin D)` for arbitrary dimension `D`, starting point `x`, drift `v`, and scalar
volatility `σ₀`. -/
theorem isTimeHomogeneousItoDiffusion_multiWiener
    (x v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ) :
    IsTimeHomogeneousItoDiffusion (multiWienerFiltration (Fin D))
      (multiWienerCoord (κ := Fin D)) (multiWienerMeasure (Fin D))
      (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin D) k)
      (fun _ ↦ v) (fun _ ↦ σ₀ • (1 : Matrix (Fin D) (Fin D) ℝ)) x
      (driftedIsotropicBrownian x v σ₀ (multiWienerCoord (κ := Fin D))) :=
  isTimeHomogeneousItoDiffusion_driftedIsotropicBrownian
    (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin D) k)
    (fun k ↦ continuous_multiWienerCoord k) x v σ₀

/-- Joint non-vacuity witness for `IsTimeHomogeneousItoDiffusion` on a nontrivial probability space
for any positive dimension `[NeZero D]`, emission point `x`, drift `v`, and volatility `σ₀`. -/
theorem exists_nontrivial_isTimeHomogeneousItoDiffusion [NeZero D]
    (x v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (B : Fin D → ℝ≥0 → Ω → ℝ) (hB : ∀ k : Fin D, IsFilteredPreBrownianReal ℱ (B k) P),
      Nontrivial Ω ∧ IsTimeHomogeneousItoDiffusion ℱ B P hB (fun _ ↦ v)
        (fun _ ↦ σ₀ • (1 : Matrix (Fin D) (Fin D) ℝ)) x
        (driftedIsotropicBrownian x v σ₀ B) := by
  let i₀ : Fin D := ⟨0, NeZero.pos D⟩
  refine ⟨MultiWienerSpace (Fin D), inferInstance, multiWienerMeasure (Fin D), inferInstance,
    multiWienerFiltration (Fin D), multiWienerCoord (κ := Fin D),
    fun k ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin D) k,
    ⟨fun _ _ ↦ 0, fun _ _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : MultiWienerSpace (Fin D) ↦ f i₀ 0 0) h)⟩,
    isTimeHomogeneousItoDiffusion_multiWiener x v σ₀⟩

/-- Spatial diffusion tensor `D(x) = (1 / 2) σ(x) σ(x)ᵀ` of an Itô volatility matrix `σ`. -/
def diffusionMatrix (σ : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : Matrix (Fin D) (Fin D) ℝ :=
  (1 / 2 : ℝ) • (σ x * (σ x)ᵀ)

/-- Pointwise entry formula for `diffusionMatrix`. -/
@[simp, grind =]
theorem diffusionMatrix_apply (σ : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (j k : Fin D) :
    diffusionMatrix σ x j k = (1 / 2 : ℝ) * ∑ m : Fin D, σ x j m * σ x k m := by
  simp [diffusionMatrix, Matrix.mul_apply, Matrix.transpose_apply]

/-- Spatial Kolmogorov forward (Fokker–Planck) operator
`-∑ⱼ ∂_{xⱼ}[bⱼ(x) p(x,t)] + ∑ⱼ ∑ₖ ∂_{xⱼ} ∂_{xₖ}[D_{jk}(x) p(x,t)]`. -/
def fokkerPlanckRHS (b : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (σ : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  -∑ j : Fin D, coordPartial j (fun y ↦ b y j * p t y) x +
    ∑ j : Fin D, ∑ k : Fin D,
      coordPartial j (coordPartial k (fun y ↦ diffusionMatrix σ y j k * p t y)) x

/-- Classical solution predicate for the Kolmogorov forward (Fokker–Planck) PDE
`∂_t p = fokkerPlanckRHS b σ p` for `t > 0`. -/
def SolvesFokkerPlanck (b : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (σ : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) : Prop :=
  ∀ t > 0, ∀ x : EuclideanSpace ℝ (Fin D),
    deriv (fun s ↦ p s x) t = fokkerPlanckRHS b σ p t x

/-- Definitional unfolding of `SolvesFokkerPlanck`. -/
@[simp, grind =]
theorem solvesFokkerPlanck_iff (b : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (σ : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) :
    SolvesFokkerPlanck b σ p ↔
      ∀ t > 0, ∀ x : EuclideanSpace ℝ (Fin D),
        deriv (fun s ↦ p s x) t = fokkerPlanckRHS b σ p t x := Iff.rfl

private lemma laplacian_eq_sum_coordPartial_self {g : EuclideanSpace ℝ (Fin D) → ℝ}
    (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin D)) :
    Δ g x = ∑ j : Fin D, coordPartial j (coordPartial j g) x := by
  have hcd : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (m := 1) (by norm_num)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ g) x := hcd.differentiable (by norm_num) x
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin D) ℝ) hdiff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hb : (EuclideanSpace.basisFun (Fin D) ℝ j : EuclideanSpace ℝ (Fin D)) =
      EuclideanSpace.single j 1 := by
    ext i; simp [PiLp.single_apply]
  rw [hb]
  rfl

/-- Under time-invariant velocity `v(t, x) = b(x)` and constant isotropic volatility
`σ(x) = σ₀ • 1` (`D = σ₀² / 2`), the Fokker–Planck operator and the advection-diffusion spatial
operator agree identically on `C²` spatial profiles. -/
theorem fokkerPlanckRHS_isotropic_eq (b : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (σ₀ : ℝ) {p : ℝ → EuclideanSpace ℝ (Fin D) → ℝ} {t : ℝ} (hp : ContDiff ℝ 2 (p t))
    (x : EuclideanSpace ℝ (Fin D)) :
    fokkerPlanckRHS b (fun _ ↦ σ₀ • (1 : Matrix (Fin D) (Fin D) ℝ)) p t x =
      -euclideanDivergence (fun y ↦ p t y • b y) x + (σ₀ ^ 2 / 2) * Δ (p t) x := by
  rw [fokkerPlanckRHS, euclideanDivergence_def]
  have hdrift : (∑ j : Fin D, coordPartial j (fun y ↦ b y j * p t y) x) =
      ∑ j : Fin D, coordPartial j (fun y ↦ (p t y • b y) j) x := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; ext y; simp [mul_comm]
  have hdiff : (∑ j : Fin D, ∑ k : Fin D,
      coordPartial j (coordPartial k (fun y ↦
        diffusionMatrix (fun _ ↦ σ₀ • (1 : Matrix (Fin D) (Fin D) ℝ)) y j k * p t y)) x) =
      (σ₀ ^ 2 / 2) * Δ (p t) x := by
    rw [laplacian_eq_sum_coordPartial_self hp x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · have hdiag : (fun y ↦
          diffusionMatrix (fun _ ↦ σ₀ • (1 : Matrix (Fin D) (Fin D) ℝ)) y j j * p t y) =
          fun y ↦ (σ₀ ^ 2 / 2) * p t y := by
        ext y
        rw [diffusionMatrix_apply, Finset.sum_eq_single j]
        · simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]; ring
        · intro m _ hmj
          have h1 : (1 : Matrix (Fin D) (Fin D) ℝ) j m = 0 := Matrix.one_apply_ne hmj.symm
          simp [h1]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hc1 : coordPartial j (fun y ↦ (σ₀ ^ 2 / 2) * p t y) =
          fun y ↦ (σ₀ ^ 2 / 2) * coordPartial j (p t) y := by
        ext y
        rw [coordPartial_def, coordPartial_def,
          fderiv_const_mul (hp.differentiable (by norm_num) y)]
        rfl
      rw [hdiag, hc1]
      have hdiff1 : DifferentiableAt ℝ (coordPartial j (p t)) x := by
        have hcd : ContDiff ℝ 1 (fderiv ℝ (p t)) := hp.fderiv_right (m := 1) (by norm_num)
        exact (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).contDiff.comp
          hcd).differentiable (by norm_num)) x
      rw [coordPartial_def, coordPartial_def, fderiv_const_mul hdiff1]
      rfl
    · intro k _ hkj
      have hoff : (fun y ↦
          diffusionMatrix (fun _ ↦ σ₀ • (1 : Matrix (Fin D) (Fin D) ℝ)) y j k * p t y) = 0 := by
        ext y
        rw [diffusionMatrix_apply]
        have hsum : (∑ m : Fin D, (σ₀ • (1 : Matrix (Fin D) (Fin D) ℝ)) j m *
            (σ₀ • (1 : Matrix (Fin D) (Fin D) ℝ)) k m) = 0 := by
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          by_cases hjm : j = m
          · subst hjm
            have hkm : k ≠ j := hkj
            simp [Matrix.one_apply_ne hkm]
          · simp [Matrix.one_apply_ne hjm]
        rw [hsum]; simp
      rw [hoff]
      have h0 : coordPartial k (0 : EuclideanSpace ℝ (Fin D) → ℝ) = 0 := by
        ext y; simp [coordPartial]
      rw [h0]; simp [coordPartial]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hdrift, hdiff]

/-- Equivalence between the macroscopic advection-diffusion PDE and the microscopic Fokker–Planck
PDE under time-homogeneous drift `v(t, x) = b(x)` and constant isotropic volatility `σ(x) = σ₀ I_D`
with `D = σ₀² / 2`. -/
theorem solvesAdvectionDiffusion_iff_solvesFokkerPlanck
    (b : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ)
    {c : ℝ → EuclideanSpace ℝ (Fin D) → ℝ} (hc : ∀ t > 0, ContDiff ℝ 2 (c t)) :
    SolvesAdvectionDiffusion (σ₀ ^ 2 / 2) (fun _ ↦ b) c ↔
      SolvesFokkerPlanck b (fun _ ↦ σ₀ • (1 : Matrix (Fin D) (Fin D) ℝ)) c := by
  constructor <;> intro h t ht x
  · have htx := h t ht x
    dsimp [advectionDiffusionLHS, advectionDiffusionRHS] at htx
    rw [fokkerPlanckRHS_isotropic_eq b σ₀ (hc t ht) x]
    linarith
  · have htx := h t ht x
    rw [fokkerPlanckRHS_isotropic_eq b σ₀ (hc t ht) x] at htx
    dsimp [advectionDiffusionLHS, advectionDiffusionRHS]
    linarith

/-- Linearity of the advection-diffusion PDE under scalar concentration scaling
`c = N_total · p`. -/
theorem SolvesAdvectionDiffusion.const_mul {diffCoeff : ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {p : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (h : SolvesAdvectionDiffusion diffCoeff v p)
    (htime : ∀ t > 0, ∀ x, DifferentiableAt ℝ (fun s ↦ p s x) t)
    (hflux : ∀ t > 0, ∀ x i, DifferentiableAt ℝ (fun y ↦ p t y * v t y i) x)
    (hspace : ∀ t > 0, ContDiff ℝ 2 (p t)) (N_total : ℝ) :
    SolvesAdvectionDiffusion diffCoeff v (fun t x ↦ N_total * p t x) := by
  intro t ht x
  have htx := h t ht x
  dsimp [advectionDiffusionLHS, advectionDiffusionRHS] at htx ⊢
  have hd_t : deriv (fun s ↦ N_total * p s x) t = N_total * deriv (fun s ↦ p s x) t :=
    deriv_const_mul N_total (htime t ht x)
  have hd_div : euclideanDivergence (fun y ↦ (N_total * p t y) • v t y) x =
      N_total * euclideanDivergence (fun y ↦ p t y • v t y) x := by
    rw [euclideanDivergence_def, euclideanDivergence_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coordPartial_def, coordPartial_def]
    have hfun : (fun y ↦ ((N_total * p t y) • v t y) i) =
        fun y ↦ N_total * (p t y * v t y i) := by ext y; simp [mul_assoc]
    have hfun2 : (fun y ↦ (p t y • v t y) i) = fun y ↦ p t y * v t y i := by ext y; simp
    rw [hfun, hfun2, fderiv_const_mul (hflux t ht x i), smul_apply, smul_eq_mul]
  have hd_lap : Δ (fun y ↦ N_total * p t y) x = N_total * Δ (p t) x := by
    have hclm : (fun y ↦ N_total * p t y) = (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) N_total)
        ∘ (p t) := by ext y; simp [mul_comm]
    rw [hclm, ((hspace t ht).contDiffAt.laplacian_CLM_comp_left)]
    simp [mul_comm]
  rw [hd_t, hd_div, hd_lap]
  linear_combination N_total * htx

end PhysicalModel

end Papers.arxiv_2306_08353
end
