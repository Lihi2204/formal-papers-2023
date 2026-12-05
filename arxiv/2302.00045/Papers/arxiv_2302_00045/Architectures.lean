module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Gaby, Xiaojing Ye, Haomin Zhou,
   "Neural Control of Parametric Solutions for High-Dimensional Evolution PDEs",
   arXiv:2302.00045, https://arxiv.org/abs/2302.00045, DOI: https://doi.org/10.1137/23m1549870.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ParabolicEnergy
public import Papers.arxiv_2302_00045.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Residual Neural Architectures, Boundary/Periodic Ansätze, GeLU, and 10D Transport PDE

Formalization of the residual neural reduced-order architectures, homogeneous Dirichlet and
periodic feature ansätze, Gaussian error linear unit (`gelu`), and the 10D periodic transport
benchmark PDE (`arXiv:2302.00045`, Sections 4.2 and 4.3).

## Main declarations

- **Neural architectures, boundary/periodic ansätze, and GeLU (Section 4.2)**:
  `resNetBlock`, `contDiff_resNetBlock`, `resNetFeatures`, `resNetRealize`,
  `contDiff_resNetRealize`, `zeroBdryDistanceAnsatz`, `zeroBdryDistanceAnsatz_eq_zero_on_frontier`,
  `IsUnitCoordPeriodic`, `periodicFeatureAnsatz`, `periodicSinCosEmbedding`,
  `contDiff_periodicSinCosEmbedding`, `isUnitCoordPeriodic_periodicSinCosEmbedding`,
  `isUnitCoordPeriodic_periodicFeatureAnsatz_sinCos`, `gelu`, `gelu_eq_erf`, `hasDerivAt_gelu`,
  `contDiff_gelu_infty`, `gatedControlBlock`, `gatedControlFeatures`, `gatedControlField`,
  `contDiff_gatedControlField`, `exists_isUnitCoordPeriodic_and_not`.
- **10D periodic transport PDE and traveling-wave solutions (Section 4.3)**:
  `onesVec`, `transportOp`, `transportOp_onesVec_apply`, `travelingWave`,
  `spatialGrad_travelingWave`, `hasDerivAt_travelingWave`, `isUnitCoordPeriodic_travelingWave`,
  `travelingWave_onesVec_int_eq`, `travelingWave_periodic_ivp_spec`,
  `travelingWave_transport10D_spec`.

## Source correspondence

From `main.tex` (`arXiv:2302.00045`):
- Section 4.2 (`\eqref{eq:nn-zero-bdry}`, `\eqref{eq:nn-periodic-bdry}`,
  `\eqref{eq:neural-network}`, lines 1228–1258): `resNetBlock`, `resNetFeatures`,
  `resNetRealize`, `zeroBdryDistanceAnsatz`, `periodicFeatureAnsatz`, `periodicSinCosEmbedding`,
  `gelu`, `gatedControlBlock`, `gatedControlFeatures`, `gatedControlField`.
- Section 4.3 (`\eqref{eq:ivp-transport-eq}`, lines 1316–1328): `onesVec`, `transportOp`,
  `travelingWave`, `hasDerivAt_travelingWave`, `isUnitCoordPeriodic_travelingWave`,
  `travelingWave_periodic_ivp_spec`, `travelingWave_transport10D_spec`.

## Formalization Notes

See `README.md#formalization-notes`:
1. In `main.tex` line 1251, `w_L \in ℝ^{1 × d}` is a dimension typo for `w_L \in ℝ^{1 × d'}`
   multiplying `z_{L-1} \in ℝ^{d'}` in `\eqref{eq:neural-network}`; `resNetRealize` types
   `w_L : EuclideanSpace ℝ (Fin d_hid)`.
2. In `main.tex` line 1325, `\eqref{eq:ivp-transport-eq}` is simultaneously described as periodic
   (enforced by `\eqref{eq:nn-periodic-bdry}` and the trigonometric feature map on line 1326) and
   as satisfying `u = 0` on `∂Ω`; Section 2 formalizes the periodic traveling-wave IVP.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_00045

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric PDE ProbabilityTheory Set
  TauCeti TauCeti.PDE TopologicalSpace
open PaperLib.Analysis.PDE
open scoped ContDiff ENNReal Gradient Matrix RealInnerProductSpace Topology

/-! ### 1. Neural Architectures, Boundary & Periodic Ansätze, and GeLU (Section 4.2) -/

section ResNet
variable {d d_hid : ℕ}

section Block
variable (σ : ℝ → ℝ) (L : NeuralNetwork.AffineLayer d_hid d_hid)

/-- Single residual block `z ↦ z + σ(W z + b)` on `EuclideanSpace ℝ (Fin d_hid)`. -/
def resNetBlock (z : EuclideanSpace ℝ (Fin d_hid)) : EuclideanSpace ℝ (Fin d_hid) :=
  z + (WithLp.equiv 2 (Fin d_hid → ℝ)).symm (NeuralNetwork.multidimAct σ (L.eval z.ofLp))

theorem resNetBlock_def : resNetBlock σ L = fun z ↦
    z + (WithLp.equiv 2 (Fin d_hid → ℝ)).symm (NeuralNetwork.multidimAct σ (L.eval z.ofLp)) := rfl

@[simp, grind =] theorem resNetBlock_apply (z : EuclideanSpace ℝ (Fin d_hid)) (i : Fin d_hid) :
    resNetBlock σ L z i = z i + σ (L.eval z.ofLp i) := by
  rw [resNetBlock_def, PiLp.add_apply]; rfl
end Block

/-- If `σ` is `ContDiff ℝ k`, then `resNetBlock σ L` is `ContDiff ℝ k`. -/
theorem contDiff_resNetBlock {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ)
    (L : NeuralNetwork.AffineLayer d_hid d_hid) : ContDiff ℝ k (resNetBlock σ L) :=
  contDiff_id.add <| (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d_hid ↦ ℝ)).symm.contDiff.comp <|
    (NeuralNetwork.contDiff_multidimAct hσ).comp
      (L.contDiff_eval.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d_hid ↦ ℝ)).contDiff)

section Features
variable (σ : ℝ → ℝ) (L₀ : NeuralNetwork.AffineLayer d d_hid)
  (blocks : List (NeuralNetwork.AffineLayer d_hid d_hid))

/-- Hidden-layer ResNet feature map iterating `z₀ = σ(W₀ x + b₀)` through `blocks`. -/
def resNetFeatures (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d_hid) :=
  blocks.foldl (fun z blk ↦ resNetBlock σ blk z)
    ((WithLp.equiv 2 (Fin d_hid → ℝ)).symm (NeuralNetwork.multidimAct σ (L₀.eval x.ofLp)))

theorem resNetFeatures_def : resNetFeatures σ L₀ blocks = fun x ↦
    blocks.foldl (fun z blk ↦ resNetBlock σ blk z)
      ((WithLp.equiv 2 (Fin d_hid → ℝ)).symm (NeuralNetwork.multidimAct σ (L₀.eval x.ofLp))) := rfl

@[simp, grind =] theorem resNetFeatures_append_singleton
    (blk : NeuralNetwork.AffineLayer d_hid d_hid) (x : EuclideanSpace ℝ (Fin d)) :
    resNetFeatures σ L₀ (blocks ++ [blk]) x =
      resNetBlock σ blk (resNetFeatures σ L₀ blocks x) := by
  simp only [resNetFeatures_def, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Scalar residual neural network realization `z_L(x) = ⟪w_L, z_{L - 1}(x)⟫_ℝ`. -/
def resNetRealize (w_L : EuclideanSpace ℝ (Fin d_hid)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪w_L, resNetFeatures σ L₀ blocks x⟫_ℝ

theorem resNetRealize_def (w_L : EuclideanSpace ℝ (Fin d_hid)) :
    resNetRealize σ L₀ blocks w_L = fun x ↦ ⟪w_L, resNetFeatures σ L₀ blocks x⟫_ℝ := rfl

@[simp, grind =] theorem resNetRealize_apply (w_L : EuclideanSpace ℝ (Fin d_hid))
    (x : EuclideanSpace ℝ (Fin d)) :
    resNetRealize σ L₀ blocks w_L x = ⟪w_L, resNetFeatures σ L₀ blocks x⟫_ℝ := rfl
end Features

@[simp, grind =] theorem resNetFeatures_nil (σ : ℝ → ℝ) (L₀ : NeuralNetwork.AffineLayer d d_hid)
    (x : EuclideanSpace ℝ (Fin d)) :
    resNetFeatures σ L₀ [] x =
      (WithLp.equiv 2 (Fin d_hid → ℝ)).symm (NeuralNetwork.multidimAct σ (L₀.eval x.ofLp)) := rfl

private lemma contDiff_foldl_resNetBlock {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ)
    (blocks : List (NeuralNetwork.AffineLayer d_hid d_hid))
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_hid)} (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun x ↦ blocks.foldl (fun z blk ↦ resNetBlock σ blk z) (g x)) := by
  induction blocks generalizing g with
  | nil => exact hg
  | cons blk _ ih => exact ih ((contDiff_resNetBlock hσ blk).comp hg)

/-- If `σ` is `ContDiff ℝ k`, then `resNetFeatures σ L₀ blocks` is `ContDiff ℝ k`. -/
theorem contDiff_resNetFeatures {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ)
    (L₀ : NeuralNetwork.AffineLayer d d_hid)
    (blocks : List (NeuralNetwork.AffineLayer d_hid d_hid)) :
    ContDiff ℝ k (resNetFeatures σ L₀ blocks) :=
  contDiff_foldl_resNetBlock hσ blocks <|
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d_hid ↦ ℝ)).symm.contDiff.comp <|
      (NeuralNetwork.contDiff_multidimAct hσ).comp
        (L₀.contDiff_eval.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).contDiff)

/-- If `σ` is `ContDiff ℝ k`, then `resNetRealize σ L₀ blocks w_L` is `ContDiff ℝ k`. -/
theorem contDiff_resNetRealize {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ)
    (L₀ : NeuralNetwork.AffineLayer d d_hid)
    (blocks : List (NeuralNetwork.AffineLayer d_hid d_hid))
    (w_L : EuclideanSpace ℝ (Fin d_hid)) :
    ContDiff ℝ k (resNetRealize σ L₀ blocks w_L) :=
  contDiff_const.inner ℝ (contDiff_resNetFeatures hσ L₀ blocks)

/-- Every `Real.tanh`-activated ResNet realization is `ContDiff ℝ k` for every `k` (including `⊤`).
-/
theorem contDiff_resNetRealize_tanh {k : WithTop ℕ∞} (L₀ : NeuralNetwork.AffineLayer d d_hid)
    (blocks : List (NeuralNetwork.AffineLayer d_hid d_hid))
    (w_L : EuclideanSpace ℝ (Fin d_hid)) :
    ContDiff ℝ k (resNetRealize Real.tanh L₀ blocks w_L) :=
  contDiff_resNetRealize NeuralNetwork.contDiff_tanh L₀ blocks w_L
end ResNet

section ZeroBdryAnsatz
/-- Homogeneous Dirichlet distance-factor ansatz `u_θ(x) = α(x) * z(θ, x)`. -/
def zeroBdryDistanceAnsatz {P X : Type*} (α : X → ℝ) (z : P → X → ℝ) (θ : P) (x : X) : ℝ :=
  α x * z θ x

theorem zeroBdryDistanceAnsatz_def {P X : Type*} (α : X → ℝ) (z : P → X → ℝ) :
    zeroBdryDistanceAnsatz α z = fun θ x ↦ α x * z θ x := rfl

@[simp, grind =] theorem zeroBdryDistanceAnsatz_apply {P X : Type*} (α : X → ℝ) (z : P → X → ℝ)
    (θ : P) (x : X) : zeroBdryDistanceAnsatz α z θ x = α x * z θ x := rfl

/-- Whenever `α` vanishes on `frontier Ω`, `zeroBdryDistanceAnsatz α z θ` vanishes on `frontier Ω`.
-/
theorem zeroBdryDistanceAnsatz_eq_zero_on_frontier {P X : Type*} [TopologicalSpace X]
    {Ω : Set X} {α : X → ℝ} (hα : ∀ x ∈ frontier Ω, α x = 0) (z : P → X → ℝ) (θ : P)
    {x : X} (hx : x ∈ frontier Ω) : zeroBdryDistanceAnsatz α z θ x = 0 := by
  rw [zeroBdryDistanceAnsatz_apply, hα x hx, zero_mul]

/-- Spatial smoothness of `zeroBdryDistanceAnsatz α z θ`. -/
theorem contDiff_zeroBdryDistanceAnsatz {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : WithTop ℕ∞} {α : E → ℝ} {z : P → E → ℝ} {θ : P}
    (hα : ContDiff ℝ k α) (hz : ContDiff ℝ k (z θ)) :
    ContDiff ℝ k (zeroBdryDistanceAnsatz α z θ) := hα.mul hz
end ZeroBdryAnsatz

section PeriodicAnsatz
/-- Unit coordinate periodicity `f (x + e_i) = f x` across all `d` coordinate axes. -/
def IsUnitCoordPeriodic {d : ℕ} {Y : Type*} (f : EuclideanSpace ℝ (Fin d) → Y) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d), f (x + EuclideanSpace.single i 1) = f x

theorem isUnitCoordPeriodic_def {d : ℕ} {Y : Type*} (f : EuclideanSpace ℝ (Fin d) → Y) :
    IsUnitCoordPeriodic f =
      ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d), f (x + EuclideanSpace.single i 1) = f x := rfl

@[simp, grind =] theorem isUnitCoordPeriodic_iff {d : ℕ} {Y : Type*}
    {f : EuclideanSpace ℝ (Fin d) → Y} : IsUnitCoordPeriodic f ↔
      ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d), f (x + EuclideanSpace.single i 1) = f x :=
  Iff.rfl

/-- Unit coordinate periodicity extends to arbitrary integer shifts along every coordinate axis. -/
theorem IsUnitCoordPeriodic.add_zsmul_single {d : ℕ} {Y : Type*}
    {f : EuclideanSpace ℝ (Fin d) → Y} (hf : IsUnitCoordPeriodic f)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (n : ℤ) :
    f (x + (n : ℝ) • EuclideanSpace.single i 1) = f x := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hstep : x + (((k : ℤ) + 1 : ℤ) : ℝ) • EuclideanSpace.single i 1 =
        (x + ((k : ℤ) : ℝ) • EuclideanSpace.single i 1) + EuclideanSpace.single i 1 := by
      push_cast; rw [add_smul, one_smul, add_assoc]
    rw [hstep, hf, ih]
  | pred k ih =>
    have hstep : (x + ((-((k : ℤ)) - 1 : ℤ) : ℝ) • EuclideanSpace.single i 1) +
        EuclideanSpace.single i 1 = x + ((-((k : ℤ)) : ℤ) : ℝ) • EuclideanSpace.single i 1 := by
      push_cast; rw [sub_smul, one_smul]; abel
    have hper := hf (x + ((-((k : ℤ)) - 1 : ℤ) : ℝ) • EuclideanSpace.single i 1) i
    rw [hstep] at hper; exact hper.symm.trans ih

/-- Unit coordinate periodicity is invariant under subtracting integer multiples of `e_i`. -/
theorem IsUnitCoordPeriodic.sub_zsmul_single {d : ℕ} {Y : Type*}
    {f : EuclideanSpace ℝ (Fin d) → Y} (hf : IsUnitCoordPeriodic f)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (n : ℤ) :
    f (x - (n : ℝ) • EuclideanSpace.single i 1) = f x := by
  simpa [sub_eq_add_neg, neg_smul] using hf.add_zsmul_single x i (-n)

/-- Periodic feature-map ansatz `u_θ(x) = z(θ, β(x))`. -/
def periodicFeatureAnsatz {P X Y : Type*} (β : X → Y) (z : P → Y → ℝ) (θ : P) (x : X) : ℝ :=
  z θ (β x)

theorem periodicFeatureAnsatz_def {P X Y : Type*} (β : X → Y) (z : P → Y → ℝ) :
    periodicFeatureAnsatz β z = fun θ x ↦ z θ (β x) := rfl

@[simp, grind =] theorem periodicFeatureAnsatz_apply {P X Y : Type*} (β : X → Y) (z : P → Y → ℝ)
    (θ : P) (x : X) : periodicFeatureAnsatz β z θ x = z θ (β x) := rfl

/-- If `β` is unit-coordinate periodic, then `periodicFeatureAnsatz β z θ` is unit-coordinate
periodic for every `θ`. -/
theorem isUnitCoordPeriodic_periodicFeatureAnsatz {d : ℕ} {P Y : Type*}
    {β : EuclideanSpace ℝ (Fin d) → Y} (hβ : IsUnitCoordPeriodic β)
    (z : P → Y → ℝ) (θ : P) : IsUnitCoordPeriodic (periodicFeatureAnsatz β z θ) := fun x i ↦ by
  rw [periodicFeatureAnsatz_apply, hβ x i, periodicFeatureAnsatz_apply]

/-- Smoothness of `periodicFeatureAnsatz β z θ` under `ContDiff` regularity of `β` and `z θ`. -/
theorem contDiff_periodicFeatureAnsatz {P E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : WithTop ℕ∞} {β : E → F} {z : P → F → ℝ} {θ : P}
    (hβ : ContDiff ℝ k β) (hz : ContDiff ℝ k (z θ)) :
    ContDiff ℝ k (periodicFeatureAnsatz β z θ) := hz.comp hβ

/-- Coordinatewise trigonometric feature embedding
`x ↦ (cos (2π (x - b)), sin (2π (x - b)))` from `ℝ^d` into `ℝ^{d + d}`. -/
def periodicSinCosEmbedding {d : ℕ} (b x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + d)) :=
  (WithLp.equiv 2 (Fin (d + d) → ℝ)).symm <| Fin.append
    (fun i : Fin d ↦ Real.cos (2 * Real.pi * (x i - b i)))
    (fun i : Fin d ↦ Real.sin (2 * Real.pi * (x i - b i)))

theorem periodicSinCosEmbedding_def {d : ℕ} (b : EuclideanSpace ℝ (Fin d)) :
    periodicSinCosEmbedding b = fun x ↦
      (WithLp.equiv 2 (Fin (d + d) → ℝ)).symm <| Fin.append
        (fun i : Fin d ↦ Real.cos (2 * Real.pi * (x i - b i)))
        (fun i : Fin d ↦ Real.sin (2 * Real.pi * (x i - b i))) := rfl

@[simp, grind =] theorem periodicSinCosEmbedding_castAdd {d : ℕ}
    (b x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    periodicSinCosEmbedding b x (Fin.castAdd d i) = Real.cos (2 * Real.pi * (x i - b i)) := by
  simp [periodicSinCosEmbedding_def]

@[simp, grind =] theorem periodicSinCosEmbedding_natAdd {d : ℕ}
    (b x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    periodicSinCosEmbedding b x (Fin.natAdd d i) = Real.sin (2 * Real.pi * (x i - b i)) := by
  simp only [periodicSinCosEmbedding_def, WithLp.equiv_symm_apply, Fin.append_right]

/-- `periodicSinCosEmbedding b` is globally real-analytic (`ContDiff ℝ ⊤`) for every shift `b`. -/
theorem contDiff_periodicSinCosEmbedding {d : ℕ} (b : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ⊤ (periodicSinCosEmbedding b) := by
  rw [periodicSinCosEmbedding_def]
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d + d) ↦ ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr fun k ↦ ?_)
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k <;> simp only [Fin.append_left, Fin.append_right]
  · exact Real.contDiff_cos.comp
      (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.sub contDiff_const))
  · exact Real.contDiff_sin.comp
      (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.sub contDiff_const))

private lemma shift_two_pi_arg {d : ℕ} (b x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    2 * Real.pi * ((x + EuclideanSpace.single i (1 : ℝ)) j - b j) =
      if j = i then 2 * Real.pi * (x j - b j) + 2 * Real.pi else 2 * Real.pi * (x j - b j) := by
  rw [PiLp.add_apply]
  by_cases hji : j = i
  · subst hji
    have h1 : (EuclideanSpace.single j (1 : ℝ)) j = 1 := by simp [EuclideanSpace.single]
    rw [h1, ite_eq_left rfl]; ring
  · simp [EuclideanSpace.single, hji]

/-- `periodicSinCosEmbedding b` is `1`-periodic in every coordinate `x + e_i`. -/
theorem isUnitCoordPeriodic_periodicSinCosEmbedding {d : ℕ} (b : EuclideanSpace ℝ (Fin d)) :
    IsUnitCoordPeriodic (periodicSinCosEmbedding b) := by
  intro x i; ext k; refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) k
  · rw [periodicSinCosEmbedding_castAdd, periodicSinCosEmbedding_castAdd, shift_two_pi_arg]
    split_ifs <;> simp [Real.cos_add_two_pi]
  · rw [periodicSinCosEmbedding_natAdd, periodicSinCosEmbedding_natAdd, shift_two_pi_arg]
    split_ifs <;> simp [Real.sin_add_two_pi]

/-- Any parametric model `z` composed with `periodicSinCosEmbedding b` inherits unit coordinate
periodicity across `ℝ^d`. -/
theorem isUnitCoordPeriodic_periodicFeatureAnsatz_sinCos {d : ℕ} {P : Type*}
    (b : EuclideanSpace ℝ (Fin d)) (z : P → EuclideanSpace ℝ (Fin (d + d)) → ℝ) (θ : P) :
    IsUnitCoordPeriodic (periodicFeatureAnsatz (periodicSinCosEmbedding b) z θ) :=
  isUnitCoordPeriodic_periodicFeatureAnsatz (isUnitCoordPeriodic_periodicSinCosEmbedding b) z θ

/-- Non-vacuity and non-tautology witness for `IsUnitCoordPeriodic` on `EuclideanSpace ℝ (Fin 2)`.
-/
theorem exists_isUnitCoordPeriodic_and_not :
    ∃ f_pos f_neg : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsUnitCoordPeriodic f_pos ∧ ¬ IsUnitCoordPeriodic f_neg :=
  ⟨fun x ↦ periodicSinCosEmbedding 0 x (Fin.castAdd 2 0), fun x ↦ x 0,
    fun x i ↦ congrArg (· (Fin.castAdd 2 0)) (isUnitCoordPeriodic_periodicSinCosEmbedding 0 x i),
    fun hbad ↦ by have h := hbad 0 0; simp [EuclideanSpace.single] at h⟩
end PeriodicAnsatz

section GeLU
/-- Gaussian Error Linear Unit activation `gelu(x) = x * Φ(x)`, where `Φ` is the standard Gaussian
cumulative distribution function `ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)`. -/
def gelu (x : ℝ) : ℝ := x * cdf (gaussianReal 0 1) x

theorem gelu_def : gelu = fun x ↦ x * cdf (gaussianReal 0 1) x := rfl

@[simp, grind =] theorem gelu_apply (x : ℝ) : gelu x = x * cdf (gaussianReal 0 1) x := rfl

/-- Error-function representation `gelu x = x * ((1 + erf (x / √2)) / 2)`. -/
theorem gelu_eq_erf (x : ℝ) :
    gelu x = x * ((1 + TauCeti.Real.erf (x / Real.sqrt 2)) / 2) := by
  rw [gelu_apply, TauCeti.Probability.cdf_gaussianReal_zero_one]

@[grind =] theorem gelu_zero : gelu 0 = 0 := by simp [gelu_apply]

/-- `gelu x` is strictly positive for `0 < x`. -/
theorem gelu_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < gelu x :=
  mul_pos hx (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x)

/-- `gelu x` is strictly negative for `x < 0`. -/
theorem gelu_lt_zero_of_neg {x : ℝ} (hx : x < 0) : gelu x < 0 :=
  mul_neg_of_neg_of_pos hx (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x)

/-- Odd-part identity `gelu x - gelu (-x) = x` induced by `Φ(-x) = 1 - Φ(x)`. -/
theorem gelu_sub_gelu_neg (x : ℝ) : gelu x - gelu (-x) = x := by
  rw [gelu_apply, gelu_apply, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]; ring

/-- Exact derivative `gelu'(x) = Φ(x) + x * φ(x)` in terms of the standard Gaussian CDF and PDF. -/
theorem hasDerivAt_gelu (x : ℝ) :
    HasDerivAt gelu (cdf (gaussianReal 0 1) x + x * gaussianPDFReal 0 1 x) x := by
  simpa only [gelu_def, id_eq, one_mul] using
    (hasDerivAt_id x).fun_mul (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x)

private lemma contDiff_erf_infty : ContDiff ℝ ∞ TauCeti.Real.erf := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨TauCeti.Real.differentiable_erf, ?_⟩
  rw [TauCeti.Real.deriv_erf]
  exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_id.pow 2).neg)

/-- `gelu` is globally $C^\infty$-smooth (`ContDiff ℝ ∞`). -/
theorem contDiff_gelu_infty : ContDiff ℝ ∞ gelu := by
  rw [funext gelu_eq_erf]
  exact contDiff_id.mul
    ((contDiff_const.add (contDiff_erf_infty.comp (contDiff_id.div_const (Real.sqrt 2)))).div_const
      2)

/-- `gelu` is `ContDiff ℝ k` for every `k : ℕ∞`. -/
theorem contDiff_gelu (k : ℕ∞) : ContDiff ℝ k gelu :=
  contDiff_gelu_infty.of_le (WithTop.coe_le_coe.mpr le_top)

/-- Every `gelu`-activated ResNet realization is $C^\infty$-smooth (`ContDiff ℝ ∞`). -/
theorem contDiff_resNetRealize_gelu {d d_hid : ℕ} (L₀ : NeuralNetwork.AffineLayer d d_hid)
    (blocks : List (NeuralNetwork.AffineLayer d_hid d_hid))
    (w_L : EuclideanSpace ℝ (Fin d_hid)) :
    ContDiff ℝ ∞ (resNetRealize gelu L₀ blocks w_L) :=
  contDiff_resNetRealize contDiff_gelu_infty L₀ blocks w_L

/-- Single gated highway control layer
`η ↦ η + GeLU(Ū θ + b̄) ⊙ tanh(U η + b)` from `main.tex` line 1257, parameterized by input-gate
layer `U_bar : AffineLayer m d_hid` and state layer `U : AffineLayer d_hid d_hid`. -/
def gatedControlBlock {m d_hid : ℕ} (U_bar : NeuralNetwork.AffineLayer m d_hid)
    (U : NeuralNetwork.AffineLayer d_hid d_hid) (θ : EuclideanSpace ℝ (Fin m))
    (η : EuclideanSpace ℝ (Fin d_hid)) : EuclideanSpace ℝ (Fin d_hid) :=
  (WithLp.equiv 2 (Fin d_hid → ℝ)).symm fun i ↦
    η i + gelu (U_bar.eval θ.ofLp i) * Real.tanh (U.eval η.ofLp i)

theorem gatedControlBlock_def {m d_hid : ℕ} (U_bar : NeuralNetwork.AffineLayer m d_hid)
    (U : NeuralNetwork.AffineLayer d_hid d_hid) :
    gatedControlBlock U_bar U = fun θ η ↦
      (WithLp.equiv 2 (Fin d_hid → ℝ)).symm fun i ↦
        η i + gelu (U_bar.eval θ.ofLp i) * Real.tanh (U.eval η.ofLp i) := rfl

@[simp, grind =] theorem gatedControlBlock_apply {m d_hid : ℕ}
    (U_bar : NeuralNetwork.AffineLayer m d_hid) (U : NeuralNetwork.AffineLayer d_hid d_hid)
    (θ : EuclideanSpace ℝ (Fin m)) (η : EuclideanSpace ℝ (Fin d_hid)) (i : Fin d_hid) :
    gatedControlBlock U_bar U θ η i =
      η i + gelu (U_bar.eval θ.ofLp i) * Real.tanh (U.eval η.ofLp i) := rfl

/-- Joint $C^\infty$ smoothness of `(θ, η) ↦ gatedControlBlock U_bar U θ η`. -/
theorem contDiff_gatedControlBlock {m d_hid : ℕ} (U_bar : NeuralNetwork.AffineLayer m d_hid)
    (U : NeuralNetwork.AffineLayer d_hid d_hid) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d_hid) ↦
      gatedControlBlock U_bar U p.1 p.2) := by
  have hθ_eval : ContDiff ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d_hid) ↦ U_bar.eval p.1.ofLp) :=
    U_bar.contDiff_eval.comp
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).contDiff.comp contDiff_fst)
  have hη_eval : ContDiff ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d_hid) ↦ U.eval p.2.ofLp) :=
    U.contDiff_eval.comp
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d_hid ↦ ℝ)).contDiff.comp contDiff_snd)
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d_hid ↦ ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ ?_)
  have h1 : ContDiff ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d_hid) ↦ p.2 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d_hid) ↦
        gelu (U_bar.eval p.1.ofLp i)) :=
    contDiff_gelu_infty.comp
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d_hid ↦ ℝ) i).contDiff).comp hθ_eval)
  have h3 : ContDiff ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d_hid) ↦
        Real.tanh (U.eval p.2.ofLp i)) :=
    NeuralNetwork.contDiff_tanh.comp
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d_hid ↦ ℝ) i).contDiff).comp hη_eval)
  exact h1.add (h2.mul h3)

/-- Multi-layer gated GeLU–`tanh` control feature map iterating `gatedControlBlock` layers from
initial hidden representation `η₀ = tanh(U₀ θ + b₀)` (`main.tex` line 1257). -/
def gatedControlFeatures {m d_hid : ℕ} (U₀ : NeuralNetwork.AffineLayer m d_hid)
    (layers : List (NeuralNetwork.AffineLayer m d_hid × NeuralNetwork.AffineLayer d_hid d_hid))
    (θ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin d_hid) :=
  layers.foldl (fun η blk ↦ gatedControlBlock blk.1 blk.2 θ η)
    ((WithLp.equiv 2 (Fin d_hid → ℝ)).symm (NeuralNetwork.multidimAct Real.tanh (U₀.eval θ.ofLp)))

theorem gatedControlFeatures_def {m d_hid : ℕ} (U₀ : NeuralNetwork.AffineLayer m d_hid)
    (layers : List (NeuralNetwork.AffineLayer m d_hid × NeuralNetwork.AffineLayer d_hid d_hid)) :
    gatedControlFeatures U₀ layers = fun θ ↦
      layers.foldl (fun η blk ↦ gatedControlBlock blk.1 blk.2 θ η)
        ((WithLp.equiv 2 (Fin d_hid → ℝ)).symm
          (NeuralNetwork.multidimAct Real.tanh (U₀.eval θ.ofLp))) := rfl

/-- Vector-valued gated GeLU–`tanh` neural control realization `V_ξ : ℝ^m → ℝ^m` applying linear
output layer `W_out : AffineLayer d_hid m` to `gatedControlFeatures` (`main.tex` line 1257). -/
def gatedControlField {m d_hid : ℕ} (U₀ : NeuralNetwork.AffineLayer m d_hid)
    (layers : List (NeuralNetwork.AffineLayer m d_hid × NeuralNetwork.AffineLayer d_hid d_hid))
    (W_out : NeuralNetwork.AffineLayer d_hid m) (θ : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  (WithLp.equiv 2 (Fin m → ℝ)).symm (W_out.eval (gatedControlFeatures U₀ layers θ).ofLp)

theorem gatedControlField_def {m d_hid : ℕ} (U₀ : NeuralNetwork.AffineLayer m d_hid)
    (layers : List (NeuralNetwork.AffineLayer m d_hid × NeuralNetwork.AffineLayer d_hid d_hid))
    (W_out : NeuralNetwork.AffineLayer d_hid m) :
    gatedControlField U₀ layers W_out = fun θ ↦
      (WithLp.equiv 2 (Fin m → ℝ)).symm
        (W_out.eval (gatedControlFeatures U₀ layers θ).ofLp) := rfl

private lemma contDiff_foldl_gatedControlBlock {m d_hid : ℕ}
    (layers : List (NeuralNetwork.AffineLayer m d_hid × NeuralNetwork.AffineLayer d_hid d_hid))
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d_hid)} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun θ ↦ layers.foldl (fun η blk ↦ gatedControlBlock blk.1 blk.2 θ η) (g θ)) := by
  induction layers generalizing g with
  | nil => exact hg
  | cons blk _ ih =>
      exact ih ((contDiff_gatedControlBlock blk.1 blk.2).comp (contDiff_id.prodMk hg))

/-- Every `gatedControlField` neural control vector field is globally $C^\infty$-smooth
(`ContDiff ℝ ∞`). -/
theorem contDiff_gatedControlField {m d_hid : ℕ} (U₀ : NeuralNetwork.AffineLayer m d_hid)
    (layers : List (NeuralNetwork.AffineLayer m d_hid × NeuralNetwork.AffineLayer d_hid d_hid))
    (W_out : NeuralNetwork.AffineLayer d_hid m) :
    ContDiff ℝ ∞ (gatedControlField U₀ layers W_out) := by
  have h0 : ContDiff ℝ ∞ (fun θ : EuclideanSpace ℝ (Fin m) ↦
      (WithLp.equiv 2 (Fin d_hid → ℝ)).symm
        (NeuralNetwork.multidimAct Real.tanh (U₀.eval θ.ofLp))) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d_hid ↦ ℝ)).symm.contDiff.comp <|
      (NeuralNetwork.contDiff_multidimAct NeuralNetwork.contDiff_tanh).comp
        (U₀.contDiff_eval.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).contDiff)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.contDiff.comp <|
    W_out.contDiff_eval.comp <|
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d_hid ↦ ℝ)).contDiff.comp
        (contDiff_foldl_gatedControlBlock layers h0)
end GeLU

/-! ### 2. 10D Periodic Transport PDE and Exact Traveling-Wave Solutions (Section 4.3) -/

section TransportPDE
/-- All-ones vector `𝟏 = (1, ..., 1)` in `EuclideanSpace ℝ (Fin d)`. -/
def onesVec (d : ℕ) : EuclideanSpace ℝ (Fin d) := (WithLp.equiv 2 (Fin d → ℝ)).symm fun _ ↦ 1

theorem onesVec_def (d : ℕ) : onesVec d = (WithLp.equiv 2 (Fin d → ℝ)).symm fun _ ↦ 1 := rfl

@[simp, grind =] theorem onesVec_apply (d : ℕ) (i : Fin d) : onesVec d i = 1 := rfl

/-- Squared Euclidean norm `‖onesVec d‖ ^ 2 = d`. -/
theorem norm_onesVec_sq (d : ℕ) : ‖onesVec d‖ ^ 2 = d := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp

section TransportOpDefs
variable {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Constant-velocity spatial transport operator `transportOp v u x = -⟪v, spatialGrad u x⟫_ℝ`. -/
def transportOp (x : EuclideanSpace ℝ (Fin d)) : ℝ := -⟪v, spatialGrad u x⟫_ℝ

theorem transportOp_def : transportOp v u = fun x ↦ -⟪v, spatialGrad u x⟫_ℝ := rfl

@[simp, grind =] theorem transportOp_apply (x : EuclideanSpace ℝ (Fin d)) :
    transportOp v u x = -⟪v, spatialGrad u x⟫_ℝ := rfl

/-- Coordinate expansion `transportOp v u x = -∑ i, v i * ∂_i u(x)`. -/
theorem transportOp_eq_neg_sum (x : EuclideanSpace ℝ (Fin d)) :
    transportOp v u x = -∑ i : Fin d, v i * partialDeriv i u x := by
  rw [transportOp_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, spatialGrad_apply, mul_comm]

/-- Pure-advection bridge `semilinearParabolicOp 0 (-v) 0 = transportOp v`. -/
theorem semilinearParabolicOp_zero_neg_zero_eq_transportOp (x : EuclideanSpace ℝ (Fin d)) :
    semilinearParabolicOp (fun _ ↦ 0) (fun _ ↦ -v) (fun _ _ ↦ 0) u x = transportOp v u x := by
  simp [semilinearParabolicOp_apply, transportOp_apply, spatialDiv_apply]
end TransportOpDefs

/-- Specialization of `transportOp` at `v = onesVec d`: `-𝟏 · ∇_x u(x) = -∑ i, ∂_i u(x)`. -/
theorem transportOp_onesVec_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    transportOp (onesVec d) u x = -∑ i : Fin d, partialDeriv i u x := by
  rw [transportOp_eq_neg_sum]; simp

section WaveDefs
variable {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d))

/-- Traveling-wave profile `travelingWave g v t x = g (x - t • v)`. -/
def travelingWave (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := g (x - t • v)

theorem travelingWave_def : travelingWave g v = fun t x ↦ g (x - t • v) := rfl

@[simp, grind =] theorem travelingWave_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    travelingWave g v t x = g (x - t • v) := rfl

@[grind =] theorem travelingWave_zero (x : EuclideanSpace ℝ (Fin d)) :
    travelingWave g v 0 x = g x := by simp [travelingWave_apply]

/-- Spatial gradient shift identity `∇_x (g(· - t • v))(x) = (∇_x g)(x - t • v)`. -/
theorem spatialGrad_travelingWave (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spatialGrad (travelingWave g v t) x = spatialGrad g (x - t • v) := by
  ext i; rw [spatialGrad_apply, spatialGrad_apply, partialDeriv_apply, partialDeriv_apply,
    travelingWave_def]
  have hf : fderiv ℝ (fun y ↦ g (y - t • v)) x = fderiv ℝ g (x - t • v) := by
    simpa [sub_eq_add_neg] using fderiv_comp_add_right (-t • v) (f := g) (x := x)
  rw [hf]
end WaveDefs

/-- **Exact traveling-wave PDE identity**: whenever `g` is differentiable at `x - t • v`,
`∂_t (travelingWave g v t x) = transportOp v (travelingWave g v t) x`. -/
theorem hasDerivAt_travelingWave {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (v : EuclideanSpace ℝ (Fin d)) {t : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hg : DifferentiableAt ℝ g (x - t • v)) :
    HasDerivAt (fun s ↦ travelingWave g v s x) (transportOp v (travelingWave g v t) x) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x - s • v) (-v) t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_sub x
  have hcomp := hg.hasFDerivAt.comp_hasDerivAt t hline
  have hgrad : transportOp v (travelingWave g v t) x = fderiv ℝ g (x - t • v) (-v) := by
    rw [transportOp_apply, spatialGrad_travelingWave, spatialGrad_eq_gradient, real_inner_comm,
      inner_gradient_left, ContinuousLinearMap.map_neg]
  rwa [hgrad]

/-- If `g` is unit-coordinate periodic, then `travelingWave g v t` remains unit-coordinate periodic
for every velocity `v` and every time `t`. -/
theorem isUnitCoordPeriodic_travelingWave {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsUnitCoordPeriodic g) (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    IsUnitCoordPeriodic (travelingWave g v t) := fun x i ↦ by
  rw [travelingWave_apply, travelingWave_apply,
    show x + EuclideanSpace.single i 1 - t • v = (x - t • v) + EuclideanSpace.single i 1 by abel,
    hg (x - t • v) i]

private lemma onesVec_eq_sum_single (d : ℕ) :
    onesVec d = ∑ i : Fin d, EuclideanSpace.single i (1 : ℝ) := by
  ext j; simp [onesVec_apply, EuclideanSpace.single]

/-- Under unit-coordinate periodicity, advection along `onesVec d` returns `travelingWave g` to its
initial profile at every integer time `t = n` (in particular at `T = 1`). -/
theorem travelingWave_onesVec_int_eq {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IsUnitCoordPeriodic g) (n : ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    travelingWave g (onesVec d) (n : ℝ) x = g x := by
  rw [travelingWave_apply, onesVec_eq_sum_single, Finset.smul_sum]
  have hshift : ∀ s : Finset (Fin d),
      g (x - ∑ i ∈ s, (n : ℝ) • EuclideanSpace.single i (1 : ℝ)) = g x := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      rw [Finset.sum_cons, sub_add_eq_sub_sub,
        show x - (n : ℝ) • EuclideanSpace.single a 1 -
            ∑ i ∈ s, (n : ℝ) • EuclideanSpace.single i (1 : ℝ) =
          (x - ∑ i ∈ s, (n : ℝ) • EuclideanSpace.single i (1 : ℝ)) -
            (n : ℝ) • EuclideanSpace.single a 1 by abel,
        hg.sub_zsmul_single _ a n, ih]
  exact hshift Finset.univ

/-- **Exact periodic transport IVP solution theorem**: for every differentiable unit-coordinate
periodic initial datum `g`, `travelingWave g v` solves the transport PDE on `(0, T) × Ω`, matches
`g` at `t = 0`, and preserves unit coordinate periodicity at all times. -/
theorem travelingWave_periodic_ivp_spec {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_diff : Differentiable ℝ g) (hg_per : IsUnitCoordPeriodic g)
    (v : EuclideanSpace ℝ (Fin d)) (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ) :
    (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
        HasDerivAt (fun s ↦ travelingWave g v s x) (transportOp v (travelingWave g v t) x) t) ∧
      (∀ x ∈ closure Ω, travelingWave g v 0 x = g x) ∧
      ∀ t ∈ Icc 0 T, IsUnitCoordPeriodic (travelingWave g v t) :=
  ⟨fun t _ x _ ↦ hasDerivAt_travelingWave v (hg_diff (x - t • v)),
    fun x _ ↦ travelingWave_zero g v x, fun t _ ↦ isUnitCoordPeriodic_travelingWave hg_per v t⟩

/-- Specialization of `travelingWave_periodic_ivp_spec` to the 10D transport benchmark on
`(0, 1)^{10}` with `v = onesVec 10` and `T = 1`, including exact period-1 return `u*(1, x) = g(x)`.
-/
theorem travelingWave_transport10D_spec {g : EuclideanSpace ℝ (Fin 10) → ℝ}
    (hg_diff : Differentiable ℝ g) (hg_per : IsUnitCoordPeriodic g) :
    let Ω := (openBox (fun _ : Fin 10 ↦ (0 : ℝ)) (fun _ ↦ 1) : Set (EuclideanSpace ℝ (Fin 10)))
    (∀ t ∈ Ioo 0 1, ∀ x ∈ Ω,
        HasDerivAt (fun s ↦ travelingWave g (onesVec 10) s x)
          (transportOp (onesVec 10) (travelingWave g (onesVec 10) t) x) t) ∧
      (∀ x ∈ closure Ω, travelingWave g (onesVec 10) 0 x = g x) ∧
      (∀ t ∈ Icc 0 1, IsUnitCoordPeriodic (travelingWave g (onesVec 10) t)) ∧
      ∀ x : EuclideanSpace ℝ (Fin 10), travelingWave g (onesVec 10) 1 x = g x := by
  intro Ω
  obtain ⟨hpde, hinit, hper⟩ := travelingWave_periodic_ivp_spec hg_diff hg_per (onesVec 10) Ω 1
  exact ⟨hpde, hinit, hper, fun x ↦ by simpa using travelingWave_onesVec_int_eq hg_per 1 x⟩
end TransportPDE

end Papers.arxiv_2302_00045

end
