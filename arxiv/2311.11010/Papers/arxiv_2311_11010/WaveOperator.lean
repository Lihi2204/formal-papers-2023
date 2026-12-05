module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Gholami, "Full Waveform Inversion and
   Lagrange Multipliers", arXiv:2311.11010 (arXiv:2311.11010v1), https://arxiv.org/abs/2311.11010v1,
   DOI: https://doi.org/10.1093/gji/ggae148. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Acoustic Wave Operator, FWI Equations, Lagrangian KKT Conditions, and Schur Duality

This module formalizes Section 3 and the shared regularized normal/Schur operator theory of
Ali Gholami, *Full Waveform Inversion and Lagrange Multipliers* (`arXiv:2311.11010v1`),
under standard Lean axioms:

1. **Continuous acoustic wave PDE (`IsAcousticWavePDESol`)**: $C^2$ solutions of
   $m(x)\,\partial_{tt} u(t, x) - \Delta_x u(t, x) = b(t, x)$ on $\mathbb{R} \times \mathbb{R}^d$,
   with smooth standing-wave witness `exists_nontrivial_isAcousticWavePDESol`.
2. **Space–time operators (`spaceDiag`, `spaceMul`, `spaceMulBilin`, `timeInner`, `waveMatrix`,
   `acousticTimeDeriv`, `acousticSpaceLap`, `acousticWaveMatrix`, `receiverSamplingMatrix`)**:
   spatial slowness multiplication, partial time inner product $\langle v, w \rangle_t$, space–time
   adjoint duality `inner_spaceMul_right`, affine wave operator $A(m) = \mathrm{diag}(m) D_{tt} +
   L_0$, Kronecker space–time stencils, and receiver restriction.
3. **Coupled FWI system, constrained least squares, standard Lagrangian, KKT stationarity, and
   model update (`IsFwiSolution`, `fwiDataMisfit`, `IsConstrainedFwiMin`, `fwiLagrangian`,
   `IsFwiKKTPoint`, `fwiModelUpdate`)**: exact Fréchet gradients (`HasGradientAt` and `gradient`),
   KKT equations, and Born secondary-source recovery `fwiModelUpdate_neg_spaceMul`.
4. **Regularized normal and Schur matrices (`waveNormalMatrix`, `waveDualSchur`, `dataSchurMatrix`,
   `dampedDataMatrix`)**: positive definiteness, invertibility, Guttman's push-through identity, and
   unified primal–dual Schur solution and uniqueness theorems.
5. **Causal 1D acoustic wave benchmark (`causalSecondDiff`, `causalWaveMatrix`,
   `isUnit_causalWaveMatrix`, `exists_heterogeneous_causal_fwi_benchmark`)**: unconditional
   invertibility for all $N_x, N_t \in \mathbb{N}$, $dx > 0$, $dt > 0$, $m \ge 0$, plus a
   heterogeneous sparse-receiver FWI benchmark witness.

## Main declarations

* `Papers.arxiv_2311_11010.IsAcousticWavePDESol`,
  `Papers.arxiv_2311_11010.exists_nontrivial_isAcousticWavePDESol`
* `Papers.arxiv_2311_11010.spaceDiag`,
  `Papers.arxiv_2311_11010.spaceMul`,
  `Papers.arxiv_2311_11010.spaceMulBilin`,
  `Papers.arxiv_2311_11010.timeInner`,
  `Papers.arxiv_2311_11010.inner_spaceMul_right`,
  `Papers.arxiv_2311_11010.waveMatrix`,
  `Papers.arxiv_2311_11010.acousticTimeDeriv`,
  `Papers.arxiv_2311_11010.acousticSpaceLap`,
  `Papers.arxiv_2311_11010.acousticWaveMatrix`,
  `Papers.arxiv_2311_11010.receiverSamplingMatrix`
* `Papers.arxiv_2311_11010.IsFwiSolution`,
  `Papers.arxiv_2311_11010.fwiDataMisfit`,
  `Papers.arxiv_2311_11010.IsConstrainedFwiMin`,
  `Papers.arxiv_2311_11010.fwiLagrangian`,
  `Papers.arxiv_2311_11010.hasGradientAt_fwiLagrangian_multiplier`,
  `Papers.arxiv_2311_11010.hasGradientAt_fwiLagrangian_wavefield`,
  `Papers.arxiv_2311_11010.hasGradientAt_fwiLagrangian_model`,
  `Papers.arxiv_2311_11010.IsFwiKKTPoint`,
  `Papers.arxiv_2311_11010.fwiModelUpdate`,
  `Papers.arxiv_2311_11010.fwiModelUpdate_neg_spaceMul`
* `Papers.arxiv_2311_11010.waveNormalMatrix`,
  `Papers.arxiv_2311_11010.waveDualSchur`,
  `Papers.arxiv_2311_11010.dataSchurMatrix`,
  `Papers.arxiv_2311_11010.dampedDataMatrix`,
  `Papers.arxiv_2311_11010.waveDualSchur_inv_mul_eq_dataSchurMatrix_inv`,
  `Papers.arxiv_2311_11010.schur_waveNormalMatrix_solution`,
  `Papers.arxiv_2311_11010.schur_waveNormalMatrix_unique`
* `Papers.arxiv_2311_11010.causalSecondDiff`,
  `Papers.arxiv_2311_11010.causalWaveMatrix`,
  `Papers.arxiv_2311_11010.isUnit_causalWaveMatrix`,
  `Papers.arxiv_2311_11010.exists_heterogeneous_causal_fwi_benchmark`

## Source correspondence

Read against `2023_multiplier.tex` (`arXiv:2311.11010v1`):
* `\label{waveEqc}`: `IsAcousticWavePDESol`, `exists_nontrivial_isAcousticWavePDESol`.
* `\label{Pair1}`, `\label{dataEq}`: `spaceDiag`, `spaceMul`, `spaceMulBilin`,
  `waveMatrix`, `acousticTimeDeriv`, `acousticSpaceLap`, `acousticWaveMatrix`,
  `receiverSamplingMatrix`, `IsFwiSolution`.
* `\label{EFWI_obj}`: `fwiDataMisfit`, `IsConstrainedFwiMin`,
  `isConstrainedFwiMin_of_isFwiSolution`.
* `\label{L}`: `fwiLagrangian`, `hasGradientAt_fwiLagrangian_multiplier`,
  `hasGradientAt_fwiLagrangian_wavefield`, `hasGradientAt_fwiLagrangian_model`, `IsFwiKKTPoint`,
  `isFwiKKTPoint_iff_eqs`, `isFwiKKTPoint_zero_of_isFwiSolution`.
* `\label{fwi_dm}`: `timeInner`, `inner_spaceMul_right`, `fwiModelUpdate`,
  `fwiModelUpdate_smul_multiplier`, `fwiModelUpdate_neg_spaceMul`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2311_11010

/-! ### 1. Continuous Acoustic Wave Equation -/

section ContinuousWavePDE

/-- A space–time field `u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ` solves the continuous acoustic wave
equation $m(x)\,\partial_{tt} u(t, x) - \Delta_x u(t, x) = b(t, x)$ on
$\mathbb{R} \times \mathbb{R}^d$ if at every $(t, x)$ it is $C^2$ in time, $C^2$ in space, and
satisfies the pointwise PDE. -/
def IsAcousticWavePDESol {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (b u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ t x, ContDiffAt ℝ 2 (fun s ↦ u s x) t ∧ ContDiffAt ℝ 2 (fun y ↦ u t y) x ∧
    m x * iteratedDeriv 2 (fun s ↦ u s x) t - Laplacian.laplacian (fun y ↦ u t y) x = b t x

/-- Definitional unfolding of `IsAcousticWavePDESol`. -/
theorem isAcousticWavePDESol_def {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℝ)
    (b u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsAcousticWavePDESol m b u =
      (∀ t x, ContDiffAt ℝ 2 (fun s ↦ u s x) t ∧ ContDiffAt ℝ 2 (fun y ↦ u t y) x ∧
        m x * iteratedDeriv 2 (fun s ↦ u s x) t - Laplacian.laplacian (fun y ↦ u t y) x = b t x) :=
  by rfl

/-- Pointwise characterization of `IsAcousticWavePDESol`. -/
@[simp, grind =] theorem isAcousticWavePDESol_iff {d : ℕ} {m : EuclideanSpace ℝ (Fin d) → ℝ}
    {b u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsAcousticWavePDESol m b u ↔
      ∀ t x, ContDiffAt ℝ 2 (fun s ↦ u s x) t ∧ ContDiffAt ℝ 2 (fun y ↦ u t y) x ∧
        m x * iteratedDeriv 2 (fun s ↦ u s x) t - Laplacian.laplacian (fun y ↦ u t y) x = b t x :=
  Iff.rfl

private lemma iteratedDeriv_two_sin (z : ℝ) : iteratedDeriv 2 Real.sin z = -Real.sin z := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_sin, Real.deriv_cos]

/-- Nontrivial smooth standing-wave solution $u(t, x) = \sin t \sin x_0$ of the homogeneous 1D
acoustic wave equation with unit squared slowness $m(x) = 1$ and zero source $b = 0$. -/
theorem exists_nontrivial_isAcousticWavePDESol :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ,
      u ≠ 0 ∧ ContDiff ℝ 2 (Function.uncurry u) ∧ IsAcousticWavePDESol (fun _ ↦ 1) 0 u := by
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t x ↦ Real.sin t * Real.sin (proj0 x)
  refine ⟨u, ?_, ?_, ?_⟩
  · intro hu
    let x0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (Real.pi / 2)
    have hval : u (Real.pi / 2) x0 = 0 := by simpa using congrFun (congrFun hu (Real.pi / 2)) x0
    have hpx : proj0 x0 = Real.pi / 2 := by simp [proj0, x0, EuclideanSpace.proj, PiLp.proj_apply]
    simp only [u, hpx, Real.sin_pi_div_two, mul_one, one_ne_zero] at hval
  · exact (Real.contDiff_sin.comp contDiff_fst).mul
      (Real.contDiff_sin.comp (proj0.contDiff.comp contDiff_snd))
  · rw [isAcousticWavePDESol_iff]
    intro t x
    have hx_sin : ContDiff ℝ 2 (Real.sin ∘ proj0) := Real.contDiff_sin.comp proj0.contDiff
    refine ⟨(Real.contDiff_sin.mul contDiff_const).contDiffAt,
      (contDiff_const.mul hx_sin).contDiffAt, ?_⟩
    have htime : iteratedDeriv 2 (fun s ↦ u s x) t = -Real.sin t * Real.sin (proj0 x) := by
      have heq : (fun s ↦ u s x) = Real.sin (proj0 x) • Real.sin := by ext s; simp [u, mul_comm]
      rw [heq, iteratedDeriv_const_smul_field, iteratedDeriv_two_sin]; ring
    have hspace : Laplacian.laplacian (fun y ↦ u t y) x = -Real.sin t * Real.sin (proj0 x) := by
      have heq : (fun y ↦ u t y) = Real.sin t • (Real.sin ∘ proj0) := by rfl
      rw [heq, InnerProductSpace.laplacian_smul (Real.sin t) hx_sin.contDiffAt]
      have hlap := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
        (Real.sin ∘ proj0) (EuclideanSpace.basisFun (Fin 1) ℝ)) x
      rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hlap
      rw [hlap, proj0.iteratedFDeriv_comp_right (Real.contDiff_sin (n := 2)) x le_rfl]
      have hb0 : proj0 (EuclideanSpace.single 0 1) = 1 := by
        simp [proj0, EuclideanSpace.proj, PiLp.proj_apply]
      have hvec : (fun i : Fin 2 ↦ proj0 (![EuclideanSpace.basisFun (Fin 1) ℝ 0,
          EuclideanSpace.basisFun (Fin 1) ℝ 0] i)) = fun _ ↦ (1 : ℝ) := by
        ext i; fin_cases i <;> simp [hb0]
      rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, hvec,
        ← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_two_sin]
      simp only [smul_eq_mul]; ring
    simp [htime, hspace]

end ContinuousWavePDE

/-! ### 2. Space–Time Operators and Discretized Wave Matrix -/

section SpaceDiag

variable {X T : Type*} [DecidableEq X] [DecidableEq T]

/-- Space-diagonal matrix $\mathrm{diag}(m)$ on $X \times T$ repeating `m : EuclideanSpace ℝ X`
at every time index `t : T`. -/
def spaceDiag (m : EuclideanSpace ℝ X) : Matrix (X × T) (X × T) ℝ :=
  Matrix.diagonal fun xt ↦ m xt.1

/-- Definitional unfolding of `spaceDiag`. -/
theorem spaceDiag_def (m : EuclideanSpace ℝ X) :
    spaceDiag (T := T) m = Matrix.diagonal fun xt ↦ m xt.1 := by rfl

/-- Entry formula for `spaceDiag`. -/
@[simp, grind =] theorem spaceDiag_apply (m : EuclideanSpace ℝ X) (xt yz : X × T) :
    spaceDiag m xt yz = if xt = yz then m xt.1 else 0 := by simp [spaceDiag, Matrix.diagonal_apply]

/-- `spaceDiag m` is symmetric for every spatial model `m`. -/
theorem isSymm_spaceDiag (m : EuclideanSpace ℝ X) : (spaceDiag (T := T) m).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Transpose of `spaceDiag m`. -/
@[simp, grind =] theorem spaceDiag_transpose (m : EuclideanSpace ℝ X) :
    (spaceDiag (T := T) m)ᵀ = spaceDiag m := Matrix.diagonal_transpose _

/-- `spaceDiag` of the zero model is the zero matrix. -/
@[simp, grind =] theorem spaceDiag_zero : spaceDiag (X := X) (T := T) 0 = 0 := by simp [spaceDiag]

/-- Additivity of `spaceDiag`. -/
theorem spaceDiag_add (m₁ m₂ : EuclideanSpace ℝ X) :
    spaceDiag (T := T) (m₁ + m₂) = spaceDiag m₁ + spaceDiag m₂ := by
  ext xt yz; by_cases h : xt = yz <;> simp [h]

/-- Subtraction linearity of `spaceDiag`. -/
theorem spaceDiag_sub (m₁ m₂ : EuclideanSpace ℝ X) :
    spaceDiag (T := T) (m₁ - m₂) = spaceDiag m₁ - spaceDiag m₂ := by
  ext xt yz; by_cases h : xt = yz <;> simp [h]

/-- Scalar-multiplication linearity of `spaceDiag`. -/
theorem spaceDiag_smul (c : ℝ) (m : EuclideanSpace ℝ X) :
    spaceDiag (T := T) (c • m) = c • spaceDiag m := by
  ext xt yz; by_cases h : xt = yz <;> simp [h]

end SpaceDiag

section SpaceMul

variable {X T : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]

/-- Elementwise spatial multiplication $(m \circ u)(x, t) = m(x)\,u(x, t)$ on
`EuclideanSpace ℝ (X × T)`. -/
noncomputable def spaceMul (m : EuclideanSpace ℝ X) (u : EuclideanSpace ℝ (X × T)) :
    EuclideanSpace ℝ (X × T) := (spaceDiag m).toEuclideanLin u

/-- Definitional unfolding of `spaceMul`. -/
theorem spaceMul_def (m : EuclideanSpace ℝ X) (u : EuclideanSpace ℝ (X × T)) :
    spaceMul m u = (spaceDiag m).toEuclideanLin u := by rfl

/-- Coordinatewise formula for `spaceMul`. -/
@[simp, grind =] theorem spaceMul_apply (m : EuclideanSpace ℝ X)
    (u : EuclideanSpace ℝ (X × T)) (xt : X × T) : spaceMul m u xt = m xt.1 * u xt := by
  simp [spaceMul, spaceDiag, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

/-- Left zero law for `spaceMul`. -/
@[simp, grind =] theorem spaceMul_zero_left (u : EuclideanSpace ℝ (X × T)) : spaceMul 0 u = 0 := by
  ext xt; simp

/-- Right zero law for `spaceMul`. -/
@[simp, grind =] theorem spaceMul_zero_right (m : EuclideanSpace ℝ X) :
    spaceMul m (0 : EuclideanSpace ℝ (X × T)) = 0 := map_zero _

/-- Left additivity of `spaceMul`. -/
theorem spaceMul_add_left (m₁ m₂ : EuclideanSpace ℝ X) (u : EuclideanSpace ℝ (X × T)) :
    spaceMul (m₁ + m₂) u = spaceMul m₁ u + spaceMul m₂ u := by ext xt; simp [add_mul]

/-- Right additivity of `spaceMul`. -/
theorem spaceMul_add_right (m : EuclideanSpace ℝ X) (u₁ u₂ : EuclideanSpace ℝ (X × T)) :
    spaceMul m (u₁ + u₂) = spaceMul m u₁ + spaceMul m u₂ := map_add _ u₁ u₂

/-- Left subtraction linearity of `spaceMul`. -/
theorem spaceMul_sub_left (m₁ m₂ : EuclideanSpace ℝ X) (u : EuclideanSpace ℝ (X × T)) :
    spaceMul (m₁ - m₂) u = spaceMul m₁ u - spaceMul m₂ u := by ext xt; simp [sub_mul]

/-- Right subtraction linearity of `spaceMul`. -/
theorem spaceMul_sub_right (m : EuclideanSpace ℝ X) (u₁ u₂ : EuclideanSpace ℝ (X × T)) :
    spaceMul m (u₁ - u₂) = spaceMul m u₁ - spaceMul m u₂ := map_sub _ u₁ u₂

/-- Left negation law for `spaceMul`. -/
@[simp, grind =] theorem spaceMul_neg_left (m : EuclideanSpace ℝ X) (u : EuclideanSpace ℝ (X × T)) :
    spaceMul (-m) u = -spaceMul m u := by ext xt; simp

/-- Right negation law for `spaceMul`. -/
@[simp, grind =] theorem spaceMul_neg_right (m : EuclideanSpace ℝ X)
    (u : EuclideanSpace ℝ (X × T)) : spaceMul m (-u) = -spaceMul m u := map_neg _ u

/-- Left scalar-multiplication linearity of `spaceMul`. -/
theorem spaceMul_smul_left (c : ℝ) (m : EuclideanSpace ℝ X) (u : EuclideanSpace ℝ (X × T)) :
    spaceMul (c • m) u = c • spaceMul m u := by ext xt; simp [mul_assoc]

/-- Right scalar-multiplication linearity of `spaceMul`. -/
theorem spaceMul_smul_right (c : ℝ) (m : EuclideanSpace ℝ X) (u : EuclideanSpace ℝ (X × T)) :
    spaceMul m (c • u) = c • spaceMul m u := map_smul _ c u

/-- `spaceMul` bundled as an `ℝ`-bilinear map
`EuclideanSpace ℝ X →ₗ[ℝ] EuclideanSpace ℝ (X × T) →ₗ[ℝ] EuclideanSpace ℝ (X × T)`. -/
noncomputable def spaceMulBilin :
    EuclideanSpace ℝ X →ₗ[ℝ] EuclideanSpace ℝ (X × T) →ₗ[ℝ] EuclideanSpace ℝ (X × T) where
  toFun m := (spaceDiag m).toEuclideanLin
  map_add' m₁ m₂ := by ext u xt; simp [← spaceMul_def, add_mul]
  map_smul' c m := by ext u xt; simp [← spaceMul_def, mul_assoc]

/-- Definitional unfolding of `spaceMulBilin`. -/
theorem spaceMulBilin_def (m : EuclideanSpace ℝ X) :
    spaceMulBilin (T := T) m = (spaceDiag m).toEuclideanLin := by rfl

/-- Evaluation of `spaceMulBilin` equals `spaceMul`. -/
@[simp, grind =] theorem spaceMulBilin_apply (m : EuclideanSpace ℝ X)
    (u : EuclideanSpace ℝ (X × T)) : spaceMulBilin m u = spaceMul m u := by rfl

end SpaceMul

section TimeInner

variable {X T : Type*} [Fintype T]

/-- Partial inner product over time $\langle v, w \rangle_t(x) = \sum_{t \in T} v(x, t)\,w(x, t)$.
-/
noncomputable def timeInner (v w : EuclideanSpace ℝ (X × T)) : EuclideanSpace ℝ X :=
  WithLp.toLp 2 fun x ↦ ∑ t : T, v (x, t) * w (x, t)

/-- Definitional unfolding of `timeInner`. -/
theorem timeInner_def (v w : EuclideanSpace ℝ (X × T)) :
    timeInner v w = WithLp.toLp 2 fun x ↦ ∑ t : T, v (x, t) * w (x, t) := by rfl

/-- Spatial coordinate formula for `timeInner`. -/
@[simp, grind =] theorem timeInner_apply (v w : EuclideanSpace ℝ (X × T)) (x : X) :
    timeInner v w x = ∑ t : T, v (x, t) * w (x, t) := by rfl

/-- Symmetry of the partial time inner product:
$\langle v, w \rangle_t = \langle w, v \rangle_t$. -/
theorem timeInner_comm (v w : EuclideanSpace ℝ (X × T)) : timeInner v w = timeInner w v := by
  ext x; simp [mul_comm]

/-- Left zero law for `timeInner`. -/
@[simp, grind =] theorem timeInner_zero_left (w : EuclideanSpace ℝ (X × T)) :
    timeInner 0 w = 0 := by ext x; simp

/-- Right zero law for `timeInner`. -/
@[simp, grind =] theorem timeInner_zero_right (v : EuclideanSpace ℝ (X × T)) :
    timeInner v 0 = 0 := by ext x; simp

/-- Left additivity of `timeInner`. -/
theorem timeInner_add_left (v₁ v₂ w : EuclideanSpace ℝ (X × T)) :
    timeInner (v₁ + v₂) w = timeInner v₁ w + timeInner v₂ w := by
  ext x; simp [add_mul, Finset.sum_add_distrib]

/-- Right additivity of `timeInner`. -/
theorem timeInner_add_right (v w₁ w₂ : EuclideanSpace ℝ (X × T)) :
    timeInner v (w₁ + w₂) = timeInner v w₁ + timeInner v w₂ := by
  ext x; simp [mul_add, Finset.sum_add_distrib]

/-- Left subtraction linearity of `timeInner`. -/
theorem timeInner_sub_left (v₁ v₂ w : EuclideanSpace ℝ (X × T)) :
    timeInner (v₁ - v₂) w = timeInner v₁ w - timeInner v₂ w := by
  ext x; simp [sub_mul, Finset.sum_sub_distrib]

/-- Right subtraction linearity of `timeInner`. -/
theorem timeInner_sub_right (v w₁ w₂ : EuclideanSpace ℝ (X × T)) :
    timeInner v (w₁ - w₂) = timeInner v w₁ - timeInner v w₂ := by
  ext x; simp [mul_sub, Finset.sum_sub_distrib]

/-- Left negation law for `timeInner`. -/
@[simp, grind =] theorem timeInner_neg_left (v w : EuclideanSpace ℝ (X × T)) :
    timeInner (-v) w = -timeInner v w := by ext x; simp

/-- Right negation law for `timeInner`. -/
@[simp, grind =] theorem timeInner_neg_right (v w : EuclideanSpace ℝ (X × T)) :
    timeInner v (-w) = -timeInner v w := by ext x; simp

/-- Left scalar-multiplication linearity of `timeInner`. -/
theorem timeInner_smul_left (c : ℝ) (v w : EuclideanSpace ℝ (X × T)) :
    timeInner (c • v) w = c • timeInner v w := by ext x; simp [mul_assoc, ← Finset.mul_sum]

/-- Right scalar-multiplication linearity of `timeInner`. -/
theorem timeInner_smul_right (c : ℝ) (v w : EuclideanSpace ℝ (X × T)) :
    timeInner v (c • w) = c • timeInner v w := by ext x; simp [mul_left_comm, ← Finset.mul_sum]

/-- Pointwise nonnegativity of the temporal energy $\langle v, v \rangle_t(x) \ge 0$. -/
theorem timeInner_self_nonneg (v : EuclideanSpace ℝ (X × T)) (x : X) : 0 ≤ timeInner v v x :=
  Finset.sum_nonneg fun t _ ↦ mul_self_nonneg (v (x, t))

/-- Strict positivity of $\langle v, v \rangle_t(x)$ iff `v (x, t) ≠ 0` at some time `t : T`. -/
theorem timeInner_self_pos_iff (v : EuclideanSpace ℝ (X × T)) (x : X) :
    0 < timeInner v v x ↔ ∃ t : T, v (x, t) ≠ 0 := by
  rw [timeInner_apply, Finset.sum_pos_iff_of_nonneg (fun t _ ↦ mul_self_nonneg (v (x, t)))]
  simp [mul_self_pos]

end TimeInner

section SpaceTimeDuality

variable {X T : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]

/-- Pulling a spatial multiplier `m` out of the left argument of `timeInner`. -/
theorem timeInner_spaceMul_left (m : EuclideanSpace ℝ X) (v w : EuclideanSpace ℝ (X × T)) (x : X) :
    timeInner (spaceMul m v) w x = m x * timeInner v w x := by
  simp only [timeInner_apply, spaceMul_apply, mul_assoc, ← Finset.mul_sum]

/-- Pulling a spatial multiplier `m` out of the right argument of `timeInner`. -/
theorem timeInner_spaceMul_right (m : EuclideanSpace ℝ X) (v w : EuclideanSpace ℝ (X × T))
    (x : X) : timeInner v (spaceMul m w) x = m x * timeInner v w x := by
  simp only [timeInner_apply, spaceMul_apply, mul_left_comm (v (x, _)) (m x), ← Finset.mul_sum]

/-- **Space–time adjoint duality** between `spaceMul` and `timeInner`:
$\langle v, \delta m \circ w \rangle_{t,x} = \langle \langle v, w \rangle_t, \delta m \rangle_x$. -/
theorem inner_spaceMul_right (v w : EuclideanSpace ℝ (X × T)) (δm : EuclideanSpace ℝ X) :
    ⟪v, spaceMul δm w⟫_ℝ = ⟪timeInner v w, δm⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, spaceMul_apply, timeInner_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by ring

/-- Left-slot space–time adjoint duality:
$\langle \delta m \circ w, v \rangle_{t,x} = \langle \delta m, \langle w, v \rangle_t \rangle_x$. -/
theorem inner_spaceMul_left (δm : EuclideanSpace ℝ X) (w v : EuclideanSpace ℝ (X × T)) :
    ⟪spaceMul δm w, v⟫_ℝ = ⟪δm, timeInner w v⟫_ℝ := by
  rw [real_inner_comm, inner_spaceMul_right, timeInner_comm, real_inner_comm]

end SpaceTimeDuality

section WaveMatrix

variable {X T : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]

/-- Affine-in-slowness discretized wave operator $A(m) = \mathrm{diag}(m)\,D_{tt} + L_0$. -/
noncomputable def waveMatrix (Dtt L0 : Matrix (X × T) (X × T) ℝ) (m : EuclideanSpace ℝ X) :
    Matrix (X × T) (X × T) ℝ := spaceDiag m * Dtt + L0

/-- Definitional unfolding of `waveMatrix`. -/
theorem waveMatrix_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (m : EuclideanSpace ℝ X) :
    waveMatrix Dtt L0 m = spaceDiag m * Dtt + L0 := by rfl

/-- Entry formula for `waveMatrix`. -/
@[simp, grind =] theorem waveMatrix_apply (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (m : EuclideanSpace ℝ X) (xt yz : X × T) :
    waveMatrix Dtt L0 m xt yz = m xt.1 * Dtt xt yz + L0 xt yz := by
  rw [waveMatrix, Matrix.add_apply, spaceDiag, Matrix.diagonal_mul]

/-- Exact affine difference law $A(m') - A(m) = \mathrm{diag}(m' - m)\,D_{tt}$. -/
theorem waveMatrix_sub_waveMatrix (Dtt L0 : Matrix (X × T) (X × T) ℝ) (m' m : EuclideanSpace ℝ X) :
    waveMatrix Dtt L0 m' - waveMatrix Dtt L0 m = spaceDiag (m' - m) * Dtt := by
  rw [waveMatrix_def, waveMatrix_def, add_sub_add_right_eq_sub, ← Matrix.sub_mul, ← spaceDiag_sub]

/-- Action of `waveMatrix Dtt L0 m` on a space–time wavefield `u : EuclideanSpace ℝ (X × T)`. -/
theorem waveMatrix_toEuclideanLin_apply (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (m : EuclideanSpace ℝ X) (u : EuclideanSpace ℝ (X × T)) :
    (waveMatrix Dtt L0 m).toEuclideanLin u =
      spaceMul m (Dtt.toEuclideanLin u) + L0.toEuclideanLin u := by
  rw [waveMatrix_def, map_add, LinearMap.add_apply, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
    LinearMap.comp_apply]
  rfl

/-- Exact model-perturbation scattering identity $(A(m') - A(m))u = (m' - m) \circ (D_{tt} u)$. -/
theorem waveMatrix_toEuclideanLin_sub (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (m' m : EuclideanSpace ℝ X) (u : EuclideanSpace ℝ (X × T)) :
    (waveMatrix Dtt L0 m').toEuclideanLin u - (waveMatrix Dtt L0 m).toEuclideanLin u =
      spaceMul (m' - m) (Dtt.toEuclideanLin u) := by
  rw [waveMatrix_toEuclideanLin_apply, waveMatrix_toEuclideanLin_apply,
    add_sub_add_right_eq_sub, ← spaceMul_sub_left]

end WaveMatrix

section KroneckerAndSampling

/-- Kronecker lifting $I_X \otimes D_{t,2}$ of `Dt2 : Matrix T T ℝ` to `X × T`. -/
noncomputable def acousticTimeDeriv (X : Type*) [DecidableEq X] {T : Type*}
    (Dt2 : Matrix T T ℝ) : Matrix (X × T) (X × T) ℝ := (1 : Matrix X X ℝ) ⊗ₖ Dt2

/-- Definitional unfolding of `acousticTimeDeriv`. -/
theorem acousticTimeDeriv_def (X : Type*) [DecidableEq X] {T : Type*} (Dt2 : Matrix T T ℝ) :
    acousticTimeDeriv X Dt2 = (1 : Matrix X X ℝ) ⊗ₖ Dt2 := by rfl

/-- Entry formula for `acousticTimeDeriv`. -/
@[simp, grind =] theorem acousticTimeDeriv_apply (X : Type*) [DecidableEq X] {T : Type*}
    (Dt2 : Matrix T T ℝ) (xt yz : X × T) :
    acousticTimeDeriv X Dt2 xt yz = if xt.1 = yz.1 then Dt2 xt.2 yz.2 else 0 := by
  simp [acousticTimeDeriv, Matrix.one_apply]

/-- Kronecker lifting $\mathrm{Lap} \otimes I_T$ of `Lap : Matrix X X ℝ` to `X × T`. -/
noncomputable def acousticSpaceLap {X : Type*} (Lap : Matrix X X ℝ) (T : Type*) [DecidableEq T] :
    Matrix (X × T) (X × T) ℝ := Lap ⊗ₖ (1 : Matrix T T ℝ)

/-- Definitional unfolding of `acousticSpaceLap`. -/
theorem acousticSpaceLap_def {X : Type*} (Lap : Matrix X X ℝ) (T : Type*) [DecidableEq T] :
    acousticSpaceLap Lap T = Lap ⊗ₖ (1 : Matrix T T ℝ) := by rfl

/-- Entry formula for `acousticSpaceLap`. -/
@[simp, grind =] theorem acousticSpaceLap_apply {X : Type*} (Lap : Matrix X X ℝ) (T : Type*)
    [DecidableEq T] (xt yz : X × T) :
    acousticSpaceLap Lap T xt yz = if xt.2 = yz.2 then Lap xt.1 yz.1 else 0 := by
  simp [acousticSpaceLap, Matrix.one_apply]

/-- Separable Kronecker space–time acoustic wave matrix
$\mathrm{diag}(m)(I_X \otimes D_{t,2}) + (\mathrm{Lap} \otimes I_T)$. -/
noncomputable def acousticWaveMatrix {X T : Type*} [Fintype X] [DecidableEq X]
    [Fintype T] [DecidableEq T] (Dt2 : Matrix T T ℝ) (Lap : Matrix X X ℝ)
    (m : EuclideanSpace ℝ X) : Matrix (X × T) (X × T) ℝ :=
  waveMatrix (acousticTimeDeriv X Dt2) (acousticSpaceLap Lap T) m

/-- Definitional unfolding of `acousticWaveMatrix`. -/
theorem acousticWaveMatrix_def {X T : Type*} [Fintype X] [DecidableEq X]
    [Fintype T] [DecidableEq T] (Dt2 : Matrix T T ℝ) (Lap : Matrix X X ℝ) (m : EuclideanSpace ℝ X) :
    acousticWaveMatrix Dt2 Lap m =
      waveMatrix (acousticTimeDeriv X Dt2) (acousticSpaceLap Lap T) m := by rfl

/-- Entry formula for `acousticWaveMatrix`. -/
@[simp, grind =] theorem acousticWaveMatrix_apply {X T : Type*} [Fintype X] [DecidableEq X]
    [Fintype T] [DecidableEq T] (Dt2 : Matrix T T ℝ) (Lap : Matrix X X ℝ)
    (m : EuclideanSpace ℝ X) (xt yz : X × T) :
    acousticWaveMatrix Dt2 Lap m xt yz =
      m xt.1 * (if xt.1 = yz.1 then Dt2 xt.2 yz.2 else 0) +
        (if xt.2 = yz.2 then Lap xt.1 yz.1 else 0) := by simp [acousticWaveMatrix]

/-- Receiver restriction matrix sampling a space–time wavefield at spatial locations `loc : R → X`
at every time step. -/
noncomputable def receiverSamplingMatrix {R X T : Type*} [DecidableEq X] [DecidableEq T]
    (loc : R → X) : Matrix (R × T) (X × T) ℝ :=
  Matrix.of fun rt xt ↦ if xt = (loc rt.1, rt.2) then 1 else 0

/-- Definitional unfolding of `receiverSamplingMatrix`. -/
theorem receiverSamplingMatrix_def {R X T : Type*} [DecidableEq X] [DecidableEq T] (loc : R → X) :
    receiverSamplingMatrix (T := T) loc =
      Matrix.of fun rt xt ↦ if xt = (loc rt.1, rt.2) then 1 else 0 := by rfl

/-- Entry formula for `receiverSamplingMatrix`. -/
@[simp, grind =] theorem receiverSamplingMatrix_apply {R X T : Type*} [DecidableEq X]
    [DecidableEq T] (loc : R → X) (rt : R × T) (xt : X × T) :
    receiverSamplingMatrix loc rt xt = if xt = (loc rt.1, rt.2) then 1 else 0 := by rfl

/-- Action of `receiverSamplingMatrix loc` on a space–time wavefield `u`. -/
@[simp, grind =] theorem receiverSamplingMatrix_toEuclideanLin_apply {R X T : Type*}
    [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]
    (loc : R → X) (u : EuclideanSpace ℝ (X × T)) (rt : R × T) :
    (receiverSamplingMatrix loc).toEuclideanLin u rt = u (loc rt.1, rt.2) := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

end KroneckerAndSampling

/-! ### 3. Coupled FWI System, Constrained Least Squares, Lagrangian, KKT & Model Update -/

section CoupledFwi

variable {X T D : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]

/-- Coupled forward/data FWI equations $A(m^*) u^* = b^*$ and $P u^* = d^*$. -/
def IsFwiSolution (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (mStar : EuclideanSpace ℝ X) (uStar : EuclideanSpace ℝ (X × T)) : Prop :=
  (waveMatrix Dtt L0 mStar).toEuclideanLin uStar = bStar ∧ P.toEuclideanLin uStar = dStar

/-- Definitional unfolding of `IsFwiSolution`. -/
theorem isFwiSolution_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (mStar : EuclideanSpace ℝ X) (uStar : EuclideanSpace ℝ (X × T)) :
    IsFwiSolution Dtt L0 P bStar dStar mStar uStar =
      ((waveMatrix Dtt L0 mStar).toEuclideanLin uStar = bStar ∧
        P.toEuclideanLin uStar = dStar) := by rfl

/-- Equivalence characterization of `IsFwiSolution`. -/
@[simp, grind =] theorem isFwiSolution_iff {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar : EuclideanSpace ℝ (X × T)} {dStar : EuclideanSpace ℝ D}
    {mStar : EuclideanSpace ℝ X} {uStar : EuclideanSpace ℝ (X × T)} :
    IsFwiSolution Dtt L0 P bStar dStar mStar uStar ↔
      (waveMatrix Dtt L0 mStar).toEuclideanLin uStar = bStar ∧
        P.toEuclideanLin uStar = dStar := Iff.rfl

end CoupledFwi

section ConstrainedLSAndLagrangian

variable {X T D : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T] [Fintype D]

/-- Squared $\ell_2$ data misfit $\|P u - d^*\|_2^2$ on `EuclideanSpace ℝ D`. -/
noncomputable def fwiDataMisfit (P : Matrix D (X × T) ℝ) (dStar : EuclideanSpace ℝ D)
    (u : EuclideanSpace ℝ (X × T)) : ℝ := ‖P.toEuclideanLin u - dStar‖ ^ 2

/-- Definitional unfolding of `fwiDataMisfit`. -/
theorem fwiDataMisfit_def (P : Matrix D (X × T) ℝ) (dStar : EuclideanSpace ℝ D)
    (u : EuclideanSpace ℝ (X × T)) : fwiDataMisfit P dStar u = ‖P.toEuclideanLin u - dStar‖ ^ 2 :=
  by rfl

/-- The squared $\ell_2$ data misfit `fwiDataMisfit` is always nonnegative. -/
theorem fwiDataMisfit_nonneg (P : Matrix D (X × T) ℝ) (dStar : EuclideanSpace ℝ D)
    (u : EuclideanSpace ℝ (X × T)) : 0 ≤ fwiDataMisfit P dStar u := sq_nonneg _

/-- `fwiDataMisfit` vanishes if and only if $P u = d^*$. -/
@[simp, grind =] theorem fwiDataMisfit_eq_zero_iff {P : Matrix D (X × T) ℝ}
    {dStar : EuclideanSpace ℝ D} {u : EuclideanSpace ℝ (X × T)} :
    fwiDataMisfit P dStar u = 0 ↔ P.toEuclideanLin u = dStar := by
  rw [fwiDataMisfit, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Global minimizer `(mStar, uStar)` of $\min_{m, u} \|P u - d^*\|_2^2$ subject to $A(m) u = b^*$.
-/
def IsConstrainedFwiMin (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (mStar : EuclideanSpace ℝ X) (uStar : EuclideanSpace ℝ (X × T)) : Prop :=
  (waveMatrix Dtt L0 mStar).toEuclideanLin uStar = bStar ∧
    ∀ m u, (waveMatrix Dtt L0 m).toEuclideanLin u = bStar →
      fwiDataMisfit P dStar uStar ≤ fwiDataMisfit P dStar u

/-- Definitional unfolding of `IsConstrainedFwiMin`. -/
theorem isConstrainedFwiMin_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (mStar : EuclideanSpace ℝ X) (uStar : EuclideanSpace ℝ (X × T)) :
    IsConstrainedFwiMin Dtt L0 P bStar dStar mStar uStar =
      ((waveMatrix Dtt L0 mStar).toEuclideanLin uStar = bStar ∧
        ∀ m u, (waveMatrix Dtt L0 m).toEuclideanLin u = bStar →
          fwiDataMisfit P dStar uStar ≤ fwiDataMisfit P dStar u) := by rfl

/-- Equivalence characterization of `IsConstrainedFwiMin`. -/
@[simp, grind =] theorem isConstrainedFwiMin_iff {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar : EuclideanSpace ℝ (X × T)} {dStar : EuclideanSpace ℝ D}
    {mStar : EuclideanSpace ℝ X} {uStar : EuclideanSpace ℝ (X × T)} :
    IsConstrainedFwiMin Dtt L0 P bStar dStar mStar uStar ↔
      (waveMatrix Dtt L0 mStar).toEuclideanLin uStar = bStar ∧
        ∀ m u, (waveMatrix Dtt L0 m).toEuclideanLin u = bStar →
          fwiDataMisfit P dStar uStar ≤ fwiDataMisfit P dStar u := Iff.rfl

/-- Every exact FWI solution is a global minimizer of the constrained least-squares objective. -/
theorem isConstrainedFwiMin_of_isFwiSolution {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar : EuclideanSpace ℝ (X × T)} {dStar : EuclideanSpace ℝ D}
    {mStar : EuclideanSpace ℝ X} {uStar : EuclideanSpace ℝ (X × T)}
    (hsol : IsFwiSolution Dtt L0 P bStar dStar mStar uStar) :
    IsConstrainedFwiMin Dtt L0 P bStar dStar mStar uStar := by
  refine ⟨hsol.1, fun m u _ ↦ ?_⟩
  rw [fwiDataMisfit_eq_zero_iff.mpr hsol.2]
  exact fwiDataMisfit_nonneg P dStar u

/-- Standard FWI Lagrangian functional
$\mathcal{L}(m, u, v) = \frac{1}{2}\|P u - d^*\|_2^2 + \langle v, A(m) u - b^* \rangle_{t,x}$. -/
noncomputable def fwiLagrangian (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) (u v : EuclideanSpace ℝ (X × T)) : ℝ :=
  (1 / 2 : ℝ) * ‖P.toEuclideanLin u - dStar‖ ^ 2 +
    ⟪v, (waveMatrix Dtt L0 m).toEuclideanLin u - bStar⟫_ℝ

/-- Definitional unfolding of `fwiLagrangian`. -/
theorem fwiLagrangian_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) (u v : EuclideanSpace ℝ (X × T)) :
    fwiLagrangian Dtt L0 P bStar dStar m u v =
      (1 / 2 : ℝ) * ‖P.toEuclideanLin u - dStar‖ ^ 2 +
        ⟪v, (waveMatrix Dtt L0 m).toEuclideanLin u - bStar⟫_ℝ := by rfl

/-- At `v = 0`, `fwiLagrangian` equals $\frac{1}{2}\|P u - d^*\|_2^2$. -/
@[simp, grind =] theorem fwiLagrangian_zero_multiplier (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) (u : EuclideanSpace ℝ (X × T)) :
    fwiLagrangian Dtt L0 P bStar dStar m u 0 = (1 / 2 : ℝ) * ‖P.toEuclideanLin u - dStar‖ ^ 2 := by
  simp [fwiLagrangian]

/-- Expressing `fwiLagrangian` in terms of `fwiDataMisfit`. -/
theorem fwiLagrangian_eq_half_fwiDataMisfit_add (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) (u v : EuclideanSpace ℝ (X × T)) :
    fwiLagrangian Dtt L0 P bStar dStar m u v =
      (1 / 2 : ℝ) * fwiDataMisfit P dStar u +
        ⟪v, (waveMatrix Dtt L0 m).toEuclideanLin u - bStar⟫_ℝ := by rfl

/-- On any wave-equation-feasible state $A(m)u = b^*$, `fwiLagrangian` reduces to
$\frac{1}{2}\|P u - d^*\|_2^2$. -/
theorem fwiLagrangian_of_waveEq {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    (P : Matrix D (X × T) ℝ) {bStar : EuclideanSpace ℝ (X × T)} (dStar : EuclideanSpace ℝ D)
    {m : EuclideanSpace ℝ X} {u : EuclideanSpace ℝ (X × T)}
    (hu : (waveMatrix Dtt L0 m).toEuclideanLin u = bStar) (v : EuclideanSpace ℝ (X × T)) :
    fwiLagrangian Dtt L0 P bStar dStar m u v = (1 / 2 : ℝ) * ‖P.toEuclideanLin u - dStar‖ ^ 2 := by
  simp [fwiLagrangian, hu]

/-- Exact Fréchet gradient of `fwiLagrangian` with respect to the Lagrange multiplier `v`:
$\nabla_v \mathcal{L}(m, u, v) = A(m) u - b^*$. -/
theorem hasGradientAt_fwiLagrangian_multiplier (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) (u v : EuclideanSpace ℝ (X × T)) :
    HasGradientAt (fun v' ↦ fwiLagrangian Dtt L0 P bStar dStar m u v')
      ((waveMatrix Dtt L0 m).toEuclideanLin u - bStar) v := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let r := (waveMatrix Dtt L0 m).toEuclideanLin u - bStar
  have heq : (fun v' ↦ fwiLagrangian Dtt L0 P bStar dStar m u v') =
      fun v' ↦ (1 / 2 : ℝ) * ‖P.toEuclideanLin u - dStar‖ ^ 2 +
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (X × T)) r v' := by
    ext v'; simp only [fwiLagrangian, InnerProductSpace.toDual_apply_apply, r]; rw [real_inner_comm]
  rw [heq]
  simpa only [zero_add] using
    (hasFDerivAt_const ((1 / 2 : ℝ) * ‖P.toEuclideanLin u - dStar‖ ^ 2) v).fun_add
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (X × T)) r).hasFDerivAt

/-- Exact Fréchet gradient of `fwiLagrangian` with respect to the model squared slowness `m`:
$\nabla_m \mathcal{L}(m, u, v) = \langle v, D_{tt} u \rangle_t$. -/
theorem hasGradientAt_fwiLagrangian_model (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) (u v : EuclideanSpace ℝ (X × T)) :
    HasGradientAt (fun m' ↦ fwiLagrangian Dtt L0 P bStar dStar m' u v)
      (timeInner v (Dtt.toEuclideanLin u)) m := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let g := timeInner v (Dtt.toEuclideanLin u)
  let c := (1 / 2 : ℝ) * ‖P.toEuclideanLin u - dStar‖ ^ 2 + ⟪v, L0.toEuclideanLin u - bStar⟫_ℝ
  have heq : (fun m' ↦ fwiLagrangian Dtt L0 P bStar dStar m' u v) =
      fun m' ↦ c + InnerProductSpace.toDual ℝ (EuclideanSpace ℝ X) g m' := by
    ext m'
    simp only [fwiLagrangian, waveMatrix_toEuclideanLin_apply, InnerProductSpace.toDual_apply_apply,
      g, c, ← inner_spaceMul_right]
    rw [add_sub_assoc, inner_add_right]; ring
  rw [heq]
  simpa only [zero_add] using (hasFDerivAt_const c m).fun_add
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ X) g).hasFDerivAt

/-- Partial `gradient` of `fwiLagrangian` with respect to the multiplier `v`. -/
@[simp] theorem gradient_fwiLagrangian_multiplier (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) (u v : EuclideanSpace ℝ (X × T)) :
    gradient (fun v' ↦ fwiLagrangian Dtt L0 P bStar dStar m u v') v =
      (waveMatrix Dtt L0 m).toEuclideanLin u - bStar :=
  (hasGradientAt_fwiLagrangian_multiplier Dtt L0 P bStar dStar m u v).gradient

/-- Partial `gradient` of `fwiLagrangian` with respect to the model `m`. -/
@[simp] theorem gradient_fwiLagrangian_model (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) (u v : EuclideanSpace ℝ (X × T)) :
    gradient (fun m' ↦ fwiLagrangian Dtt L0 P bStar dStar m' u v) m =
      timeInner v (Dtt.toEuclideanLin u) :=
  (hasGradientAt_fwiLagrangian_model Dtt L0 P bStar dStar m u v).gradient

/-- First-order Karush–Kuhn–Tucker (KKT) stationarity of `(m, u, v)` for `fwiLagrangian`, defined
by the vanishing of the partial Fréchet `gradient`s with respect to `v`, `u`, and `m`. -/
def IsFwiKKTPoint (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) (u v : EuclideanSpace ℝ (X × T)) : Prop :=
  gradient (fun v' ↦ fwiLagrangian Dtt L0 P bStar dStar m u v') v = 0 ∧
    gradient (fun u' ↦ fwiLagrangian Dtt L0 P bStar dStar m u' v) u = 0 ∧
    gradient (fun m' ↦ fwiLagrangian Dtt L0 P bStar dStar m' u v) m = 0

/-- Definitional unfolding of `IsFwiKKTPoint`. -/
theorem isFwiKKTPoint_def (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) (u v : EuclideanSpace ℝ (X × T)) :
    IsFwiKKTPoint Dtt L0 P bStar dStar m u v =
      (gradient (fun v' ↦ fwiLagrangian Dtt L0 P bStar dStar m u v') v = 0 ∧
        gradient (fun u' ↦ fwiLagrangian Dtt L0 P bStar dStar m u' v) u = 0 ∧
        gradient (fun m' ↦ fwiLagrangian Dtt L0 P bStar dStar m' u v) m = 0) := by rfl

/-- Gradient-vanishing equivalence for `IsFwiKKTPoint`. -/
@[simp, grind =] theorem isFwiKKTPoint_iff {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar : EuclideanSpace ℝ (X × T)} {dStar : EuclideanSpace ℝ D}
    {m : EuclideanSpace ℝ X} {u v : EuclideanSpace ℝ (X × T)} :
    IsFwiKKTPoint Dtt L0 P bStar dStar m u v ↔
      gradient (fun v' ↦ fwiLagrangian Dtt L0 P bStar dStar m u v') v = 0 ∧
        gradient (fun u' ↦ fwiLagrangian Dtt L0 P bStar dStar m u' v) u = 0 ∧
        gradient (fun m' ↦ fwiLagrangian Dtt L0 P bStar dStar m' u v) m = 0 := Iff.rfl

end ConstrainedLSAndLagrangian

section WavefieldGradientAndKKT

variable {X T D : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]
  [Fintype D] [DecidableEq D]

private lemma inner_toEuclideanLin_transpose_left {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (M : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) : ⟪y, M.toEuclideanLin x⟫_ℝ = ⟪Mᵀ.toEuclideanLin y, x⟫_ℝ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

/-- Exact Fréchet gradient of `fwiLagrangian` with respect to the wavefield `u`:
$\nabla_u \mathcal{L}(m, u, v) = P^\top (P u - d^*) + A(m)^\top v$. -/
theorem hasGradientAt_fwiLagrangian_wavefield (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) (u v : EuclideanSpace ℝ (X × T)) :
    HasGradientAt (fun u' ↦ fwiLagrangian Dtt L0 P bStar dStar m u' v)
      (Pᵀ.toEuclideanLin (P.toEuclideanLin u - dStar) +
        (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin v) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let LP : EuclideanSpace ℝ (X × T) →L[ℝ] EuclideanSpace ℝ D :=
    P.toEuclideanLin.toContinuousLinearMap
  let adjv := (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin v
  have h1 : HasFDerivAt (fun u' ↦ (1 / 2 : ℝ) * ‖P.toEuclideanLin u' - dStar‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (X × T))
        (Pᵀ.toEuclideanLin (P.toEuclideanLin u - dStar))) u := by
    have hnorm := ((hasStrictFDerivAt_norm_sq (LP u - dStar)).hasFDerivAt.comp u
      (LP.hasFDerivAt.sub_const dStar)).const_smul (1 / 2 : ℝ)
    refine hnorm.congr_fderiv ?_
    ext h
    simp only [smul_apply, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
      ← inner_toEuclideanLin_transpose_left]
    dsimp [LP]; ring
  have h2 : HasFDerivAt (fun u' ↦ ⟪v, (waveMatrix Dtt L0 m).toEuclideanLin u' - bStar⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (X × T)) adjv) u := by
    have heq : (fun u' ↦ ⟪v, (waveMatrix Dtt L0 m).toEuclideanLin u' - bStar⟫_ℝ) =
        fun u' ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (X × T)) adjv u' - ⟪v, bStar⟫_ℝ := by
      ext u'; rw [inner_sub_right, inner_toEuclideanLin_transpose_left]; rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (X × T)) adjv).hasFDerivAt.sub_const _
  simpa only [fwiLagrangian_def, map_add] using h1.fun_add h2

/-- Partial `gradient` of `fwiLagrangian` with respect to the wavefield `u`. -/
@[simp] theorem gradient_fwiLagrangian_wavefield (Dtt L0 : Matrix (X × T) (X × T) ℝ)
    (P : Matrix D (X × T) ℝ) (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) (u v : EuclideanSpace ℝ (X × T)) :
    gradient (fun u' ↦ fwiLagrangian Dtt L0 P bStar dStar m u' v) u =
      Pᵀ.toEuclideanLin (P.toEuclideanLin u - dStar) +
        (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin v :=
  (hasGradientAt_fwiLagrangian_wavefield Dtt L0 P bStar dStar m u v).gradient

/-- Explicit algebraic characterization of `IsFwiKKTPoint` as the coupled state, adjoint-state, and
zero-lag cross-correlation equations. -/
theorem isFwiKKTPoint_iff_eqs (Dtt L0 : Matrix (X × T) (X × T) ℝ) (P : Matrix D (X × T) ℝ)
    (bStar : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    (m : EuclideanSpace ℝ X) (u v : EuclideanSpace ℝ (X × T)) :
    IsFwiKKTPoint Dtt L0 P bStar dStar m u v ↔
      (waveMatrix Dtt L0 m).toEuclideanLin u = bStar ∧
        Pᵀ.toEuclideanLin (P.toEuclideanLin u - dStar) +
          (waveMatrix Dtt L0 m)ᵀ.toEuclideanLin v = 0 ∧
        timeInner v (Dtt.toEuclideanLin u) = 0 := by
  simp [sub_eq_zero]

end WavefieldGradientAndKKT

section KKTOfSolution

variable {X T D : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T] [Fintype D]

/-- Every exact solution `(mStar, uStar)` of the coupled FWI equations forms a KKT point of
`fwiLagrangian` together with the zero Lagrange multiplier `v = 0`. -/
theorem isFwiKKTPoint_zero_of_isFwiSolution {Dtt L0 : Matrix (X × T) (X × T) ℝ}
    {P : Matrix D (X × T) ℝ} {bStar : EuclideanSpace ℝ (X × T)} {dStar : EuclideanSpace ℝ D}
    {mStar : EuclideanSpace ℝ X} {uStar : EuclideanSpace ℝ (X × T)}
    (hsol : IsFwiSolution Dtt L0 P bStar dStar mStar uStar) :
    IsFwiKKTPoint Dtt L0 P bStar dStar mStar uStar 0 := by
  classical
  rw [isFwiKKTPoint_iff_eqs]; simp [hsol.1, hsol.2]

end KKTOfSolution

section ModelUpdate

variable {X T : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]

/-- Diagonally preconditioned FWI model update
$m^+(x) = m(x) - \alpha \frac{\langle v^+, D_{tt} u^+ \rangle_t(x)}
{\langle D_{tt} u^+, D_{tt} u^+ \rangle_t(x)}$. -/
noncomputable def fwiModelUpdate (Dtt : Matrix (X × T) (X × T) ℝ) (α : ℝ)
    (m : EuclideanSpace ℝ X) (uPlus vPlus : EuclideanSpace ℝ (X × T)) : EuclideanSpace ℝ X :=
  WithLp.toLp 2 fun x ↦
    m x - α * (timeInner vPlus (Dtt.toEuclideanLin uPlus) x /
      timeInner (Dtt.toEuclideanLin uPlus) (Dtt.toEuclideanLin uPlus) x)

/-- Definitional unfolding of `fwiModelUpdate`. -/
theorem fwiModelUpdate_def (Dtt : Matrix (X × T) (X × T) ℝ) (α : ℝ)
    (m : EuclideanSpace ℝ X) (uPlus vPlus : EuclideanSpace ℝ (X × T)) :
    fwiModelUpdate Dtt α m uPlus vPlus =
      WithLp.toLp 2 fun x ↦
        m x - α * (timeInner vPlus (Dtt.toEuclideanLin uPlus) x /
          timeInner (Dtt.toEuclideanLin uPlus) (Dtt.toEuclideanLin uPlus) x) := by rfl

/-- Spatial coordinate formula for `fwiModelUpdate`. -/
@[simp, grind =] theorem fwiModelUpdate_apply (Dtt : Matrix (X × T) (X × T) ℝ) (α : ℝ)
    (m : EuclideanSpace ℝ X) (uPlus vPlus : EuclideanSpace ℝ (X × T)) (x : X) :
    fwiModelUpdate Dtt α m uPlus vPlus x =
      m x - α * (timeInner vPlus (Dtt.toEuclideanLin uPlus) x /
        timeInner (Dtt.toEuclideanLin uPlus) (Dtt.toEuclideanLin uPlus) x) := by rfl

/-- Zero step length leaves the model unchanged. -/
@[simp, grind =] theorem fwiModelUpdate_zero_step (Dtt : Matrix (X × T) (X × T) ℝ)
    (m : EuclideanSpace ℝ X) (uPlus vPlus : EuclideanSpace ℝ (X × T)) :
    fwiModelUpdate Dtt 0 m uPlus vPlus = m := by ext x; simp

/-- Zero Lagrange multiplier leaves the model unchanged. -/
@[simp, grind =] theorem fwiModelUpdate_zero_multiplier (Dtt : Matrix (X × T) (X × T) ℝ) (α : ℝ)
    (m : EuclideanSpace ℝ X) (uPlus : EuclideanSpace ℝ (X × T)) :
    fwiModelUpdate Dtt α m uPlus 0 = m := by ext x; simp

/-- Scaling the multiplier by `c` in `fwiModelUpdate` scales the step length `α` by `c`. -/
theorem fwiModelUpdate_smul_multiplier (Dtt : Matrix (X × T) (X × T) ℝ) (α c : ℝ)
    (m : EuclideanSpace ℝ X) (uPlus vPlus : EuclideanSpace ℝ (X × T)) :
    fwiModelUpdate Dtt α m uPlus (c • vPlus) = fwiModelUpdate Dtt (α * c) m uPlus vPlus := by
  ext x; simp only [fwiModelUpdate_apply, timeInner_smul_left, PiLp.smul_apply, smul_eq_mul]; ring

/-- **Born secondary-source model recovery**: under strictly positive temporal illumination energy
$\langle D_{tt} u^+, D_{tt} u^+ \rangle_t(x) > 0$ at every `x`, a scattering-source multiplier
$v^+ = -\delta m \circ (D_{tt} u^+)$ yields $m^+ = m + \alpha\,\delta m$. -/
theorem fwiModelUpdate_neg_spaceMul (Dtt : Matrix (X × T) (X × T) ℝ) (α : ℝ)
    (m δm : EuclideanSpace ℝ X) (uPlus : EuclideanSpace ℝ (X × T))
    (hpos : ∀ x : X, 0 < timeInner (Dtt.toEuclideanLin uPlus) (Dtt.toEuclideanLin uPlus) x) :
    fwiModelUpdate Dtt α m uPlus (-spaceMul δm (Dtt.toEuclideanLin uPlus)) = m + α • δm := by
  ext x
  have hne : timeInner (Dtt.toEuclideanLin uPlus) (Dtt.toEuclideanLin uPlus) x ≠ 0 := (hpos x).ne'
  simp only [fwiModelUpdate_apply, timeInner_neg_left, PiLp.neg_apply, timeInner_spaceMul_left,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [neg_div, mul_div_cancel_right₀ (δm x) hne]; ring

/-- Unit-step specialization ($\alpha = 1$) of `fwiModelUpdate_neg_spaceMul`. -/
theorem fwiModelUpdate_one_neg_spaceMul (Dtt : Matrix (X × T) (X × T) ℝ)
    (m δm : EuclideanSpace ℝ X) (uPlus : EuclideanSpace ℝ (X × T))
    (hpos : ∀ x : X, 0 < timeInner (Dtt.toEuclideanLin uPlus) (Dtt.toEuclideanLin uPlus) x) :
    fwiModelUpdate Dtt 1 m uPlus (-spaceMul δm (Dtt.toEuclideanLin uPlus)) = m + δm := by
  rw [fwiModelUpdate_neg_spaceMul Dtt 1 m δm uPlus hpos, one_smul]

end ModelUpdate

/-! ### 4. Regularized Normal / Schur Matrices and Guttman Push-Through -/

section WaveNormalBasic

variable {X T D : Type*} [Fintype X] [Fintype T] [Fintype D]

/-- Penalty-augmented wavefield normal matrix $P^\top P + \mu\,A^\top A$ on $X \times T$. -/
noncomputable def waveNormalMatrix (P : Matrix D (X × T) ℝ) (A : Matrix (X × T) (X × T) ℝ)
    (μ : ℝ) : Matrix (X × T) (X × T) ℝ := Pᵀ * P + μ • (Aᵀ * A)

/-- Definitional unfolding of `waveNormalMatrix`. -/
theorem waveNormalMatrix_def (P : Matrix D (X × T) ℝ) (A : Matrix (X × T) (X × T) ℝ) (μ : ℝ) :
    waveNormalMatrix P A μ = Pᵀ * P + μ • (Aᵀ * A) := by rfl

/-- Entry formula for `waveNormalMatrix`. -/
@[simp, grind =] theorem waveNormalMatrix_apply (P : Matrix D (X × T) ℝ)
    (A : Matrix (X × T) (X × T) ℝ) (μ : ℝ) (i j : X × T) :
    waveNormalMatrix P A μ i j = (Pᵀ * P) i j + μ * (Aᵀ * A) i j := by rfl

/-- `waveNormalMatrix P A μ` is symmetric for every `μ : ℝ`. -/
theorem isSymm_waveNormalMatrix (P : Matrix D (X × T) ℝ) (A : Matrix (X × T) (X × T) ℝ) (μ : ℝ) :
    (waveNormalMatrix P A μ).IsSymm := by
  rw [Matrix.IsSymm, waveNormalMatrix_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
    Matrix.transpose_transpose]

end WaveNormalBasic

section WaveNormalAndDualSchurPosDef

variable {X T D : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T] [Fintype D]

/-- Space–time dual Schur matrix $I + \mu^{-1} A^{-\top} P^\top P A^{-1}$ on $X \times T$. -/
noncomputable def waveDualSchur (P : Matrix D (X × T) ℝ) (A : Matrix (X × T) (X × T) ℝ)
    (μ : ℝ) : Matrix (X × T) (X × T) ℝ := 1 + μ⁻¹ • (A⁻¹ᵀ * Pᵀ * P * A⁻¹)

/-- Definitional unfolding of `waveDualSchur`. -/
theorem waveDualSchur_def (P : Matrix D (X × T) ℝ) (A : Matrix (X × T) (X × T) ℝ) (μ : ℝ) :
    waveDualSchur P A μ = 1 + μ⁻¹ • (A⁻¹ᵀ * Pᵀ * P * A⁻¹) := by rfl

/-- Entry formula for `waveDualSchur`. -/
@[simp, grind =] theorem waveDualSchur_apply (P : Matrix D (X × T) ℝ)
    (A : Matrix (X × T) (X × T) ℝ) (μ : ℝ) (i j : X × T) :
    waveDualSchur P A μ i j =
      (1 : Matrix (X × T) (X × T) ℝ) i j + μ⁻¹ * (A⁻¹ᵀ * Pᵀ * P * A⁻¹) i j := by rfl

/-- `waveDualSchur P A μ` is symmetric for every `μ : ℝ`. -/
theorem isSymm_waveDualSchur (P : Matrix D (X × T) ℝ) (A : Matrix (X × T) (X × T) ℝ) (μ : ℝ) :
    (waveDualSchur P A μ).IsSymm := by
  rw [Matrix.IsSymm, waveDualSchur_def, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_smul]
  simp [Matrix.mul_assoc]

/-- For `0 < μ` and nonsingular `A`, `waveNormalMatrix P A μ` is symmetric positive definite. -/
theorem posDef_waveNormalMatrix (P : Matrix D (X × T) ℝ) {A : Matrix (X × T) (X × T) ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hA : IsUnit A) : (waveNormalMatrix P A μ).PosDef := by
  have hP : (Pᵀ * P).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self P
  have hA_pd : (Aᵀ * A).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self A (Matrix.mulVec_injective_of_isUnit hA)
  exact Matrix.PosDef.posSemidef_add hP (hA_pd.smul hμ)

/-- For `0 < μ` and nonsingular `A`, `waveNormalMatrix P A μ` is invertible (`IsUnit`). -/
theorem isUnit_waveNormalMatrix (P : Matrix D (X × T) ℝ) {A : Matrix (X × T) (X × T) ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hA : IsUnit A) : IsUnit (waveNormalMatrix P A μ) :=
  (posDef_waveNormalMatrix P hμ hA).isUnit

/-- For `0 < μ`, `waveDualSchur P A μ` is symmetric positive definite. -/
theorem posDef_waveDualSchur (P : Matrix D (X × T) ℝ) (A : Matrix (X × T) (X × T) ℝ) {μ : ℝ}
    (hμ : 0 < μ) : (waveDualSchur P A μ).PosDef := by
  have hfac : A⁻¹ᵀ * Pᵀ * P * A⁻¹ = (P * A⁻¹)ᴴ * (P * A⁻¹) := by
    simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
  rw [waveDualSchur_def, hfac]
  exact Matrix.PosDef.one.add_posSemidef
    ((Matrix.posSemidef_conjTranspose_mul_self (P * A⁻¹)).smul (inv_pos.mpr hμ).le)

/-- For `0 < μ`, `waveDualSchur P A μ` is invertible (`IsUnit`). -/
theorem isUnit_waveDualSchur (P : Matrix D (X × T) ℝ) (A : Matrix (X × T) (X × T) ℝ) {μ : ℝ}
    (hμ : 0 < μ) : IsUnit (waveDualSchur P A μ) :=
  (posDef_waveDualSchur P A hμ).isUnit

end WaveNormalAndDualSchurPosDef

section DataSchurBasic

variable {X T D : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T] [DecidableEq D]

/-- Data-space Schur complement matrix $I_D + \mu^{-1} P A^{-1} A^{-\top} P^\top$ on $D \times D$.
-/
noncomputable def dataSchurMatrix (P : Matrix D (X × T) ℝ) (A : Matrix (X × T) (X × T) ℝ)
    (μ : ℝ) : Matrix D D ℝ := 1 + μ⁻¹ • (P * A⁻¹ * A⁻¹ᵀ * Pᵀ)

/-- Definitional unfolding of `dataSchurMatrix`. -/
theorem dataSchurMatrix_def (P : Matrix D (X × T) ℝ) (A : Matrix (X × T) (X × T) ℝ) (μ : ℝ) :
    dataSchurMatrix P A μ = 1 + μ⁻¹ • (P * A⁻¹ * A⁻¹ᵀ * Pᵀ) := by rfl

/-- Entry formula for `dataSchurMatrix`. -/
@[simp, grind =] theorem dataSchurMatrix_apply (P : Matrix D (X × T) ℝ)
    (A : Matrix (X × T) (X × T) ℝ) (μ : ℝ) (i j : D) :
    dataSchurMatrix P A μ i j =
      (1 : Matrix D D ℝ) i j + μ⁻¹ * (P * A⁻¹ * A⁻¹ᵀ * Pᵀ) i j := by rfl

/-- Damped data-space Gram matrix $\mu I_D + P A^{-1} A^{-\top} P^\top$. -/
noncomputable def dampedDataMatrix (P : Matrix D (X × T) ℝ) (A : Matrix (X × T) (X × T) ℝ)
    (μ : ℝ) : Matrix D D ℝ := μ • 1 + P * A⁻¹ * A⁻¹ᵀ * Pᵀ

/-- Definitional unfolding of `dampedDataMatrix`. -/
theorem dampedDataMatrix_def (P : Matrix D (X × T) ℝ) (A : Matrix (X × T) (X × T) ℝ) (μ : ℝ) :
    dampedDataMatrix P A μ = μ • 1 + P * A⁻¹ * A⁻¹ᵀ * Pᵀ := by rfl

/-- Entry formula for `dampedDataMatrix`. -/
@[simp, grind =] theorem dampedDataMatrix_apply (P : Matrix D (X × T) ℝ)
    (A : Matrix (X × T) (X × T) ℝ) (μ : ℝ) (i j : D) :
    dampedDataMatrix P A μ i j =
      μ * (1 : Matrix D D ℝ) i j + (P * A⁻¹ * A⁻¹ᵀ * Pᵀ) i j := by rfl

/-- For `μ ≠ 0`, `μ • dataSchurMatrix P A μ = dampedDataMatrix P A μ`. -/
theorem smul_dataSchurMatrix_eq_dampedDataMatrix (P : Matrix D (X × T) ℝ)
    (A : Matrix (X × T) (X × T) ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    μ • dataSchurMatrix P A μ = dampedDataMatrix P A μ := by
  rw [dataSchurMatrix_def, dampedDataMatrix_def, smul_add, smul_smul, mul_inv_cancel₀ hμ, one_smul]

/-- `dataSchurMatrix P A μ` is symmetric for every `μ : ℝ`. -/
theorem isSymm_dataSchurMatrix (P : Matrix D (X × T) ℝ) (A : Matrix (X × T) (X × T) ℝ) (μ : ℝ) :
    (dataSchurMatrix P A μ).IsSymm := by
  rw [Matrix.IsSymm, dataSchurMatrix_def, Matrix.transpose_add, Matrix.transpose_one,
    Matrix.transpose_smul]
  simp [Matrix.mul_assoc]

/-- `dampedDataMatrix P A μ` is symmetric for every `μ : ℝ`. -/
theorem isSymm_dampedDataMatrix (P : Matrix D (X × T) ℝ) (A : Matrix (X × T) (X × T) ℝ) (μ : ℝ) :
    (dampedDataMatrix P A μ).IsSymm := by
  rw [Matrix.IsSymm, dampedDataMatrix_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one]
  simp [Matrix.mul_assoc]

/-- For `0 < μ`, `dataSchurMatrix P A μ` is symmetric positive definite. -/
theorem posDef_dataSchurMatrix [Finite D] (P : Matrix D (X × T) ℝ)
    (A : Matrix (X × T) (X × T) ℝ) {μ : ℝ} (hμ : 0 < μ) : (dataSchurMatrix P A μ).PosDef := by
  have hfac : P * A⁻¹ * A⁻¹ᵀ * Pᵀ = (P * A⁻¹) * (P * A⁻¹)ᴴ := by
    simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
  rw [dataSchurMatrix_def, hfac]
  exact Matrix.PosDef.one.add_posSemidef
    ((Matrix.posSemidef_self_mul_conjTranspose (P * A⁻¹)).smul (inv_pos.mpr hμ).le)

/-- For `0 < μ`, `dampedDataMatrix P A μ` is symmetric positive definite. -/
theorem posDef_dampedDataMatrix [Finite D] (P : Matrix D (X × T) ℝ)
    (A : Matrix (X × T) (X × T) ℝ) {μ : ℝ} (hμ : 0 < μ) : (dampedDataMatrix P A μ).PosDef := by
  rw [← smul_dataSchurMatrix_eq_dampedDataMatrix P A hμ.ne']
  exact (posDef_dataSchurMatrix P A hμ).smul hμ

end DataSchurBasic

section DataSchurAndPushThrough

variable {X T D : Type*} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]
  [Fintype D] [DecidableEq D]

/-- For `0 < μ`, `dataSchurMatrix P A μ` is invertible (`IsUnit`). -/
theorem isUnit_dataSchurMatrix (P : Matrix D (X × T) ℝ) (A : Matrix (X × T) (X × T) ℝ) {μ : ℝ}
    (hμ : 0 < μ) : IsUnit (dataSchurMatrix P A μ) :=
  (posDef_dataSchurMatrix P A hμ).isUnit

/-- For `0 < μ`, `dampedDataMatrix P A μ` is invertible (`IsUnit`). -/
theorem isUnit_dampedDataMatrix (P : Matrix D (X × T) ℝ) (A : Matrix (X × T) (X × T) ℝ) {μ : ℝ}
    (hμ : 0 < μ) : IsUnit (dampedDataMatrix P A μ) :=
  (posDef_dampedDataMatrix P A hμ).isUnit

/-- Inverse scaling relation `(dataSchurMatrix P A μ)⁻¹ = μ • (dampedDataMatrix P A μ)⁻¹` for
`0 < μ`. -/
theorem dataSchurMatrix_inv_eq_smul_dampedDataMatrix_inv (P : Matrix D (X × T) ℝ)
    (A : Matrix (X × T) (X × T) ℝ) {μ : ℝ} (hμ : 0 < μ) :
    (dataSchurMatrix P A μ)⁻¹ = μ • (dampedDataMatrix P A μ)⁻¹ := by
  have hdet : IsUnit (dampedDataMatrix P A μ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_dampedDataMatrix P A hμ)
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, ← Matrix.smul_mul, smul_dataSchurMatrix_eq_dampedDataMatrix P A hμ.ne',
    Matrix.mul_nonsing_inv _ hdet]

/-- **Guttman push-through identity**: for `0 < μ`,
$(I + \mu^{-1} A^{-\top} P^\top P A^{-1})^{-1} A^{-\top} P^\top =
  A^{-\top} P^\top (I + \mu^{-1} P A^{-1} A^{-\top} P^\top)^{-1}$. -/
theorem waveDualSchur_inv_mul_eq_dataSchurMatrix_inv (P : Matrix D (X × T) ℝ)
    (A : Matrix (X × T) (X × T) ℝ) {μ : ℝ} (hμ : 0 < μ) :
    (waveDualSchur P A μ)⁻¹ * (A⁻¹ᵀ * Pᵀ) = A⁻¹ᵀ * Pᵀ * (dataSchurMatrix P A μ)⁻¹ := by
  have hdetW : IsUnit (waveDualSchur P A μ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_waveDualSchur P A hμ)
  have hdetD : IsUnit (dataSchurMatrix P A μ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_dataSchurMatrix P A hμ)
  have hinter : waveDualSchur P A μ * (A⁻¹ᵀ * Pᵀ) = (A⁻¹ᵀ * Pᵀ) * dataSchurMatrix P A μ := by
    simp [waveDualSchur_def, dataSchurMatrix_def, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_assoc]
  calc (waveDualSchur P A μ)⁻¹ * (A⁻¹ᵀ * Pᵀ)
      = (waveDualSchur P A μ)⁻¹ * ((A⁻¹ᵀ * Pᵀ) * dataSchurMatrix P A μ) *
          (dataSchurMatrix P A μ)⁻¹ := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetD, Matrix.mul_one]
    _ = (waveDualSchur P A μ)⁻¹ * (waveDualSchur P A μ * (A⁻¹ᵀ * Pᵀ)) *
          (dataSchurMatrix P A μ)⁻¹ := by rw [hinter]
    _ = A⁻¹ᵀ * Pᵀ * (dataSchurMatrix P A μ)⁻¹ := by
          rw [← Matrix.mul_assoc (waveDualSchur P A μ)⁻¹, Matrix.nonsing_inv_mul _ hdetW,
            Matrix.one_mul]

private lemma adjoint_residual_eq_waveNormalMatrix_sub (P : Matrix D (X × T) ℝ)
    (A : Matrix (X × T) (X × T) ℝ) (μ : ℝ) (u bExt : EuclideanSpace ℝ (X × T))
    (dStar : EuclideanSpace ℝ D) :
    Pᵀ.toEuclideanLin (P.toEuclideanLin u - dStar) +
        Aᵀ.toEuclideanLin (μ • (A.toEuclideanLin u - bExt)) =
      (waveNormalMatrix P A μ).toEuclideanLin u -
        (Pᵀ.toEuclideanLin dStar + μ • Aᵀ.toEuclideanLin bExt) := by
  simp only [waveNormalMatrix_def, map_add, map_smul, map_sub, LinearMap.add_apply,
    LinearMap.smul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    smul_sub]
  abel

/-- **Unified primal–dual Schur solution theorem**: for `0 < μ`, `IsUnit A`, any extended source
`bExt`, and data `dStar`, the primal normal-equation wavefield `uPlus` and multiplier increment
`vDiff = μ • (A uPlus - bExt)` satisfy the adjoint-state equation, both Guttman dual Schur
formulas, and the forward source-extension wavefield formula. -/
theorem schur_waveNormalMatrix_solution (P : Matrix D (X × T) ℝ) {A : Matrix (X × T) (X × T) ℝ}
    {μ : ℝ} (hμ : 0 < μ) (hA : IsUnit A)
    (bExt : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D) :
    let uPlus := (waveNormalMatrix P A μ)⁻¹.toEuclideanLin
      (Pᵀ.toEuclideanLin dStar + μ • Aᵀ.toEuclideanLin bExt)
    let vDiff := μ • (A.toEuclideanLin uPlus - bExt)
    Pᵀ.toEuclideanLin (P.toEuclideanLin uPlus - dStar) + Aᵀ.toEuclideanLin vDiff = 0 ∧
      vDiff = ((waveDualSchur P A μ)⁻¹ * A⁻¹ᵀ * Pᵀ).toEuclideanLin
        (dStar - (P * A⁻¹).toEuclideanLin bExt) ∧
      vDiff = (A⁻¹ᵀ * Pᵀ * (dataSchurMatrix P A μ)⁻¹).toEuclideanLin
        (dStar - (P * A⁻¹).toEuclideanLin bExt) ∧
      uPlus = A⁻¹.toEuclideanLin (bExt + μ⁻¹ • vDiff) := by
  intro uPlus vDiff
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have hdetAT : IsUnit Aᵀ.det := by simpa only [Matrix.det_transpose] using hdetA
  have hdetN : IsUnit (waveNormalMatrix P A μ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_waveNormalMatrix P hμ hA)
  have hdetW : IsUnit (waveDualSchur P A μ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_waveDualSchur P A hμ)
  have hNu : (waveNormalMatrix P A μ).toEuclideanLin uPlus =
      Pᵀ.toEuclideanLin dStar + μ • Aᵀ.toEuclideanLin bExt := by
    dsimp [uPlus]
    rw [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_nonsing_inv _ hdetN, Matrix.toLpLin_one, LinearMap.id_apply]
  have h1 : Pᵀ.toEuclideanLin (P.toEuclideanLin uPlus - dStar) + Aᵀ.toEuclideanLin vDiff = 0 := by
    dsimp [vDiff]; rw [adjoint_residual_eq_waveNormalMatrix_sub, hNu, sub_self]
  have h4 : uPlus = A⁻¹.toEuclideanLin (bExt + μ⁻¹ • vDiff) := by
    have hbv : bExt + μ⁻¹ • vDiff = A.toEuclideanLin uPlus := by
      dsimp [vDiff]; rw [smul_smul, inv_mul_cancel₀ hμ.ne', one_smul, add_sub_cancel]
    rw [hbv, Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.nonsing_inv_mul _ hdetA, Matrix.toLpLin_one, LinearMap.id_apply]
  have h2 : vDiff = ((waveDualSchur P A μ)⁻¹ * A⁻¹ᵀ * Pᵀ).toEuclideanLin
      (dStar - (P * A⁻¹).toEuclideanLin bExt) := by
    have hATv : Aᵀ.toEuclideanLin vDiff = Pᵀ.toEuclideanLin (dStar - P.toEuclideanLin uPlus) := by
      rw [eq_neg_of_add_eq_zero_right h1, ← map_neg, neg_sub]
    have hv_eq : vDiff = (A⁻¹ᵀ * Pᵀ).toEuclideanLin (dStar - P.toEuclideanLin uPlus) := by
      have hinvT : (Aᵀ)⁻¹ = A⁻¹ᵀ := (Matrix.transpose_nonsing_inv A).symm
      calc vDiff
          = (Aᵀ)⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin vDiff) := by
              rw [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
                Matrix.nonsing_inv_mul _ hdetAT, Matrix.toLpLin_one, LinearMap.id_apply]
        _ = (A⁻¹ᵀ * Pᵀ).toEuclideanLin (dStar - P.toEuclideanLin uPlus) := by
              rw [hATv, hinvT, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    have hPu : P.toEuclideanLin uPlus =
        (P * A⁻¹).toEuclideanLin bExt + μ⁻¹ • (P * A⁻¹).toEuclideanLin vDiff := by
      conv_lhs => rw [h4]
      rw [map_add, map_smul]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    have hW : (waveDualSchur P A μ).toEuclideanLin vDiff =
        (A⁻¹ᵀ * Pᵀ).toEuclideanLin (dStar - (P * A⁻¹).toEuclideanLin bExt) := by
      have hsub : dStar - P.toEuclideanLin uPlus =
          (dStar - (P * A⁻¹).toEuclideanLin bExt) - μ⁻¹ • (P * A⁻¹).toEuclideanLin vDiff := by
        rw [hPu, sub_add_eq_sub_sub]
      have hv_split : vDiff =
          (A⁻¹ᵀ * Pᵀ).toEuclideanLin (dStar - (P * A⁻¹).toEuclideanLin bExt) -
            μ⁻¹ • (A⁻¹ᵀ * Pᵀ * P * A⁻¹).toEuclideanLin vDiff := by
        conv_lhs => rw [hv_eq]
        rw [hsub, map_sub, map_smul]
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.mul_assoc]
      simp only [waveDualSchur_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
      exact eq_sub_iff_add_eq.mp hv_split
    calc vDiff
        = (waveDualSchur P A μ)⁻¹.toEuclideanLin ((waveDualSchur P A μ).toEuclideanLin vDiff) := by
            rw [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
              Matrix.nonsing_inv_mul _ hdetW, Matrix.toLpLin_one, LinearMap.id_apply]
      _ = ((waveDualSchur P A μ)⁻¹ * A⁻¹ᵀ * Pᵀ).toEuclideanLin
            (dStar - (P * A⁻¹).toEuclideanLin bExt) := by
            rw [hW]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.mul_assoc]
  have h3 : vDiff = (A⁻¹ᵀ * Pᵀ * (dataSchurMatrix P A μ)⁻¹).toEuclideanLin
      (dStar - (P * A⁻¹).toEuclideanLin bExt) := by
    rw [h2, Matrix.mul_assoc, waveDualSchur_inv_mul_eq_dataSchurMatrix_inv P A hμ]
  exact ⟨h1, h2, h3, h4⟩

/-- **Uniqueness of the primal–dual regularized saddle-point solution**: for `0 < μ` and `IsUnit A`,
any pair `(u, v)` satisfying $A u - \mu^{-1} v = b_{\mathrm{ext}}$ and
$P^\top(P u - d^*) + A^\top v = 0$ coincides with `(uPlus, vDiff)`. -/
theorem schur_waveNormalMatrix_unique (P : Matrix D (X × T) ℝ) {A : Matrix (X × T) (X × T) ℝ}
    {μ : ℝ} (hμ : 0 < μ) (hA : IsUnit A)
    (bExt : EuclideanSpace ℝ (X × T)) (dStar : EuclideanSpace ℝ D)
    {u v : EuclideanSpace ℝ (X × T)}
    (hu : A.toEuclideanLin u - μ⁻¹ • v = bExt)
    (hv : Pᵀ.toEuclideanLin (P.toEuclideanLin u - dStar) + Aᵀ.toEuclideanLin v = 0) :
    let uPlus := (waveNormalMatrix P A μ)⁻¹.toEuclideanLin
      (Pᵀ.toEuclideanLin dStar + μ • Aᵀ.toEuclideanLin bExt)
    u = uPlus ∧ v = μ • (A.toEuclideanLin uPlus - bExt) := by
  intro uPlus
  have hdetN : IsUnit (waveNormalMatrix P A μ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_waveNormalMatrix P hμ hA)
  have hv_eq : v = μ • (A.toEuclideanLin u - bExt) := by
    have hsub : A.toEuclideanLin u - bExt = μ⁻¹ • v :=
      sub_eq_of_eq_add' (by simpa [add_comm] using eq_add_of_sub_eq hu)
    rw [hsub, smul_smul, mul_inv_cancel₀ hμ.ne', one_smul]
  have hNu : (waveNormalMatrix P A μ).toEuclideanLin u =
      Pᵀ.toEuclideanLin dStar + μ • Aᵀ.toEuclideanLin bExt := by
    have hv' := hv
    rw [hv_eq, adjoint_residual_eq_waveNormalMatrix_sub] at hv'
    exact sub_eq_zero.mp hv'
  have hu_eq : u = uPlus := by
    dsimp [uPlus]
    rw [← hNu, Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.nonsing_inv_mul _ hdetN, Matrix.toLpLin_one, LinearMap.id_apply]
  exact ⟨hu_eq, by rw [hv_eq, hu_eq]⟩

end DataSchurAndPushThrough

/-! ### 5. Concrete Causal 1D Acoustic Wave Benchmark -/

section CausalBenchmark

/-- Lower-triangular backward second-order finite-difference temporal derivative matrix
$D_{t,2} \in \mathbb{R}^{N_t \times N_t}$ with stencil $(1, -2, 1) / dt^2$. -/
noncomputable def causalSecondDiff (N_t : ℕ) (dt : ℝ) : Matrix (Fin N_t) (Fin N_t) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then 1 / dt ^ 2
    else if i.1 = j.1 + 1 then -2 / dt ^ 2
    else if i.1 = j.1 + 2 then 1 / dt ^ 2 else 0

/-- Definitional unfolding of `causalSecondDiff`. -/
theorem causalSecondDiff_def (N_t : ℕ) (dt : ℝ) :
    causalSecondDiff N_t dt = Matrix.of fun i j ↦
      if i.1 = j.1 then 1 / dt ^ 2
      else if i.1 = j.1 + 1 then -2 / dt ^ 2
      else if i.1 = j.1 + 2 then 1 / dt ^ 2 else 0 := by rfl

/-- Entry formula for `causalSecondDiff`. -/
@[simp, grind =] theorem causalSecondDiff_apply (N_t : ℕ) (dt : ℝ) (i j : Fin N_t) :
    causalSecondDiff N_t dt i j =
      if i.1 = j.1 then 1 / dt ^ 2
      else if i.1 = j.1 + 1 then -2 / dt ^ 2
      else if i.1 = j.1 + 2 then 1 / dt ^ 2 else 0 := by rfl

/-- Concrete causal 1D discretized acoustic wave matrix on `Fin N_x × Fin N_t` combining
`causalSecondDiff N_t dt` in time with `Matrix.dirichletLaplacian1D N_x dx` in space. -/
noncomputable def causalWaveMatrix (N_x N_t : ℕ) (dx dt : ℝ) (m : EuclideanSpace ℝ (Fin N_x)) :
    Matrix (Fin N_x × Fin N_t) (Fin N_x × Fin N_t) ℝ :=
  acousticWaveMatrix (causalSecondDiff N_t dt) (Matrix.dirichletLaplacian1D N_x dx) m

/-- Definitional unfolding of `causalWaveMatrix`. -/
theorem causalWaveMatrix_def (N_x N_t : ℕ) (dx dt : ℝ) (m : EuclideanSpace ℝ (Fin N_x)) :
    causalWaveMatrix N_x N_t dx dt m =
      acousticWaveMatrix (causalSecondDiff N_t dt) (Matrix.dirichletLaplacian1D N_x dx) m := by rfl

/-- Entry formula for `causalWaveMatrix`. -/
@[simp, grind =] theorem causalWaveMatrix_apply (N_x N_t : ℕ) (dx dt : ℝ)
    (m : EuclideanSpace ℝ (Fin N_x)) (xt yz : Fin N_x × Fin N_t) :
    causalWaveMatrix N_x N_t dx dt m xt yz =
      m xt.1 * (if xt.1 = yz.1 then causalSecondDiff N_t dt xt.2 yz.2 else 0) +
        (if xt.2 = yz.2 then Matrix.dirichletLaplacian1D N_x dx xt.1 yz.1 else 0) := by
  simp [causalWaveMatrix]

/-- **Unconditional invertibility of the causal 1D acoustic wave matrix**: for every `N_x`, `N_t`,
`0 < dx`, `0 < dt`, and `∀ x, 0 ≤ m x`, `causalWaveMatrix N_x N_t dx dt m` is invertible. -/
theorem isUnit_causalWaveMatrix (N_x N_t : ℕ) {dx dt : ℝ} (hdx : 0 < dx) (hdt : 0 < dt)
    {m : EuclideanSpace ℝ (Fin N_x)} (hm : ∀ x : Fin N_x, 0 ≤ m x) :
    IsUnit (causalWaveMatrix N_x N_t dx dt m) := by
  let S : Matrix (Fin N_x) (Fin N_x) ℝ :=
    (1 / dt ^ 2) • Matrix.diagonal (fun x ↦ m x) + Matrix.dirichletLaplacian1D N_x dx
  have hS : S.PosDef :=
    Matrix.PosDef.posSemidef_add ((Matrix.PosSemidef.diagonal hm).smul (by positivity))
      (Matrix.posDef_dirichletLaplacian1D N_x hdx.ne')
  have hdetS : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit
  let D : Matrix (Fin N_x × Fin N_t) (Fin N_x × Fin N_t) ℝ := acousticSpaceLap S (Fin N_t)
  let Dinv : Matrix (Fin N_x × Fin N_t) (Fin N_x × Fin N_t) ℝ := acousticSpaceLap S⁻¹ (Fin N_t)
  have hDDinv : D * Dinv = 1 := by
    dsimp [D, Dinv, acousticSpaceLap]
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv _ hdetS, Matrix.mul_one,
      Matrix.one_kronecker_one]
  have hDinvD : Dinv * D = 1 := by
    dsimp [D, Dinv, acousticSpaceLap]
    rw [← Matrix.mul_kronecker_mul, Matrix.nonsing_inv_mul _ hdetS, Matrix.mul_one,
      Matrix.one_kronecker_one]
  have hUnitD : IsUnit D := ⟨⟨D, Dinv, hDDinv, hDinvD⟩, rfl⟩
  let N : Matrix (Fin N_x × Fin N_t) (Fin N_x × Fin N_t) ℝ :=
    causalWaveMatrix N_x N_t dx dt m - D
  have hN_strict : ∀ xt yz : Fin N_x × Fin N_t, N xt yz ≠ 0 → yz.2.1 + 1 ≤ xt.2.1 := by
    intro xt yz hne
    by_contra hnot
    apply hne
    have hle : xt.2.1 ≤ yz.2.1 := by omega
    dsimp only [N]
    rw [Matrix.sub_apply, sub_eq_zero]
    by_cases ht : xt.2 = yz.2
    · by_cases hx : xt.1 = yz.1 <;>
        simp [D, S, causalWaveMatrix_apply, ht, hx, mul_comm]
    · have hlt : xt.2.1 < yz.2.1 := lt_of_le_of_ne hle (fun hv ↦ ht (Fin.ext hv))
      have hc : causalSecondDiff N_t dt xt.2 yz.2 = 0 := by
        rw [causalSecondDiff_apply]
        split_ifs <;> first | rfl | omega
      simp [D, causalWaveMatrix_apply, -causalSecondDiff_apply, ht, hc]
  let K : Matrix (Fin N_x × Fin N_t) (Fin N_x × Fin N_t) ℝ := Dinv * N
  have hK_strict : ∀ xt yz : Fin N_x × Fin N_t, K xt yz ≠ 0 → yz.2.1 + 1 ≤ xt.2.1 := by
    intro xt yz hne
    dsimp only [K] at hne
    rw [Matrix.mul_apply] at hne
    obtain ⟨uv, _, huv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hD_ne : Dinv xt uv ≠ 0 := left_ne_zero_of_mul huv
    have ht : xt.2 = uv.2 := by
      by_contra hne_t
      exact hD_ne (by simp [Dinv, hne_t])
    have huv_le := hN_strict uv yz (right_ne_zero_of_mul huv)
    omega
  have hK_pow : ∀ (k : ℕ) (xt yz : Fin N_x × Fin N_t),
      (K ^ k) xt yz ≠ 0 → yz.2.1 + k ≤ xt.2.1 := by
    intro k
    induction k with
    | zero =>
      intro xt yz hne
      rw [pow_zero] at hne
      by_cases h : xt = yz
      · subst h; omega
      · exact (hne (Matrix.one_apply_ne h)).elim
    | succ k ih =>
      intro xt yz hne
      rw [pow_succ, Matrix.mul_apply] at hne
      obtain ⟨uv, _, huv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have h1 := ih xt uv (left_ne_zero_of_mul huv)
      have h2 := hK_strict uv yz (right_ne_zero_of_mul huv)
      omega
  have hK_nil : (-K) ^ N_t = 0 := by
    have hKN : K ^ N_t = 0 := by
      ext xt yz; by_contra hne
      have hle := hK_pow N_t xt yz hne
      have hlt := xt.2.isLt
      omega
    rw [neg_pow, hKN, mul_zero]
  let Ssum := ∑ j ∈ Finset.range N_t, (-K) ^ j
  have h1K : 1 - (-K) = 1 + K := sub_neg_eq_add 1 K
  have hR : (1 + K) * Ssum = 1 := by rw [← h1K, mul_neg_geom_sum, hK_nil, sub_zero]
  have hL : Ssum * (1 + K) = 1 := by
    have hcomm : Commute (1 - (-K)) Ssum :=
      Commute.sum_right _ _ _ fun j _ ↦
        ((Commute.one_left (-K)).sub_left (Commute.refl (-K))).pow_right j
    rw [← h1K, ← hcomm.eq, h1K, hR]
  have hUnit1K : IsUnit (1 + K) := ⟨⟨1 + K, Ssum, hR, hL⟩, rfl⟩
  have hfac : causalWaveMatrix N_x N_t dx dt m = D * (1 + K) := by
    dsimp only [K, N]
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, hDDinv, Matrix.one_mul, add_sub_cancel]
  rw [hfac]
  exact hUnitD.mul hUnit1K

/-- **Multi-grid heterogeneous sparse-receiver FWI benchmark**: on a 2-point heterogeneous spatial
grid (`mStar 0 ≠ mStar 1`, `∀ x, 0 < mStar x`), 2 time steps, and a sparse 1-receiver array
`Fin 1 → Fin 2`, there exist a nonzero source `bStar`, wavefield `uStar`, and recorded data `dStar`
jointly satisfying `IsUnit (causalWaveMatrix 2 2 1 1 mStar)`, `IsFwiSolution`,
`IsConstrainedFwiMin`, `IsFwiKKTPoint`, strictly positive temporal illumination energy at every
grid point, and exact Born secondary-source model perturbation recovery. -/
theorem exists_heterogeneous_causal_fwi_benchmark :
    ∃ (mStar δm : EuclideanSpace ℝ (Fin 2))
      (bStar uStar : EuclideanSpace ℝ (Fin 2 × Fin 2))
      (loc : Fin 1 → Fin 2)
      (dStar : EuclideanSpace ℝ (Fin 1 × Fin 2)),
      let Dtt := acousticTimeDeriv (Fin 2) (causalSecondDiff 2 1)
      let L0 := acousticSpaceLap (Matrix.dirichletLaplacian1D 2 1) (Fin 2)
      let P := receiverSamplingMatrix (T := Fin 2) loc
      mStar 0 ≠ mStar 1 ∧ (∀ x, 0 < mStar x) ∧ δm ≠ 0 ∧ uStar ≠ 0 ∧
        IsUnit (causalWaveMatrix 2 2 1 1 mStar) ∧
        IsFwiSolution Dtt L0 P bStar dStar mStar uStar ∧
        IsConstrainedFwiMin Dtt L0 P bStar dStar mStar uStar ∧
        IsFwiKKTPoint Dtt L0 P bStar dStar mStar uStar 0 ∧
        (∀ x : Fin 2, 0 < timeInner (Dtt.toEuclideanLin uStar) (Dtt.toEuclideanLin uStar) x) ∧
        fwiModelUpdate Dtt 1 (mStar - δm) uStar (-spaceMul δm (Dtt.toEuclideanLin uStar)) =
          mStar := by
  let mStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let δm : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, -1 / 2]
  let uStar : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
    WithLp.toLp 2 fun xt ↦ if xt.2 = 0 then 1 else 0
  let loc : Fin 1 → Fin 2 := fun _ ↦ 0
  let Dtt := acousticTimeDeriv (Fin 2) (causalSecondDiff 2 1)
  let L0 := acousticSpaceLap (Matrix.dirichletLaplacian1D 2 1) (Fin 2)
  let P := receiverSamplingMatrix (T := Fin 2) loc
  let bStar : EuclideanSpace ℝ (Fin 2 × Fin 2) := (waveMatrix Dtt L0 mStar).toEuclideanLin uStar
  let dStar : EuclideanSpace ℝ (Fin 1 × Fin 2) := P.toEuclideanLin uStar
  have hm_pos : ∀ x : Fin 2, 0 < mStar x := fun x ↦ by fin_cases x <;> norm_num [mStar]
  have hm_nonneg : ∀ x : Fin 2, 0 ≤ mStar x := fun x ↦ (hm_pos x).le
  have hsol : IsFwiSolution Dtt L0 P bStar dStar mStar uStar := ⟨rfl, rfl⟩
  have hillum : ∀ x : Fin 2,
      0 < timeInner (Dtt.toEuclideanLin uStar) (Dtt.toEuclideanLin uStar) x := by
    intro x
    rw [timeInner_self_pos_iff]
    refine ⟨0, ?_⟩
    have hval : Dtt.toEuclideanLin uStar (x, 0) = 1 := by
      simp [Dtt, uStar, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [hval]; exact one_ne_zero
  refine ⟨mStar, δm, bStar, uStar, loc, dStar,
    by norm_num [mStar],
    hm_pos,
    fun h ↦ by have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [δm] at this,
    fun h ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦ v (0, 0)) h
      norm_num [uStar] at this,
    isUnit_causalWaveMatrix 2 2 zero_lt_one zero_lt_one hm_nonneg,
    hsol,
    isConstrainedFwiMin_of_isFwiSolution hsol,
    isFwiKKTPoint_zero_of_isFwiSolution hsol,
    hillum,
    ?_⟩
  rw [fwiModelUpdate_one_neg_spaceMul Dtt (mStar - δm) δm uStar hillum, sub_add_cancel]

end CausalBenchmark

end Papers.arxiv_2311_11010
