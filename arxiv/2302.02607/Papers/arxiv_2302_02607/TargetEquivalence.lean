module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Wilder Lavington, Sharan Vaswani,
   Reza Babanezhad, Mark Schmidt, Nicolas Le Roux, "Target-based Surrogates for Stochastic
   Optimization", arXiv:2302.02607 (v1), https://arxiv.org/abs/2302.02607v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConvexProjection
public import Papers.arxiv_2302_02607.Defs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Target-Space SGD Equivalences and Strongly Convex Recursion Lemmas

Formalizes the target-space projected stochastic gradient descent interpretation of stochastic
surrogate optimization and the one-step strongly convex recursion bounds for `arXiv:2302.02607v1`
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_02607.targetCoordHalfStep`: unconstrained coordinate target-space SGD
  half-step `z_{t+1/2} = z_t - η • ∇_z ℓ_{i_t}(z_t)`.
- `Papers.arxiv_2302_02607.innerGDLoop_one_stochTargetSurrogate_eq_paramGDUpdate`: equivalence
  of a single inner gradient-descent step on the stochastic target surrogate with parametric SGD.
- `Papers.arxiv_2302_02607.half_coordProjNormSq_targetCoordHalfStep_sub_eq`,
  `smd_surrogate_argmin_equiv`, `smd_surrogate_targetSet_eq`, `smd_surrogate_unique_eq`,
  `smd_surrogate_coord_eq`: affine rescaling and minimizer equivalence for `stochTargetSurrogate`
  and coordinate-projected target-space SGD.
- `Papers.arxiv_2302_02607.half_norm_targetCoordHalfStep_sub_sq_eq`,
  `aux_surrogate_argmin_equiv`, `aux_surrogate_eq_convexProj`: affine rescaling and Euclidean
  `Optimization.convexProj` equivalence for the auxiliary full-norm surrogate `stochAuxSurrogate`.
- `Papers.arxiv_2302_02607.norm_sub_sq_le_bar_add_two_mul_err`,
  `norm_sub_sq_le_bar_add_two_mul_projError`: inexact projection suboptimality bound.
- `Papers.arxiv_2302_02607.convexProj_sub_grad_eq_self_of_isMinOn`,
  `expect_exact_proj_sgd_sub_sq_le_bregman`, `expect_exact_proj_sgd_sub_sq_le`,
  `expect_iterated_exact_proj_sgd_sub_sq_le`: fixed-point optimality characterization and exact
  projected target-space SGD contraction bounds.

## Source correspondence

- `Sections/Stochastic.tex` (`sec:method-stochastic`, `lemma:smd-surrogate`): single-inner-step
  parametric SGD reduction, coordinate projection equivalence, and auxiliary projected SGD setup.
- `Appendix/Proofs.tex` (`app:smd-surrogate`, `app:lemma:smdsurrogate2`, `lem:itr_bnd_fth`,
  `lem:exc_itr_bnd2`, `eq:sub_exct_up`): proofs of the target-space surrogate equivalences,
  inexact projection error decomposition, and strongly convex projected SGD recursion.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for compiled statement discrepancies
addressed in other modules.
-/

public section
noncomputable section

namespace Papers.arxiv_2302_02607

open Filter Set Topology TauCeti PaperLib
open scoped BigOperators InnerProductSpace

/-! ### Target-space coordinate half-step and single-step inner-loop reduction -/

/-- Unconstrained target-space coordinate SGD half-step
`z_{t+1/2} := z_t - η • ∇_z ℓ_{i_t}(z_t)` on `EuclideanSpace ℝ (Fin n)`. -/
def targetCoordHalfStep {n : ℕ} (dℓCoord : Fin n → ℝ → ℝ) (η : ℝ)
    (zt : EuclideanSpace ℝ (Fin n)) (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  zt - η • sepCoordGrad dℓCoord i zt

lemma targetCoordHalfStep_def {n : ℕ} (dℓCoord : Fin n → ℝ → ℝ) (η : ℝ)
    (zt : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    targetCoordHalfStep dℓCoord η zt i = zt - η • sepCoordGrad dℓCoord i zt := by rfl

@[simp]
theorem targetCoordHalfStep_apply_same {n : ℕ} (dℓCoord : Fin n → ℝ → ℝ) (η : ℝ)
    (zt : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    targetCoordHalfStep dℓCoord η zt i i = zt i - η * dℓCoord i (zt i) := by
  rw [targetCoordHalfStep_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    sepCoordGrad_apply_same]

/-- On coordinates `j ≠ i`, the coordinate target-space SGD half-step leaves `z_t` unchanged. -/
theorem targetCoordHalfStep_apply_ne {n : ℕ} (dℓCoord : Fin n → ℝ → ℝ) (η : ℝ)
    (zt : EuclideanSpace ℝ (Fin n)) {i j : Fin n} (hij : j ≠ i) :
    targetCoordHalfStep dℓCoord η zt i j = zt j := by
  rw [targetCoordHalfStep_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    sepCoordGrad_apply_ne dℓCoord hij, mul_zero, sub_zero]

private lemma inner_sepCoordGrad_right {n : ℕ} (dℓCoord : Fin n → ℝ → ℝ) (i : Fin n)
    (zt v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, sepCoordGrad dℓCoord i zt⟫_ℝ = dℓCoord i (zt i) * v i := by
  rw [sepCoordGrad_def, PiLp.inner_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro hi; exact absurd (Finset.mem_univ i) hi

section SingleInnerStep
variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]

/-- At the expansion iterate `θt`, `stochTargetSurrogate` centered at `zt = f θt` and the
individual composite objective `θ ↦ ℓCoord i (f θ i)` share the exact same Fréchet derivative. -/
theorem hasFDerivAt_stochTargetSurrogate_self {n : ℕ} {ℓCoord dℓCoord : Fin n → ℝ → ℝ}
    {f : Θ → EuclideanSpace ℝ (Fin n)} {Df : Θ →L[ℝ] EuclideanSpace ℝ (Fin n)} {θt : Θ}
    {i : Fin n} (hd : HasDerivAt (ℓCoord i) (dℓCoord i (f θt i)) (f θt i))
    (hf : HasFDerivAt f Df θt) (η : ℝ) :
    HasFDerivAt (stochTargetSurrogate ℓCoord dℓCoord f η (f θt) i)
        ((innerSL ℝ (sepCoordGrad dℓCoord i (f θt))).comp Df) θt ∧
      HasFDerivAt (compObjective (sepCoordLoss ℓCoord i) f)
        ((innerSL ℝ (sepCoordGrad dℓCoord i (f θt))).comp Df) θt := by
  have hcomp : HasFDerivAt (compObjective (sepCoordLoss ℓCoord i) f)
      ((innerSL ℝ (sepCoordGrad dℓCoord i (f θt))).comp Df) θt := by
    rw [compObjective_def]
    exact HasFDerivAt.comp θt (hasFDerivAt_sepCoordLoss hd) hf
  refine ⟨?_, hcomp⟩
  have hsub : HasFDerivAt (fun θ ↦ f θ i - f θt i)
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp Df) θt :=
    (HasFDerivAt.comp θt
      (ContinuousLinearMap.hasFDerivAt (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
      hf).sub_const (f θt i)
  have hsq0 : HasFDerivAt (fun r : ℝ ↦ r ^ 2) (0 : ℝ →L[ℝ] ℝ) (f θt i - f θt i) := by
    have hn : HasFDerivAt (fun r : ℝ ↦ ‖r‖ ^ 2) (0 : ℝ →L[ℝ] ℝ) 0 := by
      simpa using (hasFDerivAt_id (0 : ℝ)).norm_sq
    simpa [Real.norm_eq_abs, sq_abs, sub_self] using hn
  have hquad : HasFDerivAt (fun θ ↦ 1 / (2 * η) * (f θ i - f θt i) ^ 2) (0 : Θ →L[ℝ] ℝ) θt := by
    simpa [Function.comp_def] using (HasFDerivAt.comp θt hsq0 hsub).const_mul (1 / (2 * η))
  have htot := ((hasFDerivAt_const (ℓCoord i (f θt i)) θt).fun_add
    (hsub.const_mul (dℓCoord i (f θt i)))).fun_add hquad
  rw [zero_add, add_zero] at htot
  have hfn : (fun θ ↦ ℓCoord i (f θt i) + dℓCoord i (f θt i) * (f θ i - f θt i) +
      1 / (2 * η) * (f θ i - f θt i) ^ 2) = stochTargetSurrogate ℓCoord dℓCoord f η (f θt) i := by
    ext θ; rw [stochTargetSurrogate_def]
  have hclm : dℓCoord i (f θt i) •
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp Df) =
      (innerSL ℝ (sepCoordGrad dℓCoord i (f θt))).comp Df := by
    ext v
    change dℓCoord i (f θt i) * (Df v i) = ⟪sepCoordGrad dℓCoord i (f θt), Df v⟫_ℝ
    rw [real_inner_comm, inner_sepCoordGrad_right]
  rwa [hfn, hclm] at htot

/-- With `m = 1` inner gradient-descent step, minimizing `stochTargetSurrogate` around `zt = f θt`
produces the exact same iterate as one parametric SGD step on `θ ↦ ℓCoord i (f θ i)`. -/
theorem innerGDLoop_one_stochTargetSurrogate_eq_paramGDUpdate {n : ℕ}
    {ℓCoord dℓCoord : Fin n → ℝ → ℝ} {f : Θ → EuclideanSpace ℝ (Fin n)}
    {Df : Θ →L[ℝ] EuclideanSpace ℝ (Fin n)} {gradG gradHi : Θ → Θ} {θt : Θ} {i : Fin n}
    {η : ℝ} (hd : HasDerivAt (ℓCoord i) (dℓCoord i (f θt i)) (f θt i))
    (hf : HasFDerivAt f Df θt)
    (hg : HasFDerivAt (stochTargetSurrogate ℓCoord dℓCoord f η (f θt) i)
      (innerSL ℝ (gradG θt)) θt)
    (hh : HasFDerivAt (compObjective (sepCoordLoss ℓCoord i) f)
      (innerSL ℝ (gradHi θt)) θt) (α : ℝ) :
    innerGDLoop gradG α 1 θt = paramGDUpdate gradHi α θt := by
  obtain ⟨hg', hh'⟩ := hasFDerivAt_stochTargetSurrogate_self hd hf η
  have hclm : innerSL ℝ (gradG θt) = innerSL ℝ (gradHi θt) :=
    (hg.unique hg').trans (hh.unique hh').symm
  have hdiff : ⟪gradG θt - gradHi θt, gradG θt - gradHi θt⟫_ℝ = 0 := by
    have happ := ContinuousLinearMap.ext_iff.mp hclm (gradG θt - gradHi θt)
    simp only [innerSL_apply_apply] at happ
    rw [inner_sub_left, happ, sub_self]
  rw [innerGDLoop_one, paramGDUpdate_apply, sub_eq_zero.mp (inner_self_eq_zero.mp hdiff)]

end SingleInnerStep

/-! ### Equivalence of stochastic target surrogate minimization and coordinate projected SGD -/

section CoordinateProjectionEquivalence
variable {Θ : Type*} {n : ℕ}

/-- Exact affine rescaling between the coordinate projection objective at `targetCoordHalfStep`
and `stochTargetSurrogate` for any nonzero target step-size `η`. -/
theorem half_coordProjNormSq_targetCoordHalfStep_sub_eq (ℓCoord dℓCoord : Fin n → ℝ → ℝ)
    (f : Θ → EuclideanSpace ℝ (Fin n)) {η : ℝ} (hη : η ≠ 0)
    (zt : EuclideanSpace ℝ (Fin n)) (i : Fin n) (θ : Θ) :
    (1 / 2 : ℝ) * coordProjNormSq i (targetCoordHalfStep dℓCoord η zt i - f θ) =
      η * (stochTargetSurrogate ℓCoord dℓCoord f η zt i θ - ℓCoord i (zt i) +
        η / 2 * (dℓCoord i (zt i)) ^ 2) := by
  rw [coordProjNormSq_eq_sq, PiLp.sub_apply, targetCoordHalfStep_apply_same,
    stochTargetSurrogate_def]
  field_simp [hη]
  ring

/-- Global minimization of `stochTargetSurrogate` over `Θ` is equivalent to minimizing the
coordinate seminorm projection distance `(1 / 2) * coordProjNormSq i (z_{t+1/2} - z)` over
`Set.range f` whenever `0 < η`. -/
theorem smd_surrogate_argmin_equiv (ℓCoord dℓCoord : Fin n → ℝ → ℝ)
    (f : Θ → EuclideanSpace ℝ (Fin n)) {η : ℝ} (hη : 0 < η)
    (zt : EuclideanSpace ℝ (Fin n)) (i : Fin n) (θTilde : Θ) :
    IsMinOn (stochTargetSurrogate ℓCoord dℓCoord f η zt i) univ θTilde ↔
      IsMinOn (fun z ↦ (1 / 2 : ℝ) * coordProjNormSq i (targetCoordHalfStep dℓCoord η zt i - z))
        (Set.range f) (f θTilde) := by
  rw [isMinOn_univ_iff, isMinOn_iff, Set.forall_mem_range]
  refine forall_congr' fun θ ↦ ?_
  rw [half_coordProjNormSq_targetCoordHalfStep_sub_eq ℓCoord dℓCoord f hη.ne' zt i θTilde,
    half_coordProjNormSq_targetCoordHalfStep_sub_eq ℓCoord dℓCoord f hη.ne' zt i θ,
    mul_le_mul_iff_right₀ hη]
  constructor <;> intro h <;> linarith

/-- The set of target-space iterates generated by globally minimizing `stochTargetSurrogate`
coincides with the set of coordinate-seminorm projections of `targetCoordHalfStep` onto
`Set.range f`. -/
theorem smd_surrogate_targetSet_eq (ℓCoord dℓCoord : Fin n → ℝ → ℝ)
    (f : Θ → EuclideanSpace ℝ (Fin n)) {η : ℝ} (hη : 0 < η)
    (zt : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    {z | ∃ θTilde, IsMinOn (stochTargetSurrogate ℓCoord dℓCoord f η zt i) univ θTilde ∧
        z = f θTilde} =
      {z ∈ Set.range f | IsMinOn
        (fun w ↦ (1 / 2 : ℝ) * coordProjNormSq i (targetCoordHalfStep dℓCoord η zt i - w))
        (Set.range f) z} := by
  ext z
  simp only [mem_ofPred_eq, mem_range]
  refine ⟨fun ⟨θTilde, hmin, h⟩ ↦ h ▸ ⟨⟨θTilde, rfl⟩,
    (smd_surrogate_argmin_equiv ℓCoord dℓCoord f hη zt i θTilde).mp hmin⟩,
    fun ⟨⟨θTilde, h⟩, hmin⟩ ↦ ⟨θTilde,
      (smd_surrogate_argmin_equiv ℓCoord dℓCoord f hη zt i θTilde).mpr (h ▸ hmin), h.symm⟩⟩

/-- Whenever `f` takes a single value across global minimizers of `stochTargetSurrogate`, any
surrogate-minimizer target iterate `f θTilde` and any coordinate-projected target iterate
`zTilde₂` are equal. -/
theorem smd_surrogate_unique_eq {ℓCoord dℓCoord : Fin n → ℝ → ℝ}
    {f : Θ → EuclideanSpace ℝ (Fin n)} {η : ℝ} (hη : 0 < η)
    {zt : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (huniq : ∀ θ₁ θ₂, IsMinOn (stochTargetSurrogate ℓCoord dℓCoord f η zt i) univ θ₁ →
      IsMinOn (stochTargetSurrogate ℓCoord dℓCoord f η zt i) univ θ₂ → f θ₁ = f θ₂)
    {θTilde : Θ} {zTilde₂ : EuclideanSpace ℝ (Fin n)}
    (h₁ : IsMinOn (stochTargetSurrogate ℓCoord dℓCoord f η zt i) univ θTilde)
    (hz₂ : zTilde₂ ∈ Set.range f)
    (h₂ : IsMinOn
      (fun w ↦ (1 / 2 : ℝ) * coordProjNormSq i (targetCoordHalfStep dℓCoord η zt i - w))
      (Set.range f) zTilde₂) :
    f θTilde = zTilde₂ := by
  obtain ⟨θ₂, rfl⟩ := hz₂
  exact huniq θTilde θ₂ h₁ ((smd_surrogate_argmin_equiv ℓCoord dℓCoord f hη zt i θ₂).mpr h₂)

/-- Under `μg`-strong convexity (`0 < μg`) of `stochTargetSurrogate` on a normed parameter space,
any surrogate-minimizer target iterate `f θTilde` equals any coordinate-projected target iterate
`zTilde₂`. -/
theorem smd_surrogate_unique_eq_of_strongConvexOn {Θ' : Type*} [NormedAddCommGroup Θ']
    [NormedSpace ℝ Θ'] {ℓCoord dℓCoord : Fin n → ℝ → ℝ} {f : Θ' → EuclideanSpace ℝ (Fin n)}
    {η μg : ℝ} (hη : 0 < η) (hμg : 0 < μg) {zt : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hsc : StrongConvexOn univ μg (stochTargetSurrogate ℓCoord dℓCoord f η zt i))
    {θTilde : Θ'} {zTilde₂ : EuclideanSpace ℝ (Fin n)}
    (h₁ : IsMinOn (stochTargetSurrogate ℓCoord dℓCoord f η zt i) univ θTilde)
    (hz₂ : zTilde₂ ∈ Set.range f)
    (h₂ : IsMinOn
      (fun w ↦ (1 / 2 : ℝ) * coordProjNormSq i (targetCoordHalfStep dℓCoord η zt i - w))
      (Set.range f) zTilde₂) :
    f θTilde = zTilde₂ := by
  refine smd_surrogate_unique_eq hη (fun θ₁ θ₂ hmin₁ hmin₂ ↦ ?_) h₁ hz₂ h₂
  rw [isMinOn_univ_iff] at hmin₁ hmin₂
  have hmid := hsc.2 (mem_univ θ₁) (mem_univ θ₂) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by ring : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hle₁ := hmin₁ ((1 / 2 : ℝ) • θ₁ + (1 / 2 : ℝ) • θ₂)
  have hle₂ := hmin₂ θ₁
  simp only [smul_eq_mul] at hmid
  have hsq_nonpos : ‖θ₁ - θ₂‖ ^ 2 ≤ 0 := by nlinarith
  rw [sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_nonpos (sq_nonneg _))))]

/-- Unconditionally, when `Set.range f` is convex and `0 < η`, every surrogate-minimizer target
iterate `f θTilde` and coordinate-projected target iterate `zTilde₂` agree at coordinate `i`. -/
theorem smd_surrogate_coord_eq {ℓCoord dℓCoord : Fin n → ℝ → ℝ}
    {f : Θ → EuclideanSpace ℝ (Fin n)} {η : ℝ} (hη : 0 < η)
    (hconv : Convex ℝ (Set.range f)) {zt : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    {θTilde : Θ} {zTilde₂ : EuclideanSpace ℝ (Fin n)}
    (h₁ : IsMinOn (stochTargetSurrogate ℓCoord dℓCoord f η zt i) univ θTilde)
    (hz₂ : zTilde₂ ∈ Set.range f)
    (h₂ : IsMinOn
      (fun w ↦ (1 / 2 : ℝ) * coordProjNormSq i (targetCoordHalfStep dℓCoord η zt i - w))
      (Set.range f) zTilde₂) :
    f θTilde i = zTilde₂ i := by
  have h₁' := (smd_surrogate_argmin_equiv ℓCoord dℓCoord f hη zt i θTilde).mp h₁
  rw [isMinOn_iff] at h₁' h₂
  have hz₁ : f θTilde ∈ Set.range f := mem_range_self θTilde
  have hle₁₂ := h₁' zTilde₂ hz₂
  have hle₂₁ := h₂ (f θTilde) hz₁
  have hle_mid := h₁' ((1 / 2 : ℝ) • f θTilde + (1 / 2 : ℝ) • zTilde₂)
    (hconv hz₁ hz₂ (by norm_num) (by norm_num) (by ring))
  simp only [coordProjNormSq_eq_sq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at hle₁₂ hle₂₁ hle_mid
  nlinarith [sq_nonneg (f θTilde i - zTilde₂ i)]

end CoordinateProjectionEquivalence

/-! ### Equivalence of auxiliary full-norm surrogate and Euclidean target-space projection -/

section AuxProjectionEquivalence
variable {Θ : Type*} {n : ℕ}

/-- Exact affine rescaling between the Euclidean squared-distance objective around
`targetCoordHalfStep` and the auxiliary full-norm surrogate `stochAuxSurrogate`. -/
theorem half_norm_targetCoordHalfStep_sub_sq_eq (ℓCoord dℓCoord : Fin n → ℝ → ℝ)
    (f : Θ → EuclideanSpace ℝ (Fin n)) {ηPrime : ℝ} (hη : ηPrime ≠ 0)
    (zt : EuclideanSpace ℝ (Fin n)) (i : Fin n) (θ : Θ) :
    (1 / 2 : ℝ) * ‖targetCoordHalfStep dℓCoord ηPrime zt i - f θ‖ ^ 2 =
      ηPrime * (stochAuxSurrogate ℓCoord dℓCoord f ηPrime zt i θ - ℓCoord i (zt i) +
        ηPrime / 2 * ‖sepCoordGrad dℓCoord i zt‖ ^ 2) := by
  have hvec : targetCoordHalfStep dℓCoord ηPrime zt i - f θ =
      -((f θ - zt) + ηPrime • sepCoordGrad dℓCoord i zt) := by
    rw [targetCoordHalfStep_def]; abel
  rw [hvec, norm_neg, norm_add_sq_real, real_inner_smul_right, inner_sepCoordGrad_right,
    PiLp.sub_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, stochAuxSurrogate_def]
  field_simp [hη]
  ring

/-- Global minimization of `stochAuxSurrogate` over `Θ` is equivalent to minimizing the Euclidean
squared distance `(1 / 2) * ‖z_{t+1/2} - z‖^2` over `Set.range f` whenever `0 < ηPrime`. -/
theorem aux_surrogate_argmin_equiv (ℓCoord dℓCoord : Fin n → ℝ → ℝ)
    (f : Θ → EuclideanSpace ℝ (Fin n)) {ηPrime : ℝ} (hη : 0 < ηPrime)
    (zt : EuclideanSpace ℝ (Fin n)) (i : Fin n) (θBar : Θ) :
    IsMinOn (stochAuxSurrogate ℓCoord dℓCoord f ηPrime zt i) univ θBar ↔
      IsMinOn (fun z ↦ (1 / 2 : ℝ) * ‖targetCoordHalfStep dℓCoord ηPrime zt i - z‖ ^ 2)
        (Set.range f) (f θBar) := by
  rw [isMinOn_univ_iff, isMinOn_iff, Set.forall_mem_range]
  refine forall_congr' fun θ ↦ ?_
  rw [half_norm_targetCoordHalfStep_sub_sq_eq ℓCoord dℓCoord f hη.ne' zt i θBar,
    half_norm_targetCoordHalfStep_sub_sq_eq ℓCoord dℓCoord f hη.ne' zt i θ,
    mul_le_mul_iff_right₀ hη]
  constructor <;> intro h <;> linarith

/-- When `Set.range f` is closed and convex and `0 < ηPrime`, `θBar` globally minimizes
`stochAuxSurrogate` if and only if `f θBar` equals the metric projection `Optimization.convexProj`
of `targetCoordHalfStep` onto `Set.range f`. -/
theorem isMinOn_stochAuxSurrogate_iff_eq_convexProj (ℓCoord dℓCoord : Fin n → ℝ → ℝ)
    {f : Θ → EuclideanSpace ℝ (Fin n)} (hcl : IsClosed (Set.range f))
    (hconv : Convex ℝ (Set.range f)) {ηPrime : ℝ} (hη : 0 < ηPrime)
    (zt : EuclideanSpace ℝ (Fin n)) (i : Fin n) (θBar : Θ) :
    IsMinOn (stochAuxSurrogate ℓCoord dℓCoord f ηPrime zt i) univ θBar ↔
      f θBar = Optimization.convexProj (Set.range f)
        (targetCoordHalfStep dℓCoord ηPrime zt i) := by
  rw [aux_surrogate_argmin_equiv ℓCoord dℓCoord f hη zt i θBar]
  set x := targetCoordHalfStep dℓCoord ηPrime zt i
  set p := Optimization.convexProj (Set.range f) x
  have hne : (Set.range f).Nonempty := ⟨f θBar, mem_range_self θBar⟩
  have hp_mem : p ∈ Set.range f := Optimization.convexProj_mem hne hcl hconv x
  constructor
  · intro hmin
    have hpyth := Optimization.norm_convexProj_sub_sq_add_norm_sq_le hne hcl hconv x
      (mem_range_self θBar)
    have hle : (1 / 2 : ℝ) * ‖x - f θBar‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖x - p‖ ^ 2 := hmin hp_mem
    rw [norm_sub_rev p x] at hpyth
    have hsq : ‖p - f θBar‖ ^ 2 ≤ 0 := by linarith
    have hzero : ‖p - f θBar‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm
  · intro heq z hz
    change (1 / 2 : ℝ) * ‖x - f θBar‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖x - z‖ ^ 2
    rw [heq]
    have hpyth := Optimization.norm_convexProj_sub_sq_add_norm_sq_le hne hcl hconv x hz
    rw [norm_sub_rev p x] at hpyth
    linarith [sq_nonneg ‖p - z‖]

/-- When `Set.range f` is closed and convex and `0 < ηPrime`, every global minimizer `θBar` of
`stochAuxSurrogate` maps to the unique Euclidean projection `Optimization.convexProj` of
`targetCoordHalfStep` onto `Set.range f`. -/
theorem aux_surrogate_eq_convexProj {ℓCoord dℓCoord : Fin n → ℝ → ℝ}
    {f : Θ → EuclideanSpace ℝ (Fin n)} (hcl : IsClosed (Set.range f))
    (hconv : Convex ℝ (Set.range f)) {ηPrime : ℝ} (hη : 0 < ηPrime)
    {zt : EuclideanSpace ℝ (Fin n)} {i : Fin n} {θBar : Θ}
    (hmin : IsMinOn (stochAuxSurrogate ℓCoord dℓCoord f ηPrime zt i) univ θBar) :
    f θBar = Optimization.convexProj (Set.range f)
      (targetCoordHalfStep dℓCoord ηPrime zt i) :=
  (isMinOn_stochAuxSurrogate_iff_eq_convexProj ℓCoord dℓCoord hcl hconv hη zt i θBar).mp hmin

end AuxProjectionEquivalence

/-! ### Inexact projection suboptimality decomposition -/

section InexactProjectionBound
variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Bounding the squared distance of an inexact iterate `zNext` to `zStar` in terms of the exact
projected iterate `zBarNext` and an upper bound `εNext` on `‖zNext - zBarNext‖`. -/
theorem norm_sub_sq_le_bar_add_two_mul_err {zNext zBarNext : Z} (zStar : Z) {εNext : ℝ}
    (hε : ‖zNext - zBarNext‖ ≤ εNext) :
    ‖zNext - zStar‖ ^ 2 ≤ ‖zBarNext - zStar‖ ^ 2 + 2 * εNext * ‖zNext - zStar‖ := by
  have hsplit₁ : zNext - zStar = (zNext - zBarNext) + (zBarNext - zStar) := by abel
  have hsplit₂ : zBarNext - zStar = -(zNext - zBarNext) + (zNext - zStar) := by abel
  have hexp₁ : ‖zNext - zStar‖ ^ 2 =
      ‖zNext - zBarNext‖ ^ 2 + 2 * ⟪zNext - zBarNext, zBarNext - zStar⟫_ℝ +
        ‖zBarNext - zStar‖ ^ 2 := by rw [hsplit₁, norm_add_sq_real]
  have hexp₂ : ⟪zNext - zBarNext, zBarNext - zStar⟫_ℝ =
      -‖zNext - zBarNext‖ ^ 2 + ⟪zNext - zBarNext, zNext - zStar⟫_ℝ := by
    rw [hsplit₂, inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq]
  have hcs : ⟪zNext - zBarNext, zNext - zStar⟫_ℝ ≤ ‖zNext - zBarNext‖ * ‖zNext - zStar‖ :=
    real_inner_le_norm _ _
  have herr : ‖zNext - zBarNext‖ * ‖zNext - zStar‖ ≤ εNext * ‖zNext - zStar‖ :=
    mul_le_mul_of_nonneg_right hε (norm_nonneg _)
  linarith [sq_nonneg ‖zNext - zBarNext‖]

/-- Specialization of `norm_sub_sq_le_bar_add_two_mul_err` to `projError zNext zBarNext`. -/
theorem norm_sub_sq_le_bar_add_two_mul_projError (zNext zBarNext zStar : Z) :
    ‖zNext - zStar‖ ^ 2 ≤
      ‖zBarNext - zStar‖ ^ 2 + 2 * projError zNext zBarNext * ‖zNext - zStar‖ := by
  rw [projError_apply]
  exact norm_sub_sq_le_bar_add_two_mul_err zStar le_rfl

/-- Finite-expectation form of the inexact projection suboptimality bound. -/
theorem expect_norm_sub_sq_le_bar_add_two_mul_err {Ω : Type*} [Fintype Ω]
    {zNext zBarNext : Ω → Z} (zStar : Z) {εNext : Ω → ℝ}
    (hε : ∀ ω, projError (zNext ω) (zBarNext ω) ≤ εNext ω) :
    (𝔼 ω : Ω, ‖zNext ω - zStar‖ ^ 2) ≤
      (𝔼 ω : Ω, ‖zBarNext ω - zStar‖ ^ 2) + 2 * 𝔼 ω : Ω, εNext ω * ‖zNext ω - zStar‖ := by
  calc
    (𝔼 ω : Ω, ‖zNext ω - zStar‖ ^ 2)
        ≤ 𝔼 ω : Ω, (‖zBarNext ω - zStar‖ ^ 2 + 2 * (εNext ω * ‖zNext ω - zStar‖)) :=
      expect_univ_le_expect_univ fun ω ↦ by
        have hω := hε ω; rw [projError_apply] at hω
        linarith [norm_sub_sq_le_bar_add_two_mul_err zStar hω]
    _ = (𝔼 ω : Ω, ‖zBarNext ω - zStar‖ ^ 2) + 2 * 𝔼 ω : Ω, εNext ω * ‖zNext ω - zStar‖ := by
      rw [Finset.expect_add_distrib, Finset.mul_expect]

end InexactProjectionBound

/-! ### Strongly convex exact projected target-space SGD recursion -/

section OptimalityAndAveragePrelims
variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- First-order variational optimality condition for a constrained minimizer `zStar ∈ ZSet` of a
differentiable objective `ℓ` on a convex set `ZSet`. -/
theorem inner_grad_sub_nonneg_of_isMinOn {ZSet : Set Z} (hZconv : Convex ℝ ZSet)
    {ℓ : Z → ℝ} {gStar zStar : Z} (hzStar : zStar ∈ ZSet) (hmin : IsMinOn ℓ ZSet zStar)
    (hd : HasFDerivAt ℓ (innerSL ℝ gStar) zStar) {y : Z} (hy : y ∈ ZSet) :
    0 ≤ ⟪gStar, y - zStar⟫_ℝ := by
  have hline : HasDerivAt (fun t : ℝ ↦ zStar + t • (y - zStar)) (y - zStar) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - zStar)).const_add zStar
  have hcomp := hd.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have htend : Filter.Tendsto
      (fun t : ℝ ↦ t⁻¹ * (ℓ (zStar + t • (y - zStar)) - ℓ (zStar + (0 : ℝ) • (y - zStar))))
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪gStar, y - zStar⟫_ℝ) := by
    have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hcomp
    exact (hsl.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).congr fun t ↦ by
      simp [Function.comp_apply, smul_eq_mul]
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
  have hmem : (1 - t) • zStar + t • y ∈ ZSet :=
    hZconv hzStar hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
  have hcomb : zStar + t • (y - zStar) = (1 - t) • zStar + t • y := by module
  rw [zero_smul, add_zero, hcomb]
  exact mul_nonneg (inv_nonneg.mpr ht0.le) (sub_nonneg.mpr (hmin hmem))

private lemma expect_inner_right_eq_avg {n : ℕ} (v : Z) (u : Fin n → Z) :
    (𝔼 i : Fin n, ⟪v, u i⟫_ℝ) = ⟪v, (n : ℝ)⁻¹ • ∑ i : Fin n, u i⟫_ℝ := by
  rw [expect_univ_eq_inv_card_mul, Fintype.card_fin, real_inner_smul_right, inner_sum]

private lemma hasFDerivAt_avg_of_hasLipschitzGrad {n : ℕ} [NeZero n] {L : ℝ}
    {ℓ : Z → ℝ} {gradL : Z → Z} {ℓi : Fin n → Z → ℝ} {gradLi : Fin n → Z → Z}
    (hℓ : ∀ z, ℓ z = 𝔼 i : Fin n, ℓi i z)
    (hgradL : ∀ z, gradL z = (n : ℝ)⁻¹ • ∑ i : Fin n, gradLi i z)
    (hsmooth : ∀ i : Fin n, HasLipschitzGrad L (ℓi i) (gradLi i)) (z : Z) :
    HasFDerivAt ℓ (innerSL ℝ (gradL z)) z := by
  have hf := (hasLipschitzGrad_expect (hsmooth 0).nonneg hsmooth (fun _ ↦ le_rfl)).hasFDerivAt z
  have hℓeq : (fun w ↦ 𝔼 i : Fin n, ℓi i w) = ℓ := funext fun w ↦ (hℓ w).symm
  rwa [hℓeq, ← hgradL z] at hf

private lemma expect_bregman_eq_avg {n : ℕ} {ℓ : Z → ℝ} {gradL : Z → Z}
    {ℓi : Fin n → Z → ℝ} {gradLi : Fin n → Z → Z} (hℓ : ∀ z, ℓ z = 𝔼 i : Fin n, ℓi i z)
    (hgradL : ∀ z, gradL z = (n : ℝ)⁻¹ • ∑ i : Fin n, gradLi i z) (zt zStar : Z) :
    (𝔼 i : Fin n, (ℓi i zt - ℓi i zStar - ⟪gradLi i zStar, zt - zStar⟫_ℝ)) =
      ℓ zt - ℓ zStar - ⟪gradL zStar, zt - zStar⟫_ℝ := by
  rw [Finset.expect_sub_distrib, Finset.expect_sub_distrib, ← hℓ zt, ← hℓ zStar]
  congr 1
  simp only [real_inner_comm (zt - zStar)]
  rw [expect_inner_right_eq_avg, ← hgradL zStar]

/-- Nonnegativity of the average Bregman divergence `ℓ zt - ℓ zStar - ⟪gradL zStar, zt - zStar⟫_ℝ`
when each component loss `ℓi i` is convex and `L`-smooth. -/
theorem bregman_avg_nonneg_of_convexOn {n : ℕ} {L : ℝ}
    {ℓ : Z → ℝ} {gradL : Z → Z} {ℓi : Fin n → Z → ℝ} {gradLi : Fin n → Z → Z}
    (hℓ : ∀ z, ℓ z = 𝔼 i : Fin n, ℓi i z)
    (hgradL : ∀ z, gradL z = (n : ℝ)⁻¹ • ∑ i : Fin n, gradLi i z)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ℓi i))
    (hsmooth : ∀ i : Fin n, HasLipschitzGrad L (ℓi i) (gradLi i)) (zt zStar : Z) :
    0 ≤ ℓ zt - ℓ zStar - ⟪gradL zStar, zt - zStar⟫_ℝ := by
  rw [← expect_bregman_eq_avg hℓ hgradL zt zStar]
  exact expect_univ_nonneg fun i ↦ by
    linarith [(hconv i).add_inner_le_of_hasFDerivAt ((hsmooth i).hasFDerivAt zStar) zt]

end OptimalityAndAveragePrelims

section ExactProjectedSGDRecursion
variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- Fixed-point characterization of a constrained minimizer `zStar ∈ ZSet`: for `0 ≤ ηPrime`,
`Optimization.convexProj ZSet (zStar - ηPrime • gradL zStar) = zStar`. -/
theorem convexProj_sub_grad_eq_self_of_isMinOn {ZSet : Set Z} (hZcl : IsClosed ZSet)
    (hZconv : Convex ℝ ZSet) {ℓ : Z → ℝ} {gradL : Z → Z} {zStar : Z} (hzStar : zStar ∈ ZSet)
    (hmin : IsMinOn ℓ ZSet zStar) (hd : HasFDerivAt ℓ (innerSL ℝ (gradL zStar)) zStar)
    {ηPrime : ℝ} (hη0 : 0 ≤ ηPrime) :
    Optimization.convexProj ZSet (zStar - ηPrime • gradL zStar) = zStar := by
  symm
  rw [Optimization.eq_convexProj_iff_inner_le_zero ⟨zStar, hzStar⟩ hZcl hZconv]
  refine ⟨hzStar, fun y hy ↦ ?_⟩
  have hsub : (zStar - ηPrime • gradL zStar) - zStar = -(ηPrime • gradL zStar) := by abel
  rw [hsub, inner_neg_left, real_inner_smul_left, neg_nonpos]
  exact mul_nonneg hη0 (inner_grad_sub_nonneg_of_isMinOn hZconv hzStar hmin hd hy)

/-- Intermediate Bregman-divergence upper bound on the expected squared distance of one exact
projected target-space SGD step to `zStar`. -/
theorem expect_exact_proj_sgd_sub_sq_le_bregman {n : ℕ} [NeZero n] {ZSet : Set Z}
    (hZcl : IsClosed ZSet) (hZconv : Convex ℝ ZSet) {L ηPrime : ℝ}
    {ℓ : Z → ℝ} {gradL : Z → Z} {ℓi : Fin n → Z → ℝ} {gradLi : Fin n → Z → Z}
    (hℓ : ∀ z, ℓ z = 𝔼 i : Fin n, ℓi i z)
    (hgradL : ∀ z, gradL z = (n : ℝ)⁻¹ • ∑ i : Fin n, gradLi i z)
    (hL : 0 < L) (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ℓi i))
    (hsmooth : ∀ i : Fin n, HasLipschitzGrad L (ℓi i) (gradLi i))
    {zStar : Z} (hzStar : zStar ∈ ZSet) (hmin : IsMinOn ℓ ZSet zStar)
    (hη0 : 0 ≤ ηPrime) (zt : Z) :
    (𝔼 i : Fin n, ‖Optimization.convexProj ZSet (zt - ηPrime • gradLi i zt) - zStar‖ ^ 2) ≤
      ‖zt - zStar‖ ^ 2 +
        4 * ηPrime ^ 2 * L * (ℓ zt - ℓ zStar - ⟪gradL zStar, zt - zStar⟫_ℝ) -
        2 * ηPrime * ⟪zt - zStar, gradL zt - gradL zStar⟫_ℝ +
        2 * ηPrime ^ 2 * targetGradNoiseSq gradL gradLi zStar := by
  have hdStar := hasFDerivAt_avg_of_hasLipschitzGrad hℓ hgradL hsmooth zStar
  have hfix := convexProj_sub_grad_eq_self_of_isMinOn hZcl hZconv hzStar hmin hdStar hη0
  have hlip := Optimization.lipschitzWith_one_convexProj ⟨zStar, hzStar⟩ hZcl hZconv
  have hstep1 : ∀ i : Fin n,
      ‖Optimization.convexProj ZSet (zt - ηPrime • gradLi i zt) - zStar‖ ^ 2 ≤
        ‖zt - zStar‖ ^ 2 +
          4 * ηPrime ^ 2 * L * (ℓi i zt - ℓi i zStar - ⟪gradLi i zStar, zt - zStar⟫_ℝ) +
          2 * ηPrime * ⟪zt - zStar, gradL zStar - gradLi i zStar⟫_ℝ -
          2 * ηPrime * ⟪zt - zStar, gradLi i zt - gradLi i zStar⟫_ℝ +
          2 * ηPrime ^ 2 * ‖gradL zStar - gradLi i zStar‖ ^ 2 := fun i ↦ by
    have hnonexp : ‖Optimization.convexProj ZSet (zt - ηPrime • gradLi i zt) - zStar‖ ≤
        ‖(zt - ηPrime • gradLi i zt) - (zStar - ηPrime • gradL zStar)‖ := by
      have hd := hlip.dist_le_mul (zt - ηPrime • gradLi i zt) (zStar - ηPrime • gradL zStar)
      simpa [hfix, dist_eq_norm] using hd
    have hnonexp_sq := pow_le_pow_left₀ (norm_nonneg _) hnonexp 2
    set a : Z := zt - zStar
    set b : Z := -(ηPrime • (gradLi i zt - gradLi i zStar))
    set c : Z := ηPrime • (gradL zStar - gradLi i zStar)
    have hdecomp : (zt - ηPrime • gradLi i zt) - (zStar - ηPrime • gradL zStar) =
        a + (b + c) := by dsimp only [a, b, c]; module
    have hexp : ‖a + (b + c)‖ ^ 2 ≤
        ‖a‖ ^ 2 + 2 * ⟪a, b⟫_ℝ + 2 * ⟪a, c⟫_ℝ + 2 * ‖b‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
      have ha := norm_add_sq_real a (b + c); rw [inner_add_right] at ha
      linarith [norm_add_sq_real b c, norm_sub_sq_real b c, sq_nonneg ‖b - c‖]
    have hb_norm : ‖b‖ ^ 2 = ηPrime ^ 2 * ‖gradLi i zt - gradLi i zStar‖ ^ 2 := by
      dsimp only [b]; rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hc_norm : ‖c‖ ^ 2 = ηPrime ^ 2 * ‖gradL zStar - gradLi i zStar‖ ^ 2 := by
      dsimp only [c]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hab : ⟪a, b⟫_ℝ = -(ηPrime * ⟪zt - zStar, gradLi i zt - gradLi i zStar⟫_ℝ) := by
      dsimp only [a, b]; rw [inner_neg_right, real_inner_smul_right]
    have hac : ⟪a, c⟫_ℝ = ηPrime * ⟪zt - zStar, gradL zStar - gradLi i zStar⟫_ℝ := by
      dsimp only [a, c]; rw [real_inner_smul_right]
    have hbreg := norm_grad_sub_sq_le_two_mul_bregman hL (hconv i) (hsmooth i) zt zStar
    have hmul_breg : 2 * (ηPrime ^ 2 * ‖gradLi i zt - gradLi i zStar‖ ^ 2) ≤
        4 * ηPrime ^ 2 * L * (ℓi i zt - ℓi i zStar - ⟪gradLi i zStar, zt - zStar⟫_ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hbreg (by positivity : 0 ≤ 2 * ηPrime ^ 2)]
    rw [hdecomp] at hnonexp_sq; rw [hb_norm, hc_norm, hab, hac] at hexp; linarith
  refine (expect_univ_le_expect_univ hstep1).trans_eq ?_
  have hA : (𝔼 i : Fin n, ⟪zt - zStar, gradL zStar - gradLi i zStar⟫_ℝ) = 0 := by
    simp_rw [inner_sub_right]
    rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty,
      expect_inner_right_eq_avg, ← hgradL zStar, sub_self]
  have hG : (𝔼 i : Fin n, ⟪zt - zStar, gradLi i zt - gradLi i zStar⟫_ℝ) =
      ⟪zt - zStar, gradL zt - gradL zStar⟫_ℝ := by
    simp_rw [inner_sub_right]
    rw [Finset.expect_sub_distrib, expect_inner_right_eq_avg, expect_inner_right_eq_avg,
      ← hgradL zt, ← hgradL zStar, ← inner_sub_right]
  rw [Finset.expect_add_distrib, Finset.expect_sub_distrib, Finset.expect_add_distrib,
    Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
    ← Finset.mul_expect, ← Finset.mul_expect, ← Finset.mul_expect, ← Finset.mul_expect,
    hA, hG, expect_bregman_eq_avg hℓ hgradL zt zStar, ← targetGradNoiseSq_def]
  ring

/-- Conditional contraction bound for one exact projected target-space SGD step under individual
`L`-smoothness and convexity, `μ`-strong convexity of the average loss `ℓ`, and
`0 ≤ ηPrime ≤ 1 / (2 * L)`. -/
theorem expect_exact_proj_sgd_sub_sq_le {n : ℕ} [NeZero n] {ZSet : Set Z}
    (hZcl : IsClosed ZSet) (hZconv : Convex ℝ ZSet) {L μ ηPrime : ℝ}
    {ℓ : Z → ℝ} {gradL : Z → Z} {ℓi : Fin n → Z → ℝ} {gradLi : Fin n → Z → Z}
    (hℓ : ∀ z, ℓ z = 𝔼 i : Fin n, ℓi i z)
    (hgradL : ∀ z, gradL z = (n : ℝ)⁻¹ • ∑ i : Fin n, gradLi i z)
    (hL : 0 < L) (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ℓi i))
    (hsmooth : ∀ i : Fin n, HasLipschitzGrad L (ℓi i) (gradLi i))
    (hsc : StrongConvexOn univ μ ℓ)
    {zStar : Z} (hzStar : zStar ∈ ZSet) (hmin : IsMinOn ℓ ZSet zStar)
    (hη0 : 0 ≤ ηPrime) (hηL : ηPrime ≤ 1 / (2 * L)) (zt : Z) :
    (𝔼 i : Fin n, ‖Optimization.convexProj ZSet (zt - ηPrime • gradLi i zt) - zStar‖ ^ 2) ≤
      (1 - μ * ηPrime) * ‖zt - zStar‖ ^ 2 +
        2 * ηPrime ^ 2 * targetGradNoiseSq gradL gradLi zStar := by
  have hbreg_step := expect_exact_proj_sgd_sub_sq_le_bregman hZcl hZconv hℓ hgradL hL hconv
    hsmooth hzStar hmin hη0 zt
  have hbreg_nonneg := bregman_avg_nonneg_of_convexOn hℓ hgradL hconv hsmooth zt zStar
  have hcoef : 4 * ηPrime ^ 2 * L ≤ 2 * ηPrime := by
    nlinarith [(le_div_iff₀ (by positivity : 0 < 2 * L)).mp hηL]
  have hscale := mul_le_mul_of_nonneg_right hcoef hbreg_nonneg
  have hsc_ineq := hsc.add_inner_add_half_le_of_hasFDerivAt
    (hasFDerivAt_avg_of_hasLipschitzGrad hℓ hgradL hsmooth zt) zStar
  have hneg : zStar - zt = -(zt - zStar) := by abel
  rw [hneg, inner_neg_right, norm_neg] at hsc_ineq
  have hinner_diff : ⟪zt - zStar, gradL zt - gradL zStar⟫_ℝ =
      ⟪gradL zt, zt - zStar⟫_ℝ - ⟪gradL zStar, zt - zStar⟫_ℝ := by
    rw [real_inner_comm, inner_sub_left]
  rw [hinner_diff] at hbreg_step
  have h1 : ℓ zt - ℓ zStar - ⟪gradL zt, zt - zStar⟫_ℝ ≤ -(μ / 2 * ‖zt - zStar‖ ^ 2) := by linarith
  have hsc_mul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * ηPrime)
  have hexp_coef : (1 - μ * ηPrime) * ‖zt - zStar‖ ^ 2 =
      ‖zt - zStar‖ ^ 2 - μ * ηPrime * ‖zt - zStar‖ ^ 2 := by ring
  linarith

/-- Iterated-expectation contraction bound over a nonempty finite history sample space `Ω` for
exact projected target-space SGD. -/
theorem expect_iterated_exact_proj_sgd_sub_sq_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {n : ℕ} [NeZero n] {ZSet : Set Z} (hZcl : IsClosed ZSet) (hZconv : Convex ℝ ZSet)
    {L μ ηPrime : ℝ} {ℓ : Z → ℝ} {gradL : Z → Z}
    {ℓi : Fin n → Z → ℝ} {gradLi : Fin n → Z → Z}
    (hℓ : ∀ z, ℓ z = 𝔼 i : Fin n, ℓi i z)
    (hgradL : ∀ z, gradL z = (n : ℝ)⁻¹ • ∑ i : Fin n, gradLi i z)
    (hL : 0 < L) (hconv : ∀ i : Fin n, ConvexOn ℝ univ (ℓi i))
    (hsmooth : ∀ i : Fin n, HasLipschitzGrad L (ℓi i) (gradLi i))
    (hsc : StrongConvexOn univ μ ℓ)
    {zStar : Z} (hzStar : zStar ∈ ZSet) (hmin : IsMinOn ℓ ZSet zStar)
    (hη0 : 0 ≤ ηPrime) (hηL : ηPrime ≤ 1 / (2 * L)) (zt : Ω → Z) :
    (𝔼 ω : Ω, 𝔼 i : Fin n,
        ‖Optimization.convexProj ZSet (zt ω - ηPrime • gradLi i (zt ω)) - zStar‖ ^ 2) ≤
      (1 - μ * ηPrime) * (𝔼 ω : Ω, ‖zt ω - zStar‖ ^ 2) +
        2 * ηPrime ^ 2 * targetGradNoiseSq gradL gradLi zStar := by
  calc
    (𝔼 ω : Ω, 𝔼 i : Fin n,
        ‖Optimization.convexProj ZSet (zt ω - ηPrime • gradLi i (zt ω)) - zStar‖ ^ 2)
        ≤ 𝔼 ω : Ω, ((1 - μ * ηPrime) * ‖zt ω - zStar‖ ^ 2 +
            2 * ηPrime ^ 2 * targetGradNoiseSq gradL gradLi zStar) :=
      expect_univ_le_expect_univ fun ω ↦
        expect_exact_proj_sgd_sub_sq_le hZcl hZconv hℓ hgradL hL hconv hsmooth hsc hzStar
          hmin hη0 hηL (zt ω)
    _ = (1 - μ * ηPrime) * (𝔼 ω : Ω, ‖zt ω - zStar‖ ^ 2) +
          2 * ηPrime ^ 2 * targetGradNoiseSq gradL gradLi zStar := by
      rw [Finset.expect_add_distrib, ← Finset.mul_expect,
        Finset.expect_const Finset.univ_nonempty]

end ExactProjectedSGDRecursion

end Papers.arxiv_2302_02607
