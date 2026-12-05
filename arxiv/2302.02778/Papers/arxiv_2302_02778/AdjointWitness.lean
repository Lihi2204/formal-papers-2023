module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emil Løvbak, Frédéric Blondeel, Adam Lee,
   Lander Vanroye, Andreas Van Barel, Giovanni Samaey, "Reversible random number generation for
   adjoint Monte Carlo simulation of the heat equation", arXiv:2302.02778,
   https://arxiv.org/abs/2302.02778, DOI: https://doi.org/10.1007/978-3-031-59762-6_22. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2302_02778.DiscreteAdjoint
public import Papers.arxiv_2302_02778.ParticleEnsemble

/-!
# Coupled Particle Adjoint System Witness

This module constructs an explicit, non-degenerate finite-dimensional particle ensemble adjoint
optimization instance (`P = 2` particles, `T = 3` time steps, state dimension `d = 2`, control
dimension `β = 2`) instantiating `IsLagrangianStationary`, `ensembleResidual`,
`blockBidiagForwardSolve`, `blockBidiagBackwardSolve`, and
`inner_blockBidiagForward_eq_inner_blockBidiagBackward` from Section 2 of Emil Løvbak, Frédéric
Blondeel, Adam Lee, Lander Vanroye, Andreas Van Barel, and Giovanni Samaey, *Reversible random
number generation for adjoint Monte Carlo simulation of the heat equation* (`arXiv:2302.02778`).

## Main declarations

- `particleIndexEquiv` and `flattenStatesCLE`: continuous linear flattening equivalence
  between `ParticleStates P T d` and `Fin (P * T * d) → ℝ`.
- `witness_particle_adjoint_stationary`: concrete non-degenerate `P = 2`, `T = 3`, `d = 2`
  coupled particle ensemble solving both forward and backward block-bidiagonal systems and
  satisfying `IsLagrangianStationary` with non-zero states, controls, and adjoint multipliers.

## Source correspondence

- Concrete non-degenerate instantiation of Section 2 discrete Lagrangian stationarity and
  block-bidiagonal forward/backward particle systems (`Loevbak.tex`, lines 138--169).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_02778

/-- Index equivalence flattening `(p, τ, j) : (Fin P × Fin T) × Fin d` into
`Fin (P * T * d)`. -/
def particleIndexEquiv (P T d : ℕ) : (Fin P × Fin T) × Fin d ≃ Fin (P * T * d) :=
  (finProdFinEquiv.prodCongr (Equiv.refl (Fin d))).trans finProdFinEquiv

/-- Continuous linear equivalence flattening `ParticleStates P T d` onto
`Fin (P * T * d) → ℝ`. -/
noncomputable def flattenStatesCLE (P T d : ℕ) :
    ParticleStates P T d ≃L[ℝ] (Fin (P * T * d) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y idx ↦
        let ptj := (particleIndexEquiv P T d).symm idx
        y ptj.1.1 ptj.1.2 ptj.2
      invFun := fun y_flat p τ j ↦
        y_flat (particleIndexEquiv P T d ((p, τ), j))
      left_inv := fun y ↦ by
        ext p τ j
        simp
      right_inv := fun y_flat ↦ by
        ext idx
        simp
      map_add' := fun y₁ y₂ ↦ by
        ext idx
        simp
      map_smul' := fun c y ↦ by
        ext idx
        simp }

/-- Forward evaluation of `flattenStatesCLE`. -/
@[simp, grind =]
theorem flattenStatesCLE_apply {P T d : ℕ} (y : ParticleStates P T d)
    (idx : Fin (P * T * d)) :
    flattenStatesCLE P T d y idx =
      let ptj := (particleIndexEquiv P T d).symm idx
      y ptj.1.1 ptj.1.2 ptj.2 := rfl

/-- Inverse evaluation of `flattenStatesCLE`. -/
@[simp, grind =]
theorem flattenStatesCLE_symm_apply {P T d : ℕ} (y_flat : Fin (P * T * d) → ℝ)
    (p : Fin P) (τ : Fin T) (j : Fin d) :
    (flattenStatesCLE P T d).symm y_flat p τ j =
      y_flat (particleIndexEquiv P T d ((p, τ), j)) := rfl

private noncomputable def witnessStepMatrix (p : Fin 2) (τ : Fin 3) :
    (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x j ↦
        if j.1 = 0 then -((p.1 : ℝ) + 1) * x 0
        else ((τ.1 : ℝ) + 1) / 2 * x 0 - x 1
      map_add' := fun x₁ x₂ ↦ by
        ext j
        fin_cases j <;> simp <;> ring
      map_smul' := fun c x ↦ by
        ext j
        fin_cases j <;> simp <;> ring }

private noncomputable def witnessControlStep : (Fin 2 → ℝ) →L[ℝ] ParticleStates 2 3 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w _ _ ↦ -w
      map_add' := fun w₁ w₂ ↦ by
        ext p τ j
        simp [add_comm]
      map_smul' := fun c w ↦ by
        ext p τ j
        simp }

private def witnessY0 : Fin 2 → (Fin 2 → ℝ) :=
  fun p j ↦ (p.1 : ℝ) + (j.1 : ℝ) + 1

private def witnessU : Fin 2 → ℝ :=
  fun k ↦ (k.1 : ℝ) + 1

private noncomputable def witnessBPart :
    Fin 2 → Fin 3 → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
  fun p τ y_next y_prev u ↦ y_next + witnessStepMatrix p τ y_prev - u

private noncomputable def witnessR0 : ParticleStates 2 3 2 :=
  fun p τ ↦
    if τ.1 = 0 then witnessU - witnessStepMatrix p 0 (witnessY0 p) else witnessU

private noncomputable def witnessYStates : ParticleStates 2 3 2 :=
  blockBidiagForwardSolve witnessStepMatrix witnessR0

private def witnessGAdj : ParticleStates 2 3 2 :=
  fun _ _ _ ↦ -1

private noncomputable def witnessLamStates : ParticleStates 2 3 2 :=
  blockBidiagBackwardSolve witnessStepMatrix witnessGAdj

private noncomputable def witnessTarget : ParticleStates 2 3 2 :=
  fun p τ j ↦ witnessYStates p τ j + witnessGAdj p τ j

private noncomputable def witnessCu : Fin 2 → ℝ :=
  fun j ↦ ∑ p : Fin 2, ∑ τ : Fin 3, witnessLamStates p τ j

private noncomputable def witnessJ : (Fin (2 * 3 * 2) → ℝ) → (Fin 2 → ℝ) → ℝ :=
  fun y_flat u ↦
    (1 / 2 : ℝ) * ∑ p : Fin 2, ∑ τ : Fin 3, ∑ j : Fin 2,
      ((flattenStatesCLE 2 3 2).symm y_flat p τ j - witnessTarget p τ j) ^ 2 +
    ∑ j : Fin 2, witnessCu j * u j

private noncomputable def witnessB :
    (Fin (2 * 3 * 2) → ℝ) → (Fin 2 → ℝ) → (Fin (2 * 3 * 2) → ℝ) :=
  fun y_flat u ↦
    flattenStatesCLE 2 3 2
      (ensembleResidual witnessBPart witnessY0 ((flattenStatesCLE 2 3 2).symm y_flat) u)

private noncomputable def witnessDJy : (Fin (2 * 3 * 2) → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v_flat ↦
        ∑ p : Fin 2, ∑ τ : Fin 3, ∑ j : Fin 2,
          (witnessYStates p τ j - witnessTarget p τ j) *
            (flattenStatesCLE 2 3 2).symm v_flat p τ j
      map_add' := fun v₁ v₂ ↦ by
        simp [map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring }

private noncomputable def witnessDJu : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ ∑ j : Fin 2, witnessCu j * w j
      map_add' := fun w₁ w₂ ↦ by
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring }

private noncomputable def witnessDBy :
    (Fin (2 * 3 * 2) → ℝ) →L[ℝ] (Fin (2 * 3 * 2) → ℝ) :=
  (flattenStatesCLE 2 3 2).toContinuousLinearMap.comp
    ((blockBidiagForwardCLM witnessStepMatrix).comp
      (flattenStatesCLE 2 3 2).symm.toContinuousLinearMap)

private noncomputable def witnessDBu : (Fin 2 → ℝ) →L[ℝ] (Fin (2 * 3 * 2) → ℝ) :=
  (flattenStatesCLE 2 3 2).toContinuousLinearMap.comp witnessControlStep

/-- Concrete non-degenerate intended-domain witness with `P = 2` particles, `T = 3` time steps,
state dimension `d = 2`, and control dimension `β = 2`: there exist non-zero primal states `y'`,
non-zero controls `u'`, non-zero adjoint variables `lam'`, and non-zero coupled particle dynamics
such that `y'` solves the forward particle system, `lam'` solves the backward adjoint system,
and `(y', u', lam')` satisfies `IsLagrangianStationary` with exact Fréchet differentiability. -/
theorem witness_particle_adjoint_stationary :
    ∃ (J : (Fin (2 * 3 * 2) → ℝ) → (Fin 2 → ℝ) → ℝ)
      (B : (Fin (2 * 3 * 2) → ℝ) → (Fin 2 → ℝ) → (Fin (2 * 3 * 2) → ℝ))
      (dJy : (Fin (2 * 3 * 2) → ℝ) →L[ℝ] ℝ) (dJu : (Fin 2 → ℝ) →L[ℝ] ℝ)
      (dBy : (Fin (2 * 3 * 2) → ℝ) →L[ℝ] (Fin (2 * 3 * 2) → ℝ))
      (dBu : (Fin 2 → ℝ) →L[ℝ] (Fin (2 * 3 * 2) → ℝ))
      (y' : Fin (2 * 3 * 2) → ℝ) (u' : Fin 2 → ℝ) (lam' : Fin (2 * 3 * 2) → ℝ),
      y' ≠ 0 ∧ u' ≠ 0 ∧ lam' ≠ 0 ∧
      HasFDerivAt (Function.uncurry J) (dJy.coprod dJu) (y', u') ∧
      HasFDerivAt (Function.uncurry B) (dBy.coprod dBu) (y', u') ∧
      IsLagrangianStationary B dJy dJu dBy dBu y' u' lam' := by
  let flatten := flattenStatesCLE 2 3 2
  let y' : Fin (2 * 3 * 2) → ℝ := flatten witnessYStates
  let lam' : Fin (2 * 3 * 2) → ℝ := flatten witnessLamStates
  refine ⟨witnessJ, witnessB, witnessDJy, witnessDJu, witnessDBy, witnessDBu,
    y', witnessU, lam', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hy0
    have h0 : witnessYStates 0 0 0 = 0 := by
      have hflat : flatten.symm y' = 0 := by simp [y', hy0]
      have hys : witnessYStates = 0 := by simpa [y'] using hflat
      simp [hys]
    have hfwd := congrFun (congrFun (congrFun
      (blockBidiagForward_blockBidiagForwardSolve witnessStepMatrix witnessR0) 0)
      ⟨0, by decide⟩) 0
    rw [blockBidiagForward_apply_zero] at hfwd
    have hy0_val : witnessYStates 0 0 0 = 2 := by
      have hr0 : witnessR0 0 ⟨0, by decide⟩ 0 = 2 := by
        simp [witnessR0, witnessU, witnessStepMatrix, witnessY0]
        norm_num
      simpa [witnessYStates] using hfwd.trans hr0
    linarith
  · intro hu0
    have h0 : witnessU 0 = 0 := by simp [hu0]
    simp [witnessU] at h0
  · intro hlam0
    have h0 : witnessLamStates 0 ⟨2, by decide⟩ 0 = 0 := by
      have hflat : flatten.symm lam' = 0 := by simp [lam', hlam0]
      have hlams : witnessLamStates = 0 := by simpa [lam'] using hflat
      simp [hlams]
    have hbwd := congrFun (congrFun (congrFun
      (blockBidiagBackward_blockBidiagBackwardSolve witnessStepMatrix witnessGAdj) 0)
      (Fin.last 2)) 0
    rw [blockBidiagBackward_apply_last] at hbwd
    have hlam_val : witnessLamStates 0 ⟨2, by decide⟩ 0 = -1 := by
      simpa [witnessLamStates, witnessGAdj] using hbwd
    linarith
  · have hJy : HasFDerivAt (fun z : Fin (2 * 3 * 2) → ℝ ↦
        (1 / 2 : ℝ) * ∑ p : Fin 2, ∑ τ : Fin 3, ∑ j : Fin 2,
          (flatten.symm z p τ j - witnessTarget p τ j) ^ 2) witnessDJy y' := by
      have hterm : ∀ (p : Fin 2) (τ : Fin 3) (j : Fin 2),
          HasFDerivAt (fun z : Fin (2 * 3 * 2) → ℝ ↦
            (1 / 2 : ℝ) * (flatten.symm z p τ j - witnessTarget p τ j) ^ 2)
            ((witnessYStates p τ j - witnessTarget p τ j) •
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).comp
                ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ (Fin 2 → ℝ)) τ).comp
                  ((ContinuousLinearMap.proj (R := ℝ)
                    (φ := fun _ : Fin 2 ↦ Fin 3 → (Fin 2 → ℝ)) p).comp
                    flatten.symm.toContinuousLinearMap)))) y' := by
        intro p τ j
        let L : (Fin (2 * 3 * 2) → ℝ) →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).comp
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ (Fin 2 → ℝ)) τ).comp
              ((ContinuousLinearMap.proj (R := ℝ)
                (φ := fun _ : Fin 2 ↦ Fin 3 → (Fin 2 → ℝ)) p).comp
                flatten.symm.toContinuousLinearMap))
        have hL : HasFDerivAt (fun z ↦ L z - witnessTarget p τ j) L y' :=
          L.hasFDerivAt.sub_const (witnessTarget p τ j)
        have hsq_raw := hL.mul hL
        have hsq_eq : ((fun z ↦ L z - witnessTarget p τ j) *
            fun z ↦ L z - witnessTarget p τ j) =
            fun z ↦ (L z - witnessTarget p τ j) ^ 2 := by
          ext z
          simp [pow_two]
        have hsq_lin : (L y' - witnessTarget p τ j) • L + (L y' - witnessTarget p τ j) • L =
            (2 * (L y' - witnessTarget p τ j)) • L := by
          ext v
          simp
          ring
        rw [hsq_eq, hsq_lin] at hsq_raw
        have hhalf : HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * (L z - witnessTarget p τ j) ^ 2)
            ((1 / 2 : ℝ) • ((2 * (L y' - witnessTarget p τ j)) • L)) y' :=
          hsq_raw.const_smul (1 / 2 : ℝ)
        have hsmul : (1 / 2 : ℝ) • ((2 * (L y' - witnessTarget p τ j)) • L) =
            (witnessYStates p τ j - witnessTarget p τ j) • L := by
          ext v
          have hLy : L y' = witnessYStates p τ j := by simp [L, y']
          simp [hLy]
          ring
        rwa [hsmul] at hhalf
      have hsum : HasFDerivAt (fun z : Fin (2 * 3 * 2) → ℝ ↦
          ∑ p : Fin 2, ∑ τ : Fin 3, ∑ j : Fin 2,
            (1 / 2 : ℝ) * (flatten.symm z p τ j - witnessTarget p τ j) ^ 2) witnessDJy y' := by
        have hsum_raw : HasFDerivAt (fun z : Fin (2 * 3 * 2) → ℝ ↦
            ∑ p : Fin 2, ∑ τ : Fin 3, ∑ j : Fin 2,
              (1 / 2 : ℝ) * (flatten.symm z p τ j - witnessTarget p τ j) ^ 2)
            (∑ p : Fin 2, ∑ τ : Fin 3, ∑ j : Fin 2,
              (witnessYStates p τ j - witnessTarget p τ j) •
                ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).comp
                  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ (Fin 2 → ℝ)) τ).comp
                    ((ContinuousLinearMap.proj (R := ℝ)
                      (φ := fun _ : Fin 2 ↦ Fin 3 → (Fin 2 → ℝ)) p).comp
                      flatten.symm.toContinuousLinearMap)))) y' := by
          refine HasFDerivAt.fun_sum fun p _ ↦ HasFDerivAt.fun_sum fun τ _ ↦
            HasFDerivAt.fun_sum fun j _ ↦ hterm p τ j
        have hmap : (∑ p : Fin 2, ∑ τ : Fin 3, ∑ j : Fin 2,
            (witnessYStates p τ j - witnessTarget p τ j) •
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).comp
                ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ (Fin 2 → ℝ)) τ).comp
                  ((ContinuousLinearMap.proj (R := ℝ)
                    (φ := fun _ : Fin 2 ↦ Fin 3 → (Fin 2 → ℝ)) p).comp
                    flatten.symm.toContinuousLinearMap)))) = witnessDJy := by
          ext v
          simp [flatten, witnessDJy]
        rwa [hmap] at hsum_raw
      have hmul_sum : (fun z : Fin (2 * 3 * 2) → ℝ ↦
          (1 / 2 : ℝ) * ∑ p : Fin 2, ∑ τ : Fin 3, ∑ j : Fin 2,
            (flatten.symm z p τ j - witnessTarget p τ j) ^ 2) =
          fun z ↦ ∑ p : Fin 2, ∑ τ : Fin 3, ∑ j : Fin 2,
            (1 / 2 : ℝ) * (flatten.symm z p τ j - witnessTarget p τ j) ^ 2 := by
        ext z
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [Finset.mul_sum]
      rwa [hmul_sum]
    have hJu : HasFDerivAt (fun u : Fin 2 → ℝ ↦ ∑ j : Fin 2, witnessCu j * u j)
        witnessDJu witnessU := by
      have heq : (fun u : Fin 2 → ℝ ↦ ∑ j : Fin 2, witnessCu j * u j) = witnessDJu := by
        ext u
        simp [witnessDJu]
      rw [heq]
      exact witnessDJu.hasFDerivAt
    have hJy_fst : HasFDerivAt (fun p : (Fin (2 * 3 * 2) → ℝ) × (Fin 2 → ℝ) ↦
        (1 / 2 : ℝ) * ∑ p_1 : Fin 2, ∑ τ : Fin 3, ∑ j : Fin 2,
          (flatten.symm p.1 p_1 τ j - witnessTarget p_1 τ j) ^ 2)
        (witnessDJy.comp (ContinuousLinearMap.fst ℝ (Fin (2 * 3 * 2) → ℝ) (Fin 2 → ℝ)))
        (y', witnessU) :=
      HasFDerivAt.comp (f := Prod.fst) (y', witnessU) hJy
        (ContinuousLinearMap.fst ℝ (Fin (2 * 3 * 2) → ℝ) (Fin 2 → ℝ)).hasFDerivAt
    have hJu_snd : HasFDerivAt (fun p : (Fin (2 * 3 * 2) → ℝ) × (Fin 2 → ℝ) ↦
        ∑ j : Fin 2, witnessCu j * p.2 j)
        (witnessDJu.comp (ContinuousLinearMap.snd ℝ (Fin (2 * 3 * 2) → ℝ) (Fin 2 → ℝ)))
        (y', witnessU) :=
      HasFDerivAt.comp (f := Prod.snd) (y', witnessU) hJu
        (ContinuousLinearMap.snd ℝ (Fin (2 * 3 * 2) → ℝ) (Fin 2 → ℝ)).hasFDerivAt
    have hsum_J := hJy_fst.add hJu_snd
    have hcoprod : witnessDJy.comp (ContinuousLinearMap.fst ℝ (Fin (2 * 3 * 2) → ℝ) (Fin 2 → ℝ)) +
        witnessDJu.comp (ContinuousLinearMap.snd ℝ (Fin (2 * 3 * 2) → ℝ) (Fin 2 → ℝ)) =
        witnessDJy.coprod witnessDJu := by
      apply ContinuousLinearMap.ext
      rintro ⟨v, w⟩
      simp
    rw [hcoprod] at hsum_J
    have hJ_eq : ((fun p : (Fin (2 * 3 * 2) → ℝ) × (Fin 2 → ℝ) ↦
        (1 / 2 : ℝ) * ∑ p_1 : Fin 2, ∑ τ : Fin 3, ∑ j : Fin 2,
          (flatten.symm p.1 p_1 τ j - witnessTarget p_1 τ j) ^ 2) +
        fun p : (Fin (2 * 3 * 2) → ℝ) × (Fin 2 → ℝ) ↦ ∑ j : Fin 2, witnessCu j * p.2 j) =
        Function.uncurry witnessJ := by
      ext ⟨z, u⟩
      rfl
    rwa [hJ_eq] at hsum_J
  · have hB_aff : ∀ (z_flat : Fin (2 * 3 * 2) → ℝ) (u : Fin 2 → ℝ),
        witnessB z_flat u = witnessDBy z_flat + witnessDBu u + witnessB 0 0 := by
      intro z_flat u
      have hrhs : witnessDBy z_flat + witnessDBu u + witnessB 0 0 =
          flatten (blockBidiagForward witnessStepMatrix (flatten.symm z_flat) +
            witnessControlStep u +
            ensembleResidual witnessBPart witnessY0 (flatten.symm 0) 0) := by
        simp only [witnessB, witnessDBy, witnessDBu, ContinuousLinearMap.comp_apply,
          coe_blockBidiagForwardCLM, map_add]
        rfl
      rw [hrhs]
      refine congrArg flatten ?_
      ext p τ j
      by_cases hτ : τ.1 = 0
      · have hτ0 : τ = ⟨0, by decide⟩ := Fin.ext hτ
        rw [hτ0]
        simp only [Pi.add_apply]
        rw [blockBidiagForward_apply_zero]
        simp [witnessBPart, witnessControlStep]
        ring
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hτ
        have hkT : k + 1 < 3 := by omega
        have hτs : τ = ⟨k + 1, hkT⟩ := Fin.ext hk
        rw [hτs]
        simp only [Pi.add_apply]
        rw [blockBidiagForward_apply_succ]
        simp [witnessBPart, witnessControlStep]
        ring
    have hB_eq : Function.uncurry witnessB =
        fun p : (Fin (2 * 3 * 2) → ℝ) × (Fin 2 → ℝ) ↦
          (witnessDBy.coprod witnessDBu) p + witnessB 0 0 := by
      ext ⟨z_flat, u⟩ idx
      have h := congrFun (hB_aff z_flat u) idx
      simpa [Function.uncurry] using h
    rw [hB_eq]
    exact (witnessDBy.coprod witnessDBu).hasFDerivAt.add_const (witnessB 0 0)
  · refine ⟨?_, ?_, ?_⟩
    · have hres : ensembleResidual witnessBPart witnessY0 witnessYStates witnessU = 0 := by
        have hfwd := blockBidiagForward_blockBidiagForwardSolve witnessStepMatrix witnessR0
        ext p τ j
        have hp := congrFun (congrFun (congrFun hfwd p) τ) j
        by_cases hτ : τ.1 = 0
        · have hτ0 : τ = 0 := Fin.ext hτ
          subst hτ0
          simp only [ensembleResidual_apply, Fin.val_zero, ↓reduceDIte, witnessBPart,
            Pi.zero_apply, Pi.sub_apply, Pi.add_apply]
          have hfwd0 : witnessYStates p 0 j =
              witnessU j - witnessStepMatrix p 0 (witnessY0 p) j := by
            have hp0 : blockBidiagForward witnessStepMatrix witnessYStates p ⟨0, by decide⟩ j =
                witnessR0 p ⟨0, by decide⟩ j := hp
            rw [blockBidiagForward_apply_zero] at hp0
            simpa [witnessYStates, witnessR0] using hp0
          linarith
        · simp only [ensembleResidual_apply, hτ, ↓reduceDIte, witnessBPart,
            Pi.zero_apply, Pi.sub_apply, Pi.add_apply]
          have hfwdτ : witnessYStates p τ j +
              witnessStepMatrix p τ
                (witnessYStates p
                  ⟨τ.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hτ) Nat.one_pos) τ.2⟩) j =
              witnessU j := by
            obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hτ
            have hkT : k + 1 < 3 := by omega
            have hτs : τ = ⟨k + 1, hkT⟩ := Fin.ext hk
            have hpred :
                (⟨τ.1 - 1,
                  Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero hτ) Nat.one_pos) τ.2⟩ : Fin 3) =
                ⟨k, Nat.lt_of_succ_lt hkT⟩ :=
              Fin.ext (by simp [hk])
            rw [hτs] at hp
            rw [blockBidiagForward_apply_succ] at hp
            rw [hpred, hτs]
            simpa [witnessYStates, witnessR0, hτ] using hp
          linarith
      simp [flatten, witnessB, y', hres]
    · intro v_flat
      let v_states := flatten.symm v_flat
      have hadj_inner := inner_blockBidiagForward_eq_inner_blockBidiagBackward
        witnessStepMatrix witnessLamStates v_states
      have hbwd : blockBidiagBackward witnessStepMatrix witnessLamStates = witnessGAdj :=
        blockBidiagBackward_blockBidiagBackwardSolve witnessStepMatrix witnessGAdj
      have hsum_flat : ∑ i : Fin (2 * 3 * 2), lam' i * witnessDBy v_flat i =
          ∑ p : Fin 2, ∑ τ : Fin 3, ∑ j : Fin 2,
            witnessLamStates p τ j * blockBidiagForward witnessStepMatrix v_states p τ j := by
        have heq_sum : ∑ i : Fin (2 * 3 * 2), lam' i * witnessDBy v_flat i =
            ∑ ptj : (Fin 2 × Fin 3) × Fin 2,
              witnessLamStates ptj.1.1 ptj.1.2 ptj.2 *
                blockBidiagForward witnessStepMatrix v_states ptj.1.1 ptj.1.2 ptj.2 :=
          Fintype.sum_equiv (particleIndexEquiv 2 3 2).symm _ _ fun _ ↦ rfl
        rw [heq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [hsum_flat, hadj_inner, hbwd]
      have hdJy_val : witnessDJy v_flat =
          ∑ p : Fin 2, ∑ τ : Fin 3, ∑ j : Fin 2, -witnessGAdj p τ j * v_states p τ j := by
        simp [flatten, witnessDJy, v_states, witnessTarget]
      rw [hdJy_val, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun τ _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      ring
    · intro w
      have hsum_flat : ∑ i : Fin (2 * 3 * 2), lam' i * witnessDBu w i =
          - ∑ j : Fin 2, witnessCu j * w j := by
        have heq_sum : ∑ i : Fin (2 * 3 * 2), lam' i * witnessDBu w i =
            ∑ ptj : (Fin 2 × Fin 3) × Fin 2,
              witnessLamStates ptj.1.1 ptj.1.2 ptj.2 * (- w ptj.2) :=
          Fintype.sum_equiv (particleIndexEquiv 2 3 2).symm _ _ fun _ ↦ rfl
        rw [heq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
        calc
          ∑ x : Fin 2, ∑ y : Fin 3, ∑ z : Fin 2, witnessLamStates x y z * (-w z)
            = ∑ x : Fin 2, ∑ z : Fin 2, ∑ y : Fin 3, -(witnessLamStates x y z * w z) := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
                ring
          _ = ∑ z : Fin 2, ∑ x : Fin 2, ∑ y : Fin 3, -(witnessLamStates x y z * w z) :=
                Finset.sum_comm
          _ = - ∑ z : Fin 2, witnessCu z * w z := by
                simp_rw [Finset.sum_neg_distrib]
                congr 1
                refine Finset.sum_congr rfl fun z _ ↦ ?_
                simp_rw [← Finset.sum_mul]
                rfl
      have hdJu_val : witnessDJu w = ∑ j : Fin 2, witnessCu j * w j := rfl
      linarith

end Papers.arxiv_2302_02778
