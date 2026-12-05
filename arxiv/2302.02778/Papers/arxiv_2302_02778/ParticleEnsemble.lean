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
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Particle Ensemble Dynamics and Block-Bidiagonal Substitution

This module formalizes the time-discretized independent particle ensemble formulation, global and
local piecewise-affine linearization, block-lower-bidiagonal forward substitution, transposed
block-upper-bidiagonal backward substitution, and exact inner-product adjoint pairing from Section 2
of Emil Løvbak, Frédéric Blondeel, Adam Lee, Lander Vanroye, Andreas Van Barel, and Giovanni
Samaey, *Reversible random number generation for adjoint Monte Carlo simulation of the heat
equation* (`arXiv:2302.02778`).

## Main declarations

- `ParticleTrajectory`, `ParticleStates`, `fullTrajectory`, and `ensembleResidual`:
  time-discretized independent particle ensemble dynamics $\{Y_{p,\tau}\}$ and step residual
  aggregation $B_{p,\tau+1}(Y_{p,\tau+1}, Y_{p,\tau}; u)$.
- `euclideanAdjoint` and `inner_eq_inner_euclideanAdjoint`: finite-dimensional Euclidean operator
  transpose and inner-product identity.
- `blockBidiagForward`, `blockBidiagForwardCLM`, `ensembleResidual_affine_eq`,
  `ensembleResidual_local_affine_eq`, and `hasFDerivAt_ensembleResidual_of_affine`:
  block-lower-bidiagonal Jacobian operator and exact global and local linearization around a
  solution trajectory.
- `blockBidiagForwardSolve`, `blockBidiagForward_eq_iff`, and `blockBidiagForward_injective`:
  forward-in-time substitution solver and unique solvability.
- `blockBidiagBackward`, `blockBidiagBackwardCLM`, `blockBidiagBackwardSolve`,
  `inner_blockBidiagForward_eq_inner_blockBidiagBackward`, `blockBidiagBackward_eq_iff`, and
  `blockBidiagBackward_injective`: transposed block-upper-bidiagonal backward substitution,
  exact Euclidean adjoint duality with forward substitution, and unique solvability.

## Source correspondence

- Time-discretized particle ensemble $\{Y_{p,\tau}\}_{p=1}^P$ and step system
  $B_{p,\tau+1}(Y_{p,\tau+1}, Y_{p,\tau}; \hat{u}) = 0$: Section 2, eqs. (8)--(9)
  (`Loevbak.tex`, lines 153--160).
- Global and local piecewise-linear Jacobian factorization and forward/backward substitution:
  Section 2, eq. (10) and prose (`Loevbak.tex`, lines 161--169).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_02778

/-! ### Time-Discretized Particle Ensemble and Linearization -/

/-- Full particle ensemble trajectories $\{Y_{p,\tau}\}$ for `P` particles over `T + 1` time
indices `0, ..., T` in `ℝ^d`. -/
abbrev ParticleTrajectory (P T d : ℕ) := Fin P → Fin (T + 1) → (Fin d → ℝ)

/-- Dynamic particle ensemble states $\{Y_{p,\tau}\}$ for `P` particles over `T` active time
steps `1, ..., T` (zero-indexed by `Fin T`) in `ℝ^d`. -/
abbrev ParticleStates (P T d : ℕ) := Fin P → Fin T → (Fin d → ℝ)

/-- Assemble a full particle trajectory in `ParticleTrajectory P T d` from initial states
`y₀ : Fin P → (Fin d → ℝ)` at time `0` and dynamic states `y : ParticleStates P T d` at steps
`1, ..., T`. -/
def fullTrajectory {P T d : ℕ}
    (y₀ : Fin P → (Fin d → ℝ)) (y : ParticleStates P T d) : ParticleTrajectory P T d :=
  fun p t ↦
    if h : t.1 = 0 then y₀ p
    else
      y p ⟨t.1 - 1,
        Nat.sub_lt_left_of_lt_add (Nat.pos_of_ne_zero h)
          (Nat.lt_of_lt_of_eq t.2 (Nat.add_comm T 1))⟩

/-- Initial time value of `fullTrajectory`. -/
@[simp, grind =]
theorem fullTrajectory_zero {P T d : ℕ}
    (y₀ : Fin P → (Fin d → ℝ)) (y : ParticleStates P T d) (p : Fin P) :
    fullTrajectory y₀ y p 0 = y₀ p := by
  simp [fullTrajectory]

/-- Positive-time value of `fullTrajectory`. -/
@[simp, grind =]
theorem fullTrajectory_succ {P T d : ℕ}
    (y₀ : Fin P → (Fin d → ℝ)) (y : ParticleStates P T d) (p : Fin P) (τ : Fin T) :
    fullTrajectory y₀ y p τ.succ = y p τ := by
  simp [fullTrajectory]

/-- Time-discretized particle ensemble residual aggregating independent particle step equations
$B_{p,\tau+1}(Y_{p,\tau+1}, Y_{p,\tau}; u)$ across `p : Fin P` and `τ : Fin T`, using `y₀ p` as
the initial state at `τ = 0`. -/
def ensembleResidual {P T d β : ℕ}
    (B : Fin P → Fin T → (Fin d → ℝ) → (Fin d → ℝ) → (Fin β → ℝ) → (Fin d → ℝ))
    (y₀ : Fin P → (Fin d → ℝ))
    (y : ParticleStates P T d)
    (u : Fin β → ℝ) : ParticleStates P T d :=
  fun p τ ↦
    B p τ (y p τ)
      (if h : τ.1 = 0 then y₀ p
       else
         y p ⟨τ.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos) τ.2⟩)
      u

/-- Unfolding identity for `ensembleResidual`. -/
theorem ensembleResidual_def {P T d β : ℕ}
    (B : Fin P → Fin T → (Fin d → ℝ) → (Fin d → ℝ) → (Fin β → ℝ) → (Fin d → ℝ))
    (y₀ : Fin P → (Fin d → ℝ)) :
    ensembleResidual B y₀ = fun y u p τ ↦
      B p τ (y p τ)
        (if h : τ.1 = 0 then y₀ p
         else
           y p ⟨τ.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos) τ.2⟩)
        u := rfl

/-- Pointwise evaluation of `ensembleResidual`. -/
@[simp, grind =]
theorem ensembleResidual_apply {P T d β : ℕ}
    (B : Fin P → Fin T → (Fin d → ℝ) → (Fin d → ℝ) → (Fin β → ℝ) → (Fin d → ℝ))
    (y₀ : Fin P → (Fin d → ℝ)) (y : ParticleStates P T d) (u : Fin β → ℝ)
    (p : Fin P) (τ : Fin T) :
    ensembleResidual B y₀ y u p τ =
      B p τ (y p τ)
        (if h : τ.1 = 0 then y₀ p
         else
           y p ⟨τ.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos) τ.2⟩)
        u := rfl

/-- Evaluation of `ensembleResidual` in terms of `fullTrajectory`. -/
theorem ensembleResidual_eq_fullTrajectory {P T d β : ℕ}
    (B : Fin P → Fin T → (Fin d → ℝ) → (Fin d → ℝ) → (Fin β → ℝ) → (Fin d → ℝ))
    (y₀ : Fin P → (Fin d → ℝ)) (y : ParticleStates P T d) (u : Fin β → ℝ)
    (p : Fin P) (τ : Fin T) :
    ensembleResidual B y₀ y u p τ =
      B p τ (fullTrajectory y₀ y p τ.succ) (fullTrajectory y₀ y p τ.castSucc) u := by
  by_cases h : τ.1 = 0
  · have hcast : τ.castSucc = 0 := Fin.ext h
    simp [ensembleResidual, h, hcast]
  · simp [ensembleResidual, fullTrajectory, h]

/-- Standard Euclidean transpose (adjoint) of a continuous linear operator on `Fin d → ℝ`. -/
noncomputable def euclideanAdjoint {d : ℕ} (M : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x j ↦ ∑ k : Fin d, x k * M (Pi.single j 1) k
      map_add' := fun x₁ x₂ ↦ by
        ext j
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext j
        simp [mul_assoc, Finset.mul_sum] }

/-- Coordinate evaluation of `euclideanAdjoint`. -/
@[simp, grind =]
theorem euclideanAdjoint_apply {d : ℕ} (M : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (x : Fin d → ℝ) (j : Fin d) :
    euclideanAdjoint M x j = ∑ k : Fin d, x k * M (Pi.single j 1) k := rfl

/-- Exact Euclidean inner-product adjoint identity for `euclideanAdjoint`. -/
theorem inner_eq_inner_euclideanAdjoint {d : ℕ} (M : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (x y : Fin d → ℝ) :
    ∑ k : Fin d, x k * M y k = ∑ j : Fin d, euclideanAdjoint M x j * y j := by
  have hy : y = ∑ j : Fin d, y j • Pi.single j (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  have hMy : M y = ∑ j : Fin d, y j • M (Pi.single j (1 : ℝ)) := by
    conv_lhs => rw [hy]
    simp [map_sum, map_smul]
  calc
    ∑ k : Fin d, x k * M y k
      = ∑ k : Fin d, x k * ∑ j : Fin d, y j * M (Pi.single j (1 : ℝ)) k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hMy]
          simp [Finset.sum_apply, smul_eq_mul]
    _ = ∑ k : Fin d, ∑ j : Fin d, x k * (y j * M (Pi.single j (1 : ℝ)) k) := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum ..
    _ = ∑ j : Fin d, ∑ k : Fin d, x k * (y j * M (Pi.single j (1 : ℝ)) k) :=
          Finset.sum_comm
    _ = ∑ j : Fin d, (∑ k : Fin d, x k * M (Pi.single j (1 : ℝ)) k) * y j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
    _ = ∑ j : Fin d, euclideanAdjoint M x j * y j := rfl

/-- Block-diagonal (in particle `p`) and block-lower-bidiagonal (in time `τ`) linear operator
with identity diagonal blocks and sub-diagonal blocks `C p τ`. -/
def blockBidiagForward {P T d : ℕ}
    (C : Fin P → Fin T → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)))
    (v : ParticleStates P T d) : ParticleStates P T d :=
  fun p τ ↦
    if h : τ.1 = 0 then v p τ
    else
      v p τ +
        C p τ (v p ⟨τ.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos) τ.2⟩)

/-- Unfolding identity for `blockBidiagForward`. -/
theorem blockBidiagForward_def {P T d : ℕ}
    (C : Fin P → Fin T → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ))) :
    blockBidiagForward C = fun v p τ ↦
      if h : τ.1 = 0 then v p τ
      else
        v p τ +
          C p τ
            (v p ⟨τ.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos) τ.2⟩) :=
  rfl

/-- Initial time step evaluation of `blockBidiagForward`. -/
@[simp, grind =]
theorem blockBidiagForward_apply_zero {P T d : ℕ}
    (C : Fin P → Fin T → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)))
    (v : ParticleStates P T d) (p : Fin P) (h : 0 < T) :
    blockBidiagForward C v p ⟨0, h⟩ = v p ⟨0, h⟩ := by
  simp [blockBidiagForward]

/-- Subsequent time step evaluation of `blockBidiagForward`. -/
@[simp, grind =]
theorem blockBidiagForward_apply_succ {P T d : ℕ}
    (C : Fin P → Fin T → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)))
    (v : ParticleStates P T d) (p : Fin P) (k : ℕ) (hk : k + 1 < T) :
    blockBidiagForward C v p ⟨k + 1, hk⟩ =
      v p ⟨k + 1, hk⟩ + C p ⟨k + 1, hk⟩ (v p ⟨k, Nat.lt_of_succ_lt hk⟩) := by
  simp [blockBidiagForward]

/-- Continuous linear map packaging `blockBidiagForward`. -/
noncomputable def blockBidiagForwardCLM {P T d : ℕ}
    (C : Fin P → Fin T → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ))) :
    ParticleStates P T d →L[ℝ] ParticleStates P T d :=
  LinearMap.toContinuousLinearMap
    { toFun := blockBidiagForward C
      map_add' := fun v₁ v₂ ↦ by
        ext p τ j
        by_cases h : τ.1 = 0
        · simp [blockBidiagForward, h]
        · simp [blockBidiagForward, h, add_assoc, add_left_comm]
      map_smul' := fun c v ↦ by
        ext p τ j
        by_cases h : τ.1 = 0
        · simp [blockBidiagForward, h]
        · simp [blockBidiagForward, h, mul_add] }

/-- Coercion of `blockBidiagForwardCLM` to a function equals `blockBidiagForward`. -/
@[simp, grind =]
theorem coe_blockBidiagForwardCLM {P T d : ℕ}
    (C : Fin P → Fin T → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ))) :
    (blockBidiagForwardCLM C : ParticleStates P T d → ParticleStates P T d) =
      blockBidiagForward C := rfl

/-- Exact global difference identity for `ensembleResidual` when each step operator `B p τ` is
affine in `(y_{p,τ+1}, y_{p,τ})` with identity diagonal block and sub-diagonal block `C p τ`. -/
theorem ensembleResidual_affine_diff {P T d β : ℕ}
    (B : Fin P → Fin T → (Fin d → ℝ) → (Fin d → ℝ) → (Fin β → ℝ) → (Fin d → ℝ))
    (C : Fin P → Fin T → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)))
    (b : Fin P → Fin T → (Fin d → ℝ))
    (y₀ : Fin P → (Fin d → ℝ))
    (y y' : ParticleStates P T d) (u' : Fin β → ℝ)
    (hAff : ∀ p τ y_next y_prev, B p τ y_next y_prev u' = y_next + C p τ y_prev + b p τ) :
    ensembleResidual B y₀ y u' - ensembleResidual B y₀ y' u' =
      blockBidiagForward C (y - y') := by
  ext p τ j
  by_cases h : τ.1 = 0
  · simp [ensembleResidual, blockBidiagForward, h, hAff]
  · simp only [Pi.sub_apply, ensembleResidual_apply, h, ↓reduceDIte, hAff,
      blockBidiagForward, map_sub, Pi.add_apply]
    abel

/-- Exact global linearization of `ensembleResidual` around a solution `y'` when each step
operator `B p τ` is affine in `(y_{p,τ+1}, y_{p,τ})`. -/
theorem ensembleResidual_affine_eq {P T d β : ℕ}
    (B : Fin P → Fin T → (Fin d → ℝ) → (Fin d → ℝ) → (Fin β → ℝ) → (Fin d → ℝ))
    (C : Fin P → Fin T → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)))
    (b : Fin P → Fin T → (Fin d → ℝ))
    (y₀ : Fin P → (Fin d → ℝ))
    (y y' : ParticleStates P T d) (u' : Fin β → ℝ)
    (hAff : ∀ p τ y_next y_prev, B p τ y_next y_prev u' = y_next + C p τ y_prev + b p τ)
    (hy' : ensembleResidual B y₀ y' u' = 0) :
    ensembleResidual B y₀ y u' = blockBidiagForward C (y - y') := by
  have hdiff := ensembleResidual_affine_diff B C b y₀ y y' u' hAff
  rwa [hy', sub_zero] at hdiff

private lemma fullTrajectory_castSucc_of_ne_zero {P T d : ℕ}
    (y₀ : Fin P → (Fin d → ℝ)) (y : ParticleStates P T d) (p : Fin P) (τ : Fin T)
    (h : τ.1 ≠ 0) :
    fullTrajectory y₀ y p τ.castSucc =
      y p ⟨τ.1 - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos) τ.2⟩ := by
  simp [fullTrajectory, h]

/-- Exact local-region linearization of `ensembleResidual` around a solution `y'` when `B` is
piecewise linear on a region `U` of ensemble trajectories containing `y` and `y'`. -/
theorem ensembleResidual_local_affine_eq {P T d β : ℕ}
    (B : Fin P → Fin T → (Fin d → ℝ) → (Fin d → ℝ) → (Fin β → ℝ) → (Fin d → ℝ))
    (C : Fin P → Fin T → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)))
    (b : Fin P → Fin T → (Fin d → ℝ))
    (y₀ : Fin P → (Fin d → ℝ))
    (U : Set (ParticleStates P T d))
    (y y' : ParticleStates P T d) (u' : Fin β → ℝ)
    (hy : y ∈ U) (hy' : y' ∈ U)
    (hAff : ∀ z ∈ U, ∀ p τ,
      B p τ (fullTrajectory y₀ z p τ.succ) (fullTrajectory y₀ z p τ.castSucc) u' =
        fullTrajectory y₀ z p τ.succ + C p τ (fullTrajectory y₀ z p τ.castSucc) + b p τ)
    (hsol : ensembleResidual B y₀ y' u' = 0) :
    ensembleResidual B y₀ y u' = blockBidiagForward C (y - y') := by
  have hdiff : ensembleResidual B y₀ y u' - ensembleResidual B y₀ y' u' =
      blockBidiagForward C (y - y') := by
    ext p τ j
    simp only [Pi.sub_apply]
    rw [ensembleResidual_eq_fullTrajectory B y₀ y u' p τ,
      ensembleResidual_eq_fullTrajectory B y₀ y' u' p τ,
      hAff y hy p τ, hAff y' hy' p τ]
    by_cases h : τ.1 = 0
    · have hcast : τ.castSucc = 0 := Fin.ext h
      simp [blockBidiagForward, h, hcast]
    · rw [fullTrajectory_succ, fullTrajectory_succ,
        fullTrajectory_castSucc_of_ne_zero y₀ y p τ h,
        fullTrajectory_castSucc_of_ne_zero y₀ y' p τ h]
      simp only [blockBidiagForward, h, ↓reduceDIte, Pi.sub_apply, map_sub, Pi.add_apply]
      abel
  rwa [hsol, sub_zero] at hdiff

/-- For an affine step operator, the Fréchet derivative of `y ↦ ensembleResidual B y₀ y u'` at
any state `y'` is `blockBidiagForwardCLM C`. -/
theorem hasFDerivAt_ensembleResidual_of_affine {P T d β : ℕ}
    (B : Fin P → Fin T → (Fin d → ℝ) → (Fin d → ℝ) → (Fin β → ℝ) → (Fin d → ℝ))
    (C : Fin P → Fin T → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)))
    (b : Fin P → Fin T → (Fin d → ℝ))
    (y₀ : Fin P → (Fin d → ℝ))
    (y' : ParticleStates P T d) (u' : Fin β → ℝ)
    (hAff : ∀ p τ y_next y_prev, B p τ y_next y_prev u' = y_next + C p τ y_prev + b p τ) :
    HasFDerivAt (fun z ↦ ensembleResidual B y₀ z u') (blockBidiagForwardCLM C) y' := by
  have heq : (fun z ↦ ensembleResidual B y₀ z u') =
      fun z ↦ blockBidiagForwardCLM C z +
        (ensembleResidual B y₀ y' u' - blockBidiagForwardCLM C y') := by
    ext z p τ j
    have hdiff := congrFun (congrFun (congrFun
      (ensembleResidual_affine_diff B C b y₀ z y' u' hAff) p) τ) j
    simp only [Pi.sub_apply] at hdiff
    simp only [Pi.add_apply, Pi.sub_apply, coe_blockBidiagForwardCLM]
    have hlin : blockBidiagForward C (z - y') p τ j =
        blockBidiagForward C z p τ j - blockBidiagForward C y' p τ j := by
      have hmap := congrFun (congrFun (congrFun
        ((blockBidiagForwardCLM C).map_sub z y') p) τ) j
      simpa [coe_blockBidiagForwardCLM] using hmap
    linarith
  rw [heq]
  exact (blockBidiagForwardCLM C).hasFDerivAt.add_const _

/-! ### Forward and Transposed Backward Block-Bidiagonal Substitution -/

/-- Forward substitution solver for `blockBidiagForward C v = r`, marching forward in time
`τ = 0, ..., T - 1` independently for each particle `p`. -/
def blockBidiagForwardSolve {P T d : ℕ}
    (C : Fin P → Fin T → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)))
    (r : ParticleStates P T d) : ParticleStates P T d :=
  fun p τ ↦
    Nat.rec
      (motive := fun _ ↦ Fin d → ℝ)
      (if h : 0 < T then r p ⟨0, h⟩ else 0)
      (fun k prev ↦
        if h : k + 1 < T then r p ⟨k + 1, h⟩ - C p ⟨k + 1, h⟩ prev else 0)
      τ.1

private lemma blockBidiagForwardSolve_zero {P T d : ℕ}
    (C : Fin P → Fin T → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)))
    (r : ParticleStates P T d) (p : Fin P) (h : 0 < T) :
    blockBidiagForwardSolve C r p ⟨0, h⟩ = r p ⟨0, h⟩ := by
  simp [blockBidiagForwardSolve, h]

private lemma blockBidiagForwardSolve_succ {P T d : ℕ}
    (C : Fin P → Fin T → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)))
    (r : ParticleStates P T d) (p : Fin P) (k : ℕ) (hk : k + 1 < T) :
    blockBidiagForwardSolve C r p ⟨k + 1, hk⟩ =
      r p ⟨k + 1, hk⟩ -
        C p ⟨k + 1, hk⟩ (blockBidiagForwardSolve C r p ⟨k, Nat.lt_of_succ_lt hk⟩) := by
  simp [blockBidiagForwardSolve, hk]

/-- Forward substitution solves `blockBidiagForward C v = r`. -/
theorem blockBidiagForward_blockBidiagForwardSolve {P T d : ℕ}
    (C : Fin P → Fin T → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)))
    (r : ParticleStates P T d) :
    blockBidiagForward C (blockBidiagForwardSolve C r) = r := by
  ext p τ j
  by_cases h : τ.1 = 0
  · have h0 : 0 < T := h ▸ τ.2
    have hτ : τ = ⟨0, h0⟩ := Fin.ext h
    subst hτ
    rw [blockBidiagForward_apply_zero, blockBidiagForwardSolve_zero]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h
    have hkT : k + 1 < T := by
      rw [← Nat.succ_eq_add_one, ← hk]
      exact τ.2
    have hτ : τ = ⟨k + 1, hkT⟩ := Fin.ext hk
    subst hτ
    rw [blockBidiagForward_apply_succ, blockBidiagForwardSolve_succ]
    simp

/-- Forward substitution recovers `v` from `blockBidiagForward C v`. -/
theorem blockBidiagForwardSolve_blockBidiagForward {P T d : ℕ}
    (C : Fin P → Fin T → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)))
    (v : ParticleStates P T d) :
    blockBidiagForwardSolve C (blockBidiagForward C v) = v := by
  have haux : ∀ (p : Fin P) (k : ℕ) (hk : k < T),
      blockBidiagForwardSolve C (blockBidiagForward C v) p ⟨k, hk⟩ = v p ⟨k, hk⟩ := by
    intro p k
    induction k with
    | zero =>
        intro hk
        rw [blockBidiagForwardSolve_zero, blockBidiagForward_apply_zero]
    | succ k ih =>
        intro hk
        have hk' : k < T := Nat.lt_of_succ_lt hk
        rw [blockBidiagForwardSolve_succ, ih hk', blockBidiagForward_apply_succ]
        simp
  ext p τ j
  have hτ : (⟨τ.1, τ.2⟩ : Fin T) = τ := Fin.ext rfl
  rw [← hτ]
  exact congrFun (haux p τ.1 τ.2) j

/-- Characterization of solutions to `blockBidiagForward C v = r` via `blockBidiagForwardSolve`. -/
theorem blockBidiagForward_eq_iff {P T d : ℕ}
    (C : Fin P → Fin T → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)))
    (v r : ParticleStates P T d) :
    blockBidiagForward C v = r ↔ v = blockBidiagForwardSolve C r := by
  constructor
  · rintro rfl
    exact (blockBidiagForwardSolve_blockBidiagForward C v).symm
  · rintro rfl
    exact blockBidiagForward_blockBidiagForwardSolve C r

/-- Injectivity (unique solvability) of `blockBidiagForward C`. -/
theorem blockBidiagForward_injective {P T d : ℕ}
    (C : Fin P → Fin T → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ))) :
    Function.Injective (blockBidiagForward C) := by
  intro v₁ v₂ h
  have h1 := blockBidiagForwardSolve_blockBidiagForward C v₁
  have h2 := blockBidiagForwardSolve_blockBidiagForward C v₂
  rw [← h1, ← h2, h]

/-- Block-diagonal (in particle `p`) and block-upper-bidiagonal (in time `τ`) transpose of
`blockBidiagForward`. -/
noncomputable def blockBidiagBackward {P T d : ℕ}
    (C : Fin P → Fin T → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)))
    (lam : ParticleStates P T d) : ParticleStates P T d :=
  fun p τ ↦
    if h : τ.1 + 1 < T then
      lam p τ + euclideanAdjoint (C p ⟨τ.1 + 1, h⟩) (lam p ⟨τ.1 + 1, h⟩)
    else lam p τ

/-- Unfolding identity for `blockBidiagBackward`. -/
theorem blockBidiagBackward_def {P T d : ℕ}
    (C : Fin P → Fin T → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ))) :
    blockBidiagBackward C = fun lam p τ ↦
      if h : τ.1 + 1 < T then
        lam p τ + euclideanAdjoint (C p ⟨τ.1 + 1, h⟩) (lam p ⟨τ.1 + 1, h⟩)
      else lam p τ := rfl

/-- Interior time step evaluation of `blockBidiagBackward`. -/
@[simp, grind =]
theorem blockBidiagBackward_apply_castSucc {P T d : ℕ}
    (C : Fin P → Fin (T + 1) → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)))
    (lam : ParticleStates P (T + 1) d) (p : Fin P) (τ : Fin T) :
    blockBidiagBackward C lam p τ.castSucc =
      lam p τ.castSucc + euclideanAdjoint (C p τ.succ) (lam p τ.succ) := by
  have h : τ.castSucc.1 + 1 < T + 1 := Nat.succ_lt_succ τ.2
  have hsucc : (⟨τ.castSucc.1 + 1, h⟩ : Fin (T + 1)) = τ.succ := Fin.ext rfl
  simp only [blockBidiagBackward, h, ↓reduceDIte, hsucc]

/-- Final time step evaluation of `blockBidiagBackward`. -/
@[simp, grind =]
theorem blockBidiagBackward_apply_last {P T d : ℕ}
    (C : Fin P → Fin (T + 1) → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)))
    (lam : ParticleStates P (T + 1) d) (p : Fin P) :
    blockBidiagBackward C lam p (Fin.last T) = lam p (Fin.last T) := by
  simp [blockBidiagBackward]

/-- Continuous linear map packaging `blockBidiagBackward`. -/
noncomputable def blockBidiagBackwardCLM {P T d : ℕ}
    (C : Fin P → Fin T → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ))) :
    ParticleStates P T d →L[ℝ] ParticleStates P T d :=
  LinearMap.toContinuousLinearMap
    { toFun := blockBidiagBackward C
      map_add' := fun lam₁ lam₂ ↦ by
        ext p τ j
        by_cases h : τ.1 + 1 < T
        · simp [blockBidiagBackward, h, add_assoc, add_left_comm]
        · simp [blockBidiagBackward, h]
      map_smul' := fun c lam ↦ by
        ext p τ j
        by_cases h : τ.1 + 1 < T
        · simp [blockBidiagBackward, h, mul_add]
        · simp [blockBidiagBackward, h] }

/-- Coercion of `blockBidiagBackwardCLM` to a function equals `blockBidiagBackward`. -/
@[simp, grind =]
theorem coe_blockBidiagBackwardCLM {P T d : ℕ}
    (C : Fin P → Fin T → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ))) :
    (blockBidiagBackwardCLM C : ParticleStates P T d → ParticleStates P T d) =
      blockBidiagBackward C := rfl

/-- Exact discrete adjoint pairing between `blockBidiagForward` and `blockBidiagBackward` with
respect to the standard Euclidean inner product on `ParticleStates P T d`. -/
theorem inner_blockBidiagForward_eq_inner_blockBidiagBackward {P T d : ℕ}
    (C : Fin P → Fin T → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)))
    (lam v : ParticleStates P T d) :
    ∑ p : Fin P, ∑ τ : Fin T, ∑ j : Fin d, lam p τ j * blockBidiagForward C v p τ j =
      ∑ p : Fin P, ∑ τ : Fin T, ∑ j : Fin d, blockBidiagBackward C lam p τ j * v p τ j := by
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  cases T with
  | zero =>
      simp
  | succ T' =>
      have hF : ∑ τ : Fin (T' + 1), ∑ j : Fin d,
          lam p τ j * blockBidiagForward C v p τ j =
          (∑ τ : Fin (T' + 1), ∑ j : Fin d, lam p τ j * v p τ j) +
          ∑ σ : Fin T', ∑ j : Fin d,
            euclideanAdjoint (C p σ.succ) (lam p σ.succ) j * v p σ.castSucc j := by
        rw [Fin.sum_univ_succ]
        have h0 : ∑ j : Fin d, lam p 0 j * blockBidiagForward C v p 0 j =
            ∑ j : Fin d, lam p 0 j * v p 0 j := by
          simp [blockBidiagForward]
        have hsucc : ∑ σ : Fin T', ∑ j : Fin d,
            lam p σ.succ j * blockBidiagForward C v p σ.succ j =
            (∑ σ : Fin T', ∑ j : Fin d, lam p σ.succ j * v p σ.succ j) +
            ∑ σ : Fin T', ∑ j : Fin d,
              euclideanAdjoint (C p σ.succ) (lam p σ.succ) j * v p σ.castSucc j := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          have hfwd_succ : blockBidiagForward C v p σ.succ =
              v p σ.succ + C p σ.succ (v p σ.castSucc) := by
            have hcast : (⟨σ.1, Nat.lt_of_succ_lt σ.succ.2⟩ : Fin (T' + 1)) = σ.castSucc :=
              Fin.ext rfl
            have hsucc_eq : σ.succ = ⟨σ.1 + 1, Nat.succ_lt_succ σ.2⟩ := rfl
            rw [hsucc_eq, blockBidiagForward_apply_succ, hcast]
          have hadj := inner_eq_inner_euclideanAdjoint (C p σ.succ) (lam p σ.succ) (v p σ.castSucc)
          calc
            ∑ j : Fin d, lam p σ.succ j * blockBidiagForward C v p σ.succ j
              = ∑ j : Fin d, (lam p σ.succ j * v p σ.succ j +
                  lam p σ.succ j * C p σ.succ (v p σ.castSucc) j) := by
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [hfwd_succ]
                  simp only [Pi.add_apply]
                  ring
            _ = (∑ j : Fin d, lam p σ.succ j * v p σ.succ j) +
                  ∑ j : Fin d, lam p σ.succ j * C p σ.succ (v p σ.castSucc) j :=
                  Finset.sum_add_distrib
            _ = (∑ j : Fin d, lam p σ.succ j * v p σ.succ j) +
                  ∑ j : Fin d,
                    euclideanAdjoint (C p σ.succ) (lam p σ.succ) j * v p σ.castSucc j := by
                  rw [hadj]
        rw [h0, hsucc, ← add_assoc]
        congr 1
        exact (Fin.sum_univ_succ fun τ ↦ ∑ j : Fin d, lam p τ j * v p τ j).symm
      have hB : ∑ τ : Fin (T' + 1), ∑ j : Fin d,
          blockBidiagBackward C lam p τ j * v p τ j =
          (∑ τ : Fin (T' + 1), ∑ j : Fin d, lam p τ j * v p τ j) +
          ∑ σ : Fin T', ∑ j : Fin d,
            euclideanAdjoint (C p σ.succ) (lam p σ.succ) j * v p σ.castSucc j := by
        rw [Fin.sum_univ_castSucc]
        have hlast : ∑ j : Fin d,
            blockBidiagBackward C lam p (Fin.last T') j * v p (Fin.last T') j =
            ∑ j : Fin d, lam p (Fin.last T') j * v p (Fin.last T') j := by
          simp
        have hcast : ∑ σ : Fin T', ∑ j : Fin d,
            blockBidiagBackward C lam p σ.castSucc j * v p σ.castSucc j =
            (∑ σ : Fin T', ∑ j : Fin d, lam p σ.castSucc j * v p σ.castSucc j) +
            ∑ σ : Fin T', ∑ j : Fin d,
              euclideanAdjoint (C p σ.succ) (lam p σ.succ) j * v p σ.castSucc j := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          calc
            ∑ j : Fin d, blockBidiagBackward C lam p σ.castSucc j * v p σ.castSucc j
              = ∑ j : Fin d, (lam p σ.castSucc j * v p σ.castSucc j +
                  euclideanAdjoint (C p σ.succ) (lam p σ.succ) j * v p σ.castSucc j) := by
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  simp [add_mul]
            _ = (∑ j : Fin d, lam p σ.castSucc j * v p σ.castSucc j) +
                  ∑ j : Fin d,
                    euclideanAdjoint (C p σ.succ) (lam p σ.succ) j * v p σ.castSucc j :=
                  Finset.sum_add_distrib
        rw [hlast, hcast, add_right_comm]
        congr 1
        exact (Fin.sum_univ_castSucc fun τ ↦ ∑ j : Fin d, lam p τ j * v p τ j).symm
      rw [hF, hB]

/-- Backward substitution solver for `blockBidiagBackward C lam = g`, marching backward in
time `τ = T - 1, ..., 0` independently for each particle `p`. -/
noncomputable def blockBidiagBackwardSolve {P T d : ℕ}
    (C : Fin P → Fin T → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)))
    (g : ParticleStates P T d) : ParticleStates P T d :=
  fun p τ ↦
    Nat.rec
      (motive := fun _ ↦ Fin d → ℝ)
      (if h : T - 1 < T then g p ⟨T - 1, h⟩ else 0)
      (fun m next ↦
        if h : T - 1 - (m + 1) < T ∧ T - 1 - m < T then
          g p ⟨T - 1 - (m + 1), h.1⟩ -
            euclideanAdjoint (C p ⟨T - 1 - m, h.2⟩) next
        else 0)
      (T - 1 - τ.1)

private lemma blockBidiagBackwardSolve_last {P T d : ℕ}
    (C : Fin P → Fin (T + 1) → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)))
    (g : ParticleStates P (T + 1) d) (p : Fin P) :
    blockBidiagBackwardSolve C g p (Fin.last T) = g p (Fin.last T) := by
  have hsub : (T + 1) - 1 - (Fin.last T).1 = 0 := by simp [Fin.val_last]
  have hlt : (T + 1) - 1 < T + 1 := Nat.lt_succ_self T
  rw [blockBidiagBackwardSolve, hsub]
  refine (dite_eq_left hlt).trans ?_
  exact congrArg (g p) (Fin.ext rfl)

private lemma blockBidiagBackwardSolve_castSucc {P T d : ℕ}
    (C : Fin P → Fin (T + 1) → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)))
    (g : ParticleStates P (T + 1) d) (p : Fin P) (τ : Fin T) :
    blockBidiagBackwardSolve C g p τ.castSucc =
      g p τ.castSucc -
        euclideanAdjoint (C p τ.succ) (blockBidiagBackwardSolve C g p τ.succ) := by
  have hm : (T + 1) - 1 - τ.castSucc.1 = (T - τ.1 - 1) + 1 := by
    simp only [Fin.val_castSucc]
    omega
  have hm' : (T + 1) - 1 - τ.succ.1 = T - τ.1 - 1 := by
    simp only [Fin.val_succ]
    omega
  have hcond : (T + 1) - 1 - ((T - τ.1 - 1) + 1) < T + 1 ∧
      (T + 1) - 1 - (T - τ.1 - 1) < T + 1 := ⟨by omega, by omega⟩
  rw [blockBidiagBackwardSolve, blockBidiagBackwardSolve, hm, hm']
  refine (dite_eq_left hcond).trans ?_
  congr 1
  · exact congrArg (g p) (Fin.ext (by simp only [Fin.val_castSucc]; omega))
  · exact congrArg (fun x ↦ euclideanAdjoint (C p x) _)
      (Fin.ext (by simp only [Fin.val_succ]; omega))

/-- Backward substitution solves `blockBidiagBackward C lam = g`. -/
theorem blockBidiagBackward_blockBidiagBackwardSolve {P T d : ℕ}
    (C : Fin P → Fin T → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)))
    (g : ParticleStates P T d) :
    blockBidiagBackward C (blockBidiagBackwardSolve C g) = g := by
  cases T with
  | zero =>
      ext p τ
      exact Fin.elim0 τ
  | succ T' =>
      ext p τ j
      by_cases h : τ = Fin.last T'
      · subst h
        rw [blockBidiagBackward_apply_last, blockBidiagBackwardSolve_last]
      · let σ : Fin T' := ⟨τ.1, Fin.val_lt_last h⟩
        have hσ : τ = σ.castSucc := Fin.ext rfl
        rw [hσ, blockBidiagBackward_apply_castSucc, blockBidiagBackwardSolve_castSucc]
        simp

/-- Backward substitution recovers `lam` from `blockBidiagBackward C lam`. -/
theorem blockBidiagBackwardSolve_blockBidiagBackward {P T d : ℕ}
    (C : Fin P → Fin T → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)))
    (lam : ParticleStates P T d) :
    blockBidiagBackwardSolve C (blockBidiagBackward C lam) = lam := by
  cases T with
  | zero =>
      ext p τ
      exact Fin.elim0 τ
  | succ T' =>
      have haux : ∀ (p : Fin P) (m : ℕ) (hm : m ≤ T'),
          blockBidiagBackwardSolve C (blockBidiagBackward C lam) p
            ⟨T' - m, by omega⟩ = lam p ⟨T' - m, by omega⟩ := by
        intro p m
        induction m with
        | zero =>
            intro _
            have hlast : (⟨T' - 0, by omega⟩ : Fin (T' + 1)) = Fin.last T' := Fin.ext rfl
            rw [hlast, blockBidiagBackwardSolve_last, blockBidiagBackward_apply_last]
        | succ m ih =>
            intro hm
            have hm' : m ≤ T' := Nat.le_of_succ_le hm
            let σ : Fin T' := ⟨T' - (m + 1), by omega⟩
            have hcast : (⟨T' - (m + 1), by omega⟩ : Fin (T' + 1)) = σ.castSucc :=
              Fin.ext rfl
            have hsucc : σ.succ = ⟨T' - m, by omega⟩ :=
              Fin.ext (by simp only [σ, Fin.val_succ]; omega)
            rw [hcast, blockBidiagBackwardSolve_castSucc, hsucc, ih hm',
              ← hsucc, blockBidiagBackward_apply_castSucc]
            simp
      ext p τ j
      have hτle : τ.1 ≤ T' := Nat.lt_succ_iff.mp τ.2
      have hm : T' - τ.1 ≤ T' := Nat.sub_le T' τ.1
      have hidx : (⟨T' - (T' - τ.1), by omega⟩ : Fin (T' + 1)) = τ :=
        Fin.ext (by dsimp; omega)
      have hres := congrFun (haux p (T' - τ.1) hm) j
      rwa [hidx] at hres

/-- Characterization of solutions to `blockBidiagBackward C lam = g` via
`blockBidiagBackwardSolve`. -/
theorem blockBidiagBackward_eq_iff {P T d : ℕ}
    (C : Fin P → Fin T → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)))
    (lam g : ParticleStates P T d) :
    blockBidiagBackward C lam = g ↔ lam = blockBidiagBackwardSolve C g := by
  constructor
  · rintro rfl
    exact (blockBidiagBackwardSolve_blockBidiagBackward C lam).symm
  · rintro rfl
    exact blockBidiagBackward_blockBidiagBackwardSolve C g

/-- Injectivity (unique solvability) of `blockBidiagBackward C`. -/
theorem blockBidiagBackward_injective {P T d : ℕ}
    (C : Fin P → Fin T → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ))) :
    Function.Injective (blockBidiagBackward C) := by
  intro lam₁ lam₂ h
  have h1 := blockBidiagBackwardSolve_blockBidiagBackward C lam₁
  have h2 := blockBidiagBackwardSolve_blockBidiagBackward C lam₂
  rw [← h1, ← h2, h]

end Papers.arxiv_2302_02778
