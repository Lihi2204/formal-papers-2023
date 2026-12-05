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

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2302_02778.HeatAdjointSystem
public import Papers.arxiv_2302_02778.HeatControlModel
public import Papers.arxiv_2302_02778.ParticleEnsemble
public import Papers.arxiv_2302_02778.ReversiblePCG

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# End-to-End Reversible PCG Heat-Equation Adjoint Reconstruction

This module bridges Sections 2.1, 2.2, and 3 of Emil Løvbak, Frédéric Blondeel, Adam Lee, Lander
Vanroye, Andreas Van Barel, and Giovanni Samaey, *Reversible random number generation for adjoint
Monte Carlo simulation of the heat equation* (`arXiv:2302.02778`). All theorems use standard Lean
axioms.

## Main declarations

- `heatPcgStep`, `heatPcgPrev`, `heatPcgEquiv`: coupled single-step heat-particle and PCG transition
  on `(ℝ × ℝ) × ZMod m` and its exact inverse via `pcgPrev` without inverting the 1-way output
  permutation.
- `pcgIncrements`, `heatPcgReversePair`, `heatPcgReverseStates`, `heatPcgReverseTrajectory`:
  reverse-time particle trajectory reconstruction from only the terminal ensemble state `(yT, sT)`.
- `heatPcgReverseTrajectory_eq_fullTrajectory`: proof that reverse traversal recovers every
  forward trajectory state `fullTrajectory y₀ y' p t` along solutions of `heatEnsembleResidual = 0`.
- `heatPcgReverseAdjointWeights`, `heatPcgReverseGradCLM`,
  `heatPcgReverseAdjointWeights_eq_heatAdjointStates`, `heatPcg_adjoint_reduced_hasFDerivAt`:
  exact recovery of the KKT adjoint multipliers and reduced design gradient using only the terminal
  particle/PCG states and binned temperature profile `theta`.
- `heatPcg64_adjoint_reconstruction`: specialization to the 64-bit PCG parameters using the
  precomputed modular inverse `(6364136223846793005 : ZMod (2 ^ 64)) ^ (2 ^ 63 - 1)`.

## Source correspondence

- Time-reversed path recomputation from final states and reversible RNG states: Section 2.2
  (`Loevbak.tex`, lines 282--288).
- Permuted congruential generator state/output reversal applied to adjoint heat-equation Monte
  Carlo: Sections 3.1--3.2 (`Loevbak.tex`, lines 294--317) and Section 5 (`Loevbak.tex`,
  lines 550--554).

## Formalization Notes

None (uses the repaired Euler-totient inverse and repaired Section 2.1 adjoint equations).
-/

public section

namespace Papers.arxiv_2302_02778

/-! ### Coupled Single-Step Heat-Particle and PCG Bijection -/

/-- Coupled forward transition `(X_τ, W_τ, s_τ) ↦ (X_{τ+1}, W_{τ+1}, s_{τ+1})` combining one
heat diffusion/reweighting particle step (`heatParticleStep`) via `sample (pcgOutput perm s_τ)` with
one PCG internal state update (`pcgStep`). -/
noncomputable def heatPcgStep {Out : Type*} {N : ℕ} (m a c : ℕ) (perm : ZMod m → Out)
    (sample : Out → ℝ) (dx dt : ℝ) (u : Fin N → ℝ) (st : (ℝ × ℝ) × ZMod m) :
    (ℝ × ℝ) × ZMod m :=
  (heatParticleStep dt (piecewiseControl dx u) (sample (pcgOutput perm st.2)) st.1,
    pcgStep m a c st.2)

/-- Unfolding identity for `heatPcgStep`. -/
theorem heatPcgStep_def {Out : Type*} {N : ℕ} (m a c : ℕ) (perm : ZMod m → Out)
    (sample : Out → ℝ) (dx dt : ℝ) (u : Fin N → ℝ) :
    heatPcgStep m a c perm sample dx dt u = fun st ↦
      (heatParticleStep dt (piecewiseControl dx u) (sample (pcgOutput perm st.2)) st.1,
        pcgStep m a c st.2) := by rfl

/-- Pointwise evaluation of `heatPcgStep`. -/
@[simp, grind =]
theorem heatPcgStep_apply {Out : Type*} {N : ℕ} (m a c : ℕ) (perm : ZMod m → Out)
    (sample : Out → ℝ) (dx dt : ℝ) (u : Fin N → ℝ) (st : (ℝ × ℝ) × ZMod m) :
    heatPcgStep m a c perm sample dx dt u st =
      (heatParticleStep dt (piecewiseControl dx u) (sample (pcgOutput perm st.2)) st.1,
        pcgStep m a c st.2) := by rfl

/-- Exact backward step inverting `heatPcgStep`: first invert the PCG state via `pcgPrev`,
recompute the 1-way sample `sample (pcgOutput perm s_prev)` without inverting `perm`, and then
invert `heatParticleStepEquiv` to recover `(X_τ, W_τ)`. -/
noncomputable def heatPcgPrev {Out : Type*} {N : ℕ} (m a c : ℕ) (ha : Nat.Coprime a m)
    (perm : ZMod m → Out) (sample : Out → ℝ) (dx dt : ℝ) (u : Fin N → ℝ)
    (st : (ℝ × ℝ) × ZMod m) : (ℝ × ℝ) × ZMod m :=
  let s_prev := pcgPrev m a c ha st.2
  ((heatParticleStepEquiv dt (piecewiseControl dx u) (sample (pcgOutput perm s_prev))).symm st.1,
    s_prev)

/-- Unfolding identity for `heatPcgPrev`. -/
theorem heatPcgPrev_def {Out : Type*} {N : ℕ} (m a c : ℕ) (ha : Nat.Coprime a m)
    (perm : ZMod m → Out) (sample : Out → ℝ) (dx dt : ℝ) (u : Fin N → ℝ) :
    heatPcgPrev m a c ha perm sample dx dt u = fun st ↦
      let s_prev := pcgPrev m a c ha st.2
      ((heatParticleStepEquiv dt (piecewiseControl dx u) (sample (pcgOutput perm s_prev))).symm
        st.1, s_prev) := by rfl

/-- Pointwise evaluation of `heatPcgPrev`. -/
@[simp, grind =]
theorem heatPcgPrev_apply {Out : Type*} {N : ℕ} (m a c : ℕ) (ha : Nat.Coprime a m)
    (perm : ZMod m → Out) (sample : Out → ℝ) (dx dt : ℝ) (u : Fin N → ℝ)
    (st : (ℝ × ℝ) × ZMod m) :
    heatPcgPrev m a c ha perm sample dx dt u st =
      let s_prev := pcgPrev m a c ha st.2
      ((heatParticleStepEquiv dt (piecewiseControl dx u) (sample (pcgOutput perm s_prev))).symm
        st.1, s_prev) := by rfl

/-- Exact coupled particle+PCG single-step equivalence `(ℝ × ℝ) × ZMod m ≃ (ℝ × ℝ) × ZMod m`,
holding even when `perm` and `sample` are non-injective. -/
noncomputable def heatPcgEquiv {Out : Type*} {N : ℕ} (m a c : ℕ) (ha : Nat.Coprime a m)
    (perm : ZMod m → Out) (sample : Out → ℝ) (dx dt : ℝ) (u : Fin N → ℝ) :
    ((ℝ × ℝ) × ZMod m) ≃ ((ℝ × ℝ) × ZMod m) where
  toFun := heatPcgStep m a c perm sample dx dt u
  invFun := heatPcgPrev m a c ha perm sample dx dt u
  left_inv st := by
    rcases st with ⟨xw, s⟩
    simp only [heatPcgPrev_apply, heatPcgStep_apply, pcgPrev_step]
    congr 1
    rw [← heatParticleStepEquiv_apply, Equiv.symm_apply_apply]
  right_inv st := by
    rcases st with ⟨xw, s⟩
    simp only [heatPcgPrev_apply, heatPcgStep_apply, pcgStep_prev]
    congr 1
    rw [← heatParticleStepEquiv_apply, Equiv.apply_symm_apply]

/-- Forward evaluation of `heatPcgEquiv`. -/
@[simp, grind =]
theorem heatPcgEquiv_apply {Out : Type*} {N : ℕ} (m a c : ℕ) (ha : Nat.Coprime a m)
    (perm : ZMod m → Out) (sample : Out → ℝ) (dx dt : ℝ) (u : Fin N → ℝ)
    (st : (ℝ × ℝ) × ZMod m) :
    heatPcgEquiv m a c ha perm sample dx dt u st = heatPcgStep m a c perm sample dx dt u st := by
  rfl

/-- Inverse evaluation of `heatPcgEquiv`. -/
@[simp, grind =]
theorem heatPcgEquiv_symm_apply {Out : Type*} {N : ℕ} (m a c : ℕ) (ha : Nat.Coprime a m)
    (perm : ZMod m → Out) (sample : Out → ℝ) (dx dt : ℝ) (u : Fin N → ℝ)
    (st : (ℝ × ℝ) × ZMod m) :
    (heatPcgEquiv m a c ha perm sample dx dt u).symm st =
      heatPcgPrev m a c ha perm sample dx dt u st := by rfl

/-- Exact single-step cancellation for `heatPcgPrev ∘ heatPcgStep`. -/
theorem heatPcgPrev_step {Out : Type*} {N : ℕ} (m a c : ℕ) (ha : Nat.Coprime a m)
    (perm : ZMod m → Out) (sample : Out → ℝ) (dx dt : ℝ) (u : Fin N → ℝ)
    (st : (ℝ × ℝ) × ZMod m) :
    heatPcgPrev m a c ha perm sample dx dt u (heatPcgStep m a c perm sample dx dt u st) = st :=
  (heatPcgEquiv m a c ha perm sample dx dt u).left_inv st

/-! ### Reverse-Time Trajectory Reconstruction from Terminal States Only -/

/-- Forward Brownian increments generated by an ensemble of initial PCG states
`s₀ : Fin P → ZMod m`. -/
noncomputable def pcgIncrements {Out : Type*} {P T : ℕ} (m a c : ℕ) (perm : ZMod m → Out)
    (sample : Out → ℝ) (s₀ : Fin P → ZMod m) : Fin P → Fin T → ℝ :=
  fun p τ ↦ sample (pcgOutput perm (ZMod.lcgOrbit m a c (s₀ p) τ.1))

/-- Unfolding identity for `pcgIncrements`. -/
theorem pcgIncrements_def {Out : Type*} {P T : ℕ} (m a c : ℕ) (perm : ZMod m → Out)
    (sample : Out → ℝ) (s₀ : Fin P → ZMod m) :
    pcgIncrements (T := T) m a c perm sample s₀ =
      fun p τ ↦ sample (pcgOutput perm (ZMod.lcgOrbit m a c (s₀ p) τ.1)) := by rfl

/-- Pointwise evaluation of `pcgIncrements`. -/
@[simp, grind =]
theorem pcgIncrements_apply {Out : Type*} {P T : ℕ} (m a c : ℕ) (perm : ZMod m → Out)
    (sample : Out → ℝ) (s₀ : Fin P → ZMod m) (p : Fin P) (τ : Fin T) :
    pcgIncrements m a c perm sample s₀ p τ =
      sample (pcgOutput perm (ZMod.lcgOrbit m a c (s₀ p) τ.1)) := by rfl

/-- Reverse-reconstructed particle pair and PCG state `k` steps backward from terminal states
`(yT, sT)`. -/
noncomputable def heatPcgReversePair {Out : Type*} {P N : ℕ} (m a c : ℕ) (ha : Nat.Coprime a m)
    (perm : ZMod m → Out) (sample : Out → ℝ) (dx dt : ℝ) (u : Fin N → ℝ)
    (yT : Fin P → (Fin 2 → ℝ)) (sT : Fin P → ZMod m) (p : Fin P) (k : ℕ) :
    (ℝ × ℝ) × ZMod m :=
  (heatPcgPrev m a c ha perm sample dx dt u)^[k] ((yT p 0, yT p 1), sT p)

/-- Unfolding identity for `heatPcgReversePair`. -/
theorem heatPcgReversePair_def {Out : Type*} {P N : ℕ} (m a c : ℕ) (ha : Nat.Coprime a m)
    (perm : ZMod m → Out) (sample : Out → ℝ) (dx dt : ℝ) (u : Fin N → ℝ)
    (yT : Fin P → (Fin 2 → ℝ)) (sT : Fin P → ZMod m) :
    heatPcgReversePair m a c ha perm sample dx dt u yT sT = fun p k ↦
      (heatPcgPrev m a c ha perm sample dx dt u)^[k] ((yT p 0, yT p 1), sT p) := by rfl

/-- Pointwise evaluation of `heatPcgReversePair`. -/
@[simp, grind =]
theorem heatPcgReversePair_apply {Out : Type*} {P N : ℕ} (m a c : ℕ) (ha : Nat.Coprime a m)
    (perm : ZMod m → Out) (sample : Out → ℝ) (dx dt : ℝ) (u : Fin N → ℝ)
    (yT : Fin P → (Fin 2 → ℝ)) (sT : Fin P → ZMod m) (p : Fin P) (k : ℕ) :
    heatPcgReversePair m a c ha perm sample dx dt u yT sT p k =
      (heatPcgPrev m a c ha perm sample dx dt u)^[k] ((yT p 0, yT p 1), sT p) := by rfl

/-- Full particle trajectory reconstructed solely from terminal states `(yT, sT)` by stepping
`heatPcgPrev` backward `T - t` steps. -/
noncomputable def heatPcgReverseTrajectory {Out : Type*} {P T N : ℕ} (m a c : ℕ)
    (ha : Nat.Coprime a m) (perm : ZMod m → Out) (sample : Out → ℝ) (dx dt : ℝ) (u : Fin N → ℝ)
    (yT : Fin P → (Fin 2 → ℝ)) (sT : Fin P → ZMod m) : ParticleTrajectory P T 2 :=
  fun p t j ↦
    let xw := (heatPcgReversePair m a c ha perm sample dx dt u yT sT p (T - t.1)).1
    if j.1 = 0 then xw.1 else xw.2

/-- Unfolding identity for `heatPcgReverseTrajectory`. -/
theorem heatPcgReverseTrajectory_def {Out : Type*} {P T N : ℕ} (m a c : ℕ)
    (ha : Nat.Coprime a m) (perm : ZMod m → Out) (sample : Out → ℝ) (dx dt : ℝ) (u : Fin N → ℝ)
    (yT : Fin P → (Fin 2 → ℝ)) (sT : Fin P → ZMod m) :
    heatPcgReverseTrajectory (T := T) m a c ha perm sample dx dt u yT sT = fun p t j ↦
      let xw := (heatPcgReversePair m a c ha perm sample dx dt u yT sT p (T - t.1)).1
      if j.1 = 0 then xw.1 else xw.2 := by rfl

/-- Pointwise evaluation of `heatPcgReverseTrajectory`. -/
@[simp, grind =]
theorem heatPcgReverseTrajectory_apply {Out : Type*} {P T N : ℕ} (m a c : ℕ)
    (ha : Nat.Coprime a m) (perm : ZMod m → Out) (sample : Out → ℝ) (dx dt : ℝ) (u : Fin N → ℝ)
    (yT : Fin P → (Fin 2 → ℝ)) (sT : Fin P → ZMod m) (p : Fin P) (t : Fin (T + 1)) (j : Fin 2) :
    heatPcgReverseTrajectory m a c ha perm sample dx dt u yT sT p t j =
      let xw := (heatPcgReversePair m a c ha perm sample dx dt u yT sT p (T - t.1)).1
      if j.1 = 0 then xw.1 else xw.2 := by rfl

/-- Dynamic ensemble states `ParticleStates P T 2` extracted from `heatPcgReverseTrajectory` at
positive times `τ.succ`. -/
noncomputable def heatPcgReverseStates {Out : Type*} {P T N : ℕ} (m a c : ℕ)
    (ha : Nat.Coprime a m) (perm : ZMod m → Out) (sample : Out → ℝ) (dx dt : ℝ) (u : Fin N → ℝ)
    (yT : Fin P → (Fin 2 → ℝ)) (sT : Fin P → ZMod m) : ParticleStates P T 2 :=
  fun p τ ↦ heatPcgReverseTrajectory m a c ha perm sample dx dt u yT sT p τ.succ

/-- Unfolding identity for `heatPcgReverseStates`. -/
theorem heatPcgReverseStates_def {Out : Type*} {P T N : ℕ} (m a c : ℕ)
    (ha : Nat.Coprime a m) (perm : ZMod m → Out) (sample : Out → ℝ) (dx dt : ℝ) (u : Fin N → ℝ)
    (yT : Fin P → (Fin 2 → ℝ)) (sT : Fin P → ZMod m) :
    heatPcgReverseStates (T := T) m a c ha perm sample dx dt u yT sT = fun p τ ↦
      heatPcgReverseTrajectory m a c ha perm sample dx dt u yT sT p τ.succ := by rfl

/-- Pointwise evaluation of `heatPcgReverseStates`. -/
@[simp, grind =]
theorem heatPcgReverseStates_apply {Out : Type*} {P T N : ℕ} (m a c : ℕ)
    (ha : Nat.Coprime a m) (perm : ZMod m → Out) (sample : Out → ℝ) (dx dt : ℝ) (u : Fin N → ℝ)
    (yT : Fin P → (Fin 2 → ℝ)) (sT : Fin P → ZMod m) (p : Fin P) (τ : Fin T) :
    heatPcgReverseStates m a c ha perm sample dx dt u yT sT p τ =
      heatPcgReverseTrajectory m a c ha perm sample dx dt u yT sT p τ.succ := by rfl

private lemma heatPcgStep_iter_eq_forward {Out : Type*} {P T N : ℕ} (m a c : ℕ)
    (perm : ZMod m → Out) (sample : Out → ℝ) (dx dt : ℝ) (u : Fin N → ℝ)
    (y₀ : Fin P → (Fin 2 → ℝ)) (s₀ : Fin P → ZMod m) (p : Fin P) :
    ∀ k : ℕ, k ≤ T →
      (heatPcgStep m a c perm sample dx dt u)^[k] ((y₀ p 0, y₀ p 1), s₀ p) =
        ((heatForwardPositions dt (y₀ p 0)
            (extendIncrements (pcgIncrements (T := T) m a c perm sample s₀ p)) k,
          heatForwardWeights dt (piecewiseControl dx u) (y₀ p 0) (y₀ p 1)
            (extendIncrements (pcgIncrements (T := T) m a c perm sample s₀ p)) k),
         ZMod.lcgOrbit m a c (s₀ p) k) := by
  intro k
  induction k with
  | zero =>
      intro _
      simp [heatForwardPositions_zero, heatForwardWeights_zero, ZMod.lcgOrbit_zero]
  | succ k ih =>
      intro hk
      have hk_le : k ≤ T := Nat.le_of_succ_le hk
      have hk_lt : k < T := Nat.lt_of_succ_le hk
      have hext : sample (pcgOutput perm (ZMod.lcgOrbit m a c (s₀ p) k)) =
          extendIncrements (pcgIncrements (T := T) m a c perm sample s₀ p) k :=
        (by rw [extendIncrements_val (pcgIncrements (T := T) m a c perm sample s₀ p)
          ⟨k, hk_lt⟩, pcgIncrements_apply] :
          extendIncrements (pcgIncrements (T := T) m a c perm sample s₀ p) k =
            sample (pcgOutput perm (ZMod.lcgOrbit m a c (s₀ p) k))).symm
      rw [Function.iterate_succ_apply', ih hk_le, heatPcgStep_apply]
      dsimp only
      rw [hext, ← heatForwardState_succ, ZMod.lcgOrbit_succ, pcgStep_apply, ZMod.lcgStep_apply]

/-- Exact forward/backward path reconstruction theorem (`Loevbak.tex`, Section 2.2): if `y'` solves
`heatEnsembleResidual dx dt (pcgIncrements m a c perm sample s₀) y₀ y' u' = 0` with final particle
states `yT p = fullTrajectory y₀ y' p (Fin.last T)` and final PCG states
`sT p = ZMod.lcgOrbit m a c (s₀ p) T`, then stepping `heatPcgPrev` backward `T - t` steps from
`(yT p, sT p)` recovers the exact forward trajectory `fullTrajectory y₀ y' p t` and PCG state
`ZMod.lcgOrbit m a c (s₀ p) t` at every `t : Fin (T + 1)` without storing intermediate paths. -/
theorem heatPcgReverseTrajectory_eq_fullTrajectory {Out : Type*} {P T N : ℕ} (m a c : ℕ)
    (ha : Nat.Coprime a m) (perm : ZMod m → Out) (sample : Out → ℝ) (dx dt : ℝ)
    (y₀ : Fin P → (Fin 2 → ℝ)) (s₀ : Fin P → ZMod m) (y' : ParticleStates P T 2)
    (u' : Fin N → ℝ)
    (hy' : heatEnsembleResidual dx dt (pcgIncrements m a c perm sample s₀) y₀ y' u' = 0) :
    let yT := fun p : Fin P ↦ fullTrajectory y₀ y' p (Fin.last T)
    let sT := fun p : Fin P ↦ ZMod.lcgOrbit m a c (s₀ p) T
    (∀ (p : Fin P) (t : Fin (T + 1)),
      heatPcgReversePair m a c ha perm sample dx dt u' yT sT p (T - t.1) =
        ((fullTrajectory y₀ y' p t 0, fullTrajectory y₀ y' p t 1), ZMod.lcgOrbit m a c (s₀ p) t.1) ∧
      heatPcgReverseTrajectory m a c ha perm sample dx dt u' yT sT p t =
        fullTrajectory y₀ y' p t) ∧
      heatPcgReverseStates m a c ha perm sample dx dt u' yT sT = y' := by
  intro yT sT
  have hy_eq : y' = heatForwardStates dx dt y₀ (pcgIncrements m a c perm sample s₀) u' :=
    heatEnsembleResidual_eq_zero_iff_eq_heatForwardStates.mp hy'
  subst hy_eq
  have hcancel : ∀ (k : ℕ) (st : (ℝ × ℝ) × ZMod m),
      (heatPcgPrev m a c ha perm sample dx dt u')^[k]
        ((heatPcgStep m a c perm sample dx dt u')^[k] st) = st := by
    intro k
    induction k with
    | zero => intro st; rfl
    | succ k ih =>
        intro st
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply', heatPcgPrev_step, ih]
  have hpair (p : Fin P) (t : Fin (T + 1)) :
      heatPcgReversePair m a c ha perm sample dx dt u' yT sT p (T - t.1) =
        ((fullTrajectory y₀ (heatForwardStates dx dt y₀
            (pcgIncrements m a c perm sample s₀) u') p t 0,
          fullTrajectory y₀ (heatForwardStates dx dt y₀
            (pcgIncrements m a c perm sample s₀) u') p t 1),
         ZMod.lcgOrbit m a c (s₀ p) t.1) := by
    have hftT := fullTrajectory_heatForwardStates dx dt y₀
      (pcgIncrements (T := T) m a c perm sample s₀) u' p (Fin.last T)
    have hftt := fullTrajectory_heatForwardStates dx dt y₀
      (pcgIncrements (T := T) m a c perm sample s₀) u' p t
    have hterm : ((yT p 0, yT p 1), sT p) =
        (heatPcgStep m a c perm sample dx dt u')^[T] ((y₀ p 0, y₀ p 1), s₀ p) := by
      dsimp only [yT, sT]
      rw [hftT.1, hftT.2, Fin.val_last,
        heatPcgStep_iter_eq_forward m a c perm sample dx dt u' y₀ s₀ p T le_rfl]
    have hsplit : (heatPcgStep m a c perm sample dx dt u')^[T] ((y₀ p 0, y₀ p 1), s₀ p) =
        (heatPcgStep m a c perm sample dx dt u')^[T - t.1]
          ((heatPcgStep m a c perm sample dx dt u')^[t.1] ((y₀ p 0, y₀ p 1), s₀ p)) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.lt_succ_iff.mp t.2)]
    rw [heatPcgReversePair_apply, hterm, hsplit, hcancel,
      heatPcgStep_iter_eq_forward m a c perm sample dx dt u' y₀ s₀ p t.1 (Nat.lt_succ_iff.mp t.2),
      hftt.1, hftt.2]
  have htraj (p : Fin P) (t : Fin (T + 1)) :
      heatPcgReverseTrajectory m a c ha perm sample dx dt u' yT sT p t =
        fullTrajectory y₀ (heatForwardStates dx dt y₀
          (pcgIncrements m a c perm sample s₀) u') p t := by
    ext j
    have hp := hpair p t
    fin_cases j
    · simp only [heatPcgReverseTrajectory, hp, ↓reduceIte]; rfl
    · simp only [heatPcgReverseTrajectory, hp, one_ne_zero, ↓reduceIte]; rfl
  refine ⟨fun p t ↦ ⟨hpair p t, htraj p t⟩, ?_⟩
  ext p τ j
  rw [heatPcgReverseStates, htraj p τ.succ, fullTrajectory_succ]

/-! ### Reverse-Time Adjoint Weights and Design Gradient from Reconstructed Paths -/

/-- Reverse-time adjoint weight recursion $W^\ast_{p,\tau}$ computed solely from the temperature
profile `theta : Fin (T + 1) → Fin N → ℝ` and the reverse-reconstructed particle positions
`heatPcgReverseStates` starting from `(yT, sT)`. -/
noncomputable def heatPcgReverseAdjointWeights {Out : Type*} {P T N : ℕ} (m a c : ℕ)
    (ha : Nat.Coprime a m) (perm : ZMod m → Out) (sample : Out → ℝ) (dx dt : ℝ)
    (u' : Fin N → ℝ) (theta : Fin (T + 1) → Fin N → ℝ) (yT : Fin P → (Fin 2 → ℝ))
    (sT : Fin P → ZMod m) (p : Fin P) (τ : Fin T) : ℝ :=
  let rev := heatPcgReverseStates m a c ha perm sample dx dt u' yT sT
  Nat.rec
    (motive := fun _ ↦ ℝ)
    (if h : T - 1 < T then
      -(1 / 2 : ℝ) * dt * piecewiseControl dx (theta (Fin.last T)) (rev p ⟨T - 1, h⟩ 0)
    else 0)
    (fun k next ↦
      if h : T - 1 - (k + 1) < T ∧ T - 1 - k < T then
        Real.exp (-dt * piecewiseControl dx u' (rev p ⟨T - 1 - k, h.2⟩ 0)) * next -
          dt * piecewiseControl dx (theta ⟨T - 1 - k, by omega⟩) (rev p ⟨T - 1 - (k + 1), h.1⟩ 0)
      else 0)
    (T - 1 - τ.1)

/-- Terminal evaluation of `heatPcgReverseAdjointWeights` at `Fin.last T'`. -/
theorem heatPcgReverseAdjointWeights_last {Out : Type*} {P T' N : ℕ} (m a c : ℕ)
    (ha : Nat.Coprime a m) (perm : ZMod m → Out) (sample : Out → ℝ) (dx dt : ℝ)
    (u' : Fin N → ℝ) (theta : Fin (T' + 2) → Fin N → ℝ) (yT : Fin P → (Fin 2 → ℝ))
    (sT : Fin P → ZMod m) (p : Fin P) :
    heatPcgReverseAdjointWeights m a c ha perm sample dx dt u' theta yT sT p (Fin.last T') =
      -(1 / 2 : ℝ) * dt * piecewiseControl dx (theta (Fin.last (T' + 1)))
        (heatPcgReverseStates m a c ha perm sample dx dt u' yT sT p (Fin.last T') 0) := by
  have hsub : (T' + 1) - 1 - (Fin.last T').1 = 0 := by simp [Fin.val_last]
  have hlt : (T' + 1) - 1 < T' + 1 := Nat.lt_succ_self T'
  rw [heatPcgReverseAdjointWeights, hsub]
  refine (dite_eq_left hlt).trans ?_
  exact congrArg (fun idx : Fin (T' + 1) ↦ -(1 / 2 : ℝ) * dt *
    piecewiseControl dx (theta (Fin.last (T' + 1)))
      (heatPcgReverseStates m a c ha perm sample dx dt u' yT sT p idx 0)) (Fin.ext rfl)

/-- Backward step evaluation of `heatPcgReverseAdjointWeights` at `k.castSucc`. -/
theorem heatPcgReverseAdjointWeights_castSucc {Out : Type*} {P T' N : ℕ} (m a c : ℕ)
    (ha : Nat.Coprime a m) (perm : ZMod m → Out) (sample : Out → ℝ) (dx dt : ℝ)
    (u' : Fin N → ℝ) (theta : Fin (T' + 2) → Fin N → ℝ) (yT : Fin P → (Fin 2 → ℝ))
    (sT : Fin P → ZMod m) (p : Fin P) (k : Fin T') :
    heatPcgReverseAdjointWeights m a c ha perm sample dx dt u' theta yT sT p k.castSucc =
      Real.exp (-dt * piecewiseControl dx u'
          (heatPcgReverseStates m a c ha perm sample dx dt u' yT sT p k.succ 0)) *
        heatPcgReverseAdjointWeights m a c ha perm sample dx dt u' theta yT sT p k.succ -
      dt * piecewiseControl dx (theta k.castSucc.succ)
        (heatPcgReverseStates m a c ha perm sample dx dt u' yT sT p k.castSucc 0) := by
  have hm : (T' + 1) - 1 - k.castSucc.1 = (T' - k.1 - 1) + 1 := by
    simp only [Fin.val_castSucc]; omega
  have hm' : (T' + 1) - 1 - k.succ.1 = T' - k.1 - 1 := by simp only [Fin.val_succ]; omega
  have hcond : (T' + 1) - 1 - ((T' - k.1 - 1) + 1) < T' + 1 ∧
      (T' + 1) - 1 - (T' - k.1 - 1) < T' + 1 := ⟨by omega, by omega⟩
  rw [heatPcgReverseAdjointWeights, heatPcgReverseAdjointWeights, hm, hm']
  refine (dite_eq_left hcond).trans ?_
  have h1 : (⟨(T' + 1) - 1 - (T' - k.1 - 1), hcond.2⟩ : Fin (T' + 1)) = k.succ :=
    Fin.ext (by simp only [Fin.val_succ]; omega)
  have h2 : (⟨(T' + 1) - 1 - (T' - k.1 - 1), by omega⟩ : Fin (T' + 2)) = k.castSucc.succ :=
    Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
  have h3 : (⟨(T' + 1) - 1 - ((T' - k.1 - 1) + 1), hcond.1⟩ : Fin (T' + 1)) = k.castSucc :=
    Fin.ext (by simp only [Fin.val_castSucc]; omega)
  rw [h1, h2, h3]

/-- Exact equality between reverse-reconstructed adjoint weights `heatPcgReverseAdjointWeights`
(computed purely from `(yT, sT)` and `theta = heatBinnedField dx y₀ y'`) and the KKT adjoint
multipliers `heatAdjointStates dx dt y₀ y' u' · · 1`. -/
theorem heatPcgReverseAdjointWeights_eq_heatAdjointStates {Out : Type*} {P T N : ℕ} (m a c : ℕ)
    (ha : Nat.Coprime a m) (perm : ZMod m → Out) (sample : Out → ℝ) (dx dt : ℝ)
    (y₀ : Fin P → (Fin 2 → ℝ)) (s₀ : Fin P → ZMod m) (y' : ParticleStates P T 2)
    (u' : Fin N → ℝ)
    (hy' : heatEnsembleResidual dx dt (pcgIncrements m a c perm sample s₀) y₀ y' u' = 0) :
    let yT := fun p : Fin P ↦ fullTrajectory y₀ y' p (Fin.last T)
    let sT := fun p : Fin P ↦ ZMod.lcgOrbit m a c (s₀ p) T
    let theta := heatBinnedField dx y₀ y'
    ∀ (p : Fin P) (τ : Fin T),
      heatPcgReverseAdjointWeights m a c ha perm sample dx dt u' theta yT sT p τ =
        heatAdjointStates dx dt y₀ y' u' p τ 1 := by
  intro yT sT theta p τ
  have hrev := (heatPcgReverseTrajectory_eq_fullTrajectory m a c ha perm sample dx dt y₀ s₀ y' u'
    hy').2
  cases T with
  | zero => exact Fin.elim0 τ
  | succ T' =>
      have haux : ∀ (r : ℕ) (hr : r ≤ T'),
          heatPcgReverseAdjointWeights m a c ha perm sample dx dt u' theta yT sT p
            ⟨T' - r, by omega⟩ =
          heatAdjointStates dx dt y₀ y' u' p ⟨T' - r, by omega⟩ 1 := by
        intro r
        induction r with
        | zero =>
            intro _
            have hlast : (⟨T' - 0, by omega⟩ : Fin (T' + 1)) = Fin.last T' := Fin.ext rfl
            rw [hlast, heatPcgReverseAdjointWeights_last, heatAdjoint_W_last, hrev,
              piecewiseBinnedTemp_eq_piecewiseControl]
        | succ r ih =>
            intro hr
            let k : Fin T' := ⟨T' - (r + 1), by omega⟩
            have hcast : (⟨T' - (r + 1), by omega⟩ : Fin (T' + 1)) = k.castSucc := Fin.ext rfl
            have hsucc : k.succ = ⟨T' - r, by omega⟩ :=
              Fin.ext (by simp only [k, Fin.val_succ]; omega)
            rw [hcast, heatPcgReverseAdjointWeights_castSucc, heatAdjoint_W_castSucc, hsucc,
              ih (Nat.le_of_succ_le hr), ← hsucc, hrev, piecewiseBinnedTemp_eq_piecewiseControl]
      have hle : τ.1 ≤ T' := Nat.lt_succ_iff.mp τ.2
      have hm : T' - τ.1 ≤ T' := Nat.sub_le T' τ.1
      have hidx : (⟨T' - (T' - τ.1), by omega⟩ : Fin (T' + 1)) = τ :=
        Fin.ext (by change T' - (T' - τ.1) = τ.1; omega)
      have heq := haux (T' - τ.1) hm
      rwa [hidx] at heq

/-- Design gradient functional assembled exclusively from the reverse-reconstructed trajectory
`heatPcgReverseTrajectory` (with initial weight at `τ = 0` and post-step position at `τ.succ`),
reverse adjoint weights `heatPcgReverseAdjointWeights`, and binned temperature profile `theta`. -/
noncomputable def heatPcgReverseGradCLM {Out : Type*} {P T N : ℕ} (m a c : ℕ)
    (ha : Nat.Coprime a m) (perm : ZMod m → Out) (sample : Out → ℝ) (dx dt nu : ℝ)
    (u' : Fin N → ℝ) (theta : Fin (T + 1) → Fin N → ℝ) (yT : Fin P → (Fin 2 → ℝ))
    (sT : Fin P → ZMod m) : (Fin N → ℝ) →L[ℝ] ℝ :=
  let traj := heatPcgReverseTrajectory (T := T) m a c ha perm sample dx dt u' yT sT
  let wAdj := heatPcgReverseAdjointWeights m a c ha perm sample dx dt u' theta yT sT
  ∑ n : Fin N, (nu * dx * u' n + ∑ p : Fin P, ∑ τ : Fin T,
    dt * traj p τ.castSucc 1 * Real.exp (-dt * piecewiseControl dx u' (traj p τ.succ 0)) *
      cellIndicator dx n.1 (traj p τ.succ 0) * wAdj p τ) •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) n

/-- Unfolding identity for `heatPcgReverseGradCLM`. -/
theorem heatPcgReverseGradCLM_def {Out : Type*} {P T N : ℕ} (m a c : ℕ)
    (ha : Nat.Coprime a m) (perm : ZMod m → Out) (sample : Out → ℝ) (dx dt nu : ℝ)
    (u' : Fin N → ℝ) (theta : Fin (T + 1) → Fin N → ℝ) (yT : Fin P → (Fin 2 → ℝ))
    (sT : Fin P → ZMod m) :
    heatPcgReverseGradCLM m a c ha perm sample dx dt nu u' theta yT sT =
      let traj := heatPcgReverseTrajectory (T := T) m a c ha perm sample dx dt u' yT sT
      let wAdj := heatPcgReverseAdjointWeights m a c ha perm sample dx dt u' theta yT sT
      ∑ n : Fin N, (nu * dx * u' n + ∑ p : Fin P, ∑ τ : Fin T,
        dt * traj p τ.castSucc 1 * Real.exp (-dt * piecewiseControl dx u' (traj p τ.succ 0)) *
          cellIndicator dx n.1 (traj p τ.succ 0) * wAdj p τ) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) n := by rfl

/-- Pointwise evaluation of `heatPcgReverseGradCLM`. -/
@[simp, grind =]
theorem heatPcgReverseGradCLM_apply {Out : Type*} {P T N : ℕ} (m a c : ℕ)
    (ha : Nat.Coprime a m) (perm : ZMod m → Out) (sample : Out → ℝ) (dx dt nu : ℝ)
    (u' : Fin N → ℝ) (theta : Fin (T + 1) → Fin N → ℝ) (yT : Fin P → (Fin 2 → ℝ))
    (sT : Fin P → ZMod m) (w : Fin N → ℝ) :
    heatPcgReverseGradCLM m a c ha perm sample dx dt nu u' theta yT sT w =
      let traj := heatPcgReverseTrajectory (T := T) m a c ha perm sample dx dt u' yT sT
      let wAdj := heatPcgReverseAdjointWeights m a c ha perm sample dx dt u' theta yT sT
      ∑ n : Fin N, (nu * dx * u' n + ∑ p : Fin P, ∑ τ : Fin T,
        dt * traj p τ.castSucc 1 * Real.exp (-dt * piecewiseControl dx u' (traj p τ.succ 0)) *
          cellIndicator dx n.1 (traj p τ.succ 0) * wAdj p τ) * w n := by
  simp only [heatPcgReverseGradCLM, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]

/-- End-to-end reversible PCG adjoint gradient theorem (`Loevbak.tex`, Sections 2.1, 2.2, and 3):
along any forward heat-equation particle ensemble `y'` driven by PCG increments `pcgIncrements`
with `0 < dx` and interior positions (`∀ p τ, ¬ IsCellBoundary dx N (y' p τ 0)`), reversing
`heatPcgPrev` from ONLY the terminal states `(yT, sT)` and binned profile
`theta = heatBinnedField dx y₀ y'` yields `heatPcgReverseGradCLM = heatReducedGradCLM`, which is the
exact reduced Fréchet derivative of `u ↦ heatBinnedObjective dx dt nu y₀ (y_branch u) u` at `u'`. -/
theorem heatPcg_adjoint_reduced_hasFDerivAt {Out : Type*} {P T N : ℕ} (m a c : ℕ)
    (ha : Nat.Coprime a m) (perm : ZMod m → Out) (sample : Out → ℝ) {dx : ℝ} (hdx : 0 < dx)
    (dt nu : ℝ) (y₀ : Fin P → (Fin 2 → ℝ)) (s₀ : Fin P → ZMod m) (y' : ParticleStates P T 2)
    (u' : Fin N → ℝ)
    (hy' : heatEnsembleResidual dx dt (pcgIncrements m a c perm sample s₀) y₀ y' u' = 0)
    (hint : ∀ (p : Fin P) (τ : Fin T), ¬ IsCellBoundary dx N (y' p τ 0)) :
    let xi := pcgIncrements m a c perm sample s₀
    let yT := fun p : Fin P ↦ fullTrajectory y₀ y' p (Fin.last T)
    let sT := fun p : Fin P ↦ ZMod.lcgOrbit m a c (s₀ p) T
    let theta := heatBinnedField dx y₀ y'
    heatPcgReverseGradCLM m a c ha perm sample dx dt nu u' theta yT sT =
      heatReducedGradCLM dx dt nu y₀ y' u' ∧
    HasFDerivAt (fun u ↦ heatBinnedObjective dx dt nu y₀
        ((flattenStatesCLE P T 2).symm (heatForwardStateBranch dx dt y₀ xi u)) u)
      (heatPcgReverseGradCLM m a c ha perm sample dx dt nu u' theta yT sT) u' := by
  intro xi yT sT theta
  have htraj := (heatPcgReverseTrajectory_eq_fullTrajectory m a c ha perm sample dx dt y₀ s₀ y' u'
    hy').1
  have hadj := heatPcgReverseAdjointWeights_eq_heatAdjointStates m a c ha perm sample dx dt y₀ s₀
    y' u' hy'
  have hgrad : heatPcgReverseGradCLM m a c ha perm sample dx dt nu u' theta yT sT =
      heatReducedGradCLM dx dt nu y₀ y' u' := by
    ext w
    rw [heatPcgReverseGradCLM_apply, heatReducedGradCLM_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 2
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [(htraj p τ.castSucc).2, (htraj p τ.succ).2, fullTrajectory_succ, hadj p τ]
  refine ⟨hgrad, ?_⟩
  rw [hgrad]
  exact heat_adjoint_reduced_hasFDerivAt hdx dt nu xi y₀ y' u' hy' hint

/-- Specialization to the 64-bit reversible PCG (`pcg64Modulus = 2 ^ 64`,
`pcg64Multiplier = 6364136223846793005`, `pcg64Increment = 1`), showing that backward path
recomputation via the repaired Euler-totient inverse `a ^ (2 ^ 63 - 1)` reproduces every state,
adjoint weight, and exact reduced gradient of the heat-equation ensemble. -/
theorem heatPcg64_adjoint_reconstruction {Out : Type*} {P T N : ℕ}
    (perm : ZMod pcg64Modulus → Out) (sample : Out → ℝ) {dx : ℝ} (hdx : 0 < dx) (dt nu : ℝ)
    (y₀ : Fin P → (Fin 2 → ℝ)) (s₀ : Fin P → ZMod pcg64Modulus) (y' : ParticleStates P T 2)
    (u' : Fin N → ℝ)
    (hy' : heatEnsembleResidual dx dt
      (pcgIncrements pcg64Modulus pcg64Multiplier pcg64Increment perm sample s₀) y₀ y' u' = 0)
    (hint : ∀ (p : Fin P) (τ : Fin T), ¬ IsCellBoundary dx N (y' p τ 0)) :
    let xi := pcgIncrements pcg64Modulus pcg64Multiplier pcg64Increment perm sample s₀
    let yT := fun p : Fin P ↦ fullTrajectory y₀ y' p (Fin.last T)
    let sT := fun p : Fin P ↦ ZMod.lcgOrbit pcg64Modulus pcg64Multiplier pcg64Increment (s₀ p) T
    let theta := heatBinnedField dx y₀ y'
    (∀ (p : Fin P) (t : Fin (T + 1)),
      heatPcgReverseTrajectory pcg64Modulus pcg64Multiplier pcg64Increment pcg64_coprime perm
        sample dx dt u' yT sT p t = fullTrajectory y₀ y' p t) ∧
    HasFDerivAt (fun u ↦ heatBinnedObjective dx dt nu y₀
        ((flattenStatesCLE P T 2).symm (heatForwardStateBranch dx dt y₀ xi u)) u)
      (heatPcgReverseGradCLM pcg64Modulus pcg64Multiplier pcg64Increment pcg64_coprime perm
        sample dx dt nu u' theta yT sT) u' := by
  intro xi yT sT theta
  have hfull := heatPcgReverseTrajectory_eq_fullTrajectory pcg64Modulus pcg64Multiplier
    pcg64Increment pcg64_coprime perm sample dx dt y₀ s₀ y' u' hy'
  have hgrad := heatPcg_adjoint_reduced_hasFDerivAt pcg64Modulus pcg64Multiplier pcg64Increment
    pcg64_coprime perm sample hdx dt nu y₀ s₀ y' u' hy' hint
  exact ⟨fun p t ↦ (hfull.1 p t).2, hgrad.2⟩

/-- Non-degenerate 64-bit PCG heat-equation adjoint witness (`P = 1`, `T = 2`, `N = 1`, `dx = 1`,
`dt = 1`, `nu = 1`) driven by the genuine non-injective 53-bit binary64 output map
`uint64ToFloat64`: all hypotheses of `heatPcg64_adjoint_reconstruction` hold jointly with dynamic
interior positions (`1/4 → 1/2 → 3/4`) and exact reverse-time trajectory and reduced gradient
recovery. -/
theorem witness_heatPcg64_adjoint :
    ∃ (perm : ZMod pcg64Modulus → BitVec 64) (sample : BitVec 64 → ℝ) (dx dt nu : ℝ)
      (y₀ : Fin 1 → (Fin 2 → ℝ)) (s₀ : Fin 1 → ZMod pcg64Modulus) (y' : ParticleStates 1 2 2)
      (u' : Fin 1 → ℝ),
      ¬ Function.Injective (fun s ↦ sample (pcgOutput perm s)) ∧
      0 < dx ∧ 0 < dt ∧ 0 < nu ∧
      (∀ p τ, ¬ IsCellBoundary dx 1 (y' p τ 0)) ∧
      heatEnsembleResidual dx dt
        (pcgIncrements pcg64Modulus pcg64Multiplier pcg64Increment perm sample s₀) y₀ y' u' = 0 ∧
      y' 0 0 0 ≠ y' 0 1 0 ∧
      heatPcgReverseTrajectory pcg64Modulus pcg64Multiplier pcg64Increment pcg64_coprime perm
        sample dx dt u' (fun p ↦ fullTrajectory y₀ y' p (Fin.last 2))
        (fun p ↦ ZMod.lcgOrbit pcg64Modulus pcg64Multiplier pcg64Increment (s₀ p) 2) =
        fullTrajectory y₀ y' ∧
      HasFDerivAt (fun u ↦ heatBinnedObjective dx dt nu y₀ ((flattenStatesCLE 1 2 2).symm
          (heatForwardStateBranch dx dt y₀
            (pcgIncrements pcg64Modulus pcg64Multiplier pcg64Increment perm sample s₀) u)) u)
        (heatPcgReverseGradCLM pcg64Modulus pcg64Multiplier pcg64Increment pcg64_coprime perm
          sample dx dt nu u' (heatBinnedField dx y₀ y')
          (fun p ↦ fullTrajectory y₀ y' p (Fin.last 2))
          (fun p ↦ ZMod.lcgOrbit pcg64Modulus pcg64Multiplier pcg64Increment (s₀ p) 2)) u' := by
  let perm : ZMod pcg64Modulus → BitVec 64 := fun s ↦ BitVec.ofNat 64 s.val
  let sample : BitVec 64 → ℝ := fun b ↦ (1 + uint64ToFloat64 b) / (4 * Real.sqrt 2)
  let y₀ : Fin 1 → (Fin 2 → ℝ) := fun _ j ↦ if j.1 = 0 then 1 / 4 else 1
  let s₀ : Fin 1 → ZMod pcg64Modulus := fun _ ↦ 0
  let u' : Fin 1 → ℝ := fun _ ↦ 1
  let xi : Fin 1 → Fin 2 → ℝ :=
    pcgIncrements pcg64Modulus pcg64Multiplier pcg64Increment perm sample s₀
  let y' : ParticleStates 1 2 2 := heatForwardStates 1 1 y₀ xi u'
  have hs0 : ZMod.lcgOrbit pcg64Modulus pcg64Multiplier pcg64Increment 0 0 = 0 :=
    ZMod.lcgOrbit_zero _ _ _ _
  have hs1 : ZMod.lcgOrbit pcg64Modulus pcg64Multiplier pcg64Increment 0 1 = 1 := by
    rw [ZMod.lcgOrbit_succ, ZMod.lcgOrbit_zero, mul_zero, zero_add, pcg64Increment_def,
      Nat.cast_one]
  have hval1 : (1 : ZMod pcg64Modulus).val = 1 :=
    @ZMod.val_one pcg64Modulus ⟨by rw [pcg64Modulus_def]; norm_num⟩
  have hzero_f : uint64ToFloat64 (perm 0) = 0 := by
    simp only [perm, ZMod.val_zero, uint64ToFloat64_apply]
    norm_num [BitVec.toNat_ofNat]
  have hone_f : uint64ToFloat64 (perm 1) = 0 := by
    simp only [perm, hval1, uint64ToFloat64_apply]
    have hbv : (BitVec.ofNat 64 1).toNat = 1 := by decide
    rw [hbv]; norm_num
  have hnot_inj : ¬ Function.Injective (fun s ↦ sample (pcgOutput perm s)) := by
    intro hinj
    have heq : sample (pcgOutput perm 0) = sample (pcgOutput perm 1) := by
      simp only [sample, pcgOutput_apply, hzero_f, hone_f]
    have h01 : (0 : ZMod pcg64Modulus) = 1 := hinj heq
    have hv := congrArg ZMod.val h01
    rw [ZMod.val_zero, hval1] at hv
    exact Nat.zero_ne_one hv
  have hxi : ∀ τ : Fin 2, xi 0 τ = 1 / (4 * Real.sqrt 2) := fun τ ↦ by
    fin_cases τ
    · simp only [xi, pcgIncrements_apply, s₀, hs0, sample, pcgOutput_apply, hzero_f, add_zero]
    · simp only [xi, pcgIncrements_apply, s₀, hs1, sample, pcgOutput_apply, hone_f, add_zero]
  have hstep : Real.sqrt (2 * 1) * (1 / (4 * Real.sqrt 2)) = 1 / 4 := by
    rw [mul_one]
    have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    calc
      Real.sqrt 2 * (1 / (4 * Real.sqrt 2))
          = (Real.sqrt 2 / Real.sqrt 2) * (1 / 4) := by ring
      _ = 1 / 4 := by rw [div_self hsq, one_mul]
  have hy00 : y' 0 0 0 = 1 / 2 := by
    dsimp only [y']
    rw [heatForwardStates_apply_zero, heatForwardPositions_eq_add_sum]
    change y₀ 0 0 + Real.sqrt (2 * 1) * ∑ k : Fin 1, extendIncrements (xi 0) k.1 = 1 / 2
    rw [Fin.sum_univ_one, show (0 : Fin 1).1 = (0 : Fin 2).1 from rfl, extendIncrements_val,
      hxi 0, show y₀ 0 0 = 1 / 4 from rfl, hstep]
    norm_num
  have hy01 : y' 0 1 0 = 3 / 4 := by
    dsimp only [y']
    rw [heatForwardStates_apply_zero, heatForwardPositions_eq_add_sum]
    change y₀ 0 0 + Real.sqrt (2 * 1) * ∑ k : Fin 2, extendIncrements (xi 0) k.1 = 3 / 4
    rw [Fin.sum_univ_two, show ((0 : Fin 2) : Fin 2).1 = (0 : Fin 2).1 from rfl,
      extendIncrements_val, extendIncrements_val, hxi 0, hxi 1,
      show y₀ 0 0 = 1 / 4 from rfl, mul_add, hstep]
    norm_num
  have hint : ∀ (p : Fin 1) (τ : Fin 2), ¬ IsCellBoundary 1 1 (y' p τ 0) := by
    intro p τ; fin_cases p; fin_cases τ
    · change ¬ IsCellBoundary 1 1 (y' 0 0 0)
      rw [hy00, isCellBoundary_iff]; rintro ⟨k, hk, heq⟩
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> norm_num at heq
    · change ¬ IsCellBoundary 1 1 (y' 0 1 0)
      rw [hy01, isCellBoundary_iff]; rintro ⟨k, hk, heq⟩
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> norm_num at heq
  have hres : heatEnsembleResidual 1 1 xi y₀ y' u' = 0 :=
    heatEnsembleResidual_heatForwardStates 1 1 y₀ xi u'
  obtain ⟨htraj_pt, hgrad⟩ := heatPcg64_adjoint_reconstruction perm sample (by norm_num) 1 1 y₀ s₀
    y' u' hres hint
  refine ⟨perm, sample, 1, 1, 1, y₀, s₀, y', u', hnot_inj, by norm_num, by norm_num, by norm_num,
    hint, hres, by rw [hy00, hy01]; norm_num, ?_, hgrad⟩
  funext p t; exact htraj_pt p t

end Papers.arxiv_2302_02778
