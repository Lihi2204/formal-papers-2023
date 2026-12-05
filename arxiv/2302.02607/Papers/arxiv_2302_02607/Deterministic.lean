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

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2302_02607.Defs
public import TauCeti.Analysis.Matrix.EuclideanLin
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Target-based Surrogates in the Deterministic Setting

Deterministic target-surrogate optimization, inner GD sufficient decrease, `m = 1` parametric GD
equivalence, `O(1 / T)` stationarity convergence, and linear regression Newton interpolation for
`arXiv:2302.02607v1` under standard Lean axioms.

## Main declarations
- `apply_innerGDStep_le_sub`, `apply_innerGDLoop_le_sub`, `apply_innerGDLoop_le_sub_norm_sq`:
  inner-loop GD sufficient decrease on a `β`-smooth surrogate.
- `innerGDLoop_one_eq_paramGDUpdate`, `detSurrogateSeq_succ_eq_paramGDUpdate`,
  `detSurrogateSeq_eq_iterate_paramGDUpdate`: `m = 1` equivalence with parametric GD.
- `compObjective_le_of_isMinOn_targetSurrogate`, `compObjective_innerGDLoop_le_sub`,
  `compObjective_innerGDLoop_le`, `norm_grad_compObjective_sq_le_two_mul_sub`,
  `avg_norm_grad_compObjective_sq_le`, `min_norm_grad_compObjective_sq_le`,
  `exists_lt_norm_grad_compObjective_sq_le`: composite descent and `O(1 / T)` stationarity rate.
- `lemma_deterministic_algo_printed_sign_counterexample`: counterexample refuting the reversed
  inequality sign in `lemma:deterministic-algo`.
- `leastSquaresTargetLoss`, `targetSurrogate_leastSquares_eq`,
  `isMinOn_targetSurrogate_leastSquares_iff`, `isMinOn_targetSurrogate_leastSquares_unique_eq`,
  `isMinOn_targetSurrogate_matrixLeastSquares_eq`, `leastSquares_twoDim_detSurrogate_witness`:
  linear regression target surrogate, normal equations, damped Newton step, and 2D witness.

## Source correspondence
`Sections/Deterministic.tex` (`sec:method-deterministic`, `alg:generic`) and `Appendix/Proofs.tex`
(`app:proofs-deterministic`, `lemma:deterministic-algo`).

## Formalization Notes
`Appendix/Proofs.tex:6` (`lemma:deterministic-algo`) prints `h(θ_{t+1}) ≥ h(θ_t)` instead of
`h(θ_{t+1}) ≤ h(θ_t)` (`Appendix/Proofs.tex:22`); repaired here alongside
`lemma_deterministic_algo_printed_sign_counterexample` (`README.md#formalization-notes`).
-/

public section
noncomputable section

namespace Papers.arxiv_2302_02607

open Filter Set Topology TauCeti
open scoped BigOperators InnerProductSpace Matrix

/-! ### Inner-loop gradient-descent sufficient decrease -/

section InnerLoopDescent
variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]

/-- One inner gradient-descent step with step-size `1 / β` on a `β`-smooth function `g` (`0 < β`)
decreases `g` by at least `(1 / (2 * β)) * ‖gradG ω‖ ^ 2`. -/
theorem apply_innerGDStep_le_sub {β : ℝ} {g : Θ → ℝ} {gradG : Θ → Θ}
    (hsmooth : HasLipschitzGrad β g gradG) (hβ : 0 < β) (ω : Θ) :
    g (innerGDStep gradG (1 / β) ω) ≤ g ω - 1 / (2 * β) * ‖gradG ω‖ ^ 2 := by
  have hub := hsmooth.apply_le_add_inner_add_div_norm_sq ω (innerGDStep gradG (1 / β) ω)
  have hdiff : innerGDStep gradG (1 / β) ω - ω = -((1 / β) • gradG ω) := by
    rw [innerGDStep_apply]; abel
  rw [hdiff, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
    norm_smul, Real.norm_of_nonneg (by positivity), mul_pow] at hub
  have hcalc : -((1 / β) * ‖gradG ω‖ ^ 2) + β / 2 * ((1 / β) ^ 2 * ‖gradG ω‖ ^ 2) =
      -(1 / (2 * β) * ‖gradG ω‖ ^ 2) := by field_simp [hβ.ne']; ring
  linarith

/-- Running `m` inner gradient-descent steps with step-size `1 / β` on a `β`-smooth function `g`
(`0 < β`) decreases `g` by at least `(1 / (2 * β))` times the sum of squared gradient norms. -/
theorem apply_innerGDLoop_le_sub {β : ℝ} {g : Θ → ℝ} {gradG : Θ → Θ}
    (hsmooth : HasLipschitzGrad β g gradG) (hβ : 0 < β) (m : ℕ) (θt : Θ) :
    g (innerGDLoop gradG (1 / β) m θt) ≤
      g θt - 1 / (2 * β) * ∑ k ∈ Finset.range m, ‖gradG (innerGDLoop gradG (1 / β) k θt)‖ ^ 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hstep := apply_innerGDStep_le_sub hsmooth hβ (innerGDLoop gradG (1 / β) k θt)
    rw [innerGDLoop_succ, Finset.sum_range_succ, mul_add]; linarith

/-- For `1 ≤ m`, `m` inner gradient-descent steps with step-size `1 / β` on a `β`-smooth function
`g` (`0 < β`) decrease `g` by at least `(1 / (2 * β)) * ‖gradG θt‖ ^ 2`. -/
theorem apply_innerGDLoop_le_sub_norm_sq {β : ℝ} {g : Θ → ℝ} {gradG : Θ → Θ}
    (hsmooth : HasLipschitzGrad β g gradG) (hβ : 0 < β) {m : ℕ} (hm : 1 ≤ m) (θt : Θ) :
    g (innerGDLoop gradG (1 / β) m θt) ≤ g θt - 1 / (2 * β) * ‖gradG θt‖ ^ 2 := by
  have hloop := apply_innerGDLoop_le_sub hsmooth hβ m θt
  have hmem : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum
    (f := fun k ↦ ‖gradG (innerGDLoop gradG (1 / β) k θt)‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hmem
  rw [innerGDLoop_zero] at hle
  have hpos : 0 ≤ 1 / (2 * β) := by positivity
  linarith [mul_le_mul_of_nonneg_left hle hpos]
end InnerLoopDescent

/-! ### Equivalence with parametric gradient descent for a single inner step -/

section SingleStepEquivalence
variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]

/-- When `gradSurr θt θt = gradH θt`, one inner GD step coincides with `paramGDUpdate`. -/
theorem innerGDLoop_one_eq_paramGDUpdate {gradSurr : Θ → Θ → Θ} {gradH : Θ → Θ} (α : ℝ) {θt : Θ}
    (hgrad : gradSurr θt θt = gradH θt) :
    innerGDLoop (gradSurr θt) α 1 θt = paramGDUpdate gradH α θt := by
  rw [innerGDLoop_one, paramGDUpdate_apply, hgrad]

/-- At any outer iteration `t` with `m t = 1` and matching gradient at the expansion point, the
deterministic surrogate sequence performs one parametric gradient-descent update. -/
theorem detSurrogateSeq_succ_eq_paramGDUpdate {gradSurr : Θ → Θ → Θ} {gradH : Θ → Θ} {m : ℕ → ℕ}
    (α : ℝ) (θ₀ : Θ) {t : ℕ} (hm : m t = 1)
    (hgrad : gradSurr (detSurrogateSeq gradSurr m α θ₀ t)
      (detSurrogateSeq gradSurr m α θ₀ t) = gradH (detSurrogateSeq gradSurr m α θ₀ t)) :
    detSurrogateSeq gradSurr m α θ₀ (t + 1) =
      paramGDUpdate gradH α (detSurrogateSeq gradSurr m α θ₀ t) := by
  rw [detSurrogateSeq_succ, hm, innerGDLoop_one_eq_paramGDUpdate α hgrad]

/-- On a Hilbert parameter space `Θ`, chain-rule differentiability of `ℓ`, `f`, `targetSurrogate`,
and `compObjective` implies that `detSurrogateSeq` with `m ≡ 1` equals iterated `paramGDUpdate`. -/
theorem detSurrogateSeq_eq_iterate_paramGDUpdate [CompleteSpace Θ] {Z : Type*}
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] {ℓ : Z → ℝ} {gradL : Z → Z} {f : Θ → Z}
    {Df : Θ → Θ →L[ℝ] Z} {gradSurr : Θ → Θ → Θ} {gradH : Θ → Θ} {m : ℕ → ℕ} (η α : ℝ) (θ₀ : Θ)
    (hm : ∀ s, m s = 1) (hℓ : ∀ z, HasFDerivAt ℓ (innerSL ℝ (gradL z)) z)
    (hf : ∀ θ, HasFDerivAt f (Df θ) θ)
    (hg : ∀ θt, HasFDerivAt (targetSurrogate ℓ gradL f η θt) (innerSL ℝ (gradSurr θt θt)) θt)
    (hh : ∀ θ, HasFDerivAt (compObjective ℓ f) (innerSL ℝ (gradH θ)) θ) (t : ℕ) :
    detSurrogateSeq gradSurr m α θ₀ t = (paramGDUpdate gradH α)^[t] θ₀ := by
  induction t with
  | zero => simp
  | succ s ih =>
    let θs := detSurrogateSeq gradSurr m α θ₀ s
    have hgrad : gradSurr θs θs = gradH θs :=
      grad_targetSurrogate_self_eq (hℓ (f θs)) (hf θs) η (hg θs) (hh θs)
    rw [detSurrogateSeq_succ_eq_paramGDUpdate α θ₀ (hm s) hgrad, ih, Function.iterate_succ_apply']
end SingleStepEquivalence

/-! ### Composite majorization, descent, and `O(1 / T)` stationarity convergence -/

/-- Exact global minimization of the majorizing target surrogate `targetSurrogate` (`0 < η ≤ 1 / L`)
monotonically decreases the composite objective `compObjective ℓ f`. -/
theorem compObjective_le_of_isMinOn_targetSurrogate {Θ Z : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] {L η : ℝ} {ℓ : Z → ℝ} {gradL : Z → Z} (f : Θ → Z)
    (hsmoothL : HasLipschitzGrad L ℓ gradL) (hL : 0 < L) (hη : 0 < η) (hηL : η ≤ 1 / L)
    {θt θNext : Θ} (hmin : IsMinOn (targetSurrogate ℓ gradL f η θt) univ θNext) :
    compObjective ℓ f θNext ≤ compObjective ℓ f θt :=
  (compObjective_le_targetSurrogate f hsmoothL hL hη hηL θt θNext).trans <|
    (hmin (mem_univ θt)).trans_eq (targetSurrogate_self ℓ gradL f η θt)

section DeterministicConvergence
variable {Θ Z : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Sharp per-iteration composite descent for `m` inner gradient-descent steps with step-size
`1 / β` when `ℓ` is `L`-smooth (`0 < L`), `0 < η ≤ 1 / L`, and `targetSurrogate` is `β`-smooth. -/
theorem compObjective_innerGDLoop_le_sub {L η β : ℝ} {ℓ : Z → ℝ} {gradL : Z → Z} {f : Θ → Z}
    {gradSurr : Θ → Θ → Θ} (hsmoothL : HasLipschitzGrad L ℓ gradL) (hL : 0 < L) (hη : 0 < η)
    (hηL : η ≤ 1 / L) {θt : Θ}
    (hsmoothG : HasLipschitzGrad β (targetSurrogate ℓ gradL f η θt) (gradSurr θt)) (hβ : 0 < β)
    (m : ℕ) :
    compObjective ℓ f (innerGDLoop (gradSurr θt) (1 / β) m θt) ≤
      compObjective ℓ f θt - 1 / (2 * β) *
        ∑ k ∈ Finset.range m, ‖gradSurr θt (innerGDLoop (gradSurr θt) (1 / β) k θt)‖ ^ 2 := by
  have hmaj := compObjective_le_targetSurrogate f hsmoothL hL hη hηL θt
    (innerGDLoop (gradSurr θt) (1 / β) m θt)
  have hloop := apply_innerGDLoop_le_sub hsmoothG hβ m θt
  rw [targetSurrogate_self] at hloop; exact hmaj.trans hloop

/-- Monotone descent `h(θ_{t+1}) ≤ h(θ_t)` of the composite objective after `m` inner
gradient-descent steps with step-size `1 / β` on a `β`-smooth target surrogate (`0 < η ≤ 1 / L`). -/
theorem compObjective_innerGDLoop_le {L η β : ℝ} {ℓ : Z → ℝ} {gradL : Z → Z} {f : Θ → Z}
    {gradSurr : Θ → Θ → Θ} (hsmoothL : HasLipschitzGrad L ℓ gradL) (hL : 0 < L) (hη : 0 < η)
    (hηL : η ≤ 1 / L) {θt : Θ}
    (hsmoothG : HasLipschitzGrad β (targetSurrogate ℓ gradL f η θt) (gradSurr θt)) (hβ : 0 < β)
    (m : ℕ) :
    compObjective ℓ f (innerGDLoop (gradSurr θt) (1 / β) m θt) ≤ compObjective ℓ f θt := by
  have hsub := compObjective_innerGDLoop_le_sub hsmoothL hL hη hηL hsmoothG hβ m
  linarith [mul_nonneg (by positivity : 0 ≤ 1 / (2 * β))
    (Finset.sum_nonneg fun k (_ : k ∈ Finset.range m) ↦
      sq_nonneg ‖gradSurr θt (innerGDLoop (gradSurr θt) (1 / β) k θt)‖)]

/-- Per-iteration composite gradient-norm bound `‖∇h(θ_t)‖^2 ≤ 2 * β * (h(θ_t) - h(θ_{t+1}))` for
any `1 ≤ m` inner gradient-descent steps with step-size `1 / β`. -/
theorem norm_grad_compObjective_sq_le_two_mul_sub [CompleteSpace Θ] {L η β : ℝ} {ℓ : Z → ℝ}
    {gradL : Z → Z} {f : Θ → Z} {Df : Θ →L[ℝ] Z} {gradSurr : Θ → Θ → Θ} {gradH : Θ → Θ}
    (hsmoothL : HasLipschitzGrad L ℓ gradL) (hL : 0 < L) (hη : 0 < η) (hηL : η ≤ 1 / L)
    {θt : Θ} (hsmoothG : HasLipschitzGrad β (targetSurrogate ℓ gradL f η θt) (gradSurr θt))
    (hβ : 0 < β) (hf : HasFDerivAt f Df θt)
    (hh : HasFDerivAt (compObjective ℓ f) (innerSL ℝ (gradH θt)) θt) {m : ℕ} (hm : 1 ≤ m) :
    ‖gradH θt‖ ^ 2 ≤ 2 * β * (compObjective ℓ f θt -
      compObjective ℓ f (innerGDLoop (gradSurr θt) (1 / β) m θt)) := by
  have hgrad := grad_targetSurrogate_self_eq (hsmoothL.hasFDerivAt (f θt)) hf η
    (hsmoothG.hasFDerivAt θt) hh
  have hmaj := compObjective_le_targetSurrogate f hsmoothL hL hη hηL θt
    (innerGDLoop (gradSurr θt) (1 / β) m θt)
  have hloop := apply_innerGDLoop_le_sub_norm_sq hsmoothG hβ hm θt
  rw [targetSurrogate_self, hgrad] at hloop
  have hstep := hmaj.trans hloop
  have hpos : 0 < 2 * β := by positivity
  have hmul : 2 * β * (1 / (2 * β) * ‖gradH θt‖ ^ 2) ≤
      2 * β * (compObjective ℓ f θt - compObjective ℓ f (innerGDLoop (gradSurr θt) (1 / β) m θt)) :=
    mul_le_mul_of_nonneg_left (by linarith) hpos.le
  have hlhs : 2 * β * (1 / (2 * β) * ‖gradH θt‖ ^ 2) = ‖gradH θt‖ ^ 2 := by field_simp [hpos.ne']
  rwa [hlhs] at hmul

section TrajectoryStationarity
variable [CompleteSpace Θ] {L η β hStar : ℝ} {ℓ : Z → ℝ} {gradL : Z → Z} {f : Θ → Z}
  {Df : Θ → Θ →L[ℝ] Z} {gradSurr : Θ → Θ → Θ} {gradH : Θ → Θ} {m : ℕ → ℕ} {θ₀ : Θ} {T : ℕ}

/-- Average squared gradient norm `O(1 / T)` bound along `detSurrogateSeq gradSurr m (1 / β) θ₀`
when `compObjective ℓ f` is lower-bounded by `hStar`. -/
theorem avg_norm_grad_compObjective_sq_le (hT : 1 ≤ T) (hsmoothL : HasLipschitzGrad L ℓ gradL)
    (hL : 0 < L) (hη : 0 < η) (hηL : η ≤ 1 / L) (hβ : 0 < β)
    (hsmoothG : ∀ t < T, HasLipschitzGrad β
      (targetSurrogate ℓ gradL f η (detSurrogateSeq gradSurr m (1 / β) θ₀ t))
      (gradSurr (detSurrogateSeq gradSurr m (1 / β) θ₀ t)))
    (hf : ∀ θ, HasFDerivAt f (Df θ) θ)
    (hh : ∀ θ, HasFDerivAt (compObjective ℓ f) (innerSL ℝ (gradH θ)) θ)
    (hm : ∀ t < T, 1 ≤ m t) (hbound : ∀ θ, hStar ≤ compObjective ℓ f θ) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ‖gradH (detSurrogateSeq gradSurr m (1 / β) θ₀ t)‖ ^ 2 ≤
      2 * β * (compObjective ℓ f θ₀ - hStar) / (T : ℝ) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hsum : ∑ t ∈ Finset.range T, ‖gradH (detSurrogateSeq gradSurr m (1 / β) θ₀ t)‖ ^ 2 ≤
      ∑ t ∈ Finset.range T, 2 * β * (compObjective ℓ f (detSurrogateSeq gradSurr m (1 / β) θ₀ t) -
        compObjective ℓ f (detSurrogateSeq gradSurr m (1 / β) θ₀ (t + 1))) :=
    Finset.sum_le_sum fun t ht ↦ by
      have ht' : t < T := Finset.mem_range.mp ht
      rw [detSurrogateSeq_succ]
      exact norm_grad_compObjective_sq_le_two_mul_sub hsmoothL hL hη hηL (hsmoothG t ht') hβ
        (hf _) (hh _) (hm t ht')
  rw [← Finset.mul_sum,
    Finset.sum_range_sub' (fun t ↦ compObjective ℓ f (detSurrogateSeq gradSurr m (1 / β) θ₀ t)) T,
    detSurrogateSeq_zero] at hsum
  have htot : ∑ t ∈ Finset.range T, ‖gradH (detSurrogateSeq gradSurr m (1 / β) θ₀ t)‖ ^ 2 ≤
      2 * β * (compObjective ℓ f θ₀ - hStar) :=
    hsum.trans (mul_le_mul_of_nonneg_left
      (by linarith [hbound (detSurrogateSeq gradSurr m (1 / β) θ₀ T)]) (by positivity))
  rw [div_eq_inv_mul (2 * β * (compObjective ℓ f θ₀ - hStar)) (T : ℝ)]
  exact mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hTpos.le)

/-- Minimum squared gradient norm `O(1 / T)` stationarity guarantee over `t ∈ Fin T` for
`detSurrogateSeq gradSurr m (1 / β) θ₀`. -/
theorem min_norm_grad_compObjective_sq_le [NeZero T] (hsmoothL : HasLipschitzGrad L ℓ gradL)
    (hL : 0 < L) (hη : 0 < η) (hηL : η ≤ 1 / L) (hβ : 0 < β)
    (hsmoothG : ∀ t < T, HasLipschitzGrad β
      (targetSurrogate ℓ gradL f η (detSurrogateSeq gradSurr m (1 / β) θ₀ t))
      (gradSurr (detSurrogateSeq gradSurr m (1 / β) θ₀ t)))
    (hf : ∀ θ, HasFDerivAt f (Df θ) θ)
    (hh : ∀ θ, HasFDerivAt (compObjective ℓ f) (innerSL ℝ (gradH θ)) θ)
    (hm : ∀ t < T, 1 ≤ m t) (hbound : ∀ θ, hStar ≤ compObjective ℓ f θ) :
    (Finset.univ : Finset (Fin T)).inf' Finset.univ_nonempty
        (fun t ↦ ‖gradH (detSurrogateSeq gradSurr m (1 / β) θ₀ t.val)‖ ^ 2) ≤
      2 * β * (compObjective ℓ f θ₀ - hStar) / (T : ℝ) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (NeZero.pos T)
  have havg := avg_norm_grad_compObjective_sq_le (Nat.succ_le_of_lt (NeZero.pos T)) hsmoothL hL
    hη hηL hβ hsmoothG hf hh hm hbound
  set μ := (Finset.univ : Finset (Fin T)).inf' Finset.univ_nonempty
    (fun t ↦ ‖gradH (detSurrogateSeq gradSurr m (1 / β) θ₀ t.val)‖ ^ 2)
  have hle_sum : (T : ℝ) * μ ≤
      ∑ t ∈ Finset.range T, ‖gradH (detSurrogateSeq gradSurr m (1 / β) θ₀ t)‖ ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    calc (T : ℝ) * μ = ∑ _t : Fin T, μ := by simp [nsmul_eq_mul]
      _ ≤ ∑ t : Fin T, ‖gradH (detSurrogateSeq gradSurr m (1 / β) θ₀ t.val)‖ ^ 2 :=
        Finset.sum_le_sum fun t ht ↦ Finset.inf'_le _ ht
  exact ((inv_mul_cancel_left₀ hTpos.ne' μ).symm.trans_le
    (mul_le_mul_of_nonneg_left hle_sum (inv_nonneg.mpr hTpos.le))).trans havg

/-- Existential iterate stationarity guarantee: for `1 ≤ T`, there exists an outer iterate `t < T`
along `detSurrogateSeq` with `‖gradH θ_t‖ ^ 2 ≤ 2 * β * (compObjective ℓ f θ₀ - hStar) / T`. -/
theorem exists_lt_norm_grad_compObjective_sq_le (hT : 1 ≤ T)
    (hsmoothL : HasLipschitzGrad L ℓ gradL) (hL : 0 < L) (hη : 0 < η) (hηL : η ≤ 1 / L) (hβ : 0 < β)
    (hsmoothG : ∀ t < T, HasLipschitzGrad β
      (targetSurrogate ℓ gradL f η (detSurrogateSeq gradSurr m (1 / β) θ₀ t))
      (gradSurr (detSurrogateSeq gradSurr m (1 / β) θ₀ t)))
    (hf : ∀ θ, HasFDerivAt f (Df θ) θ)
    (hh : ∀ θ, HasFDerivAt (compObjective ℓ f) (innerSL ℝ (gradH θ)) θ)
    (hm : ∀ t < T, 1 ≤ m t) (hbound : ∀ θ, hStar ≤ compObjective ℓ f θ) :
    ∃ t < T, ‖gradH (detSurrogateSeq gradSurr m (1 / β) θ₀ t)‖ ^ 2 ≤
      2 * β * (compObjective ℓ f θ₀ - hStar) / (T : ℝ) := by
  let _inst : NeZero T := ⟨by omega⟩
  have hmin := min_norm_grad_compObjective_sq_le hsmoothL hL hη hηL hβ hsmoothG hf hh hm hbound
  obtain ⟨t, _, ht⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun t : Fin T ↦ ‖gradH (detSurrogateSeq gradSurr m (1 / β) θ₀ t.val)‖ ^ 2)
  exact ⟨t.val, t.isLt, ht ▸ hmin⟩

end TrajectoryStationarity
end DeterministicConvergence

/-! ### Counterexample to the reversed inequality direction on `EuclideanSpace ℝ (Fin 1)` -/

/-- On `Θ = Z = EuclideanSpace ℝ (Fin 1)` with `ℓ z = ‖z‖ ^ 2 / 2`, `f = id`, `L = 1`, `η = 1`,
`β = 1`, `m ≡ 1`, and `θ₀ = EuclideanSpace.single 0 1`, all smoothness, step-size, chain-rule, and
lower-bound assumptions hold jointly, while `compObjective ℓ id θ₁ = 0 < 1 / 2 =
compObjective ℓ id θ₀`, refuting `compObjective ℓ id θ₁ ≥ compObjective ℓ id θ₀`. -/
theorem lemma_deterministic_algo_printed_sign_counterexample :
    let ℓ : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ ‖z‖ ^ 2 / 2
    let θ₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let θ₁ := detSurrogateSeq (fun _ ↦ id) (fun _ ↦ 1) (1 / (1 : ℝ)) θ₀ 1
    HasLipschitzGrad 1 ℓ id ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 / (1 : ℝ) ∧
      (∀ θt : EuclideanSpace ℝ (Fin 1), HasLipschitzGrad 1 (targetSurrogate ℓ id id 1 θt) id) ∧
      (∀ θ : EuclideanSpace ℝ (Fin 1),
        HasFDerivAt (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) θ) ∧
      (∀ θ : EuclideanSpace ℝ (Fin 1), HasFDerivAt (compObjective ℓ id) (innerSL ℝ θ) θ) ∧
      (∀ θ : EuclideanSpace ℝ (Fin 1), 0 ≤ compObjective ℓ id θ) ∧
      compObjective ℓ id θ₀ = 1 / 2 ∧ compObjective ℓ id θ₁ = 0 ∧
      ¬ (compObjective ℓ id θ₁ ≥ compObjective ℓ id θ₀) := by
  dsimp only
  have hsurr_eq : ∀ θt : EuclideanSpace ℝ (Fin 1),
      targetSurrogate (fun z ↦ ‖z‖ ^ 2 / 2) id id 1 θt = fun θ ↦ ‖θ‖ ^ 2 / 2 := fun θt ↦ by
    ext θ; rw [targetSurrogate_def]; simp only [id_eq]
    have hsplit : θ = θt + (θ - θt) := (add_sub_cancel θt θ).symm
    have hnsq : ‖θ‖ ^ 2 = ‖θt‖ ^ 2 + 2 * ⟪θt, θ - θt⟫_ℝ + ‖θ - θt‖ ^ 2 := by
      conv_lhs => rw [hsplit]; exact norm_add_sq_real θt (θ - θt)
    linarith
  have hθ₀_norm : ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  have hθ₁_eq : detSurrogateSeq (fun _ ↦ (id : EuclideanSpace ℝ (Fin 1) → _)) (fun _ ↦ 1)
      (1 / (1 : ℝ)) (EuclideanSpace.single 0 1) 1 = 0 := by
    rw [detSurrogateSeq_succ, detSurrogateSeq_zero, innerGDLoop_one]; simp
  refine ⟨hasLipschitzGrad_half_norm_sq, by norm_num, by norm_num,
    fun θt ↦ by rw [hsurr_eq θt]; exact hasLipschitzGrad_half_norm_sq, fun θ ↦ hasFDerivAt_id θ,
    fun θ ↦ by rw [compObjective_def]; exact hasLipschitzGrad_half_norm_sq.hasFDerivAt θ,
    fun θ ↦ by rw [compObjective_apply]; positivity,
    by simp only [compObjective_apply, id_eq, hθ₀_norm],
    by rw [hθ₁_eq, compObjective_apply]; simp,
    by simp only [hθ₁_eq, compObjective_apply, id_eq, norm_zero, hθ₀_norm]; norm_num⟩

/-! ### Linear regression target surrogate, normal equations, and Newton interpolation -/

section LeastSquaresLoss
/-- Least-squares target loss `ℓ(z) := (1 / 2) * ‖z - y‖ ^ 2` on a real normed space. -/
def leastSquaresTargetLoss {Z : Type*} [NormedAddCommGroup Z] (y z : Z) : ℝ := 1 / 2 * ‖z - y‖ ^ 2
lemma leastSquaresTargetLoss_def {Z : Type*} [NormedAddCommGroup Z] (y z : Z) :
    leastSquaresTargetLoss y z = 1 / 2 * ‖z - y‖ ^ 2 := by rfl
@[simp] theorem leastSquaresTargetLoss_apply {Z : Type*} [NormedAddCommGroup Z] (y z : Z) :
    leastSquaresTargetLoss y z = 1 / 2 * ‖z - y‖ ^ 2 := by rfl

/-- Gradient `∇_z ℓ(z) = z - y` of `leastSquaresTargetLoss y`. -/
def leastSquaresTargetGrad {Z : Type*} [AddCommGroup Z] (y z : Z) : Z := z - y
lemma leastSquaresTargetGrad_def {Z : Type*} [AddCommGroup Z] (y z : Z) :
    leastSquaresTargetGrad y z = z - y := by rfl
@[simp] theorem leastSquaresTargetGrad_apply {Z : Type*} [AddCommGroup Z] (y z : Z) :
    leastSquaresTargetGrad y z = z - y := by rfl

/-- The least-squares target loss `leastSquaresTargetLoss y` is `1`-smooth in the target space. -/
theorem hasLipschitzGrad_leastSquaresTargetLoss {Z : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] (y : Z) :
    HasLipschitzGrad 1 (leastSquaresTargetLoss y) (leastSquaresTargetGrad y) := by
  rw [hasLipschitzGrad_iff]
  refine ⟨by norm_num, fun z ↦ ?_, fun z₁ z₂ ↦ by simp [leastSquaresTargetGrad_apply,
    sub_sub_sub_cancel_right]⟩
  have hcomp := (hasLipschitzGrad_half_norm_sq.hasFDerivAt (z - y)).comp z
    ((hasFDerivAt_id z).sub_const y)
  have hfn : ((fun x : Z ↦ ‖x‖ ^ 2 / 2) ∘ fun x : Z ↦ id x - y) = leastSquaresTargetLoss y := by
    ext x; change ‖x - y‖ ^ 2 / 2 = 1 / 2 * ‖x - y‖ ^ 2; ring
  rwa [hfn, ContinuousLinearMap.comp_id, ← leastSquaresTargetGrad_apply] at hcomp

/-- Explicit linear regression target-surrogate formula `(1 / 2) * ‖X θt - y‖ ^ 2 +
⟪X θt - y, X (θ - θt)⟫ + (1 / (2 * η)) * ‖X (θ - θt)‖ ^ 2`. -/
theorem targetSurrogate_leastSquares_eq {Θ Z : Type*} [NormedAddCommGroup Θ]
    [InnerProductSpace ℝ Θ] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (X : Θ →L[ℝ] Z) (y : Z) (η : ℝ) (θt θ : Θ) :
    targetSurrogate (leastSquaresTargetLoss y) (leastSquaresTargetGrad y) X η θt θ =
      1 / 2 * ‖X θt - y‖ ^ 2 + ⟪X θt - y, X (θ - θt)⟫_ℝ + 1 / (2 * η) * ‖X (θ - θt)‖ ^ 2 := by
  rw [targetSurrogate_def, leastSquaresTargetLoss_apply, leastSquaresTargetGrad_apply, map_sub]
end LeastSquaresLoss

section LeastSquaresHilbert
variable {Θ Z : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- Parameter-space gradient `X^* (X θ - y)` of the composite least-squares objective. -/
def leastSquaresParamGrad (X : Θ →L[ℝ] Z) (y : Z) (θ : Θ) : Θ := X.adjoint (X θ - y)
lemma leastSquaresParamGrad_def (X : Θ →L[ℝ] Z) (y : Z) (θ : Θ) :
    leastSquaresParamGrad X y θ = X.adjoint (X θ - y) := by rfl
@[simp] theorem leastSquaresParamGrad_apply (X : Θ →L[ℝ] Z) (y : Z) (θ : Θ) :
    leastSquaresParamGrad X y θ = X.adjoint (X θ - y) := by rfl

/-- Parameter-space gradient `X^* ((X θt - y) + η⁻¹ • X (θ - θt))` of the target surrogate. -/
def leastSquaresSurrogateGrad (X : Θ →L[ℝ] Z) (y : Z) (η : ℝ) (θt θ : Θ) : Θ :=
  X.adjoint ((X θt - y) + η⁻¹ • X (θ - θt))
lemma leastSquaresSurrogateGrad_def (X : Θ →L[ℝ] Z) (y : Z) (η : ℝ) (θt θ : Θ) :
    leastSquaresSurrogateGrad X y η θt θ = X.adjoint ((X θt - y) + η⁻¹ • X (θ - θt)) := by rfl
@[simp] theorem leastSquaresSurrogateGrad_self (X : Θ →L[ℝ] Z) (y : Z) (η : ℝ) (θt : Θ) :
    leastSquaresSurrogateGrad X y η θt θt = leastSquaresParamGrad X y θt := by
  simp [leastSquaresSurrogateGrad_def]

private lemma targetSurrogate_leastSquares_taylor (X : Θ →L[ℝ] Z) (y : Z) {η : ℝ} (hη : η ≠ 0)
    (θt φ θ : Θ) :
    targetSurrogate (leastSquaresTargetLoss y) (leastSquaresTargetGrad y) X η θt θ =
      targetSurrogate (leastSquaresTargetLoss y) (leastSquaresTargetGrad y) X η θt φ +
        ⟪leastSquaresSurrogateGrad X y η θt φ, θ - φ⟫_ℝ + 1 / (2 * η) * ‖X (θ - φ)‖ ^ 2 := by
  rw [targetSurrogate_leastSquares_eq, targetSurrogate_leastSquares_eq,
    leastSquaresSurrogateGrad_def, ContinuousLinearMap.adjoint_inner_left]
  have hsplit : X (θ - θt) = X (φ - θt) + X (θ - φ) := by rw [← map_add]; congr 1; abel
  have hnsq : ‖X (θ - θt)‖ ^ 2 =
      ‖X (φ - θt)‖ ^ 2 + 2 * ⟪X (φ - θt), X (θ - φ)⟫_ℝ + ‖X (θ - φ)‖ ^ 2 := by
    rw [hsplit]; exact norm_add_sq_real _ _
  have hinner : ⟪X θt - y, X (θ - θt)⟫_ℝ =
      ⟪X θt - y, X (φ - θt)⟫_ℝ + ⟪X θt - y, X (θ - φ)⟫_ℝ := by rw [hsplit, inner_add_right]
  rw [inner_add_left, real_inner_smul_left, hinner, hnsq]; field_simp [hη]; ring

/-- Fréchet differentiability of the composite least-squares objective with gradient
`leastSquaresParamGrad X y θ`. -/
theorem hasFDerivAt_compObjective_leastSquares (X : Θ →L[ℝ] Z) (y : Z) (θ : Θ) :
    HasFDerivAt (compObjective (leastSquaresTargetLoss y) X)
      (innerSL ℝ (leastSquaresParamGrad X y θ)) θ := by
  rw [compObjective_def]
  have hcomp : HasFDerivAt (leastSquaresTargetLoss y ∘ X)
      ((innerSL ℝ (leastSquaresTargetGrad y (X θ))).comp X) θ :=
    HasFDerivAt.comp θ ((hasLipschitzGrad_leastSquaresTargetLoss y).hasFDerivAt (X θ)) X.hasFDerivAt
  have hclm : (innerSL ℝ (leastSquaresTargetGrad y (X θ))).comp X =
      innerSL ℝ (leastSquaresParamGrad X y θ) := by
    ext v; rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, innerSL_apply_apply,
      leastSquaresTargetGrad_apply, leastSquaresParamGrad_apply,
      ContinuousLinearMap.adjoint_inner_left]
  rwa [hclm] at hcomp

/-- For `0 < η`, the linear regression target surrogate is `(‖X‖ ^ 2 / η)`-smooth with gradient
`leastSquaresSurrogateGrad X y η θt`. -/
theorem hasLipschitzGrad_targetSurrogate_leastSquares (X : Θ →L[ℝ] Z) (y : Z) {η : ℝ} (hη : 0 < η)
    (θt : Θ) :
    HasLipschitzGrad (‖X‖ ^ 2 / η)
      (targetSurrogate (leastSquaresTargetLoss y) (leastSquaresTargetGrad y) X η θt)
      (leastSquaresSurrogateGrad X y η θt) := by
  rw [hasLipschitzGrad_iff]; refine ⟨by positivity, fun φ ↦ ?_, fun φ₁ φ₂ ↦ ?_⟩
  · have hsub : HasFDerivAt (fun θ ↦ X θ - X θt) X φ := X.hasFDerivAt.sub_const (X θt)
    have hlin : HasFDerivAt (fun θ ↦ ⟪X θt - y, X θ - X θt⟫_ℝ) ((innerSL ℝ (X θt - y)).comp X) φ :=
      HasFDerivAt.comp φ (innerSL ℝ (X θt - y)).hasFDerivAt hsub
    have hquad_half : HasFDerivAt (fun θ ↦ ‖X θ - X θt‖ ^ 2 / 2)
        ((innerSL ℝ (X φ - X θt)).comp X) φ := by
      simpa [Function.comp_def] using
        HasFDerivAt.comp φ (hasLipschitzGrad_half_norm_sq.hasFDerivAt (X φ - X θt)) hsub
    have htot := ((hasFDerivAt_const (leastSquaresTargetLoss y (X θt)) φ).fun_add hlin).fun_add
      (hquad_half.const_mul η⁻¹)
    have hfn : (fun θ ↦ leastSquaresTargetLoss y (X θt) + ⟪X θt - y, X θ - X θt⟫_ℝ +
        η⁻¹ * (‖X θ - X θt‖ ^ 2 / 2)) =
        targetSurrogate (leastSquaresTargetLoss y) (leastSquaresTargetGrad y) X η θt := by
      ext θ; rw [targetSurrogate_def, leastSquaresTargetGrad_apply]; ring
    have hclm : (0 : Θ →L[ℝ] ℝ) + (innerSL ℝ (X θt - y)).comp X +
        η⁻¹ • (innerSL ℝ (X φ - X θt)).comp X =
        innerSL ℝ (leastSquaresSurrogateGrad X y η θt φ) := by
      ext v; simp only [add_apply, zero_add, ContinuousLinearMap.comp_apply, smul_apply,
        smul_eq_mul, innerSL_apply_apply, leastSquaresSurrogateGrad_def,
        ContinuousLinearMap.adjoint_inner_left, inner_add_left, real_inner_smul_left,
        map_sub X φ θt]
    rwa [hfn, hclm] at htot
  · have hdiff : leastSquaresSurrogateGrad X y η θt φ₁ - leastSquaresSurrogateGrad X y η θt φ₂ =
        η⁻¹ • X.adjoint (X (φ₁ - φ₂)) := by
      rw [leastSquaresSurrogateGrad_def, leastSquaresSurrogateGrad_def, ← map_sub,
        add_sub_add_left_eq_sub, ← smul_sub, map_smul, ← map_sub, sub_sub_sub_cancel_right]
    have hadj : ‖X.adjoint (X (φ₁ - φ₂))‖ ≤ ‖X‖ ^ 2 * ‖φ₁ - φ₂‖ := by
      calc ‖X.adjoint (X (φ₁ - φ₂))‖ ≤ ‖X.adjoint‖ * ‖X (φ₁ - φ₂)‖ := X.adjoint.le_opNorm _
        _ = ‖X‖ * ‖X (φ₁ - φ₂)‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ ‖X‖ * (‖X‖ * ‖φ₁ - φ₂‖) := mul_le_mul_of_nonneg_left (X.le_opNorm _) (norm_nonneg X)
        _ = ‖X‖ ^ 2 * ‖φ₁ - φ₂‖ := by ring
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hadj (by positivity)).trans_eq (by ring)

/-- Normal-equations characterization of exact surrogate minimization (`m = ∞`) in linear
regression: for `0 < η`, `θNext` globally minimizes `targetSurrogate` if and only if
`(X^* ∘ X) (θNext - θt) = -(η • X^* (X θt - y))`. -/
theorem isMinOn_targetSurrogate_leastSquares_iff (X : Θ →L[ℝ] Z) (y : Z) {η : ℝ} (hη : 0 < η)
    (θt θNext : Θ) :
    IsMinOn (targetSurrogate (leastSquaresTargetLoss y) (leastSquaresTargetGrad y) X η θt)
        univ θNext ↔ (X.adjoint.comp X) (θNext - θt) = -(η • X.adjoint (X θt - y)) := by
  constructor
  · intro hmin
    have hgrad0 : leastSquaresSurrogateGrad X y η θt θNext = 0 :=
      (hasLipschitzGrad_targetSurrogate_leastSquares X y hη θt).grad_eq_zero_of_isMin hmin
    have hmul : η • leastSquaresSurrogateGrad X y η θt θNext = 0 := by rw [hgrad0, smul_zero]
    rw [leastSquaresSurrogateGrad_def, map_add, map_smul, smul_add, smul_smul,
      mul_inv_cancel₀ hη.ne', one_smul] at hmul
    exact eq_neg_of_add_eq_zero_right hmul
  · intro hnorm θ _
    change targetSurrogate (leastSquaresTargetLoss y) (leastSquaresTargetGrad y) X η θt θNext ≤
      targetSurrogate (leastSquaresTargetLoss y) (leastSquaresTargetGrad y) X η θt θ
    have hgrad0 : leastSquaresSurrogateGrad X y η θt θNext = 0 := by
      rw [leastSquaresSurrogateGrad_def, map_add, map_smul]
      change X.adjoint (X θt - y) + η⁻¹ • (X.adjoint.comp X) (θNext - θt) = 0
      rw [hnorm, smul_neg, smul_smul, inv_mul_cancel₀ hη.ne', one_smul, add_neg_cancel]
    rw [targetSurrogate_leastSquares_taylor X y hη.ne' θt θNext θ, hgrad0, inner_zero_left,
      add_zero]
    have hpos : 0 ≤ 1 / (2 * η) * ‖X (θ - θNext)‖ ^ 2 := by positivity
    linarith

/-- When the Gram operator `X^* ∘ X` is invertible (`gramEquiv : Θ ≃L[ℝ] Θ`), exact global
minimization of the linear regression target surrogate (`m = ∞`) uniquely yields the damped
parameter-space Newton update `θt - η • gramEquiv.symm (X^* (X θt - y))`, whereas `m = 1` recovers
parametric gradient descent. -/
theorem isMinOn_targetSurrogate_leastSquares_unique_eq (X : Θ →L[ℝ] Z) (gramEquiv : Θ ≃L[ℝ] Θ)
    (hGram : gramEquiv.toContinuousLinearMap = X.adjoint.comp X) (y : Z) {η : ℝ} (hη : 0 < η)
    (α : ℝ) (θt θNext : Θ) :
    innerGDLoop (leastSquaresSurrogateGrad X y η θt) α 1 θt =
        paramGDUpdate (leastSquaresParamGrad X y) α θt ∧
      (IsMinOn (targetSurrogate (leastSquaresTargetLoss y) (leastSquaresTargetGrad y) X η θt)
          univ θNext ↔ θNext = θt - η • gramEquiv.symm (X.adjoint (X θt - y))) := by
  refine ⟨innerGDLoop_one_eq_paramGDUpdate α (leastSquaresSurrogateGrad_self X y η θt), ?_⟩
  rw [isMinOn_targetSurrogate_leastSquares_iff X y hη θt θNext, ← hGram]
  change gramEquiv (θNext - θt) = -(η • X.adjoint (X θt - y)) ↔ _
  rw [← gramEquiv.eq_symm_apply, map_neg, map_smul, sub_eq_iff_eq_add, neg_add_eq_sub]

end LeastSquaresHilbert

section LeastSquaresMatrix

/-- Matrix specialization on `EuclideanSpace`: for `X : Matrix (Fin n) (Fin d) ℝ` with nonsingular
Gram matrix `(Xᵀ * X).det ≠ 0` and `0 < η`, the unique global minimizer of the linear regression
target surrogate equals `θt - η • (Xᵀ * X)⁻¹.toEuclideanLin (Xᵀ.toEuclideanLin (X θt - y))`. -/
theorem isMinOn_targetSurrogate_matrixLeastSquares_eq {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (hdet : (X.transpose * X).det ≠ 0) (y : EuclideanSpace ℝ (Fin n)) {η : ℝ} (hη : 0 < η)
    (θt θNext : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (targetSurrogate (leastSquaresTargetLoss y) (leastSquaresTargetGrad y)
        X.toEuclideanLin.toContinuousLinearMap η θt) univ θNext ↔
      θNext = θt - η • (X.transpose * X)⁻¹.toEuclideanLin
        (X.transpose.toEuclideanLin (X.toEuclideanLin θt - y)) := by
  let Xclm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    X.toEuclideanLin.toContinuousLinearMap
  have hadj : ∀ z : EuclideanSpace ℝ (Fin n), Xclm.adjoint z = X.transpose.toEuclideanLin z :=
    fun z ↦ ext_inner_right ℝ fun v ↦ by
      have hct : X.transpose = X.conjTranspose := by ext i j; simp
      rw [ContinuousLinearMap.adjoint_inner_left, hct,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]; rfl
  let gramCLE := (X.transpose * X).toEuclideanCLE hdet
  have hGram : gramCLE.toContinuousLinearMap = Xclm.adjoint.comp Xclm :=
    ContinuousLinearMap.ext fun v ↦ by
      change (X.transpose * X).toEuclideanCLE hdet v = Xclm.adjoint (X.toEuclideanLin v)
      rw [Matrix.toEuclideanCLE_apply, hadj]; ext i
      change ((X.transpose * X) *ᵥ v.ofLp) i = (X.transpose *ᵥ (X *ᵥ v.ofLp)) i
      rw [Matrix.mulVec_mulVec]
  rw [(isMinOn_targetSurrogate_leastSquares_unique_eq Xclm gramCLE hGram y hη 1 θt θNext).2,
    Matrix.toEuclideanCLE_symm_apply (X.transpose * X) hdet, hadj]; rfl

/-- Concrete 2D anisotropic least-squares witness on `EuclideanSpace ℝ (Fin 2)` with
`X = diag(1, 2)`, `L = 1`, `η = 1`, `β = 4`, `m ≡ 2`, and `T = 4`: all hypotheses hold jointly,
the updates for `m = 1`, `m = 2`, and `m = ∞` from `θ₀ = 0` are pairwise distinct, and the
`O(1 / T)` stationarity guarantee holds at `T = 4`. -/
theorem leastSquares_twoDim_detSurrogate_witness :
    let Xmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let X := Xmat.toEuclideanLin.toContinuousLinearMap
    let y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 2
    let gSurr := leastSquaresSurrogateGrad X y 1
    let gParam := leastSquaresParamGrad X y
    let θOne := innerGDLoop (gSurr 0) (1 / (4 : ℝ)) 1 0
    let θTwo := innerGDLoop (gSurr 0) (1 / (4 : ℝ)) 2 0
    let θNewton := (0 : EuclideanSpace ℝ (Fin 2)) -
      (1 : ℝ) • (Xmat.transpose * Xmat)⁻¹.toEuclideanLin
        (Xmat.transpose.toEuclideanLin (Xmat.toEuclideanLin 0 - y))
    (Xmat.transpose * Xmat).det ≠ 0 ∧
      HasLipschitzGrad 1 (leastSquaresTargetLoss y) (leastSquaresTargetGrad y) ∧
      (∀ θt, HasLipschitzGrad 4
        (targetSurrogate (leastSquaresTargetLoss y) (leastSquaresTargetGrad y) X 1 θt)
        (gSurr θt)) ∧
      compObjective (leastSquaresTargetLoss y) X 0 = 5 / 2 ∧
      θOne ≠ θTwo ∧ θTwo ≠ θNewton ∧
      IsMinOn (targetSurrogate (leastSquaresTargetLoss y) (leastSquaresTargetGrad y) X 1 0)
        univ θNewton ∧
      (Finset.univ : Finset (Fin 4)).inf' Finset.univ_nonempty
        (fun t ↦ ‖gParam (detSurrogateSeq gSurr (fun _ ↦ 2) (1 / (4 : ℝ)) 0 t.val)‖ ^ 2) ≤
        2 * (4 : ℝ) * (compObjective (leastSquaresTargetLoss y) X 0 - 0) / (4 : ℝ) := by
  dsimp only
  set Xmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  set X := Xmat.toEuclideanLin.toContinuousLinearMap
  set y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 2
  set θN : EuclideanSpace ℝ (Fin 2) := (0 : EuclideanSpace ℝ (Fin 2)) -
    (1 : ℝ) • (Xmat.transpose * Xmat)⁻¹.toEuclideanLin
      (Xmat.transpose.toEuclideanLin (Xmat.toEuclideanLin 0 - y))
  let θStar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  have hX_apply : ∀ v : EuclideanSpace ℝ (Fin 2), X v 0 = v 0 ∧ X v 1 = 2 * v 1 := fun v ↦ by
    have hv : ∀ i : Fin 2, X v i = (Xmat *ᵥ v.ofLp) i := fun _ ↦ rfl
    rw [hv 0, hv 1]; simp [Xmat, Matrix.mulVec_diagonal]
  have hX_symm : X.adjoint = X := ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, (hX_apply v).1, (hX_apply v).2, (hX_apply w).1,
      (hX_apply w).2]
    simp only [RCLike.inner_apply, conj_trivial]; ring
  have hX_norm : ‖X‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound X (by norm_num) fun v ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    obtain ⟨h0, h1⟩ := hX_apply v
    simp only [Real.norm_eq_abs, sq_abs, h0, h1]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hdet : (Xmat.transpose * Xmat).det ≠ 0 := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.det_diagonal,
      Fin.prod_univ_two]; norm_num
  have hsmooth4 : ∀ θt : EuclideanSpace ℝ (Fin 2), HasLipschitzGrad 4
      (targetSurrogate (leastSquaresTargetLoss y) (leastSquaresTargetGrad y) X 1 θt)
      (leastSquaresSurrogateGrad X y 1 θt) := fun θt ↦
    (hasLipschitzGrad_targetSurrogate_leastSquares X y (by norm_num) θt).mono
      (by linarith [(sq_le_sq₀ (norm_nonneg X) (by norm_num)).mpr hX_norm])
  have hXθStar : X θStar = y := by
    ext i; fin_cases i
    · change X θStar 0 = y 0; rw [(hX_apply θStar).1]; simp [θStar, y]
    · change X θStar 1 = y 1; rw [(hX_apply θStar).2]; simp [θStar, y]
  have hy0 : y 0 = 1 := by simp [y]
  have hy1 : y 1 = 2 := by simp [y]
  have hobj0 : compObjective (leastSquaresTargetLoss y) X 0 = 5 / 2 := by
    rw [compObjective_apply, leastSquaresTargetLoss_apply, map_zero, zero_sub, norm_neg,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs, hy0, hy1]
    norm_num
  have hminN : IsMinOn (targetSurrogate (leastSquaresTargetLoss y) (leastSquaresTargetGrad y) X 1 0)
      univ θN :=
    (isMinOn_targetSurrogate_matrixLeastSquares_eq Xmat hdet y (by norm_num) 0 _).mpr rfl
  have hN_coord0 : θN 0 = 1 := by
    have hcand : IsMinOn (targetSurrogate (leastSquaresTargetLoss y) (leastSquaresTargetGrad y) X 1
        0) univ θStar := by
      rw [isMinOn_targetSurrogate_leastSquares_iff X y (by norm_num) 0,
        ContinuousLinearMap.comp_apply]; simp [hXθStar]
    have heq : θN = θStar := ((isMinOn_targetSurrogate_matrixLeastSquares_eq Xmat hdet y
      (by norm_num) 0 θStar).mp hcand).symm
    rw [heq]; simp [θStar]
  have hg0 : leastSquaresSurrogateGrad X y 1 0 0 0 = -1 := by
    rw [leastSquaresSurrogateGrad_def, hX_symm]
    simp only [sub_zero, map_zero, smul_zero, add_zero, zero_sub, map_neg, PiLp.neg_apply]
    rw [(hX_apply y).1, hy0]
  have hOne0 : innerGDLoop (leastSquaresSurrogateGrad X y 1 0) (1 / (4 : ℝ)) 1 0 0 = 1 / 4 := by
    rw [innerGDLoop_one, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, hg0]; norm_num
  have hg1 : leastSquaresSurrogateGrad X y 1 0
      (innerGDLoop (leastSquaresSurrogateGrad X y 1 0) (1 / (4 : ℝ)) 1 0) 0 = -(3 / 4) := by
    rw [leastSquaresSurrogateGrad_def, hX_symm, map_add, map_smul]
    simp only [sub_zero, map_zero, zero_sub, map_neg, inv_one, one_smul, PiLp.add_apply,
      PiLp.neg_apply]
    rw [(hX_apply y).1, hy0, (hX_apply _).1, (hX_apply _).1, hOne0]; norm_num
  have hTwo0 : innerGDLoop (leastSquaresSurrogateGrad X y 1 0) (1 / (4 : ℝ)) 2 0 0 = 7 / 16 := by
    rw [innerGDLoop_succ, innerGDStep_apply, PiLp.sub_apply, PiLp.smul_apply, hOne0, hg1]; norm_num
  refine ⟨hdet, hasLipschitzGrad_leastSquaresTargetLoss y, hsmooth4, hobj0, fun h12 ↦ ?_,
    fun h2N ↦ ?_, hminN, ?_⟩
  · linarith [congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h12, hOne0, hTwo0]
  · linarith [congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h2N, hTwo0, hN_coord0]
  · exact min_norm_grad_compObjective_sq_le (hasLipschitzGrad_leastSquaresTargetLoss y)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ _ ↦ hsmooth4 _)
      (fun _ ↦ X.hasFDerivAt) (hasFDerivAt_compObjective_leastSquares X y) (fun _ _ ↦ by omega)
      (fun θ ↦ by rw [compObjective_apply, leastSquaresTargetLoss_apply]; positivity)

end LeastSquaresMatrix

end Papers.arxiv_2302_02607
