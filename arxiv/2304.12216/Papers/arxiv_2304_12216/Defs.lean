module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romain Chor, Milad Sefidgaran, and
   Abdellatif Zaidi, "More Communication Does Not Result in Smaller Generalization Error in
   Federated Learning", arXiv:2304.12216 (v2), https://arxiv.org/abs/2304.12216. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Federated Learning SGD Definitions, Bregman Loss Assumptions, and Locality Lemmas

This module defines the multi-round Federated Learning Stochastic Gradient Descent (FL-SGD)
algorithm, empirical risk on client-round-step sample arrays, Bregman divergence loss and
$L$-smooth gradient conditions, local SGD trajectories and innovation terms, single-sample
replacement (`replaceSample`) with locality invariance identities, and the round-averaged SGD map
used to express conditional expectations over prior communication rounds.

## Main declarations

- **Three-level empirical risk**: `Papers.arxiv_2304_12216.flEmpiricalRisk`,
  `Papers.arxiv_2304_12216.flEmpiricalRisk_def`,
  `Papers.arxiv_2304_12216.flEmpiricalRisk_apply`.
- **Bregman loss and $L$-smoothness**: `Papers.arxiv_2304_12216.IsBregmanLoss`,
  `Papers.arxiv_2304_12216.isBregmanLoss_def`, `Papers.arxiv_2304_12216.isBregmanLoss_iff`,
  `Papers.arxiv_2304_12216.IsBregmanLoss.differentiable`,
  `Papers.arxiv_2304_12216.IsBregmanLoss.continuous_gradient`,
  `Papers.arxiv_2304_12216.IsBregmanLoss.measurable_gradient`,
  `Papers.arxiv_2304_12216.hasGradientAt_bregmanDivergence`,
  `Papers.arxiv_2304_12216.gradient_bregmanDivergence`,
  `Papers.arxiv_2304_12216.IsBregmanLoss.gradient_loss`,
  `Papers.arxiv_2304_12216.IsLSmoothGradient`,
  `Papers.arxiv_2304_12216.isLSmoothGradient_def`,
  `Papers.arxiv_2304_12216.isLSmoothGradient_iff`.
- **Local SGD**: `Papers.arxiv_2304_12216.sgdStep`,
  `Papers.arxiv_2304_12216.sgdStep_def`, `Papers.arxiv_2304_12216.sgdStep_apply`,
  `Papers.arxiv_2304_12216.sgdStep_bregman`, `Papers.arxiv_2304_12216.localSgdIter`,
  `Papers.arxiv_2304_12216.localSgdIter_zero`, `Papers.arxiv_2304_12216.localSgdIter_succ`,
  `Papers.arxiv_2304_12216.localSgdRun`, `Papers.arxiv_2304_12216.localSgdRun_def`,
  `Papers.arxiv_2304_12216.localSgdRun_eq_last`,
  `Papers.arxiv_2304_12216.localSgdRun_zero`.
- **Multi-round FL-SGD and innovations**: `Papers.arxiv_2304_12216.flSgdRoundInit`,
  `Papers.arxiv_2304_12216.flSgdClientIter`, `Papers.arxiv_2304_12216.flSgdClientModel`,
  `Papers.arxiv_2304_12216.flSgdRoundAgg`, `Papers.arxiv_2304_12216.flSgdOutput`,
  `Papers.arxiv_2304_12216.flSgdInnovation`, together with `_zero`/`_succ`/`_of_pos`/`_def`,
  `Papers.arxiv_2304_12216.flSgdOutput_of_oneShot`,
  `Papers.arxiv_2304_12216.flSgdClientModel_eq_sub_innovation`,
  `Papers.arxiv_2304_12216.flSgdRoundAgg_succ_eq_sub`, and
  `Papers.arxiv_2304_12216.flSgdOutput_eq_sub_sum_innovations`.
- **Single-sample replacement and locality**: `Papers.arxiv_2304_12216.replaceSample`,
  `Papers.arxiv_2304_12216.replaceSample_def`, coordinate simp lemmas, locality invariance
  lemmas (`flSgdRoundAgg_replaceSample_of_lt`, `flSgdRoundInit_replaceSample_of_le`,
  `flSgdClientIter_replaceSample_of_ne_client`, `flSgdClientModel_replaceSample_of_ne_client`,
  `flSgdInnovation_replaceSample_of_lt`, `flSgdInnovation_replaceSample_of_eq_ne_client`,
  `flSgdRoundAgg_replaceSample_sub_self`), and round-averaged SGD
  (`Papers.arxiv_2304_12216.avgRoundSgd`, `Papers.arxiv_2304_12216.avgRoundSgd_def`,
  `Papers.arxiv_2304_12216.avgRoundSgd_zero`,
  `Papers.arxiv_2304_12216.avgRoundSgd_replaceSample_invariant`).

## Source correspondence

- `main.tex` (`arXiv:2304.12216v2`):
  - Section I (Eqs. (1)–(4)): `flEmpiricalRisk`, `sgdStep`, `localSgdIter`, `localSgdRun`,
    `flSgdRoundInit`, `flSgdClientIter`, `flSgdClientModel`, `flSgdRoundAgg`, `flSgdOutput`.
  - Section II-A (Assumptions 1–2): `IsBregmanLoss`, `IsLSmoothGradient`,
    `hasGradientAt_bregmanDivergence`, `gradient_bregmanDivergence`, `IsBregmanLoss.gradient_loss`.
  - Section II-B (Theorem 1): `avgRoundSgd`.
  - Section IV: `flSgdInnovation`, `replaceSample`, and locality invariance identities.
-/

@[expose] public section

open MeasureTheory Finset
open scoped InnerProductSpace

namespace Papers.arxiv_2304_12216

/-! ### Empirical risk over federated client-round-step sample arrays -/

section EmpiricalRisk

/-- Empirical risk `((K * (R * τ) : ℕ) : ℝ)⁻¹ * ∑ k, ∑ r, ∑ t, loss (S k r t) w` of
hypothesis `w : W` across `K` clients, `R` communication rounds, and `τ` local steps per round. -/
noncomputable def flEmpiricalRisk {K R τ : ℕ} {Z W : Type*} (loss : Z → W → ℝ)
    (S : Fin K → Fin R → Fin τ → Z) (w : W) : ℝ :=
  ((K * (R * τ) : ℕ) : ℝ)⁻¹ *
    ∑ k : Fin K, ∑ r : Fin R, ∑ t : Fin τ, loss (S k r t) w

/-- Definitional unfolding of `flEmpiricalRisk`. -/
theorem flEmpiricalRisk_def {K R τ : ℕ} {Z W : Type*} (loss : Z → W → ℝ)
    (S : Fin K → Fin R → Fin τ → Z) (w : W) :
    flEmpiricalRisk loss S w =
      ((K * (R * τ) : ℕ) : ℝ)⁻¹ *
        ∑ k : Fin K, ∑ r : Fin R, ∑ t : Fin τ, loss (S k r t) w :=
  rfl

/-- Pointwise evaluation of `flEmpiricalRisk`. -/
@[simp, grind =]
theorem flEmpiricalRisk_apply {K R τ : ℕ} {Z W : Type*} (loss : Z → W → ℝ)
    (S : Fin K → Fin R → Fin τ → Z) (w : W) :
    flEmpiricalRisk loss S w =
      ((K * (R * τ) : ℕ) : ℝ)⁻¹ *
        ∑ k : Fin K, ∑ r : Fin R, ∑ t : Fin τ, loss (S k r t) w :=
  rfl

end EmpiricalRisk

/-! ### Bregman divergence loss and L-smooth gradient conditions -/

section BregmanAndSmoothness

/-- A loss function `loss : E → E → ℝ` is a *Bregman divergence loss* generated by potential
`F : E → ℝ` if `F` is continuously differentiable (`ContDiff ℝ 1 F`), strictly convex on
`Set.univ`, and `loss z w = bregmanDivergence F w z` for all `z, w : E`. -/
def IsBregmanLoss {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (loss : E → E → ℝ) (F : E → ℝ) : Prop :=
  ContDiff ℝ 1 F ∧ StrictConvexOn ℝ Set.univ F ∧ ∀ z w : E, loss z w = bregmanDivergence F w z

/-- Definitional equality for `IsBregmanLoss`. -/
theorem isBregmanLoss_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (loss : E → E → ℝ) (F : E → ℝ) :
    IsBregmanLoss loss F =
      (ContDiff ℝ 1 F ∧ StrictConvexOn ℝ Set.univ F ∧
        ∀ z w : E, loss z w = bregmanDivergence F w z) :=
  rfl

/-- Characterization of `IsBregmanLoss`. -/
@[simp, grind =]
theorem isBregmanLoss_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {loss : E → E → ℝ} {F : E → ℝ} :
    IsBregmanLoss loss F ↔
      ContDiff ℝ 1 F ∧ StrictConvexOn ℝ Set.univ F ∧
        ∀ z w : E, loss z w = bregmanDivergence F w z :=
  Iff.rfl

/-- The generating potential `F` of a Bregman loss is Fréchet differentiable everywhere. -/
theorem IsBregmanLoss.differentiable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {loss : E → E → ℝ} {F : E → ℝ} (h : IsBregmanLoss loss F) : Differentiable ℝ F :=
  h.1.differentiable one_ne_zero

/-- The gradient `gradient F : E → E` of a Bregman loss potential on a real Hilbert space is
continuous. -/
theorem IsBregmanLoss.continuous_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {loss : E → E → ℝ} {F : E → ℝ}
    (h : IsBregmanLoss loss F) : Continuous (gradient F) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp (h.1.continuous_fderiv one_ne_zero)

/-- The gradient `gradient F : E → E` of a Bregman loss potential on a Borel real Hilbert space is
measurable. -/
theorem IsBregmanLoss.measurable_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {loss : E → E → ℝ} {F : E → ℝ} (h : IsBregmanLoss loss F) :
    Measurable (gradient F) :=
  h.continuous_gradient.measurable

/-- If `F : E → ℝ` is differentiable at `w : E`, then `u ↦ bregmanDivergence F u z` has
gradient `gradient F w - gradient F z` at `w`. -/
theorem hasGradientAt_bregmanDivergence {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F : E → ℝ} {w : E}
    (hF : DifferentiableAt ℝ F w) (z : E) :
    HasGradientAt (fun u ↦ bregmanDivergence F u z) (gradient F w - gradient F z) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun u ↦ F u - F z) (fderiv ℝ F w) w :=
    hF.hasFDerivAt.sub_const (F z)
  have h2 : HasFDerivAt (fun u ↦ fderiv ℝ F z (u - z)) (fderiv ℝ F z) w := by
    have heq : (fun u ↦ fderiv ℝ F z (u - z)) = fun u ↦ fderiv ℝ F z u - fderiv ℝ F z z := by
      ext u
      exact (fderiv ℝ F z).map_sub u z
    rw [heq]
    exact (fderiv ℝ F z).hasFDerivAt.sub_const (fderiv ℝ F z z)
  have hsub : HasFDerivAt (fun u ↦ (F u - F z) - fderiv ℝ F z (u - z))
      (fderiv ℝ F w - fderiv ℝ F z) w := h1.sub h2
  have hfun : (fun u ↦ (F u - F z) - fderiv ℝ F z (u - z)) =
      fun u ↦ bregmanDivergence F u z := by
    ext u
    rfl
  have hdual : fderiv ℝ F w - fderiv ℝ F z =
      InnerProductSpace.toDual ℝ E (gradient F w - gradient F z) := by
    rw [map_sub, toDual_gradient, toDual_gradient]
  rwa [hfun, hdual] at hsub

/-- Gradient formula for Bregman divergence in its first argument: at any point `w` where `F` is
differentiable, `gradient (fun u ↦ bregmanDivergence F u z) w = gradient F w - gradient F z`. -/
theorem gradient_bregmanDivergence {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F : E → ℝ} {w : E}
    (hF : DifferentiableAt ℝ F w) (z : E) :
    gradient (fun u ↦ bregmanDivergence F u z) w = gradient F w - gradient F z :=
  (hasGradientAt_bregmanDivergence hF z).gradient

/-- For a Bregman divergence loss generated by `F`, the gradient of `loss z` at `w` equals
`gradient F w - gradient F z`. -/
theorem IsBregmanLoss.gradient_loss {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {loss : E → E → ℝ} {F : E → ℝ}
    (h : IsBregmanLoss loss F) (z w : E) :
    gradient (loss z) w = gradient F w - gradient F z := by
  have heq : loss z = fun u ↦ bregmanDivergence F u z := funext fun u ↦ h.2.2 z u
  rw [heq]
  exact gradient_bregmanDivergence (h.differentiable w) z

/-- A scalar potential `F : E → ℝ` has an *$L$-smooth gradient* if `0 < L` and
`‖gradient F w - gradient F w'‖ ≤ L * ‖w - w'‖` for all `w, w' : E`. -/
def IsLSmoothGradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : ℝ) (F : E → ℝ) : Prop :=
  0 < L ∧ ∀ w w' : E, ‖gradient F w - gradient F w'‖ ≤ L * ‖w - w'‖

/-- Definitional equality for `IsLSmoothGradient`. -/
theorem isLSmoothGradient_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : ℝ) (F : E → ℝ) :
    IsLSmoothGradient L F =
      (0 < L ∧ ∀ w w' : E, ‖gradient F w - gradient F w'‖ ≤ L * ‖w - w'‖) :=
  rfl

/-- Characterization of `IsLSmoothGradient`. -/
@[simp, grind =]
theorem isLSmoothGradient_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : ℝ} {F : E → ℝ} :
    IsLSmoothGradient L F ↔
      0 < L ∧ ∀ w w' : E, ‖gradient F w - gradient F w'‖ ≤ L * ‖w - w'‖ :=
  Iff.rfl

end BregmanAndSmoothness

/-! ### Single SGD step and local SGD trajectories -/

section LocalSgd

/-- One stochastic gradient descent step `w - η • gradient (loss z) w` with step size `η` at
sample `z` and iterate `w`. -/
noncomputable def sgdStep {Z E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (loss : Z → E → ℝ) (η : ℝ) (z : Z) (w : E) : E :=
  w - η • gradient (loss z) w

/-- Definitional unfolding of `sgdStep`. -/
theorem sgdStep_def {Z E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (loss : Z → E → ℝ) (η : ℝ) (z : Z) (w : E) :
    sgdStep loss η z w = w - η • gradient (loss z) w :=
  rfl

/-- Pointwise evaluation of `sgdStep`. -/
@[simp, grind =]
theorem sgdStep_apply {Z E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (loss : Z → E → ℝ) (η : ℝ) (z : Z) (w : E) :
    sgdStep loss η z w = w - η • gradient (loss z) w :=
  rfl

/-- Evaluation of `sgdStep` for a Bregman divergence loss generated by `F`. -/
theorem sgdStep_bregman {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {loss : E → E → ℝ} {F : E → ℝ} (h : IsBregmanLoss loss F)
    (η : ℝ) (z w : E) :
    sgdStep loss η z w = w - η • (gradient F w - gradient F z) := by
  rw [sgdStep_apply, h.gradient_loss z w]

/-- Sequence of local SGD iterates indexed by `t : Fin (τ + 1)`, starting at `wInit` and taking
step `s : Fin τ` along step sizes `η : Fin τ → ℝ` and samples `d : Fin τ → Z`. -/
noncomputable def localSgdIter {τ : ℕ} {Z E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (loss : Z → E → ℝ) (η : Fin τ → ℝ)
    (wInit : E) (d : Fin τ → Z) (t : Fin (τ + 1)) : E :=
  Fin.foldl t.1
    (fun w (s : Fin t.1) ↦
      sgdStep loss (η (s.castLE (Nat.le_of_lt_succ t.isLt)))
        (d (s.castLE (Nat.le_of_lt_succ t.isLt))) w)
    wInit

/-- Initial iterate `t = 0` of `localSgdIter` equals `wInit`. -/
theorem localSgdIter_zero {τ : ℕ} {Z E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (loss : Z → E → ℝ) (η : Fin τ → ℝ)
    (wInit : E) (d : Fin τ → Z) :
    localSgdIter loss η wInit d 0 = wInit :=
  rfl

/-- Recurrence relation for `localSgdIter` at `t.succ` for `t : Fin τ`. -/
theorem localSgdIter_succ {τ : ℕ} {Z E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (loss : Z → E → ℝ) (η : Fin τ → ℝ)
    (wInit : E) (d : Fin τ → Z) (t : Fin τ) :
    localSgdIter loss η wInit d t.succ =
      sgdStep loss (η t) (d t) (localSgdIter loss η wInit d t.castSucc) := by
  simp only [localSgdIter, Fin.val_succ, Fin.val_castSucc]
  rw [Fin.foldl_succ_last]
  rfl

/-- Final model obtained after `τ` sequential local SGD steps from `wInit` using step sizes
`η : Fin τ → ℝ` and samples `d : Fin τ → Z`. -/
noncomputable def localSgdRun {τ : ℕ} {Z E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (loss : Z → E → ℝ) (η : Fin τ → ℝ)
    (wInit : E) (d : Fin τ → Z) : E :=
  Fin.foldl τ (fun w t ↦ sgdStep loss (η t) (d t) w) wInit

/-- Definitional unfolding of `localSgdRun`. -/
theorem localSgdRun_def {τ : ℕ} {Z E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (loss : Z → E → ℝ) (η : Fin τ → ℝ)
    (wInit : E) (d : Fin τ → Z) :
    localSgdRun loss η wInit d = Fin.foldl τ (fun w t ↦ sgdStep loss (η t) (d t) w) wInit :=
  rfl

/-- `localSgdRun` equals the terminal iterate `localSgdIter loss η wInit d (Fin.last τ)`. -/
theorem localSgdRun_eq_last {τ : ℕ} {Z E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (loss : Z → E → ℝ) (η : Fin τ → ℝ)
    (wInit : E) (d : Fin τ → Z) :
    localSgdRun loss η wInit d = localSgdIter loss η wInit d (Fin.last τ) :=
  rfl

/-- With `τ = 0` local steps, `localSgdRun` returns the initial model `wInit`. -/
@[simp]
theorem localSgdRun_zero {Z E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (loss : Z → E → ℝ) (η : Fin 0 → ℝ) (wInit : E) (d : Fin 0 → Z) :
    localSgdRun loss η wInit d = wInit :=
  rfl

private theorem localSgdIter_eq_sub_sum {τ : ℕ} {Z E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (loss : Z → E → ℝ) (η : Fin τ → ℝ)
    (wInit : E) (d : Fin τ → Z) (m : ℕ) (hm : m ≤ τ) :
    localSgdIter loss η wInit d ⟨m, Nat.lt_succ_of_le hm⟩ =
      wInit - ∑ s : Fin m,
        η (s.castLE hm) •
          gradient (loss (d (s.castLE hm)))
            (localSgdIter loss η wInit d ⟨s.1, Nat.lt_succ_of_le (s.isLt.le.trans hm)⟩) := by
  induction m with
  | zero => simp [localSgdIter]
  | succ m ih =>
    have hm' : m < τ := hm
    have hsucc : (⟨m + 1, Nat.lt_succ_of_le hm⟩ : Fin (τ + 1)) = (⟨m, hm'⟩ : Fin τ).succ :=
      Fin.ext rfl
    rw [hsucc, localSgdIter_succ, sgdStep_apply]
    have hcast : (⟨m, hm'⟩ : Fin τ).castSucc = ⟨m, Nat.lt_succ_of_le hm'.le⟩ := Fin.ext rfl
    rw [hcast]
    conv_lhs => arg 1; rw [ih hm'.le]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp only [Fin.castLE_castSucc, Fin.val_castSucc, Fin.val_last]
    have hlast : (Fin.last m).castLE hm = ⟨m, hm'⟩ := Fin.ext rfl
    rw [hlast]
    abel

private theorem localSgdRun_eq_sub_sum {τ : ℕ} {Z E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (loss : Z → E → ℝ) (η : Fin τ → ℝ)
    (wInit : E) (d : Fin τ → Z) :
    localSgdRun loss η wInit d =
      wInit - ∑ t : Fin τ,
        η t • gradient (loss (d t)) (localSgdIter loss η wInit d t.castSucc) := by
  rw [localSgdRun_eq_last]
  exact (localSgdIter_eq_sub_sum loss η wInit d τ le_rfl).trans rfl

end LocalSgd

/-! ### Multi-round Federated Learning SGD (FL-SGD) -/

section MultiRoundFlSgd

/-- Initial model of client `k` at the beginning of communication round `r` of FL-SGD. -/
noncomputable def flSgdRoundInit {K R τ : ℕ} {Z E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (loss : Z → E → ℝ) (η : Fin R → Fin τ → ℝ)
    (w₀ : Fin K → E) (S : Fin K → Fin R → Fin τ → Z) (r : Fin R) (k : Fin K) : E :=
  Nat.rec (motive := fun _ ↦ Fin K → E) w₀
    (fun n prev _ ↦
      if h : n < R then
        (K : ℝ)⁻¹ • ∑ j : Fin K, localSgdRun loss (η ⟨n, h⟩) (prev j) (S j ⟨n, h⟩)
      else 0)
    r.1 k

/-- Local iterate at step `t : Fin (τ + 1)` of client `k` during round `r` of FL-SGD. -/
noncomputable def flSgdClientIter {K R τ : ℕ} {Z E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (loss : Z → E → ℝ) (η : Fin R → Fin τ → ℝ)
    (w₀ : Fin K → E) (S : Fin K → Fin R → Fin τ → Z) (r : Fin R) (k : Fin K)
    (t : Fin (τ + 1)) : E :=
  localSgdIter loss (η r) (flSgdRoundInit loss η w₀ S r k) (S k r) t

/-- Terminal local model of client `k` at the end of round `r` of FL-SGD. -/
noncomputable def flSgdClientModel {K R τ : ℕ} {Z E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (loss : Z → E → ℝ) (η : Fin R → Fin τ → ℝ)
    (w₀ : Fin K → E) (S : Fin K → Fin R → Fin τ → Z) (r : Fin R) (k : Fin K) : E :=
  localSgdRun loss (η r) (flSgdRoundInit loss η w₀ S r k) (S k r)

/-- Server-aggregated model at the end of communication round `r` of FL-SGD. -/
noncomputable def flSgdRoundAgg {K R τ : ℕ} {Z E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (loss : Z → E → ℝ) (η : Fin R → Fin τ → ℝ)
    (w₀ : Fin K → E) (S : Fin K → Fin R → Fin τ → Z) (r : Fin R) : E :=
  (K : ℝ)⁻¹ • ∑ k : Fin K, flSgdClientModel loss η w₀ S r k

/-- Final output model of `R`-round FL-SGD (equal to the final round aggregate when `0 < R`,
and to the average of initial models `w₀` when `R = 0`). -/
noncomputable def flSgdOutput {K R τ : ℕ} {Z E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (loss : Z → E → ℝ) (η : Fin R → Fin τ → ℝ)
    (w₀ : Fin K → E) (S : Fin K → Fin R → Fin τ → Z) : E :=
  if hR : 0 < R then
    flSgdRoundAgg loss η w₀ S ⟨R - 1, Nat.sub_lt hR zero_lt_one⟩
  else
    (K : ℝ)⁻¹ • ∑ k : Fin K, w₀ k

/-- Accumulated SGD innovation of client `k` during round `r` of FL-SGD. -/
noncomputable def flSgdInnovation {K R τ : ℕ} {Z E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (loss : Z → E → ℝ) (η : Fin R → Fin τ → ℝ)
    (w₀ : Fin K → E) (S : Fin K → Fin R → Fin τ → Z) (r : Fin R) (k : Fin K) : E :=
  ∑ t : Fin τ,
    η r t • gradient (loss (S k r t)) (flSgdClientIter loss η w₀ S r k t.castSucc)

/-- At the initial round `⟨0, hR⟩`, client `k` starts from `w₀ k`. -/
theorem flSgdRoundInit_zero {K R τ : ℕ} {Z E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (loss : Z → E → ℝ) (η : Fin R → Fin τ → ℝ)
    (w₀ : Fin K → E) (S : Fin K → Fin R → Fin τ → Z) (hR : 0 < R) (k : Fin K) :
    flSgdRoundInit loss η w₀ S ⟨0, hR⟩ k = w₀ k :=
  rfl

/-- At round `r.succ`, every client starts from the previous round's aggregated model
`flSgdRoundAgg loss η w₀ S r.castSucc`. -/
theorem flSgdRoundInit_succ {K R τ : ℕ} {Z E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (loss : Z → E → ℝ)
    (η : Fin (R + 1) → Fin τ → ℝ) (w₀ : Fin K → E) (S : Fin K → Fin (R + 1) → Fin τ → Z)
    (r : Fin R) (k : Fin K) :
    flSgdRoundInit loss η w₀ S r.succ k = flSgdRoundAgg loss η w₀ S r.castSucc := by
  change (if h : r.1 < R + 1 then
      (K : ℝ)⁻¹ • ∑ j : Fin K,
        localSgdRun loss (η ⟨r.1, h⟩) (flSgdRoundInit loss η w₀ S ⟨r.1, h⟩ j) (S j ⟨r.1, h⟩)
    else 0) = flSgdRoundAgg loss η w₀ S r.castSucc
  split_ifs with h
  · rfl
  · exact False.elim (h r.castSucc.isLt)

/-- For any round `r : Fin R` with `0 < r.1`, `flSgdRoundInit` equals the aggregated model of
round `⟨r.1 - 1, _⟩`. -/
theorem flSgdRoundInit_of_pos {K R τ : ℕ} {Z E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (loss : Z → E → ℝ) (η : Fin R → Fin τ → ℝ)
    (w₀ : Fin K → E) (S : Fin K → Fin R → Fin τ → Z) {r : Fin R} (hr : 0 < r.1)
    (k : Fin K) :
    flSgdRoundInit loss η w₀ S r k =
      flSgdRoundAgg loss η w₀ S ⟨r.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le r.1 1) r.isLt⟩ := by
  rcases r with ⟨rval, hrlt⟩
  cases rval with
  | zero => exact False.elim (Nat.lt_irrefl 0 hr)
  | succ m =>
    have hm : m < R := Nat.lt_of_succ_lt hrlt
    change (if h : m < R then
        (K : ℝ)⁻¹ • ∑ j : Fin K,
          localSgdRun loss (η ⟨m, h⟩) (flSgdRoundInit loss η w₀ S ⟨m, h⟩ j) (S j ⟨m, h⟩)
      else 0) = flSgdRoundAgg loss η w₀ S ⟨m, hm⟩
    split_ifs
    rfl

/-- Definitional unfolding of `flSgdClientIter`. -/
theorem flSgdClientIter_def {K R τ : ℕ} {Z E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (loss : Z → E → ℝ) (η : Fin R → Fin τ → ℝ)
    (w₀ : Fin K → E) (S : Fin K → Fin R → Fin τ → Z) (r : Fin R) (k : Fin K)
    (t : Fin (τ + 1)) :
    flSgdClientIter loss η w₀ S r k t =
      localSgdIter loss (η r) (flSgdRoundInit loss η w₀ S r k) (S k r) t :=
  rfl

/-- Definitional unfolding of `flSgdClientModel`. -/
theorem flSgdClientModel_def {K R τ : ℕ} {Z E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (loss : Z → E → ℝ) (η : Fin R → Fin τ → ℝ)
    (w₀ : Fin K → E) (S : Fin K → Fin R → Fin τ → Z) (r : Fin R) (k : Fin K) :
    flSgdClientModel loss η w₀ S r k =
      localSgdRun loss (η r) (flSgdRoundInit loss η w₀ S r k) (S k r) :=
  rfl

/-- Definitional unfolding of `flSgdRoundAgg`. -/
theorem flSgdRoundAgg_def {K R τ : ℕ} {Z E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (loss : Z → E → ℝ) (η : Fin R → Fin τ → ℝ)
    (w₀ : Fin K → E) (S : Fin K → Fin R → Fin τ → Z) (r : Fin R) :
    flSgdRoundAgg loss η w₀ S r =
      (K : ℝ)⁻¹ • ∑ k : Fin K, flSgdClientModel loss η w₀ S r k :=
  rfl

/-- Definitional unfolding of `flSgdOutput`. -/
theorem flSgdOutput_def {K R τ : ℕ} {Z E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (loss : Z → E → ℝ) (η : Fin R → Fin τ → ℝ)
    (w₀ : Fin K → E) (S : Fin K → Fin R → Fin τ → Z) :
    flSgdOutput loss η w₀ S =
      if hR : 0 < R then
        flSgdRoundAgg loss η w₀ S ⟨R - 1, Nat.sub_lt hR zero_lt_one⟩
      else
        (K : ℝ)⁻¹ • ∑ k : Fin K, w₀ k :=
  rfl

/-- Evaluation of `flSgdOutput` when `0 < R`. -/
theorem flSgdOutput_of_pos {K R τ : ℕ} {Z E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (loss : Z → E → ℝ) (η : Fin R → Fin τ → ℝ)
    (w₀ : Fin K → E) (S : Fin K → Fin R → Fin τ → Z) (hR : 0 < R) :
    flSgdOutput loss η w₀ S =
      flSgdRoundAgg loss η w₀ S ⟨R - 1, Nat.sub_lt hR zero_lt_one⟩ := by
  rw [flSgdOutput_def]
  split_ifs
  rfl

/-- For one-shot FL-SGD (`R = 1`), `flSgdOutput` is the average of independent client runs
starting from `w₀ k`. -/
theorem flSgdOutput_of_oneShot {K τ : ℕ} {Z E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (loss : Z → E → ℝ) (η : Fin 1 → Fin τ → ℝ)
    (w₀ : Fin K → E) (S : Fin K → Fin 1 → Fin τ → Z) :
    flSgdOutput loss η w₀ S =
      (K : ℝ)⁻¹ • ∑ k : Fin K, localSgdRun loss (η 0) (w₀ k) (S k 0) := by
  rw [flSgdOutput_of_pos loss η w₀ S zero_lt_one, flSgdRoundAgg_def]
  rfl

/-- Definitional unfolding of `flSgdInnovation`. -/
theorem flSgdInnovation_def {K R τ : ℕ} {Z E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (loss : Z → E → ℝ) (η : Fin R → Fin τ → ℝ)
    (w₀ : Fin K → E) (S : Fin K → Fin R → Fin τ → Z) (r : Fin R) (k : Fin K) :
    flSgdInnovation loss η w₀ S r k =
      ∑ t : Fin τ,
        η r t • gradient (loss (S k r t)) (flSgdClientIter loss η w₀ S r k t.castSucc) :=
  rfl

/-- Each terminal client model equals its round initialization minus its round innovation. -/
theorem flSgdClientModel_eq_sub_innovation {K R τ : ℕ} {Z E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (loss : Z → E → ℝ) (η : Fin R → Fin τ → ℝ)
    (w₀ : Fin K → E) (S : Fin K → Fin R → Fin τ → Z) (r : Fin R) (k : Fin K) :
    flSgdClientModel loss η w₀ S r k =
      flSgdRoundInit loss η w₀ S r k - flSgdInnovation loss η w₀ S r k := by
  rw [flSgdClientModel_def, localSgdRun_eq_sub_sum, flSgdInnovation_def]
  rfl

/-- Round aggregation recurrence: `flSgdRoundAgg` at round `r.succ` equals the round `r.castSucc`
aggregate minus the average of client innovations at round `r.succ`. -/
theorem flSgdRoundAgg_succ_eq_sub {K R τ : ℕ} {Z E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (loss : Z → E → ℝ)
    (η : Fin (R + 1) → Fin τ → ℝ) (w₀ : Fin K → E) (S : Fin K → Fin (R + 1) → Fin τ → Z)
    (r : Fin R) :
    flSgdRoundAgg loss η w₀ S r.succ =
      flSgdRoundAgg loss η w₀ S r.castSucc -
        (K : ℝ)⁻¹ • ∑ k : Fin K, flSgdInnovation loss η w₀ S r.succ k := by
  rw [flSgdRoundAgg_def]
  simp_rw [flSgdClientModel_eq_sub_innovation, flSgdRoundInit_succ, Finset.sum_sub_distrib,
    smul_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  by_cases hK : K = 0
  · subst hK
    simp [flSgdRoundAgg_def]
  · have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hK', one_smul]

private theorem flSgdRoundAgg_eq_sub_sum_aux {K R τ : ℕ} {Z E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (loss : Z → E → ℝ) (η : Fin R → Fin τ → ℝ)
    (w₀ : Fin K → E) (S : Fin K → Fin R → Fin τ → Z) (m : ℕ) (hm : m < R) :
    flSgdRoundAgg loss η w₀ S ⟨m, hm⟩ =
      (K : ℝ)⁻¹ • ∑ k : Fin K, w₀ k -
        (K : ℝ)⁻¹ • ∑ q : Fin (m + 1), ∑ k : Fin K,
          flSgdInnovation loss η w₀ S ⟨q.1, Nat.lt_of_lt_of_le q.isLt hm⟩ k := by
  induction m with
  | zero =>
    rw [flSgdRoundAgg_def]
    simp_rw [flSgdClientModel_eq_sub_innovation]
    have hinit : ∀ k : Fin K, flSgdRoundInit loss η w₀ S ⟨0, hm⟩ k = w₀ k :=
      flSgdRoundInit_zero loss η w₀ S hm
    simp_rw [hinit, Finset.sum_sub_distrib, smul_sub]
    congr 2
    rw [Fin.sum_univ_one]
    rfl
  | succ m ih =>
    have hm' : m < R := Nat.lt_of_succ_lt hm
    have hstep :
        flSgdRoundAgg loss η w₀ S ⟨m + 1, hm⟩ =
          flSgdRoundAgg loss η w₀ S ⟨m, hm'⟩ -
            (K : ℝ)⁻¹ • ∑ k : Fin K, flSgdInnovation loss η w₀ S ⟨m + 1, hm⟩ k := by
      rw [flSgdRoundAgg_def]
      simp_rw [flSgdClientModel_eq_sub_innovation]
      have hinit : ∀ k : Fin K,
          flSgdRoundInit loss η w₀ S ⟨m + 1, hm⟩ k = flSgdRoundAgg loss η w₀ S ⟨m, hm'⟩ := by
        intro k
        have hpos := flSgdRoundInit_of_pos loss η w₀ S (r := ⟨m + 1, hm⟩) (Nat.succ_pos m) k
        simpa only [Nat.add_sub_cancel] using hpos
      simp_rw [hinit, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin]
      by_cases hK : K = 0
      · subst hK
        simp [flSgdRoundAgg_def]
      · have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
        rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hK', one_smul]
    rw [hstep, ih hm']
    conv_rhs => rw [Fin.sum_univ_castSucc, smul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    abel

/-- Telescoping expansion of `flSgdOutput`: the final FL-SGD output equals the average initial
model minus the average sum of innovations across all rounds `r : Fin R`. -/
theorem flSgdOutput_eq_sub_sum_innovations {K R τ : ℕ} {Z E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (loss : Z → E → ℝ) (η : Fin R → Fin τ → ℝ)
    (w₀ : Fin K → E) (S : Fin K → Fin R → Fin τ → Z) :
    flSgdOutput loss η w₀ S =
      (K : ℝ)⁻¹ • ∑ k : Fin K, w₀ k -
        (K : ℝ)⁻¹ • ∑ r : Fin R, ∑ k : Fin K, flSgdInnovation loss η w₀ S r k := by
  by_cases hR : 0 < R
  · rw [flSgdOutput_of_pos loss η w₀ S hR, flSgdRoundAgg_eq_sub_sum_aux]
    congr 2
    have hRm : R - 1 + 1 = R := Nat.sub_add_cancel hR
    exact Fintype.sum_equiv (finCongr hRm)
      (fun q ↦
        ∑ k : Fin K, flSgdInnovation loss η w₀ S ⟨q.1, Nat.lt_of_lt_of_le q.isLt hRm.le⟩ k)
      (fun r ↦ ∑ k : Fin K, flSgdInnovation loss η w₀ S r k)
      (fun _ ↦ rfl)
  · have hR0 : R = 0 := Nat.eq_zero_of_not_pos hR
    subst hR0
    simp [flSgdOutput_def]

end MultiRoundFlSgd

/-! ### Single-sample replacement, locality invariance, and round-averaged SGD -/

section SampleReplacementAndAvgRound

/-- Replaces the single entry `(k, r, t)` of a three-level dataset `s : Fin K → Fin R → Fin τ → Z`
with `s' k r t`. -/
def replaceSample {K R τ : ℕ} {Z : Type*} (s s' : Fin K → Fin R → Fin τ → Z)
    (k : Fin K) (r : Fin R) (t : Fin τ) : Fin K → Fin R → Fin τ → Z :=
  Function.update s k (Function.update (s k) r (Function.update (s k r) t (s' k r t)))

/-- Definitional unfolding of `replaceSample`. -/
theorem replaceSample_def {K R τ : ℕ} {Z : Type*} (s s' : Fin K → Fin R → Fin τ → Z)
    (k : Fin K) (r : Fin R) (t : Fin τ) :
    replaceSample s s' k r t =
      Function.update s k (Function.update (s k) r (Function.update (s k r) t (s' k r t))) :=
  rfl

/-- At the replaced coordinate `(k, r, t)`, `replaceSample s s' k r t` evaluates to `s' k r t`. -/
@[simp]
theorem replaceSample_apply_self {K R τ : ℕ} {Z : Type*} (s s' : Fin K → Fin R → Fin τ → Z)
    (k : Fin K) (r : Fin R) (t : Fin τ) :
    replaceSample s s' k r t k r t = s' k r t := by
  simp [replaceSample_def]

/-- On any client `j ≠ k`, `replaceSample s s' k r t` agrees with `s` at every `(q, u)`. -/
@[simp]
theorem replaceSample_apply_of_ne_client {K R τ : ℕ} {Z : Type*}
    (s s' : Fin K → Fin R → Fin τ → Z) {j k : Fin K} (hj : j ≠ k) (r q : Fin R)
    (t u : Fin τ) :
    replaceSample s s' k r t j q u = s j q u := by
  simp [replaceSample_def, hj]

/-- On any round `q ≠ r`, `replaceSample s s' k r t` agrees with `s` at every `(j, u)`. -/
@[simp]
theorem replaceSample_apply_of_ne_round {K R τ : ℕ} {Z : Type*}
    (s s' : Fin K → Fin R → Fin τ → Z) (k j : Fin K) {q r : Fin R} (hq : q ≠ r)
    (t u : Fin τ) :
    replaceSample s s' k r t j q u = s j q u := by
  by_cases hj : j = k
  · subst hj
    rw [replaceSample_def, Function.update_self, Function.update_of_ne hq]
  · simp [hj]

/-- On any step `u ≠ t`, `replaceSample s s' k r t` agrees with `s` at every `(j, q)`. -/
@[simp]
theorem replaceSample_apply_of_ne_step {K R τ : ℕ} {Z : Type*}
    (s s' : Fin K → Fin R → Fin τ → Z) (k j : Fin K) (r q : Fin R) {u t : Fin τ}
    (hu : u ≠ t) :
    replaceSample s s' k r t j q u = s j q u := by
  by_cases hj : j = k
  · subst hj
    by_cases hq : q = r
    · subst hq
      rw [replaceSample_def, Function.update_self, Function.update_self, Function.update_of_ne hu]
    · simp [hq]
  · simp [hj]

/-- Slice identity: for `j ≠ k`, client `j`'s dataset in `replaceSample s s' k r t` equals `s j`.
-/
theorem replaceSample_client_of_ne {K R τ : ℕ} {Z : Type*}
    (s s' : Fin K → Fin R → Fin τ → Z) {j k : Fin K} (hj : j ≠ k) (r : Fin R) (t : Fin τ) :
    replaceSample s s' k r t j = s j := by
  ext q u
  exact replaceSample_apply_of_ne_client s s' hj r q t u

/-- Slice identity: for `q ≠ r`, client `j`'s round-`q` block in `replaceSample s s' k r t` equals
`s j q`. -/
theorem replaceSample_round_of_ne {K R τ : ℕ} {Z : Type*}
    (s s' : Fin K → Fin R → Fin τ → Z) (k j : Fin K) {q r : Fin R} (hq : q ≠ r) (t : Fin τ) :
    replaceSample s s' k r t j q = s j q := by
  ext u
  exact replaceSample_apply_of_ne_round s s' k j hq t u

/-- Slice identity: at `(k, r)`, `replaceSample s s' k r t k r` equals
`Function.update (s k r) t (s' k r t)`. -/
theorem replaceSample_self_round {K R τ : ℕ} {Z : Type*}
    (s s' : Fin K → Fin R → Fin τ → Z) (k : Fin K) (r : Fin R) (t : Fin τ) :
    replaceSample s s' k r t k r = Function.update (s k r) t (s' k r t) := by
  simp [replaceSample_def]

private theorem flSgdRoundInit_nat_replaceSample_of_le {K R τ : ℕ} {Z E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (loss : Z → E → ℝ) (η : Fin R → Fin τ → ℝ) (w₀ : Fin K → E)
    (S S' : Fin K → Fin R → Fin τ → Z) (k : Fin K) (r : Fin R) (t : Fin τ)
    (n : ℕ) (hn : n < R) (hnr : n ≤ r.1) (j : Fin K) :
    flSgdRoundInit loss η w₀ (replaceSample S S' k r t) ⟨n, hn⟩ j =
      flSgdRoundInit loss η w₀ S ⟨n, hn⟩ j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have hn' : n < R := Nat.lt_of_succ_lt hn
    have hnr' : n ≤ r.1 := Nat.le_of_succ_le hnr
    have hstep_ne : (⟨n, hn'⟩ : Fin R) ≠ r := by
      intro heq
      have hval : n = r.1 := congrArg Fin.val heq
      omega
    have hpos : 0 < (⟨n + 1, hn⟩ : Fin R).1 := Nat.succ_pos n
    rw [flSgdRoundInit_of_pos loss η w₀ (replaceSample S S' k r t) hpos j,
      flSgdRoundInit_of_pos loss η w₀ S hpos j]
    simp only [Nat.succ_sub_one, flSgdRoundAgg_def, flSgdClientModel_def]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [ih hn' hnr' u, replaceSample_round_of_ne S S' k u hstep_ne t]

/-- Causality of round initialization: replacing sample `(k, r, t)` does not affect
`flSgdRoundInit` at any round `q ≤ r`. -/
theorem flSgdRoundInit_replaceSample_of_le {K R τ : ℕ} {Z E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {loss : Z → E → ℝ} {η : Fin R → Fin τ → ℝ} {w₀ : Fin K → E}
    {S S' : Fin K → Fin R → Fin τ → Z} {k : Fin K} {q r : Fin R} {t : Fin τ}
    (hq : q ≤ r) (j : Fin K) :
    flSgdRoundInit loss η w₀ (replaceSample S S' k r t) q j =
      flSgdRoundInit loss η w₀ S q j :=
  flSgdRoundInit_nat_replaceSample_of_le loss η w₀ S S' k r t q.1 q.isLt hq j

/-- Causality of round aggregation: replacing sample `(k, r, t)` does not affect `flSgdRoundAgg`
at any strictly earlier round `q < r`. -/
theorem flSgdRoundAgg_replaceSample_of_lt {K R τ : ℕ} {Z E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {loss : Z → E → ℝ} {η : Fin R → Fin τ → ℝ} {w₀ : Fin K → E}
    {S S' : Fin K → Fin R → Fin τ → Z} {k : Fin K} {q r : Fin R} {t : Fin τ}
    (hq : q < r) :
    flSgdRoundAgg loss η w₀ (replaceSample S S' k r t) q =
      flSgdRoundAgg loss η w₀ S q := by
  simp only [flSgdRoundAgg_def, flSgdClientModel_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [flSgdRoundInit_replaceSample_of_le hq.le j, replaceSample_round_of_ne S S' k j hq.ne t]

/-- Client-locality of local iterates: replacing sample `(k, r, t)` leaves `flSgdClientIter`
at round `q ≤ r` and client `j ≠ k` invariant. -/
theorem flSgdClientIter_replaceSample_of_ne_client {K R τ : ℕ} {Z E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {loss : Z → E → ℝ} {η : Fin R → Fin τ → ℝ} {w₀ : Fin K → E}
    {S S' : Fin K → Fin R → Fin τ → Z} {j k : Fin K} {q r : Fin R} {t : Fin τ}
    (hq : q ≤ r) (hj : j ≠ k) (u : Fin (τ + 1)) :
    flSgdClientIter loss η w₀ (replaceSample S S' k r t) q j u =
      flSgdClientIter loss η w₀ S q j u := by
  rw [flSgdClientIter_def, flSgdClientIter_def, flSgdRoundInit_replaceSample_of_le hq j,
    replaceSample_client_of_ne S S' hj r t]

/-- Client-locality of terminal client models: replacing sample `(k, r, t)` leaves
`flSgdClientModel` at round `q ≤ r` and client `j ≠ k` invariant. -/
theorem flSgdClientModel_replaceSample_of_ne_client {K R τ : ℕ} {Z E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {loss : Z → E → ℝ} {η : Fin R → Fin τ → ℝ} {w₀ : Fin K → E}
    {S S' : Fin K → Fin R → Fin τ → Z} {j k : Fin K} {q r : Fin R} {t : Fin τ}
    (hq : q ≤ r) (hj : j ≠ k) :
    flSgdClientModel loss η w₀ (replaceSample S S' k r t) q j =
      flSgdClientModel loss η w₀ S q j := by
  rw [flSgdClientModel_def, flSgdClientModel_def, flSgdRoundInit_replaceSample_of_le hq j,
    replaceSample_client_of_ne S S' hj r t]

/-- Causality of innovations: replacing sample `(k, r, t)` leaves `flSgdInnovation` invariant at
every strictly earlier round `q < r` and every client `j`. -/
theorem flSgdInnovation_replaceSample_of_lt {K R τ : ℕ} {Z E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {loss : Z → E → ℝ} {η : Fin R → Fin τ → ℝ} {w₀ : Fin K → E}
    {S S' : Fin K → Fin R → Fin τ → Z} {k : Fin K} {q r : Fin R} {t : Fin τ}
    (hq : q < r) (j : Fin K) :
    flSgdInnovation loss η w₀ (replaceSample S S' k r t) q j =
      flSgdInnovation loss η w₀ S q j := by
  rw [flSgdInnovation_def, flSgdInnovation_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hiter :
      flSgdClientIter loss η w₀ (replaceSample S S' k r t) q j u.castSucc =
        flSgdClientIter loss η w₀ S q j u.castSucc := by
    rw [flSgdClientIter_def, flSgdClientIter_def, flSgdRoundInit_replaceSample_of_le hq.le j,
      replaceSample_round_of_ne S S' k j hq.ne t]
  rw [replaceSample_apply_of_ne_round S S' k j hq.ne t u, hiter]

/-- Client-locality of innovations at the replacement round: replacing sample `(k, r, t)` leaves
`flSgdInnovation` invariant at `q = r` for every other client `j ≠ k`. -/
theorem flSgdInnovation_replaceSample_of_eq_ne_client {K R τ : ℕ} {Z E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {loss : Z → E → ℝ} {η : Fin R → Fin τ → ℝ} {w₀ : Fin K → E}
    {S S' : Fin K → Fin R → Fin τ → Z} {j k : Fin K} {q r : Fin R} {t : Fin τ}
    (hq : q = r) (hj : j ≠ k) :
    flSgdInnovation loss η w₀ (replaceSample S S' k r t) q j =
      flSgdInnovation loss η w₀ S q j := by
  rw [flSgdInnovation_def, flSgdInnovation_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [replaceSample_apply_of_ne_client S S' hj r q t u,
    flSgdClientIter_replaceSample_of_ne_client hq.le hj u.castSucc]

/-- Single-client isolation of round aggregation differences: replacing `(k, r, t)` changes
`flSgdRoundAgg` at round `r` only through client `k`'s local model, scaled by `(K : ℝ)⁻¹`. -/
theorem flSgdRoundAgg_replaceSample_sub_self {K R τ : ℕ} {Z E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (loss : Z → E → ℝ) (η : Fin R → Fin τ → ℝ) (w₀ : Fin K → E)
    (S S' : Fin K → Fin R → Fin τ → Z) (k : Fin K) (r : Fin R) (t : Fin τ) :
    flSgdRoundAgg loss η w₀ (replaceSample S S' k r t) r - flSgdRoundAgg loss η w₀ S r =
      (K : ℝ)⁻¹ •
        (flSgdClientModel loss η w₀ (replaceSample S S' k r t) r k -
          flSgdClientModel loss η w₀ S r k) := by
  rw [flSgdRoundAgg_def, flSgdRoundAgg_def, ← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_eq_single k ?_ (fun hk ↦ False.elim (hk (Finset.mem_univ k)))
  intro j _ hjk
  rw [flSgdClientModel_replaceSample_of_ne_client le_rfl hjk, sub_self]

/-- Round-averaged local SGD map: expectation over the full dataset `S` (equivalently, over rounds
prior to `r`) of `localSgdRun` initialized at `flSgdRoundInit loss η w₀ S r k` and run on the
round-`r` block `d : Fin τ → Z`. -/
noncomputable def avgRoundSgd {K R τ : ℕ} {Z E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace Z]
    (loss : Z → E → ℝ) (η : Fin R → Fin τ → ℝ) (w₀ : Fin K → E) (μ : Measure Z)
    (r : Fin R) (k : Fin K) (d : Fin τ → Z) : E :=
  ∫ S, localSgdRun loss (η r) (flSgdRoundInit loss η w₀ S r k) d
    ∂(Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ)

/-- Definitional unfolding of `avgRoundSgd`. -/
theorem avgRoundSgd_def {K R τ : ℕ} {Z E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace Z]
    (loss : Z → E → ℝ) (η : Fin R → Fin τ → ℝ) (w₀ : Fin K → E) (μ : Measure Z)
    (r : Fin R) (k : Fin K) (d : Fin τ → Z) :
    avgRoundSgd loss η w₀ μ r k d =
      ∫ S, localSgdRun loss (η r) (flSgdRoundInit loss η w₀ S r k) d
        ∂(Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ) :=
  rfl

/-- At the initial round `⟨0, hR⟩`, `avgRoundSgd` reduces deterministically to `localSgdRun`
initialized at `w₀ k`. -/
theorem avgRoundSgd_zero {K R τ : ℕ} {Z E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace Z]
    (loss : Z → E → ℝ) (η : Fin R → Fin τ → ℝ) (w₀ : Fin K → E) (μ : Measure Z)
    [IsProbabilityMeasure μ] (hR : 0 < R) (k : Fin K) (d : Fin τ → Z) :
    avgRoundSgd loss η w₀ μ ⟨0, hR⟩ k d = localSgdRun loss (η ⟨0, hR⟩) (w₀ k) d := by
  simp only [avgRoundSgd_def, flSgdRoundInit_zero, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_smul]

/-- `avgRoundSgd` depends only on the round-`r` client-`k` block `d`, so replacing any sample
`(j, q, t)` outside `(k, r)` in `S` leaves `avgRoundSgd loss η w₀ μ r k (S k r)` invariant. -/
theorem avgRoundSgd_replaceSample_invariant {K R τ : ℕ} {Z E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace Z]
    (loss : Z → E → ℝ) (η : Fin R → Fin τ → ℝ) (w₀ : Fin K → E) (μ : Measure Z)
    (S S' : Fin K → Fin R → Fin τ → Z) {j k : Fin K} {q r : Fin R} (t : Fin τ)
    (h : j ≠ k ∨ q ≠ r) :
    avgRoundSgd loss η w₀ μ r k (replaceSample S S' j q t k r) =
      avgRoundSgd loss η w₀ μ r k (S k r) := by
  rcases h with hj | hq
  · rw [replaceSample_client_of_ne S S' hj.symm q t]
  · rw [replaceSample_round_of_ne S S' j k hq.symm t]

/-- Replacing `(k, r, t)` inside `S` turns the round-`r` client-`k` block passed to `avgRoundSgd`
into `Function.update (S k r) t (S' k r t)`. -/
theorem avgRoundSgd_replaceSample_self {K R τ : ℕ} {Z E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace Z]
    (loss : Z → E → ℝ) (η : Fin R → Fin τ → ℝ) (w₀ : Fin K → E) (μ : Measure Z)
    (S S' : Fin K → Fin R → Fin τ → Z) (k : Fin K) (r : Fin R) (t : Fin τ) :
    avgRoundSgd loss η w₀ μ r k (replaceSample S S' k r t k r) =
      avgRoundSgd loss η w₀ μ r k (Function.update (S k r) t (S' k r t)) := by
  rw [replaceSample_self_round]

/-- Replacing a sample in round `q ≥ r` inside the integrand of `avgRoundSgd` leaves the integral
unchanged. -/
theorem integral_localSgdRun_flSgdRoundInit_replaceSample_of_le {K R τ : ℕ} {Z E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace Z]
    (loss : Z → E → ℝ) (η : Fin R → Fin τ → ℝ) (w₀ : Fin K → E) (μ : Measure Z)
    (S' : Fin K → Fin R → Fin τ → Z) (j : Fin K) {q r : Fin R} (t : Fin τ) (hrq : r ≤ q)
    (k : Fin K) (d : Fin τ → Z) :
    ∫ s, localSgdRun loss (η r)
        (flSgdRoundInit loss η w₀ (replaceSample s S' j q t) r k) d
      ∂(Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin R ↦ Measure.pi fun _ : Fin τ ↦ μ) =
      avgRoundSgd loss η w₀ μ r k d := by
  rw [avgRoundSgd_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [flSgdRoundInit_replaceSample_of_le hrq k]

end SampleReplacementAndAvgRound

end Papers.arxiv_2304_12216
