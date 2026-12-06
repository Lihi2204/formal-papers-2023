module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Keyi Chen, Francesco Orabona,
"Generalized Implicit Follow-The-Regularized-Leader", arXiv:2306.00201 (v1),
https://arxiv.org/abs/2306.00201. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00201.GeneralizedImplicitFTRL
public import Papers.arxiv_2306_00201.ProximalEquivalence

import Papers.arxiv_2306_00201.ConvexDuality
import Papers.arxiv_2306_00201.StrongConvexDuality

/-!
# Two-Step Mirror-Prox Updates for Generalized Implicit FTRL

Formalization of Section 5 (`twostep.tex`) of Keyi Chen and
Francesco Orabona, *Generalized Implicit Follow-The-Regularized-Leader* (`arXiv:2306.00201v1`).

Instead of solving the implicit proximal subproblems `min_z H_t(z)` or `min_z H'_t(z)` exactly,
the two-step Mirror-Prox update evaluates a subgradient of `ℓ_t` after a single fake gradient
step from `θ_t - g_t`. When `ψ_{t+1}` (respectively `ψ_t`) is strongly convex and `ℓ_t` is smooth
with `λ_{t+1} ≥ L_t` (respectively `λ_t ≥ L_t`), this two-step update is guaranteed to improve upon
standard linearized FTRL (`z_t = g_t`) in the surrogate dual objectives `H_t` and `H'_t`.

## Main declarations

* `Papers.«arxiv-2306.00201».twoStepFakeNext`, `Papers.«arxiv-2306.00201».twoStepFakeCurr`:
  fake-step primal predictors `∇ ψ_{t+1,V}^\star(θ_t - g_t)` and `∇ ψ_{t,V}^\star(θ_t - g_t)`.
* `Papers.«arxiv-2306.00201».IsTwoStepHUpdate`, `Papers.«arxiv-2306.00201».IsTwoStepHPrimeUpdate`:
  two-step Mirror-Prox update predicates (Eqs. `(9)`–`(10)`).
* `Papers.«arxiv-2306.00201».isSmoothWrt_restrictedConj`,
  `Papers.«arxiv-2306.00201».restrictedConj_sub_le_of_isSmoothWrt`,
  `Papers.«arxiv-2306.00201».inner_add_le_lossConj_sub_of_isSmoothWrt`:
  smoothness of `ψ_V^\star`, single-step conjugate descent bound, and strong-convexity lower bound
  for `ℓ^\star`.
* `Papers.«arxiv-2306.00201».giftrlH_twoStep_le`,
  `Papers.«arxiv-2306.00201».giftrlHEReal_twoStep_le`,
  `Papers.«arxiv-2306.00201».giftrlDelta_twoStep_nonneg`,
  `Papers.«arxiv-2306.00201».giftrlHPrime_twoStep_le`,
  `Papers.«arxiv-2306.00201».giftrlHPrimeEReal_twoStep_le`,
  `Papers.«arxiv-2306.00201».giftrlDeltaPrime_twoStep_nonneg` (and Euclidean-norm specializations
  `giftrlH_twoStep_le_norm`, `giftrlHPrime_twoStep_le_norm`): Theorem 5.1 (`twostep.tex:21-23`).
* `Papers.«arxiv-2306.00201».twoStep_concrete_instantiation_equal_modulus`,
  `Papers.«arxiv-2306.00201».twoStep_concrete_strict_improvement`: concrete one-dimensional
  intended-domain instantiations verifying non-vacuity and strict surrogate improvement.
* `Papers.«arxiv-2306.00201».counterexample_twoStep_swapped_norm`,
  `Papers.«arxiv-2306.00201».counterexample_twoStep_smoothness_exceeds_lambda`: one-dimensional
  counterexamples refuting the literal wording of `twostep.tex:22` when `ℓ_t` is smooth with
  respect to the dual norm `q` or when `L_t > λ_{t+1}`.

## Source correspondence (`twostep.tex`, `arXiv:2306.00201v1`)

* Eq. `(9)` (`twostep.tex:7-10`): `twoStepFakeNext`, `IsTwoStepHUpdate`.
* Eq. `(10)` (`twostep.tex:12-15`): `twoStepFakeCurr`, `IsTwoStepHPrimeUpdate`.
* Theorem 5.1 (`twostep.tex:21-23`, proof `twostep.tex:25-53`):
  `restrictedConj_sub_le_of_isSmoothWrt`, `inner_add_le_lossConj_sub_of_isSmoothWrt`,
  `giftrlH_twoStep_le`, `giftrlHEReal_twoStep_le`, `giftrlDelta_twoStep_nonneg`,
  `giftrlHPrime_twoStep_le`, `giftrlHPrimeEReal_twoStep_le`, `giftrlDeltaPrime_twoStep_nonneg`.

## Source correspondence notes

In `twostep.tex` (`arXiv:2306.00201v1`; see
`Papers/arxiv-2306.00201/README.md`), line 22 states:
"Assume $\psi_t(\bx)$ proper, closed, and $\lambda_t$-strongly convex with respect to $\|\cdot\|$.
Assume $\ell_t(\bx)$ closed and $\lambda_t$-smooth w.r.t. $\|\cdot\|_\star$ for all $t$. Then,
using Eq. `(9)` and assuming $\lambda_{t+1}\geq L_t$, we have
$H_t(\bz_t)\leq H_t(\bg_t)$."
This statement contains two discrepancies:
1. Smoothness of `ℓ_t` is stated with respect to the **dual** norm `‖·‖_⋆` rather than the
   primal norm `‖·‖` (whereas line 45 dualizes `L_t`-smoothness of `ℓ_t` to `1 / L_t`-strong
   convexity of `ℓ_t^\star` with respect to `‖·‖` and line 48 writes
   `(1 / (2 L_t)) ‖g_t - z_t‖_⋆^2`).
   For a non-Euclidean dual-norm pair `(p, q)` such as `p(v) = (1 / 2) |v|` and `q(v) = 2 |v|` on
   `ℝ`, `H_t(z_t) ≤ H_t(g_t)` fails (`counterexample_twoStep_swapped_norm`).
2. The smoothness modulus of `ℓ_t` is written `λ_t` instead of `L_t`; if `ℓ_t` is `L_t`-smooth
   with `L_t > λ_{t+1}` (violating `λ_{t+1} ≥ L_t`), `H_t(z_t) ≤ H_t(g_t)` fails
   (`counterexample_twoStep_smoothness_exceeds_lambda`).
Stating strong convexity of `ψ` and `L`-smoothness of `ℓ` with respect to the primal gauge `p` of
a dual-norm pair `(p, q)` with `0 < L ≤ λ_{t+1}` places both quadratic terms in the dual gauge
`q` and restores Theorem 5.1.
-/

public section
noncomputable section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Gradient

namespace Papers.arxiv_2306_00201

/-! ### Fake-step predictors and two-step Mirror-Prox update predicates -/

section TwoStepDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Fake-step primal predictor `x'_{t+1} = ∇ ψ_{t+1,V}^\star(θ_t - g_t)` using the next
regularizer `ψ (t + 1)` (Eq. `(9)`, `twostep.tex:7-10`). -/
@[expose, nolint defsWithUnderscore]
def twoStepFakeNext (ψ : ℕ → E → ℝ) (V : Set E) (zSeq gSeq : ℕ → E) (t : ℕ) : E :=
  gradient (restrictedConj (ψ (t + 1)) V) (giftrlTheta zSeq t - gSeq t)

/-- Defining formula of `Papers.«arxiv-2306.00201».twoStepFakeNext`. -/
theorem twoStepFakeNext_def (ψ : ℕ → E → ℝ) (V : Set E) (zSeq gSeq : ℕ → E) (t : ℕ) :
    twoStepFakeNext ψ V zSeq gSeq t =
      gradient (restrictedConj (ψ (t + 1)) V) (giftrlTheta zSeq t - gSeq t) :=
  rfl

/-- `simp`-normal unfolding of `Papers.«arxiv-2306.00201».twoStepFakeNext`. -/
@[simp, grind =]
theorem twoStepFakeNext_apply (ψ : ℕ → E → ℝ) (V : Set E) (zSeq gSeq : ℕ → E) (t : ℕ) :
    twoStepFakeNext ψ V zSeq gSeq t =
      gradient (restrictedConj (ψ (t + 1)) V) (giftrlTheta zSeq t - gSeq t) :=
  rfl

/-- Fake-step primal predictor `x'_t = ∇ ψ_{t,V}^\star(θ_t - g_t)` using the current
regularizer `ψ t` (Eq. `(10)`, `twostep.tex:12-15`). -/
@[expose, nolint defsWithUnderscore]
def twoStepFakeCurr (ψ : ℕ → E → ℝ) (V : Set E) (zSeq gSeq : ℕ → E) (t : ℕ) : E :=
  gradient (restrictedConj (ψ t) V) (giftrlTheta zSeq t - gSeq t)

/-- Defining formula of `Papers.«arxiv-2306.00201».twoStepFakeCurr`. -/
theorem twoStepFakeCurr_def (ψ : ℕ → E → ℝ) (V : Set E) (zSeq gSeq : ℕ → E) (t : ℕ) :
    twoStepFakeCurr ψ V zSeq gSeq t =
      gradient (restrictedConj (ψ t) V) (giftrlTheta zSeq t - gSeq t) :=
  rfl

/-- `simp`-normal unfolding of `Papers.«arxiv-2306.00201».twoStepFakeCurr`. -/
@[simp, grind =]
theorem twoStepFakeCurr_apply (ψ : ℕ → E → ℝ) (V : Set E) (zSeq gSeq : ℕ → E) (t : ℕ) :
    twoStepFakeCurr ψ V zSeq gSeq t =
      gradient (restrictedConj (ψ t) V) (giftrlTheta zSeq t - gSeq t) :=
  rfl

/-- Two-step Mirror-Prox update condition `z_t ∈ ∂ℓ_t(∇ ψ_{t+1,V}^\star(θ_t - g_t))` for the
surrogate objective `H_t` (Eq. `(9)`, `twostep.tex:7-10`). -/
@[expose, nolint defsWithUnderscore]
def IsTwoStepHUpdate (ψ : ℕ → E → ℝ) (V : Set E) (ℓ : ℕ → E → ℝ)
    (zSeq gSeq : ℕ → E) (t : ℕ) : Prop :=
  zSeq t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal))
    (twoStepFakeNext ψ V zSeq gSeq t)

/-- Defining formula of `Papers.«arxiv-2306.00201».IsTwoStepHUpdate`. -/
theorem isTwoStepHUpdate_def (ψ : ℕ → E → ℝ) (V : Set E) (ℓ : ℕ → E → ℝ)
    (zSeq gSeq : ℕ → E) (t : ℕ) :
    IsTwoStepHUpdate ψ V ℓ zSeq gSeq t ↔
      zSeq t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal))
        (twoStepFakeNext ψ V zSeq gSeq t) :=
  Iff.rfl

/-- `simp`-normal unfolding of `Papers.«arxiv-2306.00201».IsTwoStepHUpdate`. -/
@[simp, grind =]
theorem isTwoStepHUpdate_iff {ψ : ℕ → E → ℝ} {V : Set E} {ℓ : ℕ → E → ℝ}
    {zSeq gSeq : ℕ → E} {t : ℕ} :
    IsTwoStepHUpdate ψ V ℓ zSeq gSeq t ↔
      zSeq t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal))
        (twoStepFakeNext ψ V zSeq gSeq t) :=
  Iff.rfl

/-- Two-step Mirror-Prox update condition `z_t ∈ ∂ℓ_t(∇ ψ_{t,V}^\star(θ_t - g_t))` for the
surrogate objective `H'_t` (Eq. `(10)`, `twostep.tex:12-15`). -/
@[expose, nolint defsWithUnderscore]
def IsTwoStepHPrimeUpdate (ψ : ℕ → E → ℝ) (V : Set E) (ℓ : ℕ → E → ℝ)
    (zSeq gSeq : ℕ → E) (t : ℕ) : Prop :=
  zSeq t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal))
    (twoStepFakeCurr ψ V zSeq gSeq t)

/-- Defining formula of `Papers.«arxiv-2306.00201».IsTwoStepHPrimeUpdate`. -/
theorem isTwoStepHPrimeUpdate_def (ψ : ℕ → E → ℝ) (V : Set E) (ℓ : ℕ → E → ℝ)
    (zSeq gSeq : ℕ → E) (t : ℕ) :
    IsTwoStepHPrimeUpdate ψ V ℓ zSeq gSeq t ↔
      zSeq t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal))
        (twoStepFakeCurr ψ V zSeq gSeq t) :=
  Iff.rfl

/-- `simp`-normal unfolding of `Papers.«arxiv-2306.00201».IsTwoStepHPrimeUpdate`. -/
@[simp, grind =]
theorem isTwoStepHPrimeUpdate_iff {ψ : ℕ → E → ℝ} {V : Set E} {ℓ : ℕ → E → ℝ}
    {zSeq gSeq : ℕ → E} {t : ℕ} :
    IsTwoStepHPrimeUpdate ψ V ℓ zSeq gSeq t ↔
      zSeq t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal))
        (twoStepFakeCurr ψ V zSeq gSeq t) :=
  Iff.rfl

/-- Existence of a two-step Mirror-Prox update satisfying `IsTwoStepHUpdate` whenever `∂ℓ_t`
is nonempty at the fake-step predictor `twoStepFakeNext ψ V zSeq gSeq t`. -/
theorem exists_isTwoStepHUpdate [DecidableEq ℕ] (ψ : ℕ → E → ℝ) (V : Set E) (ℓ : ℕ → E → ℝ)
    (zSeq gSeq : ℕ → E) (t : ℕ)
    (hsub : (TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal))
      (twoStepFakeNext ψ V zSeq gSeq t)).Nonempty) :
    ∃ z_t : E, IsTwoStepHUpdate ψ V ℓ (Function.update zSeq t z_t) gSeq t := by
  obtain ⟨z_t, hz⟩ := hsub
  refine ⟨z_t, ?_⟩
  rw [isTwoStepHUpdate_iff, twoStepFakeNext_def]
  have hθ : giftrlTheta (Function.update zSeq t z_t) t = giftrlTheta zSeq t := by
    rw [giftrlTheta_def, giftrlTheta_def]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact Function.update_of_ne (Finset.mem_range.1 hi).ne z_t zSeq
  rw [hθ, ← twoStepFakeNext_def]
  simpa using hz

/-- Existence of a two-step Mirror-Prox update satisfying `IsTwoStepHPrimeUpdate` whenever `∂ℓ_t`
is nonempty at the fake-step predictor `twoStepFakeCurr ψ V zSeq gSeq t`. -/
theorem exists_isTwoStepHPrimeUpdate [DecidableEq ℕ] (ψ : ℕ → E → ℝ) (V : Set E) (ℓ : ℕ → E → ℝ)
    (zSeq gSeq : ℕ → E) (t : ℕ)
    (hsub : (TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal))
      (twoStepFakeCurr ψ V zSeq gSeq t)).Nonempty) :
    ∃ z_t : E, IsTwoStepHPrimeUpdate ψ V ℓ (Function.update zSeq t z_t) gSeq t := by
  obtain ⟨z_t, hz⟩ := hsub
  refine ⟨z_t, ?_⟩
  rw [isTwoStepHPrimeUpdate_iff, twoStepFakeCurr_def]
  have hθ : giftrlTheta (Function.update zSeq t z_t) t = giftrlTheta zSeq t := by
    rw [giftrlTheta_def, giftrlTheta_def]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact Function.update_of_ne (Finset.mem_range.1 hi).ne z_t zSeq
  rw [hθ, ← twoStepFakeCurr_def]
  simpa using hz

end TwoStepDefs

/-! ### Conjugate descent bounds and Theorem 5.1 -/

section TwoStepMain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- If `V` is nonempty and closed (and convex, as carried by `TauCeti.IsStronglyConvexWrt V`) and
`ψ` is lower semicontinuous and `lam`-strongly convex on `V` with respect to `p` (`0 < lam`), then
`restrictedConj ψ V` is `(1 / lam)`-smooth on `Set.univ` with respect to the dual gauge `q`. -/
theorem isSmoothWrt_restrictedConj {p q : E → ℝ} {lam : ℝ} {ψ : E → ℝ} {V : Set E}
    (hd : TauCeti.IsDualNormPair p q) (hV : V.Nonempty) (hV_cl : IsClosed V)
    (hlam : 0 < lam) (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : TauCeti.IsStronglyConvexWrt V p lam ψ) :
    TauCeti.IsSmoothWrt Set.univ q (1 / lam) (restrictedConj ψ V) := by
  have heq := restrictToSet_eq_coe_add_indicatorEReal ψ V
  have hprop : IsProperEReal (restrictToSet ψ V) := by
    rw [heq]
    exact isProperEReal_coe_add_indicatorEReal_iff.2 hV
  have hcl : IsClosedEReal (restrictToSet ψ V) := by
    rw [heq]
    exact isClosedEReal_coe_add_indicatorEReal hV_cl hψ_lsc
  have hconv : IsConvexEReal (restrictToSet ψ V) := by
    rw [heq]
    exact isConvexEReal_coe_add_indicatorEReal_iff.2 (hψ_sc.convexOn hlam.le)
  have hsc : IsSubgradStronglyConvexOn Set.univ p lam (restrictToSet ψ V) := by
    rw [heq]
    exact isSubgradStronglyConvexOn_add_indicatorEReal_of_isStronglyConvexWrt hψ_sc
  exact isSmoothWrt_toReal_fenchelConjugate_of_isSubgradStronglyConvexOn
    hd hlam hprop hcl hconv hsc

/-- Single-step quadratic smoothness upper bound (`twostep.tex:40-44`) for `restrictedConj ψ V`:
`ψ_V^\star(θ - z) - ψ_V^\star(θ - g) ≤ ⟪∇ ψ_V^\star(θ - g), g - z⟫_ℝ + (1 / (2 lam)) q(g - z)^2`. -/
theorem restrictedConj_sub_le_of_isSmoothWrt {ψ : E → ℝ} {V : Set E} {q : E → ℝ} {lam : ℝ}
    (hsm : TauCeti.IsSmoothWrt Set.univ q (1 / lam) (restrictedConj ψ V)) (θ g z : E) :
    restrictedConj ψ V (θ - z) - restrictedConj ψ V (θ - g) ≤
      ⟪gradient (restrictedConj ψ V) (θ - g), g - z⟫_ℝ + (1 / lam) / 2 * (q (g - z)) ^ 2 := by
  have hdiff : DifferentiableAt ℝ (restrictedConj ψ V) (θ - g) :=
    hsm.differentiableAt (Set.mem_univ (θ - g))
  have hdesc := hsm.apply_le_of_hasFDerivAt (Set.mem_univ (θ - g)) (Set.mem_univ (θ - z))
    hdiff.hasGradientAt.hasFDerivAt
  rw [InnerProductSpace.toDual_apply_apply, show (θ - z) - (θ - g) = g - z by abel] at hdesc
  linarith

/-- Strong-convexity lower bound on conjugate loss differences (`twostep.tex:46-51`): if `ℓ` is
convex and `L`-smooth with respect to `p` (`0 < L`), `g ∈ ∂ℓ(x)`, and `z ∈ ∂ℓ(x')`, then
`⟪x', g - z⟫_ℝ + (1 / (2 L)) q(g - z)^2 ≤ ℓ^\star(g) - ℓ^\star(z)`. -/
theorem inner_add_le_lossConj_sub_of_isSmoothWrt {p q : E → ℝ} {L : ℝ} {ℓ : E → ℝ}
    {x g z x' : E} (hd : TauCeti.IsDualNormPair p q) (hL : 0 < L)
    (hℓ_conv : ConvexOn ℝ Set.univ ℓ) (hℓ_sm : TauCeti.IsSmoothWrt Set.univ p L ℓ)
    (hg : g ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ w : EReal)) x)
    (hz : z ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ w : EReal)) x') :
    ⟪x', g - z⟫_ℝ + (1 / L) / 2 * (q (g - z)) ^ 2 ≤ lossConj ℓ g - lossConj ℓ z := by
  have hℓ_lsc : LowerSemicontinuous ℓ :=
    (continuous_iff_continuousAt.2 fun w ↦
      (hℓ_sm.differentiableAt (Set.mem_univ w)).continuousAt).lowerSemicontinuous
  have hx'_conj :
      x' ∈ TauCeti.subdifferential (innerₗ E)
        (TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (ℓ w : EReal))) z :=
    (mem_subdifferential_lossConj_iff hℓ_conv hℓ_lsc).2 hz
  have hℓ_star_sc := isSubgradStronglyConvexOn_fenchelConjugate_of_isSmoothWrt
    hd.symm hL hℓ_conv hℓ_sm
  have hsc := hℓ_star_sc.2 (Set.mem_univ z) (Set.mem_univ g) hx'_conj
  have hz_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hx'_conj
  have hz_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ E) hx'_conj
  have hg_top := fenchelConjugate_loss_ne_top_of_mem_subdifferential hg
  have hg_bot :
      TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (ℓ w : EReal)) g ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ E) (x := 0) (EReal.coe_ne_top _) g
  rw [← EReal.coe_toReal hz_top hz_bot, ← EReal.coe_toReal hg_top hg_bot,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
    ← lossConj_def, ← lossConj_def, ← neg_sub g z, hd.neg_right] at hsc
  linarith

/-- **Theorem 5.1 (Part 1, `twostep.tex:21-23`)**: when `V` is nonempty, closed, and convex (as
carried by `TauCeti.IsStronglyConvexWrt V`), `ψ (t + 1)` is lower semicontinuous and
`lam_next`-strongly convex on `V` with respect to `p`, `ℓ t` is convex and `L`-smooth with
respect to `p`, `L ≤ lam_next`, `g_t ∈ ∂ℓ_t(x_t)`, and `z_t` satisfies the two-step Mirror-Prox
update `IsTwoStepHUpdate ψ V ℓ zSeq gSeq t`, we have `H_t(z_t) ≤ H_t(g_t)`. -/
theorem giftrlH_twoStep_le {p q : E → ℝ} {lam_next L : ℝ} {ψ : ℕ → E → ℝ} {V : Set E}
    {ℓ : ℕ → E → ℝ} {zSeq gSeq x : ℕ → E} {t : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hV : V.Nonempty) (hV_cl : IsClosed V)
    (hlam_next : 0 < lam_next) (hL : 0 < L) (hL_le : L ≤ lam_next)
    (hψ_lsc : LowerSemicontinuous (ψ (t + 1)))
    (hψ_sc : TauCeti.IsStronglyConvexWrt V p lam_next (ψ (t + 1)))
    (hℓ_conv : ConvexOn ℝ Set.univ (ℓ t))
    (hℓ_sm : TauCeti.IsSmoothWrt Set.univ p L (ℓ t))
    (hg : gSeq t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x t))
    (hz : IsTwoStepHUpdate ψ V ℓ zSeq gSeq t) :
    giftrlH ψ V ℓ zSeq t (zSeq t) ≤ giftrlH ψ V ℓ zSeq t (gSeq t) := by
  have hsm := isSmoothWrt_restrictedConj hd hV hV_cl hlam_next hψ_lsc hψ_sc
  have h1 := restrictedConj_sub_le_of_isSmoothWrt hsm (giftrlTheta zSeq t) (gSeq t) (zSeq t)
  rw [← twoStepFakeNext_def] at h1
  have h2 := inner_add_le_lossConj_sub_of_isSmoothWrt hd hL hℓ_conv hℓ_sm hg hz
  have hinv : 1 / lam_next ≤ 1 / L := one_div_le_one_div_of_le hL hL_le
  have hsq_nn : 0 ≤ (q (gSeq t - zSeq t)) ^ 2 := sq_nonneg _
  have hquad :
      (1 / lam_next) / 2 * (q (gSeq t - zSeq t)) ^ 2 ≤
        (1 / L) / 2 * (q (gSeq t - zSeq t)) ^ 2 := by
    nlinarith
  rw [giftrlH_def, giftrlH_def]
  linarith

/-- Nonnegativity of the single-round surrogate gain `δ_t = H_t(g_t) - H_t(z_t) ≥ 0` under the
two-step Mirror-Prox update `IsTwoStepHUpdate` (`twostep.tex:21-23`). -/
theorem giftrlDelta_twoStep_nonneg {p q : E → ℝ} {lam_next L : ℝ} {ψ : ℕ → E → ℝ} {V : Set E}
    {ℓ : ℕ → E → ℝ} {zSeq gSeq x : ℕ → E} {t : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hV : V.Nonempty) (hV_cl : IsClosed V)
    (hlam_next : 0 < lam_next) (hL : 0 < L) (hL_le : L ≤ lam_next)
    (hψ_lsc : LowerSemicontinuous (ψ (t + 1)))
    (hψ_sc : TauCeti.IsStronglyConvexWrt V p lam_next (ψ (t + 1)))
    (hℓ_conv : ConvexOn ℝ Set.univ (ℓ t))
    (hℓ_sm : TauCeti.IsSmoothWrt Set.univ p L (ℓ t))
    (hg : gSeq t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x t))
    (hz : IsTwoStepHUpdate ψ V ℓ zSeq gSeq t) :
    0 ≤ giftrlDelta ψ V ℓ zSeq gSeq t := by
  rw [giftrlDelta_def]
  linarith [giftrlH_twoStep_le hd hV hV_cl hlam_next hL hL_le hψ_lsc hψ_sc hℓ_conv hℓ_sm hg hz]

private lemma fenchelConjugate_restrictToSet_ne_top {p q : E → ℝ} {lam : ℝ} {ψ : E → ℝ} {V : Set E}
    (hd : TauCeti.IsDualNormPair p q) (hV : V.Nonempty) (hV_cl : IsClosed V)
    (hlam : 0 < lam) (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : TauCeti.IsStronglyConvexWrt V p lam ψ) (θ : E) :
    TauCeti.fenchelConjugate (innerₗ E) (restrictToSet ψ V) θ ≠ ⊤ := by
  have heq := restrictToSet_eq_coe_add_indicatorEReal ψ V
  have hprop : IsProperEReal (restrictToSet ψ V) := by
    rw [heq]; exact isProperEReal_coe_add_indicatorEReal_iff.2 hV
  have hcl : IsClosedEReal (restrictToSet ψ V) := by
    rw [heq]; exact isClosedEReal_coe_add_indicatorEReal hV_cl hψ_lsc
  have hconv : IsConvexEReal (restrictToSet ψ V) := by
    rw [heq]; exact isConvexEReal_coe_add_indicatorEReal_iff.2 (hψ_sc.convexOn hlam.le)
  have hsc : IsSubgradStronglyConvexOn Set.univ p lam (restrictToSet ψ V) := by
    rw [heq]; exact isSubgradStronglyConvexOn_add_indicatorEReal_of_isStronglyConvexWrt hψ_sc
  exact (fenchelConjugate_ne_bot_and_ne_top_of_isSubgradStronglyConvexOn
    hd hlam hprop hcl hconv hsc θ).2

/-- **Theorem 5.1 (Part 1, extended-real form, `twostep.tex:21-23`)**: under the hypotheses of
`giftrlH_twoStep_le`, the extended-real surrogate objective `giftrlHEReal` satisfies
`H_t(z_t) ≤ H_t(g_t)`. -/
theorem giftrlHEReal_twoStep_le {p q : E → ℝ} {lam_next L : ℝ} {ψ : ℕ → E → ℝ} {V : Set E}
    {ℓ : ℕ → E → ℝ} {zSeq gSeq x : ℕ → E} {t : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hV : V.Nonempty) (hV_cl : IsClosed V)
    (hlam_next : 0 < lam_next) (hL : 0 < L) (hL_le : L ≤ lam_next)
    (hψ_lsc : LowerSemicontinuous (ψ (t + 1)))
    (hψ_sc : TauCeti.IsStronglyConvexWrt V p lam_next (ψ (t + 1)))
    (hℓ_conv : ConvexOn ℝ Set.univ (ℓ t))
    (hℓ_sm : TauCeti.IsSmoothWrt Set.univ p L (ℓ t))
    (hg : gSeq t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x t))
    (hz : IsTwoStepHUpdate ψ V ℓ zSeq gSeq t) :
    giftrlHEReal ψ V ℓ zSeq t (zSeq t) ≤ giftrlHEReal ψ V ℓ zSeq t (gSeq t) := by
  have hψ_fin := fenchelConjugate_restrictToSet_ne_top hd hV hV_cl hlam_next hψ_lsc hψ_sc
  have hg_fin := fenchelConjugate_loss_ne_top_of_mem_subdifferential hg
  have hz_fin := fenchelConjugate_loss_ne_top_of_mem_subdifferential hz
  rw [giftrlHEReal_eq_coe_giftrlH hV (hψ_fin _) hz_fin,
    giftrlHEReal_eq_coe_giftrlH hV (hψ_fin _) hg_fin, EReal.coe_le_coe_iff]
  exact giftrlH_twoStep_le hd hV hV_cl hlam_next hL hL_le hψ_lsc hψ_sc hℓ_conv hℓ_sm hg hz

/-- **Theorem 5.1 (Part 2, `twostep.tex:21-23`)**: when `V` is nonempty, closed, and convex (as
carried by `TauCeti.IsStronglyConvexWrt V`), `ψ t` is lower semicontinuous and `lam_t`-strongly
convex on `V` with respect to `p`, `ℓ t` is convex and `L`-smooth with respect to `p`,
`L ≤ lam_t`, `g_t ∈ ∂ℓ_t(x_t)`, and `z_t` satisfies the two-step Mirror-Prox update
`IsTwoStepHPrimeUpdate ψ V ℓ zSeq gSeq t`, we have `H'_t(z_t) ≤ H'_t(g_t)`. -/
theorem giftrlHPrime_twoStep_le {p q : E → ℝ} {lam_t L : ℝ} {ψ : ℕ → E → ℝ} {V : Set E}
    {ℓ : ℕ → E → ℝ} {zSeq gSeq x : ℕ → E} {t : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hV : V.Nonempty) (hV_cl : IsClosed V)
    (hlam_t : 0 < lam_t) (hL : 0 < L) (hL_le : L ≤ lam_t)
    (hψ_lsc : LowerSemicontinuous (ψ t))
    (hψ_sc : TauCeti.IsStronglyConvexWrt V p lam_t (ψ t))
    (hℓ_conv : ConvexOn ℝ Set.univ (ℓ t))
    (hℓ_sm : TauCeti.IsSmoothWrt Set.univ p L (ℓ t))
    (hg : gSeq t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x t))
    (hz : IsTwoStepHPrimeUpdate ψ V ℓ zSeq gSeq t) :
    giftrlHPrime ψ V ℓ zSeq t (zSeq t) ≤ giftrlHPrime ψ V ℓ zSeq t (gSeq t) := by
  have hsm := isSmoothWrt_restrictedConj hd hV hV_cl hlam_t hψ_lsc hψ_sc
  have h1 := restrictedConj_sub_le_of_isSmoothWrt hsm (giftrlTheta zSeq t) (gSeq t) (zSeq t)
  rw [← twoStepFakeCurr_def] at h1
  have h2 := inner_add_le_lossConj_sub_of_isSmoothWrt hd hL hℓ_conv hℓ_sm hg hz
  have hinv : 1 / lam_t ≤ 1 / L := one_div_le_one_div_of_le hL hL_le
  have hsq_nn : 0 ≤ (q (gSeq t - zSeq t)) ^ 2 := sq_nonneg _
  have hquad :
      (1 / lam_t) / 2 * (q (gSeq t - zSeq t)) ^ 2 ≤
        (1 / L) / 2 * (q (gSeq t - zSeq t)) ^ 2 := by
    nlinarith
  rw [giftrlHPrime_def, giftrlHPrime_def]
  linarith

/-- **Theorem 5.1 (Part 2, extended-real form, `twostep.tex:21-23`)**: under the hypotheses of
`giftrlHPrime_twoStep_le`, the extended-real surrogate objective `giftrlHPrimeEReal` satisfies
`H'_t(z_t) ≤ H'_t(g_t)`. -/
theorem giftrlHPrimeEReal_twoStep_le {p q : E → ℝ} {lam_t L : ℝ} {ψ : ℕ → E → ℝ} {V : Set E}
    {ℓ : ℕ → E → ℝ} {zSeq gSeq x : ℕ → E} {t : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hV : V.Nonempty) (hV_cl : IsClosed V)
    (hlam_t : 0 < lam_t) (hL : 0 < L) (hL_le : L ≤ lam_t)
    (hψ_lsc : LowerSemicontinuous (ψ t))
    (hψ_sc : TauCeti.IsStronglyConvexWrt V p lam_t (ψ t))
    (hℓ_conv : ConvexOn ℝ Set.univ (ℓ t))
    (hℓ_sm : TauCeti.IsSmoothWrt Set.univ p L (ℓ t))
    (hg : gSeq t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x t))
    (hz : IsTwoStepHPrimeUpdate ψ V ℓ zSeq gSeq t) :
    giftrlHPrimeEReal ψ V ℓ zSeq t (zSeq t) ≤ giftrlHPrimeEReal ψ V ℓ zSeq t (gSeq t) := by
  have hψ_fin := fenchelConjugate_restrictToSet_ne_top hd hV hV_cl hlam_t hψ_lsc hψ_sc
  have hg_fin := fenchelConjugate_loss_ne_top_of_mem_subdifferential hg
  have hz_fin := fenchelConjugate_loss_ne_top_of_mem_subdifferential hz
  rw [giftrlHPrimeEReal_eq_coe_giftrlHPrime hV (hψ_fin _) hz_fin,
    giftrlHPrimeEReal_eq_coe_giftrlHPrime hV (hψ_fin _) hg_fin, EReal.coe_le_coe_iff]
  exact giftrlHPrime_twoStep_le hd hV hV_cl hlam_t hL hL_le hψ_lsc hψ_sc hℓ_conv hℓ_sm hg hz

/-- Nonnegativity of the single-round surrogate gain `δ'_t = H'_t(g_t) - H'_t(z_t) ≥ 0` under the
two-step Mirror-Prox update `IsTwoStepHPrimeUpdate` (`twostep.tex:21-23`). -/
theorem giftrlDeltaPrime_twoStep_nonneg {p q : E → ℝ} {lam_t L : ℝ} {ψ : ℕ → E → ℝ} {V : Set E}
    {ℓ : ℕ → E → ℝ} {zSeq gSeq x : ℕ → E} {t : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hV : V.Nonempty) (hV_cl : IsClosed V)
    (hlam_t : 0 < lam_t) (hL : 0 < L) (hL_le : L ≤ lam_t)
    (hψ_lsc : LowerSemicontinuous (ψ t))
    (hψ_sc : TauCeti.IsStronglyConvexWrt V p lam_t (ψ t))
    (hℓ_conv : ConvexOn ℝ Set.univ (ℓ t))
    (hℓ_sm : TauCeti.IsSmoothWrt Set.univ p L (ℓ t))
    (hg : gSeq t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x t))
    (hz : IsTwoStepHPrimeUpdate ψ V ℓ zSeq gSeq t) :
    0 ≤ giftrlDeltaPrime ψ V ℓ zSeq gSeq t := by
  rw [giftrlDeltaPrime_def]
  linarith [giftrlHPrime_twoStep_le hd hV hV_cl hlam_t hL hL_le hψ_lsc hψ_sc hℓ_conv hℓ_sm hg hz]

/-- Euclidean-norm (`p = norm`, `q = norm`) specialization of `giftrlH_twoStep_le`. -/
theorem giftrlH_twoStep_le_norm {lam_next L : ℝ} {ψ : ℕ → E → ℝ} {V : Set E}
    {ℓ : ℕ → E → ℝ} {zSeq gSeq x : ℕ → E} {t : ℕ}
    (hV : V.Nonempty) (hV_cl : IsClosed V)
    (hlam_next : 0 < lam_next) (hL : 0 < L) (hL_le : L ≤ lam_next)
    (hψ_lsc : LowerSemicontinuous (ψ (t + 1)))
    (hψ_sc : TauCeti.IsStronglyConvexWrt V norm lam_next (ψ (t + 1)))
    (hℓ_conv : ConvexOn ℝ Set.univ (ℓ t))
    (hℓ_sm : TauCeti.IsSmoothWrt Set.univ norm L (ℓ t))
    (hg : gSeq t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x t))
    (hz : IsTwoStepHUpdate ψ V ℓ zSeq gSeq t) :
    giftrlH ψ V ℓ zSeq t (zSeq t) ≤ giftrlH ψ V ℓ zSeq t (gSeq t) :=
  giftrlH_twoStep_le TauCeti.isDualNormPair_norm hV hV_cl hlam_next hL hL_le
    hψ_lsc hψ_sc hℓ_conv hℓ_sm hg hz

/-- Euclidean-norm (`p = norm`, `q = norm`) specialization of `giftrlHPrime_twoStep_le`. -/
theorem giftrlHPrime_twoStep_le_norm {lam_t L : ℝ} {ψ : ℕ → E → ℝ} {V : Set E}
    {ℓ : ℕ → E → ℝ} {zSeq gSeq x : ℕ → E} {t : ℕ}
    (hV : V.Nonempty) (hV_cl : IsClosed V)
    (hlam_t : 0 < lam_t) (hL : 0 < L) (hL_le : L ≤ lam_t)
    (hψ_lsc : LowerSemicontinuous (ψ t))
    (hψ_sc : TauCeti.IsStronglyConvexWrt V norm lam_t (ψ t))
    (hℓ_conv : ConvexOn ℝ Set.univ (ℓ t))
    (hℓ_sm : TauCeti.IsSmoothWrt Set.univ norm L (ℓ t))
    (hg : gSeq t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x t))
    (hz : IsTwoStepHPrimeUpdate ψ V ℓ zSeq gSeq t) :
    giftrlHPrime ψ V ℓ zSeq t (zSeq t) ≤ giftrlHPrime ψ V ℓ zSeq t (gSeq t) :=
  giftrlHPrime_twoStep_le TauCeti.isDualNormPair_norm hV hV_cl hlam_t hL hL_le
    hψ_lsc hψ_sc hℓ_conv hℓ_sm hg hz

end TwoStepMain

/-! ### Concrete intended-domain instantiations and source-discrepancy counterexamples -/

section ConcreteWitness

private lemma mul_sq_eq_quadRegularizer (c w : ℝ) :
    c * w ^ 2 = quadRegularizer (2 * c) w := by
  rw [quadRegularizer_def, Real.norm_eq_abs, sq_abs]; ring

private lemma restrictedConj_mul_sq_univ {c : ℝ} (hc : 0 < c) :
    restrictedConj (fun w : ℝ ↦ c * w ^ 2) Set.univ = fun θ : ℝ ↦ (1 / (4 * c)) * θ ^ 2 := by
  ext θ
  have hq : (fun w : ℝ ↦ c * w ^ 2) = quadRegularizer (2 * c) :=
    funext (mul_sq_eq_quadRegularizer c)
  rw [hq, restrictedConj_quadRegularizer_univ (by positivity : 0 < 2 * c),
    Real.norm_eq_abs, sq_abs]; ring

private lemma lossConj_mul_sq {c : ℝ} (hc : 0 < c) :
    lossConj (fun w : ℝ ↦ c * w ^ 2) = fun z : ℝ ↦ (1 / (4 * c)) * z ^ 2 := by
  ext z
  have hfun : (fun w : ℝ ↦ ((c * w ^ 2 : ℝ) : EReal)) =
      fun w : ℝ ↦ (quadRegularizer (2 * c) w : EReal) :=
    funext fun w ↦ by rw [mul_sq_eq_quadRegularizer]
  rw [lossConj_def, hfun, fenchelConjugate_quadRegularizer (by positivity : 0 < 2 * c),
    EReal.toReal_coe, Real.norm_eq_abs, sq_abs]; ring

private lemma hasFDerivAt_mul_sq (c θ : ℝ) :
    HasFDerivAt (fun y : ℝ ↦ c * y ^ 2) (innerSL ℝ (2 * c * θ)) θ := by
  rw [hasFDerivAt_iff_tendsto]
  have hrem : ∀ y : ℝ,
      ‖y - θ‖⁻¹ * ‖c * y ^ 2 - c * θ ^ 2 - (innerSL ℝ (2 * c * θ)) (y - θ)‖ ≤
        |c| * ‖y - θ‖ := fun y ↦ by
    rw [innerSL_apply_apply, RCLike.inner_apply, conj_trivial,
      show c * y ^ 2 - c * θ ^ 2 - (y - θ) * (2 * c * θ) = c * (y - θ) ^ 2 by ring,
      norm_mul, Real.norm_eq_abs, sq, ← mul_assoc]
    by_cases hy : y = θ
    · simp [hy]
    · have hpos : 0 < ‖y - θ‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
      have hinv : ‖y - θ‖⁻¹ * (|c| * ‖y - θ‖ * ‖y - θ‖) = |c| * ‖y - θ‖ := by
        field_simp [hpos.ne']
      rw [Real.norm_eq_abs] at hinv
      rw [Real.norm_eq_abs, norm_mul, Real.norm_eq_abs]; linarith
  refine squeeze_zero (fun _ ↦ by positivity) hrem ?_
  simpa only [sub_self, norm_zero, mul_zero] using
    (by fun_prop : Continuous fun y : ℝ ↦ |c| * ‖y - θ‖).tendsto θ

private lemma bregmanDivergence_mul_sq (c y x : ℝ) :
    bregmanDivergence (fun w : ℝ ↦ c * w ^ 2) y x = c * (y - x) ^ 2 := by
  rw [(hasFDerivAt_mul_sq c x).bregmanDivergence_eq, innerSL_apply_apply,
    RCLike.inner_apply, conj_trivial]; ring

private lemma gradient_mul_sq (c θ : ℝ) :
    gradient (fun y : ℝ ↦ c * y ^ 2) θ = 2 * c * θ := by
  have hdual : (InnerProductSpace.toDual ℝ ℝ).symm (innerSL ℝ (2 * c * θ)) = 2 * c * θ :=
    (InnerProductSpace.toDual ℝ ℝ).injective (by
      ext; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply])
  exact (hasFDerivAt_mul_sq c θ).hasGradientAt.gradient.trans hdual

private lemma convexOn_mul_sq {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ (Set.univ : Set ℝ) (fun w : ℝ ↦ c * w ^ 2) :=
  (convexOn_univ_iff_bregmanDivergence_nonneg
    fun x ↦ (hasFDerivAt_mul_sq c x).differentiableAt).2 fun x y ↦ by
      rw [bregmanDivergence_mul_sq]; positivity

private lemma isStronglyConvexWrt_mul_sq {c a : ℝ} (hca : a ^ 2 ≤ 2 * c) :
    TauCeti.IsStronglyConvexWrt (Set.univ : Set ℝ) (fun v : ℝ ↦ a * |v|) 1
      (fun w : ℝ ↦ c * w ^ 2) := by
  rw [TauCeti.isStronglyConvexWrt_iff_bregmanDivergence_ge convex_univ
    (fun r v ↦ by simp only [smul_eq_mul, abs_mul]; ring)
    (fun x _ ↦ (hasFDerivAt_mul_sq c x).differentiableAt)]
  intro y _ x _
  rw [bregmanDivergence_mul_sq, mul_pow, sq_abs]
  nlinarith [sq_nonneg (y - x)]

private lemma isSmoothWrt_mul_sq {c b L : ℝ} (hL : 2 * c ≤ L * b ^ 2) :
    TauCeti.IsSmoothWrt (Set.univ : Set ℝ) (fun v : ℝ ↦ b * |v|) L
      (fun w : ℝ ↦ c * w ^ 2) := by
  refine ⟨fun x _ ↦ (hasFDerivAt_mul_sq c x).differentiableAt, fun y _ x _ ↦ ?_⟩
  rw [bregmanDivergence_mul_sq, mul_pow, sq_abs]
  nlinarith [sq_nonneg (y - x)]

private lemma mem_subdifferential_mul_sq {c x g : ℝ} (hc : 0 ≤ c) (hg : g = 2 * c * x) :
    g ∈ TauCeti.subdifferential (innerₗ ℝ)
      (fun w : ℝ ↦ ((c * w ^ 2 : ℝ) : EReal)) x := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro w
  rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, hg]
  nlinarith [sq_nonneg (w - x)]

private lemma exists_real_scale_att {r : ℝ} (hr : 0 < r) (x : ℝ) :
    ∃ v : ℝ, r⁻¹ * |v| ≤ 1 ∧ ⟪x, v⟫_ℝ = r * |x| := by
  by_cases hx : 0 ≤ x
  · exact ⟨r, by rw [abs_of_pos hr, inv_mul_cancel₀ hr.ne'],
      by rw [RCLike.inner_apply, conj_trivial, abs_of_nonneg hx]⟩
  · exact ⟨-r, by rw [abs_neg, abs_of_pos hr, inv_mul_cancel₀ hr.ne'],
      by rw [RCLike.inner_apply, conj_trivial, abs_of_neg (not_le.1 hx)]; ring⟩

private lemma isDualNormPair_real_scale {a : ℝ} (ha : 0 < a) :
    TauCeti.IsDualNormPair (fun x : ℝ ↦ a * |x|) (fun v : ℝ ↦ a⁻¹ * |v|) :=
  TauCeti.IsDualNormPair.of_exists_dual_eq
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    (fun c x ↦ by simp only [smul_eq_mul, abs_mul]; ring)
    (fun c v ↦ by simp only [smul_eq_mul, abs_mul]; ring)
    (fun x v ↦ by
      rw [RCLike.inner_apply, conj_trivial]
      calc v * x ≤ |v * x| := le_abs_self _
        _ = |x| * |v| := by rw [abs_mul, mul_comm]
        _ = (a * |x|) * (a⁻¹ * |v|) := by field_simp [ha.ne'])
    (exists_real_scale_att ha)
    (fun v ↦ by
      obtain ⟨x, hx1, hx2⟩ := exists_real_scale_att (inv_pos.2 ha) v
      rw [inv_inv] at hx1
      exact ⟨x, hx1, by rwa [real_inner_comm]⟩)

private lemma twoStepFakeNext_mul_sq (zSeq : ℕ → ℝ) {c g : ℝ} (hc : 0 < c) :
    twoStepFakeNext (fun (_ : ℕ) (w : ℝ) ↦ c * w ^ 2) Set.univ zSeq (fun (_ : ℕ) ↦ g) 0 =
      2 * (1 / (4 * c)) * (-g) := by
  rw [twoStepFakeNext_def, restrictedConj_mul_sq_univ hc, gradient_mul_sq, giftrlTheta_zero,
    zero_sub]

/-- Concrete instantiation of Theorem 5.1 on `E = ℝ`, `V = Set.univ`, `ψ t x = (1 / 2) * x ^ 2`,
`ℓ t x = (1 / 2) * x ^ 2` (`λ = L = 1`) at `t = 0` and `x 0 = 1`: all hypotheses hold jointly with
`gSeq 0 = 1` and `zSeq 0 = -1`, giving `giftrlH ... (zSeq 0) ≤ giftrlH ... (gSeq 0)`. -/
theorem twoStep_concrete_instantiation_equal_modulus :
    let ψ : ℕ → ℝ → ℝ := fun _ w ↦ (1 / 2 : ℝ) * w ^ 2
    let ℓ : ℕ → ℝ → ℝ := fun _ w ↦ (1 / 2 : ℝ) * w ^ 2
    let x : ℕ → ℝ := fun _ ↦ 1
    let gSeq : ℕ → ℝ := fun _ ↦ 1
    let zSeq : ℕ → ℝ := fun _ ↦ -1
    gSeq 0 ∈ TauCeti.subdifferential (innerₗ ℝ) (fun w ↦ (ℓ 0 w : EReal)) (x 0) ∧
      IsTwoStepHUpdate ψ Set.univ ℓ zSeq gSeq 0 ∧
      IsTwoStepHPrimeUpdate ψ Set.univ ℓ zSeq gSeq 0 ∧
      giftrlH ψ Set.univ ℓ zSeq 0 (zSeq 0) ≤ giftrlH ψ Set.univ ℓ zSeq 0 (gSeq 0) ∧
      giftrlHPrime ψ Set.univ ℓ zSeq 0 (zSeq 0) ≤ giftrlHPrime ψ Set.univ ℓ zSeq 0 (gSeq 0) := by
  intro ψ ℓ x gSeq zSeq
  have hz_h : IsTwoStepHUpdate ψ Set.univ ℓ zSeq gSeq 0 := by
    rw [isTwoStepHUpdate_iff, twoStepFakeNext_mul_sq zSeq (by norm_num)]
    exact mem_subdifferential_mul_sq (by norm_num) (by norm_num)
  have hψ_lsc : LowerSemicontinuous (fun w : ℝ ↦ (1 / 2 : ℝ) * w ^ 2) :=
    (by fun_prop : Continuous fun w : ℝ ↦ (1 / 2 : ℝ) * w ^ 2).lowerSemicontinuous
  have hψ_sc : TauCeti.IsStronglyConvexWrt (Set.univ : Set ℝ) norm 1
      (fun w : ℝ ↦ (1 / 2 : ℝ) * w ^ 2) := by
    simpa [Real.norm_eq_abs] using
      isStronglyConvexWrt_mul_sq (c := 1 / 2) (a := 1) (by norm_num)
  have hℓ_sm : TauCeti.IsSmoothWrt (Set.univ : Set ℝ) norm 1
      (fun w : ℝ ↦ (1 / 2 : ℝ) * w ^ 2) := by
    simpa [Real.norm_eq_abs] using
      isSmoothWrt_mul_sq (c := 1 / 2) (b := 1) (L := 1) (by norm_num)
  have hg : gSeq 0 ∈ TauCeti.subdifferential (innerₗ ℝ) (fun w ↦ (ℓ 0 w : EReal)) (x 0) :=
    mem_subdifferential_mul_sq (by norm_num) (by norm_num)
  refine ⟨hg, hz_h, hz_h, ?_, ?_⟩
  · exact giftrlH_twoStep_le_norm (x := x) Set.univ_nonempty isClosed_univ zero_lt_one zero_lt_one
      le_rfl hψ_lsc hψ_sc (convexOn_mul_sq (by norm_num)) hℓ_sm hg hz_h
  · exact giftrlHPrime_twoStep_le_norm (x := x) Set.univ_nonempty isClosed_univ zero_lt_one
      zero_lt_one le_rfl hψ_lsc hψ_sc (convexOn_mul_sq (by norm_num)) hℓ_sm hg hz_h

/-- Strict surrogate improvement witness on `E = ℝ`, `V = Set.univ`, `ψ t x = x ^ 2` (`λ = 2`), and
`ℓ t x = (1 / 2) * x ^ 2` (`L = 1`) at `t = 0` and `x 0 = 1`: all hypotheses of Theorem 5.1 hold
with `gSeq 0 = 1` and `zSeq 0 = -1 / 2`, and `H_0(z_0) = 3 / 16 < 3 / 4 = H_0(g_0)`. -/
theorem twoStep_concrete_strict_improvement :
    let ψ : ℕ → ℝ → ℝ := fun _ w ↦ w ^ 2
    let ℓ : ℕ → ℝ → ℝ := fun _ w ↦ (1 / 2 : ℝ) * w ^ 2
    let x : ℕ → ℝ := fun _ ↦ 1
    let gSeq : ℕ → ℝ := fun _ ↦ 1
    let zSeq : ℕ → ℝ := fun _ ↦ -(1 / 2 : ℝ)
    gSeq 0 ∈ TauCeti.subdifferential (innerₗ ℝ) (fun w ↦ (ℓ 0 w : EReal)) (x 0) ∧
      IsTwoStepHUpdate ψ Set.univ ℓ zSeq gSeq 0 ∧
      IsTwoStepHPrimeUpdate ψ Set.univ ℓ zSeq gSeq 0 ∧
      giftrlH ψ Set.univ ℓ zSeq 0 (zSeq 0) < giftrlH ψ Set.univ ℓ zSeq 0 (gSeq 0) ∧
      0 < giftrlDelta ψ Set.univ ℓ zSeq gSeq 0 := by
  intro ψ ℓ x gSeq zSeq
  have hψ_eq : (fun w : ℝ ↦ w ^ 2) = fun w : ℝ ↦ (1 : ℝ) * w ^ 2 := by ext w; ring
  have hz_h : IsTwoStepHUpdate ψ Set.univ ℓ zSeq gSeq 0 := by
    rw [isTwoStepHUpdate_iff, twoStepFakeNext_def]
    dsimp only [ψ, gSeq]
    rw [hψ_eq, restrictedConj_mul_sq_univ zero_lt_one, gradient_mul_sq, giftrlTheta_zero]
    exact mem_subdifferential_mul_sq (by norm_num) (by norm_num)
  have hg : gSeq 0 ∈ TauCeti.subdifferential (innerₗ ℝ) (fun w ↦ (ℓ 0 w : EReal)) (x 0) :=
    mem_subdifferential_mul_sq (by norm_num) (by norm_num)
  have hlt : giftrlH ψ Set.univ ℓ zSeq 0 (zSeq 0) < giftrlH ψ Set.univ ℓ zSeq 0 (gSeq 0) := by
    rw [giftrlH_def, giftrlH_def]
    dsimp only [ψ, ℓ]
    rw [hψ_eq, restrictedConj_mul_sq_univ zero_lt_one, lossConj_mul_sq (by norm_num),
      giftrlTheta_zero]
    dsimp only [zSeq, gSeq]; norm_num
  refine ⟨hg, hz_h, hz_h, hlt, ?_⟩
  rw [giftrlDelta_def]; linarith

/-- **Source-discrepancy counterexample 1 (`twostep.tex:22`, swapped dual norm)**: on `E = ℝ`
with the non-Euclidean dual-norm pair `p(v) = (1 / 2) |v|` and `q(v) = 2 |v|`, `V = Set.univ`,
`ψ t w = (1 / 8) w ^ 2` (`1`-strongly convex w.r.t. `p`), and `ℓ t w = 2 w ^ 2` (`1`-smooth
w.r.t. the **dual** norm `q`, as stated literally in `twostep.tex:22`, with `λ = L = 1`), the
two-step Mirror-Prox update at `t = 0`, `x 0 = 1` gives `gSeq 0 = 4` and `zSeq 0 = -64`, yielding
`H_0(g_0) = 34 < 8704 = H_0(z_0)` and refuting `H_t(z_t) ≤ H_t(g_t)`. -/
theorem counterexample_twoStep_swapped_norm :
    let p : ℝ → ℝ := fun v ↦ (1 / 2 : ℝ) * |v|
    let q : ℝ → ℝ := fun v ↦ 2 * |v|
    let ψ : ℕ → ℝ → ℝ := fun _ w ↦ (1 / 8 : ℝ) * w ^ 2
    let ℓ : ℕ → ℝ → ℝ := fun _ w ↦ 2 * w ^ 2
    let x : ℕ → ℝ := fun _ ↦ 1
    let gSeq : ℕ → ℝ := fun _ ↦ 4
    let zSeq : ℕ → ℝ := fun _ ↦ -64
    TauCeti.IsDualNormPair p q ∧
      LowerSemicontinuous (ψ 0) ∧
      TauCeti.IsStronglyConvexWrt Set.univ p 1 (ψ 0) ∧
      LowerSemicontinuous (ℓ 0) ∧
      ConvexOn ℝ Set.univ (ℓ 0) ∧
      TauCeti.IsSmoothWrt Set.univ q 1 (ℓ 0) ∧
      gSeq 0 ∈ TauCeti.subdifferential (innerₗ ℝ) (fun w ↦ (ℓ 0 w : EReal)) (x 0) ∧
      IsTwoStepHUpdate ψ Set.univ ℓ zSeq gSeq 0 ∧
      IsTwoStepHPrimeUpdate ψ Set.univ ℓ zSeq gSeq 0 ∧
      giftrlH ψ Set.univ ℓ zSeq 0 (gSeq 0) < giftrlH ψ Set.univ ℓ zSeq 0 (zSeq 0) ∧
      giftrlHPrime ψ Set.univ ℓ zSeq 0 (gSeq 0) < giftrlHPrime ψ Set.univ ℓ zSeq 0 (zSeq 0) ∧
      ¬ (giftrlH ψ Set.univ ℓ zSeq 0 (zSeq 0) ≤ giftrlH ψ Set.univ ℓ zSeq 0 (gSeq 0)) := by
  intro p q ψ ℓ x gSeq zSeq
  have hd : TauCeti.IsDualNormPair p q := by
    have hq_eq : q = fun v : ℝ ↦ (1 / 2 : ℝ)⁻¹ * |v| := by ext v; norm_num [q]
    rw [hq_eq]; exact isDualNormPair_real_scale (by norm_num)
  have hz_h : IsTwoStepHUpdate ψ Set.univ ℓ zSeq gSeq 0 := by
    rw [isTwoStepHUpdate_iff, twoStepFakeNext_mul_sq zSeq (by norm_num)]
    exact mem_subdifferential_mul_sq (by norm_num) (by norm_num)
  have hg : gSeq 0 ∈ TauCeti.subdifferential (innerₗ ℝ) (fun w ↦ (ℓ 0 w : EReal)) (x 0) :=
    mem_subdifferential_mul_sq (by norm_num) (by norm_num)
  have hlt : giftrlH ψ Set.univ ℓ zSeq 0 (gSeq 0) < giftrlH ψ Set.univ ℓ zSeq 0 (zSeq 0) := by
    rw [giftrlH_def, giftrlH_def]
    dsimp only [ψ, ℓ]
    rw [restrictedConj_mul_sq_univ (by norm_num), lossConj_mul_sq (by norm_num),
      giftrlTheta_zero]
    dsimp only [zSeq, gSeq]; norm_num
  refine ⟨hd, (by fun_prop : Continuous (ψ 0)).lowerSemicontinuous,
    isStronglyConvexWrt_mul_sq (by norm_num),
    (by fun_prop : Continuous (ℓ 0)).lowerSemicontinuous,
    convexOn_mul_sq (by norm_num), isSmoothWrt_mul_sq (by norm_num),
    hg, hz_h, hz_h, hlt, hlt, not_le.2 hlt⟩

/-- **Source-discrepancy counterexample 2 (`twostep.tex:22`, smoothness exceeding `λ_{t+1}`)**:
on `E = ℝ` with Euclidean norm, `V = Set.univ`, `ψ t w = (1 / 2) w ^ 2` (`λ = 1`), and
`ℓ t w = 2 w ^ 2` (`L = 4 > 1 = λ`, so `ℓ` is `4`-smooth rather than `1`-smooth), the two-step
Mirror-Prox update at `t = 0`, `x 0 = 1` gives `gSeq 0 = 4` and `zSeq 0 = -16`, yielding
`H_0(g_0) = 10 < 160 = H_0(z_0)` and refuting `H_t(z_t) ≤ H_t(g_t)` without `λ_{t+1} ≥ L_t`. -/
theorem counterexample_twoStep_smoothness_exceeds_lambda :
    let ψ : ℕ → ℝ → ℝ := fun _ w ↦ (1 / 2 : ℝ) * w ^ 2
    let ℓ : ℕ → ℝ → ℝ := fun _ w ↦ 2 * w ^ 2
    let x : ℕ → ℝ := fun _ ↦ 1
    let gSeq : ℕ → ℝ := fun _ ↦ 4
    let zSeq : ℕ → ℝ := fun _ ↦ -16
    LowerSemicontinuous (ψ 0) ∧
      TauCeti.IsStronglyConvexWrt Set.univ norm 1 (ψ 0) ∧
      LowerSemicontinuous (ℓ 0) ∧
      ConvexOn ℝ Set.univ (ℓ 0) ∧
      TauCeti.IsSmoothWrt Set.univ norm 4 (ℓ 0) ∧
      ¬ TauCeti.IsSmoothWrt Set.univ norm 1 (ℓ 0) ∧
      gSeq 0 ∈ TauCeti.subdifferential (innerₗ ℝ) (fun w ↦ (ℓ 0 w : EReal)) (x 0) ∧
      IsTwoStepHUpdate ψ Set.univ ℓ zSeq gSeq 0 ∧
      IsTwoStepHPrimeUpdate ψ Set.univ ℓ zSeq gSeq 0 ∧
      giftrlH ψ Set.univ ℓ zSeq 0 (gSeq 0) < giftrlH ψ Set.univ ℓ zSeq 0 (zSeq 0) ∧
      giftrlHPrime ψ Set.univ ℓ zSeq 0 (gSeq 0) < giftrlHPrime ψ Set.univ ℓ zSeq 0 (zSeq 0) ∧
      ¬ (giftrlH ψ Set.univ ℓ zSeq 0 (zSeq 0) ≤ giftrlH ψ Set.univ ℓ zSeq 0 (gSeq 0)) := by
  intro ψ ℓ x gSeq zSeq
  have hψ_sc : TauCeti.IsStronglyConvexWrt (Set.univ : Set ℝ) norm 1 (ψ 0) := by
    simpa [ψ, Real.norm_eq_abs] using
      isStronglyConvexWrt_mul_sq (c := 1 / 2) (a := 1) (by norm_num)
  have hℓ_sm4 : TauCeti.IsSmoothWrt (Set.univ : Set ℝ) norm 4 (ℓ 0) := by
    simpa [ℓ, Real.norm_eq_abs] using
      isSmoothWrt_mul_sq (c := 2) (b := 1) (L := 4) (by norm_num)
  have hℓ_not_sm1 : ¬ TauCeti.IsSmoothWrt (Set.univ : Set ℝ) norm 1 (ℓ 0) := by
    intro hsm
    have hb := hsm.bregmanDivergence_le (Set.mem_univ (1 : ℝ)) (Set.mem_univ (0 : ℝ))
    dsimp only [ℓ] at hb
    rw [bregmanDivergence_mul_sq, Real.norm_eq_abs] at hb
    norm_num at hb
  have hz_h : IsTwoStepHUpdate ψ Set.univ ℓ zSeq gSeq 0 := by
    rw [isTwoStepHUpdate_iff, twoStepFakeNext_mul_sq zSeq (by norm_num)]
    exact mem_subdifferential_mul_sq (by norm_num) (by norm_num)
  have hg : gSeq 0 ∈ TauCeti.subdifferential (innerₗ ℝ) (fun w ↦ (ℓ 0 w : EReal)) (x 0) :=
    mem_subdifferential_mul_sq (by norm_num) (by norm_num)
  have hlt : giftrlH ψ Set.univ ℓ zSeq 0 (gSeq 0) < giftrlH ψ Set.univ ℓ zSeq 0 (zSeq 0) := by
    rw [giftrlH_def, giftrlH_def]
    dsimp only [ψ, ℓ]
    rw [restrictedConj_mul_sq_univ (by norm_num), lossConj_mul_sq (by norm_num),
      giftrlTheta_zero]
    dsimp only [zSeq, gSeq]; norm_num
  refine ⟨(by fun_prop : Continuous (ψ 0)).lowerSemicontinuous, hψ_sc,
    (by fun_prop : Continuous (ℓ 0)).lowerSemicontinuous, convexOn_mul_sq (by norm_num),
    hℓ_sm4, hℓ_not_sm1, hg, hz_h, hz_h, hlt, hlt, not_le.2 hlt⟩

end ConcreteWitness

end Papers.arxiv_2306_00201
end
