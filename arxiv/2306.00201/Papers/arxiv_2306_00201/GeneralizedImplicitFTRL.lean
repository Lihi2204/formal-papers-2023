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

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.Convex.NormedConvexDuality
public import PaperLib.Optimization.MonotoneOperator.Yosida

/-!
# Generalized Implicit Follow-The-Regularized-Leader

Core definitions and worst-case regret guarantees for the Generalized Implicit
Follow-The-Regularized-Leader (FTRL) framework on a real inner product space `E`, formalizing
Section 1 and Section 3 (Theorem 3.1) of Keyi Chen and Francesco Orabona,
*Generalized Implicit Follow-The-Regularized-Leader* (`arXiv:2306.00201v1`). Proximal update
equivalences from Subsection 3.1 (`mainresult.tex:137-206`) live in
`Papers.«arxiv-2306.00201».ProximalEquivalence`.

Rounds are 0-indexed (`t = 0, ..., T - 1`), corresponding to rounds `1, ..., T` in the paper, with
initial dual accumulator `giftrlTheta z 0 = 0` and update
`giftrlTheta z (t + 1) = giftrlTheta z t - z t`.

## Main declarations

- **Online regret & surrogate loss bounds**:
  - `Papers.«arxiv-2306.00201».onlineRegret`: cumulative regret against a fixed comparator `u`, with
    `onlineRegret_def`, `onlineRegret_eq_sum_sub`, `onlineRegret_zero`, `onlineRegret_succ`,
    `onlineRegret_self`, and `onlineRegret_add_const`.
  - `Papers.«arxiv-2306.00201».subgradient_loss_sub_le`,
    `Papers.«arxiv-2306.00201».fenchel_young_loss_sub_le`,
    `Papers.«arxiv-2306.00201».fenchel_young_loss_sub_eq_subgradient`: linear subgradient bound and
    Fenchel–Young surrogate loss bound.
- **Generalized implicit FTRL objectives & conjugates**:
  - `Papers.«arxiv-2306.00201».restrictToSet`, `Papers.«arxiv-2306.00201».restrictedConj`,
    `Papers.«arxiv-2306.00201».lossConj`: indicator-restricted regularizer `\psi + i_V` built from
    `MonotoneOperator.indicatorEReal`, and real representatives of Fenchel conjugates `\psi^\star_V`
    and `\ell^\star` (with `fenchelConjugate_loss_ne_top_of_mem_subdifferential` ensuring finite
    conjugate values at subgradients).
  - `Papers.«arxiv-2306.00201».giftrlTheta`, `Papers.«arxiv-2306.00201».giftrlObj`,
    `Papers.«arxiv-2306.00201».giftrlHEReal`, `Papers.«arxiv-2306.00201».giftrlHPrimeEReal`,
    `Papers.«arxiv-2306.00201».giftrlH`, `Papers.«arxiv-2306.00201».giftrlHPrime`,
    `Papers.«arxiv-2306.00201».giftrlDelta`, `Papers.«arxiv-2306.00201».giftrlDeltaPrime`: dual
    accumulator, FTRL objective, extended-real and real surrogate dual objectives `H_t` and `H'_t`,
    and single-round improvements `\delta_t` and `\delta'_t`.
- **General regret theorem & non-vacuity witness**:
  - `Papers.«arxiv-2306.00201».giftrl_linear_loss_equality`: FTRL equality on linear losses.
  - `Papers.«arxiv-2306.00201».giftrl_step_diff_eq_H`,
    `Papers.«arxiv-2306.00201».giftrl_step_diff_le_HPrime`: single-round decompositions.
  - `Papers.«arxiv-2306.00201».giftrl_regret_le_of_H`,
    `Papers.«arxiv-2306.00201».giftrl_regret_le_of_H_feasible`,
    `Papers.«arxiv-2306.00201».giftrl_regret_le_of_HPrime`,
    `Papers.«arxiv-2306.00201».giftrl_regret_le_of_HPrime_feasible`,
    `Papers.«arxiv-2306.00201».giftrl_main_concrete_witness`: general regret bounds with `H_t` and
    time-nondecreasing-regularizer `H'_t`, plus an unconditional 1D quadratic witness with strict
    surrogate improvement `0 < giftrlDelta`.

## Source correspondence

Read against `arXiv:2306.00201v1`:
- `intro.tex` (Section 1): `onlineRegret`, `onlineRegret_eq_sum_sub`,
  `onlineRegret_add_const` (additive-constant invariance also noted in `aprox.tex`).
- `mainresult.tex` (Section 3):
  - Eq. `(1)` (`mainresult.tex:7-10`): `subgradient_loss_sub_le`, `fenchel_young_loss_sub_le`,
    `fenchel_young_loss_sub_eq_subgradient`.
  - Eqs. `(2)`–`(3)` and Algorithm 1 (`mainresult.tex:22-54`): `restrictToSet`, `restrictedConj`,
    `lossConj`, `giftrlTheta`, `giftrlObj`, `giftrlHEReal`, `giftrlHPrimeEReal`, `giftrlH`,
    `giftrlHPrime`, `giftrlDelta`, `giftrlDeltaPrime`.
  - Theorem 3.1 (`mainresult.tex:61-83`): `giftrl_linear_loss_equality`, `giftrl_step_diff_eq_H`,
    `giftrl_step_diff_le_HPrime`, `giftrl_regret_le_of_H`, `giftrl_regret_le_of_H_feasible`,
    `giftrl_regret_le_of_HPrime`, `giftrl_regret_le_of_HPrime_feasible`,
    `giftrl_main_concrete_witness`.

## Source correspondence notes

In `arXiv:2306.00201v1` (`arXiv:2306.00201`, see `Papers/arxiv-2306.00201/README.md`
`## Formalization Notes`):
- `mainresult.tex`, Eq. `(3)` (`mainresult.tex:28-31`): the definition of $H'_t(\bz)$ writes
  $\psi^\star_{t,V}(\btheta_t - \bz_t)$ instead of $\psi^\star_{t,V}(\btheta_t - \bz)$ (which is
  the intended function of $\bz$ used in the proof and in Subsection 3.1).
- `mainresult.tex`, second bullet of Theorem 3.1 (`mainresult.tex:74-82`): the displayed sum writes
  $-\delta_t$ instead of $-\delta'_t = H'_t(\bz_t) - H'_t(\bg_t)$, and the quantifier
  "for any $\bu \in \R^d$" is omitted from the second bullet.
- `mainresult.tex`, Theorem 3.1 (`mainresult.tex:61-83`): both bullets quantify over all
  $\bz_t \in \R^d$, whereas evaluating real-valued conjugates $\ell_t^\star(\bz_t)$ and
  $\psi_{t,V}^\star(\btheta_t - \bz_t)$ requires those conjugate values not to be $+\infty$ (made
  explicit here via `≠ ⊤` hypotheses on the extended-real conjugates; necessity witnessed by
  `counterexample_thm31_H_unbounded_lossConj` and
  `counterexample_thm31_HPrime_unbounded_psiConj`).
- Minor typographical slips in `mainresult.tex`: `intro.tex` Table 1 omits negation signs on
  $\sum \bz_j$ in $\psi^\star_{i+1,V}$; `mainresult.tex` line 19 omits `\partial` in
  $\bz_t \in \ell_t(\bx_{t+1})$; line 34 omits subscript $t$ on $H$ and $H'$; and lines 90–91
  misplace the `+` sign between the sum and $\psi_{T+1}(\bu)$.
-/

public section
noncomputable section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Gradient

namespace Papers.arxiv_2306_00201

/-! ### Online regret and restricted conjugates -/

section OnlineRegret

variable {E : Type*}

/-- Cumulative online regret over `T` rounds (`0` through `T - 1`) for loss sequence `ℓ`,
algorithm iterates `x`, and comparator `u`. -/
@[expose, nolint defsWithUnderscore]
def onlineRegret (T : ℕ) (ℓ : ℕ → E → ℝ) (x : ℕ → E) (u : E) : ℝ :=
  ∑ t ∈ Finset.range T, ℓ t (x t) - ∑ t ∈ Finset.range T, ℓ t u

/-- Defining formula of `Papers.«arxiv-2306.00201».onlineRegret`. -/
theorem onlineRegret_def (T : ℕ) (ℓ : ℕ → E → ℝ) (x : ℕ → E) (u : E) :
    onlineRegret T ℓ x u =
      ∑ t ∈ Finset.range T, ℓ t (x t) - ∑ t ∈ Finset.range T, ℓ t u :=
  rfl

/-- Regret expressed as a single sum of per-round differences `ℓ t (x t) - ℓ t u`. -/
theorem onlineRegret_eq_sum_sub (T : ℕ) (ℓ : ℕ → E → ℝ) (x : ℕ → E) (u : E) :
    onlineRegret T ℓ x u = ∑ t ∈ Finset.range T, (ℓ t (x t) - ℓ t u) := by
  rw [onlineRegret_def, Finset.sum_sub_distrib]

/-- Zero-horizon online regret vanishes. -/
@[simp, grind =]
theorem onlineRegret_zero (ℓ : ℕ → E → ℝ) (x : ℕ → E) (u : E) :
    onlineRegret 0 ℓ x u = 0 := by
  simp [onlineRegret_def]

/-- One-step recurrence for online regret over `T + 1` rounds. -/
theorem onlineRegret_succ (T : ℕ) (ℓ : ℕ → E → ℝ) (x : ℕ → E) (u : E) :
    onlineRegret (T + 1) ℓ x u = onlineRegret T ℓ x u + (ℓ T (x T) - ℓ T u) := by
  rw [onlineRegret_eq_sum_sub, Finset.sum_range_succ, ← onlineRegret_eq_sum_sub]

/-- Regret of the constant sequence `fun _ ↦ u` against comparator `u` is zero. -/
@[simp, grind =]
theorem onlineRegret_self (T : ℕ) (ℓ : ℕ → E → ℝ) (u : E) :
    onlineRegret T ℓ (fun _ ↦ u) u = 0 := by
  simp [onlineRegret_def]

/-- Adding a round-dependent constant `c t` to every loss function leaves regret unchanged. -/
theorem onlineRegret_add_const (T : ℕ) (ℓ : ℕ → E → ℝ) (c : ℕ → ℝ) (x : ℕ → E) (u : E) :
    onlineRegret T (fun t w ↦ ℓ t w + c t) x u = onlineRegret T ℓ x u := by
  simp [onlineRegret_eq_sum_sub]

/-- Extended-real restriction `ψ + i_V` of a real-valued regularizer `ψ` to `V`, defined via
`MonotoneOperator.indicatorEReal V`. -/
@[expose, nolint defsWithUnderscore]
def restrictToSet (ψ : E → ℝ) (V : Set E) (x : E) : EReal :=
  (ψ x : EReal) + MonotoneOperator.indicatorEReal V x

/-- Function-level unfolding of `Papers.«arxiv-2306.00201».restrictToSet` in terms of
`MonotoneOperator.indicatorEReal`. -/
theorem restrictToSet_eq_coe_add_indicatorEReal (ψ : E → ℝ) (V : Set E) :
    restrictToSet ψ V = fun x ↦ (ψ x : EReal) + MonotoneOperator.indicatorEReal V x :=
  rfl

/-- Defining formula of `Papers.«arxiv-2306.00201».restrictToSet` with an explicit decidable
membership predicate. -/
theorem restrictToSet_def (ψ : E → ℝ) (V : Set E) [DecidablePred (· ∈ V)] (x : E) :
    restrictToSet ψ V x = if x ∈ V then (ψ x : EReal) else ⊤ := by
  by_cases hx : x ∈ V <;>
    simp [restrictToSet, MonotoneOperator.indicatorEReal_of_mem,
      MonotoneOperator.indicatorEReal_of_notMem, hx]

/-- Value of `Papers.«arxiv-2306.00201».restrictToSet` at a point `x ∈ V`. -/
@[simp, grind =]
theorem restrictToSet_of_mem (ψ : E → ℝ) {V : Set E} {x : E} (hx : x ∈ V) :
    restrictToSet ψ V x = (ψ x : EReal) := by
  classical simp [restrictToSet_def, hx]

/-- Value of `Papers.«arxiv-2306.00201».restrictToSet` outside `V`. -/
@[simp, grind =]
theorem restrictToSet_of_notMem (ψ : E → ℝ) {V : Set E} {x : E} (hx : x ∉ V) :
    restrictToSet ψ V x = ⊤ := by
  classical simp [restrictToSet_def, hx]

/-- `Papers.«arxiv-2306.00201».restrictToSet` never takes the value `⊥`. -/
@[simp]
theorem restrictToSet_ne_bot (ψ : E → ℝ) (V : Set E) (x : E) :
    restrictToSet ψ V x ≠ ⊥ := by
  by_cases hx : x ∈ V
  · simp [restrictToSet_of_mem, hx]
  · simp [restrictToSet_of_notMem, hx]

end OnlineRegret

section Conjugates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Real representative `(ψ_V^\star θ).toReal` of the Fenchel conjugate of `ψ` restricted to `V`
with respect to the inner product pairing on `E`. -/
@[expose, nolint defsWithUnderscore]
def restrictedConj (ψ : E → ℝ) (V : Set E) (θ : E) : ℝ :=
  (TauCeti.fenchelConjugate (innerₗ E) (restrictToSet ψ V) θ).toReal

/-- Defining formula of `Papers.«arxiv-2306.00201».restrictedConj`. -/
theorem restrictedConj_def (ψ : E → ℝ) (V : Set E) (θ : E) :
    restrictedConj ψ V θ = (TauCeti.fenchelConjugate (innerₗ E) (restrictToSet ψ V) θ).toReal :=
  rfl

/-- `simp`-normal unfolding of `Papers.«arxiv-2306.00201».restrictedConj`. -/
@[simp, grind =]
theorem restrictedConj_apply (ψ : E → ℝ) (V : Set E) (θ : E) :
    restrictedConj ψ V θ = (TauCeti.fenchelConjugate (innerₗ E) (restrictToSet ψ V) θ).toReal :=
  rfl

/-- Any point `x` minimizing `w ↦ ψ w - ⟪θ, w⟫_ℝ` on `V` yields an upper bound on the extended-real
restricted conjugate `ψ_V^\star(θ)`. -/
theorem fenchelConjugate_restrictToSet_le_of_isMinOn {ψ : E → ℝ} {V : Set E} {θ x : E}
    (hmin : IsMinOn (fun w ↦ ψ w - ⟪θ, w⟫_ℝ) V x) :
    TauCeti.fenchelConjugate (innerₗ E) (restrictToSet ψ V) θ ≤
      ((-(ψ x - ⟪θ, x⟫_ℝ) : ℝ) : EReal) := by
  refine TauCeti.fenchelConjugate_le (innerₗ E) fun w ↦ ?_
  by_cases hw : w ∈ V
  · rw [restrictToSet_of_mem ψ hw, innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    rw [real_inner_comm θ w]
    have hw' : ψ x - ⟪θ, x⟫_ℝ ≤ ψ w - ⟪θ, w⟫_ℝ := hmin hw
    linarith
  · simp [restrictToSet_of_notMem ψ hw]

/-- If `x ∈ V` minimizes `w ↦ ψ w - ⟪θ, w⟫_ℝ` on `V`, then the restricted Fenchel conjugate equals
`(-(ψ x - ⟪θ, x⟫_ℝ) : EReal)`. -/
theorem fenchelConjugate_restrictToSet_eq_neg_of_isMinOn {ψ : E → ℝ} {V : Set E} {θ x : E}
    (hx : x ∈ V) (hmin : IsMinOn (fun w ↦ ψ w - ⟪θ, w⟫_ℝ) V x) :
    TauCeti.fenchelConjugate (innerₗ E) (restrictToSet ψ V) θ =
      ((-(ψ x - ⟪θ, x⟫_ℝ) : ℝ) : EReal) := by
  refine le_antisymm (fenchelConjugate_restrictToSet_le_of_isMinOn hmin) ?_
  have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ E) (restrictToSet ψ V) x θ
  rw [restrictToSet_of_mem ψ hx, innerₗ_apply_apply, real_inner_comm θ x, ← EReal.coe_sub] at hsub
  simpa only [neg_sub] using hsub

/-- If `x ∈ V` minimizes `w ↦ ψ w - ⟪θ, w⟫_ℝ` on `V`, then the restricted Fenchel conjugate is not
`⊤`. -/
theorem fenchelConjugate_restrictToSet_ne_top_of_isMinOn {ψ : E → ℝ} {V : Set E} {θ x : E}
    (hx : x ∈ V) (hmin : IsMinOn (fun w ↦ ψ w - ⟪θ, w⟫_ℝ) V x) :
    TauCeti.fenchelConjugate (innerₗ E) (restrictToSet ψ V) θ ≠ ⊤ := by
  rw [fenchelConjugate_restrictToSet_eq_neg_of_isMinOn hx hmin]
  exact EReal.coe_ne_top _

/-- If `x ∈ V` minimizes `w ↦ ψ w - ⟪θ, w⟫_ℝ` on `V`, then
`restrictedConj ψ V θ = ⟪θ, x⟫_ℝ - ψ x`. -/
theorem restrictedConj_eq_of_isMinOn {ψ : E → ℝ} {V : Set E} {θ x : E}
    (hx : x ∈ V) (hmin : IsMinOn (fun w ↦ ψ w - ⟪θ, w⟫_ℝ) V x) :
    restrictedConj ψ V θ = ⟪θ, x⟫_ℝ - ψ x := by
  rw [restrictedConj_def, fenchelConjugate_restrictToSet_eq_neg_of_isMinOn hx hmin,
    EReal.toReal_coe]
  ring

/-- Pointwise order `ψ₁ ≤ ψ₂` on `V` reverses the extended-real restricted Fenchel conjugate. -/
theorem fenchelConjugate_restrictToSet_anti_on {ψ₁ ψ₂ : E → ℝ} {V : Set E}
    (hψ : ∀ x ∈ V, ψ₁ x ≤ ψ₂ x) (θ : E) :
    TauCeti.fenchelConjugate (innerₗ E) (restrictToSet ψ₂ V) θ ≤
      TauCeti.fenchelConjugate (innerₗ E) (restrictToSet ψ₁ V) θ := by
  refine TauCeti.fenchelConjugate_antitone (innerₗ E) (fun x ↦ ?_) θ
  by_cases hx : x ∈ V
  · rw [restrictToSet_of_mem ψ₁ hx, restrictToSet_of_mem ψ₂ hx, EReal.coe_le_coe_iff]
    exact hψ x hx
  · rw [restrictToSet_of_notMem ψ₁ hx, restrictToSet_of_notMem ψ₂ hx]

/-- Pointwise order `ψ₁ ≤ ψ₂` on `V` reverses `restrictedConj` whenever the larger conjugate
`ψ₁,V^\star(θ)` is not `⊤`. -/
theorem restrictedConj_anti_on {ψ₁ ψ₂ : E → ℝ} {V : Set E} {θ : E}
    (hψ : ∀ x ∈ V, ψ₁ x ≤ ψ₂ x)
    (hfin : TauCeti.fenchelConjugate (innerₗ E) (restrictToSet ψ₁ V) θ ≠ ⊤) :
    restrictedConj ψ₂ V θ ≤ restrictedConj ψ₁ V θ := by
  by_cases hV : V.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hV
    have hbot : TauCeti.fenchelConjugate (innerₗ E) (restrictToSet ψ₂ V) θ ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (innerₗ E)
        (by rw [restrictToSet_of_mem ψ₂ hx₀]; exact EReal.coe_ne_top _) θ
    exact EReal.toReal_le_toReal (fenchelConjugate_restrictToSet_anti_on hψ θ) hbot hfin
  · rw [Set.not_nonempty_iff_eq_empty] at hV
    subst hV
    have hbot₁ : TauCeti.fenchelConjugate (innerₗ E) (restrictToSet ψ₁ ∅) θ = ⊥ :=
      (TauCeti.fenchelConjugate_eq_bot_iff (innerₗ E)).2 fun x ↦
        restrictToSet_of_notMem ψ₁ (Set.notMem_empty x)
    have hbot₂ : TauCeti.fenchelConjugate (innerₗ E) (restrictToSet ψ₂ ∅) θ = ⊥ :=
      (TauCeti.fenchelConjugate_eq_bot_iff (innerₗ E)).2 fun x ↦
        restrictToSet_of_notMem ψ₂ (Set.notMem_empty x)
    rw [restrictedConj_def, restrictedConj_def, hbot₁, hbot₂]

/-- Real representative `(ℓ^\star z).toReal` of the Fenchel conjugate of a real-valued loss
`ℓ : E → ℝ`. -/
@[expose, nolint defsWithUnderscore]
def lossConj (ℓ : E → ℝ) (z : E) : ℝ :=
  (TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (ℓ x : EReal)) z).toReal

/-- Defining formula of `Papers.«arxiv-2306.00201».lossConj`. -/
theorem lossConj_def (ℓ : E → ℝ) (z : E) :
    lossConj ℓ z = (TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (ℓ x : EReal)) z).toReal :=
  rfl

/-- `simp`-normal unfolding of `Papers.«arxiv-2306.00201».lossConj`. -/
@[simp, grind =]
theorem lossConj_apply (ℓ : E → ℝ) (z : E) :
    lossConj ℓ z = (TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (ℓ x : EReal)) z).toReal :=
  rfl

/-- At a subgradient `g ∈ ∂ℓ(x)`, the Fenchel conjugate `ℓ^\star(g)` is not `⊤`. -/
theorem fenchelConjugate_loss_ne_top_of_mem_subdifferential {ℓ : E → ℝ} {x g : E}
    (hg : g ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ w : EReal)) x) :
    TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (ℓ w : EReal)) g ≠ ⊤ :=
  TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ E) hg

/-- Fenchel–Young equality at a subgradient `g ∈ ∂ℓ(x)`: `lossConj ℓ g = ⟪x, g⟫_ℝ - ℓ x`. -/
theorem lossConj_eq_inner_sub_of_mem_subdifferential {ℓ : E → ℝ} {x g : E}
    (hg : g ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ w : EReal)) x) :
    lossConj ℓ g = ⟪x, g⟫_ℝ - ℓ x := by
  have heq := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ E) hg
  rw [EReal.toReal_coe, innerₗ_apply_apply] at heq
  rw [lossConj_def]
  linarith

/-- Fenchel–Young inequality in real representatives: when `ℓ^\star(z) ≠ ⊤`,
`⟪z, u⟫_ℝ ≤ ℓ u + lossConj ℓ z`. -/
theorem inner_le_add_lossConj {ℓ : E → ℝ} {z : E}
    (hz : TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (ℓ w : EReal)) z ≠ ⊤) (u : E) :
    ⟪z, u⟫_ℝ ≤ ℓ u + lossConj ℓ z := by
  have h := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ E)
    (f := fun w ↦ (ℓ w : EReal)) (x := u) (y := z) (EReal.coe_ne_top _) hz
  rw [innerₗ_apply_apply, real_inner_comm, EReal.toReal_coe] at h
  simpa only [lossConj_def] using h

/-- Subgradient loss-difference upper bound: for `g ∈ ∂ℓ(x)` and any comparator `u`,
`ℓ x - ℓ u ≤ ⟪g, x - u⟫_ℝ`. -/
theorem subgradient_loss_sub_le {ℓ : E → ℝ} {x g : E}
    (hg : g ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ w : EReal)) x) (u : E) :
    ℓ x - ℓ u ≤ ⟪g, x - u⟫_ℝ := by
  have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ E) ℓ).1 hg u
  rw [innerₗ_apply_apply, real_inner_comm, ← neg_sub x u, inner_neg_right] at hsub
  linarith

/-- Fenchel–Young loss-difference upper bound: when `ℓ^\star(z) ≠ ⊤`,
`ℓ x - ℓ u ≤ ℓ x - ⟪z, u⟫_ℝ + lossConj ℓ z`. -/
theorem fenchel_young_loss_sub_le {ℓ : E → ℝ} {z : E}
    (hz : TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (ℓ w : EReal)) z ≠ ⊤) (x u : E) :
    ℓ x - ℓ u ≤ ℓ x - ⟪z, u⟫_ℝ + lossConj ℓ z := by
  linarith [inner_le_add_lossConj hz u]

/-- When `z = g ∈ ∂ℓ(x)`, the Fenchel–Young surrogate bound equals the subgradient bound
`⟪g, x - u⟫_ℝ`. -/
theorem fenchel_young_loss_sub_eq_subgradient {ℓ : E → ℝ} {x g : E}
    (hg : g ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ w : EReal)) x) (u : E) :
    ℓ x - ⟪g, u⟫_ℝ + lossConj ℓ g = ⟪g, x - u⟫_ℝ := by
  rw [lossConj_eq_inner_sub_of_mem_subdifferential hg, inner_sub_right, real_inner_comm x g]
  ring

end Conjugates

/-! ### Generalized Implicit FTRL definitions and regret theorem -/

section Accumulator

variable {E : Type*} [AddCommGroup E]

/-- Dual accumulator `θ_t = -∑_{i < t} z_i` in Generalized Implicit FTRL, with `θ_0 = 0` and
`θ_{t+1} = θ_t - z_t`. -/
@[expose, nolint defsWithUnderscore]
def giftrlTheta (z : ℕ → E) (t : ℕ) : E :=
  -∑ i ∈ Finset.range t, z i

/-- Defining formula of `Papers.«arxiv-2306.00201».giftrlTheta`. -/
theorem giftrlTheta_def (z : ℕ → E) (t : ℕ) :
    giftrlTheta z t = -∑ i ∈ Finset.range t, z i :=
  rfl

/-- Initial dual accumulator `giftrlTheta z 0 = 0`. -/
@[simp, grind =]
theorem giftrlTheta_zero (z : ℕ → E) : giftrlTheta z 0 = 0 := by
  simp [giftrlTheta_def]

/-- One-step recurrence `giftrlTheta z (t + 1) = giftrlTheta z t - z t`. -/
@[simp, grind =]
theorem giftrlTheta_succ (z : ℕ → E) (t : ℕ) :
    giftrlTheta z (t + 1) = giftrlTheta z t - z t := by
  rw [giftrlTheta_def, Finset.sum_range_succ, neg_add, sub_eq_add_neg, giftrlTheta_def]

end Accumulator

section MainTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cumulative FTRL objective `F_t(x) = ψ_t(x) + ∑_{i < t} ⟪z_i, x⟫_ℝ` at round `t`. -/
@[expose, nolint defsWithUnderscore]
def giftrlObj (ψ : ℕ → E → ℝ) (z : ℕ → E) (t : ℕ) (x : E) : ℝ :=
  ψ t x + ∑ i ∈ Finset.range t, ⟪z i, x⟫_ℝ

/-- Defining formula of `Papers.«arxiv-2306.00201».giftrlObj`. -/
theorem giftrlObj_def (ψ : ℕ → E → ℝ) (z : ℕ → E) (t : ℕ) (x : E) :
    giftrlObj ψ z t x = ψ t x + ∑ i ∈ Finset.range t, ⟪z i, x⟫_ℝ :=
  rfl

/-- At round `0`, `giftrlObj ψ z 0 x = ψ 0 x`. -/
@[simp, grind =]
theorem giftrlObj_zero (ψ : ℕ → E → ℝ) (z : ℕ → E) (x : E) :
    giftrlObj ψ z 0 x = ψ 0 x := by
  simp [giftrlObj_def]

/-- One-step expansion of `giftrlObj ψ z (t + 1) x`. -/
theorem giftrlObj_succ (ψ : ℕ → E → ℝ) (z : ℕ → E) (t : ℕ) (x : E) :
    giftrlObj ψ z (t + 1) x = ψ (t + 1) x + ∑ i ∈ Finset.range t, ⟪z i, x⟫_ℝ + ⟪z t, x⟫_ℝ := by
  rw [giftrlObj_def, Finset.sum_range_succ, add_assoc]

/-- Dual-accumulator expression `F_t(x) = ψ_t(x) - ⟪θ_t, x⟫_ℝ`. -/
theorem giftrlObj_eq_sub_inner_giftrlTheta (ψ : ℕ → E → ℝ) (z : ℕ → E) (t : ℕ) (x : E) :
    giftrlObj ψ z t x = ψ t x - ⟪giftrlTheta z t, x⟫_ℝ := by
  rw [giftrlObj_def, giftrlTheta_def, inner_neg_left, sum_inner, sub_neg_eq_add]

/-- When `x ∈ V` minimizes `giftrlObj ψ z t` on `V`, the extended-real restricted conjugate at
`giftrlTheta z t` equals `((-giftrlObj ψ z t x : ℝ) : EReal)`. -/
theorem fenchelConjugate_restrictToSet_giftrlTheta_eq {ψ : ℕ → E → ℝ} {V : Set E} {z : ℕ → E}
    {t : ℕ} {x : E} (hx : x ∈ V) (hmin : IsMinOn (giftrlObj ψ z t) V x) :
    TauCeti.fenchelConjugate (innerₗ E) (restrictToSet (ψ t) V) (giftrlTheta z t) =
      ((-giftrlObj ψ z t x : ℝ) : EReal) := by
  have hmin' : IsMinOn (fun w ↦ ψ t w - ⟪giftrlTheta z t, w⟫_ℝ) V x := by
    intro w hw
    simpa only [giftrlObj_eq_sub_inner_giftrlTheta] using hmin hw
  rw [fenchelConjugate_restrictToSet_eq_neg_of_isMinOn hx hmin', giftrlObj_eq_sub_inner_giftrlTheta]

/-- When `x ∈ V` minimizes `giftrlObj ψ z t` on `V`, the restricted conjugate at `giftrlTheta z t`
is not `⊤`. -/
theorem fenchelConjugate_restrictToSet_giftrlTheta_ne_top {ψ : ℕ → E → ℝ} {V : Set E}
    {z : ℕ → E} {t : ℕ} {x : E} (hx : x ∈ V) (hmin : IsMinOn (giftrlObj ψ z t) V x) :
    TauCeti.fenchelConjugate (innerₗ E) (restrictToSet (ψ t) V) (giftrlTheta z t) ≠ ⊤ := by
  rw [fenchelConjugate_restrictToSet_giftrlTheta_eq hx hmin]
  exact EReal.coe_ne_top _

/-- When `x ∈ V` minimizes `giftrlObj ψ z t` on `V`,
`restrictedConj (ψ t) V (giftrlTheta z t) = -giftrlObj ψ z t x`. -/
theorem restrictedConj_giftrlTheta_eq_neg_giftrlObj {ψ : ℕ → E → ℝ} {V : Set E} {z : ℕ → E}
    {t : ℕ} {x : E} (hx : x ∈ V) (hmin : IsMinOn (giftrlObj ψ z t) V x) :
    restrictedConj (ψ t) V (giftrlTheta z t) = -giftrlObj ψ z t x := by
  rw [restrictedConj_def, fenchelConjugate_restrictToSet_giftrlTheta_eq hx hmin, EReal.toReal_coe]

/-- Extended-real surrogate dual objective
`H_t(z) = ψ_{t+1,V}^\star(θ_t - z) + ℓ_t^\star(z)` (Eq. `(2)`). -/
@[expose, nolint defsWithUnderscore]
def giftrlHEReal (ψ : ℕ → E → ℝ) (V : Set E) (ℓ : ℕ → E → ℝ) (zSeq : ℕ → E) (t : ℕ)
    (z : E) : EReal :=
  TauCeti.fenchelConjugate (innerₗ E) (restrictToSet (ψ (t + 1)) V) (giftrlTheta zSeq t - z) +
    TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (ℓ t w : EReal)) z

/-- Defining formula of `Papers.«arxiv-2306.00201».giftrlHEReal`. -/
theorem giftrlHEReal_def (ψ : ℕ → E → ℝ) (V : Set E) (ℓ : ℕ → E → ℝ) (zSeq : ℕ → E) (t : ℕ)
    (z : E) :
    giftrlHEReal ψ V ℓ zSeq t z =
      TauCeti.fenchelConjugate (innerₗ E) (restrictToSet (ψ (t + 1)) V) (giftrlTheta zSeq t - z) +
        TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (ℓ t w : EReal)) z :=
  rfl

/-- `simp`-normal unfolding of `Papers.«arxiv-2306.00201».giftrlHEReal`. -/
@[simp, grind =]
theorem giftrlHEReal_apply (ψ : ℕ → E → ℝ) (V : Set E) (ℓ : ℕ → E → ℝ) (zSeq : ℕ → E) (t : ℕ)
    (z : E) :
    giftrlHEReal ψ V ℓ zSeq t z =
      TauCeti.fenchelConjugate (innerₗ E) (restrictToSet (ψ (t + 1)) V) (giftrlTheta zSeq t - z) +
        TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (ℓ t w : EReal)) z :=
  rfl

/-- Extended-real surrogate dual objective
`H'_t(z) = ψ_{t,V}^\star(θ_t - z) + ℓ_t^\star(z)` (Eq. `(3)`). -/
@[expose, nolint defsWithUnderscore]
def giftrlHPrimeEReal (ψ : ℕ → E → ℝ) (V : Set E) (ℓ : ℕ → E → ℝ) (zSeq : ℕ → E) (t : ℕ)
    (z : E) : EReal :=
  TauCeti.fenchelConjugate (innerₗ E) (restrictToSet (ψ t) V) (giftrlTheta zSeq t - z) +
    TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (ℓ t w : EReal)) z

/-- Defining formula of `Papers.«arxiv-2306.00201».giftrlHPrimeEReal`. -/
theorem giftrlHPrimeEReal_def (ψ : ℕ → E → ℝ) (V : Set E) (ℓ : ℕ → E → ℝ) (zSeq : ℕ → E) (t : ℕ)
    (z : E) :
    giftrlHPrimeEReal ψ V ℓ zSeq t z =
      TauCeti.fenchelConjugate (innerₗ E) (restrictToSet (ψ t) V) (giftrlTheta zSeq t - z) +
        TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (ℓ t w : EReal)) z :=
  rfl

/-- `simp`-normal unfolding of `Papers.«arxiv-2306.00201».giftrlHPrimeEReal`. -/
@[simp, grind =]
theorem giftrlHPrimeEReal_apply (ψ : ℕ → E → ℝ) (V : Set E) (ℓ : ℕ → E → ℝ) (zSeq : ℕ → E) (t : ℕ)
    (z : E) :
    giftrlHPrimeEReal ψ V ℓ zSeq t z =
      TauCeti.fenchelConjugate (innerₗ E) (restrictToSet (ψ t) V) (giftrlTheta zSeq t - z) +
        TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (ℓ t w : EReal)) z :=
  rfl

/-- Real representative of the surrogate dual objective
`H_t(z) = ψ_{t+1,V}^\star(θ_t - z) + ℓ_t^\star(z)`. -/
@[expose, nolint defsWithUnderscore]
def giftrlH (ψ : ℕ → E → ℝ) (V : Set E) (ℓ : ℕ → E → ℝ) (zSeq : ℕ → E) (t : ℕ) (z : E) :
    ℝ :=
  restrictedConj (ψ (t + 1)) V (giftrlTheta zSeq t - z) + lossConj (ℓ t) z

/-- Defining formula of `Papers.«arxiv-2306.00201».giftrlH`. -/
theorem giftrlH_def (ψ : ℕ → E → ℝ) (V : Set E) (ℓ : ℕ → E → ℝ) (zSeq : ℕ → E) (t : ℕ)
    (z : E) :
    giftrlH ψ V ℓ zSeq t z =
      restrictedConj (ψ (t + 1)) V (giftrlTheta zSeq t - z) + lossConj (ℓ t) z :=
  rfl

/-- `simp`-normal unfolding of `Papers.«arxiv-2306.00201».giftrlH`. -/
@[simp, grind =]
theorem giftrlH_apply (ψ : ℕ → E → ℝ) (V : Set E) (ℓ : ℕ → E → ℝ) (zSeq : ℕ → E) (t : ℕ)
    (z : E) :
    giftrlH ψ V ℓ zSeq t z =
      restrictedConj (ψ (t + 1)) V (giftrlTheta zSeq t - z) + lossConj (ℓ t) z :=
  rfl

/-- Real representative of the surrogate dual objective
`H'_t(z) = ψ_{t,V}^\star(θ_t - z) + ℓ_t^\star(z)`. -/
@[expose, nolint defsWithUnderscore]
def giftrlHPrime (ψ : ℕ → E → ℝ) (V : Set E) (ℓ : ℕ → E → ℝ) (zSeq : ℕ → E) (t : ℕ)
    (z : E) : ℝ :=
  restrictedConj (ψ t) V (giftrlTheta zSeq t - z) + lossConj (ℓ t) z

/-- Defining formula of `Papers.«arxiv-2306.00201».giftrlHPrime`. -/
theorem giftrlHPrime_def (ψ : ℕ → E → ℝ) (V : Set E) (ℓ : ℕ → E → ℝ) (zSeq : ℕ → E) (t : ℕ)
    (z : E) :
    giftrlHPrime ψ V ℓ zSeq t z =
      restrictedConj (ψ t) V (giftrlTheta zSeq t - z) + lossConj (ℓ t) z :=
  rfl

/-- `simp`-normal unfolding of `Papers.«arxiv-2306.00201».giftrlHPrime`. -/
@[simp, grind =]
theorem giftrlHPrime_apply (ψ : ℕ → E → ℝ) (V : Set E) (ℓ : ℕ → E → ℝ) (zSeq : ℕ → E) (t : ℕ)
    (z : E) :
    giftrlHPrime ψ V ℓ zSeq t z =
      restrictedConj (ψ t) V (giftrlTheta zSeq t - z) + lossConj (ℓ t) z :=
  rfl

/-- When `V` is nonempty and both conjugate terms are finite (`≠ ⊤`), `giftrlHEReal` coerces from
its real representative `giftrlH`. -/
theorem giftrlHEReal_eq_coe_giftrlH {ψ : ℕ → E → ℝ} {V : Set E} {ℓ : ℕ → E → ℝ}
    {zSeq : ℕ → E} {t : ℕ} {z : E} (hV : V.Nonempty)
    (hψ_fin :
      TauCeti.fenchelConjugate (innerₗ E) (restrictToSet (ψ (t + 1)) V)
        (giftrlTheta zSeq t - z) ≠ ⊤)
    (hℓ_fin : TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (ℓ t w : EReal)) z ≠ ⊤) :
    giftrlHEReal ψ V ℓ zSeq t z = (giftrlH ψ V ℓ zSeq t z : EReal) := by
  obtain ⟨x₀, hx₀⟩ := hV
  have hψ_bot :
      TauCeti.fenchelConjugate (innerₗ E) (restrictToSet (ψ (t + 1)) V)
        (giftrlTheta zSeq t - z) ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ E)
      (by rw [restrictToSet_of_mem _ hx₀]; exact EReal.coe_ne_top _) _
  have hℓ_bot : TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (ℓ t w : EReal)) z ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ E) (x := 0) (EReal.coe_ne_top _) z
  rw [giftrlHEReal_def, giftrlH_def, restrictedConj_def, lossConj_def, EReal.coe_add,
    EReal.coe_toReal hψ_fin hψ_bot, EReal.coe_toReal hℓ_fin hℓ_bot]

/-- When `V` is nonempty and both conjugate terms are finite (`≠ ⊤`), `giftrlHPrimeEReal` coerces
from its real representative `giftrlHPrime`. -/
theorem giftrlHPrimeEReal_eq_coe_giftrlHPrime {ψ : ℕ → E → ℝ} {V : Set E} {ℓ : ℕ → E → ℝ}
    {zSeq : ℕ → E} {t : ℕ} {z : E} (hV : V.Nonempty)
    (hψ_fin :
      TauCeti.fenchelConjugate (innerₗ E) (restrictToSet (ψ t) V)
        (giftrlTheta zSeq t - z) ≠ ⊤)
    (hℓ_fin : TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (ℓ t w : EReal)) z ≠ ⊤) :
    giftrlHPrimeEReal ψ V ℓ zSeq t z = (giftrlHPrime ψ V ℓ zSeq t z : EReal) := by
  obtain ⟨x₀, hx₀⟩ := hV
  have hψ_bot :
      TauCeti.fenchelConjugate (innerₗ E) (restrictToSet (ψ t) V)
        (giftrlTheta zSeq t - z) ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ E)
      (by rw [restrictToSet_of_mem _ hx₀]; exact EReal.coe_ne_top _) _
  have hℓ_bot : TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (ℓ t w : EReal)) z ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ E) (x := 0) (EReal.coe_ne_top _) z
  rw [giftrlHPrimeEReal_def, giftrlHPrime_def, restrictedConj_def, lossConj_def, EReal.coe_add,
    EReal.coe_toReal hψ_fin hψ_bot, EReal.coe_toReal hℓ_fin hℓ_bot]

/-- Single-round surrogate improvement `δ_t = H_t(g_t) - H_t(z_t)`. -/
@[expose, nolint defsWithUnderscore]
def giftrlDelta (ψ : ℕ → E → ℝ) (V : Set E) (ℓ : ℕ → E → ℝ) (zSeq gSeq : ℕ → E)
    (t : ℕ) : ℝ :=
  giftrlH ψ V ℓ zSeq t (gSeq t) - giftrlH ψ V ℓ zSeq t (zSeq t)

/-- Defining formula of `Papers.«arxiv-2306.00201».giftrlDelta`. -/
theorem giftrlDelta_def (ψ : ℕ → E → ℝ) (V : Set E) (ℓ : ℕ → E → ℝ) (zSeq gSeq : ℕ → E)
    (t : ℕ) :
    giftrlDelta ψ V ℓ zSeq gSeq t =
      giftrlH ψ V ℓ zSeq t (gSeq t) - giftrlH ψ V ℓ zSeq t (zSeq t) :=
  rfl

/-- When `zSeq t = gSeq t`, the single-round improvement `giftrlDelta` vanishes. -/
@[simp]
theorem giftrlDelta_eq_zero_of_eq (ψ : ℕ → E → ℝ) (V : Set E) (ℓ : ℕ → E → ℝ)
    (zSeq gSeq : ℕ → E) {t : ℕ} (h : zSeq t = gSeq t) :
    giftrlDelta ψ V ℓ zSeq gSeq t = 0 := by
  simp [giftrlDelta_def, h]

/-- Single-round surrogate improvement `δ'_t = H'_t(g_t) - H'_t(z_t)`. -/
@[expose, nolint defsWithUnderscore]
def giftrlDeltaPrime (ψ : ℕ → E → ℝ) (V : Set E) (ℓ : ℕ → E → ℝ) (zSeq gSeq : ℕ → E)
    (t : ℕ) : ℝ :=
  giftrlHPrime ψ V ℓ zSeq t (gSeq t) - giftrlHPrime ψ V ℓ zSeq t (zSeq t)

/-- Defining formula of `Papers.«arxiv-2306.00201».giftrlDeltaPrime`. -/
theorem giftrlDeltaPrime_def (ψ : ℕ → E → ℝ) (V : Set E) (ℓ : ℕ → E → ℝ) (zSeq gSeq : ℕ → E)
    (t : ℕ) :
    giftrlDeltaPrime ψ V ℓ zSeq gSeq t =
      giftrlHPrime ψ V ℓ zSeq t (gSeq t) - giftrlHPrime ψ V ℓ zSeq t (zSeq t) :=
  rfl

/-- When `zSeq t = gSeq t`, the single-round improvement `giftrlDeltaPrime` vanishes. -/
@[simp]
theorem giftrlDeltaPrime_eq_zero_of_eq (ψ : ℕ → E → ℝ) (V : Set E) (ℓ : ℕ → E → ℝ)
    (zSeq gSeq : ℕ → E) {t : ℕ} (h : zSeq t = gSeq t) :
    giftrlDeltaPrime ψ V ℓ zSeq gSeq t = 0 := by
  simp [giftrlDeltaPrime_def, h]

/-- FTRL equality on linear losses: telescopes `-∑_{t < T} ⟪z_t, u⟫_ℝ` into per-round objective
differences plus boundary terms `ψ_T(u) - ψ_0(x_0) + F_T(x_T) - F_T(u)`. -/
theorem giftrl_linear_loss_equality (ψ : ℕ → E → ℝ) (z x : ℕ → E) (T : ℕ) (u : E) :
    -∑ t ∈ Finset.range T, ⟪z t, u⟫_ℝ =
      ∑ t ∈ Finset.range T, (giftrlObj ψ z t (x t) - giftrlObj ψ z (t + 1) (x (t + 1))) +
        ψ T u - ψ 0 (x 0) + giftrlObj ψ z T (x T) - giftrlObj ψ z T u := by
  have htel :
      ∑ t ∈ Finset.range T, (giftrlObj ψ z t (x t) - giftrlObj ψ z (t + 1) (x (t + 1))) =
        giftrlObj ψ z 0 (x 0) - giftrlObj ψ z T (x T) :=
    Finset.sum_range_sub' (fun t ↦ giftrlObj ψ z t (x t)) T
  rw [htel, giftrlObj_zero, giftrlObj_def, giftrlObj_def]
  ring

/-- Single-round step identity expressing `F_t(x_t) - F_{t+1}(x_{t+1}) + ℓ_t^\star(z_t)` in terms
of `H_t(z_t) - ψ_{t,V}^\star(θ_t)`. -/
theorem giftrl_step_diff_eq_H {ψ : ℕ → E → ℝ} {V : Set E} {ℓ : ℕ → E → ℝ} {z x : ℕ → E}
    {t : ℕ} (hx_cur : x t ∈ V) (hmin_cur : IsMinOn (giftrlObj ψ z t) V (x t))
    (hx_next : x (t + 1) ∈ V) (hmin_next : IsMinOn (giftrlObj ψ z (t + 1)) V (x (t + 1))) :
    giftrlObj ψ z t (x t) - giftrlObj ψ z (t + 1) (x (t + 1)) + lossConj (ℓ t) (z t) =
      giftrlH ψ V ℓ z t (z t) - restrictedConj (ψ t) V (giftrlTheta z t) := by
  have hcur := restrictedConj_giftrlTheta_eq_neg_giftrlObj hx_cur hmin_cur
  have hnext := restrictedConj_giftrlTheta_eq_neg_giftrlObj hx_next hmin_next
  rw [giftrlTheta_succ] at hnext
  rw [giftrlH_def]
  linarith

/-- Single-round step inequality upper bounding `F_t(x_t) - F_{t+1}(x_{t+1}) + ℓ_t^\star(z_t)` by
`H'_t(z_t) - ψ_{t,V}^\star(θ_t)` when `ψ_t ≤ ψ_{t+1}` on `V` and `ψ_{t,V}^\star(θ_{t+1}) ≠ ⊤`. -/
theorem giftrl_step_diff_le_HPrime {ψ : ℕ → E → ℝ} {V : Set E} {ℓ : ℕ → E → ℝ}
    {z x : ℕ → E} {t : ℕ} (hx_cur : x t ∈ V) (hmin_cur : IsMinOn (giftrlObj ψ z t) V (x t))
    (hx_next : x (t + 1) ∈ V) (hmin_next : IsMinOn (giftrlObj ψ z (t + 1)) V (x (t + 1)))
    (hψ_mono : ∀ w ∈ V, ψ t w ≤ ψ (t + 1) w)
    (hψ_fin :
      TauCeti.fenchelConjugate (innerₗ E) (restrictToSet (ψ t) V) (giftrlTheta z (t + 1)) ≠ ⊤) :
    giftrlObj ψ z t (x t) - giftrlObj ψ z (t + 1) (x (t + 1)) + lossConj (ℓ t) (z t) ≤
      giftrlHPrime ψ V ℓ z t (z t) - restrictedConj (ψ t) V (giftrlTheta z t) := by
  have hanti := restrictedConj_anti_on (θ := giftrlTheta z (t + 1)) hψ_mono hψ_fin
  rw [giftrlTheta_succ] at hanti
  have heq := giftrl_step_diff_eq_H (ℓ := ℓ) hx_cur hmin_cur hx_next hmin_next
  rw [giftrlH_def] at heq
  rw [giftrlHPrime_def]
  linarith

/-- General regret upper bound for Generalized Implicit FTRL in terms of `giftrlH` and the
per-round improvement `giftrlDelta`, valid for any comparator `u : E`. -/
theorem giftrl_regret_le_of_H {ψ : ℕ → E → ℝ} {V : Set E} {ℓ : ℕ → E → ℝ}
    {z g x : ℕ → E} {T : ℕ} (u : E)
    (hx_mem : ∀ t ≤ T, x t ∈ V) (hx_min : ∀ t ≤ T, IsMinOn (giftrlObj ψ z t) V (x t))
    (hg_mem : ∀ t < T, g t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x t))
    (hz_fin : ∀ t < T, TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (z t) ≠ ⊤) :
    onlineRegret T ℓ x u ≤
      ψ T u - ψ 0 (x 0) +
        (∑ t ∈ Finset.range T,
          (restrictedConj (ψ (t + 1)) V (giftrlTheta z t - g t) -
            restrictedConj (ψ t) V (giftrlTheta z t) + ⟪x t, g t⟫_ℝ -
            giftrlDelta ψ V ℓ z g t)) +
        giftrlObj ψ z T (x T) - giftrlObj ψ z T u := by
  have hfy : -∑ t ∈ Finset.range T, ℓ t u ≤
      -∑ t ∈ Finset.range T, ⟪z t, u⟫_ℝ + ∑ t ∈ Finset.range T, lossConj (ℓ t) (z t) := by
    have hle : ∑ t ∈ Finset.range T, ⟪z t, u⟫_ℝ ≤
        ∑ t ∈ Finset.range T, (ℓ t u + lossConj (ℓ t) (z t)) :=
      Finset.sum_le_sum fun t ht ↦ inner_le_add_lossConj (hz_fin t (Finset.mem_range.1 ht)) u
    rw [Finset.sum_add_distrib] at hle
    linarith
  have hterm : ∀ t ∈ Finset.range T,
      ℓ t (x t) +
          (giftrlObj ψ z t (x t) - giftrlObj ψ z (t + 1) (x (t + 1)) + lossConj (ℓ t) (z t)) =
        restrictedConj (ψ (t + 1)) V (giftrlTheta z t - g t) -
          restrictedConj (ψ t) V (giftrlTheta z t) + ⟪x t, g t⟫_ℝ -
          giftrlDelta ψ V ℓ z g t := by
    intro t ht
    have ht_lt : t < T := Finset.mem_range.1 ht
    have hstep := giftrl_step_diff_eq_H (ℓ := ℓ) (hx_mem t ht_lt.le) (hx_min t ht_lt.le)
      (hx_mem (t + 1) ht_lt) (hx_min (t + 1) ht_lt)
    have hsub := lossConj_eq_inner_sub_of_mem_subdifferential (hg_mem t ht_lt)
    rw [giftrlH_def] at hstep
    rw [giftrlDelta_def, giftrlH_def, giftrlH_def, hsub]
    linarith
  have hsum := Finset.sum_congr rfl hterm
  simp only [Finset.sum_add_distrib] at hsum
  have hlin := giftrl_linear_loss_equality ψ z x T u
  rw [onlineRegret_def]
  linarith

/-- Feasible-comparator specialization of `Papers.«arxiv-2306.00201».giftrl_regret_le_of_H` for
`u ∈ V`, dropping the trailing difference `giftrlObj ψ z T (x T) - giftrlObj ψ z T u`. -/
theorem giftrl_regret_le_of_H_feasible {ψ : ℕ → E → ℝ} {V : Set E} {ℓ : ℕ → E → ℝ}
    {z g x : ℕ → E} {T : ℕ} {u : E} (hu : u ∈ V)
    (hx_mem : ∀ t ≤ T, x t ∈ V) (hx_min : ∀ t ≤ T, IsMinOn (giftrlObj ψ z t) V (x t))
    (hg_mem : ∀ t < T, g t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x t))
    (hz_fin : ∀ t < T, TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (z t) ≠ ⊤) :
    onlineRegret T ℓ x u ≤
      ψ T u - ψ 0 (x 0) +
        ∑ t ∈ Finset.range T,
          (restrictedConj (ψ (t + 1)) V (giftrlTheta z t - g t) -
            restrictedConj (ψ t) V (giftrlTheta z t) + ⟪x t, g t⟫_ℝ -
            giftrlDelta ψ V ℓ z g t) := by
  have htrail : giftrlObj ψ z T (x T) ≤ giftrlObj ψ z T u := hx_min T le_rfl hu
  linarith [giftrl_regret_le_of_H u hx_mem hx_min hg_mem hz_fin]

/-- General regret upper bound for Generalized Implicit FTRL in terms of `giftrlHPrime` and
`giftrlDeltaPrime` when `ψ_t ≤ ψ_{t+1}` on `V` and `ψ_{t,V}^\star(θ_t - z_t) ≠ ⊤`. -/
theorem giftrl_regret_le_of_HPrime {ψ : ℕ → E → ℝ} {V : Set E} {ℓ : ℕ → E → ℝ}
    {z g x : ℕ → E} {T : ℕ} (u : E)
    (hx_mem : ∀ t ≤ T, x t ∈ V) (hx_min : ∀ t ≤ T, IsMinOn (giftrlObj ψ z t) V (x t))
    (hg_mem : ∀ t < T, g t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x t))
    (hz_fin : ∀ t < T, TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (z t) ≠ ⊤)
    (hψ_mono : ∀ t < T, ∀ w ∈ V, ψ t w ≤ ψ (t + 1) w)
    (hψ_fin : ∀ t < T,
      TauCeti.fenchelConjugate (innerₗ E) (restrictToSet (ψ t) V) (giftrlTheta z t - z t) ≠ ⊤) :
    onlineRegret T ℓ x u ≤
      ψ T u - ψ 0 (x 0) +
        (∑ t ∈ Finset.range T,
          (restrictedConj (ψ t) V (giftrlTheta z t - g t) -
            restrictedConj (ψ t) V (giftrlTheta z t) + ⟪x t, g t⟫_ℝ -
            giftrlDeltaPrime ψ V ℓ z g t)) +
        giftrlObj ψ z T (x T) - giftrlObj ψ z T u := by
  have hfy : -∑ t ∈ Finset.range T, ℓ t u ≤
      -∑ t ∈ Finset.range T, ⟪z t, u⟫_ℝ + ∑ t ∈ Finset.range T, lossConj (ℓ t) (z t) := by
    have hle : ∑ t ∈ Finset.range T, ⟪z t, u⟫_ℝ ≤
        ∑ t ∈ Finset.range T, (ℓ t u + lossConj (ℓ t) (z t)) :=
      Finset.sum_le_sum fun t ht ↦ inner_le_add_lossConj (hz_fin t (Finset.mem_range.1 ht)) u
    rw [Finset.sum_add_distrib] at hle
    linarith
  have hterm : ∀ t ∈ Finset.range T,
      ℓ t (x t) +
          (giftrlObj ψ z t (x t) - giftrlObj ψ z (t + 1) (x (t + 1)) + lossConj (ℓ t) (z t)) ≤
        restrictedConj (ψ t) V (giftrlTheta z t - g t) -
          restrictedConj (ψ t) V (giftrlTheta z t) + ⟪x t, g t⟫_ℝ -
          giftrlDeltaPrime ψ V ℓ z g t := by
    intro t ht
    have ht_lt : t < T := Finset.mem_range.1 ht
    have hfin' :
        TauCeti.fenchelConjugate (innerₗ E) (restrictToSet (ψ t) V) (giftrlTheta z (t + 1)) ≠
          ⊤ := by
      rw [giftrlTheta_succ]
      exact hψ_fin t ht_lt
    have hstep := giftrl_step_diff_le_HPrime (ℓ := ℓ) (hx_mem t ht_lt.le) (hx_min t ht_lt.le)
      (hx_mem (t + 1) ht_lt) (hx_min (t + 1) ht_lt) (hψ_mono t ht_lt) hfin'
    have hsub := lossConj_eq_inner_sub_of_mem_subdifferential (hg_mem t ht_lt)
    rw [giftrlHPrime_def] at hstep
    rw [giftrlDeltaPrime_def, giftrlHPrime_def, giftrlHPrime_def, hsub]
    linarith
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_add_distrib] at hsum
  have hlin := giftrl_linear_loss_equality ψ z x T u
  rw [onlineRegret_def]
  linarith

/-- Feasible-comparator specialization of `Papers.«arxiv-2306.00201».giftrl_regret_le_of_HPrime` for
`u ∈ V`, dropping `giftrlObj ψ z T (x T) - giftrlObj ψ z T u`. -/
theorem giftrl_regret_le_of_HPrime_feasible {ψ : ℕ → E → ℝ} {V : Set E} {ℓ : ℕ → E → ℝ}
    {z g x : ℕ → E} {T : ℕ} {u : E} (hu : u ∈ V)
    (hx_mem : ∀ t ≤ T, x t ∈ V) (hx_min : ∀ t ≤ T, IsMinOn (giftrlObj ψ z t) V (x t))
    (hg_mem : ∀ t < T, g t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x t))
    (hz_fin : ∀ t < T, TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (z t) ≠ ⊤)
    (hψ_mono : ∀ t < T, ∀ w ∈ V, ψ t w ≤ ψ (t + 1) w)
    (hψ_fin : ∀ t < T,
      TauCeti.fenchelConjugate (innerₗ E) (restrictToSet (ψ t) V) (giftrlTheta z t - z t) ≠ ⊤) :
    onlineRegret T ℓ x u ≤
      ψ T u - ψ 0 (x 0) +
        ∑ t ∈ Finset.range T,
          (restrictedConj (ψ t) V (giftrlTheta z t - g t) -
            restrictedConj (ψ t) V (giftrlTheta z t) + ⟪x t, g t⟫_ℝ -
            giftrlDeltaPrime ψ V ℓ z g t) := by
  have htrail : giftrlObj ψ z T (x T) ≤ giftrlObj ψ z T u := hx_min T le_rfl hu
  linarith [giftrl_regret_le_of_HPrime u hx_mem hx_min hg_mem hz_fin hψ_mono hψ_fin]

/-- Linearized FTRL specialization (`mainresult.tex:133`, `Orabona19` Corollary 7.9): when
`z t = g t` for all `t < T`, `giftrlDelta` vanishes and Theorem 3.1 recovers the standard linearized
FTRL regret bound for any comparator `u : E`. -/
theorem giftrl_regret_le_linearized {ψ : ℕ → E → ℝ} {V : Set E} {ℓ : ℕ → E → ℝ}
    {g x : ℕ → E} {T : ℕ} (u : E)
    (hx_mem : ∀ t ≤ T, x t ∈ V) (hx_min : ∀ t ≤ T, IsMinOn (giftrlObj ψ g t) V (x t))
    (hg_mem : ∀ t < T, g t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x t)) :
    onlineRegret T ℓ x u ≤
      ψ T u - ψ 0 (x 0) +
        (∑ t ∈ Finset.range T,
          (restrictedConj (ψ (t + 1)) V (giftrlTheta g t - g t) -
            restrictedConj (ψ t) V (giftrlTheta g t) + ⟪x t, g t⟫_ℝ)) +
        giftrlObj ψ g T (x T) - giftrlObj ψ g T u := by
  have hz_fin : ∀ t < T, TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (g t) ≠ ⊤ :=
    fun t ht ↦ fenchelConjugate_loss_ne_top_of_mem_subdifferential (hg_mem t ht)
  have hreg := giftrl_regret_le_of_H u hx_mem hx_min hg_mem hz_fin
  simp only [giftrlDelta_eq_zero_of_eq, sub_zero] at hreg
  exact hreg

/-- Feasible-comparator linearized FTRL specialization (`mainresult.tex:133`) for `u ∈ V`. -/
theorem giftrl_regret_le_linearized_feasible {ψ : ℕ → E → ℝ} {V : Set E} {ℓ : ℕ → E → ℝ}
    {g x : ℕ → E} {T : ℕ} {u : E} (hu : u ∈ V)
    (hx_mem : ∀ t ≤ T, x t ∈ V) (hx_min : ∀ t ≤ T, IsMinOn (giftrlObj ψ g t) V (x t))
    (hg_mem : ∀ t < T, g t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x t)) :
    onlineRegret T ℓ x u ≤
      ψ T u - ψ 0 (x 0) +
        ∑ t ∈ Finset.range T,
          (restrictedConj (ψ (t + 1)) V (giftrlTheta g t - g t) -
            restrictedConj (ψ t) V (giftrlTheta g t) + ⟪x t, g t⟫_ℝ) := by
  have hz_fin : ∀ t < T, TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (g t) ≠ ⊤ :=
    fun t ht ↦ fenchelConjugate_loss_ne_top_of_mem_subdifferential (hg_mem t ht)
  have hreg := giftrl_regret_le_of_H_feasible hu hx_mem hx_min hg_mem hz_fin
  simp only [giftrlDelta_eq_zero_of_eq, sub_zero] at hreg
  exact hreg

end MainTheorem

/-! ### Unconditional non-degenerate joint-hypothesis witness -/

section ConcreteWitness

private lemma quad1d_isMinOn_Icc {a b x₀ : ℝ} (ha : 0 < a) (hb : b = 2 * a * x₀) :
    IsMinOn (fun w : ℝ ↦ a * w ^ 2 - ⟪b, w⟫_ℝ) (Set.Icc (-1 : ℝ) 1) x₀ := by
  intro w _
  rw [Set.mem_ofPred_eq]
  dsimp only
  simp only [RCLike.inner_apply, conj_trivial]
  have hsq : 0 ≤ a * (w - x₀) ^ 2 := by positivity
  have hid : a * w ^ 2 - w * b - (a * x₀ ^ 2 - x₀ * b) = a * (w - x₀) ^ 2 := by
    rw [hb]
    ring
  linarith

private lemma quad1d_loss_mem_subdifferential {x g : ℝ} (hg : g = x - 1) :
    g ∈ TauCeti.subdifferential (innerₗ ℝ)
      (fun w : ℝ ↦ (((1 / 2 : ℝ) * (w - 1) ^ 2 : ℝ) : EReal)) x := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro w
  rw [innerₗ_apply_apply, real_inner_comm]
  simp only [RCLike.inner_apply, conj_trivial]
  have hsq : 0 ≤ (w - x) ^ 2 := sq_nonneg _
  have hid : (1 / 2 : ℝ) * (w - 1) ^ 2 - ((1 / 2 : ℝ) * (x - 1) ^ 2 + (w - x) * g) =
      (1 / 2 : ℝ) * (w - x) ^ 2 := by
    rw [hg]
    ring
  linarith

/-- Unconditional non-degenerate joint-hypothesis witness on `E = ℝ`, `V = [-1, 1]` over `T = 2`
rounds with time-growing quadratic regularizers `ψ_t(x) = ((t + 1) / 2) x^2` and quadratic losses
`ℓ_t(x) = (1 / 2)(x - 1)^2`, verifying all hypotheses of
`Papers.«arxiv-2306.00201».giftrl_regret_le_of_H` and
`Papers.«arxiv-2306.00201».giftrl_regret_le_of_HPrime` together with strict round-0 surrogate
improvement `0 < giftrlDelta ψ V ℓ z g 0`. -/
theorem giftrl_main_concrete_witness :
    let V : Set ℝ := Set.Icc (-1 : ℝ) 1
    let ψ : ℕ → ℝ → ℝ := fun t x ↦ ((t + 1 : ℝ) / 2) * x ^ 2
    let ℓ : ℕ → ℝ → ℝ := fun _ x ↦ (1 / 2 : ℝ) * (x - 1) ^ 2
    let x : ℕ → ℝ := fun t ↦ if t = 0 then 0 else if t = 1 then 1 / 3 else 5 / 12
    let z : ℕ → ℝ := fun t ↦ if t = 0 then -2 / 3 else -7 / 12
    let g : ℕ → ℝ := fun t ↦ if t = 0 then -1 else -2 / 3
    let u : ℝ := 1
    u ∈ V ∧
      (∀ t ≤ 2, x t ∈ V) ∧
      (∀ t ≤ 2, IsMinOn (giftrlObj ψ z t) V (x t)) ∧
      (∀ t < 2, g t ∈ TauCeti.subdifferential (innerₗ ℝ) (fun w ↦ (ℓ t w : EReal)) (x t)) ∧
      (∀ t < 2, TauCeti.fenchelConjugate (innerₗ ℝ) (fun w ↦ (ℓ t w : EReal)) (z t) ≠ ⊤) ∧
      (∀ t < 2, ∀ w ∈ V, ψ t w ≤ ψ (t + 1) w) ∧
      (∀ t < 2,
        TauCeti.fenchelConjugate (innerₗ ℝ) (restrictToSet (ψ t) V)
          (giftrlTheta z t - z t) ≠ ⊤) ∧
      0 < giftrlDelta ψ V ℓ z g 0 ∧
      onlineRegret 2 ℓ x u ≤
        ψ 2 u - ψ 0 (x 0) +
          ∑ t ∈ Finset.range 2,
            (restrictedConj (ψ (t + 1)) V (giftrlTheta z t - g t) -
              restrictedConj (ψ t) V (giftrlTheta z t) + ⟪x t, g t⟫_ℝ -
              giftrlDelta ψ V ℓ z g t) ∧
      onlineRegret 2 ℓ x u ≤
        ψ 2 u - ψ 0 (x 0) +
          ∑ t ∈ Finset.range 2,
            (restrictedConj (ψ t) V (giftrlTheta z t - g t) -
              restrictedConj (ψ t) V (giftrlTheta z t) + ⟪x t, g t⟫_ℝ -
              giftrlDeltaPrime ψ V ℓ z g t) := by
  intro V ψ ℓ x z g u
  have hu : u ∈ V := by norm_num [u, V]
  have hx_mem : ∀ t ≤ 2, x t ∈ V := by
    intro t ht
    interval_cases t <;> norm_num [x, V]
  have hθ1 : giftrlTheta z 1 = 2 / 3 := by
    norm_num [giftrlTheta_succ, z]
  have hθ2 : giftrlTheta z 2 = 5 / 4 := by
    rw [giftrlTheta_succ, hθ1]
    norm_num [z]
  have hx_min : ∀ t ≤ 2, IsMinOn (giftrlObj ψ z t) V (x t) := by
    intro t ht
    interval_cases t
    · intro w _
      rw [Set.mem_ofPred_eq, giftrlObj_zero, giftrlObj_zero]
      have hsq : 0 ≤ ((0 + 1 : ℝ) / 2) * w ^ 2 := by positivity
      norm_num [ψ, x] at hsq ⊢
      linarith
    · have hm := quad1d_isMinOn_Icc (a := (1 + 1 : ℝ) / 2) (b := giftrlTheta z 1) (x₀ := 1 / 3)
        (by norm_num) (by rw [hθ1]; norm_num)
      intro w hw
      have hmw := hm hw
      rw [Set.mem_ofPred_eq] at hmw ⊢
      dsimp only at hmw ⊢
      rw [giftrlObj_eq_sub_inner_giftrlTheta, giftrlObj_eq_sub_inner_giftrlTheta]
      simpa [ψ, x] using hmw
    · have hm := quad1d_isMinOn_Icc (a := (2 + 1 : ℝ) / 2) (b := giftrlTheta z 2) (x₀ := 5 / 12)
        (by norm_num) (by rw [hθ2]; norm_num)
      intro w hw
      have hmw := hm hw
      rw [Set.mem_ofPred_eq] at hmw ⊢
      dsimp only at hmw ⊢
      rw [giftrlObj_eq_sub_inner_giftrlTheta, giftrlObj_eq_sub_inner_giftrlTheta]
      simpa [ψ, x] using hmw
  have hg_mem :
      ∀ t < 2, g t ∈ TauCeti.subdifferential (innerₗ ℝ) (fun w ↦ (ℓ t w : EReal)) (x t) := by
    intro t ht
    interval_cases t
    · exact quad1d_loss_mem_subdifferential (by norm_num [g, x])
    · exact quad1d_loss_mem_subdifferential (by norm_num [g, x])
  have hz_mem :
      ∀ t < 2,
        z t ∈ TauCeti.subdifferential (innerₗ ℝ) (fun w ↦ (ℓ t w : EReal)) (x (t + 1)) := by
    intro t ht
    interval_cases t
    · exact quad1d_loss_mem_subdifferential (by norm_num [z, x])
    · exact quad1d_loss_mem_subdifferential (by norm_num [z, x])
  have hz_fin :
      ∀ t < 2, TauCeti.fenchelConjugate (innerₗ ℝ) (fun w ↦ (ℓ t w : EReal)) (z t) ≠ ⊤ :=
    fun t ht ↦ fenchelConjugate_loss_ne_top_of_mem_subdifferential (hz_mem t ht)
  have hψ_mono : ∀ t < 2, ∀ w ∈ V, ψ t w ≤ ψ (t + 1) w := by
    intro t _ w _
    dsimp only [ψ]
    push_cast
    have hw2 : 0 ≤ w ^ 2 := sq_nonneg w
    nlinarith
  have hψ_fin :
      ∀ t < 2,
        TauCeti.fenchelConjugate (innerₗ ℝ) (restrictToSet (ψ t) V)
          (giftrlTheta z t - z t) ≠ ⊤ := by
    intro t ht
    rw [← giftrlTheta_succ]
    interval_cases t
    · refine fenchelConjugate_restrictToSet_ne_top_of_isMinOn
        (x := 2 / 3) (by norm_num [V]) ?_
      dsimp only [V, ψ]
      push_cast
      exact quad1d_isMinOn_Icc (a := (0 + 1 : ℝ) / 2) (b := giftrlTheta z 1) (x₀ := 2 / 3)
        (by norm_num) (by rw [hθ1]; norm_num)
    · refine fenchelConjugate_restrictToSet_ne_top_of_isMinOn
        (x := 5 / 8) (by norm_num [V]) ?_
      dsimp only [V, ψ]
      push_cast
      exact quad1d_isMinOn_Icc (a := (1 + 1 : ℝ) / 2) (b := giftrlTheta z 2) (x₀ := 5 / 8)
        (by norm_num) (by rw [hθ2]; norm_num)
  have hdelta : 0 < giftrlDelta ψ V ℓ z g 0 := by
    have h1 : restrictedConj (ψ 1) V (giftrlTheta z 0 - g 0) = 1 / 4 := by
      have hm : IsMinOn (fun w ↦ ψ 1 w - ⟪giftrlTheta z 0 - g 0, w⟫_ℝ) V (1 / 2) := by
        dsimp only [V, ψ]
        push_cast
        exact quad1d_isMinOn_Icc (a := (1 + 1 : ℝ) / 2)
          (b := giftrlTheta z 0 - g 0) (x₀ := 1 / 2) (by norm_num)
          (by norm_num [giftrlTheta_zero, g])
      rw [restrictedConj_eq_of_isMinOn (by norm_num [V]) hm]
      simp only [giftrlTheta_zero, zero_sub, RCLike.inner_apply, conj_trivial]
      norm_num [ψ, g]
    have h2 : restrictedConj (ψ 1) V (giftrlTheta z 0 - z 0) = 1 / 9 := by
      have hm : IsMinOn (fun w ↦ ψ 1 w - ⟪giftrlTheta z 0 - z 0, w⟫_ℝ) V (1 / 3) := by
        dsimp only [V, ψ]
        push_cast
        exact quad1d_isMinOn_Icc (a := (1 + 1 : ℝ) / 2)
          (b := giftrlTheta z 0 - z 0) (x₀ := 1 / 3) (by norm_num)
          (by norm_num [giftrlTheta_zero, z])
      rw [restrictedConj_eq_of_isMinOn (by norm_num [V]) hm]
      simp only [giftrlTheta_zero, zero_sub, RCLike.inner_apply, conj_trivial]
      norm_num [ψ, z]
    have h3 : lossConj (ℓ 0) (g 0) = -1 / 2 := by
      rw [lossConj_eq_inner_sub_of_mem_subdifferential (hg_mem 0 (by norm_num))]
      simp only [RCLike.inner_apply, conj_trivial]
      norm_num [ℓ, x, g]
    have h4 : lossConj (ℓ 0) (z 0) = -4 / 9 := by
      rw [lossConj_eq_inner_sub_of_mem_subdifferential (hz_mem 0 (by norm_num))]
      simp only [RCLike.inner_apply, conj_trivial]
      norm_num [ℓ, x, z]
    rw [giftrlDelta_def, giftrlH_def, giftrlH_def, h1, h2, h3, h4]
    norm_num
  exact ⟨hu, hx_mem, hx_min, hg_mem, hz_fin, hψ_mono, hψ_fin, hdelta,
    giftrl_regret_le_of_H_feasible hu hx_mem hx_min hg_mem hz_fin,
    giftrl_regret_le_of_HPrime_feasible hu hx_mem hx_min hg_mem hz_fin hψ_mono hψ_fin⟩

/-- Counterexample witnessing necessity of the conjugate-finiteness hypothesis `ℓ_t^\star(z_t) ≠ ⊤`
in the real-valued Theorem 3.1 (`giftrl_regret_le_of_H`, `mainresult.tex:67-73`): on `E = ℝ`,
`V = Set.univ`, `T = 1`, `ψ t w = (1 / 2) w^2`, `ℓ 0 w = 0`, `x 0 = 0`, `x 1 = -1`, `g 0 = 0`,
`z 0 = 1`, and `u = 100`, all other hypotheses hold while `ℓ_0^\star(1) = ⊤` (so
`lossConj (ℓ 0) 1 = 0`), giving `onlineRegret = 0 > -100 = RHS`. -/
theorem counterexample_thm31_H_unbounded_lossConj :
    let V : Set ℝ := Set.univ
    let ψ : ℕ → ℝ → ℝ := fun _ w ↦ (1 / 2 : ℝ) * w ^ 2
    let ℓ : ℕ → ℝ → ℝ := fun _ _ ↦ 0
    let x : ℕ → ℝ := fun t ↦ if t = 0 then 0 else -1
    let z : ℕ → ℝ := fun _ ↦ 1
    let g : ℕ → ℝ := fun _ ↦ 0
    let T : ℕ := 1
    let u : ℝ := 100
    (∀ t ≤ T, x t ∈ V) ∧
      (∀ t ≤ T, IsMinOn (giftrlObj ψ z t) V (x t)) ∧
      (∀ t < T, g t ∈ TauCeti.subdifferential (innerₗ ℝ) (fun w ↦ (ℓ t w : EReal)) (x t)) ∧
      TauCeti.fenchelConjugate (innerₗ ℝ) (fun w ↦ (ℓ 0 w : EReal)) (z 0) = ⊤ ∧
      ψ T u - ψ 0 (x 0) +
          (∑ t ∈ Finset.range T,
            (restrictedConj (ψ (t + 1)) V (giftrlTheta z t - g t) -
              restrictedConj (ψ t) V (giftrlTheta z t) + ⟪x t, g t⟫_ℝ -
              giftrlDelta ψ V ℓ z g t)) +
          giftrlObj ψ z T (x T) - giftrlObj ψ z T u <
        onlineRegret T ℓ x u := by
  intro V ψ ℓ x z g T u
  have hx_mem : ∀ t ≤ T, x t ∈ V := fun _ _ ↦ Set.mem_univ _
  have hθ1 : giftrlTheta z 1 = -1 := by norm_num [giftrlTheta_succ, z]
  have hx_min : ∀ t ≤ T, IsMinOn (giftrlObj ψ z t) V (x t) := by
    intro t ht
    interval_cases t
    · intro w _
      rw [Set.mem_ofPred_eq, giftrlObj_zero, giftrlObj_zero]
      dsimp only [ψ, x]
      simp only [↓reduceIte]
      nlinarith [sq_nonneg w]
    · intro w _
      rw [Set.mem_ofPred_eq, giftrlObj_eq_sub_inner_giftrlTheta,
        giftrlObj_eq_sub_inner_giftrlTheta]
      simp only [ψ, x, one_ne_zero, ↓reduceIte, hθ1, RCLike.inner_apply, conj_trivial]
      nlinarith [sq_nonneg (w + 1)]
  have hg_mem :
      ∀ t < T, g t ∈ TauCeti.subdifferential (innerₗ ℝ) (fun w ↦ (ℓ t w : EReal)) (x t) := by
    intro t ht
    interval_cases t
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro w
    simp [ℓ, g, innerₗ_apply_apply]
  have hl_top :
      TauCeti.fenchelConjugate (innerₗ ℝ) (fun w ↦ (ℓ 0 w : EReal)) (z 0) = ⊤ := by
    by_contra hne
    have hsub : ∀ r : ℝ, (r : EReal) ≤
        TauCeti.fenchelConjugate (innerₗ ℝ) (fun w ↦ (ℓ 0 w : EReal)) (z 0) := fun r ↦ by
      simpa [ℓ, z, innerₗ_apply_apply] using
        TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (fun w ↦ (ℓ 0 w : EReal)) r (z 0)
    cases hfc : TauCeti.fenchelConjugate (innerₗ ℝ) (fun w ↦ (ℓ 0 w : EReal)) (z 0) with
    | bot => have := hsub 0; rw [hfc] at this; exact absurd this (by decide)
    | top => exact hne hfc
    | coe c =>
      have := hsub (c + 1)
      rw [hfc] at this
      exact absurd (EReal.coe_le_coe_iff.mp this) (by linarith)
  have hl_z : lossConj (ℓ 0) (z 0) = 0 := by rw [lossConj_def, hl_top]; rfl
  have hl_g : lossConj (ℓ 0) (g 0) = 0 := by
    rw [lossConj_eq_inner_sub_of_mem_subdifferential (hg_mem 0 Nat.one_pos)]
    simp [ℓ, g, x]
  have hr_g : restrictedConj (ψ 1) V (giftrlTheta z 0 - g 0) = 0 := by
    have hm : IsMinOn (fun w : ℝ ↦ ψ 1 w - ⟪giftrlTheta z 0 - g 0, w⟫_ℝ) V 0 := by
      intro w _
      simp only [Set.mem_ofPred_eq, ψ, g, giftrlTheta_zero, RCLike.inner_apply, conj_trivial]
      nlinarith [sq_nonneg w]
    rw [restrictedConj_eq_of_isMinOn (Set.mem_univ 0) hm]
    simp [ψ, g, giftrlTheta_zero]
  have hr_0 : restrictedConj (ψ 0) V (giftrlTheta z 0) = 0 := by
    rw [restrictedConj_giftrlTheta_eq_neg_giftrlObj (hx_mem 0 (by omega)) (hx_min 0 (by omega))]
    simp [ψ, x]
  have hr_z : restrictedConj (ψ 1) V (giftrlTheta z 0 - z 0) = 1 / 2 := by
    rw [← giftrlTheta_succ,
      restrictedConj_giftrlTheta_eq_neg_giftrlObj (hx_mem 1 le_rfl) (hx_min 1 le_rfl),
      giftrlObj_eq_sub_inner_giftrlTheta]
    simp only [ψ, x, one_ne_zero, ↓reduceIte, hθ1, RCLike.inner_apply, conj_trivial]
    norm_num
  have hviol :
      ψ T u - ψ 0 (x 0) +
          (∑ t ∈ Finset.range T,
            (restrictedConj (ψ (t + 1)) V (giftrlTheta z t - g t) -
              restrictedConj (ψ t) V (giftrlTheta z t) + ⟪x t, g t⟫_ℝ -
              giftrlDelta ψ V ℓ z g t)) +
          giftrlObj ψ z T (x T) - giftrlObj ψ z T u <
        onlineRegret T ℓ x u := by
    dsimp only [T]
    rw [Finset.sum_range_one, giftrlDelta_def, giftrlH_def, giftrlH_def, hr_g, hr_0, hr_z, hl_g,
      hl_z]
    simp only [onlineRegret_def, giftrlObj_def, Finset.sum_range_one, ℓ, x, g, z, ψ, u,
      one_ne_zero, ↓reduceIte, RCLike.inner_apply, conj_trivial]
    norm_num
  exact ⟨hx_mem, hx_min, hg_mem, hl_top, hviol⟩

/-- Counterexample witnessing necessity of the regularizer conjugate-finiteness hypothesis
`ψ_{t,V}^\star(θ_t - z_t) ≠ ⊤` in real-valued Theorem 3.1 (`giftrl_regret_le_of_HPrime`,
`mainresult.tex:74-82`): on `E = ℝ`, `V = Set.univ`, `T = 1`, `ψ 0 w = 0`, `ψ 1 w = (1 / 2) w^2`
(`ψ_0 ≤ ψ_1`), `ℓ 0 w = w`, `x 0 = 0`, `x 1 = -1`, `g 0 = z 0 = 1`, and `u = -10`, all other
hypotheses hold while `ψ_{0,V}^\star(-1) = ⊤` (so `restrictedConj (ψ 0) V (-1) = 0`), giving
`onlineRegret = 10 > 19 / 2 = RHS`. -/
theorem counterexample_thm31_HPrime_unbounded_psiConj :
    let V : Set ℝ := Set.univ
    let ψ : ℕ → ℝ → ℝ := fun t w ↦ if t = 0 then 0 else (1 / 2 : ℝ) * w ^ 2
    let ℓ : ℕ → ℝ → ℝ := fun _ w ↦ w
    let x : ℕ → ℝ := fun t ↦ if t = 0 then 0 else -1
    let z : ℕ → ℝ := fun _ ↦ 1
    let g : ℕ → ℝ := fun _ ↦ 1
    let T : ℕ := 1
    let u : ℝ := -10
    (∀ t ≤ T, x t ∈ V) ∧
      (∀ t ≤ T, IsMinOn (giftrlObj ψ z t) V (x t)) ∧
      (∀ t < T, g t ∈ TauCeti.subdifferential (innerₗ ℝ) (fun w ↦ (ℓ t w : EReal)) (x t)) ∧
      (∀ t < T, TauCeti.fenchelConjugate (innerₗ ℝ) (fun w ↦ (ℓ t w : EReal)) (z t) ≠ ⊤) ∧
      (∀ t < T, ∀ w ∈ V, ψ t w ≤ ψ (t + 1) w) ∧
      TauCeti.fenchelConjugate (innerₗ ℝ) (restrictToSet (ψ 0) V) (giftrlTheta z 0 - z 0) = ⊤ ∧
      ψ T u - ψ 0 (x 0) +
          (∑ t ∈ Finset.range T,
            (restrictedConj (ψ t) V (giftrlTheta z t - g t) -
              restrictedConj (ψ t) V (giftrlTheta z t) + ⟪x t, g t⟫_ℝ -
              giftrlDeltaPrime ψ V ℓ z g t)) +
          giftrlObj ψ z T (x T) - giftrlObj ψ z T u <
        onlineRegret T ℓ x u := by
  intro V ψ ℓ x z g T u
  have hx_mem : ∀ t ≤ T, x t ∈ V := fun _ _ ↦ Set.mem_univ _
  have hθ1 : giftrlTheta z 1 = -1 := by norm_num [giftrlTheta_succ, z]
  have hx_min : ∀ t ≤ T, IsMinOn (giftrlObj ψ z t) V (x t) := by
    intro t ht
    interval_cases t
    · intro w _
      simp [ψ, x]
    · intro w _
      rw [Set.mem_ofPred_eq, giftrlObj_eq_sub_inner_giftrlTheta,
        giftrlObj_eq_sub_inner_giftrlTheta]
      simp only [ψ, x, one_ne_zero, ↓reduceIte, hθ1, RCLike.inner_apply, conj_trivial]
      nlinarith [sq_nonneg (w + 1)]
  have hg_mem :
      ∀ t < T, g t ∈ TauCeti.subdifferential (innerₗ ℝ) (fun w ↦ (ℓ t w : EReal)) (x t) := by
    intro t ht
    interval_cases t
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro w
    simp [ℓ, g, innerₗ_apply_apply]
  have hz_fin :
      ∀ t < T, TauCeti.fenchelConjugate (innerₗ ℝ) (fun w ↦ (ℓ t w : EReal)) (z t) ≠ ⊤ := by
    intro t ht
    interval_cases t
    exact fenchelConjugate_loss_ne_top_of_mem_subdifferential (hg_mem 0 Nat.one_pos)
  have hψ_mono : ∀ t < T, ∀ w ∈ V, ψ t w ≤ ψ (t + 1) w := by
    intro t ht w _
    interval_cases t
    dsimp only [ψ]
    simp only [↓reduceIte]
    positivity
  have hψ_top :
      TauCeti.fenchelConjugate (innerₗ ℝ) (restrictToSet (ψ 0) V)
        (giftrlTheta z 0 - z 0) = ⊤ := by
    by_contra hne
    have hsub : ∀ r : ℝ, (r : EReal) ≤
        TauCeti.fenchelConjugate (innerₗ ℝ) (restrictToSet (ψ 0) V)
          (giftrlTheta z 0 - z 0) := fun r ↦ by
      have h0 := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (restrictToSet (ψ 0) V) (-r)
        (giftrlTheta z 0 - z 0)
      rw [restrictToSet_of_mem _ (Set.mem_univ (-r))] at h0
      simpa [ψ, z, giftrlTheta_zero, innerₗ_apply_apply] using h0
    cases hfc :
        TauCeti.fenchelConjugate (innerₗ ℝ) (restrictToSet (ψ 0) V)
          (giftrlTheta z 0 - z 0) with
    | bot => have := hsub 0; rw [hfc] at this; exact absurd this (by decide)
    | top => exact hne hfc
    | coe c =>
      have := hsub (c + 1)
      rw [hfc] at this
      exact absurd (EReal.coe_le_coe_iff.mp this) (by linarith)
  have hr_0 : restrictedConj (ψ 0) V (giftrlTheta z 0) = 0 := by
    rw [restrictedConj_giftrlTheta_eq_neg_giftrlObj (hx_mem 0 (by omega)) (hx_min 0 (by omega))]
    simp [ψ, x]
  have hr_top : restrictedConj (ψ 0) V (giftrlTheta z 0 - g 0) = 0 := by
    rw [restrictedConj_def, show g 0 = z 0 from rfl, hψ_top]
    rfl
  have hdelta_zero : giftrlDeltaPrime ψ V ℓ z g 0 = 0 :=
    giftrlDeltaPrime_eq_zero_of_eq ψ V ℓ z g rfl
  have hviol :
      ψ T u - ψ 0 (x 0) +
          (∑ t ∈ Finset.range T,
            (restrictedConj (ψ t) V (giftrlTheta z t - g t) -
              restrictedConj (ψ t) V (giftrlTheta z t) + ⟪x t, g t⟫_ℝ -
              giftrlDeltaPrime ψ V ℓ z g t)) +
          giftrlObj ψ z T (x T) - giftrlObj ψ z T u <
        onlineRegret T ℓ x u := by
    dsimp only [T]
    rw [Finset.sum_range_one, hr_top, hr_0, hdelta_zero]
    simp only [onlineRegret_def, giftrlObj_def, Finset.sum_range_one, ℓ, x, g, z, ψ, u,
      one_ne_zero, ↓reduceIte, RCLike.inner_apply, conj_trivial]
    norm_num
  exact ⟨hx_mem, hx_min, hg_mem, hz_fin, hψ_mono, hψ_top, hviol⟩

end ConcreteWitness

end Papers.arxiv_2306_00201
end
