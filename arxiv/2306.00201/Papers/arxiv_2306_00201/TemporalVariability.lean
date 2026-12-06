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
# Temporal Variability Bounds for Generalized Implicit FTRL

Formalization of Section 4 (`temperal.tex:1-65`) of Keyi Chen and Francesco
Orabona, *Generalized Implicit Follow-The-Regularized-Leader* (`arXiv:2306.00201v1`), covering
cumulative temporal variability `V_T`, existence and uniqueness of constrained FTRL iterates `x_t`,
the strong-convexity regret bound (Lemma 4.1), its unlabeled temporal-variability
corollary (`temperal.tex:58-65`), and a counterexample when regularizer monotonicity
`ψ_{t+1} ≥ ψ_t` fails even though `λ_{t+1} ≥ λ_t` holds. The two-step lagged adaptive schedule
(Corollary 4.3) lives in `Papers.«arxiv-2306.00201».AdaptiveTemporalSchedule`.

Rounds are 0-indexed (`t = 0, ..., T - 1`), corresponding to rounds `1, ..., T` in the paper.

## Main declarations

- `Papers.«arxiv-2306.00201».temporalVariability`: cumulative temporal variability
  `V_T = ∑_{1 ≤ t < T} sup_{x ∈ V} (ℓ_t(x) - ℓ_{t-1}(x))`, with `temporalVariability_def`,
  `temporalVariability_zero`, `temporalVariability_one`, `temporalVariability_succ`,
  `sum_sub_le_temporalVariability`, and `temporalVariability_le_sum`.
- `Papers.«arxiv-2306.00201».existsUnique_isMinOn_giftrlObj` and
  `Papers.«arxiv-2306.00201».existsUnique_isMinOn_giftrlObj_t`: existence and uniqueness of the
  constrained tilted minimizer and round-`t` Generalized Implicit FTRL iterate `x_t` on a Hilbert
  space (`temperal.tex:27`).
- `Papers.«arxiv-2306.00201».giftrl_step_diff_add_lossConj_le`,
  `Papers.«arxiv-2306.00201».isMin_restrictedConj_H_iff_mem_subdifferential_next_of_stronglyConvex`,
  `Papers.«arxiv-2306.00201».isMin_giftrlHEReal_iff_mem_subdifferential_next_of_stronglyConvex`,
  `Papers.«arxiv-2306.00201».lemma_l1_of_mem_subdifferential`,
  `Papers.«arxiv-2306.00201».lemma_l1`, and
  `Papers.«arxiv-2306.00201».lemma_l1_ereal`: single-step strong-convexity bound and regret
  guarantee (Lemma 4.1).
- `Papers.«arxiv-2306.00201».temporal_variability_regret_bound_of_mem_subdifferential`,
  `Papers.«arxiv-2306.00201».temporal_variability_regret_bound`, and
  `Papers.«arxiv-2306.00201».temporal_variability_regret_bound_ereal`: unlabeled temporal
  variability regret corollary (`temperal.tex:58-65`).
- `Papers.«arxiv-2306.00201».counterexample_lemma_l1_nonmonotone_psi`: concrete counterexample
  showing that the regret inequality of Lemma 4.1 fails when `ψ_{t+1} < ψ_t` even if
  `λ_{t+1} ≥ λ_t` and `ψ_t ≥ 0`.

## Source correspondence

Read against `temperal.tex` (`arXiv:2306.00201v1`):
- `temperal.tex:7-10`: `temporalVariability`.
- `temperal.tex:27`: `existsUnique_isMinOn_giftrlObj`, `existsUnique_isMinOn_giftrlObj_t`.
- `temperal.tex:15-55` (Lemma 4.1): `giftrl_step_diff_add_lossConj_le`,
  `lemma_l1_of_mem_subdifferential`, `lemma_l1`, `lemma_l1_ereal`, and
  `counterexample_lemma_l1_nonmonotone_psi`.
- `temperal.tex:58-65` (unlabeled corollary):
  `temporal_variability_regret_bound_of_mem_subdifferential`, `temporal_variability_regret_bound`,
  `temporal_variability_regret_bound_ereal`.
-/

public section
noncomputable section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Gradient

namespace Papers.arxiv_2306_00201

/-! ### Temporal variability -/

section TemporalVariabilityDef

variable {E : Type*}

/-- Cumulative temporal variability `V_T = ∑_{1 ≤ t < T} sup_{x ∈ V} (ℓ_t(x) - ℓ_{t-1}(x))` over a
horizon of `T` rounds (`0` through `T - 1`). -/
@[expose, nolint defsWithUnderscore]
def temporalVariability (V : Set E) (T : ℕ) (ℓ : ℕ → E → ℝ) : ℝ :=
  ∑ t ∈ Finset.Ico 1 T, sSup ((fun x ↦ ℓ t x - ℓ (t - 1) x) '' V)

/-- Defining formula of `Papers.«arxiv-2306.00201».temporalVariability`. -/
theorem temporalVariability_def (V : Set E) (T : ℕ) (ℓ : ℕ → E → ℝ) :
    temporalVariability V T ℓ =
      ∑ t ∈ Finset.Ico 1 T, sSup ((fun x ↦ ℓ t x - ℓ (t - 1) x) '' V) :=
  rfl

/-- Zero-horizon temporal variability vanishes. -/
@[simp, grind =]
theorem temporalVariability_zero (V : Set E) (ℓ : ℕ → E → ℝ) :
    temporalVariability V 0 ℓ = 0 := by
  simp [temporalVariability_def]

/-- One-round temporal variability vanishes. -/
@[simp, grind =]
theorem temporalVariability_one (V : Set E) (ℓ : ℕ → E → ℝ) :
    temporalVariability V 1 ℓ = 0 := by
  simp [temporalVariability_def]

/-- One-step recurrence for `Papers.«arxiv-2306.00201».temporalVariability` when `1 ≤ T`. -/
theorem temporalVariability_succ (V : Set E) {T : ℕ} (hT : 1 ≤ T) (ℓ : ℕ → E → ℝ) :
    temporalVariability V (T + 1) ℓ =
      temporalVariability V T ℓ + sSup ((fun x ↦ ℓ T x - ℓ (T - 1) x) '' V) := by
  rw [temporalVariability_def, Finset.sum_Ico_succ_top hT, ← temporalVariability_def]

/-- Pointwise loss variation at `x ∈ V` is bounded above by the supremum over `V` when bounded. -/
theorem sub_le_sSup_temporal_of_mem {V : Set E} {ℓ : ℕ → E → ℝ} {t : ℕ} {x : E} (hx : x ∈ V)
    (hbdd : BddAbove ((fun w ↦ ℓ t w - ℓ (t - 1) w) '' V)) :
    ℓ t x - ℓ (t - 1) x ≤ sSup ((fun w ↦ ℓ t w - ℓ (t - 1) w) '' V) :=
  le_csSup hbdd ⟨x, hx, rfl⟩

/-- Cumulative variation along a feasible sequence `x t ∈ V` is bounded above by
`Papers.«arxiv-2306.00201».temporalVariability`. -/
theorem sum_sub_le_temporalVariability {V : Set E} {ℓ : ℕ → E → ℝ} {x : ℕ → E} {T : ℕ}
    (hx : ∀ t ∈ Finset.Ico 1 T, x t ∈ V)
    (hbdd : ∀ t ∈ Finset.Ico 1 T, BddAbove ((fun w ↦ ℓ t w - ℓ (t - 1) w) '' V)) :
    ∑ t ∈ Finset.Ico 1 T, (ℓ t (x t) - ℓ (t - 1) (x t)) ≤ temporalVariability V T ℓ := by
  rw [temporalVariability_def]
  exact Finset.sum_le_sum fun t ht ↦ sub_le_sSup_temporal_of_mem (hx t ht) (hbdd t ht)

/-- Pointwise upper bounds `ℓ t w - ℓ (t - 1) w ≤ C t` on a nonempty set `V` imply
`temporalVariability V T ℓ ≤ ∑ t ∈ Finset.Ico 1 T, C t`. -/
theorem temporalVariability_le_sum {V : Set E} (hV : V.Nonempty) {ℓ : ℕ → E → ℝ} {C : ℕ → ℝ}
    {T : ℕ} (hC : ∀ t ∈ Finset.Ico 1 T, ∀ w ∈ V, ℓ t w - ℓ (t - 1) w ≤ C t) :
    temporalVariability V T ℓ ≤ ∑ t ∈ Finset.Ico 1 T, C t := by
  rw [temporalVariability_def]
  refine Finset.sum_le_sum fun t ht ↦ csSup_le (hV.image _) ?_
  rintro _ ⟨w, hw, rfl⟩
  exact hC t ht w hw

end TemporalVariabilityDef

/-! ### Existence and uniqueness of constrained tilted minimizers -/

section IterateExistence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Existence and uniqueness of a constrained tilted minimizer (`temperal.tex:27`): on a Hilbert
space `E`, if `V` is nonempty and closed, `(p, q)` is a dual-norm pair, and `ψ : E → ℝ` is lower
semicontinuous and `lam`-strongly convex on `V` with respect to `p` (`0 < lam`), then for every
`θ : E` there exists a unique `x ∈ V` minimizing `w ↦ ψ w - ⟪θ, w⟫_ℝ` on `V`. -/
theorem existsUnique_isMinOn_giftrlObj {ψ : E → ℝ} {V : Set E} {p q : E → ℝ} {lam : ℝ}
    (hd : TauCeti.IsDualNormPair p q) (hV_nonempty : V.Nonempty) (hV_closed : IsClosed V)
    (hlam : 0 < lam) (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : TauCeti.IsStronglyConvexWrt V p lam ψ) (θ : E) :
    ∃! x : E, x ∈ V ∧ IsMinOn (fun w ↦ ψ w - ⟪θ, w⟫_ℝ) V x := by
  let φ : E → EReal := fun w ↦ (ψ w : EReal) + indicatorEReal V w
  have hprop : IsProperEReal φ := isProperEReal_coe_add_indicatorEReal_iff.2 hV_nonempty
  have hcl : IsClosedEReal φ := isClosedEReal_coe_add_indicatorEReal hV_closed hψ_lsc
  have hconv : IsConvexEReal φ :=
    isConvexEReal_coe_add_indicatorEReal_iff.2 (hψ_sc.convexOn hlam.le)
  have hsc_univ : IsSubgradStronglyConvexOn Set.univ p lam φ :=
    isSubgradStronglyConvexOn_add_indicatorEReal_of_isStronglyConvexWrt hψ_sc
  obtain ⟨x, hx, huniq⟩ :=
    existsUnique_mem_subdifferential_of_isSubgradStronglyConvexOn
      hd hlam hprop hcl hconv hsc_univ θ
  refine ⟨x, mem_subdifferential_coe_add_indicatorEReal_iff_isMinOn.1 hx, fun y hy ↦ ?_⟩
  exact huniq y (mem_subdifferential_coe_add_indicatorEReal_iff_isMinOn.2 hy)

/-- Existence and uniqueness of the round-`t` Generalized Implicit FTRL iterate `x_t`
(`temperal.tex:27`): on a Hilbert space `E`, if `V` is nonempty and closed, `(p, q)` is a
dual-norm pair, and `ψ t` is lower semicontinuous and `(lam t)`-strongly convex on `V` with
respect to `p` (`0 < lam t`), then there exists a unique `x ∈ V` minimizing `giftrlObj ψ z t`
on `V`. -/
theorem existsUnique_isMinOn_giftrlObj_t {ψ : ℕ → E → ℝ} {V : Set E} {z : ℕ → E} {lam : ℕ → ℝ}
    {p q : E → ℝ} {t : ℕ} (hd : TauCeti.IsDualNormPair p q) (hV_nonempty : V.Nonempty)
    (hV_closed : IsClosed V) (hlam : 0 < lam t) (hψ_lsc : LowerSemicontinuous (ψ t))
    (hψ_sc : TauCeti.IsStronglyConvexWrt V p (lam t) (ψ t)) :
    ∃! x : E, x ∈ V ∧ IsMinOn (giftrlObj ψ z t) V x := by
  have heq : ∀ x : E,
      (x ∈ V ∧ IsMinOn (giftrlObj ψ z t) V x) ↔
        (x ∈ V ∧ IsMinOn (fun w ↦ ψ t w - ⟪giftrlTheta z t, w⟫_ℝ) V x) := fun x ↦ by
    refine and_congr_right fun _ ↦ ?_
    simp only [IsMinOn, IsMinFilter, Filter.eventually_principal,
      giftrlObj_eq_sub_inner_giftrlTheta]
  simp_rw [heq]
  exact existsUnique_isMinOn_giftrlObj hd hV_nonempty hV_closed hlam hψ_lsc hψ_sc
    (giftrlTheta z t)

end IterateExistence

/-! ### Strong-convexity single-step bound and regret inequality (Lemma 4.1) -/

section LemmaL1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Single-step bound in the proof of Lemma 4.1 (`temperal.tex:29-48`):
when `z t ∈ ∂ℓ_t(x_{t+1})`, `ψ_t` is `λ_t`-strongly convex on `V` with respect to `p`,
`ψ_t ≤ ψ_{t+1}` on `V`, `x_t ∈ V` minimizes `F_t` on `V`, and `x_{t+1} ∈ V`,
`F_t(x_t) - F_{t+1}(x_{t+1}) + ℓ_t^\star(z_t) ≤ -ℓ_t(x_{t+1}) - (λ_t / 2) p(x_{t+1} - x_t)^2`. -/
theorem giftrl_step_diff_add_lossConj_le {ψ : ℕ → E → ℝ} {V : Set E} {ℓ : ℕ → E → ℝ}
    {z x : ℕ → E} {lam : ℕ → ℝ} {p : E → ℝ} {t : ℕ}
    (hp_neg : ∀ v, p (-v) = p v)
    (hx_cur : x t ∈ V) (hmin_cur : IsMinOn (giftrlObj ψ z t) V (x t))
    (hx_next : x (t + 1) ∈ V)
    (hψ_sc : TauCeti.IsStronglyConvexWrt V p (lam t) (ψ t))
    (hψ_mono : ∀ w ∈ V, ψ t w ≤ ψ (t + 1) w)
    (hz_sub : z t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x (t + 1))) :
    giftrlObj ψ z t (x t) - giftrlObj ψ z (t + 1) (x (t + 1)) + lossConj (ℓ t) (z t) ≤
      -ℓ t (x (t + 1)) - (lam t / 2) * (p (x (t + 1) - x t)) ^ 2 := by
  have hloss : lossConj (ℓ t) (z t) = ⟪x (t + 1), z t⟫_ℝ - ℓ t (x (t + 1)) :=
    lossConj_eq_inner_sub_of_mem_subdifferential hz_sub
  have hmin_tilt : IsMinOn (fun w ↦ ψ t w - ⟪giftrlTheta z t, w⟫_ℝ) V (x t) := by
    intro w hw
    simpa only [giftrlObj_eq_sub_inner_giftrlTheta] using hmin_cur hw
  have hθ_sub : giftrlTheta z t ∈
      TauCeti.subdifferential (innerₗ E) (fun w ↦ (ψ t w : EReal) + indicatorEReal V w) (x t) :=
    mem_subdifferential_coe_add_indicatorEReal_iff_isMinOn.2 ⟨hx_cur, hmin_tilt⟩
  have hsc_ind := isSubgradStronglyConvexOn_add_indicatorEReal_of_isStronglyConvexWrt hψ_sc
  have hsc_step := hsc_ind.2 (Set.mem_univ (x t)) (Set.mem_univ (x (t + 1))) hθ_sub
  dsimp only at hsc_step
  rw [indicatorEReal_of_mem hx_cur, indicatorEReal_of_mem hx_next, add_zero, add_zero,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
    ← neg_sub (x (t + 1)) (x t), hp_neg] at hsc_step
  have hobj_cur := giftrlObj_eq_sub_inner_giftrlTheta ψ z t (x t)
  have hobj_next := giftrlObj_eq_sub_inner_giftrlTheta ψ z (t + 1) (x (t + 1))
  rw [giftrlTheta_succ, inner_sub_left] at hobj_next
  have hmono_next : ψ t (x (t + 1)) ≤ ψ (t + 1) (x (t + 1)) := hψ_mono (x (t + 1)) hx_next
  have hinner_diff : ⟪giftrlTheta z t, x (t + 1) - x t⟫_ℝ =
      ⟪giftrlTheta z t, x (t + 1)⟫_ℝ - ⟪giftrlTheta z t, x t⟫_ℝ :=
    inner_sub_right _ _ _
  have hinner_symm : ⟪x (t + 1), z t⟫_ℝ = ⟪z t, x (t + 1)⟫_ℝ := real_inner_comm _ _
  linarith

private lemma restrictToSet_stronglyConvex_conj_props [CompleteSpace E] {ψ : E → ℝ} {V : Set E}
    {p q : E → ℝ} {lam : ℝ} (hd : TauCeti.IsDualNormPair p q) (hV_nonempty : V.Nonempty)
    (hV_closed : IsClosed V) (hlam : 0 < lam) (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : TauCeti.IsStronglyConvexWrt V p lam ψ) :
    (∀ θ' : E, TauCeti.fenchelConjugate (innerₗ E) (restrictToSet ψ V) θ' ≠ ⊤) ∧
      ∀ θ' : E, DifferentiableAt ℝ (restrictedConj ψ V) θ' := by
  have hrestrict_eq : restrictToSet ψ V = fun w ↦ (ψ w : EReal) + indicatorEReal V w := by
    ext w
    by_cases hw : w ∈ V <;> simp [hw]
  have hprop : IsProperEReal (restrictToSet ψ V) := by
    rw [hrestrict_eq]
    exact isProperEReal_coe_add_indicatorEReal_iff.2 hV_nonempty
  have hcl : IsClosedEReal (restrictToSet ψ V) := by
    rw [hrestrict_eq]
    exact isClosedEReal_coe_add_indicatorEReal hV_closed hψ_lsc
  have hconv : IsConvexEReal (restrictToSet ψ V) := by
    rw [hrestrict_eq]
    exact isConvexEReal_coe_add_indicatorEReal_iff.2 (hψ_sc.convexOn hlam.le)
  have hsc_univ : IsSubgradStronglyConvexOn Set.univ p lam (restrictToSet ψ V) := by
    rw [hrestrict_eq]
    exact isSubgradStronglyConvexOn_add_indicatorEReal_of_isStronglyConvexWrt hψ_sc
  exact ⟨fun θ' ↦ (fenchelConjugate_ne_bot_and_ne_top_of_isSubgradStronglyConvexOn
      hd hlam hprop hcl hconv hsc_univ θ').2,
    differentiable_toReal_fenchelConjugate_of_isSubgradStronglyConvexOn
      hd hlam hprop hcl hconv hsc_univ⟩

/-- Equivalence between global minimization of `w ↦ ψ_{t+1,V}^\star(θ_t - w) + ℓ_t^\star(w)`
at `z_t` and `z_t ∈ ∂ℓ_t(x_{t+1})` on a Hilbert space `E`. -/
theorem isMin_restrictedConj_H_iff_mem_subdifferential_next_of_stronglyConvex [CompleteSpace E]
    {ψ : ℕ → E → ℝ} {V : Set E} {ℓ : ℕ → E → ℝ} {z x : ℕ → E} {lam : ℕ → ℝ} {p q : E → ℝ}
    {t : ℕ} (hd : TauCeti.IsDualNormPair p q) (hV_nonempty : V.Nonempty) (hV_closed : IsClosed V)
    (hx_next : x (t + 1) ∈ V) (hmin_next : IsMinOn (giftrlObj ψ z (t + 1)) V (x (t + 1)))
    (hlam_next : 0 < lam (t + 1)) (hψ_lsc : LowerSemicontinuous (ψ (t + 1)))
    (hψ_sc : TauCeti.IsStronglyConvexWrt V p (lam (t + 1)) (ψ (t + 1)))
    (hℓ_conv : ConvexOn ℝ Set.univ (ℓ t)) (hℓ_lsc : LowerSemicontinuous (ℓ t)) :
    IsMinOn (fun w ↦ (restrictedConj (ψ (t + 1)) V (giftrlTheta z t - w) : EReal) +
        TauCeti.fenchelConjugate (innerₗ E) (fun u ↦ (ℓ t u : EReal)) w) Set.univ (z t) ↔
      z t ∈ TauCeti.subdifferential (innerₗ E) (fun u ↦ (ℓ t u : EReal)) (x (t + 1)) := by
  obtain ⟨hfin, hdiff⟩ := restrictToSet_stronglyConvex_conj_props hd hV_nonempty hV_closed
    hlam_next hψ_lsc hψ_sc
  exact isMin_restrictedConj_H_iff_mem_subdifferential_next
    hV_nonempty hfin hx_next hmin_next (hdiff _) hℓ_conv hℓ_lsc

/-- Equivalence between global minimization of the extended-real surrogate dual objective
`giftrlHEReal ψ V ℓ z t` at `z_t` and `z_t ∈ ∂ℓ_t(x_{t+1})` on a Hilbert space `E`. -/
theorem isMin_giftrlHEReal_iff_mem_subdifferential_next_of_stronglyConvex [CompleteSpace E]
    {ψ : ℕ → E → ℝ} {V : Set E} {ℓ : ℕ → E → ℝ} {z x : ℕ → E} {lam : ℕ → ℝ} {p q : E → ℝ}
    {t : ℕ} (hd : TauCeti.IsDualNormPair p q) (hV_nonempty : V.Nonempty) (hV_closed : IsClosed V)
    (hx_next : x (t + 1) ∈ V) (hmin_next : IsMinOn (giftrlObj ψ z (t + 1)) V (x (t + 1)))
    (hlam_next : 0 < lam (t + 1)) (hψ_lsc : LowerSemicontinuous (ψ (t + 1)))
    (hψ_sc : TauCeti.IsStronglyConvexWrt V p (lam (t + 1)) (ψ (t + 1)))
    (hℓ_conv : ConvexOn ℝ Set.univ (ℓ t)) (hℓ_lsc : LowerSemicontinuous (ℓ t)) :
    IsMinOn (giftrlHEReal ψ V ℓ z t) Set.univ (z t) ↔
      z t ∈ TauCeti.subdifferential (innerₗ E) (fun u ↦ (ℓ t u : EReal)) (x (t + 1)) := by
  obtain ⟨hfin, hdiff⟩ := restrictToSet_stronglyConvex_conj_props hd hV_nonempty hV_closed
    hlam_next hψ_lsc hψ_sc
  exact isMin_giftrlHEReal_iff_mem_subdifferential_next
    hV_nonempty hfin hx_next hmin_next (hdiff _) hℓ_conv hℓ_lsc

/-- Strong-convexity regret inequality (Lemma 4.1, subgradient form): for any comparator
`u ∈ V`, `onlineRegret T ℓ x u ≤ ψ_T(u) - ψ_0(x_0) + ∑_{t < T} (ℓ_t(x_t) - ℓ_t(x_{t+1}) -
(λ_t / 2) p(x_{t+1} - x_t)^2)`. -/
theorem lemma_l1_of_mem_subdifferential {ψ : ℕ → E → ℝ} {V : Set E} {ℓ : ℕ → E → ℝ}
    {z x : ℕ → E} {lam : ℕ → ℝ} {p : E → ℝ} {T : ℕ} {u : E}
    (hp_neg : ∀ v, p (-v) = p v) (hu : u ∈ V)
    (hx_mem : ∀ t ≤ T, x t ∈ V) (hx_min : ∀ t ≤ T, IsMinOn (giftrlObj ψ z t) V (x t))
    (hψ_sc : ∀ t < T, TauCeti.IsStronglyConvexWrt V p (lam t) (ψ t))
    (hψ_mono : ∀ t < T, ∀ w ∈ V, ψ t w ≤ ψ (t + 1) w)
    (hz_sub : ∀ t < T,
      z t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x (t + 1))) :
    onlineRegret T ℓ x u ≤
      ψ T u - ψ 0 (x 0) +
        ∑ t ∈ Finset.range T,
          (ℓ t (x t) - ℓ t (x (t + 1)) - (lam t / 2) * (p (x (t + 1) - x t)) ^ 2) := by
  have hz_fin : ∀ t < T,
      TauCeti.fenchelConjugate (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (z t) ≠ ⊤ := fun t ht ↦
    fenchelConjugate_loss_ne_top_of_mem_subdifferential (hz_sub t ht)
  have hfy : -∑ t ∈ Finset.range T, ℓ t u ≤
      -∑ t ∈ Finset.range T, ⟪z t, u⟫_ℝ + ∑ t ∈ Finset.range T, lossConj (ℓ t) (z t) := by
    have hle : ∑ t ∈ Finset.range T, ⟪z t, u⟫_ℝ ≤
        ∑ t ∈ Finset.range T, (ℓ t u + lossConj (ℓ t) (z t)) :=
      Finset.sum_le_sum fun t ht ↦ inner_le_add_lossConj (hz_fin t (Finset.mem_range.1 ht)) u
    rw [Finset.sum_add_distrib] at hle
    linarith
  have hsum :
      ∑ t ∈ Finset.range T,
          (ℓ t (x t) +
            (giftrlObj ψ z t (x t) - giftrlObj ψ z (t + 1) (x (t + 1)) + lossConj (ℓ t) (z t))) ≤
        ∑ t ∈ Finset.range T,
          (ℓ t (x t) - ℓ t (x (t + 1)) - (lam t / 2) * (p (x (t + 1) - x t)) ^ 2) := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht_lt : t < T := Finset.mem_range.1 ht
    have hstep := giftrl_step_diff_add_lossConj_le (ψ := ψ) (V := V) (ℓ := ℓ) (z := z) (x := x)
      (lam := lam) hp_neg (hx_mem t ht_lt.le) (hx_min t ht_lt.le)
      (hx_mem (t + 1) ht_lt) (hψ_sc t ht_lt) (hψ_mono t ht_lt) (hz_sub t ht_lt)
    linarith
  simp only [Finset.sum_add_distrib] at hsum
  have hlin := giftrl_linear_loss_equality ψ z x T u
  have htrail : giftrlObj ψ z T (x T) ≤ giftrlObj ψ z T u := hx_min T le_rfl hu
  rw [onlineRegret_def]
  linarith

/-- Strong-convexity regret inequality (Lemma 4.1, `temperal.tex:15-24`): when `z_t`
globally minimizes `w ↦ restrictedConj (ψ (t + 1)) V (θ_t - w) + ℓ_t^\star(w)` on a Hilbert
space `E`, for every comparator `u ∈ V`,
`onlineRegret T ℓ x u ≤ ψ_T(u) - ψ_0(x_0) + ∑_{t < T} (ℓ_t(x_t) - ℓ_t(x_{t+1}) -
(λ_t / 2) p(x_{t+1} - x_t)^2)`. -/
theorem lemma_l1 [CompleteSpace E] {ψ : ℕ → E → ℝ} {V : Set E} {ℓ : ℕ → E → ℝ}
    {z x : ℕ → E} {lam : ℕ → ℝ} {p q : E → ℝ} {T : ℕ} {u : E}
    (hd : TauCeti.IsDualNormPair p q) (hV_nonempty : V.Nonempty) (hV_closed : IsClosed V)
    (hu : u ∈ V) (hx_mem : ∀ t ≤ T, x t ∈ V)
    (hx_min : ∀ t ≤ T, IsMinOn (giftrlObj ψ z t) V (x t))
    (hlam_pos : ∀ t ≤ T, 0 < lam t)
    (hψ_lsc : ∀ t ≤ T, LowerSemicontinuous (ψ t))
    (hψ_sc : ∀ t ≤ T, TauCeti.IsStronglyConvexWrt V p (lam t) (ψ t))
    (hψ_mono : ∀ t < T, ∀ w ∈ V, ψ t w ≤ ψ (t + 1) w)
    (hℓ_conv : ∀ t < T, ConvexOn ℝ Set.univ (ℓ t))
    (hℓ_lsc : ∀ t < T, LowerSemicontinuous (ℓ t))
    (hz_min : ∀ t < T, IsMinOn
      (fun w ↦ (restrictedConj (ψ (t + 1)) V (giftrlTheta z t - w) : EReal) +
        TauCeti.fenchelConjugate (innerₗ E) (fun w' ↦ (ℓ t w' : EReal)) w) Set.univ (z t)) :
    onlineRegret T ℓ x u ≤
      ψ T u - ψ 0 (x 0) +
        ∑ t ∈ Finset.range T,
          (ℓ t (x t) - ℓ t (x (t + 1)) - (lam t / 2) * (p (x (t + 1) - x t)) ^ 2) := by
  have hz_sub : ∀ t < T,
      z t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x (t + 1)) :=
    fun t ht ↦ (isMin_restrictedConj_H_iff_mem_subdifferential_next_of_stronglyConvex
      hd hV_nonempty hV_closed (hx_mem (t + 1) ht) (hx_min (t + 1) ht)
      (hlam_pos (t + 1) ht) (hψ_lsc (t + 1) ht) (hψ_sc (t + 1) ht)
      (hℓ_conv t ht) (hℓ_lsc t ht)).1 (hz_min t ht)
  exact lemma_l1_of_mem_subdifferential hd.neg_left hu hx_mem hx_min
    (fun t ht ↦ hψ_sc t ht.le) hψ_mono hz_sub

/-- Strong-convexity regret inequality (Lemma 4.1, `temperal.tex:15-24`, extended-real
`H_t` form): when `z_t` globally minimizes `giftrlHEReal ψ V ℓ z t` on a Hilbert space `E`, for
every comparator `u ∈ V`,
`onlineRegret T ℓ x u ≤ ψ_T(u) - ψ_0(x_0) + ∑_{t < T} (ℓ_t(x_t) - ℓ_t(x_{t+1}) -
(λ_t / 2) p(x_{t+1} - x_t)^2)`. -/
theorem lemma_l1_ereal [CompleteSpace E] {ψ : ℕ → E → ℝ} {V : Set E} {ℓ : ℕ → E → ℝ}
    {z x : ℕ → E} {lam : ℕ → ℝ} {p q : E → ℝ} {T : ℕ} {u : E}
    (hd : TauCeti.IsDualNormPair p q) (hV_nonempty : V.Nonempty) (hV_closed : IsClosed V)
    (hu : u ∈ V) (hx_mem : ∀ t ≤ T, x t ∈ V)
    (hx_min : ∀ t ≤ T, IsMinOn (giftrlObj ψ z t) V (x t))
    (hlam_pos : ∀ t ≤ T, 0 < lam t)
    (hψ_lsc : ∀ t ≤ T, LowerSemicontinuous (ψ t))
    (hψ_sc : ∀ t ≤ T, TauCeti.IsStronglyConvexWrt V p (lam t) (ψ t))
    (hψ_mono : ∀ t < T, ∀ w ∈ V, ψ t w ≤ ψ (t + 1) w)
    (hℓ_conv : ∀ t < T, ConvexOn ℝ Set.univ (ℓ t))
    (hℓ_lsc : ∀ t < T, LowerSemicontinuous (ℓ t))
    (hz_min : ∀ t < T, IsMinOn (giftrlHEReal ψ V ℓ z t) Set.univ (z t)) :
    onlineRegret T ℓ x u ≤
      ψ T u - ψ 0 (x 0) +
        ∑ t ∈ Finset.range T,
          (ℓ t (x t) - ℓ t (x (t + 1)) - (lam t / 2) * (p (x (t + 1) - x t)) ^ 2) := by
  have hz_sub : ∀ t < T,
      z t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x (t + 1)) :=
    fun t ht ↦ (isMin_giftrlHEReal_iff_mem_subdifferential_next_of_stronglyConvex
      hd hV_nonempty hV_closed (hx_mem (t + 1) ht) (hx_min (t + 1) ht)
      (hlam_pos (t + 1) ht) (hψ_lsc (t + 1) ht) (hψ_sc (t + 1) ht)
      (hℓ_conv t ht) (hℓ_lsc t ht)).1 (hz_min t ht)
  exact lemma_l1_of_mem_subdifferential hd.neg_left hu hx_mem hx_min
    (fun t ht ↦ hψ_sc t ht.le) hψ_mono hz_sub

end LemmaL1

/-! ### Unlabeled temporal variability regret corollary -/

section UnlabeledCorollary

private lemma sum_loss_sub_next_eq {E : Type*} (ℓ : ℕ → E → ℝ) (x : ℕ → E) {T : ℕ}
    (hT : 1 ≤ T) :
    ∑ t ∈ Finset.range T, (ℓ t (x t) - ℓ t (x (t + 1))) =
      ℓ 0 (x 0) - ℓ (T - 1) (x T) +
        ∑ t ∈ Finset.Ico 1 T, (ℓ t (x t) - ℓ (t - 1) (x t)) := by
  induction hT with
  | refl => simp
  | step h ih =>
    rw [Finset.sum_range_succ, Finset.sum_Ico_succ_top h, ih]
    simp only [Nat.succ_sub_one]
    ring

/-- Re-indexing bound relating `∑_{t < T} (ℓ_t(x_t) - ℓ_t(x_{t+1}))` to `temporalVariability V T ℓ`
for `1 ≤ T`. -/
theorem sum_loss_sub_next_le_temporalVariability {E : Type*} {V : Set E} {ℓ : ℕ → E → ℝ}
    {x : ℕ → E} {T : ℕ} (hT : 1 ≤ T) (hx : ∀ t ∈ Finset.Ico 1 T, x t ∈ V)
    (hbdd : ∀ t ∈ Finset.Ico 1 T, BddAbove ((fun w ↦ ℓ t w - ℓ (t - 1) w) '' V)) :
    ∑ t ∈ Finset.range T, (ℓ t (x t) - ℓ t (x (t + 1))) ≤
      ℓ 0 (x 0) - ℓ (T - 1) (x T) + temporalVariability V T ℓ := by
  rw [sum_loss_sub_next_eq ℓ x hT]
  linarith [sum_sub_le_temporalVariability hx hbdd]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unlabeled temporal variability regret corollary (`temperal.tex:58-65`, subgradient form): for
`1 ≤ T`, `0 ≤ λ_t`, and any comparator `u ∈ V`,
`onlineRegret T ℓ x u ≤ ψ_T(u) - ψ_0(x_0) + ℓ_0(x_0) - ℓ_{T-1}(x_T) + V_T`. -/
theorem temporal_variability_regret_bound_of_mem_subdifferential {ψ : ℕ → E → ℝ} {V : Set E}
    {ℓ : ℕ → E → ℝ} {z x : ℕ → E} {lam : ℕ → ℝ} {p : E → ℝ} {T : ℕ} {u : E}
    (hT : 1 ≤ T) (hp_neg : ∀ v, p (-v) = p v) (hu : u ∈ V)
    (hx_mem : ∀ t ≤ T, x t ∈ V) (hx_min : ∀ t ≤ T, IsMinOn (giftrlObj ψ z t) V (x t))
    (hlam_nonneg : ∀ t < T, 0 ≤ lam t)
    (hψ_sc : ∀ t < T, TauCeti.IsStronglyConvexWrt V p (lam t) (ψ t))
    (hψ_mono : ∀ t < T, ∀ w ∈ V, ψ t w ≤ ψ (t + 1) w)
    (hz_sub : ∀ t < T,
      z t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x (t + 1)))
    (hbdd : ∀ t ∈ Finset.Ico 1 T, BddAbove ((fun w ↦ ℓ t w - ℓ (t - 1) w) '' V)) :
    onlineRegret T ℓ x u ≤
      ψ T u - ψ 0 (x 0) + ℓ 0 (x 0) - ℓ (T - 1) (x T) + temporalVariability V T ℓ := by
  have hl1 := lemma_l1_of_mem_subdifferential hp_neg hu hx_mem hx_min hψ_sc hψ_mono hz_sub
  have hdrop :
      ∑ t ∈ Finset.range T,
          (ℓ t (x t) - ℓ t (x (t + 1)) - (lam t / 2) * (p (x (t + 1) - x t)) ^ 2) ≤
        ∑ t ∈ Finset.range T, (ℓ t (x t) - ℓ t (x (t + 1))) := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have hnn : 0 ≤ (lam t / 2) * (p (x (t + 1) - x t)) ^ 2 :=
      mul_nonneg (div_nonneg (hlam_nonneg t (Finset.mem_range.1 ht)) (by norm_num)) (sq_nonneg _)
    linarith
  have hvar := sum_loss_sub_next_le_temporalVariability hT
    (fun t ht ↦ hx_mem t (Finset.mem_Ico.1 ht).2.le) hbdd
  linarith

/-- Unlabeled temporal variability regret corollary (`temperal.tex:58-65`): under the hypotheses of
Lemma 4.1 on a Hilbert space `E`, for `1 ≤ T` and any comparator `u ∈ V`,
`onlineRegret T ℓ x u ≤ ψ_T(u) - ψ_0(x_0) + ℓ_0(x_0) - ℓ_{T-1}(x_T) + V_T`. -/
theorem temporal_variability_regret_bound [CompleteSpace E] {ψ : ℕ → E → ℝ} {V : Set E}
    {ℓ : ℕ → E → ℝ} {z x : ℕ → E} {lam : ℕ → ℝ} {p q : E → ℝ} {T : ℕ} {u : E}
    (hT : 1 ≤ T) (hd : TauCeti.IsDualNormPair p q)
    (hV_nonempty : V.Nonempty) (hV_closed : IsClosed V) (hu : u ∈ V)
    (hx_mem : ∀ t ≤ T, x t ∈ V) (hx_min : ∀ t ≤ T, IsMinOn (giftrlObj ψ z t) V (x t))
    (hlam_pos : ∀ t ≤ T, 0 < lam t)
    (hψ_lsc : ∀ t ≤ T, LowerSemicontinuous (ψ t))
    (hψ_sc : ∀ t ≤ T, TauCeti.IsStronglyConvexWrt V p (lam t) (ψ t))
    (hψ_mono : ∀ t < T, ∀ w ∈ V, ψ t w ≤ ψ (t + 1) w)
    (hℓ_conv : ∀ t < T, ConvexOn ℝ Set.univ (ℓ t))
    (hℓ_lsc : ∀ t < T, LowerSemicontinuous (ℓ t))
    (hz_min : ∀ t < T, IsMinOn
      (fun w ↦ (restrictedConj (ψ (t + 1)) V (giftrlTheta z t - w) : EReal) +
        TauCeti.fenchelConjugate (innerₗ E) (fun w' ↦ (ℓ t w' : EReal)) w) Set.univ (z t))
    (hbdd : ∀ t ∈ Finset.Ico 1 T, BddAbove ((fun w ↦ ℓ t w - ℓ (t - 1) w) '' V)) :
    onlineRegret T ℓ x u ≤
      ψ T u - ψ 0 (x 0) + ℓ 0 (x 0) - ℓ (T - 1) (x T) + temporalVariability V T ℓ := by
  have hz_sub : ∀ t < T,
      z t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x (t + 1)) :=
    fun t ht ↦ (isMin_restrictedConj_H_iff_mem_subdifferential_next_of_stronglyConvex
      hd hV_nonempty hV_closed (hx_mem (t + 1) ht) (hx_min (t + 1) ht)
      (hlam_pos (t + 1) ht) (hψ_lsc (t + 1) ht) (hψ_sc (t + 1) ht)
      (hℓ_conv t ht) (hℓ_lsc t ht)).1 (hz_min t ht)
  exact temporal_variability_regret_bound_of_mem_subdifferential hT hd.neg_left hu hx_mem hx_min
    (fun t ht ↦ (hlam_pos t ht.le).le) (fun t ht ↦ hψ_sc t ht.le) hψ_mono hz_sub hbdd

/-- Unlabeled temporal variability regret corollary (`temperal.tex:58-65`, extended-real `H_t`
form): when `z_t` globally minimizes `giftrlHEReal ψ V ℓ z t` on a Hilbert space `E`, for `1 ≤ T`
and any comparator `u ∈ V`,
`onlineRegret T ℓ x u ≤ ψ_T(u) - ψ_0(x_0) + ℓ_0(x_0) - ℓ_{T-1}(x_T) + V_T`. -/
theorem temporal_variability_regret_bound_ereal [CompleteSpace E] {ψ : ℕ → E → ℝ} {V : Set E}
    {ℓ : ℕ → E → ℝ} {z x : ℕ → E} {lam : ℕ → ℝ} {p q : E → ℝ} {T : ℕ} {u : E}
    (hT : 1 ≤ T) (hd : TauCeti.IsDualNormPair p q)
    (hV_nonempty : V.Nonempty) (hV_closed : IsClosed V) (hu : u ∈ V)
    (hx_mem : ∀ t ≤ T, x t ∈ V) (hx_min : ∀ t ≤ T, IsMinOn (giftrlObj ψ z t) V (x t))
    (hlam_pos : ∀ t ≤ T, 0 < lam t)
    (hψ_lsc : ∀ t ≤ T, LowerSemicontinuous (ψ t))
    (hψ_sc : ∀ t ≤ T, TauCeti.IsStronglyConvexWrt V p (lam t) (ψ t))
    (hψ_mono : ∀ t < T, ∀ w ∈ V, ψ t w ≤ ψ (t + 1) w)
    (hℓ_conv : ∀ t < T, ConvexOn ℝ Set.univ (ℓ t))
    (hℓ_lsc : ∀ t < T, LowerSemicontinuous (ℓ t))
    (hz_min : ∀ t < T, IsMinOn (giftrlHEReal ψ V ℓ z t) Set.univ (z t))
    (hbdd : ∀ t ∈ Finset.Ico 1 T, BddAbove ((fun w ↦ ℓ t w - ℓ (t - 1) w) '' V)) :
    onlineRegret T ℓ x u ≤
      ψ T u - ψ 0 (x 0) + ℓ 0 (x 0) - ℓ (T - 1) (x T) + temporalVariability V T ℓ := by
  have hz_sub : ∀ t < T,
      z t ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (ℓ t w : EReal)) (x (t + 1)) :=
    fun t ht ↦ (isMin_giftrlHEReal_iff_mem_subdifferential_next_of_stronglyConvex
      hd hV_nonempty hV_closed (hx_mem (t + 1) ht) (hx_min (t + 1) ht)
      (hlam_pos (t + 1) ht) (hψ_lsc (t + 1) ht) (hψ_sc (t + 1) ht)
      (hℓ_conv t ht) (hℓ_lsc t ht)).1 (hz_min t ht)
  exact temporal_variability_regret_bound_of_mem_subdifferential hT hd.neg_left hu hx_mem hx_min
    (fun t ht ↦ (hlam_pos t ht.le).le) (fun t ht ↦ hψ_sc t ht.le) hψ_mono hz_sub hbdd

end UnlabeledCorollary

/-! ### Counterexample showing necessity of regularizer monotonicity (`temperal.tex:17`) -/

section NonmonotoneCounterexample

/-- Concrete counterexample showing that the regret bound of Lemma 4.1 (`temperal.tex:17`)
fails when the regularizer monotonicity hypothesis `ψ_t ≤ ψ_{t+1}` is omitted, even when
`λ_{t+1} ≥ λ_t` and `ψ_t ≥ 0` hold: on `E = ℝ`, `V = Set.univ`, `T = 1`,
`ψ 0 w = (1/2) w^2 + 10` (`λ_0 = 1`), `ψ 1 w = w^2` (`λ_1 = 2 ≥ λ_0`), `ℓ 0 w = w`, `z 0 = 1`,
and `u = -1`, all literal hypotheses of `temperal.tex:17` hold (`x 0 = 0`, `x 1 = -1/2`), yet
`onlineRegret = 1` exceeds the right-hand side `-69 / 8`. -/
theorem counterexample_lemma_l1_nonmonotone_psi :
    let V : Set ℝ := Set.univ
    let ψ : ℕ → ℝ → ℝ := fun t w ↦ if t = 0 then (1 / 2 : ℝ) * w ^ 2 + 10 else w ^ 2
    let lam : ℕ → ℝ := fun t ↦ if t = 0 then 1 else 2
    let ℓ : ℕ → ℝ → ℝ := fun _ w ↦ w
    let x : ℕ → ℝ := fun t ↦ if t = 0 then 0 else -(1 / 2 : ℝ)
    let z : ℕ → ℝ := fun _ ↦ 1
    let T : ℕ := 1
    let u : ℝ := -1
    V.Nonempty ∧ IsClosed V ∧ Convex ℝ V ∧
    u ∈ V ∧ (∀ t ≤ T, x t ∈ V) ∧
    (∀ t ≤ T, IsMinOn (giftrlObj ψ z t) V (x t)) ∧
    (∀ t ≤ T, 0 < lam t) ∧
    (∀ t ≤ T, LowerSemicontinuous (ψ t)) ∧
    (∀ t ≤ T, TauCeti.IsStronglyConvexWrt V norm (lam t) (ψ t)) ∧
    (∀ t < T, ConvexOn ℝ Set.univ (ℓ t)) ∧
    (∀ t < T, LowerSemicontinuous (ℓ t)) ∧
    (∀ t < T, IsMinOn (giftrlHEReal ψ V ℓ z t) Set.univ (z t)) ∧
    (∀ t ≤ T, ∀ w ∈ V, 0 ≤ ψ t w) ∧
    lam 0 ≤ lam 1 ∧
    ψ 1 u < ψ 0 u ∧
    ψ T u - ψ 0 (x 0) +
        ∑ t ∈ Finset.range T,
          (ℓ t (x t) - ℓ t (x (t + 1)) - (lam t / 2) * ‖x (t + 1) - x t‖ ^ 2) <
      onlineRegret T ℓ x u := by
  intro V ψ lam ℓ x z T u
  have hV_ne : V.Nonempty := Set.univ_nonempty
  have hV_cl : IsClosed V := isClosed_univ
  have hV_conv : Convex ℝ V := convex_univ
  have hu_mem : u ∈ V := Set.mem_univ u
  have hx_mem : ∀ t ≤ T, x t ∈ V := fun _ _ ↦ Set.mem_univ _
  have hx_min : ∀ t ≤ T, IsMinOn (giftrlObj ψ z t) V (x t) := by
    intro t ht
    interval_cases t
    · intro w _
      simp only [Set.mem_ofPred_eq, giftrlObj_zero, ψ, x, ↓reduceIte]
      nlinarith [sq_nonneg w]
    · intro w _
      simp only [Set.mem_ofPred_eq, giftrlObj_def, Finset.sum_range_one, ψ, x, z,
        one_ne_zero, ↓reduceIte, RCLike.inner_apply, conj_trivial, mul_one]
      nlinarith [sq_nonneg (w + 1 / 2)]
  have hlam_pos : ∀ t ≤ T, 0 < lam t := by
    intro t ht
    interval_cases t <;> simp [lam]
  have hψ_lsc : ∀ t ≤ T, LowerSemicontinuous (ψ t) := fun t _ ↦
    (by dsimp only [ψ]; split_ifs <;> fun_prop : Continuous (ψ t)).lowerSemicontinuous
  have hψ_sc : ∀ t ≤ T, TauCeti.IsStronglyConvexWrt V norm (lam t) (ψ t) := by
    intro t ht
    interval_cases t
    · refine ⟨hV_conv, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
      simp only [ψ, lam, ↓reduceIte, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      have hb' : b = 1 - a := by linarith
      subst hb'
      nlinarith [sq_nonneg (w₁ - w₂), sq_nonneg (a * (w₁ - w₂))]
    · refine ⟨hV_conv, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
      simp only [ψ, lam, one_ne_zero, ↓reduceIte, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      have hb' : b = 1 - a := by linarith
      subst hb'
      nlinarith [sq_nonneg (w₁ - w₂), sq_nonneg (a * (w₁ - w₂))]
  have hℓ_conv : ∀ t < T, ConvexOn ℝ Set.univ (ℓ t) := fun _ _ ↦
    ⟨convex_univ, fun w₁ _ w₂ _ a b _ _ _ ↦ by dsimp only [ℓ]; simp [smul_eq_mul]⟩
  have hℓ_lsc : ∀ t < T, LowerSemicontinuous (ℓ t) := fun t _ ↦
    (by fun_prop : Continuous (ℓ t)).lowerSemicontinuous
  have hz_min : ∀ t < T, IsMinOn (giftrlHEReal ψ V ℓ z t) Set.univ (z t) := by
    intro t ht
    refine (isMin_giftrlHEReal_iff_mem_subdifferential_next_of_stronglyConvex
      TauCeti.isDualNormPair_norm hV_ne hV_cl (hx_mem (t + 1) ht) (hx_min (t + 1) ht)
      (hlam_pos (t + 1) ht) (hψ_lsc (t + 1) ht) (hψ_sc (t + 1) ht)
      (hℓ_conv t ht) (hℓ_lsc t ht)).2 ?_
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro w
    simp [z, ℓ, innerₗ_apply_apply]
  have hψ_nn : ∀ t ≤ T, ∀ w ∈ V, 0 ≤ ψ t w := by
    intro t _ w _
    dsimp only [ψ]
    split_ifs <;> positivity
  have hlam_inc : lam 0 ≤ lam 1 := by simp [lam]
  have hψ_dec : ψ 1 u < ψ 0 u := by
    simp only [ψ, u, one_ne_zero, ↓reduceIte]
    norm_num
  have hviol :
      ψ T u - ψ 0 (x 0) +
          ∑ t ∈ Finset.range T,
            (ℓ t (x t) - ℓ t (x (t + 1)) - (lam t / 2) * ‖x (t + 1) - x t‖ ^ 2) <
        onlineRegret T ℓ x u := by
    simp only [onlineRegret_def, T, Finset.sum_range_one, ψ, lam, ℓ, x, u,
      one_ne_zero, ↓reduceIte, Real.norm_eq_abs, sq_abs]
    norm_num
  exact ⟨hV_ne, hV_cl, hV_conv, hu_mem, hx_mem, hx_min, hlam_pos, hψ_lsc, hψ_sc,
    hℓ_conv, hℓ_lsc, hz_min, hψ_nn, hlam_inc, hψ_dec, hviol⟩

end NonmonotoneCounterexample

end Papers.arxiv_2306_00201
end
end
