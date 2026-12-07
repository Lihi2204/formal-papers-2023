module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Lydia Mirabel Mendoza-Cadena,
   and Kitti Varga, "Newton-type algorithms for inverse optimization I: weighted bottleneck Hamming
   distance and $\ell_\infty$-norm objectives", arXiv:2302.13411 (v2),
   https://arxiv.org/abs/2302.13411v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13411.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Weighted $\ell_\infty$-Norm Objective: Structural Theory and Min-Max Characterization

Formalization of Sections 3.1, 3.2, and 3.5 (plus the Section 4 unweighted integrality remark) of
Bérczi, Mendoza-Cadena, and Varga (`arXiv:2302.13411`): special-form deviation vectors
`p_{[δ|ℓ,u|w]}` (clamping `±δ/w(s)` to `[ℓ(s), u(s)]`), monotonicity of feasibility in `δ`,
the feasibility characterization at threshold `m = max {0, m₁, m₂, m₃}`, the unconstrained
multiple-cost min-max theorem, and the unweighted integrality property `p_{[⌈δ⌉|ℓ,u|1]}`.

## Main declarations

- `Papers.arxiv_2302_13411.lInfClamp`: coordinatewise clamping of `x : ℝ` into `[ℓ, u]`
  (`WithBot ℝ` / `WithTop ℝ`).
- `Papers.arxiv_2302_13411.lInfDev`: special-form deviation vector `p_{[δ|ℓ,u|w]}` for the
  weighted `ℓ_∞`-norm objective.
- `Papers.arxiv_2302_13411.lInfDev_isLInfOptimal`: Lemma 6 (`lem:inv_min_cost_infinity_delta`),
  showing that `p_{[δ|ℓ,u|w]}` is optimal whenever `p` is optimal with `δ = ‖p‖_{∞, w}`.
- `Papers.arxiv_2302_13411.lInfDev_feasible_of_le`: Lemma 7
  (`lem:inv_min_cost_infinity_observation_on_delta`), showing feasibility is monotone in `δ`.
- `Papers.arxiv_2302_13411.lInfInvWeight`, `Papers.arxiv_2302_13411.lInfFeasGapTerm`,
  `Papers.arxiv_2302_13411.lInfFeasThreshold`,
  `Papers.arxiv_2302_13411.lInfFeasGapTerm_le_lInfFeasThreshold`,
  `Papers.arxiv_2302_13411.lInf_feasible_iff_threshold`: Lemma 8
  (`lem:inv_min_cost_infinity_n&s_cond_for_infeas`), characterizing feasibility via
  `p_{[m|ℓ,u|w]}` with `m = max {0, m₁, m₂, m₃}`.
- `Papers.arxiv_2302_13411.lInfMinMaxValue`, `Papers.arxiv_2302_13411.lInf_minmax_theorem`:
  Theorem 14 (`thm:inv_min_cost_infinity_minmax`), proving the unconstrained multiple-cost min-max
  formula.
- `Papers.arxiv_2302_13411.lInfDev_unweighted_ceil_integral_optimal`: Section 4 integrality
  remark (line 715) for unit weights `w ≡ 1` and integer `c, ℓ, u`.

## Source correspondence

- `main_part_1.tex` Section 3.1 (`\label{sec:spec_infty}`,
  lines 382–450), Section 3.2 (`\label{sec:feas_infty}`, lines 454–510), Section 3.5
  (`\label{sec:min-max_infty}`, lines 656–706), and Section 4 (line 715):
  - `lInfDev`, `lInfDev_isLInfOptimal`.
  - `lInfDev_feasible_of_le`.
  - `lInfInvWeight`, `lInfFeasGapTerm`, `lInfFeasThreshold`, `lInfFeasGapTerm_le_lInfFeasThreshold`,
    `lInf_feasible_iff_threshold`.
  - `lInfMinMaxValue`, `lInf_minmax_theorem`.
  - `lInfDev_unweighted_ceil_integral_optimal` (Section 4, line 715).

## Formalization Notes

None for Sections 3.1, 3.2, and 3.5 (note: a benign display-formula typo in the proof of Lemma 7
on lines 439 and 443 writes `ℓ(s)` where the definition gives `u(s)` for the branch
`u(s) < -δ/w(s)`; the theorem statement itself holds verbatim).
-/

@[expose] public section

open scoped BigOperators symmDiff

namespace Papers.arxiv_2302_13411

section LInfClamp

/-- Clamp a real number `x` to the extended interval `[lo, hi]` with `lo : WithBot ℝ` and
`hi : WithTop ℝ`: returns `lo` if `x < lo`, `hi` if `hi < x`, and `x` otherwise. -/
noncomputable def lInfClamp (lo : WithBot ℝ) (hi : WithTop ℝ) (x : ℝ) : ℝ :=
  match lo with
  | (a : ℝ) =>
    if x < a then a
    else match hi with
      | (b : ℝ) => if b < x then b else x
      | ⊤ => x
  | ⊥ =>
    match hi with
    | (b : ℝ) => if b < x then b else x
    | ⊤ => x

/-- Definitional formula for `lInfClamp`. -/
theorem lInfClamp_def (lo : WithBot ℝ) (hi : WithTop ℝ) (x : ℝ) :
    lInfClamp lo hi x =
      match lo with
      | (a : ℝ) =>
        if x < a then a
        else match hi with
          | (b : ℝ) => if b < x then b else x
          | ⊤ => x
      | ⊥ =>
        match hi with
        | (b : ℝ) => if b < x then b else x
        | ⊤ => x := rfl

@[simp, grind =] theorem lInfClamp_bot_top (x : ℝ) :
    lInfClamp (⊥ : WithBot ℝ) (⊤ : WithTop ℝ) x = x := rfl

/-- `lInfClamp lo hi x` always lies in `[lo, hi]` whenever `lo ≤ hi`. -/
theorem lInfClamp_mem_bounds {lo : WithBot ℝ} {hi : WithTop ℝ}
    (hord : ∀ a : ℝ, lo = (a : WithBot ℝ) → (a : WithTop ℝ) ≤ hi) (x : ℝ) :
    lo ≤ (lInfClamp lo hi x : WithBot ℝ) ∧ (lInfClamp lo hi x : WithTop ℝ) ≤ hi := by
  rw [lInfClamp_def]
  cases hlo : lo with
  | bot =>
    cases hhi : hi with
    | top => exact ⟨bot_le, le_top⟩
    | coe b =>
      dsimp only
      split_ifs with hlt
      · exact ⟨bot_le, le_rfl⟩
      · exact ⟨bot_le, WithTop.coe_le_coe.mpr (not_lt.mp hlt)⟩
  | coe a =>
    have hab : (a : WithTop ℝ) ≤ hi := hord a hlo
    dsimp only
    split_ifs with hlt
    · exact ⟨le_rfl, hab⟩
    · cases hhi : hi with
      | top =>
        exact ⟨WithBot.coe_le_coe.mpr (not_lt.mp hlt), le_top⟩
      | coe b =>
        dsimp only
        rw [hhi] at hab
        have hab' : a ≤ b := WithTop.coe_le_coe.mp hab
        split_ifs with hlt2
        · exact ⟨WithBot.coe_le_coe.mpr hab', le_rfl⟩
        · exact ⟨WithBot.coe_le_coe.mpr (not_lt.mp hlt),
            WithTop.coe_le_coe.mpr (not_lt.mp hlt2)⟩

/-- `lInfClamp lo hi` is monotone in `x` whenever `lo ≤ hi`. -/
theorem lInfClamp_mono {lo : WithBot ℝ} {hi : WithTop ℝ}
    (hord : ∀ a : ℝ, lo = (a : WithBot ℝ) → (a : WithTop ℝ) ≤ hi) {x y : ℝ} (hxy : x ≤ y) :
    lInfClamp lo hi x ≤ lInfClamp lo hi y := by
  rw [lInfClamp_def, lInfClamp_def]
  cases hlo : lo with
  | bot =>
    cases hhi : hi with
    | top => exact hxy
    | coe b =>
      dsimp only
      split_ifs <;> linarith
  | coe a =>
    have hab : (a : WithTop ℝ) ≤ hi := hord a hlo
    cases hhi : hi with
    | top =>
      dsimp only
      split_ifs <;> linarith
    | coe b =>
      rw [hhi] at hab
      have hab' : a ≤ b := WithTop.coe_le_coe.mp hab
      dsimp only
      split_ifs <;> linarith

/-- If `lo ≤ y ≤ hi` and `y ≤ x`, then `y ≤ lInfClamp lo hi x`. -/
theorem le_lInfClamp_of_bounds {lo : WithBot ℝ} {hi : WithTop ℝ} {x y : ℝ}
    (hlo : lo ≤ (y : WithBot ℝ)) (hhi : (y : WithTop ℝ) ≤ hi) (hyx : y ≤ x) :
    y ≤ lInfClamp lo hi x := by
  rw [lInfClamp_def]
  cases h1 : lo with
  | bot =>
    cases h2 : hi with
    | top => exact hyx
    | coe b =>
      rw [h2] at hhi
      have hyb : y ≤ b := WithTop.coe_le_coe.mp hhi
      dsimp only
      split_ifs <;> linarith
  | coe a =>
    rw [h1] at hlo
    have hay : a ≤ y := WithBot.coe_le_coe.mp hlo
    cases h2 : hi with
    | top =>
      dsimp only
      split_ifs <;> linarith
    | coe b =>
      rw [h2] at hhi
      have hyb : y ≤ b := WithTop.coe_le_coe.mp hhi
      dsimp only
      split_ifs <;> linarith

/-- If `lo ≤ y ≤ hi` and `x ≤ y`, then `lInfClamp lo hi x ≤ y`. -/
theorem lInfClamp_le_of_bounds {lo : WithBot ℝ} {hi : WithTop ℝ} {x y : ℝ}
    (hlo : lo ≤ (y : WithBot ℝ)) (hhi : (y : WithTop ℝ) ≤ hi) (hxy : x ≤ y) :
    lInfClamp lo hi x ≤ y := by
  rw [lInfClamp_def]
  cases h1 : lo with
  | bot =>
    cases h2 : hi with
    | top => exact hxy
    | coe b =>
      rw [h2] at hhi
      have hyb : y ≤ b := WithTop.coe_le_coe.mp hhi
      dsimp only
      split_ifs <;> linarith
  | coe a =>
    rw [h1] at hlo
    have hay : a ≤ y := WithBot.coe_le_coe.mp hlo
    cases h2 : hi with
    | top =>
      dsimp only
      split_ifs <;> linarith
    | coe b =>
      rw [h2] at hhi
      have hyb : y ≤ b := WithTop.coe_le_coe.mp hhi
      dsimp only
      split_ifs <;> linarith

/-- If `[lo, hi]` intersects `[-r, r]` (i.e. `lo ≤ r` and `-r ≤ hi`), and `|x| ≤ r`, then
`|lInfClamp lo hi x| ≤ r`. -/
theorem abs_lInfClamp_le {lo : WithBot ℝ} {hi : WithTop ℝ} {x r : ℝ}
    (hlo : lo ≤ (r : WithBot ℝ)) (hhi : ((-r : ℝ) : WithTop ℝ) ≤ hi) (hx : |x| ≤ r) :
    |lInfClamp lo hi x| ≤ r := by
  rw [abs_le] at hx ⊢
  rw [lInfClamp_def]
  cases h1 : lo with
  | bot =>
    cases h2 : hi with
    | top => exact hx
    | coe b =>
      rw [h2] at hhi
      have hb : -r ≤ b := WithTop.coe_le_coe.mp hhi
      dsimp only
      split_ifs <;> constructor <;> linarith
  | coe a =>
    rw [h1] at hlo
    have ha : a ≤ r := WithBot.coe_le_coe.mp hlo
    cases h2 : hi with
    | top =>
      dsimp only
      split_ifs <;> constructor <;> linarith
    | coe b =>
      rw [h2] at hhi
      have hb : -r ≤ b := WithTop.coe_le_coe.mp hhi
      dsimp only
      split_ifs <;> constructor <;> linarith

/-- When `lo ≤ x ≤ hi`, `lInfClamp lo hi x = x`. -/
theorem lInfClamp_eq_self {lo : WithBot ℝ} {hi : WithTop ℝ} {x : ℝ}
    (hlo : lo ≤ (x : WithBot ℝ)) (hhi : (x : WithTop ℝ) ≤ hi) :
    lInfClamp lo hi x = x := by
  rw [lInfClamp_def]
  cases h1 : lo with
  | bot =>
    cases h2 : hi with
    | top => rfl
    | coe b =>
      rw [h2] at hhi
      have hxb : x ≤ b := WithTop.coe_le_coe.mp hhi
      simp [not_lt.mpr hxb]
  | coe a =>
    rw [h1] at hlo
    have hax : a ≤ x := WithBot.coe_le_coe.mp hlo
    simp only [not_lt.mpr hax, ↓reduceIte]
    cases h2 : hi with
    | top => rfl
    | coe b =>
      rw [h2] at hhi
      have hxb : x ≤ b := WithTop.coe_le_coe.mp hhi
      simp [not_lt.mpr hxb]

/-- When `hi = (b : ℝ)` with `b ≤ x` and `lo ≤ b`, `lInfClamp lo hi x = b`. -/
theorem lInfClamp_eq_hi {lo : WithBot ℝ} {b x : ℝ}
    (hord : ∀ a : ℝ, lo = (a : WithBot ℝ) → a ≤ b) (hbx : b ≤ x) :
    lInfClamp lo (b : WithTop ℝ) x = b := by
  rw [lInfClamp_def]
  cases h1 : lo with
  | bot =>
    dsimp only
    split_ifs with hlt
    · rfl
    · linarith
  | coe a =>
    have hab := hord a h1
    simp only [not_lt.mpr (hab.trans hbx), ↓reduceIte]
    split_ifs with hlt
    · rfl
    · linarith

/-- When `lo = (a : ℝ)` with `x ≤ a`, `lInfClamp lo hi x = a`. -/
theorem lInfClamp_eq_lo {hi : WithTop ℝ} {a x : ℝ}
    (hord : (a : WithTop ℝ) ≤ hi) (hxa : x ≤ a) :
    lInfClamp (a : WithBot ℝ) hi x = a := by
  rw [lInfClamp_def]
  dsimp only
  split_ifs with hlt
  · rfl
  · have heq : x = a := le_antisymm hxa (not_lt.mp hlt)
    rw [heq]
    cases h2 : hi with
    | top => rfl
    | coe b =>
      rw [h2] at hord
      have hab : a ≤ b := WithTop.coe_le_coe.mp hord
      simp [not_lt.mpr hab]

end LInfClamp

section LInfSpecialFormBasic

variable {S : Type*}

/-- Special-form deviation vector `p_{[δ|ℓ,u|w]}` for the weighted `ℓ_∞`-norm objective: clamps
`+δ / w(s)` to `[ℓ(s), u(s)]` on `s ∈ F*` and clamps `-δ / w(s)` to `[ℓ(s), u(s)]` on `s ∉ F*`. -/
noncomputable def lInfDev (F_star : Finset S) (w : S → ℝ) (ℓ : S → WithBot ℝ)
    (u : S → WithTop ℝ) (δ : ℝ) : S → ℝ := fun s ↦ by
  classical
  exact if s ∈ F_star then lInfClamp (ℓ s) (u s) (δ / w s)
    else lInfClamp (ℓ s) (u s) (-(δ / w s))

/-- Definitional formula for `lInfDev`. -/
theorem lInfDev_def (F_star : Finset S) (w : S → ℝ) (ℓ : S → WithBot ℝ)
    (u : S → WithTop ℝ) (δ : ℝ) (s : S) :
    lInfDev F_star w ℓ u δ s =
      by
        classical
        exact if s ∈ F_star then lInfClamp (ℓ s) (u s) (δ / w s)
          else lInfClamp (ℓ s) (u s) (-(δ / w s)) := rfl

/-- In the unconstrained setting (`ℓ = ⊥`, `u = ⊤`), `lInfDev` equals `+δ / w(s)` on `F*` and
`-δ / w(s)` off `F*`. -/
theorem lInfDev_bot_top (F_star : Finset S) (w : S → ℝ) (δ : ℝ) (s : S) :
    lInfDev F_star w (fun _ ↦ ⊥) (fun _ ↦ ⊤) δ s =
      by
        classical
        exact if s ∈ F_star then δ / w s else -(δ / w s) := by
  classical
  rw [lInfDev_def]
  split_ifs <;> simp

/-- `lInfDev` is always within `[ℓ, u]` whenever `BoundsOrdered ℓ u`. -/
theorem lInfDev_isWithinBounds {F_star : Finset S} {w : S → ℝ} {ℓ : S → WithBot ℝ}
    {u : S → WithTop ℝ} (hord : BoundsOrdered ℓ u) (δ : ℝ) :
    IsWithinBounds ℓ u (lInfDev F_star w ℓ u δ) := by
  classical
  intro s
  rw [lInfDev_def]
  split_ifs <;> exact lInfClamp_mem_bounds (hord s) _

/-- Monotonicity of feasibility in `δ` for `lInfDev`: under positive weights `w`, if
`lInfDev F_star w ℓ u δ` is feasible and `δ ≤ δ'`, then `lInfDev F_star w ℓ u δ'` is also
feasible. -/
theorem lInfDev_feasible_of_le {ℱ : Finset (Finset S)} {F_star : Finset S}
    {c w : S → ℝ} (hw : ∀ s, 0 < w s) {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ}
    {δ δ' : ℝ} (hfeas : IsFeasibleDeviation ℱ F_star c ℓ u (lInfDev F_star w ℓ u δ))
    (hle : δ ≤ δ') :
    IsFeasibleDeviation ℱ F_star c ℓ u (lInfDev F_star w ℓ u δ') := by
  classical
  have hord : BoundsOrdered ℓ u := boundsOrdered_iff_exists_isWithinBounds.mpr ⟨_, hfeas.2⟩
  refine ⟨⟨hfeas.1.1, fun F hF ↦ ?_⟩, lInfDev_isWithinBounds hord δ'⟩
  rw [← sub_nonpos, setCost_sub_diff]
  have hsum_u : setCost (lInfDev F_star w ℓ u δ) (F_star \ F) ≤
      setCost (lInfDev F_star w ℓ u δ') (F_star \ F) := by
    rw [setCost_def, setCost_def]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hsF : s ∈ F_star := (Finset.mem_sdiff.mp hs).1
    rw [lInfDev_def, lInfDev_def]
    simp only [hsF, ↓reduceIte]
    exact lInfClamp_mono (hord s) (div_le_div_of_nonneg_right hle (hw s).le)
  have hsum_l : setCost (lInfDev F_star w ℓ u δ') (F \ F_star) ≤
      setCost (lInfDev F_star w ℓ u δ) (F \ F_star) := by
    rw [setCost_def, setCost_def]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hsF : s ∉ F_star := (Finset.mem_sdiff.mp hs).2
    rw [lInfDev_def, lInfDev_def]
    simp only [hsF, ↓reduceIte]
    exact lInfClamp_mono (hord s) (neg_le_neg (div_le_div_of_nonneg_right hle (hw s).le))
  have hδ_le : setCost (c - lInfDev F_star w ℓ u δ) F_star -
      setCost (c - lInfDev F_star w ℓ u δ) F ≤ 0 :=
    sub_nonpos.mpr (hfeas.1.2 F hF)
  rw [setCost_sub_diff] at hδ_le
  linarith

/-- Reciprocal weight divisor `W(F)` for a subset `F`: the reciprocal of
`∑_{s ∈ F* \ F, u(s) = ⊤} (w s)⁻¹ + ∑_{s ∈ F \ F*, ℓ(s) = ⊥} (w s)⁻¹`, returning `0` when this
sum vanishes. -/
noncomputable def lInfInvWeight (F_star : Finset S) (w : S → ℝ) (ℓ : S → WithBot ℝ)
    (u : S → WithTop ℝ) (F : Finset S) : ℝ := by
  classical
  let denom :=
    (∑ s ∈ (F_star \ F).filter (fun s ↦ u s = ⊤), (w s)⁻¹) +
      (∑ s ∈ (F \ F_star).filter (fun s ↦ ℓ s = ⊥), (w s)⁻¹)
  exact denom⁻¹

/-- Definitional formula for `lInfInvWeight`, using `0⁻¹ = 0` in `ℝ` when the denominator vanishes.
-/
theorem lInfInvWeight_def (F_star : Finset S) (w : S → ℝ) (ℓ : S → WithBot ℝ)
    (u : S → WithTop ℝ) (F : Finset S) :
    lInfInvWeight F_star w ℓ u F =
      by
        classical
        exact ((∑ s ∈ (F_star \ F).filter (fun s ↦ u s = ⊤), (w s)⁻¹) +
          (∑ s ∈ (F \ F_star).filter (fun s ↦ ℓ s = ⊥), (w s)⁻¹))⁻¹ := rfl

/-- Weighted cost-gap term for a subset `F : Finset S` relative to `F*`:
`lInfInvWeight F_star w ℓ u F * (c(F*) - c(F) - ∑_{s ∈ F* \ F, u(s) ≠ ⊤} u(s) +
∑_{s ∈ F \ F*, ℓ(s) ≠ ⊥} ℓ(s))`. -/
noncomputable def lInfFeasGapTerm (F_star : Finset S) (c w : S → ℝ) (ℓ : S → WithBot ℝ)
    (u : S → WithTop ℝ) (F : Finset S) : ℝ := by
  classical
  exact lInfInvWeight F_star w ℓ u F *
    (setCost c F_star - setCost c F
      - (∑ s ∈ (F_star \ F).filter (fun s ↦ u s ≠ ⊤), withTopVal (u s))
      + (∑ s ∈ (F \ F_star).filter (fun s ↦ ℓ s ≠ ⊥), withBotVal (ℓ s)))

/-- Definitional formula for `lInfFeasGapTerm`. -/
theorem lInfFeasGapTerm_def (F_star : Finset S) (c w : S → ℝ) (ℓ : S → WithBot ℝ)
    (u : S → WithTop ℝ) (F : Finset S) :
    lInfFeasGapTerm F_star c w ℓ u F =
      by
        classical
        exact lInfInvWeight F_star w ℓ u F *
          (setCost c F_star - setCost c F
            - (∑ s ∈ (F_star \ F).filter (fun s ↦ u s ≠ ⊤), withTopVal (u s))
            + (∑ s ∈ (F \ F_star).filter (fun s ↦ ℓ s ≠ ⊥), withBotVal (ℓ s))) := rfl

end LInfSpecialFormBasic

section LInfSpecialForm

variable {S : Type*} [Fintype S]

/-- Weighted `ℓ_∞`-norm of `lInfDev ... δ` is at most `δ` whenever `0 ≤ δ`, `w > 0`, and
`ℓ s ≤ δ / w s` and `-δ / w s ≤ u s` for all `s`. -/
theorem weightedLInfNorm_lInfDev_le {F_star : Finset S} {w : S → ℝ} (hw : ∀ s, 0 < w s)
    {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hlo : ∀ s, ℓ s ≤ ((δ / w s : ℝ) : WithBot ℝ))
    (hhi : ∀ s, ((-(δ / w s) : ℝ) : WithTop ℝ) ≤ u s) :
    weightedLInfNorm w (lInfDev F_star w ℓ u δ) ≤ δ := by
  classical
  rw [weightedLInfNorm_le_iff]
  refine ⟨hδ, fun s ↦ ?_⟩
  have hdiv : 0 ≤ δ / w s := div_nonneg hδ (hw s).le
  have habs : |lInfDev F_star w ℓ u δ s| ≤ δ / w s := by
    rw [lInfDev_def]
    split_ifs
    · exact abs_lInfClamp_le (hlo s) (hhi s) (by rw [abs_of_nonneg hdiv])
    · exact abs_lInfClamp_le (hlo s) (hhi s) (by rw [abs_neg, abs_of_nonneg hdiv])
  have hmul := mul_le_mul_of_nonneg_left habs (hw s).le
  rwa [mul_div_cancel₀ _ (hw s).ne'] at hmul

/-- Weighted `ℓ_∞`-norm of `lInfDev` in the unconstrained setting (`ℓ = ⊥`, `u = ⊤`) is at most
`δ` for any `δ ≥ 0` and positive `w`. -/
theorem weightedLInfNorm_lInfDev_bot_top_le {F_star : Finset S} {w : S → ℝ} (hw : ∀ s, 0 < w s)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    weightedLInfNorm w (lInfDev F_star w (fun _ ↦ ⊥) (fun _ ↦ ⊤) δ) ≤ δ :=
  weightedLInfNorm_lInfDev_le hw hδ (fun _ ↦ bot_le) (fun _ ↦ le_top)

/-- Core domination property: if `p` is feasible with `‖p‖_{∞, w} ≤ δ`, then `lInfDev ... δ` is
feasible. -/
theorem lInfDev_isFeasibleDeviation_of_le {ℱ : Finset (Finset S)} {F_star : Finset S}
    {c w : S → ℝ} (hw : ∀ s, 0 < w s) {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ}
    {p : S → ℝ} (hp : IsFeasibleDeviation ℱ F_star c ℓ u p)
    {δ : ℝ} (hδ : weightedLInfNorm w p ≤ δ) :
    IsFeasibleDeviation ℱ F_star c ℓ u (lInfDev F_star w ℓ u δ) := by
  classical
  have hord : BoundsOrdered ℓ u := boundsOrdered_iff_exists_isWithinBounds.mpr ⟨p, hp.2⟩
  refine ⟨⟨hp.1.1, fun F hF ↦ ?_⟩, lInfDev_isWithinBounds hord δ⟩
  rw [← sub_nonpos, setCost_sub_diff]
  have hcoord : ∀ s, -(δ / w s) ≤ p s ∧ p s ≤ δ / w s := fun s ↦ by
    have habs : |p s| ≤ δ / w s :=
      (abs_le_weightedLInfNorm_div hw p s).trans (div_le_div_of_nonneg_right hδ (hw s).le)
    exact abs_le.mp habs
  have hsum_u : setCost p (F_star \ F) ≤ setCost (lInfDev F_star w ℓ u δ) (F_star \ F) := by
    rw [setCost_def, setCost_def]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hsF : s ∈ F_star := (Finset.mem_sdiff.mp hs).1
    rw [lInfDev_def]
    simp only [hsF, ↓reduceIte]
    exact le_lInfClamp_of_bounds (hp.2 s).1 (hp.2 s).2 (hcoord s).2
  have hsum_l : setCost (lInfDev F_star w ℓ u δ) (F \ F_star) ≤ setCost p (F \ F_star) := by
    rw [setCost_def, setCost_def]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hsF : s ∉ F_star := (Finset.mem_sdiff.mp hs).2
    rw [lInfDev_def]
    simp only [hsF, ↓reduceIte]
    exact lInfClamp_le_of_bounds (hp.2 s).1 (hp.2 s).2 (hcoord s).1
  have hp_le : setCost (c - p) F_star - setCost (c - p) F ≤ 0 :=
    sub_nonpos.mpr (hp.1.2 F hF)
  rw [setCost_sub_diff] at hp_le
  linarith

/-- Under positive weights `w`, if `p` is an optimal deviation vector for `(ℱ, F*, c, w, ℓ, u)`
under the weighted `ℓ_∞`-norm objective, then the special-form vector
`lInfDev F_star w ℓ u (weightedLInfNorm w p)` is also optimal. -/
theorem lInfDev_isLInfOptimal {ℱ : Finset (Finset S)} {F_star : Finset S}
    {c w : S → ℝ} (hw : ∀ s, 0 < w s) {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ}
    {p : S → ℝ} (hp : IsLInfOptimal ℱ F_star c w ℓ u p) :
    IsLInfOptimal ℱ F_star c w ℓ u (lInfDev F_star w ℓ u (weightedLInfNorm w p)) := by
  refine ⟨lInfDev_isFeasibleDeviation_of_le hw hp.1 le_rfl, fun q hq ↦ ?_⟩
  have hlo : ∀ s, ℓ s ≤ ((weightedLInfNorm w p / w s : ℝ) : WithBot ℝ) := fun s ↦ by
    have h1 := (hp.1.2 s).1
    have h2 : p s ≤ weightedLInfNorm w p / w s := (abs_le.mp (abs_le_weightedLInfNorm_div hw p s)).2
    exact h1.trans (WithBot.coe_le_coe.mpr h2)
  have hhi : ∀ s, ((-(weightedLInfNorm w p / w s) : ℝ) : WithTop ℝ) ≤ u s := fun s ↦ by
    have h1 := (hp.1.2 s).2
    have h2 : -(weightedLInfNorm w p / w s) ≤ p s :=
      (abs_le.mp (abs_le_weightedLInfNorm_div hw p s)).1
    exact (WithTop.coe_le_coe.mpr h2).trans h1
  exact (weightedLInfNorm_lInfDev_le hw (weightedLInfNorm_nonneg w p) hlo hhi).trans (hp.2 q hq)

end LInfSpecialForm

section LInfFeasibility

variable {S : Type*} [Fintype S]

/-- Feasibility threshold `m = max {0, m₁, m₂, m₃}` combining finite upper bounds on `F*`, finite
lower bounds outside `F*`, and weighted cost gaps `lInfFeasGapTerm F_star c w ℓ u F` over
`F ∈ ℱ`. -/
noncomputable def lInfFeasThreshold (ℱ : Finset (Finset S)) (F_star : Finset S) (c w : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) : ℝ := by
  classical
  let s1 := (F_star.filter fun s ↦ u s ≠ ⊤).image fun s ↦ w s * |withTopVal (u s)|
  let s2 := ((Finset.univ \ F_star).filter fun s ↦ ℓ s ≠ ⊥).image fun s ↦
    w s * |withBotVal (ℓ s)|
  let s3 := ℱ.image (lInfFeasGapTerm F_star c w ℓ u)
  exact (insert (0 : ℝ) (s1 ∪ s2 ∪ s3)).sup' (Finset.insert_nonempty 0 _) id

/-- Definitional formula for `lInfFeasThreshold`. -/
theorem lInfFeasThreshold_def (ℱ : Finset (Finset S)) (F_star : Finset S) (c w : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) :
    lInfFeasThreshold ℱ F_star c w ℓ u =
      by
        classical
        let s1 := (F_star.filter fun s ↦ u s ≠ ⊤).image fun s ↦ w s * |withTopVal (u s)|
        let s2 := ((Finset.univ \ F_star).filter fun s ↦ ℓ s ≠ ⊥).image fun s ↦
          w s * |withBotVal (ℓ s)|
        let s3 := ℱ.image (lInfFeasGapTerm F_star c w ℓ u)
        exact (insert (0 : ℝ) (s1 ∪ s2 ∪ s3)).sup' (Finset.insert_nonempty 0 _) id := rfl

/-- `0 ≤ lInfFeasThreshold`. -/
theorem lInfFeasThreshold_nonneg (ℱ : Finset (Finset S)) (F_star : Finset S) (c w : S → ℝ)
    (ℓ : S → WithBot ℝ) (u : S → WithTop ℝ) :
    0 ≤ lInfFeasThreshold ℱ F_star c w ℓ u := by
  classical
  rw [lInfFeasThreshold_def]
  exact Finset.le_sup' (f := id) (Finset.mem_insert_self 0 _)

/-- For `s ∈ F*` with finite upper bound `u s = b`, `w s * |b| ≤ lInfFeasThreshold`. -/
private lemma mul_abs_u_le_lInfFeasThreshold {ℱ : Finset (Finset S)} {F_star : Finset S}
    {c w : S → ℝ} {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} {s : S} (hs : s ∈ F_star)
    {b : ℝ} (hu : u s = (b : WithTop ℝ)) :
    w s * |b| ≤ lInfFeasThreshold ℱ F_star c w ℓ u := by
  classical
  rw [lInfFeasThreshold_def]
  have hmem : w s * |b| ∈ (F_star.filter fun s ↦ u s ≠ ⊤).image
      fun s ↦ w s * |withTopVal (u s)| := by
    refine Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr
      ⟨hs, by rw [hu]; exact WithTop.coe_ne_top⟩, ?_⟩
    simp [hu]
  exact Finset.le_sup' (f := id)
    (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hmem)))

/-- For `s ∉ F*` with finite lower bound `ℓ s = a`, `w s * |a| ≤ lInfFeasThreshold`. -/
private lemma mul_abs_l_le_lInfFeasThreshold {ℱ : Finset (Finset S)} {F_star : Finset S}
    {c w : S → ℝ} {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} {s : S} (hs : s ∉ F_star)
    {a : ℝ} (hℓ : ℓ s = (a : WithBot ℝ)) :
    w s * |a| ≤ lInfFeasThreshold ℱ F_star c w ℓ u := by
  classical
  rw [lInfFeasThreshold_def]
  have hmem : w s * |a| ∈ ((Finset.univ \ F_star).filter fun s ↦ ℓ s ≠ ⊥).image
      fun s ↦ w s * |withBotVal (ℓ s)| := by
    refine Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs⟩, by rw [hℓ]; exact WithBot.coe_ne_bot⟩, ?_⟩
    simp [hℓ]
  exact Finset.le_sup' (f := id)
    (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hmem)))

/-- Every `F ∈ ℱ` satisfies `lInfFeasGapTerm F_star c w ℓ u F ≤ lInfFeasThreshold`. -/
theorem lInfFeasGapTerm_le_lInfFeasThreshold {ℱ : Finset (Finset S)} {F_star : Finset S}
    {c w : S → ℝ} {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} {F : Finset S} (hF : F ∈ ℱ) :
    lInfFeasGapTerm F_star c w ℓ u F ≤ lInfFeasThreshold ℱ F_star c w ℓ u := by
  classical
  rw [lInfFeasThreshold_def]
  exact Finset.le_sup' (f := id)
    (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem (lInfFeasGapTerm F_star c w ℓ u) hF)))

/-- At `m = lInfFeasThreshold`, for `s ∈ F*` with finite `u s = b`, `lInfDev ... m s = b`. -/
theorem lInfDev_threshold_eq_u {ℱ : Finset (Finset S)} {F_star : Finset S} {c w : S → ℝ}
    (hw : ∀ s, 0 < w s) {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} (hord : BoundsOrdered ℓ u)
    {s : S} (hs : s ∈ F_star) {b : ℝ} (hu : u s = (b : WithTop ℝ)) :
    lInfDev F_star w ℓ u (lInfFeasThreshold ℱ F_star c w ℓ u) s = b := by
  classical
  rw [lInfDev_def]
  simp only [hs, ↓reduceIte, hu]
  have hle : w s * |b| ≤ lInfFeasThreshold ℱ F_star c w ℓ u :=
    mul_abs_u_le_lInfFeasThreshold hs hu
  have hbx : b ≤ lInfFeasThreshold ℱ F_star c w ℓ u / w s := by
    rw [le_div_iff₀ (hw s), mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_abs_self b) (hw s).le).trans hle
  refine lInfClamp_eq_hi (fun a ha ↦ ?_) hbx
  have h1 := hord s a ha
  rw [hu] at h1
  exact WithTop.coe_le_coe.mp h1

/-- At `m = lInfFeasThreshold`, for `s ∉ F*` with finite `ℓ s = a`, `lInfDev ... m s = a`. -/
theorem lInfDev_threshold_eq_l {ℱ : Finset (Finset S)} {F_star : Finset S} {c w : S → ℝ}
    (hw : ∀ s, 0 < w s) {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} (hord : BoundsOrdered ℓ u)
    {s : S} (hs : s ∉ F_star) {a : ℝ} (hℓ : ℓ s = (a : WithBot ℝ)) :
    lInfDev F_star w ℓ u (lInfFeasThreshold ℱ F_star c w ℓ u) s = a := by
  classical
  rw [lInfDev_def]
  simp only [hs, ↓reduceIte, hℓ]
  have hle : w s * |a| ≤ lInfFeasThreshold ℱ F_star c w ℓ u :=
    mul_abs_l_le_lInfFeasThreshold hs hℓ
  have hxa : -(lInfFeasThreshold ℱ F_star c w ℓ u / w s) ≤ a := by
    rw [neg_le, le_div_iff₀ (hw s), mul_comm]
    exact (mul_le_mul_of_nonneg_left (neg_le_abs a) (hw s).le).trans hle
  exact lInfClamp_eq_lo (hord s a hℓ) hxa

/-- At `m = lInfFeasThreshold`, for `s ∈ F*` with `u s = ⊤`, `lInfDev ... m s ≥ m / w s`. -/
private lemma lInfDev_threshold_ge_of_top {ℱ : Finset (Finset S)} {F_star : Finset S}
    {c w : S → ℝ} {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ}
    {s : S} (hs : s ∈ F_star) (hu : u s = ⊤) :
    lInfFeasThreshold ℱ F_star c w ℓ u / w s ≤
      lInfDev F_star w ℓ u (lInfFeasThreshold ℱ F_star c w ℓ u) s := by
  classical
  rw [lInfDev_def]
  simp only [hs, ↓reduceIte, hu, lInfClamp_def]
  cases hℓ : ℓ s with
  | bot => exact le_rfl
  | coe a =>
    dsimp only
    split_ifs with hlt
    · exact hlt.le
    · exact le_rfl

/-- At `m = lInfFeasThreshold`, for `s ∉ F*` with `ℓ s = ⊥`, `lInfDev ... m s ≤ -m / w s`. -/
private lemma lInfDev_threshold_le_of_bot {ℱ : Finset (Finset S)} {F_star : Finset S}
    {c w : S → ℝ} {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ}
    {s : S} (hs : s ∉ F_star) (hℓ : ℓ s = ⊥) :
    lInfDev F_star w ℓ u (lInfFeasThreshold ℱ F_star c w ℓ u) s ≤
      -(lInfFeasThreshold ℱ F_star c w ℓ u / w s) := by
  classical
  rw [lInfDev_def]
  simp only [hs, ↓reduceIte, hℓ, lInfClamp_def]
  cases hu : u s with
  | top => exact le_rfl
  | coe b =>
    dsimp only
    split_ifs with hlt
    · exact hlt.le
    · exact le_rfl

/-- Under positive weights `w`, the constrained inverse optimization problem `(ℱ, F*, c, w, ℓ, u)`
admits a feasible deviation vector if and only if
`lInfDev F_star w ℓ u (lInfFeasThreshold ℱ F_star c w ℓ u)` is feasible. -/
theorem lInf_feasible_iff_threshold {ℱ : Finset (Finset S)} {F_star : Finset S}
    {c w : S → ℝ} (hw : ∀ s, 0 < w s) {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ} :
    (∃ p, IsFeasibleDeviation ℱ F_star c ℓ u p) ↔
      IsFeasibleDeviation ℱ F_star c ℓ u
        (lInfDev F_star w ℓ u (lInfFeasThreshold ℱ F_star c w ℓ u)) := by
  classical
  constructor
  · rintro ⟨p, hp⟩
    have hord : BoundsOrdered ℓ u := boundsOrdered_iff_exists_isWithinBounds.mpr ⟨p, hp.2⟩
    set m := lInfFeasThreshold ℱ F_star c w ℓ u
    refine ⟨⟨hp.1.1, fun F hF ↦ ?_⟩, lInfDev_isWithinBounds hord m⟩
    rw [← sub_nonpos, setCost_sub_diff]
    have hsplit_u : setCost (lInfDev F_star w ℓ u m) (F_star \ F) =
        ∑ s ∈ (F_star \ F).filter (fun s ↦ u s ≠ ⊤), lInfDev F_star w ℓ u m s +
          ∑ s ∈ (F_star \ F).filter (fun s ↦ u s = ⊤), lInfDev F_star w ℓ u m s := by
      rw [setCost_def, ← Finset.sum_filter_add_sum_filter_not (F_star \ F) (fun s ↦ u s ≠ ⊤)]
      simp only [not_not]
    have hsplit_l : setCost (lInfDev F_star w ℓ u m) (F \ F_star) =
        ∑ s ∈ (F \ F_star).filter (fun s ↦ ℓ s ≠ ⊥), lInfDev F_star w ℓ u m s +
          ∑ s ∈ (F \ F_star).filter (fun s ↦ ℓ s = ⊥), lInfDev F_star w ℓ u m s := by
      rw [setCost_def, ← Finset.sum_filter_add_sum_filter_not (F \ F_star) (fun s ↦ ℓ s ≠ ⊥)]
      simp only [not_not]
    have hfin_u : ∑ s ∈ (F_star \ F).filter (fun s ↦ u s ≠ ⊤), lInfDev F_star w ℓ u m s =
        ∑ s ∈ (F_star \ F).filter (fun s ↦ u s ≠ ⊤), withTopVal (u s) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have ⟨hsd, hne⟩ := Finset.mem_filter.mp hs
      cases hu : u s with
      | top => exact (hne hu).elim
      | coe b =>
        simpa [hu] using lInfDev_threshold_eq_u hw hord (Finset.mem_sdiff.mp hsd).1 hu
    have hfin_l : ∑ s ∈ (F \ F_star).filter (fun s ↦ ℓ s ≠ ⊥), lInfDev F_star w ℓ u m s =
        ∑ s ∈ (F \ F_star).filter (fun s ↦ ℓ s ≠ ⊥), withBotVal (ℓ s) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have ⟨hsd, hne⟩ := Finset.mem_filter.mp hs
      cases hℓ : ℓ s with
      | bot => exact (hne hℓ).elim
      | coe a =>
        simpa [hℓ] using lInfDev_threshold_eq_l hw hord (Finset.mem_sdiff.mp hsd).2 hℓ
    have hinf_u : m * (∑ s ∈ (F_star \ F).filter (fun s ↦ u s = ⊤), (w s)⁻¹) ≤
        ∑ s ∈ (F_star \ F).filter (fun s ↦ u s = ⊤), lInfDev F_star w ℓ u m s := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have ⟨hsd, hu⟩ := Finset.mem_filter.mp hs
      rw [← div_eq_mul_inv]
      exact lInfDev_threshold_ge_of_top (Finset.mem_sdiff.mp hsd).1 hu
    have hinf_l : ∑ s ∈ (F \ F_star).filter (fun s ↦ ℓ s = ⊥), lInfDev F_star w ℓ u m s ≤
        -(m * (∑ s ∈ (F \ F_star).filter (fun s ↦ ℓ s = ⊥), (w s)⁻¹)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have ⟨hsd, hℓ⟩ := Finset.mem_filter.mp hs
      rw [← div_eq_mul_inv]
      exact lInfDev_threshold_le_of_bot (Finset.mem_sdiff.mp hsd).2 hℓ
    set denom := (∑ s ∈ (F_star \ F).filter (fun s ↦ u s = ⊤), (w s)⁻¹) +
      (∑ s ∈ (F \ F_star).filter (fun s ↦ ℓ s = ⊥), (w s)⁻¹)
    by_cases hdenom : denom = 0
    · have hsum1_nonneg : 0 ≤ ∑ s ∈ (F_star \ F).filter (fun s ↦ u s = ⊤), (w s)⁻¹ :=
        Finset.sum_nonneg fun s _ ↦ inv_nonneg.mpr (hw s).le
      have hsum2_nonneg : 0 ≤ ∑ s ∈ (F \ F_star).filter (fun s ↦ ℓ s = ⊥), (w s)⁻¹ :=
        Finset.sum_nonneg fun s _ ↦ inv_nonneg.mpr (hw s).le
      have hsum1_zero : ∑ s ∈ (F_star \ F).filter (fun s ↦ u s = ⊤), (w s)⁻¹ = 0 := by linarith
      have hsum2_zero : ∑ s ∈ (F \ F_star).filter (fun s ↦ ℓ s = ⊥), (w s)⁻¹ = 0 := by linarith
      have hemp_u : (F_star \ F).filter (fun s ↦ u s = ⊤) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro s hs
        have hpos : 0 < ∑ x ∈ (F_star \ F).filter (fun s ↦ u s = ⊤), (w x)⁻¹ :=
          Finset.sum_pos (fun x _ ↦ inv_pos.mpr (hw x)) ⟨s, hs⟩
        linarith
      have hemp_l : (F \ F_star).filter (fun s ↦ ℓ s = ⊥) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro s hs
        have hpos : 0 < ∑ x ∈ (F \ F_star).filter (fun s ↦ ℓ s = ⊥), (w x)⁻¹ :=
          Finset.sum_pos (fun x _ ↦ inv_pos.mpr (hw x)) ⟨s, hs⟩
        linarith
      have hall_u : (F_star \ F).filter (fun s ↦ u s ≠ ⊤) = F_star \ F := by
        ext s
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hs hu
        have hmem : s ∈ (F_star \ F).filter (fun s ↦ u s = ⊤) := Finset.mem_filter.mpr ⟨hs, hu⟩
        rw [hemp_u] at hmem
        exact Finset.notMem_empty s hmem
      have hall_l : (F \ F_star).filter (fun s ↦ ℓ s ≠ ⊥) = F \ F_star := by
        ext s
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hs hℓ
        have hmem : s ∈ (F \ F_star).filter (fun s ↦ ℓ s = ⊥) := Finset.mem_filter.mpr ⟨hs, hℓ⟩
        rw [hemp_l] at hmem
        exact Finset.notMem_empty s hmem
      have hpu : setCost p (F_star \ F) ≤ ∑ s ∈ F_star \ F, withTopVal (u s) := by
        rw [setCost_def]
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have hs_filt : s ∈ (F_star \ F).filter (fun s ↦ u s ≠ ⊤) := by rwa [hall_u]
        have hne : u s ≠ ⊤ := (Finset.mem_filter.mp hs_filt).2
        cases hu : u s with
        | top => exact (hne hu).elim
        | coe b =>
          have h1 := (hp.2 s).2
          rw [hu] at h1
          simpa [hu] using WithTop.coe_le_coe.mp h1
      have hpl : ∑ s ∈ F \ F_star, withBotVal (ℓ s) ≤ setCost p (F \ F_star) := by
        rw [setCost_def]
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have hs_filt : s ∈ (F \ F_star).filter (fun s ↦ ℓ s ≠ ⊥) := by rwa [hall_l]
        have hne : ℓ s ≠ ⊥ := (Finset.mem_filter.mp hs_filt).2
        cases hℓ : ℓ s with
        | bot => exact (hne hℓ).elim
        | coe a =>
          have h1 := (hp.2 s).1
          rw [hℓ] at h1
          simpa [hℓ] using WithBot.coe_le_coe.mp h1
      have hp_le : setCost (c - p) F_star - setCost (c - p) F ≤ 0 :=
        sub_nonpos.mpr (hp.1.2 F hF)
      rw [setCost_sub_diff] at hp_le
      rw [hsplit_u, hsplit_l, hfin_u, hfin_l, hemp_u, hemp_l, hall_u, hall_l,
        Finset.sum_empty, add_zero, add_zero]
      linarith
    · have hdenom_pos : 0 < denom := by
        have hnonneg : 0 ≤ denom := add_nonneg
          (Finset.sum_nonneg fun s _ ↦ inv_nonneg.mpr (hw s).le)
          (Finset.sum_nonneg fun s _ ↦ inv_nonneg.mpr (hw s).le)
        exact lt_of_le_of_ne hnonneg (Ne.symm hdenom)
      have hm3 : lInfFeasGapTerm F_star c w ℓ u F ≤ m :=
        lInfFeasGapTerm_le_lInfFeasThreshold hF
      have hmul := mul_le_mul_of_nonneg_left hm3 hdenom_pos.le
      rw [lInfFeasGapTerm_def, lInfInvWeight_def] at hmul
      have hcancel : denom * (denom⁻¹ * (setCost c F_star - setCost c F
          - (∑ s ∈ (F_star \ F).filter (fun s ↦ u s ≠ ⊤), withTopVal (u s))
          + (∑ s ∈ (F \ F_star).filter (fun s ↦ ℓ s ≠ ⊥), withBotVal (ℓ s)))) =
          setCost c F_star - setCost c F
            - (∑ s ∈ (F_star \ F).filter (fun s ↦ u s ≠ ⊤), withTopVal (u s))
            + (∑ s ∈ (F \ F_star).filter (fun s ↦ ℓ s ≠ ⊥), withBotVal (ℓ s)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hdenom_pos.ne', one_mul]
      rw [hcancel] at hmul
      rw [hsplit_u, hsplit_l, hfin_u, hfin_l]
      have hmd : m * denom =
          m * (∑ s ∈ (F_star \ F).filter (fun s ↦ u s = ⊤), (w s)⁻¹) +
            m * (∑ s ∈ (F \ F_star).filter (fun s ↦ ℓ s = ⊥), (w s)⁻¹) := mul_add m _ _
      linarith
  · intro h
    exact ⟨_, h⟩

end LInfFeasibility

section LInfMinMaxBasic

variable {S : Type*}

/-- Min-max threshold
`max ({0} ∪ {(cʲ(F*) - cʲ(F)) / (1/w)(F* ∆ F) | j ∈ ι, F ∈ ℱ, F ≠ F*})` for the unconstrained
multiple-cost weighted `ℓ_∞`-norm inverse optimization problem. -/
noncomputable def lInfMinMaxValue {ι : Type*} [Fintype ι] (ℱ : Finset (Finset S))
    (F_star : Finset S) (cs : ι → S → ℝ) (w : S → ℝ) : ℝ := by
  classical
  let pairs := (Finset.univ : Finset ι) ×ˢ (ℱ.filter fun F ↦ F ≠ F_star)
  exact (insert (0 : ℝ) (pairs.image fun p ↦
    (setCost (cs p.1) F_star - setCost (cs p.1) p.2) / invWeightSum w (F_star ∆ p.2))).sup'
    (Finset.insert_nonempty 0 _) id

/-- Definitional formula for `lInfMinMaxValue`. -/
theorem lInfMinMaxValue_def {ι : Type*} [Fintype ι] (ℱ : Finset (Finset S))
    (F_star : Finset S) (cs : ι → S → ℝ) (w : S → ℝ) :
    lInfMinMaxValue ℱ F_star cs w =
      by
        classical
        let pairs := (Finset.univ : Finset ι) ×ˢ (ℱ.filter fun F ↦ F ≠ F_star)
        exact (insert (0 : ℝ) (pairs.image fun p ↦
          (setCost (cs p.1) F_star - setCost (cs p.1) p.2) / invWeightSum w (F_star ∆ p.2))).sup'
          (Finset.insert_nonempty 0 _) id := rfl

/-- `0 ≤ lInfMinMaxValue`. -/
theorem lInfMinMaxValue_nonneg {ι : Type*} [Fintype ι] (ℱ : Finset (Finset S))
    (F_star : Finset S) (cs : ι → S → ℝ) (w : S → ℝ) :
    0 ≤ lInfMinMaxValue ℱ F_star cs w := by
  classical
  rw [lInfMinMaxValue_def]
  exact Finset.le_sup' (f := id) (Finset.mem_insert_self 0 _)

/-- Each ratio `(cʲ(F*) - cʲ(F)) / (1/w)(F* ∆ F)` for `F ∈ ℱ, F ≠ F*` is at most
`lInfMinMaxValue`. -/
theorem ratio_le_lInfMinMaxValue [DecidableEq S] {ι : Type*} [Fintype ι] {ℱ : Finset (Finset S)}
    {F_star : Finset S} {cs : ι → S → ℝ} {w : S → ℝ} (j : ι) {F : Finset S}
    (hF : F ∈ ℱ) (hne : F ≠ F_star) :
    (setCost (cs j) F_star - setCost (cs j) F) / invWeightSum w (F_star ∆ F) ≤
      lInfMinMaxValue ℱ F_star cs w := by
  have heq : F_star ∆ F =
      @symmDiff (Finset S) (@Finset.instMax S (Classical.decEq S))
        (@Finset.instSDiff S (Classical.decEq S)) F_star F := by
    ext s
    simp only [Finset.mem_symmDiff]
  rw [heq, lInfMinMaxValue_def]
  dsimp only
  classical
  refine Finset.le_sup' (f := id)
    (Finset.mem_insert_of_mem (b := (0 : ℝ)) (Finset.mem_image.mpr ?_))
  refine ⟨(j, F), Finset.mem_product.mpr ⟨Finset.mem_univ j, by simp [hF, hne]⟩, ?_⟩
  rfl

end LInfMinMaxBasic

section LInfMinMax

variable {S : Type*} [Fintype S]

/-- Unconstrained multiple-cost min-max characterization under the weighted `ℓ_∞`-norm objective:
when `F* ∈ ℱ` and `w` is positive,
`lInfDev F_star w (fun _ ↦ ⊥) (fun _ ↦ ⊤) (lInfMinMaxValue ℱ F_star cs w)` is an optimal
deviation vector, and the minimum weighted `ℓ_∞`-norm over all feasible deviation vectors equals
`lInfMinMaxValue ℱ F_star cs w`. -/
theorem lInf_minmax_theorem {ι : Type*} [Fintype ι] {ℱ : Finset (Finset S)} {F_star : Finset S}
    (hF_star : F_star ∈ ℱ) {cs : ι → S → ℝ} {w : S → ℝ} (hw : ∀ s, 0 < w s) :
    let d := lInfMinMaxValue ℱ F_star cs w
    IsMultiLInfOptimal ℱ F_star cs w (fun _ ↦ ⊥) (fun _ ↦ ⊤)
      (lInfDev F_star w (fun _ ↦ ⊥) (fun _ ↦ ⊤) d) ∧
    IsLeast {r : ℝ | ∃ p, IsMultiFeasibleDeviation ℱ F_star cs (fun _ ↦ ⊥) (fun _ ↦ ⊤) p ∧
      weightedLInfNorm w p = r} d := by
  classical
  set d := lInfMinMaxValue ℱ F_star cs w
  set p_d := lInfDev F_star w (fun _ ↦ ⊥) (fun _ ↦ ⊤) d
  have hd0 : 0 ≤ d := lInfMinMaxValue_nonneg ℱ F_star cs w
  have hp_feas : IsMultiFeasibleDeviation ℱ F_star cs (fun _ ↦ ⊥) (fun _ ↦ ⊤) p_d := by
    refine ⟨fun j ↦ ⟨hF_star, fun F hF ↦ ?_⟩, isWithinBounds_bot_top p_d⟩
    by_cases hEq : F = F_star
    · rw [hEq]
    · rw [← sub_nonpos, setCost_sub_diff]
      have hsym_ne : (F_star ∆ F).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        exact hEq (symmDiff_eq_bot.mp hemp).symm
      have hpos : 0 < invWeightSum w (F_star ∆ F) := invWeightSum_pos hw hsym_ne
      have hratio : (setCost (cs j) F_star - setCost (cs j) F) / invWeightSum w (F_star ∆ F) ≤ d :=
        ratio_le_lInfMinMaxValue j hF hEq
      have hmul : setCost (cs j) F_star - setCost (cs j) F ≤ d * invWeightSum w (F_star ∆ F) :=
        (div_le_iff₀ hpos).mp hratio
      have hu : setCost p_d (F_star \ F) = d * invWeightSum w (F_star \ F) := by
        rw [setCost_def, invWeightSum_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsF : s ∈ F_star := (Finset.mem_sdiff.mp hs).1
        change lInfDev F_star w (fun _ ↦ ⊥) (fun _ ↦ ⊤) d s = _
        rw [lInfDev_bot_top]
        simp [hsF, div_eq_mul_inv]
      have hl : setCost p_d (F \ F_star) = -(d * invWeightSum w (F \ F_star)) := by
        rw [setCost_def, invWeightSum_def, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsF : s ∉ F_star := (Finset.mem_sdiff.mp hs).2
        change lInfDev F_star w (fun _ ↦ ⊥) (fun _ ↦ ⊤) d s = _
        rw [lInfDev_bot_top]
        simp [hsF, div_eq_mul_inv]
      rw [hu, hl, invWeightSum_symmDiff] at *
      linarith
  have hd_le : ∀ q, IsMultiFeasibleDeviation ℱ F_star cs (fun _ ↦ ⊥) (fun _ ↦ ⊤) q →
      d ≤ weightedLInfNorm w q := by
    intro q hq
    rw [show d = lInfMinMaxValue ℱ F_star cs w from rfl, lInfMinMaxValue_def, Finset.sup'_le_iff]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
      Finset.mem_filter, true_and, id_eq] at hx ⊢
    rcases hx with rfl | ⟨⟨j, F⟩, ⟨hF, hne⟩, rfl⟩
    · exact weightedLInfNorm_nonneg w q
    · have hsym_ne : (F_star ∆ F).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        exact hne (symmDiff_eq_bot.mp hemp).symm
      have hpos : 0 < invWeightSum w (F_star ∆ F) := invWeightSum_pos hw hsym_ne
      rw [div_le_iff₀ hpos]
      have hq_le : setCost (cs j - q) F_star - setCost (cs j - q) F ≤ 0 :=
        sub_nonpos.mpr ((hq.1 j).2 F hF)
      rw [setCost_sub_diff] at hq_le
      have hu : setCost q (F_star \ F) ≤ weightedLInfNorm w q * invWeightSum w (F_star \ F) := by
        rw [setCost_def, invWeightSum_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun s _ ↦ ?_
        rw [← div_eq_mul_inv]
        exact (abs_le.mp (abs_le_weightedLInfNorm_div hw q s)).2
      have hl : -(weightedLInfNorm w q * invWeightSum w (F \ F_star)) ≤ setCost q (F \ F_star) := by
        rw [setCost_def, invWeightSum_def, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun s _ ↦ ?_
        rw [← div_eq_mul_inv]
        exact (abs_le.mp (abs_le_weightedLInfNorm_div hw q s)).1
      rw [invWeightSum_symmDiff]
      linarith
  have hnorm_pd : weightedLInfNorm w p_d = d :=
    le_antisymm (weightedLInfNorm_lInfDev_bot_top_le hw hd0) (hd_le p_d hp_feas)
  refine ⟨⟨hp_feas, fun q hq ↦ hnorm_pd.le.trans (hd_le q hq)⟩, ?_, ?_⟩
  · exact ⟨p_d, hp_feas, hnorm_pd⟩
  · rintro r ⟨q, hq, rfl⟩
    exact hd_le q hq

end LInfMinMax

section UnweightedIntegrality

variable {S : Type*} [Fintype S]

/-- For unit weights `w ≡ 1` and integer-valued finite bounds `ℓ` and `u`, if
`lInfDev F_star (fun _ ↦ 1) ℓ u δ` is optimal for some `δ ≥ 0`, then rounding the threshold up to
`⌈δ⌉` yields a feasible integer-valued deviation vector `p_int` whose weighted `ℓ_∞`-norm is at
most that of every feasible integer-valued deviation vector `q`. -/
theorem lInfDev_unweighted_ceil_integral_optimal {ℱ : Finset (Finset S)} {F_star : Finset S}
    {c : S → ℝ} {ℓ : S → WithBot ℝ} {u : S → WithTop ℝ}
    (hℓ : ∀ s, ∀ a : ℝ, ℓ s = (a : WithBot ℝ) → ∃ z : ℤ, a = z)
    (hu : ∀ s, ∀ b : ℝ, u s = (b : WithTop ℝ) → ∃ z : ℤ, b = z)
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hopt : IsLInfOptimal ℱ F_star c (fun _ ↦ 1) ℓ u (lInfDev F_star (fun _ ↦ 1) ℓ u δ)) :
    let p_int := lInfDev F_star (fun _ ↦ 1) ℓ u (⌈δ⌉ : ℝ)
    IsFeasibleDeviation ℱ F_star c ℓ u p_int ∧
      (∀ s, ∃ z : ℤ, p_int s = z) ∧
      ∀ q, IsFeasibleDeviation ℱ F_star c ℓ u q → (∀ s, ∃ z : ℤ, q s = z) →
        weightedLInfNorm (fun _ ↦ 1) p_int ≤ weightedLInfNorm (fun _ ↦ 1) q := by
  classical
  set w : S → ℝ := fun _ ↦ 1
  have hw : ∀ s : S, 0 < w s := fun _ ↦ zero_lt_one
  set p_int := lInfDev F_star w ℓ u (⌈δ⌉ : ℝ)
  have hfeas : IsFeasibleDeviation ℱ F_star c ℓ u p_int :=
    lInfDev_feasible_of_le hw hopt.1 (Int.le_ceil δ)
  have hint : ∀ s, ∃ z : ℤ, p_int s = z := fun s ↦ by
    have hclamp_int : ∀ x : ℤ, ∃ z : ℤ, lInfClamp (ℓ s) (u s) (x : ℝ) = z := fun x ↦ by
      rw [lInfClamp_def]
      cases h1 : ℓ s with
      | bot =>
        cases h2 : u s with
        | top => exact ⟨x, rfl⟩
        | coe b =>
          dsimp only
          split_ifs
          · exact hu s b h2
          · exact ⟨x, rfl⟩
      | coe a =>
        dsimp only
        split_ifs
        · exact hℓ s a h1
        · cases h2 : u s with
          | top => exact ⟨x, rfl⟩
          | coe b =>
            dsimp only
            split_ifs
            · exact hu s b h2
            · exact ⟨x, rfl⟩
    rw [show p_int s = lInfDev F_star w ℓ u (⌈δ⌉ : ℝ) s from rfl, lInfDev_def]
    split_ifs
    · simpa [w] using hclamp_int ⌈δ⌉
    · simpa [w] using hclamp_int (-⌈δ⌉)
  refine ⟨hfeas, hint, fun q hq hq_int ↦ ?_⟩
  have hq_norm_int : ∃ z : ℤ, weightedLInfNorm w q = z := by
    rw [weightedLInfNorm_def]
    let A := insert (0 : ℝ) (Finset.univ.image fun s ↦ w s * |q s|)
    obtain ⟨x, hxA, hxmax⟩ := Finset.exists_max_image A id (Finset.insert_nonempty 0 _)
    have heq : A.sup' (Finset.insert_nonempty 0 _) id = x := le_antisymm
      (Finset.sup'_le _ id fun y hy ↦ hxmax y hy) (Finset.le_sup' (f := id) hxA)
    rw [heq]
    simp only [A, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hxA
    rcases hxA with rfl | ⟨s, rfl⟩
    · exact ⟨0, by simp⟩
    · obtain ⟨z, hz⟩ := hq_int s
      exact ⟨|z|, by simp [w, hz]⟩
  have hp_norm_le_q : weightedLInfNorm w (lInfDev F_star w ℓ u δ) ≤ weightedLInfNorm w q :=
    hopt.2 q hq
  rw [weightedLInfNorm_le_iff]
  refine ⟨weightedLInfNorm_nonneg w q, fun s ↦ ?_⟩
  simp only [w, one_mul]
  have hceil_nonneg : (0 : ℝ) ≤ (⌈δ⌉ : ℝ) := hδ0.trans (Int.le_ceil δ)
  by_cases hs : s ∈ F_star
  · have hpx : lInfDev F_star w ℓ u δ s = lInfClamp (ℓ s) (u s) δ := by
      simp [lInfDev_def, hs, w]
    have hpy : p_int s = lInfClamp (ℓ s) (u s) (⌈δ⌉ : ℝ) := by
      simp [p_int, lInfDev_def, hs, w]
    rw [hpy]
    have hpx_le : |lInfClamp (ℓ s) (u s) δ| ≤ weightedLInfNorm w q := by
      rw [← hpx]
      have h1 : |lInfDev F_star w ℓ u δ s| ≤ weightedLInfNorm w (lInfDev F_star w ℓ u δ) := by
        simpa [w] using mul_abs_le_weightedLInfNorm w (lInfDev F_star w ℓ u δ) s
      exact h1.trans hp_norm_le_q
    rw [lInfClamp_def]
    cases h1 : ℓ s with
    | bot =>
      cases h2 : u s with
      | top =>
        have hpx' : lInfClamp (ℓ s) (u s) δ = δ := by simp [lInfClamp_def, h1, h2]
        rw [hpx', abs_of_nonneg hδ0] at hpx_le
        obtain ⟨zq, hzq⟩ := hq_norm_int
        rw [hzq] at hpx_le ⊢
        rw [abs_of_nonneg hceil_nonneg]
        exact_mod_cast Int.ceil_le.mpr hpx_le
      | coe b =>
        dsimp only
        split_ifs with hlt
        · obtain ⟨zb, hzb⟩ := hu s b h2
          have hzb_lt : zb < ⌈δ⌉ := by
            have : (zb : ℝ) < (⌈δ⌉ : ℝ) := hzb ▸ hlt
            exact_mod_cast this
          have hle_δ : b ≤ δ := by
            rw [hzb]
            have h1' : (zb : ℝ) ≤ (⌈δ⌉ - 1 : ℤ) := by
              exact_mod_cast Int.le_sub_one_of_lt hzb_lt
            have h2' : (⌈δ⌉ : ℝ) - 1 < δ := by linarith [Int.ceil_lt_add_one δ]
            push_cast at h1'
            linarith
          have hpx' : lInfClamp (ℓ s) (u s) δ = b := by
            rw [h1, h2]
            exact lInfClamp_eq_hi (fun _ h ↦ (WithBot.bot_ne_coe h).elim) hle_δ
          rwa [hpx'] at hpx_le
        · have hle_b : δ ≤ b := (Int.le_ceil δ).trans (not_lt.mp hlt)
          have hpx' : lInfClamp (ℓ s) (u s) δ = δ := by
            rw [h1, h2]
            exact lInfClamp_eq_self bot_le (WithTop.coe_le_coe.mpr hle_b)
          rw [hpx', abs_of_nonneg hδ0] at hpx_le
          obtain ⟨zq, hzq⟩ := hq_norm_int
          rw [hzq] at hpx_le ⊢
          rw [abs_of_nonneg hceil_nonneg]
          exact_mod_cast Int.ceil_le.mpr hpx_le
    | coe a =>
      dsimp only
      split_ifs with hlt
      · have hδ_lt : δ < a := (Int.le_ceil δ).trans_lt hlt
        have hpx' : lInfClamp (ℓ s) (u s) δ = a := by
          rw [h1]
          have hord : (a : WithTop ℝ) ≤ u s :=
            (boundsOrdered_iff_exists_isWithinBounds.mpr ⟨q, hq.2⟩) s a h1
          exact lInfClamp_eq_lo hord hδ_lt.le
        rwa [hpx'] at hpx_le
      · cases h2 : u s with
        | top =>
          by_cases haδ : a ≤ δ
          · have hpx' : lInfClamp (ℓ s) (u s) δ = δ := by
              rw [h1, h2]
              exact lInfClamp_eq_self (WithBot.coe_le_coe.mpr haδ) le_top
            rw [hpx', abs_of_nonneg hδ0] at hpx_le
            obtain ⟨zq, hzq⟩ := hq_norm_int
            rw [hzq] at hpx_le ⊢
            rw [abs_of_nonneg hceil_nonneg]
            exact_mod_cast Int.ceil_le.mpr hpx_le
          · push Not at haδ
            obtain ⟨za, hza⟩ := hℓ s a h1
            have hza_ge : ⌈δ⌉ ≤ za := Int.ceil_le.mpr (hza ▸ haδ.le)
            have hza_le : za ≤ ⌈δ⌉ := by
              have : (za : ℝ) ≤ (⌈δ⌉ : ℝ) := hza ▸ not_lt.mp hlt
              exact_mod_cast this
            have ha_eq : a = (⌈δ⌉ : ℝ) := by rw [hza, le_antisymm hza_le hza_ge]
            have hpx' : lInfClamp (ℓ s) (u s) δ = a := by
              rw [h1, h2]
              exact lInfClamp_eq_lo le_top haδ.le
            rwa [hpx', ha_eq] at hpx_le
        | coe b =>
          dsimp only
          split_ifs with hlt2
          · obtain ⟨zb, hzb⟩ := hu s b h2
            have hzb_lt : zb < ⌈δ⌉ := by
              have : (zb : ℝ) < (⌈δ⌉ : ℝ) := hzb ▸ hlt2
              exact_mod_cast this
            have hle_δ : b ≤ δ := by
              rw [hzb]
              have h1' : (zb : ℝ) ≤ (⌈δ⌉ - 1 : ℤ) := by
                exact_mod_cast Int.le_sub_one_of_lt hzb_lt
              have h2' : (⌈δ⌉ : ℝ) - 1 < δ := by linarith [Int.ceil_lt_add_one δ]
              push_cast at h1'
              linarith
            have hpx' : lInfClamp (ℓ s) (u s) δ = b := by
              rw [h1, h2]
              refine lInfClamp_eq_hi (fun a' ha' ↦ ?_) hle_δ
              have hord := (boundsOrdered_iff_exists_isWithinBounds.mpr ⟨q, hq.2⟩) s a' (h1 ▸ ha')
              rw [h2] at hord
              exact WithTop.coe_le_coe.mp hord
            rwa [hpx'] at hpx_le
          · by_cases haδ : a ≤ δ
            · have hle_b : δ ≤ b := (Int.le_ceil δ).trans (not_lt.mp hlt2)
              have hpx' : lInfClamp (ℓ s) (u s) δ = δ := by
                rw [h1, h2]
                exact lInfClamp_eq_self (WithBot.coe_le_coe.mpr haδ)
                  (WithTop.coe_le_coe.mpr hle_b)
              rw [hpx', abs_of_nonneg hδ0] at hpx_le
              obtain ⟨zq, hzq⟩ := hq_norm_int
              rw [hzq] at hpx_le ⊢
              rw [abs_of_nonneg hceil_nonneg]
              exact_mod_cast Int.ceil_le.mpr hpx_le
            · push Not at haδ
              obtain ⟨za, hza⟩ := hℓ s a h1
              have hza_ge : ⌈δ⌉ ≤ za := Int.ceil_le.mpr (hza ▸ haδ.le)
              have hza_le : za ≤ ⌈δ⌉ := by
                have : (za : ℝ) ≤ (⌈δ⌉ : ℝ) := hza ▸ not_lt.mp hlt
                exact_mod_cast this
              have ha_eq : a = (⌈δ⌉ : ℝ) := by rw [hza, le_antisymm hza_le hza_ge]
              have hpx' : lInfClamp (ℓ s) (u s) δ = a := by
                rw [h1, h2]
                have hord := (boundsOrdered_iff_exists_isWithinBounds.mpr ⟨q, hq.2⟩) s a h1
                rw [h2] at hord
                exact lInfClamp_eq_lo hord haδ.le
              rwa [hpx', ha_eq] at hpx_le
  · have hpx : lInfDev F_star w ℓ u δ s = lInfClamp (ℓ s) (u s) (-δ) := by
      simp [lInfDev_def, hs, w]
    have hpy : p_int s = lInfClamp (ℓ s) (u s) (-(⌈δ⌉ : ℝ)) := by
      simp [p_int, lInfDev_def, hs, w]
    rw [hpy]
    have hpx_le : |lInfClamp (ℓ s) (u s) (-δ)| ≤ weightedLInfNorm w q := by
      rw [← hpx]
      have h1 : |lInfDev F_star w ℓ u δ s| ≤ weightedLInfNorm w (lInfDev F_star w ℓ u δ) := by
        simpa [w] using mul_abs_le_weightedLInfNorm w (lInfDev F_star w ℓ u δ) s
      exact h1.trans hp_norm_le_q
    rw [lInfClamp_def]
    cases h1 : ℓ s with
    | bot =>
      cases h2 : u s with
      | top =>
        have hpx' : lInfClamp (ℓ s) (u s) (-δ) = -δ := by simp [lInfClamp_def, h1, h2]
        rw [hpx', abs_neg, abs_of_nonneg hδ0] at hpx_le
        obtain ⟨zq, hzq⟩ := hq_norm_int
        rw [hzq] at hpx_le ⊢
        rw [abs_neg, abs_of_nonneg hceil_nonneg]
        exact_mod_cast Int.ceil_le.mpr hpx_le
      | coe b =>
        dsimp only
        split_ifs with hlt
        · have hle_δ : b ≤ -δ := (lt_of_lt_of_le hlt (neg_le_neg (Int.le_ceil δ))).le
          have hpx' : lInfClamp (ℓ s) (u s) (-δ) = b := by
            rw [h1, h2]
            exact lInfClamp_eq_hi (fun _ h ↦ (WithBot.bot_ne_coe h).elim) hle_δ
          rwa [hpx'] at hpx_le
        · by_cases hδb : -δ ≤ b
          · have hpx' : lInfClamp (ℓ s) (u s) (-δ) = -δ := by
              rw [h1, h2]
              exact lInfClamp_eq_self bot_le (WithTop.coe_le_coe.mpr hδb)
            rw [hpx', abs_neg, abs_of_nonneg hδ0] at hpx_le
            obtain ⟨zq, hzq⟩ := hq_norm_int
            rw [hzq] at hpx_le ⊢
            rw [abs_neg, abs_of_nonneg hceil_nonneg]
            exact_mod_cast Int.ceil_le.mpr hpx_le
          · push Not at hδb
            obtain ⟨zb, hzb⟩ := hu s b h2
            have hzb_le : zb ≤ -⌈δ⌉ := by
              have htmp : δ ≤ ((-zb : ℤ) : ℝ) := by push_cast; linarith
              have hceil := Int.ceil_le.mpr htmp
              omega
            have hzb_ge : -⌈δ⌉ ≤ zb := by
              have : (-(⌈δ⌉ : ℤ) : ℝ) ≤ (zb : ℝ) := by linarith [not_lt.mp hlt]
              exact_mod_cast this
            have hb_eq : b = -(⌈δ⌉ : ℝ) := by
              rw [hzb, le_antisymm hzb_le hzb_ge]
              push_cast; ring
            have hpx' : lInfClamp (ℓ s) (u s) (-δ) = b := by
              rw [h1, h2]
              exact lInfClamp_eq_hi (fun _ h ↦ (WithBot.bot_ne_coe h).elim) hδb.le
            rwa [hpx', hb_eq] at hpx_le
    | coe a =>
      dsimp only
      split_ifs with hlt
      · obtain ⟨za, hza⟩ := hℓ s a h1
        have hza_gt : -⌈δ⌉ < za := by
          have : (-(⌈δ⌉ : ℤ) : ℝ) < (za : ℝ) := by linarith
          exact_mod_cast this
        have hle_a : -δ ≤ a := by
          rw [hza]
          have h1' : ((-⌈δ⌉ + 1 : ℤ) : ℝ) ≤ (za : ℝ) := by exact_mod_cast hza_gt
          have h2' : (⌈δ⌉ : ℝ) - 1 < δ := by linarith [Int.ceil_lt_add_one δ]
          push_cast at h1'
          linarith
        have hpx' : lInfClamp (ℓ s) (u s) (-δ) = a := by
          rw [h1]
          have hord := (boundsOrdered_iff_exists_isWithinBounds.mpr ⟨q, hq.2⟩) s a h1
          exact lInfClamp_eq_lo hord hle_a
        rwa [hpx'] at hpx_le
      · cases h2 : u s with
        | top =>
          have ha_le : a ≤ -δ := (not_lt.mp hlt).trans (neg_le_neg (Int.le_ceil δ))
          have hpx' : lInfClamp (ℓ s) (u s) (-δ) = -δ := by
            rw [h1, h2]
            exact lInfClamp_eq_self (WithBot.coe_le_coe.mpr ha_le) le_top
          rw [hpx', abs_neg, abs_of_nonneg hδ0] at hpx_le
          obtain ⟨zq, hzq⟩ := hq_norm_int
          rw [hzq] at hpx_le ⊢
          rw [abs_neg, abs_of_nonneg hceil_nonneg]
          exact_mod_cast Int.ceil_le.mpr hpx_le
        | coe b =>
          dsimp only
          split_ifs with hlt2
          · have hle_δ : b ≤ -δ := (lt_of_lt_of_le hlt2 (neg_le_neg (Int.le_ceil δ))).le
            have hpx' : lInfClamp (ℓ s) (u s) (-δ) = b := by
              rw [h1, h2]
              refine lInfClamp_eq_hi (fun a' ha' ↦ ?_) hle_δ
              have hord := (boundsOrdered_iff_exists_isWithinBounds.mpr ⟨q, hq.2⟩) s a' (h1 ▸ ha')
              rw [h2] at hord
              exact WithTop.coe_le_coe.mp hord
            rwa [hpx'] at hpx_le
          · by_cases hδb : -δ ≤ b
            · have ha_le : a ≤ -δ := (not_lt.mp hlt).trans (neg_le_neg (Int.le_ceil δ))
              have hpx' : lInfClamp (ℓ s) (u s) (-δ) = -δ := by
                rw [h1, h2]
                exact lInfClamp_eq_self (WithBot.coe_le_coe.mpr ha_le)
                  (WithTop.coe_le_coe.mpr hδb)
              rw [hpx', abs_neg, abs_of_nonneg hδ0] at hpx_le
              obtain ⟨zq, hzq⟩ := hq_norm_int
              rw [hzq] at hpx_le ⊢
              rw [abs_neg, abs_of_nonneg hceil_nonneg]
              exact_mod_cast Int.ceil_le.mpr hpx_le
            · push Not at hδb
              obtain ⟨zb, hzb⟩ := hu s b h2
              have hzb_le : zb ≤ -⌈δ⌉ := by
                have htmp : δ ≤ ((-zb : ℤ) : ℝ) := by push_cast; linarith
                have hceil := Int.ceil_le.mpr htmp
                omega
              have hzb_ge : -⌈δ⌉ ≤ zb := by
                have : (-(⌈δ⌉ : ℤ) : ℝ) ≤ (zb : ℝ) := by linarith [not_lt.mp hlt2]
                exact_mod_cast this
              have hb_eq : b = -(⌈δ⌉ : ℝ) := by
                rw [hzb, le_antisymm hzb_le hzb_ge]
                push_cast; ring
              have hpx' : lInfClamp (ℓ s) (u s) (-δ) = b := by
                rw [h1, h2]
                refine lInfClamp_eq_hi (fun a' ha' ↦ ?_) hδb.le
                have hord := (boundsOrdered_iff_exists_isWithinBounds.mpr ⟨q, hq.2⟩) s a' (h1 ▸ ha')
                rw [h2] at hord
                exact WithTop.coe_le_coe.mp hord
              rwa [hpx', hb_eq] at hpx_le

end UnweightedIntegrality

end Papers.arxiv_2302_13411
