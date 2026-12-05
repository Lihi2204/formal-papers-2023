module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Carter Hinsley, James Scully,
Andrey L. Shilnikov, "Bifurcation structure of interval maps with orbits homoclinic to a
saddle-focus", arXiv:2307.14518 (v1), https://arxiv.org/abs/2307.14518v1. Original paper
copyright (c) 2023 Carter Hinsley, James Scully, Andrey L. Shilnikov, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2307_14518.LempelZiv
public import Papers.arxiv_2307_14518.SaddleFocusMap

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Invariant Envelopes, Green Existence Curve, and Purple Stability Windows

Formalization of the upper-envelope comparison function, green existence boundary $\gamma_g$,
compact forward-invariant intervals, purple contraction boundary $\gamma_p$, attracting fixed-point
and period-$2$ stability windows, and global Shilnikov invariant bounds for the
$\mathbb{Z}_2$-symmetric saddle-focus return map `Papers.arxiv_2307_14518.saddleFocusMap` in
Section III.A of Carter Hinsley, James Scully, and Andrey L. Shilnikov, *Bifurcation structure of
interval maps with orbits homoclinic to a saddle-focus* (`arXiv:2307.14518v1`).

## Main declarations

- `Papers.arxiv_2307_14518.envelopeFunc`, `Papers.arxiv_2307_14518.envelopeMinPoint`,
  `Papers.arxiv_2307_14518.gammaG`,
  `Papers.arxiv_2307_14518.exists_pos_envelopeFunc_eq_zero_iff`,
  `Papers.arxiv_2307_14518.envelopeRoot`: upper-envelope function $F(x) = x^\rho - x + \mu$,
  green existence boundary $\gamma_g(\rho) = \rho^{1/(1-\rho)}(1 - 1/\rho)$, exact root-existence
  criterion, smallest positive root $\beta = \mathrm{envelopeRoot}(\mu, \rho)$, and chord upper
  bound $\beta \le \mu / (1 - 1/\rho)$.
- `Papers.arxiv_2307_14518.mapsTo_saddleFocusMap_Icc_envelopeRoot`,
  `Papers.arxiv_2307_14518.abs_iterate_saddleFocusMap_le_envelopeRoot`: compact
  forward-invariant interval $[-\beta, \beta]$ and trajectory boundedness inside the green curve
  $\gamma_g$ for $\rho > 1$.
- `Papers.arxiv_2307_14518.gammaP`, `Papers.arxiv_2307_14518.gammaP_lt_gammaG`,
  `Papers.arxiv_2307_14518.existsUnique_fixedPt_Ioc_of_lt_gammaP`,
  `Papers.arxiv_2307_14518.tendsto_iterate_mu_of_pos_lt_gammaP`: purple contraction boundary
  $\gamma_p(\rho, \omega) = (1 - 1/\rho)(\rho^2 + \omega^2)^{1/(2(1-\rho))}$, unique attracting
  positive fixed point for $0 < \mu < \gamma_p(\rho, \omega)$, geometric convergence of $(f^n(\mu))$
  with constant positive sign, and vanishing normalized Lempel–Ziv complexity.
- `Papers.arxiv_2307_14518.not_isFixedPt_saddleFocusMap_of_neg_lt_gammaP`,
  `Papers.arxiv_2307_14518.existsUnique_periodTwo_Ioc_of_neg_lt_gammaP`,
  `Papers.arxiv_2307_14518.tendsto_even_odd_iterate_mu_of_neg_lt_gammaP`: symmetric period-$2$
  window for $\mu < 0$ with $|\mu| < \gamma_p(\rho, \omega)$, alternating even/odd branch
  convergence, and vanishing normalized Lempel–Ziv complexity.
- `Papers.arxiv_2307_14518.shilnikovBound`,
  `Papers.arxiv_2307_14518.mapsTo_saddleFocusMap_Icc_of_lt_one`,
  `Papers.arxiv_2307_14518.abs_iterate_saddleFocusMap_le_shilnikovBound`: global compact
  forward-invariant intervals for $0 \le \rho < 1$.

## Source correspondence

Corresponds to `sharkovsky_submission.tex` (`arXiv:2307.14518v1`):
- Envelope, green curve $\gamma_g$, and invariant interval (lines 273, 344–346, 353):
  `envelopeFunc`, `envelopeMinPoint`, `gammaG`, `exists_pos_envelopeFunc_eq_zero_iff`,
  `envelopeRoot`, `envelopeRoot_le_chord`, `mapsTo_saddleFocusMap_Icc_envelopeRoot`,
  `abs_iterate_saddleFocusMap_le_envelopeRoot`.
- Purple curve $\gamma_p$, fixed-point / period-$2$ convergence, and LZ complexity (lines 40,
  274, 347–355, 387): `gammaP`, `gammaP_lt_gammaG`, `existsUnique_fixedPt_Ioc_of_lt_gammaP`,
  `tendsto_iterate_mu_of_pos_lt_gammaP`, `not_isFixedPt_saddleFocusMap_of_neg_lt_gammaP`,
  `existsUnique_periodTwo_Ioc_of_neg_lt_gammaP`, `tendsto_even_odd_iterate_mu_of_neg_lt_gammaP`.
- Global invariant interval for $\rho < 1$ (lines 357–359): `shilnikovBound`,
  `mapsTo_saddleFocusMap_Icc_of_lt_one`, `abs_iterate_saddleFocusMap_le_shilnikovBound`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2307_14518

open Filter Function Set
open scoped Topology

/-! ### 1. Envelope function, green curve `γ_g`, and boundedness for `ρ > 1` -/

section EnvelopeAndGreenCurve

/-- Upper-envelope comparison function $F(x) = x^\rho - x + \mu$ on $[0, \infty)$ for the
one-dimensional saddle-focus map. -/
noncomputable def envelopeFunc (μ ρ x : ℝ) : ℝ := x ^ ρ - x + μ

theorem envelopeFunc_def (μ ρ x : ℝ) : envelopeFunc μ ρ x = x ^ ρ - x + μ := rfl

@[simp, grind =]
theorem envelopeFunc_apply (μ ρ x : ℝ) : envelopeFunc μ ρ x = x ^ ρ - x + μ := rfl

/-- Value of `envelopeFunc` at the origin $x = 0$ when $\rho > 0$. -/
theorem envelopeFunc_zero {μ ρ : ℝ} (hρ : 0 < ρ) : envelopeFunc μ ρ 0 = μ := by
  simp [Real.zero_rpow hρ.ne']

/-- Unique critical / minimum point $x_{\min}(\rho) = \rho^{1/(1 - \rho)}$ of
`envelopeFunc` on $[0, \infty)$ for $\rho > 1$. -/
noncomputable def envelopeMinPoint (ρ : ℝ) : ℝ := ρ ^ (1 / (1 - ρ))

theorem envelopeMinPoint_def (ρ : ℝ) : envelopeMinPoint ρ = ρ ^ (1 / (1 - ρ)) := rfl

@[simp, grind =]
theorem envelopeMinPoint_apply (ρ : ℝ) : envelopeMinPoint ρ = ρ ^ (1 / (1 - ρ)) := rfl

/-- For $\rho > 1$, `envelopeMinPoint ρ` is strictly positive. -/
theorem envelopeMinPoint_pos {ρ : ℝ} (hρ : 1 < ρ) : 0 < envelopeMinPoint ρ :=
  Real.rpow_pos_of_pos (zero_lt_one.trans hρ) _

/-- For $\rho > 1$, `envelopeMinPoint ρ` is strictly less than $1$. -/
theorem envelopeMinPoint_lt_one {ρ : ℝ} (hρ : 1 < ρ) : envelopeMinPoint ρ < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg hρ (div_neg_of_pos_of_neg zero_lt_one (sub_neg.mpr hρ))

/-- Power identity $(\rho^{1/(1-\rho)})^{\rho - 1} = 1 / \rho$ for $\rho > 1$. -/
theorem envelopeMinPoint_rpow_sub_one {ρ : ℝ} (hρ : 1 < ρ) :
    (envelopeMinPoint ρ) ^ (ρ - 1) = 1 / ρ := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have h1mρ : 1 - ρ ≠ 0 := (sub_neg.mpr hρ).ne
  rw [envelopeMinPoint_apply, ← Real.rpow_mul hρ_pos.le,
    show (1 / (1 - ρ)) * (ρ - 1) = -1 by field_simp [h1mρ]; ring, Real.rpow_neg_one, one_div]

/-- Green existence threshold curve $\gamma_g(\rho) = \rho^{1/(1-\rho)}(1 - 1/\rho)$ above which
the upper envelope $x \mapsto \mu + x^\rho$ no longer intersects the diagonal. -/
noncomputable def gammaG (ρ : ℝ) : ℝ := ρ ^ (1 / (1 - ρ)) * (1 - 1 / ρ)

theorem gammaG_def (ρ : ℝ) : gammaG ρ = ρ ^ (1 / (1 - ρ)) * (1 - 1 / ρ) := rfl

@[simp, grind =]
theorem gammaG_apply (ρ : ℝ) : gammaG ρ = ρ ^ (1 / (1 - ρ)) * (1 - 1 / ρ) := rfl

/-- For $\rho > 1$, `gammaG ρ` is strictly positive. -/
theorem gammaG_pos {ρ : ℝ} (hρ : 1 < ρ) : 0 < gammaG ρ := by
  rw [gammaG_apply]
  exact mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hρ) _)
    (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hρ)).mpr hρ))

/-- Closed-form evaluation of `envelopeFunc` at its minimizer `envelopeMinPoint ρ`. -/
theorem envelopeFunc_envelopeMinPoint (μ : ℝ) {ρ : ℝ} (hρ : 1 < ρ) :
    envelopeFunc μ ρ (envelopeMinPoint ρ) = ρ ^ (1 / (1 - ρ)) * (1 / ρ - 1) + μ := by
  have hm_pos : 0 < envelopeMinPoint ρ := envelopeMinPoint_pos hρ
  have hrpow : (envelopeMinPoint ρ) ^ ρ =
      (envelopeMinPoint ρ) * (envelopeMinPoint ρ) ^ (ρ - 1) := by
    calc (envelopeMinPoint ρ) ^ ρ
        = (envelopeMinPoint ρ) ^ (1 + (ρ - 1)) := by ring_nf
      _ = (envelopeMinPoint ρ) ^ (1 : ℝ) * (envelopeMinPoint ρ) ^ (ρ - 1) :=
          Real.rpow_add hm_pos _ _
      _ = (envelopeMinPoint ρ) * (envelopeMinPoint ρ) ^ (ρ - 1) := by rw [Real.rpow_one]
  rw [envelopeFunc_apply, hrpow, envelopeMinPoint_rpow_sub_one hρ, envelopeMinPoint_apply]
  ring

/-- Expression of the minimum value of `envelopeFunc` as $\mu - \gamma_g(\rho)$. -/
theorem envelopeFunc_envelopeMinPoint_eq_sub_gammaG (μ : ℝ) {ρ : ℝ} (hρ : 1 < ρ) :
    envelopeFunc μ ρ (envelopeMinPoint ρ) = μ - gammaG ρ := by
  rw [envelopeFunc_envelopeMinPoint μ hρ, gammaG_apply]; ring

private lemma continuousOn_envelopeFunc (μ : ℝ) {ρ : ℝ} (hρ : 1 < ρ) :
    ContinuousOn (envelopeFunc μ ρ) (Ici 0) := by
  have hρ₀ : 0 ≤ ρ := (zero_lt_one.trans hρ).le
  intro x _
  refine ContinuousAt.continuousWithinAt ?_
  have hrpow : ContinuousAt (fun t : ℝ ↦ t ^ ρ) x :=
    Real.continuousAt_rpow_const x ρ (Or.inr hρ₀)
  exact ((hrpow.sub continuousAt_id).add continuousAt_const)

private lemma hasDerivAt_envelopeFunc (μ : ℝ) {ρ : ℝ} (hρ : 1 < ρ) (x : ℝ) :
    HasDerivAt (envelopeFunc μ ρ) (ρ * x ^ (ρ - 1) - 1) x := by
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ ρ) (ρ * x ^ (ρ - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inr hρ.le)
  exact (hrpow.sub (hasDerivAt_id x)).add_const μ

private lemma deriv_envelopeFunc_neg_on_Ioo {μ ρ : ℝ} (hρ : 1 < ρ) {x : ℝ}
    (hx : x ∈ Ioo 0 (envelopeMinPoint ρ)) : deriv (envelopeFunc μ ρ) x < 0 := by
  have hρ₀ : 0 < ρ := zero_lt_one.trans hρ
  rw [(hasDerivAt_envelopeFunc μ hρ x).deriv]
  have hrpow_lt := Real.rpow_lt_rpow hx.1.le hx.2 (sub_pos.mpr hρ)
  rw [envelopeMinPoint_rpow_sub_one hρ] at hrpow_lt
  linarith [show ρ * x ^ (ρ - 1) < ρ * (1 / ρ) from mul_lt_mul_of_pos_left hrpow_lt hρ₀,
    mul_one_div_cancel hρ₀.ne']

private lemma deriv_envelopeFunc_pos_on_Ioi {μ ρ : ℝ} (hρ : 1 < ρ) {x : ℝ}
    (hx : envelopeMinPoint ρ < x) : 0 < deriv (envelopeFunc μ ρ) x := by
  have hρ₀ : 0 < ρ := zero_lt_one.trans hρ
  rw [(hasDerivAt_envelopeFunc μ hρ x).deriv]
  have hrpow_lt := Real.rpow_lt_rpow (envelopeMinPoint_pos hρ).le hx (sub_pos.mpr hρ)
  rw [envelopeMinPoint_rpow_sub_one hρ] at hrpow_lt
  linarith [show ρ * (1 / ρ) < ρ * x ^ (ρ - 1) from mul_lt_mul_of_pos_left hrpow_lt hρ₀,
    mul_one_div_cancel hρ₀.ne']

/-- For $\rho > 1$, `envelopeFunc μ ρ` is strictly decreasing on
$[0, \mathrm{envelopeMinPoint}\,\rho]$. -/
theorem strictAntiOn_envelopeFunc (μ : ℝ) {ρ : ℝ} (hρ : 1 < ρ) :
    StrictAntiOn (envelopeFunc μ ρ) (Icc 0 (envelopeMinPoint ρ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (envelopeMinPoint ρ))
    ((continuousOn_envelopeFunc μ hρ).mono Icc_subset_Ici_self) ?_
  intro x hx
  rw [interior_Icc] at hx
  exact deriv_envelopeFunc_neg_on_Ioo hρ hx

/-- For $\rho > 1$, `envelopeFunc μ ρ` is strictly increasing on
$[\mathrm{envelopeMinPoint}\,\rho, \infty)$. -/
theorem strictMonoOn_envelopeFunc (μ : ℝ) {ρ : ℝ} (hρ : 1 < ρ) :
    StrictMonoOn (envelopeFunc μ ρ) (Ici (envelopeMinPoint ρ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (envelopeMinPoint ρ))
    ((continuousOn_envelopeFunc μ hρ).mono (Ici_subset_Ici.mpr (envelopeMinPoint_pos hρ).le)) ?_
  intro x hx
  rw [interior_Ici] at hx
  exact deriv_envelopeFunc_pos_on_Ioi hρ hx

/-- Global minimum on $[0, \infty)$: for $\rho > 1$ and $x \ge 0$, `envelopeMinPoint ρ` minimizes
`envelopeFunc μ ρ`. -/
theorem envelopeFunc_ge_at_min (μ : ℝ) {ρ : ℝ} (hρ : 1 < ρ) {x : ℝ} (hx : 0 ≤ x) :
    envelopeFunc μ ρ (envelopeMinPoint ρ) ≤ envelopeFunc μ ρ x := by
  have hm_pos : 0 ≤ envelopeMinPoint ρ := (envelopeMinPoint_pos hρ).le
  rcases le_total x (envelopeMinPoint ρ) with hle | hge
  · exact (strictAntiOn_envelopeFunc μ hρ).antitoneOn ⟨hx, hle⟩ ⟨hm_pos, le_rfl⟩ hle
  · exact (strictMonoOn_envelopeFunc μ hρ).monotoneOn le_rfl hge hge

/-- Exact root-existence criterion inside the green curve $\gamma_g$: for $\rho > 1$ and
$\mu > 0$, the upper envelope `envelopeFunc μ ρ` has a positive root if and only if
$\mu \le \gamma_g(\rho)$. -/
theorem exists_pos_envelopeFunc_eq_zero_iff {μ ρ : ℝ} (hρ : 1 < ρ) (hμ : 0 < μ) :
    (∃ β > 0, envelopeFunc μ ρ β = 0) ↔ μ ≤ gammaG ρ := by
  constructor
  · rintro ⟨β, hβ, hF⟩
    have hmin := envelopeFunc_ge_at_min μ hρ hβ.le
    rw [hF, envelopeFunc_envelopeMinPoint_eq_sub_gammaG μ hρ] at hmin; linarith
  · intro hle
    have hm_pos : 0 < envelopeMinPoint ρ := envelopeMinPoint_pos hρ
    have h0 : envelopeFunc μ ρ 0 = μ := envelopeFunc_zero (zero_lt_one.trans hρ)
    have hm_val : envelopeFunc μ ρ (envelopeMinPoint ρ) ≤ 0 := by
      rw [envelopeFunc_envelopeMinPoint_eq_sub_gammaG μ hρ]; linarith
    obtain ⟨β, hβ_mem, hβ_eq⟩ := intermediate_value_Icc' hm_pos.le
      ((continuousOn_envelopeFunc μ hρ).mono Icc_subset_Ici_self) ⟨hm_val, by rw [h0]; exact hμ.le⟩
    exact ⟨β, lt_of_le_of_ne hβ_mem.1 (by rintro rfl; rw [h0] at hβ_eq; exact hμ.ne' hβ_eq), hβ_eq⟩

private lemma envelopeRoot_exists_aux {μ ρ : ℝ} (hρ : 1 < ρ) (hμ : 0 < μ) (hle : μ ≤ gammaG ρ) :
    ∃ β ∈ Ioc 0 (envelopeMinPoint ρ), envelopeFunc μ ρ β = 0 := by
  have hm_pos : 0 < envelopeMinPoint ρ := envelopeMinPoint_pos hρ
  have h0 : envelopeFunc μ ρ 0 = μ := envelopeFunc_zero (zero_lt_one.trans hρ)
  have hm_val : envelopeFunc μ ρ (envelopeMinPoint ρ) ≤ 0 := by
    rw [envelopeFunc_envelopeMinPoint_eq_sub_gammaG μ hρ]; linarith
  obtain ⟨β, hβ_mem, hβ_eq⟩ := intermediate_value_Icc' hm_pos.le
    ((continuousOn_envelopeFunc μ hρ).mono Icc_subset_Ici_self) ⟨hm_val, by rw [h0]; exact hμ.le⟩
  exact ⟨β, ⟨lt_of_le_of_ne hβ_mem.1 (by rintro rfl; rw [h0] at hβ_eq; exact hμ.ne' hβ_eq),
    hβ_mem.2⟩, hβ_eq⟩

/-- Smallest positive root $\beta \in (0, \mathrm{envelopeMinPoint}\,\rho]$ of
`envelopeFunc μ ρ`, defined canonically via `sInf` when $\rho > 1$ and
$0 < \mu \le \gamma_g(\rho)$ (and $0$ outside this domain). -/
noncomputable def envelopeRoot (μ ρ : ℝ) : ℝ :=
  sInf {β : ℝ | β ∈ Ioc 0 (envelopeMinPoint ρ) ∧ envelopeFunc μ ρ β = 0}

theorem envelopeRoot_def (μ ρ : ℝ) :
    envelopeRoot μ ρ = sInf {β : ℝ | β ∈ Ioc 0 (envelopeMinPoint ρ) ∧ envelopeFunc μ ρ β = 0} :=
  rfl

private lemma envelopeRoot_spec {μ ρ : ℝ} (hρ : 1 < ρ) (hμ : 0 < μ) (hle : μ ≤ gammaG ρ) :
    envelopeRoot μ ρ ∈ Ioc 0 (envelopeMinPoint ρ) ∧ envelopeFunc μ ρ (envelopeRoot μ ρ) = 0 := by
  obtain ⟨β, hβ_ioc, hβ_eq⟩ := envelopeRoot_exists_aux hρ hμ hle
  have hS_eq : {x : ℝ | x ∈ Ioc 0 (envelopeMinPoint ρ) ∧ envelopeFunc μ ρ x = 0} = {β} := by
    ext x
    refine ⟨fun hx ↦ ?_, ?_⟩
    · rcases lt_trichotomy x β with hlt | rfl | hgt
      · have h := strictAntiOn_envelopeFunc μ hρ ⟨hx.1.1.le, hx.1.2⟩ ⟨hβ_ioc.1.le, hβ_ioc.2⟩ hlt
        rw [hx.2, hβ_eq] at h
        exact absurd h (lt_irrefl 0)
      · rfl
      · have h := strictAntiOn_envelopeFunc μ hρ ⟨hβ_ioc.1.le, hβ_ioc.2⟩ ⟨hx.1.1.le, hx.1.2⟩ hgt
        rw [hx.2, hβ_eq] at h
        exact absurd h (lt_irrefl 0)
    · rintro rfl
      exact ⟨hβ_ioc, hβ_eq⟩
  rw [envelopeRoot, hS_eq, csInf_singleton]
  exact ⟨hβ_ioc, hβ_eq⟩

/-- For $\rho > 1$ and $0 < \mu \le \gamma_g(\rho)$, `envelopeRoot μ ρ` lies in
$(0, \mathrm{envelopeMinPoint}\,\rho]$. -/
theorem envelopeRoot_mem_Ioc {μ ρ : ℝ} (hρ : 1 < ρ) (hμ : 0 < μ) (hle : μ ≤ gammaG ρ) :
    envelopeRoot μ ρ ∈ Ioc 0 (envelopeMinPoint ρ) :=
  (envelopeRoot_spec hρ hμ hle).1

/-- For $\rho > 1$ and $0 < \mu \le \gamma_g(\rho)$, `envelopeRoot μ ρ` is strictly positive. -/
theorem envelopeRoot_pos {μ ρ : ℝ} (hρ : 1 < ρ) (hμ : 0 < μ) (hle : μ ≤ gammaG ρ) :
    0 < envelopeRoot μ ρ :=
  (envelopeRoot_mem_Ioc hρ hμ hle).1

/-- For $\rho > 1$ and $0 < \mu \le \gamma_g(\rho)$, `envelopeRoot μ ρ` is at most
`envelopeMinPoint ρ`. -/
theorem envelopeRoot_le_envelopeMinPoint {μ ρ : ℝ} (hρ : 1 < ρ) (hμ : 0 < μ)
    (hle : μ ≤ gammaG ρ) :
    envelopeRoot μ ρ ≤ envelopeMinPoint ρ :=
  (envelopeRoot_mem_Ioc hρ hμ hle).2

/-- For $\rho > 1$ and $0 < \mu \le \gamma_g(\rho)$, `envelopeRoot μ ρ` is strictly less
than $1$. -/
theorem envelopeRoot_lt_one {μ ρ : ℝ} (hρ : 1 < ρ) (hμ : 0 < μ) (hle : μ ≤ gammaG ρ) :
    envelopeRoot μ ρ < 1 :=
  (envelopeRoot_le_envelopeMinPoint hρ hμ hle).trans_lt (envelopeMinPoint_lt_one hρ)

/-- For $\rho > 1$ and $0 < \mu \le \gamma_g(\rho)$, `envelopeRoot μ ρ` is a root of
`envelopeFunc μ ρ`. -/
theorem envelopeFunc_envelopeRoot_eq_zero {μ ρ : ℝ} (hρ : 1 < ρ) (hμ : 0 < μ)
    (hle : μ ≤ gammaG ρ) :
    envelopeFunc μ ρ (envelopeRoot μ ρ) = 0 :=
  (envelopeRoot_spec hρ hμ hle).2

/-- Identity $\beta^\rho + \mu = \beta$ satisfied by `envelopeRoot μ ρ`. -/
theorem envelopeRoot_rpow_add_mu {μ ρ : ℝ} (hρ : 1 < ρ) (hμ : 0 < μ) (hle : μ ≤ gammaG ρ) :
    envelopeRoot μ ρ ^ ρ + μ = envelopeRoot μ ρ := by
  have hF := envelopeFunc_envelopeRoot_eq_zero hρ hμ hle
  rw [envelopeFunc_apply] at hF
  linarith

/-- Strict lower bound $\mu < \mathrm{envelopeRoot}\,\mu\,\rho$. -/
theorem mu_lt_envelopeRoot {μ ρ : ℝ} (hρ : 1 < ρ) (hμ : 0 < μ) (hle : μ ≤ gammaG ρ) :
    μ < envelopeRoot μ ρ := by
  have hβ_pos : 0 < envelopeRoot μ ρ := envelopeRoot_pos hρ hμ hle
  have hrpow : 0 < envelopeRoot μ ρ ^ ρ := Real.rpow_pos_of_pos hβ_pos ρ
  linarith [envelopeRoot_rpow_add_mu hρ hμ hle]

/-- Minimality among positive roots: `envelopeRoot μ ρ` is the smallest positive root of
`envelopeFunc μ ρ`. -/
theorem le_envelopeRoot_of_pos_of_eq_zero {μ ρ x : ℝ} (hρ : 1 < ρ) (hμ : 0 < μ)
    (hle : μ ≤ gammaG ρ) (hx_pos : 0 < x) (hx_eq : envelopeFunc μ ρ x = 0) :
    envelopeRoot μ ρ ≤ x := by
  by_contra! hlt
  have hx_mem : x ∈ Icc 0 (envelopeMinPoint ρ) :=
    ⟨hx_pos.le, hlt.le.trans (envelopeRoot_le_envelopeMinPoint hρ hμ hle)⟩
  have hβ_mem : envelopeRoot μ ρ ∈ Icc 0 (envelopeMinPoint ρ) :=
    ⟨(envelopeRoot_pos hρ hμ hle).le, envelopeRoot_le_envelopeMinPoint hρ hμ hle⟩
  have hgt : envelopeFunc μ ρ (envelopeRoot μ ρ) < envelopeFunc μ ρ x :=
    strictAntiOn_envelopeFunc μ hρ hx_mem hβ_mem hlt
  rw [hx_eq, envelopeFunc_envelopeRoot_eq_zero hρ hμ hle] at hgt
  exact lt_irrefl 0 hgt

/-- Uniqueness of the root of `envelopeFunc μ ρ` in `(0, envelopeMinPoint ρ]`. -/
theorem eq_envelopeRoot_of_mem_Ioc_of_eq_zero {μ ρ x : ℝ} (hρ : 1 < ρ) (hμ : 0 < μ)
    (hle : μ ≤ gammaG ρ) (hx_mem : x ∈ Ioc 0 (envelopeMinPoint ρ))
    (hx_eq : envelopeFunc μ ρ x = 0) :
    x = envelopeRoot μ ρ := by
  have hβ_mem : envelopeRoot μ ρ ∈ Icc 0 (envelopeMinPoint ρ) :=
    ⟨(envelopeRoot_pos hρ hμ hle).le, envelopeRoot_le_envelopeMinPoint hρ hμ hle⟩
  have hx_icc : x ∈ Icc 0 (envelopeMinPoint ρ) := ⟨hx_mem.1.le, hx_mem.2⟩
  rcases lt_trichotomy x (envelopeRoot μ ρ) with hlt | rfl | hgt
  · have h := strictAntiOn_envelopeFunc μ hρ hx_icc hβ_mem hlt
    rw [hx_eq, envelopeFunc_envelopeRoot_eq_zero hρ hμ hle] at h
    exact absurd h (lt_irrefl 0)
  · rfl
  · have h := strictAntiOn_envelopeFunc μ hρ hβ_mem hx_icc hgt
    rw [hx_eq, envelopeFunc_envelopeRoot_eq_zero hρ hμ hle] at h
    exact absurd h (lt_irrefl 0)

/-- Chord / Jensen upper bound on the smallest positive envelope root:
$\mathrm{envelopeRoot}\,\mu\,\rho \le \frac{\mu}{1 - 1/\rho}$. -/
theorem envelopeRoot_le_chord {μ ρ : ℝ} (hρ : 1 < ρ) (hμ : 0 < μ) (hle : μ ≤ gammaG ρ) :
    envelopeRoot μ ρ ≤ μ / (1 - 1 / ρ) := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  have hfac_pos : 0 < 1 - 1 / ρ := sub_pos.mpr ((div_lt_one hρ_pos).mpr hρ)
  set c : ℝ := μ / (1 - 1 / ρ)
  have hc_pos : 0 < c := div_pos hμ hfac_pos
  have hc_le_m : c ≤ envelopeMinPoint ρ := by
    rw [div_le_iff₀ hfac_pos]
    simpa [gammaG_apply, envelopeMinPoint_apply] using hle
  have hc_rpow : c ^ (ρ - 1) ≤ 1 / ρ := by
    calc c ^ (ρ - 1) ≤ envelopeMinPoint ρ ^ (ρ - 1) :=
          Real.rpow_le_rpow hc_pos.le hc_le_m (sub_pos.mpr hρ).le
      _ = 1 / ρ := envelopeMinPoint_rpow_sub_one hρ
  have hc_pow_rho : c ^ ρ = c * c ^ (ρ - 1) := by
    calc c ^ ρ = c ^ (1 + (ρ - 1)) := by ring_nf
      _ = c ^ (1 : ℝ) * c ^ (ρ - 1) := Real.rpow_add hc_pos _ _
      _ = c * c ^ (ρ - 1) := by rw [Real.rpow_one]
  have hFc_nonpos : envelopeFunc μ ρ c ≤ 0 := by
    rw [envelopeFunc_apply, hc_pow_rho]
    have hlin : c * (1 / ρ) - c + μ = 0 := by
      dsimp only [c]; field_simp [hfac_pos.ne']; ring
    linarith [mul_le_mul_of_nonneg_left hc_rpow hc_pos.le]
  rcases hFc_nonpos.eq_or_lt with hFc_eq | hFc_lt
  · rw [eq_envelopeRoot_of_mem_Ioc_of_eq_zero hρ hμ hle ⟨hc_pos, hc_le_m⟩ hFc_eq]
  · by_contra! hgt
    have hF_lt := strictAntiOn_envelopeFunc μ hρ ⟨hc_pos.le, hc_le_m⟩
      ⟨(envelopeRoot_pos hρ hμ hle).le, envelopeRoot_le_envelopeMinPoint hρ hμ hle⟩ hgt
    rw [envelopeFunc_envelopeRoot_eq_zero hρ hμ hle] at hF_lt
    linarith

/-- For $\rho > 1$, $0 < |\mu| \le \gamma_g(\rho)$, and
$\beta = \mathrm{envelopeRoot}\,|\mu|\,\rho$, the symmetric compact interval $[-\beta, \beta]$ is
forward-invariant under `saddleFocusMap μ ρ ω φ`. -/
theorem mapsTo_saddleFocusMap_Icc_envelopeRoot {μ ρ ω φ : ℝ} (hρ : 1 < ρ) (hμ0 : μ ≠ 0)
    (hle : |μ| ≤ gammaG ρ) :
    MapsTo (saddleFocusMap μ ρ ω φ)
      (Icc (-envelopeRoot |μ| ρ) (envelopeRoot |μ| ρ))
      (Icc (-envelopeRoot |μ| ρ) (envelopeRoot |μ| ρ)) := fun x hx ↦ by
  rw [mem_Icc, ← abs_le] at hx ⊢
  linarith [abs_saddleFocusMap_le (zero_lt_one.trans hρ).le μ ω φ x,
    Real.rpow_le_rpow (abs_nonneg x) hx (zero_lt_one.trans hρ).le,
    envelopeRoot_rpow_add_mu hρ (abs_pos.mpr hμ0) hle]

/-- Inside the green curve $\gamma_g$ ($1 < \rho$, $0 < |\mu| \le \gamma_g(\rho)$), every
forward iterate of $x_1 = \mu$ stays inside $[-\mathrm{envelopeRoot}\,|\mu|\,\rho,
\mathrm{envelopeRoot}\,|\mu|\,\rho]$. -/
theorem abs_iterate_saddleFocusMap_le_envelopeRoot {μ ρ ω φ : ℝ} (hρ : 1 < ρ) (hμ0 : μ ≠ 0)
    (hle : |μ| ≤ gammaG ρ) (n : ℕ) :
    |(saddleFocusMap μ ρ ω φ)^[n] μ| ≤ envelopeRoot |μ| ρ := by
  have hμ_mem : μ ∈ Icc (-envelopeRoot |μ| ρ) (envelopeRoot |μ| ρ) := by
    rw [mem_Icc, ← abs_le]
    exact (mu_lt_envelopeRoot hρ (abs_pos.mpr hμ0) hle).le
  exact mem_Icc.mp
    ((mapsTo_saddleFocusMap_Icc_envelopeRoot (ω := ω) (φ := φ) hρ hμ0 hle).iterate n hμ_mem)
    |> abs_le.mpr

end EnvelopeAndGreenCurve

/-! ### 2. Purple contraction curve `γ_p`, fixed-point stability, and period-2 stability -/

section PurpleContractionAndStability

/-- Purple contraction boundary curve
$\gamma_p(\rho, \omega) = (1 - 1/\rho)(\rho^2 + \omega^2)^{1/(2(1 - \rho))}$ inside which
$|f'(x)| < 1$ holds uniformly on $(0, \beta]$. -/
noncomputable def gammaP (ρ ω : ℝ) : ℝ :=
  (1 - 1 / ρ) * (ρ ^ 2 + ω ^ 2) ^ (1 / (2 * (1 - ρ)))

theorem gammaP_def (ρ ω : ℝ) :
    gammaP ρ ω = (1 - 1 / ρ) * (ρ ^ 2 + ω ^ 2) ^ (1 / (2 * (1 - ρ))) := rfl

@[simp, grind =]
theorem gammaP_apply (ρ ω : ℝ) :
    gammaP ρ ω = (1 - 1 / ρ) * (ρ ^ 2 + ω ^ 2) ^ (1 / (2 * (1 - ρ))) := rfl

/-- For $\rho > 1$, `gammaP ρ ω` is strictly positive. -/
theorem gammaP_pos {ρ : ℝ} (hρ : 1 < ρ) (ω : ℝ) : 0 < gammaP ρ ω := by
  rw [gammaP_apply]
  have hfac : 0 < 1 - 1 / ρ := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hρ)).mpr hρ)
  have hrad : 0 < ρ ^ 2 + ω ^ 2 := by positivity
  exact mul_pos hfac (Real.rpow_pos_of_pos hrad _)

/-- For $\rho > 1$ and $\omega > 0$, the purple contraction curve lies strictly below the green
existence curve: $\gamma_p(\rho, \omega) < \gamma_g(\rho)$. -/
theorem gammaP_lt_gammaG {ρ ω : ℝ} (hρ : 1 < ρ) (hω : 0 < ω) :
    gammaP ρ ω < gammaG ρ := by
  rw [gammaP_apply, gammaG_apply]
  have hρ₀ : 0 < ρ := zero_lt_one.trans hρ
  have hfac : 0 < 1 - 1 / ρ := sub_pos.mpr ((div_lt_one hρ₀).mpr hρ)
  have hrho2_lt : ρ ^ 2 < ρ ^ 2 + ω ^ 2 := lt_add_of_pos_right _ (sq_pos_of_pos hω)
  have hexp_neg : 1 / (2 * (1 - ρ)) < 0 :=
    div_neg_of_pos_of_neg zero_lt_one (mul_neg_of_pos_of_neg two_pos (sub_neg.mpr hρ))
  have hrpow_lt : (ρ ^ 2 + ω ^ 2) ^ (1 / (2 * (1 - ρ))) < (ρ ^ 2) ^ (1 / (2 * (1 - ρ))) :=
    Real.rpow_lt_rpow_of_neg (sq_pos_of_pos hρ₀) hrho2_lt hexp_neg
  have hrpow_eq : (ρ ^ 2) ^ (1 / (2 * (1 - ρ))) = ρ ^ (1 / (1 - ρ)) := by
    rw [show ρ ^ 2 = ρ ^ (2 : ℝ) from (Real.rpow_two ρ).symm, ← Real.rpow_mul hρ₀.le]
    congr 1
    have h1mρ : 1 - ρ ≠ 0 := (sub_neg.mpr hρ).ne
    field_simp [h1mρ]
  rw [hrpow_eq] at hrpow_lt
  calc (1 - 1 / ρ) * (ρ ^ 2 + ω ^ 2) ^ (1 / (2 * (1 - ρ)))
      < (1 - 1 / ρ) * ρ ^ (1 / (1 - ρ)) := mul_lt_mul_of_pos_left hrpow_lt hfac
    _ = ρ ^ (1 / (1 - ρ)) * (1 - 1 / ρ) := mul_comm _ _

/-- Auxiliary inequality: when $1 < \rho$, $\omega > 0$, $0 < \mu$, and
$\mu < \gamma_p(\rho, \omega)$, the envelope root $\beta = \mathrm{envelopeRoot}\,\mu\,\rho$ lies
strictly below $(\rho^2 + \omega^2)^{1/(2(1 - \rho))}$ and satisfies
$\beta^{\rho - 1}\sqrt{\rho^2 + \omega^2} < 1$. -/
theorem envelopeRoot_lt_contractionThreshold {μ ρ ω : ℝ} (hρ : 1 < ρ) (hω : 0 < ω)
    (hμ : 0 < μ) (hμp : μ < gammaP ρ ω) :
    envelopeRoot μ ρ < (ρ ^ 2 + ω ^ 2) ^ (1 / (2 * (1 - ρ))) ∧
      envelopeRoot μ ρ ^ (ρ - 1) * √(ρ ^ 2 + ω ^ 2) < 1 := by
  have hleG : μ ≤ gammaG ρ := (hμp.trans (gammaP_lt_gammaG hρ hω)).le
  have hρ₀ : 0 < ρ := zero_lt_one.trans hρ
  have hρ₁ : 0 < ρ - 1 := sub_pos.mpr hρ
  have hfac : 0 < 1 - 1 / ρ := sub_pos.mpr ((div_lt_one hρ₀).mpr hρ)
  have hrad : 0 < ρ ^ 2 + ω ^ 2 := by positivity
  have hchord : envelopeRoot μ ρ ≤ μ / (1 - 1 / ρ) := envelopeRoot_le_chord hρ hμ hleG
  have hthresh : μ / (1 - 1 / ρ) < (ρ ^ 2 + ω ^ 2) ^ (1 / (2 * (1 - ρ))) := by
    rw [div_lt_iff₀ hfac]
    simpa [gammaP_apply, mul_comm] using hμp
  have hlt : envelopeRoot μ ρ < (ρ ^ 2 + ω ^ 2) ^ (1 / (2 * (1 - ρ))) := hchord.trans_lt hthresh
  have hβ_pos : 0 < envelopeRoot μ ρ := envelopeRoot_pos hρ hμ hleG
  have hrpow_lt : envelopeRoot μ ρ ^ (ρ - 1) <
      ((ρ ^ 2 + ω ^ 2) ^ (1 / (2 * (1 - ρ)))) ^ (ρ - 1) :=
    Real.rpow_lt_rpow hβ_pos.le hlt hρ₁
  have hexp : ((ρ ^ 2 + ω ^ 2) ^ (1 / (2 * (1 - ρ)))) ^ (ρ - 1) =
      (√(ρ ^ 2 + ω ^ 2))⁻¹ := by
    rw [← Real.rpow_mul hrad.le, Real.sqrt_eq_rpow, ← Real.rpow_neg hrad.le]
    congr 1
    have h1mρ : 1 - ρ ≠ 0 := (sub_neg.mpr hρ).ne
    field_simp [h1mρ]
    ring
  rw [hexp] at hrpow_lt
  have hsqrt_pos : 0 < √(ρ ^ 2 + ω ^ 2) := Real.sqrt_pos.mpr hrad
  have hprod : envelopeRoot μ ρ ^ (ρ - 1) * √(ρ ^ 2 + ω ^ 2) < 1 := by
    calc envelopeRoot μ ρ ^ (ρ - 1) * √(ρ ^ 2 + ω ^ 2)
        < (√(ρ ^ 2 + ω ^ 2))⁻¹ * √(ρ ^ 2 + ω ^ 2) :=
          mul_lt_mul_of_pos_right hrpow_lt hsqrt_pos
      _ = 1 := inv_mul_cancel₀ hsqrt_pos.ne'
  exact ⟨hlt, hprod⟩

/-- Uniform derivative contraction on $(0, \beta]$ inside the purple window
$0 < \mu < \gamma_p(\rho, \omega)$: for every $x \in (0, \beta]$ and any phase $\phi$,
$|f'(x)| \le \beta^{\rho - 1}\sqrt{\rho^2 + \omega^2} < 1$. -/
theorem abs_deriv_saddleFocusMap_lt_one_on_Ioc {μ ρ ω φ : ℝ} (hρ : 1 < ρ) (hω : 0 < ω)
    (hμ : 0 < μ) (hμp : μ < gammaP ρ ω) {x : ℝ}
    (hx : x ∈ Ioc 0 (envelopeRoot μ ρ)) :
    |deriv (saddleFocusMap μ ρ ω φ) x| ≤
        envelopeRoot μ ρ ^ (ρ - 1) * √(ρ ^ 2 + ω ^ 2) ∧
      |deriv (saddleFocusMap μ ρ ω φ) x| < 1 := by
  have hρ₀ : 0 < ρ := zero_lt_one.trans hρ
  have hρ₁ : 0 < ρ - 1 := sub_pos.mpr hρ
  have hderiv := abs_deriv_saddleFocusMap_le (μ := μ) (ω := ω) (φ := φ) hρ₀ hx.1.ne'
  rw [abs_of_pos hx.1] at hderiv
  have hrpow : x ^ (ρ - 1) ≤ envelopeRoot μ ρ ^ (ρ - 1) :=
    Real.rpow_le_rpow hx.1.le hx.2 hρ₁.le
  have hle : |deriv (saddleFocusMap μ ρ ω φ) x| ≤
      envelopeRoot μ ρ ^ (ρ - 1) * √(ρ ^ 2 + ω ^ 2) :=
    hderiv.trans (mul_le_mul_of_nonneg_right hrpow (Real.sqrt_nonneg _))
  have hq : envelopeRoot μ ρ ^ (ρ - 1) * √(ρ ^ 2 + ω ^ 2) < 1 :=
    (envelopeRoot_lt_contractionThreshold hρ hω hμ hμp).2
  exact ⟨hle, hle.trans_lt hq⟩

/-- On $(0, \beta]$ with $\beta = \mathrm{envelopeRoot}\,\mu\,\rho$, the displacement map
$x \mapsto f(x) - x$ is strictly decreasing when $1 < \rho$, $\omega > 0$, and
$0 < \mu < \gamma_p(\rho, \omega)$. -/
theorem strictAntiOn_saddleFocusMap_sub_id {μ ρ ω φ : ℝ} (hρ : 1 < ρ) (hω : 0 < ω)
    (hμ : 0 < μ) (hμp : μ < gammaP ρ ω) :
    StrictAntiOn (fun x ↦ saddleFocusMap μ ρ ω φ x - x) (Ioc 0 (envelopeRoot μ ρ)) := by
  have hρ₀ : 0 < ρ := zero_lt_one.trans hρ
  have hcont : ContinuousOn (fun x ↦ saddleFocusMap μ ρ ω φ x - x) (Ioc 0 (envelopeRoot μ ρ)) :=
    fun x hx ↦ ((continuousAt_saddleFocusMap_of_ne_zero hx.1.ne').sub
      continuousAt_id).continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (envelopeRoot μ ρ)) hcont ?_
  intro x hx
  have hx_ioc : x ∈ Ioc 0 (envelopeRoot μ ρ) :=
    ⟨(interior_subset hx).1, (interior_subset hx).2⟩
  have hdiff : DifferentiableAt ℝ (saddleFocusMap μ ρ ω φ) x :=
    (hasDerivAt_saddleFocusMap hρ₀ hx_ioc.1.ne').differentiableAt
  have hsub : HasDerivAt (fun t ↦ saddleFocusMap μ ρ ω φ t - t)
      (deriv (saddleFocusMap μ ρ ω φ) x - 1) x :=
    hdiff.hasDerivAt.sub (hasDerivAt_id x)
  rw [hsub.deriv]
  have hlt1 : |deriv (saddleFocusMap μ ρ ω φ) x| < 1 :=
    (abs_deriv_saddleFocusMap_lt_one_on_Ioc (φ := φ) hρ hω hμ hμp hx_ioc).2
  linarith [(abs_lt.mp hlt1).2]

/-- Existence and uniqueness of the attracting positive fixed point $x^* \in (0, \beta]$ inside
the purple window $1 < \rho$, $\omega > 0$, $0 < \mu < \gamma_p(\rho, \omega)$. -/
theorem existsUnique_fixedPt_Ioc_of_lt_gammaP {μ ρ ω φ : ℝ} (hρ : 1 < ρ) (hω : 0 < ω)
    (hμ : 0 < μ) (hμp : μ < gammaP ρ ω) :
    ∃! xStar, xStar ∈ Ioc 0 (envelopeRoot μ ρ) ∧
      IsFixedPt (saddleFocusMap μ ρ ω φ) xStar ∧
      |deriv (saddleFocusMap μ ρ ω φ) xStar| < 1 := by
  have hρ₀ : 0 < ρ := zero_lt_one.trans hρ
  have hleG : μ ≤ gammaG ρ := (hμp.trans (gammaP_lt_gammaG hρ hω)).le
  set β := envelopeRoot μ ρ
  have hβ_pos : 0 < β := envelopeRoot_pos hρ hμ hleG
  have hF_cont : ContinuousOn (fun x ↦ oneSidedSaddleFocusMap μ ρ ω φ x - x) (Icc 0 β) :=
    ((continuousOn_oneSidedSaddleFocusMap hρ₀).mono Icc_subset_Ici_self).sub continuousOn_id
  have hF0 : 0 < oneSidedSaddleFocusMap μ ρ ω φ 0 - 0 := by
    rw [oneSidedSaddleFocusMap_zero_of_pos hρ₀, sub_zero]
    exact hμ
  have hFβ : oneSidedSaddleFocusMap μ ρ ω φ β - β ≤ 0 := by
    rw [oneSidedSaddleFocusMap_apply]
    have hcos : β ^ ρ * Real.cos (ω * Real.log β + φ) ≤ β ^ ρ :=
      mul_le_of_le_one_right (Real.rpow_nonneg hβ_pos.le ρ) (Real.cos_le_one _)
    have hroot := envelopeRoot_rpow_add_mu hρ hμ hleG
    linarith
  obtain ⟨xStar, hx_icc, hx_eq⟩ := intermediate_value_Icc' hβ_pos.le hF_cont ⟨hFβ, hF0.le⟩
  have hx_ne0 : xStar ≠ 0 := fun h ↦ by subst h; linarith [hF0, hx_eq]
  have hx_ioc : xStar ∈ Ioc 0 β := ⟨lt_of_le_of_ne hx_icc.1 hx_ne0.symm, hx_icc.2⟩
  have hx_fix : IsFixedPt (saddleFocusMap μ ρ ω φ) xStar := by
    rw [IsFixedPt, saddleFocusMap_of_pos hx_ioc.1]; exact sub_eq_zero.mp hx_eq
  refine ⟨xStar, ⟨hx_ioc, hx_fix, (abs_deriv_saddleFocusMap_lt_one_on_Ioc hρ hω hμ hμp hx_ioc).2⟩,
    ?_⟩
  rintro y ⟨hy_ioc, hy_fix, _⟩
  have hanti := strictAntiOn_saddleFocusMap_sub_id (φ := φ) hρ hω hμ hμp
  rcases lt_trichotomy y xStar with hlt | rfl | hgt
  · have h := hanti hy_ioc hx_ioc hlt
    dsimp only at h
    rw [hy_fix.eq, hx_fix.eq, sub_self, sub_self] at h
    exact absurd h (lt_irrefl 0)
  · rfl
  · have h := hanti hx_ioc hy_ioc hgt
    dsimp only at h
    rw [hy_fix.eq, hx_fix.eq, sub_self, sub_self] at h
    exact absurd h (lt_irrefl 0)

/-- Main positive-$\mu$ stability and symbolic-complexity theorem inside the purple curve
$\gamma_p$: for $1 < \rho$, $\omega > 0$, $0 < \mu < \gamma_p(\rho, \omega)$, and any $\phi$:
1. Every forward iterate $(f^n(\mu))$ stays strictly inside $(0, \mathrm{envelopeRoot}\,\mu\,\rho]$;
2. $(f^n(\mu))$ converges geometrically to the unique positive fixed point $x^*$ with contraction
   factor $q = \beta^{\rho - 1}\sqrt{\rho^2 + \omega^2} < 1$;
3. Every iterate satisfies $\mathrm{sign}(f^n(\mu)) = 1$, and the normalized Lempel–Ziv complexity
   of the resulting constant binary excursion sequence converges to $0$. -/
theorem tendsto_iterate_mu_of_pos_lt_gammaP {μ ρ ω φ : ℝ} (hρ : 1 < ρ) (hω : 0 < ω)
    (hμ : 0 < μ) (hμp : μ < gammaP ρ ω) :
    ∃ xStar ∈ Ioc 0 (envelopeRoot μ ρ),
      IsFixedPt (saddleFocusMap μ ρ ω φ) xStar ∧
      |deriv (saddleFocusMap μ ρ ω φ) xStar| < 1 ∧
      (∀ n : ℕ, (saddleFocusMap μ ρ ω φ)^[n] μ ∈ Ioc 0 (envelopeRoot μ ρ)) ∧
      (∀ n : ℕ, |(saddleFocusMap μ ρ ω φ)^[n] μ - xStar| ≤
        (envelopeRoot μ ρ ^ (ρ - 1) * √(ρ ^ 2 + ω ^ 2)) ^ n * |μ - xStar|) ∧
      Tendsto (fun n ↦ (saddleFocusMap μ ρ ω φ)^[n] μ) atTop (𝓝 xStar) ∧
      (∀ n : ℕ, Real.sign ((saddleFocusMap μ ρ ω φ)^[n] μ) = 1) ∧
      (∀ N : ℕ, prefixWord (fun n ↦ decide
        (Real.sign ((saddleFocusMap μ ρ ω φ)^[n] μ) = Real.sign μ)) N = List.replicate N true) ∧
      Tendsto (fun N ↦ normalizedLzComplexity (List.replicate N true)) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ normalizedLzComplexity
        (prefixWord (fun n ↦ decide (Real.sign ((saddleFocusMap μ ρ ω φ)^[n] μ) =
          Real.sign μ)) N)) atTop (𝓝 0) := by
  have hρ₀ : 0 < ρ := zero_lt_one.trans hρ
  have hρ₁ : 0 < ρ - 1 := sub_pos.mpr hρ
  have hleG : μ ≤ gammaG ρ := (hμp.trans (gammaP_lt_gammaG hρ hω)).le
  set β := envelopeRoot μ ρ
  set f := saddleFocusMap μ ρ ω φ
  set q := β ^ (ρ - 1) * √(ρ ^ 2 + ω ^ 2)
  obtain ⟨xStar, ⟨hx_ioc, hx_fix, hx_deriv⟩, _⟩ :=
    existsUnique_fixedPt_Ioc_of_lt_gammaP (φ := φ) hρ hω hμ hμp
  have hq_nonneg : 0 ≤ q := mul_nonneg (Real.rpow_nonneg (envelopeRoot_pos hρ hμ hleG).le _)
    (Real.sqrt_nonneg _)
  have hq_lt1 : q < 1 := (envelopeRoot_lt_contractionThreshold hρ hω hμ hμp).2
  have hsqrt_gt1 : 1 < √(ρ ^ 2 + ω ^ 2) := Real.lt_sqrt_of_sq_lt (by nlinarith [sq_pos_of_pos hω])
  have hx_rpow_lt : xStar ^ (ρ - 1) < 1 := by
    have hx_le := Real.rpow_le_rpow hx_ioc.1.le hx_ioc.2 hρ₁.le
    have hβ_lt : β ^ (ρ - 1) * 1 < β ^ (ρ - 1) * √(ρ ^ 2 + ω ^ 2) :=
      mul_lt_mul_of_pos_left hsqrt_gt1 (Real.rpow_pos_of_pos (envelopeRoot_pos hρ hμ hleG) _)
    linarith
  have hdist0 : |μ - xStar| < xStar := by
    have hfx : f xStar = xStar := hx_fix.eq
    dsimp only [f] at hfx
    rw [saddleFocusMap_of_pos hx_ioc.1, oneSidedSaddleFocusMap_apply] at hfx
    have habs : |μ - xStar| ≤ xStar ^ ρ := by
      rw [abs_sub_comm, show xStar - μ = xStar ^ ρ * Real.cos (ω * Real.log xStar + φ) by linarith,
        abs_mul, abs_of_nonneg (Real.rpow_nonneg hx_ioc.1.le ρ)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hx_ioc.1.le ρ) (Real.abs_cos_le_one _)
    have hrpow_x : xStar ^ ρ = xStar * xStar ^ (ρ - 1) := by
      calc xStar ^ ρ = xStar ^ (1 + (ρ - 1)) := by ring_nf
        _ = xStar ^ (1 : ℝ) * xStar ^ (ρ - 1) := Real.rpow_add hx_ioc.1 _ _
        _ = xStar * xStar ^ (ρ - 1) := by rw [Real.rpow_one]
    linarith [mul_lt_mul_of_pos_left hx_rpow_lt hx_ioc.1, mul_one xStar]
  have hmvt : ∀ y ∈ Ioc 0 β, |f y - xStar| ≤ q * |y - xStar| := fun y hy ↦ by
    have hseg : Icc (min y xStar) (max y xStar) ⊆ Ioc 0 β := fun z hz ↦
      ⟨(lt_min hy.1 hx_ioc.1).trans_le hz.1, hz.2.trans (max_le hy.2 hx_ioc.2)⟩
    have hres := (convex_Icc (min y xStar) (max y xStar)).norm_image_sub_le_of_norm_deriv_le
      (fun z hz ↦ (hasDerivAt_saddleFocusMap hρ₀ (hseg hz).1.ne').differentiableAt)
      (fun z hz ↦ by simpa only [Real.norm_eq_abs] using
        (abs_deriv_saddleFocusMap_lt_one_on_Ioc (φ := φ) hρ hω hμ hμp (hseg hz)).1)
      ⟨min_le_right y xStar, le_max_right y xStar⟩ ⟨min_le_left y xStar, le_max_left y xStar⟩
    have hfx_eq : saddleFocusMap μ ρ ω φ xStar = xStar := hx_fix.eq
    rw [hfx_eq] at hres
    simpa only [Real.norm_eq_abs] using hres
  have hstep_all : ∀ n : ℕ, f^[n] μ ∈ Ioc 0 β ∧ |f^[n] μ - xStar| ≤ q ^ n * |μ - xStar| := by
    intro n
    induction n with
    | zero => exact ⟨⟨hμ, (mu_lt_envelopeRoot hρ hμ hleG).le⟩, by simp⟩
    | succ n ih =>
      have hsucc_dist : |f^[n + 1] μ - xStar| ≤ q ^ (n + 1) * |μ - xStar| := by
        rw [Function.iterate_succ_apply']
        calc |f (f^[n] μ) - xStar| ≤ q * |f^[n] μ - xStar| := hmvt (f^[n] μ) ih.1
          _ ≤ q * (q ^ n * |μ - xStar|) := mul_le_mul_of_nonneg_left ih.2 hq_nonneg
          _ = q ^ (n + 1) * |μ - xStar| := by rw [pow_succ']; ring
      have hpow_le : q ^ (n + 1) ≤ 1 := pow_le_one₀ hq_nonneg hq_lt1.le
      have hlt_x : |f^[n + 1] μ - xStar| < xStar := calc
        |f^[n + 1] μ - xStar| ≤ q ^ (n + 1) * |μ - xStar| := hsucc_dist
        _ ≤ 1 * |μ - xStar| := mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _)
        _ < xStar := by linarith
      have hbound := abs_iterate_saddleFocusMap_le_envelopeRoot (ω := ω) (φ := φ)
        hρ hμ.ne' (by rwa [abs_of_pos hμ]) (n + 1)
      rw [abs_of_pos hμ] at hbound
      exact ⟨⟨by linarith [(abs_lt.mp hlt_x).1], (le_abs_self _).trans hbound⟩, hsucc_dist⟩
  have hlim : Tendsto (fun n ↦ f^[n] μ) atTop (𝓝 xStar) := by
    have hq_lim : Tendsto (fun n : ℕ ↦ q ^ n * |μ - xStar|) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt1).mul_const |μ - xStar|
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n ↦ norm_nonneg _)
      (fun n ↦ by simpa [Real.norm_eq_abs] using (hstep_all n).2) hq_lim
  have hsign : ∀ n : ℕ, Real.sign (f^[n] μ) = 1 := fun n ↦ Real.sign_of_pos (hstep_all n).1.1
  have hword : ∀ N : ℕ,
      prefixWord (fun n ↦ decide (Real.sign (f^[n] μ) = Real.sign μ)) N =
        List.replicate N true := fun N ↦ by
    have hfun : (fun n ↦ decide (Real.sign (f^[n] μ) = Real.sign μ)) = fun _ ↦ true := by
      funext n; simp [hsign n, Real.sign_of_pos hμ]
    rw [hfun, prefixWord_const]
  have hlz_rep := tendsto_normalizedLzComplexity_replicate true
  have hlz : Tendsto (fun N ↦ normalizedLzComplexity
      (prefixWord (fun n ↦ decide (Real.sign (f^[n] μ) = Real.sign μ)) N)) atTop (𝓝 0) :=
    hlz_rep.congr fun N ↦ by rw [hword N]
  exact ⟨xStar, hx_ioc, hx_fix, hx_deriv, fun n ↦ (hstep_all n).1,
    fun n ↦ (hstep_all n).2, hlim, hsign, hword, hlz_rep, hlz⟩

/-- For $\mu < 0$ inside the purple contraction window ($|\mu| < \gamma_p(\rho, \omega)$),
`saddleFocusMap μ ρ ω φ` has no nonzero fixed points in $[-\beta, \beta]$, where
$\beta = \mathrm{envelopeRoot}\,|\mu|\,\rho$. -/
theorem not_isFixedPt_saddleFocusMap_of_neg_lt_gammaP {μ ρ ω φ : ℝ} (hρ : 1 < ρ) (hω : 0 < ω)
    (hμ : μ < 0) (hμp : |μ| < gammaP ρ ω) {x : ℝ}
    (hx : x ∈ Icc (-envelopeRoot |μ| ρ) (envelopeRoot |μ| ρ)) :
    IsFixedPt (saddleFocusMap μ ρ ω φ) x ↔ x = 0 := by
  have hρ₀ : 0 < ρ := zero_lt_one.trans hρ
  have hμabs : 0 < |μ| := abs_pos.mpr hμ.ne
  set β := envelopeRoot |μ| ρ
  set f := saddleFocusMap |μ| ρ ω (φ + Real.pi)
  have hf_neg : ∀ y, saddleFocusMap μ ρ ω φ y = -f y := by
    intro y
    have hmu : μ = -|μ| := by rw [abs_of_neg hμ, neg_neg]
    rw [hmu]
    exact saddleFocusMap_neg_mu |μ| ρ ω φ y
  have hpos_sum : ∀ y ∈ Ioc 0 β, 0 < f y + y := by
    intro y hy
    let g₁ : ℝ → ℝ := fun t ↦ oneSidedSaddleFocusMap |μ| ρ ω (φ + Real.pi) t + t
    have hcont : ContinuousOn g₁ (Icc 0 y) :=
      ((continuousOn_oneSidedSaddleFocusMap hρ₀).mono Icc_subset_Ici_self).add continuousOn_id
    have hmono : StrictMonoOn g₁ (Icc 0 y) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 y) hcont ?_
      intro t ht
      rw [interior_Icc] at ht
      have ht_ioc : t ∈ Ioc 0 β := ⟨ht.1, ht.2.le.trans hy.2⟩
      have hev : oneSidedSaddleFocusMap |μ| ρ ω (φ + Real.pi) =ᶠ[𝓝 t] f := by
        filter_upwards [Ioi_mem_nhds ht.1] with z hz
        exact (saddleFocusMap_of_pos hz).symm
      have hderiv_eq : deriv (oneSidedSaddleFocusMap |μ| ρ ω (φ + Real.pi)) t = deriv f t :=
        Filter.EventuallyEq.deriv_eq hev
      have hdiff_f : DifferentiableAt ℝ f t :=
        (hasDerivAt_saddleFocusMap hρ₀ ht.1.ne').differentiableAt
      have hdiff_1s : DifferentiableAt ℝ (oneSidedSaddleFocusMap |μ| ρ ω (φ + Real.pi)) t := by
        rw [Filter.EventuallyEq.differentiableAt_iff hev]
        exact hdiff_f
      have hg_deriv : HasDerivAt g₁ (deriv f t + 1) t := by
        have hid := hasDerivAt_id t
        have hadd := hdiff_1s.hasDerivAt.add hid
        rw [hderiv_eq] at hadd
        exact hadd
      rw [hg_deriv.deriv]
      have hlt1 := (abs_deriv_saddleFocusMap_lt_one_on_Ioc (φ := φ + Real.pi) hρ hω hμabs hμp
        ht_ioc).2
      linarith [(abs_lt.mp hlt1).1]
    have hg0 : g₁ 0 = |μ| := by
      dsimp only [g₁]
      rw [oneSidedSaddleFocusMap_zero_of_pos hρ₀, add_zero]
    have hlt_y : g₁ 0 < g₁ y := hmono (left_mem_Icc.mpr hy.1.le) (right_mem_Icc.mpr hy.1.le) hy.1
    rw [hg0] at hlt_y
    have hfy_eq : f y + y = g₁ y := by
      dsimp only [g₁, f]
      rw [saddleFocusMap_of_pos hy.1]
    rw [hfy_eq]
    exact hμabs.trans hlt_y
  constructor
  · intro hfix
    by_contra hx0
    rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
    · have hy_mem : -x ∈ Ioc 0 β := ⟨neg_pos.mpr hx_neg, by linarith [hx.1]⟩
      have hfix_neg : f (-x) + (-x) = 0 := by
        have hx_eq : saddleFocusMap μ ρ ω φ x = x := hfix.eq
        have h1 : saddleFocusMap μ ρ ω φ (-x) = -x := by
          rw [saddleFocusMap_neg, hx_eq]
        rw [hf_neg (-x)] at h1
        linarith
      exact (hpos_sum (-x) hy_mem).ne' hfix_neg
    · have hx_mem : x ∈ Ioc 0 β := ⟨hx_pos, hx.2⟩
      have hfix_pos : f x + x = 0 := by
        have h1 : saddleFocusMap μ ρ ω φ x = x := hfix.eq
        rw [hf_neg x] at h1
        linarith
      exact (hpos_sum x hx_mem).ne' hfix_pos
  · rintro rfl
    exact isFixedPt_saddleFocusMap_zero μ ρ ω φ

/-- Helper: minimal period of `xStar ∈ (0, β]` equals `2` when `f xStar = -xStar`,
`f (-xStar) = xStar`, and `|μ| < gammaP ρ ω`. -/
private lemma minimalPeriod_eq_two_of_neg_swap {μ ρ ω φ xStar : ℝ} (hρ : 1 < ρ) (hω : 0 < ω)
    (hμ : μ < 0) (hμp : |μ| < gammaP ρ ω) (hx_ioc : xStar ∈ Ioc 0 (envelopeRoot |μ| ρ))
    (hx_neg : saddleFocusMap μ ρ ω φ xStar = -xStar)
    (hx_neg2 : saddleFocusMap μ ρ ω φ (-xStar) = xStar) :
    minimalPeriod (saddleFocusMap μ ρ ω φ) xStar = 2 := by
  have hμabs : 0 < |μ| := abs_pos.mpr hμ.ne
  have hx_per2 : IsPeriodicPt (saddleFocusMap μ ρ ω φ) 2 xStar := by
    change saddleFocusMap μ ρ ω φ (saddleFocusMap μ ρ ω φ xStar) = xStar
    rw [hx_neg, hx_neg2]
  have hpos : 0 < minimalPeriod (saddleFocusMap μ ρ ω φ) xStar :=
    hx_per2.minimalPeriod_pos (by decide)
  have hle : minimalPeriod (saddleFocusMap μ ρ ω φ) xStar ≤ 2 :=
    hx_per2.minimalPeriod_le (by decide)
  have hne1 : minimalPeriod (saddleFocusMap μ ρ ω φ) xStar ≠ 1 := by
    rw [Ne, minimalPeriod_eq_one_iff_isFixedPt]
    intro hfix
    have hβ_pos : 0 < envelopeRoot |μ| ρ :=
      envelopeRoot_pos hρ hμabs (hμp.trans (gammaP_lt_gammaG hρ hω)).le
    have hmem : xStar ∈ Icc (-envelopeRoot |μ| ρ) (envelopeRoot |μ| ρ) :=
      ⟨by linarith [hx_ioc.1, hβ_pos], hx_ioc.2⟩
    have h0 : xStar = 0 := (not_isFixedPt_saddleFocusMap_of_neg_lt_gammaP hρ hω hμ hμp hmem).mp hfix
    exact hx_ioc.1.ne' h0
  omega

/-- Existence and uniqueness of the attracting symmetric period-$2$ orbit $\{x^*, -x^*\}$
inside the negative-$\mu$ purple window $1 < \rho$, $\omega > 0$, $\mu < 0$,
$|\mu| < \gamma_p(\rho, \omega)$: there exists a unique
$x^* \in (0, \mathrm{envelopeRoot}\,|\mu|\,\rho]$ with $f(x^*) = -x^*$, $f(-x^*) = x^*$,
and $\mathrm{minimalPeriod}\,f\,x^* = 2$. -/
theorem existsUnique_periodTwo_Ioc_of_neg_lt_gammaP {μ ρ ω φ : ℝ} (hρ : 1 < ρ) (hω : 0 < ω)
    (hμ : μ < 0) (hμp : |μ| < gammaP ρ ω) :
    ∃! xStar, xStar ∈ Ioc 0 (envelopeRoot |μ| ρ) ∧
      saddleFocusMap μ ρ ω φ xStar = -xStar ∧
      saddleFocusMap μ ρ ω φ (-xStar) = xStar ∧
      minimalPeriod (saddleFocusMap μ ρ ω φ) xStar = 2 := by
  have hμabs : 0 < |μ| := abs_pos.mpr hμ.ne
  have hmu : μ = -|μ| := by rw [abs_of_neg hμ, neg_neg]
  obtain ⟨xStar, ⟨hx_ioc, hx_fix, _⟩, hx_uniq⟩ :=
    existsUnique_fixedPt_Ioc_of_lt_gammaP (μ := |μ|) (φ := φ + Real.pi) hρ hω hμabs hμp
  have hx_neg : saddleFocusMap μ ρ ω φ xStar = -xStar := by
    rw [hmu, saddleFocusMap_neg_mu, hx_fix.eq]
  have hx_neg2 : saddleFocusMap μ ρ ω φ (-xStar) = xStar := by
    rw [saddleFocusMap_neg, hx_neg, neg_neg]
  have hx_min2 := minimalPeriod_eq_two_of_neg_swap hρ hω hμ hμp hx_ioc hx_neg hx_neg2
  refine ⟨xStar, ⟨hx_ioc, hx_neg, hx_neg2, hx_min2⟩, ?_⟩
  rintro y ⟨hy_ioc, hy_neg, _, _⟩
  refine hx_uniq y ⟨hy_ioc, ?_, ?_⟩
  · rw [IsFixedPt]
    have hy' : -saddleFocusMap |μ| ρ ω (φ + Real.pi) y = -y := by
      have hy0 := hy_neg
      conv_lhs at hy0 => rw [hmu, saddleFocusMap_neg_mu]
      exact hy0
    exact neg_inj.mp hy'
  · exact (abs_deriv_saddleFocusMap_lt_one_on_Ioc hρ hω hμabs hμp hy_ioc).2

/-- Main negative-$\mu$ period-$2$ stability and symbolic-complexity theorem inside the purple
curve $\gamma_p$: for $1 < \rho$, $\omega > 0$, $\mu < 0$, $|\mu| < \gamma_p(\rho, \omega)$,
and any $\phi$:
1. $(f^{2k}(\mu)) < 0$ and $(f^{2k+1}(\mu)) > 0$ for all $k \in \mathbb{N}$;
2. $(f^{2k}(\mu)) \to -x^*$ and $(f^{2k+1}(\mu)) \to x^*$ as $k \to \infty$;
3. The relative-sign excursion sequence
   $s(n) = \mathbf{1}(\mathrm{sign}(f^n(\mu)) = \mathrm{sign}(\mu))$ is period-$2$
   ($s(n + 2) = s(n)$), so its normalized Lempel–Ziv complexity converges to $0$. -/
theorem tendsto_even_odd_iterate_mu_of_neg_lt_gammaP {μ ρ ω φ : ℝ} (hρ : 1 < ρ) (hω : 0 < ω)
    (hμ : μ < 0) (hμp : |μ| < gammaP ρ ω) :
    ∃ xStar ∈ Ioc 0 (envelopeRoot |μ| ρ),
      saddleFocusMap μ ρ ω φ xStar = -xStar ∧
      saddleFocusMap μ ρ ω φ (-xStar) = xStar ∧
      minimalPeriod (saddleFocusMap μ ρ ω φ) xStar = 2 ∧
      (∀ k : ℕ, (saddleFocusMap μ ρ ω φ)^[2 * k] μ < 0 ∧
        0 < (saddleFocusMap μ ρ ω φ)^[2 * k + 1] μ) ∧
      Tendsto (fun k ↦ (saddleFocusMap μ ρ ω φ)^[2 * k] μ) atTop (𝓝 (-xStar)) ∧
      Tendsto (fun k ↦ (saddleFocusMap μ ρ ω φ)^[2 * k + 1] μ) atTop (𝓝 xStar) ∧
      Tendsto (fun N ↦ normalizedLzComplexity
        (prefixWord (fun n ↦ decide (Real.sign ((saddleFocusMap μ ρ ω φ)^[n] μ) =
          Real.sign μ)) N)) atTop (𝓝 0) := by
  have hμabs : 0 < |μ| := abs_pos.mpr hμ.ne
  have hmu : μ = -|μ| := by rw [abs_of_neg hμ, neg_neg]
  obtain ⟨xStar, hx_ioc, hx_fix, _, hpos_it, _, hlim, _, _, _, _⟩ :=
    tendsto_iterate_mu_of_pos_lt_gammaP (μ := |μ|) (ρ := ρ) (ω := ω) (φ := φ + Real.pi)
      hρ hω hμabs hμp
  have hx_neg : saddleFocusMap μ ρ ω φ xStar = -xStar := by
    rw [hmu, saddleFocusMap_neg_mu, hx_fix.eq]
  have hx_neg2 : saddleFocusMap μ ρ ω φ (-xStar) = xStar := by
    rw [saddleFocusMap_neg, hx_neg, neg_neg]
  have hmin2 := minimalPeriod_eq_two_of_neg_swap hρ hω hμ hμp hx_ioc hx_neg hx_neg2
  have hit_formula : ∀ n : ℕ,
      (saddleFocusMap μ ρ ω φ)^[n] μ =
        (-((-1 : ℝ) ^ n)) * (saddleFocusMap |μ| ρ ω (φ + Real.pi))^[n] |μ| := fun n ↦ by
    conv_lhs => rw [hmu]
    rw [iterate_saddleFocusMap_neg, iterate_saddleFocusMap_neg_mu]; ring
  have heven_odd : ∀ k : ℕ, (saddleFocusMap μ ρ ω φ)^[2 * k] μ < 0 ∧
      0 < (saddleFocusMap μ ρ ω φ)^[2 * k + 1] μ := fun k ↦ by
    have hev : (saddleFocusMap μ ρ ω φ)^[2 * k] μ =
        -(saddleFocusMap |μ| ρ ω (φ + Real.pi))^[2 * k] |μ| := by
      rw [hit_formula (2 * k), pow_mul, neg_one_sq, one_pow]; ring
    have hod : (saddleFocusMap μ ρ ω φ)^[2 * k + 1] μ =
        (saddleFocusMap |μ| ρ ω (φ + Real.pi))^[2 * k + 1] |μ| := by
      rw [hit_formula (2 * k + 1), pow_succ', pow_mul, neg_one_sq, one_pow]; ring
    rw [hev, hod]
    exact ⟨neg_lt_zero.mpr (hpos_it (2 * k)).1, (hpos_it (2 * k + 1)).1⟩
  have hlim_even : Tendsto (fun k ↦ (saddleFocusMap μ ρ ω φ)^[2 * k] μ) atTop (𝓝 (-xStar)) := by
    have hneg := (hlim.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩ :
      Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop)).neg
    refine hneg.congr fun k ↦ ?_
    change -(saddleFocusMap |μ| ρ ω (φ + Real.pi))^[2 * k] |μ| = _
    rw [hit_formula (2 * k), pow_mul, neg_one_sq, one_pow]; ring
  have hlim_odd : Tendsto (fun k ↦ (saddleFocusMap μ ρ ω φ)^[2 * k + 1] μ) atTop (𝓝 xStar) := by
    have hpos_lim := hlim.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩ :
      Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop)
    refine hpos_lim.congr fun k ↦ ?_
    change (saddleFocusMap |μ| ρ ω (φ + Real.pi))^[2 * k + 1] |μ| = _
    rw [hit_formula (2 * k + 1), pow_succ', pow_mul, neg_one_sq, one_pow]; ring
  have hs_per : ∀ n : ℕ,
      decide (Real.sign ((saddleFocusMap μ ρ ω φ)^[n + 2] μ) = Real.sign μ) =
      decide (Real.sign ((saddleFocusMap μ ρ ω φ)^[n] μ) = Real.sign μ) := fun n ↦ by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h1 : (saddleFocusMap μ ρ ω φ)^[k + k + 2] μ < 0 := by
        simpa [two_mul, mul_add] using (heven_odd (k + 1)).1
      have h0 : (saddleFocusMap μ ρ ω φ)^[k + k] μ < 0 := by
        simpa [two_mul] using (heven_odd k).1
      rw [Real.sign_of_neg h1, Real.sign_of_neg h0]
    · have h1 : 0 < (saddleFocusMap μ ρ ω φ)^[2 * k + 1 + 2] μ := by
        simpa [mul_add, add_assoc] using (heven_odd (k + 1)).2
      have h0 : 0 < (saddleFocusMap μ ρ ω φ)^[2 * k + 1] μ := (heven_odd k).2
      rw [Real.sign_of_pos h1, Real.sign_of_pos h0]
  have hlz := tendsto_normalizedLzComplexity_eventually_period_two
    (s := fun n ↦ decide (Real.sign ((saddleFocusMap μ ρ ω φ)^[n] μ) = Real.sign μ))
    ⟨0, fun n _ ↦ hs_per n⟩
  exact ⟨xStar, hx_ioc, hx_neg, hx_neg2, hmin2, heven_odd, hlim_even, hlim_odd, hlz⟩

end PurpleContractionAndStability

/-! ### 3. Global compact invariant interval for `ρ < 1` -/

section ShilnikovGlobalBound

/-- Global trajectory bound $(|\mu| + 1)^{1/(1-\rho)}$ for the $\mathbb{Z}_2$-symmetric
saddle-focus map in the Shilnikov / sublinear regime $0 \le \rho < 1$. -/
noncomputable def shilnikovBound (μ ρ : ℝ) : ℝ := (|μ| + 1) ^ (1 / (1 - ρ))

theorem shilnikovBound_def (μ ρ : ℝ) : shilnikovBound μ ρ = (|μ| + 1) ^ (1 / (1 - ρ)) := rfl

@[simp, grind =]
theorem shilnikovBound_apply (μ ρ : ℝ) : shilnikovBound μ ρ = (|μ| + 1) ^ (1 / (1 - ρ)) := rfl

/-- For $\rho < 1$, `shilnikovBound μ ρ` satisfies $1 \le \mathrm{shilnikovBound}\,\mu\,\rho$. -/
theorem one_le_shilnikovBound (μ : ℝ) {ρ : ℝ} (hρ : ρ < 1) : 1 ≤ shilnikovBound μ ρ := by
  rw [shilnikovBound_apply]
  exact Real.one_le_rpow (by linarith [abs_nonneg μ]) (div_nonneg zero_le_one (sub_pos.mpr hρ).le)

/-- Envelope identity $| \mu | + \beta^\rho \le \beta$ for any $0 \le \rho < 1$ and
$\beta \ge \mathrm{shilnikovBound}\,\mu\,\rho$. -/
theorem abs_add_rpow_le_self_of_shilnikovBound_le {μ ρ β : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hβ : shilnikovBound μ ρ ≤ β) : |μ| + β ^ ρ ≤ β := by
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have h1_le_β : 1 ≤ β := (one_le_shilnikovBound μ hρ₁).trans hβ
  have hβ_pos : 0 < β := zero_lt_one.trans_le h1_le_β
  have hμ1_le : |μ| + 1 ≤ β ^ (1 - ρ) := by
    have hpow := Real.rpow_le_rpow (one_le_shilnikovBound μ hρ₁ |>.trans' zero_le_one) hβ h1mρ.le
    rw [shilnikovBound_apply, ← Real.rpow_mul (by linarith [abs_nonneg μ])] at hpow
    rwa [one_div_mul_cancel h1mρ.ne', Real.rpow_one] at hpow
  have hpow_mul : β ^ (1 - ρ) * β ^ ρ = β := by
    rw [← Real.rpow_add hβ_pos, sub_add_cancel, Real.rpow_one]
  have hprod : (|μ| + 1) * β ^ ρ ≤ β := calc
    (|μ| + 1) * β ^ ρ ≤ β ^ (1 - ρ) * β ^ ρ :=
      mul_le_mul_of_nonneg_right hμ1_le (Real.rpow_nonneg hβ_pos.le ρ)
    _ = β := hpow_mul
  have hμ_le := le_mul_of_one_le_right (abs_nonneg μ) (Real.one_le_rpow h1_le_β hρ₀)
  linarith [Real.rpow_le_self_of_one_le h1_le_β hρ₁.le]

/-- For $0 \le \rho < 1$, every symmetric compact interval $[-\beta, \beta]$ with
$\beta \ge \mathrm{shilnikovBound}\,\mu\,\rho$ is forward-invariant under
`saddleFocusMap μ ρ ω φ`. -/
theorem mapsTo_saddleFocusMap_Icc_of_lt_one {μ ρ ω φ β : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hβ : shilnikovBound μ ρ ≤ β) :
    MapsTo (saddleFocusMap μ ρ ω φ) (Icc (-β) β) (Icc (-β) β) := fun x hx ↦ by
  rw [mem_Icc, ← abs_le] at hx ⊢
  linarith [abs_saddleFocusMap_le hρ₀ μ ω φ x, Real.rpow_le_rpow (abs_nonneg x) hx hρ₀,
    abs_add_rpow_le_self_of_shilnikovBound_le hρ₀ hρ₁ hβ]

/-- Global uniform trajectory bound for $0 \le \rho < 1$: every forward iterate of $x_1 = \mu$
satisfies $|f^n(\mu)| \le \mathrm{shilnikovBound}\,\mu\,\rho$. -/
theorem abs_iterate_saddleFocusMap_le_shilnikovBound {μ ρ ω φ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (n : ℕ) : |(saddleFocusMap μ ρ ω φ)^[n] μ| ≤ shilnikovBound μ ρ := by
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hμ_le : |μ| ≤ shilnikovBound μ ρ := by
    refine (show |μ| ≤ |μ| + 1 by linarith).trans (Real.self_le_rpow_of_one_le
      (by linarith [abs_nonneg μ]) ?_)
    rw [one_le_div h1mρ]; linarith
  have hmaps := mapsTo_saddleFocusMap_Icc_of_lt_one (μ := μ) (ω := ω) (φ := φ) hρ₀ hρ₁ le_rfl
  exact (mem_Icc.mp (hmaps.iterate n (mem_Icc.mpr (abs_le.mp hμ_le))) |> abs_le.mpr)

end ShilnikovGlobalBound

end Papers.arxiv_2307_14518
end
