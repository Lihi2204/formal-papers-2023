module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Elisa Calzola, Giacomo
   Dimarco, "A data-driven kinetic model for opinion dynamics with social network contacts",
   arXiv:2307.00906 (v1), https://arxiv.org/abs/2307.00906, DOI:
   https://doi.org/10.1017/S0956792524000068. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00906.Defs
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Binary Opinion Interaction Bounds and Weak Boltzmann Collision Symmetry

Formalization of Section 3.1 of Giacomo Albi, Elisa Calzola, and Giacomo Dimarco,
*"A data-driven kinetic model for opinion dynamics with social network contacts"*,
`arXiv:2307.00906v1` (*Eur. J. Appl. Math.* 36 (2025), 264–290), proved under standard Lean
axioms.

## Main results

* `Papers.«arxiv-2307.00906».opinionPost_zero_noise_mem_Icc`,
  `opinionPostPartner_zero_noise_mem_Icc`, `opinionPost_mem_Icc_of_pointwise`: deterministic and
  pointwise noisy opinion invariance on $[-1, 1]$.
* `Papers.«arxiv-2307.00906».opinionPost_mem_Icc`, `opinionPostPartner_mem_Icc`,
  `opinionPost_mem_Icc_nonvacuous`: sharp uniform opinion invariance using `propensitySup` and
  `diffusionMargin`, together with a joint non-vacuity witness on $D(v, c) = 1 - v^2$.
* `Papers.«arxiv-2307.00906».not_opinionPost_mem_Icc_of_min_gammaStar`: smooth counterexample
  showing `propensityInf` violates $[-1, 1]$ invariance on $D(v, c) = 1 - v^2$ and $1 - |v|$.
* `Papers.«arxiv-2307.00906».jointBoltzmannWeakRHS_const_one`,
  `jointBoltzmannWeakRHS_eq_single_gain_loss`: mass conservation and exchange-symmetry reduction
  for the weak coupled Boltzmann operator.

## Source correspondence

* Section 3.1 (`\label{model}`): `\label{eq.trules}`, `\label{kine-ww}`, `\label{bounds}`,
  `\label{bounds2}`.
-/

public section

namespace Papers.arxiv_2307_00906

open MeasureTheory Set
open scoped ENNReal NNReal

/-! ### Binary opinion interaction bounds and uniform invariance -/

/-- Deterministic post-interaction opinion invariance on $[-1, 1]$ when $\xi = 0$ and
$\alpha P(v, v_*, c, c_*) \in [0, 1]$. -/
theorem opinionPost_zero_noise_mem_Icc {α v vStar c cStar : ℝ}
    {P : ℝ → ℝ → ℝ → ℝ → ℝ} {D : ℝ → ℝ → ℝ}
    (hv : v ∈ Icc (-1 : ℝ) 1) (hvStar : vStar ∈ Icc (-1 : ℝ) 1)
    (hγ0 : 0 ≤ α * P v vStar c cStar) (hγ1 : α * P v vStar c cStar ≤ 1) :
    opinionPost α P D v vStar c cStar 0 ∈ Icc (-1 : ℝ) 1 := by
  rw [opinionPost_apply]; rcases hv with ⟨_, _⟩; rcases hvStar with ⟨_, _⟩
  constructor <;> nlinarith

/-- Deterministic partner post-interaction opinion invariance on $[-1, 1]$ when $\xi_* = 0$ and
$\alpha P(v_*, v, c_*, c) \in [0, 1]$. -/
theorem opinionPostPartner_zero_noise_mem_Icc {α v vStar c cStar : ℝ}
    {P : ℝ → ℝ → ℝ → ℝ → ℝ} {D : ℝ → ℝ → ℝ}
    (hv : v ∈ Icc (-1 : ℝ) 1) (hvStar : vStar ∈ Icc (-1 : ℝ) 1)
    (hγ0 : 0 ≤ α * P vStar v cStar c) (hγ1 : α * P vStar v cStar c ≤ 1) :
    opinionPostPartner α P D v vStar c cStar 0 ∈ Icc (-1 : ℝ) 1 := by
  rw [opinionPostPartner_eq_opinionPost]
  exact opinionPost_zero_noise_mem_Icc hvStar hv hγ0 hγ1

/-- Pointwise noisy post-interaction opinion bound on $[-1, 1]$ whenever
$|\xi| D(v, c) \le (1 - \alpha P(v, v_*, c, c_*))(1 - |v|)$. -/
theorem opinionPost_mem_Icc_of_pointwise {α v vStar c cStar ξ : ℝ}
    {P : ℝ → ℝ → ℝ → ℝ → ℝ} {D : ℝ → ℝ → ℝ}
    (hv : v ∈ Icc (-1 : ℝ) 1) (hvStar : vStar ∈ Icc (-1 : ℝ) 1)
    (hγ0 : 0 ≤ α * P v vStar c cStar) (hγ1 : α * P v vStar c cStar ≤ 1) (hD : 0 ≤ D v c)
    (hξ : |ξ| * D v c ≤ (1 - α * P v vStar c cStar) * (1 - |v|)) :
    opinionPost α P D v vStar c cStar ξ ∈ Icc (-1 : ℝ) 1 := by
  rw [opinionPost_apply]; rcases hv with ⟨_, _⟩; rcases hvStar with ⟨_, _⟩
  have hξ_le : ξ * D v c ≤ |ξ| * D v c := mul_le_mul_of_nonneg_right (le_abs_self ξ) hD
  have hξ_ge : -(|ξ| * D v c) ≤ ξ * D v c := by nlinarith [neg_abs_le ξ]
  by_cases hv0 : 0 ≤ v
  · rw [abs_of_nonneg hv0] at hξ; constructor <;> nlinarith
  · push Not at hv0; rw [abs_of_neg hv0] at hξ; constructor <;> nlinarith

private lemma nonempty_propensityRange (P : ℝ → ℝ → ℝ → ℝ → ℝ) :
    { y : ℝ | ∃ v ∈ Icc (-1 : ℝ) 1, ∃ vStar ∈ Icc (-1 : ℝ) 1,
      ∃ c > (0 : ℝ), ∃ cStar > (0 : ℝ), y = P v vStar c cStar }.Nonempty := by
  refine ⟨P 0 0 1 1, 0, ?_, 0, ?_, 1, zero_lt_one, 1, zero_lt_one, rfl⟩ <;>
    exact ⟨by norm_num, by norm_num⟩

/-- Every propensity value on $[-1, 1]^2 \times (0, \infty)^2$ is bounded above by
`propensitySup P`, which itself lies in $[0, 1]$ when $0 \le P \le 1$. -/
theorem le_propensitySup_and_mem_Icc {P : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hP : ∀ w ∈ Icc (-1 : ℝ) 1, ∀ wStar ∈ Icc (-1 : ℝ) 1, ∀ x > 0, ∀ xStar > 0,
      0 ≤ P w wStar x xStar ∧ P w wStar x xStar ≤ 1)
    {v vStar c cStar : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) (hvStar : vStar ∈ Icc (-1 : ℝ) 1)
    (hc : 0 < c) (hcStar : 0 < cStar) :
    P v vStar c cStar ≤ propensitySup P ∧ propensitySup P ∈ Icc (0 : ℝ) 1 := by
  rw [propensitySup_def]
  have hBdd : BddAbove { y : ℝ | ∃ v ∈ Icc (-1 : ℝ) 1, ∃ vStar ∈ Icc (-1 : ℝ) 1,
      ∃ c > (0 : ℝ), ∃ cStar > (0 : ℝ), y = P v vStar c cStar } := by
    refine ⟨1, ?_⟩
    rintro y ⟨w, hw, wStar, hwStar, x, hx, xStar, hxStar, rfl⟩
    exact (hP w hw wStar hwStar x hx xStar hxStar).2
  have hMem : P v vStar c cStar ∈ { y : ℝ | ∃ w ∈ Icc (-1 : ℝ) 1, ∃ wStar ∈ Icc (-1 : ℝ) 1,
      ∃ x > (0 : ℝ), ∃ xStar > (0 : ℝ), y = P w wStar x xStar } :=
    ⟨v, hv, vStar, hvStar, c, hc, cStar, hcStar, rfl⟩
  have hle : P v vStar c cStar ≤ sSup _ := le_csSup hBdd hMem
  refine ⟨hle, ⟨le_trans (hP v hv vStar hvStar c hc cStar hcStar).1 hle, ?_⟩⟩
  refine csSup_le (nonempty_propensityRange P) ?_
  rintro y ⟨w, hw, wStar, hwStar, x, hx, xStar, hxStar, rfl⟩
  exact (hP w hw wStar hwStar x hx xStar hxStar).2

private lemma bddBelow_diffusionMarginSet {D : ℝ → ℝ → ℝ}
    (hD : ∀ w ∈ Icc (-1 : ℝ) 1, ∀ x > 0, 0 ≤ D w x) : BddBelow (diffusionMarginSet D) := by
  refine ⟨0, fun y hy ↦ ?_⟩
  rw [mem_diffusionMarginSet_iff] at hy
  rcases hy with ⟨w, hw, x, hx, _, rfl⟩
  exact div_nonneg (by linarith [abs_le.mpr hw]) (hD w hw x hx)

/-- Sharp uniform post-interaction opinion bound on $[-1, 1]$ for the first interacting agent,
using `propensitySup` ($\gamma^* = \alpha \sup P$) and `diffusionMargin`. -/
theorem opinionPost_mem_Icc {α v vStar c cStar ξ : ℝ}
    {P : ℝ → ℝ → ℝ → ℝ → ℝ} {D : ℝ → ℝ → ℝ}
    (hv : v ∈ Icc (-1 : ℝ) 1) (hvStar : vStar ∈ Icc (-1 : ℝ) 1) (hc : 0 < c) (hcStar : 0 < cStar)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    (hP : ∀ w ∈ Icc (-1 : ℝ) 1, ∀ wStar ∈ Icc (-1 : ℝ) 1, ∀ x > 0, ∀ xStar > 0,
      0 ≤ P w wStar x xStar ∧ P w wStar x xStar ≤ 1)
    (hD : ∀ w ∈ Icc (-1 : ℝ) 1, ∀ x > 0, 0 ≤ D w x)
    (hξ : (∃ w ∈ Icc (-1 : ℝ) 1, ∃ x > 0, D w x ≠ 0) →
      |ξ| ≤ (1 - α * propensitySup P) * diffusionMargin D) :
    opinionPost α P D v vStar c cStar ξ ∈ Icc (-1 : ℝ) 1 := by
  have hPv := hP v hv vStar hvStar c hc cStar hcStar
  have hγ0 : 0 ≤ α * P v vStar c cStar := mul_nonneg hα0.le hPv.1
  have hγ1 : α * P v vStar c cStar ≤ 1 := by nlinarith [hPv.2]
  by_cases hD0 : D v c = 0
  · rw [show opinionPost α P D v vStar c cStar ξ = opinionPost α P D v vStar c cStar 0 by
      simp [hD0]]
    exact opinionPost_zero_noise_mem_Icc hv hvStar hγ0 hγ1
  · refine opinionPost_mem_Icc_of_pointwise hv hvStar hγ0 hγ1 (hD v hv c hc) ?_
    have hDpos : 0 < D v c := lt_of_le_of_ne (hD v hv c hc) (Ne.symm hD0)
    have hSup := le_propensitySup_and_mem_Icc hP hv hvStar hc hcStar
    have hd_le : diffusionMargin D ≤ (1 - |v|) / D v c := by
      rw [diffusionMargin_def]
      exact csInf_le (bddBelow_diffusionMarginSet hD)
        ((mem_diffusionMarginSet_iff _ _).mpr ⟨v, hv, c, hc, hD0, rfl⟩)
    have hd_mul : diffusionMargin D * D v c ≤ 1 - |v| := (le_div_iff₀ hDpos).mp hd_le
    have habs : |v| ≤ 1 := abs_le.mpr hv
    calc
      |ξ| * D v c ≤ (1 - α * propensitySup P) * diffusionMargin D * D v c :=
        mul_le_mul_of_nonneg_right (hξ ⟨v, hv, c, hc, hD0⟩) hDpos.le
      _ ≤ (1 - α * propensitySup P) * (1 - |v|) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hd_mul (by nlinarith [hSup.2.2])
      _ ≤ (1 - α * P v vStar c cStar) * (1 - |v|) :=
        mul_le_mul_of_nonneg_right (by nlinarith [hSup.1]) (by linarith)

/-- Sharp uniform post-interaction opinion bound on $[-1, 1]$ for the partner agent. -/
theorem opinionPostPartner_mem_Icc {α v vStar c cStar ξStar : ℝ}
    {P : ℝ → ℝ → ℝ → ℝ → ℝ} {D : ℝ → ℝ → ℝ}
    (hv : v ∈ Icc (-1 : ℝ) 1) (hvStar : vStar ∈ Icc (-1 : ℝ) 1) (hc : 0 < c) (hcStar : 0 < cStar)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    (hP : ∀ w ∈ Icc (-1 : ℝ) 1, ∀ wStar ∈ Icc (-1 : ℝ) 1, ∀ x > 0, ∀ xStar > 0,
      0 ≤ P w wStar x xStar ∧ P w wStar x xStar ≤ 1)
    (hD : ∀ w ∈ Icc (-1 : ℝ) 1, ∀ x > 0, 0 ≤ D w x)
    (hξStar : (∃ w ∈ Icc (-1 : ℝ) 1, ∃ x > 0, D w x ≠ 0) →
      |ξStar| ≤ (1 - α * propensitySup P) * diffusionMargin D) :
    opinionPostPartner α P D v vStar c cStar ξStar ∈ Icc (-1 : ℝ) 1 := by
  rw [opinionPostPartner_eq_opinionPost]
  exact opinionPost_mem_Icc hvStar hv hcStar hc hα0 hα1 hP hD hξStar

/-- The quadratic boundary-vanishing diffusion $D(v, c) = 1 - v^2$ has uniform diffusion margin
$d = 1 / 2$. -/
theorem diffusionMargin_one_sub_sq : diffusionMargin (fun v _ ↦ 1 - v ^ 2) = 1 / 2 := by
  rw [diffusionMargin_def]
  have hne : (diffusionMarginSet (fun v _ ↦ 1 - v ^ 2)).Nonempty :=
    ⟨1, (mem_diffusionMarginSet_iff _ _).mpr
      ⟨0, ⟨by norm_num, by norm_num⟩, 1, zero_lt_one, by norm_num, by norm_num⟩⟩
  have hlb : ∀ y ∈ diffusionMarginSet (fun v _ ↦ 1 - v ^ 2), (1 / 2 : ℝ) ≤ y := by
    rintro y hy; rw [mem_diffusionMarginSet_iff] at hy
    rcases hy with ⟨v, hv, _, _, hDne, rfl⟩
    have hDpos : 0 < 1 - v ^ 2 := by
      have : |v| < 1 := lt_of_le_of_ne (abs_le.mpr hv) fun heq ↦ by
        have hv2 : v ^ 2 = 1 := by rw [← sq_abs, heq, one_pow]
        exact hDne (by linarith)
      rw [← sq_abs]; nlinarith [abs_nonneg v]
    rw [le_div_iff₀ hDpos, ← sq_abs v]; nlinarith [abs_nonneg v, abs_le.mpr hv]
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (le_csInf hne hlb)
  set t : ℝ := min (1 / 2) ε
  have ht_pos : 0 < t := lt_min (by norm_num) hε
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_eps : t ≤ ε := min_le_right _ _
  have hDpos : 0 < 1 - (1 - t) ^ 2 := by nlinarith
  have hy_mem : (1 - |1 - t|) / (1 - (1 - t) ^ 2) ∈
      diffusionMarginSet (fun w _ ↦ 1 - w ^ 2) :=
    (mem_diffusionMarginSet_iff _ _).mpr
      ⟨1 - t, ⟨by linarith, by linarith⟩, 1, zero_lt_one, hDpos.ne', rfl⟩
  refine lt_of_le_of_lt (csInf_le ⟨1 / 2, hlb⟩ hy_mem) ?_
  rw [abs_of_nonneg (by linarith : 0 ≤ 1 - t), div_lt_iff₀ hDpos]
  calc 1 - (1 - t) = t * 1 := by ring
    _ < t * ((1 / 2 + ε) * (2 - t)) := mul_lt_mul_of_pos_left (by nlinarith) ht_pos
    _ = (1 / 2 + ε) * (1 - (1 - t) ^ 2) := by ring

/-- For piecewise-linear diffusion $D(v, c) = 1 - |v|$, the active diffusion-margin set equals
$\{1\}$. -/
theorem diffusionMarginSet_one_sub_abs : diffusionMarginSet (fun v _ ↦ 1 - |v|) = {1} := by
  ext y; rw [mem_diffusionMarginSet_iff, mem_singleton_iff]
  refine ⟨by rintro ⟨v, _, _, _, hDne, rfl⟩; exact div_self hDne, ?_⟩
  rintro rfl; exact ⟨0, ⟨by norm_num, by norm_num⟩, 1, zero_lt_one, by norm_num, by norm_num⟩

/-- The piecewise-linear boundary diffusion $D(v, c) = 1 - |v|$ has attained margin $d = 1$. -/
theorem diffusionMargin_one_sub_abs : diffusionMargin (fun v _ ↦ 1 - |v|) = 1 := by
  rw [diffusionMargin_def, diffusionMarginSet_one_sub_abs, csInf_singleton]

/-- Intended-domain joint non-vacuity witness for uniform opinion invariance on
$P(v, v_*, c, c_*) = (1 + v_*^2) / 2$, $D(v, c) = 1 - v^2$, $\alpha = 1 / 4$, and $\xi = 1 / 8$. -/
theorem opinionPost_mem_Icc_nonvacuous :
    let P : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ vStar _ _ ↦ (1 + vStar ^ 2) / 2
    let D : ℝ → ℝ → ℝ := fun v _ ↦ 1 - v ^ 2
    propensitySup P = 1 ∧ diffusionMargin D = 1 / 2 ∧ (1 / 8 : ℝ) ≠ 0 ∧
      |(1 / 8 : ℝ)| ≤ (1 - (1 / 4) * propensitySup P) * diffusionMargin D ∧
      ∀ v ∈ Icc (-1 : ℝ) 1, ∀ vStar ∈ Icc (-1 : ℝ) 1, ∀ c > 0, ∀ cStar > 0,
        opinionPost (1 / 4) P D v vStar c cStar (1 / 8) ∈ Icc (-1 : ℝ) 1 := by
  intro P D
  have hP : ∀ w ∈ Icc (-1 : ℝ) 1, ∀ wStar ∈ Icc (-1 : ℝ) 1, ∀ x > 0, ∀ xStar > 0,
      0 ≤ P w wStar x xStar ∧ P w wStar x xStar ≤ 1 := by
    intro _ _ wStar ⟨_, _⟩ _ _ _ _; dsimp only [P]; constructor <;> nlinarith
  have hSup : propensitySup P = 1 := by
    have h1 := le_propensitySup_and_mem_Icc hP (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num)
      (show (1 : ℝ) ∈ Icc (-1) 1 by norm_num) zero_lt_one zero_lt_one
    linarith [h1.1, h1.2.2, show P 0 1 1 1 = 1 by norm_num [P]]
  have hMarg : diffusionMargin D = 1 / 2 := diffusionMargin_one_sub_sq
  have hNoise : |(1 / 8 : ℝ)| ≤ (1 - (1 / 4) * propensitySup P) * diffusionMargin D := by
    rw [hSup, hMarg]; norm_num
  refine ⟨hSup, hMarg, by norm_num, hNoise, fun v hv vStar hvStar c hc cStar hcStar ↦
    opinionPost_mem_Icc hv hvStar hc hcStar (by norm_num) (by norm_num) hP
      (fun w ⟨_, _⟩ _ _ ↦ by dsimp only [D]; nlinarith) (fun _ ↦ hNoise)⟩

/-- Smooth counterexample showing that replacing `propensitySup` by `propensityInf` violates
$[-1, 1]$ invariance for both $D(v, c) = 1 - v^2$ and $D(v, c) = 1 - |v|$. -/
theorem not_opinionPost_mem_Icc_of_min_gammaStar :
    let P : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ vStar _ _ ↦ 1 / 5 + (4 / 5) * vStar ^ 2
    (∀ v ∈ Icc (-1 : ℝ) 1, ∀ vStar ∈ Icc (-1 : ℝ) 1, ∀ c > 0, ∀ cStar > 0,
      0 < P v vStar c cStar ∧ P v vStar c cStar ≤ 1) ∧
    propensityInf P = 1 / 5 ∧ P 0 0 1 1 = propensityInf P ∧
    (|(9 / 20 : ℝ)| ≤
        (1 - (1 / 2) * propensityInf P) * diffusionMargin (fun v _ ↦ 1 - v ^ 2) ∧
      1 < opinionPost (1 / 2) P (fun v _ ↦ 1 - v ^ 2) (3 / 5) 1 1 1 (9 / 20) ∧
      opinionPost (1 / 2) P (fun v _ ↦ 1 - v ^ 2) (3 / 5) 1 1 1 (9 / 20) ∉ Icc (-1 : ℝ) 1) ∧
    (|(9 / 10 : ℝ)| ≤
        (1 - (1 / 2) * propensityInf P) * diffusionMargin (fun v _ ↦ 1 - |v|) ∧
      1 < opinionPost (1 / 2) P (fun v _ ↦ 1 - |v|) 0 1 1 1 (9 / 10) ∧
      opinionPost (1 / 2) P (fun v _ ↦ 1 - |v|) 0 1 1 1 (9 / 10) ∉ Icc (-1 : ℝ) 1) := by
  intro P
  have hPbounds : ∀ v ∈ Icc (-1 : ℝ) 1, ∀ vStar ∈ Icc (-1 : ℝ) 1, ∀ c > 0, ∀ cStar > 0,
      0 < P v vStar c cStar ∧ P v vStar c cStar ≤ 1 := by
    intro _ _ vStar ⟨_, _⟩ _ _ _ _; dsimp only [P]; constructor <;> nlinarith [sq_nonneg vStar]
  have hInf : propensityInf P = 1 / 5 := by
    rw [propensityInf_def]
    have hlb : ∀ y ∈ { y : ℝ | ∃ v ∈ Icc (-1 : ℝ) 1, ∃ vStar ∈ Icc (-1 : ℝ) 1,
        ∃ c > (0 : ℝ), ∃ cStar > (0 : ℝ), y = P v vStar c cStar }, (1 / 5 : ℝ) ≤ y := by
      rintro y ⟨_, _, vStar, _, _, _, _, _, rfl⟩; dsimp only [P]; nlinarith [sq_nonneg vStar]
    refine le_antisymm ?_ (le_csInf (nonempty_propensityRange P) hlb)
    exact csInf_le ⟨1 / 5, hlb⟩ ⟨0, ⟨by norm_num, by norm_num⟩, 0, ⟨by norm_num, by norm_num⟩,
      1, zero_lt_one, 1, zero_lt_one, by norm_num [P]⟩
  have hSqGt : 1 < opinionPost (1 / 2) P (fun v _ ↦ 1 - v ^ 2) (3 / 5) 1 1 1 (9 / 20) := by
    rw [opinionPost_apply]; norm_num [P]
  have hAbsGt : 1 < opinionPost (1 / 2) P (fun v _ ↦ 1 - |v|) 0 1 1 1 (9 / 10) := by
    rw [opinionPost_apply]; norm_num [P]
  refine ⟨hPbounds, hInf, by rw [hInf]; norm_num [P],
    ⟨by rw [hInf, diffusionMargin_one_sub_sq]; norm_num, hSqGt, fun h ↦ by linarith [h.2]⟩,
    ⟨by rw [hInf, diffusionMargin_one_sub_abs]; norm_num, hAbsGt, fun h ↦ by linarith [h.2]⟩⟩

/-! ### Weak Boltzmann collision operator symmetry and mass conservation -/

/-- The restricted Lebesgue state measure on $[-1, 1] \times (0, \infty)$ is $\sigma$-finite. -/
instance instSigmaFiniteStateMeasure : SigmaFinite stateMeasure := by
  rw [stateMeasure_def]; infer_instance

/-- Conservation of any constant test observable under the weak coupled Boltzmann operator. -/
theorem jointBoltzmannWeakRHS_const (α μ δ cBar : ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (Pnoise : Measure (ℝ × ℝ × ℝ × ℝ)) (f : ℝ → ℝ → ℝ) (c₀ : ℝ) :
    jointBoltzmannWeakRHS α μ δ cBar P D Pnoise f (fun _ ↦ c₀) = 0 := by
  rw [jointBoltzmannWeakRHS_def]; simp

/-- Conservation of total mass ($\varphi \equiv 1$) for the weak coupled Boltzmann operator. -/
@[simp]
theorem jointBoltzmannWeakRHS_const_one (α μ δ cBar : ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (Pnoise : Measure (ℝ × ℝ × ℝ × ℝ)) (f : ℝ → ℝ → ℝ) :
    jointBoltzmannWeakRHS α μ δ cBar P D Pnoise f (fun _ ↦ 1) = 0 := by
  exact jointBoltzmannWeakRHS_const α μ δ cBar P D Pnoise f 1

/-- Under exchange symmetry of the noise law $(\xi, \xi_*, \eta, \eta_*) \mapsto
(\xi_*, \xi, \eta_*, \eta)$, the weak Boltzmann right-hand side reduces to the single-agent
gain-loss integral without the factor $1 / 2$. -/
theorem jointBoltzmannWeakRHS_eq_single_gain_loss (α μ δ cBar : ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (Pnoise : Measure (ℝ × ℝ × ℝ × ℝ)) (f : ℝ → ℝ → ℝ) (φ : ℝ × ℝ → ℝ)
    (hSymm : Pnoise.map (fun ω ↦ (ω.2.1, ω.1, ω.2.2.2, ω.2.2.1)) = Pnoise)
    (hIntZ : ∀ ω : ℝ × ℝ × ℝ × ℝ, Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (φ (opinionPost α P D p.1.1 p.2.1 p.1.2 p.2.2 ω.1, contactPost μ δ cBar p.1.2 ω.2.2.1) -
        φ p.1) * f p.2.1 p.2.2 * f p.1.1 p.1.2) (stateMeasure.prod stateMeasure))
    (hIntΩ : Integrable (fun ω ↦ ∫ z, (∫ zStar,
      (φ (opinionPost α P D z.1 zStar.1 z.2 zStar.2 ω.1, contactPost μ δ cBar z.2 ω.2.2.1) -
        φ z) * f zStar.1 zStar.2 * f z.1 z.2 ∂stateMeasure) ∂stateMeasure) Pnoise) :
    jointBoltzmannWeakRHS α μ δ cBar P D Pnoise f φ =
      ∫ ω, (∫ z, (∫ zStar,
        (φ (opinionPost α P D z.1 zStar.1 z.2 zStar.2 ω.1, contactPost μ δ cBar z.2 ω.2.2.1) -
          φ z) * f zStar.1 zStar.2 * f z.1 z.2 ∂stateMeasure) ∂stateMeasure) ∂Pnoise := by
  set σSwap : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ := fun ω ↦ (ω.2.1, ω.1, ω.2.2.2, ω.2.2.1)
  have hMeasSwap : Measurable σSwap := by fun_prop
  set G : (ℝ × ℝ × ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun ω z zStar ↦
    (φ (opinionPost α P D z.1 zStar.1 z.2 zStar.2 ω.1, contactPost μ δ cBar z.2 ω.2.2.1) - φ z) *
      f zStar.1 zStar.2 * f z.1 z.2
  set I : (ℝ × ℝ × ℝ × ℝ) → ℝ := fun ω ↦ ∫ z, (∫ zStar, G ω z zStar ∂stateMeasure) ∂stateMeasure
  have hInner : ∀ ω,
      ∫ z, (∫ zStar,
        (φ (opinionPost α P D z.1 zStar.1 z.2 zStar.2 ω.1, contactPost μ δ cBar z.2 ω.2.2.1) +
          φ (opinionPostPartner α P D z.1 zStar.1 z.2 zStar.2 ω.2.1,
              contactPost μ δ cBar zStar.2 ω.2.2.2) -
          φ z - φ zStar) * f zStar.1 zStar.2 * f z.1 z.2 ∂stateMeasure) ∂stateMeasure =
        I ω + I (σSwap ω) := by
    intro ω
    have hInt1 : Integrable (Function.uncurry (G ω)) (stateMeasure.prod stateMeasure) := hIntZ ω
    have hInt2 : Integrable (Function.uncurry fun z zStar ↦ G (σSwap ω) zStar z)
        (stateMeasure.prod stateMeasure) :=
      Measure.measurePreserving_swap.integrable_comp_of_integrable (hIntZ (σSwap ω))
    have hcongr : (fun z ↦ ∫ zStar,
        (φ (opinionPost α P D z.1 zStar.1 z.2 zStar.2 ω.1, contactPost μ δ cBar z.2 ω.2.2.1) +
          φ (opinionPostPartner α P D z.1 zStar.1 z.2 zStar.2 ω.2.1,
              contactPost μ δ cBar zStar.2 ω.2.2.2) -
          φ z - φ zStar) * f zStar.1 zStar.2 * f z.1 z.2 ∂stateMeasure) =ᵐ[stateMeasure]
        fun z ↦ (∫ zStar, G ω z zStar ∂stateMeasure) +
          (∫ zStar, G (σSwap ω) zStar z ∂stateMeasure) := by
      filter_upwards [hInt1.prod_right_ae, hInt2.prod_right_ae] with z hz1 hz2
      have hpt : ∀ zStar,
          (φ (opinionPost α P D z.1 zStar.1 z.2 zStar.2 ω.1, contactPost μ δ cBar z.2 ω.2.2.1) +
            φ (opinionPostPartner α P D z.1 zStar.1 z.2 zStar.2 ω.2.1,
                contactPost μ δ cBar zStar.2 ω.2.2.2) -
            φ z - φ zStar) * f zStar.1 zStar.2 * f z.1 z.2 =
          G ω z zStar + G (σSwap ω) zStar z := fun zStar ↦ by
        rw [opinionPostPartner_eq_opinionPost]; dsimp only [G, σSwap]; ring
      simp_rw [hpt]; exact integral_add hz1 hz2
    rw [integral_congr_ae hcongr,
      integral_add (f := fun z ↦ ∫ zStar, G ω z zStar ∂stateMeasure)
        (g := fun z ↦ ∫ zStar, G (σSwap ω) zStar z ∂stateMeasure)
        hInt1.integral_prod_left hInt2.integral_prod_left,
      integral_integral_swap hInt2]
  rw [jointBoltzmannWeakRHS_def]
  simp_rw [hInner]
  have hPres : MeasurePreserving σSwap Pnoise Pnoise := ⟨hMeasSwap, hSymm⟩
  have hMapEq : ∫ ω, I (σSwap ω) ∂Pnoise = ∫ ω, I ω ∂Pnoise := by
    have hmap := integral_map hMeasSwap.aemeasurable
      (show AEStronglyMeasurable I (Pnoise.map σSwap) by
        rw [hSymm]; exact hIntΩ.aestronglyMeasurable)
    linarith [show ∫ x, I x ∂(Pnoise.map σSwap) = ∫ x, I x ∂Pnoise by rw [hSymm]]
  rw [integral_add (f := I) (g := fun ω ↦ I (σSwap ω)) hIntΩ
    (hPres.integrable_comp_of_integrable hIntΩ), hMapEq]
  dsimp only [I, G]; ring

end Papers.arxiv_2307_00906
