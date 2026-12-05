module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Domínguez Corella, Gerd Wachsmuth,
   "Stability and Genericity of Bang-Bang Controls in Affine Problems", arXiv:2307.05418,
   https://arxiv.org/abs/2307.05418, DOI: https://doi.org/10.1137/23m1586446. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2307_05418.Defs

import Papers.arxiv_2307_05418.Hemicontinuity
import Papers.arxiv_2307_05418.WeakCompactness

/-!
# Local and Global Stability of Linear Perturbations

This module formalizes Section 4.3 of Domínguez Corella and Wachsmuth (`arXiv:2307.05418`),
establishing the equivalence between local stability and being a bang-bang strict local minimizer
(Theorem `lclystable`), equality of the stability and strict minimality radii
$\hat\gamma_{u^*} = \hat r_{u^*}$, and the global stability characterization.

## Main declarations

* `HasLocalStabilityProp.mono`, `hasLocalStabilityProp_of_lt_stabilityRadius`,
  `localizedSolMap_zero_eq_singleton_of_hasLocalStabilityProp`,
  `isStrictLocalMinimizer_of_hasLocalStabilityProp`,
  `ofReal_le_strictMinimalityRadius_of_hasLocalStabilityProp`,
  `stabilityRadius_le_strictMinimalityRadius`,
  `upperHemicontinuousAt_localizedSolMap_of_hasLocalStabilityProp`,
  `isBangBang_of_hasLocalStabilityProp`: structural implications of local stability.
* `hasLocalStabilityProp_of_lt_strictMinimalityRadius`: quantitative local stability on any radius
  $\gamma \in (0, \hat r_{u^*})$ for bang-bang strict local minimizers.
* `isLocallyStableAt_iff_isBangBang_and_isStrictLocalMinimizer`,
  `stabilityRadius_eq_strictMinimalityRadius_of_isBangBang_of_isStrictLocalMinimizer`,
  `stabilityRadius_eq_strictMinimalityRadius_of_isLocallyStableAt`: Theorem `lclystable`.
* `isGloballyStableAt_iff_hasLocalStabilityProp_of_diam`,
  `isGloballyStableAt_iff_isBangBang_and_isStrictGlobalMinimizer`,
  `stabilityRadius_eq_top_of_isGloballyStableAt`: global stability characterization.

## Source correspondence

* `stability_bang_bang.tex` (`arXiv:2307.05418`, Section 4.3):
  - Theorem `\label{lclystable}` (L735–752):
    `isLocallyStableAt_iff_isBangBang_and_isStrictLocalMinimizer`,
    `stabilityRadius_eq_strictMinimalityRadius_of_isLocallyStableAt`,
    `stabilityRadius_eq_strictMinimalityRadius_of_isBangBang_of_isStrictLocalMinimizer`.
  - Global stability corollary (L767–781):
    `isGloballyStableAt_iff_isBangBang_and_isStrictGlobalMinimizer`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2307_05418

section LocalStability

variable {X : Type*} [MeasurableSpace X] {m : ℕ}
variable {U : Set (EuclideanSpace ℝ (Fin m))} {μ : Measure X}

/-- Monotonicity of `HasLocalStabilityProp` under shrinking the localization radius
$0 < \gamma_1 \le \gamma_2$ when `StandingAssumption` holds. -/
theorem HasLocalStabilityProp.mono {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J) {uStar : feasibleSet U μ} {γ₁ γ₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hle : γ₁ ≤ γ₂) (hstab : HasLocalStabilityProp J uStar γ₂) :
    HasLocalStabilityProp J uStar γ₁ := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hstab (min ε γ₁) (lt_min hε hγ₁)
  refine ⟨δ, hδ_pos, fun ξ u hξ hu ↦ ?_⟩
  obtain ⟨v, hv⟩ := nonempty_localizedSolMap hSA uStar γ₂ (hγ₁.le.trans hle) ξ
  have hv_lt : ‖v - uStar.1‖ < min ε γ₁ := hδ ξ v hξ hv
  obtain ⟨hv_feas, -, hv_opt⟩ := hv
  obtain ⟨hu_feas, hu_ball, hu_opt⟩ := hu
  have hu_le_v : perturbedObj J ξ ⟨u, hu_feas⟩ ≤ perturbedObj J ξ ⟨v, hv_feas⟩ :=
    hu_opt ⟨v, hv_feas⟩ (hv_lt.le.trans (min_le_right ε γ₁))
  have hu_mem₂ : u ∈ localizedSolMap J uStar γ₂ ξ :=
    mem_localizedSolMap_iff.mpr
      ⟨hu_feas, hu_ball.trans hle, fun w hw ↦ hu_le_v.trans (hv_opt w hw)⟩
  exact (hδ ξ u hξ hu_mem₂).trans_le (min_le_left ε γ₁)

/-- Under `StandingAssumption`, `HasLocalStabilityProp J uStar γ` holds for every
$\gamma \in (0, \hat\gamma_{u^*})$. -/
theorem hasLocalStabilityProp_of_lt_stabilityRadius {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J) {uStar : feasibleSet U μ} {γ : ℝ}
    (hγ : 0 < γ) (hγ_lt : ENNReal.ofReal γ < stabilityRadius J uStar) :
    HasLocalStabilityProp J uStar γ := by
  change ENNReal.ofReal γ < sSup _ at hγ_lt
  rw [lt_sSup_iff] at hγ_lt
  obtain ⟨_, ⟨r, ⟨_, hr_stab⟩, rfl⟩, hlt⟩ := hγ_lt
  rw [ENNReal.ofReal_lt_coe_iff hγ.le] at hlt
  exact hr_stab.mono hSA hγ hlt.le

/-- Under `StandingAssumption`, quantitative local stability at radius $\gamma \ge 0$ forces the
unperturbed localized solution set $\mathcal S_{u^*,\gamma}(0)$ to be $\{u^*\}$. -/
theorem localizedSolMap_zero_eq_singleton_of_hasLocalStabilityProp
    {J : feasibleSet U μ → ℝ} (hSA : StandingAssumption U μ J)
    (uStar : feasibleSet U μ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hstab : HasLocalStabilityProp J uStar γ) :
    localizedSolMap J uStar γ 0 = {uStar.1} := by
  have heq : ∀ u ∈ localizedSolMap J uStar γ 0, u = uStar.1 := by
    intro u hu
    have hzero : ‖u - uStar.1‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := hstab ε hε
      have hξ : ‖(0 : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ)‖ < δ := by simpa using hδ_pos
      simpa using (hδ 0 u hξ hu).le
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  obtain ⟨w, hw⟩ := nonempty_localizedSolMap hSA uStar γ hγ 0
  have hstar_mem : uStar.1 ∈ localizedSolMap J uStar γ 0 := heq w hw ▸ hw
  ext u
  rw [mem_singleton_iff]
  exact ⟨heq u, fun h ↦ h ▸ hstar_mem⟩

private lemma strict_lt_of_hasLocalStabilityProp {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J) {uStar : feasibleSet U μ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hstab : HasLocalStabilityProp J uStar γ) :
    ∀ u : feasibleSet U μ, u ≠ uStar → ‖u.1 - uStar.1‖ ≤ γ → J uStar < J u := by
  have hsingle := localizedSolMap_zero_eq_singleton_of_hasLocalStabilityProp hSA uStar hγ hstab
  have hstar_mem : uStar.1 ∈ localizedSolMap J uStar γ 0 := by
    rw [hsingle]
    exact rfl
  obtain ⟨_, _, hopt_star⟩ := mem_localizedSolMap_iff.mp hstar_mem
  intro u hne hu_ball
  have hle : J uStar ≤ J u := by
    simpa only [perturbedObj_apply, dualityPairing_zero_left, sub_zero] using hopt_star u hu_ball
  refine lt_of_le_of_ne hle fun heq ↦ hne ?_
  have hu_mem : u.1 ∈ localizedSolMap J uStar γ 0 := by
    refine mem_localizedSolMap_iff.mpr ⟨u.2, hu_ball, fun w hw ↦ ?_⟩
    simp only [perturbedObj_apply, dualityPairing_zero_left, sub_zero, ← heq]
    simpa only [perturbedObj_apply, dualityPairing_zero_left, sub_zero] using hopt_star w hw
  rw [hsingle, mem_singleton_iff] at hu_mem
  exact Subtype.ext hu_mem

/-- Quantitative local stability at radius $\gamma > 0$ implies that $u^*$ is a strict local
minimizer. -/
theorem isStrictLocalMinimizer_of_hasLocalStabilityProp {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J) {uStar : feasibleSet U μ} {γ : ℝ}
    (hγ : 0 < γ) (hstab : HasLocalStabilityProp J uStar γ) :
    IsStrictLocalMinimizer J uStar :=
  isStrictLocalMinimizer_iff.mpr ⟨γ, hγ, strict_lt_of_hasLocalStabilityProp hSA hγ.le hstab⟩

/-- Quantitative local stability at radius $\gamma > 0$ implies $\gamma \le \hat r_{u^*}$. -/
theorem ofReal_le_strictMinimalityRadius_of_hasLocalStabilityProp
    {J : feasibleSet U μ → ℝ} (hSA : StandingAssumption U μ J)
    {uStar : feasibleSet U μ} {γ : ℝ} (hγ : 0 < γ)
    (hstab : HasLocalStabilityProp J uStar γ) :
    ENNReal.ofReal γ ≤ strictMinimalityRadius J uStar := by
  rw [ENNReal.ofReal_eq_coe_nnreal hγ.le, strictMinimalityRadius_def]
  exact le_sSup ⟨⟨γ, hγ.le⟩, strict_lt_of_hasLocalStabilityProp hSA hγ.le hstab, rfl⟩

/-- Under `StandingAssumption`, the stability radius is bounded above by the strict minimality
radius, $\hat\gamma_{u^*} \le \hat r_{u^*}$. -/
theorem stabilityRadius_le_strictMinimalityRadius {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J) (uStar : feasibleSet U μ) :
    stabilityRadius J uStar ≤ strictMinimalityRadius J uStar := by
  refine sSup_le ?_
  rintro _ ⟨γ, ⟨hγ_pos, hγ_stab⟩, rfl⟩
  dsimp only
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ofReal_le_strictMinimalityRadius_of_hasLocalStabilityProp hSA
    (NNReal.coe_pos.mpr hγ_pos) hγ_stab

/-- If the problem is locally stable at $u^*$, then $u^*$ is a strict local minimizer. -/
theorem isStrictLocalMinimizer_of_isLocallyStableAt {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J) {uStar : feasibleSet U μ}
    (hstab : IsLocallyStableAt J uStar) :
    IsStrictLocalMinimizer J uStar := by
  obtain ⟨γ, hγ, hγ_stab⟩ := hstab
  exact isStrictLocalMinimizer_of_hasLocalStabilityProp hSA hγ hγ_stab

/-- Quantitative local stability at radius $\gamma \ge 0$ implies upper hemicontinuity of
$\mathcal S_{u^*,\gamma}$ at $0$. -/
theorem upperHemicontinuousAt_localizedSolMap_of_hasLocalStabilityProp
    {J : feasibleSet U μ → ℝ} (hSA : StandingAssumption U μ J)
    (uStar : feasibleSet U μ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hstab : HasLocalStabilityProp J uStar γ) :
    UpperHemicontinuousAt (localizedSolMap J uStar γ) 0 := by
  have hsingle := localizedSolMap_zero_eq_singleton_of_hasLocalStabilityProp hSA uStar hγ hstab
  refine ((upperHemicontinuousAt_and_isCompact_zero_iff_seq (localizedSolMap J uStar γ)).mpr
    fun ξSeq uSeq huSeq hξ ↦ ?_).1
  refine ⟨uStar.1, ?_, id, strictMono_id, ?_⟩
  · rw [hsingle]
    exact rfl
  · rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hstab ε hε
    have hξ_norm : Tendsto (fun n ↦ ‖ξSeq n‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hξ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hξ_norm δ hδ_pos
    refine ⟨N, fun n hn ↦ ?_⟩
    have hξn : ‖ξSeq n‖ < δ := by
      simpa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hN n hn
    have hun : ‖uSeq n - uStar.1‖ < ε := hδ (ξSeq n) (uSeq n) hξn (huSeq n)
    simpa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hun

private lemma lowerHemicontinuousAt_localizedSolMap_of_upperHemicontinuousAt
    {J : feasibleSet U μ → ℝ} (hSA : StandingAssumption U μ J)
    (uStar : feasibleSet U μ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hsingle : localizedSolMap J uStar γ 0 = {uStar.1})
    (huhc : UpperHemicontinuousAt (localizedSolMap J uStar γ) 0) :
    LowerHemicontinuousAt (localizedSolMap J uStar γ) 0 := by
  have hcomp : IsCompact (localizedSolMap J uStar γ 0) := by
    rw [hsingle]
    exact isCompact_singleton
  refine (lowerHemicontinuousAt_zero_iff_seq (localizedSolMap J uStar γ)).mpr
    fun ξSeq hξ u hu ↦ ?_
  have hu_eq : u = uStar.1 := by
    rw [hsingle, mem_singleton_iff] at hu
    exact hu
  choose uSeq huSeq using fun n ↦ nonempty_localizedSolMap hSA uStar γ hγ (ξSeq n)
  obtain ⟨u₀, hu₀, φ, hφ_mono, hφ_lim⟩ :=
    (upperHemicontinuousAt_and_isCompact_zero_iff_seq (localizedSolMap J uStar γ)).mp
      ⟨huhc, hcomp⟩ ξSeq uSeq huSeq hξ
  have hu₀_eq : u₀ = uStar.1 := by
    rw [hsingle, mem_singleton_iff] at hu₀
    exact hu₀
  refine ⟨φ, hφ_mono, uSeq ∘ φ, fun k ↦ huSeq (φ k), ?_⟩
  rwa [hu_eq, ← hu₀_eq]

/-- Quantitative local stability at radius $\gamma > 0$ implies that $u^*$ is bang-bang. -/
theorem isBangBang_of_hasLocalStabilityProp {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J) {uStar : feasibleSet U μ} {γ : ℝ}
    (hγ : 0 < γ) (hstab : HasLocalStabilityProp J uStar γ) :
    IsBangBang U μ uStar.1 := by
  have hstrict := isStrictLocalMinimizer_of_hasLocalStabilityProp hSA hγ hstab
  have hsingle := localizedSolMap_zero_eq_singleton_of_hasLocalStabilityProp hSA uStar hγ.le hstab
  have hmem : uStar.1 ∈ localizedSolMap J uStar γ 0 := by
    rw [hsingle]
    exact rfl
  have huhc := upperHemicontinuousAt_localizedSolMap_of_hasLocalStabilityProp hSA uStar hγ.le hstab
  have hlhc :=
    lowerHemicontinuousAt_localizedSolMap_of_upperHemicontinuousAt hSA uStar hγ.le hsingle huhc
  exact isBangBang_of_lowerHemicontinuousAt_localizedSolMap hSA uStar hstrict γ hγ hmem hlhc

/-- If the problem is locally stable at $u^*$, then $u^*$ is bang-bang. -/
theorem isBangBang_of_isLocallyStableAt {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J) {uStar : feasibleSet U μ}
    (hstab : IsLocallyStableAt J uStar) :
    IsBangBang U μ uStar.1 := by
  obtain ⟨γ, hγ, hγ_stab⟩ := hstab
  exact isBangBang_of_hasLocalStabilityProp hSA hγ hγ_stab

/-- If $u^*$ is bang-bang and $0 < \gamma < \hat r_{u^*}$, then
`HasLocalStabilityProp J uStar γ` holds. -/
theorem hasLocalStabilityProp_of_lt_strictMinimalityRadius {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J) (uStar : feasibleSet U μ)
    (hbb : IsBangBang U μ uStar.1)
    (γ : ℝ) (hγ : 0 < γ) (hγ_lt : ENNReal.ofReal γ < strictMinimalityRadius J uStar) :
    HasLocalStabilityProp J uStar γ := by
  have huhc := upperHemicontinuousAt_localizedSolMap_of_isBangBang hSA uStar γ hγ hγ_lt hbb
  have hsingle := localizedSolMap_zero_eq_singleton uStar hγ hγ_lt
  have hcomp : IsCompact (localizedSolMap J uStar γ 0) := by
    rw [hsingle]
    exact isCompact_singleton
  by_contra hnot
  change ¬ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ) (u : Lp (EuclideanSpace ℝ (Fin m)) 1 μ),
      ‖ξ‖ < δ → u ∈ localizedSolMap J uStar γ ξ → ‖u - uStar.1‖ < ε at hnot
  push Not at hnot
  obtain ⟨ε, hε_pos, hfail⟩ := hnot
  have hex : ∀ n : ℕ, ∃ ξ : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ,
      ∃ u : Lp (EuclideanSpace ℝ (Fin m)) 1 μ,
        ‖ξ‖ < 1 / ((n : ℝ) + 1) ∧ u ∈ localizedSolMap J uStar γ ξ ∧ ε ≤ ‖u - uStar.1‖ :=
    fun n ↦ hfail (1 / ((n : ℝ) + 1)) (by positivity)
  choose ξSeq uSeq hξ_lt hu_mem hu_ge using hex
  have hξ_lim : Tendsto ξSeq atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hξ_lt n).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨u₀, hu₀, φ, -, hφ_lim⟩ :=
    (upperHemicontinuousAt_and_isCompact_zero_iff_seq (localizedSolMap J uStar γ)).mp
      ⟨huhc, hcomp⟩ ξSeq uSeq hu_mem hξ_lim
  have hu₀_eq : u₀ = uStar.1 := by
    rw [hsingle, mem_singleton_iff] at hu₀
    exact hu₀
  have hnorm_lim : Tendsto (fun k ↦ ‖uSeq (φ k) - uStar.1‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hu₀_eq ▸ hφ_lim)
  have hle : ε ≤ 0 := ge_of_tendsto hnorm_lim (Eventually.of_forall fun k ↦ hu_ge (φ k))
  linarith

/-- **Theorem `lclystable` (equivalence)**: for any $u^* \in \mathcal U$, the problem is locally
stable at $u^*$ if and only if $u^*$ is a bang-bang strict local minimizer. -/
theorem isLocallyStableAt_iff_isBangBang_and_isStrictLocalMinimizer
    {J : feasibleSet U μ → ℝ} (hSA : StandingAssumption U μ J)
    (uStar : feasibleSet U μ) :
    IsLocallyStableAt J uStar ↔
      IsBangBang U μ uStar.1 ∧ IsStrictLocalMinimizer J uStar := by
  constructor
  · intro hstab
    exact ⟨isBangBang_of_isLocallyStableAt hSA hstab,
      isStrictLocalMinimizer_of_isLocallyStableAt hSA hstab⟩
  · rintro ⟨hbb, hstrict⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := isStrictLocalMinimizer_iff.mp hstrict
    have hδ_le : ENNReal.ofReal δ ≤ strictMinimalityRadius J uStar := by
      rw [ENNReal.ofReal_eq_coe_nnreal hδ_pos.le, strictMinimalityRadius_def]
      exact le_sSup ⟨⟨δ, hδ_pos.le⟩, hδ, rfl⟩
    have hhalf_lt : ENNReal.ofReal (δ / 2) < strictMinimalityRadius J uStar :=
      ((ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr (half_lt_self hδ_pos)).trans_le hδ_le
    exact ⟨δ / 2, half_pos hδ_pos, hasLocalStabilityProp_of_lt_strictMinimalityRadius
      hSA uStar hbb (δ / 2) (half_pos hδ_pos) hhalf_lt⟩

/-- **Theorem `lclystable` (radius equality for bang-bang controls)**: if $u^* \in \mathcal U$
is bang-bang, then $\hat\gamma_{u^*} = \hat r_{u^*}$. -/
theorem stabilityRadius_eq_strictMinimalityRadius_of_isBangBang_of_isStrictLocalMinimizer
    {J : feasibleSet U μ → ℝ} (hSA : StandingAssumption U μ J)
    (uStar : feasibleSet U μ)
    (hbb : IsBangBang U μ uStar.1) :
    stabilityRadius J uStar = strictMinimalityRadius J uStar := by
  refine le_antisymm (stabilityRadius_le_strictMinimalityRadius hSA uStar)
    (le_of_not_gt fun hlt ↦ ?_)
  rw [strictMinimalityRadius_def, lt_sSup_iff] at hlt
  obtain ⟨_, ⟨r, hr_strict, rfl⟩, hstab_lt⟩ := hlt
  have hr_le_strict : (r : ℝ≥0∞) ≤ strictMinimalityRadius J uStar := by
    rw [strictMinimalityRadius_def]
    exact le_sSup ⟨r, hr_strict, rfl⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) :=
    NNReal.coe_pos.mpr (ENNReal.coe_pos.mp (bot_le.trans_lt hstab_lt))
  have hstab_ne_top : stabilityRadius J uStar ≠ ⊤ :=
    ne_top_of_lt (hstab_lt.trans ENNReal.coe_lt_top)
  let s : ℝ := (stabilityRadius J uStar).toReal
  have hs_nonneg : 0 ≤ s := ENNReal.toReal_nonneg
  have hs_eq : ENNReal.ofReal s = stabilityRadius J uStar := ENNReal.ofReal_toReal hstab_ne_top
  have hs_lt_r : s < (r : ℝ) := by
    rw [← hs_eq, ENNReal.ofReal_lt_coe_iff hs_nonneg] at hstab_lt
    exact hstab_lt
  let γ : ℝ := (s + (r : ℝ)) / 2
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  have hs_lt_γ : s < γ := by dsimp [γ]; linarith
  have hγ_lt_r : γ < (r : ℝ) := by dsimp [γ]; linarith
  have hγ_lt_strict : ENNReal.ofReal γ < strictMinimalityRadius J uStar :=
    ((ENNReal.ofReal_lt_coe_iff hγ_pos.le).mpr hγ_lt_r).trans_le hr_le_strict
  have hγ_stab := hasLocalStabilityProp_of_lt_strictMinimalityRadius
    hSA uStar hbb γ hγ_pos hγ_lt_strict
  have hγ_le_stab : ENNReal.ofReal γ ≤ stabilityRadius J uStar := by
    rw [ENNReal.ofReal_eq_coe_nnreal hγ_pos.le]
    exact le_sSup ⟨⟨γ, hγ_pos.le⟩, ⟨hγ_pos, hγ_stab⟩, rfl⟩
  rw [← hs_eq, ENNReal.ofReal_le_ofReal_iff hs_nonneg] at hγ_le_stab
  linarith

/-- **Theorem `lclystable` (radius equality under local stability)**: if the problem is locally
stable at $u^*$, then $\hat\gamma_{u^*} = \hat r_{u^*}$. -/
theorem stabilityRadius_eq_strictMinimalityRadius_of_isLocallyStableAt
    {J : feasibleSet U μ → ℝ} (hSA : StandingAssumption U μ J)
    (uStar : feasibleSet U μ) (hstab : IsLocallyStableAt J uStar) :
    stabilityRadius J uStar = strictMinimalityRadius J uStar :=
  stabilityRadius_eq_strictMinimalityRadius_of_isBangBang_of_isStrictLocalMinimizer hSA uStar
    (isBangBang_of_isLocallyStableAt hSA hstab)

end LocalStability

section GlobalStability

variable {X : Type*} [MeasurableSpace X] {m : ℕ}
variable {U : Set (EuclideanSpace ℝ (Fin m))} {μ : Measure X}

/-- Whenever the closed ball of radius $\gamma$ around $u^*$ contains all of $\mathcal U$,
global stability at $u^*$ coincides with quantitative local stability at radius $\gamma$. -/
theorem isGloballyStableAt_iff_hasLocalStabilityProp_of_diam
    {J : feasibleSet U μ → ℝ} (uStar : feasibleSet U μ) (γ : ℝ)
    (hdiam : ∀ u : feasibleSet U μ, ‖u.1 - uStar.1‖ ≤ γ) :
    IsGloballyStableAt J uStar ↔ HasLocalStabilityProp J uStar γ := by
  have heq : ∀ ξ, globalSolMap J ξ = localizedSolMap J uStar γ ξ :=
    globalSolMap_eq_localizedSolMap_of_diam (J := J) uStar γ hdiam
  constructor
  · intro hglob ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hglob ε hε
    exact ⟨δ, hδ_pos, fun ξ u hξ hu ↦ hδ ξ u hξ (by rwa [heq ξ])⟩
  · intro hstab ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hstab ε hε
    exact ⟨δ, hδ_pos, fun ξ u hξ hu ↦ hδ ξ u hξ (by rwa [← heq ξ])⟩

/-- **Global stability corollary**: for a global minimizer $u^* \in \mathcal U$, the problem is
globally stable at $u^*$ if and only if $u^*$ is a bang-bang strict global minimizer. -/
theorem isGloballyStableAt_iff_isBangBang_and_isStrictGlobalMinimizer
    {J : feasibleSet U μ → ℝ} (hSA : StandingAssumption U μ J)
    (uStar : feasibleSet U μ) (hmin : IsGlobalMinimizer J uStar) :
    IsGloballyStableAt J uStar ↔
      IsBangBang U μ uStar.1 ∧ IsStrictGlobalMinimizer J uStar := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hSA.isBounded_feasibleSet
  let γ₀ : ℝ := max (C + ‖uStar.1‖) 1
  have hγ₀_pos : 0 < γ₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hdiam : ∀ u : feasibleSet U μ, ‖u.1 - uStar.1‖ ≤ γ₀ := fun u ↦ by
    linarith [norm_sub_le u.1 uStar.1, hC u.1 u.2, le_max_left (C + ‖uStar.1‖) 1]
  constructor
  · intro hglob
    have hstab : HasLocalStabilityProp J uStar γ₀ :=
      (isGloballyStableAt_iff_hasLocalStabilityProp_of_diam uStar γ₀ hdiam).mp hglob
    refine ⟨isBangBang_of_hasLocalStabilityProp hSA hγ₀_pos hstab, ?_⟩
    rw [isStrictGlobalMinimizer_iff]
    intro u hne
    have hle : J uStar ≤ J u := isGlobalMinimizer_iff.mp hmin u
    refine lt_of_le_of_ne hle fun heq ↦ hne ?_
    have hu_glob : u.1 ∈ globalSolMap J 0 := by
      refine mem_globalSolMap_iff_forall.mpr ⟨u.2, fun w ↦ ?_⟩
      simp only [perturbedObj_apply, dualityPairing_zero_left, sub_zero, ← heq]
      exact isGlobalMinimizer_iff.mp hmin w
    have hzero : ‖u.1 - uStar.1‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := hglob ε hε
      have hξ : ‖(0 : Lp (EuclideanSpace ℝ (Fin m)) ∞ μ)‖ < δ := by simpa using hδ_pos
      simpa using (hδ 0 u.1 hξ hu_glob).le
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hzero))
  · rintro ⟨hbb, hstrict⟩
    have hγ₀_lt : ENNReal.ofReal γ₀ < strictMinimalityRadius J uStar := by
      rw [hstrict]
      exact ENNReal.ofReal_lt_top
    exact (isGloballyStableAt_iff_hasLocalStabilityProp_of_diam uStar γ₀ hdiam).mpr
      (hasLocalStabilityProp_of_lt_strictMinimalityRadius hSA uStar
        hbb γ₀ hγ₀_pos hγ₀_lt)

/-- If the problem is globally stable at $u^*$, then $\hat\gamma_{u^*} = \infty$. -/
theorem stabilityRadius_eq_top_of_isGloballyStableAt {J : feasibleSet U μ → ℝ}
    (hSA : StandingAssumption U μ J) (uStar : feasibleSet U μ)
    (hglob : IsGloballyStableAt J uStar) :
    stabilityRadius J uStar = ⊤ := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hSA.isBounded_feasibleSet
  refine eq_top_iff.mpr (le_sSup_iff.mpr fun b hb ↦ ?_)
  by_contra! hlt
  cases b with
  | top => exact lt_irrefl ⊤ hlt
  | coe r =>
    let γ : ℝ := max (C + ‖uStar.1‖) ((r : ℝ) + 1)
    have hγ_pos : 0 < γ := by
      have : (0 : ℝ) < (r : ℝ) + 1 := by positivity
      exact lt_of_lt_of_le this (le_max_right _ _)
    have hdiam : ∀ u : feasibleSet U μ, ‖u.1 - uStar.1‖ ≤ γ := fun u ↦ by
      linarith [norm_sub_le u.1 uStar.1, hC u.1 u.2, le_max_left (C + ‖uStar.1‖) ((r : ℝ) + 1)]
    have hstab : HasLocalStabilityProp J uStar γ :=
      (isGloballyStableAt_iff_hasLocalStabilityProp_of_diam uStar γ hdiam).mp hglob
    let γnn : ℝ≥0 := ⟨γ, hγ_pos.le⟩
    have hmem : (γnn : ℝ≥0∞) ∈
        (fun δ : ℝ≥0 ↦ (δ : ℝ≥0∞)) ''
          {δ : ℝ≥0 | 0 < δ ∧ HasLocalStabilityProp J uStar δ} :=
      ⟨γnn, ⟨hγ_pos, hstab⟩, rfl⟩
    have hle : γ ≤ (r : ℝ) := NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp (hb hmem))
    have hr_lt : (r : ℝ) < γ := lt_of_lt_of_le (lt_add_one (r : ℝ)) (le_max_right _ _)
    linarith

end GlobalStability

end Papers.arxiv_2307_05418
