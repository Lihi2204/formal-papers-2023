/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On Orlicz classes defined
   in terms of associated weight functions", arXiv:2301.11594, https://arxiv.org/abs/2301.11594,
   DOI: https://doi.org/10.1007/s00605-024-01991-x. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.OrliczWeight
public import Papers.arxiv_2301_11594.ComplementaryDual

import PaperLib.Analysis.OrliczSobolev.Duality

/-!
# Growth and Regularity Conditions for $N$-Functions

Abstract growth conditions ($\Delta_2$, $\nabla_2$, $\Delta^2$, $\nabla^2$, $\Delta_3$, and
$\Delta'$), their preservation under equivalence and principal parts, duality between $\Delta_2$
and $\nabla_2$, and the general $N$-function lemmas of Section 7 of
Gerhard Schindl, *On Orlicz classes defined in terms of associated weight functions*
(`arXiv:2301.11594`, `Orlicz.tex`).

## Main declarations

* **$\Delta_2$-condition** (`Section 7.1`): `SatisfiesDelta2Cond`,
  `satisfiesDelta2Cond_iff_hasOmega1`, `satisfiesDelta2Cond_iff_limsup_lt_top`,
  `IsNFunction.satisfiesDelta2Cond_iff_satisfiesAsympDelta2`,
  `SatisfiesDelta2Cond.of_orliczEquiv`, `SatisfiesDelta2Cond.of_orliczEquivC`,
  `SatisfiesDelta2Cond.of_isPrincipalPart`, `SatisfiesDelta2Cond.exists_mul_le`,
  `orliczPreceqC_iff_orliczPreceq_of_delta2`,
  `IsNFunction.orliczPreceqC_iff_orliczPreceq_of_delta2`.
* **$\nabla_2$-condition** (`Section 7.2`): `SatisfiesNabla2Cond`,
  `SatisfiesNabla2Cond.of_orliczEquivC`, `SatisfiesNabla2Cond.of_orliczEquiv`,
  `satisfiesNabla2Cond_iff_exists_add`, `SatisfiesNabla2Cond.of_isPrincipalPart`,
  `IsNFunction.satisfiesDelta2Cond_nComplement_iff_nabla2`.
* **$\Delta^2$- and $\nabla^2$-conditions** (`Section 7.3`): `SatisfiesDeltaSqCond`,
  `SatisfiesNablaSqCond`, `SatisfiesDeltaSqCond.of_orliczEquivC`,
  `SatisfiesDeltaSqCond.of_isPrincipalPart`, `satisfiesDeltaSqCond_iff_forall_rpow_orliczEquivC`,
  `satisfiesDeltaSqCond_iff_exists_rpow_orliczEquivC`.
* **$\Delta_3$-condition** (`Section 7.4`): `SatisfiesDelta3Cond`, `integralFun`,
  `SatisfiesDeltaSqCond.satisfiesDelta3Cond`, `SatisfiesDelta3Cond.satisfiesNabla2Cond`,
  `SatisfiesDelta3Cond.of_orliczEquivC`, `SatisfiesDelta3Cond.of_isPrincipalPart`,
  `satisfiesDelta3Cond_iff_mul_orliczEquivC`, `IsNFunction.delta3_tfae`,
  `IsNFunction.satisfiesDelta3Cond_integralFun`.
* **$\Delta'$-condition** (`Section 7.5`): `SatisfiesDeltaPrimeCond`,
  `SatisfiesDeltaPrimeCond.satisfiesDelta2Cond`, `SatisfiesDeltaPrimeCond.of_orliczEquiv`,
  `SatisfiesDeltaPrimeCond.of_orliczEquivC`, `SatisfiesDeltaPrimeCond.of_isPrincipalPart`.

## Source correspondence

* `\eqref{delta2}`, `Lemma \ref{delta2growthcomp}` (lines 1232–1250): `SatisfiesDelta2Cond`,
  `orliczPreceqC_iff_orliczPreceq_of_delta2`,
  `IsNFunction.orliczPreceqC_iff_orliczPreceq_of_delta2`.
* `\eqref{Delta2complementary}`, `Remark \ref{Delta2complementaryrem}`,
  `\eqref{Delta2complementarywithC}` (lines 1341–1375): `SatisfiesNabla2Cond`,
  `IsNFunction.satisfiesDelta2Cond_nComplement_iff_nabla2`, `SatisfiesNabla2Cond.of_orliczEquivC`,
  `SatisfiesNabla2Cond.of_orliczEquiv`, `satisfiesNabla2Cond_iff_exists_add`.
* Section 7.3 intro (lines 1485–1495): `SatisfiesDeltaSqCond`, `SatisfiesNablaSqCond`,
  `SatisfiesDeltaSqCond.of_orliczEquivC`, `satisfiesDeltaSqCond_iff_forall_rpow_orliczEquivC`.
* `\eqref{Delta3}`, `\eqref{Delta3equivequ}`, `Lemma \ref{Delta3equiv}` (lines 1644–1698):
  `SatisfiesDelta3Cond`, `integralFun`, `SatisfiesDeltaSqCond.satisfiesDelta3Cond`,
  `SatisfiesDelta3Cond.satisfiesNabla2Cond`, `satisfiesDelta3Cond_iff_mul_orliczEquivC`,
  `IsNFunction.delta3_tfae`, `IsNFunction.satisfiesDelta3Cond_integralFun`.
* Section 7.5 intro (lines 1832–1842): `SatisfiesDeltaPrimeCond`,
  `SatisfiesDeltaPrimeCond.satisfiesDelta2Cond`, `SatisfiesDeltaPrimeCond.of_orliczEquiv`,
  `SatisfiesDeltaPrimeCond.of_orliczEquivC`.

## Formalization Notes

None.
-/

open Filter MeasureTheory Set Topology intervalIntegral

namespace Papers.arxiv_2301_11594

public noncomputable section

private lemma exists_nat_pow_gt {a : ℝ} (ha : 1 < a) (x : ℝ) : ∃ n : ℕ, x < a ^ n :=
  ((tendsto_pow_atTop_atTop_of_one_lt ha).eventually_gt_atTop x).exists

/-! ### The $\Delta_2$-condition -/

section Delta2

/-- A function `F : ℝ → ℝ` satisfies the $\Delta_2$-condition (`\eqref{delta2}`, equivalently
`HasOmega1`) if `∃ C > 0, ∃ t₀ > 0, ∀ t ≥ t₀, F (2 * t) ≤ C * F t`. -/
def SatisfiesDelta2Cond (F : ℝ → ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∃ t₀ > (0 : ℝ), ∀ t ≥ t₀, F (2 * t) ≤ C * F t

theorem satisfiesDelta2Cond_def (F : ℝ → ℝ) :
    SatisfiesDelta2Cond F = (∃ C > (0 : ℝ), ∃ t₀ > (0 : ℝ), ∀ t ≥ t₀, F (2 * t) ≤ C * F t) := by
  rfl

@[simp, grind =]
theorem satisfiesDelta2Cond_iff {F : ℝ → ℝ} :
    SatisfiesDelta2Cond F ↔ ∃ C > (0 : ℝ), ∃ t₀ > (0 : ℝ), ∀ t ≥ t₀, F (2 * t) ≤ C * F t := by
  rfl

/-- `SatisfiesDelta2Cond` coincides with `HasOmega1`. -/
theorem satisfiesDelta2Cond_iff_hasOmega1 (F : ℝ → ℝ) :
    SatisfiesDelta2Cond F ↔ HasOmega1 F := by
  rw [satisfiesDelta2Cond_iff, hasOmega1_iff]

/-- When `F` is eventually positive, `SatisfiesDelta2Cond F` is equivalent to
`limsup (F (2 * t) / F t) < ⊤`. -/
theorem satisfiesDelta2Cond_iff_limsup_lt_top {F : ℝ → ℝ} (hpos : ∀ᶠ t in atTop, 0 < F t) :
    SatisfiesDelta2Cond F ↔
      Filter.limsup (fun t : ℝ ↦ ((F (2 * t) / F t : ℝ) : EReal)) atTop < ⊤ :=
  (satisfiesDelta2Cond_iff_hasOmega1 F).trans (hasOmega1_iff_limsup_lt_top hpos)

/-- Bridge between `SatisfiesDelta2Cond` and the canonical library predicate
`MeasureTheory.SatisfiesAsympDelta2 (MeasureTheory.ofRealYoung F)` for $N$-functions. -/
theorem IsNFunction.satisfiesDelta2Cond_iff_satisfiesAsympDelta2 {F : ℝ → ℝ}
    (hF : MeasureTheory.IsNFunction F) :
    SatisfiesDelta2Cond F ↔
      MeasureTheory.SatisfiesAsympDelta2 (MeasureTheory.ofRealYoung F) := by
  rw [satisfiesDelta2Cond_iff, MeasureTheory.satisfiesAsympDelta2_iff]
  constructor
  · rintro ⟨C, hC, t₀, ht₀, hle⟩
    let Cnn : NNReal := ⟨C, hC.le⟩
    let t0nn : NNReal := ⟨t₀, ht₀.le⟩
    refine ⟨Cnn, t0nn, fun t ht ↦ ?_⟩
    simp only [MeasureTheory.ofRealYoung_apply, NNReal.coe_mul, NNReal.coe_ofNat]
    have hcoe : (Cnn : ENNReal) = ENNReal.ofReal C := (ENNReal.ofReal_coe_nnreal).symm
    rw [hcoe, ← ENNReal.ofReal_mul hC.le]
    exact ENNReal.ofReal_le_ofReal (hle (t : ℝ) ht)
  · rintro ⟨K, t₀, hle⟩
    refine ⟨max (K : ℝ) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      max (t₀ : ℝ) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := le_trans zero_le_one ((le_max_right (t₀ : ℝ) 1).trans ht)
    let tnn : NNReal := ⟨t, ht0⟩
    have ht_ge : t₀ ≤ tnn := NNReal.coe_le_coe.mp ((le_max_left (t₀ : ℝ) 1).trans ht)
    have h1 := hle tnn ht_ge
    rw [MeasureTheory.ofRealYoung_apply, MeasureTheory.ofRealYoung_apply] at h1
    have hcoe2 : ((2 * tnn : NNReal) : ℝ) = 2 * t := by
      rw [NNReal.coe_mul, NNReal.coe_ofNat]; rfl
    have hcoet : (tnn : ℝ) = t := rfl
    have hcoeK : (K : ENNReal) = ENNReal.ofReal (K : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    rw [hcoe2, hcoet, hcoeK, ← ENNReal.ofReal_mul (NNReal.coe_nonneg K),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg K) (hF.nonneg t))] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left (K : ℝ) 1) (hF.nonneg t))

private lemma satisfiesDelta2Cond_pow_two {F : ℝ → ℝ} {C t₀ : ℝ} (hC : 0 < C) (ht₀ : 0 < t₀)
    (hle : ∀ t ≥ t₀, F (2 * t) ≤ C * F t) (n : ℕ) :
    ∀ t ≥ t₀, F ((2 : ℝ) ^ n * t) ≤ C ^ n * F t := by
  induction n with
  | zero => intro t _; simp
  | succ n ih =>
    intro t ht
    have h2 : t₀ ≤ (2 : ℝ) ^ n * t := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      nlinarith
    calc F ((2 : ℝ) ^ (n + 1) * t) = F (2 * ((2 : ℝ) ^ n * t)) := by ring_nf
      _ ≤ C * F ((2 : ℝ) ^ n * t) := hle _ h2
      _ ≤ C * (C ^ n * F t) := mul_le_mul_of_nonneg_left (ih t ht) hC.le
      _ = C ^ (n + 1) * F t := by ring

/-- Iterated $\Delta_2$ scaling: for monotone `F` satisfying `SatisfiesDelta2Cond`, any dilation
factor `K > 0` yields `F (K * t) ≤ C_K * F t` for all large `t`. -/
theorem SatisfiesDelta2Cond.exists_mul_le {F : ℝ → ℝ} (hmono : MonotoneOn F (Set.Ici 0))
    (hΔ : SatisfiesDelta2Cond F) {K : ℝ} (hK : 0 < K) :
    ∃ C > (0 : ℝ), ∃ t₀ > (0 : ℝ), ∀ t ≥ t₀, F (K * t) ≤ C * F t := by
  obtain ⟨C, hC, t₀, ht₀, hle⟩ := satisfiesDelta2Cond_iff.mp hΔ
  obtain ⟨n, hn⟩ := exists_nat_pow_gt (by norm_num : (1 : ℝ) < 2) K
  refine ⟨C ^ n, pow_pos hC n, t₀, ht₀, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := ht₀.le.trans ht
  have h1 : F (K * t) ≤ F ((2 : ℝ) ^ n * t) :=
    hmono (Set.mem_Ici.mpr (mul_nonneg hK.le ht0)) (Set.mem_Ici.mpr (by positivity))
      (mul_le_mul_of_nonneg_right hn.le ht0)
  exact h1.trans (satisfiesDelta2Cond_pow_two hC ht₀ hle n t ht)

/-- `SatisfiesDelta2Cond` is preserved under `OrliczEquiv`. -/
theorem SatisfiesDelta2Cond.of_orliczEquiv {F₁ F₂ : ℝ → ℝ}
    (heq : OrliczEquiv F₁ F₂) (hΔ : SatisfiesDelta2Cond F₁) :
    SatisfiesDelta2Cond F₂ := by
  obtain ⟨C, hC, t₀, ht₀, hle⟩ := satisfiesDelta2Cond_iff.mp hΔ
  obtain ⟨t₁, ht₁, K₁, hK₁, h12⟩ := heq.1
  obtain ⟨t₂, ht₂, K₂, hK₂, h21⟩ := heq.2
  let T := max t₀ (max t₁ t₂)
  have hT : 0 < T := lt_of_lt_of_le ht₀ (le_max_left _ _)
  refine satisfiesDelta2Cond_iff.mpr ⟨K₁ * C * K₂, by positivity, T, hT, fun t ht ↦ ?_⟩
  have ht_t0 : t₀ ≤ t := (le_max_left _ _).trans ht
  have ht_t1 : t₁ ≤ 2 * t := by linarith [(le_max_left t₁ t₂).trans ((le_max_right _ _).trans ht)]
  have ht_t2 : t₂ ≤ t := (le_max_right t₁ t₂).trans ((le_max_right _ _).trans ht)
  calc F₂ (2 * t) ≤ K₁ * F₁ (2 * t) := h12 (2 * t) ht_t1
    _ ≤ K₁ * (C * F₁ t) := mul_le_mul_of_nonneg_left (hle t ht_t0) (by linarith)
    _ ≤ K₁ * (C * (K₂ * F₂ t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h21 t ht_t2) hC.le) (by linarith)
    _ = K₁ * C * K₂ * F₂ t := by ring

/-- `SatisfiesDelta2Cond` is preserved under `OrliczEquivC` when `F₁` is monotone on `[0, ∞)`. -/
theorem SatisfiesDelta2Cond.of_orliczEquivC {F₁ F₂ : ℝ → ℝ}
    (hmono₁ : MonotoneOn F₁ (Set.Ici 0)) (heq : OrliczEquivC F₁ F₂)
    (hΔ : SatisfiesDelta2Cond F₁) : SatisfiesDelta2Cond F₂ := by
  obtain ⟨K₁, hK₁, t₁, ht₁, h12⟩ := heq.1
  obtain ⟨K₂, hK₂, t₂, ht₂, h21⟩ := heq.2
  obtain ⟨C, hC, t₃, ht₃, hmul⟩ :=
    hΔ.exists_mul_le hmono₁ (by positivity : 0 < 2 * K₂ * K₁)
  let T := max (t₂ / 2) (max (K₁ * t₁) (K₁ * t₃))
  have hT : 0 < T := lt_of_lt_of_le (half_pos ht₂) (le_max_left _ _)
  refine satisfiesDelta2Cond_iff.mpr ⟨C, hC, T, hT, fun t ht ↦ ?_⟩
  have ht2 : t₂ ≤ 2 * t := by linarith [(le_max_left _ _).trans ht]
  have htk1 : t₁ ≤ t / K₁ := (le_div_iff₀ hK₁).mpr (by
    rw [mul_comm]; exact (le_max_left _ _).trans ((le_max_right _ _).trans ht))
  have htk3 : t₃ ≤ t / K₁ := (le_div_iff₀ hK₁).mpr (by
    rw [mul_comm]; exact (le_max_right _ _).trans ((le_max_right _ _).trans ht))
  calc F₂ (2 * t) ≤ F₁ (K₂ * (2 * t)) := h21 (2 * t) ht2
    _ = F₁ (2 * K₂ * K₁ * (t / K₁)) := by congr 1; field_simp [hK₁.ne']
    _ ≤ C * F₁ (t / K₁) := hmul (t / K₁) htk3
    _ ≤ C * F₂ (K₁ * (t / K₁)) := mul_le_mul_of_nonneg_left (h12 (t / K₁) htk1) hC.le
    _ = C * F₂ t := by rw [mul_div_cancel₀ _ hK₁.ne']

/-- `SatisfiesDelta2Cond` is preserved under `IsPrincipalPart`. -/
theorem SatisfiesDelta2Cond.of_isPrincipalPart {Q F : ℝ → ℝ} (hp : IsPrincipalPart Q F)
    (hΔ : SatisfiesDelta2Cond Q) : SatisfiesDelta2Cond F := by
  obtain ⟨t₁, ht₁, heq⟩ := hp
  obtain ⟨C, hC, t₀, ht₀, hle⟩ := satisfiesDelta2Cond_iff.mp hΔ
  refine satisfiesDelta2Cond_iff.mpr
    ⟨C, hC, max t₀ t₁, lt_of_lt_of_le ht₀ (le_max_left _ _), fun t ht ↦ ?_⟩
  have ht0 : t₀ ≤ t := (le_max_left _ _).trans ht
  have ht1 : t₁ ≤ t := (le_max_right _ _).trans ht
  rw [← heq (2 * t) (by linarith), ← heq t ht1]
  exact hle t ht0

/-- **Generalized `Lemma \ref{delta2growthcomp}`**: for nondecreasing nonnegative `F₁, F₂` on
`[0, ∞)` such that at least one is normalized and convex on `[0, ∞)` and at least one satisfies
$\Delta_2$, `OrliczPreceqC F₁ F₂ ↔ OrliczPreceq F₂ F₁`. -/
theorem orliczPreceqC_iff_orliczPreceq_of_delta2 {F₁ F₂ : ℝ → ℝ}
    (hmono₁ : MonotoneOn F₁ (Set.Ici 0)) (hmono₂ : MonotoneOn F₂ (Set.Ici 0))
    (hnn₂ : ∀ t ≥ 0, 0 ≤ F₂ t)
    (hconv : (F₁ 0 = 0 ∧ ConvexOn ℝ (Set.Ici 0) F₁) ∨ (F₂ 0 = 0 ∧ ConvexOn ℝ (Set.Ici 0) F₂))
    (hΔ : SatisfiesDelta2Cond F₁ ∨ SatisfiesDelta2Cond F₂) :
    OrliczPreceqC F₁ F₂ ↔ OrliczPreceq F₂ F₁ := by
  refine ⟨fun h ↦ ?_, orliczPreceq_imp_orliczPreceqC hconv.symm⟩
  obtain ⟨K, hK, t₀, ht₀, hle⟩ := h
  rcases hΔ with hΔ₁ | hΔ₂
  · obtain ⟨C, hC, t₁, ht₁, hmul⟩ := hΔ₁.exists_mul_le hmono₁ hK
    let T := max (K * t₀) (K * t₁)
    have hT : 0 < T := lt_of_lt_of_le (mul_pos hK ht₀) (le_max_left _ _)
    refine ⟨T, hT, max C 1, le_max_right _ _, fun t ht ↦ ?_⟩
    have htk0 : t₀ ≤ t / K :=
      (le_div_iff₀ hK).mpr (by rw [mul_comm]; exact (le_max_left _ _).trans ht)
    have htk1 : t₁ ≤ t / K :=
      (le_div_iff₀ hK).mpr (by rw [mul_comm]; exact (le_max_right _ _).trans ht)
    calc F₁ t = F₁ (K * (t / K)) := by rw [mul_div_cancel₀ _ hK.ne']
      _ ≤ C * F₁ (t / K) := hmul (t / K) htk1
      _ ≤ C * F₂ (K * (t / K)) := mul_le_mul_of_nonneg_left (hle (t / K) htk0) hC.le
      _ = C * F₂ t := by rw [mul_div_cancel₀ _ hK.ne']
      _ ≤ max C 1 * F₂ t :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (hnn₂ t (hT.le.trans ht))
  · obtain ⟨C, hC, t₁, ht₁, hmul⟩ := hΔ₂.exists_mul_le hmono₂ hK
    let T := max t₀ t₁
    have hT : 0 < T := lt_of_lt_of_le ht₀ (le_max_left _ _)
    refine ⟨T, hT, max C 1, le_max_right _ _, fun t ht ↦ ?_⟩
    calc F₁ t ≤ F₂ (K * t) := hle t ((le_max_left _ _).trans ht)
      _ ≤ C * F₂ t := hmul t ((le_max_right _ _).trans ht)
      _ ≤ max C 1 * F₂ t :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (hnn₂ t (hT.le.trans ht))

/-- **`Lemma \ref{delta2growthcomp}`**: for $N$-functions `F₁, F₂` such that either `F₁` or `F₂`
satisfies $\Delta_2$, `OrliczPreceqC F₁ F₂ ↔ OrliczPreceq F₂ F₁`. -/
theorem IsNFunction.orliczPreceqC_iff_orliczPreceq_of_delta2 {F₁ F₂ : ℝ → ℝ}
    (hF₁ : MeasureTheory.IsNFunction F₁) (hF₂ : MeasureTheory.IsNFunction F₂)
    (hΔ : SatisfiesDelta2Cond F₁ ∨ SatisfiesDelta2Cond F₂) :
    OrliczPreceqC F₁ F₂ ↔ OrliczPreceq F₂ F₁ :=
  Papers.arxiv_2301_11594.orliczPreceqC_iff_orliczPreceq_of_delta2
    hF₁.strictMonoOn_Ici.monotoneOn hF₂.strictMonoOn_Ici.monotoneOn
    (fun t _ ↦ hF₂.nonneg t)
    (Or.inl ⟨hF₁.map_zero, hF₁.convexOn.subset (subset_univ _) (convex_Ici 0)⟩) hΔ

end Delta2

/-! ### The $\nabla_2$-condition -/

section Nabla2

/-- A function `F : ℝ → ℝ` satisfies the $\nabla_2$-condition (`\eqref{Delta2complementary}`) if
`∃ ℓ > 1, ∃ t₀ > 0, ∀ t ≥ t₀, 2 * ℓ * F t ≤ F (ℓ * t)`. -/
def SatisfiesNabla2Cond (F : ℝ → ℝ) : Prop :=
  ∃ ℓ > (1 : ℝ), ∃ t₀ > (0 : ℝ), ∀ t ≥ t₀, 2 * ℓ * F t ≤ F (ℓ * t)

theorem satisfiesNabla2Cond_def (F : ℝ → ℝ) :
    SatisfiesNabla2Cond F = (∃ ℓ > (1 : ℝ), ∃ t₀ > (0 : ℝ), ∀ t ≥ t₀, 2 * ℓ * F t ≤ F (ℓ * t)) :=
  by rfl

@[simp, grind =]
theorem satisfiesNabla2Cond_iff {F : ℝ → ℝ} :
    SatisfiesNabla2Cond F ↔ ∃ ℓ > (1 : ℝ), ∃ t₀ > (0 : ℝ), ∀ t ≥ t₀, 2 * ℓ * F t ≤ F (ℓ * t) := by
  rfl

private lemma satisfiesNabla2Cond_iterate {F : ℝ → ℝ} {ℓ t₀ : ℝ} (hℓ : 1 < ℓ) (ht₀ : 0 < t₀)
    (hle : ∀ t ≥ t₀, 2 * ℓ * F t ≤ F (ℓ * t)) (n : ℕ) :
    ∀ t ≥ t₀, (2 * ℓ) ^ n * F t ≤ F (ℓ ^ n * t) := by
  induction n with
  | zero => intro t _; simp
  | succ n ih =>
    intro t ht
    have hpow : t₀ ≤ ℓ ^ n * t := by
      have h1 : (1 : ℝ) ≤ ℓ ^ n := one_le_pow₀ hℓ.le
      nlinarith
    calc (2 * ℓ) ^ (n + 1) * F t = 2 * ℓ * ((2 * ℓ) ^ n * F t) := by ring
      _ ≤ 2 * ℓ * F (ℓ ^ n * t) := mul_le_mul_of_nonneg_left (ih t ht) (by linarith)
      _ ≤ F (ℓ * (ℓ ^ n * t)) := hle _ hpow
      _ = F (ℓ ^ (n + 1) * t) := by congr 1; ring

/-- **`Remark \ref{Delta2complementaryrem}` `(i)`**: `SatisfiesNabla2Cond` is preserved under
`OrliczEquivC` for nonnegative functions nondecreasing on `[0, ∞)`. -/
theorem SatisfiesNabla2Cond.of_orliczEquivC {F G : ℝ → ℝ}
    (hmonoF : MonotoneOn F (Set.Ici 0)) (hmonoG : MonotoneOn G (Set.Ici 0))
    (hnnG : ∀ t ≥ 0, 0 ≤ G t) (heq : OrliczEquivC F G) (hNabla : SatisfiesNabla2Cond F) :
    SatisfiesNabla2Cond G := by
  obtain ⟨ℓ, hℓ, t₁, ht₁, hle⟩ := satisfiesNabla2Cond_iff.mp hNabla
  obtain ⟨K₁, hK₁, s₁, hs₁, hFG⟩ := heq.1
  obtain ⟨K₂, hK₂, s₂, hs₂, hGF⟩ := heq.2
  let k := max 2 (max K₁ K₂)
  have hk1 : 1 < k := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  have hk0 : 0 < k := zero_lt_one.trans hk1
  have hK₁k : K₁ ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hK₂k : K₂ ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨d, hd⟩ := exists_nat_pow_gt hℓ (k ^ 2)
  obtain ⟨n, hn⟩ := exists_nat_pow_gt (by norm_num : (1 : ℝ) < 2) (2 * ℓ ^ d)
  have hnd_pos : 0 < n + d := by
    by_contra h0; push Not at h0
    have hn0 : n = 0 := by omega
    rw [hn0, pow_zero] at hn
    have : (1 : ℝ) ≤ ℓ ^ d := one_le_pow₀ hℓ.le
    linarith
  let T := max (max s₂ t₁) (k * s₁)
  have hT : 0 < T := lt_of_lt_of_le (mul_pos hk0 hs₁) (le_max_right _ _)
  refine satisfiesNabla2Cond_iff.mpr
    ⟨ℓ ^ (n + d), one_lt_pow₀ hℓ hnd_pos.ne', T, hT, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := hT.le.trans ht
  have ht_s2 : s₂ ≤ t := (le_max_left s₂ t₁).trans ((le_max_left _ _).trans ht)
  have ht_t1 : t₁ ≤ k * t := by
    have := (le_max_right s₂ t₁).trans ((le_max_left _ _).trans ht)
    nlinarith
  have hpow_le : ℓ ^ n * (k * t) ≤ ℓ ^ (n + d) * (t / k) := by
    rw [pow_add]
    have h1 : k * t ≤ ℓ ^ d * (t / k) := by
      rw [mul_div_assoc', le_div_iff₀ hk0]
      calc k * t * k = k ^ 2 * t := by ring
        _ ≤ ℓ ^ d * t := mul_le_mul_of_nonneg_right hd.le ht0
    nlinarith [pow_pos (zero_lt_one.trans hℓ) n]
  have hts1 : s₁ ≤ ℓ ^ (n + d) * (t / k) := by
    have h1 : s₁ ≤ t / k :=
      (le_div_iff₀ hk0).mpr (by rw [mul_comm]; exact (le_max_right _ _).trans ht)
    have h2 : (1 : ℝ) ≤ ℓ ^ (n + d) := one_le_pow₀ hℓ.le
    nlinarith
  have hG_step1 : G t ≤ F (k * t) :=
    (hGF t ht_s2).trans (hmonoF (Set.mem_Ici.mpr (mul_nonneg hK₂.le ht0))
      (Set.mem_Ici.mpr (mul_nonneg hk0.le ht0)) (mul_le_mul_of_nonneg_right hK₂k ht0))
  have hiter := satisfiesNabla2Cond_iterate hℓ ht₁ hle n (k * t) ht_t1
  have hF_step : F (ℓ ^ n * (k * t)) ≤ G (ℓ ^ (n + d) * t) := by
    calc F (ℓ ^ n * (k * t)) ≤ F (ℓ ^ (n + d) * (t / k)) :=
          hmonoF (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity)) hpow_le
      _ ≤ G (K₁ * (ℓ ^ (n + d) * (t / k))) := hFG _ hts1
      _ ≤ G (k * (ℓ ^ (n + d) * (t / k))) :=
          hmonoG (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity))
            (mul_le_mul_of_nonneg_right hK₁k (by positivity))
      _ = G (ℓ ^ (n + d) * t) := by congr 1; field_simp [hk0.ne']
  have hcoeff : 2 * ℓ ^ (n + d) ≤ (2 * ℓ) ^ n := by
    rw [mul_pow, pow_add]
    nlinarith [pow_pos (zero_lt_one.trans hℓ) n]
  calc 2 * ℓ ^ (n + d) * G t ≤ (2 * ℓ) ^ n * G t :=
        mul_le_mul_of_nonneg_right hcoeff (hnnG t ht0)
    _ ≤ (2 * ℓ) ^ n * F (k * t) := mul_le_mul_of_nonneg_left hG_step1 (by positivity)
    _ ≤ F (ℓ ^ n * (k * t)) := hiter
    _ ≤ G (ℓ ^ (n + d) * t) := hF_step

/-- **`Remark \ref{Delta2complementaryrem}` `(ii)`**: `SatisfiesNabla2Cond` is preserved under
`OrliczEquiv` when `G` is nonnegative, normalized, and convex on `[0, ∞)`. -/
theorem SatisfiesNabla2Cond.of_orliczEquiv {F G : ℝ → ℝ}
    (hG0 : G 0 = 0) (hG_conv : ConvexOn ℝ (Set.Ici 0) G) (hnnG : ∀ t ≥ 0, 0 ≤ G t)
    (heq : OrliczEquiv F G) (hNabla : SatisfiesNabla2Cond F) :
    SatisfiesNabla2Cond G := by
  obtain ⟨ℓ, hℓ, t₁, ht₁, hle⟩ := satisfiesNabla2Cond_iff.mp hNabla
  obtain ⟨s₁, hs₁, K₁, hK₁, hFG⟩ := heq.1
  obtain ⟨s₂, hs₂, K₂, hK₂, hGF⟩ := heq.2
  let k := max 2 (max K₁ K₂)
  have hk1 : 1 < k := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  have hk0 : 0 < k := zero_lt_one.trans hk1
  have hK₁k : K₁ ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hK₂k : K₂ ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨n, hn⟩ := exists_nat_pow_gt (by norm_num : (1 : ℝ) < 2) (2 * k ^ 2)
  have hn_pos : 0 < n := by
    by_contra h0; push Not at h0; rw [Nat.le_zero.mp h0, pow_zero] at hn
    nlinarith [sq_nonneg (k - 1)]
  let T := max t₁ (max s₁ s₂)
  have hT : 0 < T := lt_of_lt_of_le ht₁ (le_max_left _ _)
  have hℓn1 : 1 < ℓ ^ n := one_lt_pow₀ hℓ hn_pos.ne'
  have hk2_ge1 : 1 ≤ k ^ 2 := one_le_pow₀ hk1.le
  refine satisfiesNabla2Cond_iff.mpr ⟨k ^ 2 * ℓ ^ n, by nlinarith, T, hT, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := hT.le.trans ht
  have ht_t1 : t₁ ≤ t := (le_max_left _ _).trans ht
  have ht_s1 : s₁ ≤ t := (le_max_left s₁ s₂).trans ((le_max_right _ _).trans ht)
  have ht_s2 : s₂ ≤ ℓ ^ n * t := by
    have := (le_max_right s₁ s₂).trans ((le_max_right _ _).trans ht)
    nlinarith
  have hiter := satisfiesNabla2Cond_iterate hℓ ht₁ hle n t ht_t1
  have hF_ge : k⁻¹ * G t ≤ F t := by
    rw [inv_mul_le_iff₀ hk0]
    have hFnn : 0 ≤ F t := by
      have := hFG t ht_s1; have := hnnG t ht0
      nlinarith [zero_lt_one.trans_le hK₁]
    exact (hFG t ht_s1).trans (mul_le_mul_of_nonneg_right hK₁k hFnn)
  have hF_le : F (ℓ ^ n * t) ≤ k * G (ℓ ^ n * t) :=
    (hGF (ℓ ^ n * t) ht_s2).trans (mul_le_mul_of_nonneg_right hK₂k (hnnG _ (by nlinarith)))
  have hconv_mul : k ^ 2 * G (ℓ ^ n * t) ≤ G (k ^ 2 * (ℓ ^ n * t)) :=
    convexOn_mul_le_mul_of_one_le hG_conv hG0 hk2_ge1 (by positivity)
  have hcoeff : 2 * (k ^ 2 * ℓ ^ n) ≤ (2 * ℓ) ^ n := by
    rw [mul_pow]; nlinarith [pow_pos (zero_lt_one.trans hℓ) n]
  have hstep : (2 * ℓ) ^ n * G t ≤ k ^ 2 * G (ℓ ^ n * t) := by
    have h1 : (2 * ℓ) ^ n * (k⁻¹ * G t) ≤ k * G (ℓ ^ n * t) :=
      (mul_le_mul_of_nonneg_left hF_ge (by positivity)).trans (hiter.trans hF_le)
    have h2 := mul_le_mul_of_nonneg_left h1 hk0.le
    have h3 : k * ((2 * ℓ) ^ n * (k⁻¹ * G t)) = (2 * ℓ) ^ n * G t := by
      field_simp [hk0.ne']
    linarith
  calc 2 * (k ^ 2 * ℓ ^ n) * G t ≤ (2 * ℓ) ^ n * G t :=
        mul_le_mul_of_nonneg_right hcoeff (hnnG t ht0)
    _ ≤ k ^ 2 * G (ℓ ^ n * t) := hstep
    _ ≤ G (k ^ 2 * (ℓ ^ n * t)) := hconv_mul
    _ = G (k ^ 2 * ℓ ^ n * t) := by ring_nf

/-- **`Remark \ref{Delta2complementaryrem}` `(iii)`**: for any nondecreasing nonnegative `F` with
`F t → +∞`, `SatisfiesNabla2Cond F` is equivalent to `\eqref{Delta2complementarywithC}`. -/
theorem satisfiesNabla2Cond_iff_exists_add {F : ℝ → ℝ}
    (hmono : MonotoneOn F (Set.Ici 0)) (hnn : ∀ t ≥ 0, 0 ≤ F t)
    (htop : Tendsto F atTop atTop) :
    SatisfiesNabla2Cond F ↔
      ∃ C ≥ (1 : ℝ), ∃ ℓ > (1 : ℝ), ∀ t ≥ (0 : ℝ), 2 * ℓ * F t ≤ F (ℓ * t) + 2 * ℓ * C := by
  constructor
  · intro hNabla
    obtain ⟨ℓ, hℓ, t₀, ht₀, hle⟩ := satisfiesNabla2Cond_iff.mp hNabla
    refine ⟨max (F t₀) 1, le_max_right _ _, ℓ, hℓ, fun t ht ↦ ?_⟩
    rcases le_or_gt t₀ t with htt₀ | htt₀
    · linarith [hle t htt₀,
        mul_nonneg (by linarith : 0 ≤ 2 * ℓ) (zero_le_one.trans (le_max_right (F t₀) 1))]
    · have hFt : F t ≤ max (F t₀) 1 :=
        (hmono (Set.mem_Ici.mpr ht) (Set.mem_Ici.mpr ht₀.le) htt₀.le).trans (le_max_left _ _)
      have hFℓ : 0 ≤ F (ℓ * t) := hnn (ℓ * t) (by positivity)
      nlinarith
  · rintro ⟨C, hC, ℓ, hℓ, hle⟩
    have hℓ0 : 0 < ℓ := zero_lt_one.trans hℓ
    obtain ⟨M, hM⟩ := eventually_atTop.mp (htop.eventually_ge_atTop (2 * ℓ * C + 4 * ℓ ^ 2 * C))
    let t₀ := max (M / ℓ ^ 2) 1
    have ht₀ : 0 < t₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine satisfiesNabla2Cond_iff.mpr ⟨ℓ ^ 2, one_lt_pow₀ hℓ two_ne_zero, t₀, ht₀, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := ht₀.le.trans ht
    have h1 := hle t ht0
    have h2 := hle (ℓ * t) (by positivity)
    have hiter : 4 * ℓ ^ 2 * F t ≤ F (ℓ ^ 2 * t) + (2 * ℓ * C + 4 * ℓ ^ 2 * C) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * ℓ)
      have hsq : ℓ * (ℓ * t) = ℓ ^ 2 * t := by ring
      rw [hsq] at h2
      nlinarith
    have hM_le : M ≤ ℓ ^ 2 * t := by
      have h := (le_max_left (M / ℓ ^ 2) 1).trans ht
      exact (div_le_iff₀ (sq_pos_of_pos hℓ0)).mp h |> fun h' ↦ by linarith
    have hbig : 2 * ℓ * C + 4 * ℓ ^ 2 * C ≤ F (ℓ ^ 2 * t) := hM (ℓ ^ 2 * t) hM_le
    linarith

/-- `SatisfiesNabla2Cond` is preserved under `IsPrincipalPart`. -/
theorem SatisfiesNabla2Cond.of_isPrincipalPart {Q F : ℝ → ℝ} (hp : IsPrincipalPart Q F)
    (hNabla : SatisfiesNabla2Cond Q) : SatisfiesNabla2Cond F := by
  obtain ⟨t₁, ht₁, heq⟩ := hp
  obtain ⟨ℓ, hℓ, t₀, ht₀, hle⟩ := satisfiesNabla2Cond_iff.mp hNabla
  refine satisfiesNabla2Cond_iff.mpr
    ⟨ℓ, hℓ, max t₀ t₁, lt_of_lt_of_le ht₀ (le_max_left _ _), fun t ht ↦ ?_⟩
  have ht0 : t₀ ≤ t := (le_max_left _ _).trans ht
  have ht1 : t₁ ≤ t := (le_max_right _ _).trans ht
  rw [← heq (ℓ * t) (by nlinarith), ← heq t ht1]
  exact hle t ht0

private lemma nComplement_comp_mul (F : ℝ → ℝ) {b : ℝ} (hb : 0 < b) (s : ℝ) :
    MeasureTheory.nComplement (fun t ↦ F (b * t)) s = MeasureTheory.nComplement F (s / b) := by
  rw [MeasureTheory.nComplement_def, MeasureTheory.nComplement_def]
  congr 1; ext r; constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨b * t, mul_nonneg hb.le ht, by rw [abs_div, abs_of_pos hb]; field_simp [hb.ne']⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u / b, div_nonneg hu hb.le, ?_⟩
    rw [mul_div_cancel₀ _ hb.ne', abs_div, abs_of_pos hb]; field_simp [hb.ne']

/-- **Duality between $\Delta_2$ and $\nabla_2$** (Krasnosel'skii–Rutickii Theorem 4.2): for an
$N$-function `F`, its complementary $N$-function `nComplement F` satisfies $\Delta_2$ if and only
if `F` satisfies $\nabla_2$. -/
theorem IsNFunction.satisfiesDelta2Cond_nComplement_iff_nabla2 {F : ℝ → ℝ}
    (hF : MeasureTheory.IsNFunction F) :
    SatisfiesDelta2Cond (MeasureTheory.nComplement F) ↔ SatisfiesNabla2Cond F := by
  have hFc := hF.nComplement
  constructor
  · intro hΔ
    obtain ⟨K, hK, s₀, hs₀, hle⟩ := satisfiesDelta2Cond_iff.mp hΔ
    let ℓ := max (K / 2) 2
    have hℓ : 1 < ℓ := lt_of_lt_of_le one_lt_two (le_max_right _ _)
    have hK_le : K ≤ 2 * ℓ := by linarith [le_max_left (K / 2) 2]
    let G : ℝ → ℝ := fun s ↦ MeasureTheory.nComplement F (2 * s)
    let D := G s₀
    have hGF : ∀ s ≥ (0 : ℝ), G s ≤ (2 * ℓ) * MeasureTheory.nComplement F s + D := fun s hs ↦ by
      rcases le_or_gt s₀ s with hs0 | hs0
      · have h1 := hle s hs0
        have h2 : K * MeasureTheory.nComplement F s ≤ (2 * ℓ) * MeasureTheory.nComplement F s :=
          mul_le_mul_of_nonneg_right hK_le (hFc.nonneg s)
        have hD0 : 0 ≤ D := hFc.nonneg (2 * s₀)
        linarith
      · have h1 : G s ≤ D := hFc.strictMonoOn_Ici.monotoneOn
          (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity)) (by linarith)
        have h2 : 0 ≤ (2 * ℓ) * MeasureTheory.nComplement F s :=
          mul_nonneg (by linarith) (hFc.nonneg s)
        linarith
    have hG_sup : Tendsto (fun s ↦ G s / s) atTop atTop := by
      have hcomp : Tendsto (fun s : ℝ ↦ MeasureTheory.nComplement F (2 * s) / (2 * s))
          atTop atTop :=
        hFc.tendsto_div_atTop.comp (tendsto_id.const_mul_atTop zero_lt_two)
      have heq : (fun s : ℝ ↦ G s / s) =
          fun s ↦ 2 * (MeasureTheory.nComplement F (2 * s) / (2 * s)) := by
        ext s; dsimp only [G]; ring
      rw [heq]; exact hcomp.const_mul_atTop zero_lt_two
    have hconj : ∀ u : ℝ, (2 * ℓ) * F (u / (2 * ℓ)) - D ≤ F (u / 2) := fun u ↦ by
      have h1 := lfyConjPhi_mul_sub_le_of_le_mul_add (fun s _ ↦ hFc.nonneg (2 * s)) hG_sup
        (by linarith : 0 < 2 * ℓ) hGF u
      rw [lfyConjPhi_eq_nComplement, lfyConjPhi_eq_nComplement] at h1
      change (2 * ℓ) * MeasureTheory.nComplement (MeasureTheory.nComplement F) (u / (2 * ℓ)) - D ≤
        MeasureTheory.nComplement (fun s ↦ MeasureTheory.nComplement F (2 * s)) u at h1
      rwa [nComplement_comp_mul (MeasureTheory.nComplement F) zero_lt_two u,
        MeasureTheory.IsNFunction.nComplement_nComplement hF] at h1
    rw [satisfiesNabla2Cond_iff_exists_add hF.strictMonoOn_Ici.monotoneOn
      (fun t _ ↦ hF.nonneg t) hF.tendsto_atTop]
    refine ⟨max (D / (2 * ℓ)) 1, le_max_right _ _, ℓ, hℓ, fun t ht ↦ ?_⟩
    have h1 := hconj (2 * ℓ * t)
    have h2 : 2 * ℓ * t / (2 * ℓ) = t := by field_simp [(by linarith : 2 * ℓ ≠ 0)]
    have h3 : 2 * ℓ * t / 2 = ℓ * t := by ring
    rw [h2, h3] at h1
    have hD_le : D ≤ 2 * ℓ * max (D / (2 * ℓ)) 1 := by
      have := mul_le_mul_of_nonneg_left (le_max_left (D / (2 * ℓ)) 1) (by linarith : 0 ≤ 2 * ℓ)
      rwa [mul_div_cancel₀ _ (by linarith : 2 * ℓ ≠ 0)] at this
    linarith
  · intro hNabla
    obtain ⟨ℓ, hℓ, t₀, ht₀, hle⟩ := satisfiesNabla2Cond_iff.mp hNabla
    let D := F t₀
    have hℓ0 : 0 < ℓ := zero_lt_one.trans hℓ
    have hC0 : 0 < (2 * ℓ)⁻¹ := inv_pos.mpr (by linarith)
    have hFG : ∀ t ≥ (0 : ℝ), F t ≤ (2 * ℓ)⁻¹ * F (ℓ * t) + D := fun t ht ↦ by
      rcases le_or_gt t₀ t with htt₀ | htt₀
      · have h1 := hle t htt₀
        have h2 : F t ≤ (2 * ℓ)⁻¹ * F (ℓ * t) := by
          rw [inv_mul_eq_div, le_div_iff₀ (by linarith : 0 < 2 * ℓ)]; linarith
        linarith [hF.nonneg t₀]
      · have h1 : F t ≤ D := hF.strictMonoOn_Ici.monotoneOn
          (Set.mem_Ici.mpr ht) (Set.mem_Ici.mpr ht₀.le) htt₀.le
        have h2 : 0 ≤ (2 * ℓ)⁻¹ * F (ℓ * t) := mul_nonneg hC0.le (hF.nonneg (ℓ * t))
        linarith
    have hconj : ∀ s : ℝ, MeasureTheory.nComplement F (2 * s) ≤
        (2 * ℓ) * MeasureTheory.nComplement F s + (2 * ℓ) * D := fun s ↦ by
      have h1 := IsNFunction.nComplement_mul_sub_le_of_le_mul_add hF hC0 hFG s
      rw [nComplement_comp_mul F hℓ0] at h1
      have harg : s / (2 * ℓ)⁻¹ / ℓ = 2 * s := by field_simp [hℓ0.ne']
      rw [harg] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * ℓ)
      have h3 : 2 * ℓ * ((2 * ℓ)⁻¹ * MeasureTheory.nComplement F (2 * s) - D) =
          MeasureTheory.nComplement F (2 * s) - 2 * ℓ * D := by
        field_simp [hℓ0.ne']
      linarith
    obtain ⟨S, hS⟩ := eventually_atTop.mp (hFc.tendsto_atTop.eventually_ge_atTop (2 * ℓ * D))
    refine satisfiesDelta2Cond_iff.mpr
      ⟨2 * ℓ + 1, by linarith, max S 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
        fun s hs ↦ ?_⟩
    have h1 := hconj s
    have h2 := hS s ((le_max_left _ _).trans hs)
    linarith

end Nabla2

/-! ### The $\Delta^2$- and $\nabla^2$-conditions -/

section DeltaSq

/-- A function `F : ℝ → ℝ` satisfies the $\Delta^2$-condition (`Section 7.3`) if
`∃ k > 1, ∃ t₀ > 0, ∀ t ≥ t₀, (F t) ^ 2 ≤ F (k * t)`. -/
def SatisfiesDeltaSqCond (F : ℝ → ℝ) : Prop :=
  ∃ k > (1 : ℝ), ∃ t₀ > (0 : ℝ), ∀ t ≥ t₀, (F t) ^ 2 ≤ F (k * t)

theorem satisfiesDeltaSqCond_def (F : ℝ → ℝ) :
    SatisfiesDeltaSqCond F = (∃ k > (1 : ℝ), ∃ t₀ > (0 : ℝ), ∀ t ≥ t₀, (F t) ^ 2 ≤ F (k * t)) :=
  by rfl

@[simp, grind =]
theorem satisfiesDeltaSqCond_iff {F : ℝ → ℝ} :
    SatisfiesDeltaSqCond F ↔ ∃ k > (1 : ℝ), ∃ t₀ > (0 : ℝ), ∀ t ≥ t₀, (F t) ^ 2 ≤ F (k * t) := by
  rfl

/-- A function `F : ℝ → ℝ` satisfies the $\nabla^2$-condition (`Section 7.3`) if
`∃ k > 1, ∃ t₀ > 0, ∀ t ≥ t₀, F (t ^ 2) ≤ k * t * F t`. -/
def SatisfiesNablaSqCond (F : ℝ → ℝ) : Prop :=
  ∃ k > (1 : ℝ), ∃ t₀ > (0 : ℝ), ∀ t ≥ t₀, F (t ^ 2) ≤ k * t * F t

theorem satisfiesNablaSqCond_def (F : ℝ → ℝ) :
    SatisfiesNablaSqCond F = (∃ k > (1 : ℝ), ∃ t₀ > (0 : ℝ), ∀ t ≥ t₀, F (t ^ 2) ≤ k * t * F t) :=
  by rfl

@[simp, grind =]
theorem satisfiesNablaSqCond_iff {F : ℝ → ℝ} :
    SatisfiesNablaSqCond F ↔ ∃ k > (1 : ℝ), ∃ t₀ > (0 : ℝ), ∀ t ≥ t₀, F (t ^ 2) ≤ k * t * F t := by
  rfl

/-- `SatisfiesDeltaSqCond` is preserved under `OrliczEquivC` for nonnegative functions. -/
theorem SatisfiesDeltaSqCond.of_orliczEquivC {F G : ℝ → ℝ}
    (hmonoG : MonotoneOn G (Set.Ici 0)) (hnnG : ∀ t ≥ 0, 0 ≤ G t)
    (heq : OrliczEquivC F G) (hΔ : SatisfiesDeltaSqCond F) :
    SatisfiesDeltaSqCond G := by
  obtain ⟨k, hk, t₀, ht₀, hle⟩ := satisfiesDeltaSqCond_iff.mp hΔ
  obtain ⟨K₁, hK₁, s₁, hs₁, hFG⟩ := heq.1
  obtain ⟨K₂, hK₂, s₂, hs₂, hGF⟩ := heq.2
  let k' := max (K₁ * k * K₂) 2
  have hk'1 : 1 < k' := lt_of_lt_of_le one_lt_two (le_max_right _ _)
  let T := max s₂ (max (t₀ / K₂) (s₁ / (k * K₂)))
  have hT : 0 < T := lt_of_lt_of_le hs₂ (le_max_left _ _)
  refine satisfiesDeltaSqCond_iff.mpr ⟨k', hk'1, T, hT, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := hT.le.trans ht
  have ht_s2 : s₂ ≤ t := (le_max_left _ _).trans ht
  have ht_t0 : t₀ ≤ K₂ * t := by
    have := (le_max_left (t₀ / K₂) _).trans ((le_max_right _ _).trans ht)
    exact (div_le_iff₀ hK₂).mp this |> fun h ↦ by linarith
  have ht_s1 : s₁ ≤ k * (K₂ * t) := by
    have := (le_max_right (t₀ / K₂) _).trans ((le_max_right _ _).trans ht)
    have h := (div_le_iff₀ (mul_pos (zero_lt_one.trans hk) hK₂)).mp this
    linarith
  have h1 : G t ≤ F (K₂ * t) := hGF t ht_s2
  have h2 : (G t) ^ 2 ≤ (F (K₂ * t)) ^ 2 := by
    nlinarith [hnnG t ht0]
  calc (G t) ^ 2 ≤ (F (K₂ * t)) ^ 2 := h2
    _ ≤ F (k * (K₂ * t)) := hle (K₂ * t) ht_t0
    _ ≤ G (K₁ * (k * (K₂ * t))) := hFG (k * (K₂ * t)) ht_s1
    _ = G (K₁ * k * K₂ * t) := by ring_nf
    _ ≤ G (k' * t) :=
      hmonoG (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity))
        (mul_le_mul_of_nonneg_right (le_max_left _ _) ht0)

/-- `SatisfiesDeltaSqCond` is preserved under `IsPrincipalPart`. -/
theorem SatisfiesDeltaSqCond.of_isPrincipalPart {Q F : ℝ → ℝ} (hp : IsPrincipalPart Q F)
    (hΔ : SatisfiesDeltaSqCond Q) : SatisfiesDeltaSqCond F := by
  obtain ⟨t₁, ht₁, heq⟩ := hp
  obtain ⟨k, hk, t₀, ht₀, hle⟩ := satisfiesDeltaSqCond_iff.mp hΔ
  refine satisfiesDeltaSqCond_iff.mpr
    ⟨k, hk, max t₀ t₁, lt_of_lt_of_le ht₀ (le_max_left _ _), fun t ht ↦ ?_⟩
  have ht0 : t₀ ≤ t := (le_max_left _ _).trans ht
  have ht1 : t₁ ≤ t := (le_max_right _ _).trans ht
  rw [← heq (k * t) (by nlinarith), ← heq t ht1]
  exact hle t ht0

private lemma rpow_iterate_of_rpow_le {F : ℝ → ℝ} {α K t₀ : ℝ} (hα : 1 < α) (hK : 1 < K)
    (ht₀ : 0 < t₀) (hnn : ∀ t ≥ 0, 0 ≤ F t) (hle : ∀ t ≥ t₀, (F t) ^ α ≤ F (K * t)) (n : ℕ) :
    ∀ t ≥ t₀, (F t) ^ (α ^ n) ≤ F (K ^ n * t) := by
  induction n with
  | zero => intro t _; simp
  | succ n ih =>
    intro t ht
    have hpow : t₀ ≤ K ^ n * t := by
      have h1 : (1 : ℝ) ≤ K ^ n := one_le_pow₀ hK.le
      nlinarith
    have hFt_nn : 0 ≤ F t := hnn t (ht₀.le.trans ht)
    calc (F t) ^ (α ^ (n + 1)) = ((F t) ^ (α ^ n)) ^ α := by
          rw [← Real.rpow_mul hFt_nn, pow_succ]
      _ ≤ (F (K ^ n * t)) ^ α :=
          Real.rpow_le_rpow (Real.rpow_nonneg hFt_nn _) (ih t ht) (by linarith)
      _ ≤ F (K * (K ^ n * t)) := hle _ hpow
      _ = F (K ^ (n + 1) * t) := by congr 1; ring

/-- Equivalence `SatisfiesDeltaSqCond F ↔ ∀ α > 1, OrliczEquivC (fun t ↦ (F t) ^ α) F` for
nondecreasing nonnegative `F` with `F t → +∞` (Section 7.3, line 1490). -/
theorem satisfiesDeltaSqCond_iff_forall_rpow_orliczEquivC {F : ℝ → ℝ}
    (hmono : MonotoneOn F (Set.Ici 0)) (hnn : ∀ t ≥ 0, 0 ≤ F t)
    (htop : Tendsto F atTop atTop) :
    SatisfiesDeltaSqCond F ↔ ∀ α > (1 : ℝ), OrliczEquivC (fun t ↦ (F t) ^ α) F := by
  constructor
  · intro hΔ α hα
    obtain ⟨k, hk, t₀, ht₀, hle⟩ := satisfiesDeltaSqCond_iff.mp hΔ
    obtain ⟨n, hn⟩ := exists_nat_pow_gt (by norm_num : (1 : ℝ) < 2) α
    have hiter : ∀ t ≥ t₀, (F t) ^ ((2 : ℝ) ^ n) ≤ F (k ^ n * t) :=
      rpow_iterate_of_rpow_le one_lt_two hk ht₀ hnn (fun t ht ↦ by
        simpa [Real.rpow_two] using hle t ht) n
    obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp (htop.eventually_ge_atTop (1 : ℝ))
    let T := max t₀ (max t₁ 1)
    have hT : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_right t₁ 1).trans (le_max_right _ _))
    refine ⟨⟨k ^ n, pow_pos (zero_lt_one.trans hk) n, T, hT, fun t ht ↦ ?_⟩,
      ⟨1, zero_lt_one, T, hT, fun t ht ↦ ?_⟩⟩
    · have hF1 : 1 ≤ F t := ht₁ t ((le_max_left t₁ 1).trans ((le_max_right _ _).trans ht))
      exact (Real.rpow_le_rpow_of_exponent_le hF1 hn.le).trans
        (hiter t ((le_max_left _ _).trans ht))
    · have hF1 : 1 ≤ F t := ht₁ t ((le_max_left t₁ 1).trans ((le_max_right _ _).trans ht))
      rw [one_mul]; simpa using Real.rpow_le_rpow_of_exponent_le hF1 hα.le
  · intro h
    obtain ⟨K, hK, t₀, ht₀, hle⟩ := (h 2 one_lt_two).1
    let k := max K 2
    refine satisfiesDeltaSqCond_iff.mpr
      ⟨k, lt_of_lt_of_le one_lt_two (le_max_right _ _), t₀, ht₀, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := ht₀.le.trans ht
    calc (F t) ^ 2 = (F t) ^ (2 : ℝ) := (Real.rpow_two (F t)).symm
      _ ≤ F (K * t) := hle t ht
      _ ≤ F (k * t) :=
        hmono (Set.mem_Ici.mpr (mul_nonneg hK.le ht0)) (Set.mem_Ici.mpr (by positivity))
          (mul_le_mul_of_nonneg_right (le_max_left _ _) ht0)

/-- Equivalence `SatisfiesDeltaSqCond F ↔ ∃ α > 1, OrliczEquivC (fun t ↦ (F t) ^ α) F` for
nondecreasing nonnegative `F` with `F t → +∞` (Section 7.3, line 1490). -/
theorem satisfiesDeltaSqCond_iff_exists_rpow_orliczEquivC {F : ℝ → ℝ}
    (hmono : MonotoneOn F (Set.Ici 0)) (hnn : ∀ t ≥ 0, 0 ≤ F t)
    (htop : Tendsto F atTop atTop) :
    SatisfiesDeltaSqCond F ↔ ∃ α > (1 : ℝ), OrliczEquivC (fun t ↦ (F t) ^ α) F := by
  constructor
  · intro hΔ
    exact ⟨2, one_lt_two,
      (satisfiesDeltaSqCond_iff_forall_rpow_orliczEquivC hmono hnn htop).mp hΔ 2 one_lt_two⟩
  · rintro ⟨α, hα, heq⟩
    obtain ⟨K, hK, t₀, ht₀, hle⟩ := heq.1
    let K' := max K 2
    have hK'1 : 1 < K' := lt_of_lt_of_le one_lt_two (le_max_right _ _)
    have hle' : ∀ t ≥ t₀, (F t) ^ α ≤ F (K' * t) := fun t ht ↦
      (hle t ht).trans (hmono (Set.mem_Ici.mpr (mul_nonneg hK.le (ht₀.le.trans ht)))
        (Set.mem_Ici.mpr (mul_nonneg (zero_le_one.trans hK'1.le) (ht₀.le.trans ht)))
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (ht₀.le.trans ht)))
    obtain ⟨m, hm⟩ := exists_nat_pow_gt hα (2 : ℝ)
    have hm_pos : 0 < m := by
      by_contra h0; push Not at h0; rw [Nat.le_zero.mp h0, pow_zero] at hm; norm_num at hm
    have hiter := rpow_iterate_of_rpow_le hα hK'1 ht₀ hnn hle' m
    obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp (htop.eventually_ge_atTop (1 : ℝ))
    let T := max t₀ (max t₁ 1)
    have hT : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_right t₁ 1).trans (le_max_right _ _))
    refine satisfiesDeltaSqCond_iff.mpr ⟨K' ^ m, one_lt_pow₀ hK'1 hm_pos.ne', T, hT, fun t ht ↦ ?_⟩
    have hF1 : 1 ≤ F t := ht₁ t ((le_max_left t₁ 1).trans ((le_max_right _ _).trans ht))
    calc (F t) ^ 2 = (F t) ^ (2 : ℝ) := (Real.rpow_two (F t)).symm
      _ ≤ (F t) ^ (α ^ m) := Real.rpow_le_rpow_of_exponent_le hF1 hm.le
      _ ≤ F (K' ^ m * t) := hiter t ((le_max_left _ _).trans ht)

end DeltaSq

/-! ### The $\Delta_3$-condition -/

section Delta3

/-- A function `F : ℝ → ℝ` satisfies the $\Delta_3$-condition (`\eqref{Delta3}`) if
`∃ k > 1, ∃ t₀ > 0, ∀ t ≥ t₀, t * F t ≤ F (k * t)`. -/
def SatisfiesDelta3Cond (F : ℝ → ℝ) : Prop :=
  ∃ k > (1 : ℝ), ∃ t₀ > (0 : ℝ), ∀ t ≥ t₀, t * F t ≤ F (k * t)

theorem satisfiesDelta3Cond_def (F : ℝ → ℝ) :
    SatisfiesDelta3Cond F = (∃ k > (1 : ℝ), ∃ t₀ > (0 : ℝ), ∀ t ≥ t₀, t * F t ≤ F (k * t)) := by
  rfl

@[simp, grind =]
theorem satisfiesDelta3Cond_iff {F : ℝ → ℝ} :
    SatisfiesDelta3Cond F ↔ ∃ k > (1 : ℝ), ∃ t₀ > (0 : ℝ), ∀ t ≥ t₀, t * F t ≤ F (k * t) := by
  rfl

/-- Primitive integral `t ↦ ∫ s in 0..|t|, F s` (`\eqref{Delta3equivequ}`, `\widetilde{F}`). -/
def integralFun (F : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..|t|, F s

theorem integralFun_def (F : ℝ → ℝ) :
    integralFun F = fun t ↦ ∫ s in (0 : ℝ)..|t|, F s := by rfl

@[simp, grind =]
theorem integralFun_apply (F : ℝ → ℝ) (t : ℝ) :
    integralFun F t = ∫ s in (0 : ℝ)..|t|, F s := by rfl

theorem integralFun_of_nonneg (F : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    integralFun F t = ∫ s in (0 : ℝ)..t, F s := by
  rw [integralFun_apply, abs_of_nonneg ht]

/-- `Δ^2` implies `Δ_3` whenever `F t / t → +∞` (in particular, for every $N$-function). -/
theorem SatisfiesDeltaSqCond.satisfiesDelta3Cond {F : ℝ → ℝ} (hnn : ∀ t ≥ 0, 0 ≤ F t)
    (hsup : Tendsto (fun t ↦ F t / t) atTop atTop) (hΔ : SatisfiesDeltaSqCond F) :
    SatisfiesDelta3Cond F := by
  obtain ⟨k, hk, t₀, ht₀, hle⟩ := satisfiesDeltaSqCond_iff.mp hΔ
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp (hsup.eventually_ge_atTop (1 : ℝ))
  let T := max t₀ (max t₁ 1)
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_right t₁ 1).trans (le_max_right _ _))
  refine satisfiesDelta3Cond_iff.mpr ⟨k, hk, T, hT, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := hT.trans_le ht
  have ht_le_F : t ≤ F t :=
    (one_le_div ht_pos).mp (ht₁ t ((le_max_left t₁ 1).trans ((le_max_right _ _).trans ht)))
  calc t * F t ≤ F t * F t := mul_le_mul_of_nonneg_right ht_le_F (hnn t ht_pos.le)
    _ = (F t) ^ 2 := (sq (F t)).symm
    _ ≤ F (k * t) := hle t ((le_max_left _ _).trans ht)

/-- `Δ_3` implies `∇_2` for nonnegative functions on `[0, ∞)` (Section 7.4, line 1649). -/
theorem SatisfiesDelta3Cond.satisfiesNabla2Cond {F : ℝ → ℝ} (hnn : ∀ t ≥ 0, 0 ≤ F t)
    (hΔ : SatisfiesDelta3Cond F) : SatisfiesNabla2Cond F := by
  obtain ⟨k, hk, t₀, ht₀, hle⟩ := satisfiesDelta3Cond_iff.mp hΔ
  refine satisfiesNabla2Cond_iff.mpr
    ⟨k, hk, max t₀ (2 * k), lt_of_lt_of_le ht₀ (le_max_left _ _), fun t ht ↦ ?_⟩
  have h2k : 2 * k ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 ≤ t := ht₀.le.trans ((le_max_left _ _).trans ht)
  exact (mul_le_mul_of_nonneg_right h2k (hnn t ht0)).trans (hle t ((le_max_left _ _).trans ht))

/-- `SatisfiesDelta3Cond` is preserved under `OrliczEquivC` for nonnegative monotone functions. -/
theorem SatisfiesDelta3Cond.of_orliczEquivC {F G : ℝ → ℝ}
    (hmonoG : MonotoneOn G (Set.Ici 0)) (hnnG : ∀ t ≥ 0, 0 ≤ G t)
    (heq : OrliczEquivC F G) (hΔ : SatisfiesDelta3Cond F) :
    SatisfiesDelta3Cond G := by
  obtain ⟨k, hk, t₀, ht₀, hle⟩ := satisfiesDelta3Cond_iff.mp hΔ
  obtain ⟨K₁, hK₁, s₁, hs₁, hFG⟩ := heq.1
  obtain ⟨K₂, hK₂, s₂, hs₂, hGF⟩ := heq.2
  have hk0 : 0 < k := zero_lt_one.trans hk
  have hK₂_ge : ∀ t ≥ max s₂ (max (t₀ / K₂) (s₁ / (k * K₂))),
      K₂ * t * G t ≤ G (K₁ * k * K₂ * t) := fun t ht ↦ by
    have ht_t0 : t₀ ≤ K₂ * t := by
      have := (le_max_left (t₀ / K₂) _).trans ((le_max_right _ _).trans ht)
      exact (div_le_iff₀ hK₂).mp this |> fun h ↦ by linarith
    have ht_s1 : s₁ ≤ k * (K₂ * t) := by
      have := (le_max_right (t₀ / K₂) _).trans ((le_max_right _ _).trans ht)
      have h := (div_le_iff₀ (mul_pos hk0 hK₂)).mp this
      linarith
    calc K₂ * t * G t ≤ K₂ * t * F (K₂ * t) :=
          mul_le_mul_of_nonneg_left (hGF t ((le_max_left _ _).trans ht))
            (by linarith [hK₂, (lt_of_lt_of_le hs₂ (le_max_left _ _)).le.trans ht])
      _ ≤ F (k * (K₂ * t)) := hle (K₂ * t) ht_t0
      _ ≤ G (K₁ * (k * (K₂ * t))) := hFG (k * (K₂ * t)) ht_s1
      _ = G (K₁ * k * K₂ * t) := by ring_nf
  let c := max (K₁ * k * K₂) 2
  have hc1 : 1 < c := lt_of_lt_of_le one_lt_two (le_max_right _ _)
  have hc0 : 0 < c := zero_lt_one.trans hc1
  let T₀ := max s₂ (max (t₀ / K₂) (s₁ / (k * K₂)))
  have hT₀ : 0 < T₀ := lt_of_lt_of_le hs₂ (le_max_left _ _)
  have hstep : ∀ t ≥ T₀, K₂ * t * G t ≤ G (c * t) := fun t ht ↦
    (hK₂_ge t ht).trans (hmonoG
      (Set.mem_Ici.mpr (mul_nonneg
        (mul_nonneg (mul_nonneg hK₁.le hk0.le) hK₂.le) (hT₀.le.trans ht)))
      (Set.mem_Ici.mpr (mul_nonneg hc0.le (hT₀.le.trans ht)))
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hT₀.le.trans ht)))
  let T := max T₀ (1 / (K₂ ^ 2 * c))
  have hT : 0 < T := lt_of_lt_of_le hT₀ (le_max_left _ _)
  refine satisfiesDelta3Cond_iff.mpr ⟨c ^ 2, one_lt_pow₀ hc1 two_ne_zero, T, hT, fun t ht ↦ ?_⟩
  have htT₀ : T₀ ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 ≤ t := hT₀.le.trans htT₀
  have hctT₀ : T₀ ≤ c * t := by nlinarith
  have h1 := hstep t htT₀
  have h2 := hstep (c * t) hctT₀
  have hbig : 1 ≤ K₂ ^ 2 * c * t := by
    have := (le_max_right T₀ _).trans ht
    have h := (div_le_iff₀ (by positivity : 0 < K₂ ^ 2 * c)).mp this
    linarith
  calc t * G t = 1 * (t * G t) := (one_mul _).symm
    _ ≤ (K₂ ^ 2 * c * t) * (t * G t) :=
        mul_le_mul_of_nonneg_right hbig (mul_nonneg ht0 (hnnG t ht0))
    _ = K₂ * (c * t) * (K₂ * t * G t) := by ring
    _ ≤ K₂ * (c * t) * G (c * t) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ G (c * (c * t)) := h2
    _ = G (c ^ 2 * t) := by ring_nf

/-- `SatisfiesDelta3Cond` is preserved under `IsPrincipalPart`. -/
theorem SatisfiesDelta3Cond.of_isPrincipalPart {Q F : ℝ → ℝ} (hp : IsPrincipalPart Q F)
    (hΔ : SatisfiesDelta3Cond Q) : SatisfiesDelta3Cond F := by
  obtain ⟨t₁, ht₁, heq⟩ := hp
  obtain ⟨k, hk, t₀, ht₀, hle⟩ := satisfiesDelta3Cond_iff.mp hΔ
  refine satisfiesDelta3Cond_iff.mpr
    ⟨k, hk, max t₀ t₁, lt_of_lt_of_le ht₀ (le_max_left _ _), fun t ht ↦ ?_⟩
  have ht0 : t₀ ≤ t := (le_max_left _ _).trans ht
  have ht1 : t₁ ≤ t := (le_max_right _ _).trans ht
  rw [← heq (k * t) (by nlinarith), ← heq t ht1]
  exact hle t ht0

/-- `F` satisfies `Δ_3` iff `t ↦ t * F t` is equivalent to `F` under `OrliczEquivC` (Section 7.4,
lines 1654–1657). -/
theorem satisfiesDelta3Cond_iff_mul_orliczEquivC {F : ℝ → ℝ}
    (hmono : MonotoneOn F (Set.Ici 0)) (hnn : ∀ t ≥ 0, 0 ≤ F t) :
    SatisfiesDelta3Cond F ↔ OrliczEquivC (fun t ↦ t * F t) F := by
  constructor
  · intro hΔ
    obtain ⟨k, hk, t₀, ht₀, hle⟩ := satisfiesDelta3Cond_iff.mp hΔ
    refine ⟨⟨k, zero_lt_one.trans hk, t₀, ht₀, hle⟩,
      ⟨1, zero_lt_one, 1, zero_lt_one, fun t ht ↦ ?_⟩⟩
    rw [one_mul]; exact le_mul_of_one_le_left (hnn t (zero_le_one.trans ht)) ht
  · intro heq
    obtain ⟨K, hK, t₀, ht₀, hle⟩ := heq.1
    refine satisfiesDelta3Cond_iff.mpr
      ⟨max K 2, lt_of_lt_of_le one_lt_two (le_max_right _ _), t₀, ht₀, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := ht₀.le.trans ht
    exact (hle t ht).trans (hmono (Set.mem_Ici.mpr (mul_nonneg hK.le ht0))
      (Set.mem_Ici.mpr (by positivity))
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ht0))

private lemma mul_le_integralFun_two_mul {g : ℝ → ℝ} (hmono : MonotoneOn g (Set.Ici 0))
    (hnn : ∀ s ≥ 0, 0 ≤ g s) {t : ℝ} (ht : 0 ≤ t) :
    t * g t ≤ integralFun g (2 * t) := by
  rw [integralFun_of_nonneg g (by linarith)]
  have hint1 : IntervalIntegrable g volume 0 t :=
    (hmono.mono (by intro x hx; rw [Set.uIcc_of_le ht] at hx; exact hx.1)).intervalIntegrable
  have hint2 : IntervalIntegrable g volume t (2 * t) :=
    (hmono.mono (by intro x hx; rw [Set.uIcc_of_le (by linarith : t ≤ 2 * t)] at hx
                    exact ht.trans hx.1)).intervalIntegrable
  rw [← integral_add_adjacent_intervals hint1 hint2]
  have hnn_int : 0 ≤ ∫ s in (0 : ℝ)..t, g s :=
    integral_nonneg ht fun s hs ↦ hnn s hs.1
  have hge : t * g t ≤ ∫ s in t..(2 * t), g s := by
    have hconst : t * g t = ∫ _ in t..(2 * t), g t := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hconst]
    exact integral_mono_on (by linarith) intervalIntegrable_const hint2
      fun s hs ↦ hmono (Set.mem_Ici.mpr ht) (Set.mem_Ici.mpr (ht.trans hs.1)) hs.1
  linarith

private lemma integralFun_le_mul {g : ℝ → ℝ} (hmono : MonotoneOn g (Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    integralFun g t ≤ t * g t := by
  rw [integralFun_of_nonneg g ht]
  have hint : IntervalIntegrable g volume 0 t :=
    (hmono.mono (by intro x hx; rw [Set.uIcc_of_le ht] at hx; exact hx.1)).intervalIntegrable
  have hconst : t * g t = ∫ _ in (0 : ℝ)..t, g t := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [hconst]
  exact integral_mono_on ht hint intervalIntegrable_const
    fun s hs ↦ hmono (Set.mem_Ici.mpr hs.1) (Set.mem_Ici.mpr ht) hs.2

private lemma delta3_iff_integralFun_equiv {g : ℝ → ℝ} (hmono : MonotoneOn g (Set.Ici 0))
    (hnn : ∀ s ≥ 0, 0 ≤ g s) :
    SatisfiesDelta3Cond g ↔ OrliczEquivC (integralFun g) g := by
  constructor
  · intro hΔ
    obtain ⟨k, hk, t₀, ht₀, hle⟩ := satisfiesDelta3Cond_iff.mp hΔ
    refine ⟨⟨k, zero_lt_one.trans hk, t₀, ht₀, fun t ht ↦
        (integralFun_le_mul hmono (ht₀.le.trans ht)).trans (hle t ht)⟩,
      ⟨2, zero_lt_two, 1, zero_lt_one, fun t ht ↦ ?_⟩⟩
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    exact (le_mul_of_one_le_left (hnn t ht0) ht).trans (mul_le_integralFun_two_mul hmono hnn ht0)
  · intro heq
    obtain ⟨k, hk, t₀, ht₀, hle⟩ := heq.1
    let k' := max (2 * k) 2
    refine satisfiesDelta3Cond_iff.mpr
      ⟨k', lt_of_lt_of_le one_lt_two (le_max_right _ _), t₀, ht₀, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := ht₀.le.trans ht
    calc t * g t ≤ integralFun g (2 * t) := mul_le_integralFun_two_mul hmono hnn ht0
      _ ≤ g (k * (2 * t)) := hle (2 * t) (by linarith)
      _ = g (2 * k * t) := by ring_nf
      _ ≤ g (k' * t) := hmono (Set.mem_Ici.mpr (by positivity))
          (Set.mem_Ici.mpr (by positivity))
          (mul_le_mul_of_nonneg_right (le_max_left _ _) ht0)

/-- **`Lemma \ref{Delta3equiv}`**: for any $N$-function `F`, the four conditions
`(i) SatisfiesDelta3Cond F`, `(ii) OrliczEquivC (integralFun F) F`,
`(iii) SatisfiesDelta3Cond (nRightDeriv F)`, and `(iv) OrliczEquivC F (nRightDeriv F)` are
equivalent. -/
theorem IsNFunction.delta3_tfae {F : ℝ → ℝ} (hF : MeasureTheory.IsNFunction F) :
    [SatisfiesDelta3Cond F,
      OrliczEquivC (integralFun F) F,
      SatisfiesDelta3Cond (nRightDeriv F),
      OrliczEquivC F (nRightDeriv F)].TFAE := by
  have hf := IsNFunction.isNFunctionRightDensity_nRightDeriv hF
  have hf_nn : ∀ s ≥ 0, 0 ≤ nRightDeriv F s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs with rfl | hpos
    · exact hf.map_zero.ge
    · exact (hf.pos hpos).le
  have hF_eq : F = integralFun (nRightDeriv F) := by
    ext x
    rw [IsNFunction.eq_nFunctionOfRightDensity_nRightDeriv hF x, nFunctionOfRightDensity_apply,
      integralFun_apply]
  have h12 : SatisfiesDelta3Cond F ↔ OrliczEquivC (integralFun F) F :=
    delta3_iff_integralFun_equiv hF.strictMonoOn_Ici.monotoneOn (fun t _ ↦ hF.nonneg t)
  have h34 : SatisfiesDelta3Cond (nRightDeriv F) ↔ OrliczEquivC F (nRightDeriv F) := by
    simpa only [← hF_eq] using delta3_iff_integralFun_equiv hf.monotoneOn hf_nn
  have h13 : SatisfiesDelta3Cond F → SatisfiesDelta3Cond (nRightDeriv F) := by
    intro hΔ
    obtain ⟨k, hk, t₀, ht₀, hle⟩ := satisfiesDelta3Cond_iff.mp hΔ
    have hk0 : 0 < k := zero_lt_one.trans hk
    have hstep_sharp : ∀ y ≥ t₀ / 2, y * nRightDeriv F y ≤ k * nRightDeriv F (2 * k * y) := by
      intro y hy
      have hy0 : 0 < y := lt_of_lt_of_le (half_pos ht₀) hy
      have ha : y * nRightDeriv F y ≤ F (2 * y) := by
        simpa only [← hF_eq] using mul_le_integralFun_two_mul hf.monotoneOn hf_nn hy0.le
      have hb : 2 * y * F (2 * y) ≤ F (k * (2 * y)) := hle (2 * y) (by linarith)
      have hc : F (2 * k * y) ≤ (2 * k * y) * nRightDeriv F (2 * k * y) := by
        simpa only [← hF_eq] using
          integralFun_le_mul hf.monotoneOn (mul_nonneg (mul_nonneg zero_le_two hk0.le) hy0.le)
      have hd : 2 * y * (y * nRightDeriv F y) ≤ 2 * y * (k * nRightDeriv F (2 * k * y)) := by
        calc 2 * y * (y * nRightDeriv F y) ≤ 2 * y * F (2 * y) :=
              mul_le_mul_of_nonneg_left ha (by linarith)
          _ ≤ F (k * (2 * y)) := hb
          _ = F (2 * k * y) := by ring_nf
          _ ≤ (2 * k * y) * nRightDeriv F (2 * k * y) := hc
          _ = 2 * y * (k * nRightDeriv F (2 * k * y)) := by ring
      exact le_of_mul_le_mul_left hd (by linarith)
    refine satisfiesDelta3Cond_iff.mpr
      ⟨4 * k ^ 2, by nlinarith, max t₀ (2 * k), lt_of_lt_of_le ht₀ (le_max_left _ _),
        fun x hx ↦ ?_⟩
    have hx_t0 : t₀ ≤ x := (le_max_left _ _).trans hx
    have hx_2k : 2 * k ≤ x := (le_max_right _ _).trans hx
    have hx0 : 0 ≤ x := ht₀.le.trans hx_t0
    have hs1 := hstep_sharp x (by linarith)
    have hs2 := hstep_sharp (2 * k * x) (by nlinarith)
    have h_mid : k * nRightDeriv F (2 * k * x) ≤
        (2 * k * x) * nRightDeriv F (2 * k * x) / (2 * k) := by
      rw [show (2 * k * x) * nRightDeriv F (2 * k * x) / (2 * k) =
          x * nRightDeriv F (2 * k * x) by field_simp [(by linarith : 2 * k ≠ 0)]]
      exact mul_le_mul_of_nonneg_right (by linarith)
        (hf_nn _ (mul_nonneg (mul_nonneg zero_le_two hk0.le) hx0))
    have h_div : (2 * k * x) * nRightDeriv F (2 * k * x) / (2 * k) ≤
        nRightDeriv F (4 * k ^ 2 * x) := by
      rw [div_le_iff₀ (by linarith : 0 < 2 * k)]
      calc (2 * k * x) * nRightDeriv F (2 * k * x)
            ≤ k * nRightDeriv F (2 * k * (2 * k * x)) := hs2
        _ = k * nRightDeriv F (4 * k ^ 2 * x) := by ring_nf
        _ ≤ nRightDeriv F (4 * k ^ 2 * x) * (2 * k) := by
            nlinarith [hf_nn (4 * k ^ 2 * x) (mul_nonneg (by positivity) hx0)]
    exact hs1.trans (h_mid.trans h_div)
  have h31 : SatisfiesDelta3Cond (nRightDeriv F) → SatisfiesDelta3Cond F := fun h3 ↦
    h3.of_orliczEquivC hF.strictMonoOn_Ici.monotoneOn (fun t _ ↦ hF.nonneg t) (h34.mp h3).symm
  tfae_have 1 ↔ 2 := h12
  tfae_have 3 ↔ 4 := h34
  tfae_have 1 → 3 := h13
  tfae_have 3 → 1 := h31
  tfae_finish

/-- Consequence of `Lemma \ref{Delta3equiv}`: if an $N$-function `F` satisfies `Δ_3`, then its
primitive `integralFun F` also satisfies `Δ_3`. -/
theorem IsNFunction.satisfiesDelta3Cond_integralFun {F : ℝ → ℝ} (hF : MeasureTheory.IsNFunction F)
    (hΔ : SatisfiesDelta3Cond F) : SatisfiesDelta3Cond (integralFun F) := by
  have heq : OrliczEquivC (integralFun F) F := ((IsNFunction.delta3_tfae hF).out 1 2).mp hΔ
  have hmono : MonotoneOn (integralFun F) (Set.Ici 0) := fun a ha b hb hab ↦ by
    rw [integralFun_of_nonneg F ha, integralFun_of_nonneg F hb]
    have h1 : IntervalIntegrable F volume 0 a :=
      (hF.strictMonoOn_Ici.monotoneOn.mono (by
        intro x hx; rw [Set.uIcc_of_le ha] at hx; exact hx.1)).intervalIntegrable
    have h2 : IntervalIntegrable F volume a b :=
      (hF.strictMonoOn_Ici.monotoneOn.mono (by
        intro x hx; rw [Set.uIcc_of_le hab] at hx; exact ha.trans hx.1)).intervalIntegrable
    rw [← integral_add_adjacent_intervals h1 h2]
    have hnn_int : 0 ≤ ∫ s in a..b, F s := integral_nonneg hab fun s _ ↦ hF.nonneg s
    linarith
  have hnn : ∀ t ≥ 0, 0 ≤ integralFun F t := fun t ht ↦ by
    rw [integralFun_of_nonneg F ht]
    exact integral_nonneg ht fun s _ ↦ hF.nonneg s
  exact hΔ.of_orliczEquivC hmono hnn heq.symm

end Delta3

/-! ### The $\Delta'$-condition -/

section DeltaPrime

/-- A function `F : ℝ → ℝ` satisfies the $\Delta'$-condition (`Section 7.5`) if
`∃ k > 0, ∃ u₀ > 0, ∀ t ≥ u₀, ∀ s ≥ u₀, F (t * s) ≤ k * F t * F s`. -/
def SatisfiesDeltaPrimeCond (F : ℝ → ℝ) : Prop :=
  ∃ k > (0 : ℝ), ∃ u₀ > (0 : ℝ), ∀ t ≥ u₀, ∀ s ≥ u₀, F (t * s) ≤ k * F t * F s

theorem satisfiesDeltaPrimeCond_def (F : ℝ → ℝ) :
    SatisfiesDeltaPrimeCond F =
      (∃ k > (0 : ℝ), ∃ u₀ > (0 : ℝ), ∀ t ≥ u₀, ∀ s ≥ u₀, F (t * s) ≤ k * F t * F s) := by
  rfl

@[simp, grind =]
theorem satisfiesDeltaPrimeCond_iff {F : ℝ → ℝ} :
    SatisfiesDeltaPrimeCond F ↔
      ∃ k > (0 : ℝ), ∃ u₀ > (0 : ℝ), ∀ t ≥ u₀, ∀ s ≥ u₀, F (t * s) ≤ k * F t * F s := by
  rfl

/-- `Δ'` implies `Δ_2` for functions nondecreasing on `[0, ∞)` with `F s > 0` for large `s`
(Krasnosel'skii–Rutickii Lemma 5.1, Section 7.5). -/
theorem SatisfiesDeltaPrimeCond.satisfiesDelta2Cond {F : ℝ → ℝ}
    (hmono : MonotoneOn F (Set.Ici 0)) (hpos : ∀ᶠ s in atTop, 0 < F s)
    (hDp : SatisfiesDeltaPrimeCond F) : SatisfiesDelta2Cond F := by
  obtain ⟨k, hk, u₀, hu₀, hle⟩ := satisfiesDeltaPrimeCond_iff.mp hDp
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.mp hpos
  let s := max (max u₀ 2) s₁
  have hs_u0 : u₀ ≤ s := (le_max_left u₀ 2).trans (le_max_left _ _)
  have hs_2 : 2 ≤ s := (le_max_right u₀ 2).trans (le_max_left _ _)
  have hFs : 0 < F s := hs₁ s (le_max_right _ _)
  refine satisfiesDelta2Cond_iff.mpr ⟨k * F s, mul_pos hk hFs, u₀, hu₀, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := hu₀.le.trans ht
  calc F (2 * t) ≤ F (t * s) :=
        hmono (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by positivity)) (by nlinarith)
    _ ≤ k * F t * F s := hle t ht s hs_u0
    _ = k * F s * F t := by ring

/-- `SatisfiesDeltaPrimeCond` is preserved under `OrliczEquiv` for nonnegative functions. -/
theorem SatisfiesDeltaPrimeCond.of_orliczEquiv {F G : ℝ → ℝ}
    (hnnF : ∀ t ≥ 0, 0 ≤ F t) (hnnG : ∀ t ≥ 0, 0 ≤ G t)
    (heq : OrliczEquiv F G) (hDp : SatisfiesDeltaPrimeCond F) :
    SatisfiesDeltaPrimeCond G := by
  obtain ⟨k, hk, u₀, hu₀, hle⟩ := satisfiesDeltaPrimeCond_iff.mp hDp
  obtain ⟨t₁, ht₁, K₁, hK₁, hFG⟩ := heq.1
  obtain ⟨t₂, ht₂, K₂, hK₂, hGF⟩ := heq.2
  let U := max (max u₀ 1) (max t₁ t₂)
  have hU1 : 1 ≤ U := (le_max_right u₀ 1).trans (le_max_left _ _)
  have hU0 : 0 < U := zero_lt_one.trans_le hU1
  refine satisfiesDeltaPrimeCond_iff.mpr
    ⟨K₁ * k * K₂ ^ 2, by positivity, U, hU0, fun t ht s hs ↦ ?_⟩
  have ht0 : 0 ≤ t := hU0.le.trans ht
  have hs0 : 0 ≤ s := hU0.le.trans hs
  have ht_u0 : u₀ ≤ t := ((le_max_left u₀ 1).trans (le_max_left _ _)).trans ht
  have hs_u0 : u₀ ≤ s := ((le_max_left u₀ 1).trans (le_max_left _ _)).trans hs
  have hts_t1 : t₁ ≤ t * s := by
    have ht1 : t₁ ≤ t := ((le_max_left t₁ t₂).trans (le_max_right _ _)).trans ht
    have hs1 : 1 ≤ s := hU1.trans hs
    nlinarith
  have ht_t2 : t₂ ≤ t := ((le_max_right t₁ t₂).trans (le_max_right _ _)).trans ht
  have hs_t2 : t₂ ≤ s := ((le_max_right t₁ t₂).trans (le_max_right _ _)).trans hs
  calc G (t * s) ≤ K₁ * F (t * s) := hFG (t * s) hts_t1
    _ ≤ K₁ * (k * F t * F s) := mul_le_mul_of_nonneg_left (hle t ht_u0 s hs_u0) (by linarith)
    _ ≤ K₁ * (k * (K₂ * G t) * (K₂ * G s)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        have h1 := hGF t ht_t2
        have h2 := hGF s hs_t2
        have h3 : 0 ≤ K₂ * G t := mul_nonneg (by linarith) (hnnG t ht0)
        have h4 : 0 ≤ F s := hnnF s hs0
        nlinarith [mul_le_mul h1 h2 h4 h3]
    _ = (K₁ * k * K₂ ^ 2) * G t * G s := by ring

/-- `SatisfiesDeltaPrimeCond` is preserved under `OrliczEquivC` for monotone eventually positive
functions on `[0, ∞)`. -/
theorem SatisfiesDeltaPrimeCond.of_orliczEquivC {F G : ℝ → ℝ}
    (hmonoF : MonotoneOn F (Set.Ici 0)) (hnnF : ∀ t ≥ 0, 0 ≤ F t)
    (hposF : ∀ᶠ t in atTop, 0 < F t)
    (heq : OrliczEquivC F G) (hDp : SatisfiesDeltaPrimeCond F) :
    SatisfiesDeltaPrimeCond G := by
  obtain ⟨k, hk, u₀, hu₀, hle⟩ := satisfiesDeltaPrimeCond_iff.mp hDp
  obtain ⟨K₁, hK₁, t₁, ht₁, hFG⟩ := heq.1
  obtain ⟨K₂, hK₂, t₂, ht₂, hGF⟩ := heq.2
  have hΔ2 : SatisfiesDelta2Cond F := hDp.satisfiesDelta2Cond hmonoF hposF
  obtain ⟨C₁, hC₁, r₁, hr₁, hmul₁⟩ :=
    hΔ2.exists_mul_le hmonoF (by positivity : 0 < K₂ * K₁)
  obtain ⟨C₂, hC₂, r₂, hr₂, hmul₂⟩ :=
    hΔ2.exists_mul_le hmonoF (by positivity : 0 < K₁)
  let U := max (max (max t₂ 1) (u₀ / K₂)) (max (max (K₁ * t₁) (K₁ * r₁)) (max (K₁ * r₂) u₀))
  have hU1 : 1 ≤ U :=
    (le_max_right t₂ 1).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hU0 : 0 < U := zero_lt_one.trans_le hU1
  refine satisfiesDeltaPrimeCond_iff.mpr ⟨k * C₁ * C₂, by positivity, U, hU0, fun t ht s hs ↦ ?_⟩
  have ht_t2 : t₂ ≤ t * s := by
    have h1 : t₂ ≤ t :=
      ((le_max_left t₂ 1).trans ((le_max_left _ _).trans (le_max_left _ _))).trans ht
    have h2 : 1 ≤ s := hU1.trans hs
    nlinarith
  have ht_u0 : u₀ ≤ K₂ * t := by
    have h1 : u₀ / K₂ ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans ht
    exact (div_le_iff₀ hK₂).mp h1 |> fun h ↦ by linarith
  have hs_u0 : u₀ ≤ s :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hs
  have ht_k1t1 : t₁ ≤ t / K₁ := (le_div_iff₀ hK₁).mpr (by
    rw [mul_comm]
    exact ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans ht)
  have hs_k1t1 : t₁ ≤ s / K₁ := (le_div_iff₀ hK₁).mpr (by
    rw [mul_comm]
    exact ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hs)
  have ht_r1 : r₁ ≤ t / K₁ := (le_div_iff₀ hK₁).mpr (by
    rw [mul_comm]
    exact ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans ht)
  have hs_r2 : r₂ ≤ s / K₁ := (le_div_iff₀ hK₁).mpr (by
    rw [mul_comm]
    exact ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hs)
  have hFt : F (K₂ * t) ≤ C₁ * G t := calc
    F (K₂ * t) = F (K₂ * K₁ * (t / K₁)) := by congr 1; field_simp [hK₁.ne']
    _ ≤ C₁ * F (t / K₁) := hmul₁ (t / K₁) ht_r1
    _ ≤ C₁ * G (K₁ * (t / K₁)) := mul_le_mul_of_nonneg_left (hFG (t / K₁) ht_k1t1) hC₁.le
    _ = C₁ * G t := by rw [mul_div_cancel₀ _ hK₁.ne']
  have hFs : F s ≤ C₂ * G s := calc
    F s = F (K₁ * (s / K₁)) := by rw [mul_div_cancel₀ _ hK₁.ne']
    _ ≤ C₂ * F (s / K₁) := hmul₂ (s / K₁) hs_r2
    _ ≤ C₂ * G (K₁ * (s / K₁)) := mul_le_mul_of_nonneg_left (hFG (s / K₁) hs_k1t1) hC₂.le
    _ = C₂ * G s := by rw [mul_div_cancel₀ _ hK₁.ne']
  have hG_nn_t : 0 ≤ C₁ * G t := (hnnF (K₂ * t) (mul_nonneg hK₂.le (hU0.le.trans ht))).trans hFt
  calc G (t * s) ≤ F (K₂ * (t * s)) := hGF (t * s) ht_t2
    _ = F ((K₂ * t) * s) := by ring_nf
    _ ≤ k * F (K₂ * t) * F s := hle (K₂ * t) ht_u0 s hs_u0
    _ ≤ k * (C₁ * G t) * (C₂ * G s) := by
        have h1 := mul_le_mul hFt hFs (hnnF s (hu₀.le.trans hs_u0)) hG_nn_t
        nlinarith
    _ = (k * C₁ * C₂) * G t * G s := by ring

/-- `SatisfiesDeltaPrimeCond` is preserved under `IsPrincipalPart`. -/
theorem SatisfiesDeltaPrimeCond.of_isPrincipalPart {Q F : ℝ → ℝ} (hp : IsPrincipalPart Q F)
    (hDp : SatisfiesDeltaPrimeCond Q) : SatisfiesDeltaPrimeCond F := by
  obtain ⟨t₁, ht₁, heq⟩ := hp
  obtain ⟨k, hk, u₀, hu₀, hle⟩ := satisfiesDeltaPrimeCond_iff.mp hDp
  let U := max (max u₀ t₁) 1
  have hU1 : 1 ≤ U := le_max_right _ _
  refine satisfiesDeltaPrimeCond_iff.mpr ⟨k, hk, U, zero_lt_one.trans_le hU1, fun t ht s hs ↦ ?_⟩
  have ht_u0 : u₀ ≤ t := ((le_max_left u₀ t₁).trans (le_max_left _ _)).trans ht
  have hs_u0 : u₀ ≤ s := ((le_max_left u₀ t₁).trans (le_max_left _ _)).trans hs
  have ht_t1 : t₁ ≤ t := ((le_max_right u₀ t₁).trans (le_max_left _ _)).trans ht
  have hs_t1 : t₁ ≤ s := ((le_max_right u₀ t₁).trans (le_max_left _ _)).trans hs
  have hts_t1 : t₁ ≤ t * s := by nlinarith [hU1.trans hs]
  rw [← heq (t * s) hts_t1, ← heq t ht_t1, ← heq s hs_t1]
  exact hle t ht_u0 s hs_u0

end DeltaPrime

end
end Papers.arxiv_2301_11594
