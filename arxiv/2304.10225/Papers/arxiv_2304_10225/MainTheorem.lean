module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyeong-Ohk Bae, Seung Yeon Cho, Jane Yoo,
   Seok-Bae Yun, "Mathematical modeling of trend cycle: Fad, Fashion and Classic",
   arXiv:2304.10225 (v1), https://arxiv.org/abs/2304.10225. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_10225.Lemmas
public import Papers.arxiv_2304_10225.PhaseBenchmark

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Main Asymptotic Decay, Finite-Time Extinction, and Landing-Slope Theorem (Theorem 3.6)

This module formalizes Theorem 3.6 from Section 3 of Hyeong-Ohk Bae,
Seung Yeon Cho, Jane Yoo, and Seok-Bae Yun, *"Mathematical modeling of trend cycle: Fad, Fashion
and Classic"* (`arXiv:2304.10225v1`), establishing the three long-time decay and extinction
regimes of the normalized trend-cycle system ($\delta = 0$, $\ell_\alpha = \ell_\beta = 0$,
$S(0), I(0), R(0) > 0$, $S(0) + I(0) + R(0) = 1$, $m_1 S(0) > 2 m_3$):

1. **Classic ($p > 0$)**: algebraic two-sided decay bounds on $[t_*, \infty)$ with infinite
   extinction horizon $T_* = \top$.
2. **Fashion ($p = 0$)**: strict post-peak monotonicity $I'(t) < 0$ and $S'(t) < 0$ for all
   $t > t_*$, infinite extinction horizon $T_* = \top$, and two-sided exponential decay bounds.
3. **Fad and Fast fashion ($p < 0$)**: finite-time extinction $T_* < \top$ with explicit upper
   bound, two-sided algebraic extinction bounds on $[\tau, T_*)$, and full-system left-hand
   derivative limits as $t \to T_*^-$ (soft landing $\lim_{t \to T_*^-} I'(t) = 0$ for
   $-1 < p < 0$, critical hard landing $\lim_{t \to T_*^-} I'(t) = -C_*$ for $p = -1$, and
   sub-critical hard landing $\lim_{t \to T_*^-} I'(t) = -\infty$ for $p < -1$).

## Main declarations

- `Papers.arxiv_2304_10225.theorem_3_6_classic`: Theorem 3.6(1) for the Classic regime ($p > 0$).
- `Papers.arxiv_2304_10225.theorem_3_6_fashion`: Theorem 3.6(2) for the Fashion regime ($p = 0$).
- `Papers.arxiv_2304_10225.theorem_3_6_fashion_of_gt_transitionTime`: quantitative upper and
  lower exponential bounds in the Fashion regime ($p = 0$) for any $t_2 > t_*$.
- `Papers.arxiv_2304_10225.theorem_3_6_fad`: Theorem 3.6(3) for the Fad and Fast-fashion
  regimes ($p < 0$), including finite-time extinction and full-system landing-slope asymptotics.
- `Papers.arxiv_2304_10225.theorem_3_6`: combined statement of Theorem 3.6 across all three regimes.
- `Papers.arxiv_2304_10225.counterexample_theorem_3_6_classic_printed_exponent` and
  `Papers.arxiv_2304_10225.counterexample_theorem_3_6_fashion_printed_epsilon_sign`: ODE
  counterexamples documenting two typographical slips in the published statement of Theorem 3.6.

## Source correspondence

- Source file: `fashion_modelling_mono_-_20230201.tex`
  (`arXiv:2304.10225v1`), Section 3:
  - Theorem 3.6(1): `theorem_3_6_classic`.
  - Theorem 3.6(2): `theorem_3_6_fashion`,
    `theorem_3_6_fashion_of_gt_transitionTime`.
  - Theorem 3.6(3): `theorem_3_6_fad`.
  - Combined Theorem 3.6: `theorem_3_6`.

## Formalization Notes

Two typographical discrepancies in the statement of Theorem 3.6 of
`arXiv:2304.10225v1` are repaired and proved false as printed on every genuine solution:

1. **Classic ($p > 0$) base exponent**: the display in Theorem 3.6(1) writes $a_*^{-1/p}$ and
   $(a_* - c)$ inside the denominator instead of $a_*^{-p}$ and $(a_*^{-p} - c)$ (which appear
   correctly in the proof of Theorem 3.6(1) right below). For $p = 2$, evaluating at $t = t_*$
   yields $a_*^{1/4} > a_* = I(t_*)$ (`counterexample_theorem_3_6_classic_printed_exponent`).
2. **Fashion ($p = 0$) sign of $\varepsilon$**: Theorem 3.6(2) defines
   $\varepsilon = \alpha(I(t_2)) S(t_2) - C_*$ alongside $a_2 e^{-\varepsilon(t - t_2)}$, whereas
   the proof shows $\alpha(I(t_2)) S(t_2) - C_* < 0$ and
   $I'(t) < -(\alpha(I(t_2)) S(t_2) - C_*) I(t)$ with the opposite sign convention. Thus
   $\varepsilon_{\mathrm{printed}} < 0$ and the printed upper bound diverges to $+\infty$
   (`counterexample_theorem_3_6_fashion_printed_epsilon_sign`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2304_10225

open Filter Set
open scoped Topology

/-! ### Private Calculus and Post-Transition Monotonicity Helpers -/

private lemma le_of_hasDerivAt_le_mul {f df : ℝ → ℝ} {a b k : ℝ}
    (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hd : ∀ t ∈ Set.Ioo a b, HasDerivAt f (df t) t)
    (hbound : ∀ t ∈ Set.Ioo a b, df t ≤ k * f t) :
    ∀ t ∈ Set.Icc a b, f t ≤ f a * Real.exp (k * (t - a)) := by
  intro t ht
  rcases eq_or_lt_of_le hab with rfl | _
  · have hta : t = a := le_antisymm ht.2 ht.1
    simp [hta]
  let g : ℝ → ℝ := fun s ↦ f s * Real.exp (-k * (s - a))
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    hf_cont.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  have hg_deriv : ∀ s ∈ Set.Ioo a b,
      HasDerivAt g ((df s - k * f s) * Real.exp (-k * (s - a))) s := by
    intro s hs
    have hlin : HasDerivAt (fun u : ℝ ↦ -k * (u - a)) (-k) s := by
      simpa using ((hasDerivAt_id s).sub_const a).const_mul (-k)
    convert (hd s hs).mul hlin.exp using 1
    ring
  have hg_anti : AntitoneOn g (Set.Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hg_cont ?_ ?_
    · rw [interior_Icc]
      exact fun s hs ↦ (hg_deriv s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hg_deriv s hs).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hbound s hs)) (Real.exp_pos _).le
  have hle : g t ≤ g a := hg_anti ⟨le_rfl, hab⟩ ht ht.1
  dsimp [g] at hle
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at hle
  have hexp : f t * Real.exp (-k * (t - a)) * Real.exp (k * (t - a)) ≤
      f a * Real.exp (k * (t - a)) :=
    mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  rwa [mul_assoc, ← Real.exp_add, show -k * (t - a) + k * (t - a) = 0 by ring,
    Real.exp_zero, mul_one] at hexp

private lemma ge_of_hasDerivAt_ge_mul {f df : ℝ → ℝ} {a b k : ℝ}
    (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hd : ∀ t ∈ Set.Ioo a b, HasDerivAt f (df t) t)
    (hbound : ∀ t ∈ Set.Ioo a b, k * f t ≤ df t) :
    ∀ t ∈ Set.Icc a b, f a * Real.exp (k * (t - a)) ≤ f t := by
  have hneg : ∀ t ∈ Set.Icc a b, -f t ≤ -f a * Real.exp (k * (t - a)) := by
    refine le_of_hasDerivAt_le_mul hab hf_cont.neg (fun t ht ↦ (hd t ht).neg) ?_
    intro t hs
    linarith [hbound t hs]
  intro t ht
  linarith [hneg t ht]

private lemma one_div_rpow_eq_rpow_neg {u q : ℝ} (hu : 0 < u) :
    1 / u ^ q = u ^ (-q) := by
  rw [Real.rpow_neg hu.le, one_div]

private lemma continuousOn_Ici_zero_of_ext_top {m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ}
    {S I R : ℝ → ℝ} (h : IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R)
    (hext : extinctionTimeEReal I = ⊤) :
    ContinuousOn S (Set.Ici 0) ∧ ContinuousOn I (Set.Ici 0) := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht0
    · exact h.continuousWithinAt_zero.1
    · exact (h.hasDerivAt_S ht0
        (by rw [hext]; exact EReal.coe_lt_top t)).continuousAt.continuousWithinAt
  · rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht0
    · exact h.continuousWithinAt_zero.2.1
    · exact (h.hasDerivAt_I ht0
        (by rw [hext]; exact EReal.coe_lt_top t)).continuousAt.continuousWithinAt

private lemma fashion_postTransition_deriv_neg {m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ}
    {S I R : ℝ → ℝ} (h : IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R)
    (hδ : δ = 0) (hℓα : ℓα = 0) (hℓβ : ℓβ = 0)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃) (hm₄ : 0 < m₄)
    (hS0 : 0 < S 0) (hI0 : 0 < I 0) (hR0 : 0 < R 0) (hinit : S 0 + I 0 + R 0 = 1)
    (hcond : 2 * m₃ < m₁ * S 0) (hp : p = 0) :
    let ts := transitionTime I (extinctionTimeEReal I)
    ∀ t : ℝ, ts < t → deriv I t < 0 ∧ deriv S t < 0 := by
  have hext_top : extinctionTimeEReal I = ⊤ :=
    h.extinctionTimeEReal_eq_top_of_nonneg (by linarith) hδ hm₁ hm₃ hS0 hI0 hR0.le hinit
  obtain ⟨ts, hts_pos, _, hts_ereal, hts_def, _, _, hdI_ts, _, hbal⟩ :=
    h.exists_finite_transitionTime hδ hℓα hℓβ hm₁ hm₂ hm₃ hm₄ hS0 hI0 hR0.le hinit hcond
  have hpos_all : ∀ t : ℝ, 0 ≤ t →
      0 < S t ∧ S t < 1 ∧ 0 < I t ∧ I t < 1 ∧ 0 < R t ∧ R t < 1 := by
    intro t ht
    refine h.positivity_of_init_pos hδ hm₁ hm₃ hS0 hI0 hR0 hinit ?_
    rw [hext_top, horizonSet_top]
    exact ht
  obtain ⟨hS_cont_Ici, hI_cont_Ici⟩ := continuousOn_Ici_zero_of_ext_top h hext_top
  let CStar : ℝ := transitionConst m₃ m₄ 0 0 (I ts)
  have hCStar_eq : CStar = preRejectionRate m₃ m₄ 0 (I ts) := transitionConst_zero_p m₃ m₄ 0 (I ts)
  have hS_deriv_all : ∀ t : ℝ, 0 < t →
      HasDerivAt S (-adoptionRate m₁ m₂ 0 (I t) * I t * S t) t ∧ deriv S t < 0 := by
    intro t ht
    have hd := h.hasDerivAt_S ht (by rw [hext_top]; exact EReal.coe_lt_top t)
    rw [rescaledSDrift_apply, hδ, hℓα, zero_mul, add_zero] at hd
    obtain ⟨hSt, _, hIt, _, _, _⟩ := hpos_all t ht.le
    have hneg : -adoptionRate m₁ m₂ 0 (I t) * I t * S t < 0 := by
      have hpos : 0 < adoptionRate m₁ m₂ 0 (I t) * I t * S t :=
        mul_pos (mul_pos (adoptionRate_pos hm₁) hIt) hSt
      linarith
    exact ⟨hd, by rw [hd.deriv]; exact hneg⟩
  have hS_anti : StrictAntiOn S (Set.Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) hS_cont_Ici ?_
    rw [interior_Ici]
    exact fun t ht ↦ (hS_deriv_all t ht).2
  let ϕ : ℝ → ℝ := fun t ↦ adoptionRate m₁ m₂ 0 (I t) * S t - CStar
  have hI_deriv_post : ∀ t : ℝ, ts < t → HasDerivAt I (ϕ t * I t) t := by
    intro t ht
    obtain ⟨_, _, hIt, _, _, _⟩ := hpos_all t (hts_pos.trans ht).le
    have hd := h.hasDerivAt_I_postTransition hts_ereal ht
      (by rw [hext_top]; exact EReal.coe_lt_top t) hIt
    rw [hℓα, hℓβ, hp, zero_add, Real.rpow_one] at hd
    convert hd using 1
    dsimp [ϕ, CStar]
    ring
  have hϕ_ts : ϕ ts = 0 := by
    dsimp [ϕ]
    rw [hbal, hCStar_eq, sub_self]
  have hϕ_deriv_ts : HasDerivAt ϕ (adoptionRate m₁ m₂ 0 (I ts) * deriv S ts) ts := by
    have hdI : HasDerivAt I 0 ts := by
      rw [← hdI_ts]
      exact (h.hasDerivAt_I hts_pos
        (by rw [hext_top]; exact EReal.coe_lt_top ts)).differentiableAt.hasDerivAt
    have hdS : HasDerivAt S (deriv S ts) ts := by
      rw [(hS_deriv_all ts hts_pos).1.deriv]
      exact (hS_deriv_all ts hts_pos).1
    have hdα : HasDerivAt (fun t ↦ adoptionRate m₁ m₂ 0 (I t))
        (deriv (adoptionRate m₁ m₂ 0) (I ts) * 0) ts :=
      ((hasDerivAt_adoptionRate m₁ m₂ 0 (I ts)).differentiableAt.hasDerivAt).comp ts hdI
    convert (hdα.mul hdS).sub_const CStar using 1
    ring
  have hϕ_deriv_neg : adoptionRate m₁ m₂ 0 (I ts) * deriv S ts < 0 :=
    mul_neg_of_pos_of_neg (adoptionRate_pos hm₁) (hS_deriv_all ts hts_pos).2
  have hev_pos : ∀ᶠ δs in 𝓝[>] (0 : ℝ), δs⁻¹ • (ϕ (ts + δs) - ϕ ts) < 0 :=
    nhdsWithin_mono _ (fun (_ : ℝ) (hx : _ ∈ Set.Ioi (0 : ℝ)) ↦ hx.ne')
      (hϕ_deriv_ts.tendsto_slope_zero.eventually (Iio_mem_nhds hϕ_deriv_neg))
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev_pos
  have hϕ_right_neg : ∀ s ∈ Set.Ioo ts (ts + δ₀), ϕ s < 0 := by
    intro s hs
    have hmem : s - ts ∈ Metric.ball (0 : ℝ) δ₀ ∩ Set.Ioi (0 : ℝ) := by
      refine ⟨?_, sub_pos.mpr hs.1⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hs.1)]
      linarith [hs.2]
    have hsl : (s - ts)⁻¹ • (ϕ (ts + (s - ts)) - ϕ ts) < 0 := hδ₀_sub hmem
    rw [smul_eq_mul, inv_mul_lt_iff₀ (sub_pos.mpr hs.1), mul_zero,
      add_sub_cancel, hϕ_ts, sub_zero] at hsl
    exact hsl
  have hϕ_neg_all : ∀ u : ℝ, ts < u → ϕ u < 0 := by
    intro u hu
    by_contra hge
    push Not at hge
    let s₀ : ℝ := ts + min (δ₀ / 2) ((u - ts) / 2)
    have hts_lt_s₀ : ts < s₀ := by
      have hmin : 0 < min (δ₀ / 2) ((u - ts) / 2) :=
        lt_min (half_pos hδ₀_pos) (half_pos (sub_pos.mpr hu))
      dsimp [s₀]
      linarith
    have hs₀_lt_δ₀ : s₀ < ts + δ₀ := by
      have hmin : min (δ₀ / 2) ((u - ts) / 2) < δ₀ :=
        lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)
      dsimp [s₀]
      linarith
    have hs₀_lt_u : s₀ < u := by
      have hmin : min (δ₀ / 2) ((u - ts) / 2) < u - ts :=
        lt_of_le_of_lt (min_le_right _ _) (half_lt_self (sub_pos.mpr hu))
      dsimp [s₀]
      linarith
    have hϕ_s₀ : ϕ s₀ < 0 := hϕ_right_neg s₀ ⟨hts_lt_s₀, hs₀_lt_δ₀⟩
    have hϕ_cont : ContinuousOn ϕ (Set.Icc 0 u) :=
      (((continuous_adoptionRate m₁ m₂ 0).comp_continuousOn
        (hI_cont_Ici.mono Set.Icc_subset_Ici_self)).mul
          (hS_cont_Ici.mono Set.Icc_subset_Ici_self)).sub continuousOn_const
    let B : Set ℝ := Set.Icc s₀ u ∩ ϕ ⁻¹' Set.Ici 0
    have hB_ne : B.Nonempty := ⟨u, ⟨hs₀_lt_u.le, le_rfl⟩, hge⟩
    have hB_closed : IsClosed B :=
      (hϕ_cont.mono
        (Set.Icc_subset_Icc_left (hts_pos.trans hts_lt_s₀).le)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici
    have hB_bdd : BddBelow B := ⟨s₀, fun _ hv ↦ hv.1.1⟩
    let u₁ : ℝ := sInf B
    have hu₁_mem : u₁ ∈ B := hB_closed.csInf_mem hB_ne hB_bdd
    have hs₀_lt_u₁ : s₀ < u₁ := by
      refine lt_of_le_of_ne hu₁_mem.1.1 ?_
      intro hu₁_eq
      rw [← hu₁_eq] at hu₁_mem
      exact hϕ_s₀.not_ge hu₁_mem.2
    have hts_lt_u₁ : ts < u₁ := hts_lt_s₀.trans hs₀_lt_u₁
    have hϕ_lt_on : ∀ s ∈ Set.Ioo ts u₁, ϕ s < 0 := by
      intro s hs
      rcases lt_trichotomy s s₀ with hlt | rfl | hgt
      · exact hϕ_right_neg s ⟨hs.1, hlt.trans hs₀_lt_δ₀⟩
      · exact hϕ_s₀
      · by_contra hs_ge
        push Not at hs_ge
        exact hs.2.not_ge (csInf_le hB_bdd ⟨⟨hgt.le, hs.2.le.trans hu₁_mem.1.2⟩, hs_ge⟩)
    have hI_anti : StrictAntiOn I (Set.Icc ts u₁) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc ts u₁)
        (hI_cont_Ici.mono (Set.Icc_subset_Ici_self.trans
          (Set.Ici_subset_Ici.mpr hts_pos.le))) ?_
      rw [interior_Icc]
      intro s hs
      rw [(hI_deriv_post s hs.1).deriv]
      obtain ⟨_, _, hIs, _, _, _⟩ := hpos_all s (hts_pos.trans hs.1).le
      exact mul_neg_of_neg_of_pos (hϕ_lt_on s hs) hIs
    have hIu₁_lt : I u₁ < I ts :=
      hI_anti ⟨le_rfl, hts_lt_u₁.le⟩ ⟨hts_lt_u₁.le, le_rfl⟩ hts_lt_u₁
    have hSu₁_lt : S u₁ < S ts :=
      hS_anti hts_pos.le (hts_pos.trans hts_lt_u₁).le hts_lt_u₁
    obtain ⟨hSu₁_pos, _, _, _, _, _⟩ := hpos_all u₁ (hts_pos.trans hts_lt_u₁).le
    have hα_lt : adoptionRate m₁ m₂ 0 (I u₁) < adoptionRate m₁ m₂ 0 (I ts) :=
      strictMono_adoptionRate hm₁ hm₂ hIu₁_lt
    have hmul_lt : adoptionRate m₁ m₂ 0 (I u₁) * S u₁ < adoptionRate m₁ m₂ 0 (I ts) * S ts :=
      mul_lt_mul'' hα_lt hSu₁_lt (adoptionRate_nonneg hm₁.le) hSu₁_pos.le
    have hϕ_u₁_neg : ϕ u₁ < 0 := by
      dsimp [ϕ]
      linarith [hϕ_ts]
    exact hϕ_u₁_neg.not_ge hu₁_mem.2
  intro ts' t ht
  dsimp only [ts'] at ht
  rw [hts_def] at ht
  obtain ⟨_, _, hIt, _, _, _⟩ := hpos_all t (hts_pos.trans ht).le
  refine ⟨?_, (hS_deriv_all t (hts_pos.trans ht)).2⟩
  rw [(hI_deriv_post t ht).deriv]
  exact mul_neg_of_neg_of_pos (hϕ_neg_all t ht) hIt

private lemma fad_tendsto_I_nhdsLT {m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ}
    {S I R : ℝ → ℝ} (h : IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R)
    (hδ : δ = 0) (hm₁ : 0 < m₁) (hm₃ : 0 < m₃)
    (hS0 : 0 < S 0) (hI0 : 0 < I 0) (hR0 : 0 < R 0) (hinit : S 0 + I 0 + R 0 = 1)
    (hext_lt_top : extinctionTimeEReal I < ⊤) :
    let T := extinctionTime I
    Tendsto I (𝓝[<] T) (𝓝[>] 0) ∧
      Tendsto (fun t ↦ adoptionRate m₁ m₂ 0 (I t) * I t * S t) (𝓝[<] T) (𝓝 0) := by
  let T : ℝ := extinctionTime I
  have hext : extinctionTimeEReal I = (T : EReal) := (coe_extinctionTime_of_lt_top hext_lt_top).symm
  have hT_pos : 0 < T := by
    apply EReal.coe_pos.mp
    rw [← hext]
    exact pos_extinctionTimeEReal_of_continuousWithinAt h.continuousWithinAt_zero.2.1 hI0.ne'
  obtain ⟨_, hcI, _, hIT⟩ := h.terminal_extinction T hT_pos hext
  have hpos_all : ∀ t ∈ Set.Ioo 0 T,
      0 < S t ∧ S t < 1 ∧ 0 < I t ∧ I t < 1 ∧ 0 < R t ∧ R t < 1 := by
    intro t ht
    refine h.positivity_of_init_pos hδ hm₁ hm₃ hS0 hI0 hR0 hinit ⟨ht.1.le, ?_⟩
    rw [hext]
    exact EReal.coe_lt_coe_iff.mpr ht.2
  have hIoo_mem : Set.Ioo 0 T ∈ 𝓝[<] T := Ioo_mem_nhdsLT hT_pos
  have hI_tendsto_zero : Tendsto I (𝓝[<] T) (𝓝 0) := by
    have hcont_at : ContinuousWithinAt I (Set.Icc 0 T) T := hcI T ⟨hT_pos.le, le_rfl⟩
    have hle : 𝓝[<] T ≤ 𝓝[Set.Icc 0 T] T :=
      nhdsWithin_le_iff.mpr (Filter.mem_of_superset hIoo_mem Set.Ioo_subset_Icc_self)
    rw [← hIT]
    exact hcont_at.tendsto.mono_left hle
  have hI_tendsto_gt : Tendsto I (𝓝[<] T) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hI_tendsto_zero, Filter.mem_of_superset hIoo_mem fun t ht ↦ (hpos_all t ht).2.2.1⟩
  have hm₁I_tendsto : Tendsto (fun t ↦ m₁ * I t) (𝓝[<] T) (𝓝 0) := by
    simpa using hI_tendsto_zero.const_mul m₁
  have hA_tendsto : Tendsto (fun t ↦ adoptionRate m₁ m₂ 0 (I t) * I t * S t) (𝓝[<] T) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm₁I_tendsto ?_ ?_
    · filter_upwards [hIoo_mem] with t ht
      obtain ⟨hSt, _, hIt, _, _, _⟩ := hpos_all t ht
      exact mul_nonneg (mul_nonneg (adoptionRate_nonneg hm₁.le) hIt.le) hSt.le
    · filter_upwards [hIoo_mem] with t ht
      obtain ⟨hSt, hSt_lt, hIt, _, _, _⟩ := hpos_all t ht
      have h1 : adoptionRate m₁ m₂ 0 (I t) * I t * S t ≤ m₁ * I t * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (adoptionRate_le hm₁.le) hIt.le)
          hSt_lt.le hSt.le (mul_nonneg hm₁.le hIt.le)
      linarith
  exact ⟨hI_tendsto_gt, hA_tendsto⟩

/-! ### Theorem 3.6(1): Classic Regime ($p > 0$) -/

/-- **Theorem 3.6(1) (`\label{main theorem1}`, Classic $p > 0$)**: under $\delta = 0$,
$\ell_\alpha = \ell_\beta = 0$, $S(0), I(0), R(0) > 0$, $S(0) + I(0) + R(0) = 1$,
$m_1 S(0) > 2 m_3$, and $p > 0$, we have $T_* = \top$, $0 < t_* < \top$, $0 < a_* = I(t_*) < 1$,
$c = C_* / m_1 < a_*^{-p}$, and for every $t \ge t_*$ (with $b = p C_*$),
$$\frac{1}{\left(a_*^{-p} + b(t - t_*)\right)^{1/p}} \le I(t) \le
\frac{1}{\left(a_*^{-p} - (a_*^{-p} - c)\left(1 - e^{-p m_1 (t - t_*)}\right)\right)^{1/p}}.$$ -/
theorem theorem_3_6_classic {m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ}
    {S I R : ℝ → ℝ} (h : IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R)
    (hδ : δ = 0) (hℓα : ℓα = 0) (hℓβ : ℓβ = 0)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃) (hm₄ : 0 < m₄)
    (hS0 : 0 < S 0) (hI0 : 0 < I 0) (hR0 : 0 < R 0) (hinit : S 0 + I 0 + R 0 = 1)
    (hcond : 2 * m₃ < m₁ * S 0) (hp : IsClassicExponent p) :
    let ts := transitionTime I (extinctionTimeEReal I)
    let aStar := I ts
    let CStar := transitionConst m₃ m₄ 0 p aStar
    let b := p * CStar
    let c := CStar / m₁
    extinctionTimeEReal I = ⊤ ∧
    0 < ts ∧
    transitionTimeEReal I ⊤ = (ts : EReal) ∧
    0 < aStar ∧
    aStar < 1 ∧
    0 < CStar ∧
    c < aStar ^ (-p) ∧
    ∀ t : ℝ, ts ≤ t →
      0 < aStar ^ (-p) + b * (t - ts) ∧
      0 < aStar ^ (-p) - (aStar ^ (-p) - c) * (1 - Real.exp (-p * m₁ * (t - ts))) ∧
      1 / (aStar ^ (-p) + b * (t - ts)) ^ (1 / p) ≤ I t ∧
      I t ≤ 1 /
        (aStar ^ (-p) - (aStar ^ (-p) - c) * (1 - Real.exp (-p * m₁ * (t - ts)))) ^ (1 / p) := by
  have hp_pos : 0 < p := isClassicExponent_iff.mp hp
  have hext_top : extinctionTimeEReal I = ⊤ :=
    h.extinctionTimeEReal_eq_top_of_nonneg hp_pos.le hδ hm₁ hm₃ hS0 hI0 hR0.le hinit
  obtain ⟨ts₀, hts₀_pos, _, hts₀_ereal, hts₀_def, _, _, _, _, _⟩ :=
    h.exists_finite_transitionTime hδ hℓα hℓβ hm₁ hm₂ hm₃ hm₄ hS0 hI0 hR0.le hinit hcond
  have hpos_all : ∀ t : ℝ, 0 ≤ t →
      0 < S t ∧ S t < 1 ∧ 0 < I t ∧ I t < 1 ∧ 0 < R t ∧ R t < 1 := by
    intro t ht
    refine h.positivity_of_init_pos hδ hm₁ hm₃ hS0 hI0 hR0 hinit ?_
    rw [hext_top, horizonSet_top]
    exact ht
  let ts : ℝ := transitionTime I (extinctionTimeEReal I)
  have hts_eq : ts = ts₀ := hts₀_def
  have hts_pos : 0 < ts := by rw [hts_eq]; exact hts₀_pos
  have hts_top : transitionTimeEReal I ⊤ = (ts : EReal) := by
    rw [← hext_top, hts₀_ereal, hts_eq]
  let aStar : ℝ := I ts
  obtain ⟨_, _, haStar_pos, haStar_lt, _, _⟩ := hpos_all ts hts_pos.le
  let CStar : ℝ := transitionConst m₃ m₄ 0 p aStar
  have hCStar_pos : 0 < CStar := transitionConst_pos hm₃ haStar_pos
  let b : ℝ := p * CStar
  let c : ℝ := CStar / m₁
  have hc_lt : c < aStar ^ (-p) := by
    have hS0_lt : S 0 < 1 := (hpos_all 0 le_rfl).2.1
    have hm3_lt_m1 : m₃ < m₁ := by nlinarith
    have hpre_lt : preRejectionRate m₃ m₄ 0 aStar < m₁ :=
      (preRejectionRate_lt hm₃).trans hm3_lt_m1
    have hC_lt : CStar < m₁ * aStar ^ (-p) :=
      mul_lt_mul_of_pos_right hpre_lt (Real.rpow_pos_of_pos haStar_pos (-p))
    exact (div_lt_iff₀' hm₁).mpr hC_lt
  refine ⟨hext_top, hts_pos, hts_top, haStar_pos, haStar_lt, hCStar_pos, hc_lt, fun t ht ↦ ?_⟩
  have hI_deriv : ∀ s ∈ Set.Icc ts t,
      HasDerivWithinAt I
        (adoptionRate m₁ m₂ 0 (I s) * I s * S s - CStar * (I s) ^ (p + 1)) (Set.Icc ts t) s := by
    intro s hs
    obtain ⟨_, _, hIs, _, _, _⟩ := hpos_all s (hts_pos.le.trans hs.1)
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · have hd := h.hasDerivAt_I hts_pos (by rw [hext_top]; exact EReal.coe_lt_top ts)
      rw [rescaledIDrift_apply, hℓα, hℓβ, hts₀_ereal, ← hts_eq, rejectionRate_coe_self] at hd
      have hmatch : preRejectionRate m₃ m₄ 0 aStar * aStar = CStar * aStar ^ (p + 1) := by
        dsimp [CStar, aStar]
        rw [transitionConst_mul_rpow_add_one haStar_pos]
      have hd' : HasDerivAt I
          (adoptionRate m₁ m₂ 0 aStar * aStar * S ts - CStar * aStar ^ (p + 1)) ts := by
        convert hd using 1
        dsimp [aStar]
        linarith
      exact hd'.hasDerivWithinAt
    · have hd := h.hasDerivAt_I_postTransition (by rw [hts₀_ereal, ← hts_eq]) hgt
        (by rw [hext_top]; exact EReal.coe_lt_top s) hIs
      rw [hℓα, hℓβ] at hd
      exact hd.hasDerivWithinAt
  have hbern := bernoulli_inequality_of_p_pos (a := m₁) (b := CStar) hp_pos hm₁.ne' ht
    (fun s hs ↦ (hpos_all s (hts_pos.le.trans hs.1)).2.2.1) hI_deriv
    (fun s hs ↦ by
      obtain ⟨hSs, hSs_lt, hIs, _, _, _⟩ := hpos_all s (hts_pos.le.trans hs.1)
      refine ⟨?_, ?_⟩
      · have hα : 0 ≤ adoptionRate m₁ m₂ 0 (I s) * I s * S s :=
          mul_nonneg (mul_nonneg (adoptionRate_nonneg hm₁.le) hIs.le) hSs.le
        linarith
      · have hα : adoptionRate m₁ m₂ 0 (I s) * I s * S s ≤ m₁ * I s * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (adoptionRate_le hm₁.le) hIs.le)
            hSs_lt.le hSs.le (mul_nonneg hm₁.le hIs.le)
        linarith)
    t ⟨ht, le_rfl⟩
  let E : ℝ := Real.exp (-p * m₁ * (t - ts))
  let L : ℝ := aStar ^ (-p) - (aStar ^ (-p) - c) * (1 - E)
  let U : ℝ := aStar ^ (-p) + b * (t - ts)
  have hE_pos : 0 < E := Real.exp_pos _
  have hts_le : ts ≤ t := ht
  have hE_le_one : E ≤ 1 := by
    have harg : -p * m₁ * (t - ts) ≤ 0 := by
      have hpm1 : 0 ≤ p * m₁ := mul_nonneg hp_pos.le hm₁.le
      have hdt : 0 ≤ t - ts := sub_nonneg.mpr hts_le
      nlinarith
    exact Real.exp_le_one_iff.mpr harg
  have hL_eq : L = aStar ^ (-p) * E + c * (1 - E) := by
    dsimp [L]
    ring
  have hL_pos : 0 < L := by
    rw [hL_eq]
    have h1 : 0 < aStar ^ (-p) * E := mul_pos (Real.rpow_pos_of_pos haStar_pos (-p)) hE_pos
    have h2 : 0 ≤ c * (1 - E) := mul_nonneg (div_nonneg hCStar_pos.le hm₁.le) (by linarith)
    linarith
  have hU_pos : 0 < U := by
    dsimp [U, b]
    have h1 : 0 < aStar ^ (-p) := Real.rpow_pos_of_pos haStar_pos (-p)
    have h2 : 0 ≤ p * CStar * (t - ts) := by positivity
    linarith
  have hL_le : L ≤ (I t) ^ (-p) := by
    rw [hL_eq]
    exact hbern.1
  have hU_ge : (I t) ^ (-p) ≤ U := by
    dsimp [U, b]
    linarith [hbern.2]
  have hIt_pos : 0 < I t := (hpos_all t (hts_pos.le.trans ht)).2.2.1
  have hexp_pos : 0 < 1 / p := div_pos zero_lt_one hp_pos
  have hrpow_inv : ((I t) ^ (-p)) ^ (1 / p) = 1 / I t := by
    rw [← Real.rpow_mul hIt_pos.le,
      show (-p) * (1 / p) = -1 by field_simp [hp_pos.ne'], Real.rpow_neg_one, one_div]
  have hL_rpow : L ^ (1 / p) ≤ 1 / I t := by
    rw [← hrpow_inv]
    exact Real.rpow_le_rpow hL_pos.le hL_le hexp_pos.le
  have hU_rpow : 1 / I t ≤ U ^ (1 / p) := by
    rw [← hrpow_inv]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hIt_pos.le (-p)) hU_ge hexp_pos.le
  refine ⟨hU_pos, hL_pos, ?_, ?_⟩
  · have h1 := one_div_le_one_div_of_le (div_pos zero_lt_one hIt_pos) hU_rpow
    rwa [one_div_one_div] at h1
  · have h1 := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hL_pos (1 / p)) hL_rpow
    rwa [one_div_one_div] at h1

/-! ### Theorem 3.6(2): Fashion Regime ($p = 0$) -/

/-- Quantitative two-sided exponential decay bounds in the Fashion regime ($p = 0$) for any choice
of $t_2 > t_*$ with $\varepsilon = C_* - \alpha(I(t_2)) S(t_2) > 0$. -/
theorem theorem_3_6_fashion_of_gt_transitionTime {m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ}
    {S I R : ℝ → ℝ} (h : IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R)
    (hδ : δ = 0) (hℓα : ℓα = 0) (hℓβ : ℓβ = 0)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃) (hm₄ : 0 < m₄)
    (hS0 : 0 < S 0) (hI0 : 0 < I 0) (hR0 : 0 < R 0) (hinit : S 0 + I 0 + R 0 = 1)
    (hcond : 2 * m₃ < m₁ * S 0) (hp : IsFashionExponent p)
    {t₂ : ℝ} (ht₂ : transitionTime I (extinctionTimeEReal I) < t₂) :
    let ts := transitionTime I (extinctionTimeEReal I)
    let aStar := I ts
    let CStar := transitionConst m₃ m₄ 0 0 aStar
    let a₂ := max aStar (I t₂)
    let eps := CStar - adoptionRate m₁ m₂ 0 (I t₂) * S t₂
    0 < eps ∧
    ∀ t : ℝ, ts ≤ t →
      aStar * Real.exp (-CStar * (t - ts)) ≤ I t ∧
      I t ≤ a₂ * Real.exp (-eps * (t - t₂)) := by
  have hp0 : p = 0 := isFashionExponent_iff.mp hp
  have hext_top : extinctionTimeEReal I = ⊤ :=
    h.extinctionTimeEReal_eq_top_of_nonneg (by linarith) hδ hm₁ hm₃ hS0 hI0 hR0.le hinit
  obtain ⟨ts₀, hts₀_pos, _, hts₀_ereal, hts₀_def, _, _, _, _, hbal⟩ :=
    h.exists_finite_transitionTime hδ hℓα hℓβ hm₁ hm₂ hm₃ hm₄ hS0 hI0 hR0.le hinit hcond
  have hderiv_neg :=
    fashion_postTransition_deriv_neg h hδ hℓα hℓβ hm₁ hm₂ hm₃ hm₄ hS0 hI0 hR0 hinit hcond hp0
  have hpos_all : ∀ t : ℝ, 0 ≤ t →
      0 < S t ∧ S t < 1 ∧ 0 < I t ∧ I t < 1 ∧ 0 < R t ∧ R t < 1 := by
    intro t ht
    refine h.positivity_of_init_pos hδ hm₁ hm₃ hS0 hI0 hR0 hinit ?_
    rw [hext_top, horizonSet_top]
    exact ht
  obtain ⟨hS_cont_Ici, hI_cont_Ici⟩ := continuousOn_Ici_zero_of_ext_top h hext_top
  let ts : ℝ := transitionTime I (extinctionTimeEReal I)
  have hts_eq : ts = ts₀ := hts₀_def
  have hts_pos : 0 < ts := by rw [hts_eq]; exact hts₀_pos
  have hI_anti : StrictAntiOn I (Set.Ici ts) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici ts)
      (hI_cont_Ici.mono (Set.Ici_subset_Ici.mpr hts_pos.le)) ?_
    rw [interior_Ici]
    exact fun t ht ↦ (hderiv_neg t ht).1
  have hS_anti : StrictAntiOn S (Set.Ici ts) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici ts)
      (hS_cont_Ici.mono (Set.Ici_subset_Ici.mpr hts_pos.le)) ?_
    rw [interior_Ici]
    exact fun t ht ↦ (hderiv_neg t ht).2
  let aStar : ℝ := I ts
  let CStar : ℝ := transitionConst m₃ m₄ 0 0 aStar
  have hCStar_eq : CStar = adoptionRate m₁ m₂ 0 aStar * S ts := by
    dsimp [CStar, aStar]
    rw [transitionConst_zero_p, hts_eq, hbal]
  let a₂ : ℝ := max aStar (I t₂)
  let eps : ℝ := CStar - adoptionRate m₁ m₂ 0 (I t₂) * S t₂
  have heps_pos : 0 < eps := by
    have hIt₂_lt : I t₂ < aStar := hI_anti le_rfl ht₂.le ht₂
    have hSt₂_lt : S t₂ < S ts := hS_anti le_rfl ht₂.le ht₂
    have hSt₂_pos : 0 < S t₂ := (hpos_all t₂ (hts_pos.trans ht₂).le).1
    have hα_lt : adoptionRate m₁ m₂ 0 (I t₂) < adoptionRate m₁ m₂ 0 aStar :=
      strictMono_adoptionRate hm₁ hm₂ hIt₂_lt
    have hmul_lt : adoptionRate m₁ m₂ 0 (I t₂) * S t₂ < adoptionRate m₁ m₂ 0 aStar * S ts :=
      mul_lt_mul'' hα_lt hSt₂_lt (adoptionRate_nonneg hm₁.le) hSt₂_pos.le
    dsimp [eps]
    linarith [hCStar_eq]
  refine ⟨heps_pos, fun t ht ↦ ⟨?_, ?_⟩⟩
  · refine ge_of_hasDerivAt_ge_mul
      (df := fun s ↦ adoptionRate m₁ m₂ 0 (I s) * I s * S s - CStar * I s)
      ht ((h.continuousOn_Icc (by rw [hext_top]; exact le_top)).2.1.mono
        (Set.Icc_subset_Icc_left hts_pos.le)) ?_ ?_ t ⟨ht, le_rfl⟩
    · intro s hs
      obtain ⟨_, _, hIs, _, _, _⟩ := hpos_all s (hts_pos.trans hs.1).le
      have hd := h.hasDerivAt_I_postTransition (by rw [hts₀_ereal, ← hts_eq]) hs.1
        (by rw [hext_top]; exact EReal.coe_lt_top s) hIs
      rw [hℓα, hℓβ, hp0, zero_add, Real.rpow_one] at hd
      exact hd
    · intro s hs
      obtain ⟨hSs, _, hIs, _, _, _⟩ := hpos_all s (hts_pos.trans hs.1).le
      have hα : 0 ≤ adoptionRate m₁ m₂ 0 (I s) * I s * S s :=
        mul_nonneg (mul_nonneg (adoptionRate_nonneg hm₁.le) hIs.le) hSs.le
      linarith
  · rcases le_or_gt t t₂ with hle | hgt
    · have hIt_le : I t ≤ aStar := hI_anti.antitoneOn le_rfl ht ht
      have ha₂_pos : 0 < a₂ :=
        lt_of_lt_of_le (hpos_all ts hts_pos.le).2.2.1 (le_max_left _ _)
      have hexp_ge : 1 ≤ Real.exp (-eps * (t - t₂)) :=
        Real.one_le_exp (by nlinarith)
      calc
        I t ≤ aStar := hIt_le
        _ ≤ a₂ := le_max_left _ _
        _ = a₂ * 1 := (mul_one _).symm
        _ ≤ a₂ * Real.exp (-eps * (t - t₂)) := mul_le_mul_of_nonneg_left hexp_ge ha₂_pos.le
    · have hbound_t₂ : I t ≤ I t₂ * Real.exp (-eps * (t - t₂)) := by
        refine le_of_hasDerivAt_le_mul
          (df := fun s ↦ adoptionRate m₁ m₂ 0 (I s) * I s * S s - CStar * I s)
          hgt.le ((h.continuousOn_Icc (by rw [hext_top]; exact le_top)).2.1.mono
            (Set.Icc_subset_Icc_left (hts_pos.trans ht₂).le)) ?_ ?_ t ⟨hgt.le, le_rfl⟩
        · intro s hs
          obtain ⟨_, _, hIs, _, _, _⟩ := hpos_all s (hts_pos.trans (ht₂.trans hs.1)).le
          have hd := h.hasDerivAt_I_postTransition (by rw [hts₀_ereal, ← hts_eq]) (ht₂.trans hs.1)
            (by rw [hext_top]; exact EReal.coe_lt_top s) hIs
          rw [hℓα, hℓβ, hp0, zero_add, Real.rpow_one] at hd
          exact hd
        · intro s hs
          obtain ⟨hSs, _, hIs, _, _, _⟩ := hpos_all s (hts_pos.trans (ht₂.trans hs.1)).le
          have hIs_le : I s ≤ I t₂ :=
            hI_anti.antitoneOn ht₂.le (ht₂.trans hs.1).le hs.1.le
          have hSs_le : S s ≤ S t₂ :=
            hS_anti.antitoneOn ht₂.le (ht₂.trans hs.1).le hs.1.le
          have hα_le : adoptionRate m₁ m₂ 0 (I s) ≤ adoptionRate m₁ m₂ 0 (I t₂) :=
            monotone_adoptionRate hm₁.le hm₂.le hIs_le
          have hmul_le : adoptionRate m₁ m₂ 0 (I s) * S s ≤ adoptionRate m₁ m₂ 0 (I t₂) * S t₂ :=
            mul_le_mul hα_le hSs_le hSs.le (adoptionRate_nonneg hm₁.le)
          have hcoef : adoptionRate m₁ m₂ 0 (I s) * S s - CStar ≤ -eps := by
            dsimp [eps]
            linarith
          have hmul := mul_le_mul_of_nonneg_right hcoef hIs.le
          linarith
      exact hbound_t₂.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

/-- **Theorem 3.6(2) (`\label{main theorem1}`, Fashion $p = 0$)**: under $\delta = 0$,
$\ell_\alpha = \ell_\beta = 0$, $S(0), I(0), R(0) > 0$, $S(0) + I(0) + R(0) = 1$,
$m_1 S(0) > 2 m_3$, and $p = 0$, we have $T_* = \top$, $0 < t_* < \top$, $I'(t) < 0$ and
$S'(t) < 0$ for every $t > t_*$, and there exists $t_2 > t_*$ such that with
$a_2 = \max\{a_*, I(t_2)\}$ and $\varepsilon = C_* - \alpha(I(t_2)) S(t_2) > 0$, for every
$t \ge t_*$,
$$a_* e^{-C_*(t - t_*)} \le I(t) \le a_2 e^{-\varepsilon(t - t_2)}.$$ -/
theorem theorem_3_6_fashion {m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ}
    {S I R : ℝ → ℝ} (h : IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R)
    (hδ : δ = 0) (hℓα : ℓα = 0) (hℓβ : ℓβ = 0)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃) (hm₄ : 0 < m₄)
    (hS0 : 0 < S 0) (hI0 : 0 < I 0) (hR0 : 0 < R 0) (hinit : S 0 + I 0 + R 0 = 1)
    (hcond : 2 * m₃ < m₁ * S 0) (hp : IsFashionExponent p) :
    let ts := transitionTime I (extinctionTimeEReal I)
    let aStar := I ts
    let CStar := transitionConst m₃ m₄ 0 0 aStar
    extinctionTimeEReal I = ⊤ ∧
    0 < ts ∧
    transitionTimeEReal I ⊤ = (ts : EReal) ∧
    (∀ t : ℝ, ts < t → deriv I t < 0 ∧ deriv S t < 0) ∧
    ∃ t₂ : ℝ, ts < t₂ ∧
      let a₂ := max aStar (I t₂)
      let eps := CStar - adoptionRate m₁ m₂ 0 (I t₂) * S t₂
      0 < eps ∧
      ∀ t : ℝ, ts ≤ t →
        aStar * Real.exp (-CStar * (t - ts)) ≤ I t ∧
        I t ≤ a₂ * Real.exp (-eps * (t - t₂)) := by
  have hp0 : p = 0 := isFashionExponent_iff.mp hp
  have hext_top : extinctionTimeEReal I = ⊤ :=
    h.extinctionTimeEReal_eq_top_of_nonneg (by linarith) hδ hm₁ hm₃ hS0 hI0 hR0.le hinit
  obtain ⟨ts₀, hts₀_pos, _, hts₀_ereal, hts₀_def, _, _, _, _, _⟩ :=
    h.exists_finite_transitionTime hδ hℓα hℓβ hm₁ hm₂ hm₃ hm₄ hS0 hI0 hR0.le hinit hcond
  let ts : ℝ := transitionTime I (extinctionTimeEReal I)
  have hts_eq : ts = ts₀ := hts₀_def
  have hts_pos : 0 < ts := by rw [hts_eq]; exact hts₀_pos
  have hts_top : transitionTimeEReal I ⊤ = (ts : EReal) := by
    rw [← hext_top, hts₀_ereal, hts_eq]
  have hderiv_neg :=
    fashion_postTransition_deriv_neg h hδ hℓα hℓβ hm₁ hm₂ hm₃ hm₄ hS0 hI0 hR0 hinit hcond hp0
  have ht₂_gt : ts < ts + 1 := by linarith
  obtain ⟨heps, hbounds⟩ :=
    theorem_3_6_fashion_of_gt_transitionTime h hδ hℓα hℓβ hm₁ hm₂ hm₃ hm₄ hS0 hI0 hR0 hinit hcond
      hp ht₂_gt
  exact ⟨hext_top, hts_pos, hts_top, hderiv_neg, ⟨ts + 1, ht₂_gt, heps, hbounds⟩⟩

/-! ### Theorem 3.6(3): Fad and Fast-Fashion Regimes ($p < 0$) and Landing Slopes -/

/-- **Theorem 3.6(3) (`\label{main theorem1}`, Fad & Fast fashion $p < 0$)**: under $\delta = 0$,
$\ell_\alpha = \ell_\beta = 0$, $S(0), I(0), R(0) > 0$, $S(0) + I(0) + R(0) = 1$,
$m_1 S(0) > 2 m_3$, and $p < 0$, with $\tau \in (t_*, T_*)$ from
`IsRescaledTrendSol.exists_postTransition_smallness`, $a_\tau = I(\tau)$, $C_* = \beta(t_*)
I(t_*)^{-p}$, and $b = p C_* < 0$:
1. Finite-time extinction $T_* \le \tau + 2 a_\tau^{-p} / (-b) < \top$ with $I(T_*) = 0$.
2. Two-sided algebraic decay bounds on $[\tau, T_*)$ and on the positive-base subinterval.
3. Full-system left-hand derivative asymptotics at $T_*$: soft landing
   $\lim_{t \to T_*^-} I'(t) = 0$ for $-1 < p < 0$, critical hard landing
   $\lim_{t \to T_*^-} I'(t) = -C_*$ for $p = -1$, and sub-critical hard landing
   $\lim_{t \to T_*^-} I'(t) = -\infty$ for $p < -1$. -/
theorem theorem_3_6_fad {m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ}
    {S I R : ℝ → ℝ} (h : IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R)
    (hδ : δ = 0) (hℓα : ℓα = 0) (hℓβ : ℓβ = 0)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃) (hm₄ : 0 < m₄)
    (hS0 : 0 < S 0) (hI0 : 0 < I 0) (hR0 : 0 < R 0) (hinit : S 0 + I 0 + R 0 = 1)
    (hcond : 2 * m₃ < m₁ * S 0) (hp : p < 0) :
    let ts := transitionTime I (extinctionTimeEReal I)
    let CStar := transitionConst m₃ m₄ 0 p (I ts)
    let b := p * CStar
    let τ := (h.exists_postTransition_smallness hp hδ hℓα hℓβ hm₁ hm₂ hm₃ hm₄ hS0 hI0 hR0 hinit
      hcond).choose
    let aTau := I τ
    extinctionTimeEReal I < ⊤ ∧
    extinctionTimeEReal I ≤ ((τ + 2 * aTau ^ (-p) / (-b) : ℝ) : EReal) ∧
    ts < τ ∧
    (τ : EReal) < extinctionTimeEReal I ∧
    τ < extinctionTime I ∧
    I (extinctionTime I) = 0 ∧
    (∀ t : ℝ, τ ≤ t → (t : EReal) < extinctionTimeEReal I →
      max 0 (aTau ^ (-p) + b * (t - τ)) ^ (-1 / p) ≤ I t ∧
      I t ≤ 1 / (aTau ^ (-p) + (b / 2) * (t - τ)) ^ (1 / p)) ∧
    (∀ t : ℝ, τ ≤ t → (t : EReal) < extinctionTimeEReal I →
      0 < aTau ^ (-p) + b * (t - τ) →
      1 / (aTau ^ (-p) + b * (t - τ)) ^ (1 / p) ≤ I t ∧
      I t ≤ 1 / (aTau ^ (-p) + (b / 2) * (t - τ)) ^ (1 / p)) ∧
    (IsFastFashionExponent p → Tendsto (deriv I) (𝓝[<] extinctionTime I) (𝓝 0)) ∧
    (p = -1 → Tendsto (deriv I) (𝓝[<] extinctionTime I) (𝓝 (-CStar))) ∧
    (p < -1 → Tendsto (deriv I) (𝓝[<] extinctionTime I) atBot) := by
  obtain ⟨ts₀, hts₀_pos, hts₀_lt_TStar, hts₀_ereal, hts₀_def, _, _, _, _, _⟩ :=
    h.exists_finite_transitionTime hδ hℓα hℓβ hm₁ hm₂ hm₃ hm₄ hS0 hI0 hR0.le hinit hcond
  let ts : ℝ := transitionTime I (extinctionTimeEReal I)
  have hts_eq : ts = ts₀ := hts₀_def
  have hts_pos : 0 < ts := by rw [hts_eq]; exact hts₀_pos
  have hpos_all : ∀ t ∈ horizonSet (extinctionTimeEReal I),
      0 < S t ∧ S t < 1 ∧ 0 < I t ∧ I t < 1 ∧ 0 < R t ∧ R t < 1 :=
    fun t ht ↦ h.positivity_of_init_pos hδ hm₁ hm₃ hS0 hI0 hR0 hinit ht
  let CStar : ℝ := transitionConst m₃ m₄ 0 p (I ts)
  have hIts_pos : 0 < I ts :=
    (hpos_all ts ⟨hts_pos.le, by rw [hts_eq]; exact hts₀_lt_TStar⟩).2.2.1
  have hCStar_pos : 0 < CStar := transitionConst_pos hm₃ hIts_pos
  let b : ℝ := p * CStar
  have hb_neg : b < 0 := mul_neg_of_neg_of_pos hp hCStar_pos
  have hneg_b_pos : 0 < -b := neg_pos.mpr hb_neg
  let hsmall :=
    h.exists_postTransition_smallness hp hδ hℓα hℓβ hm₁ hm₂ hm₃ hm₄ hS0 hI0 hR0 hinit hcond
  let τ : ℝ := hsmall.choose
  obtain ⟨hts_lt_τ, hτ_lt_TStar, _, hsmall_post⟩ := hsmall.choose_spec
  let aTau : ℝ := I τ
  have hτ_pos : 0 < τ := hts_pos.trans hts_lt_τ
  have haTau_pos : 0 < aTau := (hpos_all τ ⟨hτ_pos.le, hτ_lt_TStar⟩).2.2.1
  have hbern_all : ∀ t : ℝ, τ ≤ t → (t : EReal) < extinctionTimeEReal I →
      aTau ^ (-p) + b * (t - τ) ≤ (I t) ^ (-p) ∧
      (I t) ^ (-p) ≤ aTau ^ (-p) + (b / 2) * (t - τ) := by
    intro t hτt ht_TStar
    have hI_deriv : ∀ s ∈ Set.Icc τ t,
        HasDerivWithinAt I
          (adoptionRate m₁ m₂ 0 (I s) * I s * S s - CStar * (I s) ^ (p + 1)) (Set.Icc τ t) s := by
      intro s hs
      have hs_TStar : (s : EReal) < extinctionTimeEReal I :=
        (EReal.coe_le_coe_iff.mpr hs.2).trans_lt ht_TStar
      have hIs_pos : 0 < I s := (hpos_all s ⟨(hτ_pos.trans_le hs.1).le, hs_TStar⟩).2.2.1
      have hd := h.hasDerivAt_I_postTransition (by rw [hts₀_ereal, ← hts_eq])
        (hts_lt_τ.trans_le hs.1) hs_TStar hIs_pos
      rw [hℓα, hℓβ] at hd
      exact hd.hasDerivWithinAt
    have hbern := bernoulli_inequality_of_p_neg (c₁ := CStar) (c₂ := CStar / 2) hp hτt
      (fun s hs ↦ (hpos_all s ⟨(hτ_pos.trans_le hs.1).le,
        (EReal.coe_le_coe_iff.mpr hs.2).trans_lt ht_TStar⟩).2.2.1)
      hI_deriv
      (fun s hs ↦ by
        have hs_TStar : (s : EReal) < extinctionTimeEReal I :=
          (EReal.coe_le_coe_iff.mpr hs.2).trans_lt ht_TStar
        obtain ⟨hSs, hSs_lt, hIs_pos, _, _, _⟩ :=
          hpos_all s ⟨(hτ_pos.trans_le hs.1).le, hs_TStar⟩
        refine ⟨?_, ?_⟩
        · have hα : 0 ≤ adoptionRate m₁ m₂ 0 (I s) * I s * S s :=
            mul_nonneg (mul_nonneg (adoptionRate_nonneg hm₁.le) hIs_pos.le) hSs.le
          linarith
        · have hα : adoptionRate m₁ m₂ 0 (I s) * I s * S s ≤ m₁ * I s := by
            have h1 : adoptionRate m₁ m₂ 0 (I s) * I s * S s ≤ m₁ * I s * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (adoptionRate_le hm₁.le) hIs_pos.le)
                hSs_lt.le hSs.le (mul_nonneg hm₁.le hIs_pos.le)
            linarith
          have hsmall_s := (hsmall_post s hs.1 hs_TStar).2
          have hC_half : m₁ * I s ≤ (CStar / 2) * (I s) ^ (p + 1) := by
            have hmul := mul_le_mul_of_nonneg_left hsmall_s hm₁.le
            have hsimp : m₁ * (CStar / (2 * m₁) * (I s) ^ (p + 1)) =
                (CStar / 2) * (I s) ^ (p + 1) := by field_simp [hm₁.ne']
            linarith
          linarith)
      t ⟨hτt, le_rfl⟩
    have hb_half : p * (CStar / 2) = b / 2 := by dsimp [b]; ring
    rw [hb_half] at hbern
    exact hbern
  let tUb : ℝ := τ + 2 * aTau ^ (-p) / (-b)
  have hext_le_ub : extinctionTimeEReal I ≤ (tUb : EReal) := by
    by_contra hgt
    push Not at hgt
    have haTau_rpow_pos : 0 < aTau ^ (-p) := Real.rpow_pos_of_pos haTau_pos (-p)
    have hτ_le_ub : τ ≤ tUb := by
      dsimp [tUb]
      have hpos : 0 < 2 * aTau ^ (-p) / (-b) := by positivity
      linarith
    have hItUb_pos : 0 < I tUb :=
      (hpos_all tUb ⟨(hτ_pos.trans_le hτ_le_ub).le, hgt⟩).2.2.1
    have hupper := (hbern_all tUb hτ_le_ub hgt).2
    have hzero : aTau ^ (-p) + (b / 2) * (tUb - τ) = 0 := by
      dsimp [tUb]
      rw [add_sub_cancel_left]
      have hdiv : 2 * aTau ^ (-p) / (-b) = -2 * aTau ^ (-p) * b⁻¹ := by
        rw [div_eq_mul_inv, inv_neg]
        ring
      rw [hdiv]
      calc
        aTau ^ (-p) + b / 2 * (-2 * aTau ^ (-p) * b⁻¹)
          = aTau ^ (-p) - aTau ^ (-p) * (b * b⁻¹) := by ring
        _ = aTau ^ (-p) - aTau ^ (-p) * 1 := by rw [mul_inv_cancel₀ hb_neg.ne]
        _ = 0 := by ring
    rw [hzero] at hupper
    exact (Real.rpow_pos_of_pos hItUb_pos (-p)).not_ge hupper
  have hext_lt_top : extinctionTimeEReal I < ⊤ := hext_le_ub.trans_lt (EReal.coe_lt_top tUb)
  let T : ℝ := extinctionTime I
  have hext : extinctionTimeEReal I = (T : EReal) := (coe_extinctionTime_of_lt_top hext_lt_top).symm
  have hτ_lt_T : τ < T := by
    apply EReal.coe_lt_coe_iff.mp
    rw [← hext]
    exact hτ_lt_TStar
  have hT_pos : 0 < T := hτ_pos.trans hτ_lt_T
  obtain ⟨_, _, _, hIT⟩ := h.terminal_extinction T hT_pos hext
  have hexp_pos : 0 < -1 / p := div_pos_of_neg_of_neg (by norm_num) hp
  have hbounds_general : ∀ t : ℝ, τ ≤ t → (t : EReal) < extinctionTimeEReal I →
      max 0 (aTau ^ (-p) + b * (t - τ)) ^ (-1 / p) ≤ I t ∧
      I t ≤ 1 / (aTau ^ (-p) + (b / 2) * (t - τ)) ^ (1 / p) := by
    intro t hτt ht_TStar
    obtain ⟨hlow, hhigh⟩ := hbern_all t hτt ht_TStar
    have hIt_pos : 0 < I t := (hpos_all t ⟨(hτ_pos.trans_le hτt).le, ht_TStar⟩).2.2.1
    have hrpow_id : ((I t) ^ (-p)) ^ (-1 / p) = I t := by
      rw [← Real.rpow_mul hIt_pos.le,
        show (-p) * (-1 / p) = 1 by field_simp [hp.ne], Real.rpow_one]
    have hU_pos : 0 < aTau ^ (-p) + (b / 2) * (t - τ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hIt_pos (-p)) hhigh
    refine ⟨?_, ?_⟩
    · have hmax_le : max 0 (aTau ^ (-p) + b * (t - τ)) ≤ (I t) ^ (-p) :=
        max_le (Real.rpow_nonneg hIt_pos.le (-p)) hlow
      have h1 := Real.rpow_le_rpow (le_max_left 0 _) hmax_le hexp_pos.le
      rwa [hrpow_id] at h1
    · have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hIt_pos.le (-p)) hhigh hexp_pos.le
      rw [hrpow_id, neg_div, ← one_div_rpow_eq_rpow_neg hU_pos] at h1
      exact h1
  have hbounds_pos : ∀ t : ℝ, τ ≤ t → (t : EReal) < extinctionTimeEReal I →
      0 < aTau ^ (-p) + b * (t - τ) →
      1 / (aTau ^ (-p) + b * (t - τ)) ^ (1 / p) ≤ I t ∧
      I t ≤ 1 / (aTau ^ (-p) + (b / 2) * (t - τ)) ^ (1 / p) := by
    intro t hτt ht_TStar hL_pos
    obtain ⟨hlow, hhigh⟩ := hbounds_general t hτt ht_TStar
    rw [max_eq_right hL_pos.le, neg_div, ← one_div_rpow_eq_rpow_neg hL_pos] at hlow
    exact ⟨hlow, hhigh⟩
  obtain ⟨hI_nhdsGT, hA_tendsto⟩ :=
    fad_tendsto_I_nhdsLT h hδ hm₁ hm₃ hS0 hI0 hR0 hinit hext_lt_top
  have hI_nhdsZero : Tendsto I (𝓝[<] T) (𝓝 0) :=
    hI_nhdsGT.mono_right nhdsWithin_le_nhds
  have hts_lt_T : ts < T := hts_lt_τ.trans hτ_lt_T
  have hderiv_decomp :
      deriv I =ᶠ[𝓝[<] T] fun t ↦
        adoptionRate m₁ m₂ 0 (I t) * I t * S t + (-CStar * (I t) ^ (p + 1)) := by
    filter_upwards [Ioo_mem_nhdsLT hts_lt_T] with t ht
    have ht_TStar : (t : EReal) < extinctionTimeEReal I := by
      rw [hext]
      exact EReal.coe_lt_coe_iff.mpr ht.2
    have hIt_pos : 0 < I t := (hpos_all t ⟨(hts_pos.trans ht.1).le, ht_TStar⟩).2.2.1
    have hd := h.hasDerivAt_I_postTransition (by rw [hts₀_ereal, ← hts_eq]) ht.1 ht_TStar hIt_pos
    rw [hℓα, hℓβ] at hd
    rw [hd.deriv]
    ring
  refine ⟨hext_lt_top, hext_le_ub, hts_lt_τ, hτ_lt_TStar, hτ_lt_T, hIT,
    hbounds_general, hbounds_pos, ?_, ?_, ?_⟩
  · intro hff
    obtain ⟨hp_gt, _⟩ := isFastFashionExponent_iff.mp hff
    have hp1 : 0 < p + 1 := by linarith
    have hrpow_tendsto : Tendsto (fun t ↦ -CStar * (I t) ^ (p + 1)) (𝓝[<] T) (𝓝 0) := by
      have h0 : -CStar * (0 : ℝ) ^ (p + 1) = 0 := by
        rw [Real.zero_rpow hp1.ne', mul_zero]
      rw [← h0]
      exact tendsto_const_nhds.mul
        ((Real.continuousAt_rpow_const 0 (p + 1) (Or.inr hp1.le)).tendsto.comp hI_nhdsZero)
    have hsum : Tendsto (fun t ↦
        adoptionRate m₁ m₂ 0 (I t) * I t * S t + (-CStar * (I t) ^ (p + 1)))
        (𝓝[<] T) (𝓝 0) := by
      simpa using hA_tendsto.add hrpow_tendsto
    exact hsum.congr' hderiv_decomp.symm
  · intro hp_eq
    have hrpow_tendsto : Tendsto (fun t ↦ -CStar * (I t) ^ (p + 1)) (𝓝[<] T) (𝓝 (-CStar)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hT_pos] with t _
      rw [hp_eq]
      norm_num
    have hsum : Tendsto (fun t ↦
        adoptionRate m₁ m₂ 0 (I t) * I t * S t + (-CStar * (I t) ^ (p + 1)))
        (𝓝[<] T) (𝓝 (-CStar)) := by
      simpa using hA_tendsto.add hrpow_tendsto
    exact hsum.congr' hderiv_decomp.symm
  · intro hp_lt
    have hp1 : p + 1 < 0 := by linarith
    have hrpow_atTop : Tendsto (fun t ↦ (I t) ^ (p + 1)) (𝓝[<] T) atTop :=
      (tendsto_rpow_neg_nhdsGT_zero hp1).comp hI_nhdsGT
    have hB_atBot : Tendsto (fun t ↦ -CStar * (I t) ^ (p + 1)) (𝓝[<] T) atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hCStar_pos) hrpow_atTop
    have hsum : Tendsto (fun t ↦
        adoptionRate m₁ m₂ 0 (I t) * I t * S t + (-CStar * (I t) ^ (p + 1)))
        (𝓝[<] T) atBot :=
      hA_tendsto.add_atBot hB_atBot
    exact hsum.congr' hderiv_decomp.symm

/-! ### Combined Theorem 3.6 -/

/-- **Theorem 3.6**: complete long-time decay, finite-time extinction,
and left-hand landing-slope theorem across the Classic ($p > 0$), Fashion ($p = 0$), and Fad /
Fast-fashion ($p < 0$) regimes. -/
theorem theorem_3_6 {m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ}
    {S I R : ℝ → ℝ} (h : IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R)
    (hδ : δ = 0) (hℓα : ℓα = 0) (hℓβ : ℓβ = 0)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃) (hm₄ : 0 < m₄)
    (hS0 : 0 < S 0) (hI0 : 0 < I 0) (hR0 : 0 < R 0) (hinit : S 0 + I 0 + R 0 = 1)
    (hcond : 2 * m₃ < m₁ * S 0) :
    let ts := transitionTime I (extinctionTimeEReal I)
    let aStar := I ts
    (IsClassicExponent p →
      let CStar := transitionConst m₃ m₄ 0 p aStar
      let b := p * CStar
      let c := CStar / m₁
      extinctionTimeEReal I = ⊤ ∧
      0 < ts ∧
      transitionTimeEReal I ⊤ = (ts : EReal) ∧
      0 < aStar ∧
      aStar < 1 ∧
      0 < CStar ∧
      c < aStar ^ (-p) ∧
      ∀ t : ℝ, ts ≤ t →
        0 < aStar ^ (-p) + b * (t - ts) ∧
        0 < aStar ^ (-p) - (aStar ^ (-p) - c) * (1 - Real.exp (-p * m₁ * (t - ts))) ∧
        1 / (aStar ^ (-p) + b * (t - ts)) ^ (1 / p) ≤ I t ∧
        I t ≤ 1 /
          (aStar ^ (-p) - (aStar ^ (-p) - c) * (1 - Real.exp (-p * m₁ * (t - ts)))) ^ (1 / p)) ∧
    (IsFashionExponent p →
      let CStar := transitionConst m₃ m₄ 0 0 aStar
      extinctionTimeEReal I = ⊤ ∧
      0 < ts ∧
      transitionTimeEReal I ⊤ = (ts : EReal) ∧
      (∀ t : ℝ, ts < t → deriv I t < 0 ∧ deriv S t < 0) ∧
      ∃ t₂ : ℝ, ts < t₂ ∧
        let a₂ := max aStar (I t₂)
        let eps := CStar - adoptionRate m₁ m₂ 0 (I t₂) * S t₂
        0 < eps ∧
        ∀ t : ℝ, ts ≤ t →
          aStar * Real.exp (-CStar * (t - ts)) ≤ I t ∧
          I t ≤ a₂ * Real.exp (-eps * (t - t₂))) ∧
    (∀ hp : p < 0,
      let CStar := transitionConst m₃ m₄ 0 p aStar
      let b := p * CStar
      let τ := (h.exists_postTransition_smallness hp hδ hℓα hℓβ hm₁ hm₂ hm₃ hm₄ hS0 hI0 hR0 hinit
        hcond).choose
      let aTau := I τ
      extinctionTimeEReal I < ⊤ ∧
      extinctionTimeEReal I ≤ ((τ + 2 * aTau ^ (-p) / (-b) : ℝ) : EReal) ∧
      ts < τ ∧
      (τ : EReal) < extinctionTimeEReal I ∧
      τ < extinctionTime I ∧
      I (extinctionTime I) = 0 ∧
      (∀ t : ℝ, τ ≤ t → (t : EReal) < extinctionTimeEReal I →
        max 0 (aTau ^ (-p) + b * (t - τ)) ^ (-1 / p) ≤ I t ∧
        I t ≤ 1 / (aTau ^ (-p) + (b / 2) * (t - τ)) ^ (1 / p)) ∧
      (∀ t : ℝ, τ ≤ t → (t : EReal) < extinctionTimeEReal I →
        0 < aTau ^ (-p) + b * (t - τ) →
        1 / (aTau ^ (-p) + b * (t - τ)) ^ (1 / p) ≤ I t ∧
        I t ≤ 1 / (aTau ^ (-p) + (b / 2) * (t - τ)) ^ (1 / p)) ∧
      (IsFastFashionExponent p → Tendsto (deriv I) (𝓝[<] extinctionTime I) (𝓝 0)) ∧
      (p = -1 → Tendsto (deriv I) (𝓝[<] extinctionTime I) (𝓝 (-CStar))) ∧
      (p < -1 → Tendsto (deriv I) (𝓝[<] extinctionTime I) atBot)) :=
  ⟨fun hp ↦ theorem_3_6_classic h hδ hℓα hℓβ hm₁ hm₂ hm₃ hm₄ hS0 hI0 hR0 hinit hcond hp,
   fun hp ↦ theorem_3_6_fashion h hδ hℓα hℓβ hm₁ hm₂ hm₃ hm₄ hS0 hI0 hR0 hinit hcond hp,
   fun hp ↦ theorem_3_6_fad h hδ hℓα hℓβ hm₁ hm₂ hm₃ hm₄ hS0 hI0 hR0 hinit hcond hp⟩

/-! ### Genuine ODE Counterexamples to Printed Typos in Theorem 3.6
(`README.md#formalization-notes`) -/

/-- **Erratum 1 counterexample (Theorem 3.6(1), Classic $p > 0$)**: for any genuine solution
`IsRescaledTrendSol` satisfying all standing assumptions of Theorem 3.6 with $p = 2$, evaluating
the printed lower and upper bounds
$$L_{\mathrm{printed}}(t) = \frac{1}{\left(a_*^{-1/p} + b(t - t_*)\right)^{1/p}},$$
$$U_{\mathrm{printed}}(t) =
\frac{1}{\left(a_*^{-1/p} - (a_* - c)\left(1 - e^{-p m_1 (t - t_*)}\right)\right)^{1/p}}$$
at $t = t_*$ yields $L_{\mathrm{printed}}(t_*) = U_{\mathrm{printed}}(t_*) = a_*^{1/4} > a_* =
I(t_*)$, violating $L_{\mathrm{printed}}(t_*) \le I(t_*)$. -/
theorem counterexample_theorem_3_6_classic_printed_exponent {m₁ m₂ m₃ m₄ ℓα ℓβ δ : ℝ}
    {S I R : ℝ → ℝ} (h : IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ 2 δ S I R)
    (hδ : δ = 0) (hℓα : ℓα = 0) (hℓβ : ℓβ = 0)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃) (hm₄ : 0 < m₄)
    (hS0 : 0 < S 0) (hI0 : 0 < I 0) (hR0 : 0 < R 0) (hinit : S 0 + I 0 + R 0 = 1)
    (hcond : 2 * m₃ < m₁ * S 0) :
    let p : ℝ := 2
    let ts := transitionTime I (extinctionTimeEReal I)
    let aStar := I ts
    let CStar := transitionConst m₃ m₄ 0 p aStar
    let b := p * CStar
    let c := CStar / m₁
    let L_printed := fun t : ℝ ↦ 1 / (aStar ^ (-1 / p) + b * (t - ts)) ^ (1 / p)
    let U_printed := fun t : ℝ ↦
      1 / (aStar ^ (-1 / p) - (aStar - c) * (1 - Real.exp (-p * m₁ * (t - ts)))) ^ (1 / p)
    L_printed ts = aStar ^ ((1 : ℝ) / 4) ∧
    U_printed ts = aStar ^ ((1 : ℝ) / 4) ∧
    I ts < L_printed ts := by
  obtain ⟨_, _, _, haStar_pos, haStar_lt_one, _, _, _⟩ :=
    theorem_3_6_classic h hδ hℓα hℓβ hm₁ hm₂ hm₃ hm₄ hS0 hI0 hR0 hinit hcond
      (by norm_num : IsClassicExponent 2)
  let ts := transitionTime I (extinctionTimeEReal I)
  let aStar := I ts
  have hval : 1 / (aStar ^ (-(1 : ℝ) / 2)) ^ ((1 : ℝ) / 2) = aStar ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_mul haStar_pos.le,
      show (-(1 : ℝ) / 2) * ((1 : ℝ) / 2) = -((1 : ℝ) / 4) by norm_num,
      Real.rpow_neg haStar_pos.le, one_div, inv_inv]
  have hgt : aStar < aStar ^ ((1 : ℝ) / 4) := by
    have h1 := Real.rpow_lt_rpow_of_exponent_gt haStar_pos haStar_lt_one
      (by norm_num : (1 : ℝ) / 4 < 1)
    rwa [Real.rpow_one] at h1
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [ts, aStar] at hval ⊢
    simpa [sub_self, mul_zero, add_zero] using hval
  · dsimp only [ts, aStar] at hval ⊢
    simpa [sub_self, mul_zero, Real.exp_zero, sub_zero] using hval
  · dsimp only [ts, aStar] at hval hgt ⊢
    have hL : 1 / (I (transitionTime I (extinctionTimeEReal I)) ^ (-(1 : ℝ) / 2) +
        (2 : ℝ) * transitionConst m₃ m₄ 0 2 (I (transitionTime I (extinctionTimeEReal I))) *
          (transitionTime I (extinctionTimeEReal I) -
            transitionTime I (extinctionTimeEReal I))) ^ ((1 : ℝ) / 2) =
        I (transitionTime I (extinctionTimeEReal I)) ^ ((1 : ℝ) / 4) := by
      simpa [sub_self, mul_zero, add_zero] using hval
    rw [hL]
    exact hgt

/-- **Erratum 2 counterexample (Theorem 3.6(2), Fashion $p = 0$)**: for any genuine solution
`IsRescaledTrendSol` satisfying all standing assumptions of Theorem 3.6 with $p = 0$ and every
$t_2 > t_*$, the printed decay parameter
$\varepsilon_{\mathrm{printed}} = \alpha(I(t_2)) S(t_2) - C_*$ satisfies
$\varepsilon_{\mathrm{printed}} < 0$, so the printed upper bound
$\max\{a_*, I(t_2)\} \exp(-\varepsilon_{\mathrm{printed}}(t - t_2))$ diverges to $+\infty$ as
$t \to +\infty$ while $0 < I(t) < 1$. -/
theorem counterexample_theorem_3_6_fashion_printed_epsilon_sign {m₁ m₂ m₃ m₄ ℓα ℓβ δ : ℝ}
    {S I R : ℝ → ℝ} (h : IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ 0 δ S I R)
    (hδ : δ = 0) (hℓα : ℓα = 0) (hℓβ : ℓβ = 0)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃) (hm₄ : 0 < m₄)
    (hS0 : 0 < S 0) (hI0 : 0 < I 0) (hR0 : 0 < R 0) (hinit : S 0 + I 0 + R 0 = 1)
    (hcond : 2 * m₃ < m₁ * S 0)
    {t₂ : ℝ} (ht₂ : transitionTime I (extinctionTimeEReal I) < t₂) :
    let ts := transitionTime I (extinctionTimeEReal I)
    let aStar := I ts
    let CStar := transitionConst m₃ m₄ 0 0 aStar
    let eps_printed := adoptionRate m₁ m₂ 0 (I t₂) * S t₂ - CStar
    eps_printed < 0 ∧
    Tendsto (fun t : ℝ ↦ max aStar (I t₂) * Real.exp (-eps_printed * (t - t₂))) atTop atTop := by
  have hp0 : IsFashionExponent 0 := rfl
  obtain ⟨heps_pos, _⟩ :=
    theorem_3_6_fashion_of_gt_transitionTime h hδ hℓα hℓβ hm₁ hm₂ hm₃ hm₄ hS0 hI0 hR0 hinit hcond
      hp0 ht₂
  let ts := transitionTime I (extinctionTimeEReal I)
  let aStar := I ts
  let CStar := transitionConst m₃ m₄ 0 0 aStar
  let eps_printed := adoptionRate m₁ m₂ 0 (I t₂) * S t₂ - CStar
  have heps_neg : eps_printed < 0 := by
    dsimp [eps_printed, CStar, aStar, ts] at heps_pos ⊢
    linarith
  obtain ⟨_, hts_pos, _, _, _⟩ :=
    theorem_3_6_fashion h hδ hℓα hℓβ hm₁ hm₂ hm₃ hm₄ hS0 hI0 hR0 hinit hcond hp0
  have hext_top : extinctionTimeEReal I = ⊤ :=
    h.extinctionTimeEReal_eq_top_of_nonneg le_rfl hδ hm₁ hm₃ hS0 hI0 hR0.le hinit
  have haStar_pos : 0 < aStar := by
    refine (h.positivity_of_init_pos hδ hm₁ hm₃ hS0 hI0 hR0 hinit ?_).2.2.1
    rw [hext_top, horizonSet_top]
    exact hts_pos.le
  have ha₂_pos : 0 < max aStar (I t₂) := lt_of_lt_of_le haStar_pos (le_max_left _ _)
  have hsub_atTop : Tendsto (fun t : ℝ ↦ t - t₂) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-t₂) tendsto_id
  have hlin_atTop : Tendsto (fun t : ℝ ↦ -eps_printed * (t - t₂)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (neg_pos.mpr heps_neg) hsub_atTop
  have hexp_atTop : Tendsto (fun t : ℝ ↦ Real.exp (-eps_printed * (t - t₂))) atTop atTop :=
    Real.tendsto_exp_atTop.comp hlin_atTop
  exact ⟨heps_neg, Filter.Tendsto.const_mul_atTop ha₂_pos hexp_atTop⟩

end Papers.arxiv_2304_10225
