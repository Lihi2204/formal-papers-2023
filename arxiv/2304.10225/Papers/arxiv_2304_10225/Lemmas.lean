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

public import Papers.arxiv_2304_10225.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Conservation, Positivity, Transition Time, Smallness, and Bernoulli Lemmas

This module formalizes Section 3 (Lemmas 3.1–3.5) and Appendices A–D of Hyeong-Ohk Bae,
Seung Yeon Cho, Jane Yoo, and Seok-Bae Yun, *"Mathematical modeling of trend cycle: Fad, Fashion
and Classic"* (`arXiv:2304.10225v1`), establishing mass conservation on $[0, T_*)$ and $[0, T_*]$,
strict positivity and invariant bounds on $(0, T_*)$, infinite extinction time $T_* = \top$ when
$p \ge 0$, finiteness of the peak transition time $t_*$ under $m_1 S(0) > 2 m_3$, eventual
post-transition smallness $I(t) \le (C_* / (2 m_1))^{-1/p}$ for $p < 0$, and the two Bernoulli
differential inequalities for $p > 0$ and $p < 0$.

## Main declarations

- `Papers.arxiv_2304_10225.IsRescaledTrendSol.sum_eq_one`,
  `Papers.arxiv_2304_10225.IsRescaledTrendSol.sum_eq_one_Icc`: Lemma 3.1.
- `Papers.arxiv_2304_10225.IsRescaledTrendSol.positivity_of_R_zero`,
  `Papers.arxiv_2304_10225.IsRescaledTrendSol.bounds_of_R_zero`,
  `Papers.arxiv_2304_10225.IsRescaledTrendSol.positivity_of_init_pos`,
  `IsRescaledTrendSol.extinctionTimeEReal_eq_top_of_nonneg`: Lemma 3.2 and Appendix A.
- `Papers.arxiv_2304_10225.IsRescaledTrendSol.exists_finite_transitionTime`,
  `IsRescaledTrendSol.exists_finite_transitionTime_of_R_zero`: Lemma 3.3 and Appendix B.
- `IsRescaledTrendSol.exists_postTransition_smallness`: Lemma 3.4 and Appendix C.
- `Papers.arxiv_2304_10225.bernoulli_inequality_of_p_pos`,
  `bernoulli_inequality_of_p_neg`: Lemma 3.5, Appendix D, and the companion $p < 0$ Bernoulli
  estimate.

## Source correspondence

- Source file: `fashion_modelling_mono_-_20230201.tex`
  (`arXiv:2304.10225v1`), Section 3 and Appendices A–D:
  - Lemma 3.1: `IsRescaledTrendSol.sum_eq_one`,
    `IsRescaledTrendSol.sum_eq_one_Icc`.
  - Lemma 3.2 and Appendix A:
    `IsRescaledTrendSol.positivity_of_R_zero`, `IsRescaledTrendSol.bounds_of_R_zero`,
    `IsRescaledTrendSol.positivity_of_init_pos`,
    `IsRescaledTrendSol.extinctionTimeEReal_eq_top_of_nonneg`.
  - Lemma 3.3 and Appendix B:
    `IsRescaledTrendSol.exists_finite_transitionTime`,
    `IsRescaledTrendSol.exists_finite_transitionTime_of_R_zero`.
  - Lemma 3.4 and Appendix C:
    `IsRescaledTrendSol.exists_postTransition_smallness`.
  - Lemma 3.5 and Appendix D:
    `bernoulli_inequality_of_p_pos`, `bernoulli_inequality_of_p_neg`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2304_10225

/-! ### Private Scalar Integrating-Factor Comparison Helpers -/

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
  have hg_cont : ContinuousOn g (Set.Icc a b) := by
    refine hf_cont.mul ?_
    exact (Real.continuous_exp.comp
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

/-! ### Lemma 3.1: Mass Conservation on $[0, T_*)$ and $[0, T_*]$ -/

/-- **Lemma 3.1**: when $S(0) + I(0) + R(0) = 1$, total normalized
population satisfies $S(t) + I(t) + R(t) = 1$ for every $t \in [0, T_*)$. -/
theorem IsRescaledTrendSol.sum_eq_one {m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R)
    (hinit : S 0 + I 0 + R 0 = 1)
    {t : ℝ} (ht : t ∈ horizonSet (extinctionTimeEReal I)) :
    S t + I t + R t = 1 := by
  rw [h.total_population_eq ht, hinit]

/-- Continuous extension of Lemma 3.1 up to a finite extinction time $T_* = T \in (0, \infty)$:
$S(t) + I(t) + R(t) = 1$ for all $t \in [0, T]$. -/
theorem IsRescaledTrendSol.sum_eq_one_Icc {m₁ m₂ m₃ m₄ ℓα ℓβ p δ T : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R)
    (hinit : S 0 + I 0 + R 0 = 1)
    (hT : 0 < T) (hext : extinctionTimeEReal I = (T : EReal))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    S t + I t + R t = 1 := by
  rcases lt_or_eq_of_le ht.2 with hlt | ht_eq
  · refine h.sum_eq_one hinit ⟨ht.1, ?_⟩
    rw [hext]
    exact EReal.coe_lt_coe_iff.mpr hlt
  · rw [ht_eq]
    obtain ⟨hcS, hcI, hcR, _⟩ := h.terminal_extinction T hT hext
    have hcont : ContinuousOn (fun u ↦ S u + I u + R u - 1) (Set.Icc 0 T) :=
      ((hcS.add hcI).add hcR).sub continuousOn_const
    have hclosed : IsClosed (Set.Icc 0 T ∩ (fun u ↦ S u + I u + R u - 1) ⁻¹' {(0 : ℝ)}) :=
      hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hsub : Set.Ico 0 T ⊆ Set.Icc 0 T ∩ (fun u ↦ S u + I u + R u - 1) ⁻¹' {(0 : ℝ)} := by
      intro u hu
      refine ⟨⟨hu.1, hu.2.le⟩, ?_⟩
      have h1 : S u + I u + R u = 1 := by
        refine h.sum_eq_one hinit ⟨hu.1, ?_⟩
        rw [hext]
        exact EReal.coe_lt_coe_iff.mpr hu.2
      simp [h1]
    have hclos : T ∈ closure (Set.Ico 0 T) := by
      rw [closure_Ico hT.ne]
      exact ⟨hT.le, le_rfl⟩
    have hmem := hclosed.closure_subset_iff.mpr hsub hclos
    have hzero : S T + I T + R T - 1 = 0 := hmem.2
    linarith

/-! ### Lemma 3.2 and Appendix A: Positivity, Invariant Bounds, and $T_* = \top$ for $p \ge 0$ -/

private lemma IsRescaledTrendSol.positivity_of_nonneg_R0 {m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ}
    {S I R : ℝ → ℝ} (h : IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R)
    (hδ : δ = 0) (hm₁ : 0 < m₁) (hm₃ : 0 < m₃)
    (hS0 : 0 < S 0) (hI0 : 0 < I 0) (hR0 : 0 ≤ R 0) :
    (∀ t ∈ horizonSet (extinctionTimeEReal I), 0 < S t ∧ 0 < I t ∧ 0 ≤ R t) ∧
      (∀ t : ℝ, 0 < t → (t : EReal) < extinctionTimeEReal I → R 0 < R t) := by
  have hI_pos : ∀ t ∈ horizonSet (extinctionTimeEReal I), 0 < I t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact hI0
    · have hne : I t ≠ 0 := ne_zero_of_lt_extinctionTimeEReal ht0 ht.2
      by_contra hle
      push Not at hle
      have hlt : I t < 0 := lt_of_le_of_ne hle hne
      obtain ⟨_, hcI, _⟩ := h.continuousOn_Icc ht.2.le
      obtain ⟨s, hs, hIs⟩ := intermediate_value_Icc' ht.1 hcI ⟨hlt.le, hI0.le⟩
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · exact hI0.ne' hIs
      · exact ne_zero_of_lt_extinctionTimeEReal hs0
          ((EReal.coe_le_coe_iff.mpr hs.2).trans_lt ht.2) hIs
  have hS_pos : ∀ t ∈ horizonSet (extinctionTimeEReal I), 0 < S t := by
    intro t ht
    obtain ⟨hcS, hcI, _⟩ := h.continuousOn_Icc ht.2.le
    let E : Set ℝ := Set.Icc 0 t ∩ S ⁻¹' Set.Iic 0
    by_contra hle
    push Not at hle
    have hE_ne : E.Nonempty := ⟨t, ⟨ht.1, le_rfl⟩, hle⟩
    have hE_closed : IsClosed E :=
      hcS.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hE_bdd : BddBelow E := ⟨0, fun _ hu ↦ hu.1.1⟩
    let u₀ : ℝ := sInf E
    have hu₀_mem : u₀ ∈ E := hE_closed.csInf_mem hE_ne hE_bdd
    have hu₀_pos : 0 < u₀ := by
      refine lt_of_le_of_ne hu₀_mem.1.1 ?_
      intro hu₀_eq
      rw [← hu₀_eq] at hu₀_mem
      exact hS0.not_ge hu₀_mem.2
    have hS_nonneg : ∀ s ∈ Set.Icc 0 u₀, 0 ≤ S s := by
      intro s hs
      rcases lt_or_eq_of_le hs.2 with hlt | rfl
      · by_contra hs_neg
        push Not at hs_neg
        have hs_mem : s ∈ E := ⟨⟨hs.1, hlt.le.trans hu₀_mem.1.2⟩, hs_neg.le⟩
        exact hlt.not_ge (csInf_le hE_bdd hs_mem)
      · have hclos : u₀ ∈ closure (Set.Ico 0 u₀) := by
          rw [closure_Ico hu₀_pos.ne]
          exact ⟨hu₀_pos.le, le_rfl⟩
        have hnonneg_ico : ∀ s ∈ Set.Ico 0 u₀, (0 : ℝ) ≤ S s := by
          intro s hs'
          by_contra hs_neg
          push Not at hs_neg
          exact hs'.2.not_ge (csInf_le hE_bdd ⟨⟨hs'.1, hs'.2.le.trans hu₀_mem.1.2⟩, hs_neg.le⟩)
        have hclosed_nonneg : IsClosed (Set.Icc 0 u₀ ∩ S ⁻¹' Set.Ici 0) :=
          (hcS.mono (Set.Icc_subset_Icc_right hu₀_mem.1.2)).preimage_isClosed_of_isClosed
            isClosed_Icc isClosed_Ici
        exact (hclosed_nonneg.closure_subset_iff.mpr
          (fun (s : ℝ) (hs' : s ∈ Set.Ico 0 u₀) ↦ ⟨⟨hs'.1, hs'.2.le⟩, hnonneg_ico s hs'⟩)
          hclos).2
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hcI.mono (Set.Icc_subset_Icc_right hu₀_mem.1.2))
    let M₀ : ℝ := max M 0
    have hS_deriv : ∀ s ∈ Set.Ioo 0 u₀,
        HasDerivAt S (-adoptionRate m₁ m₂ ℓα (I s) * I s * S s) s := by
      intro s hs
      have hd := h.hasDerivAt_S hs.1
        ((EReal.coe_lt_coe_iff.mpr (hs.2.trans_le hu₀_mem.1.2)).trans ht.2)
      rw [rescaledSDrift_apply, hδ, zero_mul, add_zero] at hd
      exact hd
    have hS_bound : ∀ s ∈ Set.Ioo 0 u₀,
        -(m₁ * M₀) * S s ≤ -adoptionRate m₁ m₂ ℓα (I s) * I s * S s := by
      intro s hs
      have hs_hor : s ∈ horizonSet (extinctionTimeEReal I) :=
        ⟨hs.1.le, (EReal.coe_le_coe_iff.mpr (hs.2.le.trans hu₀_mem.1.2)).trans_lt ht.2⟩
      have hIs_nonneg : 0 ≤ I s := (hI_pos s hs_hor).le
      have hIs_le : I s ≤ M₀ := by
        have habs := hM s ⟨hs.1.le, hs.2.le⟩
        rw [Real.norm_eq_abs, abs_of_nonneg hIs_nonneg] at habs
        exact habs.trans (le_max_left M 0)
      have hprod : adoptionRate m₁ m₂ ℓα (I s) * I s ≤ m₁ * M₀ :=
        mul_le_mul (adoptionRate_le hm₁.le) hIs_le hIs_nonneg hm₁.le
      have hmul := mul_le_mul_of_nonneg_right hprod (hS_nonneg s ⟨hs.1.le, hs.2.le⟩)
      linarith
    have hS_lower := ge_of_hasDerivAt_ge_mul hu₀_pos.le
      (hcS.mono (Set.Icc_subset_Icc_right hu₀_mem.1.2)) hS_deriv hS_bound
      u₀ ⟨hu₀_pos.le, le_rfl⟩
    have hpos : 0 < S u₀ := lt_of_lt_of_le (mul_pos hS0 (Real.exp_pos _)) hS_lower
    exact hpos.not_ge hu₀_mem.2
  have hR_lt : ∀ t : ℝ, 0 < t → (t : EReal) < extinctionTimeEReal I → R 0 < R t := by
    intro t ht0 htT
    obtain ⟨_, _, hcR⟩ := h.continuousOn_Icc htT.le
    have hsub : Set.Icc 0 t ⊆ horizonSet (extinctionTimeEReal I) := fun u hu ↦
      ⟨hu.1, (EReal.coe_le_coe_iff.mpr hu.2).trans_lt htT⟩
    have hR_deriv : ∀ s ∈ Set.Ioo 0 t,
        HasDerivAt R
          (rejectionRate m₃ m₄ ℓβ p I (transitionTimeEReal I (extinctionTimeEReal I)) s * I s)
          s := by
      intro s hs
      have hd := h.hasDerivAt_R hs.1 ((EReal.coe_lt_coe_iff.mpr hs.2).trans htT)
      rw [rescaledRDrift_apply, hδ, zero_mul, sub_zero] at hd
      exact hd
    have hR_pos_deriv : ∀ s ∈ Set.Ioo 0 t, 0 < deriv R s := by
      intro s hs
      rw [(hR_deriv s hs).deriv]
      have hs_hor : s ∈ horizonSet (extinctionTimeEReal I) := hsub ⟨hs.1.le, hs.2.le⟩
      have hIs_pos : 0 < I s := hI_pos s hs_hor
      have hβ_pos :
          0 < rejectionRate m₃ m₄ ℓβ p I (transitionTimeEReal I (extinctionTimeEReal I)) s := by
        rw [rejectionRate_apply]
        split_ifs with hle
        · exact preRejectionRate_pos hm₃
        · push Not at hle
          have htStar_lt_top : transitionTimeEReal I (extinctionTimeEReal I) < ⊤ :=
            hle.trans (EReal.coe_lt_top s)
          have hcoe := coe_transitionTime_of_lt_top htStar_lt_top
          let ts := transitionTime I (extinctionTimeEReal I)
          have hts_nonneg : 0 ≤ ts := by
            apply EReal.coe_nonneg.mp
            rw [hcoe]
            exact nonneg_transitionTimeEReal I (extinctionTimeEReal I)
          have hts_lt_s : ts < s := by
            apply EReal.coe_lt_coe_iff.mp
            rw [hcoe]
            exact hle
          have hts_hor : ts ∈ horizonSet (extinctionTimeEReal I) :=
            ⟨hts_nonneg, (EReal.coe_lt_coe_iff.mpr hts_lt_s).trans hs_hor.2⟩
          rw [← hcoe, EReal.toReal_coe]
          exact mul_pos (transitionConst_pos hm₃ (hI_pos ts hts_hor))
            (Real.rpow_pos_of_pos hIs_pos p)
      exact mul_pos hβ_pos hIs_pos
    have hR_pos' : ∀ s ∈ interior (Set.Icc 0 t), 0 < deriv R s := by
      rw [interior_Icc]
      exact hR_pos_deriv
    exact ((strictMonoOn_of_deriv_pos (convex_Icc 0 t) hcR hR_pos').lt_iff_lt
      ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩).mpr ht0
  refine ⟨fun t ht ↦ ⟨hS_pos t ht, hI_pos t ht, ?_⟩, hR_lt⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · exact hR0
  · exact hR0.trans (hR_lt t ht0 ht.2).le

/-- **Lemma 3.2**: under $\delta = 0$ and initial conditions
$S(0) > 0$, $I(0) > 0$, $R(0) = 0$, every solution satisfies $S(t) > 0$, $I(t) > 0$, $R(t) > 0$
for all $0 < t < T_*$. -/
theorem IsRescaledTrendSol.positivity_of_R_zero {m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R)
    (hδ : δ = 0) (hm₁ : 0 < m₁) (hm₃ : 0 < m₃)
    (hS0 : 0 < S 0) (hI0 : 0 < I 0) (hR0 : R 0 = 0)
    {t : ℝ} (ht0 : 0 < t) (htT : (t : EReal) < extinctionTimeEReal I) :
    0 < S t ∧ 0 < I t ∧ 0 < R t := by
  obtain ⟨h1, h2⟩ := h.positivity_of_nonneg_R0 hδ hm₁ hm₃ hS0 hI0 hR0.ge
  obtain ⟨hS, hI, _⟩ := h1 t ⟨ht0.le, htT⟩
  have hR := h2 t ht0 htT
  rw [hR0] at hR
  exact ⟨hS, hI, hR⟩

/-- Invariant $[0, 1]$ bounds for all three compartments on $[0, T_*)$ under Lemma 3.2 when
$S(0) + I(0) + R(0) = 1$. -/
theorem IsRescaledTrendSol.bounds_of_R_zero {m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R)
    (hδ : δ = 0) (hm₁ : 0 < m₁) (hm₃ : 0 < m₃)
    (hS0 : 0 < S 0) (hI0 : 0 < I 0) (hR0 : R 0 = 0) (hinit : S 0 + I 0 + R 0 = 1)
    {t : ℝ} (ht : t ∈ horizonSet (extinctionTimeEReal I)) :
    (0 ≤ S t ∧ S t ≤ 1) ∧ (0 ≤ I t ∧ I t ≤ 1) ∧ (0 ≤ R t ∧ R t ≤ 1) := by
  obtain ⟨hS, hI, hR⟩ := (h.positivity_of_nonneg_R0 hδ hm₁ hm₃ hS0 hI0 hR0.ge).1 t ht
  have hsum := h.sum_eq_one hinit ht
  exact ⟨⟨hS.le, by linarith⟩, ⟨hI.le, by linarith⟩, ⟨hR, by linarith⟩⟩

/-- Strict $(0, 1)$ positivity for all three compartments on $[0, T_*)$ when $S(0), I(0), R(0) > 0$
and $S(0) + I(0) + R(0) = 1$. -/
theorem IsRescaledTrendSol.positivity_of_init_pos {m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R)
    (hδ : δ = 0) (hm₁ : 0 < m₁) (hm₃ : 0 < m₃)
    (hS0 : 0 < S 0) (hI0 : 0 < I 0) (hR0 : 0 < R 0) (hinit : S 0 + I 0 + R 0 = 1)
    {t : ℝ} (ht : t ∈ horizonSet (extinctionTimeEReal I)) :
    0 < S t ∧ S t < 1 ∧ 0 < I t ∧ I t < 1 ∧ 0 < R t ∧ R t < 1 := by
  obtain ⟨h1, h2⟩ := h.positivity_of_nonneg_R0 hδ hm₁ hm₃ hS0 hI0 hR0.le
  obtain ⟨hS, hI, _⟩ := h1 t ht
  have hR : 0 < R t := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact hR0
    · exact hR0.trans (h2 t ht0 ht.2)
  have hsum := h.sum_eq_one hinit ht
  exact ⟨hS, by linarith, hI, by linarith, hR, by linarith⟩

/-- **Appendix A (`p ≥ 0` extinction impossibility)**: when $p \ge 0$, $\delta = 0$, $S(0) > 0$,
$I(0) > 0$, $R(0) \ge 0$, and $S(0) + I(0) + R(0) = 1$, the active adopter fraction remains strictly
positive for all $t \ge 0$, so $T_* = \top$. -/
theorem IsRescaledTrendSol.extinctionTimeEReal_eq_top_of_nonneg {m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ}
    {S I R : ℝ → ℝ} (h : IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R)
    (hp : 0 ≤ p) (hδ : δ = 0) (hm₁ : 0 < m₁) (hm₃ : 0 < m₃)
    (hS0 : 0 < S 0) (hI0 : 0 < I 0) (hR0 : 0 ≤ R 0) (hinit : S 0 + I 0 + R 0 = 1) :
    extinctionTimeEReal I = ⊤ := by
  by_contra hne_top
  have hlt_top : extinctionTimeEReal I < ⊤ := lt_top_iff_ne_top.mpr hne_top
  have hT_pos_ereal : 0 < extinctionTimeEReal I :=
    pos_extinctionTimeEReal_of_continuousWithinAt h.continuousWithinAt_zero.2.1 hI0.ne'
  let T : ℝ := extinctionTime I
  have hext : extinctionTimeEReal I = (T : EReal) := (coe_extinctionTime_of_lt_top hlt_top).symm
  have hT : 0 < T := by
    apply EReal.coe_pos.mp
    rw [← hext]
    exact hT_pos_ereal
  obtain ⟨_, hcI, _, hIT⟩ := h.terminal_extinction T hT hext
  obtain ⟨hpos_all, _⟩ := h.positivity_of_nonneg_R0 hδ hm₁ hm₃ hS0 hI0 hR0
  have hbounds : ∀ t ∈ Set.Ico 0 T, 0 < S t ∧ 0 < I t ∧ I t ≤ 1 := by
    intro t ht
    have hhor : t ∈ horizonSet (extinctionTimeEReal I) := by
      rw [hext, horizonSet_coe]
      exact ht
    obtain ⟨hSt, hIt, hRt⟩ := hpos_all t hhor
    have hsum := h.sum_eq_one hinit hhor
    exact ⟨hSt, hIt, by linarith⟩
  have hpre_bound : ∀ b : ℝ, 0 ≤ b → b ≤ T →
      (b : EReal) ≤ transitionTimeEReal I (extinctionTimeEReal I) →
      I 0 * Real.exp (-m₃ * b) ≤ I b := by
    intro b hb0 hbT hbtStar
    have h_eq : I 0 * Real.exp (-m₃ * (b - 0)) ≤ I b := by
      refine ge_of_hasDerivAt_ge_mul
        (df := fun s ↦ rescaledIDrift m₁ m₂ ℓα
          (rejectionRate m₃ m₄ ℓβ p I (transitionTimeEReal I (extinctionTimeEReal I)) s)
          (S s) (I s))
        hb0 (hcI.mono (Set.Icc_subset_Icc_right hbT)) ?_ ?_ b ⟨hb0, le_rfl⟩
      · intro s hs
        have hsT : (s : EReal) < extinctionTimeEReal I := by
          rw [hext]
          exact EReal.coe_lt_coe_iff.mpr (hs.2.trans_le hbT)
        exact h.hasDerivAt_I hs.1 hsT
      · intro s hs
        obtain ⟨hSs, hIs, _⟩ := hbounds s ⟨hs.1.le, hs.2.trans_le hbT⟩
        have hstStar : (s : EReal) ≤ transitionTimeEReal I (extinctionTimeEReal I) :=
          (EReal.coe_le_coe_iff.mpr hs.2.le).trans hbtStar
        rw [rescaledIDrift_apply, rejectionRate_of_le hstStar]
        have hα : 0 ≤ adoptionRate m₁ m₂ ℓα (I s) * I s * S s :=
          mul_nonneg (mul_nonneg (adoptionRate_nonneg hm₁.le) hIs.le) hSs.le
        have hβ : preRejectionRate m₃ m₄ ℓβ (I s) * I s ≤ m₃ * I s :=
          mul_le_mul_of_nonneg_right (preRejectionRate_le hm₃.le) hIs.le
        linarith
    simpa using h_eq
  rcases le_or_gt (T : EReal) (transitionTimeEReal I (extinctionTimeEReal I)) with hT_le | hT_gt
  · have hlow := hpre_bound T hT.le le_rfl hT_le
    rw [hIT] at hlow
    exact (mul_pos hI0 (Real.exp_pos _)).not_ge hlow
  · have htStar_lt_top : transitionTimeEReal I (extinctionTimeEReal I) < ⊤ :=
      hT_gt.trans (EReal.coe_lt_top T)
    have hcoe := coe_transitionTime_of_lt_top htStar_lt_top
    let ts : ℝ := transitionTime I (extinctionTimeEReal I)
    have hts_nonneg : 0 ≤ ts := by
      apply EReal.coe_nonneg.mp
      rw [hcoe]
      exact nonneg_transitionTimeEReal I (extinctionTimeEReal I)
    have hts_lt_T : ts < T := by
      apply EReal.coe_lt_coe_iff.mp
      rw [hcoe]
      exact hT_gt
    have hts_eq : transitionTimeEReal I (extinctionTimeEReal I) = (ts : EReal) := hcoe.symm
    have hIts_pos : 0 < I ts := (hbounds ts ⟨hts_nonneg, hts_lt_T⟩).2.1
    let CStar : ℝ := transitionConst m₃ m₄ ℓβ p (I ts)
    have hCStar_pos : 0 < CStar := transitionConst_pos hm₃ hIts_pos
    have hpost_bound : I ts * Real.exp (-CStar * (T - ts)) ≤ I T := by
      refine ge_of_hasDerivAt_ge_mul
        (df := fun s ↦ adoptionRate m₁ m₂ ℓα (I s) * I s * S s - CStar * (I s) ^ (p + 1))
        hts_lt_T.le (hcI.mono (Set.Icc_subset_Icc_left hts_nonneg)) ?_ ?_ T ⟨hts_lt_T.le, le_rfl⟩
      · intro s hs
        have hsT : (s : EReal) < extinctionTimeEReal I := by
          rw [hext]
          exact EReal.coe_lt_coe_iff.mpr hs.2
        have hIs : 0 < I s := (hbounds s ⟨hts_nonneg.trans hs.1.le, hs.2⟩).2.1
        exact h.hasDerivAt_I_postTransition hts_eq hs.1 hsT hIs
      · intro s hs
        obtain ⟨hSs, hIs, hIs_le⟩ := hbounds s ⟨hts_nonneg.trans hs.1.le, hs.2⟩
        have hα : 0 ≤ adoptionRate m₁ m₂ ℓα (I s) * I s * S s :=
          mul_nonneg (mul_nonneg (adoptionRate_nonneg hm₁.le) hIs.le) hSs.le
        have hrpow : (I s) ^ (p + 1) ≤ I s := by
          have h1 := Real.rpow_le_rpow_of_exponent_ge hIs hIs_le (by linarith : (1 : ℝ) ≤ p + 1)
          rwa [Real.rpow_one] at h1
        have hmul : CStar * (I s) ^ (p + 1) ≤ CStar * I s :=
          mul_le_mul_of_nonneg_left hrpow hCStar_pos.le
        linarith
    rw [hIT] at hpost_bound
    exact (mul_pos hIts_pos (Real.exp_pos _)).not_ge hpost_bound

/-! ### Lemma 3.3 and Appendix B: Finiteness of the Peak Transition Time $t_*$ -/

/-- **Lemma 3.3 and Appendix B**: when $\delta = 0$, $\ell_\alpha = \ell_\beta
= 0$, $S(0) > 0$, $I(0) > 0$, $R(0) \ge 0$, $S(0) + I(0) + R(0) = 1$, and $m_1 S(0) > 2 m_3$,
the peak transition time $t_*$ is finite and strictly positive ($0 < t_* < T_*$), $I'(t) > 0$ on
$(0, t_*)$ (with positive right-derivative at $0$), $I'(t_*) = 0$, $I(0) < I(t_*)$, and
$\alpha(I(t_*)) S(t_*) = \beta_{\mathrm{pre}}(I(t_*))$. -/
theorem IsRescaledTrendSol.exists_finite_transitionTime {m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ}
    {S I R : ℝ → ℝ} (h : IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R)
    (hδ : δ = 0) (hℓα : ℓα = 0) (hℓβ : ℓβ = 0)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃) (hm₄ : 0 < m₄)
    (hS0 : 0 < S 0) (hI0 : 0 < I 0) (hR0 : 0 ≤ R 0) (hinit : S 0 + I 0 + R 0 = 1)
    (hcond : 2 * m₃ < m₁ * S 0) :
    ∃ ts : ℝ,
      0 < ts ∧
      (ts : EReal) < extinctionTimeEReal I ∧
      transitionTimeEReal I (extinctionTimeEReal I) = (ts : EReal) ∧
      transitionTime I (extinctionTimeEReal I) = ts ∧
      0 < rescaledIDrift m₁ m₂ ℓα (preRejectionRate m₃ m₄ ℓβ (I 0)) (S 0) (I 0) ∧
      (∀ t ∈ Set.Ioo 0 ts, 0 < deriv I t) ∧
      deriv I ts = 0 ∧
      I 0 < I ts ∧
      adoptionRate m₁ m₂ 0 (I ts) * S ts = preRejectionRate m₃ m₄ 0 (I ts) := by
  let TStar : EReal := extinctionTimeEReal I
  have hTStar_pos : 0 < TStar :=
    pos_extinctionTimeEReal_of_continuousWithinAt h.continuousWithinAt_zero.2.1 hI0.ne'
  obtain ⟨hpos_all, _⟩ := h.positivity_of_nonneg_R0 hδ hm₁ hm₃ hS0 hI0 hR0
  let g : ℝ → ℝ := fun t ↦
    (adoptionRate m₁ m₂ 0 (I t) * S t - preRejectionRate m₃ m₄ 0 (I t)) * I t
  have hg_cont : ∀ T : ℝ, (T : EReal) ≤ TStar → ContinuousOn g (Set.Icc 0 T) := by
    intro T hT
    obtain ⟨hcS, hcI, _⟩ := h.continuousOn_Icc hT
    have hcα : ContinuousOn (fun t ↦ adoptionRate m₁ m₂ 0 (I t)) (Set.Icc 0 T) :=
      (continuous_adoptionRate m₁ m₂ 0).comp_continuousOn hcI
    have hcβ : ContinuousOn (fun t ↦ preRejectionRate m₃ m₄ 0 (I t)) (Set.Icc 0 T) :=
      (continuous_preRejectionRate m₃ m₄ 0).comp_continuousOn hcI
    exact ((hcα.mul hcS).sub hcβ).mul hcI
  have hg0 : 0 < g 0 := by
    dsimp [g]
    have hα0 : m₁ / 2 < adoptionRate m₁ m₂ 0 (I 0) := half_lt_adoptionRate hm₁ hm₂ hI0
    have hβ0 : preRejectionRate m₃ m₄ 0 (I 0) < m₃ := preRejectionRate_lt hm₃
    have hmul : (m₁ / 2) * S 0 < adoptionRate m₁ m₂ 0 (I 0) * S 0 :=
      mul_lt_mul_of_pos_right hα0 hS0
    exact mul_pos (by linarith) hI0
  have hdrift0 : 0 < rescaledIDrift m₁ m₂ ℓα (preRejectionRate m₃ m₄ ℓβ (I 0)) (S 0) (I 0) := by
    rw [rescaledIDrift_apply, hℓα, hℓβ]
    convert hg0 using 1
    ring
  have hne_empty : (transitionSetOn I TStar).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    have htStar_top : transitionTimeEReal I (extinctionTimeEReal I) = ⊤ :=
      transitionTimeEReal_eq_top_iff.mpr hemp
    have hderiv_all : ∀ t : ℝ, 0 < t → (t : EReal) < TStar →
        HasDerivAt I (g t) t ∧ 0 < deriv I t := by
      intro t ht0 htT
      have hd := h.hasDerivAt_I ht0 htT
      rw [htStar_top, rejectionRate_top, rescaledIDrift_apply, hℓα, hℓβ] at hd
      have hd' : HasDerivAt I (g t) t := by
        convert hd using 1
        dsimp [g]
        ring
      have hne0 : deriv I t ≠ 0 := by
        intro h0
        exact hemp.subset ⟨ht0, htT, h0⟩
      have hg_pos : 0 < g t := by
        by_contra hle
        push Not at hle
        have hlt : g t < 0 := lt_of_le_of_ne hle (by rwa [hd'.deriv] at hne0)
        obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' ht0.le (hg_cont t htT.le) ⟨hlt.le, hg0.le⟩
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · exact hg0.ne' hgs
        · have hs_deriv := h.hasDerivAt_I hs0 ((EReal.coe_le_coe_iff.mpr hs.2).trans_lt htT)
          rw [htStar_top, rejectionRate_top, rescaledIDrift_apply, hℓα, hℓβ] at hs_deriv
          have hds0 : deriv I s = 0 := by
            rw [hs_deriv.deriv]
            calc
              adoptionRate m₁ m₂ 0 (I s) * I s * S s - preRejectionRate m₃ m₄ 0 (I s) * I s
                = g s := by dsimp [g]; ring
              _ = 0 := hgs
          exact hemp.subset ⟨hs0, (EReal.coe_le_coe_iff.mpr hs.2).trans_lt htT, hds0⟩
      rw [hd'.deriv]
      exact ⟨hd', hg_pos⟩
    have hI_ge_I0 : ∀ t ∈ horizonSet TStar, I 0 ≤ I t := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · exact le_rfl
      · obtain ⟨_, hcI, _⟩ := h.continuousOn_Icc ht.2.le
        have hI_pos' : ∀ s ∈ interior (Set.Icc 0 t), 0 < deriv I s := by
          rw [interior_Icc]
          exact fun s hs ↦
            (hderiv_all s hs.1 ((EReal.coe_le_coe_iff.mpr hs.2.le).trans_lt ht.2)).2
        exact (((strictMonoOn_of_deriv_pos (convex_Icc 0 t) hcI hI_pos').lt_iff_lt
          ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩).mpr ht0).le
    have hTStar_top : extinctionTimeEReal I = ⊤ := by
      by_contra hne_T
      have hlt_T : extinctionTimeEReal I < ⊤ := lt_top_iff_ne_top.mpr hne_T
      let T : ℝ := extinctionTime I
      have hext : extinctionTimeEReal I = (T : EReal) := (coe_extinctionTime_of_lt_top hlt_T).symm
      have hT : 0 < T := by
        apply EReal.coe_pos.mp
        rw [← hext]
        exact hTStar_pos
      obtain ⟨_, hcI, _, hIT⟩ := h.terminal_extinction T hT hext
      have hclos : T ∈ closure (Set.Ico 0 T) := by
        rw [closure_Ico hT.ne]
        exact ⟨hT.le, le_rfl⟩
      have hclosed_ge : IsClosed (Set.Icc 0 T ∩ I ⁻¹' Set.Ici (I 0)) :=
        hcI.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hle_T : I 0 ≤ I T :=
        (hclosed_ge.closure_subset_iff.mpr
          (fun (s : ℝ) (hs : s ∈ Set.Ico 0 T) ↦ ⟨⟨hs.1, hs.2.le⟩, hI_ge_I0 s (by
            change s ∈ horizonSet (extinctionTimeEReal I)
            rw [hext, horizonSet_coe]
            exact hs)⟩) hclos).2
      rw [hIT] at hle_T
      exact hI0.not_ge hle_T
    let c : ℝ := (m₁ / 2) * I 0
    have hc_pos : 0 < c := mul_pos (half_pos hm₁) hI0
    let T : ℝ := max 1 ((Real.log (4 * m₁ * S 0 / m₃) + 1) / c)
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hS_upper : S T ≤ S 0 * Real.exp (-c * T) := by
      have h_eq : S T ≤ S 0 * Real.exp (-c * (T - 0)) := by
        refine le_of_hasDerivAt_le_mul
          (df := fun s ↦ -adoptionRate m₁ m₂ 0 (I s) * I s * S s)
          hT_pos.le (h.continuousOn_Icc (by rw [hTStar_top]; exact le_top)).1 ?_ ?_
          T ⟨hT_pos.le, le_rfl⟩
        · intro s hs
          have hd := h.hasDerivAt_S hs.1 (by rw [hTStar_top]; exact EReal.coe_lt_top s)
          rw [rescaledSDrift_apply, hδ, hℓα, zero_mul, add_zero] at hd
          exact hd
        · intro s hs
          have hs_hor : s ∈ horizonSet TStar := by
            change s ∈ horizonSet (extinctionTimeEReal I)
            rw [hTStar_top, horizonSet_top]
            exact hs.1.le
          obtain ⟨hSs, _, _⟩ := hpos_all s hs_hor
          have hIs : I 0 ≤ I s := hI_ge_I0 s hs_hor
          have hα : m₁ / 2 ≤ adoptionRate m₁ m₂ 0 (I s) :=
            (half_lt_adoptionRate hm₁ hm₂ hI0).le.trans
              (monotone_adoptionRate hm₁.le hm₂.le hIs)
          have hprod : c ≤ adoptionRate m₁ m₂ 0 (I s) * I s :=
            mul_le_mul hα hIs hI0.le (adoptionRate_nonneg hm₁.le)
          have hmul := mul_le_mul_of_nonneg_right hprod hSs.le
          dsimp [c] at hmul ⊢
          linarith
      simpa using h_eq
    have hST_small : S T < m₃ / (4 * m₁) := by
      have hlog_le : Real.log (4 * m₁ * S 0 / m₃) + 1 ≤ c * T := by
        have hmax : (Real.log (4 * m₁ * S 0 / m₃) + 1) / c ≤ T := le_max_right _ _
        exact (div_le_iff₀' hc_pos).mp hmax
      have harg_pos : 0 < 4 * m₁ * S 0 / m₃ := by positivity
      have hexp_gt : 4 * m₁ * S 0 / m₃ < Real.exp (c * T) := by
        rw [← Real.log_lt_iff_lt_exp harg_pos]
        linarith
      have hexp_neg : Real.exp (-c * T) < m₃ / (4 * m₁ * S 0) := by
        rw [show -c * T = -(c * T) by ring, Real.exp_neg]
        have hinv := inv_lt_inv₀ (Real.exp_pos (c * T)) harg_pos |>.mpr hexp_gt
        rwa [inv_div] at hinv
      calc
        S T ≤ S 0 * Real.exp (-c * T) := hS_upper
        _ < S 0 * (m₃ / (4 * m₁ * S 0)) := mul_lt_mul_of_pos_left hexp_neg hS0
        _ = m₃ / (4 * m₁) := by field_simp
    have hT_hor : T ∈ horizonSet TStar := by
      change T ∈ horizonSet (extinctionTimeEReal I)
      rw [hTStar_top, horizonSet_top]
      exact hT_pos.le
    have hIT_ge : I 0 ≤ I T := hI_ge_I0 T hT_hor
    have hIT_pos : 0 < I T := hI0.trans_le hIT_ge
    have hST_pos : 0 < S T := (hpos_all T hT_hor).1
    have hαT : adoptionRate m₁ m₂ 0 (I T) < m₁ := adoptionRate_lt hm₁
    have hβT : m₃ / 2 < preRejectionRate m₃ m₄ 0 (I T) := half_lt_preRejectionRate hm₃ hm₄ hIT_pos
    have hgT_neg : g T < 0 := by
      dsimp [g]
      have hmul : adoptionRate m₁ m₂ 0 (I T) * S T < m₁ * (m₃ / (4 * m₁)) :=
        mul_lt_mul'' hαT hST_small (adoptionRate_nonneg hm₁.le) hST_pos.le
      have hsimp : m₁ * (m₃ / (4 * m₁)) = m₃ / 4 := by field_simp
      exact mul_neg_of_neg_of_pos (by linarith) hIT_pos
    obtain ⟨hdT, hderivT_pos⟩ := hderiv_all T hT_pos
      (by change (T : EReal) < extinctionTimeEReal I; rw [hTStar_top]; exact EReal.coe_lt_top T)
    rw [hdT.deriv] at hderivT_pos
    exact hderivT_pos.not_gt hgT_neg
  let ts : ℝ := transitionTime I TStar
  have hcoe : (ts : EReal) = transitionTimeEReal I (extinctionTimeEReal I) :=
    (coe_transitionTime_of_nonempty hne_empty).1
  have hts_nonneg : 0 ≤ ts := (coe_transitionTime_of_nonempty hne_empty).2
  have hts_lt_TStar : (ts : EReal) < extinctionTimeEReal I := by
    rw [hcoe]
    exact transitionTimeEReal_lt_horizon_of_nonempty hne_empty
  have hts_pos : 0 < ts := by
    refine lt_of_le_of_ne hts_nonneg ?_
    intro hts0
    have hts_eq0 : ts = 0 := hts0.symm
    have hclos : (0 : ℝ) ∈ closure (transitionSetOn I TStar) := by
      rw [← hts_eq0]
      exact csInf_mem_closure hne_empty (bddBelow_transitionSetOn I TStar)
    obtain ⟨t₁, ht₁⟩ := hne_empty
    let rhs0 : ℝ → ℝ := fun t ↦
      adoptionRate m₁ m₂ 0 (I t) * I t * S t - rejectionRate m₃ m₄ 0 p I ((0 : ℝ) : EReal) t * I t
    have hcI0 : ContinuousWithinAt I (Set.Ici 0) 0 := h.continuousWithinAt_zero.2.1
    have hcS0 : ContinuousWithinAt S (Set.Ici 0) 0 := h.continuousWithinAt_zero.1
    have hcβ0 : ContinuousWithinAt (rejectionRate m₃ m₄ 0 p I ((0 : ℝ) : EReal)) (Set.Ici 0) 0 := by
      have hrpow : ContinuousWithinAt (fun t ↦ transitionConst m₃ m₄ 0 p (I 0) * (I t) ^ p)
          (Set.Ici 0) 0 :=
        continuousWithinAt_const.mul
          ((Real.continuousAt_rpow_const (I 0) p (Or.inl hI0.ne')).comp_continuousWithinAt hcI0)
      have hval : rejectionRate m₃ m₄ 0 p I ((0 : ℝ) : EReal) 0 =
          transitionConst m₃ m₄ 0 p (I 0) * (I 0) ^ p := by
        rw [rejectionRate_coe_self m₃ m₄ 0 p I 0, transitionConst_mul_rpow hI0]
      refine hrpow.congr (fun t ht ↦ ?_) hval
      rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hlt
      · exact hval
      · exact rejectionRate_of_gt_coe hlt
    have hrhs0_cont : ContinuousWithinAt rhs0 (Set.Ici 0) 0 := by
      have hcα0 : ContinuousWithinAt (fun t ↦ adoptionRate m₁ m₂ 0 (I t)) (Set.Ici 0) 0 :=
        (continuous_adoptionRate m₁ m₂ 0).continuousAt.comp_continuousWithinAt hcI0
      exact ((hcα0.mul hcI0).mul hcS0).sub (hcβ0.mul hcI0)
    have hrhs0_0 : 0 < rhs0 0 := by
      dsimp [rhs0]
      rw [← EReal.coe_zero, rejectionRate_coe_self m₃ m₄ 0 p I 0]
      convert hg0 using 1
      dsimp [g]
      ring
    have hrhs0_nhds : {t : ℝ | 0 < rhs0 t} ∈ 𝓝[Set.Ici 0] 0 :=
      (hrhs0_cont.tendsto).eventually (isOpen_lt continuous_const continuous_id |>.mem_nhds hrhs0_0)
    obtain ⟨δ₀, hδ₀, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hrhs0_nhds
    let r : ℝ := min (δ₀ / 2) (t₁ / 2)
    have hr_pos : 0 < r := lt_min (half_pos hδ₀) (half_pos ht₁.1)
    obtain ⟨t, ht_r, ht_mem⟩ := mem_closure_iff_nhds.mp hclos _ (Iio_mem_nhds hr_pos)
    have ht_ball : t ∈ Metric.ball (0 : ℝ) δ₀ ∩ Set.Ici 0 := by
      refine ⟨?_, ht_mem.1.le⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_mem.1]
      exact lt_of_lt_of_le ht_r ((min_le_left _ _).trans (half_lt_self hδ₀).le)
    have hrhs0_pos : 0 < rhs0 t := hsub ht_ball
    have hdt := h.hasDerivAt_I ht_mem.1 ht_mem.2.1
    rw [rescaledIDrift_apply, hℓα, hℓβ, ← hcoe, hts_eq0] at hdt
    have hdt0 : deriv I t = 0 := ht_mem.2.2
    rw [hdt.deriv] at hdt0
    exact hrhs0_pos.ne' hdt0
  have hts_hor : ts ∈ horizonSet (extinctionTimeEReal I) := ⟨hts_pos.le, hts_lt_TStar⟩
  have hIts_pos : 0 < I ts := (hpos_all ts hts_hor).2.1
  have hderiv_cont : ContinuousAt (deriv I) ts := by
    obtain ⟨t₂, hts_t₂, ht₂_TStar⟩ : ∃ t₂ : ℝ, ts < t₂ ∧ (t₂ : EReal) < extinctionTimeEReal I := by
      induction hT : extinctionTimeEReal I with
      | bot =>
        rw [hT] at hts_lt_TStar
        exact (not_lt_bot hts_lt_TStar).elim
      | coe T =>
        rw [hT] at hts_lt_TStar
        have hts_T : ts < T := EReal.coe_lt_coe_iff.mp hts_lt_TStar
        refine ⟨(ts + T) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      | top => exact ⟨ts + 1, by linarith, EReal.coe_lt_top _⟩
    let rhs : ℝ → ℝ := fun t ↦
      adoptionRate m₁ m₂ 0 (I t) * I t * S t - rejectionRate m₃ m₄ 0 p I (ts : EReal) t * I t
    have hcont_rhs : ContinuousAt rhs ts := by
      have hcI_ts : ContinuousAt I ts :=
        (h.hasDerivAt_I hts_pos hts_lt_TStar).continuousAt
      have hcS_ts : ContinuousAt S ts :=
        (h.hasDerivAt_S hts_pos hts_lt_TStar).continuousAt
      have hcα : ContinuousAt (fun t ↦ adoptionRate m₁ m₂ 0 (I t)) ts :=
        (continuous_adoptionRate m₁ m₂ 0).continuousAt.comp hcI_ts
      have hcβ : ContinuousAt (rejectionRate m₃ m₄ 0 p I (ts : EReal)) ts :=
        continuousAt_rejectionRate_coe hcI_ts hIts_pos
      exact ((hcα.mul hcI_ts).mul hcS_ts).sub (hcβ.mul hcI_ts)
    refine hcont_rhs.congr ?_
    filter_upwards [Ioo_mem_nhds hts_pos hts_t₂] with t ht
    have hd := h.hasDerivAt_I ht.1 ((EReal.coe_lt_coe_iff.mpr ht.2).trans ht₂_TStar)
    rw [rescaledIDrift_apply, hℓα, hℓβ, ← hcoe] at hd
    exact hd.deriv.symm
  have hd_ts : deriv I ts = 0 := deriv_eq_zero_at_transitionTime hcoe.symm hderiv_cont
  have hd_ioo : ∀ t ∈ Set.Ioo 0 ts, 0 < deriv I t := by
    intro t ht
    have htT : (t : EReal) < extinctionTimeEReal I :=
      (EReal.coe_lt_coe_iff.mpr ht.2).trans hts_lt_TStar
    have hlt_tStar : (t : EReal) < transitionTimeEReal I (extinctionTimeEReal I) := by
      rw [← hcoe]
      exact EReal.coe_lt_coe_iff.mpr ht.2
    have hne0 : deriv I t ≠ 0 := deriv_ne_zero_of_lt_transitionTimeEReal ht.1 htT hlt_tStar
    have hd := h.hasDerivAt_I ht.1 htT
    rw [rejectionRate_of_le hlt_tStar.le, rescaledIDrift_apply, hℓα, hℓβ] at hd
    have hdeq : deriv I t = g t := by
      rw [hd.deriv]
      dsimp [g]
      ring
    rw [hdeq] at hne0 ⊢
    by_contra hle
    push Not at hle
    have hlt : g t < 0 := lt_of_le_of_ne hle hne0
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' ht.1.le (hg_cont t htT.le) ⟨hlt.le, hg0.le⟩
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · exact hg0.ne' hgs
    · have hs_lt_ts : s < ts := hs.2.trans_lt ht.2
      have hsT : (s : EReal) < extinctionTimeEReal I :=
        (EReal.coe_lt_coe_iff.mpr hs_lt_ts).trans hts_lt_TStar
      have hs_lt_tStar : (s : EReal) < transitionTimeEReal I (extinctionTimeEReal I) := by
        rw [← hcoe]
        exact EReal.coe_lt_coe_iff.mpr hs_lt_ts
      have hds := h.hasDerivAt_I hs0 hsT
      rw [rejectionRate_of_le hs_lt_tStar.le, rescaledIDrift_apply, hℓα, hℓβ] at hds
      have hds0 : deriv I s = 0 := by
        rw [hds.deriv]
        calc
          adoptionRate m₁ m₂ 0 (I s) * I s * S s - preRejectionRate m₃ m₄ 0 (I s) * I s
            = g s := by dsimp [g]; ring
          _ = 0 := hgs
      exact deriv_ne_zero_of_lt_transitionTimeEReal hs0 hsT hs_lt_tStar hds0
  have hI_lt_Its : I 0 < I ts := by
    obtain ⟨_, hcI, _⟩ := h.continuousOn_Icc hts_lt_TStar.le
    have hI_pos' : ∀ t ∈ interior (Set.Icc 0 ts), 0 < deriv I t := by
      rw [interior_Icc]
      exact hd_ioo
    exact ((strictMonoOn_of_deriv_pos (convex_Icc 0 ts) hcI hI_pos').lt_iff_lt
      ⟨le_rfl, hts_pos.le⟩ ⟨hts_pos.le, le_rfl⟩).mpr hts_pos
  have hbalance : adoptionRate m₁ m₂ 0 (I ts) * S ts = preRejectionRate m₃ m₄ 0 (I ts) := by
    have hd := h.hasDerivAt_I hts_pos hts_lt_TStar
    rw [← hcoe, rejectionRate_coe_self, rescaledIDrift_apply, hℓα, hℓβ] at hd
    rw [hd.deriv] at hd_ts
    have hsub0 :
        (adoptionRate m₁ m₂ 0 (I ts) * S ts - preRejectionRate m₃ m₄ 0 (I ts)) * I ts = 0 := by
      linarith
    rcases mul_eq_zero.mp hsub0 with hzero | hI0_ts
    · exact sub_eq_zero.mp hzero
    · exact absurd hI0_ts hIts_pos.ne'
  exact ⟨ts, hts_pos, hts_lt_TStar, hcoe.symm, rfl, hdrift0, hd_ioo, hd_ts, hI_lt_Its, hbalance⟩

/-- Literal $R(0) = 0$ specialization of Lemma 3.3. -/
theorem IsRescaledTrendSol.exists_finite_transitionTime_of_R_zero {m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ}
    {S I R : ℝ → ℝ} (h : IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R)
    (hδ : δ = 0) (hℓα : ℓα = 0) (hℓβ : ℓβ = 0)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃) (hm₄ : 0 < m₄)
    (hS0 : 0 < S 0) (hI0 : 0 < I 0) (hR0 : R 0 = 0) (hinit : S 0 + I 0 + R 0 = 1)
    (hcond : 2 * m₃ < m₁ * S 0) :
    ∃ ts : ℝ,
      0 < ts ∧
      (ts : EReal) < extinctionTimeEReal I ∧
      transitionTimeEReal I (extinctionTimeEReal I) = (ts : EReal) ∧
      transitionTime I (extinctionTimeEReal I) = ts ∧
      0 < rescaledIDrift m₁ m₂ ℓα (preRejectionRate m₃ m₄ ℓβ (I 0)) (S 0) (I 0) ∧
      (∀ t ∈ Set.Ioo 0 ts, 0 < deriv I t) ∧
      deriv I ts = 0 ∧
      I 0 < I ts ∧
      adoptionRate m₁ m₂ 0 (I ts) * S ts = preRejectionRate m₃ m₄ 0 (I ts) :=
  h.exists_finite_transitionTime hδ hℓα hℓβ hm₁ hm₂ hm₃ hm₄ hS0 hI0 hR0.ge hinit hcond

/-! ### Lemma 3.4 and Appendix C: Post-Transition Smallness for $p < 0$ -/

/-- **Lemma 3.4 and Appendix C**: when $p < 0$, $\delta = 0$,
$\ell_\alpha = \ell_\beta = 0$, $S(0), I(0), R(0) > 0$, $S(0) + I(0) + R(0) = 1$, and
$m_1 S(0) > 2 m_3$, there exists $\tau \in (t_*, T_*)$ with $I(\tau) = (C_* / (2 m_1))^{-1/p}$
such that for every $t \in [\tau, T_*)$,
$$I(t) \le \left(\frac{C_*}{2 m_1}\right)^{-1/p} \quad\text{and}\quad
I(t) \le \frac{C_*}{2 m_1} I(t)^{p+1}.$$ -/
theorem IsRescaledTrendSol.exists_postTransition_smallness {m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ}
    {S I R : ℝ → ℝ} (h : IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R)
    (hp : p < 0) (hδ : δ = 0) (hℓα : ℓα = 0) (hℓβ : ℓβ = 0)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃) (hm₄ : 0 < m₄)
    (hS0 : 0 < S 0) (hI0 : 0 < I 0) (hR0 : 0 < R 0) (hinit : S 0 + I 0 + R 0 = 1)
    (hcond : 2 * m₃ < m₁ * S 0) :
    let ts := transitionTime I (extinctionTimeEReal I)
    let CStar := transitionConst m₃ m₄ 0 p (I ts)
    ∃ τ : ℝ,
      ts < τ ∧
      (τ : EReal) < extinctionTimeEReal I ∧
      I τ = (CStar / (2 * m₁)) ^ (-1 / p) ∧
      ∀ t : ℝ, τ ≤ t → (t : EReal) < extinctionTimeEReal I →
        I t ≤ (CStar / (2 * m₁)) ^ (-1 / p) ∧
        I t ≤ (CStar / (2 * m₁)) * (I t) ^ (p + 1) := by
  let TStar : EReal := extinctionTimeEReal I
  obtain ⟨ts, hts_pos, hts_lt_TStar, hts_ereal, hts_def, _, _, _, _, _⟩ :=
    h.exists_finite_transitionTime hδ hℓα hℓβ hm₁ hm₂ hm₃ hm₄ hS0 hI0 hR0.le hinit hcond
  have hpos_bounds : ∀ t ∈ horizonSet TStar,
      0 < S t ∧ S t < 1 ∧ 0 < I t ∧ I t < 1 ∧ 0 < R t ∧ R t < 1 :=
    fun t ht ↦ h.positivity_of_init_pos hδ hm₁ hm₃ hS0 hI0 hR0 hinit ht
  have hts_hor : ts ∈ horizonSet TStar := ⟨hts_pos.le, hts_lt_TStar⟩
  obtain ⟨hSts_pos, _, hIts_pos, hIts_lt_one, _, _⟩ := hpos_bounds ts hts_hor
  let CStar : ℝ := transitionConst m₃ m₄ 0 p (I ts)
  have hCStar_pos : 0 < CStar := transitionConst_pos hm₃ hIts_pos
  let target : ℝ := (CStar / (2 * m₁)) ^ (-1 / p)
  have htarget_pos : 0 < target := Real.rpow_pos_of_pos (by positivity) _
  have htarget_lt_Its : target < I ts := by
    have hS0_lt_one : S 0 < 1 := by linarith
    have hm3_lt_2m1 : m₃ < 2 * m₁ := by nlinarith
    have hC_lt : CStar < m₃ * (I ts) ^ (-p) :=
      mul_lt_mul_of_pos_right (preRejectionRate_lt hm₃) (Real.rpow_pos_of_pos hIts_pos (-p))
    have hdiv_lt : CStar / (2 * m₁) < (I ts) ^ (-p) := by
      have h1 : CStar / (2 * m₁) < (m₃ / (2 * m₁)) * (I ts) ^ (-p) := by
        calc
          CStar / (2 * m₁) < (m₃ * (I ts) ^ (-p)) / (2 * m₁) :=
            div_lt_div_of_pos_right hC_lt (by positivity)
          _ = (m₃ / (2 * m₁)) * (I ts) ^ (-p) := by ring
      have h2 : m₃ / (2 * m₁) < 1 := (div_lt_one (by positivity)).mpr hm3_lt_2m1
      calc
        CStar / (2 * m₁) < (m₃ / (2 * m₁)) * (I ts) ^ (-p) := h1
        _ < 1 * (I ts) ^ (-p) :=
          mul_lt_mul_of_pos_right h2 (Real.rpow_pos_of_pos hIts_pos (-p))
        _ = (I ts) ^ (-p) := one_mul _
    have hexp_pos : 0 < -1 / p := div_pos_of_neg_of_neg (by norm_num) hp
    have hrpow_lt := Real.rpow_lt_rpow (by positivity) hdiv_lt hexp_pos
    rw [← Real.rpow_mul hIts_pos.le,
      show (-p) * (-1 / p) = 1 by field_simp [hp.ne], Real.rpow_one] at hrpow_lt
    exact hrpow_lt
  have hclaim : ∃ t₁ : ℝ, ts < t₁ ∧ (t₁ : EReal) < TStar ∧ I t₁ < target := by
    rcases lt_or_eq_of_le (le_top : extinctionTimeEReal I ≤ ⊤) with hlt_top | htop
    · let T : ℝ := extinctionTime I
      have hext : extinctionTimeEReal I = (T : EReal) := (coe_extinctionTime_of_lt_top hlt_top).symm
      have hT : 0 < T := by
        apply EReal.coe_pos.mp
        rw [← hext]
        exact (EReal.coe_pos.mpr hts_pos).trans hts_lt_TStar
      have hts_lt_T : ts < T := by
        apply EReal.coe_lt_coe_iff.mp
        rw [← hext]
        exact hts_lt_TStar
      obtain ⟨_, hcI, _, hIT⟩ := h.terminal_extinction T hT hext
      have hhalf_pos : 0 < target / 2 := half_pos htarget_pos
      have hhalf_lt : target / 2 < I ts := (half_lt_self htarget_pos).trans htarget_lt_Its
      obtain ⟨t₁, ht₁_mem, hIt₁⟩ := intermediate_value_Icc' hts_lt_T.le
        (hcI.mono (Set.Icc_subset_Icc_left hts_pos.le))
        ⟨by rw [hIT]; exact hhalf_pos.le, hhalf_lt.le⟩
      have hts_lt_t₁ : ts < t₁ := by
        refine lt_of_le_of_ne ht₁_mem.1 ?_
        rintro rfl
        linarith
      have ht₁_lt_T : t₁ < T := by
        refine lt_of_le_of_ne ht₁_mem.2 ?_
        rintro rfl
        linarith
      refine ⟨t₁, hts_lt_t₁, ?_, by linarith⟩
      change (t₁ : EReal) < extinctionTimeEReal I
      rw [hext]
      exact EReal.coe_lt_coe_iff.mpr ht₁_lt_T
    · by_contra hno
      push Not at hno
      have hge_target : ∀ t : ℝ, ts ≤ t → target ≤ I t := by
        intro t ht
        rcases eq_or_lt_of_le ht with rfl | hlt
        · exact htarget_lt_Its.le
        · exact hno t hlt
            (by change (t : EReal) < extinctionTimeEReal I; rw [htop]; exact EReal.coe_lt_top t)
      let k₁ : ℝ := (m₁ / 2) * target
      have hk₁_pos : 0 < k₁ := mul_pos (half_pos hm₁) htarget_pos
      have hS_decay : ∀ t : ℝ, ts ≤ t → S t ≤ S ts * Real.exp (-k₁ * (t - ts)) := by
        intro t ht
        refine le_of_hasDerivAt_le_mul
          (df := fun s ↦ -adoptionRate m₁ m₂ 0 (I s) * I s * S s) (k := -k₁)
          ht ((h.continuousOn_Icc (by rw [htop]; exact le_top)).1.mono
            (Set.Icc_subset_Icc_left hts_pos.le)) ?_ ?_ t ⟨ht, le_rfl⟩
        · intro s hs
          have hs_pos : 0 < s := hts_pos.trans hs.1
          have hd := h.hasDerivAt_S hs_pos (by rw [htop]; exact EReal.coe_lt_top s)
          rw [rescaledSDrift_apply, hδ, hℓα, zero_mul, add_zero] at hd
          exact hd
        · intro s hs
          have hs_hor : s ∈ horizonSet TStar := by
            change s ∈ horizonSet (extinctionTimeEReal I)
            rw [htop, horizonSet_top]
            exact (hts_pos.trans hs.1).le
          obtain ⟨hSs, _, hIs, _, _, _⟩ := hpos_bounds s hs_hor
          have hIs_ge : target ≤ I s := hge_target s hs.1.le
          have hα : m₁ / 2 ≤ adoptionRate m₁ m₂ 0 (I s) :=
            (half_lt_adoptionRate hm₁ hm₂ htarget_pos).le.trans
              (monotone_adoptionRate hm₁.le hm₂.le hIs_ge)
          have hprod : k₁ ≤ adoptionRate m₁ m₂ 0 (I s) * I s :=
            mul_le_mul hα hIs_ge htarget_pos.le (adoptionRate_nonneg hm₁.le)
          have hmul := mul_le_mul_of_nonneg_right hprod hSs.le
          dsimp [k₁] at hmul ⊢
          linarith
      let d₂ : ℝ := max 1 ((Real.log (2 * m₁ * S ts / CStar) + 1) / k₁)
      have hd₂_pos : 0 < d₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      let t₂ : ℝ := ts + d₂
      have hts_lt_t₂ : ts < t₂ := by dsimp [t₂]; linarith
      have hm1S_small : ∀ t : ℝ, t₂ ≤ t → m₁ * S t ≤ CStar / 2 := by
        intro t ht
        have hexp_mono : Real.exp (-k₁ * (t - ts)) ≤ Real.exp (-k₁ * d₂) := by
          apply Real.exp_le_exp.mpr
          have hsub : d₂ ≤ t - ts := by dsimp [t₂] at ht; linarith
          nlinarith
        have harg_pos : 0 < 2 * m₁ * S ts / CStar := by positivity
        have hexp_gt : 2 * m₁ * S ts / CStar < Real.exp (k₁ * d₂) := by
          rw [← Real.log_lt_iff_lt_exp harg_pos]
          have hmax : (Real.log (2 * m₁ * S ts / CStar) + 1) / k₁ ≤ d₂ := le_max_right _ _
          have hmul := (div_le_iff₀' hk₁_pos).mp hmax
          linarith
        have hexp_neg : Real.exp (-k₁ * d₂) < CStar / (2 * m₁ * S ts) := by
          rw [show -k₁ * d₂ = -(k₁ * d₂) by ring, Real.exp_neg]
          have hinv := inv_lt_inv₀ (Real.exp_pos (k₁ * d₂)) harg_pos |>.mpr hexp_gt
          rwa [inv_div] at hinv
        have hSt_lt : S t < CStar / (2 * m₁) := by
          calc
            S t ≤ S ts * Real.exp (-k₁ * (t - ts)) := hS_decay t (hts_lt_t₂.le.trans ht)
            _ ≤ S ts * Real.exp (-k₁ * d₂) := mul_le_mul_of_nonneg_left hexp_mono hSts_pos.le
            _ < S ts * (CStar / (2 * m₁ * S ts)) := mul_lt_mul_of_pos_left hexp_neg hSts_pos
            _ = CStar / (2 * m₁) := by field_simp
        have hmul := mul_lt_mul_of_pos_left hSt_lt hm₁
        have hsimp : m₁ * (CStar / (2 * m₁)) = CStar / 2 := by field_simp
        linarith
      have hI_decay : ∀ t : ℝ, t₂ ≤ t → I t ≤ I t₂ * Real.exp (-(CStar / 2) * (t - t₂)) := by
        intro t ht
        refine le_of_hasDerivAt_le_mul
          (df := fun s ↦ adoptionRate m₁ m₂ 0 (I s) * I s * S s - CStar * (I s) ^ (p + 1))
          ht ((h.continuousOn_Icc (by rw [htop]; exact le_top)).2.1.mono
            (Set.Icc_subset_Icc_left (hts_pos.trans hts_lt_t₂).le)) ?_ ?_ t ⟨ht, le_rfl⟩
        · intro s hs
          have hs_hor : s ∈ horizonSet TStar := by
            change s ∈ horizonSet (extinctionTimeEReal I)
            rw [htop, horizonSet_top]
            exact (hts_pos.trans (hts_lt_t₂.trans hs.1)).le
          have hIs : 0 < I s := (hpos_bounds s hs_hor).2.2.1
          have hd := h.hasDerivAt_I_postTransition hts_ereal (hts_lt_t₂.trans hs.1)
            (by rw [htop]; exact EReal.coe_lt_top s) hIs
          rw [hℓα, hℓβ] at hd
          exact hd
        · intro s hs
          have hs_hor : s ∈ horizonSet TStar := by
            change s ∈ horizonSet (extinctionTimeEReal I)
            rw [htop, horizonSet_top]
            exact (hts_pos.trans (hts_lt_t₂.trans hs.1)).le
          obtain ⟨hSs, _, hIs, hIs_lt, _, _⟩ := hpos_bounds s hs_hor
          have hα_term : adoptionRate m₁ m₂ 0 (I s) * I s * S s ≤ (CStar / 2) * I s := by
            have h1 : adoptionRate m₁ m₂ 0 (I s) * I s * S s ≤ m₁ * S s * I s := by
              have hmul := mul_le_mul_of_nonneg_right
                (@adoptionRate_le m₁ m₂ 0 (I s) hm₁.le) (mul_nonneg hIs.le hSs.le)
              linarith
            exact h1.trans (mul_le_mul_of_nonneg_right (hm1S_small s hs.1.le) hIs.le)
          have hrpow : I s ≤ (I s) ^ (p + 1) := by
            have h1 := Real.rpow_le_rpow_of_exponent_ge hIs hIs_lt.le (by linarith : p + 1 ≤ 1)
            rwa [Real.rpow_one] at h1
          have hβ_term : CStar * I s ≤ CStar * (I s) ^ (p + 1) :=
            mul_le_mul_of_nonneg_left hrpow hCStar_pos.le
          linarith
      have ht₂_hor : t₂ ∈ horizonSet TStar := by
        change t₂ ∈ horizonSet (extinctionTimeEReal I)
        rw [htop, horizonSet_top]
        exact (hts_pos.trans hts_lt_t₂).le
      have hIt₂_pos : 0 < I t₂ := (hpos_bounds t₂ ht₂_hor).2.2.1
      let d₃ : ℝ := max 1 ((Real.log (I t₂ / target) + 1) / (CStar / 2))
      have hd₃_pos : 0 < d₃ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      let t₃ : ℝ := t₂ + d₃
      have ht₂_lt_t₃ : t₂ < t₃ := by dsimp [t₃]; linarith
      have harg3_pos : 0 < I t₂ / target := div_pos hIt₂_pos htarget_pos
      have hexp3_gt : I t₂ / target < Real.exp ((CStar / 2) * d₃) := by
        rw [← Real.log_lt_iff_lt_exp harg3_pos]
        have hmax : (Real.log (I t₂ / target) + 1) / (CStar / 2) ≤ d₃ := le_max_right _ _
        have hmul := (div_le_iff₀' (half_pos hCStar_pos)).mp hmax
        linarith
      have hIt₃_lt : I t₃ < target := by
        have hsub : t₃ - t₂ = d₃ := by dsimp [t₃]; ring
        have hexp_neg : Real.exp (-(CStar / 2) * d₃) < target / I t₂ := by
          rw [show -(CStar / 2) * d₃ = -((CStar / 2) * d₃) by ring, Real.exp_neg]
          have hinv := inv_lt_inv₀ (Real.exp_pos ((CStar / 2) * d₃)) harg3_pos |>.mpr hexp3_gt
          rwa [inv_div] at hinv
        calc
          I t₃ ≤ I t₂ * Real.exp (-(CStar / 2) * (t₃ - t₂)) := hI_decay t₃ ht₂_lt_t₃.le
          _ = I t₂ * Real.exp (-(CStar / 2) * d₃) := by rw [hsub]
          _ < I t₂ * (target / I t₂) := mul_lt_mul_of_pos_left hexp_neg hIt₂_pos
          _ = target := mul_div_cancel₀ target hIt₂_pos.ne'
      exact hIt₃_lt.not_ge (hge_target t₃ (hts_lt_t₂.le.trans ht₂_lt_t₃.le))
  obtain ⟨t₁, hts_lt_t₁, ht₁_lt_TStar, hIt₁_lt⟩ := hclaim
  obtain ⟨_, hcI_t₁, _⟩ := h.continuousOn_Icc ht₁_lt_TStar.le
  obtain ⟨τ, hτ_mem, hIτ⟩ := intermediate_value_Icc' hts_lt_t₁.le
    (hcI_t₁.mono (Set.Icc_subset_Icc_left hts_pos.le)) ⟨hIt₁_lt.le, htarget_lt_Its.le⟩
  have hts_lt_τ : ts < τ := by
    refine lt_of_le_of_ne hτ_mem.1 ?_
    rintro rfl
    linarith
  have hτ_lt_TStar : (τ : EReal) < TStar :=
    (EReal.coe_le_coe_iff.mpr hτ_mem.2).trans_lt ht₁_lt_TStar
  have htarget_rpow : target ^ p = 2 * m₁ / CStar := by
    dsimp [target]
    rw [← Real.rpow_mul (by positivity),
      show (-1 / p) * p = -1 by field_simp [hp.ne], Real.rpow_neg_one, inv_div]
  have hderiv_neg_of_le : ∀ s : ℝ, ts < s → (s : EReal) < TStar → I s ≤ target →
      deriv I s ≤ -m₁ * I s := by
    intro s hts_s hs_TStar hIs_le
    have hs_hor : s ∈ horizonSet TStar := ⟨(hts_pos.trans hts_s).le, hs_TStar⟩
    obtain ⟨hSs, hSs_lt, hIs_pos, _, _, _⟩ := hpos_bounds s hs_hor
    have hd := h.hasDerivAt_I_postTransition hts_ereal hts_s hs_TStar hIs_pos
    rw [hℓα, hℓβ] at hd
    rw [hd.deriv]
    have hα_bound : adoptionRate m₁ m₂ 0 (I s) * I s * S s ≤ m₁ * I s := by
      have h1 : adoptionRate m₁ m₂ 0 (I s) * I s * S s ≤ m₁ * I s * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (adoptionRate_le hm₁.le) hIs_pos.le)
          hSs_lt.le hSs.le (mul_nonneg hm₁.le hIs_pos.le)
      linarith
    have hrpow_ge : 2 * m₁ / CStar ≤ (I s) ^ p := by
      rw [← htarget_rpow]
      exact Real.rpow_le_rpow_of_nonpos hIs_pos hIs_le hp.le
    have hC_bound : 2 * m₁ * I s ≤ CStar * (I s) ^ (p + 1) := by
      rw [Real.rpow_add hIs_pos p 1, Real.rpow_one, ← mul_assoc]
      have hmul := mul_le_mul_of_nonneg_left hrpow_ge hCStar_pos.le
      have hsimp : CStar * (2 * m₁ / CStar) = 2 * m₁ := mul_div_cancel₀ _ hCStar_pos.ne'
      rw [hsimp] at hmul
      exact mul_le_mul_of_nonneg_right hmul hIs_pos.le
    linarith
  have hstay : ∀ t : ℝ, τ ≤ t → (t : EReal) < TStar → I t ≤ target := by
    intro t hτt ht_TStar
    rcases eq_or_lt_of_le hτt with rfl | hτ_lt_t
    · exact hIτ.le
    by_contra hgt
    push Not at hgt
    have hdτ_neg : deriv I τ < 0 := by
      have hle := hderiv_neg_of_le τ hts_lt_τ hτ_lt_TStar hIτ.le
      exact lt_of_le_of_lt hle (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hm₁) (hIτ ▸ htarget_pos))
    have hdτ := (h.hasDerivAt_I (hts_pos.trans hts_lt_τ) hτ_lt_TStar).differentiableAt.hasDerivAt
    have hslope := hdτ.tendsto_slope_zero
    have hev : ∀ᶠ δs in 𝓝[≠] (0 : ℝ), δs⁻¹ • (I (τ + δs) - I τ) < 0 :=
      hslope.eventually (Iio_mem_nhds hdτ_neg)
    have hpos_nhds : ∀ᶠ δs in 𝓝[>] (0 : ℝ),
        (0 < δs ∧ δs < t - τ) ∧ δs⁻¹ • (I (τ + δs) - I τ) < 0 :=
      Filter.Eventually.and
        (Filter.Eventually.and self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hτ_lt_t))))
        (nhdsWithin_mono _ (fun (_ : ℝ) (hx : _ ∈ Set.Ioi (0 : ℝ)) ↦ hx.ne') hev)
    obtain ⟨δs, ⟨hδs_pos, hδs_lt⟩, hslope_neg⟩ := hpos_nhds.exists
    let s₀ : ℝ := τ + δs
    have hτ_lt_s₀ : τ < s₀ := by dsimp [s₀]; linarith
    have hs₀_lt_t : s₀ < t := by dsimp [s₀]; linarith
    have hIs₀_lt : I s₀ < target := by
      rw [smul_eq_mul, inv_mul_lt_iff₀ hδs_pos, mul_zero, sub_neg] at hslope_neg
      dsimp [s₀]
      linarith
    obtain ⟨_, hcI_t, _⟩ := h.continuousOn_Icc ht_TStar.le
    let B : Set ℝ := Set.Icc s₀ t ∩ I ⁻¹' Set.Ici target
    have hB_ne : B.Nonempty := ⟨t, ⟨hs₀_lt_t.le, le_rfl⟩, hgt.le⟩
    have hB_closed : IsClosed B :=
      (hcI_t.mono (Set.Icc_subset_Icc_left
        (hts_pos.trans (hts_lt_τ.trans hτ_lt_s₀)).le)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici
    have hB_bdd : BddBelow B := ⟨s₀, fun _ hu ↦ hu.1.1⟩
    let u₁ : ℝ := sInf B
    have hu₁_mem : u₁ ∈ B := hB_closed.csInf_mem hB_ne hB_bdd
    have hs₀_lt_u₁ : s₀ < u₁ := by
      refine lt_of_le_of_ne hu₁_mem.1.1 ?_
      intro hu₁_eq
      rw [← hu₁_eq] at hu₁_mem
      exact hIs₀_lt.not_ge hu₁_mem.2
    have hI_lt_on : ∀ s ∈ Set.Ico s₀ u₁, I s < target := by
      intro s hs
      by_contra hge
      push Not at hge
      exact hs.2.not_ge (csInf_le hB_bdd ⟨⟨hs.1, hs.2.le.trans hu₁_mem.1.2⟩, hge⟩)
    have hIu₁_eq : I u₁ = target := by
      refine le_antisymm ?_ hu₁_mem.2
      have hclos : u₁ ∈ closure (Set.Ico s₀ u₁) := by
        rw [closure_Ico hs₀_lt_u₁.ne]
        exact ⟨hs₀_lt_u₁.le, le_rfl⟩
      have hclosed_le : IsClosed (Set.Icc s₀ u₁ ∩ I ⁻¹' Set.Iic target) :=
        (hcI_t.mono (Set.Icc_subset_Icc
          (hts_pos.trans (hts_lt_τ.trans hτ_lt_s₀)).le hu₁_mem.1.2)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Iic
      exact (hclosed_le.closure_subset_iff.mpr
        (fun (s : ℝ) (hs : s ∈ Set.Ico s₀ u₁) ↦ ⟨⟨hs.1, hs.2.le⟩, (hI_lt_on s hs).le⟩)
        hclos).2
    have hI_anti : AntitoneOn I (Set.Icc s₀ u₁) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc s₀ u₁)
        (hcI_t.mono (Set.Icc_subset_Icc
          (hts_pos.trans (hts_lt_τ.trans hτ_lt_s₀)).le hu₁_mem.1.2)) ?_ ?_
      · rw [interior_Icc]
        intro s hs
        have hs0 : 0 < s := hts_pos.trans (hts_lt_τ.trans (hτ_lt_s₀.trans hs.1))
        have hsT : (s : EReal) < TStar :=
          (EReal.coe_lt_coe_iff.mpr (hs.2.trans_le hu₁_mem.1.2)).trans ht_TStar
        exact (h.hasDerivAt_I hs0 hsT).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro s hs
        have hts_s : ts < s := hts_lt_τ.trans (hτ_lt_s₀.trans hs.1)
        have hsT : (s : EReal) < TStar :=
          (EReal.coe_lt_coe_iff.mpr (hs.2.trans_le hu₁_mem.1.2)).trans ht_TStar
        have hs_hor : s ∈ horizonSet TStar := ⟨(hts_pos.trans hts_s).le, hsT⟩
        have hIs_pos : 0 < I s := (hpos_bounds s hs_hor).2.2.1
        have hle := hderiv_neg_of_le s hts_s hsT (hI_lt_on s ⟨hs.1.le, hs.2⟩).le
        exact hle.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm₁.le) hIs_pos.le)
    have hle_end : I u₁ ≤ I s₀ := hI_anti ⟨le_rfl, hs₀_lt_u₁.le⟩ ⟨hs₀_lt_u₁.le, le_rfl⟩ hs₀_lt_u₁.le
    rw [hIu₁_eq] at hle_end
    exact hIs₀_lt.not_ge hle_end
  have hts_eq_def : transitionTime I (extinctionTimeEReal I) = ts := hts_def
  refine ⟨τ, ?_, hτ_lt_TStar, ?_, fun t hτt htT ↦ ?_⟩
  · rwa [hts_eq_def]
  · rw [hts_eq_def]
    exact hIτ
  · have hle_target := hstay t hτt htT
    refine ⟨?_, ?_⟩
    · rw [hts_eq_def]
      exact hle_target
    · rw [hts_eq_def]
      have ht_hor : t ∈ horizonSet TStar := ⟨(hts_pos.trans (hts_lt_τ.trans_le hτt)).le, htT⟩
      have hIt_pos : 0 < I t := (hpos_bounds t ht_hor).2.2.1
      have hrpow_ge : 2 * m₁ / CStar ≤ (I t) ^ p := by
        rw [← htarget_rpow]
        exact Real.rpow_le_rpow_of_nonpos hIt_pos hle_target hp.le
      have hC_bound : 2 * m₁ * I t ≤ CStar * (I t) ^ (p + 1) := by
        rw [Real.rpow_add hIt_pos p 1, Real.rpow_one, ← mul_assoc]
        have hmul := mul_le_mul_of_nonneg_left hrpow_ge hCStar_pos.le
        have hsimp : CStar * (2 * m₁ / CStar) = 2 * m₁ := mul_div_cancel₀ _ hCStar_pos.ne'
        rw [hsimp] at hmul
        exact mul_le_mul_of_nonneg_right hmul hIt_pos.le
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀' (by positivity : 0 < 2 * m₁)).mpr hC_bound

/-! ### Lemma 3.5 and Appendix D: Bernoulli Differential Inequalities ($p > 0$ and $p < 0$) -/

private lemma hasDerivWithinAt_rpow_neg {I dI : ℝ → ℝ} {T₀ T₁ p t : ℝ}
    (hI_pos : 0 < I t)
    (hdI : HasDerivWithinAt I (dI t) (Set.Icc T₀ T₁) t) :
    HasDerivWithinAt (fun s ↦ (I s) ^ (-p)) (-p * (I t) ^ (-p - 1) * dI t) (Set.Icc T₀ T₁) t :=
  (Real.hasDerivAt_rpow_const (Or.inl hI_pos.ne')).comp_hasDerivWithinAt t hdI

/-- **Lemma 3.5 and Appendix D**: for $p > 0$, $a \ne 0$, $b \in
\mathbb{R}$, and $T_0 \le T_1$, if $I(t) > 0$ satisfies $-b I^{p+1} \le I' \le a I - b I^{p+1}$ on
$[T_0, T_1]$, then for every $t \in [T_0, T_1]$,
$$I(T_0)^{-p} e^{-p a (t - T_0)} + \frac{b}{a}\left(1 - e^{-p a (t - T_0)}\right)
\le I(t)^{-p} \le p b (t - T_0) + I(T_0)^{-p}.$$ -/
theorem bernoulli_inequality_of_p_pos {I dI : ℝ → ℝ} {p a b T₀ T₁ : ℝ}
    (hp : 0 < p) (ha : a ≠ 0) (hT : T₀ ≤ T₁)
    (hI_pos : ∀ t ∈ Set.Icc T₀ T₁, 0 < I t)
    (hdI : ∀ t ∈ Set.Icc T₀ T₁, HasDerivWithinAt I (dI t) (Set.Icc T₀ T₁) t)
    (hineq : ∀ t ∈ Set.Icc T₀ T₁,
      -b * (I t) ^ (p + 1) ≤ dI t ∧ dI t ≤ a * I t - b * (I t) ^ (p + 1)) :
    ∀ t ∈ Set.Icc T₀ T₁,
      (I T₀) ^ (-p) * Real.exp (-p * a * (t - T₀)) +
        (b / a) * (1 - Real.exp (-p * a * (t - T₀))) ≤ (I t) ^ (-p) ∧
      (I t) ^ (-p) ≤ p * b * (t - T₀) + (I T₀) ^ (-p) := by
  let u : ℝ → ℝ := fun s ↦ (I s) ^ (-p)
  let du : ℝ → ℝ := fun s ↦ -p * (I s) ^ (-p - 1) * dI s
  have hu_deriv : ∀ s ∈ Set.Icc T₀ T₁, HasDerivWithinAt u (du s) (Set.Icc T₀ T₁) s :=
    fun s hs ↦ hasDerivWithinAt_rpow_neg (hI_pos s hs) (hdI s hs)
  have hu_cont : ContinuousOn u (Set.Icc T₀ T₁) :=
    fun s hs ↦ (hu_deriv s hs).continuousWithinAt
  have hdu_bounds : ∀ s ∈ Set.Icc T₀ T₁, -p * a * u s + p * b ≤ du s ∧ du s ≤ p * b := by
    intro s hs
    have hIs : 0 < I s := hI_pos s hs
    have hrpow_pos : 0 < (I s) ^ (-p - 1) := Real.rpow_pos_of_pos hIs _
    have hfac_neg : -p * (I s) ^ (-p - 1) < 0 :=
      mul_neg_of_neg_of_pos (neg_lt_zero.mpr hp) hrpow_pos
    have hid1 : (I s) ^ (-p - 1) * (I s) ^ (p + 1) = 1 := by
      rw [← Real.rpow_add hIs, show -p - 1 + (p + 1) = 0 by ring, Real.rpow_zero]
    have hid2 : (I s) ^ (-p - 1) * I s = u s := by
      dsimp [u]
      nth_rw 2 [← Real.rpow_one (I s)]
      rw [← Real.rpow_add hIs, show -p - 1 + 1 = -p by ring]
    obtain ⟨hlow, hhigh⟩ := hineq s hs
    refine ⟨?_, ?_⟩
    · have hmul := mul_le_mul_of_nonpos_left hhigh hfac_neg.le
      dsimp [du]
      calc
        -p * a * u s + p * b
          = -p * a * ((I s) ^ (-p - 1) * I s) + p * b * ((I s) ^ (-p - 1) * (I s) ^ (p + 1)) := by
            rw [hid1, hid2, mul_one]
        _ = -p * (I s) ^ (-p - 1) * (a * I s - b * (I s) ^ (p + 1)) := by ring
        _ ≤ -p * (I s) ^ (-p - 1) * dI s := hmul
    · have hmul := mul_le_mul_of_nonpos_left hlow hfac_neg.le
      dsimp [du]
      calc
        -p * (I s) ^ (-p - 1) * dI s
          ≤ -p * (I s) ^ (-p - 1) * (-b * (I s) ^ (p + 1)) := hmul
        _ = p * b * ((I s) ^ (-p - 1) * (I s) ^ (p + 1)) := by ring
        _ = p * b := by rw [hid1, mul_one]
  intro t ht
  refine ⟨?_, ?_⟩
  · let w : ℝ → ℝ := fun s ↦ u s - b / a
    let dw : ℝ → ℝ := du
    have hw_cont : ContinuousOn w (Set.Icc T₀ T₁) := hu_cont.sub continuousOn_const
    have hw_deriv : ∀ s ∈ Set.Ioo T₀ T₁, HasDerivAt w (dw s) s := by
      intro s hs
      exact ((hu_deriv s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).sub_const (b / a)
    have hw_bound : ∀ s ∈ Set.Ioo T₀ T₁, (-p * a) * w s ≤ dw s := by
      intro s hs
      dsimp [w, dw]
      have hba : (-p * a) * (b / a) = -(p * b) := by field_simp [ha]
      linarith [(hdu_bounds s ⟨hs.1.le, hs.2.le⟩).1]
    have hlow := ge_of_hasDerivAt_ge_mul hT hw_cont hw_deriv hw_bound t ht
    dsimp [w, u] at hlow
    linarith
  · rcases eq_or_lt_of_le hT with rfl | _
    · have ht0 : t = T₀ := le_antisymm ht.2 ht.1
      simp [ht0]
    let w : ℝ → ℝ := fun s ↦ u s - p * b * (s - T₀)
    have hw_cont : ContinuousOn w (Set.Icc T₀ T₁) :=
      hu_cont.sub (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
    have hw_deriv : ∀ s ∈ Set.Ioo T₀ T₁, HasDerivAt w (du s - p * b) s := by
      intro s hs
      have hlin : HasDerivAt (fun r : ℝ ↦ p * b * (r - T₀)) (p * b) s := by
        simpa using ((hasDerivAt_id s).sub_const T₀).const_mul (p * b)
      exact ((hu_deriv s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).sub hlin
    have hw_anti : AntitoneOn w (Set.Icc T₀ T₁) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc T₀ T₁) hw_cont ?_ ?_
      · rw [interior_Icc]
        exact fun s hs ↦ (hw_deriv s hs).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro s hs
        rw [(hw_deriv s hs).deriv]
        exact sub_nonpos.mpr (hdu_bounds s ⟨hs.1.le, hs.2.le⟩).2
    have hle := hw_anti ⟨le_rfl, hT⟩ ht ht.1
    dsimp [w, u] at hle
    simp only [sub_self, mul_zero, sub_zero] at hle
    linarith

/-- **Negative-$p$ Bernoulli differential inequality**: for $p < 0$, $c_1, c_2 \in \mathbb{R}$,
and $T_0 \le T_1$, if $I(t) > 0$ satisfies $-c_1 I^{p+1} \le I' \le -c_2 I^{p+1}$ on $[T_0, T_1]$,
then for every $t \in [T_0, T_1]$,
$$I(T_0)^{-p} + p c_1 (t - T_0) \le I(t)^{-p} \le I(T_0)^{-p} + p c_2 (t - T_0).$$ -/
theorem bernoulli_inequality_of_p_neg {I dI : ℝ → ℝ} {p c₁ c₂ T₀ T₁ : ℝ}
    (hp : p < 0) (hT : T₀ ≤ T₁)
    (hI_pos : ∀ t ∈ Set.Icc T₀ T₁, 0 < I t)
    (hdI : ∀ t ∈ Set.Icc T₀ T₁, HasDerivWithinAt I (dI t) (Set.Icc T₀ T₁) t)
    (hineq : ∀ t ∈ Set.Icc T₀ T₁,
      -c₁ * (I t) ^ (p + 1) ≤ dI t ∧ dI t ≤ -c₂ * (I t) ^ (p + 1)) :
    ∀ t ∈ Set.Icc T₀ T₁,
      (I T₀) ^ (-p) + p * c₁ * (t - T₀) ≤ (I t) ^ (-p) ∧
      (I t) ^ (-p) ≤ (I T₀) ^ (-p) + p * c₂ * (t - T₀) := by
  let u : ℝ → ℝ := fun s ↦ (I s) ^ (-p)
  let du : ℝ → ℝ := fun s ↦ -p * (I s) ^ (-p - 1) * dI s
  have hu_deriv : ∀ s ∈ Set.Icc T₀ T₁, HasDerivWithinAt u (du s) (Set.Icc T₀ T₁) s :=
    fun s hs ↦ hasDerivWithinAt_rpow_neg (hI_pos s hs) (hdI s hs)
  have hu_cont : ContinuousOn u (Set.Icc T₀ T₁) :=
    fun s hs ↦ (hu_deriv s hs).continuousWithinAt
  have hdu_bounds : ∀ s ∈ Set.Icc T₀ T₁, p * c₁ ≤ du s ∧ du s ≤ p * c₂ := by
    intro s hs
    have hIs : 0 < I s := hI_pos s hs
    have hrpow_pos : 0 < (I s) ^ (-p - 1) := Real.rpow_pos_of_pos hIs _
    have hfac_pos : 0 < -p * (I s) ^ (-p - 1) := mul_pos (neg_pos.mpr hp) hrpow_pos
    have hid1 : (I s) ^ (-p - 1) * (I s) ^ (p + 1) = 1 := by
      rw [← Real.rpow_add hIs, show -p - 1 + (p + 1) = 0 by ring, Real.rpow_zero]
    obtain ⟨hlow, hhigh⟩ := hineq s hs
    refine ⟨?_, ?_⟩
    · have hmul := mul_le_mul_of_nonneg_left hlow hfac_pos.le
      dsimp [du]
      calc
        p * c₁ = p * c₁ * ((I s) ^ (-p - 1) * (I s) ^ (p + 1)) := by rw [hid1, mul_one]
        _ = -p * (I s) ^ (-p - 1) * (-c₁ * (I s) ^ (p + 1)) := by ring
        _ ≤ -p * (I s) ^ (-p - 1) * dI s := hmul
    · have hmul := mul_le_mul_of_nonneg_left hhigh hfac_pos.le
      dsimp [du]
      calc
        -p * (I s) ^ (-p - 1) * dI s
          ≤ -p * (I s) ^ (-p - 1) * (-c₂ * (I s) ^ (p + 1)) := hmul
        _ = p * c₂ * ((I s) ^ (-p - 1) * (I s) ^ (p + 1)) := by ring
        _ = p * c₂ := by rw [hid1, mul_one]
  intro t ht
  rcases eq_or_lt_of_le hT with rfl | _
  · have ht0 : t = T₀ := le_antisymm ht.2 ht.1
    simp [ht0]
  refine ⟨?_, ?_⟩
  · let w : ℝ → ℝ := fun s ↦ u s - p * c₁ * (s - T₀)
    have hw_cont : ContinuousOn w (Set.Icc T₀ T₁) :=
      hu_cont.sub (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
    have hw_deriv : ∀ s ∈ Set.Ioo T₀ T₁, HasDerivAt w (du s - p * c₁) s := by
      intro s hs
      have hlin : HasDerivAt (fun r : ℝ ↦ p * c₁ * (r - T₀)) (p * c₁) s := by
        simpa using ((hasDerivAt_id s).sub_const T₀).const_mul (p * c₁)
      exact ((hu_deriv s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).sub hlin
    have hw_mono : MonotoneOn w (Set.Icc T₀ T₁) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc T₀ T₁) hw_cont ?_ ?_
      · rw [interior_Icc]
        exact fun s hs ↦ (hw_deriv s hs).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro s hs
        rw [(hw_deriv s hs).deriv]
        exact sub_nonneg.mpr (hdu_bounds s ⟨hs.1.le, hs.2.le⟩).1
    have hle := hw_mono ⟨le_rfl, hT⟩ ht ht.1
    dsimp [w, u] at hle
    simp only [sub_self, mul_zero, sub_zero] at hle
    linarith
  · let w : ℝ → ℝ := fun s ↦ u s - p * c₂ * (s - T₀)
    have hw_cont : ContinuousOn w (Set.Icc T₀ T₁) :=
      hu_cont.sub (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
    have hw_deriv : ∀ s ∈ Set.Ioo T₀ T₁, HasDerivAt w (du s - p * c₂) s := by
      intro s hs
      have hlin : HasDerivAt (fun r : ℝ ↦ p * c₂ * (r - T₀)) (p * c₂) s := by
        simpa using ((hasDerivAt_id s).sub_const T₀).const_mul (p * c₂)
      exact ((hu_deriv s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).sub hlin
    have hw_anti : AntitoneOn w (Set.Icc T₀ T₁) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc T₀ T₁) hw_cont ?_ ?_
      · rw [interior_Icc]
        exact fun s hs ↦ (hw_deriv s hs).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro s hs
        rw [(hw_deriv s hs).deriv]
        exact sub_nonpos.mpr (hdu_bounds s ⟨hs.1.le, hs.2.le⟩).2
    have hle := hw_anti ⟨le_rfl, hT⟩ ht ht.1
    dsimp [w, u] at hle
    simp only [sub_self, mul_zero, sub_zero] at hle
    linarith

end Papers.arxiv_2304_10225
