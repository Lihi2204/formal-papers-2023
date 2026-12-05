module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, Xuemei Liu, "An Inexact
   Deflected Subgradient Algorithm in Infinite Dimensional spaces", arXiv:2302.02072,
   https://arxiv.org/abs/2302.02072v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2302_02072.AugmentedLagrangian

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Concavity, Weak Upper Semicontinuity, Monotonicity, and Weak Duality

This module formalizes the dual-function properties and weak duality (Proposition 3.2) from
Section 3.2 of Regina S. Burachik and Xuemei Liu, *"An Inexact Deflected Subgradient Algorithm in
Infinite Dimensional spaces"* (`arXiv:2302.02072v1`), under standard Lean axioms, together with an
infinite-dimensional counterexample on $\ell^2(\mathbb{N})$ clarifying the $c = 0$ boundary
behavior when $\sigma$ takes $+\infty$.

## Main declarations

* Concavity and weak upper semicontinuity of $q$:
  `Papers.arxiv_2302_02072.convex_hypograph_dualFun`,
  `Papers.arxiv_2302_02072.dualFun_concave_on_nonneg`,
  `Papers.arxiv_2302_02072.isWeakUsc_dualFun_fst`,
  `Papers.arxiv_2302_02072.isWeakUsc_dualFun_of_sigma_ne_top`,
  `Papers.arxiv_2302_02072.upperSemicontinuousAt_dualFun_of_pos`,
  `Papers.arxiv_2302_02072.exists_not_upperSemicontinuousOn_dualFun_at_zero_lp2`.
* Penalty monotonicity and weak duality:
  `Papers.arxiv_2302_02072.dualFun_mono_right`,
  `Papers.arxiv_2302_02072.dualSolSet_mono_right`,
  `Papers.arxiv_2302_02072.dualFun_le_primalValue`,
  `Papers.arxiv_2302_02072.weakDuality`.

## Source correspondence

* `main.tex`, `\label{prop:dualProperty}` (Proposition 3.2):
  `convex_hypograph_dualFun`, `dualFun_concave_on_nonneg`, `isWeakUsc_dualFun_fst`,
  `isWeakUsc_dualFun_of_sigma_ne_top`, `upperSemicontinuousAt_dualFun_of_pos`,
  `dualFun_mono_right`, `dualSolSet_mono_right`, `dualFun_le_primalValue`, `weakDuality`.

## Formalization Notes

* In `arXiv:2302.02072v1`, Definition 3.4 allows extended-real
  augmenting functions $\sigma : H \to \mathbb{R}_{+\infty}$ (such as $\sigma = \delta_{\{0\}}$),
  while Proposition 3.2(i) states that $q : H \times \mathbb{R}_+ \to
  \mathbb{R}_{-\infty}$ is jointly weakly upper semicontinuous by treating each integrand
  $(y, c) \mapsto f(x, z) - \langle A(z), y \rangle + c\,\sigma(z)$ as real-valued affine. When
  $\sigma(z) = +\infty$, $0 \cdot (+\infty) = 0$ jumps to $c \cdot (+\infty) = +\infty$ for $c > 0$.
  On $X = H = \ell^2(\mathbb{N})$, taking $\varphi(x) = \|x\| + 1$,
  $f(x, z) = \|x\| + \max(0, 1 - \langle z, e_0 \rangle)$, $A = 0$, and $\sigma = \delta_{\{0\}}$
  satisfies all standing assumptions, yet $q(0, 0) = 0$ while $q(0, c) = 1$ for all $c > 0$,
  refuting upper semicontinuity on $H \times \mathbb{R}_+$ at $(0, 0)$
  (`exists_not_upperSemicontinuousOn_dualFun_at_zero_lp2`). Joint weak upper semicontinuity holds
  globally when $\sigma$ is finite-valued (`isWeakUsc_dualFun_of_sigma_ne_top`), on the open
  half-space $H \times (0, +\infty)$ without any finiteness restriction on $\sigma$
  (`upperSemicontinuousAt_dualFun_of_pos`), and in $y$ for every fixed $c \ge 0$
  (`isWeakUsc_dualFun_fst`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2302_02072

open Bornology Filter Function Metric Set Topology
open scoped ENNReal InnerProductSpace

section DualFunctionProperties

/-- The hypograph $\{(y, c, t) \in H \times \mathbb{R}_+ \times \mathbb{R} : t \le q(y, c)\}$ of
the dual function on $H \times \mathbb{R}_+$ is convex over $\mathbb{R}$ whenever $f$ never takes
the value $-\infty$ and $\sigma \ge 0$. -/
theorem convex_hypograph_dualFun {X H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : X × H → EReal} (hf_bot : ∀ p, f p ≠ ⊥) (A : H → H)
    {σ : H → EReal} (hσ_nonneg : ∀ z, 0 ≤ σ z) :
    Convex ℝ {p : (H × ℝ) × ℝ | 0 ≤ p.1.2 ∧ (p.2 : EReal) ≤ dualFun f A σ p.1.1 p.1.2} := by
  rintro ⟨⟨y₁, c₁⟩, t₁⟩ ⟨hc₁, ht₁⟩ ⟨⟨y₂, c₂⟩, t₂⟩ ⟨hc₂, ht₂⟩ a b ha hb hab
  change 0 ≤ c₁ at hc₁
  change 0 ≤ c₂ at hc₂
  refine ⟨by change 0 ≤ a * c₁ + b * c₂; positivity, ?_⟩
  change ((a * t₁ + b * t₂ : ℝ) : EReal) ≤ dualFun f A σ (a • y₁ + b • y₂) (a * c₁ + b * c₂)
  rw [dualFun_eq_iInf_prod] at ht₁ ht₂ ⊢
  refine le_iInf fun ⟨x, z⟩ ↦ ?_
  have h1 : (t₁ : EReal) ≤ augLagTerm f A σ x y₁ c₁ z :=
    ht₁.trans (iInf_le (fun p : X × H ↦ augLagTerm f A σ p.1 y₁ c₁ p.2) (x, z))
  have h2 : (t₂ : EReal) ≤ augLagTerm f A σ x y₂ c₂ z :=
    ht₂.trans (iInf_le (fun p : X × H ↦ augLagTerm f A σ p.1 y₂ c₂ p.2) (x, z))
  have hfxz_bot : f (x, z) ≠ ⊥ := hf_bot (x, z)
  have hσz_nn : 0 ≤ σ z := hσ_nonneg z
  have hinner : inner ℝ (A z) (a • y₁ + b • y₂) =
      a * inner ℝ (A z) y₁ + b * inner ℝ (A z) y₂ := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
  by_cases hfxz_top : f (x, z) = ⊤
  · have hac_nn : 0 ≤ ((a * c₁ + b * c₂ : ℝ) : EReal) := EReal.coe_nonneg.mpr (by positivity)
    have hmul_ne_bot : ((a * c₁ + b * c₂ : ℝ) : EReal) * σ z ≠ ⊥ :=
      (lt_of_lt_of_le (EReal.bot_lt_coe 0)
        (by simpa only [EReal.coe_zero] using EReal.mul_nonneg hac_nn hσz_nn)).ne'
    rw [augLagTerm_apply, hfxz_top, EReal.top_sub_coe, EReal.top_add_of_ne_bot hmul_ne_bot]
    exact le_top
  · lift f (x, z) to ℝ using ⟨hfxz_top, hfxz_bot⟩ with r hr
    by_cases hσ_top : σ z = ⊤
    · by_cases hac : a * c₁ + b * c₂ = 0
      · have ht₁' : a * t₁ ≤ a * (r - inner ℝ (A z) y₁) := by
          rcases ha.eq_or_lt with rfl | ha_pos
          · simp
          · have hc₁0 : c₁ = 0 := by nlinarith
            subst hc₁0
            simp only [augLagTerm_apply, ← hr, hσ_top, EReal.coe_zero, zero_mul, add_zero,
              ← EReal.coe_sub, EReal.coe_le_coe_iff] at h1
            exact mul_le_mul_of_nonneg_left h1 ha
        have ht₂' : b * t₂ ≤ b * (r - inner ℝ (A z) y₂) := by
          rcases hb.eq_or_lt with rfl | hb_pos
          · simp
          · have hc₂0 : c₂ = 0 := by nlinarith
            subst hc₂0
            simp only [augLagTerm_apply, ← hr, hσ_top, EReal.coe_zero, zero_mul, add_zero,
              ← EReal.coe_sub, EReal.coe_le_coe_iff] at h2
            exact mul_le_mul_of_nonneg_left h2 hb
        simp only [augLagTerm_apply, ← hr, hσ_top, hac, EReal.coe_zero, zero_mul,
          add_zero, hinner, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        have hr_comb : a * r + b * r = r := by linear_combination r * hab
        linarith
      · have hac_pos : 0 < a * c₁ + b * c₂ :=
          lt_of_le_of_ne (by positivity) (Ne.symm hac)
        simp only [augLagTerm_apply, ← hr, hσ_top,
          EReal.coe_mul_top_of_pos hac_pos, ← EReal.coe_sub, EReal.coe_add_top, le_top]
    · have hσ_bot : σ z ≠ ⊥ :=
        (lt_of_lt_of_le (EReal.bot_lt_coe 0) (by simpa only [EReal.coe_zero] using hσz_nn)).ne'
      lift σ z to ℝ using ⟨hσ_top, hσ_bot⟩ with sz hsz
      simp only [augLagTerm_apply, ← hr, ← hsz, ← EReal.coe_mul, ← EReal.coe_sub,
        ← EReal.coe_add, EReal.coe_le_coe_iff, hinner] at h1 h2 ⊢
      have ha1 := mul_le_mul_of_nonneg_left h1 ha
      have hb2 := mul_le_mul_of_nonneg_left h2 hb
      have hr_comb : a * r + b * r = r := by linear_combination r * hab
      linarith

/-- Pointwise concavity inequality for `dualFun` on $H \times \mathbb{R}_+$: for $c_1, c_2 \ge 0$
and $a, b \ge 0$ with $a + b = 1$,
$a\,q(y_1, c_1) + b\,q(y_2, c_2) \le q(a y_1 + b y_2, a c_1 + b c_2)$. -/
theorem dualFun_concave_on_nonneg {X H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : X × H → EReal} (hf_bot : ∀ p, f p ≠ ⊥) (A : H → H)
    {σ : H → EReal} (hσ_nonneg : ∀ z, 0 ≤ σ z)
    (y₁ y₂ : H) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a : EReal) * dualFun f A σ y₁ c₁ + (b : EReal) * dualFun f A σ y₂ c₂ ≤
      dualFun f A σ (a • y₁ + b • y₂) (a * c₁ + b * c₂) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [zero_add] at hab; subst hab; simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · simp only [add_zero] at hab; subst hab; simp
  by_cases h1_bot : dualFun f A σ y₁ c₁ = ⊥
  · rw [h1_bot, EReal.coe_mul_bot_of_pos ha_pos, EReal.bot_add]; exact bot_le
  by_cases h2_bot : dualFun f A σ y₂ c₂ = ⊥
  · rw [h2_bot, EReal.coe_mul_bot_of_pos hb_pos, EReal.add_bot]; exact bot_le
  rw [dualFun_eq_iInf_prod f A σ (a • y₁ + b • y₂) (a * c₁ + b * c₂)]
  refine le_iInf fun ⟨x, z⟩ ↦ ?_
  have hle1 : dualFun f A σ y₁ c₁ ≤ augLagTerm f A σ x y₁ c₁ z :=
    dualFun_le_augLagTerm f A σ x y₁ c₁ z
  have hle2 : dualFun f A σ y₂ c₂ ≤ augLagTerm f A σ x y₂ c₂ z :=
    dualFun_le_augLagTerm f A σ x y₂ c₂ z
  have hac_nn : 0 ≤ ((a * c₁ + b * c₂ : ℝ) : EReal) := EReal.coe_nonneg.mpr (by positivity)
  have hmul_ne_bot : ((a * c₁ + b * c₂ : ℝ) : EReal) * σ z ≠ ⊥ :=
    (lt_of_lt_of_le (EReal.bot_lt_coe 0)
      (by simpa only [EReal.coe_zero] using EReal.mul_nonneg hac_nn (hσ_nonneg z))).ne'
  by_cases htop1 : augLagTerm f A σ x y₁ c₁ z = ⊤
  · have hcomb_top : augLagTerm f A σ x (a • y₁ + b • y₂) (a * c₁ + b * c₂) z = ⊤ := by
      rw [augLagTerm_apply, sub_eq_add_neg, EReal.add_eq_top_iff] at htop1 ⊢
      rcases htop1 with ⟨hfx, _⟩ | ⟨_, hcs⟩
      · rw [EReal.add_eq_top_iff] at hfx
        rcases hfx with ⟨hfx_top, _⟩ | ⟨_, hcoe⟩
        · exact Or.inl ⟨by simp [hfx_top], hmul_ne_bot⟩
        · simp at hcoe
      · rw [EReal.mul_eq_top] at hcs
        have hc₁_pos : 0 < c₁ := by
          rcases hcs with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact False.elim (EReal.coe_ne_bot c₁ h)
          · exact False.elim ((lt_of_lt_of_le (EReal.bot_lt_coe 0)
              (by simpa only [EReal.coe_zero] using hσ_nonneg z)).ne' h)
          · exact False.elim (EReal.coe_ne_top c₁ h)
          · exact EReal.coe_pos.mp h
        have hσ_top : σ z = ⊤ := by
          rcases hcs with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩
          · exact False.elim (EReal.coe_ne_bot c₁ h)
          · exact False.elim ((lt_of_lt_of_le (EReal.bot_lt_coe 0)
              (by simpa only [EReal.coe_zero] using hσ_nonneg z)).ne' h)
          · exact False.elim (EReal.coe_ne_top c₁ h)
          · exact h
        refine Or.inr ⟨EReal.add_ne_bot_iff.mpr ⟨hf_bot (x, z), by simp⟩, ?_⟩
        rw [hσ_top, EReal.coe_mul_top_of_pos (by nlinarith)]
    rw [hcomb_top]; exact le_top
  by_cases htop2 : augLagTerm f A σ x y₂ c₂ z = ⊤
  · have hcomb_top : augLagTerm f A σ x (a • y₁ + b • y₂) (a * c₁ + b * c₂) z = ⊤ := by
      rw [augLagTerm_apply, sub_eq_add_neg, EReal.add_eq_top_iff] at htop2 ⊢
      rcases htop2 with ⟨hfx, _⟩ | ⟨_, hcs⟩
      · rw [EReal.add_eq_top_iff] at hfx
        rcases hfx with ⟨hfx_top, _⟩ | ⟨_, hcoe⟩
        · exact Or.inl ⟨by simp [hfx_top], hmul_ne_bot⟩
        · simp at hcoe
      · rw [EReal.mul_eq_top] at hcs
        have hc₂_pos : 0 < c₂ := by
          rcases hcs with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact False.elim (EReal.coe_ne_bot c₂ h)
          · exact False.elim ((lt_of_lt_of_le (EReal.bot_lt_coe 0)
              (by simpa only [EReal.coe_zero] using hσ_nonneg z)).ne' h)
          · exact False.elim (EReal.coe_ne_top c₂ h)
          · exact EReal.coe_pos.mp h
        have hσ_top : σ z = ⊤ := by
          rcases hcs with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩
          · exact False.elim (EReal.coe_ne_bot c₂ h)
          · exact False.elim ((lt_of_lt_of_le (EReal.bot_lt_coe 0)
              (by simpa only [EReal.coe_zero] using hσ_nonneg z)).ne' h)
          · exact False.elim (EReal.coe_ne_top c₂ h)
          · exact h
        refine Or.inr ⟨EReal.add_ne_bot_iff.mpr ⟨hf_bot (x, z), by simp⟩, ?_⟩
        rw [hσ_top, EReal.coe_mul_top_of_pos (by nlinarith)]
    rw [hcomb_top]; exact le_top
  have h1_ne_top : dualFun f A σ y₁ c₁ ≠ ⊤ :=
    (lt_of_le_of_lt hle1 (lt_top_iff_ne_top.mpr htop1)).ne
  have h2_ne_top : dualFun f A σ y₂ c₂ ≠ ⊤ :=
    (lt_of_le_of_lt hle2 (lt_top_iff_ne_top.mpr htop2)).ne
  lift dualFun f A σ y₁ c₁ to ℝ using ⟨h1_ne_top, h1_bot⟩ with r₁ hr₁
  lift dualFun f A σ y₂ c₂ to ℝ using ⟨h2_ne_top, h2_bot⟩ with r₂ hr₂
  have hconv := convex_hypograph_dualFun hf_bot A hσ_nonneg
    (x := ((y₁, c₁), r₁)) ⟨hc₁, by rw [← hr₁]⟩
    (y := ((y₂, c₂), r₂)) ⟨hc₂, by rw [← hr₂]⟩ ha hb hab
  have hle_comb := hconv.2.trans
    (dualFun_le_augLagTerm f A σ x (a • y₁ + b • y₂) (a * c₁ + b * c₂) z)
  have hlhs : (a : EReal) * (r₁ : EReal) + (b : EReal) * (r₂ : EReal) =
      ((a • ((y₁, c₁), r₁) + b • ((y₂, c₂), r₂)).2 : EReal) := by
    simp [← EReal.coe_mul, ← EReal.coe_add]
  exact hlhs.symm ▸ hle_comb

private noncomputable def innerRightCLM {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u : H) : StrongDual ℝ H :=
  (innerSL ℝ u : StrongDual ℝ H)

/-- For every fixed $c \ge 0$, the map $y \mapsto q(y, c)$ is weakly upper semicontinuous on $H$
(even when $\sigma$ takes the value $+\infty$). -/
theorem isWeakUsc_dualFun_fst {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : X × H → EReal} (hf_bot : ∀ p, f p ≠ ⊥) (A : H → H)
    {σ : H → EReal} (hσ_nonneg : ∀ z, 0 ≤ σ z) {c : ℝ} (hc : 0 ≤ c) :
    IsWeakUsc (fun y : H ↦ dualFun f A σ y c) := by
  have heq : (fun y : H ↦ dualFun f A σ y c) =
      fun y : H ↦ ⨅ p : X × H, augLagTerm f A σ p.1 y c p.2 :=
    funext fun y ↦ dualFun_eq_iInf_prod f A σ y c
  rw [heq]
  refine IsWeakUsc.iInf fun ⟨x, z⟩ ↦ ?_
  have hconst_bot : f (x, z) + (c : EReal) * σ z ≠ ⊥ :=
    EReal.add_ne_bot_iff.mpr ⟨hf_bot (x, z),
      (lt_of_lt_of_le (EReal.bot_lt_coe 0)
        (by simpa only [EReal.coe_zero] using
          EReal.mul_nonneg (EReal.coe_nonneg.mpr hc) (hσ_nonneg z))).ne'⟩
  by_cases hconst_top : f (x, z) + (c : EReal) * σ z = ⊤
  · have hterm_top : ∀ y : H, augLagTerm f A σ x y c z = ⊤ := fun y ↦ by
      rw [augLagTerm_apply, sub_eq_add_neg, add_right_comm, hconst_top, ← EReal.coe_neg,
        EReal.top_add_coe]
    simpa only [hterm_top] using isWeakUsc_const (⊤ : EReal)
  · lift f (x, z) + (c : EReal) * σ z to ℝ using ⟨hconst_top, hconst_bot⟩ with r hr
    let ℓ : StrongDual ℝ H := -innerRightCLM (A z)
    have hterm_eq : ∀ y : H, augLagTerm f A σ x y c z = ((r + ℓ y : ℝ) : EReal) := fun y ↦ by
      have hℓy : ℓ y = -inner ℝ (A z) y := by simp [ℓ, innerRightCLM]
      rw [augLagTerm_apply, sub_eq_add_neg, add_right_comm, ← hr, ← EReal.coe_neg, ← hℓy,
        ← EReal.coe_add]
    rw [isWeakUsc_iff]
    have hcont : Continuous (fun w : WeakSpace ℝ H ↦
        ((r + ℓ ((toWeakSpace ℝ H).symm w) : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp
        (continuous_const.add (WeakBilin.eval_continuous (topDualPairing ℝ H).flip ℓ))
    simpa only [hterm_eq] using hcont.upperSemicontinuous

/-- When $\sigma$ is finite-valued ($\sigma(z) < +\infty$ for all $z \in H$, with $\sigma \ge 0$),
the dual function $(y, c) \mapsto q(y, c)$ is jointly weakly upper semicontinuous on all of
$H \times \mathbb{R}$. -/
theorem isWeakUsc_dualFun_of_sigma_ne_top {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : X × H → EReal} (hf_bot : ∀ p, f p ≠ ⊥) (A : H → H)
    {σ : H → EReal} (hσ_nonneg : ∀ z, 0 ≤ σ z) (hσ_top : ∀ z, σ z ≠ ⊤) :
    IsWeakUsc (fun p : H × ℝ ↦ dualFun f A σ p.1 p.2) := by
  have heq : (fun p : H × ℝ ↦ dualFun f A σ p.1 p.2) =
      fun p : H × ℝ ↦ ⨅ q : X × H, augLagTerm f A σ q.1 p.1 p.2 q.2 :=
    funext fun p ↦ dualFun_eq_iInf_prod f A σ p.1 p.2
  rw [heq]
  refine IsWeakUsc.iInf fun ⟨x, z⟩ ↦ ?_
  have hσ_bot : σ z ≠ ⊥ :=
    (lt_of_lt_of_le (EReal.bot_lt_coe 0) (by simpa only [EReal.coe_zero] using hσ_nonneg z)).ne'
  lift σ z to ℝ using ⟨hσ_top z, hσ_bot⟩ with sz hsz
  by_cases hfx_top : f (x, z) = ⊤
  · have hterm_top : ∀ p : H × ℝ, augLagTerm f A σ x p.1 p.2 z = ⊤ := fun p ↦ by
      simp [augLagTerm_apply, hfx_top, ← hsz, ← EReal.coe_mul]
    simpa only [hterm_top] using isWeakUsc_const (⊤ : EReal)
  · lift f (x, z) to ℝ using ⟨hfx_top, hf_bot (x, z)⟩ with rx hrx
    let L₁ : StrongDual ℝ (H × ℝ) :=
      -(innerRightCLM (A z)).comp (ContinuousLinearMap.fst ℝ H ℝ)
    let L₂ : StrongDual ℝ (H × ℝ) := sz • ContinuousLinearMap.snd ℝ H ℝ
    let L : StrongDual ℝ (H × ℝ) := L₁ + L₂
    have hterm_eq : ∀ p : H × ℝ, augLagTerm f A σ x p.1 p.2 z = ((rx + L p : ℝ) : EReal) :=
      fun p ↦ by
        have hLp : L p = -inner ℝ (A z) p.1 + p.2 * sz := by
          simp [L, L₁, L₂, innerRightCLM, mul_comm]
        rw [augLagTerm_apply, ← hrx, ← hsz, ← EReal.coe_mul, sub_eq_add_neg, ← EReal.coe_neg,
          ← EReal.coe_add, ← EReal.coe_add, add_assoc, hLp]
    rw [isWeakUsc_iff]
    have hcont : Continuous (fun w : WeakSpace ℝ (H × ℝ) ↦
        ((rx + L ((toWeakSpace ℝ (H × ℝ)).symm w) : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp
        (continuous_const.add (WeakBilin.eval_continuous (topDualPairing ℝ (H × ℝ)).flip L))
    simpa only [hterm_eq] using hcont.upperSemicontinuous

/-- On the open half-space $H \times (0, +\infty)$ ($c > 0$), $(y, c) \mapsto q(y, c)$ is jointly
weakly upper semicontinuous at every point without requiring $\sigma$ to be finite-valued. -/
theorem upperSemicontinuousAt_dualFun_of_pos {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : X × H → EReal} (hf_bot : ∀ p, f p ≠ ⊥) (A : H → H)
    {σ : H → EReal} (hσ_nonneg : ∀ z, 0 ≤ σ z)
    (y₀ : H) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    UpperSemicontinuousAt
      (fun w : WeakSpace ℝ (H × ℝ) ↦
        dualFun f A σ ((toWeakSpace ℝ (H × ℝ)).symm w).1 ((toWeakSpace ℝ (H × ℝ)).symm w).2)
      (toWeakSpace ℝ (H × ℝ) (y₀, c₀)) := by
  have heq : (fun w : WeakSpace ℝ (H × ℝ) ↦
      dualFun f A σ ((toWeakSpace ℝ (H × ℝ)).symm w).1 ((toWeakSpace ℝ (H × ℝ)).symm w).2) =
      fun w ↦ ⨅ q : X × H, augLagTerm f A σ q.1
        ((toWeakSpace ℝ (H × ℝ)).symm w).1 ((toWeakSpace ℝ (H × ℝ)).symm w).2 q.2 :=
    funext fun w ↦ dualFun_eq_iInf_prod f A σ _ _
  rw [heq]
  refine upperSemicontinuousAt_iInf fun ⟨x, z⟩ ↦ ?_
  have hσ_bot : σ z ≠ ⊥ :=
    (lt_of_lt_of_le (EReal.bot_lt_coe 0) (by simpa only [EReal.coe_zero] using hσ_nonneg z)).ne'
  by_cases hσ_top : σ z = ⊤
  · intro b hb
    have hval_top : augLagTerm f A σ x y₀ c₀ z = ⊤ := by
      rw [augLagTerm_apply, hσ_top, EReal.coe_mul_top_of_pos hc₀]
      exact EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr ⟨hf_bot (x, z), by simp⟩)
    change augLagTerm f A σ x ((toWeakSpace ℝ (H × ℝ)).symm (toWeakSpace ℝ (H × ℝ) (y₀, c₀))).1
      ((toWeakSpace ℝ (H × ℝ)).symm (toWeakSpace ℝ (H × ℝ) (y₀, c₀))).2 z < b at hb
    rw [LinearEquiv.symm_apply_apply, hval_top] at hb
    exact False.elim (not_top_lt hb)
  · lift σ z to ℝ using ⟨hσ_top, hσ_bot⟩ with sz hsz
    by_cases hfx_top : f (x, z) = ⊤
    · intro b hb
      change augLagTerm f A σ x ((toWeakSpace ℝ (H × ℝ)).symm (toWeakSpace ℝ (H × ℝ) (y₀, c₀))).1
        ((toWeakSpace ℝ (H × ℝ)).symm (toWeakSpace ℝ (H × ℝ) (y₀, c₀))).2 z < b at hb
      simp [augLagTerm_apply, hfx_top, ← hsz, ← EReal.coe_mul] at hb
    · lift f (x, z) to ℝ using ⟨hfx_top, hf_bot (x, z)⟩ with rx hrx
      let L₁ : StrongDual ℝ (H × ℝ) :=
        -(innerRightCLM (A z)).comp (ContinuousLinearMap.fst ℝ H ℝ)
      let L₂ : StrongDual ℝ (H × ℝ) := sz • ContinuousLinearMap.snd ℝ H ℝ
      let L : StrongDual ℝ (H × ℝ) := L₁ + L₂
      have hterm_eq : (fun w : WeakSpace ℝ (H × ℝ) ↦ augLagTerm f A σ x
          ((toWeakSpace ℝ (H × ℝ)).symm w).1 ((toWeakSpace ℝ (H × ℝ)).symm w).2 z) =
          fun w ↦ ((rx + L ((toWeakSpace ℝ (H × ℝ)).symm w) : ℝ) : EReal) := by
        ext w
        have hLp : L ((toWeakSpace ℝ (H × ℝ)).symm w) =
            -inner ℝ (A z) ((toWeakSpace ℝ (H × ℝ)).symm w).1 +
              ((toWeakSpace ℝ (H × ℝ)).symm w).2 * sz := by
          simp [L, L₁, L₂, innerRightCLM, mul_comm]
        rw [augLagTerm_apply, ← hrx, ← hsz, ← EReal.coe_mul, sub_eq_add_neg, ← EReal.coe_neg,
          ← EReal.coe_add, ← EReal.coe_add, add_assoc, hLp]
      rw [hterm_eq]
      exact (continuous_coe_real_ereal.comp
        (continuous_const.add
          (WeakBilin.eval_continuous (topDualPairing ℝ (H × ℝ)).flip L))).upperSemicontinuous _

/-- Norm on a real normed space coerced to `EReal` is weakly lower semicontinuous. -/
theorem isWeakLsc_coe_norm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    IsWeakLsc (fun x : E ↦ ((‖x‖ : ℝ) : EReal)) := by
  rw [isWeakLsc_iff_isWeaklyClosed_epigraph]
  have hepi_conv : Convex ℝ (epigraph (fun x : E ↦ ((‖x‖ : ℝ) : EReal))) := by
    rintro ⟨x₁, t₁⟩ h1 ⟨x₂, t₂⟩ h2 a b ha hb hab
    rw [mem_epigraph_iff] at h1 h2 ⊢
    have h1' : ‖x₁‖ ≤ t₁ := EReal.coe_le_coe_iff.mp h1
    have h2' : ‖x₂‖ ≤ t₂ := EReal.coe_le_coe_iff.mp h2
    change ((‖a • x₁ + b • x₂‖ : ℝ) : EReal) ≤ ((a * t₁ + b * t₂ : ℝ) : EReal)
    rw [EReal.coe_le_coe_iff]
    calc ‖a • x₁ + b • x₂‖
        ≤ ‖a • x₁‖ + ‖b • x₂‖ := norm_add_le _ _
      _ = a * ‖x₁‖ + b * ‖x₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * t₁ + b * t₂ := add_le_add (mul_le_mul_of_nonneg_left h1' ha)
          (mul_le_mul_of_nonneg_left h2' hb)
  have hepi_cl : IsClosed (epigraph (fun x : E ↦ ((‖x‖ : ℝ) : EReal))) := by
    have heq : epigraph (fun x : E ↦ ((‖x‖ : ℝ) : EReal)) =
        {p : E × ℝ | ‖p.1‖ ≤ p.2} := by
      ext p; simp [mem_epigraph_iff]
    rw [heq]
    exact isClosed_le (continuous_norm.comp continuous_fst) continuous_snd
  have hwc_eq : weakClosure (epigraph (fun x : E ↦ ((‖x‖ : ℝ) : EReal))) =
      epigraph (fun x : E ↦ ((‖x‖ : ℝ) : EReal)) := by
    rw [weakClosure_eq_closure_of_convex hepi_conv, hepi_cl.closure_eq]
  rw [← hwc_eq]
  exact isWeaklyClosed_weakClosure _

/-- **Infinite-dimensional counterexample to joint upper semicontinuity of $q$ at $c = 0$ when
$\sigma$ takes $+\infty$.** On the real Hilbert space $X = H = \ell^2(\mathbb{N}) =
\mathrm{lp}(\mathbb{N}, 2)$, let $\varphi(x) = \|x\| + 1$, $f(x, z) = \|x\| + (1 -
\langle z, e_0 \rangle)_+$ where $e_0 = \mathrm{lp.single}\;2\;0\;1$, $A = 0$, and
$\sigma = \delta_{\{0\}}$. Then `IsDualizingParam φ f`, `(H0)`–`(H2)`, `(A_0)`–`(A_1)`, and
`IsAugmentingCoercive σ` all hold, yet under $0 \cdot (+\infty) = 0$, $q(0, 0) = 0$ whereas
$q(0, c) = 1$ for all $c > 0$, so $(y, c) \mapsto q(y, c)$ fails both norm and weak upper
semicontinuity on $H \times \mathbb{R}_+$ at $(0, 0)$. -/
theorem exists_not_upperSemicontinuousOn_dualFun_at_zero_lp2 :
    let H : Type := ↥(lp (fun _ : ℕ ↦ ℝ) 2)
    let e₀ : H := lp.single 2 0 (1 : ℝ)
    let φ : H → EReal := fun x ↦ ((‖x‖ + 1 : ℝ) : EReal)
    let f : H × H → EReal := fun p ↦ ((‖p.1‖ + max 0 (1 - inner ℝ p.2 e₀) : ℝ) : EReal)
    let A : H → H := fun _ ↦ 0
    let σ : H → EReal := erealIndicator ({0} : Set H)
    IsDualizingParam φ f ∧ IsProperWeakLsc φ ∧ IsLevelWeaklyCompact φ ∧
      IsProperWeakLevelCompact f ∧ IsNormBoundedBy A σ ∧ IsInnerWeakUsc A ∧
      IsAugmentingCoercive σ ∧ dualFun f A σ 0 0 = 0 ∧
      (∀ c : ℝ, 0 < c → dualFun f A σ 0 c = 1) ∧
      ¬ UpperSemicontinuousWithinAt (fun p : H × ℝ ↦ dualFun f A σ p.1 p.2)
        {p : H × ℝ | 0 ≤ p.2} (0, 0) ∧
      ¬ UpperSemicontinuousWithinAt
        (fun p : WeakSpace ℝ (H × ℝ) ↦
          dualFun f A σ ((toWeakSpace ℝ (H × ℝ)).symm p).1 ((toWeakSpace ℝ (H × ℝ)).symm p).2)
        (toWeakSpace ℝ (H × ℝ) '' {p : H × ℝ | 0 ≤ p.2}) (toWeakSpace ℝ (H × ℝ) (0, 0)) := by
  intro H e₀ φ f A σ
  have hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
  have hparam : IsDualizingParam φ f := isDualizingParam_iff.mpr fun x ↦ by
    change ((‖x‖ + max 0 (1 - inner ℝ (0 : H) e₀) : ℝ) : EReal) = ((‖x‖ + 1 : ℝ) : EReal)
    simp
  have hφ_prop : IsProper φ := isProper_iff.mpr
    ⟨fun x ↦ EReal.bot_lt_coe _, ⟨0, mem_effectiveDomain_iff.mpr (EReal.coe_lt_top _)⟩⟩
  have hφ_lsc : IsWeakLsc φ := by
    have heq : φ = fun x : H ↦ ((‖x‖ : ℝ) : EReal) + (1 : EReal) := by
      ext x; simp [φ, ← EReal.coe_one, ← EReal.coe_add]
    rw [heq]
    exact isWeakLsc_coe_norm.add (isWeakLsc_const 1)
  have hφ_coerc : IsCoercive φ := by
    rw [isCoercive_iff_forall_sublevelSet_isBounded]
    intro α
    refine isBounded_iff_forall_norm_le.mpr ⟨α, fun x hx ↦ ?_⟩
    have hx' : ‖x‖ + 1 ≤ α := EReal.coe_le_coe_iff.mp ((mem_sublevelSet_iff (g := φ)).mp hx)
    linarith
  have hH1 : IsLevelWeaklyCompact φ := isLevelWeaklyCompact_iff.mpr
    ((isCoercive_iff_forall_sublevelSet_isWeaklyCompact hrefl hφ_lsc).mp hφ_coerc)
  have hf_prop : IsProper f := isProper_iff.mpr
    ⟨fun p ↦ EReal.bot_lt_coe _, ⟨(0, 0), mem_effectiveDomain_iff.mpr (EReal.coe_lt_top _)⟩⟩
  have hf_lsc : IsWeakLsc f := by
    have hfst : IsWeakLsc (fun p : H × H ↦ ((‖p.1‖ : ℝ) : EReal)) :=
      isWeakLsc_coe_norm.comp_isWeakWeakContinuous
        (isWeakWeakContinuous_clm (ContinuousLinearMap.fst ℝ H H))
    let ℓe₀ : StrongDual ℝ (H × H) :=
      -(innerRightCLM e₀).comp (ContinuousLinearMap.snd ℝ H H)
    have hsnd1 : IsWeakLsc (fun p : H × H ↦ ((1 - inner ℝ p.2 e₀ : ℝ) : EReal)) := by
      have heq : (fun p : H × H ↦ ((1 - inner ℝ p.2 e₀ : ℝ) : EReal)) =
          fun p : H × H ↦ (1 : EReal) + (ℓe₀ p : EReal) := by
        ext p
        have hℓp : ℓe₀ p = -inner ℝ p.2 e₀ := by
          simp [ℓe₀, innerRightCLM, real_inner_comm]
        rw [hℓp, ← EReal.coe_one, ← EReal.coe_add, sub_eq_add_neg]
      rw [heq]
      exact (isWeakLsc_const 1).add (isWeakLsc_coe_strongDual ℓe₀)
    have hsnd : IsWeakLsc (fun p : H × H ↦ ((max 0 (1 - inner ℝ p.2 e₀) : ℝ) : EReal)) := by
      have hsup : IsWeakLsc (fun p : H × H ↦
          ⨆ b : Bool, if b then (0 : EReal) else ((1 - inner ℝ p.2 e₀ : ℝ) : EReal)) :=
        IsWeakLsc.iSup fun b ↦ Bool.casesOn b hsnd1 (isWeakLsc_const 0)
      have heq : (fun p : H × H ↦ ((max 0 (1 - inner ℝ p.2 e₀) : ℝ) : EReal)) =
          fun p ↦ ⨆ b : Bool, if b then (0 : EReal) else ((1 - inner ℝ p.2 e₀ : ℝ) : EReal) := by
        ext p
        rw [iSup_bool_eq]
        simp only [ ↓reduceIte, Bool.false_eq_true]
        rcases le_total (0 : ℝ) (1 - inner ℝ p.2 e₀) with hle | hle
        · rw [max_eq_right hle, max_eq_right (EReal.coe_nonneg.mpr hle)]
        · rw [max_eq_left hle, max_eq_left (EReal.coe_nonpos.mpr hle)]
          exact EReal.coe_zero
      rwa [heq]
    have hf_eq : f = fun p : H × H ↦
        ((‖p.1‖ : ℝ) : EReal) + ((max 0 (1 - inner ℝ p.2 e₀) : ℝ) : EReal) := by
      ext p; simp [f, ← EReal.coe_add]
    rw [hf_eq]
    exact hfst.add hsnd
  have hf_wlc : IsWeaklyLevelCompact f := isWeaklyLevelCompact_iff.mpr fun zbar α ↦ by
    let B : Set H := Metric.closedBall 0 α
    refine ⟨univ, B, ?_, mem_univ zbar,
      isWeaklyCompact_of_isBounded_isClosed_convex hrefl isBounded_closedBall isClosed_closedBall
        (convex_closedBall 0 α), fun z _ x hx ↦ ?_⟩
    · rw [isWeaklyOpen_iff, image_univ_of_surjective (toWeakSpace ℝ H).surjective]
      exact isOpen_univ
    · have hle : f (x, z) ≤ (α : EReal) :=
        (mem_sublevelSet_iff (g := fun x ↦ f (x, z))).mp hx
      change ((‖x‖ + max 0 (1 - inner ℝ z e₀) : ℝ) : EReal) ≤ (α : EReal) at hle
      have hx' : ‖x‖ + max 0 (1 - inner ℝ z e₀) ≤ α := EReal.coe_le_coe_iff.mp hle
      rw [mem_closedBall_zero_iff]
      linarith [le_max_left (0 : ℝ) (1 - inner ℝ z e₀)]
  have hA0 : IsNormBoundedBy A σ := isNormBoundedBy_iff.mpr fun z ↦ by
    simp only [A, norm_zero, EReal.coe_zero, σ]
    exact erealIndicator_nonneg _ z
  have hA1 : IsInnerWeakUsc A :=
    isInnerWeakUsc_iff.mpr fun y ↦ by simpa [A] using isWeakUsc_const (0 : EReal)
  have hσ_aug : IsAugmentingCoercive σ := isAugmentingCoercive_iff.mpr (by
    refine ⟨isProper_erealIndicator_iff.mpr (singleton_nonempty 0),
      isWeaklyClosed_iff_isWeakLsc_erealIndicator.mp (isWeaklyClosed_singleton 0),
      isCoercive_iff_forall_sublevelSet_isBounded.mpr fun α ↦ ?_,
      isZeroUniqueMinimizer_iff.mpr ⟨erealIndicator_singleton_self 0, fun z hz ↦ ?_⟩⟩
    · refine isBounded_singleton (x := (0 : H)) |>.subset fun z hz ↦ ?_
      by_contra hne
      have htop : σ z = ⊤ := erealIndicator_of_notMem (mem_singleton_iff.not.mpr hne)
      exact not_lt_of_ge (htop ▸ (mem_sublevelSet_iff (g := σ)).mp hz) (EReal.coe_lt_top α)
    · change 0 < erealIndicator ({0} : Set H) z
      rw [erealIndicator_of_notMem (mem_singleton_iff.not.mpr hz)]
      exact EReal.zero_lt_top)
  have he₀_inner : inner ℝ e₀ e₀ = 1 := by
    rw [real_inner_self_eq_norm_sq]
    have hnorm : ‖e₀‖ = 1 := by
      change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖ = 1
      rw [lp.norm_single two_pos, norm_one]
    rw [hnorm, one_pow]
  have hq00 : dualFun f A σ 0 0 = 0 := by
    rw [dualFun_eq_iInf_prod]
    refine le_antisymm ?_ (le_iInf fun ⟨x, z⟩ ↦ ?_)
    · refine (iInf_le (fun p : H × H ↦ augLagTerm f A σ p.1 0 0 p.2) (0, e₀)).trans ?_
      rw [augLagTerm_apply]
      change ((‖(0 : H)‖ + max 0 (1 - inner ℝ e₀ e₀) : ℝ) : EReal) -
        ((inner ℝ (0 : H) (0 : H) : ℝ) : EReal) + (0 : EReal) * σ e₀ ≤ 0
      rw [he₀_inner]
      simp
    · rw [augLagTerm_apply]
      change (0 : EReal) ≤
        ((‖x‖ + max 0 (1 - inner ℝ z e₀) : ℝ) : EReal) -
          ((inner ℝ (0 : H) (0 : H) : ℝ) : EReal) + (0 : EReal) * σ z
      simp only [inner_zero_left, EReal.coe_zero, sub_zero, zero_mul, add_zero, EReal.coe_nonneg]
      linarith [norm_nonneg x, le_max_left (0 : ℝ) (1 - inner ℝ z e₀)]
  have hq0c : ∀ c : ℝ, 0 < c → dualFun f A σ 0 c = 1 := fun c hc ↦ by
    rw [dualFun_eq_iInf_prod]
    refine le_antisymm ?_ (le_iInf fun ⟨x, z⟩ ↦ ?_)
    · refine (iInf_le (fun p : H × H ↦ augLagTerm f A σ p.1 0 c p.2) (0, 0)).trans ?_
      rw [augLagTerm_apply]
      change ((‖(0 : H)‖ + max 0 (1 - inner ℝ (0 : H) e₀) : ℝ) : EReal) -
        ((inner ℝ (0 : H) (0 : H) : ℝ) : EReal) + (c : EReal) * erealIndicator ({0} : Set H) 0 ≤ 1
      simp
    · by_cases hz : z = 0
      · subst hz
        rw [augLagTerm_apply]
        change (1 : EReal) ≤
          ((‖x‖ + max 0 (1 - inner ℝ (0 : H) e₀) : ℝ) : EReal) -
            ((inner ℝ (0 : H) (0 : H) : ℝ) : EReal) +
            (c : EReal) * erealIndicator ({0} : Set H) 0
        simp only [inner_zero_left, sub_zero, EReal.coe_zero, erealIndicator_singleton_self,
          mul_zero, add_zero]
        have hm : max (0 : ℝ) 1 = 1 := max_eq_right zero_le_one
        rw [hm]
        exact EReal.coe_le_coe_iff.mpr (by linarith [norm_nonneg x] : (1 : ℝ) ≤ ‖x‖ + 1)
      · have hσz : σ z = ⊤ := erealIndicator_of_notMem (mem_singleton_iff.not.mpr hz)
        rw [augLagTerm_apply]
        change (1 : EReal) ≤ f (x, z) - ((inner ℝ (A z) 0 : ℝ) : EReal) + (c : EReal) * σ z
        rw [hσz, EReal.coe_mul_top_of_pos hc, sub_eq_add_neg,
          EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, by simp⟩)]
        exact le_top
  have hnot_usc : ¬ UpperSemicontinuousWithinAt (fun p : H × ℝ ↦ dualFun f A σ p.1 p.2)
      {p : H × ℝ | 0 ≤ p.2} (0, 0) := fun husc ↦ by
    have hlt : dualFun f A σ 0 0 < ((1 / 2 : ℝ) : EReal) := by
      rw [hq00]; exact EReal.coe_pos.mpr (by norm_num)
    have hev := husc ((1 / 2 : ℝ) : EReal) hlt
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    let c₁ : ℝ := δ / 2
    have hc₁_pos : 0 < c₁ := half_pos hδ_pos
    have hdist : dist ((0 : H), c₁) (0, 0) < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos hc₁_pos,
        max_eq_right hc₁_pos.le]
      exact half_lt_self hδ_pos
    have h1 : dualFun f A σ 0 c₁ < ((1 / 2 : ℝ) : EReal) := hδ hdist hc₁_pos.le
    rw [hq0c c₁ hc₁_pos] at h1
    exact not_lt_of_ge (EReal.coe_le_coe_iff.mpr (by norm_num : (1 / 2 : ℝ) ≤ 1))
      (by simpa using h1)
  have hnot_wusc :
      ¬ UpperSemicontinuousWithinAt
        (fun p : WeakSpace ℝ (H × ℝ) ↦
          dualFun f A σ ((toWeakSpace ℝ (H × ℝ)).symm p).1 ((toWeakSpace ℝ (H × ℝ)).symm p).2)
        (toWeakSpace ℝ (H × ℝ) '' {p : H × ℝ | 0 ≤ p.2}) (toWeakSpace ℝ (H × ℝ) (0, 0)) := by
    intro hwusc
    apply hnot_usc
    have hcont : Continuous (toWeakSpace ℝ (H × ℝ)) := (toWeakSpaceCLM ℝ (H × ℝ)).continuous
    have hcomp := hwusc.comp hcont.continuousWithinAt
      (mapsTo_image (toWeakSpace ℝ (H × ℝ)) {p : H × ℝ | 0 ≤ p.2})
    simpa [Function.comp_def] using hcomp
  exact ⟨hparam, isProperWeakLsc_iff.mpr ⟨hφ_prop, hφ_lsc⟩, hH1,
    isProperWeakLevelCompact_iff.mpr ⟨hf_prop, hf_lsc, hf_wlc⟩, hA0, hA1, hσ_aug,
    hq00, hq0c, hnot_usc, hnot_wusc⟩

/-- **Monotonicity of the dual function in $c$.** Whenever $\sigma(z) \ge 0$ for all $z \in H$ and
$c_1 \le c$, $q(y, c_1) \le q(y, c)$ for all $y \in H$. -/
theorem dualFun_mono_right {X H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : X × H → EReal) (A : H → H) {σ : H → EReal} (hσ_nonneg : ∀ z, 0 ≤ σ z)
    (y : H) {c₁ c : ℝ} (hcc : c₁ ≤ c) :
    dualFun f A σ y c₁ ≤ dualFun f A σ y c := by
  rw [dualFun_eq_iInf_prod, dualFun_eq_iInf_prod]
  refine iInf_mono fun ⟨x, z⟩ ↦ ?_
  rw [augLagTerm_apply, augLagTerm_apply]
  refine add_le_add_right ?_ _
  exact mul_le_mul_of_nonneg_right (EReal.coe_le_coe_iff.mpr hcc) (hσ_nonneg z)

/-- If $(y, c_1) \in S(D)$ and $c \ge c_1$, then $(y, c) \in S(D)$ (assuming $\sigma \ge 0$). -/
theorem dualSolSet_mono_right {X H : Type*}
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : X × H → EReal) (A : H → H) {σ : H → EReal} (hσ_nonneg : ∀ z, 0 ≤ σ z)
    {y : H} {c₁ c : ℝ} (hsol : (y, c₁) ∈ dualSolSet (dualFun f A σ)) (hcc : c₁ ≤ c) :
    (y, c) ∈ dualSolSet (dualFun f A σ) := by
  rcases mem_dualSolSet_iff.mp hsol with ⟨hc₁, heq₁⟩
  have hc : 0 ≤ c := hc₁.trans hcc
  refine mem_dualSolSet_iff.mpr ⟨hc, le_antisymm (le_dualValue _ y hc) ?_⟩
  rw [← heq₁]
  exact dualFun_mono_right f A hσ_nonneg y hcc

/-- Pointwise weak duality: if $f$ is a dualizing parameterization for $\varphi$,
`IsNormBoundedBy A σ` holds, and $\sigma(0) = 0$, then $q(y, c) \le M_P$ for every $y \in H$ and
$c \in \mathbb{R}$. -/
theorem dualFun_le_primalValue {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : X → EReal} {f : X × H → EReal} (hparam : IsDualizingParam φ f)
    {A : H → H} {σ : H → EReal} (hA0 : IsNormBoundedBy A σ) (hσ0 : σ 0 = 0)
    (y : H) (c : ℝ) :
    dualFun f A σ y c ≤ primalValue φ := by
  rw [dualFun_def, primalValue_def]
  refine iInf_mono fun x ↦ ?_
  rw [augLagrangian_apply]
  refine (iInf_le (fun z ↦ augLagTerm f A σ x y c z) 0).trans ?_
  rw [augLagTerm_apply, hparam.apply_zero x, hA0.map_zero hσ0, inner_zero_left, EReal.coe_zero,
    sub_zero, hσ0, mul_zero, add_zero]

/-- **Weak duality.** Under `IsDualizingParam φ f`, `IsNormBoundedBy A σ`, and $\sigma(0) = 0$, the
optimal dual value never exceeds the optimal primal value: $M_D \le M_P$. -/
theorem weakDuality {X H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : X → EReal} {f : X × H → EReal} (hparam : IsDualizingParam φ f)
    {A : H → H} {σ : H → EReal} (hA0 : IsNormBoundedBy A σ) (hσ0 : σ 0 = 0) :
    dualValue (dualFun f A σ) ≤ primalValue φ :=
  dualValue_le_iff.mpr fun y c _ ↦ dualFun_le_primalValue hparam hA0 hσ0 y c

end DualFunctionProperties

end Papers.arxiv_2302_02072
