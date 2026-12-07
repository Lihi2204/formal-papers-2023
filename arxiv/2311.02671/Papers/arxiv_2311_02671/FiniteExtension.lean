module

/- Source paper attribution (adapted work):
   Adapted from: John M. Ball and Christopher L. Horner, "Extension of convex functions
   from a hyperplane to a half-space", arXiv:2311.02671v2,
   https://arxiv.org/abs/2311.02671v2 (Calc. Var. PDE 2024,
   https://doi.org/10.1007/s00526-024-02719-3). Copyright (c) 2023-2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Operations
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Finite Convex Extensions from a Hyperplane to a Half-Space

This file formalizes the quadratic perspective function `θ`, two constructions of a lower
semicontinuous convex extension of a proper lower semicontinuous convex function
`Φ : ℝ^n → (-∞, ∞]` from `{0} × ℝ^n` to `[0, ∞) × ℝ^n` that is finite on `(0, ∞) × ℝ^n` and
converges to `Φ(y)` as `x → 0+`, and the strict convexity preservation results used prior to
mollification.

Functions on `[0, ∞) × ℝ^n` are represented globally as `φ : ℝ × EuclideanSpace ℝ (Fin n) → EReal`
taking the value `⊤` on `{p | p.1 < 0}`, so convexity of the real epigraph and global lower
semicontinuity restrict cleanly to the closed half-space `[0, ∞) × ℝ^n`.

## Main declarations

* `Papers.arxiv_2311_02671.benamouBrenierQuad`: the quadratic perspective function
  `θ(x, y) = ‖y‖^2 / x` for `x > 0`, `0` at `(0, 0)`, and `⊤` elsewhere, together with its
  algebraic convexity identity `Papers.arxiv_2311_02671.benamouBrenierQuad_convex_identity`,
  epigraph convexity, and lower semicontinuity.
* `Papers.arxiv_2311_02671.eq_iSup_affine_minorants`: representation of a lower semicontinuous
  convex function `Φ : EuclideanSpace ℝ (Fin n) → EReal` (never `⊥`) as the supremum of its
  affine minorants.
* `Papers.arxiv_2311_02671.affineSupExtension`,
  `Papers.arxiv_2311_02671.exists_finiteExtension_firstProof`: the first construction of a finite,
  lower semicontinuous, convex, strictly decreasing extension to `[0, ∞) × ℝ^n` via superlinearly
  penalized affine minorants.
* `Papers.arxiv_2311_02671.infConvQuadExtension`,
  `Papers.arxiv_2311_02671.exists_finiteExtension_secondProof`: the second construction via
  infimal convolution with `benamouBrenierQuad`, including global affine minorants, continuity on
  `(0, ∞) × ℝ^n`, and right-hand limits at `x = 0`.
* `Papers.arxiv_2311_02671.strictConvexOn_add_fst`: adding a strictly convex function of the first
  coordinate to a convex function that is strictly convex in the second coordinate yields joint
  strict convexity.
* `Papers.arxiv_2311_02671.existsUnique_min_infConvQuad`,
  `Papers.arxiv_2311_02671.strictConvexOn_snd_infConvQuadExtension`,
  `Papers.arxiv_2311_02671.exists_strictConvex_finiteExtension`,
  `Papers.arxiv_2311_02671.strictConvexOn_infConvQuadExtension_add_sq`: existence and uniqueness of
  infimal-convolution minimizers and preservation of strict convexity.

## Source correspondence

Formalizes Section 2 of Ball and Horner (`arXiv:2311.02671v2`), specifically:
* Equation (1) (`benamouBrenierQuad`) and equation (9) (`benamouBrenierQuad_convex_identity`);
* Proposition 1 via the 1st proof (equations (2)–(8): `eq_iSup_affine_minorants`,
  `affineSupExtension`, `exists_finiteExtension_firstProof`) and 2nd proof (equations (10)–(14):
  `infConvQuadExtension`, `exists_finiteExtension_secondProof`);
* Lemma 1 (`strictConvexOn_add_fst`);
* Corollary 2 (equation (16): `existsUnique_min_infConvQuad`,
  `strictConvexOn_snd_infConvQuadExtension`, `exists_strictConvex_finiteExtension`).
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2311_02671

/-! ### Private auxiliary lemmas -/

private lemma exists_lt_between {a : ℝ} {b : EReal} (h : (a : EReal) < b) :
    ∃ t : ℝ, a < t ∧ (t : EReal) < b := by
  cases b with
  | bot => exact absurd h (not_lt_of_ge bot_le)
  | top => exact ⟨a + 1, by linarith, EReal.coe_lt_top _⟩
  | coe s =>
    rw [EReal.coe_lt_coe_iff] at h
    exact ⟨(a + s) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩

private lemma sub_lt_of_coe_lt_add {a : EReal} {b c : ℝ} (h : (c : EReal) < a + (b : EReal)) :
    ((c - b : ℝ) : EReal) < a := by
  cases a with
  | bot => rw [EReal.bot_add] at h; exact absurd h (not_lt_of_ge bot_le)
  | top => exact EReal.coe_lt_top _
  | coe s =>
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at h
    exact EReal.coe_lt_coe_iff.mpr (by linarith)

private lemma le_sub_of_add_coe_le {a : EReal} {b c : ℝ} (h : a + (b : EReal) ≤ (c : EReal)) :
    a ≤ ((c - b : ℝ) : EReal) := by
  cases a with
  | bot => exact bot_le
  | top => rw [EReal.top_add_coe] at h; exact absurd h (EReal.coe_lt_top c).not_ge
  | coe s =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h
    exact EReal.coe_le_coe_iff.mpr (by linarith)

private lemma ne_top_of_add_lt_coe {a b : EReal} {r : ℝ} (hb : b ≠ ⊥) (h : a + b < (r : EReal)) :
    a ≠ ⊤ := by
  intro ha
  rw [ha, EReal.top_add_of_ne_bot hb] at h
  exact (EReal.coe_lt_top r).not_gt h

private lemma norm_convex_combo_sq {n : ℕ} {a b : ℝ} (hab : a + b = 1)
    (v₁ v₂ : EuclideanSpace ℝ (Fin n)) :
    ‖a • v₁ + b • v₂‖ ^ 2 = a * ‖v₁‖ ^ 2 + b * ‖v₂‖ ^ 2 - a * b * ‖v₁ - v₂‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  have ha : a ^ 2 = a - a * b := by rw [show a = 1 - b by linarith]; ring
  have hb : b ^ 2 = b - a * b := by rw [show b = 1 - a by linarith]; ring
  rw [ha, hb]
  ring

private lemma lowerSemicontinuous_ite_nonneg_fst {n : ℕ}
    {g : ℝ × EuclideanSpace ℝ (Fin n) → EReal} (hg : LowerSemicontinuous g) :
    LowerSemicontinuous fun p ↦ if 0 ≤ p.1 then g p else ⊤ := by
  intro p c hc
  dsimp only at hc
  by_cases hp : 0 ≤ p.1
  · simp only [hp, ↓reduceIte] at hc
    filter_upwards [hg p c hc] with q hq
    by_cases hq0 : 0 ≤ q.1
    · simpa [hq0] using hq
    · simp only [hq0, ↓reduceIte]
      exact hc.trans_le le_top
  · simp only [hp, ↓reduceIte] at hc
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds (not_le.mp hp)] with q hq
    simpa [not_le.mpr hq] using hc

private lemma lowerSemicontinuous_add_coe {α : Type*} [TopologicalSpace α]
    {f : α → EReal} {h : α → ℝ} (hf : LowerSemicontinuous f) (hh : Continuous h) :
    LowerSemicontinuous fun x ↦ f x + (h x : EReal) := by
  intro x c hc
  dsimp only at hc
  rw [gt_iff_lt] at hc
  cases c with
  | bot =>
    have hfx : ⊥ < f x := bot_lt_iff_ne_bot.mpr fun h0 ↦ by
      rw [h0, EReal.bot_add] at hc; exact lt_irrefl ⊥ hc
    filter_upwards [hf x ⊥ hfx] with y hy
    exact bot_lt_iff_ne_bot.mpr (EReal.add_ne_bot_iff.mpr ⟨hy.ne', EReal.coe_ne_bot _⟩)
  | top => exact absurd hc (not_lt_of_ge le_top)
  | coe r =>
    obtain ⟨t, hrt, htf⟩ := exists_lt_between (sub_lt_of_coe_lt_add hc)
    have hh_ev : ∀ᶠ y in 𝓝 x, r - t < h y :=
      hh.continuousAt.eventually (Ioi_mem_nhds (by linarith))
    filter_upwards [hf x t htf, hh_ev] with y hyf hyh
    calc (r : EReal) = (t : EReal) + ((r - t : ℝ) : EReal) := by rw [← EReal.coe_add]; congr 1; ring
      _ < f y + (h y : EReal) := EReal.add_lt_add hyf (EReal.coe_lt_coe_iff.mpr hyh)

private lemma lowerSemicontinuous_add_fst_of_continuousOn {n : ℕ}
    {g : ℝ × EuclideanSpace ℝ (Fin n) → EReal} {ψ : ℝ → ℝ}
    (hg : LowerSemicontinuous g) (hg_neg : ∀ p, p.1 < 0 → g p = ⊤)
    (hψ : ContinuousOn ψ (Ici 0)) :
    LowerSemicontinuous fun p ↦ g p + ((ψ p.1 : ℝ) : EReal) := by
  intro p c hc
  dsimp only at hc
  rw [gt_iff_lt] at hc
  by_cases hp : p.1 < 0
  · rw [hg_neg p hp, EReal.top_add_coe] at hc
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hp] with q hq
    rw [hg_neg q hq, EReal.top_add_coe]
    exact hc
  · cases c with
    | bot =>
      have hg_bot : ⊥ < g p := bot_lt_iff_ne_bot.mpr fun h0 ↦ by
        rw [h0, EReal.bot_add] at hc; exact lt_irrefl ⊥ hc
      filter_upwards [hg p ⊥ hg_bot] with q hq
      exact bot_lt_iff_ne_bot.mpr (EReal.add_ne_bot_iff.mpr ⟨hq.ne', EReal.coe_ne_bot _⟩)
    | top => exact absurd hc (not_lt_of_ge le_top)
    | coe r =>
      obtain ⟨t, hrt, htg⟩ := exists_lt_between (sub_lt_of_coe_lt_add hc)
      have hψ_ev : ∀ᶠ x in 𝓝 p.1, 0 ≤ x → r - t < ψ x :=
        eventually_nhdsWithin_iff.mp
          ((hψ p.1 (not_lt.mp hp)).preimage_mem_nhdsWithin (Ioi_mem_nhds (by linarith)))
      filter_upwards [hg p t htg, continuous_fst.continuousAt.eventually hψ_ev] with q hqg hqψ
      by_cases hq0 : 0 ≤ q.1
      · calc (r : EReal) = (t : EReal) + ((r - t : ℝ) : EReal) := by
              rw [← EReal.coe_add]; congr 1; ring
          _ < g q + (ψ q.1 : EReal) := EReal.add_lt_add hqg (EReal.coe_lt_coe_iff.mpr (hqψ hq0))
      · rw [hg_neg q (not_le.mp hq0), EReal.top_add_coe]
        exact EReal.coe_lt_top r

private lemma convex_epigraph_add_fst_of_convexOn {n : ℕ}
    {g : ℝ × EuclideanSpace ℝ (Fin n) → EReal} {ψ : ℝ → ℝ}
    (hg : Convex ℝ {p : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ | g p.1 ≤ p.2})
    (hg_neg : ∀ p, p.1 < 0 → g p = ⊤) (hψ : ConvexOn ℝ (Ici 0) ψ) :
    Convex ℝ {p : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ |
      g p.1 + ((ψ p.1.1 : ℝ) : EReal) ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq] at hp₁ hp₂ ⊢
  have h1 : 0 ≤ p₁.1.1 := not_lt.mp fun h ↦ by
    rw [hg_neg p₁.1 h, EReal.top_add_coe] at hp₁; exact (EReal.coe_lt_top p₁.2).not_ge hp₁
  have h2 : 0 ≤ p₂.1.1 := not_lt.mp fun h ↦ by
    rw [hg_neg p₂.1 h, EReal.top_add_coe] at hp₂; exact (EReal.coe_lt_top p₂.2).not_ge hp₂
  have hcomb := hg (x := (p₁.1, p₁.2 - ψ p₁.1.1)) (le_sub_of_add_coe_le hp₁)
    (y := (p₂.1, p₂.2 - ψ p₂.1.1)) (le_sub_of_add_coe_le hp₂) ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb
  have hψ_comb := hψ.2 h1 h2 ha hb hab
  simp only [smul_eq_mul] at hψ_comb
  change g (a • p₁.1 + b • p₂.1) + ((ψ (a * p₁.1.1 + b * p₂.1.1) : ℝ) : EReal) ≤
    ((a * p₁.2 + b * p₂.2 : ℝ) : EReal)
  calc g (a • p₁.1 + b • p₂.1) + ((ψ (a * p₁.1.1 + b * p₂.1.1) : ℝ) : EReal)
      ≤ ((a * (p₁.2 - ψ p₁.1.1) + b * (p₂.2 - ψ p₂.1.1) : ℝ) : EReal) +
          ((a * ψ p₁.1.1 + b * ψ p₂.1.1 : ℝ) : EReal) :=
        add_le_add hcomb (EReal.coe_le_coe_iff.mpr hψ_comb)
    _ = ((a * p₁.2 + b * p₂.2 : ℝ) : EReal) := by rw [← EReal.coe_add]; congr 1; ring

private lemma tendsto_nhdsGT_zero_of_lsc_of_le {n : ℕ}
    {φ : ℝ × EuclideanSpace ℝ (Fin n) → EReal} {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hφ_lsc : LowerSemicontinuous φ) (hφ_zero : ∀ y, φ (0, y) = Φ y)
    (hφ_le : ∀ y, ∀ x > 0, φ (x, y) ≤ Φ y) (y : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun x ↦ φ (x, y)) (𝓝[>] 0) (𝓝 (Φ y)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hlsc0 : LowerSemicontinuousAt (fun x : ℝ ↦ φ (x, y)) 0 :=
      (hφ_lsc (0, y)).comp (g := fun x : ℝ ↦ (x, y)) (by fun_prop)
    rw [← hφ_zero y] at ha
    exact (hlsc0 a ha).filter_mono nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact (hφ_le y x hx).trans_lt hb

private lemma tendsto_add_fst_nhdsGT_zero {n : ℕ}
    {g : ℝ × EuclideanSpace ℝ (Fin n) → EReal} {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    {ψ : ℝ → ℝ} (hg_tendsto : ∀ y, Tendsto (fun x ↦ g (x, y)) (𝓝[>] 0) (𝓝 (Φ y)))
    (hΦ_bot : ∀ y, Φ y ≠ ⊥) (hψ_tendsto : Tendsto ψ (𝓝[>] 0) (𝓝 0))
    (y : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun x ↦ g (x, y) + ((ψ x : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (Φ y)) := by
  have hψ_ereal : Tendsto (fun x ↦ ((ψ x : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (0 : EReal)) := by
    simpa only [EReal.coe_zero, Function.comp_def] using
      (continuous_coe_real_ereal.tendsto 0).comp hψ_tendsto
  have hadd : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2) (Φ y, (0 : EReal)) :=
    EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot 0)) (Or.inl (hΦ_bot y))
  simpa only [Function.comp_def, add_zero] using
    hadd.tendsto.comp ((hg_tendsto y).prodMk_nhds hψ_ereal)

private lemma finiteExtension_add_fst {n : ℕ}
    {g : ℝ × EuclideanSpace ℝ (Fin n) → EReal} {Φ : EuclideanSpace ℝ (Fin n) → EReal} {ψ : ℝ → ℝ}
    (hg_conv : Convex ℝ {p : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (hg_neg : ∀ p, p.1 < 0 → g p = ⊤) (hg_bot : ∀ p, g p ≠ ⊥)
    (hg_zero : ∀ y, g (0, y) = Φ y) (hg_top : ∀ x > 0, ∀ y, g (x, y) ≠ ⊤)
    (hg_anti : ∀ y, AntitoneOn (fun x ↦ g (x, y)) (Ici 0))
    (hg_tendsto : ∀ y, Tendsto (fun x ↦ g (x, y)) (𝓝[>] 0) (𝓝 (Φ y)))
    (hΦ_bot : ∀ y, Φ y ≠ ⊥) (hψ_conv : ConvexOn ℝ (Ici 0) ψ) (hψ_cont : ContinuousOn ψ (Ici 0))
    (hψ_anti : StrictAntiOn ψ (Ici 0)) (hψ_zero : ψ 0 = 0) :
    let φ : ℝ × EuclideanSpace ℝ (Fin n) → EReal := fun p ↦ g p + ((ψ p.1 : ℝ) : EReal)
    Convex ℝ {p : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ | φ p.1 ≤ p.2} ∧
      LowerSemicontinuous φ ∧
      (∀ p, p.1 < 0 → φ p = ⊤) ∧
      (∀ p, φ p ≠ ⊥) ∧
      (∀ y, φ (0, y) = Φ y) ∧
      (∀ x > 0, ∀ y, φ (x, y) ≠ ⊤) ∧
      (∀ y, StrictAntiOn (fun x ↦ φ (x, y)) (Ici 0)) ∧
      (∀ y, Tendsto (fun x ↦ φ (x, y)) (𝓝[>] 0) (𝓝 (Φ y))) := by
  refine ⟨convex_epigraph_add_fst_of_convexOn hg_conv hg_neg hψ_conv,
    lowerSemicontinuous_add_fst_of_continuousOn hg_lsc hg_neg hψ_cont,
    fun p hp ↦ by simp only [hg_neg p hp, EReal.top_add_coe],
    fun p ↦ EReal.add_ne_bot_iff.mpr ⟨hg_bot p, EReal.coe_ne_bot _⟩,
    fun y ↦ by simp only [hg_zero y, hψ_zero, EReal.coe_zero, add_zero],
    fun x hx y ↦ EReal.add_ne_top (hg_top x hx y) (EReal.coe_ne_top _),
    fun y x₁ hx₁ x₂ hx₂ hxlt ↦ ?_, fun y ↦ ?_⟩
  · have h2_top : g (x₂, y) ≠ ⊤ := hg_top x₂ (lt_of_le_of_lt hx₁ hxlt) y
    have h2_bot : g (x₂, y) ≠ ⊥ := hg_bot (x₂, y)
    by_cases h1_top : g (x₁, y) = ⊤
    · dsimp only
      rw [h1_top, EReal.top_add_coe, ← EReal.coe_toReal h2_top h2_bot, ← EReal.coe_add]
      exact EReal.coe_lt_top _
    · have hle : g (x₂, y) ≤ g (x₁, y) := hg_anti y hx₁ hx₂ hxlt.le
      dsimp only
      rw [← EReal.coe_toReal h2_top h2_bot, ← EReal.coe_toReal h1_top (hg_bot (x₁, y))] at hle ⊢
      rw [EReal.coe_le_coe_iff] at hle
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_lt_coe_iff]
      exact add_lt_add_of_le_of_lt hle (hψ_anti hx₁ hx₂ hxlt)
  · have hc : Tendsto ψ (𝓝[Ici 0] 0) (𝓝 (ψ 0)) := hψ_cont 0 le_rfl
    rw [hψ_zero] at hc
    exact tendsto_add_fst_nhdsGT_zero hg_tendsto hΦ_bot
      (hc.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)) y

/-! ### Section 1: The quadratic perspective function `benamouBrenierQuad` -/

/-- The Benamou–Brenier quadratic perspective function on `ℝ × ℝ^n`, equal to `‖y‖^2 / x` for
`x > 0`, `0` at `(0, 0)`, and `⊤` elsewhere. -/
noncomputable def benamouBrenierQuad (n : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin n)) : EReal :=
  if 0 < p.1 then ((‖p.2‖ ^ 2 / p.1 : ℝ) : EReal)
  else if p.1 = 0 ∧ p.2 = 0 then 0
  else ⊤

/-- Definitional expansion of `benamouBrenierQuad`. -/
theorem benamouBrenierQuad_def (n : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    benamouBrenierQuad n p =
      if 0 < p.1 then ((‖p.2‖ ^ 2 / p.1 : ℝ) : EReal)
      else if p.1 = 0 ∧ p.2 = 0 then 0
      else ⊤ :=
  (rfl)

@[simp, grind =]
theorem benamouBrenierQuad_of_pos {n : ℕ} {x : ℝ} (hx : 0 < x)
    (y : EuclideanSpace ℝ (Fin n)) :
    benamouBrenierQuad n (x, y) = ((‖y‖ ^ 2 / x : ℝ) : EReal) := by
  simp [benamouBrenierQuad_def, hx]

@[simp, grind =]
theorem benamouBrenierQuad_zero (n : ℕ) : benamouBrenierQuad n (0, 0) = 0 := by
  simp [benamouBrenierQuad_def]

@[simp, grind =]
theorem benamouBrenierQuad_of_neg {n : ℕ} {x : ℝ} (hx : x < 0)
    (y : EuclideanSpace ℝ (Fin n)) :
    benamouBrenierQuad n (x, y) = ⊤ := by
  simp [benamouBrenierQuad_def, not_lt.mpr hx.le, hx.ne]

@[simp, grind =]
theorem benamouBrenierQuad_of_zero_ne {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    benamouBrenierQuad n (0, y) = ⊤ := by
  simp [benamouBrenierQuad_def, hy]

/-- `benamouBrenierQuad` never takes the value `⊥`. -/
theorem benamouBrenierQuad_ne_bot (n : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    benamouBrenierQuad n p ≠ ⊥ := by
  rw [benamouBrenierQuad_def]
  split_ifs
  · exact EReal.coe_ne_bot _
  · exact EReal.zero_ne_bot
  · exact top_ne_bot

/-- `benamouBrenierQuad` is everywhere nonnegative. -/
theorem benamouBrenierQuad_nonneg (n : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    0 ≤ benamouBrenierQuad n p := by
  rw [benamouBrenierQuad_def]
  split_ifs with h1 _
  · exact EReal.coe_nonneg.mpr (div_nonneg (sq_nonneg _) h1.le)
  · exact le_rfl
  · exact le_top

/-- `benamouBrenierQuad` equals `⊤` precisely when `x < 0` or `x = 0` and `y ≠ 0`. -/
theorem benamouBrenierQuad_eq_top_iff {n : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    benamouBrenierQuad n p = ⊤ ↔ p.1 < 0 ∨ (p.1 = 0 ∧ p.2 ≠ 0) := by
  rcases p with ⟨x, y⟩
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [benamouBrenierQuad_of_neg hx, hx]
  · by_cases hy : y = 0
    · subst hy; simp [benamouBrenierQuad_zero]
    · simp [benamouBrenierQuad_of_zero_ne hy, hy]
  · simp [benamouBrenierQuad_of_pos hx, not_lt.mpr hx.le, hx.ne']

/-- Exact algebraic convexity identity for `‖y‖^2 / x` on `(0, ∞) × ℝ^n`. -/
theorem benamouBrenierQuad_convex_identity {n : ℕ} {x₁ x₂ lam : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    lam * (‖y₁‖ ^ 2 / x₁) + (1 - lam) * (‖y₂‖ ^ 2 / x₂) -
        ‖lam • y₁ + (1 - lam) • y₂‖ ^ 2 / (lam * x₁ + (1 - lam) * x₂) =
      (lam * (1 - lam) / (lam * x₁ + (1 - lam) * x₂)) *
        ‖Real.sqrt (x₁ / x₂) • y₂ - Real.sqrt (x₂ / x₁) • y₁‖ ^ 2 := by
  have hden : 0 < lam * x₁ + (1 - lam) * x₂ := by
    have hmin : 0 < min x₁ x₂ := lt_min hx₁ hx₂
    nlinarith [min_le_left x₁ x₂, min_le_right x₁ x₂]
  have hsq1 : Real.sqrt (x₁ / x₂) ^ 2 = x₁ / x₂ := Real.sq_sqrt (div_nonneg hx₁.le hx₂.le)
  have hsq2 : Real.sqrt (x₂ / x₁) ^ 2 = x₂ / x₁ := Real.sq_sqrt (div_nonneg hx₂.le hx₁.le)
  have hprod : Real.sqrt (x₁ / x₂) * Real.sqrt (x₂ / x₁) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hx₁.le hx₂.le)]
    have hmul : x₁ / x₂ * (x₂ / x₁) = 1 := by field_simp [hx₁.ne', hx₂.ne']
    rw [hmul, Real.sqrt_one]
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs, sq_abs, hsq1, hsq2]
  have hcomm : ⟪y₂, y₁⟫_ℝ = ⟪y₁, y₂⟫_ℝ := real_inner_comm y₁ y₂
  rw [hcomm]
  have hcross1 : 2 * (Real.sqrt (x₁ / x₂) * (Real.sqrt (x₂ / x₁) * ⟪y₁, y₂⟫_ℝ)) =
      2 * ⟪y₁, y₂⟫_ℝ := by
    rw [← mul_assoc (Real.sqrt (x₁ / x₂)), hprod, one_mul]
  rw [hcross1]
  field_simp [hx₁.ne', hx₂.ne', hden.ne']
  ring

/-- The real epigraph of `benamouBrenierQuad` is convex. -/
theorem convex_epigraph_benamouBrenierQuad (n : ℕ) :
    Convex ℝ {p : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ | benamouBrenierQuad n p.1 ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hp₂
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simpa using hp₁
  rcases p₁ with ⟨⟨x₁, y₁⟩, r₁⟩
  rcases p₂ with ⟨⟨x₂, y₂⟩, r₂⟩
  simp only [mem_ofPred_eq] at hp₁ hp₂ ⊢
  have hcase : ∀ x y (r : ℝ), benamouBrenierQuad n (x, y) ≤ r → 0 < x ∨ (x = 0 ∧ y = 0) := by
    intro x y r hr
    by_contra h
    push Not at h
    have htop : benamouBrenierQuad n (x, y) = ⊤ :=
      (benamouBrenierQuad_eq_top_iff (x, y)).mpr (by
        rcases lt_or_eq_of_le h.1 with hx | hx
        · exact Or.inl hx
        · exact Or.inr ⟨hx, h.2 hx⟩)
    rw [htop] at hr
    exact (EReal.coe_lt_top r).not_ge hr
  change benamouBrenierQuad n (a * x₁ + b * x₂, a • y₁ + b • y₂) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
  rcases hcase x₁ y₁ r₁ hp₁ with hx₁ | ⟨rfl, rfl⟩ <;>
    rcases hcase x₂ y₂ r₂ hp₂ with hx₂ | ⟨rfl, rfl⟩
  · have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    have hx_pos : 0 < a * x₁ + (1 - a) * x₂ := by positivity
    rw [benamouBrenierQuad_of_pos hx₁, EReal.coe_le_coe_iff] at hp₁
    rw [benamouBrenierQuad_of_pos hx₂, EReal.coe_le_coe_iff] at hp₂
    rw [benamouBrenierQuad_of_pos hx_pos, EReal.coe_le_coe_iff]
    have hid := benamouBrenierQuad_convex_identity hx₁ hx₂ ha (by linarith) y₁ y₂
    have hrhs : 0 ≤ (a * (1 - a) / (a * x₁ + (1 - a) * x₂)) *
        ‖Real.sqrt (x₁ / x₂) • y₂ - Real.sqrt (x₂ / x₁) • y₁‖ ^ 2 := by positivity
    nlinarith
  · have hx_pos : 0 < a * x₁ + b * 0 := by nlinarith
    rw [benamouBrenierQuad_of_pos hx₁, EReal.coe_le_coe_iff] at hp₁
    rw [benamouBrenierQuad_zero, EReal.coe_nonneg] at hp₂
    rw [benamouBrenierQuad_of_pos hx_pos, EReal.coe_le_coe_iff]
    simp only [mul_zero, add_zero, smul_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have heq : a ^ 2 * ‖y₁‖ ^ 2 / (a * x₁) = a * (‖y₁‖ ^ 2 / x₁) := by
      field_simp [ha_pos.ne', hx₁.ne']
    rw [heq]; nlinarith
  · have hx_pos : 0 < a * 0 + b * x₂ := by nlinarith
    rw [benamouBrenierQuad_zero, EReal.coe_nonneg] at hp₁
    rw [benamouBrenierQuad_of_pos hx₂, EReal.coe_le_coe_iff] at hp₂
    rw [benamouBrenierQuad_of_pos hx_pos, EReal.coe_le_coe_iff]
    simp only [mul_zero, zero_add, smul_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have heq : b ^ 2 * ‖y₂‖ ^ 2 / (b * x₂) = b * (‖y₂‖ ^ 2 / x₂) := by
      field_simp [hb_pos.ne', hx₂.ne']
    rw [heq]; nlinarith
  · rw [benamouBrenierQuad_zero, EReal.coe_nonneg] at hp₁ hp₂
    simp only [mul_zero, add_zero, smul_zero, benamouBrenierQuad_zero, EReal.coe_nonneg]
    nlinarith

/-- `benamouBrenierQuad` is lower semicontinuous on `ℝ × ℝ^n`. -/
theorem lowerSemicontinuous_benamouBrenierQuad (n : ℕ) :
    LowerSemicontinuous (benamouBrenierQuad n) := by
  intro ⟨x, y⟩ c hc
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [benamouBrenierQuad_of_neg hx] at hc
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hx] with ⟨x', y'⟩ hx'
    rw [benamouBrenierQuad_of_neg hx']
    exact hc
  · by_cases hy : y = 0
    · subst hy
      rw [benamouBrenierQuad_zero] at hc
      exact Eventually.of_forall fun q ↦ hc.trans_le (benamouBrenierQuad_nonneg n q)
    · rw [benamouBrenierQuad_of_zero_ne hy] at hc
      obtain ⟨M, hM0, hcM⟩ : ∃ M : ℝ, 0 < M ∧ c < (M : EReal) := by
        cases c with
        | bot => exact ⟨1, one_pos, EReal.bot_lt_coe 1⟩
        | top => exact absurd hc (lt_irrefl ⊤)
        | coe r => exact ⟨max r 0 + 1, by positivity,
            EReal.coe_lt_coe_iff.mpr (by linarith [le_max_left r 0])⟩
      set r := ‖y‖ / 2
      have hr_pos : 0 < r := half_pos (norm_pos_iff.mpr hy)
      set δ := r ^ 2 / (M + 1)
      have hδ_pos : 0 < δ := div_pos (sq_pos_of_pos hr_pos) (by linarith)
      have hnb1 : {q : ℝ × EuclideanSpace ℝ (Fin n) | q.1 < δ} ∈ 𝓝 (0, y) :=
        (isOpen_lt continuous_fst continuous_const).mem_nhds hδ_pos
      have hnb2 : {q : ℝ × EuclideanSpace ℝ (Fin n) | ‖q.2 - y‖ < r} ∈ 𝓝 (0, y) :=
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hr_pos)
      filter_upwards [hnb1, hnb2] with ⟨x', y'⟩ hx' hy'
      dsimp only at hx' hy'
      have hy'_norm : r < ‖y'‖ := by
        have htri : ‖y‖ ≤ ‖y'‖ + ‖y' - y‖ := by
          calc ‖y‖ = ‖y' - (y' - y)‖ := by rw [sub_sub_cancel]
            _ ≤ ‖y'‖ + ‖y' - y‖ := norm_sub_le _ _
        dsimp only [r] at hy' ⊢
        linarith
      rcases lt_trichotomy x' 0 with hx'neg | rfl | hx'pos
      · rw [benamouBrenierQuad_of_neg hx'neg]; exact hc
      · rw [benamouBrenierQuad_of_zero_ne (norm_pos_iff.mp (hr_pos.trans hy'_norm))]; exact hc
      · rw [benamouBrenierQuad_of_pos hx'pos]
        refine hcM.trans (EReal.coe_lt_coe_iff.mpr ?_)
        have hsq : r ^ 2 < ‖y'‖ ^ 2 := by nlinarith
        have h2 : (M + 1) * δ = r ^ 2 := by
          dsimp only [δ]; field_simp [show M + 1 ≠ 0 by linarith]
        have hdiv : M + 1 < ‖y'‖ ^ 2 / x' := by
          rw [lt_div_iff₀ hx'pos]
          nlinarith [mul_lt_mul_of_pos_left hx' (show 0 < M + 1 by linarith)]
        linarith
  · have hopen : IsOpen {q : ℝ × EuclideanSpace ℝ (Fin n) | 0 < q.1} :=
      isOpen_lt continuous_const continuous_fst
    have hcont : ContinuousAt
        (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ((‖q.2‖ ^ 2 / q.1 : ℝ) : EReal)) (x, y) :=
      continuous_coe_real_ereal.continuousAt.comp
        (((continuous_norm.comp continuous_snd).pow 2).continuousAt.div
          continuous_fst.continuousAt hx.ne')
    have hev := hcont.lowerSemicontinuousAt c (by simpa [benamouBrenierQuad_of_pos hx] using hc)
    filter_upwards [hopen.mem_nhds hx, hev] with ⟨x', y'⟩ hx' hq
    simpa [benamouBrenierQuad_of_pos hx'] using hq

/-! ### Section 2: First proof via affine minorants (`affineSupExtension`) -/

section AffineMinorants

variable {n : ℕ} {Φ : EuclideanSpace ℝ (Fin n) → EReal}

/-- A lower semicontinuous convex function `Φ : ℝ^n → (-∞, ∞]` that never takes `⊥` admits at
least one continuous affine minorant `z ↦ α + ⟪b, z⟫_ℝ`. -/
theorem nonempty_affine_minorants
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_lsc : LowerSemicontinuous Φ) (hΦ_bot : ∀ y, Φ y ≠ ⊥) :
    {ab : ℝ × EuclideanSpace ℝ (Fin n) |
      ∀ z, ((ab.1 + ⟪ab.2, z⟫_ℝ : ℝ) : EReal) ≤ Φ z}.Nonempty := by
  by_cases htop : ∀ z, Φ z = ⊤
  · exact ⟨(0, 0), fun z ↦ by simp [htop z]⟩
  · obtain ⟨y₀, hy₀⟩ := not_forall.mp htop
    have hlt : (((Φ y₀).toReal - 1 : ℝ) : EReal) < Φ y₀ :=
      (EReal.coe_lt_coe_iff.mpr (sub_one_lt _)).trans_eq (EReal.coe_toReal hy₀ (hΦ_bot y₀))
    obtain ⟨ℓ, α, hle, -⟩ := TauCeti.exists_affine_le_of_lt hΦ_conv hΦ_lsc hΦ_bot hlt
    let b := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ
    refine ⟨(α, b), fun z ↦ ?_⟩
    rw [InnerProductSpace.toDual_symm_apply (x := z) (y := ℓ), add_comm]
    exact hle z

/-- Any lower semicontinuous convex function `Φ : ℝ^n → (-∞, ∞]` never taking `⊥` is the pointwise
supremum of its affine minorants `z ↦ α + ⟪b, z⟫_ℝ`. -/
theorem eq_iSup_affine_minorants
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_lsc : LowerSemicontinuous Φ) (hΦ_bot : ∀ y, Φ y ≠ ⊥)
    (y : EuclideanSpace ℝ (Fin n)) :
    Φ y = ⨆ ab ∈ {ab : ℝ × EuclideanSpace ℝ (Fin n) |
        ∀ z, ((ab.1 + ⟪ab.2, z⟫_ℝ : ℝ) : EReal) ≤ Φ z},
      ((ab.1 + ⟪ab.2, y⟫_ℝ : ℝ) : EReal) := by
  refine le_antisymm ?_ (iSup₂_le fun ab hab ↦ hab y)
  refine EReal.ge_of_forall_gt_iff_ge.mp fun t ht ↦ ?_
  obtain ⟨ℓ, α, hle, hy⟩ := TauCeti.exists_affine_le_of_lt hΦ_conv hΦ_lsc hΦ_bot ht
  let b := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ
  have hmem : (α, b) ∈ {ab : ℝ × EuclideanSpace ℝ (Fin n) |
      ∀ z, ((ab.1 + ⟪ab.2, z⟫_ℝ : ℝ) : EReal) ≤ Φ z} := fun z ↦ by
    rw [InnerProductSpace.toDual_symm_apply (x := z) (y := ℓ), add_comm]
    exact hle z
  have hval : ((α + ⟪b, y⟫_ℝ : ℝ) : EReal) = (t : EReal) := by
    rw [InnerProductSpace.toDual_symm_apply (x := y) (y := ℓ), add_comm, hy]
  rw [← hval]
  exact le_biSup (fun ab : ℝ × EuclideanSpace ℝ (Fin n) ↦ ((ab.1 + ⟪ab.2, y⟫_ℝ : ℝ) : EReal)) hmem

/-- Extension of `Φ : ℝ^n → EReal` to `[0, ∞) × ℝ^n` (and `⊤` on `x < 0`) by taking the supremum
of affine minorants penalized by `-ψ(|α| + ‖b‖) * x`. -/
noncomputable def affineSupExtension (Φ : EuclideanSpace ℝ (Fin n) → EReal)
    (ψ : ℝ → ℝ) (p : ℝ × EuclideanSpace ℝ (Fin n)) : EReal :=
  if 0 ≤ p.1 then
    ⨆ ab ∈ {ab : ℝ × EuclideanSpace ℝ (Fin n) |
        ∀ z, ((ab.1 + ⟪ab.2, z⟫_ℝ : ℝ) : EReal) ≤ Φ z},
      ((ab.1 + ⟪ab.2, p.2⟫_ℝ - ψ (|ab.1| + ‖ab.2‖) * p.1 : ℝ) : EReal)
  else ⊤

/-- Definitional expansion of `affineSupExtension`. -/
theorem affineSupExtension_def (Φ : EuclideanSpace ℝ (Fin n) → EReal)
    (ψ : ℝ → ℝ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    affineSupExtension Φ ψ p =
      if 0 ≤ p.1 then
        ⨆ ab ∈ {ab : ℝ × EuclideanSpace ℝ (Fin n) |
            ∀ z, ((ab.1 + ⟪ab.2, z⟫_ℝ : ℝ) : EReal) ≤ Φ z},
          ((ab.1 + ⟪ab.2, p.2⟫_ℝ - ψ (|ab.1| + ‖ab.2‖) * p.1 : ℝ) : EReal)
      else ⊤ :=
  (rfl)

@[simp, grind =]
theorem affineSupExtension_of_neg (Φ : EuclideanSpace ℝ (Fin n) → EReal)
    (ψ : ℝ → ℝ) {x : ℝ} (hx : x < 0) (y : EuclideanSpace ℝ (Fin n)) :
    affineSupExtension Φ ψ (x, y) = ⊤ := by
  simp [affineSupExtension_def, not_le.mpr hx]

/-- On the boundary hyperplane `x = 0`, `affineSupExtension Φ ψ` recovers `Φ`. -/
theorem affineSupExtension_zero
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_lsc : LowerSemicontinuous Φ) (hΦ_bot : ∀ y, Φ y ≠ ⊥)
    (ψ : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    affineSupExtension Φ ψ (0, y) = Φ y := by
  rw [affineSupExtension_def]
  simp only [le_refl, ↓reduceIte, mul_zero, sub_zero]
  exact (eq_iSup_affine_minorants hΦ_conv hΦ_lsc hΦ_bot y).symm

/-- `affineSupExtension Φ ψ` never takes the value `⊥`. -/
theorem affineSupExtension_ne_bot
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_lsc : LowerSemicontinuous Φ) (hΦ_bot : ∀ y, Φ y ≠ ⊥)
    (ψ : ℝ → ℝ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    affineSupExtension Φ ψ p ≠ ⊥ := by
  rw [affineSupExtension_def]
  split_ifs with hp
  · obtain ⟨ab, hab⟩ := nonempty_affine_minorants hΦ_conv hΦ_lsc hΦ_bot
    have hle := le_biSup (fun cd : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ((cd.1 + ⟪cd.2, p.2⟫_ℝ - ψ (|cd.1| + ‖cd.2‖) * p.1 : ℝ) : EReal)) hab
    exact (EReal.bot_lt_coe _ |>.trans_le hle).ne'
  · exact top_ne_bot

/-- If `ψ ≥ 0` on `[0, ∞)` and `ψ(t) / t → ∞` as `t → ∞`, then `affineSupExtension Φ ψ` is
finite on the open half-space `(0, ∞) × ℝ^n`. -/
theorem affineSupExtension_ne_top_of_pos (Φ : EuclideanSpace ℝ (Fin n) → EReal)
    {ψ : ℝ → ℝ} (hψ_nonneg : ∀ t, 0 ≤ t → 0 ≤ ψ t)
    (hψ_super : Tendsto (fun t ↦ ψ t / t) atTop atTop)
    {x : ℝ} (hx : 0 < x) (y : EuclideanSpace ℝ (Fin n)) :
    affineSupExtension Φ ψ (x, y) ≠ ⊤ := by
  set C : ℝ := max 1 ‖y‖
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos (le_max_left 1 ‖y‖)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hψ_super.eventually (eventually_gt_atTop (C / x)))
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right M₀ 1)
  have hbound : affineSupExtension Φ ψ (x, y) ≤ ((C * M : ℝ) : EReal) := by
    rw [affineSupExtension_def]
    simp only [hx.le, ↓reduceIte]
    refine iSup₂_le fun ⟨α, b⟩ _ ↦ EReal.coe_le_coe_iff.mpr ?_
    set t : ℝ := |α| + ‖b‖
    have ht_nonneg : 0 ≤ t := add_nonneg (abs_nonneg α) (norm_nonneg b)
    have hlin : α + ⟪b, y⟫_ℝ ≤ C * t := by
      have h3 : |α| ≤ C * |α| := le_mul_of_one_le_left (abs_nonneg α) (le_max_left 1 ‖y‖)
      have h4 : ‖b‖ * ‖y‖ ≤ C * ‖b‖ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_right 1 ‖y‖) (norm_nonneg b)
      dsimp only [t]
      linarith [le_abs_self α, real_inner_le_norm b y]
    by_cases htM : M < t
    · have hgt : C / x < ψ t / t := hM₀ t ((le_max_left M₀ 1).trans htM.le)
      rw [div_lt_div_iff₀ hx (hM_pos.trans htM)] at hgt
      nlinarith [mul_nonneg hC_pos.le hM_pos.le]
    · have hψt : 0 ≤ ψ t * x := mul_nonneg (hψ_nonneg t ht_nonneg) hx.le
      nlinarith [not_lt.mp htM]
  exact (hbound.trans_lt (EReal.coe_lt_top (C * M))).ne

/-- The real epigraph of `affineSupExtension Φ ψ` is convex. -/
theorem convex_epigraph_affineSupExtension (Φ : EuclideanSpace ℝ (Fin n) → EReal) (ψ : ℝ → ℝ) :
    Convex ℝ {p : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ | affineSupExtension Φ ψ p.1 ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  change affineSupExtension Φ ψ p₁.1 ≤ p₁.2 at hp₁
  change affineSupExtension Φ ψ p₂.1 ≤ p₂.2 at hp₂
  change affineSupExtension Φ ψ (a • p₁ + b • p₂).1 ≤ ((a * p₁.2 + b * p₂.2 : ℝ) : EReal)
  rw [affineSupExtension_def] at hp₁ hp₂ ⊢
  have h1 : 0 ≤ p₁.1.1 := not_lt.mp fun h ↦ by
    simp only [not_le.mpr h, ↓reduceIte] at hp₁; exact (EReal.coe_lt_top p₁.2).not_ge hp₁
  have h2 : 0 ≤ p₂.1.1 := not_lt.mp fun h ↦ by
    simp only [not_le.mpr h, ↓reduceIte] at hp₂; exact (EReal.coe_lt_top p₂.2).not_ge hp₂
  simp only [h1, h2, ↓reduceIte] at hp₁ hp₂
  have hcomb : 0 ≤ (a • p₁ + b • p₂).1.1 := by change 0 ≤ a * p₁.1.1 + b * p₂.1.1; nlinarith
  simp only [hcomb, ↓reduceIte]
  refine iSup₂_le fun ab hab_mem ↦ ?_
  have hle₁ := (le_biSup (fun cd : ℝ × EuclideanSpace ℝ (Fin n) ↦
    ((cd.1 + ⟪cd.2, p₁.1.2⟫_ℝ - ψ (|cd.1| + ‖cd.2‖) * p₁.1.1 : ℝ) : EReal)) hab_mem).trans hp₁
  have hle₂ := (le_biSup (fun cd : ℝ × EuclideanSpace ℝ (Fin n) ↦
    ((cd.1 + ⟪cd.2, p₂.1.2⟫_ℝ - ψ (|cd.1| + ‖cd.2‖) * p₂.1.1 : ℝ) : EReal)) hab_mem).trans hp₂
  rw [EReal.coe_le_coe_iff] at hle₁ hle₂ ⊢
  change ab.1 + ⟪ab.2, a • p₁.1.2 + b • p₂.1.2⟫_ℝ -
      ψ (|ab.1| + ‖ab.2‖) * (a * p₁.1.1 + b * p₂.1.1) ≤ a * p₁.2 + b * p₂.2
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h1_id : ab.1 = a * ab.1 + b * ab.1 := by rw [← add_mul, hab, one_mul]
  nlinarith

/-- `affineSupExtension Φ ψ` is lower semicontinuous on `ℝ × ℝ^n`. -/
theorem lowerSemicontinuous_affineSupExtension (Φ : EuclideanSpace ℝ (Fin n) → EReal)
    (ψ : ℝ → ℝ) :
    LowerSemicontinuous (affineSupExtension Φ ψ) := by
  have hg : LowerSemicontinuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ⨆ ab ∈ {ab : ℝ × EuclideanSpace ℝ (Fin n) |
          ∀ z, ((ab.1 + ⟪ab.2, z⟫_ℝ : ℝ) : EReal) ≤ Φ z},
        ((ab.1 + ⟪ab.2, p.2⟫_ℝ - ψ (|ab.1| + ‖ab.2‖) * p.1 : ℝ) : EReal) :=
    lowerSemicontinuous_biSup fun ab _ ↦
      (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous
  rw [show affineSupExtension Φ ψ = fun p ↦ if 0 ≤ p.1 then
      ⨆ ab ∈ {ab : ℝ × EuclideanSpace ℝ (Fin n) |
          ∀ z, ((ab.1 + ⟪ab.2, z⟫_ℝ : ℝ) : EReal) ≤ Φ z},
        ((ab.1 + ⟪ab.2, p.2⟫_ℝ - ψ (|ab.1| + ‖ab.2‖) * p.1 : ℝ) : EReal) else ⊤
    from funext (affineSupExtension_def Φ ψ)]
  exact lowerSemicontinuous_ite_nonneg_fst hg

/-- When `ψ ≥ 0` on `[0, ∞)`, `affineSupExtension Φ ψ (·, y)` is nonincreasing on `[0, ∞)`. -/
theorem affineSupExtension_antitone_fst (Φ : EuclideanSpace ℝ (Fin n) → EReal)
    {ψ : ℝ → ℝ} (hψ_nonneg : ∀ t, 0 ≤ t → 0 ≤ ψ t) (y : EuclideanSpace ℝ (Fin n)) :
    AntitoneOn (fun x ↦ affineSupExtension Φ ψ (x, y)) (Ici 0) := by
  intro x₁ hx₁ x₂ hx₂ hxle
  dsimp only
  rw [affineSupExtension_def, affineSupExtension_def]
  simp only [mem_Ici.mp hx₁, mem_Ici.mp hx₂, ↓reduceIte]
  refine iSup₂_le fun ab hab ↦ le_trans ?_
    (le_iSup_of_le ab (le_iSup_of_le hab le_rfl))
  rw [EReal.coe_le_coe_iff]
  nlinarith [hψ_nonneg _ (add_nonneg (abs_nonneg ab.1) (norm_nonneg ab.2))]

/-- As `x → 0+`, `affineSupExtension Φ ψ (x, y)` converges to `Φ y`. -/
theorem tendsto_affineSupExtension_nhdsGT_zero
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_lsc : LowerSemicontinuous Φ) (hΦ_bot : ∀ y, Φ y ≠ ⊥)
    {ψ : ℝ → ℝ} (hψ_nonneg : ∀ t, 0 ≤ t → 0 ≤ ψ t) (y : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun x ↦ affineSupExtension Φ ψ (x, y)) (𝓝[>] 0) (𝓝 (Φ y)) := by
  refine tendsto_nhdsGT_zero_of_lsc_of_le (lowerSemicontinuous_affineSupExtension Φ ψ)
    (affineSupExtension_zero hΦ_conv hΦ_lsc hΦ_bot ψ) (fun z x hx ↦ ?_) y
  rw [← affineSupExtension_zero hΦ_conv hΦ_lsc hΦ_bot ψ z]
  exact affineSupExtension_antitone_fst Φ hψ_nonneg z le_rfl hx.le hx.le

/-- Existence of a finite, lower semicontinuous, convex, strictly decreasing extension of `Φ` to
`[0, ∞) × ℝ^n`, proved via superlinearly penalized affine minorants (`affineSupExtension`).
Note that this first construction does not require `Φ` to have nonempty effective domain. -/
theorem exists_finiteExtension_firstProof
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_lsc : LowerSemicontinuous Φ) (hΦ_bot : ∀ y, Φ y ≠ ⊥) :
    ∃ φ : ℝ × EuclideanSpace ℝ (Fin n) → EReal,
      Convex ℝ {p : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ | φ p.1 ≤ p.2} ∧
      LowerSemicontinuous φ ∧
      (∀ p, p.1 < 0 → φ p = ⊤) ∧
      (∀ p, φ p ≠ ⊥) ∧
      (∀ y, φ (0, y) = Φ y) ∧
      (∀ x > 0, ∀ y, φ (x, y) ≠ ⊤) ∧
      (∀ y, StrictAntiOn (fun x ↦ φ (x, y)) (Ici 0)) ∧
      (∀ y, Tendsto (fun x ↦ φ (x, y)) (𝓝[>] 0) (𝓝 (Φ y))) := by
  let ψ : ℝ → ℝ := fun t ↦ t ^ 2
  have hψ_nonneg : ∀ t, 0 ≤ t → 0 ≤ ψ t := fun t _ ↦ sq_nonneg t
  have hψ_super : Tendsto (fun t ↦ ψ t / t) atTop atTop :=
    tendsto_atTop_mono' atTop (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      change t ≤ t ^ 2 / t
      rw [sq, mul_div_cancel_right₀ t ht.ne']) tendsto_id
  have hneg_conv : ConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ -x) :=
    ⟨convex_Ici 0, fun x _ y _ a b _ _ _ ↦ le_of_eq (by simp only [smul_eq_mul]; ring)⟩
  exact ⟨fun p ↦ affineSupExtension Φ ψ p + ((-p.1 : ℝ) : EReal),
    finiteExtension_add_fst (convex_epigraph_affineSupExtension Φ ψ)
      (lowerSemicontinuous_affineSupExtension Φ ψ)
      (fun p hp ↦ affineSupExtension_of_neg Φ ψ hp p.2)
      (affineSupExtension_ne_bot hΦ_conv hΦ_lsc hΦ_bot ψ)
      (affineSupExtension_zero hΦ_conv hΦ_lsc hΦ_bot ψ)
      (fun x hx y ↦ affineSupExtension_ne_top_of_pos Φ hψ_nonneg hψ_super hx y)
      (affineSupExtension_antitone_fst Φ hψ_nonneg)
      (tendsto_affineSupExtension_nhdsGT_zero hΦ_conv hΦ_lsc hΦ_bot hψ_nonneg)
      hΦ_bot hneg_conv continuous_neg.continuousOn
      (fun _ _ _ _ h ↦ neg_lt_neg h) neg_zero⟩

end AffineMinorants

/-! ### Section 3: Second proof via infimal convolution (`infConvQuadExtension`) -/

section InfConv

variable {n : ℕ} {Φ : EuclideanSpace ℝ (Fin n) → EReal}

/-- Infimal convolution of `Φ : ℝ^n → EReal` with the quadratic perspective function
`benamouBrenierQuad`: `(Φ □ θ)(x, y) = ⨅ y', (Φ y' + θ(x, y - y'))`. -/
noncomputable def infConvQuadExtension (Φ : EuclideanSpace ℝ (Fin n) → EReal)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) : EReal :=
  ⨅ y' : EuclideanSpace ℝ (Fin n), (Φ y' + benamouBrenierQuad n (p.1, p.2 - y'))

/-- Definitional expansion of `infConvQuadExtension`. -/
theorem infConvQuadExtension_def (Φ : EuclideanSpace ℝ (Fin n) → EReal)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    infConvQuadExtension Φ p =
      ⨅ y' : EuclideanSpace ℝ (Fin n), (Φ y' + benamouBrenierQuad n (p.1, p.2 - y')) :=
  (rfl)

/-- On the boundary hyperplane `x = 0`, `infConvQuadExtension Φ` equals `Φ` whenever `Φ` never
takes `⊥`. -/
@[simp, grind =]
theorem infConvQuadExtension_zero (hΦ_bot : ∀ z, Φ z ≠ ⊥) (y : EuclideanSpace ℝ (Fin n)) :
    infConvQuadExtension Φ (0, y) = Φ y := by
  rw [infConvQuadExtension_def]
  refine le_antisymm ((iInf_le _ y).trans_eq (by simp)) (le_iInf fun y' ↦ ?_)
  by_cases hy : y' = y
  · subst hy; simp
  · rw [benamouBrenierQuad_of_zero_ne (sub_ne_zero.mpr (Ne.symm hy)),
      EReal.add_top_of_ne_bot (hΦ_bot y')]
    exact le_top

/-- On the negative half-space `x < 0`, `infConvQuadExtension Φ` equals `⊤` whenever `Φ` never
takes `⊥`. -/
@[simp, grind =]
theorem infConvQuadExtension_of_neg (hΦ_bot : ∀ z, Φ z ≠ ⊥) {x : ℝ} (hx : x < 0)
    (y : EuclideanSpace ℝ (Fin n)) :
    infConvQuadExtension Φ (x, y) = ⊤ := by
  rw [infConvQuadExtension_def]
  exact eq_top_iff.mpr (le_iInf fun y' ↦ by
    rw [benamouBrenierQuad_of_neg hx, EReal.add_top_of_ne_bot (hΦ_bot y')])

/-- If `Φ` is nonnegative, then `infConvQuadExtension Φ` is nonnegative everywhere. -/
theorem infConvQuadExtension_nonneg (hΦ_nonneg : ∀ y, 0 ≤ Φ y)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    0 ≤ infConvQuadExtension Φ p := by
  rw [infConvQuadExtension_def]
  exact le_iInf fun y' ↦ add_nonneg (hΦ_nonneg y') (benamouBrenierQuad_nonneg n _)

/-- Upper bound for `infConvQuadExtension Φ (x, y)` at any `x > 0` by evaluating at a single
point `y'`. -/
theorem infConvQuadExtension_le_of_pos (Φ : EuclideanSpace ℝ (Fin n) → EReal)
    {x : ℝ} (hx : 0 < x) (y y' : EuclideanSpace ℝ (Fin n)) :
    infConvQuadExtension Φ (x, y) ≤ Φ y' + ((‖y - y'‖ ^ 2 / x : ℝ) : EReal) := by
  rw [infConvQuadExtension_def, ← benamouBrenierQuad_of_pos hx (y - y')]
  exact iInf_le _ y'

/-- Any affine minorant `α + ⟪b, ·⟫_ℝ ≤ Φ` induces the explicit quadratic-in-slope lower bound
`α + ⟪b, y⟫_ℝ - ‖b‖^2 * x / 4 ≤ infConvQuadExtension Φ (x, y)` for `x > 0`. -/
theorem affine_le_infConvQuadExtension_of_pos {α : ℝ} {b : EuclideanSpace ℝ (Fin n)}
    (haff : ∀ z, ((α + ⟪b, z⟫_ℝ : ℝ) : EReal) ≤ Φ z)
    {x : ℝ} (hx : 0 < x) (y : EuclideanSpace ℝ (Fin n)) :
    ((α + ⟪b, y⟫_ℝ - ‖b‖ ^ 2 * x / 4 : ℝ) : EReal) ≤ infConvQuadExtension Φ (x, y) := by
  rw [infConvQuadExtension_def]
  refine le_iInf fun y' ↦ ?_
  rw [benamouBrenierQuad_of_pos hx]
  refine le_trans ?_ (add_le_add (haff y') le_rfl)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have hsq : 0 ≤ ‖(y - y') - (x / 2) • b‖ ^ 2 / x := div_nonneg (sq_nonneg _) hx.le
  rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs] at hsq
  have hcomm : ⟪y - y', b⟫_ℝ = ⟪b, y⟫_ℝ - ⟪b, y'⟫_ℝ := by
    rw [← inner_sub_right, real_inner_comm]
  rw [hcomm] at hsq
  have hid : (‖y - y'‖ ^ 2 - 2 * (x / 2 * (⟪b, y⟫_ℝ - ⟪b, y'⟫_ℝ)) + (x / 2) ^ 2 * ‖b‖ ^ 2) / x =
      ‖y - y'‖ ^ 2 / x - (⟪b, y⟫_ℝ - ⟪b, y'⟫_ℝ) + ‖b‖ ^ 2 * x / 4 := by
    field_simp [hx.ne']; ring
  linarith

/-- Global affine minorant on all of `ℝ × ℝ^n` for `infConvQuadExtension Φ` induced by any affine
minorant of `Φ`. -/
theorem affine_le_infConvQuadExtension {α : ℝ} {b : EuclideanSpace ℝ (Fin n)}
    (hΦ_bot : ∀ z, Φ z ≠ ⊥) (haff : ∀ z, ((α + ⟪b, z⟫_ℝ : ℝ) : EReal) ≤ Φ z)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    ((α + ⟪b, p.2⟫_ℝ - ‖b‖ ^ 2 * p.1 / 4 : ℝ) : EReal) ≤ infConvQuadExtension Φ p := by
  rcases p with ⟨x, y⟩
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [infConvQuadExtension_of_neg hΦ_bot hx]; exact le_top
  · rw [infConvQuadExtension_zero hΦ_bot]; simpa using haff y
  · exact affine_le_infConvQuadExtension_of_pos haff hx y

/-- A lower semicontinuous convex function `Φ : ℝ^n → (-∞, ∞]` never taking `⊥` yields a global
affine minorant on `ℝ × ℝ^n` for `infConvQuadExtension Φ`. -/
theorem exists_affine_le_infConvQuadExtension
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_lsc : LowerSemicontinuous Φ) (hΦ_bot : ∀ z, Φ z ≠ ⊥) :
    ∃ (α c : ℝ) (b : EuclideanSpace ℝ (Fin n)),
      ∀ p : ℝ × EuclideanSpace ℝ (Fin n),
        ((α + c * p.1 + ⟪b, p.2⟫_ℝ : ℝ) : EReal) ≤ infConvQuadExtension Φ p := by
  obtain ⟨⟨α, b⟩, hab⟩ := nonempty_affine_minorants hΦ_conv hΦ_lsc hΦ_bot
  refine ⟨α, -(‖b‖ ^ 2 / 4), b, fun p ↦ ?_⟩
  have heq : α + -(‖b‖ ^ 2 / 4) * p.1 + ⟪b, p.2⟫_ℝ = α + ⟪b, p.2⟫_ℝ - ‖b‖ ^ 2 * p.1 / 4 := by ring
  rw [heq]
  exact affine_le_infConvQuadExtension hΦ_bot hab p

/-- `infConvQuadExtension Φ` never takes the value `⊥` anywhere on `ℝ × ℝ^n`. -/
theorem infConvQuadExtension_ne_bot
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_lsc : LowerSemicontinuous Φ) (hΦ_bot : ∀ z, Φ z ≠ ⊥)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    infConvQuadExtension Φ p ≠ ⊥ := by
  obtain ⟨α, c, b, hle⟩ := exists_affine_le_infConvQuadExtension hΦ_conv hΦ_lsc hΦ_bot
  exact (EReal.bot_lt_coe _ |>.trans_le (hle p)).ne'

/-- `infConvQuadExtension Φ` never takes the value `⊥` on `(0, ∞) × ℝ^n`. -/
theorem infConvQuadExtension_ne_bot_of_pos
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_lsc : LowerSemicontinuous Φ) (hΦ_bot : ∀ z, Φ z ≠ ⊥)
    {x : ℝ} (hx : 0 < x) (y : EuclideanSpace ℝ (Fin n)) :
    infConvQuadExtension Φ (x, y) ≠ ⊥ := by
  obtain ⟨⟨α, b⟩, hab⟩ := nonempty_affine_minorants hΦ_conv hΦ_lsc hΦ_bot
  exact (EReal.bot_lt_coe _ |>.trans_le (affine_le_infConvQuadExtension_of_pos hab hx y)).ne'

/-- If `Φ` has nonempty effective domain, then `infConvQuadExtension Φ` is never `⊤` on
`(0, ∞) × ℝ^n`. -/
theorem infConvQuadExtension_ne_top_of_pos (hΦ_dom : ∃ y₀, Φ y₀ ≠ ⊤)
    {x : ℝ} (hx : 0 < x) (y : EuclideanSpace ℝ (Fin n)) :
    infConvQuadExtension Φ (x, y) ≠ ⊤ := by
  obtain ⟨y₀, hy₀⟩ := hΦ_dom
  exact ((infConvQuadExtension_le_of_pos Φ hx y y₀).trans_lt
    (EReal.add_lt_top hy₀ (EReal.coe_ne_top _))).ne

/-- The real epigraph of `infConvQuadExtension Φ` is convex whenever `Φ` is convex and never
takes `⊥`. -/
theorem convex_epigraph_infConvQuadExtension
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_bot : ∀ z, Φ z ≠ ⊥) :
    Convex ℝ {p : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ | infConvQuadExtension Φ p.1 ≤ p.2} := by
  intro ⟨⟨x₁, y₁⟩, r₁⟩ hp₁ ⟨⟨x₂, y₂⟩, r₂⟩ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq] at hp₁ hp₂ ⊢
  change infConvQuadExtension Φ (a * x₁ + b * x₂, a • y₁ + b • y₂) ≤
    ((a * r₁ + b * r₂ : ℝ) : EReal)
  have hstep : ∀ ε : ℝ, 0 < ε →
      infConvQuadExtension Φ (a * x₁ + b * x₂, a • y₁ + b • y₂) ≤
        ((a * r₁ + b * r₂ + ε : ℝ) : EReal) := by
    intro ε hε
    have hlt₁ : infConvQuadExtension Φ (x₁, y₁) < ((r₁ + ε : ℝ) : EReal) :=
      hp₁.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
    have hlt₂ : infConvQuadExtension Φ (x₂, y₂) < ((r₂ + ε : ℝ) : EReal) :=
      hp₂.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
    rw [infConvQuadExtension_def, iInf_lt_iff] at hlt₁ hlt₂
    obtain ⟨y₁', hy₁'⟩ := hlt₁
    obtain ⟨y₂', hy₂'⟩ := hlt₂
    have hΦ1_top := ne_top_of_add_lt_coe (benamouBrenierQuad_ne_bot n _) hy₁'
    have hθ1_top := ne_top_of_add_lt_coe (hΦ_bot y₁') (by rw [add_comm]; exact hy₁')
    have hΦ2_top := ne_top_of_add_lt_coe (benamouBrenierQuad_ne_bot n _) hy₂'
    have hθ2_top := ne_top_of_add_lt_coe (hΦ_bot y₂') (by rw [add_comm]; exact hy₂')
    set u₁ := (Φ y₁').toReal; set u₂ := (Φ y₂').toReal
    set v₁ := (benamouBrenierQuad n (x₁, y₁ - y₁')).toReal
    set v₂ := (benamouBrenierQuad n (x₂, y₂ - y₂')).toReal
    have hu₁ : Φ y₁' = (u₁ : EReal) := (EReal.coe_toReal hΦ1_top (hΦ_bot y₁')).symm
    have hu₂ : Φ y₂' = (u₂ : EReal) := (EReal.coe_toReal hΦ2_top (hΦ_bot y₂')).symm
    have hv₁ : benamouBrenierQuad n (x₁, y₁ - y₁') = (v₁ : EReal) :=
      (EReal.coe_toReal hθ1_top (benamouBrenierQuad_ne_bot n _)).symm
    have hv₂ : benamouBrenierQuad n (x₂, y₂ - y₂') = (v₂ : EReal) :=
      (EReal.coe_toReal hθ2_top (benamouBrenierQuad_ne_bot n _)).symm
    rw [hu₁, hv₁, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hy₁'
    rw [hu₂, hv₂, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hy₂'
    have hΦ_comb := hΦ_conv (x := (y₁', u₁)) (le_of_eq hu₁) (y := (y₂', u₂)) (le_of_eq hu₂)
      ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hΦ_comb
    have hθ_comb := convex_epigraph_benamouBrenierQuad n
      (x := ((x₁, y₁ - y₁'), v₁)) (le_of_eq hv₁) (y := ((x₂, y₂ - y₂'), v₂)) (le_of_eq hv₂)
      ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hθ_comb
    have hsub : (a • y₁ + b • y₂) - (a • y₁' + b • y₂') =
        a • (y₁ - y₁') + b • (y₂ - y₂') := by simp [smul_sub]; abel
    calc infConvQuadExtension Φ (a * x₁ + b * x₂, a • y₁ + b • y₂)
        ≤ Φ (a • y₁' + b • y₂') +
            benamouBrenierQuad n (a * x₁ + b * x₂, (a • y₁ + b • y₂) - (a • y₁' + b • y₂')) :=
          iInf_le _ (a • y₁' + b • y₂')
      _ ≤ ((a * u₁ + b * u₂ : ℝ) : EReal) + ((a * v₁ + b * v₂ : ℝ) : EReal) := by
          rw [hsub]; exact add_le_add hΦ_comb hθ_comb
      _ ≤ ((a * r₁ + b * r₂ + ε : ℝ) : EReal) := by
          rw [← EReal.coe_add, EReal.coe_le_coe_iff]; nlinarith
  cases hval : infConvQuadExtension Φ (a * x₁ + b * x₂, a • y₁ + b • y₂) with
  | bot => exact bot_le
  | top =>
    have h1 := hstep 1 one_pos; rw [hval] at h1; exact absurd h1 (EReal.coe_lt_top _).not_ge
  | coe s =>
    rw [EReal.coe_le_coe_iff]
    exact le_of_forall_pos_le_add fun ε hε ↦ by
      have h1 := hstep ε hε; rwa [hval, EReal.coe_le_coe_iff] at h1

/-- The real-valued restriction of `infConvQuadExtension Φ` to `(0, ∞) × ℝ^n` is convex. -/
theorem convexOn_toReal_infConvQuadExtension
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_lsc : LowerSemicontinuous Φ) (hΦ_bot : ∀ z, Φ z ≠ ⊥) (hΦ_dom : ∃ y₀, Φ y₀ ≠ ⊤) :
    ConvexOn ℝ (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))))
      (fun p ↦ (infConvQuadExtension Φ p).toReal) := by
  refine ⟨(convex_Ioi (0 : ℝ)).prod convex_univ, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  have hp_mem := ((convex_Ioi (0 : ℝ)).prod convex_univ) hp₁ hp₂ ha hb hab
  have hcomb := convex_epigraph_infConvQuadExtension hΦ_conv hΦ_bot
    (x := (p₁, (infConvQuadExtension Φ p₁).toReal))
    (EReal.le_coe_toReal (infConvQuadExtension_ne_top_of_pos hΦ_dom hp₁.1 p₁.2))
    (y := (p₂, (infConvQuadExtension Φ p₂).toReal))
    (EReal.le_coe_toReal (infConvQuadExtension_ne_top_of_pos hΦ_dom hp₂.1 p₂.2)) ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb
  rw [← EReal.coe_toReal (infConvQuadExtension_ne_top_of_pos hΦ_dom hp_mem.1 (a • p₁ + b • p₂).2)
    (infConvQuadExtension_ne_bot hΦ_conv hΦ_lsc hΦ_bot (a • p₁ + b • p₂)),
    EReal.coe_le_coe_iff] at hcomb
  simpa only [smul_eq_mul] using hcomb

/-- `infConvQuadExtension Φ` is continuous on the open half-space `(0, ∞) × ℝ^n`. -/
theorem infConvQuadExtension_continuousOn_openHalfSpace
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_lsc : LowerSemicontinuous Φ) (hΦ_bot : ∀ z, Φ z ≠ ⊥) (hΦ_dom : ∃ y₀, Φ y₀ ≠ ⊤) :
    ContinuousOn (infConvQuadExtension Φ)
      (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) :=
    isOpen_Ioi.prod isOpen_univ
  have hcont_real : ContinuousOn (fun p ↦ (infConvQuadExtension Φ p).toReal)
      (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) := by
    have h := (convexOn_toReal_infConvQuadExtension hΦ_conv hΦ_lsc hΦ_bot hΦ_dom)
      |>.continuousOn_interior
    rwa [hopen.interior_eq] at h
  refine (continuous_coe_real_ereal.comp_continuousOn hcont_real).congr fun p hp ↦ ?_
  exact (EReal.coe_toReal (infConvQuadExtension_ne_top_of_pos hΦ_dom hp.1 p.2)
    (infConvQuadExtension_ne_bot hΦ_conv hΦ_lsc hΦ_bot p)).symm

/-- `infConvQuadExtension Φ` is lower semicontinuous on `ℝ × ℝ^n`. -/
theorem lowerSemicontinuous_infConvQuadExtension
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_lsc : LowerSemicontinuous Φ) (hΦ_bot : ∀ z, Φ z ≠ ⊥) (hΦ_dom : ∃ y₀, Φ y₀ ≠ ⊤) :
    LowerSemicontinuous (infConvQuadExtension Φ) := by
  intro ⟨x, y⟩ c hc
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [infConvQuadExtension_of_neg hΦ_bot hx] at hc
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hx] with ⟨x', y'⟩ hx'
    rw [infConvQuadExtension_of_neg hΦ_bot hx']; exact hc
  · rw [infConvQuadExtension_zero hΦ_bot] at hc
    rw [gt_iff_lt] at hc
    cases c with
    | bot =>
      exact Eventually.of_forall fun q ↦
        bot_lt_iff_ne_bot.mpr (infConvQuadExtension_ne_bot hΦ_conv hΦ_lsc hΦ_bot q)
    | top => exact absurd hc (not_lt_of_ge le_top)
    | coe M =>
      obtain ⟨M₁, hMM₁, hM₁Φ⟩ := exists_lt_between hc
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hΦ_lsc y M₁ hM₁Φ)
      obtain ⟨⟨α, b⟩, hab⟩ := nonempty_affine_minorants hΦ_conv hΦ_lsc hΦ_bot
      set B : ℝ := max 1 (M₁ - α + ‖b‖ * (‖y‖ + δ / 2) + ‖b‖ ^ 2 / 2)
      have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_left _ _)
      set ε₁ : ℝ := min 1 (δ ^ 2 / (8 * B))
      have hε₁_pos : 0 < ε₁ := lt_min one_pos (div_pos (sq_pos_of_pos hδ_pos) (by positivity))
      have hnb1 : {q : ℝ × EuclideanSpace ℝ (Fin n) | q.1 < ε₁} ∈ 𝓝 (0, y) :=
        (isOpen_lt continuous_fst continuous_const).mem_nhds hε₁_pos
      have hnb2 : {q : ℝ × EuclideanSpace ℝ (Fin n) | dist q.2 y < δ / 2} ∈ 𝓝 (0, y) :=
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using half_pos hδ_pos)
      filter_upwards [hnb1, hnb2] with ⟨x', y'⟩ hx' hy'
      dsimp only at hx' hy'
      rcases lt_trichotomy x' 0 with hx'neg | rfl | hx'pos
      · rw [infConvQuadExtension_of_neg hΦ_bot hx'neg]; exact EReal.coe_lt_top M
      · rw [infConvQuadExtension_zero hΦ_bot]
        exact (EReal.coe_lt_coe_iff.mpr hMM₁).trans (hδ (by linarith))
      · refine (EReal.coe_lt_coe_iff.mpr hMM₁).trans_le ?_
        rw [infConvQuadExtension_def]
        refine le_iInf fun z ↦ ?_
        rw [benamouBrenierQuad_of_pos hx'pos]
        by_cases hzy : dist z y < δ
        · simpa only [add_zero] using add_le_add (hδ hzy).le
            (EReal.coe_nonneg.mpr (div_nonneg (sq_nonneg _) hx'pos.le))
        · refine le_trans ?_ (add_le_add (hab z) le_rfl)
          rw [← EReal.coe_add, EReal.coe_le_coe_iff]
          have hdist_ge : δ / 2 ≤ ‖y' - z‖ := by
            have htri : dist z y ≤ dist y' z + dist y' y := by
              simpa only [dist_comm z y'] using dist_triangle z y' y
            simp only [dist_eq_norm] at hzy hy' htri
            linarith [not_lt.mp hzy]
          have hy'_norm : ‖y'‖ ≤ ‖y‖ + δ / 2 := by
            have htri := norm_le_norm_sub_add y' y
            rw [← dist_eq_norm] at htri; linarith
          have hinner : -(‖b‖ * (‖y‖ + δ / 2)) - ‖b‖ * ‖y' - z‖ ≤ ⟪b, z⟫_ℝ := by
            have h1 : ⟪b, z⟫_ℝ = ⟪b, y'⟫_ℝ - ⟪b, y' - z⟫_ℝ := by rw [inner_sub_right]; ring
            have h4 := mul_le_mul_of_nonneg_left hy'_norm (norm_nonneg b)
            linarith [neg_abs_le ⟪b, y'⟫_ℝ, le_abs_self ⟪b, y' - z⟫_ℝ,
              abs_real_inner_le_norm b y', abs_real_inner_le_norm b (y' - z)]
          have hcomp : -(‖b‖ ^ 2 * x' / 2) ≤
              -(‖b‖ * ‖y' - z‖) + ‖y' - z‖ ^ 2 / (2 * x') := by
            have hsq : 0 ≤ (‖y' - z‖ - ‖b‖ * x') ^ 2 / (2 * x') :=
              div_nonneg (sq_nonneg _) (by positivity)
            have hid : (‖y' - z‖ - ‖b‖ * x') ^ 2 / (2 * x') =
                ‖y' - z‖ ^ 2 / (2 * x') - ‖b‖ * ‖y' - z‖ + ‖b‖ ^ 2 * x' / 2 := by
              field_simp [hx'pos.ne']; ring
            linarith
          have hhalf : B ≤ ‖y' - z‖ ^ 2 / (2 * x') := by
            have h3 : 8 * B * (δ ^ 2 / (8 * B)) = δ ^ 2 := by field_simp [hB_pos.ne']
            rw [le_div_iff₀ (by positivity)]
            nlinarith [min_le_right (1 : ℝ) (δ ^ 2 / (8 * B))]
          have hbx : ‖b‖ ^ 2 * x' / 2 ≤ ‖b‖ ^ 2 / 2 := by
            nlinarith [sq_nonneg ‖b‖, hx'.le.trans (min_le_left _ _)]
          have hsplit : ‖y' - z‖ ^ 2 / x' =
              ‖y' - z‖ ^ 2 / (2 * x') + ‖y' - z‖ ^ 2 / (2 * x') := by
            field_simp [hx'pos.ne']; ring
          linarith [le_max_right (1 : ℝ) (M₁ - α + ‖b‖ * (‖y‖ + δ / 2) + ‖b‖ ^ 2 / 2)]
  · have hcont := (infConvQuadExtension_continuousOn_openHalfSpace
      hΦ_conv hΦ_lsc hΦ_bot hΦ_dom).continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds (x := (x, y)) ⟨hx, mem_univ y⟩)
    exact hcont.lowerSemicontinuousAt c hc

/-- `infConvQuadExtension Φ (·, y)` is nonincreasing on `[0, ∞)`. -/
theorem infConvQuadExtension_antitone_fst (hΦ_bot : ∀ z, Φ z ≠ ⊥)
    (y : EuclideanSpace ℝ (Fin n)) :
    AntitoneOn (fun x ↦ infConvQuadExtension Φ (x, y)) (Ici 0) := by
  intro x₁ hx₁ x₂ hx₂ hxle
  dsimp only
  rcases eq_or_lt_of_le (mem_Ici.mp hx₁) with rfl | hx₁_pos
  · rw [infConvQuadExtension_zero hΦ_bot]
    rcases eq_or_lt_of_le (mem_Ici.mp hx₂) with rfl | hx₂_pos
    · rw [infConvQuadExtension_zero hΦ_bot]
    · simpa using infConvQuadExtension_le_of_pos Φ hx₂_pos y y
  · have hx₂_pos : 0 < x₂ := lt_of_lt_of_le hx₁_pos hxle
    rw [infConvQuadExtension_def, infConvQuadExtension_def]
    refine le_iInf fun y' ↦ (iInf_le _ y').trans ?_
    rw [benamouBrenierQuad_of_pos hx₂_pos, benamouBrenierQuad_of_pos hx₁_pos]
    exact add_le_add le_rfl (EReal.coe_le_coe_iff.mpr
      (div_le_div_of_nonneg_left (sq_nonneg _) hx₁_pos hxle))

/-- As `x → 0+`, `infConvQuadExtension Φ (x, y)` converges to `Φ y`. -/
theorem tendsto_infConvQuadExtension_nhdsGT_zero
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_lsc : LowerSemicontinuous Φ) (hΦ_bot : ∀ z, Φ z ≠ ⊥) (hΦ_dom : ∃ y₀, Φ y₀ ≠ ⊤)
    (y : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun x ↦ infConvQuadExtension Φ (x, y)) (𝓝[>] 0) (𝓝 (Φ y)) := by
  refine tendsto_nhdsGT_zero_of_lsc_of_le
    (lowerSemicontinuous_infConvQuadExtension hΦ_conv hΦ_lsc hΦ_bot hΦ_dom)
    (infConvQuadExtension_zero hΦ_bot) (fun z x hx ↦ ?_) y
  simpa using infConvQuadExtension_le_of_pos Φ hx z z

/-- Existence of a finite, lower semicontinuous, convex, strictly decreasing extension of a proper
lower semicontinuous convex function `Φ` to `[0, ∞) × ℝ^n`, proved via infimal convolution
(`infConvQuadExtension`). -/
theorem exists_finiteExtension_secondProof
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_lsc : LowerSemicontinuous Φ) (hΦ_bot : ∀ z, Φ z ≠ ⊥) (hΦ_dom : ∃ y₀, Φ y₀ ≠ ⊤) :
    ∃ φ : ℝ × EuclideanSpace ℝ (Fin n) → EReal,
      Convex ℝ {p : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ | φ p.1 ≤ p.2} ∧
      LowerSemicontinuous φ ∧
      (∀ p, p.1 < 0 → φ p = ⊤) ∧
      (∀ p, φ p ≠ ⊥) ∧
      (∀ y, φ (0, y) = Φ y) ∧
      (∀ x > 0, ∀ y, φ (x, y) ≠ ⊤) ∧
      (∀ y, StrictAntiOn (fun x ↦ φ (x, y)) (Ici 0)) ∧
      (∀ y, Tendsto (fun x ↦ φ (x, y)) (𝓝[>] 0) (𝓝 (Φ y))) := by
  have hneg_conv : ConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ -x) :=
    ⟨convex_Ici 0, fun x _ y _ a b _ _ _ ↦ le_of_eq (by simp only [smul_eq_mul]; ring)⟩
  exact ⟨fun p ↦ infConvQuadExtension Φ p + ((-p.1 : ℝ) : EReal),
    finiteExtension_add_fst (convex_epigraph_infConvQuadExtension hΦ_conv hΦ_bot)
      (lowerSemicontinuous_infConvQuadExtension hΦ_conv hΦ_lsc hΦ_bot hΦ_dom)
      (fun p hp ↦ infConvQuadExtension_of_neg hΦ_bot hp p.2)
      (infConvQuadExtension_ne_bot hΦ_conv hΦ_lsc hΦ_bot)
      (infConvQuadExtension_zero hΦ_bot)
      (fun x hx y ↦ infConvQuadExtension_ne_top_of_pos hΦ_dom hx y)
      (infConvQuadExtension_antitone_fst hΦ_bot)
      (tendsto_infConvQuadExtension_nhdsGT_zero hΦ_conv hΦ_lsc hΦ_bot hΦ_dom)
      hΦ_bot hneg_conv continuous_neg.continuousOn
      (fun _ _ _ _ h ↦ neg_lt_neg h) neg_zero⟩

end InfConv

/-! ### Section 4: Strict convexity lemma (`strictConvexOn_add_fst`) -/

/-- If `f : (0, ∞) × ℝ^n → ℝ` is convex and strictly convex in `y` for each `x > 0`, and
`ψ : (0, ∞) → ℝ` is strictly convex, then `(x, y) ↦ f (x, y) + ψ x` is strictly convex on
`(0, ∞) × ℝ^n`. -/
theorem strictConvexOn_add_fst {n : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {ψ : ℝ → ℝ}
    (hf : ConvexOn ℝ (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) f)
    (hf_strict : ∀ x > 0, StrictConvexOn ℝ (univ : Set (EuclideanSpace ℝ (Fin n)))
      (fun y ↦ f (x, y)))
    (hψ : StrictConvexOn ℝ (Ioi (0 : ℝ)) ψ) :
    StrictConvexOn ℝ (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))))
      (fun p ↦ f p + ψ p.1) := by
  refine ⟨(convex_Ioi (0 : ℝ)).prod convex_univ,
    fun ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hne a b ha hb hab ↦ ?_⟩
  have hf_le := hf.2 hp₁ hp₂ ha.le hb.le hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hf_le ⊢
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ y₂ := fun h ↦ hne (Prod.ext rfl h)
    have hax : a * x₁ + b * x₁ = x₁ := by rw [← add_mul, hab, one_mul]
    have hψ_id : a * ψ x₁ + b * ψ x₁ = ψ x₁ := by rw [← add_mul, hab, one_mul]
    have hf_lt := (hf_strict x₁ hp₁.1).2 (mem_univ y₁) (mem_univ y₂) hy ha hb hab
    simp only [smul_eq_mul] at hf_lt
    rw [hax]; linarith
  · have hψ_lt := hψ.2 hp₁.1 hp₂.1 hx ha hb hab
    simp only [smul_eq_mul] at hψ_lt
    linarith

/-! ### Section 5: Strictly convex finite extensions -/

section StrictConvex

variable {n : ℕ} {Φ : EuclideanSpace ℝ (Fin n) → EReal}

/-- For each `x > 0` and `y ∈ ℝ^n`, the infimal convolution objective `z ↦ Φ z + ‖y - z‖^2 / x`
attains its minimum at a unique point `y'` in the effective domain of `Φ`. -/
theorem existsUnique_min_infConvQuad
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_lsc : LowerSemicontinuous Φ) (hΦ_bot : ∀ z, Φ z ≠ ⊥) (hΦ_dom : ∃ y₀, Φ y₀ ≠ ⊤)
    {x : ℝ} (hx : 0 < x) (y : EuclideanSpace ℝ (Fin n)) :
    ∃! y' : EuclideanSpace ℝ (Fin n),
      Φ y' ≠ ⊤ ∧ infConvQuadExtension Φ (x, y) = Φ y' + ((‖y - y'‖ ^ 2 / x : ℝ) : EReal) := by
  let g : EuclideanSpace ℝ (Fin n) → EReal := fun z ↦ Φ z + ((‖y - z‖ ^ 2 / x : ℝ) : EReal)
  have hg_inf : infConvQuadExtension Φ (x, y) = ⨅ z, g z := by
    rw [infConvQuadExtension_def]; congr 1; ext z; rw [benamouBrenierQuad_of_pos hx]
  have hg_lsc : LowerSemicontinuous g := lowerSemicontinuous_add_coe hΦ_lsc (by fun_prop)
  obtain ⟨y₀, hy₀⟩ := hΦ_dom
  set M : ℝ := (Φ y₀).toReal + ‖y - y₀‖ ^ 2 / x
  set K : Set (EuclideanSpace ℝ (Fin n)) := {z | g z ≤ (M : EReal)}
  have hK_ne : K.Nonempty := ⟨y₀, by
    simp only [K, mem_ofPred_eq, g, M, EReal.coe_add, EReal.coe_toReal hy₀ (hΦ_bot y₀), le_rfl]⟩
  obtain ⟨⟨α, b⟩, hab⟩ := nonempty_affine_minorants hΦ_conv hΦ_lsc hΦ_bot
  set C : ℝ := max 0 (x * (M - α - ⟪b, y⟫_ℝ) + (‖b‖ * x / 2) ^ 2)
  set R : ℝ := ‖b‖ * x / 2 + Real.sqrt C
  have hK_sub : K ⊆ Metric.closedBall y R := by
    intro z hz
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    have hle : ((α + ⟪b, z⟫_ℝ : ℝ) : EReal) + ((‖y - z‖ ^ 2 / x : ℝ) : EReal) ≤ (M : EReal) :=
      (add_le_add (hab z) le_rfl).trans hz
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    have hinner : ⟪b, y⟫_ℝ - ‖b‖ * ‖y - z‖ ≤ ⟪b, z⟫_ℝ := by
      have h1 : ⟪b, z⟫_ℝ = ⟪b, y⟫_ℝ - ⟪b, y - z⟫_ℝ := by rw [inner_sub_right]; ring
      linarith [real_inner_le_norm b (y - z)]
    have hmul : ‖y - z‖ ^ 2 - ‖b‖ * x * ‖y - z‖ ≤ x * (M - α - ⟪b, y⟫_ℝ) := by
      have h3 : x * (‖y - z‖ ^ 2 / x - ‖b‖ * ‖y - z‖) = ‖y - z‖ ^ 2 - ‖b‖ * x * ‖y - z‖ := by
        field_simp [hx.ne']
      nlinarith [mul_le_mul_of_nonneg_left (show ‖y - z‖ ^ 2 / x - ‖b‖ * ‖y - z‖ ≤
        M - α - ⟪b, y⟫_ℝ by linarith) hx.le]
    have hsq : (‖y - z‖ - ‖b‖ * x / 2) ^ 2 ≤ C := by
      dsimp only [C]
      nlinarith [le_max_right (0 : ℝ) (x * (M - α - ⟪b, y⟫_ℝ) + (‖b‖ * x / 2) ^ 2)]
    dsimp only [R]
    linarith [(le_abs_self _).trans (Real.abs_le_sqrt hsq)]
  have hK_compact : IsCompact K :=
    (isCompact_closedBall y R).of_isClosed_subset (hg_lsc.isClosed_preimage (M : EReal)) hK_sub
  obtain ⟨y', hy'K, hy'min⟩ :=
    LowerSemicontinuousOn.exists_isMinOn hK_ne hK_compact (hg_lsc.lowerSemicontinuousOn K)
  have hy'eq : infConvQuadExtension Φ (x, y) = g y' := by
    rw [hg_inf]
    refine le_antisymm (iInf_le g y') (le_iInf fun z ↦ ?_)
    by_cases hz : z ∈ K
    · exact hy'min hz
    · exact hy'K.trans (not_le.mp hz).le
  have hy'dom : Φ y' ≠ ⊤ := fun h ↦ by
    have htop := infConvQuadExtension_ne_top_of_pos ⟨y₀, hy₀⟩ hx y
    rw [hy'eq] at htop; simp [g, h] at htop
  refine ⟨y', ⟨hy'dom, hy'eq⟩, fun z ⟨hz_dom, hz_eq⟩ ↦ ?_⟩
  by_contra hne
  set m : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • y'
  have hΦ_comb := hΦ_conv (x := (z, (Φ z).toReal)) (EReal.le_coe_toReal hz_dom)
    (y := (y', (Φ y').toReal)) (EReal.le_coe_toReal hy'dom)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hΦ_comb
  have hsub_m : y - m = (1 / 2 : ℝ) • (y - z) + (1 / 2 : ℝ) • (y - y') := by
    dsimp only [m]; rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul]; norm_num
  have hnorm_m : ‖y - m‖ ^ 2 < 1 / 2 * ‖y - z‖ ^ 2 + 1 / 2 * ‖y - y'‖ ^ 2 := by
    rw [hsub_m, norm_convex_combo_sq (by norm_num), show (y - z) - (y - y') = y' - z by abel]
    nlinarith [sq_pos_of_pos (norm_sub_pos_iff.mpr (Ne.symm hne))]
  have hgm_lt : g m < infConvQuadExtension Φ (x, y) := by
    have hval_z : (infConvQuadExtension Φ (x, y)).toReal = (Φ z).toReal + ‖y - z‖ ^ 2 / x := by
      rw [hz_eq, EReal.toReal_add hz_dom (hΦ_bot z) (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
        EReal.toReal_coe]
    have hval_y' : (infConvQuadExtension Φ (x, y)).toReal = (Φ y').toReal + ‖y - y'‖ ^ 2 / x := by
      rw [hy'eq, EReal.toReal_add hy'dom (hΦ_bot y') (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
        EReal.toReal_coe]
    rw [← EReal.coe_toReal (infConvQuadExtension_ne_top_of_pos ⟨y₀, hy₀⟩ hx y)
      (infConvQuadExtension_ne_bot hΦ_conv hΦ_lsc hΦ_bot (x, y))]
    refine (add_le_add hΦ_comb le_rfl).trans_lt ?_
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
    have hdiv : ‖y - m‖ ^ 2 / x < 1 / 2 * (‖y - z‖ ^ 2 / x) + 1 / 2 * (‖y - y'‖ ^ 2 / x) := by
      rw [show 1 / 2 * (‖y - z‖ ^ 2 / x) + 1 / 2 * (‖y - y'‖ ^ 2 / x) =
        (1 / 2 * ‖y - z‖ ^ 2 + 1 / 2 * ‖y - y'‖ ^ 2) / x by ring]
      exact div_lt_div_of_pos_right hnorm_m hx
    linarith
  exact hgm_lt.not_ge (hg_inf ▸ iInf_le g m)

/-- If `Φ` is proper, lower semicontinuous, convex, and strictly convex on its effective domain,
then for every `x > 0` the slice `y ↦ (infConvQuadExtension Φ (x, y)).toReal` is strictly convex
on `ℝ^n`. -/
theorem strictConvexOn_snd_infConvQuadExtension
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_lsc : LowerSemicontinuous Φ) (hΦ_bot : ∀ z, Φ z ≠ ⊥) (hΦ_dom : ∃ y₀, Φ y₀ ≠ ⊤)
    (hΦ_strict : StrictConvexOn ℝ {z | Φ z ≠ ⊤} (fun z ↦ (Φ z).toReal))
    {x : ℝ} (hx : 0 < x) :
    StrictConvexOn ℝ (univ : Set (EuclideanSpace ℝ (Fin n)))
      (fun y ↦ (infConvQuadExtension Φ (x, y)).toReal) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ hne a b ha hb hab ↦ ?_⟩
  obtain ⟨y₁', ⟨hy₁'_dom, hy₁'_eq⟩, -⟩ :=
    existsUnique_min_infConvQuad hΦ_conv hΦ_lsc hΦ_bot hΦ_dom hx y₁
  obtain ⟨y₂', ⟨hy₂'_dom, hy₂'_eq⟩, -⟩ :=
    existsUnique_min_infConvQuad hΦ_conv hΦ_lsc hΦ_bot hΦ_dom hx y₂
  have hval₁ : (infConvQuadExtension Φ (x, y₁)).toReal = (Φ y₁').toReal + ‖y₁ - y₁'‖ ^ 2 / x := by
    rw [hy₁'_eq, EReal.toReal_add hy₁'_dom (hΦ_bot y₁') (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
      EReal.toReal_coe]
  have hval₂ : (infConvQuadExtension Φ (x, y₂)).toReal = (Φ y₂').toReal + ‖y₂ - y₂'‖ ^ 2 / x := by
    rw [hy₂'_eq, EReal.toReal_add hy₂'_dom (hΦ_bot y₂') (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
      EReal.toReal_coe]
  set y' : EuclideanSpace ℝ (Fin n) := a • y₁' + b • y₂'
  have hy'_dom : Φ y' ≠ ⊤ := by
    have hcomb := hΦ_conv (x := (y₁', (Φ y₁').toReal)) (EReal.le_coe_toReal hy₁'_dom)
      (y := (y₂', (Φ y₂').toReal)) (EReal.le_coe_toReal hy₂'_dom) ha.le hb.le hab
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb
    exact (hcomb.trans_lt (EReal.coe_lt_top _)).ne
  have hle_comb : (infConvQuadExtension Φ (x, a • y₁ + b • y₂)).toReal ≤
      (Φ y').toReal + ‖(a • y₁ + b • y₂) - y'‖ ^ 2 / x := by
    have h1 := infConvQuadExtension_le_of_pos Φ hx (a • y₁ + b • y₂) y'
    rw [← EReal.coe_toReal (infConvQuadExtension_ne_top_of_pos hΦ_dom hx _)
      (infConvQuadExtension_ne_bot hΦ_conv hΦ_lsc hΦ_bot (x, a • y₁ + b • y₂)),
      ← EReal.coe_toReal hy'_dom (hΦ_bot y'), ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    exact h1
  have hsub : (a • y₁ + b • y₂) - y' = a • (y₁ - y₁') + b • (y₂ - y₂') := by
    dsimp only [y']; simp [smul_sub]; abel
  have hquad : ‖(a • y₁ + b • y₂) - y'‖ ^ 2 / x =
      a * (‖y₁ - y₁'‖ ^ 2 / x) + b * (‖y₂ - y₂'‖ ^ 2 / x) -
        a * b / x * ‖(y₁ - y₁') - (y₂ - y₂')‖ ^ 2 := by
    rw [hsub, norm_convex_combo_sq hab]; ring
  simp only [smul_eq_mul]
  rw [hval₁, hval₂]
  by_cases hy'eq : y₁' = y₂'
  · subst hy'eq
    have hy'_self : y' = y₁' := by dsimp only [y']; rw [← add_smul, hab, one_smul]
    have hΦ_id : a * (Φ y₁').toReal + b * (Φ y₁').toReal = (Φ y₁').toReal := by
      rw [← add_mul, hab, one_mul]
    have hpos : 0 < a * b / x * ‖y₁ - y₂‖ ^ 2 := by
      have h1 : 0 < ‖y₁ - y₂‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
      positivity
    rw [hy'_self] at hle_comb hquad
    rw [show (y₁ - y₁') - (y₂ - y₁') = y₁ - y₂ by abel] at hquad
    linarith
  · have hΦ_lt := hΦ_strict.2 hy₁'_dom hy₂'_dom hy'eq ha hb hab
    simp only [smul_eq_mul] at hΦ_lt
    have hnonneg : 0 ≤ a * b / x * ‖(y₁ - y₁') - (y₂ - y₂')‖ ^ 2 := by positivity
    linarith

/-- If `Φ` is proper, lower semicontinuous, convex, and strictly convex on its effective domain,
there exists a lower semicontinuous convex extension `φ` to `[0, ∞) × ℝ^n` that is finite and
strictly convex on `(0, ∞) × ℝ^n`, strictly decreasing in `x` on `[0, ∞)`, and satisfies
`φ(x, y) → Φ(y)` as `x → 0+`. -/
theorem exists_strictConvex_finiteExtension
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_lsc : LowerSemicontinuous Φ) (hΦ_bot : ∀ z, Φ z ≠ ⊥) (hΦ_dom : ∃ y₀, Φ y₀ ≠ ⊤)
    (hΦ_strict : StrictConvexOn ℝ {z | Φ z ≠ ⊤} (fun z ↦ (Φ z).toReal)) :
    ∃ φ : ℝ × EuclideanSpace ℝ (Fin n) → EReal,
      Convex ℝ {p : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ | φ p.1 ≤ p.2} ∧
      LowerSemicontinuous φ ∧
      (∀ p, p.1 < 0 → φ p = ⊤) ∧
      (∀ p, φ p ≠ ⊥) ∧
      (∀ y, φ (0, y) = Φ y) ∧
      (∀ x > 0, ∀ y, φ (x, y) ≠ ⊤) ∧
      (∀ y, StrictAntiOn (fun x ↦ φ (x, y)) (Ici 0)) ∧
      (∀ y, Tendsto (fun x ↦ φ (x, y)) (𝓝[>] 0) (𝓝 (Φ y))) ∧
      StrictConvexOn ℝ (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))))
        (fun p ↦ (φ p).toReal) := by
  let ψ : ℝ → ℝ := fun x ↦ -x / (x + 1)
  have hψ_strict_Ici : StrictConvexOn ℝ (Ici (0 : ℝ)) ψ := by
    refine ⟨convex_Ici 0, fun x₁ hx₁ x₂ hx₂ hne a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, ψ]
    have h1 : 0 < x₁ + 1 := by linarith [mem_Ici.mp hx₁]
    have h2 : 0 < x₂ + 1 := by linarith [mem_Ici.mp hx₂]
    have h3 : 0 < a * x₁ + b * x₂ + 1 := by nlinarith [mem_Ici.mp hx₁, mem_Ici.mp hx₂]
    have hid : a * (-x₁ / (x₁ + 1)) + b * (-x₂ / (x₂ + 1)) -
        -(a * x₁ + b * x₂) / (a * x₁ + b * x₂ + 1) =
        a * b * (x₁ - x₂) ^ 2 / ((x₁ + 1) * (x₂ + 1) * (a * x₁ + b * x₂ + 1)) := by
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq
      field_simp [h1.ne', h2.ne', h3.ne']; ring
    have hpos : 0 < a * b * (x₁ - x₂) ^ 2 / ((x₁ + 1) * (x₂ + 1) * (a * x₁ + b * x₂ + 1)) := by
      have hsq : 0 < (x₁ - x₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      positivity
    linarith
  have hψ_cont : ContinuousOn ψ (Ici (0 : ℝ)) :=
    continuousOn_neg.div (continuousOn_id.add continuousOn_const) fun x hx ↦ by
      linarith [mem_Ici.mp hx]
  have hψ_anti : StrictAntiOn ψ (Ici (0 : ℝ)) := fun x₁ hx₁ x₂ hx₂ hlt ↦ by
    dsimp only [ψ]
    rw [div_lt_div_iff₀ (by linarith [mem_Ici.mp hx₂]) (by linarith [mem_Ici.mp hx₁])]
    nlinarith
  have hbase := finiteExtension_add_fst (convex_epigraph_infConvQuadExtension hΦ_conv hΦ_bot)
    (lowerSemicontinuous_infConvQuadExtension hΦ_conv hΦ_lsc hΦ_bot hΦ_dom)
    (fun p hp ↦ infConvQuadExtension_of_neg hΦ_bot hp p.2)
    (infConvQuadExtension_ne_bot hΦ_conv hΦ_lsc hΦ_bot)
    (infConvQuadExtension_zero hΦ_bot)
    (fun x hx y ↦ infConvQuadExtension_ne_top_of_pos hΦ_dom hx y)
    (infConvQuadExtension_antitone_fst hΦ_bot)
    (tendsto_infConvQuadExtension_nhdsGT_zero hΦ_conv hΦ_lsc hΦ_bot hΦ_dom)
    hΦ_bot hψ_strict_Ici.convexOn hψ_cont hψ_anti (by simp [ψ])
  refine ⟨fun p ↦ infConvQuadExtension Φ p + ((ψ p.1 : ℝ) : EReal),
    hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1, hbase.2.2.2.2.2.1,
    hbase.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.2, ?_⟩
  have hsc := strictConvexOn_add_fst
    (convexOn_toReal_infConvQuadExtension hΦ_conv hΦ_lsc hΦ_bot hΦ_dom)
    (fun x hx ↦ strictConvexOn_snd_infConvQuadExtension hΦ_conv hΦ_lsc hΦ_bot hΦ_dom hΦ_strict hx)
    (hψ_strict_Ici.subset Ioi_subset_Ici_self (convex_Ioi 0))
  refine hsc.congr fun p hp ↦ ?_
  rw [EReal.toReal_add (infConvQuadExtension_ne_top_of_pos hΦ_dom hp.1 p.2)
    (infConvQuadExtension_ne_bot hΦ_conv hΦ_lsc hΦ_bot p)
    (EReal.coe_ne_top _) (EReal.coe_ne_bot _), EReal.toReal_coe]

/-- The real epigraph of `(x, y) ↦ infConvQuadExtension Φ (x, y) + x^2` is convex. -/
theorem convex_epigraph_infConvQuadExtension_add_sq
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_bot : ∀ z, Φ z ≠ ⊥) :
    Convex ℝ {p : (ℝ × EuclideanSpace ℝ (Fin n)) × ℝ |
      infConvQuadExtension Φ p.1 + ((p.1.1 ^ 2 : ℝ) : EReal) ≤ p.2} := by
  have hsq : ConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ 2) :=
    ⟨convex_Ici 0, fun x₁ _ x₂ _ a b ha hb hab ↦ by
      simp only [smul_eq_mul]
      have hid : a * x₁ ^ 2 + b * x₂ ^ 2 - (a * x₁ + b * x₂) ^ 2 = a * b * (x₁ - x₂) ^ 2 := by
        have hb_eq : b = 1 - a := by linarith
        subst hb_eq; ring
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x₁ - x₂))]⟩
  exact convex_epigraph_add_fst_of_convexOn (convex_epigraph_infConvQuadExtension hΦ_conv hΦ_bot)
    (fun p hp ↦ infConvQuadExtension_of_neg hΦ_bot hp p.2) hsq

/-- `(x, y) ↦ infConvQuadExtension Φ (x, y) + x^2` is lower semicontinuous on `ℝ × ℝ^n`. -/
theorem lowerSemicontinuous_infConvQuadExtension_add_sq
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_lsc : LowerSemicontinuous Φ) (hΦ_bot : ∀ z, Φ z ≠ ⊥) (hΦ_dom : ∃ y₀, Φ y₀ ≠ ⊤) :
    LowerSemicontinuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      infConvQuadExtension Φ p + ((p.1 ^ 2 : ℝ) : EReal) :=
  lowerSemicontinuous_add_fst_of_continuousOn
    (lowerSemicontinuous_infConvQuadExtension hΦ_conv hΦ_lsc hΦ_bot hΦ_dom)
    (fun p hp ↦ infConvQuadExtension_of_neg hΦ_bot hp p.2) (continuous_pow 2).continuousOn

/-- As `x → 0+`, `infConvQuadExtension Φ (x, y) + x^2` converges to `Φ y`. -/
theorem tendsto_infConvQuadExtension_add_sq_nhdsGT_zero
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_lsc : LowerSemicontinuous Φ) (hΦ_bot : ∀ z, Φ z ≠ ⊥) (hΦ_dom : ∃ y₀, Φ y₀ ≠ ⊤)
    (y : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun x ↦ infConvQuadExtension Φ (x, y) + ((x ^ 2 : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 (Φ y)) :=
  tendsto_add_fst_nhdsGT_zero
    (tendsto_infConvQuadExtension_nhdsGT_zero hΦ_conv hΦ_lsc hΦ_bot hΦ_dom) hΦ_bot
    (by simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds) y

/-- When `Φ` is proper, lower semicontinuous, convex, and strictly convex on its effective domain,
the nonnegative-preserving extension `(x, y) ↦ (infConvQuadExtension Φ (x, y) + x^2).toReal` is
strictly convex on `(0, ∞) × ℝ^n`. -/
theorem strictConvexOn_infConvQuadExtension_add_sq
    (hΦ_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hΦ_lsc : LowerSemicontinuous Φ) (hΦ_bot : ∀ z, Φ z ≠ ⊥) (hΦ_dom : ∃ y₀, Φ y₀ ≠ ⊤)
    (hΦ_strict : StrictConvexOn ℝ {z | Φ z ≠ ⊤} (fun z ↦ (Φ z).toReal)) :
    StrictConvexOn ℝ (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))))
      (fun p ↦ (infConvQuadExtension Φ p + ((p.1 ^ 2 : ℝ) : EReal)).toReal) := by
  have hsq_strict : StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ 2) :=
    ⟨convex_Ioi 0, fun x₁ _ x₂ _ hne a b ha hb hab ↦ by
      simp only [smul_eq_mul]
      have hid : a * x₁ ^ 2 + b * x₂ ^ 2 - (a * x₁ + b * x₂) ^ 2 = a * b * (x₁ - x₂) ^ 2 := by
        have hb_eq : b = 1 - a := by linarith
        subst hb_eq; ring
      have hpos : 0 < a * b * (x₁ - x₂) ^ 2 :=
        mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      linarith⟩
  have hsc := strictConvexOn_add_fst
    (convexOn_toReal_infConvQuadExtension hΦ_conv hΦ_lsc hΦ_bot hΦ_dom)
    (fun x hx ↦ strictConvexOn_snd_infConvQuadExtension hΦ_conv hΦ_lsc hΦ_bot hΦ_dom hΦ_strict hx)
    hsq_strict
  refine hsc.congr fun p hp ↦ ?_
  rw [EReal.toReal_add (infConvQuadExtension_ne_top_of_pos hΦ_dom hp.1 p.2)
    (infConvQuadExtension_ne_bot hΦ_conv hΦ_lsc hΦ_bot p)
    (EReal.coe_ne_top _) (EReal.coe_ne_bot _), EReal.toReal_coe]

end StrictConvex

end Papers.arxiv_2311_02671
