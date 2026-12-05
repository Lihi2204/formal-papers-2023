module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On the regularization of
   sequences and associated weight functions", arXiv:2307.07902 (v1),
   https://arxiv.org/abs/2307.07902, DOI: https://doi.org/10.36045/j.bbms.230808. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Nat.Nth
public import Papers.arxiv_2307_07902.Defs
import Mathlib.Analysis.Asymptotics.LinearGrowth
import Mathlib.Topology.Order.Lattice
import TauCeti.Analysis.Convex.Sequence.Asymptotic
import TauCeti.Analysis.Convex.Sequence.Interpolation
import TauCeti.Analysis.Convex.Sequence.Supporting
import TauCeti.Analysis.Convex.Sequence.Vertex

/-!
# Convex Minorants, Trace Duality, and Non-Standard Slope Regimes

Complete formalization of the additive convex-regularization theory of `arXiv:2307.07902v1`
(Section 3.1 and Section 4) under standard Lean axioms.

## Main results

* Discrete, piecewise-linear, and epigraph characterizations of `IsConvexSeq`, continuity of
  `piecewiseLinearSeq`, asymptotic slope implications `(3.1)`–`(3.1b)`, and existence and
  universal properties of `convexMinorant` whenever `slopeLiminf a ≠ ⊥`.
* Unrestricted trace function `traceFun` and Legendre–Fenchel duality across `slopeLiminf = ⊥`
  (Section 4.1) and `slopeLiminf ≠ ⊥` (Section 3.1 and Section 4.2), including attainment,
  monotonicity, convexity, continuity, limit at `-∞`, and the unified duality theorem for
  `convexMinorant` and `extendedConvexMinorant`.
* Iterative supporting-line contact indices (`contactIndex`), chord slopes (`contactSlope`), and
  vertical-axis intercepts (`contactIntercept`) in the superlinear regime
  `lim_{p → +∞} a_p / p = +∞`.
* Explicit non-standard slope examples (`almostAffineSeq1`, `linearSeq`, `example44Slope`, and
  `example44Seq`).

## Source correspondence

* `arXiv:2307.07902v1`, Section 3.1.
* `arXiv:2307.07902v1`, Section 4.1,
  Section 4.2, Example 4.3, and Example 4.4.
-/

namespace Papers.arxiv_2307_07902

open Filter Topology Set

public section

/-! ### Discrete convexity, piecewise-linear interpolation, and epigraph convexity -/

private def liftSeq (a : ℕ → ℝ) : ℕ → WithTop ℝ := fun n ↦ (a n : WithTop ℝ)

private theorem liftSeq_ne_top (a : ℕ → ℝ) (n : ℕ) : liftSeq a n ≠ ⊤ := WithTop.coe_ne_top

private theorem liftSeq_untop₀ (a : ℕ → ℝ) (n : ℕ) : (liftSeq a n).untop₀ = a n :=
  WithTop.untop₀_coe (a n)

private theorem setOf_liftSeq_ne_top (a : ℕ → ℝ) : {n : ℕ | liftSeq a n ≠ ⊤} = Set.univ :=
  Set.eq_univ_of_forall (liftSeq_ne_top a)

private theorem finiteEdges_liftSeq (a : ℕ → ℝ) :
    TauCeti.finiteEdges (liftSeq a) = Set.univ := by
  ext n; simp [TauCeti.mem_finiteEdges, liftSeq_ne_top]

private theorem unitSlope_liftSeq (a : ℕ → ℝ) (n : ℕ) :
    TauCeti.unitSlope (liftSeq a) n = a (n + 1) - a n := by
  rw [TauCeti.unitSlope_def, liftSeq_untop₀, liftSeq_untop₀]

private theorem tauCeti_isConvexSeq_iff {a : ℕ → ℝ} :
    TauCeti.IsConvexSeq (liftSeq a) ↔ IsConvexSeq a := by
  rw [TauCeti.isConvexSeq_iff_two_mul_le, isConvexSeq_iff]
  have hord : Set.OrdConnected {n : ℕ | liftSeq a n ≠ ⊤} := by
    rw [setOf_liftSeq_ne_top]; exact Set.ordConnected_univ
  constructor
  · rintro ⟨_, h⟩ p hp
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hp
    simpa [liftSeq_untop₀] using h n (liftSeq_ne_top a n) (liftSeq_ne_top a (n + 2))
  · intro h
    refine ⟨hord, fun n _ _ ↦ ?_⟩
    simpa [liftSeq_untop₀] using h (n + 1) (Nat.le_add_left 1 n)

private theorem eqOn_linearInterpolate_piecewiseLinearSeq (a : ℕ → ℝ) :
    Set.EqOn (TauCeti.linearInterpolate a) (piecewiseLinearSeq a) (Set.Ici 0) := by
  intro x hx
  have hx' : ¬ x < 0 := not_lt.mpr hx
  rw [piecewiseLinearSeq_def, TauCeti.linearInterpolate_def]
  simp only [hx', ↓reduceIte]
  ring

private theorem isConvexSeq_affine_real (m d : ℝ) :
    IsConvexSeq (fun q : ℕ ↦ (q : ℝ) * m + d) := by
  rw [isConvexSeq_iff]
  intro q hq
  rw [Nat.cast_sub hq]
  push_cast
  linarith

private theorem convexSeq_supportingLine_le {b : ℕ → ℝ} (hb : IsConvexSeq b) (n q : ℕ) :
    b n + ((q : ℝ) - (n : ℝ)) * (b (n + 1) - b n) ≤ b q := by
  have h := (tauCeti_isConvexSeq_iff.mpr hb).supportingLine_le
    (liftSeq_ne_top b n) (liftSeq_ne_top b (n + 1)) q
  rw [liftSeq_untop₀, unitSlope_liftSeq] at h
  exact WithTop.coe_le_coe.mp h

/-- The piecewise-linear interpolation agrees with the sequence at every natural index. -/
@[simp]
theorem piecewiseLinearSeq_natCast (a : ℕ → ℝ) (p : ℕ) :
    piecewiseLinearSeq a (p : ℝ) = a p := by
  rw [← eqOn_linearInterpolate_piecewiseLinearSeq a (Nat.cast_nonneg p),
    TauCeti.linearInterpolate_natCast]

/-- The piecewise-linear interpolation agrees with `a 0` at `0`. -/
@[simp]
theorem piecewiseLinearSeq_zero (a : ℕ → ℝ) : piecewiseLinearSeq a 0 = a 0 := by
  simpa using piecewiseLinearSeq_natCast a 0

/-- On each unit interval `[n, n + 1]`, `piecewiseLinearSeq a` is affine between `a n` and
`a (n + 1)`. -/
theorem piecewiseLinearSeq_of_mem_Icc (a : ℕ → ℝ) {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc (n : ℝ) (n + 1)) :
    piecewiseLinearSeq a x = a n + (x - n) * (a (n + 1) - a n) := by
  rw [← eqOn_linearInterpolate_piecewiseLinearSeq a ((Nat.cast_nonneg n).trans hx.1),
    TauCeti.linearInterpolate_of_mem_Icc a hx]

private theorem continuousOn_piecewiseLinearSeq_Icc (a : ℕ → ℝ) (n : ℕ) :
    ContinuousOn (piecewiseLinearSeq a) (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
  have hc : ContinuousOn (fun y : ℝ ↦ a n + (y - n) * (a (n + 1) - a n))
      (Set.Icc (n : ℝ) (n + 1)) := by fun_prop
  simpa [Nat.cast_add, Nat.cast_one] using hc.congr fun y hy ↦ piecewiseLinearSeq_of_mem_Icc a hy

/-- The piecewise-linear extension `piecewiseLinearSeq a` is continuous on all of `ℝ`. -/
theorem continuous_piecewiseLinearSeq (a : ℕ → ℝ) : Continuous (piecewiseLinearSeq a) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hcongr : piecewiseLinearSeq a =ᶠ[𝓝 x] fun _ ↦ a 0 := by
      filter_upwards [gt_mem_nhds hx] with y hy
      rw [piecewiseLinearSeq_def]; simp [hy]
    exact continuousAt_const.congr hcongr.symm
  · have hleft : ContinuousWithinAt (piecewiseLinearSeq a) (Set.Iic 0) 0 := by
      refine continuousWithinAt_const.congr (fun y hy ↦ ?_) (piecewiseLinearSeq_zero a)
      rcases lt_or_eq_of_le hy with hlt | rfl
      · rw [piecewiseLinearSeq_def]; simp [hlt]
      · exact piecewiseLinearSeq_zero a
    have hge : ContinuousWithinAt (piecewiseLinearSeq a) (Set.Ici 0) 0 := by
      have hc0 := continuousOn_piecewiseLinearSeq_Icc a 0 0 (by simp)
      simp only [Nat.cast_zero, zero_add, Nat.cast_one] at hc0
      exact hc0.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)
    exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hge⟩
  · let n : ℕ := ⌊x⌋₊
    by_cases hxn : (n : ℝ) < x
    · have hlt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
      have hc : ContinuousAt (fun y : ℝ ↦ a n + (y - n) * (a (n + 1) - a n)) x := by fun_prop
      refine hc.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hxn hlt] with y hy
      exact piecewiseLinearSeq_of_mem_Icc a ⟨hy.1.le, hy.2.le⟩
    · have heq : x = (n : ℝ) := le_antisymm (not_lt.mp hxn) (Nat.floor_le hx.le)
      rcases n with _ | m
      · rw [Nat.cast_zero] at heq; linarith
      · rw [heq]
        have hle' := (continuousOn_piecewiseLinearSeq_Icc a m ((m + 1 : ℕ) : ℝ)
          ⟨by exact_mod_cast Nat.le_succ m, le_rfl⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsLE (by exact_mod_cast Nat.lt_succ_self m))
        have hge' := (continuousOn_piecewiseLinearSeq_Icc a (m + 1) ((m + 1 : ℕ) : ℝ)
          ⟨le_rfl, by exact_mod_cast Nat.le_succ (m + 1)⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE (by exact_mod_cast Nat.lt_succ_self (m + 1)))
        exact continuousAt_iff_continuous_left_right.mpr ⟨hle', hge'⟩

/-- The piecewise-linear interpolation `piecewiseLinearSeq a` is continuous on `[0, +∞)`. -/
theorem continuousOn_piecewiseLinearSeq (a : ℕ → ℝ) :
    ContinuousOn (piecewiseLinearSeq a) (Set.Ici 0) :=
  (continuous_piecewiseLinearSeq a).continuousOn

/-- Discrete convexity of `a` is equivalent to monotonicity of its forward differences
`p ↦ a (p + 1) - a p`. -/
theorem isConvexSeq_iff_monotone_diff {a : ℕ → ℝ} :
    IsConvexSeq a ↔ Monotone (fun p : ℕ ↦ a (p + 1) - a p) := by
  rw [← tauCeti_isConvexSeq_iff, TauCeti.isConvexSeq_iff, finiteEdges_liftSeq,
    setOf_liftSeq_ne_top]
  simp only [Set.ordConnected_univ, true_and, monotoneOn_univ]
  exact ⟨fun h i j hij ↦ by simpa [unitSlope_liftSeq] using h hij,
    fun h i j hij ↦ by simpa [unitSlope_liftSeq] using h hij⟩

/-- Discrete convexity of `a` is equivalent to convexity of `piecewiseLinearSeq a` on `[0, +∞)`.
-/
theorem isConvexSeq_iff_convexOn_piecewiseLinearSeq {a : ℕ → ℝ} :
    IsConvexSeq a ↔ ConvexOn ℝ (Set.Ici 0) (piecewiseLinearSeq a) := by
  rw [← tauCeti_isConvexSeq_iff]
  have hdom : ∀ n : ℕ, liftSeq a n ≠ ⊤ ↔ 0 ≤ n := fun n ↦ by simp [liftSeq_ne_top]
  rw [TauCeti.isConvexSeq_iff_convexOn_Ici hdom, Nat.cast_zero]
  have heq : Set.EqOn (TauCeti.linearInterpolate fun n ↦ (liftSeq a n).untop₀)
      (piecewiseLinearSeq a) (Set.Ici (0 : ℝ)) := by
    simpa [liftSeq_untop₀] using eqOn_linearInterpolate_piecewiseLinearSeq a
  exact ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- Discrete convexity of `a` is equivalent to convexity of its epigraph `seqEpigraph a` in `ℝ²`.
-/
theorem isConvexSeq_iff_convex_seqEpigraph {a : ℕ → ℝ} :
    IsConvexSeq a ↔ Convex ℝ (seqEpigraph a) := by
  rw [isConvexSeq_iff_convexOn_piecewiseLinearSeq, seqEpigraph_def]
  exact ⟨fun h ↦ h.convex_epigraph,
    fun h ↦ convexOn_of_convex_epigraph (s := Set.Ici (0 : ℝ)) h⟩

/-! ### Asymptotic slope growth and existence of real convex minorants -/

private theorem slopeLiminf_eq_linearGrowthInf (a : ℕ → ℝ) :
    slopeLiminf a = LinearGrowth.linearGrowthInf (fun p : ℕ ↦ (liftSeq a p).toEReal) := by
  rw [slopeLiminf_def]
  refine Filter.liminf_congr ?_
  filter_upwards [eventually_ge_atTop 1] with p _
  simp [liftSeq, WithTop.toEReal_coe, EReal.coe_div]

/-- Superlinear growth `lim_{p → +∞} a_p / p = +∞` implies `liminf_{p → +∞} a_p > -∞`. -/
theorem bot_lt_liminf_of_tendsto_div_atTop {a : ℕ → ℝ}
    (h : Tendsto (fun p : ℕ ↦ a p / (p : ℝ)) atTop atTop) :
    ⊥ < liminf (fun p : ℕ ↦ (a p : EReal)) atTop := by
  have hev : ∀ᶠ p : ℕ in atTop, (1 : EReal) ≤ (a p : EReal) := by
    filter_upwards [h.eventually_ge_atTop 1, eventually_ge_atTop 1] with p hp hp1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
    have hp_ge : 1 * (p : ℝ) ≤ a p := (le_div_iff₀ hp_pos).mp hp
    have hp1' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  exact lt_of_lt_of_le (EReal.bot_lt_coe 1) (Filter.le_liminf_of_le (by isBoundedDefault) hev)

/-- Lower boundedness `liminf_{p → +∞} a_p > -∞` implies `liminf_{p → +∞} a_p / p > -∞`. -/
theorem bot_lt_slopeLiminf_of_bot_lt_liminf {a : ℕ → ℝ}
    (h : ⊥ < liminf (fun p : ℕ ↦ (a p : EReal)) atTop) :
    ⊥ < slopeLiminf a := by
  obtain ⟨c, _, hc⟩ := EReal.exists_between_coe_real h
  let m : ℝ := min c 0
  have hev : ∀ᶠ p : ℕ in atTop, (m : EReal) ≤ ((a p / (p : ℝ) : ℝ) : EReal) := by
    filter_upwards [Filter.eventually_lt_of_lt_liminf hc, eventually_ge_atTop 1] with p hap hp1
    have hap' : c < a p := EReal.coe_lt_coe_iff.mp hap
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
    have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
    rw [EReal.coe_le_coe_iff]
    by_cases hpos : 0 < a p
    · exact le_trans (min_le_right c 0) (div_nonneg hpos.le hp_pos.le)
    · push Not at hpos
      have hm : m ≤ a p := le_trans (min_le_left c 0) hap'.le
      have hdiv : a p ≤ a p / (p : ℝ) := by rw [le_div_iff₀ hp_pos]; nlinarith
      exact le_trans hm hdiv
  rw [slopeLiminf_def]
  exact lt_of_lt_of_le (EReal.bot_lt_coe m) (Filter.le_liminf_of_le (by isBoundedDefault) hev)

private theorem isAdmissible_liftSeq_iff {a : ℕ → ℝ} :
    TauCeti.IsAdmissible (liftSeq a) ↔ slopeLiminf a ≠ ⊥ := by
  rw [TauCeti.isAdmissible_iff_bot_lt_linearGrowthInf, ← slopeLiminf_eq_linearGrowthInf,
    bot_lt_iff_ne_bot]

/-- A sequence `a : ℕ → ℝ` admits a real-valued convex minorant if and only if
`slopeLiminf a ≠ ⊥`. -/
theorem exists_convexSeq_le_iff {a : ℕ → ℝ} :
    (∃ b : ℕ → ℝ, IsConvexSeq b ∧ ∀ p : ℕ, b p ≤ a p) ↔ slopeLiminf a ≠ ⊥ := by
  rw [← isAdmissible_liftSeq_iff, ← TauCeti.exists_convexSeq_le_iff]
  constructor
  · rintro ⟨b, hb, hba⟩
    exact ⟨liftSeq b, tauCeti_isConvexSeq_iff.mpr hb, fun p ↦ WithTop.coe_le_coe.mpr (hba p)⟩
  · rintro ⟨h, hh, hha⟩
    have hfin : ∀ p : ℕ, h p ≠ ⊤ := fun p ↦ ne_top_of_le_ne_top (liftSeq_ne_top a p) (hha p)
    have heq : h = liftSeq (fun p ↦ (h p).untop₀) := by
      ext p; exact (WithTop.coe_untop₀_of_ne_top (hfin p)).symm
    refine ⟨fun p ↦ (h p).untop₀, tauCeti_isConvexSeq_iff.mp (heq ▸ hh), fun p ↦ ?_⟩
    have hp := hha p; rw [heq] at hp; exact WithTop.coe_le_coe.mp hp

/-- At every index `p`, the set of values at `p` of convex minorants of `a` is bounded above. -/
theorem bddAbove_convexMinorantSet (a : ℕ → ℝ) (p : ℕ) :
    BddAbove {x : ℝ | ∃ b : ℕ → ℝ, IsConvexSeq b ∧ (∀ q : ℕ, b q ≤ a q) ∧ b p = x} := by
  refine ⟨a p, ?_⟩
  rintro x ⟨b, _, hba, rfl⟩
  exact hba p

/-- Whenever `slopeLiminf a ≠ ⊥`, the set of values at `p` of convex minorants of `a` is nonempty.
-/
theorem nonempty_convexMinorantSet {a : ℕ → ℝ} (h : slopeLiminf a ≠ ⊥) (p : ℕ) :
    {x : ℝ | ∃ b : ℕ → ℝ, IsConvexSeq b ∧ (∀ q : ℕ, b q ≤ a q) ∧ b p = x}.Nonempty := by
  obtain ⟨b, hb, hba⟩ := exists_convexSeq_le_iff.mpr h
  exact ⟨b p, b, hb, hba, rfl⟩

private theorem lowerConvexEnvelope_liftSeq_eq {a : ℕ → ℝ} (h : slopeLiminf a ≠ ⊥) :
    TauCeti.lowerConvexEnvelope (liftSeq a) = liftSeq (convexMinorant a) := by
  have ha : TauCeti.IsAdmissible (liftSeq a) := isAdmissible_liftSeq_iff.mpr h
  have hle : TauCeti.lowerConvexEnvelope (liftSeq a) ≤ liftSeq a :=
    TauCeti.lowerConvexEnvelope_le ha
  have hfin : ∀ q : ℕ, TauCeti.lowerConvexEnvelope (liftSeq a) q ≠ ⊤ :=
    fun q ↦ ne_top_of_le_ne_top (liftSeq_ne_top a q) (hle q)
  let b₀ : ℕ → ℝ := fun q ↦ (TauCeti.lowerConvexEnvelope (liftSeq a) q).untop₀
  have hb₀_eq : TauCeti.lowerConvexEnvelope (liftSeq a) = liftSeq b₀ := by
    ext q; exact (WithTop.coe_untop₀_of_ne_top (hfin q)).symm
  have hb₀_conv : IsConvexSeq b₀ :=
    tauCeti_isConvexSeq_iff.mp (hb₀_eq ▸ TauCeti.isConvexSeq_lowerConvexEnvelope (liftSeq a))
  have hb₀_le : ∀ q : ℕ, b₀ q ≤ a q := fun q ↦ by
    have hq := hle q; rw [hb₀_eq] at hq; exact WithTop.coe_le_coe.mp hq
  rw [hb₀_eq]
  ext p
  simp only [liftSeq, WithTop.coe_inj, convexMinorant_apply]
  refine (IsGreatest.csSup_eq ?_).symm
  refine ⟨⟨b₀, hb₀_conv, hb₀_le, rfl⟩, ?_⟩
  rintro x ⟨b, hb, hba, rfl⟩
  have hble := TauCeti.le_lowerConvexEnvelope (a := liftSeq a) (tauCeti_isConvexSeq_iff.mpr hb)
    (fun q ↦ WithTop.coe_le_coe.mpr (hba q))
  rw [hb₀_eq] at hble
  exact WithTop.coe_le_coe.mp (hble p)

/-- Whenever `slopeLiminf a ≠ ⊥`, the convex minorant `convexMinorant a` is a convex sequence. -/
theorem isConvexSeq_convexMinorant {a : ℕ → ℝ} (h : slopeLiminf a ≠ ⊥) :
    IsConvexSeq (convexMinorant a) := by
  rw [← tauCeti_isConvexSeq_iff, ← lowerConvexEnvelope_liftSeq_eq h]
  exact TauCeti.isConvexSeq_lowerConvexEnvelope (liftSeq a)

/-- Whenever `slopeLiminf a ≠ ⊥`, `convexMinorant a` lies pointwise below `a`. -/
theorem convexMinorant_le {a : ℕ → ℝ} (h : slopeLiminf a ≠ ⊥) (p : ℕ) :
    convexMinorant a p ≤ a p := by
  have hle := TauCeti.lowerConvexEnvelope_le (isAdmissible_liftSeq_iff.mpr h) p
  rw [lowerConvexEnvelope_liftSeq_eq h] at hle
  exact WithTop.coe_le_coe.mp hle

/-- Every convex sequence `b ≤ a` lies pointwise below `convexMinorant a`. -/
theorem le_convexMinorant {a b : ℕ → ℝ} (hb : IsConvexSeq b) (hba : ∀ q : ℕ, b q ≤ a q) (p : ℕ) :
    b p ≤ convexMinorant a p := by
  have h : slopeLiminf a ≠ ⊥ := exists_convexSeq_le_iff.mp ⟨b, hb, hba⟩
  have hle := TauCeti.le_lowerConvexEnvelope (a := liftSeq a) (tauCeti_isConvexSeq_iff.mpr hb)
    (fun q ↦ WithTop.coe_le_coe.mpr (hba q)) p
  rw [lowerConvexEnvelope_liftSeq_eq h] at hle
  exact WithTop.coe_le_coe.mp hle

/-- A sequence coincides with its convex minorant if and only if it is convex. -/
theorem convexMinorant_eq_self_iff {a : ℕ → ℝ} :
    convexMinorant a = a ↔ IsConvexSeq a := by
  constructor
  · intro heq
    by_cases h : slopeLiminf a = ⊥
    · have hempty : ∀ p : ℕ,
          {x : ℝ | ∃ b : ℕ → ℝ, IsConvexSeq b ∧ (∀ q : ℕ, b q ≤ a q) ∧ b p = x} = ∅ := by
        intro p; ext x
        simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨b, hb, hba, _⟩
        exact (exists_convexSeq_le_iff.mp ⟨b, hb, hba⟩) h
      have ha0 : a = 0 := by
        ext p; rw [← heq, convexMinorant_apply, hempty p, Real.sSup_empty, Pi.zero_apply]
      rw [ha0, isConvexSeq_iff]; intro _ _; simp
    · exact heq ▸ isConvexSeq_convexMinorant h
  · intro ha
    have h : slopeLiminf a ≠ ⊥ := exists_convexSeq_le_iff.mp ⟨a, ha, fun _ ↦ le_rfl⟩
    ext p
    exact le_antisymm (convexMinorant_le h p) (le_convexMinorant ha (fun _ ↦ le_rfl) p)

/-- Taking the convex minorant preserves the lower asymptotic slope whenever `slopeLiminf a ≠ ⊥`.
-/
theorem slopeLiminf_convexMinorant {a : ℕ → ℝ} (h : slopeLiminf a ≠ ⊥) :
    slopeLiminf (convexMinorant a) = slopeLiminf a := by
  have henv := TauCeti.isLowerConvexEnvelope_lowerConvexEnvelope (isAdmissible_liftSeq_iff.mpr h)
  rw [lowerConvexEnvelope_liftSeq_eq h] at henv
  rw [slopeLiminf_eq_linearGrowthInf, slopeLiminf_eq_linearGrowthInf]
  exact henv.linearGrowthInf_eq

/-! ### Trace function and Legendre–Fenchel sequence duality -/

private theorem traceFun_coe_eq_neg_supportingValue (a : ℕ → ℝ) (k : ℝ) :
    traceFun a (k : EReal) = -TauCeti.supportingValue (liftSeq a) k := by
  have hterm : ∀ p : ℕ,
      (p : EReal) * (k : EReal) - (a p : EReal) =
        -((liftSeq a p).toEReal - ((k * (p : ℝ) : ℝ) : EReal)) := fun p ↦ by
    simp only [liftSeq, WithTop.toEReal_coe]
    rw [← EReal.coe_natCast, ← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_neg]
    congr 1; ring
  rw [traceFun_apply, TauCeti.supportingValue_def]
  refine le_antisymm (iSup_le fun p ↦ ?_) ?_
  · rw [hterm p, EReal.neg_le_neg_iff]
    exact iInf_le (fun n : ℕ ↦ (liftSeq a n).toEReal - ((k * (n : ℝ) : ℝ) : EReal)) p
  · rw [EReal.neg_le]
    refine le_iInf fun p ↦ ?_
    rw [EReal.neg_le]
    exact (hterm p).symm.trans_le
      (le_iSup (fun n : ℕ ↦ (n : EReal) * (k : EReal) - (a n : EReal)) p)

/-- At `-∞`, the trace function evaluates to `-a 0`. -/
theorem traceFun_bot (a : ℕ → ℝ) : traceFun a ⊥ = ((-a 0 : ℝ) : EReal) := by
  rw [traceFun_apply]
  refine le_antisymm (iSup_le fun p ↦ ?_) ?_
  · cases p with
    | zero => simp [EReal.coe_neg]
    | succ n =>
      have hpos : (0 : EReal) < ((n + 1 : ℕ) : EReal) := by exact_mod_cast Nat.succ_pos n
      rw [EReal.mul_bot_of_pos hpos]; exact bot_le
  · refine le_trans ?_ (le_iSup (fun p : ℕ ↦ (p : EReal) * ⊥ - (a p : EReal)) 0)
    simp [EReal.coe_neg]

/-- At every real slope `k`, the trace function is bounded below by `-a 0`. -/
theorem neg_zero_term_le_traceFun (a : ℕ → ℝ) (k : ℝ) :
    ((-a 0 : ℝ) : EReal) ≤ traceFun a (k : EReal) := by
  rw [traceFun_apply]
  refine le_trans ?_ (le_iSup (fun p : ℕ ↦ (p : EReal) * (k : EReal) - (a p : EReal)) 0)
  simp [EReal.coe_neg]

/-- For every real slope strictly above `slopeLiminf a`, the trace function equals `+∞`. -/
theorem traceFun_eq_top_of_slopeLiminf_lt {a : ℕ → ℝ} {k : ℝ}
    (hk : slopeLiminf a < (k : EReal)) :
    traceFun a (k : EReal) = ⊤ := by
  rw [traceFun_coe_eq_neg_supportingValue, EReal.neg_eq_top_iff]
  by_contra hne
  obtain ⟨c, hc⟩ := TauCeti.supportingValue_ne_bot_iff.mp hne
  have hle := TauCeti.le_linearGrowthInf_of_affine_le hc
  rw [← slopeLiminf_eq_linearGrowthInf] at hle
  exact (not_le_of_gt hk) hle

/-- When `slopeLiminf a = ⊥`, the trace function equals `+∞` at every real slope. -/
theorem traceFun_eq_top_of_slopeLiminf_eq_bot {a : ℕ → ℝ} (h : slopeLiminf a = ⊥) (k : ℝ) :
    traceFun a (k : EReal) = ⊤ :=
  traceFun_eq_top_of_slopeLiminf_lt (h ▸ EReal.bot_lt_coe k)

/-- When `slopeLiminf a = ⊥`, the extended convex minorant recovers `a 0` at index `0`. -/
theorem extendedConvexMinorant_zero_of_slopeLiminf_eq_bot {a : ℕ → ℝ}
    (h : slopeLiminf a = ⊥) :
    extendedConvexMinorant a 0 = (a 0 : EReal) := by
  rw [extendedConvexMinorant_apply]
  let f : {x : EReal // x = ⊥ ∨ (x ≠ ⊤ ∧ x < slopeLiminf a)} → EReal :=
    fun k ↦ ((0 : ℕ) : EReal) * (k : EReal) - traceFun a (k : EReal)
  refine le_antisymm (iSup_le fun ⟨x, hx⟩ ↦ ?_) ?_
  · rcases hx with rfl | ⟨_, hlt⟩
    · dsimp only; rw [Nat.cast_zero, zero_mul, traceFun_bot, zero_sub, ← EReal.coe_neg, neg_neg]
    · rw [h] at hlt; exact (not_lt_bot hlt).elim
  · refine le_trans ?_ (le_iSup f ⟨⊥, Or.inl rfl⟩)
    dsimp only [f]; rw [Nat.cast_zero, zero_mul, traceFun_bot, zero_sub, ← EReal.coe_neg, neg_neg]

/-- When `slopeLiminf a = ⊥`, the extended convex minorant collapses to `-∞` at every index
`p ≥ 1`. -/
theorem extendedConvexMinorant_of_slopeLiminf_eq_bot {a : ℕ → ℝ} (h : slopeLiminf a = ⊥)
    {p : ℕ} (hp : 1 ≤ p) :
    extendedConvexMinorant a p = ⊥ := by
  rw [extendedConvexMinorant_apply, iSup_eq_bot]
  rintro ⟨x, rfl | ⟨_, hlt⟩⟩
  · have hpos : (0 : EReal) < (p : EReal) := by exact_mod_cast hp
    rw [EReal.mul_bot_of_pos hpos, traceFun_bot, EReal.bot_sub]
  · rw [h] at hlt; exact (not_lt_bot hlt).elim

private theorem exists_nat_cutoff_of_lt_slopeLiminf {a : ℕ → ℝ} {k₀ : ℝ}
    (hk₀ : (k₀ : EReal) < slopeLiminf a) :
    ∃ N : ℕ, ∀ ⦃k : ℝ⦄, k ≤ k₀ → ∀ ⦃p : ℕ⦄, N < p → (p : ℝ) * k - a p < -a 0 := by
  obtain ⟨k', hk₀', hk'⟩ := EReal.exists_between_coe_real hk₀
  have hklt : k₀ < k' := EReal.coe_lt_coe_iff.mp hk₀'
  rw [slopeLiminf_eq_linearGrowthInf] at hk'
  obtain ⟨c', hc'⟩ := TauCeti.exists_affine_le_of_lt_linearGrowthInf hk'
  obtain ⟨N, hN⟩ := exists_nat_gt ((a 0 - c') / (k' - k₀))
  refine ⟨N, fun k hk p hp ↦ ?_⟩
  have ha_p : c' + k' * (p : ℝ) ≤ a p := WithTop.coe_le_coe.mp (hc' p)
  have hpN : (a 0 - c') / (k' - k₀) < (p : ℝ) := lt_trans hN (by exact_mod_cast hp)
  have hmul : a 0 - c' < (p : ℝ) * (k' - k₀) := (div_lt_iff₀ (sub_pos.mpr hklt)).mp hpN
  have hpk : (p : ℝ) * k ≤ (p : ℝ) * k₀ := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg p)
  linarith

/-- For every `k < slopeLiminf a`, there exists an index `p : ℕ` attaining the infimum of
`q ↦ a q - q * k` (equivalently, the supremum of `q ↦ q * k - a q`). -/
theorem exists_nat_attains_traceFun {a : ℕ → ℝ} {k : ℝ} (hk : (k : EReal) < slopeLiminf a) :
    ∃ p : ℕ, ∀ q : ℕ, a p - (p : ℝ) * k ≤ a q - (q : ℝ) * k := by
  obtain ⟨N, hN⟩ := exists_nat_cutoff_of_lt_slopeLiminf hk
  obtain ⟨p, _, hp_min⟩ :=
    (Finset.Iic N).exists_min_image (fun q : ℕ ↦ a q - (q : ℝ) * k) Finset.nonempty_Iic
  refine ⟨p, fun q ↦ ?_⟩
  by_cases hq : q ≤ N
  · exact hp_min q (Finset.mem_Iic.mpr hq)
  · push Not at hq
    have hp0 : a p - (p : ℝ) * k ≤ a 0 := by
      simpa using hp_min 0 (Finset.mem_Iic.mpr (Nat.zero_le N))
    linarith [hN le_rfl hq]

/-- For every `k < slopeLiminf a`, the trace function is strictly less than `+∞`. -/
theorem traceFun_lt_top_of_lt_slopeLiminf {a : ℕ → ℝ} {k : ℝ}
    (hk : (k : EReal) < slopeLiminf a) :
    traceFun a (k : EReal) < ⊤ := by
  obtain ⟨p, hp⟩ := exists_nat_attains_traceFun hk
  refine lt_of_le_of_lt ?_ (EReal.coe_lt_top ((p : ℝ) * k - a p))
  rw [traceFun_apply]
  refine iSup_le fun q ↦ ?_
  rw [← EReal.coe_natCast, ← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  linarith [hp q]

private theorem traceFun_coe_eq_coe_toReal {a : ℕ → ℝ} {k : ℝ}
    (hk : (k : EReal) < slopeLiminf a) :
    traceFun a (k : EReal) = (((traceFun a (k : EReal)).toReal : ℝ) : EReal) :=
  (EReal.coe_toReal (traceFun_lt_top_of_lt_slopeLiminf hk).ne
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (neg_zero_term_le_traceFun a k))).symm

private theorem supportingValue_eq_neg_traceFun_toReal {a : ℕ → ℝ} {k : ℝ}
    (hk : (k : EReal) < slopeLiminf a) :
    TauCeti.supportingValue (liftSeq a) k = ((-(traceFun a (k : EReal)).toReal : ℝ) : EReal) := by
  have hneg := congrArg Neg.neg (traceFun_coe_eq_neg_supportingValue a k)
  rw [neg_neg, traceFun_coe_eq_coe_toReal hk, ← EReal.coe_neg] at hneg
  exact hneg.symm

/-- For every `k < slopeLiminf a`, `traceFun a k` is attained at some natural index `p`. -/
theorem exists_nat_traceFun_eq {a : ℕ → ℝ} {k : ℝ} (hk : (k : EReal) < slopeLiminf a) :
    ∃ p : ℕ, (traceFun a (k : EReal)).toReal = (p : ℝ) * k - a p ∧
      traceFun a (k : EReal) = (((p : ℝ) * k - a p : ℝ) : EReal) := by
  obtain ⟨p, hp⟩ := exists_nat_attains_traceFun hk
  have heq : traceFun a (k : EReal) = (((p : ℝ) * k - a p : ℝ) : EReal) := by
    rw [traceFun_apply]
    refine le_antisymm (iSup_le fun q ↦ ?_) ?_
    · rw [← EReal.coe_natCast, ← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith [hp q]
    · refine le_trans ?_ (le_iSup (fun q : ℕ ↦ (q : EReal) * (k : EReal) - (a q : EReal)) p)
      rw [← EReal.coe_natCast, ← EReal.coe_mul, ← EReal.coe_sub]
  exact ⟨p, by rw [heq, EReal.toReal_coe], heq⟩

/-- For every `k < slopeLiminf a`, `(traceFun a k).toReal` equals `sup_{p ∈ ℕ} (p k - a_p)`. -/
theorem traceFun_toReal_eq_ciSup {a : ℕ → ℝ} {k : ℝ} (hk : (k : EReal) < slopeLiminf a) :
    (traceFun a (k : EReal)).toReal = ⨆ p : ℕ, ((p : ℝ) * k - a p) := by
  obtain ⟨q, hq_toReal, hq_eq⟩ := exists_nat_traceFun_eq hk
  rw [hq_toReal]
  refine (IsGreatest.csSup_eq ?_).symm
  refine ⟨⟨q, rfl⟩, ?_⟩
  rintro _ ⟨r, rfl⟩
  have hle : (((r : ℝ) * k - a r : ℝ) : EReal) ≤ traceFun a (k : EReal) := by
    rw [traceFun_apply, EReal.coe_sub, EReal.coe_mul, EReal.coe_natCast]
    exact le_iSup (fun n : ℕ ↦ (n : EReal) * (k : EReal) - (a n : EReal)) r
  rw [hq_eq, EReal.coe_le_coe_iff] at hle
  exact hle

/-- For every `k < slopeLiminf a`, `(traceFun a k).toReal` equals `-inf_{p ∈ ℕ} (a_p - p k)`. -/
theorem traceFun_toReal_eq_neg_ciInf {a : ℕ → ℝ} {k : ℝ} (hk : (k : EReal) < slopeLiminf a) :
    (traceFun a (k : EReal)).toReal = -(⨅ p : ℕ, (a p - (p : ℝ) * k)) := by
  obtain ⟨p, hp⟩ := exists_nat_attains_traceFun hk
  have hinf : (⨅ q : ℕ, (a q - (q : ℝ) * k)) = a p - (p : ℝ) * k :=
    IsLeast.csInf_eq ⟨⟨p, rfl⟩, by rintro _ ⟨q, rfl⟩; exact hp q⟩
  have hsup : (⨆ q : ℕ, ((q : ℝ) * k - a q)) = (p : ℝ) * k - a p :=
    IsGreatest.csSup_eq ⟨⟨p, rfl⟩, by rintro _ ⟨q, rfl⟩; linarith [hp q]⟩
  rw [hinf, traceFun_toReal_eq_ciSup hk, hsup]
  ring

/-- For `k < slopeLiminf a` and every `p : ℕ`, `(p : ℝ) * k - a p ≤ (traceFun a k).toReal`. -/
theorem mul_sub_le_traceFun_toReal {a : ℕ → ℝ} {k : ℝ} (hk : (k : EReal) < slopeLiminf a)
    (p : ℕ) :
    (p : ℝ) * k - a p ≤ (traceFun a (k : EReal)).toReal := by
  obtain ⟨_, hq_toReal, hq_eq⟩ := exists_nat_traceFun_eq hk
  have hle : (((p : ℝ) * k - a p : ℝ) : EReal) ≤ traceFun a (k : EReal) := by
    rw [traceFun_apply, EReal.coe_sub, EReal.coe_mul, EReal.coe_natCast]
    exact le_iSup (fun n : ℕ ↦ (n : EReal) * (k : EReal) - (a n : EReal)) p
  rw [hq_eq, EReal.coe_le_coe_iff] at hle
  linarith

private theorem mul_sub_traceFun_le_convexMinorant {a : ℕ → ℝ} {k : ℝ}
    (hk : (k : EReal) < slopeLiminf a) (p : ℕ) :
    (p : ℝ) * k - (traceFun a (k : EReal)).toReal ≤ convexMinorant a p := by
  have hb_conv := isConvexSeq_affine_real k (-(traceFun a (k : EReal)).toReal)
  have hb_le : ∀ q : ℕ, (q : ℝ) * k + -(traceFun a (k : EReal)).toReal ≤ a q := fun q ↦ by
    linarith [mul_sub_le_traceFun_toReal hk q]
  linarith [le_convexMinorant hb_conv hb_le p]

/-- On `{k : ℝ | (k : EReal) < slopeLiminf a}`, `(traceFun a k).toReal` is monotone. -/
theorem monotoneOn_traceFun_toReal (a : ℕ → ℝ) :
    MonotoneOn (fun k : ℝ ↦ (traceFun a (k : EReal)).toReal)
      {k : ℝ | (k : EReal) < slopeLiminf a} := by
  intro k₁ hk₁ k₂ hk₂ hk
  obtain ⟨p, hp, _⟩ := exists_nat_traceFun_eq hk₁
  dsimp only; rw [hp]
  have hp_le : (p : ℝ) * k₁ ≤ (p : ℝ) * k₂ := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg p)
  exact le_trans (by linarith) (mul_sub_le_traceFun_toReal hk₂ p)

/-- On `{k : ℝ | (k : EReal) < slopeLiminf a}`, `(traceFun a k).toReal` is convex. -/
theorem convexOn_traceFun_toReal (a : ℕ → ℝ) :
    ConvexOn ℝ {k : ℝ | (k : EReal) < slopeLiminf a}
      (fun k : ℝ ↦ (traceFun a (k : EReal)).toReal) := by
  have hmem : ∀ {x y u v : ℝ}, (x : EReal) < slopeLiminf a → (y : EReal) < slopeLiminf a →
      0 ≤ u → 0 ≤ v → u + v = 1 → ((u * x + v * y : ℝ) : EReal) < slopeLiminf a := by
    intro x y u v hx hy hu hv huv
    rcases le_total x y with hxy | hyx
    · have hle : u * x + v * y ≤ y := by
        have : (u + v) * y = y := by rw [huv, one_mul]
        linarith [mul_le_mul_of_nonneg_left hxy hu]
      exact lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hle) hy
    · have hle : u * x + v * y ≤ x := by
        have : (u + v) * x = x := by rw [huv, one_mul]
        linarith [mul_le_mul_of_nonneg_left hyx hv]
      exact lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hle) hx
  refine ⟨fun x hx y hy u v hu hv huv ↦ ?_, fun x hx y hy u v hu hv huv ↦ ?_⟩
  · simpa only [Set.mem_ofPred_eq, smul_eq_mul] using hmem hx hy hu hv huv
  · simp only [smul_eq_mul]
    obtain ⟨p, hp, _⟩ := exists_nat_traceFun_eq (hmem hx hy hu hv huv)
    have hid : (p : ℝ) * (u * x + v * y) - a p =
        u * ((p : ℝ) * x - a p) + v * ((p : ℝ) * y - a p) := by
      have : a p = (u + v) * a p := by rw [huv, one_mul]
      linarith
    rw [hp, hid]
    exact add_le_add (mul_le_mul_of_nonneg_left (mul_sub_le_traceFun_toReal hx p) hu)
      (mul_le_mul_of_nonneg_left (mul_sub_le_traceFun_toReal hy p) hv)

/-- On `{k : ℝ | (k : EReal) < slopeLiminf a}`, `(traceFun a k).toReal` is continuous. -/
theorem continuousOn_traceFun_toReal (a : ℕ → ℝ) :
    ContinuousOn (fun k : ℝ ↦ (traceFun a (k : EReal)).toReal)
      {k : ℝ | (k : EReal) < slopeLiminf a} := by
  intro k₁ hk₁
  obtain ⟨k₀, hk₁₀, hk₀⟩ := EReal.exists_between_coe_real hk₁
  have hlt : k₁ < k₀ := EReal.coe_lt_coe_iff.mp hk₁₀
  obtain ⟨N, hN⟩ := exists_nat_cutoff_of_lt_slopeLiminf hk₀
  let F : ℝ → ℝ := fun k ↦ (Finset.Iic N).sup' Finset.nonempty_Iic (fun p : ℕ ↦ (p : ℝ) * k - a p)
  have hF_cont : Continuous F :=
    Continuous.finset_sup'_apply Finset.nonempty_Iic fun p _ ↦ by fun_prop
  have heq_of_le : ∀ {k : ℝ}, k ≤ k₀ → (k : EReal) < slopeLiminf a →
      (traceFun a (k : EReal)).toReal = F k := by
    intro k hk hk_sl
    obtain ⟨p, hp, _⟩ := exists_nat_traceFun_eq hk_sl
    refine le_antisymm ?_
      (Finset.sup'_le Finset.nonempty_Iic _ fun q _ ↦ mul_sub_le_traceFun_toReal hk_sl q)
    rw [hp]
    by_cases hpN : p ≤ N
    · exact Finset.le_sup' (fun q : ℕ ↦ (q : ℝ) * k - a q) (Finset.mem_Iic.mpr hpN)
    · push Not at hpN
      have h0 : -a 0 ≤ F k := by
        simpa using Finset.le_sup' (fun q : ℕ ↦ (q : ℝ) * k - a q)
          (Finset.mem_Iic.mpr (Nat.zero_le N))
      linarith [hN hk hpN]
  refine hF_cont.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ (heq_of_le hlt.le hk₁)
  refine nhdsWithin_le_nhds ?_
  filter_upwards [gt_mem_nhds hlt] with k hk
  exact heq_of_le hk.le (lt_trans (EReal.coe_lt_coe_iff.mpr hk) hk₀)

/-- Whenever `slopeLiminf a ≠ ⊥`, `(traceFun a k).toReal` equals `-a 0` for all sufficiently
negative `k`. -/
theorem eventually_traceFun_toReal_eq_atBot {a : ℕ → ℝ} (h : slopeLiminf a ≠ ⊥) :
    ∀ᶠ k : ℝ in atBot, (traceFun a (k : EReal)).toReal = -a 0 := by
  obtain ⟨k₀, _, hk₀⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.mpr h)
  obtain ⟨N, hN⟩ := exists_nat_cutoff_of_lt_slopeLiminf hk₀
  let B : ℝ := (Finset.Iic N).inf' Finset.nonempty_Iic (fun q : ℕ ↦ a q - a 0)
  filter_upwards [eventually_le_atBot (min k₀ (min 0 (B - 1)))] with k hk
  have hk_k₀ : k ≤ k₀ := le_trans hk (min_le_left _ _)
  have hk_0 : k ≤ 0 := le_trans hk (le_trans (min_le_right _ _) (min_le_left _ _))
  have hk_B : k ≤ B - 1 := le_trans hk (le_trans (min_le_right _ _) (min_le_right _ _))
  have hk_sl : (k : EReal) < slopeLiminf a := lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hk_k₀) hk₀
  refine le_antisymm ?_ (by simpa using mul_sub_le_traceFun_toReal hk_sl 0)
  obtain ⟨p, hp, _⟩ := exists_nat_traceFun_eq hk_sl
  rw [hp]
  by_cases hp0 : p = 0
  · subst hp0; simp
  · by_cases hpN : p ≤ N
    · have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp0
      have hBp : B ≤ a p - a 0 :=
        Finset.inf'_le (fun q : ℕ ↦ a q - a 0) (Finset.mem_Iic.mpr hpN)
      nlinarith
    · push Not at hpN; exact (hN hk_k₀ hpN).le

/-- Whenever `slopeLiminf a ≠ ⊥`, `(traceFun a k).toReal → -a 0` as `k → -∞`. -/
theorem tendsto_traceFun_toReal_atBot {a : ℕ → ℝ} (h : slopeLiminf a ≠ ⊥) :
    Tendsto (fun k : ℝ ↦ (traceFun a (k : EReal)).toReal) atBot (𝓝 (-a 0)) :=
  tendsto_const_nhds.congr' (Filter.EventuallyEq.symm (eventually_traceFun_toReal_eq_atBot h))

/-- Unified Legendre–Fenchel sequence duality: whenever `slopeLiminf a ≠ ⊥`, the convex minorant
is reconstructed from `traceFun` over `{r : ℝ // (r : EReal) < slopeLiminf a}`. -/
theorem convexMinorant_eq_ciSup_traceFun {a : ℕ → ℝ} (h : slopeLiminf a ≠ ⊥) (p : ℕ) :
    convexMinorant a p =
      ⨆ k : {r : ℝ // (r : EReal) < slopeLiminf a},
        ((p : ℝ) * (k : ℝ) - (traceFun a (k : ℝ)).toReal) := by
  have ha : TauCeti.IsAdmissible (liftSeq a) := isAdmissible_liftSeq_iff.mpr h
  obtain ⟨r₀, _, hr₀⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.mpr h)
  have hne : Nonempty {r : ℝ // (r : EReal) < slopeLiminf a} := ⟨⟨r₀, hr₀⟩⟩
  let K := {r : ℝ // (r : EReal) < slopeLiminf a}
  let g : K → ℝ := fun k ↦ (p : ℝ) * (k : ℝ) - (traceFun a (k : ℝ)).toReal
  have hg_le : ∀ k : K, g k ≤ convexMinorant a p :=
    fun k ↦ mul_sub_traceFun_le_convexMinorant k.2 p
  have hbdd : BddAbove (Set.range g) := ⟨convexMinorant a p, by rintro _ ⟨k, rfl⟩; exact hg_le k⟩
  refine le_antisymm ?_ (ciSup_le hg_le)
  let S : ℝ := ⨆ k : K, g k
  have hsup_ereal := TauCeti.iSup_supportingValue_add_eq_lowerConvexEnvelope ha p
  rw [lowerConvexEnvelope_liftSeq_eq h] at hsup_ereal
  simp only [liftSeq, WithTop.toEReal_coe] at hsup_ereal
  rw [← EReal.coe_le_coe_iff, ← hsup_ereal]
  refine iSup_le fun σ : ℝ ↦ ?_
  rcases lt_trichotomy (σ : EReal) (slopeLiminf a) with hlt | heq | hgt
  · rw [supportingValue_eq_neg_traceFun_toReal hlt, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hgk : -(traceFun a (σ : EReal)).toReal + σ * (p : ℝ) = g ⟨σ, hlt⟩ := by dsimp [g]; ring
    rw [hgk]
    exact le_ciSup hbdd ⟨σ, hlt⟩
  · by_cases hsv_bot : TauCeti.supportingValue (liftSeq a) σ = ⊥
    · rw [hsv_bot, EReal.bot_add]; exact bot_le
    · have hsv_top : TauCeti.supportingValue (liftSeq a) σ ≠ ⊤ :=
        (TauCeti.supportingValue_lt_top_iff.mpr ⟨0, liftSeq_ne_top a 0⟩).ne
      let d : ℝ := (TauCeti.supportingValue (liftSeq a) σ).toReal
      have hd : TauCeti.supportingValue (liftSeq a) σ = (d : EReal) :=
        (EReal.coe_toReal hsv_top hsv_bot).symm
      rw [hd, ← EReal.coe_add, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      let ε : ℝ := δ / ((p : ℝ) + 1)
      have hε : 0 < ε := div_pos hδ (by positivity)
      have hlt' : ((σ - ε : ℝ) : EReal) < slopeLiminf a := by
        rw [← heq, EReal.coe_lt_coe_iff]; linarith
      have hant : (d : EReal) ≤ TauCeti.supportingValue (liftSeq a) (σ - ε) := by
        rw [← hd]; exact TauCeti.supportingValue_antitone (liftSeq a) (by linarith)
      rw [supportingValue_eq_neg_traceFun_toReal hlt', EReal.coe_le_coe_iff] at hant
      have hg_bound : g ⟨σ - ε, hlt'⟩ ≤ S := le_ciSup hbdd ⟨σ - ε, hlt'⟩
      have hεp : ε * (p : ℝ) ≤ δ := by
        dsimp only [ε]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
      dsimp only [g] at hg_bound
      linarith
  · have htr_top := traceFun_eq_top_of_slopeLiminf_lt hgt
    rw [traceFun_coe_eq_neg_supportingValue, EReal.neg_eq_top_iff] at htr_top
    rw [htr_top, EReal.bot_add]; exact bot_le

/-- Whenever `slopeLiminf a ≠ ⊥`, the convex minorant agrees with `a` at index `0`. -/
theorem convexMinorant_zero {a : ℕ → ℝ} (h : slopeLiminf a ≠ ⊥) :
    convexMinorant a 0 = a 0 := by
  refine le_antisymm (convexMinorant_le h 0) ?_
  obtain ⟨k₀, _, hk₀⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.mpr h)
  obtain ⟨k, hk_le, hk_eq⟩ :=
    ((eventually_le_atBot k₀).and (eventually_traceFun_toReal_eq_atBot h)).exists
  have h0 := mul_sub_traceFun_le_convexMinorant
    (lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hk_le) hk₀) 0
  push_cast at h0
  linarith

/-- Whenever `slopeLiminf a ≠ ⊥`, `extendedConvexMinorant a` coincides with the `EReal` coercion
of `convexMinorant a`. -/
theorem extendedConvexMinorant_eq_coe_convexMinorant {a : ℕ → ℝ} (h : slopeLiminf a ≠ ⊥)
    (p : ℕ) :
    extendedConvexMinorant a p = ((convexMinorant a p : ℝ) : EReal) := by
  let K := {r : ℝ // (r : EReal) < slopeLiminf a}
  let g : K → ℝ := fun k ↦ (p : ℝ) * (k : ℝ) - (traceFun a (k : ℝ)).toReal
  obtain ⟨r₀, _, hr₀⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.mpr h)
  have hne : Nonempty K := ⟨⟨r₀, hr₀⟩⟩
  rw [extendedConvexMinorant_apply]
  refine le_antisymm (iSup_le fun ⟨x, hx⟩ ↦ ?_) ?_
  · rcases eq_or_ne x ⊥ with rfl | hbot
    · cases p with
      | zero =>
        dsimp only
        rw [Nat.cast_zero, zero_mul, traceFun_bot, zero_sub, ← EReal.coe_neg, neg_neg,
          convexMinorant_zero h]
      | succ n =>
        have hpos : (0 : EReal) < ((n + 1 : ℕ) : EReal) := by exact_mod_cast Nat.succ_pos n
        rw [EReal.mul_bot_of_pos hpos, EReal.bot_sub]; exact bot_le
    · rcases hx with rfl | ⟨hne_top, hlt⟩
      · exact (hbot rfl).elim
      · lift x to ℝ using ⟨hne_top, hbot⟩
        rw [traceFun_coe_eq_coe_toReal hlt, ← EReal.coe_natCast, ← EReal.coe_mul,
          ← EReal.coe_sub, EReal.coe_le_coe_iff]
        exact mul_sub_traceFun_le_convexMinorant hlt p
  · by_contra hlt_sup
    obtain ⟨r, hr_sup, hr_cm⟩ := EReal.exists_between_coe_real (lt_of_not_ge hlt_sup)
    have hr_lt : r < convexMinorant a p := EReal.coe_lt_coe_iff.mp hr_cm
    rw [convexMinorant_eq_ciSup_traceFun h p] at hr_lt
    obtain ⟨k, hk⟩ := exists_lt_of_lt_ciSup hr_lt
    have hterm : (p : EReal) * ((k : ℝ) : EReal) - traceFun a (k : ℝ) = ((g k : ℝ) : EReal) := by
      rw [traceFun_coe_eq_coe_toReal k.2, ← EReal.coe_natCast, ← EReal.coe_mul, ← EReal.coe_sub]
    have hle_iSup : ((g k : ℝ) : EReal) ≤
        ⨆ j : {x : EReal // x = ⊥ ∨ (x ≠ ⊤ ∧ x < slopeLiminf a)},
          (p : EReal) * (j : EReal) - traceFun a (j : EReal) := by
      rw [← hterm]
      exact le_iSup
        (fun j : {x : EReal // x = ⊥ ∨ (x ≠ ⊤ ∧ x < slopeLiminf a)} ↦
          (p : EReal) * (j : EReal) - traceFun a (j : EReal))
        ⟨(k : ℝ), Or.inr ⟨EReal.coe_ne_top _, k.2⟩⟩
    exact (not_le_of_gt hr_sup) (le_trans (EReal.coe_le_coe_iff.mpr hk.le) hle_iSup)

/-! ### Superlinear regime `lim_{p → +∞} a_p / p = +∞` and supporting-line vertices -/

/-- Strictly increasing enumeration `p_i` of the contact indices `{p : ℕ | a^c_p = a_p}`. -/
noncomputable def contactIndex (a : ℕ → ℝ) (i : ℕ) : ℕ :=
  Nat.nth (fun p ↦ convexMinorant a p = a p) i

theorem contactIndex_def (a : ℕ → ℝ) (i : ℕ) :
    contactIndex a i = Nat.nth (fun p ↦ convexMinorant a p = a p) i := by rfl

/-- Chord slope `(a_{p_{i+1}} - a_{p_i}) / (p_{i+1} - p_i)` connecting consecutive contact points
`S_{p_i}` and `S_{p_{i+1}}`. -/
noncomputable def contactSlope (a : ℕ → ℝ) (i : ℕ) : ℝ :=
  (a (contactIndex a (i + 1)) - a (contactIndex a i)) /
    ((contactIndex a (i + 1) : ℝ) - (contactIndex a i : ℝ))

theorem contactSlope_def (a : ℕ → ℝ) (i : ℕ) :
    contactSlope a i =
      (a (contactIndex a (i + 1)) - a (contactIndex a i)) /
        ((contactIndex a (i + 1) : ℝ) - (contactIndex a i : ℝ)) := by rfl

/-- Vertical-axis intercept `(p_{i+1} a_{p_i} - p_i a_{p_{i+1}}) / (p_{i+1} - p_i)` of the
supporting line connecting `S_{p_i}` and `S_{p_{i+1}}`. -/
noncomputable def contactIntercept (a : ℕ → ℝ) (i : ℕ) : ℝ :=
  ((contactIndex a (i + 1) : ℝ) * a (contactIndex a i) -
      (contactIndex a i : ℝ) * a (contactIndex a (i + 1))) /
    ((contactIndex a (i + 1) : ℝ) - (contactIndex a i : ℝ))

theorem contactIntercept_def (a : ℕ → ℝ) (i : ℕ) :
    contactIntercept a i =
      ((contactIndex a (i + 1) : ℝ) * a (contactIndex a i) -
          (contactIndex a i : ℝ) * a (contactIndex a (i + 1))) /
        ((contactIndex a (i + 1) : ℝ) - (contactIndex a i : ℝ)) := by rfl

/-- Under `lim_{p → +∞} a_p / p = +∞`, the lower asymptotic slope `slopeLiminf a` equals `⊤`. -/
theorem slopeLiminf_eq_top_of_tendsto_div_atTop {a : ℕ → ℝ}
    (ha : Tendsto (fun p : ℕ ↦ a p / (p : ℝ)) atTop atTop) :
    slopeLiminf a = ⊤ := by
  by_contra hne
  obtain ⟨r, hr, _⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr hne)
  have hev : ∀ᶠ p : ℕ in atTop, (r : EReal) ≤ ((a p / (p : ℝ) : ℝ) : EReal) := by
    filter_upwards [ha.eventually_ge_atTop r] with p hp
    exact EReal.coe_le_coe_iff.mpr hp
  rw [slopeLiminf_def] at hr
  exact (not_le_of_gt hr) (Filter.le_liminf_of_le (by isBoundedDefault) hev)

/-- Under `lim_{p → +∞} a_p / p = +∞`, `traceFun a k < ⊤` for every real slope `k`. -/
theorem traceFun_lt_top_of_tendsto_div_atTop {a : ℕ → ℝ}
    (ha : Tendsto (fun p : ℕ ↦ a p / (p : ℝ)) atTop atTop) (k : ℝ) :
    traceFun a (k : EReal) < ⊤ := by
  refine traceFun_lt_top_of_lt_slopeLiminf ?_
  rw [slopeLiminf_eq_top_of_tendsto_div_atTop ha]
  exact EReal.coe_lt_top k

/-- Under `lim_{p → +∞} a_p / p = +∞`, `convexMinorant a p` equals the unrestricted real supremum
`sup_{k ∈ ℝ} (p k - (traceFun a k).toReal)`. -/
theorem convexMinorant_eq_ciSup_real_of_tendsto_div_atTop {a : ℕ → ℝ}
    (ha : Tendsto (fun p : ℕ ↦ a p / (p : ℝ)) atTop atTop) (p : ℕ) :
    convexMinorant a p = ⨆ k : ℝ, ((p : ℝ) * k - (traceFun a (k : EReal)).toReal) := by
  have hsl : slopeLiminf a = ⊤ := slopeLiminf_eq_top_of_tendsto_div_atTop ha
  have hne : slopeLiminf a ≠ ⊥ := by rw [hsl]; simp
  rw [convexMinorant_eq_ciSup_traceFun hne p, iSup, iSup]
  congr 1; ext y
  exact ⟨fun ⟨⟨k, _⟩, hy⟩ ↦ ⟨k, hy⟩, fun ⟨k, hy⟩ ↦ ⟨⟨k, hsl ▸ EReal.coe_lt_top k⟩, hy⟩⟩

/-- Under `lim_{p → +∞} a_p / p = +∞`, the convex minorant also satisfies
`lim_{p → +∞} a^c_p / p = +∞`. -/
theorem tendsto_convexMinorant_div_atTop {a : ℕ → ℝ}
    (ha : Tendsto (fun p : ℕ ↦ a p / (p : ℝ)) atTop atTop) :
    Tendsto (fun p : ℕ ↦ convexMinorant a p / (p : ℝ)) atTop atTop := by
  have hsl : slopeLiminf a = ⊤ := slopeLiminf_eq_top_of_tendsto_div_atTop ha
  have hne : slopeLiminf a ≠ ⊥ := by rw [hsl]; simp
  have hcm : slopeLiminf (convexMinorant a) = ⊤ := by rw [slopeLiminf_convexMinorant hne, hsl]
  rw [Filter.tendsto_atTop_atTop]
  intro b
  have hb : (b : EReal) <
      liminf (fun p : ℕ ↦ ((convexMinorant a p / (p : ℝ) : ℝ) : EReal)) atTop := by
    rw [← slopeLiminf_def, hcm]; exact EReal.coe_lt_top b
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Filter.eventually_lt_of_lt_liminf hb)
  exact ⟨N, fun p hp ↦ (EReal.coe_lt_coe_iff.mp (hN p hp)).le⟩

private theorem convexMinorant_diff_eq_of_lt {a : ℕ → ℝ} (h : slopeLiminf a ≠ ⊥) {n : ℕ}
    (hlt : convexMinorant a (n + 1) < a (n + 1)) :
    convexMinorant a (n + 2) - convexMinorant a (n + 1) =
      convexMinorant a (n + 1) - convexMinorant a n := by
  have henv := TauCeti.isLowerConvexEnvelope_lowerConvexEnvelope (isAdmissible_liftSeq_iff.mpr h)
  rw [lowerConvexEnvelope_liftSeq_eq h] at henv
  have heq := henv.unitSlope_eq_of_lt (WithTop.coe_lt_coe.mpr hlt)
  rw [unitSlope_liftSeq, unitSlope_liftSeq] at heq
  exact heq.symm

private theorem telescoping_const_diff {b : ℕ → ℝ} {l u : ℕ} {s : ℝ} (hl : l ≤ u)
    (hdiff : ∀ m : ℕ, l ≤ m → m < u → b (m + 1) - b m = s) :
    b u = b l + ((u : ℝ) - (l : ℝ)) * s := by
  induction u with
  | zero =>
    have hl0 : l = 0 := Nat.eq_zero_of_le_zero hl
    subst hl0; simp
  | succ k ih =>
    rcases eq_or_lt_of_le hl with rfl | hlt
    · simp
    · have hlk : l ≤ k := Nat.le_of_lt_succ hlt
      have hk_eq := ih hlk (fun m hm1 hm2 ↦ hdiff m hm1 (Nat.lt_succ_of_lt hm2))
      have hstep := hdiff k hlk (Nat.lt_succ_self k)
      push_cast; linarith

private theorem not_tendsto_div_atTop_of_affine_upper {b : ℕ → ℝ} {c m : ℝ} {N : ℕ}
    (hb : ∀ u : ℕ, N ≤ u → b u ≤ c + (u : ℝ) * m) :
    ¬ Tendsto (fun p : ℕ ↦ b p / (p : ℝ)) atTop atTop := by
  intro ht
  let B : ℝ := |m| + |c| + 1
  obtain ⟨K, hK⟩ := eventually_atTop.mp (ht.eventually_ge_atTop B)
  let u : ℕ := max K (N + 1)
  have hu1 : (1 : ℝ) ≤ (u : ℝ) := by
    have : 1 ≤ u := le_trans (Nat.succ_pos N) (le_max_right K (N + 1))
    exact_mod_cast this
  have hu_pos : (0 : ℝ) < (u : ℝ) := lt_of_lt_of_le zero_lt_one hu1
  have hge : B * (u : ℝ) ≤ b u := (le_div_iff₀ hu_pos).mp (hK u (le_max_left K (N + 1)))
  have hbu := hb u (le_trans (Nat.le_succ N) (le_max_right K (N + 1)))
  have hlec : c ≤ |c| * (u : ℝ) := by
    calc
      c ≤ |c| * 1 := by rw [mul_one]; exact le_abs_self c
      _ ≤ |c| * (u : ℝ) := mul_le_mul_of_nonneg_left hu1 (abs_nonneg c)
  have hlem : (u : ℝ) * m ≤ (u : ℝ) * |m| := mul_le_mul_of_nonneg_left (le_abs_self m) hu_pos.le
  dsimp only [B] at hge
  linarith

/-- Whenever `slopeLiminf a ≠ ⊥`, `0` belongs to the contact set `{p : ℕ | a^c_p = a_p}`. -/
theorem zero_mem_convexMinorant_eq {a : ℕ → ℝ} (h : slopeLiminf a ≠ ⊥) :
    0 ∈ {p : ℕ | convexMinorant a p = a p} :=
  convexMinorant_zero h

/-- Under `lim_{p → +∞} a_p / p = +∞`, the contact set `{p : ℕ | a^c_p = a_p}` is infinite. -/
theorem infinite_convexMinorant_eq {a : ℕ → ℝ}
    (ha : Tendsto (fun p : ℕ ↦ a p / (p : ℝ)) atTop atTop) :
    {p : ℕ | convexMinorant a p = a p}.Infinite := by
  have hsl : slopeLiminf a = ⊤ := slopeLiminf_eq_top_of_tendsto_div_atTop ha
  have hne : slopeLiminf a ≠ ⊥ := by rw [hsl]; simp
  rw [Set.infinite_iff_exists_gt]
  intro N
  by_contra hnot
  push Not at hnot
  let b : ℕ → ℝ := convexMinorant a
  let s : ℝ := b (N + 1) - b N
  have hdiff : ∀ m : ℕ, N ≤ m → b (m + 1) - b m = s := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => simp [b, s]
    | succ k ih =>
      have hne_a : b (N + k + 1) ≠ a (N + k + 1) := fun heq ↦ by
        have := hnot (N + k + 1) heq; omega
      have hlt_a : b (N + k + 1) < a (N + k + 1) :=
        lt_of_le_of_ne (convexMinorant_le hne (N + k + 1)) hne_a
      simpa only [b, add_assoc] using
        (convexMinorant_diff_eq_of_lt hne hlt_a).trans (ih (Nat.le_add_right N k))
  refine not_tendsto_div_atTop_of_affine_upper (c := b N - (N : ℝ) * s) (m := s) (N := N) ?_
    (tendsto_convexMinorant_div_atTop ha)
  intro u hu
  have htel := telescoping_const_diff hu (fun m hm _ ↦ hdiff m hm)
  dsimp only [b] at htel
  linarith

/-- Whenever `slopeLiminf a ≠ ⊥`, the initial contact index `p_0` equals `0`. -/
theorem contactIndex_zero_of_slopeLiminf_ne_bot {a : ℕ → ℝ} (h : slopeLiminf a ≠ ⊥) :
    contactIndex a 0 = 0 := by
  rw [contactIndex_def]
  exact Nat.nth_zero_of_zero (convexMinorant_zero h)

/-- Under `lim_{p → +∞} a_p / p = +∞`, `p_0 = 0`. -/
theorem contactIndex_zero {a : ℕ → ℝ}
    (ha : Tendsto (fun p : ℕ ↦ a p / (p : ℝ)) atTop atTop) :
    contactIndex a 0 = 0 := by
  refine contactIndex_zero_of_slopeLiminf_ne_bot ?_
  rw [slopeLiminf_eq_top_of_tendsto_div_atTop ha]; simp

/-- Under `lim_{p → +∞} a_p / p = +∞`, `convexMinorant a` agrees with `a` at every contact index
`contactIndex a i`. -/
theorem convexMinorant_contactIndex {a : ℕ → ℝ}
    (ha : Tendsto (fun p : ℕ ↦ a p / (p : ℝ)) atTop atTop) (i : ℕ) :
    convexMinorant a (contactIndex a i) = a (contactIndex a i) := by
  rw [contactIndex_def]
  exact Nat.nth_mem_of_infinite (infinite_convexMinorant_eq ha) i

/-- Under `lim_{p → +∞} a_p / p = +∞`, `contactIndex a` is strictly increasing. -/
theorem strictMono_contactIndex {a : ℕ → ℝ}
    (ha : Tendsto (fun p : ℕ ↦ a p / (p : ℝ)) atTop atTop) :
    StrictMono (contactIndex a) := by
  rw [show contactIndex a = Nat.nth (fun p ↦ convexMinorant a p = a p) from
    funext (contactIndex_def a)]
  exact Nat.nth_strictMono (infinite_convexMinorant_eq ha)

/-- Under `lim_{p → +∞} a_p / p = +∞`, `contactIndex a` enumerates the entire contact set
`{p : ℕ | a^c_p = a_p}`. -/
theorem range_contactIndex {a : ℕ → ℝ}
    (ha : Tendsto (fun p : ℕ ↦ a p / (p : ℝ)) atTop atTop) :
    Set.range (contactIndex a) = {p : ℕ | convexMinorant a p = a p} := by
  rw [show contactIndex a = Nat.nth (fun p ↦ convexMinorant a p = a p) from
    funext (contactIndex_def a)]
  exact Nat.range_nth_of_infinite (infinite_convexMinorant_eq ha)

/-- Under `lim_{p → +∞} a_p / p = +∞`, `contactIndex a i → +∞` as `i → +∞`. -/
theorem tendsto_contactIndex_atTop {a : ℕ → ℝ}
    (ha : Tendsto (fun p : ℕ ↦ a p / (p : ℝ)) atTop atTop) :
    Tendsto (contactIndex a) atTop atTop :=
  tendsto_atTop_mono (strictMono_contactIndex ha).id_le tendsto_id

private theorem contactSlope_eq_unit_diff {a : ℕ → ℝ}
    (ha : Tendsto (fun p : ℕ ↦ a p / (p : ℝ)) atTop atTop) (i : ℕ) :
    contactSlope a i =
      convexMinorant a (contactIndex a i + 1) - convexMinorant a (contactIndex a i) ∧
    ∀ m : ℕ, contactIndex a i ≤ m → m < contactIndex a (i + 1) →
      convexMinorant a (m + 1) - convexMinorant a m =
        convexMinorant a (contactIndex a i + 1) - convexMinorant a (contactIndex a i) := by
  have hinf := infinite_convexMinorant_eq ha
  have hsl : slopeLiminf a = ⊤ := slopeLiminf_eq_top_of_tendsto_div_atTop ha
  have hne : slopeLiminf a ≠ ⊥ := by rw [hsl]; simp
  have hlu : contactIndex a i < contactIndex a (i + 1) :=
    strictMono_contactIndex ha (Nat.lt_succ_self i)
  have hconst : ∀ m : ℕ, contactIndex a i ≤ m → m < contactIndex a (i + 1) →
      convexMinorant a (m + 1) - convexMinorant a m =
        convexMinorant a (contactIndex a i + 1) - convexMinorant a (contactIndex a i) := by
    intro m hlm hmu
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlm
    induction d with
    | zero => simp
    | succ k ih =>
      have hnot_eq : convexMinorant a (contactIndex a i + k + 1) ≠
          a (contactIndex a i + k + 1) := by
        intro heq
        have hlt_nth : Nat.nth (fun p ↦ convexMinorant a p = a p) i <
            contactIndex a i + k + 1 := by
          rw [← contactIndex_def]; omega
        have hle_u := (Nat.nth_add_one_le_iff hinf heq).mpr hlt_nth
        rw [← contactIndex_def] at hle_u
        omega
      have hlt_a : convexMinorant a (contactIndex a i + k + 1) < a (contactIndex a i + k + 1) :=
        lt_of_le_of_ne (convexMinorant_le hne (contactIndex a i + k + 1)) hnot_eq
      have hstep := convexMinorant_diff_eq_of_lt hne hlt_a
      simpa only [add_assoc] using
        hstep.trans (ih (Nat.le_add_right (contactIndex a i) k) (by omega))
  have htel := telescoping_const_diff hlu.le hconst
  rw [convexMinorant_contactIndex ha (i + 1), convexMinorant_contactIndex ha i] at htel
  have hpos : (0 : ℝ) < (contactIndex a (i + 1) : ℝ) - (contactIndex a i : ℝ) :=
    sub_pos.mpr (by exact_mod_cast hlu)
  refine ⟨?_, hconst⟩
  rw [contactSlope_def, div_eq_iff hpos.ne', convexMinorant_contactIndex ha i]
  linarith

/-- On each interval `[p_i, p_{i+1}]` between consecutive contact indices, `convexMinorant a p`
equals `contactSlope a i * p + contactIntercept a i`. -/
theorem convexMinorant_eq_contactSlope_mul_add {a : ℕ → ℝ}
    (ha : Tendsto (fun p : ℕ ↦ a p / (p : ℝ)) atTop atTop) {i p : ℕ}
    (hlo : contactIndex a i ≤ p) (hhi : p ≤ contactIndex a (i + 1)) :
    convexMinorant a p = contactSlope a i * (p : ℝ) + contactIntercept a i := by
  obtain ⟨hsl, hconst⟩ := contactSlope_eq_unit_diff ha i
  have htel := telescoping_const_diff hlo (fun m hm1 hm2 ↦
    (hconst m hm1 (lt_of_lt_of_le hm2 hhi)).trans hsl.symm)
  rw [convexMinorant_contactIndex ha i] at htel
  have hlu : contactIndex a i < contactIndex a (i + 1) :=
    strictMono_contactIndex ha (Nat.lt_succ_self i)
  have hne : ((contactIndex a (i + 1) : ℝ) - (contactIndex a i : ℝ)) ≠ 0 :=
    (sub_pos.mpr (by exact_mod_cast hlu)).ne'
  rw [htel, contactSlope_def, contactIntercept_def]
  field_simp
  ring

/-- Linear-interpolation formula for `convexMinorant a p` strictly between consecutive contact
indices `p_i < p < p_{i+1}`. -/
theorem convexMinorant_eq_linear_between_contactIndex {a : ℕ → ℝ}
    (ha : Tendsto (fun p : ℕ ↦ a p / (p : ℝ)) atTop atTop) {i p : ℕ}
    (hlo : contactIndex a i < p) (hhi : p < contactIndex a (i + 1)) :
    convexMinorant a p =
      (a (contactIndex a (i + 1)) - a (contactIndex a i)) /
          ((contactIndex a (i + 1) : ℝ) - (contactIndex a i : ℝ)) * (p : ℝ) +
        ((contactIndex a (i + 1) : ℝ) * a (contactIndex a i) -
            (contactIndex a i : ℝ) * a (contactIndex a (i + 1))) /
          ((contactIndex a (i + 1) : ℝ) - (contactIndex a i : ℝ)) := by
  rw [convexMinorant_eq_contactSlope_mul_add ha hlo.le hhi.le, contactSlope_def,
    contactIntercept_def]

/-- Under `lim_{p → +∞} a_p / p = +∞`, the chord slopes `contactSlope a` are non-decreasing. -/
theorem monotone_contactSlope {a : ℕ → ℝ}
    (ha : Tendsto (fun p : ℕ ↦ a p / (p : ℝ)) atTop atTop) :
    Monotone (contactSlope a) := by
  have hsl : slopeLiminf a = ⊤ := slopeLiminf_eq_top_of_tendsto_div_atTop ha
  have hne : slopeLiminf a ≠ ⊥ := by rw [hsl]; simp
  have hmono := isConvexSeq_iff_monotone_diff.mp (isConvexSeq_convexMinorant hne)
  intro i j hij
  rw [(contactSlope_eq_unit_diff ha i).1, (contactSlope_eq_unit_diff ha j).1]
  exact hmono ((strictMono_contactIndex ha).monotone hij)

/-- Under `lim_{p → +∞} a_p / p = +∞`, the chord slopes `contactSlope a i` tend to `+∞`. -/
theorem tendsto_contactSlope_atTop {a : ℕ → ℝ}
    (ha : Tendsto (fun p : ℕ ↦ a p / (p : ℝ)) atTop atTop) :
    Tendsto (contactSlope a) atTop atTop := by
  have hsl : slopeLiminf a = ⊤ := slopeLiminf_eq_top_of_tendsto_div_atTop ha
  have hne : slopeLiminf a ≠ ⊥ := by rw [hsl]; simp
  have hmono_diff := isConvexSeq_iff_monotone_diff.mp (isConvexSeq_convexMinorant hne)
  rw [Filter.tendsto_atTop_atTop]
  intro M
  by_contra hnot
  push Not at hnot
  have hlt_all : ∀ i : ℕ, contactSlope a i < M := by
    intro i; obtain ⟨j, hij, hj⟩ := hnot i
    exact lt_of_le_of_lt (monotone_contactSlope ha hij) hj
  let b : ℕ → ℝ := convexMinorant a
  have hdiff_le : ∀ m : ℕ, b (m + 1) - b m ≤ M := fun m ↦ by
    calc
      b (m + 1) - b m ≤ b (contactIndex a m + 1) - b (contactIndex a m) :=
        hmono_diff ((strictMono_contactIndex ha).id_le m)
      _ = contactSlope a m := (contactSlope_eq_unit_diff ha m).1.symm
      _ ≤ M := (hlt_all m).le
  refine not_tendsto_div_atTop_of_affine_upper (c := b 0) (m := M) (N := 0) ?_
    (tendsto_convexMinorant_div_atTop ha)
  intro u _
  induction u with
  | zero => simp [b]
  | succ k ih =>
    have hk := hdiff_le k
    have ih' := ih (Nat.zero_le k)
    dsimp only [b] at hk ⊢
    push_cast; linarith

/-- Under `lim_{p → +∞} a_p / p = +∞`, every contact supporting line lies below `a`. -/
theorem contactSlope_mul_add_contactIntercept_le {a : ℕ → ℝ}
    (ha : Tendsto (fun p : ℕ ↦ a p / (p : ℝ)) atTop atTop) (i q : ℕ) :
    contactSlope a i * (q : ℝ) + contactIntercept a i ≤ a q := by
  have hsl : slopeLiminf a = ⊤ := slopeLiminf_eq_top_of_tendsto_div_atTop ha
  have hne : slopeLiminf a ≠ ⊥ := by rw [hsl]; simp
  have hsupp := convexSeq_supportingLine_le (isConvexSeq_convexMinorant hne) (contactIndex a i) q
  rw [← (contactSlope_eq_unit_diff ha i).1, convexMinorant_contactIndex ha i] at hsupp
  have hlu : contactIndex a i < contactIndex a (i + 1) :=
    strictMono_contactIndex ha (Nat.lt_succ_self i)
  have hsub_ne : ((contactIndex a (i + 1) : ℝ) - (contactIndex a i : ℝ)) ≠ 0 :=
    (sub_pos.mpr (by exact_mod_cast hlu)).ne'
  have hid : contactSlope a i * (q : ℝ) + contactIntercept a i =
      a (contactIndex a i) + ((q : ℝ) - (contactIndex a i : ℝ)) * contactSlope a i := by
    rw [contactSlope_def, contactIntercept_def]; field_simp; ring
  exact le_trans (hid.trans_le hsupp) (convexMinorant_le hne q)

/-- Under `lim_{p → +∞} a_p / p = +∞`, the trace function at `contactSlope a i` equals
`-contactIntercept a i`. -/
theorem traceFun_contactSlope_toReal {a : ℕ → ℝ}
    (ha : Tendsto (fun p : ℕ ↦ a p / (p : ℝ)) atTop atTop) (i : ℕ) :
    (traceFun a (contactSlope a i : EReal)).toReal = -contactIntercept a i := by
  have hk_sl : (contactSlope a i : EReal) < slopeLiminf a := by
    rw [slopeLiminf_eq_top_of_tendsto_div_atTop ha]; exact EReal.coe_lt_top _
  refine le_antisymm ?_ ?_
  · obtain ⟨q, hq, _⟩ := exists_nat_traceFun_eq hk_sl
    rw [hq]
    linarith [contactSlope_mul_add_contactIntercept_le ha i q]
  · have hpi := mul_sub_le_traceFun_toReal hk_sl (contactIndex a i)
    have hlu : contactIndex a i < contactIndex a (i + 1) :=
      strictMono_contactIndex ha (Nat.lt_succ_self i)
    have hsub_ne : ((contactIndex a (i + 1) : ℝ) - (contactIndex a i : ℝ)) ≠ 0 :=
      (sub_pos.mpr (by exact_mod_cast hlu)).ne'
    have hid : (contactIndex a i : ℝ) * contactSlope a i - a (contactIndex a i) =
        -contactIntercept a i := by
      rw [contactSlope_def, contactIntercept_def]; field_simp; ring
    linarith

/-- Under `lim_{p → +∞} a_p / p = +∞`, `contactIntercept a i → -∞` as `i → +∞`. -/
theorem tendsto_contactIntercept_atBot {a : ℕ → ℝ}
    (ha : Tendsto (fun p : ℕ ↦ a p / (p : ℝ)) atTop atTop) :
    Tendsto (contactIntercept a) atTop atBot := by
  rw [Filter.tendsto_atTop_atBot]
  intro B
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_contactSlope_atTop ha).eventually_ge_atTop (a 1 - B))
  refine ⟨N, fun i hi ↦ ?_⟩
  have h1 := contactSlope_mul_add_contactIntercept_le ha i 1
  have h2 := hN i hi
  push_cast at h1
  linarith

/-- Under `lim_{p → +∞} a_p / p = +∞`, the supporting-line intercepts satisfy
`contactIntercept a i < 0` for all sufficiently large `i`. -/
theorem eventually_contactIntercept_lt_zero {a : ℕ → ℝ}
    (ha : Tendsto (fun p : ℕ ↦ a p / (p : ℝ)) atTop atTop) :
    ∀ᶠ i : ℕ in atTop, contactIntercept a i < 0 :=
  (tendsto_contactIntercept_atBot ha).eventually_lt_atBot 0

/-! ### Non-standard slope examples (Example 4.3 and Example 4.4) -/

/-- Almost-affine sequence `0, -1, 2c, 3c, ...` whose convex minorant agrees with the sequence
only at indices `0` and `1` when `c ≥ 0`. -/
def almostAffineSeq1 (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => -1
  | p + 2 => c * ((p + 2 : ℕ) : ℝ)

@[simp]
theorem almostAffineSeq1_zero (c : ℝ) : almostAffineSeq1 c 0 = 0 := by rfl

@[simp]
theorem almostAffineSeq1_one (c : ℝ) : almostAffineSeq1 c 1 = -1 := by rfl

theorem almostAffineSeq1_of_two_le (c : ℝ) {p : ℕ} (hp : 2 ≤ p) :
    almostAffineSeq1 c p = c * (p : ℝ) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  rfl

/-- The lower asymptotic slope of `almostAffineSeq1 c` equals `c`. -/
theorem slopeLiminf_almostAffineSeq1 (c : ℝ) :
    slopeLiminf (almostAffineSeq1 c) = (c : EReal) := by
  rw [slopeLiminf_def]
  have hev : (fun p : ℕ ↦ ((almostAffineSeq1 c p / (p : ℝ) : ℝ) : EReal)) =ᶠ[atTop]
      fun _ ↦ (c : EReal) := by
    filter_upwards [eventually_ge_atTop 2] with p hp
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [almostAffineSeq1_of_two_le c hp, mul_div_cancel_right₀ c hp_ne]
  rw [Filter.liminf_congr hev]
  exact tendsto_const_nhds.liminf_eq

private theorem convexMinorant_almostAffineSeq1_eq_ite {c : ℝ} (hc : 0 ≤ c) (p : ℕ) :
    convexMinorant (almostAffineSeq1 c) p = if p = 0 then 0 else c * ((p : ℝ) - 1) - 1 := by
  let b : ℕ → ℝ := fun q ↦ if q = 0 then 0 else c * ((q : ℝ) - 1) - 1
  have hb_conv : IsConvexSeq b := by
    rw [isConvexSeq_iff]
    intro q hq
    rcases eq_or_lt_of_le hq with rfl | hq2
    · simp only [b, Nat.reduceEqDiff, ↓reduceIte, Nat.sub_self, Nat.reduceAdd]
      push_cast; linarith
    · have hq0 : q ≠ 0 := by omega
      have hqm1 : q - 1 ≠ 0 := by omega
      have hqp1 : q + 1 ≠ 0 := by omega
      simp only [b, hq0, hqm1, hqp1, ↓reduceIte]
      rw [Nat.cast_sub hq]; push_cast; linarith
  have hb_le : ∀ q : ℕ, b q ≤ almostAffineSeq1 c q := by
    intro q
    match q with
    | 0 => simp [b]
    | 1 => simp [b]
    | n + 2 =>
      simp only [b, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
        almostAffineSeq1]
      push_cast; linarith
  refine le_antisymm ?_ (le_convexMinorant hb_conv hb_le p)
  have hne : slopeLiminf (almostAffineSeq1 c) ≠ ⊥ := by
    rw [slopeLiminf_almostAffineSeq1]; exact EReal.coe_ne_bot c
  match p with
  | 0 => simpa [b] using convexMinorant_le hne 0
  | 1 => simpa [b] using convexMinorant_le hne 1
  | n + 2 =>
    let g := convexMinorant (almostAffineSeq1 c)
    have hg_conv : IsConvexSeq g := isConvexSeq_convexMinorant hne
    have hg_sl : slopeLiminf g = (c : EReal) := by
      rw [slopeLiminf_convexMinorant hne, slopeLiminf_almostAffineSeq1]
    have hdiff_le : ∀ q : ℕ, g (q + 1) - g q ≤ c := by
      intro q
      have hsupp : ∀ m : ℕ,
          (((g q - (q : ℝ) * (g (q + 1) - g q)) +
            (g (q + 1) - g q) * (m : ℝ) : ℝ) : WithTop ℝ) ≤ liftSeq g m := fun m ↦ by
        rw [liftSeq, WithTop.coe_le_coe]
        linarith [convexSeq_supportingLine_le hg_conv q m]
      have hle_sl := TauCeti.le_linearGrowthInf_of_affine_le hsupp
      rw [← slopeLiminf_eq_linearGrowthInf, hg_sl, EReal.coe_le_coe_iff] at hle_sl
      exact hle_sl
    have hbound : ∀ m : ℕ, g (m + 1) ≤ g 1 + (m : ℝ) * c := by
      intro m
      induction m with
      | zero => simp
      | succ k ih => have hk := hdiff_le (k + 1); push_cast; linarith
    have hg1 : g 1 ≤ -1 := by simpa [g] using convexMinorant_le hne 1
    have hgn := hbound (n + 1)
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
    push_cast at hgn ⊢
    linarith

/-- For `c ≥ 0`, `convexMinorant (almostAffineSeq1 c) 0 = 0`. -/
theorem convexMinorant_almostAffineSeq1_zero {c : ℝ} (hc : 0 ≤ c) :
    convexMinorant (almostAffineSeq1 c) 0 = 0 := by
  rw [convexMinorant_almostAffineSeq1_eq_ite hc]; simp

/-- For `c ≥ 0`, `convexMinorant (almostAffineSeq1 c) 1 = -1`. -/
theorem convexMinorant_almostAffineSeq1_one {c : ℝ} (hc : 0 ≤ c) :
    convexMinorant (almostAffineSeq1 c) 1 = -1 := by
  rw [convexMinorant_almostAffineSeq1_eq_ite hc]; simp

/-- For `c ≥ 0` and every `p ≥ 2`, `convexMinorant (almostAffineSeq1 c) p = c * (p - 1) - 1`. -/
theorem convexMinorant_almostAffineSeq1_of_two_le {c : ℝ} (hc : 0 ≤ c) {p : ℕ} (hp : 2 ≤ p) :
    convexMinorant (almostAffineSeq1 c) p = c * ((p : ℝ) - 1) - 1 := by
  have hp0 : p ≠ 0 := by omega
  rw [convexMinorant_almostAffineSeq1_eq_ite hc]
  simp [hp0]

/-- For `c ≥ 0` and every `p ≥ 2`, `convexMinorant (almostAffineSeq1 c) p < almostAffineSeq1 c p`.
-/
theorem convexMinorant_almostAffineSeq1_lt_of_two_le {c : ℝ} (hc : 0 ≤ c) {p : ℕ} (hp : 2 ≤ p) :
    convexMinorant (almostAffineSeq1 c) p < almostAffineSeq1 c p := by
  rw [convexMinorant_almostAffineSeq1_of_two_le hc hp, almostAffineSeq1_of_two_le c hp]
  linarith

/-- Explicit formula `(traceFun (almostAffineSeq1 c) k).toReal = max 0 (k + 1)` for `k < c`. -/
theorem traceFun_almostAffineSeq1_toReal_of_lt {c k : ℝ} (hk : k < c) :
    (traceFun (almostAffineSeq1 c) (k : EReal)).toReal = max 0 (k + 1) := by
  have hk_sl : (k : EReal) < slopeLiminf (almostAffineSeq1 c) := by
    rw [slopeLiminf_almostAffineSeq1, EReal.coe_lt_coe_iff]; exact hk
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp, _⟩ := exists_nat_traceFun_eq hk_sl
    rw [hp]
    match p with
    | 0 => simp
    | 1 =>
      simp only [Nat.cast_one, one_mul, almostAffineSeq1_one]
      exact le_trans (by linarith) (le_max_right 0 (k + 1))
    | n + 2 =>
      have hneg : ((n + 2 : ℕ) : ℝ) * k - almostAffineSeq1 c (n + 2) ≤ 0 := by
        rw [almostAffineSeq1_of_two_le c (by omega)]
        have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
        nlinarith
      exact le_trans hneg (le_max_left 0 (k + 1))
  · refine max_le (by simpa using mul_sub_le_traceFun_toReal hk_sl 0) ?_
    have h1 := mul_sub_le_traceFun_toReal hk_sl 1
    simp only [Nat.cast_one, one_mul, almostAffineSeq1_one] at h1
    linarith

/-- For `c ≥ 0` and `k ≤ -1`, `(traceFun (almostAffineSeq1 c) k).toReal = 0`. -/
theorem traceFun_almostAffineSeq1_toReal_of_le_neg_one {c : ℝ} (hc : 0 ≤ c) {k : ℝ}
    (hk : k ≤ -1) :
    (traceFun (almostAffineSeq1 c) (k : EReal)).toReal = 0 := by
  rw [traceFun_almostAffineSeq1_toReal_of_lt (by linarith)]
  exact max_eq_left (by linarith)

/-- For `k ∈ (-1, c)`, `0 < (traceFun (almostAffineSeq1 c) k).toReal`. -/
theorem traceFun_almostAffineSeq1_toReal_pos {c k : ℝ} (hk1 : -1 < k) (hk2 : k < c) :
    0 < (traceFun (almostAffineSeq1 c) (k : EReal)).toReal := by
  rw [traceFun_almostAffineSeq1_toReal_of_lt hk2]
  exact lt_max_of_lt_right (by linarith)

/-- For `c ≥ 0`, `(traceFun (almostAffineSeq1 c) k).toReal → c + 1` as `k → c⁻`. -/
theorem tendsto_traceFun_almostAffineSeq1_toReal_nhdsLT {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun k : ℝ ↦ (traceFun (almostAffineSeq1 c) (k : EReal)).toReal)
      (𝓝[<] c) (𝓝 (c + 1)) := by
  have hcont : Continuous (fun k : ℝ ↦ max (0 : ℝ) (k + 1)) := by fun_prop
  have hval : max (0 : ℝ) (c + 1) = c + 1 := max_eq_right (by linarith)
  have htend : Tendsto (fun k : ℝ ↦ max (0 : ℝ) (k + 1)) (𝓝[<] c) (𝓝 (c + 1)) := by
    rw [← hval]; exact hcont.continuousAt.continuousWithinAt
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  exact (traceFun_almostAffineSeq1_toReal_of_lt hk).symm

/-- Homogeneous linear sequence `p ↦ c * p`. -/
def linearSeq (c : ℝ) (p : ℕ) : ℝ := c * (p : ℝ)

theorem linearSeq_def (c : ℝ) : linearSeq c = fun p : ℕ ↦ c * (p : ℝ) := by rfl

@[simp, grind =]
theorem linearSeq_apply (c : ℝ) (p : ℕ) : linearSeq c p = c * (p : ℝ) := by rfl

/-- Every homogeneous linear sequence `linearSeq c` is convex. -/
theorem isConvexSeq_linearSeq (c : ℝ) : IsConvexSeq (linearSeq c) := by
  simpa [linearSeq_def, mul_comm] using isConvexSeq_affine_real c 0

/-- Every homogeneous linear sequence `linearSeq c` coincides with its convex minorant. -/
theorem convexMinorant_linearSeq (c : ℝ) : convexMinorant (linearSeq c) = linearSeq c :=
  convexMinorant_eq_self_iff.mpr (isConvexSeq_linearSeq c)

/-- The lower asymptotic slope of `linearSeq c` equals `c`. -/
theorem slopeLiminf_linearSeq (c : ℝ) : slopeLiminf (linearSeq c) = (c : EReal) := by
  rw [slopeLiminf_def]
  have hev : (fun p : ℕ ↦ ((linearSeq c p / (p : ℝ) : ℝ) : EReal)) =ᶠ[atTop]
      fun _ ↦ (c : EReal) := by
    filter_upwards [eventually_ge_atTop 1] with p hp
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [linearSeq_apply, mul_div_cancel_right₀ c hp_ne]
  rw [Filter.liminf_congr hev]
  exact tendsto_const_nhds.liminf_eq

/-- For every `k < c`, `(traceFun (linearSeq c) k).toReal = 0`. -/
theorem traceFun_linearSeq_toReal_of_lt (c : ℝ) {k : ℝ} (hk : k < c) :
    (traceFun (linearSeq c) (k : EReal)).toReal = 0 := by
  have hk_sl : (k : EReal) < slopeLiminf (linearSeq c) := by
    rw [slopeLiminf_linearSeq, EReal.coe_lt_coe_iff]; exact hk
  refine le_antisymm ?_ (by simpa using mul_sub_le_traceFun_toReal hk_sl 0)
  obtain ⟨p, hp, _⟩ := exists_nat_traceFun_eq hk_sl
  rw [hp, linearSeq_apply]
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  nlinarith

/-- Iteratively defined strictly increasing slope sequence `c_p` bounded above by `c > 1`. -/
noncomputable def example44Slope (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | q + 2 =>
      let p : ℝ := ((q + 1 : ℕ) : ℝ)
      c / (2 * (p + 1)) + (2 * p + 1) / (2 * (p + 1)) * example44Slope c (q + 1)

@[simp]
theorem example44Slope_zero (c : ℝ) : example44Slope c 0 = 0 := by rfl

@[simp]
theorem example44Slope_one (c : ℝ) : example44Slope c 1 = 1 := by rfl

theorem example44Slope_succ_of_one_le (c : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    example44Slope c (p + 1) =
      c / (2 * ((p : ℝ) + 1)) +
        (2 * (p : ℝ) + 1) / (2 * ((p : ℝ) + 1)) * example44Slope c p := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  rfl

/-- Sequence `a_p = p * c_p` with strictly convex graph and bounded asymptotic slope `≤ c`. -/
noncomputable def example44Seq (c : ℝ) (p : ℕ) : ℝ :=
  (p : ℝ) * example44Slope c p

theorem example44Seq_def (c : ℝ) :
    example44Seq c = fun p : ℕ ↦ (p : ℝ) * example44Slope c p := by rfl

@[simp, grind =]
theorem example44Seq_apply (c : ℝ) (p : ℕ) :
    example44Seq c p = (p : ℝ) * example44Slope c p := by rfl

/-- For `c > 1` and every `p ≥ 1`, `example44Slope c p < c`. -/
theorem example44Slope_lt {c : ℝ} (hc : 1 < c) {p : ℕ} (hp : 1 ≤ p) :
    example44Slope c p < c := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  induction q with
  | zero => simpa using hc
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
    have hlt := ih hk1
    rw [example44Slope_succ_of_one_le c hk1, div_mul_eq_mul_div, ← add_div]
    have hden : (0 : ℝ) < 2 * (((k + 1 : ℕ) : ℝ) + 1) := by positivity
    have hnum : (0 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hden]
    nlinarith

/-- For `c > 1` and every `p ≥ 1`, `example44Slope c p < example44Slope c (p + 1)`. -/
theorem example44Slope_lt_succ {c : ℝ} (hc : 1 < c) {p : ℕ} (hp : 1 ≤ p) :
    example44Slope c p < example44Slope c (p + 1) := by
  have hlt := example44Slope_lt hc hp
  rw [example44Slope_succ_of_one_le c hp, div_mul_eq_mul_div, ← add_div,
    lt_div_iff₀ (by positivity)]
  linarith

/-- For `c > 1` and every `p ≥ 1`, `(p + 1) * c_{p+1} - p * c_p < c`. -/
theorem example44Slope_chord_lt {c : ℝ} (hc : 1 < c) {p : ℕ} (hp : 1 ≤ p) :
    ((p : ℝ) + 1) * example44Slope c (p + 1) - (p : ℝ) * example44Slope c p < c := by
  have hlt := example44Slope_lt hc hp
  rw [example44Slope_succ_of_one_le c hp]
  have hp_pos : ((p : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  linarith

/-- Second slope inequality `2(p + 1)/(p + 2) c_{p+1} - p/(p + 2) c_p < c_{p+2}` for `c > 1` and
`p ≥ 1`. -/
theorem example44Slope_relation {c : ℝ} (hc : 1 < c) {p : ℕ} (hp : 1 ≤ p) :
    2 * ((p : ℝ) + 1) / ((p : ℝ) + 2) * example44Slope c (p + 1) -
      (p : ℝ) / ((p : ℝ) + 2) * example44Slope c p < example44Slope c (p + 2) := by
  rw [← sub_pos, example44Slope_succ_of_one_le c (Nat.le_add_left 1 p),
    example44Slope_succ_of_one_le c hp]
  push_cast
  convert div_pos (sub_pos.mpr (example44Slope_lt hc hp))
    (show (0 : ℝ) < 4 * ((p : ℝ) + 1) * ((p : ℝ) + 2) by positivity) using 1
  field_simp; ring

/-- For `c > 1` and every `p ≥ 1`, `example44Seq c` is strictly convex:
`2 * a_p < a_{p-1} + a_{p+1}`. -/
theorem two_mul_example44Seq_lt {c : ℝ} (hc : 1 < c) {p : ℕ} (hp : 1 ≤ p) :
    2 * example44Seq c p < example44Seq c (p - 1) + example44Seq c (p + 1) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  cases q with
  | zero =>
    have h2 := example44Slope_succ_of_one_le c (p := 1) le_rfl
    simp only [Nat.reduceSub, Nat.reduceAdd, example44Seq_apply, Nat.cast_one, one_mul,
      example44Slope_one, Nat.cast_zero, zero_mul, zero_add, Nat.cast_ofNat] at h2 ⊢
    rw [h2]; linarith
  | succ k =>
    have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
    have hrel := example44Slope_relation hc hk1
    have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 2 := by positivity
    have hmul := mul_lt_mul_of_pos_left hrel hpos
    have hsub : (k + 1 + 1) - 1 = k + 1 := by omega
    have hadd : k + 1 + 1 + 1 = (k + 1) + 2 := by omega
    rw [hsub, hadd]
    simp only [example44Seq_apply]
    push_cast at hmul ⊢
    have hlhs : (((k : ℝ) + 1 + 2) *
        (2 * ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1 + 2) * example44Slope c (k + 1 + 1) -
          ((k : ℝ) + 1) / ((k : ℝ) + 1 + 2) * example44Slope c (k + 1))) =
        2 * ((k : ℝ) + 1 + 1) * example44Slope c (k + 1 + 1) -
          ((k : ℝ) + 1) * example44Slope c (k + 1) := by
      have hne : ((k : ℝ) + 1 + 2) ≠ 0 := by positivity
      field_simp
    rw [hlhs] at hmul
    linarith

/-- For `c > 1`, `example44Seq c` is a convex sequence. -/
theorem isConvexSeq_example44Seq {c : ℝ} (hc : 1 < c) : IsConvexSeq (example44Seq c) := by
  rw [isConvexSeq_iff]
  intro p hp
  exact (two_mul_example44Seq_lt hc hp).le

/-- For `c > 1`, `example44Seq c` coincides with its convex minorant at all indices. -/
theorem convexMinorant_example44Seq {c : ℝ} (hc : 1 < c) :
    convexMinorant (example44Seq c) = example44Seq c :=
  convexMinorant_eq_self_iff.mpr (isConvexSeq_example44Seq hc)

/-- For `c > 1`, the upper asymptotic slope of `example44Seq c` satisfies
`limsup_{p → +∞} (a_p / p) ≤ c`. -/
theorem limsup_example44Seq_div_le {c : ℝ} (hc : 1 < c) :
    limsup (fun p : ℕ ↦ ((example44Seq c p / (p : ℝ) : ℝ) : EReal)) atTop ≤ (c : EReal) := by
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop 1] with p hp
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [example44Seq_apply, mul_div_cancel_left₀ _ hp_ne, EReal.coe_le_coe_iff]
  exact (example44Slope_lt hc hp).le

end

end Papers.arxiv_2307_07902
