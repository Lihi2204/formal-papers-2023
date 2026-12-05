module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristina Topalova, Nadia Zlateva,
   "Simultaneous perturbed minimization of a convergent sequence of functions",
   arXiv:2310.19749, https://arxiv.org/abs/2310.19749, DOI:
   https://doi.org/10.1080/02331934.2024.2386112. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19749.Defs

import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Convergence and Stability Lemmata for Perturbed Minimization

Infimal envelopes, convergence of global infima, approximate minimizer localization, the diameter
criterion for strong minima, convergence of strong minima, and stability under uniformly
continuous perturbations.

## Main declarations

- `Papers.arxiv_2310_19749.iInf_closedBallInf`: invariance `⨅ x, closedBallInf f δ x =
  ⨅ x, f x` for `0 ≤ δ`.
- `Papers.arxiv_2310_19749.infDist_epsMinimaSet_le_of_mem_closedBallInf`: localization of
  `μ`-minimizers of `closedBallInf f δ` within distance `δ` of `epsMinimaSet f ε`.
- `Papers.arxiv_2310_19749.tendsto_iInf_of_convergesCond`: convergence of global infima under
  `ConvergesCond1` and `ConvergesCond2`.
- `Papers.arxiv_2310_19749.eventually_infDist_epsMinimaSet_le`,
  `Papers.arxiv_2310_19749.eventually_ediam_biUnion_epsMinimaSet_le`, and
  `Papers.arxiv_2310_19749.tendsto_diam_biUnion_epsMinimaSet_le`: eventual localization and
  tail-union diameter bounds for `(ε / 4)`-minimizers.
- `Papers.arxiv_2310_19749.tendsto_ediam_epsMinimaSet_of_isStrongMinAt` and
  `Papers.arxiv_2310_19749.exists_isStrongMinAt_of_tendsto_ediam_epsMinimaSet`: strong-minimum
  diameter criterion and its complete-space converse.
- `Papers.arxiv_2310_19749.tendsto_strongMin_of_convergesCond`: convergence of strong minima and
  optimal values under `ConvergesCond1` and `ConvergesCond2`.
- `Papers.arxiv_2310_19749.ConvergesCond2.add_real_of_uniformContinuous`: stability of
  `ConvergesCond2` under addition of a uniformly continuous real function.

## Source correspondence

- `main.tex`: Section 2 (`lem:lem-0`, `lem:lim-inf`, `lem:4.1`,
  `\eqref{eq:str-min-crit}`, `lem:master-lemma`, `lem:can-add-uc`), plus the converse diameter
  criterion used in `thm:perturb-min` (Section 3, line 357).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2310_19749

open VariationalAnalysis

section ERealLemmas

private lemma ereal_sub_coe_le_iff {a b : EReal} (c : ℝ) :
    a - (c : EReal) ≤ b ↔ a ≤ b + (c : EReal) := by
  induction a with
  | bot => simp
  | coe r =>
    induction b with
    | bot => simp [← EReal.coe_sub]
    | coe s =>
      rw [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    | top => simp
  | top => simp

private lemma ereal_lt_add_coe_of_ne_top {a : EReal} (ha : a ≠ ⊤) (ha_bot : a ≠ ⊥)
    {ε : ℝ} (hε : 0 < ε) : a < a + (ε : EReal) := by
  rw [← EReal.coe_toReal ha ha_bot, ← EReal.coe_add, EReal.coe_lt_coe_iff]
  linarith

private lemma ereal_coe_add_real_three {m δ : ℝ} :
    ((m + 3 * δ : ℝ) : EReal) = (m : EReal) + (δ : EReal) + (2 * δ : ℝ) := by
  rw [← EReal.coe_add, ← EReal.coe_add]
  congr 1
  ring

end ERealLemmas

section Lemma21

variable {X : Type*} [PseudoMetricSpace X]

/-- Invariance of global infimum under closed-ball infimal envelope:
`⨅ x, closedBallInf f δ x = ⨅ x, f x` whenever `0 ≤ δ`. -/
theorem iInf_closedBallInf (f : X → EReal) {δ : ℝ} (hδ : 0 ≤ δ) :
    (⨅ x, closedBallInf f δ x) = ⨅ x, f x :=
  le_antisymm (iInf_mono fun x ↦ closedBallInf_le_self hδ x)
    (le_iInf fun x ↦ iInf_le_closedBallInf f δ x)

/-- Localization of `μ`-minimizers of `closedBallInf f δ`: if `f` is finitely proper and
real-bounded below, `0 ≤ δ`, and `μ < ε`, then every `x ∈ epsMinimaSet (closedBallInf f δ) μ`
satisfies `Metric.infDist x (epsMinimaSet f ε) ≤ δ`. -/
theorem infDist_epsMinimaSet_le_of_mem_closedBallInf {f : X → EReal}
    (hf_prop : IsFiniteProper f) (hf_bdd : IsRealBoundedBelow f)
    {δ μ ε : ℝ} (hδ : 0 ≤ δ) (hμε : μ < ε) {x : X}
    (hx : x ∈ epsMinimaSet (closedBallInf f δ) μ) :
    Metric.infDist x (epsMinimaSet f ε) ≤ δ := by
  rw [mem_epsMinimaSet, iInf_closedBallInf f hδ] at hx
  let m : ℝ := (⨅ y, f y).toReal
  have hm : (m : EReal) = ⨅ y, f y := coe_toReal_iInf hf_prop hf_bdd
  have hlt : closedBallInf f δ x < (⨅ y, f y) + (ε : EReal) := by
    refine hx.trans_lt ?_
    rw [← hm, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith
  obtain ⟨y, hyd, hyf⟩ := exists_dist_le_and_lt_of_closedBallInf_lt hlt
  have hy_mem : y ∈ epsMinimaSet f ε := mem_epsMinimaSet.mpr hyf.le
  refine (Metric.infDist_le_dist_of_mem hy_mem).trans ?_
  rwa [dist_comm]

end Lemma21

section Lemma22

variable {X : Type*} [PseudoMetricSpace X]

/-- Convergence of global infima: if `fInf` is finitely proper and real-bounded below and
`(f, fInf)` satisfies `ConvergesCond1` and `ConvergesCond2`, then `⨅ x, f n x → ⨅ x, fInf x`
as `n → ∞`. -/
theorem tendsto_iInf_of_convergesCond {f : ℕ → X → EReal} {fInf : X → EReal}
    (hfInf_prop : IsFiniteProper fInf) (hfInf_bdd : IsRealBoundedBelow fInf)
    (h1 : ConvergesCond1 f fInf) (h2 : ConvergesCond2 f fInf) :
    Tendsto (fun n ↦ ⨅ x, f n x) atTop (𝓝 (⨅ x, fInf x)) := by
  let m : ℝ := (⨅ x, fInf x).toReal
  have hm : (m : EReal) = ⨅ x, fInf x := coe_toReal_iInf hfInf_prop hfInf_bdd
  have hev_coe : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, (((m - ε : ℝ) : EReal) ≤ ⨅ x, f n x ∧
        ⨅ x, f n x ≤ ((m + ε : ℝ) : EReal)) := by
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := h2 (ε / 2) (half_pos hε)
    have hlt_inf : ⨅ x, fInf x < ((m + ε / 2 : ℝ) : EReal) := by
      rw [← hm, EReal.coe_lt_coe_iff]
      linarith
    obtain ⟨x₀, hx₀⟩ := iInf_lt_iff.mp hlt_inf
    have h1_x₀ : Tendsto (fun n ↦ f n x₀) atTop (𝓝 (fInf x₀)) := h1 x₀
    have h_upper : ∀ᶠ n in atTop, f n x₀ < ((m + ε / 2 : ℝ) : EReal) :=
      h1_x₀ (Iio_mem_nhds hx₀)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp h_upper
    refine eventually_atTop.mpr ⟨max N₁ N₂, fun n hn ↦ ⟨?_, ?_⟩⟩
    · have hle_n : ∀ x : X, closedBallInf fInf (ε / 2) x - ((ε / 2 : ℝ) : EReal) ≤ f n x :=
        hN₁ n ((le_max_left N₁ N₂).trans hn)
      refine le_iInf fun x ↦ ?_
      have h1_low : (m : EReal) - ((ε / 2 : ℝ) : EReal) ≤
          closedBallInf fInf (ε / 2) x - ((ε / 2 : ℝ) : EReal) := by
        rw [hm]
        exact EReal.sub_le_sub (iInf_le_closedBallInf fInf (ε / 2) x) le_rfl
      have h2_low : ((m - ε : ℝ) : EReal) ≤ (m : EReal) - ((ε / 2 : ℝ) : EReal) := by
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith
      exact h2_low.trans (h1_low.trans (hle_n x))
    · have hfx₀ : f n x₀ < ((m + ε / 2 : ℝ) : EReal) := hN₂ n ((le_max_right N₁ N₂).trans hn)
      have hle_top : ((m + ε / 2 : ℝ) : EReal) ≤ ((m + ε : ℝ) : EReal) :=
        EReal.coe_le_coe_iff.mpr (by linarith)
      exact (iInf_le (f n) x₀).trans (hfx₀.le.trans hle_top)
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨r, har, hr_lt⟩ := EReal.lt_iff_exists_real_btwn.mp (ha.trans_eq hm.symm)
    rw [EReal.coe_lt_coe_iff] at hr_lt
    have hε : 0 < m - r := sub_pos.mpr hr_lt
    refine (hev_coe (m - r) hε).mono fun n hn ↦ ?_
    have hrm : (r : EReal) = ((m - (m - r) : ℝ) : EReal) := by
      congr 1
      ring
    exact har.trans_le (hrm ▸ hn.1)
  · obtain ⟨s, hs_lt, hsb⟩ := EReal.lt_iff_exists_real_btwn.mp (hm.symm ▸ hb)
    rw [EReal.coe_lt_coe_iff] at hs_lt
    have hε : 0 < s - m := sub_pos.mpr hs_lt
    refine (hev_coe (s - m) hε).mono fun n hn ↦ ?_
    have hsm : ((m + (s - m) : ℝ) : EReal) = (s : EReal) := by
      congr 1
      ring
    exact (hn.2.trans_eq hsm).trans_lt hsb

end Lemma22

section Lemma23

variable {X : Type*} [PseudoMetricSpace X]

/-- Localization of `(ε / 4)`-minimizers of `f n`: eventually for all sufficiently large `n`,
every `x ∈ epsMinimaSet (f n) (ε / 4)` satisfies `Metric.infDist x (epsMinimaSet fInf ε) ≤ ε / 2`.
-/
theorem eventually_infDist_epsMinimaSet_le {f : ℕ → X → EReal} {fInf : X → EReal}
    (hfInf_prop : IsFiniteProper fInf) (hfInf_bdd : IsRealBoundedBelow fInf)
    (h1 : ConvergesCond1 f fInf) (h2 : ConvergesCond2 f fInf) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ epsMinimaSet (f n) (ε / 4),
      Metric.infDist x (epsMinimaSet fInf ε) ≤ ε / 2 := by
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  let m : ℝ := (⨅ y, fInf y).toReal
  have hm : (m : EReal) = ⨅ y, fInf y := coe_toReal_iInf hfInf_prop hfInf_bdd
  have h_inf_lim : Tendsto (fun n ↦ ⨅ y, f n y) atTop (𝓝 (⨅ y, fInf y)) :=
    tendsto_iInf_of_convergesCond hfInf_prop hfInf_bdd h1 h2
  have h_inf_lt : ∀ᶠ n in atTop, ⨅ y, f n y < (⨅ y, fInf y) + (δ : EReal) :=
    h_inf_lim (Iio_mem_nhds (ereal_lt_add_coe_of_ne_top
      hfInf_prop.iInf_ne_top hfInf_bdd.iInf_ne_bot hδ))
  obtain ⟨N₂, hN₂⟩ := h2 δ hδ
  have h_ev_c2 : ∀ᶠ n in atTop, ∀ y : X, closedBallInf fInf δ y - (δ : EReal) ≤ f n y :=
    eventually_atTop.mpr ⟨N₂, fun n hn ↦ hN₂ n hn⟩
  filter_upwards [h_inf_lt, h_ev_c2] with n hn_inf hn_c2 x hx
  rw [mem_epsMinimaSet] at hx
  have h_shift : closedBallInf fInf δ x ≤ f n x + (δ : EReal) :=
    (ereal_sub_coe_le_iff δ).mp (hn_c2 x)
  have hx_bound : closedBallInf fInf δ x ≤ (⨅ y, fInf y) + ((3 * δ : ℝ) : EReal) := by
    calc
      closedBallInf fInf δ x ≤ f n x + (δ : EReal) := h_shift
      _ ≤ (⨅ y, f n y) + (δ : EReal) + (δ : EReal) := add_le_add hx le_rfl
      _ ≤ ((m + δ : ℝ) : EReal) + (δ : EReal) + (δ : EReal) := by
        refine add_le_add (add_le_add ?_ le_rfl) le_rfl
        rw [EReal.coe_add, hm]
        exact hn_inf.le
      _ = (⨅ y, fInf y) + ((3 * δ : ℝ) : EReal) := by
        rw [← hm, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]
        congr 1
        ring
  have hx_cb : x ∈ epsMinimaSet (closedBallInf fInf δ) (3 * δ) := by
    rw [mem_epsMinimaSet, iInf_closedBallInf fInf hδ.le]
    exact hx_bound
  have h3d : 3 * δ < ε := by
    dsimp [δ]
    linarith
  have h_le_diam := infDist_epsMinimaSet_le_of_mem_closedBallInf hfInf_prop hfInf_bdd
    hδ.le h3d hx_cb
  exact h_le_diam.trans (by dsimp [δ]; linarith)

/-- Extended-diameter bound for tail unions of `(ε / 4)`-minimizers: for every `ε > 0`,
eventually `Metric.ediam (⋃ k ≥ n, epsMinimaSet (f k) (ε / 4)) ≤ Metric.ediam (epsMinimaSet fInf
ε) + ENNReal.ofReal ε`. -/
theorem eventually_ediam_biUnion_epsMinimaSet_le {f : ℕ → X → EReal} {fInf : X → EReal}
    (hfInf_prop : IsFiniteProper fInf) (hfInf_bdd : IsRealBoundedBelow fInf)
    (h1 : ConvergesCond1 f fInf) (h2 : ConvergesCond2 f fInf) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      Metric.ediam (⋃ (k : ℕ) (_ : n ≤ k), epsMinimaSet (f k) (ε / 4)) ≤
        Metric.ediam (epsMinimaSet fInf ε) + ENNReal.ofReal ε := by
  have hne : (epsMinimaSet fInf ε).Nonempty := epsMinimaSet_nonempty hfInf_prop hfInf_bdd hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_infDist_epsMinimaSet_le hfInf_prop hfInf_bdd
    h1 h2 hε)
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ Metric.ediam_le fun x hx y hy ↦ ?_⟩
  simp only [mem_iUnion, exists_prop] at hx hy
  obtain ⟨k, hnk, hxk⟩ := hx
  obtain ⟨j, hnj, hyj⟩ := hy
  have hdx : Metric.infDist x (epsMinimaSet fInf ε) ≤ ε / 2 :=
    hN k (hn.trans hnk) x hxk
  have hdy : Metric.infDist y (epsMinimaSet fInf ε) ≤ ε / 2 :=
    hN j (hn.trans hnj) y hyj
  have h_edist : edist x y ≤ Metric.infEDist x (epsMinimaSet fInf ε) +
      Metric.ediam (epsMinimaSet fInf ε) + Metric.infEDist y (epsMinimaSet fInf ε) := by
    have hinfx_ne : Metric.infEDist x (epsMinimaSet fInf ε) ≠ ⊤ := Metric.infEDist_ne_top hne
    have hinfy_ne : Metric.infEDist y (epsMinimaSet fInf ε) ≠ ⊤ := Metric.infEDist_ne_top hne
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    have hδ_pos : (0 : ENNReal) < δ := ENNReal.coe_pos.mpr hδ
    have hδ2 : (0 : ENNReal) < (δ : ENNReal) / 2 := ENNReal.half_pos hδ_pos.ne'
    have hlt_x : Metric.infEDist x (epsMinimaSet fInf ε) <
        Metric.infEDist x (epsMinimaSet fInf ε) + (δ : ENNReal) / 2 :=
      ENNReal.lt_add_right hinfx_ne hδ2.ne'
    have hlt_y : Metric.infEDist y (epsMinimaSet fInf ε) <
        Metric.infEDist y (epsMinimaSet fInf ε) + (δ : ENNReal) / 2 :=
      ENNReal.lt_add_right hinfy_ne hδ2.ne'
    obtain ⟨ux, hux_mem, hux_d⟩ := Metric.infEDist_lt_iff.mp hlt_x
    obtain ⟨uy, huy_mem, huy_d⟩ := Metric.infEDist_lt_iff.mp hlt_y
    calc
      edist x y ≤ edist x ux + edist ux uy + edist uy y := edist_triangle4 x ux uy y
      _ ≤ (Metric.infEDist x (epsMinimaSet fInf ε) + (δ : ENNReal) / 2) +
            Metric.ediam (epsMinimaSet fInf ε) +
            (Metric.infEDist y (epsMinimaSet fInf ε) + (δ : ENNReal) / 2) := by
          refine add_le_add (add_le_add hux_d.le (Metric.edist_le_ediam_of_mem hux_mem huy_mem)) ?_
          rw [edist_comm]
          exact huy_d.le
      _ = Metric.infEDist x (epsMinimaSet fInf ε) + Metric.ediam (epsMinimaSet fInf ε) +
            Metric.infEDist y (epsMinimaSet fInf ε) + ((δ : ENNReal) / 2 + (δ : ENNReal) / 2) := by
          ac_rfl
      _ = Metric.infEDist x (epsMinimaSet fInf ε) + Metric.ediam (epsMinimaSet fInf ε) +
            Metric.infEDist y (epsMinimaSet fInf ε) + (δ : ENNReal) := by
          rw [ENNReal.add_halves]
  have h_ix : Metric.infEDist x (epsMinimaSet fInf ε) ≤ ENNReal.ofReal (ε / 2) := by
    have hne_top : Metric.infEDist x (epsMinimaSet fInf ε) ≠ ⊤ := Metric.infEDist_ne_top hne
    rw [← ENNReal.ofReal_toReal hne_top]
    exact ENNReal.ofReal_le_ofReal hdx
  have h_iy : Metric.infEDist y (epsMinimaSet fInf ε) ≤ ENNReal.ofReal (ε / 2) := by
    have hne_top : Metric.infEDist y (epsMinimaSet fInf ε) ≠ ⊤ := Metric.infEDist_ne_top hne
    rw [← ENNReal.ofReal_toReal hne_top]
    exact ENNReal.ofReal_le_ofReal hdy
  calc
    edist x y ≤ ENNReal.ofReal (ε / 2) + Metric.ediam (epsMinimaSet fInf ε) +
        ENNReal.ofReal (ε / 2) :=
      h_edist.trans (add_le_add (add_le_add h_ix le_rfl) h_iy)
    _ = Metric.ediam (epsMinimaSet fInf ε) + (ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2)) := by
      ac_rfl
    _ = Metric.ediam (epsMinimaSet fInf ε) + ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- Real-valued limit form for tail unions of `(ε / 4)`-minimizers: when `epsMinimaSet fInf ε`
is bounded, `n ↦ Metric.diam (⋃ k ≥ n, epsMinimaSet (f k) (ε / 4))` converges monotonically from
above to its infimum bounded by `Metric.diam (epsMinimaSet fInf ε) + ε`. -/
theorem tendsto_diam_biUnion_epsMinimaSet_le {f : ℕ → X → EReal} {fInf : X → EReal}
    (hfInf_prop : IsFiniteProper fInf) (hfInf_bdd : IsRealBoundedBelow fInf)
    (h1 : ConvergesCond1 f fInf) (h2 : ConvergesCond2 f fInf) {ε : ℝ} (hε : 0 < ε)
    (hbdd : Bornology.IsBounded (epsMinimaSet fInf ε)) :
    ∃ L : ℝ, L ≤ Metric.diam (epsMinimaSet fInf ε) + ε ∧
      Tendsto (fun n ↦ Metric.diam (⋃ (k : ℕ) (_ : n ≤ k), epsMinimaSet (f k) (ε / 4)))
        atTop (𝓝 L) := by
  let S : ℕ → Set X := fun n ↦ ⋃ (k : ℕ) (_ : n ≤ k), epsMinimaSet (f k) (ε / 4)
  have h_ev := eventually_ediam_biUnion_epsMinimaSet_le hfInf_prop hfInf_bdd h1 h2 hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp h_ev
  have h_ediam_inf_lt : Metric.ediam (epsMinimaSet fInf ε) < ⊤ :=
    lt_top_iff_ne_top.mpr (Metric.isBounded_iff_ediam_ne_top.mp hbdd)
  have hS_ne_top : ∀ n ≥ N, Metric.ediam (S n) ≠ ⊤ := by
    intro n hn
    have hle : Metric.ediam (S n) ≤ Metric.ediam (epsMinimaSet fInf ε) + ENNReal.ofReal ε := hN n hn
    exact (hle.trans_lt (ENNReal.add_lt_top.mpr ⟨h_ediam_inf_lt, ENNReal.ofReal_lt_top⟩)).ne
  have h_anti_tail : ∀ m n : ℕ, N ≤ m → m ≤ n → Metric.diam (S n) ≤ Metric.diam (S m) := by
    intro m n hm hmn
    refine Metric.diam_mono ?_ (Metric.isBounded_iff_ediam_ne_top.mpr (hS_ne_top m hm))
    intro x hx
    simp only [S, mem_iUnion, exists_prop] at hx ⊢
    obtain ⟨k, hnk, hxk⟩ := hx
    exact ⟨k, hmn.trans hnk, hxk⟩
  have h_bdd_below : BddBelow (range fun k : ℕ ↦ Metric.diam (S (k + N))) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact Metric.diam_nonneg⟩
  have h_anti_shift : Antitone fun k : ℕ ↦ Metric.diam (S (k + N)) :=
    antitone_nat_of_succ_le fun k ↦ h_anti_tail (k + N) (k + 1 + N) (by omega) (by omega)
  have h_lim_shift :
      Tendsto (fun k : ℕ ↦ Metric.diam (S (k + N))) atTop
        (𝓝 (⨅ k : ℕ, Metric.diam (S (k + N)))) :=
    tendsto_atTop_ciInf h_anti_shift h_bdd_below
  have h_lim : Tendsto (fun n : ℕ ↦ Metric.diam (S n)) atTop
      (𝓝 (⨅ k : ℕ, Metric.diam (S (k + N)))) :=
    (tendsto_add_atTop_iff_nat N).mp h_lim_shift
  refine ⟨⨅ k : ℕ, Metric.diam (S (k + N)), ?_, h_lim⟩
  refine (ciInf_le h_bdd_below 0).trans ?_
  have hN0 : Metric.ediam (S (0 + N)) ≤
      Metric.ediam (epsMinimaSet fInf ε) + ENNReal.ofReal ε := by
    simpa using hN N le_rfl
  calc
    Metric.diam (S (0 + N)) = (Metric.ediam (S (0 + N))).toReal := rfl
    _ ≤ (Metric.ediam (epsMinimaSet fInf ε) + ENNReal.ofReal ε).toReal :=
      ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨h_ediam_inf_lt, ENNReal.ofReal_lt_top⟩).ne hN0
    _ = Metric.diam (epsMinimaSet fInf ε) + ε := by
      rw [ENNReal.toReal_add h_ediam_inf_lt.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le]
      rfl

end Lemma23

section StrongMinimumCriterion

/-- Forward direction of the strong-minimum diameter criterion: if `f : X → EReal` is finitely
proper, real-bounded below, and attains a strong minimum at `x₀`, then
`Metric.ediam (epsMinimaSet f ε) → 0` as `ε → 0⁺`. -/
theorem tendsto_ediam_epsMinimaSet_of_isStrongMinAt {X : Type*} [PseudoMetricSpace X]
    {f : X → EReal} {x₀ : X} (hf_prop : IsFiniteProper f) (hf_bdd : IsRealBoundedBelow f)
    (hstrong : IsStrongMinAt f x₀) :
    Tendsto (fun ε ↦ Metric.ediam (epsMinimaSet f ε)) (𝓝[>] 0) (𝓝 0) := by
  let m : ℝ := (⨅ y, f y).toReal
  have hm : (m : EReal) = ⨅ y, f y := coe_toReal_iInf hf_prop hf_bdd
  have h_small : ∀ r : ℝ, 0 < r → ∃ δ : ℝ, 0 < δ ∧
      Metric.ediam (epsMinimaSet f δ) ≤ ENNReal.ofReal r := by
    intro r hr
    by_contra hnot
    push Not at hnot
    have h_pair : ∀ n : ℕ, ∃ x ∈ epsMinimaSet f (1 / ((n : ℝ) + 1)), r / 2 < dist x x₀ := by
      intro n
      have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hgt := hnot (1 / ((n : ℝ) + 1)) hn_pos
      have h_exists : ∃ y ∈ epsMinimaSet f (1 / ((n : ℝ) + 1)),
          ∃ z ∈ epsMinimaSet f (1 / ((n : ℝ) + 1)), ENNReal.ofReal r < edist y z := by
        by_contra hle
        push Not at hle
        exact hgt.not_ge (Metric.ediam_le hle)
      obtain ⟨y, hy, z, hz, hyz⟩ := h_exists
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le] at hyz
      have htri : r < dist y x₀ + dist z x₀ := hyz.trans_le (by
        rw [dist_comm z x₀]
        exact dist_triangle y x₀ z)
      by_cases hy_le : dist y x₀ ≤ r / 2
      · exact ⟨z, hz, by linarith⟩
      · exact ⟨y, hy, lt_of_not_ge hy_le⟩
    choose u hu_mem hu_dist using h_pair
    have hu_min : IsMinimizingSeq f u := by
      rw [isMinimizingSeq_iff, tendsto_order]
      refine ⟨fun a ha ↦ Eventually.of_forall fun n ↦ ha.trans_le (iInf_le f (u n)),
        fun b hb ↦ ?_⟩
      obtain ⟨s, hs_lt, hsb⟩ := EReal.lt_iff_exists_real_btwn.mp (hm.symm ▸ hb)
      rw [EReal.coe_lt_coe_iff] at hs_lt
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hs_lt)
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have h_inv : 1 / ((n : ℝ) + 1) < s - m := by
        have hle_n : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
        exact hle_n.trans_lt hN
      have h_mem := hu_mem n
      rw [mem_epsMinimaSet, ← hm, ← EReal.coe_add] at h_mem
      have h_lt : ((m + 1 / ((n : ℝ) + 1) : ℝ) : EReal) < (s : EReal) :=
        EReal.coe_lt_coe_iff.mpr (by linarith)
      exact (h_mem.trans_lt h_lt).trans hsb
    have hu_lim : Tendsto u atTop (𝓝 x₀) := hstrong.tendsto_of_isMinimizingSeq hu_min
    have h_ev := hu_lim (Metric.ball_mem_nhds x₀ (half_pos hr))
    obtain ⟨N, hN⟩ := eventually_atTop.mp h_ev
    have h1 := hu_dist N
    have h2 : dist (u N) x₀ < r / 2 := Metric.mem_ball.mp (hN N le_rfl)
    linarith
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · exact Eventually.of_forall fun _ ↦ le_top
  · let r : ℝ := ε.toReal
    have hr : 0 < r := ENNReal.toReal_pos hε.ne' hε_top
    obtain ⟨δ, hδ_pos, hδ_diam⟩ := h_small r hr
    rw [eventually_nhdsWithin_iff]
    refine Filter.Eventually.mono (Iio_mem_nhds hδ_pos) fun t ht_lt _ ↦ ?_
    have hmono : epsMinimaSet f t ⊆ epsMinimaSet f δ := epsMinimaSet_mono ht_lt.le
    refine (Metric.ediam_mono hmono).trans (hδ_diam.trans ?_)
    exact (ENNReal.ofReal_toReal hε_top).le

/-- Converse of the strong-minimum diameter criterion in countable sequence form: on a complete
metric space, if `f` is finitely proper, real-bounded below, and lower semicontinuous, and for
every `n : ℕ` there exists `t > 0` with `Metric.ediam (epsMinimaSet f t) < 1 / (n + 1)`, then
`f` attains a strong minimum at some point `x₀ : X`. -/
theorem exists_isStrongMinAt_of_forall_exists_ediam_epsMinimaSet_lt
    {X : Type*} [MetricSpace X] [CompleteSpace X] {f : X → EReal}
    (hf_prop : IsFiniteProper f) (hf_bdd : IsRealBoundedBelow f) (hf_lsc : LowerSemicontinuous f)
    (h_diam : ∀ n : ℕ, ∃ t : ℝ, 0 < t ∧
      Metric.ediam (epsMinimaSet f t) < ENNReal.ofReal (1 / ((n : ℝ) + 1))) :
    ∃ x₀ : X, IsStrongMinAt f x₀ := by
  choose t ht_pos ht_diam using h_diam
  let r : ℕ → ℝ := fun n ↦
    Nat.recOn n (min (t 0) 1) fun k rk ↦ min rk (min (t (k + 1)) (1 / ((k : ℝ) + 2)))
  have hr_pos : ∀ n : ℕ, 0 < r n := by
    intro n
    induction n with
    | zero => exact lt_min (ht_pos 0) one_pos
    | succ k hk => exact lt_min hk (lt_min (ht_pos (k + 1)) (by positivity))
  have hr_anti : Antitone r :=
    antitone_nat_of_succ_le fun _ ↦ min_le_left _ _
  have hr_le_t : ∀ n : ℕ, r n ≤ t n := by
    intro n
    cases n with
    | zero => exact min_le_left _ _
    | succ k => exact (min_le_right _ _).trans (min_le_left _ _)
  have hr_le_inv : ∀ n : ℕ, r n ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    cases n with
    | zero =>
      simp only [Nat.cast_zero, zero_add, div_one]
      exact min_le_right _ _
    | succ k =>
      refine (min_le_right _ _).trans ((min_le_right _ _).trans_eq ?_)
      push_cast
      ring
  let S : ℕ → Set X := fun n ↦ epsMinimaSet f (r n)
  have hS_closed : ∀ n : ℕ, IsClosed (S n) := fun n ↦ isClosed_epsMinimaSet hf_lsc (r n)
  have hS_ediam_lt : ∀ n : ℕ, Metric.ediam (S n) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n ↦
    (Metric.ediam_mono (epsMinimaSet_mono (hr_le_t n))).trans_lt (ht_diam n)
  have hS_bounded : ∀ n : ℕ, Bornology.IsBounded (S n) := fun n ↦
    Metric.isBounded_iff_ediam_ne_top.mpr (lt_trans (hS_ediam_lt n) ENNReal.ofReal_lt_top).ne
  have hS_inter_ne : ∀ N : ℕ, (⋂ n ≤ N, S n).Nonempty := by
    intro N
    obtain ⟨x, hx⟩ := epsMinimaSet_nonempty hf_prop hf_bdd (hr_pos N)
    refine ⟨x, mem_iInter₂.mpr fun n hn ↦ ?_⟩
    exact epsMinimaSet_mono (hr_anti hn) hx
  have hS_diam_tendsto : Tendsto (fun n ↦ Metric.diam (S n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ Metric.diam_nonneg) fun n ↦ ?_
    have hle : Metric.ediam (S n) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := (hS_ediam_lt n).le
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle
  obtain ⟨x₀, hx₀⟩ := Metric.nonempty_iInter_of_nonempty_biInter hS_closed hS_bounded
    hS_inter_ne hS_diam_tendsto
  rw [mem_iInter] at hx₀
  have h_min : IsMinOn f univ x₀ := by
    intro y _
    refine le_trans ?_ (iInf_le f y)
    let m : ℝ := (⨅ z, f z).toReal
    have hm : (m : EReal) = ⨅ z, f z := coe_toReal_iInf hf_prop hf_bdd
    have hfx₀_le : ∀ n : ℕ, f x₀ ≤ ((m + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
      intro n
      have h1 := (mem_epsMinimaSet (f := f) (ε := r n) (x := x₀)).mp (hx₀ n)
      refine h1.trans ?_
      rw [← hm, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith [hr_le_inv n]
    have hfx₀_top : f x₀ ≠ ⊤ := by
      intro htop
      have h0 := hfx₀_le 0
      rw [htop, top_le_iff] at h0
      exact EReal.coe_ne_top _ h0
    have hfx₀_coe : ((f x₀).toReal : EReal) = f x₀ := EReal.coe_toReal hfx₀_top (hf_bdd.ne_bot x₀)
    rw [← hfx₀_coe, ← hm, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    have h0 := hfx₀_le N
    rw [← hfx₀_coe, EReal.coe_le_coe_iff] at h0
    linarith
  refine ⟨x₀, ?_⟩
  rw [isStrongMinAt_iff_of_t1Space]
  refine ⟨h_min, fun u hu ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  have hS_ediam : Metric.ediam (S N) < ENNReal.ofReal ε :=
    (hS_ediam_lt N).trans ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hN)
  have hlt_inf := ereal_lt_add_coe_of_ne_top hf_prop.iInf_ne_top hf_bdd.iInf_ne_bot (hr_pos N)
  have hu_lt := hu (Iio_mem_nhds hlt_inf)
  obtain ⟨K, hK⟩ := eventually_atTop.mp hu_lt
  refine ⟨K, fun k hk ↦ ?_⟩
  have huk_mem : u k ∈ S N := mem_epsMinimaSet.mpr (hK k hk).le
  have hx₀_mem : x₀ ∈ S N := hx₀ N
  have hed : edist (u k) x₀ ≤ Metric.ediam (S N) := Metric.edist_le_ediam_of_mem huk_mem hx₀_mem
  have h_lt_ofReal : edist (u k) x₀ < ENNReal.ofReal ε := hed.trans_lt hS_ediam
  rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (dist_nonneg (x := u k) (y := x₀))]
    at h_lt_ofReal

/-- Equivalence between `tendsto_ediam_epsMinimaSet_of_isStrongMinAt` criterion and the
countable sequence diameter condition. -/
theorem forall_exists_ediam_epsMinimaSet_lt_of_isStrongMinAt {X : Type*} [PseudoMetricSpace X]
    {f : X → EReal} {x₀ : X} (hf_prop : IsFiniteProper f) (hf_bdd : IsRealBoundedBelow f)
    (hstrong : IsStrongMinAt f x₀) :
    ∀ n : ℕ, ∃ t : ℝ, 0 < t ∧
      Metric.ediam (epsMinimaSet f t) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
  have htend := tendsto_ediam_epsMinimaSet_of_isStrongMinAt hf_prop hf_bdd hstrong
  intro n
  have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have h_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Metric.ediam (epsMinimaSet f t) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
    htend (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hn_pos))
  rw [eventually_nhdsWithin_iff] at h_ev
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.mem_nhds_iff.mp h_ev
  refine ⟨δ / 2, half_pos hδ, hδ_lt ?_ (half_pos hδ)⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
  linarith

/-- Converse of the strong-minimum diameter criterion in filter form: on a complete metric space,
if `f` is finitely proper, real-bounded below, and lower semicontinuous, and
`Metric.ediam (epsMinimaSet f ε) → 0` as `ε → 0⁺`, then `f` attains a strong minimum. -/
theorem exists_isStrongMinAt_of_tendsto_ediam_epsMinimaSet
    {X : Type*} [MetricSpace X] [CompleteSpace X] {f : X → EReal}
    (hf_prop : IsFiniteProper f) (hf_bdd : IsRealBoundedBelow f) (hf_lsc : LowerSemicontinuous f)
    (htend : Tendsto (fun ε ↦ Metric.ediam (epsMinimaSet f ε)) (𝓝[>] 0) (𝓝 0)) :
    ∃ x₀ : X, IsStrongMinAt f x₀ := by
  refine exists_isStrongMinAt_of_forall_exists_ediam_epsMinimaSet_lt hf_prop hf_bdd hf_lsc
    fun n ↦ ?_
  have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have h_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Metric.ediam (epsMinimaSet f t) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
    htend (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hn_pos))
  rw [eventually_nhdsWithin_iff] at h_ev
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.mem_nhds_iff.mp h_ev
  refine ⟨δ / 2, half_pos hδ, hδ_lt ?_ (half_pos hδ)⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
  linarith

end StrongMinimumCriterion

section Lemma24

variable {X : Type*} [PseudoMetricSpace X]

/-- Convergence of strong minima and optimal values: under `ConvergesCond1` and `ConvergesCond2`,
if `fInf` is finitely proper and real-bounded below, `f n` attains a strong minimum at `x n`, and
`fInf` attains a strong minimum at `xInf`, then `x n → xInf` and `f n (x n) → fInf xInf`. -/
theorem tendsto_strongMin_of_convergesCond {f : ℕ → X → EReal} {fInf : X → EReal}
    (hfInf_prop : IsFiniteProper fInf) (hfInf_bdd : IsRealBoundedBelow fInf)
    (h1 : ConvergesCond1 f fInf) (h2 : ConvergesCond2 f fInf)
    {x : ℕ → X} {xInf : X}
    (hstrong_n : ∀ n : ℕ, IsStrongMinAt (f n) (x n))
    (hstrong_inf : IsStrongMinAt fInf xInf) :
    Tendsto x atTop (𝓝 xInf) ∧ Tendsto (fun n ↦ f n (x n)) atTop (𝓝 (fInf xInf)) := by
  have hval : Tendsto (fun n ↦ f n (x n)) atTop (𝓝 (fInf xInf)) := by
    have hinf_lim := tendsto_iInf_of_convergesCond hfInf_prop hfInf_bdd h1 h2
    have hfn_eq : (fun n ↦ f n (x n)) = (fun n ↦ ⨅ y, f n y) :=
      funext fun n ↦ (hstrong_n n).iInf_eq.symm
    rw [hfn_eq, ← hstrong_inf.iInf_eq]
    exact hinf_lim
  refine ⟨?_, hval⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htend_diam := tendsto_ediam_epsMinimaSet_of_isStrongMinAt hfInf_prop hfInf_bdd hstrong_inf
  have h_ball : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Metric.ediam (epsMinimaSet fInf δ) < ENNReal.ofReal (ε / 2) :=
    htend_diam (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hε)))
  have h_small : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < ε / 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hε))
  obtain ⟨δ, ⟨hδ_diam, hδ_lt⟩, hδ_pos⟩ :=
    ((h_ball.and h_small).and eventually_mem_nhdsWithin).exists
  have hδ : 0 < δ := hδ_pos
  have h_ev_dist := eventually_infDist_epsMinimaSet_le hfInf_prop hfInf_bdd h1 h2 hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp h_ev_dist
  refine ⟨N, fun k hk ↦ ?_⟩
  have hxk_mem : x k ∈ epsMinimaSet (f k) (δ / 4) :=
    mem_epsMinimaSet_of_isMinOn (hstrong_n k).isMinOn (by positivity)
  have hdist_le : Metric.infDist (x k) (epsMinimaSet fInf δ) ≤ δ / 2 :=
    hN k hk (x k) hxk_mem
  have hne : (epsMinimaSet fInf δ).Nonempty := ⟨xInf, mem_epsMinimaSet_of_isMinOn
    hstrong_inf.isMinOn hδ.le⟩
  have hinf_ne : Metric.infEDist (x k) (epsMinimaSet fInf δ) ≠ ⊤ := Metric.infEDist_ne_top hne
  have hxInf_mem : xInf ∈ epsMinimaSet fInf δ :=
    mem_epsMinimaSet_of_isMinOn hstrong_inf.isMinOn hδ.le
  have hed_le : edist (x k) xInf ≤ Metric.infEDist (x k) (epsMinimaSet fInf δ) +
      Metric.ediam (epsMinimaSet fInf δ) :=
    Metric.edist_le_infEDist_add_ediam hxInf_mem
  have h_ix_le : Metric.infEDist (x k) (epsMinimaSet fInf δ) ≤ ENNReal.ofReal (δ / 2) := by
    rw [← ENNReal.ofReal_toReal hinf_ne]
    exact ENNReal.ofReal_le_ofReal hdist_le
  have hed_lt : edist (x k) xInf < ENNReal.ofReal ε := by
    calc
      edist (x k) xInf ≤ ENNReal.ofReal (δ / 2) + Metric.ediam (epsMinimaSet fInf δ) :=
        hed_le.trans (add_le_add h_ix_le le_rfl)
      _ < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (ε / 2) :=
        ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hδ_diam
      _ = ENNReal.ofReal (δ / 2 + ε / 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ < ENNReal.ofReal ε := by
        rw [ENNReal.ofReal_lt_ofReal_iff hε]
        linarith
  rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (dist_nonneg (x := x k) (y := xInf))]
    at hed_lt

end Lemma24

section Lemma25

variable {X : Type*} [PseudoMetricSpace X]

/-- Stability of `ConvergesCond2` under addition of a uniformly continuous real function. -/
theorem ConvergesCond2.add_real_of_uniformContinuous {f : ℕ → X → EReal} {fInf : X → EReal}
    {g : X → ℝ} (hg_uc : UniformContinuous g)
    (h2 : ConvergesCond2 f fInf) :
    ConvergesCond2 (fun n x ↦ f n x + (g x : EReal)) (fun x ↦ fInf x + (g x : EReal)) := by
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuous_iff.mp hg_uc (ε / 2) (half_pos hε)
  let δ : ℝ := min (δ₀ / 2) (ε / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (by positivity)
  have hδ_lt_δ₀ : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
  have hδ_lt_ε : δ < ε := (min_le_right _ _).trans_lt (by linarith)
  have hg_ball : ∀ x y : X, dist y x ≤ δ → g y ≤ g x + ε / 2 := by
    intro x y hyx
    have hyx' : dist y x < δ₀ := hyx.trans_lt hδ_lt_δ₀
    have hdist : dist (g y) (g x) < ε / 2 := hδ₀ hyx'
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  obtain ⟨N, hN⟩ := h2 δ hδ_pos
  refine ⟨N, fun n hn x ↦ ?_⟩
  have h_env : closedBallInf (fun y ↦ fInf y + (g y : EReal)) δ x ≤
      closedBallInf fInf δ x + (g x : EReal) + ((ε / 2 : ℝ) : EReal) :=
    closedBallInf_add_real_le fun y hy ↦ hg_ball x y hy
  have h_mono : closedBallInf (fun y ↦ fInf y + (g y : EReal)) ε x ≤
      closedBallInf (fun y ↦ fInf y + (g y : EReal)) δ x :=
    closedBallInf_antitone_radius hδ_lt_ε.le x
  have hfn : closedBallInf fInf δ x + (g x : EReal) - (δ : EReal) ≤ f n x + (g x : EReal) := by
    have h_c2 : closedBallInf fInf δ x ≤ f n x + (δ : EReal) :=
      (ereal_sub_coe_le_iff δ).mp (hN n hn x)
    rw [ereal_sub_coe_le_iff]
    calc
      closedBallInf fInf δ x + (g x : EReal) ≤ (f n x + (δ : EReal)) + (g x : EReal) :=
        add_le_add h_c2 le_rfl
      _ = (f n x + (g x : EReal)) + (δ : EReal) := by
        rw [add_assoc, add_comm (δ : EReal) (g x : EReal), ← add_assoc]
  rw [ereal_sub_coe_le_iff]
  calc
    closedBallInf (fun y ↦ fInf y + (g y : EReal)) ε x ≤
        closedBallInf (fun y ↦ fInf y + (g y : EReal)) δ x := h_mono
    _ ≤ closedBallInf fInf δ x + (g x : EReal) + ((ε / 2 : ℝ) : EReal) := h_env
    _ ≤ (f n x + (g x : EReal) + (δ : EReal)) + ((ε / 2 : ℝ) : EReal) := by
        refine add_le_add ?_ le_rfl
        exact (ereal_sub_coe_le_iff δ).mp hfn
    _ = f n x + (g x : EReal) + ((δ + ε / 2 : ℝ) : EReal) := by
        rw [add_assoc, ← EReal.coe_add]
    _ ≤ f n x + (g x : EReal) + (ε : EReal) := by
        refine add_le_add le_rfl (EReal.coe_le_coe_iff.mpr ?_)
        have hδ_le : δ ≤ ε / 4 := min_le_right _ _
        linarith

end Lemma25

end Papers.arxiv_2310_19749
