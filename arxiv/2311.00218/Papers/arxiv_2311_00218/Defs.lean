module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingding Li, Chao Zhang, "On the solutions
   of nonlocal 1-Laplacian equation with $L^1$-data", arXiv:2311.00218,
   https://arxiv.org/abs/2311.00218, DOI: https://doi.org/10.3934/dcds.2023148. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalPLaplacian.RenormalizedEstimates
public import PaperLib.Analysis.Sobolev.GagliardoWsp
public import TauCeti.Analysis.Sobolev.W1p.Convex

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Definitions and Preliminaries for Nonlocal 1-Laplacian Equations with `L¹`-Data

Core definitions, test-function spaces, extended-real evaluations, and preliminary lemmas for
Dingding Li and Chao Zhang, *On the solutions of nonlocal 1-Laplacian equation with `L¹`-data*
(`arXiv:2311.00218`, Section 1 Definition 1.1 and Section 2), formalized on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2311.00218».interactionNbr`, `Papers.«arxiv-2311.00218».interactionStrip`:
  the unit neighborhood `Ω₀ = Ω + B₁(0)` and interaction strip `A_Ω = (Ω × Ω₀) ∪ (Ω₀ × Ω)`.
* `Papers.«arxiv-2311.00218».IsW1InftyZero`: test-function class `W_0^{1,∞}(Ω)` of bounded
  globally Lipschitz functions vanishing on `Ωᶜ`, with `W_0^{s,p}(Ω)` embedding and
  `TauCeti.W1p` / `C_c^∞(Ω)` bridges.
* `Papers.«arxiv-2311.00218».evalCompactEReal`: continuous zero extension of compactly supported
  functions `S : ℝ → ℝ` to `EReal`, with `W_0^{s,1}(Ω)` closure for `S(u) φ`.
* `Papers.«arxiv-2311.00218».truncFlux`, `Papers.«arxiv-2311.00218».finiteFlux`,
  `Papers.«arxiv-2311.00218».IsNonlocalOneLaplaceSol`: truncated/finite-locus flux functions `Z_k`,
  `Z_∞`, Definition 1.1 (`\label{def1.1}`), and the zero-data witness.
* `Papers.«arxiv-2311.00218».rem_2_2_test_extension`,
  `Papers.«arxiv-2311.00218».lem_2_3_symmTrunc_gap`,
  `Papers.«arxiv-2311.00218».lem_2_4_symmTrunc_energy`: Section 2 preliminaries (`\label{rem2.2}`,
  `\label{lem2.3}`, `\label{lem2.4}`).

## Source correspondence

* `main.tex`:
  * Section 1, `\label{def1.1}` (lines 143–182): `interactionNbr`, `interactionStrip`,
    `truncFlux`, `finiteFlux`, `IsNonlocalOneLaplaceSol`.
  * Section 2, `\label{def2.1}` (lines 235–264): `MeasureTheory.IsRenormalizedFracPLaplaceSol`
    (`def_2_1_iff_isRenormalizedFracPLaplaceSol`), pairing clauses (1)–(3) with the standard
    unit-height truncation-shell decay `[T_{h+1}(u) - T_h(u)]_{W^{s,p}(E)} → 0` implicit in the
    paper's `[ZZ20]` approximation argument (`main.tex:306–337`).
  * Section 2, `\label{rem2.2}` (lines 266–270): `rem_2_2_test_extension`.
  * Section 2, `\label{lem2.3}` (lines 278–297): `lem_2_3_symmTrunc_gap`.
  * Section 2, `\label{lem2.4}` (lines 298–337): `lem_2_4_symmTrunc_energy`.

## Source notes

The minor notation slip in Definition 2.1(2) (`main.tex:248`, writing `|u(x) - u(y)|^{p-1}` instead
of `|u_p(x) - u_p(y)|^{p-1}`) is normalized in `MeasureTheory.IsRenormalizedFracPLaplaceSol`, which
also includes the standard `[ZZ20]`/`[DMOP99]` shell-decay condition
`lim_{h→∞} [T_{h+1} u - T_h u] = 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_00218

open Bornology Filter Function MeasureTheory Metric Module Set TauCeti TauCeti.MeasureTheory
  TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Unit Neighborhood `Ω₀` and Interaction Strip `A_Ω` -/

section DomainStrips

variable {E : Type*} [NormedAddCommGroup E]

/-- The unit neighborhood `Ω₀ := Ω + B₁(0)` around `Ω ⊆ E`. -/
def interactionNbr (Ω : Set E) : Set E :=
  Ω + Metric.ball (0 : E) 1

/-- Definitional unfolding of `interactionNbr`. -/
theorem interactionNbr_def (Ω : Set E) :
    interactionNbr Ω = Ω + Metric.ball (0 : E) 1 := by rfl

/-- Membership characterization for `interactionNbr Ω`: `x ∈ Ω₀ ↔ ∃ y ∈ Ω, ‖x - y‖ < 1`. -/
@[simp, grind =]
theorem mem_interactionNbr {Ω : Set E} {x : E} :
    x ∈ interactionNbr Ω ↔ ∃ y ∈ Ω, ‖x - y‖ < 1 := by
  rw [interactionNbr_def, Set.mem_add]
  constructor
  · rintro ⟨y, hy, v, hv, rfl⟩
    refine ⟨y, hy, ?_⟩
    simpa [mem_ball_zero_iff] using hv
  · rintro ⟨y, hy, hxy⟩
    refine ⟨y, hy, x - y, ?_, add_sub_cancel y x⟩
    simpa [mem_ball_zero_iff] using hxy

/-- `Ω ⊆ interactionNbr Ω`. -/
theorem subset_interactionNbr (Ω : Set E) : Ω ⊆ interactionNbr Ω := fun x hx ↦
  mem_interactionNbr.mpr ⟨x, hx, by simp⟩

/-- `interactionNbr Ω` is open as a union of unit open balls. -/
theorem isOpen_interactionNbr (Ω : Set E) : IsOpen (interactionNbr Ω) := by
  have heq : interactionNbr Ω = ⋃ y ∈ Ω, Metric.ball y 1 := by
    ext x
    simp [mem_interactionNbr, Metric.mem_ball, dist_eq_norm]
  rw [heq]
  exact isOpen_biUnion fun _ _ ↦ isOpen_ball

/-- `interactionNbr Ω` is Borel measurable. -/
theorem measurableSet_interactionNbr [MeasurableSpace E] [OpensMeasurableSpace E]
    (Ω : Set E) : MeasurableSet (interactionNbr Ω) :=
  (isOpen_interactionNbr Ω).measurableSet

/-- If `Ω` is bounded, then `interactionNbr Ω` is bounded. -/
theorem isBounded_interactionNbr {Ω : Set E} (hb : Bornology.IsBounded Ω) :
    Bornology.IsBounded (interactionNbr Ω) := by
  obtain ⟨R, hR⟩ := hb.subset_ball (0 : E)
  refine (isBounded_ball (x := (0 : E)) (r := max R 0 + 1)).subset fun x hx ↦ ?_
  obtain ⟨y, hy, hxy⟩ := mem_interactionNbr.mp hx
  have hyR : ‖y‖ < R := by simpa [mem_ball_zero_iff] using hR hy
  have hx_le : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
    calc ‖x‖ = ‖y + (x - y)‖ := by rw [add_sub_cancel]
      _ ≤ ‖y‖ + ‖x - y‖ := norm_add_le _ _
  exact mem_ball_zero_iff.mpr (by linarith [le_max_left R 0])

/-- Any point `x ∈ Ω` and `y ∉ interactionNbr Ω` are separated by distance `1 ≤ ‖x - y‖`. -/
theorem one_le_norm_sub_of_mem_of_notMem_interactionNbr {Ω : Set E} {x y : E}
    (hx : x ∈ Ω) (hy : y ∉ interactionNbr Ω) : 1 ≤ ‖x - y‖ := by
  by_contra hlt
  rw [not_le] at hlt
  exact hy (mem_interactionNbr.mpr ⟨x, hx, by simpa [norm_sub_rev] using hlt⟩)

/-- The nonlocal interaction strip `A_Ω := (Ω × Ω₀) ∪ (Ω₀ × Ω)` on `E × E`. -/
def interactionStrip (Ω : Set E) : Set (E × E) :=
  (Ω ×ˢ interactionNbr Ω) ∪ (interactionNbr Ω ×ˢ Ω)

/-- Definitional unfolding of `interactionStrip`. -/
theorem interactionStrip_def (Ω : Set E) :
    interactionStrip Ω = (Ω ×ˢ interactionNbr Ω) ∪ (interactionNbr Ω ×ˢ Ω) := by rfl

/-- Membership characterization for `interactionStrip Ω`. -/
@[simp, grind =]
theorem mem_interactionStrip {Ω : Set E} {z : E × E} :
    z ∈ interactionStrip Ω ↔
      (z.1 ∈ Ω ∧ z.2 ∈ interactionNbr Ω) ∨ (z.1 ∈ interactionNbr Ω ∧ z.2 ∈ Ω) := by
  rfl

/-- `interactionStrip Ω ⊆ nonlocalComplement Ω`. -/
theorem interactionStrip_subset_nonlocalComplement (Ω : Set E) :
    interactionStrip Ω ⊆ nonlocalComplement Ω := by
  intro z hz
  rw [mem_interactionStrip] at hz
  rw [mem_nonlocalComplement]
  rcases hz with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact Or.inl h1
  · exact Or.inr h2

/-- Coordinate swap invariance of `interactionStrip Ω`. -/
theorem swap_mem_interactionStrip {Ω : Set E} {z : E × E} :
    z.swap ∈ interactionStrip Ω ↔ z ∈ interactionStrip Ω := by
  simp [mem_interactionStrip, and_comm, or_comm]

/-- Preimage invariance of `interactionStrip Ω` under `Prod.swap`. -/
@[simp]
theorem preimage_swap_interactionStrip (Ω : Set E) :
    Prod.swap ⁻¹' interactionStrip Ω = interactionStrip Ω := by
  ext z; exact swap_mem_interactionStrip

/-- Measurability of `interactionStrip Ω` when `Ω` is measurable. -/
theorem measurableSet_interactionStrip [MeasurableSpace E] [OpensMeasurableSpace E]
    {Ω : Set E} (hΩ : MeasurableSet Ω) : MeasurableSet (interactionStrip Ω) :=
  (hΩ.prod (measurableSet_interactionNbr Ω)).union
    ((measurableSet_interactionNbr Ω).prod hΩ)

/-- If `Ω` is bounded, `interactionStrip Ω` is bounded in `E × E`. -/
theorem isBounded_interactionStrip {Ω : Set E} (hb : Bornology.IsBounded Ω) :
    Bornology.IsBounded (interactionStrip Ω) :=
  (hb.prod (isBounded_interactionNbr hb)).union ((isBounded_interactionNbr hb).prod hb)

/-- Finite product Lebesgue measure of `interactionStrip Ω` when `Ω` is bounded. -/
theorem measure_interactionStrip_lt_top [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Set E} (hb : Bornology.IsBounded Ω) :
    ((volume : Measure E).prod (volume : Measure E)) (interactionStrip Ω) < ⊤ := by
  obtain ⟨R, hR⟩ := (isBounded_interactionNbr hb).subset_ball (0 : E)
  have hsub : interactionStrip Ω ⊆ Metric.ball (0 : E) R ×ˢ Metric.ball (0 : E) R := by
    rintro ⟨x, y⟩ (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · exact ⟨hR (subset_interactionNbr Ω hx), hR hy⟩
    · exact ⟨hR hx, hR (subset_interactionNbr Ω hy)⟩
  refine (measure_mono hsub).trans_lt ?_
  rw [Measure.prod_prod]
  exact ENNReal.mul_lt_top isBounded_ball.measure_lt_top isBounded_ball.measure_lt_top

end DomainStrips

/-! ### 2. Test-Function Class `W_0^{1,∞}(Ω)` and `W_0^{s,p}(Ω)` Embedding -/

section TestSpaceW1InftyZero

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Membership in `W_0^{1,∞}(Ω)`: globally Lipschitz bounded functions on `E` vanishing
everywhere on `Ωᶜ`. -/
def IsW1InftyZero (Ω : Set E) (φ : E → ℝ) : Prop :=
  (∃ L : ℝ≥0, LipschitzWith L φ) ∧ (∃ M : ℝ, ∀ x : E, |φ x| ≤ M) ∧ ∀ x ∈ Ωᶜ, φ x = 0

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Definitional unfolding of `IsW1InftyZero`. -/
theorem isW1InftyZero_def (Ω : Set E) (φ : E → ℝ) :
    IsW1InftyZero Ω φ ↔
      (∃ L : ℝ≥0, LipschitzWith L φ) ∧ (∃ M : ℝ, ∀ x : E, |φ x| ≤ M) ∧
        ∀ x ∈ Ωᶜ, φ x = 0 := Iff.rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Characterization of `IsW1InftyZero`. -/
@[simp, grind =]
theorem isW1InftyZero_iff {Ω : Set E} {φ : E → ℝ} :
    IsW1InftyZero Ω φ ↔
      (∃ L : ℝ≥0, LipschitzWith L φ) ∧ (∃ M : ℝ, ∀ x : E, |φ x| ≤ M) ∧
        ∀ x ∈ Ωᶜ, φ x = 0 := Iff.rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On bounded domains in a nontrivial space, globally Lipschitz functions vanishing on `Ωᶜ`
are automatically bounded and hence belong to `W_0^{1,∞}(Ω)`. -/
theorem isW1InftyZero_of_lipschitzWith_of_isBounded [Nontrivial E] {Ω : Set E}
    (hb : Bornology.IsBounded Ω) {L : ℝ≥0} {φ : E → ℝ} (hL : LipschitzWith L φ)
    (h0 : ∀ x ∈ Ωᶜ, φ x = 0) : IsW1InftyZero Ω φ := by
  refine ⟨⟨L, hL⟩, ?_, h0⟩
  obtain ⟨R, hR⟩ := hb.subset_ball (0 : E)
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : E)
  set y : E := ((max R 1) / ‖y₀‖) • y₀
  have hy_norm : ‖y‖ = max R 1 := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (le_max_of_le_right zero_le_one)
      (norm_nonneg y₀)), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hy₀)]
  have hy_compl : y ∈ Ωᶜ := fun hyΩ ↦ by
    have hlt := mem_ball_zero_iff.mp (hR hyΩ)
    linarith [le_max_left R 1]
  refine ⟨(L : ℝ) * (max R 1 + max R 1), fun x ↦ ?_⟩
  by_cases hx : x ∈ Ω
  · have hxR : ‖x‖ < R := mem_ball_zero_iff.mp (hR hx)
    have hdiff := hL.dist_le_mul x y
    rw [Real.dist_eq, h0 y hy_compl, sub_zero, dist_eq_norm] at hdiff
    refine hdiff.trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
    exact (norm_sub_le x y).trans (by linarith [le_max_left R 1])
  · rw [h0 x hx, abs_zero]
    positivity

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Smooth compactly supported functions `φ ∈ C_c^∞(Ω)` belong to `W_0^{1,∞}(Ω)`. -/
theorem isW1InftyZero_of_contDiff_tsupport_subset {Ω : Set E} {φ : E → ℝ}
    (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ω) :
    IsW1InftyZero Ω φ := by
  have hcomp : IsCompact (tsupport φ) := hφ_cpt
  obtain ⟨M, hM⟩ := hcomp.bddAbove_image (hφ_cd.continuous_fderiv (by simp)).norm.continuousOn
  set L : ℝ≥0 := Real.toNNReal (max M 0)
  have hlip : LipschitzWith L φ := by
    refine lipschitzWith_of_nnNorm_fderiv_le (hφ_cd.differentiable (by simp)) fun x ↦ ?_
    change ‖fderiv ℝ φ x‖ ≤ (L : ℝ)
    by_cases hx : x ∈ tsupport φ
    · exact (hM ⟨x, hx, rfl⟩).trans ((le_max_left M 0).trans (Real.le_coe_toNNReal _))
    · have hzero : fderiv ℝ φ x = 0 := by
        have hev : φ =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        simpa using hev.fderiv_eq
      rw [hzero, norm_zero]
      exact L.coe_nonneg
  obtain ⟨B, hB⟩ := hcomp.bddAbove_image hφ_cd.continuous.abs.continuousOn
  refine ⟨⟨L, hlip⟩, ⟨max B 0, fun x ↦ ?_⟩, fun x hx ↦ image_eq_zero_of_notMem_tsupport
    fun hxt ↦ hx (hφ_sub hxt)⟩
  by_cases hxt : x ∈ tsupport φ
  · exact (hB ⟨x, hxt, rfl⟩).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hxt, abs_zero]
    exact le_max_right _ _

/-- Bridge from `TauCeti.W1p volume ⊤ ∞`: the precise representative of a `W^{1,∞}(E)` function
vanishing on `Ωᶜ` belongs to `IsW1InftyZero Ω`. -/
theorem IsW1InftyZero.of_w1p_preciseRepresentative [Nontrivial E] {Ω : Set E}
    (hb : Bornology.IsBounded Ω) (u : W1p (volume : Measure E) ⊤ ∞)
    (h0 : ∀ x ∈ Ωᶜ, preciseRepresentative (volume : Measure E) (W1p.value u) x = 0) :
    IsW1InftyZero Ω (preciseRepresentative (volume : Measure E) (W1p.value u)) :=
  isW1InftyZero_of_lipschitzWith_of_isBounded hb (W1p.lipschitzWith_preciseRepresentative u) h0

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private def w1InftyKernel (p s : ℝ) (φ : E → ℝ) (z : E × E) : ℝ≥0∞ :=
  ‖φ z.1 - φ z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s)

private lemma measurable_w1InftyKernel {p s : ℝ} {φ : E → ℝ} (hcont : Continuous φ) :
    Measurable (w1InftyKernel p s φ) := by
  have hd := (hcont.comp continuous_fst).sub (hcont.comp continuous_snd)
  exact (hd.measurable.eNorm.pow_const p).div
    ((continuous_fst.sub continuous_snd).measurable.eNorm.pow_const _)

private lemma lintegral_closedBall_w1InftyKernel_le {p s : ℝ} (hp0 : 0 < p) (hs1 : s < 1)
    {L : ℝ≥0} {φ : E → ℝ} (hL : LipschitzWith L φ) (x : E) :
    ∫⁻ y in closedBall x 1, w1InftyKernel p s φ (x, y) ∂volume ≤
      ENNReal.ofReal
        ((L : ℝ) ^ p * (Module.finrank ℝ E * volume.real (ball (0 : E) 1) / (p * (1 - s)))) := by
  have hint_ball := setLIntegral_closedBall_enorm_sub_rpow (E := E) (mu := volume)
    (s := p * (1 - s) - Module.finrank ℝ E)
    (by have : 0 < p * (1 - s) := mul_pos hp0 (sub_pos.mpr hs1); linarith) zero_le_one x
  have hpow_le : ∀ y : E,
      w1InftyKernel p s φ (x, y) ≤
        ‖(L : ℝ)‖ₑ ^ p * ‖x - y‖ₑ ^ (p * (1 - s) - Module.finrank ℝ E) := fun y ↦ by
    by_cases hxy : x = y
    · subst hxy; simp [w1InftyKernel, ENNReal.zero_rpow_of_pos hp0]
    · have hdist : 0 < ‖x - y‖ₑ := eNorm_pos.mpr (sub_ne_zero.mpr hxy)
      have hlt : ‖x - y‖ₑ < ⊤ := eNorm_lt_top
      have hlip : ‖φ x - φ y‖ₑ ≤ ‖(L : ℝ)‖ₑ * ‖x - y‖ₑ := by
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_of_nonneg L.coe_nonneg,
          ← ofReal_norm, ← ENNReal.ofReal_mul L.coe_nonneg]
        exact ENNReal.ofReal_le_ofReal (by
          simpa [Real.dist_eq, dist_eq_norm] using hL.dist_le_mul x y)
      calc w1InftyKernel p s φ (x, y)
          ≤ (‖(L : ℝ)‖ₑ * ‖x - y‖ₑ) ^ p /
              ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) :=
            ENNReal.div_le_div_right (ENNReal.rpow_le_rpow hlip hp0.le) _
        _ = ‖(L : ℝ)‖ₑ ^ p *
              (‖x - y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s)) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, mul_div_assoc]
        _ = ‖(L : ℝ)‖ₑ ^ p * ‖x - y‖ₑ ^ (p * (1 - s) - Module.finrank ℝ E) := by
            congr 1
            rw [div_eq_mul_inv, ← ENNReal.rpow_neg, ← ENNReal.rpow_add _ _ hdist.ne' hlt.ne]
            congr 1; ring
  have hL_eq : ‖(L : ℝ)‖ₑ ^ p = ENNReal.ofReal ((L : ℝ) ^ p) := by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg L.coe_nonneg,
      ENNReal.ofReal_rpow_of_nonneg L.coe_nonneg hp0.le]
  refine (lintegral_mono hpow_le).trans ?_
  rw [lintegral_const_mul _ (by fun_prop), hL_eq, hint_ball]
  have hsum : (Module.finrank ℝ E : ℝ) + (p * (1 - s) - Module.finrank ℝ E) = p * (1 - s) := by
    ring
  rw [hsum, Real.one_rpow, one_div, ← ENNReal.ofReal_mul (Real.rpow_nonneg L.coe_nonneg p)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by rw [div_eq_mul_inv]))

private lemma lintegral_compl_closedBall_rpow_lt_top [Nontrivial E] {p s : ℝ} (hp0 : 0 < p)
    (hs0 : 0 < s) :
    ∫⁻ v in (closedBall (0 : E) (1 / 2))ᶜ,
      ‖v‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + p * s)) ∂volume < ⊤ := by
  have hint :
      IntegrableOn (fun v : E ↦ ‖v‖ ^ (-((Module.finrank ℝ E : ℝ) + p * s)))
        (closedBall (0 : E) (1 / 2))ᶜ (volume : Measure E) :=
    (integrableOn_norm_rpow_compl_closedBall_iff (E := E) (mu := volume) (by norm_num)).mpr (by
      have : 0 < p * s := mul_pos hp0 hs0; linarith)
  have hlt : ∫⁻ v in (closedBall (0 : E) (1 / 2))ᶜ,
      ENNReal.ofReal (‖v‖ ^ (-((Module.finrank ℝ E : ℝ) + p * s))) ∂volume < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact ENNReal.ofReal_lt_top
  refine (lintegral_congr_ae ?_).trans_lt hlt
  filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with v hv
  have hv0 : 0 < ‖v‖ := (by norm_num : (0 : ℝ) < 1 / 2).trans
    (by simpa [mem_closedBall_zero_iff] using hv)
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hv0]

private lemma lintegral_compl_closedBall_w1InftyKernel_le {p s M : ℝ} (hp0 : 0 < p)
    (hM0 : 0 ≤ M) {φ : E → ℝ} (hM : ∀ x : E, |φ x| ≤ M) (x : E) :
    ∫⁻ y in (closedBall x (1 / 2))ᶜ, w1InftyKernel p s φ (x, y) ∂volume ≤
      ‖2 * M‖ₑ ^ p * ∫⁻ v in (closedBall (0 : E) (1 / 2))ᶜ,
        ‖v‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + p * s)) ∂volume := by
  have hbd : ∀ y : E, w1InftyKernel p s φ (x, y) ≤
      ‖2 * M‖ₑ ^ p * ‖x - y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + p * s)) := fun y ↦ by
    have hφ_bd : ‖φ x - φ y‖ₑ ≤ ‖2 * M‖ₑ := by
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (mul_nonneg zero_le_two hM0)]
      exact ENNReal.ofReal_le_ofReal ((abs_sub (φ x) (φ y)).trans (by linarith [hM x, hM y]))
    calc w1InftyKernel p s φ (x, y)
        ≤ ‖2 * M‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) :=
          ENNReal.div_le_div_right (ENNReal.rpow_le_rpow hφ_bd hp0.le) _
      _ = ‖2 * M‖ₑ ^ p * ‖x - y‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + p * s)) := by
          rw [div_eq_mul_inv, ← ENNReal.rpow_neg]
  refine (lintegral_mono hbd).trans ?_
  rw [lintegral_const_mul _ (by fun_prop)]
  refine mul_le_mul_right (le_of_eq ?_) _
  rw [← lintegral_indicator isClosed_closedBall.measurableSet.compl,
    ← lintegral_indicator isClosed_closedBall.measurableSet.compl,
    ← lintegral_sub_left_eq_self (μ := (volume : Measure E))
      ((closedBall (0 : E) (1 / 2))ᶜ.indicator
        fun v ↦ ‖v‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + p * s))) x]
  refine lintegral_congr fun y ↦ ?_
  simp [Set.indicator, dist_eq_norm, norm_sub_rev, add_comm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma w1InftyKernel_le_split {p s : ℝ} (hp0 : 0 < p) {Ω : Set E} {φ : E → ℝ}
    (hcompl : ∀ x ∈ Ωᶜ, φ x = 0) (z : E × E) :
    w1InftyKernel p s φ z ≤
      {z : E × E | z.1 ∈ interactionNbr Ω ∧ ‖z.1 - z.2‖ ≤ 1}.indicator (w1InftyKernel p s φ) z +
      {z : E × E | z.1 ∈ Ω ∧ 1 / 2 < ‖z.1 - z.2‖}.indicator (w1InftyKernel p s φ) z +
      {z : E × E | z.2 ∈ Ω ∧ 1 / 2 < ‖z.1 - z.2‖}.indicator (w1InftyKernel p s φ) z := by
  rcases z with ⟨x, y⟩
  by_cases hdist : ‖x - y‖ < 1
  · by_cases hxΩ : x ∈ Ω
    · have h1 : (x, y) ∈ {z : E × E | z.1 ∈ interactionNbr Ω ∧ ‖z.1 - z.2‖ ≤ 1} :=
        ⟨subset_interactionNbr Ω hxΩ, hdist.le⟩
      refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_ (by positivity)) (by positivity)
      rw [indicator_of_mem h1]
    · by_cases hyΩ : y ∈ Ω
      · have h1 : (x, y) ∈ {z : E × E | z.1 ∈ interactionNbr Ω ∧ ‖z.1 - z.2‖ ≤ 1} :=
          ⟨mem_interactionNbr.mpr ⟨y, hyΩ, hdist⟩, hdist.le⟩
        refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_ (by positivity)) (by positivity)
        rw [indicator_of_mem h1]
      · simp [w1InftyKernel, hcompl x hxΩ, hcompl y hyΩ, ENNReal.zero_rpow_of_pos hp0]
  · rw [not_lt] at hdist
    by_cases hxΩ : x ∈ Ω
    · have h2 : (x, y) ∈ {z : E × E | z.1 ∈ Ω ∧ 1 / 2 < ‖z.1 - z.2‖} := ⟨hxΩ, by linarith⟩
      refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) ?_) (by positivity)
      rw [indicator_of_mem h2]
    · by_cases hyΩ : y ∈ Ω
      · have h3 : (x, y) ∈ {z : E × E | z.2 ∈ Ω ∧ 1 / 2 < ‖z.1 - z.2‖} := ⟨hyΩ, by linarith⟩
        refine le_add_of_nonneg_of_le (by positivity) ?_
        rw [indicator_of_mem h3]
      · simp [w1InftyKernel, hcompl x hxΩ, hcompl y hyΩ, ENNReal.zero_rpow_of_pos hp0]

private lemma w1InftyKernel_near_prod_lt_top {p s : ℝ} (hp0 : 0 < p) (hs1 : s < 1)
    {Ω : Set E} (hb : Bornology.IsBounded Ω) {L : ℝ≥0} {φ : E → ℝ} (hL : LipschitzWith L φ)
    (hm : Measurable (w1InftyKernel p s φ)) :
    ∫⁻ z : E × E,
        {z : E × E | z.1 ∈ interactionNbr Ω ∧ ‖z.1 - z.2‖ ≤ 1}.indicator
          (w1InftyKernel p s φ) z ∂((volume : Measure E).prod volume) < ⊤ := by
  have hms : MeasurableSet {z : E × E | z.1 ∈ interactionNbr Ω ∧ ‖z.1 - z.2‖ ≤ 1} :=
    (measurable_fst (measurableSet_interactionNbr Ω)).inter
      (measurableSet_le (continuous_fst.sub continuous_snd).norm.measurable measurable_const)
  rw [lintegral_prod _ (hm.indicator hms).aemeasurable]
  set C : ℝ≥0∞ := ENNReal.ofReal
    ((L : ℝ) ^ p * (Module.finrank ℝ E * volume.real (ball (0 : E) 1) / (p * (1 - s))))
  calc ∫⁻ x : E, ∫⁻ y : E,
          {z : E × E | z.1 ∈ interactionNbr Ω ∧ ‖z.1 - z.2‖ ≤ 1}.indicator
            (w1InftyKernel p s φ) (x, y) ∂volume ∂volume
      ≤ ∫⁻ x in interactionNbr Ω, C ∂volume := by
        rw [← lintegral_indicator (measurableSet_interactionNbr Ω)]
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : x ∈ interactionNbr Ω
        · rw [indicator_of_mem hx]
          have hsub : (fun y : E ↦
              {z : E × E | z.1 ∈ interactionNbr Ω ∧ ‖z.1 - z.2‖ ≤ 1}.indicator
                (w1InftyKernel p s φ) (x, y)) =
              (closedBall x 1).indicator (fun y ↦ w1InftyKernel p s φ (x, y)) := by
            ext y
            by_cases hy : ‖x - y‖ ≤ 1 <;>
              simp [Set.indicator, hx, hy, mem_closedBall, dist_eq_norm, norm_sub_rev]
          rw [hsub, lintegral_indicator isClosed_closedBall.measurableSet]
          exact lintegral_closedBall_w1InftyKernel_le hp0 hs1 hL x
        · simp [Set.indicator, hx]
    _ = C * volume (interactionNbr Ω) := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isBounded_interactionNbr hb).measure_lt_top

private lemma w1InftyKernel_far_x_prod_lt_top [Nontrivial E] {p s M : ℝ} (hp0 : 0 < p)
    (hs0 : 0 < s) (hM0 : 0 ≤ M) {Ω : Set E} (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
    {φ : E → ℝ} (hM : ∀ x : E, |φ x| ≤ M) (hm : Measurable (w1InftyKernel p s φ)) :
    ∫⁻ z : E × E,
        {z : E × E | z.1 ∈ Ω ∧ 1 / 2 < ‖z.1 - z.2‖}.indicator
          (w1InftyKernel p s φ) z ∂((volume : Measure E).prod volume) < ⊤ := by
  have hms : MeasurableSet {z : E × E | z.1 ∈ Ω ∧ 1 / 2 < ‖z.1 - z.2‖} :=
    (measurable_fst hΩ).inter
      (measurableSet_lt measurable_const (continuous_fst.sub continuous_snd).norm.measurable)
  rw [lintegral_prod _ (hm.indicator hms).aemeasurable]
  set C_int := ∫⁻ v in (closedBall (0 : E) (1 / 2))ᶜ,
    ‖v‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + p * s)) ∂volume
  have hC_lt : C_int < ⊤ := lintegral_compl_closedBall_rpow_lt_top hp0 hs0
  calc ∫⁻ x : E, ∫⁻ y : E,
          {z : E × E | z.1 ∈ Ω ∧ 1 / 2 < ‖z.1 - z.2‖}.indicator
            (w1InftyKernel p s φ) (x, y) ∂volume ∂volume
      ≤ ∫⁻ x in Ω, ‖2 * M‖ₑ ^ p * C_int ∂volume := by
        rw [← lintegral_indicator hΩ]
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : x ∈ Ω
        · rw [indicator_of_mem hx]
          have hsub : (fun y : E ↦
              {z : E × E | z.1 ∈ Ω ∧ 1 / 2 < ‖z.1 - z.2‖}.indicator
                (w1InftyKernel p s φ) (x, y)) =
              (closedBall x (1 / 2))ᶜ.indicator (fun y ↦ w1InftyKernel p s φ (x, y)) := by
            ext y
            by_cases hy : 1 / 2 < ‖x - y‖ <;>
              simp [Set.indicator, hx, mem_closedBall, dist_eq_norm, norm_sub_rev]
          rw [hsub, lintegral_indicator isClosed_closedBall.measurableSet.compl]
          exact lintegral_compl_closedBall_w1InftyKernel_le hp0 hM0 hM x
        · simp [Set.indicator, hx]
    _ = ‖2 * M‖ₑ ^ p * C_int * volume Ω := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_lt_top.ne).lt_top hC_lt)
        hb.measure_lt_top

private lemma w1InftyKernel_far_y_prod_lt_top [Nontrivial E] {p s M : ℝ} (hp0 : 0 < p)
    (hs0 : 0 < s) (hM0 : 0 ≤ M) {Ω : Set E} (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
    {φ : E → ℝ} (hM : ∀ x : E, |φ x| ≤ M) (hm : Measurable (w1InftyKernel p s φ)) :
    ∫⁻ z : E × E,
        {z : E × E | z.2 ∈ Ω ∧ 1 / 2 < ‖z.1 - z.2‖}.indicator
          (w1InftyKernel p s φ) z ∂((volume : Measure E).prod volume) < ⊤ := by
  have hms : MeasurableSet {z : E × E | z.2 ∈ Ω ∧ 1 / 2 < ‖z.1 - z.2‖} :=
    (measurable_snd hΩ).inter
      (measurableSet_lt measurable_const (continuous_fst.sub continuous_snd).norm.measurable)
  rw [lintegral_prod_symm' _ (hm.indicator hms)]
  set C_int := ∫⁻ v in (closedBall (0 : E) (1 / 2))ᶜ,
    ‖v‖ₑ ^ (-((Module.finrank ℝ E : ℝ) + p * s)) ∂volume
  have hC_lt : C_int < ⊤ := lintegral_compl_closedBall_rpow_lt_top hp0 hs0
  calc ∫⁻ y : E, ∫⁻ x : E,
          {z : E × E | z.2 ∈ Ω ∧ 1 / 2 < ‖z.1 - z.2‖}.indicator
            (w1InftyKernel p s φ) (x, y) ∂volume ∂volume
      ≤ ∫⁻ y in Ω, ‖2 * M‖ₑ ^ p * C_int ∂volume := by
        rw [← lintegral_indicator hΩ]
        refine lintegral_mono fun y ↦ ?_
        by_cases hy : y ∈ Ω
        · rw [indicator_of_mem hy]
          have hsub : (fun x : E ↦
              {z : E × E | z.2 ∈ Ω ∧ 1 / 2 < ‖z.1 - z.2‖}.indicator
                (w1InftyKernel p s φ) (x, y)) =
              (closedBall y (1 / 2))ᶜ.indicator (fun x ↦ w1InftyKernel p s φ (y, x)) := by
            ext x
            have hsymm : w1InftyKernel p s φ (x, y) = w1InftyKernel p s φ (y, x) := by
              simp only [w1InftyKernel, eNorm_sub_rev]
            by_cases hx : 1 / 2 < ‖x - y‖ <;>
              simp [Set.indicator, hy, hsymm, mem_closedBall, dist_eq_norm]
          rw [hsub, lintegral_indicator isClosed_closedBall.measurableSet.compl]
          exact lintegral_compl_closedBall_w1InftyKernel_le hp0 hM0 hM y
        · simp [Set.indicator, hy]
    _ = ‖2 * M‖ₑ ^ p * C_int * volume Ω := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_lt_top.ne).lt_top hC_lt)
        hb.measure_lt_top

/-- Every `φ ∈ W_0^{1,∞}(Ω)` on a bounded measurable set `Ω` belongs to `W_0^{s,p}(Ω)` for all
`1 ≤ p` and `0 < s < 1`. -/
theorem IsW1InftyZero.memWspZero [Nontrivial E] {Ω : Set E} (hΩ : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1)
    {φ : E → ℝ} (hφ : IsW1InftyZero Ω φ) : MemWspZero p s Ω φ := by
  classical
  obtain ⟨⟨L, hL⟩, ⟨M, hM⟩, hcompl⟩ := hφ
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hM0 : 0 ≤ M := (abs_nonneg (φ 0)).trans (hM 0)
  have hm : Measurable φ := hL.continuous.measurable
  have hmemLp : MemLp φ (ENNReal.ofReal p) (volume.restrict Set.univ) := by
    rw [Measure.restrict_univ]
    have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    have hind : MemLp (Ω.indicator fun _ ↦ M) (ENNReal.ofReal p) volume :=
      (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr (memLp_const M)
    refine hind.mono hm.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ω
    · simpa [hx, Real.norm_of_nonneg hM0] using hM x
    · simp [hx, hcompl x hx]
  have hmK : Measurable (w1InftyKernel p s φ) := measurable_w1InftyKernel hL.continuous
  let A₁ : Set (E × E) := {z | z.1 ∈ interactionNbr Ω ∧ ‖z.1 - z.2‖ ≤ 1}
  let A₂ : Set (E × E) := {z | z.1 ∈ Ω ∧ 1 / 2 < ‖z.1 - z.2‖}
  let A₃ : Set (E × E) := {z | z.2 ∈ Ω ∧ 1 / 2 < ‖z.1 - z.2‖}
  have hm1 : Measurable (A₁.indicator (w1InftyKernel p s φ)) := hmK.indicator
    ((measurable_fst (measurableSet_interactionNbr Ω)).inter
      (measurableSet_le (continuous_fst.sub continuous_snd).norm.measurable measurable_const))
  have hm2 : Measurable (A₂.indicator (w1InftyKernel p s φ)) := hmK.indicator
    ((measurable_fst hΩ).inter
      (measurableSet_lt measurable_const (continuous_fst.sub continuous_snd).norm.measurable))
  have hT1 := w1InftyKernel_near_prod_lt_top hp0 hs1 hb hL hmK
  have hT2 := w1InftyKernel_far_x_prod_lt_top hp0 hs0 hM0 hΩ hb hM hmK
  have hT3 := w1InftyKernel_far_y_prod_lt_top hp0 hs0 hM0 hΩ hb hM hmK
  have hgag : gagliardoEnergy p s Set.univ φ ≠ ⊤ := by
    rw [gagliardoEnergy_def, Measure.restrict_univ]
    refine ne_top_of_lt (lt_of_le_of_lt ?_ (ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨hT1, hT2⟩, hT3⟩))
    calc ∫⁻ x : E, ∫⁻ y : E, w1InftyKernel p s φ (x, y) ∂volume ∂volume
        = ∫⁻ z : E × E, w1InftyKernel p s φ z ∂((volume : Measure E).prod volume) :=
          (lintegral_prod _ hmK.aemeasurable).symm
      _ ≤ ∫⁻ z : E × E,
            (A₁.indicator (w1InftyKernel p s φ) z + A₂.indicator (w1InftyKernel p s φ) z) +
            A₃.indicator (w1InftyKernel p s φ) z ∂((volume : Measure E).prod volume) :=
          lintegral_mono (w1InftyKernel_le_split hp0 hcompl)
      _ = (∫⁻ z : E × E, A₁.indicator (w1InftyKernel p s φ) z
              ∂((volume : Measure E).prod volume) +
            ∫⁻ z : E × E, A₂.indicator (w1InftyKernel p s φ) z
              ∂((volume : Measure E).prod volume)) +
            ∫⁻ z : E × E, A₃.indicator (w1InftyKernel p s φ) z
              ∂((volume : Measure E).prod volume) :=
          (lintegral_add_left (hm1.add hm2) _).trans (congrArg (· + _) (lintegral_add_left hm1 _))
  exact (memWspZero_iff p s Ω φ).mpr ⟨(memWsp_iff p s Set.univ φ).mpr ⟨hmemLp, hgag⟩,
    (ae_restrict_mem hΩ.compl).mono hcompl⟩

end TestSpaceW1InftyZero

/-! ### 3. Compactly Supported `S` on `EReal` and Flux Functions -/

section FluxDefs

variable {E : Type*}

/-- Evaluation of a compactly supported test function `S : ℝ → ℝ` on extended-real values
`t : EReal`, extending `S` continuously by `0` at `⊥` and `⊤`. -/
def evalCompactEReal (S : ℝ → ℝ) (t : EReal) : ℝ :=
  if t = ⊥ ∨ t = ⊤ then 0 else S t.toReal

/-- Definitional unfolding of `evalCompactEReal`. -/
theorem evalCompactEReal_def (S : ℝ → ℝ) (t : EReal) :
    evalCompactEReal S t = if t = ⊥ ∨ t = ⊤ then 0 else S t.toReal := by rfl

/-- `evalCompactEReal S ⊥ = 0`. -/
@[simp] theorem evalCompactEReal_bot (S : ℝ → ℝ) : evalCompactEReal S ⊥ = 0 := by
  simp [evalCompactEReal_def]

/-- `evalCompactEReal S ⊤ = 0`. -/
@[simp] theorem evalCompactEReal_top (S : ℝ → ℝ) : evalCompactEReal S ⊤ = 0 := by
  simp [evalCompactEReal_def]

/-- On finite reals, `evalCompactEReal S (r : EReal) = S r`. -/
@[simp] theorem evalCompactEReal_coe (S : ℝ → ℝ) (r : ℝ) :
    evalCompactEReal S (r : EReal) = S r := by
  simp [evalCompactEReal_def]

/-- Measurability of `evalCompactEReal S` for measurable `S : ℝ → ℝ`. -/
theorem measurable_evalCompactEReal {S : ℝ → ℝ} (hS : Measurable S) :
    Measurable (evalCompactEReal S) := by
  refine Measurable.ite ?_ measurable_const (hS.comp measurable_ereal_toReal)
  exact (MeasurableSet.singleton ⊥).union (MeasurableSet.singleton ⊤)

/-- Continuity of `evalCompactEReal S` at every `t : EReal` when `S` is continuous and has
compact support. -/
theorem continuous_evalCompactEReal {S : ℝ → ℝ} (hS_cont : Continuous S)
    (hS_cpt : HasCompactSupport S) : Continuous (evalCompactEReal S) := by
  obtain ⟨R, hR⟩ := hS_cpt.isBounded.subset_ball (0 : ℝ)
  have hzero : ∀ r : ℝ, max R 1 ≤ |r| → S r = 0 := fun r hr ↦
    image_eq_zero_of_notMem_tsupport fun hrt ↦ by
      have hle : |r| < R := by simpa [Real.norm_eq_abs, mem_ball_zero_iff] using hR hrt
      linarith [le_max_left R 1]
  rw [continuous_iff_continuousAt]
  intro x
  cases x using EReal.rec with
  | bot =>
    rw [ContinuousAt, evalCompactEReal_bot]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Iio_mem_nhds (EReal.bot_lt_coe (-(max R 1)))] with y hy
    cases y using EReal.rec with
    | bot => simp
    | top => simp at hy
    | coe r =>
      rw [evalCompactEReal_coe]
      have hr : r < -(max R 1) := EReal.coe_lt_coe_iff.mp hy
      exact (hzero r (by rw [abs_of_neg (by linarith [le_max_right R 1])]; linarith)).symm
  | top =>
    rw [ContinuousAt, evalCompactEReal_top]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioi_mem_nhds (EReal.coe_lt_top (max R 1))] with y hy
    cases y using EReal.rec with
    | bot => simp at hy
    | top => simp
    | coe r =>
      rw [evalCompactEReal_coe]
      have hr : max R 1 < r := EReal.coe_lt_coe_iff.mp hy
      exact (hzero r (by rw [abs_of_nonneg (by linarith [le_max_right R 1])]; linarith)).symm
  | coe r =>
    have hcoe : Tendsto EReal.toReal (𝓝 (r : EReal)) (𝓝 r) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [isOpen_Ioo.mem_nhds
        ⟨EReal.coe_lt_coe_iff.mpr (by linarith : r - ε < r),
          EReal.coe_lt_coe_iff.mpr (by linarith : r < r + ε)⟩] with y hy
      cases y using EReal.rec with
      | bot => simp at hy
      | top => simp at hy
      | coe y' =>
        rw [EReal.toReal_coe, Real.dist_eq, abs_lt]
        exact ⟨by linarith [EReal.coe_lt_coe_iff.mp hy.1],
          by linarith [EReal.coe_lt_coe_iff.mp hy.2]⟩
    have hcont_toReal : ContinuousAt (fun y : EReal ↦ S y.toReal) (r : EReal) :=
      hS_cont.continuousAt.comp hcoe
    refine hcont_toReal.congr ?_
    have hev : ∀ᶠ y : EReal in 𝓝 (r : EReal), y ∈ Ioo (⊥ : EReal) ⊤ :=
      (isOpen_Ioo.mem_nhds ⟨EReal.bot_lt_coe r, EReal.coe_lt_top r⟩)
    filter_upwards [hev] with y hy
    simp [evalCompactEReal_def, hy.1.ne', hy.2.ne]

/-- If `tsupport S ⊆ [-R, R]` and `R ≤ k`, then `evalCompactEReal S z = S (symmTruncEReal k z)`
for every `z : EReal` (including `⊥` and `⊤`). -/
theorem evalCompactEReal_eq_comp_symmTruncEReal {S : ℝ → ℝ} (hS_cpt : HasCompactSupport S) :
    ∃ R : ℝ, 0 < R ∧ ∀ {k : ℝ}, R ≤ k →
      ∀ z : EReal, evalCompactEReal S z = S (PDE.symmTruncEReal k z) := by
  obtain ⟨R, hR⟩ := hS_cpt.isBounded.subset_ball (0 : ℝ)
  refine ⟨max R 1, by positivity, fun {k} hk z ↦ ?_⟩
  have hk0 : 0 ≤ k := by linarith [le_max_right R 1]
  have hzero : ∀ r : ℝ, max R 1 ≤ |r| → S r = 0 := fun r hr ↦
    image_eq_zero_of_notMem_tsupport fun hrt ↦ by
      have hle : |r| < R := by simpa [Real.norm_eq_abs, mem_ball_zero_iff] using hR hrt
      linarith [le_max_left R 1]
  cases z using EReal.rec with
  | bot =>
    rw [evalCompactEReal_bot, PDE.symmTruncEReal_bot]
    exact (hzero (-k) (by simpa [abs_of_nonpos (neg_nonpos.mpr hk0)] using hk)).symm
  | top =>
    rw [evalCompactEReal_top, PDE.symmTruncEReal_top]
    exact (hzero k (by simpa [abs_of_nonneg hk0] using hk)).symm
  | coe r =>
    rw [evalCompactEReal_coe, PDE.symmTruncEReal_coe]
    by_cases hr : |r| ≤ k
    · rw [PDE.symmTrunc_eq_self hr]
    · rw [not_le] at hr
      rcases le_or_gt 0 r with hr0 | hr0
      · rw [abs_of_nonneg hr0] at hr
        rw [PDE.symmTrunc_of_le hk0 hr.le, hzero r (by rw [abs_of_nonneg hr0]; linarith),
          hzero k (by rw [abs_of_nonneg hk0]; exact hk)]
      · rw [abs_of_neg hr0] at hr
        rw [PDE.symmTrunc_of_le_neg hk0 (by linarith),
          hzero r (by rw [abs_of_neg hr0]; linarith),
          hzero (-k) (by rw [abs_of_nonpos (neg_nonpos.mpr hk0), neg_neg]; exact hk)]

/-- Truncated flux `Z_k := Z · 1_{u(x) < k ∧ u(y) < k}` from Definition 1.1(2). -/
def truncFlux (u : E → EReal) (Z : E × E → ℝ) (k : ℝ) (z : E × E) : ℝ :=
  if u z.1 < (k : EReal) ∧ u z.2 < (k : EReal) then Z z else 0

/-- Definitional unfolding of `truncFlux`. -/
theorem truncFlux_def (u : E → EReal) (Z : E × E → ℝ) (k : ℝ) (z : E × E) :
    truncFlux u Z k z = if u z.1 < (k : EReal) ∧ u z.2 < (k : EReal) then Z z else 0 := by rfl

/-- Pointwise evaluation of `truncFlux`. -/
@[simp, grind =]
theorem truncFlux_apply (u : E → EReal) (Z : E × E → ℝ) (k : ℝ) (x y : E) :
    truncFlux u Z k (x, y) = if u x < (k : EReal) ∧ u y < (k : EReal) then Z (x, y) else 0 := by
  rfl

/-- Measurability of `truncFlux u Z k` when `u` and `Z` are measurable. -/
theorem measurable_truncFlux [MeasurableSpace E] {u : E → EReal} (hu : Measurable u)
    {Z : E × E → ℝ} (hZ : Measurable Z) (k : ℝ) : Measurable (truncFlux u Z k) := by
  refine Measurable.ite ?_ hZ measurable_const
  exact ((hu.comp measurable_fst) measurableSet_Iio).inter
    ((hu.comp measurable_snd) measurableSet_Iio)

/-- Finite-locus flux `Z_∞ := Z · 1_{u(x) < ⊤ ∧ u(y) < ⊤}` from Definition 1.1(5). -/
def finiteFlux (u : E → EReal) (Z : E × E → ℝ) (z : E × E) : ℝ :=
  if u z.1 < ⊤ ∧ u z.2 < ⊤ then Z z else 0

/-- Definitional unfolding of `finiteFlux`. -/
theorem finiteFlux_def (u : E → EReal) (Z : E × E → ℝ) (z : E × E) :
    finiteFlux u Z z = if u z.1 < ⊤ ∧ u z.2 < ⊤ then Z z else 0 := by rfl

/-- Pointwise evaluation of `finiteFlux`. -/
@[simp, grind =]
theorem finiteFlux_apply (u : E → EReal) (Z : E × E → ℝ) (x y : E) :
    finiteFlux u Z (x, y) = if u x < ⊤ ∧ u y < ⊤ then Z (x, y) else 0 := by rfl

/-- Measurability of `finiteFlux u Z` when `u` and `Z` are measurable. -/
theorem measurable_finiteFlux [MeasurableSpace E] {u : E → EReal} (hu : Measurable u)
    {Z : E × E → ℝ} (hZ : Measurable Z) : Measurable (finiteFlux u Z) := by
  refine Measurable.ite ?_ hZ measurable_const
  exact ((hu.comp measurable_fst) measurableSet_Iio).inter
    ((hu.comp measurable_snd) measurableSet_Iio)

end FluxDefs

/-! ### 4. `W_0^{s,1}(Ω)` Closure and Definition 1.1 (`IsNonlocalOneLaplaceSol`) -/

section NonlocalOneLaplaceSol

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- If `T_k(u) ∈ W_0^{s,1}(Ω)` for all `k > 0`, `S` is compactly supported Lipschitz, and
`φ ∈ W_0^{1,∞}(Ω)`, then `S(u) φ ∈ W_0^{s,1}(Ω)`. -/
theorem memWspZero_evalCompactEReal_mul_of_isW1InftyZero [Nontrivial E] {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {Ω : Set E} (hΩ : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) {u : E → EReal}
    (huT : ∀ k : ℝ, 0 < k → MemWspZero 1 s Ω (fun x ↦ PDE.symmTruncEReal k (u x)))
    {φ : E → ℝ} (hφ : IsW1InftyZero Ω φ) {S : ℝ → ℝ} (hS_cpt : HasCompactSupport S)
    {L_S : ℝ≥0} (hS_lip : LipschitzWith L_S S) :
    MemWspZero 1 s Ω (fun x ↦ evalCompactEReal S (u x) * φ x) := by
  obtain ⟨R, hR, hSk⟩ := evalCompactEReal_eq_comp_symmTruncEReal hS_cpt
  have huR := huT R hR
  obtain ⟨M_S, hMS⟩ := hS_cpt.bddAbove_image hS_lip.continuous.abs.continuousOn
  have hMS_bd : ∀ t : ℝ, |S t| ≤ max M_S 0 := fun t ↦ by
    by_cases ht : t ∈ tsupport S
    · exact (hMS ⟨t, ht, rfl⟩).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport ht, abs_zero]
      exact le_max_right _ _
  have hMS_nn : 0 ≤ max M_S 0 := le_max_right _ _
  obtain ⟨⟨L_φ, hL_φ⟩, ⟨M_φ, hM_φ⟩, hφ_compl⟩ := hφ
  have hMφ_nn : 0 ≤ M_φ := (abs_nonneg (φ 0)).trans (hM_φ 0)
  have hφ_wsp : MemWspZero 1 s Ω φ :=
    IsW1InftyZero.memWspZero hΩ hb le_rfl hs0 hs1 ⟨⟨L_φ, hL_φ⟩, ⟨M_φ, hM_φ⟩, hφ_compl⟩
  have hprod_eq : (fun x ↦ evalCompactEReal S (u x) * φ x) =
      fun x ↦ S (PDE.symmTruncEReal R (u x)) * φ x :=
    funext fun x ↦ by rw [hSk le_rfl (u x)]
  rw [hprod_eq]
  have hSu_m : AEMeasurable (fun x ↦ S (PDE.symmTruncEReal R (u x))) volume :=
    hS_lip.continuous.measurable.comp_aemeasurable (memWspZero_aemeasurable huR)
  have hprod_m : AEMeasurable (fun x ↦ S (PDE.symmTruncEReal R (u x)) * φ x) volume :=
    hSu_m.mul hL_φ.continuous.measurable.aemeasurable
  have hprod_lp : MemLp (fun x ↦ S (PDE.symmTruncEReal R (u x)) * φ x) (ENNReal.ofReal 1)
      (volume.restrict Set.univ) := by
    rw [Measure.restrict_univ]
    have hφ_lp : MemLp φ (ENNReal.ofReal 1) volume := by
      simpa [Measure.restrict_univ] using hφ_wsp.memWsp_univ.memLp
    refine (hφ_lp.const_mul (max M_S 0)).mono hprod_m.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hMS_nn]
    exact mul_le_mul_of_nonneg_right (hMS_bd _) (abs_nonneg _)
  have hSu_gag : gagliardoEnergy 1 s Set.univ (fun x ↦ S (PDE.symmTruncEReal R (u x))) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := (L_S : ℝ)))
      huR.memWsp_univ.gagliardoEnergy_ne_top) ?_
    simpa [Real.rpow_one] using gagliardoEnergy_comp_le_of_lipschitz (E := E) zero_le_one s
      Set.univ L_S.coe_nonneg (fun a b ↦ by
        simpa [Real.dist_eq] using hS_lip.dist_le_mul a b)
      (fun x ↦ PDE.symmTruncEReal R (u x))
  have hD_φ : MemLp (fracDiffQuot 1 s φ) (ENNReal.ofReal 1) (volume.prod volume) :=
    (memLp_fracDiffQuot_iff zero_lt_one s (memWspZero_aemeasurable hφ_wsp)).mpr
      hφ_wsp.memWsp_univ.gagliardoEnergy_ne_top
  have hD_Su : MemLp (fracDiffQuot 1 s (fun x ↦ S (PDE.symmTruncEReal R (u x))))
      (ENNReal.ofReal 1) (volume.prod volume) :=
    (memLp_fracDiffQuot_iff zero_lt_one s hSu_m).mpr hSu_gag
  have hD_prod : MemLp (fracDiffQuot 1 s (fun x ↦ S (PDE.symmTruncEReal R (u x)) * φ x))
      (ENNReal.ofReal 1) (volume.prod volume) := by
    refine ((hD_φ.norm.const_mul (max M_S 0)).add (hD_Su.norm.const_mul M_φ)).mono
      (aemeasurable_fracDiffQuot 1 s hprod_m).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    have hsplit_num :
        S (PDE.symmTruncEReal R (u z.1)) * φ z.1 - S (PDE.symmTruncEReal R (u z.2)) * φ z.2 =
        S (PDE.symmTruncEReal R (u z.1)) * (φ z.1 - φ z.2) +
          φ z.2 * (S (PDE.symmTruncEReal R (u z.1)) - S (PDE.symmTruncEReal R (u z.2))) := by
      ring
    have hD_id :
        fracDiffQuot 1 s (fun x ↦ S (PDE.symmTruncEReal R (u x)) * φ x) z =
        S (PDE.symmTruncEReal R (u z.1)) * fracDiffQuot 1 s φ z +
          φ z.2 * fracDiffQuot 1 s (fun x ↦ S (PDE.symmTruncEReal R (u x))) z := by
      simp only [fracDiffQuot_def, hsplit_num]; ring
    rw [Real.norm_eq_abs, hD_id]
    refine (abs_add_le _ _).trans ?_
    have hnorm_rhs :
        ‖max M_S 0 * ‖fracDiffQuot 1 s φ z‖ +
            M_φ * ‖fracDiffQuot 1 s (fun x ↦ S (PDE.symmTruncEReal R (u x))) z‖‖ =
          max M_S 0 * |fracDiffQuot 1 s φ z| +
            M_φ * |fracDiffQuot 1 s (fun x ↦ S (PDE.symmTruncEReal R (u x))) z| := by
      rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [Pi.add_apply]
    rw [hnorm_rhs, abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (hMS_bd _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (hM_φ _) (abs_nonneg _))
  have hgag_prod : gagliardoEnergy 1 s Set.univ
      (fun x ↦ S (PDE.symmTruncEReal R (u x)) * φ x) ≠ ⊤ :=
    (memLp_fracDiffQuot_iff zero_lt_one s hprod_m).mp hD_prod
  refine (memWspZero_iff 1 s Ω _).mpr ⟨(memWsp_iff 1 s Set.univ _).mpr ⟨hprod_lp, hgag_prod⟩, ?_⟩
  filter_upwards [ae_restrict_mem hΩ.compl] with x hx
  simp [hφ_compl x hx]

/-- **Definition 1.1** (`\label{def1.1}`, `main.tex:150–182`): A measurable extended-real
function `u : E → EReal` is a solution to the nonlocal `1`-Laplacian Dirichlet problem
`(-Δ)_1^s u = f` in `Ω`, `u = 0` on `Ωᶜ`, if:
1. `T_k(u) ∈ W_0^{s,1}(Ω)` for every `k > 0`;
2. there exists a measurable antisymmetric function `Z : E × E → ℝ` whose truncation
   `Z_k := Z · 1_{u(x) < k ∧ u(y) < k}` satisfies `‖Z_k‖_{L^∞(E × E)} ≤ 1` for all `k > 0`;
3. `Z(x, y) (u(x) - u(y)) = |u(x) - u(y)|` almost everywhere on
   `{(x, y) ∈ E × E : ⊥ < u(x) < k ∧ ⊥ < u(y) < k}`;
4. `Z(x, y) = -Z(y, x)` for all `(x, y) ∈ E × E`;
5. for every `φ ∈ W_0^{1,∞}(Ω)` and compactly supported `S ∈ W^{1,∞}(ℝ)` monotone on `(0, +∞)`
   with `S'(t) φ(x) ≥ 0` for almost every `t ≥ 0` and all `x ∈ Ω`,
   `∫_{𝒞_Ω} Z_∞(x, y) ((S(u) φ)(x) - (S(u) φ)(y)) / |x - y|^{N + s} dx dy ≤ ∫_Ω f S(u) φ dx`. -/
def IsNonlocalOneLaplaceSol (s : ℝ) (Ω : Set E) (f : E → ℝ) (u : E → EReal) : Prop :=
  Measurable u ∧
    (∀ k : ℝ, 0 < k → MemWspZero 1 s Ω (fun x ↦ PDE.symmTruncEReal k (u x))) ∧
    ∃ Z : E × E → ℝ, Measurable Z ∧
      (∀ k : ℝ, 0 < k → MemLp (truncFlux u Z k) ∞ (volume.prod volume) ∧
        eLpNorm (truncFlux u Z k) ∞ (volume.prod volume) ≤ 1) ∧
      (∀ k : ℝ, 0 < k → ∀ᵐ z ∂(volume.prod volume),
        ⊥ < u z.1 → ⊥ < u z.2 → u z.1 < (k : EReal) → u z.2 < (k : EReal) →
          Z z * ((u z.1).toReal - (u z.2).toReal) = |(u z.1).toReal - (u z.2).toReal|) ∧
      (∀ x y : E, Z (x, y) = -Z (y, x)) ∧
      (∀ (φ : E → ℝ) (S : ℝ → ℝ), IsW1InftyZero Ω φ → HasCompactSupport S →
        (∃ L : ℝ≥0, LipschitzWith L S) →
        (MonotoneOn S (Set.Ioi 0) ∨ AntitoneOn S (Set.Ioi 0)) →
        (∀ᵐ t ∂volume.restrict (Set.Ici 0), ∀ x ∈ Ω, 0 ≤ deriv S t * φ x) →
        IntegrableOn (fun z : E × E ↦ finiteFlux u Z z *
          ((evalCompactEReal S (u z.1) * φ z.1 - evalCompactEReal S (u z.2) * φ z.2) /
            ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + s)))
          (nonlocalComplement Ω) (volume.prod volume) ∧
        IntegrableOn (fun x ↦ f x * (evalCompactEReal S (u x) * φ x)) Ω volume ∧
        ∫ z in nonlocalComplement Ω, finiteFlux u Z z *
            ((evalCompactEReal S (u z.1) * φ z.1 - evalCompactEReal S (u z.2) * φ z.2) /
              ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + s)) ∂(volume.prod volume) ≤
          ∫ x in Ω, f x * (evalCompactEReal S (u x) * φ x) ∂volume)

/-- Definitional unfolding of `IsNonlocalOneLaplaceSol`. -/
theorem isNonlocalOneLaplaceSol_def (s : ℝ) (Ω : Set E) (f : E → ℝ) (u : E → EReal) :
    IsNonlocalOneLaplaceSol s Ω f u ↔
      Measurable u ∧
        (∀ k : ℝ, 0 < k → MemWspZero 1 s Ω (fun x ↦ PDE.symmTruncEReal k (u x))) ∧
        ∃ Z : E × E → ℝ, Measurable Z ∧
          (∀ k : ℝ, 0 < k → MemLp (truncFlux u Z k) ∞ (volume.prod volume) ∧
            eLpNorm (truncFlux u Z k) ∞ (volume.prod volume) ≤ 1) ∧
          (∀ k : ℝ, 0 < k → ∀ᵐ z ∂(volume.prod volume),
            ⊥ < u z.1 → ⊥ < u z.2 → u z.1 < (k : EReal) → u z.2 < (k : EReal) →
              Z z * ((u z.1).toReal - (u z.2).toReal) = |(u z.1).toReal - (u z.2).toReal|) ∧
          (∀ x y : E, Z (x, y) = -Z (y, x)) ∧
          (∀ (φ : E → ℝ) (S : ℝ → ℝ), IsW1InftyZero Ω φ → HasCompactSupport S →
            (∃ L : ℝ≥0, LipschitzWith L S) →
            (MonotoneOn S (Set.Ioi 0) ∨ AntitoneOn S (Set.Ioi 0)) →
            (∀ᵐ t ∂volume.restrict (Set.Ici 0), ∀ x ∈ Ω, 0 ≤ deriv S t * φ x) →
            IntegrableOn (fun z : E × E ↦ finiteFlux u Z z *
              ((evalCompactEReal S (u z.1) * φ z.1 - evalCompactEReal S (u z.2) * φ z.2) /
                ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + s)))
              (nonlocalComplement Ω) (volume.prod volume) ∧
            IntegrableOn (fun x ↦ f x * (evalCompactEReal S (u x) * φ x)) Ω volume ∧
            ∫ z in nonlocalComplement Ω, finiteFlux u Z z *
                ((evalCompactEReal S (u z.1) * φ z.1 - evalCompactEReal S (u z.2) * φ z.2) /
                  ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + s)) ∂(volume.prod volume) ≤
              ∫ x in Ω, f x * (evalCompactEReal S (u x) * φ x) ∂volume) := Iff.rfl

/-- Characterization of `IsNonlocalOneLaplaceSol`. -/
@[simp, grind =]
theorem isNonlocalOneLaplaceSol_iff {s : ℝ} {Ω : Set E} {f : E → ℝ} {u : E → EReal} :
    IsNonlocalOneLaplaceSol s Ω f u ↔
      Measurable u ∧
        (∀ k : ℝ, 0 < k → MemWspZero 1 s Ω (fun x ↦ PDE.symmTruncEReal k (u x))) ∧
        ∃ Z : E × E → ℝ, Measurable Z ∧
          (∀ k : ℝ, 0 < k → MemLp (truncFlux u Z k) ∞ (volume.prod volume) ∧
            eLpNorm (truncFlux u Z k) ∞ (volume.prod volume) ≤ 1) ∧
          (∀ k : ℝ, 0 < k → ∀ᵐ z ∂(volume.prod volume),
            ⊥ < u z.1 → ⊥ < u z.2 → u z.1 < (k : EReal) → u z.2 < (k : EReal) →
              Z z * ((u z.1).toReal - (u z.2).toReal) = |(u z.1).toReal - (u z.2).toReal|) ∧
          (∀ x y : E, Z (x, y) = -Z (y, x)) ∧
          (∀ (φ : E → ℝ) (S : ℝ → ℝ), IsW1InftyZero Ω φ → HasCompactSupport S →
            (∃ L : ℝ≥0, LipschitzWith L S) →
            (MonotoneOn S (Set.Ioi 0) ∨ AntitoneOn S (Set.Ioi 0)) →
            (∀ᵐ t ∂volume.restrict (Set.Ici 0), ∀ x ∈ Ω, 0 ≤ deriv S t * φ x) →
            IntegrableOn (fun z : E × E ↦ finiteFlux u Z z *
              ((evalCompactEReal S (u z.1) * φ z.1 - evalCompactEReal S (u z.2) * φ z.2) /
                ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + s)))
              (nonlocalComplement Ω) (volume.prod volume) ∧
            IntegrableOn (fun x ↦ f x * (evalCompactEReal S (u x) * φ x)) Ω volume ∧
            ∫ z in nonlocalComplement Ω, finiteFlux u Z z *
                ((evalCompactEReal S (u z.1) * φ z.1 - evalCompactEReal S (u z.2) * φ z.2) /
                  ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + s)) ∂(volume.prod volume) ≤
              ∫ x in Ω, f x * (evalCompactEReal S (u x) * φ x) ∂volume) := Iff.rfl

/-- Sanity check: `u = 0` (with `Z = 0`) is a solution in the sense of Definition 1.1 for
zero source `f = 0`. -/
theorem isNonlocalOneLaplaceSol_zero (s : ℝ) (Ω : Set E) :
    IsNonlocalOneLaplaceSol s Ω 0 (0 : E → EReal) := by
  refine ⟨measurable_const, fun k hk ↦ ?_, 0, measurable_const, fun k _ ↦ ?_,
    fun k _ ↦ Eventually.of_forall fun _ _ _ _ _ ↦ by simp, fun _ _ ↦ by simp,
    fun φ S _ _ _ _ _ ↦ by
      simp only [finiteFlux_def, Pi.zero_apply, zero_mul, integrableOn_zero, integral_zero,
        ite_self, le_refl, and_self]⟩
  · have htr : (fun x : E ↦ PDE.symmTruncEReal k ((0 : E → EReal) x)) = 0 := by
      ext x; simp [PDE.symmTruncEReal_zero_right hk.le]
    rw [htr]
    exact memWspZero_zero zero_lt_one s Ω
  · have htf : truncFlux (0 : E → EReal) (0 : E × E → ℝ) k = 0 := by
      ext z; simp [truncFlux_def]
    rw [htf]
    exact ⟨MemLp.zero, by simp⟩

end NonlocalOneLaplaceSol

/-! ### 5. Section 2 Preliminaries (Definition 2.1, Remark 2.2, Lemmas 2.3 and 2.4) -/

section Section2Preliminaries

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Definition 2.1** (`\label{def2.1}`, `main.tex:235–264`): characterization of
`MeasureTheory.IsRenormalizedFracPLaplaceSol`, pairing clauses (1)–(3) with the standard
`[ZZ20]`/`[DMOP99]` unit-height truncation-shell decay `[T_{h+1}(u) - T_h(u)]_{W^{s,p}(E)} → 0`
and normalizing the subscript slip in clause (2) (`main.tex:248`). -/
theorem def_2_1_iff_isRenormalizedFracPLaplaceSol (p s : ℝ) (Ω : Set E) (f u : E → ℝ) :
    IsRenormalizedFracPLaplaceSol p s Ω f u ↔
      (∀ k : ℝ, 0 < k → MemWspZero p s Ω (fun x ↦ PDE.symmTrunc k (u x))) ∧
        (∀ h : ℝ, 0 ≤ h → IntegrableOn (fun z : E × E ↦ |u z.1 - u z.2| ^ (p - 1) /
            ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + p * s))
          {z ∈ nonlocalComplement Ω | (u z.1, u z.2) ∈ levelJumpRegion h}
          (volume.prod volume)) ∧
        Tendsto (fun h : ℝ ↦ ∫ z in {z ∈ nonlocalComplement Ω |
            (u z.1, u z.2) ∈ levelJumpRegion h}, |u z.1 - u z.2| ^ (p - 1) /
              ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂(volume.prod volume))
          atTop (𝓝 0) ∧
        Tendsto (fun h : ℝ ↦ gagliardoSeminorm p s Set.univ
          (fun x ↦ PDE.symmTrunc (h + 1) (u x) - PDE.symmTrunc h (u x))) atTop (𝓝 0) ∧
        (∀ (φ : E → ℝ) (S : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Ω → HasCompactSupport S → (∃ L : ℝ≥0, LipschitzWith L S) →
          IntegrableOn (fracPLaplaceIntegrand p s u (fun x ↦ S (u x) * φ x))
            (nonlocalComplement Ω) (volume.prod volume) ∧
          IntegrableOn (fun x ↦ f x * (S (u x) * φ x)) Ω volume ∧
          ∫ z in nonlocalComplement Ω,
              fracPLaplaceIntegrand p s u (fun x ↦ S (u x) * φ x) z ∂(volume.prod volume) =
            ∫ x in Ω, f x * (S (u x) * φ x) ∂volume) :=
  isRenormalizedFracPLaplaceSol_def p s Ω f u

/-- **Remark 2.2** (`\label{rem2.2}`, `main.tex:266–270`): For a renormalized solution `u` on a
bounded smooth domain `Ω`, the testing identity in Definition 2.1(3) holds for any
`φ ∈ L^∞(Ω)` and compactly supported Lipschitz `S : ℝ → ℝ` whenever `S(u) φ ∈ W_0^{s,p}(Ω)`. -/
theorem rem_2_2_test_extension [Nontrivial E] {p s : ℝ} (hp : 1 < p) (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Set E} (hΩ : IsSmoothOpenDomain Ω) (hb : Bornology.IsBounded Ω) {f u φ : E → ℝ}
    (hf : IntegrableOn f Ω volume) (hu : IsRenormalizedFracPLaplaceSol p s Ω f u)
    (hφ_inf : MemLp φ ∞ (volume.restrict Ω)) {S : ℝ → ℝ} (hS_cpt : HasCompactSupport S)
    {L : ℝ≥0} (hS_lip : LipschitzWith L S)
    (hw : MemWspZero p s Ω (fun x ↦ S (u x) * φ x)) :
    IntegrableOn (fracPLaplaceIntegrand p s u (fun x ↦ S (u x) * φ x))
        (nonlocalComplement Ω) (volume.prod volume) ∧
      IntegrableOn (fun x ↦ f x * (S (u x) * φ x)) Ω volume ∧
      ∫ z in nonlocalComplement Ω,
          fracPLaplaceIntegrand p s u (fun x ↦ S (u x) * φ x) z ∂(volume.prod volume) =
        ∫ x in Ω, f x * (S (u x) * φ x) ∂volume := by
  obtain ⟨M_S, hMS⟩ := hS_cpt.bddAbove_image hS_lip.continuous.abs.continuousOn
  have hMS_bd : ∀ t : ℝ, |S t| ≤ max M_S 0 := fun t ↦ by
    by_cases ht : t ∈ tsupport S
    · exact (hMS ⟨t, ht, rfl⟩).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport ht, abs_zero]
      exact le_max_right _ _
  have hMS_nn : 0 ≤ max M_S 0 := le_max_right _ _
  set M_φ : ℝ := (eLpNorm φ ∞ (volume.restrict Ω)).toReal
  have hφ_ae : ∀ᵐ x ∂volume.restrict Ω, |φ x| ≤ M_φ := by
    have htop : eLpNormEssSup φ (volume.restrict Ω) ≠ ⊤ := by
      simpa only [← eLpNorm_exponent_top hφ_inf.aestronglyMeasurable] using hφ_inf.eLpNorm_lt_top.ne
    filter_upwards [ae_le_eLpNormEssSup (f := φ) (μ := volume.restrict Ω)] with x hx
    have hle := ENNReal.toReal_mono htop hx
    simpa [M_φ, ← eLpNorm_exponent_top hφ_inf.aestronglyMeasurable, Real.eNorm_eq_ofReal_abs]
      using hle
  have hw_bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ x ∂volume, |S (u x) * φ x| ≤ B := by
    refine ⟨max M_S 0 * M_φ, mul_nonneg hMS_nn ENNReal.toReal_nonneg, ?_⟩
    filter_upwards [ae_imp_of_ae_restrict hφ_ae, ae_imp_of_ae_restrict hw.ae_eq_zero_compl]
      with x hxΩ hxc
    by_cases hx : x ∈ Ω
    · rw [abs_mul]
      exact mul_le_mul (hMS_bd _) (hxΩ hx) (abs_nonneg _) hMS_nn
    · rw [hxc hx, abs_zero]
      exact mul_nonneg hMS_nn ENNReal.toReal_nonneg
  exact hu.integral_eq_mul_of_memWspZero hp hs0 hs1 hΩ hb hf φ S hS_cpt hw hw_bd

/-- **Lemma 2.3** (`\label{lem2.3}`, `main.tex:278–297`): For a renormalized solution `u` on a
bounded smooth domain `Ω`, `T_k(u) ∈ W_0^{s,p}(Ω)` for every `k > 0`, and for fixed `δ, γ > 0`
the gap functions `S_{δ,γ,h}(u) := T_δ(γ (u - T_h u))` satisfy vanishing nonlocal pairing as
`h → ∞`. -/
theorem lem_2_3_symmTrunc_gap [Nontrivial E] {p s : ℝ} (hp : 1 < p) (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Set E} (hΩ : IsSmoothOpenDomain Ω) (hb : Bornology.IsBounded Ω) {f u : E → ℝ}
    (hf : IntegrableOn f Ω volume) (hu : IsRenormalizedFracPLaplaceSol p s Ω f u)
    {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    (∀ k : ℝ, 0 < k → MemWspZero p s Ω (fun x ↦ PDE.symmTrunc k (u x))) ∧
      Tendsto (fun h : ℝ ↦ ∫ z in nonlocalComplement Ω, fracPLaplaceIntegrand p s u
          (fun x ↦ PDE.symmTrunc δ (γ * (u x - PDE.symmTrunc h (u x)))) z ∂(volume.prod volume))
        atTop (𝓝 0) :=
  ⟨fun _ hk ↦ hu.memWspZero_symmTrunc hk,
    (tendsto_integral_fracPLaplaceIntegrand_symmTrunc_gap hp hs0 hs1 hΩ hb hf hu hδ hγ).2⟩

/-- **Lemma 2.4** (`\label{lem2.4}`, `main.tex:298–337`): Every renormalized solution `u` to
`(-Δ)_p^s u = f` (`0 ≤ f ∈ L¹(Ω)`) on a bounded smooth domain `Ω` satisfies
`[T_k(u)]_{W^{s,p}(E)}^p ≤ k ∫_Ω f` for every `k > 0`. -/
theorem lem_2_4_symmTrunc_energy [Nontrivial E] {p s : ℝ} (hp : 1 < p) (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Set E} (hΩ : IsSmoothOpenDomain Ω) (hb : Bornology.IsBounded Ω) {f u : E → ℝ}
    (hf : IntegrableOn f Ω volume) (hf_nn : 0 ≤ᵐ[volume.restrict Ω] f)
    (hu : IsRenormalizedFracPLaplaceSol p s Ω f u) {k : ℝ} (hk : 0 < k) :
    (gagliardoSeminorm p s Set.univ (fun x ↦ PDE.symmTrunc k (u x))) ^ p ≤
      k * ∫ x in Ω, f x ∂volume := by
  have hle := gagliardoSeminorm_rpow_symmTrunc_le_of_isRenormalizedFracPLaplaceSol hp hs0 hs1 hΩ hb
    hf hu hk
  have habs_eq : ∫ x in Ω, |f x| ∂volume = ∫ x in Ω, f x ∂volume :=
    integral_congr_ae (hf_nn.mono fun _ hx ↦ abs_of_nonneg hx)
  rwa [habs_eq] at hle

end Section2Preliminaries

end Papers.arxiv_2311_00218
