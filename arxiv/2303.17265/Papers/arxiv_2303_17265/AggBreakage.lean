module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjiv Kumar Bariwal, Gourav Arora, Rajesh
   Kumar, "Semi-analytical Solutions for Breakage and Aggregation-breakage Equations via
   Daftardar-Jafari Method", arXiv:2303.17265, https://arxiv.org/abs/2303.17265. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_17265/README.md.
-/

public import Papers.arxiv_2303_17265.Defs

import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Aggregation-Breakage Equations via the Daftardar–Jafari Method

Formalizes Section 4 of Bariwal, Arora, and Kumar (`arXiv:2303.17265v1`), bridging the coupled
binary nonlinear aggregation-breakage operators `breakageOp` and `aggregationOp` via time-integrated
operators `abeLinearTimeOp` and `abeNonlinTimeOp` to `DaftardarJafari.djmTerm` and
`DaftardarJafari.djmPartialSumAdd`, proving constant-kernel first-moment conservation and the exact
closed-form DJM terms, recurrences, partial sums, and `0, 1, 2`-moments (including exact volume
conservation `densityMoment 1 = 1`) for Aggregation-Breakage Examples 1 and 2.

## Main declarations

* `Papers.arxiv_2303_17265.abeLinearTimeOp`, `Papers.arxiv_2303_17265.abeNonlinTimeOp`,
  `Papers.arxiv_2303_17265.abeDJMSeq`, `Papers.arxiv_2303_17265.abeDJMSeq_zero`,
  `Papers.arxiv_2303_17265.abeDJMSeq_one`, `Papers.arxiv_2303_17265.abeDJMSeq_succ`,
  `Papers.arxiv_2303_17265.abeDJMSum`: general time-integrated operator split and DJM recurrence
  for coupled aggregation-breakage equations.
* `Papers.arxiv_2303_17265.integral_mul_aggregationOp_const_eq_zero`: Tonelli–Fubini first-moment
  conservation for constant-kernel coagulation.
* `Papers.arxiv_2303_17265.abeEx1Term0`, `Papers.arxiv_2303_17265.abeEx1Term1`,
  `Papers.arxiv_2303_17265.abeEx1Term2`, `Papers.arxiv_2303_17265.abeEx1PartialSum2`,
  `Papers.arxiv_2303_17265.abeDJMSeq_ex1_zero`, `Papers.arxiv_2303_17265.abeDJMSeq_ex1_one`,
  `Papers.arxiv_2303_17265.abeDJMSeq_ex1_two`, `Papers.arxiv_2303_17265.abeDJMSum_ex1_two`,
  and `0, 1, 2`-moment identities proving `densityMoment 1 (abeEx1PartialSum2 t) = 1`: ABE
  Example 1 (`K(x, y) = 1`, `S(v) = v`, `B(u, v) = 2 / v`, `c(0, u) = exp (-u)`).
* `Papers.arxiv_2303_17265.abeEx2Term0`, `Papers.arxiv_2303_17265.abeEx2Term1`,
  `Papers.arxiv_2303_17265.abeEx2Term2`, `Papers.arxiv_2303_17265.abeEx2PartialSum2`,
  `Papers.arxiv_2303_17265.abeDJMSeq_ex2_zero`, `Papers.arxiv_2303_17265.abeDJMSeq_ex2_one`,
  `Papers.arxiv_2303_17265.abeDJMSeq_ex2_two`, `Papers.arxiv_2303_17265.abeDJMSum_ex2_two`,
  and `0, 1, 2`-moment identities proving `densityMoment 1 (abeEx2PartialSum2 t) = 1`: ABE
  Example 2 (`K(x, y) = 1`, `S(v) = v`, `B(u, v) = 2 / v`, `c(0, u) = 4 * u * exp (-2 * u)`).

## Source correspondence

* `semi.tex` (`arXiv:2303.17265v1`, Section 4, lines 327–399):
  * Operator split (lines 330–334): `Papers.arxiv_2303_17265.abeLinearTimeOp`,
    `Papers.arxiv_2303_17265.abeNonlinTimeOp`, `Papers.arxiv_2303_17265.abeDJMSeq`,
    `Papers.arxiv_2303_17265.abeDJMSum`.
  * Example 1 (`\label{recursion5}`, lines 336–371): `Papers.arxiv_2303_17265.abeEx1Term0`,
    `Papers.arxiv_2303_17265.abeEx1Term1`, `Papers.arxiv_2303_17265.abeEx1Term2`,
    `Papers.arxiv_2303_17265.abeEx1PartialSum2`, and the Example 1 recurrence and moment theorems.
  * Example 2 (lines 373–399): `Papers.arxiv_2303_17265.abeEx2Term0`,
    `Papers.arxiv_2303_17265.abeEx2Term1`, `Papers.arxiv_2303_17265.abeEx2Term2`,
    `Papers.arxiv_2303_17265.abeEx2PartialSum2`, and the Example 2 recurrence and moment theorems.

## Formalization Notes

* Line 380 of `semi.tex` (`arXiv:2303.17265v1`) writes `2u(30 + x(-5 + (-5 + u)u))` with dummy
  variable `x` instead of `u` and omits a closing parenthesis after the `t^2` polynomial in
  `c_2(t, u)` for Example 2; `Papers.arxiv_2303_17265.abeEx2Term2` repairs both typographical
  slips and `Papers.arxiv_2303_17265.abeDJMSeq_ex2_two` verifies that the repaired formula is
  the exact second DJM iterate.
-/

@[expose] public section

namespace Papers.arxiv_2303_17265

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

/-! ### 1. General ABE DJM Operator Split and Constant-Kernel First-Moment Conservation -/

section ABEDJMBridge

/-- Time-integrated pure breakage operator `∫ s in 0..t, breakageOp B S c s u`. -/
def abeLinearTimeOp (B : ℝ → ℝ → ℝ) (S : ℝ → ℝ) (c : ℝ → ℝ → ℝ) (t u : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, breakageOp B S c s u

/-- Definitional unfolding of `Papers.arxiv_2303_17265.abeLinearTimeOp`. -/
theorem abeLinearTimeOp_def (B : ℝ → ℝ → ℝ) (S : ℝ → ℝ) (c : ℝ → ℝ → ℝ) :
    abeLinearTimeOp B S c = fun t u ↦ ∫ s in (0 : ℝ)..t, breakageOp B S c s u := rfl

@[simp, grind =]
theorem abeLinearTimeOp_apply (B : ℝ → ℝ → ℝ) (S : ℝ → ℝ) (c : ℝ → ℝ → ℝ) (t u : ℝ) :
    abeLinearTimeOp B S c t u = ∫ s in (0 : ℝ)..t, breakageOp B S c s u := rfl

/-- Time-integrated binary aggregation operator `∫ s in 0..t, aggregationOp K c s u`. -/
def abeNonlinTimeOp (K : ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ) (t u : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, aggregationOp K c s u

/-- Definitional unfolding of `Papers.arxiv_2303_17265.abeNonlinTimeOp`. -/
theorem abeNonlinTimeOp_def (K : ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ) :
    abeNonlinTimeOp K c = fun t u ↦ ∫ s in (0 : ℝ)..t, aggregationOp K c s u := rfl

@[simp, grind =]
theorem abeNonlinTimeOp_apply (K : ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ) (t u : ℝ) :
    abeNonlinTimeOp K c t u = ∫ s in (0 : ℝ)..t, aggregationOp K c s u := rfl

/-- General `m`-th Daftardar–Jafari term `c_m(t, u)` for the coupled aggregation-breakage
initial-value problem. -/
def abeDJMSeq (K B : ℝ → ℝ → ℝ) (S c0 : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ :=
  DaftardarJafari.djmTerm (fun _ u ↦ c0 u) (abeLinearTimeOp B S) (abeNonlinTimeOp K)

/-- Definitional unfolding of `Papers.arxiv_2303_17265.abeDJMSeq`. -/
theorem abeDJMSeq_def (K B : ℝ → ℝ → ℝ) (S c0 : ℝ → ℝ) :
    abeDJMSeq K B S c0 =
      DaftardarJafari.djmTerm (fun _ u ↦ c0 u) (abeLinearTimeOp B S) (abeNonlinTimeOp K) := rfl

/-- Zeroth DJM aggregation-breakage term `c_0(t, u) = c0(u)`. -/
@[simp, grind =]
theorem abeDJMSeq_zero (K B : ℝ → ℝ → ℝ) (S c0 : ℝ → ℝ) (t u : ℝ) :
    abeDJMSeq K B S c0 0 t u = c0 u := by
  rw [abeDJMSeq_def, DaftardarJafari.djmTerm_zero]

/-- First DJM aggregation-breakage term `c_1(t, u) = L(c_0)(t, u) + N(c_0)(t, u)`. -/
theorem abeDJMSeq_one (K B : ℝ → ℝ → ℝ) (S c0 : ℝ → ℝ) (t u : ℝ) :
    abeDJMSeq K B S c0 1 t u =
      abeLinearTimeOp B S (abeDJMSeq K B S c0 0) t u +
        abeNonlinTimeOp K (abeDJMSeq K B S c0 0) t u := by
  rw [abeDJMSeq_def, DaftardarJafari.djmTerm_one, DaftardarJafari.djmTerm_zero]
  rfl

/-- General `n`-th Daftardar–Jafari partial sum `∑ m ≤ n, c_m(t, u)` for the coupled
aggregation-breakage initial-value problem. -/
def abeDJMSum (K B : ℝ → ℝ → ℝ) (S c0 : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ :=
  DaftardarJafari.djmPartialSumAdd (fun _ u ↦ c0 u) (abeLinearTimeOp B S) (abeNonlinTimeOp K)

/-- Definitional unfolding of `Papers.arxiv_2303_17265.abeDJMSum`. -/
theorem abeDJMSum_def (K B : ℝ → ℝ → ℝ) (S c0 : ℝ → ℝ) :
    abeDJMSum K B S c0 =
      DaftardarJafari.djmPartialSumAdd (fun _ u ↦ c0 u) (abeLinearTimeOp B S)
        (abeNonlinTimeOp K) := rfl

@[simp, grind =]
theorem abeDJMSum_apply (K B : ℝ → ℝ → ℝ) (S c0 : ℝ → ℝ) (n : ℕ) (t u : ℝ) :
    abeDJMSum K B S c0 n t u = ∑ m ∈ Finset.range (n + 1), abeDJMSeq K B S c0 m t u := by
  rw [abeDJMSum_def, DaftardarJafari.djmPartialSumAdd_def]
  simp only [Finset.sum_apply, abeDJMSeq_def]

/-- Higher-order DJM aggregation-breakage recurrence:
`c_{m + 2}(t, u) = L(c_{m + 1})(t, u) + (N(S_{m + 1})(t, u) - N(S_m)(t, u))`. -/
theorem abeDJMSeq_succ (K B : ℝ → ℝ → ℝ) (S c0 : ℝ → ℝ) (m : ℕ) (t u : ℝ) :
    abeDJMSeq K B S c0 (m + 2) t u =
      abeLinearTimeOp B S (abeDJMSeq K B S c0 (m + 1)) t u +
        (abeNonlinTimeOp K (abeDJMSum K B S c0 (m + 1)) t u -
          abeNonlinTimeOp K (abeDJMSum K B S c0 m) t u) := by
  rw [abeDJMSeq_def, DaftardarJafari.djmTerm_succ,
    DaftardarJafari.djmNonlinTerm_succ_eq_sub_djmPartialSumAdd]
  rfl

/-- **Tonelli–Fubini first-moment conservation for constant-kernel coagulation**: for measurable
`f : ℝ → ℝ` nonnegative on `(0, ∞)` with integrable `0`-th and `1`-st moments on `(0, ∞)`,
`u ↦ u * aggregationOp constAggregationKernel (fun _ ↦ f) t u` is integrable on `(0, ∞)` and its
integral vanishes identically. -/
theorem integral_mul_aggregationOp_const_eq_zero {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ u : ℝ, 0 < u → 0 ≤ f u) (hf_int : IntegrableOn f (Set.Ioi 0))
    (hf_mul_int : IntegrableOn (fun u : ℝ ↦ u * f u) (Set.Ioi 0)) (t : ℝ) :
    IntegrableOn (fun u : ℝ ↦ u * aggregationOp constAggregationKernel (fun _ ↦ f) t u)
      (Set.Ioi 0) ∧
      (∫ u in Set.Ioi 0, u * aggregationOp constAggregationKernel (fun _ ↦ f) t u) = 0 := by
  let μplus : Measure ℝ := volume.restrict (Set.Ioi 0)
  let M₀ : ℝ := ∫ v in Set.Ioi 0, f v
  let M₁ : ℝ := ∫ v in Set.Ioi 0, v * f v
  let g : ℝ → ℝ → ℝ := fun u v ↦ if v < u then u * (f v * f (u - v)) else 0
  have hg_meas : Measurable (Function.uncurry g) := by
    change Measurable fun p : ℝ × ℝ ↦ if p.2 < p.1 then p.1 * (f p.2 * f (p.1 - p.2)) else 0
    exact Measurable.ite (isOpen_lt continuous_snd continuous_fst).measurableSet
      (measurable_fst.mul ((hf_meas.comp measurable_snd).mul
        (hf_meas.comp (measurable_fst.sub measurable_snd)))) measurable_const
  have hg_nonneg : ∀ u > 0, ∀ v > 0, 0 ≤ g u v := fun u _ v hv ↦ by
    dsimp only [g]; split_ifs with hvu
    · exact mul_nonneg (hv.trans hvu).le
        (mul_nonneg (hf_nonneg v hv) (hf_nonneg (u - v) (sub_pos.mpr hvu)))
    · exact le_rfl
  have hslice_v : ∀ v > 0, Integrable (fun u ↦ g u v) μplus ∧
      (∫ u, g u v ∂μplus) = f v * M₁ + (v * f v) * M₀ := fun v hv ↦ by
    have heq : ∀ u ∈ Set.Ioi (0 : ℝ),
        g u v = (Set.Ioi v).indicator (fun u ↦ u * (f v * f (u - v))) u := fun u _ ↦ by
      dsimp only [g]; by_cases hvu : v < u
      · rw [ite_eq_left hvu, Set.indicator_of_mem hvu]
      · rw [ite_eq_right hvu, Set.indicator_of_notMem hvu]
    have hpre : (· + v) ⁻¹' Set.Ioi v = Set.Ioi (0 : ℝ) := by ext w; simp
    have hcomp_int : IntegrableOn (fun w : ℝ ↦ (w + v) * (f v * f w)) (Set.Ioi 0) := by
      have hdecomp : (fun w : ℝ ↦ (w + v) * (f v * f w)) =
          fun w ↦ f v * (w * f w) + (v * f v) * f w := by ext w; ring
      rw [hdecomp]
      exact (hf_mul_int.const_mul (f v)).add (hf_int.const_mul (v * f v))
    have hIoi_v_int : IntegrableOn (fun u : ℝ ↦ u * (f v * f (u - v))) (Set.Ioi v) := by
      have hmp := (measurePreserving_add_right volume v).integrableOn_comp_preimage
        (Homeomorph.addRight v).measurableEmbedding (s := Set.Ioi v)
        (f := fun u : ℝ ↦ u * (f v * f (u - v)))
      rw [hpre] at hmp
      refine hmp.mp (hcomp_int.congr_fun (fun w _ ↦ ?_) measurableSet_Ioi)
      dsimp only [Function.comp_apply]
      rw [add_sub_cancel_right]
    have hint_ind : Integrable
        ((Set.Ioi v).indicator (fun u : ℝ ↦ u * (f v * f (u - v)))) μplus := by
      rw [integrable_indicator_iff measurableSet_Ioi]
      change Integrable _ (μplus.restrict (Set.Ioi v))
      rw [Measure.restrict_restrict measurableSet_Ioi,
        Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hv.le)]
      exact hIoi_v_int
    refine ⟨hint_ind.congr ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun u hu ↦ (heq u hu).symm)), ?_⟩
    have hshift := (measurePreserving_add_right volume v).setIntegral_preimage_emb
      (Homeomorph.addRight v).measurableEmbedding
      (fun u : ℝ ↦ u * (f v * f (u - v))) (Set.Ioi v)
    rw [hpre] at hshift
    rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hv.le), ← hshift,
      setIntegral_congr_fun measurableSet_Ioi fun w _ ↦
        (by rw [add_sub_cancel_right]; ring :
          (w + v) * (f v * f (w + v - v)) = f v * (w * f w) + (v * f v) * f w),
      integral_add (hf_mul_int.const_mul (f v)) (hf_int.const_mul (v * f v)),
      integral_const_mul, integral_const_mul]
  have houter_v_int : IntegrableOn (fun v : ℝ ↦ f v * M₁ + (v * f v) * M₀) (Set.Ioi 0) :=
    (hf_int.mul_const M₁).add (hf_mul_int.mul_const M₀)
  have hg_prod : Integrable (Function.uncurry g) (μplus.prod μplus) := by
    rw [integrable_prod_iff' hg_meas.aestronglyMeasurable]
    refine ⟨(ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun v hv ↦ (hslice_v v hv).1),
      houter_v_int.congr_fun (fun v hv ↦ (hslice_v v hv).2.symm.trans
        (setIntegral_congr_fun measurableSet_Ioi fun u hu ↦
          (Real.norm_of_nonneg (hg_nonneg u hu v hv)).symm)) measurableSet_Ioi⟩
  have hslice_u : ∀ u > 0, (∫ v, g u v ∂μplus) = u * ∫ v in Set.Ioo 0 u, f v * f (u - v) :=
      fun u hu ↦ by
    have heq : ∀ v ∈ Set.Ioi (0 : ℝ),
        g u v = (Set.Ioo 0 u).indicator (fun v ↦ u * (f v * f (u - v))) v := fun v hv ↦ by
      dsimp only [g]; by_cases hvu : v < u
      · have hm : v ∈ Set.Ioo 0 u := ⟨hv, hvu⟩
        rw [ite_eq_left hvu, Set.indicator_of_mem hm]
      · have hnm : v ∉ Set.Ioo 0 u := fun hm ↦ hvu hm.2
        rw [ite_eq_right hvu, Set.indicator_of_notMem hnm]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self, integral_const_mul]
  have hbirth_int : IntegrableOn
      (fun u : ℝ ↦ (1 / 2 : ℝ) * (u * ∫ v in Set.Ioo 0 u, f v * f (u - v))) (Set.Ioi 0) :=
    (IntegrableOn.congr_fun hg_prod.integral_prod_left (fun u hu ↦ hslice_u u hu)
      measurableSet_Ioi).const_mul (1 / 2 : ℝ)
  have hdeath_int : IntegrableOn (fun u : ℝ ↦ (u * f u) * M₀) (Set.Ioi 0) :=
    hf_mul_int.mul_const M₀
  have hop_eq : ∀ u ∈ Set.Ioi (0 : ℝ),
      u * aggregationOp constAggregationKernel (fun _ ↦ f) t u =
        (1 / 2 : ℝ) * (u * ∫ v in Set.Ioo 0 u, f v * f (u - v)) - (u * f u) * M₀ := fun u _ ↦ by
    rw [aggregationOp_apply]
    have hb : (∫ v in Set.Ioo 0 u, constAggregationKernel v (u - v) * f v * f (u - v)) =
        ∫ v in Set.Ioo 0 u, f v * f (u - v) :=
      setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp
    have hd : (∫ v in Set.Ioi 0, constAggregationKernel u v * f u * f v) = f u * M₀ := by
      rw [setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ (by simp :
        constAggregationKernel u v * f u * f v = f u * f v), integral_const_mul]
    rw [hb, hd]; ring
  refine ⟨(hbirth_int.sub hdeath_int).congr_fun (fun u hu ↦ (hop_eq u hu).symm)
    measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hop_eq, integral_sub hbirth_int hdeath_int,
    integral_const_mul]
  have hbirth_val : (∫ u in Set.Ioi 0, u * ∫ v in Set.Ioo 0 u, f v * f (u - v)) =
      2 * M₁ * M₀ := by
    calc (∫ u in Set.Ioi 0, u * ∫ v in Set.Ioo 0 u, f v * f (u - v))
        = ∫ u in Set.Ioi 0, ∫ v, g u v ∂μplus :=
          setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ (hslice_u u hu).symm
      _ = ∫ v in Set.Ioi 0, ∫ u, g u v ∂μplus := integral_integral_swap hg_prod
      _ = ∫ v in Set.Ioi 0, (f v * M₁ + (v * f v) * M₀) :=
          setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ (hslice_v v hv).2
      _ = (∫ v in Set.Ioi 0, f v * M₁) + ∫ v in Set.Ioi 0, (v * f v) * M₀ :=
          integral_add (hf_int.mul_const M₁) (hf_mul_int.mul_const M₀)
      _ = M₀ * M₁ + M₁ * M₀ := by rw [integral_mul_const, integral_mul_const]
      _ = 2 * M₁ * M₀ := by ring
  rw [hbirth_val, integral_mul_const]; ring

end ABEDJMBridge

/-! ### 2. Shared Polynomial-Exponential Operator and Moment Helpers -/

section ABEHelpers

private lemma intervalIntegral_quad_poly (α₀ α₁ α₂ t : ℝ) :
    (∫ s in (0 : ℝ)..t, (α₀ + α₁ * s + α₂ * s ^ 2)) =
      α₀ * t + α₁ * (t ^ 2 / 2) + α₂ * (t ^ 3 / 3) := by
  have h0 : IntervalIntegrable (fun _ : ℝ ↦ α₀) volume 0 t := intervalIntegrable_const
  have h1 : IntervalIntegrable (fun s : ℝ ↦ α₁ * s) volume 0 t :=
    intervalIntegral.intervalIntegrable_id.const_mul α₁
  have h2 : IntervalIntegrable (fun s : ℝ ↦ α₂ * s ^ 2) volume 0 t :=
    (intervalIntegral.intervalIntegrable_pow 2).const_mul α₂
  rw [intervalIntegral.integral_add (h0.add h1) h2, intervalIntegral.integral_add h0 h1,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow]
  norm_num; ring

private lemma densityMoment_add (j : ℕ) {f g : ℝ → ℝ}
    (hf : IntegrableOn (fun u : ℝ ↦ u ^ j * f u) (Set.Ioi 0))
    (hg : IntegrableOn (fun u : ℝ ↦ u ^ j * g u) (Set.Ioi 0)) :
    densityMoment j (fun u ↦ f u + g u) = densityMoment j f + densityMoment j g := by
  rw [densityMoment_apply, densityMoment_apply, densityMoment_apply,
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ (by ring :
      u ^ j * (f u + g u) = u ^ j * f u + u ^ j * g u), integral_add hf hg]

private lemma integrableOn_moment_monomial (j k : ℕ) {a : ℝ} (ha : 0 < a) (c : ℝ) :
    IntegrableOn (fun u : ℝ ↦ u ^ j * (c * (u ^ k * Real.exp (-(a * u))))) (Set.Ioi 0) := by
  have heq : (fun u : ℝ ↦ u ^ j * (c * (u ^ k * Real.exp (-(a * u))))) =
      fun u ↦ c * (u ^ (j + k) * Real.exp (-(a * u))) := by
    ext u; rw [pow_add]; ring
  rw [heq]
  exact (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (j + k) ha).const_mul c

private lemma densityMoment_monomial (j k : ℕ) {a : ℝ} (ha : 0 < a) (c : ℝ) :
    densityMoment j (fun u : ℝ ↦ c * (u ^ k * Real.exp (-(a * u)))) =
      c * (((j + k).factorial : ℝ) / a ^ (j + k + 1)) := by
  rw [densityMoment_apply,
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ (by rw [pow_add]; ring :
      u ^ j * (c * (u ^ k * Real.exp (-(a * u)))) = c * (u ^ (j + k) * Real.exp (-(a * u)))),
    integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi (j + k) ha]

private lemma densityMoment_finset_poly (j : ℕ) {a : ℝ} (ha : 0 < a) (s : Finset ℕ) (c : ℕ → ℝ) :
    densityMoment j (fun u : ℝ ↦ ∑ k ∈ s, c k * (u ^ k * Real.exp (-(a * u)))) =
      ∑ k ∈ s, c k * (((j + k).factorial : ℝ) / a ^ (j + k + 1)) := by
  rw [densityMoment_apply]
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum s fun k _ ↦ integrableOn_moment_monomial j k ha (c k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simpa only [densityMoment_apply] using densityMoment_monomial j k ha (c k)

private lemma integrableOn_binary_id_pow_exp (k : ℕ) {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    IntegrableOn (fun v : ℝ ↦ binaryBreakageKernel u v * (v ^ k * Real.exp (-(a * v))) * id v)
      (Set.Ioi u) := by
  refine IntegrableOn.congr_fun
    ((integrableOn_pow_mul_exp_neg_mul_Ioi_of_nonneg k ha hu.le).const_mul 2)
    (fun v hv ↦ ?_) measurableSet_Ioi
  have hv0 : v ≠ 0 := (hu.trans hv).ne'
  rw [binaryBreakageKernel_of_le hv.le, id_eq]; field_simp

private lemma breakageOp_binary_id_pow_exp (k : ℕ) {a u : ℝ} (hu : 0 < u) (s : ℝ) :
    breakageOp binaryBreakageKernel id (fun _ v ↦ v ^ k * Real.exp (-(a * v))) s u =
      2 * (∫ v in Set.Ioi u, v ^ k * Real.exp (-(a * v))) - u ^ (k + 1) * Real.exp (-(a * u)) := by
  rw [breakageOp_apply,
    setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ (by
      have hv0 : v ≠ 0 := (hu.trans hv).ne'
      rw [binaryBreakageKernel_of_le hv.le, id_eq]; field_simp :
      binaryBreakageKernel u v * (v ^ k * Real.exp (-(a * v))) * id v =
        2 * (v ^ k * Real.exp (-(a * v)))),
    integral_const_mul, id_eq]
  ring

private lemma breakageOp_binary_id_zero_exp {a u : ℝ} (ha : 0 < a) (hu : 0 < u) (s : ℝ) :
    breakageOp binaryBreakageKernel id (fun _ v ↦ Real.exp (-(a * v))) s u =
      Real.exp (-(a * u)) * (2 / a - u) := by
  have h := breakageOp_binary_id_pow_exp 0 (a := a) hu s
  simp only [pow_zero, one_mul, zero_add, pow_one] at h
  rw [h, integral_Ioi_exp_neg_mul ha u]; ring

private lemma breakageOp_binary_id_one_exp {a u : ℝ} (ha : 0 < a) (hu : 0 < u) (s : ℝ) :
    breakageOp binaryBreakageKernel id (fun _ v ↦ v * Real.exp (-(a * v))) s u =
      Real.exp (-(a * u)) * (2 / a ^ 2 + 2 * u / a - u ^ 2) := by
  have h := breakageOp_binary_id_pow_exp 1 (a := a) hu s
  simp only [pow_one] at h
  rw [h, integral_Ioi_mul_exp_neg_mul ha u]; ring

private lemma breakageOp_binary_id_two_exp {a u : ℝ} (ha : 0 < a) (hu : 0 < u) (s : ℝ) :
    breakageOp binaryBreakageKernel id (fun _ v ↦ v ^ 2 * Real.exp (-(a * v))) s u =
      Real.exp (-(a * u)) * (4 / a ^ 3 + 4 * u / a ^ 2 + 2 * u ^ 2 / a - u ^ 3) := by
  have h := breakageOp_binary_id_pow_exp 2 (a := a) hu s
  rw [h, integral_Ioi_sq_mul_exp_neg_mul ha u]; ring

private lemma breakageOp_binary_id_three_exp {a u : ℝ} (ha : 0 < a) (hu : 0 < u) (s : ℝ) :
    breakageOp binaryBreakageKernel id (fun _ v ↦ v ^ 3 * Real.exp (-(a * v))) s u =
      Real.exp (-(a * u)) *
        (12 / a ^ 4 + 12 * u / a ^ 3 + 6 * u ^ 2 / a ^ 2 + 2 * u ^ 3 / a - u ^ 4) := by
  have h := breakageOp_binary_id_pow_exp 3 (a := a) hu s
  rw [h, integral_Ioi_pow_three_mul_exp_neg_mul ha u]; ring

private lemma breakageOp_binary_id_add {c₁ c₂ : ℝ → ℝ → ℝ} {u : ℝ} (s : ℝ)
    (h₁ : IntegrableOn (fun v ↦ binaryBreakageKernel u v * c₁ s v * id v) (Set.Ioi u))
    (h₂ : IntegrableOn (fun v ↦ binaryBreakageKernel u v * c₂ s v * id v) (Set.Ioi u)) :
    breakageOp binaryBreakageKernel id (fun τ v ↦ c₁ τ v + c₂ τ v) s u =
      breakageOp binaryBreakageKernel id c₁ s u + breakageOp binaryBreakageKernel id c₂ s u := by
  rw [breakageOp_apply, breakageOp_apply, breakageOp_apply,
    setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ (by ring :
      binaryBreakageKernel u v * (c₁ s v + c₂ s v) * id v =
        binaryBreakageKernel u v * c₁ s v * id v + binaryBreakageKernel u v * c₂ s v * id v),
    integral_add h₁ h₂]
  simp only [id_eq]; ring

private lemma breakageOp_binary_id_smul (r : ℝ → ℝ) (f : ℝ → ℝ) (s u : ℝ) :
    breakageOp binaryBreakageKernel id (fun τ v ↦ r τ * f v) s u =
      r s * breakageOp binaryBreakageKernel id (fun _ v ↦ f v) s u := by
  rw [breakageOp_apply, breakageOp_apply,
    setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ (by ring :
      binaryBreakageKernel u v * (r s * f v) * id v =
        r s * (binaryBreakageKernel u v * f v * id v)),
    integral_const_mul]
  simp only [id_eq]; ring

private lemma aggregationOp_const_congr_of_pos {c₁ c₂ : ℝ → ℝ → ℝ}
    (hc : ∀ s v : ℝ, 0 < v → c₁ s v = c₂ s v) (s : ℝ) {u : ℝ} (hu : 0 < u) :
    aggregationOp constAggregationKernel c₁ s u = aggregationOp constAggregationKernel c₂ s u := by
  rw [aggregationOp_apply, aggregationOp_apply, hc s u hu]
  congr 1
  · congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ by
      rw [hc s v hv.1, hc s (u - v) (sub_pos.mpr hv.2)]
  · exact setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ by
      rw [hc s v hv]

private lemma aggregationOp_const_mul_exp (a u : ℝ) (P : ℝ → ℝ → ℝ) (s : ℝ) :
    aggregationOp constAggregationKernel (fun τ v ↦ P τ v * Real.exp (-(a * v))) s u =
      (1 / 2 : ℝ) * Real.exp (-(a * u)) * (∫ v in Set.Ioo 0 u, P s v * P s (u - v)) -
        P s u * Real.exp (-(a * u)) * (∫ v in Set.Ioi 0, P s v * Real.exp (-(a * v))) := by
  rw [aggregationOp_apply]
  have hb : (∫ v in Set.Ioo 0 u,
      constAggregationKernel v (u - v) * (P s v * Real.exp (-(a * v))) *
        (P s (u - v) * Real.exp (-(a * (u - v))))) =
      Real.exp (-(a * u)) * (∫ v in Set.Ioo 0 u, P s v * P s (u - v)) := by
    rw [setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ (by
      simp only [constAggregationKernel_apply, one_mul]
      calc (P s v * Real.exp (-(a * v))) * (P s (u - v) * Real.exp (-(a * (u - v))))
          = (P s v * P s (u - v)) * (Real.exp (-(a * v)) * Real.exp (-(a * (u - v)))) := by ring
        _ = (P s v * P s (u - v)) * Real.exp (-(a * v) + -(a * (u - v))) := by
            rw [← Real.exp_add]
        _ = Real.exp (-(a * u)) * (P s v * P s (u - v)) := by
            rw [show -(a * v) + -(a * (u - v)) = -(a * u) by ring]; ring :
      constAggregationKernel v (u - v) * (P s v * Real.exp (-(a * v))) *
        (P s (u - v) * Real.exp (-(a * (u - v)))) =
        Real.exp (-(a * u)) * (P s v * P s (u - v))),
      integral_const_mul]
  have hd : (∫ v in Set.Ioi 0,
      constAggregationKernel u v * (P s u * Real.exp (-(a * u))) *
        (P s v * Real.exp (-(a * v)))) =
      P s u * Real.exp (-(a * u)) * (∫ v in Set.Ioi 0, P s v * Real.exp (-(a * v))) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ (by
      simp only [constAggregationKernel_apply, one_mul] :
      constAggregationKernel u v * (P s u * Real.exp (-(a * u))) *
        (P s v * Real.exp (-(a * v))) =
        (P s u * Real.exp (-(a * u))) * (P s v * Real.exp (-(a * v)))),
      integral_const_mul]
  rw [hb, hd]; ring

private lemma integral_Ioo_beta (p q : ℕ) {u : ℝ} (hu : 0 < u) (c : ℝ) :
    (∫ v in Set.Ioo 0 u, c * (v ^ p * (u - v) ^ q)) =
      c * (((p.factorial * q.factorial : ℝ) / ((p + q + 1).factorial : ℝ)) * u ^ (p + q + 1)) := by
  rw [integral_const_mul, integral_Ioo_pow_mul_sub_pow p q hu.le]

private lemma integrableOn_Ioo_beta (p q : ℕ) (u c : ℝ) :
    IntegrableOn (fun v : ℝ ↦ c * (v ^ p * (u - v) ^ q)) (Set.Ioo 0 u) :=
  (integrableOn_Ioo_pow_mul_sub_pow p q u).const_mul c

private lemma integral_Ioo_finset_beta {u : ℝ} (hu : 0 < u) (s : Finset ℕ)
    (c : ℕ → ℝ) (p q : ℕ → ℕ) :
    (∫ v in Set.Ioo 0 u, ∑ i ∈ s, c i * (v ^ p i * (u - v) ^ q i)) =
      ∑ i ∈ s, c i *
        ((((p i).factorial * (q i).factorial : ℝ) / ((p i + q i + 1).factorial : ℝ)) *
          u ^ (p i + q i + 1)) := by
  rw [integral_finsetSum s fun i _ ↦ integrableOn_Ioo_beta (p i) (q i) u (c i)]
  exact Finset.sum_congr rfl fun i _ ↦ integral_Ioo_beta (p i) (q i) hu (c i)

end ABEHelpers

/-! ### 3. ABE Example 1 (`K(x, y) = 1`, `S(v) = v`, `B(u, v) = 2 / v`, `c(0, u) = exp (-u)`) -/

section ABEExample1

/-- Zeroth DJM term `c_0(t, u) = exp (-u)` for Aggregation-Breakage Example 1. -/
def abeEx1Term0 (_t u : ℝ) : ℝ := Real.exp (-u)

/-- Definitional unfolding of `Papers.arxiv_2303_17265.abeEx1Term0`. -/
theorem abeEx1Term0_def : abeEx1Term0 = fun _t u ↦ Real.exp (-u) := rfl

@[simp, grind =]
theorem abeEx1Term0_apply (t u : ℝ) : abeEx1Term0 t u = Real.exp (-u) := rfl

/-- First DJM term `c_1(t, u)` for Aggregation-Breakage Example 1 (`semi.tex` line 351). -/
def abeEx1Term1 (t u : ℝ) : ℝ :=
  t * (2 * Real.exp (-u) - Real.exp (-u) * u) + t * (-Real.exp (-u) + Real.exp (-u) * u / 2)

/-- Definitional unfolding of `Papers.arxiv_2303_17265.abeEx1Term1`. -/
theorem abeEx1Term1_def :
    abeEx1Term1 = fun t u ↦
      t * (2 * Real.exp (-u) - Real.exp (-u) * u) +
        t * (-Real.exp (-u) + Real.exp (-u) * u / 2) := rfl

@[simp, grind =]
theorem abeEx1Term1_apply (t u : ℝ) :
    abeEx1Term1 t u =
      t * (2 * Real.exp (-u) - Real.exp (-u) * u) +
        t * (-Real.exp (-u) + Real.exp (-u) * u / 2) := rfl

/-- Second DJM term `c_2(t, u)` for Aggregation-Breakage Example 1 (`semi.tex` line 352). -/
def abeEx1Term2 (t u : ℝ) : ℝ :=
  (1 / 4 : ℝ) * Real.exp (-u) * t ^ 2 * (2 - 4 * u + u ^ 2) -
    t * (-Real.exp (-u) + Real.exp (-u) * u / 2) +
    (1 / 144 : ℝ) * Real.exp (-u) * t *
      (72 * (-2 + u) - 18 * t * (6 + (-6 + u) * u) + t ^ 2 * (-24 + (-6 + u) ^ 2 * u))

/-- Definitional unfolding of `Papers.arxiv_2303_17265.abeEx1Term2`. -/
theorem abeEx1Term2_def :
    abeEx1Term2 = fun t u ↦
      (1 / 4 : ℝ) * Real.exp (-u) * t ^ 2 * (2 - 4 * u + u ^ 2) -
        t * (-Real.exp (-u) + Real.exp (-u) * u / 2) +
        (1 / 144 : ℝ) * Real.exp (-u) * t *
          (72 * (-2 + u) - 18 * t * (6 + (-6 + u) * u) + t ^ 2 * (-24 + (-6 + u) ^ 2 * u)) := rfl

@[simp, grind =]
theorem abeEx1Term2_apply (t u : ℝ) :
    abeEx1Term2 t u =
      (1 / 4 : ℝ) * Real.exp (-u) * t ^ 2 * (2 - 4 * u + u ^ 2) -
        t * (-Real.exp (-u) + Real.exp (-u) * u / 2) +
        (1 / 144 : ℝ) * Real.exp (-u) * t *
          (72 * (-2 + u) - 18 * t * (6 + (-6 + u) * u) + t ^ 2 * (-24 + (-6 + u) ^ 2 * u)) := rfl

/-- Three-term DJM partial sum `c_0 + c_1 + c_2` for Aggregation-Breakage Example 1. -/
def abeEx1PartialSum2 (t u : ℝ) : ℝ :=
  abeEx1Term0 t u + abeEx1Term1 t u + abeEx1Term2 t u

/-- Definitional unfolding of `Papers.arxiv_2303_17265.abeEx1PartialSum2`. -/
theorem abeEx1PartialSum2_def :
    abeEx1PartialSum2 = fun t u ↦ abeEx1Term0 t u + abeEx1Term1 t u + abeEx1Term2 t u := rfl

@[simp, grind =]
theorem abeEx1PartialSum2_apply (t u : ℝ) :
    abeEx1PartialSum2 t u = abeEx1Term0 t u + abeEx1Term1 t u + abeEx1Term2 t u := rfl

private lemma breakageOp_ex1_zero (s : ℝ) {u : ℝ} (hu : 0 < u) :
    breakageOp binaryBreakageKernel id (fun _ v ↦ Real.exp (-v)) s u =
      2 * Real.exp (-u) - Real.exp (-u) * u := by
  have heq : (fun _ v : ℝ ↦ Real.exp (-v)) = fun _ v : ℝ ↦ Real.exp (-(1 * v)) := by
    ext _ v; simp only [one_mul]
  rw [heq, breakageOp_binary_id_zero_exp one_pos hu s, one_mul]; ring

private lemma aggregationOp_ex1_zero (s : ℝ) {u : ℝ} (hu : 0 < u) :
    aggregationOp constAggregationKernel (fun _ v ↦ Real.exp (-v)) s u =
      -Real.exp (-u) + Real.exp (-u) * u / 2 := by
  have heq : (fun _ v : ℝ ↦ Real.exp (-v)) = fun _ v : ℝ ↦ (1 : ℝ) * Real.exp (-(1 * v)) := by
    ext _ v; simp only [one_mul]
  rw [heq, aggregationOp_const_mul_exp 1 u (fun _ _ ↦ 1) s, one_mul]
  have hb : (∫ _v in Set.Ioo 0 u, (1 : ℝ) * 1) = u := by
    simpa [Nat.factorial] using integral_Ioo_beta 0 0 hu 1
  have hd : (∫ v in Set.Ioi (0 : ℝ), (1 : ℝ) * Real.exp (-(1 * v))) = 1 := by
    simpa [Nat.factorial] using TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 one_pos
  rw [hb, hd]; ring

/-- Zeroth DJM iterate for ABE Example 1 equals `abeEx1Term0`. -/
theorem abeDJMSeq_ex1_zero (t u : ℝ) :
    abeDJMSeq constAggregationKernel binaryBreakageKernel id (fun v ↦ Real.exp (-v)) 0 t u =
      abeEx1Term0 t u := by
  simp

/-- First DJM iterate for ABE Example 1 equals `abeEx1Term1` for all `t : ℝ` and `0 < u`. -/
theorem abeDJMSeq_ex1_one (t : ℝ) {u : ℝ} (hu : 0 < u) :
    abeDJMSeq constAggregationKernel binaryBreakageKernel id (fun v ↦ Real.exp (-v)) 1 t u =
      abeEx1Term1 t u := by
  rw [abeDJMSeq_one]
  have h0 : abeDJMSeq constAggregationKernel binaryBreakageKernel id (fun v ↦ Real.exp (-v)) 0 =
      fun _ v ↦ Real.exp (-v) := by
    ext _ v; exact abeDJMSeq_zero _ _ _ _ _ v
  rw [h0, abeLinearTimeOp_apply, abeNonlinTimeOp_apply,
    intervalIntegral.integral_congr fun s _ ↦ breakageOp_ex1_zero s hu,
    intervalIntegral.integral_congr fun s _ ↦ aggregationOp_ex1_zero s hu,
    intervalIntegral.integral_const, intervalIntegral.integral_const,
    smul_eq_mul, smul_eq_mul, sub_zero, abeEx1Term1_apply]

private lemma abeEx1Term1_poly_form (s v : ℝ) :
    abeEx1Term1 s v =
      s * Real.exp (-(1 * v)) + (-(s / 2)) * (v * Real.exp (-(1 * v))) := by
  rw [abeEx1Term1_apply]; simp only [one_mul]; ring

private lemma breakageOp_ex1_one (s : ℝ) {u : ℝ} (hu : 0 < u) :
    breakageOp binaryBreakageKernel id
        (abeDJMSeq constAggregationKernel binaryBreakageKernel id (fun v ↦ Real.exp (-v)) 1) s u =
      s * ((1 / 2 : ℝ) * Real.exp (-u) * (2 - 4 * u + u ^ 2)) := by
  have hcongr : breakageOp binaryBreakageKernel id
      (abeDJMSeq constAggregationKernel binaryBreakageKernel id (fun v ↦ Real.exp (-v)) 1) s u =
      breakageOp binaryBreakageKernel id abeEx1Term1 s u := by
    rw [breakageOp_apply, breakageOp_apply, abeDJMSeq_ex1_one s hu]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ by
      rw [abeDJMSeq_ex1_one s (hu.trans hv)]
  rw [hcongr]
  have hsplit : abeEx1Term1 = fun τ v ↦
      τ * Real.exp (-(1 * v)) + (-(τ / 2)) * (v * Real.exp (-(1 * v))) :=
    funext fun τ ↦ funext fun v ↦ abeEx1Term1_poly_form τ v
  rw [hsplit,
    breakageOp_binary_id_add s
      (IntegrableOn.congr_fun
        ((integrableOn_binary_id_pow_exp 0 one_pos hu).const_mul s)
        (fun v _ ↦ by simp only [pow_zero, one_mul]; ring) measurableSet_Ioi)
      (IntegrableOn.congr_fun
        ((integrableOn_binary_id_pow_exp 1 one_pos hu).const_mul (-(s / 2)))
        (fun v _ ↦ by simp only [pow_one]; ring) measurableSet_Ioi),
    breakageOp_binary_id_smul (fun τ ↦ τ) (fun v ↦ Real.exp (-(1 * v))) s u,
    breakageOp_binary_id_smul (fun τ ↦ -(τ / 2)) (fun v ↦ v * Real.exp (-(1 * v))) s u,
    breakageOp_binary_id_zero_exp one_pos hu s, breakageOp_binary_id_one_exp one_pos hu s,
    one_mul]
  ring

private lemma aggregationOp_ex1_sum1 (s : ℝ) {u : ℝ} (hu : 0 < u) :
    aggregationOp constAggregationKernel
        (abeDJMSum constAggregationKernel binaryBreakageKernel id (fun v ↦ Real.exp (-v)) 1) s u =
      (1 / 144 : ℝ) * Real.exp (-u) *
        (72 * (-2 + u) + (-36 * (6 + (-6 + u) * u)) * s +
          (3 * (-24 + (-6 + u) ^ 2 * u)) * s ^ 2) := by
  let P : ℝ → ℝ → ℝ := fun τ v ↦ (1 + τ) + (-(τ / 2)) * v
  have hcongr : aggregationOp constAggregationKernel
      (abeDJMSum constAggregationKernel binaryBreakageKernel id (fun v ↦ Real.exp (-v)) 1) s u =
      aggregationOp constAggregationKernel (fun τ v ↦ P τ v * Real.exp (-(1 * v))) s u := by
    refine aggregationOp_const_congr_of_pos (fun τ v hv ↦ ?_) s hu
    rw [abeDJMSum_apply, Finset.sum_range_succ, Finset.sum_range_one, abeDJMSeq_ex1_zero,
      abeDJMSeq_ex1_one τ hv]
    dsimp only [P]; simp only [abeEx1Term0_apply, abeEx1Term1_apply, one_mul]; ring
  rw [hcongr, aggregationOp_const_mul_exp 1 u P s, one_mul]
  have hb_eq : (fun v : ℝ ↦ P s v * P s (u - v)) =
      fun v ↦ ((1 + s) ^ 2 + (1 + s) * (-(s / 2)) * u) * (v ^ 0 * (u - v) ^ 0) +
        (-(s / 2)) ^ 2 * (v ^ 1 * (u - v) ^ 1) := by
    ext v; dsimp only [P]; simp only [pow_zero, pow_one]; ring
  have hb : (∫ v in Set.Ioo 0 u, P s v * P s (u - v)) =
      ((1 + s) ^ 2 + (1 + s) * (-(s / 2)) * u) * u +
        (-(s / 2)) ^ 2 * ((1 / 6 : ℝ) * u ^ 3) := by
    rw [hb_eq, integral_add (integrableOn_Ioo_beta 0 0 u _) (integrableOn_Ioo_beta 1 1 u _),
      integral_Ioo_beta 0 0 hu, integral_Ioo_beta 1 1 hu]
    simp only [Nat.factorial]; norm_num
  have hd_eq : (fun v : ℝ ↦ P s v * Real.exp (-(1 * v))) =
      fun v ↦ (1 + s) * (v ^ 0 * Real.exp (-(1 * v))) +
        (-(s / 2)) * (v ^ 1 * Real.exp (-(1 * v))) := by
    ext v; dsimp only [P]; simp only [pow_zero, pow_one]; ring
  have hd : (∫ v in Set.Ioi (0 : ℝ), P s v * Real.exp (-(1 * v))) = 1 + s / 2 := by
    rw [hd_eq,
      integral_add ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 one_pos).const_mul _)
        ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 one_pos).const_mul _),
      integral_const_mul, integral_const_mul,
      TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 one_pos,
      TauCeti.integral_pow_mul_exp_neg_mul_Ioi 1 one_pos]
    simp only [Nat.factorial]; norm_num; ring
  rw [hb, hd]; dsimp only [P]; ring

/-- Second DJM iterate for ABE Example 1 equals `abeEx1Term2` for all `t : ℝ` and `0 < u`. -/
theorem abeDJMSeq_ex1_two (t : ℝ) {u : ℝ} (hu : 0 < u) :
    abeDJMSeq constAggregationKernel binaryBreakageKernel id (fun v ↦ Real.exp (-v)) 2 t u =
      abeEx1Term2 t u := by
  rw [abeDJMSeq_succ constAggregationKernel binaryBreakageKernel id (fun v ↦ Real.exp (-v)) 0 t u,
    abeLinearTimeOp_apply, abeNonlinTimeOp_apply, abeNonlinTimeOp_apply]
  have hsum0 : abeDJMSum constAggregationKernel binaryBreakageKernel id (fun v ↦ Real.exp (-v)) 0 =
      fun _ v ↦ Real.exp (-v) := by
    ext _ v; rw [abeDJMSum_apply, Finset.sum_range_one, abeDJMSeq_zero]
  rw [hsum0,
    intervalIntegral.integral_congr fun s _ ↦ breakageOp_ex1_one s hu,
    intervalIntegral.integral_congr fun s _ ↦ aggregationOp_ex1_sum1 s hu,
    intervalIntegral.integral_congr fun s _ ↦ aggregationOp_ex1_zero s hu,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    intervalIntegral_quad_poly, intervalIntegral.integral_const, integral_id,
    smul_eq_mul, sub_zero, abeEx1Term2_apply]
  ring

/-- Three-term DJM partial sum for ABE Example 1 equals `abeEx1PartialSum2` for `0 < u`. -/
theorem abeDJMSum_ex1_two (t : ℝ) {u : ℝ} (hu : 0 < u) :
    abeDJMSum constAggregationKernel binaryBreakageKernel id (fun v ↦ Real.exp (-v)) 2 t u =
      abeEx1PartialSum2 t u := by
  rw [abeDJMSum_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    abeDJMSeq_ex1_zero, abeDJMSeq_ex1_one t hu, abeDJMSeq_ex1_two t hu, abeEx1PartialSum2_apply]

private lemma abeEx1Term1_moment_eq (j : ℕ) (t : ℝ) :
    densityMoment j (abeEx1Term1 t) =
      t * (((j.factorial : ℝ)) - ((j + 1).factorial : ℝ) / 2) := by
  let c : ℕ → ℝ := fun k ↦ match k with | 0 => t | 1 => -(t / 2) | _ => 0
  have heq : abeEx1Term1 t = fun u ↦ ∑ k ∈ Finset.range 2, c k * (u ^ k * Real.exp (-(1 * u))) := by
    ext u
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, c, pow_zero,
      pow_one, one_mul, zero_add, abeEx1Term1_apply]
    ring
  rw [heq, densityMoment_finset_poly j one_pos (Finset.range 2) c]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, c, Nat.add_zero,
    zero_add, one_pow, div_one]
  ring

private lemma abeEx1Term2_moment_eq (j : ℕ) (t : ℝ) :
    densityMoment j (abeEx1Term2 t) =
      (-(1 / 4 : ℝ) * t ^ 2 - (1 / 6 : ℝ) * t ^ 3) * (j.factorial : ℝ) +
        (-(1 / 4 : ℝ) * t ^ 2 + (1 / 4 : ℝ) * t ^ 3) * ((j + 1).factorial : ℝ) +
        ((1 / 8 : ℝ) * t ^ 2 - (1 / 12 : ℝ) * t ^ 3) * ((j + 2).factorial : ℝ) +
        ((1 / 144 : ℝ) * t ^ 3) * ((j + 3).factorial : ℝ) := by
  let c : ℕ → ℝ := fun k ↦
    match k with
    | 0 => -(1 / 4 : ℝ) * t ^ 2 - (1 / 6 : ℝ) * t ^ 3
    | 1 => -(1 / 4 : ℝ) * t ^ 2 + (1 / 4 : ℝ) * t ^ 3
    | 2 => (1 / 8 : ℝ) * t ^ 2 - (1 / 12 : ℝ) * t ^ 3
    | 3 => (1 / 144 : ℝ) * t ^ 3
    | _ => 0
  have heq : abeEx1Term2 t = fun u ↦ ∑ k ∈ Finset.range 4, c k * (u ^ k * Real.exp (-(1 * u))) := by
    ext u
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, c, pow_zero,
      pow_one, one_mul, zero_add, abeEx1Term2_apply]
    ring
  rw [heq, densityMoment_finset_poly j one_pos (Finset.range 4) c]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, c, Nat.add_zero,
    zero_add, one_pow, div_one]

/-- Zeroth moment (`j = 0`) of `abeEx1Term0 t` is `1`. -/
theorem densityMoment_zero_abeEx1Term0 (t : ℝ) : densityMoment 0 (abeEx1Term0 t) = 1 := by
  have heq : abeEx1Term0 t = fun u ↦ (1 : ℝ) * (u ^ 0 * Real.exp (-(1 * u))) := by
    ext u; simp
  rw [heq, densityMoment_monomial 0 0 one_pos 1]; simp

/-- First moment (`j = 1`) of `abeEx1Term0 t` is `1`. -/
theorem densityMoment_one_abeEx1Term0 (t : ℝ) : densityMoment 1 (abeEx1Term0 t) = 1 := by
  have heq : abeEx1Term0 t = fun u ↦ (1 : ℝ) * (u ^ 0 * Real.exp (-(1 * u))) := by
    ext u; simp
  rw [heq, densityMoment_monomial 1 0 one_pos 1]; simp

/-- Second moment (`j = 2`) of `abeEx1Term0 t` is `2`. -/
theorem densityMoment_two_abeEx1Term0 (t : ℝ) : densityMoment 2 (abeEx1Term0 t) = 2 := by
  have heq : abeEx1Term0 t = fun u ↦ (1 : ℝ) * (u ^ 0 * Real.exp (-(1 * u))) := by
    ext u; simp
  rw [heq, densityMoment_monomial 2 0 one_pos 1]; norm_num [Nat.factorial]

/-- Zeroth moment (`j = 0`) of `abeEx1Term1 t` is `(1 / 2) * t`. -/
theorem densityMoment_zero_abeEx1Term1 (t : ℝ) :
    densityMoment 0 (abeEx1Term1 t) = (1 / 2 : ℝ) * t := by
  rw [abeEx1Term1_moment_eq 0 t]; norm_num [Nat.factorial]; ring

/-- First moment (`j = 1`) of `abeEx1Term1 t` vanishes identically. -/
theorem densityMoment_one_abeEx1Term1 (t : ℝ) : densityMoment 1 (abeEx1Term1 t) = 0 := by
  rw [abeEx1Term1_moment_eq 1 t]; norm_num [Nat.factorial]

/-- Second moment (`j = 2`) of `abeEx1Term1 t` is `-t`. -/
theorem densityMoment_two_abeEx1Term1 (t : ℝ) : densityMoment 2 (abeEx1Term1 t) = -t := by
  rw [abeEx1Term1_moment_eq 2 t]; norm_num [Nat.factorial]

/-- Zeroth moment (`j = 0`) of `abeEx1Term2 t` is `-(1 / 4) * t ^ 2 - (1 / 24) * t ^ 3`. -/
theorem densityMoment_zero_abeEx1Term2 (t : ℝ) :
    densityMoment 0 (abeEx1Term2 t) = -(1 / 4 : ℝ) * t ^ 2 - (1 / 24 : ℝ) * t ^ 3 := by
  rw [abeEx1Term2_moment_eq 0 t]; norm_num [Nat.factorial]; ring

/-- First moment (`j = 1`) of `abeEx1Term2 t` vanishes identically. -/
theorem densityMoment_one_abeEx1Term2 (t : ℝ) : densityMoment 1 (abeEx1Term2 t) = 0 := by
  rw [abeEx1Term2_moment_eq 1 t]; norm_num [Nat.factorial]; ring

/-- Second moment (`j = 2`) of `abeEx1Term2 t` is `t ^ 2`. -/
theorem densityMoment_two_abeEx1Term2 (t : ℝ) : densityMoment 2 (abeEx1Term2 t) = t ^ 2 := by
  rw [abeEx1Term2_moment_eq 2 t]; norm_num [Nat.factorial]; ring

private lemma integrableOn_abeEx1Term0 (j : ℕ) :
    IntegrableOn (fun u : ℝ ↦ u ^ j * abeEx1Term0 0 u) (Set.Ioi 0) := by
  simpa using integrableOn_moment_monomial j 0 one_pos 1

private lemma integrableOn_abeEx1Term1 (j : ℕ) (t : ℝ) :
    IntegrableOn (fun u : ℝ ↦ u ^ j * abeEx1Term1 t u) (Set.Ioi 0) := by
  have heq : (fun u : ℝ ↦ u ^ j * abeEx1Term1 t u) =
      fun u ↦ u ^ j * (t * (u ^ 0 * Real.exp (-(1 * u)))) +
        u ^ j * (-(t / 2) * (u ^ 1 * Real.exp (-(1 * u)))) := by
    ext u; simp only [pow_zero, pow_one, one_mul, abeEx1Term1_apply]; ring
  rw [heq]
  exact (integrableOn_moment_monomial j 0 one_pos t).add
    (integrableOn_moment_monomial j 1 one_pos (-(t / 2)))

private lemma integrableOn_abeEx1Term2 (j : ℕ) (t : ℝ) :
    IntegrableOn (fun u : ℝ ↦ u ^ j * abeEx1Term2 t u) (Set.Ioi 0) := by
  have heq : (fun u : ℝ ↦ u ^ j * abeEx1Term2 t u) =
      fun u ↦
        (u ^ j * ((-(1 / 4 : ℝ) * t ^ 2 - (1 / 6 : ℝ) * t ^ 3) *
            (u ^ 0 * Real.exp (-(1 * u)))) +
          u ^ j * ((-(1 / 4 : ℝ) * t ^ 2 + (1 / 4 : ℝ) * t ^ 3) *
            (u ^ 1 * Real.exp (-(1 * u))))) +
        (u ^ j * (((1 / 8 : ℝ) * t ^ 2 - (1 / 12 : ℝ) * t ^ 3) *
            (u ^ 2 * Real.exp (-(1 * u)))) +
          u ^ j * (((1 / 144 : ℝ) * t ^ 3) * (u ^ 3 * Real.exp (-(1 * u))))) := by
    ext u; simp only [pow_zero, pow_one, one_mul, abeEx1Term2_apply]; ring
  rw [heq]
  exact ((integrableOn_moment_monomial j 0 one_pos _).add
      (integrableOn_moment_monomial j 1 one_pos _)).add
    ((integrableOn_moment_monomial j 2 one_pos _).add
      (integrableOn_moment_monomial j 3 one_pos _))

private lemma densityMoment_abeEx1PartialSum2_eq (j : ℕ) (t : ℝ) :
    densityMoment j (abeEx1PartialSum2 t) =
      densityMoment j (abeEx1Term0 t) + densityMoment j (abeEx1Term1 t) +
        densityMoment j (abeEx1Term2 t) := by
  have heq : abeEx1PartialSum2 t =
      fun u ↦ (abeEx1Term0 t u + abeEx1Term1 t u) + abeEx1Term2 t u := by
    ext u; rw [abeEx1PartialSum2_apply]
  have h0 : IntegrableOn (fun u : ℝ ↦ u ^ j * abeEx1Term0 t u) (Set.Ioi 0) :=
    integrableOn_abeEx1Term0 j
  have h01 : IntegrableOn (fun u : ℝ ↦ u ^ j * (abeEx1Term0 t u + abeEx1Term1 t u)) (Set.Ioi 0) :=
    (h0.add (integrableOn_abeEx1Term1 j t)).congr_fun
      (fun u _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
  rw [heq, densityMoment_add j h01 (integrableOn_abeEx1Term2 j t),
    densityMoment_add j h0 (integrableOn_abeEx1Term1 j t)]

/-- Zeroth moment (`j = 0`) of `abeEx1PartialSum2 t` is
`1 + (1 / 2) * t - (1 / 4) * t ^ 2 - (1 / 24) * t ^ 3`. -/
theorem densityMoment_zero_abeEx1PartialSum2 (t : ℝ) :
    densityMoment 0 (abeEx1PartialSum2 t) =
      1 + (1 / 2 : ℝ) * t - (1 / 4 : ℝ) * t ^ 2 - (1 / 24 : ℝ) * t ^ 3 := by
  rw [densityMoment_abeEx1PartialSum2_eq 0 t, densityMoment_zero_abeEx1Term0,
    densityMoment_zero_abeEx1Term1, densityMoment_zero_abeEx1Term2]
  ring

/-- **Exact volume conservation for ABE Example 1**: `densityMoment 1 (abeEx1PartialSum2 t) = 1`
for all `t : ℝ`. -/
theorem densityMoment_one_abeEx1PartialSum2 (t : ℝ) :
    densityMoment 1 (abeEx1PartialSum2 t) = 1 := by
  rw [densityMoment_abeEx1PartialSum2_eq 1 t, densityMoment_one_abeEx1Term0,
    densityMoment_one_abeEx1Term1, densityMoment_one_abeEx1Term2]
  ring

/-- Second moment (`j = 2`) of `abeEx1PartialSum2 t` is `2 - t + t ^ 2`. -/
theorem densityMoment_two_abeEx1PartialSum2 (t : ℝ) :
    densityMoment 2 (abeEx1PartialSum2 t) = 2 - t + t ^ 2 := by
  rw [densityMoment_abeEx1PartialSum2_eq 2 t, densityMoment_two_abeEx1Term0,
    densityMoment_two_abeEx1Term1, densityMoment_two_abeEx1Term2]
  ring

end ABEExample1

/-! ### 4. ABE Example 2 (`K = 1`, `S(v) = v`, `B(u, v) = 2 / v`, `c(0, u) = 4 u exp (-2 u)`) -/

section ABEExample2

/-- Zeroth DJM term `c_0(t, u) = 4 * u * exp (-2 * u)` for Aggregation-Breakage Example 2. -/
def abeEx2Term0 (_t u : ℝ) : ℝ := 4 * u * Real.exp (-2 * u)

/-- Definitional unfolding of `Papers.arxiv_2303_17265.abeEx2Term0`. -/
theorem abeEx2Term0_def : abeEx2Term0 = fun _t u ↦ 4 * u * Real.exp (-2 * u) := rfl

@[simp, grind =]
theorem abeEx2Term0_apply (t u : ℝ) : abeEx2Term0 t u = 4 * u * Real.exp (-2 * u) := rfl

/-- First DJM term `c_1(t, u)` for Aggregation-Breakage Example 2 (`semi.tex` line 379). -/
def abeEx2Term1 (t u : ℝ) : ℝ :=
  t * (-4 * Real.exp (-2 * u) * u + (4 / 3 : ℝ) * Real.exp (-2 * u) * u ^ 3) +
    t * (-4 * Real.exp (-2 * u) * u ^ 2 + Real.exp (-2 * u) * (2 + 4 * u))

/-- Definitional unfolding of `Papers.arxiv_2303_17265.abeEx2Term1`. -/
theorem abeEx2Term1_def :
    abeEx2Term1 = fun t u ↦
      t * (-4 * Real.exp (-2 * u) * u + (4 / 3 : ℝ) * Real.exp (-2 * u) * u ^ 3) +
        t * (-4 * Real.exp (-2 * u) * u ^ 2 + Real.exp (-2 * u) * (2 + 4 * u)) := rfl

@[simp, grind =]
theorem abeEx2Term1_apply (t u : ℝ) :
    abeEx2Term1 t u =
      t * (-4 * Real.exp (-2 * u) * u + (4 / 3 : ℝ) * Real.exp (-2 * u) * u ^ 3) +
        t * (-4 * Real.exp (-2 * u) * u ^ 2 + Real.exp (-2 * u) * (2 + 4 * u)) := rfl

/-- Second DJM term `c_2(t, u)` for Aggregation-Breakage Example 2 (`semi.tex` line 380, with
dummy variable `x` repaired to `u` and closing parenthesis placed after the `t ^ 2` polynomial). -/
def abeEx2Term2 (t u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-2 * u) * t ^ 2 - 2 * Real.exp (-2 * u) * t ^ 2 * u -
    Real.exp (-2 * u) * t ^ 2 * u ^ 2 + (8 / 3 : ℝ) * Real.exp (-2 * u) * t ^ 2 * u ^ 3 -
    (2 / 3 : ℝ) * Real.exp (-2 * u) * t ^ 2 * u ^ 4 -
    t * (-4 * Real.exp (-2 * u) * u + (4 / 3 : ℝ) * Real.exp (-2 * u) * u ^ 3) +
    (1 / 945 : ℝ) * Real.exp (-2 * u) * t *
      (1260 * u * (-3 + u ^ 2) +
        63 * t * (-15 + u * (-15 + 2 * u * (30 + u * (-5 + (-5 + u) * u)))) +
        t ^ 2 * (-315 + 2 * u * (315 + u * (315 + u *
          (-525 + u * (105 + u * (42 + (-14 + u) * u)))))))

/-- Definitional unfolding of `Papers.arxiv_2303_17265.abeEx2Term2`. -/
theorem abeEx2Term2_def :
    abeEx2Term2 = fun t u ↦
      (1 / 2 : ℝ) * Real.exp (-2 * u) * t ^ 2 - 2 * Real.exp (-2 * u) * t ^ 2 * u -
        Real.exp (-2 * u) * t ^ 2 * u ^ 2 + (8 / 3 : ℝ) * Real.exp (-2 * u) * t ^ 2 * u ^ 3 -
        (2 / 3 : ℝ) * Real.exp (-2 * u) * t ^ 2 * u ^ 4 -
        t * (-4 * Real.exp (-2 * u) * u + (4 / 3 : ℝ) * Real.exp (-2 * u) * u ^ 3) +
        (1 / 945 : ℝ) * Real.exp (-2 * u) * t *
          (1260 * u * (-3 + u ^ 2) +
            63 * t * (-15 + u * (-15 + 2 * u * (30 + u * (-5 + (-5 + u) * u)))) +
            t ^ 2 * (-315 + 2 * u * (315 + u * (315 + u *
              (-525 + u * (105 + u * (42 + (-14 + u) * u))))))) := rfl

@[simp, grind =]
theorem abeEx2Term2_apply (t u : ℝ) :
    abeEx2Term2 t u =
      (1 / 2 : ℝ) * Real.exp (-2 * u) * t ^ 2 - 2 * Real.exp (-2 * u) * t ^ 2 * u -
        Real.exp (-2 * u) * t ^ 2 * u ^ 2 + (8 / 3 : ℝ) * Real.exp (-2 * u) * t ^ 2 * u ^ 3 -
        (2 / 3 : ℝ) * Real.exp (-2 * u) * t ^ 2 * u ^ 4 -
        t * (-4 * Real.exp (-2 * u) * u + (4 / 3 : ℝ) * Real.exp (-2 * u) * u ^ 3) +
        (1 / 945 : ℝ) * Real.exp (-2 * u) * t *
          (1260 * u * (-3 + u ^ 2) +
            63 * t * (-15 + u * (-15 + 2 * u * (30 + u * (-5 + (-5 + u) * u)))) +
            t ^ 2 * (-315 + 2 * u * (315 + u * (315 + u *
              (-525 + u * (105 + u * (42 + (-14 + u) * u))))))) := rfl

/-- Three-term DJM partial sum `c_0 + c_1 + c_2` for Aggregation-Breakage Example 2. -/
def abeEx2PartialSum2 (t u : ℝ) : ℝ :=
  abeEx2Term0 t u + abeEx2Term1 t u + abeEx2Term2 t u

/-- Definitional unfolding of `Papers.arxiv_2303_17265.abeEx2PartialSum2`. -/
theorem abeEx2PartialSum2_def :
    abeEx2PartialSum2 = fun t u ↦ abeEx2Term0 t u + abeEx2Term1 t u + abeEx2Term2 t u := rfl

@[simp, grind =]
theorem abeEx2PartialSum2_apply (t u : ℝ) :
    abeEx2PartialSum2 t u = abeEx2Term0 t u + abeEx2Term1 t u + abeEx2Term2 t u := rfl

private lemma breakageOp_ex2_zero (s : ℝ) {u : ℝ} (hu : 0 < u) :
    breakageOp binaryBreakageKernel id (fun _ v ↦ 4 * v * Real.exp (-2 * v)) s u =
      -4 * Real.exp (-2 * u) * u ^ 2 + Real.exp (-2 * u) * (2 + 4 * u) := by
  have heq : (fun _ v : ℝ ↦ 4 * v * Real.exp (-2 * v)) =
      fun _ v : ℝ ↦ (4 : ℝ) * (v * Real.exp (-(2 * v))) := by
    ext _ v; ring_nf
  rw [heq, breakageOp_binary_id_smul (fun _ ↦ (4 : ℝ)) (fun v ↦ v * Real.exp (-(2 * v))) s u,
    breakageOp_binary_id_one_exp (by norm_num) hu s,
    show -(2 * u) = -2 * u by ring]
  ring

private lemma aggregationOp_ex2_zero (s : ℝ) {u : ℝ} (hu : 0 < u) :
    aggregationOp constAggregationKernel (fun _ v ↦ 4 * v * Real.exp (-2 * v)) s u =
      -4 * Real.exp (-2 * u) * u + (4 / 3 : ℝ) * Real.exp (-2 * u) * u ^ 3 := by
  have heq : (fun _ v : ℝ ↦ 4 * v * Real.exp (-2 * v)) =
      fun _ v : ℝ ↦ (4 * v) * Real.exp (-(2 * v)) := by
    ext _ v; ring_nf
  rw [heq, aggregationOp_const_mul_exp 2 u (fun _ v ↦ 4 * v) s,
    show -(2 * u) = -2 * u by ring]
  have hb_eq : (fun v : ℝ ↦ (4 * v) * (4 * (u - v))) =
      fun v ↦ (16 : ℝ) * (v ^ 1 * (u - v) ^ 1) := by
    ext v; simp only [pow_one]; ring
  have hb : (∫ v in Set.Ioo 0 u, (4 * v) * (4 * (u - v))) = (8 / 3 : ℝ) * u ^ 3 := by
    rw [hb_eq, integral_Ioo_beta 1 1 hu 16]; simp only [Nat.factorial]; norm_num; ring
  have hd_eq : (fun v : ℝ ↦ (4 * v) * Real.exp (-(2 * v))) =
      fun v ↦ (4 : ℝ) * (v ^ 1 * Real.exp (-(2 * v))) := by
    ext v; simp only [pow_one]; ring
  have hd : (∫ v in Set.Ioi (0 : ℝ), (4 * v) * Real.exp (-(2 * v))) = 1 := by
    rw [hd_eq, integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi 1 (by norm_num)]
    simp only [Nat.factorial]; norm_num
  rw [hb, hd]; ring

/-- Zeroth DJM iterate for ABE Example 2 equals `abeEx2Term0`. -/
theorem abeDJMSeq_ex2_zero (t u : ℝ) :
    abeDJMSeq constAggregationKernel binaryBreakageKernel id
        (fun v ↦ 4 * v * Real.exp (-2 * v)) 0 t u = abeEx2Term0 t u := by
  simp

/-- First DJM iterate for ABE Example 2 equals `abeEx2Term1` for all `t : ℝ` and `0 < u`. -/
theorem abeDJMSeq_ex2_one (t : ℝ) {u : ℝ} (hu : 0 < u) :
    abeDJMSeq constAggregationKernel binaryBreakageKernel id
        (fun v ↦ 4 * v * Real.exp (-2 * v)) 1 t u = abeEx2Term1 t u := by
  rw [abeDJMSeq_one]
  have h0 : abeDJMSeq constAggregationKernel binaryBreakageKernel id
      (fun v ↦ 4 * v * Real.exp (-2 * v)) 0 = fun _ v ↦ 4 * v * Real.exp (-2 * v) := by
    ext _ v; exact abeDJMSeq_zero _ _ _ _ _ v
  rw [h0, abeLinearTimeOp_apply, abeNonlinTimeOp_apply,
    intervalIntegral.integral_congr fun s _ ↦ breakageOp_ex2_zero s hu,
    intervalIntegral.integral_congr fun s _ ↦ aggregationOp_ex2_zero s hu,
    intervalIntegral.integral_const, intervalIntegral.integral_const,
    smul_eq_mul, smul_eq_mul, sub_zero, abeEx2Term1_apply]
  ring

private lemma breakageOp_ex2_one (s : ℝ) {u : ℝ} (hu : 0 < u) :
    breakageOp binaryBreakageKernel id
        (abeDJMSeq constAggregationKernel binaryBreakageKernel id
          (fun v ↦ 4 * v * Real.exp (-2 * v)) 1) s u =
      s * (Real.exp (-2 * u) - 4 * Real.exp (-2 * u) * u - 2 * Real.exp (-2 * u) * u ^ 2 +
        (16 / 3 : ℝ) * Real.exp (-2 * u) * u ^ 3 - (4 / 3 : ℝ) * Real.exp (-2 * u) * u ^ 4) := by
  have hcongr : breakageOp binaryBreakageKernel id
      (abeDJMSeq constAggregationKernel binaryBreakageKernel id
        (fun v ↦ 4 * v * Real.exp (-2 * v)) 1) s u =
      breakageOp binaryBreakageKernel id abeEx2Term1 s u := by
    rw [breakageOp_apply, breakageOp_apply, abeDJMSeq_ex2_one s hu]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ by
      rw [abeDJMSeq_ex2_one s (hu.trans hv)]
  rw [hcongr]
  have hsplit : abeEx2Term1 = fun τ v ↦
      ((2 * τ) * Real.exp (-(2 * v)) + (-4 * τ) * (v ^ 2 * Real.exp (-(2 * v)))) +
        ((4 / 3 : ℝ) * τ) * (v ^ 3 * Real.exp (-(2 * v))) := by
    ext τ v; rw [abeEx2Term1_apply, show -(2 * v) = -2 * v by ring]; ring
  have hi0 : IntegrableOn
      (fun v ↦ binaryBreakageKernel u v * ((2 * s) * Real.exp (-(2 * v))) * id v) (Set.Ioi u) :=
    IntegrableOn.congr_fun
      ((integrableOn_binary_id_pow_exp 0 (a := 2) (by norm_num) hu).const_mul (2 * s))
      (fun v _ ↦ by simp only [pow_zero, one_mul]; ring) measurableSet_Ioi
  have hi2 : IntegrableOn
      (fun v ↦ binaryBreakageKernel u v * ((-4 * s) * (v ^ 2 * Real.exp (-(2 * v)))) * id v)
      (Set.Ioi u) :=
    IntegrableOn.congr_fun
      ((integrableOn_binary_id_pow_exp 2 (a := 2) (by norm_num) hu).const_mul (-4 * s))
      (fun v _ ↦ by ring) measurableSet_Ioi
  have hi3 : IntegrableOn
      (fun v ↦ binaryBreakageKernel u v * (((4 / 3 : ℝ) * s) * (v ^ 3 * Real.exp (-(2 * v)))) *
        id v) (Set.Ioi u) :=
    IntegrableOn.congr_fun
      ((integrableOn_binary_id_pow_exp 3 (a := 2) (by norm_num) hu).const_mul ((4 / 3 : ℝ) * s))
      (fun v _ ↦ by ring) measurableSet_Ioi
  have hi02 : IntegrableOn
      (fun v ↦ binaryBreakageKernel u v *
        ((2 * s) * Real.exp (-(2 * v)) + (-4 * s) * (v ^ 2 * Real.exp (-(2 * v)))) * id v)
      (Set.Ioi u) :=
    (hi0.add hi2).congr_fun (fun v _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
  rw [hsplit, breakageOp_binary_id_add s hi02 hi3, breakageOp_binary_id_add s hi0 hi2,
    breakageOp_binary_id_smul (fun τ ↦ 2 * τ) (fun v ↦ Real.exp (-(2 * v))) s u,
    breakageOp_binary_id_smul (fun τ ↦ -4 * τ) (fun v ↦ v ^ 2 * Real.exp (-(2 * v))) s u,
    breakageOp_binary_id_smul (fun τ ↦ (4 / 3 : ℝ) * τ) (fun v ↦ v ^ 3 * Real.exp (-(2 * v))) s u,
    breakageOp_binary_id_zero_exp (by norm_num) hu s,
    breakageOp_binary_id_two_exp (by norm_num) hu s,
    breakageOp_binary_id_three_exp (by norm_num) hu s,
    show -(2 * u) = -2 * u by ring]
  ring

private lemma aggregationOp_ex2_sum1 (s : ℝ) {u : ℝ} (hu : 0 < u) :
    aggregationOp constAggregationKernel
        (abeDJMSum constAggregationKernel binaryBreakageKernel id
          (fun v ↦ 4 * v * Real.exp (-2 * v)) 1) s u =
      (1 / 945 : ℝ) * Real.exp (-2 * u) *
        (1260 * u * (-3 + u ^ 2) +
          (126 * (-15 + u * (-15 + 2 * u * (30 + u * (-5 + (-5 + u) * u))))) * s +
          (3 * (-315 + 2 * u * (315 + u * (315 + u *
            (-525 + u * (105 + u * (42 + (-14 + u) * u))))))) * s ^ 2) := by
  let P : ℝ → ℝ → ℝ := fun τ v ↦ 4 * v + τ * (2 - 4 * v ^ 2 + (4 / 3 : ℝ) * v ^ 3)
  have hcongr : aggregationOp constAggregationKernel
      (abeDJMSum constAggregationKernel binaryBreakageKernel id
        (fun v ↦ 4 * v * Real.exp (-2 * v)) 1) s u =
      aggregationOp constAggregationKernel (fun τ v ↦ P τ v * Real.exp (-(2 * v))) s u := by
    refine aggregationOp_const_congr_of_pos (fun τ v hv ↦ ?_) s hu
    rw [abeDJMSum_apply, Finset.sum_range_succ, Finset.sum_range_one, abeDJMSeq_ex2_zero,
      abeDJMSeq_ex2_one τ hv]
    dsimp only [P]
    simp only [abeEx2Term0_apply, abeEx2Term1_apply, show -(2 * v) = -2 * v by ring]
    ring
  rw [hcongr, aggregationOp_const_mul_exp 2 u P s, show -(2 * u) = -2 * u by ring]
  let coeff : ℕ → ℝ := fun i ↦
    match i with
    | 0 => 16
    | 1 => 8 * s
    | 2 => 8 * s
    | 3 => -16 * s
    | 4 => -16 * s
    | 5 => (16 / 3 : ℝ) * s
    | 6 => (16 / 3 : ℝ) * s
    | 7 => 4 * s ^ 2
    | 8 => -8 * s ^ 2
    | 9 => -8 * s ^ 2
    | 10 => (8 / 3 : ℝ) * s ^ 2
    | 11 => (8 / 3 : ℝ) * s ^ 2
    | 12 => 16 * s ^ 2
    | 13 => -(16 / 3 : ℝ) * s ^ 2
    | 14 => -(16 / 3 : ℝ) * s ^ 2
    | 15 => (16 / 9 : ℝ) * s ^ 2
    | _ => 0
  let p : ℕ → ℕ := fun i ↦
    match i with
    | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 3 | 6 => 1
    | 7 => 0 | 8 => 0 | 9 => 2 | 10 => 0 | 11 => 3 | 12 => 2 | 13 => 2 | 14 => 3 | 15 => 3
    | _ => 0
  let q : ℕ → ℕ := fun i ↦
    match i with
    | 0 => 1 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 2 | 5 => 1 | 6 => 3
    | 7 => 0 | 8 => 2 | 9 => 0 | 10 => 3 | 11 => 0 | 12 => 2 | 13 => 3 | 14 => 2 | 15 => 3
    | _ => 0
  have hb_eq : (fun v : ℝ ↦ P s v * P s (u - v)) =
      fun v ↦ ∑ i ∈ Finset.range 16, coeff i * (v ^ p i * (u - v) ^ q i) := by
    ext v
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, coeff, p, q,
      pow_zero, pow_one, mul_one, P]
    ring
  have hb : (∫ v in Set.Ioo 0 u, P s v * P s (u - v)) =
      (8 / 3 : ℝ) * u ^ 3 + (8 * u ^ 2 - (8 / 3 : ℝ) * u ^ 4 + (8 / 15 : ℝ) * u ^ 5) * s +
        (4 * u - (16 / 3 : ℝ) * u ^ 3 + (4 / 3 : ℝ) * u ^ 4 + (8 / 15 : ℝ) * u ^ 5 -
          (8 / 45 : ℝ) * u ^ 6 + (4 / 315 : ℝ) * u ^ 7) * s ^ 2 := by
    rw [hb_eq, integral_Ioo_finset_beta hu (Finset.range 16) coeff p q]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, coeff, p, q,
      Nat.factorial]
    norm_num; ring
  let dcoeff : ℕ → ℝ := fun k ↦
    match k with | 0 => 2 * s | 1 => 4 | 2 => -4 * s | 3 => (4 / 3 : ℝ) * s | _ => 0
  have hd_eq : (fun v : ℝ ↦ P s v * Real.exp (-(2 * v))) =
      fun v ↦ ∑ k ∈ Finset.range 4, dcoeff k * (v ^ k * Real.exp (-(2 * v))) := by
    ext v
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, dcoeff,
      pow_zero, pow_one, P]
    ring
  have hd : (∫ v in Set.Ioi (0 : ℝ), P s v * Real.exp (-(2 * v))) = 1 + s / 2 := by
    rw [hd_eq]
    have h0 := densityMoment_finset_poly 0 (a := 2) (by norm_num) (Finset.range 4) dcoeff
    simp only [densityMoment_apply, pow_zero, one_mul, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, dcoeff, zero_add] at h0
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, dcoeff, pow_zero,
      one_mul, zero_add]
    rw [h0]; norm_num [Nat.factorial]; ring
  rw [hb, hd]; dsimp only [P]; norm_num [Nat.factorial]; ring

/-- Second DJM iterate for ABE Example 2 equals `abeEx2Term2` for all `t : ℝ` and `0 < u`. -/
theorem abeDJMSeq_ex2_two (t : ℝ) {u : ℝ} (hu : 0 < u) :
    abeDJMSeq constAggregationKernel binaryBreakageKernel id
        (fun v ↦ 4 * v * Real.exp (-2 * v)) 2 t u = abeEx2Term2 t u := by
  rw [abeDJMSeq_succ constAggregationKernel binaryBreakageKernel id
      (fun v ↦ 4 * v * Real.exp (-2 * v)) 0 t u,
    abeLinearTimeOp_apply, abeNonlinTimeOp_apply, abeNonlinTimeOp_apply]
  have hsum0 : abeDJMSum constAggregationKernel binaryBreakageKernel id
      (fun v ↦ 4 * v * Real.exp (-2 * v)) 0 = fun _ v ↦ 4 * v * Real.exp (-2 * v) := by
    ext _ v; rw [abeDJMSum_apply, Finset.sum_range_one, abeDJMSeq_zero]
  rw [hsum0,
    intervalIntegral.integral_congr fun s _ ↦ breakageOp_ex2_one s hu,
    intervalIntegral.integral_congr fun s _ ↦ aggregationOp_ex2_sum1 s hu,
    intervalIntegral.integral_congr fun s _ ↦ aggregationOp_ex2_zero s hu,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    intervalIntegral_quad_poly, intervalIntegral.integral_const, integral_id,
    smul_eq_mul, sub_zero, abeEx2Term2_apply]
  ring

/-- Three-term DJM partial sum for ABE Example 2 equals `abeEx2PartialSum2` for `0 < u`. -/
theorem abeDJMSum_ex2_two (t : ℝ) {u : ℝ} (hu : 0 < u) :
    abeDJMSum constAggregationKernel binaryBreakageKernel id
        (fun v ↦ 4 * v * Real.exp (-2 * v)) 2 t u = abeEx2PartialSum2 t u := by
  rw [abeDJMSum_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    abeDJMSeq_ex2_zero, abeDJMSeq_ex2_one t hu, abeDJMSeq_ex2_two t hu, abeEx2PartialSum2_apply]

private lemma abeEx2Term1_moment_eq (j : ℕ) (t : ℝ) :
    densityMoment j (abeEx2Term1 t) =
      (2 * t) * ((j.factorial : ℝ) / 2 ^ (j + 1)) +
        (-4 * t) * (((j + 2).factorial : ℝ) / 2 ^ (j + 3)) +
        ((4 / 3 : ℝ) * t) * (((j + 3).factorial : ℝ) / 2 ^ (j + 4)) := by
  let c : ℕ → ℝ := fun k ↦
    match k with | 0 => 2 * t | 2 => -4 * t | 3 => (4 / 3 : ℝ) * t | _ => 0
  have heq : abeEx2Term1 t = fun u ↦ ∑ k ∈ Finset.range 4, c k * (u ^ k * Real.exp (-(2 * u))) := by
    ext u
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, c, pow_zero, pow_one,
      zero_add, abeEx2Term1_apply, show -(2 * u) = -2 * u by ring]
    ring
  rw [heq, densityMoment_finset_poly j (a := 2) (by norm_num) (Finset.range 4) c]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, c, Nat.add_zero,
    zero_add]
  ring

private lemma abeEx2Term2_moment_eq (j : ℕ) (t : ℝ) :
    densityMoment j (abeEx2Term2 t) =
      (-(1 / 2 : ℝ) * t ^ 2 - (1 / 3 : ℝ) * t ^ 3) * ((j.factorial : ℝ) / 2 ^ (j + 1)) +
        (-3 * t ^ 2 + (2 / 3 : ℝ) * t ^ 3) * (((j + 1).factorial : ℝ) / 2 ^ (j + 2)) +
        (3 * t ^ 2 + (2 / 3 : ℝ) * t ^ 3) * (((j + 2).factorial : ℝ) / 2 ^ (j + 3)) +
        (2 * t ^ 2 - (10 / 9 : ℝ) * t ^ 3) * (((j + 3).factorial : ℝ) / 2 ^ (j + 4)) +
        (-(4 / 3 : ℝ) * t ^ 2 + (2 / 9 : ℝ) * t ^ 3) * (((j + 4).factorial : ℝ) / 2 ^ (j + 5)) +
        ((2 / 15 : ℝ) * t ^ 2 + (4 / 45 : ℝ) * t ^ 3) * (((j + 5).factorial : ℝ) / 2 ^ (j + 6)) +
        (-(4 / 135 : ℝ) * t ^ 3) * (((j + 6).factorial : ℝ) / 2 ^ (j + 7)) +
        ((2 / 945 : ℝ) * t ^ 3) * (((j + 7).factorial : ℝ) / 2 ^ (j + 8)) := by
  let c : ℕ → ℝ := fun k ↦
    match k with
    | 0 => -(1 / 2 : ℝ) * t ^ 2 - (1 / 3 : ℝ) * t ^ 3
    | 1 => -3 * t ^ 2 + (2 / 3 : ℝ) * t ^ 3
    | 2 => 3 * t ^ 2 + (2 / 3 : ℝ) * t ^ 3
    | 3 => 2 * t ^ 2 - (10 / 9 : ℝ) * t ^ 3
    | 4 => -(4 / 3 : ℝ) * t ^ 2 + (2 / 9 : ℝ) * t ^ 3
    | 5 => (2 / 15 : ℝ) * t ^ 2 + (4 / 45 : ℝ) * t ^ 3
    | 6 => -(4 / 135 : ℝ) * t ^ 3
    | 7 => (2 / 945 : ℝ) * t ^ 3
    | _ => 0
  have heq : abeEx2Term2 t = fun u ↦ ∑ k ∈ Finset.range 8, c k * (u ^ k * Real.exp (-(2 * u))) := by
    ext u
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, c, pow_zero, pow_one,
      zero_add, abeEx2Term2_apply, show -(2 * u) = -2 * u by ring]
    ring
  rw [heq, densityMoment_finset_poly j (a := 2) (by norm_num) (Finset.range 8) c]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, c, Nat.add_zero,
    zero_add]

/-- Zeroth moment (`j = 0`) of `abeEx2Term0 t` is `1`. -/
theorem densityMoment_zero_abeEx2Term0 (t : ℝ) : densityMoment 0 (abeEx2Term0 t) = 1 := by
  have heq : abeEx2Term0 t = fun u ↦ (4 : ℝ) * (u ^ 1 * Real.exp (-(2 * u))) := by
    ext u; rw [abeEx2Term0_apply, pow_one, show -(2 * u) = -2 * u by ring]; ring
  rw [heq, densityMoment_monomial 0 1 (by norm_num) 4]; norm_num [Nat.factorial]

/-- First moment (`j = 1`) of `abeEx2Term0 t` is `1`. -/
theorem densityMoment_one_abeEx2Term0 (t : ℝ) : densityMoment 1 (abeEx2Term0 t) = 1 := by
  have heq : abeEx2Term0 t = fun u ↦ (4 : ℝ) * (u ^ 1 * Real.exp (-(2 * u))) := by
    ext u; rw [abeEx2Term0_apply, pow_one, show -(2 * u) = -2 * u by ring]; ring
  rw [heq, densityMoment_monomial 1 1 (by norm_num) 4]; norm_num [Nat.factorial]

/-- Second moment (`j = 2`) of `abeEx2Term0 t` is `3 / 2`. -/
theorem densityMoment_two_abeEx2Term0 (t : ℝ) :
    densityMoment 2 (abeEx2Term0 t) = (3 / 2 : ℝ) := by
  have heq : abeEx2Term0 t = fun u ↦ (4 : ℝ) * (u ^ 1 * Real.exp (-(2 * u))) := by
    ext u; rw [abeEx2Term0_apply, pow_one, show -(2 * u) = -2 * u by ring]; ring
  rw [heq, densityMoment_monomial 2 1 (by norm_num) 4]; norm_num [Nat.factorial]

/-- Zeroth moment (`j = 0`) of `abeEx2Term1 t` is `(1 / 2) * t`. -/
theorem densityMoment_zero_abeEx2Term1 (t : ℝ) :
    densityMoment 0 (abeEx2Term1 t) = (1 / 2 : ℝ) * t := by
  rw [abeEx2Term1_moment_eq 0 t]; norm_num [Nat.factorial]; ring

/-- First moment (`j = 1`) of `abeEx2Term1 t` vanishes identically. -/
theorem densityMoment_one_abeEx2Term1 (t : ℝ) : densityMoment 1 (abeEx2Term1 t) = 0 := by
  rw [abeEx2Term1_moment_eq 1 t]; norm_num [Nat.factorial]; ring

/-- Second moment (`j = 2`) of `abeEx2Term1 t` vanishes identically. -/
theorem densityMoment_two_abeEx2Term1 (t : ℝ) : densityMoment 2 (abeEx2Term1 t) = 0 := by
  rw [abeEx2Term1_moment_eq 2 t]; norm_num [Nat.factorial]; ring

/-- Zeroth moment (`j = 0`) of `abeEx2Term2 t` is `-(1 / 4) * t ^ 2 - (1 / 24) * t ^ 3`. -/
theorem densityMoment_zero_abeEx2Term2 (t : ℝ) :
    densityMoment 0 (abeEx2Term2 t) = -(1 / 4 : ℝ) * t ^ 2 - (1 / 24 : ℝ) * t ^ 3 := by
  rw [abeEx2Term2_moment_eq 0 t]; norm_num [Nat.factorial]; ring

/-- First moment (`j = 1`) of `abeEx2Term2 t` vanishes identically. -/
theorem densityMoment_one_abeEx2Term2 (t : ℝ) : densityMoment 1 (abeEx2Term2 t) = 0 := by
  rw [abeEx2Term2_moment_eq 1 t]; norm_num [Nat.factorial]; ring

/-- Second moment (`j = 2`) of `abeEx2Term2 t` is `-(1 / 8) * t ^ 2`. -/
theorem densityMoment_two_abeEx2Term2 (t : ℝ) :
    densityMoment 2 (abeEx2Term2 t) = -(1 / 8 : ℝ) * t ^ 2 := by
  rw [abeEx2Term2_moment_eq 2 t]; norm_num [Nat.factorial]; ring

private lemma integrableOn_abeEx2Term0 (j : ℕ) :
    IntegrableOn (fun u : ℝ ↦ u ^ j * abeEx2Term0 0 u) (Set.Ioi 0) := by
  have heq : (fun u : ℝ ↦ u ^ j * abeEx2Term0 0 u) =
      fun u ↦ u ^ j * ((4 : ℝ) * (u ^ 1 * Real.exp (-(2 * u)))) := by
    ext u; rw [abeEx2Term0_apply, pow_one, show -(2 * u) = -2 * u by ring]; ring
  rw [heq]
  exact integrableOn_moment_monomial j 1 (by norm_num) 4

private lemma integrableOn_abeEx2Term1 (j : ℕ) (t : ℝ) :
    IntegrableOn (fun u : ℝ ↦ u ^ j * abeEx2Term1 t u) (Set.Ioi 0) := by
  have heq : (fun u : ℝ ↦ u ^ j * abeEx2Term1 t u) =
      fun u ↦
        (u ^ j * ((2 * t) * (u ^ 0 * Real.exp (-(2 * u)))) +
          u ^ j * ((-4 * t) * (u ^ 2 * Real.exp (-(2 * u))))) +
        u ^ j * (((4 / 3 : ℝ) * t) * (u ^ 3 * Real.exp (-(2 * u)))) := by
    ext u; simp only [pow_zero, abeEx2Term1_apply, show -(2 * u) = -2 * u by ring]; ring
  rw [heq]
  exact ((integrableOn_moment_monomial j 0 (by norm_num) _).add
    (integrableOn_moment_monomial j 2 (by norm_num) _)).add
    (integrableOn_moment_monomial j 3 (by norm_num) _)

private lemma integrableOn_abeEx2Term2 (j : ℕ) (t : ℝ) :
    IntegrableOn (fun u : ℝ ↦ u ^ j * abeEx2Term2 t u) (Set.Ioi 0) := by
  have heq : (fun u : ℝ ↦ u ^ j * abeEx2Term2 t u) =
      fun u ↦
        ((u ^ j * ((-(1 / 2 : ℝ) * t ^ 2 - (1 / 3 : ℝ) * t ^ 3) *
              (u ^ 0 * Real.exp (-(2 * u)))) +
            u ^ j * ((-3 * t ^ 2 + (2 / 3 : ℝ) * t ^ 3) *
              (u ^ 1 * Real.exp (-(2 * u))))) +
          (u ^ j * ((3 * t ^ 2 + (2 / 3 : ℝ) * t ^ 3) *
              (u ^ 2 * Real.exp (-(2 * u)))) +
            u ^ j * ((2 * t ^ 2 - (10 / 9 : ℝ) * t ^ 3) *
              (u ^ 3 * Real.exp (-(2 * u)))))) +
        ((u ^ j * ((-(4 / 3 : ℝ) * t ^ 2 + (2 / 9 : ℝ) * t ^ 3) *
              (u ^ 4 * Real.exp (-(2 * u)))) +
            u ^ j * (((2 / 15 : ℝ) * t ^ 2 + (4 / 45 : ℝ) * t ^ 3) *
              (u ^ 5 * Real.exp (-(2 * u))))) +
          (u ^ j * ((-(4 / 135 : ℝ) * t ^ 3) *
              (u ^ 6 * Real.exp (-(2 * u)))) +
            u ^ j * (((2 / 945 : ℝ) * t ^ 3) *
              (u ^ 7 * Real.exp (-(2 * u)))))) := by
    ext u
    simp only [pow_zero, pow_one, abeEx2Term2_apply, show -(2 * u) = -2 * u by ring]
    ring
  rw [heq]
  exact (((integrableOn_moment_monomial j 0 (by norm_num) _).add
      (integrableOn_moment_monomial j 1 (by norm_num) _)).add
    ((integrableOn_moment_monomial j 2 (by norm_num) _).add
      (integrableOn_moment_monomial j 3 (by norm_num) _))).add
    (((integrableOn_moment_monomial j 4 (by norm_num) _).add
      (integrableOn_moment_monomial j 5 (by norm_num) _)).add
    ((integrableOn_moment_monomial j 6 (by norm_num) _).add
      (integrableOn_moment_monomial j 7 (by norm_num) _)))

private lemma densityMoment_abeEx2PartialSum2_eq (j : ℕ) (t : ℝ) :
    densityMoment j (abeEx2PartialSum2 t) =
      densityMoment j (abeEx2Term0 t) + densityMoment j (abeEx2Term1 t) +
        densityMoment j (abeEx2Term2 t) := by
  have heq : abeEx2PartialSum2 t =
      fun u ↦ (abeEx2Term0 t u + abeEx2Term1 t u) + abeEx2Term2 t u := by
    ext u; rw [abeEx2PartialSum2_apply]
  have h0 : IntegrableOn (fun u : ℝ ↦ u ^ j * abeEx2Term0 t u) (Set.Ioi 0) :=
    integrableOn_abeEx2Term0 j
  have h01 : IntegrableOn (fun u : ℝ ↦ u ^ j * (abeEx2Term0 t u + abeEx2Term1 t u)) (Set.Ioi 0) :=
    (h0.add (integrableOn_abeEx2Term1 j t)).congr_fun
      (fun u _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
  rw [heq, densityMoment_add j h01 (integrableOn_abeEx2Term2 j t),
    densityMoment_add j h0 (integrableOn_abeEx2Term1 j t)]

/-- Zeroth moment (`j = 0`) of `abeEx2PartialSum2 t` is
`1 + (1 / 2) * t - (1 / 4) * t ^ 2 - (1 / 24) * t ^ 3`. -/
theorem densityMoment_zero_abeEx2PartialSum2 (t : ℝ) :
    densityMoment 0 (abeEx2PartialSum2 t) =
      1 + (1 / 2 : ℝ) * t - (1 / 4 : ℝ) * t ^ 2 - (1 / 24 : ℝ) * t ^ 3 := by
  rw [densityMoment_abeEx2PartialSum2_eq 0 t, densityMoment_zero_abeEx2Term0,
    densityMoment_zero_abeEx2Term1, densityMoment_zero_abeEx2Term2]
  ring

/-- **Exact volume conservation for ABE Example 2**: `densityMoment 1 (abeEx2PartialSum2 t) = 1`
for all `t : ℝ`. -/
theorem densityMoment_one_abeEx2PartialSum2 (t : ℝ) :
    densityMoment 1 (abeEx2PartialSum2 t) = 1 := by
  rw [densityMoment_abeEx2PartialSum2_eq 1 t, densityMoment_one_abeEx2Term0,
    densityMoment_one_abeEx2Term1, densityMoment_one_abeEx2Term2]
  ring

/-- Second moment (`j = 2`) of `abeEx2PartialSum2 t` is `3 / 2 - (1 / 8) * t ^ 2`. -/
theorem densityMoment_two_abeEx2PartialSum2 (t : ℝ) :
    densityMoment 2 (abeEx2PartialSum2 t) = (3 / 2 : ℝ) - (1 / 8 : ℝ) * t ^ 2 := by
  rw [densityMoment_abeEx2PartialSum2_eq 2 t, densityMoment_two_abeEx2Term0,
    densityMoment_two_abeEx2Term1, densityMoment_two_abeEx2Term2]
  ring

end ABEExample2

end

end Papers.arxiv_2303_17265
