module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, "Variance Inequalities for
   Transformed Fréchet Means in Hadamard Spaces", arXiv:2310.13668 (v4),
   https://arxiv.org/abs/2310.13668. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13668.Defs
public import Papers.arxiv_2310_13668.MedianReduction
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Real-Line Fréchet Median Characterization and Variance Identity

Formalization of Lemma `lmm:realMediVarIneq` (Section 6.4, `sec_varineq_hadamard_median.tex`)
of Christof Schötz, *Variance Inequalities for Transformed Fréchet Means in Hadamard Spaces*,
`arXiv:2310.13668v4`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal InnerProductSpace

namespace Papers.arxiv_2310_13668

noncomputable section

/-! ### Real-line median characterization and variance identity (`lmm:realMediVarIneq`) -/

section RealLineMedian

private lemma integrable_indicator_real_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Set Ω} (hS : MeasurableSet S) (c : ℝ) :
    Integrable (S.indicator fun _ ↦ c) P :=
  (integrable_const c).indicator hS

private lemma integral_indicator_real_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Set Ω} (hS : MeasurableSet S) (c : ℝ) :
    ∫ ω, S.indicator (fun _ ↦ c) ω ∂P = c * P.real S := by
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_comm]

private lemma integrable_indicator_Ioc_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {t : ℝ} (ht : 0 ≤ t) :
    Integrable ({ω | X ω ∈ Ioc 0 t}.indicator (fun ω ↦ t - X ω)) P := by
  refine Integrable.of_bound
    ((measurable_const.sub hX).indicator (hX measurableSet_Ioc)).aestronglyMeasurable
    t (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases hω : X ω ∈ Ioc 0 t
  · rw [indicator_of_mem (show ω ∈ {ω | X ω ∈ Ioc 0 t} from hω), abs_of_nonneg (sub_nonneg.2 hω.2)]
    linarith [hω.1]
  · rw [indicator_of_notMem (show ω ∉ {ω | X ω ∈ Ioc 0 t} from hω), abs_zero]
    exact ht

private lemma real_varFunctional_pos_identity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {t : ℝ} (ht : 0 < t) :
    varFunctional id P X 0 t - t * P.real {ω | X ω = 0} -
        t * (P.real {ω | X ω < 0} - P.real {ω | 0 < X ω}) =
      2 * ∫ ω, {ω | X ω ∈ Ioc 0 t}.indicator (fun ω ↦ t - X ω) ω ∂P := by
  let S₀ : Set Ω := {ω | X ω = 0}
  let Sm : Set Ω := {ω | X ω < 0}
  let Sp : Set Ω := {ω | 0 < X ω}
  let Sᵢ : Set Ω := {ω | X ω ∈ Ioc 0 t}
  have hS₀ : MeasurableSet S₀ := hX (measurableSet_singleton 0)
  have hSm : MeasurableSet Sm := hX measurableSet_Iio
  have hSp : MeasurableSet Sp := hX measurableSet_Ioi
  have hSᵢ : MeasurableSet Sᵢ := hX measurableSet_Ioc
  have hpt : ∀ ω, id (dist (X ω) t) - id (dist (X ω) 0) =
      S₀.indicator (fun _ ↦ t) ω + Sm.indicator (fun _ ↦ t) ω - Sp.indicator (fun _ ↦ t) ω +
        Sᵢ.indicator (fun ω' ↦ 2 * (t - X ω')) ω := fun ω ↦ by
    simp only [id_eq, Real.dist_eq, sub_zero]
    rcases lt_trichotomy (X ω) 0 with hx | hx | hx
    · have hn0 : ω ∉ S₀ := hx.ne
      have hp : ω ∉ Sp := not_lt.2 hx.le
      have hi : ω ∉ Sᵢ := fun h ↦ absurd h.1 (not_lt.2 hx.le)
      simp only [indicator_of_mem (show ω ∈ Sm from hx),
        indicator_of_notMem hn0, indicator_of_notMem hp, indicator_of_notMem hi,
        sub_zero, zero_add, add_zero]
      rw [abs_of_neg hx, abs_of_neg (sub_neg.2 (hx.trans ht))]
      ring
    · have hm : ω ∉ Sm := hx.not_lt
      have hp : ω ∉ Sp := hx.not_gt
      have hi : ω ∉ Sᵢ := fun h ↦ absurd (hx ▸ h.1) (lt_irrefl 0)
      simp only [indicator_of_mem (show ω ∈ S₀ from hx),
        indicator_of_notMem hm, indicator_of_notMem hp, indicator_of_notMem hi,
        add_zero, sub_zero]
      rw [hx, zero_sub, abs_neg, abs_of_pos ht, abs_zero, sub_zero]
    · have hn0 : ω ∉ S₀ := hx.ne'
      have hm : ω ∉ Sm := not_lt.2 hx.le
      rcases le_or_gt (X ω) t with hxt | htx
      · have hi : ω ∈ Sᵢ := ⟨hx, hxt⟩
        simp only [indicator_of_mem (show ω ∈ Sp from hx),
          indicator_of_mem hi, indicator_of_notMem hn0, indicator_of_notMem hm, zero_add]
        rw [abs_of_nonpos (sub_nonpos.2 hxt), abs_of_pos hx]
        ring
      · have hi : ω ∉ Sᵢ := fun h ↦ absurd h.2 (not_le.2 htx)
        simp only [indicator_of_mem (show ω ∈ Sp from hx),
          indicator_of_notMem hn0, indicator_of_notMem hm, indicator_of_notMem hi,
          add_zero]
        rw [abs_of_pos (sub_pos.2 htx), abs_of_pos hx]
        ring
  have hi₀ := integrable_indicator_real_const (P := P) hS₀ t
  have him := integrable_indicator_real_const (P := P) hSm t
  have hip := integrable_indicator_real_const (P := P) hSp t
  have hi_sum : Integrable (fun ω ↦ S₀.indicator (fun _ ↦ t) ω + Sm.indicator (fun _ ↦ t) ω) P :=
    hi₀.add him
  have hi_diff : Integrable (fun ω ↦ (S₀.indicator (fun _ ↦ t) ω + Sm.indicator (fun _ ↦ t) ω) -
      Sp.indicator (fun _ ↦ t) ω) P :=
    hi_sum.sub hip
  have hi_half := integrable_indicator_Ioc_sub (P := P) hX ht.le
  have hiᵢ_eq : Sᵢ.indicator (fun ω ↦ 2 * (t - X ω)) =
      fun ω ↦ 2 * Sᵢ.indicator (fun ω' ↦ t - X ω') ω := by
    ext ω; by_cases hω : ω ∈ Sᵢ <;> simp [hω]
  have hiᵢ : Integrable (Sᵢ.indicator (fun ω ↦ 2 * (t - X ω))) P := by
    rw [hiᵢ_eq]; exact hi_half.const_mul 2
  have heq_fn : (fun ω ↦ id (dist (X ω) t) - id (dist (X ω) 0)) =
      (fun ω ↦ ((S₀.indicator (fun _ ↦ t) ω + Sm.indicator (fun _ ↦ t) ω) -
        Sp.indicator (fun _ ↦ t) ω) + Sᵢ.indicator (fun ω' ↦ 2 * (t - X ω')) ω) := funext hpt
  rw [varFunctional_def, heq_fn, integral_add hi_diff hiᵢ,
    integral_sub hi_sum hip, integral_add hi₀ him,
    integral_indicator_real_const hS₀ t, integral_indicator_real_const hSm t,
    integral_indicator_real_const hSp t, hiᵢ_eq, integral_const_mul]
  change (t * P.real S₀ + t * P.real Sm - t * P.real Sp +
      2 * ∫ ω, Sᵢ.indicator (fun ω' ↦ t - X ω') ω ∂P) -
      t * P.real S₀ - t * (P.real Sm - P.real Sp) =
    2 * ∫ ω, Sᵢ.indicator (fun ω' ↦ t - X ω') ω ∂P
  ring

private lemma real_varFunctional_neg_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (t : ℝ) :
    varFunctional id P (fun ω ↦ -X ω) 0 (-t) = varFunctional id P X 0 t := by
  simp only [varFunctional_def, id_eq, Real.dist_eq, sub_zero, abs_neg]
  refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
  dsimp only
  rw [show -X ω - -t = -(X ω - t) by ring, abs_neg]

private lemma integrable_real_abs_sub_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) (t : ℝ) :
    Integrable (fun ω ↦ |X ω - t| - |X ω|) P := by
  simpa only [Real.dist_eq, sub_zero] using integrable_dist_sub hX t 0

private lemma isTransformedFrechetMean_id_real_zero_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) :
    IsTransformedFrechetMean id P X 0 0 ↔
      1 / 2 ≤ P.real {ω | 0 ≤ X ω} ∧ 1 / 2 ≤ P.real {ω | X ω ≤ 0} := by
  have hle_zero_of_mean :
      ∀ {Y : Ω → ℝ}, Measurable Y → IsTransformedFrechetMean id P Y 0 0 →
        1 / 2 ≤ P.real {ω | Y ω ≤ 0} := by
    intro Y hY hm
    let tseq : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ)
    have ht_pos (n : ℕ) : 0 < tseq n := by dsimp [tseq]; positivity
    let F : ℕ → Ω → ℝ := fun n ω ↦ (|Y ω - tseq n| - |Y ω|) / tseq n
    let A : Set Ω := {ω | Y ω ≤ 0}
    let B : Set Ω := {ω | 0 < Y ω}
    have hA : MeasurableSet A := hY measurableSet_Iic
    have hB : MeasurableSet B := hY measurableSet_Ioi
    let L : Ω → ℝ := fun ω ↦ A.indicator (fun _ ↦ 1) ω + B.indicator (fun _ ↦ -1) ω
    have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) P :=
      (((continuous_abs.measurable.comp (hY.sub measurable_const)).sub
        (continuous_abs.measurable.comp hY)).div_const (tseq n)).aestronglyMeasurable
    have hF_bd (n : ℕ) (ω : Ω) : ‖F n ω‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (ht_pos n), div_le_one (ht_pos n)]
      simpa [sub_sub_cancel_left, abs_neg, abs_of_pos (ht_pos n)] using
        abs_abs_sub_abs_le_abs_sub (Y ω - tseq n) (Y ω)
    have hF_lim (ω : Ω) : Tendsto (fun n ↦ F n ω) atTop (𝓝 (L ω)) := by
      rcases le_or_gt (Y ω) 0 with hy | hy
      · have hL : L ω = 1 := by
          have hn : ω ∉ B := not_lt.2 hy
          simp [L, A, hy, indicator_of_notMem hn]
        rw [hL]
        refine tendsto_const_nhds.congr fun n ↦ ?_
        have hlt : Y ω - tseq n < 0 := sub_neg.2 (hy.trans_lt (ht_pos n))
        dsimp [F]
        rw [abs_of_neg hlt, abs_of_nonpos hy, show -(Y ω - tseq n) - -Y ω = tseq n by ring,
          div_self (ht_pos n).ne']
      · have hL : L ω = -1 := by
          have hn : ω ∉ A := not_le.2 hy
          simp [L, B, hy, indicator_of_notMem hn]
        rw [hL]
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hy
        refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
        have htn : tseq n ≤ tseq N :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
        have hle : tseq n ≤ Y ω := htn.trans hN.le
        dsimp [F]
        rw [abs_of_nonneg (sub_nonneg.2 hle), abs_of_pos hy,
          show Y ω - tseq n - Y ω = -tseq n by ring, neg_div, div_self (ht_pos n).ne']
    have htend := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hF_meas
      (integrable_const 1) (fun n ↦ ae_of_all P (hF_bd n)) (ae_of_all P hF_lim)
    have hF_nn (n : ℕ) : 0 ≤ ∫ ω, F n ω ∂P := by
      have h0 := (isTransformedFrechetMean_iff.1 hm).2 (tseq n)
      simp only [varFunctional_def, id_eq, sub_self, integral_zero, Real.dist_eq, sub_zero] at h0
      have heq : ∫ ω, F n ω ∂P = (∫ ω, |Y ω - tseq n| - |Y ω| ∂P) / tseq n := by
        simp only [F, div_eq_inv_mul, integral_const_mul]
      rw [heq]
      exact div_nonneg h0 (ht_pos n).le
    have hL_nn : 0 ≤ ∫ ω, L ω ∂P := ge_of_tendsto htend (Eventually.of_forall hF_nn)
    have hL_eq : ∫ ω, L ω ∂P = P.real A - P.real B := by
      have hiA := integrable_indicator_real_const (P := P) hA (1 : ℝ)
      have hiB := integrable_indicator_real_const (P := P) hB (-1 : ℝ)
      change ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω + B.indicator (fun _ ↦ -1) ω ∂P = _
      rw [integral_add hiA hiB, integral_indicator_real_const hA 1,
        integral_indicator_real_const hB (-1)]
      ring
    have hdisj : Disjoint A B := Set.disjoint_left.2 fun ω h1 h2 ↦
      not_lt.2 (show Y ω ≤ 0 from h1) (show 0 < Y ω from h2)
    have hunion : A ∪ B = univ := by
      ext ω; simp only [mem_union, mem_univ, iff_true, A, B, mem_ofPred_eq]; exact le_or_gt _ _
    have hsum : P.real A + P.real B = 1 := by
      rw [← measureReal_union hdisj hB, hunion, probReal_univ]
    linarith
  constructor
  · intro hm
    refine ⟨?_, hle_zero_of_mean hX hm⟩
    have hm_neg : IsTransformedFrechetMean id P (fun ω ↦ -X ω) 0 0 := by
      rw [isTransformedFrechetMean_iff]
      refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩
      · simpa only [id_eq, Pi.neg_apply, Real.dist_eq, sub_zero] using
          integrable_real_abs_sub_abs hX.neg q
      · have h0 := (isTransformedFrechetMean_iff.1 hm).2 (-q)
        simpa only [varFunctional_def, id_eq, dist_self, sub_self, integral_zero,
          Real.dist_eq, sub_zero, show ∀ ω, |-X ω - q| = |X ω - (-q)| from fun ω ↦ by
            rw [show -X ω - q = -(X ω - -q) by ring, abs_neg], abs_neg] using h0
    have h1 := hle_zero_of_mean hX.neg hm_neg
    have h1' : 1 / 2 ≤ P.real {ω | -X ω ≤ 0} := h1
    simpa only [Left.neg_nonpos_iff] using h1'
  · rintro ⟨hge, hle⟩
    rw [isTransformedFrechetMean_iff]
    refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩
    · simpa only [id_eq, Real.dist_eq, sub_zero] using integrable_real_abs_sub_abs hX q
    · rw [show varFunctional id P X 0 0 = 0 by simp [varFunctional_def]]
      have ha_diff :
          |P.real {ω | X ω < 0} - P.real {ω | 0 < X ω}| ≤ P.real {ω | X ω = 0} := by
        let S₀ : Set Ω := {ω | X ω = 0}
        let Sm : Set Ω := {ω | X ω < 0}
        let Sp : Set Ω := {ω | 0 < X ω}
        have hS₀ : MeasurableSet S₀ := hX (measurableSet_singleton 0)
        have hSm : MeasurableSet Sm := hX measurableSet_Iio
        have hSp : MeasurableSet Sp := hX measurableSet_Ioi
        have hd_m0 : Disjoint Sm S₀ := Set.disjoint_left.2 fun ω h1 h2 ↦
          (show X ω < 0 from h1).ne (show X ω = 0 from h2)
        have hd_p0 : Disjoint Sp S₀ := Set.disjoint_left.2 fun ω h1 h2 ↦
          (show 0 < X ω from h1).ne' (show X ω = 0 from h2)
        have hu_le : Sm ∪ S₀ = {ω | X ω ≤ 0} := by
          ext ω; simp only [mem_union, Sm, S₀, mem_ofPred_eq]; exact le_iff_lt_or_eq.symm
        have hu_ge : Sp ∪ S₀ = {ω | 0 ≤ X ω} := by
          ext ω; simp only [mem_union, Sp, S₀, mem_ofPred_eq]
          exact ⟨fun h ↦ h.elim le_of_lt (fun e ↦ e.symm.le),
            fun h ↦ (lt_or_eq_of_le h).imp_right Eq.symm⟩
        have h_m0 : P.real Sm + P.real S₀ = P.real {ω | X ω ≤ 0} := by
          rw [← measureReal_union hd_m0 hS₀, hu_le]
        have h_p0 : P.real Sp + P.real S₀ = P.real {ω | 0 ≤ X ω} := by
          rw [← measureReal_union hd_p0 hS₀, hu_ge]
        have h_le_ge_disj : Disjoint {ω | X ω ≤ 0} Sp :=
          Set.disjoint_left.2 fun ω h1 h2 ↦
            not_lt.2 (show X ω ≤ 0 from h1) (show 0 < X ω from h2)
        have h_all : P.real {ω | X ω ≤ 0} + P.real Sp = 1 := by
          rw [← measureReal_union h_le_ge_disj hSp]
          have huniv : {ω | X ω ≤ 0} ∪ Sp = univ := by
            ext ω; simp only [mem_union, Sp, mem_ofPred_eq, mem_univ, iff_true]; exact le_or_gt _ _
          rw [huniv, probReal_univ]
        have h_ge_lt_disj : Disjoint {ω | 0 ≤ X ω} Sm :=
          Set.disjoint_left.2 fun ω h1 h2 ↦
            not_lt.2 (show 0 ≤ X ω from h1) (show X ω < 0 from h2)
        have h_all' : P.real {ω | 0 ≤ X ω} + P.real Sm = 1 := by
          rw [← measureReal_union h_ge_lt_disj hSm]
          have huniv : {ω | 0 ≤ X ω} ∪ Sm = univ := by
            ext ω; simp only [mem_union, Sm, mem_ofPred_eq, mem_univ, iff_true]; exact le_or_gt _ _
          rw [huniv, probReal_univ]
        rw [abs_le]
        constructor <;> linarith
      rcases lt_trichotomy q 0 with hq | rfl | hq
      · have hq_neg : 0 < -q := neg_pos.2 hq
        rw [← real_varFunctional_neg_eq]
        have hid := real_varFunctional_pos_identity (P := P) hX.neg hq_neg
        have heq_pos : {ω | (-X) ω = 0} = {ω | X ω = 0} := by ext ω; simp
        have heq_lt : {ω | (-X) ω < 0} = {ω | 0 < X ω} := by ext ω; simp
        have heq_gt : {ω | 0 < (-X) ω} = {ω | X ω < 0} := by ext ω; simp
        rw [heq_pos, heq_lt, heq_gt] at hid
        have h2_nn : 0 ≤ 2 * ∫ ω, {ω | (-X) ω ∈ Ioc 0 (-q)}.indicator
            (fun ω ↦ -q - (-X) ω) ω ∂P :=
          mul_nonneg zero_le_two (integral_nonneg fun ω ↦ show (0 : ℝ) ≤ _ from by
            by_cases hω : (-X) ω ∈ Ioc 0 (-q)
            · rw [indicator_of_mem (show ω ∈ {ω | (-X) ω ∈ Ioc 0 (-q)} from hω)]; linarith [hω.2]
            · rw [indicator_of_notMem (show ω ∉ {ω | (-X) ω ∈ Ioc 0 (-q)} from hω)])
        have hlin : 0 ≤ -q * P.real {ω | X ω = 0} +
            -q * (P.real {ω | 0 < X ω} - P.real {ω | X ω < 0}) := by
          have := (abs_le.1 ha_diff).2
          nlinarith [mul_nonneg hq_neg.le (by linarith :
            0 ≤ P.real {ω | X ω = 0} + (P.real {ω | 0 < X ω} - P.real {ω | X ω < 0}))]
        change 0 ≤ varFunctional id P (-X) 0 (-q)
        linarith
      · simp [varFunctional_def]
      · have hid := real_varFunctional_pos_identity (P := P) hX hq
        have h2_nn : 0 ≤ 2 * ∫ ω, {ω | X ω ∈ Ioc 0 q}.indicator (fun ω ↦ q - X ω) ω ∂P :=
          mul_nonneg zero_le_two (integral_nonneg fun ω ↦ show (0 : ℝ) ≤ _ from by
            by_cases hω : X ω ∈ Ioc 0 q
            · rw [indicator_of_mem (show ω ∈ {ω | X ω ∈ Ioc 0 q} from hω)]; linarith [hω.2]
            · rw [indicator_of_notMem (show ω ∉ {ω | X ω ∈ Ioc 0 q} from hω)])
        have hlin : 0 ≤ q * P.real {ω | X ω = 0} +
            q * (P.real {ω | X ω < 0} - P.real {ω | 0 < X ω}) := by
          have := (abs_le.1 ha_diff).1
          nlinarith [mul_nonneg hq.le (by linarith :
            0 ≤ P.real {ω | X ω = 0} + (P.real {ω | X ω < 0} - P.real {ω | 0 < X ω}))]
        linarith

/-- Characterization of real-valued Fréchet medians: $m_0 \in \mathbb{R}$ is a Fréchet median
of $X$ if and only if $\mathbb{P}(X \ge m_0) \ge 1/2$ and $\mathbb{P}(X \le m_0) \ge 1/2$. -/
theorem isTransformedFrechetMean_id_real_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) (m₀ : ℝ) :
    IsTransformedFrechetMean id P X 0 m₀ ↔
      1 / 2 ≤ P.real {ω | m₀ ≤ X ω} ∧ 1 / 2 ≤ P.real {ω | X ω ≤ m₀} := by
  let Y : Ω → ℝ := fun ω ↦ X ω - m₀
  have hY : Measurable Y := hX.sub measurable_const
  have hint_X (q : ℝ) : Integrable (fun ω ↦ id (dist (X ω) q) - id (dist (X ω) 0)) P :=
    integrable_dist_sub hX q 0
  have hint_Y (q : ℝ) : Integrable (fun ω ↦ id (dist (Y ω) q) - id (dist (Y ω) 0)) P :=
    integrable_dist_sub hY q 0
  have heq : IsTransformedFrechetMean id P X 0 m₀ ↔ IsTransformedFrechetMean id P Y 0 0 := by
    rw [isTransformedFrechetMean_iff_zero_le hint_X, isTransformedFrechetMean_iff_zero_le hint_Y]
    refine ⟨fun h t ↦ ?_, fun h q ↦ ?_⟩
    · simpa only [varFunctional_def, id_eq, Real.dist_eq, Y,
        show ∀ ω, X ω - m₀ - t = X ω - (m₀ + t) from fun ω ↦ by ring, sub_zero] using h (m₀ + t)
    · simpa only [varFunctional_def, id_eq, Real.dist_eq, Y,
        show ∀ ω, X ω - m₀ - (q - m₀) = X ω - q from fun ω ↦ by ring, sub_zero] using h (q - m₀)
  rw [heq, isTransformedFrechetMean_id_real_zero_iff hY]
  have h1 : {ω | 0 ≤ Y ω} = {ω | m₀ ≤ X ω} := by ext ω; simp [Y]
  have h2 : {ω | Y ω ≤ 0} = {ω | X ω ≤ m₀} := by ext ω; simp [Y]
  rw [h1, h2]

/-- First conclusion of `lmm:realMediVarIneq`: if $0$ is a Fréchet median of $X$, then
$|a_- - a_+| \le a_0$ where $a_- = \mathbb{P}(X < 0)$, $a_0 = \mathbb{P}(X = 0)$, and
$a_+ = \mathbb{P}(X > 0)$. -/
theorem real_median_abs_prob_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    (hm : IsTransformedFrechetMean id P X 0 0) :
    |P.real {ω | X ω < 0} - P.real {ω | 0 < X ω}| ≤ P.real {ω | X ω = 0} := by
  obtain ⟨hge, hle⟩ := (isTransformedFrechetMean_id_real_zero_iff hX).1 hm
  let S₀ : Set Ω := {ω | X ω = 0}
  let Sm : Set Ω := {ω | X ω < 0}
  let Sp : Set Ω := {ω | 0 < X ω}
  have hS₀ : MeasurableSet S₀ := hX (measurableSet_singleton 0)
  have hSm : MeasurableSet Sm := hX measurableSet_Iio
  have hSp : MeasurableSet Sp := hX measurableSet_Ioi
  have hd_m0 : Disjoint Sm S₀ := Set.disjoint_left.2 fun ω h1 h2 ↦
    (show X ω < 0 from h1).ne (show X ω = 0 from h2)
  have hd_p0 : Disjoint Sp S₀ := Set.disjoint_left.2 fun ω h1 h2 ↦
    (show 0 < X ω from h1).ne' (show X ω = 0 from h2)
  have h_m0 : P.real Sm + P.real S₀ = P.real {ω | X ω ≤ 0} := by
    rw [← measureReal_union hd_m0 hS₀]
    congr 1; ext ω; simp only [mem_union, Sm, S₀, mem_ofPred_eq]; exact le_iff_lt_or_eq.symm
  have h_p0 : P.real Sp + P.real S₀ = P.real {ω | 0 ≤ X ω} := by
    rw [← measureReal_union hd_p0 hS₀]
    congr 1; ext ω; simp only [mem_union, Sp, S₀, mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim le_of_lt (fun e ↦ e.symm.le),
      fun h ↦ (lt_or_eq_of_le h).imp_right Eq.symm⟩
  have h_all_le : P.real {ω | X ω ≤ 0} + P.real Sp = 1 := by
    rw [← measureReal_union (Set.disjoint_left.2 fun ω h1 h2 ↦
      not_lt.2 (show X ω ≤ 0 from h1) (show 0 < X ω from h2)) hSp]
    have huniv : {ω | X ω ≤ 0} ∪ Sp = univ := by
      ext ω; simp only [mem_union, Sp, mem_ofPred_eq, mem_univ, iff_true]; exact le_or_gt _ _
    rw [huniv, probReal_univ]
  have h_all_ge : P.real {ω | 0 ≤ X ω} + P.real Sm = 1 := by
    rw [← measureReal_union (Set.disjoint_left.2 fun ω h1 h2 ↦
      not_lt.2 (show 0 ≤ X ω from h1) (show X ω < 0 from h2)) hSm]
    have huniv : {ω | 0 ≤ X ω} ∪ Sm = univ := by
      ext ω; simp only [mem_union, Sm, mem_ofPred_eq, mem_univ, iff_true]; exact le_or_gt _ _
    rw [huniv, probReal_univ]
  rw [abs_le]
  constructor <;> linarith

/-- Second conclusion of `lmm:realMediVarIneq`: exact piecewise identity for
$\mathbb{E}[|X - t| - |X|] - |t| a_0 - t (a_- - a_+)$ for all $t \in \mathbb{R}$. -/
theorem real_median_varFunctional_identity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) (t : ℝ) :
    varFunctional id P X 0 t - |t| * P.real {ω | X ω = 0} -
        t * (P.real {ω | X ω < 0} - P.real {ω | 0 < X ω}) =
      if 0 ≤ t then
        2 * ∫ ω, {ω | X ω ∈ Ioc 0 t}.indicator (fun ω ↦ t - X ω) ω ∂P
      else
        2 * ∫ ω, {ω | X ω ∈ Ico t 0}.indicator (fun ω ↦ X ω - t) ω ∂P := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp only [not_le.2 ht, ↓reduceIte]
    rw [abs_of_neg ht, ← real_varFunctional_neg_eq]
    have hid := real_varFunctional_pos_identity (P := P) hX.neg (neg_pos.2 ht)
    have heq0 : {ω | (-X) ω = 0} = {ω | X ω = 0} := by ext ω; simp
    have heq_lt : {ω | (-X) ω < 0} = {ω | 0 < X ω} := by ext ω; simp
    have heq_gt : {ω | 0 < (-X) ω} = {ω | X ω < 0} := by ext ω; simp
    have heq_int : {ω | (-X) ω ∈ Ioc 0 (-t)} = {ω | X ω ∈ Ico t 0} := by
      ext ω
      simp only [mem_ofPred_eq, Pi.neg_apply, mem_Ioc, mem_Ico]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have heq_fn :
        {ω | (-X) ω ∈ Ioc 0 (-t)}.indicator (fun ω ↦ -t - (-X) ω) =
          {ω | X ω ∈ Ico t 0}.indicator (fun ω ↦ X ω - t) := by
      ext ω
      rw [heq_int]
      by_cases hω : X ω ∈ Ico t 0
      · rw [indicator_of_mem (show ω ∈ {ω | X ω ∈ Ico t 0} from hω),
          indicator_of_mem (show ω ∈ {ω | X ω ∈ Ico t 0} from hω)]
        simp only [Pi.neg_apply]; ring
      · rw [indicator_of_notMem (show ω ∉ {ω | X ω ∈ Ico t 0} from hω),
          indicator_of_notMem (show ω ∉ {ω | X ω ∈ Ico t 0} from hω)]
    rw [heq0, heq_lt, heq_gt, heq_fn] at hid
    change varFunctional id P (-X) 0 (-t) - -t * P.real {ω | X ω = 0} -
        t * (P.real {ω | X ω < 0} - P.real {ω | 0 < X ω}) =
      2 * ∫ ω, {ω | X ω ∈ Ico t 0}.indicator (fun ω ↦ X ω - t) ω ∂P
    linarith
  · simp [varFunctional_def]
  · simp only [ht.le, ↓reduceIte]
    rw [abs_of_pos ht]
    exact real_varFunctional_pos_identity hX ht

/-- Counterexample to the second sentence of `rem:nearmedianunique` (i)
(`sec_varineq_hadamard_median.tex:318`): for $Y \sim \frac{1}{2}\delta_{-1} + \frac{1}{2}\delta_1$,
the median set is $[-1, 1]$ (not unique), yet at the median $m = -1$ we have
$\mathbb{P}(Y \ge -1) = 1 \neq \frac{1}{2}$ (and at $m = 1$, $\mathbb{P}(Y \le 1) = 1 \neq
\frac{1}{2}$). -/
theorem rem_nearmedianunique_real_endpoint_counterexample :
    let P : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac (-1) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
    IsProbabilityMeasure P ∧
      frechetMedians P id 0 = Icc (-1 : ℝ) 1 ∧
      (-1 : ℝ) ∈ frechetMedians P id 0 ∧
      P.real {x : ℝ | (-1 : ℝ) ≤ x} = 1 ∧
      P.real {x : ℝ | (-1 : ℝ) ≤ x} ≠ 1 / 2 ∧
      (1 : ℝ) ∈ frechetMedians P id 0 ∧
      P.real {x : ℝ | x ≤ (1 : ℝ)} = 1 ∧
      P.real {x : ℝ | x ≤ (1 : ℝ)} ≠ 1 / 2 := by
  intro P
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp [P, add_apply, smul_apply, smul_eq_mul, ENNReal.inv_two_add_inv_two]
  have hP_eval {S : Set ℝ} (hS : MeasurableSet S) :
      P.real S = (1 / 2 : ℝ) * S.indicator 1 (-1) + (1 / 2 : ℝ) * S.indicator 1 1 := by
    have hnt (x : ℝ) : (1 / 2 : ℝ≥0∞) * S.indicator (1 : ℝ → ℝ≥0∞) x ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) (by by_cases hx : x ∈ S <;> simp [hx])
    rw [Measure.real_def]
    simp only [P, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS,
      ENNReal.toReal_add (hnt (-1)) (hnt 1), ENNReal.toReal_mul]
    have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by norm_num
    rw [hhalf]
    by_cases h1 : (-1 : ℝ) ∈ S <;> by_cases h2 : (1 : ℝ) ∈ S <;> simp [h1, h2]
  have hM : frechetMedians P id 0 = Icc (-1 : ℝ) 1 := by
    ext m
    rw [mem_frechetMedians_iff, isTransformedFrechetMean_id_real_iff measurable_id]
    have h1eq : {ω : ℝ | m ≤ id ω} = Ici m := rfl
    have h2eq : {ω : ℝ | id ω ≤ m} = Iic m := rfl
    rw [h1eq, h2eq, hP_eval measurableSet_Ici, hP_eval measurableSet_Iic]
    simp only [mem_Icc]
    constructor
    · rintro ⟨hge, hle⟩
      constructor
      · by_contra! hm
        have h3 : (Iic m).indicator (1 : ℝ → ℝ) (-1) = 0 :=
          indicator_of_notMem (show (-1 : ℝ) ∉ Iic m from not_le.2 hm) _
        have h4 : (Iic m).indicator (1 : ℝ → ℝ) 1 = 0 :=
          indicator_of_notMem (show (1 : ℝ) ∉ Iic m from not_le.2 (by linarith)) _
        rw [h3, h4] at hle; norm_num at hle
      · by_contra! hm
        have h1 : (Ici m).indicator (1 : ℝ → ℝ) (-1) = 0 :=
          indicator_of_notMem (show (-1 : ℝ) ∉ Ici m from not_le.2 (by linarith)) _
        have h2 : (Ici m).indicator (1 : ℝ → ℝ) 1 = 0 :=
          indicator_of_notMem (show (1 : ℝ) ∉ Ici m from not_le.2 hm) _
        rw [h1, h2] at hge; norm_num at hge
    · rintro ⟨hm1, hm2⟩
      have hge1 : (Ici m).indicator (1 : ℝ → ℝ) 1 = 1 :=
        indicator_of_mem (show (1 : ℝ) ∈ Ici m from hm2) _
      have hle1 : (Iic m).indicator (1 : ℝ → ℝ) (-1) = 1 :=
        indicator_of_mem (show (-1 : ℝ) ∈ Iic m from hm1) _
      have hnn1 : 0 ≤ (Ici m).indicator (1 : ℝ → ℝ) (-1) :=
        indicator_nonneg (fun _ _ ↦ zero_le_one) _
      have hnn2 : 0 ≤ (Iic m).indicator (1 : ℝ → ℝ) 1 :=
        indicator_nonneg (fun _ _ ↦ zero_le_one) _
      exact ⟨by linarith, by linarith⟩
  have hm_ge : P.real {x : ℝ | (-1 : ℝ) ≤ x} = 1 := by
    change P.real (Ici (-1)) = 1
    rw [hP_eval measurableSet_Ici,
      indicator_of_mem (show (-1 : ℝ) ∈ Ici (-1) from le_rfl),
      indicator_of_mem (show (1 : ℝ) ∈ Ici (-1) from by norm_num)]
    norm_num
  have hm_le : P.real {x : ℝ | x ≤ (1 : ℝ)} = 1 := by
    change P.real (Iic 1) = 1
    rw [hP_eval measurableSet_Iic,
      indicator_of_mem (show (-1 : ℝ) ∈ Iic 1 from by norm_num),
      indicator_of_mem (show (1 : ℝ) ∈ Iic 1 from le_rfl)]
    norm_num
  refine ⟨hP, hM, by rw [hM]; exact left_mem_Icc.2 (by norm_num), hm_ge, by rw [hm_ge]; norm_num,
    by rw [hM]; exact right_mem_Icc.2 (by norm_num), hm_le, by rw [hm_le]; norm_num⟩

/-- Repaired real-line non-unique median property (`rem:nearmedianunique` (i),
`sec_varineq_hadamard_median.tex:318`): whenever $a < b$ are two Fréchet medians of $X$, every
$m \in [a, b]$ is a Fréchet median; every strictly interior $m \in (a, b)$ satisfies
$\mathbb{P}(X \ge m) = \mathbb{P}(X \le m) = \frac{1}{2}$ and $\mathbb{P}(X = m) = 0$; and
the interval endpoints satisfy $\mathbb{P}(X \le a) = \mathbb{P}(X \ge b) = \frac{1}{2}$ and
$\mathbb{P}(X \in (a, b)) = 0$. -/
theorem real_nonunique_median_interior_eq_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {a b : ℝ} (hab : a < b)
    (ha : IsTransformedFrechetMean id P X 0 a) (hb : IsTransformedFrechetMean id P X 0 b) :
    (Icc a b ⊆ frechetMedians P X 0) ∧
      (∀ m ∈ Ioo a b,
        P.real {ω | m ≤ X ω} = 1 / 2 ∧
          P.real {ω | X ω ≤ m} = 1 / 2 ∧
          P.real {ω | X ω = m} = 0) ∧
      P.real {ω | X ω ≤ a} = 1 / 2 ∧
      P.real {ω | b ≤ X ω} = 1 / 2 ∧
      P.real {ω | X ω ∈ Ioo a b} = 0 := by
  obtain ⟨ha_ge, ha_le⟩ := (isTransformedFrechetMean_id_real_iff hX a).1 ha
  obtain ⟨hb_ge, hb_le⟩ := (isTransformedFrechetMean_id_real_iff hX b).1 hb
  have hsub : Icc a b ⊆ frechetMedians P X 0 := fun m hm ↦ by
    rw [mem_frechetMedians_iff, isTransformedFrechetMean_id_real_iff hX m]
    exact ⟨hb_ge.trans (measureReal_mono (fun ω hω ↦ hm.2.trans hω) (measure_ne_top P _)),
      ha_le.trans (measureReal_mono (fun ω hω ↦ hω.trans hm.1) (measure_ne_top P _))⟩
  have hdisj_lt_ge (m : ℝ) : P.real {ω | X ω < m} + P.real {ω | m ≤ X ω} = 1 := by
    have hd : Disjoint {ω | X ω < m} {ω | m ≤ X ω} :=
      Set.disjoint_left.2 fun ω h1 h2 ↦ not_lt.2 (show m ≤ X ω from h2) (show X ω < m from h1)
    rw [← measureReal_union hd (hX measurableSet_Ici)]
    have hu : {ω | X ω < m} ∪ {ω | m ≤ X ω} = univ := by
      ext ω; simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact lt_or_ge _ _
    rw [hu, probReal_univ]
  have hdisj_le_gt (m : ℝ) : P.real {ω | X ω ≤ m} + P.real {ω | m < X ω} = 1 := by
    have hd : Disjoint {ω | X ω ≤ m} {ω | m < X ω} :=
      Set.disjoint_left.2 fun ω h1 h2 ↦ not_lt.2 (show X ω ≤ m from h1) (show m < X ω from h2)
    rw [← measureReal_union hd (hX measurableSet_Ioi)]
    have hu : {ω | X ω ≤ m} ∪ {ω | m < X ω} = univ := by
      ext ω; simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_or_gt _ _
    rw [hu, probReal_univ]
  have hint_m : ∀ m ∈ Ioo a b,
      P.real {ω | m ≤ X ω} = 1 / 2 ∧
        P.real {ω | X ω ≤ m} = 1 / 2 ∧
        P.real {ω | X ω = m} = 0 := fun m hm ↦ by
    obtain ⟨hm_ge, hm_le⟩ := (isTransformedFrechetMean_id_real_iff hX m).1
      (mem_frechetMedians_iff.1 (hsub (Ioo_subset_Icc_self hm)))
    have hlt_ge : P.real {ω | X ω ≤ a} ≤ P.real {ω | X ω < m} :=
      measureReal_mono (fun ω hω ↦ lt_of_le_of_lt hω hm.1) (measure_ne_top P _)
    have hgt_ge : P.real {ω | b ≤ X ω} ≤ P.real {ω | m < X ω} :=
      measureReal_mono (fun ω hω ↦ lt_of_lt_of_le hm.2 hω) (measure_ne_top P _)
    have hm_ge_eq : P.real {ω | m ≤ X ω} = 1 / 2 := by linarith [hdisj_lt_ge m]
    have hm_le_eq : P.real {ω | X ω ≤ m} = 1 / 2 := by linarith [hdisj_le_gt m]
    have hlt_eq : P.real {ω | X ω < m} = 1 / 2 := by linarith [hdisj_lt_ge m]
    have h_split : P.real {ω | X ω < m} + P.real {ω | X ω = m} = P.real {ω | X ω ≤ m} := by
      have hd : Disjoint {ω | X ω < m} {ω | X ω = m} :=
        Set.disjoint_left.2 fun ω h1 h2 ↦ (show X ω < m from h1).ne (show X ω = m from h2)
      rw [← measureReal_union hd (hX (measurableSet_singleton m))]
      congr 1; ext ω; simp only [mem_union, mem_ofPred_eq]; exact le_iff_lt_or_eq.symm
    exact ⟨hm_ge_eq, hm_le_eq, by linarith⟩
  have hmid := (a + b) / 2
  have hmid_mem : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨hmid_ge, hmid_le, _⟩ := hint_m ((a + b) / 2) hmid_mem
  have ha_le_lt : P.real {ω | X ω ≤ a} ≤ P.real {ω | X ω < (a + b) / 2} :=
    measureReal_mono (fun ω hω ↦ lt_of_le_of_lt hω hmid_mem.1) (measure_ne_top P _)
  have hb_ge_gt : P.real {ω | b ≤ X ω} ≤ P.real {ω | (a + b) / 2 < X ω} :=
    measureReal_mono (fun ω hω ↦ lt_of_lt_of_le hmid_mem.2 hω) (measure_ne_top P _)
  have ha_eq : P.real {ω | X ω ≤ a} = 1 / 2 := by
    linarith [hdisj_lt_ge ((a + b) / 2)]
  have hb_eq : P.real {ω | b ≤ X ω} = 1 / 2 := by
    linarith [hdisj_le_gt ((a + b) / 2)]
  have hoo_eq : P.real {ω | X ω ∈ Ioo a b} = 0 := by
    have hd1 : Disjoint {ω | X ω ≤ a} {ω | X ω ∈ Ioo a b} :=
      Set.disjoint_left.2 fun ω h1 h2 ↦ not_lt.2 (show X ω ≤ a from h1) h2.1
    have hd2 : Disjoint ({ω | X ω ≤ a} ∪ {ω | X ω ∈ Ioo a b}) {ω | b ≤ X ω} :=
      Set.disjoint_left.2 fun ω h1 h2 ↦ by
        rcases h1 with h1 | h1
        · exact absurd (le_trans (show b ≤ X ω from h2) (show X ω ≤ a from h1)) hab.not_ge
        · exact not_le.2 h1.2 (show b ≤ X ω from h2)
    have huniv : ({ω | X ω ≤ a} ∪ {ω | X ω ∈ Ioo a b}) ∪ {ω | b ≤ X ω} = univ := by
      ext ω
      simp only [mem_union, mem_ofPred_eq, mem_Ioo, mem_univ, iff_true]
      rcases le_or_gt (X ω) a with h1 | h1
      · exact Or.inl (Or.inl h1)
      · rcases lt_or_ge (X ω) b with h2 | h2
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact Or.inr h2
    have hsum : P.real {ω | X ω ≤ a} + P.real {ω | X ω ∈ Ioo a b} + P.real {ω | b ≤ X ω} = 1 := by
      rw [← measureReal_union hd1 (hX measurableSet_Ioo),
        ← measureReal_union hd2 (hX measurableSet_Ici), huniv, probReal_univ]
    linarith
  exact ⟨hsub, hint_m, ha_eq, hb_eq, hoo_eq⟩

end RealLineMedian

end

end Papers.arxiv_2310_13668
