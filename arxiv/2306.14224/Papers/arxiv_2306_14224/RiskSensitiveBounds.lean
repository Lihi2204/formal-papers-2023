module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Stettner, "Long run stochastic
   control problems with general discounting", arXiv:2306.14224,
   https://arxiv.org/abs/2306.14224. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Papers.arxiv_2306_14224.AverageStationary
public import Papers.arxiv_2306_14224.RiskSensitiveBellman

/-!
# Global Risk-Sensitive Bounds and Jensen Sandwich Inequalities

Formalization of Lemma `\ref{lem1}`, Corollary `\ref{cor5}`, Proposition `\ref{prop3}`, and
the risk-neutral / risk-sensitive sandwich inequalities `\eqref{iiwi}`–`\eqref{crineq}` of
Łukasz Stettner, *Long run stochastic control problems with general discounting*
(`arXiv:2306.14224`, Section 3 lines 438–518 and Section 4 lines 696–707):

## Main declarations

- `Papers.«arxiv-2306.14224».lem1`: uniform Radon–Nikodym dominance
  $\mathbb{P}^a(x, B) \le K\,\mathbb{P}^a(x', B)$ on Polish Borel spaces under `(B.1)`.
- `Papers.«arxiv-2306.14224».cor5`: global uniform span bound
  $\|\Psi^{rgs} w\|_{sp} \le \|\gamma c\|_{sp} + \ln K$ under `(B.1)`.
- `Papers.«arxiv-2306.14224».riskSmallRadius` and `Papers.«arxiv-2306.14224».prop3`: invariant ball
  bound $\|(\Psi^{rgs})^n 0\|_{sp} \le \|\gamma c\|_{sp} - \ln(1 - \Delta e^{\|\gamma c\|_{sp}})$
  under `(A.1)`, `(A.2)`, and `(B.2)`.
- `Papers.«arxiv-2306.14224».iiwi` and `Papers.«arxiv-2306.14224».crineq`: Jensen sandwich bounds
  $I_{k,x}^{-\gamma,g}(V) \le J_{k,x}^g(V) \le I_{k,x}^{\gamma,g}(V)$ and
  $v^{-\gamma,g}(k, x) \le \lambda \le v^{\gamma,g}(k, x)$ for $\gamma > 0$.

## Source correspondence

Corresponds to `Ge.tex` (`arXiv:2306.14224`, Section 3 lines
438–518 and Section 4 lines 696–707).
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter Finset Function MeasurableSpace MeasureTheory
  ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace Papers.arxiv_2306_14224

/-! ### 1. Uniform Measure Dominance Under `(B.1)` (`Lemma 1`) -/

section Lemma1

variable {E U : Type*} [MetricSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
  [Nonempty E] [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U]

omit [Nonempty E] [MetricSpace U] [CompactSpace U] [Nonempty U] in
/-- **Lemma 1** (`Ge.tex`, `\label{lem1}`): On a Polish Borel state space `E`, `(B.1)` implies that
for all $x, x' \in E$, $a \in U$, and Borel sets $B \subseteq E$,
$\mathbb{P}^a(x, B) \le K\,\mathbb{P}^a(x', B)$ (mutual absolute continuity with uniform density
bounds $1/K$ and $K$). -/
theorem lem1 {P : Kernel (E × U) E} [IsMarkovKernel P] {K : ℝ} (hB1 : SatisfiesB1 P K)
    (x x' : E) (a : U) {B : Set E} (hB : MeasurableSet B) :
    (P (x, a) B).toReal ≤ K * (P (x', a) B).toReal := by
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hB1.one_le
  have hcomp_le : ∀ C : Set E, IsCompact C → (P (x, a) C).toReal ≤ K * (P (x', a) C).toReal := by
    intro C hC
    by_cases hC_ne : C.Nonempty
    · have hmeasC : MeasurableSet C := hC.isClosed.measurableSet
      have hstep_n : ∀ n : ℕ,
          Real.exp n * (P (x, a) C).toReal + (P (x, a) Cᶜ).toReal ≤
            K * (Real.exp n * (P (x', a) C).toReal + (P (x', a) Cᶜ).toReal) := by
        intro n
        let g : ℕ → E →ᵇ ℝ := fun m ↦
          { toFun := fun y ↦ (n : ℝ) * max 0 (1 - ((m : ℝ) + 1) * Metric.infDist y C)
            continuous_toFun := continuous_const.mul
              (continuous_const.max (continuous_const.sub
                (continuous_const.mul (Metric.continuous_infDist_pt C))))
            map_bounded' := ⟨2 * (n : ℝ), fun y₁ y₂ ↦ by
              have hb : ∀ y : E,
                  |(n : ℝ) * max 0 (1 - ((m : ℝ) + 1) * Metric.infDist y C)| ≤ (n : ℝ) := by
                intro y
                rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (le_max_left _ _))]
                refine mul_le_of_le_one_right (Nat.cast_nonneg n) (max_le zero_le_one ?_)
                have : 0 ≤ ((m : ℝ) + 1) * Metric.infDist y C :=
                  mul_nonneg (by positivity) Metric.infDist_nonneg
                linarith
              rw [Real.dist_eq]
              linarith [abs_sub ((n : ℝ) * max 0 (1 - ((m : ℝ) + 1) * Metric.infDist y₁ C))
                ((n : ℝ) * max 0 (1 - ((m : ℝ) + 1) * Metric.infDist y₂ C)), hb y₁, hb y₂]⟩ }
        have hratio_m : ∀ m : ℕ,
            ∫ y, Real.exp (g m y) ∂P (x, a) ≤ K * ∫ y, Real.exp (g m y) ∂P (x', a) := fun m ↦
          (div_le_iff₀ (integral_exp_pos (P (x', a)) (g m))).mp (hB1.ratio_le (g m) x x' a)
        have hlim : ∀ μ : Measure E, IsProbabilityMeasure μ →
            Tendsto (fun m ↦ ∫ y, Real.exp (g m y) ∂μ) atTop
              (𝓝 (Real.exp n * (μ C).toReal + (μ Cᶜ).toReal)) := by
          intro μ _
          have heq_lim : Real.exp n * (μ C).toReal + (μ Cᶜ).toReal =
              ∫ y, C.indicator (fun _ ↦ Real.exp n) y + Cᶜ.indicator (fun _ ↦ (1 : ℝ)) y ∂μ := by
            rw [integral_add ((integrable_const _).indicator hmeasC)
              ((integrable_const _).indicator hmeasC.compl),
              integral_indicator_const _ hmeasC, integral_indicator_const _ hmeasC.compl,
              smul_eq_mul, smul_eq_mul, Measure.real, Measure.real]
            ring
          rw [heq_lim]
          refine tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp n)
            (fun m ↦ ((Real.continuous_exp.comp (g m).continuous).measurable.aestronglyMeasurable))
            (integrable_const _)
            (fun m ↦ ae_of_all _ fun y ↦ ?_)
            (ae_of_all _ fun y ↦ ?_)
          · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            refine Real.exp_le_exp.mpr ?_
            dsimp only [g, BoundedContinuousFunction.coe_mk]
            refine mul_le_of_le_one_right (Nat.cast_nonneg n) (max_le zero_le_one ?_)
            have : 0 ≤ ((m : ℝ) + 1) * Metric.infDist y C :=
              mul_nonneg (by positivity) Metric.infDist_nonneg
            linarith
          · by_cases hyC : y ∈ C
            · have hdist0 : Metric.infDist y C = 0 := Metric.infDist_zero_of_mem hyC
              have hconst : (fun m : ℕ ↦ Real.exp (g m y)) = fun _ ↦ Real.exp n := by
                ext m
                simp [g, hdist0]
              rw [hconst, Set.indicator_of_mem hyC,
                Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hyC), add_zero]
              exact tendsto_const_nhds
            · have hdist_pos : 0 < Metric.infDist y C :=
                (hC.isClosed.notMem_iff_infDist_pos hC_ne).mp hyC
              obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / Metric.infDist y C)
              have hev : ∀ᶠ m : ℕ in atTop,
                  Real.exp (g m y) =
                    C.indicator (fun _ ↦ Real.exp n) y + Cᶜ.indicator (fun _ ↦ (1 : ℝ)) y := by
                refine eventually_atTop.mpr ⟨M₀, fun m hm ↦ ?_⟩
                have hm1 : 1 ≤ ((m : ℝ) + 1) * Metric.infDist y C := by
                  have h1 : 1 / Metric.infDist y C < (m : ℝ) + 1 := by
                    have : (M₀ : ℝ) ≤ m := Nat.cast_le.mpr hm
                    linarith
                  exact (div_lt_iff₀ hdist_pos).mp h1 |>.le
                simp [g, max_eq_left (sub_nonpos.mpr hm1), hyC]
              exact tendsto_congr' hev |>.mpr tendsto_const_nhds
        exact le_of_tendsto_of_tendsto (hlim (P (x, a)) inferInstance)
          ((hlim (P (x', a)) inferInstance).const_mul K)
          (eventually_atTop.mpr ⟨0, fun m _ ↦ hratio_m m⟩)
      have hdiv_n : ∀ n : ℕ,
          (P (x, a) C).toReal + Real.exp (-n) * (P (x, a) Cᶜ).toReal ≤
            K * ((P (x', a) C).toReal + Real.exp (-n) * (P (x', a) Cᶜ).toReal) := by
        intro n
        have h1 := mul_le_mul_of_nonneg_left (hstep_n n) (Real.exp_pos (-n)).le
        have hexp_cancel : Real.exp (-n) * Real.exp n = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have hL : Real.exp (-n) * (Real.exp n * (P (x, a) C).toReal + (P (x, a) Cᶜ).toReal) =
            (P (x, a) C).toReal + Real.exp (-n) * (P (x, a) Cᶜ).toReal := by
          calc
            Real.exp (-n) * (Real.exp n * (P (x, a) C).toReal + (P (x, a) Cᶜ).toReal)
              = (Real.exp (-n) * Real.exp n) * (P (x, a) C).toReal +
                  Real.exp (-n) * (P (x, a) Cᶜ).toReal := by ring
            _ = (P (x, a) C).toReal + Real.exp (-n) * (P (x, a) Cᶜ).toReal := by
              rw [hexp_cancel, one_mul]
        have hR :
            Real.exp (-n) * (K * (Real.exp n * (P (x', a) C).toReal + (P (x', a) Cᶜ).toReal)) =
              K * ((P (x', a) C).toReal + Real.exp (-n) * (P (x', a) Cᶜ).toReal) := by
          calc
            Real.exp (-n) * (K * (Real.exp n * (P (x', a) C).toReal + (P (x', a) Cᶜ).toReal))
              = K * ((Real.exp (-n) * Real.exp n) * (P (x', a) C).toReal +
                  Real.exp (-n) * (P (x', a) Cᶜ).toReal) := by ring
            _ = K * ((P (x', a) C).toReal + Real.exp (-n) * (P (x', a) Cᶜ).toReal) := by
              rw [hexp_cancel, one_mul]
        rwa [hL, hR] at h1
      have hneg_tendsto : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      have hL_lim : Tendsto
          (fun n : ℕ ↦ (P (x, a) C).toReal + Real.exp (-n) * (P (x, a) Cᶜ).toReal)
          atTop (𝓝 (P (x, a) C).toReal) := by
        simpa using tendsto_const_nhds.add (hneg_tendsto.mul_const _)
      have hR_lim : Tendsto
          (fun n : ℕ ↦ K * ((P (x', a) C).toReal + Real.exp (-n) * (P (x', a) Cᶜ).toReal))
          atTop (𝓝 (K * (P (x', a) C).toReal)) := by
        simpa using (tendsto_const_nhds.add (hneg_tendsto.mul_const _)).const_mul K
      exact le_of_tendsto_of_tendsto hL_lim hR_lim
        (eventually_atTop.mpr ⟨0, fun n _ ↦ hdiv_n n⟩)
    · rw [Set.not_nonempty_iff_eq_empty] at hC_ne
      simp [hC_ne]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨C, hCB, hC_comp, hC_lt⟩ := hB.exists_isCompact_lt_add (measure_ne_top (P (x, a)) B) hε0
  have hmeasC : MeasurableSet C := hC_comp.isClosed.measurableSet
  have hBC_sub : (P (x, a) B).toReal ≤ (P (x, a) C).toReal + ε := by
    have hdiff_eq : P (x, a) B = P (x, a) (B \ C) + P (x, a) C := by
      have h1 : P (x, a) (B \ C) + P (x, a) (B ∩ C) = P (x, a) B :=
        measure_sdiff_add_inter B hmeasC
      rw [Set.inter_eq_right.mpr hCB] at h1
      exact h1.symm
    have hlt' := hC_lt
    rw [hdiff_eq, add_comm (P (x, a) (B \ C)) (P (x, a) C)] at hlt'
    have hrem_lt : P (x, a) (B \ C) < ENNReal.ofReal ε :=
      (ENNReal.add_lt_add_iff_left (measure_ne_top _ _)).mp hlt'
    have hrem_le : (P (x, a) (B \ C)).toReal ≤ ε :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hrem_lt.le).trans_eq (ENNReal.toReal_ofReal hε.le)
    rw [hdiff_eq, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    linarith
  have hC_right : (P (x', a) C).toReal ≤ (P (x', a) B).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hCB)
  calc
    (P (x, a) B).toReal ≤ (P (x, a) C).toReal + ε := hBC_sub
    _ ≤ K * (P (x', a) C).toReal + ε := add_le_add_left (hcomp_le C hC_comp) ε
    _ ≤ K * (P (x', a) B).toReal + ε :=
      add_le_add_left (mul_le_mul_of_nonneg_left hC_right hK0.le) ε

end Lemma1

/-! ### 2. Global Bounds Under `(B.1)` and `(B.2)` (`Corollary 5`, `Proposition 3`) -/

section GlobalBounds

variable {E U : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [Nonempty E] [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U]

/-- **Corollary 5** (`Ge.tex`, `\label{cor5}`): Under `(B.1)`, for every $w \in C_{sp}$,
$$\|\Psi^{rgs} w\|_{sp} \le \|\gamma c\|_{sp} + \ln K.$$ -/
theorem cor5 {P : Kernel (E × U) E} [IsMarkovKernel P]
    (hA2 : SatisfiesA2 P) {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ) (γ : ℝ)
    (isMax : Bool) {K : ℝ} (hB1 : SatisfiesB1 P K) (w : TimeSpanBCF E) :
    ‖riskBellmanOp hA2 hφ c γ isMax w‖ ≤ rawSpan (fun q ↦ γ * c q) + Real.log K := by
  rw [TimeSpanBCF.norm_def]
  refine TimeSpanBCF.spanSupNorm_le_of_forall_rawSpan_le _ fun i ↦ ?_
  rw [riskBellmanOp_rawSpan_toSeq_eq]
  refine rawSpan_le_of_forall_sub_le fun x x' ↦ ?_
  have hcont : ∀ z : E, Continuous (fun a : U ↦ riskBellmanKernel P φ c γ w i (z, a)) :=
    fun z ↦ (continuous_riskBellmanKernel hA2 φ c γ w i).comp
      (continuous_const.prodMk continuous_id)
  have hex_a : ∃ a : U,
      riskBellmanSlice hA2 hφ c γ isMax w i x - riskBellmanSlice hA2 hφ c γ isMax w i x' ≤
        riskBellmanKernel P φ c γ w i (x, a) - riskBellmanKernel P φ c γ w i (x', a) := by
    cases isMax
    · obtain ⟨a, _, ha⟩ :=
        isCompact_univ.exists_isMinOn Set.univ_nonempty (hcont x').continuousOn
      refine ⟨a, ?_⟩
      simp only [riskBellmanSlice_apply, Bool.false_eq_true, ↓reduceIte]
      have h1 : (⨅ b : U, riskBellmanKernel P φ c γ w i (x, b)) ≤
          riskBellmanKernel P φ c γ w i (x, a) :=
        ciInf_le (by simpa using isCompact_univ.bddBelow_image (hcont x).continuousOn) a
      have h2 : (⨅ b : U, riskBellmanKernel P φ c γ w i (x', b)) =
          riskBellmanKernel P φ c γ w i (x', a) :=
        le_antisymm
          (ciInf_le (by simpa using isCompact_univ.bddBelow_image (hcont x').continuousOn) a)
          (le_ciInf fun b ↦ ha (Set.mem_univ b))
      linarith
    · obtain ⟨a, _, ha⟩ :=
        isCompact_univ.exists_isMaxOn Set.univ_nonempty (hcont x).continuousOn
      refine ⟨a, ?_⟩
      simp only [riskBellmanSlice_apply, ↓reduceIte]
      have h1 : (⨆ b : U, riskBellmanKernel P φ c γ w i (x, b)) =
          riskBellmanKernel P φ c γ w i (x, a) :=
        le_antisymm (ciSup_le fun b ↦ ha (Set.mem_univ b))
          (le_ciSup (by simpa using isCompact_univ.bddAbove_image (hcont x).continuousOn) a)
      have h2 : riskBellmanKernel P φ c γ w i (x', a) ≤
          ⨆ b : U, riskBellmanKernel P φ c γ w i (x', b) :=
        le_ciSup (by simpa using isCompact_univ.bddAbove_image (hcont x').continuousOn) a
      linarith
  obtain ⟨a, ha⟩ := hex_a
  rw [riskBellmanKernel_eq, riskBellmanKernel_eq] at ha
  have hS_bddA : BddAbove (Set.range fun q : E × U ↦ γ * c q) :=
    ⟨|γ| * ‖c‖, by
      rintro _ ⟨q, rfl⟩
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (c.norm_coe_le_norm q) (abs_nonneg γ)⟩
  have hS_bddB : BddBelow (Set.range fun q : E × U ↦ γ * c q) :=
    ⟨-(|γ| * ‖c‖), by
      rintro _ ⟨q, rfl⟩
      refine neg_le_of_abs_le ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (c.norm_coe_le_norm q) (abs_nonneg γ)⟩
  have hc_sub : φ i * c (x, a) * γ - φ i * c (x', a) * γ ≤ rawSpan (fun q ↦ γ * c q) := by
    have heq : φ i * c (x, a) * γ - φ i * c (x', a) * γ =
        φ i * ((fun q ↦ γ * c q) (x, a) - (fun q ↦ γ * c q) (x', a)) := by ring
    rw [heq]
    by_cases hdiff_nn : 0 ≤ (fun q ↦ γ * c q) (x, a) - (fun q ↦ γ * c q) (x', a)
    · calc
        φ i * ((fun q ↦ γ * c q) (x, a) - (fun q ↦ γ * c q) (x', a))
          ≤ 1 * rawSpan (fun q ↦ γ * c q) :=
            mul_le_mul (hφ.le_one i) (sub_le_rawSpan hS_bddA hS_bddB (x, a) (x', a))
              hdiff_nn zero_le_one
        _ = rawSpan (fun q ↦ γ * c q) := one_mul _
    · push Not at hdiff_nn
      exact (mul_nonpos_of_nonneg_of_nonpos (hφ.nonneg i) hdiff_nn.le).trans
        (rawSpan_nonneg hS_bddA hS_bddB)
  have hlog_sub :
      Real.log (∫ y, Real.exp (w.toSeq (i + 1) y) ∂P (x, a)) -
        Real.log (∫ y, Real.exp (w.toSeq (i + 1) y) ∂P (x', a)) ≤ Real.log K := by
    have hpos1 := integral_exp_pos (P (x, a)) (w.toSeq (i + 1))
    have hpos2 := integral_exp_pos (P (x', a)) (w.toSeq (i + 1))
    rw [← Real.log_div hpos1.ne' hpos2.ne']
    exact Real.log_le_log (div_pos hpos1 hpos2) (hB1.ratio_le (w.toSeq (i + 1)) x x' a)
  linarith

/-- Radius $r(\gamma) = \|\gamma c\|_{sp} - \ln(1 - \Delta e^{\|\gamma c\|_{sp}})$ under `(B.2)`. -/
def riskSmallRadius (c : (E × U) →ᵇ ℝ) (Δ γ : ℝ) : ℝ :=
  rawSpan (fun q ↦ γ * c q) - Real.log (1 - Δ * Real.exp (rawSpan (fun q ↦ γ * c q)))

omit [MeasurableSpace E] [OpensMeasurableSpace E] [Nonempty E]
  [CompactSpace U] [Nonempty U] [MeasurableSpace U] in
lemma riskSmallRadius_def (c : (E × U) →ᵇ ℝ) (Δ γ : ℝ) :
    riskSmallRadius c Δ γ =
      rawSpan (fun q ↦ γ * c q) - Real.log (1 - Δ * Real.exp (rawSpan (fun q ↦ γ * c q))) := rfl

/-- **Proposition 3** (`Ge.tex`, `\label{prop3}`): Under `(A.1)`, `(A.2)`, and `(B.2)`, for
$w_0 = 0 \in C_{sp}$ and every $n \in \mathbb{N}$,
$$\|(\Psi^{rgs})^n 0\|_{sp} \le r(\gamma) =
  \|\gamma c\|_{sp} - \ln(1 - \Delta e^{\|\gamma c\|_{sp}}).$$ -/
theorem prop3 {P : Kernel (E × U) E} [IsMarkovKernel P]
    {Δ : ℝ} (hA1 : SatisfiesA1 P Δ) (hA2 : SatisfiesA2 P)
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ) (γ : ℝ) (isMax : Bool)
    (hB2 : SatisfiesB2 c Δ γ) (n : ℕ) :
    ‖(riskBellmanOp hA2 hφ c γ isMax)^[n] 0‖ ≤ riskSmallRadius c Δ γ := by
  let S : ℝ := rawSpan (fun q ↦ γ * c q)
  have hS_bddA : BddAbove (Set.range fun q : E × U ↦ γ * c q) :=
    ⟨|γ| * ‖c‖, by
      rintro _ ⟨q, rfl⟩
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (c.norm_coe_le_norm q) (abs_nonneg γ)⟩
  have hS_bddB : BddBelow (Set.range fun q : E × U ↦ γ * c q) :=
    ⟨-(|γ| * ‖c‖), by
      rintro _ ⟨q, rfl⟩
      refine neg_le_of_abs_le ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (c.norm_coe_le_norm q) (abs_nonneg γ)⟩
  have hS0 : 0 ≤ S := rawSpan_nonneg hS_bddA hS_bddB
  have hB2' : Δ * Real.exp S < 1 := by
    have h := (SatisfiesB2_def c Δ γ).mp hB2
    linarith [mul_comm (Real.exp S) Δ]
  have hstep : ∀ w : TimeSpanBCF E,
      ‖riskBellmanOp hA2 hφ c γ isMax w‖ ≤ S + Real.log (Δ * Real.exp ‖w‖ + 1) := by
    intro w
    rw [TimeSpanBCF.norm_def]
    refine TimeSpanBCF.spanSupNorm_le_of_forall_rawSpan_le _ fun i ↦ ?_
    rw [riskBellmanOp_rawSpan_toSeq_eq]
    refine rawSpan_le_of_forall_sub_le fun x x' ↦ ?_
    have hcont : ∀ z : E, Continuous (fun a : U ↦ riskBellmanKernel P φ c γ w i (z, a)) :=
      fun z ↦ (continuous_riskBellmanKernel hA2 φ c γ w i).comp
        (continuous_const.prodMk continuous_id)
    have hex_a : ∃ a : U,
        riskBellmanSlice hA2 hφ c γ isMax w i x - riskBellmanSlice hA2 hφ c γ isMax w i x' ≤
          riskBellmanKernel P φ c γ w i (x, a) - riskBellmanKernel P φ c γ w i (x', a) := by
      cases isMax
      · obtain ⟨a, _, ha⟩ :=
          isCompact_univ.exists_isMinOn Set.univ_nonempty (hcont x').continuousOn
        refine ⟨a, ?_⟩
        simp only [riskBellmanSlice_apply, Bool.false_eq_true, ↓reduceIte]
        have h1 : (⨅ b : U, riskBellmanKernel P φ c γ w i (x, b)) ≤
            riskBellmanKernel P φ c γ w i (x, a) :=
          ciInf_le (by simpa using isCompact_univ.bddBelow_image (hcont x).continuousOn) a
        have h2 : (⨅ b : U, riskBellmanKernel P φ c γ w i (x', b)) =
            riskBellmanKernel P φ c γ w i (x', a) :=
          le_antisymm
            (ciInf_le (by simpa using isCompact_univ.bddBelow_image (hcont x').continuousOn) a)
            (le_ciInf fun b ↦ ha (Set.mem_univ b))
        linarith
      · obtain ⟨a, _, ha⟩ :=
          isCompact_univ.exists_isMaxOn Set.univ_nonempty (hcont x).continuousOn
        refine ⟨a, ?_⟩
        simp only [riskBellmanSlice_apply, ↓reduceIte]
        have h1 : (⨆ b : U, riskBellmanKernel P φ c γ w i (x, b)) =
            riskBellmanKernel P φ c γ w i (x, a) :=
          le_antisymm (ciSup_le fun b ↦ ha (Set.mem_univ b))
            (le_ciSup (by simpa using isCompact_univ.bddAbove_image (hcont x).continuousOn) a)
        have h2 : riskBellmanKernel P φ c γ w i (x', a) ≤
            ⨆ b : U, riskBellmanKernel P φ c γ w i (x', b) :=
          le_ciSup (by simpa using isCompact_univ.bddAbove_image (hcont x').continuousOn) a
        linarith
    obtain ⟨a, ha⟩ := hex_a
    rw [riskBellmanKernel_eq, riskBellmanKernel_eq] at ha
    have hc_sub : φ i * c (x, a) * γ - φ i * c (x', a) * γ ≤ S := by
      have heq : φ i * c (x, a) * γ - φ i * c (x', a) * γ =
          φ i * ((fun q ↦ γ * c q) (x, a) - (fun q ↦ γ * c q) (x', a)) := by ring
      rw [heq]
      by_cases hdiff_nn : 0 ≤ (fun q ↦ γ * c q) (x, a) - (fun q ↦ γ * c q) (x', a)
      · calc
          φ i * ((fun q ↦ γ * c q) (x, a) - (fun q ↦ γ * c q) (x', a))
            ≤ 1 * S := mul_le_mul (hφ.le_one i) (sub_le_rawSpan hS_bddA hS_bddB (x, a) (x', a))
              hdiff_nn zero_le_one
          _ = S := one_mul S
      · push Not at hdiff_nn
        exact (mul_nonpos_of_nonneg_of_nonpos (hφ.nonneg i) hdiff_nn.le).trans hS0
    let m : ℝ := ⨅ y, w.toSeq (i + 1) y
    let wbar : E →ᵇ ℝ := w.toSeq (i + 1) - BoundedContinuousFunction.const E m
    have hwbar_low : ∀ y, 0 ≤ wbar y :=
      fun y ↦ sub_nonneg.mpr (ciInf_le (w.toSeq (i + 1)).isBounded_range.bddBelow y)
    have hwbar_high : ∀ y, wbar y ≤ ‖w‖ := by
      intro y
      rw [TimeSpanBCF.norm_def]
      have hm_ge : w.toSeq (i + 1) y - rawSpan (w.toSeq (i + 1)) ≤ m := by
        refine le_ciInf fun z ↦ ?_
        have hz := sub_le_rawSpan (w.toSeq (i + 1)).isBounded_range.bddAbove
          (w.toSeq (i + 1)).isBounded_range.bddBelow y z
        linarith
      have hsub : wbar y ≤ rawSpan (w.toSeq (i + 1)) := by
        change w.toSeq (i + 1) y - m ≤ _
        linarith
      exact hsub.trans (w.rawSpan_le_spanSupNorm (i + 1))
    have hshift : w.toSeq (i + 1) = wbar + BoundedContinuousFunction.const E m := by
      ext y; simp [wbar]
    have hlog_eq :
        Real.log (∫ y, Real.exp (w.toSeq (i + 1) y) ∂P (x, a)) -
          Real.log (∫ y, Real.exp (w.toSeq (i + 1) y) ∂P (x', a)) =
        Real.log ((∫ y, Real.exp (wbar y) ∂P (x, a)) / (∫ y, Real.exp (wbar y) ∂P (x', a))) := by
      rw [hshift, log_integral_exp_add_const (P (x, a)) wbar m,
        log_integral_exp_add_const (P (x', a)) wbar m,
        Real.log_div (integral_exp_pos (P (x, a)) wbar).ne'
          (integral_exp_pos (P (x', a)) wbar).ne']
      ring
    let expWbar : E →ᵇ ℝ :=
      { toFun := fun y ↦ Real.exp (wbar y)
        continuous_toFun := Real.continuous_exp.comp wbar.continuous
        map_bounded' := ⟨2 * Real.exp ‖w‖, fun y₁ y₂ ↦ by
          have hb : ∀ y : E, |Real.exp (wbar y)| ≤ Real.exp ‖w‖ := fun y ↦ by
            rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (hwbar_high y)
          rw [Real.dist_eq]
          linarith [abs_sub (Real.exp (wbar y₁)) (Real.exp (wbar y₂)), hb y₁, hb y₂]⟩ }
    have hexp_span : rawSpan expWbar ≤ Real.exp ‖w‖ - 1 := by
      refine rawSpan_le_of_forall_sub_le fun y₁ y₂ ↦ ?_
      have h1 : expWbar y₁ ≤ Real.exp ‖w‖ := Real.exp_le_exp.mpr (hwbar_high y₁)
      have h2 : 1 ≤ expWbar y₂ := Real.one_le_exp (hwbar_low y₂)
      linarith
    have hdob := integral_sub_integral_le_dobrushin_mul_rawSpan
      (fun {D} hD ↦ hA1.measure_sub_le x x' a a hD)
      expWbar.continuous.measurable expWbar.isBounded_range.bddAbove
      expWbar.isBounded_range.bddBelow
    have hden_ge : 1 ≤ ∫ y, expWbar y ∂P (x', a) := by
      have hint : Integrable (fun y ↦ expWbar y) (P (x', a)) :=
        Integrable.of_bound expWbar.continuous.measurable.aestronglyMeasurable
          (Real.exp ‖w‖) (ae_of_all _ fun y ↦ by
            dsimp only [expWbar, BoundedContinuousFunction.coe_mk]
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_exp.mpr (hwbar_high y))
      calc
        (1 : ℝ) = ∫ _y, (1 : ℝ) ∂P (x', a) := by simp
        _ ≤ ∫ y, expWbar y ∂P (x', a) :=
          integral_mono (integrable_const _) hint fun y ↦ Real.one_le_exp (hwbar_low y)
    have hnum_diff : (∫ y, expWbar y ∂P (x, a)) - (∫ y, expWbar y ∂P (x', a)) ≤
        Δ * (Real.exp ‖w‖ - 1) :=
      hdob.trans (mul_le_mul_of_nonneg_left hexp_span hA1.nonneg)
    have hdiv_le : (∫ y, expWbar y ∂P (x, a)) / (∫ y, expWbar y ∂P (x', a)) ≤
        Δ * Real.exp ‖w‖ + 1 := by
      have hpos2 : 0 < ∫ y, expWbar y ∂P (x', a) := integral_exp_pos (P (x', a)) wbar
      rw [div_le_iff₀ hpos2]
      have h1 : Δ * (Real.exp ‖w‖ - 1) ≤ Δ * Real.exp ‖w‖ := by linarith [hA1.nonneg]
      have h2 : Δ * Real.exp ‖w‖ ≤ (Δ * Real.exp ‖w‖) * ∫ y, expWbar y ∂P (x', a) :=
        le_mul_of_one_le_right (mul_nonneg hA1.nonneg (Real.exp_pos _).le) hden_ge
      calc
        ∫ y, expWbar y ∂P (x, a)
          ≤ ∫ y, expWbar y ∂P (x', a) + Δ * (Real.exp ‖w‖ - 1) := by linarith [hnum_diff]
        _ ≤ ∫ y, expWbar y ∂P (x', a) + Δ * Real.exp ‖w‖ := by linarith
        _ ≤ ∫ y, expWbar y ∂P (x', a) +
              (Δ * Real.exp ‖w‖) * ∫ y, expWbar y ∂P (x', a) := by linarith [h2]
        _ = (Δ * Real.exp ‖w‖ + 1) * ∫ y, expWbar y ∂P (x', a) := by ring
    have hlog_le :
        Real.log ((∫ y, Real.exp (wbar y) ∂P (x, a)) / (∫ y, Real.exp (wbar y) ∂P (x', a))) ≤
          Real.log (Δ * Real.exp ‖w‖ + 1) :=
      Real.log_le_log (div_pos (integral_exp_pos (P (x, a)) wbar)
        (integral_exp_pos (P (x', a)) wbar)) hdiv_le
    linarith
  have hinv : ∀ k : ℕ, ‖(riskBellmanOp hA2 hφ c γ isMax)^[k] 0‖ ≤ riskSmallRadius c Δ γ := by
    intro k
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq, norm_zero]
      unfold riskSmallRadius
      have hlog_neg : Real.log (1 - Δ * Real.exp S) ≤ 0 :=
        Real.log_nonpos (by linarith) (by linarith [mul_nonneg hA1.nonneg (Real.exp_pos S).le])
      linarith
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine (hstep _).trans ?_
      have hexp_le : Real.exp ‖(riskBellmanOp hA2 hφ c γ isMax)^[k] 0‖ ≤
          Real.exp S / (1 - Δ * Real.exp S) := by
        calc
          Real.exp ‖(riskBellmanOp hA2 hφ c γ isMax)^[k] 0‖
            ≤ Real.exp (riskSmallRadius c Δ γ) := Real.exp_le_exp.mpr ih
          _ = Real.exp S * (Real.exp (Real.log (1 - Δ * Real.exp S)))⁻¹ := by
            unfold riskSmallRadius
            dsimp only [S]
            rw [Real.exp_sub, div_eq_mul_inv]
          _ = Real.exp S / (1 - Δ * Real.exp S) := by
            rw [Real.exp_log (by linarith), div_eq_mul_inv]
      have harg_le : Δ * Real.exp ‖(riskBellmanOp hA2 hφ c γ isMax)^[k] 0‖ + 1 ≤
          1 / (1 - Δ * Real.exp S) := by
        have h1 := mul_le_mul_of_nonneg_left hexp_le hA1.nonneg
        have hden_pos : 0 < 1 - Δ * Real.exp S := by linarith
        have halg : Δ * (Real.exp S / (1 - Δ * Real.exp S)) + 1 = 1 / (1 - Δ * Real.exp S) := by
          field_simp
          ring
        linarith
      have hlog_mono :
          Real.log (Δ * Real.exp ‖(riskBellmanOp hA2 hφ c γ isMax)^[k] 0‖ + 1) ≤
            -Real.log (1 - Δ * Real.exp S) := by
        have hpos_arg : 0 < Δ * Real.exp ‖(riskBellmanOp hA2 hφ c γ isMax)^[k] 0‖ + 1 := by
          have := hA1.nonneg
          positivity
        calc
          Real.log (Δ * Real.exp ‖(riskBellmanOp hA2 hφ c γ isMax)^[k] 0‖ + 1)
            ≤ Real.log (1 / (1 - Δ * Real.exp S)) := Real.log_le_log hpos_arg harg_le
          _ = -Real.log (1 - Δ * Real.exp S) := by rw [one_div, Real.log_inv]
      unfold riskSmallRadius
      linarith
  exact hinv n

end GlobalBounds

/-! ### 3. Risk-Neutral / Risk-Sensitive Sandwich Inequalities (`\eqref{iiwi}`, `\eqref{crineq}`) -/

section SandwichBounds

lemma jensen_log_integral_exp_ge {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY_meas : Measurable Y) {B : ℝ} (hY_bd : ∀ ω, |Y ω| ≤ B) :
    ∫ ω, Y ω ∂μ ≤ Real.log (∫ ω, Real.exp (Y ω) ∂μ) := by
  have hint_Y : Integrable Y μ :=
    Integrable.of_bound hY_meas.aestronglyMeasurable B (ae_of_all _ hY_bd)
  have hint_exp : Integrable (fun ω ↦ Real.exp (Y ω)) μ :=
    Integrable.of_bound ((Real.continuous_exp.measurable.comp hY_meas).aestronglyMeasurable)
      (Real.exp B) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hY_bd ω)))
  let m : ℝ := ∫ ω, Y ω ∂μ
  have hline : ∫ ω, ((Y ω - m) + 1) ∂μ ≤ ∫ ω, Real.exp (Y ω) * Real.exp (-m) ∂μ := by
    refine integral_mono ((hint_Y.sub (integrable_const m)).add (integrable_const 1))
      (hint_exp.mul_const _) fun ω ↦ ?_
    have h1 := Real.add_one_le_exp (Y ω - m)
    rwa [sub_eq_add_neg, Real.exp_add] at h1
  have hleft : ∫ ω, ((Y ω - m) + 1) ∂μ = 1 := by
    rw [integral_add (f := fun ω ↦ Y ω - m) (g := fun _ ↦ (1 : ℝ))
      (hint_Y.sub (integrable_const m)) (integrable_const 1),
      integral_sub hint_Y (integrable_const m)]
    simp [m]
  rw [hleft, integral_mul_const] at hline
  have hle : Real.exp m ≤ ∫ ω, Real.exp (Y ω) ∂μ := by
    have hmul := mul_le_mul_of_nonneg_right hline (Real.exp_pos m).le
    rw [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
    exact hmul
  have hlog := Real.log_le_log (Real.exp_pos m) hle
  rwa [Real.log_exp] at hlog

lemma sum_range_discount_eq (φ : ℕ → ℝ) (k n : ℕ) :
    ∑ j ∈ Finset.range n, φ (k + j) = discountPartialSum φ k n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, discountPartialSum_succ, Nat.add_comm n k]

variable {E U : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [MeasurableSingletonClass E] [Nonempty E]
  [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
  [OpensMeasurableSpace (E × U)]

omit [MeasurableSingletonClass E] [Nonempty E] [Nonempty U] in
/-- **Equation `\eqref{iiwi}`** (`Ge.tex`, line 702): For any admissible strategy $V$ and
$\gamma > 0$,
$$I_{k,x}^{-\gamma,g}(V) \le J_{k,x}^g(V) \le I_{k,x}^{\gamma,g}(V).$$ -/
theorem iiwi {P : Kernel (E × U) E} [IsMarkovKernel P]
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ)
    {γ : ℝ} (hγ : 0 < γ) (k : ℕ) (x : E) (V : AdmissibleStrategy E U) :
    riskDiscountedReward P φ c (-γ) k x V ≤ avgDiscountedReward P φ c k x V ∧
      avgDiscountedReward P φ c k x V ≤ riskDiscountedReward P φ c γ k x V := by
  let μ := trajMeasure P x V
  let Y : ℕ → (ℕ → E × U) → ℝ := fun n ω ↦ ∑ j ∈ Finset.range n, φ (k + j) * c (ω j)
  have hY_meas : ∀ n : ℕ, Measurable (Y n) := fun n ↦
    Finset.measurable_sum (Finset.range n) fun j _ ↦
      (c.continuous.measurable.comp (measurable_pi_apply j)).const_mul _
  have hY_bd : ∀ n : ℕ, ∀ ω, |Y n ω| ≤ (n : ℝ) * ‖c‖ := by
    intro n ω
    calc
      |∑ j ∈ Finset.range n, φ (k + j) * c (ω j)|
        ≤ ∑ j ∈ Finset.range n, |φ (k + j) * c (ω j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range n, ‖c‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hφ.nonneg (k + j))]
          calc
            φ (k + j) * |c (ω j)| ≤ 1 * ‖c‖ :=
              mul_le_mul (hφ.le_one (k + j)) (c.norm_coe_le_norm _) (abs_nonneg _) zero_le_one
            _ = ‖c‖ := one_mul _
      _ = (n : ℝ) * ‖c‖ := by simp
  have hstep_pos : ∀ n ≥ 1,
      (discountPartialSum φ k n)⁻¹ * ∫ ω, Y n ω ∂μ ≤
        (γ * discountPartialSum φ k n)⁻¹ * Real.log (∫ ω, Real.exp (γ * Y n ω) ∂μ) := by
    intro n hn
    have hsum_pos := hφ.partialSum_pos k hn
    have hj := jensen_log_integral_exp_ge μ ((hY_meas n).const_mul γ)
      (fun ω ↦ by
        rw [abs_mul, abs_of_pos hγ]
        exact mul_le_mul_of_nonneg_left (hY_bd n ω) hγ.le)
    rw [integral_const_mul] at hj
    have hmul := mul_le_mul_of_nonneg_left hj
      (inv_nonneg.mpr (mul_pos hγ hsum_pos).le)
    have hleft_eq :
        (γ * discountPartialSum φ k n)⁻¹ * (γ * ∫ ω, Y n ω ∂μ) =
          (discountPartialSum φ k n)⁻¹ * ∫ ω, Y n ω ∂μ := by
      have hγ_ne : γ ≠ 0 := hγ.ne'
      have hs_ne : discountPartialSum φ k n ≠ 0 := hsum_pos.ne'
      field_simp
    rwa [hleft_eq] at hmul
  have hstep_neg : ∀ n ≥ 1,
      (-γ * discountPartialSum φ k n)⁻¹ * Real.log (∫ ω, Real.exp (-γ * Y n ω) ∂μ) ≤
        (discountPartialSum φ k n)⁻¹ * ∫ ω, Y n ω ∂μ := by
    intro n hn
    have hsum_pos := hφ.partialSum_pos k hn
    have hj := jensen_log_integral_exp_ge μ ((hY_meas n).const_mul (-γ))
      (fun ω ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hY_bd n ω) (abs_nonneg _))
    rw [integral_const_mul] at hj
    have hmul := mul_le_mul_of_nonneg_left hj
      (inv_nonneg.mpr (mul_pos hγ hsum_pos).le)
    have hγ_ne : γ ≠ 0 := hγ.ne'
    have hs_ne : discountPartialSum φ k n ≠ 0 := hsum_pos.ne'
    have hleft_eq :
        (γ * discountPartialSum φ k n)⁻¹ * (-γ * ∫ ω, Y n ω ∂μ) =
          -((discountPartialSum φ k n)⁻¹ * ∫ ω, Y n ω ∂μ) := by
      field_simp
    have hright_eq :
        (-γ * discountPartialSum φ k n)⁻¹ * Real.log (∫ ω, Real.exp (-γ * Y n ω) ∂μ) =
          -((γ * discountPartialSum φ k n)⁻¹ * Real.log (∫ ω, Real.exp (-γ * Y n ω) ∂μ)) := by
      field_simp
    rw [hleft_eq] at hmul
    rw [hright_eq]
    linarith
  have havg_bd : ∀ n : ℕ, |(discountPartialSum φ k n)⁻¹ * ∫ ω, Y n ω ∂μ| ≤ ‖c‖ := fun n ↦
    abs_normalized_avgDiscountedReward_le hφ c k x V n
  have hexp_bound_general : ∀ (α : ℝ) (hα : α ≠ 0) (n : ℕ),
      |(α * discountPartialSum φ k n)⁻¹ * Real.log (∫ ω, Real.exp (α * Y n ω) ∂μ)| ≤ ‖c‖ := by
    intro α hα n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [norm_nonneg c]
    · have hsum_pos := hφ.partialSum_pos k hn
      have hint_exp : Integrable (fun ω ↦ Real.exp (α * Y n ω)) μ :=
        Integrable.of_bound
          ((Real.continuous_exp.measurable.comp ((hY_meas n).const_mul α)).aestronglyMeasurable)
          (Real.exp (|α| * ((n : ℝ) * ‖c‖))) (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hY_bd n ω) (abs_nonneg α))))
      have hY_abs_le : ∀ ω, |Y n ω| ≤ discountPartialSum φ k n * ‖c‖ := by
        intro ω
        calc
          |Y n ω| ≤ ∑ j ∈ Finset.range n, |φ (k + j) * c (ω j)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.range n, φ (k + j) * ‖c‖ :=
              Finset.sum_le_sum fun j _ ↦ by
                rw [abs_mul, abs_of_nonneg (hφ.nonneg (k + j))]
                exact mul_le_mul_of_nonneg_left (c.norm_coe_le_norm _) (hφ.nonneg (k + j))
          _ = (∑ j ∈ Finset.range n, φ (k + j)) * ‖c‖ := by rw [Finset.sum_mul]
          _ = discountPartialSum φ k n * ‖c‖ := by rw [sum_range_discount_eq]
      have hZ_le : ∫ ω, Real.exp (α * Y n ω) ∂μ ≤
          Real.exp (|α| * discountPartialSum φ k n * ‖c‖) := by
        calc
          ∫ ω, Real.exp (α * Y n ω) ∂μ
            ≤ ∫ _ω, Real.exp (|α| * discountPartialSum φ k n * ‖c‖) ∂μ :=
              integral_mono hint_exp (integrable_const _) fun ω ↦ Real.exp_le_exp.mpr (by
                have h1 : α * Y n ω ≤ |α| * |Y n ω| := (le_abs_self _).trans_eq (abs_mul _ _)
                have h2 : |α| * |Y n ω| ≤ |α| * (discountPartialSum φ k n * ‖c‖) :=
                  mul_le_mul_of_nonneg_left (hY_abs_le ω) (abs_nonneg α)
                linarith [show |α| * (discountPartialSum φ k n * ‖c‖) =
                  |α| * discountPartialSum φ k n * ‖c‖ by ring])
          _ = Real.exp (|α| * discountPartialSum φ k n * ‖c‖) := by simp
      have hZ_low : Real.exp (-(|α| * discountPartialSum φ k n * ‖c‖)) ≤
          ∫ ω, Real.exp (α * Y n ω) ∂μ := by
        calc
          Real.exp (-(|α| * discountPartialSum φ k n * ‖c‖))
            = ∫ _ω, Real.exp (-(|α| * discountPartialSum φ k n * ‖c‖)) ∂μ := by simp
          _ ≤ ∫ ω, Real.exp (α * Y n ω) ∂μ :=
              integral_mono (integrable_const _) hint_exp fun ω ↦ Real.exp_le_exp.mpr (by
                have h1 : -(|α| * |Y n ω|) ≤ α * Y n ω := neg_le_of_abs_le (by rw [abs_mul])
                have h2 : |α| * |Y n ω| ≤ |α| * discountPartialSum φ k n * ‖c‖ := by
                  have := mul_le_mul_of_nonneg_left (hY_abs_le ω) (abs_nonneg α)
                  linarith [show |α| * (discountPartialSum φ k n * ‖c‖) =
                    |α| * discountPartialSum φ k n * ‖c‖ by ring]
                linarith)
      have hZ_pos : 0 < ∫ ω, Real.exp (α * Y n ω) ∂μ :=
        lt_of_lt_of_le (Real.exp_pos _) hZ_low
      have hlog_abs : |Real.log (∫ ω, Real.exp (α * Y n ω) ∂μ)| ≤
          |α| * discountPartialSum φ k n * ‖c‖ := by
        rw [abs_le]
        constructor
        · have := Real.log_le_log (Real.exp_pos _) hZ_low
          rwa [Real.log_exp] at this
        · have := Real.log_le_log hZ_pos hZ_le
          rwa [Real.log_exp] at this
      rw [abs_mul, abs_inv, abs_mul, abs_of_pos hsum_pos]
      have hs_ne : discountPartialSum φ k n ≠ 0 := hsum_pos.ne'
      have ha_ne : |α| ≠ 0 := abs_ne_zero.mpr hα
      calc
        (|α| * discountPartialSum φ k n)⁻¹ * |Real.log (∫ ω, Real.exp (α * Y n ω) ∂μ)|
          ≤ (|α| * discountPartialSum φ k n)⁻¹ * (|α| * discountPartialSum φ k n * ‖c‖) :=
            mul_le_mul_of_nonneg_left hlog_abs
              (inv_nonneg.mpr (mul_nonneg (abs_nonneg α) hsum_pos.le))
        _ = ‖c‖ := by field_simp
  refine ⟨?_, ?_⟩
  · refine liminf_le_liminf_of_eventually_le_add
      (hexp_bound_general (-γ) (neg_ne_zero.mpr hγ.ne')) havg_bd tendsto_const_nhds ?_
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    simpa using hstep_neg n hn
  · refine liminf_le_liminf_of_eventually_le_add
      havg_bd (hexp_bound_general γ hγ.ne') tendsto_const_nhds ?_
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    simpa using hstep_pos n hn

end SandwichBounds

section ValueSandwich

variable {E U : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [MeasurableSingletonClass E] [Nonempty E]
  [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
  [OpensMeasurableSpace (E × U)]

/-- **Equation `\eqref{crineq}`** (`Ge.tex`, line 706): Under `(A.1)` and `(A.2)`, for any
$\gamma > 0$,
$$v^{-\gamma,g}(k, x) \le \lambda \le v^{\gamma,g}(k, x).$$ -/
theorem crineq {P : Kernel (E × U) E} [IsMarkovKernel P]
    {Δ : ℝ} (hA1 : SatisfiesA1 P Δ) (hA2 : SatisfiesA2 P)
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ)
    {γ : ℝ} (hγ : 0 < γ) (k : ℕ) (x : E) :
    riskDiscountedValue P φ c (-γ) k x ≤ avgValue P c x ∧
      avgValue P c x ≤ riskDiscountedValue P φ c γ k x := by
  have : Nonempty (AdmissibleStrategy E U) :=
    ⟨AdmissibleStrategy.ofStationary (fun _ ↦ Classical.arbitrary U) measurable_const⟩
  obtain ⟨lam, _, _, havg_eq, hthm2_val⟩ := thm2 hA1 hA2 hφ c
  have hval_eq : avgDiscountedValue P φ c k x = avgValue P c x := by
    rw [(hthm2_val k x).1, havg_eq x]
  rw [← hval_eq]
  have hbdd_avg : BddAbove (Set.range fun V : AdmissibleStrategy E U ↦
      avgDiscountedReward P φ c k x V) :=
    ⟨‖c‖, by
      rintro _ ⟨V, rfl⟩
      dsimp only
      rw [avgDiscountedReward_def]
      have h_upper : ∀ᶠ n : ℕ in atTop,
          (discountPartialSum φ k n)⁻¹ *
            ∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j) ∂trajMeasure P x V ≤ ‖c‖ :=
        eventually_atTop.mpr ⟨0, fun n _ ↦
          (abs_le.mp (abs_normalized_avgDiscountedReward_le hφ c k x V n)).2⟩
      have h_lower : IsBoundedUnder (· ≥ ·) atTop
          (fun n : ℕ ↦ (discountPartialSum φ k n)⁻¹ *
            ∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j) ∂trajMeasure P x V) :=
        ⟨-‖c‖, eventually_atTop.mpr ⟨0, fun n _ ↦
          (abs_le.mp (abs_normalized_avgDiscountedReward_le hφ c k x V n)).1⟩⟩
      exact liminf_le_of_frequently_le h_upper.frequently h_lower⟩
  have hbdd_pos : BddAbove (Set.range fun V : AdmissibleStrategy E U ↦
      riskDiscountedReward P φ c γ k x V) := by
    refine ⟨‖c‖, ?_⟩
    rintro _ ⟨V, rfl⟩
    dsimp only
    rw [riskDiscountedReward_def]
    have h_upper : ∀ᶠ n : ℕ in atTop,
        (γ * discountPartialSum φ k n)⁻¹ *
          Real.log (∫ ω, Real.exp (γ * ∑ j ∈ Finset.range n, φ (k + j) * c (ω j))
            ∂trajMeasure P x V) ≤ ‖c‖ := by
      refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      have hsum_pos := hφ.partialSum_pos k hn
      let Yn : (ℕ → E × U) → ℝ := fun ω ↦ ∑ j ∈ Finset.range n, φ (k + j) * c (ω j)
      have hYn_meas : Measurable Yn :=
        Finset.measurable_sum (Finset.range n) fun j _ ↦
          (c.continuous.measurable.comp (measurable_pi_apply j)).const_mul _
      have hYn_bd : ∀ ω, |Yn ω| ≤ (n : ℝ) * ‖c‖ := by
        intro ω
        calc
          |Yn ω| ≤ ∑ j ∈ Finset.range n, |φ (k + j) * c (ω j)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ Finset.range n, ‖c‖ := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (hφ.nonneg (k + j))]
              calc
                φ (k + j) * |c (ω j)| ≤ 1 * ‖c‖ :=
                  mul_le_mul (hφ.le_one (k + j)) (c.norm_coe_le_norm _) (abs_nonneg _) zero_le_one
                _ = ‖c‖ := one_mul _
          _ = (n : ℝ) * ‖c‖ := by simp
      have hint_exp : Integrable (fun ω ↦ Real.exp (γ * Yn ω)) (trajMeasure P x V) :=
        Integrable.of_bound
          ((Real.continuous_exp.measurable.comp (hYn_meas.const_mul γ)).aestronglyMeasurable)
          (Real.exp (γ * ((n : ℝ) * ‖c‖))) (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
              rw [abs_mul, abs_of_pos hγ]
              exact mul_le_mul_of_nonneg_left (hYn_bd ω) hγ.le)))
      have hZ_le : ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V ≤
          Real.exp (γ * discountPartialSum φ k n * ‖c‖) := by
        calc
          ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V
            ≤ ∫ _ω, Real.exp (γ * discountPartialSum φ k n * ‖c‖) ∂trajMeasure P x V := by
              refine integral_mono hint_exp (integrable_const _) fun ω ↦ Real.exp_le_exp.mpr ?_
              have hY_le : Yn ω ≤ discountPartialSum φ k n * ‖c‖ := by
                calc
                  ∑ j ∈ Finset.range n, φ (k + j) * c (ω j)
                    ≤ ∑ j ∈ Finset.range n, φ (k + j) * ‖c‖ :=
                      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
                        ((le_abs_self _).trans (c.norm_coe_le_norm _)) (hφ.nonneg (k + j))
                  _ = (∑ j ∈ Finset.range n, φ (k + j)) * ‖c‖ := by rw [Finset.sum_mul]
                  _ = discountPartialSum φ k n * ‖c‖ := by rw [sum_range_discount_eq]
              nlinarith
          _ = Real.exp (γ * discountPartialSum φ k n * ‖c‖) := by simp
      have hZ_pos : 0 < ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V := by
        have hlow : Real.exp (-(γ * ((n : ℝ) * ‖c‖))) ≤
            ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V := by
          calc
            Real.exp (-(γ * ((n : ℝ) * ‖c‖))) =
                ∫ _ω, Real.exp (-(γ * ((n : ℝ) * ‖c‖))) ∂trajMeasure P x V := by simp
            _ ≤ ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V :=
              integral_mono (integrable_const _) hint_exp fun ω ↦
                Real.exp_le_exp.mpr (neg_le_of_abs_le (by
                  rw [abs_mul, abs_of_pos hγ]
                  exact mul_le_mul_of_nonneg_left (hYn_bd ω) hγ.le))
        exact lt_of_lt_of_le (Real.exp_pos _) hlow
      have hlog_le := Real.log_le_log hZ_pos hZ_le
      rw [Real.log_exp] at hlog_le
      have hγ_ne : γ ≠ 0 := hγ.ne'
      have hs_ne : discountPartialSum φ k n ≠ 0 := hsum_pos.ne'
      calc
        (γ * discountPartialSum φ k n)⁻¹ * Real.log (∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V)
          ≤ (γ * discountPartialSum φ k n)⁻¹ * (γ * discountPartialSum φ k n * ‖c‖) :=
            mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr (mul_pos hγ hsum_pos).le)
        _ = ‖c‖ := by field_simp
    have h_lower : IsBoundedUnder (· ≥ ·) atTop
        (fun n : ℕ ↦ (γ * discountPartialSum φ k n)⁻¹ *
          Real.log (∫ ω, Real.exp (γ * ∑ j ∈ Finset.range n, φ (k + j) * c (ω j))
            ∂trajMeasure P x V)) :=
      ⟨-‖c‖, eventually_atTop.mpr ⟨1, fun n hn ↦
        (abs_le.mp (abs_normalized_avgDiscountedReward_le hφ c k x V n)).1.trans
          (by
            have hsum_pos := hφ.partialSum_pos k hn
            let Yn : (ℕ → E × U) → ℝ := fun ω ↦ ∑ j ∈ Finset.range n, φ (k + j) * c (ω j)
            have hYn_meas : Measurable Yn :=
              Finset.measurable_sum (Finset.range n) fun j _ ↦
                (c.continuous.measurable.comp (measurable_pi_apply j)).const_mul _
            have hj := jensen_log_integral_exp_ge (trajMeasure P x V)
              (hYn_meas.const_mul γ) (B := γ * ((n : ℝ) * ‖c‖))
              (fun ω ↦ by
                rw [abs_mul, abs_of_pos hγ]
                refine mul_le_mul_of_nonneg_left ?_ hγ.le
                calc
                  |Yn ω| ≤ ∑ j ∈ Finset.range n, |φ (k + j) * c (ω j)| :=
                      Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ _j ∈ Finset.range n, ‖c‖ := Finset.sum_le_sum fun j _ ↦ by
                      rw [abs_mul, abs_of_nonneg (hφ.nonneg (k + j))]
                      exact (mul_le_mul (hφ.le_one (k + j)) (c.norm_coe_le_norm _)
                        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
                  _ = (n : ℝ) * ‖c‖ := by simp)
            rw [integral_const_mul] at hj
            have hmul := mul_le_mul_of_nonneg_left hj
              (inv_nonneg.mpr (mul_pos hγ hsum_pos).le)
            have hγ_ne : γ ≠ 0 := hγ.ne'
            have hs_ne : discountPartialSum φ k n ≠ 0 := hsum_pos.ne'
            have heq : (γ * discountPartialSum φ k n)⁻¹ * (γ * ∫ ω, Yn ω ∂trajMeasure P x V) =
                (discountPartialSum φ k n)⁻¹ * ∫ ω, Yn ω ∂trajMeasure P x V := by
              field_simp
            rwa [heq] at hmul)⟩⟩
    exact liminf_le_of_frequently_le h_upper.frequently h_lower
  refine ⟨?_, ?_⟩
  · exact ciSup_le fun V ↦ (iiwi hφ c hγ k x V).1.trans (le_ciSup hbdd_avg V)
  · exact ciSup_le fun V ↦ (iiwi hφ c hγ k x V).2.trans (le_ciSup hbdd_pos V)

end ValueSandwich

end Papers.arxiv_2306_14224
