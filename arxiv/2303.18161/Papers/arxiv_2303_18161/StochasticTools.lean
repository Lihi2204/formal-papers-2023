module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicole Bäuerle, Tamara Göll, "Nash
   equilibria for relative investors with (non)linear price impact", arXiv:2303.18161v2,
   https://arxiv.org/abs/2303.18161, DOI: https://doi.org/10.1007/s11579-024-00356-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_18161.Defs

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Uniqueness
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.MeanInequalities
import TauCeti.Probability.Process.StochasticInterval

/-!
# Stochastic Calculus, Doléans–Dade Rigidity, and Girsanov Admissibility Tools

Develops measure-equivalence invariance of `LocallyBrownianIntegrable`, Doléans–Dade stochastic
exponential rigidity, constant-drift Girsanov transformations of `localItoIntegral`, closure and
Novikov properties of `IsExpQuadVarAdmissible`, and wealth-process measurability helpers.

## Main declarations

* `Papers.«arxiv-2303.18161».locallyBrownianIntegrable_iff_of_absolutelyContinuous`
* `Papers.«arxiv-2303.18161».stochasticExp_eq_one_ae_zero`
* `Papers.«arxiv-2303.18161».stochasticExp_const_mul_eq_one_ae_zero`
* `Papers.«arxiv-2303.18161».girsanov_const_localItoIntegral_eq`
* `Papers.«arxiv-2303.18161».IsExpQuadVarAdmissible.const_mul`
* `Papers.«arxiv-2303.18161».IsExpQuadVarAdmissible.add`
* `Papers.«arxiv-2303.18161».IsExpQuadVarAdmissible.sub`
* `Papers.«arxiv-2303.18161».IsAdmissibleStrategy.isExpQuadVarAdmissible_of_bounded`
* `Papers.«arxiv-2303.18161».IsGlobalBoundedStrategy.isExpQuadVarAdmissible`
* `Papers.«arxiv-2303.18161».IsExpQuadVarAdmissible.integral_stochasticExp_eq_one_girsanov_const`
* `Papers.«arxiv-2303.18161».IsExpQuadVarAdmissible.brownianIntegrable_ite_Ioc_girsanov_const`
* `Papers.«arxiv-2303.18161».aestronglyMeasurable_caraWealth`
* `Papers.«arxiv-2303.18161».aestronglyMeasurable_nonlinearCaraWealth`
* `Papers.«arxiv-2303.18161».aestronglyMeasurable_crraWealth`

## Source correspondence

* Supporting infrastructure for `revision.tex`
  (`arXiv:2303.18161v2`), Sections 3–5 (`\label{lemma:loesung_hilfsproblem}`,
  `\label{prop:sublinear}`, `\label{thm:price impact power constant}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_18161

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped ENNReal NNReal Topology


/-! ### 3. Measure Equivalence, Stochastic-Exponential Rigidity, and Girsanov Drift Integrals -/

section GirsanovLocalIntegralTools

private lemma eq_on_Iic_of_rat_min_continuous {T : ℝ≥0} {f g : ℝ≥0 → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hq : ∀ q : ℚ, f (min (Real.toNNReal q) T) = g (min (Real.toNNReal q) T)) :
    ∀ t ≤ T, f t = g t := by
  intro t ht
  by_cases ht0 : t = 0
  · subst ht0; simpa using hq 0
  have hseq : ∀ n : ℕ, ∃ q : ℚ, (t : ℝ) - 1 / ((n : ℝ) + 1) < (q : ℝ) ∧ (q : ℝ) < (t : ℝ) :=
    fun n ↦ exists_rat_btwn (sub_lt_self (t : ℝ) (by positivity))
  choose q hq_lo hq_hi using hseq
  have ht_sub : Tendsto (fun n : ℕ ↦ (t : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (t : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hcoe : Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 (t : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le ht_sub tendsto_const_nhds
      (fun n ↦ (hq_lo n).le) (fun n ↦ (hq_hi n).le)
  have hnn : Tendsto (fun n ↦ Real.toNNReal (q n)) atTop (𝓝 t) := by
    simpa only [Function.comp_def, Real.toNNReal_coe] using
      (continuous_real_toNNReal.tendsto (t : ℝ)).comp hcoe
  have ht_lim : Tendsto (fun n ↦ min (Real.toNNReal (q n)) T) atTop (𝓝 t) := by
    simpa [min_eq_left ht] using hnn.min (tendsto_const_nhds (x := T))
  exact tendsto_nhds_unique ((hf.tendsto t).comp ht_lim)
    (((hg.tendsto t).comp ht_lim).congr fun n ↦ (hq (q n)).symm)

/-- Mutual absolute continuity preserves `LocallyBrownianIntegrable`. -/
theorem locallyBrownianIntegrable_iff_of_absolutelyContinuous {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P Q : Measure Ω} (hPQ : P ≪ Q) (hQP : Q ≪ P)
    {H : ℝ≥0 → Ω → ℝ} :
    LocallyBrownianIntegrable ℱ P H ↔ LocallyBrownianIntegrable ℱ Q H :=
  ⟨fun h ↦ ⟨h.isStronglyPredictable, hQP.ae_le h.ae_memLp⟩,
    fun h ↦ ⟨h.isStronglyPredictable, hPQ.ae_le h.ae_memLp⟩⟩

/-- **Doléans–Dade rigidity**: if `hW.stochasticExp H T =ᵐ[P] 1` for
`H ∈ LocallyBrownianIntegrable ℱ P`, then `H · ω = 0` `nnvolume`-a.e. on `Ioc 0 T` for `P`-a.e.
`ω`. -/
theorem stochasticExp_eq_one_ae_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : LocallyBrownianIntegrable ℱ P H) {T : ℝ≥0}
    (hZ1 : hW.stochasticExp H T =ᵐ[P] 1) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂(nnvolume.restrict (Ioc 0 T)), H s ω = 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hint1 : ∫ ω, hW.stochasticExp H T ω ∂P = 1 := by
    rw [integral_congr_ae hZ1]
    simp [probReal_univ]
  have hmart : Martingale (fun t ↦ hW.stochasticExp H (min t T)) ℱ P :=
    (hW.martingale_stochasticExp_min_iff_integral_eq_one hc hH T).mpr hint1
  have hqt (q : ℚ) : ∀ᵐ ω ∂P, hW.stochasticExp H (min (Real.toNNReal q) T) ω = 1 := by
    let u := min (Real.toNNReal q) T
    have hce : P[hW.stochasticExp H T | ℱ u] =ᵐ[P] hW.stochasticExp H u := by
      have hm := hmart.condExp_ae_eq (min_le_right (Real.toNNReal q) T)
      simpa only [u, min_self, min_eq_left (min_le_right _ _)] using hm
    have h1 : P[(1 : Ω → ℝ) | ℱ u] =ᵐ[P] (1 : Ω → ℝ) :=
      .of_eq (condExp_const (ℱ.le u) (1 : ℝ))
    have hce_congr : P[hW.stochasticExp H T | ℱ u] =ᵐ[P] P[(1 : Ω → ℝ) | ℱ u] :=
      condExp_congr_ae hZ1
    filter_upwards [hce, hce_congr, h1] with ω h1w h2w h3w
    exact h1w.symm.trans (h2w.trans h3w)
  have hZ_all : ∀ᵐ ω ∂P, ∀ t ≤ T, hW.stochasticExp H t ω = 1 := by
    filter_upwards [hW.ae_continuous_stochasticExp hc hH, ae_all_iff.mpr hqt] with ω hcont hq
    exact eq_on_Iic_of_rat_min_continuous hcont continuous_const hq
  let HT : ℝ≥0 → Ω → ℝ := fun t ω ↦ if t ≤ T then H t ω else 0
  have hHT : LocallyBrownianIntegrable ℱ P HT := hH.ite_le_const T
  have hloc : Locally (fun Y ↦ Martingale Y ℱ P) ℱ (hW.localItoIntegral HT) P :=
    hW.locally_martingale_localItoIntegral hc hHT
  have hstop_HT : hW.localItoIntegral HT ≡ᵐ[P] fun t ω ↦ hW.localItoIntegral H (min t T) ω := by
    refine (hW.localItoIntegral_congr_indist hc hHT
      (hH.isStronglyPredictable.ite_le (isStoppingTime_const ℱ T))
      fun S ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
        simp only [HT, WithTop.coe_le_coe]).trans ?_
    refine (hW.localItoIntegral_ite_le_indist hc hH (isStoppingTime_const ℱ T)).trans ?_
    refine .of_forall fun ω t ↦ ?_
    dsimp only
    by_cases htT : t ≤ T
    · rw [stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ℝ≥0))
        (WithTop.coe_le_coe.mpr htT), min_eq_left htT]
    · have hTt : T ≤ t := (lt_of_not_ge htT).le
      rw [stoppedProcess_eq_of_ge (τ := fun _ ↦ (T : WithTop ℝ≥0))
        (WithTop.coe_le_coe.mpr hTt), min_eq_right hTt]
      rfl
  have hHT_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, hW.localItoIntegral HT t ω = (1 / 2) * itoQuadVar HT t ω := by
    filter_upwards [hZ_all, hstop_HT, hH.ae_integrableOn_sq] with ω hZω hsω hsqω t
    have hZmin : hW.stochasticExp H (min t T) ω = 1 := hZω (min t T) (min_le_right t T)
    rw [hW.stochasticExp_apply] at hZmin
    have hlog := congrArg Real.log hZmin
    rw [Real.log_exp, Real.log_one, sub_eq_zero] at hlog
    have hqv : itoQuadVar HT t ω = itoQuadVar H (min t T) ω := by
      simp only [itoQuadVar_apply, HT]
      rcases le_total t T with htT | hTt
      · rw [min_eq_left htT]
        exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp [hs.2.trans htT]
      · rw [min_eq_right hTt]
        rw [← Ioc_union_Ioc_eq_Ioc zero_le hTt, setIntegral_union
          (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          ((hsqω T).congr_fun (fun s hs ↦ by simp [hs.2]) measurableSet_Ioc)
          ((integrableOn_zero (μ := nnvolume)).congr_fun
            (fun s hs ↦ by simp [hs.1.not_ge]) measurableSet_Ioc)]
        have h1 : ∫ s in Ioc 0 T, (if s ≤ T then H s ω else 0) ^ 2 ∂nnvolume =
            ∫ s in Ioc 0 T, (H s ω) ^ 2 ∂nnvolume :=
          setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp [hs.2]
        have h2 : ∫ s in Ioc T t, (if s ≤ T then H s ω else 0) ^ 2 ∂nnvolume = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by simp [hs.1.not_ge]
        rw [h1, h2, add_zero]
    rw [hsω t, hlog, hqv]
  have hHT_zero : hW.localItoIntegral HT ≡ᵐ[P] 0 := by
    refine indist_zero_of_locally_martingale_of_locallyBoundedVariationOn hloc
      (hW.localItoIntegral_zero_time_ae_eq hc hHT) ?_
    filter_upwards [hW.ae_continuous_localItoIntegral hc hHT, hHT_eq,
      ae_monotone_itoQuadVar hHT] with ω hcont hIeq hmono
    refine ⟨hcont, ?_⟩
    have hmonoI : Monotone (fun t ↦ hW.localItoIntegral HT t ω) := fun u v huv ↦ by
      dsimp only
      rw [hIeq u, hIeq v]
      exact mul_le_mul_of_nonneg_left (hmono huv) (by norm_num)
    exact (hmonoI.monotoneOn _).locallyBoundedVariationOn
  filter_upwards [hHT_zero, hHT_eq, hH.ae_integrableOn_sq] with ω hz hIeq hsqω
  have hqv_zero : itoQuadVar H T ω = 0 := by
    have h1 := (hz T).symm.trans (hIeq T)
    have hqvT : itoQuadVar HT T ω = itoQuadVar H T ω := by
      simp only [itoQuadVar_apply, HT]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp [hs.2]
    rw [hqvT] at h1
    change (0 : ℝ) = (1 / 2) * itoQuadVar H T ω at h1
    linarith
  rw [itoQuadVar_apply] at hqv_zero
  have hsq_zero : (fun s ↦ (H s ω) ^ 2) =ᵐ[nnvolume.restrict (Ioc 0 T)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) (hsqω T)).mp hqv_zero
  exact hsq_zero.mono fun s hs ↦ sq_eq_zero_iff.mp hs

/-- Constant-multiple Doléans–Dade rigidity: if `c ≠ 0` and
`hW.stochasticExp (fun t ω ↦ c * H t ω) T =ᵐ[P] 1`, then `H · ω = 0` a.e. on `Ioc 0 T`. -/
theorem stochasticExp_const_mul_eq_one_ae_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : LocallyBrownianIntegrable ℱ P H) {c : ℝ} (hc0 : c ≠ 0) {T : ℝ≥0}
    (hZ1 : hW.stochasticExp (fun t ω ↦ c * H t ω) T =ᵐ[P] 1) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂(nnvolume.restrict (Ioc 0 T)), H s ω = 0 := by
  refine (stochasticExp_eq_one_ae_zero hW hc (hH.const_mul c) hZ1).mono fun ω hω ↦ ?_
  exact hω.mono fun s hs ↦ (mul_eq_zero.mp hs).resolve_left hc0

private lemma simpleGains_girsanovDrift_const_eq {Ω : Type*} {W : ℝ≥0 → Ω → ℝ}
    (c : ℝ) {T : ℝ≥0} {n : ℕ} {τ : ℕ → ℝ≥0} {a : ℕ → Ω → ℝ}
    (hτ0 : τ 0 = 0) (hτ_mono : MonotoneOn τ (Set.Iic n))
    {t : ℝ≥0} (ht : t ≤ T) (ω : Ω) :
    simpleGains τ n a (girsanovDrift W (fun _ _ ↦ c) T) t ω =
      simpleGains τ n a W t ω -
        c * ∫ s in Ioc 0 t, simpleHolding τ n a s ω ∂nnvolume := by
  have hWQ (u : ℝ≥0) (hu : u ≤ T) :
      girsanovDrift W (fun _ _ ↦ c) T u ω = W u ω - c * (u : ℝ) := by
    rw [girsanovDrift_apply, min_eq_left hu, setIntegral_const, smul_eq_mul, Measure.real_def,
      nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, mul_comm]
  rw [simpleGains_def, simpleGains_def]
  have hdiff :
      ∑ j ∈ range n, a j ω * (girsanovDrift W (fun _ _ ↦ c) T (min (τ (j + 1)) t) ω -
          girsanovDrift W (fun _ _ ↦ c) T (min (τ j) t) ω) =
        ∑ j ∈ range n, (a j ω * (W (min (τ (j + 1)) t) ω - W (min (τ j) t) ω) -
          c * (a j ω * ((min (τ (j + 1)) t : ℝ) - (min (τ j) t : ℝ)))) := by
    refine sum_congr rfl fun j _ ↦ ?_
    rw [hWQ _ ((min_le_right _ _).trans ht), hWQ _ ((min_le_right _ _).trans ht)]
    simp only [NNReal.coe_min]
    ring
  rw [hdiff, sum_sub_distrib, ← mul_sum]
  congr 1
  have hterm (j : ℕ) (hj : j ∈ range n) :
      a j ω * ((min (τ (j + 1)) t : ℝ) - (min (τ j) t : ℝ)) =
        ∫ s in Ioc 0 t, (Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ a j ω) s ∂nnvolume := by
    have hj' := mem_range.mp hj
    have h0j : 0 ≤ τ j := hτ0 ▸ hτ_mono (mem_Iic.mpr (Nat.zero_le n)) (mem_Iic.mpr hj'.le)
      (Nat.zero_le j)
    have hjj1 : τ j ≤ τ (j + 1) := hτ_mono (mem_Iic.mpr hj'.le) (mem_Iic.mpr hj') (Nat.le_succ j)
    have hinter : Ioc 0 t ∩ Ioc (τ j) (τ (j + 1)) = Ioc (min (τ j) t) (min (τ (j + 1)) t) := by
      ext s
      simp only [mem_inter_iff, Set.mem_Ioc]
      constructor
      · rintro ⟨⟨_, hst⟩, ⟨hjs, hsj1⟩⟩
        exact ⟨hjs.trans_le' (min_le_left _ _), le_min hsj1 hst⟩
      · rintro ⟨h1, h2⟩
        rcases le_total (τ j) t with hjt | htj
        · rw [min_eq_left hjt] at h1
          exact ⟨⟨h0j.trans_lt h1, h2.trans (min_le_right _ _)⟩,
            ⟨h1, h2.trans (min_le_left _ _)⟩⟩
        · rw [min_eq_right htj] at h1
          exact absurd (h1.trans_le (h2.trans (min_le_right _ _))) (lt_irrefl _)
    symm
    rw [← integral_indicator measurableSet_Ioc,
      show (Ioc (0 : ℝ≥0) t).indicator ((Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ a j ω)) =
        (Ioc (min (τ j) t) (min (τ (j + 1)) t)).indicator (fun _ ↦ a j ω) by
        ext s; rw [indicator_indicator, hinter],
      integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, Measure.real_def,
      nnvolume_Ioc]
    have hmin_le : min (τ j) t ≤ min (τ (j + 1)) t := min_le_min_right t hjj1
    rw [ENNReal.coe_toReal, NNReal.coe_sub hmin_le, NNReal.coe_min, NNReal.coe_min, mul_comm]
  rw [sum_congr rfl hterm, ← integral_finsetSum]
  · simp_rw [simpleHolding_def]
  · intro j _
    exact (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)).indicator
      measurableSet_Ioc

private lemma girsanov_const_itoIntegral_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (c : ℝ) (T : ℝ≥0)
    (hWQ : IsFilteredPreBrownianReal ℱ (girsanovDrift W (fun _ _ ↦ c) T)
      (girsanovMeasure P (hW.stochasticExp (fun _ _ ↦ c)) T))
    (hcQ : ∀ᵐ ω ∂(girsanovMeasure P (hW.stochasticExp (fun _ _ ↦ c)) T),
      Continuous (fun t ↦ girsanovDrift W (fun _ _ ↦ c) T t ω))
    (hPQ : P ≪ girsanovMeasure P (hW.stochasticExp (fun _ _ ↦ c)) T)
    {G : ℝ≥0 → Ω → ℝ} (hG_pred : IsStronglyPredictable ℱ G) {K : ℝ} (hK0 : 0 ≤ K)
    (hGb : ∀ s ω, |G s ω| ≤ K) {t : ℝ≥0} (ht : t ≤ T) :
    hWQ.itoIntegral G t =ᵐ[P]
      fun ω ↦ hW.itoIntegral G t ω - c * ∫ s in Ioc 0 t, G s ω ∂nnvolume := by
  let Q := girsanovMeasure P (hW.stochasticExp (fun _ _ ↦ c)) T
  let WQ := girsanovDrift W (fun _ _ ↦ c) T
  have hQ_prob : IsProbabilityMeasure Q := (hWQ.hasLaw_eval 0).isProbabilityMeasure
  let μ : Measure Ω := P + Q
  have hμ_fin : IsFiniteMeasure μ := inferInstance
  have hG_P : BrownianIntegrable ℱ P G := ⟨hG_pred, fun _ ↦
    MemLp.of_bound (hG_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable K
      (.of_forall fun p ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hGb p.1 p.2)⟩
  have hG_Q : BrownianIntegrable ℱ Q G := ⟨hG_pred, fun _ ↦
    MemLp.of_bound (hG_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable K
      (.of_forall fun p ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hGb p.1 p.2)⟩
  obtain ⟨n, τ, a, hτ0, hτ_mono, ha_sm, ha_bdd, herr⟩ :=
    exists_seq_simpleHolding_bdd_tendsto_eLpNorm (P := μ) hG_pred hK0 hGb
  have hP_le : (timeMeasure t).prod P ≤ (timeMeasure t).prod μ :=
    Measure.prod_mono le_rfl (Measure.le_add_right le_rfl)
  have hQ_le : (timeMeasure t).prod Q ≤ (timeMeasure t).prod μ :=
    Measure.prod_mono le_rfl (Measure.le_add_left le_rfl)
  have herr_P : Tendsto (fun m ↦ eLpNorm (fun p : ℝ≥0 × Ω ↦
      simpleHolding (τ m) (n m) (a m) p.1 p.2 - G p.1 p.2) 2 ((timeMeasure t).prod P))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (herr t) (fun _ ↦ bot_le)
      fun m ↦ eLpNorm_mono_measure _ hP_le
  have herr_Q : Tendsto (fun m ↦ eLpNorm (fun p : ℝ≥0 × Ω ↦
      simpleHolding (τ m) (n m) (a m) p.1 p.2 - G p.1 p.2) 2 ((timeMeasure t).prod Q))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (herr t) (fun _ ↦ bot_le)
      fun m ↦ eLpNorm_mono_measure _ hQ_le
  have ha_lp_P (m j : ℕ) (hj : j < n m) : MemLp (a m j) 2 P :=
    MemLp.of_bound ((ha_sm m j hj).mono (ℱ.le _)).aestronglyMeasurable K
      (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using ha_bdd m j hj ω)
  have ha_lp_Q (m j : ℕ) (hj : j < n m) : MemLp (a m j) 2 Q :=
    MemLp.of_bound ((ha_sm m j hj).mono (ℱ.le _)).aestronglyMeasurable K
      (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using ha_bdd m j hj ω)
  have hL2_P := (hW.isBrownianItoIntegral_itoIntegral hc hG_P).tendsto_simpleGains t
    n τ a hτ_mono ha_sm ha_lp_P herr_P
  have hL2_Q := (hWQ.isBrownianItoIntegral_itoIntegral hcQ hG_Q).tendsto_simpleGains t
    n τ a hτ_mono ha_sm ha_lp_Q herr_Q
  have hM_P : TendstoInMeasure P (fun m ↦ simpleGains (τ m) (n m) (a m) W t) atTop
      (hW.itoIntegral G t) :=
    tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2) hL2_P
  have hM_Q : TendstoInMeasure Q (fun m ↦ simpleGains (τ m) (n m) (a m) WQ t) atTop
      (hWQ.itoIntegral G t) :=
    tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2) hL2_Q
  have hM_prod : TendstoInMeasure ((timeMeasure t).prod P)
      (fun m (p : ℝ≥0 × Ω) ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2) atTop
      (fun p : ℝ≥0 × Ω ↦ G p.1 p.2) :=
    tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2) herr_P
  obtain ⟨φ₁, hφ₁, hP_ae⟩ := hM_P.exists_seq_tendsto_ae
  obtain ⟨φ₂, hφ₂, hQ_ae⟩ := (hM_Q.comp hφ₁.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨φ₃, hφ₃, hProd_ae⟩ :=
    ((hM_prod.comp hφ₁.tendsto_atTop).comp hφ₂.tendsto_atTop).exists_seq_tendsto_ae
  let ψ : ℕ → ℕ := φ₁ ∘ φ₂ ∘ φ₃
  have hP_ae' : ∀ᵐ ω ∂P, Tendsto (fun m ↦ simpleGains (τ (ψ m)) (n (ψ m)) (a (ψ m)) W t ω)
      atTop (𝓝 (hW.itoIntegral G t ω)) :=
    hP_ae.mono fun _ hω ↦ hω.comp (hφ₂.comp hφ₃).tendsto_atTop
  have hQ_ae' : ∀ᵐ ω ∂P, Tendsto (fun m ↦ simpleGains (τ (ψ m)) (n (ψ m)) (a (ψ m)) WQ t ω)
      atTop (𝓝 (hWQ.itoIntegral G t ω)) := by
    have hQ_P : ∀ᵐ ω ∂P, Tendsto (fun m ↦ simpleGains (τ (φ₁ (φ₂ m))) (n (φ₁ (φ₂ m)))
        (a (φ₁ (φ₂ m))) WQ t ω) atTop (𝓝 (hWQ.itoIntegral G t ω)) := hPQ.ae_le hQ_ae
    exact hQ_P.mono fun _ hω ↦ hω.comp hφ₃.tendsto_atTop
  have hFub_ae : ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure t),
      Tendsto (fun m ↦ simpleHolding (τ (ψ m)) (n (ψ m)) (a (ψ m)) s ω) atTop (𝓝 (G s ω)) := by
    have hprod' : ∀ᵐ p : Ω × ℝ≥0 ∂(P.prod (timeMeasure t)),
        Tendsto (fun m ↦ simpleHolding (τ (ψ m)) (n (ψ m)) (a (ψ m)) p.2 p.1)
          atTop (𝓝 (G p.2 p.1)) :=
      (Measure.measurePreserving_swap (μ := P) (ν := timeMeasure t)).quasiMeasurePreserving.ae
        hProd_ae
    exact Measure.ae_ae_of_ae_prod hprod'
  filter_upwards [hP_ae', hQ_ae', hFub_ae] with ω hPω hQω hSω
  have hI_tend : Tendsto (fun m ↦ ∫ s in Ioc 0 t,
      simpleHolding (τ (ψ m)) (n (ψ m)) (a (ψ m)) s ω ∂nnvolume) atTop
      (𝓝 (∫ s in Ioc 0 t, G s ω ∂nnvolume)) := by
    have ha_meas (m : ℕ) : AEStronglyMeasurable (fun s ↦
        simpleHolding (τ (ψ m)) (n (ψ m)) (a (ψ m)) s ω) (nnvolume.restrict (Ioc 0 t)) := by
      simp_rw [simpleHolding_def]
      exact Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
        (aestronglyMeasurable_const).indicator measurableSet_Ioc
    have hbound (m : ℕ) : ∀ᵐ s ∂(nnvolume.restrict (Ioc 0 t)),
        ‖simpleHolding (τ (ψ m)) (n (ψ m)) (a (ψ m)) s ω‖ ≤ K := .of_forall fun s ↦ by
      rw [Real.norm_eq_abs]
      by_cases hex : ∃ j ∈ range (n (ψ m)), s ∈ Ioc (τ (ψ m) j) (τ (ψ m) (j + 1))
      · obtain ⟨j, hj, hsj⟩ := hex
        rw [simpleHolding_of_mem_Ioc (hτ_mono (ψ m)) (mem_range.mp hj) hsj ω]
        exact ha_bdd (ψ m) j (mem_range.mp hj) ω
      · simp only [simpleHolding_def]
        rw [sum_eq_zero fun j hj ↦ indicator_of_notMem (fun hsj ↦ hex ⟨j, hj, hsj⟩) _, abs_zero]
        exact hK0
    rw [timeMeasure_def, ← nnvolume_def] at hSω
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ K) ha_meas
      (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)) hbound hSω
  have hcomb : Tendsto (fun m ↦ simpleGains (τ (ψ m)) (n (ψ m)) (a (ψ m)) WQ t ω) atTop
      (𝓝 (hW.itoIntegral G t ω - c * ∫ s in Ioc 0 t, G s ω ∂nnvolume)) := by
    refine (hPω.sub (tendsto_const_nhds.mul hI_tend)).congr fun m ↦ ?_
    exact (simpleGains_girsanovDrift_const_eq c (hτ0 (ψ m)) (hτ_mono (ψ m)) ht ω).symm
  exact tendsto_nhds_unique hQω hcomb

/-- **Constant-drift Girsanov change of variable for `localItoIntegral`**: for `c : ℝ` and
horizon `T : ℝ≥0`, let `Q = girsanovMeasure P (hW.stochasticExp (fun _ _ ↦ c)) T` and
`WQ = girsanovDrift W (fun _ _ ↦ c) T`. For any `H ∈ LocallyBrownianIntegrable ℱ P`,
`P`-almost surely simultaneously for all `t ≤ T`,
`hWQ.localItoIntegral H t ω = hW.localItoIntegral H t ω - c * ∫ s in Ioc 0 t, H s ω ∂nnvolume`. -/
theorem girsanov_const_localItoIntegral_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (c : ℝ) (T : ℝ≥0)
    (hWQ : IsFilteredPreBrownianReal ℱ (girsanovDrift W (fun _ _ ↦ c) T)
      (girsanovMeasure P (hW.stochasticExp (fun _ _ ↦ c)) T))
    (hH : LocallyBrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, hWQ.localItoIntegral H t ω =
      hW.localItoIntegral H t ω - c * ∫ s in Ioc 0 t, H s ω ∂nnvolume := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let cProc : ℝ≥0 → Ω → ℝ := fun _ _ ↦ c
  have hc_loc : LocallyBrownianIntegrable ℱ P cProc :=
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
  obtain ⟨hQ_prob, hQP, hPQ, _, hBQ⟩ :=
    hW.isFilteredPreBrownianReal_girsanovDrift_of_bdd_on_Ioc hc hc_loc (T := T) (K := |c|)
      fun _ _ _ ↦ le_rfl
  let Q := girsanovMeasure P (hW.stochasticExp cProc) T
  let WQ := girsanovDrift W cProc T
  have hcQ : ∀ᵐ ω ∂Q, Continuous (fun t ↦ WQ t ω) := hBQ.cont
  have hH_Q : LocallyBrownianIntegrable ℱ Q H :=
    (locallyBrownianIntegrable_iff_of_absolutelyContinuous hPQ hQP).mp hH
  obtain ⟨σ, hσ_loc, _, _, hσ_qv⟩ := exists_isLocalizingSequence_itoQuadVar_le hH
  let Hn (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ := if (t : WithTop ℝ≥0) ≤ σ n ω then H t ω else 0
  have hHn_P (n : ℕ) : LocallyBrownianIntegrable ℱ P (Hn n) :=
    hH.ite_le (hσ_loc.isStoppingTime n)
  have hHn_Q (n : ℕ) : LocallyBrownianIntegrable ℱ Q (Hn n) :=
    hH_Q.ite_le (hσ_loc.isStoppingTime n)
  have hstage (n : ℕ) {t : ℝ≥0} (ht : t ≤ T) :
      hWQ.localItoIntegral (Hn n) t =ᵐ[P]
        fun ω ↦ hW.localItoIntegral (Hn n) t ω - c * ∫ s in Ioc 0 t, Hn n s ω ∂nnvolume := by
    let G := Hn n
    have hqv_P : ∀ u, ∀ᵐ ω ∂P, itoQuadVar G u ω ≤ (n + 1 : ℝ) := fun u ↦
      (hσ_qv n).mono fun ω hω ↦ hω u
    have hqv_Q : ∀ u, ∀ᵐ ω ∂Q, itoQuadVar G u ω ≤ (n + 1 : ℝ) := fun u ↦
      hQP.ae_le (hqv_P u)
    obtain ⟨hG_bi_P, hGc_pred, hGc_bi_P, hGc_abs, hGc_conv_P⟩ :=
      brownianIntegrable_and_clamp_tendsto_of_itoQuadVar_le (hHn_P n) hqv_P
    obtain ⟨hG_bi_Q, _, hGc_bi_Q, _, hGc_conv_Q⟩ :=
      brownianIntegrable_and_clamp_tendsto_of_itoQuadVar_le (hHn_Q n) hqv_Q
    let Gc : ℕ → ℝ≥0 → Ω → ℝ := fun k s ω ↦ max (-(k : ℝ)) (min (k : ℝ) (G s ω))
    have hL2_P : Tendsto (fun k ↦ eLpNorm (hW.itoIntegral (Gc k) t - hW.itoIntegral G t) 2 P)
        atTop (𝓝 0) :=
      (hGc_conv_P t).congr fun k ↦ by
        change eLpNorm (Function.uncurry (Gc k - G)) 2 ((timeMeasure t).prod P) = _
        rw [← hW.eLpNorm_itoIntegral_eq hc ((hGc_bi_P k).sub hG_bi_P) t]
        exact eLpNorm_congr_ae ((hW.itoIntegral_sub_indist hc (hGc_bi_P k) hG_bi_P).ae_eq_eval t)
    have hL2_Q : Tendsto (fun k ↦ eLpNorm (hWQ.itoIntegral (Gc k) t - hWQ.itoIntegral G t) 2 Q)
        atTop (𝓝 0) :=
      (hGc_conv_Q t).congr fun k ↦ by
        change eLpNorm (Function.uncurry (Gc k - G)) 2 ((timeMeasure t).prod Q) = _
        rw [← hWQ.eLpNorm_itoIntegral_eq hcQ ((hGc_bi_Q k).sub hG_bi_Q) t]
        exact eLpNorm_congr_ae ((hWQ.itoIntegral_sub_indist hcQ (hGc_bi_Q k) hG_bi_Q).ae_eq_eval t)
    obtain ⟨φ₁, hφ₁, hP_ae⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2) hL2_P).exists_seq_tendsto_ae
    obtain ⟨φ₂, hφ₂, hQ_ae⟩ :=
      ((tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2) hL2_Q).comp
        hφ₁.tendsto_atTop).exists_seq_tendsto_ae
    let ψ : ℕ → ℕ := φ₁ ∘ φ₂
    have hP_ae' : ∀ᵐ ω ∂P, Tendsto (fun m ↦ hW.itoIntegral (Gc (ψ m)) t ω)
        atTop (𝓝 (hW.itoIntegral G t ω)) :=
      hP_ae.mono fun _ hω ↦ hω.comp hφ₂.tendsto_atTop
    have hQ_ae' : ∀ᵐ ω ∂P, Tendsto (fun m ↦ hWQ.itoIntegral (Gc (ψ m)) t ω)
        atTop (𝓝 (hWQ.itoIntegral G t ω)) :=
      hPQ.ae_le hQ_ae
    have hbdd_ae : ∀ᵐ ω ∂P, ∀ m : ℕ, hWQ.itoIntegral (Gc (ψ m)) t ω =
        hW.itoIntegral (Gc (ψ m)) t ω - c * ∫ s in Ioc 0 t, Gc (ψ m) s ω ∂nnvolume :=
      ae_all_iff.mpr fun m ↦ girsanov_const_itoIntegral_bdd hW hc c T hWQ hcQ hPQ
        (hGc_pred (ψ m)) (Nat.cast_nonneg (ψ m)) (fun s ω ↦ (hGc_abs (ψ m) s ω).1) ht
    filter_upwards [(hW.localItoIntegral_eq_itoIntegral_indist hc hG_bi_P).ae_eq_eval t,
      hPQ.ae_le ((hWQ.localItoIntegral_eq_itoIntegral_indist hcQ hG_bi_Q).ae_eq_eval t),
      hP_ae', hQ_ae', hbdd_ae, (hHn_P n).ae_integrableOn] with ω hlocP hlocQ hPω hQω hbm hGint
    have hI_tend : Tendsto (fun m ↦ ∫ s in Ioc 0 t, Gc (ψ m) s ω ∂nnvolume) atTop
        (𝓝 (∫ s in Ioc 0 t, G s ω ∂nnvolume)) := by
      refine tendsto_integral_of_dominated_convergence (fun s ↦ |G s ω|) ?_
        (hGint t).norm ?_ (.of_forall fun s ↦ ?_)
      · intro m
        exact ((((hGc_pred (ψ m)).mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      · intro m
        exact .of_forall fun s ↦ by
          rw [Real.norm_eq_abs]; exact (hGc_abs (ψ m) s ω).2
      · obtain ⟨N, hN⟩ := exists_nat_ge |G s ω|
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
        have hψN : N ≤ ψ m := hm.trans ((hφ₁.comp hφ₂).id_le m)
        have hle := abs_le.mp (hN.trans (Nat.cast_le.mpr hψN))
        change G s ω = Gc (ψ m) s ω
        dsimp only [Gc]
        rw [min_eq_right hle.2, max_eq_right hle.1]
    have hcomb : Tendsto (fun m ↦ hWQ.itoIntegral (Gc (ψ m)) t ω) atTop
        (𝓝 (hW.itoIntegral G t ω - c * ∫ s in Ioc 0 t, G s ω ∂nnvolume)) :=
      (hPω.sub (tendsto_const_nhds.mul hI_tend)).congr fun m ↦ (hbm m).symm
    rw [hlocQ, hlocP]
    exact tendsto_nhds_unique hQω hcomb
  have hstage_all (n : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ T, hWQ.localItoIntegral (Hn n) t ω =
      hW.localItoIntegral (Hn n) t ω - c * ∫ s in Ioc 0 t, Hn n s ω ∂nnvolume := by
    have hqt (q : ℚ) : hWQ.localItoIntegral (Hn n) (min (Real.toNNReal q) T) =ᵐ[P] fun ω ↦
        hW.localItoIntegral (Hn n) (min (Real.toNNReal q) T) ω -
          c * ∫ s in Ioc 0 (min (Real.toNNReal q) T), Hn n s ω ∂nnvolume :=
      hstage n (min_le_right _ _)
    filter_upwards [hPQ.ae_le (hWQ.ae_continuous_localItoIntegral hcQ (hHn_Q n)),
      hW.ae_continuous_localItoIntegral hc (hHn_P n), (hHn_P n).ae_integrableOn,
      ae_all_iff.mpr hqt] with ω hcontQ hcontP hGint hq
    exact eq_on_Iic_of_rat_min_continuous hcontQ
      (hcontP.sub (continuous_const.mul (continuous_integral_Ioc_of_forall_integrable hGint))) hq
  filter_upwards [hσ_loc.tendsto_top, ae_all_iff.mpr hstage_all,
    ae_all_iff.mpr fun n ↦
      hW.stoppedProcess_localItoIntegral_indist hc hH (hσ_loc.isStoppingTime n),
    ae_all_iff.mpr fun n ↦
      hPQ.ae_le (hWQ.stoppedProcess_localItoIntegral_indist hcQ hH_Q (hσ_loc.isStoppingTime n))]
    with ω htop hstg hstopP hstopQ t ht
  obtain ⟨n, hn⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top T))).exists
  have htσ : (t : WithTop ℝ≥0) ≤ σ n ω := (WithTop.coe_le_coe.mpr ht).trans hn.le
  have h1 : hWQ.localItoIntegral H t ω = hWQ.localItoIntegral (Hn n) t ω := by
    have hs := hstopQ n t
    rwa [stoppedProcess_eq_of_le htσ] at hs
  have h2 : hW.localItoIntegral H t ω = hW.localItoIntegral (Hn n) t ω := by
    have hs := hstopP n t
    rwa [stoppedProcess_eq_of_le htσ] at hs
  have h3 : ∫ s in Ioc 0 t, Hn n s ω ∂nnvolume = ∫ s in Ioc 0 t, H s ω ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      simp only [Hn]
      exact ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans htσ)
  rw [h1, hstg n t ht, ← h2, h3]

end GirsanovLocalIntegralTools

/-! ### 4. Exponential Quadratic-Variation Admissibility and Girsanov Novikov Tools -/

section ExpQuadVarAdmissibility

private lemma isStronglyPredictable_ite_Ioc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {ψ : ℝ≥0 → Ω → ℝ} (hψ : IsStronglyPredictable ℱ ψ) (T : ℝ≥0) :
    IsStronglyPredictable ℱ (fun t ω ↦ if t ∈ Set.Ioc 0 T then ψ t ω else 0) :=
  StronglyMeasurable.ite (measurableSet_Ioc.preimage ℱ.measurable_fst_predictable) hψ
    stronglyMeasurable_zero

private lemma aestronglyMeasurable_exp_itoQuadVar {Ω : Type*} [MeasurableSpace Ω]
    {M : PriceImpactMarket Ω} {π : ℝ≥0 → Ω → ℝ} (hadm : IsAdmissibleStrategy M π)
    (P : Measure Ω) (c : ℝ) :
    AEStronglyMeasurable (fun ω ↦ Real.exp (c * itoQuadVar π M.horizon ω)) P :=
  Real.continuous_exp.comp_aestronglyMeasurable
    ((((isStronglyPredictable_itoQuadVar hadm.isStronglyPredictable).stronglyAdapted
      M.horizon).mono (M.filtration.le M.horizon)).aestronglyMeasurable.const_mul c)

private lemma memLp_two_exp_itoQuadVar {Ω : Type*} [MeasurableSpace Ω]
    {M : PriceImpactMarket Ω} {π : ℝ≥0 → Ω → ℝ} (h : IsExpQuadVarAdmissible M π) (c : ℝ) :
    MemLp (fun ω ↦ Real.exp (c * itoQuadVar π M.horizon ω)) 2 M.prob := by
  refine (memLp_two_iff_integrable_sq (aestronglyMeasurable_exp_itoQuadVar h.1 M.prob c)).mpr ?_
  have harg : (fun ω ↦ (Real.exp (c * itoQuadVar π M.horizon ω)) ^ 2) =
      fun ω ↦ Real.exp (2 * c * itoQuadVar π M.horizon ω) := by
    ext ω; rw [← Real.exp_nat_mul]; congr 1; ring
  simpa only [harg] using h.2 (2 * c)

/-- `IsExpQuadVarAdmissible` is closed under scalar multiplication. -/
theorem IsExpQuadVarAdmissible.const_mul {Ω : Type*} [MeasurableSpace Ω]
    {M : PriceImpactMarket Ω} {π : ℝ≥0 → Ω → ℝ} (a : ℝ) (h : IsExpQuadVarAdmissible M π) :
    IsExpQuadVarAdmissible M (fun t ω ↦ a * π t ω) := by
  refine ⟨h.1.const_mul a, fun c ↦ ?_⟩
  simpa only [itoQuadVar_const_mul, ← mul_assoc] using h.2 (c * a ^ 2)

/-- `IsExpQuadVarAdmissible` is closed under pointwise addition. -/
theorem IsExpQuadVarAdmissible.add {Ω : Type*} [MeasurableSpace Ω]
    {M : PriceImpactMarket Ω} {π₁ π₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsExpQuadVarAdmissible M π₁) (h₂ : IsExpQuadVarAdmissible M π₂) :
    IsExpQuadVarAdmissible M (π₁ + π₂) := by
  have := M.isProbabilityMeasure
  have hadm := h₁.1.add h₂.1
  refine ⟨hadm, fun c ↦ ?_⟩
  have haesm := aestronglyMeasurable_exp_itoQuadVar hadm M.prob c
  rcases le_or_gt c 0 with hc0 | hc0
  · refine Integrable.of_bound haesm 1 (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hc0 (itoQuadVar_nonneg _ _ _))
  · refine ((memLp_two_exp_itoQuadVar h₁ (2 * c)).integrable_mul
      (memLp_two_exp_itoQuadVar h₂ (2 * c))).mono' haesm ?_
    filter_upwards [hadm.ae_integrableOn_sq, h₁.1.ae_integrableOn_sq, h₂.1.ae_integrableOn_sq]
      with ω hsq hsq₁ hsq₂
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Pi.mul_apply, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h12 : IntegrableOn (fun s ↦ 2 * (π₁ s ω) ^ 2 + 2 * (π₂ s ω) ^ 2)
        (Set.Ioc 0 M.horizon) nnvolume :=
      ((hsq₁ M.horizon).const_mul 2).add ((hsq₂ M.horizon).const_mul 2)
    have hq_le : itoQuadVar (π₁ + π₂) M.horizon ω ≤
        2 * itoQuadVar π₁ M.horizon ω + 2 * itoQuadVar π₂ M.horizon ω := by
      simp only [itoQuadVar_apply, Pi.add_apply]
      calc ∫ s in Set.Ioc 0 M.horizon, (π₁ s ω + π₂ s ω) ^ 2 ∂nnvolume
          ≤ ∫ s in Set.Ioc 0 M.horizon, (2 * (π₁ s ω) ^ 2 + 2 * (π₂ s ω) ^ 2) ∂nnvolume :=
            setIntegral_mono_on (hsq M.horizon) h12 measurableSet_Ioc fun s _ ↦ by
              nlinarith [sq_nonneg (π₁ s ω - π₂ s ω)]
        _ = 2 * (∫ s in Set.Ioc 0 M.horizon, (π₁ s ω) ^ 2 ∂nnvolume) +
              2 * ∫ s in Set.Ioc 0 M.horizon, (π₂ s ω) ^ 2 ∂nnvolume := by
            rw [integral_add ((hsq₁ M.horizon).const_mul 2) ((hsq₂ M.horizon).const_mul 2),
              integral_const_mul, integral_const_mul]
    nlinarith

/-- `IsExpQuadVarAdmissible` is closed under pointwise subtraction. -/
theorem IsExpQuadVarAdmissible.sub {Ω : Type*} [MeasurableSpace Ω]
    {M : PriceImpactMarket Ω} {π₁ π₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsExpQuadVarAdmissible M π₁) (h₂ : IsExpQuadVarAdmissible M π₂) :
    IsExpQuadVarAdmissible M (π₁ - π₂) := by
  have heq : π₁ - π₂ = π₁ + fun t ω ↦ (-1 : ℝ) * π₂ t ω := by ext t ω; simp [sub_eq_add_neg]
  rw [heq]
  exact h₁.add (h₂.const_mul (-1))

/-- `IsExpQuadVarAdmissible` is invariant under constant affine shifts. -/
theorem IsExpQuadVarAdmissible.shift {Ω : Type*} [MeasurableSpace Ω]
    {M : PriceImpactMarket Ω} {π : ℝ≥0 → Ω → ℝ} (h : IsExpQuadVarAdmissible M π) (shift : ℝ) :
    IsExpQuadVarAdmissible M (fun t ω ↦ π t ω - shift) :=
  h.sub (isExpQuadVarAdmissible_const M shift)

/-- Every admissible strategy bounded on `(0, M.horizon]` lies in `IsExpQuadVarAdmissible`. -/
theorem IsAdmissibleStrategy.isExpQuadVarAdmissible_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    {M : PriceImpactMarket Ω} {π : ℝ≥0 → Ω → ℝ} (hadm : IsAdmissibleStrategy M π)
    (hbdd : IsBoundedStrategy M π) :
    IsExpQuadVarAdmissible M π := by
  have := M.isProbabilityMeasure
  obtain ⟨_, K, _, hKb⟩ := hbdd
  refine ⟨hadm, fun c ↦ ?_⟩
  refine Integrable.of_bound (aestronglyMeasurable_exp_itoQuadVar hadm M.prob c)
    (Real.exp (|c| * (K ^ 2 * (M.horizon : ℝ)))) ?_
  filter_upwards [hadm.ae_integrableOn_sq] with ω hsq
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
  have hqv_le : itoQuadVar π M.horizon ω ≤ K ^ 2 * (M.horizon : ℝ) := by
    rw [itoQuadVar_apply]
    calc ∫ s in Set.Ioc 0 M.horizon, (π s ω) ^ 2 ∂nnvolume
        ≤ ∫ _ in Set.Ioc 0 M.horizon, K ^ 2 ∂nnvolume :=
          setIntegral_mono_on (hsq M.horizon)
            (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
            measurableSet_Ioc fun s hs ↦ by
              rw [← sq_abs (π s ω)]; exact pow_le_pow_left₀ (abs_nonneg _) (hKb s hs ω) 2
      _ = K ^ 2 * (M.horizon : ℝ) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
            ENNReal.coe_toReal, mul_comm]
  refine Real.exp_le_exp.mpr ?_
  calc c * itoQuadVar π M.horizon ω
      ≤ |c| * itoQuadVar π M.horizon ω :=
        mul_le_mul_of_nonneg_right (le_abs_self c) (itoQuadVar_nonneg _ _ _)
    _ ≤ |c| * (K ^ 2 * (M.horizon : ℝ)) := mul_le_mul_of_nonneg_left hqv_le (abs_nonneg c)

/-- Every globally bounded predictable strategy lies in `IsExpQuadVarAdmissible`. -/
theorem IsGlobalBoundedStrategy.isExpQuadVarAdmissible {Ω : Type*} [MeasurableSpace Ω]
    {M : PriceImpactMarket Ω} {π : ℝ≥0 → Ω → ℝ} (hbdd : IsGlobalBoundedStrategy M π) :
    IsExpQuadVarAdmissible M π :=
  hbdd.isAdmissibleStrategy.isExpQuadVarAdmissible_of_bounded hbdd.isBoundedStrategy

/-- Exponential integrability of `itoQuadVar H M.horizon` of every order `r : ℝ` persists under
every constant-drift Girsanov measure `Q` whenever `IsExpQuadVarAdmissible M H`. -/
theorem IsExpQuadVarAdmissible.integrable_exp_itoQuadVar_girsanov_const {Ω : Type*}
    [MeasurableSpace Ω] {M : PriceImpactMarket Ω} {H : ℝ≥0 → Ω → ℝ}
    (hH : IsExpQuadVarAdmissible M H) (cG r : ℝ) :
    Integrable (fun ω ↦ Real.exp (r * itoQuadVar H M.horizon ω))
      (girsanovMeasure M.prob
        (M.isFilteredPreBrownian.stochasticExp (fun _ _ ↦ cG)) M.horizon) := by
  have := M.isProbabilityMeasure
  let Z := M.isFilteredPreBrownian.stochasticExp (fun _ _ ↦ cG)
  have hcG_loc : LocallyBrownianIntegrable M.filtration M.prob
      (fun _ _ ↦ cG : ℝ≥0 → Ω → ℝ) :=
    (locallyBrownianIntegrable_const_iff (P := M.prob)).mpr stronglyMeasurable_const
  have hmart := M.isFilteredPreBrownian.martingale_stochasticExp_of_bdd_on_Ioc
    M.ae_continuous_brownian hcG_loc M.horizon (K := |cG|) fun _ _ _ ↦ le_rfl
  have hZ_L2 : MemLp (Z M.horizon) 2 M.prob := by
    simpa only [ENNReal.ofReal_ofNat] using (hmart.1 2 one_le_two).1
  have hf_L2 : MemLp (fun ω ↦ Real.exp (r * itoQuadVar H M.horizon ω)) 2 M.prob :=
    memLp_two_exp_itoQuadVar hH r
  have hprod : Integrable (fun ω ↦ (ENNReal.ofReal (Z M.horizon ω)).toReal *
      Real.exp (r * itoQuadVar H M.horizon ω)) M.prob := by
    refine (hZ_L2.integrable_mul hf_L2).congr (.of_forall fun ω ↦ ?_)
    dsimp only [Pi.mul_apply, Z]
    rw [ENNReal.toReal_ofReal (M.isFilteredPreBrownian.stochasticExp_nonneg _ _ _)]
  have hZ_aem : AEMeasurable (fun ω ↦ ENNReal.ofReal (Z M.horizon ω)) M.prob :=
    ENNReal.measurable_ofReal.comp_aemeasurable hZ_L2.aestronglyMeasurable.aemeasurable
  rw [girsanovMeasure_def]
  exact (integrable_withDensity_iff_integrable_smul₀' hZ_aem
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mpr hprod

/-- Every `IsAdmissibleStrategy` satisfies the supermartingale bound `∫ Z_T dQ ≤ 1` for
arbitrary affine shifts under any constant-drift Girsanov measure `Q`. -/
theorem IsAdmissibleStrategy.integral_stochasticExp_le_one_girsanov_const {Ω : Type*}
    [MeasurableSpace Ω] {M : PriceImpactMarket Ω} {H : ℝ≥0 → Ω → ℝ}
    (hH : IsAdmissibleStrategy M H) (cG kCoeff shift : ℝ)
    (hWQ : IsFilteredPreBrownianReal M.filtration
      (girsanovDrift M.brownian (fun _ _ ↦ cG) M.horizon)
      (girsanovMeasure M.prob
        (M.isFilteredPreBrownian.stochasticExp (fun _ _ ↦ cG)) M.horizon)) :
    ∫ ω, hWQ.stochasticExp (fun t ω' ↦ kCoeff * (H t ω' - shift)) M.horizon ω
      ∂(girsanovMeasure M.prob
        (M.isFilteredPreBrownian.stochasticExp (fun _ _ ↦ cG)) M.horizon) ≤ 1 := by
  have := M.isProbabilityMeasure
  have hcG_loc : LocallyBrownianIntegrable M.filtration M.prob
      (fun _ _ ↦ cG : ℝ≥0 → Ω → ℝ) :=
    (locallyBrownianIntegrable_const_iff (P := M.prob)).mpr stronglyMeasurable_const
  obtain ⟨_, hQP, hPQ, _, hBQ⟩ :=
    M.isFilteredPreBrownian.isFilteredPreBrownianReal_girsanovDrift_of_bdd_on_Ioc
      M.ae_continuous_brownian hcG_loc (T := M.horizon) (K := |cG|) fun _ _ _ ↦ le_rfl
  have hψ_P : LocallyBrownianIntegrable M.filtration M.prob
      (fun t ω ↦ kCoeff * (H t ω - shift)) :=
    (hH.sub ((locallyBrownianIntegrable_const_iff (P := M.prob)).mpr
      stronglyMeasurable_const)).const_mul kCoeff
  have hψ_Q : LocallyBrownianIntegrable M.filtration
      (girsanovMeasure M.prob (M.isFilteredPreBrownian.stochasticExp (fun _ _ ↦ cG)) M.horizon)
      (fun t ω ↦ kCoeff * (H t ω - shift)) :=
    (locallyBrownianIntegrable_iff_of_absolutelyContinuous hPQ hQP).mp hψ_P
  exact hWQ.integral_stochasticExp_le_one hBQ.cont hψ_Q M.horizon

/-- For every `IsExpQuadVarAdmissible` strategy, Novikov's condition holds under every
constant-drift Girsanov measure `Q` and any affine coefficient `(kCoeff, shift)`, yielding
`∫ Z_T dQ = 1`. -/
theorem IsExpQuadVarAdmissible.integral_stochasticExp_eq_one_girsanov_const {Ω : Type*}
    [MeasurableSpace Ω] {M : PriceImpactMarket Ω} {H : ℝ≥0 → Ω → ℝ}
    (hH : IsExpQuadVarAdmissible M H) (cG kCoeff shift : ℝ)
    (hWQ : IsFilteredPreBrownianReal M.filtration
      (girsanovDrift M.brownian (fun _ _ ↦ cG) M.horizon)
      (girsanovMeasure M.prob
        (M.isFilteredPreBrownian.stochasticExp (fun _ _ ↦ cG)) M.horizon)) :
    ∫ ω, hWQ.stochasticExp (fun t ω' ↦ kCoeff * (H t ω' - shift)) M.horizon ω
      ∂(girsanovMeasure M.prob
        (M.isFilteredPreBrownian.stochasticExp (fun _ _ ↦ cG)) M.horizon) = 1 := by
  have := M.isProbabilityMeasure
  let Q := girsanovMeasure M.prob
    (M.isFilteredPreBrownian.stochasticExp (fun _ _ ↦ cG)) M.horizon
  have hcG_loc : LocallyBrownianIntegrable M.filtration M.prob
      (fun _ _ ↦ cG : ℝ≥0 → Ω → ℝ) :=
    (locallyBrownianIntegrable_const_iff (P := M.prob)).mpr stronglyMeasurable_const
  obtain ⟨_, hQP, hPQ, _, hBQ⟩ :=
    M.isFilteredPreBrownian.isFilteredPreBrownianReal_girsanovDrift_of_bdd_on_Ioc
      M.ae_continuous_brownian hcG_loc (T := M.horizon) (K := |cG|) fun _ _ _ ↦ le_rfl
  let H' : ℝ≥0 → Ω → ℝ := fun t ω ↦ kCoeff * (H t ω - shift)
  have hH'_exp : IsExpQuadVarAdmissible M H' := (hH.shift shift).const_mul kCoeff
  have hH'_Q : LocallyBrownianIntegrable M.filtration Q H' :=
    (locallyBrownianIntegrable_iff_of_absolutelyContinuous hPQ hQP).mp hH'_exp.1
  have hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * itoQuadVar H' M.horizon ω)) Q :=
    hH'_exp.integrable_exp_itoQuadVar_girsanov_const cG (1 / 2)
  exact hWQ.integral_stochasticExp_eq_one_of_novikov hBQ.cont hH'_Q hNov

/-- For every `IsExpQuadVarAdmissible` strategy, the horizon cutoff of `H - shift` lies in
`BrownianIntegrable M.filtration Q` under every constant-drift Girsanov measure `Q`. -/
theorem IsExpQuadVarAdmissible.brownianIntegrable_ite_Ioc_girsanov_const {Ω : Type*}
    [MeasurableSpace Ω] {M : PriceImpactMarket Ω} {H : ℝ≥0 → Ω → ℝ}
    (hH : IsExpQuadVarAdmissible M H) (cG shift : ℝ) :
    BrownianIntegrable M.filtration
      (girsanovMeasure M.prob
        (M.isFilteredPreBrownian.stochasticExp (fun _ _ ↦ cG)) M.horizon)
      (fun t ω ↦ if t ∈ Set.Ioc 0 M.horizon then H t ω - shift else 0) := by
  have := M.isProbabilityMeasure
  let Q := girsanovMeasure M.prob
    (M.isFilteredPreBrownian.stochasticExp (fun _ _ ↦ cG)) M.horizon
  have hcG_loc : LocallyBrownianIntegrable M.filtration M.prob
      (fun _ _ ↦ cG : ℝ≥0 → Ω → ℝ) :=
    (locallyBrownianIntegrable_const_iff (P := M.prob)).mpr stronglyMeasurable_const
  obtain ⟨hQ_prob, hQP, hPQ, _, _⟩ :=
    M.isFilteredPreBrownian.isFilteredPreBrownianReal_girsanovDrift_of_bdd_on_Ioc
      M.ae_continuous_brownian hcG_loc (T := M.horizon) (K := |cG|) fun _ _ _ ↦ le_rfl
  let ψ : ℝ≥0 → Ω → ℝ := fun t ω ↦ H t ω - shift
  let ψCut : ℝ≥0 → Ω → ℝ := fun t ω ↦ if t ∈ Set.Ioc 0 M.horizon then ψ t ω else 0
  have hψ_exp : IsExpQuadVarAdmissible M ψ := hH.shift shift
  have hψ_Q : LocallyBrownianIntegrable M.filtration Q ψ :=
    (locallyBrownianIntegrable_iff_of_absolutelyContinuous hPQ hQP).mp hψ_exp.1
  have hψCut_pred : IsStronglyPredictable M.filtration ψCut :=
    isStronglyPredictable_ite_Ioc hψ_exp.1.isStronglyPredictable M.horizon
  have hexp_int : Integrable (fun ω ↦ Real.exp (1 * itoQuadVar ψ M.horizon ω)) Q :=
    hψ_exp.integrable_exp_itoQuadVar_girsanov_const cG 1
  have hqv_int : Integrable (fun ω ↦ itoQuadVar ψ M.horizon ω) Q := by
    have ha : AEStronglyMeasurable (fun ω ↦ itoQuadVar ψ M.horizon ω) Q :=
      (((isStronglyPredictable_itoQuadVar hψ_exp.1.isStronglyPredictable).stronglyAdapted
        M.horizon).mono (M.filtration.le M.horizon)).aestronglyMeasurable
    refine hexp_int.mono' ha (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (itoQuadVar_nonneg _ _ _), one_mul]
    linarith [Real.add_one_le_exp (itoQuadVar ψ M.horizon ω)]
  refine ⟨hψCut_pred, fun U ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  have haesm : AEStronglyMeasurable (Function.uncurry ψCut) ((timeMeasure U).prod Q) :=
    (hψCut_pred.mono M.filtration.predictable_le_prod).aestronglyMeasurable
  have haesm2 : AEStronglyMeasurable (fun a : ℝ≥0 × Ω ↦ Function.uncurry ψCut a ^ 2)
      ((timeMeasure U).prod Q) := haesm.pow 2
  refine (memLp_two_iff_integrable_sq haesm).mpr ⟨haesm2, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  let F : ℝ≥0 × Ω → ℝ≥0∞ := fun a ↦ ‖Function.uncurry ψCut a ^ 2‖ₑ
  change ∫⁻ a, F a ∂((timeMeasure U).prod Q) < ⊤
  rw [lintegral_prod_symm F haesm2.eNorm]
  have hinner : ∀ᵐ ω ∂Q, ∫⁻ s, ‖Function.uncurry ψCut (s, ω) ^ 2‖ₑ ∂timeMeasure U ≤
      ENNReal.ofReal (itoQuadVar ψ M.horizon ω) := by
    filter_upwards [hψ_Q.ae_integrableOn_sq] with ω hsq
    rw [timeMeasure_def, ← nnvolume_def]
    calc ∫⁻ s in Ioc 0 U, ‖ψCut s ω ^ 2‖ₑ ∂nnvolume
        ≤ ∫⁻ s in Ioc 0 M.horizon, ‖ψ s ω ^ 2‖ₑ ∂nnvolume := by
          rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
          refine lintegral_mono fun s ↦ ?_
          rw [Set.indicator_apply, Set.indicator_apply]
          by_cases hsM : s ∈ Ioc 0 M.horizon
          · have hcut : ψCut s ω = ψ s ω := ite_eq_left hsM
            change (if s ∈ Ioc 0 U then ‖ψCut s ω ^ 2‖ₑ else 0) ≤
              if s ∈ Ioc 0 M.horizon then ‖ψ s ω ^ 2‖ₑ else 0
            rw [hcut, ite_eq_left hsM]
            by_cases hsU : s ∈ Ioc 0 U
            · rw [ite_eq_left hsU]
            · rw [ite_eq_right hsU]; exact zero_le
          · have hcut : ψCut s ω = 0 := ite_eq_right hsM
            change (if s ∈ Ioc 0 U then ‖ψCut s ω ^ 2‖ₑ else 0) ≤
              if s ∈ Ioc 0 M.horizon then ‖ψ s ω ^ 2‖ₑ else 0
            rw [hcut, ite_eq_right hsM, zero_pow two_ne_zero, eNorm_zero, ite_self]
      _ = ENNReal.ofReal (itoQuadVar ψ M.horizon ω) := by
          rw [itoQuadVar_apply, ofReal_integral_eq_lintegral_ofReal (hsq M.horizon)
            (.of_forall fun _ ↦ sq_nonneg _)]
          exact setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦
            Real.eNorm_eq_ofReal (sq_nonneg _)
  refine (lintegral_mono_ae hinner).trans_lt ?_
  have hfin := hasFiniteIntegral_iff_eNorm.mp hqv_int.hasFiniteIntegral
  rwa [lintegral_congr_ae (.of_forall fun ω ↦ Real.eNorm_eq_ofReal (itoQuadVar_nonneg _ _ _))]
    at hfin

/-- Expectation zero and Itô-isometry vanishing for `localItoIntegral` under `BrownianIntegrable`
cutoffs on `(0, M.horizon]`. -/
theorem girsanov_const_localItoIntegral_itoIntegral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {M : PriceImpactMarket Ω} (cG shift : ℝ) {H : ℝ≥0 → Ω → ℝ}
    (hH : IsAdmissibleStrategy M H)
    (hWQ : IsFilteredPreBrownianReal M.filtration
      (girsanovDrift M.brownian (fun _ _ ↦ cG) M.horizon)
      (girsanovMeasure M.prob
        (M.isFilteredPreBrownian.stochasticExp (fun _ _ ↦ cG)) M.horizon))
    (hCut : BrownianIntegrable M.filtration
      (girsanovMeasure M.prob
        (M.isFilteredPreBrownian.stochasticExp (fun _ _ ↦ cG)) M.horizon)
      (fun t ω ↦ if t ∈ Set.Ioc 0 M.horizon then H t ω - shift else 0)) :
    (let Q := girsanovMeasure M.prob
      (M.isFilteredPreBrownian.stochasticExp (fun _ _ ↦ cG)) M.horizon
    let ψ : ℝ≥0 → Ω → ℝ := fun t ω ↦ H t ω - shift
    let ψCut : ℝ≥0 → Ω → ℝ := fun t ω ↦ if t ∈ Set.Ioc 0 M.horizon then ψ t ω else 0
    (hWQ.localItoIntegral ψ M.horizon =ᵐ[Q] hWQ.itoIntegral ψCut M.horizon) ∧
    Integrable (fun ω ↦ hWQ.localItoIntegral ψ M.horizon ω) Q ∧
    (∫ ω, hWQ.localItoIntegral ψ M.horizon ω ∂Q = 0) ∧
    (hWQ.localItoIntegral ψ M.horizon =ᵐ[Q] 0 →
      ∀ᵐ ω ∂M.prob, ∀ᵐ s ∂(nnvolume.restrict (Ioc 0 M.horizon)), H s ω = shift)) := by
  have := M.isProbabilityMeasure
  let Q := girsanovMeasure M.prob
    (M.isFilteredPreBrownian.stochasticExp (fun _ _ ↦ cG)) M.horizon
  let ψ : ℝ≥0 → Ω → ℝ := fun t ω ↦ H t ω - shift
  let ψCut : ℝ≥0 → Ω → ℝ := fun t ω ↦ if t ∈ Set.Ioc 0 M.horizon then ψ t ω else 0
  have hcG_loc : LocallyBrownianIntegrable M.filtration M.prob
      (fun _ _ ↦ cG : ℝ≥0 → Ω → ℝ) :=
    (locallyBrownianIntegrable_const_iff (P := M.prob)).mpr stronglyMeasurable_const
  obtain ⟨hQ_prob, hQP, hPQ, _, hBQ⟩ :=
    M.isFilteredPreBrownian.isFilteredPreBrownianReal_girsanovDrift_of_bdd_on_Ioc
      M.ae_continuous_brownian hcG_loc (T := M.horizon) (K := |cG|) fun _ _ _ ↦ le_rfl
  have hψ_Q : LocallyBrownianIntegrable M.filtration Q ψ :=
    (locallyBrownianIntegrable_iff_of_absolutelyContinuous hPQ hQP).mp
      (hH.sub ((locallyBrownianIntegrable_const_iff (P := M.prob)).mpr stronglyMeasurable_const))
  have hcongr_cut : hWQ.localItoIntegral ψ M.horizon =ᵐ[Q] hWQ.itoIntegral ψCut M.horizon := by
    let ψLe : ℝ≥0 → Ω → ℝ := fun t ω ↦
      if (t : WithTop ℝ≥0) ≤ (M.horizon : WithTop ℝ≥0) then ψ t ω else 0
    have h1 : hWQ.localItoIntegral ψ M.horizon =ᵐ[Q] hWQ.localItoIntegral ψLe M.horizon := by
      filter_upwards [(hWQ.localItoIntegral_ite_le_indist hBQ.cont hψ_Q
        (isStoppingTime_const M.filtration M.horizon)).ae_eq_eval M.horizon] with ω hω
      exact ((stoppedProcess_eq_of_le (τ := fun _ ↦ (M.horizon : WithTop ℝ≥0))
        (WithTop.coe_le_coe.mpr le_rfl)).symm.trans hω.symm)
    have h2 : hWQ.localItoIntegral ψLe M.horizon =ᵐ[Q] hWQ.localItoIntegral ψCut M.horizon := by
      refine (hWQ.localItoIntegral_congr_indist hBQ.cont
        (hψ_Q.ite_le (isStoppingTime_const M.filtration M.horizon))
        hCut.isStronglyPredictable fun T ↦ .of_forall fun ω ↦ ?_).ae_eq_eval M.horizon
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine .of_forall fun s hs ↦ ?_
      by_cases h : (s : WithTop ℝ≥0) ≤ (M.horizon : WithTop ℝ≥0)
      · change (if (s : WithTop ℝ≥0) ≤ (M.horizon : WithTop ℝ≥0) then ψ s ω else 0) =
          if s ∈ Ioc 0 M.horizon then ψ s ω else 0
        rw [ite_eq_left h, ite_eq_left ⟨hs.1, WithTop.coe_le_coe.mp h⟩]
      · change (if (s : WithTop ℝ≥0) ≤ (M.horizon : WithTop ℝ≥0) then ψ s ω else 0) =
          if s ∈ Ioc 0 M.horizon then ψ s ω else 0
        rw [ite_eq_right h, ite_eq_right (fun hmem ↦ h (WithTop.coe_le_coe.mpr hmem.2))]
    exact (h1.trans h2).trans
      ((hWQ.localItoIntegral_eq_itoIntegral_indist hBQ.cont hCut).ae_eq_eval M.horizon)
  have hint_ito : Integrable (fun ω ↦ hWQ.itoIntegral ψCut M.horizon ω) Q :=
    (hWQ.memLp_itoIntegral hBQ.cont hCut M.horizon).integrable one_le_two
  have hint_loc : Integrable (fun ω ↦ hWQ.localItoIntegral ψ M.horizon ω) Q :=
    hint_ito.congr hcongr_cut.symm
  have hint0_eq : ∫ ω, hWQ.itoIntegral ψCut M.horizon ω ∂Q = 0 :=
    hWQ.integral_itoIntegral_eq_zero hBQ.cont hCut M.horizon
  have hint_eq0 : ∫ ω, hWQ.localItoIntegral ψ M.horizon ω ∂Q = 0 :=
    (integral_congr_ae hcongr_cut).trans hint0_eq
  refine ⟨hcongr_cut, hint_loc, hint_eq0, fun hloc0 ↦ ?_⟩
  have hito0 : hWQ.itoIntegral ψCut M.horizon =ᵐ[Q] 0 := hcongr_cut.symm.trans hloc0
  have help0 : eLpNorm (Function.uncurry ψCut) 2 ((timeMeasure M.horizon).prod Q) = 0 := by
    rw [← hWQ.eLpNorm_itoIntegral_eq hBQ.cont hCut M.horizon,
      eLpNorm_congr_ae hito0, eLpNorm_zero]
  have hprod0 : Function.uncurry ψCut =ᵐ[(timeMeasure M.horizon).prod Q] 0 :=
    (eLpNorm_eq_zero_iff (OfNat.ofNat_ne_zero 2)).mp help0
  have hQ0 : ∀ᵐ ω ∂Q, ∀ᵐ s ∂(nnvolume.restrict (Ioc 0 M.horizon)), H s ω = shift := by
    have hswap : ∀ᵐ ω ∂Q, ∀ᵐ s ∂(timeMeasure M.horizon), Function.uncurry ψCut (s, ω) = 0 :=
      Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := Q)
        (ν := timeMeasure M.horizon)).quasiMeasurePreserving.ae hprod0)
    filter_upwards [hswap] with ω hω
    rw [timeMeasure_def, ← nnvolume_def] at hω
    rw [ae_restrict_iff' measurableSet_Ioc] at hω ⊢
    exact hω.mono fun s h_imp hs ↦ sub_eq_zero.mp <| by
      have hzero : (if s ∈ Ioc 0 M.horizon then H s ω - shift else 0) = 0 := h_imp hs
      rwa [ite_eq_left hs] at hzero
  exact hPQ.ae_le hQ0

end ExpQuadVarAdmissibility

/-! ### 5. Measurability and Strategy-Stability Helpers for CARA and CRRA Wealth -/

section MeasurabilityTools

/-- If each component `π j` lies in `IsAdmissibleStrategy M`, then `meanStrategy π` lies in
`IsAdmissibleStrategy M`. -/
theorem meanStrategy_isAdmissibleStrategy {Ω : Type*} [MeasurableSpace Ω]
    {M : PriceImpactMarket Ω} {π : Fin M.numAgents → ℝ≥0 → Ω → ℝ}
    (hπ : ∀ j, IsAdmissibleStrategy M (π j)) :
    IsAdmissibleStrategy M (meanStrategy π) := by
  have := M.isProbabilityMeasure
  have hs : IsAdmissibleStrategy M (fun t ω ↦ ∑ j : Fin M.numAgents, π j t ω) := by
    have hsm : IsStronglyPredictable M.filtration (fun t ω ↦ ∑ j : Fin M.numAgents, π j t ω) :=
      Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ (hπ j).isStronglyPredictable
    refine ⟨hsm, ?_⟩
    filter_upwards [ae_all_iff.mpr fun j ↦ (hπ j).ae_memLp] with ω hω T
    exact memLp_finsetSum _ fun j _ ↦ hω j T
  simpa only [meanStrategy_def, div_eq_inv_mul] using hs.const_mul ((M.numAgents : ℝ)⁻¹)

/-- If all `π j` are admissible, then `caraAuxStrategy Prm π i` is admissible. -/
theorem caraAuxStrategy_isAdmissibleStrategy {Ω : Type*} [MeasurableSpace Ω]
    {M : PriceImpactMarket Ω} (Prm : RelativeInvestorParams M.numAgents)
    {π : Fin M.numAgents → ℝ≥0 → Ω → ℝ} (hπ : ∀ j, IsAdmissibleStrategy M (π j))
    (i : Fin M.numAgents) :
    IsAdmissibleStrategy M (caraAuxStrategy Prm π i) := by
  have := M.isProbabilityMeasure
  have hsum : IsAdmissibleStrategy M (fun t ω ↦ ∑ j ∈ Finset.univ.erase i, π j t ω) := by
    refine ⟨Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ (hπ j).isStronglyPredictable, ?_⟩
    filter_upwards [ae_all_iff.mpr fun j ↦ (hπ j).ae_memLp] with ω hω T
    exact memLp_finsetSum _ fun j _ ↦ hω j T
  rw [show caraAuxStrategy Prm π i = π i - fun t ω ↦
      (Prm.concernWeight i / M.numAgents) * ∑ j ∈ Finset.univ.erase i, π j t ω by
    ext t ω; simp [caraAuxStrategy_apply]]
  exact (hπ i).sub (hsum.const_mul (Prm.concernWeight i / M.numAgents))

/-- `AEStronglyMeasurable` for `M.isFilteredPreBrownian.localItoIntegral H t` under `M.prob`. -/
theorem aestronglyMeasurable_localItoIntegral_eval {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    AEStronglyMeasurable (fun ω ↦ M.isFilteredPreBrownian.localItoIntegral H t ω) M.prob :=
  (((M.isFilteredPreBrownian.isStronglyPredictable_localItoIntegral H).stronglyAdapted
    t).mono (M.filtration.le t)).aestronglyMeasurable

/-- `AEStronglyMeasurable` for `∫ s in Set.Ioc 0 t, H s ω ∂nnvolume` under `M.prob`. -/
theorem aestronglyMeasurable_setIntegral_Ioc {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyPredictable M.filtration H)
    (t : ℝ≥0) :
    AEStronglyMeasurable (fun ω ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) M.prob :=
  (((isStronglyPredictable_integral_Ioc hH).stronglyAdapted t).mono
    (M.filtration.le t)).aestronglyMeasurable

/-- `caraWealth M π i M.horizon` is `AEStronglyMeasurable` whenever all `π j` are admissible. -/
theorem aestronglyMeasurable_caraWealth {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) {π : Fin M.numAgents → ℝ≥0 → Ω → ℝ}
    (hπ : ∀ j, IsAdmissibleStrategy M (π j)) (i : Fin M.numAgents) :
    AEStronglyMeasurable (fun ω ↦ caraWealth M π i M.horizon ω) M.prob := by
  have hmean := meanStrategy_isAdmissibleStrategy hπ
  have hint : IsStronglyPredictable M.filtration
      (fun s ω ↦ π i s ω * (M.drift + M.impact * meanStrategy π s ω)) :=
    (hπ i).isStronglyPredictable.mul
      (stronglyMeasurable_const.add (hmean.isStronglyPredictable.const_mul M.impact))
  exact (stronglyMeasurable_const.aestronglyMeasurable.add
    (aestronglyMeasurable_setIntegral_Ioc M hint M.horizon)).add
    ((aestronglyMeasurable_localItoIntegral_eval M (π i) M.horizon).const_mul M.volatility)

/-- `caraAuxWealth M Prm other i φ M.horizon` is `AEStronglyMeasurable` when all strategies are
admissible. -/
theorem aestronglyMeasurable_caraAuxWealth {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) (Prm : RelativeInvestorParams M.numAgents)
    {other : Fin M.numAgents → ℝ≥0 → Ω → ℝ} (ho : ∀ j, IsAdmissibleStrategy M (other j))
    (i : Fin M.numAgents) {φ : ℝ≥0 → Ω → ℝ} (hφ : IsAdmissibleStrategy M φ) :
    AEStronglyMeasurable (fun ω ↦ caraAuxWealth M Prm other i φ M.horizon ω) M.prob := by
  have ho_pred : IsStronglyPredictable M.filtration (caraAuxDrift M Prm other i) := by
    have hsum : IsStronglyPredictable M.filtration
        (fun s ω ↦ ∑ j ∈ Finset.univ.erase i, other j s ω) :=
      Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ (ho j).isStronglyPredictable
    rw [show caraAuxDrift M Prm other i = fun s ω ↦
        M.drift + M.impact * ((M.numAgents + Prm.concernWeight i) / M.numAgents) *
          ((M.numAgents : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, other j s ω) by
      ext s ω; simp [caraAuxDrift_apply, div_eq_inv_mul]]
    exact stronglyMeasurable_const.add ((hsum.const_mul _).const_mul _)
  have hint : IsStronglyPredictable M.filtration (fun s ω ↦
      φ s ω * (caraAuxDrift M Prm other i s ω + (M.impact / M.numAgents) * φ s ω)) :=
    hφ.isStronglyPredictable.mul
      (ho_pred.add (hφ.isStronglyPredictable.const_mul (M.impact / M.numAgents)))
  exact (stronglyMeasurable_const.aestronglyMeasurable.add
    (aestronglyMeasurable_setIntegral_Ioc M hint M.horizon)).add
    ((aestronglyMeasurable_localItoIntegral_eval M φ M.horizon).const_mul M.volatility)

/-- `nonlinearCaraWealth M g π i M.horizon` is `AEStronglyMeasurable` for continuous `g` and
admissible strategies `π`. -/
theorem aestronglyMeasurable_nonlinearCaraWealth {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) {g : ℝ → ℝ} (hg : Continuous g)
    {π : Fin M.numAgents → ℝ≥0 → Ω → ℝ} (hπ : ∀ j, IsAdmissibleStrategy M (π j))
    (i : Fin M.numAgents) :
    AEStronglyMeasurable (fun ω ↦ nonlinearCaraWealth M g π i M.horizon ω) M.prob := by
  have hmean := meanStrategy_isAdmissibleStrategy hπ
  have hint : IsStronglyPredictable M.filtration
      (fun s ω ↦ π i s ω * (M.drift + g (meanStrategy π s ω))) :=
    (hπ i).isStronglyPredictable.mul
      (stronglyMeasurable_const.add (hg.comp_stronglyMeasurable hmean.isStronglyPredictable))
  exact (stronglyMeasurable_const.aestronglyMeasurable.add
    (aestronglyMeasurable_setIntegral_Ioc M hint M.horizon)).add
    ((aestronglyMeasurable_localItoIntegral_eval M (π i) M.horizon).const_mul M.volatility)

/-- `crraWealth M π i M.horizon` is `AEStronglyMeasurable` whenever all `π j` are admissible. -/
theorem aestronglyMeasurable_crraWealth {Ω : Type*} [MeasurableSpace Ω]
    (M : PriceImpactMarket Ω) {π : Fin M.numAgents → ℝ≥0 → Ω → ℝ}
    (hπ : ∀ j, IsAdmissibleStrategy M (π j)) (i : Fin M.numAgents) :
    AEStronglyMeasurable (fun ω ↦ crraWealth M π i M.horizon ω) M.prob := by
  have hmean := meanStrategy_isAdmissibleStrategy hπ
  have hint : IsStronglyPredictable M.filtration
      (fun s ω ↦ π i s ω * (M.drift + M.impact * meanStrategy π s ω)) :=
    (hπ i).isStronglyPredictable.mul
      (stronglyMeasurable_const.add (hmean.isStronglyPredictable.const_mul M.impact))
  have hexp_int : AEStronglyMeasurable (fun ω ↦ Real.exp (∫ s in Set.Ioc 0 M.horizon,
      π i s ω * (M.drift + M.impact * meanStrategy π s ω) ∂nnvolume)) M.prob :=
    Real.continuous_exp.comp_aestronglyMeasurable
      (aestronglyMeasurable_setIntegral_Ioc M hint M.horizon)
  have hstoch : AEStronglyMeasurable (fun ω ↦ M.isFilteredPreBrownian.stochasticExp
      (fun s ω' ↦ M.volatility * π i s ω') M.horizon ω) M.prob :=
    ((M.isFilteredPreBrownian.stronglyAdapted_stochasticExp
      ((hπ i).isStronglyPredictable.const_mul M.volatility) M.horizon).mono
      (M.filtration.le M.horizon)).aestronglyMeasurable
  exact (aestronglyMeasurable_const.mul hexp_int).mul hstoch

end MeasurabilityTools

end Papers.arxiv_2303_18161

end
