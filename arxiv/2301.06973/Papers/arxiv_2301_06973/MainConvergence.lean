module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Angst, Dominique Malicet, Guillaume
   Poly, "Almost sure behavior of the critical points of random polynomials", arXiv:2301.06973v1,
   https://arxiv.org/abs/2301.06973v1, DOI: https://doi.org/10.1112/blms.12963. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2301_06973.DiscreteAndEstimates
public import Papers.arxiv_2301_06973.EsseenKolmogorovRogozin
public import Papers.arxiv_2301_06973.MobiusEquidistribution
public import Papers.arxiv_2301_06973.WeakConvergenceBridge

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.StrongLaw

/-!
# General-Case Almost Sure and In-Probability Convergence of Critical Points

This module completes the formalization of Jürgen Angst, Dominique Malicet, and Guillaume Poly,
*Almost sure behavior of the critical points of random polynomials* (`arXiv:2301.06973`), proving
the general-case logarithmic-derivative lower bound, the Möbius-averaged strong law of large
numbers, the cluster-value inequality on the Riemann sphere, the unconditional almost sure and
in-probability convergence theorems together with their bounded-continuous test-function
characterizations, and joint intended-domain non-vacuity witnesses, all in Lean with standard
axioms.

## Main declarations

* `Papers.«arxiv-2301.06973».isNonDegenerateVec_inv_sub`: non-degeneracy of the complex vector
  `((z₀ - Z₀)⁻¹, (z₁ - Z₀)⁻¹, (z₂ - Z₀)⁻¹)` for distinct points when `μ.support` is infinite.
* `Papers.«arxiv-2301.06973».ae_minor_logDerivRand` and
  `Papers.«arxiv-2301.06973».ae_minor_extNormLogDeriv`: almost surely in `ω`, for almost every
  triplet `(z₀, z₁, z₂) ∈ ℂ³`, `maxᵢ |Sₙ(zᵢ)| ≥ 1` eventually in `n`.
* `Papers.«arxiv-2301.06973».ae_tendsto_lintegral_rootEmpiricalMeasure_negLogOnePoint_of_ne_zero`
  and `Papers.«arxiv-2301.06973».ae_tendsto_lintegral_rootEmpiricalMeasure_negLogOnePoint`:
  strong law of large numbers for `∫ log⁻ |u(z)| dμₙ` (finite and infinite mean) and its joint
  Fubini form over `mobiusMeasure`.
* `Papers.«arxiv-2301.06973».ae_forall_mapClusterPt_lintegral_negLogOnePoint_le`: almost surely,
  every weak cluster point `η` of `(νₙ)` on `OnePoint ℂ` satisfies
  `∫ log⁻ |u| dη ≤ ∫ log⁻ |u| dμ` for `mobiusMeasure`-almost every `u`.
* `Papers.«arxiv-2301.06973».ae_tendsto_critEmpiricalMeasure`,
  `Papers.«arxiv-2301.06973».ae_tendsto_integral_critEmpiricalMeasure`, and
  `Papers.«arxiv-2301.06973».ae_tendsto_integral_critEmpiricalMeasure_complex`: unconditional
  almost sure weak convergence of `critEmpiricalMeasure Z n` to `μ` and its test-function forms.
* `Papers.«arxiv-2301.06973».tendstoInProbability_critEmpiricalMeasure_levyProkhorov`,
  `Papers.«arxiv-2301.06973».tendstoInProbability_critEmpiricalMeasure_nhds`,
  `Papers.«arxiv-2301.06973».tendstoInProbability_integral_critEmpiricalMeasure`, and
  `Papers.«arxiv-2301.06973».tendstoInProbability_integral_critEmpiricalMeasure_complex`:
  unconditional convergence in probability of `critEmpiricalMeasure Z n` to `μ`.
* `Papers.«arxiv-2301.06973».diskUniformMeasure`,
  `Papers.«arxiv-2301.06973».bernoulliTwoPointMeasure`,
  `Papers.«arxiv-2301.06973».diskUniform_satisfies_main_theorems`,
  `Papers.«arxiv-2301.06973».diskUniform_kolmogorov_rogozin_witness`, and
  `Papers.«arxiv-2301.06973».bernoulliTwoPoint_satisfies_main_theorems`:
  joint intended-domain non-vacuity witnesses on `Measure.infinitePi`.

## Source correspondence

* `main.tex`, Section 2.3, Lemma 2.4 (`\label{lem.minor}`,
  lines 308–344): `isNonDegenerateVec_inv_sub`, `ae_minor_logDerivRand`,
  `ae_minor_extNormLogDeriv`.
* `main.tex`, Section 2.4 (`\label{sec.convergence}`,
  line 419): `ae_tendsto_lintegral_rootEmpiricalMeasure_negLogOnePoint`.
* `main.tex`, Section 2.4, Lemma 2.5 (`\label{lem.clusterprop}`,
  lines 401–454): `ae_forall_mapClusterPt_lintegral_negLogOnePoint_le`.
* `main.tex`, Section 1, Theorems 1.1–1.2 and Remark 1.1
  (`\label{thm.kab}`, `\label{thm.main}`, lines 76–95, 502–504):
  `ae_tendsto_critEmpiricalMeasure`, `tendstoInProbability_critEmpiricalMeasure_levyProkhorov`,
  `tendstoInProbability_critEmpiricalMeasure_nhds`, and integral characterizations.
-/

public section

noncomputable section

open BoundedContinuousFunction Filter Function MeasureTheory Metric OnePoint Polynomial
  ProbabilityTheory Real Set Topology
open scoped ENNReal Matrix NNReal Real Topology

namespace Papers.arxiv_2301_06973

/-! ### 1. Generic anti-concentration lower bound on the logarithmic derivative -/

private noncomputable def invSubVec (z : Fin 3 → ℂ) (w : ℂ) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦ (z i - w)⁻¹

private theorem measurable_invSubVec (z : Fin 3 → ℂ) : Measurable (invSubVec z) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℂ)).measurable.comp ?_
  exact measurable_pi_iff.mpr fun i ↦ (measurable_const.sub measurable_id).inv

private theorem invSubVec_sum_apply {Ω : Type*} (z : Fin 3 → ℂ) (Z : ℕ → Ω → ℂ) (n : ℕ)
    (ω : Ω) (i : Fin 3) :
    (∑ k ∈ Finset.range n, invSubVec z (Z k ω)) i = ∑ k ∈ Finset.range n, (z i - Z k ω)⁻¹ := by
  induction n with
  | zero => simp
  | succ m _ => simp [Finset.sum_range_succ, invSubVec]

/-- For pairwise distinct complex points `z 0, z 1, z 2` and a complex random variable `Z 0` whose
law `μ` does not have finite support, the random vector `((z i - Z 0)⁻¹)_{i < 3}` is
non-degenerate over `ℂ`. -/
theorem isNonDegenerateVec_inv_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℂ} {Z : ℕ → Ω → ℂ} (hZ : ∀ k, Measurable (Z k))
    (hlaw : Measure.map (Z 0) P = μ) (hinf : ¬ μ.support.Finite)
    {z : Fin 3 → ℂ} (hz : Function.Injective z) :
    IsNonDegenerateVec P (fun ω ↦ WithLp.toLp 2 fun i : Fin 3 ↦ (z i - Z 0 ω)⁻¹) := by
  classical
  rw [isNonDegenerateVec_iff, isNonDegenerate_def]
  intro α c hα hae
  have hα_ex : ∃ i₀ : Fin 3, α i₀ ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hα (funext h0)
  obtain ⟨i₀, hi₀⟩ := hα_ex
  let Q : ℂ[X] :=
    (∑ i : Fin 3, Polynomial.C (α i) *
        ∏ j ∈ Finset.univ.erase i, (Polynomial.C (z j) - Polynomial.X)) -
      Polynomial.C c * ∏ j : Fin 3, (Polynomial.C (z j) - Polynomial.X)
  have hQ_eval_i₀ : Q.eval (z i₀) = α i₀ * ∏ j ∈ Finset.univ.erase i₀, (z j - z i₀) := by
    have hprod_all : (∏ j : Fin 3, (z j - z i₀)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (sub_self _)
    have hsum_eq :
        (∑ i : Fin 3, α i * ∏ j ∈ Finset.univ.erase i, (z j - z i₀)) =
          α i₀ * ∏ j ∈ Finset.univ.erase i₀, (z j - z i₀) := by
      refine Finset.sum_eq_single i₀ (fun i _ hi ↦ ?_) (fun hnot ↦ absurd (Finset.mem_univ _) hnot)
      have hmem : i₀ ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ _⟩
      rw [Finset.prod_eq_zero hmem (sub_self _), mul_zero]
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_finsetSum,
      Polynomial.eval_prod, Polynomial.eval_C, Polynomial.eval_X, hprod_all, mul_zero, sub_zero]
    exact hsum_eq
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.eval_zero] at hQ_eval_i₀
    have hprod_ne : (∏ j ∈ Finset.univ.erase i₀, (z j - z i₀)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      exact sub_ne_zero.mpr (hz.ne (Finset.ne_of_mem_erase hj))
    exact mul_ne_zero hi₀ hprod_ne hQ_eval_i₀.symm
  let S : Finset ℂ := Q.roots.toFinset ∪ Finset.image z Finset.univ
  have hsub : Z 0 ⁻¹' (S : Set ℂ)ᶜ ⊆ {ω : Ω | ¬ ∑ i : Fin 3, α i * (z i - Z 0 ω)⁻¹ = c} := by
    intro ω hω hsum
    simp only [S, Set.mem_preimage, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_union,
      Multiset.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and, not_or] at hω
    rcases hω with ⟨hnot_root, hnot_img⟩
    have hne_z : ∀ j : Fin 3, z j - Z 0 ω ≠ 0 := fun j h0 ↦
      hnot_img ⟨j, sub_eq_zero.mp h0⟩
    have hmul_sum :
        (∑ i : Fin 3, α i * (z i - Z 0 ω)⁻¹) * ∏ j : Fin 3, (z j - Z 0 ω) =
          c * ∏ j : Fin 3, (z j - Z 0 ω) := by
      rw [hsum]
    have hLHS :
        (∑ i : Fin 3, α i * (z i - Z 0 ω)⁻¹) * ∏ j : Fin 3, (z j - Z 0 ω) =
          ∑ i : Fin 3, α i * ∏ j ∈ Finset.univ.erase i, (z j - Z 0 ω) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfac := Finset.mul_prod_erase Finset.univ (fun j ↦ z j - Z 0 ω) (Finset.mem_univ i)
      rw [mul_assoc, ← hfac, inv_mul_cancel_left₀ (hne_z i)]
    have hQ_zero : Q.eval (Z 0 ω) = 0 := by
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_finsetSum,
        Polynomial.eval_prod, Polynomial.eval_C, Polynomial.eval_X]
      rw [← hLHS, hmul_sum, sub_self]
    exact hnot_root ((Polynomial.mem_roots hQ_ne).mpr hQ_zero)
  have hS_null : μ (S : Set ℂ)ᶜ = 0 := by
    have hmeas : MeasurableSet (S : Set ℂ)ᶜ :=
      S.finite_toSet.isClosed.isOpen_compl.measurableSet
    rw [← hlaw, Measure.map_apply (hZ 0) hmeas]
    exact measure_mono_null hsub (ae_iff.mp hae)
  exact hinf ((support_finite_iff_exists_finset μ).mpr ⟨S, hS_null⟩)

private theorem ae_eventually_norm_invSub_gt_sqrt_three {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℂ}
    {Z : ℕ → Ω → ℂ} (hZ : ∀ k, Measurable (Z k)) (hindep : iIndepFun Z P)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hlaw : Measure.map (Z 0) P = μ)
    (hinf : ¬ μ.support.Finite) {z : Fin 3 → ℂ} (hz : Function.Injective z) :
    ∀ᵐ ω ∂P, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ i : Fin 3, 1 ≤ ‖∑ k ∈ Finset.range n, (z i - Z k ω)⁻¹‖ := by
  let X : ℕ → Ω → EuclideanSpace ℂ (Fin 3) := fun k ω ↦ invSubVec z (Z k ω)
  have hXm : ∀ k, AEMeasurable (X k) P :=
    fun k ↦ ((measurable_invSubVec z).comp (hZ k)).aemeasurable
  have hindepX : iIndepFun X P :=
    hindep.comp (fun _ ↦ invSubVec z) (fun _ ↦ measurable_invSubVec z)
  have hidentX : ∀ k, IdentDistrib (X k) (X 0) P P :=
    fun k ↦ (hident k).comp (measurable_invSubVec z)
  have hnd : IsNonDegenerateVec P (X 0) := isNonDegenerateVec_inv_sub hZ hlaw hinf hz
  obtain ⟨C, hC_pos, hkr⟩ :=
    kolmogorov_rogozin_complex P hXm hindepX hidentX hnd (Real.sqrt 3)
  let s : ℕ → Set Ω := fun n ↦
    if n = 0 then ∅ else {ω : Ω | ‖∑ k ∈ Finset.range n, X k ω‖ ≤ Real.sqrt 3}
  have hsumm : Summable (fun n : ℕ ↦ C * (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
    (Real.summable_nat_rpow.mpr (by norm_num)).mul_left C
  have htsum_ne : (∑' n : ℕ, P (s n)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hsumm.tsum_ofReal_ne_top (tsum_le_tsum (fun n ↦ ?_))
    by_cases hn0 : n = 0
    · simp [s, hn0]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hreal : P.real {ω | ‖∑ k ∈ Finset.range n, X k ω‖ ≤ Real.sqrt 3} ≤
          C * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have hbound := hkr n hn1 0
        simp only [sub_zero] at hbound
        rwa [Real.rpow_neg (Nat.cast_nonneg n), ← div_eq_mul_inv]
      have hof : P {ω | ‖∑ k ∈ Finset.range n, X k ω‖ ≤ Real.sqrt 3} =
          ENNReal.ofReal (P.real {ω | ‖∑ k ∈ Finset.range n, X k ω‖ ≤ Real.sqrt 3}) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
      simp only [s, hn0, ↓reduceIte, hof]
      exact ENNReal.ofReal_le_ofReal hreal
  filter_upwards [ae_eventually_notMem htsum_ne] with ω hω
  rw [Filter.eventually_atTop] at hω
  obtain ⟨n₀, hn₀⟩ := hω
  refine ⟨max n₀ 1, fun n hn ↦ ?_⟩
  have hn_ge : n₀ ≤ n := (le_max_left n₀ 1).trans hn
  have hn1 : n ≠ 0 := by omega
  have hgt : Real.sqrt 3 < ‖∑ k ∈ Finset.range n, X k ω‖ := by
    have hnot := hn₀ n hn_ge
    simpa [s, hn1] using hnot
  by_contra hlt
  push Not at hlt
  have hsq : ‖∑ k ∈ Finset.range n, X k ω‖ ^ 2 < (3 : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin 3, ‖(∑ k ∈ Finset.range n, X k ω) i‖ ^ 2 < 1 := by
      intro i
      have hi_lt : ‖(∑ k ∈ Finset.range n, X k ω) i‖ < 1 := by
        simpa [X, invSubVec_sum_apply] using hlt i
      have hsq_lt : ‖(∑ k ∈ Finset.range n, X k ω) i‖ ^ 2 < 1 ^ 2 :=
        pow_lt_pow_left₀ hi_lt (norm_nonneg _) (by decide)
      simpa using hsq_lt
    calc ∑ i : Fin 3, ‖(∑ k ∈ Finset.range n, X k ω) i‖ ^ 2
        < ∑ _i : Fin 3, (1 : ℝ) := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
          fun i _ ↦ hterm i
      _ = 3 := by norm_num
  have hsqrt_le : ‖∑ k ∈ Finset.range n, X k ω‖ < Real.sqrt 3 :=
    lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 3)
      (by simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)])
  linarith

private theorem ae_fin3_injective_and_not_atom (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    ∀ᵐ z : Fin 3 → ℂ ∂volume, Function.Injective z ∧ ∀ i : Fin 3, μ {z i} = 0 := by
  have hne_pair : ∀ (i j : Fin 3), i ≠ j → ∀ᵐ z : Fin 3 → ℂ ∂volume, z i ≠ z j := by
    intro i j hij
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℂ) i
    have he_mp : MeasurePreserving e (volume : Measure (Fin 3 → ℂ))
        ((volume : Measure ℂ).prod (volume : Measure (Fin 2 → ℂ))) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℂ) i
    have hm : MeasurableSet {p : ℂ × (Fin 2 → ℂ) | p.1 = p.2 k} :=
      measurableSet_eq_fun (f := fun p : ℂ × (Fin 2 → ℂ) ↦ p.1)
        (g := fun p : ℂ × (Fin 2 → ℂ) ↦ p.2 k)
        measurable_fst ((measurable_pi_apply k).comp measurable_snd)
    have hdiag : ((volume : Measure ℂ).prod (volume : Measure (Fin 2 → ℂ)))
        {p : ℂ × (Fin 2 → ℂ) | p.1 = p.2 k} = 0 := by
      rw [Measure.prod_apply_symm hm]
      refine (lintegral_congr fun y ↦ ?_).trans lintegral_zero
      have hsing : (fun x : ℂ ↦ (x, y)) ⁻¹' {p : ℂ × (Fin 2 → ℂ) | p.1 = p.2 k} = {y k} := by
        ext x; simp
      rw [hsing, measure_singleton]
    have hnull : (volume : Measure (Fin 3 → ℂ)) {z : Fin 3 → ℂ | z i = z j} = 0 := by
      have hpre : {z : Fin 3 → ℂ | z i = z j} = e ⁻¹' {p : ℂ × (Fin 2 → ℂ) | p.1 = p.2 k} := by
        ext z
        have h1 : (e z).1 = z i := rfl
        have h2 : (e z).2 k = z j := by rw [← hk]; rfl
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, h1, h2]
      rw [hpre, he_mp.measure_preimage hm.nullMeasurableSet]
      exact hdiag
    simpa [ae_iff] using hnull
  have hinj : ∀ᵐ z : Fin 3 → ℂ ∂volume, Function.Injective z := by
    have h01 := hne_pair 0 1 (by decide)
    have h02 := hne_pair 0 2 (by decide)
    have h12 := hne_pair 1 2 (by decide)
    filter_upwards [h01, h02, h12] with z h01 h02 h12 i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hcount : Set.Countable {w : ℂ | 0 < μ {w}} := by
    simpa only [id_eq, Set.ofPred_eq_eq_singleton] using
      Measure.countable_meas_level_set_pos (μ := μ) measurable_id
  have hA_null : (volume : Measure ℂ) {w : ℂ | 0 < μ {w}} = 0 :=
    hcount.measure_zero volume
  have hno_atom : ∀ i : Fin 3, ∀ᵐ z : Fin 3 → ℂ ∂volume, μ {z i} = 0 := by
    intro i
    have hqmp := Measure.quasiMeasurePreserving_eval (fun _ : Fin 3 ↦ (volume : Measure ℂ)) i
    have hnull : (volume : Measure (Fin 3 → ℂ)) {z : Fin 3 → ℂ | 0 < μ {z i}} = 0 :=
      hqmp.preimage_null hA_null
    rw [ae_iff]
    simpa [pos_iff_ne_zero] using hnull
  filter_upwards [hinj, ae_all_iff.mpr hno_atom] with z h1 h2
  exact ⟨h1, h2⟩

/-- **Generic anti-concentration lower bound for `logDerivRand`**: when `μ.support` is infinite,
almost surely in `ω`, for Lebesgue-almost every triplet `z : Fin 3 → ℂ`, the points `z 0, z 1, z 2`
are pairwise distinct, avoid all roots `Z k ω`, and eventually in `n` satisfy
`maxᵢ ‖logDerivRand Z n ω (z i)‖ ≥ 1`. -/
theorem ae_minor_logDerivRand {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℂ} [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℂ}
    (hZ : ∀ k, Measurable (Z k)) (hindep : iIndepFun Z P)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hlaw : Measure.map (Z 0) P = μ)
    (hinf : ¬ μ.support.Finite) :
    ∀ᵐ ω ∂P, ∀ᵐ z : Fin 3 → ℂ ∂volume,
      Function.Injective z ∧ (∀ i : Fin 3, ∀ k : ℕ, Z k ω ≠ z i) ∧
        ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ i : Fin 3, 1 ≤ ‖logDerivRand Z n ω (z i)‖ := by
  let MinorGoodRaw : (Fin 3 → ℂ) → Ω → Prop := fun z ω ↦
    Function.Injective z ∧ (∀ i : Fin 3, ∀ k : ℕ, Z k ω ≠ z i) ∧
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ i : Fin 3, 1 ≤ ‖∑ k ∈ Finset.range n, (z i - Z k ω)⁻¹‖
  have hm_inj : MeasurableSet {q : (Fin 3 → ℂ) × Ω | Function.Injective q.1} := by
    have heq : {q : (Fin 3 → ℂ) × Ω | Function.Injective q.1} =
        ⋂ (i : Fin 3), ⋂ (j : Fin 3), {q : (Fin 3 → ℂ) × Ω | i ≠ j → q.1 i ≠ q.1 j} := by
      ext q
      simp [Function.Injective, not_imp_not]
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ne_eq, not_false_eq_true, forall_const]
      exact (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst)
        ((measurable_pi_apply j).comp measurable_fst)).compl
  have hm_ne : MeasurableSet {q : (Fin 3 → ℂ) × Ω | ∀ i : Fin 3, ∀ k : ℕ, Z k q.2 ≠ q.1 i} := by
    have heq : {q : (Fin 3 → ℂ) × Ω | ∀ i : Fin 3, ∀ k : ℕ, Z k q.2 ≠ q.1 i} =
        ⋂ (i : Fin 3), ⋂ (k : ℕ), {q : (Fin 3 → ℂ) × Ω | Z k q.2 ≠ q.1 i} := by
      ext q; simp
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun k ↦ ?_
    exact (measurableSet_eq_fun ((hZ k).comp measurable_snd)
      ((measurable_pi_apply i).comp measurable_fst)).compl
  have hm_sum : MeasurableSet {q : (Fin 3 → ℂ) × Ω |
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ i : Fin 3, 1 ≤ ‖∑ k ∈ Finset.range n, (q.1 i - Z k q.2)⁻¹‖} := by
    have heq : {q : (Fin 3 → ℂ) × Ω |
        ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ i : Fin 3, 1 ≤ ‖∑ k ∈ Finset.range n, (q.1 i - Z k q.2)⁻¹‖} =
        ⋃ n₀ : ℕ, ⋂ n : ℕ, {q : (Fin 3 → ℂ) × Ω |
          n₀ ≤ n → ∃ i : Fin 3, 1 ≤ ‖∑ k ∈ Finset.range n, (q.1 i - Z k q.2)⁻¹‖} := by
      ext q; simp
    rw [heq]
    refine MeasurableSet.iUnion fun n₀ ↦ MeasurableSet.iInter fun n ↦ ?_
    by_cases hle : n₀ ≤ n
    · simp only [hle, forall_const]
      have hu : {q : (Fin 3 → ℂ) × Ω |
          ∃ i : Fin 3, 1 ≤ ‖∑ k ∈ Finset.range n, (q.1 i - Z k q.2)⁻¹‖} =
          ⋃ i : Fin 3, {q : (Fin 3 → ℂ) × Ω |
            1 ≤ ‖∑ k ∈ Finset.range n, (q.1 i - Z k q.2)⁻¹‖} := by
        ext q; simp
      rw [hu]
      refine MeasurableSet.iUnion fun i ↦ ?_
      have hm_n : Measurable fun q : (Fin 3 → ℂ) × Ω ↦
          ‖∑ k ∈ Finset.range n, (q.1 i - Z k q.2)⁻¹‖ :=
        (Finset.measurable_sum _ fun k _ ↦
          (((measurable_pi_apply i).comp measurable_fst).sub
            ((hZ k).comp measurable_snd)).inv).norm
      exact measurableSet_le measurable_const hm_n
    · simp [hle]
  have hm : MeasurableSet {q : (Fin 3 → ℂ) × Ω | MinorGoodRaw q.1 q.2} :=
    hm_inj.inter (hm_ne.inter hm_sum)
  have hfiber : ∀ᵐ z : Fin 3 → ℂ ∂volume, ∀ᵐ ω ∂P, MinorGoodRaw z ω := by
    filter_upwards [ae_fin3_injective_and_not_atom μ] with z ⟨hz_inj, hz_no_atom⟩
    have hne_ae : ∀ᵐ ω ∂P, ∀ i : Fin 3, ∀ k : ℕ, Z k ω ≠ z i := by
      rw [ae_all_iff]
      intro i
      rw [ae_all_iff]
      intro k
      have hmap_k : Measure.map (Z k) P = μ := (hident k).map_eq.trans hlaw
      rw [ae_iff]
      have hpre : {ω : Ω | ¬ Z k ω ≠ z i} = Z k ⁻¹' {z i} := by ext ω; simp
      rw [hpre, ← Measure.map_apply (hZ k) (measurableSet_singleton _), hmap_k, hz_no_atom i]
    have hbound := ae_eventually_norm_invSub_gt_sqrt_three hZ hindep hident hlaw hinf hz_inj
    filter_upwards [hne_ae, hbound] with ω hne hbd
    exact ⟨hz_inj, hne, hbd⟩
  have hcomm := (Measure.ae_ae_comm hm).mp hfiber
  filter_upwards [hcomm] with ω hω
  filter_upwards [hω] with z ⟨hz_inj, hne, n₀, hn₀⟩
  refine ⟨hz_inj, hne, n₀, fun n hn ↦ ?_⟩
  obtain ⟨i, hi⟩ := hn₀ n hn
  refine ⟨i, ?_⟩
  rw [logDerivRand_eq_sum Z n ω fun k _ ↦ (hne i k).symm]
  exact hi

/-- Extended-norm Riemann sphere formulation of the generic anti-concentration lower bound on
`extNormLogDeriv (randPoly Z n ω)` at Lebesgue-almost every triplet `z : Fin 3 → ℂ`. -/
theorem ae_minor_extNormLogDeriv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℂ} [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℂ}
    (hZ : ∀ k, Measurable (Z k)) (hindep : iIndepFun Z P)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hlaw : Measure.map (Z 0) P = μ)
    (hinf : ¬ μ.support.Finite) :
    ∀ᵐ ω ∂P, ∀ᵐ z : Fin 3 → ℂ ∂volume,
      ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∃ i : Fin 3, 1 ≤ extNormLogDeriv (randPoly Z n ω) ((z i : ℂ) : OnePoint ℂ) := by
  filter_upwards [ae_minor_logDerivRand hZ hindep hident hlaw hinf] with ω hω
  filter_upwards [hω] with z ⟨_, hne, n₀, hn₀⟩
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨i, hi⟩ := hn₀ n hn
  refine ⟨i, ?_⟩
  have hP_ne : (randPoly Z n ω).eval (z i) ≠ 0 := by
    rw [eval_randPoly, Finset.prod_ne_zero_iff]
    intro k _
    exact sub_ne_zero.mpr (hne i k).symm
  rw [extNormLogDeriv_coe, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hP_ne]
  have hld : logDerivPoly (randPoly Z n ω) (z i) = logDerivRand Z n ω (z i) := by
    rw [logDerivPoly_apply, logDerivRand_def]
  rw [hld, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hi

/-! ### 2. SLLN for `negLogOnePoint (u • ·)` and Fubini transport -/

private theorem ae_tendsto_lintegral_rootEmpiricalMeasure_negLogOnePoint_of_null
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℂ} {Z : ℕ → Ω → ℂ} (hZ : ∀ k, Measurable (Z k))
    (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) P)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hlaw : Measure.map (Z 0) P = μ)
    {u : GL (Fin 2) ℂ}
    (hnull : μ {z : ℂ | u • (z : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ)} = 0) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ ∫⁻ z, negLogOnePoint (u • (z : OnePoint ℂ))
        ∂(rootEmpiricalMeasure Z n ω : Measure ℂ))
      atTop (𝓝 (∫⁻ z, negLogOnePoint (u • (z : OnePoint ℂ)) ∂μ)) := by
  let g : ℂ → ℝ≥0∞ := fun z ↦ negLogOnePoint (u • (z : OnePoint ℂ))
  let f : ℂ → ℝ := fun z ↦ (g z).toReal
  have hg_cont : Continuous g :=
    continuous_negLogOnePoint.comp ((continuous_const_smul u).comp OnePoint.continuous_coe)
  have hf_meas : Measurable f := ENNReal.measurable_toReal.comp hg_cont.measurable
  have hzero_closed : IsClosed {z : ℂ | u • (z : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ)} :=
    isClosed_singleton.preimage ((continuous_const_smul u).comp OnePoint.continuous_coe)
  have hμ_ae : ∀ᵐ z ∂μ, g z = ENNReal.ofReal (f z) := by
    have hne : ∀ᵐ z : ℂ ∂μ, u • (z : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ) := by
      rw [ae_iff]
      simpa only [not_not] using hnull
    filter_upwards [hne] with z hz
    exact (ENNReal.ofReal_toReal (negLogOnePoint_lt_top_iff.mpr hz).ne).symm
  have hI_eq : (∫⁻ z, g z ∂μ) = ∫⁻ ω, ENNReal.ofReal (f (Z 0 ω)) ∂P := by
    have hm_of : Measurable fun z : ℂ ↦ ENNReal.ofReal (f z) :=
      ENNReal.measurable_ofReal.comp hf_meas
    rw [lintegral_congr_ae hμ_ae, ← hlaw, lintegral_map hm_of (hZ 0)]
  have hae_ne : ∀ᵐ ω ∂P, ∀ k : ℕ, u • (Z k ω : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ) := by
    rw [ae_all_iff]
    intro k
    have hmap_k : Measure.map (Z k) P = μ := (hident k).map_eq.trans hlaw
    rw [ae_iff]
    have hpre : {ω : Ω | ¬ u • (Z k ω : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ)} =
        Z k ⁻¹' {z : ℂ | u • (z : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ)} := by
      ext ω; simp
    rw [hpre, ← Measure.map_apply (hZ k) hzero_closed.measurableSet, hmap_k, hnull]
  have hemp_eq : ∀ {ω : Ω}, (∀ k : ℕ, u • (Z k ω : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ)) →
      ∀ {n : ℕ}, 1 ≤ n →
        (∫⁻ z, g z ∂(rootEmpiricalMeasure Z n ω : Measure ℂ)) =
          ENNReal.ofReal ((∑ k ∈ Finset.range n, f (Z k ω)) / n) := by
    intro ω hω n hn
    rw [lintegral_rootEmpiricalMeasure Z hn ω g]
    have hterm : ∀ k ∈ Finset.range n, g (Z k ω) = ENNReal.ofReal (f (Z k ω)) := fun k _ ↦
      (ENNReal.ofReal_toReal (negLogOnePoint_lt_top_iff.mpr (hω k)).ne).symm
    rw [Finset.sum_congr rfl hterm,
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_inv_of_pos hn_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le), inv_mul_eq_div]
  by_cases htop : (∫⁻ z, g z ∂μ) = ⊤
  · have hneg_ne_top : ∫⁻ ω, ENNReal.ofReal (-f (Z 0 ω)) ∂P ≠ ⊤ := by
      have h0 : (fun ω ↦ ENNReal.ofReal (-f (Z 0 ω))) = fun _ ↦ 0 := by
        ext ω
        exact ENNReal.ofReal_of_nonpos (neg_nonpos.mpr ENNReal.toReal_nonneg)
      rw [h0, lintegral_zero]
      exact ENNReal.zero_ne_top
    have hsl := TauCeti.Probability.strong_law_ae_real_of_lintegral_eq_top
      (fun k ω ↦ f (Z k ω))
      (fun i j hij ↦ (hindep hij).comp hf_meas hf_meas)
      (fun i ↦ (hident i).comp hf_meas) hneg_ne_top (hI_eq ▸ htop)
    filter_upwards [hae_ne, hsl] with ω hω_ne hω_lim
    rw [htop, ENNReal.tendsto_nhds_top_iff_nnreal]
    intro M
    have hev : ∀ᶠ n : ℕ in atTop, (M : ℝ) < (∑ k ∈ Finset.range n, f (Z k ω)) / n :=
      hω_lim.eventually (Filter.Ioi_mem_atTop (M : ℝ))
    filter_upwards [Filter.Ici_mem_atTop 1, hev] with n hn1 hM
    rw [hemp_eq hω_ne hn1, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt M.coe_nonneg hM)).mpr hM
  · have hX0_int : Integrable (fun ω ↦ f (Z 0 ω)) P := by
      refine ⟨(hf_meas.comp (hZ 0)).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hlen : (∫⁻ ω, ‖f (Z 0 ω)‖ₑ ∂P) = ∫⁻ ω, ENNReal.ofReal (f (Z 0 ω)) ∂P := by
        refine lintegral_congr fun ω ↦ ?_
        rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg]
      rw [hlen, ← hI_eq]
      exact lt_top_iff_ne_top.mpr htop
    have hsl := ProbabilityTheory.strong_law_ae_real (fun k ω ↦ f (Z k ω)) hX0_int
      (fun i j hij ↦ (hindep hij).comp hf_meas hf_meas)
      (fun i ↦ (hident i).comp hf_meas)
    have hmean_eq : ENNReal.ofReal (∫ ω, f (Z 0 ω) ∂P) = ∫⁻ z, g z ∂μ := by
      rw [ofReal_integral_eq_lintegral_ofReal hX0_int
        (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg), hI_eq]
    filter_upwards [hae_ne, hsl] with ω hω_ne hω_lim
    have hlim : Tendsto
        (fun n : ℕ ↦ ENNReal.ofReal ((∑ k ∈ Finset.range n, f (Z k ω)) / n))
        atTop (𝓝 (ENNReal.ofReal (∫ ω, f (Z 0 ω) ∂P))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hω_lim
    rw [hmean_eq] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.Ici_mem_atTop 1] with n hn1
    exact (hemp_eq hω_ne hn1).symm

/-- Strong law of large numbers for `z ↦ negLogOnePoint (u • (z : OnePoint ℂ))` for a fixed
Möbius transformation `u` satisfying `u 0 0 ≠ 0` and `μ {mobiusInvZero u} = 0` (covering both
finite and infinite `μ`-expectation). -/
theorem ae_tendsto_lintegral_rootEmpiricalMeasure_negLogOnePoint_of_ne_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℂ} {Z : ℕ → Ω → ℂ} (hZ : ∀ k, Measurable (Z k))
    (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) P)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hlaw : Measure.map (Z 0) P = μ)
    {u : GL (Fin 2) ℂ} (h00 : (u : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ≠ 0)
    (hμ : μ {mobiusInvZero u} = 0) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ ∫⁻ z, negLogOnePoint (u • (z : OnePoint ℂ))
        ∂(rootEmpiricalMeasure Z n ω : Measure ℂ))
      atTop (𝓝 (∫⁻ z, negLogOnePoint (u • (z : OnePoint ℂ)) ∂μ)) := by
  have hset : {z : ℂ | u • (z : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ)} = {mobiusInvZero u} := by
    ext z
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, smul_eq_iff_eq_inv_smul,
      inv_smul_zero_eq_coe_of_ne_zero h00, OnePoint.coe_eq_coe]
  exact ae_tendsto_lintegral_rootEmpiricalMeasure_negLogOnePoint_of_null hZ hindep hident hlaw
    (hset ▸ hμ)

/-- Strong law of large numbers for `z ↦ negLogOnePoint (u • (z : OnePoint ℂ))` whenever the
`μ`-expectation is finite (which automatically forces `μ` to put zero mass on `u⁻¹(0)`). -/
theorem ae_tendsto_lintegral_rootEmpiricalMeasure_negLogOnePoint_of_lt_top
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℂ} {Z : ℕ → Ω → ℂ} (hZ : ∀ k, Measurable (Z k))
    (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) P)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hlaw : Measure.map (Z 0) P = μ)
    {u : GL (Fin 2) ℂ}
    (hfin : ∫⁻ z, negLogOnePoint (u • (z : OnePoint ℂ)) ∂μ < ⊤) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ ∫⁻ z, negLogOnePoint (u • (z : OnePoint ℂ))
        ∂(rootEmpiricalMeasure Z n ω : Measure ℂ))
      atTop (𝓝 (∫⁻ z, negLogOnePoint (u • (z : OnePoint ℂ)) ∂μ)) := by
  have hnull : μ {z : ℂ | u • (z : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ)} = 0 := by
    have hclosed : IsClosed {z : ℂ | u • (z : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ)} :=
      isClosed_singleton.preimage ((continuous_const_smul u).comp OnePoint.continuous_coe)
    by_contra hne
    have htop : ⊤ ≤ ∫⁻ z, negLogOnePoint (u • (z : OnePoint ℂ)) ∂μ := calc
      ⊤ = ⊤ * μ {z : ℂ | u • (z : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ)} :=
        (ENNReal.top_mul hne).symm
      _ = ∫⁻ _ in {z : ℂ | u • (z : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ)}, (⊤ : ℝ≥0∞) ∂μ := by
        simp
      _ ≤ ∫⁻ z in {z : ℂ | u • (z : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ)},
          negLogOnePoint (u • (z : OnePoint ℂ)) ∂μ := by
        refine setLIntegral_mono' hclosed.measurableSet fun z hz ↦ ?_
        have hzu : u • (z : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := hz
        simp [hzu]
      _ ≤ ∫⁻ z, negLogOnePoint (u • (z : OnePoint ℂ)) ∂μ := setLIntegral_le_lintegral _ _
    exact not_top_lt (htop.trans_lt hfin)
  exact ae_tendsto_lintegral_rootEmpiricalMeasure_negLogOnePoint_of_null hZ hindep hident hlaw hnull

private theorem ennreal_tendsto_iff_forall_min_toReal (a : ℕ → ℝ≥0∞) (b : ℝ≥0∞) :
    Tendsto a atTop (𝓝 b) ↔
      ∀ M : ℕ, Tendsto (fun n ↦ (min (a n) (M : ℝ≥0∞)).toReal) atTop
        (𝓝 (min b (M : ℝ≥0∞)).toReal) := by
  constructor
  · intro h M
    have hmin : Tendsto (fun n ↦ min (a n) (M : ℝ≥0∞)) atTop (𝓝 (min b (M : ℝ≥0∞))) :=
      h.min tendsto_const_nhds
    have hne : min b (M : ℝ≥0∞) ≠ ⊤ :=
      (lt_of_le_of_lt (min_le_right _ _) (ENNReal.natCast_lt_top M)).ne
    exact (ENNReal.continuousAt_toReal hne).tendsto.comp hmin
  · intro h
    rw [tendsto_order]
    refine ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
    · have hl_lt : l < ⊤ := lt_of_lt_of_le hl le_top
      obtain ⟨M, hM⟩ := exists_nat_gt l.toReal
      have hlM : l < (M : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_toReal hl_lt.ne, ← ENNReal.ofReal_natCast]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hM)).mpr hM
      have hl_min : l < min b (M : ℝ≥0∞) := lt_min hl hlM
      have hmin_lt : min b (M : ℝ≥0∞) < ⊤ :=
        lt_of_le_of_lt (min_le_right _ _) (ENNReal.natCast_lt_top M)
      have hl_real : l.toReal < (min b (M : ℝ≥0∞)).toReal :=
        (ENNReal.toReal_lt_toReal hl_lt.ne hmin_lt.ne).mpr hl_min
      filter_upwards [(h M).eventually (lt_mem_nhds hl_real)] with n hn
      have hmin_an_lt : min (a n) (M : ℝ≥0∞) < ⊤ :=
        lt_of_le_of_lt (min_le_right _ _) (ENNReal.natCast_lt_top M)
      have hlt_min : l < min (a n) (M : ℝ≥0∞) :=
        (ENNReal.toReal_lt_toReal hl_lt.ne hmin_an_lt.ne).mp hn
      exact lt_of_lt_of_le hlt_min (min_le_left _ _)
    · have hb_lt : b < ⊤ := lt_of_lt_of_le hu le_top
      obtain ⟨M, hM⟩ := exists_nat_gt b.toReal
      have hbM : b < (M : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_toReal hb_lt.ne, ← ENNReal.ofReal_natCast]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hM)).mpr hM
      have hb_eq : min b (M : ℝ≥0∞) = b := min_eq_left hbM.le
      have hmin_u : min u (M : ℝ≥0∞) < ⊤ :=
        lt_of_le_of_lt (min_le_right _ _) (ENNReal.natCast_lt_top M)
      have hb_lt_min : b < min u (M : ℝ≥0∞) := lt_min hu hbM
      have hb_real : (min b (M : ℝ≥0∞)).toReal < (min u (M : ℝ≥0∞)).toReal := by
        rw [hb_eq]
        exact (ENNReal.toReal_lt_toReal hb_lt.ne hmin_u.ne).mpr hb_lt_min
      filter_upwards [(h M).eventually (gt_mem_nhds hb_real)] with n hn
      have hmin_an_lt : min (a n) (M : ℝ≥0∞) < ⊤ :=
        lt_of_le_of_lt (min_le_right _ _) (ENNReal.natCast_lt_top M)
      have hlt_uM : min (a n) (M : ℝ≥0∞) < min u (M : ℝ≥0∞) :=
        (ENNReal.toReal_lt_toReal hmin_an_lt.ne hmin_u.ne).mp hn
      have hlt_M : min (a n) (M : ℝ≥0∞) < (M : ℝ≥0∞) :=
        lt_of_lt_of_le hlt_uM (min_le_right _ _)
      have han_lt_M : a n < (M : ℝ≥0∞) := by
        by_contra hnot
        rw [not_lt] at hnot
        rw [min_eq_right hnot] at hlt_M
        exact lt_irrefl _ hlt_M
      rw [min_eq_left han_lt_M.le] at hlt_uM
      exact lt_of_lt_of_le hlt_uM (min_le_left _ _)

/-- **Joint Fubini SLLN**: almost surely with respect to `P`, for `mobiusMeasure`-almost every
Möbius transformation `u : GL (Fin 2) ℂ`, the empirical means
`∫⁻ z, negLogOnePoint (u • z) d(rootEmpiricalMeasure Z n ω)` converge in `[0, ∞]` to
`∫⁻ z, negLogOnePoint (u • z) dμ`. -/
theorem ae_tendsto_lintegral_rootEmpiricalMeasure_negLogOnePoint
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℂ} [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℂ} (hZ : ∀ k, Measurable (Z k))
    (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) P)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hlaw : Measure.map (Z 0) P = μ) :
    ∀ᵐ ω ∂P, ∀ᵐ u ∂mobiusMeasure, Tendsto
      (fun n ↦ ∫⁻ z, negLogOnePoint (u • (z : OnePoint ℂ))
        ∂(rootEmpiricalMeasure Z n ω : Measure ℂ))
      atTop (𝓝 (∫⁻ z, negLogOnePoint (u • (z : OnePoint ℂ)) ∂μ)) := by
  let _ : SecondCountableTopology (GL (Fin 2) ℂ) :=
    (IsOpenUnits.isOpenEmbedding_unitsVal
      (M := Matrix (Fin 2) (Fin 2) ℂ)).isInducing.secondCountableTopology
  let a : ℕ → Ω × GL (Fin 2) ℂ → ℝ≥0∞ := fun n q ↦
    ∫⁻ z, negLogOnePoint (q.2 • (z : OnePoint ℂ)) ∂(rootEmpiricalMeasure Z n q.1 : Measure ℂ)
  let b : Ω × GL (Fin 2) ℂ → ℝ≥0∞ := fun q ↦
    ∫⁻ z, negLogOnePoint (q.2 • (z : OnePoint ℂ)) ∂μ
  have ha_meas : ∀ n : ℕ, Measurable (a n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have ha0 : a 0 = fun q : Ω × GL (Fin 2) ℂ ↦
          negLogOnePoint (q.2 • ((0 : ℂ) : OnePoint ℂ)) := by
        ext q
        simp [a]
      rw [ha0]
      exact measurable_negLogOnePoint_smul.comp (measurable_snd.prodMk measurable_const)
    · have hn1 : 1 ≤ n := hn
      have han : a n = fun q : Ω × GL (Fin 2) ℂ ↦
          (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range n, negLogOnePoint (q.2 • (Z k q.1 : OnePoint ℂ)) := by
        ext q
        dsimp only [a]
        exact lintegral_rootEmpiricalMeasure Z hn1 q.1
          (fun z ↦ negLogOnePoint (q.2 • (z : OnePoint ℂ)))
      rw [han]
      refine measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ ?_)
      exact measurable_negLogOnePoint_smul.comp
        (measurable_snd.prodMk
          (OnePoint.continuous_coe.measurable.comp ((hZ k).comp measurable_fst)))
  have hb_meas : Measurable b := by
    let b' : GL (Fin 2) ℂ → ℝ≥0∞ := fun u ↦
      ∫⁻ z : ℂ, negLogOnePoint (u • (z : OnePoint ℂ)) ∂μ
    have hb'_meas : Measurable b' := by
      let f_prod : GL (Fin 2) ℂ × ℂ → GL (Fin 2) ℂ × OnePoint ℂ :=
        fun p ↦ (p.1, (p.2 : OnePoint ℂ))
      have hf_prod : Measurable f_prod :=
        measurable_fst.prodMk (OnePoint.continuous_coe.measurable.comp measurable_snd)
      exact (measurable_negLogOnePoint_smul.comp hf_prod).lintegral_prod_right'
    exact hb'_meas.comp measurable_snd
  have hm_set : MeasurableSet {q : Ω × GL (Fin 2) ℂ | Tendsto (fun n ↦ a n q) atTop (𝓝 (b q))} := by
    have heq : {q : Ω × GL (Fin 2) ℂ | Tendsto (fun n ↦ a n q) atTop (𝓝 (b q))} =
        ⋂ M : ℕ, {q : Ω × GL (Fin 2) ℂ |
          Tendsto (fun n ↦ (min (a n q) (M : ℝ≥0∞)).toReal) atTop
            (𝓝 (min (b q) (M : ℝ≥0∞)).toReal)} := by
      ext q
      simp [ennreal_tendsto_iff_forall_min_toReal]
    rw [heq]
    refine MeasurableSet.iInter fun M ↦ ?_
    exact MeasureTheory.measurableSet_tendsto_fun
      (fun n ↦ ENNReal.measurable_toReal.comp ((ha_meas n).min measurable_const))
      (ENNReal.measurable_toReal.comp (hb_meas.min measurable_const))
  have hcount : Set.Countable {w : ℂ | 0 < μ {w}} := by
    simpa only [id_eq, Set.ofPred_eq_eq_singleton] using
      Measure.countable_meas_level_set_pos (μ := μ) measurable_id
  have hA_null : (volume : Measure ℂ) {w : ℂ | 0 < μ {w}} = 0 :=
    hcount.measure_zero volume
  have hae_not_atom : ∀ᵐ u ∂mobiusMeasure, μ {mobiusInvZero u} = 0 := by
    have hpre : mobiusMeasure {u : GL (Fin 2) ℂ | μ {mobiusInvZero u} ≠ 0} = 0 := by
      simpa [Set.preimage, pos_iff_ne_zero] using
        quasiMeasurePreserving_mobiusInvZero.preimage_null hA_null
    rw [ae_iff]
    simpa only [not_not] using hpre
  have hu_ae : ∀ᵐ u ∂mobiusMeasure, ∀ᵐ ω ∂P, Tendsto (fun n ↦ a n (ω, u)) atTop (𝓝 (b (ω, u))) := by
    filter_upwards [ae_mobiusMeasure_entry00_ne_zero, hae_not_atom] with u h00 hμ
    exact ae_tendsto_lintegral_rootEmpiricalMeasure_negLogOnePoint_of_ne_zero
      hZ hindep hident hlaw h00 hμ
  exact (Measure.ae_ae_comm hm_set).mpr hu_ae

/-! ### 3. Cluster-value inequality on the Riemann sphere -/

private theorem le_of_tendsto_of_tendsto_of_frequently {f g : ℕ → ℝ} {a b : ℝ}
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b))
    (hfg : ∃ᶠ k in atTop, f k ≤ g k) : a ≤ b := by
  by_contra! hlt
  have h1 : ∀ᶠ k in atTop, (a + b) / 2 < f k := hf.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ k in atTop, g k < (a + b) / 2 := hg.eventually (gt_mem_nhds (by linarith))
  obtain ⟨k, hle, hfk, hgk⟩ := (hfg.and_eventually (h1.and h2)).exists
  linarith

private theorem quasiMeasurePreserving_mobiusInvZero_triple :
    QuasiMeasurePreserving
      (fun q : GL (Fin 2) ℂ × (GL (Fin 2) ℂ × GL (Fin 2) ℂ) ↦
        (![mobiusInvZero q.1, mobiusInvZero q.2.1, mobiusInvZero q.2.2] : Fin 3 → ℂ))
      (mobiusMeasure.prod (mobiusMeasure.prod mobiusMeasure))
      (volume : Measure (Fin 3 → ℂ)) := by
  let e₀ : (Fin 3 → ℂ) ≃ᵐ ℂ × (Fin 2 → ℂ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℂ) 0
  let e₁ : (Fin 2 → ℂ) ≃ᵐ ℂ × ℂ := @MeasurableEquiv.finTwoArrow ℂ _
  let e : (Fin 3 → ℂ) ≃ᵐ ℂ × (ℂ × ℂ) := e₀.trans ((MeasurableEquiv.refl ℂ).prodCongr e₁)
  have he₀ : MeasurePreserving e₀ (volume : Measure (Fin 3 → ℂ))
      ((volume : Measure ℂ).prod (volume : Measure (Fin 2 → ℂ))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℂ) 0
  have he₁ : MeasurePreserving e₁ (volume : Measure (Fin 2 → ℂ))
      ((volume : Measure ℂ).prod (volume : Measure ℂ)) :=
    volume_preserving_finTwoArrow ℂ
  have he : MeasurePreserving e (volume : Measure (Fin 3 → ℂ))
      ((volume : Measure ℂ).prod ((volume : Measure ℂ).prod (volume : Measure ℂ))) :=
    ((MeasurePreserving.id (volume : Measure ℂ)).prod he₁).comp he₀
  have hqmp_prod : QuasiMeasurePreserving
      (Prod.map mobiusInvZero (Prod.map mobiusInvZero mobiusInvZero))
      (mobiusMeasure.prod (mobiusMeasure.prod mobiusMeasure))
      ((volume : Measure ℂ).prod ((volume : Measure ℂ).prod (volume : Measure ℂ))) :=
    quasiMeasurePreserving_mobiusInvZero.prodMap
      (quasiMeasurePreserving_mobiusInvZero.prodMap quasiMeasurePreserving_mobiusInvZero)
  have he_symm_apply : ∀ a b c : ℂ, e.symm (a, (b, c)) = ![a, b, c] := by
    intro a b c
    apply e.injective
    rw [e.apply_symm_apply]
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> rfl
  have hcomp : (fun q : GL (Fin 2) ℂ × (GL (Fin 2) ℂ × GL (Fin 2) ℂ) ↦
        (![mobiusInvZero q.1, mobiusInvZero q.2.1, mobiusInvZero q.2.2] : Fin 3 → ℂ)) =
      e.symm ∘ Prod.map mobiusInvZero (Prod.map mobiusInvZero mobiusInvZero) := by
    ext q i
    simp [Function.comp_apply, he_symm_apply]
  rw [hcomp]
  exact he.symm.quasiMeasurePreserving.comp hqmp_prod

private theorem mobius_triple_zero_imp_eq_zero {E : Set (GL (Fin 2) ℂ)}
    (hprod : (mobiusMeasure.prod (mobiusMeasure.prod mobiusMeasure)) (E ×ˢ (E ×ˢ E)) = 0) :
    mobiusMeasure E = 0 := by
  rw [Measure.prod_prod, Measure.prod_prod] at hprod
  rcases mul_eq_zero.mp hprod with h | h2
  · exact h
  · rcases mul_eq_zero.mp h2 with h | h <;> exact h

/-- **Cluster-value domination lemma on the Riemann sphere**: when `μ.support` is infinite,
almost surely with respect to `P`, every weak cluster point `η` of
`(toOnePointProb (critEmpiricalMeasure Z n ω))` on `OnePoint ℂ` satisfies
`∫⁻ p, negLogOnePoint (u • p) dη ≤ ∫⁻ z, negLogOnePoint (u • z) dμ` for `mobiusMeasure`-almost
every `u : GL (Fin 2) ℂ`. -/
theorem ae_forall_mapClusterPt_lintegral_negLogOnePoint_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℂ} [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℂ} (hZ : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hlaw : Measure.map (Z 0) P = μ) (hinf : ¬ μ.support.Finite) :
    ∀ᵐ ω ∂P, ∀ η : ProbabilityMeasure (OnePoint ℂ),
      MapClusterPt η atTop (fun n ↦ toOnePointProb (critEmpiricalMeasure Z n ω)) →
        ∀ᵐ u ∂mobiusMeasure,
          ∫⁻ p, negLogOnePoint (u • p) ∂(η : Measure (OnePoint ℂ)) ≤
            ∫⁻ z : ℂ, negLogOnePoint (u • (z : OnePoint ℂ)) ∂μ := by
  let _ : SecondCountableTopology (GL (Fin 2) ℂ) :=
    (IsOpenUnits.isOpenEmbedding_unitsVal
      (M := Matrix (Fin 2) (Fin 2) ℂ)).isInducing.secondCountableTopology
  have hequiv : OnePoint ℂ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])
  let _ : SecondCountableTopology (OnePoint ℂ) := hequiv.secondCountableTopology
  let _ : TopologicalSpace.PseudoMetrizableSpace (OnePoint ℂ) :=
    hequiv.isInducing.pseudoMetrizableSpace
  have hae_major := ae_iSup_logPos_logDeriv_isBigO_log hZ (fun _ _ hij ↦ hindep.indepFun hij) hident
  have hae_minor := ae_minor_logDerivRand hZ hindep hident hlaw hinf
  have hae_slln := ae_tendsto_lintegral_rootEmpiricalMeasure_negLogOnePoint
    hZ (fun _ _ hij ↦ hindep.indepFun hij) hident hlaw
  filter_upwards [hae_major, hae_minor, hae_slln] with ω hω_major hω_minor hω_slln
  let GoodSingle : GL (Fin 2) ℂ → Prop := fun u ↦
    (u : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ≠ 0 ∧
    ‖(u : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ≠ ‖(u : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ∧
    (0 < mobiusCircleRadius u ∧
      (∀ k : ℕ, Z k ω ∉ Metric.sphere (mobiusCircleCenter u) (mobiusCircleRadius u)) ∧
      (∀ n : ℕ, BddAbove (Set.range fun z : Metric.sphere (mobiusCircleCenter u)
          (mobiusCircleRadius u) ↦ ‖logDerivRand Z n ω z‖)) ∧
      (∃ C : ℝ, ∀ n ≥ 2,
        log⁺ (⨆ z : Metric.sphere (mobiusCircleCenter u) (mobiusCircleRadius u),
          ‖logDerivRand Z n ω z‖) ≤ C * Real.log n)) ∧
    Tendsto
      (fun n ↦ ∫⁻ z, negLogOnePoint (u • (z : OnePoint ℂ))
        ∂(rootEmpiricalMeasure Z n ω : Measure ℂ))
      atTop (𝓝 (∫⁻ z, negLogOnePoint (u • (z : OnePoint ℂ)) ∂μ))
  have hae_major_u : ∀ᵐ u ∂mobiusMeasure,
      0 < mobiusCircleRadius u ∧
      (∀ k : ℕ, Z k ω ∉ Metric.sphere (mobiusCircleCenter u) (mobiusCircleRadius u)) ∧
      (∀ n : ℕ, BddAbove (Set.range fun z : Metric.sphere (mobiusCircleCenter u)
          (mobiusCircleRadius u) ↦ ‖logDerivRand Z n ω z‖)) ∧
      (∃ C : ℝ, ∀ n ≥ 2,
        log⁺ (⨆ z : Metric.sphere (mobiusCircleCenter u) (mobiusCircleRadius u),
          ‖logDerivRand Z n ω z‖) ≤ C * Real.log n) := by
    filter_upwards [quasiMeasurePreserving_mobiusCircleParam.ae hω_major] with u hu
    rcases hu with ⟨hr, hsphere, hbdd, ⟨C, hC⟩, -, -⟩
    exact ⟨hr, hsphere, hbdd, C, fun n hn ↦ (hC n hn).2⟩
  have hae_good_single : ∀ᵐ u ∂mobiusMeasure, GoodSingle u := by
    filter_upwards [ae_mobiusMeasure_entry00_ne_zero, ae_mobiusMeasure_norm_ne,
      hae_major_u, hω_slln] with u h00 hnorm hmaj hslln
    exact ⟨h00, hnorm, hmaj, hslln⟩
  have hae_minor_u : ∀ᵐ q : GL (Fin 2) ℂ × (GL (Fin 2) ℂ × GL (Fin 2) ℂ)
      ∂(mobiusMeasure.prod (mobiusMeasure.prod mobiusMeasure)),
      (∀ i : Fin 3, ∀ k : ℕ,
        Z k ω ≠ (![mobiusInvZero q.1, mobiusInvZero q.2.1, mobiusInvZero q.2.2] : Fin 3 → ℂ) i) ∧
      (∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ i : Fin 3,
        1 ≤ ‖logDerivRand Z n ω
          ((![mobiusInvZero q.1, mobiusInvZero q.2.1, mobiusInvZero q.2.2] : Fin 3 → ℂ) i)‖) := by
    filter_upwards [quasiMeasurePreserving_mobiusInvZero_triple.ae hω_minor] with q hq
    exact ⟨hq.2.1, hq.2.2⟩
  have hae_good_triple : ∀ᵐ q : GL (Fin 2) ℂ × (GL (Fin 2) ℂ × GL (Fin 2) ℂ)
      ∂(mobiusMeasure.prod (mobiusMeasure.prod mobiusMeasure)),
      GoodSingle q.1 ∧ GoodSingle q.2.1 ∧ GoodSingle q.2.2 ∧
      (∀ i : Fin 3, ∀ k : ℕ,
        Z k ω ≠ (![mobiusInvZero q.1, mobiusInvZero q.2.1, mobiusInvZero q.2.2] : Fin 3 → ℂ) i) ∧
      (∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ i : Fin 3,
        1 ≤ ‖logDerivRand Z n ω
          ((![mobiusInvZero q.1, mobiusInvZero q.2.1, mobiusInvZero q.2.2] : Fin 3 → ℂ) i)‖) := by
    have hg1 := (Measure.quasiMeasurePreserving_fst (μ := mobiusMeasure)
      (ν := mobiusMeasure.prod mobiusMeasure)).ae hae_good_single
    have hg2 := ((Measure.quasiMeasurePreserving_fst (μ := mobiusMeasure)
      (ν := mobiusMeasure)).comp (Measure.quasiMeasurePreserving_snd (μ := mobiusMeasure)
      (ν := mobiusMeasure.prod mobiusMeasure))).ae hae_good_single
    have hg3 := ((Measure.quasiMeasurePreserving_snd (μ := mobiusMeasure)
      (ν := mobiusMeasure)).comp (Measure.quasiMeasurePreserving_snd (μ := mobiusMeasure)
      (ν := mobiusMeasure.prod mobiusMeasure))).ae hae_good_single
    filter_upwards [hg1, hg2, hg3, hae_minor_u] with q h1 h2 h3 hm
    exact ⟨h1, h2, h3, hm.1, hm.2⟩
  intro η hη
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hη.tendsto_subseq
  let E : Set (GL (Fin 2) ℂ) :=
    {u : GL (Fin 2) ℂ |
      ∫⁻ z : ℂ, negLogOnePoint (u • (z : OnePoint ℂ)) ∂μ <
        ∫⁻ p : OnePoint ℂ, negLogOnePoint (u • p) ∂(η : Measure (OnePoint ℂ))}
  have hEEE_null : (mobiusMeasure.prod (mobiusMeasure.prod mobiusMeasure)) (E ×ˢ (E ×ˢ E)) = 0 := by
    refine measure_mono_null (fun q hq ↦ ?_) (ae_iff.mp hae_good_triple)
    rcases hq with ⟨hqE1, hqE2, hqE3⟩
    intro hgood
    rcases hgood with ⟨hg1, hg2, hg3, hne_z, n₀, hn₀⟩
    let U : Fin 3 → GL (Fin 2) ℂ := ![q.1, q.2.1, q.2.2]
    have hU_E : ∀ i : Fin 3, U i ∈ E := fun i ↦ by fin_cases i <;> assumption
    have hU_good : ∀ i : Fin 3, GoodSingle (U i) := fun i ↦ by fin_cases i <;> assumption
    have hphi_large : ∃ k₀ : ℕ, ∀ k ≥ k₀, max n₀ 2 ≤ φ k := by
      have ht := (hφ_mono.tendsto_atTop).eventually (Filter.Ici_mem_atTop (max n₀ 2))
      rwa [Filter.eventually_atTop] at ht
    obtain ⟨k₀, hk₀⟩ := hphi_large
    have hex_i : ∀ k : ℕ, ∃ i : Fin 3,
        n₀ ≤ φ k → 1 ≤ ‖logDerivRand Z (φ k) ω (mobiusInvZero (U i))‖ := by
      intro k
      by_cases hkn : n₀ ≤ φ k
      · obtain ⟨i, hi⟩ := hn₀ (φ k) hkn
        refine ⟨i, fun _ ↦ ?_⟩
        fin_cases i <;> simpa [U] using hi
      · exact ⟨0, fun h ↦ absurd h hkn⟩
    choose idx hidx using hex_i
    obtain ⟨i₀, hi₀_inf⟩ := Finite.exists_infinite_fiber idx
    let u := U i₀
    let a₀ := mobiusInvZero u
    rcases hU_good i₀ with ⟨hu00, hunorm, ⟨_, hsphere, hbdd, C, hC⟩, huslln⟩
    have ha₀_smul : u⁻¹ • ((0 : ℂ) : OnePoint ℂ) = (a₀ : OnePoint ℂ) :=
      inv_smul_zero_eq_coe_of_ne_zero hu00
    have hne_a₀ : ∀ m : ℕ, Z m ω ≠ a₀ := fun m ↦ by
      fin_cases i₀
      · simpa [U, u, a₀] using hne_z 0 m
      · simpa [U, u, a₀] using hne_z 1 m
      · simpa [U, u, a₀] using hne_z 2 m
    have hI_lt : (∫⁻ z : ℂ, negLogOnePoint (u • (z : OnePoint ℂ)) ∂μ) < ⊤ :=
      lt_of_lt_of_le (hU_E i₀) le_top
    have hfreq : ∃ᶠ k in atTop,
        2 ≤ φ k ∧ 1 ≤ ‖logDerivRand Z (φ k) ω a₀‖ := by
      rw [Filter.frequently_atTop]
      intro K
      obtain ⟨k, hk_mem, hk_gt⟩ := (Set.infinite_coe_iff.mp hi₀_inf).exists_gt (max K k₀)
      have hkk₀ : k₀ ≤ k := (le_max_right K k₀).trans hk_gt.le
      have hkK : K ≤ k := (le_max_left K k₀).trans hk_gt.le
      have hge := hk₀ k hkk₀
      refine ⟨k, hkK, (le_max_right n₀ 2).trans hge, ?_⟩
      have hidx_eq : idx k = i₀ := hk_mem
      have h := hidx k ((le_max_left n₀ 2).trans hge)
      rwa [hidx_eq] at h
    have htrunc_le : ∀ M : ℕ,
        ∫ x, negLogOnePointTruncContinuousMap (M : ℝ≥0) (u • x) ∂(η : Measure (OnePoint ℂ)) ≤
          (∫⁻ z : ℂ, negLogOnePoint (u • (z : OnePoint ℂ)) ∂μ).toReal := by
      intro M
      let ψ : C(OnePoint ℂ, ℝ) :=
        (negLogOnePointTruncContinuousMap (M : ℝ≥0)).comp
          ⟨fun p : OnePoint ℂ ↦ u • p, continuous_const_smul u⟩
      have hbound_k : ∀ {k : ℕ}, 2 ≤ φ k → 1 ≤ ‖logDerivRand Z (φ k) ω a₀‖ →
          (((φ k : ℝ) - 1) / (φ k : ℝ)) *
            ∫ x, ψ x ∂(toOnePointProb (critEmpiricalMeasure Z (φ k) ω) : Measure (OnePoint ℂ)) ≤
          (∫⁻ z, negLogOnePoint (u • (z : OnePoint ℂ))
              ∂(rootEmpiricalMeasure Z (φ k) ω : Measure ℂ)).toReal +
            C * Real.log (φ k) / (φ k : ℝ) := by
        intro k h2 h1
        set n := φ k
        have hn1 : 1 ≤ n := by omega
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
        have hPa : (randPoly Z n ω).eval a₀ ≠ 0 := by
          rw [eval_randPoly, Finset.prod_ne_zero_iff]
          intro m _
          exact sub_ne_zero.mpr (hne_a₀ m).symm
        have hld_ne : logDerivRand Z n ω a₀ ≠ 0 :=
          norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one h1)
        have hPda : (randPoly Z n ω).derivative.eval a₀ ≠ 0 := by
          rw [logDerivRand_def, div_ne_zero_iff] at hld_ne
          exact hld_ne.1
        have hj := jensen_logDeriv_ereal_le (randPoly Z n ω) u a₀ ha₀_smul hPa hPda
        have hsup_le : circleSupLogDeriv (randPoly Z n ω) u ≤
            ENNReal.ofReal (⨆ z : Metric.sphere (mobiusCircleCenter u) (mobiusCircleRadius u),
              ‖logDerivRand Z n ω z‖) := by
          rw [circleSupLogDeriv_def]
          refine iSup_le fun w ↦ ?_
          obtain ⟨z, hz, hwz⟩ := inv_smul_unitCircle_mem_sphere hunorm w.2
          have hPz : (randPoly Z n ω).eval z ≠ 0 := by
            rw [eval_randPoly, Finset.prod_ne_zero_iff]
            intro m _
            exact sub_ne_zero.mpr fun heq ↦ hsphere m (heq ▸ hz)
          rw [hwz, extNormLogDeriv_coe, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hPz,
            logDerivPoly_apply, ← logDerivRand_def]
          exact ENNReal.ofReal_le_ofReal (le_ciSup (hbdd n) ⟨z, hz⟩)
        have hlog_sup : ENNReal.log (circleSupLogDeriv (randPoly Z n ω) u) ≤
            (C * Real.log n : EReal) := by
          set S := ⨆ z : Metric.sphere (mobiusCircleCenter u) (mobiusCircleRadius u),
            ‖logDerivRand Z n ω z‖
          have h1' : ENNReal.log (circleSupLogDeriv (randPoly Z n ω) u) ≤
              ENNReal.log (ENNReal.ofReal S) := ENNReal.log_le_log hsup_le
          have h2' : ENNReal.log (ENNReal.ofReal S) ≤ (Real.posLog S : EReal) := by
            rw [ENNReal.log_ofReal]
            split_ifs with hS0
            · exact bot_le
            · exact EReal.coe_le_coe_iff.mpr (le_max_right 0 (Real.log S))
          exact (h1'.trans h2').trans (EReal.coe_le_coe_iff.mpr (hC n h2))
        have hlog_deriv : 0 ≤ Real.log ‖logDerivPoly (randPoly Z n ω) a₀‖ := by
          rw [logDerivPoly_apply, ← logDerivRand_def]
          exact Real.log_nonneg h1
        have hj_real :
            ((randPoly Z n ω).derivative.roots.map fun ρ : ℂ ↦
                (negLogOnePoint (u • (ρ : OnePoint ℂ))).toReal).sum -
              ((randPoly Z n ω).roots.map fun ζ : ℂ ↦
                (negLogOnePoint (u • (ζ : OnePoint ℂ))).toReal).sum ≤
              C * Real.log n := by
          have hrhs : ENNReal.log (circleSupLogDeriv (randPoly Z n ω) u) -
              (Real.log ‖logDerivPoly (randPoly Z n ω) a₀‖ : EReal) ≤
              (C * Real.log n : EReal) := by
            calc ENNReal.log (circleSupLogDeriv (randPoly Z n ω) u) -
                  (Real.log ‖logDerivPoly (randPoly Z n ω) a₀‖ : EReal)
                ≤ (C * Real.log n : EReal) -
                    (Real.log ‖logDerivPoly (randPoly Z n ω) a₀‖ : EReal) :=
                  EReal.sub_le_sub hlog_sup le_rfl
              _ = ((C * Real.log n - Real.log ‖logDerivPoly (randPoly Z n ω) a₀‖ : ℝ) : EReal) :=
                  (EReal.coe_sub _ _).symm
              _ ≤ (C * Real.log n : EReal) := EReal.coe_le_coe_iff.mpr (by linarith)
          exact EReal.coe_le_coe_iff.mp (hj.trans hrhs)
        have hcrit_lhs :
            ((n : ℝ) - 1) *
                ∫ x, ψ x ∂(toOnePointProb (critEmpiricalMeasure Z n ω) : Measure (OnePoint ℂ)) ≤
              ((randPoly Z n ω).derivative.roots.map fun ρ : ℂ ↦
                (negLogOnePoint (u • (ρ : OnePoint ℂ))).toReal).sum := by
          rw [integral_toOnePointProb, integral_critEmpiricalMeasure Z h2 ω]
          have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
            have : (2 : ℝ) ≤ n := by exact_mod_cast h2
            linarith
          rw [← mul_assoc, mul_inv_cancel₀ hn1_ne, one_mul]
          refine Multiset.sum_map_le_sum_map _ _ fun ρ hρ ↦ ?_
          have hρ_ne : ρ ≠ a₀ := by
            rintro rfl
            have hPd_ne := derivative_randPoly_ne_zero Z hn1 ω
            exact hPda ((Polynomial.mem_roots hPd_ne).mp hρ)
          have huρ_ne : u • (ρ : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ) := by
            intro heq
            rw [smul_eq_iff_eq_inv_smul, ha₀_smul, OnePoint.coe_eq_coe] at heq
            exact hρ_ne heq
          have hne_top : negLogOnePoint (u • (ρ : OnePoint ℂ)) ≠ ⊤ :=
            (negLogOnePoint_lt_top_iff.mpr huρ_ne).ne
          change negLogOnePointTruncContinuousMap (M : ℝ≥0) (u • (ρ : OnePoint ℂ)) ≤ _
          rw [negLogOnePointTruncContinuousMap_apply]
          exact ENNReal.toReal_mono hne_top (min_le_left _ _)
        have hroot_rhs :
            ((randPoly Z n ω).roots.map fun ζ : ℂ ↦
                (negLogOnePoint (u • (ζ : OnePoint ℂ))).toReal).sum =
              (n : ℝ) *
                (∫⁻ z, negLogOnePoint (u • (z : OnePoint ℂ))
                  ∂(rootEmpiricalMeasure Z n ω : Measure ℂ)).toReal := by
          rw [roots_randPoly, Multiset.map_map]
          change (∑ k ∈ Finset.range n, (negLogOnePoint (u • (Z k ω : OnePoint ℂ))).toReal) = _
          have htop_k : ∀ k ∈ Finset.range n, negLogOnePoint (u • (Z k ω : OnePoint ℂ)) ≠ ⊤ := by
            intro k _
            refine (negLogOnePoint_lt_top_iff.mpr fun heq ↦ ?_).ne
            rw [smul_eq_iff_eq_inv_smul, ha₀_smul, OnePoint.coe_eq_coe] at heq
            exact hne_a₀ k heq
          rw [lintegral_rootEmpiricalMeasure Z hn1 ω, ENNReal.toReal_mul,
            ENNReal.toReal_inv, ENNReal.toReal_natCast,
            ENNReal.toReal_sum (fun k hk ↦ htop_k k hk), ← mul_assoc,
            mul_inv_cancel₀ hn_pos.ne', one_mul]
        have hmul_le :
            ((n : ℝ) - 1) *
                ∫ x, ψ x ∂(toOnePointProb (critEmpiricalMeasure Z n ω) : Measure (OnePoint ℂ)) ≤
              (n : ℝ) *
                (∫⁻ z, negLogOnePoint (u • (z : OnePoint ℂ))
                  ∂(rootEmpiricalMeasure Z n ω : Measure ℂ)).toReal + C * Real.log n := by
          linarith [hcrit_lhs, hj_real, hroot_rhs]
        have hdiv := div_le_div_of_nonneg_right hmul_le hn_pos.le
        calc (((n : ℝ) - 1) / (n : ℝ)) *
              ∫ x, ψ x ∂(toOnePointProb (critEmpiricalMeasure Z n ω) : Measure (OnePoint ℂ))
            = (((n : ℝ) - 1) *
                ∫ x, ψ x ∂(toOnePointProb (critEmpiricalMeasure Z n ω) : Measure (OnePoint ℂ))) /
                (n : ℝ) := by rw [div_mul_eq_mul_div]
          _ ≤ ((n : ℝ) *
                (∫⁻ z, negLogOnePoint (u • (z : OnePoint ℂ))
                  ∂(rootEmpiricalMeasure Z n ω : Measure ℂ)).toReal + C * Real.log n) /
                (n : ℝ) := hdiv
          _ = (∫⁻ z, negLogOnePoint (u • (z : OnePoint ℂ))
                ∂(rootEmpiricalMeasure Z n ω : Measure ℂ)).toReal +
                C * Real.log n / (n : ℝ) := by
              rw [add_div, mul_div_cancel_left₀ _ hn_pos.ne']
      have hlim_lhs : Tendsto
          (fun k : ℕ ↦ (((φ k : ℝ) - 1) / (φ k : ℝ)) *
            ∫ x, ψ x ∂(toOnePointProb (critEmpiricalMeasure Z (φ k) ω) : Measure (OnePoint ℂ)))
          atTop (𝓝 (1 * ∫ x, ψ x ∂(η : Measure (OnePoint ℂ)))) := by
        have hratio : Tendsto (fun k : ℕ ↦ ((φ k : ℝ) - 1) / (φ k : ℝ)) atTop (𝓝 1) := by
          have ht : Tendsto (fun k : ℕ ↦ (1 : ℝ) - (φ k : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub
              (tendsto_inv_atTop_zero.comp
                ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hφ_mono.tendsto_atTop))
          rw [sub_zero] at ht
          refine ht.congr' ?_
          filter_upwards [(hφ_mono.tendsto_atTop).eventually (Filter.Ici_mem_atTop 1)] with k hk
          have hk1 : (φ k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hk1]
        have hint_lim : Tendsto
            (fun k : ℕ ↦
              ∫ x, ψ x ∂(toOnePointProb (critEmpiricalMeasure Z (φ k) ω) : Measure (OnePoint ℂ)))
            atTop (𝓝 (∫ x, ψ x ∂(η : Measure (OnePoint ℂ)))) := by
          simpa [BoundedContinuousFunction.mkOfCompact_apply] using
            (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_lim)
              (BoundedContinuousFunction.mkOfCompact ψ)
        exact hratio.mul hint_lim
      rw [one_mul] at hlim_lhs
      have hlim_rhs : Tendsto
          (fun k : ℕ ↦
            (∫⁻ z, negLogOnePoint (u • (z : OnePoint ℂ))
                ∂(rootEmpiricalMeasure Z (φ k) ω : Measure ℂ)).toReal +
              C * Real.log (φ k) / (φ k : ℝ))
          atTop (𝓝 ((∫⁻ z, negLogOnePoint (u • (z : OnePoint ℂ)) ∂μ).toReal + 0)) := by
        have hslln_sub : Tendsto
            (fun k : ℕ ↦
              (∫⁻ z, negLogOnePoint (u • (z : OnePoint ℂ))
                ∂(rootEmpiricalMeasure Z (φ k) ω : Measure ℂ)).toReal)
            atTop (𝓝 (∫⁻ z, negLogOnePoint (u • (z : OnePoint ℂ)) ∂μ).toReal) :=
          ((ENNReal.continuousAt_toReal hI_lt.ne).tendsto.comp huslln).comp
            hφ_mono.tendsto_atTop
        have hlog_sub : Tendsto (fun k : ℕ ↦ C * Real.log (φ k) / (φ k : ℝ)) atTop (𝓝 0) := by
          have h0 := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
            (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)).const_mul C
          simpa [mul_div_assoc] using h0
        exact hslln_sub.add hlog_sub
      rw [add_zero] at hlim_rhs
      exact le_of_tendsto_of_tendsto_of_frequently hlim_lhs hlim_rhs
        (hfreq.mono fun k ⟨h2, h1⟩ ↦ hbound_k h2 h1)
    have hmin_le : ∀ M : ℕ,
        ∫⁻ x : OnePoint ℂ, min (negLogOnePoint (u • x)) (M : ℝ≥0∞) ∂(η : Measure (OnePoint ℂ)) ≤
          ∫⁻ z : ℂ, negLogOnePoint (u • (z : OnePoint ℂ)) ∂μ := by
      intro M
      let ψ : C(OnePoint ℂ, ℝ) :=
        (negLogOnePointTruncContinuousMap (M : ℝ≥0)).comp
          ⟨fun p : OnePoint ℂ ↦ u • p, continuous_const_smul u⟩
      have hψ_int : Integrable ψ (η : Measure (OnePoint ℂ)) :=
        (BoundedContinuousFunction.mkOfCompact ψ).integrable (η : Measure (OnePoint ℂ))
      have hψ_nn : ∀ᵐ x ∂(η : Measure (OnePoint ℂ)), 0 ≤ ψ x := Eventually.of_forall fun x ↦ by
        change 0 ≤ negLogOnePointTruncContinuousMap (M : ℝ≥0) (u • x)
        rw [negLogOnePointTruncContinuousMap_apply]
        exact ENNReal.toReal_nonneg
      have hof : ∫⁻ x : OnePoint ℂ, ENNReal.ofReal (ψ x) ∂(η : Measure (OnePoint ℂ)) =
          ENNReal.ofReal (∫ x, ψ x ∂(η : Measure (OnePoint ℂ))) :=
        (ofReal_integral_eq_lintegral_ofReal hψ_int hψ_nn).symm
      have hcongr : (fun x : OnePoint ℂ ↦ min (negLogOnePoint (u • x)) (M : ℝ≥0∞)) =
          fun x : OnePoint ℂ ↦ ENNReal.ofReal (ψ x) := by
        ext x
        have hlt : min (negLogOnePoint (u • x)) (M : ℝ≥0∞) < ⊤ :=
          lt_of_le_of_lt (min_le_right _ _) (ENNReal.natCast_lt_top M)
        change _ = ENNReal.ofReal (negLogOnePointTruncContinuousMap (M : ℝ≥0) (u • x))
        rw [negLogOnePointTruncContinuousMap_apply]
        exact (ENNReal.ofReal_toReal hlt.ne).symm
      rw [hcongr, hof, ← ENNReal.ofReal_toReal hI_lt.ne]
      exact ENNReal.ofReal_le_ofReal (htrunc_le M)
    have hsup_eq : (fun x : OnePoint ℂ ↦ negLogOnePoint (u • x)) =
        fun x : OnePoint ℂ ↦ ⨆ M : ℕ, min (negLogOnePoint (u • x)) (M : ℝ≥0∞) := by
      ext x
      rcases eq_or_lt_of_le (le_top : negLogOnePoint (u • x) ≤ ⊤) with htop | hfin
      · simp [htop, ENNReal.iSup_natCast]
      · obtain ⟨M, hM⟩ := exists_nat_gt (negLogOnePoint (u • x)).toReal
        have hxM : negLogOnePoint (u • x) ≤ (M : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal hM.le
        exact le_antisymm (le_iSup_of_le M (by rw [min_eq_left hxM]))
          (iSup_le fun _ ↦ min_le_left _ _)
    have hη_le : ∫⁻ x : OnePoint ℂ, negLogOnePoint (u • x) ∂(η : Measure (OnePoint ℂ)) ≤
        ∫⁻ z : ℂ, negLogOnePoint (u • (z : OnePoint ℂ)) ∂μ := by
      rw [hsup_eq, lintegral_iSup']
      · exact iSup_le hmin_le
      · intro M
        exact ((continuous_negLogOnePoint.comp (continuous_const_smul u)).measurable.min
          measurable_const).aemeasurable
      · exact Eventually.of_forall fun x i j hij ↦
          min_le_min_left _ (Nat.cast_le.mpr hij)
    exact not_le_of_gt (hU_E i₀) hη_le
  have hE_null : mobiusMeasure E = 0 := mobius_triple_zero_imp_eq_zero hEEE_null
  have hE_eq : {u : GL (Fin 2) ℂ |
      ¬ ∫⁻ p, negLogOnePoint (u • p) ∂(η : Measure (OnePoint ℂ)) ≤
          ∫⁻ z : ℂ, negLogOnePoint (u • (z : OnePoint ℂ)) ∂μ} = E := by
    ext u
    exact not_le
  rw [ae_iff, hE_eq]
  exact hE_null

/-! ### 4. Main convergence theorems (almost sure and in probability) -/

/-- **Unconditional almost sure weak convergence of critical-point empirical measures**:
for any i.i.d. sequence `Z : ℕ → Ω → ℂ` of complex random variables with common Borel probability
distribution `μ`, almost surely the empirical measure `critEmpiricalMeasure Z n ω` of the critical
points of `∏_{k < n} (X - Z k ω)` converges weakly to `μ`. -/
theorem ae_tendsto_critEmpiricalMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℂ} [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℂ}
    (hZ : ∀ k, Measurable (Z k)) (hindep : iIndepFun Z P)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hlaw : Measure.map (Z 0) P = μ) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ critEmpiricalMeasure Z n ω) atTop (𝓝 μ.toProbabilityMeasure) := by
  by_cases hfin : μ.support.Finite
  · exact ae_tendsto_critEmpiricalMeasure_of_finite_support hZ
      (fun _ _ hij ↦ hindep.indepFun hij) hident hlaw hfin
  · filter_upwards [ae_forall_mapClusterPt_lintegral_negLogOnePoint_le hZ hindep hident hlaw hfin]
      with ω hω
    refine tendsto_of_forall_mapClusterPt_toOnePointProb_eq fun η hη ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    refine eq_of_ae_lintegral_negLogOnePoint_mobius_le_of_isProbabilityMeasure ?_
    filter_upwards [hω η hη] with u hu
    refine hu.trans_eq ?_
    have hmeas_u : Measurable fun p : OnePoint ℂ ↦ negLogOnePoint (u • p) :=
      (continuous_negLogOnePoint.comp (continuous_const_smul u)).measurable
    rw [lintegral_toOnePointProb μ.toProbabilityMeasure hmeas_u, Measure.coe_toProbabilityMeasure]

/-- Real bounded-continuous test-function formulation of unconditional almost sure weak
convergence of `critEmpiricalMeasure Z n`. -/
theorem ae_tendsto_integral_critEmpiricalMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℂ} [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℂ}
    (hZ : ∀ k, Measurable (Z k)) (hindep : iIndepFun Z P)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hlaw : Measure.map (Z 0) P = μ) :
    ∀ φ : ℂ →ᵇ ℝ, ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ ∫ x, φ x ∂(critEmpiricalMeasure Z n ω : Measure ℂ)) atTop
        (𝓝 (∫ x, φ x ∂μ)) := by
  have hae := ae_tendsto_critEmpiricalMeasure hZ hindep hident hlaw
  simpa only [Measure.coe_toProbabilityMeasure] using
    (ae_tendsto_probabilityMeasure_iff_forall_boundedContinuous P
      (critEmpiricalMeasure Z) μ.toProbabilityMeasure).mp hae

/-- Complex bounded-continuous test-function formulation of unconditional almost sure weak
convergence of `critEmpiricalMeasure Z n`. -/
theorem ae_tendsto_integral_critEmpiricalMeasure_complex {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {Z : ℕ → Ω → ℂ} (hZ : ∀ k, Measurable (Z k)) (hindep : iIndepFun Z P)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hlaw : Measure.map (Z 0) P = μ) :
    ∀ φ : ℂ →ᵇ ℂ, ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ ∫ x, φ x ∂(critEmpiricalMeasure Z n ω : Measure ℂ)) atTop
        (𝓝 (∫ x, φ x ∂μ)) := by
  have hae := ae_tendsto_critEmpiricalMeasure hZ hindep hident hlaw
  simpa only [Measure.coe_toProbabilityMeasure] using
    (ae_tendsto_probabilityMeasure_iff_forall_boundedContinuous_complex P
      (critEmpiricalMeasure Z) μ.toProbabilityMeasure).mp hae

/-- **Unconditional convergence in probability of critical-point empirical measures** in the
Lévy–Prokhorov metric. -/
theorem tendstoInProbability_critEmpiricalMeasure_levyProkhorov
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℂ} [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℂ} (hZ : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hlaw : Measure.map (Z 0) P = μ) :
    TendstoInMeasure P (fun n ω ↦ LevyProkhorov.ofMeasure (critEmpiricalMeasure Z n ω)) atTop
      (fun _ ↦ LevyProkhorov.ofMeasure μ.toProbabilityMeasure) := by
  have hcont_dist : Continuous fun η : ProbabilityMeasure ℂ ↦
      edist (LevyProkhorov.ofMeasure η) (LevyProkhorov.ofMeasure μ.toProbabilityMeasure) :=
    (continuous_edist.comp (continuous_id.prodMk continuous_const)).comp
      LevyProkhorov.continuous_ofMeasure_probabilityMeasure
  have hmeas_dist : Measurable fun η : ProbabilityMeasure ℂ ↦
      edist (LevyProkhorov.ofMeasure η) (LevyProkhorov.ofMeasure μ.toProbabilityMeasure) :=
    hcont_dist.measurable
  refine tendstoInMeasure_of_tendsto_ae_of_measurable_edist (fun n ↦ ?_) ?_
  · exact (hmeas_dist.comp (measurable_critEmpiricalMeasure hZ n)).aemeasurable
  · filter_upwards [ae_tendsto_critEmpiricalMeasure hZ hindep hident hlaw] with ω hω
    exact (LevyProkhorov.continuous_ofMeasure_probabilityMeasure.tendsto _).comp hω

/-- Neighborhood formulation of unconditional convergence in probability of
`critEmpiricalMeasure Z n` to `μ` in the weak topology on `ProbabilityMeasure ℂ`. -/
theorem tendstoInProbability_critEmpiricalMeasure_nhds
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℂ} [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℂ} (hZ : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hlaw : Measure.map (Z 0) P = μ) :
    ∀ U ∈ 𝓝 μ.toProbabilityMeasure,
      Tendsto (fun n ↦ P {ω | critEmpiricalMeasure Z n ω ∉ U}) atTop (𝓝 0) :=
  (tendstoInMeasure_levyProkhorov_iff_nhds P (critEmpiricalMeasure Z) μ.toProbabilityMeasure).mp
    (tendstoInProbability_critEmpiricalMeasure_levyProkhorov hZ hindep hident hlaw)

/-- Real bounded-continuous test-function formulation of unconditional convergence in probability
of `critEmpiricalMeasure Z n`. -/
theorem tendstoInProbability_integral_critEmpiricalMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℂ} [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℂ} (hZ : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hlaw : Measure.map (Z 0) P = μ) :
    ∀ φ : ℂ →ᵇ ℝ,
      TendstoInMeasure P (fun n ω ↦ ∫ x, φ x ∂(critEmpiricalMeasure Z n ω : Measure ℂ)) atTop
        (fun _ ↦ ∫ x, φ x ∂μ) := by
  have h := (tendstoInProbability_probabilityMeasure_iff_forall_boundedContinuous P
    (critEmpiricalMeasure Z) μ.toProbabilityMeasure).mp
    (tendstoInProbability_critEmpiricalMeasure_levyProkhorov hZ hindep hident hlaw)
  simpa only [Measure.coe_toProbabilityMeasure] using h

/-- Complex bounded-continuous test-function formulation of unconditional convergence in probability
of `critEmpiricalMeasure Z n`. -/
theorem tendstoInProbability_integral_critEmpiricalMeasure_complex
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℂ} [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℂ} (hZ : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hlaw : Measure.map (Z 0) P = μ) :
    ∀ φ : ℂ →ᵇ ℂ,
      TendstoInMeasure P (fun n ω ↦ ∫ x, φ x ∂(critEmpiricalMeasure Z n ω : Measure ℂ)) atTop
        (fun _ ↦ ∫ x, φ x ∂μ) := by
  have h := (tendstoInProbability_probabilityMeasure_iff_forall_boundedContinuous_complex P
    (critEmpiricalMeasure Z) μ.toProbabilityMeasure).mp
    (tendstoInProbability_critEmpiricalMeasure_levyProkhorov hZ hindep hident hlaw)
  simpa only [Measure.coe_toProbabilityMeasure] using h

/-! ### 5. Joint intended-domain non-vacuity witnesses -/

/-- Normalized Lebesgue probability measure on the open unit disk `Metric.ball (0 : ℂ) 1`. -/
def diskUniformMeasure : Measure ℂ :=
  (volume (Metric.ball (0 : ℂ) 1))⁻¹ • volume.restrict (Metric.ball (0 : ℂ) 1)

theorem diskUniformMeasure_def :
    diskUniformMeasure =
      (volume (Metric.ball (0 : ℂ) 1))⁻¹ • volume.restrict (Metric.ball (0 : ℂ) 1) := by
  rfl

private theorem volume_unitBall_pos : 0 < volume (Metric.ball (0 : ℂ) 1) := by
  rw [Complex.volume_ball]
  simpa using ENNReal.coe_pos.mpr NNReal.pi_pos

private theorem volume_unitBall_ne_top : volume (Metric.ball (0 : ℂ) 1) ≠ ⊤ := by
  rw [Complex.volume_ball]
  simp

/-- `diskUniformMeasure` is a Borel probability measure on `ℂ`. -/
instance instIsProbabilityMeasureDiskUniformMeasure : IsProbabilityMeasure diskUniformMeasure where
  measure_univ := by
    rw [diskUniformMeasure_def, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel volume_unitBall_pos.ne' volume_unitBall_ne_top

/-- `diskUniformMeasure` does not have finite topological support. -/
theorem not_support_finite_diskUniformMeasure : ¬ diskUniformMeasure.support.Finite := by
  intro hfin
  obtain ⟨S, hS⟩ := (support_finite_iff_exists_finset diskUniformMeasure).mp hfin
  have hS_vol : (volume : Measure ℂ) (S : Set ℂ) = 0 := S.finite_toSet.measure_zero volume
  have hS_disk : diskUniformMeasure (S : Set ℂ) = 0 := by
    rw [diskUniformMeasure_def, smul_apply, Measure.restrict_apply (S.measurableSet),
      smul_eq_mul, measure_mono_null Set.inter_subset_left hS_vol, mul_zero]
  have hsum : diskUniformMeasure (S : Set ℂ) + diskUniformMeasure (S : Set ℂ)ᶜ = 1 := by
    rw [← measure_union disjoint_compl_right S.measurableSet.compl, union_compl_self, measure_univ]
  rw [hS_disk, hS, zero_add] at hsum
  exact zero_ne_one hsum

/-- Non-vacuity witness on the infinite product space of `diskUniformMeasure`: the coordinate
process satisfies both almost sure weak convergence and convergence in probability of the
critical-point empirical measures to `diskUniformMeasure`. -/
theorem diskUniform_satisfies_main_theorems :
    let P : Measure (ℕ → ℂ) := Measure.infinitePi fun _ ↦ diskUniformMeasure
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ critEmpiricalMeasure (fun k x ↦ x k) n ω) atTop
      (𝓝 diskUniformMeasure.toProbabilityMeasure)) ∧
    (∀ U ∈ 𝓝 diskUniformMeasure.toProbabilityMeasure,
      Tendsto (fun n ↦ P {ω | critEmpiricalMeasure (fun k x ↦ x k) n ω ∉ U}) atTop (𝓝 0)) := by
  intro P
  have hZ : ∀ k : ℕ, Measurable (fun x : ℕ → ℂ ↦ x k) := fun k ↦ measurable_pi_apply k
  have hindep : iIndepFun (fun k (x : ℕ → ℂ) ↦ x k) P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi fun _ ↦ diskUniformMeasure
  have hident : ∀ k : ℕ,
      IdentDistrib (fun x : ℕ → ℂ ↦ x k) (fun x : ℕ → ℂ ↦ x 0) P P :=
    fun k ↦ diskUniformMeasure.identDistrib_eval_infinitePi k 0
  have hlaw : Measure.map (fun x : ℕ → ℂ ↦ x 0) P = diskUniformMeasure :=
    Measure.infinitePi_map_eval _ 0
  exact ⟨ae_tendsto_critEmpiricalMeasure hZ hindep hident hlaw,
    tendstoInProbability_critEmpiricalMeasure_nhds hZ hindep hident hlaw⟩

/-- Explicit instantiation of `kolmogorov_rogozin_complex` for `diskUniformMeasure` at the
distinct triplet `(2, 3, 4)`. -/
theorem diskUniform_kolmogorov_rogozin_witness :
    let P : Measure (ℕ → ℂ) := Measure.infinitePi fun _ ↦ diskUniformMeasure
    let z : Fin 3 → ℂ := ![2, 3, 4]
    let X : ℕ → (ℕ → ℂ) → EuclideanSpace ℂ (Fin 3) :=
      fun k ω ↦ WithLp.toLp 2 fun i : Fin 3 ↦ (z i - ω k)⁻¹
    IsNonDegenerateVec P (X 0) ∧
      ∃ C > 0, ∀ n ≥ 1, ∀ x : EuclideanSpace ℂ (Fin 3),
        P.real {ω | ‖(∑ k ∈ Finset.range n, X k ω) - x‖ ≤ Real.sqrt 3} ≤
          C / (n : ℝ) ^ ((3 : ℝ) / 2) := by
  intro P z X
  have hZ : ∀ k : ℕ, Measurable (fun x : ℕ → ℂ ↦ x k) := fun k ↦ measurable_pi_apply k
  have hindep : iIndepFun (fun k (x : ℕ → ℂ) ↦ x k) P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi fun _ ↦ diskUniformMeasure
  have hident : ∀ k : ℕ,
      IdentDistrib (fun x : ℕ → ℂ ↦ x k) (fun x : ℕ → ℂ ↦ x 0) P P :=
    fun k ↦ diskUniformMeasure.identDistrib_eval_infinitePi k 0
  have hlaw : Measure.map (fun x : ℕ → ℂ ↦ x 0) P = diskUniformMeasure :=
    Measure.infinitePi_map_eval _ 0
  have hz_inj : Function.Injective z := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [z]
  have hnd : IsNonDegenerateVec P (X 0) :=
    isNonDegenerateVec_inv_sub hZ hlaw not_support_finite_diskUniformMeasure hz_inj
  have hXm : ∀ k, AEMeasurable (X k) P :=
    fun k ↦ ((measurable_invSubVec z).comp (hZ k)).aemeasurable
  have hindepX : iIndepFun X P :=
    hindep.comp (fun _ ↦ invSubVec z) (fun _ ↦ measurable_invSubVec z)
  have hidentX : ∀ k, IdentDistrib (X k) (X 0) P P :=
    fun k ↦ (hident k).comp (measurable_invSubVec z)
  exact ⟨hnd, kolmogorov_rogozin_complex P hXm hindepX hidentX hnd (Real.sqrt 3)⟩

/-- Symmetric two-point Bernoulli probability measure `½ (δ₀ + δ₁)` on `ℂ`. -/
def bernoulliTwoPointMeasure : Measure ℂ :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)

theorem bernoulliTwoPointMeasure_def :
    bernoulliTwoPointMeasure = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1) := by
  rfl

/-- `bernoulliTwoPointMeasure` is a Borel probability measure on `ℂ`. -/
instance instIsProbabilityMeasureBernoulliTwoPointMeasure :
    IsProbabilityMeasure bernoulliTwoPointMeasure where
  measure_univ := by
    rw [bernoulliTwoPointMeasure_def, smul_apply, add_apply,
      measure_univ, measure_univ, smul_eq_mul, one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- `bernoulliTwoPointMeasure` has finite topological support. -/
theorem support_finite_bernoulliTwoPointMeasure : bernoulliTwoPointMeasure.support.Finite := by
  refine (support_finite_iff_exists_finset bernoulliTwoPointMeasure).mpr ⟨{0, 1}, ?_⟩
  simp [bernoulliTwoPointMeasure]

/-- Non-vacuity witness on the infinite product space of `bernoulliTwoPointMeasure`: the coordinate
process satisfies both almost sure weak convergence and convergence in probability of the
critical-point empirical measures to `bernoulliTwoPointMeasure`. -/
theorem bernoulliTwoPoint_satisfies_main_theorems :
    let P : Measure (ℕ → ℂ) := Measure.infinitePi fun _ ↦ bernoulliTwoPointMeasure
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ critEmpiricalMeasure (fun k x ↦ x k) n ω) atTop
      (𝓝 bernoulliTwoPointMeasure.toProbabilityMeasure)) ∧
    (∀ U ∈ 𝓝 bernoulliTwoPointMeasure.toProbabilityMeasure,
      Tendsto (fun n ↦ P {ω | critEmpiricalMeasure (fun k x ↦ x k) n ω ∉ U}) atTop (𝓝 0)) := by
  intro P
  have hZ : ∀ k : ℕ, Measurable (fun x : ℕ → ℂ ↦ x k) := fun k ↦ measurable_pi_apply k
  have hindep : iIndepFun (fun k (x : ℕ → ℂ) ↦ x k) P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi fun _ ↦ bernoulliTwoPointMeasure
  have hident : ∀ k : ℕ,
      IdentDistrib (fun x : ℕ → ℂ ↦ x k) (fun x : ℕ → ℂ ↦ x 0) P P :=
    fun k ↦ bernoulliTwoPointMeasure.identDistrib_eval_infinitePi k 0
  have hlaw : Measure.map (fun x : ℕ → ℂ ↦ x 0) P = bernoulliTwoPointMeasure :=
    Measure.infinitePi_map_eval _ 0
  exact ⟨ae_tendsto_critEmpiricalMeasure hZ hindep hident hlaw,
    tendstoInProbability_critEmpiricalMeasure_nhds hZ hindep hident hlaw⟩

end Papers.arxiv_2301_06973

end
