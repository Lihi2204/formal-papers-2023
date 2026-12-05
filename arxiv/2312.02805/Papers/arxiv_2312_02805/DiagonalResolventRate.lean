module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Rajat Subhra Hazra, Nandan
   Malhotra, "Limiting Spectra of inhomogeneous random graphs", arXiv:2312.02805 (v1),
   https://arxiv.org/abs/2312.02805. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2312_02805.DiagonalResolventApprox
public import Papers.arxiv_2312_02805.ResolventConcentration

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Proposition 4.5 Errata Counterexamples

Counterexamples to literal inaccuracies in Proposition 4.5 of `arXiv:2312.02805v1`, proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.02805».analyticStep1_missing_iu_counterexample`: refutes the literal
  Eq. `(4.14)` missing the `i u` factor in `exp(r^N_{jj})`.
* `Papers.«arxiv-2312.02805».analyticStep1_slow_scaling_rate_counterexample`: refutes the
  literal `O(λ √u / (η^{5/2} √N))` remainder under general `IsSparseScaling ε lam` (`N ε_N → λ`).

## Source correspondence

`main.tex` (`arXiv:2312.02805v1`), Section 4.1:
* Proposition 4.4 (`\label{pap1-analyticstep1}`, `\label{pap1-expBesselinterpolated}`).
* `analyticStep1_missing_iu_counterexample`: Eq. `(4.14)` (`main.tex:1660`) literally writes
  `E[exp(r^N_{jj})]` without `i u`; at `u = 0` on the Erdős–Rényi ensemble `f ≡ 1`, `λ = 1`,
  `ε_N = 1 / N`, `z = 2 i`, the RHS is `1` while `‖E[exp(r^N_{00})] - 1‖` stays uniformly
  bounded away from `0`.
* `analyticStep1_slow_scaling_rate_counterexample`: Proposition 4.4 (`main.tex:1662`) states a
  remainder `O(λ √u / (η^{5/2} √N))` under `N ε_N → λ`, which fails when `N ε_N = 1 + N^{-1/4}`
  (exact gap is `Θ(N^{-1/4})`).
-/

public section

noncomputable section

open Complex Filter Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2312_02805

private lemma continuous_finset_sum_local {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {F : ι → α → ℂ} (hF : ∀ k ∈ s, Continuous (F k)) :
    Continuous (fun x ↦ ∑ k ∈ s, F k x) := by
  classical
  have h := Finset.sum_induction (s := s) F Continuous
    (fun _ _ hf hg ↦ hf.add hg) continuous_const fun k hk ↦ hF k hk
  have hfn : (fun x ↦ ∑ k ∈ s, F k x) = ∑ k ∈ s, F k := by ext x; simp
  rwa [hfn]

private lemma integral_finset_sum_real_local {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {F : ι → α → ℝ} (hF : ∀ i ∈ s, Integrable (F i) μ) :
    ∫ x, ∑ i ∈ s, F i x ∂μ = ∑ i ∈ s, ∫ x, F i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha : Integrable (F a) μ := hF a (Finset.mem_insert_self a t)
    have ht : Integrable (fun x ↦ ∑ i ∈ t, F i x) μ := by
      have h := Finset.sum_induction (s := t) F (fun g ↦ Integrable g μ)
        (fun _ _ hf hg ↦ hf.add hg) (integrable_zero _ _ _)
        fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
      have hfn : (fun x ↦ ∑ i ∈ t, F i x) = ∑ i ∈ t, F i := by ext x; simp
      rwa [hfn]
    have hcongr : (fun x ↦ ∑ i ∈ insert a t, F i x) = fun x ↦ F a x + ∑ i ∈ t, F i x := by
      ext x; exact Finset.sum_insert hat
    rw [hcongr, integral_add ha ht, Finset.sum_insert hat,
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

private lemma sq_integral_le_integral_sq_local {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P)
    (hX2 : Integrable (fun ω ↦ (X ω) ^ 2) P) :
    (∫ ω, X ω ∂P) ^ 2 ≤ ∫ ω, (X ω) ^ 2 ∂P := by
  set c : ℝ := ∫ ω, X ω ∂P
  have hfun : (fun ω ↦ (X ω - c) ^ 2) = fun ω ↦ (X ω) ^ 2 - 2 * c * X ω + c ^ 2 := by
    ext ω; ring
  have h0 : 0 ≤ ∫ ω, (X ω - c) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have heq : ∫ ω, (X ω - c) ^ 2 ∂P = (∫ ω, (X ω) ^ 2 ∂P) - c ^ 2 := by
    rw [hfun,
      integral_add (f := fun ω ↦ (X ω) ^ 2 - 2 * c * X ω) (g := fun _ ↦ c ^ 2)
        (hX2.sub (hX.const_mul (2 * c))) (integrable_const (c ^ 2)),
      integral_sub (f := fun ω ↦ (X ω) ^ 2) (g := fun ω ↦ 2 * c * X ω)
        hX2 (hX.const_mul (2 * c)),
      integral_const_mul, integral_const]
    simp only [smul_eq_mul, probReal_univ, one_mul]; dsimp [c]; ring
  linarith

private lemma besselTransform_add {z : ℂ} {H₁ H₂ : ℝ → ℂ} (u : ℝ)
    (h₁ : IntegrableOn (fun v : ℝ ↦
      ((Real.besselJ 1 (2 * Real.sqrt (u * v)) / Real.sqrt v : ℝ) : ℂ) *
        Complex.exp (Complex.I * (v : ℂ) * z) * H₁ v) (Set.Ioi (0 : ℝ)))
    (h₂ : IntegrableOn (fun v : ℝ ↦
      ((Real.besselJ 1 (2 * Real.sqrt (u * v)) / Real.sqrt v : ℝ) : ℂ) *
        Complex.exp (Complex.I * (v : ℂ) * z) * H₂ v) (Set.Ioi (0 : ℝ))) :
    besselTransform z (fun v ↦ H₁ v + H₂ v) u =
      besselTransform z H₁ u + besselTransform z H₂ u := by
  rw [besselTransform_def, besselTransform_def, besselTransform_def, ← mul_add,
    ← integral_add h₁ h₂]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by ring

private lemma isLipschitzIERKernel_const_one : IsLipschitzIERKernel (fun _ _ ↦ 1) := by
  rw [isLipschitzIERKernel_def]
  refine ⟨?_, ⟨0, le_rfl, fun _ _ _ _ _ _ ↦ by simp⟩⟩
  rw [isIERKernel_def]
  exact ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ zero_le_one, continuousOn_const,
    ⟨1, zero_lt_one, fun _ _ _ _ ↦ le_rfl⟩⟩

private lemma hasLimitingWeightLaw_zero :
    HasLimitingWeightLaw (constWeightArray (fun _ ↦ 0))
      (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure ℝ) := by
  let μ₀ : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
  change HasLimitingWeightLaw (constWeightArray (fun _ ↦ 0)) μ₀
  rw [hasLimitingWeightLaw_def]
  refine ⟨fun _ _ ↦ by simp only [constWeightArray_apply]; exact le_rfl,
    by simp [μ₀, Measure.dirac_apply'], fun g ↦ ?_⟩
  rw [show ∫ x, g x ∂(μ₀ : Measure ℝ) = g 0 by simp [μ₀]]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [constWeightArray_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ hN0]

private lemma abs_besselJ_one_div_sqrt_le_one {v : ℝ} (hv : 0 < v) :
    |Real.besselJ 1 (2 * Real.sqrt v) / Real.sqrt v| ≤ 1 := by
  have hj : |Real.besselJ 1 (2 * Real.sqrt v)| ≤ Real.sqrt v := by
    have h := Real.abs_besselJ_le_div_Gamma (ν := 1) (x := 2 * Real.sqrt v)
      (by norm_num) (by positivity)
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, div_one] at h
    simpa using h
  rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hv)]
  exact (div_le_one (Real.sqrt_pos.mpr hv)).mpr hj

private lemma integral_pow_mul_exp_neg_100 (k : ℕ) :
    IntegrableOn (fun v : ℝ ↦ v ^ k * Real.exp (-100 * v)) (Set.Ioi 0) ∧
      ∫ v in Set.Ioi (0 : ℝ), v ^ k * Real.exp (-100 * v) =
        (k.factorial : ℝ) / 100 ^ (k + 1) := by
  have hval := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := ((k + 1 : ℕ) : ℝ)) (r := 100)
    (by positivity) (by norm_num)
  have heq : Set.EqOn (fun v : ℝ ↦ v ^ k * Real.exp (-100 * v))
      (fun v : ℝ ↦ v ^ (((k + 1 : ℕ) : ℝ) - 1) * Real.exp (-(100 * v))) (Set.Ioi 0) :=
    fun v _ ↦ by
      dsimp only
      rw [show ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) by push_cast; ring, Real.rpow_natCast, neg_mul]
  have hint_eq : ∫ v in Set.Ioi (0 : ℝ), v ^ k * Real.exp (-100 * v) =
      (1 / 100 : ℝ) ^ ((k + 1 : ℕ) : ℝ) * Real.Gamma ((k + 1 : ℕ) : ℝ) := by
    rw [setIntegral_congr_fun measurableSet_Ioi heq, hval]
  have hpos : 0 < ∫ v in Set.Ioi (0 : ℝ), v ^ k * Real.exp (-100 * v) := by
    rw [hint_eq]; positivity
  have hint : IntegrableOn (fun v : ℝ ↦ v ^ k * Real.exp (-100 * v)) (Set.Ioi 0) := by
    by_contra hnot
    have hni : ¬ Integrable (fun v : ℝ ↦ v ^ k * Real.exp (-100 * v))
        (volume.restrict (Set.Ioi 0)) := hnot
    rw [integral_undef hni] at hpos; exact lt_irrefl 0 hpos
  have hgam : Real.Gamma ((k + 1 : ℕ) : ℝ) = k.factorial := by
    rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial k]
  refine ⟨hint, ?_⟩
  rw [hint_eq, Real.rpow_natCast, _root_.one_div_pow, hgam]; ring

/-! ### Section 1: Proposition 4.5 Errata Counterexamples -/

/-- Counterexample refuting the literal diagonal resolvent equation without the `i u` factor in
the exponential: on the canonical sparse Erdős–Rényi ensemble (`f ≡ 1`, `w ≡ 0`, `λ = 1`,
`ε_N = 1 / N`, `z = 2 i`), at `u = 0` the transform side is `1` while `‖E[exp(r^N_{00})] - 1‖`
is uniformly bounded away from `0`. -/
theorem analyticStep1_missing_iu_counterexample :
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let w : ℕ → ℕ → ℝ := constWeightArray (fun _ ↦ 0)
    let ε : ℕ → ℝ := fun N ↦ (N : ℝ)⁻¹
    let lam : ℝ := 1
    let z : ℂ := 2 * Complex.I
    let μ₀ : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
    let P : ∀ N, Measure (canonicalBernoulliSpace N) := fun N ↦
      canonicalBernoulliMeasure fun i j : Fin N ↦ ierEdgeProb (ε N) f (w N) i.val j.val
    IsLipschitzIERKernel f ∧ IsSparseScaling ε lam ∧ HasLimitingWeightLaw w μ₀ ∧
      IsIERAdjacencyEnsemble P canonicalBernoulliMatrix ε f w ∧ 0 < z.im ∧
      (∀ N : ℕ, 1 - (Real.exp (-lam * empiricalDegree f w (N + 1) 0) : ℂ) *
        besselTransform z (fun v ↦ ∫ ω, Complex.exp ((lam : ℂ) *
          weightedResolventFunctional f w
            (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)) z
            (w (N + 1) 0) (v / lam)) ∂(P (N + 1))) 0 = 1) ∧
      ¬ Tendsto (fun N : ℕ ↦
        ‖(∫ ω, Complex.exp (matResolvent
          (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)) z 0 0) ∂(P (N + 1))) - 1‖)
        atTop (𝓝 0) := by
  intro f w ε lam z μ₀ P
  have hf_lip : IsLipschitzIERKernel f := isLipschitzIERKernel_const_one
  have hε : IsSparseScaling ε lam := by
    rw [isSparseScaling_def]
    refine ⟨zero_lt_one, fun N ↦ by positivity, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [ε, lam]; field_simp [hN0]
  have hw : HasLimitingWeightLaw w μ₀ := hasLimitingWeightLaw_zero
  have hM : IsIERAdjacencyEnsemble P canonicalBernoulliMatrix ε f w :=
    isIERAdjacencyEnsemble_canonical hf_lip.isIERKernel ((hasLimitingWeightLaw_def w μ₀ ▸ hw).1)
  have hz : 0 < z.im := by simp [z]
  have hrhs (N : ℕ) : 1 - (Real.exp (-lam * empiricalDegree f w (N + 1) 0) : ℂ) *
      besselTransform z (fun v ↦ ∫ ω, Complex.exp ((lam : ℂ) *
        weightedResolventFunctional f w
          (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)) z
          (w (N + 1) 0) (v / lam)) ∂(P (N + 1))) 0 = 1 := by
    simp [besselTransform_def]
  refine ⟨hf_lip, hε, hw, hM, hz, hrhs, fun hlim ↦ ?_⟩
  set c₀ : ℝ := (1 / 2) * (Real.exp (-1 / 2) * Real.sin (1 / 3))
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have hsin_pos : 0 < Real.sin (1 / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hlb (N : ℕ) : c₀ ≤ ‖(∫ ω, Complex.exp (matResolvent
      (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)) z 0 0) ∂(P (N + 1))) - 1‖ := by
    set n := N + 1; set μ := P n
    have hμ_prob : IsProbabilityMeasure μ := inferInstance
    let p : Fin n → Fin n → ℝ := fun i j ↦ ierEdgeProb (ε n) f (w n) i.val j.val
    have hp_val (i j : Fin n) : p i j = ((n : ℝ))⁻¹ := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_pos N
      have h0 : 0 ≤ ε n * f (w n i.val) (w n j.val) := by dsimp [ε, f]; positivity
      have h1 : ε n * f (w n i.val) (w n j.val) ≤ 1 := by
        dsimp [ε, f]; rw [mul_one]; exact inv_le_one_of_one_le₀ hn1
      simp only [p, ierEdgeProb_eq_mul_of_le_one h0 h1, ε, f, mul_one]
    let A : canonicalBernoulliSpace n → Matrix (Fin n) (Fin n) ℝ := fun ω ↦
      sparseScaledAdj lam (canonicalBernoulliMatrix n ω)
    have hA_eq (ω : canonicalBernoulliSpace n) : A ω = canonicalBernoulliMatrix n ω := by
      simp [A, sparseScaledAdj_def, lam]
    have hA_symm (ω : canonicalBernoulliSpace n) : (A ω).IsSymm :=
      hM.isSymm_sparseScaledAdj lam n ω
    let S : canonicalBernoulliSpace n → ℝ := fun ω ↦ ∑ k : Fin n, (A ω 0 k) ^ 2
    have hS_int : ∫ ω, S ω ∂μ = 1 := by
      dsimp [S]
      rw [integral_finset_sum_real_local Finset.univ fun _ _ ↦ integrable_of_fintype_discrete μ _]
      have hterm (k : Fin n) : ∫ ω, (A ω 0 k) ^ 2 ∂μ = ((n : ℝ))⁻¹ := by
        have hsq (ω) : (A ω 0 k) ^ 2 = canonicalBernoulliMatrix n ω 0 k := by
          rw [hA_eq ω]; exact (hM.symmBernoulli n).entry_sq ω 0 k
        simp_rw [hsq]; exact ((hM.symmBernoulli n).integral_entry 0 k).trans (hp_val 0 k)
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N))
    have hmarkov : (1 / 2 : ℝ) ≤ μ.real {ω : canonicalBernoulliSpace n | S ω ≤ 2} := by
      let bad : Set (canonicalBernoulliSpace n) := {ω | 2 < S ω}
      have hle_S (ω) : (if ω ∈ bad then (2 : ℝ) else 0) ≤ S ω := by
        by_cases hω : ω ∈ bad
        · simp only [hω, ↓reduceIte]; exact (show (2 : ℝ) < S ω from hω).le
        · simp only [hω, ↓reduceIte]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hint_ind : ∫ ω, (if ω ∈ bad then (2 : ℝ) else 0) ∂μ = 2 * μ.real bad := by
        have hcongr : (fun ω ↦ if ω ∈ bad then (2 : ℝ) else 0) =
            bad.indicator (fun _ ↦ (2 : ℝ)) := by ext ω; by_cases hω : ω ∈ bad <;> simp [hω]
        rw [hcongr, integral_indicator (.of_discrete), integral_const, smul_eq_mul]
        simp [Measure.real, mul_comm]
      have hbad_le : 2 * μ.real bad ≤ 1 := by
        have hint_ind : ∫ ω, bad.indicator (fun _ ↦ (2 : ℝ)) ω ∂μ = 2 * μ.real bad := by
          rw [integral_indicator .of_discrete, integral_const, smul_eq_mul, Measure.real,
            Measure.restrict_apply_univ, mul_comm]; rfl
        rw [← hint_ind, ← hS_int]
        refine integral_mono (integrable_of_fintype_discrete μ _)
          (integrable_of_fintype_discrete μ _) fun ω ↦ ?_
        by_cases hω : ω ∈ bad
        · rw [Set.indicator_of_mem hω]; exact (show (2 : ℝ) < S ω from hω).le
        · rw [Set.indicator_of_notMem hω]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [show {ω : canonicalBernoulliSpace n | S ω ≤ 2} = badᶜ by ext ω; simp [bad, not_lt],
        probReal_compl_eq_one_sub .of_discrete]; linarith
    have hbound_r (ω : canonicalBernoulliSpace n) :
        let r := matResolvent (A ω) z 0 0
        0 < r.im ∧ r.im ≤ 1 / 2 ∧ -1 / 2 ≤ r.re ∧ 0 ≤ (Complex.exp r).im ∧
          (S ω ≤ 2 → Real.exp (-1 / 2) * Real.sin (1 / 3) ≤ (Complex.exp r).im) := by
      intro r
      have hr_im_pos : 0 < r.im := im_matResolvent_self_pos (hA_symm ω) hz 0
      have hr_norm : ‖r‖ ≤ 1 / 2 := by
        simpa [z] using norm_matResolvent_apply_le (hA_symm ω) hz 0 0
      have hr_im_le : r.im ≤ 1 / 2 :=
        (Complex.abs_im_le_norm r |>.trans' (le_abs_self _)).trans hr_norm
      have hr_re_ge : -1 / 2 ≤ r.re := by
        linarith [(abs_le.mp ((Complex.abs_re_le_norm r).trans hr_norm)).1]
      have hexp_im : (Complex.exp r).im = Real.exp r.re * Real.sin r.im := Complex.exp_im r
      have hsin_nn : 0 ≤ Real.sin r.im :=
        (Real.sin_pos_of_pos_of_lt_pi hr_im_pos (by linarith)).le
      refine ⟨hr_im_pos, hr_im_le, hr_re_ge, by rw [hexp_im]; positivity, fun hSle ↦ ?_⟩
      have hunit_det : IsUnit ((A ω).map Complex.ofReal - z • 1).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp
          ((isHermitian_map_ofReal (hA_symm ω)).isUnit_sub_smul_one_of_im_ne_zero (z := z)
            (by simp [z]))
      have hmul_vec :
          ((A ω).map Complex.ofReal - z • 1) *ᵥ (fun k ↦ matResolvent (A ω) z k 0) =
            Pi.single 0 (1 : ℂ) := by
        have h1 : (fun k ↦ matResolvent (A ω) z k 0) = matResolvent (A ω) z *ᵥ Pi.single 0 1 := by
          ext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [h1, Matrix.mulVec_mulVec, matResolvent_def,
          Matrix.mul_nonsing_inv ((A ω).map Complex.ofReal - z • 1) hunit_det, Matrix.one_mulVec]
      have heq0 : ∑ k : Fin n, ((A ω 0 k : ℂ) - (if (0 : Fin n) = k then z else 0)) *
          matResolvent (A ω) z k 0 = 1 := by
        simpa [Matrix.mulVec, dotProduct, Matrix.one_apply] using congrFun hmul_vec 0
      have hcs : 1 ≤ (∑ k : Fin n, ‖(A ω 0 k : ℂ) - (if (0 : Fin n) = k then z else 0)‖ ^ 2) *
          (∑ k : Fin n, ‖matResolvent (A ω) z k 0‖ ^ 2) := by
        have h1 : (1 : ℝ) ≤ ∑ k : Fin n,
            ‖(A ω 0 k : ℂ) - (if (0 : Fin n) = k then z else 0)‖ *
              ‖matResolvent (A ω) z k 0‖ := by
          calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
            _ = ‖∑ k : Fin n, ((A ω 0 k : ℂ) - (if (0 : Fin n) = k then z else 0)) *
                  matResolvent (A ω) z k 0‖ := by rw [heq0]
            _ ≤ ∑ k : Fin n, ‖((A ω 0 k : ℂ) - (if (0 : Fin n) = k then z else 0)) *
                  matResolvent (A ω) z k 0‖ := norm_sum_le _ _
            _ = _ := Finset.sum_congr rfl fun k _ ↦ norm_mul _ _
        exact (by nlinarith : (1 : ℝ) ≤ (∑ k : Fin n, _ * _) ^ 2).trans
          (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
      have hnorm_sum :
          ∑ k : Fin n, ‖(A ω 0 k : ℂ) - (if (0 : Fin n) = k then z else 0)‖ ^ 2 = S ω + 4 := by
        have hterm (k : Fin n) :
            ‖(A ω 0 k : ℂ) - (if (0 : Fin n) = k then z else 0)‖ ^ 2 =
              (A ω 0 k) ^ 2 + (if (0 : Fin n) = k then 4 else 0) := by
          by_cases hk : (0 : Fin n) = k <;> simp [hk, z, Complex.sq_norm, Complex.normSq_apply]
          ring
        simp_rw [hterm, Finset.sum_add_distrib]; congr 1; simp
      rw [hnorm_sum, ward_identity (hA_symm ω) hz 0, show z.im = 2 by simp [z]] at hcs
      have hr_im_ge : 1 / 3 ≤ r.im := by
        have h1 : 1 ≤ (2 + 4 : ℝ) * (r.im / 2) :=
          hcs.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        change 1 ≤ (2 + 4 : ℝ) * (r.im / 2) at h1; linarith
      rw [hexp_im]
      exact mul_le_mul (Real.exp_le_exp.mpr hr_re_ge) (Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hr_im_ge)
        hsin_pos.le (Real.exp_pos _).le
    have him_int : (∫ ω, Complex.exp (matResolvent (A ω) z 0 0) ∂μ).im =
        ∫ ω, (Complex.exp (matResolvent (A ω) z 0 0)).im ∂μ :=
      (Complex.imCLM.integral_comp_comm (integrable_of_fintype_discrete μ _)).symm
    let good : Set (canonicalBernoulliSpace n) := {ω | S ω ≤ 2}
    have hind_val : ∫ ω, good.indicator (fun _ ↦ Real.exp (-1 / 2) * Real.sin (1 / 3)) ω ∂μ =
        μ.real good * (Real.exp (-1 / 2) * Real.sin (1 / 3)) := by
      rw [integral_indicator .of_discrete, integral_const, smul_eq_mul, Measure.real,
        Measure.restrict_apply_univ]; rfl
    have hc_le_im : c₀ ≤ (∫ ω, Complex.exp (matResolvent (A ω) z 0 0) ∂μ).im := by
      rw [him_int]
      have hm := integral_mono
        (integrable_of_fintype_discrete μ
          (good.indicator (fun _ ↦ Real.exp (-1 / 2) * Real.sin (1 / 3))))
        (integrable_of_fintype_discrete μ
          fun ω ↦ (Complex.exp (matResolvent (A ω) z 0 0)).im)
        fun ω ↦ by
          by_cases hS : ω ∈ good
          · rw [Set.indicator_of_mem hS]; exact (hbound_r ω).2.2.2.2 hS
          · rw [Set.indicator_of_notMem hS]; exact (hbound_r ω).2.2.2.1
      rw [hind_val] at hm
      exact ((mul_le_mul_of_nonneg_right hmarkov (by positivity)).trans hm).trans_eq' rfl
    calc c₀ ≤ |(∫ ω, Complex.exp (matResolvent (A ω) z 0 0) ∂μ).im| :=
          hc_le_im.trans (le_abs_self _)
      _ = |((∫ ω, Complex.exp (matResolvent (A ω) z 0 0) ∂μ) - 1).im| := by simp
      _ ≤ ‖(∫ ω, Complex.exp (matResolvent (A ω) z 0 0) ∂μ) - 1‖ := Complex.abs_im_le_norm _
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hc₀_pos)).exists
  exact not_lt_of_ge (hlb N) hN

/-- Counterexample refuting the literal `O(λ √u / (η^{5/2} √N))` remainder under general sparse
scaling `N ε_N → λ`: for `f ≡ 1`, `w ≡ 0`, `λ = 1`, `ε_N = min 1 ((1 + N^{-1/4}) / N)`,
`z = 100 i`, `u = 1`, `j = 0`, the approximation gap is not `O(N^{-1/2})`. -/
theorem analyticStep1_slow_scaling_rate_counterexample :
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let w : ℕ → ℕ → ℝ := constWeightArray (fun _ ↦ 0)
    let ε : ℕ → ℝ := fun N ↦
      if N = 0 then 0 else min 1 ((1 + (N : ℝ) ^ (-(1 / 4 : ℝ))) / (N : ℝ))
    let lam : ℝ := 1
    let z : ℂ := (100 : ℂ) * Complex.I
    let μ₀ : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
    let P : ∀ N, Measure (canonicalBernoulliSpace N) := fun N ↦
      canonicalBernoulliMeasure fun i j : Fin N ↦ ierEdgeProb (ε N) f (w N) i.val j.val
    IsLipschitzIERKernel f ∧ IsSparseScaling ε lam ∧ HasLimitingWeightLaw w μ₀ ∧
      IsIERAdjacencyEnsemble P canonicalBernoulliMatrix ε f w ∧ 0 < z.im ∧
      ¬ (fun N : ℕ ↦
        ‖(∫ ω, Complex.exp (Complex.I * (1 : ℂ) * matResolvent
            (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)) z 0 0) ∂(P (N + 1))) -
          (1 - (Real.exp (-lam * empiricalDegree f w (N + 1) 0) : ℂ) *
            besselTransform z (fun v ↦ ∫ ω, Complex.exp ((lam : ℂ) *
              weightedResolventFunctional f w
                (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)) z
                (w (N + 1) 0) (v / lam)) ∂(P (N + 1))) 1)‖) =O[atTop]
        (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
  intro f w ε lam z μ₀ P
  have hf_lip : IsLipschitzIERKernel f := isLipschitzIERKernel_const_one
  have hε_eq {N : ℕ} (hN : 2 ≤ N) : ε N = (1 + (N : ℝ) ^ (-(1 / 4 : ℝ))) / (N : ℝ) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hle1 : (1 + (N : ℝ) ^ (-(1 / 4 : ℝ))) / (N : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr
        (by linarith [Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num : -(1 / 4 : ℝ) ≤ 0)])
    dsimp only [ε]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    exact min_eq_right hle1
  have hε : IsSparseScaling ε lam := by
    rw [isSparseScaling_def]
    refine ⟨zero_lt_one, fun N ↦ ?_, ?_⟩
    · by_cases h0 : N = 0
      · simp [ε, h0]
      · simp only [ε, h0, ↓reduceIte]; exact le_min zero_le_one (by positivity)
    · have ht : Tendsto (fun N : ℕ ↦ 1 + (N : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add
          ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
            tendsto_natCast_atTop_atTop)
      refine ht.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hε_eq hN]; field_simp [hN0]
  have hw : HasLimitingWeightLaw w μ₀ := hasLimitingWeightLaw_zero
  have hM : IsIERAdjacencyEnsemble P canonicalBernoulliMatrix ε f w :=
    isIERAdjacencyEnsemble_canonical hf_lip.isIERKernel ((hasLimitingWeightLaw_def w μ₀ ▸ hw).1)
  have hz : 0 < z.im := by simp [z]
  refine ⟨hf_lip, hε, hw, hM, hz, fun hbigO ↦ ?_⟩
  let gReal : ℝ → ℝ := fun v ↦
    (Real.besselJ 1 (2 * Real.sqrt v) / Real.sqrt v) * Real.exp (-100 * v) * (v / 100)
  have hJ1_int : 1 / (2 * 100 ^ 3 : ℝ) ≤ ∫ v in Set.Ioi (0 : ℝ), gReal v := by
    let G : ℕ → ℝ → ℝ := fun k v ↦
      ((-1 : ℝ) ^ k / (100 * (k.factorial : ℝ) * ((k + 1).factorial : ℝ))) *
        (v ^ (k + 1) * Real.exp (-100 * v))
    have hG_int (k : ℕ) : IntegrableOn (G k) (Set.Ioi (0 : ℝ)) :=
      (integral_pow_mul_exp_neg_100 (k + 1)).1.const_mul _
    have hG_val (k : ℕ) :
        ∫ v in Set.Ioi (0 : ℝ), G k v =
          (1 / 100 ^ 3 : ℝ) * ((-1 / 100 : ℝ) ^ k / k.factorial) := by
      dsimp only [G]
      rw [integral_const_mul, (integral_pow_mul_exp_neg_100 (k + 1)).2, div_pow]
      have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
      have hk1f : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
      field_simp [hkf, hk1f]; ring
    have hG_norm_val (k : ℕ) :
        ∫ v in Set.Ioi (0 : ℝ), ‖G k v‖ =
          (1 / 100 ^ 3 : ℝ) * ((1 / 100 : ℝ) ^ k / k.factorial) := by
      have hcongr : Set.EqOn (fun v : ℝ ↦ ‖G k v‖) (fun v ↦ (-1 : ℝ) ^ k * G k v) (Set.Ioi 0) :=
        fun v hv ↦ by
          dsimp only [G]
          rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
            abs_of_pos (by positivity :
              (0 : ℝ) < 100 * (k.factorial : ℝ) * ((k + 1).factorial : ℝ)),
            abs_of_nonneg (mul_nonneg (pow_nonneg (Set.mem_Ioi.mp hv).le (k + 1))
              (Real.exp_pos _).le)]
          have hneg : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
          calc (1 / (100 * (k.factorial : ℝ) * ((k + 1).factorial : ℝ))) *
                (v ^ (k + 1) * Real.exp (-100 * v))
              = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) /
                  (100 * (k.factorial : ℝ) * ((k + 1).factorial : ℝ)) *
                  (v ^ (k + 1) * Real.exp (-100 * v)) := by rw [hneg]
            _ = (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k /
                  (100 * (k.factorial : ℝ) * ((k + 1).factorial : ℝ)) *
                  (v ^ (k + 1) * Real.exp (-100 * v))) := by ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, hG_val]
      rw [show (-1 / 100 : ℝ) ^ k = (-1 : ℝ) ^ k * (1 / 100 : ℝ) ^ k by rw [← mul_pow]; ring]
      calc (-1 : ℝ) ^ k * ((1 / 100 ^ 3 : ℝ) * ((-1 : ℝ) ^ k * (1 / 100 : ℝ) ^ k / k.factorial))
          = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
              ((1 / 100 ^ 3 : ℝ) * ((1 / 100 : ℝ) ^ k / k.factorial)) := by ring
        _ = (1 / 100 ^ 3 : ℝ) * ((1 / 100 : ℝ) ^ k / k.factorial) := by
            rw [← pow_add, show k + k = 2 * k by ring, pow_mul, neg_one_sq, one_pow, one_mul]
    have hG_norm_sum : Summable fun k : ℕ ↦ ∫ v in Set.Ioi (0 : ℝ), ‖G k v‖ := by
      simp_rw [hG_norm_val]; exact (Real.summable_pow_div_factorial (1 / 100)).mul_left _
    have hG_point : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))), (∑' k : ℕ, G k v) = gReal v := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hvs : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
      have hs := ((Real.hasSum_besselJ_natCast 1 (2 * Real.sqrt v)).div_const
        (Real.sqrt v)).mul_right (Real.exp (-100 * v) * (v / 100))
      have hfun : (fun k : ℕ ↦ G k v) = fun k : ℕ ↦
          (-1 : ℝ) ^ k * (2 * Real.sqrt v / 2) ^ (2 * k + 1) /
            ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) / Real.sqrt v *
            (Real.exp (-100 * v) * (v / 100)) := by
        ext k; dsimp [G]
        have hpow : Real.sqrt v ^ (2 * k + 1) = v ^ k * Real.sqrt v := by
          rw [pow_succ, pow_mul, Real.sq_sqrt hv.le]
        rw [show 2 * Real.sqrt v / 2 = Real.sqrt v by ring, hpow, pow_succ]; field_simp [hvs]
      rw [hfun, hs.tsum_eq]; simp only [Nat.cast_one, gReal]; ring
    rw [← integral_congr_ae hG_point,
      ← MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hG_norm_sum]
    simp_rw [hG_val]
    have hexp : HasSum (fun k : ℕ ↦ (-1 / 100 : ℝ) ^ k / k.factorial) (Real.exp (-1 / 100)) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-1 / 100 : ℝ)
    rw [(hexp.mul_left (1 / 100 ^ 3 : ℝ)).tsum_eq]
    linarith [Real.add_one_le_exp (-1 / 100 : ℝ)]
  have hgap_lb (N : ℕ) (hN : 1 ≤ N) :
      (1 / (4 * 100 ^ 3 : ℝ)) * (((N + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) -
        2 * (((N + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ≤
        ‖(∫ ω, Complex.exp (Complex.I * (1 : ℂ) * matResolvent
            (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)) z 0 0) ∂(P (N + 1))) -
          (1 - (Real.exp (-lam * empiricalDegree f w (N + 1) 0) : ℂ) *
            besselTransform z (fun v ↦ ∫ ω, Complex.exp ((lam : ℂ) *
              weightedResolventFunctional f w
                (sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω)) z
                (w (N + 1) 0) (v / lam)) ∂(P (N + 1))) 1)‖ := by
    set n := N + 1
    have hn2 : 2 ≤ n := by omega
    have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    set δ : ℝ := (n : ℝ) ^ (-(1 / 4 : ℝ))
    have hδ_pos : 0 < δ := by positivity
    have hδ_le : δ ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    let p : Fin n → Fin n → ℝ := fun a b ↦ ierEdgeProb (ε n) f (w n) a.val b.val
    have hp_val (a b : Fin n) : p a b = (1 + δ) / (n : ℝ) := by
      have h0 : 0 ≤ ε n * f (w n a.val) (w n b.val) := by rw [hε_eq hn2]; dsimp [f]; positivity
      have h1 : ε n * f (w n a.val) (w n b.val) ≤ 1 := by
        rw [hε_eq hn2]; dsimp [f]; rw [mul_one, div_le_one hn_pos]; change 1 + δ ≤ (n : ℝ); linarith
      dsimp only [p]; rw [ierEdgeProb_eq_mul_of_le_one h0 h1, hε_eq hn2]; dsimp [f, δ]; ring
    have hp_symm (a b : Fin n) : p a b = p b a ∧ 0 ≤ p a b ∧ p a b ≤ 1 := by
      rw [hp_val a b, hp_val b a]
      exact ⟨rfl, by positivity, (div_le_one hn_pos).mpr (by linarith)⟩
    have hp_max (a b : Fin n) : p a b ≤ 2 / (n : ℝ) := by
      rw [hp_val a b]; exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    let μ := canonicalBernoulliMeasure p
    let A : canonicalBernoulliSpace n → Matrix (Fin n) (Fin n) ℝ := fun σ ↦
      sparseScaledAdj lam (canonicalBernoulliMatrix n σ)
    have hA_eq (σ : canonicalBernoulliSpace n) : A σ = canonicalBernoulliMatrix n σ := by
      simp [A, sparseScaledAdj_def, lam]
    have hA_symm (σ : canonicalBernoulliSpace n) : (A σ).IsSymm :=
      hM.isSymm_sparseScaledAdj lam n σ
    let H_p : ℝ → ℂ := fun v ↦ ∫ σ, Complex.exp (∑ k : Fin n,
      (p k 0 : ℂ) * (Complex.exp (Complex.I * ((v / lam : ℝ) : ℂ) * matResolvent (A σ) z k k) -
        1)) ∂μ
    let H_lam : ℝ → ℂ := fun v ↦ ∫ σ, Complex.exp (-(lam : ℂ) * empiricalDegree f w n 0 +
      (lam : ℂ) * weightedResolventFunctional f w (A σ) z (w n 0) (v / lam)) ∂μ
    have hemp_deg : empiricalDegree f w n 0 = 1 := by
      simp only [empiricalDegree_apply, f, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]; field_simp [hn_ne]
    have hH_lam_eq :
        (Real.exp (-lam * empiricalDegree f w n 0) : ℂ) *
          besselTransform z (fun v ↦ ∫ ω, Complex.exp ((lam : ℂ) *
            weightedResolventFunctional f w (A ω) z (w n 0) (v / lam)) ∂(P n)) 1 =
          besselTransform z H_lam 1 := by
      rw [besselTransform_def, besselTransform_def, ← mul_assoc, mul_comm _ (Real.sqrt 1 : ℂ),
        mul_assoc, ← integral_const_mul]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
      rw [mul_left_comm, ← integral_const_mul]
      dsimp only [H_lam]; congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ by
        dsimp only; rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring)
    rw [hH_lam_eq]
    have hcore := canonical_expected_exp_matResolvent_approx (N := n) (lam := lam) zero_lt_one
      hp_symm (by positivity) hp_max hz 0 zero_le_one
    have hcore_le :
        ‖(∫ σ, Complex.exp (Complex.I * (1 : ℂ) * matResolvent (A σ) z 0 0) ∂μ) -
          (1 - besselTransform z H_p 1)‖ ≤ 2 * (((n : ℝ)) ^ (-(1 / 2 : ℝ))) := by
      have hsqz : Real.sqrt z.im = 10 := by
        rw [show z.im = 10 ^ 2 by simp [z]; norm_num, Real.sqrt_sq (by norm_num)]
      have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hinv_le : (n : ℝ)⁻¹ ≤ (Real.sqrt (n : ℝ))⁻¹ := by
        have h1 : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast Nat.succ_pos N)
        nth_rw 1 [show (n : ℝ) = Real.sqrt n * Real.sqrt n from
          (Real.mul_self_sqrt hn_pos.le).symm]
        rw [mul_inv]
        exact mul_le_of_le_one_right (inv_nonneg.mpr hsqn.le) (inv_le_one_of_one_le₀ h1)
      have hrpow_eq : (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg hn_pos.le]
      have h1 : 2 * p 0 0 / 10 ≤ (Real.sqrt (n : ℝ))⁻¹ := by
        calc 2 * p 0 0 / 10 ≤ 2 * (2 / (n : ℝ)) / 10 := by gcongr; exact hp_max 0 0
          _ ≤ 1 * (Real.sqrt (n : ℝ))⁻¹ := by
              rw [show 2 * (2 / (n : ℝ)) / 10 = (2 / 5 : ℝ) * (n : ℝ)⁻¹ by ring]
              exact mul_le_mul (by norm_num) hinv_le (by positivity) zero_le_one
          _ = _ := one_mul _
      have h2 : (2 * p 0 0 + 4 * (n : ℝ) * Real.sqrt n * (2 / (n : ℝ)) ^ 2 +
          4 * (n : ℝ) * (2 / (n : ℝ)) ^ 2 + 4 * (2 / (n : ℝ))) / (100 ^ 2 * 10) ≤
          (Real.sqrt (n : ℝ))⁻¹ := by
        have hn_sq : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn_pos.le).symm
        have ha : 2 * p 0 0 ≤ 4 * (Real.sqrt (n : ℝ))⁻¹ :=
          (mul_le_mul_of_nonneg_left (hp_max 0 0) two_pos.le).trans
            ((mul_le_mul_of_nonneg_left hinv_le (by norm_num)).trans_eq' (by ring))
        have hb : 4 * (n : ℝ) * Real.sqrt n * (2 / (n : ℝ)) ^ 2 =
            16 * (Real.sqrt (n : ℝ))⁻¹ := by
          calc _ = 16 * (Real.sqrt (n : ℝ) / (n : ℝ)) := by field_simp [hn_ne]; ring
            _ = 16 * (Real.sqrt (n : ℝ) / (Real.sqrt n * Real.sqrt n)) := by rw [← hn_sq]
            _ = _ := by field_simp [hsqn.ne']
        have hc : 4 * (n : ℝ) * (2 / (n : ℝ)) ^ 2 ≤ 16 * (Real.sqrt (n : ℝ))⁻¹ := by
          rw [show 4 * (n : ℝ) * (2 / (n : ℝ)) ^ 2 = 16 * (n : ℝ)⁻¹ by field_simp [hn_ne]; ring]
          exact mul_le_mul_of_nonneg_left hinv_le (by norm_num)
        have hd : 4 * (2 / (n : ℝ)) ≤ 8 * (Real.sqrt (n : ℝ))⁻¹ := by
          rw [show 4 * (2 / (n : ℝ)) = 8 * (n : ℝ)⁻¹ by ring]
          exact mul_le_mul_of_nonneg_left hinv_le (by norm_num)
        calc _ ≤ 44 * (Real.sqrt (n : ℝ))⁻¹ / (100 ^ 2 * 10) := by gcongr; linarith
          _ ≤ 1 * (Real.sqrt (n : ℝ))⁻¹ := by
              rw [div_eq_mul_inv, mul_right_comm]
              exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = _ := one_mul _
      refine hcore.trans ?_
      rw [Real.sqrt_one, mul_one, hsqz, show lam = 1 from rfl, show z.im = 100 by simp [z],
        one_mul, ← hrpow_eq]; linarith
    let g : canonicalBernoulliSpace n → ℝ → ℂ := fun σ v ↦ resolventFunctionalG (A σ) v z - 1
    have hNc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    have hg_eq (σ : canonicalBernoulliSpace n) (v : ℝ) :
        -(lam : ℂ) * empiricalDegree f w n 0 +
          (lam : ℂ) * weightedResolventFunctional f w (A σ) z (w n 0) (v / lam) = g σ v := by
      dsimp only [g]; rw [hemp_deg, weightedResolventFunctional_apply, resolventFunctionalG_apply]
      dsimp [lam, f]; simp only [one_mul, mul_one, div_one]; ring
    have hp_sum_eq (σ : canonicalBernoulliSpace n) (v : ℝ) :
        ∑ k : Fin n, (p k 0 : ℂ) *
          (Complex.exp (Complex.I * ((v / lam : ℝ) : ℂ) * matResolvent (A σ) z k k) - 1) =
          ((1 + δ : ℝ) : ℂ) * g σ v := by
      have hterm (k : Fin n) : (p k 0 : ℂ) = (((1 + δ : ℝ) : ℂ) * ((n : ℂ))⁻¹) := by
        rw [hp_val k 0]; push_cast; ring
      simp_rw [hterm, ← Finset.mul_sum]
      dsimp only [g]; rw [resolventFunctionalG_apply]; dsimp [lam]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, div_one, mul_assoc, mul_sub, inv_mul_cancel₀ hNc]
    have hg_re_le (σ : canonicalBernoulliSpace n) {v : ℝ} (hv : 0 ≤ v) : (g σ v).re ≤ 0 := by
      change (resolventFunctionalG (A σ) v z - 1).re ≤ 0
      rw [Complex.sub_re, Complex.one_re, sub_nonpos]
      exact (Complex.re_le_norm _).trans (norm_resolventFunctionalG_le_one (A σ) (hA_symm σ) hv hz)
    have hg_norm (σ : canonicalBernoulliSpace n) {v : ℝ} (hv : 0 ≤ v) : ‖g σ v‖ ≤ v / 100 := by
      have hid : g σ v = ((n : ℂ))⁻¹ * ∑ i : Fin n,
          (Complex.exp (Complex.I * (v : ℂ) * matResolvent (A σ) z i i) - 1) := by
        dsimp [g]; rw [resolventFunctionalG_apply, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ hNc]
      rw [hid, norm_mul, norm_inv, Complex.norm_natCast]
      have hterm (i : Fin n) :
          ‖Complex.exp (Complex.I * (v : ℂ) * matResolvent (A σ) z i i) - 1‖ ≤ v / 100 := by
        have hre : (Complex.I * (v : ℂ) * matResolvent (A σ) z i i).re ≤ 0 := by
          have := norm_exp_I_mul_le_one hv (im_matResolvent_self_pos (hA_symm σ) hz i).le
          rwa [Complex.norm_exp, Real.exp_le_one_iff] at this
        refine (norm_exp_sub_one_le_of_re_nonpos hre).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hv]
        exact (mul_le_mul_of_nonneg_left
          (by simpa [z] using norm_matResolvent_apply_le (hA_symm σ) hz i i) hv).trans_eq (by ring)
      calc ((n : ℝ))⁻¹ * ‖∑ i : Fin n, _‖
          ≤ ((n : ℝ))⁻¹ * ∑ _i : Fin n, (v / 100) := mul_le_mul_of_nonneg_left
              ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm i))
              (inv_nonneg.mpr hn_pos.le)
        _ = v / 100 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_ne]
    have hg_lin_exp (v : ℝ) (hv : 0 ≤ v) :
        ∫ σ, ‖g σ v + (v / 100 : ℂ)‖ ∂μ ≤ (v / 100) ^ 2 + 2 * v / 100 ^ 2 := by
      have hpt (σ : canonicalBernoulliSpace n) :
          ‖g σ v + (v / 100 : ℂ)‖ ≤ (v / 100) ^ 2 +
            (v / 100 ^ 2) * ((n : ℝ))⁻¹ *
              ∑ k : Fin n, Real.sqrt (∑ l : Fin n, (A σ l k) ^ 2) := by
        have hI2 : Complex.I * (v : ℂ) * (Complex.I / 100) = -(v / 100 : ℂ) := by
          rw [show Complex.I * (v : ℂ) * (Complex.I / 100) =
            (Complex.I * Complex.I) * (v / 100 : ℂ) by ring, Complex.I_mul_I]; ring
        have hid : g σ v + (v / 100 : ℂ) = ((n : ℂ))⁻¹ * ∑ k : Fin n,
            ((Complex.exp (Complex.I * (v : ℂ) * matResolvent (A σ) z k k) -
              (1 + Complex.I * (v : ℂ) * matResolvent (A σ) z k k)) +
              Complex.I * (v : ℂ) * (matResolvent (A σ) z k k - Complex.I / 100)) := by
          have heq_k (k : Fin n) :
              (Complex.exp (Complex.I * (v : ℂ) * matResolvent (A σ) z k k) -
                (1 + Complex.I * (v : ℂ) * matResolvent (A σ) z k k)) +
                Complex.I * (v : ℂ) * (matResolvent (A σ) z k k - Complex.I / 100) =
                Complex.exp (Complex.I * (v : ℂ) * matResolvent (A σ) z k k) - 1 +
                  (v / 100 : ℂ) := by linear_combination -hI2
          simp_rw [heq_k]; dsimp only [g]
          rw [resolventFunctionalG_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            nsmul_eq_mul, mul_one, mul_add, mul_sub, inv_mul_cancel₀ hNc, inv_mul_cancel_left₀ hNc]
        rw [hid, norm_mul, norm_inv, Complex.norm_natCast]
        have hterm (k : Fin n) :
            ‖(Complex.exp (Complex.I * (v : ℂ) * matResolvent (A σ) z k k) -
                (1 + Complex.I * (v : ℂ) * matResolvent (A σ) z k k)) +
                Complex.I * (v : ℂ) * (matResolvent (A σ) z k k - Complex.I / 100)‖ ≤
              (v / 100) ^ 2 + (v / 100 ^ 2) * Real.sqrt (∑ l : Fin n, (A σ l k) ^ 2) := by
          have h1 : ‖Complex.exp (Complex.I * (v : ℂ) * matResolvent (A σ) z k k) -
              (1 + Complex.I * (v : ℂ) * matResolvent (A σ) z k k)‖ ≤ (v / 100) ^ 2 := by
            have hre : (Complex.I * (v : ℂ) * matResolvent (A σ) z k k).re ≤ 0 := by
              have := norm_exp_I_mul_le_one hv (im_matResolvent_self_pos (hA_symm σ) hz k).le
              rwa [Complex.norm_exp, Real.exp_le_one_iff] at this
            refine (norm_exp_sub_one_sub_le_sq_of_re_nonpos hre).trans ?_
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_of_nonneg hv]
            exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left
              (by simpa [z] using norm_matResolvent_apply_le (hA_symm σ) hz k k) hv).trans_eq
              (by ring)) 2
          have h2 : ‖matResolvent (A σ) z k k - Complex.I / 100‖ ≤
              (100 ^ 2 : ℝ)⁻¹ * Real.sqrt (∑ l : Fin n, (A σ l k) ^ 2) := by
            have hunit_det : IsUnit ((A σ).map Complex.ofReal - z • 1).det :=
              (Matrix.isUnit_iff_isUnit_det _).mp
                ((isHermitian_map_ofReal (hA_symm σ)).isUnit_sub_smul_one_of_im_ne_zero (z := z)
                  (by simp [z]))
            have hres_eq : matResolvent (A σ) z - (-z⁻¹) • (1 : Matrix (Fin n) (Fin n) ℂ) =
                matResolvent (A σ) z * (z⁻¹ • (A σ).map Complex.ofReal) := by
              have hz0 : z ≠ 0 := by simp [z]
              have hmul : ((A σ).map Complex.ofReal - z • 1) *
                  (matResolvent (A σ) z - (-z⁻¹) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
                  z⁻¹ • (A σ).map Complex.ofReal := by
                rw [mul_sub, matResolvent_def,
                  Matrix.mul_nonsing_inv ((A σ).map Complex.ofReal - z • 1) hunit_det, sub_mul,
                  Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, smul_smul,
                  mul_neg, mul_inv_cancel₀ hz0]
                ext i j; simp [Matrix.one_apply]
              have hleft := congrArg (fun X ↦ matResolvent (A σ) z * X) hmul
              simp_rw [matResolvent_def] at hleft ⊢
              rwa [← Matrix.mul_assoc,
                Matrix.nonsing_inv_mul ((A σ).map Complex.ofReal - z • 1) hunit_det,
                Matrix.one_mul] at hleft
            have hkk : matResolvent (A σ) z k k - Complex.I / 100 =
                z⁻¹ * ∑ l : Fin n, matResolvent (A σ) z k l * (A σ l k : ℂ) := by
              have h0 := congrFun (congrFun hres_eq k) k
              have hIz : -z⁻¹ = Complex.I / 100 := by
                simp only [z]; have hI := Complex.I_ne_zero; field_simp [hI]; rw [Complex.I_sq]
              simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
                smul_eq_mul, mul_one, hIz, Matrix.mul_apply, Matrix.map_apply] at h0
              rw [h0, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
            rw [hkk, norm_mul, norm_inv, show ‖z‖ = 100 by simp [z]]
            have hward : ∑ l : Fin n, ‖matResolvent (A σ) z k l‖ ^ 2 ≤ (100⁻¹ : ℝ) ^ 2 := by
              have hsym_kl (l : Fin n) : matResolvent (A σ) z k l = matResolvent (A σ) z l k := by
                have htr : (matResolvent (A σ) z).transpose = matResolvent (A σ) z := by
                  rw [matResolvent_def, Matrix.transpose_nonsing_inv]
                  congr 1; ext a b; simp [(hA_symm σ).apply b a, Matrix.one_apply, eq_comm]
                simpa [Matrix.transpose_apply] using congrFun (congrFun htr l) k
              simp_rw [hsym_kl, ward_identity (hA_symm σ) hz k]
              have him : (matResolvent (A σ) z k k).im ≤ 100⁻¹ :=
                ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans
                  (by simpa [z] using norm_matResolvent_apply_le (hA_symm σ) hz k k)
              rw [show z.im = 100 by simp [z], sq]
              exact (div_le_div_of_nonneg_right him (by norm_num)).trans_eq (by ring)
            have hcs : ‖∑ l : Fin n, matResolvent (A σ) z k l * (A σ l k : ℂ)‖ ≤
                100⁻¹ * Real.sqrt (∑ l : Fin n, (A σ l k) ^ 2) := by
              have hs1 : ‖∑ l : Fin n, matResolvent (A σ) z k l * (A σ l k : ℂ)‖ ≤
                  ∑ l : Fin n, ‖matResolvent (A σ) z k l‖ * |A σ l k| :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ by
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
              have hsq_le : ‖∑ l : Fin n, matResolvent (A σ) z k l * (A σ l k : ℂ)‖ ^ 2 ≤
                  (100⁻¹ * Real.sqrt (∑ l : Fin n, (A σ l k) ^ 2)) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
                refine (pow_le_pow_left₀ (norm_nonneg _) hs1 2).trans
                  ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans ?_)
                rw [show ∑ l : Fin n, |A σ l k| ^ 2 = ∑ l : Fin n, (A σ l k) ^ 2 from
                  Finset.sum_congr rfl fun l _ ↦ sq_abs _]
                exact mul_le_mul_of_nonneg_right hward (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              exact le_of_sq_le_sq hsq_le (by positivity)
            exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by ring)
          refine (norm_add_le _ _).trans (add_le_add h1 ?_)
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg hv]
          exact (mul_le_mul_of_nonneg_left h2 hv).trans_eq (by ring)
        calc ((n : ℝ))⁻¹ * ‖∑ k : Fin n, _‖
            ≤ ((n : ℝ))⁻¹ * ∑ k : Fin n,
                ((v / 100) ^ 2 + (v / 100 ^ 2) * Real.sqrt (∑ l : Fin n, (A σ l k) ^ 2)) :=
              mul_le_mul_of_nonneg_left
                ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hterm k))
                (inv_nonneg.mpr hn_pos.le)
          _ = (v / 100) ^ 2 + (v / 100 ^ 2) * ((n : ℝ))⁻¹ *
                ∑ k : Fin n, Real.sqrt (∑ l : Fin n, (A σ l k) ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, ← Finset.mul_sum, mul_add, inv_mul_cancel_left₀ hn_ne]; ring
      refine (integral_mono (integrable_of_fintype_discrete μ _)
        (integrable_of_fintype_discrete μ _) hpt).trans ?_
      rw [integral_add (integrable_const _) ((integrable_of_fintype_discrete μ _).const_mul _),
        integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul,
        integral_finset_sum_real_local Finset.univ fun _ _ ↦ integrable_of_fintype_discrete μ _]
      have hcol_int (k : Fin n) : ∫ σ, Real.sqrt (∑ l : Fin n, (A σ l k) ^ 2) ∂μ ≤ 2 := by
        have hsq := sq_integral_le_integral_sq_local
          (integrable_of_fintype_discrete μ fun σ ↦ Real.sqrt (∑ l : Fin n, (A σ l k) ^ 2))
          (integrable_of_fintype_discrete μ _)
        have hsq_eq : (fun σ : canonicalBernoulliSpace n ↦
            (Real.sqrt (∑ l : Fin n, (A σ l k) ^ 2)) ^ 2) = fun σ ↦ ∑ l : Fin n, (A σ l k) ^ 2 :=
          funext fun σ ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        rw [hsq_eq, integral_finset_sum_real_local Finset.univ
          fun _ _ ↦ integrable_of_fintype_discrete μ _] at hsq
        have hsum_le : ∑ l : Fin n, ∫ σ, (A σ l k) ^ 2 ∂μ ≤ 2 := by
          have hterm (l : Fin n) : ∫ σ, (A σ l k) ^ 2 ∂μ ≤ 2 / (n : ℝ) := by
            have hsq' (σ) : (A σ l k) ^ 2 = canonicalBernoulliMatrix n σ l k := by
              rw [hA_eq σ]; exact (hM.symmBernoulli n).entry_sq σ l k
            simp_rw [hsq']; exact ((hM.symmBernoulli n).integral_entry l k).le.trans (hp_max l k)
          calc ∑ l : Fin n, ∫ σ, (A σ l k) ^ 2 ∂μ
              ≤ ∑ _l : Fin n, (2 / (n : ℝ)) := Finset.sum_le_sum fun l _ ↦ hterm l
            _ = 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                field_simp [hn_ne]
        exact le_of_sq_le_sq (hsq.trans (hsum_le.trans (by norm_num))) (by norm_num)
      have hsum_cols : ∑ k : Fin n, ∫ σ, Real.sqrt (∑ l : Fin n, (A σ l k) ^ 2) ∂μ ≤ (n : ℝ) * 2 :=
        (Finset.sum_le_sum fun k _ ↦ hcol_int k).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      have hmul : (v / 100 ^ 2) * ((n : ℝ))⁻¹ *
          ∑ k : Fin n, ∫ σ, Real.sqrt (∑ l : Fin n, (A σ l k) ^ 2) ∂μ ≤ 2 * v / 100 ^ 2 :=
        (mul_le_mul_of_nonneg_left hsum_cols (by positivity)).trans_eq (by field_simp [hn_ne])
      linarith
    let R : ℝ → ℂ := fun v ↦ (H_p v - H_lam v) + (δ : ℂ) * (v / 100 : ℂ)
    have hR_le {v : ℝ} (hv : 0 ≤ v) :
        ‖R v‖ ≤ δ * (3 * (v / 100) ^ 2 + 2 * v / 100 ^ 2) := by
      have hHp_eq : H_p v = ∫ σ, Complex.exp (((1 + δ : ℝ) : ℂ) * g σ v) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ by dsimp only; rw [hp_sum_eq σ v])
      have hHlam_eq : H_lam v = ∫ σ, Complex.exp (g σ v) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ by dsimp only; rw [hg_eq σ v])
      dsimp only [R]
      rw [hHp_eq, hHlam_eq, ← integral_sub (integrable_of_fintype_discrete μ _)
        (integrable_of_fintype_discrete μ _),
        show (δ : ℂ) * (v / 100 : ℂ) = ∫ _σ, (δ : ℂ) * (v / 100 : ℂ) ∂μ by simp,
        ← integral_add (integrable_of_fintype_discrete μ _) (integrable_const _)]
      have hpt (σ : canonicalBernoulliSpace n) :
          ‖(Complex.exp (((1 + δ : ℝ) : ℂ) * g σ v) - Complex.exp (g σ v)) +
              (δ : ℂ) * (v / 100 : ℂ)‖ ≤
            δ * ((v / 100) ^ 2 + (v / 100) ^ 2) + δ * ‖g σ v + (v / 100 : ℂ)‖ := by
        have hdecomp :
            (Complex.exp (((1 + δ : ℝ) : ℂ) * g σ v) - Complex.exp (g σ v)) +
              (δ : ℂ) * (v / 100 : ℂ) =
              Complex.exp (g σ v) * (Complex.exp ((δ : ℂ) * g σ v) - (1 + (δ : ℂ) * g σ v)) +
                (Complex.exp (g σ v) - 1) * ((δ : ℂ) * g σ v) +
                (δ : ℂ) * (g σ v + (v / 100 : ℂ)) := by
          rw [show ((1 + δ : ℝ) : ℂ) * g σ v = g σ v + (δ : ℂ) * g σ v by push_cast; ring,
            Complex.exp_add]; ring
        rw [hdecomp]
        have hg_re := hg_re_le σ hv
        have hδg_re : ((δ : ℂ) * g σ v).re ≤ 0 := by
          rw [Complex.re_ofReal_mul]; exact mul_nonpos_of_nonneg_of_nonpos hδ_pos.le hg_re
        have ht1 : ‖Complex.exp (g σ v) *
            (Complex.exp ((δ : ℂ) * g σ v) - (1 + (δ : ℂ) * g σ v))‖ ≤ δ * (v / 100) ^ 2 := by
          rw [norm_mul]
          have h2 : ‖Complex.exp ((δ : ℂ) * g σ v) - (1 + (δ : ℂ) * g σ v)‖ ≤
              δ * (v / 100) ^ 2 := by
            refine (norm_exp_sub_one_sub_le_sq_of_re_nonpos hδg_re).trans ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le, mul_pow]
            exact mul_le_mul (by rw [sq]; exact mul_le_of_le_one_right hδ_pos.le hδ_le)
              (pow_le_pow_left₀ (norm_nonneg _) (hg_norm σ hv) 2) (by positivity) (by positivity)
          exact (mul_le_mul (norm_exp_le_one_of_re_nonpos hg_re) h2 (norm_nonneg _)
            zero_le_one).trans_eq (one_mul _)
        have ht2 : ‖(Complex.exp (g σ v) - 1) * ((δ : ℂ) * g σ v)‖ ≤ δ * (v / 100) ^ 2 := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
          exact (mul_le_mul ((norm_exp_sub_one_le_of_re_nonpos hg_re).trans (hg_norm σ hv))
            (mul_le_mul_of_nonneg_left (hg_norm σ hv) hδ_pos.le) (by positivity)
            (by positivity)).trans_eq (by ring)
        have ht3 : ‖(δ : ℂ) * (g σ v + (v / 100 : ℂ))‖ = δ * ‖g σ v + (v / 100 : ℂ)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
        exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
          (by rw [ht3]; exact (add_le_add (add_le_add ht1 ht2) le_rfl).trans_eq (by ring))
      refine (norm_integral_le_integral_norm _).trans ?_
      have hm := integral_mono (integrable_of_fintype_discrete μ _)
        (integrable_of_fintype_discrete μ _) hpt
      rw [integral_add (integrable_const _) ((integrable_of_fintype_discrete μ _).const_mul _),
        integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul] at hm
      nlinarith [hg_lin_exp v hv]
    have hK_le {v : ℝ} (hv : 0 < v) :
        ‖((Real.besselJ 1 (2 * Real.sqrt (1 * v)) / Real.sqrt v : ℝ) : ℂ) *
          Complex.exp (Complex.I * (v : ℂ) * z)‖ ≤ Real.exp (-100 * v) := by
      have hre : (Complex.I * (v : ℂ) * z).re = -100 * v := by simp [z, Complex.mul_re]; ring
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, one_mul, Complex.norm_exp, hre]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (abs_besselJ_one_div_sqrt_le_one hv)
    have hint_real : IntegrableOn gReal (Set.Ioi 0) := by
      have hbj : Continuous (Real.besselJ 1) := by simpa using Real.continuous_besselJ_int 1
      have hmeas : AEStronglyMeasurable gReal (volume.restrict (Set.Ioi 0)) :=
        ((ContinuousOn.div
          ((hbj.comp (continuous_const.mul Real.continuous_sqrt)).continuousOn)
          (by fun_prop) fun v hv ↦ (Real.sqrt_pos.mpr hv).ne').mul (by fun_prop)).mul
          (by fun_prop) |>.aestronglyMeasurable measurableSet_Ioi
      refine Integrable.mono' ((integral_pow_mul_exp_neg_100 1).1.const_mul (1 / 100 : ℝ)) hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      rw [Real.norm_eq_abs]; dsimp only [gReal]
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (div_nonneg hv.le (by norm_num))]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (abs_besselJ_one_div_sqrt_le_one hv) (Real.exp_pos _).le)
        (div_nonneg hv.le (by norm_num))).trans_eq (by simp only [pow_one]; ring)
    have hexp_z (v : ℝ) : Complex.exp (Complex.I * (v : ℂ) * z) = (Real.exp (-100 * v) : ℂ) := by
      have harg : Complex.I * (v : ℂ) * z = ((-100 * v : ℝ) : ℂ) := by
        simp only [z]
        rw [show Complex.I * (v : ℂ) * ((100 : ℂ) * Complex.I) =
          ((100 : ℂ) * (v : ℂ)) * (Complex.I * Complex.I) by ring, Complex.I_mul_I]
        push_cast; ring
      rw [harg, Complex.ofReal_exp]
    have hint_lin : IntegrableOn (fun v : ℝ ↦
        ((Real.besselJ 1 (2 * Real.sqrt (1 * v)) / Real.sqrt v : ℝ) : ℂ) *
          Complex.exp (Complex.I * (v : ℂ) * z) * (-(δ : ℂ) * (v / 100 : ℂ))) (Set.Ioi 0) := by
      refine ((Complex.ofRealCLM.integrable_comp hint_real).const_mul (-(δ : ℂ))).congr
        (Filter.Eventually.of_forall fun v ↦ ?_)
      simp only [Complex.ofRealCLM_apply, gReal, one_mul, hexp_z]
      push_cast; ring
    have hHp_meas : AEStronglyMeasurable H_p (volume.restrict (Set.Ioi 0)) :=
      (continuous_finset_sum_local Finset.univ fun _ _ ↦ by fun_prop).aestronglyMeasurable.congr
        (Filter.Eventually.of_forall fun v ↦
          (integral_fintype (integrable_of_fintype_discrete μ _)).symm)
    have hHlam_meas : AEStronglyMeasurable H_lam (volume.restrict (Set.Ioi 0)) :=
      (continuous_finset_sum_local Finset.univ fun _ _ ↦ by
        simp only [weightedResolventFunctional_apply]; fun_prop).aestronglyMeasurable.congr
        (Filter.Eventually.of_forall fun v ↦
          (integral_fintype (integrable_of_fintype_discrete μ _)).symm)
    have hHp_bdd : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖H_p v‖ ≤ (1 : ℝ) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦
        (norm_integral_le_of_norm_le (integrable_const (1 : ℝ))
          (Filter.Eventually.of_forall fun σ ↦ by
            rw [hp_sum_eq σ v]; refine norm_exp_le_one_of_re_nonpos ?_
            rw [Complex.re_ofReal_mul]
            exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
              (hg_re_le σ hv.le))).trans_eq (by simp)
    have hHlam_bdd : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖H_lam v‖ ≤ (1 : ℝ) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦
        (norm_integral_le_of_norm_le (integrable_const (1 : ℝ))
          (Filter.Eventually.of_forall fun σ ↦ by
            rw [hg_eq σ v]; exact norm_exp_le_one_of_re_nonpos (hg_re_le σ hv.le))).trans_eq
          (by simp)
    have hint_diff : IntegrableOn (fun v : ℝ ↦
        ((Real.besselJ 1 (2 * Real.sqrt (1 * v)) / Real.sqrt v : ℝ) : ℂ) *
          Complex.exp (Complex.I * (v : ℂ) * z) * (H_p v - H_lam v)) (Set.Ioi 0) :=
      integrableOn_besselKernel_mul hz 1 (M := 2) (hHp_meas.sub hHlam_meas)
        (by filter_upwards [hHp_bdd, hHlam_bdd] with v h1 h2
            exact (norm_sub_le _ _).trans (by linarith))
    have hint_R : IntegrableOn (fun v : ℝ ↦
        ((Real.besselJ 1 (2 * Real.sqrt (1 * v)) / Real.sqrt v : ℝ) : ℂ) *
          Complex.exp (Complex.I * (v : ℂ) * z) * R v) (Set.Ioi 0) := by
      have heq : (fun v : ℝ ↦
          ((Real.besselJ 1 (2 * Real.sqrt (1 * v)) / Real.sqrt v : ℝ) : ℂ) *
            Complex.exp (Complex.I * (v : ℂ) * z) * R v) =
          fun v ↦
            ((Real.besselJ 1 (2 * Real.sqrt (1 * v)) / Real.sqrt v : ℝ) : ℂ) *
              Complex.exp (Complex.I * (v : ℂ) * z) * (H_p v - H_lam v) -
            ((Real.besselJ 1 (2 * Real.sqrt (1 * v)) / Real.sqrt v : ℝ) : ℂ) *
              Complex.exp (Complex.I * (v : ℂ) * z) * (-(δ : ℂ) * (v / 100 : ℂ)) := by
        ext v; dsimp [R]; ring
      rw [heq]; exact hint_diff.sub hint_lin
    have hsplit_B : besselTransform z H_p 1 - besselTransform z H_lam 1 =
        besselTransform z (fun v ↦ -(δ : ℂ) * (v / 100 : ℂ)) 1 + besselTransform z R 1 := by
      rw [besselTransform_sub_of_bdd hz hHp_meas hHlam_meas hHp_bdd hHlam_bdd 1,
        ← besselTransform_add 1 hint_lin hint_R]
      congr 1; ext v; dsimp [R]; ring
    have hmain_re :
        (1 / (2 * 100 ^ 3 : ℝ)) * δ ≤
          -(besselTransform z (fun v ↦ -(δ : ℂ) * (v / 100 : ℂ)) 1).re := by
      have hb_eq : besselTransform z (fun v ↦ -(δ : ℂ) * (v / 100 : ℂ)) 1 =
          -((δ : ℂ) * ∫ v in Set.Ioi (0 : ℝ), (gReal v : ℂ)) := by
        rw [besselTransform_def, Real.sqrt_one, Complex.ofReal_one, one_mul,
          ← integral_const_mul, ← integral_neg]
        refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
        rw [one_mul, hexp_z]; dsimp only [gReal]; push_cast; ring
      have hre_int : (∫ v in Set.Ioi (0 : ℝ), (gReal v : ℂ)).re =
          ∫ v in Set.Ioi (0 : ℝ), gReal v := by
        simpa [Complex.reCLM_apply] using
          (Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hint_real)).symm
      rw [hb_eq, Complex.neg_re, neg_neg, Complex.re_ofReal_mul, hre_int]
      exact le_of_eq_of_le (mul_comm _ _) (mul_le_mul_of_nonneg_left hJ1_int hδ_pos.le)
    have hR_norm : ‖besselTransform z R 1‖ ≤ (1 / (4 * 100 ^ 3 : ℝ)) * δ := by
      rw [besselTransform_def, Real.sqrt_one, Complex.ofReal_one, one_mul]
      have hdom : IntegrableOn (fun v : ℝ ↦
          δ * (3 / 100 ^ 2 * (v ^ 2 * Real.exp (-100 * v)) +
            2 / 100 ^ 2 * (v ^ 1 * Real.exp (-100 * v)))) (Set.Ioi 0) :=
        (((integral_pow_mul_exp_neg_100 2).1.const_mul _).add
          ((integral_pow_mul_exp_neg_100 1).1.const_mul _)).const_mul δ
      refine (norm_integral_le_of_norm_le hdom
        ((ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦ by
          rw [norm_mul]
          exact (mul_le_mul (hK_le hv) (hR_le hv.le) (norm_nonneg _)
            (Real.exp_pos _).le).trans_eq (by simp only [pow_one]; ring))).trans ?_
      rw [integral_const_mul, integral_add ((integral_pow_mul_exp_neg_100 2).1.const_mul _)
        ((integral_pow_mul_exp_neg_100 1).1.const_mul _), integral_const_mul, integral_const_mul,
        (integral_pow_mul_exp_neg_100 2).2, (integral_pow_mul_exp_neg_100 1).2]
      norm_num; exact (mul_le_mul_of_nonneg_left (by norm_num) hδ_pos.le).trans_eq (mul_comm _ _)
    have hB_lb : (1 / (4 * 100 ^ 3 : ℝ)) * δ ≤
        ‖besselTransform z H_p 1 - besselTransform z H_lam 1‖ := by
      have hre : (1 / (4 * 100 ^ 3 : ℝ)) * δ ≤
          -(besselTransform z H_p 1 - besselTransform z H_lam 1).re := by
        rw [hsplit_B, Complex.add_re, neg_add]
        linarith [neg_le_neg ((Complex.re_le_norm (besselTransform z R 1)).trans hR_norm)]
      exact hre.trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
    have htri :
        ‖besselTransform z H_p 1 - besselTransform z H_lam 1‖ -
          ‖(∫ σ, Complex.exp (Complex.I * (1 : ℂ) * matResolvent (A σ) z 0 0) ∂μ) -
            (1 - besselTransform z H_p 1)‖ ≤
          ‖(∫ σ, Complex.exp (Complex.I * (1 : ℂ) * matResolvent (A σ) z 0 0) ∂μ) -
            (1 - besselTransform z H_lam 1)‖ := by
      have hsub := norm_sub_norm_le (besselTransform z H_p 1 - besselTransform z H_lam 1)
        ((∫ σ, Complex.exp (Complex.I * (1 : ℂ) * matResolvent (A σ) z 0 0) ∂μ) -
          (1 - besselTransform z H_p 1))
      rwa [norm_sub_rev (besselTransform z H_p 1 - besselTransform z H_lam 1) _,
        show ((∫ σ, Complex.exp (Complex.I * (1 : ℂ) * matResolvent (A σ) z 0 0) ∂μ) -
            (1 - besselTransform z H_p 1)) - (besselTransform z H_p 1 - besselTransform z H_lam 1) =
          (∫ σ, Complex.exp (Complex.I * (1 : ℂ) * matResolvent (A σ) z 0 0) ∂μ) -
            (1 - besselTransform z H_lam 1) by ring] at hsub
    change _ ≤ ‖(∫ σ, Complex.exp (Complex.I * (1 : ℂ) * matResolvent (A σ) z 0 0) ∂μ) -
      (1 - besselTransform z H_lam 1)‖
    linarith
  obtain ⟨C₂, hC₂⟩ := Asymptotics.isBigO_iff.mp hbigO
  have htend : Tendsto (fun N : ℕ ↦ (2 + C₂) * (((N + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))))
      atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul (2 + C₂)
  obtain ⟨N, hN1, hN_bigO, hN_lt⟩ :=
    ((eventually_ge_atTop 1).and (hC₂.and (htend.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / (4 * 100 ^ 3)))))).exists
  have hn_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hq_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
  have hsplit_pow : ((N + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) =
      ((N + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) * ((N + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity)] at hN_bigO
  have hle_comb : (1 / (4 * 100 ^ 3 : ℝ)) * ((N + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      ((2 + C₂) * ((N + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) *
        ((N + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have h1 := hgap_lb N hN1; rw [mul_assoc (2 + C₂), ← hsplit_pow]; linarith
  linarith [le_of_mul_le_mul_right hle_comb hq_pos]

end Papers.arxiv_2312_02805

end
