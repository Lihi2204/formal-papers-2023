module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Dang, Jasper C. H. Lee, Maoyuan Song,
   Paul Valiant, "Optimality in Mean Estimation: Beyond Worst-Case, Beyond Sub-Gaussian, and
   Beyond $1+\alpha$ Moments", arXiv:2311.12784, https://arxiv.org/abs/2311.12784. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12784.MainTheorem
public import Papers.arxiv_2311_12784.MedianOfMeansUpperBound
public import Papers.arxiv_2311_12784.NeighborhoodContainment
public import Papers.arxiv_2311_12784.NeighborhoodOptimality

import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Neighborhood Optimality of Median-of-Means

Formalization of Section 5 (`\label{sec:MoM-optimal}`, `arXiv-main.tex:576-650`) and Appendix D
(`\label{app:sanity-check}`, `arXiv-main.tex:1051-1077`) from Dang, Lee, Song, and Valiant
(`arXiv:2311.12784`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `\label{def:neighborhood}` (`arXiv-main.tex:593-602`): Radon–Nikodym and measurable-density
  characterizations of `q ≤ 2 • p` (`le_two_smul_iff_ac_and_rnDeriv_le_two`,
  `le_two_smul_iff_exists_density_le_two`), the neighborhood function `momNeighborhood`, and its
  membership and atomless-preservation lemmas.
* `\label{prop:nohardcode}` (`arXiv-main.tex:1057-1077`): hardcoded constant estimators fail to
  be neighborhood optimal over both `atomlessFiniteMeanDistSet` and `finiteMeanDistSet`
  (`not_isNeighborhoodOptimal_const_atomless`, `not_isNeighborhoodOptimal_const`).
* `\label{lem:MoMopt}` (`arXiv-main.tex:622-630`): neighborhood membership and lower/upper error
  guarantees for `indistinguishablePartner` (`indistinguishablePartner_mem_momNeighborhood`,
  `lem_momOpt`, `lem_momOpt_one_eighth`).
* `\label{thm:MoMopt}` (`arXiv-main.tex:607-617`): neighborhood Pareto bounds for
  `min (ε_{n/3,δ}, ε_{n,δ})` (`neighborhoodParetoBound_min_errorFn`,
  `neighborhoodParetoBound_min_realErrorFn`) and full `(κ, 3)`-neighborhood optimality of the
  Median-of-Means estimator (`momEstimator_isNeighborhoodOptimal`,
  `exists_kappa_momEstimator_isNeighborhoodOptimal`), together with a joint non-vacuity witness
  on `TauCeti.Probability.uniformMeasure 0 1`.
-/

public section

namespace Papers.arxiv_2311_12784

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-! ### 1. Choice of neighborhood function (`\label{def:neighborhood}`, `arXiv-main.tex:593-602`) -/

/-- For finite measures `p` and `q` on `ℝ`, domination `q ≤ 2 • p` is equivalent to absolute
continuity `q ≪ p` together with the `p`-a.e. Radon–Nikodym bound `q.rnDeriv p ≤ 2`. -/
theorem le_two_smul_iff_ac_and_rnDeriv_le_two {p q : Measure ℝ} [IsFiniteMeasure p]
    [IsFiniteMeasure q] :
    q ≤ ENNReal.ofReal 2 • p ↔ q ≪ p ∧ ∀ᵐ x ∂p, q.rnDeriv p x ≤ 2 := by
  refine ⟨fun hq ↦ ⟨fun s hs ↦ nonpos_iff_eq_zero.mp ((hq s).trans_eq (by simp [hs])), ?_⟩,
    fun ⟨hac, hae⟩ ↦ Measure.le_iff.mpr fun s hs ↦ ?_⟩
  · refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv q p)
      fun s _ _ ↦ (Measure.setLIntegral_rnDeriv_le s).trans ((hq s).trans_eq ?_)
    rw [smul_apply, smul_eq_mul, ENNReal.ofReal_ofNat, ← setLIntegral_const]
  · rw [← Measure.withDensity_rnDeriv_eq q p hac, withDensity_apply _ hs, smul_apply,
      smul_eq_mul, ENNReal.ofReal_ofNat, ← setLIntegral_const]
    exact lintegral_mono_ae (ae_restrict_of_ae hae)

/-- For finite measures `p` and `q` on `ℝ`, domination `q ≤ 2 • p` is equivalent to the existence
of an everywhere-bounded measurable density `g : ℝ → ℝ≥0∞` with `∀ x, g x ≤ 2` and
`q = p.withDensity g`. -/
theorem le_two_smul_iff_exists_density_le_two {p q : Measure ℝ} [IsFiniteMeasure p]
    [IsFiniteMeasure q] :
    q ≤ ENNReal.ofReal 2 • p ↔
      ∃ g : ℝ → ℝ≥0∞, Measurable g ∧ (∀ x, g x ≤ 2) ∧ q = p.withDensity g := by
  refine ⟨fun hq ↦ ?_, fun ⟨g, _, hg_le, hq_eq⟩ ↦ Measure.le_iff.mpr fun s hs ↦ ?_⟩
  · obtain ⟨hac, hae⟩ := le_two_smul_iff_ac_and_rnDeriv_le_two.mp hq
    refine ⟨fun x ↦ min (q.rnDeriv p x) 2, (Measure.measurable_rnDeriv q p).min measurable_const,
      fun x ↦ min_le_right _ _, ?_⟩
    have hcongr : (fun x ↦ min (q.rnDeriv p x) 2) =ᵐ[p] q.rnDeriv p := by
      filter_upwards [hae] with x hx
      exact min_eq_left hx
    rw [withDensity_congr_ae hcongr, Measure.withDensity_rnDeriv_eq q p hac]
  · rw [hq_eq, withDensity_apply _ hs, smul_apply, smul_eq_mul, ENNReal.ofReal_ofNat,
      ← setLIntegral_const]
    exact lintegral_mono fun x ↦ hg_le x

/-- Any measure `q` dominated by `2 • p` inherits `NullSingletonClass` from `p`. -/
theorem nullSingletonClass_of_le_two_smul {p q : Measure ℝ} [NullSingletonClass p]
    (hq : q ≤ ENNReal.ofReal 2 • p) : NullSingletonClass q :=
  ⟨fun x ↦ nonpos_iff_eq_zero.mp ((hq {x}).trans_eq (by simp [measure_singleton]))⟩

/-- The four-condition neighborhood function `N_{n,δ}(p)` of a distribution `p` (intended for
`0 < n`, `0 < δ < 1`): finite-mean distributions `q` satisfying the `(n / 3)`-trimmed error bound
`≤ 100 * errorFn n δ p`, guarded logarithmic Hellinger closeness, mean closeness
`|μ_q - μ_p| ≤ errorFn n δ p`, and density domination `q ≤ 2 • p`. -/
noncomputable def momNeighborhood (n : ℕ) (δ : ℝ) (p : Measure ℝ) : Set (Measure ℝ) :=
  {q ∈ finiteMeanDistSet |
    realErrorFn ((n : ℝ) / 3) δ q ≤ 100 * errorFn n δ p ∧
    0 < 1 - InformationTheory.sqHellingerDist p q ∧
    (1 / (2 * (n : ℝ))) * Real.log (4 * δ) ≤
      Real.log (1 - InformationTheory.sqHellingerDist p q) ∧
    |distMean q - distMean p| ≤ errorFn n δ p ∧
    q ≤ ENNReal.ofReal 2 • p}

/-- Defining equation for `momNeighborhood`. -/
theorem momNeighborhood_def (n : ℕ) (δ : ℝ) (p : Measure ℝ) :
    momNeighborhood n δ p =
      {q ∈ finiteMeanDistSet |
        realErrorFn ((n : ℝ) / 3) δ q ≤ 100 * errorFn n δ p ∧
        0 < 1 - InformationTheory.sqHellingerDist p q ∧
        (1 / (2 * (n : ℝ))) * Real.log (4 * δ) ≤
          Real.log (1 - InformationTheory.sqHellingerDist p q) ∧
        |distMean q - distMean p| ≤ errorFn n δ p ∧
        q ≤ ENNReal.ofReal 2 • p} := by
  rw [momNeighborhood]

/-- Membership characterization for `momNeighborhood`. -/
@[simp, grind =] theorem mem_momNeighborhood_iff {n : ℕ} {δ : ℝ} {p q : Measure ℝ} :
    q ∈ momNeighborhood n δ p ↔
      q ∈ finiteMeanDistSet ∧
      realErrorFn ((n : ℝ) / 3) δ q ≤ 100 * errorFn n δ p ∧
      0 < 1 - InformationTheory.sqHellingerDist p q ∧
      (1 / (2 * (n : ℝ))) * Real.log (4 * δ) ≤
        Real.log (1 - InformationTheory.sqHellingerDist p q) ∧
      |distMean q - distMean p| ≤ errorFn n δ p ∧
      q ≤ ENNReal.ofReal 2 • p := by
  rw [momNeighborhood_def, mem_sep_iff]

/-- Every member of `momNeighborhood n δ p` belongs to `finiteMeanDistSet`. -/
theorem mem_finiteMeanDistSet_of_mem_momNeighborhood {n : ℕ} {δ : ℝ} {p q : Measure ℝ}
    (hq : q ∈ momNeighborhood n δ p) : q ∈ finiteMeanDistSet :=
  (mem_momNeighborhood_iff.mp hq).1

/-- When `p` is an atomless finite-mean distribution, every `q ∈ momNeighborhood n δ p` is also
an atomless finite-mean distribution. -/
theorem mem_atomlessFiniteMeanDistSet_of_mem_momNeighborhood {n : ℕ} {δ : ℝ} {p q : Measure ℝ}
    (hp : p ∈ atomlessFiniteMeanDistSet) (hq : q ∈ momNeighborhood n δ p) :
    q ∈ atomlessFiniteMeanDistSet := by
  have hp' : IsAtomlessFiniteMeanDist p := mem_atomlessFiniteMeanDistSet.mp hp
  have := hp'.nullSingletonClass
  obtain ⟨hq_fin, _, _, _, _, hq_dom⟩ := mem_momNeighborhood_iff.mp hq
  have hq' : IsFiniteMeanDist q := mem_finiteMeanDistSet.mp hq_fin
  exact mem_atomlessFiniteMeanDistSet.mpr ((isAtomlessFiniteMeanDist_iff q).mpr
    ⟨hq'.isProbabilityMeasure, nullSingletonClass_of_le_two_smul hq_dom, hq'.integrable_id⟩)

/-! ### 2. Hardcoded estimators are not neighborhood optimal (`\label{prop:nohardcode}`,
`arXiv-main.tex:1057-1077`) -/

private theorem abs_distMean_sub_le_of_achievesErrorLe_const {m : ℕ} {β ε δ : ℝ}
    {q : Measure ℝ} (hδ1 : δ < 1)
    (hach : AchievesErrorLe
      (deterministicEstimator (fun (_ : Fin m → ℝ) ↦ β) measurable_const) q ε δ) :
    |distMean q - β| ≤ ε := by
  rw [achievesErrorLe_deterministic] at hach
  by_contra hgt
  push Not at hgt
  rw [abs_sub_comm] at hgt
  have hempty : {x : Fin m → ℝ | |β - distMean q| ≤ ε} = ∅ := by
    ext x; simp [not_le_of_gt hgt]
  rw [hempty, measureReal_empty] at hach
  linarith

private theorem not_isNeighborhoodOptimal_const_of_subset {D : Set (Measure ℝ)}
    (hD : atomlessFiniteMeanDistSet ⊆ D) (β : ℝ) {κ τ : ℝ} {n : ℕ} {δ : ℝ}
    (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hbd : stdTrimLevel n δ < 1) :
    ¬ IsNeighborhoodOptimal D momNeighborhood
      (fun m ↦ deterministicEstimator (fun (_ : Fin m → ℝ) ↦ β) measurable_const) κ τ n δ := by
  rw [isNeighborhoodOptimal_def]
  rintro ⟨hκ, _, ε, _, hpb, hm_n, hm_m1⟩
  have hκ_pos : 0 < κ := by linarith
  set m₁ : ℕ := Nat.floor ((n : ℝ) / τ)
  set εP : Measure ℝ → ℝ := fun r ↦ min (ε m₁ r) (ε n r)
  rw [neighborhoodParetoBound_def] at hpb
  have hlower : ∀ r ∈ atomlessFiniteMeanDistSet, (1 / κ) * |distMean r - β| ≤ εP r := by
    intro r hr
    have hrD : r ∈ D := hD hr
    have hn_le := abs_distMean_sub_le_of_achievesErrorLe_const hδ1 (hm_n r hrD).2
    have hm1_le := abs_distMean_sub_le_of_achievesErrorLe_const hδ1 (hm_m1 r hrD).2
    refine le_min ?_ ?_
    · rw [one_div_mul_eq_div, div_le_iff₀' hκ_pos]; exact hm1_le
    · rw [one_div_mul_eq_div, div_le_iff₀' hκ_pos]; exact hn_le
  let p₀ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  have hp₀ : IsAtomlessFiniteMeanDist p₀ := isAtomlessFiniteMeanDist_uniformMeasure_zero_one
  have := hp₀.isProbabilityMeasure; have := hp₀.nullSingletonClass
  have he₀_pos : 0 < errorFn n δ p₀ := errorFn_pos hn hδ0 hδ1 hbd
  set e₀ : ℝ := errorFn n δ p₀
  let c : ℝ := β + (1 + κ ^ 2) * e₀ - distMean p₀
  let p : Measure ℝ := p₀.map (· + c)
  have hp : IsAtomlessFiniteMeanDist p := isAtomlessFiniteMeanDist_map_add_const hp₀ c
  have := hp.isProbabilityMeasure
  have hp_atom : p ∈ atomlessFiniteMeanDistSet := mem_atomlessFiniteMeanDistSet.mpr hp
  have hμp : distMean p = β + (1 + κ ^ 2) * e₀ := by
    rw [distMean_map_add_const hp₀.integrable_id c]; dsimp [c]; ring
  have herr_p : errorFn n δ p = e₀ :=
    errorFn_map_add_const hp₀.integrable_id hn hδ0 hδ1 hbd c
  have hp_beta : |distMean p - β| = (1 + κ ^ 2) * e₀ := by
    rw [hμp, show β + (1 + κ ^ 2) * e₀ - β = (1 + κ ^ 2) * e₀ by ring,
      abs_of_pos (by positivity)]
  have hεp_pos : 0 < εP p := by
    have h := hlower p hp_atom
    have hpos_diff : 0 < |distMean p - β| := by rw [hp_beta]; positivity
    exact lt_of_lt_of_le (by positivity) h
  refine hpb p (hD hp_atom)
    ⟨deterministicEstimator (fun _ ↦ distMean p) measurable_const, inferInstance,
      fun q hq ↦ ?_, achievesErrorLt_const (distMean p) hδ0.le (by simpa using hεp_pos)⟩
  have hq_atom : q ∈ atomlessFiniteMeanDistSet :=
    mem_atomlessFiniteMeanDistSet_of_mem_momNeighborhood hp_atom hq
  have := (mem_atomlessFiniteMeanDistSet.mp hq_atom).isProbabilityMeasure
  have hq_shift : |distMean q - distMean p| ≤ e₀ := by
    rw [← herr_p]; exact (mem_momNeighborhood_iff.mp hq).2.2.2.2.1
  have htri := abs_sub_le (distMean p) (distMean q) β
  rw [abs_sub_comm (distMean p) (distMean q), hp_beta] at htri
  have hq_beta : κ ^ 2 * e₀ ≤ |distMean q - β| := by linarith
  have hεq_ge : κ * e₀ ≤ εP q := by
    calc κ * e₀ = (1 / κ) * (κ ^ 2 * e₀) := by field_simp [hκ_pos.ne']
      _ ≤ (1 / κ) * |distMean q - β| := mul_le_mul_of_nonneg_left hq_beta (by positivity)
      _ ≤ εP q := hlower q hq_atom
  have hle_εq : |distMean p - distMean q| ≤ εP q := by
    rw [abs_sub_comm]
    have he_lt : e₀ ≤ κ * e₀ := le_mul_of_one_le_left he₀_pos.le hκ.le
    exact hq_shift.trans (he_lt.trans hεq_ge)
  exact achievesErrorLe_const (distMean p) hδ0.le hle_εq

/-- No hardcoded constant estimator is `(κ, τ)`-neighborhood optimal over
`atomlessFiniteMeanDistSet` with respect to `momNeighborhood`. -/
theorem not_isNeighborhoodOptimal_const_atomless (β : ℝ) {κ τ : ℝ} {n : ℕ} {δ : ℝ}
    (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hbd : stdTrimLevel n δ < 1) :
    ¬ IsNeighborhoodOptimal atomlessFiniteMeanDistSet momNeighborhood
      (fun m ↦ deterministicEstimator (fun (_ : Fin m → ℝ) ↦ β) measurable_const) κ τ n δ :=
  not_isNeighborhoodOptimal_const_of_subset Subset.rfl β hn hδ0 hδ1 hbd

/-- No hardcoded constant estimator is `(κ, τ)`-neighborhood optimal over `finiteMeanDistSet`
with respect to `momNeighborhood`. -/
theorem not_isNeighborhoodOptimal_const (β : ℝ) {κ τ : ℝ} {n : ℕ} {δ : ℝ}
    (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hbd : stdTrimLevel n δ < 1) :
    ¬ IsNeighborhoodOptimal finiteMeanDistSet momNeighborhood
      (fun m ↦ deterministicEstimator (fun (_ : Fin m → ℝ) ↦ β) measurable_const) κ τ n δ :=
  not_isNeighborhoodOptimal_const_of_subset atomlessFiniteMeanDistSet_subset_finiteMeanDistSet β
    hn hδ0 hδ1 hbd

/-! ### 3. Partner neighborhood membership (`\label{lem:MoMopt}`, `arXiv-main.tex:622-630`) -/

private theorem one_le_log_inv_of_le_one_sixteenth {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16) :
    1 ≤ Real.log (1 / δ) := by
  have he1 : Real.exp 1 ≤ 4 := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
      linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have hquarter : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
      calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
        _ ≤ Real.exp (-1 / 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hhalf 2
        _ = Real.exp (-1) := by rw [sq, ← Real.exp_add]; ring_nf
    rw [Real.exp_neg] at hquarter
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hquarter
  have h16 : Real.exp 1 ≤ 1 / δ := by
    have h : (16 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
    linarith
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h16

private theorem nat_ge_45_of_ld_le_one_45 {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 16) (hld : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 45) : 45 ≤ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 := one_le_log_inv_of_le_one_sixteenth hδ0 hδ1
  have h45_real : (45 : ℝ) ≤ (n : ℝ) := by
    have := (div_le_iff₀ hn_pos).mp hld
    linarith
  exact Nat.cast_le.mp h45_real

/-- For any `target ∈ (0, 1 / 3]`, `0 < n`, `0 < δ ≤ 1 / 16`, and `log (1 / δ) / n ≤ 1 / 45`,
the constructed partner `indistinguishablePartner p n δ target` belongs to
`momNeighborhood n δ p`. -/
theorem indistinguishablePartner_mem_momNeighborhood {p : Measure ℝ}
    (hp : IsAtomlessFiniteMeanDist p) {n : ℕ} {δ target : ℝ} (hn : 0 < n) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 16) (hld : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 45)
    (htgt : target ∈ Ioc (0 : ℝ) (1 / 3)) :
    indistinguishablePartner p n δ target ∈ momNeighborhood n δ p := by
  have := hp.isProbabilityMeasure; have := hp.nullSingletonClass
  have ht_le : stdTrimLevel n δ ≤ 1 / 2 := by rw [stdTrimLevel_def, mul_div_assoc]; linarith
  have ht0 : 0 < stdTrimLevel n δ := stdTrimLevel_pos hn hδ0 (by linarith)
  have hq_atom : IsAtomlessFiniteMeanDist (indistinguishablePartner p n δ target) :=
    isAtomlessFiniteMeanDist_indistinguishablePartner hp ⟨ht0, by linarith⟩ target
  have hhel := hellinger_log_indistinguishablePartner hp hn hδ0 hδ1 (hld.trans (by norm_num)) htgt
  exact mem_momNeighborhood_iff.mpr
    ⟨mem_finiteMeanDistSet.mpr hq_atom.toIsFiniteMeanDist,
      realErrorFn_div_three_indistinguishablePartner_le hp hn hδ0 (by linarith) hld htgt,
      hhel.1, hhel.2,
      (indistinguishablePartner_mean_shift_le hp hn hδ0 (by linarith) (hld.trans (by norm_num))
        htgt).2,
      indistinguishablePartner_le_two_smul ht0 (by linarith) target⟩

/-- Explicit partner properties at `target = 1 / 3`: `q = indistinguishablePartner p n δ (1 / 3)`
is distinct from `p`, shifts the mean by at least `(1 / 32) * errorFn n δ p`, satisfies the
logarithmic Hellinger bound, lies in `momNeighborhood n δ p`, and satisfies the integer-indexed
bound `errorFn (n / 3) δ q ≤ 100 * errorFn n δ p`. -/
theorem momOpt_partner_one_third {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16)
    (hld : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 45) :
    let q := indistinguishablePartner p n δ (1 / 3)
    q ≠ p ∧
      (1 / 32 : ℝ) * errorFn n δ p ≤ |distMean q - distMean p| ∧
      0 < 1 - InformationTheory.sqHellingerDist p q ∧
      (1 / (2 * (n : ℝ))) * Real.log (4 * δ) ≤
        Real.log (1 - InformationTheory.sqHellingerDist p q) ∧
      q ∈ momNeighborhood n δ p ∧
      errorFn (n / 3) δ q ≤ 100 * errorFn n δ p := by
  have hm := main_indistinguishability hp hn hδ0 hδ1 (hld.trans (by norm_num))
  have hn45 : 45 ≤ n := nat_ge_45_of_ld_le_one_45 hn hδ0 hδ1 hld
  exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1,
    indistinguishablePartner_mem_momNeighborhood hp hn hδ0 hδ1 hld ⟨by norm_num, le_rfl⟩,
    errorFn_div_three_indistinguishablePartner_le hp (by omega) hδ0 (by linarith) hld
      ⟨by norm_num, le_rfl⟩⟩

/-- Partner existence lemma for neighborhood optimality: for every atomless finite-mean
distribution `p`, there exists `q ≠ p` in `momNeighborhood n δ p` separated in mean by at least
`(1 / 32) * errorFn n δ p`, satisfying the Hellinger indistinguishability bound, and satisfying
`errorFn (n / 3) δ q ≤ 100 * errorFn n δ p`. -/
theorem lem_momOpt {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p) {n : ℕ} {δ : ℝ}
    (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16)
    (hld : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 45) :
    ∃ q : Measure ℝ, q ≠ p ∧
      (1 / 32 : ℝ) * errorFn n δ p ≤ |distMean q - distMean p| ∧
      0 < 1 - InformationTheory.sqHellingerDist p q ∧
      (1 / (2 * (n : ℝ))) * Real.log (4 * δ) ≤
        Real.log (1 - InformationTheory.sqHellingerDist p q) ∧
      q ∈ momNeighborhood n δ p ∧
      errorFn (n / 3) δ q ≤ 100 * errorFn n δ p :=
  ⟨indistinguishablePartner p n δ (1 / 3), momOpt_partner_one_third hp hn hδ0 hδ1 hld⟩

/-- Partner properties for the literal parameter `target = 1 / 8`: `q =
indistinguishablePartner p n δ (1 / 8)` satisfies `q ≠ p`, mean separation at least
`(1 / (32 * √4.5)) * errorFn n δ p` (hence `≥ (1 / 68) * errorFn n δ p`), logarithmic Hellinger
closeness, `q ∈ momNeighborhood n δ p`, and `errorFn (n / 3) δ q ≤ 100 * errorFn n δ p`. -/
theorem lem_momOpt_one_eighth {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p) {n : ℕ} {δ : ℝ}
    (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16)
    (hld : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 45) :
    let q := indistinguishablePartner p n δ (1 / 8)
    q ≠ p ∧
      (1 / (32 * Real.sqrt 4.5)) * errorFn n δ p ≤ |distMean q - distMean p| ∧
      (1 / 68 : ℝ) * errorFn n δ p ≤ |distMean q - distMean p| ∧
      0 < 1 - InformationTheory.sqHellingerDist p q ∧
      (1 / (2 * (n : ℝ))) * Real.log (4 * δ) ≤
        Real.log (1 - InformationTheory.sqHellingerDist p q) ∧
      q ∈ momNeighborhood n δ p ∧
      errorFn (n / 3) δ q ≤ 100 * errorFn n δ p := by
  have hm := main_indistinguishability_one_eighth hp hn hδ0 hδ1 (hld.trans (by norm_num))
  have hn45 : 45 ≤ n := nat_ge_45_of_ld_le_one_45 hn hδ0 hδ1 hld
  exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
    indistinguishablePartner_mem_momNeighborhood hp hn hδ0 hδ1 hld ⟨by norm_num, by norm_num⟩,
    errorFn_div_three_indistinguishablePartner_le hp (by omega) hδ0 (by linarith) hld
      ⟨by norm_num, by norm_num⟩⟩

/-! ### 4. Median-of-Means is neighborhood optimal (`\label{thm:MoMopt}`,
`arXiv-main.tex:607-617`) -/

/-- Canonical Markov-kernel embedding of the unrounded Median-of-Means estimator `momEstimator m δ`
on `m` samples at failure probability `δ`. -/
noncomputable def momEstimatorKernel (m : ℕ) (δ : ℝ) : Kernel (Fin m → ℝ) ℝ :=
  deterministicEstimator (momEstimator m δ) (measurable_momEstimator m δ)

/-- Defining equation for `momEstimatorKernel`. -/
theorem momEstimatorKernel_def (m : ℕ) (δ : ℝ) :
    momEstimatorKernel m δ =
      deterministicEstimator (momEstimator m δ) (measurable_momEstimator m δ) := by
  rw [momEstimatorKernel]

/-- Pointwise evaluation of `momEstimatorKernel`. -/
@[simp, grind =] theorem momEstimatorKernel_apply (m : ℕ) (δ : ℝ) (x : Fin m → ℝ) :
    momEstimatorKernel m δ x = Measure.dirac (momEstimator m δ x) := by
  rw [momEstimatorKernel_def, deterministicEstimator_apply]

/-- `momEstimatorKernel m δ` is a Markov kernel for every `m` and `δ`. -/
instance isMarkovKernel_momEstimatorKernel (m : ℕ) (δ : ℝ) :
    IsMarkovKernel (momEstimatorKernel m δ) := by
  rw [momEstimatorKernel_def]; infer_instance

/-- High-probability accuracy guarantee for `momEstimatorKernel`: under `0 < m`,
`0 < δ ≤ Real.exp (-4)`, and `log (1 / δ) / m ≤ 1 / 60`, `momEstimatorKernel m δ` achieves error
at most `4 * errorFn m δ p` with probability at least `1 - δ`. -/
theorem achievesErrorLe_momEstimatorKernel {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    {m : ℕ} {δ : ℝ} (hm : 0 < m) (hδ0 : 0 < δ) (hδ_exp : δ ≤ Real.exp (-4))
    (hldm : Real.log (1 / δ) / (m : ℝ) ≤ 1 / 60) :
    AchievesErrorLe (momEstimatorKernel m δ) p (4 * errorFn m δ p) δ := by
  rw [momEstimatorKernel_def, achievesErrorLe_deterministic]
  exact probReal_momEstimator_le_four_errorFn hp hm hδ0 hδ_exp hldm

private theorem nat_floor_div_three (n : ℕ) : Nat.floor ((n : ℝ) / 3) = n / 3 := by
  rw [Nat.floor_eq_iff (by positivity)]
  refine ⟨(le_div_iff₀ (by norm_num)).mpr ?_, (div_lt_iff₀ (by norm_num)).mpr ?_⟩
  · exact_mod_cast (show (n / 3) * 3 ≤ n by omega)
  · exact_mod_cast (show n < (n / 3 + 1) * 3 by omega)

/-- Neighborhood Pareto bound for `(1 / 3232) * min (errorFn ⌊n / 3⌋ δ p) (errorFn n δ p)` over
`atomlessFiniteMeanDistSet` with respect to `momNeighborhood n δ`. -/
theorem neighborhoodParetoBound_min_errorFn {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 16) (hld : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 45) :
    NeighborhoodParetoBound atomlessFiniteMeanDistSet (momNeighborhood n δ)
      (fun p ↦ (1 / 3232 : ℝ) * min (errorFn (Nat.floor ((n : ℝ) / 3)) δ p) (errorFn n δ p))
      n δ := by
  refine neighborhoodParetoBound_of_hellinger_log
    (fun _ hp ↦ (mem_atomlessFiniteMeanDistSet.mp hp).isProbabilityMeasure) hn hδ0
    (by linarith) fun p hp ↦ ?_
  have hp' : IsAtomlessFiniteMeanDist p := mem_atomlessFiniteMeanDistSet.mp hp
  obtain ⟨hne, hmean, hpos, hlog, hq_mem, herr_q⟩ := momOpt_partner_one_third hp' hn hδ0 hδ1 hld
  set q := indistinguishablePartner p n δ (1 / 3)
  have hq_prob : IsProbabilityMeasure q :=
    (mem_finiteMeanDistSet.mp
      (mem_finiteMeanDistSet_of_mem_momNeighborhood hq_mem)).isProbabilityMeasure
  refine ⟨q, hq_mem, hq_prob, hne, ?_, hpos, hlog⟩
  rw [nat_floor_div_three, abs_sub_comm]
  have hp_min : min (errorFn (n / 3) δ p) (errorFn n δ p) ≤ errorFn n δ p := min_le_right _ _
  have hq_min : min (errorFn (n / 3) δ q) (errorFn n δ q) ≤ 100 * errorFn n δ p :=
    (min_le_left _ _).trans herr_q
  linarith

/-- Neighborhood Pareto bound for `(1 / 3232) * min (realErrorFn (n / 3) δ p) (errorFn n δ p)`
over `atomlessFiniteMeanDistSet` with respect to `momNeighborhood n δ`. -/
theorem neighborhoodParetoBound_min_realErrorFn {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 16) (hld : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 45) :
    NeighborhoodParetoBound atomlessFiniteMeanDistSet (momNeighborhood n δ)
      (fun p ↦ (1 / 3232 : ℝ) * min (realErrorFn ((n : ℝ) / 3) δ p) (errorFn n δ p)) n δ := by
  refine neighborhoodParetoBound_of_hellinger_log
    (fun _ hp ↦ (mem_atomlessFiniteMeanDistSet.mp hp).isProbabilityMeasure) hn hδ0
    (by linarith) fun p hp ↦ ?_
  have hp' : IsAtomlessFiniteMeanDist p := mem_atomlessFiniteMeanDistSet.mp hp
  obtain ⟨hne, hmean, hpos, hlog, hq_mem, _⟩ := momOpt_partner_one_third hp' hn hδ0 hδ1 hld
  set q := indistinguishablePartner p n δ (1 / 3)
  obtain ⟨hq_fin, herr_real, _, _, _, _⟩ := mem_momNeighborhood_iff.mp hq_mem
  have hq_prob : IsProbabilityMeasure q := (mem_finiteMeanDistSet.mp hq_fin).isProbabilityMeasure
  refine ⟨q, hq_mem, hq_prob, hne, ?_, hpos, hlog⟩
  rw [abs_sub_comm]
  have hp_min : min (realErrorFn ((n : ℝ) / 3) δ p) (errorFn n δ p) ≤ errorFn n δ p :=
    min_le_right _ _
  have hq_min : min (realErrorFn ((n : ℝ) / 3) δ q) (errorFn n δ q) ≤ 100 * errorFn n δ p :=
    (min_le_left _ _).trans herr_real
  linarith

/-- Existential constant formulation of the integer-indexed neighborhood Pareto bound for
`min (errorFn ⌊n / 3⌋ δ p) (errorFn n δ p)`. -/
theorem exists_kappa_neighborhoodParetoBound_min_errorFn {n : ℕ} {δ : ℝ} (hn : 0 < n)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16) (hld : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 45) :
    ∃ κ > 1, NeighborhoodParetoBound atomlessFiniteMeanDistSet (momNeighborhood n δ)
      (fun p ↦ (1 / κ) * min (errorFn (Nat.floor ((n : ℝ) / 3)) δ p) (errorFn n δ p)) n δ :=
  ⟨3232, by norm_num, neighborhoodParetoBound_min_errorFn hn hδ0 hδ1 hld⟩

/-- Existential constant formulation of the real-indexed neighborhood Pareto bound for
`min (realErrorFn (n / 3) δ p) (errorFn n δ p)`. -/
theorem exists_kappa_neighborhoodParetoBound_min_realErrorFn {n : ℕ} {δ : ℝ} (hn : 0 < n)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16) (hld : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 45) :
    ∃ κ > 1, NeighborhoodParetoBound atomlessFiniteMeanDistSet (momNeighborhood n δ)
      (fun p ↦ (1 / κ) * min (realErrorFn ((n : ℝ) / 3) δ p) (errorFn n δ p)) n δ :=
  ⟨3232, by norm_num, neighborhoodParetoBound_min_realErrorFn hn hδ0 hδ1 hld⟩

/-- Full `(4 * 3232, 3)`-neighborhood optimality of the Median-of-Means estimator family over
`atomlessFiniteMeanDistSet` with respect to `momNeighborhood` whenever `0 < n`,
`0 < δ ≤ Real.exp (-4)`, and `log (1 / δ) / n ≤ 1 / 190`. -/
theorem momEstimator_isNeighborhoodOptimal {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ)
    (hδ_exp : δ ≤ Real.exp (-4)) (hld : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 190) :
    IsNeighborhoodOptimal atomlessFiniteMeanDistSet momNeighborhood
      (fun m ↦ momEstimatorKernel m δ) (4 * 3232) 3 n δ := by
  rw [isNeighborhoodOptimal_def]
  refine ⟨by norm_num, by norm_num, fun m p ↦ (1 / 3232 : ℝ) * errorFn m δ p,
    fun m p ↦ mul_nonneg (by norm_num) (errorFn_nonneg m δ p), ?_, ?_, ?_⟩
  · have hmin_eq : (fun p ↦ min ((1 / 3232 : ℝ) * errorFn (Nat.floor ((n : ℝ) / 3)) δ p)
          ((1 / 3232 : ℝ) * errorFn n δ p)) =
        fun p ↦ (1 / 3232 : ℝ) * min (errorFn (Nat.floor ((n : ℝ) / 3)) δ p) (errorFn n δ p) := by
      funext p
      exact (mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 3232)).symm
    rw [hmin_eq]
    exact neighborhoodParetoBound_min_errorFn hn hδ0
      (hδ_exp.trans exp_neg_four_le_one_sixteenth) (hld.trans (by norm_num))
  · intro p hp
    have hp' : IsAtomlessFiniteMeanDist p := mem_atomlessFiniteMeanDistSet.mp hp
    refine ⟨inferInstance, ?_⟩
    rw [show (4 * 3232 : ℝ) * ((1 / 3232 : ℝ) * errorFn n δ p) = 4 * errorFn n δ p by ring]
    exact achievesErrorLe_momEstimatorKernel hp' hn hδ0 hδ_exp (hld.trans (by norm_num))
  · intro p hp
    have hp' : IsAtomlessFiniteMeanDist p := mem_atomlessFiniteMeanDistSet.mp hp
    set m₁ : ℕ := Nat.floor ((n : ℝ) / 3)
    have hm₁_eq : m₁ = n / 3 := nat_floor_div_three n
    have h18 := four_point_five_log_ge_eighteen hδ0 hδ_exp
    have hlog4 : 4 ≤ Real.log (1 / δ) := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h190 : 190 * Real.log (1 / δ) ≤ (n : ℝ) := by
      have := (div_le_iff₀ hn_pos).mp hld; linarith
    have hn_ge_760 : 760 ≤ n := Nat.cast_le.mp (by linarith : (760 : ℝ) ≤ (n : ℝ))
    have hm₁_pos : 0 < m₁ := by omega
    have hm₁_cast_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr hm₁_pos
    have hn_le_3m₁ : (n : ℝ) ≤ 3 * (m₁ : ℝ) + 2 := by
      exact_mod_cast (show n ≤ 3 * m₁ + 2 by omega)
    have hld_m₁ : Real.log (1 / δ) / (m₁ : ℝ) ≤ 1 / 60 := by
      rw [div_le_iff₀ hm₁_cast_pos]
      linarith
    refine ⟨inferInstance, ?_⟩
    rw [show (4 * 3232 : ℝ) * ((1 / 3232 : ℝ) * errorFn m₁ δ p) = 4 * errorFn m₁ δ p by ring]
    exact achievesErrorLe_momEstimatorKernel hp' hm₁_pos hδ0 hδ_exp hld_m₁

/-- Existential constant formulation of Median-of-Means `(κ, 3)`-neighborhood optimality over
`atomlessFiniteMeanDistSet` with respect to `momNeighborhood`. -/
theorem exists_kappa_momEstimator_isNeighborhoodOptimal {n : ℕ} {δ : ℝ} (hn : 0 < n)
    (hδ0 : 0 < δ) (hδ_exp : δ ≤ Real.exp (-4)) (hld : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 190) :
    ∃ κ > 1, IsNeighborhoodOptimal atomlessFiniteMeanDistSet momNeighborhood
      (fun m ↦ momEstimatorKernel m δ) κ 3 n δ :=
  ⟨4 * 3232, by norm_num, momEstimator_isNeighborhoodOptimal hn hδ0 hδ_exp hld⟩

/-! ### 5. Joint intended-domain non-vacuity witness -/

/-- Joint non-vacuity witness at `n = 1000` and `δ = Real.exp (-5)` on
`TauCeti.Probability.uniformMeasure 0 1` simultaneously verifying strict positivity of `errorFn`,
non-emptiness of `momNeighborhood`, `(4 * 3232, 3)`-neighborhood optimality of Median-of-Means,
and failure of neighborhood optimality for every hardcoded constant estimator `β : ℝ` over both
`atomlessFiniteMeanDistSet` and `finiteMeanDistSet`. -/
theorem exists_momOptimality_nonvacuous_witness :
    ∃ (p : Measure ℝ) (n : ℕ) (δ : ℝ),
      p = TauCeti.Probability.uniformMeasure 0 1 ∧
      p ∈ atomlessFiniteMeanDistSet ∧
      0 < n ∧ 0 < δ ∧ δ ≤ Real.exp (-4) ∧ Real.log (1 / δ) / (n : ℝ) ≤ 1 / 190 ∧
      0 < errorFn n δ p ∧
      (momNeighborhood n δ p).Nonempty ∧
      IsNeighborhoodOptimal atomlessFiniteMeanDistSet momNeighborhood
        (fun m ↦ momEstimatorKernel m δ) (4 * 3232) 3 n δ ∧
      (∀ (β κ τ : ℝ), ¬ IsNeighborhoodOptimal atomlessFiniteMeanDistSet momNeighborhood
        (fun m ↦ deterministicEstimator (fun (_ : Fin m → ℝ) ↦ β) measurable_const) κ τ n δ) ∧
      (∀ (β κ τ : ℝ), ¬ IsNeighborhoodOptimal finiteMeanDistSet momNeighborhood
        (fun m ↦ deterministicEstimator (fun (_ : Fin m → ℝ) ↦ β) measurable_const) κ τ n δ) := by
  let p : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let n : ℕ := 1000
  let δ : ℝ := Real.exp (-5)
  have hp : IsAtomlessFiniteMeanDist p := isAtomlessFiniteMeanDist_uniformMeasure_zero_one
  have := hp.isProbabilityMeasure; have := hp.nullSingletonClass
  have hn : 0 < n := by norm_num
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδ1 : δ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hδ_exp : δ ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by norm_num)
  have hlog : Real.log (1 / δ) = 5 := by
    dsimp [δ]; rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have hld : Real.log (1 / δ) / (n : ℝ) ≤ 1 / 190 := by
    dsimp [n]; rw [hlog]; norm_num
  have hbd : stdTrimLevel n δ < 1 := stdTrimLevel_lt_one_of_le (hld.trans (by norm_num))
  have herr : 0 < errorFn n δ p := errorFn_pos hn hδ0 hδ1 hbd
  have hq_mem : indistinguishablePartner p n δ (1 / 3) ∈ momNeighborhood n δ p :=
    indistinguishablePartner_mem_momNeighborhood hp hn hδ0
      (hδ_exp.trans exp_neg_four_le_one_sixteenth) (hld.trans (by norm_num))
      ⟨by norm_num, le_rfl⟩
  refine ⟨p, n, δ, rfl, mem_atomlessFiniteMeanDistSet.mpr hp, hn, hδ0, hδ_exp, hld, herr,
    ⟨_, hq_mem⟩, momEstimator_isNeighborhoodOptimal hn hδ0 hδ_exp hld,
    fun β _ _ ↦ not_isNeighborhoodOptimal_const_atomless β hn hδ0 hδ1 hbd,
    fun β _ _ ↦ not_isNeighborhoodOptimal_const β hn hδ0 hδ1 hbd⟩

end Papers.arxiv_2311_12784
