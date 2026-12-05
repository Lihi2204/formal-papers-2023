module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karim Banawan, Ahmed Arafa, Karim G.
   Seddik, "Timely Multi-Process Estimation Over Erasure Channels With and Without Feedback:
   Signal-Independent Policies", arXiv:2303.13485 (v2), https://arxiv.org/abs/2303.13485.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13485.FeedbackDinkelbach
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Optimal Waiting Threshold and Minimum Sum MSE with Erasure Feedback

This module formalizes Section 4 (`Theorem 1` and `Remark 5`, equations (29)–(69)) of Banawan,
Arafa, and Seddik (`arXiv:2303.13485v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_13485.mafLagrangian_integrated_ge`: integrated convex Lagrangian inequality
  over the negative-binomial Erlang mixture law.
* `Papers.arxiv_2303_13485.mafDinkelbachOptimal_variational_le`,
  `Papers.arxiv_2303_13485.strictAntiOn_mafDinkelbachOptimal`,
  `Papers.arxiv_2303_13485.continuousOn_mafDinkelbachOptimal`, and
  `Papers.arxiv_2303_13485.existsUnique_mafDinkelbachRoot`: existence and uniqueness of the
  optimal long-term average sum MSE root $\beta^*$ solving $p(\beta^*) = 0$ (eqs. (33), (36)).
* `Papers.arxiv_2303_13485.theorem_1_maf_optimal_threshold`: global variational optimality of
  $w^*(z) = [\tau^*_{\mathrm{MAF}} - z]^+$ over all measurable nonnegative waiting policies
  satisfying the sampling frequency constraint (`Theorem 1`).
* `Papers.arxiv_2303_13485.antitoneOn_mafExpectedWait_erasure`,
  `Papers.arxiv_2303_13485.remark_2_maf_threshold_monotone_in_erasure`,
  `Papers.arxiv_2303_13485.mafDinkelbachOptimal_monotone_in_erasure`,
  `Papers.arxiv_2303_13485.mafOptimalRoot_monotone_in_erasure`, and
  `Papers.arxiv_2303_13485.mafOptimalThreshold_monotone_in_erasure`: monotonicity of the
  inverse threshold curve in $\beta$ and full monotonicity of $p(\beta)$, $\beta^*$, and
  $\tau^*_{\mathrm{MAF}}$ in the erasure probability $\epsilon$ (`Remark 5`,
  `\label{remark_thm1}`; `remark_2_maf_threshold_monotone_in_erasure` retains its identifier for
  backward compatibility).

## Source correspondence

* Section 4, equations (29)–(69), `Theorem 1` (`\label{thm1}`):
  `mafLagrangian_integrated_ge`, `existsUnique_mafDinkelbachRoot`, and
  `theorem_1_maf_optimal_threshold`.
* Section 4, `Remark 5` (`\label{remark_thm1}`):
  `antitoneOn_mafExpectedWait_erasure`, `remark_2_maf_threshold_monotone_in_erasure`,
  `mafDinkelbachOptimal_monotone_in_erasure`, `mafOptimalRoot_monotone_in_erasure`, and
  `mafOptimalThreshold_monotone_in_erasure`.

## Formalization notes

See `Papers/arxiv-2303.13485/README.md` (`## Formalization Notes`) regarding the placement of
$(1 - \epsilon)^{-1}$ in the proof of `Theorem 1` (eqs. (64)–(65)) versus equation (31).
-/

@[expose] public section

namespace Papers.arxiv_2303_13485

open MeasureTheory ProbabilityTheory Set Filter BigOperators
open scoped Topology

private lemma continuous_finset_sum_opt {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_finset_sum_opt {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {t : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum_opt {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {c : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (c i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) atTop (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrableOn_sum_finset_opt {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {t : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) t) : IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset_opt {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {t : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) t) :
    (∫ x in t, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in t, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_sum_finset_opt s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private noncomputable def mafTotalVar {K : ℕ} (sys : MultiProcessOUSystem K) : ℝ :=
  ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k)

private noncomputable def mafExpCoeff {K : ℕ} (sys : MultiProcessOUSystem K) (k : Fin K) : ℝ :=
  ouStationaryVar (sys.θ k) (sys.σ k) * (1 / (2 * sys.θ k)) * (sys.μ / (sys.μ + 2 * sys.θ k))

private lemma mafPointwise_lagrangian_decomp {K : ℕ} (sys : MultiProcessOUSystem K)
    (β ζ z u : ℝ) :
    mafPointwiseObj sys z u - β * (u + z) - ζ * (1 - sys.ε) * u =
      (mafTotalVar sys - β - ζ * (1 - sys.ε)) * u + (mafTotalVar sys - β) * z -
        ∑ k : Fin K, mafExpCoeff sys k * (1 - Real.exp (-2 * sys.θ k * (u + z))) := by
  unfold mafTotalVar mafExpCoeff
  rw [mafPointwiseObj_def]
  simp only [sub_mul, Finset.sum_mul]
  have h1 : (∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) * u) =
      ∑ k : Fin K, u * ouStationaryVar (sys.θ k) (sys.σ k) :=
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have h2 : (∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) * z) =
      ∑ k : Fin K, z * ouStationaryVar (sys.θ k) (sys.σ k) :=
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have h3 : (∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) * ((u + z) -
        (1 / (2 * sys.θ k)) * (sys.μ / (sys.μ + 2 * sys.θ k)) *
          (1 - Real.exp (-2 * sys.θ k * (u + z))))) =
      (∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) * u) +
      (∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) * z) -
      (∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) * (1 / (2 * sys.θ k)) *
        (sys.μ / (sys.μ + 2 * sys.θ k)) * (1 - Real.exp (-2 * sys.θ k * (u + z)))) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h3, h1, h2]; ring

private lemma sum_exp_mul_pdf_eq {K M : ℕ} (sys : MultiProcessOUSystem K) (v : ℝ → ℝ) :
    (fun z : ℝ ↦ (∑ k : Fin K, mafExpCoeff sys k *
        (1 - Real.exp (-2 * sys.θ k * (v z + z)))) * ProbabilityTheory.gammaPDFReal M sys.μ z) =
      fun z : ℝ ↦ ∑ k : Fin K, (mafExpCoeff sys k * ProbabilityTheory.gammaPDFReal M sys.μ z -
        mafExpCoeff sys k *
          (Real.exp (-2 * sys.θ k * (v z + z)) * ProbabilityTheory.gammaPDFReal M sys.μ z)) := by
  ext z; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma lagrangian_mul_pdf_eq {K M : ℕ} (sys : MultiProcessOUSystem K)
    (β ζ : ℝ) (v : ℝ → ℝ) :
    (fun z : ℝ ↦ (mafPointwiseObj sys z (v z) - β * (v z + z) - ζ * (1 - sys.ε) * v z) *
        ProbabilityTheory.gammaPDFReal M sys.μ z) =
      fun z : ℝ ↦ ((mafTotalVar sys - β - ζ * (1 - sys.ε)) *
          (v z * ProbabilityTheory.gammaPDFReal M sys.μ z) +
          (mafTotalVar sys - β) * (z * ProbabilityTheory.gammaPDFReal M sys.μ z)) -
        (∑ k : Fin K, mafExpCoeff sys k * (1 - Real.exp (-2 * sys.θ k * (v z + z)))) *
          ProbabilityTheory.gammaPDFReal M sys.μ z := by
  ext z; rw [mafPointwise_lagrangian_decomp]; ring

private lemma integrableOn_exp_diff_k {K M : ℕ} (hM : 1 ≤ M) (sys : MultiProcessOUSystem K)
    {v : ℝ → ℝ} (hv_meas : Measurable v) (hv_nonneg : ∀ z ≥ 0, 0 ≤ v z) (k : Fin K) :
    IntegrableOn (fun z : ℝ ↦ mafExpCoeff sys k * ProbabilityTheory.gammaPDFReal M sys.μ z -
      mafExpCoeff sys k *
        (Real.exp (-2 * sys.θ k * (v z + z)) * ProbabilityTheory.gammaPDFReal M sys.μ z))
      (Set.Ioi 0) :=
  ((integrableOn_gammaPDFReal_Ioi hM sys.hμ).const_mul _).sub
    ((integrableOn_exp_policy_mul_gammaPDFReal hM sys.hμ (sys.hθ k) hv_meas hv_nonneg).const_mul _)

private lemma integrableOn_sum_exp_term_M {K M : ℕ} (hM : 1 ≤ M) (sys : MultiProcessOUSystem K)
    {v : ℝ → ℝ} (hv_meas : Measurable v) (hv_nonneg : ∀ z ≥ 0, 0 ≤ v z) :
    IntegrableOn (fun z : ℝ ↦ (∑ k : Fin K, mafExpCoeff sys k *
        (1 - Real.exp (-2 * sys.θ k * (v z + z)))) *
      ProbabilityTheory.gammaPDFReal M sys.μ z) (Set.Ioi 0) := by
  rw [sum_exp_mul_pdf_eq]
  exact integrableOn_sum_finset_opt Finset.univ
    fun k _ ↦ integrableOn_exp_diff_k hM sys hv_meas hv_nonneg k

private lemma integral_Ioi_sum_exp_term_M {K M : ℕ} (hM : 1 ≤ M) (sys : MultiProcessOUSystem K)
    {v : ℝ → ℝ} (hv_meas : Measurable v) (hv_nonneg : ∀ z ≥ 0, 0 ≤ v z) :
    (∫ z in Set.Ioi (0 : ℝ), (∑ k : Fin K, mafExpCoeff sys k *
        (1 - Real.exp (-2 * sys.θ k * (v z + z)))) *
      ProbabilityTheory.gammaPDFReal M sys.μ z) =
      ∑ k : Fin K, mafExpCoeff sys k *
        (1 - ∫ z in Set.Ioi (0 : ℝ), Real.exp (-2 * sys.θ k * (v z + z)) *
          ProbabilityTheory.gammaPDFReal M sys.μ z) := by
  rw [sum_exp_mul_pdf_eq, integral_sum_finset_opt Finset.univ
    fun k _ ↦ integrableOn_exp_diff_k hM sys hv_meas hv_nonneg k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_sub ((integrableOn_gammaPDFReal_Ioi hM sys.hμ).const_mul _)
    ((integrableOn_exp_policy_mul_gammaPDFReal hM sys.hμ (sys.hθ k) hv_meas hv_nonneg).const_mul _),
    integral_const_mul, integral_const_mul, integral_Ioi_gammaPDFReal_eq_one hM sys.hμ]; ring

private lemma mafLagrangian_integrableOn {K : ℕ} (sys : MultiProcessOUSystem K)
    (β ζ : ℝ) {v : ℝ → ℝ} (hv_nonneg : ∀ z ≥ 0, 0 ≤ v z) (hv_meas : Measurable v)
    (hv_int : ∀ m : ℕ, IntegrableOn
      (fun z ↦ v z * ProbabilityTheory.gammaPDFReal (K + m) sys.μ z) (Set.Ioi 0)) (m : ℕ) :
    IntegrableOn (fun z : ℝ ↦
      (mafPointwiseObj sys z (v z) - β * (v z + z) - ζ * (1 - sys.ε) * v z) *
        ProbabilityTheory.gammaPDFReal (K + m) sys.μ z) (Set.Ioi 0) := by
  have hvi := hv_int m; have hM : 1 ≤ K + m := Nat.le_add_right_of_le sys.hK
  rw [← Nat.cast_add] at hvi ⊢; generalize K + m = M at hvi hM ⊢; rw [lagrangian_mul_pdf_eq]
  exact ((hvi.const_mul _).add ((integrableOn_mul_gammaPDFReal hM sys.hμ).const_mul _)).sub
    (integrableOn_sum_exp_term_M hM sys hv_meas hv_nonneg)

private lemma mafLagrangian_hasSum {K : ℕ} (sys : MultiProcessOUSystem K)
    (β ζ : ℝ) {v : ℝ → ℝ} (hv_nonneg : ∀ z ≥ 0, 0 ≤ v z) (hv_meas : Measurable v)
    (hv_int : ∀ m : ℕ, IntegrableOn
      (fun z ↦ v z * ProbabilityTheory.gammaPDFReal (K + m) sys.μ z) (Set.Ioi 0))
    (hv_sum : Summable (fun m : ℕ ↦ mafNegBinomWeight K sys.ε (K + m) *
      ∫ z in Set.Ioi 0, v z * ProbabilityTheory.gammaPDFReal (K + m) sys.μ z)) :
    HasSum (fun m : ℕ ↦ mafNegBinomWeight K sys.ε (K + m) * ∫ z in Set.Ioi 0,
        (mafPointwiseObj sys z (v z) - β * (v z + z) - ζ * (1 - sys.ε) * v z) *
          ProbabilityTheory.gammaPDFReal (K + m) sys.μ z)
      (mafPolicyTotalMSE sys v - β * mafPolicyEpochLen sys v -
        ζ * (1 - sys.ε) * mafErlangExpectation K sys.ε sys.μ v) := by
  have hw := hasSum_mafNegBinomWeight sys.hK sys.hε_nonneg sys.hε_lt_one
  have hs_exp : ∀ k : Fin K, Summable (fun m : ℕ ↦ mafNegBinomWeight K sys.ε (K + m) *
      ∫ z in Set.Ioi 0, Real.exp (-2 * sys.θ k * (v z + z)) *
        ProbabilityTheory.gammaPDFReal (K + m) sys.μ z) := fun k ↦ by
    refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg
        (mafNegBinomWeight_nonneg sys.hε_nonneg sys.hε_lt_one m)
        (setIntegral_nonneg measurableSet_Ioi fun z _ ↦ mul_nonneg (Real.exp_nonneg _)
          (ProbabilityTheory.gammaPDFReal_nonneg (a := (K : ℝ) + (m : ℝ)) (r := sys.μ)
            (add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr sys.hK) (Nat.cast_nonneg m)) sys.hμ z)))
      (fun m ↦ mul_le_of_le_one_right (mafNegBinomWeight_nonneg sys.hε_nonneg sys.hε_lt_one m) ?_)
      hw.summable
    have hM : 1 ≤ K + m := Nat.le_add_right_of_le sys.hK
    rw [← Nat.cast_add]; generalize K + m = M at hM
    have hle1 := setIntegral_mono_on
      (integrableOn_exp_policy_mul_gammaPDFReal hM sys.hμ (sys.hθ k) hv_meas hv_nonneg)
      (integrableOn_gammaPDFReal_Ioi hM sys.hμ) measurableSet_Ioi fun z hz ↦
        mul_le_of_le_one_left (ProbabilityTheory.gammaPDFReal_nonneg (a := (M : ℝ)) (r := sys.μ)
          (by positivity) sys.hμ z) (Real.exp_le_one_iff.mpr (by
            have := hv_nonneg z (le_of_lt hz); have := sys.hθ k; nlinarith [mem_Ioi.mp hz]))
    rwa [integral_Ioi_gammaPDFReal_eq_one hM sys.hμ] at hle1
  have hs1 := hv_sum.hasSum.mul_left (mafTotalVar sys - β - ζ * (1 - sys.ε))
  have hs2 := (hasSum_mafNegBinomWeight_mul_shape_div sys.hK sys.hε_nonneg sys.hε_lt_one
    sys.μ).mul_left (mafTotalVar sys - β)
  have hs3 := hasSum_sum fun (k : Fin K) (_ : k ∈ Finset.univ) ↦
    (hw.mul_left (mafExpCoeff sys k)).sub ((hs_exp k).hasSum.mul_left (mafExpCoeff sys k))
  convert (hs1.add hs2).sub hs3 using 1
  · ext m; have hvi := hv_int m; have hM : 1 ≤ K + m := Nat.le_add_right_of_le sys.hK
    rw [← Nat.cast_add] at hvi ⊢; generalize K + m = M at hvi hM ⊢
    have hi1 := hvi.const_mul (mafTotalVar sys - β - ζ * (1 - sys.ε))
    have hi2 := (integrableOn_mul_gammaPDFReal hM sys.hμ).const_mul (mafTotalVar sys - β)
    have hi12 : IntegrableOn (fun z : ℝ ↦
        (mafTotalVar sys - β - ζ * (1 - sys.ε)) * (v z * ProbabilityTheory.gammaPDFReal M sys.μ z) +
        (mafTotalVar sys - β) * (z * ProbabilityTheory.gammaPDFReal M sys.μ z)) (Set.Ioi 0) :=
      hi1.add hi2
    rw [lagrangian_mul_pdf_eq, integral_sub hi12
        (integrableOn_sum_exp_term_M hM sys hv_meas hv_nonneg),
      integral_add hi1 hi2, integral_const_mul, integral_const_mul,
      integral_Ioi_mul_gammaPDFReal_eq hM sys.hμ,
      integral_Ioi_sum_exp_term_M hM sys hv_meas hv_nonneg, mul_sub, mul_add, Finset.mul_sum]
    exact congr_arg₂ (· - ·) (by ring) (Finset.sum_congr rfl fun k _ ↦ by ring)
  · unfold mafTotalVar mafExpCoeff
    rw [mafPolicyTotalMSE_def, mafPolicyEpochLen_def]
    simp only [sub_mul, Finset.sum_mul, mafErlangExpectation_def]
    have h1 : (∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) *
        ∑' m : ℕ, mafNegBinomWeight K sys.ε (K + m) *
          ∫ z in Set.Ioi 0, v z * ProbabilityTheory.gammaPDFReal (K + m) sys.μ z) =
        ∑ k : Fin K, (∑' m : ℕ, mafNegBinomWeight K sys.ε (K + m) *
          ∫ z in Set.Ioi 0, v z * ProbabilityTheory.gammaPDFReal (K + m) sys.μ z) *
          ouStationaryVar (sys.θ k) (sys.σ k) :=
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    have h2 : (∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) *
        ((K : ℝ) / (sys.μ * (1 - sys.ε)))) =
        ∑ k : Fin K, ((K : ℝ) / (sys.μ * (1 - sys.ε))) *
          ouStationaryVar (sys.θ k) (sys.σ k) :=
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    have h3 : (∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) *
          ((∑' m : ℕ, mafNegBinomWeight K sys.ε (K + m) *
              ∫ z in Set.Ioi 0, v z * ProbabilityTheory.gammaPDFReal (K + m) sys.μ z) +
            (K : ℝ) / (sys.μ * (1 - sys.ε)) -
            1 / (2 * sys.θ k) * (sys.μ / (sys.μ + 2 * sys.θ k)) *
              (1 - ∑' m : ℕ, mafNegBinomWeight K sys.ε (K + m) *
                ∫ z in Set.Ioi 0, Real.exp (-2 * sys.θ k * (v z + z)) *
                  ProbabilityTheory.gammaPDFReal (K + m) sys.μ z))) =
        (∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) *
          ∑' m : ℕ, mafNegBinomWeight K sys.ε (K + m) *
            ∫ z in Set.Ioi 0, v z * ProbabilityTheory.gammaPDFReal (K + m) sys.μ z) +
        (∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) *
          ((K : ℝ) / (sys.μ * (1 - sys.ε)))) -
        ((∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) * (1 / (2 * sys.θ k)) *
            (sys.μ / (sys.μ + 2 * sys.θ k)) * 1) -
          (∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) * (1 / (2 * sys.θ k)) *
            (sys.μ / (sys.μ + 2 * sys.θ k)) *
            ∑' m : ℕ, mafNegBinomWeight K sys.ε (K + m) *
              ∫ z in Set.Ioi 0, Real.exp (-2 * sys.θ k * (v z + z)) *
                ProbabilityTheory.gammaPDFReal (K + m) sys.μ z)) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h3, h1, h2]
    simp only [← Finset.sum_sub_distrib]
    ring

/-- Integrated Lagrangian inequality over the negative-binomial Erlang mixture. -/
theorem mafLagrangian_integrated_ge {K : ℕ} (sys : MultiProcessOUSystem K)
    {β_star ζ_star τ : ℝ} (hτ : 0 ≤ τ)
    (hdual : β_star + ζ_star * (1 - sys.ε) = mafThresholdCurve sys τ)
    {w : ℝ → ℝ} (hw_nonneg : ∀ z ≥ 0, 0 ≤ w z) (hw_meas : Measurable w)
    (hw_int : ∀ m : ℕ, IntegrableOn
      (fun z ↦ w z * ProbabilityTheory.gammaPDFReal (K + m) sys.μ z) (Set.Ioi 0))
    (hw_sum : Summable (fun m : ℕ ↦ mafNegBinomWeight K sys.ε (K + m) *
      ∫ z in Set.Ioi 0, w z * ProbabilityTheory.gammaPDFReal (K + m) sys.μ z)) :
    mafPolicyTotalMSE sys (thresholdPolicy τ) -
        β_star * mafPolicyEpochLen sys (thresholdPolicy τ) -
        ζ_star * (1 - sys.ε) * mafErlangExpectation K sys.ε sys.μ (thresholdPolicy τ) ≤
      mafPolicyTotalMSE sys w - β_star * mafPolicyEpochLen sys w -
        ζ_star * (1 - sys.ε) * mafErlangExpectation K sys.ε sys.μ w := by
  have hmeas_thr : Measurable (thresholdPolicy τ) := measurable_thresholdPolicy τ
  have hs1 := mafLagrangian_hasSum sys β_star ζ_star (fun z _ ↦ thresholdPolicy_nonneg τ z)
    hmeas_thr (integrableOn_thresholdPolicy_k_m sys hτ)
    (summable_thresholdPolicy_k_m sys hτ)
  have hs2 := mafLagrangian_hasSum sys β_star ζ_star hw_nonneg hw_meas hw_int hw_sum
  rw [← hs1.tsum_eq, ← hs2.tsum_eq]
  refine Summable.tsum_le_tsum (fun m ↦ ?_) hs1.summable hs2.summable
  refine mul_le_mul_of_nonneg_left ?_ (mafNegBinomWeight_nonneg sys.hε_nonneg sys.hε_lt_one m)
  refine setIntegral_mono_on
    (mafLagrangian_integrableOn sys β_star ζ_star (fun z _ ↦ thresholdPolicy_nonneg τ z)
      hmeas_thr (integrableOn_thresholdPolicy_k_m sys hτ) m)
    (mafLagrangian_integrableOn sys β_star ζ_star hw_nonneg hw_meas hw_int m)
    measurableSet_Ioi fun z hz ↦ mul_le_mul_of_nonneg_right
      (mafPointwise_convex_lagrangian sys hdual (hw_nonneg z (le_of_lt hz)))
      (ProbabilityTheory.gammaPDFReal_nonneg (a := (K : ℝ) + (m : ℝ)) (r := sys.μ)
        (add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr sys.hK) (Nat.cast_nonneg m)) sys.hμ z)

/-- Variational minimality of `mafOptimalThreshold sys β` over all feasible thresholds
$\tau \ge \mathrm{mafConstraintThreshold}\;\mathrm{sys}$. -/
theorem mafDinkelbachOptimal_variational_le {K : ℕ} (sys : MultiProcessOUSystem K)
    {β : ℝ} (hβ_lo : mafThresholdCurve sys 0 ≤ β)
    (hβ_hi : β < ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k))
    {τ : ℝ} (hτ_con : mafConstraintThreshold sys ≤ τ) :
    mafDinkelbachOptimal sys β ≤ mafDinkelbachAux sys β τ := by
  have hτ_nonneg : 0 ≤ τ := le_trans (mafConstraintThreshold_nonneg sys) hτ_con
  have hτ_star_nonneg := mafOptimalThreshold_nonneg sys β
  have hmeas_thr : Measurable (thresholdPolicy τ) := measurable_thresholdPolicy τ
  have hL := mafLagrangian_integrated_ge sys hτ_star_nonneg (mafThreshold_dual_eq sys hβ_lo hβ_hi)
    (w := thresholdPolicy τ) (fun z _ ↦ thresholdPolicy_nonneg τ z) hmeas_thr
    (integrableOn_thresholdPolicy_k_m sys hτ_nonneg) (summable_thresholdPolicy_k_m sys hτ_nonneg)
  rw [mafPolicyTotalMSE_thresholdPolicy sys hτ_star_nonneg,
    mafPolicyEpochLen_thresholdPolicy sys hτ_star_nonneg,
    mafErlangExpectation_thresholdPolicy_eq sys hτ_star_nonneg,
    mafPolicyTotalMSE_thresholdPolicy sys hτ_nonneg,
    mafPolicyEpochLen_thresholdPolicy sys hτ_nonneg,
    mafErlangExpectation_thresholdPolicy_eq sys hτ_nonneg] at hL
  have hcs := mafThreshold_complementary_slackness sys hβ_lo hβ_hi
  rw [mafErlangExpectation_thresholdPolicy_eq sys hτ_star_nonneg] at hcs
  have hfeas_τ : (K : ℝ) / sys.fmax - (K : ℝ) / sys.μ ≤
      (1 - sys.ε) * mafExpectedWait K sys.ε sys.μ τ := by
    obtain ⟨_, hcon_eq⟩ := apply_mafConstraintThreshold_eq sys
    have hmul := mul_le_mul_of_nonneg_left
      ((strictMonoOn_mafExpectedWait sys.hK sys.hε_nonneg sys.hε_lt_one sys.hμ).monotoneOn
        (mafConstraintThreshold_nonneg sys) hτ_nonneg hτ_con) sys.one_sub_eps_pos.le
    rw [hcon_eq, ← mul_assoc, mul_one_div_cancel sys.one_sub_eps_pos.ne', one_mul] at hmul
    exact le_trans (le_max_left _ _) hmul
  have hζ_ge := mul_le_mul_of_nonneg_left hfeas_τ (mafLagrangeMultiplier_nonneg sys β)
  rw [mafDinkelbachOptimal_def, mafDinkelbachAux_def, mafDinkelbachAux_def]; linarith

/-- `mafDinkelbachOptimal sys` is strictly decreasing on
$[G_{\boldsymbol{\theta},\boldsymbol{\sigma}}(0), \sum_{k=1}^K \sigma_k^2 / (2\theta_k))$. -/
theorem strictAntiOn_mafDinkelbachOptimal {K : ℕ} (sys : MultiProcessOUSystem K) :
    StrictAntiOn (mafDinkelbachOptimal sys)
      (Set.Ico (mafThresholdCurve sys 0)
        (∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k))) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  have hvar := mafDinkelbachOptimal_variational_le sys hβ₂.1 hβ₂.2
    (τ := mafOptimalThreshold sys β₁) (le_max_right _ _)
  have hmul := mul_lt_mul_of_pos_right hlt
    (mafThresholdEpochLen_pos sys (mafOptimalThreshold_nonneg sys β₁))
  simp only [mafDinkelbachOptimal_def, mafDinkelbachAux_def] at hvar ⊢; linarith

/-- `mafDinkelbachOptimal sys` is continuous on
$[G_{\boldsymbol{\theta},\boldsymbol{\sigma}}(0), \sum_{k=1}^K \sigma_k^2 / (2\theta_k))$. -/
theorem continuousOn_mafDinkelbachOptimal {K : ℕ} (sys : MultiProcessOUSystem K) :
    ContinuousOn (mafDinkelbachOptimal sys)
      (Set.Ico (mafThresholdCurve sys 0)
        (∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k))) := by
  set I := Set.Ico (mafThresholdCurve sys 0) (∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k))
  have hτ_cont : ContinuousOn (mafOptimalThreshold sys) I :=
    (continuousOn_thresholdInv_mafThresholdCurve sys).sup continuousOn_const
  have hτ_maps : MapsTo (mafOptimalThreshold sys) I (Set.Ici 0) :=
    fun β _ ↦ mafOptimalThreshold_nonneg sys β
  have hH_cont := continuousOn_mafExpectedWait sys.hK sys.hε_nonneg sys.hε_lt_one sys.hμ
  have hMSE_cont : ContinuousOn (mafThresholdTotalMSE sys) (Set.Ici 0) :=
    continuousOn_finset_sum_opt Finset.univ fun k _ ↦
      continuousOn_const.mul ((hH_cont.add continuousOn_const).sub
        (continuousOn_const.mul (continuousOn_const.sub
          (continuousOn_mafEpochLaplace sys.hK sys.hε_nonneg sys.hε_lt_one sys.hμ (sys.hθ k)))))
  exact (hMSE_cont.comp hτ_cont hτ_maps).sub
    (continuousOn_id.mul ((hH_cont.add continuousOn_const).comp hτ_cont hτ_maps))

/-- At $\beta = G_{\boldsymbol{\theta},\boldsymbol{\sigma}}(0)$, `mafDinkelbachOptimal` is
strictly positive. -/
theorem mafDinkelbachOptimal_zero_curve_pos {K : ℕ} (sys : MultiProcessOUSystem K) :
    0 < mafDinkelbachOptimal sys (mafThresholdCurve sys 0) := by
  set τ₀ := mafOptimalThreshold sys (mafThresholdCurve sys 0)
  have hτ₀_nonneg : 0 ≤ τ₀ := mafOptimalThreshold_nonneg sys (mafThresholdCurve sys 0)
  have hmeas_thr₀ : Measurable (thresholdPolicy τ₀) := measurable_thresholdPolicy τ₀
  have hs := mafLagrangian_hasSum sys (mafThresholdCurve sys 0) 0
    (fun z _ ↦ thresholdPolicy_nonneg τ₀ z) hmeas_thr₀
    (integrableOn_thresholdPolicy_k_m sys hτ₀_nonneg) (summable_thresholdPolicy_k_m sys hτ₀_nonneg)
  rw [mafPolicyTotalMSE_thresholdPolicy sys hτ₀_nonneg,
    mafPolicyEpochLen_thresholdPolicy sys hτ₀_nonneg] at hs
  set f : ℝ → ℝ := fun z ↦ mafPointwiseObj sys z (thresholdPolicy τ₀ z) -
    mafThresholdCurve sys 0 * (thresholdPolicy τ₀ z + z) - 0 * (1 - sys.ε) * thresholdPolicy τ₀ z
  have hf_nonneg : ∀ z : ℝ, 0 ≤ f z := fun z ↦ by
    have hconv := mafPointwiseObj_zero_convex_ineq sys (thresholdPolicy τ₀ z + z) 0
    dsimp only [f]; rw [mafPointwiseObj_eq_zero_add sys z]; simp only [mafPointwiseObj_zero_zero,
      zero_add, sub_zero, zero_mul] at hconv ⊢; linarith
  set c₀ : ℝ := mafPointwiseObj sys 0 (1 / 2) - mafThresholdCurve sys 0 * (1 / 2)
  have hc₀ : 0 < c₀ := by
    have hcont : Continuous (fun t : ℝ ↦ mafPointwiseObj sys 0 t) :=
      continuous_mafPointwiseObj_zero sys
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ mafPointwiseObj sys 0 t)
      (mafThresholdCurve sys) (by norm_num : (0 : ℝ) < 1 / 2) hcont.continuousOn
      (fun t _ ↦ hasDerivAt_mafPointwiseObj_zero sys t)
    have hG := strictMono_mafThresholdCurve sys hc.1
    rw [mafPointwiseObj_zero_zero, sub_zero, sub_zero, eq_div_iff (by norm_num)] at hslope
    dsimp only [c₀]; nlinarith
  set pdfK := ProbabilityTheory.gammaPDFReal (K : ℝ) sys.μ
  have hpdfK : ∀ z, 0 ≤ pdfK z := ProbabilityTheory.gammaPDFReal_nonneg
    (a := (K : ℝ)) (r := sys.μ) (Nat.cast_pos.mpr sys.hK) sys.hμ
  have hsub : Set.Ioc (1 / 2 : ℝ) 1 ⊆ Set.Ioi 0 := fun _ hz ↦ lt_trans (by norm_num) hz.1
  have hint0 := mafLagrangian_integrableOn sys (mafThresholdCurve sys 0) 0
    (fun z _ ↦ thresholdPolicy_nonneg τ₀ z) hmeas_thr₀
    (integrableOn_thresholdPolicy_k_m sys hτ₀_nonneg) 0
  simp only [Nat.cast_zero, add_zero] at hint0
  have hmono : (∫ z in Set.Ioc (1 / 2 : ℝ) 1, c₀ * pdfK z) ≤
      ∫ z in Set.Ioc (1 / 2 : ℝ) 1, f z * pdfK z := by
    refine setIntegral_mono_on
      (((integrableOn_gammaPDFReal_Ioi sys.hK sys.hμ).mono_set hsub).const_mul c₀)
      (hint0.mono_set hsub) measurableSet_Ioc fun z hz ↦ mul_le_mul_of_nonneg_right ?_ (hpdfK z)
    have hconv := mafPointwiseObj_zero_convex_ineq sys (thresholdPolicy τ₀ z + z) (1 / 2)
    have hG_le := (strictMono_mafThresholdCurve sys).monotone (by norm_num : (0 : ℝ) ≤ 1 / 2)
    dsimp only [f, c₀]; rw [mafPointwiseObj_eq_zero_add sys z]; simp only [zero_mul, sub_zero]
    have hmul := mul_le_mul_of_nonneg_right hG_le
      (by linarith [thresholdPolicy_nonneg τ₀ z, hz.1] : 0 ≤ thresholdPolicy τ₀ z + z - 1 / 2)
    linarith
  have hpdf_pos : 0 < ∫ z in Set.Ioc (1 / 2 : ℝ) 1, pdfK z := by
    rw [← intervalIntegral.integral_of_le (by norm_num)]
    refine intervalIntegral.integral_pos (by norm_num : (1 / 2 : ℝ) < 1)
      ((TauCeti.Probability.continuousOn_gammaPDFReal (K : ℝ) sys.μ).mono
        fun z hz ↦ lt_of_lt_of_le (by norm_num) hz.1)
      (fun z _ ↦ hpdfK z) ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
    dsimp only [pdfK]; rw [TauCeti.Probability.gammaPDFReal_nat_eq (r := sys.μ) sys.hK zero_le_one]
    have hμ := sys.hμ; positivity
  have hset : (∫ z in Set.Ioc (1 / 2 : ℝ) 1, f z * pdfK z) ≤
      ∫ z in Set.Ioi (0 : ℝ), f z * pdfK z :=
    setIntegral_mono_set hint0 (ae_of_all _ fun z ↦ mul_nonneg (hf_nonneg z) (hpdfK z))
      (ae_of_all _ hsub)
  have hpos_sum : 0 < ∑' m : ℕ, mafNegBinomWeight K sys.ε (K + m) *
      ∫ z in Set.Ioi (0 : ℝ), f z * ProbabilityTheory.gammaPDFReal (K + m) sys.μ z := by
    refine hs.summable.tsum_pos (fun m ↦ mul_nonneg
        (mafNegBinomWeight_nonneg sys.hε_nonneg sys.hε_lt_one m)
        (setIntegral_nonneg measurableSet_Ioi fun z _ ↦ mul_nonneg (hf_nonneg z)
          (ProbabilityTheory.gammaPDFReal_nonneg (a := (K : ℝ) + (m : ℝ)) (r := sys.μ)
            (add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr sys.hK) (Nat.cast_nonneg m)) sys.hμ z)))
      0 (mul_pos ?_ ?_)
    · rw [mafNegBinomWeight_def]; simp only [add_zero, Nat.sub_self, pow_zero, mul_one,
        Nat.choose_self, Nat.cast_one, one_mul]; exact pow_pos sys.one_sub_eps_pos K
    · rw [integral_const_mul] at hmono; simp only [Nat.cast_zero, add_zero]
      linarith [mul_pos hc₀ hpdf_pos]
  rw [mafDinkelbachOptimal_def, mafDinkelbachAux_def]; linarith [hs.tsum_eq]

/-- There exists $\beta_{\mathrm{hi}} \in [G_{\boldsymbol{\theta},\boldsymbol{\sigma}}(0),
\sum_{k=1}^K \sigma_k^2 / (2\theta_k))$ at which `mafDinkelbachOptimal sys β_hi < 0`. -/
theorem exists_mafDinkelbachOptimal_neg {K : ℕ} (sys : MultiProcessOUSystem K) :
    ∃ β_hi : ℝ, mafThresholdCurve sys 0 ≤ β_hi ∧
      β_hi < ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) ∧
      mafDinkelbachOptimal sys β_hi < 0 := by
  have := sys.neZero
  have hC₀_pos : 0 < ∑ k : Fin K, mafExpCoeff sys k *
      (1 - mafEpochLaplace K sys.ε sys.μ (sys.θ k) 0) := by
    refine Finset.sum_pos (fun k _ ↦ ?_) Finset.univ_nonempty
    have hθ := sys.hθ k; have hσ := sys.hσ k; have hμ := sys.hμ
    have hc : 0 < mafExpCoeff sys k := by
      rw [mafExpCoeff]; have := ouStationaryVar_pos hθ hσ; positivity
    have hF := mafEpochLaplace_lt_one sys.hK sys.hε_nonneg sys.hε_lt_one hμ hθ le_rfl; nlinarith
  have hlim : Tendsto (fun x : ℝ ↦
      (mafTotalVar sys - mafThresholdCurve sys x) * mafThresholdEpochLen sys x) atTop (𝓝 0) := by
    have hrew : (fun x : ℝ ↦
        (mafTotalVar sys - mafThresholdCurve sys x) * mafThresholdEpochLen sys x) =
        fun x : ℝ ↦ ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) *
          (sys.μ / (sys.μ + 2 * sys.θ k)) *
            (Real.exp (-2 * sys.θ k * x) * mafThresholdEpochLen sys x) := by
      ext x; rw [mafTotalVar, mafThresholdCurve_def, ← Finset.sum_sub_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrew, show (0 : ℝ) = ∑ _k : Fin K, 0 by simp]
    refine tendsto_finset_sum_opt Finset.univ fun k _ ↦ ?_; have hθ := sys.hθ k
    have hexp_mul : Tendsto (fun x : ℝ ↦ Real.exp (-2 * sys.θ k * x) * mafThresholdEpochLen sys x)
        atTop (𝓝 0) := by
      have hsum := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (2 * sys.θ k)
        (by positivity)).add ((tendsto_const_nhds (x := (K : ℝ) / (sys.μ * (1 - sys.ε)))).mul
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (2 * sys.θ k) (by positivity)))
      simp only [mul_zero, add_zero] at hsum
      have hupper : Tendsto (fun x : ℝ ↦
          Real.exp (-(2 * sys.θ k) * x) * (x + (K : ℝ) / (sys.μ * (1 - sys.ε)))) atTop (𝓝 0) :=
        hsum.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
                        rw [Real.rpow_one, Real.rpow_zero]; ring)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
            exact mul_nonneg (Real.exp_nonneg _) (mafThresholdEpochLen_pos sys hx).le) ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rw [show -2 * sys.θ k * x = -(2 * sys.θ k) * x by ring]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      rw [mafThresholdEpochLen_def]
      have hH_le : mafExpectedWait K sys.ε sys.μ x ≤ x := by
        rw [mafExpectedWait_def]
        have hs_w := hasSum_mafNegBinomWeight sys.hK sys.hε_nonneg sys.hε_lt_one
        have h1 := Summable.tsum_le_tsum (fun m ↦ mul_le_mul_of_nonneg_left
            (erlangTailWait_le_self (Nat.le_add_right_of_le sys.hK) sys.hμ hx)
            (mafNegBinomWeight_nonneg sys.hε_nonneg sys.hε_lt_one m))
          (summable_mafNegBinomWeight_mul_erlangTailWait sys.hK sys.hε_nonneg sys.hε_lt_one
            sys.hμ hx) (hs_w.summable.mul_right x)
        rwa [tsum_mul_right, hs_w.tsum_eq, one_mul] at h1
      linarith
    simpa using tendsto_const_nhds.mul hexp_mul
  obtain ⟨x, hx⟩ := Filter.eventually_atTop.mp
    ((eventually_ge_atTop (mafConstraintThreshold sys)).and
      (hlim.eventually (Iio_mem_nhds hC₀_pos)))
  have hx_ge := (hx x le_rfl).1; have hx_lt := (hx x le_rfl).2
  have hx_nonneg : 0 ≤ x := le_trans (mafConstraintThreshold_nonneg sys) hx_ge
  refine ⟨mafThresholdCurve sys x, (strictMono_mafThresholdCurve sys).monotone hx_nonneg,
    mafThresholdCurve_lt_sum_stationaryVar sys x, ?_⟩
  rw [mafDinkelbachOptimal_def, show mafOptimalThreshold sys (mafThresholdCurve sys x) = x by
    rw [mafOptimalThreshold_def,
      thresholdInv_apply (strictMonoOn_mafThresholdCurve_Ici sys) hx_nonneg, max_eq_left hx_ge],
    mafDinkelbachAux_def,
    show mafThresholdTotalMSE sys x = mafTotalVar sys * mafThresholdEpochLen sys x -
        ∑ k : Fin K, mafExpCoeff sys k * (1 - mafEpochLaplace K sys.ε sys.μ (sys.θ k) x) by
      rw [mafThresholdTotalMSE_def, mafTotalVar, Finset.sum_mul, ← Finset.sum_sub_distrib,
        mafThresholdEpochLen_def]; exact Finset.sum_congr rfl fun k _ ↦ by rw [mafExpCoeff]; ring]
  have hC_ge : (∑ k : Fin K, mafExpCoeff sys k * (1 - mafEpochLaplace K sys.ε sys.μ (sys.θ k) 0)) ≤
      ∑ k : Fin K, mafExpCoeff sys k * (1 - mafEpochLaplace K sys.ε sys.μ (sys.θ k) x) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hθ := sys.hθ k; have hμ := sys.hμ
    have hc : 0 ≤ mafExpCoeff sys k := by
      rw [mafExpCoeff]; have := ouStationaryVar_nonneg hθ (sys.σ k); positivity
    have hF_le := (strictAntiOn_mafEpochLaplace sys.hK sys.hε_nonneg sys.hε_lt_one hμ
      hθ).antitoneOn le_rfl hx_nonneg hx_nonneg
    nlinarith
  linarith

/-- Existence and uniqueness of the optimal long-term average sum MSE root $\beta^* \in
[G_{\boldsymbol{\theta},\boldsymbol{\sigma}}(0), \sum_{k=1}^K \sigma_k^2 / (2\theta_k))$
solving $p(\beta^*) = 0$ (eqs. (33), (36)). -/
theorem existsUnique_mafDinkelbachRoot {K : ℕ} (sys : MultiProcessOUSystem K) :
    ∃! β_star : ℝ,
      mafThresholdCurve sys 0 ≤ β_star ∧
      β_star < ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) ∧
      mafDinkelbachOptimal sys β_star = 0 := by
  obtain ⟨β_hi, hβ_hi_lo, hβ_hi_lt, hneg⟩ := exists_mafDinkelbachOptimal_neg sys
  have hpos := mafDinkelbachOptimal_zero_curve_pos sys
  have hcont : ContinuousOn (mafDinkelbachOptimal sys) (Set.Icc (mafThresholdCurve sys 0) β_hi) :=
    (continuousOn_mafDinkelbachOptimal sys).mono (Set.Icc_subset_Ico_right hβ_hi_lt)
  obtain ⟨β_star, hβ_mem, hroot⟩ := intermediate_value_Icc' hβ_hi_lo hcont ⟨hneg.le, hpos.le⟩
  refine ⟨β_star, ⟨hβ_mem.1, lt_of_le_of_lt hβ_mem.2 hβ_hi_lt, hroot⟩, fun y hy ↦ ?_⟩
  rcases lt_trichotomy y β_star with hlt | rfl | hgt
  · have := strictAntiOn_mafDinkelbachOptimal sys
      ⟨hy.1, hy.2.1⟩ ⟨hβ_mem.1, lt_of_le_of_lt hβ_mem.2 hβ_hi_lt⟩ hlt; linarith [hy.2.2]
  · rfl
  · have := strictAntiOn_mafDinkelbachOptimal sys
      ⟨hβ_mem.1, lt_of_le_of_lt hβ_mem.2 hβ_hi_lt⟩ ⟨hy.1, hy.2.1⟩ hgt; linarith [hy.2.2]

/-! ### 5. Global variational optimality of the MAF threshold policy -/

/-- Global variational optimality of the Maximum-Age-First (MAF) threshold waiting policy under
erasure status feedback: there exists a unique optimal long-term average sum MSE $\beta^* \in
[G_{\boldsymbol{\theta},\boldsymbol{\sigma}}(0), \sum_{k=1}^K \sigma_k^2 / (2\theta_k))$
solving $p(\beta^*) = 0$, and the threshold policy $w^*(z) = [\tau^*_{\mathrm{MAF}} - z]^+$ is
feasible for the sampling constraint and minimizes `mafPolicyAvgSumMSE` over all measurable
nonnegative waiting policies $w$. -/
theorem theorem_1_maf_optimal_threshold {K : ℕ} (sys : MultiProcessOUSystem K) :
    ∃! β_star : ℝ,
      mafThresholdCurve sys 0 ≤ β_star ∧
      β_star < ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) ∧
      mafDinkelbachOptimal sys β_star = 0 ∧
      let τ_star := mafOptimalThreshold sys β_star
      let w_star := thresholdPolicy τ_star
      0 ≤ τ_star ∧ (∀ z ≥ 0, 0 ≤ w_star z) ∧
      (K : ℝ) / sys.fmax - (K : ℝ) / sys.μ ≤
        (1 - sys.ε) * mafErlangExpectation K sys.ε sys.μ w_star ∧
      mafPolicyAvgSumMSE sys w_star = β_star ∧
      ∀ w : ℝ → ℝ, (∀ z ≥ 0, 0 ≤ w z) → Measurable w →
        (∀ m : ℕ, IntegrableOn
          (fun z ↦ w z * ProbabilityTheory.gammaPDFReal (K + m) sys.μ z) (Set.Ioi 0)) →
        Summable (fun m : ℕ ↦ mafNegBinomWeight K sys.ε (K + m) *
          ∫ z in Set.Ioi 0, w z * ProbabilityTheory.gammaPDFReal (K + m) sys.μ z) →
        (K : ℝ) / sys.fmax - (K : ℝ) / sys.μ ≤
          (1 - sys.ε) * mafErlangExpectation K sys.ε sys.μ w →
        mafPolicyAvgSumMSE sys w_star ≤ mafPolicyAvgSumMSE sys w := by
  obtain ⟨β_star, hβ, huniq⟩ := existsUnique_mafDinkelbachRoot sys
  refine ⟨β_star, ⟨hβ.1, hβ.2.1, hβ.2.2, ?_⟩, fun y hy ↦ huniq y ⟨hy.1, hy.2.1, hy.2.2.1⟩⟩
  set τ_star := mafOptimalThreshold sys β_star; set w_star := thresholdPolicy τ_star
  have hτ_nonneg : 0 ≤ τ_star := mafOptimalThreshold_nonneg sys β_star
  have hmse_eq : mafPolicyAvgSumMSE sys w_star = β_star := by
    rw [mafPolicyAvgSumMSE_thresholdPolicy sys hτ_nonneg,
      div_eq_iff (mafThresholdEpochLen_pos sys hτ_nonneg).ne']
    have hroot := hβ.2.2; rw [mafDinkelbachOptimal_def, mafDinkelbachAux_def] at hroot; linarith
  refine ⟨hτ_nonneg, fun z _ ↦ thresholdPolicy_nonneg τ_star z,
    mafThreshold_feasible sys β_star, hmse_eq,
    fun w hw_nonneg hw_meas hw_int hw_sum hw_feas ↦ ?_⟩
  rw [hmse_eq]
  have hL := mafLagrangian_integrated_ge sys hτ_nonneg (mafThreshold_dual_eq sys hβ.1 hβ.2.1)
    hw_nonneg hw_meas hw_int hw_sum
  rw [mafPolicyTotalMSE_thresholdPolicy sys hτ_nonneg,
    mafPolicyEpochLen_thresholdPolicy sys hτ_nonneg] at hL
  have hroot := hβ.2.2; rw [mafDinkelbachOptimal_def, mafDinkelbachAux_def] at hroot
  have hcs := mafThreshold_complementary_slackness sys hβ.1 hβ.2.1
  have hζ_ge := mul_le_mul_of_nonneg_left hw_feas (mafLagrangeMultiplier_nonneg sys β_star)
  rw [mafPolicyAvgSumMSE_def, le_div_iff₀ (mafPolicyEpochLen_pos sys hw_nonneg)]; linarith

/-! ### 6. Monotonicity of the optimal threshold in $\beta$ and $\epsilon$ -/

/-- Shape-step difference identity for `erlangTailWait`:
$\tilde{H}_M(\tau) - \tilde{H}_{M+1}(\tau) = \frac{1}{\mu}\gamma(\mu\tau, M+1) \ge 0$. -/
theorem erlangTailWait_sub_succ {M : ℕ} (hM : 1 ≤ M) {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 ≤ τ) :
    erlangTailWait M μ τ - erlangTailWait (M + 1) μ τ =
      (1 / μ) * normIncompleteGamma (μ * τ) (M + 1) := by
  let d : ℝ → ℝ := fun t ↦ erlangTailWait M μ t - erlangTailWait (M + 1) μ t -
    (1 / μ) * normIncompleteGamma (μ * t) (M + 1)
  have hd0 : d 0 = 0 := by simp [d, erlangTailWait_zero]
  have hd_cont : ContinuousOn d (Set.Ici 0) :=
    (((continuous_erlangTailWait M μ).sub (continuous_erlangTailWait (M + 1) μ)).sub
      (continuous_const.mul ((continuous_normIncompleteGamma (M + 1)).comp
        (continuous_const.mul continuous_id)))).continuousOn
  have hd_deriv : ∀ t ∈ interior (Set.Ici (0 : ℝ)), HasDerivAt d 0 t := by
    intro t ht; rw [interior_Ici] at ht
    have hlin : HasDerivAt (fun s : ℝ ↦ μ * s) μ t := by simpa using (hasDerivAt_id t).const_mul μ
    have hd3 := ((hasDerivAt_normIncompleteGamma (by omega : 1 ≤ M + 1)
      (mul_pos hμ ht)).comp t hlin).const_mul (1 / μ)
    refine (((hasDerivAt_erlangTailWait hM hμ ht).sub
      (hasDerivAt_erlangTailWait (by omega : 1 ≤ M + 1) hμ ht)).sub hd3).congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    rw [normIncompleteGamma_add_one hM (mul_pos hμ ht).le]; field_simp [hμ.ne']; ring
  have hmono1 := monotoneOn_of_deriv_nonneg (convex_Ici 0) hd_cont
    (fun t ht ↦ (hd_deriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [(hd_deriv t ht).deriv])
  have hmono2 := monotoneOn_of_deriv_nonneg (convex_Ici 0) hd_cont.neg
    (fun t ht ↦ (hd_deriv t ht).neg.differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [(hd_deriv t ht).neg.deriv]; simp)
  have hle1 := hmono1 le_rfl hτ hτ; have hle2 := hmono2 le_rfl hτ hτ
  dsimp only [d, Pi.neg_apply] at hle1 hle2 hd0; linarith

/-- `erlangTailWait (K + m) μ τ` is antitone in `m : ℕ` for `K ≥ 1`, `μ > 0`, and `τ ≥ 0`. -/
theorem antitone_erlangTailWait_shape {K : ℕ} (hK : 1 ≤ K) {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 ≤ τ) :
    Antitone (fun m : ℕ ↦ erlangTailWait (K + m) μ τ) := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  have hsub := erlangTailWait_sub_succ (Nat.le_add_right_of_le hK (k := m)) hμ hτ
  have hnonneg : 0 ≤ (1 / μ) * normIncompleteGamma (μ * τ) (K + m + 1) :=
    mul_nonneg (one_div_nonneg.mpr hμ.le) (normIncompleteGamma_nonneg _ _)
  rw [show K + (m + 1) = K + m + 1 by omega]; linarith

private def negBinomPartialSum (K n : ℕ) (ε : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), mafNegBinomWeight K ε (K + m)

private lemma hasDerivAt_negBinomPartialSum {K : ℕ} (hK : 1 ≤ K) (n : ℕ) (ε : ℝ) :
    HasDerivAt (negBinomPartialSum K n)
      (-(K : ℝ) * (Nat.choose (n + K) K : ℝ) * ε ^ n * (1 - ε) ^ (K - 1)) ε := by
  induction n with
  | zero =>
    have h0 : negBinomPartialSum K 0 = fun t : ℝ ↦ (1 - t) ^ K := by
      ext t; simp [negBinomPartialSum, mafNegBinomWeight_def]
    rw [h0]; convert ((hasDerivAt_id ε).const_sub 1).fun_pow K using 1
    · rfl
    · rw [zero_add, Nat.choose_self]; simp
  | succ n ih =>
    have hstep : negBinomPartialSum K (n + 1) = fun t : ℝ ↦ negBinomPartialSum K n t +
        (Nat.choose ((n + 1) + (K - 1)) (K - 1) : ℝ) * t ^ (n + 1) * (1 - t) ^ K := by
      ext t; rw [negBinomPartialSum, negBinomPartialSum, Finset.sum_range_succ,
        mafNegBinomWeight_def, show K + (n + 1) - 1 = (n + 1) + (K - 1) by omega,
        Nat.add_sub_cancel_left]
    rw [hstep]
    have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * ε ^ n) ε := by
      simpa only [id_eq, Nat.add_sub_cancel, mul_one] using (hasDerivAt_id ε).fun_pow (n + 1)
    have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ K) ((K : ℝ) * (1 - ε) ^ (K - 1) * (-1)) ε :=
      ((hasDerivAt_id ε).const_sub 1).fun_pow K
    convert ih.add ((hd1.mul hd2).const_mul (Nat.choose ((n + 1) + (K - 1)) (K - 1) : ℝ)) using 1
    · ext t; simp only [Pi.add_apply, Pi.mul_apply, mul_assoc]
    · have h5 : (n + 1) + (K - 1) = n + K := by omega
      have h6 : K - 1 + 1 = K := Nat.sub_add_cancel hK
      have hchoose : (Nat.choose (n + K) (K - 1) : ℝ) * ((n + 1 : ℕ) : ℝ) =
          (K : ℝ) * (Nat.choose (n + K) K : ℝ) := by
        have hnat := Nat.choose_succ_right_eq (n + K) (K - 1)
        rw [h6, show n + K - (K - 1) = n + 1 by omega] at hnat
        have hcast : ((Nat.choose (n + K) K * K : ℕ) : ℝ) =
            ((Nat.choose (n + K) (K - 1) * (n + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        simpa [Nat.cast_mul, mul_comm] using hcast.symm
      have hch_pascal : (Nat.choose ((n + 1) + K) K : ℝ) =
          (Nat.choose (n + K) (K - 1) : ℝ) + (Nat.choose (n + K) K : ℝ) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
        rw [show n + 1 + (k + 1) = (n + (k + 1)).succ by omega, Nat.succ_sub_one]
        exact_mod_cast Nat.choose_succ_succ (n + (k + 1)) k
      have hpow_1e : (1 - ε) ^ K = (1 - ε) ^ (K - 1) * (1 - ε) := by
        conv_lhs => rw [← h6, pow_succ]
      rw [h5, hch_pascal, hpow_1e, pow_succ ε n]
      generalize (Nat.choose (n + K) (K - 1) : ℝ) = A at hchoose ⊢
      generalize (Nat.choose (n + K) K : ℝ) = B at hchoose ⊢
      calc -(K : ℝ) * (A + B) * (ε ^ n * ε) * (1 - ε) ^ (K - 1)
          = (-(K : ℝ) * B + A * ((n + 1 : ℕ) : ℝ) * (1 - ε)) * ε ^ n * (1 - ε) ^ (K - 1) -
              (K : ℝ) * A * (ε ^ n * ε) * (1 - ε) ^ (K - 1) := by rw [hchoose]; ring
        _ = -(K : ℝ) * B * ε ^ n * (1 - ε) ^ (K - 1) +
              A * (((n + 1 : ℕ) : ℝ) * ε ^ n * ((1 - ε) ^ (K - 1) * (1 - ε)) +
                ε ^ n * ε * ((K : ℝ) * (1 - ε) ^ (K - 1) * -1)) := by ring

private lemma antitoneOn_negBinomPartialSum {K : ℕ} (hK : 1 ≤ K) (n : ℕ) :
    AntitoneOn (negBinomPartialSum K n) (Set.Ico 0 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ico 0 1)
    ((continuous_finset_sum_opt _ fun m _ ↦ ?_).continuousOn)
    (fun ε _ ↦ (hasDerivAt_negBinomPartialSum hK n ε).differentiableAt.differentiableWithinAt)
    fun ε hε ↦ ?_
  · simp only [mafNegBinomWeight_def]
    exact (continuous_const.mul (continuous_pow _)).mul ((continuous_const.sub continuous_id).pow _)
  rw [interior_Ico] at hε; rw [(hasDerivAt_negBinomPartialSum hK n ε).deriv]
  have hnonneg : 0 ≤ (K : ℝ) * (Nat.choose (n + K) K : ℝ) * ε ^ n * (1 - ε) ^ (K - 1) := by
    have := hε.1.le; have := sub_nonneg.mpr hε.2.le; positivity
  linarith

private lemma sum_by_parts_negBinom (K N : ℕ) (ε μ τ : ℝ) :
    (∑ m ∈ Finset.range (N + 1), mafNegBinomWeight K ε (K + m) * erlangTailWait (K + m) μ τ) =
      erlangTailWait (K + N) μ τ * negBinomPartialSum K N ε +
        ∑ n ∈ Finset.range N,
          (erlangTailWait (K + n) μ τ - erlangTailWait (K + (n + 1)) μ τ) *
            negBinomPartialSum K n ε := by
  induction N with
  | zero => simp [negBinomPartialSum, mul_comm]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ,
      show negBinomPartialSum K (N + 1) ε =
        negBinomPartialSum K N ε + mafNegBinomWeight K ε (K + (N + 1)) by
        rw [negBinomPartialSum, negBinomPartialSum, Finset.sum_range_succ _ (N + 1)]]; ring

/-- For fixed $K \ge 1$, $\mu > 0$, and $\tau \ge 0$, `mafExpectedWait K ε μ τ` is antitone in
the erasure probability $\epsilon \in [0, 1)$. -/
theorem antitoneOn_mafExpectedWait_erasure {K : ℕ} (hK : 1 ≤ K) {μ τ : ℝ}
    (hμ : 0 < μ) (hτ : 0 ≤ τ) :
    AntitoneOn (fun ε : ℝ ↦ mafExpectedWait K ε μ τ) (Set.Ico 0 1) := by
  intro ε₁ hε₁ ε₂ hε₂ hle; dsimp only; rw [mafExpectedWait_def, mafExpectedWait_def]
  have hs₁ := (summable_mafNegBinomWeight_mul_erlangTailWait hK hε₁.1 hε₁.2 hμ hτ).hasSum
  have hs₂ := (summable_mafNegBinomWeight_mul_erlangTailWait hK hε₂.1 hε₂.2 hμ hτ).hasSum
  refine le_of_tendsto_of_tendsto (hs₂.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    (hs₁.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)) (Filter.Eventually.of_forall fun N ↦ ?_)
  simp only [Function.comp_apply]; rw [sum_by_parts_negBinom, sum_by_parts_negBinom]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (antitoneOn_negBinomPartialSum hK N hε₁ hε₂ hle)
      (erlangTailWait_nonneg (by omega) hμ hτ))
    (Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left
      (antitoneOn_negBinomPartialSum hK n hε₁ hε₂ hle)
      (sub_nonneg.mpr (antitone_erlangTailWait_shape hK hμ hτ (Nat.le_succ n))))

/-- Monotonicity of the optimal MAF threshold branches (`Remark 5`, `\label{remark_thm1}`): the
inverse threshold curve $G_{\boldsymbol{\theta},\boldsymbol{\sigma}}^{-1}(\beta)$ is strictly
increasing on $[G_{\boldsymbol{\theta},\boldsymbol{\sigma}}(0), \sum_{k=1}^K \sigma_k^2 /
(2\theta_k))$, and the sampling-constraint threshold branch is monotonically increasing in
$\epsilon \in [0, 1)$, and strictly increasing in $\epsilon \in [0, 1)$ whenever $f_{\max} < \mu$.
-/
theorem remark_2_maf_threshold_monotone_in_erasure {K : ℕ} (sys : MultiProcessOUSystem K) :
    StrictMonoOn (thresholdInv (mafThresholdCurve sys))
      (Set.Ico (mafThresholdCurve sys 0)
        (∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k))) ∧
    MonotoneOn (fun ε : ℝ ↦ thresholdInv (mafExpectedWait K ε sys.μ)
      ((1 / (1 - ε)) * max ((K : ℝ) / sys.fmax - (K : ℝ) / sys.μ) 0)) (Set.Ico 0 1) ∧
    (sys.fmax < sys.μ → StrictMonoOn (fun ε : ℝ ↦ thresholdInv (mafExpectedWait K ε sys.μ)
      ((1 / (1 - ε)) * max ((K : ℝ) / sys.fmax - (K : ℝ) / sys.μ) 0)) (Set.Ico 0 1)) := by
  have hG_mono : StrictMonoOn (thresholdInv (mafThresholdCurve sys))
      (Set.Ico (mafThresholdCurve sys 0)
        (∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k))) := by
    refine (strictMonoOn_thresholdInv (continuous_mafThresholdCurve sys).continuousOn
      (strictMonoOn_mafThresholdCurve_Ici sys)).mono fun β hβ ↦ ⟨hβ.1, ?_⟩
    obtain ⟨x, hx⟩ := Filter.eventually_atTop.mp
      (((tendsto_mafThresholdCurve_atTop sys).eventually (Ioi_mem_nhds hβ.2)).and
        (eventually_ge_atTop (0 : ℝ)))
    exact ⟨x, (hx x le_rfl).2, le_of_lt (hx x le_rfl).1⟩
  set c : ℝ := max ((K : ℝ) / sys.fmax - (K : ℝ) / sys.μ) 0
  set g : ℝ → ℝ := fun ε ↦ thresholdInv (mafExpectedWait K ε sys.μ) ((1 / (1 - ε)) * c)
  have hinv_eq : ∀ ε ∈ Set.Ico (0 : ℝ) 1,
      0 ≤ g ε ∧ (1 - ε) * mafExpectedWait K ε sys.μ (g ε) = c := by
    intro ε hε; have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
    obtain ⟨x, hx⟩ := Filter.eventually_atTop.mp
      (((tendsto_mafExpectedWait_atTop sys.hK hε.1 hε.2 sys.hμ).eventually_ge_atTop
        ((1 / (1 - ε)) * c)).and (eventually_ge_atTop (0 : ℝ)))
    obtain ⟨hτ, hH⟩ := apply_thresholdInv_eq (continuousOn_mafExpectedWait sys.hK hε.1 hε.2 sys.hμ)
      (strictMonoOn_mafExpectedWait sys.hK hε.1 hε.2 sys.hμ)
      (by rw [mafExpectedWait_zero]
          exact mul_nonneg (one_div_nonneg.mpr h1ε.le) (le_max_right _ _))
      ⟨x, (hx x le_rfl).2, (hx x le_rfl).1⟩
    exact ⟨hτ, by rw [hH, ← mul_assoc, mul_one_div_cancel h1ε.ne', one_mul]⟩
  refine ⟨hG_mono, fun ε₁ hε₁ ε₂ hε₂ hle ↦ ?_, fun hfmax ε₁ hε₁ ε₂ hε₂ hlt ↦ ?_⟩
  · obtain ⟨hτ₁, h1⟩ := hinv_eq ε₁ hε₁; obtain ⟨hτ₂, h2⟩ := hinv_eq ε₂ hε₂
    have hH_ant := antitoneOn_mafExpectedWait_erasure sys.hK sys.hμ hτ₁ hε₁ hε₂ hle
    have hprod := mul_le_mul (by linarith : 1 - ε₂ ≤ 1 - ε₁) hH_ant
      (mafExpectedWait_nonneg sys.hK hε₂.1 hε₂.2 sys.hμ hτ₁) (sub_pos.mpr hε₁.2).le
    have hH_le := le_of_mul_le_mul_left (by linarith :
      (1 - ε₂) * mafExpectedWait K ε₂ sys.μ (g ε₁) ≤ (1 - ε₂) * mafExpectedWait K ε₂ sys.μ (g ε₂))
      (sub_pos.mpr hε₂.2)
    by_contra hlt; push Not at hlt
    linarith [strictMonoOn_mafExpectedWait sys.hK hε₂.1 hε₂.2 sys.hμ hτ₂ hτ₁ hlt]
  · obtain ⟨hτ₁, h1⟩ := hinv_eq ε₁ hε₁; obtain ⟨hτ₂, h2⟩ := hinv_eq ε₂ hε₂
    have hc_pos : 0 < c := lt_of_lt_of_le (sub_pos.mpr (div_lt_div_of_pos_left
      (Nat.cast_pos.mpr sys.hK) sys.hfmax hfmax)) (le_max_left _ _)
    have hH₁_pos : 0 < mafExpectedWait K ε₁ sys.μ (g ε₁) :=
      pos_of_mul_pos_right (by linarith) (sub_pos.mpr hε₁.2).le
    have hH_ant := antitoneOn_mafExpectedWait_erasure sys.hK sys.hμ hτ₁ hε₁ hε₂ hlt.le
    have hprod1 := mul_le_mul_of_nonneg_left hH_ant (sub_pos.mpr hε₂.2).le
    have hprod2 := mul_lt_mul_of_pos_right (sub_lt_sub_left hlt 1) hH₁_pos
    have hH_lt := lt_of_mul_lt_mul_left (by linarith :
      (1 - ε₂) * mafExpectedWait K ε₂ sys.μ (g ε₁) < (1 - ε₂) * mafExpectedWait K ε₂ sys.μ (g ε₂))
      (sub_pos.mpr hε₂.2).le
    by_contra hle; push Not at hle
    linarith [(strictMonoOn_mafExpectedWait sys.hK hε₂.1 hε₂.2 sys.hμ).monotoneOn hτ₂ hτ₁ hle]

private def sysWith {K : ℕ} (sys : MultiProcessOUSystem K)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) : MultiProcessOUSystem K :=
  { sys with ε := ε, hε_nonneg := hε₀, hε_lt_one := hε₁ }

private lemma hasDerivAt_normIncompleteGamma_mul {M : ℕ} (hM : 1 ≤ M)
    {μ z : ℝ} (hμ : 0 < μ) (hz : 0 < z) :
    HasDerivAt (fun t : ℝ ↦ normIncompleteGamma (μ * t) M)
      (ProbabilityTheory.gammaPDFReal (M : ℝ) μ z) z := by
  have hlin : HasDerivAt (fun t : ℝ ↦ μ * t) μ z := by
    simpa using (hasDerivAt_id z).const_mul μ
  have hd := (hasDerivAt_normIncompleteGamma hM (mul_pos hμ hz)).comp z hlin
  convert hd using 1
  · rfl
  · rw [TauCeti.Probability.gammaPDFReal_nat_eq (r := μ) hM hz.le, mul_pow]
    have hM_sub : (M - 1) + 1 = M := Nat.sub_add_cancel hM
    have hpow : μ ^ M = μ ^ (M - 1) * μ := by conv_lhs => rw [← hM_sub, pow_succ]
    rw [hpow]; ring

private lemma sum_by_parts_negBinom_gen (K N : ℕ) (ε : ℝ) (f : ℕ → ℝ) :
    (∑ m ∈ Finset.range (N + 1), mafNegBinomWeight K ε (K + m) * f m) =
      f N * negBinomPartialSum K N ε +
        ∑ n ∈ Finset.range N, (f n - f (n + 1)) * negBinomPartialSum K n ε := by
  induction N with
  | zero => simp [negBinomPartialSum, mul_comm]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ,
      show negBinomPartialSum K (N + 1) ε =
        negBinomPartialSum K N ε + mafNegBinomWeight K ε (K + (N + 1)) by
        rw [negBinomPartialSum, negBinomPartialSum, Finset.sum_range_succ _ (N + 1)]]; ring

private lemma tsum_negBinomWeight_mul_le_of_monotone {K : ℕ} (hK : 1 ≤ K)
    {ε₁ ε₂ : ℝ} (hε₁₀ : 0 ≤ ε₁) (hε₁₂ : ε₁ ≤ ε₂) (hε₂₁ : ε₂ < 1) {f : ℕ → ℝ}
    (hf_mono : Monotone f) (hf_nonneg : ∀ m : ℕ, 0 ≤ f m)
    (hf_sum₁ : Summable (fun m : ℕ ↦ mafNegBinomWeight K ε₁ (K + m) * f m))
    (hf_sum₂ : Summable (fun m : ℕ ↦ mafNegBinomWeight K ε₂ (K + m) * f m)) :
    (∑' m : ℕ, mafNegBinomWeight K ε₁ (K + m) * f m) ≤
      ∑' m : ℕ, mafNegBinomWeight K ε₂ (K + m) * f m := by
  have hε₁₁ : ε₁ < 1 := lt_of_le_of_lt hε₁₂ hε₂₁
  have hε₂₀ : 0 ≤ ε₂ := le_trans hε₁₀ hε₁₂
  have hw₁ := hasSum_mafNegBinomWeight hK hε₁₀ hε₁₁
  have hw₂ := hasSum_mafNegBinomWeight hK hε₂₀ hε₂₁
  refine le_of_tendsto (hf_sum₁.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    (Filter.Eventually.of_forall fun N ↦ ?_)
  simp only [Function.comp_apply]
  have hS₁_le : negBinomPartialSum K N ε₁ ≤ 1 := by
    rw [negBinomPartialSum, ← hw₁.tsum_eq]
    exact hw₁.summable.sum_le_tsum (Finset.range (N + 1)) fun m _ ↦
      mafNegBinomWeight_nonneg hε₁₀ hε₁₁ m
  have htail_w : 1 - negBinomPartialSum K N ε₂ =
      ∑' m : ℕ, mafNegBinomWeight K ε₂ (K + (m + (N + 1))) := by
    have hsplit := hw₂.summable.sum_add_tsum_nat_add (N + 1)
    rw [hw₂.tsum_eq] at hsplit
    rw [negBinomPartialSum]; linarith
  have htail_w_sum : Summable (fun m : ℕ ↦ mafNegBinomWeight K ε₂ (K + (m + (N + 1)))) :=
    (summable_nat_add_iff (N + 1)).mpr hw₂.summable
  have htail_f_sum : Summable (fun m : ℕ ↦
      mafNegBinomWeight K ε₂ (K + (m + (N + 1))) * f (m + (N + 1))) :=
    (summable_nat_add_iff (N + 1)).mpr hf_sum₂
  have htail_le : f N * (1 - negBinomPartialSum K N ε₂) ≤
      ∑' m : ℕ, mafNegBinomWeight K ε₂ (K + (m + (N + 1))) * f (m + (N + 1)) := by
    rw [htail_w, mul_comm, ← htail_w_sum.tsum_mul_right]
    exact (htail_w_sum.mul_right (f N)).tsum_le_tsum
      (fun m ↦ mul_le_mul_of_nonneg_left (hf_mono (by omega : N ≤ m + (N + 1)))
        (mafNegBinomWeight_nonneg hε₂₀ hε₂₁ _))
      htail_f_sum
  have hS_ant : negBinomPartialSum K N ε₂ ≤ negBinomPartialSum K N ε₁ :=
    antitoneOn_negBinomPartialSum hK N ⟨hε₁₀, hε₁₁⟩ ⟨hε₂₀, hε₂₁⟩ hε₁₂
  have hbd_le : f N * negBinomPartialSum K N ε₁ - f N * negBinomPartialSum K N ε₂ ≤
      f N * (1 - negBinomPartialSum K N ε₂) := by
    rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (sub_le_sub_right hS₁_le _) (hf_nonneg N)
  have hsum_le : (∑ n ∈ Finset.range N, (f n - f (n + 1)) * negBinomPartialSum K n ε₁) ≤
      ∑ n ∈ Finset.range N, (f n - f (n + 1)) * negBinomPartialSum K n ε₂ := by
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have hdiff : f n - f (n + 1) ≤ 0 := sub_nonpos.mpr (hf_mono (Nat.le_succ n))
    have hn_ant := antitoneOn_negBinomPartialSum hK n ⟨hε₁₀, hε₁₁⟩ ⟨hε₂₀, hε₂₁⟩ hε₁₂
    nlinarith
  have hsplit_f := hf_sum₂.sum_add_tsum_nat_add (N + 1)
  have hsbp₁ := sum_by_parts_negBinom_gen K N ε₁ f
  have hsbp₂ := sum_by_parts_negBinom_gen K N ε₂ f
  linarith

private lemma monotone_integral_lagrangian_gammaPDFReal {K : ℕ} (sys : MultiProcessOUSystem K)
    {β τ : ℝ} (hτ : 0 ≤ τ) (hβ_lo : mafThresholdCurve sys 0 ≤ β)
    (hβ_hi : β < ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k))
    (hτ_inv : thresholdInv (mafThresholdCurve sys) β ≤ τ) :
    Monotone (fun m : ℕ ↦ ∫ z in Set.Ioi (0 : ℝ),
      (mafPointwiseObj sys 0 (max τ z) - β * max τ z) *
        ProbabilityTheory.gammaPDFReal (K + m) sys.μ z) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  set M := K + m
  have hM : 1 ≤ M := Nat.le_add_right_of_le sys.hK
  set ψ : ℝ → ℝ := fun t ↦ mafPointwiseObj sys 0 t - β * t
  set ψ' : ℝ → ℝ := fun t ↦ mafThresholdCurve sys t - β
  set φ : ℝ → ℝ := fun z ↦ mafPointwiseObj sys 0 (max τ z) - β * max τ z
  set D : ℝ → ℝ := fun z ↦
    normIncompleteGamma (sys.μ * z) M - normIncompleteGamma (sys.μ * z) (M + 1)
  set dD : ℝ → ℝ := fun z ↦
    ProbabilityTheory.gammaPDFReal (M : ℝ) sys.μ z -
      ProbabilityTheory.gammaPDFReal ((M + 1 : ℕ) : ℝ) sys.μ z
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t ↦
    (hasDerivAt_mafPointwiseObj_zero sys t).sub (by simpa using (hasDerivAt_id t).const_mul β)
  have hψ_cont : Continuous ψ :=
    (continuous_mafPointwiseObj_zero sys).sub (continuous_const.mul continuous_id)
  have hψ'_cont : Continuous ψ' := (continuous_mafThresholdCurve sys).sub continuous_const
  have hφ_cont : Continuous φ := hψ_cont.comp (continuous_const.max continuous_id)
  have hψ'_nonneg : ∀ t : ℝ, τ ≤ t → 0 ≤ ψ' t := by
    intro t ht
    obtain ⟨_, hG⟩ := exists_mafThresholdCurve_eq sys hβ_lo hβ_hi
    have hle := (strictMono_mafThresholdCurve sys).monotone (le_trans hτ_inv ht)
    dsimp only [ψ']; linarith
  have hD0 : D 0 = 0 := by simp [D]
  have hD_cont : Continuous D :=
    ((continuous_normIncompleteGamma M).comp (continuous_const.mul continuous_id)).sub
      ((continuous_normIncompleteGamma (M + 1)).comp (continuous_const.mul continuous_id))
  have hD_eq : ∀ z ≥ 0,
      D z = (sys.μ * z) ^ M * Real.exp (-(sys.μ * z)) / (M.factorial : ℝ) := by
    intro z hz; dsimp only [D]
    rw [normIncompleteGamma_add_one hM (mul_nonneg sys.hμ.le hz)]; ring
  have hD_nonneg : ∀ z ≥ 0, 0 ≤ D z := fun z hz ↦ by
    rw [hD_eq z hz]; have := sys.hμ; positivity
  have hD_deriv : ∀ z > 0, HasDerivAt D (dD z) z := fun z hz ↦
    (hasDerivAt_normIncompleteGamma_mul hM sys.hμ hz).sub
      (hasDerivAt_normIncompleteGamma_mul (by omega : 1 ≤ M + 1) sys.hμ hz)
  have hdD_int : Integrable dD volume :=
    (TauCeti.Probability.integrable_gammaPDFReal (a := (M : ℝ)) (r := sys.μ)
        (by positivity) sys.hμ).sub
      (TauCeti.Probability.integrable_gammaPDFReal (a := ((M + 1 : ℕ) : ℝ)) (r := sys.μ)
        (by positivity) sys.hμ)
  have hbound : ∀ R : ℝ, 0 ≤ R →
      -(φ R * D R) ≤ ∫ z in (0 : ℝ)..R, φ z * (-dD z) := by
    intro R hR
    rw [show (∫ z in (0 : ℝ)..R, φ z * (-dD z)) = -(∫ z in (0 : ℝ)..R, φ z * dD z) by
      simp_rw [mul_neg, intervalIntegral.integral_neg]]
    refine neg_le_neg ?_
    have hint_D₀ : ∀ b : ℝ, 0 ≤ b → (∫ z in (0 : ℝ)..b, dD z) = D b := fun b hb ↦ by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb hD_cont.continuousOn
        (fun z hz ↦ hD_deriv z hz.1) hdD_int.intervalIntegrable
      rwa [hD0, sub_zero] at h
    rcases le_or_gt R τ with hRτ | hτR
    · have hcon : (∫ z in (0 : ℝ)..R, φ z * dD z) = ∫ z in (0 : ℝ)..R, ψ τ * dD z := by
        refine intervalIntegral.integral_congr fun z hz ↦ ?_
        have hz_le : z ≤ τ := le_trans ((Set.uIcc_of_le hR).symm ▸ hz).2 hRτ
        dsimp only [φ, ψ]; rw [max_eq_left hz_le]
      rw [hcon, intervalIntegral.integral_const_mul, hint_D₀ R hR]
      dsimp only [φ, ψ]; rw [max_eq_left hRτ]
    · have hsplit : (∫ z in (0 : ℝ)..R, φ z * dD z) =
          (∫ z in (0 : ℝ)..τ, φ z * dD z) + (∫ z in τ..R, φ z * dD z) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hdD_int.intervalIntegrable.continuousOn_mul hφ_cont.continuousOn)
          (hdD_int.intervalIntegrable.continuousOn_mul hφ_cont.continuousOn)).symm
      have h1 : (∫ z in (0 : ℝ)..τ, φ z * dD z) = ψ τ * D τ := by
        have hcon : (∫ z in (0 : ℝ)..τ, φ z * dD z) = ∫ z in (0 : ℝ)..τ, ψ τ * dD z := by
          refine intervalIntegral.integral_congr fun z hz ↦ ?_
          have hz_le : z ≤ τ := ((Set.uIcc_of_le hτ).symm ▸ hz).2
          dsimp only [φ, ψ]; rw [max_eq_left hz_le]
        rw [hcon, intervalIntegral.integral_const_mul, hint_D₀ τ hτ]
      have h2 : (∫ z in τ..R, φ z * dD z) =
          ψ R * D R - ψ τ * D τ - ∫ z in τ..R, ψ' z * D z := by
        have hcon : (∫ z in τ..R, φ z * dD z) = ∫ z in τ..R, ψ z * dD z := by
          refine intervalIntegral.integral_congr fun z hz ↦ ?_
          have hτ_le : τ ≤ z := ((Set.uIcc_of_le hτR.le).symm ▸ hz).1
          dsimp only [φ, ψ]; rw [max_eq_right hτ_le]
        rw [hcon]
        exact intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
          hψ_cont.continuousOn hD_cont.continuousOn (fun z _ ↦ hψ_deriv z)
          (fun z hz ↦ hD_deriv z (lt_of_le_of_lt hτ (by
            rw [min_eq_left hτR.le] at hz; exact hz.1)))
          (hψ'_cont.intervalIntegrable _ _) hdD_int.intervalIntegrable
      have hnonneg_tail : 0 ≤ ∫ z in τ..R, ψ' z * D z :=
        intervalIntegral.integral_nonneg hτR.le fun z hz ↦
          mul_nonneg (hψ'_nonneg z hz.1) (hD_nonneg z (le_trans hτ hz.1))
      have hφR : φ R = ψ R := by dsimp only [φ, ψ]; rw [max_eq_right hτR.le]
      rw [hsplit, h1, h2, ← hφR]; linarith
  have hlag_int : ∀ n : ℕ, IntegrableOn (fun z : ℝ ↦
      φ z * ProbabilityTheory.gammaPDFReal ((K + n : ℕ) : ℝ) sys.μ z) (Set.Ioi 0) := fun n ↦ by
    have hi := mafLagrangian_integrableOn sys β 0 (fun z _ ↦ thresholdPolicy_nonneg τ z)
      (measurable_thresholdPolicy τ) (integrableOn_thresholdPolicy_k_m sys hτ) n
    refine hi.congr_fun (fun z _ ↦ ?_) measurableSet_Ioi
    dsimp only; rw [Nat.cast_add, mafPointwiseObj_eq_zero_add, thresholdPolicy_add_eq_max]
    simp only [zero_mul, sub_zero, φ]
  have hint_m := hlag_int m
  have hint_m1 : IntegrableOn (fun z : ℝ ↦
      φ z * ProbabilityTheory.gammaPDFReal ((M + 1 : ℕ) : ℝ) sys.μ z) (Set.Ioi 0) := by
    simpa only [show K + (m + 1) = M + 1 by omega] using hlag_int (m + 1)
  have hint_diff : IntegrableOn (fun z : ℝ ↦ φ z * (-dD z)) (Set.Ioi 0) := by
    have hfun : (fun z : ℝ ↦ φ z * (-dD z)) = fun z : ℝ ↦
        φ z * ProbabilityTheory.gammaPDFReal ((M + 1 : ℕ) : ℝ) sys.μ z -
        φ z * ProbabilityTheory.gammaPDFReal (M : ℝ) sys.μ z := by
      ext z; dsimp only [dD]; ring
    rw [hfun]; exact hint_m1.sub hint_m
  have htend_rhs := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint_diff tendsto_id
  set A : ℝ := (∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k)) + |β|
  set B : ℝ := ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k) *
    ((1 / (2 * sys.θ k)) * (sys.μ / (sys.μ + 2 * sys.θ k)))
  have hφ_le : ∀ R : ℝ, max τ 1 ≤ R → |φ R| ≤ A * R + B := by
    intro R hR
    have hτR : τ ≤ R := le_trans (le_max_left _ _) hR
    have hR0 : 0 ≤ R := le_trans zero_le_one (le_trans (le_max_right _ _) hR)
    have hφR : φ R = mafPointwiseObj sys 0 R - β * R := by
      dsimp only [φ]; rw [max_eq_right hτR]
    rw [hφR]
    have hobj_le : |mafPointwiseObj sys 0 R| ≤
        (∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k)) * R + B := by
      rw [mafPointwiseObj_def]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hterm : ∀ k : Fin K, |ouStationaryVar (sys.θ k) (sys.σ k) *
          (R + 0 - 1 / (2 * sys.θ k) * (sys.μ / (sys.μ + 2 * sys.θ k)) *
            (1 - Real.exp (-2 * sys.θ k * (R + 0))))| ≤
          ouStationaryVar (sys.θ k) (sys.σ k) * R +
            ouStationaryVar (sys.θ k) (sys.σ k) *
              (1 / (2 * sys.θ k) * (sys.μ / (sys.μ + 2 * sys.θ k))) := by
        intro k
        have hθ := sys.hθ k; have hμ := sys.hμ
        have hvar := ouStationaryVar_nonneg hθ (sys.σ k)
        have hexp_pos : 0 < Real.exp (-2 * sys.θ k * R) := Real.exp_pos _
        have hexp_le : Real.exp (-2 * sys.θ k * R) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        have hc_nonneg : 0 ≤ 1 / (2 * sys.θ k) * (sys.μ / (sys.μ + 2 * sys.θ k)) := by positivity
        rw [add_zero, abs_mul, abs_of_nonneg hvar]
        have habs : |R - 1 / (2 * sys.θ k) * (sys.μ / (sys.μ + 2 * sys.θ k)) *
            (1 - Real.exp (-2 * sys.θ k * R))| ≤
            R + 1 / (2 * sys.θ k) * (sys.μ / (sys.μ + 2 * sys.θ k)) := by
          refine abs_le.mpr ⟨?_, ?_⟩
          · have h1 : 1 / (2 * sys.θ k) * (sys.μ / (sys.μ + 2 * sys.θ k)) *
                (1 - Real.exp (-2 * sys.θ k * R)) ≤
                1 / (2 * sys.θ k) * (sys.μ / (sys.μ + 2 * sys.θ k)) * 1 :=
              mul_le_mul_of_nonneg_left (by linarith) hc_nonneg
            linarith
          · have h2 : 0 ≤ 1 / (2 * sys.θ k) * (sys.μ / (sys.μ + 2 * sys.θ k)) *
                (1 - Real.exp (-2 * sys.θ k * R)) :=
              mul_nonneg hc_nonneg (by linarith)
            linarith
        calc ouStationaryVar (sys.θ k) (sys.σ k) *
              |R - 1 / (2 * sys.θ k) * (sys.μ / (sys.μ + 2 * sys.θ k)) *
                (1 - Real.exp (-2 * sys.θ k * R))|
            ≤ ouStationaryVar (sys.θ k) (sys.σ k) *
                (R + 1 / (2 * sys.θ k) * (sys.μ / (sys.μ + 2 * sys.θ k))) :=
              mul_le_mul_of_nonneg_left habs hvar
          _ = _ := by ring
      calc (∑ k : Fin K, |ouStationaryVar (sys.θ k) (sys.σ k) *
              (R + 0 - 1 / (2 * sys.θ k) * (sys.μ / (sys.μ + 2 * sys.θ k)) *
                (1 - Real.exp (-2 * sys.θ k * (R + 0))))|)
          ≤ ∑ k : Fin K, (ouStationaryVar (sys.θ k) (sys.σ k) * R +
              ouStationaryVar (sys.θ k) (sys.σ k) *
                (1 / (2 * sys.θ k) * (sys.μ / (sys.μ + 2 * sys.θ k)))) :=
            Finset.sum_le_sum fun k _ ↦ hterm k
        _ = (∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k)) * R + B := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    calc |mafPointwiseObj sys 0 R - β * R|
        ≤ |mafPointwiseObj sys 0 R| + |β * R| := abs_sub _ _
      _ = |mafPointwiseObj sys 0 R| + |β| * R := by rw [abs_mul, abs_of_nonneg hR0]
      _ ≤ A * R + B := by dsimp only [A]; linarith
  have hupper : Tendsto (fun R : ℝ ↦
      (A * sys.μ ^ M / (M.factorial : ℝ)) *
        ((R ^ ((M + 1 : ℕ) : ℝ)) * Real.exp (-sys.μ * R)) +
      (B * sys.μ ^ M / (M.factorial : ℝ)) *
        ((R ^ (M : ℝ)) * Real.exp (-sys.μ * R))) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((M + 1 : ℕ) : ℝ) sys.μ
      sys.hμ).const_mul (A * sys.μ ^ M / (M.factorial : ℝ))
    have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (M : ℝ) sys.μ sys.hμ).const_mul
      (B * sys.μ ^ M / (M.factorial : ℝ))
    simpa only [mul_zero, add_zero] using h1.add h2
  have hnorm_lim : Tendsto (fun R : ℝ ↦ ‖-(φ R * D R)‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall fun R ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (max τ 1)] with R hR
    have hR0 : 0 ≤ R := le_trans zero_le_one (le_trans (le_max_right _ _) hR)
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (hD_nonneg R hR0), hD_eq R hR0]
    have hmul := mul_le_mul_of_nonneg_right (hφ_le R hR) (by
      have := sys.hμ
      positivity : 0 ≤ (sys.μ * R) ^ M * Real.exp (-(sys.μ * R)) / (M.factorial : ℝ))
    refine le_trans hmul ?_
    rw [Real.rpow_natCast, Real.rpow_natCast, mul_pow, pow_succ R M,
      show -(sys.μ * R) = -sys.μ * R by ring]
    have hfac : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
    exact le_of_eq (by field_simp [hfac])
  have htend_lhs := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim
  have hle_int : (0 : ℝ) ≤ ∫ z in Set.Ioi (0 : ℝ), φ z * (-dD z) :=
    le_of_tendsto_of_tendsto htend_lhs htend_rhs
      ((eventually_ge_atTop (0 : ℝ)).mono fun R hR ↦ hbound R hR)
  have hint_eq : (∫ z in Set.Ioi (0 : ℝ), φ z * (-dD z)) =
      (∫ z in Set.Ioi (0 : ℝ), φ z * ProbabilityTheory.gammaPDFReal (K + (m + 1)) sys.μ z) -
        ∫ z in Set.Ioi (0 : ℝ), φ z * ProbabilityTheory.gammaPDFReal (K + m) sys.μ z := by
    have hfun : (fun z : ℝ ↦ φ z * (-dD z)) = fun z : ℝ ↦
        φ z * ProbabilityTheory.gammaPDFReal ((M + 1 : ℕ) : ℝ) sys.μ z -
        φ z * ProbabilityTheory.gammaPDFReal (M : ℝ) sys.μ z := by
      ext z; dsimp only [dD]; ring
    rw [hfun, integral_sub hint_m1 hint_m]
    simp only [Nat.cast_add, Nat.cast_one, M, add_assoc]
  rw [hint_eq] at hle_int
  dsimp only [φ] at hle_int
  push_cast at hle_int ⊢
  linarith

/-- Monotonicity of `mafDinkelbachOptimal` with respect to the channel erasure probability
$\epsilon \in [0, 1)$ for fixed $\beta \in [G_{\boldsymbol{\theta},\boldsymbol{\sigma}}(0),
\sum_{k=1}^K \sigma_k^2 / (2\theta_k))$ (`Remark 5`, `\label{remark_thm1}`). -/
theorem mafDinkelbachOptimal_monotone_in_erasure {K : ℕ} (sys : MultiProcessOUSystem K)
    {ε₁ ε₂ : ℝ} (hε₁₀ : 0 ≤ ε₁) (hε₁₂ : ε₁ ≤ ε₂) (hε₂₁ : ε₂ < 1)
    {β : ℝ} (hβ_lo : mafThresholdCurve sys 0 ≤ β)
    (hβ_hi : β < ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k)) :
    mafDinkelbachOptimal
        ({ sys with ε := ε₁, hε_nonneg := hε₁₀, hε_lt_one := lt_of_le_of_lt hε₁₂ hε₂₁ }) β ≤
      mafDinkelbachOptimal
        ({ sys with ε := ε₂, hε_nonneg := le_trans hε₁₀ hε₁₂, hε_lt_one := hε₂₁ }) β := by
  have hε₁₁ : ε₁ < 1 := lt_of_le_of_lt hε₁₂ hε₂₁
  have hε₂₀ : 0 ≤ ε₂ := le_trans hε₁₀ hε₁₂
  set sys₁ := sysWith sys ε₁ hε₁₀ hε₁₁
  set sys₂ := sysWith sys ε₂ hε₂₀ hε₂₁
  set τ₂ := mafOptimalThreshold sys₂ β
  have hcon_mono : mafConstraintThreshold sys₁ ≤ mafConstraintThreshold sys₂ :=
    (remark_2_maf_threshold_monotone_in_erasure sys).2.1 ⟨hε₁₀, hε₁₁⟩ ⟨hε₂₀, hε₂₁⟩ hε₁₂
  have hτ₂_con : mafConstraintThreshold sys₁ ≤ τ₂ := le_trans hcon_mono (le_max_right _ _)
  have hvar := mafDinkelbachOptimal_variational_le sys₁ hβ_lo hβ_hi hτ₂_con
  have hτ₂_nonneg : 0 ≤ τ₂ := mafOptimalThreshold_nonneg sys₂ β
  have hs₁ := mafLagrangian_hasSum sys₁ β 0 (fun z _ ↦ thresholdPolicy_nonneg τ₂ z)
    (measurable_thresholdPolicy τ₂) (integrableOn_thresholdPolicy_k_m sys₁ hτ₂_nonneg)
    (summable_thresholdPolicy_k_m sys₁ hτ₂_nonneg)
  have hs₂ := mafLagrangian_hasSum sys₂ β 0 (fun z _ ↦ thresholdPolicy_nonneg τ₂ z)
    (measurable_thresholdPolicy τ₂) (integrableOn_thresholdPolicy_k_m sys₂ hτ₂_nonneg)
    (summable_thresholdPolicy_k_m sys₂ hτ₂_nonneg)
  rw [mafPolicyTotalMSE_thresholdPolicy sys₁ hτ₂_nonneg,
    mafPolicyEpochLen_thresholdPolicy sys₁ hτ₂_nonneg, zero_mul, zero_mul, sub_zero] at hs₁
  rw [mafPolicyTotalMSE_thresholdPolicy sys₂ hτ₂_nonneg,
    mafPolicyEpochLen_thresholdPolicy sys₂ hτ₂_nonneg, zero_mul, zero_mul, sub_zero] at hs₂
  set φ : ℝ → ℝ := fun z ↦ mafPointwiseObj sys 0 (max τ₂ z) - β * max τ₂ z
  set J : ℕ → ℝ :=
    fun m ↦ ∫ z in Set.Ioi (0 : ℝ), φ z * ProbabilityTheory.gammaPDFReal (K + m) sys.μ z
  have hs₁' : HasSum (fun m : ℕ ↦ mafNegBinomWeight K ε₁ (K + m) * J m)
      (mafDinkelbachAux sys₁ β τ₂) := by
    convert hs₁ using 1
    · ext m; simp only [J, φ, sys₁, sysWith]; congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
      have hpt : mafPointwiseObj (sysWith sys ε₁ hε₁₀ hε₁₁) z (thresholdPolicy τ₂ z) =
          mafPointwiseObj sys 0 (max τ₂ z) := by
        rw [mafPointwiseObj_eq_zero_add, thresholdPolicy_add_eq_max]; rfl
      rw [← hpt, thresholdPolicy_add_eq_max]
      simp only [zero_mul, sub_zero, sysWith]
    · rw [mafDinkelbachAux_def]
  have hs₂' : HasSum (fun m : ℕ ↦ mafNegBinomWeight K ε₂ (K + m) * J m)
      (mafDinkelbachAux sys₂ β τ₂) := by
    convert hs₂ using 1
    · ext m; simp only [J, φ, sys₂, sysWith]; congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
      have hpt : mafPointwiseObj (sysWith sys ε₂ hε₂₀ hε₂₁) z (thresholdPolicy τ₂ z) =
          mafPointwiseObj sys 0 (max τ₂ z) := by
        rw [mafPointwiseObj_eq_zero_add, thresholdPolicy_add_eq_max]; rfl
      rw [← hpt, thresholdPolicy_add_eq_max]
      simp only [zero_mul, sub_zero, sysWith]
    · rw [mafDinkelbachAux_def]
  have hJ_mono : Monotone J :=
    monotone_integral_lagrangian_gammaPDFReal sys hτ₂_nonneg hβ_lo hβ_hi (le_max_left _ _)
  have hw₁ := hasSum_mafNegBinomWeight sys.hK hε₁₀ hε₁₁
  have hw₂ := hasSum_mafNegBinomWeight sys.hK hε₂₀ hε₂₁
  have hs₁_shift : HasSum (fun m : ℕ ↦ mafNegBinomWeight K ε₁ (K + m) * (J m - J 0))
      (mafDinkelbachAux sys₁ β τ₂ - J 0) := by
    convert hs₁'.sub (hw₁.mul_right (J 0)) using 1
    · ext m; ring
    · rw [one_mul]
  have hs₂_shift : HasSum (fun m : ℕ ↦ mafNegBinomWeight K ε₂ (K + m) * (J m - J 0))
      (mafDinkelbachAux sys₂ β τ₂ - J 0) := by
    convert hs₂'.sub (hw₂.mul_right (J 0)) using 1
    · ext m; ring
    · rw [one_mul]
  have hshift_le := tsum_negBinomWeight_mul_le_of_monotone sys.hK hε₁₀ hε₁₂ hε₂₁
    (fun a b hab ↦ sub_le_sub_right (hJ_mono hab) (J 0))
    (fun m ↦ sub_nonneg.mpr (hJ_mono (Nat.zero_le m)))
    hs₁_shift.summable hs₂_shift.summable
  rw [hs₁_shift.tsum_eq, hs₂_shift.tsum_eq] at hshift_le
  have haux_le : mafDinkelbachAux sys₁ β τ₂ ≤ mafDinkelbachAux sys₂ β τ₂ := by linarith
  exact le_trans hvar (by simpa only [mafDinkelbachOptimal_def, τ₂, sys₂, sysWith] using haux_le)

/-- Monotonicity of the unique optimal long-term average sum MSE root $\beta^*$ in the channel
erasure probability $\epsilon \in [0, 1)$ (`Remark 5`, `\label{remark_thm1}`). -/
theorem mafOptimalRoot_monotone_in_erasure {K : ℕ} (sys : MultiProcessOUSystem K)
    {ε₁ ε₂ : ℝ} (hε₁₀ : 0 ≤ ε₁) (hε₁₂ : ε₁ ≤ ε₂) (hε₂₁ : ε₂ < 1)
    {β₁ β₂ : ℝ}
    (hβ₁_lo : mafThresholdCurve sys 0 ≤ β₁)
    (hβ₁_hi : β₁ < ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k))
    (hβ₁_root : mafDinkelbachOptimal
      ({ sys with ε := ε₁, hε_nonneg := hε₁₀, hε_lt_one := lt_of_le_of_lt hε₁₂ hε₂₁ }) β₁ = 0)
    (hβ₂_lo : mafThresholdCurve sys 0 ≤ β₂)
    (hβ₂_hi : β₂ < ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k))
    (hβ₂_root : mafDinkelbachOptimal
      ({ sys with ε := ε₂, hε_nonneg := le_trans hε₁₀ hε₁₂, hε_lt_one := hε₂₁ }) β₂ = 0) :
    β₁ ≤ β₂ := by
  by_contra hlt; push Not at hlt
  set sys₁ := sysWith sys ε₁ hε₁₀ (lt_of_le_of_lt hε₁₂ hε₂₁)
  have hmono := mafDinkelbachOptimal_monotone_in_erasure sys hε₁₀ hε₁₂ hε₂₁ hβ₂_lo hβ₂_hi
  have hanti := strictAntiOn_mafDinkelbachOptimal sys₁ ⟨hβ₂_lo, hβ₂_hi⟩ ⟨hβ₁_lo, hβ₁_hi⟩ hlt
  change mafDinkelbachOptimal sys₁ β₂ ≤ _ at hmono
  change mafDinkelbachOptimal sys₁ β₁ = 0 at hβ₁_root
  linarith

/-- Monotonicity of the full optimal MAF waiting threshold $\tau^*_{\mathrm{MAF}}(\beta^*)$ in the
channel erasure probability $\epsilon \in [0, 1)$ (`Remark 5`, `\label{remark_thm1}`). -/
theorem mafOptimalThreshold_monotone_in_erasure {K : ℕ} (sys : MultiProcessOUSystem K)
    {ε₁ ε₂ : ℝ} (hε₁₀ : 0 ≤ ε₁) (hε₁₂ : ε₁ ≤ ε₂) (hε₂₁ : ε₂ < 1)
    {β₁ β₂ : ℝ}
    (hβ₁_lo : mafThresholdCurve sys 0 ≤ β₁)
    (hβ₁_hi : β₁ < ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k))
    (hβ₁_root : mafDinkelbachOptimal
      ({ sys with ε := ε₁, hε_nonneg := hε₁₀, hε_lt_one := lt_of_le_of_lt hε₁₂ hε₂₁ }) β₁ = 0)
    (hβ₂_lo : mafThresholdCurve sys 0 ≤ β₂)
    (hβ₂_hi : β₂ < ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k))
    (hβ₂_root : mafDinkelbachOptimal
      ({ sys with ε := ε₂, hε_nonneg := le_trans hε₁₀ hε₁₂, hε_lt_one := hε₂₁ }) β₂ = 0) :
    mafOptimalThreshold
        ({ sys with ε := ε₁, hε_nonneg := hε₁₀, hε_lt_one := lt_of_le_of_lt hε₁₂ hε₂₁ }) β₁ ≤
      mafOptimalThreshold
        ({ sys with ε := ε₂, hε_nonneg := le_trans hε₁₀ hε₁₂, hε_lt_one := hε₂₁ }) β₂ := by
  have hβ_le := mafOptimalRoot_monotone_in_erasure sys hε₁₀ hε₁₂ hε₂₁
    hβ₁_lo hβ₁_hi hβ₁_root hβ₂_lo hβ₂_hi hβ₂_root
  have hG_le : thresholdInv (mafThresholdCurve sys) β₁ ≤
      thresholdInv (mafThresholdCurve sys) β₂ :=
    (remark_2_maf_threshold_monotone_in_erasure sys).1.monotoneOn
      ⟨hβ₁_lo, hβ₁_hi⟩ ⟨hβ₂_lo, hβ₂_hi⟩ hβ_le
  have hcon_le : mafConstraintThreshold
      ({ sys with ε := ε₁, hε_nonneg := hε₁₀, hε_lt_one := lt_of_le_of_lt hε₁₂ hε₂₁ }) ≤
      mafConstraintThreshold
      ({ sys with ε := ε₂, hε_nonneg := le_trans hε₁₀ hε₁₂, hε_lt_one := hε₂₁ }) :=
    (remark_2_maf_threshold_monotone_in_erasure sys).2.1
      ⟨hε₁₀, lt_of_le_of_lt hε₁₂ hε₂₁⟩ ⟨le_trans hε₁₀ hε₁₂, hε₂₁⟩ hε₁₂
  exact max_le_max hG_le hcon_le

end Papers.arxiv_2303_13485
