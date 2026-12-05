module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gecia Bravo-Hermsdorff, Róbert Busa-Fekete,
   Mohammad Ghavamzadeh, Andres Muñoz Medina, Umar Syed, "Private and Communication-Efficient
   Algorithms for Entropy Estimation", arXiv:2305.07751 (v1), https://arxiv.org/abs/2305.07751.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07751.EntropyContinuity
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.InformationTheory.KullbackLeibler.Pinsker

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Private Marginal Shannon Entropy Estimation and Un-Logged Rate Counterexample

Formalization of the 1-bit $\alpha$-locally differentially private Shannon entropy estimator from
Section 5.1 of Bravo-Hermsdorff, Busa-Fekete, Ghavamzadeh, Muñoz Medina, and Syed (*Private and
Communication-Efficient Algorithms for Entropy Estimation*, `arXiv:2305.07751v1`), together with
its repaired sample complexity guarantee and an information-theoretic lower bound refuting the
un-logged sample complexity rate claimed in the preprint.

## Main declarations

- `Papers.arxiv_2305_07751.rademacherObsDist`,
  `Papers.arxiv_2305_07751.isProbDist_rademacherObsDist`,
  `Papers.arxiv_2305_07751.rademacherSampleMeasure`: single-user and $n$-user i.i.d. transcript
  measures induced by the 1-bit Rademacher $\alpha$-LDP channel.
- `Papers.arxiv_2305_07751.rademacherL1_concentration`,
  `Papers.arxiv_2305_07751.privateEntropySampleCount`,
  `Papers.arxiv_2305_07751.privateShannonEntropy_guarantee_of_le`,
  `Papers.arxiv_2305_07751.privateShannonEntropy_guarantee`: Hoeffding $L^1$ concentration and
  repaired $O(c^2 (\log(c/\varepsilon))^2 \log(c/\delta) / (\alpha^2 \varepsilon^2))$ sample
  complexity guarantee for 1-bit $\alpha$-LDP Shannon entropy estimation.
- `Papers.arxiv_2305_07751.bernoulliBoolDist`,
  `Papers.arxiv_2305_07751.pushedDist`,
  `Papers.arxiv_2305_07751.isProbDist_pushedDist`,
  `Papers.arxiv_2305_07751.ldpSampleMeasure`,
  `Papers.arxiv_2305_07751.privateShannon_unlogged_counterexample`: information-theoretic lower
  bound via Pinsker's inequality showing that no $\alpha$-LDP estimator can achieve additive error
  $\varepsilon$ with probability $1 - \delta$ using
  $O(c^2 \log(1/\delta) / (\varepsilon^2 \alpha^2))$ samples as $\varepsilon \to 0$.

## Source correspondence

- Repaired Theorem `\ref{thm:privateshannon}` (`arxiv.tex`, Section 5.1 & Appendix A):
  `rademacherL1_concentration`, `privateShannonEntropy_guarantee`.
- Multi-batch mutual information and conditional mutual information estimators: see
  `Papers.arxiv_2305_07751.PrivateMutualInfoEstimator`.

## Formalization Notes

- In `arxiv.tex` (`v1`), Section 5.1, Theorem `\ref{thm:privateshannon}` claims a sample complexity
  of $O(c^2 \log(1/\delta) / (\varepsilon^2 \alpha^2))$ by invoking Cover–Thomas Theorem 17.3.3
  together with $x / \log(1/x) \le 1$. Controlling $\|p - p'\|_1 \log(c / \|p - p'\|_1) \le
  \varepsilon$ requires $\|p - p'\|_1 = O(\varepsilon / \log(c / \varepsilon))$, which introduces
  an additional $(\log(c / \varepsilon))^2$ factor in the sample complexity. See
  `privateShannonEntropy_guarantee` for the repaired bound and
  `privateShannon_unlogged_counterexample` for a formal counterexample to the un-logged rate.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2305_07751

/-! ### 1. Hoeffding $L^1$ concentration and repaired private Shannon entropy theorem -/

section RademacherConcentration

private lemma measurable_of_finite_singleton {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

/-- Single-user observation distribution on `RademacherObs c` induced by source distribution
`p : Fin c → ℝ` and `rademacherChannel c α`. -/
def rademacherObsDist (c : ℕ) (α : ℝ) (p : Fin c → ℝ) (obs : RademacherObs c) : ℝ :=
  ∑ x : Fin c, p x * rademacherChannel c α x obs

/-- Unfolding formula for `rademacherObsDist`. -/
lemma rademacherObsDist_def (c : ℕ) (α : ℝ) (p : Fin c → ℝ) (obs : RademacherObs c) :
    rademacherObsDist c α p obs = ∑ x : Fin c, p x * rademacherChannel c α x obs := rfl

/-- If `p` is a probability distribution on $\mathrm{Fin}\, c$, then `rademacherObsDist c α p` is
a probability distribution on `RademacherObs c`. -/
theorem isProbDist_rademacherObsDist (c : ℕ) (α : ℝ) {p : Fin c → ℝ} (hp : IsProbDist p) :
    IsProbDist (rademacherObsDist c α p) := by
  have hK := rademacherChannel_isDiscreteMarkovKernel c α
  rw [isProbDist_iff]
  refine ⟨fun obs ↦ Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp.nonneg x) (hK.nonneg x obs), ?_⟩
  simp_rw [rademacherObsDist_def]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hK.sum_eq_one, mul_one, hp.sum_eq_one]

/-- Joint product probability measure on $n$ independent user transcripts
$\mathrm{Fin}\, n \to \mathrm{RademacherObs}\, c$ induced by `p` and `rademacherChannel c α`. -/
def rademacherSampleMeasure (c : ℕ) (α : ℝ) {p : Fin c → ℝ} (hp : IsProbDist p) (n : ℕ) :
    Measure (Fin n → RademacherObs c) :=
  sampleMeasure (isProbDist_rademacherObsDist c α hp).toPMF.toMeasure n

/-- Unfolding formula for `rademacherSampleMeasure`. -/
lemma rademacherSampleMeasure_def (c : ℕ) (α : ℝ) {p : Fin c → ℝ} (hp : IsProbDist p) (n : ℕ) :
    rademacherSampleMeasure c α hp n =
      sampleMeasure (isProbDist_rademacherObsDist c α hp).toPMF.toMeasure n := rfl

instance rademacherSampleMeasure_isProbabilityMeasure (c : ℕ) (α : ℝ) {p : Fin c → ℝ}
    (hp : IsProbDist p) (n : ℕ) :
    IsProbabilityMeasure (rademacherSampleMeasure c α hp n) := by
  rw [rademacherSampleMeasure_def]; infer_instance

private def rademacherWeight (c : ℕ) (α : ℝ) (y : Fin c) (obs : RademacherObs c) : ℝ :=
  ((Real.exp α + 1) / (Real.exp α - 1)) * rademacherSign (obs.1 y) * rademacherSign obs.2

private lemma rademacherWeight_mem_Icc (c : ℕ) {α : ℝ} (hα : 0 < α) (y : Fin c)
    (obs : RademacherObs c) :
    rademacherWeight c α y obs ∈
      Set.Icc (-((Real.exp α + 1) / (Real.exp α - 1))) ((Real.exp α + 1) / (Real.exp α - 1)) := by
  have hM : 0 ≤ (Real.exp α + 1) / (Real.exp α - 1) := by
    have h1 : 1 < Real.exp α := Real.one_lt_exp_iff.2 hα; positivity
  dsimp [rademacherWeight]
  cases obs.1 y <;> cases obs.2 <;> simp <;> linarith

private lemma integral_rademacherWeight_eq (c : ℕ) {α : ℝ} (hα : 0 < α) {p : Fin c → ℝ}
    (hp : IsProbDist p) (y : Fin c) :
    ∫ obs, rademacherWeight c α y obs ∂(isProbDist_rademacherObsDist c α hp).toPMF.toMeasure =
      p y := by
  have hden : Real.exp α + 1 ≠ 0 := by positivity
  have hsub : Real.exp α - 1 ≠ 0 := sub_ne_zero.2 (Real.one_lt_exp_iff.2 hα).ne'
  rw [PMF.integral_eq_sum]
  simp_rw [smul_eq_mul, (isProbDist_rademacherObsDist c α hp).toReal_toPMF_apply,
    rademacherObsDist_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ x : Fin c,
      ∑ obs : RademacherObs c, p x * rademacherChannel c α x obs * rademacherWeight c α y obs =
        if x = y then p x else 0 := by
    intro x
    have hpull : (∑ obs : RademacherObs c,
        p x * rademacherChannel c α x obs * rademacherWeight c α y obs) =
        p x * ∑ obs : RademacherObs c,
          rademacherChannel c α x obs * rademacherWeight c α y obs := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun obs _ ↦ by ring
    rw [hpull, Fintype.sum_prod_type]
    have hbit : ∀ s : Fin c → Bool,
        (∑ zHat : Bool, rademacherChannel c α x (s, zHat) * rademacherWeight c α y (s, zHat)) =
          (1 / (2 : ℝ) ^ c) * (rademacherSign (s y) * rademacherSign (s x)) := fun s ↦ by
      rw [Fintype.sum_bool]
      simp only [rademacherChannel_apply, rademacherBitKernel_apply, rademacherWeight]
      cases hsx : s x <;> simp <;> field_simp [hden, hsub] <;> ring
    simp_rw [hbit, ← Finset.mul_sum]
    by_cases hxy : x = y
    · subst hxy
      have hsq : ∑ s : Fin c → Bool, rademacherSign (s x) * rademacherSign (s x) = (2 : ℝ) ^ c := by
        have hterm : ∀ s : Fin c → Bool,
            rademacherSign (s x) * rademacherSign (s x) = (1 : ℝ) := fun s ↦ by
          rw [← sq, rademacherSign_sq]
        simp [hterm]
      rw [hsq, one_div_mul_cancel (by positivity), mul_one]; simp
    · set τ : (Fin c → Bool) → (Fin c → Bool) := fun s ↦ Function.update s x (! s x)
      have hτ : Function.Involutive τ := fun s ↦ by
        ext z; rcases eq_or_ne z x with rfl | hzx <;> simp [τ, *]
      have hsum_neg : (∑ s : Fin c → Bool, rademacherSign (s y) * rademacherSign (s x)) =
          -(∑ s : Fin c → Bool, rademacherSign (s y) * rademacherSign (s x)) := by
        conv_lhs => rw [← Equiv.sum_comp hτ.toPerm
          (fun s : Fin c → Bool ↦ rademacherSign (s y) * rademacherSign (s x))]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp [τ, Function.update_of_ne (Ne.symm hxy), Function.update_self]
      have hsum0 : ∑ s : Fin c → Bool, rademacherSign (s y) * rademacherSign (s x) = 0 := by
        linarith
      rw [hsum0, mul_zero, mul_zero]; simp [hxy]
  calc (∑ x : Fin c, ∑ obs : RademacherObs c,
        p x * rademacherChannel c α x obs * rademacherWeight c α y obs)
      = ∑ x : Fin c, if x = y then p x else 0 := Finset.sum_congr rfl fun x _ ↦ hinner x
    _ = p y := by simp

private lemma rademacherCoord_tail_le (c : ℕ) {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n)
    {p : Fin c → ℝ} (hp : IsProbDist p) (y : Fin c) {u : ℝ} (hu : 0 ≤ u) :
    (rademacherSampleMeasure c α hp n).real
        {ω | u ≤ |rademacherRawEst c α n ω y - p y|} ≤
      2 * Real.exp (-(n : ℝ) * u ^ 2 /
        (2 * ((Real.exp α + 1) / (Real.exp α - 1)) ^ 2)) := by
  set M : ℝ := (Real.exp α + 1) / (Real.exp α - 1)
  have h1 : 1 < Real.exp α := Real.one_lt_exp_iff.2 hα
  have hM_pos : 0 < M := by positivity
  set ν := (isProbDist_rademacherObsDist c α hp).toPMF.toMeasure
  set c₀ : ℝ≥0 := (‖M - (-M)‖₊ / 2) ^ 2
  have hc₀_coe : ((c₀ : ℝ≥0) : ℝ) = M ^ 2 := by
    dsimp [c₀]; rw [abs_of_nonneg (by linarith)]; ring
  have hSubG_base : HasSubgaussianMGF (fun obs ↦ rademacherWeight c α y obs - p y) c₀ ν := by
    have h1 := hasSubgaussianMGF_of_mem_Icc (measurable_of_finite_singleton _).aemeasurable
      (ae_of_all ν (rademacherWeight_mem_Icc c hα y))
    rwa [integral_rademacherWeight_eq c hα hp y] at h1
  have hSubG_i : ∀ i : Fin n,
      HasSubgaussianMGF (fun ω : Fin n → RademacherObs c ↦ rademacherWeight c α y (ω i) - p y)
        c₀ (rademacherSampleMeasure c α hp n) := fun i ↦ by
    rw [rademacherSampleMeasure_def, sampleMeasure_def]
    exact HasSubgaussianMGF.of_map (measurable_pi_apply i).aemeasurable
      (X := fun obs ↦ rademacherWeight c α y obs - p y)
      ((measurePreserving_eval (fun _ : Fin n ↦ ν) i).map_eq ▸ hSubG_base)
  have hIndep : iIndepFun
      (fun i (ω : Fin n → RademacherObs c) ↦ rademacherWeight c α y (ω i) - p y)
      (rademacherSampleMeasure c α hp n) := by
    rw [rademacherSampleMeasure_def, sampleMeasure_def]
    exact iIndepFun_pi (X := fun (_ : Fin n) obs ↦ rademacherWeight c α y obs - p y)
      fun _ ↦ (measurable_of_finite_singleton _).aemeasurable
  have hIndep_neg : iIndepFun
      (fun i (ω : Fin n → RademacherObs c) ↦ -(rademacherWeight c α y (ω i) - p y))
      (rademacherSampleMeasure c α hp n) := by
    rw [rademacherSampleMeasure_def, sampleMeasure_def]
    exact iIndepFun_pi (X := fun (_ : Fin n) obs ↦ -(rademacherWeight c α y obs - p y))
      fun _ ↦ (measurable_of_finite_singleton _).aemeasurable
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hnu : 0 ≤ (n : ℝ) * u := mul_nonneg hn_pos.le hu
  have htail_pos := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hIndep
    (s := Finset.univ) (fun i _ ↦ hSubG_i i) hnu
  have htail_neg := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hIndep_neg
    (s := Finset.univ) (fun i _ ↦ (hSubG_i i).neg) hnu
  push_cast at htail_pos htail_neg
  have hdiff_eq : ∀ ω : Fin n → RademacherObs c,
      (n : ℝ) * (rademacherRawEst c α n ω y - p y) =
        ∑ i : Fin n, (rademacherWeight c α y (ω i) - p y) := fun ω ↦ by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      rademacherRawEst_def]
    simp only [rademacherWeight, mul_assoc]
    rw [← Finset.mul_sum]
    field_simp [hn_pos.ne']
  have hset_eq : {ω : Fin n → RademacherObs c | u ≤ |rademacherRawEst c α n ω y - p y|} =
      {ω | (n : ℝ) * u ≤ ∑ i : Fin n, (rademacherWeight c α y (ω i) - p y)} ∪
      {ω | (n : ℝ) * u ≤ ∑ i : Fin n, -(rademacherWeight c α y (ω i) - p y)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.sum_neg_distrib, ← hdiff_eq ω]
    have hid_abs : (u ≤ |rademacherRawEst c α n ω y - p y|) ↔
        ((n : ℝ) * u ≤ |(n : ℝ) * (rademacherRawEst c α n ω y - p y)|) := by
      rw [abs_mul, abs_of_pos hn_pos, mul_le_mul_iff_right₀ hn_pos]
    rw [hid_abs, le_abs]
  have hexp_eq : -((n : ℝ) * u) ^ 2 / (2 * ∑ _ : Fin n, (c₀ : ℝ)) =
      -(n : ℝ) * u ^ 2 / (2 * M ^ 2) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc₀_coe]
    field_simp [hn_pos.ne']
  rw [hset_eq]
  have hunion := measureReal_union_le
    {ω : Fin n → RademacherObs c |
      (n : ℝ) * u ≤ ∑ i : Fin n, (rademacherWeight c α y (ω i) - p y)}
    {ω : Fin n → RademacherObs c |
      (n : ℝ) * u ≤ ∑ i : Fin n, -(rademacherWeight c α y (ω i) - p y)}
    (μ := rademacherSampleMeasure c α hp n)
  rw [hexp_eq] at htail_pos htail_neg
  linarith

/-- **Hoeffding $L^1$ concentration** for the simplex-projected 1-bit $\alpha$-LDP empirical
distribution estimator: for $c \ge 1$, $\alpha \in (0, 1)$, $\eta > 0$, $\delta \in (0, 1)$, and
$n \ge 8 (e + 1)^2 c^2 \log(2c / \delta) / (\alpha^2 \eta^2)$,
$\Pr[\|\hat{p} - p\|_1 \ge \eta] \le \delta$. -/
theorem rademacherL1_concentration {c : ℕ} (hc : 1 ≤ c) {α η δ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hη : 0 < η) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {p : Fin c → ℝ} (hp : IsProbDist p) {n : ℕ}
    (hn : 8 * (Real.exp 1 + 1) ^ 2 * (c : ℝ) ^ 2 * Real.log (2 * c / δ) / (α ^ 2 * η ^ 2) ≤ n) :
    (rademacherSampleMeasure c α hp n).real
        {ω | η ≤ ∑ y : Fin c, |rademacherDistEst c α n ω y - p y|} ≤ δ := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hlog_pos : 0 < Real.log (2 * (c : ℝ) / δ) :=
    Real.log_pos (by rw [one_lt_div hδ₀]; linarith)
  have hn_pos : 0 < n := Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) hn)
  set μ := rademacherSampleMeasure c α hp n
  set u : ℝ := η / (2 * (c : ℝ))
  have hu_pos : 0 < u := by positivity
  have hsub : {ω : Fin n → RademacherObs c |
        η ≤ ∑ y : Fin c, |rademacherDistEst c α n ω y - p y|} ⊆
      ⋃ y : Fin c, {ω | u ≤ |rademacherRawEst c α n ω y - p y|} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have hsum_lt : ∑ y : Fin c, |rademacherRawEst c α n ω y - p y| < ∑ _ : Fin c, u :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hc⟩, Finset.mem_univ _⟩ fun y _ ↦ hnot y
    have hsum_u : ∑ _ : Fin c, u = η / 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [u]; field_simp [hc_pos.ne']
    have hproj := l1_clampSimplexProj_sub_le hc (rademacherRawEst c α n ω) hp
    change ∑ y : Fin c, |rademacherDistEst c α n ω y - p y| ≤
      2 * ∑ y : Fin c, |rademacherRawEst c α n ω y - p y| at hproj
    change η ≤ ∑ y : Fin c, |rademacherDistEst c α n ω y - p y| at hω
    linarith
  have hmono := measureReal_mono hsub (μ := μ)
  have hunion := measureReal_iUnion_fintype_le
    (fun y : Fin c ↦ {ω : Fin n → RademacherObs c | u ≤ |rademacherRawEst c α n ω y - p y|})
    (μ := μ)
  set M : ℝ := (Real.exp α + 1) / (Real.exp α - 1)
  have hexp_alpha_sub : α ≤ Real.exp α - 1 := by linarith [Real.add_one_le_exp α]
  have hexp_alpha_add : Real.exp α + 1 ≤ Real.exp 1 + 1 := by
    linarith [Real.exp_le_exp.2 hα₁.le]
  have hM_le : M ≤ (Real.exp 1 + 1) / α :=
    div_le_div₀ (by positivity) hexp_alpha_add hα₀ hexp_alpha_sub
  have hM_pos : 0 < M := by have h1 : 1 < Real.exp α := Real.one_lt_exp_iff.2 hα₀; positivity
  have hM_sq : M ^ 2 ≤ ((Real.exp 1 + 1) / α) ^ 2 := sq_le_sq' (by linarith) hM_le
  have hexp_le : Real.exp (-(n : ℝ) * u ^ 2 / (2 * M ^ 2)) ≤ δ / (2 * (c : ℝ)) := by
    have hlog_eq : Real.exp (-Real.log (2 * (c : ℝ) / δ)) = δ / (2 * (c : ℝ)) := by
      rw [Real.exp_neg, Real.exp_log (div_pos (by positivity) hδ₀), inv_div]
    rw [← hlog_eq, Real.exp_le_exp]
    have h1 : Real.log (2 * (c : ℝ) / δ) ≤
        (n : ℝ) * α ^ 2 * η ^ 2 / (8 * (Real.exp 1 + 1) ^ 2 * (c : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; rw [div_le_iff₀ (by positivity)] at hn; nlinarith
    have h2 : (n : ℝ) * α ^ 2 * η ^ 2 / (8 * (Real.exp 1 + 1) ^ 2 * (c : ℝ) ^ 2) ≤
        (n : ℝ) * u ^ 2 / (2 * M ^ 2) := by
      have hid : (n : ℝ) * α ^ 2 * η ^ 2 / (8 * (Real.exp 1 + 1) ^ 2 * (c : ℝ) ^ 2) =
          (n : ℝ) * u ^ 2 / (2 * ((Real.exp 1 + 1) / α) ^ 2) := by
        dsimp [u]; field_simp [hc_pos.ne', hα₀.ne']; ring
      rw [hid]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hneg : -(n : ℝ) * u ^ 2 / (2 * M ^ 2) = -((n : ℝ) * u ^ 2 / (2 * M ^ 2)) := by ring
    linarith
  have hcoord_le : ∀ y : Fin c,
      μ.real {ω | u ≤ |rademacherRawEst c α n ω y - p y|} ≤ δ / (c : ℝ) := fun y ↦ by
    have ht := rademacherCoord_tail_le c hα₀ hn_pos hp y hu_pos.le
    have h2 := mul_le_mul_of_nonneg_left hexp_le (by norm_num : (0 : ℝ) ≤ 2)
    have hring : 2 * (δ / (2 * (c : ℝ))) = δ / (c : ℝ) := by field_simp [hc_pos.ne']
    linarith
  have hsum_le : ∑ y : Fin c, μ.real {ω | u ≤ |rademacherRawEst c α n ω y - p y|} ≤ δ := by
    calc ∑ y : Fin c, μ.real {ω | u ≤ |rademacherRawEst c α n ω y - p y|}
        ≤ ∑ _ : Fin c, (δ / (c : ℝ)) := Finset.sum_le_sum fun y _ ↦ hcoord_le y
      _ = δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hc_pos.ne']
  exact hmono.trans (hunion.trans hsum_le)

/-- Sample complexity of the 1-bit $\alpha$-LDP Shannon entropy estimator on an alphabet of size
$c$ for additive accuracy $\varepsilon$ and failure probability $\delta$. -/
def privateEntropySampleCount (c : ℕ) (α ε δ : ℝ) : ℕ :=
  Nat.ceil (32 * (Real.exp 1 + 1) ^ 2 * (c : ℝ) ^ 2 *
    (Real.log (2 * (c : ℝ) / ε)) ^ 2 * Real.log (2 * (c : ℝ) / δ) / (α ^ 2 * ε ^ 2))

/-- Unfolding formula for `privateEntropySampleCount`. -/
lemma privateEntropySampleCount_def (c : ℕ) (α ε δ : ℝ) :
    privateEntropySampleCount c α ε δ =
      Nat.ceil (32 * (Real.exp 1 + 1) ^ 2 * (c : ℝ) ^ 2 *
        (Real.log (2 * (c : ℝ) / ε)) ^ 2 * Real.log (2 * (c : ℝ) / δ) / (α ^ 2 * ε ^ 2)) := rfl

/-- Sample-size monotone version of `privateShannonEntropy_guarantee`: any $n$ at least
`privateEntropySampleCount c α ε δ` achieves the $(\alpha, \varepsilon, \delta)$-guarantee. -/
theorem privateShannonEntropy_guarantee_of_le {c : ℕ} (hc : 2 ≤ c) {α ε δ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {p : Fin c → ℝ} (hp : IsProbDist p)
    {n : ℕ} (hn : privateEntropySampleCount c α ε δ ≤ n) :
    1 - δ ≤ (rademacherSampleMeasure c α hp n).real
      {ω | |rademacherEntropyEst c α n ω - finiteShannonEntropy p| ≤ ε} := by
  set μ := rademacherSampleMeasure c α hp n
  set η₀ : ℝ := ε / (2 * Real.log (2 * (c : ℝ) / ε))
  obtain ⟨hη₀_pos, hη₀_le, hη₀_mul⟩ := errorThreshold_props hc hε₀ hε₁
  have hn_ge : 8 * (Real.exp 1 + 1) ^ 2 * (c : ℝ) ^ 2 *
      Real.log (2 * (c : ℝ) / δ) / (α ^ 2 * η₀ ^ 2) ≤ (n : ℝ) := by
    have hid : 8 * (Real.exp 1 + 1) ^ 2 * (c : ℝ) ^ 2 *
        Real.log (2 * (c : ℝ) / δ) / (α ^ 2 * η₀ ^ 2) =
        32 * (Real.exp 1 + 1) ^ 2 * (c : ℝ) ^ 2 *
          (Real.log (2 * (c : ℝ) / ε)) ^ 2 * Real.log (2 * (c : ℝ) / δ) / (α ^ 2 * ε ^ 2) := by
      have hlog_ne : Real.log (2 * (c : ℝ) / ε) ≠ 0 := by
        have hc2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
        exact (Real.log_pos (by rw [one_lt_div hε₀]; linarith)).ne'
      dsimp [η₀]; field_simp [hα₀.ne', hε₀.ne', hlog_ne]; ring
    rw [hid]
    exact (Nat.le_ceil _).trans (Nat.cast_le.2 hn)
  have hl1 := rademacherL1_concentration (by omega : 1 ≤ c) hα₀ hα₁ hη₀_pos hδ₀ hδ₁ hp hn_ge
  have hsub : {ω : Fin n → RademacherObs c |
        ε < |rademacherEntropyEst c α n ω - finiteShannonEntropy p|} ⊆
      {ω | η₀ ≤ ∑ y : Fin c, |rademacherDistEst c α n ω y - p y|} := by
    intro ω hω
    by_contra hlt
    simp only [Set.mem_ofPred_eq, not_le] at hlt
    have hl1_nn : 0 ≤ ∑ y : Fin c, |rademacherDistEst c α n ω y - p y| :=
      Finset.sum_nonneg fun y _ ↦ abs_nonneg _
    have hct := abs_finiteShannonEntropy_sub_le_of_nonneg
      (isProbDist_rademacherDistEst (by omega : 1 ≤ c) α n ω) hp (hlt.le.trans hη₀_le)
    have hmono := mul_log_div_mono hc hl1_nn hlt.le hη₀_le
    dsimp only [η₀] at hmono
    change |rademacherEntropyEst c α n ω - finiteShannonEntropy p| ≤
      (∑ y : Fin c, |rademacherDistEst c α n ω y - p y|) *
        Real.log ((c : ℝ) / ∑ y : Fin c, |rademacherDistEst c α n ω y - p y|) at hct
    change ε < |rademacherEntropyEst c α n ω - finiteShannonEntropy p| at hω
    linarith
  have hbad : μ.real {ω | ε < |rademacherEntropyEst c α n ω - finiteShannonEntropy p|} ≤ δ :=
    (measureReal_mono hsub).trans hl1
  have hcompl : {ω : Fin n → RademacherObs c |
        |rademacherEntropyEst c α n ω - finiteShannonEntropy p| ≤ ε} =
      {ω : Fin n → RademacherObs c |
        ε < |rademacherEntropyEst c α n ω - finiteShannonEntropy p|}ᶜ := by
    ext ω; simp [not_lt]
  rw [hcompl, measureReal_compl (Set.toFinite _).measurableSet, probReal_univ]
  linarith

/-- **Repaired Theorem `\ref{thm:privateshannon}` (Private Marginal Shannon Entropy Estimation)**:
for alphabet size $c \ge 2$, privacy parameter $\alpha \in (0, 1)$, target error
$\varepsilon \in (0, 1/2]$, and failure probability $\delta \in (0, 1)$, using
$n = \lceil 32 (e + 1)^2 c^2 (\log(2c / \varepsilon))^2 \log(2c / \delta) /
(\alpha^2 \varepsilon^2) \rceil$ samples, the 1-bit $\alpha$-LDP estimator `rademacherEntropyEst`
satisfies $\Pr[|\hat{H} - H(p)| \le \varepsilon] \ge 1 - \delta$. -/
theorem privateShannonEntropy_guarantee {c : ℕ} (hc : 2 ≤ c) {α ε δ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {p : Fin c → ℝ} (hp : IsProbDist p) :
    1 - δ ≤ (rademacherSampleMeasure c α hp (privateEntropySampleCount c α ε δ)).real
      {ω | |rademacherEntropyEst c α (privateEntropySampleCount c α ε δ) ω -
        finiteShannonEntropy p| ≤ ε} :=
  privateShannonEntropy_guarantee_of_le hc hα₀ hα₁ hε₀ hε₁ hδ₀ hδ₁ hp le_rfl

end RademacherConcentration

/-! ### 2. Information-theoretic counterexample to the un-logged rate -/

section UnloggedRateCounterexample

/-- Binary distribution on `Bool` assigning probability $\eta$ to `true` and $1 - \eta$ to
`false`. -/
def bernoulliBoolDist (η : ℝ) : Bool → ℝ := fun b ↦ if b then η else 1 - η

lemma isProbDist_bernoulliBoolDist {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    IsProbDist (bernoulliBoolDist η) := by
  refine isProbDist_iff.2 ⟨fun b ↦ by cases b <;> simp [bernoulliBoolDist] <;> linarith, ?_⟩
  rw [Fintype.sum_bool]
  simp [bernoulliBoolDist]

private lemma finiteShannonEntropy_bernoulli_zero :
    finiteShannonEntropy (bernoulliBoolDist 0) = 0 := by
  rw [finiteShannonEntropy_eq_sum_negMulLog, Fintype.sum_bool]
  simp [bernoulliBoolDist]

private lemma negMulLog_le_finiteShannonEntropy_bernoulli {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    Real.negMulLog η ≤ finiteShannonEntropy (bernoulliBoolDist η) := by
  rw [finiteShannonEntropy_eq_sum_negMulLog, Fintype.sum_bool]
  simp only [bernoulliBoolDist, ↓reduceIte, Bool.false_eq_true]
  have h1 : 0 ≤ Real.negMulLog (1 - η) := Real.negMulLog_nonneg (by linarith) (by linarith)
  linarith

/-- Single-user output distribution on $Y$ induced by source distribution $p : X \to \mathbb{R}$
passed through discrete Markov kernel $Q : X \to Y \to \mathbb{R}$. -/
def pushedDist {X Y : Type*} [Fintype X] (Q : X → Y → ℝ) (p : X → ℝ) (y : Y) : ℝ :=
  ∑ x : X, p x * Q x y

/-- `pushedDist Q p` is a probability distribution whenever `p` is a probability distribution
and `Q` is a discrete Markov kernel. -/
theorem isProbDist_pushedDist {X Y : Type*} [Fintype X] [Fintype Y]
    (Q : X → Y → ℝ) (hQ : IsDiscreteMarkovKernel Q) {p : X → ℝ} (hp : IsProbDist p) :
    IsProbDist (pushedDist Q p) := by
  refine isProbDist_iff.2 ⟨fun y ↦ Finset.sum_nonneg fun x _ ↦
    mul_nonneg (hp.nonneg x) (hQ.nonneg x y), ?_⟩
  simp_rw [pushedDist]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hQ.sum_eq_one, mul_one, hp.sum_eq_one]

/-- $n$-user i.i.d. transcript measure on $\mathrm{Fin}\, n \to Y$ induced by passing source
distribution `p` through local randomizer `Q`. -/
def ldpSampleMeasure {X Y : Type*} [Fintype X] [Fintype Y] [MeasurableSpace Y]
    (Q : X → Y → ℝ) (hQ : IsDiscreteMarkovKernel Q)
    {p : X → ℝ} (hp : IsProbDist p) (n : ℕ) : Measure (Fin n → Y) :=
  sampleMeasure (isProbDist_pushedDist Q hQ hp).toPMF.toMeasure n

instance ldpSampleMeasure_isProbabilityMeasure {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace Y] (Q : X → Y → ℝ)
    (hQ : IsDiscreteMarkovKernel Q) {p : X → ℝ} (hp : IsProbDist p) (n : ℕ) :
    IsProbabilityMeasure (ldpSampleMeasure Q hQ hp n) := by
  rw [ldpSampleMeasure]; infer_instance

private lemma klDiv_map_measurableEquiv {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ ν : Measure A) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : A ≃ᵐ B) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rw [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable] at h
  simpa using h

private lemma klDiv_sampleMeasure_eq_mul {Y : Type*} [MeasurableSpace Y]
    (μ₁ μ₀ : Measure Y)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₀] (n : ℕ) :
    klDiv (sampleMeasure μ₁ n) (sampleMeasure μ₀ n) = (n : ℝ≥0∞) * klDiv μ₁ μ₀ := by
  induction n with
  | zero =>
    have heq : sampleMeasure μ₁ 0 = sampleMeasure μ₀ 0 := by
      ext s hs
      by_cases hne : s.Nonempty
      · obtain ⟨x, hx⟩ := hne
        have hs_univ : s = Set.univ := by ext y; simp [Subsingleton.elim y x, hx]
        rw [hs_univ, measure_univ, measure_univ]
      · rw [Set.not_nonempty_iff_eq_empty.1 hne, measure_empty, measure_empty]
    rw [heq, klDiv_self, Nat.cast_zero, zero_mul]
  | succ m ih =>
    let e : (Fin (m + 1) → Y) ≃ᵐ Y × (Fin m → Y) :=
      MeasurableEquiv.piFinSuccAbove (fun _ ↦ Y) 0
    have hmap₁ : (sampleMeasure μ₁ (m + 1)).map e = μ₁.prod (sampleMeasure μ₁ m) := by
      rw [sampleMeasure_def, sampleMeasure_def]
      exact (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ₁) 0).map_eq
    have hmap₀ : (sampleMeasure μ₀ (m + 1)).map e = μ₀.prod (sampleMeasure μ₀ m) := by
      rw [sampleMeasure_def, sampleMeasure_def]
      exact (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ₀) 0).map_eq
    rw [← klDiv_map_measurableEquiv (sampleMeasure μ₁ (m + 1)) (sampleMeasure μ₀ (m + 1)) e,
      hmap₁, hmap₀, TauCeti.klDiv_prod_prod, ih, Nat.cast_succ, add_mul, one_mul, add_comm]

private lemma klFun_le_sq_sub_one {r : ℝ} (hr : 0 ≤ r) : klFun r ≤ (r - 1) ^ 2 := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [klFun]
  · rw [klFun]; nlinarith [Real.log_le_sub_one_of_pos hr_pos]

private lemma klDiv_pushedDist_bernoulli_le {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {α : ℝ} (hα : 0 ≤ α) (Q : Bool → Y → ℝ)
    (hK : IsDiscreteMarkovKernel Q) (hDP : IsPureDP (fun _ _ : Bool ↦ True) Q α)
    {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    klDiv
      (isProbDist_pushedDist Q hK (isProbDist_bernoulliBoolDist hη₀ hη₁)).toPMF.toMeasure
      (isProbDist_pushedDist Q hK (isProbDist_bernoulliBoolDist le_rfl zero_le_one)).toPMF.toMeasure
      ≤ ENNReal.ofReal (η ^ 2 * (Real.exp α - 1) ^ 2) := by
  set hp₁ := isProbDist_bernoulliBoolDist hη₀ hη₁
  set hp₀ := isProbDist_bernoulliBoolDist (le_rfl : (0 : ℝ) ≤ 0) zero_le_one
  set μ₁ := (isProbDist_pushedDist Q hK hp₁).toPMF.toMeasure
  set μ₀ := (isProbDist_pushedDist Q hK hp₀).toPMF.toMeasure
  have hμ₀_real : ∀ y : Y, μ₀.real {y} = Q false y := fun y ↦ by
    rw [(isProbDist_pushedDist Q hK hp₀).measureReal_toMeasure_toPMF_singleton y,
      pushedDist, Fintype.sum_bool]
    simp [bernoulliBoolDist]
  have hμ₁_real : ∀ y : Y, μ₁.real {y} = (1 - η) * Q false y + η * Q true y := fun y ↦ by
    rw [(isProbDist_pushedDist Q hK hp₁).measureReal_toMeasure_toPMF_singleton y,
      pushedDist, Fintype.sum_bool]
    simp [bernoulliBoolDist]
    ring
  have hzero : ∀ y : Y, μ₀ {y} = 0 → μ₁ {y} = 0 := fun y hy ↦ by
    have hy0 : Q false y = 0 := by
      have h := (measureReal_eq_zero_iff (measure_ne_top μ₀ {y})).2 hy
      rwa [hμ₀_real] at h
    have htrue_le := hDP.pointwise (x := true) (x' := false) trivial y
    have htrue0 : Q true y = 0 :=
      le_antisymm (by rw [hy0, mul_zero] at htrue_le; exact htrue_le) (hK.nonneg true y)
    have h1_real : μ₁.real {y} = 0 := by rw [hμ₁_real, hy0, htrue0]; ring
    exact (measureReal_eq_zero_iff (measure_ne_top μ₁ {y})).1 h1_real
  have hac : μ₁ ≪ μ₀ := by
    intro s hs
    rw [← Set.biUnion_of_singleton s, measure_biUnion_null_iff s.toFinite.countable]
    intro y hy
    exact hzero y (measure_mono_null (Set.singleton_subset_iff.2 hy) hs)
  rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac hac, lintegral_fintype]
  have hterm : ∀ y : Y,
      ENNReal.ofReal (klFun ((μ₁.rnDeriv μ₀ y).toReal)) * μ₀ {y} ≤
        ENNReal.ofReal (η ^ 2 * (Real.exp α - 1) ^ 2 * μ₀.real {y}) := by
    intro y
    by_cases hy0 : μ₀ {y} = 0
    · rw [hy0, mul_zero]; exact bot_le
    · have hμ₀_pos : 0 < μ₀.real {y} := ENNReal.toReal_pos hy0 (measure_ne_top μ₀ {y})
      rw [Measure.rnDeriv_eq_measure_singleton_div hy0 (measure_ne_top μ₀ {y}), ENNReal.toReal_div]
      change ENNReal.ofReal (klFun (μ₁.real {y} / μ₀.real {y})) * μ₀ {y} ≤ _
      have hof : μ₀ {y} = ENNReal.ofReal (μ₀.real {y}) :=
        (ENNReal.ofReal_toReal (measure_ne_top μ₀ {y})).symm
      have hkl_nn : 0 ≤ klFun (μ₁.real {y} / μ₀.real {y}) :=
        klFun_nonneg (div_nonneg ENNReal.toReal_nonneg hμ₀_pos.le)
      rw [hof, ← ENNReal.ofReal_mul hkl_nn]
      apply ENNReal.ofReal_le_ofReal
      have hkl : klFun (μ₁.real {y} / μ₀.real {y}) ≤
          (μ₁.real {y} / μ₀.real {y} - 1) ^ 2 :=
        klFun_le_sq_sub_one (div_nonneg ENNReal.toReal_nonneg hμ₀_pos.le)
      have hmul_le : klFun (μ₁.real {y} / μ₀.real {y}) * μ₀.real {y} ≤
          (μ₁.real {y} - μ₀.real {y}) ^ 2 / μ₀.real {y} := by
        have hm := mul_le_mul_of_nonneg_right hkl hμ₀_pos.le
        have hid : (μ₁.real {y} / μ₀.real {y} - 1) ^ 2 * μ₀.real {y} =
            (μ₁.real {y} - μ₀.real {y}) ^ 2 / μ₀.real {y} := by field_simp [hμ₀_pos.ne']
        linarith
      have hdiff_eq : μ₁.real {y} - μ₀.real {y} = η * (Q true y - Q false y) := by
        rw [hμ₁_real, hμ₀_real]; ring
      have hup : Q true y - Q false y ≤ (Real.exp α - 1) * Q false y := by
        linarith [hDP.pointwise (x := true) (x' := false) trivial y]
      have hlow : -((Real.exp α - 1) * Q false y) ≤ Q true y - Q false y := by
        have h1 := hDP.pointwise (x := false) (x' := true) trivial y
        have hexp_ge1 : 1 ≤ Real.exp α := Real.one_le_exp hα
        have hq0_nn : 0 ≤ Q false y := hK.nonneg false y
        nlinarith
      have habs_q : |Q true y - Q false y| ≤ (Real.exp α - 1) * Q false y := abs_le.2 ⟨hlow, hup⟩
      have hsq_q : (Q true y - Q false y) ^ 2 ≤ ((Real.exp α - 1) * Q false y) ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (Q true y - Q false y)]) habs_q
      have hsq_diff : (μ₁.real {y} - μ₀.real {y}) ^ 2 ≤
          η ^ 2 * (Real.exp α - 1) ^ 2 * (μ₀.real {y}) ^ 2 := by
        rw [hdiff_eq, mul_pow, hμ₀_real]
        nlinarith [sq_nonneg η]
      have hdiv_le : (μ₁.real {y} - μ₀.real {y}) ^ 2 / μ₀.real {y} ≤
          η ^ 2 * (Real.exp α - 1) ^ 2 * μ₀.real {y} := by
        rw [div_le_iff₀ hμ₀_pos]; linarith
      exact hmul_le.trans hdiv_le
  refine (Finset.sum_le_sum fun y _ ↦ hterm y).trans ?_
  have hof_sum : (∑ y : Y, ENNReal.ofReal (η ^ 2 * (Real.exp α - 1) ^ 2 * μ₀.real {y})) =
      ENNReal.ofReal (∑ y : Y, η ^ 2 * (Real.exp α - 1) ^ 2 * μ₀.real {y}) :=
    (ENNReal.ofReal_sum_of_nonneg fun y _ ↦ by positivity).symm
  rw [hof_sum]
  apply ENNReal.ofReal_le_ofReal
  rw [← Finset.mul_sum]
  have hsum1 : ∑ y : Y, μ₀.real {y} = 1 := by simp_rw [hμ₀_real]; exact hK.sum_eq_one false
  rw [hsum1, mul_one]

private def finTwoEquivBool : Fin 2 ≃ Bool where
  toFun i := decide (i.1 = 1)
  invFun b := if b then 1 else 0
  left_inv i := by fin_cases i <;> rfl
  right_inv b := by cases b <;> rfl

/-- **Counterexample to the un-logged rate** claimed in Theorem `\ref{thm:privateshannon}`:
for any claimed universal constant $C > 0$, there exists an error threshold
$\varepsilon \in (0, 1/2]$ such that for every finite output alphabet $Y$, every $(1/2)$-LDP local
randomizer $Q : \mathrm{Fin}\, 2 \to \mathrm{PMF}\, Y$, every sample budget
$n \le C \cdot \frac{c^2 \log(1/\delta)}{\varepsilon^2 \alpha^2}$
(with $c = 2$, $\alpha = 1/2$, $\delta = 1/4$), and every estimator
$\hat{H} : (\mathrm{Fin}\, n \to Y) \to \mathbb{R}$, there exists a binary distribution $p$ on
$\mathrm{Fin}\, 2$ on which $\Pr[|\hat{H} - H(p)| \le \varepsilon] < 1 - \delta$. -/
theorem privateShannon_unlogged_counterexample :
    ∀ C : ℝ, 0 < C →
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
        ∀ (Y : Type) [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
          (Q : Fin 2 → Y → ℝ) (hK : IsDiscreteMarkovKernel Q)
          (_ : IsPureDP (fun _ _ : Fin 2 ↦ True) Q (1 / 2))
          (n : ℕ)
          (_ : (n : ℝ) ≤ C * ((2 : ℝ) ^ 2 * Real.log (1 / (1 / 4 : ℝ)) /
            (ε ^ 2 * (1 / 2 : ℝ) ^ 2)))
          (est : (Fin n → Y) → ℝ),
          ∃ (p : Fin 2 → ℝ) (hp : IsProbDist p),
            (ldpSampleMeasure Q hK hp n).real
              {ω | |est ω - finiteShannonEntropy p| ≤ ε} < 1 - (1 / 4 : ℝ) := by
  intro C hC
  set K : ℝ := max 4 (45 * (C + 1))
  have hK4 : 4 ≤ K := le_max_left _ _
  have hKC : 45 * (C + 1) ≤ K := le_max_right _ _
  set η : ℝ := Real.exp (-K)
  have hη_pos : 0 < η := Real.exp_pos (-K)
  have hη_lt_one : η < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set ε : ℝ := K * η / 3
  have hε_pos : 0 < ε := by positivity
  have hKη_le_one : K * η ≤ 1 := by
    have hid : K * η = K / Real.exp K := by dsimp [η]; rw [Real.exp_neg, div_eq_mul_inv]
    rw [hid, div_le_one (Real.exp_pos K)]
    linarith [Real.add_one_le_exp K]
  refine ⟨ε, hε_pos, by dsimp [ε]; linarith, fun Y _ _ _ Q hK hDP n hn est ↦ ?_⟩
  let Q' : Bool → Y → ℝ := fun b y ↦ Q (finTwoEquivBool.symm b) y
  have hK' : IsDiscreteMarkovKernel Q' :=
    isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one.2
      ⟨fun b y ↦ hK.nonneg _ y, fun b ↦ hK.sum_eq_one _⟩
  have hDP' : IsPureDP (fun _ _ : Bool ↦ True) Q' (1 / 2) := by
    rw [isPureDP_iff_pointwise]
    intro b b' _ y
    exact hDP.pointwise (x := finTwoEquivBool.symm b) (x' := finTwoEquivBool.symm b') trivial y
  set p₀ : Fin 2 → ℝ := bernoulliBoolDist 0 ∘ finTwoEquivBool
  set p₁ : Fin 2 → ℝ := bernoulliBoolDist η ∘ finTwoEquivBool
  have hp₀ : IsProbDist p₀ := isProbDist_iff.2 ⟨
    fun i ↦ (isProbDist_bernoulliBoolDist le_rfl zero_le_one).nonneg _, by
      change (∑ i : Fin 2, bernoulliBoolDist 0 (finTwoEquivBool i)) = 1
      rw [Equiv.sum_comp finTwoEquivBool]
      exact (isProbDist_bernoulliBoolDist le_rfl zero_le_one).sum_eq_one⟩
  have hp₁ : IsProbDist p₁ := isProbDist_iff.2 ⟨
    fun i ↦ (isProbDist_bernoulliBoolDist hη_pos.le hη_lt_one.le).nonneg _, by
      change (∑ i : Fin 2, bernoulliBoolDist η (finTwoEquivBool i)) = 1
      rw [Equiv.sum_comp finTwoEquivBool]
      exact (isProbDist_bernoulliBoolDist hη_pos.le hη_lt_one.le).sum_eq_one⟩
  by_contra hnot
  push Not at hnot
  have h0_ge := hnot p₀ hp₀
  have h1_ge := hnot p₁ hp₁
  have hH₀ : finiteShannonEntropy p₀ = 0 := by
    dsimp [p₀]; rw [finiteShannonEntropy_comp_equiv, finiteShannonEntropy_bernoulli_zero]
  have hH₁ : 3 * ε ≤ finiteShannonEntropy p₁ := by
    dsimp [p₁]; rw [finiteShannonEntropy_comp_equiv]
    have hlog : Real.negMulLog η = K * η := by
      rw [Real.negMulLog]; dsimp [η]; rw [Real.log_exp]; ring
    have hle := negMulLog_le_finiteShannonEntropy_bernoulli hη_pos.le hη_lt_one.le
    dsimp [ε]; linarith
  set E : Set (Fin n → Y) := {ω | |est ω - finiteShannonEntropy p₀| ≤ ε}
  have hdisj : {ω | |est ω - finiteShannonEntropy p₁| ≤ ε} ⊆ Eᶜ := by
    intro ω hω h0
    change |est ω - finiteShannonEntropy p₀| ≤ ε at h0
    change |est ω - finiteShannonEntropy p₁| ≤ ε at hω
    have habs₀ := abs_le.1 h0
    have habs₁ := abs_le.1 hω
    linarith
  have hE₀ : 3 / 4 ≤ (ldpSampleMeasure Q hK hp₀ n).real E := by linarith
  have hE₁ : (ldpSampleMeasure Q hK hp₁ n).real E ≤ 1 / 4 := by
    have hle := measureReal_mono hdisj (μ := ldpSampleMeasure Q hK hp₁ n)
    rw [measureReal_compl (Set.toFinite E).measurableSet, probReal_univ] at hle
    linarith
  have hpushed₀ : pushedDist Q p₀ = pushedDist Q' (bernoulliBoolDist 0) := by
    ext y; simp only [pushedDist, p₀, Q', Function.comp_apply]
    exact Equiv.sum_comp finTwoEquivBool
      (fun b ↦ bernoulliBoolDist 0 b * Q (finTwoEquivBool.symm b) y)
  have hpushed₁ : pushedDist Q p₁ = pushedDist Q' (bernoulliBoolDist η) := by
    ext y; simp only [pushedDist, p₁, Q', Function.comp_apply]
    exact Equiv.sum_comp finTwoEquivBool
      (fun b ↦ bernoulliBoolDist η b * Q (finTwoEquivBool.symm b) y)
  have hpmf₀ : (isProbDist_pushedDist Q hK hp₀).toPMF =
      (isProbDist_pushedDist Q' hK'
        (isProbDist_bernoulliBoolDist le_rfl zero_le_one)).toPMF := by
    ext y; simp [hpushed₀]
  have hpmf₁ : (isProbDist_pushedDist Q hK hp₁).toPMF =
      (isProbDist_pushedDist Q' hK'
        (isProbDist_bernoulliBoolDist hη_pos.le hη_lt_one.le)).toPMF := by
    ext y; simp [hpushed₁]
  set μ₀ :=
    (isProbDist_pushedDist Q' hK' (isProbDist_bernoulliBoolDist le_rfl zero_le_one)).toPMF.toMeasure
  set μ₁ := (isProbDist_pushedDist Q' hK'
    (isProbDist_bernoulliBoolDist hη_pos.le hη_lt_one.le)).toPMF.toMeasure
  have hmeas₀ : ldpSampleMeasure Q hK hp₀ n = sampleMeasure μ₀ n := by rw [ldpSampleMeasure, hpmf₀]
  have hmeas₁ : ldpSampleMeasure Q hK hp₁ n = sampleMeasure μ₁ n := by rw [ldpSampleMeasure, hpmf₁]
  have hpinsker := TauCeti.two_mul_sq_measureReal_sub_le_klDiv
    (μ := sampleMeasure μ₁ n) (ν := sampleMeasure μ₀ n) (Set.toFinite E).measurableSet
  have hsub_ge : 1 / 2 ≤ (sampleMeasure μ₀ n).real E - (sampleMeasure μ₁ n).real E := by
    rw [← hmeas₀, ← hmeas₁]; linarith
  have h2sq :
      (1 / 2 : ℝ) ≤ 2 * ((sampleMeasure μ₁ n).real E - (sampleMeasure μ₀ n).real E) ^ 2 := by
    nlinarith
  have hkl_single := klDiv_pushedDist_bernoulli_le (by norm_num : (0 : ℝ) ≤ 1 / 2) Q' hK' hDP'
    hη_pos.le hη_lt_one.le
  have hexp_half : (Real.exp (1 / 2 : ℝ) - 1) ^ 2 ≤ 1 := by
    have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
      have h := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at h; linarith
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h1; norm_num at h; exact h
    have hge1 : 1 ≤ Real.exp (1 / 2 : ℝ) := Real.one_le_exp (by norm_num)
    nlinarith
  have hkl_le_eta : klDiv μ₁ μ₀ ≤ ENNReal.ofReal (η ^ 2) :=
    hkl_single.trans (ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg η]))
  have hkl_prod : klDiv (sampleMeasure μ₁ n) (sampleMeasure μ₀ n) ≤
      ENNReal.ofReal ((n : ℝ) * η ^ 2) := by
    rw [klDiv_sampleMeasure_eq_mul]
    calc (n : ℝ≥0∞) * klDiv μ₁ μ₀ ≤ (n : ℝ≥0∞) * ENNReal.ofReal (η ^ 2) :=
        mul_le_mul_of_nonneg_left hkl_le_eta bot_le
      _ = ENNReal.ofReal (n : ℝ) * ENNReal.ofReal (η ^ 2) := by simp
      _ = ENNReal.ofReal ((n : ℝ) * η ^ 2) := (ENNReal.ofReal_mul (Nat.cast_nonneg n)).symm
  have hlb : (1 / 2 : ℝ) ≤ (n : ℝ) * η ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
      ((ENNReal.ofReal_le_ofReal h2sq).trans (hpinsker.trans hkl_prod))
  have hlog4_le : Real.log (1 / (1 / 4 : ℝ)) ≤ 3 := by
    rw [show (1 / (1 / 4 : ℝ) : ℝ) = 4 by norm_num]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hub : (n : ℝ) * η ^ 2 ≤ 1 / 4 := by
    have hK_pos : 0 < K := by linarith
    have hn' : (n : ℝ) ≤ 144 * C * Real.log (1 / (1 / 4 : ℝ)) / (K ^ 2 * η ^ 2) := by
      have hid : C * ((2 : ℝ) ^ 2 * Real.log (1 / (1 / 4 : ℝ)) / (ε ^ 2 * (1 / 2 : ℝ) ^ 2)) =
          144 * C * Real.log (1 / (1 / 4 : ℝ)) / (K ^ 2 * η ^ 2) := by
        dsimp [ε]; field_simp [hK_pos.ne', hη_pos.ne']; ring
      linarith
    have hm := mul_le_mul_of_nonneg_right hn' (sq_nonneg η)
    have hid2 : 144 * C * Real.log (1 / (1 / 4 : ℝ)) / (K ^ 2 * η ^ 2) * η ^ 2 =
        144 * C * Real.log (1 / (1 / 4 : ℝ)) / K ^ 2 := by
      field_simp [hK_pos.ne', hη_pos.ne']
    rw [hid2] at hm
    have hnum : 144 * C * Real.log (1 / (1 / 4 : ℝ)) ≤ 432 * (C + 1) := by
      have h1 := mul_le_mul_of_nonneg_left hlog4_le (by positivity : 0 ≤ 144 * C)
      linarith
    have hK_sq : (45 * (C + 1)) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (by positivity) hKC 2
    have hden : 4 * 432 * (C + 1) ≤ K ^ 2 := by nlinarith
    have hdiv : 144 * C * Real.log (1 / (1 / 4 : ℝ)) / K ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  linarith

end UnloggedRateCounterexample

end Papers.arxiv_2305_07751
