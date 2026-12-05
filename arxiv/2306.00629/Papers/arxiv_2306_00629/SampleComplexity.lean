module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andreas Schlaginhaufen and Maryam Kamgarpour, "Identifiability and Generalizability in Constrained
Inverse Reinforcement Learning", arXiv:2306.00629 (v1), https://arxiv.org/abs/2306.00629. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Papers.arxiv_2306_00629.Entropy
public import Papers.arxiv_2306_00629.EmpiricalIRL
public import TauCeti.InformationTheory.KullbackLeibler.Pinsker

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Sample Complexity of Constrained IRL and Entropy-Regularized Suboptimality

Discrete Pinsker's inequality, Mei et al.'s soft suboptimality lemma, and Theorem 5.1 from
Section 5 and Appendix D of Schlaginhaufen and Kamgarpour (`arXiv:2306.00629v1`).

## Main declarations

- `Papers.arxiv_2306_00629.klDivPMF`, `Papers.arxiv_2306_00629.two_mul_sq_l1Dist_le_klDivPMF`,
  `Papers.arxiv_2306_00629.exists_klDivPMF_gt_half_sq_l1Dist`: discrete KL divergence,
  Pinsker's inequality, and counterexample to the reversed display.
- `Papers.arxiv_2306_00629.soft_suboptimality_unconstrained`,
  `Papers.arxiv_2306_00629.soft_suboptimality_constrained`,
  `Papers.arxiv_2306_00629.exists_soft_suboptimality_constrained_strict_lt`: unconstrained soft
  suboptimality identity, unconditional constrained soft suboptimality inequality, and strict-`<`
  counterexample under active constraints.
- `Papers.arxiv_2306_00629.SeminormStrongConvexOn`,
  `Papers.arxiv_2306_00629.value_diff_le_of_isSaddlePointOn`,
  `Papers.arxiv_2306_00629.isSaddlePointOn_of_strictConvexOn_irlSet`,
  `Papers.arxiv_2306_00629.seminorm_sub_le_sqrt_of_seminormStrongConvexOn`,
  `Papers.arxiv_2306_00629.norm_sub_le_sqrt_of_strongConvexOn`,
  `Papers.arxiv_2306_00629.policy_l1_dist_le_sqrt_of_entropyReg`: saddle-point value bounds,
  strong-convexity quadratic growth, and entropy-regularized policy $\ell_1$ bound.
- `Papers.arxiv_2306_00629.thm_sample_complexity_saddle`,
  `Papers.arxiv_2306_00629.thm_sample_complexity`,
  `Papers.arxiv_2306_00629.thm_sample_complexity_entropyReg`,
  `Papers.arxiv_2306_00629.exists_sample_complexity_fails_without_strictConvex`: Theorem 5.1
  sample complexity guarantees (for empirical saddle points, under strict convexity, and for
  entropy regularization) and refutation when strict convexity is omitted.

## Source correspondence

- Section 5 & Appendix D (`\label{thm:sample_complexity}`, `\eqref{eq:value_diff}`,
  `\eqref{eq:occ_diff}`, `\eqref{eq:policy_diff}`, `\eqref{app:eq:value_diff}`):
  `SeminormStrongConvexOn`, `value_diff_le_of_isSaddlePointOn`,
  `isSaddlePointOn_of_strictConvexOn_irlSet`, `seminorm_sub_le_sqrt_of_seminormStrongConvexOn`,
  `norm_sub_le_sqrt_of_strongConvexOn`, `policy_l1_dist_le_sqrt_of_entropyReg`,
  `thm_sample_complexity_saddle`, `thm_sample_complexity`, `thm_sample_complexity_entropyReg`.
- Appendix D: `klDivPMF`, `two_mul_sq_l1Dist_le_klDivPMF`,
  `soft_suboptimality_unconstrained`, `soft_suboptimality_constrained`.

## Formalization Notes

- Appendix D: the literal equality for constrained
  CMDPs can fail strictly even under `HasStrictSlater`
  (`exists_soft_suboptimality_constrained_strict_lt`), and is repaired unconditionally as $\le$
  (`soft_suboptimality_constrained`) and as equality on unconstrained $\mathcal{M}$
  (`soft_suboptimality_unconstrained`); the displayed Pinsker inequality is also reversed in the
  preprint (`exists_klDivPMF_gt_half_sq_l1Dist`).
- Section 5: without strict convexity, non-saddle points in
  $\mathsf{RL}_{\mathcal{F}}(\hat{\mathbf{r}})$ can violate the $\varepsilon$ value bound with
  probability $1$ (`exists_sample_complexity_fails_without_strictConvex`); repaired via saddle-point
  selection (`thm_sample_complexity_saddle`) and under strict convexity (`thm_sample_complexity`).
-/

@[expose] public section
noncomputable section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2306_00629

/-! ### Discrete KL Divergence and Pinsker's Inequality -/

section DiscretePinsker
variable {A : Type*}

/-- Discrete Kullback–Leibler divergence $\sum_a p(a) \log(p(a) / q(a))$. -/
def klDivPMF [Fintype A] (p q : PMF A) : ℝ :=
  ∑ a : A, (p a).toReal * Real.log ((p a).toReal / (q a).toReal)

/-- Definitional unfolding of `klDivPMF`. -/
lemma klDivPMF_def [Fintype A] (p q : PMF A) :
    klDivPMF p q = ∑ a : A, (p a).toReal * Real.log ((p a).toReal / (q a).toReal) := rfl

/-- Gibbs nonnegativity $0 \le D_{\mathrm{KL}}(p \parallel q)$ under $p \ll q$. -/
lemma klDivPMF_nonneg [Fintype A] {p q : PMF A} (hq : ∀ a : A, p a ≠ 0 → q a ≠ 0) :
    0 ≤ klDivPMF p q := by
  suffices ∑ a : A, ((p a).toReal - (q a).toReal) ≤ klDivPMF p q by
    simpa [Finset.sum_sub_distrib, PMF.sum_toReal_eq_one] using this
  rw [klDivPMF_def]; refine Finset.sum_le_sum fun a _ ↦ ?_; by_cases hqa : q a = 0
  · simp [not_not.1 fun h ↦ hq a h hqa, hqa]
  · have hqp : 0 < (q a).toReal := ENNReal.toReal_pos hqa (PMF.apply_ne_top q a)
    have hm := mul_le_mul_of_nonneg_left (Real.self_sub_one_le_mul_log
      (by positivity : 0 ≤ (p a).toReal / (q a).toReal)) hqp.le
    rwa [mul_sub, mul_one, mul_div_cancel₀ _ hqp.ne', ← mul_assoc, mul_div_cancel₀ _ hqp.ne'] at hm

/-- **Discrete Pinsker inequality**: for finite PMFs $p \ll q$,
$\frac{1}{2} \|p - q\|_1^2 \le D_{\mathrm{KL}}(p \parallel q)$. -/
theorem two_mul_sq_l1Dist_le_klDivPMF [Fintype A] {p q : PMF A}
    (hq : ∀ a : A, p a ≠ 0 → q a ≠ 0) :
    (1 / 2 : ℝ) * (∑ a : A, |(p a).toReal - (q a).toReal|) ^ 2 ≤ klDivPMF p q := by
  let _m : MeasurableSpace A := ⊤; have _ms : MeasurableSingletonClass A := ⟨fun _ ↦ trivial⟩
  classical
  have hac : p.toMeasure ≪ q.toMeasure := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [PMF.toMeasure_apply_fintype, Finset.sum_eq_zero_iff] at hs ⊢; exact fun a _ ↦ by
      by_cases ha : a ∈ s <;> [simp [ha, not_not.1 fun h0 ↦ hq a h0
        (by simpa [ha] using hs a (Finset.mem_univ a))]; simp [ha]]
  have hsgl (m : PMF A) (a : A) := PMF.toMeasure_apply_singleton m a (.singleton a)
  have hkl : InformationTheory.klDiv p.toMeasure q.toMeasure = ENNReal.ofReal (klDivPMF p q) := by
    rw [InformationTheory.klDiv_of_ac_of_integrable hac Integrable.of_finite, integral_fintype
      (f := llr p.toMeasure q.toMeasure) Integrable.of_finite, probReal_univ, probReal_univ,
      add_sub_cancel_right]; congr 1; rw [klDivPMF_def]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [smul_eq_mul, Measure.real, hsgl]; by_cases hpa : p a = 0; · simp [hpa]
    rw [Measure.llr_eq_log_real_div_real_singleton p.toMeasure q.toMeasure a
      ((hsgl q a).symm ▸ hq a hpa) (measure_ne_top _ _), Measure.real, Measure.real, hsgl, hsgl]
  let s : Finset A := Finset.univ.filter fun a ↦ (q a).toReal ≤ (p a).toReal
  have hl1 : ∑ a : A, |(p a).toReal - (q a).toReal| =
      2 * ∑ a ∈ s, ((p a).toReal - (q a).toReal) := by
    have hsc : ∑ a ∈ sᶜ, |(p a).toReal - (q a).toReal| =
        -∑ a ∈ sᶜ, ((p a).toReal - (q a).toReal) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a ha ↦ abs_of_neg (sub_neg.2 (by simpa [s] using ha))
    rw [← Finset.sum_add_sum_compl s (fun a ↦ |(p a).toReal - (q a).toReal|), Finset.sum_congr rfl
      fun a ha ↦ abs_of_nonneg (sub_nonneg.2 (Finset.mem_filter.1 ha).2), hsc]
    linarith [Finset.sum_add_sum_compl s (fun a ↦ (p a).toReal - (q a).toReal),
      (by simp [Finset.sum_sub_distrib, PMF.sum_toReal_eq_one] :
        ∑ a : A, ((p a).toReal - (q a).toReal) = 0)]
  have hmeas : p.toMeasure.real (s : Set A) - q.toMeasure.real (s : Set A) =
      ∑ a ∈ s, ((p a).toReal - (q a).toReal) := by
    simp only [Measure.real, PMF.toMeasure_apply_finset,
      ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _, Finset.sum_sub_distrib]
  have hp := TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := p.toMeasure) (ν := q.toMeasure)
    (s := (s : Set A)) s.measurableSet
  rw [hkl, ENNReal.ofReal_le_ofReal_iff (klDivPMF_nonneg hq)] at hp; rw [hl1, ← hmeas]; linarith

/-- Counterexample showing the reversed KL-vs-$\ell_1$ Pinsker inequality fails: on `Fin 2`,
$p = \delta_0$, $q = \mathrm{Unif}(\mathrm{Fin}\,2)$ give $\frac{1}{2} < \log 2$. -/
theorem exists_klDivPMF_gt_half_sq_l1Dist :
    ∃ p q : PMF (Fin 2), (∀ a : Fin 2, 0 < (q a).toReal) ∧
      (1 / 2 : ℝ) * (∑ a : Fin 2, |(p a).toReal - (q a).toReal|) ^ 2 < klDivPMF p q := by
  let p : PMF (Fin 2) := PMF.pure 0; let q : PMF (Fin 2) := PMF.ofFintype
    (fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0∞)) (by rw [Fin.sum_univ_two]; exact ENNReal.add_halves 1)
  have hq (a : Fin 2) : (q a).toReal = 1 / 2 := by simp [q, PMF.ofFintype_apply]
  exact ⟨p, q, fun a ↦ by rw [hq a]; norm_num, by
    rw [klDivPMF_def, Fin.sum_univ_two, Fin.sum_univ_two]; simp [p, hq]; norm_num
    linarith [Real.log_two_gt_d9]⟩

end DiscretePinsker

/-! ### Entropy-Regularized Soft Suboptimality Lemma (`app:lemma:soft-sub-optimality`) -/

section SoftSuboptimality
variable {S A K : Type*}

private lemma unit_two_bellmanFlowSet_iff {γ : ℝ} (hγ₁ : γ < 1)
    (ν : EuclideanSpace ℝ (Unit × Fin 2)) :
    ν ∈ bellmanFlowSet (fun (_ : Unit) (_ : Fin 2) ↦ PMF.pure ()) (PMF.pure ()) γ ↔
      0 ≤ ν ((), 0) ∧ 0 ≤ ν ((), 1) ∧ ν ((), 0) + ν ((), 1) = 1 := by
  rw [mem_bellmanFlowSet_iff]
  have hflow : ⟪flowCol (fun (_ : Unit) (_ : Fin 2) ↦ PMF.pure ()) γ (), ν⟫_ℝ =
      (1 - γ) * (ν ((), 0) + ν ((), 1)) := by
    rw [inner_flowCol_eq]; simp [Fin.sum_univ_two, PMF.pure_apply]; ring
  refine ⟨fun ⟨hnn, hf⟩ ↦ ⟨hnn _, hnn _, mul_left_cancel₀ (sub_ne_zero.2 hγ₁.ne') ?_⟩,
    fun ⟨_, _, hs⟩ ↦ ⟨fun ⟨⟨⟩, a⟩ ↦ by fin_cases a <;> assumption,
      fun ⟨⟩ ↦ by rw [hflow, hs, mul_one]; simp [PMF.pure_apply]⟩⟩
  have hf0 := hf (); rw [hflow] at hf0; simp [PMF.pure_apply] at hf0; linarith

private lemma unit_two_toReal_extractedPolicy {γ : ℝ} (hγ₁ : γ < 1)
    {ν : EuclideanSpace ℝ (Unit × Fin 2)}
    (hν : ν ∈ bellmanFlowSet (fun (_ : Unit) (_ : Fin 2) ↦ PMF.pure ()) (PMF.pure ()) γ)
    (a : Fin 2) : (extractedPolicy ν () a).toReal = ν ((), a) := by
  have hs : stateSum ν () = 1 := by
    rw [stateSum_apply, Fin.sum_univ_two]; exact ((unit_two_bellmanFlowSet_iff hγ₁ ν).1 hν).2.2
  rw [toReal_extractedPolicy_of_nonneg hν.1, ite_eq_left (by linarith), hs, div_one]

private lemma cmdpObj_entropyReg_sub_softOptValue [Fintype S] [Fintype A]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {β : ℝ}
    (r : EuclideanSpace ℝ (S × A)) (vStar : S → ℝ) {μ : EuclideanSpace ℝ (S × A)}
    (hμ : μ ∈ bellmanFlowSet P ν₀ γ) (π : S → PMF A)
    (hocc : occupancyMeasure P ν₀ hγ₀ hγ₁ π = μ) :
    (1 - γ) * ∑ s : S, (ν₀ s).toReal * vStar s - cmdpObj (entropyReg β) μ r =
      ∑ s : S, stateSum μ s * (vStar s -
        (∑ a : A, (π s a).toReal * bellmanActionVal P (fun s' a' ↦ r (s', a')) γ vStar s a +
          β * ∑ a : A, Real.negMulLog (π s a).toReal)) := by
  have hmul s a : μ (s, a) = stateSum μ s * (π s a).toReal := by
    rw [← hocc, stateSum_occupancyMeasure, occupancyMeasure_def, toEuclid_apply,
      policyOccupancyFlow_apply]
  have hent : entropyReg β μ =
      -∑ s : S, stateSum μ s * (β * ∑ a : A, Real.negMulLog (π s a).toReal) := by
    (conv_lhs => rw [← hocc]); rw [entropyReg_occupancyMeasure, hocc, ← Finset.sum_neg_distrib,
      Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by
      simp_rw [Real.negMulLog_def, neg_mul, Finset.sum_neg_distrib]; ring
  have hr : ∑ s : S, ∑ a : A, μ (s, a) * r (s, a) = ⟪r, μ⟫_ℝ := by
    rw [inner_euclid_eq_sum, Fintype.sum_prod_type]; simp_rw [mul_comm]
  have hv : ∑ s : S, ∑ a : A, ∑ s' : S, μ (s, a) * (γ * ((P s a s').toReal * vStar s')) =
      ∑ s' : S, (stateSum μ s' - (1 - γ) * (ν₀ s').toReal) * vStar s' := by
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    have hf := hμ.2 s'; rw [inner_flowCol_eq, ← stateSum_apply] at hf
    have hs' : ∑ s : S, ∑ a : A, μ (s, a) * (γ * ((P s a s').toReal * vStar s')) =
        (γ * ∑ s : S, ∑ a : A, μ (s, a) * (P s a s').toReal) * vStar s' := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs']; congr 1; linarith
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum,
    ← mul_assoc, ← hmul, bellmanActionVal_def, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hr, hv]; simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  rw [cmdpObj_apply, hent]; ring

/-- **Unconstrained soft suboptimality lemma**: exact KL suboptimality for
$\boldsymbol{\mu}^* \in \mathsf{RL}_{\mathcal{M}}(\mathbf{r})$ and
$\boldsymbol{\mu} \in \mathcal{M}$. -/
theorem soft_suboptimality_unconstrained [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {β : ℝ} (hβ : 0 < β)
    (r : EuclideanSpace ℝ (S × A)) {μStar μ : EuclideanSpace ℝ (S × A)}
    (hμStar : μStar ∈ unconstrainedRLSet P ν₀ γ (entropyReg β) r)
    (hμ : μ ∈ bellmanFlowSet P ν₀ γ) :
    (∀ s : S, 0 < stateSum μ s → ∀ a : A, 0 < (extractedPolicy μStar s a).toReal) ∧
      cmdpObj (entropyReg β) μStar r - cmdpObj (entropyReg β) μ r =
        β * ∑ s : S, stateSum μ s * klDivPMF (extractedPolicy μ s) (extractedPolicy μStar s) := by
  let vStar := softOptValue P (fun s' a ↦ r (s', a)) hγ₀ hγ₁ hβ
  let qStar s a := bellmanActionVal P (fun s' a' ↦ r (s', a')) γ vStar s a
  let πStar s := gibbsPMF β (qStar s)
  have hstar_eq : μStar = occupancyMeasure P ν₀ hγ₀ hγ₁ πStar :=
    mem_singleton_iff.1 <| unconstrainedRLSet_entropyReg_eq_gibbs P ν₀ hγ₀ hγ₁ hβ r ▸ hμStar
  have hπStar_pos s a : 0 < (πStar s a).toReal :=
    (toReal_gibbsPMF_apply β (qStar s) a).symm ▸ gibbsWeight_pos β (qStar s) a
  have hextr_eq s (hs : 0 < stateSum μ s) : extractedPolicy μStar s = πStar s := by
    obtain ⟨a, ha⟩ : ∃ a : A, 0 < μ (s, a) := by_contra fun h ↦ by
      push Not at h; rw [stateSum_apply] at hs
      linarith [Finset.sum_nonpos (s := Finset.univ) fun a _ ↦ h a]
    obtain ⟨t, ht⟩ :
        ∃ t : ℕ, γ ^ t * (stepPMF P ν₀ (extractedPolicy μ) t (s, a)).toReal ≠ 0 := by
      by_contra hnot; push Not at hnot
      have h0 := (occupancyMeasure_extractedPolicy P ν₀ hγ₀ hγ₁ hμ) ▸
        occupancyMeasure_apply_eq_tsum P ν₀ hγ₀ hγ₁ (extractedPolicy μ) (s, a)
      simp [hnot] at h0; linarith
    have hstep_pos : 0 < (stepPMF P ν₀ πStar t (s, a)).toReal := ENNReal.toReal_pos
      (stepPMF_ne_zero_of_ne_zero P ν₀ (fun s' a' hz ↦ (hπStar_pos s' a').ne' (by simp [hz]))
        t (s, a) fun (hz : stepPMF P ν₀ (extractedPolicy μ) t (s, a) = 0) ↦ ht (by simp [hz]))
      (PMF.apply_ne_top _ _)
    have hsumm : Summable fun k : ℕ ↦ γ ^ k * (stepPMF P ν₀ πStar k (s, a)).toReal :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (pow_nonneg hγ₀ k) ENNReal.toReal_nonneg)
        (fun k ↦ mul_le_of_le_one_right (pow_nonneg hγ₀ k) ((ENNReal.toReal_mono
          ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans_eq ENNReal.toReal_one))
        (summable_geometric_of_lt_one hγ₀ hγ₁)
    have hμs_pos : 0 < μStar (s, a) := by
      rw [hstar_eq, occupancyMeasure_apply_eq_tsum]
      exact mul_pos (sub_pos.2 hγ₁) ((mul_pos (lt_of_le_of_ne (pow_nonneg hγ₀ t)
        (left_ne_zero_of_mul ht).symm) hstep_pos).trans_le
        (hsumm.le_tsum t fun k _ ↦ mul_nonneg (pow_nonneg hγ₀ k) ENNReal.toReal_nonneg))
    exact hstar_eq.symm ▸ extractedPolicy_occupancyMeasure P ν₀ hγ₀ hγ₁ πStar (hstar_eq ▸
      hμs_pos.trans_le (Finset.single_le_sum (fun a' _ ↦ ((mem_unconstrainedRLSet_iff P ν₀ γ
        (entropyReg β) r μStar).1 hμStar).1.1 (s, a')) (Finset.mem_univ a)))
  have hvStar_fix s : vStar s = softMax β (qStar s) :=
    (congr_fun (softBellmanOp_softOptValue P (fun s' a ↦ r (s', a)) hγ₀ hγ₁ hβ) s).symm.trans
      (softBellmanOp_apply P _ γ β vStar s)
  have hstar_val : cmdpObj (entropyReg β) μStar r = (1 - γ) * ∑ s : S, (ν₀ s).toReal * vStar s := by
    have hid := cmdpObj_entropyReg_sub_softOptValue (β := β) P ν₀ hγ₀ hγ₁ r vStar
      ((mem_unconstrainedRLSet_iff P ν₀ γ (entropyReg β) r μStar).1 hμStar).1 πStar hstar_eq.symm
    have hz : ∑ s : S, stateSum μStar s * (vStar s - (∑ a : A, (πStar s a).toReal * qStar s a +
        β * ∑ a : A, Real.negMulLog (πStar s a).toReal)) = 0 := Finset.sum_eq_zero fun s _ ↦ by
      rw [hvStar_fix s, (softMax_sub_expectation_add_entropy_eq_zero_iff hβ _ _).2 rfl, mul_zero]
    linarith
  have hid_μ := cmdpObj_entropyReg_sub_softOptValue (β := β) P ν₀ hγ₀ hγ₁ r vStar hμ
    (extractedPolicy μ) (occupancyMeasure_extractedPolicy P ν₀ hγ₀ hγ₁ hμ)
  refine ⟨fun s hs a ↦ hextr_eq s hs ▸ hπStar_pos s a, ?_⟩
  rw [hstar_val, hid_μ, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : 0 < stateSum μ s
  · have hkl := softMax_sub_expectation_add_entropy hβ (qStar s) (extractedPolicy μ s)
    rw [← hvStar_fix s] at hkl; rw [hkl, klDivPMF_def, hextr_eq s hs]
    dsimp only [πStar]; simp_rw [toReal_gibbsPMF_apply]; ring
  · rw [le_antisymm (not_lt.1 hs) (Finset.sum_nonneg fun a _ ↦ hμ.1 (s, a))]; simp

private lemma entropy_term_div_le {x y u v t : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hu : 0 < u)
    (hv : 0 ≤ v) (ht0 : 0 < t) (ht1 : t < 1) :
    let x_t := (1 - t) * x + t * y
    let w_t := (1 - t) * u + t * v
    (x_t * Real.log (x_t / w_t) - x * Real.log (x / u)) / t ≤
      (y - x) * Real.log (x / u) + x_t * (y * u - v * x) / (w_t * x) := by
  intro x_t w_t
  have hx_t : 0 < x_t := by nlinarith
  have hw_t : 0 < w_t := by nlinarith
  have hlog_eq : Real.log (x_t / w_t) =
      Real.log (x / u) + Real.log (x_t * u / (w_t * x)) := by
    rw [← Real.log_mul (div_pos hx hu).ne'
      (div_pos (mul_pos hx_t hu) (mul_pos hw_t hx)).ne']
    congr 1; field_simp
  have hlog_ub : Real.log (x_t * u / (w_t * x)) ≤ t * (y * u - v * x) / (w_t * x) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (mul_pos hx_t hu) (mul_pos hw_t hx))
    refine h1.trans_eq ?_; dsimp only [x_t, w_t]; field_simp; ring
  have hxdiff : x_t - x = t * (y - x) := by dsimp only [x_t]; ring
  have hmul_sub : x_t * Real.log (x_t / w_t) - x * Real.log (x / u) =
      (x_t - x) * Real.log (x / u) + x_t * Real.log (x_t * u / (w_t * x)) := by
    rw [hlog_eq]; ring
  have hnum : x_t * Real.log (x_t / w_t) - x * Real.log (x / u) ≤
      t * ((y - x) * Real.log (x / u) + x_t * (y * u - v * x) / (w_t * x)) := by
    rw [hmul_sub, hxdiff]
    have hm := mul_le_mul_of_nonneg_left hlog_ub hx_t.le
    have hring : x_t * (t * (y * u - v * x) / (w_t * x)) =
        t * (x_t * (y * u - v * x) / (w_t * x)) := by ring
    linarith
  exact (div_le_iff₀ ht0).2 (hnum.trans_eq (by ring))

private lemma coord_eq_zero_of_stateSum_nonpos [Fintype A] {μ : EuclideanSpace ℝ (S × A)}
    (hμ : ∀ sa, 0 ≤ μ sa) {s : S} (hs : ¬ 0 < stateSum μ s) (a : A) : μ (s, a) = 0 := by
  have hs0 : stateSum μ s = 0 :=
    le_antisymm (not_lt.1 hs) (Finset.sum_nonneg fun a' _ ↦ hμ (s, a'))
  exact le_antisymm
    ((Finset.single_le_sum (fun a' _ ↦ hμ (s, a')) (Finset.mem_univ a)).trans hs0.le)
    (hμ (s, a))

private lemma pos_of_stateSum_pos_of_pos_rlSet [Fintype S] [Fintype A] {K : Type*}
    (P : S → A → PMF S) (ν₀ : PMF S) (γ : ℝ) (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    {β : ℝ} (hβ : 0 < β) (r : EuclideanSpace ℝ (S × A))
    {μStar μ : EuclideanSpace ℝ (S × A)}
    (hμStar : μStar ∈ rlSet P ν₀ γ Ψ b (entropyReg β) r) (hμ : μ ∈ feasibleSet P ν₀ γ Ψ b)
    {s₀ : S} {a₀ : A} (hs₀ : 0 < stateSum μStar s₀) (hμ₀ : 0 < μ (s₀, a₀)) :
    0 < μStar (s₀, a₀) := by
  classical
  by_contra hnot
  have hzero : μStar (s₀, a₀) = 0 := le_antisymm (not_lt.1 hnot) (hμStar.1.1.1 (s₀, a₀))
  let B : S × A → ℝ := fun sa ↦
    if stateSum μStar sa.1 = 0 then
      μ sa * Real.log (μ sa / stateSum μ sa.1)
    else if 0 < μStar sa then
      (μ sa - μStar sa) * Real.log (μStar sa / stateSum μStar sa.1) +
        (μStar sa + μ sa) * |μ sa * stateSum μStar sa.1 - stateSum μ sa.1 * μStar sa| /
          ((stateSum μStar sa.1 / 2) * μStar sa)
    else if 0 < μ sa then
      μ sa * Real.log (2 * μ sa / stateSum μStar sa.1)
    else 0
  let C : ℝ := ∑ sa : S × A, B sa
  let M : ℝ := ⟪r, μ - μStar⟫_ℝ
  let t : ℝ := min (1 / 2) (Real.exp ((M / β - C - 1) / μ (s₀, a₀)))
  have ht0 : 0 < t := lt_min (by norm_num) (Real.exp_pos _)
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  have ht1 : t < 1 := ht_half.trans_lt (by norm_num)
  let μt := (1 - t) • μStar + t • μ
  have hμt_F : μt ∈ feasibleSet P ν₀ γ Ψ b :=
    convex_feasibleSet P ν₀ γ Ψ b hμStar.1 hμ (sub_nonneg.2 ht1.le) ht0.le (sub_add_cancel 1 t)
  have hterm_le : ∀ sa : S × A,
      (μt sa * Real.log (μt sa / stateSum μt sa.1) -
        μStar sa * Real.log (μStar sa / stateSum μStar sa.1)) / t ≤
        B sa + if sa = (s₀, a₀) then μ (s₀, a₀) * Real.log t else 0 := fun sa ↦ by
    have hμt_sa : μt sa = (1 - t) * μStar sa + t * μ sa := by simp [μt]
    have hwt_eq : stateSum μt sa.1 = (1 - t) * stateSum μStar sa.1 + t * stateSum μ sa.1 :=
      stateSum_comb μStar μ (1 - t) t sa.1
    have hu_nn : 0 ≤ stateSum μStar sa.1 := Finset.sum_nonneg fun a _ ↦ hμStar.1.1.1 (sa.1, a)
    have hv_nn : 0 ≤ stateSum μ sa.1 := Finset.sum_nonneg fun a _ ↦ hμ.1.1 (sa.1, a)
    by_cases hsu : stateSum μStar sa.1 = 0
    · have hsa0 : μStar sa = 0 :=
        coord_eq_zero_of_stateSum_nonpos hμStar.1.1.1 (not_lt.2 hsu.le) sa.2
      have hdiv : μt sa / stateSum μt sa.1 = μ sa / stateSum μ sa.1 := by
        rw [hμt_sa, hwt_eq, hsa0, hsu]
        simp only [mul_zero, zero_add]
        exact mul_div_mul_left _ _ ht0.ne'
      have hB : B sa = μ sa * Real.log (μ sa / stateSum μ sa.1) := by
        dsimp only [B]; rw [ite_eq_left hsu]
      have hval : (μt sa * Real.log (μt sa / stateSum μt sa.1) -
          μStar sa * Real.log (μStar sa / stateSum μStar sa.1)) / t = B sa := by
        rw [hdiv, hsa0, zero_mul, sub_zero, hμt_sa, hsa0, mul_zero, zero_add, mul_assoc,
          mul_div_cancel_left₀ _ ht0.ne', hB]
      rw [hval]
      split_ifs with h0
      · exfalso; rw [h0] at hsu; exact hs₀.ne' hsu
      · simp
    · have hu_pos : 0 < stateSum μStar sa.1 := lt_of_le_of_ne hu_nn (Ne.symm hsu)
      by_cases hx : 0 < μStar sa
      · have hle := entropy_term_div_le hx (hμ.1.1 sa) hu_pos hv_nn ht0 ht1
        rw [← hμt_sa, ← hwt_eq] at hle
        have hxt_pos : 0 < μt sa := by rw [hμt_sa]; nlinarith [hμ.1.1 sa]
        have hwt_pos : 0 < stateSum μt sa.1 := by rw [hwt_eq]; nlinarith
        have hwt_lb : stateSum μStar sa.1 / 2 ≤ stateSum μt sa.1 := by rw [hwt_eq]; nlinarith
        have hxt_ub : μt sa ≤ μStar sa + μ sa := by
          rw [hμt_sa]; nlinarith [hμStar.1.1.1 sa, hμ.1.1 sa]
        have hnum_le : μt sa * (μ sa * stateSum μStar sa.1 - stateSum μ sa.1 * μStar sa) ≤
            (μStar sa + μ sa) * |μ sa * stateSum μStar sa.1 - stateSum μ sa.1 * μStar sa| :=
          (mul_le_mul_of_nonneg_left (le_abs_self _) hxt_pos.le).trans
            (mul_le_mul_of_nonneg_right hxt_ub (abs_nonneg _))
        have hfrac : μt sa * (μ sa * stateSum μStar sa.1 - stateSum μ sa.1 * μStar sa) /
            (stateSum μt sa.1 * μStar sa) ≤
            (μStar sa + μ sa) * |μ sa * stateSum μStar sa.1 - stateSum μ sa.1 * μStar sa| /
              ((stateSum μStar sa.1 / 2) * μStar sa) :=
          (div_le_div_of_nonneg_right hnum_le (mul_pos hwt_pos hx).le).trans
            (div_le_div_of_nonneg_left (mul_nonneg (add_nonneg (hμStar.1.1.1 sa) (hμ.1.1 sa))
              (abs_nonneg _)) (mul_pos (half_pos hu_pos) hx)
              (mul_le_mul_of_nonneg_right hwt_lb hx.le))
        have hB : B sa = (μ sa - μStar sa) * Real.log (μStar sa / stateSum μStar sa.1) +
            (μStar sa + μ sa) * |μ sa * stateSum μStar sa.1 - stateSum μ sa.1 * μStar sa| /
              ((stateSum μStar sa.1 / 2) * μStar sa) := by
          dsimp only [B]; rw [ite_eq_right hsu, ite_eq_left hx]
        have hadd : (μt sa * Real.log (μt sa / stateSum μt sa.1) -
            μStar sa * Real.log (μStar sa / stateSum μStar sa.1)) / t ≤ B sa := by
          rw [hB]; linarith
        refine hadd.trans ?_
        split_ifs with h0
        · exfalso; rw [h0, hzero] at hx; exact lt_irrefl 0 hx
        · simp
      · have hsa0 : μStar sa = 0 := le_antisymm (not_lt.1 hx) (hμStar.1.1.1 sa)
        by_cases hy : 0 < μ sa
        · have hwt_pos : 0 < stateSum μt sa.1 := by rw [hwt_eq]; nlinarith
          have hwt_lb : stateSum μStar sa.1 / 2 ≤ stateSum μt sa.1 := by rw [hwt_eq]; nlinarith
          have hdiv_le : μt sa / stateSum μt sa.1 ≤ t * (2 * μ sa / stateSum μStar sa.1) := by
            rw [hμt_sa, hsa0, mul_zero, zero_add]
            have h1 : t * μ sa / stateSum μt sa.1 ≤ t * μ sa / (stateSum μStar sa.1 / 2) :=
              div_le_div_of_nonneg_left (mul_pos ht0 hy).le (half_pos hu_pos) hwt_lb
            exact h1.trans_eq (by ring)
          have hdiv_pos : 0 < μt sa / stateSum μt sa.1 := by
            rw [hμt_sa, hsa0, mul_zero, zero_add]; exact div_pos (mul_pos ht0 hy) hwt_pos
          have hlog_le : Real.log (μt sa / stateSum μt sa.1) ≤
              Real.log (2 * μ sa / stateSum μStar sa.1) + Real.log t := by
            refine (Real.log_le_log hdiv_pos hdiv_le).trans_eq ?_
            rw [Real.log_mul ht0.ne' (div_pos (mul_pos two_pos hy) hu_pos).ne', add_comm]
          have hval : (μt sa * Real.log (μt sa / stateSum μt sa.1) -
              μStar sa * Real.log (μStar sa / stateSum μStar sa.1)) / t ≤
              B sa + μ sa * Real.log t := by
            rw [hsa0, zero_mul, sub_zero, hμt_sa, hsa0, mul_zero, zero_add, mul_assoc,
              mul_div_cancel_left₀ _ ht0.ne']
            rw [hμt_sa, hsa0, mul_zero, zero_add] at hlog_le
            have hB : B sa = μ sa * Real.log (2 * μ sa / stateSum μStar sa.1) := by
              dsimp only [B]; rw [ite_eq_right hsu, ite_eq_right hx, ite_eq_left hy]
            rw [hB]; nlinarith [mul_le_mul_of_nonneg_left hlog_le hy.le]
          split_ifs with h0
          · subst h0; exact hval
          · have hlog_neg : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht1.le
            linarith [mul_nonpos_of_nonneg_of_nonpos hy.le hlog_neg]
        · have hy0 : μ sa = 0 := le_antisymm (not_lt.1 hy) (hμ.1.1 sa)
          have hB : B sa = 0 := by
            dsimp only [B]; rw [ite_eq_right hsu, ite_eq_right hx, ite_eq_right hy]
          rw [hB, hsa0, hμt_sa, hsa0, hy0]
          simp only [mul_zero, add_zero, zero_mul, sub_self, zero_div]
          split_ifs with h0
          · exfalso; rw [h0] at hy; exact hy hμ₀
          · simp
  have hsum_le : (entropyReg β μt - entropyReg β μStar) / t ≤
      β * (C + μ (s₀, a₀) * Real.log t) := by
    rw [entropyReg_eq_sum_mul_log_div β hμt_F.1.1,
      entropyReg_eq_sum_mul_log_div β hμStar.1.1.1,
      ← mul_sub, ← Finset.sum_sub_distrib, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hβ.le
    rw [Finset.sum_div]
    refine (Finset.sum_le_sum fun sa _ ↦ hterm_le sa).trans_eq ?_
    simp [C, Finset.sum_add_distrib]
  have hlog_t : Real.log t ≤ (M / β - C - 1) / μ (s₀, a₀) := by
    have hexp := Real.log_le_log ht0 (min_le_right (1 / 2) _)
    rwa [Real.log_exp] at hexp
  have hlt_M : (entropyReg β μt - entropyReg β μStar) / t < M := by
    have hmul := mul_le_mul_of_nonneg_left hlog_t hμ₀.le
    rw [mul_div_cancel₀ _ hμ₀.ne'] at hmul
    have h3 : C + μ (s₀, a₀) * Real.log t ≤ M / β - 1 := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hβ.le
    rw [mul_sub, mul_div_cancel₀ M hβ.ne', mul_one] at h4
    linarith
  have hopt := hμStar.2 hμt_F
  dsimp only [Set.mem_ofPred_eq] at hopt
  simp only [cmdpObj_apply, μt, inner_add_right, real_inner_smul_right] at hopt
  have hge_M : M ≤ (entropyReg β μt - entropyReg β μStar) / t := by
    rw [le_div_iff₀ ht0]
    have hdiff_ip : ⟪r, μ⟫_ℝ - ⟪r, μStar⟫_ℝ = M := by simp [M, inner_sub_right]
    nlinarith
  linarith

private lemma pos_of_pos_rlSet_entropyReg [Fintype S] [Fintype A] [Nonempty A] {K : Type*}
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) {β : ℝ} (hβ : 0 < β)
    (r : EuclideanSpace ℝ (S × A)) {μStar μ : EuclideanSpace ℝ (S × A)}
    (hμStar : μStar ∈ rlSet P ν₀ γ Ψ b (entropyReg β) r) (hμ : μ ∈ feasibleSet P ν₀ γ Ψ b) :
    ∀ s : S, ∀ a : A, 0 < μ (s, a) → 0 < μStar (s, a) := by
  have hμ_tsum : ∀ sa : S × A,
      μ sa = (1 - γ) * ∑' t : ℕ, γ ^ t * (stepPMF P ν₀ (extractedPolicy μ) t sa).toReal := by
    intro sa
    nth_rw 1 [← occupancyMeasure_extractedPolicy P ν₀ hγ₀ hγ₁ hμ.1]
    rw [occupancyMeasure_apply_eq_tsum]
  have hsumm (sa : S × A) :
      Summable fun t : ℕ ↦ γ ^ t * (stepPMF P ν₀ (extractedPolicy μ) t sa).toReal :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (pow_nonneg hγ₀ k) ENNReal.toReal_nonneg)
      (fun k ↦ mul_le_of_le_one_right (pow_nonneg hγ₀ k)
        (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)))
      (summable_geometric_of_lt_one hγ₀ hγ₁)
  have hstep_imp_μ {t : ℕ} {sa : S × A}
      (hpos : 0 < γ ^ t * (stepPMF P ν₀ (extractedPolicy μ) t sa).toReal) : 0 < μ sa := by
    rw [hμ_tsum]
    exact mul_pos (sub_pos.2 hγ₁) (hpos.trans_le ((hsumm sa).le_tsum t fun k _ ↦
      mul_nonneg (pow_nonneg hγ₀ k) ENNReal.toReal_nonneg))
  have hstep_pos : ∀ (t : ℕ) (s : S) (a : A),
      0 < γ ^ t * (stepPMF P ν₀ (extractedPolicy μ) t (s, a)).toReal → 0 < μStar (s, a) := by
    intro t
    induction t with
    | zero =>
      intro s a hpos
      have hμ_pos := hstep_imp_μ hpos
      rw [pow_zero, one_mul, stepPMF_zero_apply, ENNReal.toReal_mul] at hpos
      have hν_pos : 0 < (ν₀ s).toReal := pos_of_mul_pos_left hpos ENNReal.toReal_nonneg
      have hsStar_pos : 0 < stateSum μStar s := by
        have hflow := hμStar.1.1.2 s
        rw [inner_flowCol_eq, ← stateSum_apply] at hflow
        have hnn : 0 ≤ ∑ s' : S, ∑ a' : A, μStar (s', a') * (P s' a' s).toReal :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (hμStar.1.1.1 _) ENNReal.toReal_nonneg
        have h1 : 0 < (1 - γ) * (ν₀ s).toReal := mul_pos (sub_pos.2 hγ₁) hν_pos
        linarith [mul_nonneg hγ₀ hnn]
      exact pos_of_stateSum_pos_of_pos_rlSet P ν₀ γ Ψ b hβ r hμStar hμ hsStar_pos hμ_pos
    | succ t ih =>
      intro s a hpos
      have hμ_pos := hstep_imp_μ hpos
      have hγ_pos : 0 < γ := by
        rcases eq_or_lt_of_le hγ₀ with rfl | hlt
        · simp at hpos
        · exact hlt
      have hstep_ne : stepPMF P ν₀ (extractedPolicy μ) (t + 1) (s, a) ≠ 0 := by
        intro hz; rw [hz, ENNReal.toReal_zero, mul_zero] at hpos; exact lt_irrefl 0 hpos
      rw [stepPMF_succ_apply] at hstep_ne
      obtain ⟨sa', _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hstep_ne
      have hprev_ne : stepPMF P ν₀ (extractedPolicy μ) t sa' ≠ 0 :=
        left_ne_zero_of_mul (left_ne_zero_of_mul hterm)
      have hP_ne : P sa'.1 sa'.2 s ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hterm)
      have hprev_pos : 0 < γ ^ t * (stepPMF P ν₀ (extractedPolicy μ) t sa').toReal :=
        mul_pos (pow_pos hγ_pos t) (ENNReal.toReal_pos hprev_ne (PMF.apply_ne_top _ _))
      have hμStar_prev : 0 < μStar sa' := ih sa'.1 sa'.2 hprev_pos
      have hP_pos : 0 < (P sa'.1 sa'.2 s).toReal :=
        ENNReal.toReal_pos hP_ne (PMF.apply_ne_top _ _)
      have hsStar_pos : 0 < stateSum μStar s := by
        have hflow := hμStar.1.1.2 s
        rw [inner_flowCol_eq, ← stateSum_apply] at hflow
        have hle_sum : μStar (sa'.1, sa'.2) * (P sa'.1 sa'.2 s).toReal ≤
            ∑ s' : S, ∑ a' : A, μStar (s', a') * (P s' a' s).toReal :=
          (Finset.single_le_sum (f := fun a' ↦ μStar (sa'.1, a') * (P sa'.1 a' s).toReal)
            (fun a' _ ↦ mul_nonneg (hμStar.1.1.1 (sa'.1, a')) ENNReal.toReal_nonneg)
            (Finset.mem_univ sa'.2)).trans
            (Finset.single_le_sum (f := fun s' ↦ ∑ a' : A, μStar (s', a') * (P s' a' s).toReal)
              (fun s' _ ↦ Finset.sum_nonneg fun a' _ ↦
                mul_nonneg (hμStar.1.1.1 (s', a')) ENNReal.toReal_nonneg)
              (Finset.mem_univ sa'.1))
        have hle_mul := mul_le_mul_of_nonneg_left hle_sum hγ₀
        have hterm_pos : 0 < γ * (μStar sa' * (P sa'.1 sa'.2 s).toReal) :=
          mul_pos hγ_pos (mul_pos hμStar_prev hP_pos)
        have hν_nn : 0 ≤ (1 - γ) * (ν₀ s).toReal :=
          mul_nonneg (sub_pos.2 hγ₁).le ENNReal.toReal_nonneg
        linarith
      exact pos_of_stateSum_pos_of_pos_rlSet P ν₀ γ Ψ b hβ r hμStar hμ hsStar_pos hμ_pos
  intro s a hμ_pos
  have htsum_pos : 0 < ∑' t : ℕ, γ ^ t * (stepPMF P ν₀ (extractedPolicy μ) t (s, a)).toReal := by
    have h1 := hμ_pos; rw [hμ_tsum (s, a)] at h1; exact pos_of_mul_pos_right h1 (sub_pos.2 hγ₁).le
  by_contra hnot
  have hz : ∀ t : ℕ, γ ^ t * (stepPMF P ν₀ (extractedPolicy μ) t (s, a)).toReal = 0 := fun t ↦
    le_antisymm (by by_contra hgt; push Not at hgt; exact hnot (hstep_pos t s a hgt))
      (mul_nonneg (pow_nonneg hγ₀ t) ENNReal.toReal_nonneg)
  simp [hz] at htsum_pos

/-- **Constrained soft suboptimality inequality** on $\mathcal{F}$: for $\beta > 0$, support
inclusion holds wherever $\boldsymbol{\mu}(s, a) > 0$, and KL suboptimality holds as $\le$. -/
theorem soft_suboptimality_constrained [Fintype S] [Fintype A] [Nonempty A] {K : Type*}
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) {β : ℝ} (hβ : 0 < β)
    (r : EuclideanSpace ℝ (S × A)) {μStar μ : EuclideanSpace ℝ (S × A)}
    (hμStar : μStar ∈ rlSet P ν₀ γ Ψ b (entropyReg β) r) (hμ : μ ∈ feasibleSet P ν₀ γ Ψ b) :
    (∀ s : S, ∀ a : A, 0 < μ (s, a) → 0 < (extractedPolicy μStar s a).toReal) ∧
      β * ∑ s : S, stateSum μ s * klDivPMF (extractedPolicy μ s) (extractedPolicy μStar s) ≤
        cmdpObj (entropyReg β) μStar r - cmdpObj (entropyReg β) μ r := by
  have hsupp : ∀ s : S, ∀ a : A, 0 < μ (s, a) → 0 < μStar (s, a) :=
    pos_of_pos_rlSet_entropyReg P ν₀ hγ₀ hγ₁ Ψ b hβ r hμStar hμ
  have hpos : ∀ s : S, ∀ a : A, 0 < μ (s, a) → 0 < (extractedPolicy μStar s a).toReal :=
    fun s a hμsa ↦ by
      have hstar_sa := hsupp s a hμsa
      have hsStar : 0 < stateSum μStar s :=
        hstar_sa.trans_le (Finset.single_le_sum (fun a' _ ↦ hμStar.1.1.1 (s, a'))
          (Finset.mem_univ a))
      rw [toReal_extractedPolicy_of_nonneg hμStar.1.1.1 s a, ite_eq_left hsStar]
      exact div_pos hstar_sa hsStar
  let U : S → A → ℝ → ℝ := fun s a t ↦
    if 0 < stateSum μ s then
      if 0 < μStar (s, a) then
        (μ (s, a) - μStar (s, a)) * Real.log (μStar (s, a) / stateSum μStar s) +
          ((1 - t) * μStar (s, a) + t * μ (s, a)) *
            (μ (s, a) * stateSum μStar s - stateSum μ s * μStar (s, a)) /
            (((1 - t) * stateSum μStar s + t * stateSum μ s) * μStar (s, a))
      else 0
    else -(μStar (s, a) * Real.log (μStar (s, a) / stateSum μStar s))
  have hstate_le : ∀ s : S, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (∑ a : A, (((1 - t) • μStar + t • μ) (s, a) *
          Real.log (((1 - t) • μStar + t • μ) (s, a) / stateSum ((1 - t) • μStar + t • μ) s) -
          μStar (s, a) * Real.log (μStar (s, a) / stateSum μStar s))) / t ≤
        ∑ a : A, U s a t := fun s t ht ↦ by
    by_cases hs : 0 < stateSum μ s
    · obtain ⟨a₀, ha₀⟩ : ∃ a : A, 0 < μ (s, a) := by_contra fun hnot ↦ by
        push Not at hnot; rw [stateSum_apply] at hs
        linarith [Finset.sum_nonpos (s := Finset.univ) fun a _ ↦ hnot a]
      have hu : 0 < stateSum μStar s :=
        (hsupp s a₀ ha₀).trans_le (Finset.single_le_sum (fun a' _ ↦ hμStar.1.1.1 (s, a'))
          (Finset.mem_univ a₀))
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      by_cases hx : 0 < μStar (s, a)
      · have hle := entropy_term_div_le hx (hμ.1.1 (s, a)) hu hs.le ht.1 ht.2
        dsimp only [U]
        rw [ite_eq_left hs, ite_eq_left hx, stateSum_comb]
        simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hle
      · have hx0 : μStar (s, a) = 0 := le_antisymm (not_lt.1 hx) (hμStar.1.1.1 (s, a))
        have hy0 : μ (s, a) = 0 := le_antisymm
          (by by_contra hgt; push Not at hgt; exact hx (hsupp s a hgt)) (hμ.1.1 (s, a))
        dsimp only [U]; rw [ite_eq_left hs, ite_eq_right hx]
        simp [hx0, hy0]
    · have hzero_a : ∀ a : A, μ (s, a) = 0 :=
        fun a ↦ coord_eq_zero_of_stateSum_nonpos hμ.1.1 hs a
      have hterm : ∀ a : A,
          ((1 - t) • μStar + t • μ) (s, a) *
              Real.log (((1 - t) • μStar + t • μ) (s, a) /
                stateSum ((1 - t) • μStar + t • μ) s) -
            μStar (s, a) * Real.log (μStar (s, a) / stateSum μStar s) =
          t * -(μStar (s, a) * Real.log (μStar (s, a) / stateSum μStar s)) := fun a ↦ by
        have hmu_eq : ((1 - t) • μStar + t • μ) (s, a) = (1 - t) * μStar (s, a) := by
          simp [hzero_a a]
        have hs0 : stateSum μ s = 0 :=
          le_antisymm (not_lt.1 hs) (Finset.sum_nonneg fun a' _ ↦ hμ.1.1 (s, a'))
        have hsum_eq : stateSum ((1 - t) • μStar + t • μ) s = (1 - t) * stateSum μStar s := by
          rw [stateSum_comb, hs0, mul_zero, add_zero]
        have hdiv : (1 - t) * μStar (s, a) / ((1 - t) * stateSum μStar s) =
            μStar (s, a) / stateSum μStar s :=
          mul_div_mul_left _ _ (sub_ne_zero.2 ht.2.ne')
        rw [hmu_eq, hsum_eq, hdiv]; ring
      simp_rw [hterm, ← Finset.mul_sum, mul_div_cancel_left₀ _ ht.1.ne']
      dsimp only [U]
      simp_rw [ite_eq_right hs]
      exact le_rfl
  have hU_tend : ∀ s : S, Tendsto (fun t ↦ ∑ a : A, U s a t) (𝓝[>] (0 : ℝ))
      (𝓝 (∑ a : A, (μ (s, a) - μStar (s, a)) * Real.log (μStar (s, a) / stateSum μStar s))) :=
    fun s ↦ by
      by_cases hs : 0 < stateSum μ s
      · obtain ⟨a₀, ha₀⟩ : ∃ a : A, 0 < μ (s, a) := by_contra fun hnot ↦ by
          push Not at hnot; rw [stateSum_apply] at hs
          linarith [Finset.sum_nonpos (s := Finset.univ) fun a _ ↦ hnot a]
        have hu : 0 < stateSum μStar s :=
          (hsupp s a₀ ha₀).trans_le (Finset.single_le_sum (fun a' _ ↦ hμStar.1.1.1 (s, a'))
            (Finset.mem_univ a₀))
        have hsum_lim : ∑ a : A, (if 0 < μStar (s, a) then
            (μ (s, a) - μStar (s, a)) * Real.log (μStar (s, a) / stateSum μStar s) +
              (μ (s, a) - (stateSum μ s / stateSum μStar s) * μStar (s, a)) else 0) =
            ∑ a : A, (μ (s, a) - μStar (s, a)) * Real.log (μStar (s, a) / stateSum μStar s) := by
          have hzero_iff : ∑ a : A, (if 0 < μStar (s, a) then
              μ (s, a) - (stateSum μ s / stateSum μStar s) * μStar (s, a) else 0) = 0 := by
            have heq : ∀ a : A, (if 0 < μStar (s, a) then
                μ (s, a) - (stateSum μ s / stateSum μStar s) * μStar (s, a) else 0) =
                μ (s, a) - (stateSum μ s / stateSum μStar s) * μStar (s, a) := fun a ↦ by
              split_ifs with hx
              · rfl
              · have hx0 : μStar (s, a) = 0 := le_antisymm (not_lt.1 hx) (hμStar.1.1.1 (s, a))
                have hy0 : μ (s, a) = 0 := le_antisymm
                  (by by_contra hgt; push Not at hgt; exact hx (hsupp s a hgt)) (hμ.1.1 (s, a))
                simp [hx0, hy0]
            simp_rw [heq, Finset.sum_sub_distrib, ← Finset.mul_sum, ← stateSum_apply]
            rw [div_mul_cancel₀ _ hu.ne', sub_self]
          have hzero_log : ∀ a : A, (if 0 < μStar (s, a) then
              (μ (s, a) - μStar (s, a)) * Real.log (μStar (s, a) / stateSum μStar s) else 0) =
              (μ (s, a) - μStar (s, a)) * Real.log (μStar (s, a) / stateSum μStar s) := fun a ↦ by
            split_ifs with hx
            · rfl
            · have hx0 : μStar (s, a) = 0 := le_antisymm (not_lt.1 hx) (hμStar.1.1.1 (s, a))
              have hy0 : μ (s, a) = 0 := le_antisymm
                (by by_contra hgt; push Not at hgt; exact hx (hsupp s a hgt)) (hμ.1.1 (s, a))
              simp [hx0, hy0]
          calc ∑ a : A, (if 0 < μStar (s, a) then
                  (μ (s, a) - μStar (s, a)) * Real.log (μStar (s, a) / stateSum μStar s) +
                    (μ (s, a) - (stateSum μ s / stateSum μStar s) * μStar (s, a)) else 0)
            _ = ∑ a : A, ((if 0 < μStar (s, a) then
                  (μ (s, a) - μStar (s, a)) * Real.log (μStar (s, a) / stateSum μStar s) else 0) +
                  (if 0 < μStar (s, a) then
                    μ (s, a) - (stateSum μ s / stateSum μStar s) * μStar (s, a) else 0)) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_; split_ifs <;> ring
            _ = (∑ a : A, (μ (s, a) - μStar (s, a)) *
                  Real.log (μStar (s, a) / stateSum μStar s)) + 0 := by
              rw [Finset.sum_add_distrib, Finset.sum_congr rfl fun a _ ↦ hzero_log a, hzero_iff]
            _ = _ := add_zero _
        rw [← hsum_lim]
        refine tendsto_finsetSum _ fun a _ ↦ ?_
        by_cases hx : 0 < μStar (s, a)
        · simp only [U, ite_eq_left hs, ite_eq_left hx]
          have hcont : ContinuousAt (fun t : ℝ ↦
              (μ (s, a) - μStar (s, a)) * Real.log (μStar (s, a) / stateSum μStar s) +
                ((1 - t) * μStar (s, a) + t * μ (s, a)) *
                  (μ (s, a) * stateSum μStar s - stateSum μ s * μStar (s, a)) /
                  (((1 - t) * stateSum μStar s + t * stateSum μ s) * μStar (s, a))) 0 :=
            ContinuousAt.add continuousAt_const (ContinuousAt.div (by fun_prop) (by fun_prop)
              (by simp only [sub_zero, one_mul, zero_mul, add_zero]
                  exact mul_ne_zero hu.ne' hx.ne'))
          refine hcont.continuousWithinAt.tendsto.trans_eq (congr_arg 𝓝 ?_)
          simp only [sub_zero, one_mul, zero_mul, add_zero]
          field_simp [hu.ne', hx.ne']
        · simp only [U, ite_eq_left hs, ite_eq_right hx]; exact tendsto_const_nhds
      · have hzero_a : ∀ a : A, μ (s, a) = 0 :=
          fun a ↦ coord_eq_zero_of_stateSum_nonpos hμ.1.1 hs a
        have heq : (∑ a : A, -(μStar (s, a) * Real.log (μStar (s, a) / stateSum μStar s))) =
            ∑ a : A, (μ (s, a) - μStar (s, a)) * Real.log (μStar (s, a) / stateSum μStar s) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [hzero_a a, zero_sub, neg_mul]
        simp_rw [U, ite_eq_right hs, heq]
        exact tendsto_const_nhds
  have hip_le : ⟪r, μ - μStar⟫_ℝ ≤
      β * ∑ s : S, ∑ a : A, (μ (s, a) - μStar (s, a)) *
        Real.log (μStar (s, a) / stateSum μStar s) := by
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        ⟪r, μ - μStar⟫_ℝ ≤ β * ∑ s : S, ∑ a : A, U s a t := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hμt_F : (1 - t) • μStar + t • μ ∈ feasibleSet P ν₀ γ Ψ b :=
        convex_feasibleSet P ν₀ γ Ψ b hμStar.1 hμ (sub_nonneg.2 ht.2.le) ht.1.le
          (sub_add_cancel 1 t)
      have hopt := hμStar.2 hμt_F
      dsimp only [Set.mem_ofPred_eq] at hopt
      simp only [cmdpObj_apply, inner_add_right, real_inner_smul_right] at hopt
      have hge_ent : ⟪r, μ - μStar⟫_ℝ ≤
          (entropyReg β ((1 - t) • μStar + t • μ) - entropyReg β μStar) / t := by
        rw [le_div_iff₀ ht.1, inner_sub_right]; linarith
      have hle_ent : (entropyReg β ((1 - t) • μStar + t • μ) - entropyReg β μStar) / t ≤
          β * ∑ s : S, ∑ a : A, U s a t := by
        rw [entropyReg_eq_sum_mul_log_div β hμt_F.1.1,
          entropyReg_eq_sum_mul_log_div β hμStar.1.1.1, Fintype.sum_prod_type,
          Fintype.sum_prod_type, ← mul_sub, ← Finset.sum_sub_distrib, mul_div_assoc]
        dsimp only
        refine mul_le_mul_of_nonneg_left ?_ hβ.le
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun s _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        exact hstate_le s t ht
      exact hge_ent.trans hle_ent
    exact ge_of_tendsto ((tendsto_finsetSum _ fun s _ ↦ hU_tend s).const_mul β) hev
  have hobj_ge : β * ∑ s : S, ∑ a : A,
      (μ (s, a) * Real.log (μ (s, a) / stateSum μ s) -
        μ (s, a) * Real.log (μStar (s, a) / stateSum μStar s)) ≤
      cmdpObj (entropyReg β) μStar r - cmdpObj (entropyReg β) μ r := by
    rw [cmdpObj_apply, cmdpObj_apply, entropyReg_eq_sum_mul_log_div β hμStar.1.1.1,
      entropyReg_eq_sum_mul_log_div β hμ.1.1, Fintype.sum_prod_type, Fintype.sum_prod_type]
    dsimp only
    have hip_eq : ⟪r, μStar⟫_ℝ - ⟪r, μ⟫_ℝ = -⟪r, μ - μStar⟫_ℝ := by
      rw [inner_sub_right]; ring
    have hsum_eq : ∑ s : S, ∑ a : A,
        (μ (s, a) * Real.log (μ (s, a) / stateSum μ s) -
          μ (s, a) * Real.log (μStar (s, a) / stateSum μStar s)) =
        (∑ s : S, ∑ a : A, μ (s, a) * Real.log (μ (s, a) / stateSum μ s)) -
          (∑ s : S, ∑ a : A, μStar (s, a) * Real.log (μStar (s, a) / stateSum μStar s)) -
          (∑ s : S, ∑ a : A, (μ (s, a) - μStar (s, a)) *
            Real.log (μStar (s, a) / stateSum μStar s)) := by
      simp_rw [sub_mul, ← Finset.sum_sub_distrib]; congr 1 with s; congr 1 with a; ring
    have hbeta_sum := congr_arg (β * ·) hsum_eq
    simp only [mul_sub] at hbeta_sum
    linarith [hip_eq, hbeta_sum, hip_le]
  refine ⟨hpos, ?_⟩
  refine le_trans (le_of_eq ?_) hobj_ge
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : 0 < stateSum μ s
  · rw [klDivPMF_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : μ (s, a) = 0
    · have hπ0 : (extractedPolicy μ s a).toReal = 0 := by
        rw [toReal_extractedPolicy_of_nonneg hμ.1.1 s a, ite_eq_left hs, ha, zero_div]
      simp [ha, hπ0]
    · have ha_pos : 0 < μ (s, a) := lt_of_le_of_ne (hμ.1.1 (s, a)) (Ne.symm ha)
      have hstar_pos := hsupp s a ha_pos
      have hsStar : 0 < stateSum μStar s :=
        hstar_pos.trans_le (Finset.single_le_sum (fun a' _ ↦ hμStar.1.1.1 (s, a'))
          (Finset.mem_univ a))
      have hπ : (extractedPolicy μ s a).toReal = μ (s, a) / stateSum μ s := by
        rw [toReal_extractedPolicy_of_nonneg hμ.1.1 s a, ite_eq_left hs]
      have hπStar : (extractedPolicy μStar s a).toReal = μStar (s, a) / stateSum μStar s := by
        rw [toReal_extractedPolicy_of_nonneg hμStar.1.1.1 s a, ite_eq_left hsStar]
      rw [hπ, hπStar, Real.log_div (div_pos ha_pos hs).ne' (div_pos hstar_pos hsStar).ne',
        ← mul_assoc, mul_div_cancel₀ _ hs.ne', mul_sub]
  · have hzero_a : ∀ a : A, μ (s, a) = 0 :=
      fun a ↦ coord_eq_zero_of_stateSum_nonpos hμ.1.1 hs a
    simp [stateSum_apply, hzero_a]

/-- **Counterexample for constrained soft-suboptimality equality**: with $\beta = 1$,
$\mathbf{r} = (0, 2)$, $\mathbf{\Psi} = (0, 1)$, $b = 3/4$, `HasStrictSlater` holds yet $<$. -/
theorem exists_soft_suboptimality_constrained_strict_lt :
    ∃ (P : Unit → Fin 2 → PMF Unit) (ν₀ : PMF Unit) (γ : ℝ)
      (Ψ : Unit → EuclideanSpace ℝ (Unit × Fin 2)) (b : Unit → ℝ) (β : ℝ)
      (r μStar μ : EuclideanSpace ℝ (Unit × Fin 2)),
      0 ≤ γ ∧ γ < 1 ∧ 0 < β ∧ HasStrictSlater P ν₀ γ Ψ b ∧
        μStar ∈ rlSet P ν₀ γ Ψ b (entropyReg β) r ∧ μ ∈ feasibleSet P ν₀ γ Ψ b ∧
        β * ∑ s : Unit, stateSum μ s * klDivPMF (extractedPolicy μ s) (extractedPolicy μStar s) <
          cmdpObj (entropyReg β) μStar r - cmdpObj (entropyReg β) μ r := by
  let P : Unit → Fin 2 → PMF Unit := fun _ _ ↦ PMF.pure (); let ν₀ : PMF Unit := PMF.pure ()
  let γ : ℝ := 1 / 2; let e0 : EuclideanSpace ℝ (Unit × Fin 2) := basisVec ((), 0)
  let e1 : EuclideanSpace ℝ (Unit × Fin 2) := basisVec ((), 1); let Ψ : Unit → _ := fun _ ↦ e1
  let b : Unit → ℝ := fun _ ↦ 3 / 4; let r := (2 : ℝ) • e1
  let μStar := (1 / 4 : ℝ) • e0 + (3 / 4 : ℝ) • e1; let μ := (1 / 2 : ℝ) • e0 + (1 / 2 : ℝ) • e1
  have hmem_M := unit_two_bellmanFlowSet_iff (by norm_num : γ < 1)
  have hμStar_c : μStar ((), 0) = 1 / 4 ∧ μStar ((), 1) = 3 / 4 := by
    simp [μStar, e0, e1, basisVec_apply]
  have hμ_c : μ ((), 0) = 1 / 2 ∧ μ ((), 1) = 1 / 2 := by simp [μ, e0, e1, basisVec_apply]
  have hμStar_F : μStar ∈ feasibleSet P ν₀ γ Ψ b :=
    ⟨(hmem_M μStar).2 (by simp [hμStar_c]; norm_num),
      fun ⟨⟩ ↦ by simp [Ψ, b, e1, inner_basisVec_left, hμStar_c]⟩
  have hμ_F : μ ∈ feasibleSet P ν₀ γ Ψ b := ⟨(hmem_M μ).2 (by simp [hμ_c]; norm_num),
    fun ⟨⟩ ↦ by simp [Ψ, b, e1, inner_basisVec_left, hμ_c]; norm_num⟩
  have hslater : HasStrictSlater P ν₀ γ Ψ b := ⟨μ, hμ_F, fun ⟨⟨⟩, a⟩ ↦ by
    fin_cases a <;> simp [hμ_c], fun ⟨⟩ ↦ by simp [Ψ, b, e1, inner_basisVec_left, hμ_c]; norm_num⟩
  have hent_eq ν (hν : ν ∈ bellmanFlowSet P ν₀ γ) :
      entropyReg 1 ν = ν ((), 0) * Real.log (ν ((), 0)) + ν ((), 1) * Real.log (ν ((), 1)) := by
    rw [entropyReg_eq_sum_mul_log_div 1 hν.1, one_mul, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, ((hmem_M ν).1 hν).2.2]
  have hkl_id ν (hν : ν ∈ bellmanFlowSet P ν₀ γ) :
      cmdpObj (entropyReg 1) μStar r - cmdpObj (entropyReg 1) ν r =
        klDivPMF (extractedPolicy ν ()) (extractedPolicy μStar ()) +
          (2 - Real.log 3) * (3 / 4 - ν ((), 1)) := by
    have hmul_div (x c : ℝ) (hc : 0 < c) : x * Real.log (x / c) = x * Real.log x - x * Real.log c :=
      by by_cases hx : x = 0 <;> [simp [hx]; (rw [Real.log_div hx hc.ne']; ring)]
    have hnu0 : ν ((), 0) = 1 - ν ((), 1) := by linarith [((hmem_M ν).1 hν).2.2]
    rw [cmdpObj_apply, cmdpObj_apply, hent_eq ν hν, hent_eq μStar hμStar_F.1, klDivPMF_def,
      Fin.sum_univ_two]
    simp only [r, real_inner_smul_left, e1, inner_basisVec_left, hμStar_c.1, hμStar_c.2,
      unit_two_toReal_extractedPolicy (by norm_num : γ < 1) hν,
      unit_two_toReal_extractedPolicy (by norm_num : γ < 1) hμStar_F.1]
    rw [hmul_div _ (1 / 4) (by norm_num), hmul_div _ (3 / 4) (by norm_num), one_div, Real.log_inv,
      Real.log_div (by norm_num) (by norm_num), hnu0]; ring
  have hlog3_lt2 : Real.log 3 < 2 := (Real.log_lt_iff_lt_exp (by norm_num)).2 <| by
    rw [(by norm_num : (2 : ℝ) = 1 + 1), Real.exp_add]; nlinarith [Real.exp_one_gt_d9]
  have hμStar_rl : μStar ∈ rlSet P ν₀ γ Ψ b (entropyReg 1) r := ⟨hμStar_F, fun ν hν ↦ by
    dsimp only [Set.mem_ofPred_eq]
    have hkl_nn := klDivPMF_nonneg (p := extractedPolicy ν ()) (q := extractedPolicy μStar ())
      fun a _ h0 ↦ absurd (congrArg ENNReal.toReal h0) <| by
        rw [unit_two_toReal_extractedPolicy (by norm_num : γ < 1) hμStar_F.1]
        fin_cases a <;> simp [hμStar_c]
    have hcost : ν ((), 1) ≤ 3 / 4 := by simpa [Ψ, b, e1, inner_basisVec_left] using hν.2 ()
    linarith [hkl_id ν hν.1, mul_nonneg (by linarith : 0 ≤ 2 - Real.log 3) (sub_nonneg.2 hcost)]⟩
  refine ⟨P, ν₀, γ, Ψ, b, 1, r, μStar, μ, by norm_num, by norm_num, by norm_num, hslater,
    hμStar_rl, hμ_F, ?_⟩
  simp only [one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
    stateSum_apply, Fin.sum_univ_two, hμ_c.1, hμ_c.2]
  nlinarith [hkl_id μ hμ_F.1, hlog3_lt2, hμ_c.2]

end SoftSuboptimality

/-! ### Steps 2–3 and Finite-Sample Complexity Theorem -/

section SampleComplexityTheorem
variable {S A D : Type*}

/-- $L$-strong convexity of `f` on `s` with respect to an arbitrary seminorm `N` on `E`. -/
def SeminormStrongConvexOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Set E) (N : Seminorm ℝ E) (L : ℝ) (f : E → ℝ) : Prop :=
  Convex ℝ s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
    f (a • x + b • y) ≤ a * f x + b * f y - a * b * (L / 2 * (N (x - y)) ^ 2)

/-- Definitional unfolding of `SeminormStrongConvexOn`. -/
lemma seminormStrongConvexOn_def {E : Type*} [AddCommGroup E] [Module ℝ E] (s : Set E)
    (N : Seminorm ℝ E) (L : ℝ) (f : E → ℝ) :
    SeminormStrongConvexOn s N L f = (Convex ℝ s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄,
      0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • x + b • y) ≤ a * f x + b * f y - a * b * (L / 2 * (N (x - y)) ^ 2)) := rfl

/-- Characterization of `SeminormStrongConvexOn`. -/
@[simp, grind =] lemma seminormStrongConvexOn_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Set E) (N : Seminorm ℝ E) (L : ℝ) (f : E → ℝ) :
    SeminormStrongConvexOn s N L f ↔ Convex ℝ s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃a b : ℝ⦄,
      0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • x + b • y) ≤ a * f x + b * f y - a * b * (L / 2 * (N (x - y)) ^ 2) := Iff.rfl

/-- Mathlib's `StrongConvexOn` is `SeminormStrongConvexOn` for `normSeminorm ℝ E`. -/
lemma StrongConvexOn.seminormStrongConvexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {L : ℝ} {f : E → ℝ} (hf : StrongConvexOn s L f) :
    SeminormStrongConvexOn s (normSeminorm ℝ E) L f :=
  ⟨hf.1, fun _ hx _ hy _ _ ha hb hab ↦ by simpa [coe_normSeminorm] using hf.2 hx hy ha hb hab⟩

/-- **Deterministic saddle-point suboptimality**: uniform $\varepsilon/2$ objective error implies
$\varepsilon$-suboptimality of saddle points. -/
theorem value_diff_le_of_isSaddlePointOn [Fintype S] [Fintype A]
    {F R : Set (EuclideanSpace ℝ (S × A))} {f : EuclideanSpace ℝ (S × A) → ℝ}
    {μE μHat μHatE rE rHat : EuclideanSpace ℝ (S × A)} {ε : ℝ}
    (hrE : rE ∈ R) (hμE : μE ∈ F) (hrHat : rHat ∈ R) (hμHat : μHat ∈ F)
    (hsadE : IsSaddlePointOn R F (fun r μ ↦ ⟪r, μ - μE⟫_ℝ - f μ) rE μE)
    (hsadHat : IsSaddlePointOn R F (fun r μ ↦ ⟪r, μ - μHatE⟫_ℝ - f μ) rHat μHat)
    (hunif : ∀ r ∈ R, |⟪r, μHatE - μE⟫_ℝ| ≤ ε / 2) :
    cmdpObj f μE rE - cmdpObj f μHat rE ≤ ε ∧ cmdpObj f μHat rHat - cmdpObj f μE rHat ≤ ε := by
  have h1 := hsadE rHat hrHat μE hμE; have h2 := hsadHat rHat hrHat μE hμE
  have h3 := hsadHat rE hrE μHat hμHat; have h4 := hsadE rE hrE μHat hμHat
  obtain ⟨ha1, ha2⟩ := abs_le.1 (hunif rE hrE); obtain ⟨hb1, hb2⟩ := abs_le.1 (hunif rHat hrHat)
  dsimp only at h1 h2 h3 h4; simp only [cmdpObj_apply, inner_sub_right] at *
  exact ⟨by linarith, by linarith⟩

/-- Under strict convexity of $f$ on $\mathcal{F}$, any pair $\hat{\mathbf{r}} \in
\mathsf{IRL}(\hat{\boldsymbol{\mu}}^E)$ and $\hat{\boldsymbol{\mu}} \in
\mathsf{RL}(\hat{\mathbf{r}})$ is a saddle point of $\hat{L}$. -/
theorem isSaddlePointOn_of_strictConvexOn_irlSet [Fintype S] [Fintype A] {K : Type*}
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₁ : γ < 1)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ)
    {R : Set (EuclideanSpace ℝ (S × A))} (hR_ne : R.Nonempty) (hR_conv : Convex ℝ R)
    (hR_comp : IsCompact R) {f : EuclideanSpace ℝ (S × A) → ℝ}
    (hf_sc : StrictConvexOn ℝ (feasibleSet P ν₀ γ Ψ b) f)
    (hf_cont : ContinuousOn f (feasibleSet P ν₀ γ Ψ b))
    {μHatE rHat μHat : EuclideanSpace ℝ (S × A)} (hrHat : rHat ∈ irlSet P ν₀ γ Ψ b f R μHatE)
    (hμHat : μHat ∈ rlSet P ν₀ γ Ψ b f rHat) :
    IsSaddlePointOn R (feasibleSet P ν₀ γ Ψ b) (fun r μ ↦ ⟪r, μ - μHatE⟫_ℝ - f μ) rHat μHat := by
  let F := feasibleSet P ν₀ γ Ψ b
  obtain ⟨r₀, hr₀, μ₀, hμ₀, hsad₀⟩ := exists_isSaddlePointOn_irlGap P ν₀ hγ₁ Ψ b ⟨μHat, hμHat.1⟩
    hR_ne hR_conv hR_comp hf_sc.convexOn hf_cont μHatE
  have hmax_hat {μ} (hμ : μ ∈ F) : ⟪rHat, μ - μHatE⟫_ℝ - f μ ≤ ⟪rHat, μHat - μHatE⟫_ℝ - f μHat := by
    have h := hμHat.2 hμ; dsimp only [Set.mem_ofPred_eq] at h; simp only [cmdpObj_apply] at h
    rw [inner_sub_right, inner_sub_right]; linarith
  have hval_r₀ : irlGapObj F f μHatE r₀ = ⟪r₀, μ₀ - μHatE⟫_ℝ - f μ₀ := irlGapObj_def F f μHatE r₀ ▸
    IsGreatest.csSup_eq ⟨⟨μ₀, hμ₀, rfl⟩, fun _ ⟨μ, hμ, h⟩ ↦ h ▸ hsad₀ r₀ hr₀ μ hμ⟩
  have hval_rHat : irlGapObj F f μHatE rHat = ⟪rHat, μHat - μHatE⟫_ℝ - f μHat :=
    irlGapObj_def F f μHatE rHat ▸
      IsGreatest.csSup_eq ⟨⟨μHat, hμHat.1, rfl⟩, fun _ ⟨μ, hμ, h⟩ ↦ h ▸ hmax_hat hμ⟩
  have hle_min := hrHat.2 hr₀; have hle_sad := hsad₀ rHat hrHat.1 μ₀ hμ₀
  dsimp only [Set.mem_ofPred_eq] at hle_min hle_sad
  have heq_obj : cmdpObj f μ₀ rHat = cmdpObj f μHat rHat := by
    simp only [cmdpObj_apply]; simp only [inner_sub_right] at *; linarith [hmax_hat hμ₀]
  have huniq : μHat = μ₀ := subsingleton_rlSet_of_strictConvexOn P ν₀ γ Ψ b hf_sc rHat hμHat
    ⟨hμ₀, fun ν hν ↦ (hμHat.2 hν).trans_eq heq_obj.symm⟩
  intro r hr μ hμ; have h2 := hsad₀ r hr μ₀ hμ₀; dsimp only at h2 ⊢
  rw [huniq]; linarith [hmax_hat hμ]

/-- **Seminorm quadratic growth for CMDP maximizers**: for $L$-strongly convex $f$ ($L > 0$) with
respect to seminorm $N$, $J(\boldsymbol{\mu}^*, \mathbf{r}) - J(\boldsymbol{\mu}, \mathbf{r})
\le \varepsilon$ implies $N(\boldsymbol{\mu} - \boldsymbol{\mu}^*) \le \sqrt{2\varepsilon / L}$. -/
theorem seminorm_sub_le_sqrt_of_seminormStrongConvexOn [Fintype S] [Fintype A]
    {F : Set (EuclideanSpace ℝ (S × A))} {N : Seminorm ℝ (EuclideanSpace ℝ (S × A))}
    {L : ℝ} (hL : 0 < L) {f : EuclideanSpace ℝ (S × A) → ℝ}
    (hf : SeminormStrongConvexOn F N L f) (r : EuclideanSpace ℝ (S × A))
    {μStar μ : EuclideanSpace ℝ (S × A)} (hμStar : μStar ∈ F) (hμ : μ ∈ F)
    (hmax : IsMaxOn (fun ν ↦ cmdpObj f ν r) F μStar) {ε : ℝ}
    (hle : cmdpObj f μStar r - cmdpObj f μ r ≤ ε) :
    N (μ - μStar) ≤ Real.sqrt (2 * ε / L) := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (1 - t) * (L / 2 * (N (μ - μStar)) ^ 2) ≤
      cmdpObj f μStar r - cmdpObj f μ r := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hopt := hmax (hf.1 hμStar hμ (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t))
    have hcx := hf.2 hμStar hμ (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [← neg_sub μ μStar, map_neg_eq_map] at hcx; dsimp only [Set.mem_ofPred_eq] at hopt
    simp only [cmdpObj_apply, inner_add_right, real_inner_smul_right] at hopt ⊢
    exact le_of_mul_le_mul_left (by nlinarith) ht.1
  have hquad : L / 2 * (N (μ - μStar)) ^ 2 ≤ cmdpObj f μStar r - cmdpObj f μ r := by
    simpa using le_of_tendsto (f := fun t : ℝ ↦ (1 - t) * (L / 2 * (N (μ - μStar)) ^ 2))
      ((by fun_prop : Continuous _).continuousWithinAt) hev
  exact Real.le_sqrt_of_sq_le (by rw [le_div_iff₀ hL]; linarith)

/-- **Euclidean quadratic growth for CMDP maximizers** via
`StrongConvexOn.seminormStrongConvexOn`. -/
theorem norm_sub_le_sqrt_of_strongConvexOn [Fintype S] [Fintype A]
    {F : Set (EuclideanSpace ℝ (S × A))} {L : ℝ} (hL : 0 < L) {f : EuclideanSpace ℝ (S × A) → ℝ}
    (hf : StrongConvexOn F L f) (r : EuclideanSpace ℝ (S × A))
    {μStar μ : EuclideanSpace ℝ (S × A)} (hμStar : μStar ∈ F) (hμ : μ ∈ F)
    (hmax : IsMaxOn (fun ν ↦ cmdpObj f ν r) F μStar) {ε : ℝ}
    (hle : cmdpObj f μStar r - cmdpObj f μ r ≤ ε) :
    ‖μ - μStar‖ ≤ Real.sqrt (2 * ε / L) := by
  simpa only [coe_normSeminorm] using seminorm_sub_le_sqrt_of_seminormStrongConvexOn
    hL (StrongConvexOn.seminormStrongConvexOn hf) r hμStar hμ hmax hle

/-- Rewrites $\mathbb{E}_{(s, a) \sim \boldsymbol{\mu}}[g(s)]$ as $\sum_s \nu(s)\,g(s)$. -/
lemma sum_prod_mul_eq_sum_stateSum_mul [Fintype S] [Fintype A] (μ : EuclideanSpace ℝ (S × A))
    (g : S → ℝ) : ∑ sa : S × A, μ sa * g sa.1 = ∑ s : S, stateSum μ s * g s := by
  simp_rw [Fintype.sum_prod_type, stateSum_apply, Finset.sum_mul]

/-- **Policy $\ell_1$ closeness for entropy regularization**: for $\beta > 0$,
$J(\hat{\boldsymbol{\mu}}, \hat{\mathbf{r}}) - J(\boldsymbol{\mu}^E, \hat{\mathbf{r}}) \le
\varepsilon$ gives $\ell_1$ bound $\sqrt{2\varepsilon/\beta}$. -/
theorem policy_l1_dist_le_sqrt_of_entropyReg [Fintype S] [Fintype A] [Nonempty A] {K : Type*}
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) {β : ℝ} (hβ : 0 < β)
    (rHat : EuclideanSpace ℝ (S × A)) {μHat μE : EuclideanSpace ℝ (S × A)}
    (hμHat : μHat ∈ rlSet P ν₀ γ Ψ b (entropyReg β) rHat)
    (hμE : μE ∈ feasibleSet P ν₀ γ Ψ b) {ε : ℝ}
    (hle : cmdpObj (entropyReg β) μHat rHat - cmdpObj (entropyReg β) μE rHat ≤ ε) :
    ∑ s : S, stateSum μE s *
        ∑ a : A, |(extractedPolicy μHat s a).toReal - (extractedPolicy μE s a).toReal| ≤
      Real.sqrt (2 * ε / β) := by
  obtain ⟨hpos, hkl⟩ := soft_suboptimality_constrained P ν₀ hγ₀ hγ₁ Ψ b hβ rHat hμHat hμE
  let d s := ∑ a : A, |(extractedPolicy μHat s a).toReal - (extractedPolicy μE s a).toReal|
  have hpinsk_sum : (β / 2) * ∑ s : S, stateSum μE s * (d s) ^ 2 ≤
      β * ∑ s : S, stateSum μE s * klDivPMF (extractedPolicy μE s) (extractedPolicy μHat s) := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun s _ ↦ ?_
    by_cases hs_pos : 0 < stateSum μE s
    · have hp := two_mul_sq_l1Dist_le_klDivPMF (p := extractedPolicy μE s)
        (q := extractedPolicy μHat s) fun a ha hz ↦ by
          have hpos_a : 0 < (extractedPolicy μE s a).toReal :=
            ENNReal.toReal_pos ha (PMF.apply_ne_top _ _)
          rw [toReal_extractedPolicy_of_nonneg hμE.1.1 s a, ite_eq_left hs_pos] at hpos_a
          have hμE_pos : 0 < μE (s, a) := by_contra fun hnot ↦ by
            have h0 : μE (s, a) = 0 := le_antisymm (not_lt.1 hnot) (hμE.1.1 (s, a))
            simp [h0] at hpos_a
          exact (hpos s a hμE_pos).ne' (by simp [hz])
      rw [Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _] at hp
      linarith [mul_le_mul_of_nonneg_left hp (mul_nonneg hβ.le hs_pos.le)]
    · rw [le_antisymm (not_lt.1 hs_pos) (Finset.sum_nonneg fun a _ ↦ hμE.1.1 (s, a))]; simp
  have hν_nn s : 0 ≤ stateSum μE s := Finset.sum_nonneg fun a _ ↦ hμE.1.1 (s, a)
  have hν_sum : ∑ s : S, stateSum μE s = 1 := by
    simpa [Fintype.sum_prod_type, stateSum_apply] using
      (bellmanFlowSet_subset_probSimplex P ν₀ hγ₁ hμE.1).2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun s : S ↦ Real.sqrt (stateSum μE s)) (fun s : S ↦ Real.sqrt (stateSum μE s) * d s)
  have hlhs s : Real.sqrt (stateSum μE s) * (Real.sqrt (stateSum μE s) * d s) =
      stateSum μE s * d s := by rw [← mul_assoc, Real.mul_self_sqrt (hν_nn s)]
  simp_rw [mul_pow, hlhs, fun s ↦ Real.sq_sqrt (hν_nn s)] at hcs; rw [hν_sum, one_mul] at hcs
  exact Real.le_sqrt_of_sq_le (hcs.trans (by rw [le_div_iff₀ hβ]; linarith))

/-- **Sample complexity of constrained IRL (saddle-point form)**: for convex continuous $f$ on
$\mathcal{F}$, every empirical saddle point satisfies high-probability value suboptimality,
seminorm/norm occupancy closeness, and entropy-regularized policy $\ell_1$ bounds with probability
at least $1 - \delta$. -/
theorem thm_sample_complexity_saddle [Fintype S] [Fintype A] [Nonempty A] {K : Type*} [Fintype D]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) {f : EuclideanSpace ℝ (S × A) → ℝ}
    (hf_conv : ConvexOn ℝ (feasibleSet P ν₀ γ Ψ b) f)
    (hf_cont : ContinuousOn f (feasibleSet P ν₀ γ Ψ b))
    (Φ : D → EuclideanSpace ℝ (S × A)) {rE μE : EuclideanSpace ℝ (S × A)}
    (hrE : rE ∈ l1BoundedLinearRewards Φ) (hμE : μE ∈ rlSet P ν₀ γ Ψ b f rE)
    {ε δ : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    let R : ℝ := featInfBound Φ
    let N : ℕ := Nat.ceil ((32 * R ^ 2 / ε ^ 2) * Real.log (2 * Fintype.card D / δ))
    let T : ℕ := Nat.ceil (Real.log (ε / (8 * R)) / Real.log γ)
    1 - δ ≤ (iidTrajMeasure P ν₀ (extractedPolicy μE) N T).real {Dset |
      (∃ rHat ∈ l1BoundedLinearRewards Φ, ∃ μHat ∈ feasibleSet P ν₀ γ Ψ b,
        IsSaddlePointOn (l1BoundedLinearRewards Φ) (feasibleSet P ν₀ γ Ψ b)
          (fun r μ ↦ ⟪r, μ - empOccupancyMeasure γ Dset⟫_ℝ - f μ) rHat μHat) ∧
      ∀ rHat ∈ l1BoundedLinearRewards Φ, ∀ μHat ∈ feasibleSet P ν₀ γ Ψ b,
        IsSaddlePointOn (l1BoundedLinearRewards Φ) (feasibleSet P ν₀ γ Ψ b)
          (fun r μ ↦ ⟪r, μ - empOccupancyMeasure γ Dset⟫_ℝ - f μ) rHat μHat →
        rHat ∈ irlSet P ν₀ γ Ψ b f (l1BoundedLinearRewards Φ) (empOccupancyMeasure γ Dset) ∧
        μHat ∈ rlSet P ν₀ γ Ψ b f rHat ∧
        cmdpObj f μE rE - cmdpObj f μHat rE ≤ ε ∧
        cmdpObj f μHat rHat - cmdpObj f μE rHat ≤ ε ∧
        (∀ (Nrm : Seminorm ℝ (EuclideanSpace ℝ (S × A))) {L : ℝ}, 0 < L →
          SeminormStrongConvexOn (feasibleSet P ν₀ γ Ψ b) Nrm L f →
          Nrm (μHat - μE) ≤ Real.sqrt (2 * ε / L)) ∧
        (∀ {L : ℝ}, 0 < L → StrongConvexOn (feasibleSet P ν₀ γ Ψ b) L f →
          ‖μHat - μE‖ ≤ Real.sqrt (2 * ε / L)) ∧
        (∀ {β : ℝ}, 0 < β → f = entropyReg β →
          ∑ s : S, stateSum μE s *
            ∑ a : A, |(extractedPolicy μHat s a).toReal - (extractedPolicy μE s a).toReal| ≤
            Real.sqrt (2 * ε / β))} := by
  intro R N T; have hprob := uniform_l1LinearReward_empOccupancy_bound P ν₀ hγ₀ hγ₁
    (extractedPolicy μE) Φ hε hδ₀ hδ₁
  rw [occupancyMeasure_extractedPolicy P ν₀ hγ₀ hγ₁ hμE.1.1] at hprob
  refine hprob.trans (measureReal_mono fun Dset hD ↦ ⟨exists_isSaddlePointOn_irlGap P ν₀ hγ₁ Ψ b
    ⟨μE, hμE.1⟩ (nonempty_l1BoundedLinearRewards Φ) (convex_l1BoundedLinearRewards Φ)
    (isCompact_l1BoundedLinearRewards Φ) hf_conv hf_cont (empOccupancyMeasure γ Dset), ?_⟩)
  intro rHat hrHat μHat hμHat hsadHat
  have hrlHat : μHat ∈ rlSet P ν₀ γ Ψ b f rHat := ⟨hμHat, fun ν hν ↦ by
    have hle := hsadHat rHat hrHat ν hν; dsimp only [Set.mem_ofPred_eq] at hle ⊢
    simp only [cmdpObj_apply, inner_sub_right] at hle ⊢; linarith⟩
  have hirlHat : rHat ∈ irlSet P ν₀ γ Ψ b f (l1BoundedLinearRewards Φ)
      (empOccupancyMeasure γ Dset) := ⟨hrHat, fun r hr ↦ by
    dsimp only [Set.mem_ofPred_eq]; rw [irlGapObj_def, irlGapObj_def]
    refine csSup_le ⟨_, μHat, hμHat, rfl⟩ fun _ ⟨ν, hν, h⟩ ↦ h ▸ (hsadHat r hr ν hν).trans
      (le_csSup (bddAbove_irlGapObj_image P ν₀ hγ₁ Ψ b hf_cont _ r) ⟨μHat, hμHat, rfl⟩)⟩
  have hsadE : IsSaddlePointOn (l1BoundedLinearRewards Φ) (feasibleSet P ν₀ γ Ψ b)
      (fun r μ ↦ ⟪r, μ - μE⟫_ℝ - f μ) rE μE := fun r _ μ hμ ↦ by
    have hopt := hμE.2 hμ; simp only [Set.mem_ofPred_eq, cmdpObj_apply, inner_sub_right] at hopt ⊢
    linarith
  obtain ⟨hv1, hv2⟩ := value_diff_le_of_isSaddlePointOn hrE hμE.1 hrHat hμHat hsadE hsadHat hD
  refine ⟨hirlHat, hrlHat, hv1, hv2,
    fun Nrm {L} hL hsc ↦ seminorm_sub_le_sqrt_of_seminormStrongConvexOn hL hsc rE hμE.1 hμHat
      hμE.2 hv1,
    fun {L} hL hsc ↦ norm_sub_le_sqrt_of_strongConvexOn hL hsc rE hμE.1 hμHat hμE.2 hv1,
    fun {β} hβ hf_eq ↦ by
      subst hf_eq; exact policy_l1_dist_le_sqrt_of_entropyReg P ν₀ hγ₀ hγ₁ Ψ b hβ rHat hrlHat
        hμE.1 hv2⟩

/-- **Sample complexity of constrained IRL (strictly convex $\mathsf{RL} \circ \mathsf{IRL}$
form)**: for strictly convex continuous $f$, every $\hat{\mathbf{r}} \in
\mathsf{IRL}(\hat{\boldsymbol{\mu}}^E_{\mathcal{D}})$ and $\hat{\boldsymbol{\mu}} \in
\mathsf{RL}(\hat{\mathbf{r}})$ satisfies value suboptimality and occupancy closeness bounds with
probability at least $1 - \delta$. -/
theorem thm_sample_complexity [Fintype S] [Fintype A] [Nonempty A] {K : Type*} [Fintype D]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) {f : EuclideanSpace ℝ (S × A) → ℝ}
    (hf_sc : StrictConvexOn ℝ (feasibleSet P ν₀ γ Ψ b) f)
    (hf_cont : ContinuousOn f (feasibleSet P ν₀ γ Ψ b))
    (Φ : D → EuclideanSpace ℝ (S × A)) {rE μE : EuclideanSpace ℝ (S × A)}
    (hrE : rE ∈ l1BoundedLinearRewards Φ) (hμE : μE ∈ rlSet P ν₀ γ Ψ b f rE)
    {ε δ : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    let R : ℝ := featInfBound Φ
    let N : ℕ := Nat.ceil ((32 * R ^ 2 / ε ^ 2) * Real.log (2 * Fintype.card D / δ))
    let T : ℕ := Nat.ceil (Real.log (ε / (8 * R)) / Real.log γ)
    1 - δ ≤ (iidTrajMeasure P ν₀ (extractedPolicy μE) N T).real {Dset |
      ∀ rHat ∈ irlSet P ν₀ γ Ψ b f (l1BoundedLinearRewards Φ) (empOccupancyMeasure γ Dset),
      ∀ μHat ∈ rlSet P ν₀ γ Ψ b f rHat,
        cmdpObj f μE rE - cmdpObj f μHat rE ≤ ε ∧
        cmdpObj f μHat rHat - cmdpObj f μE rHat ≤ ε ∧
        (∀ (Nrm : Seminorm ℝ (EuclideanSpace ℝ (S × A))) {L : ℝ}, 0 < L →
          SeminormStrongConvexOn (feasibleSet P ν₀ γ Ψ b) Nrm L f →
          Nrm (μHat - μE) ≤ Real.sqrt (2 * ε / L)) ∧
        (∀ {L : ℝ}, 0 < L → StrongConvexOn (feasibleSet P ν₀ γ Ψ b) L f →
          ‖μHat - μE‖ ≤ Real.sqrt (2 * ε / L))} := by
  intro R N T; refine (thm_sample_complexity_saddle P ν₀ hγ₀ hγ₁ Ψ b hf_sc.convexOn hf_cont Φ hrE
    hμE hε hδ₀ hδ₁).trans (measureReal_mono fun Dset ⟨_, hall⟩ rHat hrHat μHat hμHat ↦ ?_)
  obtain ⟨_, _, hv1, hv2, hN, hnorm, _⟩ := hall rHat hrHat.1 μHat hμHat.1
    (isSaddlePointOn_of_strictConvexOn_irlSet P ν₀ hγ₁ Ψ b (nonempty_l1BoundedLinearRewards Φ)
      (convex_l1BoundedLinearRewards Φ) (isCompact_l1BoundedLinearRewards Φ) hf_sc hf_cont hrHat
      hμHat)
  exact ⟨hv1, hv2, hN, hnorm⟩

/-- **Entropy-regularized sample complexity**: for `f = entropyReg β` ($\beta > 0$), value
suboptimality and expected policy $\ell_1$ closeness hold with probability at least $1 - \delta$. -/
theorem thm_sample_complexity_entropyReg [Fintype S] [Fintype A] [Nonempty A] {K : Type*}
    [Fintype D] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (Ψ : K → EuclideanSpace ℝ (S × A)) (b : K → ℝ) {β : ℝ} (hβ : 0 < β)
    (Φ : D → EuclideanSpace ℝ (S × A)) {rE μE : EuclideanSpace ℝ (S × A)}
    (hrE : rE ∈ l1BoundedLinearRewards Φ) (hμE : μE ∈ rlSet P ν₀ γ Ψ b (entropyReg β) rE)
    {ε δ : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    let R : ℝ := featInfBound Φ
    let N : ℕ := Nat.ceil ((32 * R ^ 2 / ε ^ 2) * Real.log (2 * Fintype.card D / δ))
    let T : ℕ := Nat.ceil (Real.log (ε / (8 * R)) / Real.log γ)
    1 - δ ≤ (iidTrajMeasure P ν₀ (extractedPolicy μE) N T).real {Dset |
      ∀ rHat ∈ irlSet P ν₀ γ Ψ b (entropyReg β) (l1BoundedLinearRewards Φ)
        (empOccupancyMeasure γ Dset),
      ∀ μHat ∈ rlSet P ν₀ γ Ψ b (entropyReg β) rHat,
        cmdpObj (entropyReg β) μE rE - cmdpObj (entropyReg β) μHat rE ≤ ε ∧
        cmdpObj (entropyReg β) μHat rHat - cmdpObj (entropyReg β) μE rHat ≤ ε ∧
        ∑ sa : S × A, μE sa *
          ∑ a : A, |(extractedPolicy μHat sa.1 a).toReal - (extractedPolicy μE sa.1 a).toReal| ≤
          Real.sqrt (2 * ε / β)} := by
  intro R N T; have hF_sub := feasibleSet_subset_bellmanFlowSet P ν₀ γ Ψ b
  have hf_sc := (strictConvexOn_entropyReg_bellmanFlowSet P ν₀ hγ₀ hγ₁ hβ).subset hF_sub
    (convex_feasibleSet P ν₀ γ Ψ b)
  have hf_cont : ContinuousOn (entropyReg β) (feasibleSet P ν₀ γ Ψ b) :=
    (continuousOn_entropyReg_nonnegOrthant β).mono (hF_sub.trans
      ((bellmanFlowSet_subset_probSimplex P ν₀ hγ₁).trans probSimplex_subset_nonnegOrthant))
  refine (thm_sample_complexity_saddle P ν₀ hγ₀ hγ₁ Ψ b hf_sc.convexOn hf_cont Φ hrE hμE
    hε hδ₀ hδ₁).trans (measureReal_mono fun Dset ⟨_, hall⟩ rHat hrHat μHat hμHat ↦ ?_)
  obtain ⟨_, _, hv1, hv2, _, _, hpol⟩ := hall rHat hrHat.1 μHat hμHat.1
    (isSaddlePointOn_of_strictConvexOn_irlSet P ν₀ hγ₁ Ψ b (nonempty_l1BoundedLinearRewards Φ)
      (convex_l1BoundedLinearRewards Φ) (isCompact_l1BoundedLinearRewards Φ) hf_sc hf_cont hrHat
      hμHat)
  exact ⟨hv1, hv2, (sum_prod_mul_eq_sum_stateSum_mul μE _).trans_le (hpol hβ rfl)⟩

/-- **Counterexample without strict convexity or saddle-point selection**: for $f = 0$,
$\Phi = \mathbf{e}_1$, $\mathbf{r}^E = \mathbf{e}_1$, $\boldsymbol{\mu}^E = \mathbf{e}_1$,
with probability $1$, $0 \in \mathsf{IRL}(\hat{\boldsymbol{\mu}}^E_{\mathcal{D}})$ and
$\mathbf{e}_0 \in \mathsf{RL}(0)$ has suboptimality $1 > \varepsilon$. -/
theorem exists_sample_complexity_fails_without_strictConvex :
    ∃ (P : Unit → Fin 2 → PMF Unit) (ν₀ : PMF Unit) (γ : ℝ)
      (Ψ : Empty → EuclideanSpace ℝ (Unit × Fin 2)) (b : Empty → ℝ)
      (f : EuclideanSpace ℝ (Unit × Fin 2) → ℝ) (Φ : Unit → EuclideanSpace ℝ (Unit × Fin 2))
      (rE μE : EuclideanSpace ℝ (Unit × Fin 2)),
      0 < γ ∧ γ < 1 ∧ ConvexOn ℝ (feasibleSet P ν₀ γ Ψ b) f ∧
        ContinuousOn f (feasibleSet P ν₀ γ Ψ b) ∧
        rE ∈ l1BoundedLinearRewards Φ ∧ μE ∈ rlSet P ν₀ γ Ψ b f rE ∧
        ∀ {ε δ : ℝ}, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
          let R : ℝ := featInfBound Φ
          let N : ℕ := Nat.ceil ((32 * R ^ 2 / ε ^ 2) * Real.log (2 * Fintype.card Unit / δ))
          let T : ℕ := Nat.ceil (Real.log (ε / (8 * R)) / Real.log γ)
          1 = (iidTrajMeasure P ν₀ (extractedPolicy μE) N T).real
            {Dset | ∃ rHat ∈ irlSet P ν₀ γ Ψ b f (l1BoundedLinearRewards Φ)
                (empOccupancyMeasure γ Dset),
              ∃ μHat ∈ rlSet P ν₀ γ Ψ b f rHat,
                ε < cmdpObj f μE rE - cmdpObj f μHat rE} := by
  let P : Unit → Fin 2 → PMF Unit := fun _ _ ↦ PMF.pure (); let ν₀ : PMF Unit := PMF.pure ()
  let γ : ℝ := 1 / 2; let Ψ : Empty → EuclideanSpace ℝ (Unit × Fin 2) := Empty.elim
  let b : Empty → ℝ := Empty.elim; let f : EuclideanSpace ℝ (Unit × Fin 2) → ℝ := fun _ ↦ 0
  let e0 : EuclideanSpace ℝ (Unit × Fin 2) := basisVec ((), 0)
  let e1 : EuclideanSpace ℝ (Unit × Fin 2) := basisVec ((), 1); let Φ : Unit → _ := fun _ ↦ e1
  have hF_iff ν : ν ∈ feasibleSet P ν₀ γ Ψ b ↔
      0 ≤ ν ((), 0) ∧ 0 ≤ ν ((), 1) ∧ ν ((), 0) + ν ((), 1) = 1 :=
    (feasibleSet_empty_eq_bellmanFlowSet P ν₀ γ).symm ▸ unit_two_bellmanFlowSet_iff (by norm_num) ν
  have he0_F : e0 ∈ feasibleSet P ν₀ γ Ψ b := (hF_iff e0).2 (by simp [e0, basisVec_apply])
  have he1_F : e1 ∈ feasibleSet P ν₀ γ Ψ b := (hF_iff e1).2 (by simp [e1, basisVec_apply])
  have hπE : extractedPolicy e1 = fun _ ↦ PMF.pure (1 : Fin 2) := by
    ext ⟨⟩ a; rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ a), ← ENNReal.ofReal_toReal
      (PMF.apply_ne_top _ a), unit_two_toReal_extractedPolicy (by norm_num : γ < 1) he1_F.1]
    fin_cases a <;> simp [e1, basisVec_apply, PMF.pure_apply]
  have hstep (t : ℕ) : stepPMF P ν₀ (extractedPolicy e1) t = PMF.pure ((), (1 : Fin 2)) := by
    induction t with
    | zero => ext ⟨⟨⟩, a⟩; fin_cases a <;> simp [stepPMF_zero_apply, hπE, ν₀, PMF.pure_apply]
    | succ t ih => ext ⟨⟨⟩, a⟩; rw [stepPMF_succ_apply, ih, hπE, Fintype.sum_prod_type]
                   fin_cases a <;> simp [P, PMF.pure_apply]
  refine ⟨P, ν₀, γ, Ψ, b, f, Φ, e1, e1, by norm_num, by norm_num, convexOn_const 0
    (convex_feasibleSet P ν₀ γ Ψ b), continuousOn_const, ⟨fun _ ↦ 1, by simp, by simp [Φ]⟩,
    ⟨he1_F, fun ν hν ↦ by
      obtain ⟨h0, _, hs⟩ := (hF_iff ν).1 hν; dsimp only [Set.mem_ofPred_eq]
      simp only [cmdpObj_apply, f, sub_zero, e1, inner_basisVec_left, basisVec_apply, ↓reduceIte]
      linarith⟩, fun {ε δ} hε hε1 hδ₀ _ ↦ ?_⟩
  intro R N T
  have hR_eq : R = 1 := by
    change featInfBound Φ = 1; rw [featInfBound_def]
    refine IsGreatest.csSup_eq ⟨⟨((), (), (1 : Fin 2)), by simp [Φ, e1, basisVec_apply]⟩,
      fun _ ⟨⟨⟨⟩, ⟨⟩, a⟩, h⟩ ↦ h ▸ by fin_cases a <;> simp [Φ, e1, basisVec_apply]⟩
  have hN_pos : 0 < N := Nat.ceil_pos.2 <| hR_eq ▸ mul_pos (by positivity) (Real.log_pos <| by
    simp only [Fintype.card_unit, Nat.cast_one, mul_one]; rw [lt_div_iff₀ hδ₀]; linarith)
  let μ := iidTrajMeasure P ν₀ (extractedPolicy e1) N T
  let goodD : Set (Fin N → Fin (T + 1) → Unit × Fin 2) := {Dset | ∀ i t, Dset i t = ((), 1)}
  let badD := ⋃ i : Fin N, ⋃ t : Fin (T + 1),
    {Dset : Fin N → Fin (T + 1) → Unit × Fin 2 | Dset i t ≠ ((), 1)}
  have hbad_zero : μ badD = 0 := le_zero_iff.1 <| (measure_iUnion_fintype_le _ _).trans <|
    Finset.sum_nonpos fun i _ ↦ (measure_iUnion_fintype_le _ _).trans <|
    Finset.sum_nonpos fun t _ ↦ by
      have hm := (measurePreserving_eval (fun _ : Fin N ↦
        (trajPMF P ν₀ (extractedPolicy e1) T).toMeasure) i).measure_preimage
        (s := (fun ω : Fin (T + 1) → Unit × Fin 2 ↦ ω t) ⁻¹' {((), (1 : Fin 2))}ᶜ)
        (Set.Finite.measurableSet (Set.toFinite _)).nullMeasurableSet
      change (Measure.pi _) ((fun Dset : Fin N → Fin (T + 1) → Unit × Fin 2 ↦ Dset i) ⁻¹'
        ((fun ω : Fin (T + 1) → Unit × Fin 2 ↦ ω t) ⁻¹' {((), (1 : Fin 2))}ᶜ)) ≤ 0
      rw [hm, ← Measure.map_apply (measurable_pi_apply t) (Set.Finite.measurableSet
        (Set.toFinite _)), PMF.toMeasure_map _ _ (measurable_pi_apply t), trajPMF_map_coord,
        hstep t.1]; simp
  have hgood_one : μ.real goodD = 1 := by
    rw [(by ext; simp [goodD, badD] : goodD = badDᶜ), Measure.real, measure_compl
      (Set.Finite.measurableSet (Set.toFinite _)) (measure_ne_top _ _), hbad_zero]; simp [μ]
  have hsub : goodD ⊆ {Dset | ∃ rHat ∈ irlSet P ν₀ γ Ψ b f (l1BoundedLinearRewards Φ)
      (empOccupancyMeasure γ Dset), ∃ μHat ∈ rlSet P ν₀ γ Ψ b f rHat,
      ε < cmdpObj f e1 e1 - cmdpObj f μHat e1} := fun Dset hD ↦ by
    have hα : empOccupancyMeasure γ Dset ((), 1) = 1 - γ ^ (T + 1) := by
      rw [empOccupancyMeasure_apply]; simp_rw [(fun i t ↦ ite_eq_left (hD i t) :
        ∀ i t, (if Dset i t = ((), (1 : Fin 2)) then γ ^ t.1 else 0) = γ ^ t.1),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      rw [div_mul_cancel₀ _ (Nat.cast_pos.2 hN_pos).ne', Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      simp_rw [fun t : ℕ ↦ (by rw [pow_succ]; ring : (1 - γ) * γ ^ t = γ ^ t - γ ^ (t + 1))]
      simpa [pow_zero] using Finset.sum_range_sub' (fun t ↦ γ ^ t) (T + 1)
    have h0_irl : (0 : EuclideanSpace ℝ (Unit × Fin 2)) ∈
        irlSet P ν₀ γ Ψ b f (l1BoundedLinearRewards Φ) (empOccupancyMeasure γ Dset) := by
      refine ⟨zero_mem_l1BoundedLinearRewards Φ, fun r ⟨w, _, hr⟩ ↦ ?_⟩
      have hz : irlGapObj (feasibleSet P ν₀ γ Ψ b) f (empOccupancyMeasure γ Dset) 0 = 0 :=
        irlGapObj_def _ f _ 0 ▸ IsGreatest.csSup_eq
          ⟨⟨e1, he1_F, by simp [f]⟩, fun _ ⟨_, _, h⟩ ↦ h ▸ by simp [f]⟩
      have hin ν : ⟪r, ν - empOccupancyMeasure γ Dset⟫_ℝ - f ν =
          w () * (ν ((), 1) - (1 - γ ^ (T + 1))) := by
        simp only [hr, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
          real_inner_smul_left, inner_sub_right, Φ, e1, inner_basisVec_left, f, sub_zero, hα]
        ring
      dsimp only [Set.mem_ofPred_eq]; rw [hz, irlGapObj_def]
      have hsup {ν} (hν : ν ∈ feasibleSet P ν₀ γ Ψ b)
          (h0 : 0 ≤ w () * (ν ((), 1) - (1 - γ ^ (T + 1)))) :=
        (hin ν ▸ h0).trans (le_csSup (bddAbove_irlGapObj_image P ν₀ (by norm_num : γ < 1) Ψ b
          (f := f) continuousOn_const _ r) ⟨ν, hν, rfl⟩)
      by_cases hw : 0 ≤ w ()
      · refine hsup he1_F <| by
          simp only [e1, basisVec_apply, ↓reduceIte, sub_sub_cancel]
          exact mul_nonneg hw (pow_nonneg (by norm_num) _)
      · refine hsup he0_F <| by
          simp [e0, basisVec_apply]
          nlinarith [pow_le_one₀ (n := T + 1) (by norm_num : (0 : ℝ) ≤ γ) (by norm_num : γ ≤ 1)]
    refine ⟨0, h0_irl, e0, ⟨he0_F, fun _ _ ↦ by simp [cmdpObj_apply, f]⟩, ?_⟩
    simp [cmdpObj_apply, f, e1, e0, basisVec_apply]; linarith
  exact le_antisymm (hgood_one ▸ measureReal_mono hsub)
    ((measureReal_mono (μ := μ) (Set.subset_univ _)).trans_eq (by simp [Measure.real]))

end SampleComplexityTheorem
end Papers.arxiv_2306_00629
end
