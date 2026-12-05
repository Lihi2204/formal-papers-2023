module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xilin Zhang, Wang Chi Cheung, "Online
   Stochastic Allocation of Reusable Resources", arXiv:2308.00281,
   https://arxiv.org/abs/2308.00281. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00281.Applications

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Errata Counterexamples

Formalizes explicit counterexamples on genuine canonical carriers for the statement and proof
discrepancies documented in `Papers/arxiv_2308_00281/README.md` (`## Formalization Notes`) for
Zhang and Cheung (`arXiv:2308.00281`).

## Main declarations

- `errata_chernoff_boundary_counterexample`: counterexample refuting the stated strict upper-tail
  Chernoff inequality `\Pr(X > \mu(1+\epsilon)) < \exp(-\epsilon^2 \mu / (4B))` at the boundary
  `\epsilon = 2e - 1` (Appendix B, lines 622–627).
- `errata_lemma33_proof_counterexample`: counterexamples showing that dropping `a_{ijk}` in line
  648 fails `\gamma / (d_i (1 + \epsilon_x))` and that `\epsilon^{(r)}_x \ge \epsilon` in line
  727 fails on `witnessModel`.
- `errata_alg1_line307_counterexample`: counterexample showing that substituting deterministic means
  from Algorithm 1 Line 307 (`\label{alg:one}`, line 307) fails the realized exponential Markov
  bound when step rewards are stochastic.
- `errata_lemmaA2_truncation_counterexample`: counterexample showing that omitting the truncation
  buffer `\bar{d}(\delta)` from Lemma A.2 (`\label{olem:A.2}`, line 744) violates the stage-`r`
  reward bound when `\bar{d}(\delta)` steps are left unserved at stage end (line 748).
- `errata_carryover_jensen_counterexample`: counterexample refuting the reversed Jensen step
  `\mathbb{E}[(1+\epsilon)^Y] \le (1+\epsilon)^{\mathbb{E}[Y]}` in lines 754 and 801.
- `errata_unionZ_exponent_counterexample`: counterexample showing that omitting `1 / (1 + \epsilon)`
  in `\eqref{oeq:unionZ}` (line 817) yields a vacuous initial potential ratio `> 1`.
- `errata_lemma32_delta_le_gamma_counterexample`: counterexample showing Lemma 3.2
  (`\label{olem:3.2}`, lines 188–190) fails without `\delta \le \gamma` when
  `\delta > \gamma` and `T \lambda^* < \bar{d}(\delta) w_{\max}`.
- `errata_lemma33_statement_counterexample`: universally quantified over every scale constant
  `C : \mathbb{R}`, constructs an instance satisfying all standing assumptions of Sections 2 and 3
  (Assumption 1 `HasTailBound M \delta \bar{d}` with `0 < \delta < 1`, `\bar{d} \le t^{(-1)}`,
  `d_i \le T`, `\delta \le \gamma`, and `C \log(|\mathcal{I}| T / \epsilon) / \epsilon^2 \le
  \gamma`) while refuting Lemma 3.3's literal *"For any `\eta \in (0, 1)`"* guarantee
  (`\label{olem:3.3}`, lines 232–238) when `\gamma < 3 \log(1 / \eta) / \epsilon`.

## Source correspondence

- `ieee_revision.tex`:
  - Section 2 (`\label{olem:3.2}`, lines 188–190 & 522–531):
    `errata_lemma32_delta_le_gamma_counterexample`.
  - Section 3 & Appendix B (`\label{olem:3.3}`, lines 232–238, 648, 653, 724–727):
    `errata_lemma33_proof_counterexample`, `errata_lemma33_statement_counterexample`.
  - Section 3 (`\label{alg:one}`, line 307): `errata_alg1_line307_counterexample`.
  - Appendix C (`\label{olem:A.2}`, lines 743–817):
    `errata_lemmaA2_truncation_counterexample`, `errata_carryover_jensen_counterexample`,
    `errata_unionZ_exponent_counterexample`.
-/

public section

namespace Papers.arxiv_2308_00281

open MeasureTheory ProbabilityTheory TauCeti.Probability

section ErrataCounterexamples

private lemma iIndepFun_const_fun {Ω ι β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] (b : β) :
    iIndepFun (fun (_ : ι) (_ : Ω) ↦ b) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases hall : ∀ i ∈ S, b ∈ sets i
  · have hinter : (⋂ i ∈ S, (fun _ : Ω ↦ b) ⁻¹' sets i) = Set.univ := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]
      exact hall
    have hprod : ∏ i ∈ S, P ((fun _ : Ω ↦ b) ⁻¹' sets i) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have huniv : (fun _ : Ω ↦ b) ⁻¹' sets i = Set.univ := by
        ext ω; simp [hall i hi]
      rw [huniv, measure_univ]
    rw [hinter, measure_univ, hprod]
  · push Not at hall
    rcases hall with ⟨i₀, hi₀, hnotin⟩
    have hemp : (fun _ : Ω ↦ b) ⁻¹' sets i₀ = ∅ := by ext ω; simp [hnotin]
    have hinter : (⋂ i ∈ S, (fun _ : Ω ↦ b) ⁻¹' sets i) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro ω hω
      have hmem := Set.mem_iInter₂.mp hω i₀ hi₀
      rw [hemp] at hmem
      exact hmem
    have hprod : ∏ i ∈ S, P ((fun _ : Ω ↦ b) ⁻¹' sets i) = 0 :=
      Finset.prod_eq_zero hi₀ (by rw [hemp, measure_empty])
    rw [hinter, measure_empty, hprod]

private lemma two_mul_le_log_one_add_div_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    2 * x ≤ Real.log ((1 + x) / (1 - x)) := by
  let f : ℝ → ℝ := fun y ↦ Real.log (1 + y) - Real.log (1 - y) - 2 * y
  have hf_deriv : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt f (1 / (1 + y) - (-1) / (1 - y) - 2) y := by
    intro y hy
    have h1 : HasDerivAt (fun t ↦ Real.log (1 + t)) (1 / (1 + y)) y :=
      ((hasDerivAt_id y).const_add 1).log (by dsimp; linarith [hy.1])
    have h2 : HasDerivAt (fun t ↦ Real.log (1 - t)) ((-1) / (1 - y)) y :=
      ((hasDerivAt_id y).const_sub 1).log (by dsimp; linarith [hy.2])
    have h3 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 y := by
      simpa using (hasDerivAt_id y).const_mul (2 : ℝ)
    exact (h1.sub h2).sub h3
  have hmono : MonotoneOn f (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · have h1 : ContinuousOn (fun y : ℝ ↦ Real.log (1 + y)) (Set.Ico 0 1) :=
        Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
          fun y hy ↦ by simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [hy.1]
      have h2 : ContinuousOn (fun y : ℝ ↦ Real.log (1 - y)) (Set.Ico 0 1) :=
        Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn
          fun y hy ↦ by simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [hy.2]
      exact (h1.sub h2).sub (continuous_const.mul continuous_id).continuousOn
    · rw [interior_Ico]
      intro y hy
      exact (hf_deriv y hy).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro y hy
      rw [(hf_deriv y hy).deriv]
      have hden : 0 < (1 + y) * (1 - y) := by nlinarith [hy.1, hy.2]
      have heq : 1 / (1 + y) - (-1) / (1 - y) - 2 = 2 * y ^ 2 / ((1 + y) * (1 - y)) := by
        field_simp [show 1 + y ≠ 0 by linarith [hy.1], show 1 - y ≠ 0 by linarith [hy.2]]
        ring
      rw [heq]
      exact div_nonneg (by positivity) hden.le
  have hf0 : f 0 ≤ f x := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hx0, hx1⟩ hx0
  have heval0 : f 0 = 0 := by simp [f]
  have hlog : Real.log ((1 + x) / (1 - x)) = Real.log (1 + x) - Real.log (1 - x) :=
    Real.log_div (by linarith) (by linarith)
  rw [hlog]
  linarith

private lemma factorial_le_exp_sqrt_pow {k : ℕ} (hk : 1 ≤ k) :
    (k.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k := by
  let a : ℕ → ℝ := fun j ↦ (j.factorial : ℝ) / (Real.sqrt j * ((j : ℝ) / Real.exp 1) ^ j)
  have hstep : ∀ j : ℕ, 1 ≤ j → a (j + 1) ≤ a j := by
    intro j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
    have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hden_j1 : 0 < Real.sqrt (j + 1 : ℕ) * (((j + 1 : ℕ) : ℝ) / Real.exp 1) ^ (j + 1) :=
      mul_pos (Real.sqrt_pos.mpr hj1_pos) (pow_pos (div_pos hj1_pos he_pos) (j + 1))
    have hx0 : 0 ≤ (1 : ℝ) / (2 * (j : ℝ) + 1) := by positivity
    have hx1 : (1 : ℝ) / (2 * (j : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have hlog := two_mul_le_log_one_add_div_one_sub hx0 hx1
    have hfrac : (1 + (1 : ℝ) / (2 * (j : ℝ) + 1)) / (1 - (1 : ℝ) / (2 * (j : ℝ) + 1)) =
        ((j : ℝ) + 1) / (j : ℝ) := by
      field_simp [hj_pos.ne', show (2 * (j : ℝ) + 1) ≠ 0 by positivity]
      ring
    rw [hfrac] at hlog
    have hmul_log : 1 ≤ ((j : ℝ) + 1 / 2) * Real.log (((j : ℝ) + 1) / (j : ℝ)) := by
      have hid : 2 * ((1 : ℝ) / (2 * (j : ℝ) + 1)) * ((j : ℝ) + 1 / 2) = 1 := by
        field_simp [show (2 * (j : ℝ) + 1) ≠ 0 by positivity]
      have := mul_le_mul_of_nonneg_right hlog (by positivity : 0 ≤ (j : ℝ) + 1 / 2)
      linarith
    have hlog_lhs : Real.log (Real.sqrt (((j : ℝ) + 1) / (j : ℝ)) *
        (((j : ℝ) + 1) / (j : ℝ)) ^ j) =
        ((j : ℝ) + 1 / 2) * Real.log (((j : ℝ) + 1) / (j : ℝ)) := by
      have hq : 0 < ((j : ℝ) + 1) / (j : ℝ) := by positivity
      rw [Real.log_mul (Real.sqrt_pos.mpr hq).ne' (pow_pos hq j).ne', Real.log_sqrt hq.le,
        Real.log_pow]
      ring
    have hexp_le : Real.exp 1 ≤
        Real.sqrt (((j : ℝ) + 1) / (j : ℝ)) * (((j : ℝ) + 1) / (j : ℝ)) ^ j := by
      rw [← hlog_lhs] at hmul_log
      exact Real.exp_le_exp.mpr hmul_log |>.trans_eq
        (Real.exp_log (mul_pos (Real.sqrt_pos.mpr (by positivity)) (pow_pos (by positivity) j)))
    have hratio_eq : a j / a (j + 1) =
        Real.sqrt (((j : ℝ) + 1) / (j : ℝ)) * (((j : ℝ) + 1) / (j : ℝ)) ^ j / Real.exp 1 := by
      dsimp only [a]
      have hj1_cast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; rfl
      rw [hj1_cast, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Real.sqrt_div (by positivity), pow_succ']
      have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
      have hsq_j : Real.sqrt j ≠ 0 := (Real.sqrt_pos.mpr hj_pos).ne'
      have hsq_j1 : Real.sqrt ((j : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hfac_pos.ne', hsq_j, hsq_j1, he_pos.ne', hj_pos.ne',
        show (j : ℝ) + 1 ≠ 0 by positivity]
      rw [← mul_pow]
      congr 1
      field_simp
    have ha_j1_pos : 0 < a (j + 1) := div_pos (by exact_mod_cast Nat.factorial_pos _) hden_j1
    have hge1 : 1 ≤ a j / a (j + 1) := by
      rw [hratio_eq, one_le_div he_pos]
      exact hexp_le
    exact (one_le_div ha_j1_pos).mp hge1
  have ha_le : a k ≤ a 1 := by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact (hstep m hm).trans ih
  have ha1 : a 1 = Real.exp 1 := by
    dsimp only [a]; simp
  rw [ha1] at ha_le
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hden_k : 0 < Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k :=
    mul_pos (Real.sqrt_pos.mpr hk_pos) (pow_pos (div_pos hk_pos (Real.exp_pos 1)) k)
  linarith [(div_le_iff₀ hden_k).mp ha_le]

private lemma descFactorial_ge_pow (n k : ℕ) (hk : k ≤ n) :
    (n - k + 1) ^ k ≤ n.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkn : k ≤ n := Nat.le_of_succ_le hk
    rw [pow_succ', Nat.descFactorial_succ]
    have hbase : n - (k + 1) + 1 = n - k := by omega
    rw [hbase]
    exact Nat.mul_le_mul le_rfl ((Nat.pow_le_pow_left (by omega : n - k ≤ n - k + 1) k).trans
      (ih hkn))

/-- **Erratum Counterexample 1 (Chernoff Upper-Tail Quadratic Regime)** (Appendix B, lines
622–627): constructs `50000` independent `Bernoulli(1 / 1000)` indicators in `[0, 1]` (`B = 1`,
`\mu = 50`) and `\epsilon = 2 e - 1 \in [0, 2 e - 1]` satisfying
`\exp(-\epsilon^2 \mu / 4) < \Pr(X > \mu (1 + \epsilon))`, contradicting the paper's claimed
bound `< \exp(-\epsilon^2 \mu / (4 B))` on `\epsilon \in [0, 2 e - 1]`. -/
theorem errata_chernoff_boundary_counterexample :
    ∃ (n : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Fin n → Ω → ℝ),
      iIndepFun X P ∧
      (∀ i, Measurable (X i)) ∧
      (∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) ∧
      let μ := ∑ i : Fin n, P[X i]
      let ε := 2 * Real.exp 1 - 1
      0 ≤ ε ∧ ε ≤ 2 * Real.exp 1 - 1 ∧
      Real.exp (-(ε ^ 2 * μ) / (4 * 1)) <
        P.real {ω | μ * (1 + ε) < ∑ i : Fin n, X i ω} := by
  let n : ℕ := 50000
  let p : ℝ := 1 / 1000
  let k : ℕ := 272
  let bernCoord : Measure Bool :=
    (ENNReal.ofReal p) • Measure.dirac true + (ENNReal.ofReal (1 - p)) • Measure.dirac false
  have hp0 : 0 ≤ p := by dsimp [p]; norm_num
  have hp1 : 0 ≤ 1 - p := by dsimp [p]; norm_num
  have hbern_prob : IsProbabilityMeasure bernCoord := by
    refine ⟨?_⟩
    dsimp only [bernCoord]
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add hp0 hp1]
    simp
  have hfin1 : IsFiniteMeasure ((ENNReal.ofReal p) • Measure.dirac true) := ⟨by simp⟩
  have hfin2 : IsFiniteMeasure ((ENNReal.ofReal (1 - p)) • Measure.dirac false) := ⟨by simp⟩
  let Ω := Fin n → Bool
  let P : Measure Ω := Measure.pi fun _ : Fin n ↦ bernCoord
  let X : Fin n → Ω → ℝ := fun i ω ↦ if ω i then 1 else 0
  have hX_indep : iIndepFun X P := by
    refine iIndepFun_pi (μ := fun _ : Fin n ↦ bernCoord)
      (X := fun _ b ↦ if b then (1 : ℝ) else 0) fun _ ↦ measurable_from_top.aemeasurable
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦
    Measurable.comp (g := fun b : Bool ↦ if b then (1 : ℝ) else 0)
      measurable_from_top (measurable_pi_apply i)
  have hX_Icc : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1 := fun i ω ↦ by
    dsimp only [X]; split_ifs <;> constructor <;> norm_num
  have hmean_i : ∀ i : Fin n, P[X i] = p := by
    intro i
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ bernCoord) i
    have hint_eq := integral_map (φ := Function.eval i) (μ := P)
      (measurable_pi_apply i).aemeasurable
      (f := fun b : Bool ↦ if b then (1 : ℝ) else 0) measurable_from_top.aestronglyMeasurable
    change ∫ ω : Ω, (fun b : Bool ↦ if b then (1 : ℝ) else 0) (Function.eval i ω) ∂P = p
    rw [← hint_eq, hmp.map_eq]
    dsimp only [bernCoord]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp [ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal hp1]
  have hμ : ∑ i : Fin n, P[X i] = 50 := by
    simp_rw [hmean_i]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [n, p]
    norm_num
  refine ⟨n, Ω, inferInstance, P, inferInstance, X, hX_indep, hX_meas, hX_Icc, ?_⟩
  dsimp only
  have hε0 : 0 ≤ 2 * Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  refine ⟨hε0, le_rfl, ?_⟩
  rw [hμ]
  let Tmap : Finset (Fin n) → Ω := fun s i ↦ decide (i ∈ s)
  have hT_inj : Set.InjOn Tmap (Finset.powersetCard k (Finset.univ : Finset (Fin n)) :
      Set (Finset (Fin n))) := by
    intro s₁ _ s₂ _ heq
    ext i
    have h := congrFun heq i
    simpa [Tmap] using h
  let Ak : Finset Ω := (Finset.powersetCard k (Finset.univ : Finset (Fin n))).image Tmap
  have hAk_sub :
      (Ak : Set Ω) ⊆ {ω | (50 : ℝ) * (1 + (2 * Real.exp 1 - 1)) < ∑ i : Fin n, X i ω} := by
    intro ω hω
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hω) with ⟨s, hs, rfl⟩
    have hcard : s.card = k := (Finset.mem_powersetCard.mp hs).2
    have hsum_ω : ∑ i : Fin n, X i (Tmap s) = (k : ℝ) := by
      have hterm : ∀ i : Fin n, X i (Tmap s) = if i ∈ s then (1 : ℝ) else 0 := fun i ↦ by
        simp [X, Tmap]
      simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hcard]
    dsimp only [Set.mem_ofPred_eq]
    rw [hsum_ω]
    have h100e : (50 : ℝ) * (1 + (2 * Real.exp 1 - 1)) = 100 * Real.exp 1 := by ring
    have hk272 : (k : ℝ) = 272 := by norm_num [k]
    rw [h100e, hk272]
    linarith [Real.exp_one_lt_d9]
  have hsing : ∀ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      P {Tmap s} = (ENNReal.ofReal p) ^ k * (ENNReal.ofReal (1 - p)) ^ (n - k) := by
    intro s hs
    have hcard : s.card = k := (Finset.mem_powersetCard.mp hs).2
    dsimp only [P]
    rw [Measure.pi_singleton]
    have hprod : (∏ i : Fin n, bernCoord {Tmap s i}) =
        (∏ i ∈ s, bernCoord {Tmap s i}) * (∏ i ∈ sᶜ, bernCoord {Tmap s i}) :=
      (Finset.prod_mul_prod_compl s _).symm
    have hs_prod : ∏ i ∈ s, bernCoord {Tmap s i} = (ENNReal.ofReal p) ^ k := by
      have ht : ∀ i ∈ s, bernCoord {Tmap s i} = ENNReal.ofReal p := fun i hi ↦ by
        have htrue : Tmap s i = true := decide_eq_true hi
        dsimp only [bernCoord]
        rw [htrue, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          Measure.dirac_apply' _ (measurableSet_singleton _),
          Measure.dirac_apply' _ (measurableSet_singleton _)]
        simp
      rw [Finset.prod_congr rfl ht, Finset.prod_const, hcard]
    have hsc_prod : ∏ i ∈ sᶜ, bernCoord {Tmap s i} = (ENNReal.ofReal (1 - p)) ^ (n - k) := by
      have hf : ∀ i ∈ sᶜ, bernCoord {Tmap s i} = ENNReal.ofReal (1 - p) := fun i hi ↦ by
        have hfalse : Tmap s i = false := decide_eq_false (Finset.mem_compl.mp hi)
        dsimp only [bernCoord]
        rw [hfalse, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          Measure.dirac_apply' _ (measurableSet_singleton _),
          Measure.dirac_apply' _ (measurableSet_singleton _)]
        simp
      rw [Finset.prod_congr rfl hf, Finset.prod_const, Finset.card_compl, Fintype.card_fin, hcard]
    rw [hprod, hs_prod, hsc_prod]
  have hAk_meas : P (Ak : Set Ω) =
      ((Nat.choose n k : ℕ) : ENNReal) *
        ((ENNReal.ofReal p) ^ k * (ENNReal.ofReal (1 - p)) ^ (n - k)) := by
    have hbi : (Ak : Set Ω) = ⋃ ω ∈ Ak, ({ω} : Set Ω) := by ext ω; simp
    rw [hbi, measure_biUnion_finset]
    · rw [Finset.sum_image hT_inj]
      have hterm : ∀ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          P {Tmap s} = (ENNReal.ofReal p) ^ k * (ENNReal.ofReal (1 - p)) ^ (n - k) := hsing
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · intro x _ y _ hxy
      exact Set.disjoint_singleton.mpr hxy
    · intro _ _; exact measurableSet_singleton _
  have hAk_real : P.real (Ak : Set Ω) =
      (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
    rw [measureReal_def, hAk_meas, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal hp1,
      mul_assoc]
  have hprob_lb : (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) ≤
      P.real {ω | (50 : ℝ) * (1 + (2 * Real.exp 1 - 1)) < ∑ i : Fin n, X i ω} :=
    hAk_real ▸ measureReal_mono hAk_sub
  have hchoose_lb : ((n - k + 1 : ℕ) : ℝ) ^ k / (k.factorial : ℝ) ≤ (Nat.choose n k : ℝ) := by
    have hdesc : (n - k + 1) ^ k ≤ k.factorial * n.choose k := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact descFactorial_ge_pow n k (by dsimp [n, k]; omega)
    have hdesc_r : ((n - k + 1 : ℕ) : ℝ) ^ k ≤ (k.factorial : ℝ) * (n.choose k : ℝ) := by
      exact_mod_cast hdesc
    exact (div_le_iff₀' (by exact_mod_cast Nat.factorial_pos k)).mpr hdesc_r
  have hfac_ub : (k.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k :=
    factorial_le_exp_sqrt_pow (by dsimp [k]; omega)
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by dsimp [k]; norm_num
  have hp_pos : 0 < p := by dsimp [p]; norm_num
  have hp1_pos : 0 < 1 - p := by dsimp [p]; norm_num
  have hnk_pos : 0 < ((n - k + 1 : ℕ) : ℝ) := by positivity
  have hmain_pos : 0 < ((n - k + 1 : ℕ) : ℝ) ^ k * p ^ k * (1 - p) ^ (n - k) /
      (Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k) :=
    div_pos
      (mul_pos (mul_pos (pow_pos hnk_pos k) (pow_pos hp_pos k)) (pow_pos hp1_pos (n - k)))
      (mul_pos (mul_pos he_pos (Real.sqrt_pos.mpr hk_pos)) (pow_pos (div_pos hk_pos he_pos) k))
  have hprob_analytic_lb :
      ((n - k + 1 : ℕ) : ℝ) ^ k * p ^ k * (1 - p) ^ (n - k) /
        (Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k) ≤
      (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
    have hstep1 :
        ((n - k + 1 : ℕ) : ℝ) ^ k / (Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k) ≤
        (Nat.choose n k : ℝ) := by
      refine le_trans (div_le_div_of_nonneg_left (pow_nonneg hnk_pos.le k)
        (by exact_mod_cast Nat.factorial_pos k) hfac_ub) hchoose_lb
    calc ((n - k + 1 : ℕ) : ℝ) ^ k * p ^ k * (1 - p) ^ (n - k) /
          (Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k)
        = (((n - k + 1 : ℕ) : ℝ) ^ k / (Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k)) *
            (p ^ k * (1 - p) ^ (n - k)) := by
          rw [div_mul_eq_mul_div, mul_assoc]
      _ ≤ (Nat.choose n k : ℝ) * (p ^ k * (1 - p) ^ (n - k)) :=
          mul_le_mul_of_nonneg_right hstep1
            (mul_nonneg (pow_nonneg hp_pos.le k) (pow_nonneg hp1_pos.le (n - k)))
      _ = (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) := (mul_assoc _ _ _).symm
  have hlog_cmp : -((2 * Real.exp 1 - 1) ^ 2 * 50) / (4 * 1) <
      Real.log (((n - k + 1 : ℕ) : ℝ) ^ k * p ^ k * (1 - p) ^ (n - k) /
        (Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k)) := by
    have hrew_expr : ((n - k + 1 : ℕ) : ℝ) ^ k * p ^ k * (1 - p) ^ (n - k) /
          (Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k) =
        (Real.exp 1 * p * ((n - k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ k * (1 - p) ^ (n - k) *
          (Real.exp 1 * Real.sqrt k)⁻¹ := by
      have hbase : ((n - k + 1 : ℕ) : ℝ) * p / ((k : ℝ) / Real.exp 1) =
          Real.exp 1 * p * ((n - k + 1 : ℕ) : ℝ) / (k : ℝ) := by
        field_simp [hk_pos.ne', he_pos.ne']
      have hpow_eq : ((n - k + 1 : ℕ) : ℝ) ^ k * p ^ k / ((k : ℝ) / Real.exp 1) ^ k =
          (Real.exp 1 * p * ((n - k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ k := by
        rw [← mul_pow, ← div_pow, hbase]
      rw [← hpow_eq, div_eq_mul_inv, mul_inv, mul_comm (Real.exp 1 * Real.sqrt k)⁻¹, ← mul_assoc,
        mul_right_comm (((n - k + 1 : ℕ) : ℝ) ^ k * p ^ k) ((1 - p) ^ (n - k))
          (((k : ℝ) / Real.exp 1) ^ k)⁻¹,
        ← div_eq_mul_inv (((n - k + 1 : ℕ) : ℝ) ^ k * p ^ k) (((k : ℝ) / Real.exp 1) ^ k)]
    rw [hrew_expr]
    have hterm1_pos : 0 < Real.exp 1 * p * ((n - k + 1 : ℕ) : ℝ) / (k : ℝ) :=
      div_pos (mul_pos (mul_pos he_pos hp_pos) hnk_pos) hk_pos
    have hterm2_pos : 0 < 1 - p := hp1_pos
    have hterm3_pos : 0 < (Real.exp 1 * Real.sqrt k)⁻¹ :=
      inv_pos.mpr (mul_pos he_pos (Real.sqrt_pos.mpr hk_pos))
    rw [Real.log_mul (mul_pos (pow_pos hterm1_pos k) (pow_pos hterm2_pos (n - k))).ne'
        hterm3_pos.ne',
      Real.log_mul (pow_pos hterm1_pos k).ne' (pow_pos hterm2_pos (n - k)).ne',
      Real.log_pow, Real.log_pow, Real.log_inv,
      Real.log_mul he_pos.ne' (Real.sqrt_pos.mpr hk_pos).ne', Real.log_exp,
      Real.log_sqrt hk_pos.le]
    have hlog_ratio : Real.log ((k : ℝ) / (p * ((n - k + 1 : ℕ) : ℝ))) ≤
        Real.log 2 + (k : ℝ) / (2 * Real.exp 1 * p * ((n - k + 1 : ℕ) : ℝ)) := by
      have harg_eq : (k : ℝ) / (p * ((n - k + 1 : ℕ) : ℝ)) =
          (2 * Real.exp 1) * ((k : ℝ) / (2 * Real.exp 1 * p * ((n - k + 1 : ℕ) : ℝ))) := by
        field_simp [he_pos.ne', hp_pos.ne', hnk_pos.ne']
      have hz_pos : 0 < (k : ℝ) / (2 * Real.exp 1 * p * ((n - k + 1 : ℕ) : ℝ)) := by positivity
      rw [harg_eq, Real.log_mul (by positivity) hz_pos.ne',
        Real.log_mul (by norm_num) he_pos.ne', Real.log_exp]
      linarith [Real.log_le_sub_one_of_pos hz_pos]
    have hlog1 : Real.log (Real.exp 1 * p * ((n - k + 1 : ℕ) : ℝ) / (k : ℝ)) =
        1 - Real.log ((k : ℝ) / (p * ((n - k + 1 : ℕ) : ℝ))) := by
      have heq1 : Real.exp 1 * p * ((n - k + 1 : ℕ) : ℝ) / (k : ℝ) =
          Real.exp 1 * ((k : ℝ) / (p * ((n - k + 1 : ℕ) : ℝ)))⁻¹ := by
        field_simp [hk_pos.ne', hp_pos.ne', hnk_pos.ne']
      rw [heq1, Real.log_mul he_pos.ne' (inv_pos.mpr (by positivity)).ne',
        Real.log_exp, Real.log_inv]
      ring
    have hlog1_lb : 1 - 0.6931471808 -
        (k : ℝ) / (2 * 2.7182818283 * p * ((n - k + 1 : ℕ) : ℝ)) ≤
        Real.log (Real.exp 1 * p * ((n - k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      have hdiv_e : (k : ℝ) / (2 * Real.exp 1 * p * ((n - k + 1 : ℕ) : ℝ)) ≤
          (k : ℝ) / (2 * 2.7182818283 * p * ((n - k + 1 : ℕ) : ℝ)) := by
        gcongr; exact Real.exp_one_gt_d9.le
      linarith [Real.log_two_lt_d9]
    have hlog1p_lb : -p / (1 - p) ≤ Real.log (1 - p) := by
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hterm2_pos)
      rw [Real.log_inv] at hinv
      have hsub : (1 - p)⁻¹ - 1 = p / (1 - p) := by
        field_simp [hterm2_pos.ne']
        ring
      linarith
    have hlogk_ub : Real.log (k : ℝ) ≤ 9 * 0.6931471808 := by
      have hk29 : (k : ℝ) ≤ (2 : ℝ) ^ 9 := by dsimp [k]; norm_num
      have h1 : Real.log (k : ℝ) ≤ 9 * Real.log 2 := by
        calc Real.log (k : ℝ) ≤ Real.log ((2 : ℝ) ^ 9) := Real.log_le_log hk_pos hk29
          _ = 9 * Real.log 2 := by rw [Real.log_pow]; norm_num
      have h2 : 9 * Real.log 2 < 9 * 0.6931471808 :=
        mul_lt_mul_of_pos_left Real.log_two_lt_d9 (by norm_num)
      exact h1.trans h2.le
    have hrhs_ub : -((2 * Real.exp 1 - 1) ^ 2 * 50) / (4 * 1) <
        -((2 * 2.7182818283 - 1) ^ 2 * 50) / 4 := by
      have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have hsq : (2 * (2.7182818283 : ℝ) - 1) ^ 2 < (2 * Real.exp 1 - 1) ^ 2 := by
        nlinarith
      linarith
    have hnk_cast : ((n - k + 1 : ℕ) : ℝ) = 49729 := by norm_num [n, k]
    have hnmk_cast : ((n - k : ℕ) : ℝ) = 49728 := by norm_num [n, k]
    have hk_cast : (k : ℝ) = 272 := by norm_num [k]
    have hp_cast : p = 1 / 1000 := rfl
    have htermA : (272 : ℝ) * (1 - 0.6931471808 -
          272 / (2 * 2.7182818283 * (1 / 1000) * 49729)) ≤
        (k : ℝ) * Real.log (Real.exp 1 * p * ((n - k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      rw [hk_cast, hp_cast, hnk_cast] at hlog1_lb ⊢
      exact mul_le_mul_of_nonneg_left hlog1_lb (by norm_num)
    have htermB :
        (49728 : ℝ) * (-(1 / 1000) / (1 - 1 / 1000)) ≤ ((n - k : ℕ) : ℝ) * Real.log (1 - p) := by
      rw [hnmk_cast, hp_cast]
      exact mul_le_mul_of_nonneg_left hlog1p_lb (by norm_num)
    have htermC : -(1 + 9 * 0.6931471808 / 2) ≤ -(1 + Real.log (k : ℝ) / 2) := by
      linarith [hlogk_ub]
    have hnum_cmp : -((2 * (2.7182818283 : ℝ) - 1) ^ 2 * 50) / 4 <
        272 * (1 - 0.6931471808 -
          272 / (2 * 2.7182818283 * (1 / 1000) * 49729)) +
        49728 * (-(1 / 1000) / (1 - 1 / 1000)) -
        (1 + 9 * 0.6931471808 / 2) := by
      norm_num
    linarith
  have hexp_lt : Real.exp (-((2 * Real.exp 1 - 1) ^ 2 * 50) / (4 * 1)) <
      ((n - k + 1 : ℕ) : ℝ) ^ k * p ^ k * (1 - p) ^ (n - k) /
        (Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k) :=
    (Real.exp_lt_exp.mpr hlog_cmp).trans_eq (Real.exp_log hmain_pos)
  exact hexp_lt.trans_le (hprob_analytic_lb.trans hprob_lb)

private abbrev unitSingleActionModel
    (T : ℕ) (hT : 0 < T) (cVal : ℝ) (hcVal : 0 < cVal)
    (p1 : ℝ) (hp1_nn : 0 ≤ p1) (hp1_le : p1 ≤ 1)
    (wVal wMax : ℝ) (hwVal : 0 ≤ wVal) (hwLe : wVal ≤ wMax) (hwMax : 0 < wMax)
    (aVal aMax : ℝ) (haVal : 0 ≤ aVal) (haLe : aVal ≤ aMax) (haMax : 0 < aMax) :
    ReusableResourceModel Unit Unit (Fin 2) Bool where
  T := T
  hT := hT
  c := fun _ ↦ cVal
  hc_pos := fun _ ↦ hcVal
  jNull := 0
  kNull := false
  p := fun j ↦ if j = 1 then p1 else 1 - p1
  hp := by
    rw [isProbDist_iff]
    refine ⟨fun j ↦ by fin_cases j <;> simp <;> linarith, ?_⟩
    rw [Fin.sum_univ_two]; simp
  w := fun _ j k ↦ if j = 1 ∧ k = true then wVal else 0
  a := fun _ j k ↦ if j = 1 ∧ k = true then aVal else 0
  dMax := 1
  tailProb := fun _ s ↦ if s ≤ 1 then 1 else 0
  d := fun _ ↦ 1
  wMax := wMax
  hwMax := hwMax
  aMax := aMax
  haMax := haMax
  hw_nonneg := fun _ j k ↦ by split_ifs <;> linarith
  hw_le := fun _ j k ↦ by split_ifs <;> linarith [hwMax.le]
  ha_nonneg := fun _ j k ↦ by split_ifs <;> linarith
  ha_le := fun _ j k ↦ by split_ifs <;> linarith [haMax.le]
  hd_pos := fun _ ↦ zero_lt_one
  hd_eq := fun _ ↦ by rw [Finset.Icc_self, Finset.sum_singleton, ite_eq_left le_rfl]
  htail_nonneg := fun _ s ↦ by split_ifs <;> norm_num
  htail_le_one := fun _ s ↦ by split_ifs <;> norm_num
  htail_anti := fun _ a b hab ↦ by dsimp only; split_ifs <;> first | omega | norm_num
  htail_zero := fun _ s hs ↦ ite_eq_right (by omega)
  hw_jNull := fun _ k ↦ by simp
  ha_jNull := fun _ k ↦ by simp
  hw_kNull := fun _ j ↦ by simp
  ha_kNull := fun _ j ↦ by simp

/-- **Erratum Counterexample 2 (Lemma 3.3 Proof Dropping `a_{ijk}` and `\epsilon^{(r)}_x \ge
\epsilon`)** (Appendix B, lines 648 & 727):
(1) Dropping `a_{ijk}` in line 648 fails the claimed mean bound `\gamma / (d_i (1 + \epsilon_x))`
when `a_{ijk} < a_{\max}` (`c = 1`, `a_{\max} = 2`, `a = 1 / 2`, `\gamma = 1 / 2`).
(2) `witnessModel` and `witnessSchedule` violate line 727's claim `\epsilon^{(r)}_x \ge \epsilon`
at `r = 0` (`epsX < S.eps`). -/
theorem errata_lemma33_proof_counterexample :
    (∃ (M : ReusableResourceModel Unit Unit (Fin 2) Bool) (xStar : Fin 2 → Bool → ℝ),
      IsLPSSFeasible M xStar (lpssOptVal M) ∧
      ∀ εx : ℝ, 0 ≤ εx →
        gammaParam M / (M.d () * (1 + εx)) <
          ∑ j : Fin 2, ∑ k : Bool, M.p j * (xStar j k / (1 + εx))) ∧
    (let NI := ((Fintype.card Unit + Fintype.card Unit : ℕ) : ℝ)
     let η := (witnessSchedule.eps / (8 * NI * (witnessSchedule.l : ℝ))) ^ 4
     epsX witnessModel witnessSchedule η 0 < witnessSchedule.eps) := by
  refine ⟨?_, ?_⟩
  · let M := unitSingleActionModel 100 (by omega) 1 zero_lt_one 1 zero_le_one le_rfl
      1 1 zero_le_one le_rfl zero_lt_one (1 / 2) 2 (by norm_num) (by norm_num) (by norm_num)
    let xStar : Fin 2 → Bool → ℝ := fun _ k ↦ if k then 1 else 0
    have hfeas : IsLPSSFeasible M xStar 1 := by
      rw [isLPSSFeasible_iff]
      refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_,
        fun _ k ↦ by dsimp [xStar]; split_ifs <;> norm_num⟩
      · simp [M, xStar]
      · simp [M, xStar]; norm_num
      · simp [xStar]
    have hlpss1 : lpssOptVal M = 1 :=
      le_antisymm (lpssOptVal_le_wMax M) (le_lpssOptVal_of_isLPSSFeasible M hfeas)
    have hγ : gammaParam M = 1 / 2 := by
      rw [gammaParam_def, hlpss1]
      simp only [Finset.univ_unique, Finset.inf'_singleton, M]
      norm_num
    refine ⟨M, xStar, hlpss1 ▸ hfeas, fun εx hεx ↦ ?_⟩
    rw [hγ]
    have hsum : ∑ j : Fin 2, ∑ k : Bool, M.p j * (xStar j k / (1 + εx)) = 1 / (1 + εx) := by
      simp [M, xStar]
    rw [hsum]
    change (1 / 2 : ℝ) / (1 * (1 + εx)) < 1 / (1 + εx)
    rw [one_mul]
    exact div_lt_div_of_pos_right (by norm_num) (by linarith)
  · intro NI η
    have hlpss1 : lpssOptVal witnessModel = 1 := lpssOptVal_detBoolModel (by omega) (by omega)
    have hγ_eq : gammaParam witnessModel = 800000000 := by
      rw [gammaParam_def, hlpss1]
      simp only [Finset.univ_unique, Finset.inf'_singleton]
      rw [witnessModel_def, detBoolModel_c, detBoolModel_aMax, detBoolModel_T, detBoolModel_wMax]
      norm_num
    have heps : witnessSchedule.eps = 1 / 128 := by
      rw [StageSchedule.eps_def, witnessSchedule_l]; norm_num
    have hNI : NI = 2 := by norm_num [NI]
    have hη : η = (1 / 14336 : ℝ) ^ 4 := by
      dsimp only [η]
      rw [heps, hNI, witnessSchedule_l]
      norm_num
    have hlog_lt : Real.log (2 * NI / η) < 45 := by
      have harg_eq : 2 * NI / η = 4 * (14336 : ℝ) ^ 4 := by
        rw [hNI, hη]; norm_num
      rw [harg_eq, Real.log_lt_iff_lt_exp (by norm_num)]
      have hexp1 : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hpow : (27 / 10 : ℝ) ^ 45 < Real.exp 1 ^ 45 := by gcongr
      have hexp45 : Real.exp 1 ^ 45 = Real.exp 45 := by
        rw [← Real.exp_nat_mul]; norm_num
      linarith [show (4 : ℝ) * (14336 : ℝ) ^ 4 < (27 / 10 : ℝ) ^ 45 by norm_num]
    rw [epsX_def, hγ_eq, heps]
    have hprev_ge : (10000000 : ℝ) ≤ (witnessSchedule.prevLen 0 : ℝ) := by
      have := witnessSchedule.prevLen_ge_tBase 0
      rw [witnessSchedule_tBase] at this
      exact_mod_cast this
    have hT : (witnessModel.T : ℝ) = 1280000000 := by
      rw [witnessModel_def, detBoolModel_T]; norm_num
    have hlog_nn : 0 ≤ Real.log (2 * NI / η) := by
      rw [hNI, hη]
      exact Real.log_nonneg (by norm_num)
    have hinside : 4 * (witnessModel.T : ℝ) * Real.log (2 * NI / η) /
        ((witnessSchedule.prevLen 0 : ℝ) * 800000000) < (1 / 128 : ℝ) ^ 2 := by
      have hdiv : 4 * (witnessModel.T : ℝ) * Real.log (2 * NI / η) /
            ((witnessSchedule.prevLen 0 : ℝ) * 800000000) ≤
          4 * (1280000000 : ℝ) * Real.log (2 * NI / η) / (10000000 * 800000000) := by
        rw [hT]
        exact div_le_div_of_nonneg_left (by positivity) (by norm_num)
          (mul_le_mul_of_nonneg_right hprev_ge (by norm_num))
      have hnum : 4 * (1280000000 : ℝ) * Real.log (2 * NI / η) / (10000000 * 800000000) <
          4 * (1280000000 : ℝ) * 45 / (10000000 * 800000000) :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlog_lt (by norm_num)) (by norm_num)
      linarith [hdiv, hnum]
    calc Real.sqrt (4 * (witnessModel.T : ℝ) * Real.log (2 * NI / η) /
          ((witnessSchedule.prevLen 0 : ℝ) * 800000000))
        < Real.sqrt ((1 / 128 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hinside
      _ = 1 / 128 := Real.sqrt_sq (by norm_num)

/-- **Erratum Counterexample 3 (Algorithm 1 Line 307 Deterministic Means vs Realized
Outcomes)** (`\label{alg:one}`, line 307 vs lines 240 & 798–832): on a stochastic instance where
realized rewards take values `{0, 2}` with mean `w = 1` (`w_{\max} = 2`), substituting the
deterministic mean `w` from Line 307 into `(1 - \epsilon_z)^{Z / w_{\max}}` at `\epsilon_z = 4 / 5`
gives `(1 - \epsilon_z)^{w / w_{\max}} = 1 / \sqrt{5} < 1 / 2 = \Pr(Z \le 0)`, failing to
dominate the shortfall indicator. -/
theorem errata_alg1_line307_counterexample :
    let μ : Measure Bool := (1 / 2 : ENNReal) • Measure.dirac true +
      (1 / 2 : ENNReal) • Measure.dirac false
    ∃ (M : ReusableResourceModel Unit Unit (Fin 2) Bool) (inst : StochasticInstance M Bool μ),
      M.wMax = 2 ∧ M.w () 1 true = 1 ∧
      let εz : ℝ := 4 / 5
      (1 - εz) ^ (M.w () 1 true / M.wMax) <
        μ.real {ω | inst.reward ⟨0, M.hT⟩ () (inst.arrival ⟨0, M.hT⟩ ω) true ω ≤ 0} := by
  let μ : Measure Bool := (1 / 2 : ENNReal) • Measure.dirac true +
    (1 / 2 : ENNReal) • Measure.dirac false
  have hfin1 : IsFiniteMeasure ((1 / 2 : ENNReal) • Measure.dirac true) := ⟨by simp⟩
  have hfin2 : IsFiniteMeasure ((1 / 2 : ENNReal) • Measure.dirac false) := ⟨by simp⟩
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    dsimp only [μ]
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, mul_one]
    exact ENNReal.add_halves 1
  let M := unitSingleActionModel 1 (by omega) 1 zero_lt_one 1 zero_le_one le_rfl
    1 2 zero_le_one (by norm_num) (by norm_num) 1 1 zero_le_one le_rfl zero_lt_one
  let inst : StochasticInstance M Bool μ :=
    { hP := hprob
      arrival := fun _ _ ↦ 1
      reward := fun _ _ j k ω ↦ if j = 1 ∧ k = true then (if ω then 2 else 0) else 0
      usage := fun _ _ j k _ ↦ if j = 1 ∧ k = true then 1 else 0
      duration := fun _ _ _ ↦ 1
      arrival_meas := fun _ ↦ measurable_const
      reward_meas := fun _ _ _ _ ↦ measurable_from_top
      usage_meas := fun _ _ _ _ ↦ measurable_const
      duration_meas := fun _ _ ↦ measurable_const
      arrival_indep := iIndepFun_const_fun (1 : Fin 2)
      arrival_law := fun _ j ↦ by
        fin_cases j
        · have hemp : {ω : Bool | (1 : Fin 2) = ⟨0, by decide⟩} = ∅ := by ext; simp
          rw [hemp]; simp [M]
        · have huniv : {ω : Bool | (1 : Fin 2) = ⟨1, by decide⟩} = Set.univ := by ext; simp
          rw [huniv, probReal_univ]; simp [M]
      reward_bounds := fun _ _ j k ω ↦ by
        dsimp only [M, unitSingleActionModel]; split_ifs <;> norm_num
      usage_bounds := fun _ _ j k _ ↦ by
        dsimp only [M, unitSingleActionModel]; split_ifs <;> norm_num
      duration_bound := fun _ _ _ ↦ le_rfl
      reward_mean := fun _ _ j k ↦ by
        dsimp only [μ, M, unitSingleActionModel]
        rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
          integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
        simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
        by_cases hjk : j = 1 ∧ k = true
        · simp [hjk]
        · simp [hjk]
      usage_mean := fun _ _ j k ↦ by
        rw [integral_const, smul_eq_mul, measureReal_def, hprob.measure_univ,
          ENNReal.toReal_one, one_mul]
      duration_tail := fun _ _ s ↦ by
        dsimp only [M, unitSingleActionModel]
        by_cases hs : s ≤ 1
        · have huniv : {ω : Bool | s ≤ 1} = Set.univ := by ext; simp [hs]
          rw [huniv, probReal_univ, ite_eq_left hs]
        · have hemp : {ω : Bool | s ≤ 1} = ∅ := by ext; simp [hs]
          rw [hemp, measureReal_empty, ite_eq_right hs]
      duration_indep_usage := fun _ _ _ _ ↦ indepFun_const_left _ _ }
  refine ⟨M, inst, rfl, rfl, ?_⟩
  have hset : {ω : Bool | inst.reward ⟨0, M.hT⟩ () (inst.arrival ⟨0, M.hT⟩ ω) true ω ≤ 0} =
      {false} := by
    ext ω; cases ω <;> simp [inst]
  have hmeas_false : μ.real {false} = 1 / 2 := by
    rw [measureReal_def]
    dsimp only [μ]
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  rw [hset, hmeas_false]
  have hbase : (1 - (4 / 5 : ℝ)) ^ ((1 : ℝ) / 2) = Real.sqrt (1 / 5) := by
    rw [show (1 - (4 / 5 : ℝ)) = 1 / 5 by norm_num, Real.sqrt_eq_rpow]
  change (1 - (4 / 5 : ℝ)) ^ ((1 : ℝ) / 2) < 1 / 2
  rw [hbase, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)

/-- **Erratum Counterexample 4 (Lemma A.2 Unbuffered Stage-`r` Bound)** (Appendix C, lines
743–748): when Algorithm `S` leaves `\bar{d} = 100` buffer steps unserved (`\lambda^{(0)} = 1`,
`t^{(0)} = 200`, `w_{\max} = 1`, `\epsilon = 1 / 4`), every realization has stage-`0` reward at
most `100`, strictly below both `t^{(0)} \lambda^{(0)} (1 - \epsilon^{(0)}_z) / (1 + \epsilon)`
and the stated unbuffered threshold `t^{(0)} \lambda^{(0)} (1 - \epsilon^{(0)}_z)` (`> 120`) on
the entire probability space (failure probability `1`), violating Lemma A.2 unless the
`-\bar{d} w_{\max}` buffer loss is subtracted. -/
theorem errata_lemmaA2_truncation_counterexample :
    let M := detBoolModel 800 1200 (by omega) (by omega)
    let S : StageSchedule M.T := ⟨2, by omega, 200, by omega, rfl⟩
    let inst := detBoolInstance 800 1200 (by omega) (by omega)
    let pIndep := detBoolProcessIndep 800 1200 (by omega) (by omega)
    let dBar : ℕ := 100
    let η_sub : ℝ := 1 / 2
    let xStar : Fin 2 → Bool → ℝ := fun _ k ↦ if k then 1 else 0
    let hr : (0 : ℕ) < S.l := by dsimp [S]; omega
    IsLPSSFeasible M xStar 1 ∧
    HasTailBound M 0 dBar ∧
    2 * dBar ≤ S.tBase ∧
    epsZ M S η_sub 0 1 ≤ 1 / 2 ∧
    (∀ ω : Fin 800 → ℝ,
      ∑ τ : Fin (S.stageLen 0),
        stageZ inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) () τ ω <
      (S.stageLen 0 : ℝ) * 1 * (1 - epsZ M S η_sub 0 1) / (1 + S.eps) ∧
      ∑ τ : Fin (S.stageLen 0),
        stageZ inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) () τ ω <
      (S.stageLen 0 : ℝ) * 1 * (1 - epsZ M S η_sub 0 1)) ∧
    (uniformProdProb 800).real {ω |
      ∑ τ : Fin (S.stageLen 0),
        stageZ inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) () τ ω <
      (S.stageLen 0 : ℝ) * 1 * (1 - epsZ M S η_sub 0 1)} = 1 := by
  intro M S inst pIndep dBar η_sub xStar hr
  have hfeas : IsLPSSFeasible M xStar 1 :=
    detBoolModel_isLPSSFeasible 800 1200 (by omega) (by omega)
  have htail : HasTailBound M 0 dBar := by
    rw [hasTailBound_iff]
    refine ⟨le_rfl, zero_lt_one, ?_, fun _ ↦ ?_⟩
    · rw [detBoolModel_T]; dsimp [dBar]; omega
    · refine Finset.sum_nonpos fun s hs ↦ ?_
      have hs101 : 101 ≤ s := (Finset.mem_Icc.mp hs).1
      have hnot : ¬ (s ≤ 1) := by omega
      dsimp only [M]
      rw [detBoolModel_tailProb, ite_eq_right hnot]
  have hdBar_le : 2 * dBar ≤ S.tBase := by dsimp [S, dBar]; omega
  have heps : S.eps = 1 / 4 := by rw [StageSchedule.eps_def]; dsimp [S]; norm_num
  have hlen : S.stageLen 0 = 200 := by simp [S, StageSchedule.stageLen_def]
  have hez_lt : epsZ M S η_sub 0 1 < 1 / 4 := by
    rw [epsZ_def]
    have hNI : ((Fintype.card Unit + Fintype.card Unit : ℕ) : ℝ) = 2 := by norm_num
    rw [hNI, heps, hlen, detBoolModel_wMax]
    dsimp [S, η_sub]
    rw [ite_eq_left zero_lt_one]
    have hlog16 : Real.log (2 * 2 * 2 / (1 / 2)) < 3 := by
      have harg_eq : (2 : ℝ) * 2 * 2 / (1 / 2) = 16 := by norm_num
      rw [harg_eq, Real.log_lt_iff_lt_exp (by norm_num)]
      have hexp3 : (27 / 10 : ℝ) ^ 3 < Real.exp 1 ^ 3 := by
        have : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        gcongr
      have hexp3_eq : Real.exp 1 ^ 3 = Real.exp 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      linarith [show (16 : ℝ) < (27 / 10 : ℝ) ^ 3 by norm_num]
    have hinside : 2 * 1 * (1 + 1 / 4) * Real.log (2 * 2 * 2 / (1 / 2)) / (200 * 1) <
        (1 / 4 : ℝ) ^ 2 := by
      linarith
    calc Real.sqrt (2 * 1 * (1 + 1 / 4) * Real.log (2 * 2 * 2 / (1 / 2)) / (200 * 1))
        < Real.sqrt ((1 / 4 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hinside
      _ = 1 / 4 := Real.sqrt_sq (by norm_num)
  have hez_le : epsZ M S η_sub 0 1 ≤ 1 / 2 := by linarith
  have hω_lt : ∀ ω : Fin 800 → ℝ,
      ∑ τ : Fin (S.stageLen 0),
        stageZ inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) () τ ω <
      (S.stageLen 0 : ℝ) * 1 * (1 - epsZ M S η_sub 0 1) / (1 + S.eps) ∧
      ∑ τ : Fin (S.stageLen 0),
        stageZ inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) () τ ω <
      (S.stageLen 0 : ℝ) * 1 * (1 - epsZ M S η_sub 0 1) := by
    intro ω
    have hsum_le : ∑ τ : Fin (S.stageLen 0),
        stageZ inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) () τ ω ≤ 100 := by
      have hterm_le : ∀ τ : Fin (S.stageLen 0),
          stageZ inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) () τ ω ≤
            if τ.val < 100 then 1 else 0 := by
        intro τ
        by_cases hτ : τ.val < 100
        · rw [ite_eq_left hτ, stageZ_def]
          exact (inst.reward_bounds _ () _ _ ω).2
        · rw [ite_eq_right hτ]
          have hlen200 : S.stageLen 0 = 200 := hlen
          have hbuf : ¬ (τ.val + dBar < S.stageLen 0) := by dsimp [dBar]; omega
          have hnull : staticStageActions inst pIndep S dBar xStar hr ω τ = M.kNull := by
            rw [staticStageActions_apply, ite_eq_right hbuf]
          have hkNull : M.kNull = false := detBoolModel_kNull 800 1200 (by omega) (by omega)
          rw [stageZ_def, hnull, hkNull]
          dsimp only [inst]
          rw [detBoolInstance_reward]
          simp
      calc ∑ τ : Fin (S.stageLen 0),
            stageZ inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) () τ ω
          ≤ ∑ τ : Fin (S.stageLen 0), if τ.val < 100 then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun τ _ ↦ hterm_le τ
        _ = ((Finset.univ.filter (fun τ : Fin (S.stageLen 0) ↦ τ.val < 100)).card : ℝ) := by
            simp [Finset.sum_boole]
        _ ≤ 100 := by
            have hcard : (Finset.univ.filter (fun τ : Fin (S.stageLen 0) ↦ τ.val < 100)).card ≤
                100 := by
              have hinj : Set.InjOn Fin.val (Finset.univ.filter
                  (fun τ : Fin (S.stageLen 0) ↦ τ.val < 100) : Set (Fin (S.stageLen 0))) :=
                fun _ _ _ _ h ↦ Fin.ext h
              rw [← Finset.card_image_of_injOn hinj]
              refine (Finset.card_le_card fun x hx ↦ ?_).trans_eq (Finset.card_range 100)
              rcases Finset.mem_image.mp hx with ⟨τ, hτ, rfl⟩
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hτ).2
            exact_mod_cast hcard
    have hbound1 : (100 : ℝ) < (S.stageLen 0 : ℝ) * 1 * (1 - epsZ M S η_sub 0 1) / (1 + S.eps) := by
      rw [hlen, heps]
      norm_num at hez_lt ⊢
      linarith
    have hbound2 : (100 : ℝ) < (S.stageLen 0 : ℝ) * 1 * (1 - epsZ M S η_sub 0 1) := by
      rw [hlen]
      norm_num at hez_lt ⊢
      linarith
    exact ⟨hsum_le.trans_lt hbound1, hsum_le.trans_lt hbound2⟩
  refine ⟨hfeas, htail, hdBar_le, hez_le, hω_lt, ?_⟩
  have huniv : {ω : Fin 800 → ℝ |
      ∑ τ : Fin (S.stageLen 0),
        stageZ inst S hr (staticStageActions inst pIndep S dBar xStar hr ω) () τ ω <
      (S.stageLen 0 : ℝ) * 1 * (1 - epsZ M S η_sub 0 1)} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact (hω_lt ω).2
  have _ : IsProbabilityMeasure (uniformProdProb 800) := instUniformProdProb 800
  rw [huniv, probReal_univ]

/-- **Erratum Counterexample 5 (Carryover MGF Reversed Jensen Step)** (Appendix C, lines
754 & 801): replacing `\mathbb{E}[(1 + \epsilon)^Y]` by `(1 + \epsilon)^{\mathbb{E}[Y]}`
applies Jensen's inequality in the wrong direction for the convex function `x \mapsto (1 +
\epsilon)^x`. For a uniform `{0, 1}` random variable `Y` and `\epsilon = 1 / 2`,
`(1 + \epsilon)^{\mathbb{E}[Y]} = \sqrt{3 / 2} < 5 / 4 = \mathbb{E}[(1 + \epsilon)^Y]`. -/
theorem errata_carryover_jensen_counterexample :
    let μ : Measure Bool := (1 / 2 : ENNReal) • Measure.dirac true +
      (1 / 2 : ENNReal) • Measure.dirac false
    let Y : Bool → ℝ := fun b ↦ if b then 1 else 0
    let ε : ℝ := 1 / 2
    IsProbabilityMeasure μ ∧
    (1 + ε) ^ (∫ b, Y b ∂μ) < ∫ b, (1 + ε) ^ Y b ∂μ := by
  let μ : Measure Bool := (1 / 2 : ENNReal) • Measure.dirac true +
    (1 / 2 : ENNReal) • Measure.dirac false
  let Y : Bool → ℝ := fun b ↦ if b then 1 else 0
  let ε : ℝ := 1 / 2
  have hfin1 : IsFiniteMeasure ((1 / 2 : ENNReal) • Measure.dirac true) := ⟨by simp⟩
  have hfin2 : IsFiniteMeasure ((1 / 2 : ENNReal) • Measure.dirac false) := ⟨by simp⟩
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    dsimp only [μ]
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, mul_one]
    exact ENNReal.add_halves 1
  have hEY : ∫ b, Y b ∂μ = 1 / 2 := by
    dsimp only [μ, Y]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
    simp
  have hEMGF : ∫ b, (1 + ε) ^ Y b ∂μ = 5 / 4 := by
    dsimp only [μ, Y, ε]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
    simp
    norm_num
  refine ⟨hprob, ?_⟩
  rw [hEY, hEMGF]
  have h1e : 1 + ε = 3 / 2 := by dsimp [ε]; norm_num
  rw [h1e, ← Real.sqrt_eq_rpow]
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]
  exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)

/-- **Erratum Counterexample 6 (`oeq:unionZ` Missing `1 / (1 + \epsilon)` Factor)** (Appendix C,
line 817): omitting `1 / (1 + \epsilon)` from the denominator exponent `(1 - \epsilon_z)
t^{(r)} \lambda^{(r)} / w_{\max}` while keeping `1 / (1 + \epsilon)` in the step drift factor
causes the `s = 0` potential ratio to exceed `1` (at `\epsilon = 1 / 2`, `\epsilon_z = 1 / 4`,
`t^{(r)} = 4`, `\lambda = w_{\max} = 1`), whereas the repaired factor `< 1` bounds the shortfall
probability. -/
theorem errata_unionZ_exponent_counterexample :
    let ε : ℝ := 1 / 2
    let ez : ℝ := 1 / 4
    let len : ℕ := 4
    let lam : ℝ := 1
    let wMax : ℝ := 1
    (1 : ℝ) <
      (∏ _τ ∈ Finset.range len, (1 - ez * (lam / (wMax * (1 + ε))))) /
        (1 - ez) ^ ((1 - ez) * (len : ℝ) * lam / wMax) ∧
    (∏ _τ ∈ Finset.range len, (1 - ez * (lam / (wMax * (1 + ε))))) /
        (1 - ez) ^ ((1 - ez) * (len : ℝ) * lam / (wMax * (1 + ε))) < 1 := by
  intro ε ez len lam wMax
  have hnum : ∏ _τ ∈ Finset.range len, (1 - ez * (lam / (wMax * (1 + ε)))) = 625 / 1296 := by
    rw [Finset.prod_const, Finset.card_range]
    dsimp only [ε, ez, len, lam, wMax]
    norm_num
  have hden1 : (1 - ez) ^ ((1 - ez) * (len : ℝ) * lam / wMax) = 27 / 64 := by
    have hexp : (1 - ez) * (len : ℝ) * lam / wMax = (3 : ℕ) := by
      dsimp only [ez, len, lam, wMax]; norm_num
    rw [hexp, Real.rpow_natCast]
    dsimp only [ez]; norm_num
  have hden2 : (1 - ez) ^ ((1 - ez) * (len : ℝ) * lam / (wMax * (1 + ε))) = 9 / 16 := by
    have hexp : (1 - ez) * (len : ℝ) * lam / (wMax * (1 + ε)) = (2 : ℕ) := by
      dsimp only [ε, ez, len, lam, wMax]; norm_num
    rw [hexp, Real.rpow_natCast]
    dsimp only [ez]; norm_num
  rw [hnum, hden1, hden2]
  constructor <;> norm_num

/-- **Erratum Counterexample 7 (Lemma 3.2 Missing `\delta \le \gamma` Condition)**
(`\label{olem:3.2}`, lines 188–190 & 522–531): Assumption 1 assumes only
`\delta \in (0, 1)` and `\bar{d}(\delta) \le T`. When `\delta > \gamma` and `T \lambda^* <
\bar{d}(\delta) w_{\max}`, both `(1 - \delta / \gamma)` and `(T \lambda^* - \bar{d} w_{\max})`
are negative, making `(1 - \delta / \gamma)(T \lambda^* - \bar{d} w_{\max}) = 399 / 40 > 2 / 25
= T \tilde{\lambda}^*`. -/
theorem errata_lemma32_delta_le_gamma_counterexample :
    ∃ (M : ReusableResourceModel Unit Unit (Fin 2) Bool),
      let δ : ℝ := 1 / 2
      let dBar : ℕ := 2
      0 < δ ∧ HasTailBound M δ dBar ∧ gammaParam M < δ ∧
      (M.T : ℝ) * lpssOptVal M <
        (1 - δ / gammaParam M) * ((M.T : ℝ) * lpeOptVal M - (dBar : ℝ) * M.wMax) := by
  let M : ReusableResourceModel Unit Unit (Fin 2) Bool :=
    { T := 2, hT := by omega, c := fun _ ↦ 1 / 10, hc_pos := fun _ ↦ by norm_num
      jNull := 0, kNull := false, p := fun j ↦ if j = 1 then 1 else 0
      hp := by rw [isProbDist_iff]; exact ⟨fun j ↦ by split_ifs <;> norm_num, by simp⟩
      w := fun _ j k ↦ if j = 1 ∧ k = true then 1 else 0
      a := fun _ j k ↦ if j = 1 ∧ k = true then 1 else 0
      dMax := 4, tailProb := fun _ s ↦ if s ≤ 2 then 1 else if s ≤ 4 then 1 / 4 else 0
      d := fun _ ↦ 5 / 2, wMax := 1, hwMax := zero_lt_one, aMax := 1, haMax := zero_lt_one
      hw_nonneg := fun _ j k ↦ by split_ifs <;> norm_num
      hw_le := fun _ j k ↦ by split_ifs <;> norm_num
      ha_nonneg := fun _ j k ↦ by split_ifs <;> norm_num
      ha_le := fun _ j k ↦ by split_ifs <;> norm_num
      hd_pos := fun _ ↦ by norm_num
      hd_eq := fun _ ↦ by
        rw [show Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide]
        norm_num [Finset.sum_insert]
      htail_nonneg := fun _ s ↦ by split_ifs <;> norm_num
      htail_le_one := fun _ s ↦ by split_ifs <;> norm_num
      htail_anti := fun _ a b hab ↦ by dsimp only; split_ifs <;> first | omega | norm_num
      htail_zero := fun _ s hs ↦ by
        rw [ite_eq_right (by omega : ¬ s ≤ 2), ite_eq_right (by omega : ¬ s ≤ 4)]
      hw_jNull := fun _ k ↦ by simp
      ha_jNull := fun _ k ↦ by simp
      hw_kNull := fun _ j ↦ by simp
      ha_kNull := fun _ j ↦ by simp }
  have htail : HasTailBound M (1 / 2) 2 := by
    rw [hasTailBound_iff]
    refine ⟨by norm_num, by norm_num, by dsimp [M]; omega, fun _ ↦ ?_⟩
    rw [show Finset.Icc 3 4 = ({3, 4} : Finset ℕ) by decide]
    dsimp only [M]; norm_num [Finset.sum_insert]
  have hlpss : lpssOptVal M = 1 / 25 := by
    let xStar : Fin 2 → Bool → ℝ := fun _ k ↦ if k then 1 / 25 else 0
    have hfeas : IsLPSSFeasible M xStar (1 / 25) := by
      rw [isLPSSFeasible_iff]
      refine ⟨fun _ ↦ by simp [M, xStar], fun _ ↦ by simp [M, xStar]; norm_num,
        fun _ ↦ by simp [xStar]; norm_num, fun _ k ↦ by dsimp [xStar]; split_ifs <;> norm_num⟩
    have hle : lpssOptVal M ≤ 1 / 25 := by
      rw [lpssOptVal_def]
      refine csSup_le ⟨0, _, (isLPSSFeasible_iff_isLPTSSFeasible_dMax M _ _).mpr
        (zero_isLPTSSFeasible M M.dMax)⟩ ?_
      rintro lam ⟨x, hx⟩; rw [isLPSSFeasible_iff] at hx
      have h1 := hx.1 (); have h2 := hx.2.1 (); simp [M] at h1 h2; linarith
    exact le_antisymm hle (le_lpssOptVal_of_isLPSSFeasible M hfeas)
  have hγ : gammaParam M = 2 / 25 := by
    rw [gammaParam_def, hlpss]
    simp only [Finset.univ_unique, Finset.inf'_singleton, M]; norm_num
  have hlpe : lpeOptVal M = 1 / 20 := by
    let yStar : Fin 2 → Bool → Fin 2 → ℝ := fun _ k _ ↦ if k then 1 / 20 else 0
    have hfeas : IsLPEFeasible M yStar (1 / 20) := by
      rw [isLPEFeasible_iff]
      refine ⟨fun _ ↦ by simp [M, yStar], fun _ t ↦ ?_,
        fun _ _ ↦ by simp [yStar]; norm_num, fun _ k _ ↦ by dsimp [yStar]; split_ifs <;> norm_num⟩
      fin_cases t
      · have hf : Finset.univ.filter (· ≤ (⟨0, by decide⟩ : Fin M.T)) = {⟨0, by decide⟩} := by
          decide
        rw [hf]; simp [M, yStar]; norm_num
      · have hf : Finset.univ.filter (· ≤ (⟨1, by decide⟩ : Fin M.T)) =
            {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
        rw [hf]; simp [M, yStar]; norm_num
    have hle : lpeOptVal M ≤ 1 / 20 := by
      rw [lpeOptVal_def]
      refine csSup_le ⟨0, _, zero_isLPEFeasible M⟩ ?_
      rintro lam ⟨y, hy⟩; rw [isLPEFeasible_iff] at hy
      let t1 : Fin M.T := ⟨1, by dsimp [M]; omega⟩
      have hfilt : Finset.univ.filter (· ≤ t1) = Finset.univ := by
        ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        dsimp [t1]; exact Fin.le_def.mpr (by dsimp [M] at τ ⊢; omega)
      have h1 := hy.1 (); have h2 := hy.2.1 () t1
      rw [hfilt] at h2; simp [M, t1, Fin.sum_univ_two] at h1 h2; linarith
    exact le_antisymm hle (le_lpeOptVal_of_isLPEFeasible M hfeas)
  refine ⟨M, by norm_num, htail, ?_, ?_⟩
  · rw [hγ]; norm_num
  · rw [hlpss, hγ, hlpe]; dsimp only [M]; norm_num

/-- Counterexample refuting the literal *"For any `\eta \in (0, 1)`"* guarantee of Lemma 3.3
under all standing assumptions of Sections 2 and 3 simultaneously: for every scale constant
`C : ℝ`, taking `n = max 25 ⌈(1200 * max C 0)^2⌉`, horizon `T = 2 n`, exploration length
`t^{(-1)} = n` (`\epsilon = 1 / 2`), `c = 2 n`, `p_1 = 1 / 100`, `d = 1`, `\delta = 1 / 2`,
`\bar{d} = 1`, and `\eta = (1 / 100)^n / 4` satisfies `HasTailBound M \delta \bar{d}`,
`\bar{d} \le t^{(-1)}`, `d_i \le T`, `\delta \le \gamma = n / 50`, and
`C \log(|\mathcal{I}| T / \epsilon) / \epsilon^2 \le \gamma`, yet the all-type-`1` exploration
event has probability `(1 / 100)^n = 4 \eta > 2 \eta` and forces
`\lambda^{(0)} > \tilde{\lambda}^*`, violating
`\Pr(\tilde{\lambda}^*(1 - 3 \epsilon_x^{(0)}) \le \lambda^{(0)} \le \tilde{\lambda}^*) \ge
1 - 2 \eta`. -/
theorem errata_lemma33_statement_counterexample (C : ℝ) :
    ∃ (M : ReusableResourceModel Unit Unit (Fin 2) Bool) (S : StageSchedule M.T)
      (δ : ℝ) (dBar : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (inst : StochasticInstance M Ω P) (η : ℝ) (hr : 0 < S.l),
      0 < δ ∧ δ < 1 ∧ HasTailBound M δ dBar ∧ dBar ≤ S.tBase ∧
      (dBar : ℝ) / (M.T : ℝ) ≤ S.eps ∧ S.eps ≤ 1 / 2 ∧
      (∀ i : Unit, M.d i ≤ (M.T : ℝ)) ∧
      δ ≤ gammaParam M ∧
      C * Real.log (((Fintype.card Unit + Fintype.card Unit : ℕ) : ℝ) *
        (M.T : ℝ) / S.eps) / S.eps ^ 2 ≤ gammaParam M ∧
      0 < η ∧ η < 1 ∧
      gammaParam M < 3 * Real.log (1 / η) / S.eps ∧
      P.real {ω | lpssOptVal M * (1 - 3 * epsX M S η 0) ≤
          stageLambda M S η 0 (stageEmpiricalProb inst S hr ω) ∧
        stageLambda M S η 0 (stageEmpiricalProb inst S hr ω) ≤ lpssOptVal M} < 1 - 2 * η := by
  let n : ℕ := max 25 (Nat.ceil ((1200 * max C 0) ^ 2))
  have hn25 : 25 ≤ n := le_max_left _ _
  have hn_ge25 : (25 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn25
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsqrt_ge : 1200 * max C 0 ≤ Real.sqrt (n : ℝ) := by
    have hnn : 0 ≤ 1200 * max C 0 := by positivity
    have hle : (1200 * max C 0) ^ 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 25 _)
    calc 1200 * max C 0 = Real.sqrt ((1200 * max C 0) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hle
  let M := unitSingleActionModel (2 * n) (by omega) ((2 * n : ℕ) : ℝ)
    (by exact_mod_cast (by omega : 0 < 2 * n)) (1 / 100) (by norm_num) (by norm_num)
    1 1 zero_le_one le_rfl zero_lt_one 1 1 zero_le_one le_rfl zero_lt_one
  let S : StageSchedule M.T :=
    ⟨1, le_rfl, n, by omega, by dsimp [M, unitSingleActionModel]; ring⟩
  let coord : Measure (Fin 2) :=
    (ENNReal.ofReal (99 / 100)) • Measure.dirac 0 +
      (ENNReal.ofReal (1 / 100)) • Measure.dirac 1
  have hfin0 : IsFiniteMeasure ((ENNReal.ofReal (99 / 100)) • Measure.dirac (0 : Fin 2)) :=
    ⟨by simp⟩
  have hfin1 : IsFiniteMeasure ((ENNReal.ofReal (1 / 100)) • Measure.dirac (1 : Fin 2)) :=
    ⟨by simp⟩
  have hcoord_prob : IsProbabilityMeasure coord := by
    refine ⟨?_⟩; dsimp only [coord]
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hcoord1 : coord ({1} : Set (Fin 2)) = ENNReal.ofReal (1 / 100) := by
    dsimp only [coord]
    simp
  let Ω := Fin (2 * n) → Fin 2
  let P : Measure Ω := Measure.pi fun _ ↦ coord
  have hP : IsProbabilityMeasure P := inferInstance
  let inst : StochasticInstance M Ω P :=
    { hP := hP, arrival := fun t ω ↦ ω t
      reward := fun _ _ j k _ ↦ M.w () j k, usage := fun _ _ j k _ ↦ M.a () j k
      duration := fun _ _ _ ↦ 1, arrival_meas := fun t ↦ measurable_pi_apply t
      reward_meas := fun _ _ _ _ ↦ measurable_const, usage_meas := fun _ _ _ _ ↦ measurable_const
      duration_meas := fun _ _ ↦ measurable_const
      arrival_indep := iIndepFun_pi (μ := fun _ : Fin (2 * n) ↦ coord)
        (X := fun _ j ↦ j) fun _ ↦ measurable_id.aemeasurable
      arrival_law := fun t j ↦ by
        have hmp := measurePreserving_eval (fun _ : Fin (2 * n) ↦ coord) t
        have heq : {ω : Ω | ω t = j} = Function.eval t ⁻¹' ({j} : Set (Fin 2)) := rfl
        rw [measureReal_def, heq,
          hmp.measure_preimage (measurableSet_singleton j).nullMeasurableSet]
        dsimp only [coord, M, unitSingleActionModel]; fin_cases j
        · simp [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 99 / 100)]; norm_num
        · simp
      reward_bounds := fun _ _ j k _ ↦ ⟨M.hw_nonneg () j k, M.hw_le () j k⟩
      usage_bounds := fun _ _ j k _ ↦ ⟨M.ha_nonneg () j k, M.ha_le () j k⟩
      duration_bound := fun _ _ _ ↦ by dsimp [M, unitSingleActionModel]; omega
      reward_mean := fun _ _ j k ↦ by rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
      usage_mean := fun _ _ j k ↦ by rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
      duration_tail := fun _ _ s ↦ by
        dsimp only [M, unitSingleActionModel]; by_cases hs : s ≤ 1
        · rw [show {ω : Ω | s ≤ 1} = Set.univ by ext; simp [hs], probReal_univ]; simp [hs]
        · rw [show {ω : Ω | s ≤ 1} = ∅ by ext; simp [hs], measureReal_empty]; simp [hs]
      duration_indep_usage := fun _ _ _ _ ↦ indepFun_const_left _ _ }
  let η : ℝ := (1 / 100 : ℝ) ^ n / 4
  have hr : (0 : ℕ) < S.l := by dsimp [S]; omega
  have hprev_len : S.prevLen 0 = n := by
    have h1 := S.prevLen_ge_tBase 0
    have h2 := S.prevOffset_add_prevLen 0
    have htB : S.tBase = n := rfl
    rw [StageSchedule.stageLen_def, pow_zero, mul_one] at h2
    rw [htB] at h1 h2
    omega
  have hprev_off : S.prevOffset 0 = 0 := by
    have h2 := S.prevOffset_add_prevLen 0
    have htB : S.tBase = n := rfl
    rw [StageSchedule.stageLen_def, pow_zero, mul_one, htB, hprev_len] at h2
    omega
  have htail : HasTailBound M (1 / 2) 1 := by
    rw [hasTailBound_iff]
    refine ⟨by norm_num, by norm_num, by dsimp [M, unitSingleActionModel]; omega, fun _ ↦ ?_⟩
    have hemp : Finset.Icc (1 + 1) M.dMax = ∅ := by
      dsimp [M, unitSingleActionModel]; decide
    rw [hemp, Finset.sum_empty]
    norm_num
  have hlpss : lpssOptVal M = 1 / 100 := by
    let xStar : Fin 2 → Bool → ℝ := fun _ k ↦ if k then 1 else 0
    have hfeas : IsLPSSFeasible M xStar (1 / 100) := by
      rw [isLPSSFeasible_iff]
      refine ⟨fun _ ↦ by simp [M, xStar],
        fun _ ↦ by simp [M, xStar]; linarith,
        fun _ ↦ by simp [xStar], fun _ k ↦ by dsimp [xStar]; split_ifs <;> norm_num⟩
    have hle : lpssOptVal M ≤ 1 / 100 := by
      rw [lpssOptVal_def]
      refine csSup_le ⟨0, _, (isLPSSFeasible_iff_isLPTSSFeasible_dMax M _ _).mpr
        (zero_isLPTSSFeasible M M.dMax)⟩ ?_
      rintro lam ⟨x, hx⟩; rw [isLPSSFeasible_iff] at hx
      have h1 := hx.1 (); simp [M] at h1
      have hx1 : x 1 true ≤ 1 := by
        have := hx.2.2.1 1; rw [Fintype.sum_bool] at this; linarith [hx.2.2.2 1 false]
      nlinarith [h1, hx1]
    exact le_antisymm hle (le_lpssOptVal_of_isLPSSFeasible M hfeas)
  have hγ : gammaParam M = (n : ℝ) / 50 := by
    rw [gammaParam_def, hlpss]
    simp only [Finset.univ_unique, Finset.inf'_singleton, M,
      Nat.cast_mul, Nat.cast_ofNat, div_one]
    rw [min_eq_right (by linarith)]
    ring
  have heps : S.eps = 1 / 2 := by rw [StageSchedule.eps_def]; dsimp [S]; norm_num
  have hNI : ((Fintype.card Unit + Fintype.card Unit : ℕ) : ℝ) = 2 := by norm_num
  have hMT : (M.T : ℝ) = 2 * (n : ℝ) := by
    dsimp [M, unitSingleActionModel]; push_cast; ring
  have hC_bound :
      C * Real.log (((Fintype.card Unit + Fintype.card Unit : ℕ) : ℝ) *
        (M.T : ℝ) / S.eps) / S.eps ^ 2 ≤ gammaParam M := by
    rw [hNI, hMT, heps, hγ]
    have harg : 2 * (2 * (n : ℝ)) / (1 / 2 : ℝ) = 8 * (n : ℝ) := by ring
    rw [harg]
    have hlog_nn : 0 ≤ Real.log (8 * (n : ℝ)) := Real.log_nonneg (by linarith)
    have hlog_le : Real.log (8 * (n : ℝ)) ≤ 6 * Real.sqrt (n : ℝ) := by
      have hs_pos : 0 < Real.sqrt (8 * (n : ℝ)) := Real.sqrt_pos.mpr (by linarith)
      have hsq : Real.sqrt (8 * (n : ℝ)) ^ 2 = 8 * (n : ℝ) := Real.sq_sqrt (by linarith)
      have hlog_eq : Real.log (8 * (n : ℝ)) = 2 * Real.log (Real.sqrt (8 * (n : ℝ))) := by
        rw [← hsq, Real.log_pow]; norm_num
      have hsub : Real.log (Real.sqrt (8 * (n : ℝ))) ≤ Real.sqrt (8 * (n : ℝ)) - 1 :=
        Real.log_le_sub_one_of_pos hs_pos
      have hs_le : Real.sqrt (8 * (n : ℝ)) ≤ 3 * Real.sqrt (n : ℝ) := by
        have h9 : Real.sqrt (9 * (n : ℝ)) = 3 * Real.sqrt (n : ℝ) := by
          rw [Real.sqrt_mul (by norm_num),
            show Real.sqrt 9 = 3 by rw [show (9 : ℝ) =
              3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact (Real.sqrt_le_sqrt (by linarith)).trans_eq h9
      linarith
    have hC_le : C * Real.log (8 * (n : ℝ)) ≤ 6 * (max C 0 * Real.sqrt (n : ℝ)) := by
      calc C * Real.log (8 * (n : ℝ))
          ≤ max C 0 * Real.log (8 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_left C 0) hlog_nn
        _ ≤ max C 0 * (6 * Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_le (le_max_right C 0)
        _ = 6 * (max C 0 * Real.sqrt (n : ℝ)) := by ring
    have hprod_le : 24 * (max C 0 * Real.sqrt (n : ℝ)) ≤ (n : ℝ) / 50 := by
      have hstep : 24 * max C 0 * Real.sqrt (n : ℝ) ≤
          (1 / 50 * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith [hsqrt_ge]) (Real.sqrt_nonneg _)
      have hsqn : (1 / 50 * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) = (n : ℝ) / 50 := by
        rw [mul_assoc, Real.mul_self_sqrt hn_pos.le]; ring
      have hassoc : 24 * (max C 0 * Real.sqrt (n : ℝ)) = 24 * max C 0 * Real.sqrt (n : ℝ) := by
        ring
      rw [hassoc]
      exact hstep.trans_eq hsqn
    have hdiv : C * Real.log (8 * (n : ℝ)) / (1 / 2 : ℝ) ^ 2 =
        4 * (C * Real.log (8 * (n : ℝ))) := by ring
    rw [hdiv]
    linarith
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_lt1 : η < 1 := by
    have hpow : (1 / 100 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp [η]; linarith
  have hinvη : 1 / η = 4 * (100 : ℝ) ^ n := by
    dsimp [η]
    rw [one_div_div, one_div, inv_pow, div_inv_eq_mul]
  have hγ_lt : gammaParam M < 3 * Real.log (1 / η) / S.eps := by
    rw [hγ, heps]
    have hlog_invη : (n : ℝ) < Real.log (1 / η) := by
      rw [hinvη, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have hlog100 : 1 < Real.log 100 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        exact lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hmul : (n : ℝ) < (n : ℝ) * Real.log 100 := lt_mul_of_one_lt_right hn_pos hlog100
      linarith
    linarith
  have hepsX_lt : epsX M S η 0 < 99 := by
    rw [epsX_def, hγ, hprev_len, hNI, hMT]
    have harg_eq : 2 * (2 : ℝ) / η = 16 * (100 : ℝ) ^ n := by
      rw [show 2 * (2 : ℝ) / η = 4 * (1 / η) by ring, hinvη]; ring
    have hlog_nn : 0 ≤ Real.log (2 * (2 : ℝ) / η) := by
      rw [harg_eq]
      have h1 : (1 : ℝ) ≤ (100 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      exact Real.log_nonneg (by linarith)
    have hlog2 : Real.log 2 < 7 / 10 := Real.log_two_lt_d9.trans (by norm_num)
    have hpow_lt : 16 * (100 : ℝ) ^ n < (2 : ℝ) ^ (4 + 7 * n) := by
      have h100 : (100 : ℝ) ^ n < ((2 : ℝ) ^ 7) ^ n :=
        pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
      rw [pow_add, pow_mul, show (2 : ℝ) ^ 4 = 16 by norm_num]
      linarith
    have hlog_lt : Real.log (2 * (2 : ℝ) / η) < 77 / 10 * (n : ℝ) := by
      rw [harg_eq]
      calc Real.log (16 * (100 : ℝ) ^ n)
          < Real.log ((2 : ℝ) ^ (4 + 7 * n)) := Real.log_lt_log (by positivity) hpow_lt
        _ = ((4 + 7 * n : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
        _ < ((4 + 7 * n : ℕ) : ℝ) * (7 / 10) :=
            mul_lt_mul_of_pos_left hlog2 (by positivity)
        _ ≤ 77 / 10 * (n : ℝ) := by push_cast; linarith
    have hinside :
        4 * (2 * (n : ℝ)) * Real.log (2 * (2 : ℝ) / η) / ((n : ℝ) * ((n : ℝ) / 50)) <
          (99 : ℝ) ^ 2 := by
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hsimp :
          4 * (2 * (n : ℝ)) * Real.log (2 * (2 : ℝ) / η) / ((n : ℝ) * ((n : ℝ) / 50)) =
            400 * Real.log (2 * (2 : ℝ) / η) / (n : ℝ) := by
        field_simp [hn_ne]; ring
      rw [hsimp, div_lt_iff₀ hn_pos]
      linarith
    exact (Real.sqrt_lt_sqrt (by positivity) hinside).trans_eq (Real.sqrt_sq (by norm_num))
  refine ⟨M, S, 1 / 2, 1, Ω, inferInstance, P, inst, η, hr,
    by norm_num, by norm_num, htail, by dsimp [S]; omega,
    by rw [hMT, heps, div_le_iff₀ (by linarith)]; norm_num; linarith,
    by rw [heps],
    fun _ ↦ by dsimp [M, unitSingleActionModel]; push_cast; linarith,
    by rw [hγ]; linarith, hC_bound, hη_pos, hη_lt1, hγ_lt, ?_⟩
  let E : Set Ω := Set.univ.pi fun i : Fin (2 * n) ↦
    if i.val < n then ({1} : Set (Fin 2)) else Set.univ
  have hE_meas : MeasurableSet E := MeasurableSet.univ_pi fun i ↦ by
    split_ifs
    · exact measurableSet_singleton 1
    · exact MeasurableSet.univ
  have hE_prob : P.real E = (1 / 100 : ℝ) ^ n := by
    rw [measureReal_def]
    dsimp only [P, E]
    rw [Measure.pi_pi]
    have hterm : ∀ i : Fin (2 * n),
        coord (if i.val < n then ({1} : Set (Fin 2)) else Set.univ) =
        if i.val < n then ENNReal.ofReal (1 / 100) else 1 := by
      intro i; split_ifs
      · exact hcoord1
      · exact measure_univ
    rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_ite, Finset.prod_const_one,
      mul_one, Finset.prod_const]
    have hcard : (Finset.univ.filter fun i : Fin (2 * n) ↦ i.val < n).card = n := by
      let f : Fin n → Fin (2 * n) := fun i ↦ ⟨i.val, by omega⟩
      have hbij : Finset.univ.filter (fun i : Fin (2 * n) ↦ i.val < n) =
          Finset.univ.image f := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
        constructor
        · intro hx; exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
        · rintro ⟨a, rfl⟩; exact a.isLt
      have hf_inj : Function.Injective f := fun a b hab ↦
        Fin.ext (congrArg (Fin.val : Fin (2 * n) → ℕ) hab)
      rw [hbij, Finset.card_image_of_injective Finset.univ hf_inj, Finset.card_fin]
    rw [hcard, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num)]
  have hdisj : Disjoint E
      {ω | lpssOptVal M * (1 - 3 * epsX M S η 0) ≤
          stageLambda M S η 0 (stageEmpiricalProb inst S hr ω) ∧
        stageLambda M S η 0 (stageEmpiricalProb inst S hr ω) ≤ lpssOptVal M} := by
    rw [Set.disjoint_left]; intro ω hωE hωG
    have harr1 : ∀ t : Fin (S.prevLen 0), inst.arrival (S.prevTime hr t) ω = 1 := by
      intro t
      have hlt : (S.prevTime hr t).val < n := by
        rw [StageSchedule.prevTime_val, hprev_off, zero_add]
        exact hprev_len ▸ t.isLt
      have hmem := hωE (S.prevTime hr t) (Set.mem_univ _)
      simp only [hlt, ↓reduceIte, Set.mem_singleton_iff] at hmem
      exact hmem
    have hq1 : stageEmpiricalProb inst S hr ω 1 = 1 := by
      rw [stageEmpiricalProb_def]
      have hsum : (∑ t : Fin (S.prevLen 0),
          if inst.arrival (S.prevTime hr t) ω = 1 then (1 : ℝ) else 0) =
          (S.prevLen 0 : ℝ) := by
        have hcongr : ∀ t : Fin (S.prevLen 0),
            (if inst.arrival (S.prevTime hr t) ω = 1 then (1 : ℝ) else 0) = 1 := fun t ↦ by
          simp [harr1 t]
        rw [Finset.sum_congr rfl fun t _ ↦ hcongr t, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, mul_one]
      rw [hsum, div_self (Nat.cast_ne_zero.mpr (S.prevLen_pos 0).ne')]
    have hlprss_ge : 1 ≤ lprssOptVal M (stageEmpiricalProb inst S hr ω) := by
      let xStar : Fin 2 → Bool → ℝ := fun _ k ↦ if k then 1 else 0
      have hfeas : IsLPRSSFeasible M (stageEmpiricalProb inst S hr ω) xStar 1 := by
        rw [isLPRSSFeasible_iff]
        refine ⟨fun _ ↦ by simp [M, unitSingleActionModel, xStar, hq1],
          fun _ ↦ by simp [M, unitSingleActionModel, xStar, hq1]; linarith,
          fun _ ↦ by simp [xStar], fun _ k ↦ by dsimp [xStar]; split_ifs <;> norm_num⟩
      exact le_lprssOptVal_of_isLPRSSFeasible M
        (stageEmpiricalProb_isProbDist inst S hr ω) hfeas
    have hst_gt : lpssOptVal M < stageLambda M S η 0 (stageEmpiricalProb inst S hr ω) := by
      rw [stageLambda_def, hlpss]
      have h1x_pos : 0 < 1 + epsX M S η 0 := by linarith [epsX_nonneg M S η 0]
      have hge1 : 1 / (1 + epsX M S η 0) ≤
          lprssOptVal M (stageEmpiricalProb inst S hr ω) / (1 + epsX M S η 0) :=
        div_le_div_of_nonneg_right hlprss_ge h1x_pos.le
      have hlt1 : (1 / 100 : ℝ) < 1 / (1 + epsX M S η 0) := by
        rw [lt_div_iff₀ h1x_pos]; linarith
      exact hlt1.trans_le hge1
    exact not_lt_of_ge hωG.2 hst_gt
  have hG_sub : {ω | lpssOptVal M * (1 - 3 * epsX M S η 0) ≤
        stageLambda M S η 0 (stageEmpiricalProb inst S hr ω) ∧
      stageLambda M S η 0 (stageEmpiricalProb inst S hr ω) ≤ lpssOptVal M} ⊆ Eᶜ :=
    hdisj.symm.subset_compl_right
  calc P.real {ω | lpssOptVal M * (1 - 3 * epsX M S η 0) ≤
          stageLambda M S η 0 (stageEmpiricalProb inst S hr ω) ∧
        stageLambda M S η 0 (stageEmpiricalProb inst S hr ω) ≤ lpssOptVal M}
      ≤ P.real Eᶜ := measureReal_mono hG_sub
    _ = 1 - P.real E := by rw [measureReal_compl hE_meas, probReal_univ]
    _ = 1 - (1 / 100 : ℝ) ^ n := by rw [hE_prob]
    _ < 1 - 2 * η := by
        have hpow_pos : (0 : ℝ) < (1 / 100 : ℝ) ^ n := by positivity
        dsimp [η]; linarith

end ErrataCounterexamples

end Papers.arxiv_2308_00281
