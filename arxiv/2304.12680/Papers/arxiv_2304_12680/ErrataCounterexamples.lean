module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prathamesh Mayekar, Jonathan Scarlett,
   Vincent Y. F. Tan, "Communication-Constrained Bandits under Additive Gaussian Noise",
   arXiv:2304.12680 (v2), https://arxiv.org/abs/2304.12680. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12680.InformationBounds

/-!
# Appendix B Counterexamples

Formal disproofs (under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) of two
erroneous claims in Mayekar, Scarlett, and Tan (`arXiv:2304.12680v2`):

1. **`fact2_counterexample` (Fact 2, `\label{fact2}`, `main.tex`
   lines 1163–1166)**: Fact 2 claims $\chi^2(P \Vert Q) \le c \, D(P \Vert Q)$ whenever
   $dP/dQ \le c$ almost everywhere ($c \ge 1$). At $c = 2$, taking $Q = \mathrm{Unif}([0, 1])$ and
   $dP/dQ = 2 \mathbf{1}_{[0, 1/8)} + \frac{6}{7} \mathbf{1}_{[1/8, 1]}$ gives
   $dP/dQ \le 2$, $\chi^2(P \Vert Q) = 1/7$, and $2 D(P \Vert Q) = \frac{1}{2} \ln(432/343) < 1/7$.
2. **`lemma2_kl_ineq_counterexample` (Lemma B.1, `\label{e:KL_ineq}`,
   `main.tex` lines 1130–1132)**: Lemma B.1 claims
   $D(P^T \Vert Q^T) \le \mathbb{E}_P[N_j(T)] \sup_{C \in \mathcal{C}} D(p_j \circ C \Vert q_j \circ
   C)$
   under the unconditional power constraint (`\eqref{eq:Power_Constraint}`). With $T = 1$, $K = 2$,
   $P = 1/1000$, $\sigma^2 = 1$, and a protocol that pulls arm $1$ with probability
   $\varepsilon = 1/16000$ using amplitude $a = 4$ (so $\varepsilon a^2 = P$), every single-round
   encoder with power $\le P$ has divergence $\le 1/1000$, whereas the transcript divergence is
   $\varepsilon D(m_4 \Vert q_4) \ge \frac{2}{25}\varepsilon > \frac{1}{1000}\varepsilon$.
-/

@[expose] public section

namespace Papers.arxiv_2304_12680

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter
open scoped ENNReal NNReal BigOperators Topology

/-! ### Counterexample to Fact 2 (`\label{fact2}`) -/

section Fact2Counterexample

/-- **Counterexample to Fact 2 (`\ref{fact2}`,
`main.tex:1163-1166`)**:
there exist Lebesgue-absolutely-continuous probability measures `P` and `Q` on `ℝ` with `P ≪ Q`
and Radon–Nikodym derivative bounded by `2` `Q`-almost everywhere, yet
`2 * klDiv P Q < chiSqDiv P Q` (both in `ℝ≥0∞` and in `ℝ`). -/
theorem fact2_counterexample :
    ∃ (P Q : Measure ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      P ≪ volume ∧ Q ≪ volume ∧ P ≪ Q ∧
      (∀ᵐ x ∂Q, (P.rnDeriv Q x).toReal ≤ 2) ∧
      (2 : ℝ≥0∞) * klDiv P Q < chiSqDiv P Q ∧
      2 * (klDiv P Q).toReal < (chiSqDiv P Q).toReal := by
  let Q : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let f : ℝ → ℝ≥0∞ := fun x ↦
    Set.indicator (Set.Ico (0 : ℝ) (1 / 8)) (fun _ ↦ (2 : ℝ≥0∞)) x +
      Set.indicator (Set.Icc (1 / 8 : ℝ) 1) (fun _ ↦ ENNReal.ofReal (6 / 7)) x
  let P : Measure ℝ := Q.withDensity f
  have hf_meas : Measurable f :=
    (measurable_const.indicator measurableSet_Ico).add
      (measurable_const.indicator measurableSet_Icc)
  have hQ_vol : Q ≪ volume := Measure.restrict_le_self.absolutelyContinuous
  have hQ_Ico : Q (Set.Ico (0 : ℝ) (1 / 8)) = ENNReal.ofReal (1 / 8) := by
    have hinter : Set.Ico (0 : ℝ) (1 / 8) ∩ Set.Icc (0 : ℝ) 1 = Set.Ico (0 : ℝ) (1 / 8) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Icc]
      constructor
      · exact fun h ↦ h.1
      · intro h; exact ⟨h, ⟨h.1, by linarith [h.2]⟩⟩
    rw [Measure.restrict_apply measurableSet_Ico, hinter, Real.volume_Ico, sub_zero]
  have hQ_Icc : Q (Set.Icc (1 / 8 : ℝ) 1) = ENNReal.ofReal (7 / 8) := by
    have hinter : Set.Icc (1 / 8 : ℝ) 1 ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (1 / 8 : ℝ) 1 := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Icc]
      constructor
      · exact fun h ↦ h.1
      · intro h; exact ⟨h, ⟨by linarith [h.1], h.2⟩⟩
    rw [Measure.restrict_apply measurableSet_Icc, hinter, Real.volume_Icc]
    norm_num
  have hQ_prob : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  have hf_int : ∫⁻ x, f x ∂Q = 1 := by
    dsimp only [f]
    rw [lintegral_add_left (measurable_const.indicator measurableSet_Ico),
      lintegral_indicator_const measurableSet_Ico, lintegral_indicator_const measurableSet_Icc,
      hQ_Ico, hQ_Icc, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact hf_int
  have hPQ : P ≪ Q := withDensity_absolutelyContinuous Q f
  have hP_vol : P ≪ volume := hPQ.trans hQ_vol
  have hrn : P.rnDeriv Q =ᵐ[Q] f := Measure.rnDeriv_withDensity Q hf_meas
  have hf_val1 : ∀ x ∈ Set.Ico (0 : ℝ) (1 / 8), f x = 2 := by
    intro x hx
    have hx2 : x ∉ Set.Icc (1 / 8 : ℝ) 1 := fun h ↦ by
      simp only [Set.mem_Ico, Set.mem_Icc] at hx h; linarith [hx.2, h.1]
    dsimp only [f]
    rw [Set.indicator_of_mem hx, Set.indicator_of_notMem hx2, add_zero]
  have hf_val2 : ∀ x ∈ Set.Icc (1 / 8 : ℝ) 1, f x = ENNReal.ofReal (6 / 7) := by
    intro x hx
    have hx1 : x ∉ Set.Ico (0 : ℝ) (1 / 8) := fun h ↦ by
      simp only [Set.mem_Ico, Set.mem_Icc] at hx h; linarith [hx.1, h.2]
    dsimp only [f]
    rw [Set.indicator_of_notMem hx1, Set.indicator_of_mem hx, zero_add]
  have hf_le_two : ∀ x, f x ≤ 2 := by
    intro x
    by_cases h1 : x ∈ Set.Ico (0 : ℝ) (1 / 8)
    · rw [hf_val1 x h1]
    · by_cases h2 : x ∈ Set.Icc (1 / 8 : ℝ) 1
      · rw [hf_val2 x h2, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      · dsimp only [f]
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero]
        exact zero_le
  have hbound : ∀ᵐ x ∂Q, (P.rnDeriv Q x).toReal ≤ 2 := by
    filter_upwards [hrn] with x hx
    rw [hx]
    have hle := ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (hf_le_two x)
    simpa using hle
  have h_lint_Q (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
      ∫⁻ x, g (f x).toReal ∂Q =
        g 2 * ENNReal.ofReal (1 / 8) + g (6 / 7) * ENNReal.ofReal (7 / 8) := by
    have hunion : Set.Icc (0 : ℝ) 1 = Set.Ico (0 : ℝ) (1 / 8) ∪ Set.Icc (1 / 8 : ℝ) 1 := by
      ext x; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ico]
      constructor
      · intro hx; rcases lt_or_ge x (1 / 8) with hlt | hge
        · exact Or.inl ⟨hx.1, hlt⟩
        · exact Or.inr ⟨hge, hx.2⟩
      · rintro (h | h)
        · exact ⟨h.1, by linarith [h.2]⟩
        · exact ⟨by linarith [h.1], h.2⟩
    have hdisj : Disjoint (Set.Ico (0 : ℝ) (1 / 8)) (Set.Icc (1 / 8 : ℝ) 1) := by
      rw [Set.disjoint_left]; intro x h1 h2; simp only [Set.mem_Ico, Set.mem_Icc] at h1 h2; linarith
    have hmeas_g : Measurable (fun x ↦ g (f x).toReal) := hg.comp hf_meas.ennreal_toReal
    calc ∫⁻ x, g (f x).toReal ∂Q
        = ∫⁻ x in Set.Icc (0 : ℝ) 1, g (f x).toReal ∂volume := rfl
      _ = ∫⁻ x in Set.Ico (0 : ℝ) (1 / 8), g (f x).toReal ∂volume +
            ∫⁻ x in Set.Icc (1 / 8 : ℝ) 1, g (f x).toReal ∂volume := by
          rw [hunion, lintegral_union measurableSet_Icc hdisj]
      _ = ∫⁻ _ in Set.Ico (0 : ℝ) (1 / 8), g 2 ∂volume +
            ∫⁻ _ in Set.Icc (1 / 8 : ℝ) 1, g (6 / 7) ∂volume := by
          congr 1
          · refine setLIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
            simp [hf_val1 x hx]
          · refine setLIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
            rw [hf_val2 x hx, ENNReal.toReal_ofReal (by norm_num)]
      _ = g 2 * ENNReal.ofReal (1 / 8) + g (6 / 7) * ENNReal.ofReal (7 / 8) := by
          rw [setLIntegral_const, setLIntegral_const, Real.volume_Ico, Real.volume_Icc, sub_zero]
          norm_num
  have hchi : chiSqDiv P Q = ENNReal.ofReal (1 / 7) := by
    rw [chiSqDiv_of_ac hPQ]
    have hae : (fun x ↦ ENNReal.ofReal (((P.rnDeriv Q x).toReal - 1) ^ 2)) =ᵐ[Q]
        fun x ↦ ENNReal.ofReal (((f x).toReal - 1) ^ 2) := by
      filter_upwards [hrn] with x hx; rw [hx]
    rw [lintegral_congr_ae hae,
      h_lint_Q (fun r : ℝ ↦ ENNReal.ofReal ((r - 1) ^ 2)) (by fun_prop),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let valKL : ℝ := klFun 2 * (1 / 8) + klFun (6 / 7) * (7 / 8)
  have hkl : klDiv P Q = ENNReal.ofReal valKL := by
    rw [klDiv_eq_lintegral_klFun_of_ac hPQ]
    have hae : (fun x ↦ ENNReal.ofReal (klFun (P.rnDeriv Q x).toReal)) =ᵐ[Q]
        fun x ↦ ENNReal.ofReal (klFun (f x).toReal) := by
      filter_upwards [hrn] with x hx; rw [hx]
    rw [lintegral_congr_ae hae, h_lint_Q _ (measurable_klFun.ennreal_ofReal),
      ← ENNReal.ofReal_mul (klFun_nonneg (by norm_num)),
      ← ENNReal.ofReal_mul (klFun_nonneg (by norm_num)),
      ← ENNReal.ofReal_add (mul_nonneg (klFun_nonneg (by norm_num)) (by norm_num))
        (mul_nonneg (klFun_nonneg (by norm_num)) (by norm_num))]
  have hvalKL_nonneg : 0 ≤ valKL :=
    add_nonneg (mul_nonneg (klFun_nonneg (by norm_num)) (by norm_num))
      (mul_nonneg (klFun_nonneg (by norm_num)) (by norm_num))
  have hstrict_real : 2 * valKL < 1 / 7 := by
    have hlog_eq : 4 * valKL = Real.log (432 / 343) := by
      have h1 : 4 * valKL = Real.log 2 + 3 * Real.log (6 / 7) := by
        dsimp only [valKL]; rw [klFun_apply, klFun_apply]; ring
      have h2 : Real.log 2 + 3 * Real.log (6 / 7) = Real.log (432 / 343) := by
        rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 6 / 7),
          ← Real.log_mul (by norm_num) (by positivity)]
        norm_num
      linarith
    have hlog_ub : Real.log (432 / 343) ≤ 432 / 343 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hstrict_enn : (2 : ℝ≥0∞) * klDiv P Q < chiSqDiv P Q := by
    rw [hkl, hchi, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 7)).mpr hstrict_real
  refine ⟨P, Q, hP_prob, hQ_prob, hP_vol, hQ_vol, hPQ, hbound, hstrict_enn, ?_⟩
  rw [hkl, hchi, ENNReal.toReal_ofReal hvalKL_nonneg, ENNReal.toReal_ofReal (by norm_num)]
  exact hstrict_real

end Fact2Counterexample

/-! ### Counterexample to Lemma B.1 (`\label{e:KL_ineq}`) under unconditional power constraint -/

section Lemma2Counterexample

private noncomputable def radDist (μ : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((1 + μ) / 2) • Measure.dirac 1 +
    ENNReal.ofReal ((1 - μ) / 2) • Measure.dirac (-1)

private lemma isProbabilityMeasure_radDist {μ : ℝ} (hμ : |μ| ≤ 1) :
    IsProbabilityMeasure (radDist μ) := by
  refine ⟨?_⟩
  simp only [radDist, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by linarith [(abs_le.mp hμ).1]) (by linarith [(abs_le.mp hμ).2]),
    show (1 + μ) / 2 + (1 - μ) / 2 = 1 by ring, ENNReal.ofReal_one]

private lemma integral_radDist {μ : ℝ} (hμ : |μ| ≤ 1) (f : ℝ → ℝ) :
    ∫ x, f x ∂(radDist μ) = ((1 + μ) / 2) * f 1 + ((1 - μ) / 2) * f (-1) := by
  rw [radDist, integral_add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by linarith [(abs_le.mp hμ).1]),
    ENNReal.toReal_ofReal (by linarith [(abs_le.mp hμ).2]), smul_eq_mul, smul_eq_mul]

private lemma isArmRewardDist_radDist {μ : ℝ} (hμ : |μ| ≤ 1) :
    IsArmRewardDist 1 (radDist μ) where
  isProb := isProbabilityMeasure_radDist hμ
  subgaussian_centered := by
    have : IsProbabilityMeasure (radDist μ) := isProbabilityMeasure_radDist hμ
    have hb : ∀ᵐ x ∂(radDist μ), x ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [ae_iff, radDist, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
      simp [Set.mem_Icc]
    have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc aemeasurable_id hb
    have hv1 : (‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 = (1 : ℝ≥0) := NNReal.coe_inj.mp (by norm_num)
    rwa [hv1] at hsg
  second_moment_le := by
    rw [integral_radDist hμ]
    nlinarith

private lemma map_radDist_prod_gaussianReal {μ : ℝ} (hμ : |μ| ≤ 1) (vNoise : ℝ≥0)
    {C : ℝ → ℝ} (hC : Measurable C) :
    ((radDist μ).prod (gaussianReal 0 vNoise)).map (fun xz : ℝ × ℝ ↦ C xz.1 + xz.2) =
      ENNReal.ofReal ((1 + μ) / 2) • gaussianReal (C 1) vNoise +
        ENNReal.ofReal ((1 - μ) / 2) • gaussianReal (C (-1)) vNoise := by
  have : IsProbabilityMeasure (radDist μ) := isProbabilityMeasure_radDist hμ
  have hm : Measurable (fun xz : ℝ × ℝ ↦ C xz.1 + xz.2) :=
    (hC.comp measurable_fst).add measurable_snd
  have hid : HasLaw (id : ℝ → ℝ) (gaussianReal 0 vNoise) (gaussianReal 0 vNoise) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hshift (x : ℝ) : (gaussianReal 0 vNoise).map (fun z : ℝ ↦ C x + z) =
      gaussianReal (C x) vNoise := by
    simpa using (gaussianReal_const_add hid (C x)).map_eq
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply hm hA, Measure.prod_apply (hm hA), radDist,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac]
  simp only [add_apply, smul_apply, smul_eq_mul]
  congr 1 <;> congr 1
  · rw [← hshift 1,
      Measure.map_apply (by fun_prop : Measurable fun z : ℝ ↦ C 1 + z) hA]
    rfl
  · rw [← hshift (-1),
      Measure.map_apply (by fun_prop : Measurable fun z : ℝ ↦ C (-1) + z) hA]
    rfl

private lemma gaussianReal_neg_four_Ici_le :
    (gaussianReal (-4 : ℝ) 1).real (Set.Ici 0) ≤ 1 / 16 := by
  have hid : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hshift : (gaussianReal 0 1).map (fun x : ℝ ↦ x + (-4 : ℝ)) = gaussianReal (-4 : ℝ) 1 := by
    simpa using (gaussianReal_add_const hid (-4 : ℝ)).map_eq
  have hsg : HasSubgaussianMGF (id : ℝ → ℝ) 1 (gaussianReal 0 1) :=
    hasSubgaussianMGF_of_hasLaw_gaussianReal hid
  have htail := hsg.measure_ge_le (by norm_num : (0 : ℝ) ≤ 4)
  have hset : (gaussianReal (-4 : ℝ) 1).real (Set.Ici 0) =
      (gaussianReal 0 1).real {x : ℝ | (4 : ℝ) ≤ x} := by
    rw [← hshift, Measure.real_def, Measure.real_def,
      Measure.map_apply (by fun_prop : Measurable fun x : ℝ ↦ x + (-4 : ℝ)) measurableSet_Ici]
    congr 2
    ext x
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have hexp : Real.exp (-(4 : ℝ) ^ 2 / (2 * (1 : ℝ≥0))) ≤ 1 / 16 := by
    have h4 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    have h8 : (25 : ℝ) ≤ Real.exp 8 := by
      calc (25 : ℝ) = 5 * 5 := by norm_num
        _ ≤ Real.exp 4 * Real.exp 4 := mul_self_le_mul_self (by norm_num) h4
        _ = Real.exp 8 := by rw [← Real.exp_add]; norm_num
    have hneg : Real.exp (-8 : ℝ) ≤ 1 / 16 := by
      rw [Real.exp_neg]
      exact (inv_anti₀ (by norm_num) h8).trans (by norm_num)
    rw [show -(4 : ℝ) ^ 2 / (2 * (1 : ℝ≥0)) = -8 by norm_num]
    exact hneg
  rw [hset]
  exact htail.trans hexp

private lemma gaussianReal_four_Ici_ge :
    15 / 16 ≤ (gaussianReal (4 : ℝ) 1).real (Set.Ici 0) := by
  have hneg_map : (gaussianReal (4 : ℝ) 1).map (fun x : ℝ ↦ -x) = gaussianReal (-4 : ℝ) 1 := by
    simpa using (gaussianReal_map_neg (μ := (4 : ℝ)) (v := 1))
  have hcompl : (gaussianReal (4 : ℝ) 1).real (Set.Ici 0) +
      (gaussianReal (4 : ℝ) 1).real (Set.Iio 0) = 1 := by
    have hunion : Set.Ici (0 : ℝ) ∪ Set.Iio 0 = Set.univ := Set.Ici_union_Iio
    have hdisj : Disjoint (Set.Ici (0 : ℝ)) (Set.Iio 0) := Set.Ici_disjoint_Iio le_rfl
    rw [← measureReal_union hdisj measurableSet_Iio, hunion, probReal_univ]
  have hIio : (gaussianReal (4 : ℝ) 1).real (Set.Iio 0) ≤
      (gaussianReal (-4 : ℝ) 1).real (Set.Ici 0) := by
    rw [← hneg_map, Measure.real_def, Measure.real_def,
      Measure.map_apply measurable_neg measurableSet_Ici]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun x hx ↦ ?_)
    simp only [Set.mem_Iio, Set.mem_preimage, Set.mem_Ici] at hx ⊢
    linarith
  linarith [gaussianReal_neg_four_Ici_le]

private lemma klDiv_rad4_lower_bound :
    let m₄ : Measure ℝ :=
      (2⁻¹ : ℝ≥0) • gaussianReal 4 1 + (2⁻¹ : ℝ≥0) • gaussianReal (-4) 1
    let q₄ : Measure ℝ :=
      ENNReal.ofReal (3 / 4) • gaussianReal 4 1 + ENNReal.ofReal (1 / 4) • gaussianReal (-4) 1
    ENNReal.ofReal (2 / 25) ≤ klDiv m₄ q₄ := by
  intro m₄ q₄
  have hm_prob : IsProbabilityMeasure m₄ := by
    refine ⟨?_⟩
    simp [m₄, add_apply, smul_apply, ENNReal.inv_two_add_inv_two]
  have hq_prob : IsProbabilityMeasure q₄ := by
    refine ⟨?_⟩
    simp only [q₄, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hpinsker := TauCeti.two_mul_sq_measureReal_sub_le_klDiv
    (μ := m₄) (ν := q₄) (s := Set.Ici (0 : ℝ)) measurableSet_Ici
  have hm_real : m₄.real (Set.Ici 0) =
      (1 / 2) * (gaussianReal 4 1).real (Set.Ici 0) +
        (1 / 2) * (gaussianReal (-4) 1).real (Set.Ici 0) := by
    simp only [m₄, Measure.real_def, add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _))
        (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    norm_num
  have hq_real : q₄.real (Set.Ici 0) =
      (3 / 4) * (gaussianReal 4 1).real (Set.Ici 0) +
        (1 / 4) * (gaussianReal (-4) 1).real (Set.Ici 0) := by
    simp only [q₄, Measure.real_def, add_apply, smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  have hsq : 2 / 25 ≤ 2 * (m₄.real (Set.Ici 0) - q₄.real (Set.Ici 0)) ^ 2 := by
    have hdiff : q₄.real (Set.Ici 0) - m₄.real (Set.Ici 0) =
        (1 / 4) * ((gaussianReal 4 1).real (Set.Ici 0) -
          (gaussianReal (-4) 1).real (Set.Ici 0)) := by
      linarith
    have hgap : 4 / 5 ≤ (gaussianReal 4 1).real (Set.Ici 0) -
        (gaussianReal (-4) 1).real (Set.Ici 0) := by
      linarith [gaussianReal_four_Ici_ge, gaussianReal_neg_four_Ici_le]
    nlinarith [sq_nonneg (m₄.real (Set.Ici 0) - q₄.real (Set.Ici 0) + 1 / 5)]
  exact (ENNReal.ofReal_le_ofReal hsq).trans hpinsker

/-- **Counterexample to Lemma B.1 (`\ref{e:KL_ineq}`,
`main.tex:1130-1132`)**
under the paper's unconditional average-power constraint (`\eqref{eq:Power_Constraint}`):
there exist `0 < P`, `0 < vNoise`, a 1-round 2-arm `ChannelScheme Bool 2 Bool 1` satisfying
`SatisfiesPowerConstraint 1 P vNoise sch`, and two bandit instances `ν ν' : BanditInstance 2 1`
agreeing on arm `0` such that:
1. Every measurable single-round encoder `C : ℝ → ℝ` with `∫ x, C x ^ 2 ∂(ν.armDist 1) ≤ P`
   achieves single-round AWGN output KL divergence at most `ENNReal.ofReal (1 / 1000)`; yet
2. The transcript KL divergence `klDiv (transcriptLaw sch ν vNoise) (transcriptLaw sch ν' vNoise)`
   strictly exceeds the expected pull count of arm `1` multiplied by `ENNReal.ofReal (1 / 1000)`. -/
theorem lemma2_kl_ineq_counterexample :
    ∃ (P : ℝ) (vNoise : ℝ≥0) (sch : ChannelScheme Bool 2 Bool 1)
      (ν ν' : BanditInstance 2 1),
      0 < P ∧ 0 < vNoise ∧
      SatisfiesPowerConstraint 1 P vNoise sch ∧
      (∀ k : Fin 2, k ≠ 1 → ν.armDist k = ν'.armDist k) ∧
      (∀ C : ℝ → ℝ, Measurable C → ∫ x, C x ^ 2 ∂(ν.armDist 1) ≤ P →
        klDiv
          (((ν.armDist 1).prod (gaussianReal 0 vNoise)).map (fun xz : ℝ × ℝ ↦ C xz.1 + xz.2))
          (((ν'.armDist 1).prod (gaussianReal 0 vNoise)).map (fun xz : ℝ × ℝ ↦ C xz.1 + xz.2)) ≤
          ENNReal.ofReal (1 / 1000)) ∧
      (∑ t : Fin 1,
        (@protocolMeasure Bool _ 2 1 1 1 sch.μalg sch.isProb_alg ν vNoise)
          {ω | chosenArm sch.alg sch.enc t ω = 1}) * ENNReal.ofReal (1 / 1000) <
        klDiv (transcriptLaw sch ν vNoise) (transcriptLaw sch ν' vNoise) := by
  let ε : ℝ := 1 / 16000
  let P : ℝ := 1 / 1000
  let vNoise : ℝ≥0 := 1
  let μalg : Measure Bool :=
    ENNReal.ofReal ε • Measure.dirac true + ENNReal.ofReal (1 - ε) • Measure.dirac false
  have hμalg_prob : IsProbabilityMeasure μalg := by
    refine ⟨?_⟩
    simp only [μalg, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let sch : ChannelScheme Bool 2 Bool 1 :=
    { μalg := μalg
      isProb_alg := hμalg_prob
      alg :=
        { arm := fun _ u _ ↦ if u then 1 else 0
          sideInfo := fun _ u _ ↦ u
          decode := fun _ _ _ y _ ↦ y }
      enc := fun _ x s ↦ if s then 4 * x else 0
      measurable_arm := fun _ ↦
        (measurable_of_countable (fun u : Bool ↦ if u then (1 : Fin 2) else 0)).comp
          measurable_fst
      measurable_sideInfo := fun _ ↦ measurable_fst
      measurable_decode := fun _ ↦ measurable_fst.comp measurable_snd
      measurable_enc := fun _ ↦ by
        have heq : (fun p : ℝ × Bool ↦ if p.2 then 4 * p.1 else 0) =
            fun p ↦ if p.2 = true then 4 * p.1 else 0 := by ext p; simp
        rw [heq]
        exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
          (measurable_const.mul measurable_fst) measurable_const }
  let ν : BanditInstance 2 1 :=
    { armDist := fun k ↦ if k = 0 then radDist (1 / 4) else radDist 0
      arm_valid := fun k ↦ by
        fin_cases k
        · exact isArmRewardDist_radDist (by norm_num)
        · exact isArmRewardDist_radDist (by norm_num) }
  let ν' : BanditInstance 2 1 :=
    { armDist := fun k ↦ if k = 0 then radDist (1 / 4) else radDist (1 / 2)
      arm_valid := fun k ↦ by
        fin_cases k
        · exact isArmRewardDist_radDist (by norm_num)
        · exact isArmRewardDist_radDist (by norm_num) }
  have hpow_sch : SatisfiesPowerConstraint 1 P vNoise sch := by
    intro ρ t
    fin_cases t
    change Integrable (fun ω ↦ encodedSymbol sch.alg sch.enc 0 ω ^ 2)
        (@protocolMeasure Bool _ 2 1 1 1 sch.μalg sch.isProb_alg ρ vNoise) ∧
      ∫ ω, encodedSymbol sch.alg sch.enc 0 ω ^ 2
        ∂(@protocolMeasure Bool _ 2 1 1 1 sch.μalg sch.isProb_alg ρ vNoise) ≤ P
    let μ := @protocolMeasure Bool _ 2 1 1 1 sch.μalg sch.isProb_alg ρ vNoise
    have : IsProbabilityMeasure μ := isProbabilityMeasure_protocolMeasure sch.μalg ρ vNoise
    have : ∀ k : Fin 2, IsProbabilityMeasure (ρ.armDist k) := fun k ↦ (ρ.arm_valid k).isProb
    let φ : GameSampleSpace Bool 2 1 → Bool × ℝ := fun ω ↦ (ω.1, ω.2.1 (0, 1))
    have hφ : Measurable φ :=
      measurable_fst.prodMk ((measurable_pi_apply (0, 1)).comp (measurable_fst.comp measurable_snd))
    have hφ_law : μ.map φ = μalg.prod (ρ.armDist 1) := by
      refine (Measure.prod_eq fun C D hC hD ↦ ?_).symm
      rw [Measure.map_apply hφ (hC.prod hD),
        show φ ⁻¹' (C ×ˢ D) = C ×ˢ
          (((fun f : Fin 1 × Fin 2 → ℝ ↦ f (0, 1)) ⁻¹' D) ×ˢ Set.univ) by
          ext ω; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]; rfl,
        show μ = μalg.prod ((Measure.pi fun p : Fin 1 × Fin 2 ↦ ρ.armDist p.2).prod
          (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 vNoise)) from rfl,
        Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one,
        ← Measure.map_apply (measurable_pi_apply (0, 1)) hD,
        (measurePreserving_eval (fun p : Fin 1 × Fin 2 ↦ ρ.armDist p.2) (0, 1)).map_eq]
    let g : Bool × ℝ → ℝ := fun q ↦ if q.1 then 16 * q.2 ^ 2 else 0
    have hg_meas : Measurable g :=
      Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
        (measurable_const.mul (measurable_snd.pow_const 2)) measurable_const
    have hg_int : Integrable g (μalg.prod (ρ.armDist 1)) := by
      have h1 : Integrable (fun q : Bool × ℝ ↦ 16 * q.2 ^ 2) (μalg.prod (ρ.armDist 1)) := by
        have h2 : Integrable (fun x : ℝ ↦ 16 * x ^ 2) (ρ.armDist 1) :=
          (ρ.arm_valid 1).integrable_sq.const_mul 16
        exact h2.comp_snd μalg
      exact (h1.indicator
        (measurableSet_eq_fun measurable_fst (measurable_const (a := true)))).congr
        (Filter.Eventually.of_forall fun q ↦ by simp [Set.indicator, Set.mem_ofPred_eq, g])
    have hcomp_eq : (fun ω : GameSampleSpace Bool 2 1 ↦ encodedSymbol sch.alg sch.enc 0 ω ^ 2) =
        fun ω ↦ g (φ ω) := by
      ext ω
      simp only [g, φ, encodedSymbol_def, chosenArm_def, chosenSideInfo_def, sch]
      split_ifs <;> ring
    have hdirac_ft : (Measure.dirac false) ({true} : Set Bool) = 0 := by
      rw [Measure.dirac_apply]; simp
    refine ⟨?_, ?_⟩
    · rw [hcomp_eq]
      exact (integrable_map_measure hg_meas.aestronglyMeasurable hφ.aemeasurable).mp
        (hφ_law ▸ hg_int)
    · rw [hcomp_eq, ← integral_map hφ.aemeasurable hg_meas.aestronglyMeasurable, hφ_law,
        integral_prod g hg_int, integral_fintype, Fintype.sum_bool]
      · simp only [g, ↓reduceIte, Bool.false_eq_true, integral_zero, integral_const_mul,
          smul_eq_mul, Measure.real_def, mul_zero, add_zero]
        have hμ_true : (μalg {true}).toReal = ε := by
          simp only [μalg, add_apply, smul_apply, smul_eq_mul,
            Measure.dirac_apply_of_mem (Set.mem_singleton true), hdirac_ft,
            mul_one, mul_zero, add_zero,
            ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ ε)]
        rw [hμ_true]
        have hmom := (ρ.arm_valid 1).second_moment_le
        dsimp only [ε, P] at *
        norm_num at hmom
        linarith
      · exact Integrable.of_finite
  have hsingle (C : ℝ → ℝ) (hC : Measurable C) (hCP : ∫ x, C x ^ 2 ∂(ν.armDist 1) ≤ P) :
      klDiv
        (((ν.armDist 1).prod (gaussianReal 0 vNoise)).map (fun xz : ℝ × ℝ ↦ C xz.1 + xz.2))
        (((ν'.armDist 1).prod (gaussianReal 0 vNoise)).map (fun xz : ℝ × ℝ ↦ C xz.1 + xz.2)) ≤
        ENNReal.ofReal (1 / 1000) := by
    have hν1 : ν.armDist 1 = radDist 0 := rfl
    have hν'1 : ν'.armDist 1 = radDist (1 / 2) := rfl
    rw [hν1, hν'1,
      map_radDist_prod_gaussianReal (by norm_num : |(0 : ℝ)| ≤ 1) vNoise hC,
      map_radDist_prod_gaussianReal (by norm_num : |(1 / 2 : ℝ)| ≤ 1) vNoise hC]
    let f : Bool → ℝ := fun b ↦ if b then C 1 else C (-1)
    have hpow_f : (2⁻¹ : ℝ) * (f true ^ 2 + f false ^ 2) ≤ P := by
      have hint := integral_radDist (by norm_num : |(0 : ℝ)| ≤ 1) (fun x ↦ C x ^ 2)
      rw [hν1] at hCP
      simp only [f, ↓reduceIte, Bool.false_eq_true]
      dsimp only [P] at *
      norm_num at hint ⊢
      linarith
    have hm_eq : ENNReal.ofReal ((1 + (0 : ℝ)) / 2) • gaussianReal (C 1) vNoise +
        ENNReal.ofReal ((1 - (0 : ℝ)) / 2) • gaussianReal (C (-1)) vNoise =
        (2⁻¹ : ℝ≥0) • gaussianReal (f true) vNoise +
          (2⁻¹ : ℝ≥0) • gaussianReal (f false) vNoise := by
      have hhalf : ENNReal.ofReal (1 / 2) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
        rw [show (1 / 2 : ℝ) = ((2⁻¹ : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]
      have h1 : (1 + (0 : ℝ)) / 2 = 1 / 2 := by norm_num
      have h2 : (1 - (0 : ℝ)) / 2 = 1 / 2 := by norm_num
      simp only [f, ↓reduceIte, Bool.false_eq_true, vNoise, h1, h2, hhalf]
      congr 1
    have hq_eq : ENNReal.ofReal ((1 + (1 / 2 : ℝ)) / 2) • gaussianReal (C 1) vNoise +
        ENNReal.ofReal ((1 - (1 / 2 : ℝ)) / 2) • gaussianReal (C (-1)) vNoise =
        ENNReal.ofReal (1 / 2 + 1 / 4) • gaussianReal (f true) vNoise +
          ENNReal.ofReal (1 / 2 - 1 / 4) • gaussianReal (f false) vNoise := by
      norm_num [f, vNoise]
    rw [hm_eq, hq_eq]
    have hne : klDiv
        ((2⁻¹ : ℝ≥0) • gaussianReal (f true) vNoise +
          (2⁻¹ : ℝ≥0) • gaussianReal (f false) vNoise)
        (ENNReal.ofReal (1 / 2 + 1 / 4) • gaussianReal (f true) vNoise +
          ENNReal.ofReal (1 / 2 - 1 / 4) • gaussianReal (f false) vNoise) ≠ ∞ :=
      klDiv_symm_mix_ne_top _ _ (by norm_num)
    have hbound_real := klDiv_rademacher_awgn_le f (by norm_num : (0 : ℝ) ≤ P)
      (by norm_num : (0 : ℝ≥0) < vNoise) (by norm_num : |(1 / 4 : ℝ)| ≤ 1 / 4) hpow_f
    have hstep1 : 32 * (1 / 4 : ℝ) ^ 2 *
        (Real.log 2 * min ((1 / 2) * Real.logb 2 (1 + snr P vNoise)) 1) ≤ 1 / 1000 := by
      have hmin : min ((1 / 2) * Real.logb 2 (1 + snr P vNoise)) 1 ≤
          (1 / 2) * Real.logb 2 (1 + snr P vNoise) := min_le_left _ _
      have hlogb : Real.log 2 * ((1 / 2) * Real.logb 2 (1 + snr P vNoise)) =
          (1 / 2) * Real.log (1 + snr P vNoise) := by
        rw [Real.logb]; field_simp [(Real.log_pos one_lt_two).ne']
      have hlog_ub : Real.log (1 + snr P vNoise) ≤ 1 / 1000 := by
        have h1 := Real.log_le_sub_one_of_pos
          (by norm_num [snr_def, P, vNoise] : 0 < 1 + snr P vNoise)
        norm_num [snr_def, P, vNoise] at h1 ⊢
        linarith
      have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      nlinarith
    rw [← ENNReal.ofReal_toReal hne]
    exact ENNReal.ofReal_le_ofReal (hbound_real.trans hstep1)
  have hdirac_ft : (Measure.dirac false) ({true} : Set Bool) = 0 := by
    rw [Measure.dirac_apply]; simp
  have hpull_count :
      (∑ t : Fin 1,
        (@protocolMeasure Bool _ 2 1 1 1 sch.μalg sch.isProb_alg ν vNoise)
          {ω | chosenArm sch.alg sch.enc t ω = 1}) = ENNReal.ofReal ε := by
    have : ∀ k : Fin 2, IsProbabilityMeasure (ν.armDist k) := fun k ↦ (ν.arm_valid k).isProb
    rw [Fin.sum_univ_one]
    have hset : {ω : GameSampleSpace Bool 2 1 | chosenArm sch.alg sch.enc 0 ω = 1} =
        {true} ×ˢ Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, chosenArm_def, sch, Set.mem_prod, Set.mem_singleton_iff,
        Set.mem_univ, and_true]
      cases ω.1 <;> simp
    rw [hset, protocolMeasure_def, Measure.prod_prod, measure_univ, mul_one]
    simp only [sch, μalg, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_singleton true), hdirac_ft,
      mul_one, mul_zero, add_zero]
  let e : Bool × ℝ ≃ᵐ Transcript 2 1 :=
    { toFun := fun p _ ↦ (if p.1 then 1 else 0, p.2)
      invFun := fun tr ↦ (decide ((tr 0).1 = 1), (tr 0).2)
      left_inv := fun p ↦ by
        rcases p with ⟨_ | _, y⟩ <;> simp
      right_inv := fun tr ↦ by
        ext t : 1
        fin_cases t
        have hfin : (tr 0).1 = 0 ∨ (tr 0).1 = 1 :=
          Fin.exists_fin_two.mp ⟨(tr 0).1, rfl⟩
        rcases hfin with h0 | h1
        · exact Prod.ext (by simp [h0]) rfl
        · exact Prod.ext (by simp [h1]) rfl
      measurable_toFun := Measurable.of_eval fun _ ↦
        (measurable_of_countable (fun b : Bool ↦ (if b then (1 : Fin 2) else 0))).comp
          measurable_fst |>.prodMk measurable_snd
      measurable_invFun :=
        (measurable_of_countable (fun a : Fin 2 ↦ decide (a = 1))).comp
          (measurable_fst.comp (measurable_pi_apply 0)) |>.prodMk
          (measurable_snd.comp (measurable_pi_apply 0)) }
  let κ_of (ρ : BanditInstance 2 1) : Kernel Bool ℝ :=
    ⟨fun b ↦ if b then
        ((ρ.armDist 1).prod (gaussianReal 0 vNoise)).map (fun xz : ℝ × ℝ ↦ 4 * xz.1 + xz.2)
      else gaussianReal 0 vNoise, measurable_of_countable _⟩
  have hmarkov (ρ : BanditInstance 2 1) : IsMarkovKernel (κ_of ρ) :=
    ⟨fun b ↦ by
      have : IsProbabilityMeasure (ρ.armDist 1) := (ρ.arm_valid 1).isProb
      dsimp [κ_of]
      split_ifs
      · have hm : Measurable (fun xz : ℝ × ℝ ↦ 4 * xz.1 + xz.2) :=
          (measurable_const.mul measurable_fst).add measurable_snd
        exact ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      · infer_instance⟩
  have htr_law (ρ : BanditInstance 2 1) :
      (transcriptLaw sch ρ vNoise).map e.symm = sch.μalg ⊗ₘ κ_of ρ := by
    have : IsProbabilityMeasure sch.μalg := sch.isProb_alg
    have : ∀ k : Fin 2, IsProbabilityMeasure (ρ.armDist k) := fun k ↦ (ρ.arm_valid k).isProb
    have : IsMarkovKernel (κ_of ρ) := hmarkov ρ
    rw [transcriptLaw_def, Measure.map_map e.symm.measurable (measurable_runTranscript sch)]
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.map_apply (e.symm.measurable.comp (measurable_runTranscript sch)) hA,
      Measure.compProd_apply hA]
    have hpre : ((e.symm ∘ runTranscript sch.alg sch.enc) ⁻¹' A) =
        ({true} ×ˢ {yz : (Fin 1 × Fin 2 → ℝ) × (Fin 1 → ℝ) |
          (true, 4 * yz.1 (0, 1) + yz.2 0) ∈ A}) ∪
        ({false} ×ˢ {yz : (Fin 1 × Fin 2 → ℝ) × (Fin 1 → ℝ) |
          (false, yz.2 0) ∈ A}) := by
      ext ω
      have hsim0 : simulatePrefix sch.alg sch.enc ω 1 le_rfl 0 =
          (if ω.1 then 1 else 0,
            (if ω.1 then 4 * ω.2.1 (0, if ω.1 then 1 else 0) else 0) + ω.2.2 0) := by
        change simulatePrefix sch.alg sch.enc ω (0 + 1) le_rfl 0 = _
        rw [simulatePrefix_succ]
        simp [sch]
      simp only [Function.comp_apply, Set.mem_preimage, Set.mem_union, Set.mem_prod,
        Set.mem_singleton_iff, Set.mem_ofPred_eq, runTranscript_def]
      change (decide ((simulatePrefix sch.alg sch.enc ω 1 le_rfl 0).1 = 1),
        (simulatePrefix sch.alg sch.enc ω 1 le_rfl 0).2) ∈ A ↔ _
      rw [hsim0]
      cases ω.1 <;> simp
    have hdisj : Disjoint
        ({true} ×ˢ {yz : (Fin 1 × Fin 2 → ℝ) × (Fin 1 → ℝ) |
          (true, 4 * yz.1 (0, 1) + yz.2 0) ∈ A})
        ({false} ×ˢ {yz : (Fin 1 × Fin 2 → ℝ) × (Fin 1 → ℝ) |
          (false, yz.2 0) ∈ A}) := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      simp only [Set.mem_prod, Set.mem_singleton_iff] at h1 h2
      rw [h1.1] at h2
      cases h2.1
    have hm_true : MeasurableSet {yz : (Fin 1 × Fin 2 → ℝ) × (Fin 1 → ℝ) |
        (true, 4 * yz.1 (0, 1) + yz.2 0) ∈ A} := by
      have hm : Measurable (fun yz : (Fin 1 × Fin 2 → ℝ) × (Fin 1 → ℝ) ↦
          (true, 4 * yz.1 (0, 1) + yz.2 0)) :=
        measurable_const.prodMk
          ((measurable_const.mul ((measurable_pi_apply (0, 1)).comp measurable_fst)).add
            ((measurable_pi_apply 0).comp measurable_snd))
      exact hm hA
    have hm_false : MeasurableSet {yz : (Fin 1 × Fin 2 → ℝ) × (Fin 1 → ℝ) |
        (false, yz.2 0) ∈ A} := by
      have hm : Measurable (fun yz : (Fin 1 × Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ (false, yz.2 0)) :=
        measurable_const.prodMk ((measurable_pi_apply 0).comp measurable_snd)
      exact hm hA
    rw [hpre, measure_union hdisj (MeasurableSet.prod (measurableSet_singleton false) hm_false),
      protocolMeasure_def, Measure.prod_prod, Measure.prod_prod,
      lintegral_fintype, Fintype.sum_bool]
    have hlaw_pair :
        (((Measure.pi fun p : Fin 1 × Fin 2 ↦ ρ.armDist p.2).prod
            (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 vNoise)).map
          (fun yz : (Fin 1 × Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ (yz.1 (0, 1), yz.2 0))) =
        (ρ.armDist 1).prod (gaussianReal 0 vNoise) := by
      refine (Measure.prod_eq fun C D hC hD ↦ ?_).symm
      have hm : Measurable (fun yz : (Fin 1 × Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ (yz.1 (0, 1), yz.2 0)) :=
        ((measurable_pi_apply (0, 1)).comp measurable_fst).prodMk
          ((measurable_pi_apply 0).comp measurable_snd)
      rw [Measure.map_apply hm (hC.prod hD),
        show (fun yz : (Fin 1 × Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ (yz.1 (0, 1), yz.2 0)) ⁻¹'
          (C ×ˢ D) = ((fun x : Fin 1 × Fin 2 → ℝ ↦ x (0, 1)) ⁻¹' C) ×ˢ
            ((fun z : Fin 1 → ℝ ↦ z 0) ⁻¹' D) by ext yz; rfl,
        Measure.prod_prod,
        ← Measure.map_apply (measurable_pi_apply (0, 1)) hC,
        ← Measure.map_apply (measurable_pi_apply 0) hD,
        (measurePreserving_eval (fun p : Fin 1 × Fin 2 ↦ ρ.armDist p.2) (0, 1)).map_eq,
        (measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 vNoise) 0).map_eq]
    have hterm_true :
        ((Measure.pi fun p : Fin 1 × Fin 2 ↦ ρ.armDist p.2).prod
            (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 vNoise))
          {yz | (true, 4 * yz.1 (0, 1) + yz.2 0) ∈ A} =
        κ_of ρ true {y | (true, y) ∈ A} := by
      have hm1 : Measurable (fun yz : (Fin 1 × Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ (yz.1 (0, 1), yz.2 0)) :=
        ((measurable_pi_apply (0, 1)).comp measurable_fst).prodMk
          ((measurable_pi_apply 0).comp measurable_snd)
      have hm2 : Measurable (fun xz : ℝ × ℝ ↦ 4 * xz.1 + xz.2) :=
        (measurable_const.mul measurable_fst).add measurable_snd
      have hsub : MeasurableSet {y : ℝ | (true, y) ∈ A} := hA.preimage measurable_prodMk_left
      dsimp [κ_of]
      rw [Measure.map_apply hm2 hsub, ← hlaw_pair, Measure.map_apply hm1 (hm2 hsub)]
      rfl
    have hterm_false :
        ((Measure.pi fun p : Fin 1 × Fin 2 ↦ ρ.armDist p.2).prod
            (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 vNoise))
          {yz | (false, yz.2 0) ∈ A} =
        κ_of ρ false {y | (false, y) ∈ A} := by
      have hsub : MeasurableSet {y : ℝ | (false, y) ∈ A} := hA.preimage measurable_prodMk_left
      dsimp [κ_of]
      rw [Measure.prod_apply hm_false]
      have hsec (x : Fin 1 × Fin 2 → ℝ) :
          (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 vNoise)
            (Prod.mk x ⁻¹' {yz : (Fin 1 × Fin 2 → ℝ) × (Fin 1 → ℝ) | (false, yz.2 0) ∈ A}) =
          gaussianReal 0 vNoise {y | (false, y) ∈ A} := by
        conv_rhs =>
          rw [← (measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 vNoise) 0).map_eq,
            Measure.map_apply (measurable_pi_apply 0) hsub]
        rfl
      simp_rw [hsec]
      rw [lintegral_const, measure_univ, mul_one]
    rw [hterm_true, hterm_false, mul_comm (sch.μalg {true}), mul_comm (sch.μalg {false})]
    rfl
  have hkl_eq : klDiv (transcriptLaw sch ν vNoise) (transcriptLaw sch ν' vNoise) =
      ENNReal.ofReal ε * klDiv (κ_of ν true) (κ_of ν' true) := by
    have h1 : klDiv ((transcriptLaw sch ν vNoise).map e.symm)
        ((transcriptLaw sch ν' vNoise).map e.symm) ≤
        klDiv (transcriptLaw sch ν vNoise) (transcriptLaw sch ν' vNoise) :=
      klDiv_map_le _ _ e.symm.measurable
    have h2 : klDiv (transcriptLaw sch ν vNoise) (transcriptLaw sch ν' vNoise) ≤
        klDiv ((transcriptLaw sch ν vNoise).map e.symm)
          ((transcriptLaw sch ν' vNoise).map e.symm) := by
      have heq1 : ((transcriptLaw sch ν vNoise).map e.symm).map e = transcriptLaw sch ν vNoise := by
        rw [Measure.map_map e.measurable e.symm.measurable]; simp
      have heq2 : ((transcriptLaw sch ν' vNoise).map e.symm).map e =
          transcriptLaw sch ν' vNoise := by
        rw [Measure.map_map e.measurable e.symm.measurable]; simp
      conv_lhs => rw [← heq1, ← heq2]
      exact klDiv_map_le _ _ e.measurable
    have : IsMarkovKernel (κ_of ν) := hmarkov ν
    have : IsMarkovKernel (κ_of ν') := hmarkov ν'
    rw [le_antisymm h2 h1, htr_law ν, htr_law ν', TauCeti.klDiv_compProd_right,
      lintegral_fintype, Fintype.sum_bool]
    have hfalse : κ_of ν false = κ_of ν' false := rfl
    rw [hfalse, klDiv_self, zero_mul, add_zero]
    simp only [sch, μalg, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_singleton true), hdirac_ft,
      mul_one, mul_zero, add_zero]
    exact mul_comm _ _
  have hκ_true_lb : ENNReal.ofReal (2 / 25) ≤ klDiv (κ_of ν true) (κ_of ν' true) := by
    have hν1 : ν.armDist 1 = radDist 0 := rfl
    have hν'1 : ν'.armDist 1 = radDist (1 / 2) := rfl
    have h4 : Measurable (fun x : ℝ ↦ 4 * x) := measurable_const.mul measurable_id
    dsimp [κ_of]
    rw [hν1, hν'1,
      map_radDist_prod_gaussianReal (by norm_num : |(0 : ℝ)| ≤ 1) vNoise h4,
      map_radDist_prod_gaussianReal (by norm_num : |(1 / 2 : ℝ)| ≤ 1) vNoise h4]
    have hm_eq : ENNReal.ofReal ((1 + (0 : ℝ)) / 2) • gaussianReal (4 * 1) vNoise +
        ENNReal.ofReal ((1 - (0 : ℝ)) / 2) • gaussianReal (4 * (-1)) vNoise =
        (2⁻¹ : ℝ≥0) • gaussianReal 4 1 + (2⁻¹ : ℝ≥0) • gaussianReal (-4) 1 := by
      have hhalf : ENNReal.ofReal (1 / 2) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
        rw [show (1 / 2 : ℝ) = ((2⁻¹ : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]
      have h1 : (1 + (0 : ℝ)) / 2 = 1 / 2 := by norm_num
      have h2 : (1 - (0 : ℝ)) / 2 = 1 / 2 := by norm_num
      simp only [vNoise, h1, h2, hhalf]
      congr 1 <;> congr 1 <;> norm_num
    have hq_eq : ENNReal.ofReal ((1 + (1 / 2 : ℝ)) / 2) • gaussianReal (4 * 1) vNoise +
        ENNReal.ofReal ((1 - (1 / 2 : ℝ)) / 2) • gaussianReal (4 * (-1)) vNoise =
        ENNReal.ofReal (3 / 4) • gaussianReal 4 1 +
          ENNReal.ofReal (1 / 4) • gaussianReal (-4) 1 := by
      norm_num [vNoise]
    rw [hm_eq, hq_eq]
    exact klDiv_rad4_lower_bound
  refine ⟨P, vNoise, sch, ν, ν', by norm_num [P], by norm_num [vNoise], hpow_sch, ?_, hsingle, ?_⟩
  · intro k hk
    fin_cases k
    · rfl
    · exact absurd rfl hk
  · rw [hpull_count, hkl_eq]
    calc ENNReal.ofReal ε * ENNReal.ofReal (1 / 1000)
        = ENNReal.ofReal (ε * (1 / 1000)) :=
          (ENNReal.ofReal_mul (by norm_num [ε])).symm
      _ < ENNReal.ofReal (ε * (2 / 25)) :=
          (ENNReal.ofReal_lt_ofReal_iff (by norm_num [ε])).mpr (by norm_num [ε])
      _ = ENNReal.ofReal ε * ENNReal.ofReal (2 / 25) :=
          ENNReal.ofReal_mul (by norm_num [ε])
      _ ≤ ENNReal.ofReal ε * klDiv (κ_of ν true) (κ_of ν' true) :=
          mul_le_mul_of_nonneg_left hκ_true_lb bot_le

end Lemma2Counterexample

end Papers.arxiv_2304_12680
