module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiangshan Wang, Zheng Peng, "Stochastic Conjugate Frameworks for Nonconvex and Nonsmooth
Optimization", arXiv:2310.13251, https://arxiv.org/abs/2310.13251. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2310_13251.SarahVariance

import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2310_13251.InnerDescent
import Papers.arxiv_2310_13251.SearchDirection

/-!
# Practical Switching-Direction Variant (Acc-Prox-CG-SARAH-ST)

Combinatorial index-set analysis, inner-loop sublinear convergence, outer-loop linear
contraction, line-search complexity bounds, and noise-radius comparisons for the practical
switching-direction stochastic conjugate gradient algorithm (`Acc-Prox-CG-SARAH-ST`) of Wang and
Peng, *Stochastic Conjugate Frameworks for Nonconvex and Nonsmooth Optimization*
(`arXiv:2310.13251`), Section 5 and Appendix D of `SCG.tex`.

## Main declarations

* `Papers.arxiv_2310_13251.switchingConjSteps`,
  `Papers.arxiv_2310_13251.card_switchingConjSteps`,
  `Papers.arxiv_2310_13251.switchingConjSteps_eq_image_mul`,
  `Papers.arxiv_2310_13251.card_sdiff_switchingConjSteps`,
  `Papers.arxiv_2310_13251.sum_switchingConjSteps_sub_eq`,
  `Papers.arxiv_2310_13251.card_filter_succ_mem_switchingConjSteps`,
  `Papers.arxiv_2310_13251.total_switchingLineSearch_calls`: the regular-interval conjugate step
  set `H = {k ∈ [1, m - 1] | k % t = 0}`, its cardinality `⌊(m - 1) / t⌋`, its image formula,
  non-conjugate complement size, lagged-sum reindexing, and `S * q` line-search call bound.
* `Papers.arxiv_2310_13251.integral_uniform_iterate_eq`: expectation identity for a uniformly
  sampled inner iterate independent of the epoch trajectory.
* `Papers.arxiv_2310_13251.theorem3_alg4_sharp`,
  `Papers.arxiv_2310_13251.theorem3_alg4_gradMapping_upper_sharp`,
  `Papers.arxiv_2310_13251.theorem3_alg4_restarted_sharp`,
  `Papers.arxiv_2310_13251.theorem3_alg4`,
  `Papers.arxiv_2310_13251.theorem3_alg4_gradMapping_upper`,
  `Papers.arxiv_2310_13251.theorem3_alg4_restarted`: sharpened (`η₂ ≤ 1`) and literal `SCG.tex`
  line 800 inner-loop convergence bounds for the switching algorithm (for random step sizes,
  fixed upper step-size threshold `η₂`, and restarted initialization `d 0 = -∇f (w 0)`).
* `Papers.arxiv_2310_13251.scgC_lt_scgCSt`,
  `Papers.arxiv_2310_13251.deltaSt_printed_lt_repaired`,
  `Papers.arxiv_2310_13251.linear_recurrence_contraction`,
  `Papers.arxiv_2310_13251.theorem4_repaired_of_grad_le_gradMapping`,
  `Papers.arxiv_2310_13251.theorem4_s1`,
  `Papers.arxiv_2310_13251.theorem4_repaired_smooth`,
  `Papers.arxiv_2310_13251.theorem4_smooth_of_pow_le_half`: strict noise-radius comparison
  `C < C^{st}`, geometric recurrence contraction, and outer-loop linear convergence for general
  composite objectives (for general `s` under `‖∇f(w̃_k)‖² ≤ ‖G_{η₂}(w̃_k)‖²` on `1 ≤ k < s`,
  and unconditionally for `s = 1`) and smooth non-composite objectives (`φ = 0`, both for
  general `βHat ^ q < 1` with `scgCSt` and for `βHat ^ q ≤ 1 / 2` with literal `scgC`).

## Source correspondence

Read against `SCG.tex`:
* Section 5.1, `\label{alg4}` (lines 754–794): `Papers.arxiv_2310_13251.switchingConjSteps`,
  `Papers.arxiv_2310_13251.card_switchingConjSteps`,
  `Papers.arxiv_2310_13251.switchingConjSteps_eq_image_mul`.
* Section 5.1, `\label{theorem3}` (lines 795–811), and Appendix D (`\label{Thm3}`, lines
  1447–1493): `Papers.arxiv_2310_13251.theorem3_alg4_sharp`,
  `Papers.arxiv_2310_13251.theorem3_alg4_gradMapping_upper_sharp`,
  `Papers.arxiv_2310_13251.theorem3_alg4_restarted_sharp`,
  `Papers.arxiv_2310_13251.theorem3_alg4`,
  `Papers.arxiv_2310_13251.theorem3_alg4_gradMapping_upper`,
  `Papers.arxiv_2310_13251.theorem3_alg4_restarted`.
* Section 5.1, `\label{Thm4}` (lines 822–834):
  `Papers.arxiv_2310_13251.scgC_lt_scgCSt`,
  `Papers.arxiv_2310_13251.linear_recurrence_contraction`,
  `Papers.arxiv_2310_13251.theorem4_repaired_of_grad_le_gradMapping`,
  `Papers.arxiv_2310_13251.theorem4_s1`,
  `Papers.arxiv_2310_13251.theorem4_repaired_smooth`,
  `Papers.arxiv_2310_13251.theorem4_smooth_of_pow_le_half`.
* Section 5.1, line-search call bound (line 836):
  `Papers.arxiv_2310_13251.card_filter_succ_mem_switchingConjSteps`,
  `Papers.arxiv_2310_13251.total_switchingLineSearch_calls`.

## Source notes

1. In `SCG.tex` Section 5.1 (line 800), the display of Theorem 3 follows literally from
   `Thm3ParamCond` (`\label{Thm3}`, line 1481): `Thm3ParamCond` forces
   `0 ≤ 2 / η₂ - L * γ - 3` and hence `η₂ < 2 / 3 ≤ 1`, unlocking the `2x`
   firm-nonexpansiveness sharpening in `InnerDescent.lean` (`theorem3_alg4_sharp`,
   `theorem3_alg4_gradMapping_upper_sharp`, `theorem3_alg4_restarted_sharp`), which implies the
   literal line 800 display since `(1 + βHat) * (1 - βHat ^ q) ≤ 2 ≤ 2 * α` for
   `1 ≤ phiAux c₂ ≤ α`, `0 < βHat < 1`, and `1 ≤ q` (`theorem3_alg4`,
   `theorem3_alg4_gradMapping_upper`, `theorem3_alg4_restarted`).
2. In `SCG.tex` Appendix D (line 1464), the cardinality of `Finset.Icc 1 m \ H` is written as
   `m - 1 - q` instead of `m - q` (`card_sdiff_switchingConjSteps`), yielding `m - 1 + q` in
   line 1474 instead of `m + q`; since `m + q ≤ 2 * (m + q - 1)` for `m + q ≥ 2` and
   `\label{Thm3}` carries the factor `2 + 4 * η₂ ^ 2 = 2 * (1 + 2 * η₂ ^ 2)`, `Thm3ParamCond`
   suffices directly.
3. In `SCG.tex` Section 5.1 (lines 825–830), for smooth non-composite objectives (`φ = 0`),
   when `βHat ^ q ≤ 1 / 2` we have `scgCSt / 2 ≤ scgC`, yielding the literal line 829 bound with
   `scgC` (`theorem4_smooth_of_pow_le_half`), while for general `βHat ^ q < 1` (where
   `scgC < scgCSt` strictly, `scgC_lt_scgCSt`) `scgCSt / 2 ≤ scgCSt` gives
   `theorem4_repaired_smooth`. For general composite `φ ≠ 0`, outer-epoch telescoping uses
   `∫ ‖∇f(w̃_k)‖² ≤ ∫ ‖G_{η₂}(w̃_k)‖²` for `1 ≤ k < s`
   (`theorem4_repaired_of_grad_le_gradMapping`), which holds vacuously for `s = 1`
   (`theorem4_s1`).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2310_13251

/-! ### Switching index set `H` and line-search call count -/

section SwitchingIndexSet

/-- Index set `H = {k ∈ [1, m - 1] | k % t = 0}` of regular-interval conjugate gradient steps in
an inner epoch of length `m` with switching frequency `t`. -/
def switchingConjSteps (m t : ℕ) : Finset ℕ := (Finset.Icc 1 (m - 1)).filter (fun k ↦ k % t = 0)

/-- Defining formula for `Papers.arxiv_2310_13251.switchingConjSteps`. -/
theorem switchingConjSteps_def (m t : ℕ) :
    switchingConjSteps m t = (Finset.Icc 1 (m - 1)).filter (fun k ↦ k % t = 0) := rfl

/-- Membership characterization for `Papers.arxiv_2310_13251.switchingConjSteps`. -/
@[simp, grind =]
theorem mem_switchingConjSteps {m t k : ℕ} :
    k ∈ switchingConjSteps m t ↔ 1 ≤ k ∧ k ≤ m - 1 ∧ k % t = 0 := by
  simp only [switchingConjSteps_def, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- The conjugate step set `switchingConjSteps m t` is contained in `Finset.Icc 1 m`. -/
theorem switchingConjSteps_subset_Icc (m t : ℕ) : switchingConjSteps m t ⊆ Finset.Icc 1 m := by
  intro k hk; rw [mem_switchingConjSteps] at hk
  exact Finset.mem_Icc.2 ⟨hk.1, hk.2.1.trans (Nat.sub_le m 1)⟩

/-- For `0 < t`, `switchingConjSteps m t` is the image of `Finset.Icc 1 ((m - 1) / t)` under
multiplication by `t`. -/
theorem switchingConjSteps_eq_image_mul (m : ℕ) {t : ℕ} (ht : 0 < t) :
    switchingConjSteps m t = (Finset.Icc 1 ((m - 1) / t)).image (· * t) := by
  ext k; simp only [mem_switchingConjSteps, Finset.mem_image, Finset.mem_Icc]; constructor
  · rintro ⟨hk1, hkm, hkmod⟩; have hdvd : t ∣ k := Nat.dvd_of_mod_eq_zero hkmod
    refine ⟨k / t, ⟨Nat.div_pos (Nat.le_of_dvd hk1 hdvd) ht,
      (Nat.le_div_iff_mul_le ht).2 ?_⟩, Nat.div_mul_cancel hdvd⟩
    rwa [Nat.div_mul_cancel hdvd]
  · rintro ⟨j, ⟨hj1, hjd⟩, rfl⟩
    exact ⟨Nat.mul_pos hj1 ht,
      (Nat.mul_le_mul_right t hjd).trans (Nat.div_mul_le_self (m - 1) t), Nat.mul_mod_left j t⟩

/-- Cardinality of the switching conjugate step set: for `0 < t`,
`#(switchingConjSteps m t) = (m - 1) / t`. -/
theorem card_switchingConjSteps (m : ℕ) {t : ℕ} (ht : 0 < t) :
    #(switchingConjSteps m t) = (m - 1) / t := by
  rw [switchingConjSteps_eq_image_mul m ht,
    Finset.card_image_of_injective _ (fun a b hab ↦ Nat.mul_right_cancel ht hab),
    Nat.card_Icc, Nat.add_sub_cancel]

/-- Cardinality of the complementary non-conjugate steps `Finset.Icc 1 m \ switchingConjSteps m t`
for `0 < t`: equals `m - (m - 1) / t`. -/
theorem card_sdiff_switchingConjSteps {m t : ℕ} (ht : 0 < t) :
    #(Finset.Icc 1 m \ switchingConjSteps m t) = m - (m - 1) / t := by
  rw [Finset.card_sdiff_of_subset (switchingConjSteps_subset_Icc m t), Nat.card_Icc,
    Nat.add_sub_cancel, card_switchingConjSteps m ht]

/-- Reindexing a lagged sum over `switchingConjSteps m t` (for `0 < t`) to a sum over
`j ∈ Finset.range ((m - 1) / t)` evaluated at `j * t`. -/
theorem sum_switchingConjSteps_sub_eq (m : ℕ) {t : ℕ} (ht : 0 < t) (F : ℕ → ℝ) :
    ∑ k ∈ switchingConjSteps m t, F (k - t) = ∑ j ∈ Finset.range ((m - 1) / t), F (j * t) := by
  rw [switchingConjSteps_eq_image_mul m ht,
    Finset.sum_image (f := fun k ↦ F (k - t)) (fun a _ b _ hab ↦ Nat.mul_right_cancel ht hab)]
  refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
  · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
  · intro i hi; rw [Finset.mem_range] at hi
    exact ⟨i + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
  · intro j hj; rw [Finset.mem_Icc] at hj; congr 1; rw [Nat.sub_mul, one_mul]

/-- For `1 < t`, every conjugate step `k ∈ switchingConjSteps m t` has
`k - 1 ∈ Finset.Icc 1 (m - 1)` as its preceding line-search step, so the number of essential
line-search steps per epoch equals `(m - 1) / t`. -/
theorem card_filter_succ_mem_switchingConjSteps (m : ℕ) {t : ℕ} (ht : 1 < t) :
    #((Finset.Icc 1 (m - 1)).filter (fun k ↦ k + 1 ∈ switchingConjSteps m t)) = (m - 1) / t := by
  have hbij : #((Finset.Icc 1 (m - 1)).filter (fun k ↦ k + 1 ∈ switchingConjSteps m t)) =
      #(switchingConjSteps m t) := by
    refine Finset.card_bij (fun k _ ↦ k + 1) (fun _ hk ↦ (Finset.mem_filter.1 hk).2)
      (fun _ _ _ _ h ↦ by omega) fun j hj ↦ ?_
    rw [mem_switchingConjSteps] at hj
    have hj2 : 2 ≤ j := ht.trans_le (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hj.2.2))
    refine ⟨j - 1, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩, by omega⟩
    rw [show j - 1 + 1 = j by omega]; exact mem_switchingConjSteps.2 hj
  rw [hbij, card_switchingConjSteps m (Nat.zero_lt_of_lt ht)]

/-- Total essential line-search calls across `S` epochs of length `m` with switching frequency
`1 < t` equal `S * ((m - 1) / t)`. -/
theorem total_switchingLineSearch_calls (S m : ℕ) {t : ℕ} (ht : 1 < t) :
    ∑ _s ∈ Finset.range S,
        #((Finset.Icc 1 (m - 1)).filter (fun k ↦ k + 1 ∈ switchingConjSteps m t)) =
      S * ((m - 1) / t) := by
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul,
    card_filter_succ_mem_switchingConjSteps m ht]

end SwitchingIndexSet

/-! ### Uniform inner-iterate expectation identity -/

section UniformIterate

/-- Expectation identity for a uniformly chosen inner iterate: if `K : Ω → Fin (m + 1)` is
independent of `ω ↦ (k ↦ G (w k ω))`, has uniform marginal `μ.real {ω | K ω = k} = (m + 1 : ℝ)⁻¹`,
and each `ω ↦ G (w k ω)` is `μ`-integrable, then
`∫ ω, G (w (K ω) ω) ∂μ = ((m + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (m + 1), ∫ ω, G (w k ω) ∂μ`. -/
theorem integral_uniform_iterate_eq {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} {w : ℕ → Ω → H} {G : H → ℝ} {K : Ω → Fin (m + 1)}
    (hK_meas : Measurable K) (hG_meas : ∀ k : Fin (m + 1), Measurable (fun ω ↦ G (w k ω)))
    (hindep : ProbabilityTheory.IndepFun K (fun ω (k : Fin (m + 1)) ↦ G (w k ω)) μ)
    (hunif : ∀ k : Fin (m + 1), μ.real {ω | K ω = k} = ((m : ℝ) + 1)⁻¹)
    (hInt : ∀ k : Fin (m + 1), Integrable (fun ω ↦ G (w k ω)) μ) :
    ∫ ω, G (w (K ω) ω) ∂μ =
      ((m : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (m + 1), ∫ ω, G (w k ω) ∂μ := by
  classical
  have hdecomp : (fun ω ↦ G (w (K ω) ω)) = fun ω ↦
      ∑ k : Fin (m + 1), Set.indicator {ω' | K ω' = k} (fun _ ↦ (1 : ℝ)) ω * G (w k ω) := by
    ext ω
    have hterm : ∀ k : Fin (m + 1),
        Set.indicator {ω' | K ω' = k} (fun _ ↦ (1 : ℝ)) ω * G (w k ω) =
          if k = K ω then G (w (K ω) ω) else 0 := fun k ↦ by
      by_cases hk : k = K ω
      · subst hk; simp
      · have hne : K ω ≠ k := Ne.symm hk; simp [hk, hne]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_ite_eq']; simp
  have hterm_int : ∀ k : Fin (m + 1),
      Integrable (fun ω ↦ Set.indicator {ω' | K ω' = k} (fun _ ↦ (1 : ℝ)) ω * G (w k ω)) μ :=
    fun k ↦ by
      have heq : (fun ω ↦ Set.indicator {ω' | K ω' = k} (fun _ ↦ (1 : ℝ)) ω * G (w k ω)) =
          Set.indicator {ω' | K ω' = k} (fun ω ↦ G (w k ω)) := by
        ext ω; by_cases hk : K ω = k <;> simp [hk]
      rw [heq]; exact (hInt k).indicator (hK_meas (measurableSet_singleton k))
  have hterm_val : ∀ k : Fin (m + 1),
      ∫ ω, Set.indicator {ω' | K ω' = k} (fun _ ↦ (1 : ℝ)) ω * G (w k ω) ∂μ =
        ((m : ℝ) + 1)⁻¹ * ∫ ω, G (w k ω) ∂μ := fun k ↦ by
    have hindk : ProbabilityTheory.IndepFun
        (fun ω ↦ Set.indicator {ω' | K ω' = k} (fun _ ↦ (1 : ℝ)) ω) (fun ω ↦ G (w k ω)) μ :=
      hindep.comp ((measurable_const : Measurable (fun _ : Fin (m + 1) ↦ (1 : ℝ))).indicator
        (measurableSet_singleton k)) (measurable_pi_apply k)
    have hmul := hindk.integral_fun_mul_eq_mul_integral
      (StronglyMeasurable.indicator stronglyMeasurable_const
        (hK_meas (measurableSet_singleton k))).aestronglyMeasurable
      (hG_meas k).stronglyMeasurable.aestronglyMeasurable
    have hInd_int :
        ∫ ω, Set.indicator {ω' | K ω' = k} (fun _ ↦ (1 : ℝ)) ω ∂μ = ((m : ℝ) + 1)⁻¹ := by
      have hset : {ω' | K ω' = k} = K ⁻¹' {k} := rfl
      change ∫ ω, (K ⁻¹' {k}).indicator (1 : Ω → ℝ) ω ∂μ = ((m : ℝ) + 1)⁻¹
      rw [integral_indicator_one (hK_meas (measurableSet_singleton k)), ← hset, hunif k]
    rw [hmul, hInd_int]
  rw [hdecomp, integral_finsetSum Finset.univ fun k _ ↦ hterm_int k]
  simp_rw [hterm_val, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k ↦ ∫ ω, G (w k ω) ∂μ)]

end UniformIterate

/-! ### Private L² and algebraic bridge helpers for Algorithm 4 -/

section InnerSwitchingHelpers

private lemma memLp_iterate_of_momentum {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {γ : ℝ} {w y : ℕ → Ω → H} {m : ℕ}
    (hw0 : MemLp (w 0) 2 μ) (hy : ∀ j < m, MemLp (y j) 2 μ)
    (hw_step : ∀ j < m, ∀ ω, w (j + 1) ω = scgMomentumStep γ (w j ω) (y j ω)) :
    ∀ j ≤ m, MemLp (w j) 2 μ := by
  intro j; induction j with
  | zero => intro _; exact hw0
  | succ j ih =>
    intro hj; have hj_lt : j < m := Nat.lt_of_succ_le hj
    rw [show w (j + 1) = (1 - γ) • w j + γ • y j by
      ext ω; simp [hw_step j hj_lt ω, scgMomentumStep_def]]
    exact ((ih hj_lt.le).const_smul (1 - γ)).add ((hy j hj_lt).const_smul γ)

private lemma memLp_finiteSumGrad_of_avgSmooth {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ} {L : ℝ}
    {f : Fin n → H → ℝ} {g : Fin n → H → H} (hSmooth : HasAvgSmoothGrad L f g) {w : Ω → H}
    (hw : MemLp w 2 μ) : MemLp (fun ω ↦ TauCeti.finiteSumGrad g (w ω)) 2 μ := by
  rw [show (fun ω ↦ TauCeti.finiteSumGrad g (w ω)) = (n : ℝ)⁻¹ • fun ω ↦ ∑ i : Fin n, g i (w ω) by
    ext ω; simp only [TauCeti.finiteSumGrad_def, Pi.smul_apply]]
  exact (memLp_finsetSum Finset.univ fun i _ ↦ hSmooth.memLp_grad_comp i hw).const_smul (n : ℝ)⁻¹

private lemma memLp_sarah_iterate {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ℱ : Filtration ℕ m₀}
    {n b m : ℕ} {L : ℝ} {f : Fin n → H → ℝ} {g : Fin n → H → H} (hSmooth : HasAvgSmoothGrad L f g)
    {w v : ℕ → Ω → H} {B : ℕ → Ω → Finset (Fin n)} (hw_L2 : ∀ j ≤ m, MemLp (w j) 2 μ)
    (hB : ∀ j < m, IsUniformMiniBatchGiven μ (ℱ (j + 1)) b (B (j + 1)))
    (hv0 : ∀ ω, v 0 ω = TauCeti.finiteSumGrad g (w 0 ω))
    (hv_step : ∀ j < m, ∀ ω,
      v (j + 1) ω = sarahGradUpdate g (B (j + 1) ω) (w j ω) (w (j + 1) ω) (v j ω)) :
    ∀ j ≤ m, MemLp (v j) 2 μ := by
  classical
  intro j; induction j with
  | zero =>
    intro _; rw [show v 0 = fun ω ↦ TauCeti.finiteSumGrad g (w 0 ω) from funext hv0]
    exact memLp_finiteSumGrad_of_avgSmooth hSmooth (hw_L2 0 (Nat.zero_le m))
  | succ j ih =>
    intro hj; have hj_lt : j < m := Nat.lt_of_succ_le hj
    let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard b
    have hg_L2 : ∀ i : Fin n, MemLp (fun ω ↦ g i (w (j + 1) ω) - g i (w j ω)) 2 μ := fun i ↦
      (hSmooth.memLp_grad_comp i (hw_L2 (j + 1) hj)).sub
        (hSmooth.memLp_grad_comp i (hw_L2 j hj_lt.le))
    have hdiff_eq : (fun ω ↦ v (j + 1) ω - v j ω) = fun ω ↦ ∑ S ∈ P, Set.indicator
        {ω' | B (j + 1) ω' = S} (fun ω' ↦
          ProbabilityTheory.miniBatchAvg (fun i ↦ g i (w (j + 1) ω') - g i (w j ω')) S) ω := by
      ext ω; rw [hv_step j hj_lt ω, sarahGradUpdate_sub_self]
      have hterm : ∀ S ∈ P,
          Set.indicator {ω' | B (j + 1) ω' = S} (fun ω' ↦
            ProbabilityTheory.miniBatchAvg (fun i ↦ g i (w (j + 1) ω') - g i (w j ω')) S) ω =
          if S = B (j + 1) ω then
            ProbabilityTheory.miniBatchAvg (fun i ↦ g i (w (j + 1) ω) - g i (w j ω)) (B (j + 1) ω)
          else 0 := fun S _ ↦ by
        by_cases hS : S = B (j + 1) ω
        · subst hS; simp
        · have hne : B (j + 1) ω ≠ S := Ne.symm hS; simp [hS, hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
        ite_eq_left_iff.2 fun h ↦ absurd ((hB j hj_lt).mem_powersetCard ω) h]
    have hinc_L2 : MemLp (fun ω ↦ v (j + 1) ω - v j ω) 2 μ := by
      rw [hdiff_eq]; refine memLp_finsetSum P fun S _ ↦ ?_
      have havg_L2 : MemLp (fun ω ↦
          ProbabilityTheory.miniBatchAvg (fun i ↦ g i (w (j + 1) ω) - g i (w j ω)) S) 2 μ := by
        rw [show (fun ω ↦ ProbabilityTheory.miniBatchAvg
            (fun i ↦ g i (w (j + 1) ω) - g i (w j ω)) S) =
            (#S : ℝ)⁻¹ • fun ω ↦ ∑ i ∈ S, (g i (w (j + 1) ω) - g i (w j ω)) by
          ext ω; simp only [ProbabilityTheory.miniBatchAvg_def, Pi.smul_apply]]
        exact (memLp_finsetSum S fun i _ ↦ hg_L2 i).const_smul (#S : ℝ)⁻¹
      exact havg_L2.indicator ((hB j hj_lt).measurableSet_eq S).nullMeasurableSet
    rw [show v (j + 1) = (fun ω ↦ v (j + 1) ω - v j ω) + v j by ext ω; simp]
    exact hinc_L2.add (ih hj_lt.le)

private lemma switching_prep_integrability {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℕ m₀} {n m t b : ℕ} {L γ η₁ βHat : ℝ} {f : Fin n → H → ℝ} {g : Fin n → H → H}
    {φ : H → EReal} {w y d v : ℕ → Ω → H} {η : ℕ → Ω → ℝ≥0} {β : ℕ → Ω → ℝ}
    {B : ℕ → Ω → Finset (Fin n)} (hSmooth : HasAvgSmoothGrad L f g)
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hη₁ : 0 < η₁)
    (hη_lo : ∀ k ∈ Finset.range (m + 1), ∀ ω, η₁ ≤ (η k ω : ℝ)) (hw0 : ∀ ω, φ (w 0 ω) ≠ ⊤)
    (hy : ∀ k ∈ Finset.range (m + 1), ∀ ω, y k ω = scgProxStep φ (η k ω) (w k ω) (d k ω))
    (hw : ∀ k ∈ Finset.range (m + 1), ∀ ω, w (k + 1) ω = scgMomentumStep γ (w k ω) (y k ω))
    (hv0 : ∀ ω, v 0 ω = TauCeti.finiteSumGrad g (w 0 ω))
    (hv_step : ∀ j < m, ∀ ω,
      v (j + 1) ω = sarahGradUpdate g (B (j + 1) ω) (w j ω) (w (j + 1) ω) (v j ω))
    (hB : ∀ j < m, IsUniformMiniBatchGiven μ (ℱ (j + 1)) b (B (j + 1)))
    (hw0_L2 : MemLp (w 0) 2 μ) (hy_L2 : ∀ j ≤ m, MemLp (y j) 2 μ) {h : Ω → H}
    (hh_L2 : MemLp h 2 μ) (hβ0 : 0 < βHat)
    (hβ_fr : ∀ k ∈ switchingConjSteps m t, ∀ ω, |β k ω| ≤ betaFR (v (k - t) ω) (v k ω))
    (hv_fr : ∀ k ∈ switchingConjSteps m t, ∀ ω, ‖v k ω‖ ^ 2 ≤ βHat * ‖v (k - t) ω‖ ^ 2) :
    (∀ k ∈ Finset.range (m + 1), Integrable (fun ω ↦ ‖y k ω - w k ω‖ ^ 2) μ) ∧
    (∀ k ∈ Finset.Icc 1 m, Integrable (fun ω ↦ ‖TauCeti.finiteSumGrad g (w k ω) - v k ω‖ ^ 2) μ) ∧
    Integrable (fun ω ↦ ‖TauCeti.finiteSumGrad g (w 0 ω) - h ω‖ ^ 2) μ ∧
    (∀ k ∈ switchingConjSteps m t, ∀ ω, |β k ω| ≤ βHat) ∧ (∀ ω, φ (w (m + 1) ω) ≠ ⊤) := by
  have hw_L2 := memLp_iterate_of_momentum hw0_L2 (fun j hj ↦ hy_L2 j hj.le)
    (fun j hj ↦ hw j (Finset.mem_range.2 (by omega)))
  have hv_L2 := memLp_sarah_iterate hSmooth hw_L2 hB hv0 hv_step
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, ?_, ?_, fun ω ↦ ?_⟩
  · have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
    exact ((hy_L2 k hkm).sub (hw_L2 k hkm)).integrable_norm_pow (by norm_num)
  · have hkm : k ≤ m := (Finset.mem_Icc.1 hk).2
    exact ((memLp_finiteSumGrad_of_avgSmooth hSmooth (hw_L2 k hkm)).sub
      (hv_L2 k hkm)).integrable_norm_pow (by norm_num)
  · exact ((memLp_finiteSumGrad_of_avgSmooth hSmooth hw0_L2).sub hh_L2).integrable_norm_pow
      (by norm_num)
  · exact fun k hk ω ↦ abs_le_of_abs_le_betaFR hβ0.le (hβ_fr k hk ω) (hv_fr k hk ω)
  · exact apply_iterate_scgMomentumStep_ne_top hφ hlsc hconv ⟨hγ0.le, hγ1⟩ (hw0 ω)
      (fun k hk ↦ NNReal.coe_pos.1 (hη₁.trans_le (hη_lo k hk ω)))
      (fun k hk ↦ hy k hk ω) (fun k hk ↦ hw k hk ω) le_rfl

private lemma sum_switching_dir_sq_le {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m t : ℕ} {c₂ α βHat τ σ : ℝ}
    (ht : 0 < t) (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1) (hα : phiAux c₂ ≤ α) (hβ0 : 0 ≤ βHat)
    (hβ1 : βHat < 1) {v d : ℕ → Ω → H} {β : ℕ → Ω → ℝ}
    (hv0_int : Integrable (fun ω ↦ ‖v 0 ω‖ ^ 2) μ)
    (hdiff_int : Integrable (fun ω ↦ |‖d 0 ω‖ ^ 2 - ‖v 0 ω‖ ^ 2|) μ)
    (hinit : ∀ ω, -⟪v 0 ω, d 0 ω⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v 0 ω‖ ^ 2)
    (hdev : ∫ ω, |‖d 0 ω‖ ^ 2 - ‖v 0 ω‖ ^ 2| ∂μ ≤ τ * σ ^ 2)
    (hd_conj : ∀ k ∈ switchingConjSteps m t, ∀ ω, d k ω = -v k ω + β k ω • d (k - t) ω)
    (hβ_fr : ∀ k ∈ switchingConjSteps m t, ∀ ω, |β k ω| ≤ betaFR (v (k - t) ω) (v k ω))
    (hv_fr : ∀ k ∈ switchingConjSteps m t, ∀ ω, ‖v k ω‖ ^ 2 ≤ βHat * ‖v (k - t) ω‖ ^ 2)
    (hwolfe : ∀ k ∈ switchingConjSteps m t, ∀ ω,
      |⟪v k ω, d (k - t) ω⟫_ℝ| ≤ -c₂ * ⟪v (k - t) ω, d (k - t) ω⟫_ℝ) :
    ∑ k ∈ switchingConjSteps m t, ∫ ω, ‖d (k - t) ω‖ ^ 2 ∂μ ≤
      (α * (1 - βHat ^ ((m - 1) / t))) / ((1 - βHat) ^ 2 * (1 + βHat)) *
          ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ +
        (1 - βHat ^ (2 * ((m - 1) / t))) / (1 - βHat ^ 2) * τ * σ ^ 2 := by
  let q : ℕ := (m - 1) / t
  rw [sum_switchingConjSteps_sub_eq m ht (fun j ↦ ∫ ω, ‖d j ω‖ ^ 2 ∂μ)]
  rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
  · rw [show (m - 1) / t = 0 from hq0]; simp
  · have hmem : ∀ j, j + 1 ≤ q → (j + 1) * t ∈ switchingConjSteps m t := fun j hj ↦ by
      rw [switchingConjSteps_eq_image_mul m ht]
      exact Finset.mem_image_of_mem _ (Finset.mem_Icc.2 ⟨by omega, hj⟩)
    have hsub : ∀ j : ℕ, (j + 1) * t - t = j * t := fun j ↦ by
      rw [add_mul, one_mul, Nat.add_sub_cancel]
    let v' : ℕ → Ω → H := fun j ω ↦ if j < q then v (j * t) ω else 0
    let β' : ℕ → Ω → ℝ := fun j ω ↦ if j < q then β (j * t) ω else 0
    let d' : ℕ → Ω → H := fun j ω ↦ if j < q then d (j * t) ω else 0
    have hv'0 : (fun ω ↦ v' 0 ω) = fun ω ↦ v 0 ω := by ext ω; simp [v', hq_pos]
    have hd'0 : (fun ω ↦ d' 0 ω) = fun ω ↦ d 0 ω := by ext ω; simp [d', hq_pos]
    have hd_rec : ∀ j ω,
        d' ((j + 1) * 1) ω = -v' ((j + 1) * 1) ω + β' ((j + 1) * 1) ω • d' (j * 1) ω := by
      intro j ω; simp only [mul_one, d', v', β']
      by_cases hj1 : j + 1 < q
      · have hj : j < q := by omega
        simp only [hj1, hj, ↓reduceIte]
        simpa [hsub j] using hd_conj ((j + 1) * t) (hmem j (by omega)) ω
      · simp [hj1]
    have hβ_rec : ∀ j ω, |β' ((j + 1) * 1) ω| ≤ betaFR (v' (j * 1) ω) (v' ((j + 1) * 1) ω) := by
      intro j ω; simp only [mul_one, β', v']
      by_cases hj1 : j + 1 < q
      · have hj : j < q := by omega
        simp only [hj1, hj, ↓reduceIte]
        simpa [hsub j] using hβ_fr ((j + 1) * t) (hmem j (by omega)) ω
      · simp [hj1, betaFR_zero_right]
    have hv_rec : ∀ j ω, ‖v' ((j + 1) * 1) ω‖ ^ 2 ≤ βHat * ‖v' (j * 1) ω‖ ^ 2 := by
      intro j ω; simp only [mul_one, v']
      by_cases hj1 : j + 1 < q
      · have hj : j < q := by omega
        simp only [hj1, hj, ↓reduceIte]
        simpa [hsub j] using hv_fr ((j + 1) * t) (hmem j (by omega)) ω
      · simp only [hj1, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow]
        exact mul_nonneg hβ0 (sq_nonneg _)
    have hwolfe_rec : ∀ j ω,
        |⟪v' ((j + 1) * 1) ω, d' (j * 1) ω⟫_ℝ| ≤ -c₂ * ⟪v' (j * 1) ω, d' (j * 1) ω⟫_ℝ := by
      intro j ω; simp only [mul_one, v', d']
      by_cases hj1 : j + 1 < q
      · have hj : j < q := by omega
        simp only [hj1, hj, ↓reduceIte]
        simpa [hsub j] using hwolfe ((j + 1) * t) (hmem j (by omega)) ω
      · simp only [hj1, ↓reduceIte, inner_zero_left, abs_zero]
        by_cases hj : j < q
        · have hk := hwolfe ((j + 1) * t) (hmem j (by omega)) ω
          rw [hsub j] at hk; simp only [hj, ↓reduceIte]; exact (abs_nonneg _).trans hk
        · simp [hj]
    have hsum := sum_integral_norm_searchDir_switching_le (t := 1) hc₂0 hc₂1 hα hβ0 hβ1
      (v := v') (d := d') (β := β') (by simpa [hv'0] using hv0_int)
      (by simpa [hv'0, hd'0] using hdiff_int) (by simpa [hv'0, hd'0] using hinit)
      (by simpa [hv'0, hd'0] using hdev) hd_rec hβ_rec hv_rec hwolfe_rec q
    simp only [mul_one, hv'0] at hsum
    have hrew : ∑ j ∈ Finset.range q, ∫ ω, ‖d (j * t) ω‖ ^ 2 ∂μ =
        ∑ j ∈ Finset.range q, ∫ ω, ‖d' j ω‖ ^ 2 ∂μ :=
      Finset.sum_congr rfl fun j hj ↦ by simp only [d', Finset.mem_range.1 hj, ↓reduceIte]
    rwa [hrew]

private lemma eta2_le_one_of_thm3 {n b m t : ℕ} {L γ η₂ : ℝ}
    (hb1 : 1 ≤ b) (hbn : b ≤ n) (hn2 : 2 ≤ n) (ht : 0 < t) (htm : t ≤ m - 1)
    (hL : 0 < L) (hγ : 0 < γ) (hThm3 : Thm3ParamCond n b m ((m - 1) / t) L γ η₂) :
    η₂ ≤ 1 := by
  let q : ℕ := (m - 1) / t
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le ht).2 (by simpa using htm)
  rw [thm3ParamCond_iff] at hThm3
  have hden : 0 < (b : ℝ) * ((n : ℝ) - 1) :=
    mul_pos (Nat.cast_pos.2 hb1) (sub_pos.2 (by exact_mod_cast (by omega : 1 < n)))
  have hnb : 0 ≤ (n : ℝ) - b := sub_nonneg.2 (by exact_mod_cast hbn)
  have hmq : 0 ≤ (m : ℝ) + (q : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast (by omega : 1 ≤ m + q))
  have hlead : 0 ≤ (2 + 4 * η₂ ^ 2) * (((n : ℝ) - b) / ((b : ℝ) * ((n : ℝ) - 1))) *
      L ^ 2 * γ ^ 2 * ((m : ℝ) + (q : ℝ) - 1) := by positivity
  have hdiv3 : 3 < 2 / η₂ := by linarith [mul_pos hL hγ]
  have hη₂_pos : 0 < η₂ := by
    by_contra! hle
    have hle0 : 2 / η₂ ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_two hle
    linarith
  have hmul : 3 * η₂ < 2 := (lt_div_iff₀ hη₂_pos).1 hdiv3
  linarith

private lemma switching_epoch_core {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ℱ : Filtration ℕ m₀}
    {n b m t : ℕ} {L γ η₂ c₂ α βHat τ σ cG : ℝ} {f : Fin n → H → ℝ} {g : Fin n → H → H}
    {φ : H → EReal} {wStar : H} {w y d v : ℕ → Ω → H} {B : ℕ → Ω → Finset (Fin n)} {h : Ω → H}
    {β : ℕ → Ω → ℝ} (G : ℕ → Ω → ℝ) (hb1 : 1 ≤ b) (hbn : b ≤ n) (hn2 : 2 ≤ n) (ht : 0 < t)
    (htm : t ≤ m - 1) (hSmooth : HasAvgSmoothGrad L f g) (hwStar : ∀ x, φ x ≠ ⊤ →
      TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar ≤
        TauCeti.compositeObj (TauCeti.finiteSumObj f) φ x)
    (hwStar_dom : φ wStar ≠ ⊤)
    (hγ0 : 0 < γ) (hThm3 : Thm3ParamCond n b m ((m - 1) / t) L γ η₂)
    (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1) (hα : phiAux c₂ ≤ α) (hβ0 : 0 < βHat) (hβ1 : βHat < 1)
    (hw_meas : ∀ j ≤ m, StronglyMeasurable[ℱ j] (w j))
    (hv_meas : ∀ j < m, StronglyMeasurable[ℱ (j + 1)] (v j)) (hw0_L2 : MemLp (w 0) 2 μ)
    (hy_L2 : ∀ j ≤ m, MemLp (y j) 2 μ) (hh_L2 : MemLp h 2 μ)
    (hB : ∀ j < m, IsUniformMiniBatchGiven μ (ℱ (j + 1)) b (B (j + 1)))
    (hw : ∀ k ∈ Finset.range (m + 1), ∀ ω, w (k + 1) ω = scgMomentumStep γ (w k ω) (y k ω))
    (hv0 : ∀ ω, v 0 ω = TauCeti.finiteSumGrad g (w 0 ω)) (hv_step : ∀ j < m, ∀ ω,
      v (j + 1) ω = sarahGradUpdate g (B (j + 1) ω) (w j ω) (w (j + 1) ω) (v j ω))
    (hd0 : ∀ ω, d 0 ω = -h ω)
    (hd_conj : ∀ k ∈ switchingConjSteps m t, ∀ ω, d k ω = -v k ω + β k ω • d (k - t) ω)
    (hβ_fr : ∀ k ∈ switchingConjSteps m t, ∀ ω, |β k ω| ≤ betaFR (v (k - t) ω) (v k ω))
    (hv_fr : ∀ k ∈ switchingConjSteps m t, ∀ ω, ‖v k ω‖ ^ 2 ≤ βHat * ‖v (k - t) ω‖ ^ 2)
    (hwolfe : ∀ k ∈ switchingConjSteps m t, ∀ ω,
      |⟪v k ω, d (k - t) ω⟫_ℝ| ≤ -c₂ * ⟪v (k - t) ω, d (k - t) ω⟫_ℝ)
    (hinit : ∀ ω, -⟪v 0 ω, d 0 ω⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v 0 ω‖ ^ 2)
    (hdev : ∫ ω, |‖d 0 ω‖ ^ 2 - ‖v 0 ω‖ ^ 2| ∂μ ≤ τ * σ ^ 2)
    (hIntP0 : Integrable (fun ω ↦ TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω)) μ)
    (hIntPm : Integrable
      (fun ω ↦ TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w (m + 1) ω)) μ)
    (hwm1_dom : ∀ ω, φ (w (m + 1) ω) ≠ ⊤)
    (hdesc : ∫ ω, TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w (m + 1) ω) ∂μ ≤
      ∫ ω, TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) ∂μ +
        γ * (1 + 2 * η₂ ^ 2) * ∑ k ∈ switchingConjSteps m t,
          ∫ ω, ‖TauCeti.finiteSumGrad g (w k ω) - v k ω‖ ^ 2 ∂μ +
        γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2 *
          ∑ k ∈ switchingConjSteps m t, ∫ ω, ‖d (k - t) ω‖ ^ 2 ∂μ +
        (γ / 2) * (1 + 2 * η₂ ^ 2) * ∑ k ∈ Finset.Icc 1 m \ switchingConjSteps m t,
          ∫ ω, ‖TauCeti.finiteSumGrad g (w k ω) - v k ω‖ ^ 2 ∂μ -
        cG * ∑ k ∈ Finset.range (m + 1), ∫ ω, G k ω ∂μ -
        (γ / 2) * (2 / η₂ - L * γ - 3) *
          ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖y k ω - w k ω‖ ^ 2 ∂μ +
        (γ / 2) * (1 + 2 * η₂ ^ 2) * σ ^ 2) :
    cG * ∑ k ∈ Finset.range (m + 1), ∫ ω, G k ω ∂μ ≤
      ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
        TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ +
      γ * (1 + 2 * η₂ ^ 2) * (α * βHat ^ 2 * (1 - βHat ^ ((m - 1) / t))) /
          ((1 - βHat) ^ 2 * (1 + βHat)) *
        ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ +
      γ * (1 + 2 * η₂ ^ 2) *
        ((βHat ^ 2 * (1 - βHat ^ (2 * ((m - 1) / t))) / (1 - βHat ^ 2)) * τ + 1 / 2) * σ ^ 2 := by
  let q : ℕ := (m - 1) / t
  have hq_ge1 : 1 ≤ q := (Nat.le_div_iff_mul_le ht).2 (by simpa using htm)
  have hq_le_m : q ≤ m := by
    calc q = #(switchingConjSteps m t) := (card_switchingConjSteps m ht).symm
      _ ≤ #(Finset.Icc 1 m) := Finset.card_le_card (switchingConjSteps_subset_Icc m t)
      _ = m := by rw [Nat.card_Icc]; omega
  have hw_L2 := memLp_iterate_of_momentum hw0_L2 (fun j hj ↦ hy_L2 j hj.le)
    (fun j hj ↦ hw j (Finset.mem_range.2 (by omega)))
  have hv_L2 := memLp_sarah_iterate hSmooth hw_L2 hB hv0 hv_step
  have hv0_int := (hv_L2 0 (Nat.zero_le m)).integrable_norm_pow (by norm_num)
  have hd0_L2 : MemLp (d 0) 2 μ := by rw [show d 0 = -h by ext ω; simp [hd0 ω]]; exact hh_L2.neg
  have hdiff_int := ((hd0_L2.integrable_norm_pow (by norm_num)).sub hv0_int).abs
  let A : ℝ := ((n - b : ℝ) * L ^ 2 * γ ^ 2) / ((b : ℝ) * (n - 1 : ℝ))
  have hA_nonneg : 0 ≤ A := by
    have : 0 < (b : ℝ) * (n - 1 : ℝ) :=
      mul_pos (Nat.cast_pos.2 hb1) (sub_pos.2 (by exact_mod_cast (by omega : 1 < n)))
    have : 0 ≤ (n - b : ℝ) := sub_nonneg.2 (by exact_mod_cast hbn); dsimp only [A]; positivity
  let Ysum : ℝ := ∑ j ∈ Finset.range (m + 1), ∫ ω, ‖y j ω - w j ω‖ ^ 2 ∂μ
  have hY_nonneg : 0 ≤ Ysum := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hsarah_k : ∀ k ∈ Finset.Icc 1 m,
      ∫ ω, ‖TauCeti.finiteSumGrad g (w k ω) - v k ω‖ ^ 2 ∂μ ≤ A * Ysum := fun k hk ↦
    (integral_norm_grad_sub_sarah_sq_le hb1 hbn hn2 (Finset.mem_Icc.1 hk).2 hSmooth hw_meas
      hv_meas hw0_L2 (fun j hj ↦ hy_L2 j hj.le) hB hv0 hv_step
      (fun j hj ↦ hw j (Finset.mem_range.2 (by omega)))).trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ m))
          fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hA_nonneg)
  have hsarah_conj : ∑ k ∈ switchingConjSteps m t,
      ∫ ω, ‖TauCeti.finiteSumGrad g (w k ω) - v k ω‖ ^ 2 ∂μ ≤ (q : ℝ) * (A * Ysum) := by
    have hle := Finset.sum_le_sum fun k hk ↦ hsarah_k k (switchingConjSteps_subset_Icc m t hk)
    rwa [Finset.sum_const, nsmul_eq_mul, card_switchingConjSteps m ht] at hle
  have hsarah_nonconj : ∑ k ∈ Finset.Icc 1 m \ switchingConjSteps m t,
      ∫ ω, ‖TauCeti.finiteSumGrad g (w k ω) - v k ω‖ ^ 2 ∂μ ≤
      ((m : ℝ) - (q : ℝ)) * (A * Ysum) := by
    have hle : ∑ k ∈ Finset.Icc 1 m \ switchingConjSteps m t,
          ∫ ω, ‖TauCeti.finiteSumGrad g (w k ω) - v k ω‖ ^ 2 ∂μ ≤
        ∑ _k ∈ Finset.Icc 1 m \ switchingConjSteps m t, (A * Ysum) :=
      Finset.sum_le_sum fun k hk ↦ hsarah_k k (Finset.sdiff_subset hk)
    rwa [Finset.sum_const, nsmul_eq_mul, card_sdiff_switchingConjSteps ht,
      Nat.cast_sub hq_le_m] at hle
  have hparam_cancel : γ * (1 + 2 * η₂ ^ 2) * ((q : ℝ) * (A * Ysum)) +
      (γ / 2) * (1 + 2 * η₂ ^ 2) * (((m : ℝ) - (q : ℝ)) * (A * Ysum)) -
      (γ / 2) * (2 / η₂ - L * γ - 3) * Ysum ≤ 0 := by
    have hThm := hThm3; rw [thm3ParamCond_iff] at hThm
    have hmqR : (m : ℝ) + (q : ℝ) ≤ 2 * ((m : ℝ) + (q : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (m : ℝ) + (q : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + q)
      linarith
    have hcombine : (1 + 2 * η₂ ^ 2) * ((m : ℝ) + (q : ℝ)) * A ≤ 2 / η₂ - L * γ - 3 :=
      calc (1 + 2 * η₂ ^ 2) * ((m : ℝ) + (q : ℝ)) * A
          = ((1 + 2 * η₂ ^ 2) * A) * ((m : ℝ) + (q : ℝ)) := by ring
        _ ≤ ((1 + 2 * η₂ ^ 2) * A) * (2 * ((m : ℝ) + (q : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left hmqR (mul_nonneg (by positivity) hA_nonneg)
        _ = (2 + 4 * η₂ ^ 2) * (((n : ℝ) - b) / ((b : ℝ) * ((n : ℝ) - 1))) * L ^ 2 * γ ^ 2 *
              ((m : ℝ) + (q : ℝ) - 1) := by dsimp only [A]; ring
        _ ≤ 2 / η₂ - L * γ - 3 := by linarith
    rw [show γ * (1 + 2 * η₂ ^ 2) * ((q : ℝ) * (A * Ysum)) +
          (γ / 2) * (1 + 2 * η₂ ^ 2) * (((m : ℝ) - (q : ℝ)) * (A * Ysum)) -
          (γ / 2) * (2 / η₂ - L * γ - 3) * Ysum =
        (γ / 2) * Ysum * ((1 + 2 * η₂ ^ 2) * ((m : ℝ) + (q : ℝ)) * A - (2 / η₂ - L * γ - 3)) by
      ring]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (div_nonneg hγ0.le zero_le_two) hY_nonneg)
      (sub_nonpos.2 hcombine)
  have hdir_mul := mul_le_mul_of_nonneg_left (sum_switching_dir_sq_le ht hc₂0 hc₂1 hα hβ0.le hβ1
    hv0_int hdiff_int hinit hdev hd_conj hβ_fr hv_fr hwolfe)
    (mul_nonneg (mul_nonneg hγ0.le (by positivity : 0 ≤ 1 + 2 * η₂ ^ 2)) (sq_nonneg βHat))
  have hsarah1 := mul_le_mul_of_nonneg_left hsarah_conj
    (mul_nonneg hγ0.le (by positivity : 0 ≤ 1 + 2 * η₂ ^ 2))
  have hsarah2 := mul_le_mul_of_nonneg_left hsarah_nonconj
    (mul_nonneg (div_nonneg hγ0.le zero_le_two) (by positivity : 0 ≤ 1 + 2 * η₂ ^ 2))
  have hv0_eq : ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ = ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ := by
    simp_rw [hv0]
  have hmin : wStar ∈ {x | φ x ≠ ⊤} ∧
      IsMinOn (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ) {x | φ x ≠ ⊤} wStar :=
    ⟨hwStar_dom, fun x hx ↦ hwStar x hx⟩
  have hwStar_int : ∫ ω, TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar ∂μ ≤
      ∫ ω, TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w (m + 1) ω) ∂μ :=
    integral_mono (integrable_const _) hIntPm (fun ω ↦ hmin.2 (hwm1_dom ω))
  have hgap_eq := (integral_sub hIntP0 (integrable_const (TauCeti.compositeObj
    (TauCeti.finiteSumObj f) φ wStar))).symm
  rw [hv0_eq] at hdir_mul
  have halg : γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2 * ((α * (1 - βHat ^ q)) / ((1 - βHat) ^ 2 *
        (1 + βHat)) * ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ +
        (1 - βHat ^ (2 * q)) / (1 - βHat ^ 2) * τ * σ ^ 2) + (γ / 2) * (1 + 2 * η₂ ^ 2) * σ ^ 2 =
      γ * (1 + 2 * η₂ ^ 2) * (α * βHat ^ 2 * (1 - βHat ^ q)) / ((1 - βHat) ^ 2 * (1 + βHat)) *
          ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ +
        γ * (1 + 2 * η₂ ^ 2) * ((βHat ^ 2 * (1 - βHat ^ (2 * q)) / (1 - βHat ^ 2)) * τ + 1 / 2) *
          σ ^ 2 := by ring
  linarith

private lemma switching_epoch_algebra_sharp {Ω H : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ℱ : Filtration ℕ m₀} {n b m t : ℕ} {L γ η₁ η₂ c₂ α βHat τ σ : ℝ} {f : Fin n → H → ℝ}
    {g : Fin n → H → H} {φ : H → EReal} {wStar : H} {w y d v : ℕ → Ω → H}
    {B : ℕ → Ω → Finset (Fin n)} {h : Ω → H} {β : ℕ → Ω → ℝ} (G : ℕ → Ω → ℝ)
    (hb1 : 1 ≤ b) (hbn : b ≤ n) (hn2 : 2 ≤ n) (ht : 0 < t) (htm : t ≤ m - 1)
    (hSmooth : HasAvgSmoothGrad L f g) (hwStar : ∀ x, φ x ≠ ⊤ →
      TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar ≤
        TauCeti.compositeObj (TauCeti.finiteSumObj f) φ x)
    (hwStar_dom : φ wStar ≠ ⊤)
    (hγ0 : 0 < γ) (hη₁ : 0 < η₁) (hThm3 : Thm3ParamCond n b m ((m - 1) / t) L γ η₂)
    (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1) (hα : phiAux c₂ ≤ α) (hβ0 : 0 < βHat) (hβ1 : βHat < 1)
    (hw_meas : ∀ j ≤ m, StronglyMeasurable[ℱ j] (w j))
    (hv_meas : ∀ j < m, StronglyMeasurable[ℱ (j + 1)] (v j)) (hw0_L2 : MemLp (w 0) 2 μ)
    (hy_L2 : ∀ j ≤ m, MemLp (y j) 2 μ) (hh_L2 : MemLp h 2 μ)
    (hB : ∀ j < m, IsUniformMiniBatchGiven μ (ℱ (j + 1)) b (B (j + 1)))
    (hw : ∀ k ∈ Finset.range (m + 1), ∀ ω, w (k + 1) ω = scgMomentumStep γ (w k ω) (y k ω))
    (hv0 : ∀ ω, v 0 ω = TauCeti.finiteSumGrad g (w 0 ω)) (hv_step : ∀ j < m, ∀ ω,
      v (j + 1) ω = sarahGradUpdate g (B (j + 1) ω) (w j ω) (w (j + 1) ω) (v j ω))
    (hd0 : ∀ ω, d 0 ω = -h ω)
    (hd_conj : ∀ k ∈ switchingConjSteps m t, ∀ ω, d k ω = -v k ω + β k ω • d (k - t) ω)
    (hβ_fr : ∀ k ∈ switchingConjSteps m t, ∀ ω, |β k ω| ≤ betaFR (v (k - t) ω) (v k ω))
    (hv_fr : ∀ k ∈ switchingConjSteps m t, ∀ ω, ‖v k ω‖ ^ 2 ≤ βHat * ‖v (k - t) ω‖ ^ 2)
    (hwolfe : ∀ k ∈ switchingConjSteps m t, ∀ ω,
      |⟪v k ω, d (k - t) ω⟫_ℝ| ≤ -c₂ * ⟪v (k - t) ω, d (k - t) ω⟫_ℝ)
    (hinit : ∀ ω, -⟪v 0 ω, d 0 ω⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v 0 ω‖ ^ 2)
    (hdev : ∫ ω, |‖d 0 ω‖ ^ 2 - ‖v 0 ω‖ ^ 2| ∂μ ≤ τ * σ ^ 2)
    (hIntP0 : Integrable (fun ω ↦ TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω)) μ)
    (hIntPm : Integrable
      (fun ω ↦ TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w (m + 1) ω)) μ)
    (hwm1_dom : ∀ ω, φ (w (m + 1) ω) ≠ ⊤)
    (hdesc : ∫ ω, TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w (m + 1) ω) ∂μ ≤
      ∫ ω, TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) ∂μ +
        γ * (1 + 2 * η₂ ^ 2) * ∑ k ∈ switchingConjSteps m t,
          ∫ ω, ‖TauCeti.finiteSumGrad g (w k ω) - v k ω‖ ^ 2 ∂μ +
        γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2 *
          ∑ k ∈ switchingConjSteps m t, ∫ ω, ‖d (k - t) ω‖ ^ 2 ∂μ +
        (γ / 2) * (1 + 2 * η₂ ^ 2) * ∑ k ∈ Finset.Icc 1 m \ switchingConjSteps m t,
          ∫ ω, ‖TauCeti.finiteSumGrad g (w k ω) - v k ω‖ ^ 2 ∂μ -
        (γ * η₁ ^ 2) * ∑ k ∈ Finset.range (m + 1), ∫ ω, G k ω ∂μ -
        (γ / 2) * (2 / η₂ - L * γ - 3) *
          ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖y k ω - w k ω‖ ^ 2 ∂μ +
        (γ / 2) * (1 + 2 * η₂ ^ 2) * σ ^ 2) :
    ((m + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (m + 1), ∫ ω, G k ω ∂μ ≤
      1 / (((m : ℝ) + 1) * γ * η₁ ^ 2) *
        ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ +
      scgXiSt m ((m - 1) / t) α βHat η₁ η₂ * ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ +
      (scgCSt ((m - 1) / t) α βHat τ σ / 2) * scgXiSt m ((m - 1) / t) α βHat η₁ η₂ := by
  have hcore := switching_epoch_core G hb1 hbn hn2 ht htm hSmooth hwStar hwStar_dom hγ0 hThm3
    hc₂0 hc₂1 hα hβ0 hβ1 hw_meas hv_meas hw0_L2 hy_L2 hh_L2 hB hw hv0 hv_step hd0 hd_conj hβ_fr
    hv_fr hwolfe hinit hdev hIntP0 hIntPm hwm1_dom hdesc
  let q : ℕ := (m - 1) / t
  have hq_ge1 : 1 ≤ q := (Nat.le_div_iff_mul_le ht).2 (by simpa using htm)
  have hα0 : 0 < α := (phiAux_pos (by linarith : -1 < c₂) hc₂1).trans_le hα
  have hβq_ne : βHat ^ q ≠ 1 := (pow_lt_one₀ hβ0.le hβ1 (by omega)).ne
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have hC_id := scgXiSt_mul_scgCSt m q hα0.ne' hβ0.ne' hβ1.ne (by linarith) hβq_ne (η₁ := η₁)
    (η₂ := η₂) (τ := τ) (σ := σ)
  have hscaled := mul_le_mul_of_nonneg_left hcore
    (by positivity : 0 ≤ ((m + 1 : ℝ)⁻¹) * (1 / (γ * η₁ ^ 2)))
  have hlhs : ((m + 1 : ℝ)⁻¹) * (1 / (γ * η₁ ^ 2)) *
      ((γ * η₁ ^ 2) * ∑ k ∈ Finset.range (m + 1), ∫ ω, G k ω ∂μ) =
      ((m + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (m + 1), ∫ ω, G k ω ∂μ := by
    field_simp [hγ0.ne', hη₁.ne']
  have hrhs1 : ((m + 1 : ℝ)⁻¹) * (1 / (γ * η₁ ^ 2)) *
      ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
        TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ =
      1 / (((m : ℝ) + 1) * γ * η₁ ^ 2) *
        ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ := by
    simp only [one_div, mul_inv_rev]; ring
  have hrhs2_eq : ((m + 1 : ℝ)⁻¹) * (1 / (γ * η₁ ^ 2)) *
      (γ * (1 + 2 * η₂ ^ 2) * (α * βHat ^ 2 * (1 - βHat ^ q)) / ((1 - βHat) ^ 2 * (1 + βHat)) *
        ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ) =
      (1 / 2) * (scgXiSt m q α βHat η₁ η₂ * ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ) := by
    rw [scgXiSt_def]; field_simp [hγ0.ne', hη₁.ne', sub_ne_zero.2 hβ1.ne',
      (by linarith : 1 + βHat ≠ 0), hm1_ne]; ring
  have hrhs2_le : (1 / 2) * (scgXiSt m q α βHat η₁ η₂ *
        ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ) ≤
      scgXiSt m q α βHat η₁ η₂ * ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ := by
    have hnonneg : 0 ≤ scgXiSt m q α βHat η₁ η₂ *
        ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ :=
      mul_nonneg (scgXiSt_nonneg m q hα0.le hβ0.le hβ1.le η₁ η₂)
        (integral_nonneg fun _ ↦ sq_nonneg _)
    linarith
  have hrhs3 : ((m + 1 : ℝ)⁻¹) * (1 / (γ * η₁ ^ 2)) *
      (γ * (1 + 2 * η₂ ^ 2) *
        ((βHat ^ 2 * (1 - βHat ^ (2 * q)) / (1 - βHat ^ 2)) * τ + 1 / 2) * σ ^ 2) =
      (scgCSt q α βHat τ σ / 2) * scgXiSt m q α βHat η₁ η₂ := by
    calc ((m + 1 : ℝ)⁻¹) * (1 / (γ * η₁ ^ 2)) *
          (γ * (1 + 2 * η₂ ^ 2) *
            ((βHat ^ 2 * (1 - βHat ^ (2 * q)) / (1 - βHat ^ 2)) * τ + 1 / 2) * σ ^ 2)
        = (1 / 2) * (scgXiSt m q α βHat η₁ η₂ * scgCSt q α βHat τ σ) := by
          rw [hC_id]; field_simp [hγ0.ne', hη₁.ne', hm1_ne]; ring
      _ = (scgCSt q α βHat τ σ / 2) * scgXiSt m q α βHat η₁ η₂ := by ring
  dsimp only [q] at hrhs2_eq hrhs2_le hrhs3
  rw [hlhs, mul_add, mul_add, hrhs1, hrhs2_eq, hrhs3] at hscaled
  linarith

private lemma half_scgCSt_le_self {q : ℕ} {α βHat τ σ : ℝ}
    (hα : 0 < α) (hβ0 : 0 ≤ βHat) (hβ1 : βHat ≤ 1) (hτσ : 0 ≤ τ * σ ^ 2) :
    scgCSt q α βHat τ σ / 2 ≤ scgCSt q α βHat τ σ := by
  by_cases hσ0 : σ = 0
  · simp [scgCSt_def, hσ0]
  · have hτ : 0 ≤ τ := nonneg_of_mul_nonneg_left hτσ (sq_pos_of_ne_zero hσ0)
    linarith [scgCSt_nonneg q hα.le hβ0 hβ1 hτ σ]

private lemma sharp_to_literal_thm3 {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n m t : ℕ}
    {γ η₁ η₂ c₂ α βHat τ σ LHS : ℝ} {f : Fin n → H → ℝ} {g : Fin n → H → H}
    {φ : H → EReal} {wStar : H} {w d v : ℕ → Ω → H} (ht : 0 < t) (htm : t ≤ m - 1)
    (hwStar : ∀ x, φ x ≠ ⊤ → TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar ≤
      TauCeti.compositeObj (TauCeti.finiteSumObj f) φ x)
    (hγ0 : 0 < γ) (hη₁ : 0 < η₁) (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1) (hα : phiAux c₂ ≤ α)
    (hβ0 : 0 < βHat) (hβ1 : βHat < 1) (hw0 : ∀ ω, φ (w 0 ω) ≠ ⊤)
    (hdev : ∫ ω, |‖d 0 ω‖ ^ 2 - ‖v 0 ω‖ ^ 2| ∂μ ≤ τ * σ ^ 2)
    (hsharp : LHS ≤
      1 / (((m : ℝ) + 1) * γ * η₁ ^ 2) *
        ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ +
      scgXiSt m ((m - 1) / t) α βHat η₁ η₂ * ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ +
      (scgCSt ((m - 1) / t) α βHat τ σ / 2) * scgXiSt m ((m - 1) / t) α βHat η₁ η₂) :
    LHS ≤
      (scgXiSt m ((m - 1) / t) α βHat η₁ η₂ * (1 - βHat) ^ 2) /
          (γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2 * (1 - βHat ^ ((m - 1) / t)) ^ 2) *
        ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ +
      scgXiSt m ((m - 1) / t) α βHat η₁ η₂ * ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ +
      scgCSt ((m - 1) / t) α βHat τ σ * scgXiSt m ((m - 1) / t) α βHat η₁ η₂ := by
  let q : ℕ := (m - 1) / t
  have hq_ge1 : 1 ≤ q := (Nat.le_div_iff_mul_le ht).2 (by simpa using htm)
  have h1α : 1 ≤ α := by
    have h1 : 1 ≤ phiAux c₂ := by rw [phiAux_def, one_le_div (sub_pos.2 hc₂1)]; linarith
    exact h1.trans hα
  have hα0 : 0 < α := zero_lt_one.trans_le h1α
  have h1β : 0 < 1 - βHat := sub_pos.2 hβ1
  have h1pβ : 0 < 1 + βHat := by linarith
  have hβq_ne : βHat ^ q ≠ 1 := (pow_lt_one₀ hβ0.le hβ1 (by omega)).ne
  have h1mβq : 0 < 1 - βHat ^ q := sub_pos.2 (pow_lt_one₀ hβ0.le hβ1 (by omega))
  have hgap_id := scgXiSt_mul_gap_coeff m q (η₂ := η₂) hα0.ne' hβ0.ne' hβ1.ne (by linarith)
    hβq_ne hη₁.ne' hγ0.ne'
  have hcoeff_eq : (scgXiSt m q α βHat η₁ η₂ * (1 - βHat) ^ 2) /
      (γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2 * (1 - βHat ^ q) ^ 2) =
      (2 * α / ((1 + βHat) * (1 - βHat ^ q))) * (1 / (((m : ℝ) + 1) * γ * η₁ ^ 2)) := by
    have hrew : (scgXiSt m q α βHat η₁ η₂ * (1 - βHat) ^ 2) /
        (γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2 * (1 - βHat ^ q) ^ 2) =
        (α / ((1 + βHat) * (1 - βHat ^ q))) *
          (scgXiSt m q α βHat η₁ η₂ * ((1 - βHat) ^ 2 * (1 + βHat) /
            (γ * α * (1 + 2 * η₂ ^ 2) * βHat ^ 2 * (1 - βHat ^ q)))) := by
      field_simp [hα0.ne', hβ0.ne', h1pβ.ne', h1mβq.ne', hγ0.ne',
        (by positivity : 1 + 2 * η₂ ^ 2 ≠ 0)]
    rw [hrew, hgap_id]; ring
  have hratio_ge1 : 1 ≤ 2 * α / ((1 + βHat) * (1 - βHat ^ q)) := by
    rw [one_le_div (mul_pos h1pβ h1mβq)]
    have h1 : (1 + βHat) * (1 - βHat ^ q) ≤ 2 * 1 :=
      mul_le_mul (by linarith) (sub_le_self 1 (pow_nonneg hβ0.le q)) h1mβq.le zero_le_two
    linarith
  have hcoeff_le : 1 / (((m : ℝ) + 1) * γ * η₁ ^ 2) ≤
      (scgXiSt m q α βHat η₁ η₂ * (1 - βHat) ^ 2) /
        (γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2 * (1 - βHat ^ q) ^ 2) := by
    rw [hcoeff_eq]
    simpa using mul_le_mul_of_nonneg_right hratio_ge1
      (by positivity : 0 ≤ 1 / (((m : ℝ) + 1) * γ * η₁ ^ 2))
  have hgap_nonneg : 0 ≤ ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
      TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ :=
    integral_nonneg fun ω ↦ sub_nonneg.2 (hwStar (w 0 ω) (hw0 ω))
  have hterm1 := mul_le_mul_of_nonneg_right hcoeff_le hgap_nonneg
  have hτσ : 0 ≤ τ * σ ^ 2 := (integral_nonneg fun _ ↦ abs_nonneg _).trans hdev
  have hterm3 := mul_le_mul_of_nonneg_right
    (half_scgCSt_le_self (q := q) hα0 hβ0.le hβ1.le hτσ)
    (scgXiSt_nonneg m q hα0.le hβ0.le hβ1.le η₁ η₂)
  dsimp only [q] at hterm1 hterm3
  linarith

private lemma switching_restarted_init {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ} {c₂ : ℝ} {g : Fin n → H → H}
    {w d v : ℕ → Ω → H} (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1)
    (hv0 : ∀ ω, v 0 ω = TauCeti.finiteSumGrad g (w 0 ω))
    (hd0 : ∀ ω, d 0 ω = -TauCeti.finiteSumGrad g (w 0 ω)) :
    (∀ ω, -⟪v 0 ω, d 0 ω⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v 0 ω‖ ^ 2) ∧
      (∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω) - TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ ≤
        (0 : ℝ) ^ 2) ∧
      (∫ ω, |‖d 0 ω‖ ^ 2 - ‖v 0 ω‖ ^ 2| ∂μ ≤ (0 : ℝ) * (0 : ℝ) ^ 2) := by
  have h1c : 0 < 1 - c₂ := sub_pos.2 hc₂1
  refine ⟨fun ω ↦ ?_, by simp, by simp [hd0, hv0]⟩
  rw [hd0 ω, ← hv0 ω, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
  simpa using mul_le_mul_of_nonneg_right ((one_le_div h1c).2 (by linarith : 1 - c₂ ≤ 1))
    (sq_nonneg _)

end InnerSwitchingHelpers

/-! ### Inner-loop convergence (sharpened and literal `SCG.tex` line 800) -/

section SwitchingInnerConvergence

section SwitchingInnerMain

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ℱ : Filtration ℕ m₀} {n b m t : ℕ} {L γ η₁ c₂ α βHat : ℝ}
  {f : Fin n → H → ℝ} {g : Fin n → H → H} {φ : H → EReal} {wStar : H}
  {w y d v : ℕ → Ω → H} {η : ℕ → Ω → ℝ≥0} {β : ℕ → Ω → ℝ} {B : ℕ → Ω → Finset (Fin n)}
  (hb1 : 1 ≤ b) (hbn : b ≤ n) (hn2 : 2 ≤ n) (ht : 0 < t) (htm : t ≤ m - 1)
  (hSmooth : HasAvgSmoothGrad L f g) (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
  (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
  (hwStar : ∀ x, φ x ≠ ⊤ → TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar ≤
    TauCeti.compositeObj (TauCeti.finiteSumObj f) φ x)
  (hwStar_dom : φ wStar ≠ ⊤)
  (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hη₁ : 0 < η₁)
  (hη_lo : ∀ k ∈ Finset.range (m + 1), ∀ ω, η₁ ≤ (η k ω : ℝ))
  (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1) (hα : phiAux c₂ ≤ α) (hβ0 : 0 < βHat) (hβ1 : βHat < 1)
  (hw0 : ∀ ω, φ (w 0 ω) ≠ ⊤)
  (hy : ∀ k ∈ Finset.range (m + 1), ∀ ω, y k ω = scgProxStep φ (η k ω) (w k ω) (d k ω))
  (hw : ∀ k ∈ Finset.range (m + 1), ∀ ω, w (k + 1) ω = scgMomentumStep γ (w k ω) (y k ω))
  (hv0 : ∀ ω, v 0 ω = TauCeti.finiteSumGrad g (w 0 ω))
  (hv_step : ∀ j < m, ∀ ω,
    v (j + 1) ω = sarahGradUpdate g (B (j + 1) ω) (w j ω) (w (j + 1) ω) (v j ω))
  (hd_conj : ∀ k ∈ switchingConjSteps m t, ∀ ω, d k ω = -v k ω + β k ω • d (k - t) ω)
  (hd_nonconj : ∀ k ∈ Finset.Icc 1 m \ switchingConjSteps m t, ∀ ω, d k ω = -v k ω)
  (hβ_fr : ∀ k ∈ switchingConjSteps m t, ∀ ω, |β k ω| ≤ betaFR (v (k - t) ω) (v k ω))
  (hv_fr : ∀ k ∈ switchingConjSteps m t, ∀ ω, ‖v k ω‖ ^ 2 ≤ βHat * ‖v (k - t) ω‖ ^ 2)
  (hwolfe : ∀ k ∈ switchingConjSteps m t, ∀ ω,
    |⟪v k ω, d (k - t) ω⟫_ℝ| ≤ -c₂ * ⟪v (k - t) ω, d (k - t) ω⟫_ℝ)
  (hB : ∀ j < m, IsUniformMiniBatchGiven μ (ℱ (j + 1)) b (B (j + 1)))
  (hw_meas : ∀ j ≤ m, StronglyMeasurable[ℱ j] (w j))
  (hv_meas : ∀ j < m, StronglyMeasurable[ℱ (j + 1)] (v j))
  (hw0_L2 : MemLp (w 0) 2 μ) (hy_L2 : ∀ j ≤ m, MemLp (y j) 2 μ)
  (hIntP0 : Integrable (fun ω ↦ TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω)) μ)
  (hIntPm : Integrable
    (fun ω ↦ TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w (m + 1) ω)) μ)
  (hIntD : ∀ k ∈ switchingConjSteps m t, Integrable (fun ω ↦ ‖d (k - t) ω‖ ^ 2) μ)

include hb1 hbn hn2 ht htm hSmooth hφ hlsc hconv hwStar hwStar_dom hγ0 hγ1 hη₁ hη_lo hc₂0 hc₂1
  hα hβ0 hβ1 hw0 hy hw hv0 hv_step hd_conj hd_nonconj hβ_fr hv_fr hwolfe hB hw_meas hv_meas
  hw0_L2 hy_L2 hIntP0 hIntPm hIntD

/-- Sharpened inner-loop convergence bound for `Acc-Prox-CG-SARAH-ST` with general epoch
initialization `d 0 = -h` and random step sizes `η k ω ∈ [η₁, η₂]` (using `η₂ ≤ 1` implied by
`Thm3ParamCond`). -/
theorem theorem3_alg4_sharp {η₂ τ σ : ℝ} {h : Ω → H}
    (hη_hi : ∀ k ∈ Finset.range (m + 1), ∀ ω, (η k ω : ℝ) ≤ η₂)
    (hThm3 : Thm3ParamCond n b m ((m - 1) / t) L γ η₂) (hd0 : ∀ ω, d 0 ω = -h ω)
    (hinit : ∀ ω, -⟪v 0 ω, d 0 ω⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v 0 ω‖ ^ 2)
    (hσ : ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω) - h ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hdev : ∫ ω, |‖d 0 ω‖ ^ 2 - ‖v 0 ω‖ ^ 2| ∂μ ≤ τ * σ ^ 2) (hh_L2 : MemLp h 2 μ)
    (hIntG : ∀ k ∈ Finset.range (m + 1), Integrable
      (fun ω ↦ ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (η k ω) (w k ω)‖ ^ 2) μ) :
    ((m + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (m + 1),
        ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (η k ω) (w k ω)‖ ^ 2 ∂μ ≤
      1 / (((m : ℝ) + 1) * γ * η₁ ^ 2) *
        ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ +
      scgXiSt m ((m - 1) / t) α βHat η₁ η₂ * ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ +
      (scgCSt ((m - 1) / t) α βHat τ σ / 2) * scgXiSt m ((m - 1) / t) α βHat η₁ η₂ := by
  have hη₂_le : η₂ ≤ 1 := eta2_le_one_of_thm3 hb1 hbn hn2 ht htm hSmooth.pos hγ0 hThm3
  obtain ⟨hIntY, hIntV, hIntH, hβ, hwm1_dom⟩ := switching_prep_integrability hSmooth hφ hlsc hconv
    hγ0 hγ1 hη₁ hη_lo hw0 hy hw hv0 hv_step hB hw0_L2 hy_L2 hh_L2 hβ0 hβ_fr hv_fr
  have hdesc := integral_compositeObj_finiteSumObj_inner_loop_switching_le_sharp (t := t)
    (conjSteps := switchingConjSteps m t) (h := h) hSmooth hφ hlsc hconv ⟨hγ0.le, hγ1⟩ hη₁ hw0
    hη_lo hη_hi hy hw hIntP0 hIntPm hIntG hIntY hη₂_le (switchingConjSteps_subset_Icc m t) hd0
    hd_conj hβ hd_nonconj hσ hIntV hIntD hIntH
  exact switching_epoch_algebra_sharp
    (fun k ω ↦ ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (η k ω) (w k ω)‖ ^ 2)
    hb1 hbn hn2 ht htm hSmooth hwStar hwStar_dom hγ0 hη₁ hThm3 hc₂0 hc₂1 hα hβ0 hβ1 hw_meas
    hv_meas hw0_L2 hy_L2 hh_L2 hB hw hv0 hv_step hd0 hd_conj hβ_fr hv_fr hwolfe hinit hdev hIntP0
    hIntPm hwm1_dom hdesc

/-- Literal `SCG.tex` line 800 inner-loop convergence bound for `Acc-Prox-CG-SARAH-ST` with
general epoch initialization `d 0 = -h` and random step sizes `η k ω ∈ [η₁, η₂]`. -/
theorem theorem3_alg4 {η₂ τ σ : ℝ} {h : Ω → H}
    (hη_hi : ∀ k ∈ Finset.range (m + 1), ∀ ω, (η k ω : ℝ) ≤ η₂)
    (hThm3 : Thm3ParamCond n b m ((m - 1) / t) L γ η₂) (hd0 : ∀ ω, d 0 ω = -h ω)
    (hinit : ∀ ω, -⟪v 0 ω, d 0 ω⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v 0 ω‖ ^ 2)
    (hσ : ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω) - h ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hdev : ∫ ω, |‖d 0 ω‖ ^ 2 - ‖v 0 ω‖ ^ 2| ∂μ ≤ τ * σ ^ 2) (hh_L2 : MemLp h 2 μ)
    (hIntG : ∀ k ∈ Finset.range (m + 1), Integrable
      (fun ω ↦ ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (η k ω) (w k ω)‖ ^ 2) μ) :
    ((m + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (m + 1),
        ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (η k ω) (w k ω)‖ ^ 2 ∂μ ≤
      (scgXiSt m ((m - 1) / t) α βHat η₁ η₂ * (1 - βHat) ^ 2) /
          (γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2 * (1 - βHat ^ ((m - 1) / t)) ^ 2) *
        ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ +
      scgXiSt m ((m - 1) / t) α βHat η₁ η₂ * ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ +
      scgCSt ((m - 1) / t) α βHat τ σ * scgXiSt m ((m - 1) / t) α βHat η₁ η₂ :=
  sharp_to_literal_thm3 ht htm hwStar hγ0 hη₁ hc₂0 hc₂1 hα hβ0 hβ1 hw0 hdev
    (theorem3_alg4_sharp hb1 hbn hn2 ht htm hSmooth hφ hlsc hconv hwStar hwStar_dom hγ0 hγ1 hη₁
      hη_lo hc₂0 hc₂1 hα hβ0 hβ1 hw0 hy hw hv0 hv_step hd_conj hd_nonconj hβ_fr hv_fr hwolfe hB
      hw_meas hv_meas hw0_L2 hy_L2 hIntP0 hIntPm hIntD hη_hi hThm3 hd0 hinit hσ hdev hh_L2 hIntG)

/-- Sharpened fixed-threshold (`η₂`) gradient-mapping inner-loop convergence bound for
`Acc-Prox-CG-SARAH-ST` using gradient-mapping antitonicity in the step size and `η₂ ≤ 1`. -/
theorem theorem3_alg4_gradMapping_upper_sharp {η₂ : ℝ≥0} {τ σ : ℝ} {h : Ω → H}
    (hη_hi : ∀ k ∈ Finset.range (m + 1), ∀ ω, η k ω ≤ η₂)
    (hThm3 : Thm3ParamCond n b m ((m - 1) / t) L γ (η₂ : ℝ)) (hd0 : ∀ ω, d 0 ω = -h ω)
    (hinit : ∀ ω, -⟪v 0 ω, d 0 ω⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v 0 ω‖ ^ 2)
    (hσ : ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω) - h ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hdev : ∫ ω, |‖d 0 ω‖ ^ 2 - ‖v 0 ω‖ ^ 2| ∂μ ≤ τ * σ ^ 2) (hh_L2 : MemLp h 2 μ)
    (hIntG : ∀ k ∈ Finset.range (m + 1), Integrable
      (fun ω ↦ ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (w k ω)‖ ^ 2) μ) :
    ((m + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (m + 1),
        ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (w k ω)‖ ^ 2 ∂μ ≤
      1 / (((m : ℝ) + 1) * γ * η₁ ^ 2) *
        ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ +
      scgXiSt m ((m - 1) / t) α βHat η₁ (η₂ : ℝ) *
        ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ +
      (scgCSt ((m - 1) / t) α βHat τ σ / 2) * scgXiSt m ((m - 1) / t) α βHat η₁ (η₂ : ℝ) := by
  have hη₂_le : (η₂ : ℝ) ≤ 1 := eta2_le_one_of_thm3 hb1 hbn hn2 ht htm hSmooth.pos hγ0 hThm3
  obtain ⟨hIntY, hIntV, hIntH, hβ, hwm1_dom⟩ := switching_prep_integrability hSmooth hφ hlsc hconv
    hγ0 hγ1 hη₁ hη_lo hw0 hy hw hv0 hv_step hB hw0_L2 hy_L2 hh_L2 hβ0 hβ_fr hv_fr
  have hdesc := integral_compositeObj_inner_loop_switching_le_gradMapping_upper_sharp (t := t)
    (conjSteps := switchingConjSteps m t) (h := h)
    (hasLipschitzGrad_finiteSumObj_of_avgSmooth hSmooth) hφ hlsc hconv ⟨hγ0.le, hγ1⟩ hη₁ hw0 hη_lo
    hy hw hIntP0 hIntPm hIntY (switchingConjSteps_subset_Icc m t) hη_hi hη₂_le hd0 hd_conj hβ
    hd_nonconj hσ hIntG hIntV hIntD hIntH
  exact switching_epoch_algebra_sharp
    (fun k ω ↦ ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (w k ω)‖ ^ 2)
    hb1 hbn hn2 ht htm hSmooth hwStar hwStar_dom hγ0 hη₁ hThm3 hc₂0 hc₂1 hα hβ0 hβ1 hw_meas
    hv_meas hw0_L2 hy_L2 hh_L2 hB hw hv0 hv_step hd0 hd_conj hβ_fr hv_fr hwolfe hinit hdev hIntP0
    hIntPm hwm1_dom hdesc

/-- Literal `SCG.tex` line 800 fixed-threshold (`η₂`) gradient-mapping inner-loop convergence
bound for `Acc-Prox-CG-SARAH-ST` using gradient-mapping antitonicity in the step size. -/
theorem theorem3_alg4_gradMapping_upper {η₂ : ℝ≥0} {τ σ : ℝ} {h : Ω → H}
    (hη_hi : ∀ k ∈ Finset.range (m + 1), ∀ ω, η k ω ≤ η₂)
    (hThm3 : Thm3ParamCond n b m ((m - 1) / t) L γ (η₂ : ℝ)) (hd0 : ∀ ω, d 0 ω = -h ω)
    (hinit : ∀ ω, -⟪v 0 ω, d 0 ω⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v 0 ω‖ ^ 2)
    (hσ : ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω) - h ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hdev : ∫ ω, |‖d 0 ω‖ ^ 2 - ‖v 0 ω‖ ^ 2| ∂μ ≤ τ * σ ^ 2) (hh_L2 : MemLp h 2 μ)
    (hIntG : ∀ k ∈ Finset.range (m + 1), Integrable
      (fun ω ↦ ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (w k ω)‖ ^ 2) μ) :
    ((m + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (m + 1),
        ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (w k ω)‖ ^ 2 ∂μ ≤
      (scgXiSt m ((m - 1) / t) α βHat η₁ (η₂ : ℝ) * (1 - βHat) ^ 2) /
          (γ * (1 + 2 * (η₂ : ℝ) ^ 2) * βHat ^ 2 * (1 - βHat ^ ((m - 1) / t)) ^ 2) *
        ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ +
      scgXiSt m ((m - 1) / t) α βHat η₁ (η₂ : ℝ) *
        ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ +
      scgCSt ((m - 1) / t) α βHat τ σ * scgXiSt m ((m - 1) / t) α βHat η₁ (η₂ : ℝ) :=
  sharp_to_literal_thm3 ht htm hwStar hγ0 hη₁ hc₂0 hc₂1 hα hβ0 hβ1 hw0 hdev
    (theorem3_alg4_gradMapping_upper_sharp hb1 hbn hn2 ht htm hSmooth hφ hlsc hconv hwStar
      hwStar_dom hγ0 hγ1 hη₁ hη_lo hc₂0 hc₂1 hα hβ0 hβ1 hw0 hy hw hv0 hv_step hd_conj hd_nonconj
      hβ_fr hv_fr hwolfe hB hw_meas hv_meas hw0_L2 hy_L2 hIntP0 hIntPm hIntD hη_hi hThm3 hd0 hinit
      hσ hdev hh_L2 hIntG)

/-- Restarted (`d 0 = -∇f (w 0)`) sharpened inner-loop convergence bound for the switching scheme,
where the noise-radius residual vanishes identically. -/
theorem theorem3_alg4_restarted_sharp {η₂ : ℝ}
    (hη_hi : ∀ k ∈ Finset.range (m + 1), ∀ ω, (η k ω : ℝ) ≤ η₂)
    (hThm3 : Thm3ParamCond n b m ((m - 1) / t) L γ η₂)
    (hd0 : ∀ ω, d 0 ω = -TauCeti.finiteSumGrad g (w 0 ω))
    (hIntG : ∀ k ∈ Finset.range (m + 1), Integrable
      (fun ω ↦ ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (η k ω) (w k ω)‖ ^ 2) μ) :
    ((m + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (m + 1),
        ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (η k ω) (w k ω)‖ ^ 2 ∂μ ≤
      1 / (((m : ℝ) + 1) * γ * η₁ ^ 2) *
        ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ +
      scgXiSt m ((m - 1) / t) α βHat η₁ η₂ *
        ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ := by
  obtain ⟨hinit, hσ, hdev⟩ := switching_restarted_init (μ := μ) hc₂0 hc₂1 hv0 hd0
  have hmain := theorem3_alg4_sharp (τ := 0) (σ := 0) hb1 hbn hn2 ht htm hSmooth hφ hlsc hconv
    hwStar hwStar_dom hγ0 hγ1 hη₁ hη_lo hc₂0 hc₂1 hα hβ0 hβ1 hw0 hy hw hv0 hv_step hd_conj
    hd_nonconj hβ_fr hv_fr hwolfe hB hw_meas hv_meas hw0_L2 hy_L2 hIntP0 hIntPm hIntD hη_hi hThm3
    hd0 hinit hσ hdev (memLp_finiteSumGrad_of_avgSmooth hSmooth hw0_L2) hIntG
  simpa [scgCSt_def] using hmain

/-- Restarted (`d 0 = -∇f (w 0)`) literal `SCG.tex` line 800 inner-loop convergence bound for the
switching scheme, where the noise-radius residual `scgCSt` vanishes identically. -/
theorem theorem3_alg4_restarted {η₂ : ℝ}
    (hη_hi : ∀ k ∈ Finset.range (m + 1), ∀ ω, (η k ω : ℝ) ≤ η₂)
    (hThm3 : Thm3ParamCond n b m ((m - 1) / t) L γ η₂)
    (hd0 : ∀ ω, d 0 ω = -TauCeti.finiteSumGrad g (w 0 ω))
    (hIntG : ∀ k ∈ Finset.range (m + 1), Integrable
      (fun ω ↦ ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (η k ω) (w k ω)‖ ^ 2) μ) :
    ((m + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (m + 1),
        ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ (η k ω) (w k ω)‖ ^ 2 ∂μ ≤
      (scgXiSt m ((m - 1) / t) α βHat η₁ η₂ * (1 - βHat) ^ 2) /
          (γ * (1 + 2 * η₂ ^ 2) * βHat ^ 2 * (1 - βHat ^ ((m - 1) / t)) ^ 2) *
        ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w 0 ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ +
      scgXiSt m ((m - 1) / t) α βHat η₁ η₂ *
        ∫ ω, ‖TauCeti.finiteSumGrad g (w 0 ω)‖ ^ 2 ∂μ := by
  obtain ⟨hinit, hσ, hdev⟩ := switching_restarted_init (μ := μ) hc₂0 hc₂1 hv0 hd0
  have hmain := theorem3_alg4 (τ := 0) (σ := 0) hb1 hbn hn2 ht htm hSmooth hφ hlsc hconv hwStar
    hwStar_dom hγ0 hγ1 hη₁ hη_lo hc₂0 hc₂1 hα hβ0 hβ1 hw0 hy hw hv0 hv_step hd_conj hd_nonconj
    hβ_fr hv_fr hwolfe hB hw_meas hv_meas hw0_L2 hy_L2 hIntP0 hIntPm hIntD hη_hi hThm3 hd0 hinit
    hσ hdev (memLp_finiteSumGrad_of_avgSmooth hSmooth hw0_L2) hIntG
  simpa [scgCSt_def] using hmain

end SwitchingInnerMain

end SwitchingInnerConvergence

/-! ### Outer-loop linear convergence and noise-radius comparison -/

section SwitchingOuterConvergence

/-- Strict noise-radius comparison `scgC < scgCSt`: for `0 < α`, `0 < βHat < 1`, `0 ≤ τ`,
`σ ≠ 0`, and `1 ≤ q`, the non-switching constant `scgC α βHat τ σ` is strictly smaller than the
switching constant `scgCSt q α βHat τ σ`. -/
theorem scgC_lt_scgCSt {q : ℕ} (hq : 1 ≤ q) {α βHat τ σ : ℝ} (hα : 0 < α) (hβ0 : 0 < βHat)
    (hβ1 : βHat < 1) (hτ : 0 ≤ τ) (hσ : σ ≠ 0) :
    scgC α βHat τ σ < scgCSt q α βHat τ σ := by
  rw [scgC_def, scgCSt_def]
  have h1β : 0 < 1 - βHat := sub_pos.2 hβ1
  have h1pβ : 0 < 1 + βHat := by linarith
  have hβq_pos : 0 < βHat ^ q := pow_pos hβ0 q
  have h1mβq_pos : 0 < 1 - βHat ^ q := sub_pos.2 (pow_lt_one₀ hβ0.le hβ1 (by omega))
  have hterm1 : (1 - βHat) / α * τ ≤ (1 - βHat) * (1 + βHat ^ q) / α * τ := by
    calc (1 - βHat) / α * τ = ((1 - βHat) / α * τ) * 1 := (mul_one _).symm
      _ ≤ ((1 - βHat) / α * τ) * (1 + βHat ^ q) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (1 - βHat) * (1 + βHat ^ q) / α * τ := by ring
  have hterm2 : (1 - βHat) ^ 2 * (1 + βHat) / (2 * α * βHat ^ 2) <
      (1 - βHat) ^ 2 * (1 + βHat) / (2 * α * βHat ^ 2 * (1 - βHat ^ q)) := by
    have hden_lt : 2 * α * βHat ^ 2 * (1 - βHat ^ q) < 2 * α * βHat ^ 2 := by
      calc 2 * α * βHat ^ 2 * (1 - βHat ^ q) < 2 * α * βHat ^ 2 * 1 :=
            mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = 2 * α * βHat ^ 2 := mul_one _
    exact div_lt_div_of_pos_left (by positivity) (by positivity) hden_lt
  exact mul_lt_mul_of_pos_right (add_lt_add_of_le_of_lt hterm1 hterm2) (sq_pos_of_ne_zero hσ)

/-- Strict comparison between the convergence-ball radius formed with `scgC` and the repaired radius
formed with `scgCSt` when `0 < scgXiSt < 1`. -/
theorem deltaSt_printed_lt_repaired {m q : ℕ} (hq : 1 ≤ q) {α βHat η₁ η₂ τ σ δStMax : ℝ}
    (hα : 0 < α) (hβ0 : 0 < βHat) (hβ1 : βHat < 1) (hη₁ : η₁ ≠ 0) (hτ : 0 ≤ τ) (hσ : σ ≠ 0)
    (hxi1 : scgXiSt m q α βHat η₁ η₂ < 1) :
    (scgXiSt m q α βHat η₁ η₂ * (δStMax + scgC α βHat τ σ)) /
        (1 - scgXiSt m q α βHat η₁ η₂) <
      (scgXiSt m q α βHat η₁ η₂ * (δStMax + scgCSt q α βHat τ σ)) /
        (1 - scgXiSt m q α βHat η₁ η₂) := by
  have hxi0 : 0 < scgXiSt m q α βHat η₁ η₂ := scgXiSt_pos m hq hα hβ0 hβ1 hη₁ η₂
  have hC : scgC α βHat τ σ < scgCSt q α βHat τ σ := scgC_lt_scgCSt hq hα hβ0 hβ1 hτ hσ
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hxi0) (sub_pos.2 hxi1)

/-- Geometric contraction lemma for affine-linear recurrences: if `0 ≤ ξ < 1` and
`a (j + 1) ≤ ξ * (a j + B)` for every `j < s`, then setting `Δ = ξ * B / (1 - ξ)` yields
`a s - Δ ≤ ξ ^ s * (a 0 - Δ)`. -/
theorem linear_recurrence_contraction {ξ B : ℝ} {s : ℕ} {a : ℕ → ℝ} (hξ0 : 0 ≤ ξ)
    (hξ1 : ξ < 1) (hrec : ∀ j < s, a (j + 1) ≤ ξ * (a j + B)) :
    a s - ξ * B / (1 - ξ) ≤ ξ ^ s * (a 0 - ξ * B / (1 - ξ)) := by
  have h1ξ : 1 - ξ ≠ 0 := (sub_pos.2 hξ1).ne'
  let Δ : ℝ := ξ * B / (1 - ξ)
  have hstep : ∀ j < s, a (j + 1) - Δ ≤ ξ * (a j - Δ) := fun j hj ↦ by
    have hmul : ξ * (a j - Δ) + Δ = ξ * (a j + B) := by
      dsimp only [Δ]; field_simp [h1ξ]; ring
    linarith [hrec j hj]
  have hind : ∀ k ≤ s, a k - Δ ≤ ξ ^ k * (a 0 - Δ) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk; have hk_lt : k < s := Nat.lt_of_succ_le hk
      calc a (k + 1) - Δ ≤ ξ * (a k - Δ) := hstep k hk_lt
        _ ≤ ξ * (ξ ^ k * (a 0 - Δ)) := mul_le_mul_of_nonneg_left (ih hk_lt.le) hξ0
        _ = ξ ^ (k + 1) * (a 0 - Δ) := by rw [pow_succ']; ring
  exact hind s le_rfl

private lemma half_scgCSt_le_scgC {q : ℕ} (hq : 1 ≤ q) {α βHat τ σ : ℝ}
    (hα : 0 < α) (hβ0 : 0 < βHat) (hβ1 : βHat < 1) (hpow : βHat ^ q ≤ 1 / 2)
    (hτσ : 0 ≤ τ * σ ^ 2) :
    scgCSt q α βHat τ σ / 2 ≤ scgC α βHat τ σ := by
  have h1β : 0 < 1 - βHat := sub_pos.2 hβ1
  have h1pβ : 0 < 1 + βHat := by linarith
  have h1mβq : 0 < 1 - βHat ^ q := sub_pos.2 (pow_lt_one₀ hβ0.le hβ1 (by omega))
  have h2m : 1 ≤ 2 * (1 - βHat ^ q) := by linarith
  have hden_le : 2 * α * βHat ^ 2 ≤ 4 * α * βHat ^ 2 * (1 - βHat ^ q) := by
    calc 2 * α * βHat ^ 2 = (2 * α * βHat ^ 2) * 1 := (mul_one _).symm
      _ ≤ (2 * α * βHat ^ 2) * (2 * (1 - βHat ^ q)) :=
          mul_le_mul_of_nonneg_left h2m (by positivity)
      _ = 4 * α * βHat ^ 2 * (1 - βHat ^ q) := by ring
  have hc1 : (1 - βHat) * (1 + βHat ^ q) / (2 * α) ≤ (1 - βHat) / α := by
    rw [div_le_div_iff₀ (by positivity) hα]
    have h1p : 1 + βHat ^ q ≤ 2 := by linarith
    calc (1 - βHat) * (1 + βHat ^ q) * α
        ≤ (1 - βHat) * 2 * α := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1p h1β.le) hα.le
      _ = (1 - βHat) * (2 * α) := by ring
  have hc2 : (1 - βHat) ^ 2 * (1 + βHat) / (4 * α * βHat ^ 2 * (1 - βHat ^ q)) ≤
      (1 - βHat) ^ 2 * (1 + βHat) / (2 * α * βHat ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
  have ht1 := mul_le_mul_of_nonneg_right hc1 hτσ
  have ht2 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg σ)
  calc scgCSt q α βHat τ σ / 2
      = ((1 - βHat) * (1 + βHat ^ q) / (2 * α)) * (τ * σ ^ 2) +
          ((1 - βHat) ^ 2 * (1 + βHat) / (4 * α * βHat ^ 2 * (1 - βHat ^ q))) * σ ^ 2 := by
        rw [scgCSt_def]; field_simp [hα.ne', hβ0.ne', h1mβq.ne']; ring
    _ ≤ ((1 - βHat) / α) * (τ * σ ^ 2) +
          ((1 - βHat) ^ 2 * (1 + βHat) / (2 * α * βHat ^ 2)) * σ ^ 2 := add_le_add ht1 ht2
    _ = scgC α βHat τ σ := by rw [scgC_def]; field_simp [hα.ne', hβ0.ne']

section SwitchingOuterMain

variable {Ω H : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {n b m t s : ℕ} {L γ η₁ c₂ α βHat τ σ : ℝ} {η₂ : ℝ≥0} {f : Fin n → H → ℝ} {g : Fin n → H → H}
  {wStar : H} {wTilde : ℕ → Ω → H} {w y d v : ℕ → ℕ → Ω → H} {η : ℕ → ℕ → Ω → ℝ≥0}
  {β : ℕ → ℕ → Ω → ℝ} {B : ℕ → ℕ → Ω → Finset (Fin n)} {h : ℕ → Ω → H} {ℱ : ℕ → Filtration ℕ m₀}
  (hs : 0 < s) (hb1 : 1 ≤ b) (hbn : b ≤ n) (hn2 : 2 ≤ n) (ht : 0 < t) (htm : t ≤ m - 1)
  (hSmooth : HasAvgSmoothGrad L f g) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hη₁ : 0 < η₁)
  (hThm3 : Thm3ParamCond n b m ((m - 1) / t) L γ (η₂ : ℝ)) (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1)
  (hα : phiAux c₂ ≤ α) (hβ0 : 0 < βHat) (hβ1 : βHat < 1)
  (hxi : scgXiSt m ((m - 1) / t) α βHat η₁ (η₂ : ℝ) < 1)
  (hwTilde0 : ∀ e < s, ∀ ω, w e 0 ω = wTilde e ω)
  (hη_lo : ∀ e < s, ∀ k ∈ Finset.range (m + 1), ∀ ω, η₁ ≤ (η e k ω : ℝ))
  (hη_hi : ∀ e < s, ∀ k ∈ Finset.range (m + 1), ∀ ω, η e k ω ≤ η₂)
  (hw : ∀ e < s, ∀ k ∈ Finset.range (m + 1), ∀ ω,
    w e (k + 1) ω = scgMomentumStep γ (w e k ω) (y e k ω))
  (hv0 : ∀ e < s, ∀ ω, v e 0 ω = TauCeti.finiteSumGrad g (w e 0 ω))
  (hv_step : ∀ e < s, ∀ j < m, ∀ ω,
    v e (j + 1) ω = sarahGradUpdate g (B e (j + 1) ω) (w e j ω) (w e (j + 1) ω) (v e j ω))
  (hd0 : ∀ e < s, ∀ ω, d e 0 ω = -h e ω)
  (hd_conj : ∀ e < s, ∀ k ∈ switchingConjSteps m t, ∀ ω,
    d e k ω = -v e k ω + β e k ω • d e (k - t) ω)
  (hd_nonconj : ∀ e < s, ∀ k ∈ Finset.Icc 1 m \ switchingConjSteps m t, ∀ ω, d e k ω = -v e k ω)
  (hβ_fr : ∀ e < s, ∀ k ∈ switchingConjSteps m t, ∀ ω, |β e k ω| ≤ betaFR (v e (k - t) ω) (v e k ω))
  (hv_fr : ∀ e < s, ∀ k ∈ switchingConjSteps m t, ∀ ω, ‖v e k ω‖ ^ 2 ≤ βHat * ‖v e (k - t) ω‖ ^ 2)
  (hwolfe : ∀ e < s, ∀ k ∈ switchingConjSteps m t, ∀ ω,
    |⟪v e k ω, d e (k - t) ω⟫_ℝ| ≤ -c₂ * ⟪v e (k - t) ω, d e (k - t) ω⟫_ℝ)
  (hinit : ∀ e < s, ∀ ω, -⟪v e 0 ω, d e 0 ω⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v e 0 ω‖ ^ 2)
  (hσ : ∀ e < s, ∫ ω, ‖TauCeti.finiteSumGrad g (w e 0 ω) - h e ω‖ ^ 2 ∂μ ≤ σ ^ 2)
  (hdev : ∀ e < s, ∫ ω, |‖d e 0 ω‖ ^ 2 - ‖v e 0 ω‖ ^ 2| ∂μ ≤ τ * σ ^ 2)
  (hB : ∀ e < s, ∀ j < m, IsUniformMiniBatchGiven μ (ℱ e (j + 1)) b (B e (j + 1)))
  (hw_meas : ∀ e < s, ∀ j ≤ m, StronglyMeasurable[ℱ e j] (w e j))
  (hv_meas : ∀ e < s, ∀ j < m, StronglyMeasurable[ℱ e (j + 1)] (v e j))
  (hw0_L2 : ∀ e < s, MemLp (w e 0) 2 μ) (hy_L2 : ∀ e < s, ∀ j ≤ m, MemLp (y e j) 2 μ)
  (hh_L2 : ∀ e < s, MemLp (h e) 2 μ)
  (hIntD : ∀ e < s, ∀ k ∈ switchingConjSteps m t, Integrable (fun ω ↦ ‖d e (k - t) ω‖ ^ 2) μ)

include hs hb1 hbn hn2 ht htm hSmooth hγ0 hγ1 hη₁ hThm3 hc₂0 hc₂1 hα hβ0 hβ1 hxi hwTilde0
  hη_lo hη_hi hw hv0 hv_step hd0 hd_conj hd_nonconj hβ_fr hv_fr hwolfe hinit hσ hdev hB hw_meas
  hv_meas hw0_L2 hy_L2 hh_L2 hIntD

private lemma theorem4_outer_core {φ : H → EReal} {δStMax B_noise : ℝ}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hwStar : ∀ x, φ x ≠ ⊤ → TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar ≤
      TauCeti.compositeObj (TauCeti.finiteSumObj f) φ x)
    (hwStar_dom : φ wStar ≠ ⊤)
    (hwTilde_succ : ∀ e < s,
      ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (wTilde (e + 1) ω)‖ ^ 2 ∂μ ≤
        ((m + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (m + 1),
          ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (w e k ω)‖ ^ 2 ∂μ)
    (hgrad_le : ∀ k, 1 ≤ k → k < s →
      ∫ ω, ‖TauCeti.finiteSumGrad g (wTilde k ω)‖ ^ 2 ∂μ ≤
        ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (wTilde k ω)‖ ^ 2 ∂μ)
    (hw0 : ∀ e < s, ∀ ω, φ (w e 0 ω) ≠ ⊤)
    (hy : ∀ e < s, ∀ k ∈ Finset.range (m + 1), ∀ ω,
      y e k ω = scgProxStep φ (η e k ω) (w e k ω) (d e k ω))
    (hIntP0 : ∀ e < s, Integrable (fun ω ↦
      TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w e 0 ω)) μ)
    (hIntPm : ∀ e < s, Integrable (fun ω ↦
      TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w e (m + 1) ω)) μ)
    (hIntG : ∀ e < s, ∀ k ∈ Finset.range (m + 1), Integrable
      (fun ω ↦ ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (w e k ω)‖ ^ 2) μ)
    (hδ : ∀ e < s, ((1 - βHat) ^ 2 * (1 + βHat)) /
        (γ * α * (1 + 2 * (η₂ : ℝ) ^ 2) * βHat ^ 2 * (1 - βHat ^ ((m - 1) / t))) *
      ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (wTilde e ω) -
        TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ ≤ δStMax)
    (hnoise : scgCSt ((m - 1) / t) α βHat τ σ / 2 ≤ B_noise) :
    let ΔSt := scgXiSt m ((m - 1) / t) α βHat η₁ (η₂ : ℝ) * (δStMax + B_noise) /
      (1 - scgXiSt m ((m - 1) / t) α βHat η₁ (η₂ : ℝ));
    ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (wTilde s ω)‖ ^ 2 ∂μ - ΔSt ≤
      (scgXiSt m ((m - 1) / t) α βHat η₁ (η₂ : ℝ)) ^ s *
        (∫ ω, ‖TauCeti.finiteSumGrad g (wTilde 0 ω)‖ ^ 2 ∂μ - ΔSt) := by
  dsimp only; let q : ℕ := (m - 1) / t; let ξ : ℝ := scgXiSt m q α βHat η₁ (η₂ : ℝ)
  let δSt : ℕ → ℝ := fun k ↦
    ((1 - βHat) ^ 2 * (1 + βHat)) / (γ * α * (1 + 2 * (η₂ : ℝ) ^ 2) * βHat ^ 2 * (1 - βHat ^ q)) *
      ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (wTilde k ω) -
        TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ
  let a : ℕ → ℝ := fun k ↦ if k = 0 then ∫ ω, ‖TauCeti.finiteSumGrad g (wTilde 0 ω)‖ ^ 2 ∂μ
    else ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (wTilde k ω)‖ ^ 2 ∂μ
  have hq_ge1 : 1 ≤ q := (Nat.le_div_iff_mul_le ht).2 (by simpa using htm)
  have hα0 : 0 < α := (phiAux_pos (by linarith : -1 < c₂) hc₂1).trans_le hα
  have hξ0 : 0 ≤ ξ := scgXiSt_nonneg m q hα0.le hβ0.le hβ1.le η₁ (η₂ : ℝ)
  have h1β : 0 < 1 - βHat := sub_pos.2 hβ1
  have h1pβ : 0 < 1 + βHat := by linarith
  have hβq_ne : βHat ^ q ≠ 1 := (pow_lt_one₀ hβ0.le hβ1 (by omega)).ne
  have h1mβq : 0 < 1 - βHat ^ q := sub_pos.2 (pow_lt_one₀ hβ0.le hβ1 (by omega))
  have hgap_id := scgXiSt_mul_gap_coeff m q (η₂ := (η₂ : ℝ)) hα0.ne' hβ0.ne' hβ1.ne (by linarith)
    hβq_ne hη₁.ne' hγ0.ne'
  have hrec : ∀ e < s, a (e + 1) ≤ ξ * (a e + (δStMax + B_noise)) := fun e he ↦ by
    have h3 := theorem3_alg4_gradMapping_upper_sharp (ℱ := ℱ e) hb1 hbn hn2 ht htm hSmooth hφ hlsc
      hconv hwStar hwStar_dom hγ0 hγ1 hη₁ (hη_lo e he) hc₂0 hc₂1 hα hβ0 hβ1 (hw0 e he) (hy e he)
      (hw e he) (hv0 e he) (hv_step e he) (hd_conj e he) (hd_nonconj e he) (hβ_fr e he)
      (hv_fr e he) (hwolfe e he) (hB e he) (hw_meas e he) (hv_meas e he) (hw0_L2 e he)
      (hy_L2 e he) (hIntP0 e he) (hIntPm e he) (hIntD e he) (hη_hi e he) hThm3 (hd0 e he)
      (hinit e he) (hσ e he) (hdev e he) (hh_L2 e he) (hIntG e he)
    simp_rw [hwTilde0 e he] at h3
    have hgap_eq : 1 / (((m : ℝ) + 1) * γ * η₁ ^ 2) *
          ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (wTilde e ω) -
            TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ =
        (1 / 2) * (ξ * δSt e) := by
      have h2 : (1 / 2 : ℝ) * (2 / (((m : ℝ) + 1) * γ * η₁ ^ 2)) =
          1 / (((m : ℝ) + 1) * γ * η₁ ^ 2) := by ring
      rw [← h2, ← hgap_id]; dsimp only [δSt]; ring
    have hδe_nonneg : 0 ≤ ξ * δSt e := by
      have hint_nn : 0 ≤ ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (wTilde e ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ :=
        integral_nonneg fun ω ↦ sub_nonneg.2 (hwStar (wTilde e ω) (by
          rw [← hwTilde0 e he ω]; exact hw0 e he ω))
      have hcoeff_nn : 0 ≤ ((1 - βHat) ^ 2 * (1 + βHat)) /
          (γ * α * (1 + 2 * (η₂ : ℝ) ^ 2) * βHat ^ 2 * (1 - βHat ^ q)) := by positivity
      exact mul_nonneg hξ0 (mul_nonneg hcoeff_nn hint_nn)
    have hδ_le : 1 / (((m : ℝ) + 1) * γ * η₁ ^ 2) *
          ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (wTilde e ω) -
            TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ ≤ ξ * δStMax := by
      have h1 : (1 / 2) * (ξ * δSt e) ≤ ξ * δSt e := by linarith
      exact hgap_eq.trans_le (h1.trans (mul_le_mul_of_nonneg_left (hδ e he) hξ0))
    have hae : ∫ ω, ‖TauCeti.finiteSumGrad g (wTilde e ω)‖ ^ 2 ∂μ ≤ a e := by
      rcases Nat.eq_zero_or_pos e with rfl | he_pos
      · simp [a]
      · simp only [a, he_pos.ne', ↓reduceIte]; exact hgrad_le e he_pos he
    have hae_mul := mul_le_mul_of_nonneg_left hae hξ0
    have hnoise_mul : (scgCSt q α βHat τ σ / 2) * ξ ≤ B_noise * ξ :=
      mul_le_mul_of_nonneg_right hnoise hξ0
    have hcomb := (hwTilde_succ e he).trans h3
    rw [show a (e + 1) =
      ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (wTilde (e + 1) ω)‖ ^ 2 ∂μ by
        simp [a]]
    linarith [show ξ * (a e + (δStMax + B_noise)) =
      ξ * a e + ξ * δStMax + B_noise * ξ by ring]
  have hmain := linear_recurrence_contraction hξ0 hxi hrec
  simpa [a, hs.ne'] using hmain

/-- Outer-loop linear convergence of `Acc-Prox-CG-SARAH-ST` for general composite objectives under
the repaired noise radius `scgCSt` and the epoch-start gradient-mapping comparison
`∫ ω, ‖∇f (wTilde k ω)‖ ^ 2 ∂μ ≤ ∫ ω, ‖gradMapping (finiteSumGrad g) φ η₂ (wTilde k ω)‖ ^ 2 ∂μ`
for `1 ≤ k < s`. -/
theorem theorem4_repaired_of_grad_le_gradMapping {φ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hwStar : ∀ x, φ x ≠ ⊤ → TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar ≤
      TauCeti.compositeObj (TauCeti.finiteSumObj f) φ x)
    (hwStar_dom : φ wStar ≠ ⊤)
    (hwTilde_succ : ∀ e < s,
      ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (wTilde (e + 1) ω)‖ ^ 2 ∂μ ≤
        ((m + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (m + 1),
          ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (w e k ω)‖ ^ 2 ∂μ)
    (hgrad_le : ∀ k, 1 ≤ k → k < s →
      ∫ ω, ‖TauCeti.finiteSumGrad g (wTilde k ω)‖ ^ 2 ∂μ ≤
        ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (wTilde k ω)‖ ^ 2 ∂μ)
    (hw0 : ∀ e < s, ∀ ω, φ (w e 0 ω) ≠ ⊤)
    (hy : ∀ e < s, ∀ k ∈ Finset.range (m + 1), ∀ ω,
      y e k ω = scgProxStep φ (η e k ω) (w e k ω) (d e k ω))
    (hIntP0 : ∀ e < s, Integrable (fun ω ↦
      TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w e 0 ω)) μ)
    (hIntPm : ∀ e < s, Integrable (fun ω ↦
      TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w e (m + 1) ω)) μ)
    (hIntG : ∀ e < s, ∀ k ∈ Finset.range (m + 1), Integrable
      (fun ω ↦ ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (w e k ω)‖ ^ 2) μ) :
    let δStMax := (Finset.range s).sup' (Finset.nonempty_range_iff.2 hs.ne')
      (fun k ↦ ((1 - βHat) ^ 2 * (1 + βHat)) /
          (γ * α * (1 + 2 * (η₂ : ℝ) ^ 2) * βHat ^ 2 * (1 - βHat ^ ((m - 1) / t))) *
        ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (wTilde k ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ);
    let ΔSt := scgXiSt m ((m - 1) / t) α βHat η₁ (η₂ : ℝ) *
        (δStMax + scgCSt ((m - 1) / t) α βHat τ σ) /
      (1 - scgXiSt m ((m - 1) / t) α βHat η₁ (η₂ : ℝ));
    ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (wTilde s ω)‖ ^ 2 ∂μ - ΔSt ≤
      (scgXiSt m ((m - 1) / t) α βHat η₁ (η₂ : ℝ)) ^ s *
        (∫ ω, ‖TauCeti.finiteSumGrad g (wTilde 0 ω)‖ ^ 2 ∂μ - ΔSt) := by
  have hα0 : 0 < α := (phiAux_pos (by linarith : -1 < c₂) hc₂1).trans_le hα
  have hτσ : 0 ≤ τ * σ ^ 2 := (integral_nonneg fun _ ↦ abs_nonneg _).trans (hdev 0 hs)
  refine theorem4_outer_core hs hb1 hbn hn2 ht htm hSmooth hγ0 hγ1 hη₁ hThm3 hc₂0 hc₂1 hα
    hβ0 hβ1 hxi hwTilde0 hη_lo hη_hi hw hv0 hv_step hd0 hd_conj hd_nonconj hβ_fr hv_fr hwolfe
    hinit hσ hdev hB hw_meas hv_meas hw0_L2 hy_L2 hh_L2 hIntD hφ hlsc hconv hwStar hwStar_dom
    hwTilde_succ hgrad_le hw0 hy hIntP0 hIntPm hIntG ?_
    (half_scgCSt_le_self hα0 hβ0.le hβ1.le hτσ)
  exact fun e he ↦ Finset.le_sup'
    (fun k ↦ ((1 - βHat) ^ 2 * (1 + βHat)) /
        (γ * α * (1 + 2 * (η₂ : ℝ) ^ 2) * βHat ^ 2 * (1 - βHat ^ ((m - 1) / t))) *
      ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (wTilde k ω) -
        TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ)
    (Finset.mem_range.2 he)

omit hs in
/-- Single-epoch (`s = 1`) outer-loop convergence of `Acc-Prox-CG-SARAH-ST` for general composite
objectives: when `s = 1`, the epoch-start gradient-mapping comparison `hgrad_le` (which only
applies to `1 ≤ k < s`) holds vacuously and is not needed. -/
theorem theorem4_s1 (hs1 : s = 1) {φ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2})
    (hwStar : ∀ x, φ x ≠ ⊤ → TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar ≤
      TauCeti.compositeObj (TauCeti.finiteSumObj f) φ x)
    (hwStar_dom : φ wStar ≠ ⊤)
    (hwTilde_succ : ∀ e < s,
      ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (wTilde (e + 1) ω)‖ ^ 2 ∂μ ≤
        ((m + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (m + 1),
          ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (w e k ω)‖ ^ 2 ∂μ)
    (hw0 : ∀ e < s, ∀ ω, φ (w e 0 ω) ≠ ⊤)
    (hy : ∀ e < s, ∀ k ∈ Finset.range (m + 1), ∀ ω,
      y e k ω = scgProxStep φ (η e k ω) (w e k ω) (d e k ω))
    (hIntP0 : ∀ e < s, Integrable (fun ω ↦
      TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w e 0 ω)) μ)
    (hIntPm : ∀ e < s, Integrable (fun ω ↦
      TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (w e (m + 1) ω)) μ)
    (hIntG : ∀ e < s, ∀ k ∈ Finset.range (m + 1), Integrable
      (fun ω ↦ ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (w e k ω)‖ ^ 2) μ) :
    let δStMax := (Finset.range s).sup' (Finset.nonempty_range_iff.2 (by omega))
      (fun k ↦ ((1 - βHat) ^ 2 * (1 + βHat)) /
          (γ * α * (1 + 2 * (η₂ : ℝ) ^ 2) * βHat ^ 2 * (1 - βHat ^ ((m - 1) / t))) *
        ∫ ω, (TauCeti.compositeObj (TauCeti.finiteSumObj f) φ (wTilde k ω) -
          TauCeti.compositeObj (TauCeti.finiteSumObj f) φ wStar) ∂μ);
    let ΔSt := scgXiSt m ((m - 1) / t) α βHat η₁ (η₂ : ℝ) *
        (δStMax + scgCSt ((m - 1) / t) α βHat τ σ) /
      (1 - scgXiSt m ((m - 1) / t) α βHat η₁ (η₂ : ℝ));
    ∫ ω, ‖TauCeti.gradMapping (TauCeti.finiteSumGrad g) φ η₂ (wTilde s ω)‖ ^ 2 ∂μ - ΔSt ≤
      (scgXiSt m ((m - 1) / t) α βHat η₁ (η₂ : ℝ)) ^ s *
        (∫ ω, ‖TauCeti.finiteSumGrad g (wTilde 0 ω)‖ ^ 2 ∂μ - ΔSt) := by
  subst hs1
  exact theorem4_repaired_of_grad_le_gradMapping zero_lt_one hb1 hbn hn2 ht htm hSmooth hγ0 hγ1
    hη₁ hThm3 hc₂0 hc₂1 hα hβ0 hβ1 hxi hwTilde0 hη_lo hη_hi hw hv0 hv_step hd0 hd_conj
    hd_nonconj hβ_fr hv_fr hwolfe hinit hσ hdev hB hw_meas hv_meas hw0_L2 hy_L2 hh_L2 hIntD hφ
    hlsc hconv hwStar hwStar_dom hwTilde_succ (fun k hk1 hks ↦ by omega) hw0 hy hIntP0 hIntPm
    hIntG

private lemma theorem4_smooth_core {δStMax B_noise : ℝ} (hη₂ : 0 < η₂)
    (hwStar : ∀ x, TauCeti.finiteSumObj f wStar ≤ TauCeti.finiteSumObj f x)
    (hwTilde_succ : ∀ e < s,
      ∫ ω, ‖TauCeti.finiteSumGrad g (wTilde (e + 1) ω)‖ ^ 2 ∂μ ≤
        ((m + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (m + 1),
          ∫ ω, ‖TauCeti.finiteSumGrad g (w e k ω)‖ ^ 2 ∂μ)
    (hy : ∀ e < s, ∀ k ∈ Finset.range (m + 1), ∀ ω, y e k ω = w e k ω + (η e k ω : ℝ) • d e k ω)
    (hIntP0 : ∀ e < s, Integrable (fun ω ↦ TauCeti.finiteSumObj f (w e 0 ω)) μ)
    (hIntPm : ∀ e < s, Integrable (fun ω ↦ TauCeti.finiteSumObj f (w e (m + 1) ω)) μ)
    (hIntG : ∀ e < s, ∀ k ∈ Finset.range (m + 1), Integrable
      (fun ω ↦ ‖TauCeti.finiteSumGrad g (w e k ω)‖ ^ 2) μ)
    (hδ : ∀ e < s, ((1 - βHat) ^ 2 * (1 + βHat)) /
        (γ * α * (1 + 2 * (η₂ : ℝ) ^ 2) * βHat ^ 2 * (1 - βHat ^ ((m - 1) / t))) *
      ∫ ω, (TauCeti.finiteSumObj f (wTilde e ω) - TauCeti.finiteSumObj f wStar) ∂μ ≤ δStMax)
    (hnoise : scgCSt ((m - 1) / t) α βHat τ σ / 2 ≤ B_noise) :
    let ΔSt := scgXiSt m ((m - 1) / t) α βHat η₁ (η₂ : ℝ) * (δStMax + B_noise) /
      (1 - scgXiSt m ((m - 1) / t) α βHat η₁ (η₂ : ℝ));
    ∫ ω, ‖TauCeti.finiteSumGrad g (wTilde s ω)‖ ^ 2 ∂μ - ΔSt ≤
      (scgXiSt m ((m - 1) / t) α βHat η₁ (η₂ : ℝ)) ^ s *
        (∫ ω, ‖TauCeti.finiteSumGrad g (wTilde 0 ω)‖ ^ 2 ∂μ - ΔSt) := by
  dsimp only
  have hconv : Convex ℝ {p : H × ℝ | (0 : H → EReal) p.1 ≤ p.2} :=
    fun p hp q hq a b ha hb _ ↦ by
      simp only [Set.mem_ofPred_eq, Pi.zero_apply, EReal.coe_nonneg] at hp hq ⊢
      exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)
  have hgrad_eq : ∀ x,
      TauCeti.gradMapping (TauCeti.finiteSumGrad g) 0 η₂ x = TauCeti.finiteSumGrad g x :=
    fun x ↦ TauCeti.gradMapping_zero_regularizer (TauCeti.finiteSumGrad g) hη₂ x
  have hobj_eq : ∀ x,
      TauCeti.compositeObj (TauCeti.finiteSumObj f) 0 x = TauCeti.finiteSumObj f x :=
    fun x ↦ TauCeti.compositeObj_zero_right (TauCeti.finiteSumObj f) x
  simpa [hgrad_eq, hobj_eq] using theorem4_outer_core hs hb1 hbn hn2 ht htm hSmooth hγ0 hγ1 hη₁
    hThm3 hc₂0 hc₂1 hα hβ0 hβ1 hxi hwTilde0 hη_lo hη_hi hw hv0 hv_step hd0 hd_conj hd_nonconj
    hβ_fr hv_fr hwolfe hinit hσ hdev hB hw_meas hv_meas hw0_L2 hy_L2 hh_L2 hIntD
    (φ := (0 : H → EReal)) (TauCeti.isProper_coe (0 : H → ℝ))
    continuous_const.lowerSemicontinuous hconv (fun x _ ↦ by simpa [hobj_eq] using hwStar x)
    (by simp) (fun e he ↦ by simpa [hgrad_eq] using hwTilde_succ e he)
    (fun k _ _ ↦ by simp [hgrad_eq]) (fun _ _ _ ↦ by simp)
    (fun e he k hk ω ↦ by rw [scgProxStep_zero_regularizer]; exact hy e he k hk ω)
    (fun e he ↦ by simpa [hobj_eq] using hIntP0 e he)
    (fun e he ↦ by simpa [hobj_eq] using hIntPm e he)
    (fun e he k hk ↦ by simpa [hgrad_eq] using hIntG e he k hk)
    (fun e he ↦ by simpa [hobj_eq] using hδ e he) hnoise

/-- Smooth non-composite (`φ = 0`) specialization of outer-loop linear convergence for
`Acc-Prox-CG-SARAH-ST` with `scgCSt`, where `gradMapping` reduces identically to `finiteSumGrad`.
-/
theorem theorem4_repaired_smooth (hη₂ : 0 < η₂)
    (hwStar : ∀ x, TauCeti.finiteSumObj f wStar ≤ TauCeti.finiteSumObj f x)
    (hwTilde_succ : ∀ e < s,
      ∫ ω, ‖TauCeti.finiteSumGrad g (wTilde (e + 1) ω)‖ ^ 2 ∂μ ≤
        ((m + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (m + 1),
          ∫ ω, ‖TauCeti.finiteSumGrad g (w e k ω)‖ ^ 2 ∂μ)
    (hy : ∀ e < s, ∀ k ∈ Finset.range (m + 1), ∀ ω, y e k ω = w e k ω + (η e k ω : ℝ) • d e k ω)
    (hIntP0 : ∀ e < s, Integrable (fun ω ↦ TauCeti.finiteSumObj f (w e 0 ω)) μ)
    (hIntPm : ∀ e < s, Integrable (fun ω ↦ TauCeti.finiteSumObj f (w e (m + 1) ω)) μ)
    (hIntG : ∀ e < s, ∀ k ∈ Finset.range (m + 1), Integrable
      (fun ω ↦ ‖TauCeti.finiteSumGrad g (w e k ω)‖ ^ 2) μ) :
    let δStMax := (Finset.range s).sup' (Finset.nonempty_range_iff.2 hs.ne')
      (fun k ↦ ((1 - βHat) ^ 2 * (1 + βHat)) /
          (γ * α * (1 + 2 * (η₂ : ℝ) ^ 2) * βHat ^ 2 * (1 - βHat ^ ((m - 1) / t))) *
        ∫ ω, (TauCeti.finiteSumObj f (wTilde k ω) - TauCeti.finiteSumObj f wStar) ∂μ);
    let ΔSt := scgXiSt m ((m - 1) / t) α βHat η₁ (η₂ : ℝ) *
        (δStMax + scgCSt ((m - 1) / t) α βHat τ σ) /
      (1 - scgXiSt m ((m - 1) / t) α βHat η₁ (η₂ : ℝ));
    ∫ ω, ‖TauCeti.finiteSumGrad g (wTilde s ω)‖ ^ 2 ∂μ - ΔSt ≤
      (scgXiSt m ((m - 1) / t) α βHat η₁ (η₂ : ℝ)) ^ s *
        (∫ ω, ‖TauCeti.finiteSumGrad g (wTilde 0 ω)‖ ^ 2 ∂μ - ΔSt) := by
  have hα0 : 0 < α := (phiAux_pos (by linarith : -1 < c₂) hc₂1).trans_le hα
  have hτσ : 0 ≤ τ * σ ^ 2 := (integral_nonneg fun _ ↦ abs_nonneg _).trans (hdev 0 hs)
  refine theorem4_smooth_core hs hb1 hbn hn2 ht htm hSmooth hγ0 hγ1 hη₁ hThm3 hc₂0 hc₂1 hα
    hβ0 hβ1 hxi hwTilde0 hη_lo hη_hi hw hv0 hv_step hd0 hd_conj hd_nonconj hβ_fr hv_fr hwolfe
    hinit hσ hdev hB hw_meas hv_meas hw0_L2 hy_L2 hh_L2 hIntD hη₂ hwStar hwTilde_succ hy
    hIntP0 hIntPm hIntG ?_
    (half_scgCSt_le_self hα0 hβ0.le hβ1.le hτσ)
  exact fun e he ↦ Finset.le_sup' (fun k ↦ ((1 - βHat) ^ 2 * (1 + βHat)) /
      (γ * α * (1 + 2 * (η₂ : ℝ) ^ 2) * βHat ^ 2 * (1 - βHat ^ ((m - 1) / t))) *
    ∫ ω, (TauCeti.finiteSumObj f (wTilde k ω) - TauCeti.finiteSumObj f wStar) ∂μ)
    (Finset.mem_range.2 he)

/-- Literal `SCG.tex` line 829 outer-loop linear convergence of `Acc-Prox-CG-SARAH-ST` in the
smooth non-composite (`φ = 0`) regime when `βHat ^ ((m - 1) / t) ≤ 1 / 2`, where `scgCSt / 2 ≤
scgC`. -/
theorem theorem4_smooth_of_pow_le_half (hη₂ : 0 < η₂)
    (hpow : βHat ^ ((m - 1) / t) ≤ 1 / 2)
    (hwStar : ∀ x, TauCeti.finiteSumObj f wStar ≤ TauCeti.finiteSumObj f x)
    (hwTilde_succ : ∀ e < s,
      ∫ ω, ‖TauCeti.finiteSumGrad g (wTilde (e + 1) ω)‖ ^ 2 ∂μ ≤
        ((m + 1 : ℝ)⁻¹) * ∑ k ∈ Finset.range (m + 1),
          ∫ ω, ‖TauCeti.finiteSumGrad g (w e k ω)‖ ^ 2 ∂μ)
    (hy : ∀ e < s, ∀ k ∈ Finset.range (m + 1), ∀ ω, y e k ω = w e k ω + (η e k ω : ℝ) • d e k ω)
    (hIntP0 : ∀ e < s, Integrable (fun ω ↦ TauCeti.finiteSumObj f (w e 0 ω)) μ)
    (hIntPm : ∀ e < s, Integrable (fun ω ↦ TauCeti.finiteSumObj f (w e (m + 1) ω)) μ)
    (hIntG : ∀ e < s, ∀ k ∈ Finset.range (m + 1), Integrable
      (fun ω ↦ ‖TauCeti.finiteSumGrad g (w e k ω)‖ ^ 2) μ) :
    let δStMax := (Finset.range s).sup' (Finset.nonempty_range_iff.2 hs.ne')
      (fun k ↦ ((1 - βHat) ^ 2 * (1 + βHat)) /
          (γ * α * (1 + 2 * (η₂ : ℝ) ^ 2) * βHat ^ 2 * (1 - βHat ^ ((m - 1) / t))) *
        ∫ ω, (TauCeti.finiteSumObj f (wTilde k ω) - TauCeti.finiteSumObj f wStar) ∂μ);
    let ΔSt := scgXiSt m ((m - 1) / t) α βHat η₁ (η₂ : ℝ) *
        (δStMax + scgC α βHat τ σ) /
      (1 - scgXiSt m ((m - 1) / t) α βHat η₁ (η₂ : ℝ));
    ∫ ω, ‖TauCeti.finiteSumGrad g (wTilde s ω)‖ ^ 2 ∂μ - ΔSt ≤
      (scgXiSt m ((m - 1) / t) α βHat η₁ (η₂ : ℝ)) ^ s *
        (∫ ω, ‖TauCeti.finiteSumGrad g (wTilde 0 ω)‖ ^ 2 ∂μ - ΔSt) := by
  have hα0 : 0 < α := (phiAux_pos (by linarith : -1 < c₂) hc₂1).trans_le hα
  have hq_ge1 : 1 ≤ (m - 1) / t := (Nat.le_div_iff_mul_le ht).2 (by simpa using htm)
  have hτσ : 0 ≤ τ * σ ^ 2 := (integral_nonneg fun _ ↦ abs_nonneg _).trans (hdev 0 hs)
  refine theorem4_smooth_core hs hb1 hbn hn2 ht htm hSmooth hγ0 hγ1 hη₁ hThm3 hc₂0 hc₂1 hα
    hβ0 hβ1 hxi hwTilde0 hη_lo hη_hi hw hv0 hv_step hd0 hd_conj hd_nonconj hβ_fr hv_fr hwolfe
    hinit hσ hdev hB hw_meas hv_meas hw0_L2 hy_L2 hh_L2 hIntD hη₂ hwStar hwTilde_succ hy
    hIntP0 hIntPm hIntG ?_
    (half_scgCSt_le_scgC hq_ge1 hα0 hβ0 hβ1 hpow hτσ)
  exact fun e he ↦ Finset.le_sup' (fun k ↦ ((1 - βHat) ^ 2 * (1 + βHat)) /
      (γ * α * (1 + 2 * (η₂ : ℝ) ^ 2) * βHat ^ 2 * (1 - βHat ^ ((m - 1) / t))) *
    ∫ ω, (TauCeti.finiteSumObj f (wTilde k ω) - TauCeti.finiteSumObj f wStar) ∂μ)
    (Finset.mem_range.2 he)

end SwitchingOuterMain

end SwitchingOuterConvergence

end Papers.arxiv_2310_13251

end

end
