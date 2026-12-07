module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Walden Huang, Stephen Roberts,
   Jan-Peter Calliess, "Lipschitz Interpolation: Non-parametric Convergence under Bounded
   Stochastic Noise", arXiv:2310.07039, https://arxiv.org/abs/2310.07039. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Julien Walden Huang, Stephen Roberts, and Jan-Peter Calliess, "Lipschitz Interpolation:
Non-parametric Convergence under Bounded Stochastic Noise", arXiv:2310.07039 (v1),
https://arxiv.org/abs/2310.07039. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Mathlib.Probability.Process.Filtration
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Papers.arxiv_2310_07039.Defs
public import Papers.arxiv_2310_07039.RateSequence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2310_07039.OnlineRateCore
import Papers.arxiv_2310_07039.SnowflakingCover
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Source Counterexamples and Discrepancies (`README.md#formalization-notes`)

Compiling counterexamples on genuine canonical carriers satisfying all standing and local
assumptions of `arXiv:2310.07039v1` documenting four statement discrepancies in
`autosam.tex`:

1. **Isolated points (Theorem 3.2, Lemma 5.2, Theorem 5.3)**: on `𝓧 = {0} ∪ [1, 2]` with
   continuous uniform noise on `[-1, 1]` and nested uniformly dense grid `isoSample`, all three
   conclusions fail with positive probability unless `𝓧` has no isolated points
   (`Consistency.lean`).
2. **Quantifier order in online learning (Corollary 4.1, Corollary 6.3)**:
   $\lim_{n \to \infty} \sup_{f \in \overline{\mathrm{Lip}}(L^*, \mathfrak{d}, M^*)}$
   $\mathbb{E}[\dots]$ fails because the horizon `n` precedes `f` in the supremum; both
   deterministic-state (Corollary 6.3) and stochastic-NARX (Corollary 4.1) counterexamples
   exhibit error `≥ 9` on events of constant positive probability.
3. **Un-absoluted odd moments (Lemma C.1)**: for odd `p`,
   `E[(f(x_{n+1}) - ĝ_n(x_{n+1}))^p] = 0` for symmetric noise while `P(|...| > 1 / 2) = 1`.
4. **Markov-style conditioning in regular sampling (Definition 4.2, Corollary 4.3)**:
   conditioning only on `σ(x_k)` (even with `M = 1`, `N = 0`, `C = 1 / 2`, and `x_{k+1}`
   independent of `x_k`) is strictly weaker than filtration-level `IsRegularSampling`
   (`DoeblinSampling.lean`) and does not yield the online convergence rate `convRateSeq`.

## Main declarations

- `Papers.arxiv_2310_07039.isolated_point_general_lacki_counterexample`
- `Papers.arxiv_2310_07039.multi_online_uniform_sup_counterexample`
- `Papers.arxiv_2310_07039.cor_online_uniform_sup_counterexample`
- `Papers.arxiv_2310_07039.odd_power_moment_prob_equiv_counterexample`
- `Papers.arxiv_2310_07039.markov_regularSampling_online_rate_counterexample`

## Source correspondence

- Theorem 3.2 (`autosam.tex:252-257`), Lemma 5.2 (`autosam.tex:580-583`), Theorem 5.3
  (`autosam.tex:654-657`): `isolated_point_general_lacki_counterexample`.
- Corollary 4.1 (`autosam.tex:479-482`), Corollary 6.3 (`autosam.tex:744-750`):
  `cor_online_uniform_sup_counterexample`, `multi_online_uniform_sup_counterexample`.
- Lemma C.1 (`autosam.tex:1459-1472`):
  `odd_power_moment_prob_equiv_counterexample`.
- Definition 4.2, Corollary 4.3 (`autosam.tex:524-555`):
  `markov_regularSampling_online_rate_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` for full details on each statement discrepancy and its
corresponding sharp repair.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2310_07039

/-! ### Helper Probability Measures and Regularity Lemmas -/

section CounterexampleHelpers

private noncomputable def errUnifMeasure : Measure ℝ :=
  volume.withDensity ((Set.Icc (-1 : ℝ) 1).indicator fun _ ↦ ENNReal.ofReal (1 / 2 : ℝ))

private lemma isProbabilityMeasure_errUnifMeasure : IsProbabilityMeasure errUnifMeasure := by
  refine ⟨?_⟩
  rw [errUnifMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private noncomputable def errUnifP : Measure (ℕ → ℝ) :=
  let _ : IsProbabilityMeasure errUnifMeasure := isProbabilityMeasure_errUnifMeasure
  Measure.infinitePi fun _ ↦ errUnifMeasure

private lemma isBoundaryNoise_errUnifP :
    IsBoundaryNoise (fun k (ω : ℕ → ℝ) ↦ ω k) errUnifP 1 1 := by
  have : IsProbabilityMeasure errUnifMeasure := isProbabilityMeasure_errUnifMeasure
  refine isBoundaryNoise_of_uniform one_pos
    (TauCeti.Probability.iIndepFun_eval_infinitePi fun _ ↦ errUnifMeasure)
    measurable_pi_apply fun k ↦ ?_
  rw [errUnifP, Measure.infinitePi_map_eval, errUnifMeasure]
  simp

private noncomputable def errRadMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)

private lemma isProbabilityMeasure_errRadMeasure : IsProbabilityMeasure errRadMeasure :=
  ⟨by simp [errRadMeasure, ENNReal.inv_two_add_inv_two]⟩

private noncomputable def errRadP : Measure (ℕ → ℝ) :=
  let _ : IsProbabilityMeasure errRadMeasure := isProbabilityMeasure_errRadMeasure
  Measure.infinitePi fun _ ↦ errRadMeasure

private lemma errRadP_prob_mem {S : Set ℝ} (hS : MeasurableSet S) (k : ℕ)
    (hxor : ((-1 : ℝ) ∈ S ∧ (1 : ℝ) ∉ S) ∨ ((-1 : ℝ) ∉ S ∧ (1 : ℝ) ∈ S)) :
    errRadP.real {ω : ℕ → ℝ | ω k ∈ S} = 1 / 2 := by
  have : IsProbabilityMeasure errRadMeasure := isProbabilityMeasure_errRadMeasure
  have hpre : {ω : ℕ → ℝ | ω k ∈ S} = (fun ω ↦ ω k) ⁻¹' S := rfl
  rw [Measure.real, hpre, ← Measure.map_apply (measurable_pi_apply k) hS, errRadP,
    Measure.infinitePi_map_eval]
  rcases hxor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [errRadMeasure, Measure.dirac_apply' _ hS, h1, h2]

private lemma isBoundaryNoise_errRadP :
    IsBoundaryNoise (fun k (ω : ℕ → ℝ) ↦ ω k) errRadP 1 1 := by
  have : IsProbabilityMeasure errRadMeasure := isProbabilityMeasure_errRadMeasure
  have hindep : iIndepFun (fun k (ω : ℕ → ℝ) ↦ ω k) errRadP :=
    TauCeti.Probability.iIndepFun_eval_infinitePi fun _ ↦ errRadMeasure
  have hmap : ∀ k, Measure.map (fun ω : ℕ → ℝ ↦ ω k) errRadP = errRadMeasure := fun k ↦
    Measure.infinitePi_map_eval (fun _ ↦ errRadMeasure) k
  have hidist : ∀ k₁ k₂, IdentDistrib (fun ω : ℕ → ℝ ↦ ω k₁) (fun ω ↦ ω k₂) errRadP errRadP :=
    fun k₁ k₂ ↦ ⟨(measurable_pi_apply k₁).aemeasurable, (measurable_pi_apply k₂).aemeasurable,
      (hmap k₁).trans (hmap k₂).symm⟩
  have hae : ∀ k, ∀ᵐ ω ∂errRadP, ω k ∈ Set.Icc (-1 : ℝ) 1 := fun k ↦ by
    rw [ae_iff]
    have hpre : {ω : ℕ → ℝ | ¬ ω k ∈ Set.Icc (-1 : ℝ) 1} =
        (fun ω : ℕ → ℝ ↦ ω k) ⁻¹' (Set.Icc (-1 : ℝ) 1)ᶜ := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply k) isClosed_Icc.measurableSet.compl, hmap k]
    simp [errRadMeasure, Measure.dirac_apply' _ isClosed_Icc.measurableSet.compl]
  have htail : ∀ k, ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (1 / 4 : ℝ) * ε ^ (1 : ℝ) < errRadP.real {ω | 1 - ε < ω k} ∧
      (1 / 4 : ℝ) * ε ^ (1 : ℝ) < errRadP.real {ω | ω k < -1 + ε} := by
    intro k ε hε
    have hp1 : errRadP.real {ω : ℕ → ℝ | 1 - ε < ω k} = 1 / 2 :=
      errRadP_prob_mem measurableSet_Ioi k
        (Or.inr ⟨fun h ↦ by simp only [Set.mem_Ioi] at h; linarith [hε.2],
          by simp only [Set.mem_Ioi]; linarith [hε.1]⟩)
    have hp2 : errRadP.real {ω : ℕ → ℝ | ω k < -1 + ε} = 1 / 2 :=
      errRadP_prob_mem measurableSet_Iio k
        (Or.inl ⟨by simp only [Set.mem_Iio]; linarith [hε.1],
          fun h ↦ by simp only [Set.mem_Iio] at h; linarith [hε.2]⟩)
    rw [Real.rpow_one, hp1, hp2]
    exact ⟨by nlinarith [hε.2], by nlinarith [hε.2]⟩
  refine ⟨⟨one_pos, hindep, hidist, hae, 1, one_pos, fun k ε hε ↦ ?_⟩,
    one_pos, 1, one_pos, 1 / 4, by norm_num, htail⟩
  have hpos : 0 < (1 / 4 : ℝ) * ε ^ (1 : ℝ) := by
    rw [Real.rpow_one]; exact mul_pos (by norm_num) hε.1
  exact ⟨hpos.trans (htail k ε hε).1, hpos.trans (htail k ε hε).2⟩

private lemma ae_radE_mem_pair (k : ℕ) : ∀ᵐ ω ∂errRadP, ω k = (-1 : ℝ) ∨ ω k = 1 := by
  have : IsProbabilityMeasure errRadMeasure := isProbabilityMeasure_errRadMeasure
  rw [ae_iff]
  have hm : MeasurableSet ({(-1 : ℝ), 1}ᶜ : Set ℝ) :=
    (measurableSet_singleton (-1) |>.union (measurableSet_singleton 1)).compl
  have hpre : {ω : ℕ → ℝ | ¬ (ω k = (-1 : ℝ) ∨ ω k = 1)} =
      (fun ω : ℕ → ℝ ↦ ω k) ⁻¹' ({(-1 : ℝ), 1}ᶜ : Set ℝ) := by
    ext ω; simp [not_or]
  rw [hpre, ← Measure.map_apply (measurable_pi_apply k) hm, errRadP, Measure.infinitePi_map_eval]
  simp [errRadMeasure, Measure.dirac_apply' _ hm]

private lemma integral_pow_errRadP_odd (n p : ℕ) (hp : Odd p) :
    ∫ ω : ℕ → ℝ, (-(ω n)) ^ p ∂errRadP = 0 := by
  have : IsProbabilityMeasure errRadMeasure := isProbabilityMeasure_errRadMeasure
  have hg : AEStronglyMeasurable (fun x : ℝ ↦ (-x) ^ p)
      (Measure.map (fun ω : ℕ → ℝ ↦ ω n) errRadP) :=
    (Measurable.pow_const measurable_neg p).aestronglyMeasurable
  have hφ : AEMeasurable (fun ω : ℕ → ℝ ↦ ω n) errRadP :=
    (measurable_pi_apply n).aemeasurable
  have hm := integral_map hφ hg
  rw [← hm, errRadP, Measure.infinitePi_map_eval, errRadMeasure]
  have hint : ∀ x : ℝ, Integrable (fun t : ℝ ↦ (-t) ^ p) ((1 / 2 : ℝ≥0∞) • Measure.dirac x) :=
    fun x ↦ (integrable_dirac (by simp)).smul_measure (by simp)
  rw [integral_add_measure (hint (-1)) (hint 1), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  have hp1 : (-(1 : ℝ)) ^ p = -1 := hp.neg_one_pow
  simp [hp1]

private lemma lipschitzWith_20_mul_add_const (a b : ℝ) (ha : |a| ≤ 20) :
    LipschitzWith 20 (fun t : ℝ ↦ a * t + b) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, show (a * x + b) - (a * y + b) = a * (x - y) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)

private lemma aemeasurable_lipschitzInterp_range {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {I : Finset ℕ} (hI : I.Nonempty) {s y : ℕ → Ω → ℝ}
    (hs : ∀ i ∈ I, AEMeasurable (s i) P) (hy : ∀ i ∈ I, AEMeasurable (y i) P)
    (L : ℝ) (x : Ω → ℝ) (hx : AEMeasurable x P) :
    AEMeasurable (fun ω ↦ lipschitzInterp I hI (fun i ↦ s i ω) (fun i ↦ y i ω) L (x ω)) P := by
  have hdist : ∀ i ∈ I, AEMeasurable (fun ω ↦ L * dist (x ω) (s i ω)) P := fun i hi ↦
    (aemeasurable_const (b := L)).mul (hx.dist (hs i hi))
  simp only [lipschitzInterp_def, lipschitzCeiling_def, lipschitzFloor_def]
  exact ((aemeasurable_finset_inf' I hI _ fun i hi ↦ (hy i hi).add (hdist i hi)).add
    (aemeasurable_finset_sup' I hI _ fun i hi ↦ (hy i hi).sub (hdist i hi))).div_const 2

private lemma measureReal_ge_of_ae_imp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B C : Set Ω} (hC : ∀ᵐ ω ∂P, ω ∈ C)
    (himp : ∀ ω, ω ∈ A → ω ∈ C → ω ∈ B) : P.real A ≤ P.real B := by
  have hsub : A ⊆ B ∪ Cᶜ := fun ω hωA ↦ by
    by_cases hωC : ω ∈ C
    · exact Or.inl (himp ω hωA hωC)
    · exact Or.inr hωC
  have hnull : P Cᶜ = 0 := ae_iff.mp hC
  calc
    P.real A ≤ P.real (B ∪ Cᶜ) := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ P.real B + P.real Cᶜ := measureReal_union_le _ _
    _ = P.real B := by simp [Measure.real, hnull]

private lemma lipschitzInterp_le_of_ceil_floor {I : Finset ℕ} (hI : I.Nonempty) {s y : ℕ → ℝ}
    {L x u l : ℝ} (hc : lipschitzCeiling I hI s y L x ≤ u)
    (hf : lipschitzFloor I hI s y L x ≤ l) :
    lipschitzInterp I hI s y L x ≤ (u + l) / 2 := by
  rw [lipschitzInterp_def]; linarith

end CounterexampleHelpers

/-! ### 1. Isolated Points in Theorem 3.2, Lemma 5.2, and Theorem 5.3 -/

section IsolatedPointErratum

private noncomputable def isoBin : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    let m := Nat.log 2 (k + 1)
    let r := (k + 1) - 2 ^ m
    (2 * (r : ℝ) + 1) / (2 ^ (m + 1) : ℝ)

private lemma isoBin_mem_Icc (k : ℕ) : isoBin k ∈ Set.Icc (0 : ℝ) 1 := by
  rcases k with _ | k
  · simp [isoBin]
  · simp only [isoBin]
    set m := Nat.log 2 (k + 1)
    have hlt : k + 1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) (k + 1)
    have hpow : 2 ^ m ≤ k + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)
    have hr : 2 * ((k + 1) - 2 ^ m) + 1 ≤ 2 ^ (m + 1) := by
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
      omega
    refine ⟨by positivity, (div_le_one (by positivity : (0 : ℝ) < 2 ^ (m + 1))).mpr ?_⟩
    exact_mod_cast hr

private noncomputable def isoSample (k : ℕ) : ℝ :=
  if k = 0 then 0 else 1 + isoBin (k - 1)

private lemma isoSample_mem (k : ℕ) : isoSample k ∈ ({(0 : ℝ)} ∪ Set.Icc 1 2 : Set ℝ) := by
  rcases k with _ | k
  · simp [isoSample]
  · right
    have hb := isoBin_mem_Icc k
    simp only [isoSample, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

private lemma isoSample_uniformlyDense :
    IsUniformlyDense (fun n ↦ isoSample '' ↑(Finset.range (2 ^ (n + 1) + 1)))
      ({(0 : ℝ)} ∪ Set.Icc 1 2) := by
  refine ⟨fun n ↦ (2 : ℝ)⁻¹ ^ (n + 1),
    fun n ↦ ⟨0, 0, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.succ_pos _)), rfl⟩,
    fun n ↦ by positivity,
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1), fun n x hx ↦ ?_⟩
  rcases hx with rfl | hx
  · have h0 : dist (isoSample 0) (0 : ℝ) ∈
        (fun s ↦ dist s 0) '' (isoSample '' ↑(Finset.range (2 ^ (n + 1) + 1))) :=
      ⟨0, ⟨0, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.succ_pos _)), rfl⟩, rfl⟩
    refine (csInf_le ⟨0, fun _ h ↦ by rcases h with ⟨_, _, rfl⟩; exact dist_nonneg⟩ h0).trans ?_
    simp [isoSample]
  · set y : ℝ := x - 1
    set N : ℕ := 2 ^ n
    have hN_pos : 0 < N := pow_pos (by decide) n
    set j : ℕ := min (Nat.floor (y * N)) (N - 1)
    have hj_lt : j < N := by dsimp [j]; omega
    set m : ℕ := N + j
    have hm_lt : m < 2 ^ (n + 1) := by dsimp [m, N]; rw [pow_succ']; omega
    have hlog : Nat.log 2 m = n := le_antisymm
      (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by simpa [pow_succ'] using hm_lt)))
      (Nat.le_log_of_pow_le (by decide) (by dsimp [m, N]; omega))
    have hiso : isoSample (m + 1) = 1 + (2 * (j : ℝ) + 1) / (2 ^ (n + 1) : ℝ) := by
      simp only [isoSample, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      simp only [isoBin, show (m - 1) + 1 = m by omega, hlog,
        show m - 2 ^ n = j by dsimp [m, N]; omega]
    have hdist_le : dist (isoSample (m + 1)) x ≤ (2 : ℝ)⁻¹ ^ (n + 1) := by
      rw [hiso, Real.dist_eq, show 1 + (2 * (j : ℝ) + 1) / (2 ^ (n + 1) : ℝ) - x =
          (2 * (j : ℝ) + 1) / (2 ^ (n + 1) : ℝ) - y by dsimp [y]; ring, abs_le]
      have hden : (0 : ℝ) < 2 ^ (n + 1) := by positivity
      have hj_fl : (j : ℝ) ≤ y * N := (Nat.cast_le.mpr (min_le_left _ _)).trans
        (Nat.floor_le (mul_nonneg (by linarith [hx.1]) (Nat.cast_nonneg N)))
      have hy_le : y * N ≤ (j : ℝ) + 1 := by
        by_cases hfl : Nat.floor (y * N) ≤ N - 1
        · rw [show j = Nat.floor (y * N) from min_eq_left hfl]
          exact (Nat.lt_floor_add_one _).le
        · rw [show j = N - 1 from min_eq_right (le_of_not_ge hfl),
            Nat.cast_sub hN_pos, Nat.cast_one]
          linarith [mul_le_of_le_one_left (Nat.cast_nonneg N) (by linarith [hx.2] : y ≤ 1)]
      have hpow : (2 : ℝ) ^ (n + 1) = 2 * (N : ℝ) := by simp [N, pow_succ']
      rw [inv_pow, ← one_div]
      constructor <;> {
        rw [← sub_nonneg]; field_simp [hden.ne']; rw [hpow]
        nlinarith [show (0 : ℝ) < N from by positivity]
      }
    have hmem : dist (isoSample (m + 1)) x ∈
        (fun s ↦ dist s x) '' (isoSample '' ↑(Finset.range (2 ^ (n + 1) + 1))) :=
      ⟨isoSample (m + 1), ⟨m + 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), rfl⟩, rfl⟩
    exact (csInf_le ⟨0, fun _ h ↦ by rcases h with ⟨_, _, rfl⟩; exact dist_nonneg⟩ hmem).trans
      hdist_le

/-- On the compact set `𝓧 = {0} ∪ [1, 2]` with continuous uniform noise on `[-1, 1]`,
`L* = L = 2`, and nested uniformly dense grid `I n ↦ isoSample '' I n`, compactness,
`IsBoundaryNoise`, `IsGeneralNoise`, nested sampling, and `IsUniformlyDense` all hold while
standard `lipschitzInterp`, `lackiLipConst`, and adaptive LACKI fail to converge in probability
because `{0}` is an isolated point of `𝓧`. -/
theorem isolated_point_general_lacki_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (e : ℕ → Ω → ℝ)
      (s : ℕ → ℝ) (I : ℕ → Finset ℕ) (hI : ∀ n, (I n).Nonempty),
      let 𝓧 : Set ℝ := {0} ∪ Set.Icc 1 2
      let f : ℝ → ℝ := fun x ↦ if x = 0 then 2 else 0
      IsCompact 𝓧 ∧
      IsBoundaryNoise e P 1 1 ∧
      IsGeneralNoise e P 1 ∧
      (∀ n, ∀ i ∈ I n, s i ∈ 𝓧) ∧
      (∀ n, I n ⊆ I (n + 1)) ∧
      IsUniformlyDense (fun n ↦ s '' ↑(I n)) 𝓧 ∧
      bestLipschitzOn f 𝓧 = 2 ∧
      ¬ Tendsto (fun n ↦ P.real {ω | 1 / 4 < sSup ((fun x ↦
        |lipschitzInterp (I n) (hI n) s (fun i ↦ f (s i) + e i ω) 2 x - f x|) '' 𝓧)})
        atTop (𝓝 0) ∧
      ¬ Tendsto (fun n ↦ P.real {ω | 1 <
        |lackiLipConst (I n) s (fun i ↦ f (s i) + e i ω) 2 - 2|}) atTop (𝓝 0) ∧
      ¬ Tendsto (fun n ↦ P.real {ω | 1 / 4 < sSup ((fun x ↦
        |lipschitzInterp (I n) (hI n) s (fun i ↦ f (s i) + e i ω)
          (lackiLipConst (I n) s (fun i ↦ f (s i) + e i ω) 2) x - f x|) '' 𝓧)})
        atTop (𝓝 0) := by
  have : IsProbabilityMeasure errUnifMeasure := isProbabilityMeasure_errUnifMeasure
  let P : Measure (ℕ → ℝ) := errUnifP
  let e : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  let I : ℕ → Finset ℕ := fun n ↦ Finset.range (2 ^ (n + 1) + 1)
  have hI : ∀ n, (I n).Nonempty := fun n ↦ ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  refine ⟨ℕ → ℝ, inferInstance, P, e, isoSample, I, hI, ?_⟩
  intro 𝓧 f
  have hcomp : IsCompact 𝓧 := isCompact_singleton.union isCompact_Icc
  have hbnd : IsBoundaryNoise e P 1 1 := isBoundaryNoise_errUnifP
  have hgen : IsGeneralNoise e P 1 := hbnd.isGeneralNoise
  have : IsProbabilityMeasure P := hgen.isProbabilityMeasure
  have hLip2 : LipschitzOnWith (2 : ℝ≥0) f 𝓧 := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [Real.dist_eq, Real.dist_eq]
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · simp
    · have hy0 : y ≠ 0 := by linarith [hy.1]
      simp only [f, ↓reduceIte, hy0, sub_zero, NNReal.coe_ofNat]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_neg (by linarith [hy.1])]
      linarith [hy.1]
    · have hx0 : x ≠ 0 := by linarith [hx.1]
      simp only [f, ↓reduceIte, hx0, zero_sub, abs_neg, NNReal.coe_ofNat]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by linarith [hx.1])]
      linarith [hx.1]
    · simp [f, show x ≠ 0 by linarith [hx.1], show y ≠ 0 by linarith [hy.1]]
  have hLstar : bestLipschitzOn f 𝓧 = 2 := by
    refine le_antisymm (bestLipschitzOn_le (by norm_num) fun x hx y hy ↦ by
      simpa [Real.dist_eq] using hLip2.dist_le_mul x hx y hy) ?_
    have h01 := abs_sub_le_bestLipschitzOn_mul hLip2 (Or.inl rfl)
      (Or.inr ⟨le_rfl, by norm_num⟩ : (1 : ℝ) ∈ 𝓧)
    simpa [f] using h01
  have hprob_pos : 0 < P.real {ω | e 0 ω < -(1 / 2 : ℝ)} := by
    obtain ⟨epsbar, heps, hpos⟩ := hgen.2.2.2.2
    have hε_pos : 0 < min (1 / 2 : ℝ) (epsbar / 2) := lt_min (by norm_num) (half_pos heps)
    have hlt := (hpos 0 (min (1 / 2 : ℝ) (epsbar / 2))
      ⟨hε_pos, (min_le_right _ _).trans_lt (half_lt_self heps)⟩).2
    refine hlt.trans_le (measureReal_mono (fun ω (hω : e 0 ω < -1 + min (1 / 2) (epsbar / 2)) ↦ ?_)
      (measure_ne_top P _))
    change e 0 ω < -(1 / 2 : ℝ)
    linarith [min_le_left (1 / 2 : ℝ) (epsbar / 2)]
  let p₀ : ℝ := P.real {ω | e 0 ω < -(1 / 2 : ℝ)}
  have hnot_lim : ∀ {g : ℕ → ℝ}, (∀ n, p₀ ≤ g n) → ¬ Tendsto g atTop (𝓝 0) := fun hg hlim ↦ by
    have : p₀ ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hg)
    linarith
  have hf_cont : ContinuousOn f 𝓧 := hLip2.continuousOn
  have hpt_fail : ∀ n ω, e 0 ω < -(1 / 2 : ℝ) → (∀ i ∈ I n, e i ω ∈ Set.Icc (-1 : ℝ) 1) →
      1 / 4 < sSup ((fun x ↦
        |lipschitzInterp (I n) (hI n) isoSample (fun i ↦ f (isoSample i) + e i ω) 2 x - f x|)
        '' 𝓧) ∧
      1 < |lackiLipConst (I n) isoSample (fun i ↦ f (isoSample i) + e i ω) 2 - 2| ∧
      1 / 4 < sSup ((fun x ↦
        |lipschitzInterp (I n) (hI n) isoSample (fun i ↦ f (isoSample i) + e i ω)
          (lackiLipConst (I n) isoSample (fun i ↦ f (isoSample i) + e i ω) 2) x - f x|)
        '' 𝓧) := by
    intro n ω he0 he_in
    let y : ℕ → ℝ := fun i ↦ f (isoSample i) + e i ω
    have h0I : 0 ∈ I n := Finset.mem_range.mpr (Nat.succ_pos _)
    have hiso0 : isoSample 0 = 0 := by simp [isoSample]
    have hge1 : ∀ i, i ≠ 0 → 1 ≤ isoSample i := fun i hi ↦ by
      simp only [isoSample, hi, ↓reduceIte]; linarith [(isoBin_mem_Icc (i - 1)).1]
    have hf_ge1 : ∀ i, i ≠ 0 → f (isoSample i) = 0 := fun i hi ↦
      ite_eq_right_iff.mpr fun h ↦ by linarith [hge1 i hi]
    have hf0 : f 0 = 2 := by simp [f]
    have hsup_ge : ∀ {L₀ : ℝ}, 0 ≤ L₀ → 1 / 4 < sSup ((fun x ↦
        |lipschitzInterp (I n) (hI n) isoSample y L₀ x - f x|) '' 𝓧) := fun {L₀} hL₀ ↦ by
      have hceil_le : lipschitzCeiling (I n) (hI n) isoSample y L₀ 0 < 3 / 2 := by
        have hle := Finset.inf'_le (fun i ↦ y i + L₀ * dist (0 : ℝ) (isoSample i)) h0I
        rw [lipschitzCeiling_def]
        dsimp [y] at hle ⊢
        rw [hiso0, dist_self, mul_zero, add_zero, hf0] at hle
        linarith
      have hfloor_le : lipschitzFloor (I n) (hI n) isoSample y L₀ 0 < 3 / 2 := by
        rw [lipschitzFloor_def, Finset.sup'_lt_iff]
        intro i hi
        by_cases hi0 : i = 0
        · subst hi0; dsimp [y]; rw [hiso0, dist_self, mul_zero, sub_zero, hf0]; linarith
        · dsimp [y]; rw [hf_ge1 i hi0, zero_add]
          linarith [(he_in i hi).2, mul_nonneg hL₀ (dist_nonneg (x := (0 : ℝ)) (y := isoSample i))]
      have hlt : lipschitzInterp (I n) (hI n) isoSample y L₀ 0 < 3 / 2 := by
        rw [lipschitzInterp_def]; linarith
      have h0abs : 1 / 2 < |lipschitzInterp (I n) (hI n) isoSample y L₀ 0 - f 0| := by
        rw [hf0, abs_of_neg (by linarith)]; linarith
      have hbdd : BddAbove ((fun x ↦
          |lipschitzInterp (I n) (hI n) isoSample y L₀ x - f x|) '' 𝓧) :=
        (hcomp.image_of_continuousOn (((lipschitzInterp_lipschitzWith (I n) (hI n)
          isoSample y hL₀).continuous.continuousOn).sub hf_cont).abs).bddAbove
      exact (by linarith : (1 / 4 : ℝ) < 1 / 2).trans
        (h0abs.trans_le (le_csSup hbdd ⟨0, Or.inl rfl, rfl⟩))
    have hLn_le : lackiLipConst (I n) isoSample y 2 ≤ 1 / 2 := by
      rw [lackiLipConst_def]
      dsimp only
      split_ifs with hU
      · refine max_le (by norm_num) (Finset.sup'_le hU _ fun q hq ↦ ?_)
        have hq' := Finset.mem_filter.mp hq
        have hq1 : q.1 ∈ I n := (Finset.mem_product.mp hq'.1).1
        have hq2 : q.2 ∈ I n := (Finset.mem_product.mp hq'.1).2
        have hd_pos : 0 < dist (isoSample q.1) (isoSample q.2) := hq'.2
        refine (div_le_iff₀ hd_pos).mpr ?_
        have hpair_bd : ∀ a b : ℕ, a ∈ I n → b ∈ I n → a = 0 → b ≠ 0 →
            1 ≤ dist (isoSample a) (isoSample b) ∧ |y a - y b| ≤ 5 / 2 := fun a b ha hb ha0 hb0 ↦ by
          subst ha0
          have hgb : 1 ≤ isoSample b := hge1 b hb0
          refine ⟨?_, ?_⟩
          · rw [hiso0, Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by linarith)]
            exact hgb
          · dsimp [y]
            rw [hiso0, hf0, hf_ge1 b hb0, zero_add, abs_le]
            constructor <;>
              linarith [(he_in 0 ha).1, (he_in 0 ha).2, (he_in b hb).1, (he_in b hb).2]
        by_cases h1 : q.1 = 0 <;> by_cases h2 : q.2 = 0
        · exfalso; rw [h1, h2, dist_self] at hd_pos; exact lt_irrefl _ hd_pos
        · obtain ⟨hge, hy⟩ := hpair_bd q.1 q.2 hq1 hq2 h1 h2; linarith
        · obtain ⟨hge, hy⟩ := hpair_bd q.2 q.1 hq2 hq1 h2 h1
          rw [dist_comm] at hge; rw [abs_sub_comm] at hy; linarith
        · have hy_diff : |y q.1 - y q.2| ≤ 2 := by
            dsimp [y]; rw [hf_ge1 q.1 h1, hf_ge1 q.2 h2, zero_add, zero_add, abs_le]
            constructor <;> linarith [(he_in q.1 hq1).1, (he_in q.1 hq1).2,
              (he_in q.2 hq2).1, (he_in q.2 hq2).2]
          linarith [hd_pos]
      · norm_num
    have hLn_nn : 0 ≤ lackiLipConst (I n) isoSample y 2 := lackiLipConst_nonneg _ _ _ _
    have hLn_abs : 1 < |lackiLipConst (I n) isoSample y 2 - 2| := by
      rw [abs_of_neg (by linarith)]; linarith
    exact ⟨hsup_ge (by norm_num), hLn_abs, hsup_ge hLn_nn⟩
  have hmeasure_ge : ∀ {S : ℕ → Set (ℕ → ℝ)},
      (∀ n ω, e 0 ω < -(1 / 2 : ℝ) → (∀ i ∈ I n, e i ω ∈ Set.Icc (-1 : ℝ) 1) → ω ∈ S n) →
      ∀ n, p₀ ≤ P.real (S n) := fun {S} hS n ↦
    measureReal_ge_of_ae_imp (A := {ω | e 0 ω < -(1 / 2 : ℝ)}) (B := S n)
      (C := {ω | ∀ i ∈ I n, e i ω ∈ Set.Icc (-1 : ℝ) 1})
      ((Filter.eventually_all_finset (I n)).mpr fun i _ ↦ hgen.2.2.2.1 i)
      (fun ω h1 h2 ↦ hS n ω h1 h2)
  refine ⟨hcomp, hbnd, hgen, fun _ i _ ↦ isoSample_mem i,
    fun n i hi ↦ Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le
      (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_succ (n + 1)); omega)),
    isoSample_uniformlyDense, hLstar,
    hnot_lim (hmeasure_ge fun n ω h1 h2 ↦ (hpt_fail n ω h1 h2).1),
    hnot_lim (hmeasure_ge fun n ω h1 h2 ↦ (hpt_fail n ω h1 h2).2.1),
    hnot_lim (hmeasure_ge fun n ω h1 h2 ↦ (hpt_fail n ω h1 h2).2.2)⟩

end IsolatedPointErratum

/-! ### 2. Quantifier Order in Corollary 4.1 and Corollary 6.3 -/

section OnlineSupOrderErratum

private noncomputable def detCounterFn (n : ℕ) (t : ℝ) : ℝ :=
  max (2 ^ (-(n : ℤ)) : ℝ) (min 11 (max (2 * t) (1 + 20 * (t - 1 / 2))))

private lemma detCounterFn_lipschitzWith (n : ℕ) : LipschitzWith 20 (detCounterFn n) := by
  have h1 := lipschitzWith_20_mul_add_const 2 0 (by norm_num)
  have h2 := lipschitzWith_20_mul_add_const 20 (1 - 20 * (1 / 2)) (by norm_num)
  rw [show detCounterFn n = fun t ↦
      max (2 ^ (-(n : ℤ)) : ℝ) (min 11 (max (2 * t + 0) (20 * t + (1 - 20 * (1 / 2))))) by
    ext t; simp only [detCounterFn]; ring_nf]
  exact (((h1.max h2).const_min 11).const_max _).weaken (by norm_num)

private lemma abs_detCounterFn_le (n : ℕ) (t : ℝ) : |detCounterFn n t| ≤ 11 := by
  have hpow0 : (0 : ℝ) ≤ 2 ^ (-(n : ℤ)) := by positivity
  have hpow1 : (2 ^ (-(n : ℤ)) : ℝ) ≤ 11 :=
    (zpow_le_one_of_nonpos₀ (by norm_num) (by omega)).trans (by norm_num)
  dsimp [detCounterFn]
  rw [abs_of_nonneg (hpow0.trans (le_max_left _ _))]
  exact max_le hpow1 (min_le_left _ _)

private lemma detCounterFn_one (n : ℕ) : detCounterFn n 1 = 11 := by
  have hpow1 : (2 ^ (-(n : ℤ)) : ℝ) ≤ 11 :=
    (zpow_le_one_of_nonpos₀ (by norm_num) (by omega)).trans (by norm_num)
  dsimp [detCounterFn]
  have hmax : max (2 * (1 : ℝ)) (1 + 20 * (1 - 1 / 2)) = 11 := by norm_num
  rw [hmax, min_self, max_eq_right hpow1]

private lemma detCounterFn_orbit (n : ℕ) :
    ∀ k ≤ n,
      Nat.rec (motive := fun _ ↦ ℝ) (detCounterFn n 0) (fun _ yk ↦ detCounterFn n yk) k =
        (2 : ℝ) ^ (-((n - k : ℕ) : ℤ)) := by
  intro k hk
  have hpow0 : (0 : ℝ) ≤ 2 ^ (-(n : ℤ)) := by positivity
  have hzero : detCounterFn n 0 = 2 ^ (-(n : ℤ)) := by
    dsimp [detCounterFn]
    have h1 : max (2 * (0 : ℝ)) (1 + 20 * (0 - 1 / 2)) = 0 := by norm_num
    rw [h1, min_eq_right (by norm_num)]
    exact max_eq_left hpow0
  have hstep : ∀ t : ℝ, (2 ^ (-(n : ℤ)) : ℝ) ≤ t → t ≤ 1 / 2 → detCounterFn n t = 2 * t := by
    intro t ht0 ht1
    dsimp [detCounterFn]
    have h1 : 1 + 20 * (t - 1 / 2) ≤ 2 * t := by linarith
    rw [max_eq_left h1, min_eq_right (by linarith)]
    exact max_eq_right (by linarith)
  induction k with
  | zero => simpa [Nat.sub_zero] using hzero
  | succ k ih =>
    have hk_val := ih (by omega)
    change detCounterFn n
        (Nat.rec (motive := fun _ ↦ ℝ) (detCounterFn n 0) (fun _ yk ↦ detCounterFn n yk) k) =
      (2 : ℝ) ^ (-((n - (k + 1) : ℕ) : ℤ))
    rw [hk_val, hstep _ (zpow_le_zpow_right₀ (by norm_num) (by omega))
      ((zpow_le_zpow_right₀ (by norm_num) (by omega : -((n - k : ℕ) : ℤ) ≤ -1)).trans_eq
        (by norm_num))]
    have hexp : -((n - (k + 1) : ℕ) : ℤ) = (-((n - k : ℕ) : ℤ)) + 1 := by omega
    rw [hexp, zpow_add₀ (by norm_num), zpow_one, mul_comm]

/-- In the deterministic-state noisy-observation multi-dimensional online setting (`l = 1`) with
`L* = L = 20`, `M* = 11`, trivial compact control set `{0}`, and continuous uniform noise on
`[-1, 1]`, for every `n ≥ 1` there exists a `20`-Lipschitz function `f` bounded by `11` whose
expected online prediction error at step `n + 1` is at least `9`, refuting uniform-over-`f`
convergence when the supremum over `f` is inside the limit `n → ∞`. -/
theorem multi_online_uniform_sup_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (e : ℕ → Ω → Fin 1 → ℝ),
      IsMultiNoise e P (fun _ ↦ 1) ∧
      ∀ n : ℕ, 1 ≤ n →
        ∃ f : ℝ → ℝ, LipschitzWith 20 f ∧ (∀ t, |f t| ≤ 11) ∧
          let x : ℕ → ℝ := Nat.rec 0 fun _ xk ↦ f xk
          9 ≤ ∫ ω, ∑ j : Fin 1,
            |f (x (n + 1)) - multiLipschitzInterp (Finset.range (n + 1))
              ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ x
              (fun i _ ↦ f (x i) + e i ω (0 : Fin 1)) 20 (x (n + 1)) j| ∂P := by
  have : IsProbabilityMeasure errUnifMeasure := isProbabilityMeasure_errUnifMeasure
  let P : Measure (ℕ → ℝ) := errUnifP
  let e : ℕ → (ℕ → ℝ) → Fin 1 → ℝ := fun k ω _ ↦ ω k
  have hnoise_gen := isBoundaryNoise_errUnifP.isGeneralNoise
  have : IsProbabilityMeasure P := hnoise_gen.isProbabilityMeasure
  have hmulti : IsMultiNoise e P (fun _ ↦ 1) :=
    ⟨fun _ ↦ one_pos, hnoise_gen.2.1.comp (fun _ x _ ↦ x)
      fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_id,
      fun k₁ k₂ ↦ (hnoise_gen.2.2.1 k₁ k₂).comp (measurable_pi_iff.mpr fun _ ↦ measurable_id),
      fun k _ ↦ hnoise_gen.2.2.2.1 k, fun _ ↦ hnoise_gen.2.2.2.2⟩
  refine ⟨ℕ → ℝ, inferInstance, P, e, hmulti, fun n hn ↦ ?_⟩
  refine ⟨detCounterFn n, detCounterFn_lipschitzWith n, abs_detCounterFn_le n, ?_⟩
  intro x
  have hI : (Finset.range (n + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  have hx_eq : ∀ k, x (k + 1) =
      Nat.rec (motive := fun _ ↦ ℝ) (detCounterFn n 0) (fun _ yk ↦ detCounterFn n yk) k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (detCounterFn n) ih
  have horb := detCounterFn_orbit n
  have hxn1 : x (n + 1) = 1 := by rw [hx_eq n, horb n le_rfl, Nat.sub_self]; simp
  have hxn : x n = 1 / 2 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [hm, hx_eq m, horb m (by omega), show n - m = 1 by omega]; norm_num
  have hxi_le : ∀ i ∈ Finset.range (n + 1), x i ∈ Set.Icc (0 : ℝ) (1 / 2) ∧
      detCounterFn n (x i) ≤ 1 := by
    intro i hi
    rcases i with _ | m
    · refine ⟨⟨by simp [x], by simp [x]⟩, ?_⟩
      change x (0 + 1) ≤ 1; rw [hx_eq 0, horb 0 (Nat.zero_le n)]
      exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    · have hm_lt : m < n := by have := Finset.mem_range.mp hi; omega
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hx_eq m, horb m hm_lt.le]; positivity
      · rw [hx_eq m, horb m hm_lt.le]
        exact (zpow_le_zpow_right₀ (by norm_num) (by omega : -((n - m : ℕ) : ℤ) ≤ -1)).trans_eq
          (by norm_num)
      · change x ((m + 1) + 1) ≤ 1; rw [hx_eq (m + 1), horb (m + 1) (by omega)]
        exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hae_I : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range (n + 1), e i ω 0 ∈ Set.Icc (-1 : ℝ) 1 :=
    (Filter.eventually_all_finset (Finset.range (n + 1))).mpr fun i _ ↦ hnoise_gen.2.2.2.1 i
  let Z : (ℕ → ℝ) → ℝ := fun ω ↦ ∑ j : Fin 1,
    |detCounterFn n (x (n + 1)) - multiLipschitzInterp (Finset.range (n + 1)) hI x
      (fun i _ ↦ detCounterFn n (x i) + e i ω (0 : Fin 1)) 20 (x (n + 1)) j|
  have hae_err : ∀ᵐ ω ∂P, 9 ≤ Z ω := by
    filter_upwards [hae_I] with ω hω
    let y : ℕ → ℝ := fun i ↦ detCounterFn n (x i) + e i ω 0
    have hceil : lipschitzCeiling (Finset.range (n + 1)) hI x y 20 (x (n + 1)) ≤ 12 := by
      have hnI : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
      rw [lipschitzCeiling_def]
      refine (Finset.inf'_le (fun i ↦ y i + 20 * dist (x (n + 1)) (x i)) hnI).trans ?_
      have hdist : dist (x (n + 1)) (x n) = 1 / 2 := by
        rw [hxn1, hxn, Real.dist_eq, abs_of_pos (by norm_num)]; norm_num
      have hfn_val : detCounterFn n (x n) = 1 := by change x (n + 1) = 1; exact hxn1
      dsimp [y]; rw [hdist, hfn_val]; linarith [(hω n hnI).2]
    have hfloor : lipschitzFloor (Finset.range (n + 1)) hI x y 20 (x (n + 1)) ≤ -8 := by
      rw [lipschitzFloor_def, Finset.sup'_le_iff]
      intro i hi
      obtain ⟨hxi, hfi⟩ := hxi_le i hi
      have hdist : 1 / 2 ≤ dist (x (n + 1)) (x i) := by
        rw [hxn1, Real.dist_eq, abs_of_nonneg (by linarith [hxi.2])]; linarith [hxi.2]
      dsimp [y]; linarith [(hω i hi).2]
    have hinterp := lipschitzInterp_le_of_ceil_floor hI hceil hfloor
    have hfx : detCounterFn n (x (n + 1)) = 11 := by rw [hxn1]; exact detCounterFn_one n
    dsimp [Z]
    rw [Fin.sum_univ_one, multiLipschitzInterp_apply, hfx, abs_of_nonneg (by linarith)]
    linarith
  have hZ_aem : AEMeasurable Z P := by
    have hterm : AEMeasurable (fun ω : ℕ → ℝ ↦ |detCounterFn n (x (n + 1)) -
        lipschitzInterp (Finset.range (n + 1)) hI x
          (fun i ↦ detCounterFn n (x i) + e i ω 0) 20 (x (n + 1))|) P :=
      continuous_abs.measurable.comp_aemeasurable ((aemeasurable_const (b := _)).sub
        (aemeasurable_lipschitzInterp_range hI (fun _ _ ↦ aemeasurable_const (b := _))
          (fun i _ ↦ (aemeasurable_const (b := _)).add (measurable_pi_apply i).aemeasurable)
          20 _ (aemeasurable_const (b := _))))
    refine hterm.congr (ae_of_all _ fun ω ↦ ?_)
    dsimp [Z]; rw [Fin.sum_univ_one, multiLipschitzInterp_apply]
  have hZ_int : Integrable Z P := by
    refine Integrable.mono' (integrable_const 41) hZ_aem.aestronglyMeasurable ?_
    filter_upwards [hae_I] with ω hω
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    have hlip := fun u (_ : u ∈ Set.Icc (0 : ℝ) 1) v (_ : v ∈ Set.Icc (0 : ℝ) 1) ↦ by
      simpa [Real.dist_eq] using (detCounterFn_lipschitzWith n).dist_le_mul u v
    have hsub := abs_lipschitzInterp_sub_le_const (Finset.range (n + 1)) hI
      (𝓧 := Set.Icc (0 : ℝ) 1) (D := 1) hlip (by norm_num) le_rfl
      (fun i hi ↦ abs_le.mpr (hω i hi))
      (fun i hi ↦ ⟨(hxi_le i hi).1.1, (hxi_le i hi).1.2.trans (by norm_num)⟩)
      (fun u hu v hv ↦ by
        rw [Real.dist_eq, abs_le]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2])
      (show x (n + 1) ∈ Set.Icc (0 : ℝ) 1 by rw [hxn1]; simp)
    rw [Fin.sum_univ_one, multiLipschitzInterp_apply, abs_sub_comm]; linarith
  have hle : (9 : ℝ) ≤ ∫ ω, Z ω ∂P := by
    simpa using integral_mono_ae (integrable_const 9) hZ_int hae_err
  exact hle

private noncomputable def stochCounterFn (n : ℕ) (t : ℝ) : ℝ :=
  max (2 ^ (-(n : ℤ)) : ℝ)
    (min 11 (max (min (2 * (t + 1)) (-2 * t))
      (max (2 * (t - 1)) (1 + 20 * (t - 3 / 2)))))

private lemma stochCounterFn_lipschitzWith (n : ℕ) : LipschitzWith 20 (stochCounterFn n) := by
  have hA := lipschitzWith_20_mul_add_const 2 2 (by norm_num)
  have hB := lipschitzWith_20_mul_add_const (-2) 0 (by norm_num)
  have hC := lipschitzWith_20_mul_add_const 2 (-2) (by norm_num)
  have hD := lipschitzWith_20_mul_add_const 20 (1 - 20 * (3 / 2)) (by norm_num)
  rw [show stochCounterFn n = fun t ↦ max (2 ^ (-(n : ℤ)) : ℝ)
      (min 11 (max (min (2 * t + 2) ((-2) * t + 0))
        (max (2 * t + (-2)) (20 * t + (1 - 20 * (3 / 2)))))) by
    ext t; simp only [stochCounterFn]; ring_nf]
  exact ((((hA.min hB).max (hC.max hD)).const_min 11).const_max _).weaken (by norm_num)

private lemma abs_stochCounterFn_le (n : ℕ) (t : ℝ) : |stochCounterFn n t| ≤ 11 := by
  have hpow0 : (0 : ℝ) ≤ 2 ^ (-(n : ℤ)) := by positivity
  have hpow1 : (2 ^ (-(n : ℤ)) : ℝ) ≤ 11 :=
    (zpow_le_one_of_nonpos₀ (by norm_num) (by omega)).trans (by norm_num)
  dsimp [stochCounterFn]
  rw [abs_of_nonneg (hpow0.trans (le_max_left _ _))]
  exact max_le hpow1 (min_le_left _ _)

private lemma stochCounterFn_vals (n : ℕ) (hn : 1 ≤ n) :
    stochCounterFn n 0 = 2 ^ (-(n : ℤ)) ∧
    (∀ t ∈ Set.Icc (-1 + (2 ^ (-(n : ℤ)) : ℝ)) (-1 / 2), stochCounterFn n t = 2 * (t + 1)) ∧
    (∀ t ∈ Set.Icc (1 + (2 ^ (-(n : ℤ)) : ℝ)) (3 / 2), stochCounterFn n t = 2 * (t - 1)) ∧
    stochCounterFn n 2 = 11 := by
  have hpow0 : (0 : ℝ) ≤ 2 ^ (-(n : ℤ)) := by positivity
  have hpow_11 : (2 ^ (-(n : ℤ)) : ℝ) ≤ 11 :=
    (zpow_le_one_of_nonpos₀ (by norm_num) (by omega)).trans (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [stochCounterFn]
    have h1 : min (2 * ((0 : ℝ) + 1)) (-2 * 0) = 0 := by norm_num
    have h2 : max (2 * ((0 : ℝ) - 1)) (1 + 20 * (0 - 3 / 2)) = -2 := by norm_num
    have h3 : max (min (2 * ((0 : ℝ) + 1)) (-2 * 0))
        (max (2 * ((0 : ℝ) - 1)) (1 + 20 * (0 - 3 / 2))) = 0 := by rw [h1, h2]; norm_num
    have h4 : min (11 : ℝ) (max (min (2 * ((0 : ℝ) + 1)) (-2 * 0))
        (max (2 * ((0 : ℝ) - 1)) (1 + 20 * (0 - 3 / 2)))) = 0 := by rw [h3]; norm_num
    rw [h4, max_eq_left hpow0]
  · intro t ht
    dsimp [stochCounterFn]
    have h1 : min (2 * (t + 1)) (-2 * t) = 2 * (t + 1) := min_eq_left (by linarith [ht.2])
    have h2 : max (2 * (t - 1)) (1 + 20 * (t - 3 / 2)) ≤ 2 * (t + 1) :=
      max_le (by linarith) (by linarith [ht.2])
    have h3 : max (min (2 * (t + 1)) (-2 * t))
        (max (2 * (t - 1)) (1 + 20 * (t - 3 / 2))) = 2 * (t + 1) := by
      rw [h1]; exact max_eq_left h2
    have h4 : min (11 : ℝ) (max (min (2 * (t + 1)) (-2 * t))
        (max (2 * (t - 1)) (1 + 20 * (t - 3 / 2)))) = 2 * (t + 1) := by
      rw [h3]; exact min_eq_right (by linarith [ht.2])
    rw [h4]; exact max_eq_right (by linarith [ht.1, hpow0])
  · intro t ht
    dsimp [stochCounterFn]
    have h1 : max (2 * (t - 1)) (1 + 20 * (t - 3 / 2)) = 2 * (t - 1) :=
      max_eq_left (by linarith [ht.2])
    have h2 : min (2 * (t + 1)) (-2 * t) ≤ 2 * (t - 1) :=
      (min_le_right _ _).trans (by linarith [ht.1, hpow0])
    have h3 : max (min (2 * (t + 1)) (-2 * t))
        (max (2 * (t - 1)) (1 + 20 * (t - 3 / 2))) = 2 * (t - 1) := by
      rw [h1]; exact max_eq_right h2
    have h4 : min (11 : ℝ) (max (min (2 * (t + 1)) (-2 * t))
        (max (2 * (t - 1)) (1 + 20 * (t - 3 / 2)))) = 2 * (t - 1) := by
      rw [h3]; exact min_eq_right (by linarith [ht.2])
    rw [h4]; exact max_eq_right (by linarith [ht.1, hpow0])
  · dsimp [stochCounterFn]
    have h1 : max (min (2 * ((2 : ℝ) + 1)) (-2 * 2))
        (max (2 * ((2 : ℝ) - 1)) (1 + 20 * (2 - 3 / 2))) = 11 := by norm_num
    have h2 : min (11 : ℝ) (max (min (2 * ((2 : ℝ) + 1)) (-2 * 2))
        (max (2 * ((2 : ℝ) - 1)) (1 + 20 * (2 - 3 / 2)))) = 11 := by rw [h1]; norm_num
    rw [h2, max_eq_right hpow_11]

/-- In the stochastic NARX setting `y_k = g(x_k) + e_k`, `x_{k+1} = y_k` with `L* = L = 20`,
`M* = 11`, trivial compact control set `{0}`, and i.i.d. symmetric Rademacher `±1` noise
(satisfying `IsBoundaryNoise` and `IsGeneralNoise`), for every `n ≥ 1` and `p ≥ 1`, there exists
a `20`-Lipschitz function `g` bounded by `11` with `9 / 4 ≤ E[|g(x_{n+1}) - f̂_n(x_{n+1})|^p]`,
refuting uniform-over-`g` convergence when the supremum over `g` is inside the limit `n → ∞`. -/
theorem cor_online_uniform_sup_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (e : ℕ → Ω → ℝ),
      IsBoundaryNoise e P 1 1 ∧ IsGeneralNoise e P 1 ∧
      ∀ n p : ℕ, 1 ≤ n → 1 ≤ p →
        ∃ g : ℝ → ℝ, LipschitzWith 20 g ∧ (∀ t, |g t| ≤ 11) ∧
          let x : ℕ → Ω → ℝ := Nat.rec (fun _ ↦ 0) fun k xk ω ↦ g (xk ω) + e k ω
          9 / 4 ≤ ∫ ω, |g (x (n + 1) ω) - lipschitzInterp (Finset.range (n + 1))
            ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ (fun i ↦ x i ω)
            (fun i ↦ g (x i ω) + e i ω) 20 (x (n + 1) ω)| ^ p ∂P := by
  have : IsProbabilityMeasure errRadMeasure := isProbabilityMeasure_errRadMeasure
  let P : Measure (ℕ → ℝ) := errRadP
  let e : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  have hbnd : IsBoundaryNoise e P 1 1 := isBoundaryNoise_errRadP
  have hgen : IsGeneralNoise e P 1 := hbnd.isGeneralNoise
  have : IsProbabilityMeasure P := hgen.isProbabilityMeasure
  refine ⟨ℕ → ℝ, inferInstance, P, e, hbnd, hgen, fun n p hn hp ↦ ?_⟩
  refine ⟨stochCounterFn n, stochCounterFn_lipschitzWith n, abs_stochCounterFn_le n, ?_⟩
  intro x
  have hI : (Finset.range (n + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  obtain ⟨hv0, hv_neg, hv_pos, hv2⟩ := stochCounterFn_vals n hn
  have hpair : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range (n + 1), e i ω = (-1 : ℝ) ∨ e i ω = 1 :=
    (Filter.eventually_all_finset (Finset.range (n + 1))).mpr fun i _ ↦ ae_radE_mem_pair i
  have horbit : ∀ ω, (∀ i ∈ Finset.range (n + 1), e i ω = (-1 : ℝ) ∨ e i ω = 1) →
      ∀ k ≤ n, stochCounterFn n (x k ω) = (2 : ℝ) ^ (-((n - k : ℕ) : ℤ)) ∧
        (1 ≤ k → x k ω = e (k - 1) ω + (2 : ℝ) ^ (-((n + 1 - k : ℕ) : ℤ))) ∧
        x k ω ∈ Set.Icc (-1 : ℝ) (3 / 2) := by
    intro ω hω k hk
    induction k with
    | zero =>
      rw [show x 0 ω = 0 from rfl, hv0, Nat.sub_zero]
      exact ⟨rfl, fun h ↦ absurd h (by omega), ⟨by norm_num, by norm_num⟩⟩
    | succ k ih =>
      have hxk_eq : x (k + 1) ω = e k ω + (2 : ℝ) ^ (-((n - k : ℕ) : ℤ)) := by
        change stochCounterFn n (x k ω) + e k ω = _
        rw [(ih (by omega)).1]; ring
      have hpow_ge : (2 ^ (-(n : ℤ)) : ℝ) ≤ 2 ^ (-((n - k : ℕ) : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hpow_le : (2 : ℝ) ^ (-((n - k : ℕ) : ℤ)) ≤ 1 / 2 :=
        (zpow_le_zpow_right₀ (by norm_num) (by omega : -((n - k : ℕ) : ℤ) ≤ -1)).trans_eq
          (by norm_num)
      have hek := hω k (Finset.mem_range.mpr (by omega))
      have hg_val : stochCounterFn n (x (k + 1) ω) = (2 : ℝ) ^ (-((n - (k + 1) : ℕ) : ℤ)) := by
        have hexp : -((n - (k + 1) : ℕ) : ℤ) = (-((n - k : ℕ) : ℤ)) + 1 := by omega
        rcases hek with hek | hek
        · rw [hv_neg _ ⟨by rw [hxk_eq, hek]; linarith, by rw [hxk_eq, hek]; linarith⟩, hxk_eq, hek]
          rw [show 2 * ((-1 : ℝ) + 2 ^ (-((n - k : ℕ) : ℤ)) + 1) =
              2 ^ (-((n - k : ℕ) : ℤ)) * 2 ^ (1 : ℤ) by ring, ← zpow_add₀ (by norm_num), ← hexp]
        · rw [hv_pos _ ⟨by rw [hxk_eq, hek]; linarith, by rw [hxk_eq, hek]; linarith⟩, hxk_eq, hek]
          rw [show 2 * ((1 : ℝ) + 2 ^ (-((n - k : ℕ) : ℤ)) - 1) =
              2 ^ (-((n - k : ℕ) : ℤ)) * 2 ^ (1 : ℤ) by ring, ← zpow_add₀ (by norm_num), ← hexp]
      have hmem_Icc : x (k + 1) ω ∈ Set.Icc (-1 : ℝ) (3 / 2) := by
        rw [hxk_eq]
        rcases hek with hek | hek <;> rw [hek] <;>
          exact ⟨by linarith [show (0 : ℝ) ≤ 2 ^ (-((n - k : ℕ) : ℤ)) by positivity], by linarith⟩
      exact ⟨hg_val, fun _ ↦ by
        simpa [Nat.add_sub_cancel, show n + 1 - (k + 1) = n - k by omega] using hxk_eq, hmem_Icc⟩
  let A : Set (ℕ → ℝ) := {ω | e (n - 1) ω = 1 ∧ e n ω = 1}
  have hA_meas : MeasurableSet A :=
    ((measurable_pi_apply (n - 1)) (measurableSet_singleton 1)).inter
      ((measurable_pi_apply n) (measurableSet_singleton 1))
  have hA_prob : P.real A = 1 / 4 := by
    have hinter := (hgen.2.1.indepFun (by omega : n - 1 ≠ n)).measure_inter_preimage_eq_mul
      {1} {1} (measurableSet_singleton 1) (measurableSet_singleton 1)
    have hp1 : P.real (e (n - 1) ⁻¹' {1}) = 1 / 2 :=
      errRadP_prob_mem (measurableSet_singleton 1) (n - 1) (Or.inr ⟨by norm_num, rfl⟩)
    have hp2 : P.real (e n ⁻¹' {1}) = 1 / 2 :=
      errRadP_prob_mem (measurableSet_singleton 1) n (Or.inr ⟨by norm_num, rfl⟩)
    rw [Measure.real, show A = e (n - 1) ⁻¹' {1} ∩ e n ⁻¹' {1} from rfl, hinter, ENNReal.toReal_mul]
    rw [Measure.real_def] at hp1 hp2
    rw [hp1, hp2]; norm_num
  have hA_err : ∀ ω ∈ A, (∀ i ∈ Finset.range (n + 1), e i ω = (-1 : ℝ) ∨ e i ω = 1) →
      9 ≤ |stochCounterFn n (x (n + 1) ω) - lipschitzInterp (Finset.range (n + 1)) hI
        (fun i ↦ x i ω) (fun i ↦ stochCounterFn n (x i ω) + e i ω) 20 (x (n + 1) ω)| := by
    intro ω ⟨hen1, hen⟩ hω
    have hfn_val : stochCounterFn n (x n ω) = 1 := by
      have h := (horbit ω hω n le_rfl).1; rw [Nat.sub_self] at h; simpa using h
    have hxn_val : x n ω = 3 / 2 := by
      have h := (horbit ω hω n le_rfl).2.1 hn
      rw [hen1, show n + 1 - n = 1 by omega] at h; norm_num at h; exact h
    have hxn1_val : x (n + 1) ω = 2 := by
      change stochCounterFn n (x n ω) + e n ω = 2; rw [hfn_val, hen]; norm_num
    let y : ℕ → ℝ := fun i ↦ stochCounterFn n (x i ω) + e i ω
    have hceil : lipschitzCeiling (Finset.range (n + 1)) hI (fun i ↦ x i ω) y 20 (x (n + 1) ω) ≤
        12 := by
      have hnI : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
      rw [lipschitzCeiling_def]
      refine (Finset.inf'_le (fun i ↦ y i + 20 * dist (x (n + 1) ω) (x i ω)) hnI).trans ?_
      have hdist : dist (x (n + 1) ω) (x n ω) = 1 / 2 := by
        rw [hxn1_val, hxn_val, Real.dist_eq, abs_of_pos (by norm_num)]; norm_num
      dsimp [y]; rw [hdist, hfn_val, hen]; norm_num
    have hfloor : lipschitzFloor (Finset.range (n + 1)) hI (fun i ↦ x i ω) y 20 (x (n + 1) ω) ≤
        -8 := by
      rw [lipschitzFloor_def, Finset.sup'_le_iff]
      intro i hi
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hfi : stochCounterFn n (x i ω) ≤ 1 := by
        rw [(horbit ω hω i hi_le).1]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      have hdist : 1 / 2 ≤ dist (x (n + 1) ω) (x i ω) := by
        rw [hxn1_val, Real.dist_eq, abs_of_nonneg (by linarith [(horbit ω hω i hi_le).2.2.2])]
        linarith [(horbit ω hω i hi_le).2.2.2]
      have hei_le : e i ω ≤ 1 := by rcases hω i hi with h1 | h1 <;> linarith
      dsimp [y]; linarith
    have hinterp := lipschitzInterp_le_of_ceil_floor hI hceil hfloor
    rw [hxn1_val] at hinterp
    rw [hxn1_val, hv2, abs_of_nonneg (by linarith)]; linarith
  have hx_meas : ∀ k, Measurable (x k) := by
    intro k
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      exact ((stochCounterFn_lipschitzWith n).continuous.measurable.comp ih).add
        (measurable_pi_apply k)
  let Z : (ℕ → ℝ) → ℝ := fun ω ↦ |stochCounterFn n (x (n + 1) ω) -
    lipschitzInterp (Finset.range (n + 1)) hI (fun i ↦ x i ω)
      (fun i ↦ stochCounterFn n (x i ω) + e i ω) 20 (x (n + 1) ω)| ^ p
  have hZ_aem : AEMeasurable Z P := by
    have him := aemeasurable_lipschitzInterp_range (P := P) hI
      (fun i _ ↦ (hx_meas i).aemeasurable)
      (fun i _ ↦ (((stochCounterFn_lipschitzWith n).continuous.measurable.comp (hx_meas i)).add
        (measurable_pi_apply i)).aemeasurable) 20 (x (n + 1)) (hx_meas (n + 1)).aemeasurable
    exact (continuous_abs.measurable.comp_aemeasurable (((stochCounterFn_lipschitzWith
      n).continuous.measurable.comp (hx_meas (n + 1))).aemeasurable.sub him)).pow_const p
  have hZ_int : Integrable Z P := by
    refine Integrable.mono' (integrable_const (140 ^ p)) hZ_aem.aestronglyMeasurable ?_
    have hpair_all : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range (n + 2), e i ω = (-1 : ℝ) ∨ e i ω = 1 :=
      (Filter.eventually_all_finset (Finset.range (n + 2))).mpr fun i _ ↦ ae_radE_mem_pair i
    filter_upwards [hpair_all] with ω hω
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ Z ω)]
    have hω' : ∀ i ∈ Finset.range (n + 1), e i ω = (-1 : ℝ) ∨ e i ω = 1 := fun i hi ↦
      hω i (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
    have hlip := fun u (_ : u ∈ Set.Icc (-1 : ℝ) (5 / 2)) v (_ : v ∈ Set.Icc (-1 : ℝ) (5 / 2)) ↦ by
      simpa [Real.dist_eq] using (stochCounterFn_lipschitzWith n).dist_le_mul u v
    have hxn1_in : x (n + 1) ω ∈ Set.Icc (-1 : ℝ) (5 / 2) := by
      have hfn1 : stochCounterFn n (x n ω) = 1 := by
        have h := (horbit ω hω' n le_rfl).1; rw [Nat.sub_self] at h; simpa using h
      change stochCounterFn n (x n ω) + e n ω ∈ Set.Icc (-1 : ℝ) (5 / 2)
      rw [hfn1]
      rcases hω n (Finset.mem_range.mpr (by omega)) with h | h <;> (rw [h]; norm_num)
    have hsub := abs_lipschitzInterp_sub_le_const (Finset.range (n + 1)) hI
      (e := fun i ↦ e i ω) (𝓧 := Set.Icc (-1 : ℝ) (5 / 2)) (ebar := 1) (D := 7 / 2)
      hlip (by norm_num) le_rfl
      (fun i hi ↦ by rcases hω' i hi with h | h <;> simp [h])
      (fun i hi ↦ ⟨(horbit ω hω' i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).2.2.1,
        (horbit ω hω' i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).2.2.2.trans (by norm_num)⟩)
      (fun u hu v hv ↦ by
        rw [Real.dist_eq, abs_le]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2])
      hxn1_in
    have h140 : |stochCounterFn n (x (n + 1) ω) - lipschitzInterp (Finset.range (n + 1)) hI
        (fun i ↦ x i ω) (fun i ↦ stochCounterFn n (x i ω) + e i ω) 20 (x (n + 1) ω)| ≤ 140 := by
      rw [abs_sub_comm]; linarith
    exact pow_le_pow_left₀ (abs_nonneg _) h140 p
  have hge_9 : ∀ᵐ ω ∂(P.restrict A), (9 : ℝ) ≤ Z ω := by
    rw [ae_restrict_iff' hA_meas]
    filter_upwards [hpair] with ω hω hωA
    have h9p : (9 : ℝ) ≤ 9 ^ p := by
      calc (9 : ℝ) = 9 ^ (1 : ℕ) := (pow_one 9).symm
        _ ≤ 9 ^ p := pow_le_pow_right₀ (by norm_num) hp
    exact h9p.trans (pow_le_pow_left₀ (by norm_num) (hA_err ω hωA hω) p)
  have hset : 9 / 4 ≤ ∫ ω in A, Z ω ∂P := by
    calc (9 / 4 : ℝ) = (9 : ℝ) * P.real A := by rw [hA_prob]; ring
      _ = ∫ _ in A, (9 : ℝ) ∂P := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in A, Z ω ∂P :=
        setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_ne_top P A))
          hZ_int.integrableOn hge_9
  exact hset.trans (setIntegral_le_integral hZ_int (ae_of_all _ fun _ ↦ by positivity))

end OnlineSupOrderErratum

/-! ### 3. Un-Absoluted Odd Moments in Lemma C.1 -/

section OddMomentErratum

/-- On `𝓧 = [0, 1]` with `L* = 1`, `M* = 1`, `x_k ≡ 0`, i.i.d. symmetric Rademacher `±1` noise
(satisfying `IsBoundaryNoise` and `IsGeneralNoise`), and predictor `ĝ_n(y)(x) = y n = f 0 + e_n`,
for every odd `p : ℕ` the un-absoluted `p`-th moments vanish identically
(`⨆ f, E[(f(x_{n+1}) - ĝ_n(x_{n+1}))^p] = 0`) while
`⨆ f, P(|f(x_{n+1}) - ĝ_n(x_{n+1})| > 1 / 2) = 1`. -/
theorem odd_power_moment_prob_equiv_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (e : ℕ → Ω → ℝ),
      IsBoundaryNoise e P 1 1 ∧ IsGeneralNoise e P 1 ∧
      let 𝓧 : Set ℝ := Set.Icc 0 1
      let x : ℕ → ℝ := fun _ ↦ 0
      let Lip11 := {f : ℝ → ℝ // LipschitzOnWith 1 f 𝓧 ∧ ∀ z ∈ 𝓧, |f z| ≤ 1}
      (∀ (n : ℕ) (f : Lip11), ∀ᵐ ω ∂P, ∀ z ∈ 𝓧, |(f.1 0 + e n ω) - f.1 z| < 4) ∧
      (∀ p : ℕ, Odd p →
        Tendsto (fun n ↦ ⨆ f : Lip11, ∫ ω, (f.1 (x (n + 1)) - (f.1 0 + e n ω)) ^ p ∂P)
          atTop (𝓝 0)) ∧
      ¬ Tendsto (fun n ↦ ⨆ f : Lip11,
        P.real {ω | 1 / 2 < |f.1 (x (n + 1)) - (f.1 0 + e n ω)|}) atTop (𝓝 0) := by
  have : IsProbabilityMeasure errRadMeasure := isProbabilityMeasure_errRadMeasure
  let P : Measure (ℕ → ℝ) := errRadP
  let e : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  have hbnd : IsBoundaryNoise e P 1 1 := isBoundaryNoise_errRadP
  have hgen : IsGeneralNoise e P 1 := hbnd.isGeneralNoise
  have : IsProbabilityMeasure P := hgen.isProbabilityMeasure
  let 𝓧 : Set ℝ := Set.Icc (0 : ℝ) 1
  let Lip11 := {f : ℝ → ℝ // LipschitzOnWith 1 f 𝓧 ∧ ∀ z ∈ 𝓧, |f z| ≤ 1}
  let _ : Nonempty Lip11 :=
    ⟨⟨fun _ ↦ 0, LipschitzWith.const' 0 |>.lipschitzOnWith, fun _ _ ↦ by norm_num⟩⟩
  refine ⟨ℕ → ℝ, inferInstance, P, e, hbnd, hgen, ?_, ?_, ?_⟩
  · intro n f
    filter_upwards [hgen.2.2.2.1 n] with ω hω z hz
    have h0 := abs_le.mp (f.2.2 0 (by simp))
    have hz' := abs_le.mp (f.2.2 z hz)
    rw [abs_lt]; constructor <;> linarith [hω.1, hω.2]
  · intro p hp
    have hint_zero : ∀ n, ∀ f : Lip11, ∫ ω, (f.1 0 - (f.1 0 + e n ω)) ^ p ∂P = 0 := fun n f ↦ by
      rw [show (fun ω ↦ (f.1 0 - (f.1 0 + e n ω)) ^ p) = (fun ω ↦ (-e n ω) ^ p) by ext ω; ring]
      exact integral_pow_errRadP_odd n p hp
    simp_rw [hint_zero, ciSup_const]
    exact tendsto_const_nhds
  · have hprob1 : ∀ n, ∀ f : Lip11,
        P.real {ω | 1 / 2 < |f.1 0 - (f.1 0 + e n ω)|} = 1 := fun n f ↦ by
      have hae : ∀ᵐ ω ∂P, 1 / 2 < |-(e n ω)| := by
        filter_upwards [ae_radE_mem_pair n] with ω hω
        dsimp [e]; rcases hω with h | h <;> rw [h] <;> norm_num
      have hset : {ω | 1 / 2 < |f.1 0 - (f.1 0 + e n ω)|} = {ω | 1 / 2 < |-(e n ω)|} := by
        ext ω; ring_nf
      rw [hset]
      refine le_antisymm measureReal_le_one ?_
      simpa [probReal_univ] using (measureReal_ge_of_ae_imp (A := Set.univ)
        (B := {ω | 1 / 2 < |-(e n ω)|}) hae (fun _ _ h ↦ h))
    simp_rw [hprob1, ciSup_const]
    intro hlim
    have : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall fun _ ↦ le_rfl)
    linarith

end OddMomentErratum

/-! ### 4. Markov-Style Conditioning in Definition 4.2 and Corollary 4.3 -/

section MarkovRegularSamplingErratum

open Metric.Snowflaking (toSnowflaking ofSnowflaking)
open TauCeti.Probability (blockSigma blockSigma_le blockSigma_mono measurable_blockSigma_of_mem
  indep_blockSigma_of_disjoint iIndepFun_eval_infinitePi)

private noncomputable def errUnitMeasure : Measure ℝ :=
  volume.withDensity ((Set.Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ≥0∞))

private lemma isProbabilityMeasure_errUnitMeasure : IsProbabilityMeasure errUnitMeasure := by
  refine ⟨?_⟩
  rw [errUnitMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
  simp

private def towerIdx (k : ℕ) : ℕ :=
  let r := Nat.log 2 (Nat.log 2 k)
  if 2 ≤ r ∧ k = 2 ^ (2 ^ r) then r else k % 2

private lemma towerIdx_tower (m : ℕ) : towerIdx (2 ^ (2 ^ (m + 2))) = m + 2 := by
  have hlog : Nat.log 2 (Nat.log 2 (2 ^ (2 ^ (m + 2)))) = m + 2 := by
    rw [Nat.log_pow (by decide), Nat.log_pow (by decide)]
  simp only [towerIdx, hlog]
  split_ifs with h <;> [rfl; exact absurd ⟨by omega, trivial⟩ h]

private lemma towerIdx_lt_of_lt {m k : ℕ} (hk : k < 2 ^ (2 ^ (m + 2))) :
    towerIdx k < m + 2 := by
  dsimp only [towerIdx]; split_ifs with h
  · by_contra hm
    have hpow : 2 ^ (2 ^ (m + 2)) ≤ 2 ^ (2 ^ (Nat.log 2 (Nat.log 2 k))) :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  · exact (Nat.mod_lt k (by decide : 0 < 2)).trans_le (by omega)

private lemma even_two_pow_two_pow {r : ℕ} (_hr : 2 ≤ r) : Even (2 ^ (2 ^ r)) := by
  have hpos : 0 < 2 ^ r := pow_pos (by decide) r
  rw [← Nat.sub_add_cancel hpos, pow_succ' (2 : ℕ)]; exact even_two_mul _

private lemma towerIdx_ne_succ (k : ℕ) : towerIdx k ≠ towerIdx (k + 1) := by
  dsimp only [towerIdx]; split_ifs with h1 h2 h2
  · obtain ⟨a, ha⟩ := even_two_pow_two_pow h1.1; obtain ⟨b, hb⟩ := even_two_pow_two_pow h2.1
    rw [← h1.2] at ha; rw [← h2.2] at hb; omega
  · have := Nat.mod_lt (k + 1) (by decide : 0 < 2); omega
  · have := Nat.mod_lt k (by decide : 0 < 2); omega
  · omega

private lemma hasRegularBallGeom_unitIcc :
    let _ : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
    HasRegularBallGeom {v : PiLp 1 (fun _ : Fin 1 ↦ ℝ) | v 0 ∈ Set.Icc (0 : ℝ) 1} := by
  let _ : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  let 𝓧 : Set (PiLp 1 (fun _ : Fin 1 ↦ ℝ)) := {v | v 0 ∈ Set.Icc (0 : ℝ) 1}
  have hcomp : IsCompact 𝓧 := by
    have heq : 𝓧 = (fun t : ℝ ↦ WithLp.toLp 1 (fun _ : Fin 1 ↦ t)) '' Set.Icc (0 : ℝ) 1 := by
      ext v; simp only [𝓧, Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun hv ↦ ⟨v 0, hv, by ext i; fin_cases i; rfl⟩, fun ⟨t, ht, htv⟩ ↦ htv ▸ ht⟩
    rw [heq]
    exact isCompact_Icc.image
      ((PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.comp
        (continuous_pi fun _ ↦ continuous_id))
  refine ⟨hcomp, fun _ hx _ hy c₁ c₂ hc₁ hc₂ hsum ↦ (convex_Icc (0 : ℝ) 1) hx hy hc₁ hc₂ hsum,
    1, zero_lt_one, 1 / 4, ⟨by norm_num, by norm_num⟩, fun x hx r hr ↦ ?_⟩
  have hball_vol : haarPiLp 1 1 (Metric.ball x r) = ENNReal.ofReal (2 * r) := by
    have hpre : (WithLp.toLp 1) ⁻¹' Metric.ball x r =
        Set.pi Set.univ fun _ : Fin 1 ↦ Set.Ioo (x 0 - r) (x 0 + r) := by
      ext w
      simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, PiLp.norm_eq_of_L1,
        Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs, Set.mem_pi, Set.mem_univ,
        forall_true_left, Fin.forall_fin_one, Set.mem_Ioo, abs_lt]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [haarPiLp_def, Measure.map_apply (WithLp.measurable_toLp 1 _) measurableSet_ball, hpre,
      MeasureTheory.volume_pi_pi, Fin.prod_univ_one, Real.volume_Ioo,
      show x 0 + r - (x 0 - r) = 2 * r by ring]
  let lo : ℝ := if x 0 ≤ 1 / 2 then x 0 else x 0 - r / 2
  let hi : ℝ := if x 0 ≤ 1 / 2 then x 0 + r / 2 else x 0
  let Q : Set (PiLp 1 (fun _ : Fin 1 ↦ ℝ)) := {v | v 0 ∈ Set.Ioo lo hi}
  have hQ_sub : Q ⊆ Metric.ball x r ∩ 𝓧 := fun y hy ↦ by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, PiLp.norm_eq_of_L1, Fin.sum_univ_one,
        PiLp.sub_apply, Real.norm_eq_abs, abs_lt]
      dsimp [Q, lo, hi] at hy
      split_ifs at hy <;> exact ⟨by linarith [hy.1, hy.2, hr.1], by linarith [hy.1, hy.2, hr.1]⟩
    · dsimp [Q, lo, hi, 𝓧] at hy ⊢
      split_ifs at hy <;> [exact ⟨by linarith [hx.1, hy.1], by linarith [hy.2, hr.2]⟩;
        exact ⟨by linarith [hy.1, hr.2], by linarith [hx.2, hy.2]⟩]
  have hQ_vol : haarPiLp 1 1 Q = ENNReal.ofReal (r / 2) := by
    have hQm : MeasurableSet Q :=
      measurableSet_Ioo.preimage (PiLp.continuous_apply 1 _ 0).measurable
    have hpre : (WithLp.toLp 1) ⁻¹' Q = Set.pi Set.univ fun _ : Fin 1 ↦ Set.Ioo lo hi := by
      ext w
      simp only [Q, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
        forall_true_left, Fin.forall_fin_one]
    rw [haarPiLp_def, Measure.map_apply (WithLp.measurable_toLp 1 _) hQm, hpre,
      MeasureTheory.volume_pi_pi, Fin.prod_univ_one, Real.volume_Ioo,
      show hi - lo = r / 2 by dsimp [lo, hi]; split_ifs <;> ring]
  have hball_toReal : (haarPiLp 1 1 (Metric.ball x r)).toReal = 2 * r := by
    rw [hball_vol, ENNReal.toReal_ofReal (by linarith [hr.1])]
  have hQ_toReal : (haarPiLp 1 1 Q).toReal = r / 2 := by
    rw [hQ_vol, ENNReal.toReal_ofReal (by linarith [hr.1])]
  have hfin : haarPiLp 1 1 (Metric.ball x r) ≠ ⊤ := hball_vol ▸ ENNReal.ofReal_ne_top
  have hfin_inter : haarPiLp 1 1 (Metric.ball x r ∩ 𝓧) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_left).trans_lt hfin.lt_top).ne
  have hmono := (ENNReal.toReal_mono hfin_inter (measure_mono hQ_sub)).trans_eq' hQ_toReal
  linarith only [hball_toReal, hmono]

/-- Markov-style conditioning on `σ(x_k)` alone (`P(x_{k + 1} ∈ A | x_k) = μ(A) > (1 / 2) μ(A)`,
even with stride `M = 1`, `N = 0`, `x_{k + 1}` independent of `x_k`, and `IsRegularSampling`
conditional probabilities satisfied on all events generated by `x_k`), together with causal
adaptedness of `(x_k)` and `(e_k)` to filtration `ℱ`, `HasRegularBallGeom [0, 1]`,
`IsBoundaryNoise e P 1 1`, and a bounded `32`-Lipschitz function `f` on `[0, 1]`, does NOT imply
`convRateSeq 1 1 1 n` convergence of the online Lipschitz interpolator.
Demonstrates why `DoeblinSampling.IsRegularSampling` requires conditioning on all `ℱ k`-measurable
events rather than `σ(x_k)` alone (Definition 4.2, Corollary 4.3). -/
theorem markov_regularSampling_online_rate_counterexample :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
      (x : ℕ → Ω → PiLp 1 (fun _ : Fin 1 ↦ ℝ)) (e : ℕ → Ω → ℝ)
      (𝓧bar : Set (PiLp 1 (fun _ : Fin 1 ↦ ℝ)))
      (f : PiLp 1 (fun _ : Fin 1 ↦ ℝ) → ℝ),
      IsProbabilityMeasure P ∧ @HasRegularBallGeom 1 1 ⟨le_rfl⟩ 𝓧bar ∧
      (∀ k, Measurable[ℱ k] (x k)) ∧ (∀ k, ∀ᵐ ω ∂P, x k ω ∈ 𝓧bar) ∧
      (∀ k, Measurable[ℱ (k + 1)] (e k)) ∧
      (∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P) ∧
      IsBoundaryNoise e P 1 1 ∧
      (∀ k, ∀ B : Set (PiLp 1 (fun _ : Fin 1 ↦ ℝ)), MeasurableSet B →
        ∀ A ⊆ 𝓧bar, MeasurableSet A →
          P.real (x k ⁻¹' B ∩ {ω | x (k + 1) ω ∈ A}) =
            (haarPiLp 1 1 A).toReal * P.real (x k ⁻¹' B)) ∧
      (∀ k, ∀ B : Set (PiLp 1 (fun _ : Fin 1 ↦ ℝ)), MeasurableSet B →
        ∀ A ⊆ 𝓧bar, MeasurableSet A →
          (1 / 2 : ℝ) * (haarPiLp 1 1 A).toReal * P.real (x k ⁻¹' B) ≤
            P.real (x k ⁻¹' B ∩ {ω | x (k + 1) ω ∈ A})) ∧
      LipschitzOnWith 32 (f ∘ ofSnowflaking)
        (toSnowflaking '' 𝓧bar :
          Set (Metric.Snowflaking (PiLp 1 (fun _ : Fin 1 ↦ ℝ)) 1 zero_lt_one le_rfl)) ∧
      ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, (convRateSeq 1 1 1 n)⁻¹ *
        ∫ ω, |f (x (n + 1) ω) - lipschitzInterp
          (X := Metric.Snowflaking (PiLp 1 (fun _ : Fin 1 ↦ ℝ)) 1 zero_lt_one le_rfl)
          (Finset.range (n + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
          (fun i ↦ toSnowflaking (x i ω)) (fun i ↦ f (x i ω) + e i ω) 32
          (toSnowflaking (x (n + 1) ω))| ∂P ≤ C := by
  let _ : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  have hμ_unit : IsProbabilityMeasure errUnitMeasure := isProbabilityMeasure_errUnitMeasure
  have hμ_unif : IsProbabilityMeasure errUnifMeasure := isProbabilityMeasure_errUnifMeasure
  let μ_coord : ℕ → Measure ℝ := fun n ↦ if Even n then errUnitMeasure else errUnifMeasure
  have hμ_coord : ∀ n, IsProbabilityMeasure (μ_coord n) := fun n ↦ by
    dsimp [μ_coord]; split_ifs <;> assumption
  let P : Measure (ℕ → ℝ) := Measure.infinitePi μ_coord
  have hP : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
  have hZ_indep : iIndepFun Z P := iIndepFun_eval_infinitePi μ_coord
  have hZ_map : ∀ n, Measure.map (Z n) P = μ_coord n :=
    fun n ↦ Measure.infinitePi_map_eval μ_coord n
  let S_filt : ℕ → Set ℕ := fun k ↦ {n | Even n ∨ n < 2 * k}
  let ℱ : Filtration ℕ inferInstance := ⟨fun k ↦ blockSigma Z (S_filt k),
    fun _ _ hkl ↦ blockSigma_mono fun _ hn ↦ hn.imp id (fun h ↦ lt_of_lt_of_le h (by omega)),
    fun _ ↦ blockSigma_le _ fun i _ ↦ measurable_pi_apply i⟩
  let x : ℕ → (ℕ → ℝ) → PiLp 1 (fun _ : Fin 1 ↦ ℝ) :=
    fun k ω ↦ WithLp.toLp 1 (fun _ : Fin 1 ↦ ω (2 * towerIdx k))
  let e : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω (2 * k + 1)
  let 𝓧bar : Set (PiLp 1 (fun _ : Fin 1 ↦ ℝ)) := {v | v 0 ∈ Set.Icc (0 : ℝ) 1}
  let f : PiLp 1 (fun _ : Fin 1 ↦ ℝ) → ℝ := fun v ↦ 32 * max 0 (1 / 8 - |v 0 - 1 / 2|)
  have hx_meas : ∀ k, Measurable[ℱ k] (x k) := fun k ↦ by
    have hev : 2 * towerIdx k ∈ S_filt k := Or.inl (even_two_mul (towerIdx k))
    exact (WithLp.measurable_toLp 1 _).comp
      ((@measurable_pi_iff (ℕ → ℝ) (Fin 1) (fun _ ↦ ℝ) (ℱ k) _ _).mpr fun _ ↦
        measurable_blockSigma_of_mem (Z := Z) (S := S_filt k) hev)
  have heven_map : ∀ j : ℕ, Measure.map (Z (2 * j)) P = errUnitMeasure := fun j ↦ by
    rw [hZ_map (2 * j)]; dsimp [μ_coord]; simp only [even_two_mul j, ↓reduceIte]
  have hodd_map : ∀ k : ℕ, Measure.map (e k) P = errUnifMeasure := fun k ↦ by
    change Measure.map (Z (2 * k + 1)) P = _
    rw [hZ_map (2 * k + 1)]; dsimp [μ_coord]
    simp only [Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k), ↓reduceIte]
  have hx_mem : ∀ k, ∀ᵐ ω ∂P, x k ω ∈ 𝓧bar := fun k ↦ by
    rw [ae_iff, show {ω : ℕ → ℝ | ¬ x k ω ∈ 𝓧bar} =
        Z (2 * towerIdx k) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ from rfl,
      ← Measure.map_apply (measurable_pi_apply _) isClosed_Icc.measurableSet.compl,
      heven_map (towerIdx k), errUnitMeasure, withDensity_apply _ isClosed_Icc.measurableSet.compl]
    exact le_antisymm ((setLIntegral_mono' isClosed_Icc.measurableSet.compl fun t ht ↦
      (Set.indicator_of_notMem ht _).le).trans (by simp)) bot_le
  have he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k) := fun k ↦
    measurable_blockSigma_of_mem (Z := Z) (S := S_filt (k + 1)) (Or.inr (by omega))
  have he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P := fun k ↦
    indep_of_indep_of_le_right (indep_blockSigma_of_disjoint hZ_indep measurable_pi_apply
      (Set.disjoint_singleton_right.mpr fun h ↦ by rcases h with ⟨r, hr⟩ | hlt <;> omega))
      (measurable_blockSigma_of_mem (Z := Z) (i := 2 * k + 1) (Set.mem_singleton _)).comap_le
  have he_noise : IsBoundaryNoise e P 1 1 :=
    isBoundaryNoise_of_uniform one_pos (hZ_indep.precomp fun _ _ h ↦ by omega)
      (fun k ↦ measurable_pi_apply (2 * k + 1)) fun k ↦ by
        rw [hodd_map k]; simp [errUnifMeasure, one_div]
  have hx_prob : ∀ k, ∀ A ⊆ 𝓧bar, MeasurableSet A → P (x (k + 1) ⁻¹' A) = haarPiLp 1 1 A := by
    intro k A hA𝓧 hAm
    let A₀ : Set ℝ := (fun t : ℝ ↦ WithLp.toLp 1 (fun _ : Fin 1 ↦ t)) ⁻¹' A
    have hA₀_m : MeasurableSet A₀ :=
      (hAm.preimage (WithLp.measurable_toLp 1 _)).preimage
        (measurable_pi_iff.mpr fun _ ↦ measurable_id)
    have hZ_m : Measurable (Z (2 * towerIdx (k + 1))) := measurable_pi_apply _
    have hpre_eq : (WithLp.toLp 1) ⁻¹' A = (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' A₀ := by
      ext w; simp only [A₀, Set.mem_preimage]
      rw [show (fun _ : Fin 1 ↦ (MeasurableEquiv.funUnique (Fin 1) ℝ) w) = w from
        funext fun i ↦ by fin_cases i; rfl]
    have hvol_eq : volume ((MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' A₀) = volume A₀ :=
      (volume_preserving_funUnique (Fin 1) ℝ).measure_preimage hA₀_m.nullMeasurableSet
    have hdens : ∫⁻ t in A₀, (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) t ∂volume =
        ∫⁻ _ in A₀, (1 : ℝ≥0∞) ∂volume :=
      setLIntegral_congr_fun hA₀_m fun t ht ↦ by
        have htI : t ∈ Set.Icc (0 : ℝ) 1 := hA𝓧 ht
        rw [Set.indicator_of_mem htI]
    rw [show x (k + 1) ⁻¹' A = Z (2 * towerIdx (k + 1)) ⁻¹' A₀ from rfl,
      ← Measure.map_apply hZ_m hA₀_m, heven_map, errUnitMeasure, withDensity_apply _ hA₀_m,
      hdens, setLIntegral_one, haarPiLp_def, Measure.map_apply (WithLp.measurable_toLp 1 _) hAm,
      hpre_eq, hvol_eq]
  have hmarkov : ∀ k, ∀ B : Set (PiLp 1 (fun _ : Fin 1 ↦ ℝ)), MeasurableSet B →
      ∀ A ⊆ 𝓧bar, MeasurableSet A →
        P.real (x k ⁻¹' B ∩ {ω | x (k + 1) ω ∈ A}) =
          (haarPiLp 1 1 A).toReal * P.real (x k ⁻¹' B) := by
    intro k B hBm A hA𝓧 hAm
    have hind : IndepFun (x k) (x (k + 1)) P := by
      have hne : 2 * towerIdx k ≠ 2 * towerIdx (k + 1) := fun h ↦ towerIdx_ne_succ k (by omega)
      have hcomp : Measurable (fun t : ℝ ↦ WithLp.toLp 1 (fun _ : Fin 1 ↦ t)) :=
        (WithLp.measurable_toLp 1 _).comp (measurable_pi_iff.mpr fun _ ↦ measurable_id)
      exact (hZ_indep.indepFun hne).comp hcomp hcomp
    have hinter := hind.measure_inter_preimage_eq_mul B A hBm hAm
    rw [Measure.real, show {ω | x (k + 1) ω ∈ A} = x (k + 1) ⁻¹' A from rfl, hinter,
      hx_prob k A hA𝓧 hAm, ENNReal.toReal_mul, mul_comm, Measure.real]
  have hf_lip : LipschitzOnWith 32 (f ∘ ofSnowflaking)
      (toSnowflaking '' 𝓧bar :
        Set (Metric.Snowflaking (PiLp 1 (fun _ : Fin 1 ↦ ℝ)) 1 zero_lt_one le_rfl)) := by
    refine (LipschitzWith.of_dist_le_mul fun u v ↦ ?_).lipschitzOnWith
    rw [NNReal.coe_ofNat, Function.comp_apply, Function.comp_apply, Real.dist_eq]
    have hduv : |ofSnowflaking u 0 - ofSnowflaking v 0| = dist u v := by
      change |ofSnowflaking u 0 - ofSnowflaking v 0| =
        dist (toSnowflaking (ofSnowflaking u)) (toSnowflaking (ofSnowflaking v))
      rw [Metric.Snowflaking.dist_toSnowflaking_toSnowflaking, Real.rpow_one, dist_eq_norm,
        PiLp.norm_eq_of_L1, Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs]
    dsimp only [f]
    rw [← mul_sub, abs_mul, show |(32 : ℝ)| = 32 by norm_num]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have h1 := ((LipschitzWith.id.const_max (0 : ℝ)).dist_le_mul
      (1 / 8 - |ofSnowflaking u 0 - 1 / 2|) (1 / 8 - |ofSnowflaking v 0 - 1 / 2|))
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h1
    refine h1.trans ?_
    rw [show (1 / 8 - |ofSnowflaking u 0 - 1 / 2|) - (1 / 8 - |ofSnowflaking v 0 - 1 / 2|) =
        -(|ofSnowflaking u 0 - 1 / 2| - |ofSnowflaking v 0 - 1 / 2|) by ring, abs_neg, ← hduv]
    simpa [sub_sub_sub_cancel_right] using
      abs_abs_sub_abs_le_abs_sub (ofSnowflaking u 0 - 1 / 2) (ofSnowflaking v 0 - 1 / 2)
  refine ⟨ℕ → ℝ, inferInstance, P, ℱ, x, e, 𝓧bar, f, hP, hasRegularBallGeom_unitIcc,
    hx_meas, hx_mem, he_meas, he_indep, he_noise, hmarkov, fun k B hB A hA𝓧 hAm ↦ ?_,
    hf_lip, ?_⟩
  · rw [hmarkov k B hB A hA𝓧 hAm]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ENNReal.toReal_nonneg (by norm_num))
      ENNReal.toReal_nonneg
  · rintro ⟨C, _, hC⟩
    rw [Filter.eventually_atTop] at hC; obtain ⟨N₀, hN₀⟩ := hC
    have hf_range : ∀ v, 0 ≤ f v ∧ f v ≤ 4 := fun v ↦ by
      dsimp only [f]
      refine ⟨mul_nonneg (by norm_num) (le_max_left _ _), ?_⟩
      have : max 0 (1 / 8 - |v 0 - 1 / 2|) ≤ 1 / 8 :=
        max_le (by norm_num) (by linarith [abs_nonneg (v 0 - 1 / 2)])
      linarith
    have hmain : ∀ m : ℕ, 3 ≤ m → N₀ ≤ 2 ^ (2 ^ (m + 2)) - 1 →
        (9 / 65536 : ℝ) * ((3 / 2 : ℝ) ^ m) ≤ C := by
      intro m hm hmN
      let n : ℕ := 2 ^ (2 ^ (m + 2)) - 1
      have hpow_ge : 2 ^ (8 * m + 1) ≤ 2 ^ (2 ^ (m + 2)) := by
        refine Nat.pow_le_pow_right (by decide) ?_
        clear hN₀ hmN; induction m, hm using Nat.le_induction with
        | base => decide | succ k _ ih => rw [pow_succ']; omega
      have hn_ge : 2 ^ (8 * m) ≤ n := by dsimp [n]; rw [pow_succ'] at hpow_ge; omega
      have hn_succ : n + 1 = 2 ^ (2 ^ (m + 2)) :=
        Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
      let S_ev : ℕ → Set ℝ := fun j ↦
        if j = 0 then Set.Icc (23 / 64 : ℝ) (3 / 8)
        else if j ≤ m + 1 then Set.Icc (5 / 8 : ℝ) 1 else Set.Icc (15 / 32 : ℝ) (17 / 32)
      let E_m : Set (ℕ → ℝ) := ⋂ j ∈ Finset.range (m + 3), (Z (2 * j)) ⁻¹' S_ev j
      have hS_meas : ∀ j, MeasurableSet (S_ev j) := fun j ↦ by
        dsimp [S_ev]; split_ifs <;> exact measurableSet_Icc
      have hE_meas : MeasurableSet E_m :=
        MeasurableSet.biInter (Finset.countable_toSet (Finset.range (m + 3)))
          fun j _ ↦ (hS_meas j).preimage (measurable_pi_apply (2 * j))
      have hE_prob : P.real E_m = (3 / 8192 : ℝ) * ((3 / 8 : ℝ) ^ m) := by
        have hind_ev : iIndepFun (fun j ω ↦ Z (2 * j) ω) P :=
          hZ_indep.precomp fun i j (h : 2 * i = 2 * j) ↦ by omega
        have hP_eq : P E_m = ∏ j ∈ Finset.range (m + 3), P ((Z (2 * j)) ⁻¹' S_ev j) :=
          hind_ev.measure_inter_preimage_eq_mul (Finset.range (m + 3)) (sets := S_ev)
            fun j _ ↦ hS_meas j
        have hcomp : ∀ j, P ((Z (2 * j)) ⁻¹' S_ev j) = volume (Set.Icc (0 : ℝ) 1 ∩ S_ev j) :=
          fun j ↦ by
            rw [← Measure.map_apply (measurable_pi_apply (2 * j)) (hS_meas j), heven_map j,
              errUnitMeasure, withDensity_apply _ (hS_meas j),
              lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
              setLIntegral_one, Set.inter_comm]
        have h0 : P ((Z (2 * 0)) ⁻¹' S_ev 0) = ENNReal.ofReal (1 / 64 : ℝ) := by
          rw [hcomp 0]; dsimp [S_ev]
          rw [Set.inter_eq_right.mpr (Set.Icc_subset_Icc (by norm_num) (by norm_num)),
            Real.volume_Icc]; norm_num
        have hm2 : P ((Z (2 * (m + 2))) ⁻¹' S_ev (m + 2)) = ENNReal.ofReal (1 / 16 : ℝ) := by
          rw [hcomp (m + 2)]; dsimp [S_ev]; split_ifs <;> try omega
          rw [Set.inter_eq_right.mpr (Set.Icc_subset_Icc (by norm_num) (by norm_num)),
            Real.volume_Icc]; norm_num
        have hmid : ∀ j ∈ Finset.Icc 1 (m + 1),
            P ((Z (2 * j)) ⁻¹' S_ev j) = ENNReal.ofReal (3 / 8 : ℝ) := fun j hj ↦ by
          rw [Finset.mem_Icc] at hj; rw [hcomp j]; dsimp [S_ev]; split_ifs <;> try omega
          rw [Set.inter_eq_right.mpr (Set.Icc_subset_Icc (by norm_num) (by norm_num)),
            Real.volume_Icc]; norm_num
        rw [Measure.real, hP_eq, show Finset.range (m + 3) = insert (m + 2) (Finset.range (m + 2))
            from Finset.range_add_one, Finset.prod_insert Finset.notMem_range_self,
          show Finset.range (m + 2) = insert 0 (Finset.Icc 1 (m + 1)) from by
            ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
          Finset.prod_insert (by simp), h0, hm2, Finset.prod_congr rfl hmid, Finset.prod_const,
          Nat.card_Icc, show m + 1 + 1 - 1 = m + 1 by omega, ENNReal.toReal_mul,
          ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num),
          ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
        ring
      have hI : (Finset.range (n + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
      let S := Metric.Snowflaking (PiLp 1 (fun _ : Fin 1 ↦ ℝ)) 1 zero_lt_one le_rfl
      let G : (ℕ → ℝ) → ℝ := fun ω ↦ |f (x (n + 1) ω) - lipschitzInterp (X := S)
        (Finset.range (n + 1)) hI (fun i ↦ toSnowflaking (x i ω)) (fun i ↦ f (x i ω) + e i ω) 32
        (toSnowflaking (x (n + 1) ω))|
      have hx_m : ∀ k, Measurable (x k) := fun k ↦ (hx_meas k).mono (ℱ.le k) le_rfl
      have he_m : ∀ k, Measurable (e k) := fun k ↦ measurable_pi_apply (2 * k + 1)
      have hf_m : Measurable f := by dsimp [f]; fun_prop
      have hG_aem : AEMeasurable G P := by
        have hdist_m : ∀ i ∈ Finset.range (n + 1),
            AEMeasurable (fun ω ↦ dist (toSnowflaking (x (n + 1) ω) : S)
              (toSnowflaking (x i ω))) P := fun i _ ↦ by
          simpa only [Metric.Snowflaking.dist_toSnowflaking_toSnowflaking, Real.rpow_one] using
            ((hx_m (n + 1)).dist (hx_m i)).aemeasurable
        have hy_m : ∀ i ∈ Finset.range (n + 1), AEMeasurable (fun ω ↦ f (x i ω) + e i ω) P :=
          fun i _ ↦ ((hf_m.comp (hx_m i)).add (he_m i)).aemeasurable
        have him : AEMeasurable (fun ω ↦ lipschitzInterp (X := S) (Finset.range (n + 1)) hI
            (fun i ↦ toSnowflaking (x i ω)) (fun i ↦ f (x i ω) + e i ω) 32
            (toSnowflaking (x (n + 1) ω))) P := by
          simp only [lipschitzInterp_def, lipschitzCeiling_def, lipschitzFloor_def]
          exact ((aemeasurable_finset_inf' (Finset.range (n + 1)) hI
              (fun i ω ↦ (f (x i ω) + e i ω) +
                32 * dist (toSnowflaking (x (n + 1) ω) : S) (toSnowflaking (x i ω)))
              fun i hi ↦ (hy_m i hi).add ((hdist_m i hi).const_mul 32)).add
            (aemeasurable_finset_sup' (Finset.range (n + 1)) hI
              (fun i ω ↦ (f (x i ω) + e i ω) -
                32 * dist (toSnowflaking (x (n + 1) ω) : S) (toSnowflaking (x i ω)))
              fun i hi ↦ (hy_m i hi).sub ((hdist_m i hi).const_mul 32))).div_const 2
        exact continuous_abs.measurable.comp_aemeasurable
          ((hf_m.comp (hx_m (n + 1))).aemeasurable.sub him)
      have he_bdd : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range (n + 1), |e i ω| ≤ 1 :=
        (eventually_all_finset (Finset.range (n + 1))).mpr fun i _ ↦ by
          filter_upwards [(isGeneralNoise_iff e P 1).mp he_noise.isGeneralNoise |>.2.2.2.1 i]
            with ω hω using abs_le.mpr hω
      have hG_int : Integrable G P := by
        refine Integrable.mono' (integrable_const (9 : ℝ)) hG_aem.aestronglyMeasurable ?_
        filter_upwards [he_bdd] with ω heω
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        let s' : ℕ → S := fun i ↦ toSnowflaking (x i ω)
        let y' : ℕ → ℝ := fun i ↦ f (x i ω) + e i ω
        obtain ⟨i₀, hi₀, hce⟩ :=
          Finset.exists_mem_eq_inf' hI fun i ↦ y' i + 32 * dist (s' (n + 1)) (s' i)
        obtain ⟨i₁, hi₁, hfl⟩ :=
          Finset.exists_mem_eq_sup' hI fun i ↦ y' i - 32 * dist (s' (n + 1)) (s' i)
        have hc1 : lipschitzCeiling (Finset.range (n + 1)) hI s' y' 32 (s' (n + 1)) ≤
            y' i₁ + 32 * dist (s' (n + 1)) (s' i₁) := by
          rw [lipschitzCeiling_def]
          exact Finset.inf'_le (fun i ↦ y' i + 32 * dist (s' (n + 1)) (s' i)) hi₁
        have hf1 : y' i₀ - 32 * dist (s' (n + 1)) (s' i₀) ≤
            lipschitzFloor (Finset.range (n + 1)) hI s' y' 32 (s' (n + 1)) := by
          rw [lipschitzFloor_def]
          exact Finset.le_sup' (fun i ↦ y' i - 32 * dist (s' (n + 1)) (s' i)) hi₀
        have hc0 : lipschitzCeiling (Finset.range (n + 1)) hI s' y' 32 (s' (n + 1)) =
            y' i₀ + 32 * dist (s' (n + 1)) (s' i₀) := by rw [lipschitzCeiling_def, hce]
        have hf0 : lipschitzFloor (Finset.range (n + 1)) hI s' y' 32 (s' (n + 1)) =
            y' i₁ - 32 * dist (s' (n + 1)) (s' i₁) := by rw [lipschitzFloor_def, hfl]
        have hi₀_b := abs_le.mp (heω i₀ hi₀); have hi₁_b := abs_le.mp (heω i₁ hi₁)
        have hinterp_abs : |lipschitzInterp (X := S) (Finset.range (n + 1)) hI s' y' 32
            (s' (n + 1))| ≤ 5 := by
          rw [lipschitzInterp_def, abs_le]
          constructor <;> linarith [(hf_range (x i₀ ω)).1, (hf_range (x i₁ ω)).2]
        have htri := abs_sub (f (x (n + 1) ω)) (lipschitzInterp (X := S) (Finset.range (n + 1)) hI
          s' y' 32 (s' (n + 1)))
        rw [abs_of_nonneg (hf_range _).1] at htri; linarith [(hf_range (x (n + 1) ω)).2]
      have hG_ge : ∀ᵐ ω ∂(P.restrict E_m), (3 / 4 : ℝ) ≤ G ω := by
        rw [ae_restrict_iff' hE_meas]
        filter_upwards [he_bdd] with ω heω hωE
        have hω0 : ω 0 ∈ Set.Icc (23 / 64 : ℝ) (3 / 8) := by
          simpa [S_ev, Z] using Set.mem_iInter₂.mp hωE 0 (Finset.mem_range.mpr (by omega))
        have hωm2 : ω (2 * (m + 2)) ∈ Set.Icc (15 / 32 : ℝ) (17 / 32) := by
          simpa [S_ev, Z] using Set.mem_iInter₂.mp hωE (m + 2) (Finset.mem_range.mpr (by omega))
        have hx_n1 : x (n + 1) ω 0 = ω (2 * (m + 2)) := by simp [x, hn_succ, towerIdx_tower]
        have hx0 : x 0 ω 0 = ω 0 := by simp [x, towerIdx]
        have hf_n1 : 3 ≤ f (x (n + 1) ω) := by
          rw [show f (x (n + 1) ω) = 32 * max 0 (1 / 8 - |ω (2 * (m + 2)) - 1 / 2|) by
            simp [f, hx_n1]]
          have habs : |ω (2 * (m + 2)) - 1 / 2| ≤ 1 / 32 :=
            abs_le.mpr ⟨by linarith [hωm2.1], by linarith [hωm2.2]⟩
          linarith [le_max_right (0 : ℝ) (1 / 8 - |ω (2 * (m + 2)) - 1 / 2|)]
        have hdist_0 : dist (toSnowflaking (x (n + 1) ω) : S)
            (toSnowflaking (x 0 ω)) ≤ 11 / 64 := by
          rw [Metric.Snowflaking.dist_toSnowflaking_toSnowflaking, Real.rpow_one, dist_eq_norm,
            PiLp.norm_eq_of_L1, Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs, hx_n1, hx0,
            abs_le]
          exact ⟨by linarith [hωm2.1, hω0.2], by linarith [hωm2.2, hω0.1]⟩
        have hf_x0 : f (x 0 ω) = 0 := by
          have : 1 / 8 ≤ |ω 0 - 1 / 2| := le_trans (by linarith [hω0.2]) (neg_le_abs _)
          dsimp only [f]; rw [hx0, max_eq_left (by linarith)]; norm_num
        have hceil : lipschitzCeiling (X := S) (Finset.range (n + 1)) hI
            (fun i ↦ toSnowflaking (x i ω)) (fun i ↦ f (x i ω) + e i ω) 32
            (toSnowflaking (x (n + 1) ω)) ≤ 13 / 2 := by
          have hi0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
          rw [lipschitzCeiling_def]; refine (Finset.inf'_le _ hi0).trans ?_
          linarith [(abs_le.mp (heω 0 hi0)).2]
        have hfloor : lipschitzFloor (X := S) (Finset.range (n + 1)) hI
            (fun i ↦ toSnowflaking (x i ω)) (fun i ↦ f (x i ω) + e i ω) 32
            (toSnowflaking (x (n + 1) ω)) ≤ -2 := by
          rw [lipschitzFloor_def, Finset.sup'_le_iff]; intro i hi
          have hi_lt : towerIdx i < m + 2 := towerIdx_lt_of_lt (hn_succ ▸ Finset.mem_range.mp hi)
          have hfi : f (x i ω) = 0 ∧
              3 / 32 ≤ dist (toSnowflaking (x (n + 1) ω) : S) (toSnowflaking (x i ω)) := by
            rw [Metric.Snowflaking.dist_toSnowflaking_toSnowflaking, Real.rpow_one, dist_eq_norm,
              PiLp.norm_eq_of_L1, Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs, hx_n1]
            change f (x i ω) = 0 ∧ 3 / 32 ≤ |ω (2 * (m + 2)) - ω (2 * towerIdx i)|
            rcases Nat.eq_zero_or_pos (towerIdx i) with hz | hpos
            · have hle : 1 / 8 - |ω 0 - 1 / 2| ≤ 0 := by
                have hneg : (1 / 8 : ℝ) ≤ -(ω 0 - 1 / 2) := by linarith [hω0.2]
                linarith [hneg.trans (neg_le_abs (ω 0 - 1 / 2))]
              have hfx0 : f (x i ω) = 0 := by
                change 32 * max 0 (1 / 8 - |ω (2 * towerIdx i) - 1 / 2|) = 0
                rw [hz, mul_zero, max_eq_left hle]; norm_num
              rw [hz, mul_zero]
              exact ⟨hfx0, le_trans (by linarith [hωm2.1, hω0.2]) (le_abs_self _)⟩
            · have hωj : ω (2 * towerIdx i) ∈ Set.Icc (5 / 8 : ℝ) 1 := by
                have hj := Set.mem_iInter₂.mp hωE (towerIdx i) (Finset.mem_range.mpr (by omega))
                have hS : S_ev (towerIdx i) = Set.Icc (5 / 8 : ℝ) 1 := by
                  dsimp [S_ev]; split_ifs <;> first | omega | rfl
                dsimp [Z] at hj; rw [hS] at hj; exact hj
              have hle : 1 / 8 - |ω (2 * towerIdx i) - 1 / 2| ≤ 0 := by
                have hpos' : (1 / 8 : ℝ) ≤ ω (2 * towerIdx i) - 1 / 2 := by linarith [hωj.1]
                linarith [hpos'.trans (le_abs_self (ω (2 * towerIdx i) - 1 / 2))]
              have hfx0 : f (x i ω) = 0 := by
                change 32 * max 0 (1 / 8 - |ω (2 * towerIdx i) - 1 / 2|) = 0
                rw [max_eq_left hle]; norm_num
              exact ⟨hfx0, le_trans (by linarith [hωj.1, hωm2.2]) (neg_le_abs _)⟩
          linarith [(abs_le.mp (heω i hi)).2]
        have hinterp : lipschitzInterp (X := S) (Finset.range (n + 1)) hI
            (fun i ↦ toSnowflaking (x i ω)) (fun i ↦ f (x i ω) + e i ω) 32
            (toSnowflaking (x (n + 1) ω)) ≤ 9 / 4 := by
          rw [lipschitzInterp_def]; linarith
        change 3 / 4 ≤ |f (x (n + 1) ω) - _|; exact le_trans (by linarith) (le_abs_self _)
      have hint_ge : (9 / 32768 : ℝ) * ((3 / 8 : ℝ) ^ m) ≤ ∫ ω, G ω ∂P := calc
        (9 / 32768 : ℝ) * ((3 / 8 : ℝ) ^ m) = (3 / 4 : ℝ) * P.real E_m := by rw [hE_prob]; ring
        _ = ∫ _ in E_m, (3 / 4 : ℝ) ∂P := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω in E_m, G ω ∂P := setIntegral_mono_ae_restrict
            (integrableOn_const (hs := measure_ne_top P E_m)) hG_int.integrableOn hG_ge
        _ ≤ ∫ ω, G ω ∂P := setIntegral_le_integral hG_int (ae_of_all _ fun _ ↦ abs_nonneg _)
      have hn_two : 2 ≤ n := le_trans (Nat.le_self_pow (by omega) 2) hn_ge
      have hconv_le : convRateSeq 1 1 1 n ≤ 2 / ((4 : ℝ) ^ m) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hn4 : ((4 : ℝ) ^ m) ^ 4 ≤ (n : ℝ) := by
          have hpow4 : ((4 : ℕ) ^ m) ^ 4 = 2 ^ (8 * m) := by
            rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]; congr 1; ring
          exact_mod_cast (hpow4.symm ▸ hn_ge)
        have hsqrt_n : ((4 : ℝ) ^ m) ^ 2 ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le (by
          linarith [hn4, show (((4 : ℝ) ^ m) ^ 2) ^ 2 = ((4 : ℝ) ^ m) ^ 4 by ring])
        have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
          have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)
          rw [← Real.sq_sqrt hn_pos.le, Real.log_pow]; norm_num; linarith
        have hfrac : Real.log (n : ℝ) / (n : ℝ) ≤ 4 / ((4 : ℝ) ^ m) ^ 2 := by
          have h2 : 2 * Real.sqrt (n : ℝ) / (n : ℝ) = 2 / Real.sqrt (n : ℝ) := by
            rw [eq_div_iff (Real.sqrt_ne_zero'.mpr hn_pos), div_mul_eq_mul_div, mul_assoc 2,
              Real.mul_self_sqrt hn_pos.le, mul_div_cancel_right₀ _ hn_pos.ne']
          exact (((div_le_div_of_nonneg_right hlog_le hn_pos.le).trans_eq h2).trans
            (div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt_n)).trans
            (div_le_div_of_nonneg_right (by norm_num) (by positivity))
        have hrhs : (4 / ((4 : ℝ) ^ m) ^ 2) ^ (1 / 2 : ℝ) = 2 / ((4 : ℝ) ^ m) := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_sq (by positivity),
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [show convRateSeq 1 1 1 n = (Real.log (n : ℝ) / (n : ℝ)) ^ (1 / 2 : ℝ) by
          rw [convRateSeq_def]; norm_num]
        exact (Real.rpow_le_rpow (div_nonneg (Real.log_nonneg (by
          exact_mod_cast (by omega : 1 ≤ n))) hn_pos.le) hfrac (by norm_num)).trans_eq hrhs
      have hconv_pos : 0 < convRateSeq 1 1 1 n := convRateSeq_pos_of_two_le 1 hn_two
      have hinv_ge : (4 : ℝ) ^ m / 2 ≤ (convRateSeq 1 1 1 n)⁻¹ := by
        rw [show (4 : ℝ) ^ m / 2 = (2 / (4 : ℝ) ^ m)⁻¹ by rw [inv_div]]
        exact inv_anti₀ hconv_pos hconv_le
      calc (9 / 65536 : ℝ) * ((3 / 2 : ℝ) ^ m)
          = ((4 : ℝ) ^ m / 2) * ((9 / 32768 : ℝ) * ((3 / 8 : ℝ) ^ m)) := by
            rw [show ((4 : ℝ) ^ m / 2) * ((9 / 32768 : ℝ) * ((3 / 8 : ℝ) ^ m)) =
                (9 / 65536 : ℝ) * ((4 : ℝ) ^ m * (3 / 8 : ℝ) ^ m) by ring, ← mul_pow]; norm_num
        _ ≤ (convRateSeq 1 1 1 n)⁻¹ * ∫ ω, G ω ∂P :=
            mul_le_mul hinv_ge hint_ge (by positivity) (by positivity)
        _ ≤ C := hN₀ n hmN
    obtain ⟨m₀, hm₀⟩ := (Filter.tendsto_atTop_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1 : ℝ) < 3 / 2))) (C * (65536 / 9 : ℝ) + 1)
    let m : ℕ := max m₀ (max 3 N₀)
    have hpow_m : m ≤ 2 ^ (2 ^ (m + 2)) - 1 := by
      have h1 : m + 2 < 2 ^ (m + 2) := Nat.lt_two_pow_self
      have h2 : 2 ^ (m + 2) < 2 ^ (2 ^ (m + 2)) := Nat.lt_two_pow_self
      omega
    have hbd := hmain m (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hpow_m)
    have hm_large := hm₀ m (le_max_left _ _)
    linarith

end MarkovRegularSamplingErratum

end Papers.arxiv_2310_07039
