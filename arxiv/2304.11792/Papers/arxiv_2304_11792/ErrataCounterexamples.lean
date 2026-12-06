
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongci Hang, Xiang Li, Dunyan Yan, "Mixed
   radial-angular bounds for Hardy-type operators on Heisenberg groups", arXiv:2304.11792,
   https://arxiv.org/abs/2304.11792. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11792.Operators

import Papers.arxiv_2304_11792.HardyBounds
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Genuine-Carrier Counterexamples for Compiled Errata in `arXiv:2304.11792v1`

This module formalizes counterexamples on `HeisenbergGroupN n` demonstrating the mathematical
inaccuracies documented in `README.md#formalization-notes`:

1. **Factor-of-$2$ error in the Korányi unit-ball volume $\Omega_Q$ and norm constants**
   (`main.tex:115, 163, 169, 290, 297`): at $n = 1$ ($Q = 4$), the paper's formula
   $\Omega_Q^{\text{paper}} = \frac{2\pi^{n+1/2}\Gamma(n/2)}{(n+1)\Gamma(n)\Gamma((n+1)/2)}$
   evaluates to $\pi^2$, whereas the true Haar volume of $B(1, 1) \subset \mathbf{H}_1$ is
   $\pi^2 / 2$, shifting the sharp operator norms in Theorems 1–4 by a factor of
   $2^{1/\bar p_2 - 1/\bar p_1} \ne 1$ whenever $\bar p_1 \ne \bar p_2$.
2. **Failure of boundedness for $\mathcal{H}_{hw}$ and $\mathcal{H}^*_{hw}$ when
   $\bar p_2 > \bar p_1$** (`main.tex:288, 295, 305`): because $\mathcal{H}_{hw}$ and
   $\mathcal{H}^*_{hw}$ act purely along radial dilations and preserve angular factors
   $u(\theta)$, for every $n \ge 1$, $1 < p < \infty$, and $1 \le \bar p_1 < \bar p_2 < \infty$,
   the admissible strictly positive weight `erratum2Weight n` ($w(t) = t^Q$ on $(0, 1]$ and
   $w(0) = 1$, satisfying the `IntegrableOn` weight-integrability qualifiers of Theorems 3
   and 4 for all $1 < p < \infty$) yields explicit functions
   $f \in L^p_{|x|_h} L^{\bar p_1}_\theta(\mathbf{H}_n)$ such that
   $\mathcal{H}_{hw} f \notin L^p_{|x|_h} L^{\bar p_2}_\theta(\mathbf{H}_n)$ and
   $\mathcal{H}^*_{hw} f \notin L^p_{|x|_h} L^{\bar p_2}_\theta(\mathbf{H}_n)$.

## Main declarations

* `Papers.arxiv_2304_11792.paperOmegaQ`, `Papers.arxiv_2304_11792.paperOmegaQ_def`.
* `Papers.arxiv_2304_11792.erratum1_unitKoranyiBallVol_n1`,
  `Papers.arxiv_2304_11792.erratum1_sharp_bound_factor_two_n1`,
  `Papers.arxiv_2304_11792.erratum1_sharp_bound_factor_two_n2`.
* `Papers.arxiv_2304_11792.erratum2Weight`, `Papers.arxiv_2304_11792.erratum2Weight_def`,
  `Papers.arxiv_2304_11792.erratum2_weightedHardyOp_unbounded_of_weight`,
  `Papers.arxiv_2304_11792.erratum2_weightedCesaroOp_unbounded_of_weight`,
  `Papers.arxiv_2304_11792.erratum2_weightedHardyOp_unbounded_of_lt`,
  `Papers.arxiv_2304_11792.erratum2_weightedCesaroOp_unbounded_of_lt`.
-/

public section

open Filter Function HeisenbergGroupN MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2304_11792

/-! ### 1. Erratum 1: Factor-of-2 Discrepancy in $\Omega_Q$ and Norm Constants -/

section ErratumOne

/-- The closed-form expression written for $\Omega_Q$ in `main.tex:115`, which carries an extra
factor of $2$ relative to the true Korányi unit-ball volume `unitKoranyiBallVol n`. -/
@[expose] noncomputable def paperOmegaQ (n : ℕ) : ℝ :=
  (2 * Real.pi ^ ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) / 2)) /
    (((n : ℝ) + 1) * Real.Gamma n * Real.Gamma (((n : ℝ) + 1) / 2))

/-- Definitional unfolding of `paperOmegaQ`. -/
theorem paperOmegaQ_def (n : ℕ) :
    paperOmegaQ n =
      (2 * Real.pi ^ ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) / 2)) /
        (((n : ℝ) + 1) * Real.Gamma n * Real.Gamma (((n : ℝ) + 1) / 2)) := rfl

/-- At $n = 1$, the paper's formula `paperOmegaQ 1` evaluates to $\pi^2$, which is twice the
actual volume $\pi^2 / 2$ of the Korányi unit ball `Metric.ball (1 : HeisenbergGroupN 1) 1`. -/
theorem erratum1_unitKoranyiBallVol_n1 :
    paperOmegaQ 1 = Real.pi ^ 2 ∧
    (unitKoranyiBallVol 1).toReal = Real.pi ^ 2 / 2 ∧
    paperOmegaQ 1 = 2 * (unitKoranyiBallVol 1).toReal ∧
    paperOmegaQ 1 ≠ (unitKoranyiBallVol 1).toReal := by
  have hvol : (unitKoranyiBallVol 1).toReal = Real.pi ^ 2 / 2 := unitKoranyiBallVol_toReal_one
  have hgamma : (unitKoranyiBallVol 1).toReal =
      (Real.pi ^ ((1 : ℕ) + 1 / 2 : ℝ) * Real.Gamma ((1 : ℕ) / 2 : ℝ)) /
        (((1 : ℕ) + 1 : ℝ) * Real.Gamma (1 : ℕ) * Real.Gamma (((1 : ℕ) + 1) / 2 : ℝ)) :=
    unitKoranyiBallVol_toReal_eq_gamma (by norm_num)
  have hpaper : paperOmegaQ 1 = Real.pi ^ 2 := by
    rw [paperOmegaQ_def]
    have heq : (2 * Real.pi ^ (((1 : ℕ) : ℝ) + 1 / 2) * Real.Gamma (((1 : ℕ) : ℝ) / 2)) /
        ((((1 : ℕ) : ℝ) + 1) * Real.Gamma (1 : ℕ) * Real.Gamma ((((1 : ℕ) : ℝ) + 1) / 2)) =
        2 * ((Real.pi ^ ((1 : ℕ) + 1 / 2 : ℝ) * Real.Gamma ((1 : ℕ) / 2 : ℝ)) /
          (((1 : ℕ) + 1 : ℝ) * Real.Gamma (1 : ℕ) * Real.Gamma (((1 : ℕ) + 1) / 2 : ℝ))) := by
      ring
    rw [heq, ← hgamma, hvol]
    ring
  have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  refine ⟨hpaper, hvol, ?_, ?_⟩
  · rw [hpaper, hvol]; ring
  · rw [hpaper, hvol]; intro h; apply hpi2; linarith

/-- At $n = 1$, $p = 2$, $\bar p_1 = 2$, $\bar p_2 = 4$, the paper's constant
$\frac{p}{p - 1} (Q\,\Omega_Q^{\text{paper}})^{1/\bar p_2 - 1/\bar p_1}$ in Theorem 1
(`main.tex:163`) differs from the true sharp operator norm of $\mathcal{H}_h$. -/
theorem erratum1_sharp_bound_factor_two_n1 :
    mixedOpNorm 1 (ENNReal.ofReal 2) (ENNReal.ofReal 2) (ENNReal.ofReal 4) (hardyOp 1) ≠
      (2 / (2 - 1 : ℝ)) * (4 * paperOmegaQ 1) ^ ((4 : ℝ)⁻¹ - (2 : ℝ)⁻¹) := by
  rw [hardyOp_sharp_bound (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) ≤ 2)
    (by norm_num : (1 : ℝ) ≤ 4), koranyiSphereArea_one, erratum1_unitKoranyiBallVol_n1.1]
  intro heq
  have h2 : (2 / (2 - 1 : ℝ)) = 2 := by norm_num
  have hexp : (4 : ℝ)⁻¹ - (2 : ℝ)⁻¹ = -(1 / 4 : ℝ) := by norm_num
  rw [h2, hexp] at heq
  have hcancel : (2 * Real.pi ^ 2) ^ (-(1 / 4 : ℝ)) = (4 * Real.pi ^ 2) ^ (-(1 / 4 : ℝ)) :=
    mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) heq
  have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hlt : 2 * Real.pi ^ 2 < 4 * Real.pi ^ 2 := by linarith
  have hpow_lt : (4 * Real.pi ^ 2) ^ (-(1 / 4 : ℝ)) < (2 * Real.pi ^ 2) ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_lt_rpow_of_neg (by positivity) hlt (by norm_num)
  exact hpow_lt.ne hcancel.symm

/-- At $n = 2$ (satisfying $n \ge 2$ in Theorem 1, `main.tex:161`), $Q = 6$, $p = 2$,
$\bar p_1 = 2$, $\bar p_2 = 4$, the paper's constant
$\frac{p}{p - 1} (Q\,\Omega_Q^{\text{paper}})^{1/\bar p_2 - 1/\bar p_1}$ in Theorem 1
(`main.tex:163`) differs from the true sharp operator norm of $\mathcal{H}_h$. -/
theorem erratum1_sharp_bound_factor_two_n2 :
    mixedOpNorm 2 (ENNReal.ofReal 2) (ENNReal.ofReal 2) (ENNReal.ofReal 4) (hardyOp 2) ≠
      (2 / (2 - 1 : ℝ)) * (6 * paperOmegaQ 2) ^ ((4 : ℝ)⁻¹ - (2 : ℝ)⁻¹) := by
  rw [hardyOp_sharp_bound_gamma (by norm_num : 1 ≤ 2) (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) ≤ 4), paperOmegaQ_def]
  intro heq
  have h2 : (2 / (2 - 1 : ℝ)) = 2 := by norm_num
  have hexp : (4 : ℝ)⁻¹ - (2 : ℝ)⁻¹ = -(1 / 4 : ℝ) := by norm_num
  rw [h2, hexp] at heq
  let A : ℝ := (2 * Real.pi ^ ((2 : ℕ) + 1 / 2 : ℝ) * Real.Gamma ((2 : ℕ) / 2 : ℝ)) /
    (Real.Gamma (2 : ℕ) * Real.Gamma (((2 : ℕ) + 1) / 2 : ℝ))
  have hA_pos : 0 < A := by
    dsimp only [A]
    exact div_pos (mul_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos Real.pi_pos _))
      (Real.Gamma_pos_of_pos (by norm_num)))
      (mul_pos (Real.Gamma_pos_of_pos (by norm_num)) (Real.Gamma_pos_of_pos (by norm_num)))
  have hpaper : 6 * ((2 * Real.pi ^ (((2 : ℕ) : ℝ) + 1 / 2) * Real.Gamma (((2 : ℕ) : ℝ) / 2)) /
      ((((2 : ℕ) : ℝ) + 1) * Real.Gamma (2 : ℕ) *
        Real.Gamma ((((2 : ℕ) : ℝ) + 1) / 2))) = 2 * A := by
    dsimp only [A]; norm_num; ring
  have hcancel : A ^ (-(1 / 4 : ℝ)) = (2 * A) ^ (-(1 / 4 : ℝ)) := by
    have heq' := mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) heq
    simpa only [hpaper] using heq'
  have hpow_lt : (2 * A) ^ (-(1 / 4 : ℝ)) < A ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_lt_rpow_of_neg hA_pos (by linarith) (by norm_num)
  exact hpow_lt.ne hcancel.symm

end ErratumOne

/-! ### 2. Erratum 2: Unboundedness of $\mathcal{H}_{hw}$ and $\mathcal{H}^*_{hw}$ for
$\bar p_2 > \bar p_1$ -/

section ErratumTwo

private lemma tendsto_ball_koranyiSurface_zero {n : ℕ} [NeZero n]
    (ω₀ : Metric.sphere (1 : HeisenbergGroupN n) 1) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun k : ℕ ↦ koranyiSurfaceMeasure n (Metric.ball ω₀ (min r (1 / (k + 1 : ℝ)))))
      atTop (𝓝 0) := by
  let B : ℕ → Set (Metric.sphere (1 : HeisenbergGroupN n) 1) :=
    fun k ↦ Metric.ball ω₀ (min r (1 / (k + 1 : ℝ)))
  have hB_anti : Antitone B := fun i j hij ↦ Metric.ball_subset_ball <|
    min_le_min le_rfl <| one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hB_inter : (⋂ k : ℕ, B k) = {ω₀} := by
    ext ω
    simp only [Set.mem_iInter, B, Metric.mem_ball, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun h k ↦ by subst h; rw [dist_self]; exact lt_min hr (by positivity)⟩
    by_contra hne
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
    exact absurd (lt_of_lt_of_le (h k) (min_le_right _ _)) (not_lt.mpr hk.le)
  have hmeas : ∀ k, NullMeasurableSet (B k) (koranyiSurfaceMeasure n) := fun k ↦
    (isOpen_ball (x := ω₀) (ε := min r (1 / (k + 1 : ℝ)))).measurableSet.nullMeasurableSet
  have h := tendsto_measure_iInter_atTop (μ := koranyiSurfaceMeasure n) hmeas hB_anti
    ⟨0, measure_ne_top _ _⟩
  simpa only [Function.comp_def, B, hB_inter, measure_singleton] using h

private lemma exists_smaller_ball_surface {n : ℕ} [NeZero n]
    (ω₀ : Metric.sphere (1 : HeisenbergGroupN n) 1) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ r' : ℝ, 0 < r' ∧ r' < r ∧ (koranyiSurfaceMeasure n).real (Metric.ball ω₀ r') < δ := by
  have htend := tendsto_ball_koranyiSurface_zero ω₀ (r := r / 2) (by positivity)
  have htend_real : Tendsto (fun k : ℕ ↦
      (koranyiSurfaceMeasure n).real (Metric.ball ω₀ (min (r / 2) (1 / (k + 1 : ℝ)))))
      atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
  obtain ⟨k, hk⟩ := (htend_real.eventually (gt_mem_nhds hδ)).exists
  refine ⟨min (r / 2) (1 / (k + 1 : ℝ)), lt_min (by positivity) (by positivity),
    (min_le_left _ _).trans_lt (by linarith), hk⟩

private lemma exists_annulus_surface {n : ℕ} [NeZero n]
    (ω₀ : Metric.sphere (1 : HeisenbergGroupN n) 1) {r : ℝ} (hr : 0 < r) :
    ∃ s : ℝ, 0 < s ∧ s < r ∧ (Metric.ball ω₀ r \ Metric.closedBall ω₀ s).Nonempty := by
  have hpos : 0 < koranyiSurfaceMeasure n (Metric.ball ω₀ r) :=
    isOpen_ball.measure_pos _ ⟨ω₀, Metric.mem_ball_self hr⟩
  have hne : (Metric.ball ω₀ r \ {ω₀}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    have hle := (measure_mono hempty).trans_eq (measure_singleton (μ := koranyiSurfaceMeasure n) ω₀)
    exact (not_le.mpr hpos) hle
  obtain ⟨ω, hω_ball, hω_ne⟩ := hne
  have hd_pos : 0 < dist ω ω₀ := dist_pos.mpr hω_ne
  have hd_lt : dist ω ω₀ < r := Metric.mem_ball.mp hω_ball
  refine ⟨dist ω ω₀ / 2, by positivity, by linarith, ⟨ω, hω_ball, ?_⟩⟩
  rw [Metric.mem_closedBall, not_le]; linarith

private lemma exists_nonneg_angular_separation {n : ℕ} (hn : 1 ≤ n)
    {pBar1 pBar2 : ℝ≥0∞} (hpBar1 : 0 < pBar1) (hpBar2 : pBar2 < ∞) (hlt : pBar1 < pBar2) :
    ∃ u : Metric.sphere (1 : HeisenbergGroupN n) 1 → ℝ,
      Measurable u ∧ (∀ ω, 0 ≤ u ω) ∧
      MemLp u pBar1 (koranyiSurfaceMeasure n) ∧
      eLpNorm u pBar2 (koranyiSurfaceMeasure n) = ∞ := by
  have : NeZero n := ⟨by omega⟩
  let ω₀ : Metric.sphere (1 : HeisenbergGroupN n) 1 :=
    ⟨⟨0, 0, 1⟩, mem_sphere_one_iff.mpr (by rw [koranyiNorm_def]; simp)⟩
  let q1 : ℝ := pBar1.toReal
  let q2 : ℝ := pBar2.toReal
  have hq1_pos : 0 < q1 := ENNReal.toReal_pos hpBar1.ne' (hlt.trans hpBar2).ne
  have hq2_pos : 0 < q2 := ENNReal.toReal_pos (hpBar1.trans hlt).ne' hpBar2.ne
  have hq1_lt_q2 : q1 < q2 := ENNReal.toReal_strict_mono hpBar2.ne hlt
  let β : ℝ := 1 - q1 / q2
  have hβ_pos : 0 < β := sub_pos.mpr ((div_lt_one hq2_pos).mpr hq1_lt_q2)
  let δ : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(k : ℝ) / β)
  have hδ : ∀ k, 0 < δ k := fun k ↦ Real.rpow_pos_of_pos zero_lt_two _
  let step : ∀ (r : ℝ), 0 < r → ∀ (d : ℝ), 0 < d →
      { p : ℝ × ℝ // 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < r ∧
        (koranyiSurfaceMeasure n).real (Metric.ball ω₀ p.1) < d ∧
        (Metric.ball ω₀ p.1 \ Metric.closedBall ω₀ p.2).Nonempty } := fun r hr d hd ↦
    let r' := (exists_smaller_ball_surface ω₀ hr hd).choose
    have hr' := (exists_smaller_ball_surface ω₀ hr hd).choose_spec
    let s' := (exists_annulus_surface ω₀ hr'.1).choose
    have hs' := (exists_annulus_surface ω₀ hr'.1).choose_spec
    ⟨(r', s'), hs'.1, hs'.2.1, hr'.2.1, hr'.2.2, hs'.2.2⟩
  let AnnData (k : ℕ) := { p : ℝ × ℝ // 0 < p.2 ∧ p.2 < p.1 ∧
    (koranyiSurfaceMeasure n).real (Metric.ball ω₀ p.1) < δ k ∧
    (Metric.ball ω₀ p.1 \ Metric.closedBall ω₀ p.2).Nonempty }
  let annSeq : ∀ k : ℕ, AnnData k := fun k ↦ by
    induction k with
    | zero =>
      let p0 := step 1 zero_lt_one (δ 0) (hδ 0)
      exact ⟨p0.1, p0.2.1, p0.2.2.1, p0.2.2.2.2⟩
    | succ k prev =>
      let pk := step prev.1.2 prev.2.1 (δ (k + 1)) (hδ (k + 1))
      exact ⟨pk.1, pk.2.1, pk.2.2.1, pk.2.2.2.2⟩
  let r : ℕ → ℝ := fun k ↦ (annSeq k).1.1
  let s : ℕ → ℝ := fun k ↦ (annSeq k).1.2
  let A : ℕ → Set (Metric.sphere (1 : HeisenbergGroupN n) 1) :=
    fun k ↦ Metric.ball ω₀ (r k) \ Metric.closedBall ω₀ (s k)
  have hr_step : ∀ k, r (k + 1) < s k := fun k ↦
    (step (annSeq k).1.2 (annSeq k).2.1 (δ (k + 1)) (hδ (k + 1))).2.2.2.1
  have hr_mono : ∀ {j k : ℕ}, j < k → r k < s j := by
    intro j k hjk
    induction k with
    | zero => omega
    | succ m ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hjm | rfl
      · exact (hr_step m).trans ((annSeq m).2.2.1.trans (ih hjm))
      · exact hr_step j
  have hA_disj : Pairwise (Disjoint on A) := fun j k hjk ↦ by
    have hlt' : ∀ {a b : ℕ}, a < b → Disjoint (A a) (A b) := fun {a b} hab ↦ by
      rw [Set.disjoint_left]; intro ω hωa hωb
      have h1 : s a < dist ω ω₀ := by simpa [A, Metric.mem_closedBall] using hωa.2
      linarith [Metric.mem_ball.mp hωb.1, hr_mono hab]
    exact (lt_or_gt_of_ne hjk).elim hlt' fun h ↦ (hlt' h).symm
  have hA_open : ∀ k, IsOpen (A k) := fun k ↦ isOpen_ball.sdiff isClosed_closedBall
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦ (hA_open k).measurableSet
  have hA_pos : ∀ k, 0 < (koranyiSurfaceMeasure n).real (A k) := fun k ↦
    ENNReal.toReal_pos ((hA_open k).measure_ne_zero _ (annSeq k).2.2.2.2)
      (measure_ne_top (koranyiSurfaceMeasure n) _)
  have hA_lt_δ : ∀ k, (koranyiSurfaceMeasure n).real (A k) < δ k := fun k ↦
    (ENNReal.toReal_mono (measure_ne_top (koranyiSurfaceMeasure n) _)
      (measure_mono Set.sdiff_subset)).trans_lt (annSeq k).2.2.2.1
  let c : ℕ → ℝ := fun k ↦ (koranyiSurfaceMeasure n).real (A k) ^ (-1 / q2)
  have hc_pos : ∀ k, 0 < c k := fun k ↦ Real.rpow_pos_of_pos (hA_pos k) _
  let u : Metric.sphere (1 : HeisenbergGroupN n) 1 → ℝ :=
    fun ω ↦ ∑' k : ℕ, (A k).indicator (fun _ ↦ c k) ω
  have hu_meas : Measurable u := by
    have hsum : Tendsto (fun N : ℕ ↦ fun ω ↦ ∑ k ∈ Finset.range N, (A k).indicator (fun _ ↦ c k) ω)
        atTop (𝓝 u) := by
      rw [tendsto_pi_nhds]; intro ω
      by_cases hex : ∃ k, ω ∈ A k
      · obtain ⟨k₀, hk₀⟩ := hex
        have hsumm : Summable fun k : ℕ ↦ (A k).indicator (fun _ ↦ c k) ω :=
          summable_of_ne_finset_zero (s := {k₀}) fun k hk ↦ by
            have hnot : ω ∉ A k := fun hmem ↦
              Set.disjoint_left.mp (hA_disj (Ne.symm (by simpa using hk))) hk₀ hmem
            simp [hnot]
        exact hsumm.hasSum.tendsto_sum_nat
      · push Not at hex
        exact (summable_of_ne_finset_zero (s := ∅) fun k _ ↦ by simp [hex k]).hasSum.tendsto_sum_nat
    exact measurable_of_tendsto_metrizable
      (fun N ↦ Finset.measurable_sum _ fun k _ ↦ measurable_const.indicator (hA_meas k)) hsum
  have hu_nonneg : ∀ ω, 0 ≤ u ω := fun ω ↦
    tsum_nonneg fun k ↦ Set.indicator_nonneg (fun _ _ ↦ (hc_pos k).le) ω
  have hu_enorm_rpow : ∀ (q : ℝ) (hq : 0 < q) (ω : Metric.sphere (1 : HeisenbergGroupN n) 1),
      ‖u ω‖ₑ ^ q = ∑' k : ℕ, (A k).indicator (fun _ ↦ ENNReal.ofReal (c k ^ q)) ω := by
    intro q hq ω
    by_cases hex : ∃ k₀, ω ∈ A k₀
    · obtain ⟨k₀, hk₀⟩ := hex
      have huniq : ∀ k, k ≠ k₀ → (A k).indicator (fun _ ↦ c k) ω = 0 := fun k hk ↦ by
        simp [Set.disjoint_left.mp (hA_disj hk.symm) hk₀]
      have huniq_e : ∀ k, k ≠ k₀ →
          (A k).indicator (fun _ ↦ ENNReal.ofReal (c k ^ q)) ω = 0 := fun k hk ↦ by
        simp [Set.disjoint_left.mp (hA_disj hk.symm) hk₀]
      have hu_eq : u ω = c k₀ := by
        rw [show u ω = ∑' k, (A k).indicator (fun _ ↦ c k) ω from rfl,
          tsum_eq_single k₀ huniq, Set.indicator_of_mem hk₀]
      rw [hu_eq, tsum_eq_single k₀ huniq_e, Set.indicator_of_mem hk₀,
        Real.eNorm_eq_ofReal_abs, abs_of_pos (hc_pos k₀),
        ENNReal.ofReal_rpow_of_pos (hc_pos k₀)]
    · push Not at hex
      have hu0 : u ω = 0 := by simp [u, hex]
      simp [hu0, hex, ENNReal.zero_rpow_of_pos hq]
  have hu_L1 : MemLp u pBar1 (koranyiSurfaceMeasure n) := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hpBar1.ne' (hlt.trans hpBar2).ne
      hu_meas.aestronglyMeasurable]
    refine ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hq1_pos).le ?_
    have hu_rpow_eq : (fun ω ↦ ‖u ω‖ₑ ^ q1) =
        fun ω ↦ ∑' k : ℕ, (A k).indicator (fun _ ↦ ENNReal.ofReal (c k ^ q1)) ω :=
      funext (hu_enorm_rpow q1 hq1_pos)
    rw [hu_rpow_eq, lintegral_tsum fun k ↦ (measurable_const.indicator (hA_meas k)).aemeasurable]
    have hterm : ∀ k : ℕ,
        ∫⁻ ω, (A k).indicator (fun _ ↦ ENNReal.ofReal (c k ^ q1)) ω ∂koranyiSurfaceMeasure n ≤
        (1 / 2 : ℝ≥0∞) ^ k := fun k ↦ by
      rw [lintegral_indicator (hA_meas k), setLIntegral_const,
        ← ENNReal.ofReal_toReal (measure_ne_top (koranyiSurfaceMeasure n) (A k)),
        ← Measure.real, ← ENNReal.ofReal_mul (Real.rpow_nonneg (hc_pos k).le _),
        show (1 / 2 : ℝ≥0∞) ^ k = ENNReal.ofReal ((1 / 2 : ℝ) ^ k) by
          rw [ENNReal.ofReal_pow (by norm_num), one_div, one_div,
            ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow : c k ^ q1 * (koranyiSurfaceMeasure n).real (A k) =
          ((koranyiSurfaceMeasure n).real (A k)) ^ β := by
        dsimp [c, β]
        rw [← Real.rpow_mul (hA_pos k).le, ← Real.rpow_add_one (hA_pos k).ne']
        congr 1; ring
      rw [hpow]
      calc ((koranyiSurfaceMeasure n).real (A k)) ^ β
          ≤ (δ k) ^ β := Real.rpow_le_rpow (hA_pos k).le (hA_lt_δ k).le hβ_pos.le
        _ = (2 : ℝ) ^ (-(k : ℝ)) := by
            dsimp [δ]; rw [← Real.rpow_mul zero_le_two, div_mul_cancel₀ _ hβ_pos.ne']
        _ = (1 / 2 : ℝ) ^ k := by
            rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div, inv_pow]
    have hsum_le : ∑' k : ℕ, ∫⁻ ω, (A k).indicator (fun _ ↦ ENNReal.ofReal (c k ^ q1)) ω
          ∂koranyiSurfaceMeasure n ≤ ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k :=
      tsum_le_tsum hterm
    have hgeom : (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k) = 2 := by
      rw [ENNReal.tsum_geometric, one_div]
      have hsub : (1 - (2⁻¹ : ℝ≥0∞)) = 2⁻¹ := by
        rw [← ENNReal.ofReal_one, show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) by
            rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat],
          ← ENNReal.ofReal_sub 1 (by norm_num)]
        norm_num
      rw [hsub, inv_inv]
    exact (hsum_le.trans_lt (hgeom.symm ▸ ENNReal.ofNat_lt_top)).ne
  have hu_not_L2 : eLpNorm u pBar2 (koranyiSurfaceMeasure n) = ∞ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (hpBar1.trans hlt).ne' hpBar2.ne
      hu_meas.aestronglyMeasurable]
    have hu_rpow_eq : (fun ω ↦ ‖u ω‖ₑ ^ q2) =
        fun ω ↦ ∑' k : ℕ, (A k).indicator (fun _ ↦ ENNReal.ofReal (c k ^ q2)) ω :=
      funext (hu_enorm_rpow q2 hq2_pos)
    rw [hu_rpow_eq, lintegral_tsum fun k ↦ (measurable_const.indicator (hA_meas k)).aemeasurable]
    have hterm : ∀ k : ℕ,
        ∫⁻ ω, (A k).indicator (fun _ ↦ ENNReal.ofReal (c k ^ q2)) ω ∂koranyiSurfaceMeasure n =
        1 := fun k ↦ by
      rw [lintegral_indicator (hA_meas k), setLIntegral_const,
        ← ENNReal.ofReal_toReal (measure_ne_top (koranyiSurfaceMeasure n) (A k)),
        ← Measure.real, ← ENNReal.ofReal_mul (Real.rpow_nonneg (hc_pos k).le _)]
      have hpow : c k ^ q2 * (koranyiSurfaceMeasure n).real (A k) = 1 := by
        dsimp [c]
        rw [← Real.rpow_mul (hA_pos k).le, neg_div, one_div, neg_mul,
          inv_mul_cancel₀ hq2_pos.ne', Real.rpow_neg_one, inv_mul_cancel₀ (hA_pos k).ne']
      rw [hpow, ENNReal.ofReal_one]
    simp_rw [hterm]
    rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero,
      ENNReal.top_rpow_of_pos (one_div_pos.mpr hq2_pos)]
  exact ⟨u, hu_meas, hu_nonneg, hu_L1, hu_not_L2⟩

/-- Admissible strictly positive weight $w(t) = t^Q$ on $(0, \infty)$ extended by $1$ on
$(-\infty, 0]$, used to refute Theorems 3 and 4 when $\bar p_2 > \bar p_1$. It satisfies the
`IntegrableOn` weight-integrability conditions of both Theorems 3 and 4 for all $n \in \mathbb{N}$
and all $1 < p < \infty$. -/
@[expose] noncomputable def erratum2Weight (n : ℕ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 1 else t ^ (2 * n + 2 : ℝ)

/-- Definitional unfolding of `erratum2Weight`. -/
theorem erratum2Weight_def (n : ℕ) (t : ℝ) :
    erratum2Weight n t = if t ≤ 0 then 1 else t ^ (2 * n + 2 : ℝ) := rfl

private lemma measurable_erratum2Weight (n : ℕ) : Measurable (erratum2Weight n) :=
  measurable_const.ite measurableSet_Iic (measurable_id.pow_const _)

private lemma erratum2Weight_pos (n : ℕ) (t : ℝ) : 0 < erratum2Weight n t := by
  rw [erratum2Weight_def]
  split_ifs with ht
  · exact zero_lt_one
  · exact Real.rpow_pos_of_pos (lt_of_not_ge ht) _

private lemma integrableOn_erratum2Weight_hardy {n : ℕ} {p : ℝ} (hp : 1 < p) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-((2 * n + 2 : ℝ) / p)) * erratum2Weight n t)
      (Set.Ioo (0 : ℝ) 1) volume := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hexp_pos : 0 < (2 * n + 2 : ℝ) * (1 - 1 / p) :=
    mul_pos (by positivity) (sub_pos.mpr (div_lt_one hp_pos |>.mpr hp))
  have hmeas : Measurable fun t : ℝ ↦ t ^ (-((2 * n + 2 : ℝ) / p)) * erratum2Weight n t :=
    (measurable_id.pow_const _).mul (measurable_erratum2Weight n)
  refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).mono'
    hmeas.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine ae_of_all _ fun t ht ↦ ?_
  have ht_pos : 0 < t := ht.1
  have hnot : ¬ t ≤ 0 := not_le.mpr ht_pos
  simp only [erratum2Weight_def, hnot, ↓reduceIte]
  rw [← Real.rpow_add ht_pos]
  have hexp : -((2 * (n : ℝ) + 2) / p) + (2 * (n : ℝ) + 2) =
      (2 * (n : ℝ) + 2) * (1 - 1 / p) := by ring
  rw [hexp, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
  exact Real.rpow_le_one ht_pos.le ht.2.le hexp_pos.le

private lemma integrableOn_erratum2Weight_cesaro {n : ℕ} {p : ℝ} (hp : 1 < p) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-((2 * n + 2 : ℝ) * (1 - 1 / p))) * erratum2Weight n t)
      (Set.Ioo (0 : ℝ) 1) volume := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hexp_pos : 0 < (2 * n + 2 : ℝ) / p := div_pos (by positivity) hp_pos
  have hmeas : Measurable fun t : ℝ ↦
      t ^ (-((2 * n + 2 : ℝ) * (1 - 1 / p))) * erratum2Weight n t :=
    (measurable_id.pow_const _).mul (measurable_erratum2Weight n)
  refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).mono'
    hmeas.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine ae_of_all _ fun t ht ↦ ?_
  have ht_pos : 0 < t := ht.1
  have hnot : ¬ t ≤ 0 := not_le.mpr ht_pos
  simp only [erratum2Weight_def, hnot, ↓reduceIte]
  rw [← Real.rpow_add ht_pos]
  have hexp : -((2 * (n : ℝ) + 2) * (1 - 1 / p)) + (2 * (n : ℝ) + 2) =
      (2 * (n : ℝ) + 2) / p := by ring
  rw [hexp, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
  exact Real.rpow_le_one ht_pos.le ht.2.le hexp_pos.le

private lemma integral_erratum2Weight_pos (n : ℕ) :
    0 < ∫ t in Set.Ioo (0 : ℝ) 1, erratum2Weight n t := by
  have heq : Set.EqOn (erratum2Weight n) (fun t : ℝ ↦ t ^ (2 * n + 2 : ℝ))
      (Set.Ioo (0 : ℝ) 1) := fun t ht ↦ by
    simp only [erratum2Weight_def, not_le.mpr ht.1, ↓reduceIte]
  have hexp : (-1 : ℝ) < 2 * (n : ℝ) + 2 := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  rw [setIntegral_congr_fun measurableSet_Ioo heq, integral_rpow_Ioo hexp zero_le_one]
  positivity

private lemma integral_mul_erratum2Weight_pos (n : ℕ) :
    0 < ∫ t in Set.Ioo (0 : ℝ) 1, t * erratum2Weight n t := by
  have heq : Set.EqOn (fun t : ℝ ↦ t * erratum2Weight n t)
      (fun t : ℝ ↦ t ^ (2 * n + 3 : ℝ)) (Set.Ioo (0 : ℝ) 1) := fun t ht ↦ by
    dsimp only
    simp only [erratum2Weight_def, not_le.mpr ht.1, ↓reduceIte]
    calc t * t ^ (2 * (n : ℝ) + 2)
        = t ^ (1 : ℝ) * t ^ (2 * (n : ℝ) + 2) := by rw [Real.rpow_one]
      _ = t ^ ((1 : ℝ) + (2 * (n : ℝ) + 2)) := (Real.rpow_add ht.1 _ _).symm
      _ = t ^ (2 * (n : ℝ) + 3) := by congr 1; ring
  have hexp : (-1 : ℝ) < 2 * (n : ℝ) + 3 := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  rw [setIntegral_congr_fun measurableSet_Ioo heq, integral_rpow_Ioo hexp zero_le_one]
  positivity

/-- **Weight-general counterexample to Theorem 3 (`main.tex:288`) for $\bar p_2 > \bar p_1$**:
for every $n \ge 1$, every nonnegative weight $w$ on $(0, 1)$ with $\int_0^1 w(t)\,dt > 0$,
$1 < p < \infty$, and $1 \le \bar p_1 < \bar p_2 < \infty$, there exists
$f \in L^p_{|x|_h} L^{\bar p_1}_\theta(\mathbf{H}_n)$ such that
$\mathcal{H}_{hw} f \notin L^p_{|x|_h} L^{\bar p_2}_\theta(\mathbf{H}_n)$. -/
theorem erratum2_weightedHardyOp_unbounded_of_weight {n : ℕ} (hn : 1 ≤ n)
    {w : ℝ → ℝ} (hw_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ w t)
    (hw_int_pos : 0 < ∫ t in Set.Ioo (0 : ℝ) 1, w t)
    {p pBar₁ pBar₂ : ℝ} (hp : 1 < p) (hpBar₁ : 1 ≤ pBar₁) (hlt : pBar₁ < pBar₂) :
    ∃ f : HeisenbergGroupN n → ℂ,
      MemKoranyiMixedLp f (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) ∧
      ¬ MemKoranyiMixedLp (weightedHardyOp n w f)
        (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hpBar₁_pos : 0 < pBar₁ := zero_lt_one.trans_le hpBar₁
  have hpBar₂_pos : 0 < pBar₂ := hpBar₁_pos.trans hlt
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  obtain ⟨u, hu_meas, hu_nonneg, hu_L1, hu_not_L2⟩ :=
    exists_nonneg_angular_separation hn (ENNReal.ofReal_pos.mpr hpBar₁_pos)
      ENNReal.ofReal_lt_top (ENNReal.ofReal_lt_ofReal_iff hpBar₂_pos |>.mpr hlt)
  let v : ℝ → ℝ := (Set.Ioo (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ)
  have hv_meas : Measurable v := measurable_const.indicator measurableSet_Ioo
  have hv_sub_meas : Measurable fun r : Set.Ioi (0 : ℝ) ↦ v (r : ℝ) :=
    hv_meas.comp measurable_subtype_coe
  have hv_mem : MemLp (fun r : Set.Ioi (0 : ℝ) ↦ v (r : ℝ)) (ENNReal.ofReal p)
      (Measure.volumeIoiPow (2 * n + 1)) := by
    rw [memLp_iff]
    refine (eLpNorm_mono_ae (g := (Set.Iio (⟨1, zero_lt_one⟩ : Set.Ioi (0 : ℝ))).indicator
        fun _ ↦ (1 : ℝ)) hv_sub_meas.aestronglyMeasurable (ae_of_all _ fun r ↦ ?_)).trans_lt ?_
    · by_cases hr : (r : ℝ) ∈ Set.Ioo (0 : ℝ) 1
      · have hr1 : r ∈ Set.Iio (⟨1, zero_lt_one⟩ : Set.Ioi (0 : ℝ)) := hr.2
        simp [v, hr, hr1]
      · simp [v, hr]
    · rw [eLpNorm_indicator_const measurableSet_Iio.nullMeasurableSet hp0 ENNReal.ofReal_ne_top,
        eNorm_one, one_mul, Measure.volumeIoiPow_apply_Iio]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hv_pos : eLpNorm (fun r : Set.Ioi (0 : ℝ) ↦ v (r : ℝ)) (ENNReal.ofReal p)
      (Measure.volumeIoiPow (2 * n + 1)) ≠ 0 := by
    intro h0
    have hae := (eLpNorm_eq_zero_iff hp0).mp h0
    have hvol0 : Measure.volumeIoiPow (2 * n + 1)
        (Subtype.val ⁻¹' Set.Ioo (0 : ℝ) 1) = 0 := by
      refine measure_mono_null (fun r (hr : (r : ℝ) ∈ Set.Ioo (0 : ℝ) 1) ↦ ?_) (ae_iff.mp hae)
      have hne : v (r : ℝ) ≠ 0 := by dsimp [v]; rw [Set.indicator_of_mem hr]; exact one_ne_zero
      simpa using hne
    have hvol_pos : 0 < Measure.volumeIoiPow (2 * n + 1)
        (Subtype.val ⁻¹' Set.Ioo (0 : ℝ) 1) := by
      have hsub : Subtype.val ⁻¹' Set.Ioo (0 : ℝ) 1 =
          Set.Iio (⟨1, zero_lt_one⟩ : Set.Ioi (0 : ℝ)) := by
        ext r; exact ⟨fun hr ↦ hr.2, fun hr ↦ ⟨r.2, hr⟩⟩
      rw [hsub, Measure.volumeIoiPow_apply_Iio]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    exact hvol_pos.ne' hvol0
  let fℝ : HeisenbergGroupN n → ℝ := koranyiPolarTensor u v
  let f : HeisenbergGroupN n → ℂ := fun η ↦ (fℝ η : ℂ)
  have hfℝ_meas : Measurable fℝ :=
    (hv_meas.comp measurable_koranyiNorm).mul (hu_meas.comp measurable_koranyiDirection)
  have hf_nonneg : ∀ η, 0 ≤ fℝ η := fun η ↦
    mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (hu_nonneg _)
  let c : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, w t
  have hpt : ∀ η : HeisenbergGroupN n,
      ‖(c • fℝ) η‖ ≤ ‖weightedHardyOp n w f η‖ := by
    intro η
    let Hℝ : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, fℝ (dilation t η) * w t
    have hH_val : weightedHardyOp n w f η = (Hℝ : ℂ) := by
      rw [weightedHardyOp_def]
      have hcongr : ∀ t : ℝ,
          w t • f (dilation t η) = ((fℝ (dilation t η) * w t : ℝ) : ℂ) :=
        fun t ↦ by simp [f, Complex.real_smul, mul_comm]
      simp_rw [hcongr]
      exact integral_ofReal
    have hH_nonneg : 0 ≤ Hℝ :=
      setIntegral_nonneg measurableSet_Ioo fun t ht ↦ mul_nonneg (hf_nonneg _) (hw_nonneg t ht)
    have hc_nonneg : 0 ≤ c * fℝ η := mul_nonneg hw_int_pos.le (hf_nonneg η)
    rw [hH_val, Complex.norm_real, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hc_nonneg, abs_of_nonneg hH_nonneg]
    by_cases hr : koranyiNorm η ∈ Set.Ioo (0 : ℝ) 1
    · have heq : Set.EqOn (fun t : ℝ ↦ fℝ (dilation t η) * w t)
          (fun t : ℝ ↦ fℝ η * w t) (Set.Ioo (0 : ℝ) 1) := fun t ht ↦ by
        dsimp only [fℝ]
        rw [koranyiPolarTensor_dilation u v ht.1 η, koranyiPolarTensor_apply]
        congr 1
        have htr : t * koranyiNorm η ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨mul_pos ht.1 hr.1, by nlinarith [ht.1, ht.2, hr.1, hr.2]⟩
        dsimp only [v]
        rw [Set.indicator_of_mem htr, Set.indicator_of_mem hr]
      dsimp only [Hℝ, c]
      rw [setIntegral_congr_fun measurableSet_Ioo heq, integral_const_mul, mul_comm]
    · have hf0 : fℝ η = 0 := by
        dsimp only [fℝ, v]
        rw [koranyiPolarTensor_apply, Set.indicator_of_notMem hr, smul_eq_mul, zero_mul]
      rw [hf0, mul_zero]
      exact hH_nonneg
  refine ⟨f, (memKoranyiMixedLp_ofReal_iff fℝ _ _).mpr
    (memKoranyiMixedLp_koranyiPolarTensor hu_L1 hv_mem), fun h2 ↦ ?_⟩
  have hle_top :
      eKoranyiMixedLpNorm (c • fℝ) (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) < ∞ :=
    (eKoranyiMixedLpNorm_mono_ae ((measurable_const.mul hfℝ_meas).aestronglyMeasurable)
      (ae_of_all _ hpt) (ENNReal.ofReal p) (ENNReal.ofReal pBar₂)).trans_lt
      h2.eKoranyiMixedLpNorm_lt_top
  rw [eKoranyiMixedLpNorm_const_smul c hfℝ_meas.aestronglyMeasurable
      (ENNReal.ofReal p) (ENNReal.ofReal pBar₂),
    eKoranyiMixedLpNorm_koranyiPolarTensor hv_sub_meas.aestronglyMeasurable
      (ENNReal.ofReal p) (ENNReal.ofReal pBar₂),
    hu_not_L2, ENNReal.top_mul hv_pos,
    ENNReal.mul_top (eNorm_ne_zero.mpr hw_int_pos.ne')] at hle_top
  exact (lt_self_iff_false ∞).mp hle_top

/-- **Counterexample to Theorem 3 (`main.tex:288`) for $\bar p_2 > \bar p_1$**: for every
$n \ge 1$, $1 < p < \infty$, and $1 \le \bar p_1 < \bar p_2 < \infty$, there exist a measurable
weight $w$ strictly positive on $[0, 1]$ satisfying Theorem 3's weight-integrability qualifier
$\int_0^1 t^{-Q/p} w(t)\,dt < \infty$ and $f \in L^p_{|x|_h} L^{\bar p_1}_\theta(\mathbf{H}_n)$
such that $\mathcal{H}_{hw} f \notin L^p_{|x|_h} L^{\bar p_2}_\theta(\mathbf{H}_n)$. -/
theorem erratum2_weightedHardyOp_unbounded_of_lt {n : ℕ} (hn : 1 ≤ n)
    {p pBar₁ pBar₂ : ℝ} (hp : 1 < p) (hpBar₁ : 1 ≤ pBar₁) (hlt : pBar₁ < pBar₂) :
    ∃ w : ℝ → ℝ, Measurable w ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < w t) ∧
      IntegrableOn (fun t : ℝ ↦ t ^ (-((2 * n + 2 : ℝ) / p)) * w t)
        (Set.Ioo (0 : ℝ) 1) volume ∧
      ∃ f : HeisenbergGroupN n → ℂ,
        MemKoranyiMixedLp f (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) ∧
        ¬ MemKoranyiMixedLp (weightedHardyOp n w f)
          (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) :=
  ⟨erratum2Weight n, measurable_erratum2Weight n, fun t _ ↦ erratum2Weight_pos n t,
    integrableOn_erratum2Weight_hardy hp,
    erratum2_weightedHardyOp_unbounded_of_weight hn (fun t _ ↦ (erratum2Weight_pos n t).le)
      (integral_erratum2Weight_pos n) hp hpBar₁ hlt⟩

/-- **Weight-general counterexample to Theorem 4 (`main.tex:295`) for $\bar p_2 > \bar p_1$**:
for every $n \ge 1$, every nonnegative weight $w$ on $(0, 1)$ with $\int_0^1 t\,w(t)\,dt > 0$,
$1 < p < \infty$, and $1 \le \bar p_1 < \bar p_2 < \infty$, there exists
$f \in L^p_{|x|_h} L^{\bar p_1}_\theta(\mathbf{H}_n)$ such that
$\mathcal{H}^*_{hw} f \notin L^p_{|x|_h} L^{\bar p_2}_\theta(\mathbf{H}_n)$. -/
theorem erratum2_weightedCesaroOp_unbounded_of_weight {n : ℕ} (hn : 1 ≤ n)
    {w : ℝ → ℝ} (hw_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ w t)
    (hw_int_pos : 0 < ∫ t in Set.Ioo (0 : ℝ) 1, t * w t)
    {p pBar₁ pBar₂ : ℝ} (hp : 1 < p) (hpBar₁ : 1 ≤ pBar₁) (hlt : pBar₁ < pBar₂) :
    ∃ f : HeisenbergGroupN n → ℂ,
      MemKoranyiMixedLp f (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) ∧
      ¬ MemKoranyiMixedLp (weightedCesaroOp n w f)
        (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hpBar₁_pos : 0 < pBar₁ := zero_lt_one.trans_le hpBar₁
  have hpBar₂_pos : 0 < pBar₂ := hpBar₁_pos.trans hlt
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  obtain ⟨u, hu_meas, hu_nonneg, hu_L1, hu_not_L2⟩ :=
    exists_nonneg_angular_separation hn (ENNReal.ofReal_pos.mpr hpBar₁_pos)
      ENNReal.ofReal_lt_top (ENNReal.ofReal_lt_ofReal_iff hpBar₂_pos |>.mpr hlt)
  let v : ℝ → ℝ := (Set.Ioi (1 : ℝ)).indicator fun r ↦ r ^ (-(2 * n + 3 : ℝ))
  have hv_meas : Measurable v := (measurable_id.pow_const _).indicator measurableSet_Ioi
  have hv_sub_meas : Measurable fun r : Set.Ioi (0 : ℝ) ↦ v (r : ℝ) :=
    hv_meas.comp measurable_subtype_coe
  have hv_mem : MemLp (fun r : Set.Ioi (0 : ℝ) ↦ v (r : ℝ)) (ENNReal.ofReal p)
      (Measure.volumeIoiPow (2 * n + 1)) := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
      hv_sub_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp_pos.le]
    refine ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hp_pos).le ?_
    rw [TauCeti.lintegral_volumeIoiPow (2 * n + 1) fun r : ℝ ↦ ‖v r‖ₑ ^ p]
    have hcongr : ∀ r ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (2 * n + 1)) * ‖v r‖ₑ ^ p =
          (Set.Ioi (1 : ℝ)).indicator
            (fun r : ℝ ↦ ENNReal.ofReal (r ^ ((2 * n + 1 : ℝ) - p * (2 * n + 3)))) r := by
      intro r hr
      by_cases hr1 : 1 < r
      · have hr1_mem : r ∈ Set.Ioi (1 : ℝ) := hr1
        have hr_pos : 0 < r := zero_lt_one.trans hr1
        have hv_eq : v r = r ^ (-(2 * n + 3 : ℝ)) := Set.indicator_of_mem hr1_mem _
        rw [Set.indicator_of_mem hr1_mem, hv_eq, Real.eNorm_eq_ofReal_abs,
          abs_of_pos (Real.rpow_pos_of_pos hr_pos _),
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr_pos _),
          ← Real.rpow_mul hr_pos.le, ← ENNReal.ofReal_mul (pow_nonneg hr_pos.le _),
          ← Real.rpow_natCast r (2 * n + 1), ← Real.rpow_add hr_pos]
        congr 2; push_cast; ring
      · have hr1_not : r ∉ Set.Ioi (1 : ℝ) := hr1
        simp [v, hr1_not, ENNReal.zero_rpow_of_pos hp_pos]
    have hexp_lt : (2 * (n : ℝ) + 1) - p * (2 * (n : ℝ) + 3) < -1 := by
      have hpos : 0 < 2 * (n : ℝ) + 3 := by positivity
      nlinarith
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, setLIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_self_of_subset_left (Set.Ioi_subset_Ioi zero_le_one),
      TauCeti.lintegral_ofReal_rpow_Ioi_of_lt hexp_lt one_pos]
    exact ENNReal.ofReal_ne_top
  have hv_pos : eLpNorm (fun r : Set.Ioi (0 : ℝ) ↦ v (r : ℝ)) (ENNReal.ofReal p)
      (Measure.volumeIoiPow (2 * n + 1)) ≠ 0 := by
    intro h0
    have hae := (eLpNorm_eq_zero_iff hp0).mp h0
    have hvol0 : Measure.volumeIoiPow (2 * n + 1)
        (Subtype.val ⁻¹' Set.Ioi (1 : ℝ)) = 0 := by
      refine measure_mono_null (fun r (hr : (r : ℝ) ∈ Set.Ioi (1 : ℝ)) ↦ ?_) (ae_iff.mp hae)
      have hv_eq : v (r : ℝ) = (r : ℝ) ^ (-(2 * n + 3 : ℝ)) := Set.indicator_of_mem hr _
      have hne : v (r : ℝ) ≠ 0 := hv_eq ▸ (Real.rpow_pos_of_pos (zero_lt_one.trans hr) _).ne'
      simpa using hne
    have hvol_pos : 0 < Measure.volumeIoiPow (2 * n + 1)
        (Subtype.val ⁻¹' Set.Ioi (1 : ℝ)) := by
      let h_ind : ℝ → ℝ≥0∞ := fun r ↦ if hr : 0 < r then
        (Subtype.val ⁻¹' Set.Ioi (1 : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ⟨r, hr⟩ else 0
      have h_eq : ((Subtype.val ⁻¹' Set.Ioi (1 : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞))) =
          fun r : Set.Ioi (0 : ℝ) ↦ h_ind (r : ℝ) := by
        ext r; have hr : (0 : ℝ) < r := r.2; simp [h_ind, hr]; rfl
      rw [← lintegral_indicator_one (measurableSet_Ioi.preimage measurable_subtype_coe)]
      change 0 < ∫⁻ r : Set.Ioi (0 : ℝ), ((Subtype.val ⁻¹' Set.Ioi (1 : ℝ)).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) r) ∂Measure.volumeIoiPow (2 * n + 1)
      rw [h_eq, TauCeti.lintegral_volumeIoiPow (2 * n + 1) h_ind]
      have hge : ∫⁻ _ in Set.Ioo (1 : ℝ) 2, (1 : ℝ≥0∞) ≤
          ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (2 * n + 1)) * h_ind r := by
        calc ∫⁻ _ in Set.Ioo (1 : ℝ) 2, (1 : ℝ≥0∞)
            ≤ ∫⁻ r in Set.Ioo (1 : ℝ) 2, ENNReal.ofReal (r ^ (2 * n + 1)) * h_ind r := by
              refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
              have hr_pos : 0 < r := zero_lt_one.trans hr.1
              have hpow1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (r ^ (2 * n + 1)) := by
                rw [← ENNReal.ofReal_one]
                exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hr.1.le)
              simpa [h_ind, hr_pos, hr.1] using hpow1
          _ ≤ ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (2 * n + 1)) * h_ind r :=
              lintegral_mono_set (Set.Ioo_subset_Ioi_self.trans (Set.Ioi_subset_Ioi zero_le_one))
      have h12 : (0 : ℝ≥0∞) < ∫⁻ _ in Set.Ioo (1 : ℝ) 2, (1 : ℝ≥0∞) := by simp [Real.volume_Ioo]
      exact h12.trans_le hge
    exact hvol_pos.ne' hvol0
  let fℝ : HeisenbergGroupN n → ℝ := koranyiPolarTensor u v
  let f : HeisenbergGroupN n → ℂ := fun η ↦ (fℝ η : ℂ)
  have hfℝ_meas : Measurable fℝ :=
    (hv_meas.comp measurable_koranyiNorm).mul (hu_meas.comp measurable_koranyiDirection)
  have hf_nonneg : ∀ η, 0 ≤ fℝ η := fun η ↦
    mul_nonneg (Set.indicator_nonneg (fun r _ ↦ Real.rpow_nonneg (koranyiNorm_nonneg η) _) _)
      (hu_nonneg _)
  let c : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, t * w t
  have hpt : ∀ η : HeisenbergGroupN n,
      ‖(c • fℝ) η‖ ≤ ‖weightedCesaroOp n w f η‖ := by
    intro η
    let Hℝ : ℝ :=
      ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (-(2 * n + 2 : ℝ)) * fℝ (dilation t⁻¹ η) * w t
    have hH_val : weightedCesaroOp n w f η = (Hℝ : ℂ) := by
      rw [weightedCesaroOp_def]
      have hcongr : ∀ t : ℝ,
          (t ^ (-(2 * n + 2 : ℝ)) * w t) • f (dilation t⁻¹ η) =
            ((t ^ (-(2 * n + 2 : ℝ)) * fℝ (dilation t⁻¹ η) * w t : ℝ) : ℂ) :=
        fun t ↦ by
          simp only [f, Complex.real_smul, Complex.ofReal_mul]
          ring
      simp_rw [hcongr]
      exact integral_ofReal
    have hH_nonneg : 0 ≤ Hℝ :=
      setIntegral_nonneg measurableSet_Ioo fun t ht ↦
        mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (hf_nonneg _)) (hw_nonneg t ht)
    have h0_le : 0 ≤ c * fℝ η := mul_nonneg hw_int_pos.le (hf_nonneg η)
    rw [hH_val, Complex.norm_real, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg h0_le, abs_of_nonneg hH_nonneg]
    by_cases hr : 1 < koranyiNorm η
    · have hr_mem : koranyiNorm η ∈ Set.Ioi (1 : ℝ) := hr
      have hr_pos : 0 < koranyiNorm η := zero_lt_one.trans hr
      have heq : Set.EqOn
          (fun t : ℝ ↦ t ^ (-(2 * n + 2 : ℝ)) * fℝ (dilation t⁻¹ η) * w t)
          (fun t : ℝ ↦ (t * w t) * fℝ η) (Set.Ioo (0 : ℝ) 1) := fun t ht ↦ by
        have htinv_pos : 0 < t⁻¹ := inv_pos.mpr ht.1
        have htr : t⁻¹ * koranyiNorm η ∈ Set.Ioi (1 : ℝ) :=
          one_lt_mul_of_lt_of_le ((one_lt_inv₀ ht.1).mpr ht.2) hr.le
        dsimp only [fℝ]
        rw [koranyiPolarTensor_dilation u v htinv_pos η, koranyiPolarTensor_apply]
        dsimp only [v]
        rw [Set.indicator_of_mem htr, Set.indicator_of_mem hr_mem, smul_eq_mul, smul_eq_mul,
          Real.mul_rpow htinv_pos.le hr_pos.le, Real.inv_rpow ht.1.le,
          ← Real.rpow_neg ht.1.le, neg_neg]
        calc t ^ (-(2 * n + 2 : ℝ)) *
              (t ^ (2 * n + 3 : ℝ) * koranyiNorm η ^ (-(2 * n + 3 : ℝ)) *
                u (koranyiDirection η)) * w t
            = (t ^ (-(2 * n + 2 : ℝ)) * t ^ (2 * n + 3 : ℝ)) * w t *
                (koranyiNorm η ^ (-(2 * n + 3 : ℝ)) * u (koranyiDirection η)) := by ring
          _ = (t * w t) * (koranyiNorm η ^ (-(2 * n + 3 : ℝ)) * u (koranyiDirection η)) := by
              rw [← Real.rpow_add ht.1]
              congr 2
              have hexp1 : -(2 * (n : ℝ) + 2) + (2 * (n : ℝ) + 3) = 1 := by ring
              rw [hexp1, Real.rpow_one]
      dsimp only [Hℝ, c]
      rw [setIntegral_congr_fun measurableSet_Ioo heq, integral_mul_const]
    · have hf0 : fℝ η = 0 := by
        dsimp only [fℝ, v]
        rw [koranyiPolarTensor_apply, Set.indicator_of_notMem hr, smul_eq_mul, zero_mul]
      rw [hf0, mul_zero]
      exact hH_nonneg
  refine ⟨f, (memKoranyiMixedLp_ofReal_iff fℝ _ _).mpr
    (memKoranyiMixedLp_koranyiPolarTensor hu_L1 hv_mem), fun h2 ↦ ?_⟩
  have hle_top :
      eKoranyiMixedLpNorm (c • fℝ) (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) < ∞ :=
    (eKoranyiMixedLpNorm_mono_ae ((measurable_const.mul hfℝ_meas).aestronglyMeasurable)
      (ae_of_all _ hpt) (ENNReal.ofReal p) (ENNReal.ofReal pBar₂)).trans_lt
      h2.eKoranyiMixedLpNorm_lt_top
  rw [eKoranyiMixedLpNorm_const_smul c hfℝ_meas.aestronglyMeasurable
      (ENNReal.ofReal p) (ENNReal.ofReal pBar₂),
    eKoranyiMixedLpNorm_koranyiPolarTensor hv_sub_meas.aestronglyMeasurable
      (ENNReal.ofReal p) (ENNReal.ofReal pBar₂),
    hu_not_L2, ENNReal.top_mul hv_pos,
    ENNReal.mul_top (eNorm_ne_zero.mpr hw_int_pos.ne')] at hle_top
  exact (lt_self_iff_false ∞).mp hle_top

/-- **Counterexample to Theorem 4 (`main.tex:295`) for $\bar p_2 > \bar p_1$**: for every
$n \ge 1$, $1 < p < \infty$, and $1 \le \bar p_1 < \bar p_2 < \infty$, there exist a measurable
weight $w$ strictly positive on $[0, 1]$ satisfying Theorem 4's weight-integrability qualifier
$\int_0^1 t^{-Q(1 - 1/p)} w(t)\,dt < \infty$ and
$f \in L^p_{|x|_h} L^{\bar p_1}_\theta(\mathbf{H}_n)$ such that
$\mathcal{H}^*_{hw} f \notin L^p_{|x|_h} L^{\bar p_2}_\theta(\mathbf{H}_n)$. -/
theorem erratum2_weightedCesaroOp_unbounded_of_lt {n : ℕ} (hn : 1 ≤ n)
    {p pBar₁ pBar₂ : ℝ} (hp : 1 < p) (hpBar₁ : 1 ≤ pBar₁) (hlt : pBar₁ < pBar₂) :
    ∃ w : ℝ → ℝ, Measurable w ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < w t) ∧
      IntegrableOn (fun t : ℝ ↦ t ^ (-((2 * n + 2 : ℝ) * (1 - 1 / p))) * w t)
        (Set.Ioo (0 : ℝ) 1) volume ∧
      ∃ f : HeisenbergGroupN n → ℂ,
        MemKoranyiMixedLp f (ENNReal.ofReal p) (ENNReal.ofReal pBar₁) ∧
        ¬ MemKoranyiMixedLp (weightedCesaroOp n w f)
          (ENNReal.ofReal p) (ENNReal.ofReal pBar₂) :=
  ⟨erratum2Weight n, measurable_erratum2Weight n, fun t _ ↦ erratum2Weight_pos n t,
    integrableOn_erratum2Weight_cesaro hp,
    erratum2_weightedCesaroOp_unbounded_of_weight hn (fun t _ ↦ (erratum2Weight_pos n t).le)
      (integral_mul_erratum2Weight_pos n) hp hpBar₁ hlt⟩

end ErratumTwo

end Papers.arxiv_2304_11792
