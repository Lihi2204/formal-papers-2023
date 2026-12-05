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
original authors is implied. See Papers/arxiv_2310_07039/README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2310_07039.Defs
public import Papers.arxiv_2310_07039.MultiNar
public import Papers.arxiv_2310_07039.OnlineLearning
public import Papers.arxiv_2310_07039.TechnicalLemmas
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Online Control with Lipschitz Interpolation (`Section 6`)

Closed-loop tracking guarantees for online controllers driven by multi-dimensional Lipschitz
interpolation under contracting and Schur-stable linear error dynamics, together with the
single-pendulum adaptive control system and a joint closed-loop stochastic non-vacuity check.

## Source correspondence

- `Papers.arxiv_2310_07039.online_tracking_contraction`: general causal closed-loop contraction
  tracking convergence on pseudometric state spaces (`Theorem \ref{thm: online theorem}`,
  `autosam.tex:765-816`).
- `Papers.arxiv_2310_07039.thm_online_theorem`: closed-loop multi-dimensional recursive plant
  tracking convergence (`Theorem \ref{thm: online theorem}`, `autosam.tex:765-773`).
- `Papers.arxiv_2310_07039.online_tracking_spectral_lt_one`: general causal Schur-stable linear
  closed-loop tracking convergence (`Corollary \ref{cor: online theorem}`, `autosam.tex:831-894`).
- `Papers.arxiv_2310_07039.cor_online_theorem`: closed-loop multi-dimensional recursive plant
  tracking convergence under Schur-stable linear error dynamics
  (`Corollary \ref{cor: online theorem}`, `autosam.tex:831-839`).
- `Papers.arxiv_2310_07039.pendulumAccel`,
  `Papers.arxiv_2310_07039.lipschitzWith_pendulumAccel`,
  `Papers.arxiv_2310_07039.pendulumEulerStep_sub_setpoint`,
  `Papers.arxiv_2310_07039.pendulumClosedLoop_tracking_convergence`: single-pendulum model
  reference adaptive control (`Section 6.1`,
  `autosam.tex:897-925`).
- `Papers.arxiv_2310_07039.onlineControl_nonvacuity`: joint closed-loop stochastic non-vacuity
  witness for `lem_mult_online`, `lem_mult_online_piLp`, `thm_online_theorem`, and
  `cor_online_theorem` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2310_07039

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology Matrix

/-! ### Measurability, Continuity, and Integrability Helpers -/

private lemma measurable_finset_inf' {Ω ι : Type*} {m : MeasurableSpace Ω} (I : Finset ι)
    (hI : I.Nonempty) {g : ι → Ω → ℝ} (hg : ∀ i ∈ I, Measurable[m] (g i)) :
    Measurable[m] (fun ω ↦ I.inf' hI fun i ↦ g i ω) := by
  classical
  induction hI using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp only [Finset.inf'_singleton]
    exact hg a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    simp only [Finset.inf'_cons hs]
    exact (hg a (Finset.mem_cons_self a s)).min
      (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

private lemma measurable_finset_sup' {Ω ι : Type*} {m : MeasurableSpace Ω} (I : Finset ι)
    (hI : I.Nonempty) {g : ι → Ω → ℝ} (hg : ∀ i ∈ I, Measurable[m] (g i)) :
    Measurable[m] (fun ω ↦ I.sup' hI fun i ↦ g i ω) := by
  classical
  induction hI using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp only [Finset.sup'_singleton]
    exact hg a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    simp only [Finset.sup'_cons hs]
    exact (hg a (Finset.mem_cons_self a s)).max
      (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

private lemma measurable_lipschitzInterp_eval {Ω X ι : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {m : MeasurableSpace Ω} (I : Finset ι) (hI : I.Nonempty)
    {s : ι → Ω → X} (hs : ∀ i ∈ I, Measurable[m] (s i))
    {y : ι → Ω → ℝ} (hy : ∀ i ∈ I, Measurable[m] (y i))
    (L : ℝ) {q : Ω → X} (hq : Measurable[m] q) :
    Measurable[m] (fun ω ↦ lipschitzInterp I hI (fun i ↦ s i ω) (fun i ↦ y i ω) L (q ω)) := by
  have hceil : Measurable[m]
      (fun ω ↦ lipschitzCeiling I hI (fun i ↦ s i ω) (fun i ↦ y i ω) L (q ω)) := by
    simp only [lipschitzCeiling_def]
    exact measurable_finset_inf' I hI fun i hi ↦
      (hy i hi).add (measurable_const.mul (@Measurable.dist X Ω _ _ _ m _ q (s i) hq (hs i hi)))
  have hfloor : Measurable[m]
      (fun ω ↦ lipschitzFloor I hI (fun i ↦ s i ω) (fun i ↦ y i ω) L (q ω)) := by
    simp only [lipschitzFloor_def]
    exact measurable_finset_sup' I hI fun i hi ↦
      (hy i hi).sub (measurable_const.mul (@Measurable.dist X Ω _ _ _ m _ q (s i) hq (hs i hi)))
  simp only [lipschitzInterp_def]
  exact (hceil.add hfloor).div_const 2

private lemma lipschitzOnWith_coord_of_l1 {X : Type*} [PseudoMetricSpace X] {l : ℕ}
    {f : X → Fin l → ℝ} {𝓧_bnd : Set X} {Lstar : ℝ≥0}
    (hf : LipschitzOnWith Lstar (WithLp.toLp 1 ∘ f) 𝓧_bnd) (j : Fin l) :
    LipschitzOnWith Lstar (fun z ↦ f z j) 𝓧_bnd := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have h1 : dist (f x j) (f y j) ≤ dist (WithLp.toLp 1 (f x)) (WithLp.toLp 1 (f y)) := by
    rw [PiLp.dist_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div_one, Real.dist_eq]
    exact Finset.single_le_sum (f := fun r ↦ |f x r - f y r|)
      (fun r _ ↦ abs_nonneg (f x r - f y r)) (Finset.mem_univ j)
  exact h1.trans (hf.dist_le_mul x hx y hy)

private lemma eventually_mem_finset_all {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (I : Finset ι) {p : ι → Ω → Prop} (hp : ∀ i ∈ I, ∀ᵐ ω ∂P, p i ω) :
    ∀ᵐ ω ∂P, ∀ i ∈ I, p i ω := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    filter_upwards [hp a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)] with ω hpa hps i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hpa
    · exact hps i his

private lemma aemeasurable_online_pred_err {Ω X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} (ℱ : Filtration ℕ mΩ)
    {x : ℕ → Ω → X} (hx_meas : ∀ k, Measurable[ℱ k] (x k))
    {𝓧_bnd : Set X} (hx_ae : ∀ k, ∀ᵐ ω ∂P, x k ω ∈ 𝓧_bnd)
    {l : ℕ} {e : ℕ → Ω → Fin l → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    {f : X → Fin l → ℝ} {Lstar : ℝ≥0} (L : ℝ)
    (hf : LipschitzOnWith Lstar (WithLp.toLp 1 ∘ f) 𝓧_bnd) (n : ℕ) :
    AEMeasurable (fun ω ↦ f (x (n + 1) ω) -
      multiLipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i ↦ x i ω) (fun i r ↦ f (x i ω) r + e i ω r) L (x (n + 1) ω)) P := by
  rw [aemeasurable_pi_iff]
  intro j
  obtain ⟨g, hg_lip, hfg⟩ := (lipschitzOnWith_coord_of_l1 hf j).extend_real
  have hg_meas : Measurable g := hg_lip.continuous.measurable
  have hx_m : ∀ k, Measurable (x k) := fun k ↦ (hx_meas k).mono (ℱ.le k) le_rfl
  have he_m : ∀ k, Measurable (fun ω ↦ e k ω j) :=
    fun k ↦ (measurable_pi_apply j).comp ((he_meas k).mono (ℱ.le (k + 1)) le_rfl)
  let d_g : Ω → ℝ := fun ω ↦ g (x (n + 1) ω) -
    lipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n)
      (fun i ↦ x i ω) (fun i ↦ g (x i ω) + e i ω j) L (x (n + 1) ω)
  have hdg_meas : Measurable d_g :=
    (hg_meas.comp (hx_m (n + 1))).sub
      (measurable_lipschitzInterp_eval (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i _ ↦ hx_m i) (fun i _ ↦ (hg_meas.comp (hx_m i)).add (he_m i)) L (hx_m (n + 1)))
  have hall : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range (n + 2), x i ω ∈ 𝓧_bnd :=
    eventually_mem_finset_all (Finset.range (n + 2)) fun i _ ↦ hx_ae i
  refine hdg_meas.aemeasurable.congr ?_
  filter_upwards [hall] with ω hω
  have hfg_at : ∀ i ∈ Finset.range (n + 1), g (x i ω) = f (x i ω) j := fun i hi ↦
    (hfg (hω i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))))).symm
  have hq : g (x (n + 1) ω) = f (x (n + 1) ω) j :=
    (hfg (hω (n + 1) (Finset.mem_range.mpr (Nat.lt_succ_self (n + 1))))).symm
  simp only [d_g, Pi.sub_apply, multiLipschitzInterp_apply, hq]
  congr 1
  simp only [lipschitzInterp_def, lipschitzCeiling_def, lipschitzFloor_def]
  congr 2
  · refine Finset.inf'_congr (rangeSucc_nonempty n) rfl fun i hi ↦ ?_
    rw [hfg_at i hi]
  · refine Finset.sup'_congr (rangeSucc_nonempty n) rfl fun i hi ↦ ?_
    rw [hfg_at i hi]

private lemma continuous_of_l1_lip {l : ℕ} {φ : (Fin l → ℝ) → (Fin l → ℝ)} {lam_φ : ℝ}
    (hlam₀ : 0 ≤ lam_φ)
    (hφ_lip : ∀ u v : Fin l → ℝ, ∑ j : Fin l, |φ u j - φ v j| ≤ lam_φ * ∑ j : Fin l, |u j - v j|) :
    Continuous φ := by
  have hlip : LipschitzWith (lam_φ.toNNReal * l) φ := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    rw [dist_pi_le_iff (by positivity)]
    intro j
    have h1 : |φ u j - φ v j| ≤ ∑ r : Fin l, |φ u r - φ v r| :=
      Finset.single_le_sum (f := fun r ↦ |φ u r - φ v r|)
        (fun r _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ r : Fin l, |u r - v r| ≤ (l : ℝ) * dist u v := by
      calc ∑ r : Fin l, |u r - v r|
          ≤ ∑ _r : Fin l, dist u v :=
            Finset.sum_le_sum fun r _ ↦ dist_le_pi_dist u v r
        _ = (l : ℝ) * dist u v := by simp
    calc dist (φ u j) (φ v j)
        = |φ u j - φ v j| := Real.dist_eq _ _
      _ ≤ lam_φ * ∑ r : Fin l, |u r - v r| := h1.trans (hφ_lip u v)
      _ ≤ lam_φ * ((l : ℝ) * dist u v) := mul_le_mul_of_nonneg_left h2 hlam₀
      _ = ↑(lam_φ.toNNReal * (l : ℝ≥0)) * dist u v := by
          simp [Real.coe_toNNReal lam_φ hlam₀, mul_assoc]
  exact hlip.continuous

private lemma aemeasurable_sum_abs_sub {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {l : ℕ} {g : Ω → Fin l → ℝ} (hg : AEMeasurable g P) (c : Fin l → ℝ) :
    AEMeasurable (fun ω ↦ ∑ j : Fin l, |g ω j - c j|) P := by
  have hcoord : ∀ j : Fin l, AEMeasurable (fun ω ↦ |g ω j - c j|) P := fun j ↦
    (continuous_abs.comp ((continuous_apply j).sub continuous_const)).measurable.comp_aemeasurable
      hg
  induction (Finset.univ : Finset (Fin l)) using Finset.induction_on with
  | empty => simp [aemeasurable_const]
  | @insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ j ∈ insert a s, |g ω j - c j|) =
        fun ω ↦ |g ω a - c a| + ∑ j ∈ s, |g ω j - c j| :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hsum]
    exact (hcoord a).add ih

private lemma integrable_sum_abs_of_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {l : ℕ} {g : Ω → Fin l → ℝ} (hg : AEMeasurable g P) (c : Fin l → ℝ)
    {B : Ω → ℝ} (hB : Integrable B P)
    (hle : ∀ᵐ ω ∂P, ∑ j : Fin l, |g ω j - c j| ≤ B ω) :
    Integrable (fun ω ↦ ∑ j : Fin l, |g ω j - c j|) P := by
  refine hB.mono' (aemeasurable_sum_abs_sub hg c).aestronglyMeasurable ?_
  filter_upwards [hle] with ω hω
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  exact hω

/-! ### Closed-Loop Contraction Tracking -/

/-- Causal closed-loop tracking convergence on a pseudometric input space: if an adapted trajectory
`x_k` remains almost surely in a totally bounded set `𝓧_bnd`, the measurement noise `e_k`
satisfies `IsMultiNoise`, the target map `f` is `Lstar`-Lipschitz in $\ell^1$ output norm on
`𝓧_bnd` with `Lstar ≤ L`, and the tracking error `ζ_n` follows a `lam_φ`-contracting closed-loop
recurrence driven by the one-step Lipschitz interpolation error around fixed point `ζ_star`, then
the expected $\ell^1$ distance of `ζ_n` to `ζ_star` converges to `0`. -/
theorem online_tracking_contraction {Ω X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} (ℱ : Filtration ℕ mΩ)
    {x : ℕ → Ω → X} (hx_meas : ∀ k, Measurable[ℱ k] (x k))
    {𝓧_bnd : Set X} (htb : TotallyBounded 𝓧_bnd) (hx_ae : ∀ k, ∀ᵐ ω ∂P, x k ω ∈ 𝓧_bnd)
    {l : ℕ} {e : ℕ → Ω → Fin l → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    {ebar : Fin l → ℝ} (hnoise : IsMultiNoise e P ebar)
    {f : X → Fin l → ℝ} {Lstar : ℝ≥0} {L : ℝ}
    (hf : LipschitzOnWith Lstar (WithLp.toLp 1 ∘ f) 𝓧_bnd) (hL : (Lstar : ℝ) ≤ L)
    {φ : (Fin l → ℝ) → (Fin l → ℝ)} {lam_φ : ℝ} {ζ_star : Fin l → ℝ}
    (hlam₀ : 0 ≤ lam_φ) (hlam₁ : lam_φ < 1)
    (hφ_lip : ∀ u v : Fin l → ℝ, ∑ j : Fin l, |φ u j - φ v j| ≤ lam_φ * ∑ j : Fin l, |u j - v j|)
    (hφ_fix : φ ζ_star = ζ_star)
    {ζ : ℕ → Ω → Fin l → ℝ}
    (hζ₀_meas : AEMeasurable (ζ 0) P)
    (hint₀ : Integrable (fun ω ↦ ∑ j : Fin l, |ζ 0 ω j - ζ_star j|) P)
    (hrec : ∀ n, ∀ᵐ ω ∂P, ζ (n + 1) ω = φ (ζ n ω) +
      (f (x (n + 1) ω) - multiLipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i ↦ x i ω) (fun i r ↦ f (x i ω) r + e i ω r) L (x (n + 1) ω))) :
    Tendsto (fun n ↦ ∫ ω, (∑ j : Fin l, |ζ n ω j - ζ_star j|) ∂P) atTop (𝓝 0) := by
  have hφ_meas : Measurable φ := (continuous_of_l1_lip hlam₀ hφ_lip).measurable
  let d_pred : ℕ → Ω → Fin l → ℝ := fun n ω ↦
    f (x (n + 1) ω) - multiLipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n)
      (fun i ↦ x i ω) (fun i r ↦ f (x i ω) r + e i ω r) L (x (n + 1) ω)
  have hd_meas : ∀ n, AEMeasurable (d_pred n) P :=
    fun n ↦ aemeasurable_online_pred_err ℱ hx_meas hx_ae he_meas L hf n
  have hd_int : ∀ n, Integrable (fun ω ↦ ∑ j : Fin l, |d_pred n ω j|) P :=
    fun n ↦ integrable_multi_online_l1_error ℱ hx_meas htb hx_ae he_meas hnoise hf hL n
  let ζ' : ℕ → Ω → Fin l → ℝ :=
    Nat.rec (ζ 0) (fun n prev ω ↦ φ (prev ω) + d_pred n ω)
  have hstep_pt : ∀ (u d : Fin l → ℝ),
      ∑ j : Fin l, |(φ u + d) j - ζ_star j| ≤
        lam_φ * (∑ j : Fin l, |u j - ζ_star j|) + ∑ j : Fin l, |d j| := by
    intro u d
    calc ∑ j : Fin l, |(φ u + d) j - ζ_star j|
        = ∑ j : Fin l, |(φ u j - φ ζ_star j) + d j| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Pi.add_apply, hφ_fix]; ring_nf
      _ ≤ ∑ j : Fin l, (|φ u j - φ ζ_star j| + |d j|) :=
          Finset.sum_le_sum fun j _ ↦ abs_add_le _ _
      _ = (∑ j : Fin l, |φ u j - φ ζ_star j|) + ∑ j : Fin l, |d j| :=
          Finset.sum_add_distrib
      _ ≤ lam_φ * (∑ j : Fin l, |u j - ζ_star j|) + ∑ j : Fin l, |d j| := by
          gcongr
          exact hφ_lip u ζ_star
  have hind : ∀ n, AEMeasurable (ζ' n) P ∧ (ζ n =ᵐ[P] ζ' n) ∧
      Integrable (fun ω ↦ ∑ j : Fin l, |ζ' n ω j - ζ_star j|) P := by
    intro n
    induction n with
    | zero => exact ⟨hζ₀_meas, EventuallyEq.rfl, hint₀⟩
    | succ n ih =>
      rcases ih with ⟨hm_n, hae_n, hint_n⟩
      have hm_succ : AEMeasurable (ζ' (n + 1)) P :=
        (hφ_meas.comp_aemeasurable hm_n).add (hd_meas n)
      have hae_succ : ζ (n + 1) =ᵐ[P] ζ' (n + 1) := by
        filter_upwards [hrec n, hae_n] with ω h1 h2
        rw [h1, h2]
      have hint_succ : Integrable (fun ω ↦ ∑ j : Fin l, |ζ' (n + 1) ω j - ζ_star j|) P :=
        integrable_sum_abs_of_bound hm_succ ζ_star ((hint_n.const_mul lam_φ).add (hd_int n))
          (Filter.Eventually.of_forall fun ω ↦ hstep_pt (ζ' n ω) (d_pred n ω))
      exact ⟨hm_succ, hae_succ, hint_succ⟩
  let z : ℕ → ℝ := fun n ↦ ∫ ω, (∑ j : Fin l, |ζ' n ω j - ζ_star j|) ∂P
  let b : ℕ → ℝ := fun n ↦ ∫ ω, (∑ j : Fin l, |d_pred n ω j|) ∂P
  have hz_nonneg : ∀ n, 0 ≤ z n :=
    fun n ↦ integral_nonneg fun ω ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hb_nonneg : ∀ n, 0 ≤ b n :=
    fun n ↦ integral_nonneg fun ω ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hz_rec : ∀ n, z (n + 1) ≤ lam_φ * z n + b n := by
    intro n
    have hbound : z (n + 1) ≤ ∫ ω,
        (lam_φ * (∑ j : Fin l, |ζ' n ω j - ζ_star j|) + ∑ j : Fin l, |d_pred n ω j|) ∂P :=
      integral_mono (hind (n + 1)).2.2
        (((hind n).2.2.const_mul lam_φ).add (hd_int n))
        (fun ω ↦ hstep_pt (ζ' n ω) (d_pred n ω))
    rwa [integral_add ((hind n).2.2.const_mul lam_φ) (hd_int n),
      integral_const_mul] at hbound
  have hb_lim : Tendsto b atTop (𝓝 0) :=
    multi_online_l1_convergence ℱ hx_meas htb hx_ae he_meas he_indep hnoise hf hL
  have hz_lim : Tendsto z atTop (𝓝 0) :=
    tendsto_zero_of_le_mul_add hz_nonneg hb_nonneg hlam₀ hlam₁ hz_rec hb_lim
  have heq : (fun n ↦ ∫ ω, (∑ j : Fin l, |ζ n ω j - ζ_star j|) ∂P) = z := by
    ext n
    refine integral_congr_ae ?_
    filter_upwards [(hind n).2.1] with ω hω
    rw [hω]
  rwa [heq]

private lemma multiNar_init_err_integrable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) {d_y d_u l s : ℕ}
    {u : ℤ → Ω → Fin s → ℝ} (hu_meas : ∀ i : ℤ, Measurable[ℱ i.toNat] (u i))
    {y_init : ℤ → Ω → Fin l → ℝ} (hy_meas : ∀ i : ℤ, Measurable[ℱ 0] (y_init i))
    {ξ : ℕ → Ω → Fin l → ℝ} (hξ_meas : ∀ k, Measurable[ℱ k] (ξ k))
    {M_ξ : ℝ} (hξ_bdd : ∀ k, ∀ᵐ ω ∂P, ∑ r : Fin l, |ξ k ω r| ≤ M_ξ)
    {e : ℕ → Ω → Fin l → ℝ} {ebar : Fin l → ℝ} (hnoise : IsMultiNoise e P ebar)
    {f : ((Fin d_y → Fin l → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) → Fin l → ℝ}
    {Lstar : ℝ≥0} {Mstar : ℝ}
    (hf : LipschitzWith Lstar (WithLp.toLp 1 ∘ f))
    (hf_bdd : ∀ z, ∑ r : Fin l, |f z r| ≤ Mstar)
    (ζ_star : Fin l → ℝ) :
    AEMeasurable (fun ω ↦ ξ 0 ω - multiNarOutput f y_init u 0 ω) P ∧
      Integrable (fun ω ↦ ∑ j : Fin l,
        |(ξ 0 ω - multiNarOutput f y_init u 0 ω) j - ζ_star j|) P := by
  have hf_cont : Continuous f :=
    (PiLp.continuous_ofLp 1 (fun _ : Fin l ↦ ℝ)).comp hf.continuous
  have hy0_meas : Measurable (multiNarOutput f y_init u 0) :=
    ((measurable_multiNarState_and_output ℱ hf_cont.measurable hy_meas hu_meas 0).2).mono
      (ℱ.le 0) le_rfl
  have hξ0_meas : Measurable (ξ 0) := (hξ_meas 0).mono (ℱ.le 0) le_rfl
  have hζ0_aem : AEMeasurable (fun ω ↦ ξ 0 ω - multiNarOutput f y_init u 0 ω) P :=
    (hξ0_meas.sub hy0_meas).aemeasurable
  refine ⟨hζ0_aem, ?_⟩
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  · have : IsProbabilityMeasure P := (hnoise.coord ⟨0, hl⟩).isProbabilityMeasure
    let C₀ : ℝ := |M_ξ| + |Mstar| + ∑ j : Fin l, |ζ_star j|
    refine integrable_sum_abs_of_bound hζ0_aem ζ_star (integrable_const C₀) ?_
    filter_upwards [hξ_bdd 0] with ω hξω
    have hyω : ∑ j : Fin l, |multiNarOutput f y_init u 0 ω j| ≤ Mstar := by
      rw [multiNarOutput_eq]
      exact hf_bdd _
    calc ∑ j : Fin l, |(ξ 0 ω - multiNarOutput f y_init u 0 ω) j - ζ_star j|
        ≤ ∑ j : Fin l, (|ξ 0 ω j| + |multiNarOutput f y_init u 0 ω j| + |ζ_star j|) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          calc |ξ 0 ω j - multiNarOutput f y_init u 0 ω j - ζ_star j|
              ≤ |ξ 0 ω j - multiNarOutput f y_init u 0 ω j| + |ζ_star j| := abs_sub _ _
            _ ≤ (|ξ 0 ω j| + |multiNarOutput f y_init u 0 ω j|) + |ζ_star j| := by
                gcongr
                exact abs_sub _ _
      _ = (∑ j : Fin l, |ξ 0 ω j|) + (∑ j : Fin l, |multiNarOutput f y_init u 0 ω j|) +
            ∑ j : Fin l, |ζ_star j| := by
          simp only [Finset.sum_add_distrib]
      _ ≤ |M_ξ| + |Mstar| + ∑ j : Fin l, |ζ_star j| := by
          gcongr
          · exact hξω.trans (le_abs_self M_ξ)
          · exact hyω.trans (le_abs_self Mstar)

/-- Closed-loop tracking convergence for multi-dimensional recursive plants: if the control sequence
`u` stays almost surely in a bounded set `𝒰`, the initial output history `y_init` and reference
trajectory `ξ` are adapted and almost surely bounded, `f` is bounded and `Lstar`-Lipschitz in
$\ell^1$ output norm with `Lstar ≤ L`, and the closed-loop tracking error
`ξ n ω - multiNarOutput f y_init u n ω` satisfies a `lam_φ`-contracting recurrence around fixed
point `ζ_star` driven by the one-step Lipschitz interpolation error, then the expected $\ell^1$
tracking distance to `ζ_star` converges to `0`. -/
theorem thm_online_theorem {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (d_y d_u l s : ℕ)
    {𝒰 : Set (Fin s → ℝ)} (h𝒰 : Bornology.IsBounded 𝒰)
    {u : ℤ → Ω → Fin s → ℝ} (hu_meas : ∀ i : ℤ, Measurable[ℱ i.toNat] (u i))
    (hu_ae : ∀ i : ℤ, ∀ᵐ ω ∂P, u i ω ∈ 𝒰)
    {y_init : ℤ → Ω → Fin l → ℝ} (hy_meas : ∀ i : ℤ, Measurable[ℱ 0] (y_init i))
    {M_init : ℝ} (hy_bdd : ∀ i : ℤ, ∀ᵐ ω ∂P, ∑ r : Fin l, |y_init i ω r| ≤ M_init)
    {ξ : ℕ → Ω → Fin l → ℝ} (hξ_meas : ∀ k, Measurable[ℱ k] (ξ k))
    {M_ξ : ℝ} (hξ_bdd : ∀ k, ∀ᵐ ω ∂P, ∑ r : Fin l, |ξ k ω r| ≤ M_ξ)
    {e : ℕ → Ω → Fin l → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    {ebar : Fin l → ℝ} (hnoise : IsMultiNoise e P ebar)
    {f : ((Fin d_y → Fin l → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) → Fin l → ℝ}
    {Lstar : ℝ≥0} {Mstar L : ℝ}
    (hf : LipschitzWith Lstar (WithLp.toLp 1 ∘ f))
    (hf_bdd : ∀ z, ∑ r : Fin l, |f z r| ≤ Mstar)
    (hL : (Lstar : ℝ) ≤ L)
    {φ : (Fin l → ℝ) → (Fin l → ℝ)} {lam_φ : ℝ} {ζ_star : Fin l → ℝ}
    (hlam₀ : 0 ≤ lam_φ) (hlam₁ : lam_φ < 1)
    (hφ_lip : ∀ v w : Fin l → ℝ, ∑ j : Fin l, |φ v j - φ w j| ≤ lam_φ * ∑ j : Fin l, |v j - w j|)
    (hφ_fix : φ ζ_star = ζ_star)
    (hrec : ∀ n, ∀ᵐ ω ∂P,
      ξ (n + 1) ω - multiNarOutput f y_init u (n + 1) ω =
        φ (ξ n ω - multiNarOutput f y_init u n ω) +
          (f (multiNarState f y_init u (n + 1) ω) -
            multiLipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n)
              (fun i ↦ multiNarState f y_init u i ω)
              (fun i r ↦ multiNarOutput f y_init u i ω r + e i ω r)
              L (multiNarState f y_init u (n + 1) ω))) :
    Tendsto (fun n ↦ ∫ ω,
      (∑ j : Fin l, |(ξ n ω - multiNarOutput f y_init u n ω) j - ζ_star j|) ∂P)
      atTop (𝓝 0) := by
  have hf_cont : Continuous f :=
    (PiLp.continuous_ofLp 1 (fun _ : Fin l ↦ ℝ)).comp hf.continuous
  have hx_meas : ∀ k, Measurable[ℱ k] (multiNarState f y_init u k) :=
    fun k ↦ (measurable_multiNarState_and_output ℱ hf_cont.measurable hy_meas hu_meas k).1
  obtain ⟨𝓧_bnd, _, htb, hx_ae⟩ :=
    multiNar_exists_totallyBounded_stateSet hf_bdd hy_bdd h𝒰 hu_ae
  obtain ⟨hζ₀_meas, hint₀⟩ :=
    multiNar_init_err_integrable ℱ hu_meas hy_meas hξ_meas hξ_bdd hnoise hf hf_bdd ζ_star
  refine online_tracking_contraction ℱ hx_meas htb hx_ae he_meas he_indep hnoise
    hf.lipschitzOnWith hL hlam₀ hlam₁ hφ_lip hφ_fix hζ₀_meas hint₀ ?_
  intro n
  filter_upwards [hrec n] with ω hω
  simpa only [multiNarOutput_eq] using hω

/-! ### Schur-Stable Linear Closed-Loop Tracking -/

private lemma sum_abs_mulVec_le {l_ζ l : ℕ} (B_d : Matrix (Fin l_ζ) (Fin l) ℝ)
    (v : Fin l → ℝ) :
    ∑ i : Fin l_ζ, |(B_d *ᵥ v) i| ≤
      (∑ i : Fin l_ζ, ∑ j : Fin l, |B_d i j|) * ∑ j : Fin l, |v j| := by
  calc ∑ i : Fin l_ζ, |(B_d *ᵥ v) i|
      = ∑ i : Fin l_ζ, |∑ j : Fin l, B_d i j * v j| := by
        simp [Matrix.mulVec, dotProduct]
    _ ≤ ∑ i : Fin l_ζ, ∑ j : Fin l, |B_d i j * v j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin l, (∑ i : Fin l_ζ, |B_d i j|) * |v j| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ abs_mul (B_d i j) (v j)
    _ ≤ ∑ j : Fin l, (∑ i : Fin l_ζ, ∑ r : Fin l, |B_d i r|) * |v j| := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact Finset.single_le_sum (f := fun r ↦ |B_d i r|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ j)
    _ = (∑ i : Fin l_ζ, ∑ r : Fin l, |B_d i r|) * ∑ j : Fin l, |v j| := by
        rw [← Finset.mul_sum]

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α] (I : Finset ι)
    {g : ι → α → ℝ} (hg : ∀ i ∈ I, Continuous (g i)) :
    Continuous (fun x ↦ ∑ i ∈ I, g i x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, g i x) =
        fun x ↦ g a x + ∑ i ∈ s, g i x :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hsum]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma continuous_mulVec_real {l_ζ l : ℕ} (B : Matrix (Fin l_ζ) (Fin l) ℝ) :
    Continuous (fun v : Fin l → ℝ ↦ B *ᵥ v) :=
  continuous_pi fun i ↦ by
    simpa only [Matrix.mulVec, dotProduct] using
      continuous_finset_sum_real Finset.univ (g := fun j (v : Fin l → ℝ) ↦ B i j * v j)
        fun j _ ↦ continuous_const.mul (continuous_apply j)

/-- Causal Schur-stable linear closed-loop tracking convergence on a pseudometric input space: if
`matrixSpectralRadius M < 1`, the disturbance coupling matrix is `B_d`, and the tracking error
`ζ_n` evolves almost surely as `M *ᵥ ζ_n + B_d *ᵥ d_n` where `d_n` is the one-step
multi-dimensional Lipschitz interpolation error, then the expected $\ell^1$ state norm of `ζ_n`
converges to `0`. -/
theorem online_tracking_spectral_lt_one {Ω X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} (ℱ : Filtration ℕ mΩ)
    {x : ℕ → Ω → X} (hx_meas : ∀ k, Measurable[ℱ k] (x k))
    {𝓧_bnd : Set X} (htb : TotallyBounded 𝓧_bnd) (hx_ae : ∀ k, ∀ᵐ ω ∂P, x k ω ∈ 𝓧_bnd)
    {l l_ζ : ℕ} {e : ℕ → Ω → Fin l → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    {ebar : Fin l → ℝ} (hnoise : IsMultiNoise e P ebar)
    {f : X → Fin l → ℝ} {Lstar : ℝ≥0} {L : ℝ}
    (hf : LipschitzOnWith Lstar (WithLp.toLp 1 ∘ f) 𝓧_bnd) (hL : (Lstar : ℝ) ≤ L)
    {M : Matrix (Fin l_ζ) (Fin l_ζ) ℝ} (hM : matrixSpectralRadius M < 1)
    (B_d : Matrix (Fin l_ζ) (Fin l) ℝ)
    {ζ : ℕ → Ω → Fin l_ζ → ℝ}
    (hζ₀_meas : AEMeasurable (ζ 0) P)
    (hint₀ : Integrable (fun ω ↦ ∑ j : Fin l_ζ, |ζ 0 ω j|) P)
    (hrec : ∀ n, ∀ᵐ ω ∂P, ζ (n + 1) ω = M *ᵥ ζ n ω +
      B_d *ᵥ (f (x (n + 1) ω) - multiLipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i ↦ x i ω) (fun i r ↦ f (x i ω) r + e i ω r) L (x (n + 1) ω))) :
    Tendsto (fun n ↦ ∫ ω, (∑ j : Fin l_ζ, |ζ n ω j|) ∂P) atTop (𝓝 0) := by
  let d_pred : ℕ → Ω → Fin l → ℝ := fun n ω ↦
    f (x (n + 1) ω) - multiLipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n)
      (fun i ↦ x i ω) (fun i r ↦ f (x i ω) r + e i ω r) L (x (n + 1) ω)
  let d : ℕ → Ω → Fin l_ζ → ℝ := fun n ω ↦ B_d *ᵥ d_pred n ω
  let C_B : ℝ := ∑ i : Fin l_ζ, ∑ j : Fin l, |B_d i j|
  have hCB_nonneg : 0 ≤ C_B :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hd_meas : ∀ n, AEMeasurable (d n) P := fun n ↦
    (continuous_mulVec_real B_d).measurable.comp_aemeasurable
      (aemeasurable_online_pred_err ℱ hx_meas hx_ae he_meas L hf n)
  have hd_pred_int : ∀ n, Integrable (fun ω ↦ ∑ j : Fin l, |d_pred n ω j|) P :=
    fun n ↦ integrable_multi_online_l1_error ℱ hx_meas htb hx_ae he_meas hnoise hf hL n
  have hd_int : ∀ n, Integrable (fun ω ↦ ∑ i : Fin l_ζ, |d n ω i|) P := by
    intro n
    simpa only [Pi.zero_apply, sub_zero] using
      integrable_sum_abs_of_bound (hd_meas n) 0 ((hd_pred_int n).const_mul C_B)
        (Filter.Eventually.of_forall fun ω ↦ by
          simpa only [Pi.zero_apply, sub_zero] using sum_abs_mulVec_le B_d (d_pred n ω))
  have hd_lim : Tendsto (fun n ↦ ∫ ω, (∑ i : Fin l_ζ, |d n ω i|) ∂P) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun n ↦ C_B * ∫ ω, (∑ j : Fin l, |d_pred n ω j|) ∂P)
      (fun n ↦ integral_nonneg fun ω ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (fun n ↦ ?_) ?_
    · rw [← integral_const_mul]
      exact integral_mono (hd_int n) ((hd_pred_int n).const_mul C_B)
        fun ω ↦ sum_abs_mulVec_le B_d (d_pred n ω)
    · have hconv := multi_online_l1_convergence ℱ hx_meas htb hx_ae he_meas he_indep hnoise hf hL
      simpa only [d_pred, Pi.sub_apply, mul_zero] using tendsto_const_nhds.mul hconv
  let ζ' : ℕ → Ω → Fin l_ζ → ℝ :=
    Nat.rec (ζ 0) (fun n prev ω ↦ M *ᵥ prev ω + d n ω)
  let C_M : ℝ := ∑ i : Fin l_ζ, ∑ j : Fin l_ζ, |M i j|
  have hind : ∀ n, AEMeasurable (ζ' n) P ∧ (ζ n =ᵐ[P] ζ' n) ∧
      Integrable (fun ω ↦ ∑ j : Fin l_ζ, |ζ' n ω j|) P := by
    intro n
    induction n with
    | zero => exact ⟨hζ₀_meas, EventuallyEq.rfl, hint₀⟩
    | succ n ih =>
      rcases ih with ⟨hm_n, hae_n, hint_n⟩
      have hm_succ : AEMeasurable (ζ' (n + 1)) P :=
        ((continuous_mulVec_real M).measurable.comp_aemeasurable hm_n).add (hd_meas n)
      have hae_succ : ζ (n + 1) =ᵐ[P] ζ' (n + 1) := by
        filter_upwards [hrec n, hae_n] with ω h1 h2
        rw [h1, h2]
      have hint_succ : Integrable (fun ω ↦ ∑ j : Fin l_ζ, |ζ' (n + 1) ω j|) P := by
        simpa only [Pi.zero_apply, sub_zero] using
          integrable_sum_abs_of_bound hm_succ 0
            ((hint_n.const_mul C_M).add (hd_int n))
            (Filter.Eventually.of_forall fun ω ↦ by
              simp only [Pi.zero_apply, sub_zero]
              calc ∑ j : Fin l_ζ, |(M *ᵥ ζ' n ω + d n ω) j|
                  ≤ ∑ j : Fin l_ζ, (|(M *ᵥ ζ' n ω) j| + |d n ω j|) :=
                    Finset.sum_le_sum fun j _ ↦ abs_add_le _ _
                _ = (∑ j : Fin l_ζ, |(M *ᵥ ζ' n ω) j|) + ∑ j : Fin l_ζ, |d n ω j| :=
                    Finset.sum_add_distrib
                _ ≤ C_M * (∑ j : Fin l_ζ, |ζ' n ω j|) + ∑ j : Fin l_ζ, |d n ω j| := by
                    gcongr
                    exact sum_abs_mulVec_le M (ζ' n ω))
      exact ⟨hm_succ, hae_succ, hint_succ⟩
  have hζ'_lim : Tendsto (fun n ↦ ∫ ω, (∑ j : Fin l_ζ, |ζ' n ω j|) ∂P) atTop (𝓝 0) :=
    tendsto_l1_expectation_zero_of_matrixSpectralRadius_lt_one
      (fun _ _ ↦ rfl) hM (hind 0).2.2 hd_int hd_lim
  have heq : (fun n ↦ ∫ ω, (∑ j : Fin l_ζ, |ζ n ω j|) ∂P) =
      fun n ↦ ∫ ω, (∑ j : Fin l_ζ, |ζ' n ω j|) ∂P := by
    ext n
    refine integral_congr_ae ?_
    filter_upwards [(hind n).2.1] with ω hω
    rw [hω]
  rwa [heq]

/-- Closed-loop tracking convergence for multi-dimensional recursive plants under Schur-stable
linear error dynamics: if `matrixSpectralRadius M < 1` and the plant tracking error
`ξ n ω - multiNarOutput f y_init u n ω` evolves almost surely as `M *ᵥ ζ_n + d_n` where `d_n` is
the one-step Lipschitz interpolation error, then the expected $\ell^1$ tracking error converges to
`0`. -/
theorem cor_online_theorem {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (d_y d_u l s : ℕ)
    {𝒰 : Set (Fin s → ℝ)} (h𝒰 : Bornology.IsBounded 𝒰)
    {u : ℤ → Ω → Fin s → ℝ} (hu_meas : ∀ i : ℤ, Measurable[ℱ i.toNat] (u i))
    (hu_ae : ∀ i : ℤ, ∀ᵐ ω ∂P, u i ω ∈ 𝒰)
    {y_init : ℤ → Ω → Fin l → ℝ} (hy_meas : ∀ i : ℤ, Measurable[ℱ 0] (y_init i))
    {M_init : ℝ} (hy_bdd : ∀ i : ℤ, ∀ᵐ ω ∂P, ∑ r : Fin l, |y_init i ω r| ≤ M_init)
    {ξ : ℕ → Ω → Fin l → ℝ} (hξ_meas : ∀ k, Measurable[ℱ k] (ξ k))
    {M_ξ : ℝ} (hξ_bdd : ∀ k, ∀ᵐ ω ∂P, ∑ r : Fin l, |ξ k ω r| ≤ M_ξ)
    {e : ℕ → Ω → Fin l → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    {ebar : Fin l → ℝ} (hnoise : IsMultiNoise e P ebar)
    {f : ((Fin d_y → Fin l → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) → Fin l → ℝ}
    {Lstar : ℝ≥0} {Mstar L : ℝ}
    (hf : LipschitzWith Lstar (WithLp.toLp 1 ∘ f))
    (hf_bdd : ∀ z, ∑ r : Fin l, |f z r| ≤ Mstar)
    (hL : (Lstar : ℝ) ≤ L)
    {M : Matrix (Fin l) (Fin l) ℝ} (hM : matrixSpectralRadius M < 1)
    (hrec : ∀ n, ∀ᵐ ω ∂P,
      ξ (n + 1) ω - multiNarOutput f y_init u (n + 1) ω =
        M *ᵥ (ξ n ω - multiNarOutput f y_init u n ω) +
          (f (multiNarState f y_init u (n + 1) ω) -
            multiLipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n)
              (fun i ↦ multiNarState f y_init u i ω)
              (fun i r ↦ multiNarOutput f y_init u i ω r + e i ω r)
              L (multiNarState f y_init u (n + 1) ω))) :
    Tendsto (fun n ↦ ∫ ω, (∑ j : Fin l, |(ξ n ω - multiNarOutput f y_init u n ω) j|) ∂P)
      atTop (𝓝 0) := by
  have hf_cont : Continuous f :=
    (PiLp.continuous_ofLp 1 (fun _ : Fin l ↦ ℝ)).comp hf.continuous
  have hx_meas : ∀ k, Measurable[ℱ k] (multiNarState f y_init u k) :=
    fun k ↦ (measurable_multiNarState_and_output ℱ hf_cont.measurable hy_meas hu_meas k).1
  obtain ⟨𝓧_bnd, _, htb, hx_ae⟩ :=
    multiNar_exists_totallyBounded_stateSet hf_bdd hy_bdd h𝒰 hu_ae
  obtain ⟨hζ₀_meas, hint₀⟩ :=
    multiNar_init_err_integrable ℱ hu_meas hy_meas hξ_meas hξ_bdd hnoise hf hf_bdd 0
  have hint₀' : Integrable (fun ω ↦ ∑ j : Fin l,
      |(ξ 0 ω - multiNarOutput f y_init u 0 ω) j|) P := by
    simpa only [Pi.zero_apply, sub_zero] using hint₀
  refine online_tracking_spectral_lt_one ℱ hx_meas htb hx_ae he_meas he_indep hnoise
    hf.lipschitzOnWith hL hM (1 : Matrix (Fin l) (Fin l) ℝ) hζ₀_meas hint₀' ?_
  intro n
  filter_upwards [hrec n] with ω hω
  simpa only [multiNarOutput_eq, Matrix.one_mulVec] using hω

/-! ### Single-Pendulum Model-Reference Adaptive Control -/

/-- Uncertain angular acceleration $- \sin(q) - \dot q$ of the unit-parameter single pendulum on
state $x = (q, \dot q) \in \mathbb{R}^2$. -/
noncomputable def pendulumAccel (x : Fin 2 → ℝ) : ℝ :=
  -Real.sin (x 0) - x 1

theorem pendulumAccel_def : pendulumAccel = fun x ↦ -Real.sin (x 0) - x 1 := by
  rfl

@[simp]
theorem pendulumAccel_apply (x : Fin 2 → ℝ) :
    pendulumAccel x = -Real.sin (x 0) - x 1 := by
  rfl

/-- The single-pendulum angular acceleration map `pendulumAccel` is `1`-Lipschitz with respect to
the $\ell^1$ state norm on $\mathbb{R}^2$. -/
theorem lipschitzWith_pendulumAccel :
    LipschitzWith 1 (pendulumAccel ∘ WithLp.ofLp (p := 1)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  rw [PiLp.dist_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp only [Function.comp_apply, pendulumAccel_apply, ENNReal.toReal_one, Real.rpow_one,
    one_div_one, NNReal.coe_one, one_mul, Real.dist_eq, Fin.sum_univ_two]
  have hsin := Real.abs_sin_sub_sin_le (u.ofLp 0) (v.ofLp 0)
  calc |-Real.sin (u.ofLp 0) - u.ofLp 1 - (-Real.sin (v.ofLp 0) - v.ofLp 1)|
      = |-(Real.sin (u.ofLp 0) - Real.sin (v.ofLp 0)) + -(u.ofLp 1 - v.ofLp 1)| := by ring_nf
    _ ≤ |-(Real.sin (u.ofLp 0) - Real.sin (v.ofLp 0))| + |-(u.ofLp 1 - v.ofLp 1)| :=
        abs_add_le _ _
    _ = |Real.sin (u.ofLp 0) - Real.sin (v.ofLp 0)| + |u.ofLp 1 - v.ofLp 1| := by
        rw [abs_neg, abs_neg]
    _ ≤ |u.ofLp 0 - v.ofLp 0| + |u.ofLp 1 - v.ofLp 1| := by linarith

/-- Algebraic closed-loop Euler error identity for torque-actuated pendulum setpoint tracking:
applying control $u = -\hat f - K_1 (x_0 - \theta_{\mathrm{ref}}) - K_2 x_1$ yields tracking error
dynamics governed by `pendulumMatrix Δ K₁ K₂` plus acceleration estimation residual
$[0, \Delta (f - \hat f)]^\top$. -/
theorem pendulumEulerStep_sub_setpoint (Δ K₁ K₂ θ_ref : ℝ) (x : Fin 2 → ℝ) (f_val f_hat : ℝ) :
    ![x 0 + Δ * x 1, x 1 + Δ * (f_val + (-f_hat - K₁ * (x 0 - θ_ref) - K₂ * x 1))] -
        ![θ_ref, 0] =
      pendulumMatrix Δ K₁ K₂ *ᵥ (x - ![θ_ref, 0]) + ![0, Δ * (f_val - f_hat)] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail,
      pendulumMatrix_zero_zero, pendulumMatrix_zero_one, pendulumMatrix_one_zero,
      pendulumMatrix_one_one] <;>
    ring

private lemma isMultiNoise_fin_one_of_isGeneralNoise {Ω ι : Type*} [MeasurableSpace Ω]
    {e : ι → Ω → ℝ} {P : Measure Ω} {ebar : ℝ} (hnoise : IsGeneralNoise e P ebar) :
    IsMultiNoise (fun k ω (_ : Fin 1) ↦ e k ω) P (fun _ ↦ ebar) := by
  rcases (isGeneralNoise_iff e P ebar).mp hnoise with
    ⟨hebar, hindep, hident, hbdd, epsbar, heps, htail⟩
  have hmeas_emb : Measurable (fun (t : ℝ) (_ : Fin 1) ↦ t) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id
  refine (isMultiNoise_iff (fun k ω (_ : Fin 1) ↦ e k ω) P (fun _ ↦ ebar)).mpr ?_
  refine ⟨fun _ ↦ hebar, ?_, ?_, fun k _ ↦ hbdd k, fun _ ↦ ⟨epsbar, heps, htail⟩⟩
  · exact hindep.comp (fun _ t (_ : Fin 1) ↦ t) (fun _ ↦ hmeas_emb)
  · intro k₁ k₂
    exact (hident k₁ k₂).comp hmeas_emb

/-- Closed-loop expected $\ell^1$ setpoint tracking convergence for the Euler-discretized single
pendulum with sampling period $\Delta = 1 / 10$, proportional-derivative gains $K_1 = K_2 = 1$,
Lipschitz constant $L \ge 1$, and setpoint $[2 \pi, 0]^\top$. -/
theorem pendulumClosedLoop_tracking_convergence {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (ℱ : Filtration ℕ mΩ)
    {x : ℕ → Ω → Fin 2 → ℝ} (hx_meas : ∀ k, Measurable[ℱ k] (x k))
    {𝓧_bnd : Set (Fin 2 → ℝ)} (hbdd : Bornology.IsBounded 𝓧_bnd)
    (hx_ae : ∀ k, ∀ᵐ ω ∂P, x k ω ∈ 𝓧_bnd)
    {e : ℕ → Ω → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    {ebar : ℝ} (hnoise : IsGeneralNoise e P ebar)
    {L : ℝ} (hL : 1 ≤ L)
    (hrec : ∀ n, ∀ᵐ ω ∂P, x (n + 2) ω =
      ![x (n + 1) ω 0 + (1 / 10 : ℝ) * x (n + 1) ω 1,
        x (n + 1) ω 1 + (1 / 10 : ℝ) * (pendulumAccel (x (n + 1) ω) +
          (-lipschitzInterp (X := PiLp 1 (fun _ : Fin 2 ↦ ℝ))
              (Finset.range (n + 1)) (rangeSucc_nonempty n)
              (fun i ↦ WithLp.toLp 1 (x i ω))
              (fun i ↦ pendulumAccel (x i ω) + e i ω)
              L (WithLp.toLp 1 (x (n + 1) ω)) -
            (x (n + 1) ω 0 - 2 * Real.pi) - x (n + 1) ω 1))]) :
    Tendsto (fun n ↦ ∫ ω, (∑ j : Fin 2, |x n ω j - (![2 * Real.pi, 0] : Fin 2 → ℝ) j|) ∂P)
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hnoise.isProbabilityMeasure
  let toLpMap : (Fin 2 → ℝ) → PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1
  have htoLp_cont : Continuous toLpMap :=
    (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous
  let x_lp : ℕ → Ω → PiLp 1 (fun _ : Fin 2 ↦ ℝ) := fun k ω ↦ toLpMap (x k ω)
  have hx_lp_meas : ∀ k, Measurable[ℱ k] (x_lp k) :=
    fun k ↦ htoLp_cont.measurable.comp (hx_meas k)
  let 𝓧_lp : Set (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := toLpMap '' 𝓧_bnd
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  have htb_lp : TotallyBounded 𝓧_lp := by
    refine (isCompact_closedBall (0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ))
      (2 * max R 0)).totallyBounded.subset ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [Metric.mem_closedBall, PiLp.dist_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp only [toLpMap, ENNReal.toReal_one, Real.rpow_one, one_div_one, Fin.sum_univ_two,
      WithLp.ofLp_zero, Pi.zero_apply, Real.dist_eq, sub_zero]
    have hdist : dist w 0 ≤ max R 0 := (Metric.mem_closedBall.mp (hR hw)).trans (le_max_left R 0)
    have hw0 : |w 0| ≤ max R 0 := by simpa using (dist_le_pi_dist w 0 0).trans hdist
    have hw1 : |w 1| ≤ max R 0 := by simpa using (dist_le_pi_dist w 0 1).trans hdist
    linarith
  have hx_lp_ae : ∀ k, ∀ᵐ ω ∂P, x_lp k ω ∈ 𝓧_lp := by
    intro k
    filter_upwards [hx_ae k] with ω hω
    exact Set.mem_image_of_mem toLpMap hω
  let e_vec : ℕ → Ω → Fin 1 → ℝ := fun k ω _ ↦ e k ω
  have he_vec_meas : ∀ k, Measurable[ℱ (k + 1)] (e_vec k) :=
    fun k ↦ (@measurable_pi_iff Ω (Fin 1) (fun _ ↦ ℝ) (ℱ (k + 1)) _ _).mpr fun _ ↦ he_meas k
  have he_vec_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e_vec k) inferInstance) P := by
    intro k
    refine indep_of_indep_of_le_right (he_indep k) ?_
    change MeasurableSpace.comap ((fun (t : ℝ) (_ : Fin 1) ↦ t) ∘ e k) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_iff.mpr fun _ ↦ measurable_id).comap_le
  have hnoise_vec : IsMultiNoise e_vec P (fun _ ↦ ebar) :=
    isMultiNoise_fin_one_of_isGeneralNoise hnoise
  let f_vec : PiLp 1 (fun _ : Fin 2 ↦ ℝ) → Fin 1 → ℝ := fun z _ ↦ pendulumAccel z.ofLp
  have hf_vec : LipschitzOnWith 1 (WithLp.toLp 1 ∘ f_vec) 𝓧_lp := by
    refine LipschitzWith.lipschitzOnWith ?_
    rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    rw [PiLp.dist_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp only [Function.comp_apply, ENNReal.toReal_one, Real.rpow_one, one_div_one,
      Fin.sum_univ_one]
    exact lipschitzWith_pendulumAccel.dist_le_mul u v
  let x_ref : Fin 2 → ℝ := ![2 * Real.pi, 0]
  let ζ_tilde : ℕ → Ω → Fin 2 → ℝ := fun n ω ↦ x (n + 1) ω - x_ref
  have hζ₀_meas : AEMeasurable (ζ_tilde 0) P :=
    (((hx_meas 1).mono (ℱ.le 1) le_rfl).sub measurable_const).aemeasurable
  have hint₀ : Integrable (fun ω ↦ ∑ j : Fin 2, |ζ_tilde 0 ω j|) P := by
    refine (integrable_sum_abs_of_bound hζ₀_meas 0
      (integrable_const (2 * max R 0 + |2 * Real.pi|)) ?_).congr
      (Filter.Eventually.of_forall fun ω ↦ by simp)
    filter_upwards [hx_ae 1] with ω hω
    have hdist : dist (x 1 ω) 0 ≤ max R 0 :=
      (Metric.mem_closedBall.mp (hR hω)).trans (le_max_left R 0)
    have hc0 : |x 1 ω 0| ≤ max R 0 := by
      simpa using (dist_le_pi_dist (x 1 ω) 0 0).trans hdist
    have hc1 : |x 1 ω 1| ≤ max R 0 := by
      simpa using (dist_le_pi_dist (x 1 ω) 0 1).trans hdist
    have hsub : |x 1 ω 0 - 2 * Real.pi| ≤ |x 1 ω 0| + |2 * Real.pi| := abs_sub _ _
    simp only [ζ_tilde, x_ref, zero_add, Pi.zero_apply, sub_zero, Fin.sum_univ_two, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  let B_d : Matrix (Fin 2) (Fin 1) ℝ := !![0; (1 / 10 : ℝ)]
  have hlim_shift : Tendsto (fun n ↦ ∫ ω, (∑ j : Fin 2, |ζ_tilde n ω j|) ∂P) atTop (𝓝 0) := by
    refine online_tracking_spectral_lt_one ℱ hx_lp_meas htb_lp hx_lp_ae he_vec_meas he_vec_indep
      hnoise_vec hf_vec (by exact_mod_cast hL) matrixSpectralRadius_pendulumMatrix_lt_one B_d
      hζ₀_meas hint₀ ?_
    intro n
    filter_upwards [hrec n] with ω hω
    have hstep := pendulumEulerStep_sub_setpoint (1 / 10 : ℝ) 1 1 (2 * Real.pi) (x (n + 1) ω)
      (pendulumAccel (x (n + 1) ω))
      (lipschitzInterp (X := PiLp 1 (fun _ : Fin 2 ↦ ℝ))
        (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i ↦ WithLp.toLp 1 (x i ω))
        (fun i ↦ pendulumAccel (x i ω) + e i ω)
        L (WithLp.toLp 1 (x (n + 1) ω)))
    have hB : B_d *ᵥ (f_vec (x_lp (n + 1) ω) -
        multiLipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n)
          (fun i ↦ x_lp i ω) (fun i r ↦ f_vec (x_lp i ω) r + e_vec i ω r) L
          (x_lp (n + 1) ω)) =
        ![0, (1 / 10 : ℝ) * (pendulumAccel (x (n + 1) ω) -
          lipschitzInterp (X := PiLp 1 (fun _ : Fin 2 ↦ ℝ))
            (Finset.range (n + 1)) (rangeSucc_nonempty n)
            (fun i ↦ WithLp.toLp 1 (x i ω))
            (fun i ↦ pendulumAccel (x i ω) + e i ω)
            L (WithLp.toLp 1 (x (n + 1) ω)))] := by
      ext j
      fin_cases j <;>
        simp [B_d, f_vec, x_lp, toLpMap, e_vec, Matrix.mulVec, dotProduct,
          multiLipschitzInterp_apply]
    change x (n + 2) ω - x_ref = _
    rw [hω, hB]
    simpa [ζ_tilde, x_ref, one_mul] using hstep
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp hlim_shift

/-! ### Joint Closed-Loop Stochastic Non-Vacuity Witness -/

private noncomputable def unitIntervalUniformMeasure : Measure ℝ :=
  volume.withDensity ((Set.Icc (-1 : ℝ) 1).indicator fun _ ↦ ENNReal.ofReal (2 * (1 : ℝ))⁻¹)

private lemma isProbabilityMeasure_unitIntervalUniformMeasure :
    IsProbabilityMeasure unitIntervalUniformMeasure := by
  constructor
  rw [unitIntervalUniformMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by positivity)]
  norm_num

private noncomputable def witnessPlant
    (z : (Fin 1 → Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ)) : Fin 1 → ℝ :=
  fun _ ↦ max (-10 : ℝ) (min 10 ((1 / 8 : ℝ) * z.1 0 0 + (3 / 4 : ℝ) * z.2 0 0))

private lemma witnessPlant_apply_of_abs_le {a b : ℝ}
    (hab : |(1 / 8 : ℝ) * a + (3 / 4 : ℝ) * b| ≤ 10) :
    witnessPlant (fun _ _ ↦ a, fun _ _ ↦ b) 0 = (1 / 8 : ℝ) * a + (3 / 4 : ℝ) * b := by
  rcases abs_le.mp hab with ⟨h1, h2⟩
  dsimp only [witnessPlant]
  rw [min_eq_right h2, max_eq_right h1]

private lemma witnessPlant_sum_abs_le
    (z : (Fin 1 → Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ)) :
    ∑ r : Fin 1, |witnessPlant z r| ≤ 10 := by
  simp only [witnessPlant, Fin.sum_univ_one]
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma abs_clamp10_sub_le (u v : ℝ) :
    |max (-10 : ℝ) (min 10 u) - max (-10 : ℝ) (min 10 v)| ≤ |u - v| := by
  have h1 := le_abs_self (u - v)
  have h2 := neg_le_abs (u - v)
  simp only [max_def, min_def]
  split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma lipschitzWith_witnessPlant :
    LipschitzWith 1 (WithLp.toLp 1 ∘ witnessPlant) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro z w
  rw [PiLp.dist_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp only [Function.comp_apply, ENNReal.toReal_one, Real.rpow_one, one_div_one, NNReal.coe_one,
    one_mul, Fin.sum_univ_one, Real.dist_eq]
  have hz1 : |z.1 0 0 - w.1 0 0| ≤ dist z w := by
    have ha := dist_le_pi_dist (z.1 0) (w.1 0) 0
    have hb := dist_le_pi_dist z.1 w.1 0
    exact (Real.dist_eq _ _ ▸ ha).trans (hb.trans (le_max_left _ _))
  have hz2 : |z.2 0 0 - w.2 0 0| ≤ dist z w := by
    have ha := dist_le_pi_dist (z.2 0) (w.2 0) 0
    have hb := dist_le_pi_dist z.2 w.2 0
    exact (Real.dist_eq _ _ ▸ ha).trans (hb.trans (le_max_right _ _))
  have hclamp := abs_clamp10_sub_le ((1 / 8 : ℝ) * z.1 0 0 + (3 / 4 : ℝ) * z.2 0 0)
    ((1 / 8 : ℝ) * w.1 0 0 + (3 / 4 : ℝ) * w.2 0 0)
  have hlin : |((1 / 8 : ℝ) * z.1 0 0 + (3 / 4 : ℝ) * z.2 0 0) -
      ((1 / 8 : ℝ) * w.1 0 0 + (3 / 4 : ℝ) * w.2 0 0)| ≤ dist z w := by
    have habs := abs_add_le ((1 / 8 : ℝ) * (z.1 0 0 - w.1 0 0))
      ((3 / 4 : ℝ) * (z.2 0 0 - w.2 0 0))
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 8),
      abs_of_pos (by positivity : (0 : ℝ) < 3 / 4)] at habs
    have heq : ((1 / 8 : ℝ) * z.1 0 0 + (3 / 4 : ℝ) * z.2 0 0) -
        ((1 / 8 : ℝ) * w.1 0 0 + (3 / 4 : ℝ) * w.2 0 0) =
        (1 / 8 : ℝ) * (z.1 0 0 - w.1 0 0) + (3 / 4 : ℝ) * (z.2 0 0 - w.2 0 0) := by ring
    rw [heq]
    linarith [dist_nonneg (x := z) (y := w)]
  exact hclamp.trans hlin

private noncomputable def witnessControlMap (n : ℕ)
    (st : ℕ → (Fin 1 → Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ)) (obs : ℕ → ℝ) (y_prev : ℝ)
    (c : ℝ) : ℝ :=
  (2 / 3 : ℝ) * lipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n)
    st obs 1 (fun _ _ ↦ y_prev, fun _ _ ↦ c) + (1 / 6 : ℝ) * y_prev

private lemma contractingWith_witnessControlMap (n : ℕ)
    (st : ℕ → (Fin 1 → Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ)) (obs : ℕ → ℝ) (y_prev : ℝ) :
    ContractingWith (2 / 3 : ℝ≥0) (witnessControlMap n st obs y_prev) := by
  refine ⟨by norm_num, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro c₁ c₂
  let q : ℝ → (Fin 1 → Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ) :=
    fun c ↦ (fun _ _ ↦ y_prev, fun _ _ ↦ c)
  have hq : dist (q c₁) (q c₂) ≤ dist c₁ c₂ := by
    rw [Prod.dist_eq, max_le_iff]
    refine ⟨by simp [q, dist_nonneg], ?_⟩
    exact (dist_pi_le_iff dist_nonneg).mpr fun _ ↦ (dist_pi_le_iff dist_nonneg).mpr fun _ ↦ le_rfl
  have hlip := (lipschitzInterp_lipschitzWith (Finset.range (n + 1)) (rangeSucc_nonempty n)
    st obs (by positivity : (0 : ℝ) ≤ 1)).dist_le_mul (q c₁) (q c₂)
  have h1 : Real.toNNReal 1 = 1 := by ext; simp
  rw [Real.dist_eq, h1, NNReal.coe_one, one_mul] at hlip
  have hlip' : |lipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n) st obs 1 (q c₁) -
      lipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n) st obs 1 (q c₂)| ≤
      dist c₁ c₂ := hlip.trans hq
  rw [Real.dist_eq]
  simp only [witnessControlMap]
  have hcoe : ((2 / 3 : ℝ≥0) : ℝ) = 2 / 3 := by norm_num
  rw [hcoe]
  have hsub : ((2 / 3 : ℝ) *
        lipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n) st obs 1 (q c₁) +
        (1 / 6 : ℝ) * y_prev) -
      ((2 / 3 : ℝ) *
        lipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n) st obs 1 (q c₂) +
        (1 / 6 : ℝ) * y_prev) =
      (2 / 3 : ℝ) * (lipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n) st obs 1 (q c₁) -
        lipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n) st obs 1 (q c₂)) := by ring
  rw [hsub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / 3)]
  exact mul_le_mul_of_nonneg_left hlip' (by positivity)

private noncomputable def witnessStateFromPrefix (pref : ℕ → (ℕ → ℝ) → ℝ × ℝ)
    (m : ℕ) (ω : ℕ → ℝ) : (Fin 1 → Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ) :=
  if m = 0 then (fun _ _ ↦ 0, fun _ _ ↦ (pref 0 ω).1)
  else (fun _ _ ↦ (pref (m - 1) ω).2, fun _ _ ↦ (pref m ω).1)

private noncomputable def witnessUYPrefix : ℕ → ℕ → (ℕ → ℝ) → ℝ × ℝ
  | 0, _, _ => (4 / 3, 1)
  | n + 1, i, ω =>
      if i ≤ n then witnessUYPrefix n i ω
      else
        let u_next := ContractingWith.fixedPoint
          (witnessControlMap n (fun m ↦ witnessStateFromPrefix (witnessUYPrefix n) m ω)
            (fun m ↦ (witnessUYPrefix n m ω).2 + ω (m + 1)) (witnessUYPrefix n n ω).2)
          (contractingWith_witnessControlMap n _ _ _)
        (u_next, witnessPlant (fun _ _ ↦ (witnessUYPrefix n n ω).2, fun _ _ ↦ u_next) 0)

private lemma witnessUYPrefix_stable {n m i : ℕ} (hi : i ≤ n) (hnm : n ≤ m) (ω : ℕ → ℝ) :
    witnessUYPrefix m i ω = witnessUYPrefix n i ω := by
  induction hnm with
  | refl => rfl
  | @step k hnk ih =>
    have hik : i ≤ k := hi.trans hnk
    simp [witnessUYPrefix, hik, ih]

private noncomputable def witnessControl (z : ℤ) (ω : ℕ → ℝ) : Fin 1 → ℝ :=
  if z < 0 then fun _ ↦ 0 else fun _ ↦ (witnessUYPrefix z.toNat z.toNat ω).1

private def witnessInit (_ : ℤ) (_ : ℕ → ℝ) : Fin 1 → ℝ := fun _ ↦ 0

private lemma witness_multiNar_eq (k : ℕ) (ω : ℕ → ℝ) :
    multiNarState witnessPlant witnessInit witnessControl k ω =
      witnessStateFromPrefix (fun m ↦ witnessUYPrefix m m) k ω ∧
    multiNarOutput witnessPlant witnessInit witnessControl k ω =
      fun _ ↦ (witnessUYPrefix k k ω).2 := by
  induction k with
  | zero =>
    have hst : multiNarState witnessPlant witnessInit witnessControl 0 ω =
        (fun _ _ ↦ 0, fun _ _ ↦ (4 / 3 : ℝ)) := by
      rw [multiNarState_def]
      ext j r <;> simp [Fin.eq_zero j, witnessInit, witnessControl, witnessUYPrefix]
    refine ⟨?_, ?_⟩
    · simpa [witnessStateFromPrefix, witnessUYPrefix] using hst
    · rw [multiNarOutput_eq, hst]
      ext j
      have hab : |(1 / 8 : ℝ) * 0 + (3 / 4 : ℝ) * (4 / 3 : ℝ)| ≤ 10 := by norm_num
      have hp := witnessPlant_apply_of_abs_le hab
      rw [Fin.eq_zero j]
      linarith [hp, show (witnessUYPrefix 0 0 ω).2 = 1 from rfl]
  | succ n ih =>
    have hst : multiNarState witnessPlant witnessInit witnessControl (n + 1) ω =
        (fun _ _ ↦ (witnessUYPrefix n n ω).2,
          fun _ _ ↦ (witnessUYPrefix (n + 1) (n + 1) ω).1) := by
      rw [multiNarState_def]
      ext j r
      · rw [Fin.eq_zero j]
        simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Fin.val_zero,
          CharP.cast_eq_zero, add_zero, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
        exact congr_fun ih.2 r
      · have hnn : ¬ ((n : ℤ) + 1 < 0) := by omega
        have hto : ((n : ℤ) + 1).toNat = n + 1 := by omega
        simp [Fin.eq_zero j, witnessControl, hnn, hto]
    refine ⟨?_, ?_⟩
    · simpa [witnessStateFromPrefix] using hst
    · rw [multiNarOutput_eq, hst]
      ext j
      rw [Fin.eq_zero j]
      simp [witnessUYPrefix, witnessPlant]

private lemma witnessStateFromPrefix_eq_multiNarState {n m : ℕ} (hm : m ≤ n) (ω : ℕ → ℝ) :
    witnessStateFromPrefix (witnessUYPrefix n) m ω =
      multiNarState witnessPlant witnessInit witnessControl m ω := by
  rw [(witness_multiNar_eq m ω).1]
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp [witnessStateFromPrefix, witnessUYPrefix_stable le_rfl hm ω]
  · have hm0 : m ≠ 0 := Nat.ne_of_gt hpos
    have hm1 : m - 1 ≤ n := (Nat.sub_le m 1).trans hm
    simp only [witnessStateFromPrefix, hm0, ↓reduceIte]
    rw [witnessUYPrefix_stable le_rfl hm1 ω, witnessUYPrefix_stable le_rfl hm ω]

private lemma witnessControl_succ_eq (n : ℕ) (ω : ℕ → ℝ) :
    witnessControl (n + 1 : ℤ) ω 0 =
      (2 / 3 : ℝ) * multiLipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i ↦ multiNarState witnessPlant witnessInit witnessControl i ω)
        (fun i r ↦ multiNarOutput witnessPlant witnessInit witnessControl i ω r + ω (i + 1))
        1 (multiNarState witnessPlant witnessInit witnessControl (n + 1) ω) 0 +
      (1 / 6 : ℝ) * multiNarOutput witnessPlant witnessInit witnessControl n ω 0 := by
  have hnn : ¬ ((n : ℤ) + 1 < 0) := by omega
  have hto : ((n : ℤ) + 1).toNat = n + 1 := by omega
  let T := witnessControlMap n (fun m ↦ witnessStateFromPrefix (witnessUYPrefix n) m ω)
    (fun m ↦ (witnessUYPrefix n m ω).2 + ω (m + 1)) (witnessUYPrefix n n ω).2
  have hcontr := contractingWith_witnessControlMap n
    (fun m ↦ witnessStateFromPrefix (witnessUYPrefix n) m ω)
    (fun m ↦ (witnessUYPrefix n m ω).2 + ω (m + 1)) (witnessUYPrefix n n ω).2
  let u_star := ContractingWith.fixedPoint T hcontr
  have hu_ctrl : witnessControl (n + 1 : ℤ) ω 0 = u_star := by
    simp [witnessControl, hnn, hto, witnessUYPrefix, u_star, T]
  have hfp : u_star = T u_star := (ContractingWith.fixedPoint_isFixedPt hcontr).symm
  rw [hu_ctrl, hfp]
  simp only [T, witnessControlMap, multiLipschitzInterp_apply,
    (witness_multiNar_eq n ω).2]
  congr 2
  have hq : (fun (_ : Fin 1) (_ : Fin 1) ↦ (witnessUYPrefix n n ω).2,
      fun (_ : Fin 1) (_ : Fin 1) ↦ u_star) =
      multiNarState witnessPlant witnessInit witnessControl (n + 1) ω := by
    rw [(witness_multiNar_eq (n + 1) ω).1]
    simp [witnessStateFromPrefix, witnessUYPrefix, u_star, T]
  rw [hq]
  simp only [lipschitzInterp_def, lipschitzCeiling_def, lipschitzFloor_def]
  congr 2
  · refine Finset.inf'_congr (rangeSucc_nonempty n) rfl fun i hi ↦ ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [witnessStateFromPrefix_eq_multiNarState hi_le ω,
      witnessUYPrefix_stable le_rfl hi_le ω, (witness_multiNar_eq i ω).2]
  · refine Finset.sup'_congr (rangeSucc_nonempty n) rfl fun i hi ↦ ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [witnessStateFromPrefix_eq_multiNarState hi_le ω,
      witnessUYPrefix_stable le_rfl hi_le ω, (witness_multiNar_eq i ω).2]

private lemma witness_step_of_le_two {m : ℕ} {ω : ℕ → ℝ}
    (hy : ∀ i ≤ m, |multiNarOutput witnessPlant witnessInit witnessControl i ω 0| ≤ 2)
    (hω : ∀ i ≤ m, |ω (i + 1)| ≤ 1) :
    |witnessControl (m + 1 : ℤ) ω 0| ≤ 7 / 3 ∧
    |multiNarOutput witnessPlant witnessInit witnessControl (m + 1) ω 0| ≤ 2 ∧
    (0 - multiNarOutput witnessPlant witnessInit witnessControl (m + 1) ω 0 =
      (1 / 2 : ℝ) * (0 - multiNarOutput witnessPlant witnessInit witnessControl m ω 0) +
        (witnessPlant (multiNarState witnessPlant witnessInit witnessControl (m + 1) ω) 0 -
          multiLipschitzInterp (Finset.range (m + 1)) (rangeSucc_nonempty m)
            (fun i ↦ multiNarState witnessPlant witnessInit witnessControl i ω)
            (fun i r ↦ multiNarOutput witnessPlant witnessInit witnessControl i ω r + ω (i + 1))
            1 (multiNarState witnessPlant witnessInit witnessControl (m + 1) ω) 0)) := by
  have hobs : ∀ i ∈ Finset.range (m + 1),
      |multiNarOutput witnessPlant witnessInit witnessControl i ω 0 + ω (i + 1)| ≤ 3 := by
    intro i hi
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact (abs_add_le _ _).trans (by linarith [hy i hi_le, hω i hi_le])
  let fhat := multiLipschitzInterp (Finset.range (m + 1)) (rangeSucc_nonempty m)
    (fun i ↦ multiNarState witnessPlant witnessInit witnessControl i ω)
    (fun i r ↦ multiNarOutput witnessPlant witnessInit witnessControl i ω r + ω (i + 1))
    1 (multiNarState witnessPlant witnessInit witnessControl (m + 1) ω) 0
  have hfhat : |fhat| ≤ 3 :=
    abs_multiLipschitzInterp_apply_le (Finset.range (m + 1)) (rangeSucc_nonempty m) _ hobs 1 _
  have hym : |multiNarOutput witnessPlant witnessInit witnessControl m ω 0| ≤ 2 := hy m le_rfl
  have hu_eq := witnessControl_succ_eq m ω
  have hu_le : |witnessControl (m + 1 : ℤ) ω 0| ≤ 7 / 3 := by
    have h1 := abs_add_le ((2 / 3 : ℝ) * fhat)
      ((1 / 6 : ℝ) * multiNarOutput witnessPlant witnessInit witnessControl m ω 0)
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / 3),
      abs_of_pos (by positivity : (0 : ℝ) < 1 / 6)] at h1
    rw [hu_eq]; linarith
  have hlin_le : |(1 / 8 : ℝ) * multiNarOutput witnessPlant witnessInit witnessControl m ω 0 +
      (3 / 4 : ℝ) * witnessControl (m + 1 : ℤ) ω 0| ≤ 2 := by
    have h1 := abs_add_le
      ((1 / 8 : ℝ) * multiNarOutput witnessPlant witnessInit witnessControl m ω 0)
      ((3 / 4 : ℝ) * witnessControl (m + 1 : ℤ) ω 0)
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 8),
      abs_of_pos (by positivity : (0 : ℝ) < 3 / 4)] at h1
    linarith
  have hst_eq : multiNarState witnessPlant witnessInit witnessControl (m + 1) ω =
      (fun _ _ ↦ multiNarOutput witnessPlant witnessInit witnessControl m ω 0,
        fun _ _ ↦ witnessControl (m + 1 : ℤ) ω 0) := by
    rw [(witness_multiNar_eq (m + 1) ω).1, (witness_multiNar_eq m ω).2]
    have hnn : ¬ ((m : ℤ) + 1 < 0) := by omega
    have hto : ((m : ℤ) + 1).toNat = m + 1 := by omega
    simp [witnessStateFromPrefix, witnessControl, hnn, hto]
  have hy_succ : multiNarOutput witnessPlant witnessInit witnessControl (m + 1) ω 0 =
      (1 / 8 : ℝ) * multiNarOutput witnessPlant witnessInit witnessControl m ω 0 +
        (3 / 4 : ℝ) * witnessControl (m + 1 : ℤ) ω 0 := by
    rw [multiNarOutput_eq, hst_eq, witnessPlant_apply_of_abs_le (hlin_le.trans (by norm_num))]
  refine ⟨hu_le, hy_succ ▸ hlin_le, ?_⟩
  rw [← multiNarOutput_eq witnessPlant witnessInit witnessControl (m + 1) ω]
  change 0 - multiNarOutput witnessPlant witnessInit witnessControl (m + 1) ω 0 =
    (1 / 2 : ℝ) * (0 - multiNarOutput witnessPlant witnessInit witnessControl m ω 0) +
      (multiNarOutput witnessPlant witnessInit witnessControl (m + 1) ω 0 - fhat)
  rw [hy_succ, hu_eq]
  ring

private lemma witness_pathwise_bounds_and_rec {n : ℕ} {ω : ℕ → ℝ}
    (hω : ∀ m ≤ n, |ω (m + 1)| ≤ 1) :
    |witnessControl (n + 1 : ℤ) ω 0| ≤ 3 ∧
    (0 - multiNarOutput witnessPlant witnessInit witnessControl (n + 1) ω 0 =
      (1 / 2 : ℝ) * (0 - multiNarOutput witnessPlant witnessInit witnessControl n ω 0) +
        (witnessPlant (multiNarState witnessPlant witnessInit witnessControl (n + 1) ω) 0 -
          multiLipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n)
            (fun i ↦ multiNarState witnessPlant witnessInit witnessControl i ω)
            (fun i r ↦ multiNarOutput witnessPlant witnessInit witnessControl i ω r + ω (i + 1))
            1 (multiNarState witnessPlant witnessInit witnessControl (n + 1) ω) 0)) := by
  have hy_all : ∀ k ≤ n, |multiNarOutput witnessPlant witnessInit witnessControl k ω 0| ≤ 2 := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | m
      · rw [(witness_multiNar_eq 0 ω).2]
        norm_num [witnessUYPrefix]
      · exact (witness_step_of_le_two
          (fun i hi ↦ ih i (Nat.lt_succ_of_le hi) ((hi.trans (Nat.le_succ m)).trans hk))
          (fun i hi ↦ hω i (hi.trans (Nat.le_of_succ_le hk)))).2.1
  rcases witness_step_of_le_two hy_all hω with ⟨hu_le, _, hrec⟩
  exact ⟨hu_le.trans (by norm_num), hrec⟩

private lemma measurable_fin1_mat {Ω : Type*} {m : MeasurableSpace Ω} {g : Ω → ℝ}
    (hg : Measurable[m] g) : Measurable[m] (fun ω (_ : Fin 1) (_ : Fin 1) ↦ g ω) :=
  (@measurable_pi_iff Ω (Fin 1) _ m _).mpr fun _ ↦
    (@measurable_pi_iff Ω (Fin 1) _ m _).mpr fun _ ↦ hg

private lemma measurable_witnessUYPrefix
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)))
    (hcoord : ∀ m k, m ≤ k → Measurable[ℱ k] (fun ω : ℕ → ℝ ↦ ω m)) (k : ℕ) :
    Measurable[ℱ k] (fun ω ↦ witnessUYPrefix k k ω) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | n
    · exact measurable_const
    · have hprev : ∀ m ≤ n, Measurable[ℱ (n + 1)] (fun ω ↦ witnessUYPrefix n m ω) := by
        intro m hm
        have heq : (fun ω ↦ witnessUYPrefix n m ω) = fun ω ↦ witnessUYPrefix m m ω :=
          funext fun ω ↦ witnessUYPrefix_stable le_rfl hm ω
        rw [heq]
        exact (ih m (Nat.lt_succ_of_le hm)).mono (ℱ.mono (Nat.le_succ_of_le hm)) le_rfl
      have hst_meas : ∀ m ≤ n,
          Measurable[ℱ (n + 1)] (fun ω ↦ witnessStateFromPrefix (witnessUYPrefix n) m ω) := by
        intro m hm
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp only [witnessStateFromPrefix, ↓reduceIte]
          exact Measurable.prodMk measurable_const
            (measurable_fin1_mat (measurable_fst.comp (hprev 0 (Nat.zero_le n))))
        · have hm0 : m ≠ 0 := Nat.ne_of_gt hpos
          simp only [witnessStateFromPrefix, hm0, ↓reduceIte]
          exact Measurable.prodMk
            (measurable_fin1_mat (measurable_snd.comp (hprev (m - 1) ((Nat.sub_le m 1).trans hm))))
            (measurable_fin1_mat (measurable_fst.comp (hprev m hm)))
      have hyn_m : Measurable[ℱ (n + 1)] (fun ω ↦ (witnessUYPrefix n n ω).2) :=
        measurable_snd.comp (hprev n le_rfl)
      have hstep_meas : ∀ {g : (ℕ → ℝ) → ℝ}, Measurable[ℱ (n + 1)] g →
          Measurable[ℱ (n + 1)] (fun ω ↦
            witnessControlMap n (fun m ↦ witnessStateFromPrefix (witnessUYPrefix n) m ω)
              (fun m ↦ (witnessUYPrefix n m ω).2 + ω (m + 1))
              (witnessUYPrefix n n ω).2 (g ω)) := by
        intro g hg
        have hinterp_m := measurable_lipschitzInterp_eval (Finset.range (n + 1))
          (rangeSucc_nonempty n)
          (fun m hm ↦ hst_meas m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
          (fun m hm ↦ by
            have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            exact (measurable_snd.comp (hprev m hm_le)).add
              (hcoord (m + 1) (n + 1) (Nat.succ_le_succ hm_le)))
          1 (Measurable.prodMk (measurable_fin1_mat hyn_m) (measurable_fin1_mat hg))
        exact (hinterp_m.const_mul (2 / 3 : ℝ)).add (hyn_m.const_mul (1 / 6 : ℝ))
      let T_ω : (ℕ → ℝ) → ℝ → ℝ := fun ω ↦
        witnessControlMap n (fun m ↦ witnessStateFromPrefix (witnessUYPrefix n) m ω)
          (fun m ↦ (witnessUYPrefix n m ω).2 + ω (m + 1)) (witnessUYPrefix n n ω).2
      have hiter_meas : ∀ iter : ℕ, Measurable[ℱ (n + 1)] (fun ω ↦ (T_ω ω)^[iter] 0) := by
        intro iter
        induction iter with
        | zero => exact measurable_const
        | succ iter ih_it =>
          have heq : (fun ω ↦ (T_ω ω)^[iter + 1] 0) = fun ω ↦ T_ω ω ((T_ω ω)^[iter] 0) :=
            funext fun ω ↦ Function.iterate_succ_apply' (T_ω ω) iter 0
          rw [heq]; exact hstep_meas ih_it
      let u_next : (ℕ → ℝ) → ℝ := fun ω ↦
        ContractingWith.fixedPoint (T_ω ω) (contractingWith_witnessControlMap n _ _ _)
      have hu_meas : Measurable[ℱ (n + 1)] u_next := by
        refine @measurable_of_tendsto_metrizable (ℕ → ℝ) ℝ (ℱ (n + 1)) _ _ _ _
          (fun iter ω ↦ (T_ω ω)^[iter] 0) u_next hiter_meas (tendsto_pi_nhds.mpr fun _ ↦ ?_)
        exact ContractingWith.tendsto_iterate_fixedPoint
          (contractingWith_witnessControlMap n _ _ _) 0
      have hf_cont : Continuous witnessPlant :=
        (PiLp.continuous_ofLp 1 (fun _ : Fin 1 ↦ ℝ)).comp lipschitzWith_witnessPlant.continuous
      have hy_next_meas : Measurable[ℱ (n + 1)] (fun ω ↦
          witnessPlant (fun _ _ ↦ (witnessUYPrefix n n ω).2, fun _ _ ↦ u_next ω) 0) :=
        ((measurable_pi_apply 0).comp hf_cont.measurable).comp
          (Measurable.prodMk (measurable_fin1_mat hyn_m) (measurable_fin1_mat hu_meas))
      have heq_uy : (fun ω ↦ witnessUYPrefix (n + 1) (n + 1) ω) =
          fun ω ↦ (u_next ω,
            witnessPlant (fun _ _ ↦ (witnessUYPrefix n n ω).2, fun _ _ ↦ u_next ω) 0) := by
        ext ω <;> simp [witnessUYPrefix, u_next, T_ω]
      rw [heq_uy]
      exact Measurable.prodMk hu_meas hy_next_meas

/-- Joint closed-loop stochastic non-vacuity check instantiating `lem_mult_online`,
`lem_mult_online_piLp` (`q = 2`), `thm_online_theorem`, and `cor_online_theorem` simultaneously on
a non-degenerate causal feedback system ($d_y = 1, d_u = 0, l = 1, s = 1$) driven by i.i.d. uniform
noise on $[-1, 1]$ with nonzero initial tracking error. -/
theorem onlineControl_nonvacuity :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
      (𝒰 : Set (Fin 1 → ℝ)) (u : ℤ → Ω → Fin 1 → ℝ) (y_init : ℤ → Ω → Fin 1 → ℝ)
      (ξ : ℕ → Ω → Fin 1 → ℝ) (e : ℕ → Ω → Fin 1 → ℝ)
      (f : ((Fin 1 → Fin 1 → ℝ) × (Fin (0 + 1) → Fin 1 → ℝ)) → Fin 1 → ℝ)
      (φ : (Fin 1 → ℝ) → (Fin 1 → ℝ)) (M : Matrix (Fin 1) (Fin 1) ℝ),
      IsProbabilityMeasure P ∧
      Bornology.IsBounded 𝒰 ∧
      (∀ i : ℤ, Measurable[ℱ i.toNat] (u i)) ∧
      (∀ i : ℤ, ∀ᵐ ω ∂P, u i ω ∈ 𝒰) ∧
      (∀ i : ℤ, Measurable[ℱ 0] (y_init i)) ∧
      (∀ k, Measurable[ℱ k] (ξ k)) ∧
      (∀ k, Measurable[ℱ (k + 1)] (e k)) ∧
      (∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P) ∧
      IsMultiNoise e P (fun _ ↦ 1) ∧
      LipschitzWith 1 (WithLp.toLp 1 ∘ f) ∧
      (∀ z, ∑ r : Fin 1, |f z r| ≤ 10) ∧
      (∀ v w : Fin 1 → ℝ, ∑ j : Fin 1, |φ v j - φ w j| ≤ (1 / 2 : ℝ) * ∑ j : Fin 1, |v j - w j|) ∧
      φ 0 = 0 ∧
      matrixSpectralRadius M < 1 ∧
      (∫ ω, (∑ j : Fin 1, |(ξ 0 ω - multiNarOutput f y_init u 0 ω) j|) ∂P) = 1 ∧
      (∀ n, ∀ᵐ ω ∂P,
        ξ (n + 1) ω - multiNarOutput f y_init u (n + 1) ω =
          φ (ξ n ω - multiNarOutput f y_init u n ω) +
            (f (multiNarState f y_init u (n + 1) ω) -
              multiLipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n)
                (fun i ↦ multiNarState f y_init u i ω)
                (fun i r ↦ multiNarOutput f y_init u i ω r + e i ω r)
                1 (multiNarState f y_init u (n + 1) ω))) ∧
      (∀ n, ∀ᵐ ω ∂P,
        ξ (n + 1) ω - multiNarOutput f y_init u (n + 1) ω =
          M *ᵥ (ξ n ω - multiNarOutput f y_init u n ω) +
            (f (multiNarState f y_init u (n + 1) ω) -
              multiLipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n)
                (fun i ↦ multiNarState f y_init u i ω)
                (fun i r ↦ multiNarOutput f y_init u i ω r + e i ω r)
                1 (multiNarState f y_init u (n + 1) ω))) ∧
      Tendsto (fun n ↦ ∫ ω,
        (∑ j : Fin 1, |f (multiNarState f y_init u (n + 1) ω) j -
          multiLipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n)
            (fun i ↦ multiNarState f y_init u i ω)
            (fun i r ↦ multiNarOutput f y_init u i ω r + e i ω r)
            1 (multiNarState f y_init u (n + 1) ω) j|) ∂P) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ ω,
        ‖WithLp.toLp 2 (f (multiNarState f y_init u (n + 1) ω) -
          multiLipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n)
            (fun i ↦ multiNarState f y_init u i ω)
            (fun i r ↦ multiNarOutput f y_init u i ω r + e i ω r)
            1 (multiNarState f y_init u (n + 1) ω))‖ ∂P) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ ω,
        (∑ j : Fin 1, |(ξ n ω - multiNarOutput f y_init u n ω) j - (0 : Fin 1 → ℝ) j|) ∂P)
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ ω,
        (∑ j : Fin 1, |(ξ n ω - multiNarOutput f y_init u n ω) j|) ∂P) atTop (𝓝 0) := by
  have : IsProbabilityMeasure unitIntervalUniformMeasure :=
    isProbabilityMeasure_unitIntervalUniformMeasure
  let μ_coord : ℕ → Measure ℝ := fun _ ↦ unitIntervalUniformMeasure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi μ_coord
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun m ω ↦ ω m
  have hZ_indep : iIndepFun Z P := TauCeti.Probability.iIndepFun_eval_infinitePi μ_coord
  have hZ_meas : ∀ m, Measurable (Z m) := fun m ↦ measurable_pi_apply m
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
    { seq := fun k ↦ TauCeti.Probability.blockSigma Z {m : ℕ | m ≤ k}
      mono' := fun {_ _} hjk ↦ TauCeti.Probability.blockSigma_mono fun _ hm ↦ hm.trans hjk
      le' := fun k ↦ TauCeti.Probability.blockSigma_le _ fun m _ ↦ hZ_meas m }
  have hcoord_filt : ∀ m k, m ≤ k → Measurable[ℱ k] (fun ω : ℕ → ℝ ↦ ω m) :=
    fun m k hmk ↦ TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (S := {r | r ≤ k}) hmk
  let 𝒰 : Set (Fin 1 → ℝ) := {v | |v 0| ≤ 3}
  have h𝒰 : Bornology.IsBounded 𝒰 := by
    rw [Metric.isBounded_iff]
    refine ⟨6, fun v hv w hw ↦ ?_⟩
    rw [dist_pi_le_iff (by positivity)]
    intro j
    rw [Fin.eq_zero j, Real.dist_eq]
    have hv' : |v 0| ≤ 3 := hv
    have hw' : |w 0| ≤ 3 := hw
    exact (abs_sub _ _).trans (by linarith)
  have hu_meas : ∀ i : ℤ, Measurable[ℱ i.toNat] (witnessControl i) := by
    intro i
    change Measurable[ℱ i.toNat] (fun ω ↦ witnessControl i ω)
    by_cases hi : i < 0
    · simp only [witnessControl, hi, ↓reduceIte]
      exact measurable_const
    · simp only [witnessControl, hi, ↓reduceIte]
      exact (@measurable_pi_iff (ℕ → ℝ) (Fin 1) _ (ℱ i.toNat) _).mpr fun _ ↦
        measurable_fst.comp (measurable_witnessUYPrefix ℱ hcoord_filt i.toNat)
  let e₀ : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω (k + 1)
  have he₀_indep : iIndepFun e₀ P := hZ_indep.precomp Nat.succ_injective
  have he₀_map : ∀ k, Measure.map (e₀ k) P = unitIntervalUniformMeasure :=
    fun k ↦ Measure.infinitePi_map_eval μ_coord (k + 1)
  have hnoise₀ : IsGeneralNoise e₀ P 1 :=
    (isBoundaryNoise_of_uniform (by positivity) he₀_indep
      (fun k ↦ hZ_meas (k + 1)) he₀_map).isGeneralNoise
  let e : ℕ → (ℕ → ℝ) → Fin 1 → ℝ := fun k ω _ ↦ ω (k + 1)
  have hnoise : IsMultiNoise e P (fun _ ↦ 1) :=
    isMultiNoise_fin_one_of_isGeneralNoise hnoise₀
  have he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k) := fun k ↦
    (@measurable_pi_iff (ℕ → ℝ) (Fin 1) _ (ℱ (k + 1)) _).mpr fun _ ↦
      hcoord_filt (k + 1) (k + 1) le_rfl
  have he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P := by
    intro k
    have hdisj : Disjoint {m : ℕ | m ≤ k} ({k + 1} : Set ℕ) := by
      rw [Set.disjoint_singleton_right]
      change ¬ (k + 1 ≤ k)
      omega
    have hblk := TauCeti.Probability.indep_blockSigma_of_disjoint hZ_indep hZ_meas hdisj
    refine indep_of_indep_of_le_right hblk ?_
    have he_blk : Measurable[TauCeti.Probability.blockSigma Z ({k + 1} : Set ℕ)] (e k) :=
      (@measurable_pi_iff (ℕ → ℝ) (Fin 1) _
        (TauCeti.Probability.blockSigma Z ({k + 1} : Set ℕ)) _).mpr fun _ ↦
        TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (Set.mem_singleton (k + 1))
    exact he_blk.comap_le
  have he₀_bdd : ∀ k, ∀ᵐ ω ∂P, |ω (k + 1)| ≤ 1 := by
    intro k
    filter_upwards [((isGeneralNoise_iff e₀ P 1).mp hnoise₀).2.2.2.1 k] with ω hω
    exact abs_le.mpr hω
  have hu_ae : ∀ i : ℤ, ∀ᵐ ω ∂P, witnessControl i ω ∈ 𝒰 := by
    intro i
    by_cases hi : i < 0
    · exact Filter.Eventually.of_forall fun ω ↦ by simp [𝒰, witnessControl, hi]
    · rcases eq_or_lt_of_le (not_lt.mp hi) with rfl | hpos
      · exact Filter.Eventually.of_forall fun ω ↦ by norm_num [𝒰, witnessControl, witnessUYPrefix]
      · obtain ⟨n, hn⟩ : ∃ n : ℕ, i = (n : ℤ) + 1 := ⟨(i - 1).toNat, by omega⟩
        rw [hn]
        have hall : ∀ᵐ ω ∂P, ∀ m ∈ Finset.range (n + 1), |ω (m + 1)| ≤ 1 :=
          eventually_mem_finset_all (Finset.range (n + 1)) fun m _ ↦ he₀_bdd m
        filter_upwards [hall] with ω hω
        exact (witness_pathwise_bounds_and_rec
          (fun m hm ↦ hω m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))).1
  let ξ : ℕ → (ℕ → ℝ) → Fin 1 → ℝ := fun _ _ _ ↦ 0
  have hy_meas : ∀ i : ℤ, Measurable[ℱ 0] (witnessInit i) :=
    fun _ ↦ measurable_const
  have hy_bdd : ∀ i : ℤ, ∀ᵐ ω ∂P, ∑ r : Fin 1, |witnessInit i ω r| ≤ (0 : ℝ) :=
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp [witnessInit]
  have hξ_meas : ∀ k, Measurable[ℱ k] (ξ k) :=
    fun _ ↦ measurable_const
  have hξ_bdd : ∀ k, ∀ᵐ ω ∂P, ∑ r : Fin 1, |ξ k ω r| ≤ (0 : ℝ) :=
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp [ξ]
  let φ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun v _ ↦ (1 / 2 : ℝ) * v 0
  let M : Matrix (Fin 1) (Fin 1) ℝ := !![(1 / 2 : ℝ)]
  have hφ_eq_M : ∀ v : Fin 1 → ℝ, M *ᵥ v = φ v := by
    intro v
    ext j
    rw [Fin.eq_zero j]
    simp [M, φ, Matrix.mulVec, dotProduct]
  have hφ_lip : ∀ v w : Fin 1 → ℝ,
      ∑ j : Fin 1, |φ v j - φ w j| ≤ (1 / 2 : ℝ) * ∑ j : Fin 1, |v j - w j| := by
    intro v w
    simp only [φ, Fin.sum_univ_one]
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
  have hφ_fix : φ 0 = 0 := by ext; simp [φ]
  have hM_spec : matrixSpectralRadius M < 1 := by
    rw [← isEventuallyContracting_sup_iff_matrixSpectralRadius_lt_one, isEventuallyContracting_iff]
    refine ⟨continuous_mulVec_real M, 1, le_rfl, 1 / 2, ⟨by positivity, by norm_num⟩, ?_⟩
    intro v w
    simp only [Function.iterate_one, hφ_eq_M]
    rw [dist_pi_le_iff (by positivity)]
    intro j
    rw [Fin.eq_zero j, Real.dist_eq]
    simp only [φ]
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left (dist_le_pi_dist v w 0) (by positivity)
  have hrec_φ : ∀ n, ∀ᵐ ω ∂P,
      ξ (n + 1) ω - multiNarOutput witnessPlant witnessInit witnessControl (n + 1) ω =
        φ (ξ n ω - multiNarOutput witnessPlant witnessInit witnessControl n ω) +
          (witnessPlant (multiNarState witnessPlant witnessInit witnessControl (n + 1) ω) -
            multiLipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n)
              (fun i ↦ multiNarState witnessPlant witnessInit witnessControl i ω)
              (fun i r ↦ multiNarOutput witnessPlant witnessInit witnessControl i ω r + e i ω r)
              1 (multiNarState witnessPlant witnessInit witnessControl (n + 1) ω)) := by
    intro n
    have hall : ∀ᵐ ω ∂P, ∀ m ∈ Finset.range (n + 1), |ω (m + 1)| ≤ 1 :=
      eventually_mem_finset_all (Finset.range (n + 1)) fun m _ ↦ he₀_bdd m
    filter_upwards [hall] with ω hω
    have hrec0 := (witness_pathwise_bounds_and_rec
      (fun m hm ↦ hω m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))).2
    ext j
    rw [Fin.eq_zero j]
    simpa [ξ, φ, e] using hrec0
  have hrec_M : ∀ n, ∀ᵐ ω ∂P,
      ξ (n + 1) ω - multiNarOutput witnessPlant witnessInit witnessControl (n + 1) ω =
        M *ᵥ (ξ n ω - multiNarOutput witnessPlant witnessInit witnessControl n ω) +
          (witnessPlant (multiNarState witnessPlant witnessInit witnessControl (n + 1) ω) -
            multiLipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n)
              (fun i ↦ multiNarState witnessPlant witnessInit witnessControl i ω)
              (fun i r ↦ multiNarOutput witnessPlant witnessInit witnessControl i ω r + e i ω r)
              1 (multiNarState witnessPlant witnessInit witnessControl (n + 1) ω)) := by
    intro n
    filter_upwards [hrec_φ n] with ω hω
    rwa [hφ_eq_M]
  have hinit_err : (∫ ω, (∑ j : Fin 1,
      |(ξ 0 ω - multiNarOutput witnessPlant witnessInit witnessControl 0 ω) j|) ∂P) = 1 := by
    have hpt : (fun ω ↦ ∑ j : Fin 1,
        |(ξ 0 ω - multiNarOutput witnessPlant witnessInit witnessControl 0 ω) j|) =
        fun _ ↦ (1 : ℝ) := by
      ext ω
      rw [(witness_multiNar_eq 0 ω).2]
      simp [ξ, witnessUYPrefix]
    rw [hpt, integral_const]
    simp
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  refine ⟨ℕ → ℝ, inferInstance, P, ℱ, 𝒰, witnessControl, witnessInit, ξ, e,
    witnessPlant, φ, M, inferInstance, h𝒰, hu_meas, hu_ae, hy_meas, hξ_meas, he_meas,
    he_indep, hnoise, lipschitzWith_witnessPlant, witnessPlant_sum_abs_le, hφ_lip, hφ_fix,
    hM_spec, hinit_err, hrec_φ, hrec_M, ?_, ?_, ?_, ?_⟩
  · exact lem_mult_online ℱ 1 0 1 1 h𝒰 hu_meas hu_ae hy_meas hy_bdd he_meas he_indep hnoise
      lipschitzWith_witnessPlant witnessPlant_sum_abs_le (by norm_num)
  · exact lem_mult_online_piLp ℱ 1 0 1 1 2 h𝒰 hu_meas hu_ae hy_meas hy_bdd he_meas he_indep
      hnoise lipschitzWith_witnessPlant witnessPlant_sum_abs_le (by norm_num)
  · exact thm_online_theorem ℱ 1 0 1 1 h𝒰 hu_meas hu_ae hy_meas hy_bdd hξ_meas hξ_bdd
      he_meas he_indep hnoise lipschitzWith_witnessPlant witnessPlant_sum_abs_le (by norm_num)
      (by positivity) (by norm_num) hφ_lip hφ_fix hrec_φ
  · exact cor_online_theorem ℱ 1 0 1 1 h𝒰 hu_meas hu_ae hy_meas hy_bdd hξ_meas hξ_bdd
      he_meas he_indep hnoise lipschitzWith_witnessPlant witnessPlant_sum_abs_le (by norm_num)
      hM_spec hrec_M

end Papers.arxiv_2310_07039
