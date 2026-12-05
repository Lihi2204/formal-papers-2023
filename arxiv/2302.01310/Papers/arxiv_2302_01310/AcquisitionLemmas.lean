module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack M. Buckingham, Sebastian Rojas
   Gonzalez, Juergen Branke, "Knowledge Gradient for Multi-Objective Bayesian Optimization with
   Decoupled Evaluations", arXiv:2302.01310 (v3), https://arxiv.org/abs/2302.01310, DOI:
   https://doi.org/10.1007/978-981-96-3538-2_9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01310.AcquisitionBounds

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Appendix A.2 Stage-`n` Analytical Lemmas for C-MOKG and Residual Uncertainty

Formalization of the stage-`n` Appendix A.2 analytical properties of the cost-weighted
multi-objective knowledge gradient and residual uncertainty from Buckingham, Rojas Gonzalez, and
Branke (arXiv:2302.01310v3), building on `AcquisitionBounds.lean`:

1. Stage-`n` measurability, `L¹` integrability, and almost-sure integrability of residual
   uncertainty (`Lemma`, `appendix.tex` lines 74–97).
2. Stage-`n` residual uncertainty upper bounds (`thm:app-hn-bigger-than-cmokg`, `appendix.tex`
   lines 164–183), non-negativity, and almost-sure boundedness of the acquisition suprema.
3. One-step residual uncertainty identities (`eq:app-anxn-1`, `eq:app-anxn-2`, `appendix.tex`
   lines 100–117) and the non-negative supermartingale property (`thm:app-Hn-supmart`,
   `appendix.tex` lines 186–217).
4. Stage-`n` Lipschitz-style bounds in `λ` (`thm:app-cmokg-and-h-lipschitz`, `appendix.tex`
   lines 220–276).
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory Optimization ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2302_01310

/-! ### 1. Local Measurability and Lipschitz Helpers -/

section LocalHelpers

private lemma integrable_of_lipschitz_zero {M : ℕ} {ρ : Measure (EuclideanSpace ℝ (Fin M))}
    [IsProbabilityMeasure ρ] (hρ : ∀ᵐ lam ∂ρ, lam ∈ Optimization.stdSimplex (Fin M))
    {g : EuclideanSpace ℝ (Fin M) → ℝ} {C : ℝ} (hC : 0 ≤ C) (h0 : g 0 = 0)
    (hlip : ∀ u v, |g u - g v| ≤ C * ‖u - v‖) : Integrable g ρ := by
  have hcont : Continuous g :=
    (LipschitzWith.of_dist_le' (K := C.toNNReal) fun u v ↦ by
      simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal C hC] using hlip u v).continuous
  refine (integrable_const C).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [hρ] with lam hlam_s
  have hbd := hlip lam 0
  rw [h0, sub_zero, sub_zero] at hbd
  rw [Real.norm_eq_abs]
  exact hbd.trans (mul_le_of_le_one_right hC (norm_le_one_of_mem_stdSimplex hlam_s))

private lemma continuous_maxScalarized_uncurry {X : Type*} {M : ℕ}
    [TopologicalSpace X] [CompactSpace X] [Nonempty X] :
    Continuous fun p : C(X, EuclideanSpace ℝ (Fin M)) × EuclideanSpace ℝ (Fin M) ↦
      maxScalarized p.1 p.2 := by
  refine Metric.continuous_iff.2 fun ⟨g, lam⟩ ε hε ↦ ?_
  let B : ℝ := ‖lam‖ + ‖g‖ + 1
  have hB : 0 < B := by positivity
  refine ⟨min 1 (ε / (2 * B)), lt_min one_pos (div_pos hε (by positivity)), fun ⟨h, lam'⟩ hh ↦ ?_⟩
  have hdg : ‖h - g‖ < min 1 (ε / (2 * B)) := by
    simpa [dist_eq_norm] using (le_max_left (dist h g) (dist lam' lam)).trans_lt hh
  have hdl : ‖lam' - lam‖ < min 1 (ε / (2 * B)) := by
    simpa [dist_eq_norm] using (le_max_right (dist h g) (dist lam' lam)).trans_lt hh
  have hnh : ‖h‖ ≤ B := by
    have := norm_sub_norm_le h g; have := hdg.trans_le (min_le_left _ _)
    dsimp [B]; linarith [norm_nonneg lam]
  have heq : B * (ε / (2 * B)) = ε / 2 := by field_simp [hB.ne']
  have h1 : ‖lam‖ * ‖h - g‖ < ε / 2 := by
    have := mul_lt_mul_of_pos_left (hdg.trans_le (min_le_right _ _)) hB
    nlinarith [norm_nonneg g, norm_nonneg (h - g)]
  have h2 : ‖lam' - lam‖ * ‖h‖ < ε / 2 := by
    have := mul_lt_mul_of_pos_right (hdl.trans_le (min_le_right _ _)) hB
    nlinarith [norm_nonneg (lam' - lam)]
  rw [Real.dist_eq, show maxScalarized h lam' - maxScalarized g lam =
    (maxScalarized h lam' - maxScalarized h lam) + (maxScalarized h lam - maxScalarized g lam)
    from by ring]
  linarith [abs_add_le (maxScalarized h lam' - maxScalarized h lam)
    (maxScalarized h lam - maxScalarized g lam),
    abs_maxScalarized_sub_lam_le h lam' lam, abs_maxScalarized_sub_path_le h g lam]

end LocalHelpers

/-! ### 2. Measurability Helpers for Stage-`n` Posteriors and Acquisitions -/

section StageNMeasurability

private lemma measurable_apply_fin_fun {α : Type*} {M : ℕ} [MeasurableSpace α]
    {F : α → Fin M → ℝ} {i : α → Fin M} (hF : ∀ a, Measurable fun u ↦ F u a) (hi : Measurable i) :
    Measurable fun u ↦ F u (i u) := by
  rw [show (fun u ↦ F u (i u)) = fun u ↦ ∑ a : Fin M, if i u = a then F u a else 0 from
    funext fun _ ↦ by simp]
  exact Finset.measurable_sum Finset.univ fun a _ ↦
    Measurable.ite (hi (MeasurableSet.singleton a)) (hF a) measurable_const

private lemma measurable_eval_cov_idx {X α : Type*} {M : ℕ}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace α]
    {K : α → C(X × X, Fin M → Fin M → ℝ)} {x₁ x₂ : α → X} {i j : α → Fin M}
    (hK : Measurable K) (hx₁ : Measurable x₁) (hx₂ : Measurable x₂)
    (hi : Measurable i) (hj : Measurable j) :
    Measurable fun u : α ↦ K u (x₁ u, x₂ u) (i u) (j u) :=
  measurable_apply_fin_fun (F := fun u a ↦ K u (x₁ u, x₂ u) a (j u))
    (fun a ↦ measurable_apply_fin_fun (F := fun u b ↦ K u (x₁ u, x₂ u) a b) (fun b ↦
      (show Continuous fun v : Fin M → Fin M → ℝ ↦ v a b from
        (continuous_apply b).comp (continuous_apply a)).measurable.comp
        (continuous_eval.measurable.comp (hK.prodMk (hx₁.prodMk hx₂)))) hj) hi

private lemma measurable_eval_mean_idx {X α : Type*} {M : ℕ}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace α]
    {μ : α → C(X, EuclideanSpace ℝ (Fin M))} {x : α → X} {i : α → Fin M}
    (hμ : Measurable μ) (hx : Measurable x) (hi : Measurable i) :
    Measurable fun u : α ↦ (μ u (x u)).ofLp (i u) :=
  measurable_apply_fin_fun (F := fun u a ↦ (μ u (x u)).ofLp a)
    (fun a ↦ (((continuous_apply a).comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin M ↦ ℝ))).measurable).comp
      (continuous_eval.measurable.comp (hμ.prodMk hx))) hi

private lemma gaussianReal_eq_map_std {m : ℝ} {v : ℝ≥0} :
    gaussianReal m v = (gaussianReal 0 1).map (fun z : ℝ ↦ Real.sqrt (v : ℝ) * z + m) := by
  have h1 : (gaussianReal 0 1).map (fun z : ℝ ↦ Real.sqrt (v : ℝ) * z) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1; ext; exact Real.sq_sqrt (NNReal.coe_nonneg v)
  rw [show (fun z : ℝ ↦ Real.sqrt (v : ℝ) * z + m) =
      (fun u : ℝ ↦ u + m) ∘ (fun z : ℝ ↦ Real.sqrt (v : ℝ) * z) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), h1, gaussianReal_map_add_const, zero_add]

private lemma bddAbove_of_mul_le {X : Type*} {M : ℕ} {c : Fin M → ℝ} (hc : ∀ m, 0 < c m)
    {g : X → Fin M → ℝ} {H : ℝ} (hH : 0 ≤ H) (hle : ∀ x m, c m * g x m ≤ H) :
    BddAbove (Set.range fun p : X × Fin M ↦ g p.1 p.2) := by
  by_cases hM : (Finset.univ : Finset (Fin M)).Nonempty
  · let C : ℝ := Finset.univ.sup' hM fun m : Fin M ↦ (c m)⁻¹
    refine ⟨C * H, ?_⟩
    rintro _ ⟨⟨x, m⟩, rfl⟩
    calc g x m = (c m)⁻¹ * (c m * g x m) := by rw [inv_mul_cancel_left₀ (hc m).ne']
      _ ≤ (c m)⁻¹ * H := mul_le_mul_of_nonneg_left (hle x m) (inv_nonneg.2 (hc m).le)
      _ ≤ C * H := mul_le_mul_of_nonneg_right
          (Finset.le_sup' (fun m' : Fin M ↦ (c m')⁻¹) (Finset.mem_univ m)) hH
  · exact ⟨0, fun _ ⟨⟨_, m⟩, _⟩ ↦ (hM ⟨m, Finset.mem_univ m⟩).elim⟩

private lemma supermartingale_le_of_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ ‹_›) (Y : ℕ → Ω → ℝ)
    (hsm : ∀ n, StronglyMeasurable[ℱ n] (Y n)) (hint : ∀ n, Integrable (Y n) P)
    (hsucc : ∀ n, P[Y (n + 1) | ℱ n] ≤ᵐ[P] Y n) {m n : ℕ} (hmn : m ≤ n) :
    P[Y n | ℱ m] ≤ᵐ[P] Y m := by
  induction hmn with
  | refl => rw [condExp_of_stronglyMeasurable (ℱ.le m) (hsm m) (hint m)]
  | @step k hmk ih =>
      exact ((condExp_condExp_of_le (μ := P) (f := Y (k + 1)) (ℱ.mono hmk) (ℱ.le k)).symm.le.trans
        (condExp_mono (m := ℱ m) integrable_condExp (hint k) (hsucc k))).trans ih

section PostContMeas

variable {X : Type*} {M : ℕ} {μ₀ : X → EuclideanSpace ℝ (Fin M)}
  {K₀ : X → X → Matrix (Fin M) (Fin M) ℝ}

private lemma postCovCont_succ_apply [TopologicalSpace X]
    (hK₀ : Continuous fun p : X × X ↦ K₀ p.1 p.2) (σ : Fin M → ℝ)
    (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M)
    (n : ℕ) (h : Hist M n) (y : ℝ) (q : X × X) (i j : Fin M) :
    postCovCont hK₀ σ xRule mRule (n + 1) (h, y) q i j =
      postCov K₀ σ xRule mRule n h q.1 q.2 i j -
        (postCov K₀ σ xRule mRule n h q.1 (xRule n h) i (mRule n h) *
          postCov K₀ σ xRule mRule n h (xRule n h) q.2 (mRule n h) j) /
        (postCov K₀ σ xRule mRule n h (xRule n h) (xRule n h) (mRule n h) (mRule n h) +
          (σ (mRule n h)) ^ 2) := by
  rw [postCovCont_apply hK₀ σ xRule mRule (n + 1) (h, y) q i j, postCov_succ, gpStepCov_apply]

private lemma postMeanCont_succ_apply [TopologicalSpace X] (hμ₀ : Continuous μ₀)
    (hK₀ : Continuous fun p : X × X ↦ K₀ p.1 p.2) (σ : Fin M → ℝ)
    (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M)
    (n : ℕ) (h : Hist M n) (y : ℝ) (x : X) :
    postMeanCont hμ₀ hK₀ σ xRule mRule (n + 1) (h, y) x =
      gpStepMean (postMean μ₀ K₀ σ xRule mRule n h) (postCov K₀ σ xRule mRule n h)
        (xRule n h) (mRule n h) ((σ (mRule n h)) ^ 2) y x := by
  rw [postMeanCont_apply hμ₀ hK₀ σ xRule mRule (n + 1) (h, y) x, postMean_succ]

variable [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma measurable_postCovCont (hK₀ : Continuous fun p : X × X ↦ K₀ p.1 p.2)
    (σ : Fin M → ℝ) {xRule : ∀ n, Hist M n → X} {mRule : ∀ n, Hist M n → Fin M}
    (hx : ∀ n, Measurable (xRule n)) (hm : ∀ n, Measurable (mRule n)) :
    ∀ n : ℕ, Measurable (postCovCont hK₀ σ xRule mRule n)
  | 0 => (measurable_continuousMap_iff _).2 fun _ ↦
      Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ by
        simp_rw [postCovCont_apply, postCov_zero]; exact measurable_const
  | n + 1 => by
      let Kf : Hist M n × ℝ → C(X × X, Fin M → Fin M → ℝ) :=
        fun p ↦ postCovCont hK₀ σ xRule mRule n p.1
      let xf : Hist M n × ℝ → X := fun p ↦ xRule n p.1
      let mf : Hist M n × ℝ → Fin M := fun p ↦ mRule n p.1
      have hKf : Measurable Kf := (measurable_postCovCont hK₀ σ hx hm n).comp measurable_fst
      have hxf : Measurable xf := (hx n).comp measurable_fst
      have hmf : Measurable mf := (hm n).comp measurable_fst
      refine (measurable_continuousMap_iff _).2 fun q ↦
        Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
      change Measurable fun p : Hist M n × ℝ ↦ postCovCont hK₀ σ xRule mRule (n + 1) p q i j
      rw [show (fun p : Hist M n × ℝ ↦ postCovCont hK₀ σ xRule mRule (n + 1) p q i j) =
          fun p ↦ Kf p (q.1, q.2) i j -
            (Kf p (q.1, xf p) i (mf p) * Kf p (xf p, q.2) (mf p) j) /
            (Kf p (xf p, xf p) (mf p) (mf p) + (σ (mf p)) ^ 2) from
        funext fun ⟨h, y⟩ ↦ by
          rw [postCovCont_succ_apply]; simp only [Kf, xf, mf, postCovCont_apply]]
      exact (measurable_eval_cov_idx hKf (x₁ := fun _ ↦ q.1) measurable_const
        (x₂ := fun _ ↦ q.2) measurable_const (i := fun _ ↦ i) measurable_const
        (j := fun _ ↦ j) measurable_const).sub
        (((measurable_eval_cov_idx hKf (x₁ := fun _ ↦ q.1) measurable_const hxf
          (i := fun _ ↦ i) measurable_const hmf).mul
          (measurable_eval_cov_idx hKf hxf (x₂ := fun _ ↦ q.2) measurable_const hmf
            (j := fun _ ↦ j) measurable_const)).div
          ((measurable_eval_cov_idx hKf hxf hxf hmf hmf).add
            ((measurable_apply_fin_fun (F := fun _ ↦ σ) (fun _ ↦ measurable_const)
              hmf).pow_const 2)))

private lemma measurable_postMeanCont (hμ₀ : Continuous μ₀)
    (hK₀ : Continuous fun p : X × X ↦ K₀ p.1 p.2) (σ : Fin M → ℝ)
    {xRule : ∀ n, Hist M n → X} {mRule : ∀ n, Hist M n → Fin M}
    (hx : ∀ n, Measurable (xRule n)) (hm : ∀ n, Measurable (mRule n)) :
    ∀ n : ℕ, Measurable (postMeanCont hμ₀ hK₀ σ xRule mRule n)
  | 0 => (measurable_continuousMap_iff _).2 fun _ ↦ by
      simp_rw [postMeanCont_apply, postMean_zero]; exact measurable_const
  | n + 1 => by
      let μf : Hist M n × ℝ → C(X, EuclideanSpace ℝ (Fin M)) :=
        fun p ↦ postMeanCont hμ₀ hK₀ σ xRule mRule n p.1
      let Kf : Hist M n × ℝ → C(X × X, Fin M → Fin M → ℝ) :=
        fun p ↦ postCovCont hK₀ σ xRule mRule n p.1
      let xf : Hist M n × ℝ → X := fun p ↦ xRule n p.1
      let mf : Hist M n × ℝ → Fin M := fun p ↦ mRule n p.1
      have hμf : Measurable μf := (measurable_postMeanCont hμ₀ hK₀ σ hx hm n).comp measurable_fst
      have hKf : Measurable Kf := (measurable_postCovCont hK₀ σ hx hm n).comp measurable_fst
      have hxf : Measurable xf := (hx n).comp measurable_fst
      have hmf : Measurable mf := (hm n).comp measurable_fst
      refine (measurable_continuousMap_iff _).2 fun x ↦ ?_
      change Measurable fun p : Hist M n × ℝ ↦ postMeanCont hμ₀ hK₀ σ xRule mRule (n + 1) p x
      have hcoord : ∀ i : Fin M, Measurable fun p : Hist M n × ℝ ↦
          (postMeanCont hμ₀ hK₀ σ xRule mRule (n + 1) p x).ofLp i := fun i ↦ by
        rw [show (fun p : Hist M n × ℝ ↦ (postMeanCont hμ₀ hK₀ σ xRule mRule (n + 1) p x).ofLp i) =
            fun p ↦ (μf p x).ofLp i +
              (Kf p (x, xf p) i (mf p) / (Kf p (xf p, xf p) (mf p) (mf p) + (σ (mf p)) ^ 2)) *
              (p.2 - (μf p (xf p)).ofLp (mf p)) from funext fun ⟨h, y⟩ ↦ by
          rw [postMeanCont_succ_apply, gpStepMean_apply]
          simp only [μf, Kf, xf, mf, postMeanCont_apply, postCovCont_apply]]
        exact (measurable_eval_mean_idx hμf (x := fun _ ↦ x) measurable_const
          (i := fun _ ↦ i) measurable_const).add
          (((measurable_eval_cov_idx hKf (x₁ := fun _ ↦ x) measurable_const hxf
            (i := fun _ ↦ i) measurable_const hmf).div
            ((measurable_eval_cov_idx hKf hxf hxf hmf hmf).add
              ((measurable_apply_fin_fun (F := fun _ ↦ σ) (fun _ ↦ measurable_const)
                hmf).pow_const 2))).mul
            (measurable_snd.sub (measurable_eval_mean_idx hμf hxf hmf)))
      rw [show (fun p : Hist M n × ℝ ↦ postMeanCont hμ₀ hK₀ σ xRule mRule (n + 1) p x) =
          fun p ↦ WithLp.toLp 2 fun i : Fin M ↦
            (postMeanCont hμ₀ hK₀ σ xRule mRule (n + 1) p x).ofLp i from by ext p i; rfl]
      exact (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval hcoord)

private lemma stronglyMeasurable_residUncert_hist {Ω : Type*} [Nonempty X] [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → C(X, EuclideanSpace ℝ (Fin M))}
    (hμ₀ : Continuous μ₀) (hK₀ : Continuous fun p : X × X ↦ K₀ p.1 p.2) (σ : Fin M → ℝ)
    {lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)} {εSeq : ℕ → Ω → Fin M → ℝ}
    {xRule : ∀ n, Hist M n → X} {mRule : ∀ n, Hist M n → Fin M}
    (hx : ∀ n, Measurable (xRule n)) (hm : ∀ n, Measurable (mRule n)) (n : ℕ) :
    StronglyMeasurable fun p : Hist M n × EuclideanSpace ℝ (Fin M) ↦
      have := standardBorel_continuousMap_euclidean X (Fin M)
      residUncertOf (condDistrib f (histVal f lamSeq εSeq xRule mRule n) P p.1)
        (postMean μ₀ K₀ σ xRule mRule n p.1) p.2 := by
  have := standardBorel_continuousMap_euclidean X (Fin M)
  let κ : Kernel (Hist M n × EuclideanSpace ℝ (Fin M)) (C(X, EuclideanSpace ℝ (Fin M))) :=
    (condDistrib f (histVal f lamSeq εSeq xRule mRule n) P).comap Prod.fst measurable_fst
  rw [show (fun p : Hist M n × EuclideanSpace ℝ (Fin M) ↦
        residUncertOf (condDistrib f (histVal f lamSeq εSeq xRule mRule n) P p.1)
          (postMean μ₀ K₀ σ xRule mRule n p.1) p.2) =
      fun p ↦ (∫ γ, maxScalarized γ p.2 ∂κ p) -
        maxScalarized (postMeanCont hμ₀ hK₀ σ xRule mRule n p.1) p.2 from funext fun ⟨h, lam⟩ ↦ by
    rw [residUncertOf_def]; congr 1; congr 1
    exact funext fun x ↦ (postMeanCont_apply hμ₀ hK₀ σ xRule mRule n h x).symm]
  exact (StronglyMeasurable.integral_kernel_prod_right (κ := κ)
      (f := fun p γ ↦ maxScalarized γ p.2)
      (continuous_maxScalarized_uncurry.measurable.comp
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).stronglyMeasurable).sub
    (continuous_maxScalarized_uncurry.measurable.comp
      (((measurable_postMeanCont hμ₀ hK₀ σ hx hm n).comp measurable_fst).prodMk
        measurable_snd)).stronglyMeasurable

private lemma stronglyMeasurable_mokg_next_hist [Nonempty X] (hμ₀ : Continuous μ₀)
    (hK₀ : Continuous fun p : X × X ↦ K₀ p.1 p.2) (σ : Fin M → ℝ)
    {xRule : ∀ n, Hist M n → X} {mRule : ∀ n, Hist M n → Fin M}
    (hx : ∀ n, Measurable (xRule n)) (hm : ∀ n, Measurable (mRule n)) (n : ℕ) :
    StronglyMeasurable fun p : Hist M n × EuclideanSpace ℝ (Fin M) ↦
      mokgOf (postMean μ₀ K₀ σ xRule mRule n p.1) (postCov K₀ σ xRule mRule n p.1)
        σ (xRule n p.1) (mRule n p.1) p.2 := by
  let μ_h : Hist M n → ℝ := fun h ↦
    (postMeanCont hμ₀ hK₀ σ xRule mRule n h (xRule n h)).ofLp (mRule n h)
  let s_h : Hist M n → ℝ := fun h ↦
    Real.sqrt ((postCovCont hK₀ σ xRule mRule n h (xRule n h, xRule n h)
      (mRule n h) (mRule n h) + (σ (mRule n h)) ^ 2).toNNReal : ℝ)
  have hμ_h : Measurable μ_h :=
    measurable_eval_mean_idx (measurable_postMeanCont hμ₀ hK₀ σ hx hm n) (hx n) (hm n)
  have hs_h : Measurable s_h :=
    Real.continuous_sqrt.measurable.comp
      ((NNReal.continuous_coe.measurable.comp continuous_real_toNNReal.measurable).comp
        ((measurable_eval_cov_idx (measurable_postCovCont hK₀ σ hx hm n)
          (hx n) (hx n) (hm n) (hm n)).add
          ((measurable_apply_fin_fun (F := fun _ ↦ σ) (fun _ ↦ measurable_const)
            (hm n)).pow_const 2)))
  rw [show (fun p : Hist M n × EuclideanSpace ℝ (Fin M) ↦
        mokgOf (postMean μ₀ K₀ σ xRule mRule n p.1) (postCov K₀ σ xRule mRule n p.1)
          σ (xRule n p.1) (mRule n p.1) p.2) =
      fun p ↦ (∫ z : ℝ, maxScalarized (postMeanCont hμ₀ hK₀ σ xRule mRule (n + 1)
          (p.1, s_h p.1 * z + μ_h p.1)) p.2 ∂gaussianReal 0 1) -
        maxScalarized (postMeanCont hμ₀ hK₀ σ xRule mRule n p.1) p.2 from funext fun ⟨h, lam⟩ ↦ by
    rw [mokgOf_def]
    have hstep_eq : ∀ y : ℝ,
        maxScalarized (gpStepMean (postMean μ₀ K₀ σ xRule mRule n h)
          (postCov K₀ σ xRule mRule n h) (xRule n h) (mRule n h) ((σ (mRule n h)) ^ 2) y) lam =
        maxScalarized (postMeanCont hμ₀ hK₀ σ xRule mRule (n + 1) (h, y)) lam := fun y ↦ by
      congr 1; exact funext fun x' ↦ (postMeanCont_succ_apply hμ₀ hK₀ σ xRule mRule n h y x').symm
    have hcont_y : Continuous fun y : ℝ ↦
        maxScalarized (postMeanCont hμ₀ hK₀ σ xRule mRule (n + 1) (h, y)) lam := by
      rw [show (fun y : ℝ ↦ maxScalarized (postMeanCont hμ₀ hK₀ σ xRule mRule (n + 1) (h, y)) lam) =
          fun y ↦ maxScalarized (gpStepMeanCont (continuous_postMean hμ₀ hK₀ σ xRule mRule n h)
            (continuous_postCov hK₀ σ xRule mRule n h) σ (xRule n h) (mRule n h) y) lam from
        funext fun y ↦ by rw [← hstep_eq y, gpStepMeanCont_coe]]
      exact (continuous_maxScalarized_path lam).comp (continuous_gpStepMeanCont _ _ σ _ _)
    simp_rw [hstep_eq]
    rw [gaussianReal_eq_map_std, integral_map (by fun_prop) hcont_y.aestronglyMeasurable]
    simp only [μ_h, s_h, postMeanCont_apply, postCovCont_apply]
    congr 2; exact funext fun x' ↦ (postMeanCont_apply hμ₀ hK₀ σ xRule mRule n h x').symm]
  exact (((continuous_maxScalarized_uncurry.measurable.comp
      (((measurable_postMeanCont hμ₀ hK₀ σ hx hm (n + 1)).comp
        ((measurable_fst.comp measurable_fst).prodMk
          (((hs_h.comp (measurable_fst.comp measurable_fst)).mul measurable_snd).add
            (hμ_h.comp (measurable_fst.comp measurable_fst))))).prodMk
        (measurable_snd.comp measurable_fst))).stronglyMeasurable).integral_prod_right').sub
    (continuous_maxScalarized_uncurry.measurable.comp
      (((measurable_postMeanCont hμ₀ hK₀ σ hx hm n).comp measurable_fst).prodMk
        measurable_snd)).stronglyMeasurable

end PostContMeas

end StageNMeasurability

/-! ### 3. Stage-`n` Integrability, Upper Bounds, Identities, Supermartingale, and Lipschitz -/

section StageNResults

variable {X Ω : Type*} {M : ℕ}
  [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f : Ω → C(X, EuclideanSpace ℝ (Fin M))}
  {μ₀ : X → EuclideanSpace ℝ (Fin M)} {K₀ : X → X → Matrix (Fin M) (Fin M) ℝ}
  {σ : Fin M → ℝ}
  {lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)} {εSeq : ℕ → Ω → Fin M → ℝ}
  {xRule : ∀ n, Hist M n → X} {mRule : ∀ n, Hist M n → Fin M}
  (hf : Measurable f) (hgp : IsMeanCovMultiGaussianProcess (fun x ω ↦ f ω x) μ₀ K₀ P)
  (hlam : ∀ k, Measurable (lamSeq k)) (hε : ∀ k, Measurable (εSeq k))
  (hx : ∀ n, Measurable (xRule n)) (hm : ∀ n, Measurable (mRule n))

section CondExpBridges

include hf hgp hlam hε hx hm

omit [Nonempty X] [MeasurableSpace X] [BorelSpace X] hf hlam hε hx hm in
private lemma integrable_norm_f : Integrable (fun ω ↦ ‖f ω‖) P :=
  (hgp.hasGaussianLaw_continuousMap.memLp_norm_continuousMap (p := 1) (by simp)).integrable le_rfl

omit [Nonempty X] in
private lemma condExp_norm_f_ae_eq (n : ℕ) :
    P[fun ω' ↦ ‖f ω'‖ | obsFiltration hf hlam hε hx hm n] =ᵐ[P]
      fun ω ↦
        have := standardBorel_continuousMap_euclidean X (Fin M)
        ∫ γ, ‖γ‖ ∂condDistrib f (histVal f lamSeq εSeq xRule mRule n) P
          (histVal f lamSeq εSeq xRule mRule n ω) := by
  have := standardBorel_continuousMap_euclidean X (Fin M)
  rw [obsFiltration_apply]
  exact condExp_ae_eq_integral_condDistrib (f := fun γ : C(X, EuclideanSpace ℝ (Fin M)) ↦ ‖γ‖)
    (measurable_histVal hf hlam hε hx hm n) hf.aemeasurable continuous_norm.stronglyMeasurable
    (integrable_norm_f hgp)

private lemma residUncertAt_histFn_ae_eq_condExp
    (lamFn : (ℕ → EuclideanSpace ℝ (Fin M)) → EuclideanSpace ℝ (Fin M))
    (hlamFn : Measurable lamFn) (C : ℝ) (hC : ∀ᵐ ω ∂P, ‖lamFn (fun j ↦ lamSeq j ω)‖ ≤ C) (n : ℕ) :
    (fun ω ↦ residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω
        (lamFn (fun j ↦ lamSeq j ω))) =ᵐ[P]
      fun ω ↦ P[fun ω' ↦ maxScalarized (f ω') (lamFn (fun j ↦ lamSeq j ω')) |
        obsFiltration hf hlam hε hx hm n] ω -
        maxScalarized
          (postMean μ₀ K₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω))
          (lamFn (fun j ↦ lamSeq j ω)) := by
  have := standardBorel_continuousMap_euclidean X (Fin M)
  let Φ : Hist M n × C(X, EuclideanSpace ℝ (Fin M)) → ℝ :=
    fun p ↦ maxScalarized p.2 (lamFn (histInit p.1))
  have hΦ_eval : (fun ω ↦ Φ (histVal f lamSeq εSeq xRule mRule n ω, f ω)) =
      fun ω ↦ maxScalarized (f ω) (lamFn (fun j ↦ lamSeq j ω)) :=
    funext fun ω ↦ by simp [Φ, histInit_histVal]
  have hint_Φ : Integrable (fun ω ↦ Φ (histVal f lamSeq εSeq xRule mRule n ω, f ω)) P := by
    rw [hΦ_eval]
    refine ((integrable_norm_f hgp).const_mul C).mono'
      (continuous_maxScalarized_uncurry.measurable.comp
        (hf.prodMk (hlamFn.comp (Measurable.of_eval hlam)))).aestronglyMeasurable ?_
    filter_upwards [hC] with ω hω
    rw [Real.norm_eq_abs]
    exact (abs_maxScalarized_le_mul_norm (f ω) _).trans
      (mul_le_mul_of_nonneg_right hω (norm_nonneg _))
  have hcd := condExp_prod_ae_eq_integral_condDistrib (f := Φ)
    (measurable_histVal hf hlam hε hx hm n) hf.aemeasurable
    (continuous_maxScalarized_uncurry.measurable.comp (measurable_snd.prodMk
      (hlamFn.comp ((measurable_histInit n).comp measurable_fst)))).stronglyMeasurable hint_Φ
  rw [hΦ_eval] at hcd
  filter_upwards [hcd] with ω hω
  rw [residUncertAt_def, residUncertOf_def, obsFiltration_apply, hω]; simp [Φ, histInit_histVal]

/-- Conditional-expectation bridge for residual uncertainty at a random simplex weight `λ_k`. -/
theorem residUncertAt_lamSeq_ae_eq_condExp (n k : ℕ)
    (hlam_mem : ∀ᵐ ω ∂P, lamSeq k ω ∈ Optimization.stdSimplex (Fin M)) :
    (fun ω ↦ residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω (lamSeq k ω)) =ᵐ[P]
      fun ω ↦ P[fun ω' ↦ maxScalarized (f ω') (lamSeq k ω') |
        obsFiltration hf hlam hε hx hm n] ω -
        maxScalarized
          (postMean μ₀ K₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω))
          (lamSeq k ω) :=
  residUncertAt_histFn_ae_eq_condExp hf hgp hlam hε hx hm (fun h0 ↦ h0 k) (measurable_pi_apply k)
    1 (hlam_mem.mono fun _ hω ↦ norm_le_one_of_mem_stdSimplex hω) n
end CondExpBridges

section ConditionalGPBounds
variable (hε_law : ∀ k m, HasLaw (fun ω ↦ εSeq k ω m) (gaussianReal 0 ((σ m) ^ 2).toNNReal) P)
  (hf_indep_lam : IndepFun f (fun ω k ↦ lamSeq k ω) P)
  (hε_indep : ∀ n, IndepFun
    (fun ω ↦ (histVal f lamSeq εSeq xRule mRule n ω, f ω)) (εSeq n) P)
include hf hgp hlam hε hx hm hε_law hf_indep_lam hε_indep
omit [Nonempty X] in
private lemma ae_isMeanCov_post (n : ℕ) :
    ∀ᵐ ω ∂P,
      have := standardBorel_continuousMap_euclidean X (Fin M)
      IsMeanCovMultiGaussianProcess (fun x (γ : C(X, EuclideanSpace ℝ (Fin M))) ↦ γ x)
        (postMean μ₀ K₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω))
        (postCov K₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω))
        (condDistrib f (histVal f lamSeq εSeq xRule mRule n) P
          (histVal f lamSeq εSeq xRule mRule n ω)) :=
  ae_of_ae_map (measurable_histVal hf hlam hε hx hm n).aemeasurable
    (isCondMeanCov_post hf hgp hlam hε hε_law hx hm hf_indep_lam hε_indep n)

/-- Almost-sure Bochner integrability of the path-space conditional expectation defining `H_n(λ)`
(`appendix.tex` lines 74–94). -/
theorem ae_integrable_maxScalarized_condDistrib (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ lam : EuclideanSpace ℝ (Fin M),
      have := standardBorel_continuousMap_euclidean X (Fin M)
      Integrable (fun γ : C(X, EuclideanSpace ℝ (Fin M)) ↦ maxScalarized γ lam)
        (condDistrib f (histVal f lamSeq εSeq xRule mRule n) P
          (histVal f lamSeq εSeq xRule mRule n ω)) := by
  have := standardBorel_continuousMap_euclidean X (Fin M)
  filter_upwards [ae_isMeanCov_post hf hgp hlam hε hx hm hε_law hf_indep_lam hε_indep n]
    with ω hω lam
  exact isMeanCov_integrable_maxScalarized hω lam

/-- Almost-sure `ρ`-integrability of `λ ↦ H_n(λ)` (`appendix.tex` lines 95–97). -/
theorem ae_integrable_residUncertAt_rho {ρ : Measure (EuclideanSpace ℝ (Fin M))}
    [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ lam ∂ρ, lam ∈ Optimization.stdSimplex (Fin M)) (n : ℕ) :
    ∀ᵐ ω ∂P, Integrable (fun lam ↦ residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω lam)
      ρ := by
  have := standardBorel_continuousMap_euclidean X (Fin M)
  filter_upwards [ae_isMeanCov_post hf hgp hlam hε hx hm hε_law hf_indep_lam hε_indep n] with ω hω
  let C : ℝ := 2 * ∫ γ, ‖γ‖ ∂condDistrib f (histVal f lamSeq εSeq xRule mRule n) P
    (histVal f lamSeq εSeq xRule mRule n ω)
  refine integrable_of_lipschitz_zero hρ (C := C)
    (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ norm_nonneg _))
    (by rw [residUncertAt_def, residUncertOf_zero_lam]) fun u v ↦ ?_
  rw [residUncertAt_def, residUncertAt_def]
  have h := abs_residUncertOf_sub_le hω u v; dsimp [C]; linarith

/-- Stage-`n` coordinate-supremum bound `H_n(λ) ≤ 2 ∑_m E_n[max_{x'} |f_m(x')|]` a.s.
(`appendix.tex` lines 86–91). -/
theorem residUncertAt_le_two_mul_sum_coord_ae (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ lam ∈ Optimization.stdSimplex (Fin M),
      residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω lam ≤
        2 * ∑ m : Fin M, P[fun ω' ↦ ⨆ x' : X, |(f ω' x').ofLp m| |
          obsFiltration hf hlam hε hx hm n] ω := by
  have := standardBorel_continuousMap_euclidean X (Fin M)
  have hcd_all : ∀ᵐ ω ∂P, ∀ m : Fin M,
      P[fun ω' ↦ ⨆ x' : X, |(f ω' x').ofLp m| | obsFiltration hf hlam hε hx hm n] ω =
        ∫ γ, (⨆ x' : X, |(γ x').ofLp m|) ∂condDistrib f (histVal f lamSeq εSeq xRule mRule n) P
          (histVal f lamSeq εSeq xRule mRule n ω) := by
    refine ae_all_iff.2 fun m ↦ ?_
    have heq : (fun γ : C(X, EuclideanSpace ℝ (Fin M)) ↦ ⨆ x' : X, |(γ x').ofLp m|) =
        fun γ ↦ ‖coordPath m γ‖ := funext fun γ ↦ (norm_coordPath_eq_iSup m γ).symm
    have hcont : Continuous fun γ : C(X, EuclideanSpace ℝ (Fin M)) ↦ ⨆ x' : X, |(γ x').ofLp m| := by
      rw [heq]; exact (continuous_coordPath m).norm
    rw [obsFiltration_apply]
    refine condExp_ae_eq_integral_condDistrib (measurable_histVal hf hlam hε hx hm n)
      hf.aemeasurable hcont.stronglyMeasurable
      ((integrable_norm_f hgp).mono' (hcont.measurable.comp hf).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_))
    rw [← norm_coordPath_eq_iSup, Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_coordPath_le m (f ω)
  filter_upwards [ae_isMeanCov_post hf hgp hlam hε hx hm hε_law hf_indep_lam hε_indep n,
    hcd_all] with ω hω hcd lam hlam_s
  rw [residUncertAt_def]; simp_rw [hcd]; exact residUncertOf_le_two_mul_sum_coord hω hlam_s
/-- Simultaneous stage-`n` residual uncertainty upper bound (`thm:app-hn-bigger-than-cmokg`,
`appendix.tex` lines 164–183): a.s., `∀ x m λ, c_m α_{C-MOKG}^n(x, m; λ, c) ≤ H_n(λ)`. -/
theorem mul_cmokgAt_le_residUncertAt_ae {c : Fin M → ℝ} (hc : ∀ m, 0 < c m) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ (x : X) (m : Fin M) (lam : EuclideanSpace ℝ (Fin M)),
      c m * cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω x m lam ≤
        residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω lam := by
  have := standardBorel_continuousMap_euclidean X (Fin M)
  filter_upwards [ae_isMeanCov_post hf hgp hlam hε hx hm hε_law hf_indep_lam hε_indep n]
    with ω hω x m lam
  rw [cmokgAt_def, cmokgOf_def, residUncertAt_def, mul_inv_cancel_left₀ (hc m).ne']
  exact mokgOf_le_residUncertOf hω σ x m lam
/-- Simultaneous stage-`n` expectation-over-scalarizations residual uncertainty upper bound
(`thm:app-hn-bigger-than-cmokg`): a.s., `∀ x m, c_m ᾱ_{C-MOKG}^n(x, m; c) ≤ H̄_n`. -/
theorem mul_cmokgExpAt_le_residUncertExpAt_ae {ρ : Measure (EuclideanSpace ℝ (Fin M))}
    [IsProbabilityMeasure ρ] (hρ : ∀ᵐ lam ∂ρ, lam ∈ Optimization.stdSimplex (Fin M))
    {c : Fin M → ℝ} (hc : ∀ m, 0 < c m) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ (x : X) (m : Fin M),
      c m * cmokgExpAt ρ f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω x m ≤
        residUncertExpAt P ρ f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω := by
  have := standardBorel_continuousMap_euclidean X (Fin M)
  filter_upwards [ae_isMeanCov_post hf hgp hlam hε hx hm hε_law hf_indep_lam hε_indep n,
    ae_integrable_residUncertAt_rho hf hgp hlam hε hx hm hε_law hf_indep_lam hε_indep hρ n]
    with ω hω hH_int x m
  rw [cmokgExpAt_def, cmokgExpOf_eq_inv_mul_mokgExpOf, mul_inv_cancel_left₀ (hc m).ne',
    mokgExpOf_def, residUncertExpAt_def]
  let C : ℝ := 2 * ∫ γ, ‖γ‖ ∂condDistrib f (histVal f lamSeq εSeq xRule mRule n) P
    (histVal f lamSeq εSeq xRule mRule n ω)
  have hmokg_int : Integrable (fun lam ↦
      mokgOf (postMean μ₀ K₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω))
        (postCov K₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω)) σ x m lam) ρ :=
    integrable_of_lipschitz_zero hρ (C := C)
      (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ norm_nonneg _))
      (mokgOf_zero_lam _ _ σ x m) fun u v ↦ by
        have h := abs_mokgOf_sub_le hω σ x m u v; dsimp [C]; linarith
  refine integral_mono hmokg_int hH_int fun lam ↦ ?_
  rw [residUncertAt_def]; exact mokgOf_le_residUncertOf hω σ x m lam
/-- Almost-sure non-negativity of `H_n(λ) ≥ 0` simultaneously for all `λ` (`thm:app-Hn-supmart`). -/
theorem residUncertAt_nonneg_ae (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ lam : EuclideanSpace ℝ (Fin M),
      0 ≤ residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω lam := by
  have := standardBorel_continuousMap_euclidean X (Fin M)
  filter_upwards [ae_isMeanCov_post hf hgp hlam hε hx hm hε_law hf_indep_lam hε_indep n]
    with ω hω lam
  rw [residUncertAt_def]; exact residUncertOf_nonneg hω lam
/-- Almost-sure non-negativity of `H̄_n ≥ 0` (`thm:app-Hn-supmart`). -/
theorem residUncertExpAt_nonneg_ae {ρ : Measure (EuclideanSpace ℝ (Fin M))} (n : ℕ) :
    ∀ᵐ ω ∂P, 0 ≤ residUncertExpAt P ρ f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω := by
  filter_upwards [residUncertAt_nonneg_ae hf hgp hlam hε hx hm hε_law hf_indep_lam hε_indep n]
    with ω hω
  rw [residUncertExpAt_def]; exact integral_nonneg hω
/-- Almost-sure boundedness of `(x, m) ↦ α_{C-MOKG}^n(x, m; λ, c)` simultaneously for all `λ`. -/
theorem bddAbove_range_cmokgAt_ae {c : Fin M → ℝ} (hc : ∀ m, 0 < c m) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ lam : EuclideanSpace ℝ (Fin M),
      BddAbove (Set.range fun p : X × Fin M ↦
        cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω p.1 p.2 lam) := by
  filter_upwards [mul_cmokgAt_le_residUncertAt_ae hf hgp hlam hε hx hm hε_law hf_indep_lam
      hε_indep hc n,
    residUncertAt_nonneg_ae hf hgp hlam hε hx hm hε_law hf_indep_lam hε_indep n]
    with ω hle hnn lam
  exact bddAbove_of_mul_le hc (hnn lam) fun x m ↦ hle x m lam
/-- Almost-sure boundedness of `(x, m) ↦ ᾱ_{C-MOKG}^n(x, m; c)`. -/
theorem bddAbove_range_cmokgExpAt_ae {ρ : Measure (EuclideanSpace ℝ (Fin M))}
    [IsProbabilityMeasure ρ] (hρ : ∀ᵐ lam ∂ρ, lam ∈ Optimization.stdSimplex (Fin M))
    {c : Fin M → ℝ} (hc : ∀ m, 0 < c m) (n : ℕ) :
    ∀ᵐ ω ∂P, BddAbove (Set.range fun p : X × Fin M ↦
      cmokgExpAt ρ f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω p.1 p.2) := by
  filter_upwards [mul_cmokgExpAt_le_residUncertExpAt_ae hf hgp hlam hε hx hm hε_law hf_indep_lam
      hε_indep hρ hc n,
    residUncertExpAt_nonneg_ae (ρ := ρ) hf hgp hlam hε hx hm hε_law hf_indep_lam hε_indep n]
    with ω hle hnn
  exact bddAbove_of_mul_le hc hnn hle
/-- Stage-`n` simultaneous Lipschitz-style bound in `λ` for C-MOKG
(`thm:app-cmokg-and-h-lipschitz`, part 1, `appendix.tex` lines 223–228). -/
theorem abs_cmokgAt_sub_le_ae {c : Fin M → ℝ} (hc : ∀ m, 0 < c m) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ (x : X) (m : Fin M) (lam lam' : EuclideanSpace ℝ (Fin M)),
      |cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω x m lam -
        cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω x m lam'| ≤
      (2 / c m) * ‖lam - lam'‖ *
        P[fun ω' ↦ ‖f ω'‖ | obsFiltration hf hlam hε hx hm n] ω := by
  have := standardBorel_continuousMap_euclidean X (Fin M)
  filter_upwards [ae_isMeanCov_post hf hgp hlam hε hx hm hε_law hf_indep_lam hε_indep n,
    condExp_norm_f_ae_eq hf hgp hlam hε hx hm n] with ω hω hnorm x m lam lam'
  rw [hnorm, cmokgAt_def, cmokgAt_def]; exact abs_cmokgOf_sub_le hω σ c x (hc m) lam lam'

/-- Stage-`n` simultaneous Lipschitz-style bound in `λ` for residual uncertainty
(`thm:app-cmokg-and-h-lipschitz`, part 2, `appendix.tex` lines 229–234). -/
theorem abs_residUncertAt_sub_le_ae (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ lam lam' : EuclideanSpace ℝ (Fin M),
      |residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω lam -
        residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω lam'| ≤
      2 * ‖lam - lam'‖ * P[fun ω' ↦ ‖f ω'‖ | obsFiltration hf hlam hε hx hm n] ω := by
  have := standardBorel_continuousMap_euclidean X (Fin M)
  filter_upwards [ae_isMeanCov_post hf hgp hlam hε hx hm hε_law hf_indep_lam hε_indep n,
    condExp_norm_f_ae_eq hf hgp hlam hε hx hm n] with ω hω hnorm lam lam'
  rw [hnorm, residUncertAt_def, residUncertAt_def]; exact abs_residUncertOf_sub_le hω lam lam'

end ConditionalGPBounds

section ContinuousPriorResults

variable (hμ₀ : Continuous μ₀) (hK₀ : Continuous fun p : X × X ↦ K₀ p.1 p.2)
  (hε_law : ∀ k m, HasLaw (fun ω ↦ εSeq k ω m) (gaussianReal 0 ((σ m) ^ 2).toNNReal) P)
  (hf_indep_lam : IndepFun f (fun ω k ↦ lamSeq k ω) P)
  (hε_indep : ∀ n, IndepFun
    (fun ω ↦ (histVal f lamSeq εSeq xRule mRule n ω, f ω)) (εSeq n) P)

include hf hgp hlam hε hx hm hμ₀ hK₀ hε_law hf_indep_lam hε_indep

private lemma integrable_maxScalarized_postMean_histFn
    (lamFn : (ℕ → EuclideanSpace ℝ (Fin M)) → EuclideanSpace ℝ (Fin M))
    (hlamFn : Measurable lamFn) (C : ℝ) (hC : ∀ᵐ ω ∂P, ‖lamFn (fun j ↦ lamSeq j ω)‖ ≤ C) (n : ℕ) :
    Integrable (fun ω ↦ maxScalarized
      (postMean μ₀ K₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω))
      (lamFn (fun j ↦ lamSeq j ω))) P := by
  have hmean_int : Integrable
      (fun ω ↦ postMeanCont hμ₀ hK₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω)) P :=
    integrable_condExp.congr
      (condExp_postMean_ae_eq hμ₀ hK₀ hf hgp hlam hε hε_law hx hm hf_indep_lam hε_indep n)
  rw [show (fun ω ↦ maxScalarized
      (postMean μ₀ K₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω))
      (lamFn (fun j ↦ lamSeq j ω))) =
      fun ω ↦ maxScalarized
        (postMeanCont hμ₀ hK₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω))
        (lamFn (fun j ↦ lamSeq j ω)) from funext fun ω ↦ by
    congr 1; exact funext fun x ↦ (postMeanCont_apply hμ₀ hK₀ σ xRule mRule n _ x).symm]
  refine (hmean_int.norm.const_mul C).mono'
    ((continuous_maxScalarized_uncurry.measurable.comp
      (((measurable_postMeanCont hμ₀ hK₀ σ hx hm n).comp
        (measurable_histVal hf hlam hε hx hm n)).prodMk
        (hlamFn.comp (Measurable.of_eval hlam)))).aestronglyMeasurable) ?_
  filter_upwards [hC] with ω hω
  rw [Real.norm_eq_abs]
  exact (abs_maxScalarized_le_mul_norm _ _).trans (mul_le_mul_of_nonneg_right hω (norm_nonneg _))

/-- Stage-`n` `L¹` integrability of `max_{x'} λ · μ_n(x')` for fixed `λ`. -/
theorem integrable_maxScalarized_postMean (n : ℕ) (lam : EuclideanSpace ℝ (Fin M)) :
    Integrable (fun ω ↦ maxScalarized
      (postMean μ₀ K₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω)) lam) P :=
  integrable_maxScalarized_postMean_histFn hf hgp hlam hε hx hm hμ₀ hK₀ hε_law hf_indep_lam
    hε_indep (fun _ ↦ lam) measurable_const ‖lam‖ (ae_of_all _ fun _ ↦ le_rfl) n
/-- Stage-`n` `L¹` integrability of `max_{x'} λ_k · μ_n(x')` for random simplex weights `λ_k`. -/
theorem integrable_maxScalarized_postMean_lamSeq (n k : ℕ)
    (hlam_mem : ∀ᵐ ω ∂P, lamSeq k ω ∈ Optimization.stdSimplex (Fin M)) :
    Integrable (fun ω ↦ maxScalarized
      (postMean μ₀ K₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω))
      (lamSeq k ω)) P :=
  integrable_maxScalarized_postMean_histFn hf hgp hlam hε hx hm hμ₀ hK₀ hε_law hf_indep_lam
    hε_indep (fun h0 ↦ h0 k) (measurable_pi_apply k) 1
    (hlam_mem.mono fun _ hω ↦ norm_le_one_of_mem_stdSimplex hω) n
/-- Stage-`n` `L¹` integrability of `H_n(λ)` for fixed `λ` (`appendix.tex` lines 74–94). -/
theorem integrable_residUncertAt (n : ℕ) (lam : EuclideanSpace ℝ (Fin M)) :
    Integrable (fun ω ↦ residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω lam) P :=
  (integrable_condExp.sub
    (integrable_maxScalarized_postMean hf hgp hlam hε hx hm hμ₀ hK₀ hε_law hf_indep_lam
      hε_indep n lam)).congr
    (residUncertAt_ae_eq_condExp (σ := σ) hf hgp hlam hε hx hm n lam).symm
/-- Stage-`n` `L¹` integrability of `H_n(λ_k)` for random simplex weights `λ_k`. -/
theorem integrable_residUncertAt_lamSeq (n k : ℕ)
    (hlam_mem : ∀ᵐ ω ∂P, lamSeq k ω ∈ Optimization.stdSimplex (Fin M)) :
    Integrable (fun ω ↦ residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω (lamSeq k ω)) P :=
  (integrable_condExp.sub
    (integrable_maxScalarized_postMean_lamSeq hf hgp hlam hε hx hm hμ₀ hK₀ hε_law hf_indep_lam
      hε_indep n k hlam_mem)).congr
    (residUncertAt_lamSeq_ae_eq_condExp (σ := σ) hf hgp hlam hε hx hm n k hlam_mem).symm
private lemma integrable_residUncertAt_prod {ρ : Measure (EuclideanSpace ℝ (Fin M))}
    [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ lam ∂ρ, lam ∈ Optimization.stdSimplex (Fin M)) (n : ℕ) :
    Integrable (fun p : Ω × EuclideanSpace ℝ (Fin M) ↦
      residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule n p.1 p.2) (P.prod ρ) := by
  have hae_P : ∀ᵐ ω ∂P, ∀ lam ∈ Optimization.stdSimplex (Fin M),
      |residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω lam| ≤
        2 * P[fun ω' ↦ ‖f ω'‖ | obsFiltration hf hlam hε hx hm n] ω := by
    filter_upwards [ae_isMeanCov_post hf hgp hlam hε hx hm hε_law hf_indep_lam hε_indep n,
      condExp_norm_f_ae_eq hf hgp hlam hε hx hm n] with ω hω hnorm lam hlam_s
    rw [residUncertAt_def]
    have hbd := abs_residUncertOf_le_two_mul_integral_norm hω lam
    rw [← hnorm] at hbd
    have hnn : 0 ≤ P[fun ω' ↦ ‖f ω'‖ | obsFiltration hf hlam hε hx hm n] ω := by
      rw [hnorm]; exact integral_nonneg fun _ ↦ norm_nonneg _
    have h1 := norm_le_one_of_mem_stdSimplex hlam_s; nlinarith
  simp_rw [residUncertAt_def]
  refine (((integrable_condExp (μ := P) (m := obsFiltration hf hlam hε hx hm n)
      (f := fun ω' ↦ ‖f ω'‖)).const_mul (2 : ℝ)).comp_fst ρ).mono'
    ((stronglyMeasurable_residUncert_hist hμ₀ hK₀ σ hx hm n).comp_measurable
      (((measurable_histVal hf hlam hε hx hm n).comp measurable_fst).prodMk
        measurable_snd)).aestronglyMeasurable ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := ρ)).ae hae_P,
    (Measure.quasiMeasurePreserving_snd (μ := P) (ν := ρ)).ae hρ] with p hp1 hp2
  simpa [Real.norm_eq_abs, residUncertAt_def] using hp1 p.2 hp2
/-- Stage-`n` `L¹` integrability of `H̄_n` (`appendix.tex` lines 74–97). -/
theorem integrable_residUncertExpAt {ρ : Measure (EuclideanSpace ℝ (Fin M))}
    [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ lam ∂ρ, lam ∈ Optimization.stdSimplex (Fin M)) (n : ℕ) :
    Integrable (fun ω ↦ residUncertExpAt P ρ f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω) P := by
  simp_rw [residUncertExpAt_def]
  exact (integrable_residUncertAt_prod hf hgp hlam hε hx hm hμ₀ hK₀ hε_law hf_indep_lam
    hε_indep hρ n).integral_prod_left
omit hgp hε_law hf_indep_lam hε_indep in
private lemma stronglyMeasurable_residUncertAt_histFn
    (lamFn : (ℕ → EuclideanSpace ℝ (Fin M)) → EuclideanSpace ℝ (Fin M))
    (hlamFn : Measurable lamFn) (n : ℕ) :
    StronglyMeasurable[obsFiltration hf hlam hε hx hm n]
      (fun ω ↦ residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω
        (lamFn (fun j ↦ lamSeq j ω))) := by
  simp_rw [residUncertAt_def, ← histInit_histVal f lamSeq εSeq xRule mRule n]
  rw [obsFiltration_apply]
  exact ((stronglyMeasurable_residUncert_hist hμ₀ hK₀ σ hx hm n).comp_measurable
    (measurable_id.prodMk (hlamFn.comp (measurable_histInit n)))).comp_measurable
    (comap_measurable (histVal f lamSeq εSeq xRule mRule n))

omit hgp hε_law hf_indep_lam hε_indep in
private lemma stronglyMeasurable_residUncertExpAt {ρ : Measure (EuclideanSpace ℝ (Fin M))}
    [SFinite ρ] (n : ℕ) :
    StronglyMeasurable[obsFiltration hf hlam hε hx hm n]
      (fun ω ↦ residUncertExpAt P ρ f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω) := by
  simp_rw [residUncertExpAt_def, residUncertAt_def]
  rw [obsFiltration_apply]
  exact ((stronglyMeasurable_residUncert_hist hμ₀ hK₀ σ hx hm n).integral_prod_right')
    |>.comp_measurable (comap_measurable (histVal f lamSeq εSeq xRule mRule n))

private lemma mokgOf_next_histFn_ae_eq_sub_condExp_residUncert
    (lamFn : (ℕ → EuclideanSpace ℝ (Fin M)) → EuclideanSpace ℝ (Fin M))
    (hlamFn : Measurable lamFn) (C : ℝ) (hC : ∀ᵐ ω ∂P, ‖lamFn (fun j ↦ lamSeq j ω)‖ ≤ C) (n : ℕ) :
    (fun ω ↦ mokgOf
        (postMean μ₀ K₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω))
        (postCov K₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω)) σ
        (xRule n (histVal f lamSeq εSeq xRule mRule n ω))
        (mRule n (histVal f lamSeq εSeq xRule mRule n ω)) (lamFn (fun j ↦ lamSeq j ω))) =ᵐ[P]
      fun ω ↦ residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω
          (lamFn (fun j ↦ lamSeq j ω)) -
        P[fun ω' ↦ residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule (n + 1) ω'
            (lamFn (fun j ↦ lamSeq j ω')) | obsFiltration hf hlam hε hx hm n] ω := by
  have hint_m1 := integrable_maxScalarized_postMean_histFn hf hgp hlam hε hx hm hμ₀ hK₀ hε_law
    hf_indep_lam hε_indep lamFn hlamFn C hC (n + 1)
  have hce_Hn1 :
      P[fun ω' ↦ residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule (n + 1) ω'
          (lamFn (fun j ↦ lamSeq j ω')) | obsFiltration hf hlam hε hx hm n] =ᵐ[P]
        fun ω ↦ P[fun ω' ↦ maxScalarized (f ω') (lamFn (fun j ↦ lamSeq j ω')) |
            obsFiltration hf hlam hε hx hm n] ω -
          P[fun ω' ↦ maxScalarized (postMean μ₀ K₀ σ xRule mRule (n + 1)
            (histVal f lamSeq εSeq xRule mRule (n + 1) ω'))
            (lamFn (fun j ↦ lamSeq j ω')) | obsFiltration hf hlam hε hx hm n] ω := by
    have h1 := condExp_congr_ae (m := obsFiltration hf hlam hε hx hm n)
      (residUncertAt_histFn_ae_eq_condExp (σ := σ) hf hgp hlam hε hx hm lamFn hlamFn C hC (n + 1))
    have h2 := condExp_sub (μ := P) (m := obsFiltration hf hlam hε hx hm n)
      (integrable_condExp (m := obsFiltration hf hlam hε hx hm (n + 1))
        (f := fun ω' ↦ maxScalarized (f ω') (lamFn (fun j ↦ lamSeq j ω')))) hint_m1
    have h3 := condExp_condExp_of_le (μ := P)
      (f := fun ω' ↦ maxScalarized (f ω') (lamFn (fun j ↦ lamSeq j ω')))
      ((obsFiltration hf hlam hε hx hm).mono (Nat.le_succ n))
      ((obsFiltration hf hlam hε hx hm).le (n + 1))
    filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3
    exact hω1.trans (hω2.trans (by rw [Pi.sub_apply, hω3]))
  let yNext : Ω → ℝ := fun ω ↦
    (f ω (xRule n (histVal f lamSeq εSeq xRule mRule n ω))).ofLp
      (mRule n (histVal f lamSeq εSeq xRule mRule n ω)) +
    εSeq n ω (mRule n (histVal f lamSeq εSeq xRule mRule n ω))
  have hyNext : Measurable yNext := by
    have heq : (fun ω ↦ (histVal f lamSeq εSeq xRule mRule (n + 1) ω : Hist M n × ℝ).2) = yNext :=
      funext fun ω ↦ by rw [histVal_succ]
    rw [← heq]; exact measurable_snd.comp (measurable_histVal hf hlam hε hx hm (n + 1))
  let Φ : Hist M n × ℝ → ℝ := fun p ↦
    maxScalarized (postMeanCont hμ₀ hK₀ σ xRule mRule (n + 1) p) (lamFn (histInit p.1))
  have hΦ_eval : (fun ω ↦ Φ (histVal f lamSeq εSeq xRule mRule n ω, yNext ω)) =
      fun ω ↦ maxScalarized (postMean μ₀ K₀ σ xRule mRule (n + 1)
        (histVal f lamSeq εSeq xRule mRule (n + 1) ω)) (lamFn (fun j ↦ lamSeq j ω)) := by
    ext ω; dsimp [Φ, yNext]; rw [histInit_histVal, ← histVal_succ]; congr 1
    exact funext fun x ↦ postMeanCont_apply hμ₀ hK₀ σ xRule mRule (n + 1) _ x
  have hce_step := condExp_prod_ae_eq_integral_condDistrib (f := Φ)
    (measurable_histVal hf hlam hε hx hm n) hyNext.aemeasurable
    (continuous_maxScalarized_uncurry.measurable.comp
      ((measurable_postMeanCont hμ₀ hK₀ σ hx hm (n + 1)).prodMk
        (hlamFn.comp ((measurable_histInit n).comp measurable_fst)))).stronglyMeasurable
    (by rwa [hΦ_eval])
  rw [hΦ_eval] at hce_step
  filter_upwards [residUncertAt_histFn_ae_eq_condExp (σ := σ) hf hgp hlam hε hx hm
      lamFn hlamFn C hC n, hce_Hn1, hce_step,
    ae_of_ae_map (measurable_histVal hf hlam hε hx hm n).aemeasurable
      (condDistrib_nextObs_ae_eq hf hgp hlam hε hε_law hx hm hf_indep_lam hε_indep n)]
    with ω hωn hωn1 hωstep hωlaw
  rw [hωn, hωn1, show ∀ a b c : ℝ, a - b - (a - c) = c - b from fun _ _ _ ↦ by ring,
    mokgOf_def, obsFiltration_apply, hωstep, hωlaw]
  congr 1; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp [Φ]; rw [histInit_histVal]; congr 1
  exact funext fun x ↦ (postMeanCont_succ_apply hμ₀ hK₀ σ xRule mRule n _ y x).symm

/-- One-step residual uncertainty identity for fixed `λ` (`eq:app-anxn-1`). -/
theorem cmokgAt_next_ae_eq_sub_condExp_residUncert {c : Fin M → ℝ} (hc : ∀ m, 0 < c m)
    (n : ℕ) (lam : EuclideanSpace ℝ (Fin M)) :
    (fun ω ↦ c (mRule n (histVal f lamSeq εSeq xRule mRule n ω)) *
        cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω
          (xRule n (histVal f lamSeq εSeq xRule mRule n ω))
          (mRule n (histVal f lamSeq εSeq xRule mRule n ω)) lam) =ᵐ[P]
      fun ω ↦ residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω lam -
        P[fun ω' ↦ residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule (n + 1) ω' lam |
          obsFiltration hf hlam hε hx hm n] ω := by
  filter_upwards [mokgOf_next_histFn_ae_eq_sub_condExp_residUncert hf hgp hlam hε hx hm hμ₀ hK₀
    hε_law hf_indep_lam hε_indep (fun _ ↦ lam) measurable_const ‖lam‖
    (ae_of_all _ fun _ ↦ le_rfl) n] with ω hω
  rw [cmokgAt_def, cmokgOf_def, mul_inv_cancel_left₀ (hc _).ne']; exact hω

/-- One-step residual uncertainty identity for random scalarizations (`eq:app-anxn-1`,
`appendix.tex` lines 105–110). -/
theorem cmokgAt_next_lamSeq_ae_eq_sub_condExp_residUncert {c : Fin M → ℝ} (hc : ∀ m, 0 < c m)
    (n : ℕ) (hlam_mem : ∀ᵐ ω ∂P, lamSeq n ω ∈ Optimization.stdSimplex (Fin M)) :
    (fun ω ↦ c (mRule n (histVal f lamSeq εSeq xRule mRule n ω)) *
        cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω
          (xRule n (histVal f lamSeq εSeq xRule mRule n ω))
          (mRule n (histVal f lamSeq εSeq xRule mRule n ω)) (lamSeq n ω)) =ᵐ[P]
      fun ω ↦ residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω (lamSeq n ω) -
        P[fun ω' ↦ residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule (n + 1) ω' (lamSeq n ω') |
          obsFiltration hf hlam hε hx hm n] ω := by
  filter_upwards [mokgOf_next_histFn_ae_eq_sub_condExp_residUncert hf hgp hlam hε hx hm hμ₀ hK₀
    hε_law hf_indep_lam hε_indep (fun h0 ↦ h0 n) (measurable_pi_apply n) 1
    (hlam_mem.mono fun _ hω ↦ norm_le_one_of_mem_stdSimplex hω) n] with ω hω
  rw [cmokgAt_def, cmokgOf_def, mul_inv_cancel_left₀ (hc _).ne']; exact hω

/-- One-step residual uncertainty identity for expectation over scalarizations (`eq:app-anxn-2`,
`appendix.tex` lines 112–116). -/
theorem cmokgExpAt_next_ae_eq_sub_condExp_residUncertExp {ρ : Measure (EuclideanSpace ℝ (Fin M))}
    [IsProbabilityMeasure ρ] (hρ : ∀ᵐ lam ∂ρ, lam ∈ Optimization.stdSimplex (Fin M))
    {c : Fin M → ℝ} (hc : ∀ m, 0 < c m) (n : ℕ) :
    (fun ω ↦ c (mRule n (histVal f lamSeq εSeq xRule mRule n ω)) *
        cmokgExpAt ρ f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω
          (xRule n (histVal f lamSeq εSeq xRule mRule n ω))
          (mRule n (histVal f lamSeq εSeq xRule mRule n ω))) =ᵐ[P]
      fun ω ↦ residUncertExpAt P ρ f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω -
        P[fun ω' ↦ residUncertExpAt P ρ f μ₀ K₀ σ lamSeq εSeq xRule mRule (n + 1) ω' |
          obsFiltration hf hlam hε hx hm n] ω := by
  let ℱ := obsFiltration hf hlam hε hx hm
  let Hn_p : Ω × EuclideanSpace ℝ (Fin M) → ℝ :=
    fun p ↦ residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule n p.1 p.2
  let Hn1_p : Ω × EuclideanSpace ℝ (Fin M) → ℝ :=
    fun p ↦ residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule (n + 1) p.1 p.2
  let M_p : Ω × EuclideanSpace ℝ (Fin M) → ℝ :=
    fun p ↦ mokgOf (postMean μ₀ K₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n p.1))
      (postCov K₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n p.1)) σ
      (xRule n (histVal f lamSeq εSeq xRule mRule n p.1))
      (mRule n (histVal f lamSeq εSeq xRule mRule n p.1)) p.2
  have hHn_prod := integrable_residUncertAt_prod hf hgp hlam hε hx hm hμ₀ hK₀ hε_law hf_indep_lam
    hε_indep hρ n
  have hHn1_prod := integrable_residUncertAt_prod hf hgp hlam hε hx hm hμ₀ hK₀ hε_law hf_indep_lam
    hε_indep hρ (n + 1)
  have hM_prod : Integrable M_p (P.prod ρ) := by
    refine hHn_prod.mono' ((stronglyMeasurable_mokg_next_hist hμ₀ hK₀ σ hx hm n).comp_measurable
      (((measurable_histVal hf hlam hε hx hm n).comp measurable_fst).prodMk
        measurable_snd)).aestronglyMeasurable ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := ρ)).ae
      (mul_cmokgAt_le_residUncertAt_ae hf hgp hlam hε hx hm hε_law hf_indep_lam hε_indep hc n)]
      with ⟨ω, lam⟩ hω
    rw [Real.norm_of_nonneg (mokgOf_nonneg (continuous_postMean hμ₀ hK₀ σ xRule mRule n _)
      (continuous_postCov hK₀ σ xRule mRule n _) σ _ _ lam)]
    have hle' := hω (xRule n (histVal f lamSeq εSeq xRule mRule n ω))
      (mRule n (histVal f lamSeq εSeq xRule mRule n ω)) lam
    rwa [cmokgAt_def, cmokgOf_def, mul_inv_cancel_left₀ (hc _).ne'] at hle'
  let G : Ω → ℝ := fun ω ↦ residUncertExpAt P ρ f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω -
    c (mRule n (histVal f lamSeq εSeq xRule mRule n ω)) *
      cmokgExpAt ρ f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω
        (xRule n (histVal f lamSeq εSeq xRule mRule n ω))
        (mRule n (histVal f lamSeq εSeq xRule mRule n ω))
  have hM_eq : ∀ ω, c (mRule n (histVal f lamSeq εSeq xRule mRule n ω)) *
      cmokgExpAt ρ f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω
        (xRule n (histVal f lamSeq εSeq xRule mRule n ω))
        (mRule n (histVal f lamSeq εSeq xRule mRule n ω)) =
      ∫ lam, M_p (ω, lam) ∂ρ := fun ω ↦ by
    rw [cmokgExpAt_def, cmokgExpOf_eq_inv_mul_mokgExpOf, mul_inv_cancel_left₀ (hc _).ne',
      mokgExpOf_def]
  have hG_sm : StronglyMeasurable[ℱ n] G := by
    have h2 : StronglyMeasurable[obsFiltration hf hlam hε hx hm n]
        (fun ω ↦ ∫ lam, M_p (ω, lam) ∂ρ) := by
      rw [obsFiltration_apply]
      exact ((stronglyMeasurable_mokg_next_hist hμ₀ hK₀ σ hx hm n).integral_prod_right')
        |>.comp_measurable (comap_measurable (histVal f lamSeq εSeq xRule mRule n))
    rw [show G = fun ω ↦ residUncertExpAt P ρ f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω -
        ∫ lam, M_p (ω, lam) ∂ρ from funext fun ω ↦ by dsimp [G]; rw [hM_eq ω]]
    exact (stronglyMeasurable_residUncertExpAt hf hlam hε hx hm hμ₀ hK₀ n).sub h2
  have hce_eq : G =ᵐ[P]
      P[fun ω' ↦ residUncertExpAt P ρ f μ₀ K₀ σ lamSeq εSeq xRule mRule (n + 1) ω' | ℱ n] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le n)
      (integrable_residUncertExpAt hf hgp hlam hε hx hm hμ₀ hK₀ hε_law hf_indep_lam
        hε_indep hρ (n + 1))
      (fun _ _ _ ↦ (by
        rw [show G = fun ω ↦ (∫ lam, Hn_p (ω, lam) ∂ρ) - ∫ lam, M_p (ω, lam) ∂ρ from
          funext fun ω ↦ by dsimp [G, Hn_p]; rw [residUncertExpAt_def, hM_eq ω]]
        exact hHn_prod.integral_prod_left.sub hM_prod.integral_prod_left :
          Integrable G P).integrableOn) (fun s hs _ ↦ ?_) hG_sm.aestronglyMeasurable
    have hle_s : (P.restrict s).prod ρ ≤ P.prod ρ :=
      Measure.prod_mono (Measure.restrict_le_self (s := s)) le_rfl
    have hHn_s := hHn_prod.mono_measure hle_s
    have hM_s := hM_prod.mono_measure hle_s
    have hHn1_s := hHn1_prod.mono_measure hle_s
    calc ∫ ω in s, G ω ∂P
        = (∫ ω in s, (∫ lam, Hn_p (ω, lam) ∂ρ) ∂P) -
            (∫ ω in s, (∫ lam, M_p (ω, lam) ∂ρ) ∂P) := by
          simp_rw [G, residUncertExpAt_def, hM_eq]
          exact integral_sub hHn_s.integral_prod_left hM_s.integral_prod_left
      _ = (∫ lam, (∫ ω in s, Hn_p (ω, lam) ∂P) ∂ρ) -
            (∫ lam, (∫ ω in s, M_p (ω, lam) ∂P) ∂ρ) := by
          rw [integral_integral_swap (f := fun ω lam ↦ Hn_p (ω, lam)) hHn_s,
            integral_integral_swap (f := fun ω lam ↦ M_p (ω, lam)) hM_s]
      _ = ∫ lam, ((∫ ω in s, Hn_p (ω, lam) ∂P) - ∫ ω in s, M_p (ω, lam) ∂P) ∂ρ :=
          (integral_sub hHn_s.integral_prod_right hM_s.integral_prod_right).symm
      _ = ∫ lam, (∫ ω in s, Hn1_p (ω, lam) ∂P) ∂ρ := by
          refine integral_congr_ae (ae_of_all _ fun lam ↦ ?_)
          dsimp only
          have hstep := mokgOf_next_histFn_ae_eq_sub_condExp_residUncert hf hgp hlam hε hx hm
            hμ₀ hK₀ hε_law hf_indep_lam hε_indep (fun _ ↦ lam) measurable_const ‖lam‖
            (ae_of_all _ fun _ ↦ le_rfl) n
          have hHn_l := integrable_residUncertAt hf hgp hlam hε hx hm hμ₀ hK₀ hε_law hf_indep_lam
            hε_indep n lam
          have hHn1_l := integrable_residUncertAt hf hgp hlam hε hx hm hμ₀ hK₀ hε_law hf_indep_lam
            hε_indep (n + 1) lam
          rw [← integral_sub hHn_l.integrableOn
            ((hHn_l.sub integrable_condExp).congr hstep.symm).integrableOn,
            integral_congr_ae (ae_restrict_of_ae (hstep.mono fun ω hω ↦ by
              dsimp [Hn_p, M_p, Hn1_p] at hω ⊢; linarith) :
              (fun ω ↦ Hn_p (ω, lam) - M_p (ω, lam)) =ᵐ[P.restrict s]
                P[fun ω' ↦ Hn1_p (ω', lam) | ℱ n]),
            setIntegral_condExp (ℱ.le n) hHn1_l hs]
      _ = ∫ ω in s, (∫ lam, Hn1_p (ω, lam) ∂ρ) ∂P :=
          (integral_integral_swap (f := fun ω lam ↦ Hn1_p (ω, lam)) hHn1_s).symm
      _ = ∫ ω in s, residUncertExpAt P ρ f μ₀ K₀ σ lamSeq εSeq xRule mRule (n + 1) ω ∂P := by
          simp_rw [Hn1_p, ← residUncertExpAt_def]
  filter_upwards [hce_eq] with ω hω; dsimp [G] at hω; linarith

private lemma condExp_residUncertAt_histFn_succ_le_ae
    (lamFn : (ℕ → EuclideanSpace ℝ (Fin M)) → EuclideanSpace ℝ (Fin M))
    (hlamFn : Measurable lamFn) (C : ℝ) (hC : ∀ᵐ ω ∂P, ‖lamFn (fun j ↦ lamSeq j ω)‖ ≤ C) (n : ℕ) :
    P[fun ω' ↦ residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule (n + 1) ω'
        (lamFn (fun j ↦ lamSeq j ω')) | obsFiltration hf hlam hε hx hm n] ≤ᵐ[P]
      fun ω ↦ residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω
        (lamFn (fun j ↦ lamSeq j ω)) := by
  filter_upwards [mokgOf_next_histFn_ae_eq_sub_condExp_residUncert hf hgp hlam hε hx hm hμ₀ hK₀
    hε_law hf_indep_lam hε_indep lamFn hlamFn C hC n] with ω hω
  have hnn := mokgOf_nonneg
    (continuous_postMean hμ₀ hK₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω))
    (continuous_postCov hK₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω))
    σ (xRule n (histVal f lamSeq εSeq xRule mRule n ω))
    (mRule n (histVal f lamSeq εSeq xRule mRule n ω)) (lamFn (fun j ↦ lamSeq j ω))
  linarith

private lemma condExp_residUncertAt_histFn_le_ae
    (lamFn : (ℕ → EuclideanSpace ℝ (Fin M)) → EuclideanSpace ℝ (Fin M))
    (hlamFn : Measurable lamFn) (C : ℝ) (hC : ∀ᵐ ω ∂P, ‖lamFn (fun j ↦ lamSeq j ω)‖ ≤ C)
    {m n : ℕ} (hmn : m ≤ n) :
    P[fun ω' ↦ residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω'
        (lamFn (fun j ↦ lamSeq j ω')) | obsFiltration hf hlam hε hx hm m] ≤ᵐ[P]
      fun ω ↦ residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule m ω
        (lamFn (fun j ↦ lamSeq j ω)) :=
  supermartingale_le_of_succ (obsFiltration hf hlam hε hx hm)
    (fun j ω ↦ residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule j ω (lamFn (fun j ↦ lamSeq j ω)))
    (fun j ↦ stronglyMeasurable_residUncertAt_histFn hf hlam hε hx hm hμ₀ hK₀ lamFn hlamFn j)
    (fun j ↦ (integrable_condExp.sub (integrable_maxScalarized_postMean_histFn hf hgp hlam hε hx hm
      hμ₀ hK₀ hε_law hf_indep_lam hε_indep lamFn hlamFn C hC j)).congr
      (residUncertAt_histFn_ae_eq_condExp (σ := σ) hf hgp hlam hε hx hm lamFn hlamFn C hC j).symm)
    (fun j ↦ condExp_residUncertAt_histFn_succ_le_ae hf hgp hlam hε hx hm hμ₀ hK₀ hε_law
      hf_indep_lam hε_indep lamFn hlamFn C hC j) hmn

/-- One-step supermartingale inequality `E_n[H_{n+1}(λ)] ≤ H_n(λ)` a.s. (`thm:app-Hn-supmart`). -/
theorem condExp_residUncertAt_succ_le_ae (n : ℕ) (lam : EuclideanSpace ℝ (Fin M)) :
    P[fun ω' ↦ residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule (n + 1) ω' lam |
        obsFiltration hf hlam hε hx hm n] ≤ᵐ[P]
      fun ω ↦ residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω lam :=
  condExp_residUncertAt_histFn_succ_le_ae hf hgp hlam hε hx hm hμ₀ hK₀ hε_law hf_indep_lam
    hε_indep (fun _ ↦ lam) measurable_const ‖lam‖ (ae_of_all _ fun _ ↦ le_rfl) n
/-- Multi-step supermartingale inequality `E_m[H_n(λ)] ≤ H_m(λ)` a.s. for `m ≤ n`. -/
theorem condExp_residUncertAt_le_ae {m n : ℕ} (hmn : m ≤ n) (lam : EuclideanSpace ℝ (Fin M)) :
    P[fun ω' ↦ residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω' lam |
        obsFiltration hf hlam hε hx hm m] ≤ᵐ[P]
      fun ω ↦ residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule m ω lam :=
  condExp_residUncertAt_histFn_le_ae hf hgp hlam hε hx hm hμ₀ hK₀ hε_law hf_indep_lam
    hε_indep (fun _ ↦ lam) measurable_const ‖lam‖ (ae_of_all _ fun _ ↦ le_rfl) hmn
/-- Multi-step supermartingale inequality `E_m[H_n(λ_k)] ≤ H_m(λ_k)` a.s. for `m ≤ n`. -/
theorem condExp_residUncertAt_lamSeq_le_ae {m n : ℕ} (hmn : m ≤ n) (k : ℕ)
    (hlam_mem : ∀ᵐ ω ∂P, lamSeq k ω ∈ Optimization.stdSimplex (Fin M)) :
    P[fun ω' ↦ residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω' (lamSeq k ω') |
        obsFiltration hf hlam hε hx hm m] ≤ᵐ[P]
      fun ω ↦ residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule m ω (lamSeq k ω) :=
  condExp_residUncertAt_histFn_le_ae hf hgp hlam hε hx hm hμ₀ hK₀ hε_law hf_indep_lam
    hε_indep (fun h0 ↦ h0 k) (measurable_pi_apply k) 1
    (hlam_mem.mono fun _ hω ↦ norm_le_one_of_mem_stdSimplex hω) hmn
/-- One-step supermartingale inequality `E_n[H̄_{n+1}] ≤ H̄_n` a.s. (`thm:app-Hn-supmart`). -/
theorem condExp_residUncertExpAt_succ_le_ae {ρ : Measure (EuclideanSpace ℝ (Fin M))}
    [IsProbabilityMeasure ρ] (hρ : ∀ᵐ lam ∂ρ, lam ∈ Optimization.stdSimplex (Fin M)) (n : ℕ) :
    P[fun ω' ↦ residUncertExpAt P ρ f μ₀ K₀ σ lamSeq εSeq xRule mRule (n + 1) ω' |
        obsFiltration hf hlam hε hx hm n] ≤ᵐ[P]
      fun ω ↦ residUncertExpAt P ρ f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω := by
  filter_upwards [cmokgExpAt_next_ae_eq_sub_condExp_residUncertExp hf hgp hlam hε hx hm hμ₀ hK₀
    hε_law hf_indep_lam hε_indep hρ (c := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) n] with ω hω
  have hnn := cmokgExpAt_nonneg (f := f) ρ hμ₀ hK₀ σ (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
    lamSeq εSeq xRule mRule n ω (xRule n (histVal f lamSeq εSeq xRule mRule n ω))
    (mRule n (histVal f lamSeq εSeq xRule mRule n ω))
  linarith
/-- Multi-step supermartingale inequality `E_m[H̄_n] ≤ H̄_m` a.s. for `m ≤ n`. -/
theorem condExp_residUncertExpAt_le_ae {ρ : Measure (EuclideanSpace ℝ (Fin M))}
    [IsProbabilityMeasure ρ] (hρ : ∀ᵐ lam ∂ρ, lam ∈ Optimization.stdSimplex (Fin M))
    {m n : ℕ} (hmn : m ≤ n) :
    P[fun ω' ↦ residUncertExpAt P ρ f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω' |
        obsFiltration hf hlam hε hx hm m] ≤ᵐ[P]
      fun ω ↦ residUncertExpAt P ρ f μ₀ K₀ σ lamSeq εSeq xRule mRule m ω :=
  supermartingale_le_of_succ (obsFiltration hf hlam hε hx hm)
    (fun j ω ↦ residUncertExpAt P ρ f μ₀ K₀ σ lamSeq εSeq xRule mRule j ω)
    (fun j ↦ stronglyMeasurable_residUncertExpAt hf hlam hε hx hm hμ₀ hK₀ j)
    (fun j ↦ integrable_residUncertExpAt hf hgp hlam hε hx hm hμ₀ hK₀ hε_law hf_indep_lam
      hε_indep hρ j)
    (fun j ↦ condExp_residUncertExpAt_succ_le_ae hf hgp hlam hε hx hm hμ₀ hK₀ hε_law hf_indep_lam
      hε_indep hρ j) hmn
end ContinuousPriorResults
end StageNResults
end Papers.arxiv_2302_01310
