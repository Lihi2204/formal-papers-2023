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

public import Papers.arxiv_2305_07751.TreeEntropyProtocol

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Expected Sample Complexity of Algorithm 1 (`alg:fastmst`)

Formalization of the non-asymptotic and asymptotic expected 1-bit $\alpha$-LDP sample complexity
bounds (`fastMST_expected_samples_le` and `fastMST_expected_samples_bound`) for Algorithm 1
(`alg:fastmst`) from Section 5.2 and Appendix B of Bravo-Hermsdorff, Busa-Fekete, Ghavamzadeh,
Muñoz Medina, and Syed (*Private and Communication-Efficient Algorithms for Entropy Estimation*,
`arXiv:2305.07751v1`).

## Main declarations

- `Papers.arxiv_2305_07751.fastMST_expected_samples_le`: non-asymptotic bound
  $\mathbb{E}[\mathrm{fastMSTTotalSamples}] \le d \cdot n_{\mathrm{marg}} +
  3 M R d (1 + \log K) \cdot n_{\mathrm{edge}}$ via truncated-BFS harmonic expectation.
- `Papers.arxiv_2305_07751.fastMST_expected_samples_bound`: explicit sample complexity bound
  $\mathbb{E}[\mathrm{fastMSTTotalSamples}] \le
  6 \cdot 10^{13} \cdot \frac{d \, c^4 (1 + \log c)^6 (\log(2c/\varepsilon))^4
  (\log(2cd/\delta))^2}{\alpha^2 \varepsilon^5}$ (`thm:det_joint`, sample complexity part).

## Source correspondence

- Section 5.2, Theorem `\ref{thm:det_joint}` (sample complexity guarantee) & Appendix B:
  `fastMST_expected_samples_le`, `fastMST_expected_samples_bound`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset InformationTheory MeasureTheory ProbabilityTheory SimpleGraph

namespace Papers.arxiv_2305_07751

/-! ### 1. Expected Sample Complexity of Algorithm 1 (`thm:det_joint`) -/

section SampleComplexity

private lemma measurableSingletonClass_pi' {ι : Type*} [Finite ι] {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    MeasurableSingletonClass (ι → α) := by
  cases nonempty_fintype ι
  refine ⟨fun g ↦ ?_⟩
  have heq : ({g} : Set (ι → α)) = ⋂ i : ι, (fun f : ι → α ↦ f i) ⁻¹' {g i} := by
    ext f; simp [funext_iff]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) (measurableSet_singleton (g i))

private lemma measurable_of_countable_domain {α β : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun s _ ↦ measurableSet_of_countable' (f ⁻¹' s)

private lemma integrable_finset_sum' {α ι : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma map_snd_uniform_prod_crtTailPMF (d : ℕ) [NeZero d] :
    (((PMF.uniformFintype (Fin d)).prod crtTailPMF).toMeasure).map Prod.snd =
      crtTailPMF.toMeasure := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs,
    PMF.toMeasure_apply _ (measurable_snd hs), PMF.toMeasure_apply _ hs]
  have hind : ∀ x : Fin d × ℕ,
      (Prod.snd ⁻¹' s).indicator ((PMF.uniformFintype (Fin d)).prod crtTailPMF) x =
        PMF.uniformFintype (Fin d) x.1 * s.indicator crtTailPMF x.2 := fun ⟨i, n⟩ ↦ by
    by_cases hn : n ∈ s
    · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hn), Set.indicator_of_mem hn, PMF.prod_apply]
    · rw [Set.indicator_of_notMem (mt Set.mem_preimage.mp hn),
        Set.indicator_of_notMem hn, mul_zero]
  simp_rw [hind]
  rw [tsum_prod (f := fun i n ↦ PMF.uniformFintype (Fin d) i * s.indicator crtTailPMF n),
    tsum_fintype]
  simp_rw [ENNReal.tsum_mul_left, ← Finset.sum_mul]
  have h1 : (∑ i : Fin d, PMF.uniformFintype (Fin d) i) = 1 :=
    (tsum_fintype _).symm.trans (PMF.uniformFintype (Fin d)).tsum_coe
  rw [h1, one_mul]

/-- **Non-asymptotic expected sample complexity bound for Algorithm 1**:
$$\mathbb{E}[\mathrm{fastMSTTotalSamples}] \le d \cdot n_{\mathrm{marg}} +
3 M R d (1 + \log K) \cdot n_{\mathrm{edge}}.$$ -/
theorem fastMST_expected_samples_le {d c : ℕ} [NeZero d] (α ε δ : ℝ)
    {p : (Fin d → Fin c) → ℝ} (hp : IsProbDist p) :
    (∫ z, (fastMSTTotalSamples d c α ε δ z : ℝ) ∂fastMSTMeasure α ε δ hp) ≤
      (d : ℝ) * (fastMSTMargSamples d c α ε δ : ℝ) +
        3 * (fastMSTLevels c ε : ℝ) * (fastMSTRepeats c ε δ : ℝ) * (d : ℝ) *
          (1 + Real.log (fastMSTBfsCap c ε)) * (fastMSTEdgeBatchSamples d c α ε δ : ℝ) := by
  classical
  have : Countable (RademacherObs c) := Finite.to_countable
  set ε' := fastMSTInnerEps c ε
  set M := fastMSTLevels c ε
  set K := fastMSTBfsCap c ε
  set R := fastMSTRepeats c ε δ
  set nMarg := fastMSTMargSamples d c α ε δ
  set nEdge := fastMSTEdgeBatchSamples d c α ε δ
  have : MeasurableSingletonClass (Fin nMarg → RademacherObs c) := measurableSingletonClass_pi'
  have : MeasurableSingletonClass (Fin d → Fin nMarg → RademacherObs c) :=
    measurableSingletonClass_pi'
  have : MeasurableSingletonClass (Fin nEdge → RademacherObs c) := measurableSingletonClass_pi'
  have : MeasurableSingletonClass (Fin nEdge → RademacherObs (c * c)) :=
    measurableSingletonClass_pi'
  have : MeasurableSingletonClass
      (↥(⊤ : SimpleGraph (Fin d)).edgeFinset →
        (Fin nEdge → RademacherObs c) × (Fin nEdge → RademacherObs c) ×
          (Fin nEdge → RademacherObs (c * c))) :=
    measurableSingletonClass_pi'
  have : MeasurableSingletonClass (Fin R → Fin d × ℕ) := measurableSingletonClass_pi'
  have : MeasurableSingletonClass (Fin M → Fin R → Fin d × ℕ) := measurableSingletonClass_pi'
  let μ := fastMSTMeasure α ε δ hp
  let rhs : ((Fin d → (Fin nMarg → RademacherObs c)) ×
      (↥(⊤ : SimpleGraph (Fin d)).edgeFinset →
        (Fin nEdge → RademacherObs c) × (Fin nEdge → RademacherObs c) ×
          (Fin nEdge → RademacherObs (c * c)))) ×
      (Fin M → Fin R → Fin d × ℕ) → ℝ := fun z ↦
    (d : ℝ) * (nMarg : ℝ) +
      3 * (nEdge : ℝ) * (d : ℝ) * ∑ m : Fin M, ∑ r : Fin R, (min K (z.2 m r).2 : ℝ)
  have hpt_le : ∀ z, (fastMSTTotalSamples d c α ε δ z : ℝ) ≤ rhs z := fun z ↦ by
    rw [fastMSTTotalSamples_def, fastMSTEdgeQueries_def]
    dsimp only
    push_cast
    have hmin_le : ((min (d * (d - 1) / 2)
        (∑ m : Fin M, ∑ r : Fin R,
          (thresholdGraph (fastMSTRawEdgeMI d c α nEdge z.1.2)
            (((m.1 + 1 : ℕ) : ℝ) * ε')).bfsQueueEdgeChecksLoop
            (fun _ ↦ false) (min K (z.2 m r).2) [(z.2 m r).1] {(z.2 m r).1}) : ℕ) : ℝ) ≤
        (d : ℝ) * ∑ m : Fin M, ∑ r : Fin R, (min K (z.2 m r).2 : ℝ) := by
      have h1 : (min (d * (d - 1) / 2)
          (∑ m : Fin M, ∑ r : Fin R,
            (thresholdGraph (fastMSTRawEdgeMI d c α nEdge z.1.2)
              (((m.1 + 1 : ℕ) : ℝ) * ε')).bfsQueueEdgeChecksLoop
              (fun _ ↦ false) (min K (z.2 m r).2) [(z.2 m r).1] {(z.2 m r).1}) : ℕ) ≤
          ∑ m : Fin M, ∑ r : Fin R,
            (min K (z.2 m r).2) * (d - 1) := by
        refine (min_le_right _ _).trans (Finset.sum_le_sum fun m _ ↦
          Finset.sum_le_sum fun r _ ↦ ?_)
        simpa [Fintype.card_fin] using bfsQueueEdgeChecksLoop_le_mul
          (thresholdGraph (fastMSTRawEdgeMI d c α nEdge z.1.2) (((m.1 + 1 : ℕ) : ℝ) * ε'))
          (min K (z.2 m r).2) [(z.2 m r).1] {(z.2 m r).1}
      have h2 : ∑ m : Fin M, ∑ r : Fin R, (min K (z.2 m r).2) * (d - 1) ≤
          ∑ m : Fin M, ∑ r : Fin R, (min K (z.2 m r).2) * d :=
        Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun r _ ↦
          Nat.mul_le_mul_left _ (Nat.sub_le d 1)
      have h3 : ((∑ m : Fin M, ∑ r : Fin R, (min K (z.2 m r).2) * d : ℕ) : ℝ) =
          (d : ℝ) * ∑ m : Fin M, ∑ r : Fin R, (min K (z.2 m r).2 : ℝ) := by
        push_cast
        simp_rw [← Finset.sum_mul]
        ring
      exact (Nat.cast_le.mpr (h1.trans h2)).trans_eq h3
    dsimp [rhs]
    push_cast at hmin_le
    rw [mul_assoc (3 * (nEdge : ℝ))]
    gcongr
    convert hmin_le
  have hint_lhs : Integrable (fun z ↦ (fastMSTTotalSamples d c α ε δ z : ℝ)) μ := by
    refine Integrable.of_bound (measurable_of_countable_domain _).aestronglyMeasurable
      ((d * nMarg + 3 * nEdge * (d * (d - 1) / 2) : ℕ) : ℝ) (ae_of_all μ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (Nat.add_le_add_left (Nat.mul_le_mul_left _ (min_le_left _ _)) _)
  have hint_term : ∀ (m : Fin M) (r : Fin R),
      Integrable (fun z ↦ (min K (z.2 m r).2 : ℝ)) μ := fun m r ↦ by
    refine Integrable.of_bound (measurable_of_countable_domain _).aestronglyMeasurable
      (K : ℝ) (ae_of_all μ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    exact min_le_left _ _
  have hint_sum : Integrable (fun z ↦ ∑ m : Fin M, ∑ r : Fin R, (min K (z.2 m r).2 : ℝ)) μ :=
    integrable_finset_sum' _ fun m _ ↦ integrable_finset_sum' _ fun r _ ↦ hint_term m r
  have hint_rhs : Integrable rhs μ :=
    (integrable_const _).add (hint_sum.const_mul _)
  have hterm_eq : ∀ (m : Fin M) (r : Fin R),
      (∫ z, (min K (z.2 m r).2 : ℝ) ∂μ) = ∑ w ∈ Finset.Icc 1 K, (1 : ℝ) / w := fun m r ↦ by
    let ν := ((PMF.uniformFintype (Fin d)).prod crtTailPMF).toMeasure
    have hmp1 : MeasurePreserving Prod.snd μ (fastMSTCRTMeasure d c ε δ) :=
      measurePreserving_snd
    have hmp2 : MeasurePreserving (Function.eval m) (fastMSTCRTMeasure d c ε δ)
        (Measure.pi fun _ : Fin R ↦ ν) := by
      dsimp only [M, R]
      rw [fastMSTCRTMeasure_def]
      exact measurePreserving_eval (fun _ : Fin (fastMSTLevels c ε) ↦
        Measure.pi fun _ : Fin (fastMSTRepeats c ε δ) ↦ ν) m
    have hmp3 : MeasurePreserving (Function.eval r) (Measure.pi fun _ : Fin R ↦ ν) ν := by
      dsimp only [R]
      exact measurePreserving_eval (fun _ : Fin (fastMSTRepeats c ε δ) ↦ ν) r
    have hmp4 : MeasurePreserving Prod.snd ν crtTailPMF.toMeasure :=
      ⟨measurable_snd, map_snd_uniform_prod_crtTailPMF d⟩
    have hmp := hmp4.comp (hmp3.comp (hmp2.comp hmp1))
    have hmeas_proj : Measurable (Prod.snd ∘ Function.eval r ∘ Function.eval m ∘ Prod.snd :
        ((Fin d → (Fin nMarg → RademacherObs c)) ×
          (↥(⊤ : SimpleGraph (Fin d)).edgeFinset →
            (Fin nEdge → RademacherObs c) × (Fin nEdge → RademacherObs c) ×
              (Fin nEdge → RademacherObs (c * c)))) ×
          (Fin (fastMSTLevels c ε) → Fin (fastMSTRepeats c ε δ) → Fin d × ℕ) → ℕ) :=
      measurable_of_countable_domain _
    change (∫ z, (fun w : ℕ ↦ (min K w : ℝ))
      ((Prod.snd ∘ Function.eval r ∘ Function.eval m ∘ Prod.snd) z) ∂μ) = _
    rw [← integral_map hmeas_proj.aemeasurable
      (measurable_of_countable_domain (fun w : ℕ ↦ (min K w : ℝ))).aestronglyMeasurable,
      hmp.map_eq]
    exact integral_min_crtTailPMF K
  have hterm_le : ∀ (m : Fin M) (r : Fin R),
      (∫ z, (min K (z.2 m r).2 : ℝ) ∂μ) ≤ 1 + Real.log K := fun m r ↦ by
    rw [hterm_eq m r]
    rcases Nat.eq_zero_or_pos K with hK0 | hKpos
    · simp [hK0]
    · exact harmonicSum_le_one_add_log hKpos
  have hrhs_eval : (∫ z, rhs z ∂μ) =
      (d : ℝ) * (nMarg : ℝ) +
        3 * (nEdge : ℝ) * (d : ℝ) *
          ∑ m : Fin M, ∑ r : Fin R, ∫ z, (min K (z.2 m r).2 : ℝ) ∂μ := by
    dsimp [rhs]
    rw [integral_add (integrable_const _) (hint_sum.const_mul _), integral_const, smul_eq_mul,
      probReal_univ, one_mul, integral_const_mul,
      integral_finset_sum' _ fun m _ ↦ integrable_finset_sum' _ fun r _ ↦ hint_term m r]
    congr 2
    exact Finset.sum_congr rfl fun m _ ↦
      integral_finset_sum' _ fun r _ ↦ hint_term m r
  have hsum_bound : (∑ m : Fin M, ∑ r : Fin R, ∫ z, (min K (z.2 m r).2 : ℝ) ∂μ) ≤
      (M : ℝ) * (R : ℝ) * (1 + Real.log K) := by
    calc ∑ m : Fin M, ∑ r : Fin R, ∫ z, (min K (z.2 m r).2 : ℝ) ∂μ
        ≤ ∑ _ : Fin M, ∑ _ : Fin R, (1 + Real.log K) :=
          Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun r _ ↦ hterm_le m r
      _ = (M : ℝ) * (R : ℝ) * (1 + Real.log K) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  calc (∫ z, (fastMSTTotalSamples d c α ε δ z : ℝ) ∂μ)
      ≤ ∫ z, rhs z ∂μ := integral_mono hint_lhs hint_rhs hpt_le
    _ = (d : ℝ) * (nMarg : ℝ) +
          3 * (nEdge : ℝ) * (d : ℝ) *
            ∑ m : Fin M, ∑ r : Fin R, ∫ z, (min K (z.2 m r).2 : ℝ) ∂μ := hrhs_eval
    _ ≤ (d : ℝ) * (nMarg : ℝ) +
          3 * (nEdge : ℝ) * (d : ℝ) * ((M : ℝ) * (R : ℝ) * (1 + Real.log K)) := by
          have hnn : 0 ≤ 3 * (nEdge : ℝ) * (d : ℝ) := by positivity
          linarith [mul_le_mul_of_nonneg_left hsum_bound hnn]
    _ = (d : ℝ) * (nMarg : ℝ) +
          3 * (M : ℝ) * (R : ℝ) * (d : ℝ) * (1 + Real.log K) * (nEdge : ℝ) := by ring

private lemma privateEntropySampleCount_le {C₀ : ℕ} (hC₀ : 2 ≤ C₀) (α₀ η₀ θ₀ : ℝ)
    (hα₀ : 0 < α₀) (hα₁ : α₀ < 1) (hη₀ : 0 < η₀) (hη₁ : η₀ ≤ 1 / 2)
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) :
    (privateEntropySampleCount C₀ α₀ η₀ θ₀ : ℝ) ≤
      1024 * (C₀ : ℝ) ^ 2 * (Real.log (2 * (C₀ : ℝ) / η₀)) ^ 2 *
        Real.log (2 * (C₀ : ℝ) / θ₀) / (α₀ ^ 2 * η₀ ^ 2) := by
  rw [privateEntropySampleCount_def]
  have hC_ge : (2 : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hC₀
  have hexp3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hlog_e_ge : 1 ≤ Real.log (2 * (C₀ : ℝ) / η₀) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1)
      (by rw [le_div_iff₀ hη₀]; nlinarith only [hC_ge, hη₀, hη₁, hexp3])
  have hlog_d_ge : 1 ≤ Real.log (2 * (C₀ : ℝ) / θ₀) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1)
      (by rw [le_div_iff₀ hθ₀]; nlinarith only [hC_ge, hθ₀, hθ₁, hexp3])
  have hexp_ge : (3 : ℝ) ≤ Real.exp 1 + 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hden_pos : 0 < α₀ ^ 2 * η₀ ^ 2 := by positivity
  have hden_le : α₀ ^ 2 * η₀ ^ 2 ≤ 1 := by
    have ha2 : α₀ ^ 2 ≤ 1 := by nlinarith only [hα₀, hα₁]
    have he2 : η₀ ^ 2 ≤ 1 := by nlinarith only [hη₀, hη₁]
    nlinarith only [sq_nonneg α₀, sq_nonneg η₀, ha2, he2]
  set X : ℝ := 32 * (Real.exp 1 + 1) ^ 2 * (C₀ : ℝ) ^ 2 *
    (Real.log (2 * (C₀ : ℝ) / η₀)) ^ 2 * Real.log (2 * (C₀ : ℝ) / θ₀) / (α₀ ^ 2 * η₀ ^ 2)
  have hnum_ge : 1 ≤ 32 * (Real.exp 1 + 1) ^ 2 * (C₀ : ℝ) ^ 2 *
      (Real.log (2 * (C₀ : ℝ) / η₀)) ^ 2 * Real.log (2 * (C₀ : ℝ) / θ₀) := by
    have h1 : (1 : ℝ) ≤ (Real.log (2 * (C₀ : ℝ) / η₀)) ^ 2 := by nlinarith only [hlog_e_ge]
    have h2 : (4 : ℝ) ≤ (C₀ : ℝ) ^ 2 := by nlinarith only [hC_ge]
    have h3 : (9 : ℝ) ≤ (Real.exp 1 + 1) ^ 2 := by nlinarith only [hexp_ge]
    have h4 : (1 : ℝ) ≤ 32 * (Real.exp 1 + 1) ^ 2 * (C₀ : ℝ) ^ 2 := by nlinarith only [h2, h3]
    have h5 : (1 : ℝ) ≤ (Real.log (2 * (C₀ : ℝ) / η₀)) ^ 2 * Real.log (2 * (C₀ : ℝ) / θ₀) := by
      nlinarith only [h1, hlog_d_ge]
    nlinarith only [h4, h5]
  have hX_ge : 1 ≤ X := (le_div_iff₀ hden_pos).mpr (by nlinarith only [hden_le, hnum_ge])
  have hceil_le : (Nat.ceil X : ℝ) ≤ 2 * X := by
    have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ X)
    linarith
  have hexp_sq : (Real.exp 1 + 1) ^ 2 ≤ 16 := by nlinarith only [hexp3, hexp_ge]
  have h2X_le : 2 * X ≤
      1024 * (C₀ : ℝ) ^ 2 * (Real.log (2 * (C₀ : ℝ) / η₀)) ^ 2 *
        Real.log (2 * (C₀ : ℝ) / θ₀) / (α₀ ^ 2 * η₀ ^ 2) := by
    have hid : 2 * X =
        64 * (Real.exp 1 + 1) ^ 2 * (C₀ : ℝ) ^ 2 * (Real.log (2 * (C₀ : ℝ) / η₀)) ^ 2 *
          Real.log (2 * (C₀ : ℝ) / θ₀) / (α₀ ^ 2 * η₀ ^ 2) := by
      dsimp [X]; ring
    rw [hid]
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    have hnonneg : 0 ≤ (C₀ : ℝ) ^ 2 * (Real.log (2 * (C₀ : ℝ) / η₀)) ^ 2 *
        Real.log (2 * (C₀ : ℝ) / θ₀) := by positivity
    calc 64 * (Real.exp 1 + 1) ^ 2 * (C₀ : ℝ) ^ 2 *
          (Real.log (2 * (C₀ : ℝ) / η₀)) ^ 2 * Real.log (2 * (C₀ : ℝ) / θ₀)
        = (64 * (Real.exp 1 + 1) ^ 2) *
            ((C₀ : ℝ) ^ 2 * (Real.log (2 * (C₀ : ℝ) / η₀)) ^ 2 *
              Real.log (2 * (C₀ : ℝ) / θ₀)) := by ring
      _ ≤ 1024 *
            ((C₀ : ℝ) ^ 2 * (Real.log (2 * (C₀ : ℝ) / η₀)) ^ 2 *
              Real.log (2 * (C₀ : ℝ) / θ₀)) :=
          mul_le_mul_of_nonneg_right (by linarith) hnonneg
      _ = 1024 * (C₀ : ℝ) ^ 2 * (Real.log (2 * (C₀ : ℝ) / η₀)) ^ 2 *
            Real.log (2 * (C₀ : ℝ) / θ₀) := by ring
  exact hceil_le.trans h2X_le

/-- **Sample complexity bound for Algorithm 1 (`thm:det_joint`)**: for any $d \ge 2$, $c \ge 2$,
$\alpha \in (0, 1)$, $\varepsilon \in (0, 1/2]$, $\delta \in (0, 1)$, and distribution `p` on
`Fin d → Fin c`, the expected number of 1-bit $\alpha$-LDP samples requested by Algorithm 1
satisfies
$$\mathbb{E}[\mathrm{fastMSTTotalSamples}] \le
6 \cdot 10^{13} \cdot \frac{d \, c^4 (1 + \log c)^6 (\log(2c/\varepsilon))^4
(\log(2cd/\delta))^2}{\alpha^2 \varepsilon^5},$$
scaling linearly in $d$ and as
$O_c(\frac{d \log^2(d/\delta) \log^4(1/\varepsilon)}{\alpha^2 \varepsilon^5})$. -/
theorem fastMST_expected_samples_bound {d c : ℕ} (hd : 2 ≤ d) (hc : 2 ≤ c) {α ε δ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {p : (Fin d → Fin c) → ℝ} (hp : IsProbDist p) :
    (∫ z, (fastMSTTotalSamples d c α ε δ z : ℝ) ∂fastMSTMeasure α ε δ hp) ≤
      6 * (10 : ℝ) ^ 13 * (d : ℝ) * (c : ℝ) ^ 4 * (1 + Real.log c) ^ 6 *
        (Real.log (2 * (c : ℝ) / ε)) ^ 4 * (Real.log (2 * (c : ℝ) * (d : ℝ) / δ)) ^ 2 /
        (α ^ 2 * ε ^ 5) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨hε'_pos, hε'_le, _, hδ'_pos, hδ'_lt, hM_pos, _, _, _, _⟩ :=
    fastMSTParams_props hd hc hε₀ hε₁ hδ₀ hδ₁
  set ε' := fastMSTInnerEps c ε
  set δ' := fastMSTInnerDelta δ
  set M := fastMSTLevels c ε
  set K := fastMSTBfsCap c ε
  set R := fastMSTRepeats c ε δ
  set nMarg := fastMSTMargSamples d c α ε δ
  set nEdge := fastMSTEdgeBatchSamples d c α ε δ
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hc_ge : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogc_gt : (1 / 2 : ℝ) < Real.log c :=
    hlog2.trans_le (Real.log_le_log (by norm_num) hc_ge)
  have h1logc_ge : (1 : ℝ) ≤ 1 + Real.log c := by linarith
  have hlogc_le_c : Real.log c ≤ (c : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (c : ℝ))]
  have h1logc_le_2c : 1 + Real.log c ≤ 2 * (c : ℝ) := by linarith
  set Lε := Real.log (2 * (c : ℝ) / ε)
  set Lδ := Real.log (2 * (c : ℝ) * (d : ℝ) / δ)
  have hexp3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hLε_ge : 1 ≤ Lε := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1)
      (by rw [le_div_iff₀ hε₀]; nlinarith only [hc_ge, hε₀, hε₁, hexp3])
  have hLδ_ge : 1 ≤ Lδ := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1)
      (by rw [le_div_iff₀ hδ₀]; nlinarith only [hc_ge, hd_ge, hδ₀, hδ₁, hexp3])
  have hnMarg_le : (nMarg : ℝ) ≤
      1280000 * (c : ℝ) ^ 2 * (1 + Real.log c) ^ 2 * Lε ^ 2 * Lδ / (α ^ 2 * ε ^ 2) := by
    dsimp [nMarg]
    rw [fastMSTMargSamples_def]
    have hδ'_div_lt : δ' / (d : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have h1 := privateEntropySampleCount_le hc α ε' (δ' / (d : ℝ)) hα₀ hα₁ hε'_pos hε'_le
      (div_pos hδ'_pos (by positivity)) hδ'_div_lt
    have hlog_e : Real.log (2 * (c : ℝ) / ε') ≤ 4 * Lε := by
      have harg : 2 * (c : ℝ) / ε' ≤ (2 * (c : ℝ) / ε) ^ 4 := by
        have hid : 2 * (c : ℝ) / ε' = 10 * (c : ℝ) * (1 + Real.log c) / ε := by
          dsimp [ε']; rw [fastMSTInnerEps_def]; field_simp; ring
        rw [hid, div_pow]
        have hε_pow : ε ^ 4 ≤ ε := by
          have h2 : ε ^ 2 ≤ ε := by nlinarith only [hε₀, hε₁]
          have h3 : ε ^ 3 ≤ ε := by nlinarith only [hε₀, hε₁, h2]
          nlinarith only [hε₀, hε₁, h3]
        refine div_le_div₀ (by positivity) ?_ (by positivity) hε_pow
        have hc2_ge : (4 : ℝ) ≤ (c : ℝ) ^ 2 := by nlinarith only [hc_ge]
        calc 10 * (c : ℝ) * (1 + Real.log c)
            ≤ 10 * (c : ℝ) * (2 * (c : ℝ)) := by gcongr
          _ = 20 * (c : ℝ) ^ 2 := by ring
          _ ≤ 16 * (c : ℝ) ^ 4 := by nlinarith only [hc2_ge]
          _ = (2 * (c : ℝ)) ^ 4 := by ring
      have h2 := Real.log_le_log (div_pos (by positivity) hε'_pos) harg
      rwa [Real.log_pow] at h2
    have hlog_d : Real.log (2 * (c : ℝ) / (δ' / (d : ℝ))) ≤ 2 * Lδ := by
      have harg : 2 * (c : ℝ) / (δ' / (d : ℝ)) ≤ (2 * (c : ℝ) * (d : ℝ) / δ) ^ 2 := by
        have hid : 2 * (c : ℝ) / (δ' / (d : ℝ)) = 6 * (c : ℝ) * (d : ℝ) / δ := by
          dsimp [δ']; rw [fastMSTInnerDelta_def]; field_simp; ring
        rw [hid, div_pow]
        have hδ_sq : δ ^ 2 ≤ δ := by nlinarith only [hδ₀, hδ₁]
        refine div_le_div₀ (by positivity) ?_ (by positivity) hδ_sq
        have hcd : (4 : ℝ) ≤ (c : ℝ) * (d : ℝ) := by nlinarith only [hc_ge, hd_ge]
        nlinarith only [hcd]
      have h2 := Real.log_le_log (div_pos (by positivity) (div_pos hδ'_pos (by positivity))) harg
      rwa [Real.log_pow] at h2
    have hden_eq : α ^ 2 * ε' ^ 2 = α ^ 2 * ε ^ 2 / (25 * (1 + Real.log c) ^ 2) := by
      dsimp [ε']; rw [fastMSTInnerEps_def]; field_simp; ring
    rw [hden_eq, div_div_eq_mul_div] at h1
    refine h1.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have hnn1 : 0 ≤ Real.log (2 * (c : ℝ) / ε') :=
      Real.log_nonneg (by rw [one_le_div hε'_pos]; nlinarith only [hc_ge, hε'_pos, hε'_le])
    have hnn2 : 0 ≤ Real.log (2 * (c : ℝ) / (δ' / (d : ℝ))) :=
      Real.log_nonneg (by
        rw [one_le_div (div_pos hδ'_pos (by positivity)), div_le_iff₀ (by positivity)]
        nlinarith only [hc_ge, hd_ge, hδ'_lt])
    calc 1024 * (c : ℝ) ^ 2 * (Real.log (2 * (c : ℝ) / ε')) ^ 2 *
          Real.log (2 * (c : ℝ) / (δ' / (d : ℝ))) * (25 * (1 + Real.log c) ^ 2)
        ≤ 1024 * (c : ℝ) ^ 2 * (4 * Lε) ^ 2 * (2 * Lδ) * (25 * (1 + Real.log c) ^ 2) := by
          gcongr
      _ = 819200 * (c : ℝ) ^ 2 * (1 + Real.log c) ^ 2 * Lε ^ 2 * Lδ := by ring
      _ ≤ 1280000 * (c : ℝ) ^ 2 * (1 + Real.log c) ^ 2 * Lε ^ 2 * Lδ := by
          gcongr; norm_num
  have hE_pos : 0 < d * (d - 1) / 2 := by
    have hd1 : 1 ≤ d - 1 := by omega
    have hmul : 2 ≤ d * (d - 1) := by nlinarith only [hd, hd1]
    omega
  have hE_le_d2 : ((d * (d - 1) / 2 : ℕ) : ℝ) ≤ (d : ℝ) ^ 2 := by
    have h1 : d * (d - 1) / 2 ≤ d * d :=
      (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left d (Nat.sub_le d 1))
    exact_mod_cast (by simpa [sq] using h1 : d * (d - 1) / 2 ≤ d ^ 2)
  have hnEdge_le : (nEdge : ℝ) ≤
      122880000 * (c : ℝ) ^ 4 * (1 + Real.log c) ^ 2 * Lε ^ 2 * Lδ / (α ^ 2 * ε ^ 2) := by
    dsimp [nEdge]
    rw [fastMSTEdgeBatchSamples_def, privateMISampleCountPerBatch_def]
    have hc2 : 2 ≤ c * c := by nlinarith only [hc]
    have hE_ge1 : (1 : ℝ) ≤ ((d * (d - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hE_pos
    have hδ'_edge_lt : δ' / ((d * (d - 1) / 2 : ℕ) : ℝ) / 3 < 1 := by
      rw [div_lt_one (by norm_num), div_lt_iff₀ (by positivity)]
      nlinarith only [hδ'_lt, hE_ge1]
    have h1 := privateEntropySampleCount_le hc2 α (ε' / 2 / 3)
      (δ' / ((d * (d - 1) / 2 : ℕ) : ℝ) / 3) hα₀ hα₁ (by positivity)
      (by linarith) (div_pos (div_pos hδ'_pos (by positivity)) (by norm_num)) hδ'_edge_lt
    have hlog_e : Real.log (2 * ((c * c : ℕ) : ℝ) / (ε' / 2 / 3)) ≤ 5 * Lε := by
      have harg : 2 * ((c * c : ℕ) : ℝ) / (ε' / 2 / 3) ≤ (2 * (c : ℝ) / ε) ^ 5 := by
        have hid : 2 * ((c * c : ℕ) : ℝ) / (ε' / 2 / 3) =
            60 * (c : ℝ) ^ 2 * (1 + Real.log c) / ε := by
          dsimp [ε']; rw [fastMSTInnerEps_def]; push_cast; field_simp; ring
        rw [hid, div_pow]
        have hε_pow : ε ^ 5 ≤ ε := by
          have h2 : ε ^ 2 ≤ ε := by nlinarith only [hε₀, hε₁]
          have h3 : ε ^ 3 ≤ ε := by nlinarith only [hε₀, hε₁, h2]
          have h4 : ε ^ 4 ≤ ε := by nlinarith only [hε₀, hε₁, h3]
          nlinarith only [hε₀, hε₁, h4]
        refine div_le_div₀ (by positivity) ?_ (by positivity) hε_pow
        have hc2_ge : (120 : ℝ) ≤ 32 * (c : ℝ) ^ 2 := by nlinarith only [hc_ge]
        have hc3_nn : (0 : ℝ) ≤ (c : ℝ) ^ 3 := by positivity
        calc 60 * (c : ℝ) ^ 2 * (1 + Real.log c)
            ≤ 60 * (c : ℝ) ^ 2 * (2 * (c : ℝ)) := by gcongr
          _ = (c : ℝ) ^ 3 * 120 := by ring
          _ ≤ (c : ℝ) ^ 3 * (32 * (c : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hc2_ge hc3_nn
          _ = (2 * (c : ℝ)) ^ 5 := by ring
      have h2 := Real.log_le_log (div_pos (by positivity) (by positivity)) harg
      rwa [Real.log_pow] at h2
    have hlog_d : Real.log (2 * ((c * c : ℕ) : ℝ) /
        (δ' / ((d * (d - 1) / 2 : ℕ) : ℝ) / 3)) ≤ 3 * Lδ := by
      have harg : 2 * ((c * c : ℕ) : ℝ) /
          (δ' / ((d * (d - 1) / 2 : ℕ) : ℝ) / 3) ≤ (2 * (c : ℝ) * (d : ℝ) / δ) ^ 3 := by
        have hid : 2 * ((c * c : ℕ) : ℝ) /
            (δ' / ((d * (d - 1) / 2 : ℕ) : ℝ) / 3) =
            18 * (c : ℝ) ^ 2 * ((d * (d - 1) / 2 : ℕ) : ℝ) / δ := by
          dsimp [δ']; rw [fastMSTInnerDelta_def]; push_cast; field_simp; ring
        rw [hid, div_pow]
        have hδ_pow : δ ^ 3 ≤ δ := by
          have h2 : δ ^ 2 ≤ δ := by nlinarith only [hδ₀, hδ₁]
          nlinarith only [hδ₀, hδ₁, h2]
        refine div_le_div₀ (by positivity) ?_ (by positivity) hδ_pow
        have hcd : (4 : ℝ) ≤ (c : ℝ) * (d : ℝ) := by nlinarith only [hc_ge, hd_ge]
        have hcd8 : (18 : ℝ) ≤ 8 * ((c : ℝ) * (d : ℝ)) := by linarith
        have hcd2_nn : (0 : ℝ) ≤ (c : ℝ) ^ 2 * (d : ℝ) ^ 2 := by positivity
        calc 18 * (c : ℝ) ^ 2 * ((d * (d - 1) / 2 : ℕ) : ℝ)
            ≤ 18 * (c : ℝ) ^ 2 * (d : ℝ) ^ 2 := by gcongr
          _ = 18 * ((c : ℝ) ^ 2 * (d : ℝ) ^ 2) := by ring
          _ ≤ 8 * ((c : ℝ) * (d : ℝ)) * ((c : ℝ) ^ 2 * (d : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hcd8 hcd2_nn
          _ = (2 * (c : ℝ) * (d : ℝ)) ^ 3 := by ring
      have h2 := Real.log_le_log
        (div_pos (by positivity) (div_pos (div_pos hδ'_pos (by positivity)) (by norm_num))) harg
      rwa [Real.log_pow] at h2
    have hden_eq : α ^ 2 * (ε' / 2 / 3) ^ 2 =
        α ^ 2 * ε ^ 2 / (900 * (1 + Real.log c) ^ 2) := by
      dsimp [ε']; rw [fastMSTInnerEps_def]; field_simp; ring
    rw [hden_eq, div_div_eq_mul_div] at h1
    refine h1.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have hnn1 : 0 ≤ Real.log (2 * ((c * c : ℕ) : ℝ) / (ε' / 2 / 3)) :=
      Real.log_nonneg (by
        rw [one_le_div (by positivity)]
        push_cast; nlinarith only [hc_ge, hε'_pos, hε'_le])
    have hnn2 : 0 ≤ Real.log (2 * ((c * c : ℕ) : ℝ) /
        (δ' / ((d * (d - 1) / 2 : ℕ) : ℝ) / 3)) :=
      Real.log_nonneg (by
        rw [one_le_div (div_pos (div_pos hδ'_pos (by positivity)) (by norm_num))]
        have hδ_le : δ' / ((d * (d - 1) / 2 : ℕ) : ℝ) / 3 ≤ 1 := hδ'_edge_lt.le
        push_cast; nlinarith only [hc_ge, hδ_le])
    have hc_sq : ((c * c : ℕ) : ℝ) = (c : ℝ) ^ 2 := by push_cast; ring
    rw [hc_sq] at hnn1 hnn2 hlog_e hlog_d ⊢
    calc 1024 * ((c : ℝ) ^ 2) ^ 2 *
          (Real.log (2 * (c : ℝ) ^ 2 / (ε' / 2 / 3))) ^ 2 *
          Real.log (2 * (c : ℝ) ^ 2 / (δ' / ((d * (d - 1) / 2 : ℕ) : ℝ) / 3)) *
          (900 * (1 + Real.log c) ^ 2)
        ≤ 1024 * ((c : ℝ) ^ 2) ^ 2 * (5 * Lε) ^ 2 * (3 * Lδ) *
            (900 * (1 + Real.log c) ^ 2) := by gcongr
      _ = 69120000 * (c : ℝ) ^ 4 * (1 + Real.log c) ^ 2 * Lε ^ 2 * Lδ := by ring
      _ ≤ 122880000 * (c : ℝ) ^ 4 * (1 + Real.log c) ^ 2 * Lε ^ 2 * Lδ := by
          gcongr; norm_num
  have hM_le : (M : ℝ) ≤ 20 * Real.log c * (1 + Real.log c) / ε := by
    have h1 : 1 ≤ 2 * Real.log c / ε' := by rw [le_div_iff₀ hε'_pos]; linarith
    have hceil : (M : ℝ) ≤ 2 * (2 * Real.log c / ε') := by
      dsimp [M]; rw [fastMSTLevels_def]
      have hlt : (Nat.ceil (2 * Real.log c / ε') : ℝ) < 2 * Real.log c / ε' + 1 :=
        Nat.ceil_lt_add_one (by linarith : 0 ≤ 2 * Real.log c / ε')
      linarith
    have hid : 2 * (2 * Real.log c / ε') = 20 * Real.log c * (1 + Real.log c) / ε := by
      dsimp [ε']; rw [fastMSTInnerEps_def]; field_simp; ring
    linarith
  have hM_le_c2 : (M : ℝ) ≤ 40 * (c : ℝ) ^ 2 / ε := by
    refine hM_le.trans (div_le_div_of_nonneg_right ?_ hε₀.le)
    have h2c_nn : 0 ≤ 2 * (c : ℝ) := by positivity
    have h1log_nn : 0 ≤ 1 + Real.log c := by linarith
    calc 20 * Real.log c * (1 + Real.log c)
        ≤ 20 * (c : ℝ) * (2 * (c : ℝ)) := by gcongr
      _ = 40 * (c : ℝ) ^ 2 := by ring
  have hR_le : (R : ℝ) ≤ 200 * (1 + Real.log c) ^ 2 * (4 * Lε + 4 * Lδ) / ε ^ 2 := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
    have harg1 : 4 ≤ 2 * ((M : ℝ) + 1) / δ' := by rw [le_div_iff₀ hδ'_pos]; linarith
    have hlogR_ge : 1 ≤ Real.log (2 * ((M : ℝ) + 1) / δ') := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (2 * ((M : ℝ) + 1) / δ') :=
            Real.log_le_log (Real.exp_pos 1) (by linarith [hexp3, harg1])
    have hdiv_ge : 1 ≤ Real.log (2 * ((M : ℝ) + 1) / δ') / ε' ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε'_pos)]
      have hε'2 : ε' ^ 2 ≤ 1 := by nlinarith only [hε'_pos, hε'_le]
      nlinarith only [hε'2, hlogR_ge]
    have hceil : (R : ℝ) ≤ 2 * (Real.log (2 * ((M : ℝ) + 1) / δ') / ε' ^ 2) := by
      dsimp [R]; rw [fastMSTRepeats_def]
      have hlt : (Nat.ceil (Real.log (2 * ((M : ℝ) + 1) / δ') / ε' ^ 2) : ℝ) <
          Real.log (2 * ((M : ℝ) + 1) / δ') / ε' ^ 2 + 1 :=
        Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.log (2 * ((M : ℝ) + 1) / δ') / ε' ^ 2)
      linarith
    have hlogR_le : Real.log (2 * ((M : ℝ) + 1) / δ') ≤ 4 * Lε + 4 * Lδ := by
      have harg_le : 2 * ((M : ℝ) + 1) / δ' ≤
          (2 * (c : ℝ) / ε) ^ 4 * (2 * (c : ℝ) * (d : ℝ) / δ) ^ 4 := by
        have hM_plus : (M : ℝ) + 1 ≤ 41 * (c : ℝ) ^ 2 / ε := by
          have h1e : 1 ≤ (c : ℝ) ^ 2 / ε := by
            rw [le_div_iff₀ hε₀]; nlinarith only [hc_ge, hε₀, hε₁]
          rw [mul_div_assoc] at hM_le_c2 ⊢
          linarith
        have hnum : 2 * ((M : ℝ) + 1) / δ' ≤ 246 * (c : ℝ) ^ 2 / (ε * δ) := by
          have hid : 2 * (41 * (c : ℝ) ^ 2 / ε) / δ' = 246 * (c : ℝ) ^ 2 / (ε * δ) := by
            dsimp [δ']; rw [fastMSTInnerDelta_def]; field_simp; ring
          rw [← hid]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hM_plus (by norm_num)) hδ'_pos.le
        refine hnum.trans ?_
        rw [div_pow, div_pow, div_mul_div_comm]
        have he3 : ε ^ 3 ≤ 1 := by
          have he2 : ε ^ 2 ≤ 1 := by nlinarith only [hε₀, hε₁]
          nlinarith only [hε₀, hε₁, he2]
        have hd3 : δ ^ 3 ≤ 1 := by
          have hd2 : δ ^ 2 ≤ 1 := by nlinarith only [hδ₀, hδ₁]
          nlinarith only [hδ₀, hδ₁, hd2]
        have he3_nn : 0 ≤ ε ^ 3 := by positivity
        have hmul : ε ^ 3 * δ ^ 3 ≤ 1 := by nlinarith only [he3_nn, he3, hd3]
        have hden4 : ε ^ 4 * δ ^ 4 ≤ ε * δ := by
          calc ε ^ 4 * δ ^ 4 = (ε * δ) * (ε ^ 3 * δ ^ 3) := by ring
            _ ≤ (ε * δ) * 1 := mul_le_mul_of_nonneg_left hmul (by positivity)
            _ = ε * δ := by ring
        refine div_le_div₀ (by positivity) ?_ (by positivity) hden4
        have hc6 : (64 : ℝ) ≤ (c : ℝ) ^ 6 := by
          have hc2 : (4 : ℝ) ≤ (c : ℝ) ^ 2 := by nlinarith only [hc_ge]
          calc (64 : ℝ) = 4 * 4 * 4 := by norm_num
            _ ≤ (c : ℝ) ^ 2 * (c : ℝ) ^ 2 * (c : ℝ) ^ 2 := by gcongr
            _ = (c : ℝ) ^ 6 := by ring
        have hd4 : (16 : ℝ) ≤ (d : ℝ) ^ 4 := by
          have hd2 : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hd_ge]
          nlinarith only [hd2]
        have hc2_nn : (0 : ℝ) ≤ (c : ℝ) ^ 2 := sq_nonneg _
        calc 246 * (c : ℝ) ^ 2
            ≤ 256 * (c : ℝ) ^ 2 * 64 * 16 := by linarith
          _ ≤ 256 * (c : ℝ) ^ 2 * (c : ℝ) ^ 6 * (d : ℝ) ^ 4 := by gcongr
          _ = (2 * (c : ℝ)) ^ 4 * (2 * (c : ℝ) * (d : ℝ)) ^ 4 := by ring
      have h2 := Real.log_le_log (by positivity) harg_le
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h2
      exact h2
    have hden_eq : ε' ^ 2 = ε ^ 2 / (25 * (1 + Real.log c) ^ 2) := by
      dsimp [ε']; rw [fastMSTInnerEps_def]; field_simp; ring
    rw [hden_eq, div_div_eq_mul_div, ← mul_div_assoc] at hceil
    have hR_num : 2 * (Real.log (2 * ((M : ℝ) + 1) / δ') * (25 * (1 + Real.log c) ^ 2)) ≤
        200 * (1 + Real.log c) ^ 2 * (4 * Lε + 4 * Lδ) := by
      have h25 : 0 ≤ 2 * (25 * (1 + Real.log c) ^ 2) := by positivity
      have h4L : 0 ≤ 4 * Lε + 4 * Lδ := by positivity
      calc 2 * (Real.log (2 * ((M : ℝ) + 1) / δ') * (25 * (1 + Real.log c) ^ 2))
          = 2 * (25 * (1 + Real.log c) ^ 2) * Real.log (2 * ((M : ℝ) + 1) / δ') := by ring
        _ ≤ 2 * (25 * (1 + Real.log c) ^ 2) * (4 * Lε + 4 * Lδ) :=
            mul_le_mul_of_nonneg_left hlogR_le h25
        _ = 50 * (1 + Real.log c) ^ 2 * (4 * Lε + 4 * Lδ) := by ring
        _ ≤ 200 * (1 + Real.log c) ^ 2 * (4 * Lε + 4 * Lδ) := by gcongr; norm_num
    exact hceil.trans (div_le_div_of_nonneg_right hR_num (sq_nonneg ε))
  have hK_le : 1 + Real.log K ≤ 5 * Lε := by
    dsimp [K]
    rw [fastMSTBfsCap_def]
    rcases Nat.eq_zero_or_pos (Nat.floor (2 / ε')) with hK0 | hKpos
    · rw [hK0]; simp; linarith
    · have hK_le_2 : (Nat.floor (2 / ε') : ℝ) ≤ 2 / ε' :=
        Nat.floor_le (div_nonneg (by norm_num) hε'_pos.le)
      have h2_le : 2 / ε' ≤ (2 * (c : ℝ) / ε) ^ 4 := by
        have hid : 2 / ε' = 10 * (1 + Real.log c) / ε := by
          dsimp [ε']; rw [fastMSTInnerEps_def]; field_simp; ring
        rw [hid, div_pow]
        have he4 : ε ^ 4 ≤ ε := by
          have he2 : ε ^ 2 ≤ ε := by nlinarith only [hε₀, hε₁]
          have he3 : ε ^ 3 ≤ ε := by nlinarith only [hε₀, hε₁, he2]
          nlinarith only [hε₀, hε₁, he3]
        refine div_le_div₀ (by positivity) ?_ (by positivity) he4
        have hc3 : (8 : ℝ) ≤ (c : ℝ) ^ 3 := by
          have hc2 : (4 : ℝ) ≤ (c : ℝ) ^ 2 := by nlinarith only [hc_ge]
          nlinarith only [hc_ge, hc2]
        have hc_nn : (0 : ℝ) ≤ (c : ℝ) := by positivity
        calc 10 * (1 + Real.log c)
            ≤ 10 * (2 * (c : ℝ)) := by gcongr
          _ = 20 * (c : ℝ) := by ring
          _ ≤ 16 * (c : ℝ) * 8 := by linarith
          _ ≤ 16 * (c : ℝ) * (c : ℝ) ^ 3 := by gcongr
          _ = (2 * (c : ℝ)) ^ 4 := by ring
      have hlogK := Real.log_le_log (Nat.cast_pos.mpr hKpos) (hK_le_2.trans h2_le)
      rw [Real.log_pow] at hlogK
      linarith
  have hsum_L : 4 * Lε + 4 * Lδ ≤ 8 * Lε * Lδ := by nlinarith only [hLε_ge, hLδ_ge]
  have hexp := fastMST_expected_samples_le α ε δ hp
  change (∫ z, (fastMSTTotalSamples d c α ε δ z : ℝ) ∂fastMSTMeasure α ε δ hp) ≤
    (d : ℝ) * (nMarg : ℝ) +
      3 * (M : ℝ) * (R : ℝ) * (d : ℝ) * (1 + Real.log K) * (nEdge : ℝ) at hexp
  have hterm1 : (d : ℝ) * (nMarg : ℝ) ≤
      1280000 * (d : ℝ) * (c : ℝ) ^ 4 * (1 + Real.log c) ^ 6 * Lε ^ 4 * Lδ ^ 2 /
        (α ^ 2 * ε ^ 5) := by
    have h1 := mul_le_mul_of_nonneg_left hnMarg_le (by positivity : 0 ≤ (d : ℝ))
    refine h1.trans ?_
    rw [mul_div_assoc']
    refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · have hc24 : (c : ℝ) ^ 2 ≤ (c : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have hlog26 : (1 + Real.log c) ^ 2 ≤ (1 + Real.log c) ^ 6 :=
        pow_le_pow_right₀ h1logc_ge (by norm_num)
      have hLε24 : Lε ^ 2 ≤ Lε ^ 4 := pow_le_pow_right₀ hLε_ge (by norm_num)
      have hLδ12 : Lδ ≤ Lδ ^ 2 := by nlinarith only [hLδ_ge]
      calc (d : ℝ) * (1280000 * (c : ℝ) ^ 2 * (1 + Real.log c) ^ 2 * Lε ^ 2 * Lδ)
          = 1280000 * (d : ℝ) * (c : ℝ) ^ 2 * (1 + Real.log c) ^ 2 * Lε ^ 2 * Lδ := by ring
        _ ≤ 1280000 * (d : ℝ) * (c : ℝ) ^ 4 * (1 + Real.log c) ^ 6 * Lε ^ 4 * Lδ ^ 2 := by
            gcongr
    · have hε25 : α ^ 2 * ε ^ 5 ≤ α ^ 2 * ε ^ 2 := by
        have h1 : ε ^ 5 ≤ ε ^ 2 := pow_le_pow_of_le_one hε₀.le (by linarith) (by norm_num)
        exact mul_le_mul_of_nonneg_left h1 (sq_nonneg α)
      exact hε25
  have hM_le_20 : (M : ℝ) ≤ 20 * (1 + Real.log c) ^ 2 / ε := by
    refine hM_le.trans (div_le_div_of_nonneg_right ?_ hε₀.le)
    nlinarith only [hlogc_gt, h1logc_ge]
  have hR_le' : (R : ℝ) ≤ 1600 * (1 + Real.log c) ^ 2 * Lε * Lδ / ε ^ 2 := by
    refine hR_le.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg ε))
    calc 200 * (1 + Real.log c) ^ 2 * (4 * Lε + 4 * Lδ)
        ≤ 200 * (1 + Real.log c) ^ 2 * (8 * Lε * Lδ) := by gcongr
      _ = 1600 * (1 + Real.log c) ^ 2 * Lε * Lδ := by ring
  have hterm2 : 3 * (M : ℝ) * (R : ℝ) * (d : ℝ) * (1 + Real.log K) * (nEdge : ℝ) ≤
      58982400000000 * (d : ℝ) * (c : ℝ) ^ 4 * (1 + Real.log c) ^ 6 * Lε ^ 4 * Lδ ^ 2 /
        (α ^ 2 * ε ^ 5) := by
    have hprod : 3 * (M : ℝ) * (R : ℝ) * (d : ℝ) * (1 + Real.log K) * (nEdge : ℝ) ≤
        3 * (20 * (1 + Real.log c) ^ 2 / ε) *
          (1600 * (1 + Real.log c) ^ 2 * Lε * Lδ / ε ^ 2) * (d : ℝ) * (5 * Lε) *
          (122880000 * (c : ℝ) ^ 4 * (1 + Real.log c) ^ 2 * Lε ^ 2 * Lδ / (α ^ 2 * ε ^ 2)) := by
      have hM_nn : 0 ≤ (M : ℝ) := Nat.cast_nonneg _
      have hR_nn : 0 ≤ (R : ℝ) := Nat.cast_nonneg _
      have hnE_nn : 0 ≤ (nEdge : ℝ) := Nat.cast_nonneg _
      have hK_nn : 0 ≤ 1 + Real.log K := by
        dsimp [K]; rw [fastMSTBfsCap_def]
        rcases Nat.eq_zero_or_pos (Nat.floor (2 / ε')) with hK0 | hKpos
        · rw [hK0]; simp
        · exact add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hKpos))
      gcongr
    refine hprod.trans_eq ?_
    field_simp [hε₀.ne', hα₀.ne']
    ring
  have htot_const : (1280000 : ℝ) + 58982400000000 ≤ 6 * (10 : ℝ) ^ 13 := by norm_num
  calc (∫ z, (fastMSTTotalSamples d c α ε δ z : ℝ) ∂fastMSTMeasure α ε δ hp)
      ≤ (d : ℝ) * (nMarg : ℝ) +
          3 * (M : ℝ) * (R : ℝ) * (d : ℝ) * (1 + Real.log K) * (nEdge : ℝ) := hexp
    _ ≤ 1280000 * (d : ℝ) * (c : ℝ) ^ 4 * (1 + Real.log c) ^ 6 * Lε ^ 4 * Lδ ^ 2 /
          (α ^ 2 * ε ^ 5) +
        58982400000000 * (d : ℝ) * (c : ℝ) ^ 4 * (1 + Real.log c) ^ 6 * Lε ^ 4 * Lδ ^ 2 /
          (α ^ 2 * ε ^ 5) := add_le_add hterm1 hterm2
    _ = ((1280000 : ℝ) + 58982400000000) * (d : ℝ) * (c : ℝ) ^ 4 * (1 + Real.log c) ^ 6 *
          Lε ^ 4 * Lδ ^ 2 / (α ^ 2 * ε ^ 5) := by ring
    _ ≤ 6 * (10 : ℝ) ^ 13 * (d : ℝ) * (c : ℝ) ^ 4 * (1 + Real.log c) ^ 6 * Lε ^ 4 * Lδ ^ 2 /
          (α ^ 2 * ε ^ 5) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hnn : 0 ≤ (d : ℝ) * (c : ℝ) ^ 4 * (1 + Real.log c) ^ 6 * Lε ^ 4 * Lδ ^ 2 := by
            positivity
          calc ((1280000 : ℝ) + 58982400000000) * (d : ℝ) * (c : ℝ) ^ 4 * (1 + Real.log c) ^ 6 *
                Lε ^ 4 * Lδ ^ 2
              = ((1280000 : ℝ) + 58982400000000) *
                  ((d : ℝ) * (c : ℝ) ^ 4 * (1 + Real.log c) ^ 6 * Lε ^ 4 * Lδ ^ 2) := by ring
            _ ≤ 6 * (10 : ℝ) ^ 13 *
                  ((d : ℝ) * (c : ℝ) ^ 4 * (1 + Real.log c) ^ 6 * Lε ^ 4 * Lδ ^ 2) :=
                mul_le_mul_of_nonneg_right htot_const hnn
            _ = 6 * (10 : ℝ) ^ 13 * (d : ℝ) * (c : ℝ) ^ 4 * (1 + Real.log c) ^ 6 * Lε ^ 4 *
                  Lδ ^ 2 := by ring

end SampleComplexity

end Papers.arxiv_2305_07751
