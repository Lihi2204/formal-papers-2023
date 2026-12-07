module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marina Costantini, Giovanni Neglia,
   Thrasyvoulos Spyropoulos, "FedDec: Peer-to-peer Aided Federated Learning", arXiv:2306.06715
   (v1), https://arxiv.org/abs/2306.06715v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Papers.arxiv_2306_06715.StochasticAnalysis

import Mathlib.MeasureTheory.Function.L2Space
import Papers.arxiv_2306_06715.ConsensusContraction

/-!
# Local Convergence Lemmas for FedDec

Formalizes Lemmas 1–3 (`versions/arxiv/4_analysis.tex` and `versions/arxiv/8_A2_proofs.tex`) of
`arXiv:2306.06715v1`:
1. `bound_avg_to_optim`: one-step progress of the expected
   squared optimality gap $\mathbb{E}\|\overline{\mathbf{x}}^{t+1} - \mathbf{z}^*\|^2$.
2. `bound_local_to_avg_z` and `bound_local_to_avg_x`:
   $O(\eta_t^2 \alpha H n G^2)$ consensus drift bounds between server synchronization rounds.
3. `difference_averages`: server-sampling discrepancy bound
   $\mathbb{E}\|\overline{\mathbf{x}}^t - \overline{\mathbf{z}}^t\|^2 \le
   \frac{1}{K}\eta_t^2 4\alpha H G^2$ at synchronization rounds $t \in \mathcal{H}$.

## Main declarations

- `Papers.arxiv_2306_06715.bound_avg_to_optim`
- `Papers.arxiv_2306_06715.bound_local_to_avg_z`
- `Papers.arxiv_2306_06715.bound_local_to_avg_x`
- `Papers.arxiv_2306_06715.difference_averages`

## Source correspondence

- `versions/arxiv/4_analysis.tex`.
- `versions/arxiv/8_A2_proofs.tex` (Appendix A.2 proofs of Lemmas 1–3).

## Formalization Notes

- Lemmas 2 and 3 (`versions/arxiv/4_analysis.tex:56-75`) state only `η t ≤ 2 * η (t + H)` in the
  lemma statements, while the proof in Appendix A.2 (`versions/arxiv/8_A2_proofs.tex:147`)
  explicitly uses that the stepsizes `η` are monotonically decreasing (`hη_anti`). Monotonicity is
  necessary (counterexamples in `Errata.lean`), and together with `η s ≤ 2 * η (s + H)` it implies
  `0 ≤ η s` for all `1 ≤ s`, so no separate nonnegativity hypothesis is needed.
- Lemma 1 (`versions/arxiv/4_analysis.tex:43-50`) also uses `0 ≤ η t` (as holds for Algorithm 1's
  positive diminishing stepsizes `η t = 2 / (μ * (γ + t))`).
-/

public section

namespace Papers.arxiv_2306_06715

open scoped RealInnerProductSpace Matrix BigOperators ENNReal
open Finset MeasureTheory ProbabilityTheory

section Helpers

private lemma integrable_finset_sum_lc {Ω ι E : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) μP) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μP := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact sum_insert ha
    rw [heq]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma integral_finset_sum_lc {Ω ι E : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) μP) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μP = ∑ i ∈ s, ∫ ω, f i ω ∂μP := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, Integrable (f i) μP := fun i hi ↦ hf i (mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact sum_insert ha
    rw [heq, integral_add (hf a (mem_insert_self a s)) (integrable_finset_sum_lc s hs),
      ih hs, sum_insert ha]

private lemma memLp_finset_sum_lc {Ω ι E : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, MemLp (f i) p μP) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μP := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact sum_insert ha
    rw [heq]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma memLp_fedDecAvg_lc {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    {d n : ℕ} {X : Ω → Fin n → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ i : Fin n, MemLp (fun ω ↦ X ω i) 2 μP) :
    MemLp (fun ω ↦ fedDecAvg n (X ω)) 2 μP := by
  have heq : (fun ω ↦ fedDecAvg n (X ω)) = fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, X ω i :=
    funext fun ω ↦ fedDecAvg_def n (X ω)
  rw [heq]
  exact (memLp_finset_sum_lc univ fun i _ ↦ hX i).const_smul (n : ℝ)⁻¹

private lemma measurable_fedDecAvg_lc {d n : ℕ} :
    Measurable (fun v : Fin n → EuclideanSpace ℝ (Fin d) ↦ fedDecAvg n v) := by
  have heq : (fun v : Fin n → EuclideanSpace ℝ (Fin d) ↦ fedDecAvg n v) =
      fun v ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, v i := funext fun v ↦ fedDecAvg_def n v
  rw [heq]
  exact (continuous_const_smul (n : ℝ)⁻¹).measurable.comp
    (Finset.measurable_sum univ fun i _ ↦ measurable_pi_apply i)

private lemma fedDecAvg_fedDecX_sub_eq {Ω Ξ : Type*} {d n K : ℕ}
    (H : ℕ) (z₁ zStar : EuclideanSpace ℝ (Fin d))
    (F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hW_ds : ∀ t, 1 ≤ t → ∀ ω, W t ω ∈ doublyStochastic ℝ (Fin n))
    (ξ : ℕ → Fin n → Ω → Ξ) (S : ℕ → Fin K → Ω → Fin n) (η : ℕ → ℝ)
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (t + 1) ω) - zStar =
      (fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω) - zStar -
        η t • ((n : ℝ)⁻¹ • ∑ i : Fin n,
          gradient (F i) (fedDecZ H z₁ gradEst W ξ S η t ω i))) +
      η t • ((n : ℝ)⁻¹ • ∑ i : Fin n,
        (gradient (F i) (fedDecZ H z₁ gradEst W ξ S η t ω i) -
          gradEst i (fedDecZ H z₁ gradEst W ξ S η t ω i) (ξ t i ω))) := by
  rw [fedDecX_succ (H := H) z₁ gradEst W ξ S η ht ω,
    fedDecAvg_fedDecMix (hW_ds t ht ω) _]
  have hxh : fedDecAvg n (fedDecXHalfAt H z₁ gradEst W ξ S η t ω) =
      fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω) -
        η t • ((n : ℝ)⁻¹ • ∑ i : Fin n,
          gradEst i (fedDecZ H z₁ gradEst W ξ S η t ω i) (ξ t i ω)) := by
    rw [fedDecAvg_def, fedDecAvg_def]
    simp only [fedDecXHalfAt_def, sum_sub_distrib, smul_sub, ← smul_sum]
    rw [smul_comm (n : ℝ)⁻¹ (η t)]
  have hsplit : (n : ℝ)⁻¹ • ∑ i : Fin n,
        (gradient (F i) (fedDecZ H z₁ gradEst W ξ S η t ω i) -
          gradEst i (fedDecZ H z₁ gradEst W ξ S η t ω i) (ξ t i ω)) =
      (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (F i) (fedDecZ H z₁ gradEst W ξ S η t ω i) -
        (n : ℝ)⁻¹ • ∑ i : Fin n,
          gradEst i (fedDecZ H z₁ gradEst W ξ S η t ω i) (ξ t i ω) := by
    rw [sum_sub_distrib, smul_sub]
  rw [hxh, hsplit, smul_sub]
  abel

private lemma integrable_coord_quad {Ω Ξ : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    [IsProbabilityMeasure μP] [MeasurableSpace Ξ] {d n K : ℕ}
    (H : ℕ) (z₁ : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_smooth : ∀ i, TauCeti.HasLipschitzGrad L (F i) (gradient (F i)))
    {gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ i, Measurable (Function.uncurry (gradEst i)))
    {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} (hW_meas : ∀ t i j, Measurable fun ω ↦ W t ω i j)
    (hW_ds : ∀ t, 1 ≤ t → ∀ ω, W t ω ∈ doublyStochastic ℝ (Fin n))
    {ξ : ℕ → Fin n → Ω → Ξ} (hξ_meas : ∀ t i, Measurable (ξ t i))
    {S : ℕ → Fin K → Ω → Fin n} (hS_meas : ∀ t l, Measurable (S t l))
    (η : ℕ → ℝ) (h_indep : iIndepFun (fedDecRandFamily W ξ S) μP)
    {σ : Fin n → ℝ}
    (hgrad_pt_L2 : ∀ t, 1 ≤ t → ∀ i x, MemLp (fun ω ↦ gradEst i x (ξ t i ω)) 2 μP)
    (hgrad_var : ∀ t, 1 ≤ t → ∀ i x,
      ∫ ω, ‖gradEst i x (ξ t i ω) - gradient (F i) x‖ ^ 2 ∂μP ≤ (σ i) ^ 2)
    {s : ℕ} (hs : 1 ≤ s) (Mhat : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun ω ↦ ∑ c : Fin d,
      (let y : Fin n → ℝ := fun j ↦
        (fedDecXHalfAt H z₁ gradEst W ξ S η s ω j).ofLp c -
          (fedDecAvg n (fedDecXHalfAt H z₁ gradEst W ξ S η s ω)).ofLp c
       y ⬝ᵥ (Mhat *ᵥ y))) μP := by
  have hmem := memLp_fedDec_iterates_of_bounded_var H z₁ hF_smooth hgrad_meas hW_meas hW_ds
    hξ_meas hS_meas η h_indep hgrad_pt_L2 hgrad_var s
  let XHalf : Ω → Fin n → EuclideanSpace ℝ (Fin d) := fedDecXHalfAt H z₁ gradEst W ξ S η s
  let Y : Ω → Fin d → Fin n → ℝ := fun ω c j ↦
    (XHalf ω j).ofLp c - (fedDecAvg n (XHalf ω)).ofLp c
  have hXHalf_L2 : ∀ j : Fin n, MemLp (fun ω ↦ XHalf ω j) 2 μP := fun j ↦ by
    have heq : (fun ω ↦ XHalf ω j) = fun ω ↦ fedDecZ H z₁ gradEst W ξ S η s ω j -
        η s • gradEst j (fedDecZ H z₁ gradEst W ξ S η s ω j) (ξ s j ω) :=
      funext fun ω ↦ fedDecXHalfAt_def H z₁ gradEst W ξ S η s ω j
    rw [heq]; exact (hmem.1 j).sub ((hmem.2.2 hs j).const_smul (η s))
  have hAvg_L2 : MemLp (fun ω ↦ fedDecAvg n (XHalf ω)) 2 μP := memLp_fedDecAvg_lc hXHalf_L2
  have hXHalf_meas : Measurable XHalf := by
    have hZ_meas := measurable_fedDecZ H z₁ hgrad_meas hW_meas hξ_meas hS_meas η s
    rw [measurable_pi_iff]; intro j; simp only [XHalf, fedDecXHalfAt_def]
    have hz_j := (measurable_pi_apply j).comp hZ_meas
    exact hz_j.sub ((continuous_const_smul (η s)).measurable.comp
      ((hgrad_meas j).comp (hz_j.prodMk (hξ_meas s j))))
  have hY_meas : ∀ c : Fin d, ∀ j : Fin n, Measurable (fun ω ↦ Y ω c j) := fun c j ↦ by
    have hcoord : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp c) :=
      (measurable_pi_apply c).comp (WithLp.measurable_ofLp 2 _)
    exact (hcoord.comp ((measurable_pi_apply j).comp hXHalf_meas)).sub
      (hcoord.comp (measurable_fedDecAvg_lc.comp hXHalf_meas))
  have hY_L2 : ∀ c : Fin d, ∀ j : Fin n, MemLp (fun ω ↦ Y ω c j) 2 μP := fun c j ↦
    ((hXHalf_L2 j).sub hAvg_L2).norm.mono' (hY_meas c j).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ PiLp.norm_apply_le (XHalf ω j - fedDecAvg n (XHalf ω)) c)
  have hYprod_int : ∀ c : Fin d, ∀ j k : Fin n,
      Integrable (fun ω ↦ (Y ω c j * Y ω c k) * Mhat j k) μP := fun c j k ↦ by
    have hdom : Integrable (fun ω ↦ (‖Y ω c j‖ ^ 2 + ‖Y ω c k‖ ^ 2) / 2) μP :=
      (((memLp_two_iff_integrable_sq_norm (hY_L2 c j).aestronglyMeasurable).mp (hY_L2 c j)).add
        ((memLp_two_iff_integrable_sq_norm (hY_L2 c k).aestronglyMeasurable).mp
          (hY_L2 c k))).div_const 2
    refine (hdom.mono' ((hY_meas c j).mul (hY_meas c k)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)).mul_const (Mhat j k)
    change ‖Y ω c j * Y ω c k‖ ≤ (‖Y ω c j‖ ^ 2 + ‖Y ω c k‖ ^ 2) / 2
    rw [norm_mul]; have hsq : 0 ≤ (‖Y ω c j‖ - ‖Y ω c k‖) ^ 2 := sq_nonneg _; linarith
  have heq : (fun ω ↦ ∑ c : Fin d, (Y ω c ⬝ᵥ (Mhat *ᵥ Y ω c))) =
      fun ω ↦ ∑ c : Fin d, ∑ j : Fin n, ∑ k : Fin n, (Y ω c j * Y ω c k) * Mhat j k := by
    ext ω; refine sum_congr rfl fun c _ ↦ ?_
    simp only [dotProduct, Matrix.mulVec, mul_sum]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by ring
  rw [heq]
  exact integrable_finset_sum_lc univ fun c _ ↦ integrable_finset_sum_lc univ fun j _ ↦
    integrable_finset_sum_lc univ fun k _ ↦ hYprod_int c j k

end Helpers

section LocalLemmas

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {μP : Measure Ω} {d n K : ℕ}

/-- Lemma 1 (`4_analysis.tex:43-50`):
one-step descent of the expected squared distance from the post-mixing average iterate
$\overline{\mathbf{x}}^{t+1}$ to the global minimizer $\mathbf{z}^*$ whenever
$0 \le \eta_t \le \frac{1}{4L}$. -/
theorem bound_avg_to_optim [IsProbabilityMeasure μP] [NeZero n]
    (H : ℕ) (z₁ : EuclideanSpace ℝ (Fin d)) {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    {F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_smooth : ∀ i, TauCeti.HasLipschitzGrad L (F i) (gradient (F i)))
    (hF_conv : ∀ i, StrongConvexOn Set.univ μ (F i))
    {zStar : EuclideanSpace ℝ (Fin d)} (hzStar : IsMinOn (fedDecGlobalCost F) Set.univ zStar)
    {zLocalStar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hzLocalStar : ∀ i, IsMinOn (F i) Set.univ (zLocalStar i))
    {gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ i, Measurable (Function.uncurry (gradEst i)))
    {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} (hW_meas : ∀ t i j, Measurable fun ω ↦ W t ω i j)
    (hW_ds : ∀ t, 1 ≤ t → ∀ ω, W t ω ∈ doublyStochastic ℝ (Fin n))
    {ξ : ℕ → Fin n → Ω → Ξ} (hξ_meas : ∀ t i, Measurable (ξ t i))
    {S : ℕ → Fin K → Ω → Fin n} (hS_meas : ∀ t l, Measurable (S t l))
    (η : ℕ → ℝ) (h_indep : iIndepFun (fedDecRandFamily W ξ S) μP)
    {σ : Fin n → ℝ}
    (hgrad_pt_L2 : ∀ t, 1 ≤ t → ∀ i x, MemLp (fun ω ↦ gradEst i x (ξ t i ω)) 2 μP)
    (hgrad_unbiased : ∀ t, 1 ≤ t → ∀ i x, ∫ ω, gradEst i x (ξ t i ω) ∂μP = gradient (F i) x)
    (hgrad_var : ∀ t, 1 ≤ t → ∀ i x,
      ∫ ω, ‖gradEst i x (ξ t i ω) - gradient (F i) x‖ ^ 2 ∂μP ≤ (σ i) ^ 2)
    {t : ℕ} (ht : 1 ≤ t) (hη0 : 0 ≤ η t) (hηL : η t ≤ 1 / (4 * L)) :
    ∫ ω, ‖fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (t + 1) ω) - zStar‖ ^ 2 ∂μP ≤
      (1 - μ * η t) *
        ∫ ω, ‖fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω) - zStar‖ ^ 2 ∂μP +
      (2 / (n : ℝ)) *
        ∫ ω, ∑ i : Fin n, ‖fedDecZ H z₁ gradEst W ξ S η t ω i -
          fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω)‖ ^ 2 ∂μP +
      6 * L * (η t) ^ 2 * fedDecHeterogeneity F zStar zLocalStar +
      (η t) ^ 2 * (fedDecAvgSigmaSq σ / (n : ℝ)) := by
  have hmem_t := memLp_fedDec_iterates_of_bounded_var H z₁ hF_smooth hgrad_meas hW_meas hW_ds
    hξ_meas hS_meas η h_indep hgrad_pt_L2 hgrad_var t
  have hAvgZ_L2 := memLp_fedDecAvg_lc hmem_t.1
  let u : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) := fun z ↦
    fedDecAvg n z - zStar - η t • ((n : ℝ)⁻¹ • ∑ i : Fin n, gradient (F i) (z i))
  have hu_meas : Measurable u := by
    have hgrad_sum : Measurable (fun z : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ∑ i : Fin n, gradient (F i) (z i)) :=
      Finset.measurable_sum univ fun i _ ↦
        (hF_smooth i).continuous_grad.measurable.comp (measurable_pi_apply i)
    exact (measurable_fedDecAvg_lc.sub measurable_const).sub
      ((continuous_const_smul (η t)).measurable.comp
        ((continuous_const_smul (n : ℝ)⁻¹).measurable.comp hgrad_sum))
  have hu_L2 : MemLp (fun ω ↦ u (fedDecZ H z₁ gradEst W ξ S η t ω)) 2 μP := by
    have hgrad_sum_L2 : MemLp (fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n,
        gradient (F i) (fedDecZ H z₁ gradEst W ξ S η t ω i)) 2 μP :=
      (memLp_finset_sum_lc univ fun i _ ↦
        memLp_gradient_comp (hF_smooth i) (hmem_t.1 i)).const_smul (n : ℝ)⁻¹
    exact (hAvgZ_L2.sub (memLp_const zStar)).sub (hgrad_sum_L2.const_smul (η t))
  let noise : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n,
    (gradient (F i) (fedDecZ H z₁ gradEst W ξ S η t ω i) -
      gradEst i (fedDecZ H z₁ gradEst W ξ S η t ω i) (ξ t i ω))
  have hcross := integral_inner_grad_noise_eq_zero H z₁ hF_smooth hgrad_meas hW_meas hW_ds
    hξ_meas hS_meas η h_indep hgrad_pt_L2 hgrad_unbiased hgrad_var ht hu_meas hu_L2
  have hvar := expected_avg_grad_noise_sq_le H z₁ hF_smooth hgrad_meas hW_meas hW_ds hξ_meas
    hS_meas η h_indep hgrad_pt_L2 hgrad_unbiased hgrad_var ht
  have hu_sq_int : Integrable (fun ω ↦ ‖u (fedDecZ H z₁ gradEst W ξ S η t ω)‖ ^ 2) μP :=
    (memLp_two_iff_integrable_sq_norm hu_L2.aestronglyMeasurable).mp hu_L2
  have hcross_int : Integrable (fun ω ↦ (2 * η t) *
      ⟪u (fedDecZ H z₁ gradEst W ξ S η t ω), noise ω⟫) μP :=
    hcross.1.const_mul (2 * η t)
  have hnoise_int : Integrable (fun ω ↦ (η t) ^ 2 * ‖noise ω‖ ^ 2) μP :=
    hvar.1.const_mul ((η t) ^ 2)
  have hexp : ∀ ω : Ω,
      ‖fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (t + 1) ω) - zStar‖ ^ 2 =
        ‖u (fedDecZ H z₁ gradEst W ξ S η t ω)‖ ^ 2 +
          (2 * η t) * ⟪u (fedDecZ H z₁ gradEst W ξ S η t ω), noise ω⟫ +
          (η t) ^ 2 * ‖noise ω‖ ^ 2 := fun ω ↦ by
    rw [fedDecAvg_fedDecX_sub_eq H z₁ zStar F gradEst hW_ds ξ S η ht ω]
    change ‖u (fedDecZ H z₁ gradEst W ξ S η t ω) + η t • noise ω‖ ^ 2 = _
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hη0, real_inner_smul_right, mul_pow]
    ring
  have hsplit : ∫ ω, ‖fedDecAvg n (fedDecX H z₁ gradEst W ξ S η (t + 1) ω) - zStar‖ ^ 2 ∂μP =
      ∫ ω, ‖u (fedDecZ H z₁ gradEst W ξ S η t ω)‖ ^ 2 ∂μP +
        (η t) ^ 2 * ∫ ω, ‖noise ω‖ ^ 2 ∂μP := by
    have hadd1 := integral_add (hu_sq_int.add hcross_int) hnoise_int
    have hadd2 := integral_add hu_sq_int hcross_int
    dsimp only [Pi.add_apply] at hadd1 hadd2
    rw [integral_congr_ae (Filter.Eventually.of_forall hexp), hadd1, hadd2,
      integral_const_mul, integral_const_mul, hcross.2, mul_zero, add_zero]
  have hz_gap_int : Integrable (fun ω ↦
      ‖fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω) - zStar‖ ^ 2) μP :=
    (memLp_two_iff_integrable_sq_norm (hAvgZ_L2.sub (memLp_const zStar)).aestronglyMeasurable).mp
      (hAvgZ_L2.sub (memLp_const zStar))
  have hdrift_int : Integrable (fun ω ↦ ∑ i : Fin n,
      ‖fedDecZ H z₁ gradEst W ξ S η t ω i -
        fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω)‖ ^ 2) μP :=
    integrable_finset_sum_lc univ fun i _ ↦
      (memLp_two_iff_integrable_sq_norm ((hmem_t.1 i).sub hAvgZ_L2).aestronglyMeasurable).mp
        ((hmem_t.1 i).sub hAvgZ_L2)
  have hu_pt : ∀ ω : Ω, ‖u (fedDecZ H z₁ gradEst W ξ S η t ω)‖ ^ 2 ≤
      (1 - μ * η t) * ‖fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω) - zStar‖ ^ 2 +
        (2 / (n : ℝ)) * ∑ i : Fin n, ‖fedDecZ H z₁ gradEst W ξ S η t ω i -
          fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω)‖ ^ 2 +
        6 * L * (η t) ^ 2 * fedDecHeterogeneity F zStar zLocalStar := fun ω ↦
    bound_avg_to_optim_pointwise hL hμ hF_smooth hF_conv hzStar hzLocalStar
      (fedDecZ H z₁ gradEst W ξ S η t ω) hη0 hηL
  have hu_int_le : ∫ ω, ‖u (fedDecZ H z₁ gradEst W ξ S η t ω)‖ ^ 2 ∂μP ≤
      (1 - μ * η t) *
        ∫ ω, ‖fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω) - zStar‖ ^ 2 ∂μP +
      (2 / (n : ℝ)) *
        ∫ ω, ∑ i : Fin n, ‖fedDecZ H z₁ gradEst W ξ S η t ω i -
          fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω)‖ ^ 2 ∂μP +
      6 * L * (η t) ^ 2 * fedDecHeterogeneity F zStar zLocalStar := by
    have hrhs_int : Integrable (fun ω ↦
        (1 - μ * η t) * ‖fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω) - zStar‖ ^ 2 +
          (2 / (n : ℝ)) * ∑ i : Fin n, ‖fedDecZ H z₁ gradEst W ξ S η t ω i -
            fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω)‖ ^ 2 +
          6 * L * (η t) ^ 2 * fedDecHeterogeneity F zStar zLocalStar) μP :=
      ((hz_gap_int.const_mul (1 - μ * η t)).add (hdrift_int.const_mul (2 / (n : ℝ)))).add
        (integrable_const _)
    have hadd1 := integral_add ((hz_gap_int.const_mul (1 - μ * η t)).add
      (hdrift_int.const_mul (2 / (n : ℝ))))
      (integrable_const (6 * L * (η t) ^ 2 * fedDecHeterogeneity F zStar zLocalStar))
    have hadd2 := integral_add (hz_gap_int.const_mul (1 - μ * η t))
      (hdrift_int.const_mul (2 / (n : ℝ)))
    dsimp only [Pi.add_apply] at hadd1 hadd2
    calc ∫ ω, ‖u (fedDecZ H z₁ gradEst W ξ S η t ω)‖ ^ 2 ∂μP
        ≤ ∫ ω, ((1 - μ * η t) *
              ‖fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω) - zStar‖ ^ 2 +
            (2 / (n : ℝ)) * ∑ i : Fin n, ‖fedDecZ H z₁ gradEst W ξ S η t ω i -
              fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω)‖ ^ 2 +
            6 * L * (η t) ^ 2 * fedDecHeterogeneity F zStar zLocalStar) ∂μP :=
          integral_mono hu_sq_int hrhs_int hu_pt
      _ = _ := by
          rw [hadd1, hadd2, integral_const_mul, integral_const_mul, integral_const,
            probReal_univ, smul_eq_mul, one_mul]
  have hnoise_le : (η t) ^ 2 * ∫ ω, ‖noise ω‖ ^ 2 ∂μP ≤
      (η t) ^ 2 * (fedDecAvgSigmaSq σ / (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hvar.2 (sq_nonneg _)
  linarith [hsplit, hu_int_le, hnoise_le]

private lemma consensus_drift_bounds [IsProbabilityMeasure μP] [NeZero n]
    (H : ℕ) (hH : 1 ≤ H) (z₁ : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_smooth : ∀ i, TauCeti.HasLipschitzGrad L (F i) (gradient (F i)))
    {gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ i, Measurable (Function.uncurry (gradEst i)))
    {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} (hW_meas : ∀ t i j, Measurable fun ω ↦ W t ω i j)
    (hW_ds : ∀ t, 1 ≤ t → ∀ ω, W t ω ∈ doublyStochastic ℝ (Fin n))
    (hW_symm : ∀ t, 1 ≤ t → ∀ ω, (W t ω).IsSymm)
    (hW_iid : ∀ t, 1 ≤ t →
      IdentDistrib (fun ω (i j : Fin n) ↦ W t ω i j) (fun ω (i j : Fin n) ↦ W 1 ω i j) μP μP)
    {ξ : ℕ → Fin n → Ω → Ξ} (hξ_meas : ∀ t i, Measurable (ξ t i))
    {S : ℕ → Fin K → Ω → Fin n} (hS_meas : ∀ t l, Measurable (S t l))
    (η : ℕ → ℝ)
    (hη_anti : ∀ ⦃s₁ s₂⦄, 1 ≤ s₁ → s₁ ≤ s₂ → η s₂ ≤ η s₁)
    (hη_step : ∀ s, 1 ≤ s → η s ≤ 2 * η (s + H))
    (h_indep : iIndepFun (fedDecRandFamily W ξ S) μP)
    {σ : Fin n → ℝ}
    (hgrad_pt_L2 : ∀ t, 1 ≤ t → ∀ i x, MemLp (fun ω ↦ gradEst i x (ξ t i ω)) 2 μP)
    (hgrad_var : ∀ t, 1 ≤ t → ∀ i x,
      ∫ ω, ‖gradEst i x (ξ t i ω) - gradient (F i) x‖ ^ 2 ∂μP ≤ (σ i) ^ 2)
    {D : Set (EuclideanSpace ℝ (Fin d))} {G : ℝ}
    (hZ_mem : ∀ s, 1 ≤ s → ∀ ω i, fedDecZ H z₁ gradEst W ξ S η s ω i ∈ D)
    (hgrad_energy : ∀ t, 1 ≤ t → ∀ i, ∀ x ∈ D,
      ∫ ω, ‖gradEst i x (ξ t i ω)‖ ^ 2 ∂μP ≤ G ^ 2)
    (hlam2 : (expectedMixGram μP (W 1)).secondEigenvalueAbs < 1) :
    (∀ t, 1 ≤ t →
      ∫ ω, ∑ i : Fin n, ‖fedDecZ H z₁ gradEst W ξ S η t ω i -
        fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω)‖ ^ 2 ∂μP ≤
      (η t) ^ 2 * 4 * fedDecAlpha (expectedMixGram μP (W 1)).secondEigenvalueAbs *
        (H : ℝ) * (n : ℝ) * G ^ 2) ∧
    (∀ t, 2 ≤ t → H ∣ t →
      ∫ ω, ∑ i : Fin n, ‖fedDecX H z₁ gradEst W ξ S η t ω i -
        fedDecAvg n (fedDecX H z₁ gradEst W ξ S η t ω)‖ ^ 2 ∂μP ≤
      (η t) ^ 2 * 4 * fedDecAlpha (expectedMixGram μP (W 1)).secondEigenvalueAbs *
        (H : ℝ) * (n : ℝ) * G ^ 2) := by
  let Mhat := expectedMixGram μP (W 1)
  let lam2 := Mhat.secondEigenvalueAbs
  let α := fedDecAlpha lam2
  let DZ : ℕ → ℝ := fun t ↦ ∫ ω, ∑ i : Fin n,
    ‖fedDecZ H z₁ gradEst W ξ S η t ω i - fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω)‖ ^ 2 ∂μP
  let DX : ℕ → ℝ := fun t ↦ ∫ ω, ∑ i : Fin n,
    ‖fedDecX H z₁ gradEst W ξ S η t ω i - fedDecAvg n (fedDecX H z₁ gradEst W ξ S η t ω)‖ ^ 2 ∂μP
  have hα : 0 ≤ α := fedDecAlpha_nonneg (Matrix.secondEigenvalueAbs_nonneg Mhat) hlam2
  have hDZ1 : DZ 1 = 0 := by
    have h0 : ∀ ω : Ω, ∑ i : Fin n, ‖fedDecZ H z₁ gradEst W ξ S η 1 ω i -
        fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η 1 ω)‖ ^ 2 = 0 := fun ω ↦ by
      refine sum_eq_zero fun i _ ↦ ?_
      rw [fedDecZ_eq_fedDecAvg H z₁ gradEst W ξ S η (Or.inl rfl) ω i, sub_self, norm_zero,
        zero_pow (by decide)]
    dsimp only [DZ]
    simp_rw [h0]
    exact integral_zero _ _
  have hDZ_dvd : ∀ t, 2 ≤ t → H ∣ t → DZ t = 0 := fun t ht2 hdvd ↦ by
    have h0 : ∀ ω : Ω, ∑ i : Fin n, ‖fedDecZ H z₁ gradEst W ξ S η t ω i -
        fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω)‖ ^ 2 = 0 := fun ω ↦ by
      refine sum_eq_zero fun i _ ↦ ?_
      rw [fedDecZ_eq_fedDecAvg H z₁ gradEst W ξ S η (Or.inr ⟨ht2, hdvd⟩) ω i, sub_self,
        norm_zero, zero_pow (by decide)]
    dsimp only [DZ]
    simp_rw [h0]
    exact integral_zero _ _
  have hDZ_not_dvd : ∀ t, 2 ≤ t → ¬ H ∣ t → DZ t = DX t := fun t ht2 hndvd ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
    have hm1 : 1 ≤ m := by omega
    dsimp only [DZ, DX]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hZX : fedDecZ H z₁ gradEst W ξ S η (m + 1) ω =
        fedDecX H z₁ gradEst W ξ S η (m + 1) ω := by
      ext i
      rw [fedDecZ_succ (H := H) z₁ gradEst W ξ S η hm1 ω, fedDecBroadcast_of_not_dvd _ hndvd]
    dsimp only
    rw [hZX]
  have hstep : ∀ s, 1 ≤ s → DX (s + 1) ≤ DZ s + α * (η s) ^ 2 * (n : ℝ) * G ^ 2 := fun s hs ↦ by
    have hmem_s := memLp_fedDec_iterates_of_bounded_var H z₁ hF_smooth hgrad_meas hW_meas hW_ds
      hξ_meas hS_meas η h_indep hgrad_pt_L2 hgrad_var s
    have hAvgZ_L2 := memLp_fedDecAvg_lc hmem_s.1
    have hDZ_int : Integrable (fun ω ↦ ∑ i : Fin n,
        ‖fedDecZ H z₁ gradEst W ξ S η s ω i -
          fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η s ω)‖ ^ 2) μP :=
      integrable_finset_sum_lc univ fun i _ ↦
        (memLp_two_iff_integrable_sq_norm ((hmem_s.1 i).sub hAvgZ_L2).aestronglyMeasurable).mp
          ((hmem_s.1 i).sub hAvgZ_L2)
    have hgrad_int : ∀ j : Fin n, Integrable (fun ω ↦
        ‖gradEst j (fedDecZ H z₁ gradEst W ξ S η s ω j) (ξ s j ω)‖ ^ 2) μP := fun j ↦
      (memLp_two_iff_integrable_sq_norm (hmem_s.2.2 hs j).aestronglyMeasurable).mp
        (hmem_s.2.2 hs j)
    have hgrad_sum_int : Integrable (fun ω ↦ ∑ j : Fin n,
        ‖gradEst j (fedDecZ H z₁ gradEst W ξ S η s ω j) (ξ s j ω)‖ ^ 2) μP :=
      integrable_finset_sum_lc univ fun j _ ↦ hgrad_int j
    have hmix := integral_mixing_quad_eq_expectedMixGram H z₁ hF_smooth hgrad_meas hW_meas hW_ds
      hW_symm hW_iid hξ_meas hS_meas η h_indep hgrad_pt_L2 hgrad_var hs
    have hlhs_int := integrable_coord_quad H z₁ hF_smooth hgrad_meas hW_meas hW_ds hξ_meas hS_meas
      η h_indep hgrad_pt_L2 hgrad_var hs Mhat
    have hM_symm : Mhat.IsSymm := expectedMixGram_isSymm μP (W 1)
    have hM_one : (1 : Fin n → ℝ) ᵥ* Mhat = 1 :=
      expectedMixGram_vecMul_one μP (hW_meas 1) (hW_ds 1 le_rfl)
    have hpt : ∀ ω : Ω,
        (∑ c : Fin d, (let y : Fin n → ℝ := fun j ↦
          (fedDecXHalfAt H z₁ gradEst W ξ S η s ω j).ofLp c -
            (fedDecAvg n (fedDecXHalfAt H z₁ gradEst W ξ S η s ω)).ofLp c
         y ⬝ᵥ (Mhat *ᵥ y))) ≤
        ∑ j : Fin n, ‖fedDecZ H z₁ gradEst W ξ S η s ω j -
            fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η s ω)‖ ^ 2 +
          α * (η s) ^ 2 * ∑ j : Fin n,
            ‖gradEst j (fedDecZ H z₁ gradEst W ξ S η s ω j) (ξ s j ω)‖ ^ 2 := fun ω ↦ by
      have h1 := sum_coord_quad_le_secondEigenvalueAbs hM_symm hM_one
        (fedDecXHalfAt H z₁ gradEst W ξ S η s ω)
      have h2 := lam2_mul_sum_norm_fedDecXHalf_sub_avg_sq_le
        (Matrix.secondEigenvalueAbs_nonneg Mhat) hlam2 gradEst η
        (fedDecZ H z₁ gradEst W ξ S η s ω) s (fun j ↦ ξ s j ω)
      have hxh_pt : ∀ k : Fin n,
          fedDecXHalf gradEst η (fedDecZ H z₁ gradEst W ξ S η s ω) s k (ξ s k ω) =
          fedDecXHalfAt H z₁ gradEst W ξ S η s ω k := fun k ↦ by
        rw [fedDecXHalf_def, ← fedDecXHalfAt_def]
      simp_rw [hxh_pt] at h2
      exact h1.trans h2
    have hDX_le : DX (s + 1) ≤ DZ s + α * (η s) ^ 2 * ∑ j : Fin n,
        ∫ ω, ‖gradEst j (fedDecZ H z₁ gradEst W ξ S η s ω j) (ξ s j ω)‖ ^ 2 ∂μP := by
      have hadd := integral_add hDZ_int (hgrad_sum_int.const_mul (α * (η s) ^ 2))
      have hmul_c : ∫ ω, α * (η s) ^ 2 * ∑ j : Fin n,
            ‖gradEst j (fedDecZ H z₁ gradEst W ξ S η s ω j) (ξ s j ω)‖ ^ 2 ∂μP =
          α * (η s) ^ 2 * ∑ j : Fin n,
            ∫ ω, ‖gradEst j (fedDecZ H z₁ gradEst W ξ S η s ω j) (ξ s j ω)‖ ^ 2 ∂μP := by
        rw [integral_const_mul, integral_finset_sum_lc univ fun j _ ↦ hgrad_int j]
      calc DX (s + 1)
          = ∫ ω, ∑ c : Fin d, (let y : Fin n → ℝ := fun j ↦
              (fedDecXHalfAt H z₁ gradEst W ξ S η s ω j).ofLp c -
                (fedDecAvg n (fedDecXHalfAt H z₁ gradEst W ξ S η s ω)).ofLp c
             y ⬝ᵥ (Mhat *ᵥ y)) ∂μP := hmix
        _ ≤ ∫ ω, (∑ j : Fin n, ‖fedDecZ H z₁ gradEst W ξ S η s ω j -
                fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η s ω)‖ ^ 2 +
              α * (η s) ^ 2 * ∑ j : Fin n,
                ‖gradEst j (fedDecZ H z₁ gradEst W ξ S η s ω j) (ξ s j ω)‖ ^ 2) ∂μP :=
            integral_mono hlhs_int (hDZ_int.add (hgrad_sum_int.const_mul _)) hpt
        _ = DZ s + α * (η s) ^ 2 * ∑ j : Fin n,
              ∫ ω, ‖gradEst j (fedDecZ H z₁ gradEst W ξ S η s ω j) (ξ s j ω)‖ ^ 2 ∂μP := by
            dsimp only [DZ]
            rw [hadd, hmul_c]
    have henergy_sum : ∑ j : Fin n,
        ∫ ω, ‖gradEst j (fedDecZ H z₁ gradEst W ξ S η s ω j) (ξ s j ω)‖ ^ 2 ∂μP ≤
        (n : ℝ) * G ^ 2 := by
      have hterm : ∀ j : Fin n,
          ∫ ω, ‖gradEst j (fedDecZ H z₁ gradEst W ξ S η s ω j) (ξ s j ω)‖ ^ 2 ∂μP ≤
          G ^ 2 := fun j ↦
        traj_grad_energy_le_of_mem_domain H z₁ hgrad_meas hW_meas hξ_meas hS_meas η h_indep j
          (fun ω ↦ hZ_mem s hs ω j) (fun x _ ↦ hgrad_pt_L2 s hs j x) (hgrad_energy s hs j)
      calc ∑ j : Fin n,
            ∫ ω, ‖gradEst j (fedDecZ H z₁ gradEst W ξ S η s ω j) (ξ s j ω)‖ ^ 2 ∂μP
          ≤ ∑ _j : Fin n, G ^ 2 := sum_le_sum fun j _ ↦ hterm j
        _ = (n : ℝ) * G ^ 2 := by rw [sum_const, card_fin, nsmul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left henergy_sum (mul_nonneg hα (sq_nonneg (η s)))
    linarith [hDX_le, hmul]
  exact consensus_drift_recurrence hH hα hη_anti hη_step hDZ1 hDZ_dvd hDZ_not_dvd hstep

/-- Lemma 2 (`4_analysis.tex:56-60`):
for antitone stepsizes satisfying `η s ≤ 2 * η (s + H)` (`1 ≤ H`, which automatically implies
`0 ≤ η s`), `𝔼[∑ᵢ ‖zᵢᵗ - z̄ᵗ‖²] ≤ ηₜ² * 4 * α * H * n * G²` for all `1 ≤ t`. -/
theorem bound_local_to_avg_z [IsProbabilityMeasure μP] [NeZero n]
    (H : ℕ) (hH : 1 ≤ H) (z₁ : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_smooth : ∀ i, TauCeti.HasLipschitzGrad L (F i) (gradient (F i)))
    {gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ i, Measurable (Function.uncurry (gradEst i)))
    {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} (hW_meas : ∀ t i j, Measurable fun ω ↦ W t ω i j)
    (hW_ds : ∀ t, 1 ≤ t → ∀ ω, W t ω ∈ doublyStochastic ℝ (Fin n))
    (hW_symm : ∀ t, 1 ≤ t → ∀ ω, (W t ω).IsSymm)
    (hW_iid : ∀ t, 1 ≤ t →
      IdentDistrib (fun ω (i j : Fin n) ↦ W t ω i j) (fun ω (i j : Fin n) ↦ W 1 ω i j) μP μP)
    {ξ : ℕ → Fin n → Ω → Ξ} (hξ_meas : ∀ t i, Measurable (ξ t i))
    {S : ℕ → Fin K → Ω → Fin n} (hS_meas : ∀ t l, Measurable (S t l))
    (η : ℕ → ℝ)
    (hη_anti : ∀ ⦃s₁ s₂⦄, 1 ≤ s₁ → s₁ ≤ s₂ → η s₂ ≤ η s₁)
    (hη_step : ∀ s, 1 ≤ s → η s ≤ 2 * η (s + H))
    (h_indep : iIndepFun (fedDecRandFamily W ξ S) μP)
    {σ : Fin n → ℝ}
    (hgrad_pt_L2 : ∀ t, 1 ≤ t → ∀ i x, MemLp (fun ω ↦ gradEst i x (ξ t i ω)) 2 μP)
    (hgrad_var : ∀ t, 1 ≤ t → ∀ i x,
      ∫ ω, ‖gradEst i x (ξ t i ω) - gradient (F i) x‖ ^ 2 ∂μP ≤ (σ i) ^ 2)
    {D : Set (EuclideanSpace ℝ (Fin d))} {G : ℝ}
    (hZ_mem : ∀ s, 1 ≤ s → ∀ ω i, fedDecZ H z₁ gradEst W ξ S η s ω i ∈ D)
    (hgrad_energy : ∀ t, 1 ≤ t → ∀ i, ∀ x ∈ D,
      ∫ ω, ‖gradEst i x (ξ t i ω)‖ ^ 2 ∂μP ≤ G ^ 2)
    (hlam2 : (expectedMixGram μP (W 1)).secondEigenvalueAbs < 1)
    {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, ∑ i : Fin n, ‖fedDecZ H z₁ gradEst W ξ S η t ω i -
      fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω)‖ ^ 2 ∂μP ≤
      (η t) ^ 2 * 4 * fedDecAlpha (expectedMixGram μP (W 1)).secondEigenvalueAbs *
        (H : ℝ) * (n : ℝ) * G ^ 2 :=
  (consensus_drift_bounds H hH z₁ hF_smooth hgrad_meas hW_meas hW_ds hW_symm hW_iid hξ_meas
    hS_meas η hη_anti hη_step h_indep hgrad_pt_L2 hgrad_var hZ_mem hgrad_energy hlam2).1
    t ht

/-- Pre-broadcast consensus drift bound (`8_A2_proofs.tex:150, 164`):
`𝔼[∑ᵢ ‖xᵢᵗ - x̄ᵗ‖²] ≤ ηₜ² * 4 * α * H * n * G²` at synchronization rounds `2 ≤ t` with `H ∣ t`. -/
theorem bound_local_to_avg_x [IsProbabilityMeasure μP] [NeZero n]
    (H : ℕ) (hH : 1 ≤ H) (z₁ : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_smooth : ∀ i, TauCeti.HasLipschitzGrad L (F i) (gradient (F i)))
    {gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ i, Measurable (Function.uncurry (gradEst i)))
    {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} (hW_meas : ∀ t i j, Measurable fun ω ↦ W t ω i j)
    (hW_ds : ∀ t, 1 ≤ t → ∀ ω, W t ω ∈ doublyStochastic ℝ (Fin n))
    (hW_symm : ∀ t, 1 ≤ t → ∀ ω, (W t ω).IsSymm)
    (hW_iid : ∀ t, 1 ≤ t →
      IdentDistrib (fun ω (i j : Fin n) ↦ W t ω i j) (fun ω (i j : Fin n) ↦ W 1 ω i j) μP μP)
    {ξ : ℕ → Fin n → Ω → Ξ} (hξ_meas : ∀ t i, Measurable (ξ t i))
    {S : ℕ → Fin K → Ω → Fin n} (hS_meas : ∀ t l, Measurable (S t l))
    (η : ℕ → ℝ)
    (hη_anti : ∀ ⦃s₁ s₂⦄, 1 ≤ s₁ → s₁ ≤ s₂ → η s₂ ≤ η s₁)
    (hη_step : ∀ s, 1 ≤ s → η s ≤ 2 * η (s + H))
    (h_indep : iIndepFun (fedDecRandFamily W ξ S) μP)
    {σ : Fin n → ℝ}
    (hgrad_pt_L2 : ∀ t, 1 ≤ t → ∀ i x, MemLp (fun ω ↦ gradEst i x (ξ t i ω)) 2 μP)
    (hgrad_var : ∀ t, 1 ≤ t → ∀ i x,
      ∫ ω, ‖gradEst i x (ξ t i ω) - gradient (F i) x‖ ^ 2 ∂μP ≤ (σ i) ^ 2)
    {D : Set (EuclideanSpace ℝ (Fin d))} {G : ℝ}
    (hZ_mem : ∀ s, 1 ≤ s → ∀ ω i, fedDecZ H z₁ gradEst W ξ S η s ω i ∈ D)
    (hgrad_energy : ∀ t, 1 ≤ t → ∀ i, ∀ x ∈ D,
      ∫ ω, ‖gradEst i x (ξ t i ω)‖ ^ 2 ∂μP ≤ G ^ 2)
    (hlam2 : (expectedMixGram μP (W 1)).secondEigenvalueAbs < 1)
    {t : ℕ} (ht : 2 ≤ t) (hdvd : H ∣ t) :
    ∫ ω, ∑ i : Fin n, ‖fedDecX H z₁ gradEst W ξ S η t ω i -
      fedDecAvg n (fedDecX H z₁ gradEst W ξ S η t ω)‖ ^ 2 ∂μP ≤
      (η t) ^ 2 * 4 * fedDecAlpha (expectedMixGram μP (W 1)).secondEigenvalueAbs *
        (H : ℝ) * (n : ℝ) * G ^ 2 :=
  (consensus_drift_bounds H hH z₁ hF_smooth hgrad_meas hW_meas hW_ds hW_symm hW_iid hξ_meas
    hS_meas η hη_anti hη_step h_indep hgrad_pt_L2 hgrad_var hZ_mem hgrad_energy hlam2).2
    t ht hdvd

/-- Lemma 3 (`4_analysis.tex:71-75`):
at synchronization rounds `t ∈ ℋ` (`1 ≤ t`, `H ∣ t`) with antitone stepsizes satisfying
`η s ≤ 2 * η (s + H)` (which automatically implies `0 ≤ η s`),
`𝔼[‖x̄ᵗ - z̄ᵗ‖²] ≤ (K : ℝ)⁻¹ * ηₜ² * 4 * α * H * G²`. -/
theorem difference_averages [IsProbabilityMeasure μP] [NeZero n] [NeZero K]
    (H : ℕ) (hH : 1 ≤ H) (z₁ : EuclideanSpace ℝ (Fin d)) {L : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_smooth : ∀ i, TauCeti.HasLipschitzGrad L (F i) (gradient (F i)))
    {gradEst : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgrad_meas : ∀ i, Measurable (Function.uncurry (gradEst i)))
    {W : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} (hW_meas : ∀ t i j, Measurable fun ω ↦ W t ω i j)
    (hW_ds : ∀ t, 1 ≤ t → ∀ ω, W t ω ∈ doublyStochastic ℝ (Fin n))
    (hW_symm : ∀ t, 1 ≤ t → ∀ ω, (W t ω).IsSymm)
    (hW_iid : ∀ t, 1 ≤ t →
      IdentDistrib (fun ω (i j : Fin n) ↦ W t ω i j) (fun ω (i j : Fin n) ↦ W 1 ω i j) μP μP)
    {ξ : ℕ → Fin n → Ω → Ξ} (hξ_meas : ∀ t i, Measurable (ξ t i))
    {S : ℕ → Fin K → Ω → Fin n} (hS_meas : ∀ t l, Measurable (S t l))
    (hS_unif : ∀ t, 2 ≤ t → H ∣ t → ∀ l (i : Fin n), (μP (S t l ⁻¹' {i})).toReal = (n : ℝ)⁻¹)
    (η : ℕ → ℝ)
    (hη_anti : ∀ ⦃s₁ s₂⦄, 1 ≤ s₁ → s₁ ≤ s₂ → η s₂ ≤ η s₁)
    (hη_step : ∀ s, 1 ≤ s → η s ≤ 2 * η (s + H))
    (h_indep : iIndepFun (fedDecRandFamily W ξ S) μP)
    {σ : Fin n → ℝ}
    (hgrad_pt_L2 : ∀ t, 1 ≤ t → ∀ i x, MemLp (fun ω ↦ gradEst i x (ξ t i ω)) 2 μP)
    (hgrad_var : ∀ t, 1 ≤ t → ∀ i x,
      ∫ ω, ‖gradEst i x (ξ t i ω) - gradient (F i) x‖ ^ 2 ∂μP ≤ (σ i) ^ 2)
    {D : Set (EuclideanSpace ℝ (Fin d))} {G : ℝ}
    (hZ_mem : ∀ s, 1 ≤ s → ∀ ω i, fedDecZ H z₁ gradEst W ξ S η s ω i ∈ D)
    (hgrad_energy : ∀ t, 1 ≤ t → ∀ i, ∀ x ∈ D,
      ∫ ω, ‖gradEst i x (ξ t i ω)‖ ^ 2 ∂μP ≤ G ^ 2)
    (hlam2 : (expectedMixGram μP (W 1)).secondEigenvalueAbs < 1)
    {t : ℕ} (ht : 1 ≤ t) (hdvd : H ∣ t) :
    ∫ ω, ‖fedDecAvg n (fedDecX H z₁ gradEst W ξ S η t ω) -
      fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η t ω)‖ ^ 2 ∂μP ≤
      (K : ℝ)⁻¹ * (η t) ^ 2 * 4 *
        fedDecAlpha (expectedMixGram μP (W 1)).secondEigenvalueAbs * (H : ℝ) * G ^ 2 := by
  have hα : 0 ≤ fedDecAlpha (expectedMixGram μP (W 1)).secondEigenvalueAbs :=
    fedDecAlpha_nonneg (Matrix.secondEigenvalueAbs_nonneg _) hlam2
  rcases eq_or_lt_of_le ht with rfl | ht2
  · have h0 : ∀ ω : Ω, ‖fedDecAvg n (fedDecX H z₁ gradEst W ξ S η 1 ω) -
        fedDecAvg n (fedDecZ H z₁ gradEst W ξ S η 1 ω)‖ ^ 2 = 0 := fun ω ↦ by
      have hX : fedDecX H z₁ gradEst W ξ S η 1 ω = fun _ ↦ z₁ :=
        funext (fedDecX_one H z₁ gradEst W ξ S η ω)
      have hZ : fedDecZ H z₁ gradEst W ξ S η 1 ω = fun _ ↦ z₁ :=
        funext (fedDecZ_one H z₁ gradEst W ξ S η ω)
      rw [hX, hZ, sub_self, norm_zero, zero_pow (by decide)]
    simp only [h0, integral_zero]
    positivity
  · have hvar := integral_norm_fedDecAvg_sub_sq_eq H z₁ hF_smooth hgrad_meas hW_meas hW_ds
      hξ_meas hS_meas hS_unif η h_indep hgrad_pt_L2 hgrad_var ht2 hdvd
    have hdrift := bound_local_to_avg_x H hH z₁ hF_smooth hgrad_meas hW_meas hW_ds hW_symm hW_iid
      hξ_meas hS_meas η hη_anti hη_step h_indep hgrad_pt_L2 hgrad_var hZ_mem
      hgrad_energy hlam2 ht2 hdvd
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hmul := mul_le_mul_of_nonneg_left hdrift
      (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg K) (Nat.cast_nonneg n)))
    have hsum_int : ∀ i : Fin n, Integrable (fun ω ↦
        ‖fedDecX H z₁ gradEst W ξ S η t ω i -
          fedDecAvg n (fedDecX H z₁ gradEst W ξ S η t ω)‖ ^ 2) μP := by
      have hmem_t := memLp_fedDec_iterates_of_bounded_var H z₁ hF_smooth hgrad_meas hW_meas hW_ds
        hξ_meas hS_meas η h_indep hgrad_pt_L2 hgrad_var t
      have hAvgX_L2 := memLp_fedDecAvg_lc hmem_t.2.1
      intro i
      exact (memLp_two_iff_integrable_sq_norm
        ((hmem_t.2.1 i).sub hAvgX_L2).aestronglyMeasurable).mp ((hmem_t.2.1 i).sub hAvgX_L2)
    rw [integral_finset_sum_lc univ fun i _ ↦ hsum_int i] at hmul
    rw [← hvar] at hmul
    refine hmul.trans_eq ?_
    field_simp [hn0]

end LocalLemmas

end Papers.arxiv_2306_06715
