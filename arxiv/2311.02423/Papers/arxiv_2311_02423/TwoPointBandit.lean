module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Lotidis, Panayotis Mertikopoulos,
   Nicholas Bambos, Jose Blanchet, "Payoff-based learning with matrix multiplicative weights in
   quantum games", arXiv:2311.02423 (v1), https://arxiv.org/abs/2311.02423. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02423.TwoPointEst
public import Papers.arxiv_2311_02423.TwoPointProcess

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Theorem 2: Bandit MMW Regret Bounds with `(2PE)`

Formalizes Theorem 2 (`thm:2point`, `eq:rate-2point`, `Body/BMMW.tex:14-140`,
`Appendix/App-BMMW.tex:136-288`) for `arXiv:2311.02423v1` under standard Lean axioms: untuned and
tuned expected anchored-gap and Nikaido–Isoda saddle-gap convergence bounds, plus a concrete
2-qubit zero-sum witness.
-/

public section
noncomputable section
open scoped BigOperators Matrix MatrixOrder ComplexOrder Matrix.Norms.Frobenius
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2311_02423

section Helpers

private lemma cont_sum {α β γ : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset γ) {f : γ → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma int_sum {Ω E α : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω}
    (s : Finset α) {f : α → Ω → E} (hf : ∀ a ∈ s, Integrable (f a) μ) :
    Integrable (fun ω ↦ ∑ a ∈ s, f a ω) μ :=
  MeasureTheory.integrable_finsetSum s hf

private lemma integral_sum {Ω E α : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure Ω} (s : Finset α) {f : α → Ω → E}
    (hf : ∀ a ∈ s, Integrable (f a) μ) :
    ∫ ω, ∑ a ∈ s, f a ω ∂μ = ∑ a ∈ s, ∫ ω, f a ω ∂μ :=
  MeasureTheory.integral_finsetSum s hf

private lemma abs_re_trace_mul_le_norm {m : Type*} [Fintype m] (A B : Matrix m m ℂ) :
    |RCLike.re (A * B).trace| ≤ ‖A‖ * ‖B‖ := by
  have hct : ‖Aᴴ‖ = ‖A‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg A),
      Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq,
      Finset.sum_comm]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp [Complex.normSq_conj]
  rw [show (A * B).trace = inner ℂ Aᴴ B by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_conjTranspose]]
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm Aᴴ B).trans_eq (by rw [hct]))

private lemma abs_sum_re_trace_mul_le_norm {ι : Type*} [Fintype ι] {d : ι → Type*}
    [∀ i, Fintype (d i)] (A B : JointMatrix d) :
    |∑ i : ι, RCLike.re (A i * B i).trace| ≤ ‖A‖ * ‖B‖ := by
  have h1 := (Finset.abs_sum_le_sum_abs _ _).trans <|
    Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ abs_re_trace_mul_le_norm (A i) (B i)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (‖A ·‖) (‖B ·‖)
  rw [← PiLp.norm_sq_eq_of_L2 (x := A), ← PiLp.norm_sq_eq_of_L2 (x := B), ← mul_pow] at hcs
  have hnn : 0 ≤ ∑ i : ι, ‖A i‖ * ‖B i‖ :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  exact h1.trans (by nlinarith [mul_nonneg (norm_nonneg A) (norm_nonneg B)])

private lemma sm_jm_sub {Ω ι : Type*} {d : ι → Type*} {m : MeasurableSpace Ω}
    {f g : Ω → JointMatrix d} (hf : StronglyMeasurable[m] f) (hg : StronglyMeasurable[m] g) :
    StronglyMeasurable[m] (fun ω ↦ f ω - g ω) :=
  ((PiLp.continuous_toLp 2 (fun i ↦ Matrix (d i) (d i) ℂ)).comp <| continuous_pi fun i ↦
    ((PiLp.continuous_apply 2 (fun j ↦ Matrix (d j) (d j) ℂ) i).comp continuous_fst).sub
      ((PiLp.continuous_apply 2 (fun j ↦ Matrix (d j) (d j) ℂ) i).comp continuous_snd))
    |>.comp_stronglyMeasurable (hf.prodMk hg)

private lemma sm_jm_smul {Ω ι : Type*} {d : ι → Type*} {m : MeasurableSpace Ω}
    {f : Ω → JointMatrix d} (c : ℝ) (hf : StronglyMeasurable[m] f) :
    StronglyMeasurable[m] (fun ω ↦ c • f ω) :=
  ((PiLp.continuous_toLp 2 (fun i ↦ Matrix (d i) (d i) ℂ)).comp <| continuous_pi fun i ↦
    continuous_const.smul (PiLp.continuous_apply 2 (fun j ↦ Matrix (d j) (d j) ℂ) i))
    |>.comp_stronglyMeasurable hf

private lemma sm_jm_sum {Ω ι α : Type*} {d : ι → Type*} {m : MeasurableSpace Ω} (s : Finset α)
    {f : α → Ω → JointMatrix d} (hf : ∀ a ∈ s, StronglyMeasurable[m] (f a)) :
    StronglyMeasurable[m] (fun ω ↦ ∑ a ∈ s, f a ω) := by
  rw [show (fun ω ↦ ∑ a ∈ s, f a ω) = ∑ a ∈ s, f a from
    funext fun _ ↦ (Finset.sum_apply _ _ _).symm]
  refine Finset.sum_induction _ (fun g ↦ StronglyMeasurable[m] g) (fun _ _ h1 h2 ↦ ?_)
    stronglyMeasurable_const hf
  exact ((PiLp.continuous_toLp 2 (fun i ↦ Matrix (d i) (d i) ℂ)).comp <| continuous_pi fun i ↦
    ((PiLp.continuous_apply 2 (fun j ↦ Matrix (d j) (d j) ℂ) i).comp continuous_fst).add
      ((PiLp.continuous_apply 2 (fun j ↦ Matrix (d j) (d j) ℂ) i).comp continuous_snd))
    |>.comp_stronglyMeasurable (h1.prodMk h2)

private lemma continuous_re_trace_mul {ι : Type*} {d : ι → Type*} [∀ i, Fintype (d i)] (i : ι) :
    Continuous (fun pq : JointMatrix d × JointMatrix d ↦ RCLike.re (pq.1 i * pq.2 i).trace) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, RCLike.re_to_complex]
  have hc (a b : d i) : Continuous (fun Y : JointMatrix d ↦ Y i a b) :=
    (continuous_apply b).comp <| (continuous_apply a).comp (PiLp.continuous_apply 2 _ i)
  exact Complex.continuous_re.comp <| cont_sum _ fun a _ ↦ cont_sum _ fun b _ ↦
    ((hc a b).comp continuous_fst).mul ((hc b a).comp continuous_snd)

private lemma norm_le_sqrt_two_of_mem_jointSpectraplex {d : Fin 2 → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] {X : JointMatrix d}
    (hX : X ∈ jointSpectraplex d) : ‖X‖ ≤ Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg X), PiLp.norm_sq_eq_of_L2]
  exact Real.sqrt_le_sqrt <| (Finset.sum_le_sum fun i _ ↦
    (isDensityMatrix_of_mem_jointSpectraplex hX i).frobenius_norm_sq_le_one).trans_eq (by simp)

end Helpers

section TheoremTwo

variable {d : Fin 2 → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Nontrivial (d i)]
variable {Outcomes : Type*} [Fintype Outcomes] {G : QuantumGame (Fin 2) d Outcomes}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

omit [∀ i, Nontrivial (d i)] in
private lemma avgTwoPointEst_isHermitian (G : QuantumGame (Fin 2) d Outcomes) (δ : ℝ)
    (X : JointMatrix d) (i : Fin 2) : (avgTwoPointEst G δ X i).IsHermitian := by
  rw [avgTwoPointEst_def, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
    Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial]
  congr 1; exact Finset.sum_induction _ (fun M : Matrix (d i) (d i) ℂ ↦ M.IsHermitian)
    (fun _ _ h1 h2 ↦ h1.add h2) Matrix.isHermitian_zero fun q _ ↦
      twoPointEst_isHermitian G δ X q.1 q.2 i

omit [∀ i, Nontrivial (d i)] in
private lemma continuous_twoPointEst_fixed (δ : ℝ) (q : TwoPointSample d) :
    Continuous (fun X : JointMatrix d ↦ twoPointEst G δ X q.1 q.2) := by
  have hpq (c : ℝ) : Continuous (fun X ↦ jointPivot d X δ + c • twoPointDir q.1 q.2) := by
    rw [show (fun X ↦ jointPivot d X δ + c • twoPointDir q.1 q.2) = fun X ↦
      WithLp.toLp 2 (fun i ↦ pivotMatrix (d i) (X i) δ + c • twoPointDir q.1 q.2 i) from
      funext fun _ ↦ by ext i a b; simp]
    refine (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ ?_
    simp only [pivotMatrix_def]
    exact ((PiLp.continuous_apply 2 _ i).add ((continuous_const (y := δ / safetyRadius (d i))).smul
      (continuous_const.sub (PiLp.continuous_apply 2 _ i)))).add continuous_const
  simp_rw [show (fun X ↦ twoPointEst G δ X q.1 q.2) = fun X ↦ WithLp.toLp 2 fun i ↦
      twoPointEst G δ X q.1 q.2 i from rfl, twoPointEst_apply, twoPointQueryPlus_def,
    twoPointQueryMinus_def, sub_eq_add_neg, ← neg_smul]
  exact (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦
    ((continuous_const.mul <| ((G.continuous_expectedPayoff i).comp (hpq δ)).sub
      ((G.continuous_expectedPayoff i).comp (hpq (-δ))))).smul continuous_const

omit [∀ i, Nontrivial (d i)] in
private lemma norm_twoPointEst_le_two (G : QuantumGame (Fin 2) d Outcomes) {G_lip δ : ℝ}
    (hG_nn : 0 ≤ G_lip)
    (hLip : ∀ i, ∀ X ∈ jointSpectraplex d, ∀ X' ∈ jointSpectraplex d,
      |G.expectedPayoff i X - G.expectedPayoff i X'| ≤ G_lip * ‖X - X'‖)
    (hδ0 : 0 < δ) (hδr : ∀ i, δ ≤ safetyRadius (d i)) {X : JointMatrix d}
    (hX : X ∈ jointSpectraplex d) (q : TwoPointSample d) :
    ‖twoPointEst G δ X q.1 q.2‖ ≤ 2 * (maxTangentDim d : ℝ) * G_lip := by
  have hsq := norm_twoPointEst_sq_le G hG_nn hLip hδ0 hδr hX q.1 q.2
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hsq
  nlinarith [norm_nonneg (twoPointEst G δ X q.1 q.2),
    show 0 ≤ 2 * (maxTangentDim d : ℝ) * G_lip by positivity]

omit [∀ i, Nontrivial (d i)] in
private lemma norm_noise_le (G : QuantumGame (Fin 2) d Outcomes) {G_lip δ : ℝ} (hG_nn : 0 ≤ G_lip)
    (hLip : ∀ i, ∀ X ∈ jointSpectraplex d, ∀ X' ∈ jointSpectraplex d,
      |G.expectedPayoff i X - G.expectedPayoff i X'| ≤ G_lip * ‖X - X'‖)
    (hδ0 : 0 < δ) (hδr : ∀ i, δ ≤ safetyRadius (d i)) {X : JointMatrix d}
    (hX : X ∈ jointSpectraplex d) (q : TwoPointSample d) :
    ‖twoPointEst G δ X q.1 q.2 - avgTwoPointEst G δ X‖ ≤ 4 * (maxTangentDim d : ℝ) * G_lip := by
  have _ : Nonempty (TwoPointSample d) := ⟨q⟩
  have hcp : (0 : ℝ) < Fintype.card (TwoPointSample d) := Nat.cast_pos.mpr Fintype.card_pos
  have havg : ‖avgTwoPointEst G δ X‖ ≤ 2 * (maxTangentDim d : ℝ) * G_lip := by
    rw [avgTwoPointEst_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hcp.le)]
    exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans <| Finset.sum_le_sum fun r _ ↦
      norm_twoPointEst_le_two G hG_nn hLip hδ0 hδr hX r) (inv_nonneg.mpr hcp.le)).trans_eq <| by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hcp.ne', one_mul]
  linarith [norm_sub_le (twoPointEst G δ X q.1 q.2) (avgTwoPointEst G δ X),
    norm_twoPointEst_le_two G hG_nn hLip hδ0 hδr hX q]

private lemma integrable_sum_re_trace_mul (proc : TwoPointProcess G Ω) {A B : Ω → JointMatrix d}
    (hA : StronglyMeasurable A) (hB : StronglyMeasurable B) {CA CB : ℝ}
    (hAn : ∀ ω, ‖A ω‖ ≤ CA) (hBn : ∀ ω, ‖B ω‖ ≤ CB) :
    Integrable (fun ω ↦ ∑ i : Fin 2, RCLike.re (A ω i * B ω i).trace) proc.μ := by
  let _ : IsProbabilityMeasure proc.μ := proc.isProb
  exact Integrable.of_bound (Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
    (continuous_re_trace_mul i).comp_stronglyMeasurable (hA.prodMk hB)).aestronglyMeasurable
    (max CA 0 * max CB 0) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_sum_re_trace_mul_le_norm (A ω) (B ω)).trans <| mul_le_mul
        ((hAn ω).trans (le_max_left _ _)) ((hBn ω).trans (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _))

private lemma stronglyMeasurable_avgTwoPointEst (proc : TwoPointProcess G Ω) (t : ℕ) (δ : ℝ) :
    StronglyMeasurable[proc.ℱ t] (fun ω ↦ avgTwoPointEst G δ (proc.primalSeq ω t)) := by
  rw [show (fun ω ↦ avgTwoPointEst G δ (proc.primalSeq ω t)) = fun ω ↦
      (Fintype.card (TwoPointSample d) : ℝ)⁻¹ •
        ∑ q : TwoPointSample d, twoPointEst G δ (proc.primalSeq ω t) q.1 q.2 from
    funext fun ω ↦ avgTwoPointEst_def G δ (proc.primalSeq ω t)]
  exact sm_jm_smul _ <| sm_jm_sum Finset.univ fun q _ ↦
    (continuous_twoPointEst_fixed (G := G) δ q).comp_stronglyMeasurable
      (proc.primalSeq_stronglyMeasurable t)

private lemma integral_noise_inner_eq_zero (proc : TwoPointProcess G Ω) (t : ℕ)
    (W : Ω → JointMatrix d) (hW_meas : StronglyMeasurable[proc.ℱ t] W)
    (hW_bdd : ∃ C, ∀ ω, ‖W ω‖ ≤ C) :
    ∫ ω, ∑ i : Fin 2, RCLike.re ((proc.estSeq ω t i -
        avgTwoPointEst G (proc.δ t) (proc.primalSeq ω t) i) * W ω i).trace ∂proc.μ = 0 := by
  let _ : IsProbabilityMeasure proc.μ := proc.isProb
  obtain ⟨CW, hCW⟩ := hW_bdd
  obtain ⟨_, G_lip, _, _, hG_nn, _, _, _, hLip, _⟩ := G.exists_payoff_bounds
  have hdiff_m (q : TwoPointSample d) : StronglyMeasurable[proc.ℱ t]
      (fun ω ↦ twoPointEst G (proc.δ t) (proc.primalSeq ω t) q.1 q.2 -
        avgTwoPointEst G (proc.δ t) (proc.primalSeq ω t)) :=
    sm_jm_sub ((continuous_twoPointEst_fixed (G := G) (proc.δ t) q).comp_stronglyMeasurable
      (proc.primalSeq_stronglyMeasurable t)) (stronglyMeasurable_avgTwoPointEst proc t (proc.δ t))
  have hce := proc.condExp_sample_ae_eq t
    (fun ω q ↦ ∑ i : Fin 2, RCLike.re ((twoPointEst G (proc.δ t) (proc.primalSeq ω t) q.1 q.2 -
        avgTwoPointEst G (proc.δ t) (proc.primalSeq ω t)) i * W ω i).trace)
    (fun q ↦ Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
      (continuous_re_trace_mul i).comp_stronglyMeasurable ((hdiff_m q).prodMk hW_meas))
    (fun q ↦ integrable_sum_re_trace_mul proc ((hdiff_m q).mono (proc.ℱ.le t))
      (hW_meas.mono (proc.ℱ.le t)) (fun ω ↦ norm_noise_le G hG_nn hLip (proc.δ_pos t) (proc.δ_le t)
        (proc.primalSeq_mem_jointSpectraplex ω t) q) hCW)
  simp_rw [← PiLp.sub_apply, TwoPointProcess.estSeq_def]; rw [← integral_condExp (proc.ℱ.le t)]
  refine integral_eq_zero_of_ae (hce.trans (Filter.Eventually.of_forall fun ω ↦ ?_))
  dsimp only; rw [Pi.zero_apply, Finset.sum_comm, Finset.sum_eq_zero, smul_zero]; intro i _
  have _ := nonempty_twoPointSample d
  have hcp : (0 : ℝ) < Fintype.card (TwoPointSample d) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ q : TwoPointSample d, twoPointEst G (proc.δ t) (proc.primalSeq ω t) q.1 q.2 i =
      (Fintype.card (TwoPointSample d) : ℝ) •
        avgTwoPointEst G (proc.δ t) (proc.primalSeq ω t) i := by
    rw [avgTwoPointEst_def, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_smul,
      mul_inv_cancel₀ hcp.ne', one_smul]
  simp_rw [PiLp.sub_apply]
  rw [← map_sum, ← Matrix.trace_sum, ← Finset.sum_mul, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, hsum, sub_self, zero_mul,
    Matrix.trace_zero, map_zero]

omit [∀ i, Nontrivial (d i)] in
private lemma abs_anchoredGap_le_two_mul_B {B : ℝ}
    (hB : ∀ i, ∀ X ∈ jointSpectraplex d, |G.expectedPayoff i X| ≤ B)
    {P X : JointMatrix d} (hP : P ∈ jointSpectraplex d) (hX : X ∈ jointSpectraplex d) :
    |G.anchoredGap P X| ≤ 2 * B := by
  have h0 := hB 0 (WithLp.toLp 2 (Function.update X.ofLp 0 (P 0)))
    (mem_jointSpectraplex_of_forall fun j ↦ by
      fin_cases j <;> [exact isDensityMatrix_of_mem_jointSpectraplex hP 0;
        exact isDensityMatrix_of_mem_jointSpectraplex hX 1])
  have h1 := hB 0 (WithLp.toLp 2 (Function.update X.ofLp 1 (P 1)))
    (mem_jointSpectraplex_of_forall fun j ↦ by
      fin_cases j <;> [exact isDensityMatrix_of_mem_jointSpectraplex hX 0;
        exact isDensityMatrix_of_mem_jointSpectraplex hP 1])
  rw [QuantumGame.anchoredGap_def, QuantumGame.loss_def, QuantumGame.loss_def]
  exact (abs_sub _ _).trans (by linarith)

private lemma anchoredGap_ergodicAvg_twoPoint_pointwise_le (hZS : G.IsZeroSum)
    (proc : TwoPointProcess G Ω) {G_lip L γ δ : ℝ} (hG_nn : 0 ≤ G_lip) (hL_nn : 0 ≤ L)
    (hγ_pos : 0 < γ)
    (hLip : ∀ i, ∀ X ∈ jointSpectraplex d, ∀ X' ∈ jointSpectraplex d,
      |G.expectedPayoff i X - G.expectedPayoff i X'| ≤ G_lip * ‖X - X'‖)
    (hSmooth : ∀ i, ∀ X ∈ jointSpectraplex d, ∀ X' ∈ jointSpectraplex d,
      ‖G.payoffGrad i X - G.payoffGrad i X'‖ ≤ L * ‖X - X'‖)
    (hY₀ : ∀ ω, proc.Y₀ ω = 0) (hγ : ∀ t, proc.γ t = γ) (hδ : ∀ t, proc.δ t = δ)
    {T : ℕ} (hT : 0 < T) {P : JointMatrix d} (hP : P ∈ jointSpectraplex d) (ω : Ω) :
    G.anchoredGap P (ergodicAvg (proc.primalSeq ω) T) ≤
      Real.log ((Fintype.card (d 0) : ℝ) * Fintype.card (d 1)) / (γ * T) +
        8 * (maxTangentDim d : ℝ) ^ 2 * G_lip ^ 2 * γ + 16 * (maxTangentDim d : ℝ) * L * δ +
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∑ i : Fin 2,
          RCLike.re ((proc.estSeq ω t i - avgTwoPointEst G δ (proc.primalSeq ω t) i) *
            (proc.primalSeq ω t i - P i)).trace := by
  have hδ0 : 0 < δ := hδ 0 ▸ proc.δ_pos 0
  have hδr : ∀ i, δ ≤ safetyRadius (d i) := fun i ↦ hδ 0 ▸ proc.δ_le 0 i
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  set X := proc.primalSeq ω; set A := avgTwoPointEst G δ; set D : ℝ := (maxTangentDim d : ℝ)
  set H : ℝ := Real.log ((Fintype.card (d 0) : ℝ) * Fintype.card (d 1))
  have htele := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ show
      jointRealRelativeEntropy P (X (t + 1)) - jointRealRelativeEntropy P (X t) ≤
      γ * (∑ i : Fin 2, RCLike.re (proc.estSeq ω t i * (X t i - P i)).trace) +
      (γ ^ 2 / 2) * (4 * D ^ 2 * G_lip ^ 2) by
    have hms := jointRealRelativeEntropy_mmwPrimalSeq_succ_le (γ := proc.γ) (Vhat := proc.estSeq ω)
      hP (proc.Y₀_herm ω) (fun s i ↦ by
        rw [TwoPointProcess.estSeq_def]; exact twoPointEst_isHermitian G _ _ _ _ i) t
    simp_rw [← proc.primalSeq_eq_mmwPrimalSeq ω, hγ t] at hms
    have hsq := norm_twoPointEst_sq_le G hG_nn hLip hδ0 hδr
      (proc.primalSeq_mem_jointSpectraplex ω t) (proc.dirIdx t ω) (proc.sign t ω)
    rw [← hδ t, ← TwoPointProcess.estSeq_def] at hsq
    simp only [Fintype.card_fin, Nat.cast_ofNat] at hsq; nlinarith [sq_nonneg γ]
  rw [Finset.sum_range_sub (fun t ↦ jointRealRelativeEntropy P (X t)), Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htele
  have hH_nn := jointRealRelativeEntropy_nonneg hP (proc.primalSeq_mem_jointSpectraplex ω T)
    (by rw [TwoPointProcess.primalSeq_def]; exact posDef_jointMmwMap (proc.dualSeq_isHermitian ω T))
  have hH_init : jointRealRelativeEntropy P (X 0) ≤ H := by
    rw [show X 0 = jointMmwMap 0 by
      dsimp only [X]; rw [TwoPointProcess.primalSeq_def, TwoPointProcess.dualSeq_zero, hY₀ ω]]
    have h0 := jointRealRelativeEntropy_jointMmwMap_zero_le hP
    rwa [Fin.sum_univ_two, ← Real.log_mul (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at h0
  have hsum_bias : ∑ t ∈ Finset.range T, ∑ i : Fin 2,
      RCLike.re ((G.payoffGrad i (X t) - A (X t) i) * (P i - X t i)).trace ≤
      (T : ℝ) * (16 * D * L * δ) := by
    refine (Finset.sum_le_sum fun t _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    have hXt := proc.primalSeq_mem_jointSpectraplex ω t
    have hrew : ∑ i : Fin 2, RCLike.re ((G.payoffGrad i (X t) - A (X t) i) * (P i - X t i)).trace =
        ∑ i : Fin 2, RCLike.re ((jointProjTraceless (G.jointPayoffGrad (X t)) - A (X t)) i *
          (P - X t) i).trace := Finset.sum_congr rfl fun i _ ↦ by
      rw [sub_mul, Matrix.trace_sub, map_sub, (re_trace_projTraceless_mul_sub_of_isDensityMatrix
        (G.payoffGrad_isHermitian i fun j ↦
          (isDensityMatrix_of_mem_jointSpectraplex hXt j).isHermitian)
        (isDensityMatrix_of_mem_jointSpectraplex hP i)
        (isDensityMatrix_of_mem_jointSpectraplex hXt i)).symm, PiLp.sub_apply, PiLp.sub_apply,
        jointProjTraceless_apply, QuantumGame.jointPayoffGrad_apply, sub_mul, Matrix.trace_sub,
        map_sub]
    have hcs := (le_abs_self _).trans (abs_sum_re_trace_mul_le_norm
      (jointProjTraceless (G.jointPayoffGrad (X t)) - A (X t)) (P - X t))
    have hbn := norm_avg_twoPointEst_sub_projTraceless_le G hL_nn hSmooth hδ0 hδr hXt
    simp only [Fintype.card_fin, Nat.cast_ofNat] at hbn; rw [norm_sub_rev] at hcs
    have hPX : ‖P - X t‖ ≤ 2 := by
      have h := norm_sub_le_sqrt_two_mul_card_of_mem_jointSpectraplex hP hXt
      simp only [Fintype.card_fin, Nat.cast_ofNat] at h
      simpa [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using h
    rw [hrew]
    calc _ ≤ ((1 / 2 : ℝ) * D * L * 2 * δ) * 2 :=
          hcs.trans (mul_le_mul hbn hPX (norm_nonneg _) (by positivity))
      _ ≤ _ := by linarith [show (0 : ℝ) ≤ D * L * δ by positivity]
  have hsum_est : -(∑ t ∈ Finset.range T, ∑ i : Fin 2,
      RCLike.re (proc.estSeq ω t i * (X t i - P i)).trace) ≤
      H / γ + (T : ℝ) * (8 * D ^ 2 * G_lip ^ 2 * γ) := by
    rw [← mul_le_mul_iff_right₀ hγ_pos]
    exact (show γ * (-(∑ t ∈ Finset.range T, ∑ i : Fin 2,
        RCLike.re (proc.estSeq ω t i * (X t i - P i)).trace)) ≤
        H + (T : ℝ) * (8 * D ^ 2 * G_lip ^ 2 * γ ^ 2) by
      nlinarith [sq_nonneg (D * G_lip * γ)]).trans_eq (by field_simp [hγ_pos.ne'])
  have hdecomp : ∑ t ∈ Finset.range T, ∑ i : Fin 2,
        RCLike.re (G.payoffGrad i (X t) * (P i - X t i)).trace =
      (∑ t ∈ Finset.range T, ∑ i : Fin 2,
        RCLike.re ((G.payoffGrad i (X t) - A (X t) i) * (P i - X t i)).trace) +
      (∑ t ∈ Finset.range T, ∑ i : Fin 2,
        RCLike.re ((proc.estSeq ω t i - A (X t) i) * (X t i - P i)).trace) -
      ∑ t ∈ Finset.range T, ∑ i : Fin 2, RCLike.re (proc.estSeq ω t i * (X t i - P i)).trace := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sub_mul, sub_mul, show P i - X t i = -(X t i - P i) by abel, mul_neg, mul_neg,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_neg, Matrix.trace_neg, map_sub, map_sub,
      map_neg, map_neg]; ring
  rw [hZS.anchoredGap_ergodicAvg_eq P X T, hdecomp]
  have htot : (∑ t ∈ Finset.range T, ∑ i : Fin 2, RCLike.re ((G.payoffGrad i (X t) - A (X t) i) *
          (P i - X t i)).trace) +
      (∑ t ∈ Finset.range T, ∑ i : Fin 2, RCLike.re ((proc.estSeq ω t i - A (X t) i) *
          (X t i - P i)).trace) -
      ∑ t ∈ Finset.range T, ∑ i : Fin 2, RCLike.re (proc.estSeq ω t i * (X t i - P i)).trace ≤
      H / γ + (T : ℝ) * (8 * D ^ 2 * G_lip ^ 2 * γ) + (T : ℝ) * (16 * D * L * δ) +
      ∑ t ∈ Finset.range T, ∑ i : Fin 2, RCLike.re ((proc.estSeq ω t i - A (X t) i) *
        (X t i - P i)).trace := by linarith
  refine (mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hT_pos.le)).trans_eq ?_
  field_simp [hγ_pos.ne', hT_pos.ne']

private lemma tuned_main_term_eq {D G_lip L H T : ℝ} (hD : 0 < D) (hG : 0 < G_lip) (hL : 0 < L)
    (hH : 0 < H) (hT : 0 < T) :
    let s := Real.sqrt (H / (8 * T))
    H / (((D * G_lip)⁻¹ * s) * T) + 8 * D ^ 2 * G_lip ^ 2 * ((D * G_lip)⁻¹ * s) +
      16 * D * L * ((G_lip / L) * s) = 8 * D * G_lip * Real.sqrt (2 * H / T) := by
  intro s; have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_rel : Real.sqrt (2 * H / T) = 4 * s := by
    rw [show 2 * H / T = 16 * (H / (8 * T)) by ring, Real.sqrt_mul (by norm_num),
      show Real.sqrt 16 = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hs_sq : s ^ 2 = H / (8 * T) := Real.sq_sqrt (by positivity)
  rw [hsqrt_rel]; field_simp [hD.ne', hG.ne', hL.ne', hT.ne', hs.ne']
  nlinarith [hs_sq, show s ^ 2 * (8 * T) = H by rw [hs_sq]; field_simp [hT.ne']]

private lemma stronglyMeasurable_ergodicAvg (proc : TwoPointProcess G Ω) (T : ℕ) :
    StronglyMeasurable (fun ω ↦ ergodicAvg (proc.primalSeq ω) T) := by
  rw [show (fun ω ↦ ergodicAvg (proc.primalSeq ω) T) = fun ω ↦
      (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, proc.primalSeq ω t from
    funext fun ω ↦ ergodicAvg_def (proc.primalSeq ω) T]
  exact sm_jm_smul _ <| sm_jm_sum (Finset.range T) fun t _ ↦
    (proc.primalSeq_stronglyMeasurable t).mono (proc.ℱ.le t)

/-- **Theorem 2 (`thm:2point`), untuned anchored-gap form**. -/
theorem twoPoint_expected_anchoredGap_le (hZS : G.IsZeroSum) (proc : TwoPointProcess G Ω)
    {G_lip L γ δ : ℝ} (hG_nn : 0 ≤ G_lip) (hL_nn : 0 ≤ L) (hγ_pos : 0 < γ)
    (hLip : ∀ i, ∀ X ∈ jointSpectraplex d, ∀ X' ∈ jointSpectraplex d,
      |G.expectedPayoff i X - G.expectedPayoff i X'| ≤ G_lip * ‖X - X'‖)
    (hSmooth : ∀ i, ∀ X ∈ jointSpectraplex d, ∀ X' ∈ jointSpectraplex d,
      ‖G.payoffGrad i X - G.payoffGrad i X'‖ ≤ L * ‖X - X'‖)
    (hY₀ : ∀ ω, proc.Y₀ ω = 0) (hγ : ∀ t, proc.γ t = γ) (hδ : ∀ t, proc.δ t = δ)
    {T : ℕ} (hT : 0 < T) {Xstar : JointMatrix d} (hXstar : Xstar ∈ jointSpectraplex d) :
    ∫ ω, G.anchoredGap Xstar (ergodicAvg (proc.primalSeq ω) T) ∂proc.μ ≤
      Real.log ((Fintype.card (d 0) : ℝ) * Fintype.card (d 1)) / (γ * T) +
        8 * (maxTangentDim d : ℝ) ^ 2 * G_lip ^ 2 * γ + 16 * (maxTangentDim d : ℝ) * L * δ := by
  let _ : IsProbabilityMeasure proc.μ := proc.isProb
  have hδ0 : 0 < δ := hδ 0 ▸ proc.δ_pos 0
  have hδr : ∀ i, δ ≤ safetyRadius (d i) := fun i ↦ hδ 0 ▸ proc.δ_le 0 i
  set C₀ : ℝ := Real.log ((Fintype.card (d 0) : ℝ) * Fintype.card (d 1)) / (γ * T) +
    8 * (maxTangentDim d : ℝ) ^ 2 * G_lip ^ 2 * γ + 16 * (maxTangentDim d : ℝ) * L * δ
  let N : ℕ → Ω → ℝ := fun t ω ↦ ∑ i : Fin 2, RCLike.re
    ((proc.estSeq ω t - avgTwoPointEst G δ (proc.primalSeq ω t)) i *
      (proc.primalSeq ω t - Xstar) i).trace
  have hW_meas (t : ℕ) : StronglyMeasurable[proc.ℱ t] (fun ω ↦ proc.primalSeq ω t - Xstar) :=
    sm_jm_sub (proc.primalSeq_stronglyMeasurable t) stronglyMeasurable_const
  have hW_bd (t : ℕ) (ω : Ω) : ‖proc.primalSeq ω t - Xstar‖ ≤ 2 * Real.sqrt 2 := by
    linarith [norm_sub_le (proc.primalSeq ω t) Xstar,
      norm_le_sqrt_two_of_mem_jointSpectraplex (proc.primalSeq_mem_jointSpectraplex ω t),
      norm_le_sqrt_two_of_mem_jointSpectraplex hXstar]
  have hN_int (t : ℕ) : Integrable (N t) proc.μ :=
    integrable_sum_re_trace_mul proc (sm_jm_sub ((proc.estSeq_stronglyMeasurable t).mono
      (proc.ℱ.le (t + 1))) ((stronglyMeasurable_avgTwoPointEst proc t δ).mono (proc.ℱ.le t)))
      ((hW_meas t).mono (proc.ℱ.le t)) (fun ω ↦ by
        simpa only [TwoPointProcess.estSeq_def, hδ t] using norm_noise_le G hG_nn hLip hδ0 hδr
          (proc.primalSeq_mem_jointSpectraplex ω t) (proc.dirIdx t ω, proc.sign t ω)) (hW_bd t)
  have hgap_int :
      Integrable (fun ω ↦ G.anchoredGap Xstar (ergodicAvg (proc.primalSeq ω) T)) proc.μ := by
    have hupd (i : Fin 2) : Continuous (fun X : JointMatrix d ↦
        WithLp.toLp 2 (Function.update X.ofLp i (Xstar i))) :=
      (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun j ↦ by
        by_cases hji : j = i
        · subst hji; simpa only [Function.update_self] using continuous_const
        · simpa only [Function.update_of_ne hji] using PiLp.continuous_apply 2 _ j
    obtain ⟨B, _, _, _, _, _, _, hB_pay, _, _⟩ := G.exists_payoff_bounds
    have hmeas :
        StronglyMeasurable (fun ω ↦ G.anchoredGap Xstar (ergodicAvg (proc.primalSeq ω) T)) := by
      simp_rw [QuantumGame.anchoredGap_def, QuantumGame.loss_def]
      exact (((G.continuous_expectedPayoff 0).comp (hupd 0)).sub
        ((G.continuous_expectedPayoff 0).comp (hupd 1))).comp_stronglyMeasurable
          (stronglyMeasurable_ergodicAvg proc T)
    exact Integrable.of_bound hmeas.aestronglyMeasurable (2 * B)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact abs_anchoredGap_le_two_mul_B hB_pay hXstar
          (ergodicAvg_mem_jointSpectraplex hT fun t _ ↦ proc.primalSeq_mem_jointSpectraplex ω t))
  have hsum_int : Integrable (fun ω ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, N t ω) proc.μ :=
    (int_sum (Finset.range T) fun t _ ↦ hN_int t).const_mul _
  have hrhs_int : Integrable (fun ω ↦ C₀ + (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, N t ω) proc.μ :=
    (integrable_const C₀).add hsum_int
  have hmono := integral_mono hgap_int hrhs_int fun ω ↦ by
    simpa only [N, PiLp.sub_apply] using anchoredGap_ergodicAvg_twoPoint_pointwise_le hZS proc
      hG_nn hL_nn hγ_pos hLip hSmooth hY₀ hγ hδ hT hXstar ω
  have hN_zero (t : ℕ) : ∫ ω, N t ω ∂proc.μ = 0 := by
    simpa only [N, hδ t, PiLp.sub_apply] using integral_noise_inner_eq_zero proc t
      (fun ω ↦ proc.primalSeq ω t - Xstar) (hW_meas t) ⟨2 * Real.sqrt 2, hW_bd t⟩
  rw [integral_add (integrable_const C₀) hsum_int, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_sum _ fun t _ ↦ hN_int t] at hmono
  simpa [hN_zero] using hmono

/-- **Theorem 2 (`thm:2point`, `eq:rate-2point`)**: tuned expected anchored duality gap bound. -/
theorem twoPoint_expected_anchoredGap_tuned_le (hZS : G.IsZeroSum) (proc : TwoPointProcess G Ω)
    {G_lip L : ℝ} (hG_pos : 0 < G_lip) (hL_pos : 0 < L)
    (hLip : ∀ i, ∀ X ∈ jointSpectraplex d, ∀ X' ∈ jointSpectraplex d,
      |G.expectedPayoff i X - G.expectedPayoff i X'| ≤ G_lip * ‖X - X'‖)
    (hSmooth : ∀ i, ∀ X ∈ jointSpectraplex d, ∀ X' ∈ jointSpectraplex d,
      ‖G.payoffGrad i X - G.payoffGrad i X'‖ ≤ L * ‖X - X'‖)
    (hY₀ : ∀ ω, proc.Y₀ ω = 0) {T : ℕ} (hT : 0 < T)
    (hγ : ∀ t, proc.γ t = ((maxTangentDim d : ℝ) * G_lip)⁻¹ *
      Real.sqrt (Real.log ((Fintype.card (d 0) : ℝ) * Fintype.card (d 1)) / (8 * T)))
    (hδ : ∀ t, proc.δ t = (G_lip / L) *
      Real.sqrt (Real.log ((Fintype.card (d 0) : ℝ) * Fintype.card (d 1)) / (8 * T)))
    {Xstar : JointMatrix d} (hXstar : Xstar ∈ jointSpectraplex d) :
    let H : ℝ := Real.log ((Fintype.card (d 0) : ℝ) * Fintype.card (d 1))
    ∫ ω, G.anchoredGap Xstar (ergodicAvg (proc.primalSeq ω) T) ∂proc.μ ≤
      8 * (maxTangentDim d : ℝ) * G_lip * Real.sqrt (2 * H / T) := by
  dsimp only; set H : ℝ := Real.log ((Fintype.card (d 0) : ℝ) * Fintype.card (d 1))
  have hD_pos : (0 : ℝ) < maxTangentDim d := Nat.cast_pos.mpr (pos_maxTangentDim d)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hH_pos : 0 < H := Real.log_pos <| by
    have h0 := Fintype.one_lt_card (α := d 0); have h1 := Fintype.one_lt_card (α := d 1)
    exact_mod_cast show 1 < Fintype.card (d 0) * Fintype.card (d 1) by nlinarith
  exact (twoPoint_expected_anchoredGap_le hZS proc hG_pos.le hL_pos.le (by positivity) hLip
    hSmooth hY₀ hγ hδ hT hXstar).trans_eq (tuned_main_term_eq hD_pos hG_pos hL_pos hH_pos hT_pos)

omit [∀ i, Nontrivial (d i)] in
private lemma regret_bdd_and_cont (X : JointMatrix d) (i : Fin 2) :
    ContinuousOn (fun Z ↦ G.expectedPayoff i (WithLp.toLp 2 (Function.update X.ofLp i Z)) -
      G.expectedPayoff i X) (spectraplex (d i)) ∧
    BddAbove ((fun Z ↦ G.expectedPayoff i (WithLp.toLp 2 (Function.update X.ofLp i Z)) -
      G.expectedPayoff i X) '' spectraplex (d i)) := by
  have hupd : Continuous (fun Z : Matrix (d i) (d i) ℂ ↦
      WithLp.toLp 2 (Function.update X.ofLp i Z)) :=
    (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp only [Function.update_self]; exact continuous_id
      · simp only [Function.update_of_ne hji]; exact continuous_const
  have hc : ContinuousOn (fun Z ↦ G.expectedPayoff i
      (WithLp.toLp 2 (Function.update X.ofLp i Z)) - G.expectedPayoff i X)
      (spectraplex (d i)) :=
    (((G.continuous_expectedPayoff i).comp hupd).sub continuous_const).continuousOn
  exact ⟨hc, ((isCompact_spectraplex (d i)).image_of_continuousOn hc).bddAbove⟩

private lemma saddleGap_eq_exists_anchoredGap (hZS : G.IsZeroSum) (X : JointMatrix d) :
    ∃ P ∈ jointSpectraplex d, G.saddleGap X = G.anchoredGap P X := by
  have hne (i : Fin 2) : (spectraplex (d i)).Nonempty :=
    ⟨refMatrix (d i), refMatrix_mem_spectraplex (d i)⟩
  have hmax (i : Fin 2) : ∃ Pi ∈ spectraplex (d i),
      G.expectedPayoff i (WithLp.toLp 2 (Function.update X.ofLp i Pi)) - G.expectedPayoff i X =
        GameTheory.playerRegretOn (fun j ↦ spectraplex (d j))
          (fun j p ↦ G.expectedPayoff j (WithLp.toLp 2 p)) i X.ofLp := by
    obtain ⟨Pi, hPi, hM⟩ := (isCompact_spectraplex (d i)).exists_isMaxOn (hne i)
      (regret_bdd_and_cont (G := G) X i).1
    refine ⟨Pi, hPi, le_antisymm
      (le_csSup (regret_bdd_and_cont (G := G) X i).2 (Set.mem_image_of_mem _ hPi)) ?_⟩
    rw [GameTheory.playerRegretOn_def]
    exact csSup_le ((hne i).image _) (by rintro _ ⟨Z, hZ, rfl⟩; exact hM hZ)
  obtain ⟨P0, hP0, hr0⟩ := hmax 0; obtain ⟨P1, hP1, hr1⟩ := hmax 1
  refine ⟨WithLp.toLp 2 (fun i : Fin 2 ↦ match i with | 0 => P0 | 1 => P1),
    mem_jointSpectraplex_of_forall (Fin.forall_fin_two.mpr
      ⟨mem_spectraplex_iff.mp hP0, mem_spectraplex_iff.mp hP1⟩), ?_⟩
  rw [QuantumGame.saddleGap_def, GameTheory.nikaidoIsodaRegretOn_eq_sum_playerRegretOn hne
    fun i ↦ (regret_bdd_and_cont (G := G) X i).2, Fin.sum_univ_two, ← hr0, ← hr1,
    QuantumGame.anchoredGap_def, QuantumGame.loss_def, QuantumGame.loss_def]
  change (G.expectedPayoff 0 (WithLp.toLp 2 (Function.update X.ofLp 0 P0)) - G.expectedPayoff 0 X) +
      (G.expectedPayoff 1 (WithLp.toLp 2 (Function.update X.ofLp 1 P1)) - G.expectedPayoff 1 X) =
    G.expectedPayoff 0 (WithLp.toLp 2 (Function.update X.ofLp 0 P0)) -
      G.expectedPayoff 0 (WithLp.toLp 2 (Function.update X.ofLp 1 P1))
  linarith [QuantumGame.IsZeroSum.apply G hZS X,
    QuantumGame.IsZeroSum.apply G hZS (WithLp.toLp 2 (Function.update X.ofLp 1 P1))]

private lemma anchoredGap_le_saddleGap_of_isZeroSum (hZS : G.IsZeroSum) {P X : JointMatrix d}
    (hP : P ∈ jointSpectraplex d) : G.anchoredGap P X ≤ G.saddleGap X := by
  have hne (i : Fin 2) : (spectraplex (d i)).Nonempty :=
    ⟨refMatrix (d i), refMatrix_mem_spectraplex (d i)⟩
  rw [QuantumGame.saddleGap_def, GameTheory.nikaidoIsodaRegretOn_eq_sum_playerRegretOn hne
    fun i ↦ (regret_bdd_and_cont (G := G) X i).2, Fin.sum_univ_two,
    QuantumGame.anchoredGap_def, QuantumGame.loss_def, QuantumGame.loss_def]
  have hreg (i : Fin 2) : G.expectedPayoff i (WithLp.toLp 2 (Function.update X.ofLp i (P i))) -
      G.expectedPayoff i X ≤ GameTheory.playerRegretOn (fun j ↦ spectraplex (d j))
      (fun j p ↦ G.expectedPayoff j (WithLp.toLp 2 p)) i X.ofLp := by
    rw [GameTheory.playerRegretOn_def]
    exact le_csSup (regret_bdd_and_cont (G := G) X i).2
      ⟨P i, mem_spectraplex_iff.mpr (isDensityMatrix_of_mem_jointSpectraplex hP i), rfl⟩
  linarith [hreg 0, hreg 1, QuantumGame.IsZeroSum.apply G hZS X,
    QuantumGame.IsZeroSum.apply G hZS (WithLp.toLp 2 (Function.update X.ofLp 1 (P 1)))]

private lemma continuous_saddleGap (hZS : G.IsZeroSum) : Continuous G.saddleGap := by
  have hdiff (X X' : JointMatrix d) : G.saddleGap X - G.saddleGap X' ≤
      ‖G.payoffGrad 0 X - G.payoffGrad 0 X'‖ + ‖G.payoffGrad 1 X - G.payoffGrad 1 X'‖ := by
    obtain ⟨P, hP, hPeq⟩ := saddleGap_eq_exists_anchoredGap hZS X
    have hle := anchoredGap_le_saddleGap_of_isZeroSum hZS (X := X') hP
    have hstep (i : Fin 2) : G.expectedPayoff i (WithLp.toLp 2 (Function.update X.ofLp i (P i))) -
        G.expectedPayoff i (WithLp.toLp 2 (Function.update X'.ofLp i (P i))) ≤
        ‖G.payoffGrad i X - G.payoffGrad i X'‖ := by
      rw [G.expectedPayoff_update_eq_re_trace_mul_payoffGrad i X (P i),
        G.expectedPayoff_update_eq_re_trace_mul_payoffGrad i X' (P i),
        ← map_sub, ← Matrix.trace_sub, ← mul_sub]
      have hPn : ‖P i‖ ≤ 1 := by
        nlinarith [(isDensityMatrix_of_mem_jointSpectraplex hP i).frobenius_norm_sq_le_one,
          norm_nonneg (P i)]
      exact ((le_abs_self _).trans (abs_re_trace_mul_le_norm _ _)).trans <|
        (mul_le_mul_of_nonneg_right hPn (norm_nonneg _)).trans_eq (one_mul _)
    have hd0 := hstep 0; have hd1 := hstep 1
    rw [hPeq]; rw [QuantumGame.anchoredGap_def, QuantumGame.loss_def, QuantumGame.loss_def] at hle ⊢
    linarith [QuantumGame.IsZeroSum.apply G hZS (WithLp.toLp 2 (Function.update X.ofLp 1 (P 1))),
      QuantumGame.IsZeroSum.apply G hZS (WithLp.toLp 2 (Function.update X'.ofLp 1 (P 1)))]
  rw [continuous_iff_continuousAt]; intro X; rw [Metric.continuousAt_iff']; intro ε hε
  have hU (i : Fin 2) : {X' | ‖G.payoffGrad i X' - G.payoffGrad i X‖ < ε / 2} ∈ nhds X :=
    (((G.continuous_payoffGrad i).sub continuous_const).norm).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (by simpa using half_pos hε))
  filter_upwards [Filter.inter_mem (hU 0) (hU 1)] with X' ⟨h0, h1⟩
  rw [Set.mem_ofPred_eq] at h0 h1
  have d1 := hdiff X' X; have d2 := hdiff X X'
  rw [norm_sub_rev (G.payoffGrad 0 X), norm_sub_rev (G.payoffGrad 1 X)] at d2
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- **Theorem 2 (`thm:2point`), full saddle-gap form**: expected Nikaido–Isoda saddle-gap bound. -/
theorem twoPoint_expected_saddleGap_le (hZS : G.IsZeroSum) (proc : TwoPointProcess G Ω)
    {G_lip L γ δ : ℝ} (hG_nn : 0 ≤ G_lip) (hL_nn : 0 ≤ L) (hγ_pos : 0 < γ)
    (hLip : ∀ i, ∀ X ∈ jointSpectraplex d, ∀ X' ∈ jointSpectraplex d,
      |G.expectedPayoff i X - G.expectedPayoff i X'| ≤ G_lip * ‖X - X'‖)
    (hSmooth : ∀ i, ∀ X ∈ jointSpectraplex d, ∀ X' ∈ jointSpectraplex d,
      ‖G.payoffGrad i X - G.payoffGrad i X'‖ ≤ L * ‖X - X'‖)
    (hY₀ : ∀ ω, proc.Y₀ ω = 0) (hγ : ∀ t, proc.γ t = γ) (hδ : ∀ t, proc.δ t = δ)
    {T : ℕ} (hT : 0 < T) :
    ∫ ω, G.saddleGap (ergodicAvg (proc.primalSeq ω) T) ∂proc.μ ≤
      Real.log ((Fintype.card (d 0) : ℝ) * Fintype.card (d 1)) / (γ * T) +
        8 * (maxTangentDim d : ℝ) ^ 2 * G_lip ^ 2 * γ + 16 * (maxTangentDim d : ℝ) * L * δ +
        4 * (maxTangentDim d : ℝ) * G_lip * Real.sqrt (2 / T) := by
  let _ : IsProbabilityMeasure proc.μ := proc.isProb
  have hδ0 : 0 < δ := hδ 0 ▸ proc.δ_pos 0
  have hδr : ∀ i, δ ≤ safetyRadius (d i) := fun i ↦ hδ 0 ▸ proc.δ_le 0 i
  let B_U : ℝ := 4 * (maxTangentDim d : ℝ) * G_lip
  let U : ℕ → Ω → JointMatrix d :=
    fun t ω ↦ proc.estSeq ω t - avgTwoPointEst G δ (proc.primalSeq ω t)
  have hU_herm (t : ℕ) (ω : Ω) (i : Fin 2) : (U t ω i).IsHermitian := by
    rw [show U t ω i = twoPointEst G (proc.δ t) (proc.primalSeq ω t) (proc.dirIdx t ω)
        (proc.sign t ω) i - avgTwoPointEst G δ (proc.primalSeq ω t) i from by
      simp only [U, PiLp.sub_apply, TwoPointProcess.estSeq_def]]
    exact (twoPointEst_isHermitian G _ _ _ _ i).sub (avgTwoPointEst_isHermitian G _ _ i)
  have hU_norm (t : ℕ) (ω : Ω) : ‖U t ω‖ ≤ B_U := by
    simpa only [U, TwoPointProcess.estSeq_def, hδ t] using norm_noise_le G hG_nn hLip hδ0 hδr
      (proc.primalSeq_mem_jointSpectraplex ω t) (proc.dirIdx t ω, proc.sign t ω)
  have hU_meas (t : ℕ) : StronglyMeasurable[proc.ℱ (t + 1)] (U t) :=
    sm_jm_sub (proc.estSeq_stronglyMeasurable t)
      ((stronglyMeasurable_avgTwoPointEst proc t δ).mono (proc.ℱ.mono (Nat.le_succ t)))
  let S : ℕ → Ω → JointMatrix d := fun n ω ↦ ∑ t ∈ Finset.range n, U t ω
  have hS_meas (n : ℕ) : StronglyMeasurable[proc.ℱ n] (S n) :=
    sm_jm_sum (Finset.range n) fun t ht ↦ (hU_meas t).mono (proc.ℱ.mono (Finset.mem_range.mp ht))
  have hS_norm (n : ℕ) (ω : Ω) : ‖S n ω‖ ≤ n * B_U :=
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun t _ ↦ hU_norm t ω).trans_eq (by simp)
  have hint_np (k : ℕ) {f : Ω → JointMatrix d} (hf : StronglyMeasurable f) {C : ℝ}
      (hC : ∀ ω, ‖f ω‖ ≤ C) : Integrable (fun ω ↦ ‖f ω‖ ^ k) proc.μ := by
    have hnorm : Continuous (fun X : JointMatrix d ↦ ‖X‖) := by
      rw [show (fun X : JointMatrix d ↦ ‖X‖) = fun X ↦
          Real.sqrt (∑ i : Fin 2, ∑ a : d i, ∑ b : d i, Complex.normSq (X i a b)) by
        ext X; rw [← Real.sqrt_sq (norm_nonneg X), PiLp.norm_sq_eq_of_L2]
        exact congrArg Real.sqrt <| Finset.sum_congr rfl fun i _ ↦
          Matrix.frobenius_norm_sq_eq_sum_normSq _]
      exact Real.continuous_sqrt.comp <| cont_sum _ fun i _ ↦ cont_sum _ fun a _ ↦
        cont_sum _ fun b _ ↦ Complex.continuous_normSq.comp <|
          (continuous_apply b).comp ((continuous_apply a).comp (PiLp.continuous_apply 2 _ i))
    exact Integrable.of_bound ((hnorm.pow k).comp_stronglyMeasurable hf).aestronglyMeasurable
      (max C 0 ^ k) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((hC ω).trans (le_max_left _ _)) k)
  have hS_sq_int (n : ℕ) := hint_np 2 ((hS_meas n).mono (proc.ℱ.le n)) (hS_norm n)
  have hU_sq_int (n : ℕ) := hint_np 2 ((hU_meas n).mono (proc.ℱ.le (n + 1))) (hU_norm n)
  have hS_norm_int : Integrable (fun ω ↦ ‖S T ω‖) proc.μ := by
    simpa only [pow_one] using hint_np 1 ((hS_meas T).mono (proc.ℱ.le T)) (hS_norm T)
  have hS_orth (n : ℕ) : ∫ ω, ‖S n ω‖ ^ 2 ∂proc.μ ≤ (n : ℝ) * B_U ^ 2 := by
    induction n with
    | zero => simp [S]
    | succ n ih =>
        have hexp (ω : Ω) : ‖S (n + 1) ω‖ ^ 2 = ‖S n ω‖ ^ 2 + ‖U n ω‖ ^ 2 +
            2 * ∑ i : Fin 2, RCLike.re (U n ω i * S n ω i).trace := by
          have hSnH (i : Fin 2) : (S n ω i).IsHermitian := by
            simp only [S, WithLp.ofLp_sum, Finset.sum_apply]
            exact Finset.sum_induction _ (fun M : Matrix (d i) (d i) ℂ ↦ M.IsHermitian)
              (fun _ _ h1 h2 ↦ h1.add h2) Matrix.isHermitian_zero fun t _ ↦ hU_herm t ω i
          rw [show S (n + 1) ω = S n ω + U n ω by simp [S, Finset.sum_range_succ],
            PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
            Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hre (M : Matrix (d i) (d i) ℂ) (hM : M.IsHermitian) :
              ‖M‖ ^ 2 = RCLike.re (M * M).trace := by
            have hi := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) M
            rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hM.eq] at hi
            simpa [sq] using (congrArg Complex.re hi).symm
          simp only [PiLp.add_apply]
          rw [hre _ ((hSnH i).add (hU_herm n ω i)), hre _ (hSnH i), hre _ (hU_herm n ω i)]
          simp only [add_mul, mul_add, Matrix.trace_add, map_add]
          rw [Matrix.trace_mul_comm (S n ω i) (U n ω i)]; ring
        have hcross_zero :
            ∫ ω, 2 * ∑ i : Fin 2, RCLike.re (U n ω i * S n ω i).trace ∂proc.μ = 0 := by
          have hz := integral_noise_inner_eq_zero proc n (S n) (hS_meas n) ⟨n * B_U, hS_norm n⟩
          simp only [hδ n] at hz; rw [integral_const_mul, mul_eq_zero]; right; exact hz
        have hU_int_le : ∫ ω, ‖U n ω‖ ^ 2 ∂proc.μ ≤ B_U ^ 2 := by
          simpa [integral_const, probReal_univ] using integral_mono (hU_sq_int n)
            (integrable_const _) fun ω ↦ pow_le_pow_left₀ (norm_nonneg _) (hU_norm n ω) 2
        have hadd1 : Integrable (fun ω ↦ ‖S n ω‖ ^ 2 + ‖U n ω‖ ^ 2) proc.μ :=
          (hS_sq_int n).add (hU_sq_int n)
        simp_rw [hexp]
        rw [integral_add hadd1 ((integrable_sum_re_trace_mul proc ((hU_meas n).mono
              (proc.ℱ.le (n + 1))) ((hS_meas n).mono (proc.ℱ.le n)) (hU_norm n)
              (hS_norm n)).const_mul 2),
          integral_add (hS_sq_int n) (hU_sq_int n), hcross_zero, add_zero, Nat.cast_succ,
          add_mul, one_mul]; linarith
  have hS_L1 : ∫ ω, ‖S T ω‖ ∂proc.μ ≤ B_U * Real.sqrt T := by
    set m : ℝ := ∫ ω, ‖S T ω‖ ∂proc.μ
    have hm_nn : 0 ≤ m := integral_nonneg fun ω ↦ norm_nonneg _
    have hvar : 0 ≤ ∫ ω, (‖S T ω‖ - m) ^ 2 ∂proc.μ := integral_nonneg fun ω ↦ sq_nonneg _
    have hsq_exp : ∫ ω, (‖S T ω‖ - m) ^ 2 ∂proc.μ = (∫ ω, ‖S T ω‖ ^ 2 ∂proc.μ) - m ^ 2 := by
      have hsub : Integrable (fun ω ↦ ‖S T ω‖ ^ 2 - 2 * m * ‖S T ω‖) proc.μ :=
        (hS_sq_int T).sub (hS_norm_int.const_mul (2 * m))
      rw [show (fun ω ↦ (‖S T ω‖ - m) ^ 2) = fun ω ↦ (‖S T ω‖ ^ 2 - 2 * m * ‖S T ω‖) + m ^ 2 by
            ext ω; ring,
        integral_add hsub (integrable_const _), integral_sub (hS_sq_int T)
          (hS_norm_int.const_mul (2 * m)),
        integral_const_mul, integral_const, probReal_univ, one_smul]
      change _ - 2 * m * m + m ^ 2 = _; ring
    have hmsq : m ^ 2 ≤ (B_U * Real.sqrt T) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg T), mul_comm _ (T : ℝ)]; linarith [hS_orth T]
    nlinarith [show 0 ≤ B_U * Real.sqrt T by positivity]
  have hsg_int : Integrable (fun ω ↦ G.saddleGap (ergodicAvg (proc.primalSeq ω) T)) proc.μ := by
    obtain ⟨B, _, _, _, _, _, _, hB_pay, _, _⟩ := G.exists_payoff_bounds
    exact Integrable.of_bound ((continuous_saddleGap hZS).comp_stronglyMeasurable
      (stronglyMeasurable_ergodicAvg proc T)).aestronglyMeasurable (2 * B)
      (Filter.Eventually.of_forall fun ω ↦ by
        obtain ⟨P, hP, hPeq⟩ :=
          saddleGap_eq_exists_anchoredGap hZS (ergodicAvg (proc.primalSeq ω) T)
        rw [Real.norm_eq_abs, hPeq]; exact abs_anchoredGap_le_two_mul_B hB_pay hP
          (ergodicAvg_mem_jointSpectraplex hT fun t _ ↦ proc.primalSeq_mem_jointSpectraplex ω t))
  set C₀ : ℝ := Real.log ((Fintype.card (d 0) : ℝ) * Fintype.card (d 1)) / (γ * T) +
    8 * (maxTangentDim d : ℝ) ^ 2 * G_lip ^ 2 * γ + 16 * (maxTangentDim d : ℝ) * L * δ
  have hM1_int (t : ℕ) : Integrable (fun ω ↦ ∑ i : Fin 2,
      RCLike.re (U t ω i * proc.primalSeq ω t i).trace) proc.μ :=
    integrable_sum_re_trace_mul proc ((hU_meas t).mono (proc.ℱ.le (t + 1)))
      ((proc.primalSeq_stronglyMeasurable t).mono (proc.ℱ.le t)) (hU_norm t)
      (fun ω ↦ norm_le_sqrt_two_of_mem_jointSpectraplex (proc.primalSeq_mem_jointSpectraplex ω t))
  have hM1_sum_int : Integrable (fun ω ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∑ i : Fin 2,
      RCLike.re (U t ω i * proc.primalSeq ω t i).trace) proc.μ :=
    (int_sum (Finset.range T) fun t _ ↦ hM1_int t).const_mul _
  have hC1_int : Integrable (fun ω ↦ C₀ + (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∑ i : Fin 2,
      RCLike.re (U t ω i * proc.primalSeq ω t i).trace) proc.μ :=
    (integrable_const C₀).add hM1_sum_int
  have hmono : ∫ ω, G.saddleGap (ergodicAvg (proc.primalSeq ω) T) ∂proc.μ ≤
      ∫ ω, (C₀ + (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∑ i : Fin 2,
          RCLike.re (U t ω i * proc.primalSeq ω t i).trace +
        (T : ℝ)⁻¹ * Real.sqrt 2 * ‖S T ω‖) ∂proc.μ :=
    integral_mono hsg_int (hC1_int.add (hS_norm_int.const_mul ((T : ℝ)⁻¹ * Real.sqrt 2)))
      fun ω ↦ by
        obtain ⟨P, hP, hPeq⟩ :=
          saddleGap_eq_exists_anchoredGap hZS (ergodicAvg (proc.primalSeq ω) T)
        rw [hPeq]
        have hle := anchoredGap_ergodicAvg_twoPoint_pointwise_le hZS proc hG_nn hL_nn hγ_pos hLip
          hSmooth hY₀ hγ hδ hT hP ω
        have hsplit : ∑ t ∈ Finset.range T, ∑ i : Fin 2,
              RCLike.re ((proc.estSeq ω t i - avgTwoPointEst G δ (proc.primalSeq ω t) i) *
                (proc.primalSeq ω t i - P i)).trace =
            (∑ t ∈ Finset.range T, ∑ i : Fin 2, RCLike.re (U t ω i * proc.primalSeq ω t i).trace) +
            ∑ i : Fin 2, RCLike.re ((-S T ω) i * P i).trace := by
          have hpt (t : ℕ) (i : Fin 2) : RCLike.re ((proc.estSeq ω t i -
              avgTwoPointEst G δ (proc.primalSeq ω t) i) * (proc.primalSeq ω t i - P i)).trace =
              RCLike.re (U t ω i * proc.primalSeq ω t i).trace +
                RCLike.re ((-U t ω i) * P i).trace := by
            change RCLike.re (U t ω i * (proc.primalSeq ω t i - P i)).trace = _
            rw [mul_sub, neg_mul, Matrix.trace_sub, Matrix.trace_neg, map_sub, map_neg]; ring
          simp_rw [hpt, Finset.sum_add_distrib]; congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← map_sum, ← Matrix.trace_sum, ← Finset.sum_mul, Finset.sum_neg_distrib]
          congr 2; simp only [S, PiLp.neg_apply, WithLp.ofLp_sum, Finset.sum_apply]
        have hSP : ∑ i : Fin 2, RCLike.re ((-S T ω) i * P i).trace ≤ Real.sqrt 2 * ‖S T ω‖ := by
          calc _ ≤ ‖-S T ω‖ * ‖P‖ := (le_abs_self _).trans (abs_sum_re_trace_mul_le_norm _ _)
            _ ≤ ‖S T ω‖ * Real.sqrt 2 := by
                rw [norm_neg]; exact mul_le_mul_of_nonneg_left
                  (norm_le_sqrt_two_of_mem_jointSpectraplex hP) (norm_nonneg _)
            _ = _ := mul_comm _ _
        rw [hsplit] at hle
        nlinarith [mul_le_mul_of_nonneg_left hSP (inv_nonneg.mpr (Nat.cast_nonneg T))]
  have hM1_zero : ∫ ω, (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∑ i : Fin 2,
      RCLike.re (U t ω i * proc.primalSeq ω t i).trace ∂proc.μ = 0 := by
    rw [integral_const_mul, integral_sum _ fun t _ ↦ hM1_int t, Finset.sum_eq_zero fun t _ ↦ by
      have hz := integral_noise_inner_eq_zero proc t (fun ω ↦ proc.primalSeq ω t)
        (proc.primalSeq_stronglyMeasurable t) ⟨Real.sqrt 2, fun ω ↦
          norm_le_sqrt_two_of_mem_jointSpectraplex (proc.primalSeq_mem_jointSpectraplex ω t)⟩
      simp only [hδ t] at hz; exact hz, mul_zero]
  rw [integral_add hC1_int (hS_norm_int.const_mul ((T : ℝ)⁻¹ * Real.sqrt 2)),
    integral_add (integrable_const C₀) hM1_sum_int, integral_const, probReal_univ, one_smul,
    hM1_zero, add_zero, integral_const_mul] at hmono
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hlast : (T : ℝ)⁻¹ * Real.sqrt 2 * ∫ ω, ‖S T ω‖ ∂proc.μ ≤ B_U * Real.sqrt (2 / T) := by
    refine (mul_le_mul_of_nonneg_left hS_L1 (by positivity)).trans_eq ?_
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [hT_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne']; rw [Real.sq_sqrt hT_pos.le]; ring
  linarith

/-- **Theorem 2 (`thm:2point`), tuned full saddle-gap form**. -/
theorem twoPoint_expected_saddleGap_tuned_le (hZS : G.IsZeroSum) (proc : TwoPointProcess G Ω)
    {G_lip L : ℝ} (hG_pos : 0 < G_lip) (hL_pos : 0 < L)
    (hLip : ∀ i, ∀ X ∈ jointSpectraplex d, ∀ X' ∈ jointSpectraplex d,
      |G.expectedPayoff i X - G.expectedPayoff i X'| ≤ G_lip * ‖X - X'‖)
    (hSmooth : ∀ i, ∀ X ∈ jointSpectraplex d, ∀ X' ∈ jointSpectraplex d,
      ‖G.payoffGrad i X - G.payoffGrad i X'‖ ≤ L * ‖X - X'‖)
    (hY₀ : ∀ ω, proc.Y₀ ω = 0) {T : ℕ} (hT : 0 < T)
    (hγ : ∀ t, proc.γ t = ((maxTangentDim d : ℝ) * G_lip)⁻¹ *
      Real.sqrt (Real.log ((Fintype.card (d 0) : ℝ) * Fintype.card (d 1)) / (8 * T)))
    (hδ : ∀ t, proc.δ t = (G_lip / L) *
      Real.sqrt (Real.log ((Fintype.card (d 0) : ℝ) * Fintype.card (d 1)) / (8 * T))) :
    let H : ℝ := Real.log ((Fintype.card (d 0) : ℝ) * Fintype.card (d 1))
    ∫ ω, G.saddleGap (ergodicAvg (proc.primalSeq ω) T) ∂proc.μ ≤
      12 * (maxTangentDim d : ℝ) * G_lip * Real.sqrt (2 * H / T) := by
  dsimp only; set H : ℝ := Real.log ((Fintype.card (d 0) : ℝ) * Fintype.card (d 1))
  set D : ℝ := (maxTangentDim d : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (pos_maxTangentDim d)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have h1_le_H : (1 : ℝ) ≤ H := by
    have h0 : (2 : ℝ) ≤ Fintype.card (d 0) := by exact_mod_cast Fintype.one_lt_card (α := d 0)
    have h1 : (2 : ℝ) ≤ Fintype.card (d 1) := by exact_mod_cast Fintype.one_lt_card (α := d 1)
    have h4 : (4 : ℝ) ≤ Fintype.card (d 0) * Fintype.card (d 1) := by nlinarith
    exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have hH_pos : 0 < H := by linarith
  have hbound := twoPoint_expected_saddleGap_le hZS proc hG_pos.le hL_pos.le (by positivity) hLip
    hSmooth hY₀ hγ hδ hT
  have hmain := tuned_main_term_eq hD_pos hG_pos hL_pos hH_pos hT_pos
  have htail : 4 * D * G_lip * Real.sqrt (2 / T) ≤ 4 * D * G_lip * Real.sqrt (2 * H / T) := by
    gcongr; linarith
  linarith

/-- Concrete nontrivial 2-qubit zero-sum witness jointly inhabiting all hypotheses of
Proposition 3 (`prop:2point`) and Theorem 2 (`thm:2point`). -/
theorem exists_nontrivial_twoPoint_thm2_witness :
    ∃ (G : QuantumGame (Fin 2) (fun _ ↦ Fin 2) (Fin 2 → Fin 2))
      (Xstar : JointMatrix (fun _ : Fin 2 ↦ Fin 2)) (G_lip L : ℝ)
      (proc : TwoPointProcess G (ℕ → TwoPointSample (fun _ : Fin 2 ↦ Fin 2))),
      G.IsZeroSum ∧ G.IsNashEquilibrium Xstar ∧ 0 < G_lip ∧ 0 < L ∧
      (∀ i, ∀ X ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2),
        ∀ X' ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2),
          |G.expectedPayoff i X - G.expectedPayoff i X'| ≤ G_lip * ‖X - X'‖) ∧
      (∀ i, ∀ X ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2),
        ∀ X' ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2),
          ‖G.payoffGrad i X - G.payoffGrad i X'‖ ≤ L * ‖X - X'‖) ∧
      (∀ ω, proc.Y₀ ω = 0) ∧
      let H := Real.log ((Fintype.card (Fin 2) : ℝ) * Fintype.card (Fin 2))
      let D : ℝ := maxTangentDim (fun _ : Fin 2 ↦ Fin 2)
      ∫ ω, G.anchoredGap Xstar (ergodicAvg (proc.primalSeq ω) 1) ∂proc.μ ≤
        8 * D * G_lip * Real.sqrt (2 * H / 1) ∧
      ∫ ω, G.saddleGap (ergodicAvg (proc.primalSeq ω) 1) ∂proc.μ ≤
        12 * D * G_lip * Real.sqrt (2 * H / 1) := by
  let ket (ω : Fin 2 → Fin 2) : EuclideanSpace ℂ (Fin 2 → Fin 2) :=
    WithLp.toLp 2 (Pi.single ω (1 : ℂ))
  let G : QuantumGame (Fin 2) (fun _ ↦ Fin 2) (Fin 2 → Fin 2) :=
    { povm := fun ω ↦ pureStateDensity (ket ω)
      povm_posSemidef := fun ω ↦ posSemidef_pureStateDensity (ket ω)
      povm_sum_eq_one := by
        ext a b; simp only [Matrix.sum_apply, pureStateDensity_apply, ket, Pi.single_apply,
          Matrix.one_apply]
        by_cases hab : a = b
        · subst hab; rw [Finset.sum_eq_single a] <;> simp +contextual [Ne.symm]
        · simp only [hab, ↓reduceIte]; exact Finset.sum_eq_zero fun ω _ ↦
            if h1 : a = ω then by simp [h1, Ne.symm (h1 ▸ hab)] else by simp [h1]
      payoffObs := fun i ω ↦
        if i = 0 then (if ω 0 = ω 1 then 1 else -1) else (if ω 0 = ω 1 then -1 else 1) }
  have hZS : G.IsZeroSum := (QuantumGame.isZeroSum_iff _).mpr fun X ↦ by
    rw [QuantumGame.expectedPayoff_def, QuantumGame.expectedPayoff_def, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ω _ ↦ by
      have hp : G.payoffObs 0 ω = -G.payoffObs 1 ω := by dsimp [G]; split_ifs <;> norm_num
      rw [hp]; ring
  obtain ⟨Xstar, hNE⟩ := G.exists_isNashEquilibrium
  obtain ⟨_, G_lip₀, L₀, _, _, _, _, _, hLip₀, hSmooth₀⟩ := G.exists_payoff_bounds
  let M : ℝ := max (max G_lip₀ L₀) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hLip : ∀ i, ∀ X ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2),
      ∀ X' ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2),
        |G.expectedPayoff i X - G.expectedPayoff i X'| ≤ M * ‖X - X'‖ := fun i X hX X' hX' ↦
    (hLip₀ i X hX X' hX').trans <| mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (norm_nonneg _)
  have hSmooth : ∀ i, ∀ X ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2),
      ∀ X' ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2),
        ‖G.payoffGrad i X - G.payoffGrad i X'‖ ≤ M * ‖X - X'‖ := fun i X hX X' hX' ↦
    (hSmooth₀ i X hX X' hX').trans <| mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) (norm_nonneg _)
  let H : ℝ := Real.log ((Fintype.card (Fin 2) : ℝ) * Fintype.card (Fin 2))
  have hH_lt2 : H < 2 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr <| by
    have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    calc ((Fintype.card (Fin 2) : ℝ) * Fintype.card (Fin 2)) = 2 ^ 2 := by norm_num
      _ < (Real.exp 1) ^ 2 := by nlinarith
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  let γ : ℝ := ((maxTangentDim (fun _ : Fin 2 ↦ Fin 2) : ℝ) * M)⁻¹ * Real.sqrt (H / (8 * (1 : ℕ)))
  let δ : ℝ := (M / M) * Real.sqrt (H / (8 * (1 : ℕ)))
  have hδ_pos : 0 < δ := by
    have hH_pos : 0 < H := Real.log_pos (by norm_num)
    simp only [δ, div_self hM_pos.ne', one_mul]; exact Real.sqrt_pos.mpr (by positivity)
  have hδ_le : ∀ _ : Fin 2, δ ≤ safetyRadius (Fin 2) := fun _ ↦ by
    rw [safetyRadius_eq_inv_sqrt (by decide : 2 ≤ Fintype.card (Fin 2))]
    simp only [δ, div_self hM_pos.ne', one_mul, Fintype.card_fin, Nat.cast_ofNat]
    simpa [Real.sqrt_inv] using Real.sqrt_le_sqrt
      (show H / (8 * (1 : ℕ)) ≤ (2 * (2 - 1) : ℝ)⁻¹ by norm_num; linarith)
  let proc := canonicalTwoPointProcess G 0 (fun _ ↦ Matrix.isHermitian_zero)
    (fun _ ↦ γ) (fun _ ↦ δ) (fun _ ↦ hδ_pos) (fun _ ↦ hδ_le)
  refine ⟨G, Xstar, M, M, proc, hZS, hNE, hM_pos, hM_pos, hLip, hSmooth,
      fun _ ↦ canonicalTwoPointProcess_Y₀ _ _ _ _ _ _ _ _, ?_, ?_⟩
  · simpa [proc, H, γ, δ] using twoPoint_expected_anchoredGap_tuned_le hZS proc hM_pos hM_pos hLip
      hSmooth (fun _ ↦ canonicalTwoPointProcess_Y₀ _ _ _ _ _ _ _ _) one_pos
      (fun _ ↦ canonicalTwoPointProcess_γ _ _ _ _ _ _ _ _)
      (fun _ ↦ canonicalTwoPointProcess_δ _ _ _ _ _ _ _ _) (G.isNashEquilibrium_iff.mp hNE).1
  · simpa [proc, H, γ, δ] using twoPoint_expected_saddleGap_tuned_le hZS proc hM_pos hM_pos hLip
      hSmooth (fun _ ↦ canonicalTwoPointProcess_Y₀ _ _ _ _ _ _ _ _) one_pos
      (fun _ ↦ canonicalTwoPointProcess_γ _ _ _ _ _ _ _ _)
      (fun _ ↦ canonicalTwoPointProcess_δ _ _ _ _ _ _ _ _)

end TheoremTwo

end Papers.arxiv_2311_02423
