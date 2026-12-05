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
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Independence.InfinitePi

/-!
# Stochastic Process for `(3MW)` with `(2PE)` and Proposition 3

Formalizes `TwoPointProcess` (filtered stochastic execution of `(3MW)` with the two-point
estimator `(2PE)`), Proposition 3 (`prop:2point`, `eq:2point-statistics`) conditional bias and
second-moment bounds, and the canonical `Measure.infinitePiNat` realization for
`arXiv:2311.02423v1`.
-/

public section
noncomputable section
open scoped BigOperators Matrix MatrixOrder ComplexOrder Matrix.Norms.Frobenius
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2311_02423

section Helpers

private lemma int_sum {Ω E α : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω}
    (s : Finset α) {f : α → Ω → E} (hf : ∀ a ∈ s, Integrable (f a) μ) :
    Integrable (fun ω ↦ ∑ a ∈ s, f a ω) μ := by
  rw [show (fun ω ↦ ∑ a ∈ s, f a ω) = ∑ a ∈ s, f a from
    funext fun _ ↦ (Finset.sum_apply _ _ _).symm]
  exact Finset.sum_induction _ (fun g ↦ Integrable g μ) (fun _ _ h1 h2 ↦ h1.add h2)
    (integrable_zero _ _ _) hf

private lemma topologicalSpace_jointMatrix_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    {d : ι → Type*} [∀ i, Fintype (d i)] :
    (PiLp.topologicalSpace 2 fun i ↦ Matrix (d i) (d i) ℂ) =
      (inferInstance : NormedAddCommGroup (JointMatrix d)).toUniformSpace.toTopologicalSpace := by
  let t1 : TopologicalSpace (JointMatrix d) := PiLp.topologicalSpace 2 fun i ↦ Matrix (d i) (d i) ℂ
  let pm : PseudoMetricSpace (JointMatrix d) :=
    (inferInstance : NormedAddCommGroup (JointMatrix d)).toPseudoMetricSpace
  apply le_antisymm
  · rw [← continuous_id_iff_le]
    refine (@continuous_iff_continuousAt _ _ t1 pm.toUniformSpace.toTopologicalSpace id).mpr
      fun X ↦ (@Metric.tendsto_nhds _ _ pm _ _ _).mpr fun ε hε ↦ ?_
    have hU (i : ι) : {Y : JointMatrix d | ‖Y i - X i‖ ^ 2 < ε ^ 2 / (Fintype.card ι + 1)} ∈
        @nhds _ t1 X :=
      ((continuous_norm.pow 2).comp ((PiLp.continuous_apply 2
        (fun j ↦ Matrix (d j) (d j) ℂ) i).sub continuous_const)).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (by simpa using div_pos (sq_pos_of_pos hε) (by positivity)))
    refine Filter.mem_of_superset (Filter.iInter_mem.mpr hU) fun Y hY ↦ ?_
    have hlt : ‖Y - X‖ ^ 2 < ε ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ i : ι, ‖(Y - X) i‖ ^ 2
          < ∑ _i : ι, ε ^ 2 / (Fintype.card ι + 1) :=
            Finset.sum_lt_sum (fun i _ ↦ (Set.mem_iInter.mp hY i).le)
              ⟨Classical.arbitrary ι, Finset.mem_univ _, Set.mem_iInter.mp hY _⟩
        _ ≤ ε ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc',
              div_le_iff₀ (by positivity)]
            nlinarith [sq_nonneg ε]
    change dist Y X < ε; rw [dist_eq_norm]; nlinarith [norm_nonneg (Y - X)]
  · rw [← continuous_id_iff_le]
    refine (PiLp.continuous_toLp 2 (fun i ↦ Matrix (d i) (d i) ℂ)).comp <|
      @continuous_pi _ _ _ pm.toUniformSpace.toTopologicalSpace _ _ fun i ↦
        (@Metric.continuous_iff _ _ pm _ _).mpr fun X ε hε ↦ ⟨ε, hε, fun Y hY ↦ by
          rw [dist_eq_norm] at hY ⊢; exact (PiLp.norm_apply_le (Y - X) i).trans_lt hY⟩

private lemma sm_jm_add {Ω ι : Type*} {d : ι → Type*} {m : MeasurableSpace Ω}
    {f g : Ω → JointMatrix d} (hf : StronglyMeasurable[m] f) (hg : StronglyMeasurable[m] g) :
    StronglyMeasurable[m] (fun ω ↦ f ω + g ω) :=
  ((PiLp.continuous_toLp 2 (fun i ↦ Matrix (d i) (d i) ℂ)).comp <| continuous_pi fun i ↦
    ((PiLp.continuous_apply 2 (fun j ↦ Matrix (d j) (d j) ℂ) i).comp continuous_fst).add
      ((PiLp.continuous_apply 2 (fun j ↦ Matrix (d j) (d j) ℂ) i).comp continuous_snd))
    |>.comp_stronglyMeasurable (hf.prodMk hg)

private lemma sm_jm_sum {Ω ι α : Type*} {d : ι → Type*} {m : MeasurableSpace Ω} (s : Finset α)
    {f : α → Ω → JointMatrix d} (hf : ∀ a ∈ s, StronglyMeasurable[m] (f a)) :
    StronglyMeasurable[m] (fun ω ↦ ∑ a ∈ s, f a ω) := by
  rw [show (fun ω ↦ ∑ a ∈ s, f a ω) = ∑ a ∈ s, f a from
    funext fun _ ↦ (Finset.sum_apply _ _ _).symm]
  exact Finset.sum_induction _ (fun g ↦ StronglyMeasurable[m] g)
    (fun _ _ h1 h2 ↦ sm_jm_add h1 h2) stronglyMeasurable_const hf

end Helpers

section StochasticProcess

/-- Filtered stochastic process executing `(3MW)` with the two-point estimator `(2PE)`. -/
structure TwoPointProcess {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Nontrivial (d i)]
    {Outcomes : Type*} [Fintype Outcomes] (G : QuantumGame ι d Outcomes) (Ω : Type*)
    [mΩ : MeasurableSpace Ω] where
  /-- Underlying probability measure on `Ω`. -/
  μ : Measure Ω
  /-- Proof that `μ` is a probability measure. -/
  isProb : IsProbabilityMeasure μ
  /-- Ambient filtration representing information available at the start of round `t`. -/
  ℱ : Filtration ℕ mΩ
  /-- Initial dual-space score matrix profile at round `0`. -/
  Y₀ : Ω → JointMatrix d
  /-- `ℱ 0`-measurability of the initial dual profile `Y₀`. -/
  Y₀_meas : StronglyMeasurable[ℱ 0] Y₀
  /-- Componentwise Hermiticity of the initial dual profile `Y₀`. -/
  Y₀_herm : ∀ ω i, (Y₀ ω i).IsHermitian
  /-- Deterministic step-size schedule `γ t`. -/
  γ : ℕ → ℝ
  /-- Deterministic sampling-radius schedule `δ t`. -/
  δ : ℕ → ℝ
  /-- Positivity of every sampling radius `δ t`. -/
  δ_pos : ∀ t, 0 < δ t
  /-- Feasibility upper bound `δ t ≤ safetyRadius (d i)` for every player `i`. -/
  δ_le : ∀ t i, δ t ≤ safetyRadius (d i)
  /-- Sampled basis-direction indices at round `t`. -/
  dirIdx : ℕ → Ω → (∀ i, BasisIndex (d i))
  /-- Sampled Rademacher signs at round `t`. -/
  sign : ℕ → Ω → (ι → Bool)
  /-- `ℱ (t + 1)`-measurability of the round-`t` sample pair `(dirIdx t, sign t)`. -/
  sample_meas : ∀ t, @Measurable Ω (TwoPointSample d) (ℱ (t + 1)) ⊤
    (fun ω ↦ (dirIdx t ω, sign t ω))
  /-- Independence of the round-`t` sample from the history filtration `ℱ t`. -/
  sample_indep : ∀ t, Indep (MeasurableSpace.comap (fun ω ↦ (dirIdx t ω, sign t ω)) ⊤) (ℱ t) μ
  /-- Uniform distribution law of the round-`t` sample over `TwoPointSample d`. -/
  sample_law : ∀ t (q : TwoPointSample d),
    μ {ω | (dirIdx t ω, sign t ω) = q} = (Fintype.card (TwoPointSample d) : ENNReal)⁻¹

namespace TwoPointProcess

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Nontrivial (d i)]
variable {Outcomes : Type*} [Fintype Outcomes] {G : QuantumGame ι d Outcomes}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Dual-space score sequence `Y_t(ω)` generated by `(3MW) + (2PE)`. -/
def dualSeq (proc : TwoPointProcess G Ω) (ω : Ω) : ℕ → JointMatrix d
  | 0 => proc.Y₀ ω
  | t + 1 => dualSeq proc ω t + proc.γ t •
      twoPointEst G (proc.δ t) (jointMmwMap (dualSeq proc ω t)) (proc.dirIdx t ω) (proc.sign t ω)
/-- Primal spectraplex iterate `X_t(ω) = jointMmwMap (Y_t(ω))`. -/
def primalSeq (proc : TwoPointProcess G Ω) (ω : Ω) (t : ℕ) : JointMatrix d :=
  jointMmwMap (proc.dualSeq ω t)
/-- Two-point gradient estimate `V̂_t(ω)` at round `t`. -/
def estSeq (proc : TwoPointProcess G Ω) (ω : Ω) (t : ℕ) : JointMatrix d :=
  twoPointEst G (proc.δ t) (proc.primalSeq ω t) (proc.dirIdx t ω) (proc.sign t ω)

@[simp] theorem dualSeq_zero (proc : TwoPointProcess G Ω) (ω : Ω) :
    proc.dualSeq ω 0 = proc.Y₀ ω := by rfl
@[simp] theorem dualSeq_succ (proc : TwoPointProcess G Ω) (ω : Ω) (t : ℕ) :
    proc.dualSeq ω (t + 1) = proc.dualSeq ω t + proc.γ t • proc.estSeq ω t := by rfl
theorem primalSeq_def (proc : TwoPointProcess G Ω) (ω : Ω) (t : ℕ) :
    proc.primalSeq ω t = jointMmwMap (proc.dualSeq ω t) := by rfl
theorem estSeq_def (proc : TwoPointProcess G Ω) (ω : Ω) (t : ℕ) :
    proc.estSeq ω t = twoPointEst G (proc.δ t) (proc.primalSeq ω t)
      (proc.dirIdx t ω) (proc.sign t ω) := by rfl
theorem dualSeq_eq_mmwDualSeq (proc : TwoPointProcess G Ω) (ω : Ω) (t : ℕ) :
    proc.dualSeq ω t = mmwDualSeq (proc.Y₀ ω) proc.γ (proc.estSeq ω) t := by
  induction t with
  | zero => rw [dualSeq_zero, mmwDualSeq_zero]
  | succ t ih => simp [dualSeq_succ, mmwDualSeq_succ, ih]
theorem primalSeq_eq_mmwPrimalSeq (proc : TwoPointProcess G Ω) (ω : Ω) (t : ℕ) :
    proc.primalSeq ω t = mmwPrimalSeq (proc.Y₀ ω) proc.γ (proc.estSeq ω) t := by
  ext i a b; rw [primalSeq_def, jointMmwMap_apply, mmwPrimalSeq_apply, dualSeq_eq_mmwDualSeq]
theorem dualSeq_isHermitian (proc : TwoPointProcess G Ω) (ω : Ω) (t : ℕ) (i : ι) :
    (proc.dualSeq ω t i).IsHermitian := by
  induction t with
  | zero => exact proc.Y₀_herm ω i
  | succ t ih =>
      refine ih.add (by
        change (proc.γ t • twoPointEst G (proc.δ t) (jointMmwMap (proc.dualSeq ω t))
          (proc.dirIdx t ω) (proc.sign t ω) i).IsHermitian
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, (twoPointEst_isHermitian
          G (proc.δ t) (jointMmwMap (proc.dualSeq ω t)) (proc.dirIdx t ω) (proc.sign t ω) i).eq])
theorem primalSeq_mem_jointSpectraplex (proc : TwoPointProcess G Ω) (ω : Ω) (t : ℕ) :
    proc.primalSeq ω t ∈ jointSpectraplex d :=
  jointMmwMap_mem_jointSpectraplex (proc.dualSeq_isHermitian ω t)

private def hermPart {ι : Type*} {d : ι → Type*} (Y : JointMatrix d) : JointMatrix d :=
  WithLp.toLp 2 fun i ↦ (2⁻¹ : ℝ) • (Y i + (Y i)ᴴ)
private lemma hermPart_eq_self {ι : Type*} {d : ι → Type*} {Y : JointMatrix d}
    (hY : ∀ i, (Y i).IsHermitian) : hermPart Y = Y := by
  ext i a b; simp [hermPart, (hY i).eq, ← two_smul ℝ]

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
private lemma continuous_jointMmwMap_comp_hermPart :
    Continuous (fun Y : JointMatrix d ↦ jointMmwMap (hermPart Y)) := by
  rw [show (fun Y : JointMatrix d ↦ jointMmwMap (hermPart Y)) =
      fun Y ↦ WithLp.toLp 2 (fun i ↦ mmwMap ((2⁻¹ : ℝ) • (Y i + (Y i)ᴴ))) from
    funext fun Y ↦ by ext i a b; rw [jointMmwMap_apply]; rfl]
  refine (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ ?_
  have hH (A : Matrix (d i) (d i) ℂ) : ((2⁻¹ : ℝ) • (A + Aᴴ)).IsHermitian := by
    simp [Matrix.IsHermitian, add_comm]
  have hmm : Continuous (fun A : Matrix (d i) (d i) ℂ ↦ mmwMap ((2⁻¹ : ℝ) • (A + Aᴴ))) := by
    refine Metric.continuous_iff.mpr fun A ε hε ↦ ⟨ε, hε, fun B hB ↦ ?_⟩
    rw [dist_eq_norm] at hB ⊢
    have hct : ‖(B - A)ᴴ‖ = ‖B - A‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (B - A)),
        Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq,
        Finset.sum_comm]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp [Matrix.conjTranspose_apply, ← map_sub, Complex.normSq_conj]
    have hbd : ‖(2⁻¹ : ℝ) • (B + Bᴴ) - (2⁻¹ : ℝ) • (A + Aᴴ)‖ ≤ ‖B - A‖ := by
      rw [show (2⁻¹ : ℝ) • (B + Bᴴ) - (2⁻¹ : ℝ) • (A + Aᴴ) =
          (2⁻¹ : ℝ) • ((B - A) + (B - A)ᴴ) by simp only [Matrix.conjTranspose_sub]; module,
        norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
      linarith [norm_add_le (B - A) (B - A)ᴴ]
    exact (norm_mmwMap_sub_le (hH A) (hH B)).trans_lt (hbd.trans_lt hB)
  exact hmm.comp (PiLp.continuous_apply 2 _ i)

omit [Nonempty ι] [∀ i, Nontrivial (d i)] in
private lemma continuous_twoPointEst_fixed (δ : ℝ) (q : TwoPointSample d) :
    Continuous (fun X : JointMatrix d ↦ twoPointEst G δ X q.1 q.2) := by
  have hpq (c : ℝ) : Continuous (fun X : JointMatrix d ↦
      jointPivot d X δ + c • twoPointDir q.1 q.2) := by
    rw [show (fun X : JointMatrix d ↦ jointPivot d X δ + c • twoPointDir q.1 q.2) =
        fun X ↦ WithLp.toLp 2 (fun i ↦ pivotMatrix (d i) (X i) δ + c • twoPointDir q.1 q.2 i)
      from funext fun _ ↦ by ext i a b; simp]
    refine (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ ?_
    simp only [pivotMatrix_def]
    exact ((PiLp.continuous_apply 2 _ i).add ((continuous_const (y := δ / safetyRadius (d i))).smul
      (continuous_const.sub (PiLp.continuous_apply 2 _ i)))).add continuous_const
  have hqP : Continuous (fun X ↦ twoPointQueryPlus d X δ q.1 q.2) := by
    simp_rw [twoPointQueryPlus_def]; exact hpq δ
  have hqM : Continuous (fun X ↦ twoPointQueryMinus d X δ q.1 q.2) := by
    simp_rw [twoPointQueryMinus_def, sub_eq_add_neg, ← neg_smul]; exact hpq (-δ)
  rw [show (fun X ↦ twoPointEst G δ X q.1 q.2) = fun X ↦
    WithLp.toLp 2 (fun i ↦ twoPointEst G δ X q.1 q.2 i) from rfl]
  simp_rw [twoPointEst_apply]
  exact (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦
    ((continuous_const.mul <| ((G.continuous_expectedPayoff i).comp hqP).sub
      ((G.continuous_expectedPayoff i).comp hqM))).smul continuous_const

private lemma estSeq_stronglyMeasurable_of (proc : TwoPointProcess G Ω) (t : ℕ)
    (hX : StronglyMeasurable[proc.ℱ t] (fun ω ↦ proc.primalSeq ω t)) :
    StronglyMeasurable[proc.ℱ (t + 1)] (fun ω ↦ proc.estSeq ω t) := by
  classical
  rw [show (fun ω ↦ proc.estSeq ω t) = fun ω ↦ ∑ q : TwoPointSample d,
      Set.indicator {ω' | (proc.dirIdx t ω', proc.sign t ω') = q}
        (fun ω' ↦ twoPointEst G (proc.δ t) (proc.primalSeq ω' t) q.1 q.2) ω by
    ext ω; rw [Finset.sum_eq_single (proc.dirIdx t ω, proc.sign t ω)]
    · simp [estSeq_def]
    · intro q _ hq; simp [Set.indicator, hq.symm]
    · simp]
  exact sm_jm_sum Finset.univ fun q _ ↦
    ((continuous_twoPointEst_fixed (G := G) (proc.δ t) q).comp_stronglyMeasurable
      (hX.mono (proc.ℱ.mono (Nat.le_succ t)))).indicator
      ((proc.sample_meas t) (show @MeasurableSet _ ⊤ {q} from trivial))

theorem dualSeq_stronglyMeasurable (proc : TwoPointProcess G Ω) :
    ∀ t, StronglyMeasurable[proc.ℱ t] (fun ω ↦ proc.dualSeq ω t) := by
  intro t; induction t with
  | zero => exact proc.Y₀_meas
  | succ t ih =>
      have hX : StronglyMeasurable[proc.ℱ t] (fun ω ↦ proc.primalSeq ω t) := by
        rw [show (fun ω ↦ proc.primalSeq ω t) = fun ω ↦ jointMmwMap (hermPart (proc.dualSeq ω t))
          from funext fun ω ↦ by
            rw [primalSeq_def, hermPart_eq_self (proc.dualSeq_isHermitian ω t)]]
        exact continuous_jointMmwMap_comp_hermPart.comp_stronglyMeasurable ih
      exact sm_jm_add (ih.mono (proc.ℱ.mono (Nat.le_succ t)))
        (((PiLp.continuous_toLp 2 (fun i ↦ Matrix (d i) (d i) ℂ)).comp <| continuous_pi fun i ↦
          continuous_const.smul (PiLp.continuous_apply 2 (fun j ↦ Matrix (d j) (d j) ℂ) i))
          |>.comp_stronglyMeasurable (estSeq_stronglyMeasurable_of proc t hX))

theorem primalSeq_stronglyMeasurable (proc : TwoPointProcess G Ω) (t : ℕ) :
    StronglyMeasurable[proc.ℱ t] (fun ω ↦ proc.primalSeq ω t) := by
  rw [show (fun ω ↦ proc.primalSeq ω t) = fun ω ↦ jointMmwMap (hermPart (proc.dualSeq ω t))
    from funext fun ω ↦ by rw [primalSeq_def, hermPart_eq_self (proc.dualSeq_isHermitian ω t)]]
  exact continuous_jointMmwMap_comp_hermPart.comp_stronglyMeasurable
    (proc.dualSeq_stronglyMeasurable t)

theorem estSeq_stronglyMeasurable (proc : TwoPointProcess G Ω) (t : ℕ) :
    StronglyMeasurable[proc.ℱ (t + 1)] (fun ω ↦ proc.estSeq ω t) :=
  estSeq_stronglyMeasurable_of proc t (proc.primalSeq_stronglyMeasurable t)

/-- Conditional expectation of any `ℱ_t`-measurable function of `(ω, (dirIdx t ω, sign t ω))` equals
its uniform average over `TwoPointSample d` a.e. -/
theorem condExp_sample_ae_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (proc : TwoPointProcess G Ω) (t : ℕ) (f : Ω → TwoPointSample d → E)
    (hf_meas : ∀ q, StronglyMeasurable[proc.ℱ t] (fun ω ↦ f ω q))
    (hf_int : ∀ q, Integrable (fun ω ↦ f ω q) proc.μ) :
    proc.μ[fun ω ↦ f ω (proc.dirIdx t ω, proc.sign t ω) | proc.ℱ t] =ᵐ[proc.μ]
      fun ω ↦ (Fintype.card (TwoPointSample d) : ℝ)⁻¹ • ∑ q : TwoPointSample d, f ω q := by
  classical
  let _ : IsProbabilityMeasure proc.μ := proc.isProb
  let ind : TwoPointSample d → Ω → ℝ := fun q ↦
    {ω | (proc.dirIdx t ω, proc.sign t ω) = q}.indicator (fun _ ↦ (1 : ℝ))
  have hind_meas (q : TwoPointSample d) :
      StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ (proc.dirIdx t ω, proc.sign t ω)) ⊤]
        (ind q) :=
    (stronglyMeasurable_const (b := (1 : ℝ))).indicator ⟨{q}, trivial, rfl⟩
  have hind_ce (q : TwoPointSample d) :
      proc.μ[ind q | proc.ℱ t] =ᵐ[proc.μ] fun _ ↦ (Fintype.card (TwoPointSample d) : ℝ)⁻¹ := by
    have hm1 := (proc.sample_meas t).comap_le.trans (proc.ℱ.le (t + 1))
    refine (condExp_indep_eq hm1 (proc.ℱ.le t) (hind_meas q) (proc.sample_indep t)).trans
      (Filter.Eventually.of_forall fun _ ↦ ?_)
    have hset : MeasurableSet {ω | (proc.dirIdx t ω, proc.sign t ω) = q} :=
      proc.ℱ.le (t + 1) _ ((proc.sample_meas t) (show @MeasurableSet _ ⊤ {q} from trivial))
    rw [integral_indicator_const _ hset, smul_eq_mul, mul_one, Measure.real,
      proc.sample_law t q, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hterm_int (q : TwoPointSample d) : Integrable (fun ω ↦ ind q ω • f ω q) proc.μ :=
    (hf_int q).norm.mono' (((hind_meas q).mono ((proc.sample_meas t).comap_le.trans
      (proc.ℱ.le (t + 1)))).smul ((hf_meas q).mono (proc.ℱ.le t))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        by_cases h : (proc.dirIdx t ω, proc.sign t ω) = q <;> simp [ind, h])
  have hterm_ce (q : TwoPointSample d) :
      proc.μ[fun ω ↦ ind q ω • f ω q | proc.ℱ t] =ᵐ[proc.μ]
        fun ω ↦ (Fintype.card (TwoPointSample d) : ℝ)⁻¹ • f ω q := by
    have hind_int : Integrable (ind q) proc.μ := Integrable.of_bound ((hind_meas q).mono
      ((proc.sample_meas t).comap_le.trans (proc.ℱ.le (t + 1)))).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        by_cases h : (proc.dirIdx t ω, proc.sign t ω) = q <;> simp [ind, h])
    exact (condExp_smul_of_aestronglyMeasurable_right (μ := proc.μ) (m := proc.ℱ t) (f := ind q)
      (g := fun ω ↦ f ω q) hind_int (hterm_int q) (hf_meas q).aestronglyMeasurable).trans
      ((hind_ce q).mono fun ω hω ↦ by change proc.μ[ind q | proc.ℱ t] ω • f ω q = _; rw [hω])
  have hdecomp : (fun ω ↦ f ω (proc.dirIdx t ω, proc.sign t ω)) =
      fun ω ↦ ∑ q : TwoPointSample d, ind q ω • f ω q := by
    ext ω; rw [Finset.sum_eq_single (proc.dirIdx t ω, proc.sign t ω)]
    · simp [ind]
    · intro q _ hq; simp [ind, hq.symm]
    · simp
  have hsum_ce : ∀ s : Finset (TwoPointSample d),
      proc.μ[fun ω ↦ ∑ q ∈ s, ind q ω • f ω q | proc.ℱ t] =ᵐ[proc.μ]
        fun ω ↦ ∑ q ∈ s, (Fintype.card (TwoPointSample d) : ℝ)⁻¹ • f ω q := by
    intro s; induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]; exact Filter.Eventually.of_forall
          (congrFun (condExp_const (proc.ℱ.le t) (0 : E)))
    | insert q s hqs ih =>
        simp_rw [Finset.sum_insert hqs]
        refine (condExp_add (hterm_int q) (int_sum s fun r _ ↦ hterm_int r) (proc.ℱ t)).trans ?_
        filter_upwards [hterm_ce q, ih] with ω h1 h2; simp only [Pi.add_apply, h1, h2]
  rw [hdecomp]; filter_upwards [hsum_ce Finset.univ] with ω hω; rw [hω, Finset.smul_sum]

theorem condExp_estSeq_ae_eq (proc : TwoPointProcess G Ω) (t : ℕ) :
    proc.μ[fun ω ↦ proc.estSeq ω t | proc.ℱ t] =ᵐ[proc.μ]
      fun ω ↦ avgTwoPointEst G (proc.δ t) (proc.primalSeq ω t) := by
  let _ : IsProbabilityMeasure proc.μ := proc.isProb
  obtain ⟨_, G_lip, _, _, hG_nn, _, _, _, hLip, _⟩ := G.exists_payoff_bounds
  have hmeas (q : TwoPointSample d) : @StronglyMeasurable _ _
      (inferInstance : NormedAddCommGroup (JointMatrix d)).toUniformSpace.toTopologicalSpace
      (proc.ℱ t) (fun ω ↦ twoPointEst G (proc.δ t) (proc.primalSeq ω t) q.1 q.2) := by
    rw [← topologicalSpace_jointMatrix_eq]
    exact (continuous_twoPointEst_fixed (G := G) (proc.δ t) q).comp_stronglyMeasurable
      (proc.primalSeq_stronglyMeasurable t)
  simpa only [estSeq_def, avgTwoPointEst_def] using
    proc.condExp_sample_ae_eq (E := JointMatrix d) t
      (fun ω q ↦ twoPointEst G (proc.δ t) (proc.primalSeq ω t) q.1 q.2) hmeas fun q ↦
      Integrable.of_bound ((hmeas q).mono (proc.ℱ.le t)).aestronglyMeasurable
        ((Fintype.card ι : ℝ) * (maxTangentDim d : ℝ) * G_lip)
        (Filter.Eventually.of_forall fun ω ↦ by
          have hsq := norm_twoPointEst_sq_le G hG_nn hLip (proc.δ_pos t) (proc.δ_le t)
            (proc.primalSeq_mem_jointSpectraplex ω t) q.1 q.2
          nlinarith [norm_nonneg (twoPointEst G (proc.δ t) (proc.primalSeq ω t) q.1 q.2),
            show (0 : ℝ) ≤ (Fintype.card ι : ℝ) * (maxTangentDim d : ℝ) * G_lip by positivity])

/-- **Proposition 3(i) (`prop:2point`, `eq:2point-statistics`)**: conditional bias bound. -/
theorem condExp_twoPoint_bias_le {d : Fin 2 → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    [∀ i, Nontrivial (d i)] {G : QuantumGame (Fin 2) d Outcomes}
    (proc : TwoPointProcess G Ω) {L : ℝ} (hL_nn : 0 ≤ L)
    (hSmooth : ∀ i, ∀ X ∈ jointSpectraplex d, ∀ X' ∈ jointSpectraplex d,
      ‖G.payoffGrad i X - G.payoffGrad i X'‖ ≤ L * ‖X - X'‖) (t : ℕ) :
    (fun ω ↦ ‖proc.μ[fun ω' ↦ proc.estSeq ω' t | proc.ℱ t] ω -
        jointProjTraceless (G.jointPayoffGrad (proc.primalSeq ω t))‖) ≤ᵐ[proc.μ]
      fun _ ↦ 4 * (maxTangentDim d : ℝ) * L * proc.δ t := by
  filter_upwards [proc.condExp_estSeq_ae_eq t] with ω hω
  rw [hω]
  have h := norm_avg_twoPointEst_sub_projTraceless_le G hL_nn hSmooth (proc.δ_pos t) (proc.δ_le t)
    (proc.primalSeq_mem_jointSpectraplex ω t)
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h
  linarith [show (0 : ℝ) ≤ (maxTangentDim d : ℝ) * L * proc.δ t by
    have := (proc.δ_pos t).le; positivity]

/-- **Proposition 3(ii) (`prop:2point`, `eq:2point-statistics`)**:
conditional second-moment bound. -/
theorem condExp_twoPoint_norm_sq_le {d : Fin 2 → Type*} [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] [∀ i, Nontrivial (d i)] {G : QuantumGame (Fin 2) d Outcomes}
    (proc : TwoPointProcess G Ω) {G_lip : ℝ} (hG_nn : 0 ≤ G_lip)
    (hLip : ∀ i, ∀ X ∈ jointSpectraplex d, ∀ X' ∈ jointSpectraplex d,
      |G.expectedPayoff i X - G.expectedPayoff i X'| ≤ G_lip * ‖X - X'‖) (t : ℕ) :
    proc.μ[fun ω ↦ ‖proc.estSeq ω t‖ ^ 2 | proc.ℱ t] ≤ᵐ[proc.μ]
      fun _ ↦ 16 * (maxTangentDim d : ℝ) ^ 2 * G_lip ^ 2 := by
  let _ : IsProbabilityMeasure proc.μ := proc.isProb
  have hbd (ω : Ω) (q : TwoPointSample d) :
      ‖twoPointEst G (proc.δ t) (proc.primalSeq ω t) q.1 q.2‖ ^ 2 ≤
        4 * (maxTangentDim d : ℝ) ^ 2 * G_lip ^ 2 := by
    have h := norm_twoPointEst_sq_le G hG_nn hLip (proc.δ_pos t) (proc.δ_le t)
      (proc.primalSeq_mem_jointSpectraplex ω t) q.1 q.2
    simp only [Fintype.card_fin, Nat.cast_ofNat] at h; linarith
  have hsm (q : TwoPointSample d) : StronglyMeasurable[proc.ℱ t]
      (fun ω ↦ ‖twoPointEst G (proc.δ t) (proc.primalSeq ω t) q.1 q.2‖ ^ 2) :=
    (continuous_norm.pow 2).comp_stronglyMeasurable <| by
      rw [← topologicalSpace_jointMatrix_eq]
      exact (continuous_twoPointEst_fixed (G := G) (proc.δ t) q).comp_stronglyMeasurable
        (proc.primalSeq_stronglyMeasurable t)
  have hce := proc.condExp_sample_ae_eq t
    (fun ω q ↦ ‖twoPointEst G (proc.δ t) (proc.primalSeq ω t) q.1 q.2‖ ^ 2) hsm
    (fun q ↦ Integrable.of_bound ((hsm q).mono (proc.ℱ.le t)).aestronglyMeasurable
      (4 * (maxTangentDim d : ℝ) ^ 2 * G_lip ^ 2) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbd ω q))
  filter_upwards [hce] with ω hω
  rw [show (fun ω' ↦ ‖proc.estSeq ω' t‖ ^ 2) = fun ω' ↦
    ‖twoPointEst G (proc.δ t) (proc.primalSeq ω' t) (proc.dirIdx t ω') (proc.sign t ω')‖ ^ 2
    from rfl, hω, smul_eq_mul]
  have hne := nonempty_twoPointSample d
  have hcp : (0 : ℝ) < Fintype.card (TwoPointSample d) := Nat.cast_pos.mpr Fintype.card_pos
  have hle : (Fintype.card (TwoPointSample d) : ℝ)⁻¹ *
      ∑ q : TwoPointSample d, ‖twoPointEst G (proc.δ t) (proc.primalSeq ω t) q.1 q.2‖ ^ 2 ≤
      4 * (maxTangentDim d : ℝ) ^ 2 * G_lip ^ 2 :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ hbd ω q) (by positivity)).trans_eq <| by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hcp.ne', one_mul]
  nlinarith [sq_nonneg ((maxTangentDim d : ℝ) * G_lip)]

end TwoPointProcess

section Canonical
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Nontrivial (d i)]
variable {Outcomes : Type*} [Fintype Outcomes]

/-- Canonical i.i.d. `TwoPointProcess` via `Measure.infinitePiNat` for any `G`, `Y₀`, `γ`, `δ`. -/
def canonicalTwoPointProcess (G : QuantumGame ι d Outcomes) (Y₀ : JointMatrix d)
    (hY₀ : ∀ i, (Y₀ i).IsHermitian) (γ δ : ℕ → ℝ) (hδ_pos : ∀ t, 0 < δ t)
    (hδ_le : ∀ t i, δ t ≤ safetyRadius (d i)) : TwoPointProcess G (ℕ → TwoPointSample d) := by
  let _ : Countable ι := Finite.to_countable
  have hsing_b (i : ι) (x : BasisIndex (d i)) : MeasurableSet ({x} : Set (BasisIndex (d i))) := by
    rcases x with a | (b | c) <;> rw [measurableSet_sum_iff, measurableSet_sum_iff]
    · exact ⟨by convert measurableSet_singleton a; ext; simp,
        by convert MeasurableSet.empty; ext; simp, by convert MeasurableSet.empty; ext; simp⟩
    · exact ⟨by convert MeasurableSet.empty; ext; simp,
        by convert measurableSet_singleton b; ext; simp, by convert MeasurableSet.empty; ext; simp⟩
    · exact ⟨by convert MeasurableSet.empty; ext; simp,
        by convert MeasurableSet.empty; ext; simp, by convert measurableSet_singleton c; ext; simp⟩
  let _ : MeasurableSingletonClass (TwoPointSample d) := ⟨fun ⟨e, s⟩ ↦ by
    rw [show ({(e, s)} : Set (TwoPointSample d)) = (Set.univ.pi fun i ↦ {e i}) ×ˢ
      (Set.univ.pi fun i ↦ {s i}) by ext ⟨a, b⟩; simp [funext_iff]]
    exact (MeasurableSet.univ_pi fun i ↦ hsing_b i (e i)).prod
      (MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (s i))⟩
  have hne := nonempty_twoPointSample d
  have hcp : (0 : ℝ) < Fintype.card (TwoPointSample d) := Nat.cast_pos.mpr Fintype.card_pos
  have htop : (inferInstance : MeasurableSpace (TwoPointSample d)) = ⊤ := by
    ext s; simp [s.toFinite.measurableSet]
  let ν : Measure (TwoPointSample d) :=
    (mixedStrategyPMF (fun _ : TwoPointSample d ↦ (Fintype.card (TwoPointSample d) : ℝ)⁻¹)
      (fun _ ↦ inv_nonneg.mpr hcp.le) (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcp.ne'])).toMeasure
  let _ : IsProbabilityMeasure ν := PMF.toMeasure.isProbabilityMeasure _
  let μ : Measure (ℕ → TwoPointSample d) := Measure.infinitePiNat (fun _ : ℕ ↦ ν)
  have hμ_eq : μ = Measure.infinitePi (fun _ : ℕ ↦ ν) :=
    ((Measure.isProjectiveLimit_infinitePi _).unique
      (Measure.isProjectiveLimit_infinitePiNat _)).symm
  have hprob : IsProbabilityMeasure μ := by rw [hμ_eq]; infer_instance
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → TwoPointSample d)) :=
    { seq := fun t ↦ ⨆ k < t, MeasurableSpace.comap (fun ω : ℕ → TwoPointSample d ↦ ω k) ⊤
      mono' := fun s t hst ↦ iSup₂_le fun k hk ↦ le_iSup₂_of_le k (lt_of_lt_of_le hk hst) le_rfl
      le' := fun t ↦ iSup₂_le fun k _ ↦ by rw [← htop]; exact (measurable_pi_apply k).comap_le }
  refine
    { μ := μ, isProb := hprob, ℱ := ℱ, Y₀ := fun _ ↦ Y₀, Y₀_meas := stronglyMeasurable_const
      Y₀_herm := fun _ ↦ hY₀, γ := γ, δ := δ, δ_pos := hδ_pos, δ_le := hδ_le
      dirIdx := fun t ω ↦ (ω t).1, sign := fun t ω ↦ (ω t).2
      sample_meas := fun t ↦ Measurable.of_comap_le (le_iSup₂_of_le t (Nat.lt_succ_self t) le_rfl)
      sample_indep := fun t ↦ by
        rw [hμ_eq]
        have hind := TauCeti.Probability.indepFun_domRestrict_infinitePi (P := fun _ : ℕ ↦ ν)
          (S := {t}) (T := Finset.range t) (hST := by simp)
        have hle_res (A : Set ℕ) (k : ℕ) (hk : k ∈ A) :
            MeasurableSpace.comap (fun ω : ℕ → TwoPointSample d ↦ ω k) ⊤ ≤
              MeasurableSpace.comap (fun x : ℕ → TwoPointSample d ↦ A.domRestrict x)
                MeasurableSpace.pi := by
          rw [← htop, show (fun ω : ℕ → TwoPointSample d ↦ ω k) = (fun f : A → _ ↦ f ⟨k, hk⟩) ∘
              (fun x ↦ A.domRestrict x) from rfl, ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono (measurable_pi_apply (⟨k, hk⟩ : A)).comap_le
        exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hind (iSup₂_le fun k hk ↦
            hle_res (Finset.range t : Set ℕ) k (by simpa using hk)))
          (by simpa only [Prod.mk.eta] using hle_res ({t} : Set ℕ) t (Set.mem_singleton t))
      sample_law := fun t q ↦ by
        rw [hμ_eq, show {ω : ℕ → TwoPointSample d | ((ω t).1, (ω t).2) = q} =
            (fun ω ↦ ω t) ⁻¹' {q} from by ext; simp, ← Measure.map_apply
          (measurable_pi_apply t) (measurableSet_singleton q), Measure.infinitePi_map_eval,
          PMF.toMeasure_apply_singleton _ q (measurableSet_singleton q), mixedStrategyPMF_apply,
          ENNReal.ofReal_inv_of_pos hcp, ENNReal.ofReal_natCast] }

@[simp] theorem canonicalTwoPointProcess_Y₀ (G : QuantumGame ι d Outcomes) (Y₀ : JointMatrix d)
    (hY₀ : ∀ i, (Y₀ i).IsHermitian) (γ δ : ℕ → ℝ) (hδ_pos : ∀ t, 0 < δ t)
    (hδ_le : ∀ t i, δ t ≤ safetyRadius (d i)) (ω : ℕ → TwoPointSample d) :
    (canonicalTwoPointProcess G Y₀ hY₀ γ δ hδ_pos hδ_le).Y₀ ω = Y₀ := by rfl
@[simp] theorem canonicalTwoPointProcess_γ (G : QuantumGame ι d Outcomes) (Y₀ : JointMatrix d)
    (hY₀ : ∀ i, (Y₀ i).IsHermitian) (γ δ : ℕ → ℝ) (hδ_pos : ∀ t, 0 < δ t)
    (hδ_le : ∀ t i, δ t ≤ safetyRadius (d i)) (t : ℕ) :
    (canonicalTwoPointProcess G Y₀ hY₀ γ δ hδ_pos hδ_le).γ t = γ t := by rfl
@[simp] theorem canonicalTwoPointProcess_δ (G : QuantumGame ι d Outcomes) (Y₀ : JointMatrix d)
    (hY₀ : ∀ i, (Y₀ i).IsHermitian) (γ δ : ℕ → ℝ) (hδ_pos : ∀ t, 0 < δ t)
    (hδ_le : ∀ t i, δ t ≤ safetyRadius (d i)) (t : ℕ) :
    (canonicalTwoPointProcess G Y₀ hY₀ γ δ hδ_pos hδ_le).δ t = δ t := by rfl

end Canonical
end StochasticProcess

end Papers.arxiv_2311_02423
