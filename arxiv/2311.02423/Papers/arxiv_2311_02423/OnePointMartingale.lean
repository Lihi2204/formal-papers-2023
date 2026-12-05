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

public import Papers.arxiv_2311_02423.OnePointBandit
public import Papers.arxiv_2311_02423.MirrorStep

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# One-Point Bandit Noise Martingale and Pointwise Template

Establishes the `L²` martingale orthogonality and pointwise anchored-gap template inequality
needed for Theorem 3 (`\label{thm:1point}`, `Body/BMMW.tex:228-242`,
`Appendix/App-BMMW.tex:394-448`) of Algorithm 1 (`(3MW)` with one-point bandit feedback
`(1PE)`):
- `jointReTraceCLM` and `estNoise`: joint real Frobenius pairing and conditional zero-mean
  estimator noise.
- `integral_jointReTrace_estNoise_eq_zero` and `integral_norm_sum_estNoise_sq_le`: `L²`
  martingale orthogonality and cumulative variance bound.
- `onePoint_anchoredGap_pointwise_le`: pointwise anchored duality-gap bound.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_02423

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Section 1: Joint Trace Pairing, Probability Bounds, and Martingale Orthogonality -/

section Helpers

/-- Continuity of a finite sum of continuous functions. -/
lemma continuous_sum_finset {ι X α : Type*} [TopologicalSpace X] [AddCommMonoid α]
    [TopologicalSpace α] [ContinuousAdd α] (s : Finset ι) {f : ι → X → α}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def jointReTrace {ι : Type*} [Fintype ι] {d : ι → Type*} [∀ i, Fintype (d i)]
    (A B : JointMatrix d) : ℝ :=
  ∑ i : ι, RCLike.re (A i * B i).trace

private lemma jointReTrace_comm {ι : Type*} [Fintype ι] {d : ι → Type*} [∀ i, Fintype (d i)]
    (A B : JointMatrix d) : jointReTrace A B = jointReTrace B A :=
  Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.trace_mul_comm]

/-- Frobenius bound on `|re (trace (A * B))|` when `A` is Hermitian. -/
lemma abs_re_trace_mul_le {m : Type*} [Fintype m] {A B : Matrix m m ℂ}
    (hA : A.IsHermitian) : |RCLike.re (A * B).trace| ≤ ‖A‖ * ‖B‖ := by
  have hinner : RCLike.re (A * B).trace = RCLike.re ⟪A, B⟫_ℂ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hA.eq]
  exact hinner ▸ (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

private lemma abs_jointReTrace_aux {ι : Type*} [Fintype ι] {d : ι → Type*} [∀ i, Fintype (d i)]
    (A B : JointMatrix d) : |jointReTrace A B| ≤ ‖A‖ * ‖B‖ := by
  have h1 : |jointReTrace A B| ≤ ∑ i : ι, ‖A i‖ * ‖B i‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hinner : RCLike.re (A i * B i).trace = RCLike.re ⟪(A i)ᴴ, B i⟫_ℂ := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [hinner]
    refine (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq ?_)
    rw [Matrix.frobenius_norm_conjTranspose]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : ι ↦ ‖A i‖) (fun i : ι ↦ ‖B i‖)
  rw [← PiLp.norm_sq_eq_of_L2, ← PiLp.norm_sq_eq_of_L2] at hcs
  have hsqrt : ∑ i : ι, ‖A i‖ * ‖B i‖ ≤ ‖A‖ * ‖B‖ := by
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      ← Real.sqrt_sq (mul_nonneg (norm_nonneg A) (norm_nonneg B))]
    exact Real.sqrt_le_sqrt (by simpa [mul_pow] using hcs)
  exact h1.trans hsqrt

private def entryCLM {ι : Type*} [Fintype ι] {d : ι → Type*} [∀ i, Fintype (d i)]
    (i : ι) (a b : d i) (φ : ℂ →ₗ[ℝ] ℝ) (hφ : ∀ z : ℂ, |φ z| ≤ ‖z‖) :
    JointMatrix d →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ φ (X i a b)
      map_add' := fun X Y ↦ by simp
      map_smul' := fun c X ↦ by
        rw [PiLp.smul_apply, Matrix.smul_apply, φ.map_smul, RingHom.id_apply, smul_eq_mul] }
    1 fun X ↦ by
      rw [Real.norm_eq_abs, one_mul]
      exact (hφ (X i a b)).trans
        ((Matrix.norm_apply_le_frobenius_norm (X i) a b).trans (PiLp.norm_apply_le X i))

/-- Joint real trace pairing as a continuous bilinear map on `JointMatrix d`. -/
def jointReTraceCLM {ι : Type*} [Fintype ι] {d : ι → Type*} [∀ i, Fintype (d i)] :
    JointMatrix d →L[ℝ] JointMatrix d →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun A ↦
        { toFun := fun B ↦ jointReTrace A B
          map_add' := fun B₁ B₂ ↦ by
            simp only [jointReTrace, PiLp.add_apply, mul_add, Matrix.trace_add, map_add,
              Finset.sum_add_distrib]
          map_smul' := fun c B ↦ by
            simp only [jointReTrace, PiLp.smul_apply, Matrix.mul_smul, Matrix.trace_smul,
              RCLike.smul_re, RingHom.id_apply, smul_eq_mul, Finset.mul_sum] }
      map_add' := fun A₁ A₂ ↦ by
        ext B; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, jointReTrace,
          PiLp.add_apply, add_mul, Matrix.trace_add, map_add, Finset.sum_add_distrib]
      map_smul' := fun c A ↦ by
        ext B; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, jointReTrace,
          PiLp.smul_apply, Matrix.smul_mul, Matrix.trace_smul, RCLike.smul_re, RingHom.id_apply,
          smul_eq_mul, Finset.mul_sum] }
    1 fun A B ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, one_mul] using
        abs_jointReTrace_aux A B

/-- Entrywise formula for `jointReTraceCLM`. -/
@[simp]
lemma jointReTraceCLM_apply {ι : Type*} [Fintype ι] {d : ι → Type*} [∀ i, Fintype (d i)]
    (A B : JointMatrix d) : jointReTraceCLM A B = ∑ i : ι, RCLike.re (A i * B i).trace := by rfl

/-- Cauchy–Schwarz Frobenius bound on the joint real trace pairing. -/
lemma abs_jointReTrace_le {ι : Type*} [Fintype ι] {d : ι → Type*} [∀ i, Fintype (d i)]
    (A B : JointMatrix d) : |jointReTraceCLM A B| ≤ ‖A‖ * ‖B‖ :=
  abs_jointReTrace_aux A B

private lemma jointReTraceCLM_comm {ι : Type*} [Fintype ι] {d : ι → Type*} [∀ i, Fintype (d i)]
    (A B : JointMatrix d) : jointReTraceCLM A B = jointReTraceCLM B A :=
  jointReTrace_comm A B

private lemma jointReTraceCLM_self_of_isHermitian {ι : Type*} [Fintype ι] {d : ι → Type*}
    [∀ i, Fintype (d i)] {A : JointMatrix d} (hA : ∀ i, (A i).IsHermitian) :
    jointReTraceCLM A A = ‖A‖ ^ 2 := by
  rw [jointReTraceCLM_apply, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) (A i)
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, (hA i).eq] at h; exact h

private lemma norm_add_sq_eq_of_isHermitian {ι : Type*} [Fintype ι] {d : ι → Type*}
    [∀ i, Fintype (d i)] {A B : JointMatrix d}
    (hA : ∀ i, (A i).IsHermitian) (hB : ∀ i, (B i).IsHermitian) :
    ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + 2 * jointReTraceCLM A B + ‖B‖ ^ 2 := by
  rw [← jointReTraceCLM_self_of_isHermitian fun i ↦ (hA i).add (hB i)]
  simp only [map_add, add_apply, jointReTraceCLM_self_of_isHermitian hA,
    jointReTraceCLM_self_of_isHermitian hB, jointReTraceCLM_comm B A]; ring

private lemma stronglyMeasurable_jointReTraceCLM {ι : Type*} [Fintype ι] {d : ι → Type*}
    [∀ i, Fintype (d i)] {Ω : Type*} {m : MeasurableSpace Ω} {f g : Ω → JointMatrix d}
    (hf : StronglyMeasurable[m] f) (hg : StronglyMeasurable[m] g) :
    StronglyMeasurable[m] (fun ω ↦ jointReTraceCLM (f ω) (g ω)) := by
  simp only [jointReTraceCLM_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    Complex.continuous_re.comp_stronglyMeasurable <|
      Finset.stronglyMeasurable_fun_sum Finset.univ fun a _ ↦
        Finset.stronglyMeasurable_fun_sum Finset.univ fun b _ ↦ ?_
  exact (((continuous_apply_apply a b).comp
      (PiLp.continuous_apply 2 (fun j ↦ Matrix (d j) (d j) ℂ) i)).comp_stronglyMeasurable hf).mul
    (((continuous_apply_apply b a).comp
      (PiLp.continuous_apply 2 (fun j ↦ Matrix (d j) (d j) ℂ) i)).comp_stronglyMeasurable hg)

/-- Strict lower bound `1 < log (|d 0| * |d 1|)` for nontrivial player dimensions. -/
lemma one_lt_log_card_prod {d : Fin 2 → Type*} [∀ i, Fintype (d i)]
    [∀ i, Nontrivial (d i)] :
    1 < Real.log ((Fintype.card (d 0) : ℝ) * Fintype.card (d 1)) := by
  have hexp4 : Real.exp 1 < 4 := by
    have hb := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 2) (by norm_num)
    have hsum : (∑ m ∈ Finset.range 2, (1 : ℝ) ^ m / m.factorial) = 2 := by
      simp [Finset.sum_range_succ]; norm_num
    rw [hsum] at hb; have hle := (abs_sub_le_iff.mp hb).1; norm_num at hle; linarith
  have hc0 : (2 : ℝ) ≤ Fintype.card (d 0) := by exact_mod_cast Fintype.one_lt_card (α := d 0)
  have hc1 : (2 : ℝ) ≤ Fintype.card (d 1) := by exact_mod_cast Fintype.one_lt_card (α := d 1)
  have h4 : Real.exp 1 < (Fintype.card (d 0) : ℝ) * Fintype.card (d 1) := by nlinarith
  simpa using (Real.lt_log_iff_exp_lt (by positivity)).mpr h4

/-- Lower bound `3 ≤ onePointMaxTangentDim d` for nontrivial 2-player dimensions. -/
lemma three_le_onePointMaxTangentDim {d : Fin 2 → Type*} [∀ i, Fintype (d i)]
    [∀ i, Nontrivial (d i)] : (3 : ℝ) ≤ (onePointMaxTangentDim d : ℝ) := by
  have hc0 : 2 ≤ Fintype.card (d 0) := Fintype.one_lt_card (α := d 0)
  have h3 : 3 ≤ Fintype.card (BasisIndex (d 0)) := by
    rw [card_basisIndex]; have : 4 ≤ Fintype.card (d 0) ^ 2 := by nlinarith
    omega
  exact le_trans (by exact_mod_cast h3) (card_basisIndex_le_onePointMaxTangentDim d 0)

/-- Cauchy–Schwarz inequality `(∫ f)^2 ≤ ∫ f^2` on a probability space. -/
lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
  let c : ℝ := ∫ x, f x ∂μ
  have h0 : 0 ≤ ∫ ω, (f ω - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub : (fun ω ↦ (f ω - c) ^ 2) = fun ω ↦ (f ω ^ 2 - 2 * c * f ω) + c ^ 2 := by
    funext ω; ring
  have h2c : Integrable (fun ω ↦ 2 * c * f ω) μ := hf.const_mul (2 * c)
  have hsub_int : Integrable (fun ω ↦ f ω ^ 2 - 2 * c * f ω) μ := hf2.sub h2c
  rw [hsub, integral_add hsub_int (integrable_const (c ^ 2)), integral_sub hf2 h2c,
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at h0
  dsimp only [c] at h0; linarith

/-- Frobenius norm bound `‖X‖ ≤ √2` on the 2-player joint spectraplex. -/
lemma norm_le_sqrt_two_of_mem_jointSpectraplex {d : Fin 2 → Type*} [∀ i, Fintype (d i)]
    {X : JointMatrix d} (hX : X ∈ jointSpectraplex d) : ‖X‖ ≤ Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg X), PiLp.norm_sq_eq_of_L2]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin 2, ‖X i‖ ^ 2 ≤ ∑ _i : Fin 2, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦
          (isDensityMatrix_of_mem_jointSpectraplex hX i).frobenius_norm_sq_le_one
    _ = 2 := by simp

/-- The spectraplex of density matrices on a nonempty finite type is nonempty. -/
lemma spectraplex_nonempty (m : Type*) [Fintype m] [Nonempty m] :
    (spectraplex m).Nonempty := by
  classical
  exact ⟨(Fintype.card m : ℝ)⁻¹ • 1,
    mem_spectraplex_iff.mpr Matrix.isDensityMatrix_inv_card_smul_one⟩

end Helpers

/-! ### Section 2: Pivot-Average Continuity, Noise Martingale, and Pointwise Template -/

section MartingaleAndTemplate

private def pivotAvg {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] {Outcomes : Type*} [Fintype Outcomes]
    (G : QuantumGame ι d Outcomes) (δ : ℝ) (X : JointMatrix d) : JointMatrix d :=
  jointProjTraceless (G.jointPayoffGrad (jointPivot d X δ))

private lemma continuous_jointProjTraceless {ι : Type*} [Finite ι] {d : ι → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] :
    Continuous (jointProjTraceless (d := d)) := by
  let _ := Fintype.ofFinite ι
  let L : JointMatrix d →ₗ[ℝ] JointMatrix d :=
    { toFun := jointProjTraceless
      map_add' := jointProjTraceless_add
      map_smul' := fun c V ↦ jointProjTraceless_smul c V }
  exact (LinearMap.mkContinuous L 1 fun V ↦
    (norm_jointProjTraceless_le V).trans_eq (one_mul _).symm).continuous

private lemma continuous_jointPayoffGrad {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] {Outcomes : Type*} [Fintype Outcomes]
    (G : QuantumGame ι d Outcomes) : Continuous G.jointPayoffGrad := by
  rw [show G.jointPayoffGrad = fun X ↦ WithLp.toLp 2 fun i ↦ G.payoffGrad i X from
    funext fun X ↦ by ext i; simp]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ G.continuous_payoffGrad i)

private lemma continuous_pivotAvg {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] {Outcomes : Type*} [Fintype Outcomes]
    (G : QuantumGame ι d Outcomes) (δ : ℝ) : Continuous (pivotAvg G δ) := by
  have hpiv : Continuous (fun X : JointMatrix d ↦ jointPivot d X δ) := by
    rw [show (fun X : JointMatrix d ↦ jointPivot d X δ) = fun X ↦ WithLp.toLp 2 fun i ↦
        X i + (δ / safetyRadius (d i)) • (refMatrix (d i) - X i) by
      funext X; ext i; simp [jointPivot_apply, pivotMatrix_def]]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    have hi := PiLp.continuous_apply 2 (fun j ↦ Matrix (d j) (d j) ℂ) i
    exact hi.add ((continuous_const.sub hi).const_smul (δ / safetyRadius (d i)))
  exact continuous_jointProjTraceless.comp ((continuous_jointPayoffGrad G).comp hpiv)

private lemma exists_pivotAvg_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Nontrivial (d i)]
    {Outcomes : Type*} [Fintype Outcomes] (G : QuantumGame ι d Outcomes) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X ∈ jointSpectraplex d, ∀ δ : ℝ, 0 ≤ δ →
      (∀ i, δ ≤ safetyRadius (d i)) → ‖pivotAvg G δ X‖ ≤ C := by
  have hgrad : Continuous (fun X : JointMatrix d ↦ jointProjTraceless (G.jointPayoffGrad X)) :=
    continuous_jointProjTraceless.comp (continuous_jointPayoffGrad G)
  obtain ⟨C, hC⟩ := (isCompact_jointSpectraplex d).exists_bound_of_continuousOn hgrad.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun X hX δ hδ0 hδr ↦ ?_⟩
  have hpiv : jointPivot d X δ ∈ jointSpectraplex d := mem_jointSpectraplex_of_forall fun i ↦ by
    rw [jointPivot_apply]
    exact mem_spectraplex_iff.mp <| pivotMatrix_mem_spectraplex (Fintype.one_lt_card (α := d i))
      (mem_spectraplex_iff.mpr (isDensityMatrix_of_mem_jointSpectraplex hX i)) hδ0 (hδr i)
  exact (hC _ hpiv).trans (le_max_left _ _)

/-- Martingale-difference noise `est P t - pivotAvg` of the one-point estimator at round `t`. -/
def estNoise {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Nontrivial (d i)]
    {Outcomes : Type*} [Fintype Outcomes] {G : QuantumGame ι d Outcomes}
    {Ω : Type*} [MeasurableSpace Ω] (P : OnePointProcess G Ω) (t : ℕ) (ω : Ω) :
    JointMatrix d :=
  P.est t ω - pivotAvg G (P.δ t) (P.primalSeq ω t)

private lemma pivotAvg_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] {Outcomes : Type*} [Fintype Outcomes]
    (G : QuantumGame ι d Outcomes) (δ : ℝ) (X : JointMatrix d) (i : ι) :
    (pivotAvg G δ X i).IsHermitian := by
  dsimp only [pivotAvg]; rw [jointProjTraceless_apply]
  exact (mem_tangentSpace_iff.mp (projTraceless_mem_tangentSpace _)).1

private lemma estNoise_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Nontrivial (d i)]
    {Outcomes : Type*} [Fintype Outcomes] {G : QuantumGame ι d Outcomes}
    {Ω : Type*} [MeasurableSpace Ω] (P : OnePointProcess G Ω) (t : ℕ) (ω : Ω) (i : ι) :
    (estNoise P t ω i).IsHermitian :=
  (P.est_isHermitian t ω i).sub (pivotAvg_isHermitian G (P.δ t) (P.primalSeq ω t) i)

private lemma pivotAvg_stronglyMeasurable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Nontrivial (d i)]
    {Outcomes : Type*} [Fintype Outcomes] {G : QuantumGame ι d Outcomes}
    {Ω : Type*} [MeasurableSpace Ω] (P : OnePointProcess G Ω) (t : ℕ) :
    StronglyMeasurable[P.ℱ t] (fun ω ↦ pivotAvg G (P.δ t) (P.primalSeq ω t)) :=
  (continuous_pivotAvg G (P.δ t)).comp_stronglyMeasurable (P.primalSeq_stronglyMeasurable t)

/-- `ℱ (t + 1)`-strong measurability of the one-point estimator noise `estNoise P t`. -/
lemma estNoise_stronglyMeasurable_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Nontrivial (d i)]
    {Outcomes : Type*} [Fintype Outcomes] {G : QuantumGame ι d Outcomes}
    {Ω : Type*} [MeasurableSpace Ω] (P : OnePointProcess G Ω) (t : ℕ) :
    StronglyMeasurable[P.ℱ (t + 1)] (estNoise P t) := by
  have : IsTopologicalAddGroup (JointMatrix d) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  exact (P.est_stronglyMeasurable_succ t).sub
    ((pivotAvg_stronglyMeasurable P t).mono (P.ℱ.mono (Nat.le_succ t)))

private lemma norm_est_le_of_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Nontrivial (d i)]
    {Outcomes : Type*} [Fintype Outcomes] {G : QuantumGame ι d Outcomes}
    {Ω : Type*} [MeasurableSpace Ω] (P : OnePointProcess G Ω) (t : ℕ) {B : ℝ}
    (hB : ∀ i ω₀, |G.payoffObs i ω₀| ≤ B) (ω : Ω) :
    ‖P.est t ω‖ ≤ Real.sqrt
      ((Fintype.card ι : ℝ) * (onePointMaxTangentDim d : ℝ) ^ 2 * B ^ 2 / (P.δ t) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), OnePointProcess.est_def]
  exact Real.sqrt_le_sqrt <| norm_onePointEst_sq_le G
    (card_basisIndex_le_onePointMaxTangentDim d) (fun i ↦ hB i (P.outcome t ω)) (P.dirIdx t ω)

/-- Uniform norm bound on the one-point estimator noise `estNoise P t`. -/
lemma estNoise_bounded {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → Type*}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [∀ i, Nontrivial (d i)]
    {Outcomes : Type*} [Fintype Outcomes] {G : QuantumGame ι d Outcomes}
    {Ω : Type*} [MeasurableSpace Ω] (P : OnePointProcess G Ω) (t : ℕ) :
    ∃ C : ℝ, ∀ ω, ‖estNoise P t ω‖ ≤ C := by
  obtain ⟨B, _, _, _, _, _, hB_obs, _, _, _⟩ := G.exists_payoff_bounds
  obtain ⟨Cavg, _, hCavg⟩ := exists_pivotAvg_bound G
  let Cest := Real.sqrt
    ((Fintype.card ι : ℝ) * (onePointMaxTangentDim d : ℝ) ^ 2 * B ^ 2 / (P.δ t) ^ 2)
  exact ⟨Cest + Cavg, fun ω ↦ (norm_sub_le _ _).trans <| add_le_add
    (norm_est_le_of_bound P t hB_obs ω)
    (hCavg _ (P.primalSeq_mem_jointSpectraplex ω t) (P.δ t) (P.δ_pos t).le
      (P.δ_le_safetyRadius t))⟩

/-- Strongly measurable uniformly bounded maps on a probability space are integrable. -/
lemma integrable_of_stronglyMeasurable_bounded {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] {f : Ω → E}
    (hf_sm : StronglyMeasurable f) (hf_bdd : ∃ C : ℝ, ∀ ω, ‖f ω‖ ≤ C) :
    Integrable f μ :=
  let ⟨C, hC⟩ := hf_bdd
  Integrable.of_bound hf_sm.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

/-- Integrability of the joint real trace pairing of two strongly measurable bounded maps. -/
lemma integrable_jointReTraceCLM {ι : Type*} [Fintype ι] {d : ι → Type*}
    [∀ i, Fintype (d i)] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → JointMatrix d} (hf_sm : StronglyMeasurable f)
    (hg_sm : StronglyMeasurable g) (hf_bdd : ∃ Cf : ℝ, ∀ ω, ‖f ω‖ ≤ Cf)
    (hg_bdd : ∃ Cg : ℝ, ∀ ω, ‖g ω‖ ≤ Cg) :
    Integrable (fun ω ↦ jointReTraceCLM (f ω) (g ω)) μ := by
  obtain ⟨Cf, hCf⟩ := hf_bdd; obtain ⟨Cg, hCg⟩ := hg_bdd
  refine integrable_of_stronglyMeasurable_bounded (stronglyMeasurable_jointReTraceCLM hf_sm hg_sm)
    ⟨max Cf 0 * max Cg 0, fun ω ↦ ?_⟩
  rw [Real.norm_eq_abs]
  exact (abs_jointReTrace_le _ _).trans <| mul_le_mul ((hCf ω).trans (le_max_left _ _))
    ((hCg ω).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)

/-- Martingale orthogonality: `E[⟪estNoise P t, g⟫] = 0` for `ℱ t`-measurable bounded `g`. -/
lemma integral_jointReTrace_estNoise_eq_zero {d : Fin 2 → Type*} [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] [∀ i, Nontrivial (d i)] {Outcomes : Type*} [Fintype Outcomes]
    {G : QuantumGame (Fin 2) d Outcomes} {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : OnePointProcess G Ω) (t : ℕ) {g : Ω → JointMatrix d}
    (hg_sm : StronglyMeasurable[P.ℱ t] g) (hg_bdd : ∃ C : ℝ, ∀ ω, ‖g ω‖ ≤ C) :
    ∫ ω, jointReTraceCLM (estNoise P t ω) (g ω) ∂P.μ = 0 := by
  let _ := P.isProbabilityMeasure
  let _ : ContinuousENorm (JointMatrix d) :=
    SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm
  let avg := fun ω ↦ pivotAvg G (P.δ t) (P.primalSeq ω t)
  obtain ⟨B, _, _, _, _, _, hB_obs, _, _, _⟩ := G.exists_payoff_bounds
  obtain ⟨Cavg, _, hCavg⟩ := exists_pivotAvg_bound G
  obtain ⟨Cn, hCn⟩ := estNoise_bounded P t; obtain ⟨Cg, hCg⟩ := hg_bdd
  have hest_int : Integrable (P.est t) P.μ := integrable_of_stronglyMeasurable_bounded
    ((P.est_stronglyMeasurable_succ t).mono (P.ℱ.le (t + 1))) ⟨_, norm_est_le_of_bound P t hB_obs⟩
  have havg_sm : StronglyMeasurable[P.ℱ t] avg := pivotAvg_stronglyMeasurable P t
  have havg_int : Integrable avg P.μ :=
    integrable_of_stronglyMeasurable_bounded (havg_sm.mono (P.ℱ.le t))
      ⟨Cavg, fun ω ↦ hCavg _ (P.primalSeq_mem_jointSpectraplex ω t) (P.δ t) (P.δ_pos t).le
        (P.δ_le_safetyRadius t)⟩
  have hnoise_sm : StronglyMeasurable (estNoise P t) :=
    (estNoise_stronglyMeasurable_succ P t).mono (P.ℱ.le (t + 1))
  have hnoise_int : Integrable (estNoise P t) P.μ :=
    integrable_of_stronglyMeasurable_bounded hnoise_sm ⟨Cn, hCn⟩
  have hcond_zero : P.μ[estNoise P t | P.ℱ t] =ᵐ[P.μ] 0 := by
    have hsub := condExp_sub (m := P.ℱ t) hest_int havg_int
    have havg_ce := condExp_of_stronglyMeasurable (P.ℱ.le t) havg_sm havg_int
    filter_upwards [hsub, P.condExp_est_ae_eq t] with ω hs hce
    change P.μ[P.est t - avg | P.ℱ t] ω = 0
    rw [hs, Pi.sub_apply, hce, havg_ce]
    dsimp only [avg, pivotAvg]
    rw [sub_self]
  have hterm (i : Fin 2) (a b : d i) (φ : ℂ →ₗ[ℝ] ℝ) (hφ : ∀ z : ℂ, |φ z| ≤ ‖z‖)
      (hφc : Continuous φ) :
      Integrable (fun ω ↦ φ (estNoise P t ω i a b) * φ (g ω i b a)) P.μ ∧
        ∫ ω, φ (estNoise P t ω i a b) * φ (g ω i b a) ∂P.μ = 0 := by
    let L := entryCLM i a b φ hφ
    have hL_ce : P.μ[fun ω ↦ φ (estNoise P t ω i a b) | P.ℱ t] =ᵐ[P.μ] 0 := by
      filter_upwards [L.comp_condExp_comm (m := P.ℱ t) hnoise_int, hcond_zero] with ω h1 h2
      change P.μ[⇑L ∘ estNoise P t | P.ℱ t] ω = 0
      rw [show P.μ[⇑L ∘ estNoise P t | P.ℱ t] ω = L (P.μ[estNoise P t | P.ℱ t] ω) from h1.symm,
        show P.μ[estNoise P t | P.ℱ t] ω = 0 from h2, map_zero]
    have hf_sm : StronglyMeasurable (fun ω ↦ φ (estNoise P t ω i a b)) :=
      (hφc.comp ((continuous_apply_apply a b).comp
        (PiLp.continuous_apply 2 (fun j ↦ Matrix (d j) (d j) ℂ) i))).comp_stronglyMeasurable
        hnoise_sm
    have hgs_sm : StronglyMeasurable[P.ℱ t] (fun ω ↦ φ (g ω i b a)) :=
      (hφc.comp ((continuous_apply_apply b a).comp
        (PiLp.continuous_apply 2 (fun j ↦ Matrix (d j) (d j) ℂ) i))).comp_stronglyMeasurable
        hg_sm
    have hmul_int : Integrable (fun ω ↦ φ (estNoise P t ω i a b) * φ (g ω i b a)) P.μ := by
      refine integrable_of_stronglyMeasurable_bounded (hf_sm.mul (hgs_sm.mono (P.ℱ.le t)))
        ⟨max Cn 0 * max Cg 0, fun ω ↦ ?_⟩
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |φ (estNoise P t ω i a b)| ≤ max Cn 0 := (hφ _).trans
        ((Matrix.norm_apply_le_frobenius_norm _ _ _).trans
          ((PiLp.norm_apply_le _ _).trans ((hCn ω).trans (le_max_left _ _))))
      have h2 : |φ (g ω i b a)| ≤ max Cg 0 := (hφ _).trans
        ((Matrix.norm_apply_le_frobenius_norm _ _ _).trans
          ((PiLp.norm_apply_le _ _).trans ((hCg ω).trans (le_max_left _ _))))
      exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)
    refine ⟨hmul_int, ?_⟩
    have hprod_ce := condExp_mul_of_stronglyMeasurable_right hgs_sm hmul_int
      (L.integrable_comp hnoise_int)
    have hce0 : P.μ[fun ω ↦ φ (estNoise P t ω i a b) * φ (g ω i b a) | P.ℱ t] =ᵐ[P.μ] 0 := by
      filter_upwards [hprod_ce, hL_ce] with ω h1 h2
      change P.μ[(fun ω ↦ φ (estNoise P t ω i a b)) * (fun ω ↦ φ (g ω i b a)) | P.ℱ t] ω = 0
      rw [h1, Pi.mul_apply, h2, Pi.zero_apply, zero_mul]
    calc ∫ ω, φ (estNoise P t ω i a b) * φ (g ω i b a) ∂P.μ
        = ∫ ω, P.μ[fun ω ↦ φ (estNoise P t ω i a b) * φ (g ω i b a) | P.ℱ t] ω ∂P.μ :=
          (integral_condExp (P.ℱ.le t)).symm
      _ = ∫ _ω, (0 : ℝ) ∂P.μ := integral_congr_ae hce0
      _ = 0 := by simp
  let reLm : ℂ →ₗ[ℝ] ℝ :=
    { toFun := Complex.re, map_add' := Complex.add_re, map_smul' := fun c z ↦ by simp }
  let imLm : ℂ →ₗ[ℝ] ℝ :=
    { toFun := Complex.im, map_add' := Complex.add_im, map_smul' := fun c z ↦ by simp }
  have hre := fun i a b ↦ hterm i a b reLm Complex.abs_re_le_norm Complex.continuous_re
  have him := fun i a b ↦ hterm i a b imLm Complex.abs_im_le_norm Complex.continuous_im
  dsimp only [reLm, imLm, LinearMap.coe_mk, AddHom.coe_mk] at hre him
  have hdiff (i : Fin 2) (a b : d i) :
      Integrable (fun ω ↦ (estNoise P t ω i a b).re * (g ω i b a).re -
        (estNoise P t ω i a b).im * (g ω i b a).im) P.μ ∧
      ∫ ω, ((estNoise P t ω i a b).re * (g ω i b a).re -
        (estNoise P t ω i a b).im * (g ω i b a).im) ∂P.μ = 0 :=
    ⟨(hre i a b).1.sub (him i a b).1,
      by rw [integral_sub (hre i a b).1 (him i a b).1, (hre i a b).2, (him i a b).2, sub_zero]⟩
  have ha_int (i : Fin 2) (a : d i) :
      Integrable (fun ω ↦ ∑ b : d i, ((estNoise P t ω i a b).re * (g ω i b a).re -
        (estNoise P t ω i a b).im * (g ω i b a).im)) P.μ :=
    MeasureTheory.integrable_finsetSum _ fun b _ ↦ (hdiff i a b).1
  have hi_int (i : Fin 2) :
      Integrable (fun ω ↦ ∑ a : d i, ∑ b : d i, ((estNoise P t ω i a b).re * (g ω i b a).re -
        (estNoise P t ω i a b).im * (g ω i b a).im)) P.μ :=
    MeasureTheory.integrable_finsetSum _ fun a _ ↦ ha_int i a
  have hexp : (fun ω ↦ jointReTraceCLM (estNoise P t ω) (g ω)) =
      fun ω ↦ ∑ i : Fin 2, ∑ a : d i, ∑ b : d i,
        ((estNoise P t ω i a b).re * (g ω i b a).re -
          (estNoise P t ω i a b).im * (g ω i b a).im) := by
    funext ω; rw [jointReTraceCLM_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, map_sum,
      RCLike.re_to_complex, Complex.mul_re]
  rw [hexp, MeasureTheory.integral_finsetSum _ fun i _ ↦ hi_int i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun a _ ↦ ha_int i a]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun b _ ↦ (hdiff i a b).1]
  exact Finset.sum_eq_zero fun b _ ↦ (hdiff i a b).2

/-- Cumulative `L²` bound on the partial sums of `estNoise P t` up to horizon `T`. -/
lemma integral_norm_sum_estNoise_sq_le {d : Fin 2 → Type*} [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] [∀ i, Nontrivial (d i)] {Outcomes : Type*} [Fintype Outcomes]
    {G : QuantumGame (Fin 2) d Outcomes} {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : OnePointProcess G Ω) {D B δ : ℝ}
    (hD : D = (onePointMaxTangentDim d : ℝ))
    (hB : ∀ i ω, |G.payoffObs i ω| ≤ B) (hδ : ∀ t, P.δ t = δ) (T : ℕ) :
    ∫ ω, ‖∑ t ∈ Finset.range T, estNoise P t ω‖ ^ 2 ∂P.μ ≤
      (T : ℝ) * (2 * D ^ 2 * B ^ 2 / δ ^ 2) := by
  let _ := P.isProbabilityMeasure; let U := estNoise P
  have hU_sm (t : ℕ) : StronglyMeasurable (U t) :=
    (estNoise_stronglyMeasurable_succ P t).mono (P.ℱ.le (t + 1))
  have hpair_int (s t : ℕ) : Integrable (fun ω ↦ jointReTraceCLM (U s ω) (U t ω)) P.μ :=
    integrable_jointReTraceCLM (hU_sm s) (hU_sm t) (estNoise_bounded P s) (estNoise_bounded P t)
  have hexpand (ω : Ω) : ‖∑ t ∈ Finset.range T, U t ω‖ ^ 2 =
      ∑ s ∈ Finset.range T, ∑ t ∈ Finset.range T, jointReTraceCLM (U s ω) (U t ω) := by
    have hSherm : ∀ i, ((∑ t ∈ Finset.range T, U t ω) i).IsHermitian := fun i ↦ by
      rw [show (∑ t ∈ Finset.range T, U t ω) i = ∑ t ∈ Finset.range T, U t ω i by
        simp [WithLp.ofLp_sum]]
      exact Finset.sum_induction (fun t ↦ U t ω i) _ (fun _ _ ha hb ↦ ha.add hb)
        Matrix.isHermitian_zero fun t _ ↦ estNoise_isHermitian P t ω i
    rw [← jointReTraceCLM_self_of_isHermitian hSherm]
    simp only [map_sum, sum_apply]; rw [Finset.sum_comm]
  have hoff (s t : ℕ) (hst : s ≠ t) : ∫ ω, jointReTraceCLM (U s ω) (U t ω) ∂P.μ = 0 := by
    rcases lt_or_gt_of_ne hst with hlt | hgt
    · have hsm : StronglyMeasurable[P.ℱ t] (U s) :=
        (estNoise_stronglyMeasurable_succ P s).mono (P.ℱ.mono (Nat.succ_le_of_lt hlt))
      simp_rw [jointReTraceCLM_comm (U s _) (U t _)]
      exact integral_jointReTrace_estNoise_eq_zero P t hsm (estNoise_bounded P s)
    · have hsm : StronglyMeasurable[P.ℱ s] (U t) :=
        (estNoise_stronglyMeasurable_succ P t).mono (P.ℱ.mono (Nat.succ_le_of_lt hgt))
      exact integral_jointReTrace_estNoise_eq_zero P s hsm (estNoise_bounded P t)
  have hdiag (t : ℕ) :
      ∫ ω, jointReTraceCLM (U t ω) (U t ω) ∂P.μ ≤ 2 * D ^ 2 * B ^ 2 / δ ^ 2 := by
    let avg := fun ω ↦ pivotAvg G (P.δ t) (P.primalSeq ω t)
    obtain ⟨Cavg, _, hCavg⟩ := exists_pivotAvg_bound G
    have havg_bdd : ∃ C, ∀ ω, ‖avg ω‖ ≤ C := ⟨Cavg, fun ω ↦
      hCavg _ (P.primalSeq_mem_jointSpectraplex ω t) (P.δ t) (P.δ_pos t).le
        (P.δ_le_safetyRadius t)⟩
    have havg_sm : StronglyMeasurable[P.ℱ t] avg := pivotAvg_stronglyMeasurable P t
    have hcross : ∫ ω, jointReTraceCLM (U t ω) (avg ω) ∂P.μ = 0 :=
      integral_jointReTrace_estNoise_eq_zero P t havg_sm havg_bdd
    have hpt (ω : Ω) : jointReTraceCLM (U t ω) (U t ω) ≤
        2 * D ^ 2 * B ^ 2 / δ ^ 2 - 2 * jointReTraceCLM (U t ω) (avg ω) := by
      have hsq : ‖P.est t ω‖ ^ 2 =
          ‖U t ω‖ ^ 2 + 2 * jointReTraceCLM (U t ω) (avg ω) + ‖avg ω‖ ^ 2 := by
        rw [show P.est t ω = U t ω + avg ω by simp [U, estNoise, avg]]
        exact norm_add_sq_eq_of_isHermitian (estNoise_isHermitian P t ω)
          fun i ↦ pivotAvg_isHermitian G (P.δ t) (P.primalSeq ω t) i
      have hest_le : ‖P.est t ω‖ ^ 2 ≤ 2 * D ^ 2 * B ^ 2 / δ ^ 2 := by
        rw [OnePointProcess.est_def, hδ t]
        exact (norm_onePointEst_sq_le G (δ := δ) (ω := P.outcome t ω)
          (fun i ↦ hD ▸ card_basisIndex_le_onePointMaxTangentDim d i)
          (fun i ↦ hB i (P.outcome t ω)) (P.dirIdx t ω)).trans_eq (by simp)
      rw [jointReTraceCLM_self_of_isHermitian (estNoise_isHermitian P t ω)]
      linarith [sq_nonneg ‖avg ω‖]
    have hcross_int : Integrable (fun ω ↦ jointReTraceCLM (U t ω) (avg ω)) P.μ :=
      integrable_jointReTraceCLM (hU_sm t) (havg_sm.mono (P.ℱ.le t)) (estNoise_bounded P t)
        havg_bdd
    calc ∫ ω, jointReTraceCLM (U t ω) (U t ω) ∂P.μ
        ≤ ∫ ω, (2 * D ^ 2 * B ^ 2 / δ ^ 2 - 2 * jointReTraceCLM (U t ω) (avg ω)) ∂P.μ :=
          integral_mono (hpair_int t t) ((integrable_const _).sub (hcross_int.const_mul 2)) hpt
      _ = 2 * D ^ 2 * B ^ 2 / δ ^ 2 := by
          rw [integral_sub (integrable_const _) (hcross_int.const_mul 2), integral_const_mul,
            integral_const, probReal_univ, smul_eq_mul, one_mul, hcross, mul_zero, sub_zero]
  rw [show (fun ω ↦ ‖∑ t ∈ Finset.range T, estNoise P t ω‖ ^ 2) =
      fun ω ↦ ∑ s ∈ Finset.range T, ∑ t ∈ Finset.range T, jointReTraceCLM (U s ω) (U t ω) from
    funext hexpand,
    MeasureTheory.integral_finsetSum _ fun s _ ↦
      MeasureTheory.integrable_finsetSum _ fun t _ ↦ hpair_int s t]
  have hinner (s : ℕ) (hs : s ∈ Finset.range T) :
      ∫ ω, ∑ t ∈ Finset.range T, jointReTraceCLM (U s ω) (U t ω) ∂P.μ ≤
        2 * D ^ 2 * B ^ 2 / δ ^ 2 := by
    rw [MeasureTheory.integral_finsetSum _ fun t _ ↦ hpair_int s t,
      Finset.sum_eq_single s (fun t _ hts ↦ hoff s t hts.symm) (fun h ↦ absurd hs h)]
    exact hdiag s
  exact (Finset.sum_le_sum hinner).trans_eq <| by
    simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Pointwise anchored duality-gap bound up to the cumulative martingale noise term. -/
lemma onePoint_anchoredGap_pointwise_le {d : Fin 2 → Type*} [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] [∀ i, Nontrivial (d i)] {Outcomes : Type*} [Fintype Outcomes]
    {G : QuantumGame (Fin 2) d Outcomes} (hZS : G.IsZeroSum)
    {Ω : Type*} [MeasurableSpace Ω] (P : OnePointProcess G Ω)
    {B L γ δ : ℝ} (_hB_nn : 0 ≤ B) (hL_nn : 0 ≤ L) (hγ_pos : 0 < γ)
    (hB : ∀ i ω, |G.payoffObs i ω| ≤ B)
    (hSmooth : ∀ i, ∀ Z ∈ jointSpectraplex d, ∀ Z' ∈ jointSpectraplex d,
      ‖G.payoffGrad i Z - G.payoffGrad i Z'‖ ≤ L * ‖Z - Z'‖)
    (hY₀ : ∀ ω, P.Y₀ ω = 0) (hγ : ∀ t, P.γ t = γ) (hδ : ∀ t, P.δ t = δ)
    {T : ℕ} (hT : 0 < T) {Q : JointMatrix d} (hQ : Q ∈ jointSpectraplex d) (ω : Ω) :
    G.anchoredGap Q (ergodicAvg (P.primalSeq ω) T) ≤
      Real.log ((Fintype.card (d 0) : ℝ) * Fintype.card (d 1)) / (γ * T) +
        2 * (onePointMaxTangentDim d : ℝ) ^ 2 * B ^ 2 * γ / δ ^ 2 +
        16 * (onePointMaxTangentDim d : ℝ) * L * δ +
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          jointReTraceCLM (estNoise P t ω) (P.primalSeq ω t - Q) := by
  let D : ℝ := (onePointMaxTangentDim d : ℝ)
  let H : ℝ := Real.log ((Fintype.card (d 0) : ℝ) * Fintype.card (d 1))
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hδ_pos : 0 < δ := by rw [← hδ 0]; exact P.δ_pos 0
  have hD_nn : 0 ≤ D := Nat.cast_nonneg _
  have hstep (t : ℕ) :
      ∑ i : Fin 2, RCLike.re
        (G.payoffGrad i (P.primalSeq ω t) * (Q i - P.primalSeq ω t i)).trace ≤
        (jointRealRelativeEntropy Q (P.primalSeq ω t) -
            jointRealRelativeEntropy Q (P.primalSeq ω (t + 1))) / γ +
          (γ / 2) * ‖P.est t ω‖ ^ 2 +
          jointReTraceCLM (pivotAvg G δ (P.primalSeq ω t) -
            jointProjTraceless (G.jointPayoffGrad (P.primalSeq ω t))) (P.primalSeq ω t - Q) +
          jointReTraceCLM (estNoise P t ω) (P.primalSeq ω t - Q) := by
    have hXt := P.primalSeq_mem_jointSpectraplex ω t
    have htmpl := jointRealRelativeEntropy_mmwPrimalSeq_succ_le (Y₀ := P.Y₀ ω) (γ := P.γ)
      (Vhat := fun s ↦ P.est s ω) hQ (P.Y₀_hermitian ω) (fun s i ↦ P.est_isHermitian s ω i) t
    simp_rw [← OnePointProcess.primalSeq_def] at htmpl
    have hsplit : P.est t ω =
        jointProjTraceless (G.jointPayoffGrad (P.primalSeq ω t)) +
          (pivotAvg G δ (P.primalSeq ω t) -
            jointProjTraceless (G.jointPayoffGrad (P.primalSeq ω t))) +
          estNoise P t ω := by simp only [estNoise, pivotAvg, hδ t]; abel
    have hmain : jointReTraceCLM (jointProjTraceless (G.jointPayoffGrad (P.primalSeq ω t)))
        (P.primalSeq ω t - Q) = -∑ i : Fin 2,
          RCLike.re (G.payoffGrad i (P.primalSeq ω t) * (Q i - P.primalSeq ω t i)).trace := by
      rw [jointReTraceCLM_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [jointProjTraceless_apply, QuantumGame.jointPayoffGrad_apply,
        show (P.primalSeq ω t - Q) i = P.primalSeq ω t i - Q i by rfl,
        show Q i - P.primalSeq ω t i = -(P.primalSeq ω t i - Q i) by abel,
        mul_neg, Matrix.trace_neg, map_neg, neg_neg]
      exact re_trace_projTraceless_mul_sub_of_isDensityMatrix
        (G.payoffGrad_isHermitian i fun j ↦
          (isDensityMatrix_of_mem_jointSpectraplex hXt j).isHermitian)
        (isDensityMatrix_of_mem_jointSpectraplex hXt i)
        (isDensityMatrix_of_mem_jointSpectraplex hQ i)
    have htr_eq : ∑ i : Fin 2, RCLike.re (P.est t ω i * (P.primalSeq ω t i - Q i)).trace =
        jointReTraceCLM (P.est t ω) (P.primalSeq ω t - Q) := rfl
    rw [htr_eq] at htmpl; nth_rw 1 [hsplit] at htmpl
    simp only [map_add, add_apply] at htmpl; rw [hmain, hγ t] at htmpl
    have hsq_eq : (γ / 2 * ‖P.est t ω‖ ^ 2) * γ = γ ^ 2 / 2 * ‖P.est t ω‖ ^ 2 := by ring
    have hmul : (∑ i : Fin 2, RCLike.re (G.payoffGrad i (P.primalSeq ω t) *
          (Q i - P.primalSeq ω t i)).trace) * γ ≤
        (jointRealRelativeEntropy Q (P.primalSeq ω t) -
          jointRealRelativeEntropy Q (P.primalSeq ω (t + 1))) +
        ((γ / 2) * ‖P.est t ω‖ ^ 2 +
          jointReTraceCLM (pivotAvg G δ (P.primalSeq ω t) -
            jointProjTraceless (G.jointPayoffGrad (P.primalSeq ω t))) (P.primalSeq ω t - Q) +
          jointReTraceCLM (estNoise P t ω) (P.primalSeq ω t - Q)) * γ := by linarith [hsq_eq]
    have hdiv := (le_div_iff₀ hγ_pos).mpr hmul
    rwa [add_div, mul_div_cancel_right₀ _ hγ_pos.ne', ← add_assoc, ← add_assoc] at hdiv
  have hD0 : jointRealRelativeEntropy Q (P.primalSeq ω 0) ≤ H := by
    have hlog := jointRealRelativeEntropy_jointMmwMap_zero_le hQ
    rw [Fin.sum_univ_two, ← Real.log_mul (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at hlog
    simpa [OnePointProcess.primalSeq_def, hY₀ ω, show mmwPrimalSeq 0 P.γ (fun s ↦ P.est s ω) 0 =
      jointMmwMap 0 by ext i a b; rw [mmwPrimalSeq_apply, mmwDualSeq_zero, jointMmwMap_apply], H]
      using hlog
  have hDT_nn : 0 ≤ jointRealRelativeEntropy Q (P.primalSeq ω T) :=
    jointRealRelativeEntropy_nonneg hQ (P.primalSeq_mem_jointSpectraplex ω T) fun i ↦ by
      rw [OnePointProcess.primalSeq_def, mmwPrimalSeq_apply, ← OnePointProcess.dualSeq_def]
      exact posDef_mmwMap (P.dualSeq_isHermitian ω T i)
  have hbias (t : ℕ) :
      jointReTraceCLM (pivotAvg G δ (P.primalSeq ω t) -
        jointProjTraceless (G.jointPayoffGrad (P.primalSeq ω t))) (P.primalSeq ω t - Q) ≤
        16 * D * L * δ := by
    have havg_eq := avg_onePointInnerAvg_eq_projTraceless_pivot G (P.primalSeq ω t) hδ_pos.ne'
    have hbias_le := norm_avg_onePointInnerAvg_sub_projTraceless_le G
      (P.primalSeq_mem_jointSpectraplex ω t) (card_basisIndex_le_onePointMaxTangentDim d) hL_nn
      hSmooth hδ_pos (fun i ↦ hδ t ▸ P.δ_le_safetyRadius t i)
    rw [havg_eq, show (Fintype.card (Fin 2) : ℝ) = 2 by norm_num] at hbias_le
    have h2pow : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (3 / 2 : ℝ) ≤ 2)).trans_eq
        (by norm_num)
    have hbnorm : ‖pivotAvg G δ (P.primalSeq ω t) -
        jointProjTraceless (G.jointPayoffGrad (P.primalSeq ω t))‖ ≤ 4 * D * L * δ :=
      hbias_le.trans (by nlinarith [mul_nonneg (mul_nonneg hD_nn hL_nn) hδ_pos.le])
    have hdiam : ‖P.primalSeq ω t - Q‖ ≤ 4 := by
      have hd := norm_sub_le_sqrt_two_mul_card_of_mem_jointSpectraplex
        (P.primalSeq_mem_jointSpectraplex ω t) hQ
      rw [show (Fintype.card (Fin 2) : ℝ) = 2 by norm_num,
        show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hd; linarith
    exact (le_abs_self _).trans <| (abs_jointReTrace_le _ _).trans <|
      (mul_le_mul hbnorm hdiam (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hest_le (t : ℕ) : (γ / 2) * ‖P.est t ω‖ ^ 2 ≤ 2 * D ^ 2 * B ^ 2 * γ / δ ^ 2 := by
    rw [OnePointProcess.est_def, hδ t]
    have hsq := norm_onePointEst_sq_le G (δ := δ) (ω := P.outcome t ω)
      (card_basisIndex_le_onePointMaxTangentDim d) (fun i ↦ hB i (P.outcome t ω)) (P.dirIdx t ω)
    rw [show (Fintype.card (Fin 2) : ℝ) = 2 by norm_num] at hsq
    have h1 : (γ / 2) * ‖onePointEst G δ (P.dirIdx t ω) (P.outcome t ω)‖ ^ 2 ≤
        D ^ 2 * B ^ 2 * γ / δ ^ 2 :=
      (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring)
    exact h1.trans <| div_le_div_of_nonneg_right
      (by linarith [show 0 ≤ D ^ 2 * B ^ 2 * γ by positivity]) (sq_nonneg δ)
  have hsum : ∑ t ∈ Finset.range T, ∑ i : Fin 2,
        RCLike.re (G.payoffGrad i (P.primalSeq ω t) * (Q i - P.primalSeq ω t i)).trace ≤
      H / γ + (T : ℝ) * (2 * D ^ 2 * B ^ 2 * γ / δ ^ 2) + (T : ℝ) * (16 * D * L * δ) +
        ∑ t ∈ Finset.range T, jointReTraceCLM (estNoise P t ω) (P.primalSeq ω t - Q) := by
    refine (Finset.sum_le_sum fun t _ ↦ hstep t).trans ?_; simp only [Finset.sum_add_distrib]
    have htel : ∑ t ∈ Finset.range T, (jointRealRelativeEntropy Q (P.primalSeq ω t) -
          jointRealRelativeEntropy Q (P.primalSeq ω (t + 1))) / γ ≤ H / γ := by
      rw [← Finset.sum_div, Finset.sum_range_sub'
        (fun t ↦ jointRealRelativeEntropy Q (P.primalSeq ω t)) T]
      exact div_le_div_of_nonneg_right (by linarith) hγ_pos.le
    have hsum_est : ∑ t ∈ Finset.range T, (γ / 2) * ‖P.est t ω‖ ^ 2 ≤
        (T : ℝ) * (2 * D ^ 2 * B ^ 2 * γ / δ ^ 2) :=
      (Finset.sum_le_sum fun t _ ↦ hest_le t).trans_eq (by simp [Finset.card_range, nsmul_eq_mul])
    have hsum_bias : ∑ t ∈ Finset.range T,
          jointReTraceCLM (pivotAvg G δ (P.primalSeq ω t) -
            jointProjTraceless (G.jointPayoffGrad (P.primalSeq ω t))) (P.primalSeq ω t - Q) ≤
        (T : ℝ) * (16 * D * L * δ) :=
      (Finset.sum_le_sum fun t _ ↦ hbias t).trans_eq (by simp [Finset.card_range, nsmul_eq_mul])
    linarith
  rw [hZS.anchoredGap_ergodicAvg_eq Q (P.primalSeq ω) T]
  refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hT_pos.le)).trans_eq ?_
  dsimp only [D, H]; field_simp [hT_pos.ne', hγ_pos.ne']

end MartingaleAndTemplate

end Papers.arxiv_2311_02423
