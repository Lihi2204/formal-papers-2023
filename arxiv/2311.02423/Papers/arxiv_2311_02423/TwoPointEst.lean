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

public import Papers.arxiv_2311_02423.SpectraplexBasis
public import Papers.arxiv_2311_02423.MirrorStep

/-!
# Two-Point Payoff-Based Estimator `(2PE)`

Formalizes the deterministic `(2PE)` estimator (`Body/BMMW.tex:14-140`,
`Appendix/App-BMMW.tex:52-135`) for `arXiv:2311.02423v1` under standard Lean axioms: tangent
dimensions, two-point query profiles inside `jointSpectraplex`, deterministic second-moment bound,
exact expectation identity, bias bound, and the `App-BMMW.tex:127` constant-shift witness.
-/

public section
noncomputable section
open scoped BigOperators Matrix MatrixOrder ComplexOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2311_02423

section Helpers

private lemma isHermitian_smul_real {m : Type*} {M : Matrix m m ℂ} (hM : M.IsHermitian) (c : ℝ) :
    (c • M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hM.eq]

private lemma norm_conjTranspose_eq {m : Type*} [Fintype m] (A : Matrix m m ℂ) : ‖Aᴴ‖ = ‖A‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg A),
    Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq]
  congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp [Matrix.conjTranspose_apply, Complex.normSq_conj]

private lemma abs_re_trace_mul_le_norm {m : Type*} [Fintype m] (A B : Matrix m m ℂ) :
    |RCLike.re (A * B).trace| ≤ ‖A‖ * ‖B‖ := by
  rw [show (A * B).trace = inner ℂ Aᴴ B by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_conjTranspose]]
  exact (Complex.abs_re_le_norm _).trans
    ((norm_inner_le_norm Aᴴ B).trans_eq (by rw [norm_conjTranspose_eq]))

private lemma pivotMatrix_add_smul_mem_spectraplex_of_tangent {m : Type*} [Fintype m]
    [DecidableEq m] (hm : 2 ≤ Fintype.card m) {ρ Z : Matrix m m ℂ} (hρ : ρ ∈ spectraplex m)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδr : δ ≤ safetyRadius m) (hZ : Z ∈ tangentSpace m) (hZn : ‖Z‖ ≤ 1) :
    pivotMatrix m ρ δ + δ • Z ∈ spectraplex m := by
  have hne : Nonempty m := Fintype.card_pos_iff.mp (by omega)
  have hZH : Z.IsHermitian := (mem_tangentSpace_iff.mp hZ).1
  have hZtr : Z.trace = 0 := (mem_tangentSpace_iff.mp hZ).2
  have hd : (2 : ℝ) ≤ Fintype.card m := by exact_mod_cast hm
  have hd_pos : (0 : ℝ) < Fintype.card m := by linarith
  have hdm : (0 : ℝ) < Fintype.card m - 1 := by linarith
  have href : refMatrix m + safetyRadius m • Z ∈ spectraplex m := by
    rw [mem_spectraplex_iff, Matrix.isDensityMatrix_iff]; refine ⟨?_, ?_⟩
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨(mem_spectraplex_iff.mp (refMatrix_mem_spectraplex m)).isHermitian.add
        (isHermitian_smul_real hZH _), fun x ↦ ?_⟩
      by_cases hx : x = 0
      · simp [hx]
      · let ψ : EuclideanSpace ℂ m := (‖WithLp.toLp 2 x‖⁻¹ : ℝ) • WithLp.toLp 2 x
        have hxn : 0 < ‖WithLp.toLp 2 x‖ := norm_pos_iff.mpr fun h ↦
          hx (funext fun i ↦ congrFun (congrArg WithLp.ofLp h) i)
        have hψ1 : ‖ψ‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le), inv_mul_cancel₀ hxn.ne']
        let P : Matrix m m ℂ := pureStateDensity ψ
        have hP : P ∈ spectraplex m :=
          mem_spectraplex_iff.mpr (isDensityMatrix_pureStateDensity_iff.mpr hψ1)
        have hψx : x = (‖WithLp.toLp 2 x‖ : ℂ) • ψ.ofLp := by
          ext i; simp only [ψ, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
          rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hxn.ne', Complex.ofReal_one,
            one_mul]
        have htr_re : ((RCLike.re (Z * P).trace : ℝ) : ℂ) = (Z * P).trace := by
          rw [RCLike.re_to_complex]; refine Complex.conj_eq_iff_re.mp ?_
          rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
            (isHermitian_pureStateDensity ψ).eq, hZH.eq, Matrix.trace_mul_comm]
        have htr_diff : (Z * (P - refMatrix m)).trace = (Z * P).trace := by
          rw [mul_sub, Matrix.trace_sub, refMatrix_def, Matrix.mul_smul, Matrix.mul_one,
            Matrix.trace_smul, hZtr, smul_zero, sub_zero]
        have htr_all : ((refMatrix m + safetyRadius m • Z) * P).trace =
            (((Fintype.card m : ℝ)⁻¹ +
              safetyRadius m * RCLike.re (Z * (P - refMatrix m)).trace : ℝ) : ℂ) := by
          conv_lhs =>
            rw [add_mul, Matrix.trace_add, refMatrix_def, Matrix.smul_mul, one_mul,
              Matrix.trace_smul, (mem_spectraplex_iff.mp hP).trace, Matrix.smul_mul,
              Matrix.trace_smul, ← htr_re, ← htr_diff, Complex.real_smul, Complex.real_smul]
          push_cast; ring
        have hquad : star x ⬝ᵥ (refMatrix m + safetyRadius m • Z).mulVec x =
            ((‖WithLp.toLp 2 x‖ ^ 2 * ((Fintype.card m : ℝ)⁻¹ +
              safetyRadius m * RCLike.re (Z * (P - refMatrix m)).trace) : ℝ) : ℂ) := by
          conv_lhs =>
            rw [hψx, Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct,
              ← trace_mul_pureStateDensity _ ψ, htr_all]
          simp only [Complex.star_def, Complex.conj_ofReal, smul_eq_mul]; push_cast; ring
        have hbound : safetyRadius m * |RCLike.re (Z * (P - refMatrix m)).trace| ≤
            (Fintype.card m : ℝ)⁻¹ := by
          have ha : |RCLike.re (Z * (P - refMatrix m)).trace| ≤ ‖refMatrix m - P‖ := by
            rw [norm_sub_rev]
            exact (abs_re_trace_mul_le_norm Z (P - refMatrix m)).trans
              (by nlinarith [norm_nonneg (P - refMatrix m)])
          have h1 : |RCLike.re (Z * (P - refMatrix m)).trace| ≤
              Real.sqrt (1 - (Fintype.card m : ℝ)⁻¹) := ha.trans <| by
            rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt (norm_refMatrix_sub_le hP)
          rw [safetyRadius_eq_inv_sqrt hm]
          refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
          rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
            show ((Fintype.card m : ℝ) * ((Fintype.card m : ℝ) - 1))⁻¹ *
                (1 - (Fintype.card m : ℝ)⁻¹) = ((Fintype.card m : ℝ)⁻¹) ^ 2 by
              field_simp [hd_pos.ne', hdm.ne'],
            Real.sqrt_sq (inv_nonneg.mpr hd_pos.le)]
        rw [hquad, show (0 : ℂ) = ((0 : ℝ) : ℂ) from rfl, Complex.le_def]
        refine ⟨mul_nonneg (sq_nonneg _) ?_, rfl⟩
        linarith [mul_le_mul_of_nonneg_left (neg_le_abs (RCLike.re (Z * (P - refMatrix m)).trace))
          (pos_safetyRadius hm).le]
    · rw [Matrix.trace_add, Matrix.trace_smul,
        (mem_spectraplex_iff.mp (refMatrix_mem_spectraplex m)).trace, hZtr, smul_zero, add_zero]
  have hrpos : 0 < safetyRadius m := pos_safetyRadius hm; let t : ℝ := δ / safetyRadius m
  rw [show pivotMatrix m ρ δ + δ • Z = (1 - t) • ρ + t • (refMatrix m + safetyRadius m • Z) from by
    rw [pivotMatrix_def, smul_add, smul_smul, div_mul_cancel₀ δ hrpos.ne', sub_smul, one_smul,
      smul_sub]; abel]
  exact convex_spectraplex m hρ href (sub_nonneg.mpr ((div_le_one hrpos).mpr hδr))
    (div_nonneg hδ0 hrpos.le) (by ring)

end Helpers

section DeterministicEstimator

/-- Ambient tangent-space dimension `d_i^2 - 1` of player `i`'s spectraplex. -/
def ambientTangentDim (m : Type*) [Fintype m] : ℕ := Fintype.card m ^ 2 - 1
theorem ambientTangentDim_def (m : Type*) [Fintype m] :
    ambientTangentDim m = Fintype.card m ^ 2 - 1 := by rfl
theorem ambientTangentDim_eq_card_basisIndex (m : Type*) [Fintype m] :
    ambientTangentDim m = Fintype.card (BasisIndex m) := (card_basisIndex m).symm
/-- Maximal tangent-space dimension `D = max_i (d_i^2 - 1)` across all players. -/
def maxTangentDim {ι : Type*} [Fintype ι] (d : ι → Type*) [∀ i, Fintype (d i)] : ℕ :=
  Finset.univ.sup fun i ↦ ambientTangentDim (d i)
theorem maxTangentDim_def {ι : Type*} [Fintype ι] (d : ι → Type*) [∀ i, Fintype (d i)] :
    maxTangentDim d = Finset.univ.sup fun i ↦ ambientTangentDim (d i) := by rfl
theorem ambientTangentDim_le_maxTangentDim {ι : Type*} [Fintype ι] (d : ι → Type*)
    [∀ i, Fintype (d i)] (i : ι) : ambientTangentDim (d i) ≤ maxTangentDim d :=
  Finset.le_sup (f := fun j ↦ ambientTangentDim (d j)) (Finset.mem_univ i)
theorem pos_ambientTangentDim (m : Type*) [Fintype m] [Nontrivial m] : 0 < ambientTangentDim m := by
  have hm : 2 ≤ Fintype.card m := Fintype.one_lt_card
  rw [ambientTangentDim_def]; exact Nat.sub_pos_of_lt (by nlinarith)
theorem pos_maxTangentDim {ι : Type*} [Fintype ι] [Nonempty ι] (d : ι → Type*)
    [∀ i, Fintype (d i)] [∀ i, Nontrivial (d i)] : 0 < maxTangentDim d :=
  let ⟨i₀⟩ := ‹Nonempty ι›
  lt_of_lt_of_le (pos_ambientTangentDim (d i₀)) (ambientTangentDim_le_maxTangentDim d i₀)

/-- Joint sampling outcome `(e, s)` for one round of `(2PE)`. -/
abbrev TwoPointSample.{u, v} {ι : Type u} (d : ι → Type v) [∀ i, Fintype (d i)] : Type u :=
  (∀ i, BasisIndex (d i)) × (ι → Bool)
theorem nonempty_twoPointSample {ι : Type*} (d : ι → Type*) [∀ i, Fintype (d i)]
    [∀ i, Nontrivial (d i)] : Nonempty (TwoPointSample d) :=
  ⟨⟨fun i ↦ (Fintype.card_pos_iff.mp
    (by rw [← ambientTangentDim_eq_card_basisIndex]; exact pos_ambientTangentDim (d i))).some,
    fun _ ↦ true⟩⟩

/-- Joint signed sampling direction `Z(e, s)_i = (±1) • E_{e_i}`. -/
def twoPointDir {ι : Type*} {d : ι → Type*} [∀ i, Fintype (d i)]
    (e : ∀ i, BasisIndex (d i)) (s : ι → Bool) : JointMatrix d :=
  WithLp.toLp 2 fun i ↦ (if s i then (1 : ℝ) else (-1 : ℝ)) • samplingBasisVec (d i) (e i)
@[simp] theorem twoPointDir_apply {ι : Type*} {d : ι → Type*} [∀ i, Fintype (d i)]
    (e : ∀ i, BasisIndex (d i)) (s : ι → Bool) (i : ι) :
    twoPointDir e s i = (if s i then (1 : ℝ) else (-1 : ℝ)) • samplingBasisVec (d i) (e i) := by rfl
theorem norm_twoPointDir {ι : Type*} [Fintype ι] {d : ι → Type*} [∀ i, Fintype (d i)]
    (e : ∀ i, BasisIndex (d i)) (s : ι → Bool) :
    ‖twoPointDir e s‖ = Real.sqrt (Fintype.card ι) := by
  classical
  rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]; congr 1
  exact (Finset.sum_congr rfl fun i _ ↦ (by
    rw [twoPointDir_apply, norm_smul, norm_samplingBasisVec, mul_one]
    split_ifs <;> norm_num : ‖twoPointDir e s i‖ ^ 2 = 1)).trans (by simp)

/-- Positive two-point query profile `X̂⁺ = X_δ + δ Z(e, s)`. -/
def twoPointQueryPlus {ι : Type*} (d : ι → Type*) [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (X : JointMatrix d) (δ : ℝ) (e : ∀ i, BasisIndex (d i)) (s : ι → Bool) : JointMatrix d :=
  jointPivot d X δ + δ • twoPointDir e s
theorem twoPointQueryPlus_def {ι : Type*} (d : ι → Type*) [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] (X : JointMatrix d) (δ : ℝ) (e : ∀ i, BasisIndex (d i))
    (s : ι → Bool) : twoPointQueryPlus d X δ e s = jointPivot d X δ + δ • twoPointDir e s := by rfl
@[simp] theorem twoPointQueryPlus_apply {ι : Type*} (d : ι → Type*) [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] (X : JointMatrix d) (δ : ℝ) (e : ∀ i, BasisIndex (d i))
    (s : ι → Bool) (i : ι) :
    twoPointQueryPlus d X δ e s i = pivotMatrix (d i) (X i) δ + δ • twoPointDir e s i := by
  rw [twoPointQueryPlus_def, PiLp.add_apply, jointPivot_apply, PiLp.smul_apply]
/-- Negative two-point query profile `X̂⁻ = X_δ - δ Z(e, s)`. -/
def twoPointQueryMinus {ι : Type*} (d : ι → Type*) [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (X : JointMatrix d) (δ : ℝ) (e : ∀ i, BasisIndex (d i)) (s : ι → Bool) : JointMatrix d :=
  jointPivot d X δ - δ • twoPointDir e s
theorem twoPointQueryMinus_def {ι : Type*} (d : ι → Type*) [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] (X : JointMatrix d) (δ : ℝ) (e : ∀ i, BasisIndex (d i))
    (s : ι → Bool) :
    twoPointQueryMinus d X δ e s = jointPivot d X δ - δ • twoPointDir e s := by rfl
@[simp] theorem twoPointQueryMinus_apply {ι : Type*} (d : ι → Type*) [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] (X : JointMatrix d) (δ : ℝ) (e : ∀ i, BasisIndex (d i))
    (s : ι → Bool) (i : ι) :
    twoPointQueryMinus d X δ e s i = pivotMatrix (d i) (X i) δ - δ • twoPointDir e s i := by
  rw [twoPointQueryMinus_def, PiLp.sub_apply, jointPivot_apply, PiLp.smul_apply]

theorem twoPointQueryPlus_mem_jointSpectraplex {ι : Type*} {d : ι → Type*} [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] {X : JointMatrix d} (hX : X ∈ jointSpectraplex d) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδr : ∀ i, δ ≤ safetyRadius (d i)) (e : ∀ i, BasisIndex (d i))
    (s : ι → Bool) : twoPointQueryPlus d X δ e s ∈ jointSpectraplex d :=
  mem_jointSpectraplex_of_forall fun i ↦ mem_spectraplex_iff.mp <| by
    rw [twoPointQueryPlus_apply]
    refine pivotMatrix_add_smul_mem_spectraplex_of_tangent (two_le_card_of_basisIndex (e i))
      (mem_spectraplex_iff.mpr (isDensityMatrix_of_mem_jointSpectraplex hX i)) hδ0 (hδr i)
      (by rw [twoPointDir_apply, ← mem_tangentSubspace_iff]
          exact (tangentSubspace (d i)).smul_mem _
            (samplingBasisVec_mem_tangentSubspace (d i) (e i)))
      (by rw [twoPointDir_apply, norm_smul, norm_samplingBasisVec, mul_one]; split_ifs <;> norm_num)
theorem twoPointQueryMinus_mem_jointSpectraplex {ι : Type*} {d : ι → Type*} [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] {X : JointMatrix d} (hX : X ∈ jointSpectraplex d) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδr : ∀ i, δ ≤ safetyRadius (d i)) (e : ∀ i, BasisIndex (d i))
    (s : ι → Bool) : twoPointQueryMinus d X δ e s ∈ jointSpectraplex d := by
  rw [show twoPointQueryMinus d X δ e s = twoPointQueryPlus d X δ e (fun i ↦ !(s i)) by
    ext i a b; simp only [twoPointQueryMinus_apply, twoPointQueryPlus_apply, twoPointDir_apply,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    cases s i <;> simp [sub_eq_add_neg]]
  exact twoPointQueryPlus_mem_jointSpectraplex hX hδ0 hδr e _

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → Type*}
variable [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] {Outcomes : Type*} [Fintype Outcomes]

/-- Two-point payoff-based gradient estimator `(2PE)` (`Body/BMMW.tex:41-47`). -/
def twoPointEst (G : QuantumGame ι d Outcomes) (δ : ℝ) (X : JointMatrix d)
    (e : ∀ i, BasisIndex (d i)) (s : ι → Bool) : JointMatrix d :=
  WithLp.toLp 2 fun i ↦ (((ambientTangentDim (d i) : ℝ) / (2 * δ)) *
    (G.expectedPayoff i (twoPointQueryPlus d X δ e s) -
      G.expectedPayoff i (twoPointQueryMinus d X δ e s))) • twoPointDir e s i
@[simp] theorem twoPointEst_apply (G : QuantumGame ι d Outcomes) (δ : ℝ) (X : JointMatrix d)
    (e : ∀ i, BasisIndex (d i)) (s : ι → Bool) (i : ι) :
    twoPointEst G δ X e s i = (((ambientTangentDim (d i) : ℝ) / (2 * δ)) *
      (G.expectedPayoff i (twoPointQueryPlus d X δ e s) -
        G.expectedPayoff i (twoPointQueryMinus d X δ e s))) • twoPointDir e s i := by rfl
theorem twoPointEst_mem_tangentSpace (G : QuantumGame ι d Outcomes) (δ : ℝ) (X : JointMatrix d)
    (e : ∀ i, BasisIndex (d i)) (s : ι → Bool) (i : ι) :
    twoPointEst G δ X e s i ∈ tangentSpace (d i) :=
  mem_tangentSubspace_iff.mp <| (tangentSubspace (d i)).smul_mem _ <|
    (tangentSubspace (d i)).smul_mem _ (samplingBasisVec_mem_tangentSubspace (d i) (e i))
theorem twoPointEst_isHermitian (G : QuantumGame ι d Outcomes) (δ : ℝ) (X : JointMatrix d)
    (e : ∀ i, BasisIndex (d i)) (s : ι → Bool) (i : ι) : (twoPointEst G δ X e s i).IsHermitian :=
  (mem_tangentSpace_iff.mp (twoPointEst_mem_tangentSpace G δ X e s i)).1

/-- Deterministic second-moment bound for `(2PE)`. -/
theorem norm_twoPointEst_sq_le (G : QuantumGame ι d Outcomes) {G_lip δ : ℝ} (hG_nn : 0 ≤ G_lip)
    (hLip : ∀ i, ∀ X ∈ jointSpectraplex d, ∀ X' ∈ jointSpectraplex d,
      |G.expectedPayoff i X - G.expectedPayoff i X'| ≤ G_lip * ‖X - X'‖)
    (hδ0 : 0 < δ) (hδr : ∀ i, δ ≤ safetyRadius (d i)) {X : JointMatrix d}
    (hX : X ∈ jointSpectraplex d) (e : ∀ i, BasisIndex (d i)) (s : ι → Bool) :
    ‖twoPointEst G δ X e s‖ ^ 2 ≤
      (Fintype.card ι : ℝ) ^ 2 * (maxTangentDim d : ℝ) ^ 2 * G_lip ^ 2 := by
  have hdn : ‖twoPointQueryPlus d X δ e s - twoPointQueryMinus d X δ e s‖ =
      (2 * δ) * Real.sqrt (Fintype.card ι) := by
    rw [show twoPointQueryPlus d X δ e s - twoPointQueryMinus d X δ e s = (2 * δ) • twoPointDir e s
      by rw [twoPointQueryPlus_def, twoPointQueryMinus_def, add_sub_sub_cancel, ← two_smul ℝ,
        smul_smul], norm_smul, Real.norm_of_nonneg (by positivity), norm_twoPointDir]
  rw [PiLp.norm_sq_eq_of_L2]
  have hsum : ∑ i : ι, ‖twoPointEst G δ X e s i‖ ^ 2 ≤
      ∑ _i : ι, ((maxTangentDim d : ℝ) * G_lip * Real.sqrt (Fintype.card ι)) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (by
      have hpay := hdn ▸ hLip i _ (twoPointQueryPlus_mem_jointSpectraplex hX hδ0.le hδr e s) _
        (twoPointQueryMinus_mem_jointSpectraplex hX hδ0.le hδr e s)
      have hdir : ‖twoPointDir e s i‖ = 1 := by
        rw [twoPointDir_apply, norm_smul, norm_samplingBasisVec, mul_one]; split_ifs <;> norm_num
      have hDi : (ambientTangentDim (d i) : ℝ) ≤ maxTangentDim d := by
        exact_mod_cast ambientTangentDim_le_maxTangentDim d i
      rw [twoPointEst_apply, norm_smul, hdir, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (ambientTangentDim (d i) : ℝ) / (2 * δ))]
      calc _ ≤ (ambientTangentDim (d i) : ℝ) / (2 * δ) *
              (G_lip * (2 * δ * Real.sqrt (Fintype.card ι))) := by gcongr
        _ = (ambientTangentDim (d i) : ℝ) * G_lip * Real.sqrt (Fintype.card ι) := by
            field_simp [hδ0.ne']
        _ ≤ _ := by gcongr) 2
  exact hsum.trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]; ring)

/-- Exact uniform average of `twoPointEst G δ X` over `(e, s) : TwoPointSample d`. -/
def avgTwoPointEst (G : QuantumGame ι d Outcomes) (δ : ℝ) (X : JointMatrix d) : JointMatrix d :=
  (Fintype.card (TwoPointSample d) : ℝ)⁻¹ • ∑ q : TwoPointSample d, twoPointEst G δ X q.1 q.2
theorem avgTwoPointEst_def (G : QuantumGame ι d Outcomes) (δ : ℝ) (X : JointMatrix d) :
    avgTwoPointEst G δ X = (Fintype.card (TwoPointSample d) : ℝ)⁻¹ •
      ∑ q : TwoPointSample d, twoPointEst G δ X q.1 q.2 := by rfl

private lemma sum_sign_prod_eq (S : Finset ι) (i : ι) :
    (∑ s : ι → Bool, (if s i then (1 : ℝ) else -1) * ∏ j ∈ S, (if s j then (1 : ℝ) else -1)) =
      if S = {i} then (Fintype.card (ι → Bool) : ℝ) else 0 := by
  let σ : (ι → Bool) → ι → ℝ := fun s j ↦ if s j then (1 : ℝ) else -1
  by_cases hSi : S = {i}
  · subst hSi; simp only [Finset.prod_singleton]
    rw [Finset.sum_congr rfl fun s _ ↦ show σ s i * σ s i = 1 from by
      dsimp [σ]; cases s i <;> norm_num]
    simp
  · simp only [hSi, ↓reduceIte]
    obtain ⟨k, hk⟩ : ∃ k : ι, (k ∈ S ∧ k ≠ i) ∨ (k = i ∧ k ∉ S) := by
      by_cases hi : i ∈ S
      · by_contra hall; push Not at hall
        exact hSi (Finset.Subset.antisymm (fun x hx ↦ Finset.mem_singleton.mpr ((hall x).1 hx))
          (Finset.singleton_subset_iff.mpr hi))
      · exact ⟨i, Or.inr ⟨rfl, hi⟩⟩
    let flip : (ι → Bool) → (ι → Bool) := fun s ↦ Function.update s k !(s k)
    have hinv : Function.Involutive flip := fun s ↦ by ext j; by_cases h : j = k <;> simp [flip, h]
    have hneg (s : ι → Bool) : σ (flip s) i * (∏ j ∈ S, σ (flip s) j) =
        -(σ s i * (∏ j ∈ S, σ s j)) := by
      have hk1 : σ (flip s) k = -σ s k := by cases hs : s k <;> simp [σ, flip, hs]
      have hne {j : ι} (h : j ≠ k) : σ (flip s) j = σ s j := by simp [σ, flip, h]
      rcases hk with ⟨hkS, hki⟩ | ⟨rfl, hkS⟩
      · rw [hne hki.symm, ← Finset.mul_prod_erase S _ hkS, ← Finset.mul_prod_erase S _ hkS, hk1,
          Finset.prod_congr rfl fun j hj ↦ hne (Finset.ne_of_mem_erase hj)]; ring
      · rw [hk1, Finset.prod_congr rfl fun j hj ↦ hne fun h ↦ hkS (h ▸ hj)]; ring
    have hsum : ∑ s : ι → Bool, σ s i * (∏ j ∈ S, σ s j) =
        -(∑ s : ι → Bool, σ s i * (∏ j ∈ S, σ s j)) := by
      conv_lhs => rw [← hinv.bijective.sum_comp]
      simp_rw [hneg, Finset.sum_neg_distrib]
    linarith

/-- **Exact expectation identity for `(2PE)` (`App-BMMW.tex:80-115`)**. -/
theorem avg_twoPointEst_eq_projTraceless_pivot [∀ i, Nontrivial (d i)]
    (G : QuantumGame ι d Outcomes) {δ : ℝ} (hδ : δ ≠ 0) (X : JointMatrix d) :
    avgTwoPointEst G δ X = jointProjTraceless (G.jointPayoffGrad (jointPivot d X δ)) := by
  classical
  have hne_s := nonempty_twoPointSample d
  have hcard_s : (0 : ℝ) < Fintype.card (TwoPointSample d) := Nat.cast_pos.mpr Fintype.card_pos
  ext i a b
  rw [avgTwoPointEst_def, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
    jointProjTraceless_apply, QuantumGame.jointPayoffGrad_apply]
  let P := jointPivot d X δ
  have hsign_avg (e : ∀ j, BasisIndex (d j)) : ∑ s : ι → Bool, twoPointEst G δ X e s i =
      ((Fintype.card (ι → Bool) : ℝ) * (ambientTangentDim (d i) : ℝ)) •
        (RCLike.re (G.payoffGrad i P * samplingBasisVec (d i) (e i)).trace •
          samplingBasisVec (d i) (e i)) := by
    let E : JointMatrix d := WithLp.toLp 2 fun j ↦ samplingBasisVec (d j) (e j)
    let term (S : Finset ι) : ℝ :=
      RCLike.re (G.payoffOp i * tensorProfile (fun j ↦ if j ∈ S then E j else P j)).trace
    have hdiff (s : ι → Bool) : G.expectedPayoff i (twoPointQueryPlus d X δ e s) -
        G.expectedPayoff i (twoPointQueryMinus d X δ e s) =
        ∑ S ∈ Finset.univ.powerset, ((1 - (-1 : ℝ) ^ S.card) * δ ^ S.card *
          ∏ j ∈ S, (if s j then (1 : ℝ) else -1)) * term S := by
      have htp (c : ℝ) (S : Finset ι) :
          tensorProfile (fun j ↦ if j ∈ S then (c • twoPointDir e s) j else P j) =
            ((c ^ S.card * ∏ j ∈ S, (if s j then (1 : ℝ) else -1) : ℝ) •
              tensorProfile (fun j ↦ if j ∈ S then E j else P j)) := by
        ext u v; simp only [tensorProfile_apply, Matrix.smul_apply, Complex.real_smul,
          Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_prod]
        rw [← Finset.prod_sdiff (Finset.subset_univ S), ← Finset.prod_sdiff (Finset.subset_univ S)]
        have h1 : ∏ j ∈ S, (if j ∈ S then (c • twoPointDir e s) j else P j) (u j) (v j) =
            (c : ℂ) ^ S.card * (∏ j ∈ S, ((if s j then (1 : ℝ) else -1 : ℝ) : ℂ)) *
              ∏ j ∈ S, (if j ∈ S then E j else P j) (u j) (v j) := by
          rw [← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j hj ↦ by
            simp only [hj, ↓reduceIte, PiLp.smul_apply, twoPointDir_apply, Matrix.smul_apply,
              Complex.real_smul, E]; ring
        have h2 := Finset.prod_congr (s₁ := Finset.univ \ S) rfl fun j hj ↦
          show (if j ∈ S then (c • twoPointDir e s) j else P j) (u j) (v j) =
            (if j ∈ S then E j else P j) (u j) (v j) by simp [(Finset.mem_sdiff.mp hj).2]
        rw [h1, h2]; ring
      rw [twoPointQueryPlus_def, twoPointQueryMinus_def,
        show P - δ • twoPointDir e s = P + (-δ) • twoPointDir e s by rw [neg_smul, sub_eq_add_neg],
        G.expectedPayoff_add_eq_sum_powerset i P (δ • twoPointDir e s),
        G.expectedPayoff_add_eq_sum_powerset i P ((-δ) • twoPointDir e s), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [htp δ S, htp (-δ) S]
      simp only [Matrix.mul_smul, Matrix.trace_smul, RCLike.re_to_complex, Complex.smul_re,
        smul_eq_mul]
      rw [neg_eq_neg_one_mul δ, mul_pow]; dsimp only [term]; rw [RCLike.re_to_complex]; ring
    have hcoeff : ∑ s : ι → Bool, (if s i then (1 : ℝ) else -1) *
        (G.expectedPayoff i (twoPointQueryPlus d X δ e s) -
          G.expectedPayoff i (twoPointQueryMinus d X δ e s)) =
        (Fintype.card (ι → Bool) : ℝ) * (2 * δ) *
          RCLike.re (G.payoffGrad i P * samplingBasisVec (d i) (e i)).trace := by
      simp_rw [hdiff, Finset.mul_sum]; rw [Finset.sum_comm]
      have hS (S : Finset ι) : ∑ s : ι → Bool, (if s i then (1 : ℝ) else -1) *
          (((1 - (-1 : ℝ) ^ S.card) * δ ^ S.card *
            ∏ j ∈ S, (if s j then (1 : ℝ) else -1)) * term S) =
          if S = {i} then (Fintype.card (ι → Bool) : ℝ) * (2 * δ) * term {i} else 0 := by
        simp_rw [show ∀ s : ι → Bool, (if s i then (1 : ℝ) else -1) *
            (((1 - (-1 : ℝ) ^ S.card) * δ ^ S.card *
              ∏ j ∈ S, (if s j then (1 : ℝ) else -1)) * term S) =
            ((1 - (-1 : ℝ) ^ S.card) * δ ^ S.card * term S) *
              ((if s i then (1 : ℝ) else -1) * ∏ j ∈ S, (if s j then (1 : ℝ) else -1))
          from fun _ ↦ by ring, ← Finset.mul_sum, sum_sign_prod_eq]
        split_ifs with hSi
        · subst hSi; norm_num; ring
        · simp
      simp_rw [hS]; rw [Finset.sum_ite_eq']
      simp only [Finset.mem_powerset, Finset.subset_univ, ↓reduceIte]; congr 1
      have hup : (fun j ↦ if j ∈ ({i} : Finset ι) then E j else P j) =
          Function.update P.ofLp i (E i) := by
        funext j
        by_cases h : j = i
        · subst h; simp
        · simp [h]
      have hti :
          term {i} = G.expectedPayoff i (WithLp.toLp 2 (Function.update P.ofLp i (E i))) := by
        simp only [term, hup, QuantumGame.expectedPayoff_def, QuantumGame.bornProb_def,
          QuantumGame.payoffOp_def, Finset.sum_mul, Matrix.trace_sum, map_sum, Matrix.smul_mul,
          Matrix.trace_smul, RCLike.re_to_complex, Complex.smul_re, smul_eq_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hti, G.expectedPayoff_update_eq_re_trace_mul_payoffGrad i P (E i), Matrix.trace_mul_comm]
    have hlhs : ∑ s : ι → Bool, twoPointEst G δ X e s i =
        (((ambientTangentDim (d i) : ℝ) / (2 * δ)) * ∑ s : ι → Bool,
          (if s i then (1 : ℝ) else -1) * (G.expectedPayoff i (twoPointQueryPlus d X δ e s) -
            G.expectedPayoff i (twoPointQueryMinus d X δ e s))) • samplingBasisVec (d i) (e i) := by
      simp_rw [twoPointEst_apply, twoPointDir_apply, smul_smul]
      rw [← Finset.sum_smul, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlhs, hcoeff, smul_smul]; congr 1; field_simp [hδ]
  have hsum_all : (∑ q : TwoPointSample d, twoPointEst G δ X q.1 q.2 i) =
      (Fintype.card (TwoPointSample d) : ℝ) • projTraceless (G.payoffGrad i P) := by
    rw [Fintype.sum_prod_type]; simp_rw [hsign_avg, ← Finset.smul_sum]
    let φ : (∀ j, BasisIndex (d j)) ≃
        BasisIndex (d i) × (∀ j : {k // k ≠ i}, BasisIndex (d j.1)) :=
      { toFun := fun e ↦ (e i, fun j ↦ e j.1)
        invFun := fun p j ↦ if h : j = i then h ▸ p.1 else p.2 ⟨j, h⟩
        left_inv := fun e ↦ funext fun j ↦ by
          dsimp only; split_ifs with h
          · exact (by subst h; rfl)
          · rfl
        right_inv := fun p ↦ Prod.ext (by simp) (by ext ⟨j, hj⟩; simp [hj]) }
    have hsplit : ∑ e : (∀ j, BasisIndex (d j)),
        RCLike.re (G.payoffGrad i P * samplingBasisVec (d i) (e i)).trace •
          samplingBasisVec (d i) (e i) =
        ((∏ j ∈ Finset.univ.erase i, (Fintype.card (BasisIndex (d j)) : ℝ)) •
          ∑ ei : BasisIndex (d i),
            RCLike.re (G.payoffGrad i P * samplingBasisVec (d i) ei).trace •
              samplingBasisVec (d i) ei) := by
      rw [← Equiv.sum_comp φ.symm, Fintype.sum_prod_type]
      simp only [φ, Equiv.coe_fn_symm_mk, ↓reduceDIte, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℝ, ← Finset.smul_sum, Fintype.card_pi, Nat.cast_prod]
      congr 1
      exact (Finset.prod_subtype (Finset.univ.erase i) (p := (· ≠ i)) (fun _ ↦ by simp)
        (fun j ↦ (Fintype.card (BasisIndex (d j)) : ℝ))).symm
    rw [hsplit, sum_re_trace_smul_samplingBasisVec_eq_projTraceless, smul_smul]; congr 1
    rw [Fintype.card_prod, Nat.cast_mul, ambientTangentDim_eq_card_basisIndex,
      Fintype.card_pi (α := fun j ↦ BasisIndex (d j)), Nat.cast_prod,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ (Fintype.card (BasisIndex (d j)) : ℝ))
        (Finset.mem_univ i)]; ring
  rw [hsum_all, smul_smul, inv_mul_cancel₀ hcard_s.ne', one_smul]

/-- **Deterministic bias bound for `(2PE)` (`App-BMMW.tex:116-128`)**. -/
theorem norm_avg_twoPointEst_sub_projTraceless_le [∀ i, Nontrivial (d i)]
    (G : QuantumGame ι d Outcomes) {L δ : ℝ} (hL_nn : 0 ≤ L)
    (hSmooth : ∀ i, ∀ X ∈ jointSpectraplex d, ∀ X' ∈ jointSpectraplex d,
      ‖G.payoffGrad i X - G.payoffGrad i X'‖ ≤ L * ‖X - X'‖)
    (hδ0 : 0 < δ) (hδr : ∀ i, δ ≤ safetyRadius (d i)) {X : JointMatrix d}
    (hX : X ∈ jointSpectraplex d) :
    ‖avgTwoPointEst G δ X - jointProjTraceless (G.jointPayoffGrad X)‖ ≤
      (1 / 2 : ℝ) * (maxTangentDim d : ℝ) * L * (Fintype.card ι : ℝ) * δ := by
  have hpivot_mem : jointPivot d X δ ∈ jointSpectraplex d :=
    mem_jointSpectraplex_of_forall fun i ↦ by
      rw [jointPivot_apply]
      exact mem_spectraplex_iff.mp <|
        pivotMatrix_mem_spectraplex (Fintype.one_lt_card (α := d i))
          (mem_spectraplex_iff.mpr (isDensityMatrix_of_mem_jointSpectraplex hX i)) hδ0.le (hδr i)
  have hdist : ‖jointPivot d X δ - X‖ ≤ (1 / 2 : ℝ) * (maxTangentDim d : ℝ) *
      Real.sqrt (Fintype.card ι) * δ := by
    have hsum : ∑ i : ι, ‖(jointPivot d X δ - X) i‖ ^ 2 ≤
        ∑ _i : ι, ((1 / 2 : ℝ) * (maxTangentDim d : ℝ) * δ) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (by
        have hm : 2 ≤ Fintype.card (d i) := Fintype.one_lt_card
        have hinv := inv_safetyRadius_mul_norm_refMatrix_sub_le hm
          (mem_spectraplex_iff.mpr (isDensityMatrix_of_mem_jointSpectraplex hX i))
        have hk : (Fintype.card (d i) : ℝ) - 1 ≤ (1 / 2 : ℝ) * (ambientTangentDim (d i) : ℝ) := by
          rw [ambientTangentDim_def, Nat.cast_sub (by nlinarith : 1 ≤ Fintype.card (d i) ^ 2),
            Nat.cast_pow, Nat.cast_one]
          have : (2 : ℝ) ≤ Fintype.card (d i) := by exact_mod_cast hm
          nlinarith
        have hDi : (ambientTangentDim (d i) : ℝ) ≤ maxTangentDim d := by
          exact_mod_cast ambientTangentDim_le_maxTangentDim d i
        rw [PiLp.sub_apply, jointPivot_apply, pivotMatrix_def, div_eq_mul_inv, add_sub_cancel_left,
          norm_smul, Real.norm_of_nonneg (mul_nonneg hδ0.le (inv_nonneg.mpr
            (pos_safetyRadius hm).le)), mul_assoc]
        nlinarith [mul_le_mul_of_nonneg_left hinv hδ0.le]) 2
    rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    refine (Real.sqrt_le_sqrt (hsum.trans_eq ?_)).trans_eq (Real.sqrt_sq (by positivity))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring_nf
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  have hgrad : ‖G.jointPayoffGrad (jointPivot d X δ) - G.jointPayoffGrad X‖ ≤
      L * Real.sqrt (Fintype.card ι) * ‖jointPivot d X δ - X‖ := by
    have hsum : ∑ i : ι, ‖(G.jointPayoffGrad (jointPivot d X δ) - G.jointPayoffGrad X) i‖ ^ 2 ≤
        ∑ _i : ι, (L * ‖jointPivot d X δ - X‖) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ by
        rw [PiLp.sub_apply, QuantumGame.jointPayoffGrad_apply, QuantumGame.jointPayoffGrad_apply]
        exact pow_le_pow_left₀ (norm_nonneg _) (hSmooth i _ hpivot_mem _ hX) 2
    rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    refine (Real.sqrt_le_sqrt (hsum.trans_eq ?_)).trans_eq (Real.sqrt_sq (by positivity))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring_nf
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  rw [avg_twoPointEst_eq_projTraceless_pivot G hδ0.ne' X,
    show jointProjTraceless (G.jointPayoffGrad (jointPivot d X δ)) -
        jointProjTraceless (G.jointPayoffGrad X) =
      jointProjTraceless (G.jointPayoffGrad (jointPivot d X δ) - G.jointPayoffGrad X) by
      rw [sub_eq_add_neg, sub_eq_add_neg, jointProjTraceless_add,
        ← neg_one_smul ℝ (G.jointPayoffGrad X), jointProjTraceless_smul, neg_one_smul]]
  calc ‖jointProjTraceless (G.jointPayoffGrad (jointPivot d X δ) - G.jointPayoffGrad X)‖
      ≤ ‖G.jointPayoffGrad (jointPivot d X δ) - G.jointPayoffGrad X‖ := norm_jointProjTraceless_le _
    _ ≤ L * Real.sqrt (Fintype.card ι) *
          ((1 / 2 : ℝ) * (maxTangentDim d : ℝ) * Real.sqrt (Fintype.card ι) * δ) :=
        hgrad.trans (by gcongr)
    _ = _ := by
        have hsq := Real.mul_self_sqrt (Nat.cast_nonneg (Fintype.card ι))
        calc _ = (1 / 2 : ℝ) * (maxTangentDim d : ℝ) * L *
              (Real.sqrt (Fintype.card ι) * Real.sqrt (Fintype.card ι)) * δ := by ring
          _ = _ := by rw [hsq]

/-- **Erratum witness (`App-BMMW.tex:127`)**: a constant-payoff game has `L = 0` and
`avgTwoPointEst = 0`, yet `‖G.jointPayoffGrad X‖ > 0`; Proposition 3(i) requires
`jointProjTraceless`. -/
theorem exists_avgTwoPointEst_sub_raw_payoffGrad_gt :
    ∃ (G : QuantumGame (Fin 2) (fun _ ↦ Fin 2) Unit) (X : JointMatrix (fun _ : Fin 2 ↦ Fin 2))
      (δ : ℝ), X ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2) ∧ 0 < δ ∧
      (∀ _ : Fin 2, δ ≤ safetyRadius (Fin 2)) ∧
      (∀ i, ∀ Y ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2),
        ∀ Y' ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2),
          ‖G.payoffGrad i Y - G.payoffGrad i Y'‖ ≤ 0 * ‖Y - Y'‖) ∧
      0 < ‖avgTwoPointEst G δ X - G.jointPayoffGrad X‖ := by
  let G : QuantumGame (Fin 2) (fun _ ↦ Fin 2) Unit :=
    { povm := fun _ ↦ 1, povm_posSemidef := fun _ ↦ Matrix.PosSemidef.one
      povm_sum_eq_one := by simp, payoffObs := fun _ _ ↦ 1 }
  let X := jointRefMatrix (fun _ : Fin 2 ↦ Fin 2)
  have hX : X ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2) := jointRefMatrix_mem_jointSpectraplex _
  have hpay (i : Fin 2) (Y : JointMatrix (fun _ : Fin 2 ↦ Fin 2))
      (hY : Y ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2)) : G.expectedPayoff i Y = 1 := by
    rw [QuantumGame.expectedPayoff_def, Fintype.sum_unique]; dsimp [G]
    rw [QuantumGame.bornProb_def, mul_one, Matrix.one_mul, trace_tensorProfile,
      Finset.prod_eq_one fun j _ ↦ (isDensityMatrix_of_mem_jointSpectraplex hY j).trace]; simp
  let e2 : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
    ⟨fun f ↦ (f 0, f 1), fun p j ↦ if j = 0 then p.1 else p.2,
      fun f ↦ by ext j; fin_cases j <;> rfl, fun _ ↦ rfl⟩
  have hgrad (i : Fin 2) (Y : JointMatrix (fun _ : Fin 2 ↦ Fin 2))
      (hY : Y ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2)) : G.payoffGrad i Y = 1 := by
    ext s r; rw [QuantumGame.payoffGrad_apply]
    simp_rw [show ∀ a b : Fin 2 → Fin 2, G.payoffOp i a b = if a = b then 1 else 0 from
      fun a b ↦ by simp [QuantumGame.payoffOp_def, G, Matrix.one_apply], Matrix.one_apply]
    simp_rw [show ∀ a : Fin 2 → Fin 2, (∑ b : Fin 2 → Fin 2, if a i = s ∧ b i = r then
        (if a = b then (1 : ℂ) else 0) * ∏ j ∈ Finset.univ.erase i, Y j (b j) (a j) else 0) =
        if a i = s ∧ a i = r then ∏ j ∈ Finset.univ.erase i, Y j (a j) (a j) else 0 from fun a ↦ by
      rw [Finset.sum_eq_single a]; · simp
      · intro b _ hba; simp [Ne.symm hba]
      · simp]
    by_cases hsr : s = r
    · subst hsr; simp only [and_self, ↓reduceIte]
      have htr0 := (isDensityMatrix_of_mem_jointSpectraplex hY 0).trace
      have htr1 := (isDensityMatrix_of_mem_jointSpectraplex hY 1).trace
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at htr0 htr1
      fin_cases i <;> dsimp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]
      · rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, ← Equiv.sum_comp e2.symm,
          Fintype.sum_prod_type]
        simp only [Fin.sum_univ_two, Finset.prod_singleton, e2, Equiv.coe_fn_symm_mk]
        fin_cases s <;> simpa using htr1
      · rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, ← Equiv.sum_comp e2.symm,
          Fintype.sum_prod_type]
        simp only [Fin.sum_univ_two, Finset.prod_singleton, e2, Equiv.coe_fn_symm_mk]
        fin_cases s <;> simpa using htr0
    · simp only [hsr, ↓reduceIte]
      exact Finset.sum_eq_zero fun a _ ↦ by
        split_ifs with h; · exact absurd (h.1.symm.trans h.2) hsr
        · rfl
  let δ := safetyRadius (Fin 2)
  have hδ0 : 0 < δ := pos_safetyRadius (by decide : 2 ≤ Fintype.card (Fin 2))
  refine ⟨G, X, δ, hX, hδ0, fun _ ↦ le_rfl, fun i Y hY Y' hY' ↦ by
      rw [hgrad i Y hY, hgrad i Y' hY', sub_self, norm_zero, zero_mul], ?_⟩
  have havg : avgTwoPointEst G δ X = 0 := by
    rw [avgTwoPointEst_def, Finset.sum_eq_zero fun q _ ↦ ?_, smul_zero]
    ext i a b; rw [twoPointEst_apply,
      hpay i _ (twoPointQueryPlus_mem_jointSpectraplex hX hδ0.le (fun _ ↦ le_rfl) q.1 q.2),
      hpay i _ (twoPointQueryMinus_mem_jointSpectraplex hX hδ0.le (fun _ ↦ le_rfl) q.1 q.2)]; simp
  rw [havg, zero_sub, norm_neg, norm_pos_iff]; intro h0
  have := congrArg (fun M : JointMatrix (fun _ : Fin 2 ↦ Fin 2) ↦ M 0 0 0) h0
  simp [QuantumGame.jointPayoffGrad_apply, hgrad 0 X hX] at this

end DeterministicEstimator

end Papers.arxiv_2311_02423
