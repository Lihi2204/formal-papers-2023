module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Feng Cai, Jae Kyu Choi, Jingyang Li,
   Guojian Yin, "Restoration Guarantee of Image Inpainting via Low Rank Patch Matrix
   Completion", arXiv:2309.01328 (v1), https://arxiv.org/abs/2309.01328. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01328.DualCertConcentration
public import Papers.arxiv_2309_01328.OperatorConcentration

/-!
# Golfing Scheme Dual Certificate Construction and Contraction Analysis

Formalization of Algorithm 1 (`algo:golfingscheme:general`), Lemma 3.9 (`lemma:contraction`),
initial tangent-iterate norm estimates, and finite-batch sequential conditioning to construct a
valid dual certificate for patch-based low-rank matrix completion (`arXiv:2309.01328v1`).

## Main declarations

- **Golfing scheme iterates & certificate (Algorithm 1)**: `golfingF`, `golfingCert`,
  `tangentProj_golfingF`, `projB_sub_distinctSampleOpB_golfingCert`, `specNorm_tangentProjCompl_le`,
  `specNorm_tangentProjCompl_golfingCert_le`, `U_mul_V_transpose_sub_tangentProj_golfingCert`,
  `frobNorm_golfingF_le`.
- **Contraction step (Lemma 3.9)**: `golfingStep_bNorm_contraction` (literal `b_ω` norms) and
  `golfingStep_uNorm_contraction` (sharp unweighted `w = 1` norms).
- **Initial iterate norms & dual certificate existence**: `uNorm_U_mul_V_transpose_le`,
  `dual_certificate_probReal_ge`.

## Source correspondence

Corresponds to `template.tex`, Section 3.1:
- Algorithm 1 (`\label{algo:golfingscheme:general}`, `template.tex:640-649`) and deterministic
  verification (`template.tex:654-665`, `template.tex:845-857`).
- Lemma 3.9 (`\label{lemma:contraction}`, `template.tex:794-811`).
- Union-bound / conditioning synthesis (`template.tex:812-862`).
-/

namespace Papers.arxiv_2309_01328

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix.Norms.L2Operator

public section

noncomputable section

/-! ### 1. Algorithm 1: Golfing Iterates `F_i` and Dual Certificate `Y` -/

/-- Recursive golfing iterate `F_i` defined in Algorithm 1 (`algo:golfingscheme:general`):
`F_0 = U Vᵀ` and `F_{i+1} = P_T(B - q⁻¹ B_{Λ_i})(F_i)` for `i < L`. -/
def golfingF {N K n N_p m₀ L : ℕ} (φ : PatchMap N K n N_p) {z_star : Image N}
    {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) (q : ℝ)
    (Λ_step : Fin L → Fin m₀ → Pixel N) : ℕ → LiftedMatrix K n N_p
  | 0 => S.U * S.Vᵀ
  | i + 1 =>
    if h : i < L then
      tangentProj S (projB φ (golfingF φ S q Λ_step i) -
        q⁻¹ • sampleOpB φ (Λ_step ⟨i, h⟩) (golfingF φ S q Λ_step i))
    else golfingF φ S q Λ_step i

@[simp]
lemma golfingF_zero {N K n N_p m₀ L : ℕ} (φ : PatchMap N K n N_p) {z_star : Image N}
    {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) (q : ℝ)
    (Λ_step : Fin L → Fin m₀ → Pixel N) :
    golfingF φ S q Λ_step 0 = S.U * S.Vᵀ := by
  unfold golfingF; rfl

lemma golfingF_succ_of_lt {N K n N_p m₀ L : ℕ} (φ : PatchMap N K n N_p) {z_star : Image N}
    {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) (q : ℝ)
    (Λ_step : Fin L → Fin m₀ → Pixel N) {i : ℕ} (hi : i < L) :
    golfingF φ S q Λ_step (i + 1) =
      tangentProj S (projB φ (golfingF φ S q Λ_step i) -
        q⁻¹ • sampleOpB φ (Λ_step ⟨i, hi⟩) (golfingF φ S q Λ_step i)) := by
  conv_lhs => unfold golfingF
  exact dite_eq_left_of_eq_true (eq_true hi)

/-- Every golfing iterate `F_i` belongs to the tangent space: `P_T(F_i) = F_i`. -/
lemma tangentProj_golfingF {N K n N_p m₀ L : ℕ} (φ : PatchMap N K n N_p) {z_star : Image N}
    {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) (q : ℝ)
    (Λ_step : Fin L → Fin m₀ → Pixel N) (i : ℕ) :
    tangentProj S (golfingF φ S q Λ_step i) = golfingF φ S q Λ_step i := by
  induction i with
  | zero => rw [golfingF_zero, tangentProj_U_mul_V_transpose]
  | succ i ih =>
    by_cases hi : i < L
    · rw [golfingF_succ_of_lt φ S q Λ_step hi, tangentProj_tangentProj]
    · have heq : golfingF φ S q Λ_step (i + 1) = golfingF φ S q Λ_step i := by
        conv_lhs => unfold golfingF
        exact dite_eq_right_of_eq_false (eq_false hi)
      rw [heq, ih]

/-- Dual certificate `Y = ∑_{i < L} (q⁻¹ B_{Λ_i} + B^⊥)(F_i)` constructed in Algorithm 1. -/
def golfingCert {N K n N_p m₀ L : ℕ} (φ : PatchMap N K n N_p) {z_star : Image N}
    {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) (q : ℝ)
    (Λ_step : Fin L → Fin m₀ → Pixel N) : LiftedMatrix K n N_p :=
  ∑ i : Fin L, (q⁻¹ • sampleOpB φ (Λ_step i) (golfingF φ S q Λ_step i.1) +
    projBCompl φ (golfingF φ S q Λ_step i.1))

lemma golfingCert_def {N K n N_p m₀ L : ℕ} (φ : PatchMap N K n N_p) {z_star : Image N}
    {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) (q : ℝ)
    (Λ_step : Fin L → Fin m₀ → Pixel N) :
    golfingCert φ S q Λ_step =
      ∑ i : Fin L, (q⁻¹ • sampleOpB φ (Λ_step i) (golfingF φ S q Λ_step i.1) +
        projBCompl φ (golfingF φ S q Λ_step i.1)) := by
  unfold golfingCert; rfl

/-! ### 2. Deterministic Properties of the Dual Certificate -/

private lemma projB_smul {N K n N_p : ℕ} (φ : PatchMap N K n N_p) (c : ℝ)
    (M : LiftedMatrix K n N_p) : projB φ (c • M) = c • projB φ M := by
  simp only [projB_def, singleSampleOpB_def, frobInner_smul_left, smul_smul, Finset.smul_sum]

private lemma projB_add {N K n N_p : ℕ} (φ : PatchMap N K n N_p) (A B : LiftedMatrix K n N_p) :
    projB φ (A + B) = projB φ A + projB φ B := by
  simp only [projB_def, singleSampleOpB_def, frobInner_add_left, add_smul,
    Finset.sum_add_distrib]

private lemma projB_sub {N K n N_p : ℕ} (φ : PatchMap N K n N_p) (A B : LiftedMatrix K n N_p) :
    projB φ (A - B) = projB φ A - projB φ B := by
  simp only [projB_def, singleSampleOpB_def, frobInner_sub_left, sub_smul,
    Finset.sum_sub_distrib]

private lemma projB_sum {N K n N_p : ℕ} {α : Type*} (φ : PatchMap N K n N_p) (s : Finset α)
    (f : α → LiftedMatrix K n N_p) : projB φ (∑ x ∈ s, f x) = ∑ x ∈ s, projB φ (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [projB_def, singleSampleOpB_def, frobInner_zero_left]
  | insert a t ha ih => rw [sum_insert ha, sum_insert ha, projB_add, ih]

private lemma distinctSampleOpB_smul {N K n N_p m : ℕ} (φ : PatchMap N K n N_p)
    (Λ : Fin m → Pixel N) (c : ℝ) (M : LiftedMatrix K n N_p) :
    distinctSampleOpB φ Λ (c • M) = c • distinctSampleOpB φ Λ M := by
  simp only [distinctSampleOpB_def, singleSampleOpB_def, frobInner_smul_left, smul_smul,
    Finset.smul_sum]

private lemma distinctSampleOpB_add {N K n N_p m : ℕ} (φ : PatchMap N K n N_p)
    (Λ : Fin m → Pixel N) (A B : LiftedMatrix K n N_p) :
    distinctSampleOpB φ Λ (A + B) = distinctSampleOpB φ Λ A + distinctSampleOpB φ Λ B := by
  simp only [distinctSampleOpB_def, singleSampleOpB_def, frobInner_add_left, add_smul,
    Finset.sum_add_distrib]

private lemma distinctSampleOpB_sub {N K n N_p m : ℕ} (φ : PatchMap N K n N_p)
    (Λ : Fin m → Pixel N) (A B : LiftedMatrix K n N_p) :
    distinctSampleOpB φ Λ (A - B) = distinctSampleOpB φ Λ A - distinctSampleOpB φ Λ B := by
  simp only [distinctSampleOpB_def, singleSampleOpB_def, frobInner_sub_left, sub_smul,
    Finset.sum_sub_distrib]

private lemma distinctSampleOpB_sum {N K n N_p m : ℕ} {α : Type*} (φ : PatchMap N K n N_p)
    (Λ : Fin m → Pixel N) (s : Finset α) (f : α → LiftedMatrix K n N_p) :
    distinctSampleOpB φ Λ (∑ x ∈ s, f x) = ∑ x ∈ s, distinctSampleOpB φ Λ (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [distinctSampleOpB_def, singleSampleOpB_def, frobInner_zero_left]
  | insert a t ha ih => rw [sum_insert ha, sum_insert ha, distinctSampleOpB_add, ih]

private lemma tangentProj_sum {N K n N_p : ℕ} {φ : PatchMap N K n N_p} {z_star : Image N}
    {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) {α : Type*} (s : Finset α)
    (f : α → LiftedMatrix K n N_p) :
    tangentProj S (∑ x ∈ s, f x) = ∑ x ∈ s, tangentProj S (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tangentProj_def]
  | insert a t ha ih => rw [sum_insert ha, sum_insert ha, tangentProj_add, ih]

private lemma tangentProjCompl_add {N K n N_p : ℕ} {φ : PatchMap N K n N_p} {z_star : Image N}
    {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) (A B : LiftedMatrix K n N_p) :
    tangentProjCompl S (A + B) = tangentProjCompl S A + tangentProjCompl S B := by
  simp only [tangentProjCompl_def, tangentProj_add]; abel

private lemma tangentProjCompl_sub {N K n N_p : ℕ} {φ : PatchMap N K n N_p} {z_star : Image N}
    {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) (A B : LiftedMatrix K n N_p) :
    tangentProjCompl S (A - B) = tangentProjCompl S A - tangentProjCompl S B := by
  simp only [tangentProjCompl_def, tangentProj_sub]; abel

private lemma tangentProjCompl_sum {N K n N_p : ℕ} {φ : PatchMap N K n N_p} {z_star : Image N}
    {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) {α : Type*} (s : Finset α)
    (f : α → LiftedMatrix K n N_p) :
    tangentProjCompl S (∑ x ∈ s, f x) = ∑ x ∈ s, tangentProjCompl S (f x) := by
  simp only [tangentProjCompl_def, tangentProj_sum, sum_sub_distrib]

private lemma projB_projBCompl {N K n N_p : ℕ} (φ : PatchMap N K n N_p)
    (M : LiftedMatrix K n N_p) : projB φ (projBCompl φ M) = 0 := by
  rw [projBCompl_def, projB_sub, projB_projB, sub_self]

private lemma distinctSampleOpB_projBCompl {N K n N_p m : ℕ} (φ : PatchMap N K n N_p)
    (Λ : Fin m → Pixel N) (M : LiftedMatrix K n N_p) :
    distinctSampleOpB φ Λ (projBCompl φ M) = 0 := by
  rw [projBCompl_def, distinctSampleOpB_sub, distinctSampleOpB_projB, sub_self]

/-- Dual certificate support condition (3.19): whenever all step batches `Λ_step i` lie in the
observed pixel set `image Λ`, `(B - B'_Λ)(golfingCert) = 0` (`template.tex:654-655`). -/
lemma projB_sub_distinctSampleOpB_golfingCert {N K n N_p m m₀ L : ℕ}
    (φ : PatchMap N K n N_p) {z_star : Image N} {r_k : Fin K → ℕ}
    (S : BlockCompactSVD φ z_star r_k) (q : ℝ) (Λ : Fin m → Pixel N)
    (Λ_step : Fin L → Fin m₀ → Pixel N)
    (hmem : ∀ (i : Fin L) (j : Fin m₀), Λ_step i j ∈ Finset.univ.image Λ) :
    projB φ (golfingCert φ S q Λ_step) -
      distinctSampleOpB φ Λ (golfingCert φ S q Λ_step) = 0 := by
  rw [golfingCert_def, projB_sum, distinctSampleOpB_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [projB_add, distinctSampleOpB_add, projB_projBCompl, distinctSampleOpB_projBCompl,
    add_zero, add_zero, projB_smul, distinctSampleOpB_smul, ← smul_sub, sampleOpB_def,
    projB_sum, distinctSampleOpB_sum, ← Finset.sum_sub_distrib]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ ?_)
  exact projB_sub_distinctSampleOpB_singleSampleOpB φ Λ (hmem i j) _

private lemma l2_opNorm_proj_mulVec_le {α : Type*} [Fintype α]
    (P : Matrix α α ℝ) (hPt : Pᵀ = P) (hPP : P * P = P) (y : EuclideanSpace ℝ α) :
    ‖WithLp.toLp 2 (P *ᵥ y.ofLp)‖ ≤ ‖y‖ := by
  classical
  let v : EuclideanSpace ℝ α := WithLp.toLp 2 (P *ᵥ y.ofLp)
  let w : EuclideanSpace ℝ α := WithLp.toLp 2 ((1 - P) *ᵥ y.ofLp)
  have hsum : v + w = y := by
    ext i
    simp [v, w, Matrix.sub_mulVec, Matrix.one_mulVec]
  have horth : @inner ℝ (EuclideanSpace ℝ α) _ v w = 0 := by
    have hP_orth : Pᵀ * (1 - P) = 0 := by rw [hPt, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]
    rw [PiLp.inner_apply]
    have hdot : (∑ i : α, w.ofLp i * v.ofLp i) =
        dotProduct (P *ᵥ y.ofLp) ((1 - P) *ᵥ y.ofLp) := by
      simp only [dotProduct, v, w]; refine sum_congr rfl fun i _ ↦ mul_comm _ _
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hdot, ← Matrix.vecMul_transpose (A := P), Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      hP_orth, Matrix.vecMul_zero, zero_dotProduct]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero v w horth
  rw [hsum] at hpyth
  exact le_of_sq_le_sq (by linarith [sq_nonneg ‖w‖]) (norm_nonneg y)

/-- Orthogonal tangent-complement projection is non-expansive in spectral norm:
`‖P_T^⊥(A)‖ ≤ ‖A‖`. -/
lemma specNorm_tangentProjCompl_le {N K n N_p : ℕ} {φ : PatchMap N K n N_p}
    {z_star : Image N} {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k)
    (A : LiftedMatrix K n N_p) :
    specNorm (tangentProjCompl S A) ≤ specNorm A := by
  let P_perp : Matrix (LiftedRow K n) (LiftedRow K n) ℝ := 1 - S.U * S.Uᵀ
  let Q_perp : Matrix (LiftedCol K N_p) (LiftedCol K N_p) ℝ := 1 - S.V * S.Vᵀ
  have hPt : P_perpᵀ = P_perp := by
    simp [P_perp, Matrix.transpose_sub, Matrix.transpose_mul]
  have hPP : P_perp * P_perp = P_perp := by
    have hU : (S.U * S.Uᵀ) * (S.U * S.Uᵀ) = S.U * S.Uᵀ := by
      calc (S.U * S.Uᵀ) * (S.U * S.Uᵀ) = S.U * (S.Uᵀ * S.U) * S.Uᵀ := by simp [Matrix.mul_assoc]
        _ = S.U * S.Uᵀ := by rw [S.U_transpose_mul_U, Matrix.mul_one]
    simp only [P_perp, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hU]
    abel
  have hQt : Q_perpᵀ = Q_perp := by
    simp [Q_perp, Matrix.transpose_sub, Matrix.transpose_mul]
  have hQQ : Q_perp * Q_perp = Q_perp := by
    have hV : (S.V * S.Vᵀ) * (S.V * S.Vᵀ) = S.V * S.Vᵀ := by
      calc (S.V * S.Vᵀ) * (S.V * S.Vᵀ) = S.V * (S.Vᵀ * S.V) * S.Vᵀ := by simp [Matrix.mul_assoc]
        _ = S.V * S.Vᵀ := by rw [S.V_transpose_mul_V, Matrix.mul_one]
    simp only [Q_perp, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hV]
    abel
  have hfac : tangentProjCompl S A = P_perp * A * Q_perp := by
    rw [tangentProjCompl_def, tangentProj_def]
    simp only [P_perp, Q_perp, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc]
    abel
  let T := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (tangentProjCompl S A)
  rw [specNorm_def, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound T (specNorm_nonneg A) fun x ↦ ?_
  let y : EuclideanSpace ℝ (LiftedCol K N_p) := WithLp.toLp 2 (Q_perp *ᵥ x.ofLp)
  let z : EuclideanSpace ℝ (LiftedRow K n) := WithLp.toLp 2 (A *ᵥ y.ofLp)
  have hTx : T x = WithLp.toLp 2 (P_perp *ᵥ z.ofLp) := by
    ext i
    simp only [T, LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap']
    change ((Matrix.toLpLin 2 2 (tangentProjCompl S A)) x).ofLp i = (P_perp *ᵥ z.ofLp) i
    rw [Matrix.toLpLin_apply]
    simp [z, y, hfac, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hz_le : ‖z‖ ≤ specNorm A * ‖y‖ := by
    simpa [z, specNorm_def] using Matrix.l2_opNorm_mulVec A y
  have hy_le : ‖y‖ ≤ ‖x‖ := l2_opNorm_proj_mulVec_le Q_perp hQt hQQ x
  calc ‖T x‖ = ‖WithLp.toLp 2 (P_perp *ᵥ z.ofLp)‖ := by rw [hTx]
    _ ≤ ‖z‖ := l2_opNorm_proj_mulVec_le P_perp hPt hPP z
    _ ≤ specNorm A * ‖y‖ := hz_le
    _ ≤ specNorm A * ‖x‖ := mul_le_mul_of_nonneg_left hy_le (specNorm_nonneg A)

/-- Dual certificate spectral bound (3.20): `‖P_T^⊥(golfingCert)‖` is bounded by the sum of
the step operator deviations `‖(q⁻¹ B_{Λ_i} - B)(F_i)‖` (`template.tex:660-665`). -/
lemma specNorm_tangentProjCompl_golfingCert_le {N K n N_p m₀ L : ℕ}
    (φ : PatchMap N K n N_p) {z_star : Image N} {r_k : Fin K → ℕ}
    (S : BlockCompactSVD φ z_star r_k) (q : ℝ) (Λ_step : Fin L → Fin m₀ → Pixel N) :
    specNorm (tangentProjCompl S (golfingCert φ S q Λ_step)) ≤
      ∑ i : Fin L, specNorm (q⁻¹ • sampleOpB φ (Λ_step i) (golfingF φ S q Λ_step i.1) -
        projB φ (golfingF φ S q Λ_step i.1)) := by
  let _ := Matrix.instL2OpNormedAddCommGroup
    (m := LiftedRow K n) (n := LiftedCol K N_p) (𝕜 := ℝ)
  rw [golfingCert_def, tangentProjCompl_sum]
  calc specNorm (∑ i : Fin L, tangentProjCompl S
          (q⁻¹ • sampleOpB φ (Λ_step i) (golfingF φ S q Λ_step i.1) +
            projBCompl φ (golfingF φ S q Λ_step i.1)))
      ≤ ∑ i : Fin L, specNorm (tangentProjCompl S
          (q⁻¹ • sampleOpB φ (Λ_step i) (golfingF φ S q Λ_step i.1) +
            projBCompl φ (golfingF φ S q Λ_step i.1))) := by
          simpa only [specNorm_def] using norm_sum_le (Finset.univ : Finset (Fin L)) _
    _ ≤ ∑ i : Fin L, specNorm (q⁻¹ • sampleOpB φ (Λ_step i) (golfingF φ S q Λ_step i.1) -
          projB φ (golfingF φ S q Λ_step i.1)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hstep : tangentProjCompl S
              (q⁻¹ • sampleOpB φ (Λ_step i) (golfingF φ S q Λ_step i.1) +
                projBCompl φ (golfingF φ S q Λ_step i.1)) =
              tangentProjCompl S (q⁻¹ • sampleOpB φ (Λ_step i) (golfingF φ S q Λ_step i.1) -
                projB φ (golfingF φ S q Λ_step i.1)) := by
            have hptc_F : tangentProjCompl S (golfingF φ S q Λ_step i.1) = 0 := by
              rw [tangentProjCompl_def, tangentProj_golfingF, sub_self]
            have hdecomp : q⁻¹ • sampleOpB φ (Λ_step i) (golfingF φ S q Λ_step i.1) +
                projBCompl φ (golfingF φ S q Λ_step i.1) =
                (q⁻¹ • sampleOpB φ (Λ_step i) (golfingF φ S q Λ_step i.1) -
                  projB φ (golfingF φ S q Λ_step i.1)) + golfingF φ S q Λ_step i.1 := by
              rw [projBCompl_def]; abel
            rw [hdecomp, tangentProjCompl_add, hptc_F, add_zero]
          rw [hstep]
          exact specNorm_tangentProjCompl_le S _

/-- Dual certificate tangent residual identity: `U Vᵀ - P_T(golfingCert) = F_L`
(`template.tex:847-850`). -/
lemma U_mul_V_transpose_sub_tangentProj_golfingCert {N K n N_p m₀ L : ℕ}
    (φ : PatchMap N K n N_p) {z_star : Image N} {r_k : Fin K → ℕ}
    (S : BlockCompactSVD φ z_star r_k) (q : ℝ) (Λ_step : Fin L → Fin m₀ → Pixel N) :
    S.U * S.Vᵀ - tangentProj S (golfingCert φ S q Λ_step) = golfingF φ S q Λ_step L := by
  rw [golfingCert_def, tangentProj_sum]
  have hterm : ∀ i : Fin L,
      tangentProj S (q⁻¹ • sampleOpB φ (Λ_step i) (golfingF φ S q Λ_step i.1) +
        projBCompl φ (golfingF φ S q Λ_step i.1)) =
      golfingF φ S q Λ_step i.1 - golfingF φ S q Λ_step (i.1 + 1) := by
    intro i
    have hsplit : q⁻¹ • sampleOpB φ (Λ_step i) (golfingF φ S q Λ_step i.1) +
        projBCompl φ (golfingF φ S q Λ_step i.1) =
        golfingF φ S q Λ_step i.1 - (projB φ (golfingF φ S q Λ_step i.1) -
          q⁻¹ • sampleOpB φ (Λ_step i) (golfingF φ S q Λ_step i.1)) := by
      rw [projBCompl_def]; abel
    rw [hsplit, tangentProj_sub, tangentProj_golfingF,
      ← golfingF_succ_of_lt φ S q Λ_step i.isLt]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ golfingF φ S q Λ_step k - golfingF φ S q Λ_step (k + 1)),
    Finset.sum_range_sub' (fun k ↦ golfingF φ S q Λ_step k) L, golfingF_zero]
  abel

/-- Geometric Frobenius decay `‖F_k‖_F ≤ ε^k √r` under step operator contraction
(`template.tex:853-860`). -/
lemma frobNorm_golfingF_le {N K n N_p m₀ L : ℕ} (φ : PatchMap N K n N_p) {z_star : Image N}
    {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) (q : ℝ)
    (Λ_step : Fin L → Fin m₀ → Pixel N) {ε : ℝ} (hε : 0 ≤ ε)
    (hstep : ∀ (i : Fin L) (H : LiftedMatrix K n N_p),
      frobNorm (tangentProj S (q⁻¹ • sampleOpB φ (Λ_step i) (tangentProj S H) -
        projB φ (tangentProj S H))) ≤ ε * frobNorm H)
    {k : ℕ} (hk : k ≤ L) :
    frobNorm (golfingF φ S q Λ_step k) ≤ ε ^ k * Real.sqrt (totalRank r_k : ℝ) := by
  induction k with
  | zero =>
    rw [golfingF_zero, pow_zero, one_mul, ← Real.sqrt_sq (frobNorm_nonneg _),
      frobNorm_U_mul_V_transpose_sq]
  | succ k ih =>
    have hk_lt : k < L := hk
    have ih' := ih (Nat.le_of_lt hk_lt)
    rw [golfingF_succ_of_lt φ S q Λ_step hk_lt]
    have hneg : tangentProj S (projB φ (golfingF φ S q Λ_step k) -
        q⁻¹ • sampleOpB φ (Λ_step ⟨k, hk_lt⟩) (golfingF φ S q Λ_step k)) =
        -tangentProj S (q⁻¹ • sampleOpB φ (Λ_step ⟨k, hk_lt⟩)
          (tangentProj S (golfingF φ S q Λ_step k)) -
          projB φ (tangentProj S (golfingF φ S q Λ_step k))) := by
      rw [tangentProj_golfingF, tangentProj_sub, tangentProj_sub]; abel
    rw [hneg, frobNorm_neg]
    calc frobNorm (tangentProj S (q⁻¹ • sampleOpB φ (Λ_step ⟨k, hk_lt⟩)
            (tangentProj S (golfingF φ S q Λ_step k)) -
            projB φ (tangentProj S (golfingF φ S q Λ_step k))))
        ≤ ε * frobNorm (golfingF φ S q Λ_step k) := hstep ⟨k, hk_lt⟩ _
      _ ≤ ε * (ε ^ k * Real.sqrt (totalRank r_k : ℝ)) := mul_le_mul_of_nonneg_left ih' hε
      _ = ε ^ (k + 1) * Real.sqrt (totalRank r_k : ℝ) := by rw [pow_succ']; ring

/-! ### 3. Step Contraction Lemmas (Lemma 3.9, Literal `b_ω` and Unweighted `w = 1`) -/

private lemma wTwoNorm_neg {N K n N_p : ℕ} (φ : PatchMap N K n N_p) (w : Pixel N → ℝ)
    (Mat : LiftedMatrix K n N_p) : wTwoNorm φ w (-Mat) = wTwoNorm φ w Mat := by
  rw [wTwoNorm_def, wTwoNorm_def]
  congr 1
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hneg : frobInner (-Mat) (samplingBasis φ ω) = -frobInner Mat (samplingBasis φ ω) := by
    simpa using frobInner_smul_left (-1) Mat (samplingBasis φ ω)
  rw [hneg, neg_sq]

private lemma wInfNorm_neg {N K n N_p : ℕ} [NeZero N] (φ : PatchMap N K n N_p) (w : Pixel N → ℝ)
    (Mat : LiftedMatrix K n N_p) : wInfNorm φ w (-Mat) = wInfNorm φ w Mat := by
  rw [wInfNorm_def, wInfNorm_def]
  congr 1
  ext ω
  have hneg : frobInner (-Mat) (samplingBasis φ ω) = -frobInner Mat (samplingBasis φ ω) := by
    simpa using frobInner_smul_left (-1) Mat (samplingBasis φ ω)
  rw [hneg, abs_neg]

private lemma weighted_contraction_of_two_inf_bounds
    {N m₀ : ℕ} {M₂ M_inf μ r L_x C₂ C_inf w2 winf w2_next winf_next : ℝ}
    (hN : 2 ≤ N) (hm0 : 1 ≤ m₀) (hM2 : 0 ≤ M₂) (hMinf : 0 ≤ M_inf) (hμ : 0 ≤ μ) (hr : 0 ≤ r)
    (hLx : Real.log (N : ℝ) ≤ L_x) (hC2 : 0 ≤ C₂) (hCinf : 0 ≤ C_inf)
    (hw2 : 0 ≤ w2) (hwinf : 0 ≤ winf)
    (hb2 : w2_next ≤ C₂ * (Real.sqrt ((m₀ : ℝ)⁻¹ * M₂ * μ * r * Real.log (N : ℝ)) * w2 +
      ((N : ℝ) ^ 2 / (m₀ : ℝ)) * Real.sqrt (M₂ * μ * (r / (N : ℝ) ^ 2)) *
        Real.log (N : ℝ) * winf))
    (hbinf : winf_next ≤ C_inf * ((M_inf * μ * r * Real.sqrt (Real.log (N : ℝ)) /
      Real.sqrt ((m₀ : ℝ) * (N : ℝ) ^ 2)) * w2 + (M_inf * μ * r * Real.log (N : ℝ) / (m₀ : ℝ)) *
        winf)) :
    let q := (m₀ : ℝ) / (N : ℝ) ^ 2
    Real.sqrt (L_x / q) * w2_next + (L_x / q) * winf_next ≤
      (C₂ * Real.sqrt (M₂ * μ * r * L_x / (m₀ : ℝ)) +
        C_inf * (M_inf * μ * r * L_x / (m₀ : ℝ))) *
        (Real.sqrt (L_x / q) * w2 + (L_x / q) * winf) := by
  intro q
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hm0_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast (by omega : 0 < m₀)
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hLx_pos : 0 < L_x := hlog_pos.trans_le hLx
  have hq_pos : 0 < q := div_pos hm0_pos (sq_pos_of_pos hN_pos)
  have hLq_eq : L_x / q = (N : ℝ) ^ 2 * L_x / (m₀ : ℝ) := by dsimp [q]; field_simp
  set κ₂ := M₂ * μ * r * L_x / (m₀ : ℝ)
  set κ_inf := M_inf * μ * r * L_x / (m₀ : ℝ)
  have hκ2_nn : 0 ≤ κ₂ := by positivity
  have hκinf_nn : 0 ≤ κ_inf := by positivity
  have ht1 : Real.sqrt (L_x / q) * Real.sqrt ((m₀ : ℝ)⁻¹ * M₂ * μ * r * Real.log (N : ℝ)) ≤
      Real.sqrt κ₂ * Real.sqrt (L_x / q) := by
    rw [mul_comm (Real.sqrt (L_x / q))]
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    calc (m₀ : ℝ)⁻¹ * M₂ * μ * r * Real.log (N : ℝ)
        ≤ (m₀ : ℝ)⁻¹ * M₂ * μ * r * L_x := by gcongr
      _ = κ₂ := by dsimp [κ₂]; ring
  have ht2 : Real.sqrt (L_x / q) * (((N : ℝ) ^ 2 / (m₀ : ℝ)) *
      Real.sqrt (M₂ * μ * (r / (N : ℝ) ^ 2)) * Real.log (N : ℝ)) ≤
      Real.sqrt κ₂ * (L_x / q) := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hLx_pos.le hq_pos.le))
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hLx_pos.le hq_pos.le),
      Real.sq_sqrt (by positivity), Real.sq_sqrt hκ2_nn, hLq_eq]
    have hlog_sq : Real.log (N : ℝ) ^ 2 ≤ L_x ^ 2 := pow_le_pow_left₀ hlog_nn hLx 2
    have hcalc : (N : ℝ) ^ 2 * L_x / (m₀ : ℝ) * (((N : ℝ) ^ 2 / (m₀ : ℝ)) ^ 2 *
        (M₂ * μ * (r / (N : ℝ) ^ 2)) * Real.log (N : ℝ) ^ 2) =
        ((N : ℝ) ^ 4 * M₂ * μ * r * L_x / (m₀ : ℝ) ^ 3) * Real.log (N : ℝ) ^ 2 := by
      field_simp [hN_pos.ne', hm0_pos.ne']
    rw [hcalc]
    calc ((N : ℝ) ^ 4 * M₂ * μ * r * L_x / (m₀ : ℝ) ^ 3) * Real.log (N : ℝ) ^ 2
        ≤ ((N : ℝ) ^ 4 * M₂ * μ * r * L_x / (m₀ : ℝ) ^ 3) * L_x ^ 2 := by gcongr
      _ = κ₂ * ((N : ℝ) ^ 2 * L_x / (m₀ : ℝ)) ^ 2 := by dsimp [κ₂]; ring
  have ht3 : (L_x / q) * (M_inf * μ * r * Real.sqrt (Real.log (N : ℝ)) /
      Real.sqrt ((m₀ : ℝ) * (N : ℝ) ^ 2)) ≤ κ_inf * Real.sqrt (L_x / q) := by
    refine le_of_sq_le_sq ?_ (mul_nonneg hκinf_nn (Real.sqrt_nonneg _))
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hLx_pos.le hq_pos.le), hLq_eq]
    conv_lhs =>
      rhs
      rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hlog_nn, Real.sq_sqrt (by positivity)]
    have hcalc : ((N : ℝ) ^ 2 * L_x / (m₀ : ℝ)) ^ 2 *
        (M_inf ^ 2 * μ ^ 2 * r ^ 2 * Real.log (N : ℝ) / ((m₀ : ℝ) * (N : ℝ) ^ 2)) =
        ((N : ℝ) ^ 2 * M_inf ^ 2 * μ ^ 2 * r ^ 2 * L_x ^ 2 / (m₀ : ℝ) ^ 3) * Real.log (N : ℝ) := by
      field_simp [hN_pos.ne', hm0_pos.ne']
    rw [hcalc]
    calc ((N : ℝ) ^ 2 * M_inf ^ 2 * μ ^ 2 * r ^ 2 * L_x ^ 2 / (m₀ : ℝ) ^ 3) * Real.log (N : ℝ)
        ≤ ((N : ℝ) ^ 2 * M_inf ^ 2 * μ ^ 2 * r ^ 2 * L_x ^ 2 / (m₀ : ℝ) ^ 3) * L_x := by gcongr
      _ = κ_inf ^ 2 * ((N : ℝ) ^ 2 * L_x / (m₀ : ℝ)) := by dsimp [κ_inf]; ring
  have ht4 : (L_x / q) * (M_inf * μ * r * Real.log (N : ℝ) / (m₀ : ℝ)) ≤ κ_inf * (L_x / q) := by
    rw [mul_comm (L_x / q)]
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hLx_pos.le hq_pos.le)
    dsimp [κ_inf]; gcongr
  have hpart1 : Real.sqrt (L_x / q) * w2_next ≤
      C₂ * Real.sqrt κ₂ * (Real.sqrt (L_x / q) * w2 + (L_x / q) * winf) := by
    calc Real.sqrt (L_x / q) * w2_next
        ≤ Real.sqrt (L_x / q) * (C₂ * (Real.sqrt ((m₀ : ℝ)⁻¹ * M₂ * μ * r * Real.log (N : ℝ)) *
            w2 + ((N : ℝ) ^ 2 / (m₀ : ℝ)) * Real.sqrt (M₂ * μ * (r / (N : ℝ) ^ 2)) *
            Real.log (N : ℝ) * winf)) := mul_le_mul_of_nonneg_left hb2 (Real.sqrt_nonneg _)
      _ = C₂ * ((Real.sqrt (L_x / q) *
            Real.sqrt ((m₀ : ℝ)⁻¹ * M₂ * μ * r * Real.log (N : ℝ))) * w2 +
            (Real.sqrt (L_x / q) * (((N : ℝ) ^ 2 / (m₀ : ℝ)) *
            Real.sqrt (M₂ * μ * (r / (N : ℝ) ^ 2)) * Real.log (N : ℝ))) * winf) := by ring
      _ ≤ C₂ * ((Real.sqrt κ₂ * Real.sqrt (L_x / q)) * w2 +
            (Real.sqrt κ₂ * (L_x / q)) * winf) := by gcongr
      _ = C₂ * Real.sqrt κ₂ * (Real.sqrt (L_x / q) * w2 + (L_x / q) * winf) := by ring
  have hpart2 : (L_x / q) * winf_next ≤
      C_inf * κ_inf * (Real.sqrt (L_x / q) * w2 + (L_x / q) * winf) := by
    calc (L_x / q) * winf_next
        ≤ (L_x / q) * (C_inf * ((M_inf * μ * r * Real.sqrt (Real.log (N : ℝ)) /
            Real.sqrt ((m₀ : ℝ) * (N : ℝ) ^ 2)) * w2 +
            (M_inf * μ * r * Real.log (N : ℝ) / (m₀ : ℝ)) * winf)) :=
          mul_le_mul_of_nonneg_left hbinf (div_nonneg hLx_pos.le hq_pos.le)
      _ = C_inf * (((L_x / q) * (M_inf * μ * r * Real.sqrt (Real.log (N : ℝ)) /
            Real.sqrt ((m₀ : ℝ) * (N : ℝ) ^ 2))) * w2 +
            ((L_x / q) * (M_inf * μ * r * Real.log (N : ℝ) / (m₀ : ℝ))) * winf) := by ring
      _ ≤ C_inf * ((κ_inf * Real.sqrt (L_x / q)) * w2 + (κ_inf * (L_x / q)) * winf) := by gcongr
      _ = C_inf * κ_inf * (Real.sqrt (L_x / q) * w2 + (L_x / q) * winf) := by ring
  linarith

private lemma probReal_inter_ge_of_compl_le {Ω : Type*} [MeasurableSpace Ω] {μ_prob : Measure Ω}
    [IsProbabilityMeasure μ_prob] {A B : Set Ω} {p₁ p₂ : ℝ}
    (hA : 1 - p₁ ≤ μ_prob.real A) (hB : 1 - p₂ ≤ μ_prob.real B)
    (hAm : MeasurableSet A) (hBm : MeasurableSet B) :
    1 - (p₁ + p₂) ≤ μ_prob.real (A ∩ B) := by
  have hAc : μ_prob.real Aᶜ ≤ p₁ := by rw [measureReal_compl hAm, probReal_univ]; linarith
  have hBc : μ_prob.real Bᶜ ≤ p₂ := by rw [measureReal_compl hBm, probReal_univ]; linarith
  have hU : μ_prob.real (A ∩ B)ᶜ ≤ p₁ + p₂ := by
    rw [Set.compl_inter]
    exact (measureReal_union_le _ _).trans (add_le_add hAc hBc)
  rw [measureReal_compl (hAm.inter hBm), probReal_univ] at hU
  linarith

private lemma measurableSet_of_pixel_batch {N m₀ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ_prob : Measure Ω} {Λ : Fin m₀ → Ω → Pixel N}
    (hΛ_unif : ∀ j : Fin m₀, IsUniformFintype (Λ j) μ_prob)
    (P : (Fin m₀ → Pixel N) → Prop) :
    MeasurableSet {ω | P (fun j ↦ Λ j ω)} := by
  have hmeas_vec : Measurable (fun ω (k : Fin m₀) ↦ Λ k ω) :=
    Measurable.of_eval fun k ↦ (hΛ_unif k).measurable_of_discrete
  exact measurableSet_preimage hmeas_vec (Set.Finite.measurableSet (Set.toFinite _))

/-- Literal Lemma 3.9 (`lemma:contraction`, `template.tex:794-811`): single-step weighted
contraction of `√(L_x / q) bTwoNorm + (L_x / q) bInfNorm` by factor `1 / 2` with failure
probability at most `2 N^{-10}` whenever `m₀ ≥ 4096^2 M μ r L_x` and `log N ≤ L_x`. -/
theorem golfingStep_bNorm_contraction
    {N K n N_p m₀ : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω] {μ_prob : Measure Ω}
    {φ : PatchMap N K n N_p} {z_star : Image N} {r_k : Fin K → ℕ}
    {S : BlockCompactSVD φ z_star r_k} {M ν c_s L_x : ℝ} {Λ₀ : Fin m₀ → Ω → Pixel N}
    (hA : PatchInpaintingAssumptions φ z_star S M ν)
    (hN : 2 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n) (hNp : 1 ≤ N_p) (hm0 : 1 ≤ m₀)
    (hcs_pos : 0 < c_s) (hcs_le : c_s ≤ 1)
    (hcs_n : c_s ≤ (n : ℝ) ^ 2 / (N : ℝ) ^ 2) (hcs_Np : c_s ≤ (N_p : ℝ) / (N : ℝ) ^ 2)
    (hLx : Real.log (N : ℝ) ≤ L_x)
    (hm0_lb : 4096 ^ 2 * M * (8 * c_s ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν) *
      (totalRank r_k : ℝ) * L_x ≤ (m₀ : ℝ))
    (hΛ_ind : iIndepFun Λ₀ μ_prob) (hΛ_unif : ∀ j : Fin m₀, IsUniformFintype (Λ₀ j) μ_prob)
    (Mat : LiftedMatrix K n N_p) :
    let q := (m₀ : ℝ) / (N : ℝ) ^ 2
    let F_next := fun ω ↦ tangentProj S
      (projB φ Mat - q⁻¹ • sampleOpB φ (fun j ↦ Λ₀ j ω) Mat)
    1 - 2 * (N : ℝ) ^ (-10 : ℤ) ≤
      μ_prob.real {ω | Real.sqrt (L_x / q) * bTwoNorm φ (F_next ω) +
        (L_x / q) * bInfNorm φ (F_next ω) ≤
        (1 / 2) * (Real.sqrt (L_x / q) * bTwoNorm φ Mat + (L_x / q) * bInfNorm φ Mat)} := by
  intro q F_next
  have _ : IsProbabilityMeasure μ_prob := (hΛ_unif ⟨0, hm0⟩).isProbabilityMeasure
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hM_nn : 0 ≤ M := hA.M_pos.le
  set μ := 8 * c_s ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν
  set r := (totalRank r_k : ℝ)
  have hμ_nn : 0 ≤ μ := by have := hA.ν_pos.le; positivity
  have hr_nn : 0 ≤ r := Nat.cast_nonneg _
  have h2 := probReal_bTwoNorm_tangentProj_sampleOpB_diff_le hA hN hK hn hNp hm0 hcs_pos
    hcs_le hcs_n hcs_Np hΛ_ind hΛ_unif Mat
  have hinf := probReal_bInfNorm_tangentProj_sampleOpB_diff_le hA hN hK hn hNp hm0 hcs_pos
    hcs_le hcs_n hcs_Np hΛ_ind hΛ_unif Mat
  have h2_le : 1 - (N : ℝ) ^ (-10 : ℤ) ≤
      μ_prob.real {ω | bTwoNorm φ (F_next ω) ≤ 1024 * (Real.sqrt ((m₀ : ℝ)⁻¹ * M * μ * r *
        Real.log (N : ℝ)) * bTwoNorm φ Mat + ((N : ℝ) ^ 2 / (m₀ : ℝ)) *
        Real.sqrt (M * μ * (r / (N : ℝ) ^ 2)) * Real.log (N : ℝ) * bInfNorm φ Mat)} := by
    have hpow : (N : ℝ) ^ (-20 : ℤ) ≤ (N : ℝ) ^ (-10 : ℤ) :=
      zpow_le_zpow_right₀ (by linarith) (by omega)
    refine (by linarith : 1 - (N : ℝ) ^ (-10 : ℤ) ≤ 1 - (N : ℝ) ^ (-20 : ℤ)).trans
      (h2.trans (measureReal_mono fun ω hω ↦ ?_))
    have hneg : F_next ω = -tangentProj S (((N : ℝ) ^ 2 / (m₀ : ℝ)) •
        sampleOpB φ (fun j ↦ Λ₀ j ω) Mat - projB φ Mat) := by
      dsimp only [F_next, q]
      rw [inv_div, tangentProj_sub, tangentProj_sub]
      abel
    dsimp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hneg, ← wTwoNorm_basisOpNorm_eq_bTwoNorm, wTwoNorm_neg, wTwoNorm_basisOpNorm_eq_bTwoNorm]
    simpa only [μ, r] using hω
  have hinf_le : 1 - (N : ℝ) ^ (-10 : ℤ) ≤
      μ_prob.real {ω | bInfNorm φ (F_next ω) ≤ 640 * ((M * μ * r * Real.sqrt (Real.log (N : ℝ)) /
        Real.sqrt ((m₀ : ℝ) * (N : ℝ) ^ 2)) * bTwoNorm φ Mat +
        (M * μ * r * Real.log (N : ℝ) / (m₀ : ℝ)) * bInfNorm φ Mat)} := by
    refine hinf.trans (measureReal_mono fun ω hω ↦ ?_)
    have hneg : F_next ω = -tangentProj S (((N : ℝ) ^ 2 / (m₀ : ℝ)) •
        sampleOpB φ (fun j ↦ Λ₀ j ω) Mat - projB φ Mat) := by
      dsimp only [F_next, q]
      rw [inv_div, tangentProj_sub, tangentProj_sub]
      abel
    dsimp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hneg, ← wInfNorm_basisOpNorm_eq_bInfNorm, wInfNorm_neg, wInfNorm_basisOpNorm_eq_bInfNorm]
    simpa only [μ, r] using hω
  have hinter := probReal_inter_ge_of_compl_le h2_le hinf_le
    (measurableSet_of_pixel_batch hΛ_unif fun b ↦
      bTwoNorm φ (tangentProj S (projB φ Mat - q⁻¹ • sampleOpB φ b Mat)) ≤
        1024 * (Real.sqrt ((m₀ : ℝ)⁻¹ * M * μ * r * Real.log (N : ℝ)) * bTwoNorm φ Mat +
          ((N : ℝ) ^ 2 / (m₀ : ℝ)) * Real.sqrt (M * μ * (r / (N : ℝ) ^ 2)) *
            Real.log (N : ℝ) * bInfNorm φ Mat))
    (measurableSet_of_pixel_batch hΛ_unif fun b ↦
      bInfNorm φ (tangentProj S (projB φ Mat - q⁻¹ • sampleOpB φ b Mat)) ≤
        640 * ((M * μ * r * Real.sqrt (Real.log (N : ℝ)) /
          Real.sqrt ((m₀ : ℝ) * (N : ℝ) ^ 2)) * bTwoNorm φ Mat +
          (M * μ * r * Real.log (N : ℝ) / (m₀ : ℝ)) * bInfNorm φ Mat))
  refine (by linarith : 1 - 2 * (N : ℝ) ^ (-10 : ℤ) ≤
    1 - ((N : ℝ) ^ (-10 : ℤ) + (N : ℝ) ^ (-10 : ℤ))).trans
      (hinter.trans (measureReal_mono fun ω hω ↦ ?_))
  · rcases hω with ⟨hω2, hωinf⟩
    have hcomb := weighted_contraction_of_two_inf_bounds hN hm0 hM_nn hM_nn hμ_nn hr_nn hLx
      (by norm_num : (0 : ℝ) ≤ 1024) (by norm_num : (0 : ℝ) ≤ 640)
      (bTwoNorm_nonneg φ Mat) (bInfNorm_nonneg φ Mat) hω2 hωinf
    have hm0_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm0
    have hκ_le : M * μ * r * L_x / (m₀ : ℝ) ≤ 1 / 4096 ^ 2 := by
      rw [div_le_iff₀ hm0_pos]; dsimp only [μ, r] at hm0_lb ⊢; linarith
    have hsqrt_le : Real.sqrt (M * μ * r * L_x / (m₀ : ℝ)) ≤ 1 / 4096 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4096)]
      exact Real.sqrt_le_sqrt (hκ_le.trans_eq (by norm_num))
    have hcoeff : 1024 * Real.sqrt (M * μ * r * L_x / (m₀ : ℝ)) +
        640 * (M * μ * r * L_x / (m₀ : ℝ)) ≤ 1 / 2 := by linarith
    have hRHS_nn : 0 ≤ Real.sqrt (L_x / q) * bTwoNorm φ Mat + (L_x / q) * bInfNorm φ Mat := by
      have := bTwoNorm_nonneg φ Mat; have := bInfNorm_nonneg φ Mat
      have hLx_nn : 0 ≤ L_x :=
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))).trans hLx
      have hq_nn : 0 ≤ q := by positivity
      positivity
    exact hcomb.trans (mul_le_mul_of_nonneg_right hcoeff hRHS_nn)

/-- Sharp unweighted contraction (`w = 1`, Lemma 3.9 without extra `M` factors): single-step
contraction of `√(L_x / q) wTwoNorm φ 1 + (L_x / q) wInfNorm φ 1` by factor `1 / 2` with failure
probability at most `N^{-20} + N^{-10} ≤ 2 N^{-10}` whenever `m₀ ≥ 1000000 μ r L_x`. -/
theorem golfingStep_uNorm_contraction
    {N K n N_p m₀ : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω] {μ_prob : Measure Ω}
    {φ : PatchMap N K n N_p} {z_star : Image N} {r_k : Fin K → ℕ}
    {S : BlockCompactSVD φ z_star r_k} {M ν c_s L_x : ℝ} {Λ₀ : Fin m₀ → Ω → Pixel N}
    (hA : PatchInpaintingAssumptions φ z_star S M ν)
    (hN : 2 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n) (hNp : 1 ≤ N_p) (hm0 : 1 ≤ m₀)
    (hcs_pos : 0 < c_s) (hcs_le : c_s ≤ 1)
    (hcs_n : c_s ≤ (n : ℝ) ^ 2 / (N : ℝ) ^ 2) (hcs_Np : c_s ≤ (N_p : ℝ) / (N : ℝ) ^ 2)
    (hLx : Real.log (N : ℝ) ≤ L_x)
    (hm0_lb : 1000000 * (8 * c_s ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν) *
      (totalRank r_k : ℝ) * L_x ≤ (m₀ : ℝ))
    (hΛ_ind : iIndepFun Λ₀ μ_prob) (hΛ_unif : ∀ j : Fin m₀, IsUniformFintype (Λ₀ j) μ_prob)
    (Mat : LiftedMatrix K n N_p) :
    let q := (m₀ : ℝ) / (N : ℝ) ^ 2
    let F_next := fun ω ↦ tangentProj S
      (projB φ Mat - q⁻¹ • sampleOpB φ (fun j ↦ Λ₀ j ω) Mat)
    1 - 2 * (N : ℝ) ^ (-10 : ℤ) ≤
      μ_prob.real {ω | Real.sqrt (L_x / q) * wTwoNorm φ (fun _ ↦ 1) (F_next ω) +
        (L_x / q) * wInfNorm φ (fun _ ↦ 1) (F_next ω) ≤
        (1 / 2) * (Real.sqrt (L_x / q) * wTwoNorm φ (fun _ ↦ 1) Mat +
          (L_x / q) * wInfNorm φ (fun _ ↦ 1) Mat)} := by
  intro q F_next
  have _ : IsProbabilityMeasure μ_prob := (hΛ_unif ⟨0, hm0⟩).isProbabilityMeasure
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set μ := 8 * c_s ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν
  set r := (totalRank r_k : ℝ)
  have hμ_nn : 0 ≤ μ := by have := hA.M_pos.le; have := hA.ν_pos.le; positivity
  have hr_nn : 0 ≤ r := Nat.cast_nonneg _
  have h2 := probReal_uTwoNorm_tangentProj_sampleOpB_diff_le hA hN hK hn hNp hm0 hcs_pos
    hcs_le hcs_n hcs_Np hΛ_ind hΛ_unif Mat
  have hinf := probReal_uInfNorm_tangentProj_sampleOpB_diff_le hA hN hK hn hNp hm0 hcs_pos
    hcs_le hcs_n hcs_Np hΛ_ind hΛ_unif Mat
  have h2_le : 1 - (N : ℝ) ^ (-10 : ℤ) ≤
      μ_prob.real {ω | wTwoNorm φ (fun _ ↦ 1) (F_next ω) ≤
        256 * (Real.sqrt ((m₀ : ℝ)⁻¹ * 1 * μ * r * Real.log (N : ℝ)) *
          wTwoNorm φ (fun _ ↦ 1) Mat + ((N : ℝ) ^ 2 / (m₀ : ℝ)) *
          Real.sqrt (1 * μ * (r / (N : ℝ) ^ 2)) * Real.log (N : ℝ) *
          wInfNorm φ (fun _ ↦ 1) Mat)} := by
    have hpow : (N : ℝ) ^ (-20 : ℤ) ≤ (N : ℝ) ^ (-10 : ℤ) :=
      zpow_le_zpow_right₀ (by linarith) (by omega)
    refine (by linarith : 1 - (N : ℝ) ^ (-10 : ℤ) ≤ 1 - (N : ℝ) ^ (-20 : ℤ)).trans
      (h2.trans (measureReal_mono fun ω hω ↦ ?_))
    have hneg : F_next ω = -tangentProj S (((N : ℝ) ^ 2 / (m₀ : ℝ)) •
        sampleOpB φ (fun j ↦ Λ₀ j ω) Mat - projB φ Mat) := by
      dsimp only [F_next, q]
      rw [inv_div, tangentProj_sub, tangentProj_sub]
      abel
    dsimp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hneg, wTwoNorm_neg]
    simpa only [one_mul, mul_one, μ, r] using hω
  have hinf_le : 1 - (N : ℝ) ^ (-10 : ℤ) ≤
      μ_prob.real {ω | wInfNorm φ (fun _ ↦ 1) (F_next ω) ≤
        160 * ((1 * μ * r * Real.sqrt (Real.log (N : ℝ)) /
          Real.sqrt ((m₀ : ℝ) * (N : ℝ) ^ 2)) * wTwoNorm φ (fun _ ↦ 1) Mat +
          (1 * μ * r * Real.log (N : ℝ) / (m₀ : ℝ)) * wInfNorm φ (fun _ ↦ 1) Mat)} := by
    refine hinf.trans (measureReal_mono fun ω hω ↦ ?_)
    have hneg : F_next ω = -tangentProj S (((N : ℝ) ^ 2 / (m₀ : ℝ)) •
        sampleOpB φ (fun j ↦ Λ₀ j ω) Mat - projB φ Mat) := by
      dsimp only [F_next, q]
      rw [inv_div, tangentProj_sub, tangentProj_sub]
      abel
    dsimp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hneg, wInfNorm_neg]
    simpa only [one_mul, mul_one, μ, r] using hω
  have hinter := probReal_inter_ge_of_compl_le h2_le hinf_le
    (measurableSet_of_pixel_batch hΛ_unif fun b ↦
      wTwoNorm φ (fun _ ↦ 1) (tangentProj S (projB φ Mat - q⁻¹ • sampleOpB φ b Mat)) ≤
        256 * (Real.sqrt ((m₀ : ℝ)⁻¹ * 1 * μ * r * Real.log (N : ℝ)) *
          wTwoNorm φ (fun _ ↦ 1) Mat + ((N : ℝ) ^ 2 / (m₀ : ℝ)) *
          Real.sqrt (1 * μ * (r / (N : ℝ) ^ 2)) * Real.log (N : ℝ) *
          wInfNorm φ (fun _ ↦ 1) Mat))
    (measurableSet_of_pixel_batch hΛ_unif fun b ↦
      wInfNorm φ (fun _ ↦ 1) (tangentProj S (projB φ Mat - q⁻¹ • sampleOpB φ b Mat)) ≤
        160 * ((1 * μ * r * Real.sqrt (Real.log (N : ℝ)) /
          Real.sqrt ((m₀ : ℝ) * (N : ℝ) ^ 2)) * wTwoNorm φ (fun _ ↦ 1) Mat +
          (1 * μ * r * Real.log (N : ℝ) / (m₀ : ℝ)) * wInfNorm φ (fun _ ↦ 1) Mat))
  refine (by linarith : 1 - 2 * (N : ℝ) ^ (-10 : ℤ) ≤
    1 - ((N : ℝ) ^ (-10 : ℤ) + (N : ℝ) ^ (-10 : ℤ))).trans
      (hinter.trans (measureReal_mono fun ω hω ↦ ?_))
  · rcases hω with ⟨hω2, hωinf⟩
    have hcomb := weighted_contraction_of_two_inf_bounds hN hm0 zero_le_one zero_le_one hμ_nn
      hr_nn hLx (by norm_num : (0 : ℝ) ≤ 256) (by norm_num : (0 : ℝ) ≤ 160)
      (wTwoNorm_nonneg φ _ Mat) (wInfNorm_nonneg φ (fun _ ↦ zero_le_one) Mat) hω2 hωinf
    have hm0_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm0
    have hκ_le : 1 * μ * r * L_x / (m₀ : ℝ) ≤ 1 / 1000 ^ 2 := by
      rw [div_le_iff₀ hm0_pos]; dsimp only [μ, r] at hm0_lb ⊢; linarith
    have hsqrt_le : Real.sqrt (1 * μ * r * L_x / (m₀ : ℝ)) ≤ 1 / 1000 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 1000)]
      exact Real.sqrt_le_sqrt (hκ_le.trans_eq (by norm_num))
    have hcoeff : 256 * Real.sqrt (1 * μ * r * L_x / (m₀ : ℝ)) +
        160 * (1 * μ * r * L_x / (m₀ : ℝ)) ≤ 1 / 2 := by linarith
    have hRHS_nn : 0 ≤ Real.sqrt (L_x / q) * wTwoNorm φ (fun _ ↦ 1) Mat +
        (L_x / q) * wInfNorm φ (fun _ ↦ 1) Mat := by
      have := wTwoNorm_nonneg φ (fun _ ↦ (1 : ℝ)) Mat
      have := wInfNorm_nonneg φ (fun _ ↦ zero_le_one) Mat
      have hLx_nn : 0 ≤ L_x :=
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))).trans hLx
      have hq_nn : 0 ≤ q := by positivity
      positivity
    exact hcomb.trans (mul_le_mul_of_nonneg_right hcoeff hRHS_nn)

/-! ### 4. Initial Iterate Bounds and Sequential Dual Certificate Existence -/

/-- Unweighted norm bounds on the initial golfing iterate `F_0 = U Vᵀ`:
`wTwoNorm φ 1 (U Vᵀ) ≤ √r` and `wInfNorm φ 1 (U Vᵀ) ≤ r √(μ / N^2)`. -/
lemma uNorm_U_mul_V_transpose_le
    {N K n N_p : ℕ} [NeZero N] {φ : PatchMap N K n N_p} {z_star : Image N}
    {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) {M ν c_s : ℝ}
    (hA : PatchInpaintingAssumptions φ z_star S M ν)
    (hN : 1 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n) (hNp : 1 ≤ N_p)
    (hcs_pos : 0 < c_s) (hcs_le : c_s ≤ 1)
    (hcs_n : c_s ≤ (n : ℝ) ^ 2 / (N : ℝ) ^ 2) (hcs_Np : c_s ≤ (N_p : ℝ) / (N : ℝ) ^ 2) :
    let μ := 8 * c_s ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν
    let r := (totalRank r_k : ℝ)
    wTwoNorm φ (fun _ ↦ 1) (S.U * S.Vᵀ) ≤ Real.sqrt r ∧
      wInfNorm φ (fun _ ↦ 1) (S.U * S.Vᵀ) ≤ r * Real.sqrt (μ / (N : ℝ) ^ 2) := by
  intro μ r
  have h1 : wTwoNorm φ (fun _ ↦ 1) (S.U * S.Vᵀ) ≤ Real.sqrt r := by
    refine (wTwoNorm_one_le_frobNorm φ (S.U * S.Vᵀ)).trans_eq ?_
    rw [← Real.sqrt_sq (frobNorm_nonneg _), frobNorm_U_mul_V_transpose_sq S]
  refine ⟨h1, ?_⟩
  rw [wInfNorm_def, Finset.sup'_le_iff]
  intro ω _
  rw [one_mul]
  have hfrob : frobNorm (S.U * S.Vᵀ) = Real.sqrt r := by
    rw [← Real.sqrt_sq (frobNorm_nonneg _), frobNorm_U_mul_V_transpose_sq S]
  have hinner : frobInner (S.U * S.Vᵀ) (samplingBasis φ ω) =
      frobInner (S.U * S.Vᵀ) (tangentProj S (samplingBasis φ ω)) := by
    conv_lhs => rw [← tangentProj_U_mul_V_transpose S]
    exact frobInner_tangentProj_symm S _ _
  have hpt : frobNorm (tangentProj S (samplingBasis φ ω)) ≤
      Real.sqrt (μ * (r / (N : ℝ) ^ 2)) :=
    Real.le_sqrt_of_sq_le (frobNorm_tangentProj_samplingBasis_sq_le hA hN hK hn hNp hcs_pos
      hcs_le hcs_n hcs_Np ω)
  have hμ_nn : 0 ≤ μ / (N : ℝ) ^ 2 := by have := hA.M_pos.le; have := hA.ν_pos.le; positivity
  have hr_nn : 0 ≤ r := Nat.cast_nonneg _
  rw [hinner]
  calc |frobInner (S.U * S.Vᵀ) (tangentProj S (samplingBasis φ ω))|
      ≤ frobNorm (S.U * S.Vᵀ) * frobNorm (tangentProj S (samplingBasis φ ω)) :=
        abs_frobInner_le _ _
    _ ≤ Real.sqrt r * Real.sqrt (μ * (r / (N : ℝ) ^ 2)) := by
        rw [hfrob]; exact mul_le_mul_of_nonneg_left hpt (Real.sqrt_nonneg _)
    _ = Real.sqrt r * (Real.sqrt r * Real.sqrt (μ / (N : ℝ) ^ 2)) := by
        rw [show μ * (r / (N : ℝ) ^ 2) = r * (μ / (N : ℝ) ^ 2) by ring, Real.sqrt_mul hr_nn]
    _ = (Real.sqrt r * Real.sqrt r) * Real.sqrt (μ / (N : ℝ) ^ 2) := by ring
    _ = r * Real.sqrt (μ / (N : ℝ) ^ 2) := by rw [Real.mul_self_sqrt hr_nn]

private lemma specNorm_step_of_uNorm_le
    {N K n N_p m₀ : ℕ} [NeZero N] {φ : PatchMap N K n N_p} {z_star : Image N}
    {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) {M ν c_s L_x : ℝ}
    (hA : PatchInpaintingAssumptions φ z_star S M ν)
    (hN : 2 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n) (hNp : 1 ≤ N_p) (hm0 : 1 ≤ m₀)
    (hr_pos : 0 < totalRank r_k) (hcs_pos : 0 < c_s)
    (hcs_n : c_s ≤ (n : ℝ) ^ 2 / (N : ℝ) ^ 2) (hcs_Np : c_s ≤ (N_p : ℝ) / (N : ℝ) ^ 2)
    (hLx : Real.log (K * n ^ 2 + K * N_p : ℝ) ≤ L_x)
    (hm0_lb : 1000000 * (8 * c_s ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν) *
      (totalRank r_k : ℝ) * L_x ≤ (m₀ : ℝ))
    {Mat : LiftedMatrix K n N_p} {a : ℝ} (ha : 0 ≤ a)
    (hu_le : Real.sqrt (L_x / ((m₀ : ℝ) / (N : ℝ) ^ 2)) * wTwoNorm φ (fun _ ↦ 1) Mat +
        (L_x / ((m₀ : ℝ) / (N : ℝ) ^ 2)) * wInfNorm φ (fun _ ↦ 1) Mat ≤
      a * (Real.sqrt (L_x / ((m₀ : ℝ) / (N : ℝ) ^ 2)) * Real.sqrt (totalRank r_k : ℝ) +
        (L_x / ((m₀ : ℝ) / (N : ℝ) ^ 2)) * ((totalRank r_k : ℝ) *
          Real.sqrt ((8 * c_s ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν) / (N : ℝ) ^ 2)))) :
    let B_1 := 4 * Real.sqrt ((M * (N : ℝ) ^ 2) / (K * N_p * n ^ 2 : ℝ))
    32 * B_1 * (Real.sqrt ((N : ℝ) ^ 2 * Real.log (K * n ^ 2 + K * N_p : ℝ) / (m₀ : ℝ)) *
      wTwoNorm φ (fun _ ↦ 1) Mat + ((N : ℝ) ^ 2 * Real.log (K * n ^ 2 + K * N_p : ℝ) /
      (m₀ : ℝ)) * wInfNorm φ (fun _ ↦ 1) Mat) ≤ a * (1 / 10) := by
  intro B_1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hNp_pos : (0 : ℝ) < (N_p : ℝ) := by exact_mod_cast (by omega : 0 < N_p)
  have hm0_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast (by omega : 0 < m₀)
  set μ := 8 * c_s ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν
  set r := (totalRank r_k : ℝ)
  set q := (m₀ : ℝ) / (N : ℝ) ^ 2
  have hdim := two_mul_N_le_lifted_dim hA (by omega)
  have hD_ge : (4 : ℝ) ≤ (K * n ^ 2 + K * N_p : ℝ) := by exact_mod_cast (by omega)
  have hlogD_nn : 0 ≤ Real.log (K * n ^ 2 + K * N_p : ℝ) :=
    Real.log_nonneg (by linarith)
  have hLx_nn : 0 ≤ L_x := hlogD_nn.trans hLx
  have hν_ge1 : 1 ≤ ν := (one_le_K_inv_mul_nu_mul_totalRank hA hK hn hr_pos).2
  have hB1_le : B_1 ≤ 2 * Real.sqrt (μ / (N : ℝ) ^ 2) := by
    have hinv_n : (N : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤ c_s⁻¹ :=
      ((inv_div ((n : ℝ) ^ 2) ((N : ℝ) ^ 2)).symm).trans_le (inv_anti₀ hcs_pos hcs_n)
    have hinv_Np : (N : ℝ) ^ 2 / (N_p : ℝ) ≤ c_s⁻¹ :=
      ((inv_div ((N_p : ℝ)) ((N : ℝ) ^ 2)).symm).trans_le (inv_anti₀ hcs_pos hcs_Np)
    have hsq_le : 16 * ((M * (N : ℝ) ^ 2) / (K * N_p * n ^ 2 : ℝ)) ≤ 4 * (μ / (N : ℝ) ^ 2) := by
      have hid : 16 * ((M * (N : ℝ) ^ 2) / (K * N_p * n ^ 2 : ℝ)) =
          16 * (M * (K : ℝ)⁻¹ * ((N : ℝ) ^ 2 / (N_p : ℝ)) *
            ((N : ℝ) ^ 2 / (n : ℝ) ^ 2)) / (N : ℝ) ^ 2 := by
        field_simp [hN_pos.ne', hK_pos.ne', hn_pos.ne', hNp_pos.ne']
      rw [hid]
      have hmul : M * (K : ℝ)⁻¹ * ((N : ℝ) ^ 2 / (N_p : ℝ)) * ((N : ℝ) ^ 2 / (n : ℝ) ^ 2) ≤
          M * (K : ℝ)⁻¹ * c_s⁻¹ * c_s⁻¹ * ν := by
        have h1 : M * (K : ℝ)⁻¹ * ((N : ℝ) ^ 2 / (N_p : ℝ)) * ((N : ℝ) ^ 2 / (n : ℝ) ^ 2) ≤
            M * (K : ℝ)⁻¹ * c_s⁻¹ * c_s⁻¹ := by
          have := hA.M_pos.le; gcongr
        exact h1.trans (le_mul_of_one_le_right (by have := hA.M_pos.le; positivity) hν_ge1)
      have hμ_eq : c_s⁻¹ * c_s⁻¹ = c_s ^ (-2 : ℤ) := by
        rw [_root_.zpow_neg, zpow_two, ← mul_inv]
      calc 16 * (M * (K : ℝ)⁻¹ * ((N : ℝ) ^ 2 / (N_p : ℝ)) *
              ((N : ℝ) ^ 2 / (n : ℝ) ^ 2)) / (N : ℝ) ^ 2
          ≤ 16 * (M * (K : ℝ)⁻¹ * c_s⁻¹ * c_s⁻¹ * ν) / (N : ℝ) ^ 2 := by gcongr
        _ = 2 * (μ / (N : ℝ) ^ 2) := by dsimp [μ]; rw [← hμ_eq]; ring
        _ ≤ 4 * (μ / (N : ℝ) ^ 2) := by
            have := hA.M_pos.le; have := hA.ν_pos.le
            nlinarith [show 0 ≤ μ / (N : ℝ) ^ 2 by positivity]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by have := hA.M_pos.le; positivity),
      Real.sq_sqrt (by have := hA.M_pos.le; have := hA.ν_pos.le; positivity)]
    norm_num; exact hsq_le
  have hlog_step : Real.sqrt ((N : ℝ) ^ 2 * Real.log (K * n ^ 2 + K * N_p : ℝ) / (m₀ : ℝ)) *
      wTwoNorm φ (fun _ ↦ 1) Mat + ((N : ℝ) ^ 2 * Real.log (K * n ^ 2 + K * N_p : ℝ) /
      (m₀ : ℝ)) * wInfNorm φ (fun _ ↦ 1) Mat ≤
      a * (Real.sqrt (L_x / q) * Real.sqrt r + (L_x / q) * (r * Real.sqrt (μ / (N : ℝ) ^ 2))) := by
    have hq_eq : L_x / q = (N : ℝ) ^ 2 * L_x / (m₀ : ℝ) := by dsimp [q]; field_simp
    have h2 : Real.sqrt ((N : ℝ) ^ 2 * Real.log (K * n ^ 2 + K * N_p : ℝ) / (m₀ : ℝ)) ≤
        Real.sqrt (L_x / q) := by
      rw [hq_eq]; exact Real.sqrt_le_sqrt (by gcongr)
    have hinf : (N : ℝ) ^ 2 * Real.log (K * n ^ 2 + K * N_p : ℝ) / (m₀ : ℝ) ≤ L_x / q := by
      rw [hq_eq]; gcongr
    have := wTwoNorm_nonneg φ (fun _ ↦ (1 : ℝ)) Mat
    have := wInfNorm_nonneg φ (fun _ ↦ zero_le_one) Mat
    exact (add_le_add (mul_le_mul_of_nonneg_right h2 (by assumption))
      (mul_le_mul_of_nonneg_right hinf (by assumption))).trans hu_le
  have hcancel : Real.sqrt (μ / (N : ℝ) ^ 2) *
      (Real.sqrt (L_x / q) * Real.sqrt r + (L_x / q) * (r * Real.sqrt (μ / (N : ℝ) ^ 2))) =
      Real.sqrt (μ * r * L_x / (m₀ : ℝ)) + μ * r * L_x / (m₀ : ℝ) := by
    have hμ_nn : 0 ≤ μ := by have := hA.M_pos.le; have := hA.ν_pos.le; positivity
    have hr_nn : 0 ≤ r := Nat.cast_nonneg _
    have hq_eq : L_x / q = (N : ℝ) ^ 2 * L_x / (m₀ : ℝ) := by dsimp [q]; field_simp
    have ht1 : Real.sqrt (μ / (N : ℝ) ^ 2) * Real.sqrt (L_x / q) * Real.sqrt r =
        Real.sqrt (μ * r * L_x / (m₀ : ℝ)) := by
      rw [hq_eq, ← Real.sqrt_mul (div_nonneg hμ_nn (sq_nonneg _)),
        ← Real.sqrt_mul (mul_nonneg (div_nonneg hμ_nn (sq_nonneg _)) (by positivity))]
      congr 1; field_simp [hN_pos.ne']
    have ht2 : Real.sqrt (μ / (N : ℝ) ^ 2) * ((L_x / q) * (r * Real.sqrt (μ / (N : ℝ) ^ 2))) =
        μ * r * L_x / (m₀ : ℝ) := by
      rw [hq_eq, show Real.sqrt (μ / (N : ℝ) ^ 2) * (((N : ℝ) ^ 2 * L_x / (m₀ : ℝ)) *
          (r * Real.sqrt (μ / (N : ℝ) ^ 2))) =
          (Real.sqrt (μ / (N : ℝ) ^ 2) * Real.sqrt (μ / (N : ℝ) ^ 2)) *
            ((N : ℝ) ^ 2 * L_x / (m₀ : ℝ)) * r by ring,
        Real.mul_self_sqrt (div_nonneg hμ_nn (sq_nonneg _))]
      field_simp [hN_pos.ne']
    linarith [show Real.sqrt (μ / (N : ℝ) ^ 2) * (Real.sqrt (L_x / q) * Real.sqrt r +
        (L_x / q) * (r * Real.sqrt (μ / (N : ℝ) ^ 2))) =
      Real.sqrt (μ / (N : ℝ) ^ 2) * Real.sqrt (L_x / q) * Real.sqrt r +
        Real.sqrt (μ / (N : ℝ) ^ 2) * ((L_x / q) * (r * Real.sqrt (μ / (N : ℝ) ^ 2))) by ring]
  have hκ_le : μ * r * L_x / (m₀ : ℝ) ≤ 1 / 1000000 :=
    (div_le_iff₀ hm0_pos).mpr (by dsimp only [μ, r] at hm0_lb ⊢; linarith)
  have hsqrt_κ : Real.sqrt (μ * r * L_x / (m₀ : ℝ)) ≤ 1 / 1000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 1000)]
    exact Real.sqrt_le_sqrt (hκ_le.trans_eq (by norm_num))
  have hB1_nn : 0 ≤ B_1 := by positivity
  have hstep_nn : 0 ≤ Real.sqrt ((N : ℝ) ^ 2 * Real.log (K * n ^ 2 + K * N_p : ℝ) / (m₀ : ℝ)) *
      wTwoNorm φ (fun _ ↦ 1) Mat + ((N : ℝ) ^ 2 * Real.log (K * n ^ 2 + K * N_p : ℝ) /
      (m₀ : ℝ)) * wInfNorm φ (fun _ ↦ 1) Mat :=
    add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (wTwoNorm_nonneg _ _ _))
      (mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) hlogD_nn) hm0_pos.le)
        (wInfNorm_nonneg _ (fun _ ↦ zero_le_one) _))
  calc 32 * B_1 * (Real.sqrt ((N : ℝ) ^ 2 * Real.log (K * n ^ 2 + K * N_p : ℝ) / (m₀ : ℝ)) *
          wTwoNorm φ (fun _ ↦ 1) Mat + ((N : ℝ) ^ 2 * Real.log (K * n ^ 2 + K * N_p : ℝ) /
          (m₀ : ℝ)) * wInfNorm φ (fun _ ↦ 1) Mat)
      ≤ 32 * (2 * Real.sqrt (μ / (N : ℝ) ^ 2)) *
          (a * (Real.sqrt (L_x / q) * Real.sqrt r +
            (L_x / q) * (r * Real.sqrt (μ / (N : ℝ) ^ 2)))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hB1_le (by norm_num)) hlog_step hstep_nn
          (by positivity)
    _ = 64 * a * (Real.sqrt (μ / (N : ℝ) ^ 2) * (Real.sqrt (L_x / q) * Real.sqrt r +
          (L_x / q) * (r * Real.sqrt (μ / (N : ℝ) ^ 2)))) := by ring
    _ = 64 * a * (Real.sqrt (μ * r * L_x / (m₀ : ℝ)) + μ * r * L_x / (m₀ : ℝ)) := by rw [hcancel]
    _ ≤ 64 * a * (1 / 1000 + 1 / 1000000) := by gcongr
    _ ≤ a * (1 / 10) := by nlinarith

private lemma sequential_good_event_probReal_ge
    {L m₀ : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob]
    {α : Type*} [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {X : Fin L → Fin m₀ → Ω → α}
    (hX_ind : iIndepFun (fun p : Fin L × Fin m₀ ↦ X p.1 p.2) μ_prob)
    (hX_meas : ∀ i j, Measurable (X i j))
    (GoodStep : (k : ℕ) → (Fin k → (Fin m₀ → α)) → (Fin m₀ → α) → Prop)
    {p_fail : ℝ} (hp_nn : 0 ≤ p_fail)
    (hstep : ∀ (k : ℕ) (hk : k < L) (h : Fin k → (Fin m₀ → α)),
      (∀ t : Fin k, GoodStep t.1 (fun i ↦ h ⟨i.1, i.2.trans t.isLt⟩) (h t)) →
      1 - p_fail ≤ μ_prob.real {ω | GoodStep k h (fun j ↦ X ⟨k, hk⟩ j ω)})
    (k : ℕ) (hk : k ≤ L) :
    1 - (k : ℝ) * p_fail ≤ μ_prob.real {ω | ∀ t : Fin k,
      GoodStep t.1 (fun i j ↦ X ⟨i.1, (i.2.trans t.isLt).trans_le hk⟩ j ω)
        (fun j ↦ X ⟨t.1, t.isLt.trans_le hk⟩ j ω)} := by
  classical
  have := Fintype.ofFinite α
  let hist (s : ℕ) (hs : s ≤ L) (ω : Ω) : Fin s → (Fin m₀ → α) :=
    fun i j ↦ X ⟨i.1, i.2.trans_le hs⟩ j ω
  let GoodPrefix : (s : ℕ) → (Fin s → (Fin m₀ → α)) → Prop :=
    fun s h ↦ ∀ t : Fin s, GoodStep t.1 (fun i ↦ h ⟨i.1, i.2.trans t.isLt⟩) (h t)
  change 1 - (k : ℝ) * p_fail ≤ μ_prob.real {ω | GoodPrefix k (hist k hk ω)}
  induction k with
  | zero =>
    have huniv : {ω : Ω | GoodPrefix 0 (hist 0 hk ω)} = Set.univ := by
      ext ω; simp [GoodPrefix]
    rw [huniv, probReal_univ, Nat.cast_zero, zero_mul, sub_zero]
  | succ k ih =>
    have hk_le : k ≤ L := Nat.le_of_lt hk
    have hk_lt : k < L := hk
    have ih' := ih hk_le
    let E_prev : Set Ω := {ω | GoodPrefix k (hist k hk_le ω)}
    let E_curr : Set Ω := {ω | GoodPrefix (k + 1) (hist (k + 1) hk ω)}
    have hE_prev_meas : MeasurableSet E_prev := by
      have hmeas_hist : Measurable (hist k hk_le) :=
        Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
          hX_meas ⟨i.1, i.2.trans_le hk_le⟩ j
      exact measurableSet_preimage hmeas_hist
        (Set.Finite.measurableSet (Set.toFinite {h : Fin k → (Fin m₀ → α) | GoodPrefix k h}))
    have hE_curr_meas : MeasurableSet E_curr := by
      have hmeas_hist : Measurable (hist (k + 1) hk) :=
        Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
          hX_meas ⟨i.1, i.2.trans_le hk⟩ j
      exact measurableSet_preimage hmeas_hist
        (Set.Finite.measurableSet
          (Set.toFinite {h : Fin (k + 1) → (Fin m₀ → α) | GoodPrefix (k + 1) h}))
    have hsub : E_curr ⊆ E_prev := fun ω hω t ↦ by
      simpa only [hist, Fin.val_castSucc] using hω t.castSucc
    let S_k : Finset (Fin L × Fin m₀) := Finset.univ.filter fun p ↦ p.1.1 < k
    let T_k : Finset (Fin L × Fin m₀) := Finset.univ.filter fun p ↦ p.1.1 = k
    have hST_disj : Disjoint S_k T_k := Finset.disjoint_left.mpr fun p hpS hpT ↦ by
      simp only [S_k, T_k, Finset.mem_filter, Finset.mem_univ, true_and] at hpS hpT; omega
    have hind_fin := hX_ind.indepFun_finset S_k T_k hST_disj (fun p ↦ hX_meas p.1 p.2)
    let projHist : (S_k → α) → (Fin k → (Fin m₀ → α)) := fun f i j ↦
      f ⟨(⟨i.1, i.2.trans_le hk_le⟩, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩⟩
    let projStep : (T_k → α) → (Fin m₀ → α) := fun g j ↦
      g ⟨(⟨k, hk_lt⟩, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hind_step : IndepFun (hist k hk_le) (fun ω j ↦ X ⟨k, hk_lt⟩ j ω) μ_prob :=
      hind_fin.comp (measurable_of_finite projHist) (measurable_of_finite projStep)
    have hind_meas := indepFun_iff_measure_inter_preimage_eq_mul.mp hind_step
    let H_good : Finset (Fin k → (Fin m₀ → α)) := Finset.univ.filter (GoodPrefix k)
    let BadStep (h : Fin k → (Fin m₀ → α)) : Set (Fin m₀ → α) := {b | ¬ GoodStep k h b}
    have hdiff_eq : E_prev \ E_curr = ⋃ h ∈ H_good,
        ((hist k hk_le) ⁻¹' {h} ∩ (fun ω j ↦ X ⟨k, hk_lt⟩ j ω) ⁻¹' (BadStep h)) := by
      ext ω
      simp only [Set.mem_sdiff, E_prev, E_curr, Set.mem_ofPred_eq, Set.mem_iUnion,
        Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, H_good, Finset.mem_filter,
        Finset.mem_univ, true_and, BadStep]
      constructor
      · rintro ⟨hgp, hnot⟩
        refine ⟨hist k hk_le ω, hgp, rfl, fun hgs ↦ hnot fun t ↦ ?_⟩
        refine Fin.lastCases ?_ ?_ t
        · simpa only [hist, Fin.val_last] using hgs
        · intro t'; simpa only [hist, Fin.val_castSucc] using hgp t'
      · rintro ⟨h, hgp, rfl, hnot⟩
        refine ⟨hgp, fun hall ↦ hnot ?_⟩
        simpa only [hist, Fin.val_last] using hall (Fin.last k)
    have hterm_le (h : Fin k → (Fin m₀ → α)) (hh : h ∈ H_good) :
        μ_prob.real ((hist k hk_le) ⁻¹' {h} ∩ (fun ω j ↦ X ⟨k, hk_lt⟩ j ω) ⁻¹' (BadStep h)) ≤
          μ_prob.real ((hist k hk_le) ⁻¹' {h}) * p_fail := by
      have hm1 : MeasurableSet ({h} : Set (Fin k → (Fin m₀ → α))) :=
        Set.Finite.measurableSet (Set.toFinite _)
      have hm2 : MeasurableSet (BadStep h) := Set.Finite.measurableSet (Set.toFinite _)
      have heq := hind_meas {h} (BadStep h) hm1 hm2
      have hreal_eq : μ_prob.real ((hist k hk_le) ⁻¹' {h} ∩
          (fun ω j ↦ X ⟨k, hk_lt⟩ j ω) ⁻¹' (BadStep h)) =
          μ_prob.real ((hist k hk_le) ⁻¹' {h}) *
            μ_prob.real ((fun ω j ↦ X ⟨k, hk_lt⟩ j ω) ⁻¹' (BadStep h)) := by
        simp only [Measure.real, heq, ENNReal.toReal_mul]
      have hbad_le : μ_prob.real ((fun ω j ↦ X ⟨k, hk_lt⟩ j ω) ⁻¹' (BadStep h)) ≤ p_fail := by
        have hstep_h := hstep k hk_lt h (Finset.mem_filter.mp hh).2
        have hm_step : MeasurableSet {ω | GoodStep k h (fun j ↦ X ⟨k, hk_lt⟩ j ω)} := by
          have hmeas_s : Measurable (fun ω j ↦ X ⟨k, hk_lt⟩ j ω) :=
            Measurable.of_eval fun j ↦ hX_meas ⟨k, hk_lt⟩ j
          exact measurableSet_preimage hmeas_s
            (Set.Finite.measurableSet (Set.toFinite {b : Fin m₀ → α | GoodStep k h b}))
        have hcompl : ((fun ω j ↦ X ⟨k, hk_lt⟩ j ω) ⁻¹' (BadStep h)) =
            {ω | GoodStep k h (fun j ↦ X ⟨k, hk_lt⟩ j ω)}ᶜ := by
          ext ω; simp [BadStep]
        rw [hcompl, measureReal_compl hm_step, probReal_univ]
        linarith
      rw [hreal_eq]
      exact mul_le_mul_of_nonneg_left hbad_le measureReal_nonneg
    have hsum_hist : ∑ h ∈ H_good, μ_prob.real ((hist k hk_le) ⁻¹' {h}) ≤ 1 := by
      have hdisj : (H_good : Set (Fin k → (Fin m₀ → α))).PairwiseDisjoint
          fun h ↦ (hist k hk_le) ⁻¹' {h} := fun h₁ _ h₂ _ hne ↦
        Set.disjoint_left.mpr fun ω hω1 hω2 ↦ hne (hω1.symm.trans hω2)
      have hm_h : ∀ h ∈ H_good, MeasurableSet ((hist k hk_le) ⁻¹' {h}) := fun h _ ↦ by
        have hmeas_hist : Measurable (hist k hk_le) :=
          Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
            hX_meas ⟨i.1, i.2.trans_le hk_le⟩ j
        exact measurableSet_preimage hmeas_hist (Set.Finite.measurableSet (Set.toFinite _))
      have hunion : μ_prob (⋃ h ∈ H_good, (hist k hk_le) ⁻¹' {h}) =
          ∑ h ∈ H_good, μ_prob ((hist k hk_le) ⁻¹' {h}) :=
        measure_biUnion_finset hdisj fun h hh ↦ hm_h h hh
      have hreal_sum : μ_prob.real (⋃ h ∈ H_good, (hist k hk_le) ⁻¹' {h}) =
          ∑ h ∈ H_good, μ_prob.real ((hist k hk_le) ⁻¹' {h}) := by
        simp only [Measure.real, hunion, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μ_prob _)]
      rw [← hreal_sum, ← probReal_univ (μ := μ_prob)]
      exact measureReal_mono (Set.subset_univ _)
    have hdiff_le : μ_prob.real (E_prev \ E_curr) ≤ p_fail := by
      rw [hdiff_eq]
      calc μ_prob.real (⋃ h ∈ H_good,
              ((hist k hk_le) ⁻¹' {h} ∩ (fun ω j ↦ X ⟨k, hk_lt⟩ j ω) ⁻¹' (BadStep h)))
          ≤ ∑ h ∈ H_good, μ_prob.real ((hist k hk_le) ⁻¹' {h} ∩
              (fun ω j ↦ X ⟨k, hk_lt⟩ j ω) ⁻¹' (BadStep h)) := measureReal_biUnion_finset_le _ _
        _ ≤ ∑ h ∈ H_good, μ_prob.real ((hist k hk_le) ⁻¹' {h}) * p_fail :=
            Finset.sum_le_sum hterm_le
        _ = (∑ h ∈ H_good, μ_prob.real ((hist k hk_le) ⁻¹' {h})) * p_fail :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * p_fail := mul_le_mul_of_nonneg_right hsum_hist hp_nn
        _ = p_fail := one_mul p_fail
    have hdiff_eq_sub : μ_prob.real (E_prev \ E_curr) = μ_prob.real E_prev - μ_prob.real E_curr :=
      measureReal_sdiff hsub hE_curr_meas (measure_ne_top μ_prob _)
    push_cast
    linarith [ih', hdiff_le, hdiff_eq_sub]

/-- Dual certificate construction with high probability via sequential finite-batch conditioning
(`template.tex:812-862`). -/
theorem dual_certificate_probReal_ge
    {N K n N_p m m₀ L : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω] {μ_prob : Measure Ω}
    {φ : PatchMap N K n N_p} {z_star : Image N} {r_k : Fin K → ℕ}
    {S : BlockCompactSVD φ z_star r_k} {M ν c_s L_x : ℝ} {Λ : Fin m → Ω → Pixel N}
    (hA : PatchInpaintingAssumptions φ z_star S M ν)
    (hN : 2 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n) (hNp : 1 ≤ N_p) (hm0 : 1 ≤ m₀) (hL : 1 ≤ L)
    (hr_pos : 0 < totalRank r_k) (hcs_pos : 0 < c_s) (hcs_le : c_s ≤ 1)
    (hcs_n : c_s ≤ (n : ℝ) ^ 2 / (N : ℝ) ^ 2) (hcs_Np : c_s ≤ (N_p : ℝ) / (N : ℝ) ^ 2)
    (hLx : Real.log (K * n ^ 2 + K * N_p : ℝ) ≤ L_x)
    (hm0_lb : 1000000 * (8 * c_s ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν) *
      (totalRank r_k : ℝ) * L_x ≤ (m₀ : ℝ))
    (hL_exp : (1 / (2 * Real.exp 1)) ^ L * Real.sqrt (totalRank r_k : ℝ) < 1 / (2 * (N : ℝ) ^ 4))
    (split : Fin L × Fin m₀ → Fin m) (hsplit : Function.Injective split)
    (hΛ_ind : iIndepFun Λ μ_prob) (hΛ_unif : ∀ idx : Fin m, IsUniformFintype (Λ idx) μ_prob) :
    let q := (m₀ : ℝ) / (N : ℝ) ^ 2
    let Y := fun ω ↦ golfingCert φ S q (fun i j ↦ Λ (split (i, j)) ω)
    1 - (L : ℝ) * (2 * (N : ℝ) ^ (-10 : ℤ) + 2 * (K * n ^ 2 + K * N_p : ℝ) ^ (-10 : ℤ)) ≤
      μ_prob.real {ω |
        projB φ (Y ω) - distinctSampleOpB φ (fun idx ↦ Λ idx ω) (Y ω) = 0 ∧
        specNorm (tangentProjCompl S (Y ω)) ≤ 1 / 2 ∧
        frobNorm (S.U * S.Vᵀ - tangentProj S (Y ω)) < 1 / (2 * (N : ℝ) ^ 4)} := by
  intro q Y
  have _ : IsProbabilityMeasure μ_prob :=
    (hΛ_unif (split (⟨0, hL⟩, ⟨0, hm0⟩))).isProbabilityMeasure
  set μ := 8 * c_s ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν
  set r := (totalRank r_k : ℝ)
  set D := (K * n ^ 2 + K * N_p : ℝ)
  have hD_pos : 0 < D := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_le_D : Real.log (N : ℝ) ≤ Real.log D := by
    have hdim := two_mul_N_le_lifted_dim hA (by omega)
    exact Real.log_le_log hN_pos (by
      dsimp only [D]; exact_mod_cast (by omega : N ≤ K * n ^ 2 + K * N_p))
  have hlogN_le_Lx : Real.log (N : ℝ) ≤ L_x := hlogN_le_D.trans hLx
  have hX_ind : iIndepFun (fun p : Fin L × Fin m₀ ↦ Λ (split p)) μ_prob :=
    hΛ_ind.precomp hsplit
  have hX_unif : ∀ i j, IsUniformFintype (fun ω ↦ Λ (split (i, j)) ω) μ_prob :=
    fun i j ↦ hΛ_unif (split (i, j))
  have hX_meas : ∀ i j, Measurable (fun ω ↦ Λ (split (i, j)) ω) :=
    fun i j ↦ (hX_unif i j).measurable_of_discrete
  let F_hist (s : ℕ) (h : Fin s → (Fin m₀ → Pixel N)) : LiftedMatrix K n N_p :=
    golfingF φ S q (fun i : Fin L ↦ if hi : i.1 < s then h ⟨i.1, hi⟩ else fun _ ↦ (0, 0)) s
  have hF_hist_eq (s : ℕ) (hs : s ≤ L) (h : Fin s → (Fin m₀ → Pixel N))
      (Λ_step : Fin L → Fin m₀ → Pixel N)
      (hagree : ∀ i : Fin s, Λ_step ⟨i.1, i.2.trans_le hs⟩ = h i) :
      ∀ t ≤ s, golfingF φ S q Λ_step t =
        golfingF φ S q
          (fun i : Fin L ↦ if hi : i.1 < s then h ⟨i.1, hi⟩ else fun _ ↦ (0, 0)) t := by
    intro t ht
    induction t with
    | zero => rw [golfingF_zero, golfingF_zero]
    | succ t ih =>
      have ht_lt_s : t < s := ht
      have ht_lt_L : t < L := ht_lt_s.trans_le hs
      rw [golfingF_succ_of_lt φ S q Λ_step ht_lt_L, golfingF_succ_of_lt φ S q _ ht_lt_L,
        ih (Nat.le_of_lt ht_lt_s)]
      simp only [ht_lt_s, ↓reduceDIte, ← hagree ⟨t, ht_lt_s⟩]
  let B_1 := 4 * Real.sqrt ((M * (N : ℝ) ^ 2) / (K * N_p * n ^ 2 : ℝ))
  let specBnd (Mat : LiftedMatrix K n N_p) :=
    32 * B_1 * (Real.sqrt ((N : ℝ) ^ 2 * Real.log D / (m₀ : ℝ)) * wTwoNorm φ (fun _ ↦ 1) Mat +
      ((N : ℝ) ^ 2 * Real.log D / (m₀ : ℝ)) * wInfNorm φ (fun _ ↦ 1) Mat)
  let GoodStep (k : ℕ) (h : Fin k → (Fin m₀ → Pixel N)) (b : Fin m₀ → Pixel N) : Prop :=
    let Mat := F_hist k h
    let F_next := tangentProj S (projB φ Mat - q⁻¹ • sampleOpB φ b Mat)
    (Real.sqrt (L_x / q) * wTwoNorm φ (fun _ ↦ 1) F_next +
      (L_x / q) * wInfNorm φ (fun _ ↦ 1) F_next ≤
      (1 / 2) * (Real.sqrt (L_x / q) * wTwoNorm φ (fun _ ↦ 1) Mat +
        (L_x / q) * wInfNorm φ (fun _ ↦ 1) Mat)) ∧
    (specNorm (q⁻¹ • sampleOpB φ b Mat - projB φ Mat) ≤ specBnd Mat) ∧
    (∀ H : LiftedMatrix K n N_p, frobNorm (tangentProj S (q⁻¹ • sampleOpB φ b (tangentProj S H) -
      projB φ (tangentProj S H))) ≤ (1 / (2 * Real.exp 1)) * frobNorm H ∧
      |frobInner H (tangentProj S (q⁻¹ • sampleOpB φ b (tangentProj S H) -
        projB φ (tangentProj S H)))| ≤ (1 / (2 * Real.exp 1)) * frobNorm H ^ 2)
  set p_fail := 2 * (N : ℝ) ^ (-10 : ℤ) + 2 * D ^ (-10 : ℤ)
  have hp_nn : 0 ≤ p_fail := by positivity
  have hstep_prob : ∀ (k : ℕ) (hk : k < L) (h : Fin k → (Fin m₀ → Pixel N)),
      (∀ t : Fin k, GoodStep t.1 (fun i ↦ h ⟨i.1, i.2.trans t.isLt⟩) (h t)) →
      1 - p_fail ≤ μ_prob.real {ω | GoodStep k h (fun j ↦ Λ (split (⟨k, hk⟩, j)) ω)} := by
    intro k hk h _
    let Mat := F_hist k h
    let Λ_k : Fin m₀ → Ω → Pixel N := fun j ω ↦ Λ (split (⟨k, hk⟩, j)) ω
    have hΛk_ind : iIndepFun Λ_k μ_prob :=
      hΛ_ind.precomp fun j₁ j₂ heq ↦ (Prod.mk.inj (hsplit heq)).2
    have hΛk_unif : ∀ j : Fin m₀, IsUniformFintype (Λ_k j) μ_prob :=
      fun j ↦ hΛ_unif (split (⟨k, hk⟩, j))
    have hc1 := golfingStep_uNorm_contraction hA hN hK hn hNp hm0 hcs_pos hcs_le hcs_n hcs_Np
      hlogN_le_Lx hm0_lb hΛk_ind hΛk_unif Mat
    have hc2 : 1 - D ^ (-10 : ℤ) ≤
        μ_prob.real {ω | specNorm (q⁻¹ • sampleOpB φ (fun j ↦ Λ_k j ω) Mat - projB φ Mat) ≤
          specBnd Mat} := by
      simpa only [q, inv_div, D, specBnd, B_1, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using
        probReal_specNorm_sampleOpB_diff_le_unweighted hA (by omega) hK hn hNp hm0
          hΛk_ind hΛk_unif Mat
    have hε_pos : 0 < 1 / (2 * Real.exp 1) := div_pos one_pos (mul_pos two_pos (Real.exp_pos 1))
    have hε_le : 1 / (2 * Real.exp 1) ≤ 1 := by
      rw [div_le_one (mul_pos two_pos (Real.exp_pos 1))]
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have hexp_lt : Real.exp 1 < 3 := by
      have hneg : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
      have hpos : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
        rw [show (1 / 6 : ℝ) = -(-(1 / 6 : ℝ)) by ring, Real.exp_neg]
        exact (inv_anti₀ (by norm_num) hneg).trans_eq (by norm_num)
      calc Real.exp 1 = (Real.exp (1 / 6 : ℝ)) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (6 / 5 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos _).le hpos 6
        _ < 3 := by norm_num
    have hm0_op : (48 / (1 / (2 * Real.exp 1)) ^ 2) * μ * r * Real.log D ≤ (m₀ : ℝ) := by
      have h48_le : 48 / (1 / (2 * Real.exp 1)) ^ 2 ≤ 1000000 := by
        rw [one_div, inv_pow, div_inv_eq_mul]
        have h1 : (2 * Real.exp 1) ^ 2 ≤ (6 : ℝ) ^ 2 := by nlinarith [Real.exp_pos 1]
        linarith
      have hnonneg : 0 ≤ μ * r * Real.log D := by
        have := hA.M_pos.le; have := hA.ν_pos.le
        have := Real.log_nonneg (show 1 ≤ D by
          have := two_mul_N_le_lifted_dim hA (by omega); dsimp only [D]; exact_mod_cast (by omega))
        positivity
      calc (48 / (1 / (2 * Real.exp 1)) ^ 2) * μ * r * Real.log D
          = (48 / (1 / (2 * Real.exp 1)) ^ 2) * (μ * r * Real.log D) := by ring
        _ ≤ 1000000 * (μ * r * L_x) := mul_le_mul h48_le (mul_le_mul_of_nonneg_left hLx
            (by have := hA.M_pos.le; have := hA.ν_pos.le; positivity)) hnonneg (by norm_num)
        _ ≤ (m₀ : ℝ) := by dsimp only [μ, r] at hm0_lb ⊢; linarith
    have hc3 := probReal_sampleOpB_tangentProj_norm_ge_le hA hN hK hn hNp hm0 hcs_pos hcs_le
      hcs_n hcs_Np hε_pos hε_le hm0_op hΛk_ind hΛk_unif
    have hm1 : MeasurableSet {ω | Real.sqrt (L_x / q) * wTwoNorm φ (fun _ ↦ 1) (tangentProj S
        (projB φ Mat - q⁻¹ • sampleOpB φ (fun j ↦ Λ_k j ω) Mat)) +
        (L_x / q) * wInfNorm φ (fun _ ↦ 1) (tangentProj S (projB φ Mat -
        q⁻¹ • sampleOpB φ (fun j ↦ Λ_k j ω) Mat)) ≤ (1 / 2) *
        (Real.sqrt (L_x / q) * wTwoNorm φ (fun _ ↦ 1) Mat +
        (L_x / q) * wInfNorm φ (fun _ ↦ 1) Mat)} :=
      measurableSet_of_pixel_batch hΛk_unif fun b ↦
        Real.sqrt (L_x / q) * wTwoNorm φ (fun _ ↦ 1) (tangentProj S
          (projB φ Mat - q⁻¹ • sampleOpB φ b Mat)) +
          (L_x / q) * wInfNorm φ (fun _ ↦ 1) (tangentProj S
            (projB φ Mat - q⁻¹ • sampleOpB φ b Mat)) ≤ (1 / 2) *
          (Real.sqrt (L_x / q) * wTwoNorm φ (fun _ ↦ 1) Mat +
            (L_x / q) * wInfNorm φ (fun _ ↦ 1) Mat)
    have hm2 : MeasurableSet {ω | specNorm (q⁻¹ • sampleOpB φ (fun j ↦ Λ_k j ω) Mat -
        projB φ Mat) ≤ specBnd Mat} :=
      measurableSet_of_pixel_batch hΛk_unif fun b ↦
        specNorm (q⁻¹ • sampleOpB φ b Mat - projB φ Mat) ≤ specBnd Mat
    have hm3 : MeasurableSet {ω | ∀ H : LiftedMatrix K n N_p,
        frobNorm (tangentProj S (q⁻¹ • sampleOpB φ (fun j ↦ Λ_k j ω) (tangentProj S H) -
          projB φ (tangentProj S H))) ≤ (1 / (2 * Real.exp 1)) * frobNorm H ∧
        |frobInner H (tangentProj S (q⁻¹ • sampleOpB φ (fun j ↦ Λ_k j ω) (tangentProj S H) -
          projB φ (tangentProj S H)))| ≤ (1 / (2 * Real.exp 1)) * frobNorm H ^ 2} :=
      measurableSet_of_pixel_batch hΛk_unif fun b ↦ ∀ H : LiftedMatrix K n N_p,
        frobNorm (tangentProj S (q⁻¹ • sampleOpB φ b (tangentProj S H) -
          projB φ (tangentProj S H))) ≤ (1 / (2 * Real.exp 1)) * frobNorm H ∧
        |frobInner H (tangentProj S (q⁻¹ • sampleOpB φ b (tangentProj S H) -
          projB φ (tangentProj S H)))| ≤ (1 / (2 * Real.exp 1)) * frobNorm H ^ 2
    have hc3' : 1 - D ^ (-10 : ℤ) ≤ μ_prob.real {ω | ∀ H : LiftedMatrix K n N_p,
        frobNorm (tangentProj S (q⁻¹ • sampleOpB φ (fun j ↦ Λ_k j ω) (tangentProj S H) -
          projB φ (tangentProj S H))) ≤ (1 / (2 * Real.exp 1)) * frobNorm H ∧
        |frobInner H (tangentProj S (q⁻¹ • sampleOpB φ (fun j ↦ Λ_k j ω) (tangentProj S H) -
          projB φ (tangentProj S H)))| ≤ (1 / (2 * Real.exp 1)) * frobNorm H ^ 2} := by
      simpa only [q, inv_div, D] using hc3
    have h12 := probReal_inter_ge_of_compl_le hc1 hc2 hm1 hm2
    have h123 := probReal_inter_ge_of_compl_le h12 hc3' (hm1.inter hm2) hm3
    refine (by linarith : 1 - p_fail ≤ 1 - (2 * (N : ℝ) ^ (-10 : ℤ) + D ^ (-10 : ℤ) +
      D ^ (-10 : ℤ))).trans (h123.trans (measureReal_mono fun ω hω ↦ ?_))
    rcases hω with ⟨⟨hω1, hω2⟩, hω3⟩
    exact ⟨hω1, hω2, hω3⟩
  have hseq := sequential_good_event_probReal_ge hX_ind hX_meas GoodStep hp_nn hstep_prob L le_rfl
  refine hseq.trans (measureReal_mono fun ω hω ↦ ?_)
  let Λ_step : Fin L → Fin m₀ → Pixel N := fun i j ↦ Λ (split (i, j)) ω
  have hcond1 : projB φ (Y ω) - distinctSampleOpB φ (fun idx ↦ Λ idx ω) (Y ω) = 0 :=
    projB_sub_distinctSampleOpB_golfingCert φ S q (fun idx ↦ Λ idx ω) Λ_step fun i j ↦
      Finset.mem_image.mpr ⟨split (i, j), Finset.mem_univ _, rfl⟩
  have h_uNorm (s : ℕ) (hs : s ≤ L) :
      Real.sqrt (L_x / q) * wTwoNorm φ (fun _ ↦ 1) (golfingF φ S q Λ_step s) +
        (L_x / q) * wInfNorm φ (fun _ ↦ 1) (golfingF φ S q Λ_step s) ≤
      (1 / 2 : ℝ) ^ s * (Real.sqrt (L_x / q) * Real.sqrt r +
        (L_x / q) * (r * Real.sqrt (μ / (N : ℝ) ^ 2))) := by
    induction s with
    | zero =>
      rw [pow_zero, one_mul, golfingF_zero]
      obtain ⟨hu2, huinf⟩ := uNorm_U_mul_V_transpose_le S hA (by omega) hK hn hNp hcs_pos hcs_le
        hcs_n hcs_Np
      have hLx_nn : 0 ≤ L_x := by
        have hdim := two_mul_N_le_lifted_dim hA (by omega)
        have hD1 : (1 : ℝ) ≤ D := by dsimp only [D]; norm_cast; omega
        exact (Real.log_nonneg hD1).trans hLx
      have hq_pos : 0 < q := by positivity
      gcongr
    | succ s ih =>
      have hs_lt : s < L := hs
      have ih' := ih (Nat.le_of_lt hs_lt)
      have hs_step := (hω ⟨s, hs_lt⟩).1
      dsimp only [GoodStep] at hs_step
      have hF_s : F_hist s (fun i j ↦ Λ (split (⟨i.1, i.2.trans hs_lt⟩, j)) ω) =
          golfingF φ S q Λ_step s :=
        (hF_hist_eq s (Nat.le_of_lt hs_lt) _ Λ_step (fun _ ↦ rfl) s le_rfl).symm
      rw [hF_s] at hs_step
      rw [golfingF_succ_of_lt φ S q Λ_step hs_lt, pow_succ', mul_assoc]
      exact hs_step.trans (mul_le_mul_of_nonneg_left ih' (by norm_num))
  have hcond2 : specNorm (tangentProjCompl S (Y ω)) ≤ 1 / 2 := by
    refine (specNorm_tangentProjCompl_golfingCert_le φ S q Λ_step).trans ?_
    have hstep_b (i : Fin L) :
        specNorm (q⁻¹ • sampleOpB φ (Λ_step i) (golfingF φ S q Λ_step i.1) -
          projB φ (golfingF φ S q Λ_step i.1)) ≤ (1 / 2 : ℝ) ^ i.1 * (1 / 10) := by
      have hi_step := (hω i).2.1
      have hF_i : F_hist i.1 (fun t j ↦ Λ (split (⟨t.1, t.2.trans i.isLt⟩, j)) ω) =
          golfingF φ S q Λ_step i.1 :=
        (hF_hist_eq i.1 (Nat.le_of_lt i.isLt) _ Λ_step (fun _ ↦ rfl) i.1 le_rfl).symm
      rw [hF_i] at hi_step
      exact hi_step.trans (specNorm_step_of_uNorm_le S hA hN hK hn hNp hm0 hr_pos hcs_pos
        hcs_n hcs_Np hLx hm0_lb (by positivity) (h_uNorm i.1 (Nat.le_of_lt i.isLt)))
    have hsum_geom : (∑ i : Fin L, (1 / 2 : ℝ) ^ i.1 * (1 / 10)) ≤ 1 / 2 := by
      rw [← Finset.sum_mul]
      have hgeom : (∑ i : Fin L, (1 / 2 : ℝ) ^ i.1) ≤ 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ (1 / 2 : ℝ) ^ k), geom_sum_eq (by norm_num)]
        rw [show ((1 / 2 : ℝ) ^ L - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ L by ring]
        linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ L by positivity]
      linarith
    exact (Finset.sum_le_sum fun i _ ↦ hstep_b i).trans hsum_geom
  have hcond3 : frobNorm (S.U * S.Vᵀ - tangentProj S (Y ω)) < 1 / (2 * (N : ℝ) ^ 4) := by
    rw [show Y ω = golfingCert φ S q Λ_step from rfl, U_mul_V_transpose_sub_tangentProj_golfingCert]
    have hstep_op : ∀ (i : Fin L) (H : LiftedMatrix K n N_p),
        frobNorm (tangentProj S (q⁻¹ • sampleOpB φ (Λ_step i) (tangentProj S H) -
          projB φ (tangentProj S H))) ≤ (1 / (2 * Real.exp 1)) * frobNorm H := fun i H ↦
      ((hω i).2.2 H).1
    exact (frobNorm_golfingF_le φ S q Λ_step (by positivity) hstep_op le_rfl).trans_lt hL_exp
  exact ⟨hcond1, hcond2, hcond3⟩

end

end

end Papers.arxiv_2309_01328
