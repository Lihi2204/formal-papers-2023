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

public import Papers.arxiv_2309_01328.DeterministicRecovery
public import PaperLib.Probability.RandomMatrix.Hermitization
public import PaperLib.Probability.Concentration.MatrixBernstein.VectorDilation
public import PaperLib.Probability.Concentration.Bennett

/-!
# Weighted Sampling Concentration Inequalities for Dual Certificates

Weighted concentration framework parameterized by positive weights `w : Pixel N → ℝ`,
establishing both the literal `b_ω`-weighted concentration bounds (Lemmas 3.6–3.8 of
`arXiv:2309.01328v1`, `template.tex:667-792`) and the sharp unweighted `w = 1` specializations.
-/

namespace Papers.arxiv_2309_01328

open Finset Matrix MeasureTheory PaperLib ProbabilityTheory
open scoped BigOperators ENNReal MatrixOrder Matrix.Norms.L2Operator

public section

noncomputable section

/-! ### 1. Weighted Sampling Norms -/

/-- Weighted $\ell_2$ sampling-basis norm `√(∑ ω, w ω ^ 2 * ⟨Mat, B_ω⟩ ^ 2)`. -/
def wTwoNorm {N K n N_p : ℕ} (φ : PatchMap N K n N_p) (w : Pixel N → ℝ)
    (Mat : LiftedMatrix K n N_p) : ℝ :=
  Real.sqrt (∑ ω : Pixel N, w ω ^ 2 * frobInner Mat (samplingBasis φ ω) ^ 2)

/-- Weighted $\ell_\infty$ sampling-basis norm `max_{ω} w ω * |⟨Mat, B_ω⟩|`. -/
def wInfNorm {N K n N_p : ℕ} [NeZero N] (φ : PatchMap N K n N_p) (w : Pixel N → ℝ)
    (Mat : LiftedMatrix K n N_p) : ℝ :=
  univ.sup' univ_nonempty fun ω : Pixel N ↦ w ω * |frobInner Mat (samplingBasis φ ω)|

lemma wTwoNorm_def {N K n N_p : ℕ} (φ : PatchMap N K n N_p) (w : Pixel N → ℝ)
    (Mat : LiftedMatrix K n N_p) : wTwoNorm φ w Mat = Real.sqrt
    (∑ ω : Pixel N, w ω ^ 2 * frobInner Mat (samplingBasis φ ω) ^ 2) := by unfold wTwoNorm; rfl

lemma wTwoNorm_nonneg {N K n N_p : ℕ} (φ : PatchMap N K n N_p) (w : Pixel N → ℝ)
    (Mat : LiftedMatrix K n N_p) : 0 ≤ wTwoNorm φ w Mat :=
  wTwoNorm_def φ w Mat ▸ Real.sqrt_nonneg _

lemma wTwoNorm_sq {N K n N_p : ℕ} (φ : PatchMap N K n N_p) (w : Pixel N → ℝ)
    (Mat : LiftedMatrix K n N_p) : wTwoNorm φ w Mat ^ 2 =
    ∑ ω : Pixel N, w ω ^ 2 * frobInner Mat (samplingBasis φ ω) ^ 2 :=
  wTwoNorm_def φ w Mat ▸ Real.sq_sqrt (sum_nonneg fun _ _ ↦ by positivity)

lemma wInfNorm_def {N K n N_p : ℕ} [NeZero N] (φ : PatchMap N K n N_p) (w : Pixel N → ℝ)
    (Mat : LiftedMatrix K n N_p) : wInfNorm φ w Mat = univ.sup' univ_nonempty fun ω : Pixel N ↦
    w ω * |frobInner Mat (samplingBasis φ ω)| := by unfold wInfNorm; rfl

lemma wInfNorm_nonneg {N K n N_p : ℕ} [NeZero N] (φ : PatchMap N K n N_p) {w : Pixel N → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (Mat : LiftedMatrix K n N_p) : 0 ≤ wInfNorm φ w Mat :=
  wInfNorm_def φ w Mat ▸ (mul_nonneg (hw 0) (abs_nonneg _)).trans
    (le_sup' (f := fun ω : Pixel N ↦ w ω * |frobInner Mat (samplingBasis φ ω)|) (mem_univ 0))

lemma le_wInfNorm {N K n N_p : ℕ} [NeZero N] (φ : PatchMap N K n N_p) (w : Pixel N → ℝ)
    (Mat : LiftedMatrix K n N_p) (ω : Pixel N) :
    w ω * |frobInner Mat (samplingBasis φ ω)| ≤ wInfNorm φ w Mat :=
  wInfNorm_def φ w Mat ▸ le_sup'
    (f := fun α : Pixel N ↦ w α * |frobInner Mat (samplingBasis φ α)|) (mem_univ ω)

lemma wTwoNorm_basisOpNorm_eq_bTwoNorm {N K n N_p : ℕ} (φ : PatchMap N K n N_p)
    (Mat : LiftedMatrix K n N_p) : wTwoNorm φ (basisOpNorm φ) Mat = bTwoNorm φ Mat := by
  rw [wTwoNorm_def, bTwoNorm_def]

lemma wInfNorm_basisOpNorm_eq_bInfNorm {N K n N_p : ℕ} [NeZero N] (φ : PatchMap N K n N_p)
    (Mat : LiftedMatrix K n N_p) : wInfNorm φ (basisOpNorm φ) Mat = bInfNorm φ Mat := by
  rw [wInfNorm_def, bInfNorm_def]

lemma wTwoNorm_one_eq_frobNorm_projB {N K n N_p : ℕ} (φ : PatchMap N K n N_p)
    (Mat : LiftedMatrix K n N_p) : wTwoNorm φ (fun _ ↦ 1) Mat = frobNorm (projB φ Mat) := by
  rw [wTwoNorm_def, show (∑ ω : Pixel N, (1 : ℝ) ^ 2 * frobInner Mat (samplingBasis φ ω) ^ 2) =
    frobNorm (projB φ Mat) ^ 2 by rw [frobNorm_projB_sq_eq_sum]; simp,
    Real.sqrt_sq (frobNorm_nonneg _)]

lemma wTwoNorm_one_le_frobNorm {N K n N_p : ℕ} (φ : PatchMap N K n N_p)
    (Mat : LiftedMatrix K n N_p) : wTwoNorm φ (fun _ ↦ 1) Mat ≤ frobNorm Mat := by
  rw [wTwoNorm_one_eq_frobNorm_projB]; refine le_of_sq_le_sq ?_ (frobNorm_nonneg _)
  rw [frobNorm_sq_eq_projB_add_projBCompl φ Mat]; exact le_add_of_nonneg_right (sq_nonneg _)

/-! ### 2. Private Algebraic, Measurability, and Norm Helpers -/

private lemma card_pixel_eq (N : ℕ) : (Fintype.card (Pixel N) : ℝ) = (N : ℝ) ^ 2 := by
  simp [Fintype.card_prod, Fintype.card_fin, sq]

private lemma tangentProj_sum {N K n N_p : ℕ} {φ : PatchMap N K n N_p} {z_star : Image N}
    {r_k : Fin K → ℕ} (S : BlockCompactSVD φ z_star r_k) {ι : Type*} (s : Finset ι)
    (f : ι → LiftedMatrix K n N_p) :
    tangentProj S (∑ i ∈ s, f i) = ∑ i ∈ s, tangentProj S (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tangentProj_def]
  | insert i t hi ih => rw [sum_insert hi, tangentProj_add, ih, sum_insert hi]

private lemma scaled_sampleOpB_sub_projB_eq {N K n N_p m₀ : ℕ} (hm0 : 1 ≤ m₀)
    (φ : PatchMap N K n N_p) (Λ_val : Fin m₀ → Pixel N) (Mat : LiftedMatrix K n N_p) :
    ((N : ℝ) ^ 2 / (m₀ : ℝ)) • sampleOpB φ Λ_val Mat - projB φ Mat = ∑ i : Fin m₀,
      (((N : ℝ) ^ 2 / (m₀ : ℝ)) • singleSampleOpB φ (Λ_val i) Mat - (m₀ : ℝ)⁻¹ • projB φ Mat) := by
  rw [sampleOpB_def, smul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
    one_smul]

private lemma singleSampleOpB_eq_zero_of_wInfNorm_zero {N K n N_p : ℕ} [NeZero N]
    {φ : PatchMap N K n N_p} {w : Pixel N → ℝ} {Mat : LiftedMatrix K n N_p}
    (hw_nn : ∀ ω, 0 ≤ w ω) (hwinf : wInfNorm φ w Mat = 0)
    (hw0 : ∀ ω, w ω = 0 → samplingBasis φ ω = 0) (ω : Pixel N) :
    singleSampleOpB φ ω Mat = 0 := by
  rcases mul_eq_zero.mp (le_antisymm ((le_wInfNorm φ w Mat ω).trans hwinf.le)
    (mul_nonneg (hw_nn ω) (abs_nonneg _))) with h1 | h2
  · rw [singleSampleOpB_def, hw0 ω h1, frobInner_zero_right, zero_smul]
  · rw [singleSampleOpB_def, abs_eq_zero.mp h2, zero_smul]

private lemma sampleOpB_sub_projB_eq_zero_of_degenerate {N K n N_p m₀ : ℕ} [NeZero N]
    {φ : PatchMap N K n N_p} {w : Pixel N → ℝ} {B_w : ℝ} (hw_nn : ∀ ω, 0 ≤ w ω)
    (hb_le : ∀ ω, basisOpNorm φ ω ≤ B_w * w ω) (Mat : LiftedMatrix K n N_p)
    (hdeg : B_w = 0 ∨ wInfNorm φ w Mat = 0) (Λ_val : Fin m₀ → Pixel N) :
    ((N : ℝ) ^ 2 / (m₀ : ℝ)) • sampleOpB φ Λ_val Mat - projB φ Mat = 0 := by
  have hb0 (ω) (h0 : basisOpNorm φ ω = 0) : samplingBasis φ ω = 0 :=
    norm_eq_zero.mp (by rw [← specNorm_def, ← basisOpNorm_def, h0])
  have hs : ∀ ω, singleSampleOpB φ ω Mat = 0 := hdeg.elim
    (fun h ω ↦ by rw [singleSampleOpB_def, hb0 ω (le_antisymm ((hb_le ω).trans (by rw [h,
      zero_mul])) (basisOpNorm_nonneg φ ω)), smul_zero])
    (fun h ω ↦ singleSampleOpB_eq_zero_of_wInfNorm_zero hw_nn h (fun α hα ↦ hb0 α
      (le_antisymm ((hb_le α).trans (by rw [hα, mul_zero])) (basisOpNorm_nonneg φ α))) ω)
  rw [sampleOpB_def, projB_def]; simp_rw [hs, sum_const_zero, smul_zero, sub_zero]

private lemma tangentProj_sampleOpB_diff_eq_zero_of_deg {N K n N_p m₀ : ℕ} [NeZero N]
    {φ : PatchMap N K n N_p} {z_star : Image N} {r_k : Fin K → ℕ}
    (S : BlockCompactSVD φ z_star r_k) {w : Pixel N → ℝ} (hw_pos : ∀ ω, 0 < w ω)
    (Mat : LiftedMatrix K n N_p) (hdeg : totalRank r_k = 0 ∨ wInfNorm φ w Mat = 0)
    (Λ_val : Fin m₀ → Pixel N) :
    tangentProj S (((N : ℝ) ^ 2 / (m₀ : ℝ)) • sampleOpB φ Λ_val Mat - projB φ Mat) = 0 := by
  rcases hdeg with hr0 | hwinf
  · have : IsEmpty (Σ k : Fin K, Fin (r_k k)) := ⟨fun s ↦ by
      have := totalRank_def r_k ▸ single_le_sum (f := r_k) (fun _ _ ↦ Nat.zero_le _) (mem_univ s.1)
      have := s.2.isLt; omega⟩
    ext p q; simp [tangentProj_def, Matrix.mul_apply]
  · have hs (ω) := singleSampleOpB_eq_zero_of_wInfNorm_zero (fun α ↦ (hw_pos α).le) hwinf
      (fun α hα ↦ absurd hα (hw_pos α).ne') (Mat := Mat) ω
    rw [sampleOpB_def, projB_def]; simp_rw [hs, sum_const_zero, smul_zero, sub_zero]
    simp [tangentProj_def]

private lemma coord_tangentProj_sampleOpB_diff_eq {N K n N_p m₀ : ℕ} [NeZero N]
    (hm0 : 1 ≤ m₀) (φ : PatchMap N K n N_p) {z_star : Image N} {r_k : Fin K → ℕ}
    (S : BlockCompactSVD φ z_star r_k) (Mat : LiftedMatrix K n N_p)
    (Λ_val : Fin m₀ → Pixel N) (α : Pixel N) :
    let f : Pixel N → ℝ := fun ω ↦ ((N : ℝ) ^ 2 / (m₀ : ℝ)) *
      frobInner (tangentProj S (singleSampleOpB φ ω Mat)) (samplingBasis φ α)
    frobInner (tangentProj S (((N : ℝ) ^ 2 / (m₀ : ℝ)) • sampleOpB φ Λ_val Mat - projB φ Mat))
      (samplingBasis φ α) = ∑ i : Fin m₀, (f (Λ_val i) - ((N : ℝ) ^ 2)⁻¹ * ∑ β, f β) := by
  intro f; have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hm0_ne : (m₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : ∑ i : Fin m₀, f (Λ_val i) = frobInner (tangentProj S
      (((N : ℝ) ^ 2 / (m₀ : ℝ)) • sampleOpB φ Λ_val Mat)) (samplingBasis φ α) := by
    dsimp [f]; rw [← mul_sum, ← frobInner_sum_left, ← tangentProj_sum, ← sampleOpB_def,
      tangentProj_smul, frobInner_smul_left]
  have h2 : (m₀ : ℝ) * (((N : ℝ) ^ 2)⁻¹ * ∑ β, f β) =
      frobInner (tangentProj S (projB φ Mat)) (samplingBasis φ α) := by
    dsimp [f]; rw [← mul_sum, ← frobInner_sum_left, ← tangentProj_sum, ← projB_def]; field_simp
  simp_rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    h1, h2, ← frobInner_sub_left, ← tangentProj_sub]

private lemma sum_sub_mean_norm_sq_le {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : ι → E) :
    ∑ i : ι, ‖u i - (Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, u j‖ ^ 2 ≤ ∑ i : ι, ‖u i‖ ^ 2 := by
  set m : E := (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, u i
  have hc : (Fintype.card ι : ℝ) • m = ∑ i : ι, u i := by
    have hp : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    simp [m, smul_smul, hp.ne']
  simp_rw [norm_sub_sq_real _ m, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, ← mul_sum, ← sum_inner, ← hc, real_inner_smul_left, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖m‖]

private lemma l2_opNorm_fromBlocks_zero_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (V₁ : Matrix m m ℝ) (V₂ : Matrix n n ℝ) :
    ‖Matrix.fromBlocks V₁ 0 0 V₂‖ ≤ max ‖V₁‖ ‖V₂‖ := by
  let T := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
    (Matrix.fromBlocks V₁ 0 0 V₂)
  have hm : 0 ≤ max ‖V₁‖ ‖V₂‖ := le_max_of_le_left (norm_nonneg V₁)
  rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound T hm fun w ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hm (norm_nonneg w))).mp ?_
  let u : EuclideanSpace ℝ m := WithLp.toLp 2 (w.ofLp ∘ Sum.inl)
  let v : EuclideanSpace ℝ n := WithLp.toLp 2 (w.ofLp ∘ Sum.inr)
  have hns (x : EuclideanSpace ℝ (m ⊕ n)) : ‖x‖ ^ 2 = ‖WithLp.toLp 2 (x.ofLp ∘ Sum.inl)‖ ^ 2 +
      ‖WithLp.toLp 2 (x.ofLp ∘ Sum.inr)‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Function.comp_apply]
  have h1 : ‖WithLp.toLp 2 (V₁ *ᵥ u.ofLp)‖ ^ 2 ≤ max ‖V₁‖ ‖V₂‖ ^ 2 * ‖u‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ((V₁.l2_opNorm_mulVec u).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) 2
  have h2 : ‖WithLp.toLp 2 (V₂ *ᵥ v.ofLp)‖ ^ 2 ≤ max ‖V₁‖ ‖V₂‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ((V₂.l2_opNorm_mulVec v).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) 2
  rw [hns (T w), show (T w).ofLp = Sum.elim (V₁ *ᵥ u.ofLp) (V₂ *ᵥ v.ofLp) by
    simp [T, u, v, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec],
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact (add_le_add h1 h2).trans_eq (by rw [← mul_add, ← hns w, mul_pow])

private lemma hermitize_sum {ι m n : Type*} (s : Finset ι) (U : ι → Matrix m n ℝ) :
    Matrix.hermitize (∑ i ∈ s, U i) = ∑ i ∈ s, Matrix.hermitize (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [sum_insert hi, Matrix.hermitize_add, ih, sum_insert hi]

private lemma sum_hermitize_centered_sq_le {ι m n : Type*} [Fintype ι]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (U : ι → Matrix m n ℝ) (a b : ℝ) (ha : a = (Fintype.card ι : ℝ) * b) :
    ∑ i : ι, (Matrix.hermitize (a • U i - b • ∑ j : ι, U j)) ^ 2 ≤
      a ^ 2 • ∑ i : ι, (Matrix.hermitize (U i)) ^ 2 := by
  let H (i) := Matrix.hermitize (U i); let S := ∑ j : ι, H j
  have hHs : Matrix.hermitize (∑ j : ι, U j) = S := hermitize_sum univ U
  have hexp (i) : (Matrix.hermitize (a • U i - b • ∑ j, U j)) ^ 2 = a ^ 2 • H i ^ 2 -
      (a * b) • (H i * S) - (a * b) • (S * H i) + b ^ 2 • S ^ 2 := by
    rw [Matrix.hermitize_sub, Matrix.hermitize_real_smul, Matrix.hermitize_real_smul, hHs]
    simp only [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      smul_sub, smul_smul, mul_comm b a]; abel
  simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← smul_sum, ← sum_mul, ← mul_sum,
    sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_comm (b ^ 2)]
  have hdiff : a ^ 2 • ∑ i : ι, H i ^ 2 - (a ^ 2 • ∑ i : ι, H i ^ 2 - (a * b) • (S * S) -
      (a * b) • (S * S) + ((Fintype.card ι : ℝ) * b ^ 2) • S ^ 2) =
      ((Fintype.card ι : ℝ) * b ^ 2) • S ^ 2 := by
    rw [show (a * b) • (S * S) = ((Fintype.card ι : ℝ) * b ^ 2) • S ^ 2 by
      rw [ha, ← sq S]; congr 1; ring]; abel
  have hS_psd : (S ^ 2).PosSemidef := by
    have hS : S.IsHermitian := hHs ▸ Matrix.isHermitian_hermitize _
    rw [sq]; nth_rw 1 [← hS.eq]; exact Matrix.posSemidef_conjTranspose_mul_self S
  rw [Matrix.le_iff, hdiff]; exact hS_psd.smul (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg b))

private lemma measurable_of_pixel {N : ℕ} {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → Pixel N} (hf : IsUniformFintype f μ) (g : Pixel N → α) [MeasurableSpace α] :
    Measurable (fun ω ↦ g (f ω)) := fun s _ ↦ hf.measurable_preimage (g ⁻¹' s)

private lemma bernstein_tail_zpow_le {v σ m_inf x C : ℝ} {k : ℕ}
    (hv_nn : 0 ≤ v) (hv_le : v ≤ σ ^ 2) (hσ : 0 ≤ σ) (hm : 0 < m_inf) (hx : 2 ≤ x)
    (hC : 0 < C) (hc1 : 2 * (k : ℝ) ≤ C ^ 2) (hc2 : 4 * (k : ℝ) ≤ 3 * C) :
    let bnd := C * (σ * Real.sqrt (Real.log x) + m_inf * Real.log x)
    Real.exp (-(bnd ^ 2 / 2) / (v + 2 * m_inf * bnd / 3)) ≤ x ^ (-(k : ℤ)) := by
  intro bnd; have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hden : 0 < v + 2 * m_inf * bnd / 3 := add_pos_of_nonneg_of_pos hv_nn (by positivity)
  have h1_div : (k : ℝ) * Real.log x ≤ (bnd ^ 2 / 2) / (σ ^ 2 + 2 * m_inf * bnd / 3) := by
    rw [le_div_iff₀ (add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity))]
    have hid : bnd ^ 2 - 2 * ((k : ℝ) * Real.log x * (σ ^ 2 + 2 * m_inf * bnd / 3)) =
        (C ^ 2 - 2 * (k : ℝ)) * (σ ^ 2 * Real.log x) + (2 * C ^ 2 - 4 / 3 * (k : ℝ) * C) *
        (σ * m_inf * Real.log x * Real.sqrt (Real.log x)) +
        (C ^ 2 - 4 / 3 * (k : ℝ) * C) * (m_inf ^ 2 * Real.log x ^ 2) := by
      dsimp [bnd]; ring_nf; rw [Real.sq_sqrt hL.le]
    have h2 : 0 ≤ σ * m_inf * Real.log x * Real.sqrt (Real.log x) := by positivity
    have h3 : 0 ≤ m_inf ^ 2 * Real.log x ^ 2 := by positivity
    linarith [mul_nonneg (sub_nonneg.mpr hc1) (mul_nonneg (sq_nonneg σ) hL.le),
      mul_nonneg (show 0 ≤ 2 * C ^ 2 - 4 / 3 * (k : ℝ) * C by nlinarith) h2,
      mul_nonneg (show 0 ≤ C ^ 2 - 4 / 3 * (k : ℝ) * C by nlinarith) h3]
  have hexp : Real.exp (-(bnd ^ 2 / 2) / (v + 2 * m_inf * bnd / 3)) ≤
      Real.exp (-(k : ℝ) * Real.log x) := Real.exp_le_exp.mpr (by
    rw [neg_div, neg_mul, neg_le_neg_iff]
    exact h1_div.trans (div_le_div_of_nonneg_left (by positivity) hden (by linarith)))
  exact hexp.trans_eq (by rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by linarith),
    ← zpow_natCast, ← _root_.zpow_neg])

private lemma mul_zpow_add2_le {c e x : ℝ} {k : ℕ} (hx : 0 < x) (hc : c ≤ x ^ 2)
    (he0 : 0 ≤ e) (he : e ≤ x ^ (-(k + 2 : ℤ))) : c * e ≤ x ^ (-(k : ℤ)) := by
  refine (mul_le_mul hc he he0 (sq_nonneg x)).trans_eq ?_
  rw [← zpow_natCast x 2, ← zpow_add₀ hx.ne']; congr 1; omega

private lemma probReal_ge_of_compl_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Set Ω} (t : Set Ω) (hs : MeasurableSet s)
    (hst : sᶜ ⊆ t) {p : ℝ} (ht : μ.real t ≤ p) : 1 - p ≤ μ.real s := by
  have h := (measureReal_mono hst).trans ht; rw [measureReal_compl hs, probReal_univ] at h; linarith

private lemma degenerate_sampleOpB_event_ge {Ω : Type*} [MeasurableSpace Ω]
    {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob] {X : Ω → ℝ}
    (hX0 : ∀ ω, X ω = 0) {hbnd : ℝ} (hbnd_nn : 0 ≤ hbnd) {p : ℝ} (hp : 0 ≤ p) :
    1 - p ≤ μ_prob.real {ω | X ω ≤ hbnd} := by
  rw [show {ω : Ω | X ω ≤ hbnd} = Set.univ from by ext ω; simp [hX0 ω, hbnd_nn],
    probReal_univ]; linarith

private lemma abs_frobInner_tangentProj_samplingBasis_le {N K n N_p : ℕ}
    {φ : PatchMap N K n N_p} {z_star : Image N} {r_k : Fin K → ℕ}
    {S : BlockCompactSVD φ z_star r_k} {M ν c_s : ℝ}
    (hA : PatchInpaintingAssumptions φ z_star S M ν) (hN : 1 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n)
    (hNp : 1 ≤ N_p) (hcs_pos : 0 < c_s) (hcs_le : c_s ≤ 1)
    (hcs_n : c_s ≤ (n : ℝ) ^ 2 / (N : ℝ) ^ 2) (hcs_Np : c_s ≤ (N_p : ℝ) / (N : ℝ) ^ 2)
    (ω α : Pixel N) :
    |frobInner (tangentProj S (samplingBasis φ ω)) (samplingBasis φ α)| ≤
      (8 * c_s ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν) * ((totalRank r_k : ℝ) / (N : ℝ) ^ 2) := by
  have hμ_nn : 0 ≤ (8 * c_s ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν) *
      ((totalRank r_k : ℝ) / (N : ℝ) ^ 2) := by
    have := hA.M_pos.le; have := hA.ν_pos.le; positivity
  rw [show frobInner (tangentProj S (samplingBasis φ ω)) (samplingBasis φ α) =
      frobInner (tangentProj S (samplingBasis φ ω)) (tangentProj S (samplingBasis φ α)) by
      rw [← frobInner_tangentProj_symm, tangentProj_tangentProj]]
  exact (abs_frobInner_le _ _).trans ((mul_le_mul
    (Real.le_sqrt_of_sq_le (frobNorm_tangentProj_samplingBasis_sq_le hA hN hK hn hNp hcs_pos hcs_le
      hcs_n hcs_Np ω))
    (Real.le_sqrt_of_sq_le (frobNorm_tangentProj_samplingBasis_sq_le hA hN hK hn hNp hcs_pos hcs_le
      hcs_n hcs_Np α))
    (frobNorm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hμ_nn))

private lemma bennett_pixel_centered_sum_tail_le {N m₀ : ℕ} [NeZero N] {Ω : Type*}
    [MeasurableSpace Ω] {μ_prob : Measure Ω} {Λ : Fin m₀ → Ω → Pixel N}
    (hN : 2 ≤ N) (hm0 : 1 ≤ m₀) (hΛ_ind : iIndepFun Λ μ_prob)
    (hΛ_unif : ∀ i : Fin m₀, IsUniformFintype (Λ i) μ_prob) (u : Pixel N → ℝ)
    {m_inf σ : ℝ} (hm_inf_pos : 0 < m_inf) (hσ_nn : 0 ≤ σ) (hu_bdd : ∀ ω, |u ω| ≤ m_inf)
    (hu_var : ((m₀ : ℝ) / (N : ℝ) ^ 2) * ∑ ω : Pixel N, u ω ^ 2 ≤ σ ^ 2) :
    let bnd := 160 * (σ * Real.sqrt (Real.log (N : ℝ)) + m_inf * Real.log (N : ℝ))
    μ_prob.real {ω_prob | bnd ≤ |∑ i : Fin m₀,
      (u (Λ i ω_prob) - ((N : ℝ) ^ 2)⁻¹ * ∑ β : Pixel N, u β)|} ≤ 2 * (N : ℝ) ^ (-13 : ℤ) := by
  intro bnd
  have _ : IsProbabilityMeasure μ_prob := (hΛ_unif ⟨0, hm0⟩).isProbabilityMeasure
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hbnd_pos : 0 < bnd := by
    have hL := Real.log_pos (by linarith : 1 < (N : ℝ))
    dsimp [bnd]; linarith [mul_pos hm_inf_pos hL,
      mul_nonneg hσ_nn (Real.sqrt_nonneg (Real.log (N : ℝ)))]
  let u_mean : ℝ := ((N : ℝ) ^ 2)⁻¹ * ∑ β : Pixel N, u β
  let z (ω : Pixel N) : ℝ := u ω - u_mean
  let X (i : Fin m₀) (ω_prob : Ω) : ℝ := z (Λ i ω_prob)
  have hX_ind : iIndepFun X μ_prob := hΛ_ind.comp (fun _ ↦ z) fun _ ↦ Measurable.of_discrete
  have hX_meas (i) : AEMeasurable (X i) μ_prob := (measurable_of_pixel (hΛ_unif i) z).aemeasurable
  have hX_mean : ∀ i ∈ (univ : Finset (Fin m₀)), ∫ ω_prob, X i ω_prob ∂μ_prob = 0 := fun i _ ↦
    (hΛ_unif i).integral_comp z |>.trans (by
      rw [show ∑ ω : Pixel N, z ω = 0 by simp_rw [z, sum_sub_distrib, sum_const, card_univ,
        nsmul_eq_mul, card_pixel_eq, u_mean]; field_simp [hN_pos.ne']; ring, smul_zero])
  have hX_bdd : ∀ i ∈ (univ : Finset (Fin m₀)), ∀ᵐ ω_prob ∂μ_prob, |X i ω_prob| ≤ 2 * m_inf :=
    fun i _ ↦ Filter.Eventually.of_forall fun ω_prob ↦ by
      have hmean_le : |u_mean| ≤ m_inf := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun β _ ↦ hu_bdd β)) (by positivity)).trans_eq (by
          rw [sum_const, card_univ, nsmul_eq_mul, card_pixel_eq, ← mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero 2 hN_pos.ne'), one_mul])
      exact (abs_sub _ _).trans (by linarith [hu_bdd (Λ i ω_prob)])
  have hX_L2 : ∀ i ∈ (univ : Finset (Fin m₀)), MemLp (X i) 2 μ_prob := fun i hi ↦
    MemLp.of_bound (hX_meas i).aestronglyMeasurable (2 * m_inf) (by simpa using hX_bdd i hi)
  let v : ℝ := ∑ i : Fin m₀, ∫ ω_prob, X i ω_prob ^ 2 ∂μ_prob
  have hv_nn : 0 ≤ v := sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hv_le : v ≤ σ ^ 2 := by
    have hint (i : Fin m₀) : ∫ ω, X i ω ^ 2 ∂μ_prob = ((N : ℝ) ^ 2)⁻¹ * ∑ ω, z ω ^ 2 :=
      (hΛ_unif i).integral_comp (fun ω ↦ z ω ^ 2) |>.trans (by rw [card_pixel_eq, smul_eq_mul])
    have hvar : ∑ ω : Pixel N, z ω ^ 2 ≤ ∑ ω : Pixel N, u ω ^ 2 := by
      simpa only [z, u_mean, card_pixel_eq, smul_eq_mul, Real.norm_eq_abs, sq_abs] using
        sum_sub_mean_norm_sq_le u
    rw [show v = ((m₀ : ℝ) / (N : ℝ) ^ 2) * ∑ ω : Pixel N, z ω ^ 2 by
      dsimp [v]; simp_rw [hint, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring]
    exact (mul_le_mul_of_nonneg_left hvar (by positivity)).trans hu_var
  rcases hv_nn.eq_or_lt with hv0 | hv_pos
  · have h0p := hX_ind.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero hX_L2
      hv0.symm hbnd_pos
    have hneg_ind : iIndepFun (fun i ω_prob ↦ -X i ω_prob) μ_prob :=
      hX_ind.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
    have h0n := hneg_ind.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero
      (fun i hi ↦ (hX_L2 i hi).neg) (by simpa only [v, neg_sq] using hv0.symm) hbnd_pos
    simp only [sum_neg_distrib] at h0n
    have hsub : {ω_prob | bnd ≤ |∑ i : Fin m₀, X i ω_prob|} ⊆ {ω_prob | bnd ≤ ∑ i, X i ω_prob} ∪
        {ω_prob | bnd ≤ -∑ i, X i ω_prob} := fun ω hω ↦ by
      simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
      exact (le_abs'.mp hω).elim (fun h ↦ Or.inr (by linarith)) Or.inl
    exact ((measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      (by rw [h0p, h0n, add_zero]))).trans (by positivity)
  · refine (hX_ind.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate (fun i _ ↦ hX_meas i)
      hX_mean hX_bdd (by positivity : 0 < 2 * m_inf) hv_pos hbnd_pos.le).trans
      (mul_le_mul_of_nonneg_left ((exp_neg_bennettRate_le_exp_neg_bernstein
        (by positivity : 0 < 2 * m_inf) hv_pos hbnd_pos.le).trans ?_) (by norm_num))
    rw [show -bnd ^ 2 / (2 * (v + 2 * m_inf * bnd / 3)) =
      -(bnd ^ 2 / 2) / (v + 2 * m_inf * bnd / 3) by field_simp]
    exact bernstein_tail_zpow_le hv_nn hv_le hσ_nn hm_inf_pos hN_ge2
      (by norm_num : (0 : ℝ) < 160) (by norm_num) (by norm_num)

/-! ### 3. General-Weight Concentration Theorems -/

/-- General weighted Matrix Bernstein bound for the sampling operator deviation
`‖(N^2 / m₀) B_Λ(Mat) - B(Mat)‖` (generalized Lemma 3.6, `template.tex:667-695`). -/
theorem probReal_specNorm_sampleOpB_diff_le_weighted
    {N K n N_p m₀ : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω] {μ_prob : Measure Ω}
    {φ : PatchMap N K n N_p} {w : Pixel N → ℝ} {B_w : ℝ} {Λ : Fin m₀ → Ω → Pixel N}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n) (hNp : 1 ≤ N_p) (hm0 : 1 ≤ m₀)
    (hw_nn : ∀ ω, 0 ≤ w ω) (hb_le : ∀ ω, basisOpNorm φ ω ≤ B_w * w ω) (hBw : 0 ≤ B_w)
    (hΛ_ind : iIndepFun Λ μ_prob) (hΛ_unif : ∀ i : Fin m₀, IsUniformFintype (Λ i) μ_prob)
    (Mat : LiftedMatrix K n N_p) :
    let N1 := K * n ^ 2
    let N2 := K * N_p
    let bnd := 32 * B_w * (Real.sqrt ((N : ℝ) ^ 2 * Real.log (N1 + N2 : ℝ) / (m₀ : ℝ)) *
      wTwoNorm φ w Mat + ((N : ℝ) ^ 2 * Real.log (N1 + N2 : ℝ) / (m₀ : ℝ)) * wInfNorm φ w Mat)
    1 - (N1 + N2 : ℝ) ^ (-10 : ℤ) ≤
      μ_prob.real {ω | specNorm (((N : ℝ) ^ 2 / (m₀ : ℝ)) •
        sampleOpB φ (fun i ↦ Λ i ω) Mat - projB φ Mat) ≤ bnd} := by
  intro N1 N2 bnd
  have _ : IsProbabilityMeasure μ_prob := (hΛ_unif ⟨0, hm0⟩).isProbabilityMeasure
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hm0_pos : (0 : ℝ) < m₀ := Nat.cast_pos.mpr (by omega)
  have hN12_r : (2 : ℝ) ≤ (N1 + N2 : ℝ) := by
    have := Nat.mul_pos hK (pow_pos hn 2); have := Nat.mul_pos hK hNp
    exact_mod_cast (by omega : 2 ≤ N1 + N2)
  have hL_pos : 0 < Real.log (N1 + N2 : ℝ) := Real.log_pos (by linarith)
  have hbnd_nn : 0 ≤ bnd := by
    have := wTwoNorm_nonneg φ w Mat; have := wInfNorm_nonneg φ hw_nn Mat; positivity
  by_cases hdeg : B_w = 0 ∨ wInfNorm φ w Mat = 0
  · refine degenerate_sampleOpB_event_ge (fun ω ↦ ?_) hbnd_nn (by positivity)
    rw [sampleOpB_sub_projB_eq_zero_of_degenerate hw_nn hb_le Mat hdeg, specNorm_def, norm_zero]
  · push Not at hdeg
    have hBw_pos : 0 < B_w := lt_of_le_of_ne hBw (Ne.symm hdeg.1)
    have hwinf_pos : 0 < wInfNorm φ w Mat :=
      lt_of_le_of_ne (wInfNorm_nonneg φ hw_nn Mat) (Ne.symm hdeg.2)
    let d := LiftedRow K n ⊕ LiftedCol K N_p
    have _ : Nonempty d := ⟨Sum.inl (⟨0, hK⟩, (⟨0, hn⟩, ⟨0, hn⟩))⟩
    have hcard_d : Fintype.card d = N1 + N2 := by
      simp [d, N1, N2, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, sq]
    let U (α : Pixel N) := singleSampleOpB φ α Mat
    let S_pix (α : Pixel N) := ((N : ℝ) ^ 2 / (m₀ : ℝ)) • U α - (m₀ : ℝ)⁻¹ • projB φ Mat
    let Z (i : Fin m₀) (ω : Ω) : Matrix d d ℝ := Matrix.hermitize (S_pix (Λ i ω))
    have hZ_ind : iIndepFun Z μ_prob :=
      hΛ_ind.comp (fun _ α ↦ Matrix.hermitize (S_pix α)) fun _ ↦ Measurable.of_discrete
    have hZ_meas (i) : AEMeasurable (Z i) μ_prob :=
      (measurable_of_pixel (hΛ_unif i) fun α ↦ Matrix.hermitize (S_pix α)).aemeasurable
    have hZ_symm : ∀ i ∈ (univ : Finset (Fin m₀)), ∀ᵐ ω ∂μ_prob, (Z i ω).IsSymm := fun _ _ ↦
      Filter.Eventually.of_forall fun _ ↦ Matrix.isHermitian_iff_isSymm.mp
        (Matrix.isHermitian_hermitize _)
    have hZ_mean : ∀ i ∈ (univ : Finset (Fin m₀)), ∫ ω, Z i ω ∂μ_prob = 0 := fun i _ ↦
      (hΛ_unif i).integral_comp (fun α ↦ Matrix.hermitize (S_pix α)) |>.trans (by
        rw [← hermitize_sum univ S_pix, show ∑ α : Pixel N, S_pix α = 0 by
          simp_rw [S_pix, sum_sub_distrib, ← smul_sum, sum_const, card_univ,
            ← Nat.cast_smul_eq_nsmul ℝ, card_pixel_eq]
          rw [show ∑ α, U α = projB φ Mat from (projB_def φ Mat).symm, smul_smul, ← sub_smul,
            sub_eq_zero.mpr (by ring), zero_smul], Matrix.hermitize_zero, smul_zero])
    let m_inf := ((N : ℝ) ^ 2 / (m₀ : ℝ)) * B_w * wInfNorm φ w Mat
    have hm_inf_pos : 0 < m_inf := by positivity
    have hU_norm (α : Pixel N) : ‖U α‖ ≤ B_w * wInfNorm φ w Mat := by
      dsimp [U]; rw [singleSampleOpB_def, norm_smul, Real.norm_eq_abs, ← specNorm_def,
        ← basisOpNorm_def]
      exact ((mul_le_mul_of_nonneg_left (hb_le α) (abs_nonneg _)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left (le_wInfNorm φ w Mat α) hBw)
    have hZ_bdd : ∀ i ∈ (univ : Finset (Fin m₀)), ∀ᵐ ω ∂μ_prob, ‖Z i ω‖ ≤ 2 * m_inf :=
      fun i _ ↦ Filter.Eventually.of_forall fun ω ↦ by
        have hproj : ‖projB φ Mat‖ ≤ (N : ℝ) ^ 2 * (B_w * wInfNorm φ w Mat) :=
          projB_def φ Mat ▸ (norm_sum_le _ _).trans ((sum_le_sum fun α _ ↦ hU_norm α).trans_eq
            (by rw [sum_const, card_univ, nsmul_eq_mul, card_pixel_eq]))
        change ‖Matrix.hermitize (S_pix (Λ i ω))‖ ≤ 2 * m_inf
        rw [Matrix.l2_opNorm_hermitize]; refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hm0_pos.le)]
        linarith [(mul_le_mul_of_nonneg_left (hU_norm (Λ i ω)) (by positivity)).trans_eq
          (show ((N : ℝ) ^ 2 / (m₀ : ℝ)) * (B_w * wInfNorm φ w Mat) = m_inf by
            dsimp [m_inf]; ring),
          (mul_le_mul_of_nonneg_left hproj (inv_nonneg.mpr hm0_pos.le)).trans_eq
          (show (m₀ : ℝ)⁻¹ * ((N : ℝ) ^ 2 * (B_w * wInfNorm φ w Mat)) = m_inf by
            dsimp [m_inf]; rw [div_eq_mul_inv]; ring)]
    let V : Matrix d d ℝ := ((N : ℝ) ^ 2 / (m₀ : ℝ)) • ∑ α : Pixel N, (Matrix.hermitize (U α)) ^ 2
    have hV_le : ∑ i ∈ (univ : Finset (Fin m₀)), ∫ ω, (Z i ω) ^ 2 ∂μ_prob ≤ V := by
      have hint (i : Fin m₀) : ∫ ω, (Z i ω) ^ 2 ∂μ_prob =
          ((N : ℝ) ^ 2)⁻¹ • ∑ α, (Matrix.hermitize (S_pix α)) ^ 2 :=
        (hΛ_unif i).integral_comp (fun α ↦ (Matrix.hermitize (S_pix α)) ^ 2) |>.trans
          (by rw [card_pixel_eq])
      simp_rw [hint, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      refine Matrix.le_iff.mpr ?_
      simp_rw [show ∀ α, S_pix α = ((N : ℝ) ^ 2 / (m₀ : ℝ)) • U α - (m₀ : ℝ)⁻¹ • ∑ β, U β from
        fun α ↦ by dsimp [S_pix]; rw [projB_def]]
      rw [show V = ((m₀ : ℝ) * ((N : ℝ) ^ 2)⁻¹) • (((N : ℝ) ^ 2 / (m₀ : ℝ)) ^ 2 •
          ∑ α, (Matrix.hermitize (U α)) ^ 2) by dsimp [V]; rw [smul_smul]; congr 1; field_simp,
        ← smul_sub]
      exact (Matrix.le_iff.mp (sum_hermitize_centered_sq_le U ((N : ℝ) ^ 2 / (m₀ : ℝ)) (m₀ : ℝ)⁻¹
        (by rw [card_pixel_eq, div_eq_mul_inv]))).smul (by positivity)
    let σ := Real.sqrt ((N : ℝ) ^ 2 / (m₀ : ℝ)) * B_w * wTwoNorm φ w Mat
    have hσ_nn : 0 ≤ σ := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hBw) (wTwoNorm_nonneg _ _ _)
    have hV_norm : ‖V‖ ≤ σ ^ 2 := by
      have hVsum : ∑ α : Pixel N, (Matrix.hermitize (U α)) ^ 2 = Matrix.fromBlocks
          (∑ α : Pixel N, U α * (U α)ᴴ) 0 0 (∑ α : Pixel N, (U α)ᴴ * U α) := by
        simp_rw [Matrix.hermitize_sq]; ext (p | p) (q | q) <;> simp [Matrix.sum_apply]
      have hsum_U : ∑ α : Pixel N, ‖U α‖ ^ 2 ≤ B_w ^ 2 * wTwoNorm φ w Mat ^ 2 := by
        refine (sum_le_sum fun α _ ↦ ?_).trans_eq (by rw [← mul_sum, wTwoNorm_sq])
        dsimp [U]; rw [singleSampleOpB_def, norm_smul, Real.norm_eq_abs, ← specNorm_def,
          ← basisOpNorm_def, mul_pow, sq_abs]
        have := pow_le_pow_left₀ (basisOpNorm_nonneg φ α) (hb_le α) 2
        nlinarith [sq_nonneg (frobInner Mat (samplingBasis φ α)),
          show (B_w * w α) ^ 2 = B_w ^ 2 * w α ^ 2 by ring]
      have htop : ‖∑ α : Pixel N, U α * (U α)ᴴ‖ ≤ B_w ^ 2 * wTwoNorm φ w Mat ^ 2 :=
        (norm_sum_le _ _).trans ((sum_le_sum fun α _ ↦ by
          rw [show U α * (U α)ᴴ = ((U α)ᴴ)ᴴ * (U α)ᴴ by rw [Matrix.conjTranspose_conjTranspose],
            Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.l2_opNorm_conjTranspose, ← sq]).trans
          hsum_U)
      have hbot : ‖∑ α : Pixel N, (U α)ᴴ * U α‖ ≤ B_w ^ 2 * wTwoNorm φ w Mat ^ 2 :=
        (norm_sum_le _ _).trans ((sum_le_sum fun α _ ↦ by
          rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← sq]).trans hsum_U)
      dsimp [V]; rw [norm_smul, Real.norm_of_nonneg (by positivity), hVsum]
      exact (mul_le_mul_of_nonneg_left ((l2_opNorm_fromBlocks_zero_le _ _).trans
        (max_le htop hbot)) (by positivity)).trans_eq (by
        dsimp [σ]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring)
    have hbnd_eq : bnd = 32 * (σ * Real.sqrt (Real.log (N1 + N2 : ℝ)) +
        m_inf * Real.log (N1 + N2 : ℝ)) := by
      dsimp [bnd, σ, m_inf]; rw [show (N : ℝ) ^ 2 * Real.log (N1 + N2 : ℝ) / (m₀ : ℝ) =
        ((N : ℝ) ^ 2 / (m₀ : ℝ)) * Real.log (N1 + N2 : ℝ) by ring, Real.sqrt_mul (by positivity)]
      ring
    have hbnd_pos : 0 < bnd := by
      rw [hbnd_eq]; linarith [mul_pos hm_inf_pos hL_pos,
        mul_nonneg hσ_nn (Real.sqrt_nonneg (Real.log (N1 + N2 : ℝ)))]
    have hbern := Matrix.matrix_bernstein_norm hZ_ind hZ_meas
      (mul_nonneg (by norm_num) hm_inf_pos.le) hZ_symm hZ_mean hZ_bdd hV_le hbnd_pos.le
    have hsum_Z (ω) : specNorm (((N : ℝ) ^ 2 / (m₀ : ℝ)) •
        sampleOpB φ (fun i ↦ Λ i ω) Mat - projB φ Mat) = ‖∑ i : Fin m₀, Z i ω‖ := by
      rw [specNorm_def, ← Matrix.l2_opNorm_hermitize, scaled_sampleOpB_sub_projB_eq hm0,
        hermitize_sum]
    have hmeas : MeasurableSet {ω | specNorm (((N : ℝ) ^ 2 / (m₀ : ℝ)) •
        sampleOpB φ (fun i ↦ Λ i ω) Mat - projB φ Mat) ≤ bnd} := by
      simp_rw [hsum_Z]; exact (continuous_norm.measurable.comp (measurable_sum _ fun i _ ↦
        measurable_of_pixel (hΛ_unif i) fun α ↦ Matrix.hermitize (S_pix α))) measurableSet_Iic
    have hexp : Real.exp (-(bnd ^ 2 / 2) / (‖V‖ + 2 * m_inf * bnd / 3)) ≤
        (N1 + N2 : ℝ) ^ (-12 : ℤ) := hbnd_eq ▸ bernstein_tail_zpow_le (norm_nonneg V) hV_norm
      hσ_nn hm_inf_pos hN12_r (by norm_num : (0 : ℝ) < 32) (by norm_num) (by norm_num)
    refine probReal_ge_of_compl_le {ω | bnd ≤ ‖∑ i : Fin m₀, Z i ω‖} hmeas
      (fun ω hω ↦ ?_) (hbern.trans (mul_zpow_add2_le (by linarith)
        (by rw [hcard_d, Nat.cast_add]; nlinarith) (Real.exp_nonneg _) hexp))
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, hsum_Z] at hω ⊢; exact hω.le

/-- General weighted Vector Bernstein bound for `wTwoNorm φ w (tangentProj S ((N^2 / m₀) B_Λ(Mat)
- B(Mat)))` (generalized Lemma 3.7, `template.tex:697-747`). -/
theorem probReal_wTwoNorm_tangentProj_sampleOpB_diff_le_weighted
    {N K n N_p m₀ : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω] {μ_prob : Measure Ω}
    {φ : PatchMap N K n N_p} {z_star : Image N} {r_k : Fin K → ℕ}
    {S : BlockCompactSVD φ z_star r_k} {M ν c_s : ℝ}
    {w : Pixel N → ℝ} {R_w : ℝ} {Λ : Fin m₀ → Ω → Pixel N}
    (hA : PatchInpaintingAssumptions φ z_star S M ν)
    (hN : 2 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n) (hNp : 1 ≤ N_p) (hm0 : 1 ≤ m₀)
    (hcs_pos : 0 < c_s) (hcs_le : c_s ≤ 1)
    (hcs_n : c_s ≤ (n : ℝ) ^ 2 / (N : ℝ) ^ 2) (hcs_Np : c_s ≤ (N_p : ℝ) / (N : ℝ) ^ 2)
    (hw_pos : ∀ ω, 0 < w ω) (hw_ratio : ∀ α ω, w α / w ω ≤ R_w) (hRw : 0 ≤ R_w)
    (hΛ_ind : iIndepFun Λ μ_prob) (hΛ_unif : ∀ i : Fin m₀, IsUniformFintype (Λ i) μ_prob)
    (Mat : LiftedMatrix K n N_p) :
    let μ := 8 * c_s ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν
    let r := (totalRank r_k : ℝ)
    let bnd := 256 * R_w * (Real.sqrt ((m₀ : ℝ)⁻¹ * μ * r * Real.log (N : ℝ)) *
      wTwoNorm φ w Mat + ((N : ℝ) ^ 2 / (m₀ : ℝ)) * Real.sqrt (μ * (r / (N : ℝ) ^ 2)) *
        Real.log (N : ℝ) * wInfNorm φ w Mat)
    1 - (N : ℝ) ^ (-20 : ℤ) ≤
      μ_prob.real {ω | wTwoNorm φ w (tangentProj S (((N : ℝ) ^ 2 / (m₀ : ℝ)) •
        sampleOpB φ (fun i ↦ Λ i ω) Mat - projB φ Mat)) ≤ bnd} := by
  intro μ r bnd
  have _ : IsProbabilityMeasure μ_prob := (hΛ_unif ⟨0, hm0⟩).isProbabilityMeasure
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hm0_pos : (0 : ℝ) < m₀ := Nat.cast_pos.mpr (by omega)
  have hμ_pos : 0 < μ := by
    have := hA.M_pos; have := hA.ν_pos; have : (0 : ℝ) < K := Nat.cast_pos.mpr hK; positivity
  have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hw_nn (ω) : 0 ≤ w ω := (hw_pos ω).le
  have hbnd_nn : 0 ≤ bnd := by
    have := wTwoNorm_nonneg φ w Mat; have := wInfNorm_nonneg φ hw_nn Mat; positivity
  by_cases hdeg : totalRank r_k = 0 ∨ wInfNorm φ w Mat = 0
  · refine degenerate_sampleOpB_event_ge (fun ω ↦ ?_) hbnd_nn (by positivity)
    rw [tangentProj_sampleOpB_diff_eq_zero_of_deg S hw_pos Mat hdeg, wTwoNorm_def]
    simp [frobInner_zero_left]
  · push Not at hdeg
    have hr_pos : 0 < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdeg.1)
    have hwinf_pos : 0 < wInfNorm φ w Mat :=
      lt_of_le_of_ne (wInfNorm_nonneg φ hw_nn Mat) (Ne.symm hdeg.2)
    let u (ω : Pixel N) : EuclideanSpace ℝ (Pixel N) := WithLp.toLp 2 fun α : Pixel N ↦
      w α * frobInner (tangentProj S (((N : ℝ) ^ 2 / (m₀ : ℝ)) •
        singleSampleOpB φ ω Mat)) (samplingBasis φ α)
    let u_mean : EuclideanSpace ℝ (Pixel N) := ((N : ℝ) ^ 2)⁻¹ • ∑ ω : Pixel N, u ω
    let v_pix (ω : Pixel N) := u ω - u_mean
    let e : Pixel N ≃ Fin (N ^ 2) := finProdFinEquiv.trans (finCongr (sq N).symm)
    let v (j : Fin (N ^ 2)) := v_pix (e.symm j)
    let σ_idx (i : Fin m₀) (ω : Ω) := e (Λ i ω)
    have hσ_ind : iIndepFun σ_idx μ_prob :=
      hΛ_ind.comp (fun _ ω ↦ e ω) fun _ ↦ Measurable.of_discrete
    have hσ_unif (i) : IsUniformFintype (σ_idx i) μ_prob := (hΛ_unif i).comp_equiv e
    have hv_sum : ∑ j : Fin (N ^ 2), v j = 0 := by
      rw [e.symm.sum_comp v_pix]; simp_rw [v_pix, sum_sub_distrib, sum_const, card_univ,
        ← Nat.cast_smul_eq_nsmul ℝ, card_pixel_eq, u_mean, smul_smul,
        mul_inv_cancel₀ (pow_ne_zero 2 hN_pos.ne'), one_smul, sub_self]
    have hsum_v (ω : Ω) : ‖∑ i : Fin m₀, v (σ_idx i ω)‖ =
        wTwoNorm φ w (tangentProj S (((N : ℝ) ^ 2 / (m₀ : ℝ)) •
          sampleOpB φ (fun i ↦ Λ i ω) Mat - projB φ Mat)) := by
      have hcoord (α : Pixel N) : (∑ i : Fin m₀, v (σ_idx i ω)).ofLp α =
          w α * frobInner (tangentProj S (((N : ℝ) ^ 2 / (m₀ : ℝ)) •
            sampleOpB φ (fun i ↦ Λ i ω) Mat - projB φ Mat)) (samplingBasis φ α) := by
        rw [coord_tangentProj_sampleOpB_diff_eq hm0 φ S Mat (fun i ↦ Λ i ω) α, mul_sum]
        simp only [v, σ_idx, e.symm_apply_apply, v_pix, u_mean, sum_sub_distrib, sum_const,
          card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, WithLp.ofLp_sub,
          Pi.sub_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul, u, tangentProj_smul, frobInner_smul_left, mul_sub, mul_sum,
          mul_left_comm (w α)]
      refine (sq_eq_sq₀ (norm_nonneg _) (wTwoNorm_nonneg _ _ _)).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, wTwoNorm_sq]
      exact sum_congr rfl fun α _ ↦ by rw [hcoord α, Real.norm_eq_abs, sq_abs, mul_pow]
    have hu_sq (ω : Pixel N) : ‖u ω‖ ^ 2 ≤ ((N : ℝ) ^ 2 / (m₀ : ℝ)) ^ 2 * R_w ^ 2 *
        (μ * (r / (N : ℝ) ^ 2)) * (w ω ^ 2 * frobInner Mat (samplingBasis φ ω) ^ 2) := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hc (α : Pixel N) : ‖(u ω).ofLp α‖ ^ 2 = ((N : ℝ) ^ 2 / (m₀ : ℝ)) ^ 2 *
          (w ω ^ 2 * frobInner Mat (samplingBasis φ ω) ^ 2) * ((w α / w ω) ^ 2 *
          frobInner (tangentProj S (samplingBasis φ ω)) (samplingBasis φ α) ^ 2) := by
        simp only [u, Real.norm_eq_abs, sq_abs, singleSampleOpB_def, smul_smul, tangentProj_smul,
          frobInner_smul_left]
        field_simp [(hw_pos ω).ne']
      simp_rw [hc, ← mul_sum]
      have h_incoh : frobNorm (tangentProj S (samplingBasis φ ω)) ^ 2 ≤ μ * (r / (N : ℝ) ^ 2) := by
        simpa only [μ, r] using frobNorm_tangentProj_samplingBasis_sq_le hA (by omega) hK hn hNp
          hcs_pos hcs_le hcs_n hcs_Np ω
      have hsum_α := ((sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (div_nonneg (hw_nn α) (hw_pos ω).le) (hw_ratio α ω) 2)
        (sq_nonneg _)).trans_eq (mul_sum _ _ _).symm).trans
        ((mul_le_mul_of_nonneg_left (sum_frobInner_samplingBasis_sq_le φ _) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left h_incoh (sq_nonneg _)))
      exact (mul_le_mul_of_nonneg_left hsum_α (by positivity)).trans_eq (by ring)
    let m_inf := ((N : ℝ) ^ 2 / (m₀ : ℝ)) * R_w * Real.sqrt (μ * (r / (N : ℝ) ^ 2)) *
      wInfNorm φ w Mat
    have hm_inf_pos : 0 < m_inf := by
      have hrr := hw_ratio 0 0; rw [div_self (hw_pos 0).ne'] at hrr
      have : 0 < Real.sqrt (μ * (r / (N : ℝ) ^ 2)) := Real.sqrt_pos.mpr (by positivity); positivity
    have hu_norm (ω : Pixel N) : ‖u ω‖ ≤ m_inf := by
      have hw_sq : w ω ^ 2 * frobInner Mat (samplingBasis φ ω) ^ 2 ≤ wInfNorm φ w Mat ^ 2 := by
        simpa only [mul_pow, sq_abs] using pow_le_pow_left₀
          (mul_nonneg (hw_nn ω) (abs_nonneg _)) (le_wInfNorm φ w Mat ω) 2
      refine (sq_le_sq₀ (norm_nonneg _) hm_inf_pos.le).mp ((hu_sq ω).trans ?_)
      refine (mul_le_mul_of_nonneg_left hw_sq (by positivity)).trans_eq ?_
      dsimp [m_inf]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hv_bdd (j : Fin (N ^ 2)) : ‖v j‖ ≤ 2 * m_inf := by
      have hmean_le : ‖u_mean‖ ≤ m_inf := by
        dsimp [u_mean]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (sum_le_sum fun ω _ ↦ hu_norm ω)) (by positivity)).trans_eq (by
          rw [sum_const, card_univ, nsmul_eq_mul, card_pixel_eq, ← mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero 2 hN_pos.ne'), one_mul])
      exact (norm_sub_le _ _).trans (by linarith [hu_norm (e.symm j)])
    let σ := R_w * Real.sqrt ((m₀ : ℝ)⁻¹ * μ * r) * wTwoNorm φ w Mat
    have hσ_nn : 0 ≤ σ := mul_nonneg (mul_nonneg hRw (Real.sqrt_nonneg _)) (wTwoNorm_nonneg _ _ _)
    have hv_var : ((m₀ : ℝ) / ((N ^ 2 : ℕ) : ℝ)) * ∑ j : Fin (N ^ 2), ‖v j‖ ^ 2 ≤ σ ^ 2 := by
      rw [e.symm.sum_comp (fun ω ↦ ‖v_pix ω‖ ^ 2)]; push_cast
      have hvar_pix : ∑ ω : Pixel N, ‖v_pix ω‖ ^ 2 ≤ ∑ ω : Pixel N, ‖u ω‖ ^ 2 := by
        simpa only [v_pix, u_mean, card_pixel_eq] using sum_sub_mean_norm_sq_le u
      have hsum_u : ∑ ω : Pixel N, ‖u ω‖ ^ 2 ≤ ((N : ℝ) ^ 2 / (m₀ : ℝ)) ^ 2 * R_w ^ 2 *
          (μ * (r / (N : ℝ) ^ 2)) * wTwoNorm φ w Mat ^ 2 :=
        (sum_le_sum fun ω _ ↦ hu_sq ω).trans_eq (by rw [← mul_sum, wTwoNorm_sq])
      exact (mul_le_mul_of_nonneg_left (hvar_pix.trans hsum_u) (by positivity)).trans_eq (by
        dsimp [σ]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; field_simp)
    have hbnd_eq : bnd = 256 * (σ * Real.sqrt (Real.log (N : ℝ)) + m_inf * Real.log (N : ℝ)) := by
      dsimp [bnd, σ, m_inf]; rw [Real.sqrt_mul (by positivity)]; ring
    have hbnd_pos : 0 < bnd := by
      rw [hbnd_eq]; linarith [mul_pos hm_inf_pos hL_pos,
        mul_nonneg hσ_nn (Real.sqrt_nonneg (Real.log (N : ℝ)))]
    have hbern := probReal_norm_sum_withReplacement_ge_le hσ_ind hσ_unif
      (mul_nonneg (by norm_num) hm_inf_pos.le) (sq_nonneg σ) v hv_sum hv_bdd hv_var
      hbnd_pos.le (Or.inl hbnd_pos)
    have hmeas : MeasurableSet {ω | wTwoNorm φ w (tangentProj S (((N : ℝ) ^ 2 / (m₀ : ℝ)) •
        sampleOpB φ (fun i ↦ Λ i ω) Mat - projB φ Mat)) ≤ bnd} := by
      simp_rw [← hsum_v]; exact (continuous_norm.measurable.comp (measurable_sum _ fun i _ ↦
        measurable_of_pixel (hΛ_unif i) fun α ↦ v (e α))) measurableSet_Iic
    have hexp : Real.exp (-(bnd ^ 2 / 2) / (σ ^ 2 + 2 * m_inf * bnd / 3)) ≤ (N : ℝ) ^ (-22 : ℤ) :=
      hbnd_eq ▸ bernstein_tail_zpow_le (sq_nonneg σ) le_rfl hσ_nn hm_inf_pos hN_ge2
        (by norm_num : (0 : ℝ) < 256) (by norm_num) (by norm_num)
    refine probReal_ge_of_compl_le {ω | bnd ≤ ‖∑ i : Fin m₀, v (σ_idx i ω)‖} hmeas (fun ω hω ↦ ?_)
      (hbern.trans (mul_zpow_add2_le hN_pos (by nlinarith) (Real.exp_nonneg _) hexp))
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, ← hsum_v] at hω ⊢; exact hω.le

/-- General weighted scalar Bennett + union bound for
`wInfNorm φ w (tangentProj S ((N^2 / m₀) B_Λ(Mat) - B(Mat)))` (generalized Lemma 3.8,
`template.tex:749-792`). -/
theorem probReal_wInfNorm_tangentProj_sampleOpB_diff_le_weighted
    {N K n N_p m₀ : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω] {μ_prob : Measure Ω}
    {φ : PatchMap N K n N_p} {z_star : Image N} {r_k : Fin K → ℕ}
    {S : BlockCompactSVD φ z_star r_k} {M ν c_s : ℝ}
    {w : Pixel N → ℝ} {R_w : ℝ} {Λ : Fin m₀ → Ω → Pixel N}
    (hA : PatchInpaintingAssumptions φ z_star S M ν)
    (hN : 2 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n) (hNp : 1 ≤ N_p) (hm0 : 1 ≤ m₀)
    (hcs_pos : 0 < c_s) (hcs_le : c_s ≤ 1)
    (hcs_n : c_s ≤ (n : ℝ) ^ 2 / (N : ℝ) ^ 2) (hcs_Np : c_s ≤ (N_p : ℝ) / (N : ℝ) ^ 2)
    (hw_pos : ∀ ω, 0 < w ω) (hw_ratio : ∀ α ω, w α / w ω ≤ R_w) (hRw : 0 ≤ R_w)
    (hΛ_ind : iIndepFun Λ μ_prob) (hΛ_unif : ∀ i : Fin m₀, IsUniformFintype (Λ i) μ_prob)
    (Mat : LiftedMatrix K n N_p) :
    let μ := 8 * c_s ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν
    let r := (totalRank r_k : ℝ)
    let bnd := 160 * R_w * ((μ * r * Real.sqrt (Real.log (N : ℝ)) /
      Real.sqrt ((m₀ : ℝ) * (N : ℝ) ^ 2)) * wTwoNorm φ w Mat +
      (μ * r * Real.log (N : ℝ) / (m₀ : ℝ)) * wInfNorm φ w Mat)
    1 - (N : ℝ) ^ (-10 : ℤ) ≤
      μ_prob.real {ω | wInfNorm φ w (tangentProj S (((N : ℝ) ^ 2 / (m₀ : ℝ)) •
        sampleOpB φ (fun i ↦ Λ i ω) Mat - projB φ Mat)) ≤ bnd} := by
  intro μ r bnd
  have _ : IsProbabilityMeasure μ_prob := (hΛ_unif ⟨0, hm0⟩).isProbabilityMeasure
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hm0_pos : (0 : ℝ) < m₀ := Nat.cast_pos.mpr (by omega)
  have hμ_pos : 0 < μ := by
    have := hA.M_pos; have := hA.ν_pos; have : (0 : ℝ) < K := Nat.cast_pos.mpr hK; positivity
  have hw_nn (ω) : 0 ≤ w ω := (hw_pos ω).le
  have hbnd_nn : 0 ≤ bnd := by
    have := wTwoNorm_nonneg φ w Mat; have := wInfNorm_nonneg φ hw_nn Mat; positivity
  by_cases hdeg : totalRank r_k = 0 ∨ wInfNorm φ w Mat = 0
  · refine degenerate_sampleOpB_event_ge (fun ω ↦ ?_) hbnd_nn (by positivity)
    rw [tangentProj_sampleOpB_diff_eq_zero_of_deg S hw_pos Mat hdeg, wInfNorm_def]
    simp [frobInner_zero_left]
  · push Not at hdeg
    have hr_pos : 0 < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdeg.1)
    have hwinf_pos : 0 < wInfNorm φ w Mat :=
      lt_of_le_of_ne (wInfNorm_nonneg φ hw_nn Mat) (Ne.symm hdeg.2)
    have hRw_pos : 0 < R_w := by
      have hrr := hw_ratio 0 0; rw [div_self (hw_pos 0).ne'] at hrr; linarith
    let u (α ω : Pixel N) : ℝ := ((N : ℝ) ^ 2 / (m₀ : ℝ)) * w α *
      frobInner (tangentProj S (singleSampleOpB φ ω Mat)) (samplingBasis φ α)
    let X (α : Pixel N) (i : Fin m₀) (ω_prob : Ω) : ℝ :=
      u α (Λ i ω_prob) - ((N : ℝ) ^ 2)⁻¹ * ∑ β : Pixel N, u α β
    have hcoord_eq (α : Pixel N) (ω_prob : Ω) :
        w α * frobInner (tangentProj S (((N : ℝ) ^ 2 / (m₀ : ℝ)) •
          sampleOpB φ (fun i ↦ Λ i ω_prob) Mat - projB φ Mat)) (samplingBasis φ α) =
          ∑ i : Fin m₀, X α i ω_prob := by
      rw [coord_tangentProj_sampleOpB_diff_eq hm0 φ S Mat (fun i ↦ Λ i ω_prob) α, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [X, u, mul_sub, mul_sum, mul_left_comm (w α), mul_assoc]
    have hu_abs (α ω : Pixel N) :
        |u α ω| ≤ (R_w * μ * r / (m₀ : ℝ)) * (w ω * |frobInner Mat (samplingBasis φ ω)|) := by
      dsimp [u]
      rw [singleSampleOpB_def, tangentProj_smul, frobInner_smul_left, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) ^ 2 / (m₀ : ℝ)), abs_of_pos (hw_pos α),
        show ((N : ℝ) ^ 2 / (m₀ : ℝ)) * w α * (|frobInner Mat (samplingBasis φ ω)| *
          |frobInner (tangentProj S (samplingBasis φ ω)) (samplingBasis φ α)|) =
          ((N : ℝ) ^ 2 / (m₀ : ℝ)) * (w α / w ω) *
            |frobInner (tangentProj S (samplingBasis φ ω)) (samplingBasis φ α)| *
            (w ω * |frobInner Mat (samplingBasis φ ω)|) by field_simp [(hw_pos ω).ne']]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hw_nn ω) (abs_nonneg _))
      have hpt : |frobInner (tangentProj S (samplingBasis φ ω)) (samplingBasis φ α)| ≤
          μ * (r / (N : ℝ) ^ 2) := by
        simpa only [μ, r] using abs_frobInner_tangentProj_samplingBasis_le hA (by omega) hK hn hNp
          hcs_pos hcs_le hcs_n hcs_Np ω α
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hw_ratio α ω) (by positivity))
        hpt (abs_nonneg _) (by positivity)).trans_eq (by field_simp)
    let m_inf := (R_w * μ * r / (m₀ : ℝ)) * wInfNorm φ w Mat
    let σ := (R_w * μ * r / Real.sqrt ((m₀ : ℝ) * (N : ℝ) ^ 2)) * wTwoNorm φ w Mat
    have hm_inf_pos : 0 < m_inf := by positivity
    have hσ_nn : 0 ≤ σ := mul_nonneg (by positivity) (wTwoNorm_nonneg _ _ _)
    have hbnd_eq : bnd = 160 * (σ * Real.sqrt (Real.log (N : ℝ)) + m_inf * Real.log (N : ℝ)) := by
      dsimp [bnd, σ, m_inf]; ring
    have halpha_tail (α : Pixel N) :
        μ_prob.real {ω_prob | bnd ≤ |∑ i : Fin m₀, X α i ω_prob|} ≤ 2 * (N : ℝ) ^ (-13 : ℤ) := by
      rw [hbnd_eq]
      refine bennett_pixel_centered_sum_tail_le hN hm0 hΛ_ind hΛ_unif (u α) hm_inf_pos hσ_nn
        (fun ω ↦ (hu_abs α ω).trans (mul_le_mul_of_nonneg_left (le_wInfNorm φ w Mat ω)
          (by positivity))) ?_
      have hsum_u : ∑ ω : Pixel N, u α ω ^ 2 ≤
          (R_w * μ * r / (m₀ : ℝ)) ^ 2 * wTwoNorm φ w Mat ^ 2 := by
        have hsq (ω : Pixel N) : u α ω ^ 2 ≤ (R_w * μ * r / (m₀ : ℝ)) ^ 2 *
            (w ω ^ 2 * frobInner Mat (samplingBasis φ ω) ^ 2) := by
          rw [← sq_abs (u α ω)]
          exact (pow_le_pow_left₀ (abs_nonneg _) (hu_abs α ω) 2).trans_eq
            (by rw [mul_pow, mul_pow (w ω), sq_abs])
        exact (sum_le_sum fun ω _ ↦ hsq ω).trans_eq (by rw [← mul_sum, wTwoNorm_sq])
      exact (mul_le_mul_of_nonneg_left hsum_u (by positivity)).trans_eq (by
        dsimp [σ]; rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by positivity)]; field_simp)
    have habs_coord (α : Pixel N) (ω_prob : Ω) :
        w α * |frobInner (tangentProj S (((N : ℝ) ^ 2 / (m₀ : ℝ)) •
          sampleOpB φ (fun i ↦ Λ i ω_prob) Mat - projB φ Mat)) (samplingBasis φ α)| =
          |∑ i : Fin m₀, X α i ω_prob| := by
      rw [← hcoord_eq α ω_prob, abs_mul, abs_of_pos (hw_pos α)]
    have hset_eq : {ω_prob | wInfNorm φ w (tangentProj S (((N : ℝ) ^ 2 / (m₀ : ℝ)) •
        sampleOpB φ (fun i ↦ Λ i ω_prob) Mat - projB φ Mat)) ≤ bnd} =
        ⋂ α : Pixel N, {ω_prob | |∑ i : Fin m₀, X α i ω_prob| ≤ bnd} := by
      ext ω_prob; simp only [wInfNorm_def, sup'_le_iff, mem_univ, forall_true_left,
        Set.mem_iInter, Set.mem_ofPred_eq, habs_coord]
    have hmeas : MeasurableSet {ω_prob | wInfNorm φ w (tangentProj S (((N : ℝ) ^ 2 / (m₀ : ℝ)) •
        sampleOpB φ (fun i ↦ Λ i ω_prob) Mat - projB φ Mat)) ≤ bnd} := by
      rw [hset_eq]; exact MeasurableSet.iInter fun α ↦ (continuous_abs.measurable.comp
        (measurable_sum _ fun i _ ↦ measurable_of_pixel (hΛ_unif i)
          (fun ω ↦ u α ω - ((N : ℝ) ^ 2)⁻¹ * ∑ β : Pixel N, u α β))) measurableSet_Iic
    refine probReal_ge_of_compl_le
      (⋃ α : Pixel N, {ω_prob | bnd ≤ |∑ i : Fin m₀, X α i ω_prob|}) hmeas
      (fun ω_prob hω ↦ by
        rw [hset_eq, Set.compl_iInter] at hω
        simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
        obtain ⟨α, hα⟩ := hω; exact ⟨α, hα.le⟩) ?_
    have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    calc μ_prob.real (⋃ α : Pixel N, {ω_prob | bnd ≤ |∑ i : Fin m₀, X α i ω_prob|})
        ≤ ∑ α : Pixel N, μ_prob.real {ω_prob | bnd ≤ |∑ i : Fin m₀, X α i ω_prob|} :=
          measureReal_iUnion_fintype_le _
      _ ≤ 2 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-13 : ℤ) := (sum_le_sum fun α _ ↦ halpha_tail α).trans_eq
          (by rw [sum_const, card_univ, nsmul_eq_mul, card_pixel_eq]; ring)
      _ ≤ (N : ℝ) ^ 3 * (N : ℝ) ^ (-13 : ℤ) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (zpow_nonneg hN_pos.le _)
      _ = (N : ℝ) ^ (-10 : ℤ) := by
          rw [show (N : ℝ) ^ 3 = (N : ℝ) ^ (3 : ℤ) by norm_cast, ← zpow_add₀ hN_pos.ne']; norm_num

/-! ### 4. Literal Weighted Paper Lemmas (Lemmas 3.6, 3.7, 3.8) -/

/-- Literal Lemma 3.6 (`lemma:estofbm:general`, `template.tex:667-695`),
with `w = b_ω`, `B_w = 1`. -/
theorem probReal_specNorm_sampleOpB_diff_le
    {N K n N_p m₀ : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω] {μ_prob : Measure Ω}
    (φ : PatchMap N K n N_p) {Λ : Fin m₀ → Ω → Pixel N}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n) (hNp : 1 ≤ N_p) (hm0 : 1 ≤ m₀)
    (hΛ_ind : iIndepFun Λ μ_prob) (hΛ_unif : ∀ i : Fin m₀, IsUniformFintype (Λ i) μ_prob)
    (Mat : LiftedMatrix K n N_p) :
    let N1 := K * n ^ 2
    let N2 := K * N_p
    let bnd := 32 * (Real.sqrt ((N : ℝ) ^ 2 * Real.log (N1 + N2 : ℝ) / (m₀ : ℝ)) *
      bTwoNorm φ Mat + ((N : ℝ) ^ 2 * Real.log (N1 + N2 : ℝ) / (m₀ : ℝ)) * bInfNorm φ Mat)
    1 - (N1 + N2 : ℝ) ^ (-10 : ℤ) ≤
      μ_prob.real {ω | specNorm (((N : ℝ) ^ 2 / (m₀ : ℝ)) •
        sampleOpB φ (fun i ↦ Λ i ω) Mat - projB φ Mat) ≤ bnd} := by
  simpa only [mul_one, wTwoNorm_basisOpNorm_eq_bTwoNorm, wInfNorm_basisOpNorm_eq_bInfNorm] using
    probReal_specNorm_sampleOpB_diff_le_weighted (w := basisOpNorm φ) (B_w := 1)
      hN hK hn hNp hm0 (basisOpNorm_nonneg φ) (fun ω ↦ (one_mul _).ge) zero_le_one
      hΛ_ind hΛ_unif Mat

/-- Literal Lemma 3.7 (`lemtwo:general`, `template.tex:697-747`), with `w = b_ω`, `R_w = 4 √M`. -/
theorem probReal_bTwoNorm_tangentProj_sampleOpB_diff_le
    {N K n N_p m₀ : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω] {μ_prob : Measure Ω}
    {φ : PatchMap N K n N_p} {z_star : Image N} {r_k : Fin K → ℕ}
    {S : BlockCompactSVD φ z_star r_k} {M ν c_s : ℝ} {Λ : Fin m₀ → Ω → Pixel N}
    (hA : PatchInpaintingAssumptions φ z_star S M ν)
    (hN : 2 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n) (hNp : 1 ≤ N_p) (hm0 : 1 ≤ m₀)
    (hcs_pos : 0 < c_s) (hcs_le : c_s ≤ 1)
    (hcs_n : c_s ≤ (n : ℝ) ^ 2 / (N : ℝ) ^ 2) (hcs_Np : c_s ≤ (N_p : ℝ) / (N : ℝ) ^ 2)
    (hΛ_ind : iIndepFun Λ μ_prob) (hΛ_unif : ∀ i : Fin m₀, IsUniformFintype (Λ i) μ_prob)
    (Mat : LiftedMatrix K n N_p) :
    let μ := 8 * c_s ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν
    let r := (totalRank r_k : ℝ)
    let bnd := 1024 * (Real.sqrt ((m₀ : ℝ)⁻¹ * M * μ * r * Real.log (N : ℝ)) * bTwoNorm φ Mat +
      ((N : ℝ) ^ 2 / (m₀ : ℝ)) * Real.sqrt (M * μ * (r / (N : ℝ) ^ 2)) *
        Real.log (N : ℝ) * bInfNorm φ Mat)
    1 - (N : ℝ) ^ (-20 : ℤ) ≤
      μ_prob.real {ω | bTwoNorm φ (tangentProj S (((N : ℝ) ^ 2 / (m₀ : ℝ)) •
        sampleOpB φ (fun i ↦ Λ i ω) Mat - projB φ Mat)) ≤ bnd} := by
  intro μ r bnd
  have hw := probReal_wTwoNorm_tangentProj_sampleOpB_diff_le_weighted hA hN hK hn hNp hm0
    hcs_pos hcs_le hcs_n hcs_Np (basisOpNorm_pos hA) (basisOpNorm_div_le hA)
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hΛ_ind hΛ_unif Mat
  simp only [wTwoNorm_basisOpNorm_eq_bTwoNorm, wInfNorm_basisOpNorm_eq_bInfNorm] at hw
  have h1 : Real.sqrt M * Real.sqrt ((m₀ : ℝ)⁻¹ * μ * r * Real.log (N : ℝ)) =
      Real.sqrt ((m₀ : ℝ)⁻¹ * M * μ * r * Real.log (N : ℝ)) := by
    rw [← Real.sqrt_mul hA.M_pos.le]; congr 1; ring
  have h2 : Real.sqrt M * Real.sqrt (μ * (r / (N : ℝ) ^ 2)) =
      Real.sqrt (M * μ * (r / (N : ℝ) ^ 2)) := by
    rw [← Real.sqrt_mul hA.M_pos.le]; congr 1; ring
  have hbnd_eq : 256 * (4 * Real.sqrt M) * (Real.sqrt ((m₀ : ℝ)⁻¹ * μ * r * Real.log (N : ℝ)) *
      bTwoNorm φ Mat + ((N : ℝ) ^ 2 / (m₀ : ℝ)) * Real.sqrt (μ * (r / (N : ℝ) ^ 2)) *
        Real.log (N : ℝ) * bInfNorm φ Mat) = bnd := by dsimp [bnd]; rw [← h1, ← h2]; ring
  dsimp only [μ, r] at hbnd_eq; simpa only [hbnd_eq] using hw

/-- Literal Lemma 3.8 (`lemthree:general`, `template.tex:749-792`), with `w = b_ω`,
`R_w = 4 √M ≤ 4 M`. -/
theorem probReal_bInfNorm_tangentProj_sampleOpB_diff_le
    {N K n N_p m₀ : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω] {μ_prob : Measure Ω}
    {φ : PatchMap N K n N_p} {z_star : Image N} {r_k : Fin K → ℕ}
    {S : BlockCompactSVD φ z_star r_k} {M ν c_s : ℝ} {Λ : Fin m₀ → Ω → Pixel N}
    (hA : PatchInpaintingAssumptions φ z_star S M ν)
    (hN : 2 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n) (hNp : 1 ≤ N_p) (hm0 : 1 ≤ m₀)
    (hcs_pos : 0 < c_s) (hcs_le : c_s ≤ 1)
    (hcs_n : c_s ≤ (n : ℝ) ^ 2 / (N : ℝ) ^ 2) (hcs_Np : c_s ≤ (N_p : ℝ) / (N : ℝ) ^ 2)
    (hΛ_ind : iIndepFun Λ μ_prob) (hΛ_unif : ∀ i : Fin m₀, IsUniformFintype (Λ i) μ_prob)
    (Mat : LiftedMatrix K n N_p) :
    let μ := 8 * c_s ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν
    let r := (totalRank r_k : ℝ)
    let bnd := 640 * ((M * μ * r * Real.sqrt (Real.log (N : ℝ)) /
      Real.sqrt ((m₀ : ℝ) * (N : ℝ) ^ 2)) * bTwoNorm φ Mat +
      (M * μ * r * Real.log (N : ℝ) / (m₀ : ℝ)) * bInfNorm φ Mat)
    1 - (N : ℝ) ^ (-10 : ℤ) ≤
      μ_prob.real {ω | bInfNorm φ (tangentProj S (((N : ℝ) ^ 2 / (m₀ : ℝ)) •
        sampleOpB φ (fun i ↦ Λ i ω) Mat - projB φ Mat)) ≤ bnd} := by
  intro μ r bnd
  have _ : IsProbabilityMeasure μ_prob := (hΛ_unif ⟨0, hm0⟩).isProbabilityMeasure
  have hM_ge1 : 1 ≤ M := by
    have := hA.occurrence_ratio 0 0
    have : (0 : ℝ) < (pixelOccurrence φ 0 : ℝ) := Nat.cast_pos.mpr (hA.occurrence_pos 0); nlinarith
  have hsqrtM_le : Real.sqrt M ≤ M := Real.sqrt_le_iff.mpr ⟨hA.M_pos.le, by nlinarith⟩
  have hw := probReal_wInfNorm_tangentProj_sampleOpB_diff_le_weighted hA hN hK hn hNp hm0
    hcs_pos hcs_le hcs_n hcs_Np (basisOpNorm_pos hA) (basisOpNorm_div_le hA)
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hΛ_ind hΛ_unif Mat
  simp only [wTwoNorm_basisOpNorm_eq_bTwoNorm, wInfNorm_basisOpNorm_eq_bInfNorm] at hw
  refine hw.trans (measureReal_mono fun ω hω ↦ ?_)
  dsimp only [Set.mem_ofPred_eq] at hω ⊢
  let term := (μ * r * Real.sqrt (Real.log (N : ℝ)) / Real.sqrt ((m₀ : ℝ) * (N : ℝ) ^ 2)) *
    bTwoNorm φ Mat + (μ * r * Real.log (N : ℝ) / (m₀ : ℝ)) * bInfNorm φ Mat
  have hterm_nn : 0 ≤ term := by
    have := hA.M_pos.le; have := hA.ν_pos.le; have := bTwoNorm_nonneg φ Mat
    have := bInfNorm_nonneg φ Mat
    have hL_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    positivity
  exact hω.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrtM_le
    (by norm_num : (0 : ℝ) ≤ 640)) hterm_nn).trans_eq' (by dsimp [bnd, term]; ring) |>.trans_eq
    (by dsimp [bnd, term]; ring))

/-! ### 5. Sharp Unweighted Specializations (`w = 1`) -/

/-- Sharp unweighted Matrix Bernstein bound (`w = 1`, `B_w = 4 √(M N^2 / (K N_p n^2))`). -/
theorem probReal_specNorm_sampleOpB_diff_le_unweighted
    {N K n N_p m₀ : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω] {μ_prob : Measure Ω}
    {φ : PatchMap N K n N_p} {z_star : Image N} {r_k : Fin K → ℕ}
    {S : BlockCompactSVD φ z_star r_k} {M ν : ℝ} {Λ : Fin m₀ → Ω → Pixel N}
    (hA : PatchInpaintingAssumptions φ z_star S M ν)
    (hN : 1 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n) (hNp : 1 ≤ N_p) (hm0 : 1 ≤ m₀)
    (hΛ_ind : iIndepFun Λ μ_prob) (hΛ_unif : ∀ i : Fin m₀, IsUniformFintype (Λ i) μ_prob)
    (Mat : LiftedMatrix K n N_p) :
    let N1 := K * n ^ 2
    let N2 := K * N_p
    let B_1 := 4 * Real.sqrt ((M * (N : ℝ) ^ 2) / (K * N_p * n ^ 2 : ℝ))
    let bnd := 32 * B_1 * (Real.sqrt ((N : ℝ) ^ 2 * Real.log (N1 + N2 : ℝ) / (m₀ : ℝ)) *
      wTwoNorm φ (fun _ ↦ 1) Mat +
      ((N : ℝ) ^ 2 * Real.log (N1 + N2 : ℝ) / (m₀ : ℝ)) * wInfNorm φ (fun _ ↦ 1) Mat)
    1 - (N1 + N2 : ℝ) ^ (-10 : ℤ) ≤
      μ_prob.real {ω | specNorm (((N : ℝ) ^ 2 / (m₀ : ℝ)) •
        sampleOpB φ (fun i ↦ Λ i ω) Mat - projB φ Mat) ≤ bnd} :=
  probReal_specNorm_sampleOpB_diff_le_weighted hN hK hn hNp hm0 (fun _ ↦ zero_le_one)
    (fun ω ↦ by rw [mul_one]; exact basisOpNorm_le_upper hA hN hK hn hNp ω)
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hΛ_ind hΛ_unif Mat

/-- Sharp unweighted Vector Bernstein bound (`w = 1`, `R_w = 1`). -/
theorem probReal_uTwoNorm_tangentProj_sampleOpB_diff_le
    {N K n N_p m₀ : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω] {μ_prob : Measure Ω}
    {φ : PatchMap N K n N_p} {z_star : Image N} {r_k : Fin K → ℕ}
    {S : BlockCompactSVD φ z_star r_k} {M ν c_s : ℝ} {Λ : Fin m₀ → Ω → Pixel N}
    (hA : PatchInpaintingAssumptions φ z_star S M ν)
    (hN : 2 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n) (hNp : 1 ≤ N_p) (hm0 : 1 ≤ m₀)
    (hcs_pos : 0 < c_s) (hcs_le : c_s ≤ 1)
    (hcs_n : c_s ≤ (n : ℝ) ^ 2 / (N : ℝ) ^ 2) (hcs_Np : c_s ≤ (N_p : ℝ) / (N : ℝ) ^ 2)
    (hΛ_ind : iIndepFun Λ μ_prob) (hΛ_unif : ∀ i : Fin m₀, IsUniformFintype (Λ i) μ_prob)
    (Mat : LiftedMatrix K n N_p) :
    let μ := 8 * c_s ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν
    let r := (totalRank r_k : ℝ)
    let bnd := 256 * (Real.sqrt ((m₀ : ℝ)⁻¹ * μ * r * Real.log (N : ℝ)) *
      wTwoNorm φ (fun _ ↦ 1) Mat + ((N : ℝ) ^ 2 / (m₀ : ℝ)) *
        Real.sqrt (μ * (r / (N : ℝ) ^ 2)) * Real.log (N : ℝ) * wInfNorm φ (fun _ ↦ 1) Mat)
    1 - (N : ℝ) ^ (-20 : ℤ) ≤
      μ_prob.real {ω | wTwoNorm φ (fun _ ↦ 1) (tangentProj S (((N : ℝ) ^ 2 / (m₀ : ℝ)) •
        sampleOpB φ (fun i ↦ Λ i ω) Mat - projB φ Mat)) ≤ bnd} := by
  simpa only [mul_one] using
    probReal_wTwoNorm_tangentProj_sampleOpB_diff_le_weighted (w := fun _ ↦ 1) (R_w := 1)
      hA hN hK hn hNp hm0 hcs_pos hcs_le hcs_n hcs_Np (fun _ ↦ zero_lt_one)
      (fun _ _ ↦ by norm_num) zero_le_one hΛ_ind hΛ_unif Mat

/-- Sharp unweighted Bennett + union bound (`w = 1`, `R_w = 1`). -/
theorem probReal_uInfNorm_tangentProj_sampleOpB_diff_le
    {N K n N_p m₀ : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω] {μ_prob : Measure Ω}
    {φ : PatchMap N K n N_p} {z_star : Image N} {r_k : Fin K → ℕ}
    {S : BlockCompactSVD φ z_star r_k} {M ν c_s : ℝ} {Λ : Fin m₀ → Ω → Pixel N}
    (hA : PatchInpaintingAssumptions φ z_star S M ν)
    (hN : 2 ≤ N) (hK : 1 ≤ K) (hn : 1 ≤ n) (hNp : 1 ≤ N_p) (hm0 : 1 ≤ m₀)
    (hcs_pos : 0 < c_s) (hcs_le : c_s ≤ 1)
    (hcs_n : c_s ≤ (n : ℝ) ^ 2 / (N : ℝ) ^ 2) (hcs_Np : c_s ≤ (N_p : ℝ) / (N : ℝ) ^ 2)
    (hΛ_ind : iIndepFun Λ μ_prob) (hΛ_unif : ∀ i : Fin m₀, IsUniformFintype (Λ i) μ_prob)
    (Mat : LiftedMatrix K n N_p) :
    let μ := 8 * c_s ^ (-2 : ℤ) * M * (K : ℝ)⁻¹ * ν
    let r := (totalRank r_k : ℝ)
    let bnd := 160 * ((μ * r * Real.sqrt (Real.log (N : ℝ)) /
      Real.sqrt ((m₀ : ℝ) * (N : ℝ) ^ 2)) * wTwoNorm φ (fun _ ↦ 1) Mat +
      (μ * r * Real.log (N : ℝ) / (m₀ : ℝ)) * wInfNorm φ (fun _ ↦ 1) Mat)
    1 - (N : ℝ) ^ (-10 : ℤ) ≤
      μ_prob.real {ω | wInfNorm φ (fun _ ↦ 1) (tangentProj S (((N : ℝ) ^ 2 / (m₀ : ℝ)) •
        sampleOpB φ (fun i ↦ Λ i ω) Mat - projB φ Mat)) ≤ bnd} := by
  simpa only [mul_one] using
    probReal_wInfNorm_tangentProj_sampleOpB_diff_le_weighted (w := fun _ ↦ 1) (R_w := 1)
      hA hN hK hn hNp hm0 hcs_pos hcs_le hcs_n hcs_Np (fun _ ↦ zero_lt_one)
      (fun _ _ ↦ by norm_num) zero_le_one hΛ_ind hΛ_unif Mat

end

end

end Papers.arxiv_2309_01328
