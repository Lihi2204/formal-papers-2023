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

public import Papers.arxiv_2311_02423.MirrorStep

/-!
# Full-Information Matrix Multiplicative Weights and Zero-Sum Duality Gap Erratum

Section 3 (`Body/MMW.tex:10-71`) and zero-sum duality gaps (`Body/Prelims.tex:256-276`) of
`arXiv:2311.02423v1`:
1. **Gradient bound & Theorem 1 (`thm:JW`)**: `norm_sq_projTraceless_payoffGrad_le_of_isZeroSum`,
   `fullMMWGrad`, `fullMMWDualSeq`, `fullMMWPrimalSeq`, `fullMMWPrimalSeq_eq_projTraceless`,
   `anchoredGap_ergodicAvg_fullMMW_le`, `saddleGap_ergodicAvg_fullMMW_le`,
   `isEpsNashEquilibrium_ergodicAvg_fullMMW`.
2. **Prelims erratum (`Body/Prelims.tex:270-275`) & witness**: `matchingPenniesGame`, duality-gap
   bounds, `exists_anchoredGap_eq_zero_not_isNashEquilibrium`,
   `exists_isEpsNashEquilibrium_not_saddleGap_le`, and `exists_nontrivial_fullMMW_thmJW_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_02423

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Section 1: Gradient Norm Bound from Joint Lipschitzness -/

section GradientBound

private lemma abs_re_dotProduct_mulVec_le_frobenius {m : Type*} [Fintype m]
    (Z : Matrix m m ℂ) (x : m → ℂ) :
    |RCLike.re (star x ⬝ᵥ Z.mulVec x)| ≤ ‖Z‖ * RCLike.re (star x ⬝ᵥ x) := by
  have hre : RCLike.re (star x ⬝ᵥ x) = ∑ a, ‖x a‖ ^ 2 := by
    simp [dotProduct, RCLike.re_to_complex, Complex.conj_mul', ← Complex.ofReal_pow]
  have h2 : ‖star x ⬝ᵥ Z.mulVec x‖ ≤ ∑ a, ∑ b, ‖Z a b‖ * (‖x a‖ * ‖x b‖) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun a _ ↦ (norm_sum_le _ _).trans <|
      Finset.sum_le_sum fun b _ ↦ le_of_eq <| by simp only [norm_mul, norm_star]; ring
  have h3 : (∑ a, ∑ b, ‖Z a b‖ * (‖x a‖ * ‖x b‖)) ^ 2 ≤
      ‖Z‖ ^ 2 * (RCLike.re (star x ⬝ᵥ x)) ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq, hre, sq (∑ a, ‖x a‖ ^ 2), Finset.sum_mul_sum]
    simp only [Complex.normSq_eq_norm_sq,
      show ∀ a b : m, ‖x a‖ ^ 2 * ‖x b‖ ^ 2 = (‖x a‖ * ‖x b‖) ^ 2 from fun _ _ ↦ by ring]
    simpa only [Fintype.sum_prod_type] using Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (m × m)) (fun p ↦ ‖Z p.1 p.2‖) (fun p ↦ ‖x p.1‖ * ‖x p.2‖)
  exact (RCLike.abs_re_le_norm _).trans <| h2.trans <| by
    nlinarith [h3, show 0 ≤ ‖Z‖ * RCLike.re (star x ⬝ᵥ x) by rw [hre]; positivity,
      show 0 ≤ ∑ a : m, ∑ b : m, ‖Z a b‖ * (‖x a‖ * ‖x b‖) by positivity]

private lemma isDensityMatrix_add_real_smul_tangent {m : Type*} [Fintype m] [DecidableEq m]
    {M Z : Matrix m m ℂ} {μ : ℝ} (hM_den : M.IsDensityMatrix)
    (hM_sub : (M - μ • (1 : Matrix m m ℂ)).PosSemidef) (hZ : Z ∈ tangentSpace m) {t : ℝ}
    (ht : |t| * ‖Z‖ ≤ μ) : (M + t • Z).IsDensityMatrix := by
  have hZ_tan := mem_tangentSpace_iff.mp hZ
  have hsumH := hM_den.isHermitian.add (hZ_tan.1.smul (IsSelfAdjoint.all t))
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsumH fun x ↦ ?_,
    by rw [Matrix.trace_add, Matrix.trace_smul, hM_den.trace, hZ_tan.2, smul_zero, add_zero]⟩
  have hx_nn := hM_sub.re_dotProduct_nonneg x
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, map_sub, RCLike.smul_re] at hx_nn
  have hx_norm_nn : 0 ≤ RCLike.re (star x ⬝ᵥ x) := by
    simpa using (Matrix.PosSemidef.one (n := m) (R := ℂ)).re_dotProduct_nonneg x
  have hre_add : RCLike.re (star x ⬝ᵥ (M + t • Z).mulVec x) =
      RCLike.re (star x ⬝ᵥ M.mulVec x) + t * RCLike.re (star x ⬝ᵥ Z.mulVec x) := by
    simp [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
  have hZmul : |t| * |RCLike.re (star x ⬝ᵥ Z.mulVec x)| ≤ μ * RCLike.re (star x ⬝ᵥ x) :=
    (mul_le_mul_of_nonneg_left (abs_re_dotProduct_mulVec_le_frobenius Z x) (abs_nonneg t)).trans
      <| by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ht hx_norm_nn
  have hneg := (neg_le_abs (t * RCLike.re (star x ⬝ᵥ Z.mulVec x))).trans_eq (abs_mul _ _)
  rw [Complex.nonneg_iff, ← RCLike.re_to_complex]; exact ⟨by linarith,
    (Complex.conj_eq_iff_im.mp (by simpa using hsumH.star_dotProduct_mulVec_comm x x)).symm⟩

private lemma re_trace_projTraceless_mul_self_eq_mul_orig {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    RCLike.re (projTraceless A * A).trace = ‖projTraceless A‖ ^ 2 := by
  have htan := mem_tangentSpace_iff.mp (projTraceless_mem_tangentSpace A)
  have hself : RCLike.re (projTraceless A * projTraceless A).trace = ‖projTraceless A‖ ^ 2 := by
    have h := inner_self_eq_norm_sq (𝕜 := ℂ) (projTraceless A)
    rwa [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, htan.1.eq] at h
  nth_rw 2 [show A = projTraceless A + ((Fintype.card m : ℝ)⁻¹ * RCLike.re A.trace) • 1 by
    rw [projTraceless_of_isHermitian hA]; abel]
  simp [mul_add, htan.2, hself]

/-- **Gradient norm bound from joint Lipschitzness**: in a 2-player zero-sum quantum game whose
expected payoffs are `G_lip`-Lipschitz on `jointSpectraplex d`,
`‖projTraceless (G.payoffGrad 0 X)‖ ^ 2 + ‖projTraceless (G.payoffGrad 1 X)‖ ^ 2 ≤ G_lip ^ 2`. -/
theorem norm_sq_projTraceless_payoffGrad_le_of_isZeroSum {d : Fin 2 → Type*} [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] [∀ i, Nonempty (d i)] {Outcomes : Type*} [Fintype Outcomes]
    {G : QuantumGame (Fin 2) d Outcomes} (hZS : G.IsZeroSum) {G_lip : ℝ}
    (hLip : ∀ i, ∀ X ∈ jointSpectraplex d, ∀ X' ∈ jointSpectraplex d,
      |G.expectedPayoff i X - G.expectedPayoff i X'| ≤ G_lip * ‖X - X'‖)
    {X : JointMatrix d} (hX : X ∈ jointSpectraplex d) :
    ‖projTraceless (G.payoffGrad 0 X)‖ ^ 2 + ‖projTraceless (G.payoffGrad 1 X)‖ ^ 2 ≤
      G_lip ^ 2 := by
  let M_of (ε : ℝ) : JointMatrix d := WithLp.toLp 2 fun i ↦
    (1 - ε) • X i + ε • ((Fintype.card (d i) : ℝ)⁻¹ • (1 : Matrix (d i) (d i) ℂ))
  have h_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ‖projTraceless (G.payoffGrad 0 (M_of ε))‖ ^ 2 +
      ‖projTraceless (G.payoffGrad 1 (M_of ε))‖ ^ 2 ≤ G_lip ^ 2 := by
    intro ε ⟨hε0, hε1⟩; set M := M_of ε
    have hM_mem : M ∈ jointSpectraplex d := mem_jointSpectraplex_of_forall fun i ↦
      mem_spectraplex_iff.mp <| convex_spectraplex (d i)
        (mem_spectraplex_iff.mpr (isDensityMatrix_of_mem_jointSpectraplex hX i))
        (mem_spectraplex_iff.mpr Matrix.isDensityMatrix_inv_card_smul_one)
        (sub_nonneg.mpr hε1.le) hε0.le (by ring)
    set Z0 := projTraceless (G.payoffGrad 0 M); set Z1 := projTraceless (G.payoffGrad 1 M)
    set Z : JointMatrix d := WithLp.toLp 2 (fun i : Fin 2 ↦ match i with | 0 => Z0 | 1 => -Z1)
    have hZ_tan : ∀ i, Z i ∈ tangentSpace (d i) := by
      have hz1 := mem_tangentSpace_iff.mp (projTraceless_mem_tangentSpace (G.payoffGrad 1 M))
      exact Fin.forall_fin_two.mpr ⟨projTraceless_mem_tangentSpace _, mem_tangentSpace_iff.mpr
        ⟨hz1.1.neg, by rw [show Z 1 = -Z1 from rfl, Matrix.trace_neg, hz1.2, neg_zero]⟩⟩
    have hZ_norm_sq : ‖Z‖ ^ 2 = ‖Z0‖ ^ 2 + ‖Z1‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [show Z 0 = Z0 from rfl, show Z 1 = -Z1 from rfl]
    by_cases hZ0 : ‖Z‖ = 0
    · rw [show ‖Z0‖ ^ 2 + ‖Z1‖ ^ 2 = 0 by rw [← hZ_norm_sq, hZ0]; norm_num]; exact sq_nonneg _
    · have hZ_pos : 0 < ‖Z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hZ0)
      let μ : ℝ := min (ε / Fintype.card (d 0)) (ε / Fintype.card (d 1))
      have hμ_pos : 0 < μ := by positivity
      have hM_sub (i) : (M i - μ • (1 : Matrix (d i) (d i) ℂ)).PosSemidef := by
        rw [show M i - μ • (1 : Matrix (d i) (d i) ℂ) = (1 - ε) • X i + (ε / Fintype.card (d i) -
            μ) • (1 : Matrix (d i) (d i) ℂ) by
          simp only [M, M_of, smul_smul, div_eq_mul_inv, sub_smul]; ext a b
          simp [sub_eq_add_neg]; ring]
        exact ((isDensityMatrix_of_mem_jointSpectraplex hX i).posSemidef.smul
          (sub_nonneg.mpr hε1.le)).add (Matrix.PosSemidef.one.smul
          (sub_nonneg.mpr (by fin_cases i <;> simp [μ])))
      have hM_pert (t : ℝ) (ht0 : 0 < t) (ht_bound : t * max ‖Z0‖ ‖Z1‖ ≤ μ) :
          M + t • Z ∈ jointSpectraplex d := mem_jointSpectraplex_of_forall fun i ↦
        isDensityMatrix_add_real_smul_tangent (isDensityMatrix_of_mem_jointSpectraplex hM_mem i)
          (hM_sub i) (hZ_tan i) (by
            rw [abs_of_pos ht0]; refine (mul_le_mul_of_nonneg_left ?_ ht0.le).trans ht_bound
            fin_cases i <;> simp [show Z 0 = Z0 from rfl, show Z 1 = -Z1 from rfl])
      have hM_herm (j) := (isDensityMatrix_of_mem_jointSpectraplex hM_mem j).isHermitian
      have hquad_id (t : ℝ) : G.expectedPayoff 0 (M + t • Z) - G.expectedPayoff 0 M =
          t * ‖Z‖ ^ 2 + t ^ 2 * RCLike.re (G.payoffOp 0 * tensorProfile (fun j ↦ Z j)).trace := by
        have htp : tensorProfile (fun j ↦ (M + t • Z) j) = tensorProfile M.ofLp +
            t • tensorProfile (Function.update M.ofLp 0 (Z 0)) +
            t • tensorProfile (Function.update M.ofLp 1 (Z 1)) +
            (t ^ 2) • tensorProfile Z.ofLp := by
          ext a b; simp only [tensorProfile_apply, Fin.prod_univ_two, PiLp.add_apply,
            PiLp.smul_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
            Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
            Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]; push_cast; ring
        have htr0 :
            RCLike.re (G.payoffOp 0 * tensorProfile (Function.update M.ofLp 0 (Z 0))).trace =
              ‖Z0‖ ^ 2 := by
          rw [← G.trace_mul_payoffGrad 0 M (Z 0), show Z 0 = Z0 from rfl]
          exact re_trace_projTraceless_mul_self_eq_mul_orig (G.payoffGrad_isHermitian 0 hM_herm)
        have htr1 :
            RCLike.re (G.payoffOp 0 * tensorProfile (Function.update M.ofLp 1 (Z 1))).trace =
              ‖Z1‖ ^ 2 := by
          let P1 : JointMatrix d := WithLp.toLp 2 (Function.update M.ofLp 1 (Z 1))
          have h1 := G.expectedPayoff_update_eq_re_trace_mul_payoffGrad 1 M (Z 1)
          rw [← neg_inj, ← QuantumGame.IsZeroSum.apply G hZS P1,
            G.expectedPayoff_eq_re_trace_payoffOp] at h1
          change RCLike.re (G.payoffOp 0 * tensorProfile P1.ofLp).trace = _ at h1
          rw [h1, show Z 1 = -Z1 from rfl, neg_mul, Matrix.trace_neg, map_neg, neg_neg]
          exact re_trace_projTraceless_mul_self_eq_mul_orig (G.payoffGrad_isHermitian 1 hM_herm)
        rw [G.expectedPayoff_eq_re_trace_payoffOp, G.expectedPayoff_eq_re_trace_payoffOp, htp]
        simp only [mul_add, mul_smul_comm, Matrix.trace_add, Matrix.trace_smul, map_add,
          RCLike.smul_re, htr0, htr1, hZ_norm_sq]; ring
      set C2 : ℝ := |RCLike.re (G.payoffOp 0 * tensorProfile (fun j ↦ Z j)).trace|
      have hmax_pos : 0 < max ‖Z0‖ ‖Z1‖ := lt_max_iff.mpr <| by
        by_contra! h; apply hZ0; rw [← sq_eq_zero_iff, hZ_norm_sq]
        nlinarith [norm_nonneg Z0, norm_nonneg Z1]
      have h_le_lim : ‖Z‖ ^ 2 ≤ G_lip * ‖Z‖ := by
        have hne : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsGT_neBot 0
        have htend : Filter.Tendsto (fun t : ℝ ↦ G_lip * ‖Z‖ + t * C2)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (G_lip * ‖Z‖)) := by
          simpa using
            tendsto_const_nhds.add ((continuousWithinAt_id (x := (0 : ℝ))).mul tendsto_const_nhds)
        refine ge_of_tendsto htend ?_
        filter_upwards [Ioo_mem_nhdsGT (div_pos hμ_pos hmax_pos)] with t ⟨ht0, htm⟩
        have hdiff_lip := hLip 0 (M + t • Z) (hM_pert t ht0 ((lt_div_iff₀ hmax_pos).mp htm).le) M
          hM_mem
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht0] at hdiff_lip
        have hre_ge : t * ‖Z‖ ^ 2 - t ^ 2 * C2 ≤
            G.expectedPayoff 0 (M + t • Z) - G.expectedPayoff 0 M := by
          rw [hquad_id t]; linarith [mul_le_mul_of_nonneg_left (neg_abs_le
            (RCLike.re (G.payoffOp 0 * tensorProfile (fun j ↦ Z j)).trace)) (sq_nonneg t)]
        exact le_of_mul_le_mul_left (by linarith [(le_abs_self _).trans hdiff_lip]) ht0
      have hZ_le : ‖Z‖ ≤ G_lip := by nlinarith
      simpa [hZ_norm_sq] using show ‖Z‖ ^ 2 ≤ G_lip ^ 2 by nlinarith [hZ_pos.le.trans hZ_le]
  have hM_cont : Continuous M_of := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))
  have hpt (j : Fin 2) : Continuous (fun ε ↦ projTraceless (G.payoffGrad j (M_of ε))) :=
    (⟨⟨projTraceless, projTraceless_add⟩, projTraceless_smul⟩ : Matrix (d j) (d j) ℂ →ₗ[ℝ]
      Matrix (d j) (d j) ℂ).continuous_of_finiteDimensional.comp
      ((G.continuous_payoffGrad j).comp hM_cont)
  have hne : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsGT_neBot 0
  simpa [show M_of 0 = X by ext i; simp [M_of]] using le_of_tendsto ((((hpt 0).norm.pow 2).add
    ((hpt 1).norm.pow 2)).continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
    (by filter_upwards [Ioo_mem_nhdsGT one_pos] using h_eps)

end GradientBound

/-! ### Section 2: Full-Information `(MMW)` Iterates and Theorem 1 (`thm:JW`) -/

private lemma mmwDualSeq_isHermitian {ι : Type*} {d : ι → Type*} {Y₀ : JointMatrix d}
    {V : ℕ → JointMatrix d} (γ : ℕ → ℝ) (hY₀ : ∀ i, (Y₀ i).IsHermitian)
    (hV : ∀ s i, (V s i).IsHermitian) : ∀ t i, (mmwDualSeq Y₀ γ V t i).IsHermitian := fun t ↦ by
  induction t with
  | zero => intro i; rw [mmwDualSeq_zero]; exact hY₀ i
  | succ t ih =>
    intro i; rw [mmwDualSeq_succ]; exact (ih i).add ((hV t i).smul (IsSelfAdjoint.all (γ t)))

section MMWDefs
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → Type*} [∀ i, Fintype (d i)]
  [∀ i, DecidableEq (d i)] {Outcomes : Type*} [Fintype Outcomes]

/-- Full-information payoff-gradient feedback `fullMMWGrad G X := G.jointPayoffGrad X`. -/
def fullMMWGrad (G : QuantumGame ι d Outcomes) (X : JointMatrix d) : JointMatrix d :=
  G.jointPayoffGrad X
/-- Definitional unfolding of `fullMMWGrad`. -/
theorem fullMMWGrad_def (G : QuantumGame ι d Outcomes) (X : JointMatrix d) :
    fullMMWGrad G X = G.jointPayoffGrad X := by rfl
/-- Component formula for `fullMMWGrad`. -/
@[simp] theorem fullMMWGrad_apply (G : QuantumGame ι d Outcomes) (X : JointMatrix d) (i : ι) :
    fullMMWGrad G X i = G.payoffGrad i X := by
  rw [fullMMWGrad_def, QuantumGame.jointPayoffGrad_apply]
/-- Full-information `(MMW)` dual iterate sequence starting from `Y₀ = 0`. -/
def fullMMWDualSeq (G : QuantumGame ι d Outcomes) (γ : ℕ → ℝ) : ℕ → JointMatrix d
  | 0 => 0
  | t + 1 => fullMMWDualSeq G γ t + γ t • fullMMWGrad G (jointMmwMap (fullMMWDualSeq G γ t))
/-- Initial iterate `fullMMWDualSeq G γ 0 = 0`. -/
@[simp] theorem fullMMWDualSeq_zero (G : QuantumGame ι d Outcomes) (γ : ℕ → ℝ) :
    fullMMWDualSeq G γ 0 = 0 := by rfl
/-- Step recurrence for `fullMMWDualSeq`. -/
@[simp] theorem fullMMWDualSeq_succ (G : QuantumGame ι d Outcomes) (γ : ℕ → ℝ) (t : ℕ) :
    fullMMWDualSeq G γ (t + 1) = fullMMWDualSeq G γ t +
      γ t • fullMMWGrad G (jointMmwMap (fullMMWDualSeq G γ t)) := by rfl
/-- Full-information `(MMW)` primal iterate sequence `X_t = jointMmwMap Y_t`. -/
def fullMMWPrimalSeq (G : QuantumGame ι d Outcomes) (γ : ℕ → ℝ) (t : ℕ) : JointMatrix d :=
  jointMmwMap (fullMMWDualSeq G γ t)
/-- Definitional unfolding of `fullMMWPrimalSeq`. -/
theorem fullMMWPrimalSeq_def (G : QuantumGame ι d Outcomes) (γ : ℕ → ℝ) (t : ℕ) :
    fullMMWPrimalSeq G γ t = jointMmwMap (fullMMWDualSeq G γ t) := by rfl
/-- Component formula for `fullMMWPrimalSeq`. -/
@[simp] theorem fullMMWPrimalSeq_apply (G : QuantumGame ι d Outcomes) (γ : ℕ → ℝ) (t : ℕ)
    (i : ι) : fullMMWPrimalSeq G γ t i = mmwMap (fullMMWDualSeq G γ t i) := by
  rw [fullMMWPrimalSeq_def, jointMmwMap_apply]
/-- Every dual iterate `fullMMWDualSeq G γ t i` is Hermitian. -/
theorem fullMMWDualSeq_isHermitian [∀ i, Nonempty (d i)] (G : QuantumGame ι d Outcomes)
    (γ : ℕ → ℝ) : ∀ t i, (fullMMWDualSeq G γ t i).IsHermitian := fun t ↦ by
  induction t with
  | zero => intro i; exact Matrix.isHermitian_zero
  | succ t ih =>
    intro i; rw [fullMMWDualSeq_succ, PiLp.add_apply, PiLp.smul_apply, fullMMWGrad_apply]
    exact (ih i).add ((G.payoffGrad_isHermitian i fun j ↦ by
      rw [jointMmwMap_apply]; exact isHermitian_mmwMap (ih j)).smul (IsSelfAdjoint.all (γ t)))
/-- Every primal iterate `fullMMWPrimalSeq G γ t` lies in `jointSpectraplex d`. -/
theorem fullMMWPrimalSeq_mem_jointSpectraplex [∀ i, Nonempty (d i)]
    (G : QuantumGame ι d Outcomes) (γ : ℕ → ℝ) (t : ℕ) :
    fullMMWPrimalSeq G γ t ∈ jointSpectraplex d :=
  jointMmwMap_mem_jointSpectraplex (fullMMWDualSeq_isHermitian G γ t)

/-- Replacing `G.jointPayoffGrad` by `jointProjTraceless ∘ G.jointPayoffGrad` in `(MMW)` leaves
the primal sequence unchanged. -/
theorem fullMMWPrimalSeq_eq_projTraceless [∀ i, Nonempty (d i)]
    (G : QuantumGame ι d Outcomes) (γ : ℕ → ℝ) (t : ℕ) :
    fullMMWPrimalSeq G γ t = mmwPrimalSeq 0 γ
      (fun s ↦ jointProjTraceless (fullMMWGrad G (fullMMWPrimalSeq G γ s))) t := by
  let Vhat := fun s ↦ jointProjTraceless (fullMMWGrad G (fullMMWPrimalSeq G γ s))
  have hshift : ∀ s : ℕ, ∃ c : ι → ℝ, ∀ i : ι,
      fullMMWDualSeq G γ s i = mmwDualSeq 0 γ Vhat s i + c i • (1 : Matrix (d i) (d i) ℂ) := by
    intro s; induction s with
    | zero => exact ⟨fun _ ↦ 0, fun i ↦ by simp⟩
    | succ s ih =>
      obtain ⟨c, hc⟩ := ih
      have hXh (j) := (isDensityMatrix_of_mem_jointSpectraplex
        (fullMMWPrimalSeq_mem_jointSpectraplex G γ s) j).isHermitian
      refine ⟨fun i ↦ c i + γ s * ((Fintype.card (d i) : ℝ)⁻¹ *
          RCLike.re (G.payoffGrad i (fullMMWPrimalSeq G γ s)).trace), fun i ↦ ?_⟩
      have hproj : G.payoffGrad i (fullMMWPrimalSeq G γ s) = Vhat s i +
          ((Fintype.card (d i) : ℝ)⁻¹ *
            RCLike.re (G.payoffGrad i (fullMMWPrimalSeq G γ s)).trace) • 1 := by
        simp only [Vhat, jointProjTraceless_apply, fullMMWGrad_apply,
          projTraceless_of_isHermitian (G.payoffGrad_isHermitian i hXh)]; abel
      rw [fullMMWDualSeq_succ, mmwDualSeq_succ, PiLp.add_apply, PiLp.smul_apply, PiLp.add_apply,
        PiLp.smul_apply, hc i, fullMMWGrad_apply, ← fullMMWPrimalSeq_def, hproj, smul_add,
        smul_smul, add_smul]; abel
  obtain ⟨c, hc⟩ := hshift t
  have hV (s i) : (Vhat s i).IsHermitian := by
    dsimp only [Vhat]; rw [jointProjTraceless_apply]
    exact (mem_tangentSpace_iff.mp (projTraceless_mem_tangentSpace _)).1
  ext i a b; rw [fullMMWPrimalSeq_apply, mmwPrimalSeq_apply, hc i]
  exact congrFun (congrFun (mmwMap_add_real_smul_one
    (mmwDualSeq_isHermitian γ (fun _ ↦ Matrix.isHermitian_zero) hV t i) (c i)) a) b

end MMWDefs

namespace QuantumGame

private lemma spectraplex_nonempty (d : Fin 2 → Type*) [∀ i, Fintype (d i)] [∀ i, Nonempty (d i)]
    (i : Fin 2) : (spectraplex (d i)).Nonempty := by
  classical exact ⟨_, mem_spectraplex_iff.mpr Matrix.isDensityMatrix_inv_card_smul_one⟩

private lemma densityMatrix_eq_of_subsingleton {m : Type*} [Fintype m] [Nonempty m]
    [Subsingleton m] {A B : Matrix m m ℂ} (hA : A.IsDensityMatrix) (hB : B.IsDensityMatrix) :
    A = B := by
  ext a b; obtain ⟨x0⟩ := (inferInstance : Nonempty m)
  rw [Subsingleton.elim a x0, Subsingleton.elim b x0, show A x0 x0 = A.trace by
    rw [Matrix.trace, Fintype.sum_subsingleton _ x0, Matrix.diag_apply], show B x0 x0 = B.trace by
    rw [Matrix.trace, Fintype.sum_subsingleton _ x0, Matrix.diag_apply], hA.trace, hB.trace]

variable {d : Fin 2 → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
  {Outcomes : Type*} [Fintype Outcomes] {G : QuantumGame (Fin 2) d Outcomes}

private lemma continuousOn_unilateral_payoff (i : Fin 2) (X : JointMatrix d) :
    ContinuousOn (fun Z ↦ G.expectedPayoff i (WithLp.toLp 2 (Function.update X.ofLp i Z)) -
      G.expectedPayoff i X) (spectraplex (d i)) :=
  (((G.continuous_expectedPayoff i).comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
    if h : j = i then by subst h; simp_rw [Function.update_self]; exact continuous_id
    else by simp only [Function.update_of_ne h]; exact continuous_const))).sub
    continuous_const).continuousOn

private lemma bounded_expectedPayoff_unilateral (i : Fin 2) (X : JointMatrix d) :
    BddAbove ((fun Z ↦ G.expectedPayoff i (WithLp.toLp 2 (Function.update X.ofLp i Z)) -
      G.expectedPayoff i X) '' spectraplex (d i)) :=
  ((isCompact_spectraplex (d i)).image_of_continuousOn
    (G.continuousOn_unilateral_payoff i X)).bddAbove

/-- At any Nash equilibrium `Xstar`, `0 ≤ G.anchoredGap Xstar X` for `X ∈ jointSpectraplex d`. -/
theorem IsZeroSum.anchoredGap_nonneg_of_isNashEquilibrium (hZS : G.IsZeroSum)
    {Xstar X : JointMatrix d} (hNE : G.IsNashEquilibrium Xstar) (hX : X ∈ jointSpectraplex d) :
    0 ≤ G.anchoredGap Xstar X := by
  rw [isNashEquilibrium_iff] at hNE
  have hmem (i) := mem_spectraplex_iff.mpr (isDensityMatrix_of_mem_jointSpectraplex hX i)
  have h0 := hNE.2 0 (X 0) (hmem 0); have h1 := hNE.2 1 (X 1) (hmem 1)
  rw [show WithLp.toLp 2 (Function.update Xstar.ofLp 0 (X 0)) =
    WithLp.toLp 2 (Function.update X.ofLp 1 (Xstar 1)) by ext j; fin_cases j <;> simp] at h0
  rw [show WithLp.toLp 2 (Function.update Xstar.ofLp 1 (X 1)) =
      WithLp.toLp 2 (Function.update X.ofLp 0 (Xstar 0)) by ext j; fin_cases j <;> simp,
    ← neg_le_neg_iff, ← IsZeroSum.apply G hZS, ← IsZeroSum.apply G hZS] at h1
  rw [anchoredGap_def, loss_def, loss_def]; linarith
/-- For any `P ∈ jointSpectraplex d` and any `X`, `anchoredGap P X ≤ saddleGap X`. -/
theorem IsZeroSum.anchoredGap_le_saddleGap (hZS : G.IsZeroSum) [∀ i, Nonempty (d i)]
    {P X : JointMatrix d} (hP : P ∈ jointSpectraplex d) : G.anchoredGap P X ≤ G.saddleGap X := by
  rw [saddleGap_def, GameTheory.nikaidoIsodaRegretOn_eq_sum_playerRegretOn
    (spectraplex_nonempty d) (fun i ↦ G.bounded_expectedPayoff_unilateral i X), Fin.sum_univ_two,
    GameTheory.playerRegretOn_def, GameTheory.playerRegretOn_def, anchoredGap_def, loss_def,
    loss_def]
  have hle (i : Fin 2) := le_csSup (G.bounded_expectedPayoff_unilateral i X)
    (Set.mem_image_of_mem _
      (mem_spectraplex_iff.mpr (isDensityMatrix_of_mem_jointSpectraplex hP i)))
  linarith [hle 0, hle 1, IsZeroSum.apply G hZS X,
    IsZeroSum.apply G hZS (WithLp.toLp 2 (Function.update X.ofLp 1 (P 1)))]
/-- For a zero-sum quantum game, `saddleGap X = 0` characterizes `G.IsNashEquilibrium X`. -/
theorem IsZeroSum.saddleGap_eq_zero_iff_isNashEquilibrium (_hZS : G.IsZeroSum)
    {X : JointMatrix d} (hX : X ∈ jointSpectraplex d) :
    G.saddleGap X = 0 ↔ G.IsNashEquilibrium X := by
  rw [saddleGap_def, ← GameTheory.isNashEquilibriumOn_iff_nikaidoIsodaRegretOn_eq_zero
    (fun i _ ↦ mem_spectraplex_iff.mpr (isDensityMatrix_of_mem_jointSpectraplex hX i))
    (fun i ↦ G.bounded_expectedPayoff_unilateral i X), isNashEquilibrium_def]
/-- If `X ∈ jointSpectraplex d` has `G.saddleGap X ≤ ε`, then `X` is an `ε`-Nash equilibrium. -/
theorem IsZeroSum.isEpsNashEquilibrium_of_saddleGap_le (_hZS : G.IsZeroSum) {ε : ℝ}
    {X : JointMatrix d} (hX : X ∈ jointSpectraplex d) (hle : G.saddleGap X ≤ ε) :
    G.IsEpsNashEquilibrium ε X := by
  rw [isEpsNashEquilibrium_def]; rw [saddleGap_def] at hle
  exact GameTheory.isEpsNashEquilibriumOn_of_nikaidoIsodaRegretOn_le
    (fun i _ ↦ mem_spectraplex_iff.mpr (isDensityMatrix_of_mem_jointSpectraplex hX i))
    (fun i ↦ G.bounded_expectedPayoff_unilateral i X) hle
/-- Conversely, every `ε`-Nash equilibrium `X` satisfies `G.saddleGap X ≤ 2 * ε`. -/
theorem IsZeroSum.saddleGap_le_two_mul_of_isEpsNashEquilibrium (_hZS : G.IsZeroSum) {ε : ℝ}
    {X : JointMatrix d} (heps : G.IsEpsNashEquilibrium ε X) : G.saddleGap X ≤ 2 * ε := by
  rw [saddleGap_def]; rw [isEpsNashEquilibrium_def] at heps
  simpa using GameTheory.nikaidoIsodaRegretOn_le_card_mul_of_isEpsNashEquilibriumOn heps

/-- **Theorem 1 (`thm:JW`, `Body/MMW.tex:61-71`)**, anchored-gap form. -/
theorem IsZeroSum.anchoredGap_ergodicAvg_fullMMW_le [∀ i, Nonempty (d i)] (hZS : G.IsZeroSum)
    {G_lip : ℝ} (hG_pos : 0 < G_lip)
    (hLip : ∀ i, ∀ X ∈ jointSpectraplex d, ∀ X' ∈ jointSpectraplex d,
      |G.expectedPayoff i X - G.expectedPayoff i X'| ≤ G_lip * ‖X - X'‖) {T : ℕ} (hT : 0 < T)
    {P : JointMatrix d} (hP : P ∈ jointSpectraplex d) :
    let H : ℝ := Real.log ((Fintype.card (d 0) : ℝ) * Fintype.card (d 1))
    let γ : ℝ := G_lip⁻¹ * Real.sqrt (2 * H / T)
    G.anchoredGap P (ergodicAvg (fullMMWPrimalSeq G (fun _ ↦ γ)) T) ≤
      G_lip * Real.sqrt (2 * H / T) := by
  dsimp only; set H : ℝ := Real.log ((Fintype.card (d 0) : ℝ) * Fintype.card (d 1))
  set γ : ℝ := G_lip⁻¹ * Real.sqrt (2 * H / T)
  have hH_nn : 0 ≤ H := Real.log_nonneg <| one_le_mul_of_one_le_of_one_le
    (Nat.one_le_cast.mpr Fintype.card_pos) (Nat.one_le_cast.mpr Fintype.card_pos)
  let Vhat := fun s ↦ jointProjTraceless (fullMMWGrad G (fullMMWPrimalSeq G (fun _ ↦ γ) s))
  let Xseq := fullMMWPrimalSeq G (fun _ ↦ γ)
  have hXseq_eq (s) := fullMMWPrimalSeq_eq_projTraceless G (fun _ ↦ γ) s
  have hV_herm (s i) : (Vhat s i).IsHermitian := by
    change (jointProjTraceless (fullMMWGrad G (fullMMWPrimalSeq G (fun _ ↦ γ) s)) i).IsHermitian
    rw [jointProjTraceless_apply]
    exact (mem_tangentSpace_iff.mp (projTraceless_mem_tangentSpace _)).1
  have hY0_herm : ∀ i, ((0 : JointMatrix d) i).IsHermitian := fun _ ↦ Matrix.isHermitian_zero
  by_cases hH0 : H = 0
  · have hmul1 : Fintype.card (d 0) * Fintype.card (d 1) = 1 := by
      have hc0 : (1 : ℝ) ≤ Fintype.card (d 0) := Nat.one_le_cast.mpr Fintype.card_pos
      have hc1 : (1 : ℝ) ≤ Fintype.card (d 1) := Nat.one_le_cast.mpr Fintype.card_pos
      exact_mod_cast (Real.log_eq_zero.mp hH0).resolve_left (by positivity) |>.resolve_right
        (by linarith [one_le_mul_of_one_le_of_one_le hc0 hc1])
    have hXavg_mem := ergodicAvg_mem_jointSpectraplex hT fun t _ ↦
      fullMMWPrimalSeq_mem_jointSpectraplex G (fun _ ↦ γ) t
    have hP_eq : P = ergodicAvg Xseq T := by
      have hsub0 : Subsingleton (d 0) :=
        Fintype.card_le_one_iff_subsingleton.mp (Nat.eq_one_of_mul_eq_one_right hmul1).le
      have hsub1 : Subsingleton (d 1) :=
        Fintype.card_le_one_iff_subsingleton.mp (Nat.eq_one_of_mul_eq_one_left hmul1).le
      ext i a b; fin_cases i
      · exact congrFun (congrFun (densityMatrix_eq_of_subsingleton
          (isDensityMatrix_of_mem_jointSpectraplex hP 0)
          (isDensityMatrix_of_mem_jointSpectraplex hXavg_mem 0)) a) b
      · exact congrFun (congrFun (densityMatrix_eq_of_subsingleton
          (isDensityMatrix_of_mem_jointSpectraplex hP 1)
          (isDensityMatrix_of_mem_jointSpectraplex hXavg_mem 1)) a) b
    rw [hP_eq, anchoredGap_def, loss_def, loss_def, show WithLp.toLp 2 (Function.update
        (ergodicAvg Xseq T).ofLp 0 (ergodicAvg Xseq T 0)) = ergodicAvg Xseq T from by
        ext j; fin_cases j <;> simp, show WithLp.toLp 2 (Function.update (ergodicAvg Xseq T).ofLp
        1 (ergodicAvg Xseq T 1)) = ergodicAvg Xseq T from by ext j; fin_cases j <;> simp]
    change G.expectedPayoff 0 (ergodicAvg Xseq T) - G.expectedPayoff 0 (ergodicAvg Xseq T) ≤ _
    rw [sub_self]; positivity
  · have hH_pos : 0 < H := lt_of_le_of_ne hH_nn (Ne.symm hH0)
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hγ_pos : 0 < γ := mul_pos (inv_pos.mpr hG_pos) (Real.sqrt_pos.mpr (by positivity))
    have hstep (s : ℕ) : ∑ i : Fin 2, RCLike.re (G.payoffGrad i (Xseq s) * (P i - Xseq s i)).trace
        ≤ (jointRealRelativeEntropy P (mmwPrimalSeq 0 (fun _ ↦ γ) Vhat s) -
            jointRealRelativeEntropy P (mmwPrimalSeq 0 (fun _ ↦ γ) Vhat (s + 1))) / γ +
            (γ / 2) * G_lip ^ 2 := by
      have hXs_mem := fullMMWPrimalSeq_mem_jointSpectraplex G (fun _ ↦ γ) s
      have htmpl := jointRealRelativeEntropy_mmwPrimalSeq_succ_le (γ := fun _ ↦ γ) hP hY0_herm
        hV_herm s
      have hV_norm : ‖Vhat s‖ ^ 2 ≤ G_lip ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simpa [Vhat, jointProjTraceless_apply,
          fullMMWGrad_apply, Xseq] using norm_sq_projTraceless_payoffGrad_le_of_isZeroSum hZS hLip
          hXs_mem
      have htrace_eq : ∑ i : Fin 2, RCLike.re (Vhat s i * (mmwPrimalSeq 0 (fun _ ↦ γ) Vhat s i -
          P i)).trace = -∑ i : Fin 2, RCLike.re (G.payoffGrad i (Xseq s) *
            (P i - Xseq s i)).trace := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show mmwPrimalSeq 0 (fun _ ↦ γ) Vhat s i - P i = -(P i - Xseq s i) by
            rw [← hXseq_eq s]; abel, show Vhat s i = projTraceless (G.payoffGrad i (Xseq s)) by
            simp [Vhat, jointProjTraceless_apply, fullMMWGrad_apply, Xseq],
          mul_neg, Matrix.trace_neg, map_neg, neg_inj]
        exact re_trace_projTraceless_mul_sub_of_isDensityMatrix
          (G.payoffGrad_isHermitian i fun j ↦
            (isDensityMatrix_of_mem_jointSpectraplex hXs_mem j).isHermitian)
          (isDensityMatrix_of_mem_jointSpectraplex hP i)
          (isDensityMatrix_of_mem_jointSpectraplex hXs_mem i)
      rw [htrace_eq] at htmpl
      have hmul_le : (∑ i : Fin 2, RCLike.re (G.payoffGrad i (Xseq s) * (P i - Xseq s i)).trace) *
          γ ≤ (jointRealRelativeEntropy P (mmwPrimalSeq 0 (fun _ ↦ γ) Vhat s) -
            jointRealRelativeEntropy P (mmwPrimalSeq 0 (fun _ ↦ γ) Vhat (s + 1))) +
            (γ / 2 * G_lip ^ 2) * γ := by
        linarith [mul_le_mul_of_nonneg_left hV_norm (by positivity : 0 ≤ γ ^ 2 / 2)]
      rwa [div_add' _ _ _ hγ_pos.ne', le_div_iff₀ hγ_pos]
    have hD0 : jointRealRelativeEntropy P (mmwPrimalSeq 0 (fun _ ↦ γ) Vhat 0) ≤ H := by
      have hlog := jointRealRelativeEntropy_jointMmwMap_zero_le hP
      rw [Fin.sum_univ_two, ← Real.log_mul (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at hlog
      simpa [show mmwPrimalSeq 0 (fun _ ↦ γ) Vhat 0 = jointMmwMap 0 by
        ext i a b; rw [mmwPrimalSeq_apply, mmwDualSeq_zero, jointMmwMap_apply], H] using hlog
    have hDT_nn : 0 ≤ jointRealRelativeEntropy P (mmwPrimalSeq 0 (fun _ ↦ γ) Vhat T) :=
      jointRealRelativeEntropy_nonneg hP (by rw [← hXseq_eq T]; exact
        fullMMWPrimalSeq_mem_jointSpectraplex G _ T) fun i ↦ by
          rw [mmwPrimalSeq_apply]; exact
            posDef_mmwMap (mmwDualSeq_isHermitian _ hY0_herm hV_herm T i)
    have hsum : ∑ s ∈ Finset.range T, ∑ i : Fin 2, RCLike.re (G.payoffGrad i (Xseq s) *
        (P i - Xseq s i)).trace ≤ H / γ + T * ((γ / 2) * G_lip ^ 2) := by
      refine (Finset.sum_le_sum fun s _ ↦ hstep s).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, Finset.sum_range_sub'
          (fun s ↦ jointRealRelativeEntropy P (mmwPrimalSeq 0 (fun _ ↦ γ) Vhat s)) T]
      gcongr; linarith
    rw [hZS.anchoredGap_ergodicAvg_eq P Xseq T]
    refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg T))).trans ?_
    have hs_pos : 0 < Real.sqrt (2 * H / T) := Real.sqrt_pos.mpr (by positivity)
    refine le_of_eq ?_; dsimp [γ]; field_simp [hG_pos.ne', hT_pos.ne', hs_pos.ne']
    rw [Real.sq_sqrt (by positivity)]; field_simp [hT_pos.ne']; ring

/-- **Theorem 1 (`thm:JW`, `Body/MMW.tex:61-71`)**, saddle-gap form. -/
theorem IsZeroSum.saddleGap_ergodicAvg_fullMMW_le [∀ i, Nonempty (d i)] (hZS : G.IsZeroSum)
    {G_lip : ℝ} (hG_pos : 0 < G_lip)
    (hLip : ∀ i, ∀ X ∈ jointSpectraplex d, ∀ X' ∈ jointSpectraplex d,
      |G.expectedPayoff i X - G.expectedPayoff i X'| ≤ G_lip * ‖X - X'‖) {T : ℕ} (hT : 0 < T) :
    let H : ℝ := Real.log ((Fintype.card (d 0) : ℝ) * Fintype.card (d 1))
    let γ : ℝ := G_lip⁻¹ * Real.sqrt (2 * H / T)
    G.saddleGap (ergodicAvg (fullMMWPrimalSeq G (fun _ ↦ γ)) T) ≤
      G_lip * Real.sqrt (2 * H / T) := by
  dsimp only; set γ : ℝ := G_lip⁻¹ * Real.sqrt (2 * Real.log ((Fintype.card (d 0) : ℝ) *
    Fintype.card (d 1)) / T)
  set Xbar : JointMatrix d := ergodicAvg (fullMMWPrimalSeq G (fun _ ↦ γ)) T
  have hmax (i : Fin 2) : ∃ P_i ∈ spectraplex (d i),
      G.expectedPayoff i (WithLp.toLp 2 (Function.update Xbar.ofLp i P_i)) -
        G.expectedPayoff i Xbar = GameTheory.playerRegretOn (fun j ↦ spectraplex (d j))
        (fun j p ↦ G.expectedPayoff j (WithLp.toLp 2 p)) i Xbar.ofLp := by
    obtain ⟨P_i, hPi, hmax_i⟩ := (isCompact_spectraplex (d i)).exists_isMaxOn
      (spectraplex_nonempty d i) (G.continuousOn_unilateral_payoff i Xbar)
    exact ⟨P_i, hPi, le_antisymm
      (le_csSup (G.bounded_expectedPayoff_unilateral i Xbar) (Set.mem_image_of_mem _ hPi))
      (by
        rw [GameTheory.playerRegretOn_def]
        exact csSup_le ((spectraplex_nonempty d i).image _)
          (by rintro _ ⟨Z, hZ, rfl⟩; exact hmax_i hZ))⟩
  obtain ⟨P0, hP0, hreg0⟩ := hmax 0; obtain ⟨P1, hP1, hreg1⟩ := hmax 1
  let P : JointMatrix d := WithLp.toLp 2 (fun i : Fin 2 ↦ match i with | 0 => P0 | 1 => P1)
  have hgap_eq : G.saddleGap Xbar = G.anchoredGap P Xbar := by
    rw [saddleGap_def, GameTheory.nikaidoIsodaRegretOn_eq_sum_playerRegretOn
      (spectraplex_nonempty d) (fun i ↦ G.bounded_expectedPayoff_unilateral i Xbar),
      Fin.sum_univ_two, ← hreg0, ← hreg1, anchoredGap_def, loss_def, loss_def,
      show P 0 = P0 from rfl, show P 1 = P1 from rfl]
    linarith [IsZeroSum.apply G hZS Xbar,
      IsZeroSum.apply G hZS (WithLp.toLp 2 (Function.update Xbar.ofLp 1 P1))]
  rw [hgap_eq]; exact hZS.anchoredGap_ergodicAvg_fullMMW_le hG_pos hLip hT
    (mem_jointSpectraplex_of_forall (Fin.forall_fin_two.mpr
      ⟨mem_spectraplex_iff.mp hP0, mem_spectraplex_iff.mp hP1⟩))

/-- **Theorem 1 (`thm:JW`, `Body/MMW.tex:70`)**, `ε`-Nash equilibrium sample-complexity
corollary. -/
theorem IsZeroSum.isEpsNashEquilibrium_ergodicAvg_fullMMW [∀ i, Nonempty (d i)]
    (hZS : G.IsZeroSum) {G_lip ε : ℝ} (hG_pos : 0 < G_lip) (hε_pos : 0 < ε)
    (hLip : ∀ i, ∀ X ∈ jointSpectraplex d, ∀ X' ∈ jointSpectraplex d,
      |G.expectedPayoff i X - G.expectedPayoff i X'| ≤ G_lip * ‖X - X'‖) {T : ℕ} (hT : 0 < T)
    (hT_eps : 2 * Real.log ((Fintype.card (d 0) : ℝ) * Fintype.card (d 1)) * G_lip ^ 2 /
      ε ^ 2 ≤ T) :
    let H : ℝ := Real.log ((Fintype.card (d 0) : ℝ) * Fintype.card (d 1))
    let γ : ℝ := G_lip⁻¹ * Real.sqrt (2 * H / T)
    G.IsEpsNashEquilibrium ε (ergodicAvg (fullMMWPrimalSeq G (fun _ ↦ γ)) T) := by
  dsimp only; set H : ℝ := Real.log ((Fintype.card (d 0) : ℝ) * Fintype.card (d 1))
  set γ : ℝ := G_lip⁻¹ * Real.sqrt (2 * H / T)
  have hrate_le : G_lip * Real.sqrt (2 * H / T) ≤ ε := by
    rw [div_le_iff₀ (sq_pos_of_pos hε_pos)] at hT_eps
    have hH_nn : 0 ≤ H := Real.log_nonneg <| one_le_mul_of_one_le_of_one_le
      (Nat.one_le_cast.mpr Fintype.card_pos) (Nat.one_le_cast.mpr Fintype.card_pos)
    have hmul_sq : (G_lip * Real.sqrt (2 * H / T)) ^ 2 ≤ ε ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity),
        show G_lip ^ 2 * (2 * H / T) = 2 * H * G_lip ^ 2 / T by ring,
        div_le_iff₀ (Nat.cast_pos.mpr hT)]; linarith
    nlinarith [mul_nonneg hG_pos.le (Real.sqrt_nonneg (2 * H / T)), hε_pos]
  exact hZS.isEpsNashEquilibrium_of_saddleGap_le
    (ergodicAvg_mem_jointSpectraplex hT fun t _ ↦ fullMMWPrimalSeq_mem_jointSpectraplex G _ t)
    ((hZS.saddleGap_ergodicAvg_fullMMW_le hG_pos hLip hT).trans hrate_le)

end QuantumGame

/-! ### Section 3: Prelims Erratum and Concrete 2-Qubit Witness -/

section PrelimsErratumAndWitness

private def compBasisKet (ω : Fin 2 × Fin 2) : EuclideanSpace ℂ (Fin 2 → Fin 2) :=
  WithLp.toLp 2 (Pi.single (fun j : Fin 2 ↦ if j = 0 then ω.1 else ω.2) (1 : ℂ))

/-- Quantum Matching Pennies game on two qubits (`d = fun _ ↦ Fin 2`), measured in the
computational basis `Outcomes = Fin 2 × Fin 2` with `+1` / `-1` matching payoffs. -/
def matchingPenniesGame : QuantumGame (Fin 2) (fun _ ↦ Fin 2) (Fin 2 × Fin 2) where
  povm ω := pureStateDensity (compBasisKet ω)
  povm_posSemidef ω := posSemidef_pureStateDensity (compBasisKet ω)
  povm_sum_eq_one := by
    ext a b; simp only [Matrix.sum_apply, pureStateDensity_apply, compBasisKet, Pi.single_apply,
      Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; rw [Finset.sum_eq_single (a 0, a 1)]
      · simp [show (fun j : Fin 2 ↦ if j = 0 then a 0 else a 1) = a by ext j; fin_cases j <;> rfl]
      · intro ω _ hω
        have hne : (fun j : Fin 2 ↦ if j = 0 then ω.1 else ω.2) ≠ a := fun h ↦
          hω <| Prod.ext (by simpa using congrFun h 0) (by simpa using congrFun h 1)
        simp [hne.symm]
      · exact fun h ↦ absurd (Finset.mem_univ (a 0, a 1)) h
    · simp only [hab, ↓reduceIte]; exact Finset.sum_eq_zero fun ω _ ↦
        if h1 : a = (fun j : Fin 2 ↦ if j = 0 then ω.1 else ω.2)
        then by simp [h1, show b ≠ _ from fun h ↦ hab (h1.trans h.symm)] else by simp [h1]
  payoffObs i ω :=
    if i = 0 then (if ω.1 = ω.2 then 1 else -1) else (if ω.1 = ω.2 then -1 else 1)

/-- `matchingPenniesGame` is a zero-sum 2-player quantum game. -/
theorem matchingPenniesGame_isZeroSum : matchingPenniesGame.IsZeroSum := by
  rw [QuantumGame.isZeroSum_iff]; intro X
  rw [QuantumGame.expectedPayoff_def, QuantumGame.expectedPayoff_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  change matchingPenniesGame.bornProb ω X * matchingPenniesGame.payoffObs 0 ω =
    -(matchingPenniesGame.bornProb ω X * matchingPenniesGame.payoffObs 1 ω)
  dsimp [matchingPenniesGame]; split_ifs <;> ring

private lemma matchingPenniesGame_expectedPayoff {X : JointMatrix (fun _ : Fin 2 ↦ Fin 2)}
    (hX : (X 0).IsHermitian ∨ (X 1).IsHermitian) : matchingPenniesGame.expectedPayoff 0 X =
      ((X 0 0 0).re - (X 0 1 1).re) * ((X 1 0 0).re - (X 1 1 1).re) := by
  have hbp (a b : Fin 2) :
      matchingPenniesGame.bornProb (a, b) X = RCLike.re (X 0 a a * X 1 b b) := by
    let e : Fin 2 → Fin 2 := fun j ↦ if j = 0 then a else b
    have hstar : star (Pi.single e (1 : ℂ)) = (Pi.single e (1 : ℂ) : (Fin 2 → Fin 2) → ℂ) := by
      ext x; by_cases hx : x = e <;> simp [hx]
    rw [QuantumGame.bornProb_def, Matrix.trace_mul_comm]; change RCLike.re (tensorProfile
      (fun i ↦ X i) * pureStateDensity (compBasisKet (a, b))).trace = _
    rw [trace_mul_pureStateDensity, show (compBasisKet (a, b)).ofLp = Pi.single e (1 : ℂ) from
      rfl, Matrix.mulVec_single, hstar, single_dotProduct]
    simp [e, tensorProfile_apply, Fin.prod_univ_two, Matrix.col_apply]
  have him (i) (hi : (X i).IsHermitian) (a : Fin 2) : (X i a a).im = 0 :=
    Complex.conj_eq_iff_im.mp (congrFun (congrFun hi.eq a) a)
  rw [QuantumGame.expectedPayoff_def, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two, hbp 0 0, hbp 0 1, hbp 1 0, hbp 1 1]
  change _ * (1 : ℝ) + _ * (-1 : ℝ) + (_ * (-1 : ℝ) + _ * (1 : ℝ)) = _
  simp only [RCLike.re_to_complex, Complex.mul_re]
  rcases hX with h0 | h1 <;> [rw [him 0 h0 0, him 0 h0 1]; rw [him 1 h1 0, him 1 h1 1]] <;> ring

private def qubitDiag (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun a : Fin 2 ↦ if a = 0 then (p : ℂ) else ((1 - p : ℝ) : ℂ)
private lemma qubitDiag_isDensityMatrix {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (qubitDiag p).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]; refine ⟨Matrix.PosSemidef.diagonal fun a ↦ ?_, by simp
    [qubitDiag, Matrix.trace, Fin.sum_univ_two]⟩
  fin_cases a <;> [simpa [qubitDiag] using Complex.zero_le_real.mpr hp0;
    simpa [qubitDiag] using Complex.zero_le_real.mpr (sub_nonneg.mpr hp1)]
private lemma qubitDiag_diff (p : ℝ) :
    (qubitDiag p 0 0).re - (qubitDiag p 1 1).re = 2 * p - 1 := by simp [qubitDiag]; ring
private lemma qubit_diag_diff_abs_le_one {Z : Matrix (Fin 2) (Fin 2) ℂ} (hZ : Z.IsDensityMatrix) :
    |(Z 0 0).re - (Z 1 1).re| ≤ 1 := by
  have hdiag (k : Fin 2) : 0 ≤ (Z k k).re := by
    have h := hZ.posSemidef.re_dotProduct_nonneg (Pi.single k 1)
    fin_cases k <;> simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h
  have htr : (Z 0 0).re + (Z 1 1).re = 1 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using congrArg Complex.re hZ.trace
  rw [abs_le]; constructor <;> linarith [hdiag 0, hdiag 1]
private lemma mp_upd0 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {X : JointMatrix (fun _ : Fin 2 ↦ Fin 2)} (hX1 : X 1 = qubitDiag q)
    (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    matchingPenniesGame.expectedPayoff 0 (WithLp.toLp 2 (Function.update X.ofLp 0 Z)) =
      ((Z 0 0).re - (Z 1 1).re) * (2 * q - 1) := by
  rw [matchingPenniesGame_expectedPayoff (Or.inr (by simpa [hX1] using (qubitDiag_isDensityMatrix
    hq0 hq1).isHermitian))]; simp [hX1, qubitDiag_diff]
private lemma mp_upd1 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {X : JointMatrix (fun _ : Fin 2 ↦ Fin 2)} (hX0 : X 0 = qubitDiag p)
    (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    matchingPenniesGame.expectedPayoff 0 (WithLp.toLp 2 (Function.update X.ofLp 1 Z)) =
      (2 * p - 1) * ((Z 0 0).re - (Z 1 1).re) := by
  rw [matchingPenniesGame_expectedPayoff (Or.inl (by simpa [hX0] using (qubitDiag_isDensityMatrix
    hp0 hp1).isHermitian))]; simp [hX0, qubitDiag_diff]

/-- **Prelims erratum (`Body/Prelims.tex:270-275`)**: in `matchingPenniesGame`,
`Xstar = (I/2, I/2)` is Nash, yet `X = (|0⟩⟨0|, I/2)` has `anchoredGap Xstar X = 0` while failing
`IsEpsNashEquilibrium ε X` for every `ε < 1` (in particular, `X` is not a Nash equilibrium). -/
theorem exists_anchoredGap_eq_zero_not_isNashEquilibrium :
    ∃ Xstar X : JointMatrix (fun _ : Fin 2 ↦ Fin 2), matchingPenniesGame.IsNashEquilibrium Xstar ∧
      X ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2) ∧ matchingPenniesGame.anchoredGap Xstar X = 0 ∧
      ¬ matchingPenniesGame.IsNashEquilibrium X ∧
      ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ¬ matchingPenniesGame.IsEpsNashEquilibrium ε X := by
  let Xstar : JointMatrix (fun _ : Fin 2 ↦ Fin 2) := WithLp.toLp 2 fun _ ↦ qubitDiag (1 / 2)
  let X : JointMatrix (fun _ : Fin 2 ↦ Fin 2) := WithLp.toLp 2
    (fun i : Fin 2 ↦ match i with | 0 => qubitDiag 1 | 1 => qubitDiag (1 / 2))
  have hhalf := qubitDiag_isDensityMatrix (p := 1 / 2) (by norm_num) (by norm_num)
  have hket0 := qubitDiag_isDensityMatrix (p := 0) le_rfl zero_le_one
  have hXs : matchingPenniesGame.expectedPayoff 0 Xstar = 0 := by
    rw [matchingPenniesGame_expectedPayoff (Or.inl hhalf.isHermitian), qubitDiag_diff]; norm_num
  have hNE : matchingPenniesGame.IsNashEquilibrium Xstar := by
    rw [QuantumGame.isNashEquilibrium_iff, Fin.forall_fin_two]
    refine ⟨mem_jointSpectraplex_of_forall fun _ ↦ hhalf, fun Z _ ↦ by
      rw [mp_upd0 (by norm_num) (by norm_num) rfl, hXs]; norm_num, fun Z _ ↦ ?_⟩
    rw [← neg_le_neg_iff, ← QuantumGame.IsZeroSum.apply _ matchingPenniesGame_isZeroSum _,
      ← QuantumGame.IsZeroSum.apply _ matchingPenniesGame_isZeroSum _,
      mp_upd1 (by norm_num) (by norm_num) rfl, hXs]; norm_num
  have hgap : matchingPenniesGame.anchoredGap Xstar X = 0 := by
    rw [QuantumGame.anchoredGap_def, QuantumGame.loss_def, QuantumGame.loss_def, mp_upd0
      (by norm_num) (by norm_num) rfl, mp_upd1 zero_le_one le_rfl rfl]
    change _ - (2 * 1 - 1) * ((qubitDiag (1 / 2) 0 0).re - (qubitDiag (1 / 2) 1 1).re) = 0
    rw [qubitDiag_diff]; norm_num
  have hdev : matchingPenniesGame.expectedPayoff 1 (WithLp.toLp 2 (Function.update X.ofLp 1
      (qubitDiag 0))) - matchingPenniesGame.expectedPayoff 1 X = 1 := by
    have hX0 : matchingPenniesGame.expectedPayoff 0 X = 0 := by
      rw [show X = WithLp.toLp 2 (Function.update X.ofLp 1 (qubitDiag (1 / 2))) by
          ext j; fin_cases j <;> rfl, mp_upd1 zero_le_one le_rfl rfl, qubitDiag_diff]; norm_num
    linarith [QuantumGame.IsZeroSum.apply _ matchingPenniesGame_isZeroSum X,
      QuantumGame.IsZeroSum.apply _ matchingPenniesGame_isZeroSum
        (WithLp.toLp 2 (Function.update X.ofLp 1 (qubitDiag 0))),
      show matchingPenniesGame.expectedPayoff 0 (WithLp.toLp 2 (Function.update X.ofLp 1
        (qubitDiag 0))) = -1 by rw [mp_upd1 zero_le_one le_rfl rfl, qubitDiag_diff]; norm_num]
  refine ⟨Xstar, X, hNE, mem_jointSpectraplex_of_forall (Fin.forall_fin_two.mpr
      ⟨qubitDiag_isDensityMatrix zero_le_one le_rfl, hhalf⟩), hgap, ?_, fun ε _ hε1 heps ↦ ?_⟩
  · intro hNE_X; rw [QuantumGame.isNashEquilibrium_iff, Fin.forall_fin_two] at hNE_X
    linarith [hNE_X.2.2 (qubitDiag 0) (mem_spectraplex_iff.mpr hket0)]
  · rw [QuantumGame.isEpsNashEquilibrium_iff, Fin.forall_fin_two] at heps
    linarith [heps.2.2 (qubitDiag 0) (mem_spectraplex_iff.mpr hket0)]

/-- On `matchingPenniesGame`, `IsEpsNashEquilibrium (3/4) X` doesn't force `saddleGap X ≤ 3/4`. -/
theorem exists_isEpsNashEquilibrium_not_saddleGap_le :
    ∃ X : JointMatrix (fun _ : Fin 2 ↦ Fin 2),
      matchingPenniesGame.IsEpsNashEquilibrium (3 / 4 : ℝ) X ∧
      ¬ matchingPenniesGame.saddleGap X ≤ (3 / 4 : ℝ) := by
  let X : JointMatrix (fun _ : Fin 2 ↦ Fin 2) := WithLp.toLp 2 fun _ ↦ qubitDiag (3 / 4)
  have hX_mem : X ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2) :=
    mem_jointSpectraplex_of_forall fun _ ↦ qubitDiag_isDensityMatrix (by norm_num) (by norm_num)
  have hX_val : matchingPenniesGame.expectedPayoff 0 X = 1 / 4 := by
    rw [matchingPenniesGame_expectedPayoff (Or.inl (isDensityMatrix_of_mem_jointSpectraplex hX_mem
      0).isHermitian)]; change ((qubitDiag (3 / 4) 0 0).re - (qubitDiag (3 / 4) 1 1).re) * _ = _
    rw [qubitDiag_diff]; norm_num
  have heps : matchingPenniesGame.IsEpsNashEquilibrium (3 / 4 : ℝ) X := by
    rw [QuantumGame.isEpsNashEquilibrium_iff, Fin.forall_fin_two]
    refine ⟨hX_mem, fun Z hZ ↦ ?_, fun Z hZ ↦ ?_⟩
    · have hb := abs_le.mp (qubit_diag_diff_abs_le_one (mem_spectraplex_iff.mp hZ))
      change matchingPenniesGame.expectedPayoff 0 (WithLp.toLp 2 (Function.update X.ofLp 0 Z)) ≤
        matchingPenniesGame.expectedPayoff 0 X + 3 / 4
      rw [mp_upd0 (by norm_num) (by norm_num) rfl, hX_val]; nlinarith [hb.1, hb.2]
    · have hb := abs_le.mp (qubit_diag_diff_abs_le_one (mem_spectraplex_iff.mp hZ))
      change matchingPenniesGame.expectedPayoff 1 (WithLp.toLp 2 (Function.update X.ofLp 1 Z)) ≤
        matchingPenniesGame.expectedPayoff 1 X + 3 / 4
      nlinarith [hb.1, hb.2, hX_val, QuantumGame.IsZeroSum.apply _ matchingPenniesGame_isZeroSum
        X, QuantumGame.IsZeroSum.apply _ matchingPenniesGame_isZeroSum
          (WithLp.toLp 2 (Function.update X.ofLp 1 Z)),
        mp_upd1 (by norm_num) (by norm_num) (X := X) rfl Z]
  let P : JointMatrix (fun _ : Fin 2 ↦ Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ match i with | 0 => qubitDiag 1 | 1 => qubitDiag 0)
  have hgap_ge : 1 ≤ matchingPenniesGame.anchoredGap P X := by
    rw [QuantumGame.anchoredGap_def, QuantumGame.loss_def, QuantumGame.loss_def, mp_upd0
      (by norm_num) (by norm_num) rfl, mp_upd1 (by norm_num) (by norm_num) rfl]
    change 1 ≤ ((qubitDiag 1 0 0).re - (qubitDiag 1 1 1).re) * (2 * (3 / 4) - 1) -
      (2 * (3 / 4) - 1) * ((qubitDiag 0 0 0).re - (qubitDiag 0 1 1).re)
    rw [qubitDiag_diff, qubitDiag_diff]; norm_num
  exact ⟨X, heps, by
    linarith [hgap_ge.trans (matchingPenniesGame_isZeroSum.anchoredGap_le_saddleGap
      (mem_jointSpectraplex_of_forall (Fin.forall_fin_two.mpr ⟨qubitDiag_isDensityMatrix
        zero_le_one le_rfl, qubitDiag_isDensityMatrix le_rfl zero_le_one⟩)))]⟩

private lemma matchingPenniesGame_lip : ∀ i, ∀ X ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2),
    ∀ X' ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2),
      |matchingPenniesGame.expectedPayoff i X - matchingPenniesGame.expectedPayoff i X'| ≤
        4 * ‖X - X'‖ := by
  intro i X hX X' hX'
  have hdiff0 : |matchingPenniesGame.expectedPayoff 0 X -
      matchingPenniesGame.expectedPayoff 0 X'| ≤ 4 * ‖X - X'‖ := by
    have hdm (A B : Matrix (Fin 2) (Fin 2) ℂ) :
        |((A 0 0).re - (A 1 1).re) - ((B 0 0).re - (B 1 1).re)| ≤ 2 * ‖A - B‖ := by
      have hk (k : Fin 2) : |(A k k).re - (B k k).re| ≤ ‖A - B‖ :=
        (Complex.abs_re_le_norm ((A - B) k k)).trans (Matrix.norm_apply_le_frobenius_norm _ k k)
      rw [show ((A 0 0).re - (A 1 1).re) - ((B 0 0).re - (B 1 1).re) =
        ((A 0 0).re - (B 0 0).re) - ((A 1 1).re - (B 1 1).re) by ring]
      exact (abs_sub _ _).trans (by linarith [hk 0, hk 1])
    set a0 := (X 0 0 0).re - (X 0 1 1).re; set a1 := (X 1 0 0).re - (X 1 1 1).re
    set b0 := (X' 0 0 0).re - (X' 0 1 1).re; set b1 := (X' 1 0 0).re - (X' 1 1 1).re
    rw [matchingPenniesGame_expectedPayoff (Or.inl (isDensityMatrix_of_mem_jointSpectraplex hX
        0).isHermitian), matchingPenniesGame_expectedPayoff (Or.inl
        (isDensityMatrix_of_mem_jointSpectraplex hX' 0).isHermitian),
      show a0 * a1 - b0 * b1 = a0 * (a1 - b1) + (a0 - b0) * b1 by ring]
    have ha0 := qubit_diag_diff_abs_le_one (isDensityMatrix_of_mem_jointSpectraplex hX 0)
    have hb1 := qubit_diag_diff_abs_le_one (isDensityMatrix_of_mem_jointSpectraplex hX' 1)
    calc |a0 * (a1 - b1) + (a0 - b0) * b1| ≤ |a0| * |a1 - b1| + |a0 - b0| * |b1| := by
          simpa [abs_mul] using abs_add_le (a0 * (a1 - b1)) ((a0 - b0) * b1)
      _ ≤ 1 * (2 * ‖X 1 - X' 1‖) + (2 * ‖X 0 - X' 0‖) * 1 := add_le_add
          (mul_le_mul ha0 (hdm (X 1) (X' 1)) (abs_nonneg _) zero_le_one)
          (mul_le_mul (hdm (X 0) (X' 0)) hb1 (abs_nonneg _) (by positivity))
      _ ≤ 1 * (2 * ‖X - X'‖) + (2 * ‖X - X'‖) * 1 := by
          gcongr <;> exact PiLp.norm_apply_le (X - X') _
      _ = 4 * ‖X - X'‖ := by ring
  fin_cases i
  · exact hdiff0
  · change |matchingPenniesGame.expectedPayoff 1 X - matchingPenniesGame.expectedPayoff 1 X'| ≤ _
    rw [show matchingPenniesGame.expectedPayoff 1 X = -matchingPenniesGame.expectedPayoff 0 X by
        linarith [QuantumGame.IsZeroSum.apply _ matchingPenniesGame_isZeroSum X],
      show matchingPenniesGame.expectedPayoff 1 X' = -matchingPenniesGame.expectedPayoff 0 X' by
        linarith [QuantumGame.IsZeroSum.apply _ matchingPenniesGame_isZeroSum X']]
    simpa only [neg_sub_neg, abs_sub_comm] using hdiff0

/-- Concrete nontrivial 2-qubit witness instantiating Theorem 1 (`thm:JW`). -/
theorem exists_nontrivial_fullMMW_thmJW_witness :
    ∃ G_lip : ℝ, 0 < G_lip ∧
      0 < Real.log ((Fintype.card (Fin 2) : ℝ) * Fintype.card (Fin 2)) ∧
      (∀ i, ∀ X ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2),
        ∀ X' ∈ jointSpectraplex (fun _ : Fin 2 ↦ Fin 2),
          |matchingPenniesGame.expectedPayoff i X - matchingPenniesGame.expectedPayoff i X'| ≤
            G_lip * ‖X - X'‖) ∧
      let H := Real.log ((Fintype.card (Fin 2) : ℝ) * Fintype.card (Fin 2))
      let γ := G_lip⁻¹ * Real.sqrt (2 * H / 1)
      let Xbar := ergodicAvg (fullMMWPrimalSeq matchingPenniesGame (fun _ ↦ γ)) 1
      matchingPenniesGame.saddleGap Xbar ≤ G_lip * Real.sqrt (2 * H / 1) ∧
      matchingPenniesGame.IsEpsNashEquilibrium 10 Xbar := by
  have hlog_lt : Real.log ((Fintype.card (Fin 2) : ℝ) * Fintype.card (Fin 2)) < 2 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr <| by
      have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
      calc ((Fintype.card (Fin 2) : ℝ) * Fintype.card (Fin 2)) = 2 ^ 2 := by norm_num
        _ < (Real.exp 1) ^ 2 := by nlinarith
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  refine ⟨4, by norm_num, Real.log_pos (by norm_num), matchingPenniesGame_lip, ?_, ?_⟩
  · simpa using matchingPenniesGame_isZeroSum.saddleGap_ergodicAvg_fullMMW_le
      (by norm_num : (0 : ℝ) < 4) matchingPenniesGame_lip one_pos
  · simpa using matchingPenniesGame_isZeroSum.isEpsNashEquilibrium_ergodicAvg_fullMMW
      (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 10) matchingPenniesGame_lip one_pos
      (by linarith)

end PrelimsErratumAndWitness

end Papers.arxiv_2311_02423
