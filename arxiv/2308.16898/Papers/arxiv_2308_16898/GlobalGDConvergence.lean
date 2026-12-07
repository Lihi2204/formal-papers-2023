module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davoud Ataee Tarzanagh, Yingcong Li,
   Christos Thrampoulidis, Samet Oymak, "Transformers as Support Vector Machines",
   arXiv:2308.16898 (v3), https://arxiv.org/abs/2308.16898. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_16898.Defs
public import Papers.arxiv_2308_16898.GlobalConvergence
public import Papers.arxiv_2308_16898.GradientSmoothness
public import Papers.arxiv_2308_16898.Separability

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Global Convergence of Gradient Descent from Zero Initialization

Formalization under standard Lean axioms of the two-stage gradient descent convergence theorem from
zero initialization under a separating initial gradient (Theorem 4 and its appendix restatement)
from Davoud Ataee Tarzanagh, Yingcong Li, Christos Thrampoulidis, and Samet Oymak, *"Transformers
as Support Vector Machines"* (`arXiv:2308.16898v3`).

## Main declarations

- **Two-stage gradient descent from zero**: `gdIterateWFromZero`, `gdIterateWFromZero_zero`,
  `gdIterateWFromZero_one`, `gdIterateWFromZero_succ_succ`,
  `gdIterateWFromZero_succ_eq_gdIterateW`.
- **Initial-gradient separability consequences**:
  `gradient_empRiskW_zero_ne_zero_of_initialGradSeparating`,
  `exists_separatesTokens_of_initialGradSeparating`,
  `exists_isAttSVM_of_initialGradSeparating`, `norm_svm_le_of_initialGradSeparating`,
  `gdIterateWFromZero_one_mem_globalSepCone`, `minTokenMargin`, `minTokenMargin_def`,
  `le_minTokenMargin_iff`, `minTokenMargin_le`.
- **Global non-stationarity, convergence, and cone invariance**: `thm_global_gd_no_stationary`,
  `thm_global_gd_no_stationary_main`, `thm_global_gd_conv_app`, `thm_global_gd_conv_main`,
  `thm_global_gd_cone_invariant`.

## Source correspondence

- `sections/sa-gd-converge.tex`: Theorem 4
  (`\label{conv:gd:w:global:nabla0}`: `gdIterateWFromZero`, `thm_global_gd_no_stationary_main`,
  `thm_global_gd_conv_main`).
- `supp/proof_convergence.tex`: Appendix Theorem 8
  (`\label{conv:gd:w:global:nabla0:app}`, items `\ref{lem:zglob:l1}`, `\ref{lem:zglob:l2}`,
  `\ref{lem:zglob:l3}` and condition `\eqref{assum:extra}`: `thm_global_gd_no_stationary`,
  `thm_global_gd_conv_app`, `thm_global_gd_cone_invariant`).

## Formalization Notes

None (uses the corrected `μ`-dependent cosine lower bound from `lem_glocal_cond` in
`GlobalConvergence.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2308_16898

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Private Helpers and Two-Stage GD Definition -/

section Helpers

private lemma exists_ne_fin {T : ℕ} (hT : 1 < T) (t₀ : Fin T) : ∃ t : Fin T, t ≠ t₀ := by
  by_cases h0 : (⟨0, Nat.zero_lt_of_lt hT⟩ : Fin T) = t₀
  · refine ⟨⟨1, hT⟩, fun h1 ↦ ?_⟩
    have : (0 : ℕ) = 1 := congrArg Fin.val (h0.trans h1.symm)
    omega
  · exact ⟨⟨0, Nat.zero_lt_of_lt hT⟩, h0⟩

private lemma frob_inner_smul_left {d : ℕ} (c : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    ⟪c • A, B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [Matrix.frobenius_inner_smul_left, RCLike.conj_to_real]

private lemma frob_inner_smul_right {d : ℕ} (c : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, frob_inner_smul_left, real_inner_comm]

private lemma norm_vecMulVec_eq {p q : Type*} [Fintype p] [Fintype q] (u : p → ℝ) (w : q → ℝ) :
    ‖Matrix.vecMulVec u w‖ = ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 w‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul_sum]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.vecMulVec_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma abs_dotProduct_mulVec_le {d : ℕ} (u z : Fin d → ℝ) (V : Matrix (Fin d) (Fin d) ℝ) :
    |u ⬝ᵥ (V *ᵥ z)| ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 z‖ * ‖V‖ := by
  rw [dotProduct_mulVec_eq_frobenius_inner]
  exact (abs_real_inner_le_norm (Matrix.vecMulVec u z) V).trans_eq (by rw [norm_vecMulVec_eq])

private lemma exists_exp_mul_le {a b B : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, B * Real.exp (-R * a) ≤ b := by
  by_cases hB : 0 < B
  · refine ⟨Real.log (B / b) / a, fun R hR ↦ ?_⟩
    have hRa : Real.log (B / b) ≤ R * a := (div_le_iff₀ ha).mp hR
    have hexp : Real.exp (-R * a) ≤ b / B := by
      calc Real.exp (-R * a)
          ≤ Real.exp (-Real.log (B / b)) := Real.exp_le_exp.mpr (by linarith)
        _ = b / B := by rw [Real.exp_neg, Real.exp_log (div_pos hB hb), inv_div]
    exact (mul_le_mul_of_nonneg_left hexp hB.le).trans_eq (mul_div_cancel₀ b hB.ne')
  · exact ⟨0, fun _ _ ↦
      (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hB) (Real.exp_pos _).le).trans hb.le⟩

private lemma isClosed_globalSepConeMain {n T d : ℕ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {z : Fin n → (Fin d → ℝ)} {opt : Fin n → Fin T} (μ : ℝ) {R : ℝ} (hR : 0 < R) :
    IsClosed (globalSepConeMain X z opt μ R) := by
  have heq : globalSepConeMain X z opt μ R =
      {W | R ≤ ‖W‖} ∩
        ⋂ (i : Fin n) (t : Fin T) (_ : t ≠ opt i),
          {W | μ * ‖W‖ ≤ ⟪Matrix.vecMulVec (X i (opt i) - X i t) (z i), W⟫_ℝ} := by
    ext W
    simp only [mem_globalSepConeMain_iff_of_pos X z opt W μ R hR, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq, dotProduct_mulVec_eq_frobenius_inner]
  rw [heq]
  refine (isClosed_le continuous_const continuous_norm).inter
    (isClosed_iInter fun i ↦ isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦ ?_)
  exact isClosed_le (continuous_const.mul continuous_norm) (continuous_const.inner continuous_id)

private lemma isClosed_globalSepCone {n T d : ℕ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {z : Fin n → (Fin d → ℝ)} {opt : Fin n → Fin T} {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (μ : ℝ) {R : ℝ} (hR : 0 < R) :
    IsClosed (globalSepCone X z opt W_mm μ R) := by
  rw [globalSepCone_eq_globalSepConeMain]
  exact isClosed_globalSepConeMain (μ / ‖W_mm‖) hR

private lemma tendsto_unit_of_inner_eventually_ge {d : ℕ} {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hW_mm : W_mm ≠ 0) {Wseq : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hne : ∀ᶠ k in Filter.atTop, Wseq k ≠ 0)
    (hcorr : ∀ ε > 0, ∀ᶠ k in Filter.atTop,
      1 - ε ≤ ⟪‖Wseq k‖⁻¹ • Wseq k, ‖W_mm‖⁻¹ • W_mm⟫_ℝ) :
    Filter.Tendsto (fun k ↦ ‖Wseq k‖⁻¹ • Wseq k) Filter.atTop (nhds (‖W_mm‖⁻¹ • W_mm)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (Metric.tendsto_atTop.mpr fun r hr ↦ ?_)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((hcorr (r ^ 2 / 4) (by positivity)).and hne)
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨hcor, hwk_ne⟩ := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hu1 : ‖‖Wseq k‖⁻¹ • Wseq k‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hwk_ne)]
  have hu2 : ‖‖W_mm‖⁻¹ • W_mm‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hW_mm)]
  have hsq : ‖‖Wseq k‖⁻¹ • Wseq k - ‖W_mm‖⁻¹ • W_mm‖ ^ 2 < r ^ 2 := by
    rw [norm_sub_sq_real, hu1, hu2]; nlinarith
  by_contra hge
  linarith [pow_le_pow_left₀ hr.le (not_lt.mp hge) 2]

private lemma lipConstW_pos_of_initialGradSeparating {n T d : ℕ} (hn : 0 < n) (hT : 1 < T)
    {ℓ : ℝ → ℝ} (hℓ : LossAssumption ℓ) {v : Fin d → ℝ} {Y : Fin n → ℝ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {opt : Fin n → Fin T} {ι : ℝ} (hinit : InitialGradSeparating ℓ v Y X z opt ι)
    {M₁ M₀ : ℝ} (hM₀_nonneg : 0 ≤ M₀)
    (hM₁ : ∀ u ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X), |deriv ℓ u| ≤ M₁) :
    0 < lipConstW v X z M₁ M₀ := by
  have hg_ne : gradient (empRiskW ℓ v Y X z) 0 ≠ 0 := by
    intro h0
    let i₀ : Fin n := ⟨0, hn⟩
    obtain ⟨t₀, ht₀⟩ := exists_ne_fin hT (opt i₀)
    have h1 := hinit.2 i₀ t₀ ht₀
    rw [h0, Matrix.zero_mulVec, dotProduct_zero] at h1
    linarith [hinit.1]
  rw [gradient_empRiskW hℓ.1 0, empRiskWGrad_def] at hg_ne
  have hex : ∃ i₀ : Fin n,
      deriv ℓ (Y i₀ * (v ⬝ᵥ attnOutput (X i₀) 0 (z i₀))) •
        Matrix.vecMulVec
          ((X i₀)ᵀ *ᵥ (softmaxJacobian (attnLogits (X i₀) 0 (z i₀)) *ᵥ (Y i₀ • (X i₀ *ᵥ v))))
          (z i₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hg_ne
    rw [Finset.sum_eq_zero fun i _ ↦ hall i, smul_zero]
  obtain ⟨i₀, hi₀⟩ := hex
  have hv_ne : v ≠ 0 := fun hv ↦ hi₀ (by simp [hv])
  have hX_ne : X i₀ ≠ 0 := fun hX ↦ hi₀ (by simp [hX])
  have hz_ne : z i₀ ≠ 0 := fun hz ↦ hi₀ (by simp [hz])
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le (abs_pos.mpr (ne_of_lt (hℓ.2.2.1 0)))
    (hM₁ 0 ⟨neg_nonpos.mpr (tokenScoreBound_nonneg v Y X), tokenScoreBound_nonneg v Y X⟩)
  have hv_pos : 0 < ‖WithLp.toLp 2 v‖ :=
    norm_pos_iff.mpr fun h ↦ hv_ne (funext fun j ↦ congrFun (congrArg WithLp.ofLp h) j)
  have hz_pos : 0 < ‖WithLp.toLp 2 (z i₀)‖ :=
    norm_pos_iff.mpr fun h ↦ hz_ne (funext fun j ↦ congrFun (congrArg WithLp.ofLp h) j)
  have hX_pos : 0 < Matrix.l2OpNorm (X i₀) :=
    lt_of_le_of_ne (Matrix.l2OpNorm_nonneg (X i₀)) (Ne.symm fun h ↦ hX_ne
      ((Matrix.l2OpNorm_eq_zero_iff (X i₀)).mp h))
  rw [lipConstW_def]
  exact mul_pos (by positivity) (lt_of_lt_of_le (by positivity) (Finset.single_le_sum
    (f := fun i : Fin n ↦ (‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (z i)‖ ^ 2 *
        Matrix.l2OpNorm (X i) ^ 3) *
      (M₀ * ‖WithLp.toLp 2 v‖ * Matrix.l2OpNorm (X i) + 3 * M₁))
    (fun i _ ↦ by have := Matrix.l2OpNorm_nonneg (X i); positivity) (Finset.mem_univ i₀)))

end Helpers

/-! ### 2. Two-Stage Gradient Descent from Zero Initialization -/

section TwoStageGD

/-- Two-stage gradient descent from zero initialization: `W(0) = 0`,
`W(1) = -R • (‖∇L(0)‖⁻¹ • ∇L(0))`, and `W(k + 1) = W(k) - η • ∇L(W(k))` for `k ≥ 1`. -/
noncomputable def gdIterateWFromZero {n T d : ℕ} (ℓ : ℝ → ℝ) (v : Fin d → ℝ) (Y : Fin n → ℝ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ)) (R η : ℝ) :
    ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => 0
  | 1 => -(R • (‖gradient (empRiskW ℓ v Y X z) 0‖⁻¹ • gradient (empRiskW ℓ v Y X z) 0))
  | k + 2 =>
    let W := gdIterateWFromZero ℓ v Y X z R η (k + 1)
    W - η • gradient (empRiskW ℓ v Y X z) W

@[simp]
lemma gdIterateWFromZero_zero {n T d : ℕ} (ℓ : ℝ → ℝ) (v : Fin d → ℝ) (Y : Fin n → ℝ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ)) (R η : ℝ) :
    gdIterateWFromZero ℓ v Y X z R η 0 = 0 := rfl

@[simp]
lemma gdIterateWFromZero_one {n T d : ℕ} (ℓ : ℝ → ℝ) (v : Fin d → ℝ) (Y : Fin n → ℝ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ)) (R η : ℝ) :
    gdIterateWFromZero ℓ v Y X z R η 1 =
      -(R • (‖gradient (empRiskW ℓ v Y X z) 0‖⁻¹ • gradient (empRiskW ℓ v Y X z) 0)) := rfl

@[simp]
lemma gdIterateWFromZero_succ_succ {n T d : ℕ} (ℓ : ℝ → ℝ) (v : Fin d → ℝ) (Y : Fin n → ℝ)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ)) (R η : ℝ) (k : ℕ) :
    gdIterateWFromZero ℓ v Y X z R η (k + 2) =
      gdIterateWFromZero ℓ v Y X z R η (k + 1) -
        η • gradient (empRiskW ℓ v Y X z) (gdIterateWFromZero ℓ v Y X z R η (k + 1)) := rfl

/-- Starting from step `1`, `gdIterateWFromZero` coincides with constant-stepsize gradient descent
`gdIterateW` initialized at `W(1)`. -/
theorem gdIterateWFromZero_succ_eq_gdIterateW {n T d : ℕ} (ℓ : ℝ → ℝ) (v : Fin d → ℝ)
    (Y : Fin n → ℝ) (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ))
    (R η : ℝ) (k : ℕ) :
    gdIterateWFromZero ℓ v Y X z R η (k + 1) =
      gdIterateW ℓ v Y X z η (gdIterateWFromZero ℓ v Y X z R η 1) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [gdIterateWFromZero_succ_succ, gdIterateW_succ, ih]

/-- Under `InitialGradSeparating` with `0 < n` and `1 < T`, the gradient at zero is nonzero. -/
theorem gradient_empRiskW_zero_ne_zero_of_initialGradSeparating {n T d : ℕ} (hn : 0 < n)
    (hT : 1 < T) {ℓ : ℝ → ℝ} {v : Fin d → ℝ} {Y : Fin n → ℝ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {opt : Fin n → Fin T} {ι : ℝ} (hinit : InitialGradSeparating ℓ v Y X z opt ι) :
    gradient (empRiskW ℓ v Y X z) 0 ≠ 0 := by
  intro h0
  let i₀ : Fin n := ⟨0, hn⟩
  obtain ⟨t₀, ht₀⟩ := exists_ne_fin hT (opt i₀)
  have h1 := hinit.2 i₀ t₀ ht₀
  rw [h0, Matrix.zero_mulVec, dotProduct_zero] at h1
  linarith [hinit.1]

/-- Under `InitialGradSeparating`, the rescaled negative initial gradient separates optimal tokens
from all non-optimal tokens. -/
theorem exists_separatesTokens_of_initialGradSeparating {n T d : ℕ} {ℓ : ℝ → ℝ} {v : Fin d → ℝ}
    {Y : Fin n → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {opt : Fin n → Fin T} {ι : ℝ} (hinit : InitialGradSeparating ℓ v Y X z opt ι) :
    ∃ W : Matrix (Fin d) (Fin d) ℝ, SeparatesTokens X z opt W := by
  refine ⟨ι⁻¹ • (-gradient (empRiskW ℓ v Y X z) 0), fun i t ht ↦ ?_⟩
  have h1 := hinit.2 i t ht
  rw [Matrix.smul_mulVec, Matrix.neg_mulVec, dotProduct_smul, dotProduct_neg, smul_eq_mul,
    show (X i (opt i) - X i t) ⬝ᵥ (gradient (empRiskW ℓ v Y X z) 0 *ᵥ z i) =
      -((X i t - X i (opt i)) ⬝ᵥ (gradient (empRiskW ℓ v Y X z) 0 *ᵥ z i)) by
      rw [sub_dotProduct, sub_dotProduct]; ring, neg_neg]
  exact (one_le_inv_mul₀ hinit.1).mpr h1

/-- Under `InitialGradSeparating`, the hard-margin attention SVM admits a minimizer. -/
theorem exists_isAttSVM_of_initialGradSeparating {n T d : ℕ} {ℓ : ℝ → ℝ} {v : Fin d → ℝ}
    {Y : Fin n → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {opt : Fin n → Fin T} {ι : ℝ} (hinit : InitialGradSeparating ℓ v Y X z opt ι) :
    ∃ W_mm : Matrix (Fin d) (Fin d) ℝ, IsAttSVM X z opt W_mm :=
  exists_isAttSVM_of_exists_separatesTokens
    (exists_separatesTokens_of_initialGradSeparating hinit)

/-- Under `InitialGradSeparating` and `IsAttSVM`, the SVM norm obeys
`‖W_mm‖ ≤ ‖∇L(0)‖ / ι`, hence `ι * ‖W_mm‖ / ‖∇L(0)‖ ≤ 1`. -/
theorem norm_svm_le_of_initialGradSeparating {n T d : ℕ} (hn : 0 < n) (hT : 1 < T) {ℓ : ℝ → ℝ}
    {v : Fin d → ℝ} {Y : Fin n → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {z : Fin n → (Fin d → ℝ)} {opt : Fin n → Fin T} {ι : ℝ}
    (hinit : InitialGradSeparating ℓ v Y X z opt ι) {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hsvm : IsAttSVM X z opt W_mm) :
    ‖W_mm‖ ≤ ‖gradient (empRiskW ℓ v Y X z) 0‖ / ι ∧
      ι * ‖W_mm‖ / ‖gradient (empRiskW ℓ v Y X z) 0‖ ≤ 1 := by
  have hg_pos : 0 < ‖gradient (empRiskW ℓ v Y X z) 0‖ :=
    norm_pos_iff.mpr (gradient_empRiskW_zero_ne_zero_of_initialGradSeparating hn hT hinit)
  have hsep : SeparatesTokens X z opt (ι⁻¹ • (-gradient (empRiskW ℓ v Y X z) 0)) := fun i t ht ↦ by
    have h1 := hinit.2 i t ht
    rw [Matrix.smul_mulVec, Matrix.neg_mulVec, dotProduct_smul, dotProduct_neg, smul_eq_mul,
      show (X i (opt i) - X i t) ⬝ᵥ (gradient (empRiskW ℓ v Y X z) 0 *ᵥ z i) =
        -((X i t - X i (opt i)) ⬝ᵥ (gradient (empRiskW ℓ v Y X z) 0 *ᵥ z i)) by
        rw [sub_dotProduct, sub_dotProduct]; ring, neg_neg]
    exact (one_le_inv_mul₀ hinit.1).mpr h1
  have hle : ‖W_mm‖ ≤ ‖gradient (empRiskW ℓ v Y X z) 0‖ / ι := by
    have h := hsvm.2 _ hsep
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hinit.1.le),
      inv_mul_eq_div] at h
    exact h
  refine ⟨hle, (div_le_one hg_pos).mpr ?_⟩
  have := (le_div_iff₀ hinit.1).mp hle
  linarith

/-- After the first rescaled gradient step from zero, `gdIterateWFromZero ... 1` has norm `R` and
lies inside `globalSepCone X z opt W_mm μ R` whenever `μ ≤ ι * ‖W_mm‖ / ‖∇L(0)‖`. -/
theorem gdIterateWFromZero_one_mem_globalSepCone {n T d : ℕ} (hn : 0 < n) (hT : 1 < T)
    {ℓ : ℝ → ℝ} {v : Fin d → ℝ} {Y : Fin n → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {z : Fin n → (Fin d → ℝ)} {opt : Fin n → Fin T} {ι : ℝ}
    (hinit : InitialGradSeparating ℓ v Y X z opt ι) {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hW_mm : 0 < ‖W_mm‖) {μ R η : ℝ} (hR : 0 < R)
    (hμ : μ ≤ ι * ‖W_mm‖ / ‖gradient (empRiskW ℓ v Y X z) 0‖) :
    ‖gdIterateWFromZero ℓ v Y X z R η 1‖ = R ∧
      gdIterateWFromZero ℓ v Y X z R η 1 ∈ globalSepCone X z opt W_mm μ R := by
  set g0 := gradient (empRiskW ℓ v Y X z) 0
  have hg_pos : 0 < ‖g0‖ :=
    norm_pos_iff.mpr (gradient_empRiskW_zero_ne_zero_of_initialGradSeparating hn hT hinit)
  have hnorm : ‖gdIterateWFromZero ℓ v Y X z R η 1‖ = R := by
    rw [gdIterateWFromZero_one, norm_neg, norm_smul, norm_smul,
      Real.norm_of_nonneg hR.le, Real.norm_of_nonneg (inv_nonneg.mpr hg_pos.le),
      inv_mul_cancel₀ hg_pos.ne', mul_one]
  refine ⟨hnorm, ⟨⟨norm_pos_iff.mp (hnorm.symm ▸ hR), fun i t ht ↦ ?_⟩, hnorm.symm.le⟩⟩
  rw [hnorm, gdIterateWFromZero_one, ← dotProduct_mulVec_eq_frobenius_inner, smul_neg, smul_smul,
    inv_mul_cancel₀ hR.ne', one_smul, Matrix.neg_mulVec, Matrix.smul_mulVec, dotProduct_neg,
    dotProduct_smul, smul_eq_mul,
    show (X i (opt i) - X i t) ⬝ᵥ (g0 *ᵥ z i) = -((X i t - X i (opt i)) ⬝ᵥ (g0 *ᵥ z i)) by
      rw [sub_dotProduct, sub_dotProduct]; ring,
    mul_neg, neg_neg]
  have h1 : μ / ‖W_mm‖ ≤ ι / ‖g0‖ := by
    rw [div_le_div_iff₀ hW_mm hg_pos]
    have h2 := (le_div_iff₀ hg_pos).mp hμ
    linarith
  have h2 : ι / ‖g0‖ ≤ ‖g0‖⁻¹ * ((X i t - X i (opt i)) ⬝ᵥ (g0 *ᵥ z i)) := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hinit.2 i t ht) (inv_nonneg.mpr hg_pos.le)
  exact h1.trans h2

/-- Minimum token separation margin
`min_{i, t ≠ opt i} ⟪(X i (opt i) - X i t) (z i)ᵀ, W⟫`. -/
noncomputable def minTokenMargin {n T d : ℕ} (hn : 0 < n) (hT : 1 < T)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ))
    (opt : Fin n → Fin T) (W : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  let P : Finset (Fin n × Fin T) := Finset.univ.filter fun p ↦ p.2 ≠ opt p.1
  have hP : P.Nonempty := by
    let i₀ : Fin n := ⟨0, hn⟩
    let t₀ : Fin T := if (⟨0, Nat.zero_lt_of_lt hT⟩ : Fin T) = opt i₀ then ⟨1, hT⟩
      else ⟨0, Nat.zero_lt_of_lt hT⟩
    have ht₀ : t₀ ≠ opt i₀ := by
      dsimp only [t₀]
      split_ifs with h0
      · intro h1; have : (0 : ℕ) = 1 := congrArg Fin.val (h0.trans h1.symm); omega
      · exact h0
    exact ⟨(i₀, t₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀⟩⟩
  P.inf' hP fun p ↦ (X p.1 (opt p.1) - X p.1 p.2) ⬝ᵥ (W *ᵥ z p.1)

lemma minTokenMargin_def {n T d : ℕ} (hn : 0 < n) (hT : 1 < T)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ))
    (opt : Fin n → Fin T) (W : Matrix (Fin d) (Fin d) ℝ)
    (hP : (Finset.univ.filter fun p : Fin n × Fin T ↦ p.2 ≠ opt p.1).Nonempty) :
    minTokenMargin hn hT X z opt W =
      (Finset.univ.filter fun p : Fin n × Fin T ↦ p.2 ≠ opt p.1).inf' hP
        (fun p ↦ (X p.1 (opt p.1) - X p.1 p.2) ⬝ᵥ (W *ᵥ z p.1)) := rfl

/-- `c ≤ minTokenMargin hn hT X z opt W` iff every non-optimal token has margin at least `c`. -/
theorem le_minTokenMargin_iff {n T d : ℕ} (hn : 0 < n) (hT : 1 < T)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ))
    (opt : Fin n → Fin T) (W : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) :
    c ≤ minTokenMargin hn hT X z opt W ↔
      ∀ i : Fin n, ∀ t : Fin T, t ≠ opt i → c ≤ (X i (opt i) - X i t) ⬝ᵥ (W *ᵥ z i) := by
  obtain ⟨t₀, ht₀⟩ := exists_ne_fin hT (opt ⟨0, hn⟩)
  have hP : (Finset.univ.filter fun p : Fin n × Fin T ↦ p.2 ≠ opt p.1).Nonempty :=
    ⟨(⟨0, hn⟩, t₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀⟩⟩
  rw [minTokenMargin_def hn hT X z opt W hP, Finset.le_inf'_iff]
  constructor
  · intro h i t ht
    exact h (i, t) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
  · intro h p hp
    exact h p.1 p.2 (Finset.mem_filter.mp hp).2

/-- `minTokenMargin` is bounded above by every non-optimal token's separation margin. -/
theorem minTokenMargin_le {n T d : ℕ} (hn : 0 < n) (hT : 1 < T)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ))
    (opt : Fin n → Fin T) (W : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) (t : Fin T)
    (ht : t ≠ opt i) :
    minTokenMargin hn hT X z opt W ≤ (X i (opt i) - X i t) ⬝ᵥ (W *ᵥ z i) :=
  (le_minTokenMargin_iff hn hT X z opt W _).mp le_rfl i t ht

end TwoStageGD

/-! ### 3. Global Non-Stationarity, Directional Convergence, and Cone Invariance (Theorem 4) -/

section GlobalGDFromZero

/-- Absence of stationary points in `globalSepCone X z opt W_mm μ R` for every `μ > 0` and
sufficiently large `R > 0` (Appendix Theorem `\label{conv:gd:w:global:nabla0:app}`, item L1). -/
theorem thm_global_gd_no_stationary {n T d : ℕ} (hn : 0 < n) (hT : 1 < T) {ℓ : ℝ → ℝ}
    (hℓ : LossAssumption ℓ) {v : Fin d → ℝ} {Y : Fin n → ℝ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {opt : Fin n → Fin T}
    (hopt : ∀ i : Fin n, IsUniqueOptimalToken (fun t ↦ tokenScore v (Y i) (X i t)) (opt i))
    {W_mm : Matrix (Fin d) (Fin d) ℝ} (hsvm : IsAttSVM X z opt W_mm) :
    ∀ μ > 0, ∃ R > 0, ∀ W ∈ globalSepCone X z opt W_mm μ R,
      gradient (empRiskW ℓ v Y X z) W ≠ 0 := by
  obtain ⟨_, _, _, _, hcond⟩ := lem_glocal_cond hn hT hℓ hopt hsvm
  intro μ hμ
  obtain ⟨R, hR_pos, hR⟩ := hcond μ hμ
  exact ⟨R, hR_pos, fun W hW ↦ (hR W hW).1⟩

/-- Absence of stationary points in the main-text cone `globalSepConeMain X z opt μ R` for every
`μ > 0` and sufficiently large `R > 0` (Theorem 4, bullet 1). -/
theorem thm_global_gd_no_stationary_main {n T d : ℕ} (hn : 0 < n) (hT : 1 < T) {ℓ : ℝ → ℝ}
    (hℓ : LossAssumption ℓ) {v : Fin d → ℝ} {Y : Fin n → ℝ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {opt : Fin n → Fin T}
    (hopt : ∀ i : Fin n, IsUniqueOptimalToken (fun t ↦ tokenScore v (Y i) (X i t)) (opt i))
    {ι : ℝ} (hinit : InitialGradSeparating ℓ v Y X z opt ι) :
    ∀ μ > 0, ∃ R > 0, ∀ W ∈ globalSepConeMain X z opt μ R,
      gradient (empRiskW ℓ v Y X z) W ≠ 0 := by
  obtain ⟨W_mm, hsvm⟩ := exists_isAttSVM_of_initialGradSeparating hinit
  have hWmm_pos : 0 < ‖W_mm‖ := hsvm.1.norm_pos hn hT
  intro μ hμ
  obtain ⟨R, hR_pos, hno⟩ :=
    thm_global_gd_no_stationary hn hT hℓ hopt hsvm (μ * ‖W_mm‖) (mul_pos hμ hWmm_pos)
  refine ⟨R, hR_pos, fun W hW ↦ hno W ?_⟩
  rw [globalSepCone_eq_globalSepConeMain, mul_div_cancel_right₀ μ hWmm_pos.ne']
  exact hW

/-- Global directional convergence of two-stage gradient descent from zero initialization when all
iterates `k ≥ 1` remain in `globalSepCone X z opt W_mm μ R`
(Appendix Theorem `\label{conv:gd:w:global:nabla0:app}`, item L2). -/
theorem thm_global_gd_conv_app {n T d : ℕ} (hn : 0 < n) (hT : 1 < T) {ℓ : ℝ → ℝ}
    (hℓ : LossAssumption ℓ) {v : Fin d → ℝ} {Y : Fin n → ℝ} (hY : IsBinaryLabel Y)
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {opt : Fin n → Fin T}
    (hopt : ∀ i : Fin n, IsUniqueOptimalToken (fun t ↦ tokenScore v (Y i) (X i t)) (opt i))
    {W_mm : Matrix (Fin d) (Fin d) ℝ} (hsvm : IsAttSVM X z opt W_mm)
    {M₁ M₀ : ℝ} (hM₁_nonneg : 0 ≤ M₁) (hM₀_nonneg : 0 ≤ M₀)
    (hM₁ : ∀ u ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X), |deriv ℓ u| ≤ M₁)
    (hM₀ : ∀ u ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X),
      ∀ w ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X),
        |deriv ℓ u - deriv ℓ w| ≤ M₀ * |u - w|)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ R₀ > 0, ∀ R ≥ R₀, ∀ η > 0, η * lipConstW v X z M₁ M₀ ≤ 1 →
      (∀ k ≥ 1, gdIterateWFromZero ℓ v Y X z R η k ∈ globalSepCone X z opt W_mm μ R) →
      Filter.Tendsto (fun k ↦ ‖gdIterateWFromZero ℓ v Y X z R η k‖) Filter.atTop Filter.atTop ∧
      Filter.Tendsto
        (fun k ↦ ‖gdIterateWFromZero ℓ v Y X z R η k‖⁻¹ • gdIterateWFromZero ℓ v Y X z R η k)
        Filter.atTop (nhds (‖W_mm‖⁻¹ • W_mm)) := by
  have hWmm_ne : W_mm ≠ 0 := hsvm.1.ne_zero hn hT
  have hWmm_pos : 0 < ‖W_mm‖ := norm_pos_iff.mpr hWmm_ne
  obtain ⟨R_stat, hR_stat_pos, hno_stat_base⟩ :=
    thm_global_gd_no_stationary hn hT hℓ hopt hsvm μ hμ
  let R₀ : ℝ := max R_stat (1 / 2)
  have hR₀_half : 1 / 2 ≤ R₀ := le_max_right _ _
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le (by norm_num) hR₀_half
  refine ⟨R₀, hR₀_pos, fun R hR η hη_pos hηL hcone ↦ ?_⟩
  have hR_pos : 0 < R := hR₀_pos.trans_le hR
  have hR_half : 1 / 2 ≤ R := hR₀_half.trans hR
  have hR_stat : R_stat ≤ R := (le_max_left _ _).trans hR
  have hno_stat : ∀ W ∈ globalSepCone X z opt W_mm μ R, gradient (empRiskW ℓ v Y X z) W ≠ 0 :=
    fun W hW ↦ hno_stat_base W ⟨hW.1, hR_stat.trans hW.2⟩
  let W₁ : Matrix (Fin d) (Fin d) ℝ := gdIterateWFromZero ℓ v Y X z R η 1
  let Wseq : ℕ → Matrix (Fin d) (Fin d) ℝ := gdIterateW ℓ v Y X z η W₁
  have hWseq_eq (k : ℕ) : gdIterateWFromZero ℓ v Y X z R η (k + 1) = Wseq k :=
    gdIterateWFromZero_succ_eq_gdIterateW ℓ v Y X z R η k
  have hcone_shift (k : ℕ) : Wseq k ∈ globalSepCone X z opt W_mm μ R := by
    rw [← hWseq_eq k]; exact hcone (k + 1) (Nat.succ_pos k)
  have hnorm_shift : Filter.Tendsto (fun k ↦ ‖Wseq k‖) Filter.atTop Filter.atTop :=
    tendsto_norm_gdIterateW_atTop_of_closed_no_stationary hℓ.raw hY hM₁_nonneg hM₀_nonneg
      hM₁ hM₀ hη_pos hηL (isClosed_globalSepCone μ hR_pos) hno_stat hcone_shift
  have hnorm_atTop :
      Filter.Tendsto (fun k ↦ ‖gdIterateWFromZero ℓ v Y X z R η k‖) Filter.atTop Filter.atTop := by
    refine (Filter.tendsto_add_atTop_iff_nat 1).mp ?_
    simpa only [hWseq_eq] using hnorm_shift
  have hunit_shift :
      Filter.Tendsto (fun k ↦ ‖Wseq k‖⁻¹ • Wseq k) Filter.atTop (nhds (‖W_mm‖⁻¹ • W_mm)) := by
    refine tendsto_unit_of_inner_eventually_ge hWmm_ne
      (Filter.Eventually.of_forall fun k ↦ (hcone_shift k).1.1) fun ε hε ↦ ?_
    set δ_ε : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ_ε := lt_min (half_pos hε) (by norm_num)
    have h2δ_le : 2 * δ_ε ≤ ε := by linarith [min_le_left (ε / 2) (1 / 2 : ℝ)]
    have h1mδ : 0 < 1 - δ_ε := by linarith [min_le_right (ε / 2) (1 / 2 : ℝ)]
    obtain ⟨R_ε, hR_ε_ge, hcorr_ε⟩ :=
      lem_glocal_corr hn hT hℓ hopt hsvm μ hμ R hR_pos (δ_ε / (1 - δ_ε)) (div_pos hδ_pos h1mδ)
    obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (hnorm_shift.eventually_ge_atTop R_ε)
    let L_min : ℝ := (1 / (n : ℝ)) * ∑ _i : Fin n, ℓ (tokenScoreBound v Y X)
    let f : ℕ → ℝ := fun k ↦
      ⟪Wseq k, ‖W_mm‖⁻¹ • W_mm⟫_ℝ - (1 - δ_ε) * (‖Wseq k‖ + 2 * η * empRiskW ℓ v Y X z (Wseq k))
    have hf_step (k : ℕ) (hk : k₀ ≤ k) : f k ≤ f (k + 1) := by
      have hWk_half : 1 / 2 ≤ ‖Wseq k‖ := hR_half.trans (hR_ε_ge.trans (hk₀ k hk))
      have hWk_pos : 0 < ‖Wseq k‖ := by linarith
      set g_k := gradient (empRiskW ℓ v Y X z) (Wseq k)
      have hdiff_W : Wseq (k + 1) - Wseq k = -η • g_k := by
        simp only [Wseq, gdIterateW_succ, g_k, neg_smul]; abel
      have hstep1 : (1 - δ_ε) * ⟪Wseq (k + 1) - Wseq k, ‖Wseq k‖⁻¹ • Wseq k⟫_ℝ ≤
          ⟪Wseq (k + 1) - Wseq k, ‖W_mm‖⁻¹ • W_mm⟫_ℝ := by
        have hc := hcorr_ε (Wseq k) ⟨(hcone_shift k).1, hk₀ k hk⟩
        have hfac : (1 - δ_ε) * (1 + δ_ε / (1 - δ_ε)) = 1 := by field_simp [h1mδ.ne']; ring
        have hm := mul_le_mul_of_nonneg_left hc h1mδ.le
        rw [← mul_assoc, hfac, one_mul] at hm
        rw [hdiff_W, frob_inner_smul_left, frob_inner_smul_left]; nlinarith
      have hpol : ⟪Wseq (k + 1) - Wseq k, ‖Wseq k‖⁻¹ • Wseq k⟫_ℝ =
          (‖Wseq (k + 1)‖ ^ 2 - ‖Wseq k‖ ^ 2) / (2 * ‖Wseq k‖) -
            ‖Wseq (k + 1) - Wseq k‖ ^ 2 / (2 * ‖Wseq k‖) := by
        have hsq : ‖Wseq (k + 1)‖ ^ 2 =
            ‖Wseq k‖ ^ 2 + 2 * ⟪Wseq (k + 1) - Wseq k, Wseq k⟫_ℝ +
              ‖Wseq (k + 1) - Wseq k‖ ^ 2 := by
          have hsum : Wseq (k + 1) = Wseq k + (Wseq (k + 1) - Wseq k) := by abel
          conv_lhs => rw [hsum]
          rw [norm_add_sq_real, real_inner_comm]
        rw [frob_inner_smul_right]; field_simp [hWk_pos.ne']; linarith
      have ht1 : ‖Wseq (k + 1)‖ - ‖Wseq k‖ ≤
          (‖Wseq (k + 1)‖ ^ 2 - ‖Wseq k‖ ^ 2) / (2 * ‖Wseq k‖) :=
        (le_div_iff₀ (by linarith)).mpr (by nlinarith [sq_nonneg (‖Wseq (k + 1)‖ - ‖Wseq k‖)])
      have ht2 : ‖Wseq (k + 1) - Wseq k‖ ^ 2 / (2 * ‖Wseq k‖) ≤
          2 * η * (empRiskW ℓ v Y X z (Wseq k) - empRiskW ℓ v Y X z (Wseq (k + 1))) := by
        have hd1 : ‖Wseq (k + 1) - Wseq k‖ ^ 2 / (2 * ‖Wseq k‖) ≤ ‖Wseq (k + 1) - Wseq k‖ ^ 2 :=
          div_le_self (sq_nonneg _) (by linarith)
        have hnd : ‖Wseq (k + 1) - Wseq k‖ ^ 2 = η ^ 2 * ‖g_k‖ ^ 2 := by
          rw [hdiff_W, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hη_pos]; ring
        nlinarith [empRiskW_gdIterateW_step hℓ.raw hY hM₁_nonneg hM₀_nonneg hM₁ hM₀ hη_pos hηL W₁ k]
      have hsi := (mul_le_mul_of_nonneg_left (by linarith :
          (‖Wseq (k + 1)‖ - ‖Wseq k‖) -
            2 * η * (empRiskW ℓ v Y X z (Wseq k) - empRiskW ℓ v Y X z (Wseq (k + 1))) ≤
            ⟪Wseq (k + 1) - Wseq k, ‖Wseq k‖⁻¹ • Wseq k⟫_ℝ) h1mδ.le).trans hstep1
      rw [inner_sub_left] at hsi; simp only [f]; linarith
    have hf_ge (k : ℕ) (hk : k₀ ≤ k) : f k₀ ≤ f k := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      clear hk
      induction m with
      | zero => simp
      | succ m ih => exact ih.trans (hf_step (k₀ + m) (Nat.le_add_right k₀ m))
    set C_ε : ℝ := 2 * η * (1 - δ_ε) * L_min + f k₀
    refine ((hnorm_shift.eventually_ge_atTop (max R_ε (|C_ε| / δ_ε))).and
      (Filter.eventually_ge_atTop k₀)).mono fun k ⟨hnorm_k, hk⟩ ↦ ?_
    have hWk_pos : 0 < ‖Wseq k‖ :=
      hR_pos.trans_le (hR_ε_ge.trans ((le_max_left _ _).trans hnorm_k))
    have hinner_k : (1 - δ_ε) * ‖Wseq k‖ + C_ε ≤ ⟪Wseq k, ‖W_mm‖⁻¹ • W_mm⟫_ℝ := by
      have h1 : 2 * η * (1 - δ_ε) * L_min ≤ (1 - δ_ε) * (2 * η * empRiskW ℓ v Y X z (Wseq k)) := by
        nlinarith [empRiskW_ge_score_bound hℓ.2.1 v Y X z (Wseq k), mul_pos hη_pos h1mδ]
      have hfk := hf_ge k hk; simp only [f, C_ε] at hfk ⊢; linarith
    have hdiv_k : 1 - δ_ε + C_ε / ‖Wseq k‖ ≤ ⟪‖Wseq k‖⁻¹ • Wseq k, ‖W_mm‖⁻¹ • W_mm⟫_ℝ := by
      rw [frob_inner_smul_left]
      have hd := div_le_div_of_nonneg_right hinner_k hWk_pos.le
      have hl : ((1 - δ_ε) * ‖Wseq k‖ + C_ε) / ‖Wseq k‖ = 1 - δ_ε + C_ε / ‖Wseq k‖ := by
        field_simp [hWk_pos.ne']
      have hr : ⟪Wseq k, ‖W_mm‖⁻¹ • W_mm⟫_ℝ / ‖Wseq k‖ =
          ‖Wseq k‖⁻¹ * ⟪Wseq k, ‖W_mm‖⁻¹ • W_mm⟫_ℝ := by ring
      linarith
    have hC_b : -δ_ε ≤ C_ε / ‖Wseq k‖ := (le_div_iff₀ hWk_pos).mpr
      (by linarith [neg_abs_le C_ε, (div_le_iff₀ hδ_pos).mp ((le_max_right _ _).trans hnorm_k)])
    linarith
  refine ⟨hnorm_atTop, (Filter.tendsto_add_atTop_iff_nat 1).mp ?_⟩
  simpa only [hWseq_eq] using hunit_shift

/-- Global directional convergence of two-stage gradient descent from zero initialization in the
main-text cone `globalSepConeMain X z opt μ R` (Theorem 4, bullet 2). -/
theorem thm_global_gd_conv_main {n T d : ℕ} (hn : 0 < n) (hT : 1 < T) {ℓ : ℝ → ℝ}
    (hℓ : LossAssumption ℓ) {v : Fin d → ℝ} {Y : Fin n → ℝ} (hY : IsBinaryLabel Y)
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {opt : Fin n → Fin T}
    (hopt : ∀ i : Fin n, IsUniqueOptimalToken (fun t ↦ tokenScore v (Y i) (X i t)) (opt i))
    {ι : ℝ} (hinit : InitialGradSeparating ℓ v Y X z opt ι)
    {W_mm : Matrix (Fin d) (Fin d) ℝ} (hsvm : IsAttSVM X z opt W_mm)
    {M₁ M₀ : ℝ} (hM₁_nonneg : 0 ≤ M₁) (hM₀_nonneg : 0 ≤ M₀)
    (hM₁ : ∀ u ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X), |deriv ℓ u| ≤ M₁)
    (hM₀ : ∀ u ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X),
      ∀ w ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X),
        |deriv ℓ u - deriv ℓ w| ≤ M₀ * |u - w|)
    {μ : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) (ι / ‖gradient (empRiskW ℓ v Y X z) 0‖)) :
    ∃ R₀ > 0, ∀ R ≥ R₀, ∀ η > 0, η * lipConstW v X z M₁ M₀ ≤ 1 →
      (∀ k ≥ 1, gdIterateWFromZero ℓ v Y X z R η k ∈ globalSepConeMain X z opt μ R) →
      gdIterateWFromZero ℓ v Y X z R η 1 ∈ globalSepConeMain X z opt μ R ∧
      Filter.Tendsto (fun k ↦ ‖gdIterateWFromZero ℓ v Y X z R η k‖) Filter.atTop Filter.atTop ∧
      Filter.Tendsto
        (fun k ↦ ‖gdIterateWFromZero ℓ v Y X z R η k‖⁻¹ • gdIterateWFromZero ℓ v Y X z R η k)
        Filter.atTop (nhds (‖W_mm‖⁻¹ • W_mm)) := by
  have hWmm_pos : 0 < ‖W_mm‖ := hsvm.1.norm_pos hn hT
  have hμ_le : μ * ‖W_mm‖ ≤ ι * ‖W_mm‖ / ‖gradient (empRiskW ℓ v Y X z) 0‖ := by
    have := mul_le_mul_of_nonneg_right hμ.2.le hWmm_pos.le
    rwa [div_mul_eq_mul_div] at this
  obtain ⟨R₀, hR₀_pos, hconv⟩ := thm_global_gd_conv_app hn hT hℓ hY hopt hsvm
    hM₁_nonneg hM₀_nonneg hM₁ hM₀ (mul_pos hμ.1 hWmm_pos)
  refine ⟨R₀, hR₀_pos, fun R hR η hη hηL hcone ↦ ?_⟩
  have hR_pos : 0 < R := hR₀_pos.trans_le hR
  have h1 := (gdIterateWFromZero_one_mem_globalSepCone (η := η) hn hT hinit hWmm_pos hR_pos hμ_le).2
  rw [globalSepCone_eq_globalSepConeMain, mul_div_cancel_right₀ μ hWmm_pos.ne'] at h1
  exact ⟨h1, hconv R hR η hη hηL fun k hk ↦ by
    rw [globalSepCone_eq_globalSepConeMain, mul_div_cancel_right₀ μ hWmm_pos.ne']
    exact hcone k hk⟩

private lemma globalSepCone_gd_step {n T d : ℕ} (hn : 0 < n) (hT : 1 < T)
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)} {opt : Fin n → Fin T}
    {W_mm W g : Matrix (Fin d) (Fin d) ℝ} {μ R η ε₀ ρ : ℝ}
    (hW_mm : 0 < ‖W_mm‖) (hμ_pos : 0 < μ) (h1mε₀ : 0 < 1 - ε₀) (hη_pos : 0 < η)
    (hR_half : 1 / 2 ≤ R) (hW : W ∈ globalSepCone X z opt W_mm μ R)
    (hneg_W : ⟪g, W⟫_ℝ < 0)
    (hρ_eq : (1 - ε₀) * ρ = -⟪g, ‖W_mm‖⁻¹ • W_mm⟫_ℝ)
    (hρ_ge : -⟪g, ‖W‖⁻¹ • W⟫_ℝ ≤ ρ)
    (hstep_ctrl : η * ‖g‖ ^ 2 ≤ (1 - 2 * ε₀) * ρ)
    (hextra : minTokenMargin hn hT X z opt W -
        (2 * η * μ / ‖W_mm‖ ^ 2) * ⟪g, W_mm⟫_ℝ ≤
      minTokenMargin hn hT X z opt (W - η • g)) :
    W - η • g ∈ globalSepCone X z opt W_mm μ R := by
  set Θ : ℝ := 1 / ‖W_mm‖
  have hΘ_pos : 0 < Θ := div_pos one_pos hW_mm
  have hW_ge : R ≤ ‖W‖ := hW.2
  have hW_half : 1 / 2 ≤ ‖W‖ := hR_half.trans hW_ge
  have hW_pos : 0 < ‖W‖ := by linarith
  set W' := W - η • g
  have hW'_sq : ‖W'‖ ^ 2 = ‖W‖ ^ 2 - 2 * η * ⟪g, W⟫_ℝ + η ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη_pos.le, frob_inner_smul_right,
      real_inner_comm W g]; ring
  have hnorm_ge : ‖W‖ ≤ ‖W'‖ :=
    le_of_sq_le_sq (by rw [hW'_sq]; nlinarith [sq_nonneg ‖g‖]) (norm_nonneg _)
  have hW'_pos : 0 < ‖W'‖ := hW_pos.trans_le hnorm_ge
  have hmin_W : μ * Θ * ‖W‖ ≤ minTokenMargin hn hT X z opt W := by
    rw [le_minTokenMargin_iff]
    intro i t ht
    have hsep_i := hW.1.2 i t ht
    rw [← dotProduct_mulVec_eq_frobenius_inner, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul] at hsep_i
    have hmul := (le_inv_mul_iff₀ hW_pos).mp hsep_i
    exact (show μ * Θ * ‖W‖ = ‖W‖ * (μ / ‖W_mm‖) by simp only [Θ]; ring).trans_le hmul
  have hmin_W' :
      μ * Θ + (2 * η * (1 - ε₀) * (μ * Θ) * ρ) / ‖W‖ ≤
        minTokenMargin hn hT X z opt W' / ‖W‖ := by
    have hrew : -(2 * η * μ / ‖W_mm‖ ^ 2) * ⟪g, W_mm⟫_ℝ =
        2 * η * (1 - ε₀) * (μ * Θ) * ρ := by
      have hg_mm : -⟪g, ‖W_mm‖⁻¹ • W_mm⟫_ℝ = (1 - ε₀) * ρ := hρ_eq.symm
      rw [frob_inner_smul_right] at hg_mm
      have h1 : -⟪g, W_mm⟫_ℝ = ‖W_mm‖ * ((1 - ε₀) * ρ) := by
        have := congrArg (‖W_mm‖ * ·) hg_mm
        simp only [mul_neg] at this
        have hcancel : ‖W_mm‖ * (‖W_mm‖⁻¹ * ⟪g, W_mm⟫_ℝ) = ⟪g, W_mm⟫_ℝ := by
          field_simp [hW_mm.ne']
        linarith
      have h2 : -(2 * η * μ / ‖W_mm‖ ^ 2) * ⟪g, W_mm⟫_ℝ =
          (2 * η * μ / ‖W_mm‖ ^ 2) * (-⟪g, W_mm⟫_ℝ) := by ring
      rw [h2, h1]; simp only [Θ]; field_simp [hW_mm.ne']
    have hnum : μ * Θ * ‖W‖ + 2 * η * (1 - ε₀) * (μ * Θ) * ρ ≤
        minTokenMargin hn hT X z opt W' := by linarith
    have hd := div_le_div_of_nonneg_right hnum hW_pos.le
    have hl : (μ * Θ * ‖W‖ + 2 * η * (1 - ε₀) * (μ * Θ) * ρ) / ‖W‖ =
        μ * Θ + (2 * η * (1 - ε₀) * (μ * Θ) * ρ) / ‖W‖ := by field_simp [hW_pos.ne']
    linarith
  have hratio_hi : ‖W'‖ / ‖W‖ ≤ 1 + (η / ‖W‖) * ρ + η ^ 2 * ‖g‖ ^ 2 / ‖W‖ := by
    have hdiv : ‖W'‖ / ‖W‖ ≤ (‖W'‖ ^ 2 + ‖W‖ ^ 2) / (2 * ‖W‖ ^ 2) := by
      have h1 := div_le_div_of_nonneg_right
        (show 2 * ‖W‖ * ‖W'‖ ≤ ‖W'‖ ^ 2 + ‖W‖ ^ 2 by nlinarith [sq_nonneg (‖W'‖ - ‖W‖)])
        (by positivity : 0 ≤ 2 * ‖W‖ ^ 2)
      have h2 : (2 * ‖W‖ * ‖W'‖) / (2 * ‖W‖ ^ 2) = ‖W'‖ / ‖W‖ := by field_simp [hW_pos.ne']
      linarith
    have hrew : (‖W'‖ ^ 2 + ‖W‖ ^ 2) / (2 * ‖W‖ ^ 2) =
        1 + (η / ‖W‖) * (-⟪g, ‖W‖⁻¹ • W⟫_ℝ) + η ^ 2 * ‖g‖ ^ 2 / (2 * ‖W‖ ^ 2) := by
      rw [hW'_sq, frob_inner_smul_right]; field_simp [hW_pos.ne']; ring
    have ht1 : (η / ‖W‖) * (-⟪g, ‖W‖⁻¹ • W⟫_ℝ) ≤ (η / ‖W‖) * ρ :=
      mul_le_mul_of_nonneg_left hρ_ge (div_nonneg hη_pos.le hW_pos.le)
    have ht2 : η ^ 2 * ‖g‖ ^ 2 / (2 * ‖W‖ ^ 2) ≤ η ^ 2 * ‖g‖ ^ 2 / ‖W‖ :=
      div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg η) (sq_nonneg ‖g‖)) hW_pos
        (by nlinarith)
    linarith
  have hprod : (μ * Θ) * (‖W'‖ / ‖W‖) ≤ minTokenMargin hn hT X z opt W' / ‖W‖ := by
    have h1 := mul_le_mul_of_nonneg_left hratio_hi (mul_pos hμ_pos hΘ_pos).le
    have h2 : (μ * Θ) * (1 + (η / ‖W‖) * ρ + η ^ 2 * ‖g‖ ^ 2 / ‖W‖) =
        μ * Θ + (η * (μ * Θ) / ‖W‖) * (ρ + η * ‖g‖ ^ 2) := by ring
    have h3 : (η * (μ * Θ) / ‖W‖) * (ρ + η * ‖g‖ ^ 2) ≤
        (η * (μ * Θ) / ‖W‖) * (2 * (1 - ε₀) * ρ) :=
      mul_le_mul_of_nonneg_left (by linarith)
        (div_nonneg (mul_nonneg hη_pos.le (mul_pos hμ_pos hΘ_pos).le) hW_pos.le)
    have h4 : (η * (μ * Θ) / ‖W‖) * (2 * (1 - ε₀) * ρ) =
        (2 * η * (1 - ε₀) * (μ * Θ) * ρ) / ‖W‖ := by ring
    linarith
  refine ⟨⟨norm_pos_iff.mp hW'_pos, fun i t ht ↦ ?_⟩, hW_ge.trans hnorm_ge⟩
  rw [← dotProduct_mulVec_eq_frobenius_inner, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hle_min : minTokenMargin hn hT X z opt W' ≤ (X i (opt i) - X i t) ⬝ᵥ (W' *ᵥ z i) :=
    minTokenMargin_le hn hT X z opt W' i t ht
  have hdiv_le : μ / ‖W_mm‖ ≤ minTokenMargin hn hT X z opt W' / ‖W'‖ := by
    have hm := mul_le_mul_of_nonneg_left hprod (div_nonneg hW_pos.le hW'_pos.le)
    have hl : (‖W‖ / ‖W'‖) * ((μ * Θ) * (‖W'‖ / ‖W‖)) = μ / ‖W_mm‖ := by
      simp only [Θ]; field_simp [hW_pos.ne', hW'_pos.ne', hW_mm.ne']
    have hr : (‖W‖ / ‖W'‖) * (minTokenMargin hn hT X z opt W' / ‖W‖) =
        minTokenMargin hn hT X z opt W' / ‖W'‖ := by field_simp [hW_pos.ne', hW'_pos.ne']
    linarith
  exact hdiv_le.trans (by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hle_min (inv_nonneg.mpr hW'_pos.le))

/-- Cone invariance for two-stage gradient descent from zero initialization: under the margin-gain
condition `\eqref{assum:extra}` on `globalSepCone X z opt W_mm μ R` with `R` sufficiently large and
`0 < η ≤ 1 / lipConstW`, all iterates `k ≥ 1` remain in `globalSepCone X z opt W_mm μ R`
(Appendix Theorem `\label{conv:gd:w:global:nabla0:app}`, item L3). -/
theorem thm_global_gd_cone_invariant {n T d : ℕ} (hn : 0 < n) (hT : 1 < T) {ℓ : ℝ → ℝ}
    (hℓ : LossAssumption ℓ) {v : Fin d → ℝ} {Y : Fin n → ℝ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {opt : Fin n → Fin T}
    (hopt : ∀ i : Fin n, IsUniqueOptimalToken (fun t ↦ tokenScore v (Y i) (X i t)) (opt i))
    {ι : ℝ} (hinit : InitialGradSeparating ℓ v Y X z opt ι)
    {W_mm : Matrix (Fin d) (Fin d) ℝ} (hsvm : IsAttSVM X z opt W_mm)
    {M₁ M₀ : ℝ} (hM₀_nonneg : 0 ≤ M₀)
    (hM₁ : ∀ u ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X), |deriv ℓ u| ≤ M₁)
    {μ : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) (min 1 (ι * ‖W_mm‖ / ‖gradient (empRiskW ℓ v Y X z) 0‖))) :
    ∃ R₀ > 0, ∀ R ≥ R₀, ∀ η > 0, η * lipConstW v X z M₁ M₀ ≤ 1 →
      (∀ W ∈ globalSepCone X z opt W_mm μ R,
        minTokenMargin hn hT X z opt W -
          (2 * η * μ / ‖W_mm‖ ^ 2) * ⟪gradient (empRiskW ℓ v Y X z) W, W_mm⟫_ℝ ≤
        minTokenMargin hn hT X z opt (W - η • gradient (empRiskW ℓ v Y X z) W)) →
      ∀ k ≥ 1, gdIterateWFromZero ℓ v Y X z R η k ∈ globalSepCone X z opt W_mm μ R := by
  have hT0 : 0 < T := Nat.zero_lt_of_lt hT
  have hWmm_ne : W_mm ≠ 0 := hsvm.1.ne_zero hn hT
  have hWmm_pos : 0 < ‖W_mm‖ := norm_pos_iff.mpr hWmm_ne
  set Θ : ℝ := 1 / ‖W_mm‖
  have hΘ_pos : 0 < Θ := div_pos one_pos hWmm_pos
  have hμ_pos : 0 < μ := hμ.1
  have hμ_lt_one : μ < 1 := lt_of_lt_of_le hμ.2 (min_le_left _ _)
  have hμ_le_ratio : μ ≤ ι * ‖W_mm‖ / ‖gradient (empRiskW ℓ v Y X z) 0‖ :=
    le_of_lt (lt_of_lt_of_le hμ.2 (min_le_right _ _))
  set A_bar : ℝ := Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hn⟩, ⟨0, hT0⟩, ⟨0, hT0⟩)⟩)
    (fun p : Fin n × Fin T × Fin T ↦
      ‖WithLp.toLp 2 (X p.1 p.2.1 - X p.1 p.2.2)‖ * ‖WithLp.toLp 2 (z p.1)‖)
  have hA_bar_pos : 0 < A_bar := by
    let i₀ : Fin n := ⟨0, hn⟩
    obtain ⟨t₀, ht₀⟩ := exists_ne_fin hT (opt i₀)
    have h1 : (1 : ℝ) ≤ A_bar * ‖W_mm‖ := by
      have hs := hsvm.1 i₀ t₀ ht₀
      have hab := abs_dotProduct_mulVec_le (X i₀ (opt i₀) - X i₀ t₀) (z i₀) W_mm
      have hle : ‖WithLp.toLp 2 (X i₀ (opt i₀) - X i₀ t₀)‖ * ‖WithLp.toLp 2 (z i₀)‖ ≤ A_bar :=
        Finset.le_sup' (f := fun p : Fin n × Fin T × Fin T ↦
          ‖WithLp.toLp 2 (X p.1 p.2.1 - X p.1 p.2.2)‖ * ‖WithLp.toLp 2 (z p.1)‖)
          (Finset.mem_univ (i₀, opt i₀, t₀))
      exact hs.trans ((le_abs_self _).trans (hab.trans
        (mul_le_mul_of_nonneg_right hle hWmm_pos.le)))
    exact pos_of_mul_pos_left (lt_of_lt_of_le one_pos h1) hWmm_pos.le
  set L_W : ℝ := lipConstW v X z M₁ M₀
  have hL_pos : 0 < L_W :=
    lipConstW_pos_of_initialGradSeparating hn hT hℓ hinit hM₀_nonneg hM₁
  obtain ⟨C, c, hC_pos, hc_pos, hcond_all⟩ := lem_glocal_cond hn hT hℓ hopt hsvm
  obtain ⟨R_μ, hR_μ_pos, hcond⟩ := hcond_all μ hμ_pos
  let ε₀ : ℝ := μ / 2
  have h1mε₀ : 0 < 1 - ε₀ := by dsimp only [ε₀]; linarith
  have h1m2ε₀ : 0 < 1 - 2 * ε₀ := by dsimp only [ε₀]; linarith
  let π₀ : ℝ := ε₀ / (1 - ε₀)
  obtain ⟨R_π₀, hR_π₀_ge, hcorr₀⟩ :=
    lem_glocal_corr hn hT hℓ hopt hsvm μ hμ_pos R_μ hR_μ_pos π₀ (div_pos (half_pos hμ_pos) h1mε₀)
  obtain ⟨R_eta, hR_eta⟩ := exists_exp_mul_le (a := μ * Θ)
    (b := L_W * ((1 - 2 * ε₀) / (1 - ε₀)) * ((c * μ / C) * (Θ / A_bar)))
    (B := A_bar * C * (T : ℝ)) (mul_pos hμ_pos hΘ_pos) (by positivity)
  let R₀ : ℝ := max (max R_π₀ R_eta) (1 / 2)
  have hR₀_half : 1 / 2 ≤ R₀ := le_max_right _ _
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le (by norm_num) hR₀_half
  refine ⟨R₀, hR₀_pos, fun R hR η hη_pos hηL hextra k hk ↦ ?_⟩
  have hR_pos : 0 < R := hR₀_pos.trans_le hR
  have hR_half : 1 / 2 ≤ R := hR₀_half.trans hR
  have hR_ge_Rπ₀ : R_π₀ ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have hR_ge_Rμ : R_μ ≤ R := hR_π₀_ge.trans hR_ge_Rπ₀
  have hR_ge_Reta : R_eta ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm]
  clear hk
  induction m with
  | zero =>
    exact (gdIterateWFromZero_one_mem_globalSepCone hn hT hinit hWmm_pos hR_pos hμ_le_ratio).2
  | succ m ih =>
    rw [show m + 1 + 1 = m + 2 by omega, gdIterateWFromZero_succ_succ]
    set W := gdIterateWFromZero ℓ v Y X z R η (m + 1)
    set g := gradient (empRiskW ℓ v Y X z) W
    have hW_ge : R ≤ ‖W‖ := ih.2
    have hW_pos : 0 < ‖W‖ := hR_pos.trans_le hW_ge
    obtain ⟨hg_ne, hg_norm_le, hV_cond⟩ := hcond W ⟨ih.1, hR_ge_Rμ.trans hW_ge⟩
    have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
    have hW_bar_norm : ‖‖W_mm‖ • (‖W‖⁻¹ • W)‖ = ‖W_mm‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hWmm_pos.le,
        Real.norm_of_nonneg (inv_nonneg.mpr hW_pos.le), inv_mul_cancel₀ hW_pos.ne', mul_one]
    have hW_bar_mem : ‖W_mm‖ • (‖W‖⁻¹ • W) ∈ globalSepSphere X z opt W_mm μ := by
      refine ⟨norm_pos_iff.mp (hW_bar_norm.symm ▸ hWmm_pos), fun i t ht ↦ ?_⟩
      rw [hW_bar_norm, smul_smul, smul_smul,
        show ‖W_mm‖⁻¹ * ‖W_mm‖ * ‖W‖⁻¹ = ‖W‖⁻¹ by field_simp [hWmm_pos.ne']]
      exact ih.1.2 i t ht
    have hneg_W : ⟪g, W⟫_ℝ < 0 := by
      have hV := hV_cond (‖W_mm‖ • (‖W‖⁻¹ • W)) hW_bar_mem hW_bar_norm
      have hp : 0 < -⟪g, ‖W_mm‖ • (‖W‖⁻¹ • W)⟫_ℝ := lt_of_lt_of_le hV.2.2.1 hV.1
      rw [frob_inner_smul_right, frob_inner_smul_right] at hp
      nlinarith [show 0 < ‖W_mm‖ * ‖W‖⁻¹ by positivity]
    have hW_mm_mem : W_mm ∈ globalSepSphere X z opt W_mm μ := by
      refine ⟨hWmm_ne, fun i t ht ↦ ?_⟩
      rw [← dotProduct_mulVec_eq_frobenius_inner, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      calc μ / ‖W_mm‖ ≤ 1 / ‖W_mm‖ := div_le_div_of_nonneg_right hμ_lt_one.le hWmm_pos.le
        _ = ‖W_mm‖⁻¹ * 1 := by ring
        _ ≤ ‖W_mm‖⁻¹ * ((X i (opt i) - X i t) ⬝ᵥ (W_mm *ᵥ z i)) :=
            mul_le_mul_of_nonneg_left (hsvm.1 i t ht) (inv_nonneg.mpr hWmm_pos.le)
    have hcorr_g : (1 - ε₀) * (-⟪g, ‖W‖⁻¹ • W⟫_ℝ) ≤ -⟪g, ‖W_mm‖⁻¹ • W_mm⟫_ℝ := by
      have hc0 := hcorr₀ W ⟨ih.1, hR_ge_Rπ₀.trans hW_ge⟩
      have hfac : (1 - ε₀) * (1 + π₀) = 1 := by simp only [π₀]; field_simp [h1mε₀.ne']; ring
      have hm := mul_le_mul_of_nonneg_left hc0 h1mε₀.le
      rw [← mul_assoc, hfac, one_mul] at hm; linarith
    set ρ : ℝ := -(1 - ε₀)⁻¹ * ⟪g, ‖W_mm‖⁻¹ • W_mm⟫_ℝ
    have hρ_eq : (1 - ε₀) * ρ = -⟪g, ‖W_mm‖⁻¹ • W_mm⟫_ℝ := by
      simp only [ρ]; field_simp [h1mε₀.ne']
    have hρ_ge : -⟪g, ‖W‖⁻¹ • W⟫_ℝ ≤ ρ := le_of_mul_le_mul_left (by linarith) h1mε₀
    have h1sub (i : Fin n) :
        1 - attnProbs (X i) W (z i) (opt i) ≤ (T : ℝ) * Real.exp (-R * (μ * Θ)) := by
      have herase : 1 - attnProbs (X i) W (z i) (opt i) =
          ∑ t ∈ Finset.univ.erase (opt i), attnProbs (X i) W (z i) t := by
        have h :=
          Finset.add_sum_erase Finset.univ (attnProbs (X i) W (z i)) (Finset.mem_univ (opt i))
        rw [sum_attnProbs (X i) W (z i) hT0] at h; linarith
      rw [herase]
      calc ∑ t ∈ Finset.univ.erase (opt i), attnProbs (X i) W (z i) t
          ≤ ∑ _t ∈ Finset.univ.erase (opt i), Real.exp (-R * (μ * Θ)) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            have hne := (Finset.mem_erase.mp ht).1
            rw [attnProbs_apply]
            have hden : Real.exp (X i (opt i) ⬝ᵥ (W *ᵥ z i)) ≤
                ∑ j : Fin T, Real.exp (X i j ⬝ᵥ (W *ᵥ z i)) :=
              Finset.single_le_sum
                (f := fun j : Fin T ↦ Real.exp (X i j ⬝ᵥ (W *ᵥ z i)))
                (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ (opt i))
            have hdiv : Real.exp (X i t ⬝ᵥ (W *ᵥ z i)) /
                  ∑ j : Fin T, Real.exp (X i j ⬝ᵥ (W *ᵥ z i)) ≤
                Real.exp (-(X i (opt i) ⬝ᵥ (W *ᵥ z i) - X i t ⬝ᵥ (W *ᵥ z i))) := by
              calc _ ≤ Real.exp (X i t ⬝ᵥ (W *ᵥ z i)) / Real.exp (X i (opt i) ⬝ᵥ (W *ᵥ z i)) :=
                    div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hden
                _ = _ := by rw [← Real.exp_sub]; ring_nf
            have hgap : R * (μ * Θ) ≤ X i (opt i) ⬝ᵥ (W *ᵥ z i) - X i t ⬝ᵥ (W *ᵥ z i) := by
              have hsep_i := ih.1.2 i t hne
              rw [← dotProduct_mulVec_eq_frobenius_inner, Matrix.smul_mulVec, dotProduct_smul,
                smul_eq_mul, sub_dotProduct] at hsep_i
              have hmul := (le_inv_mul_iff₀ hW_pos).mp hsep_i
              have hprod : R * (μ * Θ) ≤ ‖W‖ * (μ / ‖W_mm‖) :=
                (show R * (μ * Θ) = R * (μ / ‖W_mm‖) by simp only [Θ]; ring).trans_le
                  (mul_le_mul_of_nonneg_right hW_ge (div_nonneg hμ_pos.le hWmm_pos.le))
              linarith
            exact hdiv.trans (Real.exp_le_exp.mpr (by linarith))
        _ ≤ (T : ℝ) * Real.exp (-R * (μ * Θ)) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin T))
              (Real.exp_pos _).le
    have hg_exp : ‖g‖ ≤ A_bar * C * (T : ℝ) * Real.exp (-R * (μ * Θ)) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have havg : (1 / (n : ℝ)) * ∑ i : Fin n, (1 - attnProbs (X i) W (z i) (opt i)) ≤
          (T : ℝ) * Real.exp (-R * (μ * Θ)) := by
        have hs : ∑ i : Fin n, (1 - attnProbs (X i) W (z i) (opt i)) ≤
            (n : ℝ) * ((T : ℝ) * Real.exp (-R * (μ * Θ))) :=
          (Finset.sum_le_sum fun i _ ↦ h1sub i).trans_eq (by simp)
        exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by field_simp [hn_pos.ne'])
      exact (hg_norm_le.trans (mul_le_mul_of_nonneg_left havg (by positivity))).trans_eq (by ring)
    have hcorr_lo : (c * μ / C) * (Θ / A_bar) * ‖g‖ ≤ -⟪g, ‖W_mm‖⁻¹ • W_mm⟫_ℝ := by
      have h3 := (hV_cond W_mm hW_mm_mem rfl).2.2.2
      rw [real_inner_comm, frob_inner_smul_left] at h3
      have hm := mul_le_mul_of_nonneg_right h3 hg_pos.le
      have hc : -(‖g‖⁻¹ * ⟪g, ‖W_mm‖⁻¹ • W_mm⟫_ℝ) * ‖g‖ = -⟪g, ‖W_mm‖⁻¹ • W_mm⟫_ℝ := by
        field_simp [hg_pos.ne']
      linarith
    have hstep_ctrl : η * ‖g‖ ^ 2 ≤ (1 - 2 * ε₀) * ρ := by
      have hReta_eval := hR_eta R hR_ge_Reta
      have h1 : η * ‖g‖ ≤ ((1 - 2 * ε₀) / (1 - ε₀)) * ((c * μ / C) * (Θ / A_bar)) := by
        have ha : η ≤ 1 / L_W := (le_div_iff₀ hL_pos).mpr hηL
        exact ((mul_le_mul ha hg_exp hg_pos.le (by positivity)).trans
          (mul_le_mul_of_nonneg_left hReta_eval (by positivity))).trans_eq
          (by field_simp [hL_pos.ne', h1mε₀.ne'])
      calc η * ‖g‖ ^ 2 = (η * ‖g‖) * ‖g‖ := by ring
        _ ≤ ((1 - 2 * ε₀) / (1 - ε₀)) * ((c * μ / C) * (Θ / A_bar) * ‖g‖) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 hg_pos.le
        _ ≤ (1 - 2 * ε₀) * ρ :=
            (mul_le_mul_of_nonneg_left hcorr_lo (by positivity)).trans_eq
              (by simp only [ρ]; ring)
    exact globalSepCone_gd_step hn hT hWmm_pos hμ_pos h1mε₀ hη_pos hR_half ih
      hneg_W hρ_eq hρ_ge hstep_ctrl (hextra W ih)

end GlobalGDFromZero

end Papers.arxiv_2308_16898
