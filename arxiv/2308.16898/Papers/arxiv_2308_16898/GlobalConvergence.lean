module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davoud Ataee Tarzanagh, Yingcong Li,
   Christos Thrampoulidis, Samet Oymak, "Transformers as Support Vector Machines",
   arXiv:2308.16898 (v1), https://arxiv.org/abs/2308.16898. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_16898.Defs
public import Papers.arxiv_2308_16898.GradientSmoothness

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Global Convergence of Gradient Descent for Single-Layer Attention

Formalization under standard Lean axioms of the global gradient descent landscape and directional
convergence results for single-layer attention empirical risk minimization from Davoud Ataee
Tarzanagh, Yingcong Li, Christos Thrampoulidis, and Samet Oymak, *"Transformers as Support Vector
Machines"* (`arXiv:2308.16898v1`).

## Main declarations

- **Global descent direction**: `inner_gradient_empRiskW_svm_neg`.
- **Absence of stationary points and norm divergence**: `gradient_empRiskW_ne_zero`,
  `tendsto_norm_gdIterateW_atTop_of_closed_no_stationary`, `tendsto_norm_gdIterateW_atTop`,
  `thm_diverg_norm_w`.
- **Global separating cone gradient bounds and correlation**: `lem_glocal_cond`, `lem_glocal_corr`.

## Source correspondence

- `sections/sa-gd-converge.tex`: Theorem 3 (`\label{diverg:norm:w}`:
  `gradient_empRiskW_ne_zero`, `tendsto_norm_gdIterateW_atTop`, `thm_diverg_norm_w`).
- `supp/proof_convergence.tex`:
  - Lemma 10: `inner_gradient_empRiskW_svm_neg`.
  - Proof of Theorem 3:
    `tendsto_norm_gdIterateW_atTop_of_closed_no_stationary`, `tendsto_norm_gdIterateW_atTop`,
    `thm_diverg_norm_w`.
  - Lemma 11: `lem_glocal_cond`.
  - Lemma 12: `lem_glocal_corr`.

## Formalization Notes

1. **Missing `μ` factor in cosine lower bound (`supp/proof_convergence.tex`,
   `\eqref{zero2:g:bound}` vs. line 874)**: Equation `\eqref{zero2:g:bound}` in Lemma 11 omits the
   factor `μ` from the right-hand side `(c / C) * (Θ / A_bar)` even though `C` and `c` are stated to
   be dataset-dependent constants independent of `μ` and the proof of Theorem 4 (line 874) invokes
   the bound with `(c * μ / C) * (Θ / A_bar)`. `lem_glocal_cond` formalizes the bound with the
   factor `μ` restored.
-/

@[expose] public section

namespace Papers.arxiv_2308_16898

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### Private Algebraic, Analytic, and Geometric Helpers -/

section Helpers

private lemma exists_ne_fin {T : ℕ} (hT : 1 < T) (t₀ : Fin T) : ∃ t : Fin T, t ≠ t₀ := by
  by_cases h0 : (⟨0, Nat.zero_lt_of_lt hT⟩ : Fin T) = t₀
  · refine ⟨⟨1, hT⟩, fun h1 ↦ ?_⟩
    have : (0 : ℕ) = 1 := congrArg Fin.val (h0.trans h1.symm)
    omega
  · exact ⟨⟨0, Nat.zero_lt_of_lt hT⟩, h0⟩

private lemma erase_univ_nonempty {T : ℕ} (hT : 1 < T) (t₀ : Fin T) :
    (Finset.univ.erase t₀).Nonempty := by
  obtain ⟨t, ht⟩ := exists_ne_fin hT t₀
  exact ⟨t, Finset.mem_erase.mpr ⟨ht, Finset.mem_univ t⟩⟩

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

private lemma dotProduct_diagonal_mulVec {T : ℕ} (s u w : Fin T → ℝ) :
    u ⬝ᵥ (Matrix.diagonal s *ᵥ w) = ∑ t : Fin T, u t * s t * w t := by
  simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_softmaxJacobian_comm {T : ℕ} (h a γ : Fin T → ℝ) :
    a ⬝ᵥ (softmaxJacobian h *ᵥ γ) = γ ⬝ᵥ (softmaxJacobian h *ᵥ a) := by
  rw [dotProduct_softmaxJacobian_mulVec, dotProduct_softmaxJacobian_mulVec,
    dotProduct_diagonal_mulVec, dotProduct_diagonal_mulVec,
    dotProduct_comm a, dotProduct_comm (softmaxVec h) γ, mul_comm]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_softmaxJacobian_shift {T : ℕ} (hT : 0 < T) (h a γ : Fin T → ℝ)
    (c₁ c₂ : ℝ) :
    a ⬝ᵥ (softmaxJacobian h *ᵥ γ) =
      (fun t ↦ a t - c₁) ⬝ᵥ (softmaxJacobian h *ᵥ (fun t ↦ γ t - c₂)) := by
  let s := softmaxVec h
  have hs : ∑ t : Fin T, s t = 1 := sum_softmaxVec h hT
  rw [dotProduct_softmaxJacobian_mulVec, dotProduct_softmaxJacobian_mulVec,
    dotProduct_diagonal_mulVec, dotProduct_diagonal_mulVec]
  have h1 : (∑ t : Fin T, (a t - c₁) * s t * (γ t - c₂)) =
      (∑ t : Fin T, a t * s t * γ t) - c₁ * (s ⬝ᵥ γ) - c₂ * (a ⬝ᵥ s) + c₁ * c₂ := by
    have hexp : ∀ t : Fin T, (a t - c₁) * s t * (γ t - c₂) =
        a t * s t * γ t - c₁ * (s t * γ t) - c₂ * (a t * s t) + c₁ * c₂ * s t := fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs, mul_one]
    rfl
  have h2 : (fun t ↦ a t - c₁) ⬝ᵥ s = a ⬝ᵥ s - c₁ := by
    change ∑ t : Fin T, (a t - c₁) * s t = (∑ t : Fin T, a t * s t) - c₁
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hs, mul_one]
  have h3 : s ⬝ᵥ (fun t ↦ γ t - c₂) = s ⬝ᵥ γ - c₂ := by
    change ∑ t : Fin T, s t * (γ t - c₂) = (∑ t : Fin T, s t * γ t) - c₂
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
  change _ - _ = (∑ t : Fin T, (a t - c₁) * s t * (γ t - c₂)) -
    ((fun t ↦ a t - c₁) ⬝ᵥ s) * (s ⬝ᵥ fun t ↦ γ t - c₂)
  rw [h1, h2, h3]; ring

private lemma dotProduct_softmaxJacobian_const_off_pos {T : ℕ} (hT : 1 < T) (h a γ : Fin T → ℝ)
    (t₀ : Fin T) (c : ℝ) (hγ_const : ∀ t : Fin T, t ≠ t₀ → γ t = c) (hγ_gt : c < γ t₀)
    (ha_gt : ∀ t : Fin T, t ≠ t₀ → a t < a t₀) :
    0 < a ⬝ᵥ (softmaxJacobian h *ᵥ γ) := by
  have hT0 : 0 < T := Nat.zero_lt_of_lt hT
  rw [dotProduct_softmaxJacobian_shift hT0 h a γ (a t₀) c, dotProduct_softmaxJacobian_mulVec,
    dotProduct_diagonal_mulVec]
  let s := softmaxVec h
  have hdiag : ∑ t : Fin T, (a t - a t₀) * s t * (γ t - c) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by by_cases ht : t = t₀ <;> simp [ht, hγ_const]
  have hsum_a : (fun t ↦ a t - a t₀) ⬝ᵥ s = -∑ t ∈ Finset.univ.erase t₀, s t * (a t₀ - a t) := by
    change ∑ t : Fin T, (a t - a t₀) * s t = _
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t₀), sub_self, zero_mul, zero_add,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum_γ : s ⬝ᵥ (fun t ↦ γ t - c) = s t₀ * (γ t₀ - c) := by
    change ∑ t : Fin T, s t * (γ t - c) = _
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t₀),
      Finset.sum_eq_zero fun t ht ↦ by simp [hγ_const t (Finset.mem_erase.mp ht).1], add_zero]
  change 0 < (∑ t : Fin T, (a t - a t₀) * s t * (γ t - c)) -
    ((fun t ↦ a t - a t₀) ⬝ᵥ s) * (s ⬝ᵥ fun t ↦ γ t - c)
  rw [hdiag, hsum_a, hsum_γ]
  have hpos_sum : 0 < ∑ t ∈ Finset.univ.erase t₀, s t * (a t₀ - a t) :=
    Finset.sum_pos (fun t ht ↦ mul_pos (softmaxVec_pos h hT0 t)
      (sub_pos.mpr (ha_gt t (Finset.mem_erase.mp ht).1))) (erase_univ_nonempty hT t₀)
  have := mul_pos hpos_sum (mul_pos (softmaxVec_pos h hT0 t₀) (sub_pos.mpr hγ_gt))
  linarith

private lemma tokenScore_eq_smul_mulVec {T d : ℕ} (v : Fin d → ℝ) (y : ℝ)
    (X : Matrix (Fin T) (Fin d) ℝ) (t : Fin T) :
    (y • (X *ᵥ v)) t = tokenScore v y (X t) := by
  simp [Pi.smul_apply, Matrix.mulVec, dotProduct_comm, tokenScore_apply]

private lemma logit_diff_eq {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) (t₀ t : Fin T) :
    (X *ᵥ (W *ᵥ z)) t₀ - (X *ᵥ (W *ᵥ z)) t = (X t₀ - X t) ⬝ᵥ (W *ᵥ z) := by
  simp [Matrix.mulVec, sub_dotProduct]

private lemma exists_neg_deriv_bounds {n T d : ℕ} {ℓ : ℝ → ℝ} (hℓ : LossAssumption ℓ)
    (v : Fin d → ℝ) (Y : Fin n → ℝ) (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (z : Fin n → (Fin d → ℝ)) :
    ∃ c_min c_max : ℝ, 0 < c_min ∧ c_min ≤ c_max ∧
      ∀ (i : Fin n) (W : Matrix (Fin d) (Fin d) ℝ),
        c_min ≤ -deriv ℓ (tokenScore v (Y i) (attnOutput (X i) W (z i))) ∧
        -deriv ℓ (tokenScore v (Y i) (attnOutput (X i) W (z i))) ≤ c_max := by
  let R := tokenScoreBound v Y X
  let I : Set ℝ := Set.Icc (-R) R
  have hI_ne : I.Nonempty := ⟨0, by linarith [tokenScoreBound_nonneg v Y X],
    tokenScoreBound_nonneg v Y X⟩
  obtain ⟨_, M₀, _, hM₀_nn, _, hM₀⟩ := hℓ.2.2.2 (-R) R
  have hcont : ContinuousOn (fun u ↦ -deriv ℓ u) I :=
    (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal M₀) fun w hw u hu ↦ by
      simpa only [Real.dist_eq, neg_sub_neg, abs_sub_comm, Real.coe_toNNReal _ hM₀_nn] using
        hM₀ w hw u hu).continuousOn
  obtain ⟨u_min, hu_min, hmin⟩ := isCompact_Icc.exists_isMinOn hI_ne hcont
  obtain ⟨u_max, hu_max, hmax⟩ := isCompact_Icc.exists_isMaxOn hI_ne hcont
  refine ⟨-deriv ℓ u_min, -deriv ℓ u_max, neg_pos.mpr (hℓ.2.2.1 u_min), hmin hu_max, fun i W ↦ ?_⟩
  have hmem : tokenScore v (Y i) (attnOutput (X i) W (z i)) ∈ I :=
    abs_le.mp (abs_tokenScore_attnOutput_le_tokenScoreBound v Y X z i W)
  exact ⟨hmin hmem, hmax hmem⟩

private lemma isClosed_globalSepConeMain {n T d : ℕ} (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (z : Fin n → (Fin d → ℝ)) (opt : Fin n → Fin T) (μ : ℝ) {R : ℝ} (hR : 0 < R) :
    IsClosed (globalSepConeMain X z opt μ R) := by
  have heq : globalSepConeMain X z opt μ R = {W | R ≤ ‖W‖} ∩
      ⋂ (i : Fin n) (t : Fin T) (_ : t ≠ opt i),
        {W | μ * ‖W‖ ≤ (X i (opt i) - X i t) ⬝ᵥ (W *ᵥ z i)} := by
    ext W
    simp only [mem_globalSepConeMain_iff_of_pos X z opt W μ R hR, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_iInter]
  rw [heq]
  refine (isClosed_le continuous_const continuous_norm).inter
    (isClosed_iInter fun i ↦ isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_const.mul continuous_norm)
        ((continuous_const.inner continuous_id).congr fun W ↦
          (dotProduct_mulVec_eq_frobenius_inner _ W _).symm))

private lemma isClosed_globalSepCone {n T d : ℕ} (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (z : Fin n → (Fin d → ℝ)) (opt : Fin n → Fin T) (W_mm : Matrix (Fin d) (Fin d) ℝ)
    (μ : ℝ) {R : ℝ} (hR : 0 < R) :
    IsClosed (globalSepCone X z opt W_mm μ R) := by
  rw [globalSepCone_eq_globalSepConeMain]
  exact isClosed_globalSepConeMain X z opt (μ / ‖W_mm‖) hR

end Helpers

/-! ### 1. Global Descent Direction (Lemma 10) -/

section GlobalDescent

/-- Under `LossAssumption ℓ`, `TokenScoreAssumption`, and `IsAttSVM X z opt W_mm`, the Frobenius
inner product of `gradient (empRiskW ℓ v Y X z) W` with `W_mm` is strictly negative at every `W`.
-/
theorem inner_gradient_empRiskW_svm_neg {n T d : ℕ} (hn : 0 < n) (hT : 1 < T) {ℓ : ℝ → ℝ}
    (hℓ : LossAssumption ℓ) {v : Fin d → ℝ} {Y : Fin n → ℝ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)} {opt : Fin n → Fin T}
    (htok : TokenScoreAssumption v Y X z opt) {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hsvm : IsAttSVM X z opt W_mm) (W : Matrix (Fin d) (Fin d) ℝ) :
    ⟪gradient (empRiskW ℓ v Y X z) W, W_mm⟫_ℝ < 0 := by
  rw [inner_gradient_empRiskW hℓ.1 W W_mm]
  have hquad_pos (i : Fin n) :
      0 < (X i *ᵥ (W_mm *ᵥ z i)) ⬝ᵥ
        (softmaxJacobian (attnLogits (X i) W (z i)) *ᵥ (Y i • (X i *ᵥ v))) := by
    rcases htok.2 with hall | heq
    · have hsupp := (allSupportTokens_iff_of_isAttSVM hsvm).mp hall
      rw [dotProduct_softmaxJacobian_comm]
      refine dotProduct_softmaxJacobian_const_off_pos hT _ _ _ (opt i)
        ((X i *ᵥ (W_mm *ᵥ z i)) (opt i) - 1) (fun t ht ↦ ?_) (by linarith) (fun t ht ↦ ?_)
      · have h1 := hsupp i t ht
        have hdiff := logit_diff_eq (X i) W_mm (z i) (opt i) t
        linarith
      · rw [tokenScore_eq_smul_mulVec, tokenScore_eq_smul_mulVec]
        exact htok.1 i t ht
    · obtain ⟨t₁, ht₁⟩ := exists_ne_fin hT (opt i)
      refine dotProduct_softmaxJacobian_const_off_pos hT _ _ _ (opt i)
        ((Y i • (X i *ᵥ v)) t₁) (fun t ht ↦ ?_) ?_ (fun t ht ↦ ?_)
      · rw [tokenScore_eq_smul_mulVec, tokenScore_eq_smul_mulVec]
        exact (heq i t t₁ ht ht₁).1
      · rw [tokenScore_eq_smul_mulVec, tokenScore_eq_smul_mulVec]
        exact (heq i t₁ t₁ ht₁ ht₁).2
      · have hsep := hsvm.1 i t ht
        have hdiff := logit_diff_eq (X i) W_mm (z i) (opt i) t
        linarith
  have hsum_neg :
      ∑ i : Fin n, deriv ℓ (tokenScore v (Y i) (attnOutput (X i) W (z i))) *
        ((X i *ᵥ (W_mm *ᵥ z i)) ⬝ᵥ
          (softmaxJacobian (attnLogits (X i) W (z i)) *ᵥ (Y i • (X i *ᵥ v)))) < 0 := by
    have hpos : 0 < ∑ i : Fin n,
        (-(deriv ℓ (tokenScore v (Y i) (attnOutput (X i) W (z i))) *
          ((X i *ᵥ (W_mm *ᵥ z i)) ⬝ᵥ
            (softmaxJacobian (attnLogits (X i) W (z i)) *ᵥ (Y i • (X i *ᵥ v)))))) :=
      Finset.sum_pos (fun i _ ↦ by
        have hd : deriv ℓ (tokenScore v (Y i) (attnOutput (X i) W (z i))) < 0 := hℓ.2.2.1 _
        have hq := hquad_pos i
        nlinarith) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    rw [Finset.sum_neg_distrib] at hpos
    linarith
  exact mul_neg_of_pos_of_neg (by positivity) hsum_neg

end GlobalDescent

/-! ### 2. Absence of Stationary Points and Norm Divergence (Theorem 3) -/

section NormDivergence

/-- Under `LossAssumption ℓ`, `TokenScoreAssumption`, and `IsAttSVM X z opt W_mm`, the empirical
risk `empRiskW ℓ v Y X z` has no finite stationary points. -/
theorem gradient_empRiskW_ne_zero {n T d : ℕ} (hn : 0 < n) (hT : 1 < T) {ℓ : ℝ → ℝ}
    (hℓ : LossAssumption ℓ) {v : Fin d → ℝ} {Y : Fin n → ℝ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)} {opt : Fin n → Fin T}
    (htok : TokenScoreAssumption v Y X z opt) {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hsvm : IsAttSVM X z opt W_mm) (W : Matrix (Fin d) (Fin d) ℝ) :
    gradient (empRiskW ℓ v Y X z) W ≠ 0 := by
  intro hzero
  have hneg := inner_gradient_empRiskW_svm_neg hn hT hℓ htok hsvm W
  rw [hzero, inner_zero_left] at hneg
  exact lt_irrefl 0 hneg

/-- If all gradient descent iterates `gdIterateW` remain in a closed set `S` containing no
stationary points of `empRiskW`, then `‖gdIterateW ... k‖ → ∞`. -/
theorem tendsto_norm_gdIterateW_atTop_of_closed_no_stationary {n T d : ℕ} {ℓ : ℝ → ℝ}
    (hℓ : LossAssumptionRaw ℓ) {v : Fin d → ℝ} {Y : Fin n → ℝ} (hY : IsBinaryLabel Y)
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)}
    {M₁ M₀ : ℝ} (hM₁_nonneg : 0 ≤ M₁) (hM₀_nonneg : 0 ≤ M₀)
    (hM₁ : ∀ u ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X), |deriv ℓ u| ≤ M₁)
    (hM₀ : ∀ u ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X),
      ∀ w ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X),
        |deriv ℓ u - deriv ℓ w| ≤ M₀ * |u - w|)
    {η : ℝ} (hη_pos : 0 < η) (hη_step : η * lipConstW v X z M₁ M₀ ≤ 1)
    {W₀ : Matrix (Fin d) (Fin d) ℝ} {S : Set (Matrix (Fin d) (Fin d) ℝ)}
    (hS_closed : IsClosed S) (hno_stat : ∀ W ∈ S, gradient (empRiskW ℓ v Y X z) W ≠ 0)
    (hmem : ∀ k : ℕ, gdIterateW ℓ v Y X z η W₀ k ∈ S) :
    Filter.Tendsto (fun k ↦ ‖gdIterateW ℓ v Y X z η W₀ k‖) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro R
  let K : Set (Matrix (Fin d) (Fin d) ℝ) := Metric.closedBall 0 R ∩ S
  by_cases hK : K.Nonempty
  · have hK_compact : IsCompact K :=
      (isCompact_closedBall (0 : Matrix (Fin d) (Fin d) ℝ) R).inter_right hS_closed
    have hlip : LipschitzWith (Real.toNNReal (lipConstW v X z M₁ M₀))
        (gradient (empRiskW ℓ v Y X z)) :=
      LipschitzWith.of_dist_le_mul fun W₁ W₂ ↦ by
        simpa only [dist_eq_norm,
          Real.coe_toNNReal _ (lipConstW_nonneg v X z hM₁_nonneg hM₀_nonneg)] using
          norm_gradient_empRiskW_sub_le hℓ hY hM₁_nonneg hM₀_nonneg hM₁ hM₀ W₁ W₂
    have hgrad_cont : Continuous (fun W : Matrix (Fin d) (Fin d) ℝ ↦
        ‖gradient (empRiskW ℓ v Y X z) W‖) := continuous_norm.comp hlip.continuous
    obtain ⟨W_min, hW_min, hmin⟩ := hK_compact.exists_isMinOn hK hgrad_cont.continuousOn
    have hmin_pos : 0 < ‖gradient (empRiskW ℓ v Y X z) W_min‖ :=
      norm_pos_iff.mpr (hno_stat W_min hW_min.2)
    have htend : Filter.Tendsto
        (fun k ↦ ‖gradient (empRiskW ℓ v Y X z) (gdIterateW ℓ v Y X z η W₀ k)‖)
        Filter.atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp
        (tendsto_gradient_gdIterateW_zero hℓ hY hM₁_nonneg hM₀_nonneg hM₁ hM₀ hη_pos hη_step W₀)
    have hev : ∀ᶠ k in Filter.atTop,
        ‖gradient (empRiskW ℓ v Y X z) (gdIterateW ℓ v Y X z η W₀ k)‖ <
          ‖gradient (empRiskW ℓ v Y X z) W_min‖ :=
      htend.eventually (gt_mem_nhds hmin_pos)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    refine ⟨N, fun k hk ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hk_mem : gdIterateW ℓ v Y X z η W₀ k ∈ K :=
      ⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hlt.le), hmem k⟩
    exact not_lt_of_ge (hmin hk_mem) (hN k hk)
  · refine ⟨0, fun k _ ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    exact hK ⟨gdIterateW ℓ v Y X z η W₀ k,
      Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hlt.le), hmem k⟩

/-- Under `LossAssumption ℓ`, `IsBinaryLabel Y`, `TokenScoreAssumption`, `IsAttSVM`, and
stepsize `0 < η ≤ 1 / lipConstW`, the Frobenius norm of `gdIterateW` diverges to `∞`. -/
theorem tendsto_norm_gdIterateW_atTop {n T d : ℕ} (hn : 0 < n) (hT : 1 < T) {ℓ : ℝ → ℝ}
    (hℓ : LossAssumption ℓ) {v : Fin d → ℝ} {Y : Fin n → ℝ} (hY : IsBinaryLabel Y)
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)} {opt : Fin n → Fin T}
    (htok : TokenScoreAssumption v Y X z opt) {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hsvm : IsAttSVM X z opt W_mm) {M₁ M₀ : ℝ} (hM₁_nonneg : 0 ≤ M₁) (hM₀_nonneg : 0 ≤ M₀)
    (hM₁ : ∀ u ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X), |deriv ℓ u| ≤ M₁)
    (hM₀ : ∀ u ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X),
      ∀ w ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X),
        |deriv ℓ u - deriv ℓ w| ≤ M₀ * |u - w|)
    {η : ℝ} (hη_pos : 0 < η) (hη_step : η * lipConstW v X z M₁ M₀ ≤ 1)
    (W₀ : Matrix (Fin d) (Fin d) ℝ) :
    Filter.Tendsto (fun k ↦ ‖gdIterateW ℓ v Y X z η W₀ k‖) Filter.atTop Filter.atTop :=
  tendsto_norm_gdIterateW_atTop_of_closed_no_stationary hℓ.raw hY hM₁_nonneg hM₀_nonneg
    hM₁ hM₀ hη_pos hη_step isClosed_univ
    (fun W _ ↦ gradient_empRiskW_ne_zero hn hT hℓ htok hsvm W) (fun _ ↦ Set.mem_univ _)

/-- Combined non-stationarity and Frobenius norm divergence of gradient descent iterates under
`LossAssumption ℓ`, `IsBinaryLabel Y`, `TokenScoreAssumption`, and `IsAttSVM`. -/
theorem thm_diverg_norm_w {n T d : ℕ} (hn : 0 < n) (hT : 1 < T) {ℓ : ℝ → ℝ}
    (hℓ : LossAssumption ℓ) {v : Fin d → ℝ} {Y : Fin n → ℝ} (hY : IsBinaryLabel Y)
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)} {opt : Fin n → Fin T}
    (htok : TokenScoreAssumption v Y X z opt) {W_mm : Matrix (Fin d) (Fin d) ℝ}
    (hsvm : IsAttSVM X z opt W_mm) {M₁ M₀ : ℝ} (hM₁_nonneg : 0 ≤ M₁) (hM₀_nonneg : 0 ≤ M₀)
    (hM₁ : ∀ u ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X), |deriv ℓ u| ≤ M₁)
    (hM₀ : ∀ u ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X),
      ∀ w ∈ Set.Icc (-tokenScoreBound v Y X) (tokenScoreBound v Y X),
        |deriv ℓ u - deriv ℓ w| ≤ M₀ * |u - w|)
    {η : ℝ} (hη_pos : 0 < η) (hη_step : η * lipConstW v X z M₁ M₀ ≤ 1)
    (W₀ : Matrix (Fin d) (Fin d) ℝ) :
    (∀ W : Matrix (Fin d) (Fin d) ℝ, gradient (empRiskW ℓ v Y X z) W ≠ 0) ∧
    Filter.Tendsto (fun k ↦ ‖gdIterateW ℓ v Y X z η W₀ k‖) Filter.atTop Filter.atTop :=
  ⟨gradient_empRiskW_ne_zero hn hT hℓ htok hsvm,
   tendsto_norm_gdIterateW_atTop hn hT hℓ hY htok hsvm hM₁_nonneg hM₀_nonneg hM₁ hM₀
     hη_pos hη_step W₀⟩

end NormDivergence

/-! ### 3. Global Separating Cone Gradient Condition (Lemma 11) -/

section GlobalConeGradient

private lemma exp_neg_le_of_ge_log {a b c R : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hR : (1 / a) * Real.log (b / c) ≤ R) :
    b * Real.exp (-R * a) ≤ c := by
  have h1 : Real.log (b / c) ≤ R * a := by
    have hmul := mul_le_mul_of_nonneg_left hR ha.le
    rw [← mul_assoc, mul_one_div_cancel ha.ne', one_mul, mul_comm] at hmul
    exact hmul
  have h2 : b / c ≤ Real.exp (R * a) := by
    rw [← Real.exp_log (div_pos hb hc)]
    exact Real.exp_le_exp.mpr h1
  have h3 : b * Real.exp (-R * a) = b / Real.exp (R * a) := by
    rw [neg_mul, Real.exp_neg, div_eq_mul_inv]
  rw [h3, div_le_iff₀ (Real.exp_pos _)]
  exact ((div_le_iff₀ hc).mp h2).trans_eq (mul_comm _ _)

private lemma one_sub_softmaxVec_eq_sum_erase {T : ℕ} (hT : 0 < T) (h : Fin T → ℝ) (t₀ : Fin T) :
    1 - softmaxVec h t₀ = ∑ t ∈ Finset.univ.erase t₀, softmaxVec h t := by
  have hsplit := Finset.add_sum_erase Finset.univ (softmaxVec h) (Finset.mem_univ t₀)
  linarith [sum_softmaxVec h hT]

private lemma one_sub_attnProbs_eq_sum_erase {T d : ℕ} (hT : 0 < T) (X : Matrix (Fin T) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) (t₀ : Fin T) :
    1 - attnProbs X W z t₀ = ∑ t ∈ Finset.univ.erase t₀, attnProbs X W z t :=
  one_sub_softmaxVec_eq_sum_erase hT (attnLogits X W z) t₀

private lemma abs_dotProduct_softmaxJacobian_le {T : ℕ} (hT : 0 < T) (h a γ : Fin T → ℝ)
    (t₀ : Fin T) {A_diff Γ : ℝ} (hA : ∀ t : Fin T, |a t₀ - a t| ≤ A_diff)
    (hΓ : ∀ t : Fin T, |γ t₀ - γ t| ≤ Γ) :
    |a ⬝ᵥ (softmaxJacobian h *ᵥ γ)| ≤ 2 * A_diff * Γ * (1 - softmaxVec h t₀) := by
  let s := softmaxVec h
  have hs_nn : ∀ t, 0 ≤ s t := softmaxVec_nonneg h
  have herase : ∑ t ∈ Finset.univ.erase t₀, s t = 1 - s t₀ :=
    (one_sub_softmaxVec_eq_sum_erase hT h t₀).symm
  have h1s_nn : 0 ≤ 1 - s t₀ := sub_nonneg.mpr (softmaxVec_le_one h t₀)
  have h1s_le : 1 - s t₀ ≤ 1 := by linarith [hs_nn t₀]
  have hA_nn : 0 ≤ A_diff := (abs_nonneg _).trans (hA t₀)
  have hΓ_nn : 0 ≤ Γ := (abs_nonneg _).trans (hΓ t₀)
  rw [dotProduct_softmaxJacobian_shift hT h a γ (a t₀) (γ t₀), dotProduct_softmaxJacobian_mulVec,
    dotProduct_diagonal_mulVec]
  let a' : Fin T → ℝ := fun t ↦ a t - a t₀
  let γ' : Fin T → ℝ := fun t ↦ γ t - γ t₀
  have ha' (t : Fin T) : |a' t| ≤ A_diff := by simpa only [a', abs_sub_comm] using hA t
  have hγ' (t : Fin T) : |γ' t| ≤ Γ := by simpa only [γ', abs_sub_comm] using hΓ t
  have hdiag : |∑ t : Fin T, a' t * s t * γ' t| ≤ A_diff * Γ * (1 - s t₀) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t₀),
      show a' t₀ * s t₀ * γ' t₀ = 0 by simp [a'], zero_add]
    calc |∑ t ∈ Finset.univ.erase t₀, a' t * s t * γ' t|
        ≤ ∑ t ∈ Finset.univ.erase t₀, |a' t * s t * γ' t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.univ.erase t₀, A_diff * s t * Γ := Finset.sum_le_sum fun t _ ↦ by
          rw [abs_mul, abs_mul, abs_of_nonneg (hs_nn t)]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (ha' t) (hs_nn t)) (hγ' t)
            (abs_nonneg _) (mul_nonneg hA_nn (hs_nn t))
      _ = A_diff * Γ * (1 - s t₀) := by
          rw [← herase, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum_bound (u : Fin T → ℝ) (B : ℝ) (hu0 : u t₀ = 0) (hu : ∀ t, |u t| ≤ B) :
      |∑ t : Fin T, u t * s t| ≤ B * (1 - s t₀) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t₀), hu0, zero_mul, zero_add]
    calc |∑ t ∈ Finset.univ.erase t₀, u t * s t|
        ≤ ∑ t ∈ Finset.univ.erase t₀, |u t * s t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.univ.erase t₀, B * s t := Finset.sum_le_sum fun t _ ↦ by
          rw [abs_mul, abs_of_nonneg (hs_nn t)]; exact mul_le_mul_of_nonneg_right (hu t) (hs_nn t)
      _ = B * (1 - s t₀) := by rw [← Finset.mul_sum, herase]
  have houter : |(a' ⬝ᵥ s) * (s ⬝ᵥ γ')| ≤ A_diff * Γ * (1 - s t₀) := by
    rw [abs_mul]
    have h1 := mul_le_mul
      (show |a' ⬝ᵥ s| ≤ A_diff * (1 - s t₀) from hsum_bound a' A_diff (sub_self _) ha')
      (show |s ⬝ᵥ γ'| ≤ Γ * (1 - s t₀) by
        rw [dotProduct_comm]; exact hsum_bound γ' Γ (sub_self _) hγ')
      (abs_nonneg _) (mul_nonneg hA_nn h1s_nn)
    have h2 := mul_le_mul_of_nonneg_left h1s_le (mul_nonneg (mul_nonneg hA_nn hΓ_nn) h1s_nn)
    linarith
  have := (abs_sub _ _).trans (add_le_add hdiag houter)
  linarith

private lemma simplex_quad_reduce_shifted {T : ℕ} (hT : 0 < T) (h a γ : Fin T → ℝ) (t₀ : Fin T)
    {Γ A_diff : ℝ} (hΓ : ∀ t τ : Fin T, |γ t - γ τ| ≤ Γ)
    (hA : ∀ t : Fin T, |a t₀ - a t| ≤ A_diff) :
    |(a ⬝ᵥ (softmaxJacobian h *ᵥ γ)) -
      ∑ t ∈ Finset.univ.erase t₀, (a t₀ - a t) * softmaxVec h t * (γ t₀ - γ t)| ≤
      2 * Γ * A_diff * (1 - softmaxVec h t₀) ^ 2 := by
  have hshift := dotProduct_softmaxJacobian_shift hT h a γ (a t₀) 0
  simp only [sub_zero] at hshift
  rw [hshift, dotProduct_softmaxJacobian_mulVec]
  have hred := simplex_quad_reduce (fun t ↦ a t - a t₀) γ (softmaxVec h) t₀
    (softmaxVec_nonneg h) (sum_softmaxVec h hT) hΓ
    (fun t ↦ by simpa only [abs_sub_comm] using hA t)
  rwa [show ∑ t ∈ Finset.univ.erase t₀, ((a t₀ - a t₀) - (a t - a t₀)) * softmaxVec h t *
      (γ t₀ - γ t) = ∑ t ∈ Finset.univ.erase t₀, (a t₀ - a t) * softmaxVec h t * (γ t₀ - γ t)
    from Finset.sum_congr rfl fun _ _ ↦ by ring] at hred

private lemma attnProbs_eq_mul_exp_neg {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) (t₀ t : Fin T) :
    attnProbs X W z t = attnProbs X W z t₀ * Real.exp (-((X t₀ - X t) ⬝ᵥ (W *ᵥ z))) := by
  rw [attnProbs_apply, attnProbs_apply, div_mul_eq_mul_div, ← Real.exp_add]
  congr 2; rw [sub_dotProduct]; ring

private lemma attnProbs_le_exp_neg {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) (t₀ t : Fin T) :
    attnProbs X W z t ≤ Real.exp (-((X t₀ - X t) ⬝ᵥ (W *ᵥ z))) := by
  rw [attnProbs_eq_mul_exp_neg X W z t₀ t]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (attnProbs_le_one X W z t₀)

private lemma one_sub_attnProbs_le_exp {T d : ℕ} (hT : 0 < T) (X : Matrix (Fin T) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) (t₀ : Fin T) {c : ℝ}
    (hc : ∀ t : Fin T, t ≠ t₀ → c ≤ (X t₀ - X t) ⬝ᵥ (W *ᵥ z)) :
    1 - attnProbs X W z t₀ ≤ (T : ℝ) * Real.exp (-c) := by
  rw [one_sub_attnProbs_eq_sum_erase hT X W z t₀]
  calc ∑ t ∈ Finset.univ.erase t₀, attnProbs X W z t
      ≤ ∑ _t ∈ Finset.univ.erase t₀, Real.exp (-c) :=
        Finset.sum_le_sum fun t ht ↦ (attnProbs_le_exp_neg X W z t₀ t).trans
          (Real.exp_le_exp.mpr (neg_le_neg (hc t (Finset.mem_erase.mp ht).1)))
    _ = ((Finset.univ.erase t₀).card : ℝ) * Real.exp (-c) := by simp
    _ ≤ (T : ℝ) * Real.exp (-c) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin T))
        (Real.exp_pos _).le

private lemma mem_globalSepCone_margin {n T d : ℕ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {z : Fin n → (Fin d → ℝ)} {opt : Fin n → Fin T} {W_mm W : Matrix (Fin d) (Fin d) ℝ}
    {μ R : ℝ} (hW : W ∈ globalSepCone X z opt W_mm μ R) (hμ : 0 < μ) (hR : 0 < R)
    (hWmm : 0 < ‖W_mm‖) (i : Fin n) (t : Fin T) (ht : t ≠ opt i) :
    R * μ * (1 / ‖W_mm‖) ≤ (X i (opt i) - X i t) ⬝ᵥ (W *ᵥ z i) := by
  rw [globalSepCone_eq_globalSepConeMain, mem_globalSepConeMain_iff_of_pos X z opt W _ R hR] at hW
  have hmul := mul_le_mul_of_nonneg_left hW.1 (div_nonneg hμ.le hWmm.le)
  exact (show R * μ * (1 / ‖W_mm‖) ≤ (μ / ‖W_mm‖) * ‖W‖ by
    linarith [show R * μ * (1 / ‖W_mm‖) = (μ / ‖W_mm‖) * R by ring]).trans (hW.2 i t ht)

private lemma mem_globalSepSphere_margin_eq_norm {n T d : ℕ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)} {opt : Fin n → Fin T}
    {W_mm V : Matrix (Fin d) (Fin d) ℝ} {μ : ℝ} (hV : V ∈ globalSepSphere X z opt W_mm μ)
    (hV_norm : ‖V‖ = ‖W_mm‖) (hWmm : 0 < ‖W_mm‖) (i : Fin n) (t : Fin T) (ht : t ≠ opt i) :
    μ ≤ (X i (opt i) - X i t) ⬝ᵥ (V *ᵥ z i) := by
  have h1 := hV.2 i t ht
  rw [← dotProduct_mulVec_eq_frobenius_inner, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    hV_norm, div_eq_inv_mul] at h1
  exact le_of_mul_le_mul_left h1 (inv_pos.mpr hWmm)

private lemma scale_mem_globalSepSphere {n T d : ℕ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {z : Fin n → (Fin d → ℝ)} {opt : Fin n → Fin T} {W_mm W : Matrix (Fin d) (Fin d) ℝ}
    {μ c : ℝ} (hW : W ∈ globalSepSphere X z opt W_mm μ) (hc : 0 < c) :
    c • W ∈ globalSepSphere X z opt W_mm μ := by
  refine ⟨smul_ne_zero hc.ne' hW.1, fun i t ht ↦ ?_⟩
  have hunit : ‖c • W‖⁻¹ • (c • W) = ‖W‖⁻¹ • W := by
    rw [norm_smul, Real.norm_of_nonneg hc.le, mul_inv, smul_smul]
    congr 1; field_simp [hc.ne']
  rw [hunit]; exact hW.2 i t ht

private lemma frobenius_inner_smul_right {d : ℕ} (c : ℝ)
    (A B : Matrix (Fin d) (Fin d) ℝ) : ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm]

private lemma le_one_of_mem_globalSepSphere {n T d : ℕ} (hn : 0 < n) (hT : 1 < T)
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)} {opt : Fin n → Fin T}
    {W_mm W : Matrix (Fin d) (Fin d) ℝ} (hsvm : IsAttSVM X z opt W_mm) {μ : ℝ} (hμ : 0 < μ)
    (hW : W ∈ globalSepSphere X z opt W_mm μ) : μ ≤ 1 := by
  have hWmm_pos : 0 < ‖W_mm‖ := hsvm.1.norm_pos hn hT
  have hW_pos : 0 < ‖W‖ := norm_pos_iff.mpr hW.1
  let W' : Matrix (Fin d) (Fin d) ℝ := (‖W_mm‖ / μ) • (‖W‖⁻¹ • W)
  have hsep : SeparatesTokens X z opt W' := fun i t ht ↦ by
    rw [dotProduct_mulVec_eq_frobenius_inner, frobenius_inner_smul_right]
    have hmul := mul_le_mul_of_nonneg_left (hW.2 i t ht) (div_nonneg hWmm_pos.le hμ.le)
    rwa [div_mul_div_cancel₀' hWmm_pos.ne', div_self hμ.ne'] at hmul
  have hmin : ‖W_mm‖ ≤ ‖W'‖ := hsvm.2 W' hsep
  have hnorm : ‖W'‖ = ‖W_mm‖ / μ := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hWmm_pos.le hμ.le),
      Real.norm_of_nonneg (inv_nonneg.mpr hW_pos.le), inv_mul_cancel₀ hW_pos.ne', mul_one]
  rw [hnorm, le_div_iff₀ hμ] at hmin
  nlinarith

private lemma self_mem_globalSepSphere_of_le_one {n T d : ℕ} (hn : 0 < n) (hT : 1 < T)
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)} {opt : Fin n → Fin T}
    {W_mm : Matrix (Fin d) (Fin d) ℝ} (hsvm : IsAttSVM X z opt W_mm) {μ : ℝ} (hμ : μ ≤ 1) :
    W_mm ∈ globalSepSphere X z opt W_mm μ := by
  have hWmm_pos : 0 < ‖W_mm‖ := hsvm.1.norm_pos hn hT
  refine ⟨norm_pos_iff.mp hWmm_pos, fun i t ht ↦ ?_⟩
  rw [← dotProduct_mulVec_eq_frobenius_inner, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hμ.trans (hsvm.1 i t ht)) (inv_nonneg.mpr hWmm_pos.le)

private noncomputable def maxTokenDiffNorm {n T d : ℕ} (hn : 0 < n) (hT : 1 < T)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ)) : ℝ :=
  Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hn⟩, ⟨0, Nat.zero_lt_of_lt hT⟩,
      ⟨0, Nat.zero_lt_of_lt hT⟩)⟩)
    (fun p : Fin n × Fin T × Fin T ↦
      ‖WithLp.toLp 2 (X p.1 p.2.1 - X p.1 p.2.2)‖ * ‖WithLp.toLp 2 (z p.1)‖)

private lemma le_maxTokenDiffNorm {n T d : ℕ} (hn : 0 < n) (hT : 1 < T)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ))
    (i : Fin n) (t τ : Fin T) :
    ‖WithLp.toLp 2 (X i t - X i τ)‖ * ‖WithLp.toLp 2 (z i)‖ ≤ maxTokenDiffNorm hn hT X z :=
  Finset.le_sup' (f := fun p : Fin n × Fin T × Fin T ↦
    ‖WithLp.toLp 2 (X p.1 p.2.1 - X p.1 p.2.2)‖ * ‖WithLp.toLp 2 (z p.1)‖)
    (Finset.mem_univ (i, t, τ))

private lemma one_le_maxTokenDiffNorm_mul_norm {n T d : ℕ} (hn : 0 < n) (hT : 1 < T)
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)} {opt : Fin n → Fin T}
    {W_mm : Matrix (Fin d) (Fin d) ℝ} (hsvm : IsAttSVM X z opt W_mm) :
    1 ≤ maxTokenDiffNorm hn hT X z * ‖W_mm‖ := by
  obtain ⟨t₀, ht₀⟩ := exists_ne_fin hT (opt ⟨0, hn⟩)
  exact (hsvm.1 ⟨0, hn⟩ t₀ ht₀).trans ((le_abs_self _).trans ((abs_dotProduct_mulVec_le _ _ _).trans
    (mul_le_mul_of_nonneg_right (le_maxTokenDiffNorm hn hT X z ⟨0, hn⟩ (opt ⟨0, hn⟩) t₀)
      (norm_nonneg _))))

private lemma abs_logit_diff_le_maxTokenDiffNorm {n T d : ℕ} (hn : 0 < n) (hT : 1 < T)
    (X : Fin n → Matrix (Fin T) (Fin d) ℝ) (z : Fin n → (Fin d → ℝ))
    (V : Matrix (Fin d) (Fin d) ℝ) (i : Fin n) (t τ : Fin T) :
    |(X i t - X i τ) ⬝ᵥ (V *ᵥ z i)| ≤ maxTokenDiffNorm hn hT X z * ‖V‖ :=
  (abs_dotProduct_mulVec_le _ _ _).trans
    (mul_le_mul_of_nonneg_right (le_maxTokenDiffNorm hn hT X z i t τ) (norm_nonneg V))

private lemma exists_score_gap_bounds {n T d : ℕ} (hn : 0 < n) (hT : 1 < T)
    {v : Fin d → ℝ} {Y : Fin n → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {opt : Fin n → Fin T}
    (hopt : ∀ i : Fin n, IsUniqueOptimalToken (fun t ↦ tokenScore v (Y i) (X i t)) (opt i)) :
    ∃ γ_gap Γ : ℝ, 0 < γ_gap ∧ γ_gap ≤ Γ ∧
      (∀ (i : Fin n) (t : Fin T), t ≠ opt i →
        γ_gap ≤ tokenScore v (Y i) (X i (opt i)) - tokenScore v (Y i) (X i t)) ∧
      (∀ (i : Fin n) (t τ : Fin T),
        |tokenScore v (Y i) (X i t) - tokenScore v (Y i) (X i τ)| ≤ Γ) := by
  classical
  have hT0 : 0 < T := Nat.zero_lt_of_lt hT
  let P : Finset (Fin n × Fin T) := Finset.univ.filter fun p : Fin n × Fin T ↦ p.2 ≠ opt p.1
  have hP_ne : P.Nonempty := by
    obtain ⟨t₀, ht₀⟩ := exists_ne_fin hT (opt ⟨0, hn⟩)
    exact ⟨(⟨0, hn⟩, t₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀⟩⟩
  let γ_gap : ℝ := P.inf' hP_ne fun p ↦
    tokenScore v (Y p.1) (X p.1 (opt p.1)) - tokenScore v (Y p.1) (X p.1 p.2)
  have hγ_le (i : Fin n) (t : Fin T) (ht : t ≠ opt i) :
      γ_gap ≤ tokenScore v (Y i) (X i (opt i)) - tokenScore v (Y i) (X i t) :=
    Finset.inf'_le (f := fun p : Fin n × Fin T ↦
      tokenScore v (Y p.1) (X p.1 (opt p.1)) - tokenScore v (Y p.1) (X p.1 p.2))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, t), ht⟩)
  let Γ : ℝ := Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hn⟩, ⟨0, hT0⟩, ⟨0, hT0⟩)⟩)
    fun p : Fin n × Fin T × Fin T ↦
      |tokenScore v (Y p.1) (X p.1 p.2.1) - tokenScore v (Y p.1) (X p.1 p.2.2)|
  have hΓ_ge (i : Fin n) (t τ : Fin T) :
      |tokenScore v (Y i) (X i t) - tokenScore v (Y i) (X i τ)| ≤ Γ :=
    Finset.le_sup' (f := fun p : Fin n × Fin T × Fin T ↦
      |tokenScore v (Y p.1) (X p.1 p.2.1) - tokenScore v (Y p.1) (X p.1 p.2.2)|)
      (Finset.mem_univ (i, t, τ))
  obtain ⟨t₀, ht₀⟩ := exists_ne_fin hT (opt ⟨0, hn⟩)
  exact ⟨γ_gap, Γ, (Finset.lt_inf'_iff hP_ne).mpr fun p hp ↦
      sub_pos.mpr (hopt p.1 p.2 (Finset.mem_filter.mp hp).2),
    (hγ_le ⟨0, hn⟩ t₀ ht₀).trans ((le_abs_self _).trans (hΓ_ge ⟨0, hn⟩ (opt ⟨0, hn⟩) t₀)),
    hγ_le, hΓ_ge⟩

/-- Gradient norm upper bound, bilateral inner-product bounds, and cosine alignment lower bound
(with the factor `μ` restored per `supp/proof_convergence.tex:874`) in the global separating cone
`globalSepCone X z opt W_mm μ R_μ`. -/
theorem lem_glocal_cond {n T d : ℕ} (hn : 0 < n) (hT : 1 < T) {ℓ : ℝ → ℝ}
    (hℓ : LossAssumption ℓ) {v : Fin d → ℝ} {Y : Fin n → ℝ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)} {opt : Fin n → Fin T}
    (hopt : ∀ i : Fin n, IsUniqueOptimalToken (fun t ↦ tokenScore v (Y i) (X i t)) (opt i))
    {W_mm : Matrix (Fin d) (Fin d) ℝ} (hsvm : IsAttSVM X z opt W_mm) :
    let hT0 : 0 < T := Nat.zero_lt_of_lt hT
    let Θ : ℝ := 1 / ‖W_mm‖
    let A_bar : ℝ := Finset.univ.sup'
      (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hn⟩, ⟨0, hT0⟩, ⟨0, hT0⟩)⟩)
      (fun p : Fin n × Fin T × Fin T ↦
        ‖WithLp.toLp 2 (X p.1 p.2.1 - X p.1 p.2.2)‖ * ‖WithLp.toLp 2 (z p.1)‖)
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ μ > 0, ∃ R_μ > 0,
      ∀ W ∈ globalSepCone X z opt W_mm μ R_μ,
        gradient (empRiskW ℓ v Y X z) W ≠ 0 ∧
        ‖gradient (empRiskW ℓ v Y X z) W‖ ≤
          A_bar * C * ((1 / (n : ℝ)) * ∑ i : Fin n, (1 - attnProbs (X i) W (z i) (opt i))) ∧
        ∀ V ∈ globalSepSphere X z opt W_mm μ, ‖V‖ = ‖W_mm‖ →
          c * μ * ((1 / (n : ℝ)) * ∑ i : Fin n, (1 - attnProbs (X i) W (z i) (opt i))) ≤
            -⟪gradient (empRiskW ℓ v Y X z) W, V⟫_ℝ ∧
          -⟪gradient (empRiskW ℓ v Y X z) W, V⟫_ℝ ≤
            C * ((1 / (n : ℝ)) * ∑ i : Fin n, (1 - attnProbs (X i) W (z i) (opt i))) ∧
          0 < c * μ * ((1 / (n : ℝ)) * ∑ i : Fin n, (1 - attnProbs (X i) W (z i) (opt i))) ∧
          (c * μ / C) * (Θ / A_bar) ≤
            -⟪‖V‖⁻¹ • V,
              ‖gradient (empRiskW ℓ v Y X z) W‖⁻¹ • gradient (empRiskW ℓ v Y X z) W⟫_ℝ := by
  have hT0 : 0 < T := Nat.zero_lt_of_lt hT
  have hWmm_pos : 0 < ‖W_mm‖ := hsvm.1.norm_pos hn hT
  let Θ : ℝ := 1 / ‖W_mm‖
  have hΘ_pos : 0 < Θ := div_pos one_pos hWmm_pos
  let A_bar : ℝ := maxTokenDiffNorm hn hT X z
  have hA_bar_mul : 1 ≤ A_bar * ‖W_mm‖ := one_le_maxTokenDiffNorm_mul_norm hn hT hsvm
  have hA_bar_pos : 0 < A_bar := by nlinarith
  obtain ⟨γ_gap, Γ, hγ_gap_pos, hγ_le_Γ, hγ_gap_le, hΓ_ge⟩ := exists_score_gap_bounds hn hT hopt
  have hΓ_pos : 0 < Γ := hγ_gap_pos.trans_le hγ_le_Γ
  obtain ⟨c_min, c_max, hc_min_pos, hc_le, hc_bounds⟩ := exists_neg_deriv_bounds hℓ v Y X z
  have hc_max_pos : 0 < c_max := hc_min_pos.trans_le hc_le
  let C : ℝ := 2 * c_max * Γ * A_bar * ‖W_mm‖
  let c : ℝ := (1 / 2) * c_min * γ_gap
  have hC_pos : 0 < C := by positivity
  have hc_pos : 0 < c := by positivity
  have hinner_abs_le (W V : Matrix (Fin d) (Fin d) ℝ) :
      |⟪gradient (empRiskW ℓ v Y X z) W, V⟫_ℝ| ≤ (2 * c_max * Γ * A_bar) * ‖V‖ *
        ((1 / (n : ℝ)) * ∑ i : Fin n, (1 - attnProbs (X i) W (z i) (opt i))) := by
    rw [inner_gradient_empRiskW hℓ.1 W V, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / n)]
    have hsum :
        |∑ i : Fin n, deriv ℓ (tokenScore v (Y i) (attnOutput (X i) W (z i))) *
          ((X i *ᵥ (V *ᵥ z i)) ⬝ᵥ
            (softmaxJacobian (attnLogits (X i) W (z i)) *ᵥ (Y i • (X i *ᵥ v))))| ≤
        (2 * c_max * Γ * A_bar * ‖V‖) * ∑ i : Fin n, (1 - attnProbs (X i) W (z i) (opt i)) := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul, abs_of_neg (hℓ.2.2.1 _)]
      have hq := abs_dotProduct_softmaxJacobian_le hT0 (attnLogits (X i) W (z i))
        (X i *ᵥ (V *ᵥ z i)) (Y i • (X i *ᵥ v)) (opt i)
        (fun t ↦ by rw [logit_diff_eq]; exact abs_logit_diff_le_maxTokenDiffNorm hn hT X z V i _ t)
        (fun t ↦ by rw [tokenScore_eq_smul_mulVec, tokenScore_eq_smul_mulVec]; exact hΓ_ge i _ t)
      rw [← attnProbs_def] at hq
      exact (mul_le_mul (hc_bounds i W).2 hq (abs_nonneg _) hc_max_pos.le).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
  refine ⟨C, c, hC_pos, hc_pos, fun μ hμ ↦ ?_⟩
  let R_μ : ℝ := max 1
    ((1 / (μ * Θ)) * Real.log (4 * (T : ℝ) * Γ * (A_bar * ‖W_mm‖) / (μ * γ_gap)))
  have hR_pos : 0 < R_μ := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨R_μ, hR_pos, fun W hW ↦ ?_⟩
  let avg_err : ℝ := (1 / (n : ℝ)) * ∑ i : Fin n, (1 - attnProbs (X i) W (z i) (opt i))
  have havg_pos : 0 < avg_err := mul_pos (by positivity) (Finset.sum_pos (fun i _ ↦ by
      rw [one_sub_attnProbs_eq_sum_erase hT0]
      exact Finset.sum_pos (fun t _ ↦ attnProbs_pos (X i) W (z i) hT0 t)
        (erase_univ_nonempty hT (opt i))) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩))
  have hgrad_norm_le : ‖gradient (empRiskW ℓ v Y X z) W‖ ≤ A_bar * C * avg_err := by
    have hself := hinner_abs_le W (gradient (empRiskW ℓ v Y X z) W)
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at hself
    have h1 : ‖gradient (empRiskW ℓ v Y X z) W‖ ≤ (2 * c_max * Γ * A_bar) * avg_err := by
      by_cases h0 : ‖gradient (empRiskW ℓ v Y X z) W‖ = 0
      · rw [h0]; positivity
      · have : 0 < ‖gradient (empRiskW ℓ v Y X z) W‖ :=
          lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        nlinarith
    have h2 : 2 * c_max * Γ * A_bar ≤ A_bar * C := by
      rw [show A_bar * C = (2 * c_max * Γ * A_bar) * (A_bar * ‖W_mm‖) by simp only [C]; ring]
      exact le_mul_of_one_le_right (by positivity) hA_bar_mul
    exact h1.trans (mul_le_mul_of_nonneg_right h2 havg_pos.le)
  have hV_bounds (V : Matrix (Fin d) (Fin d) ℝ) (hV : V ∈ globalSepSphere X z opt W_mm μ)
      (hV_norm : ‖V‖ = ‖W_mm‖) :
      c * μ * avg_err ≤ -⟪gradient (empRiskW ℓ v Y X z) W, V⟫_ℝ ∧
      -⟪gradient (empRiskW ℓ v Y X z) W, V⟫_ℝ ≤ C * avg_err := by
    refine ⟨?_, by
      have h1 := (neg_le_abs _).trans (hinner_abs_le W V)
      rw [hV_norm] at h1; exact h1.trans_eq (by simp only [C, avg_err])⟩
    rw [inner_gradient_empRiskW hℓ.1 W V, ← mul_neg, ← Finset.sum_neg_distrib]
    have hlog : (4 * (T : ℝ) * Γ * (A_bar * ‖W_mm‖)) * Real.exp (-R_μ * (μ * Θ)) ≤ μ * γ_gap :=
      exp_neg_le_of_ge_log (mul_pos hμ hΘ_pos) (by positivity) (mul_pos hμ hγ_gap_pos)
        (le_max_right _ _)
    have hterm (i : Fin n) : c * μ * (1 - attnProbs (X i) W (z i) (opt i)) ≤
        -(deriv ℓ (tokenScore v (Y i) (attnOutput (X i) W (z i))) * ((X i *ᵥ (V *ᵥ z i)) ⬝ᵥ
          (softmaxJacobian (attnLogits (X i) W (z i)) *ᵥ (Y i • (X i *ᵥ v))))) := by
      have htail : 1 - attnProbs (X i) W (z i) (opt i) ≤ (T : ℝ) * Real.exp (-R_μ * (μ * Θ)) :=
        (one_sub_attnProbs_le_exp hT0 (X i) W (z i) (opt i)
          (fun t ht ↦ mem_globalSepCone_margin hW hμ hR_pos hWmm_pos i t ht)).trans_eq
          (by congr 2; ring)
      have herr_le : 2 * Γ * (A_bar * ‖W_mm‖) * (1 - attnProbs (X i) W (z i) (opt i)) ≤
          (1 / 2) * μ * γ_gap := by
        linarith [mul_le_mul_of_nonneg_left htail
          (by positivity : (0 : ℝ) ≤ 2 * Γ * (A_bar * ‖W_mm‖))]
      have hred := (abs_le.mp (simplex_quad_reduce_shifted hT0 (attnLogits (X i) W (z i))
        (X i *ᵥ (V *ᵥ z i)) (Y i • (X i *ᵥ v)) (opt i)
        (fun t τ ↦ by rw [tokenScore_eq_smul_mulVec, tokenScore_eq_smul_mulVec]; exact hΓ_ge i t τ)
        (fun t ↦ by
          simpa only [logit_diff_eq, hV_norm] using
            abs_logit_diff_le_maxTokenDiffNorm hn hT X z V i (opt i) t))).1
      rw [← attnProbs_def] at hred
      have hlin : μ * γ_gap * (1 - attnProbs (X i) W (z i) (opt i)) ≤
          ∑ t ∈ Finset.univ.erase (opt i),
            ((X i *ᵥ (V *ᵥ z i)) (opt i) - (X i *ᵥ (V *ᵥ z i)) t) * attnProbs (X i) W (z i) t *
              ((Y i • (X i *ᵥ v)) (opt i) - (Y i • (X i *ᵥ v)) t) := by
        rw [one_sub_attnProbs_eq_sum_erase hT0, Finset.mul_sum]
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have hne := (Finset.mem_erase.mp ht).1
        have hmargin : μ ≤ (X i *ᵥ (V *ᵥ z i)) (opt i) - (X i *ᵥ (V *ᵥ z i)) t := by
          rw [logit_diff_eq]; exact mem_globalSepSphere_margin_eq_norm hV hV_norm hWmm_pos i t hne
        have hgap : γ_gap ≤ (Y i • (X i *ᵥ v)) (opt i) - (Y i • (X i *ᵥ v)) t := by
          rw [tokenScore_eq_smul_mulVec, tokenScore_eq_smul_mulVec]; exact hγ_gap_le i t hne
        have hs_nn := attnProbs_nonneg (X i) W (z i) t
        have := mul_le_mul (mul_le_mul_of_nonneg_right hmargin hs_nn) hgap hγ_gap_pos.le
          (mul_nonneg (hμ.le.trans hmargin) hs_nn)
        linarith
      have h1s_nn : 0 ≤ 1 - attnProbs (X i) W (z i) (opt i) :=
        sub_nonneg.mpr (attnProbs_le_one _ _ _ _)
      have hquad_lo : (1 / 2) * μ * γ_gap * (1 - attnProbs (X i) W (z i) (opt i)) ≤
          (X i *ᵥ (V *ᵥ z i)) ⬝ᵥ
            (softmaxJacobian (attnLogits (X i) W (z i)) *ᵥ (Y i • (X i *ᵥ v))) := by
        have := mul_le_mul_of_nonneg_right herr_le h1s_nn
        linarith
      have hmul := mul_le_mul (hc_bounds i W).1 hquad_lo
        (mul_nonneg (by positivity) h1s_nn) (hc_min_pos.le.trans (hc_bounds i W).1)
      have hc_eq : c * μ * (1 - attnProbs (X i) W (z i) (opt i)) =
          c_min * ((1 / 2) * μ * γ_gap * (1 - attnProbs (X i) W (z i) (opt i))) := by
        simp only [c]; ring
      linarith
    have hsum_le := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm i) (by positivity : (0 : ℝ) ≤ 1 / n)
    rwa [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (n : ℝ)), mul_assoc] at hsum_le
  have hgrad_ne : gradient (empRiskW ℓ v Y X z) W ≠ 0 := by
    intro hzero
    have hW_pos : 0 < ‖W‖ := norm_pos_iff.mpr hW.1.1
    have hV₀_norm : ‖(‖W_mm‖ / ‖W‖) • W‖ = ‖W_mm‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hWmm_pos.le hW_pos.le),
        div_mul_cancel₀ _ hW_pos.ne']
    have hlo := (hV_bounds _ (scale_mem_globalSepSphere hW.1 (div_pos hWmm_pos hW_pos)) hV₀_norm).1
    rw [hzero, inner_zero_left, neg_zero] at hlo
    linarith [mul_pos (mul_pos hc_pos hμ) havg_pos]
  refine ⟨hgrad_ne, hgrad_norm_le, fun V hV hV_norm ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hV_bounds V hV hV_norm
  refine ⟨hlo, hhi, mul_pos (mul_pos hc_pos hμ) havg_pos, ?_⟩
  have hgn_pos : 0 < ‖gradient (empRiskW ℓ v Y X z) W‖ := norm_pos_iff.mpr hgrad_ne
  have hrewrite :
      -⟪‖V‖⁻¹ • V, ‖gradient (empRiskW ℓ v Y X z) W‖⁻¹ • gradient (empRiskW ℓ v Y X z) W⟫_ℝ =
      (-⟪gradient (empRiskW ℓ v Y X z) W, V⟫_ℝ) / (‖W_mm‖ * ‖gradient (empRiskW ℓ v Y X z) W‖) := by
    rw [Matrix.frobenius_inner_smul_left, frobenius_inner_smul_right, RCLike.conj_to_real,
      real_inner_comm, hV_norm]; ring
  rw [hrewrite, le_div_iff₀ (mul_pos hWmm_pos hgn_pos)]
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgrad_norm_le hWmm_pos.le)
    (by positivity : (0 : ℝ) ≤ (c * μ / C) * (Θ / A_bar))
  have h2 : (c * μ / C) * (Θ / A_bar) * (‖W_mm‖ * (A_bar * C * avg_err)) = c * μ * avg_err := by
    simp only [Θ]; field_simp [hC_pos.ne', hWmm_pos.ne', hA_bar_pos.ne']
  exact (h1.trans_eq h2).trans hlo

end GlobalConeGradient

/-! ### 4. Global Gradient Correlation Bound (Lemma 12) -/

section GlobalCorrelation

private lemma attnProbs_ge_exp_neg_div {T d : ℕ} (hT : 0 < T) (X : Matrix (Fin T) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) (t₀ τ : Fin T)
    (hmax : ∀ t : Fin T, 0 ≤ (X t₀ - X t) ⬝ᵥ (W *ᵥ z)) :
    Real.exp (-((X t₀ - X τ) ⬝ᵥ (W *ᵥ z))) / (T : ℝ) ≤ attnProbs X W z τ := by
  rw [attnProbs_apply]
  have hdenom_pos : 0 < ∑ j : Fin T, Real.exp (X j ⬝ᵥ (W *ᵥ z)) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hT⟩⟩)
  have hdenom_le :
      ∑ j : Fin T, Real.exp (X j ⬝ᵥ (W *ᵥ z)) ≤ (T : ℝ) * Real.exp (X t₀ ⬝ᵥ (W *ᵥ z)) :=
    (Finset.sum_le_sum (g := fun _ ↦ Real.exp (X t₀ ⬝ᵥ (W *ᵥ z))) fun j _ ↦
      Real.exp_le_exp.mpr (by have := hmax j; rw [sub_dotProduct] at this; linarith)).trans_eq
        (by simp)
  rw [show Real.exp (-((X t₀ - X τ) ⬝ᵥ (W *ᵥ z))) / (T : ℝ) =
      Real.exp (X τ ⬝ᵥ (W *ᵥ z)) / ((T : ℝ) * Real.exp (X t₀ ⬝ᵥ (W *ᵥ z))) by
    rw [sub_dotProduct, neg_sub, Real.exp_sub, div_div, mul_comm]]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le hdenom_pos hdenom_le

private lemma exists_gap_on_sphere_away_from_svm {n T d : ℕ} (hn : 0 < n) (hT : 1 < T)
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)} {opt : Fin n → Fin T}
    {W_mm : Matrix (Fin d) (Fin d) ℝ} (hsvm : IsAttSVM X z opt W_mm) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν : ℝ, 0 < ν ∧ ν ≤ 1 / 4 ∧
      ∀ U : Matrix (Fin d) (Fin d) ℝ, ‖U‖ = ‖W_mm‖ → ε ≤ ‖U - W_mm‖ →
        ∃ i : Fin n, ∃ τ : Fin T, τ ≠ opt i ∧
          (X i (opt i) - X i τ) ⬝ᵥ (U *ᵥ z i) ≤ 1 - 2 * ν := by
  classical
  let K : Set (Matrix (Fin d) (Fin d) ℝ) := {U | ‖U‖ = ‖W_mm‖ ∧ ε ≤ ‖U - W_mm‖}
  by_cases hK : K.Nonempty
  · have hK_compact : IsCompact K :=
      (isCompact_closedBall (0 : Matrix (Fin d) (Fin d) ℝ) ‖W_mm‖).of_isClosed_subset
        ((isClosed_eq continuous_norm continuous_const).inter
          (isClosed_le continuous_const
            (continuous_norm.comp (continuous_id.sub continuous_const))))
        (fun U hU ↦ Metric.mem_closedBall.mpr (by rw [dist_zero_right, hU.1]))
    let P : Finset (Fin n × Fin T) := Finset.univ.filter fun p : Fin n × Fin T ↦ p.2 ≠ opt p.1
    have hP_ne : P.Nonempty := by
      obtain ⟨t₀, ht₀⟩ := exists_ne_fin hT (opt ⟨0, hn⟩)
      exact ⟨(⟨0, hn⟩, t₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀⟩⟩
    let f : Matrix (Fin d) (Fin d) ℝ → ℝ :=
      fun U ↦ P.inf' hP_ne fun p ↦ (X p.1 (opt p.1) - X p.1 p.2) ⬝ᵥ (U *ᵥ z p.1)
    have hf_cont : ContinuousOn f K := ContinuousOn.finset_inf'_apply hP_ne fun p _ ↦
      ((continuous_const.inner continuous_id).congr fun U ↦
        (dotProduct_mulVec_eq_frobenius_inner
          (X p.1 (opt p.1) - X p.1 p.2) U (z p.1)).symm).continuousOn
    obtain ⟨U₀, hU₀, hmax⟩ := hK_compact.exists_isMaxOn hK hf_cont
    have hf_lt : f U₀ < 1 := by
      by_contra hge
      push Not at hge
      have hsep : SeparatesTokens X z opt U₀ := fun i t ht ↦
        hge.trans (Finset.inf'_le (f := fun p : Fin n × Fin T ↦
          (X p.1 (opt p.1) - X p.1 p.2) ⬝ᵥ (U₀ *ᵥ z p.1))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, t), ht⟩))
      have heq : U₀ = W_mm :=
        IsAttSVM.unique ⟨hsep, fun W' hW' ↦ hU₀.1.symm ▸ hsvm.2 W' hW'⟩ hsvm
      have hdist := hU₀.2
      rw [heq, sub_self, norm_zero] at hdist
      linarith
    refine ⟨min ((1 - f U₀) / 2) (1 / 4), lt_min (by linarith) (by norm_num), min_le_right _ _,
      fun U hU_norm hU_dist ↦ ?_⟩
    have hfU : f U ≤ f U₀ := hmax ⟨hU_norm, hU_dist⟩
    have hmin_le : min ((1 - f U₀) / 2) (1 / 4) ≤ (1 - f U₀) / 2 := min_le_left _ _
    obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_inf' hP_ne
      (fun p : Fin n × Fin T ↦ (X p.1 (opt p.1) - X p.1 p.2) ⬝ᵥ (U *ᵥ z p.1))
    exact ⟨p.1, p.2, (Finset.mem_filter.mp hp).2, hpeq ▸ (by linarith)⟩
  · exact ⟨1 / 4, by norm_num, le_rfl, fun U hU_norm hU_dist ↦ (hK ⟨U, hU_norm, hU_dist⟩).elim⟩

private lemma glocal_corr_out_bound {T d : ℕ} (X₀ : Matrix (Fin T) (Fin d) ℝ)
    (W W_bar : Matrix (Fin d) (Fin d) ℝ) (z₀ : Fin d → ℝ) (opt₀ : Fin T) (g : Fin T → ℝ)
    {R_bar A₀ Γ π : ℝ} (hW : W = R_bar • W_bar) (hR : 0 < R_bar) (hA₀ : 0 < A₀) (hΓ : 0 < Γ)
    (hπ : 0 < π) (hΔ : ∀ t : Fin T, |(X₀ opt₀ - X₀ t) ⬝ᵥ (W_bar *ᵥ z₀)| ≤ A₀)
    (hg : ∀ t : Fin T, t ≠ opt₀ → 0 ≤ g t ∧ g t ≤ Γ) :
    ∑ t ∈ Finset.univ.erase opt₀,
        ((X₀ opt₀ - X₀ t) ⬝ᵥ (W_bar *ᵥ z₀) - (1 + π / 2)) * attnProbs X₀ W z₀ t * g t ≤
      (T : ℝ) * A₀ * Γ * Real.exp (-R_bar * (1 + π / 2)) := by
  have hsum : ∑ t ∈ Finset.univ.erase opt₀,
        ((X₀ opt₀ - X₀ t) ⬝ᵥ (W_bar *ᵥ z₀) - (1 + π / 2)) * attnProbs X₀ W z₀ t * g t ≤
      ∑ _t ∈ Finset.univ.erase opt₀, A₀ * Γ * Real.exp (-R_bar * (1 + π / 2)) := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have hs_nn := attnProbs_nonneg X₀ W z₀ t
    obtain ⟨hg_nn, hg_le⟩ := hg t (Finset.mem_erase.mp ht).1
    by_cases hgt : (X₀ opt₀ - X₀ t) ⬝ᵥ (W_bar *ᵥ z₀) ≤ 1 + π / 2
    · exact (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs_nn) hg_nn).trans (by positivity)
    · push Not at hgt
      have hΔ_le : (X₀ opt₀ - X₀ t) ⬝ᵥ (W_bar *ᵥ z₀) ≤ A₀ := (le_abs_self _).trans (hΔ t)
      have hs_le : attnProbs X₀ W z₀ t ≤ Real.exp (-R_bar * (1 + π / 2)) := by
        have h1 := attnProbs_le_exp_neg X₀ W z₀ opt₀ t
        have hdot : (X₀ opt₀ - X₀ t) ⬝ᵥ (W *ᵥ z₀) = R_bar * ((X₀ opt₀ - X₀ t) ⬝ᵥ (W_bar *ᵥ z₀)) :=
          by rw [hW, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        rw [hdot] at h1
        refine h1.trans (Real.exp_le_exp.mpr ?_)
        nlinarith
      have hmul1 := mul_le_mul (by linarith : (X₀ opt₀ - X₀ t) ⬝ᵥ (W_bar *ᵥ z₀) - (1 + π / 2) ≤ A₀)
        hs_le hs_nn hA₀.le
      linarith [mul_le_mul hmul1 hg_le hg_nn (by positivity)]
  have hc : ((Finset.univ.erase opt₀).card : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin T)
  have hcard := mul_le_mul_of_nonneg_right hc
    (by positivity : (0 : ℝ) ≤ A₀ * Γ * Real.exp (-R_bar * (1 + π / 2)))
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  linarith

private lemma glocal_corr_in_bound {T d : ℕ} (hT : 0 < T) (X₀ : Matrix (Fin T) (Fin d) ℝ)
    (W W_bar : Matrix (Fin d) (Fin d) ℝ) (z₀ : Fin d → ℝ) (opt₀ τ : Fin T) (g : Fin T → ℝ)
    {R_bar A₀ Γ γ_gap π ν : ℝ} (hW : W = R_bar • W_bar) (hR : 0 < R_bar) (hA₀ : 0 < A₀)
    (hΓ : 0 < Γ) (hγ : 0 < γ_gap) (hπ : 0 < π) (hν : 0 < ν) (hν_le : ν ≤ 1 / 4)
    (hτ_ne : τ ≠ opt₀) (hτ_le : (X₀ opt₀ - X₀ τ) ⬝ᵥ (W_bar *ᵥ z₀) ≤ 1 - 2 * ν)
    (hmax : ∀ t : Fin T, 0 ≤ (X₀ opt₀ - X₀ t) ⬝ᵥ (W *ᵥ z₀))
    (hΔ : ∀ t : Fin T, |(X₀ opt₀ - X₀ t) ⬝ᵥ (W_bar *ᵥ z₀)| ≤ A₀)
    (hg : ∀ t : Fin T, t ≠ opt₀ → γ_gap ≤ g t ∧ g t ≤ Γ)
    (hfar : (A₀ * Γ * (T : ℝ) / γ_gap) * Real.exp (-R_bar * ν) ≤ π / 4) :
    ∑ t ∈ Finset.univ.erase opt₀,
        ((X₀ opt₀ - X₀ t) ⬝ᵥ (W_bar *ᵥ z₀) - (1 + π / 2)) * attnProbs X₀ W z₀ t * g t ≤
      -(π / 4) * (γ_gap / (T : ℝ)) * Real.exp (-R_bar * (1 - 2 * ν)) := by
  classical
  let Δ : Fin T → ℝ := fun t ↦ (X₀ opt₀ - X₀ t) ⬝ᵥ (W_bar *ᵥ z₀)
  let s : Fin T → ℝ := attnProbs X₀ W z₀
  let S_g : ℝ := ∑ t ∈ Finset.univ.erase opt₀, s t * g t
  have hsg_nn (t : Fin T) (ht : t ∈ Finset.univ.erase opt₀) : 0 ≤ s t * g t :=
    mul_nonneg (attnProbs_nonneg _ _ _ t) (hγ.le.trans (hg t (Finset.mem_erase.mp ht).1).1)
  have hS_g_ge : γ_gap * s τ ≤ S_g := by
    have hsingle := Finset.single_le_sum hsg_nn (Finset.mem_erase.mpr ⟨hτ_ne, Finset.mem_univ τ⟩)
    linarith [mul_le_mul_of_nonneg_left (hg τ hτ_ne).1 (attnProbs_nonneg X₀ W z₀ τ)]
  let N : Finset (Fin T) := (Finset.univ.erase opt₀).filter fun t ↦ Δ t ≤ 1 - ν
  let Nbar : Finset (Fin T) := (Finset.univ.erase opt₀).filter fun t ↦ ¬ Δ t ≤ 1 - ν
  have hN_le : ∑ t ∈ N, Δ t * s t * g t ≤ S_g := by
    have h1 : ∑ t ∈ N, Δ t * s t * g t ≤ (1 - ν) * ∑ t ∈ N, s t * g t := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have ht' := Finset.mem_filter.mp ht
      have := hsg_nn t ht'.1
      nlinarith [ht'.2]
    have h2 : ∑ t ∈ N, s t * g t ≤ S_g :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun t ht _ ↦ hsg_nn t ht
    have hN_nn : 0 ≤ ∑ t ∈ N, s t * g t :=
      Finset.sum_nonneg fun t ht ↦ hsg_nn t (Finset.mem_filter.mp ht).1
    nlinarith
  have hNbar_le : ∑ t ∈ Nbar, Δ t * s t * g t ≤ (π / 4) * S_g := by
    have hterm (t : Fin T) (ht : t ∈ Nbar) :
        Δ t * s t * g t ≤ A₀ * Γ * Real.exp (-R_bar * ν) * s τ := by
      have ht' := Finset.mem_filter.mp ht
      have hne := (Finset.mem_erase.mp ht'.1).1
      have hgt : 1 - ν < Δ t := lt_of_not_ge ht'.2
      have hs_ratio : s t ≤ Real.exp (-R_bar * ν) * s τ := by
        have h1 := attnProbs_eq_mul_exp_neg X₀ W z₀ τ t
        have hdot : (X₀ τ - X₀ t) ⬝ᵥ (W *ᵥ z₀) = R_bar * (Δ t - Δ τ) := by
          rw [hW, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
          simp only [Δ, sub_dotProduct]; ring
        rw [hdot] at h1
        have h2 : Real.exp (-(R_bar * (Δ t - Δ τ))) ≤ Real.exp (-R_bar * ν) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have h3 := mul_le_mul_of_nonneg_left h2 (attnProbs_nonneg X₀ W z₀ τ)
        change attnProbs X₀ W z₀ t ≤ _
        linarith
      have h1 : Δ t * s t ≤ A₀ * (Real.exp (-R_bar * ν) * s τ) :=
        mul_le_mul ((le_abs_self _).trans (hΔ t)) hs_ratio (attnProbs_nonneg _ _ _ t) hA₀.le
      have h2 := mul_le_mul h1 (hg t hne).2 (hγ.le.trans (hg t hne).1)
        (mul_nonneg hA₀.le (mul_nonneg (Real.exp_pos _).le (attnProbs_nonneg _ _ _ τ)))
      linarith
    calc ∑ t ∈ Nbar, Δ t * s t * g t
        ≤ ∑ _t ∈ Nbar, A₀ * Γ * Real.exp (-R_bar * ν) * s τ := Finset.sum_le_sum hterm
      _ = (Nbar.card : ℝ) * (A₀ * Γ * Real.exp (-R_bar * ν) * s τ) := by simp
      _ ≤ (T : ℝ) * (A₀ * Γ * Real.exp (-R_bar * ν) * s τ) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin T))
          (mul_nonneg (by positivity) (attnProbs_nonneg _ _ _ τ))
      _ = ((A₀ * Γ * (T : ℝ) / γ_gap) * Real.exp (-R_bar * ν)) * (γ_gap * s τ) := by
          field_simp [hγ.ne']
      _ ≤ (π / 4) * S_g :=
          mul_le_mul hfar hS_g_ge (mul_nonneg hγ.le (attnProbs_nonneg _ _ _ τ)) (by positivity)
  have hS_g_exp : (γ_gap / (T : ℝ)) * Real.exp (-R_bar * (1 - 2 * ν)) ≤ S_g := by
    have hs_lo : Real.exp (-R_bar * (1 - 2 * ν)) / (T : ℝ) ≤ s τ := by
      have h1 := attnProbs_ge_exp_neg_div hT X₀ W z₀ opt₀ τ hmax
      have hdot : (X₀ opt₀ - X₀ τ) ⬝ᵥ (W *ᵥ z₀) = R_bar * ((X₀ opt₀ - X₀ τ) ⬝ᵥ (W_bar *ᵥ z₀)) :=
        by rw [hW, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [hdot] at h1
      refine (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)).trans h1
      nlinarith
    have := mul_le_mul_of_nonneg_left hs_lo hγ.le
    linarith [show γ_gap * (Real.exp (-R_bar * (1 - 2 * ν)) / (T : ℝ)) =
      (γ_gap / (T : ℝ)) * Real.exp (-R_bar * (1 - 2 * ν)) by ring]
  have hrew : ∑ t ∈ Finset.univ.erase opt₀, (Δ t - (1 + π / 2)) * s t * g t =
      (∑ t ∈ N, Δ t * s t * g t) + (∑ t ∈ Nbar, Δ t * s t * g t) - (1 + π / 2) * S_g := by
    rw [Finset.sum_filter_add_sum_filter_not]
    simp only [S_g, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change ∑ t ∈ Finset.univ.erase opt₀, (Δ t - (1 + π / 2)) * s t * g t ≤ _
  rw [hrew]; nlinarith

private lemma glocal_corr_quad_step {n T d : ℕ} (hn : 0 < n) (hT : 1 < T) {ℓ : ℝ → ℝ}
    (hℓ : LossAssumption ℓ) {v : Fin d → ℝ} {Y : Fin n → ℝ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)} {opt : Fin n → Fin T}
    {W_mm W W_bar : Matrix (Fin d) (Fin d) ℝ} (hsvm : IsAttSVM X z opt W_mm)
    {μ R_π π γ_gap Γ c_min : ℝ} (hμ : 0 < μ) (hR_pos : 0 < R_π) (hπ : 0 < π) (hπ_le : π ≤ 1)
    (hγ_pos : 0 < γ_gap) (hΓ_pos : 0 < Γ) (hc_min : 0 < c_min)
    (hW : W ∈ globalSepCone X z opt W_mm μ R_π) (hW_bar_norm : ‖W_bar‖ = ‖W_mm‖)
    (hγ_le : ∀ (i : Fin n) (t : Fin T), t ≠ opt i →
      γ_gap ≤ tokenScore v (Y i) (X i (opt i)) - tokenScore v (Y i) (X i t))
    (hΓ_ge : ∀ (i : Fin n) (t τ : Fin T),
      |tokenScore v (Y i) (X i t) - tokenScore v (Y i) (X i τ)| ≤ Γ)
    (hd_lo : ∀ i : Fin n, c_min ≤ -deriv ℓ (tokenScore v (Y i) (attnOutput (X i) W (z i))))
    (hR_err : (1 / (μ * (1 / ‖W_mm‖))) *
      Real.log (12 * (T : ℝ) * Γ * (maxTokenDiffNorm hn hT X z * ‖W_mm‖) / (π * γ_gap)) ≤ R_π)
    (hlin_comp :
      ∑ i : Fin n, (-deriv ℓ (tokenScore v (Y i) (attnOutput (X i) W (z i)))) *
        ∑ t ∈ Finset.univ.erase (opt i), ((X i (opt i) - X i t) ⬝ᵥ (W_bar *ᵥ z i)) *
          attnProbs (X i) W (z i) t *
          (tokenScore v (Y i) (X i (opt i)) - tokenScore v (Y i) (X i t)) ≤
      (1 + π / 2) * ∑ i : Fin n, (-deriv ℓ (tokenScore v (Y i) (attnOutput (X i) W (z i)))) *
        ∑ t ∈ Finset.univ.erase (opt i), ((X i (opt i) - X i t) ⬝ᵥ (W_mm *ᵥ z i)) *
          attnProbs (X i) W (z i) t *
          (tokenScore v (Y i) (X i (opt i)) - tokenScore v (Y i) (X i t))) :
    -⟪gradient (empRiskW ℓ v Y X z) W, W_bar⟫_ℝ ≤
      (1 + π) * (-⟪gradient (empRiskW ℓ v Y X z) W, W_mm⟫_ℝ) := by
  have hT0 : 0 < T := Nat.zero_lt_of_lt hT
  have hWmm_pos : 0 < ‖W_mm‖ := hsvm.1.norm_pos hn hT
  have hA₀_pos : 0 < maxTokenDiffNorm hn hT X z * ‖W_mm‖ :=
    lt_of_lt_of_le one_pos (one_le_maxTokenDiffNorm_mul_norm hn hT hsvm)
  let A₀ : ℝ := maxTokenDiffNorm hn hT X z * ‖W_mm‖
  let d_i : Fin n → ℝ := fun i ↦ -deriv ℓ (tokenScore v (Y i) (attnOutput (X i) W (z i)))
  let s_i : Fin n → Fin T → ℝ := fun i ↦ attnProbs (X i) W (z i)
  let g_i : Fin n → Fin T → ℝ := fun i t ↦
    tokenScore v (Y i) (X i (opt i)) - tokenScore v (Y i) (X i t)
  have hneg_inner (V : Matrix (Fin d) (Fin d) ℝ) :
      -⟪gradient (empRiskW ℓ v Y X z) W, V⟫_ℝ = (1 / (n : ℝ)) * ∑ i : Fin n, d_i i *
        ((X i *ᵥ (V *ᵥ z i)) ⬝ᵥ
          (softmaxJacobian (attnLogits (X i) W (z i)) *ᵥ (Y i • (X i *ᵥ v)))) := by
    rw [inner_gradient_empRiskW hℓ.1 W V, ← mul_neg, ← Finset.sum_neg_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by simp only [d_i]; ring)
  rw [hneg_inner W_bar, hneg_inner W_mm, ← mul_assoc, mul_comm (1 + π) (1 / (n : ℝ)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hq_red (V : Matrix (Fin d) (Fin d) ℝ) (hVn : ‖V‖ = ‖W_mm‖) (i : Fin n) :
      |((X i *ᵥ (V *ᵥ z i)) ⬝ᵥ
          (softmaxJacobian (attnLogits (X i) W (z i)) *ᵥ (Y i • (X i *ᵥ v)))) -
        ∑ t ∈ Finset.univ.erase (opt i),
          ((X i (opt i) - X i t) ⬝ᵥ (V *ᵥ z i)) * s_i i t * g_i i t| ≤
      2 * Γ * A₀ * (1 - s_i i (opt i)) ^ 2 := by
    have hred := simplex_quad_reduce_shifted hT0 (attnLogits (X i) W (z i))
      (X i *ᵥ (V *ᵥ z i)) (Y i • (X i *ᵥ v)) (opt i)
      (fun t τ ↦ by rw [tokenScore_eq_smul_mulVec, tokenScore_eq_smul_mulVec]; exact hΓ_ge i t τ)
      (fun t ↦ by
        simpa only [logit_diff_eq, A₀, hVn] using
          abs_logit_diff_le_maxTokenDiffNorm hn hT X z V i (opt i) t)
    have hsum_eq : ∑ t ∈ Finset.univ.erase (opt i),
          ((X i *ᵥ (V *ᵥ z i)) (opt i) - (X i *ᵥ (V *ᵥ z i)) t) *
            softmaxVec (attnLogits (X i) W (z i)) t *
            ((Y i • (X i *ᵥ v)) (opt i) - (Y i • (X i *ᵥ v)) t) =
        ∑ t ∈ Finset.univ.erase (opt i),
          ((X i (opt i) - X i t) ⬝ᵥ (V *ᵥ z i)) * s_i i t * g_i i t :=
      Finset.sum_congr rfl fun t _ ↦ by
        rw [logit_diff_eq, tokenScore_eq_smul_mulVec, tokenScore_eq_smul_mulVec, ← attnProbs_def]
    rw [hsum_eq, ← attnProbs_def] at hred; exact hred
  have herr_ctrl (i : Fin n) : 6 * Γ * A₀ * (1 - s_i i (opt i)) ^ 2 ≤ (π / 2) *
      ∑ t ∈ Finset.univ.erase (opt i),
        ((X i (opt i) - X i t) ⬝ᵥ (W_mm *ᵥ z i)) * s_i i t * g_i i t := by
    have htail : 1 - s_i i (opt i) ≤ (T : ℝ) * Real.exp (-R_π * (μ * (1 / ‖W_mm‖))) :=
      (one_sub_attnProbs_le_exp hT0 (X i) W (z i) (opt i)
        (fun t ht ↦ mem_globalSepCone_margin hW hμ hR_pos hWmm_pos i t ht)).trans_eq
        (by congr 2; ring)
    have hlog := exp_neg_le_of_ge_log (mul_pos hμ (div_pos one_pos hWmm_pos))
      (by positivity : (0 : ℝ) < 12 * (T : ℝ) * Γ * A₀) (mul_pos hπ hγ_pos) hR_err
    have h6 : 6 * Γ * A₀ * (1 - s_i i (opt i)) ≤ (π / 2) * γ_gap := by
      linarith only [hlog, mul_le_mul_of_nonneg_left htail (by positivity : (0 : ℝ) ≤ 6 * Γ * A₀)]
    have hsq : 6 * Γ * A₀ * (1 - s_i i (opt i)) ^ 2 ≤ (π / 2) * γ_gap * (1 - s_i i (opt i)) := by
      have := mul_le_mul_of_nonneg_right h6
        (sub_nonneg.mpr (attnProbs_le_one (X i) W (z i) (opt i)))
      linarith only [this]
    have hsum_ge : γ_gap * (1 - s_i i (opt i)) ≤ ∑ t ∈ Finset.univ.erase (opt i),
        ((X i (opt i) - X i t) ⬝ᵥ (W_mm *ᵥ z i)) * s_i i t * g_i i t := by
      rw [one_sub_attnProbs_eq_sum_erase hT0, Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have hne := (Finset.mem_erase.mp ht).1
      have hs_nn := attnProbs_nonneg (X i) W (z i) t
      have := mul_le_mul (mul_le_mul_of_nonneg_right (hsvm.1 i t hne) hs_nn) (hγ_le i t hne)
        hγ_pos.le (mul_nonneg (zero_le_one.trans (hsvm.1 i t hne)) hs_nn)
      linarith only [this]
    exact hsq.trans (by
      linarith only [mul_le_mul_of_nonneg_left hsum_ge (by positivity : (0 : ℝ) ≤ π / 2)])
  let E : ℝ := ∑ i : Fin n, d_i i * (2 * Γ * A₀ * (1 - s_i i (opt i)) ^ 2)
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hc_min.le.trans (hd_lo i)) (by positivity)
  have h1 : ∑ i : Fin n, d_i i * ((X i *ᵥ (W_bar *ᵥ z i)) ⬝ᵥ
        (softmaxJacobian (attnLogits (X i) W (z i)) *ᵥ (Y i • (X i *ᵥ v)))) ≤
      (∑ i : Fin n, d_i i * ∑ t ∈ Finset.univ.erase (opt i),
        ((X i (opt i) - X i t) ⬝ᵥ (W_bar *ᵥ z i)) * s_i i t * g_i i t) + E := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left
        (by linarith only [(abs_le.mp (hq_red W_bar hW_bar_norm i)).2])
        (hc_min.le.trans (hd_lo i))
  have h2 : (1 + π) * ((∑ i : Fin n, d_i i * ∑ t ∈ Finset.univ.erase (opt i),
        ((X i (opt i) - X i t) ⬝ᵥ (W_mm *ᵥ z i)) * s_i i t * g_i i t) - E) ≤
      (1 + π) * ∑ i : Fin n, d_i i * ((X i *ᵥ (W_mm *ᵥ z i)) ⬝ᵥ
        (softmaxJacobian (attnLogits (X i) W (z i)) *ᵥ (Y i • (X i *ᵥ v)))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp (hq_red W_mm rfl i)).1])
        (hc_min.le.trans (hd_lo i))
  have h3 : 3 * E ≤ (π / 2) * ∑ i : Fin n, d_i i * ∑ t ∈ Finset.univ.erase (opt i),
        ((X i (opt i) - X i t) ⬝ᵥ (W_mm *ᵥ z i)) * s_i i t * g_i i t := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      have := mul_le_mul_of_nonneg_left (herr_ctrl i) (hc_min.le.trans (hd_lo i))
      linarith only [this]
  have hE2 : π * E ≤ E := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hπ_le hE_nn
  linarith only [h1, h2, h3, hlin_comp, hE2]

private lemma glocal_corr_scen1 {n T d : ℕ} (hn : 0 < n) (hT : 1 < T)
    {v : Fin d → ℝ} {Y : Fin n → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {z : Fin n → (Fin d → ℝ)} {opt : Fin n → Fin T}
    {W_mm W W_bar : Matrix (Fin d) (Fin d) ℝ} {d_i : Fin n → ℝ} {π : ℝ}
    (hsvm : IsAttSVM X z opt W_mm) (hπ : 0 < π) (hd : ∀ i : Fin n, 0 ≤ d_i i)
    (hg : ∀ (i : Fin n) (t : Fin T), t ≠ opt i →
      0 ≤ tokenScore v (Y i) (X i (opt i)) - tokenScore v (Y i) (X i t))
    (hclose : ‖W_bar - W_mm‖ ≤ π / (2 * maxTokenDiffNorm hn hT X z)) :
    ∑ i : Fin n, d_i i * ∑ t ∈ Finset.univ.erase (opt i),
      ((X i (opt i) - X i t) ⬝ᵥ (W_bar *ᵥ z i)) * attnProbs (X i) W (z i) t *
        (tokenScore v (Y i) (X i (opt i)) - tokenScore v (Y i) (X i t)) ≤
    (1 + π / 2) * ∑ i : Fin n, d_i i * ∑ t ∈ Finset.univ.erase (opt i),
      ((X i (opt i) - X i t) ⬝ᵥ (W_mm *ᵥ z i)) * attnProbs (X i) W (z i) t *
        (tokenScore v (Y i) (X i (opt i)) - tokenScore v (Y i) (X i t)) := by
  have hA_pos : 0 < maxTokenDiffNorm hn hT X z :=
    pos_of_mul_pos_left (lt_of_lt_of_le one_pos (one_le_maxTokenDiffNorm_mul_norm hn hT hsvm))
      (norm_nonneg _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hd i)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  have hne := (Finset.mem_erase.mp ht).1
  have hdiff : |(X i (opt i) - X i t) ⬝ᵥ (W_bar *ᵥ z i) -
      (X i (opt i) - X i t) ⬝ᵥ (W_mm *ᵥ z i)| ≤ π / 2 := by
    rw [show (X i (opt i) - X i t) ⬝ᵥ (W_bar *ᵥ z i) - (X i (opt i) - X i t) ⬝ᵥ (W_mm *ᵥ z i) =
      (X i (opt i) - X i t) ⬝ᵥ ((W_bar - W_mm) *ᵥ z i) by
        simp only [Matrix.sub_mulVec, dotProduct_sub]]
    calc |(X i (opt i) - X i t) ⬝ᵥ ((W_bar - W_mm) *ᵥ z i)|
        ≤ maxTokenDiffNorm hn hT X z * ‖W_bar - W_mm‖ :=
          abs_logit_diff_le_maxTokenDiffNorm hn hT X z _ i _ t
      _ ≤ maxTokenDiffNorm hn hT X z * (π / (2 * maxTokenDiffNorm hn hT X z)) :=
          mul_le_mul_of_nonneg_left hclose hA_pos.le
      _ = π / 2 := by field_simp [hA_pos.ne']
  have hle_t : (X i (opt i) - X i t) ⬝ᵥ (W_bar *ᵥ z i) ≤
      (1 + π / 2) * ((X i (opt i) - X i t) ⬝ᵥ (W_mm *ᵥ z i)) := by
    have hmul := mul_le_mul_of_nonneg_left (hsvm.1 i t hne) (by positivity : (0 : ℝ) ≤ π / 2)
    linarith only [(abs_le.mp hdiff).2, hmul]
  have hsg_nn : 0 ≤ attnProbs (X i) W (z i) t *
      (tokenScore v (Y i) (X i (opt i)) - tokenScore v (Y i) (X i t)) :=
    mul_nonneg (attnProbs_nonneg _ _ _ t) (hg i t hne)
  rw [mul_assoc, mul_assoc]
  exact (mul_le_mul_of_nonneg_right hle_t hsg_nn).trans_eq (by ring)

private lemma glocal_corr_scen2 {n T d : ℕ} (hT0 : 0 < T)
    {v : Fin d → ℝ} {Y : Fin n → ℝ} {X : Fin n → Matrix (Fin T) (Fin d) ℝ}
    {z : Fin n → (Fin d → ℝ)} {opt : Fin n → Fin T}
    {W_mm W W_bar : Matrix (Fin d) (Fin d) ℝ} {d_i : Fin n → ℝ}
    {R_bar A₀ Γ γ_gap c_min c_max π ν : ℝ} (hsvm : IsAttSVM X z opt W_mm)
    (hW : W = R_bar • W_bar) (hR_bar : 0 < R_bar) (hA₀ : 0 < A₀) (hΓ : 0 < Γ)
    (hγ : 0 < γ_gap) (hc_min : 0 < c_min) (hc_max : 0 < c_max)
    (hπ : 0 < π) (hν : 0 < ν) (hν_le : ν ≤ 1 / 4)
    (hd : ∀ i : Fin n, c_min ≤ d_i i ∧ d_i i ≤ c_max)
    (hmax : ∀ (i : Fin n) (t : Fin T), 0 ≤ (X i (opt i) - X i t) ⬝ᵥ (W *ᵥ z i))
    (hΔ : ∀ (i : Fin n) (t : Fin T), |(X i (opt i) - X i t) ⬝ᵥ (W_bar *ᵥ z i)| ≤ A₀)
    (hg : ∀ (i : Fin n) (t : Fin T), t ≠ opt i →
      γ_gap ≤ tokenScore v (Y i) (X i (opt i)) - tokenScore v (Y i) (X i t) ∧
      tokenScore v (Y i) (X i (opt i)) - tokenScore v (Y i) (X i t) ≤ Γ)
    (hgap : ∃ (i₀ : Fin n) (τ₀ : Fin T), τ₀ ≠ opt i₀ ∧
      (X i₀ (opt i₀) - X i₀ τ₀) ⬝ᵥ (W_bar *ᵥ z i₀) ≤ 1 - 2 * ν)
    (hfar : (A₀ * Γ * (T : ℝ) / γ_gap) * Real.exp (-R_bar * ν) ≤ π / 4)
    (hbal : (4 * (n : ℝ) * c_max * (T : ℝ) ^ 2 * A₀ * Γ) *
      Real.exp (-R_bar * (2 * ν + π / 2)) ≤ c_min * π * γ_gap) :
    ∑ i : Fin n, d_i i * ∑ t ∈ Finset.univ.erase (opt i),
      ((X i (opt i) - X i t) ⬝ᵥ (W_bar *ᵥ z i)) * attnProbs (X i) W (z i) t *
        (tokenScore v (Y i) (X i (opt i)) - tokenScore v (Y i) (X i t)) ≤
    (1 + π / 2) * ∑ i : Fin n, d_i i * ∑ t ∈ Finset.univ.erase (opt i),
      ((X i (opt i) - X i t) ⬝ᵥ (W_mm *ᵥ z i)) * attnProbs (X i) W (z i) t *
        (tokenScore v (Y i) (X i (opt i)) - tokenScore v (Y i) (X i t)) := by
  classical
  let g_i : Fin n → Fin T → ℝ := fun i t ↦
    tokenScore v (Y i) (X i (opt i)) - tokenScore v (Y i) (X i t)
  let I_set : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
    ∃ τ : Fin T, τ ≠ opt i ∧ (X i (opt i) - X i τ) ⬝ᵥ (W_bar *ᵥ z i) ≤ 1 - 2 * ν
  have hI_ne : I_set.Nonempty := by
    obtain ⟨i₀, τ₀, hτ₀, hle⟩ := hgap
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, τ₀, hτ₀, hle⟩⟩
  let B_in : ℝ := c_min * (π / 4) * (γ_gap / (T : ℝ)) * Real.exp (-R_bar * (1 - 2 * ν))
  let B_out : ℝ := (n : ℝ) * c_max * (T : ℝ) * A₀ * Γ * Real.exp (-R_bar * (1 + π / 2))
  have hB_in_nn : 0 ≤ B_in := by positivity
  let term : Fin n → ℝ := fun i ↦ d_i i * ∑ t ∈ Finset.univ.erase (opt i),
    ((X i (opt i) - X i t) ⬝ᵥ (W_bar *ᵥ z i) - (1 + π / 2)) * attnProbs (X i) W (z i) t * g_i i t
  have hI_term (i : Fin n) (hi : i ∈ I_set) : term i ≤ -B_in := by
    obtain ⟨τ, hτ_ne, hτ_le⟩ := (Finset.mem_filter.mp hi).2
    have hbi := glocal_corr_in_bound hT0 (X i) W W_bar (z i) (opt i) τ (g_i i) hW hR_bar hA₀ hΓ
      hγ hπ hν hν_le hτ_ne hτ_le (hmax i) (hΔ i) (hg i) hfar
    have h1 := mul_le_mul_of_nonneg_left hbi (hc_min.le.trans (hd i).1)
    have hneg : -(π / 4) * (γ_gap / (T : ℝ)) * Real.exp (-R_bar * (1 - 2 * ν)) ≤ 0 := by
      have : 0 ≤ (π / 4) * (γ_gap / (T : ℝ)) * Real.exp (-R_bar * (1 - 2 * ν)) := by positivity
      linarith
    have h2 := mul_le_mul_of_nonpos_right (hd i).1 hneg
    have h3 : c_min * (-(π / 4) * (γ_gap / (T : ℝ)) * Real.exp (-R_bar * (1 - 2 * ν))) = -B_in :=
      by simp only [B_in]; ring
    exact h1.trans (h2.trans_eq h3)
  have hI_sum : ∑ i ∈ I_set, term i ≤ -B_in := by
    obtain ⟨i₀, hi₀⟩ := hI_ne
    rw [← Finset.add_sum_erase _ _ hi₀]
    have hrest : ∑ i ∈ I_set.erase i₀, term i ≤ 0 :=
      Finset.sum_nonpos fun i hi ↦ (hI_term i (Finset.mem_of_mem_erase hi)).trans (by linarith)
    linarith only [hI_term i₀ hi₀, hrest]
  have hO_sum : ∑ i ∈ Finset.univ \ I_set, term i ≤ B_out := by
    have hsum : ∑ i ∈ Finset.univ \ I_set, term i ≤
        ∑ _i ∈ Finset.univ \ I_set, c_max * ((T : ℝ) * A₀ * Γ * Real.exp (-R_bar * (1 + π / 2))) :=
      Finset.sum_le_sum fun i _ ↦
        (mul_le_mul_of_nonneg_left (glocal_corr_out_bound (X i) W W_bar (z i) (opt i) (g_i i) hW
          hR_bar hA₀ hΓ hπ (hΔ i) (fun t ht ↦ ⟨hγ.le.trans (hg i t ht).1, (hg i t ht).2⟩))
          (hc_min.le.trans (hd i).1)).trans (mul_le_mul_of_nonneg_right (hd i).2 (by positivity))
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum
    have hc : ((Finset.univ \ I_set).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have hcard := mul_le_mul_of_nonneg_right hc
      (by positivity : 0 ≤ c_max * ((T : ℝ) * A₀ * Γ * Real.exp (-R_bar * (1 + π / 2))))
    exact hsum.trans (hcard.trans_eq (by simp only [B_out]; ring))
  have hbal_le : B_out ≤ B_in := by
    have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT0
    have h2 : (n : ℝ) * c_max * (T : ℝ) * A₀ * Γ * Real.exp (-R_bar * (2 * ν + π / 2)) ≤
        c_min * (π / 4) * (γ_gap / (T : ℝ)) := by
      rw [show c_min * (π / 4) * (γ_gap / (T : ℝ)) = (c_min * π * γ_gap) / (4 * (T : ℝ)) by ring,
        le_div_iff₀ (by positivity)]
      exact hbal.trans_eq' (by ring)
    have hfac : Real.exp (-R_bar * (1 + π / 2)) =
        Real.exp (-R_bar * (1 - 2 * ν)) * Real.exp (-R_bar * (2 * ν + π / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-R_bar * (1 - 2 * ν))).le
    simp only [B_out, B_in]
    rw [hfac]; linarith only [h3]
  have htot : ∑ i : Fin n, term i ≤ 0 := by
    rw [← Finset.union_sdiff_of_subset (Finset.subset_univ I_set),
      Finset.sum_union Finset.disjoint_sdiff]
    linarith only [hI_sum, hO_sum, hbal_le]
  have hrew : ∑ i : Fin n, term i =
      (∑ i : Fin n, d_i i * ∑ t ∈ Finset.univ.erase (opt i),
        ((X i (opt i) - X i t) ⬝ᵥ (W_bar *ᵥ z i)) * attnProbs (X i) W (z i) t * g_i i t) -
      (1 + π / 2) * ∑ i : Fin n, d_i i * ∑ t ∈ Finset.univ.erase (opt i),
        attnProbs (X i) W (z i) t * g_i i t := by
    simp only [term]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_left_comm, ← mul_sub]
    refine congrArg (d_i i * ·) ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmm_ge : (1 + π / 2) * ∑ i : Fin n, d_i i * ∑ t ∈ Finset.univ.erase (opt i),
        attnProbs (X i) W (z i) t * g_i i t ≤
      (1 + π / 2) * ∑ i : Fin n, d_i i * ∑ t ∈ Finset.univ.erase (opt i),
        ((X i (opt i) - X i t) ⬝ᵥ (W_mm *ᵥ z i)) * attnProbs (X i) W (z i) t * g_i i t :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦ by
        have hne := (Finset.mem_erase.mp ht).1
        have hsg : 0 ≤ attnProbs (X i) W (z i) t * g_i i t :=
          mul_nonneg (attnProbs_nonneg _ _ _ t) (hγ.le.trans (hg i t hne).1)
        rw [mul_assoc]; exact le_mul_of_one_le_left hsg (hsvm.1 i t hne))
        (hc_min.le.trans (hd i).1)) (by positivity)
  linarith only [htot, hrew, hmm_ge]

/-- In the global separating cone `globalSepCone X z opt W_mm μ R_π`, the negative gradient becomes
asymptotically at least as correlated with the SVM direction `W_mm / ‖W_mm‖` as with `W / ‖W‖`. -/
theorem lem_glocal_corr {n T d : ℕ} (hn : 0 < n) (hT : 1 < T) {ℓ : ℝ → ℝ}
    (hℓ : LossAssumption ℓ) {v : Fin d → ℝ} {Y : Fin n → ℝ}
    {X : Fin n → Matrix (Fin T) (Fin d) ℝ} {z : Fin n → (Fin d → ℝ)} {opt : Fin n → Fin T}
    (hopt : ∀ i : Fin n, IsUniqueOptimalToken (fun t ↦ tokenScore v (Y i) (X i t)) (opt i))
    {W_mm : Matrix (Fin d) (Fin d) ℝ} (hsvm : IsAttSVM X z opt W_mm) :
    ∀ μ > 0, ∀ R_min > 0, ∀ π > 0, ∃ R_π ≥ R_min,
      ∀ W ∈ globalSepCone X z opt W_mm μ R_π,
        (1 + π) * ⟪gradient (empRiskW ℓ v Y X z) W, ‖W_mm‖⁻¹ • W_mm⟫_ℝ ≤
          ⟪gradient (empRiskW ℓ v Y X z) W, ‖W‖⁻¹ • W⟫_ℝ := by
  intro μ hμ R_min hR_min π_raw hπ_raw
  by_cases hμ_le : μ ≤ 1
  · have hT0 : 0 < T := Nat.zero_lt_of_lt hT
    have hWmm_pos : 0 < ‖W_mm‖ := hsvm.1.norm_pos hn hT
    let Θ : ℝ := 1 / ‖W_mm‖
    have hΘ_pos : 0 < Θ := div_pos one_pos hWmm_pos
    let A_bar : ℝ := maxTokenDiffNorm hn hT X z
    have hA_bar_pos : 0 < A_bar :=
      pos_of_mul_pos_left (lt_of_lt_of_le one_pos (one_le_maxTokenDiffNorm_mul_norm hn hT hsvm))
        hWmm_pos.le
    let A₀ : ℝ := A_bar * ‖W_mm‖
    have hA₀_pos : 0 < A₀ := mul_pos hA_bar_pos hWmm_pos
    obtain ⟨γ_gap, Γ, hγ_gap_pos, hγ_le_Γ, hγ_gap_le, hΓ_ge⟩ := exists_score_gap_bounds hn hT hopt
    have hΓ_pos : 0 < Γ := hγ_gap_pos.trans_le hγ_le_Γ
    obtain ⟨c_min, c_max, hc_min_pos, hc_le, hc_bounds⟩ := exists_neg_deriv_bounds hℓ v Y X z
    have hc_max_pos : 0 < c_max := hc_min_pos.trans_le hc_le
    obtain ⟨_, _, _, _, hcond⟩ := lem_glocal_cond hn hT hℓ hopt hsvm
    obtain ⟨R_μ, _, hR_μ⟩ := hcond μ hμ
    let π : ℝ := min π_raw 1
    have hπ_pos : 0 < π := lt_min hπ_raw one_pos
    have hπ_le_one : π ≤ 1 := min_le_right _ _
    have hπ_le_raw : π ≤ π_raw := min_le_left _ _
    let ε : ℝ := π / (2 * A_bar)
    obtain ⟨ν, hν_pos, hν_le, hν_spec⟩ :=
      exists_gap_on_sphere_away_from_svm hn hT hsvm (div_pos hπ_pos (by positivity) : 0 < ε)
    let R_err : ℝ := (1 / (μ * Θ)) * Real.log (12 * (T : ℝ) * Γ * A₀ / (π * γ_gap))
    let R_far : ℝ := (1 / (ν * Θ)) * Real.log (4 * A₀ * Γ * (T : ℝ) / (γ_gap * π))
    let R_bal : ℝ := (1 / ((2 * ν + π / 2) * Θ)) *
      Real.log (4 * (n : ℝ) * c_max * (T : ℝ) ^ 2 * A₀ * Γ / (c_min * π * γ_gap))
    let R_π : ℝ := max (max R_min R_μ) (max R_err (max R_far R_bal))
    have hR_ge_min : R_min ≤ R_π := (le_max_left _ _).trans (le_max_left _ _)
    have hR_pos : 0 < R_π := hR_min.trans_le hR_ge_min
    have hR_ge_μ : R_μ ≤ R_π := (le_max_right _ _).trans (le_max_left _ _)
    have hR_ge_err : R_err ≤ R_π := (le_max_left _ _).trans (le_max_right _ _)
    have hR_ge_far : R_far ≤ R_π :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hR_ge_bal : R_bal ≤ R_π :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    refine ⟨R_π, hR_ge_min, fun W hW ↦ ?_⟩
    have hW_pos : 0 < ‖W‖ := norm_pos_iff.mpr hW.1.1
    have hneg_mm : ⟪gradient (empRiskW ℓ v Y X z) W, ‖W_mm‖⁻¹ • W_mm⟫_ℝ ≤ 0 := by
      have hV := (hR_μ W ⟨hW.1, hR_ge_μ.trans hW.2⟩).2.2 W_mm
        (self_mem_globalSepSphere_of_le_one hn hT hsvm hμ_le) rfl
      rw [frobenius_inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hWmm_pos.le)
        (by linarith only [hV.1, hV.2.2.1])
    suffices hπ_ineq : (1 + π) * ⟪gradient (empRiskW ℓ v Y X z) W, ‖W_mm‖⁻¹ • W_mm⟫_ℝ ≤
        ⟪gradient (empRiskW ℓ v Y X z) W, ‖W‖⁻¹ • W⟫_ℝ by
      exact (mul_le_mul_of_nonpos_right (by linarith only [hπ_le_raw]) hneg_mm).trans hπ_ineq
    let W_bar : Matrix (Fin d) (Fin d) ℝ := (‖W_mm‖ / ‖W‖) • W
    have hW_bar_norm : ‖W_bar‖ = ‖W_mm‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hWmm_pos.le hW_pos.le),
        div_mul_cancel₀ _ hW_pos.ne']
    have hW_bar_unit : ‖W‖⁻¹ • W = ‖W_mm‖⁻¹ • W_bar := by
      simp only [W_bar, smul_smul]; congr 1; field_simp [hWmm_pos.ne', hW_pos.ne']
    rw [hW_bar_unit, frobenius_inner_smul_right, frobenius_inner_smul_right]
    suffices hscaled : -⟪gradient (empRiskW ℓ v Y X z) W, W_bar⟫_ℝ ≤
        (1 + π) * (-⟪gradient (empRiskW ℓ v Y X z) W, W_mm⟫_ℝ) by
      linarith only [mul_le_mul_of_nonneg_left hscaled (inv_nonneg.mpr hWmm_pos.le)]
    refine glocal_corr_quad_step hn hT hℓ hsvm hμ hR_pos hπ_pos hπ_le_one hγ_gap_pos hΓ_pos
      hc_min_pos hW hW_bar_norm hγ_gap_le hΓ_ge (fun i ↦ (hc_bounds i W).1) hR_ge_err ?_
    by_cases hclose : ‖W_bar - W_mm‖ ≤ ε
    · exact glocal_corr_scen1 hn hT hsvm hπ_pos (fun i ↦ hc_min_pos.le.trans (hc_bounds i W).1)
        (fun i t ht ↦ hγ_gap_pos.le.trans (hγ_gap_le i t ht)) hclose
    · push Not at hclose
      let R_bar : ℝ := ‖W‖ / ‖W_mm‖
      have hR_bar_ge : R_π * Θ ≤ R_bar := by
        simpa only [R_bar, Θ, div_eq_mul_inv, one_mul] using
          div_le_div_of_nonneg_right hW.2 hWmm_pos.le
      have hW_eq_scale : W = R_bar • W_bar := by
        simp only [R_bar, W_bar, smul_smul]
        rw [div_mul_div_cancel₀ hWmm_pos.ne', div_self hW_pos.ne', one_smul]
      have hfar_exp : (A₀ * Γ * (T : ℝ) / γ_gap) * Real.exp (-R_bar * ν) ≤ π / 4 := by
        have hlog := exp_neg_le_of_ge_log (mul_pos hν_pos hΘ_pos)
          (by positivity : (0 : ℝ) < 4 * A₀ * Γ * (T : ℝ)) (mul_pos hγ_gap_pos hπ_pos) hR_ge_far
        have hexp : -R_bar * ν ≤ -R_π * (ν * Θ) := by
          linarith only [mul_le_mul_of_nonneg_right hR_bar_ge hν_pos.le]
        have h1 := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
          (by positivity : (0 : ℝ) ≤ 4 * A₀ * Γ * (T : ℝ))).trans hlog
        rw [div_mul_eq_mul_div, div_le_iff₀ hγ_gap_pos]; linarith only [h1]
      have hbal_exp : (4 * (n : ℝ) * c_max * (T : ℝ) ^ 2 * A₀ * Γ) *
          Real.exp (-R_bar * (2 * ν + π / 2)) ≤ c_min * π * γ_gap := by
        have hlog := exp_neg_le_of_ge_log (mul_pos (by positivity : 0 < 2 * ν + π / 2) hΘ_pos)
          (by positivity : (0 : ℝ) < 4 * (n : ℝ) * c_max * (T : ℝ) ^ 2 * A₀ * Γ)
          (by positivity) hR_ge_bal
        have hexp : -R_bar * (2 * ν + π / 2) ≤ -R_π * ((2 * ν + π / 2) * Θ) := by
          have := mul_le_mul_of_nonneg_right hR_bar_ge (by positivity : (0 : ℝ) ≤ 2 * ν + π / 2)
          linarith only [this]
        exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)).trans hlog
      exact glocal_corr_scen2 hT0 (v := v) (Y := Y) (X := X) (z := z) (opt := opt) hsvm
        hW_eq_scale (div_pos hW_pos hWmm_pos) hA₀_pos hΓ_pos hγ_gap_pos hc_min_pos hc_max_pos
        hπ_pos hν_pos hν_le (fun i ↦ hc_bounds i W)
        (fun i t ↦ by
          by_cases ht : t = opt i
          · subst ht; simp
          · exact (by positivity : (0 : ℝ) ≤ R_π * μ * (1 / ‖W_mm‖)).trans
              (mem_globalSepCone_margin hW hμ hR_pos hWmm_pos i t ht))
        (fun i t ↦ by
          simpa only [A₀, A_bar, hW_bar_norm] using
            abs_logit_diff_le_maxTokenDiffNorm hn hT X z W_bar i (opt i) t)
        (fun i t ht ↦ ⟨hγ_gap_le i t ht, (le_abs_self _).trans (hΓ_ge i (opt i) t)⟩)
        (hν_spec W_bar hW_bar_norm hclose.le) hfar_exp hbal_exp
  · exact ⟨R_min, le_rfl, fun W hW ↦
      (hμ_le (le_one_of_mem_globalSepSphere hn hT hsvm hμ hW.1)).elim⟩

end GlobalCorrelation

end Papers.arxiv_2308_16898
