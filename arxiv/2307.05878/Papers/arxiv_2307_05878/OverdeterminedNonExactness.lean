module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kryzhniy,
   "Exponential relaxation data analysis by parametrized regularization of
   severely ill-posed Fredholm integral equations of the first kind",
   arXiv:2307.05878 (v3), https://arxiv.org/abs/2307.05878v3.
   Original paper copyright (c) 2023 Vladimir V. Kryzhniy, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or licensor is implied.
   See README.md. -/

public import Papers.arxiv_2307_05878.ParametrizedRegularization

import Mathlib.LinearAlgebra.Vandermonde

/-!
# Overdetermined Nonzero-Data Non-Exactness of Agreeing Tikhonov Reconstructions

Full-column-rank overdetermined ($m = n + 1 > n$) kernel injectivity for parametrized Laplace
and NMR relaxation matrices via Vandermonde determinants, together with nonzero-data ($g \ne 0$)
overdetermined non-exactness theorems showing that exact equality $f_r^{(I)} = f_r^{(L)} \ne 0$ or
arbitrarily small discrepancy $\|f_r^{(I)} - f_r^{(L)}\|_2^2 < \varepsilon$ does not imply
proximity to the exact solution $f_{\mathrm{exact}}$ (Section 4 of Vladimir V. Kryzhniy,
*Exponential relaxation data analysis by parametrized regularization of severely ill-posed Fredholm
integral equations of the first kind*, `arXiv:2307.05878v3`, lines 209--211).

## Main declarations

* `ker_paramNmrMatrix_succ_eq_bot`, `ker_paramLaplaceMatrix_succ_eq_bot`: full column rank
  ($\ker K = \{0\}$) for overdetermined $(n + 1) \times n$ NMR and Laplace matrices at
  $s_i = i + 1$.
* `exists_overdetermined_nmr_equal_regularized_far_from_exact`: overdetermined $4 \times 3$ NMR
  theorem with $\ker K = \{0\}$, $g = K f_{\mathrm{exact}} \ne 0$, exact equality
  $f_r^{(I)} = f_r^{(L)} \ne 0$, and $\|f_r^{(I)} - f_{\mathrm{exact}}\|_2^2 > M$.
* `exists_close_regularized_far_from_exact_of_ker_eq_bot`: general injective-operator theorem on
  any fixed grid $(t_{\mathrm{min}}, t_{\mathrm{max}})$ ($n \ge 3$) showing $\alpha > 0$ and
  $f_{\mathrm{exact}}$ exist with $g = K f_{\mathrm{exact}} \ne 0$,
  $\|f_r^{(I)} - f_r^{(L)}\|_2^2 < \varepsilon$, and both $\|f_r^{(I)} - f_{\mathrm{exact}}\|_2^2,
  \|f_r^{(L)} - f_{\mathrm{exact}}\|_2^2 > M$.
* `exists_overdetermined_nmr_close_regularized_far_from_exact`: overdetermined $(n + 1) \times n$
  NMR instantiation for any $n \ge 3$ and fixed $0 < t_{\mathrm{min}} < t_{\mathrm{max}}$.

## Source correspondence

* Section 4 (`kryzhniy_ArXiv_v3.tex`, lines 209--211):
  `ker_paramNmrMatrix_succ_eq_bot`, `ker_paramLaplaceMatrix_succ_eq_bot`,
  `exists_overdetermined_nmr_equal_regularized_far_from_exact`,
  `exists_close_regularized_far_from_exact_of_ker_eq_bot`,
  `exists_overdetermined_nmr_close_regularized_far_from_exact`.
-/

public section

open Filter Matrix MeasureTheory PaperLib Set
open scoped Topology

namespace Papers.arxiv_2307_05878

private lemma ker_eq_bot_of_vandermonde_rows {m n : ℕ} (hmn : n ≤ m)
    (K : Matrix (Fin m) (Fin n) ℝ) (v d : Fin n → ℝ) (hv : Function.Injective v)
    (hd : ∀ j : Fin n, d j ≠ 0)
    (hK : ∀ (i : Fin n) (j : Fin n),
      K ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ j = d j * (v j) ^ i.1) :
    LinearMap.ker K.mulVecLin = ⊥ := by
  rw [LinearMap.ker_eq_bot]
  intro x y hxy
  have hxy' : K *ᵥ x = K *ᵥ y := hxy
  have hdiff : K *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy', sub_self]
  let z : Fin n → ℝ := fun j ↦ d j * (x j - y j)
  have hvand : (Matrix.vandermonde v)ᵀ *ᵥ z = 0 := by
    ext i
    have hrow := congrFun hdiff ⟨i.1, lt_of_lt_of_le i.2 hmn⟩
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← hrow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.transpose_apply, Matrix.vandermonde_apply, hK i j]
    simp only [z, Pi.sub_apply]; ring
  have hdet : ((Matrix.vandermonde v)ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦
      Finset.prod_ne_zero_iff.mpr fun i hij ↦
        sub_ne_zero.mpr (hv.ne (Finset.mem_Ioi.mp hij).ne')
  have hz0 : z = 0 := by
    rw [← Matrix.one_mulVec z, ← Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      ← Matrix.mulVec_mulVec, hvand, Matrix.mulVec_zero]
  ext j
  have hzj := congrFun hz0 j
  simp only [z, Pi.zero_apply] at hzj
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzj).resolve_left (hd j))

private lemma eq_zero_of_ker_eq_bot {m n : Type*} [Fintype n] {K : Matrix m n ℝ}
    (hker : LinearMap.ker K.mulVecLin = ⊥) {x : n → ℝ} (hx : K *ᵥ x = 0) : x = 0 :=
  (LinearMap.ker_eq_bot.mp hker) (by simpa only [Matrix.mulVecLin_apply, map_zero] using hx)

/-- **Full column rank of the overdetermined $(n + 1) \times n$ NMR matrix** at
$s_i = i + 1$ for every $0 < t_{\mathrm{min}} < t_{\mathrm{max}}$. -/
theorem ker_paramNmrMatrix_succ_eq_bot (n : ℕ) {tMin tMax : ℝ} (htMin : 0 < tMin)
    (htMax : tMin < tMax) :
    LinearMap.ker
      (paramNmrMatrix (fun i : Fin (n + 1) ↦ (i : ℝ) + 1) n tMin tMax).mulVecLin = ⊥ := by
  let v : Fin n → ℝ := fun j ↦ Real.exp (-1 / semilogNode n tMin tMax j)
  have hv : Function.Injective v := fun a b hab ↦ by
    have hinv : -1 / semilogNode n tMin tMax a = -1 / semilogNode n tMin tMax b :=
      Real.exp_injective hab
    have ha := (semilogNode_pos htMin htMax a).ne'
    have hb := (semilogNode_pos htMin htMax b).ne'
    have heq : semilogNode n tMin tMax a = semilogNode n tMin tMax b := by
      have := congrArg (fun u ↦ -u⁻¹) hinv
      simpa [neg_div, div_eq_mul_inv] using this
    exact injective_semilogNode htMin htMax heq
  refine ker_eq_bot_of_vandermonde_rows (Nat.le_succ n) _ v
    (fun j ↦ semilogWeight n tMin tMax j * v j) hv
    (fun j ↦ mul_ne_zero (semilogWeight_pos htMin htMax j).ne' (Real.exp_pos _).ne')
    fun i j ↦ ?_
  simp only [paramNmrMatrix_apply, v, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- **Full column rank of the overdetermined $(n + 1) \times n$ Laplace matrix** at
$s_i = i + 1$ for every $0 < t_{\mathrm{min}} < t_{\mathrm{max}}$. -/
theorem ker_paramLaplaceMatrix_succ_eq_bot (n : ℕ) {tMin tMax : ℝ} (htMin : 0 < tMin)
    (htMax : tMin < tMax) :
    LinearMap.ker
      (paramLaplaceMatrix (fun i : Fin (n + 1) ↦ (i : ℝ) + 1) n tMin tMax).mulVecLin = ⊥ := by
  let v : Fin n → ℝ := fun j ↦ Real.exp (-semilogNode n tMin tMax j)
  have hv : Function.Injective v := fun a b hab ↦
    injective_semilogNode htMin htMax (neg_injective (Real.exp_injective hab))
  refine ker_eq_bot_of_vandermonde_rows (Nat.le_succ n) _ v
    (fun j ↦ semilogWeight n tMin tMax j * v j) hv
    (fun j ↦ mul_ne_zero (semilogWeight_pos htMin htMax j).ne' (Real.exp_pos _).ne')
    fun i j ↦ ?_
  simp only [paramLaplaceMatrix_apply, v, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
  congr 2; ring

private lemma isUnit_transpose_mul_self_of_ker_eq_bot {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {K : Matrix m n ℝ} (hker : LinearMap.ker K.mulVecLin = ⊥) :
    IsUnit (Kᵀ * K) := by
  have hjoint : Matrix.HasJointTrivialKernel K (0 : Matrix (Fin 0) n ℝ) := by
    rw [Matrix.hasJointTrivialKernel_iff]; intro x hKx _
    exact eq_zero_of_ker_eq_bot hker hKx
  simpa only [Matrix.transpose_zero, Matrix.zero_mul, smul_zero, add_zero] using
    Matrix.isUnit_transpose_mul_self_add_smul hjoint zero_lt_one

/-- **Overdetermined nonzero-data non-exactness of exact equality $f_r^{(I)} = f_r^{(L)}$**:
on the overdetermined $4 \times 3$ NMR matrix `K = paramNmrMatrix ![1, 2, 3, 4] 3 (c * tMin)
(c * tMax)` (with full column rank $\ker K = \{0\}$), for every $\alpha > 0$, $M > 0$, and
$0 < t_{\mathrm{min}} < t_{\mathrm{max}}$, there exist a positive scale $c > 0$ and
$f_{\mathrm{exact}}$ with nonzero data $g = K f_{\mathrm{exact}} \ne 0$ such that $f_r^{(I)}$
and $f_r^{(L)}$ are nonzero, uniquely minimize their Tikhonov objectives, satisfy
$f_r^{(I)} = f_r^{(L)}$, and violate $\|f_r^{(I)} - f_{\mathrm{exact}}\|_2^2 > M$. -/
theorem exists_overdetermined_nmr_equal_regularized_far_from_exact {α M tMin tMax : ℝ}
    (hα : 0 < α) (hM : 0 < M) (htMin : 0 < tMin) (htMax : tMin < tMax) :
    let s : Fin 4 → ℝ := ![1, 2, 3, 4]
    ∃ c > 0, let tMin' := c * tMin; let tMax' := c * tMax
      let K := paramNmrMatrix s 3 tMin' tMax'
      LinearMap.ker K.mulVecLin = ⊥ ∧
      ∃ fExact : Fin 3 → ℝ, let g := K *ᵥ fExact
        g ≠ 0 ∧ paramTikhonovIdSol K g α ≠ 0 ∧
          IsMinOn (fun x : Fin 3 → ℝ ↦ Matrix.vecL2NormSq (K *ᵥ x - g) +
              α * Matrix.vecL2NormSq x) Set.univ (paramTikhonovIdSol K g α) ∧
          IsMinOn (fun x : Fin 3 → ℝ ↦ Matrix.vecL2NormSq (K *ᵥ x - g) +
              α * Matrix.vecL2NormSq (semilogSecondDiff 3 tMin' tMax' *ᵥ x))
            Set.univ (paramTikhonovL2Sol K g α tMin' tMax') ∧
          paramTikhonovIdSol K g α = paramTikhonovL2Sol K g α tMin' tMax' ∧
          M < Matrix.vecL2NormSq (paramTikhonovIdSol K g α - fExact) := by
  intro s
  let r : Fin 3 → ℝ := fun j ↦ semilogSecondDiff 3 tMin tMax 0 j
  have hr_ne : r ≠ 0 := fun hr0 ↦ by
    have hq := secondDivDiffMatrix_mulVec_quadratic (strictMono_semilogNode htMin htMax)
      0 0 1 (0 : Fin (3 - 2))
    rw [← semilogSecondDiff_def] at hq
    have hzero : (semilogSecondDiff 3 tMin tMax *ᵥ fun j : Fin 3 ↦
        0 + 0 * semilogNode 3 tMin tMax j + 1 * (semilogNode 3 tMin tMax j) ^ 2) 0 = 0 := by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun j _ ↦ by
        have hrj : semilogSecondDiff 3 tMin tMax 0 j = 0 := congrFun hr0 j
        rw [hrj, zero_mul]
    rw [hzero] at hq; norm_num at hq
  have hr_norm_pos : 0 < Matrix.vecL2NormSq r := Matrix.vecL2NormSq_pos_iff.mpr hr_ne
  let c : ℝ := Real.sqrt (Real.sqrt (Matrix.vecL2NormSq r))
  have hc : 0 < c := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hr_norm_pos)
  let tMin' := c * tMin; let tMax' := c * tMax
  have htMin' : 0 < tMin' := mul_pos hc htMin
  have htMax' : tMin' < tMax' := mul_lt_mul_of_pos_left htMax hc
  have hs_eq : s = fun i : Fin 4 ↦ (i : ℝ) + 1 := by
    ext i; fin_cases i <;> norm_num [s]
  let K := paramNmrMatrix s 3 tMin' tMax'
  have hkerK : LinearMap.ker K.mulVecLin = ⊥ := by
    simpa only [K, hs_eq] using ker_paramNmrMatrix_succ_eq_bot 3 htMin' htMax'
  have hK_unit : IsUnit (Kᵀ * K) := isUnit_transpose_mul_self_of_ker_eq_bot hkerK
  have hK_det : IsUnit (Kᵀ * K).det := (Matrix.isUnit_iff_isUnit_det _).mp hK_unit
  let L₂ := semilogSecondDiff 3 tMin' tMax'
  let r' : Fin 3 → ℝ := fun j ↦ L₂ 0 j
  have hr'_eq : r' = (c⁻¹ ^ 2) • r := by
    ext j
    dsimp only [r', L₂, r, Pi.smul_apply, smul_eq_mul]
    rw [semilogSecondDiff_mul_left 3 tMin tMax hc, Matrix.smul_apply, smul_eq_mul]
  have hc4 : c ^ 4 = Matrix.vecL2NormSq r := by
    calc c ^ 4 = ((c ^ 2) ^ 2) := by ring
      _ = (Real.sqrt (Matrix.vecL2NormSq r)) ^ 2 := by
            rw [show c ^ 2 = Real.sqrt (Matrix.vecL2NormSq r) from
              Real.sq_sqrt (Real.sqrt_nonneg _)]
      _ = Matrix.vecL2NormSq r := Real.sq_sqrt hr_norm_pos.le
  have hr'_norm : Matrix.vecL2NormSq r' = 1 := by
    rw [hr'_eq, Matrix.vecL2NormSq_smul, show (c⁻¹ ^ 2) ^ 2 = (c ^ 4)⁻¹ by ring, hc4,
      inv_mul_cancel₀ hr_norm_pos.ne']
  have hr'_ne : r' ≠ 0 := Matrix.vecL2NormSq_pos_iff.mp (hr'_norm ▸ zero_lt_one)
  have hL2_eig : (L₂ᵀ * L₂) *ᵥ r' = r' := by
    ext j
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    have hdot : (L₂ *ᵥ r') 0 = 1 := by
      rw [Matrix.mulVec, ← Matrix.vecL2NormSq_eq_dotProduct]
      exact hr'_norm
    rw [hdot, Matrix.transpose_apply, mul_one]
  let w : Fin 3 → ℝ := (Kᵀ * K)⁻¹ *ᵥ r'
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have := congrArg (fun u ↦ (Kᵀ * K) *ᵥ u) hw0
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hK_det, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
    exact hr'_ne this
  have hw_norm_pos : 0 < Matrix.vecL2NormSq w := Matrix.vecL2NormSq_pos_iff.mpr hw_ne
  let R : ℝ := Real.sqrt ((M + 1) / (α ^ 2 * Matrix.vecL2NormSq w))
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (div_pos (by linarith) (mul_pos (sq_pos_of_pos hα)
    hw_norm_pos))
  let x : Fin 3 → ℝ := R • r'
  have hx_ne : x ≠ 0 := smul_ne_zero hR_pos.ne' hr'_ne
  let fExact : Fin 3 → ℝ := x + α • ((Kᵀ * K)⁻¹ *ᵥ x)
  let g : Fin 4 → ℝ := K *ᵥ fExact
  have hKK_x : (Kᵀ * K) *ᵥ fExact = (Kᵀ * K) *ᵥ x + α • x := by
    calc (Kᵀ * K) *ᵥ (x + α • ((Kᵀ * K)⁻¹ *ᵥ x))
        = (Kᵀ * K) *ᵥ x + (Kᵀ * K) *ᵥ (α • ((Kᵀ * K)⁻¹ *ᵥ x)) := Matrix.mulVec_add _ _ _
      _ = (Kᵀ * K) *ᵥ x + α • ((Kᵀ * K) *ᵥ ((Kᵀ * K)⁻¹ *ᵥ x)) := by
            congr 1; exact Matrix.mulVec_smul _ _ _
      _ = (Kᵀ * K) *ᵥ x + α • (((Kᵀ * K) * (Kᵀ * K)⁻¹) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = (Kᵀ * K) *ᵥ x + α • x := by rw [Matrix.mul_nonsing_inv _ hK_det, Matrix.one_mulVec]
  have hKtg : Kᵀ *ᵥ g = (Kᵀ * K) *ᵥ x + α • x := by
    dsimp only [g]
    rw [Matrix.mulVec_mulVec]; exact hKK_x
  have hx_Id : paramTikhonovIdSol K g α = x := by
    have hdetM : IsUnit (Kᵀ * K + α • ((1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * 1)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        (Matrix.isUnit_transpose_mul_self_add_smul (Matrix.hasJointTrivialKernel_one_right K) hα)
    have hnorm : (Kᵀ * K + α • ((1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * 1)) *ᵥ x = Kᵀ *ᵥ g := by
      rw [Matrix.transpose_one, Matrix.mul_one, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, hKtg]
    rw [paramTikhonovIdSol_def, Matrix.genTikhonovRegMatrix_def, ← Matrix.mulVec_mulVec, ← hnorm,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetM, Matrix.one_mulVec]
  have hs_neq : ∃ i₁ i₂ : Fin 4, s i₁ ≠ s i₂ := ⟨0, 1, by norm_num [s]⟩
  have hx_L2 : paramTikhonovL2Sol K g α tMin' tMax' = x := by
    have hdetM : IsUnit (Kᵀ * K + α • (L₂ᵀ * L₂)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_transpose_mul_self_add_smul
        (hasJointTrivialKernel_paramNmrMatrix_semilogSecondDiff hs_neq 3 htMin' htMax') hα)
    have hL2x : (L₂ᵀ * L₂) *ᵥ x = x := by
      simp only [x, Matrix.mulVec_smul, hL2_eig]
    have hnorm : (Kᵀ * K + α • (L₂ᵀ * L₂)) *ᵥ x = Kᵀ *ᵥ g := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, hL2x, hKtg]
    change Matrix.genTikhonovRegMatrix K L₂ α *ᵥ g = x
    rw [Matrix.genTikhonovRegMatrix_def, ← Matrix.mulVec_mulVec, ← hnorm,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetM, Matrix.one_mulVec]
  have hf_ne : fExact ≠ 0 := fun hf0 ↦ by
    have hdot_pos : 0 < dotProduct x ((Kᵀ * K) *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        ← Matrix.vecL2NormSq_eq_dotProduct]
      exact Matrix.vecL2NormSq_pos_iff.mpr fun hKx ↦ hx_ne (eq_zero_of_ker_eq_bot hkerK hKx)
    have hdot_eq := congrArg (dotProduct x) hKK_x
    rw [hf0, Matrix.mulVec_zero, dotProduct_zero, dotProduct_add, dotProduct_smul, smul_eq_mul]
      at hdot_eq
    have hx_norm : 0 < dotProduct x x := by
      rw [← Matrix.vecL2NormSq_eq_dotProduct]; exact Matrix.vecL2NormSq_pos_iff.mpr hx_ne
    linarith [mul_pos hα hx_norm]
  have hg_ne : g ≠ 0 := fun hg0 ↦ hf_ne (eq_zero_of_ker_eq_bot hkerK hg0)
  have hfar : M < Matrix.vecL2NormSq (paramTikhonovIdSol K g α - fExact) := by
    rw [hx_Id, show x - fExact = -(α • (R • w)) by
      dsimp [fExact, x, w]; rw [Matrix.mulVec_smul]; ext j; simp]
    rw [Matrix.vecL2NormSq_neg, Matrix.vecL2NormSq_smul, Matrix.vecL2NormSq_smul]
    have hR2 : R ^ 2 = (M + 1) / (α ^ 2 * Matrix.vecL2NormSq w) :=
      Real.sq_sqrt (div_pos (by linarith) (mul_pos (sq_pos_of_pos hα) hw_norm_pos)).le
    rw [hR2, show α ^ 2 * ((M + 1) / (α ^ 2 * Matrix.vecL2NormSq w) * Matrix.vecL2NormSq w) =
      M + 1 by field_simp [hα.ne', hw_norm_pos.ne']]
    linarith
  exact ⟨c, hc, hkerK, fExact, hg_ne, hx_Id ▸ hx_ne,
    (isMinOn_tikhonovPenalty_iff_eq_paramTikhonovIdSol K hα g _).mpr rfl,
    (isMinOn_nmr_l2Penalty_iff_eq_paramTikhonovL2Sol hs_neq 3 hα htMin' htMax' g _).mpr rfl,
    hx_Id.trans hx_L2.symm, hfar⟩

private lemma exists_coercive_vecL2NormSq_on_subspace {n : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hS_ne : ∃ u : EuclideanSpace ℝ (Fin n),
      u ∈ S ∧ u ≠ 0) {p : Type*} [Fintype p] (A : Matrix p (Fin n) ℝ)
    (hA : ∀ u ∈ S, A *ᵥ u.ofLp = 0 → u = 0) :
    ∃ c > 0, ∀ u ∈ S, c * Matrix.vecL2NormSq u.ofLp ≤ Matrix.vecL2NormSq (A *ᵥ u.ofLp) := by
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1 ∩ (S : Set _)
  have hK_comp : IsCompact K := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).inter_right
    S.isClosed_of_finiteDimensional
  rcases hS_ne with ⟨u₀, hu₀S, hu₀_ne⟩
  have hK_ne : K.Nonempty := ⟨‖u₀‖⁻¹ • u₀,
    by rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀_ne)], S.smul_mem _ hu₀S⟩
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ Matrix.vecL2NormSq (A *ᵥ u.ofLp)
  have hφ_cont : Continuous φ := Matrix.continuous_vecL2NormSq.comp <|
    continuous_const.matrix_mulVec
      (continuous_pi fun j ↦ PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j)
  rcases hK_comp.exists_isMinOn hK_ne hφ_cont.continuousOn with ⟨uMin, ⟨huMin_sp, huMin_S⟩, hmin⟩
  have huMin_ne : uMin ≠ 0 := norm_ne_zero_iff.mp (by
    rw [Metric.mem_sphere, dist_zero_right] at huMin_sp
    rw [huMin_sp]; exact one_ne_zero)
  have hc : 0 < φ uMin := Matrix.vecL2NormSq_pos_iff.mpr fun h0 ↦ huMin_ne (hA uMin huMin_S h0)
  refine ⟨φ uMin, hc, fun u huS ↦ ?_⟩
  rcases eq_or_ne u 0 with rfl | hu_ne
  · simp [Matrix.vecL2NormSq_zero]
  · let u' : EuclideanSpace ℝ (Fin n) := ‖u‖⁻¹ • u
    have hu'_mem : u' ∈ K := ⟨by rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv,
      norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)], S.smul_mem _ huS⟩
    have hle : φ uMin ≤ φ u' := hmin hu'_mem
    have hnorm_sq : Matrix.vecL2NormSq u.ofLp = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Matrix.vecL2NormSq_def]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    have hscale : φ u' = (‖u‖⁻¹) ^ 2 * φ u := by
      simp only [φ, u']
      change Matrix.vecL2NormSq (A *ᵥ (‖u‖⁻¹ • u.ofLp)) = _
      rw [Matrix.mulVec_smul, Matrix.vecL2NormSq_smul]
    rw [hscale] at hle
    rw [hnorm_sq]
    have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖u‖)
    calc φ uMin * ‖u‖ ^ 2 = ‖u‖ ^ 2 * φ uMin := mul_comm _ _
      _ ≤ ‖u‖ ^ 2 * ((‖u‖⁻¹) ^ 2 * φ u) := hmul
      _ = φ u := by field_simp [hnorm_pos.ne']

private lemma dotProduct_sq_le_vecL2NormSq {p : Type*} [Fintype p] (a b : p → ℝ) :
    (dotProduct a b) ^ 2 ≤ Matrix.vecL2NormSq a * Matrix.vecL2NormSq b := by
  simpa only [dotProduct, Matrix.vecL2NormSq_def, sq] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b

private lemma vecL2NormSq_mulVec_le {p n : Type*} [Fintype p] [Fintype n]
    (K : Matrix p n ℝ) (y : n → ℝ) :
    Matrix.vecL2NormSq (K *ᵥ y) ≤
      (∑ i : p, Matrix.vecL2NormSq (K i)) * Matrix.vecL2NormSq y := by
  rw [Matrix.vecL2NormSq_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact dotProduct_sq_le_vecL2NormSq (K i) y

/-- **Fixed-grid nonzero-data non-exactness for any injective operator ($n \ge 3$)**:
for any $K \in \mathbb{R}^{m \times n}$ with $n \ge 3$ and $\ker K = \{0\}$, any fixed
$0 < t_{\mathrm{min}} < t_{\mathrm{max}}$, any $\varepsilon > 0$, and any $M > 0$, there exist
$\alpha > 0$ and $f_{\mathrm{exact}}$ with nonzero data $g = K f_{\mathrm{exact}} \ne 0$ such
that $f_r^{(I)}$ and $f_r^{(L)}$ are $\varepsilon$-close
($\|f_r^{(I)} - f_r^{(L)}\|_2^2 < \varepsilon$) while both exceed distance $\sqrt{M}$ from
$f_{\mathrm{exact}}$. -/
theorem exists_close_regularized_far_from_exact_of_ker_eq_bot {m : Type*} [Fintype m]
    {n : ℕ} (hn : 3 ≤ n) (K : Matrix m (Fin n) ℝ) (hkerK : LinearMap.ker K.mulVecLin = ⊥)
    {tMin tMax ε M : ℝ} (htMin : 0 < tMin) (htMax : tMin < tMax) (hε : 0 < ε) (hM : 0 < M) :
    ∃ α > 0, ∃ fExact : Fin n → ℝ, let g := K *ᵥ fExact
      g ≠ 0 ∧
        IsMinOn (fun x : Fin n → ℝ ↦ Matrix.vecL2NormSq (K *ᵥ x - g) +
            α * Matrix.vecL2NormSq x) Set.univ (paramTikhonovIdSol K g α) ∧
        IsMinOn (fun x : Fin n → ℝ ↦ Matrix.vecL2NormSq (K *ᵥ x - g) +
            α * Matrix.vecL2NormSq (semilogSecondDiff n tMin tMax *ᵥ x))
          Set.univ (paramTikhonovL2Sol K g α tMin tMax) ∧
        Matrix.vecL2NormSq
          (paramTikhonovIdSol K g α - paramTikhonovL2Sol K g α tMin tMax) < ε ∧
        M < Matrix.vecL2NormSq (paramTikhonovIdSol K g α - fExact) ∧
        M < Matrix.vecL2NormSq (paramTikhonovL2Sol K g α tMin tMax - fExact) := by
  let t := semilogNode n tMin tMax
  have ht : StrictMono t := strictMono_semilogNode htMin htMax
  let L₂ := semilogSecondDiff n tMin tMax
  have hjoint : Matrix.HasJointTrivialKernel K L₂ := by
    rw [Matrix.hasJointTrivialKernel_iff]; intro x hKx _
    exact eq_zero_of_ker_eq_bot hkerK hKx
  let φ : (Fin n → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v ↦ ![dotProduct (Kᵀ *ᵥ (K *ᵥ v)) (fun _ ↦ 1), dotProduct (Kᵀ *ᵥ (K *ᵥ v)) t]
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp [Matrix.mulVec_add, add_dotProduct]
      map_smul' := fun c v ↦ by
        ext i; fin_cases i <;> simp [Matrix.mulVec_smul, smul_dotProduct] }
  have hkerφ_pos : 0 < Module.finrank ℝ (LinearMap.ker φ) := by
    have hsum := LinearMap.finrank_range_add_finrank_ker φ
    have hdom : Module.finrank ℝ (Fin n → ℝ) = n := by rw [Module.finrank_pi ℝ, Fintype.card_fin]
    have hran : Module.finrank ℝ (LinearMap.range φ) ≤ 2 := by
      simpa only [Module.finrank_pi ℝ, Fintype.card_fin] using
        Submodule.finrank_le (LinearMap.range φ)
    omega
  have hkerφ_ne : LinearMap.ker φ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hkerφ_pos; exact lt_irrefl 0 hkerφ_pos
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hkerφ_ne with ⟨v, hv_ker, hv_ne⟩
  have hv_norm : 0 < Matrix.vecL2NormSq v := Matrix.vecL2NormSq_pos_iff.mpr hv_ne
  let R : ℝ := Real.sqrt (4 * (M + 1) / Matrix.vecL2NormSq v)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (div_pos (by linarith) hv_norm)
  let fExact : Fin n → ℝ := R • v
  let g : m → ℝ := K *ᵥ fExact
  have hf_ne : fExact ≠ 0 := smul_ne_zero hR_pos.ne' hv_ne
  have hg_ne : g ≠ 0 := fun hg0 ↦ hf_ne (eq_zero_of_ker_eq_bot hkerK hg0)
  have hf_norm : Matrix.vecL2NormSq fExact = 4 * (M + 1) := by
    rw [Matrix.vecL2NormSq_smul, Real.sq_sqrt (div_pos (by linarith) hv_norm).le,
      div_mul_cancel₀ _ hv_norm.ne']
  have hKtg_orth : ∀ w : Fin n → ℝ, L₂ *ᵥ w = 0 → dotProduct (Kᵀ *ᵥ g) w = 0 := fun w hw ↦ by
    rcases (secondDivDiffMatrix_mulVec_eq_zero_iff_affine ht w).mp hw with ⟨c₀, c₁, haff⟩
    have hw_eq : w = c₀ • (fun _ ↦ 1) + c₁ • t := by ext j; simp [haff j]
    have h0 := congrFun (LinearMap.mem_ker.mp hv_ker) 0
    have h1 := congrFun (LinearMap.mem_ker.mp hv_ker) 1
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply] at h0 h1
    rw [show Kᵀ *ᵥ g = R • (Kᵀ *ᵥ (K *ᵥ v)) by
      simp only [g, fExact, Matrix.mulVec_smul], hw_eq, smul_dotProduct, dotProduct_add,
      dotProduct_smul, dotProduct_smul, h0, h1]
    simp only [smul_eq_mul, mul_zero, add_zero]
  let j₀ : Fin n := ⟨0, by omega⟩; let j₁ : Fin n := ⟨1, by omega⟩
  let S_zero : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    { carrier := {u | u j₀ = 0 ∧ u j₁ = 0}
      add_mem' := fun ⟨a0, a1⟩ ⟨b0, b1⟩ ↦ ⟨by simp [a0, b0], by simp [a1, b1]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun c _ ⟨a0, a1⟩ ↦ ⟨by simp [a0], by simp [a1]⟩ }
  have hS_zero_ne : ∃ u : EuclideanSpace ℝ (Fin n), u ∈ S_zero ∧ u ≠ 0 := by
    let e2 : Fin n := ⟨2, by omega⟩
    let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single e2 1)
    have hj02 : j₀ ≠ e2 := fun h ↦ by have := congrArg Fin.val h; simp [j₀, e2] at this
    have hj12 : j₁ ≠ e2 := fun h ↦ by have := congrArg Fin.val h; simp [j₁, e2] at this
    have hu0 : u j₀ = 0 := Pi.single_eq_of_ne hj02 (1 : ℝ)
    have hu1 : u j₁ = 0 := Pi.single_eq_of_ne hj12 (1 : ℝ)
    have hune : u ≠ 0 := fun h0 ↦ by
      have := congrFun (congrArg WithLp.ofLp h0) e2
      simp [u] at this
    exact ⟨u, ⟨hu0, hu1⟩, hune⟩
  have hL2_inj : ∀ u ∈ S_zero, L₂ *ᵥ u.ofLp = 0 → u = 0 := fun u ⟨hu0, hu1⟩ hLu ↦ by
    rcases (secondDivDiffMatrix_mulVec_eq_zero_iff_affine ht u.ofLp).mp hLu with ⟨c₀, c₁, haff⟩
    have h0 : c₀ + c₁ * t j₀ = 0 := by simpa [hu0] using (haff j₀).symm
    have h1 : c₀ + c₁ * t j₁ = 0 := by simpa [hu1] using (haff j₁).symm
    have hne : t j₁ - t j₀ ≠ 0 := sub_ne_zero.mpr (ht (show j₀ < j₁ by change 0 < 1; omega)).ne'
    have hc₁ : c₁ = 0 := (mul_eq_zero.mp (by linear_combination h1 - h0)).resolve_right hne
    have hc₀ : c₀ = 0 := by rw [hc₁, zero_mul, add_zero] at h0; exact h0
    ext j; simp [haff j, hc₀, hc₁]
  rcases exists_coercive_vecL2NormSq_on_subspace S_zero hS_zero_ne L₂ hL2_inj with
    ⟨c₁, hc₁_pos, hc₁⟩
  let u₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ 1)
  have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ by
    have := congrFun (congrArg WithLp.ofLp h0) j₀; norm_num [u₁] at this
  rcases exists_coercive_vecL2NormSq_on_subspace ⊤ ⟨u₁, Submodule.mem_top, hu₁_ne⟩ K
    (fun u _ hKu ↦ by ext j; exact congrFun (eq_zero_of_ker_eq_bot hkerK hKu) j) with
    ⟨c₂, hc₂_pos, hc₂⟩
  let KfNorm := ∑ i : m, Matrix.vecL2NormSq (K i)
  let C := 2 * (1 / c₁ + KfNorm / (c₁ * c₂)) * Matrix.vecL2NormSq g
  let α := max 1 (4 * (Matrix.vecL2NormSq g + C) / min ε 1)
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let xI := paramTikhonovIdSol K g α
  let xL := paramTikhonovL2Sol K g α tMin tMax
  have hxI_min := (isMinOn_tikhonovPenalty_iff_eq_paramTikhonovIdSol K hα_pos g xI).mpr rfl
  have hxL_min := (Matrix.isMinOn_tikhonovPenalty_iff_eq_genTikhonovRegMatrix_mulVec
    hjoint hα_pos g xL).mpr rfl
  have hxI_le0 := hxI_min (Set.mem_univ (0 : Fin n → ℝ))
  simp only [Set.mem_ofPred_eq, Matrix.mulVec_zero, zero_sub, Matrix.vecL2NormSq_neg,
    Matrix.vecL2NormSq_zero, mul_zero, add_zero] at hxI_le0
  have hxI_bound : Matrix.vecL2NormSq xI ≤ Matrix.vecL2NormSq g / α := by
    exact (le_div_iff₀ hα_pos).mpr (by linarith [Matrix.vecL2NormSq_nonneg (K *ᵥ xI - g)])
  have hxL_le0 := hxL_min (Set.mem_univ (0 : Fin n → ℝ))
  simp only [Set.mem_ofPred_eq, Matrix.mulVec_zero, zero_sub, Matrix.vecL2NormSq_neg,
    Matrix.vecL2NormSq_zero, mul_zero, add_zero] at hxL_le0
  have hL2xL_bound : Matrix.vecL2NormSq (L₂ *ᵥ xL) ≤ Matrix.vecL2NormSq g / α :=
    (le_div_iff₀ hα_pos).mpr (by linarith [Matrix.vecL2NormSq_nonneg (K *ᵥ xL - g)])
  let slope := (xL j₁ - xL j₀) / (t j₁ - t j₀)
  let constTerm := xL j₀ - slope * t j₀
  let xAff : Fin n → ℝ := fun j ↦ constTerm + slope * t j
  let y : Fin n → ℝ := xL - xAff
  have hL2_xAff : L₂ *ᵥ xAff = 0 :=
    (secondDivDiffMatrix_mulVec_eq_zero_iff_affine ht xAff).mpr ⟨constTerm, slope, fun _ ↦ rfl⟩
  have hy_mem : WithLp.toLp 2 y ∈ S_zero := by
    have hdt : t j₁ - t j₀ ≠ 0 :=
      sub_ne_zero.mpr (ht (show j₀ < j₁ by change 0 < 1; omega)).ne'
    refine ⟨?_, ?_⟩
    · simp only [y, Pi.sub_apply, xAff, constTerm]; ring
    · simp only [y, Pi.sub_apply, xAff, constTerm, slope]
      field_simp [hdt]; ring
  have hy_norm : Matrix.vecL2NormSq y ≤ Matrix.vecL2NormSq g / (c₁ * α) := by
    have hc1_y := hc₁ (WithLp.toLp 2 y) hy_mem
    have hLy : L₂ *ᵥ y = L₂ *ᵥ xL := by simp only [y, Matrix.mulVec_sub, hL2_xAff, sub_zero]
    rw [hLy] at hc1_y
    calc Matrix.vecL2NormSq y ≤ Matrix.vecL2NormSq (L₂ *ᵥ xL) / c₁ := (le_div_iff₀ hc₁_pos).mpr
          (by linarith)
      _ ≤ (Matrix.vecL2NormSq g / α) / c₁ := div_le_div_of_nonneg_right hL2xL_bound hc₁_pos.le
      _ = Matrix.vecL2NormSq g / (c₁ * α) := by ring
  have hKx_orth : dotProduct (K *ᵥ xAff) (K *ᵥ xL) = 0 := by
    have hdetM : IsUnit (Kᵀ * K + α • (L₂ᵀ * L₂)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_transpose_mul_self_add_smul hjoint hα_pos)
    have hnorm : (Kᵀ * K + α • (L₂ᵀ * L₂)) *ᵥ xL = Kᵀ *ᵥ g := by
      have hxL_eq : xL = Matrix.genTikhonovRegMatrix K L₂ α *ᵥ g :=
        paramTikhonovL2Sol_def K g α tMin tMax
      rw [hxL_eq, Matrix.genTikhonovRegMatrix_def, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hdetM, Matrix.one_mulVec]
    have hdot := congrArg (dotProduct xAff) hnorm
    have hrhs : dotProduct xAff (Kᵀ *ᵥ g) = 0 := by
      rw [dotProduct_comm]
      exact hKtg_orth xAff hL2_xAff
    have h1 : dotProduct xAff ((Kᵀ * K) *ᵥ xL) = dotProduct (K *ᵥ xAff) (K *ᵥ xL) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have h2 : dotProduct xAff ((α • (L₂ᵀ * L₂)) *ᵥ xL) = 0 := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hL2_xAff, zero_dotProduct, mul_zero]
    rw [Matrix.add_mulVec, dotProduct_add, h1, h2, add_zero, hrhs] at hdot
    exact hdot
  have hKxAff_le : Matrix.vecL2NormSq (K *ᵥ xAff) ≤ Matrix.vecL2NormSq (K *ᵥ y) := by
    have hsplit : K *ᵥ xL = K *ᵥ xAff + K *ᵥ y := by simp [y, Matrix.mulVec_sub]
    rw [hsplit, dotProduct_add, ← Matrix.vecL2NormSq_eq_dotProduct] at hKx_orth
    have hsq : Matrix.vecL2NormSq (K *ᵥ xAff) = -dotProduct (K *ᵥ xAff) (K *ᵥ y) := by linarith
    have hsq2 : (Matrix.vecL2NormSq (K *ᵥ xAff)) ^ 2 =
        (dotProduct (K *ᵥ xAff) (K *ᵥ y)) ^ 2 := by rw [hsq, neg_sq]
    have hcs := dotProduct_sq_le_vecL2NormSq (K *ᵥ xAff) (K *ᵥ y)
    rcases eq_or_lt_of_le (Matrix.vecL2NormSq_nonneg (K *ᵥ xAff)) with h0 | hpos
    · rw [← h0]; exact Matrix.vecL2NormSq_nonneg _
    · nlinarith
  have hxAff_norm : Matrix.vecL2NormSq xAff ≤
      KfNorm * Matrix.vecL2NormSq g / (c₁ * c₂ * α) := by
    have hc2_x := hc₂ (WithLp.toLp 2 xAff) Submodule.mem_top
    have hKy_le := vecL2NormSq_mulVec_le K y
    calc Matrix.vecL2NormSq xAff ≤ Matrix.vecL2NormSq (K *ᵥ xAff) / c₂ :=
          (le_div_iff₀ hc₂_pos).mpr (by linarith)
      _ ≤ Matrix.vecL2NormSq (K *ᵥ y) / c₂ := div_le_div_of_nonneg_right hKxAff_le hc₂_pos.le
      _ ≤ (KfNorm * Matrix.vecL2NormSq y) / c₂ := div_le_div_of_nonneg_right hKy_le hc₂_pos.le
      _ ≤ (KfNorm * (Matrix.vecL2NormSq g / (c₁ * α))) / c₂ := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy_norm ?_) hc₂_pos.le
          exact Finset.sum_nonneg fun _ _ ↦ Matrix.vecL2NormSq_nonneg _
      _ = KfNorm * Matrix.vecL2NormSq g / (c₁ * c₂ * α) := by ring
  have htri_sq : ∀ a b : Fin n → ℝ, Matrix.vecL2NormSq (a + b) ≤
      2 * Matrix.vecL2NormSq a + 2 * Matrix.vecL2NormSq b := fun a b ↦ by
    simp only [Matrix.vecL2NormSq_def, Pi.add_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ by nlinarith [sq_nonneg (a j - b j)]
  have htri_sub_sq : ∀ a b : Fin n → ℝ, Matrix.vecL2NormSq (a - b) ≤
      2 * Matrix.vecL2NormSq a + 2 * Matrix.vecL2NormSq b := fun a b ↦ by
    simpa only [sub_eq_add_neg, Matrix.vecL2NormSq_neg] using htri_sq a (-b)
  have hxL_bound : Matrix.vecL2NormSq xL ≤ C / α := by
    have hxL_eq : xL = xAff + y := by ext j; simp [y]
    rw [hxL_eq]
    calc Matrix.vecL2NormSq (xAff + y) ≤ 2 * Matrix.vecL2NormSq xAff + 2 * Matrix.vecL2NormSq y :=
          htri_sq xAff y
      _ ≤ 2 * (KfNorm * Matrix.vecL2NormSq g / (c₁ * c₂ * α)) +
            2 * (Matrix.vecL2NormSq g / (c₁ * α)) := by linarith
      _ = C / α := by dsimp [C]; ring
  have hC_nn : 0 ≤ C := by
    have hKf_nn : 0 ≤ KfNorm := Finset.sum_nonneg fun _ _ ↦ Matrix.vecL2NormSq_nonneg _
    exact mul_nonneg (mul_nonneg (by positivity) (add_nonneg (by positivity) (div_nonneg hKf_nn
      (mul_pos hc₁_pos hc₂_pos).le))) (Matrix.vecL2NormSq_nonneg _)
  have hdiff_bound : Matrix.vecL2NormSq (xI - xL) < min ε 1 := by
    have hα_ge : 4 * (Matrix.vecL2NormSq g + C) / min ε 1 ≤ α := le_max_right _ _
    have hmin_pos : 0 < min ε 1 := lt_min hε zero_lt_one
    have hsum_pos : 0 < Matrix.vecL2NormSq g + C :=
      add_pos_of_pos_of_nonneg (Matrix.vecL2NormSq_pos_iff.mpr hg_ne) hC_nn
    have hstep : 2 * (Matrix.vecL2NormSq g + C) / α ≤ min ε 1 / 2 := by
      rw [div_le_div_iff₀ hα_pos two_pos]
      have h1 : 4 * (Matrix.vecL2NormSq g + C) ≤ α * min ε 1 := (div_le_iff₀ hmin_pos).mp hα_ge
      linarith
    calc Matrix.vecL2NormSq (xI - xL)
        ≤ 2 * Matrix.vecL2NormSq xI + 2 * Matrix.vecL2NormSq xL := htri_sub_sq xI xL
      _ ≤ 2 * (Matrix.vecL2NormSq g / α) + 2 * (C / α) := by linarith
      _ = 2 * (Matrix.vecL2NormSq g + C) / α := by ring
      _ ≤ min ε 1 / 2 := hstep
      _ < min ε 1 := half_lt_self hmin_pos
  have hxI_small : Matrix.vecL2NormSq xI ≤ 1 := by
    have h1 : Matrix.vecL2NormSq g / α ≤ 2 * (Matrix.vecL2NormSq g + C) / α := by
      rw [show 2 * (Matrix.vecL2NormSq g + C) / α =
        2 * (Matrix.vecL2NormSq g / α) + 2 * (C / α) by ring]
      linarith [div_nonneg (Matrix.vecL2NormSq_nonneg g) hα_pos.le,
        div_nonneg hC_nn hα_pos.le]
    have h2 : 2 * (Matrix.vecL2NormSq g + C) / α ≤ min ε 1 / 2 := by
      have hmin_pos : 0 < min ε 1 := lt_min hε zero_lt_one
      rw [div_le_div_iff₀ hα_pos two_pos]
      linarith [(div_le_iff₀ hmin_pos).mp (le_max_right (1 : ℝ)
        (4 * (Matrix.vecL2NormSq g + C) / min ε 1))]
    linarith [min_le_right ε 1]
  have hxL_small : Matrix.vecL2NormSq xL ≤ 1 := by
    have h1 : C / α ≤ 2 * (Matrix.vecL2NormSq g + C) / α := by
      rw [show 2 * (Matrix.vecL2NormSq g + C) / α =
        2 * (Matrix.vecL2NormSq g / α) + 2 * (C / α) by ring]
      linarith [div_nonneg (Matrix.vecL2NormSq_nonneg g) hα_pos.le,
        div_nonneg hC_nn hα_pos.le]
    have h2 : 2 * (Matrix.vecL2NormSq g + C) / α ≤ min ε 1 / 2 := by
      have hmin_pos : 0 < min ε 1 := lt_min hε zero_lt_one
      rw [div_le_div_iff₀ hα_pos two_pos]
      linarith [(div_le_iff₀ hmin_pos).mp (le_max_right (1 : ℝ)
        (4 * (Matrix.vecL2NormSq g + C) / min ε 1))]
    linarith [min_le_right ε 1]
  have hfar_of_small : ∀ x : Fin n → ℝ, Matrix.vecL2NormSq x ≤ 1 →
      M < Matrix.vecL2NormSq (x - fExact) := fun x hx1 ↦ by
    have htri := htri_sub_sq x (x - fExact)
    rw [sub_sub_cancel] at htri
    linarith
  exact ⟨α, hα_pos, fExact, hg_ne, hxI_min, hxL_min,
    hdiff_bound.trans_le (min_le_left ε 1), hfar_of_small xI hxI_small, hfar_of_small xL hxL_small⟩

/-- **Overdetermined fixed-grid nonzero-data NMR non-exactness**: on the $(n + 1) \times n$
NMR matrix $K = \mathrm{paramNmrMatrix}\, (\text{fun } i \mapsto i + 1)\, n\, t_{\mathrm{min}}\,
t_{\mathrm{max}}$ ($n \ge 3$) over any fixed interval $0 < t_{\mathrm{min}} < t_{\mathrm{max}}$,
for every $\varepsilon > 0$ and $M > 0$ there exist $\alpha > 0$ and $f_{\mathrm{exact}}$ with
$g = K f_{\mathrm{exact}} \ne 0$ such that $\|f_r^{(I)} - f_r^{(L)}\|_2^2 < \varepsilon$ while
both $f_r^{(I)}$ and $f_r^{(L)}$ have squared error $> M$ from $f_{\mathrm{exact}}$. -/
theorem exists_overdetermined_nmr_close_regularized_far_from_exact {n : ℕ} (hn : 3 ≤ n)
    {tMin tMax ε M : ℝ} (htMin : 0 < tMin) (htMax : tMin < tMax) (hε : 0 < ε) (hM : 0 < M) :
    let K := paramNmrMatrix (fun i : Fin (n + 1) ↦ (i : ℝ) + 1) n tMin tMax
    ∃ α > 0, ∃ fExact : Fin n → ℝ, let g := K *ᵥ fExact
      g ≠ 0 ∧
        IsMinOn (fun x : Fin n → ℝ ↦ Matrix.vecL2NormSq (K *ᵥ x - g) +
            α * Matrix.vecL2NormSq x) Set.univ (paramTikhonovIdSol K g α) ∧
        IsMinOn (fun x : Fin n → ℝ ↦ Matrix.vecL2NormSq (K *ᵥ x - g) +
            α * Matrix.vecL2NormSq (semilogSecondDiff n tMin tMax *ᵥ x))
          Set.univ (paramTikhonovL2Sol K g α tMin tMax) ∧
        Matrix.vecL2NormSq
          (paramTikhonovIdSol K g α - paramTikhonovL2Sol K g α tMin tMax) < ε ∧
        M < Matrix.vecL2NormSq (paramTikhonovIdSol K g α - fExact) ∧
        M < Matrix.vecL2NormSq (paramTikhonovL2Sol K g α tMin tMax - fExact) :=
  exists_close_regularized_far_from_exact_of_ker_eq_bot hn _
    (ker_paramNmrMatrix_succ_eq_bot n htMin htMax) htMin htMax hε hM

end Papers.arxiv_2307_05878
